/-
lem:ctor-advance-read (Cells a constructor advances over are read by the
values it consumes).
-/
import SoCal.Results.CoverDatacon
import SoCal.Results.DeepExtent
import SoCal.Results.WriteOnceStep

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- lem:ctor-advance-read from the three clauses its proof reads: swf:constraints,
swf:nursery and swf:claims-walk. -/
theorem ctor_advance_read_of (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A' : AEnv} {N' U' : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy} {M : MEnv}
    {S : Store} (hM : MEnv.WF DD Θ M) (hlog : WriteLog (AllocPos DD Θ M) S)
    (hcr : CReal DD Θ S C M) (hnur : SWFNursery DD Θ N M S) (hwalk : SWFClaimsWalk DD Θ Sg C A N U M S)
    (J : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .datacon K ⟨L, ρ⟩ vs, t⟩)
    {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF)) :
    ∃ (m p : ℕ) (ls' : ℕ → Atom),
      let CJ : LocSet := {l | ∃ j, 1 ≤ j ∧ j ≤ m ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩} ∪ {l | ∃ t, t < p ∧ l = ⟨ls' t, ρ⟩}
      U' = (U \ CJ) ∪ {⟨L, ρ⟩} ∧ CJ ⊆ U ∧ (∀ l ∈ CJ, l ∉ U') ∧
      ∀ (τ : Ty) (f : Cursor) (_ : VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (.mk i CF) τ f), PosTy DD Θ ρ τ →
        ∀ πx n, PathOf DD τ πx → (Cursor.mk i CF).ix πx ≤ n → n < f.ix πx → (πx = [] → n ≠ i) →
          ∃ lc ∈ CJ, (⟨ρ.extend πx, n⟩ : Addr) ∈ memberReads DD Θ S M lc ∧ n ∈ S.domAt (ρ.extend πx) := by
  have hS : WriteOnce S := hlog.2
  have hN : (⟨L, ρ⟩ : Loc) ∈ N := (J.datacon_facts rfl).2.1
  -- the destination's cell is unwritten, and the destination is not consumable
  obtain ⟨c₀, hc₀, hci⟩ := hnur _ hN
  obtain rfl := MRes.functional hM hc₀ hc
  have hfr : (⟨ρ, i⟩ : Addr) ∉ S.addrs := hci
  have hLU : (⟨L, ρ⟩ : Loc) ∉ U := by
    intro h
    obtain ⟨c₁, hc₁, hdom, -⟩ := hwalk _ h
    obtain rfl := MRes.functional hM hc₁ hc
    exact hci hdom
  have hS' : WriteOnce (S ++ [(⟨ρ, i⟩, K)]) := by
    unfold WriteOnce
    rw [List.map_append, List.nodup_append]
    refine ⟨hS, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    rintro rfl
    obtain ⟨e, he, he'⟩ := List.mem_map.1 ha
    exact hfr ⟨e.2, by rw [← he']; exact he⟩
  have hext : ∃ T, S ++ [(⟨ρ, i⟩, K)] = S ++ T := ⟨_, rfl⟩
  obtain ⟨τR, τ₀, τs, m, p, d, cj, g, f₀, ls, ls', ⟨hR, hτ, hcur, hhold, hK, hm, hp, hd₀, hcj, hfacN, hd, hf₀,
    hselfN, hl₀, hfacC, htags, hafter, hdres, hfres, hAp, hA0, hUself⟩, hU', hUfac, -, -, -⟩ :=
    lem_chain_walk_U hM hcr hnur hwalk J hc
  let fac := fun j => Classical.choice (hfacN j)
  let self := fun k => Classical.choice (hselfN k)
  let Dd : VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (.mk i CF) τ₀ (f₀ (Fin.last p)) :=
    .data ρ i CF τ₀ K τs m p d cj g f₀ hcur hhold hK hm hp hd₀ hcj fac hd hf₀ self
  have hPτ : PosTy DD Θ ρ τ₀ := ⟨τR, hR, hτ⟩
  have ret : ∀ l ∈ U, memberReads DD Θ (S ++ [(⟨ρ, i⟩, K)]) M l = memberReads DD Θ S M l := by
    intro l hl
    obtain ⟨c, hcl, -, τl, cu, hPl, ⟨Dl⟩⟩ := hwalk l hl
    exact (endOf_reads_extend hwf hext hS hS' hM hcl hPl Dl).2
  have hold : ∀ l ∈ U, memberReads DD Θ S M l ⊆ S.addrs := by
    intro l hl
    obtain ⟨c, hcl, -, τl, cu, hPl, ⟨Dl⟩⟩ := hwalk l hl
    rw [memberReads_of_vwf hwf hS hM hcl hPl Dl]; exact Dl.reads_addrs
  have hfmem : ∀ j : Fin m, MRes DD Θ M ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩ (cj j) ∧
      memberReads DD Θ (S ++ [(⟨ρ, i⟩, K)]) M ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩ = (fac j).reads := by
    intro j
    have hs := seq_cj hd₀ hcj hd j
    simp only [Cursor.sub] at hs
    have hin : InFac DD τ₀ ⟨K, j.1 + 1⟩ := by
      cases hcur with
      | mk _ _ _ fty hdom _ _ => exact (hdom _).1 (by simp [hs])
    have hty : TypeOfField DD K (j.1 + 1) (τs.getD j τ₀) := by
      have hjm : j.1 < τs.length := by have := numFactored_le τs τ₀; omega
      refine ⟨τ₀, τs, hK, fun τ₂ τs₂ h₂ => ?_, by omega, ?_⟩
      · obtain ⟨rfl, rfl⟩ := InCtors.unique hwf hK h₂; exact ⟨rfl, rfl⟩
      · simp only [Nat.add_sub_cancel]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm]; rfl
    have hT1 : TypeAt DD τ₀ [⟨K, j.1 + 1⟩] (τs.getD j τ₀) := .cons _ _ _ _ _ hin hty (.nil _)
    have hres : MRes DD Θ M ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩ (cj j) :=
      MRes.extend hc hR hτ hT1.pathOf (by simp [Cursor.proj, hs])
    have hP : PosTy DD Θ (ρ.child ⟨K, j.1 + 1⟩) (τs.getD j τ₀) :=
      ⟨τR, hR, (hτ.append [⟨K, j.1 + 1⟩] _).2 hT1⟩
    exact ⟨hres, memberReads_of_vwf hwf hS' hM hres hP (fac j)⟩
  refine ⟨m, p, ls', ?_, ?_, ?_, ?_⟩
  · rw [hU', Set.sdiff_sdiff]
  · rintro l (⟨j, hj1, hjm, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hUfac j hj1 hjm
    · exact hUself t ht
  · rintro l hl hl'
    rw [hU'] at hl'
    rcases hl' with ⟨⟨-, hnf⟩, hnc⟩ | hdest
    · rcases hl with ⟨j, hj1, hjm, rfl⟩ | ⟨t, ht, rfl⟩
      · exact hnf ⟨j, hj1, hjm, rfl⟩
      · exact hnc ⟨t, ht, rfl⟩
    · rw [Set.mem_singleton_iff] at hdest
      subst hdest
      rcases hl with ⟨j, hj1, hjm, he⟩ | ⟨t, ht, he⟩
      · have := congrArg (fun l : Loc => l.pos.path.length) he
        simp [Pos.child] at this
      · exact hLU (he ▸ hUself t ht)
  · intro τ f D hPτ' πx n hπ hle hlt hne
    obtain rfl := PosTy.functional hPτ' hPτ
    obtain ⟨rfl, hh⟩ := VWF.unique hwf hS' D Dd
    cases hh
    -- the cell is read by the destination's own traversal, not at its root cell
    have hread : VWF.ReadAt ⟨_, _, _, _, Dd⟩ ⟨ρ.extend πx, n⟩ πx := by
      obtain ⟨-, -, h₃, h₄⟩ := lem_deep_extent hS' Dd πx hπ
      rcases h₃ n hle hlt with h | h
      · by_cases hπx : πx = []
        · subst hπx
          exact absurd (by simpa [Cursor.ix, Cursor.rootAt_nil, Cursor.idx] using h) (hne rfl)
        · rw [h]; exact h₄ hπx (by omega)
      · exact h
    have ha := hread.mem_reads
    simp only [Dd, VWF.reads, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion] at ha
    rcases ha with (hroot | ⟨j, hj⟩) | ⟨k, hk⟩
    · exfalso
      simp only [Addr.mk.injEq] at hroot
      obtain ⟨hpos, rfl⟩ := hroot
      have hπx : πx = [] := by
        have := congrArg (fun q : Pos => q.path.length) hpos
        simp [Pos.extend] at this
        exact this
      exact hne hπx rfl
    · -- a factored field's traversal: that member's own
      have hU₁ := hUfac (j.1 + 1) (by omega) (by omega)
      have hx : (⟨ρ.extend πx, n⟩ : Addr) ∈ memberReads DD Θ S M ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩ := by
        rw [← ret _ hU₁, (hfmem j).2]; exact hj
      exact ⟨_, Or.inl ⟨j.1 + 1, by omega, by omega, rfl⟩, hx, hold _ hU₁ hx⟩
    · -- a self-recursive traversal: that chain member's own
      have hU₁ := hUself k.1 k.2
      have hx : (⟨ρ.extend πx, n⟩ : Addr) ∈ memberReads DD Θ S M ⟨ls' k, ρ⟩ := by
        rw [← ret _ hU₁, memberReads_of_vwf hwf hS' hM (hfres k) hPτ (self k)]; exact hk
      exact ⟨_, Or.inr ⟨k.1, k.2, rfl⟩, hx, hold _ hU₁ hx⟩

/-- lem:ctor-advance-read. Let `J` be a T-DataConstructor instance at
destination `L^ρ` building `K`, whose inputs satisfy store well-formedness at
`M` and `S`, with `M` of its sort, `S` a write log at `AllocatedPositions(M)`
and `M(L^ρ) = ⟨i⟩CF` (so `d = i`). `C_J` is the set of `J`'s factored-field
locations `L^{ρ.(K,j)}` (`1 ≤ j ≤ m`) and chain locations `L'_t^ρ`
(`t < p`), the locations its where-clause removes from `U`: each is in `U`,
none is in `U'`. For every traversal `S'' ⊢^ρ_val ⟨i⟩CF : τ ⇝ f` over
`S'' = S ++ [(ρ[i], K)]` (the one lem:chain-walk supplies, by lem:vwf-fun (1)),
every `π_x ∈ paths(τ)` and every `n` with `c(π_x) ≤ n < f(π_x)` and `n ≠ i`
where `π_x = ε`, some member of `C_J` reads `ρ.π_x[n]`, and `n` is written at
`ρ.π_x` in `S`. -/
theorem lem_ctor_advance_read (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A' : AEnv} {N' U' : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy} {M : MEnv}
    {S : Store} (hM : MEnv.WF DD Θ M) (hlog : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ Sg C A N U M S)
    (J : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .datacon K ⟨L, ρ⟩ vs, t⟩)
    {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF)) :
    ∃ (m p : ℕ) (ls' : ℕ → Atom),
      let CJ : LocSet := {l | ∃ j, 1 ≤ j ∧ j ≤ m ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩} ∪ {l | ∃ t, t < p ∧ l = ⟨ls' t, ρ⟩}
      U' = (U \ CJ) ∪ {⟨L, ρ⟩} ∧ CJ ⊆ U ∧ (∀ l ∈ CJ, l ∉ U') ∧
      ∀ (τ : Ty) (f : Cursor) (_ : VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (.mk i CF) τ f), PosTy DD Θ ρ τ →
        ∀ πx n, PathOf DD τ πx → (Cursor.mk i CF).ix πx ≤ n → n < f.ix πx → (πx = [] → n ≠ i) →
          ∃ lc ∈ CJ, (⟨ρ.extend πx, n⟩ : Addr) ∈ memberReads DD Θ S M lc ∧ n ∈ S.domAt (ρ.extend πx) :=
  ctor_advance_read_of hwf hM hlog hswf.constraints hswf.nursery hswf.claimsWalk J hc

end SoCal

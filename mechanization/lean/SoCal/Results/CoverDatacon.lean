/-
lem:cover-datacon (Consumable-value accounting after construction): the three
consumable-value clauses (swf:claims-walk and its two subclauses) at
T-DataConstructor's output `U'` over the extended store `S⁺ = S ++ [(ρ[i], K)]`.
-/
import SoCal.Results.ChainWalk
import SoCal.Results.MaxStamp
import SoCal.Results.VWFFun
import SoCal.Results.LivePrefix

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Traversals under the one-event extension -/

theorem VWF.extend_reads {S S' : Store} (hext : ∃ T, S' = S ++ T) {ρ : Pos} {c : Cursor} {τ : Ty}
    {c' : Cursor} (D : VWF DD S ρ c τ c') : (D.extend hext).reads = D.reads := by
  induction D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self ihfac ihself =>
    simp only [VWF.extend, VWF.reads] at ihfac ihself ⊢
    congr 1
    · congr 1
      exact congrArg _ (funext ihfac)
    · exact congrArg _ (funext ihself)

/-- Every cell a traversal reads is written. -/
theorem VWF.reads_addrs {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor} (D : VWF DD S ρ c τ c') :
    D.reads ⊆ S.addrs := by
  induction D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self ihfac ihself =>
    intro a ha
    simp only [VWF.reads, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion] at ha
    rcases ha with (rfl | ⟨j, hj⟩) | ⟨k, hk⟩
    · obtain ⟨n, hn⟩ := hread
      exact ⟨K, List.mem_of_getElem? hn⟩
    · exact ihfac j hj
    · exact ihself k hk

/-- `reads(L_u)` is the read set of any traversal from `M(L_u)` at its
position's type (lem:vwf-fun (1)). -/
theorem memberReads_of_vwf (hwf : WfDecl DD) {S : Store} (hS : WriteOnce S) {M : MEnv} (hM : MEnv.WF DD Θ M)
    {l : Loc} {c : Cursor} (hc : MRes DD Θ M l c) {τ : Ty} (hτ : PosTy DD Θ l.pos τ) {g : Cursor}
    (D : VWF DD S l.pos c τ g) : memberReads DD Θ S M l = D.reads := by
  have hG := MGet_eq hM hc
  have h : ∃ τ c', PosTy DD Θ l.pos τ ∧ Nonempty (VWF DD S l.pos (MGet DD Θ M l) τ c') :=
    ⟨τ, g, hτ, ⟨hG ▸ D⟩⟩
  have key : ∀ (τ₀ : Ty) (c₀ : Cursor) (D₀ : VWF DD S l.pos (MGet DD Θ M l) τ₀ c₀),
      PosTy DD Θ l.pos τ₀ → D₀.reads = D.reads := by
    intro τ₀ c₀ D₀ h₀
    obtain rfl := PosTy.functional h₀ hτ
    revert D₀; rw [hG]; intro D₀
    obtain ⟨rfl, hh⟩ := VWF.unique hwf hS D₀ D
    cases hh; rfl
  simp only [memberReads, dif_pos h]
  exact key _ _ _ (Classical.choose_spec (Classical.choose_spec h)).1

/-- A member traversing over `S` keeps its end cursor and its read set over an
extension of `S` that is write-once. -/
theorem endOf_reads_extend (hwf : WfDecl DD) {S S' : Store} (hext : ∃ T, S' = S ++ T) (hS : WriteOnce S)
    (hS' : WriteOnce S') {M : MEnv} (hM : MEnv.WF DD Θ M) {l : Loc} {c : Cursor} (hc : MRes DD Θ M l c)
    {τ : Ty} (hτ : PosTy DD Θ l.pos τ) {g : Cursor} (D : VWF DD S l.pos c τ g) :
    endOf DD Θ S' M l = endOf DD Θ S M l ∧ memberReads DD Θ S' M l = memberReads DD Θ S M l := by
  rw [endOf_of_vwf hwf hS hM hc hτ D, endOf_of_vwf hwf hS' hM hc hτ (D.extend hext),
    memberReads_of_vwf hwf hS hM hc hτ D, memberReads_of_vwf hwf hS' hM hc hτ (D.extend hext),
    VWF.extend_reads]
  exact ⟨rfl, rfl⟩


/-! ### The constructor's cursor sequences -/

section Seq
variable {S : Store} {ρ : Pos} {i : ℕ} {CF : Key → Option Cursor} {τ : Ty} {K : Con} {τs : List Ty}
  {m p : ℕ} {d : Fin (m + 1) → Cursor} {cj g : Fin m → Cursor} {f : Fin (p + 1) → Cursor}

/-- Along the factored stage, a key not yet replaced keeps its entry from
`d₀ = c`. -/
theorem seq_sub_later (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j)) :
    ∀ n (hn : n < m + 1) (j : ℕ), n ≤ j → (d ⟨n, hn⟩).sub ⟨K, j + 1⟩ = (d 0).sub ⟨K, j + 1⟩ := by
  intro n
  induction n with
  | zero => intro hn j _; rfl
  | succ n ih =>
    intro hn j hj
    have hn' : n < m := by omega
    have e : (⟨n + 1, hn⟩ : Fin (m + 1)) = (⟨n, hn'⟩ : Fin m).succ := rfl
    rw [e, hd, Cursor.sub_replace_ne _ _ (by simp; omega)]
    exact ih (by omega) j (by omega)

/-- Once replaced, a key keeps its new entry `g_j` through the rest of the
factored stage. -/
theorem seq_sub_done (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j))
    (j : Fin m) : ∀ n (hn : n < m + 1), j.1 < n → (d ⟨n, hn⟩).sub ⟨K, j.1 + 1⟩ = some (g j) := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro hn hjn
    have hn' : n < m := by omega
    have e : (⟨n + 1, hn⟩ : Fin (m + 1)) = (⟨n, hn'⟩ : Fin m).succ := rfl
    rw [e, hd]
    by_cases hj : j.1 = n
    · have : j = ⟨n, hn'⟩ := Fin.ext hj
      subst this
      exact Cursor.sub_replace_self _ _ _
    · rw [Cursor.sub_replace_ne _ _ (by simp; omega)]
      exact ih (by omega) (by omega)

/-- The field cursors are the start cursor's own entries. -/
theorem seq_cj (hd₀ : d 0 = .mk i CF) (hcj : ∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j))
    (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j)) (j : Fin m) :
    (Cursor.mk i CF).sub ⟨K, j.1 + 1⟩ = some (cj j) := by
  have h := Cursor.sub_of_proj (hcj j)
  have e : j.castSucc = (⟨j.1, by omega⟩ : Fin (m + 1)) := rfl
  rw [e, seq_sub_later hd j.1 (by omega) j.1 le_rfl, hd₀] at h
  exact h

/-- The self-recursive stage moves every index forward. -/
theorem seq_self_ge (self : ∀ k : Fin p, CurGe DD τ (f k.castSucc) (f k.succ)) :
    ∀ k₁ k₂ (h₁ : k₁ < p + 1) (h₂ : k₂ < p + 1), k₁ ≤ k₂ → CurGe DD τ (f ⟨k₁, h₁⟩) (f ⟨k₂, h₂⟩) := by
  intro k₁ k₂
  induction k₂ with
  | zero => intro h₁ h₂ h; obtain rfl : k₁ = 0 := by omega
            exact CurGe.refl _ _
  | succ k ih =>
    intro h₁ h₂ h
    by_cases e : k₁ = k + 1
    · subst e; exact CurGe.refl _ _
    · have hk : k < p := by omega
      have e₁ : (⟨k + 1, h₂⟩ : Fin (p + 1)) = (⟨k, hk⟩ : Fin p).succ := rfl
      have e₂ : (⟨k, hk⟩ : Fin p).castSucc = ⟨k, by omega⟩ := rfl
      have := self ⟨k, hk⟩
      rw [e₂, ← e₁] at this
      exact (ih h₁ (by omega) (by omega)).trans this


/-- The factored stage and the tag advance move every index forward (the
first two steps of `VWF.forward`, kept separate). -/
theorem seq_start_ge {i : ℕ} {CF : Key → Option Cursor} {τ : Ty} {K : Con} {τs : List Ty}
    {m p : ℕ} {d : Fin (m + 1) → Cursor} {cj g : Fin m → Cursor} {f : Fin (p + 1) → Cursor}
    (hK : InCtors DD τ K τs) (hd₀ : d 0 = .mk i CF)
    (hcj : ∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j))
    (fac : ∀ j : Fin m, CurGe DD (τs.getD j τ) (cj j) (g j))
    (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j))
    (hf₀ : f 0 = (d (Fin.last m)).tagNext) :
    CurGe DD τ (.mk i CF) (d (Fin.last m)) ∧ CurGe DD τ (d (Fin.last m)) (f 0) := by
  have hstep : ∀ n (hn : n < m + 1), CurGe DD τ (.mk i CF) (d ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have e : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
      rw [e, hd₀]; exact CurGe.refl _ _
    | succ n ih =>
      intro hn
      have hn' : n < m := by omega
      have e : (⟨n + 1, hn⟩ : Fin (m + 1)) = (⟨n, hn'⟩ : Fin m).succ := rfl
      have e' : (⟨n, hn'⟩ : Fin m).castSucc = ⟨n, by omega⟩ := rfl
      rw [e, hd, e']
      refine (ih (by omega)).trans ?_
      intro π hπ n₀ h
      cases π with
      | nil =>
        rw [Cursor.rootAt_nil] at h ⊢
        rw [Cursor.idx_replace]; exact ⟨n₀, h, le_rfl⟩
      | cons κ π₁ =>
        rw [Cursor.rootAt_cons] at h ⊢
        by_cases eκ : κ = ⟨K, n + 1⟩
        · subst eκ
          have hsub := Cursor.sub_of_proj (hcj ⟨n, hn'⟩)
          rw [e'] at hsub
          rw [hsub, Option.bind_some] at h
          rw [Cursor.sub_replace_self, Option.bind_some]
          have hπ₁ : PathOf DD (τs.getD n τ) π₁ := by
            cases hπ with
            | cons _ τj _ _ _ hty hp₁ =>
              obtain ⟨σ, σs, hc', hu, -, hj⟩ := hty
              obtain ⟨rfl, rfl⟩ := hu _ _ hK
              simp only [Nat.add_sub_cancel] at hj
              rw [List.getD_eq_getElem?_getD, hj, Option.getD_some]
              exact hp₁
          exact fac ⟨n, hn'⟩ π₁ hπ₁ n₀ h
        · rw [Cursor.sub_replace_ne _ _ eκ]
          exact ⟨n₀, h, le_rfl⟩
  refine ⟨hstep m (by omega), ?_⟩
  rw [hf₀]
  intro π hπ n₀ h
  cases π with
  | nil =>
    rw [Cursor.rootAt_nil] at h ⊢
    rw [Cursor.idx_tagNext]
    exact ⟨_, rfl, by simp at h; omega⟩
  | cons κ π₁ =>
    rw [Cursor.rootAt_cons] at h ⊢
    rw [Cursor.sub_tagNext]
    exact ⟨n₀, h, le_rfl⟩

end Seq


theorem CurGe.ix_le {τ : Ty} {c₁ c₂ : Cursor} (h : CurGe DD τ c₁ c₂) {π : Path} (hπ : PathOf DD τ π)
    {n : ℕ} (hn : c₁.rootAt π = some n) : c₁.ix π ≤ c₂.ix π := by
  obtain ⟨n', h', hle⟩ := h π hπ n hn
  simp only [Cursor.ix, hn, h', Option.getD_some]; exact hle

theorem Cursor.proj_single_of_sub {c c' : Cursor} {κ : Key} (h : c.sub κ = some c') : c.proj [κ] = some c' := by
  obtain ⟨i, s⟩ := c
  simp only [Cursor.sub] at h
  simp [Cursor.proj, h]

/-- lem:cover-datacon (Consumable-value accounting after construction). Let
`J` be a T-DataConstructor instance at destination `L^ρ`, building `K`, whose
inputs satisfy store well-formedness at `M` and `S`, with `M` of its sort,
`S` a write log at `AllocatedPositions(M)`, `M(L^ρ) = ⟨i⟩CF`, and `ρ[i]`
unwritten in `S`. Over `S⁺ = S ++ [(ρ[i], K)]`, the three consumable-value
clauses hold of `J`'s output `U'`. -/
theorem lem_cover_datacon (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A' : AEnv} {N' U' : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy} {M : MEnv}
    {S : Store} (hM : MEnv.WF DD Θ M) (hlog : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ Sg C A N U M S)
    (J : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .datacon K ⟨L, ρ⟩ vs, t⟩)
    {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF))
    (hfr : (⟨ρ, i⟩ : Addr) ∉ S.addrs) :
    SWFClaimsWalk DD Θ Sg C A' N' U' M (S ++ [(⟨ρ, i⟩, K)]) ∧
      SWFClaimsCover DD Θ Sg C A' N' U' M (S ++ [(⟨ρ, i⟩, K)]) ∧
      SWFClaimsDisjoint DD Θ Sg C A' N' U' M (S ++ [(⟨ρ, i⟩, K)]) := by
  have hS : WriteOnce S := hlog.2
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
  obtain ⟨τR, τ, τs, m, p, d, cj, g, f, ls, ls', ⟨hR, hτ, hcur, hhold, hK, hm, hp, hd₀, hcj, hfacN, hd, hf₀,
    hselfN, hl₀, hfacC, htags, hafter, hdres, hfres, hAp, hA0, hUself⟩, hU', hUfac, -, -, -⟩ :=
    lem_chain_walk_U hM hswf.constraints hswf.nursery hswf.claimsWalk J hc
  let fac := fun j => Classical.choice (hfacN j)
  let self := fun k => Classical.choice (hselfN k)
  let Dd : VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (.mk i CF) τ (f (Fin.last p)) :=
    .data ρ i CF τ K τs m p d cj g f hcur hhold hK hm hp hd₀ hcj fac hd hf₀ self
  have hPτ : PosTy DD Θ (⟨L, ρ⟩ : Loc).pos τ := ⟨τR, hR, hτ⟩
  have hend : endOf DD Θ (S ++ [(⟨ρ, i⟩, K)]) M ⟨L, ρ⟩ = f (Fin.last p) := endOf_of_vwf hwf hS' hM hc hPτ Dd
  have hrd : memberReads DD Θ (S ++ [(⟨ρ, i⟩, K)]) M ⟨L, ρ⟩ = Dd.reads :=
    memberReads_of_vwf hwf hS' hM hc hPτ Dd
  -- a member of `U` keeps its end cursor and read set over `S⁺`
  have ret : ∀ l ∈ U, endOf DD Θ (S ++ [(⟨ρ, i⟩, K)]) M l = endOf DD Θ S M l ∧
      memberReads DD Θ (S ++ [(⟨ρ, i⟩, K)]) M l = memberReads DD Θ S M l := by
    intro l hl
    obtain ⟨c, hcl, -, τl, cu, hPl, ⟨Dl⟩⟩ := hswf.claimsWalk l hl
    exact endOf_reads_extend hwf hext hS hS' hM hcl hPl Dl
  have hmem : ∀ l, l ∈ U' ↔ (l ∈ U ∧ ¬ (∃ j, 1 ≤ j ∧ j ≤ m ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩) ∧
      ¬ (∃ t, t < p ∧ l = ⟨ls' t, ρ⟩)) ∨ l = ⟨L, ρ⟩ := by
    intro l; rw [hU']
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, and_assoc]
  -- the field members: cursor, type and traversal
  have hfield : ∀ j : Fin m, (CF ⟨K, j.1 + 1⟩ = some (cj j)) ∧
      InFac DD τ ⟨K, j.1 + 1⟩ ∧ TypeOfField DD K (j.1 + 1) (τs.getD j τ) := by
    intro j
    have hs := seq_cj hd₀ hcj hd j
    simp only [Cursor.sub] at hs
    refine ⟨hs, ?_, ?_⟩
    · cases hcur with
      | mk _ _ _ fty hdom _ _ => exact (hdom _).1 (by simp [hs])
    · have hjm : j.1 < τs.length := by have := numFactored_le τs τ; omega
      obtain ⟨τs₀, τj, hK₀, h1, hj, hne⟩ : InFac DD τ ⟨K, j.1 + 1⟩ := by
        cases hcur with
        | mk _ _ _ fty hdom _ _ => exact (hdom _).1 (by simp [hs])
      refine ⟨τ, τs, hK, fun τ₂ τs₂ h₂ => ?_, by omega, ?_⟩
      · obtain ⟨rfl, rfl⟩ := InCtors.unique hwf hK h₂
        exact ⟨rfl, rfl⟩
      · simp only [Nat.add_sub_cancel]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm]; rfl
  -- the field members `L^{ρ.(K,j+1)}`: resolution, type, traversal over `S⁺`
  have hfmem : ∀ j : Fin m, MRes DD Θ M ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩ (cj j) ∧
      PosTy DD Θ (ρ.child ⟨K, j.1 + 1⟩) (τs.getD j τ) ∧
      endOf DD Θ (S ++ [(⟨ρ, i⟩, K)]) M ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩ = g j ∧
      memberReads DD Θ (S ++ [(⟨ρ, i⟩, K)]) M ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩ = (fac j).reads := by
    intro j
    obtain ⟨hs, hin, hty⟩ := hfield j
    have hT1 : TypeAt DD τ [⟨K, j.1 + 1⟩] (τs.getD j τ) := .cons _ _ _ _ _ hin hty (.nil _)
    have hres : MRes DD Θ M ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩ (cj j) :=
      MRes.extend hc hR hτ hT1.pathOf (by simp [Cursor.proj, hs])
    have hP : PosTy DD Θ (ρ.child ⟨K, j.1 + 1⟩) (τs.getD j τ) :=
      ⟨τR, hR, (hτ.append [⟨K, j.1 + 1⟩] _).2 hT1⟩
    exact ⟨hres, hP, endOf_of_vwf hwf hS' hM hres hP (fac j), memberReads_of_vwf hwf hS' hM hres hP (fac j)⟩
  -- the chain members `L'_k^ρ`
  have hcmem : ∀ k : Fin p,
      endOf DD Θ (S ++ [(⟨ρ, i⟩, K)]) M ⟨ls' k, ρ⟩ = f k.succ ∧
      memberReads DD Θ (S ++ [(⟨ρ, i⟩, K)]) M ⟨ls' k, ρ⟩ = (self k).reads := fun k =>
    ⟨endOf_of_vwf hwf hS' hM (hfres k) hPτ (self k), memberReads_of_vwf hwf hS' hM (hfres k) hPτ (self k)⟩
  -- a member of `U` reads only cells `S` wrote
  have hold : ∀ l ∈ U, memberReads DD Θ S M l ⊆ S.addrs := by
    intro l hl
    obtain ⟨c, hcl, -, τl, cu, hPl, ⟨Dl⟩⟩ := hswf.claimsWalk l hl
    rw [memberReads_of_vwf hwf hS hM hcl hPl Dl]; exact Dl.reads_addrs
  have hsubS : ∀ a, a ∈ S.addrs → a ∈ Store.addrs (S ++ [(⟨ρ, i⟩, K)]) := by
    intro a ha; simp only [Store.addrs, Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨K', h⟩ := ha; exact ⟨K', List.mem_append_left _ h⟩
  have hnew : (⟨ρ, i⟩ : Addr) ∈ Store.addrs (S ++ [(⟨ρ, i⟩, K)]) := by
    simp only [Store.addrs, Set.mem_ofPred_eq]
    exact ⟨K, List.mem_append_right _ (List.mem_singleton_self _)⟩
  -- the destination against a member of `U` outside `K_J`
  have hdestdisj : ∀ x ∈ U, (¬ ∃ j, 1 ≤ j ∧ j ≤ m ∧ x = ⟨L, ρ.child ⟨K, j⟩⟩) →
      (¬ ∃ t, t < p ∧ x = ⟨ls' t, ρ⟩) →
      Dd.reads ∩ memberReads DD Θ S M x = ∅ := by
    intro x hx hnf hnc
    ext a
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha hxa
    simp only [Dd, VWF.reads, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion] at ha
    rcases ha with (rfl | ⟨j, hj⟩) | ⟨k, hk⟩
    · exact hfr (hold x hx hxa)
    · have hne : (⟨L, ρ.child ⟨K, j.1 + 1⟩⟩ : Loc) ≠ x := fun e => hnf ⟨j.1 + 1, by omega, by omega, e.symm⟩
      have hU₁ := hUfac (j.1 + 1) (by omega) (by omega)
      have := hswf.claimsDisjoint _ hU₁ x hx hne
      rw [← (ret _ hU₁).2, (hfmem j).2.2.2] at this
      exact (Set.eq_empty_iff_forall_notMem.1 this) a ⟨hj, hxa⟩
    · have hne : (⟨ls' k, ρ⟩ : Loc) ≠ x := fun e => hnc ⟨k.1, k.2, e.symm⟩
      have hU₁ := hUself k.1 k.2
      have := hswf.claimsDisjoint _ hU₁ x hx hne
      rw [← (ret _ hU₁).2, (hcmem k).2] at this
      exact (Set.eq_empty_iff_forall_notMem.1 this) a ⟨hk, hxa⟩
  refine ⟨fun l hl => ?_, fun ρ₀ hρ₀ n hn => ?_, fun l₁ h₁ l₂ h₂ hne => ?_⟩
  · -- item 1
    rcases (hmem l).1 hl with ⟨hlU, -, -⟩ | rfl
    · obtain ⟨c, hcl, hdom, τl, cu, hPl, ⟨Dl⟩⟩ := hswf.claimsWalk l hlU
      exact ⟨c, hcl, hsubS _ hdom, τl, cu, hPl, ⟨Dl.extend hext⟩⟩
    · exact ⟨.mk i CF, hc, hnew, τ, _, hPτ, ⟨Dd⟩⟩
  · -- item 2
    have hMG : MGet DD Θ M ⟨L, ρ⟩ = .mk i CF := MGet_eq hM hc
    have hselfGe : ∀ k : Fin p, CurGe DD τ (f k.castSucc) (f k.succ) := fun k => (self k).forward.1
    have hstart := seq_start_ge (f := f) hK hd₀ hcj (fun j => (fac j).forward.1) hd hf₀
    have hdestU : (⟨L, ρ⟩ : Loc) ∈ U' := (hmem _).2 (Or.inr rfl)
    have hn' : (⟨ρ₀, n⟩ : Addr) ∈ S.addrs ∨ (ρ₀ = ρ ∧ n = i) := by
      have hn₀ : (⟨ρ₀, n⟩ : Addr) ∈ Store.addrs (S ++ [(⟨ρ, i⟩, K)]) := hn
      simp only [Store.addrs, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hn₀
      obtain ⟨K', h | ⟨h, -⟩⟩ := hn₀
      · exact Or.inl ⟨K', h⟩
      · simp only [Addr.mk.injEq] at h; exact Or.inr h
    rcases hn' with hold' | ⟨e₁, e₂⟩
    rotate_left
    · subst ρ₀; subst n
      refine ⟨⟨L, ρ⟩, hdestU, [], τ, hPτ, .nil _, by simp [Pos.extend], ?_, ?_⟩
      · rw [hMG]; simp [Cursor.ix, Cursor.rootAt_nil, Cursor.idx]
      · rw [hend]
        have := Dd.forward.2
        have h0 : (Cursor.mk i CF).idx = i := rfl
        rw [h0] at this
        simpa [Cursor.ix, Cursor.rootAt_nil] using this
    · obtain ⟨lw, hlw, π', τw, hPw, hπ', hρeq, hle, hlt⟩ := hswf.claimsCover ρ₀ hρ₀ n hold'
      by_cases hF : ∃ j, 1 ≤ j ∧ j ≤ m ∧ lw = ⟨L, ρ.child ⟨K, j⟩⟩
      · -- a field member: the destination brackets `n` at `(K,j).π'`
        obtain ⟨j, hj1, hjm, rfl⟩ := hF
        obtain ⟨j', rfl⟩ : ∃ j' : Fin m, j = j'.1 + 1 := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
        obtain ⟨hres, hP, hendj, -⟩ := hfmem j'
        obtain ⟨hs, hin, hty⟩ := hfield j'
        obtain rfl := PosTy.functional hPw hP
        have hπκ : PathOf DD τ (⟨K, j'.1 + 1⟩ :: π') := .cons _ _ _ _ hin hty hπ'
        obtain ⟨n₁, n₂, hn₁, hn₂, -, -⟩ := lem_vwf_forward (fac j') π' hπ'
        have hf0 : (f 0).rootAt (⟨K, j'.1 + 1⟩ :: π') = some n₂ := by
          have hsd : (d (Fin.last m)).sub ⟨K, j'.1 + 1⟩ = some (g j') := seq_sub_done hd j' m (by omega) j'.2
          rw [Cursor.rootAt_cons, hf₀, Cursor.sub_tagNext, hsd, Option.bind_some]
          exact hn₂
        have hge := (seq_self_ge hselfGe 0 p (by omega) (by omega) (by omega)).ix_le hπκ hf0
        refine ⟨⟨L, ρ⟩, hdestU, ⟨K, j'.1 + 1⟩ :: π', τ, hPτ, hπκ, ?_, ?_, ?_⟩
        · rw [hρeq]; simp [Pos.extend, Pos.child]
        · rw [hMG]
          have : (Cursor.mk i CF).ix (⟨K, j'.1 + 1⟩ :: π') = (cj j').ix π' := by
            simp only [Cursor.ix, Cursor.rootAt_cons, Cursor.sub, hs, Option.bind_some]
          rw [this, ← MGet_eq hM hres]; exact hle
        · rw [hend]
          have e0 : (⟨0, by omega⟩ : Fin (p + 1)) = 0 := rfl
          have el : (⟨p, by omega⟩ : Fin (p + 1)) = Fin.last p := rfl
          rw [e0, el] at hge
          have hgj : (g j').ix π' = (f 0).ix (⟨K, j'.1 + 1⟩ :: π') := by
            simp only [Cursor.ix, hf0, hn₂]
          rw [(ret _ hlw).1.symm, hendj] at hlt
          omega
      · by_cases hC : ∃ t, t < p ∧ lw = ⟨ls' t, ρ⟩
        · -- a chain member: the destination brackets `n` at `π'`
          obtain ⟨t, htp, rfl⟩ := hC
          have eτ := PosTy.functional hPw hPτ
          subst τw
          obtain ⟨n₁, -, hn₁, -, -, -⟩ := lem_vwf_forward Dd π' hπ'
          have hge₁ : CurGe DD τ (.mk i CF) (f ⟨t, by omega⟩) :=
            hstart.1.trans (hstart.2.trans (seq_self_ge hselfGe 0 t (by omega) (by omega) (by omega)))
          obtain ⟨-, n₃, -, hn₃, -, -⟩ := lem_vwf_forward (self ⟨t, htp⟩) π' hπ'
          have hge₂ := (seq_self_ge hselfGe (t + 1) p (by omega) (by omega) (by omega)).ix_le hπ' hn₃
          refine ⟨⟨L, ρ⟩, hdestU, π', τ, hPτ, hπ', hρeq, ?_, ?_⟩
          · rw [hMG]
            have h1 := hge₁.ix_le hπ' hn₁
            have h2 : (f ⟨t, by omega⟩) = MGet DD Θ M ⟨ls' t, ρ⟩ := (MGet_eq hM (hfres ⟨t, htp⟩)).symm
            rw [h2] at h1
            omega
          · rw [hend]
            have el : (⟨p, by omega⟩ : Fin (p + 1)) = Fin.last p := rfl
            rw [el] at hge₂
            rw [(ret _ hlw).1.symm, (hcmem ⟨t, htp⟩).1] at hlt
            exact lt_of_lt_of_le hlt hge₂
        · -- a retained member keeps its bracket
          exact ⟨lw, (hmem lw).2 (Or.inl ⟨hlw, hF, hC⟩), π', τw, hPw, hπ', hρeq, hle,
            by rw [(ret lw hlw).1]; exact hlt⟩
  · -- item 3
    rcases (hmem l₁).1 h₁ with ⟨hU₁, hf₁, hc₁⟩ | rfl <;> rcases (hmem l₂).1 h₂ with ⟨hU₂, hf₂, hc₂⟩ | rfl
    · rw [(ret _ hU₁).2, (ret _ hU₂).2]; exact hswf.claimsDisjoint _ hU₁ _ hU₂ hne
    · rw [(ret _ hU₁).2, hrd, Set.inter_comm]; exact hdestdisj _ hU₁ hf₁ hc₁
    · rw [(ret _ hU₂).2, hrd]; exact hdestdisj _ hU₂ hf₂ hc₂
    · exact absurd rfl hne


end SoCal

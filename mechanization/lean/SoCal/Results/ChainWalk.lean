/-
lem:chain-walk: a constructor chain determines a serialized-value traversal.
-/
import SoCal.Results.WriteOnceDatacon

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A T-DataConstructor node's own factored-field chain locations `L_j` and
self-recursive child locations `L'_t` (its constructor's `ls`, `ls'`). -/
def DNode.ctorLs : DNode DD FD → ℕ → Atom
  | .e _ _ (.tData (ls := ls) ..) => ls
  | _ => fun _ => ⟨0⟩
def DNode.ctorLs' : DNode DD FD → ℕ → Atom
  | .e _ _ (.tData (ls' := ls') ..) => ls'
  | _ => fun _ => ⟨0⟩
/-- A T-DataConstructor node's own field types `τs` (so its counts `m`, `p`). -/
def DNode.ctorTys : DNode DD FD → List Ty
  | .e _ _ (.tData (τs := τs) ..) => τs
  | _ => []

/-- lem:chain-walk with the instance's own output `U'` and its factored members in `U`
(the conjunction `lem_chain_walk` states, grouped, and two more). -/
theorem lem_chain_walk_U {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy} {M : MEnv} {S : Store}
    (hM : MEnv.WF DD Θ M) (hcr : CReal DD Θ S C M) (hnur : SWFNursery DD Θ N M S)
    (hwalk : SWFClaimsWalk DD Θ Sg C A N U M S)
    (J : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .datacon K ⟨L, ρ⟩ vs, t⟩)
    {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF)) :
    ∃ (τR τ : Ty) (τs : List Ty) (m p : ℕ) (d : Fin (m + 1) → Cursor) (cj g : Fin m → Cursor)
      (f : Fin (p + 1) → Cursor) (ls ls' : ℕ → Atom),
      (
      Θ ρ.region = some τR ∧ TypeAt DD τR ρ.path τ ∧
      IsCursor DD τ (.mk i CF) ∧ Holds (S ++ [(⟨ρ, i⟩, K)]) ρ i K ∧ InCtors DD τ K τs ∧
      m = numFactored τs τ ∧ p = τs.length - m ∧ d 0 = .mk i CF ∧
      (∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j)) ∧
      (∀ j : Fin m, Nonempty (VWF DD (S ++ [(⟨ρ, i⟩, K)]) (ρ.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j))) ∧
      (∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j)) ∧
      f 0 = (d (Fin.last m)).tagNext ∧
      (∀ k : Fin p, Nonempty (VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (f k.castSucc) τ (f k.succ))) ∧
      -- `J`'s own chain locations
      ls 0 = L ∧
      (∀ j, 1 ≤ j → j ≤ m → ∀ τj, τs[j - 1]? = some τj →
        C ⟨ls j, ρ⟩ = some (.advField ⟨ls (j - 1), ρ⟩ K j ⟨τj, ⟨L, ρ.child ⟨K, j⟩⟩⟩)) ∧
      (p > 0 → C ⟨ls' 0, ρ⟩ = some (.advTags ⟨ls m, ρ⟩ K)) ∧
      (∀ k, 1 ≤ k → k ≤ p - 1 → C ⟨ls' k, ρ⟩ = some (.after ⟨τ, ⟨ls' (k - 1), ρ⟩⟩)) ∧
      -- the sequences are `M` at the chain locations
      (∀ j : Fin (m + 1), MRes DD Θ M ⟨ls j, ρ⟩ (d j)) ∧
      (∀ k : Fin p, MRes DD Θ M ⟨ls' k, ρ⟩ (f k.castSucc)) ∧
      -- `J`'s own allocation-entry and consumable premises at those locations
      (p > 0 → AObs DD Θ A ρ (.loc ⟨ls' (p - 1), ρ⟩)) ∧
      (p = 0 → AObs DD Θ A ρ (.loc ⟨ls m, ρ⟩) ∧ (⟨ls m, ρ⟩ : Loc) ∈ N) ∧
      (∀ k, k < p → (⟨ls' k, ρ⟩ : Loc) ∈ U)) ∧
      U' = ((U \ {l | ∃ j, 1 ≤ j ∧ j ≤ m ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩}) \
        {l | ∃ t, t < p ∧ l = ⟨ls' t, ρ⟩}) ∪ {⟨L, ρ⟩} ∧
      (∀ j, 1 ≤ j → j ≤ m → (⟨L, ρ.child ⟨K, j⟩⟩ : Loc) ∈ U) ∧
      ls = (DNode.e _ _ J).ctorLs ∧ ls' = (DNode.e _ _ J).ctorLs' ∧ τs = (DNode.e _ _ J).ctorTys := by
  cases J with
  | tData _ _ _ _ _ _ _ _ _ _ τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself =>
    set m := numFactored τs τ with hmdef
    set p := τs.length - m with hpdef
    have hmf : m ≤ τs.length := numFactored_le τs τ
    have hext : ∃ T, S ++ [(⟨ρ, i⟩, K)] = S ++ T := ⟨_, rfl⟩
    -- the factored chain: `M` at each chain location
    have hdef : ∀ j, j ≤ m → MDef DD Θ M ⟨ls j, ρ⟩ := fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hl₀]; exact ⟨_, hc⟩
      · obtain ⟨c, hc', -⟩ := hnur _ (hNchain j hj0 hj); exact ⟨c, hc'⟩
    let d : Fin (m + 1) → Cursor := fun j => MGet DD Θ M ⟨ls j, ρ⟩
    have hdres : ∀ j : Fin (m + 1), MRes DD Θ M ⟨ls j, ρ⟩ (d j) :=
      fun j => MGet_spec (hdef j (by omega))
    have hd₀ : d 0 = .mk i CF := by
      show MGet DD Θ M ⟨ls 0, ρ⟩ = _
      rw [hl₀]; exact MGet_eq hM hc
    -- each factored field: constraint realization at `advanceField`
    have hstep : ∀ j : Fin m, ∃ cK g, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some cK ∧
        Nonempty (VWF DD S (ρ.child ⟨K, j.1 + 1⟩) cK (τs.getD j τ) g) ∧
        d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ g := by
      intro j
      obtain ⟨τj, hτj⟩ : ∃ τj, τs[j.1]? = some τj := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hC := hfac (j.1 + 1) (by omega) (by omega) τj (by simpa using hτj)
      have hr := ((hcr _ _ hC).2.2.2.2.2 _ _ _ _ rfl).2 (d j.succ) (d j.castSucc) (hdres j.succ)
        (by simpa using hdres j.castSucc)
      have hg : τs.getD j τ = τj := by rw [List.getD_eq_getElem?_getD, hτj, Option.getD_some]
      rw [hg]
      simpa using hr
    let cj : Fin m → Cursor := fun j => Classical.choose (hstep j)
    let g : Fin m → Cursor := fun j => Classical.choose (Classical.choose_spec (hstep j))
    have hcg : ∀ j, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j) ∧
        Nonempty (VWF DD S (ρ.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j)) ∧
        d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j) :=
      fun j => Classical.choose_spec (Classical.choose_spec (hstep j))
    -- the self-recursive children
    have hUdef : ∀ k, k < p → ∃ c, MRes DD Θ M ⟨ls' k, ρ⟩ c ∧
        ∃ τ' cu, PosTy DD Θ ρ τ' ∧ Nonempty (VWF DD S ρ c τ' cu) := fun k hk => by
      obtain ⟨c, hc', -, τ', cu, hpt, hD⟩ := hwalk _ (hUself k hk)
      exact ⟨c, hc', τ', cu, hpt, hD⟩
    have hPT : ∀ τ', PosTy DD Θ ρ τ' → τ' = τ := fun τ' ⟨τR', hR', hτ''⟩ => by
      rw [hR] at hR'; cases hR'; exact hτ''.functional hτ
    have hlastT : 0 < p → ∃ c cu, MRes DD Θ M ⟨ls' (p - 1), ρ⟩ c ∧ Nonempty (VWF DD S ρ c τ cu) :=
      fun hp0 => by
        obtain ⟨c, hck, τ', cu, hpt, hD⟩ := hUdef (p - 1) (by omega)
        obtain rfl := hPT τ' hpt
        exact ⟨c, cu, hck, hD⟩
    open Classical in
    let fend : Cursor :=
      if h : 0 < p then Classical.choose (Classical.choose_spec (hlastT h)) else .mk 0 fun _ => none
    let f : Fin (p + 1) → Cursor := fun k =>
      if k.1 = 0 then (d (Fin.last m)).tagNext else if k.1 < p then MGet DD Θ M ⟨ls' k, ρ⟩ else fend
    have hf₀ : f 0 = (d (Fin.last m)).tagNext := by simp [f]
    -- `M(L'_t) = f_t`
    have hfres : ∀ k : Fin p, MRes DD Θ M ⟨ls' k, ρ⟩ (f k.castSucc) := by
      rintro ⟨k, hk⟩
      obtain ⟨c, hck, -⟩ := hUdef k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · -- the tag advance: `M(L'_0) = tagNext(d_m)`
        have hC := htags hk
        have := ((hcr _ _ hC).2.2.2.1 _ _ rfl).2 c (d (Fin.last m)) hck (hdres (Fin.last m))
        rw [this] at hck
        have e : f (Fin.castSucc ⟨0, hk⟩) = (d (Fin.last m)).tagNext := by simp [f]
        rw [e]; exact hck
      · have e : f (Fin.castSucc ⟨k, hk⟩) = MGet DD Θ M ⟨ls' k, ρ⟩ := by
          simp [f, Nat.pos_iff_ne_zero.1 hk0, hk]
        rw [e]; exact MGet_spec ⟨c, hck⟩
    have hself : ∀ k : Fin p, Nonempty (VWF DD S ρ (f k.castSucc) τ (f k.succ)) := by
      intro k
      by_cases hlast : k.1 + 1 < p
      · -- an `after` link: constraint realization
        have hC := hafter (k.1 + 1) (by omega) (by omega)
        have e₁ : f k.succ = MGet DD Θ M ⟨ls' (k.1 + 1), ρ⟩ := by simp [f, hlast]
        obtain ⟨c, hck, -⟩ := hUdef (k.1 + 1) hlast
        have := ((hcr _ _ hC).2.2.2.2.1 _ rfl).2 (f k.succ) (f k.castSucc)
          (by rw [e₁]; exact MGet_spec ⟨c, hck⟩) (by simpa using hfres k)
        simpa using this
      · -- the last child: clause 5(a)'s own traversal
        have hkp : k.1 + 1 = p := by omega
        have hp0 : 0 < p := by omega
        have hs := Classical.choose_spec (Classical.choose_spec (hlastT hp0))
        have e₁ : f k.succ = fend := by simp [f, hkp]
        have e₂ : fend = Classical.choose (Classical.choose_spec (hlastT hp0)) := by simp [fend, hp0]
        have hfk := hfres k
        have hk' : (k : ℕ) = p - 1 := by omega
        rw [hk'] at hfk
        have ec := MRes.functional hM hs.1 hfk
        rw [e₁, e₂, ← ec]
        exact hs.2
    refine ⟨τR, τ, τs, m, p, d, cj, g, f, ls, ls', ⟨hR, hτ, MRes.isCursor hM hc hR hτ,
      ⟨S.length, by simp⟩, hK, rfl, rfl, hd₀, fun j => (hcg j).1,
      fun j => let ⟨D⟩ := (hcg j).2.1; ⟨D.extend hext⟩, fun j => (hcg j).2.2, hf₀,
      fun k => let ⟨D⟩ := hself k; ⟨D.extend hext⟩, hl₀, hfac, htags, hafter, hdres, hfres, hAentry.1,
      hAentry.2, hUself⟩, rfl, hUfac, rfl, rfl, rfl⟩

/-- lem:chain-walk (A constructor chain determines a serialized-value
traversal). Let `J` be a T-DataConstructor instance at destination `L^{R.π}`
building `K`, whose inputs are a configuration's, where clauses swf:constraints,
swf:nursery and swf:claims-walk hold, `M` is of its sort, and
`M(L^{R.π}) = ⟨i⟩CF`. Let `S'' = S ++ [(R.π[i], K)]`. Then VWF-Data's premises
all hold over `S''` at `R.π`, from `⟨i⟩CF`, at `typeAt(τ_R, π)`, reading `K`
and the counts `m = numFactored` and `p` of `J`, with factored sequence `d` and
self-recursive sequence `f` satisfying `M(L_j^{R.π}) = d_j` (`0 ≤ j ≤ m`) and
`M(L'^{R.π}_t) = f_t` (`0 ≤ t ≤ p-1`); so the VWF-Data instance they make
exists (`chainWalk_instance`). `⊢wfdecl` and the write-log condition on `S`
are not needed (stronger): the traversals carry to any extension of `S`
(`VWF.extend`). -/
theorem lem_chain_walk {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy} {M : MEnv} {S : Store}
    (hM : MEnv.WF DD Θ M) (hcr : CReal DD Θ S C M) (hnur : SWFNursery DD Θ N M S)
    (hwalk : SWFClaimsWalk DD Θ Sg C A N U M S)
    (J : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .datacon K ⟨L, ρ⟩ vs, t⟩)
    {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF)) :
    ∃ (τR τ : Ty) (τs : List Ty) (m p : ℕ) (d : Fin (m + 1) → Cursor) (cj g : Fin m → Cursor)
      (f : Fin (p + 1) → Cursor) (ls ls' : ℕ → Atom),
      Θ ρ.region = some τR ∧ TypeAt DD τR ρ.path τ ∧
      IsCursor DD τ (.mk i CF) ∧ Holds (S ++ [(⟨ρ, i⟩, K)]) ρ i K ∧ InCtors DD τ K τs ∧
      m = numFactored τs τ ∧ p = τs.length - m ∧ d 0 = .mk i CF ∧
      (∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j)) ∧
      (∀ j : Fin m, Nonempty (VWF DD (S ++ [(⟨ρ, i⟩, K)]) (ρ.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j))) ∧
      (∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j)) ∧
      f 0 = (d (Fin.last m)).tagNext ∧
      (∀ k : Fin p, Nonempty (VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (f k.castSucc) τ (f k.succ))) ∧
      -- `J`'s own chain locations
      ls 0 = L ∧
      (∀ j, 1 ≤ j → j ≤ m → ∀ τj, τs[j - 1]? = some τj →
        C ⟨ls j, ρ⟩ = some (.advField ⟨ls (j - 1), ρ⟩ K j ⟨τj, ⟨L, ρ.child ⟨K, j⟩⟩⟩)) ∧
      (p > 0 → C ⟨ls' 0, ρ⟩ = some (.advTags ⟨ls m, ρ⟩ K)) ∧
      (∀ k, 1 ≤ k → k ≤ p - 1 → C ⟨ls' k, ρ⟩ = some (.after ⟨τ, ⟨ls' (k - 1), ρ⟩⟩)) ∧
      -- the sequences are `M` at the chain locations
      (∀ j : Fin (m + 1), MRes DD Θ M ⟨ls j, ρ⟩ (d j)) ∧
      (∀ k : Fin p, MRes DD Θ M ⟨ls' k, ρ⟩ (f k.castSucc)) ∧
      -- `J`'s own allocation-entry and consumable premises at those locations
      (p > 0 → AObs DD Θ A ρ (.loc ⟨ls' (p - 1), ρ⟩)) ∧
      (p = 0 → AObs DD Θ A ρ (.loc ⟨ls m, ρ⟩) ∧ (⟨ls m, ρ⟩ : Loc) ∈ N) ∧
      (∀ k, k < p → (⟨ls' k, ρ⟩ : Loc) ∈ U) ∧
      -- and they are `J`'s own (its constructor's chain and child locations)
      ls = (DNode.e _ _ J).ctorLs ∧ ls' = (DNode.e _ _ J).ctorLs' ∧ τs = (DNode.e _ _ J).ctorTys :=
  by
  obtain ⟨τR, τ, τs, m, p, d, cj, g, f, ls, ls', h, -, -, e, e', e''⟩ := lem_chain_walk_U hM hcr hnur hwalk J hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22⟩ := h
  exact ⟨τR, τ, τs, m, p, d, cj, g, f, ls, ls', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, e, e', e''⟩

/-- The VWF-Data instance lem:chain-walk assembles. -/
theorem chainWalk_instance {S : Store} {ρ : Pos} {i : ℕ} {CF : Key → Option Cursor} {τ : Ty} {K : Con}
    {τs : List Ty} {m p : ℕ} {d : Fin (m + 1) → Cursor} {cj g : Fin m → Cursor} {f : Fin (p + 1) → Cursor}
    (hc : IsCursor DD τ (.mk i CF)) (hread : Holds S ρ i K) (hK : InCtors DD τ K τs)
    (hm : m = numFactored τs τ) (hp : p = τs.length - m) (hd₀ : d 0 = .mk i CF)
    (hcj : ∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j))
    (fac : ∀ j : Fin m, Nonempty (VWF DD S (ρ.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j)))
    (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j))
    (hf₀ : f 0 = (d (Fin.last m)).tagNext)
    (self : ∀ k : Fin p, Nonempty (VWF DD S ρ (f k.castSucc) τ (f k.succ))) :
    Nonempty (VWF DD S ρ (.mk i CF) τ (f (Fin.last p))) :=
  ⟨.data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj (fun j => Classical.choice (fac j)) hd hf₀
    (fun k => Classical.choice (self k))⟩

end SoCal

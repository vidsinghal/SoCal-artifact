/-
lem:preservation-ca, step 2b (typing, the substitutions): lem:subst-val
applied once per pattern variable, at the location value of its (renamed)
binder, typed by T-Concrete-Loc against the complete-location set. Each
application's hypotheses are discharged at the derivation it is applied to.
-/
import SoCal.Results.CaseRename
import SoCal.Results.SubstVal
import SoCal.Results.Coherent

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem TEnv.extend_update_comm : ∀ (Γ : TEnv) (x : Var) (t : LTy) (bs : List (Var × LTy)),
    x ∉ bs.map Prod.fst →
    TEnv.extend (Function.update Γ x (some t)) bs = Function.update (TEnv.extend Γ bs) x (some t)
  | Γ, x, t, [], _ => rfl
  | Γ, x, t, (y, u) :: bs, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [TEnv.extend]
    rw [Function.update_comm h.1, TEnv.extend_update_comm _ x t bs h.2]

theorem TEnv.extend_apply : ∀ (Γ : TEnv) (bs : List (Var × LTy)) (z : Var) (u : LTy),
    TEnv.extend Γ bs z = some u → Γ z = some u ∨ (z, u) ∈ bs
  | Γ, [], z, u, h => Or.inl h
  | Γ, (y, v) :: bs, z, u, h => by
    rcases TEnv.extend_apply _ bs z u h with h | h
    · by_cases hz : z = y
      · subst hz; simp only [Function.update_self, Option.some.injEq] at h; subst h
        exact Or.inr List.mem_cons_self
      · rw [Function.update_of_ne hz] at h; exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- lem:subst-val along the pattern's variables, each at its binder's location
value. -/
theorem HasType.substSeq : ∀ (bs : List (Var × LTy)) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {A' : AEnv} {N' U' : LocSet} {e : Expr} {t : LTy},
    HasType DD FD Θ ⟨TEnv.extend Γ bs, Sg, C, A, N, U, A', N', U', e, t⟩ →
    (bs.map Prod.fst).Nodup → (∀ b ∈ bs, b.2.loc ∈ Sg) →
    (∀ b ∈ bs, ∃ τR, Θ b.2.loc.pos.region = some τR ∧ TypeAt DD τR b.2.loc.pos.path b.2.ty) →
    LocsIn Γ Sg →
    Nonempty (HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U',
      e.substAll (bs.map Prod.fst) (bs.map fun b => .locval b.2.loc), t⟩)
  | [], _, _, _, _, _, _, _, _, _, _, _, D, _, _, _, _ => ⟨D⟩
  | (x, t₀) :: rest, Γ, Sg, C, A, N, U, A', N', U', e, t, D, hnd, hin, hty, hΓ => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hD : HasType DD FD Θ ⟨Function.update (TEnv.extend Γ rest) x (some t₀), Sg, C, A, N, U, A', N',
        U', e, t⟩ := D.cast (by simp only [TEnv.extend]; rw [TEnv.extend_update_comm _ x t₀ rest hnd.1])
    obtain ⟨τR, hR, hτ⟩ := hty (x, t₀) List.mem_cons_self
    have Dv : HasType DD FD Θ ⟨TEnv.extend Γ rest, Sg, C, A, N, U, A, N, U, .val (.locval t₀.loc),
        ⟨t₀.ty, t₀.loc⟩⟩ :=
      .tLoc _ _ _ _ _ _ t₀.ty τR t₀.loc (hin (x, t₀) List.mem_cons_self) hR hτ
    have hΓ' : LocsIn (TEnv.extend Γ rest) Sg := by
      intro z u hz
      rcases TEnv.extend_apply Γ rest z u hz with h | h
      · exact hΓ z u h
      · exact hin (z, u) (List.mem_cons_of_mem _ h)
    obtain ⟨D₁⟩ := lem_subst_val hD Dv hΓ'
    exact HasType.substSeq rest D₁ hnd.2 (fun b hb => hin b (List.mem_cons_of_mem _ hb))
      (fun b hb => hty b (List.mem_cons_of_mem _ hb)) hΓ

/-! ### Helpers for the assembly -/

theorem TEnv.mapAtom_update (g : Atom → Atom) (Γ : TEnv) (x : Var) (t : LTy) :
    TEnv.mapAtom g (Function.update Γ x (some t)) =
      Function.update (TEnv.mapAtom g Γ) x (some (t.mapLoc (Loc.mapAtom g))) := by
  funext y
  by_cases hy : y = x
  · subst hy; simp [TEnv.mapAtom]
  · simp [TEnv.mapAtom, Function.update_of_ne hy]

theorem TEnv.mapAtom_extend (g : Atom → Atom) : ∀ (Γ : TEnv) (bs : List (Var × LTy)),
    TEnv.mapAtom g (TEnv.extend Γ bs) =
      TEnv.extend (TEnv.mapAtom g Γ) (bs.map fun b => (b.1, b.2.mapLoc (Loc.mapAtom g)))
  | Γ, [] => rfl
  | Γ, (x, t) :: bs => by
    simp only [TEnv.extend, List.map_cons]
    rw [TEnv.mapAtom_extend g _ bs, TEnv.mapAtom_update]

theorem TEnv.mapAtom_self {g : Atom → Atom} {Γ : TEnv} (h : ∀ a ∈ Γ.atoms, g a = a) :
    TEnv.mapAtom g Γ = Γ := by
  funext x
  cases hx : Γ x with
  | none => simp [TEnv.mapAtom, hx]
  | some t =>
    have ha := h t.loc.atom ⟨x, t, hx, rfl⟩
    cases t with
    | mk ty l => cases l; simp_all [TEnv.mapAtom, LTy.mapLoc, Loc.mapAtom]

/-- The simultaneous renaming at the `h`-th renamed atom is the `h`-th fresh
atom, the renamed atoms being distinct. -/
theorem Atom.renameVec_at : ∀ (Ls Lfs : List Atom), Ls.Nodup → Ls.length = Lfs.length →
    ∀ h (hh : h < Ls.length), Atom.renameVec (Ls.zip Lfs) Ls[h] = Lfs.getD h ⟨0⟩
  | L :: Ls, Lf :: Lfs, hnd, hl, 0, _ => by simp [Atom.renameVec]
  | L :: Ls, Lf :: Lfs, hnd, hl, h + 1, hh => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hh' : h < Ls.length := by simpa using hh
    have hne : ¬ (L = Ls[h]) := fun he => (List.nodup_cons.1 hnd).1 (he ▸ List.getElem_mem hh')
    have := Atom.renameVec_at Ls Lfs (List.nodup_cons.1 hnd).2 hl h hh'
    simpa [Atom.renameVec, List.find?_cons, hne] using this
  | [], _, _, _, _, hh => by simp at hh
  | _ :: _, [], _, hl, _, _ => by simp at hl

/-- A pattern binder's located type is coherent: the scrutinee's own, one key
below for a factored field, at the scrutinee's position for a self-recursive
one (item 3 of `⊢data`, `numFactored_split`). -/
theorem case_binder_typed {DD : Decls} {Θ : Theta} (hwf : WfDecl DD) {τ : Ty} {K : Con} {τs : List Ty}
    (hK : InCtors DD τ K τs) {ρs : Pos} {τR : Ty} (hR : Θ ρs.region = some τR)
    (hτ : TypeAt DD τR ρs.path τ) {i : ℕ} (hi : i < τs.length) :
    ∃ τR', Θ (casePos ρs K (numFactored τs τ) i).region = some τR' ∧
      TypeAt DD τR' (casePos ρs K (numFactored τs τ) i).path τs[i] := by
  obtain ⟨hlt, hge⟩ := numFactored_split hwf hK hi
  unfold casePos
  split_ifs with h
  · refine ⟨τR, hR, (hτ.append [⟨K, i + 1⟩] τs[i]).2 ?_⟩
    have hfield : TypeOfField DD K (i + 1) τs[i] :=
      ⟨τ, τs, hK, fun τ₂ τs₂ h₂ => (InCtors.unique hwf h₂ hK), by omega,
        by simp [List.getElem?_eq_getElem hi]⟩
    exact .cons _ _ _ _ _ ⟨τs, τs[i], hK, by simp, by simp [List.getElem?_eq_getElem hi], hlt h⟩
      hfield (.nil _)
  · rw [hge (by omega)]; exact ⟨τR, hR, hτ⟩

end SoCal

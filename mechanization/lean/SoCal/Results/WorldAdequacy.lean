/-
lem:world-adequacy (Region-environment adequacy after reduction).

Adequacy for `S;M;e` and for the declarations is `Adequate` at `rtScope S M e`,
read with binders: the store's and location map's regions and the
schemes' are covered at declared types, the term and every declaration body are
adequate (`Expr.Adeq`), and the schemes agree with `Θ` (`Adequate.rt_iff`).
The whole reduct is the context's part and the contractum's
(`Expr.adeq_fill`); each basic case gives `Θ ⊑ Θ''` and adequacy at the
contractum. A region `Θ''` adds (D-LetRegion's fresh `R_f`) is bound neither in
the whole term nor in a declaration body, so adequacy of the rest is kept
(`Expr.adeq_mono`, lem:world-weaken's side condition).
-/
import SoCal.Results.OpenSyntax
import SoCal.Results.PreservationLR
import SoCal.Results.PreservationCA
import SoCal.Results.ApAdequacy
import SoCal.Results.PreservationLT
import SoCal.Results.PreservationAP

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The runtime state's scope: the term, the store, the location map. -/
def rtScope (S : Store) (M : MEnv) (e : Expr) : AdeqScope := { subjects := [e], stores := [S], menvs := [M] }

/-- The free regions of the runtime state: the store's, the location map's and
the schemes'. -/
def rtRegions (FD : List FunDecl) (S : Store) (M : MEnv) : Set Region :=
  {R | R ∈ S.regions ∨ R ∈ MEnv.regions M ∨ R ∈ locRegions (FD.flatMap (·.scheme.locs))}

/-- Adequacy at the runtime scope, unfolded. -/
theorem Adequate.rt_iff {S : Store} {M : MEnv} {e : Expr} :
    Adequate DD FD Θ (rtScope S M e) ↔
      (∀ R ∈ rtRegions FD S M, ∃ τ, Θ R = some τ ∧ Declared DD τ) ∧ Expr.Adeq DD Θ e ∧
      (∀ fd ∈ FD, Expr.Adeq DD Θ fd.body) ∧
      (∀ fd ∈ FD, (∀ t ∈ fd.scheme.args, Θ t.loc.pos.region = some t.ty) ∧
        Θ fd.scheme.res.loc.pos.region = some fd.scheme.res.ty) := by
  have hc : ∀ R, R ∈ (rtScope S M e).compRegions FD ↔ R ∈ rtRegions FD S M := by
    intro R
    simp [AdeqScope.compRegions, rtScope, rtRegions]
  constructor
  · rintro ⟨-, -, ⟨h3, h3'⟩, -, h5, -, -, h8, -⟩
    exact ⟨fun R hR => h8 R ((hc R).2 hR), h3 e (by simp [rtScope]), h3', h5⟩
  · rintro ⟨h8, he, hb, h5⟩
    refine ⟨fun R hR => ?_, fun b hb' => by simp [rtScope] at hb', ⟨fun e' he' => ?_, hb⟩,
      fun Rτ hRτ => by obtain ⟨C, hC, -⟩ := hRτ; simp [rtScope] at hC, h5, fun b hb' => by simp [rtScope] at hb',
      fun t ht => ?_, fun R hR => h8 R ((hc R).1 hR), fun b hb' => by simp [rtScope] at hb'⟩
    · obtain ⟨τ, hτ, -⟩ := h8 R ((hc R).1 hR); simp [hτ]
    · simp only [rtScope, List.mem_singleton] at he'; subst he'; exact he
    · rcases ht with ⟨Γ, hΓ, -⟩ | ⟨C, hC, -⟩ | ht
      · simp [rtScope] at hΓ
      · simp [rtScope] at hC
      · simp [rtScope] at ht

theorem LTy.coherent_mono {Θ Θ' : Theta} (hle : ThetaLe Θ Θ') {t : LTy} (h : t.Coherent DD Θ) :
    t.Coherent DD Θ' := by
  obtain ⟨τR, hR, hp, ht⟩ := h
  exact ⟨τR, hle _ _ hR, hp, ht⟩

theorem ThetaLe.refl' (Θ : Theta) : ThetaLe Θ Θ := fun _ _ h => h

/-! ### Adequacy at an extension of `Θ` -/

section Mono
variable {Θ Θ' : Theta}

theorem LocAdeq.mono (hle : Theta.Ext Θ Θ') {l : Loc} (h : LocAdeq DD Θ l) : LocAdeq DD Θ' l := by
  obtain ⟨τ, hτ, hd⟩ := h; exact ⟨τ, hle _ _ hτ, hd⟩

theorem LTyAdeq.mono (hle : Theta.Ext Θ Θ') {t : LTy} (h : LTyAdeq DD Θ t) : LTyAdeq DD Θ' t := by
  obtain ⟨h₁, τR, hθ, hp, ht⟩ := h; exact ⟨h₁.mono hle, τR, hle _ _ hθ, hp, ht⟩

theorem ValAdeq.mono (hle : Theta.Ext Θ Θ') {v : Val} (h : ValAdeq DD Θ v) : ValAdeq DD Θ' v := by
  cases v with
  | var => trivial
  | locval l => exact LocAdeq.mono hle h

theorem LocExprAdeq.mono (hle : Theta.Ext Θ Θ') {le : LocExpr} (h : LocExprAdeq DD Θ le) :
    LocExprAdeq DD Θ' le := by
  cases le with
  | start R τ => exact ⟨hle _ _ h.1, h.2⟩
  | advTags l K => exact LocAdeq.mono hle h
  | after t => exact LTyAdeq.mono hle h
  | advField l K j t => exact ⟨LocAdeq.mono hle h.1, LTyAdeq.mono hle h.2⟩

end Mono

mutual
/-- Adequacy at an extension of `Θ` that adds no region the term binds (lem:world-weaken's
side condition; `R ∉ dom Θ` at a `letregion` is not monotone in `Θ`). -/
theorem Expr.adeq_mono : ∀ (e : Expr) {Θ Θ' : Theta}, Theta.Ext Θ Θ' →
    (∀ R, Θ R = none → (Θ' R).isSome → R ∉ e.boundRegions) → Expr.Adeq DD Θ e → Expr.Adeq DD Θ' e
  | .val v, _, _, hle, _, h => ValAdeq.mono hle h
  | .app _ ls vs, _, _, hle, _, h =>
    ⟨fun l hl => LocAdeq.mono hle (h.1 l hl), fun v hv => ValAdeq.mono hle (h.2 v hv)⟩
  | .datacon _ l vs, _, _, hle, _, h => ⟨LocAdeq.mono hle h.1, fun v hv => ValAdeq.mono hle (h.2 v hv)⟩
  | .letE _ t e₁ e₂, _, _, hle, hnew, h =>
    ⟨LTyAdeq.mono hle h.1,
      Expr.adeq_mono e₁ hle (fun R h₁ h₂ hb => hnew R h₁ h₂ (by
        simp only [Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append]
        exact Or.inl hb)) h.2.1,
      Expr.adeq_mono e₂ hle (fun R h₁ h₂ hb => hnew R h₁ h₂ (by
        simp only [Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append]
        exact Or.inr hb)) h.2.2⟩
  | .letloc l le e, _, _, hle, hnew, h =>
    ⟨LocAdeq.mono hle h.1, LocExprAdeq.mono hle h.2.1,
      Expr.adeq_mono e hle (fun R h₁ h₂ hb => hnew R h₁ h₂ (by
        simpa [Expr.boundRegions, Expr.regionBinders] using hb)) h.2.2⟩
  | .letregion R₀ τ e, Θ, Θ', hle, hnew, h => by
    obtain ⟨hdom, hd, hb⟩ := h
    have hdom' : Θ' R₀ = none := by
      cases h' : Θ' R₀ with
      | none => rfl
      | some τ' =>
        exact absurd (by simp [Expr.boundRegions, Expr.regionBinders])
          (hnew R₀ hdom (by rw [h']; rfl))
    refine ⟨hdom', hd, Expr.adeq_mono e (fun r τ' hr => ?_) (fun R h₁ h₂ hbnd => ?_) hb⟩
    · by_cases hrR : r = R₀
      · subst hrR; simpa using hr
      · rw [Function.update_of_ne hrR] at hr ⊢; exact hle _ _ hr
    · have hR₀ : R ≠ R₀ := fun he => by subst he; simp at h₁
      rw [Function.update_of_ne hR₀] at h₁ h₂
      exact hnew R h₁ h₂ (by
        simp only [Expr.boundRegions, Expr.regionBinders, List.map_cons, List.mem_cons]
        exact Or.inr hbnd)
  | .case v ps, _, _, hle, hnew, h =>
    ⟨ValAdeq.mono hle h.1, Pat.listAdeq_mono ps hle (fun R h₁ h₂ hb => hnew R h₁ h₂ (by
      simpa [Expr.boundRegions, Expr.regionBinders] using hb)) h.2⟩
theorem Pat.listAdeq_mono : ∀ (ps : List Pat) {Θ Θ' : Theta}, Theta.Ext Θ Θ' →
    (∀ R, Θ R = none → (Θ' R).isSome → R ∉ (Pat.listRegionBinders ps).map Prod.fst) →
    Pat.listAdeq DD Θ ps → Pat.listAdeq DD Θ' ps
  | [], _, _, _, _, _ => trivial
  | .mk K bs e :: ps, _, _, hle, hnew, h =>
    ⟨⟨fun b hb => LTyAdeq.mono hle (h.1.1 b hb),
      Expr.adeq_mono e hle (fun R h₁ h₂ hb => hnew R h₁ h₂ (by
        simp only [Pat.listRegionBinders, Pat.regionBinders, List.map_append, List.mem_append]
        exact Or.inl hb)) h.1.2⟩,
      Pat.listAdeq_mono ps hle (fun R h₁ h₂ hb => hnew R h₁ h₂ (by
        simp only [Pat.listRegionBinders, Pat.regionBinders, List.map_append, List.mem_append]
        exact Or.inr hb)) h.2⟩
end

/-! ### The context -/

theorem Expr.adeq_sub (E : Ctx) {r : Expr} (h : Expr.Adeq DD Θ (E.fill r)) : Expr.Adeq DD Θ r := by
  induction E with
  | hole => exact h
  | letC x t E e₂ ih => exact ih h.2.1

theorem Ctx.boundRegions_sub (E : Ctx) (a : Expr) {R : Region} (h : R ∈ Ctx.boundRegions E) :
    R ∈ (E.fill a).boundRegions := (Ctx.boundRegions_fill E a).2 (Or.inr h)

/-- The whole reduct: the context's part is adequate at `Θ` and so at `Θ''`
(no region `Θ''` adds is bound in it), the contractum at `Θ''`. -/
theorem Expr.adeq_fill (E : Ctx) {Θ'' : Theta} (hle : Theta.Ext Θ Θ'') {r r'' : Expr}
    (hnew : ∀ R, Θ R = none → (Θ'' R).isSome → R ∉ (E.fill r).boundRegions)
    (h : Expr.Adeq DD Θ (E.fill r)) (h'' : Expr.Adeq DD Θ'' r'') : Expr.Adeq DD Θ'' (E.fill r'') := by
  induction E with
  | hole => exact h''
  | letC x t E e₂ ih =>
    obtain ⟨ht, h₁, h₂⟩ := h
    refine ⟨LTyAdeq.mono hle ht, ih (fun R h₁ h₂ hb => hnew R h₁ h₂ ?_) h₁,
      Expr.adeq_mono e₂ hle (fun R h₁ h₂ hb => hnew R h₁ h₂ ?_) h₂⟩
    · simp only [Ctx.fill, Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append]
      exact Or.inl hb
    · simp only [Ctx.fill, Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append]
      exact Or.inr hb

/-! ### Opening -/

mutual
/-- A region `Θ` keys is bound by no `letregion` of a term adequate at `Θ`
(T-LetRegion's side condition, read by adequacy at each binder). -/
theorem Expr.adeq_not_bound : ∀ (e : Expr) {Θ : Theta} {R : Region}, Expr.Adeq DD Θ e →
    (Θ R).isSome → R ∉ e.boundRegions
  | .val _, _, _, _, _ => by simp [Expr.boundRegions, Expr.regionBinders]
  | .app _ _ _, _, _, _, _ => by simp [Expr.boundRegions, Expr.regionBinders]
  | .datacon _ _ _, _, _, _, _ => by simp [Expr.boundRegions, Expr.regionBinders]
  | .letE _ _ e₁ e₂, _, _, h, hR => by
    simp only [Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append, not_or]
    exact ⟨Expr.adeq_not_bound e₁ h.2.1 hR, Expr.adeq_not_bound e₂ h.2.2 hR⟩
  | .letloc _ _ e, _, _, h, hR => by
    simp only [Expr.boundRegions, Expr.regionBinders]
    exact Expr.adeq_not_bound e h.2.2 hR
  | .letregion R' τ e, Θ, R, h, hR => by
    simp only [Expr.boundRegions, Expr.regionBinders, List.map_cons, List.mem_cons, not_or]
    have hne : R ≠ R' := fun he => by rw [he, h.1] at hR; cases hR
    exact ⟨hne, Expr.adeq_not_bound e h.2.2 (by rw [Function.update_of_ne hne]; exact hR)⟩
  | .case _ ps, _, _, h, hR => by
    simp only [Expr.boundRegions, Expr.regionBinders]
    exact Pat.listAdeq_not_bound ps h.2 hR
theorem Pat.listAdeq_not_bound : ∀ (ps : List Pat) {Θ : Theta} {R : Region}, Pat.listAdeq DD Θ ps →
    (Θ R).isSome → R ∉ (Pat.listRegionBinders ps).map Prod.fst
  | [], _, _, _, _ => by simp [Pat.listRegionBinders]
  | .mk K bs e :: ps, _, _, h, hR => by
    simp only [Pat.listRegionBinders, Pat.regionBinders, List.map_append, List.mem_append, not_or]
    exact ⟨Expr.adeq_not_bound e h.1.2 hR, Pat.listAdeq_not_bound ps h.2 hR⟩
end

mutual
/-- Adequacy is kept by atom opening: it moves no position, and the bare
regions and binders are untouched. -/
theorem Expr.adeq_openAtoms : ∀ (e : Expr) (ps : List (Atom × Atom)) {Θ : Theta},
    Expr.Adeq DD Θ e → Expr.Adeq DD Θ (e.openAtoms ps)
  | .val v, _, _, h => ValAdeq.mapPos (f := Loc.mapAtom _) (fun _ => rfl) h
  | .app _ ls vs, _, _, h =>
    ⟨fun l' hl' => by
        obtain ⟨l, hlm, rfl⟩ := List.mem_map.1 hl'
        exact LocAdeq.mapPos (f := Loc.mapAtom _) (fun _ => rfl) (h.1 l hlm),
      fun v' hv' => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
        exact ValAdeq.mapPos (f := Loc.mapAtom _) (fun _ => rfl) (h.2 v hv)⟩
  | .datacon _ l vs, _, _, h =>
    ⟨LocAdeq.mapPos (f := Loc.mapAtom _) (fun _ => rfl) h.1, fun v' hv' => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
        exact ValAdeq.mapPos (f := Loc.mapAtom _) (fun _ => rfl) (h.2 v hv)⟩
  | .letE _ t e₁ e₂, ps, _, h =>
    ⟨LTyAdeq.mapPos (f := Loc.mapAtom _) (fun _ => rfl) h.1, Expr.adeq_openAtoms e₁ ps h.2.1,
      Expr.adeq_openAtoms e₂ ps h.2.2⟩
  | .letloc l le e, _, _, h =>
    ⟨h.1, LocExprAdeq.mapPos (f := Loc.mapAtom _) (fun _ => rfl) h.2.1, Expr.adeq_openAtoms e _ h.2.2⟩
  | .letregion R τ e, ps, _, h => ⟨h.1, h.2.1, Expr.adeq_openAtoms e ps h.2.2⟩
  | .case v pats, ps, _, h =>
    ⟨ValAdeq.mapPos (f := Loc.mapAtom _) (fun _ => rfl) h.1, Pat.listAdeq_openAtoms pats ps h.2⟩
theorem Pat.listAdeq_openAtoms : ∀ (pats : List Pat) (ps : List (Atom × Atom)) {Θ : Theta},
    Pat.listAdeq DD Θ pats → Pat.listAdeq DD Θ (Pat.listOpenAtoms ps pats)
  | [], _, _, _ => trivial
  | .mk K bs e :: pats, ps, _, h => ⟨⟨h.1.1, Expr.adeq_openAtoms e _ h.1.2⟩, Pat.listAdeq_openAtoms pats ps h.2⟩
end

/-! ### The basic cases -/

section Basic
variable {S : Store} {M : MEnv}

/-- Adequacy at a contractum at the same `Θ`, the runtime state growing only
at declared regions. -/
theorem Adequate.rt_same {S'' : Store} {M'' : MEnv} {r r'' : Expr}
    (h : Adequate DD FD Θ (rtScope S M r)) (h'' : Expr.Adeq DD Θ r'')
    (hreg : ∀ R, R ∈ S''.regions ∨ R ∈ MEnv.regions M'' →
      R ∈ S.regions ∨ R ∈ MEnv.regions M ∨ ∃ τ, Θ R = some τ ∧ Declared DD τ) :
    Adequate DD FD Θ (rtScope S'' M'' r'') := by
  obtain ⟨h8, -, hb, h5⟩ := Adequate.rt_iff.1 h
  refine Adequate.rt_iff.2 ⟨fun R hR => ?_, h'', hb, h5⟩
  rcases hR with hR | hR | hR
  · rcases hreg R (Or.inl hR) with h' | h' | h'
    · exact h8 R (Or.inl h')
    · exact h8 R (Or.inr (Or.inl h'))
    · exact h'
  · rcases hreg R (Or.inr hR) with h' | h' | h'
    · exact h8 R (Or.inl h')
    · exact h8 R (Or.inr (Or.inl h'))
    · exact h'
  · exact h8 R (Or.inr (Or.inr hR))

theorem wa_letVal {x : Var} {t : LTy} {v₁ : Val} {e₂ : Expr}
    (h : Adequate DD FD Θ (rtScope S M (.letE x t (.val v₁) e₂))) :
    Adequate DD FD Θ (rtScope S M (e₂.subst1 x v₁)) := by
  obtain ⟨-, he, -, -⟩ := Adequate.rt_iff.1 h
  obtain ⟨-, hv, he₂⟩ := he
  refine Adequate.rt_same h (Expr.adeq_substV e₂ (fun z w hz => ?_) he₂) (fun R hR => ?_)
  · simp only [vecSubst, List.zip_cons_cons, List.zip_nil_right, List.find?_cons, List.find?_nil] at hz
    split at hz
    · simp only [Option.map_some, Option.some.injEq] at hz; subst hz; exact hv
    · cases hz
  · rcases hR with hR | hR
    exacts [Or.inl hR, Or.inr (Or.inl hR)]

theorem wa_dataCon {K : Con} {l : Loc} {vs : List Val} {i : ℕ}
    (h : Adequate DD FD Θ (rtScope S M (.datacon K l vs))) :
    Adequate DD FD Θ (rtScope (S ++ [(⟨l.pos, i⟩, K)]) M (.val (.locval l))) := by
  obtain ⟨-, he, -, -⟩ := Adequate.rt_iff.1 h
  refine Adequate.rt_same h he.1 (fun R hR => ?_)
  rcases hR with h' | h'
  · simp only [Store.regions, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton] at h'
    rcases h' with h' | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inr he.1)
  · exact Or.inr (Or.inl h')

/-- The four `letloc` contractions: the continuation renamed by atoms, `M`
extended at one key standing at the region the `letloc` names. -/
theorem wa_letloc {l : Loc} {le : LocExpr} {e : Expr} {L Lf : Atom} {k : Loc} {c : Cursor}
    (hk : k.pos.region = l.pos.region) (h : Adequate DD FD Θ (rtScope S M (.letloc l le e))) :
    Adequate DD FD Θ (rtScope S (Function.update M k (some c)) (e.openAtom L Lf)) := by
  obtain ⟨-, he, -, -⟩ := Adequate.rt_iff.1 h
  refine Adequate.rt_same h (Expr.adeq_openAtoms e _ he.2.2)
    (fun R hR => ?_)
  rcases hR with h' | h'
  · exact Or.inl h'
  · rcases menv_update_regions' M _ _ h' with h' | h'
    · exact Or.inr (Or.inl h')
    · rw [Set.mem_singleton_iff] at h'; rw [h', hk]; exact Or.inr (Or.inr he.1)

theorem MEnv.extendList_regions {M : MEnv} :
    ∀ (es : List (Loc × Cursor)) {R : Region}, R ∈ MEnv.regions (M.extendList es) →
      R ∈ MEnv.regions M ∨ ∃ e ∈ es, e.1.pos.region = R
  | [], R, h => Or.inl h
  | (l, c) :: es, R, h => by
    rcases MEnv.extendList_regions (M := Function.update M l (some c)) es h with h' | ⟨e, he, hR⟩
    · rcases menv_update_regions' M _ _ h' with h'' | h''
      · exact Or.inl h''
      · rw [Set.mem_singleton_iff] at h''; exact Or.inr ⟨(l, c), by simp, h''.symm⟩
    · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hR⟩

/-- The D-Case contractum is adequate: the selected branch opened along the
clause's annotation atoms, its variables replaced by location values at the
scrutinee's region. -/
theorem caseOpen_adeq {ls : Loc} {pats : List Pat} {K : Con} {bs : List (Var × LTy)} {eκ : Expr}
    (hmem : Pat.mk K bs eκ ∈ pats) (Lfs : List Atom) (m n : ℕ)
    (h : Expr.Adeq DD Θ (.case (.locval ls) pats)) :
    Expr.Adeq DD Θ ((eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)).substVec (bs.map (·.1))
      ((List.range n).map fun h => .locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩)) := by
  unfold Expr.substVec
  refine Expr.adeq_substV _ ?_ (Expr.adeq_openAtoms _ _ (Pat.listAdeq_mem hmem h.2).2)
  intro z w hz
  simp only [vecSubst, Option.map_eq_some_iff] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  obtain ⟨j, -, hj⟩ := List.mem_map.1 (List.of_mem_zip (List.mem_of_find?_eq_some hp)).2
  rw [← hj]
  obtain ⟨τ, hτ, hd⟩ := h.1
  exact ⟨τ, by rw [casePos_region]; exact hτ, hd⟩

theorem wa_case {ls : Loc} {pats : List Pat} {K : Con} {bs : List (Var × LTy)} {eκ : Expr} {κ : ℕ}
    (hpat : pats[κ]? = some (.mk K bs eκ)) {Lfs : List Atom} {m n : ℕ} {es : List (Loc × Cursor)}
    (hes : ∀ e ∈ es, e.1.pos.region = ls.pos.region)
    (h : Adequate DD FD Θ (rtScope S M (.case (.locval ls) pats))) :
    Adequate DD FD Θ (rtScope S (M.extendList es)
      ((eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)).substVec (bs.map (·.1))
        ((List.range n).map fun h => .locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩))) := by
  obtain ⟨-, he, -, -⟩ := Adequate.rt_iff.1 h
  have hmem : Pat.mk K bs eκ ∈ pats := by
    obtain ⟨hκ, hpκ⟩ := List.getElem?_eq_some_iff.1 hpat
    exact hpκ ▸ List.getElem_mem hκ
  refine Adequate.rt_same h (caseOpen_adeq hmem Lfs m n he) (fun R hR => ?_)
  rcases hR with h' | h'
  · exact Or.inl h'
  · rcases MEnv.extendList_regions es h' with h'' | ⟨e, he', rfl⟩
    · exact Or.inr (Or.inl h'')
    · rw [hes e he']; exact Or.inr (Or.inr he.1)

end Basic

/-! ### D-LetRegion -/

theorem wa_letRegion {S : Store} {M : MEnv} {R Rf : Region} {τ : Ty} {e : Expr} (hΘRf : Θ Rf = none)
    (hRfe : Rf ∉ e.regions) (hRfF : Rf ∉ funsRegions FD)
    (h : Adequate DD FD Θ (rtScope S M (.letregion R τ e))) :
    ThetaLe Θ (Function.update Θ Rf (some τ)) ∧
      Adequate DD FD (Function.update Θ Rf (some τ)) (rtScope S M (e.openRegion R Rf)) := by
  rw [Expr.openRegion_eq_rename R Rf e
    (Expr.adeq_not_bound e (Adequate.rt_iff.1 h).2.1.2.2 (by simp))]
  set Θ'' := Function.update Θ Rf (some τ)
  have hle : ThetaLe Θ Θ'' := fun r τ' hr => by
    have : r ≠ Rf := fun he => by rw [he, hΘRf] at hr; cases hr
    simp [Θ'', Function.update_of_ne this, hr]
  obtain ⟨h8, he, hb, h5⟩ := Adequate.rt_iff.1 h
  obtain ⟨hdom, -, hbody⟩ := he
  refine ⟨hle, Adequate.rt_iff.2 ⟨fun R' hR' => ?_, ?_, fun fd hfd => ?_, fun fd hfd => ?_⟩⟩
  · obtain ⟨τ', hτ', hd⟩ := h8 R' hR'; exact ⟨τ', hle _ _ hτ', hd⟩
  · refine Expr.adeq_regRen hRfe (fun r hr => ?_) hbody
    by_cases hrR : r = R
    · subst hrR; simp [Θ'', Region.rename]
    · have hrf : r ≠ Rf := fun e' => hRfe (e' ▸ hr)
      simp [Θ'', Region.rename, hrR, Function.update_of_ne hrf]
  · refine Expr.adeq_mono _ hle (fun R' h₁ h₂ hbnd => ?_) (hb fd hfd)
    have hR' : R' = Rf := by
      by_contra hne; simp [Θ'', Function.update_of_ne hne, h₁] at h₂
    subst hR'
    exact hRfF (List.mem_flatMap.2 ⟨fd, hfd, by
      simp only [FunDecl.regions, List.mem_append]; exact Or.inr (Expr.boundRegions_bare _ hbnd)⟩)
  · exact ⟨fun t ht => hle _ _ ((h5 fd hfd).1 t ht), hle _ _ (h5 fd hfd).2⟩

/-- Freshening with a supply fresh for the transition keeps adequacy at the
same `Θ`: the supply's regions are outside `dom Θ` and outside the term. -/
theorem freshen_adeq_same {e e₀ : Expr} {s rest : Supply} {whole : Expr} {S : Store} {M : MEnv}
    (hs : s.FreshFor FD Θ S M whole) (hfr : freshenE Ren.id s e = some (e₀, rest))
    (hsub : ∀ R ∈ e.regions, R ∈ whole.regions) (h : Expr.Adeq DD Θ e) : Expr.Adeq DD Θ e₀ :=
  freshenE_adeq e Ren.id s hfr hs.2.1 (fun r hr => (hs.2.2.2.2.1 r hr).2.2.2.2)
    (fun r hr => ⟨fun hmem => (hs.2.2.2.2.1 r hmem).2.2.1 (hsub r (Expr.freeRegs_sub e hr)), rfl⟩) h

/-! ### The basic contractions, and lem:world-adequacy -/

/-- One basic contraction: `Θ ⊑ Θ''` and adequacy at the contractum. `Dr`
types the redex (it supplies T-App's premises at D-App). -/
theorem world_basic {Jr : Judg} (Dr : HasType DD FD Θ Jr) (hcc : Dr.ClauseComplete)
    {whole r r'' : Expr} {S S'' : Store} {M M'' : MEnv} {Θ'' : Theta} (hr : Jr.e = r)
    (hrw : ∀ R ∈ r.regions, R ∈ whole.regions)
    (B : BStep DD FD whole Θ S M r Θ'' S'' M'' r'') (h : Adequate DD FD Θ (rtScope S M r)) :
    ThetaLe Θ Θ'' ∧ Adequate DD FD Θ'' (rtScope S'' M'' r'') := by
  cases B with
  | letVal => exact ⟨ThetaLe.refl' Θ, wa_letVal h⟩
  | letRegion R τ e Rf hfresh hred =>
    subst hred
    exact wa_letRegion hfresh.2.2.2.2
      (fun h' => hfresh.2.2.1 (hrw _ (Expr.regions_letregion h'))) hfresh.2.2.2.1 h
  | letLocStart L R τ e Lf c hτ hc hfresh hred =>
    subst hred
    exact ⟨ThetaLe.refl' Θ, wa_letloc (k := Loc.root Lf R) (l := Loc.root L R) rfl h⟩
  | letLocTags L L' ρ K e Lf c hc hfresh hred =>
    subst hred
    exact ⟨ThetaLe.refl' Θ, wa_letloc (k := ⟨Lf, ρ⟩) (l := ⟨L, ρ⟩) rfl h⟩
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g hc hcK D hfresh hred =>
    subst hred
    exact ⟨ThetaLe.refl' Θ, wa_letloc (k := ⟨Lf, ρ⟩) (l := ⟨L, ρ⟩) rfl h⟩
  | letLocAfter L L' ρ τ' e Lf c c' hc D hfresh hred =>
    subst hred
    exact ⟨ThetaLe.refl' Θ, wa_letloc (k := ⟨Lf, ρ⟩) (l := ⟨L, ρ⟩) rfl h⟩
  | dataCon => exact ⟨ThetaLe.refl' Θ, wa_dataCon h⟩
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat huniq hn hbty hm hp hd₀ hcj fac hd
      hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc hred =>
    subst hred
    refine ⟨ThetaLe.refl' Θ, wa_case (Lfs := Lfs) (m := m) (n := τs.length) hpat (fun e he => ?_) h⟩
    simp only [List.mem_map, List.mem_range] at he
    obtain ⟨k, -, rfl⟩ := he
    exact casePos_region ..
  | app f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr =>
    refine ⟨ThetaLe.refl' Θ, ?_⟩
    obtain ⟨h8, he, hb, h5⟩ := Adequate.rt_iff.1 h
    cases Dr with
    | tApp _ _ _ _ _ _ f' ts' xs' body' locs' vs' lout τro hfun' hshape' hlocs' hcons' hout hR hτ hN hlink hA
        hlinks hsrcs hothers Dargs =>
      simp only [Expr.app.injEq] at hr
      obtain ⟨hf, hl, hv⟩ := hr
      subst f' locs' vs'
      obtain ⟨h₁, h₂, h₃⟩ := FunctionLookup.unique hfun' hfun
      subst ts' xs' body'
      have hgd : ∀ {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length), l.getD i d = l[i] :=
        fun l d i h => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      have hcoh : ∀ i (hi : i < locs.length) (ha : i < ts.args.length),
          ∃ τR, Θ locs[i].pos.region = some τR ∧ TypeAt DD τR locs[i].pos.path ts.args[i].ty := by
        intro i hi ha
        have hiv : i < vs.length := by rw [← hshape.2.1]; exact ha
        obtain ⟨τR, hθ, hT⟩ := lem_located_coherent (Dargs ⟨i, hiv⟩) (hcc ⟨i, hiv⟩)
        simp only at hθ hT
        rw [hgd locs lout i hi] at hθ hT
        rw [hgd ts.args ts.res i ha] at hT
        exact ⟨τR, hθ, hT⟩
      exact Adequate.rt_iff.2 ⟨h8, app_reduct_adeq he h5 hb hfun hshape hlocs hout hR hτ hcoh hfr hs.2.1
        (fun r h' => (hs.2.2.2.2.1 r h').2.2.2.2) (fun r h' => (hs.2.2.2.2.1 r h').2.2.2.1), hb, h5⟩
    | _ => simp at hr

/-- The redex's own typing derivation, read down the context's `let`s. -/
theorem HasType.ctx_redex {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) (E : Ctx) (r : Expr)
    (he : J.e = E.fill r) : ∃ (Jr : Judg) (Dr : HasType DD FD Θ Jr), Dr.ClauseComplete ∧ Jr.e = r := by
  induction E generalizing J with
  | hole => exact ⟨J, D, hcc, he⟩
  | letC x t E e₂ ih =>
    cases D with
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x' τ₁ l e₁ e₂' t₂ D₁ D₂ =>
      simp only [Ctx.fill, Expr.letE.injEq] at he
      exact ih D₁ hcc.1 he.2.2.1
    | _ => simp [Ctx.fill] at he

/-- The regions a basic contraction adds to `Θ` are bound nowhere in the whole
term and in no declaration: D-LetRegion's `R_f` is fresh for both. -/
theorem BStep.theta_new_fresh {whole r r'' : Expr} {S S'' : Store} {M M'' : MEnv} {Θ'' : Theta}
    (B : BStep DD FD whole Θ S M r Θ'' S'' M'' r'') :
    ∀ R, Θ R = none → (Θ'' R).isSome → R ∉ whole.regions := by
  cases B with
  | letRegion R τ e Rf hfresh =>
    intro R' h₁ h₂
    have : R' = Rf := by by_contra hne; simp [Function.update_of_ne hne, h₁] at h₂
    subst this; exact hfresh.2.2.1
  | _ => intro R h₁ h₂; rw [h₁] at h₂; cases h₂

/-- lem:world-adequacy. Under `⊢wfdecl` (carried, not used: stronger) and
`⊢fun` at clause-complete bodies (`FunsOkCC`, carried, not used: the bodies'
adequacy is adequacy's own conjunct), for a clause-complete derivation of a
judgment whose subject is `e`, with `Θ` adequate for `S;M;e` and the
declarations: a step at `Θ` gives `Θ ⊑ Θ''` and `Θ''` adequate for
`S'';M'';e''` and the declarations. The judgment's own components are not read
(stronger).

Adequacy is read with binders. A body may bind regions: Freshen renames them
to supply regions outside `dom Θ` (`app_reduct_adeq`). -/
theorem lem_world_adequacy (_hwf : WfDecl DD) (_hfok : FunsOkCC DD FD Θ) {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) {S : Store} {M : MEnv} (hadq : Adequate DD FD Θ (rtScope S M J.e))
    {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {e'' : Expr} (st : Step DD FD Θ S M J.e Θ'' S'' M'' e'') :
    Theta.Ext Θ Θ'' ∧ Adequate DD FD Θ'' (rtScope S'' M'' e'') := by
  generalize he : J.e = e at st hadq
  cases st with
  | ctx E _ _ _ r _ _ _ r'' B =>
    obtain ⟨Jr, Dr, hccr, hr⟩ := D.ctx_redex hcc E r he
    obtain ⟨h8, hwhole, hb, h5⟩ := Adequate.rt_iff.1 hadq
    have hsub : Adequate DD FD Θ (rtScope S M r) :=
      Adequate.rt_iff.2 ⟨h8, Expr.adeq_sub E hwhole, hb, h5⟩
    obtain ⟨hle, had''⟩ := world_basic Dr hccr hr (fun R hR => Ctx.regions_fill' E hR) B hsub
    obtain ⟨h8'', hr'', hb'', h5''⟩ := Adequate.rt_iff.1 had''
    refine ⟨hle, Adequate.rt_iff.2 ⟨h8'', Expr.adeq_fill E hle (fun R h₁ h₂ hbnd => ?_) hwhole hr'', hb'', h5''⟩⟩
    exact B.theta_new_fresh R h₁ h₂ (Expr.boundRegions_regions hbnd)
  | ctxFresh E _ _ _ r _ _ _ r'' B =>
    obtain ⟨h8, hwhole, hb, h5⟩ := Adequate.rt_iff.1 hadq
    have hr := Expr.adeq_sub E hwhole
    have hsub : Adequate DD FD Θ (rtScope S M r) := Adequate.rt_iff.2 ⟨h8, hr, hb, h5⟩
    have hfin : ∀ {S'' : Store} {M'' : MEnv}, Adequate DD FD Θ (rtScope S'' M'' r'') →
        Theta.Ext Θ Θ ∧ Adequate DD FD Θ (rtScope S'' M'' (E.fill r'')) := fun had'' => by
      obtain ⟨h8'', hr'', hb'', h5''⟩ := Adequate.rt_iff.1 had''
      exact ⟨ThetaLe.refl' Θ, Adequate.rt_iff.2 ⟨h8'', Expr.adeq_fill E (ThetaLe.refl' Θ)
        (fun R h₁ h₂ _ => by rw [h₁] at h₂; cases h₂) hwhole hr'', hb'', h5''⟩⟩
    cases B with
    | letVal x t v₁ e₂ e₀ s rest hcd hclash hs hfr =>
      obtain ⟨-, hv, he₂⟩ := hr
      have he₀ : Expr.Adeq DD Θ e₀ := freshen_adeq_same hs hfr (fun R hR => Ctx.regions_fill' E (by
        simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
          List.mem_append, List.mem_cons] at hR ⊢
        rcases hR with hR | hR
        · exact Or.inl (Or.inr (Or.inr hR))
        · exact Or.inr (Or.inr hR))) he₂
      refine hfin (Adequate.rt_same hsub (Expr.adeq_substV e₀ (fun z w hz => ?_) he₀) (fun R hR => ?_))
      · simp only [vecSubst, List.zip_cons_cons, List.zip_nil_right, List.find?_cons, List.find?_nil] at hz
        split at hz
        · simp only [Option.map_some, Option.some.injEq] at hz; subst hz; exact hv
        · cases hz
      · rcases hR with hR | hR
        exacts [Or.inl hR, Or.inr (Or.inl hR)]
    | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs e₀ s rest hc hread hK hpat huniq hn hbty hm hp
        hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hclash hs hsL hfr =>
      have hmem : Pat.mk K bs eκ ∈ pats := List.mem_of_getElem? hpat
      have he₀ : Expr.Adeq DD Θ e₀ := freshen_adeq_same hs hfr (fun R hR => Ctx.regions_fill' E (by
        have h := Expr.regions_openAtoms hR
        simp only [Expr.regions, List.mem_append, locRegions, List.mem_map] at h ⊢
        rcases h with ⟨l, hl, rfl⟩ | h
        · refine Or.inl ⟨l, ?_, rfl⟩
          simp only [Expr.locs, List.mem_append]
          exact Or.inr (Pat.locs_sub_listLocs hmem (by simp [Pat.locs, hl]))
        · refine Or.inr ?_
          simp only [Expr.bareRegions]
          exact Pat.bareRegions_sub_list hmem (by simpa [Pat.bareRegions] using h)))
        (Expr.adeq_openAtoms _ _ (Pat.listAdeq_mem hmem hr.2).2)
      refine hfin (Adequate.rt_same hsub (Expr.adeq_substV e₀ (fun z w hz => ?_) he₀) (fun R hR => ?_))
      · simp only [vecSubst, Option.map_eq_some_iff] at hz
        obtain ⟨q, hq, rfl⟩ := hz
        obtain ⟨j, -, hj⟩ := List.mem_map.1 (List.of_mem_zip (List.mem_of_find?_eq_some hq)).2
        rw [← hj]
        obtain ⟨τ', hτ', hd'⟩ := hr.1
        exact ⟨τ', by rw [casePos_region]; exact hτ', hd'⟩
      · rcases hR with h' | h'
        · exact Or.inl h'
        · rcases MEnv.extendList_regions _ h' with h'' | ⟨en, hen, rfl⟩
          · exact Or.inr (Or.inl h'')
          · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hen
            rw [casePos_region]; exact Or.inr (Or.inr hr.1)

end SoCal

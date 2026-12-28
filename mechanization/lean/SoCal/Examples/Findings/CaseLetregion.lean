/-
No `letregion` in a clause of a `case` with two or more clauses: a property
of the fixed-environment typing judgment.

Scope. Every theorem of this file is stated for the fixed-environment judgment
`SoCal.Legacy` (module `SoCal.Legacy.FixedEnv`: `Legacy.HasType`,
`Legacy.PatType`, `Legacy.ProgType`, `Legacy.programTheta`, `Legacy.Typable`,
`Legacy.Admitted`), the judgment in which T-LetRegion reads one region typing
environment and does not mask its region out of the outputs, and which
admission compatibility compares against. The property is FALSE for the
region-allocation calculus (T-LetRegion outputs `A''.remove R`, so a clause may
bind a region and still meet the other clauses at the shared output `A'`); the
witness is `SoCal.Examples.Region.L18`.

In the fixed-environment judgment, T-Case (`Legacy.HasType.tCase`,
the formalism document's T-Case) types every clause at one shared
output allocation environment `A'`. T-LetRegion inserts its region `R ↦ φ` and
no rule removes a key (`key_grows`, the fixed-environment counterpart of
lem:aenv-domain-grows), while
T-LetRegion's freshness premise puts `R` outside the input `A` of its own node,
hence outside the input of every enclosing node. So at a clause-complete
derivation:

* `dom_out`: `dom A' = dom A ∪ {letregion binders of the subject}`
  (both directions; clause completeness is needed, an empty `case` concludes
  at an arbitrary `A'`);
* `binders_fresh`: every `letregion` binder of the subject is outside
  `dom A`;
* `case_letregion_all_clauses`: at a T-Case node, a region bound in one
  clause is bound in every clause (typability alone, no SinglyBound);
* `case_letregion_restriction`: if moreover the `case`'s region binders are
  pairwise distinct (the uniqueness conjunct of def:singlybound, restricted to
  the subterm), a `case` with at least two clauses has no clause binding a
  region;
* `caseRegionFree` / `admitted_main_caseRegionFree`: the same for every
  `case` subterm of a derivation's subject, and so for every `case` subterm of
  the main expression of a program admitted by `Legacy.Admitted`.

Clause completeness (`ClauseComplete`, def:clause-complete stated for
`Legacy.HasType`) follows from `Legacy.DeclOK`
(`cc_of_declOK`, via `Legacy.case_nonempty`), which admission gives
(`RegionAlloc.declOK_legacy`).

Regression (a one-change variant of the adequacy witness's Program 2, whose
definitions are repeated in `Witness` below; `P2` is admitted by
`Legacy.Admitted`, `paired_admitted`):
```
data Nat = Z | S Nat
bootstrap (R, L, Nat)
main letloc L1^R = advanceTags L^R for S in
     let x : Nat@L1^R = Z L1^R [] in
     let y : Nat@L^R = S L^R [x] in
     case y of Z () -> letregion R3 : Nat in y      -- the one change
             | S (z : Nat@L3^R) -> y
```
`rejected_typable : ¬ Legacy.Typable Pbad b` (the clauses disagree on `R3`) and
`rejected : ¬ Legacy.Admitted Pbad b`, both derived from the general theorems.
(In the region-allocation calculus the analogous program is admitted:
`SoCal.Examples.Illegal.I09.admitted_out`; see also L18.)

Classification: a derived restriction of the fixed-environment typing rules,
with an illegal regression (rejection by the fixed-environment judgment:
T-Case's shared output premise).
-/
import SoCal.Examples.Common
import SoCal.Legacy.Facts
import SoCal.Region.Program

namespace SoCal.Examples.Findings.CaseLetregion

open SoCal SoCal.Examples

/-! ### Syntactic predicates over every `case` subterm -/

mutual
/-- Every `case` subterm has a non-empty clause vector. -/
def Expr.ClausesNonempty : Expr → Prop
  | .val _ => True
  | .app _ _ _ => True
  | .datacon _ _ _ => True
  | .letE _ _ e₁ e₂ => (Expr.ClausesNonempty e₁) ∧ (Expr.ClausesNonempty e₂)
  | .letloc _ _ e => (Expr.ClausesNonempty e)
  | .letregion _ _ e => (Expr.ClausesNonempty e)
  | .case _ ps => ps ≠ [] ∧ Pat.listClausesNonempty ps
def Pat.listClausesNonempty : List Pat → Prop
  | [] => True
  | p :: ps => (Pat.ClausesNonempty p) ∧ Pat.listClausesNonempty ps
def Pat.ClausesNonempty : Pat → Prop
  | .mk _ _ e => (Expr.ClausesNonempty e)
end

mutual
/-- At every `case` subterm, all clauses bind the same region names. -/
def Expr.CaseBindersUniform : Expr → Prop
  | .val _ => True
  | .app _ _ _ => True
  | .datacon _ _ _ => True
  | .letE _ _ e₁ e₂ => (Expr.CaseBindersUniform e₁) ∧ (Expr.CaseBindersUniform e₂)
  | .letloc _ _ e => (Expr.CaseBindersUniform e)
  | .letregion _ _ e => (Expr.CaseBindersUniform e)
  | .case _ ps => (∀ p ∈ ps, ∀ q ∈ ps, ∀ R ∈ p.regionBinders.map Prod.fst,
      R ∈ q.regionBinders.map Prod.fst) ∧ Pat.listCaseBindersUniform ps
def Pat.listCaseBindersUniform : List Pat → Prop
  | [] => True
  | p :: ps => (Pat.CaseBindersUniform p) ∧ Pat.listCaseBindersUniform ps
def Pat.CaseBindersUniform : Pat → Prop
  | .mk _ _ e => (Expr.CaseBindersUniform e)
end

mutual
/-- At every `case` subterm with at least two clauses, no clause binds a region. -/
def Expr.CaseRegionFree : Expr → Prop
  | .val _ => True
  | .app _ _ _ => True
  | .datacon _ _ _ => True
  | .letE _ _ e₁ e₂ => (Expr.CaseRegionFree e₁) ∧ (Expr.CaseRegionFree e₂)
  | .letloc _ _ e => (Expr.CaseRegionFree e)
  | .letregion _ _ e => (Expr.CaseRegionFree e)
  | .case _ ps => (2 ≤ ps.length → ∀ p ∈ ps, p.regionBinders = []) ∧
      Pat.listCaseRegionFree ps
def Pat.listCaseRegionFree : List Pat → Prop
  | [] => True
  | p :: ps => (Pat.CaseRegionFree p) ∧ Pat.listCaseRegionFree ps
def Pat.CaseRegionFree : Pat → Prop
  | .mk _ _ e => (Expr.CaseRegionFree e)
end

theorem Pat.listClausesNonempty_iff (ps : List Pat) :
    Pat.listClausesNonempty ps ↔ ∀ p ∈ ps, (Pat.ClausesNonempty p) := by
  induction ps with
  | nil => simp [Pat.listClausesNonempty]
  | cons p ps ih => simp [Pat.listClausesNonempty, ih]

theorem Pat.listCaseBindersUniform_iff (ps : List Pat) :
    Pat.listCaseBindersUniform ps ↔ ∀ p ∈ ps, (Pat.CaseBindersUniform p) := by
  induction ps with
  | nil => simp [Pat.listCaseBindersUniform]
  | cons p ps ih => simp [Pat.listCaseBindersUniform, ih]

theorem Pat.listCaseRegionFree_iff (ps : List Pat) :
    Pat.listCaseRegionFree ps ↔ ∀ p ∈ ps, (Pat.CaseRegionFree p) := by
  induction ps with
  | nil => simp [Pat.listCaseRegionFree]
  | cons p ps ih => simp [Pat.listCaseRegionFree, ih]

theorem Pat.listRegionBinders_eq (ps : List Pat) :
    Pat.listRegionBinders ps = ps.flatMap Pat.regionBinders := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Pat.listRegionBinders, ih]

private theorem mem_listRB {x : Region × Expr} {ps : List Pat} :
    x ∈ Pat.listRegionBinders ps ↔ ∃ p ∈ ps, x ∈ p.regionBinders := by
  rw [Pat.listRegionBinders_eq, List.mem_flatMap]

/-- Pairwise distinct region binders over a clause vector: two distinct
clauses share no region binder. -/
theorem clause_binders_disjoint {ps : List Pat}
    (hnd : ((Pat.listRegionBinders ps).map Prod.fst).Nodup) (i j : Fin ps.length) (hij : i ≠ j)
    {R : Region} (hi : R ∈ ps[i].regionBinders.map Prod.fst)
    (hj : R ∈ ps[j].regionBinders.map Prod.fst) : False := by
  rw [Pat.listRegionBinders_eq, List.map_flatMap, List.nodup_flatMap] at hnd
  have hp := List.pairwise_iff_getElem.1 hnd.2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact hp i j i.2 j.2 h hi hj
  · exact hp j i j.2 i.2 h hj hi

theorem clause_binders_nodup {ps : List Pat}
    (hnd : ((Pat.listRegionBinders ps).map Prod.fst).Nodup) {p : Pat} (hp : p ∈ ps) :
    (p.regionBinders.map Prod.fst).Nodup := by
  rw [Pat.listRegionBinders_eq, List.map_flatMap, List.nodup_flatMap] at hnd
  exact hnd.1 p hp

/-! ### Clause completeness for the fixed-environment judgment

def:clause-complete, stated for `Legacy.HasType`. -/

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

mutual
/-- Every T-Case instance of the derivation, at its root or beneath, has a
non-empty clause vector. -/
def ClauseComplete : {J : Judg} → Legacy.HasType DD FD Θ J → Prop
  | _, .tVar .. => True
  | _, .tLoc .. => True
  | _, .tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ => ClauseComplete D₁ ∧ ClauseComplete D₂
  | _, .tCase _ _ _ _ _ _ _ _ _ _ _ _ pats _ Dv _ _ Dpat =>
      pats ≠ [] ∧ ClauseComplete Dv ∧ ∀ i, PClauseComplete (Dpat i)
  | _, .tStart (D := D) .. => ClauseComplete D
  | _, .tAdvTags (D := D) .. => ClauseComplete D
  | _, .tAdvField (D := D) .. => ClauseComplete D
  | _, .tAfter (D := D) .. => ClauseComplete D
  | _, .tData (Dfac := Dfac) (Dself := Dself) .. =>
      (∀ j, ClauseComplete (Dfac j)) ∧ ∀ t, ClauseComplete (Dself t)
  | _, .tApp (Dargs := Dargs) .. => ∀ i, ClauseComplete (Dargs i)
  | _, .tRegion (D := D) .. => ClauseComplete D
/-- The clause form. -/
def PClauseComplete : {J : PJudg} → Legacy.PatType DD FD Θ J → Prop
  | _, .tPat (D := D) .. => ClauseComplete D
end

/-- Under `Legacy.DeclOK` (⊢data, and every type `Θ` assigns declared) every
derivation is clause-complete (the fixed-environment counterpart of
lem:clause-complete-declared, through `Legacy.case_nonempty`). -/
theorem cc_of_declOK (hok : Legacy.DeclOK DD Θ) {J : Judg} (D : Legacy.HasType DD FD Θ J) :
    ClauseComplete D := by
  refine Legacy.HasType.rec
    (motive_1 := fun J D => ClauseComplete D)
    (motive_2 := fun J D => PClauseComplete D)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros; trivial
  case tLoc => intros; trivial
  case tLet => intros; rename_i ih₁ ih₂; exact ⟨ih₁, ih₂⟩
  case tCase =>
    intro Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp
    exact ⟨Legacy.case_nonempty hok Dv hc, ihv, ihp⟩
  case tStart => intros; rename_i ih; exact ih
  case tAdvTags => intros; rename_i ih; exact ih
  case tAdvField => intros; rename_i ih; exact ih
  case tAfter => intros; rename_i ih; exact ih
  case tData => intros; rename_i ihf ihs; exact ⟨ihf, ihs⟩
  case tApp => intros; rename_i ih; exact ih
  case tRegion => intros; rename_i ih; exact ih
  case tPat => intros; rename_i ih; exact ih

/-! ### Allocation-environment keys at a derivation -/

private theorem update_none {A : AEnv} {R R' : Region} {v : AState}
    (h : Function.update A R (some v) R' = none) : A R' = none := by
  by_cases e : R' = R
  · subst e; simp at h
  · simpa [Function.update_of_ne e] using h

private theorem update_some {A : AEnv} {R R' : Region} {v : AState}
    (h : (A R').isSome) : (Function.update A R (some v) R').isSome := by
  by_cases e : R' = R
  · subst e; simp
  · simpa [Function.update_of_ne e] using h

private theorem update_back {A : AEnv} {R R' : Region} {v : AState} (hs : (A R).isSome)
    (h : (Function.update A R (some v) R').isSome) : (A R').isSome := by
  by_cases e : R' = R
  · subst e; exact hs
  · simpa [Function.update_of_ne e] using h

private theorem aobs_some {A : AEnv} {ρ : Pos} {o : Obs} (h : AObs DD Θ A ρ o) :
    (A ρ.region).isSome := by
  rcases h.2 with ⟨h, -⟩ | ⟨F, L, h, -⟩ <;> simp [h]

/-- Keys only grow (the fixed-environment counterpart of
lem:aenv-domain-grows, key form). -/
theorem key_grows {J : Judg} (D : Legacy.HasType DD FD Θ J) (hcc : ClauseComplete D) (R : Region) :
    (J.A R).isSome → (J.A' R).isSome := by
  refine Legacy.HasType.rec
    (motive_1 := fun J D => ClauseComplete D → ∀ R, (J.A R).isSome → (J.A' R).isSome)
    (motive_2 := fun J D => PClauseComplete D → ∀ R, (J.A R).isSome → (J.A' R).isSome)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat
    D hcc R
  case tVar => intros; rename_i h; exact h
  case tLoc => intros; rename_i h; exact h
  case tApp => intros; rename_i h; exact h
  case tLet =>
    intro Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc R h
    exact ih₂ hcc.2 R (ih₁ hcc.1 R h)
  case tCase =>
    intro Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc R h
    obtain ⟨hne, -, hcl⟩ := hcc
    exact ihp ⟨0, List.length_pos_of_ne_nil hne⟩ (hcl _) R h
  case tStart => intros; rename_i ih hcc R h; exact ih hcc R (update_some h)
  case tAdvTags => intros; rename_i ih hcc R h; exact ih hcc R (update_some h)
  case tAdvField => intros; rename_i ih hcc R h; exact ih hcc R (update_some h)
  case tAfter => intros; rename_i ih hcc R h; exact ih hcc R (update_some h)
  case tData => intros; rename_i h; exact update_some h
  case tRegion => intros; rename_i ih hcc R h; exact ih hcc R (update_some h)
  case tPat => intros; rename_i ih hcc R h; exact ih hcc R h

/-- An output key is an input key or a `letregion` binder of the subject. -/
theorem aenv_keys {J : Judg} (D : Legacy.HasType DD FD Θ J) (hcc : ClauseComplete D) (R : Region) :
    (J.A' R).isSome → (J.A R).isSome ∨ R ∈ J.e.regionBinders.map Prod.fst := by
  refine Legacy.HasType.rec
    (motive_1 := fun J D => ClauseComplete D → ∀ R, (J.A' R).isSome →
      (J.A R).isSome ∨ R ∈ J.e.regionBinders.map Prod.fst)
    (motive_2 := fun J D => PClauseComplete D → ∀ R, (J.A' R).isSome →
      (J.A R).isSome ∨ R ∈ J.pat.regionBinders.map Prod.fst)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat
    D hcc R
  case tVar => intros; rename_i h; exact Or.inl h
  case tLoc => intros; rename_i h; exact Or.inl h
  case tApp => intros; rename_i h; exact Or.inl h
  case tLet =>
    intro Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc R h
    simp only [Expr.regionBinders, List.map_append, List.mem_append]
    rcases ih₂ hcc.2 R h with h | h
    · rcases ih₁ hcc.1 R h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  case tCase =>
    intro Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc R h
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    rcases ihp ⟨0, h0⟩ (hcl _) R h with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      simp only [Expr.regionBinders, List.mem_map] at h ⊢
      obtain ⟨x, hx, rfl⟩ := h
      exact ⟨x, mem_listRB.2 ⟨_, List.getElem_mem h0, hx⟩, rfl⟩
  case tStart =>
    intro Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc R' h
    rcases ih hcc R' h with h | h
    · exact Or.inl (update_back (aobs_some hA) h)
    · exact Or.inr (by simpa [Expr.regionBinders] using h)
  case tAdvTags =>
    intro Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc R' h
    rcases ih hcc R' h with h | h
    · exact Or.inl (update_back (by simp [hF]) h)
    · exact Or.inr (by simpa [Expr.regionBinders] using h)
  case tAdvField =>
    intro Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc R' h
    rcases ih hcc R' h with h | h
    · exact Or.inl (update_back (by simp [hF]) h)
    · exact Or.inr (by simpa [Expr.regionBinders] using h)
  case tAfter =>
    intro Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc R' h
    rcases ih hcc R' h with h | h
    · exact Or.inl (update_back (by simp [hF]) h)
    · exact Or.inr (by simpa [Expr.regionBinders] using h)
  case tData =>
    intro Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hcc R' h
    exact Or.inl (update_back (by simp [hF]) h)
  case tRegion =>
    intro Γ Sg C A N U A'' N' U' R τ e t hfresh D hne hty ih hcc R' h
    simp only [Expr.regionBinders, List.map_cons, List.mem_cons]
    by_cases e : R' = R
    · exact Or.inr (Or.inl e)
    rcases ih hcc R' h with h | h
    · exact Or.inl (by simpa [AEnv.insertUnstarted, Function.update_of_ne e] using h)
    · exact Or.inr (Or.inr h)
  case tPat =>
    intro τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc R h
    simpa [Pat.regionBinders] using ih hcc R h

/-- Syntactically non-empty clause vectors make every derivation clause-complete
(`ClauseComplete`). -/
theorem cc_of_clausesNonempty {J : Judg} (D : Legacy.HasType DD FD Θ J)
    (h : (Expr.ClausesNonempty J.e)) : ClauseComplete D := by
  refine Legacy.HasType.rec
    (motive_1 := fun J D => (Expr.ClausesNonempty J.e) → ClauseComplete D)
    (motive_2 := fun J D => (Pat.ClausesNonempty J.pat) → PClauseComplete D)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D h
  case tVar => intros; trivial
  case tLoc => intros; trivial
  case tLet =>
    intro Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ h
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  case tCase =>
    intro Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp h
    refine ⟨h.1, ihv trivial, fun i => ihp i ?_⟩
    exact (Pat.listClausesNonempty_iff pats).1 h.2 _ (List.getElem_mem _)
  case tStart => intros; rename_i ih h; exact ih h
  case tAdvTags => intros; rename_i ih h; exact ih h
  case tAdvField => intros; rename_i ih h; exact ih h
  case tAfter => intros; rename_i ih h; exact ih h
  case tData =>
    intros; rename_i ihf ihs _
    exact ⟨fun j => ihf j trivial, fun t => ihs t trivial⟩
  case tApp => intros; rename_i ih _; exact fun i => ih i trivial
  case tRegion => intros; rename_i ih h; exact ih h
  case tPat =>
    intro τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih h
    exact ih h

/-- Every `letregion` binder of the subject is a key of the output (false for
the region-allocation judgment, whose T-LetRegion removes its region from the
output). -/
theorem binders_out {J : Judg} (D : Legacy.HasType DD FD Θ J) (hcc : ClauseComplete D) :
    ∀ R ∈ J.e.regionBinders.map Prod.fst, (J.A' R).isSome := by
  refine Legacy.HasType.rec
    (motive_1 := fun J D => ClauseComplete D →
      ∀ R ∈ J.e.regionBinders.map Prod.fst, (J.A' R).isSome)
    (motive_2 := fun J D => PClauseComplete D →
      ∀ R ∈ J.pat.regionBinders.map Prod.fst, (J.A' R).isSome)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intros; simp_all [Expr.regionBinders]
  case tLoc => intros; simp_all [Expr.regionBinders]
  case tData => intros; simp_all [Expr.regionBinders]
  case tApp => intros; simp_all [Expr.regionBinders]
  case tLet =>
    intro Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc R hR
    simp only [Expr.regionBinders, List.map_append, List.mem_append] at hR
    rcases hR with h | h
    · exact key_grows D₂ hcc.2 R (ih₁ hcc.1 R h)
    · exact ih₂ hcc.2 R h
  case tCase =>
    intro Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc R hR
    simp only [Expr.regionBinders, List.mem_map] at hR
    obtain ⟨x, hx, rfl⟩ := hR
    obtain ⟨p, hp, hxp⟩ := mem_listRB.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ihp ⟨i, hi⟩ (hcc.2.2 _) _ (List.mem_map_of_mem hxp)
  case tStart =>
    intros; rename_i ih hcc R hR
    exact ih hcc R (by simpa [Expr.regionBinders] using hR)
  case tAdvTags =>
    intros; rename_i ih hcc R hR
    exact ih hcc R (by simpa [Expr.regionBinders] using hR)
  case tAdvField =>
    intros; rename_i ih hcc R hR
    exact ih hcc R (by simpa [Expr.regionBinders] using hR)
  case tAfter =>
    intros; rename_i ih hcc R hR
    exact ih hcc R (by simpa [Expr.regionBinders] using hR)
  case tRegion =>
    intro Γ Sg C A N U A'' N' U' R τ e t hfresh D hne hty ih hcc R' hR'
    simp only [Expr.regionBinders, List.map_cons, List.mem_cons] at hR'
    rcases hR' with rfl | h
    · exact key_grows D hcc R' (by simp [AEnv.insertUnstarted])
    · exact ih hcc R' h
  case tPat =>
    intro τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc R hR
    exact ih hcc R (by simpa [Pat.regionBinders] using hR)

/-- Every `letregion` binder of the subject lies outside the input's keys
(T-LetRegion's freshness at its own node, keys only growing on the way). -/
theorem binders_fresh {J : Judg} (D : Legacy.HasType DD FD Θ J) (hcc : ClauseComplete D) :
    ∀ R ∈ J.e.regionBinders.map Prod.fst, J.A R = none := by
  refine Legacy.HasType.rec
    (motive_1 := fun J D => ClauseComplete D →
      ∀ R ∈ J.e.regionBinders.map Prod.fst, J.A R = none)
    (motive_2 := fun J D => PClauseComplete D →
      ∀ R ∈ J.pat.regionBinders.map Prod.fst, J.A R = none)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intros; simp_all [Expr.regionBinders]
  case tLoc => intros; simp_all [Expr.regionBinders]
  case tData => intros; simp_all [Expr.regionBinders]
  case tApp => intros; simp_all [Expr.regionBinders]
  case tLet =>
    intro Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc R hR
    simp only [Expr.regionBinders, List.map_append, List.mem_append] at hR
    rcases hR with h | h
    · exact ih₁ hcc.1 R h
    · have h₂ := ih₂ hcc.2 R h
      refine Option.not_isSome_iff_eq_none.1 fun hs => ?_
      have := key_grows D₁ hcc.1 R hs
      simp only at this h₂
      rw [h₂] at this; simp at this
  case tCase =>
    intro Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc R hR
    simp only [Expr.regionBinders, List.mem_map] at hR
    obtain ⟨x, hx, rfl⟩ := hR
    obtain ⟨p, hp, hxp⟩ := mem_listRB.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ihp ⟨i, hi⟩ (hcc.2.2 _) _ (List.mem_map_of_mem hxp)
  case tStart =>
    intros; rename_i ih hcc R hR
    exact update_none (ih hcc R (by simpa [Expr.regionBinders] using hR))
  case tAdvTags =>
    intros; rename_i ih hcc R hR
    exact update_none (ih hcc R (by simpa [Expr.regionBinders] using hR))
  case tAdvField =>
    intros; rename_i ih hcc R hR
    exact update_none (ih hcc R (by simpa [Expr.regionBinders] using hR))
  case tAfter =>
    intros; rename_i ih hcc R hR
    exact update_none (ih hcc R (by simpa [Expr.regionBinders] using hR))
  case tRegion =>
    intro Γ Sg C A N U A'' N' U' R τ e t hfresh D hne hty ih hcc R' hR'
    simp only [Expr.regionBinders, List.map_cons, List.mem_cons] at hR'
    rcases hR' with rfl | h
    · simpa [AEnv.regionsOcc] using hfresh.2.2.2.1
    · exact update_none (ih hcc R' h)
  case tPat =>
    intro τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc R hR
    exact ih hcc R (by simpa [Pat.regionBinders] using hR)

/-- (1) The output allocation environment's keys are exactly the input's keys
and the subject's `letregion` binders (false for the region-allocation
judgment: T-LetRegion's output drops its binder). -/
theorem dom_out {J : Judg} (D : Legacy.HasType DD FD Θ J) (hcc : ClauseComplete D) (R : Region) :
    (J.A' R).isSome ↔ (J.A R).isSome ∨ R ∈ J.e.regionBinders.map Prod.fst :=
  ⟨aenv_keys D hcc R, fun h => h.elim (key_grows D hcc R) (binders_out D hcc R)⟩

/-- (1), the clause analogue. -/
theorem pat_dom_out {J : PJudg} (D : Legacy.PatType DD FD Θ J) (hcc : PClauseComplete D)
    (R : Region) :
    (J.A' R).isSome ↔ (J.A R).isSome ∨ R ∈ J.pat.regionBinders.map Prod.fst := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    simpa [Pat.regionBinders] using dom_out D hcc R

/-- (2), the clause analogue of `binders_fresh`. -/
theorem pat_binders_fresh {J : PJudg} (D : Legacy.PatType DD FD Θ J) (hcc : PClauseComplete D) :
    ∀ R ∈ J.pat.regionBinders.map Prod.fst, J.A R = none := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    intro R hR
    exact binders_fresh D hcc R (by simpa [Pat.regionBinders] using hR)

/-- The core of (3), at T-Case's clause premises: clauses typed at one shared
output bind the same regions. -/
theorem clauses_share_binders {τs'' : Ty} {ls : Loc} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A : AEnv} {N U : LocSet} {A' : AEnv} {N' U' : LocSet} {pats : List Pat} {t : LTy}
    (Dpat : (i : Fin pats.length) →
      Legacy.PatType DD FD Θ ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, A', N', U', pats[i], t⟩)
    (hcc : ∀ i, PClauseComplete (Dpat i)) (i j : Fin pats.length) {R : Region}
    (hR : R ∈ pats[i].regionBinders.map Prod.fst) : R ∈ pats[j].regionBinders.map Prod.fst := by
  have hout : (A' R).isSome := (pat_dom_out (Dpat i) (hcc i) R).2 (Or.inr hR)
  have hin : A R = none := pat_binders_fresh (Dpat i) (hcc i) R hR
  rcases (pat_dom_out (Dpat j) (hcc j) R).1 hout with h | h
  · simp only at h; rw [hin] at h; simp at h
  · exact h

/-- (3) At a clause-complete T-Case node, a region some clause binds is bound
by every clause. No binder-uniqueness hypothesis. (False for the
region-allocation judgment: L18.) -/
theorem case_letregion_all_clauses {J : Judg} (D : Legacy.HasType DD FD Θ J)
    (hcc : ClauseComplete D)
    {v : Val} {pats : List Pat} (he : J.e = .case v pats) (i j : Fin pats.length) {R : Region}
    (hR : R ∈ pats[i].regionBinders.map Prod.fst) : R ∈ pats[j].regionBinders.map Prod.fst := by
  cases D with
  | tCase Γ Sg C A N U A' N' U' v' τs'' ls pats' t Dv hd hc Dpat =>
    obtain ⟨rfl, rfl⟩ := Expr.case.inj he
    exact clauses_share_binders Dpat hcc.2.2 i j hR
  | _ => cases he

/-- (4) A clause-complete T-Case node whose subject's region binders are
pairwise distinct, with at least two clauses, has no clause binding a region.
(False for the region-allocation judgment: L18.) -/
theorem case_letregion_restriction {J : Judg} (D : Legacy.HasType DD FD Θ J)
    (hcc : ClauseComplete D)
    {v : Val} {pats : List Pat} (he : J.e = .case v pats)
    (hnd : (J.e.regionBinders.map Prod.fst).Nodup) (h2 : 2 ≤ pats.length) :
    ∀ p ∈ pats, p.regionBinders = [] := by
  intro p hp
  rw [he] at hnd; simp only [Expr.regionBinders] at hnd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  by_contra hne
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  have hRi : x.1 ∈ pats[i].regionBinders.map Prod.fst := List.mem_map_of_mem hx
  let j : Fin pats.length := ⟨if i = 0 then 1 else 0, by split <;> omega⟩
  have hij : (⟨i, hi⟩ : Fin pats.length) ≠ j := by
    intro h; have := congrArg Fin.val h; simp only [j] at this; split at this <;> omega
  exact clause_binders_disjoint hnd ⟨i, hi⟩ j hij hRi
    (case_letregion_all_clauses D hcc he ⟨i, hi⟩ j hRi)

/-- (3), lifted to every `case` subterm of a derivation's subject. -/
theorem caseBindersUniform {J : Judg} (D : Legacy.HasType DD FD Θ J) (hcc : ClauseComplete D) :
    (Expr.CaseBindersUniform J.e) := by
  refine Legacy.HasType.rec
    (motive_1 := fun J D => ClauseComplete D → (Expr.CaseBindersUniform J.e))
    (motive_2 := fun J D => PClauseComplete D → (Pat.CaseBindersUniform J.pat))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intros; trivial
  case tLoc => intros; trivial
  case tData => intros; trivial
  case tApp => intros; trivial
  case tLet =>
    intro Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc
    exact ⟨ih₁ hcc.1, ih₂ hcc.2⟩
  case tCase =>
    intro Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc
    refine ⟨fun p hp q hq R hR => ?_, (Pat.listCaseBindersUniform_iff pats).2 fun p hp => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      exact clauses_share_binders Dpat hcc.2.2 ⟨i, hi⟩ ⟨j, hj⟩ hR
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ihp ⟨i, hi⟩ (hcc.2.2 _)
  case tStart => intros; rename_i ih hcc; exact ih hcc
  case tAdvTags => intros; rename_i ih hcc; exact ih hcc
  case tAdvField => intros; rename_i ih hcc; exact ih hcc
  case tAfter => intros; rename_i ih hcc; exact ih hcc
  case tRegion => intros; rename_i ih hcc; exact ih hcc
  case tPat =>
    intro τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc
    exact ih hcc

/-- (4), lifted to every `case` subterm of a derivation's subject whose region
binders are pairwise distinct. -/
theorem caseRegionFree {J : Judg} (D : Legacy.HasType DD FD Θ J) (hcc : ClauseComplete D)
    (hnd : (J.e.regionBinders.map Prod.fst).Nodup) : (Expr.CaseRegionFree J.e) := by
  refine Legacy.HasType.rec
    (motive_1 := fun J D => ClauseComplete D → (J.e.regionBinders.map Prod.fst).Nodup →
      (Expr.CaseRegionFree J.e))
    (motive_2 := fun J D => PClauseComplete D → (J.pat.regionBinders.map Prod.fst).Nodup →
      (Pat.CaseRegionFree J.pat))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat
    D hcc hnd
  case tVar => intros; trivial
  case tLoc => intros; trivial
  case tData => intros; trivial
  case tApp => intros; trivial
  case tLet =>
    intro Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hnd
    simp only [Expr.regionBinders, List.map_append] at hnd
    exact ⟨ih₁ hcc.1 hnd.of_append_left, ih₂ hcc.2 hnd.of_append_right⟩
  case tCase =>
    intro Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hnd
    simp only [Expr.regionBinders] at hnd
    refine ⟨fun h2 p hp => ?_, (Pat.listCaseRegionFree_iff pats).2 fun p hp => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      by_contra hne
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      have hRi : x.1 ∈ pats[i].regionBinders.map Prod.fst := List.mem_map_of_mem hx
      let j : Fin pats.length := ⟨if i = 0 then 1 else 0, by split <;> omega⟩
      have hij : (⟨i, hi⟩ : Fin pats.length) ≠ j := by
        intro h; have := congrArg Fin.val h; simp only [j] at this; split at this <;> omega
      exact clause_binders_disjoint hnd ⟨i, hi⟩ j hij hRi
        (clauses_share_binders Dpat hcc.2.2 ⟨i, hi⟩ j hRi)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ihp ⟨i, hi⟩ (hcc.2.2 _) (clause_binders_nodup hnd (List.getElem_mem _))
  case tStart =>
    intros; rename_i ih hcc hnd; exact ih hcc (by simpa [Expr.regionBinders] using hnd)
  case tAdvTags =>
    intros; rename_i ih hcc hnd; exact ih hcc (by simpa [Expr.regionBinders] using hnd)
  case tAdvField =>
    intros; rename_i ih hcc hnd; exact ih hcc (by simpa [Expr.regionBinders] using hnd)
  case tAfter =>
    intros; rename_i ih hcc hnd; exact ih hcc (by simpa [Expr.regionBinders] using hnd)
  case tRegion =>
    intros; rename_i ih hcc hnd
    simp only [Expr.regionBinders, List.map_cons] at hnd
    exact ih hcc (List.nodup_cons.1 hnd).2
  case tPat =>
    intro τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hnd
    exact ih hcc (by simpa [Pat.regionBinders] using hnd)

/-! ### Program level -/

section program
variable {P : Program} {b : Boot}

/-- The main derivation of a program typable by the fixed-environment judgment whose
`case`s all have a clause binds, at every `case` subterm, the same regions in
every clause (typability alone: no annotation or SinglyBound hypothesis). -/
theorem typable_main_caseBindersUniform (h : Legacy.Typable P b)
    (hne : (Expr.ClausesNonempty P.main)) : (Expr.CaseBindersUniform P.main) := by
  obtain ⟨A', N', U', t, ⟨Dp⟩⟩ := h
  cases Dp with
  | tProg τR hwf hfuns hnames hnoloc hR D hdisch hroot =>
    exact caseBindersUniform D (cc_of_clausesNonempty D hne)

/-- (5) In the main expression of a program admitted by `Legacy.Admitted`, no
`case` with two or more clauses has a clause binding a region. Clause
completeness comes from `cc_of_declOK` and `RegionAlloc.declOK_legacy`. False
for the region-allocation `Admitted`: L18. -/
theorem admitted_main_caseRegionFree (h : Legacy.Admitted P b) :
    (Expr.CaseRegionFree P.main) := by
  obtain ⟨hc, hdecl, hsb, A', N', U', t, ⟨Dp⟩⟩ := h
  cases Dp with
  | tProg τR hwf hfuns hnames hnoloc hR D hdisch hroot =>
    exact caseRegionFree D (cc_of_declOK (RegionAlloc.declOK_legacy hc hdecl hwf) D)
      hsb.2.1.of_append_left.of_append_left

end program

/-! ### The adequacy witness's Program 2 (fixed-environment judgment)

The definitions of `SoCal.Witness` (modules `SoCal.Adequacy.Witness` and the generated
`SoCal.Examples.Programs.Witness`) that the
regression reads, repeated here, and its T-Program derivation `hprog2` stated
for `Legacy.HasType` at `Legacy.programTheta P2 b1`. -/

namespace Witness

def tNat : Ty := ⟨0⟩
def kZ : Con := ⟨0⟩
def kS : Con := ⟨1⟩
def rR : Region := ⟨0⟩
def aL : Atom := ⟨0⟩
def aL1 : Atom := ⟨1⟩
def aL3 : Atom := ⟨2⟩
def vx : Var := ⟨0⟩
def vy : Var := ⟨1⟩
def vz : Var := ⟨2⟩
def ρ0 : Pos := ⟨rR, []⟩

def decls : Decls := [⟨tNat, [(kZ, []), (kS, [tNat])]⟩]

def b1 : Boot := ⟨rR, aL, tNat⟩

def pats2 : List Pat :=
  [.mk kZ [] (.val (.var vy)), .mk kS [(vz, ⟨tNat, ⟨aL3, ρ0⟩⟩)] (.val (.var vy))]

def body2B : Expr :=
  .letE vx ⟨tNat, Loc.root aL1 rR⟩ (.datacon kZ (Loc.root aL1 rR) [])
    (.letE vy ⟨tNat, Loc.root aL rR⟩ (.datacon kS (Loc.root aL rR) [.var vx])
      (.case (.var vy) pats2))

def main2 : Expr := .letloc (Loc.root aL1 rR) (.advTags (Loc.root aL rR) kS) body2B

def P2 : Program := ⟨decls, [], main2⟩

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔ τ = tNat ∧ ((K = kZ ∧ τs = []) ∨ (K = kS ∧ τs = [tNat])) := by
  simp [InCtors, decls, eq_comm, and_comm]

theorem not_inFac (κ : Key) : ¬ InFac decls tNat κ := by
  rintro ⟨τs, τj, hK, -, hj, hne⟩
  rw [inCtors_iff] at hK
  rcases hK with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · simp at hj
  · exact hne (List.mem_singleton.1 (List.mem_of_getElem? hj))

theorem pathOf_iff (π : Path) : PathOf decls tNat π ↔ π = [] := by
  constructor
  · rintro (_ | ⟨_, _, _, _, h, _, _⟩)
    · rfl
    · exact absurd h (not_inFac _)
  · rintro rfl; exact .nil _

theorem wfDecl : WfDecl decls where
  names_unique := by decide
  complete := by
    intro d hd K τs hK τ' hτ'
    simp [decls] at hd; subst hd
    simp at hK
    rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp at hτ'
    · simp at hτ'; subst hτ'; exact ⟨_, List.mem_singleton_self _, rfl⟩
  ordered := by
    intro d hd K τs hK
    simp [decls] at hd; subst hd
    simp at hK
    refine ⟨0, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · intro j _ h; simp at h
    · intro j _ h; simp at h; subst h; rfl
  acyclic := by
    intro τ h
    have : ∀ a c, Packs decls a c → False := by
      rintro a c ⟨K, τs, hK, hc, hne⟩
      rw [inCtors_iff] at hK
      rcases hK with ⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · simp at hc
      · exact hne (List.mem_singleton.1 hc)
    cases h with
    | single h => exact this _ _ h
    | tail _ h => exact this _ _ h
  inhabited := by
    intro d hd; simp [decls] at hd; subst hd; simp

@[simp] theorem P2_decls : P2.decls = decls := rfl
@[simp] theorem P2_funs : P2.funs = [] := rfl
@[simp] theorem P2_main : P2.main = main2 := rfl
@[simp] theorem b1_R : b1.R = rR := rfl
@[simp] theorem b1_L : b1.L = aL := rfl
@[simp] theorem b1_τ : b1.τ = tNat := rfl

/-- `Legacy.BRel P2 b1`: only the bootstrap pair (P2 has no `letregion`). -/
theorem brel2_iff {R : Region} {τ : Ty} : Legacy.BRel P2 b1 R τ ↔ R = rR ∧ τ = tNat := by
  simp [Legacy.BRel, P2, main2, body2B, pats2, b1, Expr.letregions, Pat.listLetregions,
    Pat.letregions]

theorem hcons2 : Legacy.ConsistentAnnotations P2 b1 := by
  intro R τ₁ τ₂ h₁ h₂
  rw [brel2_iff] at h₁ h₂
  rw [h₁.2, h₂.2]

theorem hdecl2 : Legacy.DeclaredAnnotations P2 b1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P2, main2, body2B, pats2, Expr.letregions, Pat.listLetregions, Pat.letregions]
  · simp [P2, main2, body2B, pats2, Expr.starts, LocExpr.starts, Pat.listStarts, Pat.starts]
  · simp [P2]
  · exact ⟨_, List.mem_singleton_self _, rfl⟩

theorem hsb2 : Legacy.SinglyBound P2.main P2.funs b1.L b1.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab
    simp [P2, main2, body2B, pats2, Expr.atomBinders, Pat.listAtomBinders, Pat.atomBinders] at hab
    rcases hab with rfl | rfl <;> decide
  · intro rb hrb
    simp [P2, main2, body2B, pats2, Expr.regionBinders, Pat.listRegionBinders,
      Pat.regionBinders] at hrb
  · intro i hi; simp [P2] at hi

local notation "Θ2" => Legacy.programTheta P2 b1

theorem theta_iff {R : Region} {τ : Ty} : Θ2 R = some τ ↔ R = rR ∧ τ = tNat := by
  rw [RegionAlloc.legacy_theta_iff hcons2, brel2_iff]

theorem hΘ : Θ2 rR = some tNat := theta_iff.2 ⟨rfl, rfl⟩

theorem typeAt_iff {π : Path} {τ : Ty} : TypeAt decls tNat π τ ↔ π = [] ∧ τ = tNat := by
  constructor
  · rintro (_ | ⟨_, _, _, _, _, h, _, _⟩)
    · exact ⟨rfl, rfl⟩
    · exact absurd h (not_inFac _)
  · rintro ⟨rfl, rfl⟩; exact .nil _

theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls Θ2 R π ↔ R = rR ∧ π = [] := by
  simp [RegPath, theta_iff, pathOf_iff]

theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls Θ2 R π π' ↔ R = rR ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨rfl, rfl⟩ := theta_iff.1 h1
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _).1 h3
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨tNat, tNat, [], hΘ, .nil _, .nil _, rfl⟩

attribute [local simp] regPath_iff inDesc_iff typeAt_iff pathOf_iff theta_iff hΘ

theorem inC_S : InCtors decls tNat kS [tNat] := (inCtors_iff _ _ _).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
theorem inC_Z : InCtors decls tNat kZ [] := (inCtors_iff _ _ _).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

@[simp] theorem nf_S : numFactored [tNat] tNat = 0 := by decide
@[simp] theorem nf_Z : numFactored [] tNat = 0 := rfl

local macro "wsimp" : tactic => `(tactic| simp [ρ0, Loc.root, Legacy.rootFamily, Legacy.bootA,
  constFam, famDescUpdate, AEnv.set, Function.update_apply, InFieldLinks, LocExpr.IsAdvField, aL,
  aL1, rR, Loc.mk.injEq, Pos.mk.injEq, AtomFreshEnvs, TEnv.atoms, LocSet.atoms, CEnv.atoms,
  AEnv.atoms, locAtoms, LocExpr.locs, AObs] )

/-- The `case` subderivation, at any environments where `y : Nat@L^R`, `L^R ∈ Σ`
and the clause binder's atom `L3` is fresh (fixed-environment judgment). -/
noncomputable def caseDeriv (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
    (hΓ : Γ vy = some ⟨tNat, Loc.root aL rR⟩) (hS : Loc.root aL rR ∈ Sg)
    (hfresh : AtomFreshEnvs aL3 Γ Sg C A N U) :
    Legacy.HasType decls [] Θ2
      ⟨Γ, Sg, C, A, N, U, A, N, U, .case (.var vy) pats2, ⟨tNat, Loc.root aL rR⟩⟩ :=
  Legacy.HasType.tCase Γ Sg C A N U A N U (.var vy) tNat (Loc.root aL rR) pats2
    ⟨tNat, Loc.root aL rR⟩
    (Legacy.HasType.tVar _ _ _ _ _ _ vy tNat tNat _ hΓ hS hΘ (.nil _))
    (by decide)
    (fun K' τs' h => by
      rw [inCtors_iff] at h
      rcases h with ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
      · exact ⟨_, List.mem_cons_self .., rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩)
    (fun i => match i with
      | ⟨0, _⟩ =>
        Legacy.PatType.tPat tNat (Loc.root aL rR) Γ Sg C A N U A N U kZ [] (.val (.var vy))
          ⟨tNat, Loc.root aL rR⟩ [] inC_Z rfl (fun i hi => absurd hi (by simp)) (by simp)
          List.nodup_nil List.nodup_nil (by simp)
          (Legacy.HasType.tVar _ _ _ _ _ _ vy tNat tNat _ (by simpa [TEnv.extend] using hΓ)
            (Or.inl hS) hΘ (.nil _))
      | ⟨1, _⟩ =>
        Legacy.PatType.tPat tNat (Loc.root aL rR) Γ Sg C A N U A N U kS [(vz, ⟨tNat, ⟨aL3, ρ0⟩⟩)]
          (.val (.var vy)) ⟨tNat, Loc.root aL rR⟩ [tNat] inC_S rfl
          (fun i hi _ => by
            simp at hi; subst hi; simp [Loc.root, ρ0])
          (by simpa using hfresh) (by simp) (by simp)
          (by simp [Loc.root, ρ0, aL, aL3])
          (Legacy.HasType.tVar _ _ _ _ _ _ vy tNat tNat _
            (by simpa [TEnv.extend, Function.update_apply, vy, vz] using hΓ)
            (Or.inl hS) hΘ (.nil _))
      | ⟨n + 2, h⟩ => absurd h (by simp [pats2]))

/-- Every atom a family holds is `L` or `L1`. -/
def GoodFam (F : Path → Option Atom) : Prop := ∀ π a, F π = some a → a = aL ∨ a = aL1

theorem goodFam_all (F : Path → Option Atom) (π : Path) (h : GoodFam F) {a : Atom}
    (hF : F π = some a) : a = aL ∨ a = aL1 := h π a hF

theorem goodFam_const : GoodFam (constFam decls Θ2 rR aL) := by
  intro π a h; unfold constFam at h; split_ifs at h; cases h; exact Or.inl rfl

theorem goodFam_fdu {F : Path → Option Atom} {L : Atom} (hF : GoodFam F) (hL : L = aL ∨ L = aL1) :
    GoodFam (famDescUpdate decls Θ2 F rR [] L) := by
  intro π a h; unfold famDescUpdate at h; split_ifs at h
  · cases h; exact hL
  · exact hF π a h

/-- T-Program for Program 2, fixed-environment judgment (the counterpart of
`SoCal.Witness.hprog2`). -/
theorem hprog2 : ∃ A' N' U', Nonempty
    (Legacy.ProgType Θ2 P2 b1.R b1.L A' N' U' ⟨tNat, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨Legacy.ProgType.tProg _ _ _ _ tNat wfDecl (fun i => absurd i.2 (by simp))
    List.nodup_nil
    ⟨by simp, by simp [main2, body2B, pats2, Expr.locvals, Val.locvals, Pat.listLocvals,
      Pat.locvals]⟩ hΘ
    (Legacy.HasType.tAdvTags (fun _ => none) ∅
      (Function.update (fun _ => none) (Loc.root aL rR) (some (.start rR tNat)))
      (Legacy.bootA P2.decls Θ2 rR aL) (Legacy.rootFamily P2.decls Θ2 aL rR) ∅
      _ _ _ aL1 aL aL ρ0 kS tNat tNat [tNat] (constFam P2.decls Θ2 rR aL) body2B
      ⟨tNat, Loc.root aL rR⟩
      (by wsimp) (by wsimp) hΘ (.nil _) inC_S (by decide)
      ⟨rfl, by wsimp, 0, fun _ => aL, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
      ⟨by omega, rfl, fun _ => aL, rfl, rfl, fun k h1 h2 => absurd h2 (by simp; omega)⟩
      (fun κ π' h => absurd ((pathOf_iff _).1 h) (by simp))
      ?hfresh ?hN'' (by wsimp) (by wsimp)
      (Legacy.HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vx tNat (Loc.root aL1 rR) _ _ _
        (Legacy.HasType.tData _ _ _ _ _ _ kZ aL1 ρ0 [] tNat tNat [] (fun _ => aL1) (fun _ => aL1)
          (famDescUpdate P2.decls Θ2 (constFam P2.decls Θ2 rR aL) rR [] aL1)
          inC_Z hΘ (.nil _) rfl rfl
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun h => absurd h (by simp))
          (fun k h1 h2 => absurd h2 (by simp; omega))
          (by wsimp) (by wsimp)
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun π' h hne => absurd ((pathOf_iff _).1 h) hne)
          ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun t ht => absurd ht (by simp))
          (by wsimp)
          (fun j => absurd j.2 (by simp))
          (fun t => absurd t.2 (by simp)))
        (Legacy.HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vy tNat (Loc.root aL rR) _ _ _
          (Legacy.HasType.tData _ _ _ _ _ _ kS aL ρ0 [.var vx] tNat tNat [tNat] (fun _ => aL)
            (fun _ => aL1)
            (famDescUpdate P2.decls Θ2
              (famDescUpdate P2.decls Θ2 (constFam P2.decls Θ2 rR aL) rR [] aL1) rR [] aL1)
            inC_S hΘ (.nil _) rfl rfl
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun _ => by wsimp)
            (fun k h1 h2 => absurd h2 (by simp; omega))
            (by wsimp) (by wsimp)
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun π' h hne => absurd ((pathOf_iff _).1 h) hne)
            ⟨fun _ => by wsimp, fun h => absurd h (by simp)⟩
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun t ht => by wsimp)
            (by wsimp)
            (fun j => absurd j.2 (by simp))
            (fun t => match t with
              | ⟨0, _⟩ => Legacy.HasType.tVar _ _ _ _ _ _ vx tNat tNat (Loc.root aL1 rR) (by simp)
                    (by simp) hΘ (.nil _)
              | ⟨n + 1, h⟩ => absurd h (by simp)))
          (caseDeriv _ _ _ _ _ _ (by simp [vx, vy]) (by simp) ?hfresh3))))
    ?hdisch ?hroot⟩⟩
  case hN'' => wsimp
  case hdisch => ext ⟨a, r, p⟩; wsimp; intro h1 h2 h3; simp [h1, h2, h3]
  case hfresh3 =>
    refine ⟨?_, by wsimp; decide, ?_, ?_, ?_, by wsimp; decide⟩
    · rintro ⟨x, t, h, he⟩
      simp only [Function.update_apply] at h
      split_ifs at h <;> cases h <;> simp [Loc.root, aL, aL1, aL3] at he
    · rintro ⟨l, le, h, he⟩
      simp only [Function.update_apply] at h
      split_ifs at h with h1 h2 <;> cases h
      · subst h1; simp [locAtoms, LocExpr.locs, aL, aL1, aL3] at he
      · subst h2; simp [locAtoms, LocExpr.locs, Loc.root, aL, aL3] at he
    · rintro ⟨R, F, π, hA, hF⟩
      simp only [AEnv.set, Legacy.bootA, Function.update_apply] at hA
      split_ifs at hA <;> cases hA <;>
        simpa [aL, aL1, aL3] using (goodFam_all _ _ (by first
          | exact goodFam_fdu (goodFam_fdu (goodFam_fdu goodFam_const (.inr rfl)) (.inr rfl)) (.inl rfl)
          | exact goodFam_fdu (goodFam_fdu goodFam_const (.inr rfl)) (.inr rfl)
          | exact goodFam_const) hF)
    · rintro ⟨l, hl, he⟩
      simp [Legacy.rootFamily] at hl
      rcases hl with ⟨⟨h1, -⟩, -⟩
      rcases h1 with h1 | h1 <;> (rw [h1.1] at he; simp [aL, aL1, aL3] at he)
  case hfresh =>
    refine ⟨by wsimp, by wsimp, by wsimp, ?_, ?_, by wsimp⟩
    · rintro ⟨R, F, π, hA, hF⟩
      unfold Legacy.bootA at hA
      split_ifs at hA
      cases hA
      unfold constFam at hF
      split_ifs at hF
      simp [aL, aL1] at hF
    · rintro ⟨l, hl, he⟩
      simp [Legacy.rootFamily] at hl
      rw [hl.1] at he
      simp [aL, aL1] at he
  case hroot => wsimp

end Witness

/-! ### Regression: the witness's Program 2 with one `letregion` in a clause -/

def rR3 : Region := ⟨7⟩

/-- `Witness.pats2`, the `Z` clause's branch wrapped in `letregion R3 : Nat`. -/
def patsBad : List Pat :=
  [.mk Witness.kZ [] (.letregion rR3 Witness.tNat (.val (.var Witness.vy))),
   .mk Witness.kS [(Witness.vz, ⟨Witness.tNat, ⟨Witness.aL3, Witness.ρ0⟩⟩)]
     (.val (.var Witness.vy))]

def mainBad : Expr :=
  .letloc (Loc.root Witness.aL1 Witness.rR) (.advTags (Loc.root Witness.aL Witness.rR) Witness.kS)
    (.letE Witness.vx ⟨Witness.tNat, Loc.root Witness.aL1 Witness.rR⟩
      (.datacon Witness.kZ (Loc.root Witness.aL1 Witness.rR) [])
      (.letE Witness.vy ⟨Witness.tNat, Loc.root Witness.aL Witness.rR⟩
        (.datacon Witness.kS (Loc.root Witness.aL Witness.rR) [.var Witness.vx])
        (.case (.var Witness.vy) patsBad)))

def Pbad : Program := ⟨Witness.decls, [], mainBad⟩

abbrev b : Boot := Witness.b1

/-- The unchanged program is admitted by `Legacy.Admitted` (its T-Program
derivation is `Witness.hprog2`, stated for `Legacy.HasType`). -/
theorem paired_admitted : Legacy.Admitted Witness.P2 b := by
  obtain ⟨A', N', U', h⟩ := Witness.hprog2
  exact ⟨Witness.hcons2, Witness.hdecl2, Witness.hsb2, A', N', U', _, h⟩

/-- The one change: the `Z` clause's branch `y` becomes `letregion R3 : Nat in y`. -/
theorem one_change :
    Witness.P2.main = .letloc (Loc.root Witness.aL1 Witness.rR)
      (.advTags (Loc.root Witness.aL Witness.rR) Witness.kS) Witness.body2B ∧
    Witness.pats2 = [.mk Witness.kZ [] (.val (.var Witness.vy)), patsBad[1]] ∧
    mainBad = .letloc (Loc.root Witness.aL1 Witness.rR)
      (.advTags (Loc.root Witness.aL Witness.rR) Witness.kS)
      (.letE Witness.vx ⟨Witness.tNat, Loc.root Witness.aL1 Witness.rR⟩
        (.datacon Witness.kZ (Loc.root Witness.aL1 Witness.rR) [])
        (.letE Witness.vy ⟨Witness.tNat, Loc.root Witness.aL Witness.rR⟩
          (.datacon Witness.kS (Loc.root Witness.aL Witness.rR) [.var Witness.vx])
          (.case (.var Witness.vy)
            [.mk Witness.kZ [] (.letregion rR3 Witness.tNat (.val (.var Witness.vy))),
             patsBad[1]]))) :=
  ⟨rfl, rfl, rfl⟩

/-- No T-Program derivation of the fixed-environment judgment exists, at any outputs and
located type: the `Z` clause binds `R3` and the `S` clause does not
(`typable_main_caseBindersUniform`). In the region-allocation judgment the
analogous program is typable (I09's `Pout`; see also L18). -/
theorem rejected_typable : ¬ Legacy.Typable Pbad b := by
  intro h
  have hu := typable_main_caseBindersUniform h (by
    simp [Pbad, mainBad, patsBad, Expr.ClausesNonempty, Pat.listClausesNonempty,
      Pat.ClausesNonempty])
  simp [Pbad, mainBad, patsBad, Expr.CaseBindersUniform, Pat.regionBinders,
    Expr.regionBinders] at hu

/-- Rejected by `Legacy.Admitted`, from `admitted_main_caseRegionFree`. -/
theorem rejected : ¬ Legacy.Admitted Pbad b := by
  intro h
  have hu := admitted_main_caseRegionFree h
  simp [Pbad, mainBad, patsBad, Expr.CaseRegionFree, Pat.regionBinders,
    Expr.regionBinders] at hu

end SoCal.Examples.Findings.CaseLetregion

/-
Typing gives clause-distinctness: T-Pattern requires a clause's variables
pairwise distinct and its annotation atoms pairwise distinct, so every clause
of a typed term has both. T-FunctionDef gives the same for a declared body,
with distinct parameters and distinct quantified atoms. These discharge the
definedness premises of D-Let-Val, D-Case and D-App at a typed redex.
-/
import SoCal.Dynamic

namespace SoCal

variable {DD : Decls} {FD : List FunDecl}

/-- Every clause of a typed term binds pairwise distinct variables and
pairwise distinct annotation atoms. -/
theorem HasType.clauseDistinct {Θ : Theta} {J : Judg} (D : HasType DD FD Θ J) :
    J.e.ClauseDistinct := by
  refine HasType.rec (motive_1 := fun Θ J _ => J.e.ClauseDistinct)
    (motive_2 := fun Θ J _ => J.pat.ClauseDistinct)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros; rfl
  case tLoc => intros; rfl
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂
    exact Expr.clauseDistinct_letE.2 ⟨ih₁, ih₂⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp
    refine Expr.clauseDistinct_case.2 fun p hp => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ihp ⟨i, hi⟩
  case tStart => intros; rename_i ih; exact Expr.clauseDistinct_letloc.2 ih
  case tAdvTags => intros; rename_i ih; exact Expr.clauseDistinct_letloc.2 ih
  case tAdvField => intros; rename_i ih; exact Expr.clauseDistinct_letloc.2 ih
  case tAfter => intros; rename_i ih; exact Expr.clauseDistinct_letloc.2 ih
  case tData => intros; rfl
  case tApp => intros; rfl
  case tRegion => intros; rename_i ih; exact Expr.clauseDistinct_letregion.2 ih
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih
    exact Pat.clauseDistinct_mk.2 ⟨hxd, hLd, ih⟩

/-- A typed clause binds pairwise distinct variables and pairwise distinct
annotation atoms, and its branch is clause-distinct. -/
theorem PatType.clauseDistinct {Θ : Theta} {J : PJudg} (D : PatType DD FD Θ J) :
    J.pat.ClauseDistinct := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    exact Pat.clauseDistinct_mk.2 ⟨hxd, hLd, D.clauseDistinct⟩

/-- T-FunctionDef: a declaration's parameters are pairwise distinct, its
scheme's quantified atoms are pairwise distinct, and its body is
clause-distinct. -/
theorem FunOk.guards {Θ : Theta} {fd : FunDecl} (h : FunOk DD FD Θ fd) :
    fd.params.Nodup ∧ (fd.scheme.quant.map Prod.fst).Nodup ∧ fd.body.ClauseDistinct := by
  cases h with
  | tFun N' U' hshape hatoms hvars D hdisch hU hR => exact ⟨hvars, hatoms, D.clauseDistinct⟩

/-- D-App's definedness premises make its location substitution well formed
(def:locsubst): equal lengths (the scheme's shape and the call's location
count), pairwise distinct root atoms, one target prefix per domain region; one
target atom per root atom follows from the distinct atoms. -/
theorem BStep.app_locSubst_wf {ts : Scheme} {locs : List Loc} {n : ℕ} (hshape : ts.Shaped n)
    (hlocs : locs.length = n + 1)
    (hcons : ∀ i κ (hi : i < ts.quant.length) (hκ : κ < ts.quant.length)
      (hi' : i < locs.length) (hκ' : κ < locs.length),
      ts.quant[i].2 = ts.quant[κ].2 → locs[i].pos = locs[κ].pos)
    (hqnd : (ts.quant.map (·.1)).Nodup) : (⟨ts.quant, locs⟩ : LocSubst).WF := by
  refine ⟨by simp [hshape.1, hlocs], hqnd, fun i j hi hj hi' hj' h => hcons i j hi hj hi' hj' h,
    fun i j hi hj hi' hj' h => ?_⟩
  have hij : i = j :=
    (List.Nodup.getElem_inj_iff hqnd (hi := by simpa using hi) (hj := by simpa using hj)).1
      (by simpa using h)
  subst hij; rfl

end SoCal

/-
Name permutations and the term operations of the step relation
(thm:equivariance, the step half's term-level commutations).

1. Capture-avoiding substitution commutes with a permutation at CLOSED
   substituted values (at an open value the canonical fresh-binder choice reads
   name order, SoCal/Findings/EquivarianceOrder.lean).
2. Freshen commutes with a permutation when the supply is permuted too; the
   dynamic freshness predicates are transported. Variable freshness needs `π`
   to fix the function names (`FixesCalls`, `FixesFuns`): `Expr.allVars` and
   `FunDecl.vars` count a call's function name, which `π.expr` does not rename.
   Helpers live in `NamePerm.Subst`.
3. The other contracta's term operations (location maps, atom and region
   renamings, location substitution, `casePos`, `MEnv.extendList`) commute.
-/
import SoCal.Perm.Basic

namespace SoCal

namespace NamePerm

variable (π : NamePerm)

/-! ### Part 1: substitution at closed values -/

/-- Every value a substitution sends a variable to is closed. -/
def ClosedSubst (s : Var → Option Val) : Prop := ∀ y v, s y = some v → v.vars = []

/-- The pushforward of a substitution: `(π s) y = π (s (π⁻¹ y))`. -/
def substMap (s : Var → Option Val) : Var → Option Val := fun y => (s (π.v.symm y)).map π.val

@[simp] theorem substMap_apply (s : Var → Option Val) (x : Var) :
    π.substMap s (π.v x) = (s x).map π.val := by simp [substMap]

namespace Subst

theorem val_vars (v : Val) : (π.val v).vars = v.vars.map π.v := by cases v <;> rfl

theorem val_substV (s : Var → Option Val) (v : Val) :
    π.val (v.substV s) = (π.val v).substV (π.substMap s) := by
  cases v with
  | var x => simp only [Val.substV, val, substMap_apply]; cases s x <;> rfl
  | locval l => rfl

end Subst

open Subst

theorem ClosedSubst.substMap {s : Var → Option Val} (h : ClosedSubst s) :
    ClosedSubst (π.substMap s) := by
  intro y v hv
  simp only [NamePerm.substMap, Option.map_eq_some_iff] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  simp [val_vars, h _ w hw]

theorem ClosedSubst.dropVars {s : Var → Option Val} (h : ClosedSubst s) (xs : List Var) :
    ClosedSubst (SoCal.dropVars s xs) := by
  intro y v hv
  simp only [SoCal.dropVars] at hv
  split_ifs at hv
  exact h y v hv

theorem substMap_dropVars (s : Var → Option Val) (xs : List Var) :
    π.substMap (dropVars s xs) = dropVars (π.substMap s) (xs.map π.v) := by
  funext y
  simp only [substMap, dropVars, List.mem_map]
  by_cases hy : π.v.symm y ∈ xs
  · have h2 : ∃ a ∈ xs, π.v a = y := ⟨_, hy, by simp⟩
    simp only [hy, h2, ↓reduceIte]; rfl
  · have h2 : ¬ ∃ a ∈ xs, π.v a = y := by
      rintro ⟨z, hz, rfl⟩; simp at hy; exact hy hz
    simp only [hy, h2, ↓reduceIte]

namespace Subst

theorem rangeVars_closed {s : Var → Option Val} (h : ClosedSubst s) (xs : List Var) :
    rangeVars s xs = [] := by
  simp only [rangeVars, List.flatMap_eq_nil_iff]
  intro y _
  cases hs : s y with
  | none => rfl
  | some v => simp [h y v hs]

theorem renameBinders_nil (avoid : List Var) :
    ∀ xs : List Var, renameBinders avoid [] xs = (xs, fun _ => none)
  | [] => rfl
  | x :: xs => by
    simp only [renameBinders, List.not_mem_nil, ↓reduceIte, renameBinders_nil avoid xs,
      Prod.mk.injEq, true_and]
    funext y; split_ifs <;> rfl

theorem overlay_none (s : Var → Option Val) : overlay (fun _ => none) s = s := by
  funext y; rfl

theorem zip_fst_snd {α β : Type} : ∀ bs : List (α × β), (bs.map (·.1)).zip (bs.map (·.2)) = bs
  | [] => rfl
  | _ :: bs => by simp [zip_fst_snd bs]

theorem letE_closed {s : Var → Option Val} (h : ClosedSubst s) (x : Var) (t : LTy) (e₁ e₂ : Expr) :
    (Expr.letE x t e₁ e₂).substV s = .letE x t (e₁.substV s) (e₂.substV (dropVars s [x])) := by
  simp only [Expr.substV, rangeVars_closed (h.dropVars [x]), renameBinders_nil, overlay_none]
  rfl

theorem pat_closed {s : Var → Option Val} (h : ClosedSubst s) (K : Con) (bs : List (Var × LTy))
    (e : Expr) :
    (Pat.mk K bs e).substV s = .mk K bs (e.substV (dropVars s (bs.map (·.1)))) := by
  simp only [Pat.substV, rangeVars_closed (h.dropVars _), renameBinders_nil, overlay_none,
    zip_fst_snd]

end Subst

open Subst in
mutual
/-- Capture-avoiding substitution at closed values commutes with a permutation. -/
theorem expr_substV : ∀ (e : Expr) (s : Var → Option Val), ClosedSubst s →
    π.expr (e.substV s) = (π.expr e).substV (π.substMap s)
  | .val v, s, _ => by simp only [Expr.substV, expr, val_substV]
  | .app f ls vs, s, _ => by
    simp only [Expr.substV, expr, List.map_map, Function.comp_def, val_substV]
  | .datacon K l vs, s, _ => by
    simp only [Expr.substV, expr, List.map_map, Function.comp_def, val_substV]
  | .letE x t e₁ e₂, s, h => by
    rw [letE_closed h, expr, expr, letE_closed (h.substMap π), expr_substV e₁ s h,
      expr_substV e₂ _ (h.dropVars _), substMap_dropVars]
    rfl
  | .letloc l le e, s, h => by simp only [Expr.substV, expr, expr_substV e s h]
  | .letregion R τ e, s, h => by simp only [Expr.substV, expr, expr_substV e s h]
  | .case v ps, s, h => by simp only [Expr.substV, expr, val_substV, pats_substV ps s h]
theorem pats_substV : ∀ (ps : List Pat) (s : Var → Option Val), ClosedSubst s →
    π.pats (Pat.listSubstV s ps) = Pat.listSubstV (π.substMap s) (π.pats ps)
  | [], _, _ => rfl
  | p :: ps, s, h => by
    simp only [Pat.listSubstV, pats, pat_substV p s h, pats_substV ps s h]
theorem pat_substV : ∀ (p : Pat) (s : Var → Option Val), ClosedSubst s →
    π.pat (p.substV s) = (π.pat p).substV (π.substMap s)
  | .mk K bs e, s, h => by
    rw [pat_closed h, pat, pat, pat_closed (h.substMap π), expr_substV e _ (h.dropVars _),
      substMap_dropVars, List.map_map, List.map_map]
    rfl
end

namespace Subst

theorem vecSubst_nil_left (vs : List Val) (y : Var) : vecSubst [] vs y = none := rfl
theorem vecSubst_nil_right (xs : List Var) (y : Var) : vecSubst xs [] y = none := by
  cases xs <;> rfl
theorem vecSubst_cons (x : Var) (xs : List Var) (v : Val) (vs : List Val) (y : Var) :
    vecSubst (x :: xs) (v :: vs) y = if x = y then some v else vecSubst xs vs y := by
  by_cases h : x = y
  · simp [vecSubst, h]
  · simp [vecSubst, h]

end Subst

open Subst in
theorem substMap_vecSubst : ∀ (xs : List Var) (vs : List Val),
    π.substMap (vecSubst xs vs) = vecSubst (xs.map π.v) (vs.map π.val)
  | [], vs => by funext y; rfl
  | x :: xs, [] => by funext y; simp [substMap, vecSubst_nil_right]
  | x :: xs, v :: vs => by
    funext y
    have ih := congrFun (substMap_vecSubst xs vs) y
    simp only [substMap] at ih ⊢
    simp only [List.map_cons, vecSubst_cons, ← ih]
    by_cases h : x = π.v.symm y
    · subst h; simp
    · have h' : ¬ π.v x = y := fun h' => h (by rw [← h']; simp)
      simp [h, h']

open Subst in
theorem closedSubst_vecSubst : ∀ (xs : List Var) (vs : List Val), (∀ v ∈ vs, v.vars = []) →
    ClosedSubst (vecSubst xs vs)
  | [], _, _ => fun y v h => by simp [vecSubst_nil_left] at h
  | _ :: _, [], _ => fun y v h => by simp [vecSubst_nil_right] at h
  | x :: xs, w :: vs, hc => fun y v h => by
    rw [vecSubst_cons] at h
    split_ifs at h
    · cases h; exact hc _ List.mem_cons_self
    · exact closedSubst_vecSubst xs vs (fun u hu => hc u (List.mem_cons_of_mem _ hu)) y v h

/-- `e[x⃗/v⃗]` at closed values commutes with a permutation. -/
theorem expr_substVec (e : Expr) (xs : List Var) (vs : List Val) (hvs : ∀ v ∈ vs, v.vars = []) :
    π.expr (e.substVec xs vs) = (π.expr e).substVec (xs.map π.v) (vs.map π.val) := by
  simp only [Expr.substVec]
  rw [expr_substV π e _ (closedSubst_vecSubst xs vs hvs), substMap_vecSubst]

/-- `e[v/x]` at a closed value commutes with a permutation. -/
theorem expr_subst1 (e : Expr) (x : Var) (v : Val) (hv : v.vars = []) :
    π.expr (e.subst1 x v) = (π.expr e).subst1 (π.v x) (π.val v) :=
  expr_substVec π e [x] [v] (by simpa using hv)

/-! ### Part 2: Freshen commutes with a permutation of the supply -/

/-- The conjugated renaming `π ∘ ρn ∘ π⁻¹`, sort by sort. -/
def ren (ρn : Ren) : Ren :=
  ⟨fun a => π.a (ρn.atom (π.a.symm a)), fun r => π.r (ρn.region (π.r.symm r)),
    fun x => π.v (ρn.var (π.v.symm x))⟩

@[simp] theorem ren_id : π.ren Ren.id = Ren.id := by
  simp [ren, Ren.id]

namespace Subst

theorem ren_loc (ρn : Ren) (l : Loc) : (π.ren ρn).loc (π.loc l) = π.loc (ρn.loc l) := by
  simp [ren, Ren.loc, NamePerm.loc, NamePerm.pos]

theorem ren_lty (ρn : Ren) (t : LTy) : (π.ren ρn).lty (π.lty t) = π.lty (ρn.lty t) := by
  simp only [Ren.lty, lty_loc, lty_ty, ren_loc]; rfl

@[simp] theorem ren_region (ρn : Ren) (R : Region) : (π.ren ρn).region (π.r R) = π.r (ρn.region R) := by
  simp [ren]
@[simp] theorem ren_atom (ρn : Ren) (a : Atom) : (π.ren ρn).atom (π.a a) = π.a (ρn.atom a) := by
  simp [ren]
@[simp] theorem ren_var (ρn : Ren) (x : Var) : (π.ren ρn).var (π.v x) = π.v (ρn.var x) := by
  simp [ren]

theorem ren_val (ρn : Ren) (v : Val) : (π.ren ρn).val (π.val v) = π.val (ρn.val v) := by
  cases v with
  | var x => simp [ren, Ren.val, NamePerm.val]
  | locval l => simp only [Ren.val, NamePerm.val, ren_loc]

theorem ren_locExpr (ρn : Ren) (le : LocExpr) :
    (π.ren ρn).locExpr (π.locExpr le) = π.locExpr (ρn.locExpr le) := by
  cases le <;>
    simp only [Ren.locExpr, LocExpr.mapLocs, NamePerm.locExpr, LTy.mapLoc, lty_loc, lty_ty, ren_loc,
      ren_region] <;> rfl

theorem ren_updVar (ρn : Ren) (x x' : Var) :
    π.ren { ρn with var := Function.update ρn.var x x' } =
      { π.ren ρn with var := Function.update (π.ren ρn).var (π.v x) (π.v x') } := by
  simp only [ren, Ren.mk.injEq, true_and]
  funext y
  by_cases h : y = π.v x
  · subst h; simp
  · have h' : π.v.symm y ≠ x := fun h' => h (by rw [← h']; simp)
    simp [Function.update_of_ne h, Function.update_of_ne h']

theorem ren_updAtom (ρn : Ren) (a a' : Atom) :
    π.ren { ρn with atom := Function.update ρn.atom a a' } =
      { π.ren ρn with atom := Function.update (π.ren ρn).atom (π.a a) (π.a a') } := by
  simp only [ren, Ren.mk.injEq, and_true]
  funext y
  by_cases h : y = π.a a
  · subst h; simp
  · have h' : π.a.symm y ≠ a := fun h' => h (by rw [← h']; simp)
    simp [Function.update_of_ne h, Function.update_of_ne h']

theorem ren_updRegion (ρn : Ren) (R R' : Region) :
    π.ren { ρn with region := Function.update ρn.region R R' } =
      { π.ren ρn with region := Function.update (π.ren ρn).region (π.r R) (π.r R') } := by
  simp only [ren, Ren.mk.injEq, true_and, and_true]
  funext y
  by_cases h : y = π.r R
  · subst h; simp
  · have h' : π.r.symm y ≠ R := fun h' => h (by rw [← h']; simp)
    simp [Function.update_of_ne h, Function.update_of_ne h']

theorem takeVar_perm (s : Supply) :
    (π.supply s).takeVar = s.takeVar.map fun p => (π.v p.1, π.supply p.2) := by
  rcases s with ⟨as, rs, xs⟩; cases xs <;> rfl

theorem takeAtom_perm (s : Supply) :
    (π.supply s).takeAtom = s.takeAtom.map fun p => (π.a p.1, π.supply p.2) := by
  rcases s with ⟨as, rs, xs⟩; cases as <;> rfl

theorem takeRegion_perm (s : Supply) :
    (π.supply s).takeRegion = s.takeRegion.map fun p => (π.r p.1, π.supply p.2) := by
  rcases s with ⟨as, rs, xs⟩; cases rs <;> rfl

theorem takeBinders_perm (g : Var × LTy → Var × LTy) :
    ∀ (bs : List (Var × LTy)) (s : Supply),
    (π.supply s).takeBinders (bs.map g) =
      (s.takeBinders bs).map fun p => (p.1.map fun n => (π.v n.1, π.a n.2), π.supply p.2)
  | [], s => rfl
  | b :: bs, s => by
    simp only [List.map_cons, Supply.takeBinders, takeVar_perm]
    cases h1 : s.takeVar with
    | none => rfl
    | some p1 =>
      obtain ⟨x, s1⟩ := p1
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, takeAtom_perm]
      cases h2 : s1.takeAtom with
      | none => rfl
      | some p2 =>
        obtain ⟨a, s2⟩ := p2
        simp only [Option.map_some, Option.bind_some, takeBinders_perm g bs s2]
        cases s2.takeBinders bs <;> rfl

theorem eqv_iff {α β : Sort _} (e : α ≃ β) {x : α} {y : β} : e x = y ↔ x = e.symm y :=
  e.eq_symm_apply.symm

theorem ren_binders (ρn : Ren) (bs : List (Var × LTy)) (names : List (Var × Atom)) :
    π.ren
      { atom := fun a =>
          (Option.map (fun x => x.2.2) (List.find? (fun x => decide (x.1.2.loc.atom = a))
            (bs.zip names))).getD (ρn.atom a),
        region := ρn.region,
        var := fun y =>
          (Option.map (fun x => x.2.1) (List.find? (fun x => decide (x.1.1 = y))
            (bs.zip names))).getD (ρn.var y) } =
      { atom := fun a =>
          (Option.map (fun x => x.2.2) (List.find? (fun x => decide (x.1.2.loc.atom = a))
            ((List.map (fun b => (π.v b.1, π.lty b.2)) bs).zip
              (List.map (fun n => (π.v n.1, π.a n.2)) names)))).getD ((π.ren ρn).atom a),
        region := (π.ren ρn).region,
        var := fun y =>
          (Option.map (fun x => x.2.1) (List.find? (fun x => decide (x.1.1 = y))
            ((List.map (fun b => (π.v b.1, π.lty b.2)) bs).zip
              (List.map (fun n => (π.v n.1, π.a n.2)) names)))).getD ((π.ren ρn).var y) } := by
  simp only [ren, Ren.mk.injEq, true_and]
  constructor
  · funext a
    simp only [List.zip_map, List.find?_map, Option.map_map, Function.comp_def, Prod.map, lty_loc,
      loc_atom]
    conv_rhs => simp only [eqv_iff]
    cases List.find? _ (bs.zip names) <;> simp
  · funext y
    simp only [List.zip_map, List.find?_map, Option.map_map, Function.comp_def, Prod.map]
    conv_rhs => simp only [eqv_iff]
    cases List.find? _ (bs.zip names) <;> simp

end Subst

open Subst in
mutual
theorem freshenE_map : ∀ (e : Expr) (ρn : Ren) (s : Supply),
    freshenE (π.ren ρn) (π.supply s) (π.expr e) =
      (freshenE ρn s e).map fun p => (π.expr p.1, π.supply p.2)
  | .val v, ρn, s => by simp [freshenE, expr, ren_val]
  | .app f ls vs, ρn, s => by
    simp [freshenE, expr, ren_val, ren_loc, List.map_map, Function.comp_def]
  | .datacon K l vs, ρn, s => by
    simp [freshenE, expr, ren_val, ren_loc, List.map_map, Function.comp_def]
  | .letE x t e₁ e₂, ρn, s => by
    simp only [freshenE, expr, takeVar_perm]
    cases s.takeVar with
    | none => rfl
    | some p1 =>
      obtain ⟨x', s1⟩ := p1
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, freshenE_map e₁ ρn s1]
      cases freshenE ρn s1 e₁ with
      | none => rfl
      | some p2 =>
        obtain ⟨e₁', s2⟩ := p2
        simp only [Option.map_some, Option.bind_some]
        rw [← ren_updVar, freshenE_map e₂]
        cases freshenE { ρn with var := Function.update ρn.var x x' } s2 e₂ with
        | none => rfl
        | some p3 => obtain ⟨e₂', s3⟩ := p3; simp [expr, ren_lty]
  | .letloc l le e, ρn, s => by
    simp only [freshenE, expr, takeAtom_perm]
    cases s.takeAtom with
    | none => rfl
    | some p1 =>
      obtain ⟨a', s1⟩ := p1
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, loc_atom]
      rw [← ren_updAtom, freshenE_map e]
      cases freshenE { ρn with atom := Function.update ρn.atom l.atom a' } s1 e with
      | none => rfl
      | some p2 =>
        obtain ⟨e', s2⟩ := p2
        simp [expr, ren_locExpr, NamePerm.loc]
        exact congrArg Loc.pos (ren_loc π ρn l)
  | .letregion R τ e, ρn, s => by
    simp only [freshenE, expr, takeRegion_perm]
    cases s.takeRegion with
    | none => rfl
    | some p1 =>
      obtain ⟨R', s1⟩ := p1
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      rw [← ren_updRegion, freshenE_map e]
      cases freshenE { ρn with region := Function.update ρn.region R R' } s1 e with
      | none => rfl
      | some p2 =>
        obtain ⟨e', s2⟩ := p2
        simp [expr]
  | .case v ps, ρn, s => by
    simp only [freshenE, expr, freshenPats_map ps]
    cases freshenPats ρn s ps with
    | none => rfl
    | some p1 => obtain ⟨ps', s1⟩ := p1; simp [expr, ren_val]
theorem freshenPats_map : ∀ (ps : List Pat) (ρn : Ren) (s : Supply),
    freshenPats (π.ren ρn) (π.supply s) (π.pats ps) =
      (freshenPats ρn s ps).map fun p => (π.pats p.1, π.supply p.2)
  | [], ρn, s => rfl
  | .mk K bs e :: ps, ρn, s => by
    simp only [freshenPats, pats, pat, takeBinders_perm]
    cases s.takeBinders bs with
    | none => rfl
    | some p1 =>
      obtain ⟨names, s1⟩ := p1
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      rw [← ren_binders, freshenE_map e]
      generalize freshenE _ s1 e = o
      cases o with
      | none => rfl
      | some p2 =>
        obtain ⟨e', s2⟩ := p2
        simp only [Option.map_some, Option.bind_some]
        rw [freshenPats_map ps]
        cases freshenPats ρn s2 ps with
        | none => rfl
        | some p3 =>
          obtain ⟨ps', s3⟩ := p3
          simp only [Option.map_some, Option.bind_some, Option.pure_def, pats, pat, List.zip_map,
            List.map_map, Function.comp_def, Prod.map]
          congr 4
          refine List.map_congr_left fun x _ => ?_
          simp only [lty_ty, lty_loc, ren_loc, Prod.mk.injEq, true_and]
          rfl
end

theorem freshenE_perm {ρn : Ren} {s rest : Supply} {e e' : Expr}
    (h : freshenE ρn s e = some (e', rest)) :
    freshenE (π.ren ρn) (π.supply s) (π.expr e) = some (π.expr e', π.supply rest) := by
  rw [freshenE_map, h]; rfl

theorem freshenPats_perm {ρn : Ren} {s rest : Supply} {ps ps' : List Pat}
    (h : freshenPats ρn s ps = some (ps', rest)) :
    freshenPats (π.ren ρn) (π.supply s) (π.pats ps) = some (π.pats ps', π.supply rest) := by
  rw [freshenPats_map, h]; rfl

/-- Freshen from the identity renaming, as `Freshen` and D-App use it. -/
theorem freshenE_id_perm {s rest : Supply} {e e' : Expr}
    (h : freshenE Ren.id s e = some (e', rest)) :
    freshenE Ren.id (π.supply s) (π.expr e) = some (π.expr e', π.supply rest) := by
  simpa using π.freshenE_perm h

/-! ### Names of permuted objects -/

mutual
/-- The function names of calls in an expression (not renamed by a permutation). -/
def exprCalls : Expr → List Var
  | .val _ => []
  | .app f _ _ => [f]
  | .datacon _ _ _ => []
  | .letE _ _ e₁ e₂ => exprCalls e₁ ++ exprCalls e₂
  | .letloc _ _ e => exprCalls e
  | .letregion _ _ e => exprCalls e
  | .case _ ps => patsCalls ps
def patsCalls : List Pat → List Var
  | [] => []
  | p :: ps => patCalls p ++ patsCalls ps
def patCalls : Pat → List Var
  | .mk _ _ e => exprCalls e
end

/-- `π` fixes the function name of every call in `e`. -/
def FixesCalls (e : Expr) : Prop := ∀ f ∈ exprCalls e, π.v f = f

/-- `π` fixes every declared function's name and the calls in every body. -/
def FixesFuns (FD : List FunDecl) : Prop :=
  ∀ fd ∈ FD, π.v fd.name = fd.name ∧ π.FixesCalls fd.body

namespace Subst

theorem val_locs (v : Val) : (π.val v).locs = v.locs.map π.loc := by cases v <;> rfl

theorem locExpr_locs (le : LocExpr) : (π.locExpr le).locs = le.locs.map π.loc := by
  cases le <;> rfl

theorem locExpr_bareRegions (le : LocExpr) :
    (π.locExpr le).bareRegions = le.bareRegions.map π.r := by
  cases le <;> rfl

theorem vals_locs (vs : List Val) :
    (vs.map π.val).flatMap Val.locs = (vs.flatMap Val.locs).map π.loc := by
  simp [List.flatMap_map, List.map_flatMap, val_locs]

theorem vals_vars (vs : List Val) :
    (vs.map π.val).flatMap Val.vars = (vs.flatMap Val.vars).map π.v := by
  simp [List.flatMap_map, List.map_flatMap, val_vars]

end Subst

mutual
theorem expr_locs : ∀ e : Expr, (π.expr e).locs = e.locs.map π.loc
  | .val v => by simp [expr, Expr.locs, val_locs]
  | .app f ls vs => by simp [expr, Expr.locs, vals_locs]
  | .datacon K l vs => by simp [expr, Expr.locs, vals_locs]
  | .letE x t e₁ e₂ => by simp [expr, Expr.locs, expr_locs e₁, expr_locs e₂]
  | .letloc l le e => by simp [expr, Expr.locs, expr_locs e, locExpr_locs]
  | .letregion R τ e => by simp [expr, Expr.locs, expr_locs e]
  | .case v ps => by simp [expr, Expr.locs, val_locs, pats_locs ps]
theorem pats_locs : ∀ ps : List Pat, Pat.listLocs (π.pats ps) = (Pat.listLocs ps).map π.loc
  | [] => rfl
  | p :: ps => by simp [pats, Pat.listLocs, pat_locs p, pats_locs ps]
theorem pat_locs : ∀ p : Pat, (π.pat p).locs = p.locs.map π.loc
  | .mk K bs e => by simp [pat, Pat.locs, expr_locs e, Function.comp_def]
end

mutual
theorem expr_bareRegions : ∀ e : Expr, (π.expr e).bareRegions = e.bareRegions.map π.r
  | .val v => rfl
  | .app f ls vs => rfl
  | .datacon K l vs => rfl
  | .letE x t e₁ e₂ => by simp [expr, Expr.bareRegions, expr_bareRegions e₁, expr_bareRegions e₂]
  | .letloc l le e => by simp [expr, Expr.bareRegions, expr_bareRegions e, locExpr_bareRegions]
  | .letregion R τ e => by simp [expr, Expr.bareRegions, expr_bareRegions e]
  | .case v ps => by simp [expr, Expr.bareRegions, pats_bareRegions ps]
theorem pats_bareRegions : ∀ ps : List Pat,
    Pat.listBareRegions (π.pats ps) = (Pat.listBareRegions ps).map π.r
  | [] => rfl
  | p :: ps => by simp [pats, Pat.listBareRegions, pat_bareRegions p, pats_bareRegions ps]
theorem pat_bareRegions : ∀ p : Pat, (π.pat p).bareRegions = p.bareRegions.map π.r
  | .mk K bs e => by simp [pat, Pat.bareRegions, expr_bareRegions e]
end

mutual
theorem expr_allVars : ∀ e : Expr, π.FixesCalls e → (π.expr e).allVars = e.allVars.map π.v
  | .val v, _ => by simp [expr, Expr.allVars, val_vars]
  | .app f ls vs, h => by
    have hf : π.v f = f := h f (by simp [exprCalls])
    simp [expr, Expr.allVars, vals_vars, hf]
  | .datacon K l vs, _ => by simp [expr, Expr.allVars, vals_vars]
  | .letE x t e₁ e₂, h => by
    simp [expr, Expr.allVars,
      expr_allVars e₁ (fun f hf => h f (by simp [exprCalls, hf])),
      expr_allVars e₂ (fun f hf => h f (by simp [exprCalls, hf]))]
  | .letloc l le e, h => by simp [expr, Expr.allVars, expr_allVars e (fun f hf => h f (by simpa [exprCalls] using hf))]
  | .letregion R τ e, h => by simp [expr, Expr.allVars, expr_allVars e (fun f hf => h f (by simpa [exprCalls] using hf))]
  | .case v ps, h => by
    simp [expr, Expr.allVars, val_vars, pats_allVars ps (fun f hf => h f (by simpa [exprCalls] using hf))]
theorem pats_allVars : ∀ ps : List Pat, (∀ f ∈ patsCalls ps, π.v f = f) →
    Pat.listAllVars (π.pats ps) = (Pat.listAllVars ps).map π.v
  | [], _ => rfl
  | p :: ps, h => by
    simp [pats, Pat.listAllVars, pat_allVars p (fun f hf => h f (by simp [patsCalls, hf])),
      pats_allVars ps (fun f hf => h f (by simp [patsCalls, hf]))]
theorem pat_allVars : ∀ p : Pat, (∀ f ∈ patCalls p, π.v f = f) →
    (π.pat p).allVars = p.allVars.map π.v
  | .mk K bs e, h => by
    simp [pat, Pat.allVars, expr_allVars e (fun f hf => h f (by simpa [patCalls] using hf)),
      Function.comp_def]
end

theorem expr_atoms (e : Expr) : (π.expr e).atoms = e.atoms.map π.a := by
  simp [Expr.atoms, locAtoms, expr_locs, Function.comp_def]

theorem expr_regions (e : Expr) : (π.expr e).regions = e.regions.map π.r := by
  simp [Expr.regions, locRegions, expr_locs, expr_bareRegions, Function.comp_def]

namespace Subst

theorem scheme_locs (ts : Scheme) : (π.scheme ts).locs = ts.locs.map π.loc := by
  simp [scheme, Scheme.locs, Function.comp_def]

end Subst

theorem funsAtoms_perm (FD : List FunDecl) : funsAtoms (π.funs FD) = (funsAtoms FD).map π.a := by
  simp [funsAtoms, funs, List.flatMap_map, List.map_flatMap, FunDecl.atoms, funDecl, locAtoms,
    scheme_locs, expr_locs, Function.comp_def]

theorem funsRegions_perm (FD : List FunDecl) :
    funsRegions (π.funs FD) = (funsRegions FD).map π.r := by
  simp [funsRegions, funs, List.flatMap_map, List.map_flatMap, FunDecl.regions, funDecl, locRegions,
    scheme_locs, expr_locs, expr_bareRegions, Function.comp_def]

theorem funsVars_perm (FD : List FunDecl) (h : π.FixesFuns FD) :
    funsVars (π.funs FD) = (funsVars FD).map π.v := by
  simp only [funsVars, funs, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun fd hfd => ?_
  obtain ⟨h1, h2⟩ := h fd hfd
  simp [FunDecl.vars, funDecl, expr_allVars π _ h2, h1]

theorem store_regions (S : Store) : (π.store S).regions = S.regions.map π.r := by
  simp [Store.regions, store, addr, Function.comp_def]

theorem mem_menv_atoms (M : MEnv) (a : Atom) : π.a a ∈ (π.menv M).atoms ↔ a ∈ M.atoms := by
  simp only [MEnv.atoms, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, hl, hla⟩
    refine ⟨π.symm.loc l, hl, ?_⟩
    simp [NamePerm.loc, hla]
  · rintro ⟨l, hl, rfl⟩
    exact ⟨π.loc l, by simpa using hl, rfl⟩

theorem mem_menv_regions (M : MEnv) (R : Region) : π.r R ∈ (π.menv M).regions ↔ R ∈ M.regions := by
  simp only [MEnv.regions, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, hl, hlR⟩
    refine ⟨π.symm.loc l, hl, ?_⟩
    simp [NamePerm.loc, NamePerm.pos, hlR]
  · rintro ⟨l, hl, rfl⟩
    exact ⟨π.loc l, by simpa using hl, rfl⟩

/-! ### Dynamic freshness transported -/

theorem freshAtomDyn_iff (FD : List FunDecl) (M : MEnv) (whole : Expr) (a : Atom) :
    FreshAtomDyn (π.funs FD) (π.menv M) (π.expr whole) (π.a a) ↔ FreshAtomDyn FD M whole a := by
  simp [FreshAtomDyn, mem_menv_atoms, expr_atoms, funsAtoms_perm]

theorem freshRegionDyn_iff (FD : List FunDecl) (Θ : Theta) (S : Store) (M : MEnv) (whole : Expr)
    (R : Region) :
    FreshRegionDyn (π.funs FD) (π.theta Θ) (π.store S) (π.menv M) (π.expr whole) (π.r R) ↔
      FreshRegionDyn FD Θ S M whole R := by
  simp [FreshRegionDyn, mem_menv_regions, expr_regions, funsRegions_perm, store_regions]

/-- Variable freshness is transported when `π` fixes the function names: a call's
function name is a `Var` that a permutation does not rename (interpretation
point 5), and `Expr.allVars` and `FunDecl.vars` count it. -/
theorem freshVarDyn_iff {FD : List FunDecl} {whole : Expr} (hw : π.FixesCalls whole)
    (hF : π.FixesFuns FD) (x : Var) :
    FreshVarDyn (π.funs FD) (π.expr whole) (π.v x) ↔ FreshVarDyn FD whole x := by
  simp [FreshVarDyn, expr_allVars π whole hw, funsVars_perm π FD hF]

theorem supply_freshFor_iff {FD : List FunDecl} {whole : Expr} (hw : π.FixesCalls whole)
    (hF : π.FixesFuns FD) (Θ : Theta) (S : Store) (M : MEnv) (s : Supply) :
    Supply.FreshFor (π.funs FD) (π.theta Θ) (π.store S) (π.menv M) (π.expr whole) (π.supply s) ↔
      Supply.FreshFor FD Θ S M whole s := by
  simp only [Supply.FreshFor, supply, List.nodup_map_iff π.a.injective,
    List.nodup_map_iff π.r.injective, List.nodup_map_iff π.v.injective, List.forall_mem_map,
    freshAtomDyn_iff, freshRegionDyn_iff, π.freshVarDyn_iff hw hF]

/-- `Freshen` transported: the permuted body freshens, with the permuted
supply, to the permuted result. -/
theorem freshen_perm {FD : List FunDecl} {Θ : Theta} {S : Store} {M : MEnv}
    {whole e e' : Expr} (hw : π.FixesCalls whole) (hF : π.FixesFuns FD)
    (h : Freshen FD Θ S M whole e e') :
    Freshen (π.funs FD) (π.theta Θ) (π.store S) (π.menv M) (π.expr whole) (π.expr e) (π.expr e') := by
  obtain ⟨s, rest, hs, hfr⟩ := h
  exact ⟨π.supply s, π.supply rest, (π.supply_freshFor_iff hw hF Θ S M s).2 hs,
    π.freshenE_id_perm hfr⟩

/-! ### Part 3: the other contracta's term operations -/

namespace Subst

theorem val_mapLocs (f f' : Loc → Loc) (hf : ∀ l, π.loc (f l) = f' (π.loc l)) (v : Val) :
    π.val (v.mapLocs f) = (π.val v).mapLocs f' := by
  cases v <;> simp [Val.mapLocs, NamePerm.val, hf]

theorem lty_mapLoc (f f' : Loc → Loc) (hf : ∀ l, π.loc (f l) = f' (π.loc l)) (t : LTy) :
    π.lty (t.mapLoc f) = (π.lty t).mapLoc f' := by
  simp [LTy.mapLoc, NamePerm.lty, hf]

theorem locExpr_mapLocs (f f' : Loc → Loc) (g g' : Region → Region)
    (hf : ∀ l, π.loc (f l) = f' (π.loc l)) (hg : ∀ R, π.r (g R) = g' (π.r R)) (le : LocExpr) :
    π.locExpr (le.mapLocs f g) = (π.locExpr le).mapLocs f' g' := by
  cases le <;> simp [LocExpr.mapLocs, NamePerm.locExpr, hf, hg, Subst.lty_mapLoc π f f' hf]

end Subst

mutual
/-- A structural map over locations and bare regions commutes with `π` once its
two components do. -/
theorem expr_mapLocs (f f' : Loc → Loc) (g g' : Region → Region)
    (hf : ∀ l, π.loc (f l) = f' (π.loc l)) (hg : ∀ R, π.r (g R) = g' (π.r R)) :
    ∀ e : Expr, π.expr (e.mapLocs f g) = (π.expr e).mapLocs f' g'
  | .val v => by simp [Expr.mapLocs, expr, Subst.val_mapLocs π f f' hf]
  | .app fn ls vs => by
    simp [Expr.mapLocs, expr, Subst.val_mapLocs π f f' hf, hf, Function.comp_def]
  | .datacon K l vs => by
    simp [Expr.mapLocs, expr, Subst.val_mapLocs π f f' hf, hf, Function.comp_def]
  | .letE x t e₁ e₂ => by
    simp [Expr.mapLocs, expr, Subst.lty_mapLoc π f f' hf, expr_mapLocs f f' g g' hf hg e₁,
      expr_mapLocs f f' g g' hf hg e₂]
  | .letloc l le e => by
    simp [Expr.mapLocs, expr, hf, Subst.locExpr_mapLocs π f f' g g' hf hg, expr_mapLocs f f' g g' hf hg e]
  | .letregion R τ e => by simp [Expr.mapLocs, expr, hg, expr_mapLocs f f' g g' hf hg e]
  | .case v ps => by
    simp [Expr.mapLocs, expr, Subst.val_mapLocs π f f' hf, pats_mapLocs f f' g g' hf hg ps]
theorem pats_mapLocs (f f' : Loc → Loc) (g g' : Region → Region)
    (hf : ∀ l, π.loc (f l) = f' (π.loc l)) (hg : ∀ R, π.r (g R) = g' (π.r R)) :
    ∀ ps : List Pat, π.pats (Pat.listMapLocs f g ps) = Pat.listMapLocs f' g' (π.pats ps)
  | [] => rfl
  | p :: ps => by
    simp [Pat.listMapLocs, pats, pat_mapLocs f f' g g' hf hg p, pats_mapLocs f f' g g' hf hg ps]
theorem pat_mapLocs (f f' : Loc → Loc) (g g' : Region → Region)
    (hf : ∀ l, π.loc (f l) = f' (π.loc l)) (hg : ∀ R, π.r (g R) = g' (π.r R)) :
    ∀ p : Pat, π.pat (p.mapLocs f g) = (π.pat p).mapLocs f' g'
  | .mk K bs e => by
    simp [Pat.mapLocs, pat, expr_mapLocs f f' g g' hf hg e, Subst.lty_mapLoc π f f' hf, Function.comp_def]
end

namespace Subst

theorem atom_rename (L Lf a : Atom) :
    π.a (Atom.rename L Lf a) = Atom.rename (π.a L) (π.a Lf) (π.a a) := by
  by_cases h : a = L <;> simp [Atom.rename, h]

theorem region_rename (R Rf r : Region) :
    π.r (Region.rename R Rf r) = Region.rename (π.r R) (π.r Rf) (π.r r) := by
  by_cases h : r = R <;> simp [Region.rename, h]

end Subst

/-- The letloc contracta's atom renaming `e[L/L_f]`. -/
theorem expr_atomRen (L Lf : Atom) (e : Expr) :
    π.expr (AtomRen.expr L Lf e) = AtomRen.expr (π.a L) (π.a Lf) (π.expr e) :=
  π.expr_mapLocs _ _ id id
    (fun l => by simp [AtomRen.loc, Loc.mapAtom, NamePerm.loc, atom_rename]) (fun _ => rfl) e

/-- D-LetRegion's region renaming `e[R/R_f]`. -/
theorem expr_regRen (R Rf : Region) (e : Expr) :
    π.expr (RegRen.expr R Rf e) = RegRen.expr (π.r R) (π.r Rf) (π.expr e) :=
  π.expr_mapLocs _ _ _ _
    (fun l => by simp [RegRen.loc, RegRen.pos, NamePerm.loc, NamePerm.pos, region_rename])
    (region_rename π R Rf) e

namespace Subst

theorem atom_renameVec (ps : List (Atom × Atom)) (a : Atom) :
    π.a (Atom.renameVec ps a) = Atom.renameVec (ps.map fun p => (π.a p.1, π.a p.2)) (π.a a) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.1 = a
    · simp [Atom.renameVec, h]
    · have h' : ¬ π.a p.1 = π.a a := by simpa using h
      simp only [Atom.renameVec, List.find?_cons, h, h', decide_false, List.map_cons] at ih ⊢
      exact ih

end Subst

/-- D-Case's simultaneous atom renaming of the clause body. -/
theorem expr_mapAtom_renameVec (ps : List (Atom × Atom)) (e : Expr) :
    π.expr (e.mapLocs (Loc.mapAtom (Atom.renameVec ps)) id) =
      (π.expr e).mapLocs (Loc.mapAtom (Atom.renameVec (ps.map fun p => (π.a p.1, π.a p.2)))) id :=
  π.expr_mapLocs _ _ id id
    (fun l => by simp [Loc.mapAtom, NamePerm.loc, atom_renameVec]) (fun _ => rfl) e

/-! Clause-distinctness is invariant under `π`: a permutation is injective on
each sort. -/

mutual
theorem clauseDistinctB_expr : ∀ e : Expr, (π.expr e).clauseDistinctB = e.clauseDistinctB
  | .val _ => rfl
  | .app _ _ _ => rfl
  | .datacon _ _ _ => rfl
  | .letE x t e₁ e₂ => by
    simp only [expr, Expr.clauseDistinctB, clauseDistinctB_expr e₁, clauseDistinctB_expr e₂]
  | .letloc l le e => by simp only [expr, Expr.clauseDistinctB, clauseDistinctB_expr e]
  | .letregion R τ e => by simp only [expr, Expr.clauseDistinctB, clauseDistinctB_expr e]
  | .case v ps => by simp only [expr, Expr.clauseDistinctB, clauseDistinctB_pats ps]
theorem clauseDistinctB_pats : ∀ ps : List Pat,
    Pat.listClauseDistinctB (π.pats ps) = Pat.listClauseDistinctB ps
  | [] => rfl
  | .mk K bs e :: ps => by
    have hv : ((bs.map fun b => (π.v b.1, π.lty b.2)).map (·.1)) = (bs.map (·.1)).map π.v := by
      simp [List.map_map, Function.comp_def]
    have ha : ((bs.map fun b => (π.v b.1, π.lty b.2)).map (·.2.loc.atom)) =
        (bs.map (·.2.loc.atom)).map π.a := by
      simp [List.map_map, Function.comp_def, NamePerm.lty, NamePerm.loc]
    simp only [pats, pat, Pat.listClauseDistinctB, Pat.clauseDistinctB, clauseDistinctB_expr e,
      clauseDistinctB_pats ps, hv, ha, List.nodup_map_iff π.v.injective,
      List.nodup_map_iff π.a.injective]
end

theorem expr_clauseDistinct {e : Expr} : (π.expr e).ClauseDistinct ↔ e.ClauseDistinct := by
  simp only [Expr.ClauseDistinct, clauseDistinctB_expr]

mutual
theorem expr_bvars : ∀ e : Expr, (π.expr e).bvars = e.bvars.map π.v
  | .val _ => rfl
  | .app _ _ _ => rfl
  | .datacon _ _ _ => rfl
  | .letE x t e₁ e₂ => by simp [expr, Expr.bvars, expr_bvars e₁, expr_bvars e₂]
  | .letloc l le e => by simp [expr, Expr.bvars, expr_bvars e]
  | .letregion R τ e => by simp [expr, Expr.bvars, expr_bvars e]
  | .case v ps => by simp [expr, Expr.bvars, pats_bvars ps]
theorem pats_bvars : ∀ ps : List Pat, Pat.listBvars (π.pats ps) = (Pat.listBvars ps).map π.v
  | [] => rfl
  | .mk K bs e :: ps => by
    simp [pats, pat, Pat.listBvars, Pat.bvars, expr_bvars e, pats_bvars ps, Function.comp_def]
end

/-! Binder opening commutes with `π`: the replaced names and their
replacements are permuted. -/

namespace Subst

theorem loc_mapAtom_renameVec (ps : List (Atom × Atom)) (l : Loc) :
    π.loc (l.mapAtom (Atom.renameVec ps)) =
      (π.loc l).mapAtom (Atom.renameVec (ps.map fun p => (π.a p.1, π.a p.2))) := by
  simp [Loc.mapAtom, NamePerm.loc, atom_renameVec]

theorem openPairs_filter_ne (ps : List (Atom × Atom)) (a : Atom) :
    ((ps.filter (·.1 ≠ a)).map fun p => (π.a p.1, π.a p.2)) =
      (ps.map fun p => (π.a p.1, π.a p.2)).filter (·.1 ≠ π.a a) := by
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun p _ => ?_
  simp

theorem openPairs_filter_notMem (ps : List (Atom × Atom)) (bs : List (Var × LTy)) :
    ((ps.filter (·.1 ∉ bs.map (·.2.loc.atom))).map fun p => (π.a p.1, π.a p.2)) =
      (ps.map fun p => (π.a p.1, π.a p.2)).filter
        (·.1 ∉ (bs.map fun b => (π.v b.1, π.lty b.2)).map (·.2.loc.atom)) := by
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun p _ => ?_
  have h : (π.a p.1 ∈ (bs.map fun b => (π.v b.1, π.lty b.2)).map (·.2.loc.atom)) ↔
      p.1 ∈ bs.map (·.2.loc.atom) := by
    simp [NamePerm.lty, NamePerm.loc]
  simp only [Function.comp, h]

theorem loc_regRen (R Rf : Region) (l : Loc) :
    π.loc (RegRen.loc R Rf l) = RegRen.loc (π.r R) (π.r Rf) (π.loc l) := by
  simp [RegRen.loc, RegRen.pos, NamePerm.loc, NamePerm.pos, region_rename]

end Subst

mutual
/-- Simultaneous atom opening commutes with `π`. -/
theorem expr_openAtoms : ∀ (e : Expr) (ps : List (Atom × Atom)),
    π.expr (e.openAtoms ps) = (π.expr e).openAtoms (ps.map fun p => (π.a p.1, π.a p.2))
  | .val v, ps => by
    simp [Expr.openAtoms, expr, Subst.val_mapLocs π _ _ (Subst.loc_mapAtom_renameVec π ps)]
  | .app fn ls vs, ps => by
    simp [Expr.openAtoms, expr, Subst.val_mapLocs π _ _ (Subst.loc_mapAtom_renameVec π ps),
      Subst.loc_mapAtom_renameVec, Function.comp_def]
  | .datacon K l vs, ps => by
    simp [Expr.openAtoms, expr, Subst.val_mapLocs π _ _ (Subst.loc_mapAtom_renameVec π ps),
      Subst.loc_mapAtom_renameVec, Function.comp_def]
  | .letE x t e₁ e₂, ps => by
    simp [Expr.openAtoms, expr, Subst.lty_mapLoc π _ _ (Subst.loc_mapAtom_renameVec π ps),
      expr_openAtoms e₁ ps, expr_openAtoms e₂ ps]
  | .letloc l le e, ps => by
    simp only [Expr.openAtoms, expr]
    rw [expr_openAtoms e _, Subst.openPairs_filter_ne,
      Subst.locExpr_mapLocs π _ _ id id (Subst.loc_mapAtom_renameVec π ps) (fun _ => rfl)]
    rfl
  | .letregion R τ e, ps => by simp [Expr.openAtoms, expr, expr_openAtoms e ps]
  | .case v pats, ps => by
    simp [Expr.openAtoms, expr, Subst.val_mapLocs π _ _ (Subst.loc_mapAtom_renameVec π ps),
      pats_openAtoms pats ps]
theorem pats_openAtoms : ∀ (pats : List Pat) (ps : List (Atom × Atom)),
    π.pats (Pat.listOpenAtoms ps pats) =
      Pat.listOpenAtoms (ps.map fun p => (π.a p.1, π.a p.2)) (π.pats pats)
  | [], _ => rfl
  | .mk K bs e :: pats, ps => by
    simp only [Pat.listOpenAtoms, Pat.openAtoms, NamePerm.pats, pat]
    rw [expr_openAtoms e _, Subst.openPairs_filter_notMem, pats_openAtoms pats ps]
end

/-- Atom opening `e{L_f/L}` commutes with `π`. -/
theorem expr_openAtom (L Lf : Atom) (e : Expr) :
    π.expr (e.openAtom L Lf) = (π.expr e).openAtom (π.a L) (π.a Lf) :=
  π.expr_openAtoms e [(L, Lf)]

mutual
/-- Region opening `e{R_f/R}` commutes with `π`. -/
theorem expr_openRegion (R Rf : Region) : ∀ e : Expr,
    π.expr (e.openRegion R Rf) = (π.expr e).openRegion (π.r R) (π.r Rf)
  | .val v => by
    simp [Expr.openRegion, expr, Subst.val_mapLocs π _ _ (Subst.loc_regRen π R Rf)]
  | .app fn ls vs => by
    simp [Expr.openRegion, expr, Subst.val_mapLocs π _ _ (Subst.loc_regRen π R Rf),
      Subst.loc_regRen, Function.comp_def]
  | .datacon K l vs => by
    simp [Expr.openRegion, expr, Subst.val_mapLocs π _ _ (Subst.loc_regRen π R Rf),
      Subst.loc_regRen, Function.comp_def]
  | .letE x t e₁ e₂ => by
    simp [Expr.openRegion, expr, Subst.lty_mapLoc π _ _ (Subst.loc_regRen π R Rf),
      expr_openRegion R Rf e₁, expr_openRegion R Rf e₂]
  | .letloc l le e => by
    simp only [Expr.openRegion, expr]
    rw [expr_openRegion R Rf e, Subst.loc_regRen,
      Subst.locExpr_mapLocs π _ _ _ _ (Subst.loc_regRen π R Rf) (Subst.region_rename π R Rf)]
  | .letregion R' τ e => by
    simp only [Expr.openRegion, expr, EmbeddingLike.apply_eq_iff_eq]
    split_ifs
    · rfl
    · rw [expr_openRegion R Rf e]
  | .case v pats => by
    simp [Expr.openRegion, expr, Subst.val_mapLocs π _ _ (Subst.loc_regRen π R Rf),
      pats_openRegion R Rf pats]
theorem pats_openRegion (R Rf : Region) : ∀ pats : List Pat,
    π.pats (Pat.listOpenRegion R Rf pats) = Pat.listOpenRegion (π.r R) (π.r Rf) (π.pats pats)
  | [] => rfl
  | .mk K bs e :: pats => by
    simp only [Pat.listOpenRegion, Pat.openRegion, NamePerm.pats, pat]
    rw [expr_openRegion R Rf e, pats_openRegion R Rf pats]
    simp [Subst.lty_mapLoc π _ _ (Subst.loc_regRen π R Rf), Function.comp_def]
end

/-- The permuted location substitution: roots and targets permuted. -/
def lsubstMap (σ : LocSubst) : LocSubst :=
  ⟨σ.roots.map fun q => (π.a q.1, π.r q.2), σ.targets.map π.loc⟩

namespace Subst

theorem lsubstMap_pairs (σ : LocSubst) :
    (π.lsubstMap σ).pairs = σ.pairs.map fun p => ((π.a p.1.1, π.r p.1.2), π.loc p.2) := by
  simp [lsubstMap, LocSubst.pairs, List.zip_map]

theorem lsubstMap_targetPos (σ : LocSubst) (R : Region) :
    (π.lsubstMap σ).targetPos (π.r R) = (σ.targetPos R).map π.pos := by
  simp [LocSubst.targetPos, lsubstMap_pairs, List.find?_map, Function.comp_def, Option.map_map]

theorem lsubstMap_atomMap (σ : LocSubst) (R : Region) (L : Atom) :
    (π.lsubstMap σ).atomMap (π.r R) (π.a L) = π.a (σ.atomMap R L) := by
  simp only [LocSubst.atomMap, lsubstMap_pairs, List.find?_map, Function.comp_def, Prod.mk.injEq,
    EmbeddingLike.apply_eq_iff_eq]
  conv_rhs => simp only [Prod.ext_iff]
  cases List.find? _ σ.pairs <;> rfl

end Subst

theorem lsubstMap_loc (σ : LocSubst) (l : Loc) :
    π.loc (σ.loc l) = (π.lsubstMap σ).loc (π.loc l) := by
  simp only [LocSubst.loc, loc_pos, pos_region, loc_atom, lsubstMap_targetPos]
  cases σ.targetPos l.pos.region with
  | none => rfl
  | some ρ' => simp [lsubstMap_atomMap, NamePerm.loc, NamePerm.pos, Pos.extend]

/-- D-App's location substitution of the freshened body. -/
theorem expr_lsubst (σ : LocSubst) (e : Expr) :
    π.expr (σ.expr e) = (π.lsubstMap σ).expr (π.expr e) :=
  π.expr_mapLocs _ _ id id (π.lsubstMap_loc σ) (fun _ => rfl) e

/-- D-App's contractum `(e₀σ)[x⃗/v⃗]`, the arguments closed. The permuted
substitution's roots are those of `π ts` (`NamePerm.scheme`). -/
theorem expr_app_contractum (quant : List (Atom × Region)) (locs : List Loc) (e₀ : Expr)
    (xs : List Var) (vs : List Val) (hvs : ∀ v ∈ vs, v.vars = []) :
    π.expr ((LocSubst.expr ⟨quant, locs⟩ e₀).substVec xs vs) =
      (LocSubst.expr ⟨quant.map (fun q => (π.a q.1, π.r q.2)), locs.map π.loc⟩ (π.expr e₀)).substVec
        (xs.map π.v) (vs.map π.val) := by
  rw [π.expr_substVec _ xs vs hvs, expr_lsubst]; rfl

theorem pos_casePos (ρs : Pos) (K : Con) (m h : ℕ) :
    π.pos (casePos ρs K m h) = casePos (π.pos ρs) K m h := by
  unfold casePos; split_ifs <;> rfl

/-- D-Case's substituted location values, when every index has its atom
(`Lfs.length = τs.length`, D-Case's `hLfs`): the default atom `⟨0⟩` of
`getD` is never read. -/
theorem case_vals (Lfs : List Atom) (ρs : Pos) (K : Con) (m n : ℕ) (hn : n ≤ Lfs.length) :
    ((List.range n).map fun h => Val.locval ⟨Lfs.getD h ⟨0⟩, casePos ρs K m h⟩).map π.val =
      (List.range n).map fun h => Val.locval ⟨(Lfs.map π.a).getD h ⟨0⟩, casePos (π.pos ρs) K m h⟩ := by
  simp only [List.map_map]
  refine List.map_congr_left fun h hh => ?_
  have hh' : h < Lfs.length := lt_of_lt_of_le (List.mem_range.1 hh) hn
  simp [NamePerm.val, NamePerm.loc, pos_casePos, List.getElem?_eq_getElem hh']

/-- D-Case's new `M` entries, under the same length condition. -/
theorem case_entries (Lfs : List Atom) (ρs : Pos) (K : Con) (m n : ℕ) (c : ℕ → Cursor)
    (hn : n ≤ Lfs.length) :
    ((List.range n).map fun h => ((⟨Lfs.getD h ⟨0⟩, casePos ρs K m h⟩ : Loc), c h)).map
        (fun e => (π.loc e.1, e.2)) =
      (List.range n).map fun h =>
        ((⟨(Lfs.map π.a).getD h ⟨0⟩, casePos (π.pos ρs) K m h⟩ : Loc), c h) := by
  simp only [List.map_map]
  refine List.map_congr_left fun h hh => ?_
  have hh' : h < Lfs.length := lt_of_lt_of_le (List.mem_range.1 hh) hn
  simp [NamePerm.loc, pos_casePos, List.getElem?_eq_getElem hh']

theorem case_vals_closed (Lfs : List Atom) (ρs : Pos) (K : Con) (m n : ℕ) :
    ∀ v ∈ (List.range n).map (fun h => Val.locval ⟨Lfs.getD h ⟨0⟩, casePos ρs K m h⟩),
      v.vars = [] := by
  simp [Val.vars]

/-- D-Case's contractum: the clause body with its binder atoms renamed to the
fresh ones (the branch opened along them) and its binder variables substituted by closed values. The
permuted clause's binders are `π.pat`'s. -/
theorem expr_case_contractum (bs : List (Var × LTy)) (Lfs : List Atom) (eκ : Expr) (vs : List Val)
    (hvs : ∀ v ∈ vs, v.vars = []) :
    π.expr ((eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)).substVec
        (bs.map (·.1)) vs) =
      ((π.expr eκ).openAtoms
          (((bs.map fun b => (π.v b.1, π.lty b.2)).map (·.2.loc.atom)).zip (Lfs.map π.a))).substVec
        ((bs.map fun b => (π.v b.1, π.lty b.2)).map (·.1)) (vs.map π.val) := by
  rw [π.expr_substVec _ _ vs hvs, expr_openAtoms,
    show (fun p : Atom × Atom => (π.a p.1, π.a p.2)) = Prod.map π.a π.a from rfl, ← List.zip_map]
  simp [Function.comp_def, List.map_map]

namespace Subst

theorem menv_update (M : MEnv) (l : Loc) (c : Option Cursor) :
    π.menv (Function.update M l c) = Function.update (π.menv M) (π.loc l) c := by
  funext l'
  by_cases h : l' = π.loc l
  · subst h; simp
  · have h' : π.symm.loc l' ≠ l := fun h' => h (by rw [← h']; simp)
    simp [menv, Function.update_of_ne h, Function.update_of_ne h']

end Subst

theorem menv_extendList : ∀ (M : MEnv) (es : List (Loc × Cursor)),
    π.menv (M.extendList es) = (π.menv M).extendList (es.map fun e => (π.loc e.1, e.2))
  | M, [] => rfl
  | M, (l, c) :: es => by
    simp only [MEnv.extendList, List.map_cons]
    rw [menv_extendList, menv_update]

namespace Subst

theorem theta_update (Θ : Theta) (R : Region) (τ : Option Ty) :
    π.theta (Function.update Θ R τ) = Function.update (π.theta Θ) (π.r R) τ := by
  funext R'
  by_cases h : R' = π.r R
  · subst h; simp
  · have h' : π.r.symm R' ≠ R := fun h' => h (by rw [← h']; simp)
    simp [theta, Function.update_of_ne h, Function.update_of_ne h']

end Subst

theorem store_append_event (S : Store) (ρ : Pos) (i : ℕ) (K : Con) :
    π.store (S ++ [(⟨ρ, i⟩, K)]) = π.store S ++ [(⟨π.pos ρ, i⟩, K)] := by
  simp [store, addr]

end NamePerm

end SoCal

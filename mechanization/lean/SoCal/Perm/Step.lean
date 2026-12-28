/-
Name permutations, the step half (thm:equivariance): a basic contraction, a
step and a reduction sequence are carried by a permutation `π`, in both
directions, at a CLOSED term: the step half is stated for configurations typed
at the empty variable environment, because at an open redex substitution's
fresh-binder choice reads name order (`Findings.EquivarianceOrder`).

Hypotheses.
* Closedness of the redex (`r.freeVars = []`): D-Let-Val's `v₁` and D-App's
  arguments are then closed, so `expr_subst1` / `expr_substVec` apply. For a
  step, closedness of the complete term suffices (`Step.closed_redex`: the hole
  of an evaluation context sits under `let` first premises only).
* `π.FixesFuns FD` and `π.FixesCalls whole`: D-App's `Supply.FreshFor` reads
  `Expr.allVars` and `funsVars`, which count function names, which `π` does
  not rename (interpretation point 5).
* For `⟶*` also `FunsClosed FD` (each body's free variables are among its
  parameters): without it a step from a closed term can reach an open one
  (D-App substitutes only the parameters). T-FunctionDef gives it
  (`funsClosed_of_typed`); typing at the empty `Γ` gives closedness
  (`closed_of_typed`), and typing plus `FixesFuns` gives `FixesCalls`
  (`fixesCalls_of_typed`).

No case needs surjectivity of `π` for the forward direction; injectivity is
used for D-Case's distinct fresh atoms and D-App's region-consistency premise.
The converses apply `π.symm` and the round-trip laws.
-/
import SoCal.Results.NoClash
import SoCal.Perm.Typing
import SoCal.Perm.Store
import SoCal.Perm.Subst
import SoCal.Results.FreshenFacts
import SoCal.Results.RenameVar
import SoCal.Results.ApStages
import SoCal.Results.OpenSyntax

namespace SoCal

namespace NamePerm

variable (π : NamePerm)

namespace Step

theorem pats_eq_map : ∀ ps : List Pat, π.pats ps = ps.map π.pat
  | [] => rfl
  | p :: ps => by simp [pats, pats_eq_map ps]

theorem freeVars_letE_val {x : Var} {t : LTy} {v : Val} {e₂ : Expr}
    (h : (Expr.letE x t (.val v) e₂).freeVars = []) : v.vars = [] := by
  simp only [Expr.freeVars, List.append_eq_nil_iff] at h; exact h.1

theorem freeVars_app {f : Var} {ls : List Loc} {vs : List Val}
    (h : (Expr.app f ls vs).freeVars = []) : ∀ v ∈ vs, v.vars = [] := by
  simp only [Expr.freeVars, List.flatMap_eq_nil_iff] at h; exact h

end Step

open SoCal.NamePerm.Step Subst Typing

variable {DD : Decls} {FD : List FunDecl}

/-- A clash is invariant under `π`: binders and the names of values are
permuted together. -/
theorem clash_iff (vs : List Val) (e : Expr) : Clash (vs.map π.val) (π.expr e) ↔ Clash vs e := by
  have hvv : ∀ v : Val, (π.val v).vars = v.vars.map π.v := fun v => by cases v <;> rfl
  have hvl : ∀ v : Val, (π.val v).locs = v.locs.map π.loc := fun v => by cases v <;> rfl
  unfold Clash
  refine or_congr ?_ (or_congr ?_ ?_)
  · constructor
    · rintro ⟨v', hv', x, hx, hb⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
      rw [hvv] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rw [expr_bvars] at hb
      obtain ⟨y', hy', he⟩ := List.mem_map.1 hb
      obtain rfl := π.v.injective he
      exact ⟨v, hv, y', hy, hy'⟩
    · rintro ⟨v, hv, x, hx, hb⟩
      exact ⟨π.val v, List.mem_map_of_mem hv, π.v x, by rw [hvv]; exact List.mem_map_of_mem hx,
        by rw [expr_bvars]; exact List.mem_map_of_mem hb⟩
  · constructor
    · rintro ⟨v', hv', l', hl', hb⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
      rw [hvl] at hl'
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
      rw [Store.expr_atomBinders, List.map_map] at hb
      obtain ⟨ab, hab, he⟩ := List.mem_map.1 hb
      have he' : ab.1 = l.atom := π.a.injective he
      exact ⟨v, hv, l, hl, List.mem_map.2 ⟨ab, hab, he'⟩⟩
    · rintro ⟨v, hv, l, hl, hb⟩
      obtain ⟨ab, hab, he⟩ := List.mem_map.1 hb
      refine ⟨π.val v, List.mem_map_of_mem hv, π.loc l, by rw [hvl]; exact List.mem_map_of_mem hl, ?_⟩
      rw [Store.expr_atomBinders, List.map_map]
      exact List.mem_map.2 ⟨ab, hab, by simp [NamePerm.loc, he]⟩
  · constructor
    · rintro ⟨v', hv', l', hl', hb⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
      rw [hvl] at hl'
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
      rw [Store.expr_regionBinders, List.map_map] at hb
      obtain ⟨rb, hrb, he⟩ := List.mem_map.1 hb
      have he' : rb.1 = l.pos.region := π.r.injective he
      exact ⟨v, hv, l, hl, List.mem_map.2 ⟨rb, hrb, he'⟩⟩
    · rintro ⟨v, hv, l, hl, hb⟩
      obtain ⟨rb, hrb, he⟩ := List.mem_map.1 hb
      refine ⟨π.val v, List.mem_map_of_mem hv, π.loc l, by rw [hvl]; exact List.mem_map_of_mem hl, ?_⟩
      rw [Store.expr_regionBinders, List.map_map]
      exact List.mem_map.2 ⟨rb, hrb, by simp [NamePerm.loc, NamePerm.pos, he]⟩

/-- A basic contraction at a closed redex is carried by `π`, when `π` fixes the
function names (of `fd⃗` and of the calls in the complete term). -/
def bstep {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (hr : r.freeVars = []) (hF : π.FixesFuns FD) (hw : π.FixesCalls whole)
    (B : BStep DD FD whole Θ S M r Θ' S' M' r') :
    BStep DD (π.funs FD) (π.expr whole) (π.theta Θ) (π.store S) (π.menv M) (π.expr r)
      (π.theta Θ') (π.store S') (π.menv M') (π.expr r') := by
  cases B with
  | letVal x t v₁ e₂ hcd hnc =>
    rw [π.expr_subst1 e₂ x v₁ (freeVars_letE_val hr)]
    exact BStep.letVal _ _ _ (π.v x) (π.lty t) (π.val v₁) (π.expr e₂) (π.expr_clauseDistinct.2 hcd)
      (fun h => hnc ((π.clash_iff [v₁] e₂).1 h))
  | letRegion R τ e Rf hfresh hred =>
    subst hred
    rw [theta_update]
    exact BStep.letRegion _ _ _ (π.r R) τ (π.expr e) (π.r Rf) ((π.freshRegionDyn_iff ..).2 hfresh)
      (π.expr_openRegion R Rf e)
  | letLocStart L R τ e Lf c hτ hc hfresh hred =>
    subst hred
    rw [menv_update]
    exact BStep.letLocStart _ _ _ (π.a L) (π.r R) τ (π.expr e) (π.a Lf) c
      (by simpa using hτ) hc ((π.freshAtomDyn_iff ..).2 hfresh) (π.expr_openAtom L Lf e)
  | letLocTags L L' ρ K e Lf c hc hfresh hred =>
    subst hred
    rw [menv_update]
    exact BStep.letLocTags _ _ _ (π.a L) (π.a L') (π.pos ρ) K (π.expr e) (π.a Lf) c
      ((π.mres_iff (l := ⟨L', ρ⟩)).2 hc) ((π.freshAtomDyn_iff ..).2 hfresh) (π.expr_openAtom L Lf e)
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g hc hcK D hfresh hred hwo =>
    subst hred
    rw [menv_update]
    exact BStep.letLocField _ _ _ (π.a L) (π.a L') (π.a L₀) (π.pos ρ) K j τ' (π.expr e) (π.a Lf)
      c cK g ((π.mres_iff (l := ⟨L', ρ⟩)).2 hc) hcK (π.vwf D) ((π.freshAtomDyn_iff ..).2 hfresh)
      (π.expr_openAtom L Lf e) (π.writeOnce_iff.2 hwo)
  | letLocAfter L L' ρ τ' e Lf c c' hc D hfresh hred hwo =>
    subst hred
    rw [menv_update]
    exact BStep.letLocAfter _ _ _ (π.a L) (π.a L') (π.pos ρ) τ' (π.expr e) (π.a Lf) c c'
      ((π.mres_iff (l := ⟨L', ρ⟩)).2 hc) (π.vwf D) ((π.freshAtomDyn_iff ..).2 hfresh)
      (π.expr_openAtom L Lf e) (π.writeOnce_iff.2 hwo)
  | dataCon K l vs i CF hc =>
    rw [store_append_event]
    exact BStep.dataCon _ _ _ K (π.loc l) (vs.map π.val) i CF ((π.mres_iff).2 hc)
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat huniq hn hbty hm hp
      hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc hred hwo =>
    subst hred
    have hle : τs.length ≤ Lfs.length := hLfs.ge
    rw [menv_extendList, case_entries _ _ _ _ _ _ _ hle]
    refine BStep.case _ _ _ (π.loc ls) (π.pats pats) i CF K τ τs κ
      (bs.map fun b => (π.v b.1, π.lty b.2)) (π.expr eκ) m p d cj g f (Lfs.map π.a)
      ((π.mres_iff).2 hc) ((π.holds_iff).2 hread) hK ?_ ?_ (by simpa using hn) ?_ hm hp hd₀ hcj
      (fun j => π.vwf (fac j)) hd hf₀ (fun k => π.vwf (self k)) (by simpa using hLfs)
      ((List.nodup_map_iff π.a.injective).2 hLnd) ?_ ?_
      (by simpa [List.map_map, Function.comp_def] using (List.nodup_map_iff π.v.injective).2 hxnd)
      (by simpa [List.map_map, Function.comp_def, NamePerm.lty, NamePerm.loc] using
        (List.nodup_map_iff π.a.injective).2 hand)
      (π.expr_clauseDistinct.2 hcd)
      (fun hc' => hnc (Clash.openAtoms_iff.2 ((π.clash_iff _ eκ).1 (by
        rw [case_vals π Lfs ls.pos K m τs.length hle]; exact Clash.openAtoms_iff.1 hc'))))
      (by rw [expr_case_contractum _ _ _ _ _ (case_vals_closed _ _ _ _ _), case_vals _ _ _ _ _ _ hle]; rfl)
      (π.writeOnce_iff.2 hwo)
    · rw [pats_eq_map, List.getElem?_map, hpat]; rfl
    · intro κ' bs' e' h
      rw [pats_eq_map, List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨⟨K₀, bs₀, e₀⟩, h₀, he⟩ := h
      simp only [pat, Pat.mk.injEq] at he
      obtain ⟨rfl, -, -⟩ := he
      exact huniq κ' bs₀ e₀ h₀
    · intro h hh hh'
      simpa using hbty h (by simpa using hh) hh'
    · intro a ha
      obtain ⟨a₀, h₀, rfl⟩ := List.mem_map.1 ha
      exact (π.freshAtomDyn_iff ..).2 (hfresh a₀ h₀)
    · intro h hh
      have hh₀ : h < bs.length := by simpa using hh
      simp only [List.getElem_map]
      simp [NamePerm.lty, loc_pos, hpos h hh₀, pos_casePos]
  | app f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr hxnd hqnd hcd =>
    rw [expr_app_contractum _ _ _ _ _ _ (freeVars_app hr)]
    refine BStep.app _ _ _ f (locs.map π.loc) (vs.map π.val) (π.scheme ts) (xs.map π.v)
      (π.expr e) (π.expr e₀) (π.supply s) (π.supply rest) (Typing.functionLookup π hfun)
      (by simpa using Typing.scheme_shaped π hshape) (by simpa using hxs) (by simpa using hlocs) ?_
      ((π.supply_freshFor_iff hw hF Θ S M s).2 hs) (π.freshenE_id_perm hfr)
      ((List.nodup_map_iff π.v.injective).2 hxnd)
      (by simpa [scheme, List.map_map, Function.comp_def] using
        (List.nodup_map_iff π.a.injective).2 hqnd)
      (π.expr_clauseDistinct.2 hcd)
    intro i κ hi hκ hi' hκ' h
    simp only [scheme, List.getElem_map] at h
    simp only [List.getElem_map, loc_pos]
    exact congrArg π.pos (hcons i κ (by simpa [scheme] using hi) (by simpa [scheme] using hκ)
      (by simpa using hi') (by simpa using hκ') (π.r.injective h))

/-- A clash contraction at a closed redex is carried by `π`. -/
def fstep {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (hr : r.freeVars = []) (hF : π.FixesFuns FD) (hw : π.FixesCalls whole)
    (B : FStep DD FD whole Θ S M r Θ' S' M' r') :
    FStep DD (π.funs FD) (π.expr whole) (π.theta Θ) (π.store S) (π.menv M) (π.expr r)
      (π.theta Θ') (π.store S') (π.menv M') (π.expr r') := by
  cases B with
  | letVal x t v₁ e₂ e₀ s rest hcd hclash hs hfr =>
    rw [π.expr_subst1 e₀ x v₁ (freeVars_letE_val hr)]
    exact FStep.letVal _ _ _ (π.v x) (π.lty t) (π.val v₁) (π.expr e₂) (π.expr e₀) (π.supply s)
      (π.supply rest) (π.expr_clauseDistinct.2 hcd) ((π.clash_iff [v₁] e₂).2 hclash)
      ((π.supply_freshFor_iff hw hF Θ S M s).2 hs) (π.freshenE_id_perm hfr)
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs e₀ s rest hc hread hK hpat huniq hn hbty hm hp
      hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hclash hs hsL hfr hwo =>
    have hle : τs.length ≤ Lfs.length := hLfs.ge
    have hps : (((bs.map fun b => (π.v b.1, π.lty b.2)).map (·.2.loc.atom)).zip (Lfs.map π.a)) =
        ((bs.map (·.2.loc.atom)).zip Lfs).map fun p => (π.a p.1, π.a p.2) := by
      rw [show (fun p : Atom × Atom => (π.a p.1, π.a p.2)) = Prod.map π.a π.a from rfl, ← List.zip_map]
      simp [Function.comp_def, List.map_map, NamePerm.lty, NamePerm.loc]
    have hred : π.expr (e₀.substVec (bs.map (·.1))
          ((List.range τs.length).map fun h => .locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩)) =
        (π.expr e₀).substVec ((bs.map fun b => (π.v b.1, π.lty b.2)).map (·.1))
          ((List.range τs.length).map fun h =>
            .locval ⟨(Lfs.map π.a).getD h ⟨0⟩, casePos (π.loc ls).pos K m h⟩) := by
      rw [π.expr_substVec _ _ _ (case_vals_closed _ _ _ _ _), case_vals π Lfs ls.pos K m τs.length hle]
      simp [List.map_map, Function.comp_def]
    rw [menv_extendList, case_entries _ _ _ _ _ _ _ hle, hred]
    refine FStep.case _ _ _ (π.loc ls) (π.pats pats) i CF K τ τs κ
      (bs.map fun b => (π.v b.1, π.lty b.2)) (π.expr eκ) m p d cj g f (Lfs.map π.a) (π.expr e₀)
      (π.supply s) (π.supply rest)
      ((π.mres_iff).2 hc) ((π.holds_iff).2 hread) hK ?_ ?_ (by simpa using hn) ?_ hm hp hd₀ hcj
      (fun j => π.vwf (fac j)) hd hf₀ (fun k => π.vwf (self k)) (by simpa using hLfs)
      ((List.nodup_map_iff π.a.injective).2 hLnd) ?_ ?_
      (by simpa [List.map_map, Function.comp_def] using (List.nodup_map_iff π.v.injective).2 hxnd)
      (by simpa [List.map_map, Function.comp_def, NamePerm.lty, NamePerm.loc] using
        (List.nodup_map_iff π.a.injective).2 hand)
      (π.expr_clauseDistinct.2 hcd)
      (Clash.openAtoms_iff.2 (by
        have h1 := (π.clash_iff _ eκ).2 (Clash.openAtoms_iff.1 hclash)
        rw [case_vals π Lfs ls.pos K m τs.length hle] at h1
        exact h1))
      ((π.supply_freshFor_iff hw hF Θ S M s).2 hs)
      (fun a ha hb => by
        obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
        obtain ⟨b₀, hb₀, he⟩ := List.mem_map.1 hb
        obtain rfl := π.a.injective he
        exact hsL _ ha₀ hb₀)
      (by
        have h1 := π.freshenE_id_perm hfr
        rw [expr_openAtoms] at h1
        rw [hps]; exact h1)
      (π.writeOnce_iff.2 hwo)
    · rw [pats_eq_map, List.getElem?_map, hpat]; rfl
    · intro κ' bs' e' h
      rw [pats_eq_map, List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨⟨K₀, bs₀, e₁⟩, h₀, he⟩ := h
      simp only [pat, Pat.mk.injEq] at he
      obtain ⟨rfl, -, -⟩ := he
      exact huniq κ' bs₀ e₁ h₀
    · intro h hh hh'
      simpa using hbty h (by simpa using hh) hh'
    · intro a ha
      obtain ⟨a₀, h₀, rfl⟩ := List.mem_map.1 ha
      exact (π.freshAtomDyn_iff ..).2 (hfresh a₀ h₀)
    · intro h hh
      have hh₀ : h < bs.length := by simpa using hh
      simp only [List.getElem_map]
      simp [NamePerm.lty, loc_pos, hpos h hh₀, pos_casePos]

/-! ### Evaluation contexts -/

/-- The action on an evaluation context. -/
def ctx : Ctx → Ctx
  | .hole => .hole
  | .letC x t E e₂ => .letC (π.v x) (π.lty t) (ctx E) (π.expr e₂)

theorem expr_fill : ∀ (E : Ctx) (e : Expr), π.expr (E.fill e) = (π.ctx E).fill (π.expr e)
  | .hole, e => rfl
  | .letC x t E e₂, e => by simp only [Ctx.fill, ctx, expr, expr_fill E e]

namespace Step

/-- The hole of `E` sits under `let` first premises only: the free variables of
the redex are free in `E[r]`. -/
theorem freeVars_fill : ∀ (E : Ctx) (r : Expr), ∀ z ∈ r.freeVars, z ∈ (E.fill r).freeVars
  | .hole, r, z, h => h
  | .letC x t E e₂, r, z, h => by
    simp only [Ctx.fill, Expr.freeVars]; exact List.mem_append_left _ (freeVars_fill E r z h)

theorem closed_redex {E : Ctx} {r : Expr} (h : (E.fill r).freeVars = []) : r.freeVars = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun z hz => by simpa [h] using freeVars_fill E r z hz

end Step

open SoCal.NamePerm.Step in
/-- A step of a closed term is carried by `π`, when `π` fixes the function names. -/
def step {Θ : Theta} {S : Store} {M : MEnv} {e : Expr} {Θ' : Theta} {S' : Store} {M' : MEnv}
    {e' : Expr} (he : e.freeVars = []) (hF : π.FixesFuns FD) (hw : π.FixesCalls e)
    (st : _root_.SoCal.Step DD FD Θ S M e Θ' S' M' e') :
    _root_.SoCal.Step DD (π.funs FD) (π.theta Θ) (π.store S) (π.menv M) (π.expr e)
      (π.theta Θ') (π.store S') (π.menv M') (π.expr e') := by
  cases st
  case ctxFresh =>
    rename_i E r r' B
    have B' := π.fstep (closed_redex he) hF hw B
    rw [expr_fill] at B' ⊢
    rw [expr_fill]
    exact .ctxFresh _ _ _ _ _ _ _ _ _ B'
  rename_i E r r' B
  · have B' := π.bstep (closed_redex he) hF hw B
    rw [expr_fill] at B' ⊢
    rw [expr_fill]
    exact .ctx _ _ _ _ _ _ _ _ _ B'

/-! ### The inverse permutation at a renamed configuration -/

namespace Step

theorem val_vars (v : Val) : (π.val v).vars = v.vars.map π.v := by cases v <;> rfl

theorem vals_vars (vs : List Val) :
    (vs.map π.val).flatMap Val.vars = (vs.flatMap Val.vars).map π.v := by
  simp [List.flatMap_map, List.map_flatMap, val_vars]

theorem filter_map_v (l : List Var) (p : Var → Prop) [DecidablePred p] :
    (l.map π.v).filter (fun y => p (π.v.symm y)) = (l.filter p).map π.v := by
  rw [List.filter_map]; congr 1; congr 1; funext y; simp

mutual
theorem expr_freeVars : ∀ e : Expr, (π.expr e).freeVars = e.freeVars.map π.v
  | .val v => by simp [expr, Expr.freeVars, val_vars]
  | .app f ls vs => by simp [expr, Expr.freeVars, vals_vars]
  | .datacon K l vs => by simp [expr, Expr.freeVars, vals_vars]
  | .letE x t e₁ e₂ => by
    simp only [expr, Expr.freeVars, expr_freeVars e₁, expr_freeVars e₂, List.map_append]
    congr 1
    rw [← filter_map_v]; congr 1; funext y
    simp [Equiv.symm_apply_eq]
  | .letloc l le e => by simp [expr, Expr.freeVars, expr_freeVars e]
  | .letregion R τ e => by simp [expr, Expr.freeVars, expr_freeVars e]
  | .case v ps => by simp [expr, Expr.freeVars, val_vars, pats_freeVars ps]
theorem pats_freeVars : ∀ ps : List Pat, Pat.listFreeVars (π.pats ps) = (Pat.listFreeVars ps).map π.v
  | [] => rfl
  | p :: ps => by simp [pats, Pat.listFreeVars, pat_freeVars p, pats_freeVars ps]
theorem pat_freeVars : ∀ p : Pat, (π.pat p).freeVars = p.freeVars.map π.v
  | .mk K bs e => by
    simp only [pat, Pat.freeVars, expr_freeVars e, List.map_map]
    rw [← filter_map_v]; congr 1; funext y
    have hm : (y ∈ List.map (π.v ∘ fun b : Var × LTy => b.1) bs) ↔
        π.v.symm y ∈ List.map (fun b : Var × LTy => b.1) bs := by
      simp only [List.mem_map, Function.comp_apply]
      exact exists_congr fun b => and_congr_right fun _ => (Equiv.eq_symm_apply _).symm
    exact decide_eq_decide.2 (not_congr hm)
end

mutual
theorem expr_calls : ∀ e : Expr, exprCalls (π.expr e) = exprCalls e
  | .val v => rfl
  | .app f ls vs => rfl
  | .datacon K l vs => rfl
  | .letE x t e₁ e₂ => by simp only [expr, exprCalls, expr_calls e₁, expr_calls e₂]
  | .letloc l le e => by simp only [expr, exprCalls, expr_calls e]
  | .letregion R τ e => by simp only [expr, exprCalls, expr_calls e]
  | .case v ps => by simp only [expr, exprCalls, pats_calls ps]
theorem pats_calls : ∀ ps : List Pat, patsCalls (π.pats ps) = patsCalls ps
  | [] => rfl
  | p :: ps => by simp only [pats, patsCalls, pat_calls p, pats_calls ps]
theorem pat_calls : ∀ p : Pat, patCalls (π.pat p) = patCalls p
  | .mk K bs e => by simp only [pat, patCalls, expr_calls e]
end

end Step

open SoCal.NamePerm.Step

theorem closed_iff (e : Expr) : (π.expr e).freeVars = [] ↔ e.freeVars = [] := by
  rw [expr_freeVars]; simp

theorem fixesCalls_symm {e : Expr} (h : π.FixesCalls e) : π.symm.FixesCalls (π.expr e) := by
  intro f hf
  rw [expr_calls] at hf
  simpa [Equiv.symm_apply_eq] using (h f hf).symm

theorem fixesFuns_symm {FD : List FunDecl} (h : π.FixesFuns FD) : π.symm.FixesFuns (π.funs FD) := by
  intro fd' hfd'
  obtain ⟨fd, hfd, rfl⟩ := List.mem_map.1 hfd'
  obtain ⟨h₁, h₂⟩ := h fd hfd
  exact ⟨by simpa [funDecl, Equiv.symm_apply_eq] using h₁.symm, π.fixesCalls_symm h₂⟩

/-- thm:equivariance, the step half: at a closed term, with `π` fixing the
function names, `π` carries steps in both directions. -/
theorem step_iff {Θ : Theta} {S : Store} {M : MEnv} {e : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {e' : Expr} (he : e.freeVars = []) (hF : π.FixesFuns FD) (hw : π.FixesCalls e) :
    Nonempty (_root_.SoCal.Step DD FD Θ S M e Θ' S' M' e') ↔
      Nonempty (_root_.SoCal.Step DD (π.funs FD) (π.theta Θ) (π.store S) (π.menv M) (π.expr e)
        (π.theta Θ') (π.store S') (π.menv M') (π.expr e')) := by
  constructor
  · rintro ⟨st⟩; exact ⟨π.step he hF hw st⟩
  · rintro ⟨st⟩
    have := π.symm.step ((π.closed_iff e).2 he) (π.fixesFuns_symm hF) (π.fixesCalls_symm hw) st
    simp only [symm_funs, symm_theta, symm_store, symm_menv, symm_expr] at this
    exact ⟨this⟩

/-! ### Closedness and fixed calls are preserved by steps

A step from a closed term reaches a closed term when every function body's free
variables are among its parameters (`FunsClosed`, which T-FunctionDef gives,
`funsClosed_of_typed`): D-App's contractum is the freshened body with the
closed arguments substituted for the parameters. -/

/-- Every declared body's free variables are among its parameters. -/
def FunsClosed (FD : List FunDecl) : Prop := ∀ fd ∈ FD, ∀ z ∈ fd.body.freeVars, z ∈ fd.params

namespace Step

mutual
theorem calls_mapLocs (f : Loc → Loc) (g : Region → Region) :
    ∀ e : Expr, exprCalls (e.mapLocs f g) = exprCalls e
  | .val _ => rfl
  | .app .. => rfl
  | .datacon .. => rfl
  | .letE x t e₁ e₂ => by
    simp only [Expr.mapLocs, exprCalls, calls_mapLocs f g e₁, calls_mapLocs f g e₂]
  | .letloc l le e => by simp only [Expr.mapLocs, exprCalls, calls_mapLocs f g e]
  | .letregion R τ e => by simp only [Expr.mapLocs, exprCalls, calls_mapLocs f g e]
  | .case v ps => by simp only [Expr.mapLocs, exprCalls, patsCalls_mapLocs f g ps]
theorem patsCalls_mapLocs (f : Loc → Loc) (g : Region → Region) :
    ∀ ps : List Pat, patsCalls (Pat.listMapLocs f g ps) = patsCalls ps
  | [] => rfl
  | .mk K bs e :: ps => by
    simp only [Pat.listMapLocs, Pat.mapLocs, patsCalls, patCalls, calls_mapLocs f g e,
      patsCalls_mapLocs f g ps]
end

mutual
theorem calls_substV : ∀ (e : Expr) (s : Var → Option Val), exprCalls (e.substV s) = exprCalls e
  | .val _, _ => rfl
  | .app .., _ => rfl
  | .datacon .., _ => rfl
  | .letE x t e₁ e₂, s => by simp only [Expr.substV, exprCalls, calls_substV e₁, calls_substV e₂]
  | .letloc l le e, s => by simp only [Expr.substV, exprCalls, calls_substV e]
  | .letregion R τ e, s => by simp only [Expr.substV, exprCalls, calls_substV e]
  | .case v ps, s => by simp only [Expr.substV, exprCalls, patsCalls_substV ps]
theorem patsCalls_substV : ∀ (ps : List Pat) (s : Var → Option Val),
    patsCalls (Pat.listSubstV s ps) = patsCalls ps
  | [], _ => rfl
  | .mk K bs e :: ps, s => by
    simp only [Pat.listSubstV, Pat.substV, patsCalls, patCalls, calls_substV e,
      patsCalls_substV ps]
end

mutual
theorem calls_freshenE : ∀ (e : Expr) (ρ : Ren) (s s' : Supply) (e' : Expr),
    freshenE ρ s e = some (e', s') → exprCalls e' = exprCalls e
  | .val v, ρ, s, s', e', h => by obtain ⟨rfl, -⟩ := freshenE_val h; rfl
  | .app f ls vs, ρ, s, s', e', h => by obtain ⟨rfl, -⟩ := freshenE_app h; rfl
  | .datacon K l vs, ρ, s, s', e', h => by obtain ⟨rfl, -⟩ := freshenE_datacon h; rfl
  | .letE x t e₁ e₂, ρ, s, s', e', h => by
    obtain ⟨x', s₁, e₁', s₂, e₂', h₁, h₂, h₃, rfl⟩ := freshenE_letE h
    simp only [exprCalls, calls_freshenE e₁ _ _ _ _ h₂, calls_freshenE e₂ _ _ _ _ h₃]
  | .letloc l le e, ρ, s, s', e', h => by
    obtain ⟨a', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letloc h
    simp only [exprCalls, calls_freshenE e _ _ _ _ h₂]
  | .letregion R τ e, ρ, s, s', e', h => by
    obtain ⟨R', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letregion h
    simp only [exprCalls, calls_freshenE e _ _ _ _ h₂]
  | .case v ps, ρ, s, s', e', h => by
    obtain ⟨ps', h₁, rfl⟩ := freshenE_case h
    simp only [exprCalls, patsCalls_freshenPats ps _ _ _ _ h₁]
theorem patsCalls_freshenPats : ∀ (ps : List Pat) (ρ : Ren) (s s' : Supply) (ps' : List Pat),
    freshenPats ρ s ps = some (ps', s') → patsCalls ps' = patsCalls ps
  | [], ρ, s, s', ps', h => by
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  | .mk K bs e :: ps, ρ, s, s', ps', h => by
    obtain ⟨names, s₁, e', s₂, ps₁, h₁, h₂, h₃, rfl⟩ := freshenPats_cons h
    simp only [patsCalls, patCalls, calls_freshenE e _ _ _ _ h₂, patsCalls_freshenPats ps _ _ _ _ h₃]
end

theorem vars_mapLocs (f : Loc → Loc) (v : Val) : (v.mapLocs f).vars = v.vars := by cases v <;> rfl

theorem vals_vars_mapLocs (f : Loc → Loc) (vs : List Val) :
    (vs.map (Val.mapLocs f)).flatMap Val.vars = vs.flatMap Val.vars := by
  simp [List.flatMap_map, vars_mapLocs]

mutual
theorem fv_mapLocs (f : Loc → Loc) (g : Region → Region) :
    ∀ e : Expr, (e.mapLocs f g).freeVars = e.freeVars
  | .val v => by simp only [Expr.mapLocs, Expr.freeVars, vars_mapLocs]
  | .app .. => by simp only [Expr.mapLocs, Expr.freeVars, vals_vars_mapLocs]
  | .datacon .. => by simp only [Expr.mapLocs, Expr.freeVars, vals_vars_mapLocs]
  | .letE x t e₁ e₂ => by
    simp only [Expr.mapLocs, Expr.freeVars, fv_mapLocs f g e₁, fv_mapLocs f g e₂]
  | .letloc l le e => by simp only [Expr.mapLocs, Expr.freeVars, fv_mapLocs f g e]
  | .letregion R τ e => by simp only [Expr.mapLocs, Expr.freeVars, fv_mapLocs f g e]
  | .case v ps => by simp only [Expr.mapLocs, Expr.freeVars, vars_mapLocs, pats_fv_mapLocs f g ps]
theorem pats_fv_mapLocs (f : Loc → Loc) (g : Region → Region) :
    ∀ ps : List Pat, Pat.listFreeVars (Pat.listMapLocs f g ps) = Pat.listFreeVars ps
  | [] => rfl
  | .mk K bs e :: ps => by
    simp only [Pat.listMapLocs, Pat.mapLocs, Pat.listFreeVars, Pat.freeVars, fv_mapLocs f g e,
      pats_fv_mapLocs f g ps, List.map_map, Function.comp_def]
end

theorem val_vars_substV {s : Var → Option Val} (h : ClosedSubst s) (v : Val) :
    ∀ z ∈ (v.substV s).vars, z ∈ v.vars ∧ s z = none := by
  intro z hz
  cases v with
  | var x =>
    simp only [Val.substV] at hz
    cases hs : s x with
    | none =>
      rw [hs] at hz
      simp only [Option.getD_none, Val.vars, List.mem_singleton] at hz
      subst hz; exact ⟨by simp [Val.vars], hs⟩
    | some w => rw [hs] at hz; simp [h x w hs] at hz
  | locval l => simp [Val.substV, Val.vars] at hz

theorem vals_vars_substV {s : Var → Option Val} (h : ClosedSubst s) (vs : List Val) :
    ∀ z ∈ (vs.map (Val.substV s)).flatMap Val.vars, z ∈ vs.flatMap Val.vars ∧ s z = none := by
  intro z hz
  simp only [List.flatMap_map, List.mem_flatMap] at hz
  obtain ⟨v, hv, hz⟩ := hz
  obtain ⟨h₁, h₂⟩ := val_vars_substV h v z hz
  exact ⟨List.mem_flatMap.2 ⟨v, hv, h₁⟩, h₂⟩

mutual
theorem fv_substV : ∀ (e : Expr) (s : Var → Option Val), ClosedSubst s →
    ∀ z ∈ (e.substV s).freeVars, z ∈ e.freeVars ∧ s z = none
  | .val v, s, h, z, hz => by
    simp only [Expr.substV, Expr.freeVars] at hz ⊢; exact val_vars_substV h v z hz
  | .app f ls vs, s, h, z, hz => by
    simp only [Expr.substV, Expr.freeVars] at hz ⊢; exact vals_vars_substV h vs z hz
  | .datacon K l vs, s, h, z, hz => by
    simp only [Expr.substV, Expr.freeVars] at hz ⊢; exact vals_vars_substV h vs z hz
  | .letE x t e₁ e₂, s, h, z, hz => by
    rw [letE_closed h] at hz
    simp only [Expr.freeVars, List.mem_append, List.mem_filter, decide_eq_true_eq] at hz ⊢
    rcases hz with hz | ⟨hz, hne⟩
    · obtain ⟨h₁, h₂⟩ := fv_substV e₁ s h z hz; exact ⟨Or.inl h₁, h₂⟩
    · obtain ⟨h₁, h₂⟩ := fv_substV e₂ _ (h.dropVars [x]) z hz
      refine ⟨Or.inr ⟨h₁, hne⟩, ?_⟩
      simpa [dropVars, hne] using h₂
  | .letloc l le e, s, h, z, hz => by
    simp only [Expr.substV, Expr.freeVars] at hz ⊢; exact fv_substV e s h z hz
  | .letregion R τ e, s, h, z, hz => by
    simp only [Expr.substV, Expr.freeVars] at hz ⊢; exact fv_substV e s h z hz
  | .case v ps, s, h, z, hz => by
    simp only [Expr.substV, Expr.freeVars, List.mem_append] at hz ⊢
    rcases hz with hz | hz
    · obtain ⟨h₁, h₂⟩ := val_vars_substV h v z hz; exact ⟨Or.inl h₁, h₂⟩
    · obtain ⟨h₁, h₂⟩ := pats_fv_substV ps s h z hz; exact ⟨Or.inr h₁, h₂⟩
theorem pats_fv_substV : ∀ (ps : List Pat) (s : Var → Option Val), ClosedSubst s →
    ∀ z ∈ Pat.listFreeVars (Pat.listSubstV s ps), z ∈ Pat.listFreeVars ps ∧ s z = none
  | [], s, h, z, hz => by simp [Pat.listSubstV, Pat.listFreeVars] at hz
  | .mk K bs e :: ps, s, h, z, hz => by
    simp only [Pat.listSubstV, Pat.listFreeVars, List.mem_append] at hz ⊢
    rcases hz with hz | hz
    · rw [pat_closed h] at hz
      simp only [Pat.freeVars, List.mem_filter, decide_eq_true_eq] at hz ⊢
      obtain ⟨h₁, h₂⟩ := fv_substV e _ (h.dropVars _) z hz.1
      refine ⟨Or.inl ⟨h₁, hz.2⟩, ?_⟩
      simpa [dropVars, hz.2] using h₂
    · obtain ⟨h₁, h₂⟩ := pats_fv_substV ps s h z hz; exact ⟨Or.inr h₁, h₂⟩
end

theorem ren_val_vars (ρ : Ren) (v : Val) : (ρ.val v).vars = v.vars.map ρ.var := by cases v <;> rfl

theorem ren_vals_vars (ρ : Ren) (vs : List Val) :
    (vs.map ρ.val).flatMap Val.vars = (vs.flatMap Val.vars).map ρ.var := by
  simp [List.flatMap_map, List.map_flatMap, ren_val_vars]

/-- A clause's binder that the renaming in force maps: through its fresh name. -/
theorem clause_var (ρ : Ren) (bs : List (Var × LTy)) (names : List (Var × Atom))
    (hlen : names.length = bs.length) (y : Var) :
    (y ∈ bs.map (·.1) ∧ (ρ.clause bs names).var y ∈ (ρ.clauseBinders bs names).map (·.1)) ∨
      (y ∉ bs.map (·.1) ∧ (ρ.clause bs names).var y = ρ.var y) := by
  simp only [Ren.clause]
  cases hf : (bs.zip names).find? (fun p => decide (p.1.1 = y)) with
  | some p =>
    left
    have hp := List.mem_of_find?_eq_some hf
    have hpy : p.1.1 = y := by simpa using List.find?_some hf
    refine ⟨List.mem_map.2 ⟨p.1, (List.of_mem_zip hp).1, hpy⟩, ?_⟩
    simp only [Option.map_some, Option.getD_some, Ren.clauseBinders, List.map_map]
    exact List.mem_map.2 ⟨p, hp, rfl⟩
  | none =>
    right
    refine ⟨fun hy => ?_, rfl⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hi' : i < (bs.zip names).length := by simp [hlen, hi]
    have := List.find?_eq_none.1 hf _ (List.getElem_mem hi')
    simp at this

mutual
theorem fv_freshenE : ∀ (e : Expr) (ρ : Ren) (s s' : Supply) (e' : Expr),
    freshenE ρ s e = some (e', s') → ∀ z ∈ e'.freeVars, ∃ y ∈ e.freeVars, ρ.var y = z
  | .val v, ρ, s, s', e', h, z, hz => by
    obtain ⟨rfl, -⟩ := freshenE_val h
    simp only [Expr.freeVars, ren_val_vars, List.mem_map] at hz ⊢; exact hz
  | .app f ls vs, ρ, s, s', e', h, z, hz => by
    obtain ⟨rfl, -⟩ := freshenE_app h
    simp only [Expr.freeVars, ren_vals_vars, List.mem_map] at hz ⊢; exact hz
  | .datacon K l vs, ρ, s, s', e', h, z, hz => by
    obtain ⟨rfl, -⟩ := freshenE_datacon h
    simp only [Expr.freeVars, ren_vals_vars, List.mem_map] at hz ⊢; exact hz
  | .letE x t e₁ e₂, ρ, s, s', e', h, z, hz => by
    obtain ⟨x', s₁, e₁', s₂, e₂', h₁, h₂, h₃, rfl⟩ := freshenE_letE h
    simp only [Expr.freeVars, List.mem_append, List.mem_filter, decide_eq_true_eq] at hz ⊢
    rcases hz with hz | ⟨hz, hne⟩
    · obtain ⟨y, hy, rfl⟩ := fv_freshenE e₁ _ _ _ _ h₂ z hz; exact ⟨y, Or.inl hy, rfl⟩
    · obtain ⟨y, hy, hyz⟩ := fv_freshenE e₂ _ _ _ _ h₃ z hz
      by_cases hyx : y = x
      · subst hyx; simp at hyz; exact absurd hyz.symm hne
      · exact ⟨y, Or.inr ⟨hy, hyx⟩, by simpa [Function.update_of_ne hyx] using hyz⟩
  | .letloc l le e, ρ, s, s', e', h, z, hz => by
    obtain ⟨a', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letloc h
    simp only [Expr.freeVars] at hz ⊢; exact fv_freshenE e _ _ _ _ h₂ z hz
  | .letregion R τ e, ρ, s, s', e', h, z, hz => by
    obtain ⟨R', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letregion h
    simp only [Expr.freeVars] at hz ⊢; exact fv_freshenE e _ _ _ _ h₂ z hz
  | .case v ps, ρ, s, s', e', h, z, hz => by
    obtain ⟨ps', h₁, rfl⟩ := freshenE_case h
    simp only [Expr.freeVars, List.mem_append, ren_val_vars, List.mem_map] at hz ⊢
    rcases hz with hz | hz
    · obtain ⟨y, hy, rfl⟩ := hz; exact ⟨y, Or.inl hy, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := pats_fv_freshen ps _ _ _ _ h₁ z hz; exact ⟨y, Or.inr hy, rfl⟩
theorem pats_fv_freshen : ∀ (ps : List Pat) (ρ : Ren) (s s' : Supply) (ps' : List Pat),
    freshenPats ρ s ps = some (ps', s') →
      ∀ z ∈ Pat.listFreeVars ps', ∃ y ∈ Pat.listFreeVars ps, ρ.var y = z
  | [], ρ, s, s', ps', h, z, hz => by
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hz; simp [Pat.listFreeVars] at hz
  | .mk K bs e :: ps, ρ, s, s', ps', h, z, hz => by
    obtain ⟨names, s₁, e', s₂, ps₁, h₁, h₂, h₃, rfl⟩ := freshenPats_cons h
    simp only [Pat.listFreeVars, List.mem_append] at hz ⊢
    rcases hz with hz | hz
    · simp only [Pat.freeVars, List.mem_filter, decide_eq_true_eq] at hz ⊢
      obtain ⟨hz, hnb⟩ := hz
      obtain ⟨y, hy, rfl⟩ := fv_freshenE e _ _ _ _ h₂ z hz
      rcases clause_var ρ bs names (Supply.takeBinders_eq h₁).1 y with ⟨-, hc⟩ | ⟨hyb, hc⟩
      · exact absurd hc hnb
      · exact ⟨y, Or.inl ⟨hy, hyb⟩, hc.symm⟩
    · obtain ⟨y, hy, rfl⟩ := pats_fv_freshen ps _ _ _ _ h₃ z hz; exact ⟨y, Or.inr hy, rfl⟩
end

theorem vecSubst_ne_none : ∀ (xs : List Var) (vs : List Val), xs.length = vs.length →
    ∀ y ∈ xs, vecSubst xs vs y ≠ none
  | [], _, _, y, hy => by simp at hy
  | _ :: _, [], h, _, _ => by simp at h
  | x :: xs, v :: vs, h, y, hy => by
    rw [vecSubst_cons]
    split_ifs with hxy
    · simp
    · exact vecSubst_ne_none xs vs (by simpa using h) y
        ((List.mem_cons.1 hy).resolve_left fun h' => hxy h'.symm)

theorem calls_of_getElem? : ∀ {ps : List Pat} {κ : ℕ} {p : Pat}, ps[κ]? = some p →
    ∀ f ∈ patCalls p, f ∈ patsCalls ps
  | [], _, _, h => by simp at h
  | q :: ps, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; intro f hf; simp [patsCalls, hf]
  | q :: ps, κ + 1, p, h => by
    simp only [List.getElem?_cons_succ] at h
    intro f hf; simp [patsCalls, calls_of_getElem? h f hf]

end Step

namespace Step

theorem fv_openAtoms (e : Expr) (ps : List (Atom × Atom)) : (e.openAtoms ps).freeVars = e.freeVars :=
  Expr.openAtoms_shape Expr.freeVars (fun f e => fv_mapLocs f id e) e ps

theorem fv_openRegion (e : Expr) (R Rf : Region) : (e.openRegion R Rf).freeVars = e.freeVars :=
  Expr.openRegion_shape Expr.freeVars fv_mapLocs e R Rf

theorem calls_openAtoms (e : Expr) (ps : List (Atom × Atom)) : exprCalls (e.openAtoms ps) = exprCalls e :=
  Expr.openAtoms_shape exprCalls (fun f e => calls_mapLocs f id e) e ps

theorem calls_openRegion (e : Expr) (R Rf : Region) : exprCalls (e.openRegion R Rf) = exprCalls e :=
  Expr.openRegion_shape exprCalls calls_mapLocs e R Rf

end Step

open SoCal.NamePerm.Step

/-- A basic contraction of a closed redex yields a closed contractum when the
declared bodies are closed over their parameters. -/
theorem bstep_closed {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr} (hr : r.freeVars = []) (hFC : FunsClosed FD)
    (B : BStep DD FD whole Θ S M r Θ' S' M' r') : r'.freeVars = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun z hz => ?_
  cases B with
  | letVal x t v₁ e₂ =>
    obtain ⟨hz, hn⟩ := fv_substV e₂ _
      (closedSubst_vecSubst [x] [v₁] (by simpa using freeVars_letE_val hr)) z hz
    have hzx : z ≠ x := by
      rintro rfl; exact vecSubst_ne_none [z] [v₁] rfl z (by simp) hn
    simp only [Expr.freeVars, List.append_eq_nil_iff, List.filter_eq_nil_iff] at hr
    exact hr.2 z hz (by simpa using hzx)
  | letRegion R τ e Rf _ hred =>
    subst hred; rw [fv_openRegion] at hz; simp only [Expr.freeVars] at hr; simp [hr] at hz
  | letLocStart L R τ e Lf c _ _ _ hred =>
    subst hred; rw [Expr.openAtom, fv_openAtoms] at hz; simp only [Expr.freeVars] at hr; simp [hr] at hz
  | letLocTags L L' ρ K e Lf c _ _ hred =>
    subst hred; rw [Expr.openAtom, fv_openAtoms] at hz; simp only [Expr.freeVars] at hr; simp [hr] at hz
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g _ _ _ _ hred =>
    subst hred; rw [Expr.openAtom, fv_openAtoms] at hz; simp only [Expr.freeVars] at hr; simp [hr] at hz
  | letLocAfter L L' ρ τ' e Lf c c' _ _ _ hred =>
    subst hred; rw [Expr.openAtom, fv_openAtoms] at hz; simp only [Expr.freeVars] at hr; simp [hr] at hz
  | dataCon K l vs i CF _ => simp [Expr.freeVars, Val.vars] at hz
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat huniq hn hbty hm hp
      hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc hred hwo =>
    subst hred
    obtain ⟨hz, hnone⟩ := fv_substV _ _ (closedSubst_vecSubst _ _ (case_vals_closed _ _ _ _ _)) z hz
    rw [fv_openAtoms] at hz
    have hsub := Pat.freeVars_sub_list (List.mem_of_getElem? hpat)
    simp only [Expr.freeVars, Val.vars, List.nil_append] at hr
    rw [hr] at hsub
    have hzb : z ∈ bs.map (·.1) := by
      by_contra hzb
      exact List.not_mem_nil (hsub (show z ∈ (Pat.mk K bs eκ).freeVars by
        simp only [Pat.freeVars, List.mem_filter, decide_eq_true_eq]; exact ⟨hz, hzb⟩))
    exact vecSubst_ne_none _ _ (by simp [hn]) z hzb hnone
  | app f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr =>
    obtain ⟨hz, hnone⟩ := fv_substV _ _ (closedSubst_vecSubst _ _ (freeVars_app hr)) z hz
    rw [LocSubst.expr, fv_mapLocs] at hz
    obtain ⟨y, hy, rfl⟩ := fv_freshenE e _ _ _ _ hfr z hz
    obtain ⟨fd, hfd, -, -, hp, hb, -⟩ := hfun
    subst hp hb
    exact vecSubst_ne_none _ _ hxs y (hFC fd hfd y hy) hnone

/-- A clash contraction from a closed redex reaches a closed term. -/
theorem fstep_closed {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr} (hr : r.freeVars = [])
    (B : FStep DD FD whole Θ S M r Θ' S' M' r') : r'.freeVars = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun z hz => ?_
  cases B with
  | letVal x t v₁ e₂ e₀ s rest hcd hclash hs hfr =>
    obtain ⟨hz, hn⟩ := fv_substV e₀ _
      (closedSubst_vecSubst [x] [v₁] (by simpa using freeVars_letE_val hr)) z hz
    obtain ⟨y, hy, rfl⟩ := fv_freshenE e₂ _ _ _ _ hfr z hz
    have hyx : y ≠ x := by
      rintro rfl; exact vecSubst_ne_none [y] [v₁] rfl y (by simp) hn
    simp only [Expr.freeVars, List.append_eq_nil_iff, List.filter_eq_nil_iff] at hr
    exact hr.2 y hy (by simpa using hyx)
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs e₀ s rest hc hread hK hpat huniq hn hbty hm hp
      hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hclash hs hsL hfr =>
    obtain ⟨hz, hnone⟩ := fv_substV _ _ (closedSubst_vecSubst _ _ (case_vals_closed _ _ _ _ _)) z hz
    obtain ⟨y, hy, rfl⟩ := fv_freshenE _ _ _ _ _ hfr z hz
    rw [fv_openAtoms] at hy
    have hsub := Pat.freeVars_sub_list (List.mem_of_getElem? hpat)
    simp only [Expr.freeVars, Val.vars, List.nil_append] at hr
    rw [hr] at hsub
    have hzb : y ∈ bs.map (·.1) := by
      by_contra hzb
      exact List.not_mem_nil (hsub (show y ∈ (Pat.mk K bs eκ).freeVars by
        simp only [Pat.freeVars, List.mem_filter, decide_eq_true_eq]; exact ⟨hy, hzb⟩))
    exact vecSubst_ne_none _ _ (by simp [hn]) y hzb hnone

/-- A clash contraction keeps the calls fixed by `π`. -/
theorem fstep_calls {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr} (hr : π.FixesCalls r)
    (B : FStep DD FD whole Θ S M r Θ' S' M' r') : π.FixesCalls r' := by
  intro fn hfn
  cases B with
  | letVal x t v₁ e₂ e₀ s rest hcd hclash hs hfr =>
    rw [Expr.subst1, calls_substV, calls_freshenE _ _ _ _ _ hfr] at hfn
    exact hr fn (by simp [exprCalls, hfn])
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs e₀ s rest hc hread hK hpat huniq hn hbty hm hp
      hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hclash hs hsL hfr =>
    rw [Expr.substVec, calls_substV, calls_freshenE _ _ _ _ _ hfr, calls_openAtoms] at hfn
    exact hr fn (calls_of_getElem? hpat fn hfn)

/-- A basic contraction keeps the calls fixed by `π`: the contractum's calls are
the redex's, or a declared body's. -/
theorem bstep_calls {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr} (hr : π.FixesCalls r) (hF : π.FixesFuns FD)
    (B : BStep DD FD whole Θ S M r Θ' S' M' r') : π.FixesCalls r' := by
  intro fn hfn
  cases B with
  | letVal x t v₁ e₂ =>
    rw [Expr.subst1, calls_substV] at hfn; exact hr fn (by simp [exprCalls, hfn])
  | letRegion R τ e Rf _ hred =>
    subst hred; rw [calls_openRegion] at hfn; exact hr fn (by simpa [exprCalls] using hfn)
  | letLocStart L R τ e Lf c _ _ _ hred =>
    subst hred; rw [Expr.openAtom, calls_openAtoms] at hfn; exact hr fn (by simpa [exprCalls] using hfn)
  | letLocTags L L' ρ K e Lf c _ _ hred =>
    subst hred; rw [Expr.openAtom, calls_openAtoms] at hfn; exact hr fn (by simpa [exprCalls] using hfn)
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g _ _ _ _ hred =>
    subst hred; rw [Expr.openAtom, calls_openAtoms] at hfn; exact hr fn (by simpa [exprCalls] using hfn)
  | letLocAfter L L' ρ τ' e Lf c c' _ _ _ hred =>
    subst hred; rw [Expr.openAtom, calls_openAtoms] at hfn; exact hr fn (by simpa [exprCalls] using hfn)
  | dataCon K l vs i CF _ => simp [exprCalls] at hfn
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat huniq hn hbty hm hp
      hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc hred hwo =>
    subst hred
    rw [Expr.substVec, calls_substV, calls_openAtoms] at hfn
    exact hr fn (calls_of_getElem? hpat fn hfn)
  | app f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr =>
    rw [Expr.substVec, calls_substV, LocSubst.expr, calls_mapLocs,
      calls_freshenE _ _ _ _ _ hfr] at hfn
    obtain ⟨fd, hfd, -, -, -, hb, -⟩ := hfun
    subst hb
    exact (hF fd hfd).2 fn hfn

namespace Step

theorem fv_fill_step : ∀ (E : Ctx) (r r' : Expr), ∀ z ∈ (E.fill r').freeVars,
    z ∈ r'.freeVars ∨ z ∈ (E.fill r).freeVars
  | .hole, r, r', z, h => Or.inl h
  | .letC x t E e₂, r, r', z, h => by
    simp only [Ctx.fill, Expr.freeVars, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases fv_fill_step E r r' z h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem calls_fill_step : ∀ (E : Ctx) (r r' : Expr), ∀ f ∈ exprCalls (E.fill r'),
    f ∈ exprCalls r' ∨ f ∈ exprCalls (E.fill r)
  | .hole, r, r', f, h => Or.inl h
  | .letC x t E e₂, r, r', f, h => by
    simp only [Ctx.fill, exprCalls, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases calls_fill_step E r r' f h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem calls_fill : ∀ (E : Ctx) (r : Expr), ∀ f ∈ exprCalls r, f ∈ exprCalls (E.fill r)
  | .hole, r, f, h => h
  | .letC x t E e₂, r, f, h => by
    simp only [Ctx.fill, exprCalls]; exact List.mem_append_left _ (calls_fill E r f h)

end Step

/-- A step from a closed term reaches a closed term. -/
theorem step_closed {Θ : Theta} {S : Store} {M : MEnv} {e : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {e' : Expr} (he : e.freeVars = []) (hFC : FunsClosed FD)
    (st : _root_.SoCal.Step DD FD Θ S M e Θ' S' M' e') : e'.freeVars = [] := by
  cases st
  case ctxFresh =>
    rename_i E r r' B
    have hr' := fstep_closed (closed_redex he) B
    refine List.eq_nil_iff_forall_not_mem.2 fun z hz => ?_
    rcases fv_fill_step E r r' z hz with h | h
    · simp [hr'] at h
    · simp [he] at h
  rename_i E r r' B
  have hr' := bstep_closed (closed_redex he) hFC B
  refine List.eq_nil_iff_forall_not_mem.2 fun z hz => ?_
  rcases fv_fill_step E r r' z hz with h | h
  · simp [hr'] at h
  · simp [he] at h

/-- A step keeps the calls fixed by `π`. -/
theorem step_calls {Θ : Theta} {S : Store} {M : MEnv} {e : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {e' : Expr} (hw : π.FixesCalls e) (hF : π.FixesFuns FD)
    (st : _root_.SoCal.Step DD FD Θ S M e Θ' S' M' e') : π.FixesCalls e' := by
  cases st
  case ctxFresh =>
    rename_i E r r' B
    have hr' := π.fstep_calls (fun f hf => hw f (calls_fill E r f hf)) B
    intro f hf
    rcases calls_fill_step E r r' f hf with h | h
    · exact hr' f h
    · exact hw f h
  rename_i E r r' B
  have hr' := π.bstep_calls (fun f hf => hw f (calls_fill E r f hf)) hF B
  intro f hf
  rcases calls_fill_step E r r' f hf with h | h
  · exact hr' f h
  · exact hw f h

theorem funsClosed_perm {FD : List FunDecl} (h : FunsClosed FD) : FunsClosed (π.funs FD) := by
  intro fd' hfd' z hz
  obtain ⟨fd, hfd, rfl⟩ := List.mem_map.1 hfd'
  simp only [funDecl, expr_freeVars, List.mem_map] at hz ⊢
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨y, h fd hfd y hy, rfl⟩

/-- `π` carries a reduction sequence from a closed term, when `π` fixes the
function names and the declared bodies are closed over their parameters. -/
theorem multiStep {Θ : Theta} {S : Store} {M : MEnv} {e : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {e' : Expr} (he : e.freeVars = []) (hF : π.FixesFuns FD) (hFC : FunsClosed FD)
    (hw : π.FixesCalls e) (h : MultiStep DD FD Θ S M e Θ' S' M' e') :
    MultiStep DD (π.funs FD) (π.theta Θ) (π.store S) (π.menv M) (π.expr e)
      (π.theta Θ') (π.store S') (π.menv M') (π.expr e') := by
  induction h with
  | refl => exact .refl _ _ _ _
  | step Θ S M e Θ₁ S₁ M₁ e₁ Θ₂ S₂ M₂ e₂ st _ ih =>
    exact .step _ _ _ _ _ _ _ _ _ _ _ _ (π.step he hF hw st)
      (ih (step_closed he hFC st) (π.step_calls hw hF st))

/-- thm:equivariance, the step half for `⟶*`, in both directions. -/
theorem multiStep_iff {Θ : Theta} {S : Store} {M : MEnv} {e : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {e' : Expr} (he : e.freeVars = []) (hF : π.FixesFuns FD) (hFC : FunsClosed FD)
    (hw : π.FixesCalls e) :
    MultiStep DD FD Θ S M e Θ' S' M' e' ↔
      MultiStep DD (π.funs FD) (π.theta Θ) (π.store S) (π.menv M) (π.expr e)
        (π.theta Θ') (π.store S') (π.menv M') (π.expr e') := by
  constructor
  · exact π.multiStep he hF hFC hw
  · intro h
    have := π.symm.multiStep ((π.closed_iff e).2 he) (π.fixesFuns_symm hF) (π.funsClosed_perm hFC)
      (π.fixesCalls_symm hw) h
    simpa only [symm_funs, symm_theta, symm_store, symm_menv, symm_expr] using this

/-! ### Closedness and fixed calls from typing -/

/-- A term typed at the empty variable environment is closed. -/
theorem closed_of_typed {Θ : Theta} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨fun _ => none, Sg, C, A, N, U, A', N', U', e, t⟩) : e.freeVars = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun z hz => by simpa using D.fv_typed z hz

/-- T-FunctionDef types each body at its parameters: the bodies are closed over
them. -/
theorem funsClosed_of_typed {Θ : Theta} (hok : ∀ fd ∈ FD, Nonempty (FunOk DD FD Θ fd)) :
    FunsClosed FD := by
  intro fd hfd z hz
  obtain ⟨D⟩ := hok fd hfd
  cases D
  rename_i N' U' hshape hatoms hvars D hdisch hU hR
  have := D.fv_typed z hz
  simp only [paramEnv, Option.isSome_map] at this
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 this
  have hpz : p.1 = z := by simpa using List.find?_some hp
  exact hpz ▸ (List.of_mem_zip (List.mem_of_find?_eq_some hp)).1

namespace Step

/-- Every call of a term names a declared function. -/
def CallsDecl (FD : List FunDecl) (e : Expr) : Prop := ∀ f ∈ exprCalls e, ∃ fd ∈ FD, fd.name = f

def PatCallsDecl (FD : List FunDecl) (p : Pat) : Prop := ∀ f ∈ patCalls p, ∃ fd ∈ FD, fd.name = f

theorem callsDecl_of_typed {Θ : Theta} {J : Judg} (D : HasType DD FD Θ J) : CallsDecl FD J.e := by
  refine HasType.rec (motive_1 := fun Θ J _ => CallsDecl FD J.e)
    (motive_2 := fun Θ J _ => PatCallsDecl FD J.pat)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros; intro f hf; simp [exprCalls] at hf
  case tLoc => intros; intro f hf; simp [exprCalls] at hf
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ f hf
    simp only [exprCalls, List.mem_append] at hf
    rcases hf with hf | hf
    · exact ih₁ f hf
    · exact ih₂ f hf
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp f hf
    simp only [exprCalls] at hf
    obtain ⟨p, hp, hf⟩ : ∃ p ∈ pats, f ∈ patCalls p := by
      clear ihp Dpat hd hc
      induction pats with
      | nil => simp [patsCalls] at hf
      | cons p ps ih =>
        simp only [patsCalls, List.mem_append] at hf
        rcases hf with hf | hf
        · exact ⟨p, List.mem_cons_self, hf⟩
        · obtain ⟨q, hq, hf⟩ := ih hf; exact ⟨q, List.mem_cons_of_mem _ hq, hf⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ihp ⟨i, hi⟩ f hf
  case tStart => intros; rename_i ih; exact ih
  case tAdvTags => intros; rename_i ih; exact ih
  case tAdvField => intros; rename_i ih; exact ih
  case tAfter => intros; rename_i ih; exact ih
  case tData => intros; intro f hf; simp [exprCalls] at hf
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN₀ hlink hA₀
      hlinks hsrcs hothers Dargs ih g hg
    simp only [exprCalls, List.mem_singleton] at hg
    subst hg
    obtain ⟨fd, hfd, hn, -⟩ := hfun
    exact ⟨fd, hfd, hn⟩
  case tRegion => intros; rename_i ih; exact ih
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih f hf
    exact ih f hf

end Step

/-- Well-typed calls name declared functions (T-App's `FunctionLookup`), so a
permutation fixing `fd⃗`'s function names fixes every call of a typed term. -/
theorem fixesCalls_of_typed {Θ : Theta} {J : Judg} (hF : π.FixesFuns FD)
    (D : HasType DD FD Θ J) : π.FixesCalls J.e := by
  intro f hf
  obtain ⟨fd, hfd, rfl⟩ := Step.callsDecl_of_typed D f hf
  exact (hF fd hfd).1

end NamePerm

end SoCal

/-
The interpreter: one step of the production semantics computed on finite
configurations, and runs of exactly `k` steps. Fresh names are one past the largest
index in use. A step decomposes the term into an evaluation context and a redex,
contracts the redex by the one applicable rule, and fills the context. `step_sound`
yields the production `Step`; `run_sound` yields `NSteps k`, which gives `MultiStep`.
-/
import SoCal.Examples.Exec.Traverse
import SoCal.Examples.Exec.Typing
import SoCal.Dynamic
import Mathlib.Data.List.GetD

namespace SoCal.Exec

open SoCal

/-! ### Exactly `k` steps -/

/-- `k` production steps from one configuration to another. -/
inductive NSteps (DD : Decls) (FD : List FunDecl) :
    ℕ → Theta → Store → MEnv → Expr → Theta → Store → MEnv → Expr → Prop where
  | zero (Θ : Theta) (S : Store) (M : MEnv) (e : Expr) : NSteps DD FD 0 Θ S M e Θ S M e
  | succ {k : ℕ} {Θ : Theta} {S : Store} {M : MEnv} {e : Expr} {Θ₁ : Theta} {S₁ : Store}
      {M₁ : MEnv} {e₁ : Expr} {Θ₂ : Theta} {S₂ : Store} {M₂ : MEnv} {e₂ : Expr} :
      Nonempty (Step DD FD Θ S M e Θ₁ S₁ M₁ e₁) → NSteps DD FD k Θ₁ S₁ M₁ e₁ Θ₂ S₂ M₂ e₂ →
      NSteps DD FD (k + 1) Θ S M e Θ₂ S₂ M₂ e₂

theorem NSteps.multi {DD : Decls} {FD : List FunDecl} {k : ℕ} {Θ : Theta} {S : Store} {M : MEnv}
    {e : Expr} {Θ' : Theta} {S' : Store} {M' : MEnv} {e' : Expr}
    (h : NSteps DD FD k Θ S M e Θ' S' M' e') : MultiStep DD FD Θ S M e Θ' S' M' e' := by
  induction h with
  | zero Θ S M e => exact .refl Θ S M e
  | succ hs _ ih => exact .step _ _ _ _ _ _ _ _ _ _ _ _ (Classical.choice hs) ih

/-! ### Fresh names -/

def natMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (natMax xs)

theorem le_natMax : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ natMax l
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_natMax h) (le_max_right _ _)

/-- Every name the declarations use has index below `fb`. -/
def fdOK (FD : List FunDecl) (fb : ℕ) : Bool :=
  (funsAtoms FD).all (·.id < fb) && (funsRegions FD).all (·.id < fb) && (funsVars FD).all (·.id < fb)

def atomBase (fb : ℕ) (M : MEnvL) (whole : Expr) : ℕ :=
  natMax (fb :: M.map (·.1.atom.id) ++ whole.atoms.map (·.id)) + 1

def regionBase (fb : ℕ) (Θ : ThetaL) (S : Store) (M : MEnvL) (whole : Expr) : ℕ :=
  natMax (fb :: Θ.map (·.1.id) ++ S.regions.map (·.id) ++ M.map (·.1.pos.region.id) ++
    whole.regions.map (·.id)) + 1

def varBase (fb : ℕ) (whole : Expr) : ℕ := natMax (fb :: whole.allVars.map (·.id)) + 1

section fresh
variable {FD : List FunDecl} {fb : ℕ} (hfb : fdOK FD fb = true)
include hfb

theorem freshAtom {M : MEnvL} {whole : Expr} {a : Atom} (ha : atomBase fb M whole ≤ a.id) :
    FreshAtomDyn FD M.i whole a := by
  simp only [fdOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfb
  unfold atomBase at ha
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨l, hl, rfl⟩
    simp only [MEnvL.i, Option.isSome_map] at hl
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hl
    have := le_natMax (l := fb :: M.map (·.1.atom.id) ++ whole.atoms.map (·.id)) (x := l.atom.id)
      (by simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
          exact Or.inr (Or.inl ⟨_, lookup_mem' hc, rfl⟩))
    omega
  · intro h
    have := le_natMax (l := fb :: M.map (·.1.atom.id) ++ whole.atoms.map (·.id)) (x := a.id)
      (by simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
          exact Or.inr (Or.inr ⟨_, h, rfl⟩))
    omega
  · intro h
    have h1 := hfb.1.1 a h
    have := le_natMax (l := fb :: M.map (·.1.atom.id) ++ whole.atoms.map (·.id)) (x := fb)
      (by simp)
    omega

theorem freshRegion {Θ : ThetaL} {S : Store} {M : MEnvL} {whole : Expr} {R : Region}
    (hR : regionBase fb Θ S M whole ≤ R.id) : FreshRegionDyn FD Θ.i S M.i whole R := by
  simp only [fdOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfb
  unfold regionBase at hR
  set L := fb :: Θ.map (·.1.id) ++ S.regions.map (·.id) ++ M.map (·.1.pos.region.id) ++
    whole.regions.map (·.id) with hL
  have key : ∀ x ∈ L, x < R.id := fun x hx => by have := le_natMax hx; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (key _ (by simp [hL, List.mem_map]; exact Or.inr (Or.inr (Or.inl ⟨R, h, rfl⟩)))) (lt_irrefl _)
  · rintro ⟨l, hl, hr⟩
    simp only [MEnvL.i, Option.isSome_map] at hl
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hl
    refine absurd (key l.pos.region.id ?_) (by rw [hr]; exact lt_irrefl _)
    simp only [hL, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl (Or.inr ⟨_, lookup_mem' hc, rfl⟩))
  · intro h; exact absurd (key _ (by simp [hL, List.mem_map]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨R, h, rfl⟩))))) (lt_irrefl _)
  · intro h
    have h1 := hfb.1.2 R h
    have := key fb (by simp [hL])
    omega
  · simp only [ThetaL.i]
    apply lookup_none_of_not_mem
    intro h
    obtain ⟨p, hp, hpR⟩ := List.mem_map.1 h
    refine absurd (key p.1.id ?_) (by rw [hpR]; exact lt_irrefl _)
    simp only [hL, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩)))

theorem freshVar {whole : Expr} {x : Var} (hx : varBase fb whole ≤ x.id) : FreshVarDyn FD whole x := by
  simp only [fdOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfb
  unfold varBase at hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := le_natMax (l := fb :: whole.allVars.map (·.id)) (x := x.id)
      (by simp only [List.mem_cons, List.mem_map]; exact Or.inr ⟨x, h, rfl⟩)
    omega
  · have h1 := hfb.2 x h
    have := le_natMax (l := fb :: whole.allVars.map (·.id)) (x := fb) (by simp)
    omega

end fresh

/-! ### Decomposition -/

def isValB : Expr → Bool
  | .val _ => true
  | _ => false

/-- `e = E[r]` for the largest `E` whose hole holds no value-bound `let`. -/
def decomp : Expr → Ctx × Expr
  | .letE x t e₁ e₂ =>
    if isValB e₁ then (.hole, .letE x t e₁ e₂)
    else ((Ctx.letC x t (decomp e₁).1 e₂), (decomp e₁).2)
  | e => (.hole, e)

theorem decomp_fill : ∀ e : Expr, (decomp e).1.fill (decomp e).2 = e
  | .letE x t e₁ e₂ => by
    unfold decomp
    split
    · rfl
    · simp only [Ctx.fill, decomp_fill e₁]
  | .val _ => rfl
  | .app .. => rfl
  | .datacon .. => rfl
  | .letloc .. => rfl
  | .letregion .. => rfl
  | .case .. => rfl

/-! ### Contractions -/

/-- A finite configuration `Θ; S; M; e`. -/
structure Cfg where
  Θ : ThetaL
  S : Store
  M : MEnvL
  e : Expr

def dPat : Pat := .mk ⟨0⟩ [] (.val (.var ⟨0⟩))

variable (DD : Decls) (FD : List FunDecl) (fb cd : ℕ)

/-- D-Case at `locval(ls)`. -/
def caseStep (whole : Expr) (Θ : ThetaL) (S : Store) (M : MEnvL) (ls : Loc) (pats : List Pat) :
    Option (ThetaL × Store × MEnvL × Expr) :=
  (mresB DD Θ M ls).bind fun c =>
  (tagAt S ⟨ls.pos, c.idx⟩).bind fun K =>
  (conOf DD K).bind fun ττs =>
  (pats.findIdx? (·.con == K)).bind fun κ =>
  match pats[κ]? with
  | some (.mk K' bs eκ) =>
    let τ := ττs.1
    let τs := ττs.2
    let m := numFactored τs τ
    let Lfs : List Atom := (List.range τs.length).map fun h => ⟨atomBase fb M whole + h⟩
    let tr := trav DD S cd (S.length + 1)
    req (decide (S.map Prod.fst).Nodup && K' == K && (List.range pats.length).all (fun i => i == κ || (pats.getD i dPat).con != K) &&
        bs.length == τs.length &&
        decide (∀ h (hh : h < bs.length) (hh' : h < τs.length), bs[h].2.ty = τs[h]) &&
        decide (∀ h (hh : h < bs.length), (bs[h]'hh).2.loc.pos = casePos ls.pos K m h) &&
        decide (bs.map (·.1)).Nodup && decide (bs.map (·.2.loc.atom)).Nodup && eκ.clauseDistinctB &&
        !decide (Clash ((List.range τs.length).map fun h =>
            Val.locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩)
          (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs))))
      ((facLoop tr ls.pos K τs τ 0 m c).bind fun r =>
        (selfLoop (fun f => tr ls.pos f τ) (τs.length - m) r.1.tagNext).map fun r' =>
          (Θ, S, extendL M ((List.range τs.length).map fun h =>
              (⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩, (r.2 ++ r'.2).getD h (.mk 0 []))),
            (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)).substVec
              (bs.map (·.1))
              ((List.range τs.length).map fun h => .locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩)))
  | none => none

/-- The supply D-App freshens a body with. -/
def appSupply (whole : Expr) (Θ : ThetaL) (S : Store) (M : MEnvL) (body : Expr) : Supply :=
  ⟨(List.range body.locs.length).map (fun i => ⟨atomBase fb M whole + i⟩),
   (List.range body.bareRegions.length).map (fun i => ⟨regionBase fb Θ S M whole + i⟩),
   (List.range body.allVars.length).map (fun i => ⟨varBase fb whole + i⟩)⟩

/-- D-App. -/
def appStep (whole : Expr) (Θ : ThetaL) (S : Store) (M : MEnvL) (f : Var) (locs : List Loc)
    (vs : List Val) : Option (ThetaL × Store × MEnvL × Expr) :=
  (funB FD f).bind fun fd =>
  req (decide (fd.scheme.Shaped vs.length) && fd.params.length == vs.length &&
      locs.length == vs.length + 1 && consB fd.scheme locs && decide fd.params.Nodup &&
      decide (fd.scheme.quant.map (·.1)).Nodup && fd.body.clauseDistinctB)
    ((freshenE Ren.id (appSupply fb whole Θ S M fd.body) fd.body).map fun r =>
      (Θ, S, M, (LocSubst.expr ⟨fd.scheme.quant, locs⟩ r.1).substVec fd.params vs))

/-- The basic contraction of a redex `r`, its freshness read against `whole`. -/
def contract (whole : Expr) (Θ : ThetaL) (S : Store) (M : MEnvL) :
    Expr → Option (ThetaL × Store × MEnvL × Expr)
  | .letE x _ e₁ e₂ =>
    match e₁ with
    | .val v => req (e₂.clauseDistinctB && !decide (Clash [v] e₂)) (some (Θ, S, M, e₂.subst1 x v))
    | _ => none
  | .letregion R τ e =>
    let Rf : Region := ⟨regionBase fb Θ S M whole⟩
    some ((Rf, τ) :: Θ, S, M, e.openRegion R Rf)
  | .letloc l le e =>
    let Lf : Atom := ⟨atomBase fb M whole⟩
    match le with
    | .start R τ =>
      req (l.pos == ⟨R, []⟩ && Θ.lookup R == some τ && isZeroB DD cd τ (zeroCur DD cd τ))
        (some (Θ, S, (Loc.root Lf R, zeroCur DD cd τ) :: M, e.openAtom l.atom Lf))
    | .advTags l' _ =>
      req (l'.pos == l.pos)
        ((mresB DD Θ M l').map fun c => (Θ, S, (⟨Lf, l.pos⟩, c.tagNext) :: M, e.openAtom l.atom Lf))
    | .advField l' K j t' =>
      req (l'.pos == l.pos && t'.loc.pos == l.pos.child ⟨K, j⟩ && decide (S.map Prod.fst).Nodup)
        ((mresB DD Θ M l').bind fun c => (c.get ⟨K, j⟩).bind fun cK =>
          (trav DD S cd (S.length + 1) (l.pos.child ⟨K, j⟩) cK t'.ty).map fun g =>
            (Θ, S, (⟨Lf, l.pos⟩, c.replace ⟨K, j⟩ g) :: M, e.openAtom l.atom Lf))
    | .after t' =>
      req (t'.loc.pos == l.pos && decide (S.map Prod.fst).Nodup)
        ((mresB DD Θ M t'.loc).bind fun c => (trav DD S cd (S.length + 1) l.pos c t'.ty).map fun c' =>
          (Θ, S, (⟨Lf, l.pos⟩, c') :: M, e.openAtom l.atom Lf))
  | .datacon K l _ =>
    (mresB DD Θ M l).map fun c => (Θ, S ++ [(⟨l.pos, c.idx⟩, K)], M, .val (.locval l))
  | .case (.locval ls) pats => caseStep DD fb cd whole Θ S M ls pats
  | .app f locs vs => appStep FD fb whole Θ S M f locs vs
  | _ => none

/-- One step. -/
def step (c : Cfg) : Option Cfg :=
  (contract DD FD fb cd c.e c.Θ c.S c.M (decomp c.e).2).map fun r =>
    ⟨r.1, r.2.1, r.2.2.1, (decomp c.e).1.fill r.2.2.2⟩

/-- `k` steps. -/
def run : ℕ → Cfg → Option Cfg
  | 0, c => some c
  | k + 1, c => (step DD FD fb cd c).bind (run k)

/-- The number of steps to the first value, within `fuel` steps (used by tests only). -/
def stepsToValue : ℕ → ℕ → Cfg → Option ℕ
  | 0, _, _ => none
  | fuel + 1, k, c =>
    if isValB c.e then some k else (step DD FD fb cd c).bind (stepsToValue fuel (k + 1))

end SoCal.Exec

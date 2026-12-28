/-
Name permutations (def:name-permutation; thm:equivariance).

A name permutation is three bijections: on term variables, location atoms and
regions. It acts on everything that carries names. Function names (a call's
function position and `FunDecl.name`, interpretation point 5), constructor
names, datatype names, paths and keys are not renamed. The datatype
declarations carry no names, so a permutation fixes them.

The name-keyed maps (`Γ`, `C`, `A`, `Θ`, `M`) are pushed forward through the
inverse: `(π Γ) x = π(Γ(π⁻¹ x))`. The sets `Σ, N, U` are read the same way:
`l ∈ π N ↔ π⁻¹ l ∈ N`.
-/
import SoCal.ConfigWF

namespace SoCal

/-- A name permutation: bijections on term variables, atoms and regions. -/
structure NamePerm where
  v : Var ≃ Var
  a : Atom ≃ Atom
  r : Region ≃ Region

namespace NamePerm

variable (π : NamePerm)

/-- The inverse permutation. -/
def symm : NamePerm := ⟨π.v.symm, π.a.symm, π.r.symm⟩

def pos (ρ : Pos) : Pos := ⟨π.r ρ.region, ρ.path⟩
def loc (l : Loc) : Loc := ⟨π.a l.atom, π.pos l.pos⟩
def addr (a : Addr) : Addr := ⟨π.pos a.pos, a.idx⟩
def lty (t : LTy) : LTy := ⟨t.ty, π.loc t.loc⟩

def locExpr : LocExpr → LocExpr
  | .start R τ => .start (π.r R) τ
  | .advTags l K => .advTags (π.loc l) K
  | .after t => .after (π.lty t)
  | .advField l K j t => .advField (π.loc l) K j (π.lty t)

def val : Val → Val
  | .var x => .var (π.v x)
  | .locval l => .locval (π.loc l)

mutual
/-- Every name occurrence and every binder. A call's function position is not
renamed (interpretation point 5). -/
def expr : Expr → Expr
  | .val v => .val (π.val v)
  | .app f ls vs => .app f (ls.map π.loc) (vs.map π.val)
  | .datacon K l vs => .datacon K (π.loc l) (vs.map π.val)
  | .letE x t e₁ e₂ => .letE (π.v x) (π.lty t) (expr e₁) (expr e₂)
  | .letloc l le e => .letloc (π.loc l) (π.locExpr le) (expr e)
  | .letregion R τ e => .letregion (π.r R) τ (expr e)
  | .case v ps => .case (π.val v) (pats ps)
def pats : List Pat → List Pat
  | [] => []
  | p :: ps => pat p :: pats ps
def pat : Pat → Pat
  | .mk K bs e => .mk K (bs.map fun b => (π.v b.1, π.lty b.2)) (expr e)
end

def scheme (ts : Scheme) : Scheme :=
  ⟨ts.quant.map fun q => (π.a q.1, π.r q.2), ts.args.map π.lty, π.lty ts.res⟩

/-- A function declaration: its name is kept (interpretation point 5). -/
def funDecl (fd : FunDecl) : FunDecl :=
  ⟨fd.name, π.scheme fd.scheme, fd.params.map π.v, π.expr fd.body⟩

def funs (FD : List FunDecl) : List FunDecl := FD.map π.funDecl

def program (P : Program) : Program := ⟨P.decls, π.funs P.funs, π.expr P.main⟩

def boot (b : Boot) : Boot := ⟨π.r b.R, π.a b.L, b.τ⟩

def supply (s : Supply) : Supply := ⟨s.atoms.map π.a, s.regions.map π.r, s.vars.map π.v⟩

def obs : Obs → Obs
  | .phi => .phi
  | .loc l => .loc (π.loc l)

def astate : AState → AState
  | .unstarted => .unstarted
  | .started F => .started fun p => (F p).map π.a

/-! Name-keyed maps and sets: pushed forward through the inverse. -/

def tenv (Γ : TEnv) : TEnv := fun x => (Γ (π.v.symm x)).map π.lty
def locSet (X : LocSet) : LocSet := {l | π.symm.loc l ∈ X}
def cenv (C : CEnv) : CEnv := fun l => (C (π.symm.loc l)).map π.locExpr
def aenv (A : AEnv) : AEnv := fun R => (A (π.r.symm R)).map π.astate
def theta (Θ : Theta) : Theta := fun R => Θ (π.r.symm R)
def menv (M : MEnv) : MEnv := fun l => M (π.symm.loc l)
def store (S : Store) : Store := S.map fun e => (π.addr e.1, e.2)

def judg (J : Judg) : Judg :=
  ⟨π.tenv J.Γ, π.locSet J.Sg, π.cenv J.C, π.aenv J.A, π.locSet J.N, π.locSet J.U, π.aenv J.A',
    π.locSet J.N', π.locSet J.U', π.expr J.e, π.lty J.t⟩

def pjudg (J : PJudg) : PJudg :=
  ⟨π.lty J.scrut, π.tenv J.Γ, π.locSet J.Sg, π.cenv J.C, π.aenv J.A, π.locSet J.N, π.locSet J.U,
    π.aenv J.A', π.locSet J.N', π.locSet J.U', π.pat J.pat, π.lty J.t⟩

/-! ### Inverse laws -/

@[simp] theorem symm_v : π.symm.v = π.v.symm := rfl
@[simp] theorem symm_a : π.symm.a = π.a.symm := rfl
@[simp] theorem symm_r : π.symm.r = π.r.symm := rfl
@[simp] theorem symm_symm : π.symm.symm = π := by cases π; rfl

@[simp] theorem pos_region (ρ : Pos) : (π.pos ρ).region = π.r ρ.region := rfl
@[simp] theorem pos_path (ρ : Pos) : (π.pos ρ).path = ρ.path := rfl
@[simp] theorem loc_atom (l : Loc) : (π.loc l).atom = π.a l.atom := rfl
@[simp] theorem loc_pos (l : Loc) : (π.loc l).pos = π.pos l.pos := rfl
@[simp] theorem lty_ty (t : LTy) : (π.lty t).ty = t.ty := rfl
@[simp] theorem lty_loc (t : LTy) : (π.lty t).loc = π.loc t.loc := rfl

@[simp] theorem symm_pos (ρ : Pos) : π.symm.pos (π.pos ρ) = ρ := by simp [pos]
@[simp] theorem pos_symm (ρ : Pos) : π.pos (π.symm.pos ρ) = ρ := by simp [pos]
@[simp] theorem symm_loc (l : Loc) : π.symm.loc (π.loc l) = l := by simp [loc]
@[simp] theorem loc_symm (l : Loc) : π.loc (π.symm.loc l) = l := by simp [loc]
@[simp] theorem symm_lty (t : LTy) : π.symm.lty (π.lty t) = t := by simp [lty]
@[simp] theorem lty_symm (t : LTy) : π.lty (π.symm.lty t) = t := by simp [lty]

theorem pos_injective : Function.Injective π.pos := fun a b h => by
  simpa using congrArg π.symm.pos h
theorem loc_injective : Function.Injective π.loc := fun a b h => by
  simpa using congrArg π.symm.loc h
theorem lty_injective : Function.Injective π.lty := fun a b h => by
  simpa using congrArg π.symm.lty h

@[simp] theorem pos_inj {ρ ρ' : Pos} : π.pos ρ = π.pos ρ' ↔ ρ = ρ' := π.pos_injective.eq_iff
@[simp] theorem loc_inj {l l' : Loc} : π.loc l = π.loc l' ↔ l = l' := π.loc_injective.eq_iff
@[simp] theorem lty_inj {t t' : LTy} : π.lty t = π.lty t' ↔ t = t' := π.lty_injective.eq_iff

@[simp] theorem pos_child (ρ : Pos) (κ : Key) : π.pos (ρ.child κ) = (π.pos ρ).child κ := rfl
@[simp] theorem pos_extend (ρ : Pos) (p : Path) : π.pos (ρ.extend p) = (π.pos ρ).extend p := rfl
@[simp] theorem loc_root (L : Atom) (R : Region) : π.loc (Loc.root L R) = Loc.root (π.a L) (π.r R) := rfl

@[simp] theorem mem_locSet (X : LocSet) (l : Loc) : π.loc l ∈ π.locSet X ↔ l ∈ X := by
  simp [locSet]
theorem mem_locSet' (X : LocSet) (l : Loc) : l ∈ π.locSet X ↔ π.symm.loc l ∈ X := Iff.rfl

@[simp] theorem tenv_apply (Γ : TEnv) (x : Var) : π.tenv Γ (π.v x) = (Γ x).map π.lty := by simp [tenv]
@[simp] theorem cenv_apply (C : CEnv) (l : Loc) : π.cenv C (π.loc l) = (C l).map π.locExpr := by
  simp [cenv]
@[simp] theorem aenv_apply (A : AEnv) (R : Region) : π.aenv A (π.r R) = (A R).map π.astate := by
  simp [aenv]
@[simp] theorem theta_apply (Θ : Theta) (R : Region) : π.theta Θ (π.r R) = Θ R := by simp [theta]
@[simp] theorem menv_apply (M : MEnv) (l : Loc) : π.menv M (π.loc l) = M l := by simp [menv]

/-! ### Round trips: `π⁻¹ (π x) = x` for every action -/

@[simp] theorem symm_locExpr (le : LocExpr) : π.symm.locExpr (π.locExpr le) = le := by
  cases le <;> simp [locExpr]
@[simp] theorem symm_val (v : Val) : π.symm.val (π.val v) = v := by cases v <;> simp [val]
@[simp] theorem symm_obs (o : Obs) : π.symm.obs (π.obs o) = o := by cases o <;> simp [obs]
@[simp] theorem symm_astate (s : AState) : π.symm.astate (π.astate s) = s := by
  cases s with
  | unstarted => rfl
  | started F =>
    simp only [astate, AState.started.injEq]
    funext p; cases F p <;> simp

mutual
theorem symm_expr : ∀ e : Expr, π.symm.expr (π.expr e) = e
  | .val v => by simp [expr]
  | .app f ls vs => by simp [expr, List.map_map, Function.comp_def]
  | .datacon K l vs => by simp [expr, List.map_map, Function.comp_def]
  | .letE x t e₁ e₂ => by simp [expr, symm_expr e₁, symm_expr e₂]
  | .letloc l le e => by simp [expr, symm_expr e]
  | .letregion R τ e => by simp [expr, symm_expr e]
  | .case v ps => by simp [expr, symm_pats ps]
theorem symm_pats : ∀ ps : List Pat, π.symm.pats (π.pats ps) = ps
  | [] => by simp [pats]
  | p :: ps => by simp [pats, symm_pat p, symm_pats ps]
theorem symm_pat : ∀ p : Pat, π.symm.pat (π.pat p) = p
  | .mk K bs e => by simp [pat, symm_expr e, List.map_map, Function.comp_def]
end

@[simp] theorem symm_scheme (ts : Scheme) : π.symm.scheme (π.scheme ts) = ts := by
  simp [scheme, List.map_map, Function.comp_def]
@[simp] theorem symm_funDecl (fd : FunDecl) : π.symm.funDecl (π.funDecl fd) = fd := by
  simp [funDecl, symm_expr, List.map_map, Function.comp_def]
@[simp] theorem symm_funs (FD : List FunDecl) : π.symm.funs (π.funs FD) = FD := by
  simp [funs, List.map_map, Function.comp_def]
@[simp] theorem symm_program (P : Program) : π.symm.program (π.program P) = P := by
  cases P; simp [program, symm_expr]
@[simp] theorem symm_boot (b : Boot) : π.symm.boot (π.boot b) = b := by simp [boot]
@[simp] theorem symm_supply (s : Supply) : π.symm.supply (π.supply s) = s := by
  simp [supply, List.map_map, Function.comp_def]
@[simp] theorem symm_tenv (Γ : TEnv) : π.symm.tenv (π.tenv Γ) = Γ := by
  funext x; simp only [tenv, symm_v, Equiv.symm_symm, Equiv.symm_apply_apply]
  cases Γ x <;> simp
@[simp] theorem symm_locSet (X : LocSet) : π.symm.locSet (π.locSet X) = X := by
  ext l; simp [locSet]
@[simp] theorem symm_cenv (C : CEnv) : π.symm.cenv (π.cenv C) = C := by
  funext l; simp only [cenv, symm_symm, symm_loc]; cases C l <;> simp
@[simp] theorem symm_aenv (A : AEnv) : π.symm.aenv (π.aenv A) = A := by
  funext R; simp only [aenv, symm_r, Equiv.symm_symm, Equiv.symm_apply_apply]; cases A R <;> simp
@[simp] theorem symm_theta (Θ : Theta) : π.symm.theta (π.theta Θ) = Θ := by
  funext R; simp [theta]
@[simp] theorem symm_menv (M : MEnv) : π.symm.menv (π.menv M) = M := by
  funext l; simp [menv]
@[simp] theorem symm_store (S : Store) : π.symm.store (π.store S) = S := by
  simp [store, addr, List.map_map, Function.comp_def]
@[simp] theorem symm_judg (J : Judg) : π.symm.judg (π.judg J) = J := by
  cases J; simp [judg, symm_expr]
@[simp] theorem symm_pjudg (J : PJudg) : π.symm.pjudg (π.pjudg J) = J := by
  cases J; simp [pjudg, symm_pat]

end NamePerm

end SoCal

/-
def:value-subst, binding-sensitively: capture-avoiding instances, α-equivalence
and the results of a value substitution.

`CaInst Γ θ e e'`: `e'` is a capture-avoiding instance of `e` under the
substitution `θ`. The two terms have the same shape, binder for binder; `Γ` is
the stack of binder pairs in force, innermost first, a pair relating a binder of
`e` to its partner in `e'`, and an occurrence's binder is found by lookup in
`Γ` (`AlphaName`, the first pair naming either side names both).

- An occurrence bound in `e` is, in `e'`, an occurrence of the name its binder's
  partner bears, and is bound by that partner.
- A free occurrence of a variable `x` with `θ x = some v` is `v` in `e'`, and no
  name of `v` (its variable; the atom and region of a location value) is a name
  a binder of `e'` binds at that place (`CaVal`).
- Every other free occurrence is unchanged and stays free (`AlphaName` at a name
  no pair names on the left: the name itself, which no pair names on the right).

Names occur in values, a call's location vector, a constructor's destination,
location expressions (a `start` form's region included), located type
annotations, a `letloc` binder's position and a clause binder's annotation
position; the function position of a call is a function name and is compared by
equality. The binders are a `let`'s variable, a `letloc`'s atom, a
`letregion`'s region, and a clause's variables and annotation atoms, one binding
group whose scope is the branch (def:lexical-scope).

`Alpha e e'` is `CaInst [] (fun _ => none) e e'`: α-equivalence, the instance
under the empty substitution.

`IsResult` is def:value-subst's notion of a result, parametrised by the
freshness of the transition: a capture-avoiding instance in which every binder
whose name changed bears a name occurring nowhere in the subject and fresh for
the transition, and which renames no binder where no binder clashes.

The specification is the one of the Rocq development's `casub` (CASubst.v),
there with the later binder of a clause on top of the stack; here the first
binder of a clause is found first, as in `freshenPats`. On a clause-distinct
term the two agree.
-/
import SoCal.Dynamic

namespace SoCal

/-- A name of one of the three sorts. -/
inductive SName where
  | atom (a : Atom)
  | region (R : Region)
  | var (x : Var)
deriving DecidableEq, Repr

/-- A stack of binder pairs, innermost first. -/
abbrev BStack := List (SName × SName)

/-- The names of a value: a variable's own name; a location value's atom and
region. -/
def Val.names : Val → List SName
  | .var x => [.var x]
  | .locval l => [.atom l.atom, .region l.pos.region]

/-- Every name occurring in a term, free or bound (function names included). -/
def Expr.names (e : Expr) : List SName :=
  e.atoms.map SName.atom ++ e.regions.map SName.region ++ e.allVars.map SName.var

/-- The names of a term's binders. -/
def Expr.binderNames (e : Expr) : List SName :=
  e.bvars.map SName.var ++ e.atomBinders.map (SName.atom ·.1) ++ e.regionBinders.map (SName.region ·.1)

/-! ### Occurrences related through the stack -/

/-- `n₁` (left) and `n₂` (right) are related by `Γ`: the first pair naming
either one names both; when no pair does, they are equal. -/
def AlphaName : BStack → SName → SName → Prop
  | [], n₁, n₂ => n₁ = n₂
  | (a, b) :: Γ, n₁, n₂ => if a = n₁ then b = n₂ else b ≠ n₂ ∧ AlphaName Γ n₁ n₂

def AlphaPos (Γ : BStack) (ρ₁ ρ₂ : Pos) : Prop :=
  AlphaName Γ (.region ρ₁.region) (.region ρ₂.region) ∧ ρ₁.path = ρ₂.path

def AlphaLoc (Γ : BStack) (l₁ l₂ : Loc) : Prop :=
  AlphaName Γ (.atom l₁.atom) (.atom l₂.atom) ∧ AlphaPos Γ l₁.pos l₂.pos

def AlphaLTy (Γ : BStack) (t₁ t₂ : LTy) : Prop := t₁.ty = t₂.ty ∧ AlphaLoc Γ t₁.loc t₂.loc

def AlphaLE (Γ : BStack) : LocExpr → LocExpr → Prop
  | .start R₁ τ₁, .start R₂ τ₂ => AlphaName Γ (.region R₁) (.region R₂) ∧ τ₁ = τ₂
  | .advTags l₁ K₁, .advTags l₂ K₂ => AlphaLoc Γ l₁ l₂ ∧ K₁ = K₂
  | .after t₁, .after t₂ => AlphaLTy Γ t₁ t₂
  | .advField l₁ K₁ j₁ t₁, .advField l₂ K₂ j₂ t₂ =>
    AlphaLoc Γ l₁ l₂ ∧ K₁ = K₂ ∧ j₁ = j₂ ∧ AlphaLTy Γ t₁ t₂
  | _, _ => False

def AlphaVal (Γ : BStack) : Val → Val → Prop
  | .var x₁, .var x₂ => AlphaName Γ (.var x₁) (.var x₂)
  | .locval l₁, .locval l₂ => AlphaLoc Γ l₁ l₂
  | _, _ => False

/-- A value occurrence under the substitution `θ`: a bound variable goes to its
binder's partner; a free substituted variable `x` becomes `θ x`, none of whose
names a binder of the right term binds here; anything else stays. -/
def CaVal (Γ : BStack) (θ : Var → Option Val) : Val → Val → Prop
  | .var x, v₂ =>
    if SName.var x ∈ Γ.map Prod.fst then AlphaVal Γ (.var x) v₂ else
      match θ x with
      | some v => v₂ = v ∧ ∀ n ∈ v.names, n ∉ Γ.map Prod.snd
      | none => AlphaVal Γ (.var x) v₂
  | .locval l, v₂ => AlphaVal Γ (.locval l) v₂

/-- A clause binder and its partner: the same type, the annotation positions
related at the clause's context. -/
def AlphaBinder (Γ : BStack) (b₁ b₂ : Var × LTy) : Prop :=
  b₁.2.ty = b₂.2.ty ∧ AlphaPos Γ b₁.2.loc.pos b₂.2.loc.pos

/-- The pairs a clause's binding group pushes for its branch: per binder, its
variable and its annotation atom, the first binder first. -/
def clausePairs : List (Var × LTy) → List (Var × LTy) → BStack
  | b₁ :: bs₁, b₂ :: bs₂ =>
    (.var b₁.1, .var b₂.1) :: (.atom b₁.2.loc.atom, .atom b₂.2.loc.atom) :: clausePairs bs₁ bs₂
  | _, _ => []

/-! ### Capture-avoiding instances -/

mutual
/-- `e'` is a capture-avoiding instance of `e` under `θ`, at the binder pairs
`Γ`. -/
def CaInst (Γ : BStack) (θ : Var → Option Val) : Expr → Expr → Prop
  | .val v₁, .val v₂ => CaVal Γ θ v₁ v₂
  | .app f₁ ls₁ vs₁, .app f₂ ls₂ vs₂ =>
    f₁ = f₂ ∧ List.Forall₂ (AlphaLoc Γ) ls₁ ls₂ ∧ List.Forall₂ (CaVal Γ θ) vs₁ vs₂
  | .datacon K₁ l₁ vs₁, .datacon K₂ l₂ vs₂ =>
    K₁ = K₂ ∧ AlphaLoc Γ l₁ l₂ ∧ List.Forall₂ (CaVal Γ θ) vs₁ vs₂
  | .letE x₁ t₁ a₁ b₁, .letE x₂ t₂ a₂ b₂ =>
    AlphaLTy Γ t₁ t₂ ∧ CaInst Γ θ a₁ a₂ ∧ CaInst ((.var x₁, .var x₂) :: Γ) θ b₁ b₂
  | .letloc l₁ le₁ e₁, .letloc l₂ le₂ e₂ =>
    AlphaPos Γ l₁.pos l₂.pos ∧ AlphaLE Γ le₁ le₂ ∧
      CaInst ((.atom l₁.atom, .atom l₂.atom) :: Γ) θ e₁ e₂
  | .letregion R₁ τ₁ e₁, .letregion R₂ τ₂ e₂ =>
    τ₁ = τ₂ ∧ CaInst ((.region R₁, .region R₂) :: Γ) θ e₁ e₂
  | .case v₁ ps₁, .case v₂ ps₂ => CaVal Γ θ v₁ v₂ ∧ CaInstPats Γ θ ps₁ ps₂
  | _, _ => False
/-- Clause lists, clause by clause. -/
def CaInstPats (Γ : BStack) (θ : Var → Option Val) : List Pat → List Pat → Prop
  | [], [] => True
  | p₁ :: ps₁, p₂ :: ps₂ => CaInstPat Γ θ p₁ p₂ ∧ CaInstPats Γ θ ps₁ ps₂
  | _, _ => False
/-- A clause: the same constructor, the binders related, the branch at the
binding group's pairs. -/
def CaInstPat (Γ : BStack) (θ : Var → Option Val) : Pat → Pat → Prop
  | .mk K₁ bs₁ e₁, .mk K₂ bs₂ e₂ =>
    K₁ = K₂ ∧ List.Forall₂ (AlphaBinder Γ) bs₁ bs₂ ∧ CaInst (clausePairs bs₁ bs₂ ++ Γ) θ e₁ e₂
end

/-- α-equivalence: a capture-avoiding instance under the empty substitution. -/
def Alpha (e e' : Expr) : Prop := CaInst [] (fun _ => none) e e'

/-! ### Results of a value substitution -/

mutual
/-- The binders of two terms of one shape, paired in preorder (left binder,
right binder); the pairs of a clause are its binding group's. -/
def Expr.binderZip : Expr → Expr → BStack
  | .letE x₁ _ a₁ b₁, .letE x₂ _ a₂ b₂ => (.var x₁, .var x₂) :: (a₁.binderZip a₂ ++ b₁.binderZip b₂)
  | .letloc l₁ _ e₁, .letloc l₂ _ e₂ => (.atom l₁.atom, .atom l₂.atom) :: e₁.binderZip e₂
  | .letregion R₁ _ e₁, .letregion R₂ _ e₂ => (.region R₁, .region R₂) :: e₁.binderZip e₂
  | .case _ ps₁, .case _ ps₂ => Pat.listBinderZip ps₁ ps₂
  | _, _ => []
def Pat.listBinderZip : List Pat → List Pat → BStack
  | p₁ :: ps₁, p₂ :: ps₂ => p₁.binderZip p₂ ++ Pat.listBinderZip ps₁ ps₂
  | _, _ => []
def Pat.binderZip : Pat → Pat → BStack
  | .mk _ bs₁ e₁, .mk _ bs₂ e₂ => clausePairs bs₁ bs₂ ++ e₁.binderZip e₂
end

/-- A name fresh for the transition at `Θ`, `S`, `M`, `whole` (def:fresh-dynamic),
by its sort. -/
def FreshNameDyn (FD : List FunDecl) (Θ : Theta) (S : Store) (M : MEnv) (whole : Expr) : SName → Prop
  | .atom a => FreshAtomDyn FD M whole a
  | .region R => FreshRegionDyn FD Θ S M whole R
  | .var x => FreshVarDyn FD whole x

/-- Renamed binders that bore different names bear different new names
(def:value-subst: renamed binders that bore different names of one sort receive
different fresh names; binders that bore the same name may receive the same
fresh name or different ones). `SName` carries the sort, so binders of
different sorts never compare equal. -/
def RenamedApart (Z : BStack) : Prop :=
  ∀ p ∈ Z, ∀ q ∈ Z, p.1 ≠ p.2 → q.1 ≠ q.2 → p.1 ≠ q.1 → p.2 ≠ q.2

/-- `e'` is a result of `e[v⃗/x⃗]` (def:value-subst) at a transition whose fresh
names are `Fresh`: a capture-avoiding instance of `e` under `x⃗ ↦ v⃗` in which
every binder whose name changed bears a name occurring nowhere in `e` and fresh
for the transition, renamed binders occur only where some binder of `e`
clashes, and two renamed binders that bore different names bear different new
names (`RenamedApart`). The last clause does not follow from the instance
condition: renaming two binders that bind no occurrence to one name preserves
every binding. Where no binder clashes, the only result is the plain
replacement (`isResult_noClash_iff`). -/
def IsResult (Fresh : SName → Prop) (xs : List Var) (vs : List Val) (e e' : Expr) : Prop :=
  CaInst [] (vecSubst xs vs) e e' ∧
    (∀ p ∈ e.binderZip e', p.1 ≠ p.2 → Clash vs e ∧ p.2 ∉ e.names ∧ Fresh p.2) ∧
    RenamedApart (e.binderZip e')

end SoCal

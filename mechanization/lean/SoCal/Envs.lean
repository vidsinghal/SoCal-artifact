/-
Section "Region Typing and Static Environments": gr:writelog,
def:region-typing-environment, def:region-typing-environment-order,
gr:environments-core, gr:environments-regiontyped, gr:environments-ap,
gr:environments-menv, def:aenv-core (reading `A` and the five operations
writing it).

Representation (CORRESPONDENCE.md, "Representation choices"). Finite maps are partial
functions `k → Option v` and finite sets are predicates `Set Loc`; finiteness
and the other sort conditions of the grammar (the cursor typing and distinct
atoms of `M`, the domain of an allocation family) are separate predicates,
asked where a statement is about objects of that sort. An allocation family
`F : paths(τ_R) → Atom` is `Path → Option Atom` defined exactly on
`paths(τ_R)`, so that two families are equal exactly when the document's are.
-/
import SoCal.Syntax

namespace SoCal

/-! ### The write log (gr:writelog) -/

/-- A write event `ρ[i] ↦ K`: an address and the constructor tag written there. -/
abbrev Event := Addr × Con

/-- Stores `S ::= ε | S · w`: the events in the order they occur (event `n` is
`S[n]`; `S · (a, K)` is `S ++ [(a, K)]`). -/
abbrev Store := List Event

/-- `addrs(S)`: the addresses `S` already holds. -/
def Store.addrs (S : Store) : Set Addr := {a | ∃ K, (a, K) ∈ S}

/-- `S : WriteLog(W)` (gr:writelog): every event names an address at a
position in `W` (condition 1), and no address occurs in two events of `S`
(condition 2). -/
def WriteLog (W : Set Pos) (S : Store) : Prop :=
  (∀ e ∈ S, e.1.pos ∈ W) ∧ (S.map Prod.fst).Nodup

/-- Condition 2 of the write-log judgment alone: no address is written twice. -/
def WriteOnce (S : Store) : Prop := (S.map Prod.fst).Nodup

instance (S : Store) : Decidable (WriteOnce S) := inferInstanceAs (Decidable (S.map Prod.fst).Nodup)

/-! ### Region typing environments (def:region-typing-environment) -/

/-- `Θ = {R₁ ↦ τ₁, …}`: a finite partial function from regions to types. -/
abbrev Theta := Region → Option Ty

/-- The finiteness the grammar asks of `Θ`. -/
def Theta.Finite (Θ : Theta) : Prop := {R | (Θ R).isSome}.Finite

/-- `Θ ⊑ Θ'` (def:region-typing-environment-order): `Θ'` agrees with `Θ`
wherever `Θ` is defined. -/
def Theta.Ext (Θ Θ' : Theta) : Prop := ∀ R τ, Θ R = some τ → Θ' R = some τ

/-! ### The static environments (gr:environments-core, -regiontyped, -ap) -/

/-- `Γ = {x₁ ↦ τ̂₁, …}`: the variable environment. -/
abbrev TEnv := Var → Option LTy

/-- `Σ`, `N`, `U`: finite sets of locations. -/
abbrev LocSet := Set Loc

/-- `C = {L₁^{ρ₁} ↦ le₁, …}`: the location-constraint environment. -/
abbrev CEnv := Loc → Option LocExpr

/-- Allocation states `ap ::= φ | F` (gr:environments-ap). A family is
represented as `Path → Option Atom`, defined exactly on `paths(τ_R)`
(`AEnv.WF`). -/
inductive AState where
  | unstarted
  | started (F : Path → Option Atom)

/-- `A = {R₁ ↦ ap₁, …}`: the allocation environment. -/
abbrev AEnv := Region → Option AState

/-- `M = {L₁^{ρ₁} ↦ c₁, …}`: the location map (gr:environments-menv). -/
abbrev MEnv := Loc → Option Cursor

/-- Finiteness of a partial map's domain, and of a set. -/
def MapFinite {α β : Type} (m : α → Option β) : Prop := {a | (m a).isSome}.Finite

variable (DD : Decls) (Θ : Theta)

/-- `τ_R`: the type `Θ` fixes for `R`, where `R ∈ dom Θ`. -/
def tyOf (R : Region) : Option Ty := Θ R

/-- `π ∈ paths(R)`, i.e. `π ∈ paths(τ_R)` at `Θ`. -/
def RegPath (R : Region) (π : Path) : Prop := ∃ τ, Θ R = some τ ∧ PathOf DD τ π

/-- An allocation environment of its sort (sem-allocation-state-conventions):
every family stands at a region of `dom Θ` and is total on `paths(τ_R)`, and
undefined elsewhere (the canonical representation). The grammar
(gr:environments-ap) lets a family be a partial map; totality is this separate
condition. -/
def AEnv.WF (A : AEnv) : Prop :=
  ∀ R F, A R = some (.started F) → ∃ τ, Θ R = some τ ∧ ∀ π, (F π).isSome ↔ PathOf DD τ π

/-- The sort condition on a location map (gr:environments-menv): finite; each
`c_i ∈ LayoutCursor(typeAt(τ_{R_i}, π_i))` at `ρ_i = R_i.π_i`; and the keys'
atoms pairwise distinct. -/
def MEnv.WF (M : MEnv) : Prop :=
  MapFinite M ∧
  (∀ l c, M l = some c →
    ∃ τR τ, Θ l.pos.region = some τR ∧ TypeAt DD τR l.pos.path τ ∧ IsCursor DD τ c) ∧
  (∀ l₁ l₂, (M l₁).isSome → (M l₂).isSome → l₁.atom = l₂.atom → l₁ = l₂)

/-! ### Reading `A` (def:aenv-core) -/

/-- An observation of `A` at a position: `φ`, or a location. -/
inductive Obs where
  | phi
  | loc (l : Loc)
deriving DecidableEq

/-- `A(R.π) = o` (def:aenv-core), defined for `R ∈ dom A` and
`π ∈ paths(τ_R)`: `φ` if `A(R) = φ`, and `F(π)^{R.π}` if `A(R) = F`. As a
premise, the equation asserts definedness, which the relation builds in. -/
def AObs (A : AEnv) (ρ : Pos) (o : Obs) : Prop :=
  RegPath DD Θ ρ.region ρ.path ∧
    ((A ρ.region = some .unstarted ∧ o = .phi) ∨
     (∃ F L, A ρ.region = some (.started F) ∧ F ρ.path = some L ∧ o = .loc ⟨L, ρ⟩))

/-- `regions(A) = dom A`. -/
def AEnv.regions (A : AEnv) : Set Region := {R | (A R).isSome}

/-- `positions(A) = {R.π | R ∈ regions(A), π ∈ paths(τ_R)}`. -/
def AEnv.positions (A : AEnv) : Set Pos :=
  {ρ | (A ρ.region).isSome ∧ RegPath DD Θ ρ.region ρ.path}

/-! ### The five operations writing `A` (def:aenv-core) -/

/-- 1. Region insertion `A[R ↦ φ]` (used at `R ∉ regions(A)`). -/
def AEnv.insertUnstarted (A : AEnv) (R : Region) : AEnv := Function.update A R (some .unstarted)

/-- 2. Region removal `A ∖ R`. -/
def AEnv.remove (A : AEnv) (R : Region) : AEnv := Function.update A R none

open Classical in
/-- The constant family `F_L`, `F_L(π) = L` at every `π ∈ paths(τ_R)`. -/
noncomputable def constFam (R : Region) (L : Atom) : Path → Option Atom :=
  fun π => if RegPath DD Θ R π then some L else none

/-- 3. Start `A[R ↦ F_L]`. -/
noncomputable def AEnv.start (A : AEnv) (R : Region) (L : Atom) : AEnv :=
  Function.update A R (some (.started (constFam DD Θ R L)))

/-- 4. Point update `F[π ↦ L]` of a family (undefined at `φ`: it acts on
families only). -/
def famUpdate (F : Path → Option Atom) (π : Path) (L : Atom) : Path → Option Atom :=
  Function.update F π (some L)

/-- The descendant set `desc_R(π) = {π.π_c | π_c ∈ paths(typeAt(τ_R, π))}`. -/
def InDesc (R : Region) (π π' : Path) : Prop :=
  ∃ τR τp πc, Θ R = some τR ∧ TypeAt DD τR π τp ∧ PathOf DD τp πc ∧ π' = π ++ πc

open Classical in
/-- 5. Descendant-set update `F[desc_R(π) ↦ L]` of a family: `L` on
`desc_R(π)`, `F` elsewhere (undefined at `φ`). -/
noncomputable def famDescUpdate (F : Path → Option Atom) (R : Region) (π : Path) (L : Atom) :
    Path → Option Atom :=
  fun π' => if InDesc DD Θ R π π' then some L else F π'

/-- `A[R ↦ ap]`, the map update the rules write their new allocation states
with. -/
def AEnv.set (A : AEnv) (R : Region) (ap : AState) : AEnv := Function.update A R (some ap)

end SoCal

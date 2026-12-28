/-
The statement shapes of the example claims.

Each claim of a canonical example (`mechanization/examples/programs/<ID>.claims.json`, format in
`mechanization/examples/programs/FORMAT.md`) has a kind; for each kind this module gives one
proposition about a program `P` (or a runtime configuration), its bootstrap `b` and the claim's
expected data. The generated module `SoCal.Examples.Programs.Claims` checks every linked Lean
theorem against the shape of its claim, applied to the generated program and the claims file's
data: a theorem about another program, another result or another store fails there.

- `Admission P b`: `P` is admitted at `b`.
- `UntypableEvery P`: rejection, for every bootstrap: no T-Program derivation.
- `UntypableUnlessType P τ`: rejection at every bootstrap whose type is not `τ`; nothing is said at a
  bootstrap of type `τ`. `UntypableEvery.unlessType` gives it from `UntypableEvery`, and
  `UntypableUnlessType.at` specializes it to one bootstrap of another type.
- `UntypableAt P b`: rejection at the one bootstrap `b`: no T-Program derivation there; nothing is said
  about other bootstraps (`UntypableEvery.at` gives it from `UntypableEvery`, not conversely).
- `IllFormedDatatypes dd`: the datatype declarations `dd` are not well formed (`¬ WfDecl dd`, `⊢data`
  fails); about the declarations alone, with no bootstrap and no program. For a program whose
  declarations are `dd`, `IllFormedDatatypes.untypableEvery` gives `UntypableEvery`, not conversely.
- `NotSinglyBound P b`: def:singlybound fails at `b`; nothing is said about the other admission conditions.
- `NotSinglyBoundOnly P b`, `UndeclaredOnly P b`: rejection at `b` by `SinglyBound`, respectively
  `DeclaredAnnotations`, alone: it fails, and the other three conditions of `Admitted` hold (as
  `InconsistentOnly` for `ConsistentAnnotations`). A bare failed condition does not give these.
- `InconsistentOnly P b`: rejection at `b` by `ConsistentAnnotations` alone: it fails, and the other
  three conditions of `Admitted` (declared annotations, def:singlybound, a T-Program derivation) hold.
- `IllFormedConfig dd fd b S M e`: rejection of a runtime configuration, not of a program: for every
  `Θ` and every result type `τ`, `¬ CfgWF dd fd Θ b S M e τ` (def:cfgwf), with the declarations,
  functions, bootstrap data, store, location map and term fixed. `IllFormedConfig.at` specializes it
  to one `Θ` and `τ`.
- `Run P b evs`: from the initial configuration (the zero cursor of `τ_b` at `L_b^{R_b}`), the
  program reaches `locval(L_b^{R_b})`, and the final store's events at `R_b` are `evs` in write
  order; the number of steps is not stated.
- `RunSteps P b n evs`: the same, in exactly `n` steps.
- `ReadBack P b v`: some run reaches `locval(L_b^{R_b})` and the traversal of `τ_b` from the zero
  cursor at `R_b.ε` in its final store reads `v`.
- `Exec P b evs v`, `ExecSteps P b n evs v`: one execution with its result: a run (in exactly `n` steps
  for `ExecSteps`) to `locval(L_b^{R_b})` whose final store has the events `evs` at `R_b` and reads `v`,
  both of that one final configuration. `Run`/`RunSteps` and `ReadBack` each choose their own final
  configuration, so a pair of them does not say this; they are for standalone facts.
- `ExecStepsStore P b n len evs v`: `ExecSteps` with two facts about the whole final store of that
  same configuration: it has `len` events, and no address is written twice (`WriteOnce`).
- `TypeSafety P b`: `thm_type_safety`'s conclusion from the initial configuration.

`#claim_evidence M d` checks that `d` is the exact full name of a declaration of module `M` (no
namespace resolution), so a misspelled, unqualified or wrongly attributed link fails the build.
-/
import SoCal.Examples.Exec.Harness

namespace SoCal.Examples.Claim

open SoCal SoCal.Exec SoCal.Examples

/-- Admission: `P` is admitted at `b`. -/
def Admission (P : Program) (b : Boot) : Prop := Admitted P b

/-- Rejection at every bootstrap: `P` has no T-Program derivation at any `b`. -/
def UntypableEvery (P : Program) : Prop := ∀ b : Boot, ¬ Typable P b

/-- Rejection at the bootstrap `b`: `P` has no T-Program derivation at `b`. -/
def UntypableAt (P : Program) (b : Boot) : Prop := ¬ Typable P b

/-- Rejection at every bootstrap whose type is not `τ`. -/
def UntypableUnlessType (P : Program) (τ : Ty) : Prop := ∀ b : Boot, b.τ ≠ τ → ¬ Typable P b

theorem UntypableEvery.unlessType {P : Program} (h : UntypableEvery P) (τ : Ty) : UntypableUnlessType P τ :=
  fun b _ => h b

/-- A conditional rejection at one bootstrap of another type. -/
theorem UntypableUnlessType.at {P : Program} {τ : Ty} (h : UntypableUnlessType P τ) {b : Boot}
    (hb : b.τ ≠ τ) : UntypableAt P b := h b hb

/-- A rejection at every bootstrap is a rejection at each one. -/
theorem UntypableEvery.at {P : Program} (h : UntypableEvery P) (b : Boot) : UntypableAt P b := h b

/-- Rejection of datatype declarations: `⊢data` fails for `dd`. -/
def IllFormedDatatypes (dd : Decls) : Prop := ¬ WfDecl dd

/-- Ill-formed declarations reject every program that declares them, at every bootstrap (T-Program's
premise `⊢data dd⃗`). -/
theorem IllFormedDatatypes.untypableEvery {P : Program} (h : IllFormedDatatypes P.decls) :
    UntypableEvery P := fun _ ht => h ht.wfDecl

/-- def:singlybound fails for `P` at `b`. -/
def NotSinglyBound (P : Program) (b : Boot) : Prop := ¬ SinglyBound P.main P.funs b.L b.R

/-- Rejection at `b` by `SinglyBound` alone: it fails, and the other three conditions of `Admitted`
hold. -/
def NotSinglyBoundOnly (P : Program) (b : Boot) : Prop :=
  ¬ SinglyBound P.main P.funs b.L b.R ∧ ConsistentAnnotations P b ∧ DeclaredAnnotations P b ∧ Typable P b

/-- Rejection at `b` by `DeclaredAnnotations` alone: it fails, and the other three conditions of
`Admitted` hold. -/
def UndeclaredOnly (P : Program) (b : Boot) : Prop :=
  ¬ DeclaredAnnotations P b ∧ ConsistentAnnotations P b ∧ SinglyBound P.main P.funs b.L b.R ∧ Typable P b

theorem NotSinglyBoundOnly.not_admitted {P : Program} {b : Boot} (h : NotSinglyBoundOnly P b) :
    ¬ Admitted P b := fun h' => h.1 h'.2.2.1

theorem UndeclaredOnly.not_admitted {P : Program} {b : Boot} (h : UndeclaredOnly P b) :
    ¬ Admitted P b := fun h' => h.1 h'.2.1

/-- Rejection at `b` by consistent annotations alone: `ConsistentAnnotations` fails, and the other three
conditions of `Admitted` hold. -/
def InconsistentOnly (P : Program) (b : Boot) : Prop :=
  ¬ ConsistentAnnotations P b ∧ DeclaredAnnotations P b ∧ SinglyBound P.main P.funs b.L b.R ∧ Typable P b

/-- Rejection of a runtime configuration: no `Θ` and no result type `τ` make `⟨Θ; S; M; e⟩` well
formed (def:cfgwf) over the declarations `dd`, the functions `fd` and the bootstrap data `b`. -/
def IllFormedConfig (dd : Decls) (fd : List FunDecl) (b : Boot) (S : Store) (M : MEnv) (e : Expr) : Prop :=
  ∀ (Θ : Theta) (τ : Ty), ¬ CfgWF dd fd Θ b S M e τ

/-- The specialization to one world `Θ` and one result type `τ` (not conversely). -/
theorem IllFormedConfig.at {dd : Decls} {fd : List FunDecl} {b : Boot} {S : Store} {M : MEnv} {e : Expr}
    (h : IllFormedConfig dd fd b S M e) (Θ : Theta) (τ : Ty) : ¬ CfgWF dd fd Θ b S M e τ :=
  h Θ τ

/-- The events of a store at the bootstrap region, in write order. -/
def atBoot (b : Boot) (S : Store) : Store := S.filter (fun e => e.1.pos.region == b.R)

/-- A run to the result, steps not counted. -/
def Run (P : Program) (b : Boot) (evs : Store) : Prop :=
  ∃ c₀ : Cursor, IsZeroCursor P.decls b.τ c₀ ∧
    ∃ (Θf : Theta) (Sf : Store) (Mf : MEnv),
      MultiStep P.decls P.funs (programTheta P b) [] (initM b c₀) P.main Θf Sf Mf
        (.val (.locval (Loc.root b.L b.R))) ∧ atBoot b Sf = evs

/-- A run to the result in exactly `n` steps. -/
def RunSteps (P : Program) (b : Boot) (n : ℕ) (evs : Store) : Prop :=
  ∃ c₀ : Cursor, IsZeroCursor P.decls b.τ c₀ ∧
    ∃ (Θf : Theta) (Sf : Store) (Mf : MEnv),
      NSteps P.decls P.funs n (programTheta P b) [] (initM b c₀) P.main Θf Sf Mf
        (.val (.locval (Loc.root b.L b.R))) ∧ atBoot b Sf = evs

/-- The result read back from the final store of a run. -/
def ReadBack (P : Program) (b : Boot) (v : RVal) : Prop :=
  ∃ c₀ : Cursor, IsZeroCursor P.decls b.τ c₀ ∧
    ∃ (Θf : Theta) (Sf : Store) (Mf : MEnv),
      MultiStep P.decls P.funs (programTheta P b) [] (initM b c₀) P.main Θf Sf Mf
        (.val (.locval (Loc.root b.L b.R))) ∧
      ∃ (c' : Cursor) (D : VWF P.decls Sf ⟨b.R, []⟩ c₀ b.τ c'), D.value = v

/-- One execution and its result: a run to the result whose final store has the events `evs` at
`R_b`, and whose final store reads `v`; steps not counted. -/
def Exec (P : Program) (b : Boot) (evs : Store) (v : RVal) : Prop :=
  ∃ c₀ : Cursor, IsZeroCursor P.decls b.τ c₀ ∧
    ∃ (Θf : Theta) (Sf : Store) (Mf : MEnv),
      MultiStep P.decls P.funs (programTheta P b) [] (initM b c₀) P.main Θf Sf Mf
        (.val (.locval (Loc.root b.L b.R))) ∧ atBoot b Sf = evs ∧
      ∃ (c' : Cursor) (D : VWF P.decls Sf ⟨b.R, []⟩ c₀ b.τ c'), D.value = v

/-- `Exec` in exactly `n` steps. -/
def ExecSteps (P : Program) (b : Boot) (n : ℕ) (evs : Store) (v : RVal) : Prop :=
  ∃ c₀ : Cursor, IsZeroCursor P.decls b.τ c₀ ∧
    ∃ (Θf : Theta) (Sf : Store) (Mf : MEnv),
      NSteps P.decls P.funs n (programTheta P b) [] (initM b c₀) P.main Θf Sf Mf
        (.val (.locval (Loc.root b.L b.R))) ∧ atBoot b Sf = evs ∧
      ∃ (c' : Cursor) (D : VWF P.decls Sf ⟨b.R, []⟩ c₀ b.τ c'), D.value = v

/-- `ExecSteps` with the whole final store of that configuration: `len` events, no address written
twice. -/
def ExecStepsStore (P : Program) (b : Boot) (n len : ℕ) (evs : Store) (v : RVal) : Prop :=
  ∃ c₀ : Cursor, IsZeroCursor P.decls b.τ c₀ ∧
    ∃ (Θf : Theta) (Sf : Store) (Mf : MEnv),
      NSteps P.decls P.funs n (programTheta P b) [] (initM b c₀) P.main Θf Sf Mf
        (.val (.locval (Loc.root b.L b.R))) ∧ Sf.length = len ∧ atBoot b Sf = evs ∧ WriteOnce Sf ∧
      ∃ (c' : Cursor) (D : VWF P.decls Sf ⟨b.R, []⟩ c₀ b.τ c'), D.value = v

/-- An execution gives the run and the read-back (the converse fails: they may choose different final
configurations). -/
theorem Exec.run_readBack {P : Program} {b : Boot} {evs : Store} {v : RVal} (h : Exec P b evs v) :
    Run P b evs ∧ ReadBack P b v :=
  let ⟨c₀, hc₀, Θf, Sf, Mf, hm, he, c', D, hv⟩ := h
  ⟨⟨c₀, hc₀, Θf, Sf, Mf, hm, he⟩, ⟨c₀, hc₀, Θf, Sf, Mf, hm, c', D, hv⟩⟩

/-- A counted execution is an execution. -/
theorem ExecSteps.exec {P : Program} {b : Boot} {n : ℕ} {evs : Store} {v : RVal}
    (h : ExecSteps P b n evs v) : Exec P b evs v :=
  let ⟨c₀, hc₀, Θf, Sf, Mf, hN, he, c', D, hv⟩ := h
  ⟨c₀, hc₀, Θf, Sf, Mf, hN.multi, he, c', D, hv⟩

/-- Forgetting the whole-store facts. -/
theorem ExecStepsStore.execSteps {P : Program} {b : Boot} {n len : ℕ} {evs : Store} {v : RVal}
    (h : ExecStepsStore P b n len evs v) : ExecSteps P b n evs v :=
  let ⟨c₀, hc₀, Θf, Sf, Mf, hN, _, he, _, c', D, hv⟩ := h
  ⟨c₀, hc₀, Θf, Sf, Mf, hN, he, c', D, hv⟩

/-- `thm_type_safety`'s conclusion for `P` at `b`. -/
def TypeSafety (P : Program) (b : Boot) : Prop :=
  ∃ c₀ : Cursor, IsZeroCursor P.decls b.τ c₀ ∧
    ∃ τ : Ty, CfgWF P.decls P.funs (programTheta P b) b [] (initM b c₀) P.main τ ∧
      ∀ {Θk : Theta} {Sk : Store} {Mk : MEnv} {ek : Expr},
        MultiStep P.decls P.funs (programTheta P b) [] (initM b c₀) P.main Θk Sk Mk ek →
        Theta.Ext (programTheta P b) Θk ∧ CfgWF P.decls P.funs Θk b Sk Mk ek τ ∧
          (ek.IsVal ∨ ∃ (Θk₁ : Theta) (Sk₁ : Store) (Mk₁ : MEnv) (ek₁ : Expr),
            Theta.Ext Θk Θk₁ ∧ Nonempty (Step P.decls P.funs Θk Sk Mk ek Θk₁ Sk₁ Mk₁ ek₁))

/-- `TypeSafety` from admission and a zero cursor (`type_safety_of_admitted`). -/
theorem TypeSafety.of_admitted {P : Program} {b : Boot} (h : Admitted P b) {c₀ : Cursor}
    (hc₀ : IsZeroCursor P.decls b.τ c₀) : TypeSafety P b :=
  ⟨c₀, hc₀, type_safety_of_admitted h hc₀⟩

/-- A counted run is a run. -/
theorem RunSteps.run {P : Program} {b : Boot} {n : ℕ} {evs : Store} (h : RunSteps P b n evs) :
    Run P b evs :=
  let ⟨c₀, hc₀, Θf, Sf, Mf, hN, he⟩ := h
  ⟨c₀, hc₀, Θf, Sf, Mf, hN.multi, he⟩

open Lean Elab Command in
/-- `#claim_evidence M d`: `d` is the exact full name of a declaration of module `M`. -/
elab "#claim_evidence " m:ident d:ident : command => do
  let env ← getEnv
  let n := d.getId
  unless env.contains n do
    throwError m!"claim evidence: no declaration named exactly {n}"
  let some idx := env.getModuleIdxFor? n
    | throwError m!"claim evidence: {n} is not declared in an imported module"
  let some mod := env.header.moduleNames[idx.toNat]?
    | throwError m!"claim evidence: {n} has no module"
  unless mod == m.getId do
    throwError m!"claim evidence: {n} is declared in {mod}, the claims file says {m.getId}"

end SoCal.Examples.Claim

/-
What a checked example establishes, from checks the kernel evaluates:
- `Checked` bundles the source checks;
- `Checked.admitted` gives `Admitted P b`;
- `Checked.run_final` gives a run of exactly `k` steps from the initial configuration to a
  location value, with a checked property of the final store;
- `Checked.safe` is `thm_type_safety` for the program (`type_safety_of_admitted`): one
  datatype `τ` at which the initial configuration and every configuration reached from it
  are well formed, each a value or able to step;
- `Checked.result` specializes `run_final` to the final-store check `resultChk` (the
  store's size, its events at the bootstrap region, write-once, and a traversal whose value
  is the expected one, `reads_of_readOK`), and adds that the run's own final configuration
  is well formed.
-/
import SoCal.Examples.Exec.RunSound
import SoCal.Examples.Exec.Readback
import SoCal.Examples.Exec.Admission
import SoCal.Examples.CommonSafety

namespace SoCal.Exec

open SoCal SoCal.Examples

/-- The initial configuration `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩`, with `c₀` computed. -/
def cfg0 (P : Program) (b : Boot) (cd : ℕ) : Cfg :=
  ⟨brelList P b, [], [(Loc.root b.L b.R, zeroCur P.decls cd b.τ)], P.main⟩

/-- The zero cursor of `τ_b`, computed to depth `cd`. -/
def zc (P : Program) (b : Boot) (cd : ℕ) : Cursor := (zeroCur P.decls cd b.τ).toCursor

/-- The source checks of an example: consistency, declared annotations, binder
discipline, typability (at path depth `n`), a bound `fb` on the declarations' names,
and the zero cursor (at depth `cd`). -/
structure Checked (P : Program) (b : Boot) (n cd fb : ℕ) : Prop where
  cons : consistentB P b = true
  decl : DeclaredAnnotations P b
  sb : SinglyBound P.main P.funs b.L b.R
  ty : typableB n P b = true
  fdok : fdOK P.funs fb = true
  zero : isZeroB P.decls cd b.τ (zeroCur P.decls cd b.τ) = true

/-- The final configuration is `locval(lres)` and its store passes `chk`. -/
def finalOK (lres : Loc) (chk : Store → Bool) (c : Cfg) : Bool :=
  (match c.e with
   | .val (.locval l) => l == lres
   | _ => false) && chk c.S

/-- The traversal of a `τ` value at `ρ` from `c` reads `v`. -/
def readOK (DD : Decls) (S : Store) (cd : ℕ) (ρ : Pos) (c : FCur) (τ : Ty) (v : RVal) : Bool :=
  match readV DD S cd (S.length + 1) ρ c τ with
  | some (_, v') => RVal.beq v' v
  | none => false

theorem reads_of_readOK {DD : Decls} {S : Store} {cd : ℕ} {ρ : Pos} {c : FCur} {τ : Ty} {v : RVal}
    (h : readOK DD S cd ρ c τ v = true) :
    ∃ (c' : Cursor) (D : VWF DD S ρ c.toCursor τ c'), D.value = v := by
  unfold readOK at h
  split at h
  · rename_i c' v' hr
    obtain ⟨D, hD⟩ := readV_sound hr
    exact ⟨_, D, hD.trans (RVal.eq_of_beq h)⟩
  · simp at h

namespace Checked

variable {P : Program} {b : Boot} {n cd fb : ℕ}

theorem admitted (h : Checked P b n cd fb) : Admitted P b := admitted_of n h.cons h.decl h.sb h.ty

theorem zeroCursor (h : Checked P b n cd fb) : IsZeroCursor P.decls b.τ (zc P b cd) :=
  isZero_of_isZeroB _ _ _ _ h.zero

theorem theta_eq (h : Checked P b n cd fb) : programTheta P b = (cfg0 P b cd).Θ.i :=
  programTheta_eq (consistent_of_consistentB h.cons)

theorem initM_eq : initM b (zc P b cd) = (cfg0 P b cd).M.i := by
  simp only [initM, cfg0, zc, MEnvL.i_cons]; rfl

/-- The run: exactly `k` steps from the initial configuration to `locval(lres)`, whose
store passes `chk`. -/
theorem run_final (h : Checked P b n cd fb) {k : ℕ} {lres : Loc} {chk : Store → Bool}
    (hrun : (run P.decls P.funs fb cd k (cfg0 P b cd)).map (finalOK lres chk) = some true) :
    ∃ (Θf : Theta) (Sf : Store) (Mf : MEnv),
      NSteps P.decls P.funs k (programTheta P b) [] (initM b (zc P b cd)) P.main Θf Sf Mf
        (.val (.locval lres)) ∧ chk Sf = true := by
  obtain ⟨cF, hF, hok⟩ := Option.map_eq_some_iff.1 hrun
  have hN := run_sound h.fdok hF
  unfold finalOK at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨he, hS⟩ := hok
  have he' : cF.e = .val (.locval lres) := by
    split at he
    · rename_i l hl; rw [hl, (beq_iff_eq.1 he)]
    · simp at he
  refine ⟨cF.Θ.i, cF.S, cF.M.i, ?_, hS⟩
  rw [h.theta_eq, initM_eq, ← he']
  exact hN

instance (S : Store) : Decidable (WriteOnce S) := by unfold WriteOnce; exact inferInstance

/-- The final-store check of an example: `N` events, those at the bootstrap region
exactly `evs` (in write order), no address written twice, and the traversal of `τ_b`
from the zero cursor at `R_b.ε` reads `v`. -/
def resultChk (P : Program) (b : Boot) (cd N : ℕ) (evs : Store) (v : RVal) (S : Store) : Bool :=
  S.length == N && S.filter (fun e => e.1.pos.region == b.R) == evs && decide (WriteOnce S) &&
    readOK P.decls S cd ⟨b.R, []⟩ (zeroCur P.decls cd b.τ) b.τ v

/-- `thm_type_safety` for the example (`type_safety_of_admitted`): for one datatype `τ`,
the initial configuration is well formed at `τ`, and every configuration reached from it
extends `Θ_{P;b}`, is well formed at `τ`, and is a value or steps. -/
theorem safe (h : Checked P b n cd fb) :
    ∃ τ : Ty, CfgWF P.decls P.funs (programTheta P b) b [] (initM b (zc P b cd)) P.main τ ∧
      ∀ {Θk : Theta} {Sk : Store} {Mk : MEnv} {ek : Expr},
        MultiStep P.decls P.funs (programTheta P b) [] (initM b (zc P b cd)) P.main Θk Sk Mk ek →
        Theta.Ext (programTheta P b) Θk ∧ CfgWF P.decls P.funs Θk b Sk Mk ek τ ∧
          (ek.IsVal ∨ ∃ (Θk₁ : Theta) (Sk₁ : Store) (Mk₁ : MEnv) (ek₁ : Expr),
            Theta.Ext Θk Θk₁ ∧ Nonempty (Step P.decls P.funs Θk Sk Mk ek Θk₁ Sk₁ Mk₁ ek₁)) :=
  type_safety_of_admitted h.admitted h.zeroCursor

/-- The run of an example with its final-store check, and the well-formedness of its own
final configuration at some datatype `τ` (`safe` applied to the run gives it at `safe`'s
`τ`). -/
theorem result (h : Checked P b n cd fb) {k N : ℕ} {evs : Store} {v : RVal}
    (hrun : (run P.decls P.funs fb cd k (cfg0 P b cd)).map
      (finalOK (Loc.root b.L b.R) (resultChk P b cd N evs v)) = some true) :
    ∃ (Θf : Theta) (Sf : Store) (Mf : MEnv),
      NSteps P.decls P.funs k (programTheta P b) [] (initM b (zc P b cd)) P.main Θf Sf Mf
        (.val (.locval (Loc.root b.L b.R))) ∧
      Sf.length = N ∧ Sf.filter (fun e => e.1.pos.region == b.R) = evs ∧ WriteOnce Sf ∧
      (∃ (c' : Cursor) (D : VWF P.decls Sf ⟨b.R, []⟩ (zc P b cd) b.τ c'), D.value = v) ∧
      Theta.Ext (programTheta P b) Θf ∧
      ∃ τ : Ty, CfgWF P.decls P.funs Θf b Sf Mf (.val (.locval (Loc.root b.L b.R))) τ := by
  obtain ⟨Θf, Sf, Mf, hN, hchk⟩ := h.run_final hrun
  simp only [resultChk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hlen, hevs⟩, hwo⟩, hread⟩ := hchk
  obtain ⟨τ, -, hall⟩ := h.safe
  obtain ⟨hext, hwf, -⟩ := hall hN.multi
  exact ⟨Θf, Sf, Mf, hN, hlen, hevs, hwo, reads_of_readOK hread, hext, τ, hwf⟩

end Checked

end SoCal.Exec

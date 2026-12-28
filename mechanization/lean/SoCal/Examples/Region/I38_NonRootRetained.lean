/-
I38 (illegal source program, region-allocation extension): a non-root
consumable location retained in a temporary region.

Listings: generated on its page from `mechanization/examples/programs/I38.PBad.program.json` and
`I38.PDrop.program.json`, one per variant (atoms `L, L7` = `aL, aL7`; regions `R, R3` = `rR, rR3`;
variables `p, bx` = `vp, vbx`; datatypes as L26). The program data `eNil`, `bodyBad`, `mainBad`, `PBad`
and `bodyDrop`, `PDrop` are generated into `SoCal.Examples.Programs.I38_PBad` and `I38_PDrop`, in this
namespace, with L26's `decls` and `b` (each checked equal to the program file's by `rfl` there).

Classification: rejected by typing, by T-LetRegion's roots premise alone. The
field location `L7^{R3.(MkBox,1)}` is written by `MkP`, but the root is written
with `Nil`, so no `MkBox` consumes the field: the body's output `U''` keeps
`L7^{R3.(MkBox,1)}`, a non-root location of `R3`. Proved:
- `bad_only_roots`: every other premise of T-LetRegion holds: `R3 ∉ dom Θ_{P;b}`
  (`hdom`), freshness (`hfresh`), the body premise (a derivation with outputs
  `N'' = ∅`, `U'' = {L7^{R3.(MkBox,1)}, L7^{R3}, L^R}`), `R3 ≠ R` (`hne`), and no
  pending location at `R3` (`hNR`); and the roots premise's instance at
  `L7^{R3.(MkBox,1)}` is false (`hUR`).
- `bad_masked`: without the roots premise, masking would have given the
  conclusion `U = {L^R}` (all roots), hiding the non-root member statically.
- `bad_rejected : ¬ Typable PBad b`: the proof inverts T-Program,
  T-LetRegion, T-LetLoc-Start, the two T-Lets and the three
  T-DataConstructors, and contradicts only `hUR`.
- `drop_rejected : ¬ Typable PDrop b`: deleting the root write outright is
  rejected earlier, by T-LetLoc-Start's `L7^{R3} ∉ N''` (`hN''`).
-/
import SoCal.Examples.Region.L26_FactoredTempRegion
import SoCal.Examples.Programs.I38_PBad
import SoCal.Examples.Programs.I38_PDrop

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SoCal.Examples.Illegal.I38

open SoCal SoCal.Examples.Legal.L26
open SoCal.Examples.Region (rR rR3 aL aL7 vp vy)

local macro "wsimp" : tactic => `(tactic| simp [ρ3, l7, lF, lR, kB1, Pos.child, Pos.extend, Loc.root,
  rootFamily, bootA, constFam, famDescUpdate, famUpdate, AEnv.set, AEnv.start, AEnv.insertUnstarted,
  Function.update_apply, InFieldLinks, LocExpr.IsAdvField, aL, aL7, aL8, rR, rR3, kMkBox, kMkP,
  kMkU, kNil, Loc.mk.injEq, Pos.mk.injEq, AObs, C0, A0, N0, Key.mk.injEq,
  AtomFreshEnvs, RegionFreshEnvs, TEnv.atoms, TEnv.regions, LocSet.atoms, LocSet.regions, CEnv.atoms,
  CEnv.regions, AEnv.regionsOcc, locAtoms, locRegions, LocExpr.locs, LocExpr.bareRegions,
  regPathI_iff, regPathE_iff, inDescI_iff, pathOf_iff, typeAt_iff])

/-- The body's output `U`: the unconsumed field location, the root, and `L^R`. -/
def Ubad : LocSet := {lF, l7, lR}

theorem body_bad_typed : ∃ A'', Nonempty (HasType decls [] ΘI
    ⟨fun _ => none, ∅, C0, A0.insertUnstarted rR3, N0, ∅, A'', ∅, Ubad, bodyBad, ⟨tU, lR⟩⟩) := by
  refine ⟨_, ⟨castOut rfl ?hN ?hU
    (HasType.tStart _ _ _ _ _ _ _ _ _ aL7 rR3 tBox _ _ (by wsimp) ΘI_R3 ?f7 ?hN7 (by wsimp)
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vp tP lF _ _ _
        -- MkP at L7^{R3.(MkBox,1)}
        (HasType.tData _ _ _ _ _ _ kMkP aL7 (ρ3.child kB1) [] tP tBox [] (fun _ => aL7)
          (fun _ => aL7) (constFam decls ΘI rR3 aL7)
          inC_MkP ΘI_R3 typeAt_B1 rfl rfl
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun h => absurd h (by simp))
          (fun k h1 h2 => absurd h2 (by simp; omega))
          (by wsimp) (by wsimp)
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun π' h hne => by
            rcases (pathOf_iff _ _).1 h with h | ⟨h, -⟩
            · exact absurd h hne
            · exact absurd h (by decide))
          ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun t ht => absurd ht (by simp))
          (by wsimp)
          (fun j => absurd j.2 (by simp))
          (fun t => absurd t.2 (by simp)))
        (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vy tBox l7 _ _ _
          -- Nil at L7^{R3}
          (HasType.tData _ _ _ _ _ _ kNil aL7 ρ3 [] tBox tBox [] (fun _ => aL7) (fun _ => aL7) _
            inC_Nil ΘI_R3 (.nil _) rfl rfl
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun h => absurd h (by simp))
            (fun k h1 h2 => absurd h2 (by simp; omega))
            (by wsimp) (by wsimp)
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun π' h hne Lx hLx => by
              rcases (pathOf_iff _ _).1 h with h | ⟨-, rfl⟩
              · exact absurd h hne
              · exfalso; revert hLx; wsimp)
            ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun t ht => absurd ht (by simp))
            (Function.update_self _ _ _)
            (fun j => absurd j.2 (by simp))
            (fun t => absurd t.2 (by simp)))
          -- MkU at L^R
          (HasType.tData _ _ _ _ _ _ kMkU aL ⟨rR, []⟩ [] tU tU [] (fun _ => aL) (fun _ => aL)
            (constFam decls ΘE rR aL)
            inC_MkU ΘI_R (.nil _) rfl rfl
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun h => absurd h (by simp))
            (fun k h1 h2 => absurd h2 (by simp; omega))
            (by wsimp) (by wsimp)
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun π' h hne => by
              rcases (pathOf_iff _ _).1 h with h | ⟨h, -⟩
              · exact absurd h hne
              · exact absurd h (by decide))
            ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun t ht => absurd ht (by simp))
            (by wsimp)
            (fun j => absurd j.2 (by simp))
            (fun t => absurd t.2 (by simp))))))⟩⟩
  case f7 =>
    refine ⟨?_, ?_, ?_, (atomsIn_ins atomsIn_bootA).notin (by simp [aL, aL7]), ?_, ?_⟩ <;> wsimp
    rintro ⟨⟨a⟩, _⟩ h1; simp_all
  case hN7 => wsimp
  case hN =>
    ext ⟨⟨a⟩, ⟨⟨r⟩, p⟩⟩; wsimp
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩) h2 - h4 - h6
    · exact absurd rfl (h6 rfl rfl)
    · exact absurd rfl (h4 rfl rfl)
    · exact absurd rfl (h2 rfl rfl)
  case hU =>
    ext ⟨⟨a⟩, ⟨⟨r⟩, p⟩⟩
    simp only [Ubad, Set.mem_insert_iff, Set.mem_singleton_iff]
    wsimp
    tauto


/-- `PBad` meets every premise of T-LetRegion except the roots
premise: `R3 ∉ dom Θ_{P;b}`, freshness, the body premise (with outputs `N'' = ∅`,
`U'' = {L7^{R3.(MkBox,1)}, L7^{R3}, L^R}`), `R3 ≠ R`, and no pending member at
`R3`; the roots premise fails at `L7^{R3.(MkBox,1)}`. Were the roots premise
deleted, masking would still give the conclusion `U = {L^R}`, all roots
(`bad_masked` proves the masked set equality), so T-Program's root condition would
not catch the retained non-root location (reasoned by hand, not proved here). -/
theorem bad_only_roots :
    ΘE rR3 = none ∧ RegionFreshEnvs rR3 (fun _ => none) ∅ C0 A0 N0 ∅ ∧
    (∃ A'', Nonempty (HasType decls [] ΘI
      ⟨fun _ => none, ∅, C0, A0.insertUnstarted rR3, N0, ∅, A'', ∅, Ubad, bodyBad, ⟨tU, lR⟩⟩)) ∧
    rR3 ≠ lR.pos.region ∧ (∀ l ∈ (∅ : LocSet), l.pos.region ≠ rR3) ∧
    lF ∈ Ubad ∧ lF.pos.region = rR3 ∧ lF.pos.path ≠ [] :=
  ⟨ΘE_R3, fresh_R3, body_bad_typed, by decide, fun l hl => by simp at hl,
    by simp [Ubad], rfl, by simp [lF, ρ3, Pos.child]⟩

theorem bad_masked : {l | l ∈ Ubad ∧ l.pos.region ≠ rR3} = {lR} := by
  ext l
  simp only [Ubad, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, h⟩
    · exact absurd rfl h
    · exact absurd rfl h
    · rfl
  · rintro rfl; exact ⟨.inr (.inr rfl), by decide⟩

/-- `PBad` is rejected, and the failing premise is T-LetRegion's roots premise:
the proof descends T-Program, T-LetRegion, T-LetLoc-Start, the two T-Lets and
the three T-DataConstructors, finds `L7^{R3.(MkBox,1)}` in the body's output
`U''` (neither `Nil` nor `MkU` consumes it), and contradicts the roots premise
`hUR` there. No other premise is used. -/
theorem bad_rejected : ¬ Typable PBad b := by
  rintro ⟨A', N', U', t, ⟨D⟩⟩
  cases D with
  | tProg τR hwf hfuns hn hl hR D hd hr =>
  unfold bootJudg at D
  cases D with
  | tRegion _ _ _ _ _ _ _ _ _ _ _ _ _ hdom hfresh D hne hNR hUR =>
  cases D with
  | tStart _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hτ hfresh' hN'' hres D =>
  cases D with
  | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ =>
  cases D₂ with
  | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₃ D₄ =>
  cases D₁ with
  | tData _ _ _ _ _ _ _ _ _ _ τ₁ _ τs₁ _ _ _ hK₁ =>
  cases D₃ with
  | tData _ _ _ _ _ _ _ _ _ _ τ₃ _ τs₃ _ _ _ hK₃ =>
  cases D₄ with
  | tData _ _ _ _ _ _ _ _ _ _ τ₄ _ τs₄ _ _ _ hK₄ =>
  have e₁ : τs₁ = [] := by
    rcases (inCtors_iff _ _ _).1 hK₁ with h | h | h | h <;>
      first | exact h.2.2 | exact absurd h.2.1 (by decide)
  have e₃ : τs₃ = [] := by
    rcases (inCtors_iff _ _ _).1 hK₃ with h | h | h | h <;>
      first | exact h.2.2 | exact absurd h.2.1 (by decide)
  subst e₁ e₃
  -- `L7^{R3.(MkBox,1)}` is in the body's output `U''`, at `R3`, and is not a root.
  have hmem := hUR ⟨aL7, ρ3.child kB1⟩
  simp [ρ3, Pos.child, kB1, lR, Loc.root, aL, aL7, rR, rR3] at hmem

/-! ### `PDrop`: the variant with the `MkBox` write removed -/

/-- Removing the `MkBox` write outright is rejected BEFORE the roots premise is
reached: the root `L7^{R3}` stays pending, and T-LetLoc-Start's premise
`L7^{R3} ∉ N''` fails (`hN''` is the premise contradicted). (No premise of
T-LetRegion is used: once `hN''` fails there is no body derivation for them.) This is why
`PBad` writes the root with another constructor. -/
theorem drop_rejected : ¬ Typable PDrop b := by
  rintro ⟨A', N', U', t, ⟨D⟩⟩
  cases D with
  | tProg τR hwf hfuns hn hl hR D hd hr =>
  unfold bootJudg at D
  cases D with
  | tRegion _ _ _ _ _ _ _ _ _ _ _ _ _ hdom hfresh D hne hNR hUR =>
  cases D with
  | tStart _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hτ hfresh' hN'' hres D =>
  cases D with
  | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ =>
  cases D₁ with
  | tData _ _ _ _ _ _ _ _ _ _ τ₁ _ τs₁ _ _ _ hK₁ =>
  cases D₂ with
  | tData _ _ _ _ _ _ _ _ _ _ τ₄ _ τs₄ _ _ _ hK₄ =>
  have e₁ : τs₁ = [] := by
    rcases (inCtors_iff _ _ _).1 hK₁ with h | h | h | h <;>
      first | exact h.2.2 | exact absurd h.2.1 (by decide)
  have e₄ : τs₄ = [] := by
    rcases (inCtors_iff _ _ _).1 hK₄ with h | h | h | h <;>
      first | exact h.2.2 | exact absurd h.2.1 (by decide)
  subst e₁ e₄
  apply hN''
  simp [ρ3, Pos.child, kB1, lR, lF, Loc.root, aL, aL7, rR, rR3, rootFamily, RegPath]
  exact .inr (.nil _)

end SoCal.Examples.Illegal.I38

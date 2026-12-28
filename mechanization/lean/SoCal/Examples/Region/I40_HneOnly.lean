/-
I40 (a derivation, region-allocation extension): T-LetRegion's premise `R ≠ R'`
(`hne`) can be the only premise that fails.

The body is L26's, with its continuation after `MkBox` changed to return the
factored field `p : P@L7^{R3.(MkBox,1)}`, which lies in the local region `R3`.
At L26's letregion inputs every other premise of T-LetRegion holds: `Θ(R3)` is
undefined, the freshness premise holds, the body is derivable at `Θ[R3 ↦ Box]`,
no pending location at `R3` survives, and every consumable location at `R3` is a
root. The result location lies in `R3` (`hne_only`). So `hne` is not implied by
the other premises: without it, a factored field of a local region's value could
be returned out of the region's scope. The annotation (`Box`) and the result type
(`P`) differ, which the rule permits.

This is a statement about one T-LetRegion instance, not a rejection of a whole
program. As a whole program, the `let` annotation would also fail global binder
uniqueness, as in I12.
-/
import SoCal.Examples.Region.L26_FactoredTempRegion

-- Nested in L26's namespace, so that L26's own declarations (`decls`, `kMkU`, ...)
-- take precedence over the shared ones of `SoCal.Examples.Region`.
namespace SoCal.Examples.Legal.L26.I40

open SoCal SoCal.Examples.Region

set_option autoImplicit false
set_option linter.unusedSimpArgs false

local macro "wsimp" : tactic => `(tactic| simp [ρ3, l7, lF, lR, kB1, Pos.child, Pos.extend, Loc.root,
  rootFamily, bootA, constFam, famDescUpdate, famUpdate, AEnv.set, AEnv.start, AEnv.insertUnstarted,
  Function.update_apply, InFieldLinks, LocExpr.IsAdvField, aL, aL7, aL8, rR, rR3, kMkBox, kMkP,
  kMkU, kNil, Loc.mk.injEq, Pos.mk.injEq, AObs, C0, A0, N0, Key.mk.injEq,
  AtomFreshEnvs, RegionFreshEnvs, TEnv.atoms, TEnv.regions, LocSet.atoms, LocSet.regions, CEnv.atoms,
  CEnv.regions, AEnv.regionsOcc, locAtoms, locRegions, LocExpr.locs, LocExpr.bareRegions,
  regPathI_iff, regPathE_iff, inDescI_iff, pathOf_iff, typeAt_iff])

/-- `let bx : Box@L7^{R3} = MkBox L7^{R3} [p] in p`. -/
def eRet : Expr := .letE vy ⟨tBox, l7⟩ (.datacon kMkBox l7 [.var vp]) (.val (.var vp))

def bodyRet : Expr :=
  .letloc (Loc.root aL7 rR3) (.start rR3 tBox)
    (.letE vp ⟨tP, lF⟩ (.datacon kMkP lF [])
      (.letloc ⟨aL8, ρ3⟩ (.advField ⟨aL7, ρ3⟩ kMkBox 1 ⟨tP, ⟨aL7, ρ3.child ⟨kMkBox, 1⟩⟩⟩) eRet))

theorem body_ret :
    ∃ (A'' : AEnv) (N'' U'' : LocSet),
      Nonempty (HasType decls [] ΘI
        ⟨fun _ => none, ∅, C0, A0.insertUnstarted rR3, N0, ∅, A'', N'', U'', bodyRet, ⟨tP, lF⟩⟩) ∧
      (∀ l ∈ N'', l.pos.region ≠ rR3) ∧
      (∀ l ∈ U'', l.pos.region = rR3 → l.pos.path = []) := by
  refine ⟨_, _, _, ⟨
    (HasType.tStart _ _ _ _ _ _ _ _ _ aL7 rR3 tBox _ _ (by wsimp) ΘI_R3 ?f7 ?hN7 (by wsimp)
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vp tP lF _ _ _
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
        (HasType.tAdvField _ _ _ _ _ _ _ _ _ aL8 aL7 aL7 ρ3 kMkBox 1 tP _ _ _
          (by wsimp) (by wsimp) (by wsimp) (by wsimp) tof_B1
          ⟨le_rfl, rfl, fun _ => aL7, rfl, rfl, fun k h1 h2 => absurd h2 (by omega)⟩
          ?f8 ?hN8 (by wsimp) (Function.update_self _ _ _)
          (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vy tBox l7 _ _ _
            (HasType.tData _ _ _ _ _ _ kMkBox aL7 ρ3 [.var vp] tBox tBox [tP]
              (fun j => if j = 0 then aL7 else aL8) (fun _ => aL8) _
              inC_MkBox ΘI_R3 (.nil _) rfl rfl
              (fun j h1 h2 τj hτj => by
                have : j = 1 := by simp at h2; omega
                subst this; simp at hτj; subst hτj; wsimp)
              (fun h => absurd h (by simp))
              (fun k h1 h2 => absurd h2 (by simp; omega))
              (by wsimp) (by wsimp)
              (fun j h1 h2 => by
                have : j = 1 := by simp at h2; omega
                subst this; wsimp)
              (fun π' h hne Lx hLx => by
                rcases (pathOf_iff _ _).1 h with h | ⟨-, rfl⟩
                · exact absurd h hne
                · exfalso; revert hLx; wsimp)
              ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
              (fun j h1 h2 => by
                have : j = 1 := by simp at h2; omega
                subst this; wsimp)
              (fun t ht => absurd ht (by simp))
              (Function.update_self _ _ _)
              (fun j => match j with
                | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vp tP tBox lF (by simp) (by simp)
                    ΘI_R3 typeAt_B1)
              (fun t => absurd t.2 (by simp)))
            -- the continuation returns `p`, located in R3
            (HasType.tVar _ _ _ _ _ _ vp tP tBox lF (by simp [vp, vy]) (by simp) ΘI_R3 typeAt_B1)))))⟩,
    ?hNR, ?hUR⟩
  case f7 =>
    refine ⟨?_, ?_, ?_, (atomsIn_ins atomsIn_bootA).notin (by simp [aL, aL7]), ?_, ?_⟩ <;> wsimp
    rintro ⟨⟨a⟩, _⟩ h1; simp_all
  case hN7 => wsimp
  case f8 =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left 3
    · refine AtomsIn.notin (S := {aL, aL7}) ?_ (by simp [aL, aL7, aL8])
      exact atomsIn_fdu (atomsIn_start (atomsIn_ins (atomsIn_mono atomsIn_bootA (by simp)))
        (by simp)) (by simp [AEnv.start, ρ3, Pos.child]) (by simp)
    all_goals wsimp
    all_goals first
      | (intro x le h; split_ifs at h <;> (cases h; simp_all))
      | (rintro ⟨⟨a⟩, ⟨⟨r⟩, p⟩⟩ hx; simp at hx ⊢; rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)
  case hN8 => wsimp; exact ⟨1, le_rfl, le_rfl, by decide⟩
  case hNR =>
    rintro ⟨⟨a⟩, ⟨⟨r⟩, p⟩⟩ hl hr
    revert hl hr; wsimp
    rintro (⟨rfl, rfl, rfl⟩ | ⟨⟨(⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩), h2⟩, -⟩) h4 h5 hr
    · exact h5 1 le_rfl le_rfl (by simp) rfl rfl
    · exact absurd hr (by decide)
    · exact h4 rfl rfl rfl
    · exact h2 rfl rfl rfl
  case hUR =>
    rintro ⟨⟨a⟩, ⟨⟨r⟩, p⟩⟩ hl hr
    revert hl hr; wsimp
    rintro (⟨rfl, rfl, rfl⟩ | ⟨⟨rfl, rfl, rfl⟩, h⟩) -
    · rfl
    · exact absurd rfl (h 1 le_rfl le_rfl rfl rfl)

theorem hne_only :
    ΘE rR3 = none ∧ RegionFreshEnvs rR3 (fun _ => none) ∅ C0 A0 N0 ∅ ∧
    (∃ (A'' : AEnv) (N'' U'' : LocSet),
      Nonempty (HasType decls [] ΘI
        ⟨fun _ => none, ∅, C0, A0.insertUnstarted rR3, N0, ∅, A'', N'', U'', bodyRet, ⟨tP, lF⟩⟩) ∧
      (∀ l ∈ N'', l.pos.region ≠ rR3) ∧
      (∀ l ∈ U'', l.pos.region = rR3 → l.pos.path = [])) ∧
    lF.pos.region = rR3 :=
  ⟨ΘE_R3, fresh_R3, body_ret, rfl⟩

end SoCal.Examples.Legal.L26.I40

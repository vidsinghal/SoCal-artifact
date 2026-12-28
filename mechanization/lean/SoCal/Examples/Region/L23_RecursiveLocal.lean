/-
L23 (legal source program, region-allocation extension): a recursive function
allocating a local region on every call.

Purpose. L12's recursive `copy`, with a scratch region `R3 : U` opened at the
top of every call. Statically the body is typed once, at `Θ_{P;b}`; `R3` is
covered lexically. At run time each D-App freshens the body (every call gets
its own static binder name for `R3`), and each D-LetRegion allocates a
distinct runtime region: on the input `S Z` the two calls allocate two
distinct runtime regions. The main expression builds `S Z` in its own local
region `R2` and copies it to the bootstrap location. The fixed-environment judgment
(`SoCal.Legacy`) rejects the program: `legacy_untypable : ¬ Legacy.Typable P b`
and `legacy_rejected : ¬ Legacy.Admitted P b`
(`LegacyRejection.typable_fun_letregion`: `copy`'s body binds `R3`, not its
result region `R0`).

Listing: generated from `mechanization/examples/programs/L23.program.json` on its page (atoms `L, L0, L1, L2, L3, L5, L6, L7` = `aL, aL0, aL1, aL2, aL3, aL5, aL6, aL7`; regions `R, R0, R1, R2, R3` = `rR, rR0, rR1, rR2, rR3`; variables `copy, x, y, z, p, w, m` = `vcopy, vx, vy, vz, vp, vw, vm`; `vcopy` is Common's `vf`
by `vcopy_eq`). The program data is generated into `SoCal.Examples.Programs.L23`, with the symbols of
`Region.Common` used by name, except `w` and `copy`, generated locally.
(The input is `S Z`, so that the recursion runs twice.)

Classification: legal source program. Proved: `admitted : Admitted P b`; a
finite run (`run`, twenty-three steps) from `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` (`Θ_{P;b} = {R ↦ Nat, R0 ↦ Nat, R1 ↦ Nat}`) to `locval(L^R)`; the two calls'
runtime regions `Fa`, `Fb` are distinct new keys of the final `Θ`
(`calls_distinct_regions`); the final store and `Θ` (`final_store`,
`final_theta`); the traversal of `Nat` from the zero cursor at `R.ε` reads
`S` at `R.ε[0]` and `Z` at `R.ε[1]` (`result_reads`). Only this finite trace,
for this input, is proved: termination of `copy` in general is not claimed.

Type safety (`thm_type_safety`, through `TypableAt.initial` and
`TypableAt.final` of `Region.Common`, from `admitted`, the typing at the result
type `typableAt` and the zero cursor): `safe_initial`, the initial
configuration is well formed; `safe_final`, the configuration `run` reaches
extends `Θ_{P;b}`, is well formed, and is a value, hence final.
-/
import SoCal.Examples.Region.Common
import SoCal.Examples.Region.LegacyRejection
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L23

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SoCal.Examples.Legal.L23

open SoCal SoCal.Examples.Region

@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tNat := rfl



/-- The program file's function `copy` (`vcopy`, generated) is Common's `vf`, which the proofs use. -/
theorem vcopy_eq : vcopy = vf := rfl

/-- `copy`'s body (`vf` in the proofs) is `scratch`'s template. -/
theorem body_eq : body = scratch rR3 tU aL7 vp (.datacon kMkU (Loc.root aL7 rR3) []) caseE :=
  rfl

/-- The main expression's tail after the `advanceTags`, at region `r` and atoms `a5, a6`. -/
def mainTail (r : Region) (a5 a6 : Atom) : Expr :=
  .letE vw ⟨tNat, Loc.root a6 r⟩ (.datacon kZ (Loc.root a6 r) [])
    (.letE vm ⟨tNat, Loc.root a5 r⟩ (.datacon kS (Loc.root a5 r) [.var vw])
      (.app vf [Loc.root a5 r, Loc.root aL rR] [.var vm]))
/-- The main expression is `mainTail`'s template at its names. -/
theorem main_eq : main = .letregion rR2 tNat (.letloc (Loc.root aL5 rR2) (.start rR2 tNat)
    (.letloc (Loc.root aL6 rR2) (.advTags (Loc.root aL5 rR2) kS) (mainTail rR2 aL5 aL6))) :=
  rfl

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [fd] := rfl
@[simp] theorem P_main : P.main = main := rfl

/-- `{R ↦ Nat, R0 ↦ Nat, R1 ↦ Nat}`. -/
def Θc : Theta := Function.update (Function.update (Θb b) rR0 (some tNat)) rR1 (some tNat)
attribute [local simp] Θc

theorem theta_eq : programTheta P b = Θc := by
  have hc : ConsistentAnnotations P b := by
    intro R τ₁ τ₂ h₁ h₂
    simp [BRel, P, fd, schC] at h₁ h₂
    rcases h₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      rcases h₂ with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  funext R
  by_cases h0 : R = rR0
  · subst h0
    exact (Region.programTheta_of hc (R := rR0) (τ := tNat)
      (.inl ⟨fd, List.mem_singleton_self _, rfl, rfl⟩)).trans (by simp [Θb, rR0, rR1])
  · by_cases h1 : R = rR1
    · subst h1
      exact (Region.programTheta_of hc (R := rR1) (τ := tNat)
        (.inr (.inl ⟨fd, List.mem_singleton_self _, _, List.mem_singleton_self _, rfl, rfl⟩))).trans
        (by simp)
    · by_cases h2 : R = rR
      · subst h2
        exact (Region.programTheta_of hc (R := rR) (τ := tNat) (.inr (.inr ⟨rfl, rfl⟩))).trans
          (by simp [Θb, rR, rR0, rR1])
      · rw [programTheta_none (fun τ hτ => by
          simp [BRel, P, fd, schC] at hτ
          rcases hτ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · exact h0 (by rw [← h]; rfl)
          · exact h1 (by rw [← h]; rfl)
          · exact h2 h)]
        simp [Θb, h0, h1, h2]

theorem hfunC (FD : List FunDecl) (hFD : FD = [fd]) : FunctionLookup FD vf schC [vx] body := by
  subst hFD
  exact ⟨fd, List.mem_singleton_self _, rfl, rfl, rfl, rfl, fun _ h _ => List.mem_singleton.1 h⟩

theorem hconsC (locs : List Loc) (hl : locs.length = 2) :
    ∀ i κ (_hi : i < schC.quant.length) (_hκ : κ < schC.quant.length)
      (hi' : i < locs.length) (hκ' : κ < locs.length),
      schC.quant[i].2 = schC.quant[κ].2 → locs[i].pos = locs[κ].pos := by
  intro i κ hi hκ _ _ h
  simp [schC] at hi hκ
  rcases i with _ | _ | i <;> rcases κ with _ | _ | κ <;> simp_all [schC, rR0, rR1] <;> omega

/-! ### T-FunctionDef for `copy` -/

/-- The environments of the body after the scratch prefix, at `Θ' = Θc[R3 ↦ U]`. -/
abbrev Θ' : Theta := Function.update Θc rR3 (some tU)
abbrev Γe : TEnv := paramEnv fd.params fd.scheme.args
abbrev Sge : LocSet := {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2}
noncomputable abbrev Ae : AEnv := bootA decls Θc rR0 aL0
noncomputable abbrev Ne : LocSet := rootFamily decls Θc aL0 rR0
abbrev Γ2 : TEnv := Function.update Γe vp (some ⟨tU, Loc.root aL7 rR3⟩)
abbrev Sg2 : LocSet := Sge ∪ {Loc.root aL7 rR3}
noncomputable abbrev C2 : CEnv := Function.update (fun _ => none) (Loc.root aL7 rR3) (some (.start rR3 tU))
noncomputable abbrev A3 : AEnv := sA3 Θc Ae rR3 tU aL7
noncomputable abbrev N3 : LocSet := (Ne ∪ rootFamily decls Θ' aL7 rR3) \ {⟨aL7, ⟨rR3, []⟩⟩}
noncomputable abbrev U3 : LocSet := insert ⟨aL7, ⟨rR3, []⟩⟩ ∅
noncomputable abbrev F0 : Path → Option Atom := constFam decls Θc rR0 aL0
abbrev ρ0 : Pos := ⟨rR0, []⟩
abbrev yB : List (Var × LTy) := [(vy, ⟨tNat, ⟨aL2, (Loc.root aL1 rR1).pos⟩⟩)]
attribute [local simp] Θ' Γe Sge Ae Ne Γ2 Sg2 C2 A3 N3 U3 F0 ρ0 yB rR rR0 rR1 rR2 rR3 Θb Pos.extend

theorem fresh_entry_a {a : Atom} (h1 : aL1 ≠ a) (h0 : aL0 ≠ a) :
    AtomFreshEnvs a Γe Sge (fun _ => none) Ae Ne ∅ :=
  ⟨by rintro ⟨x, t, hx, he⟩; simp [paramEnv, fd, schC] at hx; obtain ⟨-, rfl⟩ := hx; exact h1 he,
    by rintro ⟨l, hl, he⟩; simp [fd, schC] at hl; subst hl; exact h1 he,
    notin_cenv_empty_a, notin_atoms_bootA h0,
    notin_locset_a (fun l hl => by simp only [rootFamily, Set.mem_ofPred_eq] at hl; rw [hl.1]; exact h0),
    by simp [LocSet.atoms]⟩

theorem fresh_entry_r {R : Region} (h1 : rR1 ≠ R) (h0 : rR0 ≠ R) :
    RegionFreshEnvs R Γe Sge (fun _ => none) Ae Ne ∅ :=
  ⟨by rintro ⟨x, t, hx, he⟩; simp [paramEnv, fd, schC] at hx; obtain ⟨-, rfl⟩ := hx; exact h1 he,
    by rintro ⟨l, hl, he⟩; simp [fd, schC] at hl; subst hl; exact h1 he,
    notin_cenv_empty_r, notin_occ_bootA h0,
    notin_locset_r (fun l hl => by simp only [rootFamily, Set.mem_ofPred_eq] at hl; rw [hl.2.1]; exact h0),
    by simp [LocSet.regions]⟩

/-- The `S` clause: L12's clause, here at `Θ'` and below the scratch prefix. -/
noncomputable def DS : HasType decls [fd] Θ' ⟨TEnv.extend Γ2 yB,
    Sg2 ∪ {l | ∃ b ∈ yB, b.2.loc = l}, C2, A3, N3, U3,
    wA Θ' A3 F0 aL0 ρ0, N3 \ {⟨aL0, ρ0⟩}, insert ⟨aL0, ρ0⟩ U3, bodyS, ⟨tNat, ⟨aL0, ρ0⟩⟩⟩ := by
  refine castOut ?sA ?sN ?sU
    (HasType.tAdvTags _ _ _ _ _ _ _ _ _ aL3 aL0 aL0 ρ0 kS tNat tNat [tNat] F0 _ _
      (by rsimp) (by rsimp) (by simp) (.nil _) inC_S (by decide)
      ⟨rfl, by rsimp, 0, fun _ => aL0, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
      ⟨by omega, rfl, fun _ => aL0, rfl, rfl, fun k h1 h2 => absurd h2 (by simp; omega)⟩
      (fun κ π' h => absurd ((pathOf_iff _ _).1 h) (by simp))
      ?fresh3 ?N3'' (by rsimp) (by rsimp)
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vz tNat (Loc.root aL3 rR0) _ _ _
        (HasType.tApp _ _ _ _ _ _ vf schC [vx] body
          [Loc.root aL2 rR1, Loc.root aL3 rR0] [.var vy] (Loc.root aL3 rR0) tNat
          (hfunC _ rfl)
          ⟨rfl, rfl, fun i hi _ _ => by simp at hi; subst hi; rfl, fun _ => rfl⟩ rfl
          (hconsC _ rfl) rfl (by simp [Loc.root]) (.nil _) (by rsimp) (by rsimp)
          (by rsimp)
          (fun πc h hne => absurd ((pathOf_iff _ _).1 h) hne)
          (fun πc h hne => absurd ((pathOf_iff _ _).1 h) hne)
          (fun πc h hne => absurd ((pathOf_iff _ _).1 h) hne)
          (fun i => match i with
            | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vy tNat tNat (Loc.root aL2 rR1)
                (by simp [TEnv.extend, Loc.root]) (by simp [Loc.root]) (by simp [Loc.root])
                (.nil _)))
        (HasType.tData _ _ _ _ _ _ kS aL0 ρ0 [.var vz] tNat tNat [tNat] (fun _ => aL0)
          (fun _ => aL3) (famDescUpdate decls Θ' F0 rR0 [] aL3)
          inC_S (by simp) (.nil _) rfl rfl
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun _ => by rsimp)
          (fun k h1 h2 => absurd h2 (by simp; omega))
          (by rsimp) (by rsimp)
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun π' h hne => absurd ((pathOf_iff _ _).1 h) hne)
          ⟨fun _ => by rsimp, fun h => absurd h (by simp)⟩
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun t ht => by rsimp)
          (by rsimp)
          (fun j => absurd j.2 (by simp))
          (fun t => match t with
            | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vz tNat tNat (Loc.root aL3 rR0)
                (by simp [TEnv.extend]) (by simp) (by simp [Loc.root]) (.nil _)))))
  case fresh3 =>
    exact fresh_A_clause (fresh_A_scratchIn (fresh_entry_a (by decide) (by decide)) (by decide))
      (by simp [Loc.root, aL2, aL3])
  case N3'' => rsimp
  case sA => simp only [wA, AEnv.set, Function.update_idem, fdu_fdu]
  case sN => ext ⟨a, r, p⟩; rsimp; aesop
  case sU => ext ⟨a, r, p⟩; rsimp

/-- The body of `copy`: the scratch prefix, then the `case`. -/
noncomputable def Dbody : HasType decls [fd] Θc ⟨Γe, Sge, fun _ => none, Ae, Ne, ∅,
    wA Θc Ae F0 aL0 ρ0, Ne \ {⟨aL0, ρ0⟩}, insert ⟨aL0, ρ0⟩ ∅, body, ⟨tNat, ⟨aL0, ρ0⟩⟩⟩ :=
  scratchR _ _ _ _ _ _ rR3 tU aL7 vp _ _ tNat aL0 ρ0 F0 (by simp)
    (fresh_entry_r (by decide) (by decide)) (fresh_entry_a (by decide) (by decide)) (by decide)
    (writeNullary _ _ _ _ _ _ kMkU tU aL7 ⟨rR3, []⟩ _ inC_MkU (by simp) rfl
      (by rsimp) (by rsimp) (by rsimp) (by rsimp))
    (caseNatR _ _ _ _ _ _ _ _ _ vx (Loc.root aL1 rR1) eZ bodyS vy aL2 _
      (by simp [paramEnv, fd, schC, vp, vx]) (by simp [fd, schC]) (by simp [Loc.root]) rfl
      (fresh_A_scratchIn (fresh_entry_a (by decide) (by decide)) (by decide))
      (by simp [Loc.root, aL0, aL2])
      (writeNullary _ _ _ _ _ _ kZ tNat aL0 ρ0 _ inC_Z (by simp) rfl
        (by rsimp) (by rsimp) (by rsimp) (by rsimp))
      DS)

noncomputable def funOk : FunOk decls [fd] Θc fd := by
  refine FunOk.tFun fd (Ne \ {Loc.mk aL0 ρ0}) {Loc.root aL0 rR0}
    ⟨rfl, rfl, fun i hi _ _ => by simp [fd] at hi; subst hi; rfl, fun _ => rfl⟩ (by decide)
    (List.nodup_singleton _) (castOut ?_ rfl ?_ Dbody) ?_ rfl ⟨tNat, by simp [fd, schC, Loc.root]⟩
  · exact wA_const (τ := tNat) (by simp [bootA]) (Region.constFam_eq (τ := tNat) (by simp)) (by simp) rfl
  · ext l; simp [Loc.root, fd, schC]
  · show rootFamily decls Θc aL0 rR0 ∩ _ = ∅
    rw [Region.rootFamily_eq (τ := tNat) (by simp)]; ext l; simp [Loc.root]
/-! ### The main expression -/

/-- `Θ_{P;b}[R2 ↦ Nat]`, where the main `letregion`'s body is read. -/
abbrev ΘM : Theta := Function.update Θc rR2 (some tNat)
noncomputable abbrev F5 : Path → Option Atom := constFam decls ΘM rR2 aL5
abbrev ρ2 : Pos := ⟨rR2, []⟩
attribute [local simp] ΘM F5 ρ2 bootC

theorem main_typed : ∃ A', Nonempty (HasType decls [fd] Θc (bootJudg decls Θc rR aL A'
    (rootFamily decls Θc aL rR \ {⟨aL, ⟨rR, []⟩⟩}) {Loc.root aL rR} main ⟨tNat, Loc.root aL rR⟩ tNat)) := by
  refine ⟨_, ⟨castOut rfl ?hN ?hU
    (HasType.tRegion _ _ _ _ _ _ _ _ _ rR2 tNat _ ⟨tNat, Loc.root aL rR⟩ (by simp)
      (bootR_fresh (by decide))
      (HasType.tStart _ _ _ _ _ _ _ _ _ aL5 rR2 tNat _ _
        ⟨(Region.regPath_iff).2 ⟨⟨tNat, by simp⟩, rfl⟩, .inl ⟨by simp [AEnv.insertUnstarted], rfl⟩⟩
        (by simp)
        (let h := bootA_fresh (Θ := Θc) (R := rR) (L := aL) (a := aL5) (τ := tNat) (by decide)
         ⟨h.1, h.2.1, h.2.2.1, atoms_insertUnstarted h.2.2.2.1, h.2.2.2.2⟩)
        ?hN5 ?hres5
        (HasType.tAdvTags _ _ _ _ _ _ _ _ _ aL6 aL5 aL5 ρ2 kS tNat tNat [tNat] F5 _ _
          (by rsimp) (by rsimp) (by simp) (.nil _) inC_S (by decide)
          ⟨rfl, by rsimp, 0, fun _ => aL5, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
          ⟨by omega, rfl, fun _ => aL5, rfl, rfl, fun k h1 h2 => absurd h2 (by simp; omega)⟩
          (fun κ π' h => absurd ((pathOf_iff _ _).1 h) (by simp))
          (fresh_A_startIn (bootA_fresh (by decide)) (by decide)) ?hN6 ?hres6 (by rsimp)
          (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vw tNat (Loc.root aL6 rR2) _ _ _
            (writeNullary _ _ _ _ _ _ kZ tNat aL6 ρ2 (famDescUpdate decls ΘM F5 rR2 [] aL6) inC_Z
              (by simp) rfl (by rsimp) (by rsimp) (by rsimp) (by rsimp))
            (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vm tNat (Loc.root aL5 rR2) _ _ _
              (HasType.tData _ _ _ _ _ _ kS aL5 ρ2 [.var vw] tNat tNat [tNat] (fun _ => aL5)
                (fun _ => aL6) (famDescUpdate decls ΘM (famDescUpdate decls ΘM F5 rR2 [] aL6) rR2 [] aL6)
                inC_S (by simp) (.nil _) rfl rfl
                (fun j h1 h2 => absurd h2 (by simp; omega))
                (fun _ => by rsimp)
                (fun k h1 h2 => absurd h2 (by simp; omega))
                (by rsimp) (by rsimp)
                (fun j h1 h2 => absurd h2 (by simp; omega))
                (fun π' h hne => absurd ((pathOf_iff _ _).1 h) hne)
                ⟨fun _ => by rsimp, fun h => absurd h (by simp)⟩
                (fun j h1 h2 => absurd h2 (by simp; omega))
                (fun t ht => by rsimp)
                (by rsimp)
                (fun j => absurd j.2 (by simp))
                (fun t => match t with
                  | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vw tNat tNat (Loc.root aL6 rR2)
                      (by simp) (by simp) (by simp [Loc.root]) (.nil _)))
              (HasType.tApp _ _ _ _ _ _ vf schC [vx] body [Loc.root aL5 rR2, Loc.root aL rR] [.var vm]
                (Loc.root aL rR) tNat (hfunC _ rfl)
                ⟨rfl, rfl, fun i hi _ _ => by simp at hi; subst hi; rfl, fun _ => rfl⟩ rfl
                (hconsC _ rfl) rfl (by simp [Loc.root]) (.nil _) ?hNapp (by rsimp) ?hAapp
                (fun πc h hne => absurd ((pathOf_iff _ _).1 h) hne)
                (fun πc h hne => absurd ((pathOf_iff _ _).1 h) hne)
                (fun πc h hne => absurd ((pathOf_iff _ _).1 h) hne)
                (fun i => match i with
                  | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vm tNat tNat (Loc.root aL5 rR2)
                      (by simp) (by simp) (by simp [Loc.root]) (.nil _)))))))
      (by decide) ?hNR ?hUR)⟩⟩
  case hN5 => rsimp
  case hres5 => rsimp
  case hN6 => rsimp
  case hres6 => rsimp
  case hNapp => rsimp
  case hAapp => rsimp
  case hNR => rsimp; rintro ⟨⟨a⟩, ⟨⟨r⟩, p⟩⟩; simp; aesop
  case hUR => rsimp
  case hN => ext ⟨⟨a⟩, ⟨⟨r⟩, p⟩⟩; rsimp; aesop
  case hU => ext ⟨⟨a⟩, ⟨⟨r⟩, p⟩⟩; rsimp; aesop

theorem typableAt : TypableAt P b ⟨tNat, Loc.root aL rR⟩ := by
  obtain ⟨A', ⟨D⟩⟩ := main_typed
  exact typableAt_mk [fd] main b Θc theta_eq (by simp)
    (fun i => match i with | ⟨0, _⟩ => funOk) (by simp)
    ⟨by simp [fd, body, caseE, eZ, bodyS, scratch, Expr.locvals, Pat.listLocvals, Pat.locvals,
        Val.locvals],
      by simp [main, mainTail, Expr.locvals, Val.locvals]⟩
    A' {Loc.root aL rR} _ (by intro l hl; simp at hl; subst hl; rfl) D

theorem consistent : ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  simp [BRel, P, fd, schC] at h₁ h₂
  rcases h₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    rcases h₂ with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

theorem typable : Typable P b := typableAt.typable

theorem admitted : Admitted P b :=
  ⟨consistent, by unfold DeclaredAnnotations; decide, by unfold SinglyBound; decide, typable⟩

/-! ### Freshen and instantiation of `copy`'s body -/

/-- `Freshen(e)` of `copy`'s body, with `R3, L7, L2, L3, p, y, z` renamed to
`g, a7, a2, a3, p', y', z'`. -/
def bodyF (g : Region) (a7 a2 a3 : Atom) (p y z : Var) : Expr :=
  .letregion g tU (.letloc (Loc.root a7 g) (.start g tU)
    (.letE p ⟨tU, Loc.root a7 g⟩ (.datacon kMkU (Loc.root a7 g) [])
      (.case (.var vx)
        [.mk kZ [] (.datacon kZ (Loc.root aL0 rR0) []),
         .mk kS [(y, ⟨tNat, Loc.root a2 rR1⟩)]
           (.letloc (Loc.root a3 rR0) (.advTags (Loc.root aL0 rR0) kS)
             (.letE z ⟨tNat, Loc.root a3 rR0⟩ (.app vf [Loc.root a2 rR1, Loc.root a3 rR0] [.var y])
               (.datacon kS (Loc.root aL0 rR0) [.var z])))])))

theorem freshen_body (g : Region) (a7 a2 a3 : Atom) (p y z : Var) :
    freshenE Ren.id ⟨[a7, a2, a3], [g], [p, y, z]⟩ body =
      some (bodyF g a7 a2 a3 p y z, ⟨[], [], []⟩) := by
  simp [freshenE, freshenPats, body, scratch, caseE, eZ, bodyS, bodyF, Supply.takeBinders,
    Supply.takeVar, Supply.takeAtom, Supply.takeRegion, Ren.id, Ren.val, Ren.loc, Ren.lty,
    Ren.locExpr, LocExpr.mapLocs, LTy.mapLoc, Function.update_apply, Loc.root, aL0, aL1, aL2,
    aL3, aL7, rR0, rR1, rR3, vx, vy, vz, vp, vcopy, vf]

/-- The instantiated clauses, the input at `ri.ε`, the output at `ao^{ro}`. -/
def patsI (a2 a3 : Atom) (y z : Var) (ri : Region) (ao : Atom) (ro : Region) : List Pat :=
  [.mk kZ [] (.datacon kZ (Loc.root ao ro) []),
   .mk kS [(y, ⟨tNat, Loc.root a2 ri⟩)]
     (.letloc (Loc.root a3 ro) (.advTags (Loc.root ao ro) kS)
       (.letE z ⟨tNat, Loc.root a3 ro⟩ (.app vf [Loc.root a2 ri, Loc.root a3 ro] [.var y])
         (.datacon kS (Loc.root ao ro) [.var z])))]

/-- `copy`'s body freshened and instantiated at a call `copy [li^{ri}, ao^{ro}] [locval(li^{ri})]`. -/
def bodyI (g : Region) (a7 a2 a3 : Atom) (p y z : Var) (li : Atom) (ri : Region) (ao : Atom)
    (ro : Region) : Expr :=
  .letregion g tU (.letloc (Loc.root a7 g) (.start g tU)
    (.letE p ⟨tU, Loc.root a7 g⟩ (.datacon kMkU (Loc.root a7 g) [])
      (.case (.locval (Loc.root li ri)) (patsI a2 a3 y z ri ao ro))))

theorem huniqI (a2 a3 : Atom) (y z : Var) (ri : Region) (ao : Atom) (ro : Region) :
    ∀ (K : Con) (κ κ' : ℕ) bs bs' e e', (patsI a2 a3 y z ri ao ro)[κ]? = some (.mk K bs e) →
      (patsI a2 a3 y z ri ao ro)[κ']? = some (.mk K bs' e') → κ' = κ := by
  intro K κ κ' bs bs' e e' h h'
  rcases κ with _ | _ | κ <;> rcases κ' with _ | _ | κ' <;>
    simp [patsI, kZ, kS] at h h' <;> first | rfl | skip
  all_goals (obtain ⟨rfl, -, -⟩ := h; obtain ⟨h', -, -⟩ := h'; exact absurd h' (by decide))

theorem hshape1 (v : Val) : schC.Shaped [v].length :=
  ⟨rfl, rfl, fun i hi _ _ => by simp at hi; subst hi; rfl, fun _ => rfl⟩

/-! ### The run: twenty-three steps -/

/-- The runtime region of `R2`, and D-LetLoc's fresh atoms `F5`, `F6` in main. -/
def rF2 : Region := ⟨20⟩
def aF5 : Atom := ⟨20⟩
def aF6 : Atom := ⟨21⟩
/-- The first call: Freshen's names, the runtime region `Fa`, and the atoms
D-LetLoc-Start (`Ba`), D-Case (`Ca`) and D-LetLoc-Advance-Tags (`Ta`) pick. -/
def rGa : Region := ⟨30⟩
def aA7a : Atom := ⟨30⟩
def aA2a : Atom := ⟨31⟩
def aA3a : Atom := ⟨32⟩
def vpa : Var := ⟨30⟩
def vya : Var := ⟨31⟩
def vza : Var := ⟨32⟩
def rFa : Region := ⟨21⟩
def aBa : Atom := ⟨22⟩
def aCa : Atom := ⟨23⟩
def aTa : Atom := ⟨24⟩
/-- The second (recursive) call: Freshen's names, the runtime region `Fb`, and
the atom D-LetLoc-Start picks (`Bb`). -/
def rGb : Region := ⟨31⟩
def aA7b : Atom := ⟨33⟩
def aA2b : Atom := ⟨34⟩
def aA3b : Atom := ⟨35⟩
def vpb : Var := ⟨33⟩
def vyb : Var := ⟨34⟩
def vzb : Var := ⟨35⟩
def rFb : Region := ⟨22⟩
def aBb : Atom := ⟨25⟩

def ρR : Pos := ⟨rR, []⟩
def ρf : Pos := ⟨rF2, []⟩
def ρa : Pos := ⟨rFa, []⟩
def ρb : Pos := ⟨rFb, []⟩

def Θ1 : Theta := Function.update Θc rF2 (some tNat)
def Θ2 : Theta := Function.update Θ1 rFa (some tU)
def ΘF : Theta := Function.update Θ2 rFb (some tU)

@[simp] theorem Θ1_F2 : Θ1 rF2 = some tNat := by simp [Θ1]
@[simp] theorem Θ2_Fa : Θ2 rFa = some tU := by simp [Θ2]
@[simp] theorem Θ2_F2 : Θ2 rF2 = some tNat := by simp [Θ2, Θ1, rF2, rFa]
@[simp] theorem Θ2_R : Θ2 rR = some tNat := by simp [Θ2, Θ1, b, rF2, rFa]
@[simp] theorem ΘF_Fb : ΘF rFb = some tU := by simp [ΘF]
@[simp] theorem ΘF_F2 : ΘF rF2 = some tNat := by simp [ΘF, Θ2, Θ1, rF2, rFa, rFb]
@[simp] theorem ΘF_R : ΘF rR = some tNat := by simp [ΘF, Θ2, Θ1, b, rF2, rFa, rFb]

def M0 : MEnv := initM b c0
def M2 : MEnv := Function.update M0 (Loc.root aF5 rF2) (some c0)
def M3 : MEnv := Function.update M2 (Loc.root aF6 rF2) (some (cN 1))
def M10 : MEnv := Function.update M3 (Loc.root aBa rFa) (some c0)
def M13 : MEnv := Function.update M10 (Loc.root aCa rF2) (some (cN 1))
def M14 : MEnv := Function.update M13 (Loc.root aTa rR) (some (cN 1))
def MF : MEnv := Function.update M14 (Loc.root aBb rFb) (some c0)

def S4 : Store := [(⟨ρf, 1⟩, kZ)]
def S6 : Store := S4 ++ [(⟨ρf, 0⟩, kS)]
def S11 : Store := S6 ++ [(⟨ρa, 0⟩, kMkU)]
def S18 : Store := S11 ++ [(⟨ρb, 0⟩, kMkU)]
def S21 : Store := S18 ++ [(⟨ρR, 1⟩, kZ)]
def SFin : Store := S21 ++ [(⟨ρR, 0⟩, kS)]

def e1 : Expr :=
  .letloc (Loc.root aL5 rF2) (.start rF2 tNat)
    (.letloc (Loc.root aL6 rF2) (.advTags (Loc.root aL5 rF2) kS) (mainTail rF2 aL5 aL6))
def e2 : Expr := .letloc (Loc.root aL6 rF2) (.advTags (Loc.root aF5 rF2) kS) (mainTail rF2 aF5 aL6)
def e3 : Expr := mainTail rF2 aF5 aF6
def e4 : Expr :=
  .letE vw ⟨tNat, Loc.root aF6 rF2⟩ (.val (.locval (Loc.root aF6 rF2)))
    (.letE vm ⟨tNat, Loc.root aF5 rF2⟩ (.datacon kS (Loc.root aF5 rF2) [.var vw])
      (.app vf [Loc.root aF5 rF2, Loc.root aL rR] [.var vm]))
def e5 : Expr :=
  .letE vm ⟨tNat, Loc.root aF5 rF2⟩ (.datacon kS (Loc.root aF5 rF2) [.locval (Loc.root aF6 rF2)])
    (.app vf [Loc.root aF5 rF2, Loc.root aL rR] [.var vm])
def e6 : Expr :=
  .letE vm ⟨tNat, Loc.root aF5 rF2⟩ (.val (.locval (Loc.root aF5 rF2)))
    (.app vf [Loc.root aF5 rF2, Loc.root aL rR] [.var vm])
def e7 : Expr := .app vf [Loc.root aF5 rF2, Loc.root aL rR] [.locval (Loc.root aF5 rF2)]
def pa : List Pat := patsI aA2a aA3a vya vza rF2 aL rR
def e8 : Expr := bodyI rGa aA7a aA2a aA3a vpa vya vza aF5 rF2 aL rR
def e9 : Expr :=
  .letloc (Loc.root aA7a rFa) (.start rFa tU)
    (.letE vpa ⟨tU, Loc.root aA7a rFa⟩ (.datacon kMkU (Loc.root aA7a rFa) [])
      (.case (.locval (Loc.root aF5 rF2)) pa))
def e10 : Expr :=
  .letE vpa ⟨tU, Loc.root aBa rFa⟩ (.datacon kMkU (Loc.root aBa rFa) [])
    (.case (.locval (Loc.root aF5 rF2)) pa)
def e11 : Expr :=
  .letE vpa ⟨tU, Loc.root aBa rFa⟩ (.val (.locval (Loc.root aBa rFa)))
    (.case (.locval (Loc.root aF5 rF2)) pa)
def e12 : Expr := .case (.locval (Loc.root aF5 rF2)) pa
def e13 : Expr :=
  .letloc (Loc.root aA3a rR) (.advTags (Loc.root aL rR) kS)
    (.letE vza ⟨tNat, Loc.root aA3a rR⟩
      (.app vf [Loc.root aCa rF2, Loc.root aA3a rR] [.locval (Loc.root aCa rF2)])
      (.datacon kS (Loc.root aL rR) [.var vza]))
def tza : LTy := ⟨tNat, Loc.root aTa rR⟩
def kont : Expr := .datacon kS (Loc.root aL rR) [.var vza]
def call2 : Expr := .app vf [Loc.root aCa rF2, Loc.root aTa rR] [.locval (Loc.root aCa rF2)]
def e14 : Expr := .letE vza tza call2 kont
def pb : List Pat := patsI aA2b aA3b vyb vzb rF2 aTa rR
def e15 : Expr := .letE vza tza (bodyI rGb aA7b aA2b aA3b vpb vyb vzb aCa rF2 aTa rR) kont
def b16 : Expr :=
  .letloc (Loc.root aA7b rFb) (.start rFb tU)
    (.letE vpb ⟨tU, Loc.root aA7b rFb⟩ (.datacon kMkU (Loc.root aA7b rFb) [])
      (.case (.locval (Loc.root aCa rF2)) pb))
def e16 : Expr := .letE vza tza b16 kont
def b17 : Expr :=
  .letE vpb ⟨tU, Loc.root aBb rFb⟩ (.datacon kMkU (Loc.root aBb rFb) [])
    (.case (.locval (Loc.root aCa rF2)) pb)
def e17 : Expr := .letE vza tza b17 kont
def b18 : Expr :=
  .letE vpb ⟨tU, Loc.root aBb rFb⟩ (.val (.locval (Loc.root aBb rFb)))
    (.case (.locval (Loc.root aCa rF2)) pb)
def e18 : Expr := .letE vza tza b18 kont
def e19 : Expr := .letE vza tza (.case (.locval (Loc.root aCa rF2)) pb) kont
def e20 : Expr := .letE vza tza (.datacon kZ (Loc.root aTa rR) []) kont
def e21 : Expr := .letE vza tza (.val (.locval (Loc.root aTa rR))) kont
def e22 : Expr := .datacon kS (Loc.root aL rR) [.locval (Loc.root aTa rR)]
def vFin : Expr := .val (.locval (Loc.root aL rR))

local macro "esimp" : tactic => `(tactic| simp [Ctx.fill, RegRen.expr, RegRen.loc, RegRen.pos,
  Region.rename, AtomRen.expr, AtomRen.loc, Atom.rename, Loc.mapAtom, Expr.mapLocs,
  Pat.listMapLocs, Pat.mapLocs, LocExpr.mapLocs, Val.mapLocs, LTy.mapLoc, Loc.root, Expr.subst1,
  Expr.substVec, Expr.substV, Pat.listSubstV, Pat.substV, Val.substV, vecSubst, dropVars,
  rangeVars, Expr.freeVars, Pat.listFreeVars, Pat.freeVars, Val.vars, renameBinders, overlay,
  Atom.renameVec, casePos, main, mainTail, patsI, bodyI, pa, pb, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
  e11, e12, e13, e14, e15, b16, e16, b17, e17, b18, e18, e19, e20, e21, e22, tza, kont, call2,
  rR, rR0, rR1, rR2, rR3, rF2, rGa, rFa, rGb, rFb, aL, aL5, aL6, aF5, aF6, aA7a, aA2a, aA3a, aBa,
  aCa, aTa, aA7b, aA2b, aA3b, aBb, vw, vm, vpa, vya, vza, vpb, vyb, vzb, vcopy, vf])

local macro "lsimp" : tactic => `(tactic| simp [LocSubst.expr, Expr.mapLocs, Pat.listMapLocs,
  Pat.mapLocs, LocSubst.loc, LocSubst.targetPos, LocSubst.pairs, LocSubst.atomMap, Pos.extend,
  schC, Expr.substVec, Expr.substV, Pat.listSubstV, Pat.substV, Val.substV, vecSubst, dropVars,
  rangeVars, Expr.freeVars, Pat.listFreeVars, Pat.freeVars, Val.vars, renameBinders, overlay,
  Loc.root, LTy.mapLoc, Val.mapLocs, LocExpr.mapLocs, bodyF, bodyI, patsI, e8, e15, Ctx.fill,
  rR, rR0, rR1, rF2, rGa, rGb, aL, aL0, aL1, aF5, aCa, aTa, aA7a, aA2a, aA3a, aA7b, aA2b, aA3b,
  vx, vpa, vya, vza, vpb, vyb, vzb, tza, kont])

local macro "msimp" : tactic => `(tactic| simp [M0, M2, M3, M10, M13, M14, MF, initM, c0, cN,
  Function.update_apply, Loc.root, ρR, ρf, ρa, ρb, rR, rF2, rFa, rFb, aL, aF5, aF6, aBa, aCa, aTa,
  aBb, Loc.mk.injEq, Pos.mk.injEq])

/-- 1. D-LetRegion: `R2` becomes the fresh runtime region `F2 ↦ Nat`. -/
theorem step1 : Nonempty (Step decls [fd] Θc [] M0 main Θ1 [] M0 e1) :=
  step_eq (Step.ctx .hole _ _ _ main _ _ _ _
    (BStep.letRegion Θc [] M0 rR2 tNat _ rF2
      ⟨by simp [Store.regions], notin_initM_r (by decide), by decide, by decide,
        by simp [rF2]⟩ (by open_region))) rfl rfl (by esimp)

/-- 2. D-LetLoc-Start: `L5` becomes `F5`, at the zero cursor. -/
theorem step2 : Nonempty (Step decls [fd] Θ1 [] M0 e1 Θ1 [] M2 e2) :=
  step_eq (Step.ctx .hole _ _ _ e1 _ _ _ _
    (BStep.letLocStart Θ1 [] M0 aL5 rF2 tNat _ aF5 c0 Θ1_F2 (hzero _)
      ⟨notin_initM_a (by decide), by decide, by decide⟩ (by open_atom))) rfl rfl (by esimp)

/-- 3. D-LetLoc-Advance-Tags: `L6` becomes `F6`, at `tagNext(c₀) = ⟨1⟩`. -/
theorem step3 : Nonempty (Step decls [fd] Θ1 [] M2 e2 Θ1 [] M3 e3) :=
  step_eq (Step.ctx .hole _ _ _ e2 _ _ _ _
    (BStep.letLocTags Θ1 [] M2 aL6 aF5 ρf kS _ aF6 c0 (mres Θ1_F2 (by msimp))
      ⟨notin_M_update (notin_initM_a (by decide)) (by decide), by decide, by decide⟩ (by open_atom)))
    rfl rfl (by esimp)

/-- 4. D-DataConstructor: `Z` at `F6^{F2}`, cell `F2.ε[1]`. -/
theorem step4 : Nonempty (Step decls [fd] Θ1 [] M3 e3 Θ1 S4 M3 e4) :=
  step_eq (Step.ctx (.letC vw ⟨tNat, Loc.root aF6 rF2⟩ .hole _) _ _ _
    (.datacon kZ (Loc.root aF6 rF2) []) _ _ _ _
    (BStep.dataCon Θ1 [] M3 kZ (Loc.root aF6 rF2) [] 1 (fun _ => none) (mres Θ1_F2 (by msimp))))
    rfl rfl rfl

/-- 5. D-Let-Val for `w`. -/
theorem step5 : Nonempty (Step decls [fd] Θ1 S4 M3 e4 Θ1 S4 M3 e5) :=
  step_eq (Step.ctx .hole _ _ _ e4 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl (by esimp)

/-- 6. D-DataConstructor: `S` at `F5^{F2}`, cell `F2.ε[0]`. -/
theorem step6 : Nonempty (Step decls [fd] Θ1 S4 M3 e5 Θ1 S6 M3 e6) :=
  step_eq (Step.ctx (.letC vm ⟨tNat, Loc.root aF5 rF2⟩ .hole _) _ _ _
    (.datacon kS (Loc.root aF5 rF2) [.locval (Loc.root aF6 rF2)]) _ _ _ _
    (BStep.dataCon Θ1 S4 M3 kS (Loc.root aF5 rF2) _ 0 (fun _ => none) (mres Θ1_F2 (by msimp))))
    rfl rfl rfl

/-- 7. D-Let-Val for `m`. -/
theorem step7 : Nonempty (Step decls [fd] Θ1 S6 M3 e6 Θ1 S6 M3 e7) :=
  step_eq (Step.ctx .hole _ _ _ e6 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl (by esimp)

/-- 8. D-App, the call `copy [F5^{F2}, L^R] [locval(F5^{F2})]`: Freshen renames
`R3, L7, L2, L3, p, y, z` to `Ga, A7a, A2a, A3a, pa, ya, za`; `σ` sends
`L1^R1 ↦ F5^{F2}`, `L0^R0 ↦ L^R`. -/
theorem step8 : Nonempty (Step decls [fd] Θ1 S6 M3 e7 Θ1 S6 M3 e8) :=
  step_eq (Step.ctx .hole _ _ _ e7 _ _ _ _
    (BStep.app Θ1 S6 M3 vf [Loc.root aF5 rF2, Loc.root aL rR] [.locval (Loc.root aF5 rF2)]
      schC [vx] body _ _ _ (hfunC _ rfl) (hshape1 _) rfl rfl (hconsC _ rfl)
      ⟨by decide, List.nodup_singleton _, by decide,
        by
          intro a ha; simp at ha
          rcases ha with rfl | rfl | rfl <;>
            exact ⟨notin_M_update (notin_M_update (notin_initM_a (by decide)) (by decide))
              (by decide), by decide, by decide⟩,
        by
          intro r hr; simp at hr; subst hr
          exact ⟨by simp [Store.regions, S6, S4, ρf, rF2, rGa],
            notin_M_update_r (notin_M_update_r (notin_initM_r (by decide)) (by decide))
              (by decide), by decide, by decide, by simp [Θ1, rF2, rGa]⟩,
        by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩⟩
      (freshen_body rGa aA7a aA2a aA3a vpa vya vza) (by decide) (by decide) (by decide)))
    rfl rfl (by lsimp)

/-- 9. D-LetRegion in the first call: `Ga` becomes the fresh runtime region `Fa ↦ U`. -/
theorem step9 : Nonempty (Step decls [fd] Θ1 S6 M3 e8 Θ2 S6 M3 e9) :=
  step_eq (Step.ctx .hole _ _ _ e8 _ _ _ _
    (BStep.letRegion Θ1 S6 M3 rGa tU _ rFa
      ⟨by simp [Store.regions, S6, S4, ρf, rF2, rFa],
        notin_M_update_r (notin_M_update_r (notin_initM_r (by decide)) (by decide)) (by decide),
        by decide, by decide, by simp [Θ1, rF2, rFa]⟩ (by open_region))) rfl rfl (by esimp)

/-- 10. D-LetLoc-Start: `A7a` becomes `Ba`. -/
theorem step10 : Nonempty (Step decls [fd] Θ2 S6 M3 e9 Θ2 S6 M10 e10) :=
  step_eq (Step.ctx .hole _ _ _ e9 _ _ _ _
    (BStep.letLocStart Θ2 S6 M3 aA7a rFa tU _ aBa c0 Θ2_Fa (hzero _)
      ⟨notin_M_update (notin_M_update (notin_initM_a (by decide)) (by decide)) (by decide),
        by decide, by decide⟩ (by open_atom))) rfl rfl (by esimp)

/-- 11. D-DataConstructor: `MkU` at `Ba^{Fa}`, cell `Fa.ε[0]`. -/
theorem step11 : Nonempty (Step decls [fd] Θ2 S6 M10 e10 Θ2 S11 M10 e11) :=
  step_eq (Step.ctx (.letC vpa ⟨tU, Loc.root aBa rFa⟩ .hole _) _ _ _
    (.datacon kMkU (Loc.root aBa rFa) []) _ _ _ _
    (BStep.dataCon Θ2 S6 M10 kMkU (Loc.root aBa rFa) [] 0 (fun _ => none)
      (mres Θ2_Fa (by msimp)))) rfl rfl rfl

/-- 12. D-Let-Val for `pa` (unused). -/
theorem step12 : Nonempty (Step decls [fd] Θ2 S11 M10 e11 Θ2 S11 M10 e12) :=
  step_eq (Step.ctx .hole _ _ _ e11 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl (by esimp)

/-- 13. D-Case on `locval(F5^{F2})`: the tag at `F2.ε[0]` is `S`; the self-recursive
field's traversal reads the `Z` at `F2.ε[1]`; the binder's fresh atom `Ca` is bound
at `F2.ε` to `⟨1⟩`. -/
theorem step13 : Nonempty (Step decls [fd] Θ2 S11 M10 e12 Θ2 S11 M13 e13) :=
  step_eq (Step.ctx .hole _ _ _ e12 _ _ _ _
    (BStep.case (hwo := by decide) (hpos := by case_pos) Θ2 S11 M10 (Loc.root aF5 rF2) pa 0 (fun _ => none) kS tNat [tNat] 1
      [(vya, ⟨tNat, Loc.root aA2a rF2⟩)] _ 0 1 (fun _ => c0) (fun j => j.elim0) (fun j => j.elim0)
      (fun k => cN (k.1 + 1)) [aCa]
      (mres Θ2_F2 (by msimp)) ⟨1, rfl⟩ inC_S rfl
      (fun κ' bs' e' h => huniqI _ _ _ _ _ _ _ kS 1 κ' _ _ _ _ rfl h) rfl
      (fun h hh _ => by simp at hh; subst hh; rfl)
      nf_S.symm rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
      (fun k => match k with | ⟨0, _⟩ => vwfNullary S11 ρf 1 tNat kZ inC_Z ⟨0, rfl⟩)
      rfl (List.nodup_singleton _)
      (fun a ha => by
        simp at ha; subst ha
        exact ⟨notin_M_update (notin_M_update (notin_M_update (notin_initM_a (by decide))
          (by decide)) (by decide)) (by decide), by decide, by decide⟩) (by decide) (by decide) (by decide) (by decide) (by open_case)))
    rfl (by simp [MEnv.extendList, M13, cN, ρf, Loc.root]; rfl) (by esimp)

/-- 14. D-LetLoc-Advance-Tags: `A3a` becomes `Ta`, at `tagNext(M(L^R)) = ⟨1⟩`. -/
theorem step14 : Nonempty (Step decls [fd] Θ2 S11 M13 e13 Θ2 S11 M14 e14) :=
  step_eq (Step.ctx .hole _ _ _ e13 _ _ _ _
    (BStep.letLocTags Θ2 S11 M13 aA3a aL ρR kS _ aTa c0 (mres Θ2_R (by msimp))
      ⟨notin_M_update (notin_M_update (notin_M_update (notin_M_update (notin_initM_a (by decide))
        (by decide)) (by decide)) (by decide)) (by decide), by decide, by decide⟩ (by open_atom)))
    rfl rfl (by esimp)

/-- 15. D-App, the recursive call `copy [Ca^{F2}, Ta^R] [locval(Ca^{F2})]`, under
`let za`: Freshen renames the body's binders to `Gb, A7b, A2b, A3b, pb, yb, zb`. -/
theorem step15 : Nonempty (Step decls [fd] Θ2 S11 M14 e14 Θ2 S11 M14 e15) :=
  step_eq (Step.ctx (.letC vza tza .hole kont) _ _ _ call2 _ _ _ _
    (BStep.app Θ2 S11 M14 vf [Loc.root aCa rF2, Loc.root aTa rR] [.locval (Loc.root aCa rF2)]
      schC [vx] body _ _ _ (hfunC _ rfl) (hshape1 _) rfl rfl (hconsC _ rfl)
      ⟨by decide, List.nodup_singleton _, by decide,
        by
          intro a ha; simp at ha
          rcases ha with rfl | rfl | rfl <;>
            exact ⟨notin_M_update (notin_M_update (notin_M_update (notin_M_update (notin_M_update
              (notin_initM_a (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
              (by decide), by decide, by decide⟩,
        by
          intro r hr; simp at hr; subst hr
          exact ⟨by simp [Store.regions, S11, S6, S4, ρf, ρa, rF2, rFa, rGb],
            notin_M_update_r (notin_M_update_r (notin_M_update_r (notin_M_update_r
              (notin_M_update_r (notin_initM_r (by decide)) (by decide)) (by decide)) (by decide))
              (by decide)) (by decide), by decide, by decide, by simp [Θ2, Θ1, rF2, rFa, rGb]⟩,
        by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩⟩
      (freshen_body rGb aA7b aA2b aA3b vpb vyb vzb) (by decide) (by decide) (by decide)))
    rfl rfl (by lsimp)

/-- 16. D-LetRegion in the recursive call: `Gb` becomes the fresh runtime region
`Fb ↦ U`, distinct from the first call's `Fa` (`Θ2(Fb) = none`, `Θ2(Fa) = U`). -/
theorem step16 : Nonempty (Step decls [fd] Θ2 S11 M14 e15 ΘF S11 M14 e16) :=
  step_eq (Step.ctx (.letC vza tza .hole kont) _ _ _ (bodyI rGb aA7b aA2b aA3b vpb vyb vzb aCa rF2 aTa rR)
      _ _ _ _
    (BStep.letRegion Θ2 S11 M14 rGb tU _ rFb
      ⟨by simp [Store.regions, S11, S6, S4, ρf, ρa, rF2, rFa, rFb],
        notin_M_update_r (notin_M_update_r (notin_M_update_r (notin_M_update_r
          (notin_M_update_r (notin_initM_r (by decide)) (by decide)) (by decide)) (by decide))
          (by decide)) (by decide), by decide, by decide, by simp [Θ2, Θ1, rF2, rFa, rFb]⟩ (by open_region)))
    rfl rfl (by esimp)

/-- 17. D-LetLoc-Start: `A7b` becomes `Bb`. -/
theorem step17 : Nonempty (Step decls [fd] ΘF S11 M14 e16 ΘF S11 MF e17) :=
  step_eq (Step.ctx (.letC vza tza .hole kont) _ _ _ b16 _ _ _ _
    (BStep.letLocStart ΘF S11 M14 aA7b rFb tU _ aBb c0 ΘF_Fb (hzero _)
      ⟨notin_M_update (notin_M_update (notin_M_update (notin_M_update (notin_M_update
        (notin_initM_a (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
        (by decide), by decide, by decide⟩ (by open_atom))) rfl rfl (by esimp)

/-- 18. D-DataConstructor: `MkU` at `Bb^{Fb}`, cell `Fb.ε[0]`. -/
theorem step18 : Nonempty (Step decls [fd] ΘF S11 MF e17 ΘF S18 MF e18) :=
  step_eq (Step.ctx (.letC vza tza (.letC vpb ⟨tU, Loc.root aBb rFb⟩ .hole
      (.case (.locval (Loc.root aCa rF2)) pb)) kont) _ _ _
    (.datacon kMkU (Loc.root aBb rFb) []) _ _ _ _
    (BStep.dataCon ΘF S11 MF kMkU (Loc.root aBb rFb) [] 0 (fun _ => none)
      (mres ΘF_Fb (by msimp)))) rfl rfl rfl

/-- 19. D-Let-Val for `pb` (unused). -/
theorem step19 : Nonempty (Step decls [fd] ΘF S18 MF e18 ΘF S18 MF e19) :=
  step_eq (Step.ctx (.letC vza tza .hole kont) _ _ _ b18 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide)))
    rfl rfl (by esimp)

/-- 20. D-Case on `locval(Ca^{F2})`: the tag at `F2.ε[1]` is `Z`; no binders. -/
theorem step20 : Nonempty (Step decls [fd] ΘF S18 MF e19 ΘF S18 MF e20) :=
  step_eq (Step.ctx (.letC vza tza .hole kont) _ _ _ (.case (.locval (Loc.root aCa rF2)) pb) _ _ _ _
    (BStep.case (hwo := by decide) (hpos := by case_pos) ΘF S18 MF (Loc.root aCa rF2) pb 1 (fun _ => none) kZ tNat [] 0 [] _ 0 0
      (fun _ => cN 1) (fun j => j.elim0) (fun j => j.elim0) (fun _ => cN 2) []
      (mres ΘF_F2 (by msimp)) ⟨0, rfl⟩ inC_Z rfl
      (fun κ' bs' e' h => huniqI _ _ _ _ _ _ _ kZ 0 κ' _ _ _ _ rfl h) rfl
      (fun h hh _ => absurd hh (by simp)) rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) rfl (fun k => k.elim0) rfl List.nodup_nil
      (fun a ha => absurd ha (by simp)) (by decide) (by decide) (by decide) (by decide) (by open_case)))
    rfl (by simp [MEnv.extendList]) (by esimp)

/-- 21. D-DataConstructor: `Z` at `Ta^R`, cell `R.ε[1]`. -/
theorem step21 : Nonempty (Step decls [fd] ΘF S18 MF e20 ΘF S21 MF e21) :=
  step_eq (Step.ctx (.letC vza tza .hole kont) _ _ _ (.datacon kZ (Loc.root aTa rR) []) _ _ _ _
    (BStep.dataCon ΘF S18 MF kZ (Loc.root aTa rR) [] 1 (fun _ => none) (mres ΘF_R (by msimp))))
    rfl rfl rfl

/-- 22. D-Let-Val for `za`. -/
theorem step22 : Nonempty (Step decls [fd] ΘF S21 MF e21 ΘF S21 MF e22) :=
  step_eq (Step.ctx .hole _ _ _ e21 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl (by esimp)

/-- 23. D-DataConstructor: `S` at `L^R`, cell `R.ε[0]`. -/
theorem step23 : Nonempty (Step decls [fd] ΘF S21 MF e22 ΘF SFin MF vFin) :=
  step_eq (Step.ctx .hole _ _ _ e22 _ _ _ _
    (BStep.dataCon ΘF S21 MF kS (Loc.root aL rR) _ 0 (fun _ => none) (mres ΘF_R (by msimp))))
    rfl rfl rfl

/-- The run, in exactly 23 steps. -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 23 (programTheta P b) [] (initM b c0) P.main
    ΘF SFin MF vFin := by
  rw [theta_eq]
  exact .succ step1 <| .succ step2 <| .succ step3 <| .succ step4 <| .succ step5 <|
    .succ step6 <| .succ step7 <| .succ step8 <| .succ step9 <| .succ step10 <|
    .succ step11 <| .succ step12 <| .succ step13 <| .succ step14 <| .succ step15 <|
    .succ step16 <| .succ step17 <| .succ step18 <| .succ step19 <| .succ step20 <|
    .succ step21 <| .succ step22 <| .succ step23 <| .zero _ _ _ _

/-- The finite trace from `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` to `locval(L^R)`:
twenty-three steps, with two D-App steps (the call from `main` and the recursive
call), each followed by its own D-LetRegion. Only this trace is proved. -/
theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    ΘF SFin MF vFin :=
  run_steps.multi

/-- The final store: the input `S Z` in `F2` (main's region), the two calls'
`MkU`s in their own runtime regions `Fa` and `Fb`, and the copy `S Z` in `R`. -/
theorem final_store : SFin = [(⟨⟨rF2, []⟩, 1⟩, kZ), (⟨⟨rF2, []⟩, 0⟩, kS),
    (⟨⟨rFa, []⟩, 0⟩, kMkU), (⟨⟨rFb, []⟩, 0⟩, kMkU), (⟨⟨rR, []⟩, 1⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)] :=
  rfl

/-- The final `Θ` is `Θ_{P;b}[F2 ↦ Nat][Fa ↦ U][Fb ↦ U]`. -/
theorem final_theta : ΘF = Function.update (Function.update (Function.update (programTheta P b)
    rF2 (some tNat)) rFa (some tU)) rFb (some tU) := by
  rw [theta_eq]; rfl

/-- The two calls allocate distinct runtime regions `Fa` (step 9) and `Fb`
(step 16): distinct, both absent from `Θ_{P;b}`, `Fb` absent from the `Θ` of its
allocation, and both keys of the final `Θ`, at `U`. -/
theorem calls_distinct_regions : rFa ≠ rFb ∧
    programTheta P b rFa = none ∧ programTheta P b rFb = none ∧ Θ2 rFb = none ∧
    ΘF rFa = some tU ∧ ΘF rFb = some tU := by
  rw [theta_eq]
  refine ⟨by decide, by simp [rFa], by simp [rFb], by simp [Θ2, Θ1, rF2, rFa, rFb],
    by simp [ΘF, Θ2, rFa, rFb], ΘF_Fb⟩

/-- The result: the traversal of `Nat` from the zero cursor at `R.ε`. -/
def vwfResult : VWF decls SFin ρR c0 tNat (cN 2) := vwfSZ SFin ρR ⟨5, rfl⟩ ⟨4, rfl⟩

/-- The copy in `R` reads back as `S(Z)`: `S` at `R.ε[0]`, `Z` at `R.ε[1]`. -/
theorem result_reads : vwfResult.reads = {⟨ρR, 0⟩, ⟨ρR, 1⟩} ∧ Holds SFin ρR 0 kS ∧
    Holds SFin ρR 1 kZ := by
  refine ⟨?_, ⟨5, rfl⟩, ⟨4, rfl⟩⟩
  ext a
  simp [vwfResult, vwfSZ, vwfNullary, VWF.reads, c0, cN]

/-- The input in `F2` still reads as `S(Z)`. -/
theorem input_reads : Nonempty (VWF decls SFin ρf c0 tNat (cN 2)) :=
  ⟨vwfSZ SFin ρf ⟨1, rfl⟩ ⟨0, rfl⟩⟩

/-! ### Type safety (`thm_type_safety`, via `TypableAt.initial`, `TypableAt.final`) -/

/-- The initial configuration `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` is well formed
at the result type `Nat` (lem:initial-cfgwf, read off thm:type-safety), from
`admitted` and the zero cursor. -/
theorem safe_initial : CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tNat :=
  typableAt.initial admitted (hzero _)

/-- thm:type-safety at `run`: the configuration it reaches extends `Θ_{P;b}`,
is well formed at `Nat`, and, being a value, is final. -/
theorem safe_final : Theta.Ext (programTheta P b) ΘF ∧
    CfgWF P.decls P.funs ΘF b SFin MF vFin tNat ∧ vFin.IsVal :=
  typableAt.final admitted (hzero _) run trivial

/-! ### Rejection by the fixed-environment judgment (`SoCal.Legacy`) -/

/-- No T-Program derivation of the fixed-environment judgment `Legacy.HasType` exists, at
any outputs and located type: the fixed-environment T-FunctionDef types `f`'s body to the
output allocation environment `bootA R0 L0`, whose only key is `R0`, while the
body's `letregion R3` adds the key `R3`, which no fixed-environment rule removes
(`LegacyRejection.typable_fun_letregion`). -/
theorem legacy_untypable : ¬ Legacy.Typable P b := by
  intro h
  have := LegacyRejection.typable_fun_letregion h (fd := fd) (by simp) (by
    simp [fd, body, caseE, bodyS, eZ, scratch, Findings.CaseLetregion.Expr.ClausesNonempty,
      Findings.CaseLetregion.Pat.listClausesNonempty, Findings.CaseLetregion.Pat.ClausesNonempty])
    rR3 (by simp [fd, body, caseE, bodyS, eZ, scratch, Expr.regionBinders, Pat.regionBinders])
  simp [fd, schC, rR3, rR0, Loc.root] at this

/-- Rejected by the fixed-environment source-admission predicate `Legacy.Admitted`,
whose last conjunct is `Legacy.Typable` (`legacy_untypable`). -/
theorem legacy_rejected : ¬ Legacy.Admitted P b := fun h => legacy_untypable h.2.2.2

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L23.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L23.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 23 steps; its final
store `SFin` (`final_store`) has 6 events in all, writes no address twice, has these events at `R`
(the bootstrap region; the others are in the regions the run allocated), and reads `S(Z)` from `R.ε`
(`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore P b 23 6
    [(⟨⟨rR, []⟩, 1⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)]
    (.node kS [.node kZ []]) :=
  ⟨c0, hzero _, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L23.type-safety`: `thm_type_safety` from the initial configuration. -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted (hzero _)

end claims

end SoCal.Examples.Legal.L23

/-
I09 (illegal: `¬ Typable`, at every bootstrap): two branches with no common
located type.

Purpose. T-Case checks every clause at one and the same output triple
`A';N';U'` and one and the same located type `τ̂`, "which is what forces every
branch to produce the same output triple and the same result type"
(the formalism document, Section "Patterns and Case"). Here the scrutinee `y` lives in
a local region `R2`; the `Z` branch writes the bootstrap location, `Z L^R []`,
of located type `Nat@L^R`, and the `S` branch does not write it but returns the
scrutinee, of located type `Nat@L2^R2`. A branch that does not write `L^R`
cannot be typed at `Nat@L^R` (no value at `L^R` exists before it is written),
so no single `τ̂` serves both clauses. The proof reads the located type off each
clause's body (T-DataConstructor for the first, T-Var for the second) and
compares the two; it holds at every environment, output triple and located
type (`untypable`).

Listing: generated on its page from `mechanization/examples/programs/I09.P.program.json` (variant `P`) (type `Nat` = `tNat`; constructors `Z` = `kZ`, `S` = `kS`; atoms `L` =
`aL`, `L2` = `aL2`, `L3` = `aL3`; regions `R` = `rR`, `R2` = `rR2`; variables
`y` = `vy`, `z` = `vz`). The program data are generated into `SoCal.Examples.Programs.I09_P`.

Pairing: none checked. (Replacing the `S` branch by `Z L^R []` gives two
branches of the same located type and output triple; that variant is not
proved typable here.)

Classification: illegal, `¬ Typable P b` (T-Case: the clause premises share one
located type `τ̂`; clause `Z` forces `τ̂ = Nat@L^R`, clause `S` forces
`τ̂ = Nat@L2^R2`). Proved for every environment (`untypable`), hence at every
bootstrap (`rejected_all`).

A second program `Pout` in this file (see its section) is the output-triple
counterpart: both branches return `y : Nat@L^R`, but one wraps it in
`letregion R3 : Nat in y`, so only one clause binds `R3`. T-LetRegion removes
`R3` from its output allocation environment and masks it out of its output
consumable set, so both clauses of `Pout` conclude at the `case`'s input triple
and `Pout` is admitted: `typable_out : Typable Pout b`,
`admitted_out : Admitted Pout b`. The rejection of `P` reads only the clauses'
located types.
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I09_P
import SoCal.Examples.Programs.I09_Pout

namespace SoCal.Examples.Illegal.I09

open SoCal SoCal.Examples

/-- Inversion of T-Var: a variable is typed at the located type `Γ` gives it. -/
theorem var_inv {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : Judg} (D : HasType DD FD Θ J)
    {x : Var} (he : J.e = .val (.var x)) : J.Γ x = some J.t := by
  cases D <;> cases he
  assumption

/-- Inversion of T-DataConstructor: a write is typed at its destination. -/
theorem datacon_loc {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : Judg}
    (D : HasType DD FD Θ J) {K : Con} {l : Loc} {vs : List Val} (he : J.e = .datacon K l vs) :
    J.t.loc = l := by
  cases D <;> cases he
  rfl

/-- The `Z` clause is typed only at a located type at `L^R`. -/
theorem clauseZ_loc {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : PJudg}
    (D : PatType DD FD Θ J) (hp : J.pat = pats[0]) : J.t.loc = Loc.root aL rR := by
  cases D with
  | tPat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D =>
    cases hp
    exact datacon_loc D rfl

/-- The `S` clause is typed only at `y`'s located type, when `y` is bound to
`Nat@L2^R2`. -/
theorem clauseS_loc {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : PJudg}
    (D : PatType DD FD Θ J) (hp : J.pat = pats[1])
    (hy : J.Γ vy = some ⟨tNat, Loc.root aL2 rR2⟩) : J.t = ⟨tNat, Loc.root aL2 rR2⟩ := by
  cases D with
  | tPat _ _ Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D =>
    cases hp
    have h := var_inv D rfl
    have hy' : Γ vy = some ⟨tNat, Loc.root aL2 rR2⟩ := hy
    simp only [TEnv.extend] at h
    rw [Function.update_of_ne (by decide), hy'] at h
    exact (Option.some.inj h).symm

/-- The `case` is untypable at every environment where `y : Nat@L2^R2`, at any
output triple and located type. -/
theorem case_untypable {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet}
    {C : CEnv} {A A' : AEnv} {N U N' U' : LocSet} {t : LTy}
    (hy : Γ vy = some ⟨tNat, Loc.root aL2 rR2⟩)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .case (.var vy) pats, t⟩) : False := by
  cases D with
  | tCase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dpat =>
    have h0 := clauseZ_loc (Dpat ⟨0, by simp [pats]⟩) rfl
    have h1 := clauseS_loc (Dpat ⟨1, by simp [pats]⟩) rfl hy
    simp only at h0 h1
    rw [h1] at h0
    exact absurd h0 (by decide)

/-- No judgment types the main expression, at any environments, outputs and
located type. -/
theorem untypable {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet}
    {C : CEnv} {A A' : AEnv} {N U N' U' : LocSet} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', main, t⟩) : False := by
  cases D with
  | tRegion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D =>
    cases D with
    | tStart =>
      rename_i D
      cases D with
      | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₂ => exact case_untypable (by simp) D₂

/-- No T-Program derivation exists at any bootstrap data. -/
theorem rejected_all : ∀ b : Boot, ¬ Typable P b := by
  intro b h
  obtain ⟨_, _, _, _, _, _, ⟨D⟩⟩ := h.main
  exact untypable D

/-- No T-Program derivation exists at `b`, for any output triple and located
type. -/
theorem rejected : ¬ Typable P b := rejected_all b

/-! ### Second program: same located type, different output triples

Both branches return `y : Nat@L^R`, so they agree on the located type; the `Z`
branch wraps its value in a local region, `letregion R3 : Nat in y`, while the
`S` branch (T-Var) outputs its input environment, where `R3` is fresh.
T-LetRegion concludes at `A''.remove R3`, not at its body's output allocation
environment (which holds `R3 ↦ φ`), and masks `R3` out of its consumable set:
both clauses conclude at their input triple, and the program is typable and
admitted (`typable_out`, `admitted_out`). The skeleton is the witness program
`P2`'s.

Its listing is generated on the page from `mechanization/examples/programs/I09.Pout.program.json`
(variant `Pout`; atom `L1` = `aL1`, region `R3` = `rR3`, variable `x` = `vx`; the rest as above),
its data into `SoCal.Examples.Programs.I09_Pout`. -/

/-- Inversion of T-Pattern: the branch is typed at the clause's own input and
output allocation environments and located type (at an extended `Γ` and `Σ`). -/
theorem pat_inv {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : PJudg}
    (D : PatType DD FD Θ J) {K : Con} {bs : List (Var × LTy)} {e : Expr}
    (hp : J.pat = .mk K bs e) :
    ∃ (Γ' : TEnv) (Sg' : LocSet),
      Nonempty (HasType DD FD Θ ⟨Γ', Sg', J.C, J.A, J.N, J.U, J.A', J.N', J.U', e, J.t⟩) := by
  cases D with
  | tPat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D =>
    cases hp
    exact ⟨_, _, ⟨D⟩⟩

/-- A value is typed at an unchanged allocation environment (T-Var,
T-Concrete-Loc). -/
theorem val_out {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : Judg} (D : HasType DD FD Θ J)
    {v : Val} (he : J.e = .val v) : J.A' = J.A := by
  cases D <;> cases he <;> rfl

/-- T-LetRegion around a value: the region is fresh for the input allocation
environment, and the output is the input with `R ↦ φ` inserted and then
removed, which is the input.

T-LetRegion concludes at `A''.remove R` (scope masking), so the output is
`(J.A.insertUnstarted R).remove R`, which equals `J.A` because `R` is
fresh. -/
theorem region_val_out {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : Judg}
    (D : HasType DD FD Θ J) {R : Region} {τ : Ty} {v : Val} (he : J.e = .letregion R τ (.val v)) :
    J.A R = none ∧ J.A' = J.A := by
  cases D with
  | tRegion _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfresh D =>
    cases he
    have hA := hfresh.2.2.2.1
    simp only [AEnv.regionsOcc, Set.mem_ofPred_eq, Option.not_isSome_iff_eq_none] at hA
    refine ⟨hA, ?_⟩
    have hv := val_out D rfl
    simp only at hv
    simp only
    rw [hv]
    funext R'
    by_cases h : R' = R
    · subst h; simp [AEnv.remove, hA]
    · simp [AEnv.remove, AEnv.insertUnstarted, Function.update_of_ne h]
  | _ => cases he

/-- T-LetRegion around a variable, at a region `R ∉ dom Θ` fresh for the
environments: the outputs are the inputs (the body's `R ↦ φ` and its empty
contribution to `U` are masked). -/
noncomputable def regionVar {DD : Decls} {FD : List FunDecl} {Θ : Theta} (Γ : TEnv) (Sg : LocSet)
    (C : CEnv) (A : AEnv) (N U : LocSet) (R : Region) (τ : Ty) (x : Var) (τx τR : Ty) (l : Loc)
    (hdom : Θ R = none) (hfresh : RegionFreshEnvs R Γ Sg C A N U)
    (hΓ : Γ x = some ⟨τx, l⟩) (hS : l ∈ Sg) (hR : Θ l.pos.region = some τR)
    (hτ : TypeAt DD τR l.pos.path τx) :
    HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .letregion R τ (.val (.var x)), ⟨τx, l⟩⟩ := by
  have hne : R ≠ l.pos.region := fun h => by rw [h, hR] at hdom; cases hdom
  have hA0 : A R = none := by
    have h := hfresh.2.2.2.1
    simpa [AEnv.regionsOcc, Option.isSome_iff_ne_none] using h
  have hA : (A.insertUnstarted R).remove R = A := by
    funext R'
    by_cases h : R' = R
    · subst h; simp [AEnv.remove, hA0]
    · simp [AEnv.remove, AEnv.insertUnstarted, Function.update_of_ne h]
  have hU : {l | l ∈ U ∧ l.pos.region ≠ R} = U := by
    ext l'
    exact ⟨fun h => h.1, fun h => ⟨h, fun hr => hfresh.2.2.2.2.2 ⟨l', h, hr⟩⟩⟩
  have D := HasType.tRegion (DD := DD) (FD := FD) Γ Sg C A N U _ N U R τ _ ⟨τx, l⟩ hdom hfresh
    (HasType.tVar _ _ _ _ _ _ x τx τR l hΓ hS
      (by rw [Function.update_of_ne (Ne.symm hne)]; exact hR) hτ)
    hne (fun l' hl' hr => hfresh.2.2.2.2.1 ⟨l', hl', hr⟩)
    (fun l' hl' hr => absurd ⟨l', hl', hr⟩ hfresh.2.2.2.2.2)
  rw [hA, hU] at D
  exact D

/-! #### `Pout` is typable

The facts below repeat those of the adequacy witness (`SoCal.Witness`,
Program 2), whose derivation this one extends at the `Z` clause; the witness
module is not imported (it depends on the safety development). -/

def ρ0 : Pos := ⟨rR, []⟩

@[simp] theorem Pout_decls : Pout.decls = decls := rfl
@[simp] theorem Pout_funs : Pout.funs = [] := rfl
@[simp] theorem Pout_main : Pout.main = mainOut := rfl
@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔ τ = tNat ∧ ((K = kZ ∧ τs = []) ∨ (K = kS ∧ τs = [tNat])) := by
  simp [InCtors, decls, eq_comm, and_comm]

theorem not_inFac (κ : Key) : ¬ InFac decls tNat κ := by
  rintro ⟨τs, τj, hK, -, hj, hne⟩
  rw [inCtors_iff] at hK
  rcases hK with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · simp at hj
  · exact hne (List.mem_singleton.1 (List.mem_of_getElem? hj))

theorem pathOf_iff (π : Path) : PathOf decls tNat π ↔ π = [] := by
  constructor
  · rintro (_ | ⟨_, _, _, _, h, _, _⟩)
    · rfl
    · exact absurd h (not_inFac _)
  · rintro rfl; exact .nil _

theorem wfDecl : WfDecl decls where
  names_unique := by decide
  complete := by
    intro d hd K τs hK τ' hτ'
    simp [decls] at hd; subst hd
    simp at hK
    rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp at hτ'
    · simp at hτ'; subst hτ'; exact ⟨_, List.mem_singleton_self _, rfl⟩
  ordered := by
    intro d hd K τs hK
    simp [decls] at hd; subst hd
    simp at hK
    refine ⟨0, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · intro j _ h; simp at h
    · intro j _ h; simp at h; subst h; rfl
  acyclic := by
    intro τ h
    have : ∀ a c, Packs decls a c → False := by
      rintro a c ⟨K, τs, hK, hc, hne⟩
      rw [inCtors_iff] at hK
      rcases hK with ⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · simp at hc
      · exact hne (List.mem_singleton.1 hc)
    cases h with
    | single h => exact this _ _ h
    | tail _ h => exact this _ _ h
  inhabited := by
    intro d hd; simp [decls] at hd; subst hd; simp

/-- `B(Pout; b)` is the bootstrap pair only (no functions, and no `letregion`
family). -/
theorem brelOut_iff {R : Region} {τ : Ty} : BRel Pout b R τ ↔ R = rR ∧ τ = tNat := by
  simp [BRel, Pout, b]

theorem hconsOut : ConsistentAnnotations Pout b := by
  intro R τ₁ τ₂ h₁ h₂
  rw [(brelOut_iff.1 h₁).2, (brelOut_iff.1 h₂).2]

theorem hΘ : programTheta Pout b rR = some tNat := programTheta_boot hconsOut

theorem theta_iff {R : Region} {τ : Ty} : programTheta Pout b R = some τ ↔ R = rR ∧ τ = tNat := by
  constructor
  · intro h; exact brelOut_iff.1 (brel_of_programTheta h)
  · rintro ⟨rfl, rfl⟩; exact hΘ

/-- `R3 ∉ dom Θ_{Pout;b}`: T-LetRegion's premise `hdom` holds. -/
theorem hΘ3 : programTheta Pout b rR3 = none := by
  cases h : programTheta Pout b rR3 with
  | none => rfl
  | some τ => exact absurd (theta_iff.1 h).1 (by decide)

theorem typeAt_iff {π : Path} {τ : Ty} : TypeAt decls tNat π τ ↔ π = [] ∧ τ = tNat := by
  constructor
  · rintro (_ | ⟨_, _, _, _, _, h, _, _⟩)
    · exact ⟨rfl, rfl⟩
    · exact absurd h (not_inFac _)
  · rintro ⟨rfl, rfl⟩; exact .nil _

theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta Pout b) R π ↔ R = rR ∧ π = [] := by
  simp [RegPath, theta_iff, pathOf_iff]

theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta Pout b) R π π' ↔ R = rR ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨rfl, rfl⟩ := theta_iff.1 h1
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _).1 h3
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨tNat, tNat, [], hΘ, .nil _, .nil _, rfl⟩

attribute [local simp] regPath_iff inDesc_iff typeAt_iff pathOf_iff theta_iff hΘ

theorem inC_S : InCtors decls tNat kS [tNat] := (inCtors_iff _ _ _).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
theorem inC_Z : InCtors decls tNat kZ [] := (inCtors_iff _ _ _).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

@[simp] theorem nf_S : numFactored [tNat] tNat = 0 := by decide
@[simp] theorem nf_Z : numFactored [] tNat = 0 := rfl

local macro "wsimp" : tactic => `(tactic| simp [ρ0, Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, Function.update_apply, InFieldLinks, LocExpr.IsAdvField, aL, aL1,
  aL3, rR, rR3, Loc.mk.injEq, Pos.mk.injEq, AtomFreshEnvs, RegionFreshEnvs, TEnv.atoms,
  TEnv.regions, LocSet.atoms, LocSet.regions, CEnv.atoms, CEnv.regions, AEnv.atoms,
  AEnv.regionsOcc, locAtoms, locRegions, LocExpr.locs, LocExpr.bareRegions, AObs] )

/-- The `case` of `Pout`, at any environments where `y : Nat@L^R`, `L^R ∈ Σ`,
the clause binder's atom `L3` is fresh and `R3` is fresh: both clauses conclude
at the input triple. -/
noncomputable def caseOutDeriv (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
    (hΓ : Γ vy = some ⟨tNat, Loc.root aL rR⟩) (hS : Loc.root aL rR ∈ Sg)
    (hfresh : AtomFreshEnvs aL3 Γ Sg C A N U) (hfreshR : RegionFreshEnvs rR3 Γ Sg C A N U) :
    HasType decls [] (programTheta Pout b)
      ⟨Γ, Sg, C, A, N, U, A, N, U, .case (.var vy) patsOut, ⟨tNat, Loc.root aL rR⟩⟩ :=
  HasType.tCase Γ Sg C A N U A N U (.var vy) tNat (Loc.root aL rR) patsOut ⟨tNat, Loc.root aL rR⟩
    (HasType.tVar _ _ _ _ _ _ vy tNat tNat _ hΓ hS hΘ (.nil _))
    (by decide)
    (fun K' τs' h => by
      rw [inCtors_iff] at h
      rcases h with ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
      · exact ⟨_, List.mem_cons_self .., rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩)
    (fun i => match i with
      | ⟨0, _⟩ =>
        PatType.tPat tNat (Loc.root aL rR) Γ Sg C A N U A N U kZ []
          (.letregion rR3 tNat (.val (.var vy)))
          ⟨tNat, Loc.root aL rR⟩ [] inC_Z rfl (fun i hi => absurd hi (by simp)) (by simp)
          List.nodup_nil List.nodup_nil (by simp)
          (regionVar _ _ _ _ _ _ rR3 tNat vy tNat tNat _ hΘ3 (by simpa [TEnv.extend] using hfreshR)
            (by simpa [TEnv.extend] using hΓ) (Or.inl hS) hΘ (.nil _))
      | ⟨1, _⟩ =>
        PatType.tPat tNat (Loc.root aL rR) Γ Sg C A N U A N U kS [(vz, ⟨tNat, Loc.root aL3 rR⟩)]
          (.val (.var vy)) ⟨tNat, Loc.root aL rR⟩ [tNat] inC_S rfl
          (fun i hi _ => by
            simp at hi; subst hi; simp [Loc.root])
          (by simpa [Loc.root] using hfresh) (by simp) (by simp)
          (by simp [Loc.root, aL, aL3])
          (HasType.tVar _ _ _ _ _ _ vy tNat tNat _
            (by simpa [TEnv.extend, Function.update_apply, vy, vz] using hΓ)
            (Or.inl hS) hΘ (.nil _))
      | ⟨n + 2, h⟩ => absurd h (by simp [patsOut]))

/-- Every atom a family holds is `L` or `L1`. -/
def GoodFam (F : Path → Option Atom) : Prop := ∀ π a, F π = some a → a = aL ∨ a = aL1

theorem goodFam_const : GoodFam (constFam decls (programTheta Pout b) rR aL) := by
  intro π a h; unfold constFam at h; split_ifs at h; cases h; exact Or.inl rfl

theorem goodFam_fdu {F : Path → Option Atom} {L : Atom} (hF : GoodFam F) (hL : L = aL ∨ L = aL1) :
    GoodFam (famDescUpdate decls (programTheta Pout b) F rR [] L) := by
  intro π a h; unfold famDescUpdate at h; split_ifs at h
  · cases h; exact hL
  · exact hF π a h

/-- `Pout` is typable at `b`: the `Z` clause's `letregion R3 : Nat in y` is
typed by T-LetRegion, whose masked outputs are the clause's input triple, the
`S` clause's outputs: T-LetRegion concludes at `A''.remove R3` and masks `R3`
out of `U'`, so the two clauses share one output triple. -/
theorem typable_out : Typable Pout b := by
  refine ⟨_, _, _, _, ⟨ProgType.tProg _ _ _ _ tNat wfDecl (fun i => absurd i.2 (by simp))
    List.nodup_nil
    ⟨by simp, by simp [mainOut, patsOut, Expr.locvals, Val.locvals, Pat.listLocvals, Pat.locvals]⟩
    hΘ
    (HasType.tAdvTags (fun _ => none) ∅
      (Function.update (fun _ => none) (Loc.root aL rR) (some (.start rR tNat)))
      (bootA Pout.decls (programTheta Pout b) rR aL) (rootFamily Pout.decls (programTheta Pout b) aL rR) ∅
      _ _ _ aL1 aL aL ρ0 kS tNat tNat [tNat] (constFam Pout.decls (programTheta Pout b) rR aL) _
      ⟨tNat, Loc.root aL rR⟩
      (by wsimp) (by wsimp) hΘ (.nil _) inC_S (by decide)
      ⟨rfl, by wsimp, 0, fun _ => aL, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
      ⟨by omega, rfl, fun _ => aL, rfl, rfl, fun k h1 h2 => absurd h2 (by simp; omega)⟩
      (fun κ π' h => absurd ((pathOf_iff _).1 h) (by simp))
      ?hfresh ?hN'' (by wsimp) (by wsimp)
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vx tNat (Loc.root aL1 rR) _ _ _
        (HasType.tData _ _ _ _ _ _ kZ aL1 ρ0 [] tNat tNat [] (fun _ => aL1) (fun _ => aL1)
          (famDescUpdate Pout.decls (programTheta Pout b)
            (constFam Pout.decls (programTheta Pout b) rR aL) rR [] aL1)
          inC_Z hΘ (.nil _) rfl rfl
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun h => absurd h (by simp))
          (fun k h1 h2 => absurd h2 (by simp; omega))
          (by wsimp) (by wsimp)
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun π' h hne => absurd ((pathOf_iff _).1 h) hne)
          ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun t ht => absurd ht (by simp))
          (by wsimp)
          (fun j => absurd j.2 (by simp))
          (fun t => absurd t.2 (by simp)))
        (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vy tNat (Loc.root aL rR) _ _ _
          (HasType.tData _ _ _ _ _ _ kS aL ρ0 [.var vx] tNat tNat [tNat] (fun _ => aL) (fun _ => aL1)
            (famDescUpdate Pout.decls (programTheta Pout b)
              (famDescUpdate Pout.decls (programTheta Pout b)
                (constFam Pout.decls (programTheta Pout b) rR aL) rR [] aL1) rR [] aL1)
            inC_S hΘ (.nil _) rfl rfl
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun _ => by wsimp)
            (fun k h1 h2 => absurd h2 (by simp; omega))
            (by wsimp) (by wsimp)
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun π' h hne => absurd ((pathOf_iff _).1 h) hne)
            ⟨fun _ => by wsimp, fun h => absurd h (by simp)⟩
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun t ht => by wsimp)
            (by wsimp)
            (fun j => absurd j.2 (by simp))
            (fun t => match t with
              | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vx tNat tNat (Loc.root aL1 rR) (by simp)
                    (by simp) hΘ (.nil _)
              | ⟨n + 1, h⟩ => absurd h (by simp)))
          (caseOutDeriv _ _ _ _ _ _ (by simp [vx, vy]) (by simp) ?hfresh3 ?hfreshR3))))
    ?hdisch ?hroot⟩⟩
  case hN'' => wsimp
  case hdisch => ext ⟨a, r, p⟩; simp only [b_R, b_L]; wsimp; intro h1 h2 h3; simp [h1, h2, h3]
  case hfresh3 =>
    refine ⟨?_, by wsimp, ?_, ?_, ?_, by wsimp⟩
    · rintro ⟨x, t, h, he⟩
      simp only [Function.update_apply] at h
      split_ifs at h <;> cases h <;> simp [Loc.root, aL, aL1, aL3] at he
    · rintro ⟨l, le, h, he⟩
      simp only [Function.update_apply] at h
      split_ifs at h with h1 h2 <;> cases h
      · subst h1; simp [locAtoms, LocExpr.locs, aL, aL1, aL3] at he
      · subst h2; simp [locAtoms, LocExpr.locs, Loc.root, aL, aL3] at he
    · rintro ⟨R, F, π, hA, hF⟩
      simp only [AEnv.set, bootA, Function.update_apply] at hA
      split_ifs at hA <;> cases hA <;>
        simpa [aL, aL1, aL3] using ((by first
          | exact goodFam_fdu (goodFam_fdu (goodFam_fdu goodFam_const (.inr rfl)) (.inr rfl)) (.inl rfl)
          | exact goodFam_fdu (goodFam_fdu goodFam_const (.inr rfl)) (.inr rfl)
          | exact goodFam_const : GoodFam _) π _ hF)
    · rintro ⟨l, hl, he⟩
      simp [rootFamily] at hl
      rcases hl with ⟨⟨h1, -⟩, -⟩
      rcases h1 with h1 | h1 <;> (rw [h1.1] at he; simp [aL, aL1, aL3] at he)
  case hfreshR3 =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x, t, h, he⟩
      simp only [Function.update_apply] at h
      split_ifs at h <;> cases h <;> simp [Loc.root, rR, rR3] at he
    · rintro ⟨l, hl, he⟩
      simp at hl
      rcases hl with rfl | rfl <;> simp [Loc.root, rR, rR3] at he
    · rintro ⟨l, le, h, he⟩
      simp only [Function.update_apply] at h
      split_ifs at h with h1 h2 <;> cases h
      · subst h1; simp_all [locRegions, LocExpr.locs, LocExpr.bareRegions, ρ0, rR, rR3]
      · subst h2; simp_all [locRegions, LocExpr.locs, LocExpr.bareRegions, Loc.root, rR, rR3]
    · intro h
      simp only [AEnv.regionsOcc, Set.mem_ofPred_eq, AEnv.set, bootA, Function.update_apply] at h
      split_ifs at h <;> simp_all [ρ0, rR, rR3]
    · rintro ⟨l, hl, he⟩
      simp [rootFamily] at hl
      rcases hl with ⟨⟨h1, -⟩, -⟩
      rcases h1 with h1 | h1 <;> (rw [h1.2.1] at he; simp [ρ0, rR, rR3] at he)
    · rintro ⟨l, hl, he⟩
      simp at hl
      rcases hl with rfl
      simp [ρ0, rR, rR3] at he
  case hfresh =>
    refine ⟨by wsimp, by wsimp, by wsimp, ?_, ?_, by wsimp⟩
    · rintro ⟨R, F, π, hA, hF⟩
      unfold bootA at hA
      split_ifs at hA
      cases hA
      unfold constFam at hF
      split_ifs at hF
      simp [aL, aL1] at hF
    · rintro ⟨l, hl, he⟩
      simp [rootFamily] at hl
      rw [hl.1] at he
      simp [aL, aL1] at he
  case hroot => wsimp

/-- `Pout` is admitted at `b` (its typing is `typable_out`). -/
theorem admitted_out : Admitted Pout b := by
  refine ⟨hconsOut, ?_, ?_, typable_out⟩
  · unfold DeclaredAnnotations; decide
  · unfold SinglyBound; decide

end SoCal.Examples.Illegal.I09

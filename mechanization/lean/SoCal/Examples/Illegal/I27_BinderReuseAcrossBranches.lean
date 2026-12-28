/-
I27 (illegal: `¬ SinglyBound` only; typable): one clause-binder atom bound in
two branches of a `case`.

Purpose. Two clauses of one `case` bind their fields at the same atom `L3`.
Each clause's freshness premise (T-Pattern's `AtomFreshEnvs`) is local to that
clause and holds at both, so the program has a T-Program derivation
(`typable`); its region annotations are consistent and declared (`hcons`,
`hdecl`). It violates def:singlybound, uniqueness: every atom binder of the
program is listed once in `atomBinders(e) ++ … ++ [L_b]`, and `L3` is listed
twice. So the program is rejected by the source hypothesis `SinglyBound` of
`thm_type_safety` ALONE (`only_singlybound`: `¬ Admitted P b` although the
other three conditions hold). Since def:cfgwf asks `SinglyBound` of the
running term itself, the initial configuration is not `CfgWF` at any `Θ`
(`initial_not_wf`). Renaming the `B` clause's binder to a fresh `L4` would
restore uniqueness. (Intuitively only one branch is taken at run time, so the reuse is
harmless to a run; the restriction is the document's global uniqueness
convention, on which the metatheory relies. No claim about this program's runs
is proved here.)

Listing: generated on its page from `mechanization/examples/programs/I27.program.json` (types `T` = `tT`; constructors `E` = `kE`, `A` = `kA`, `B` = `kB`;
variables `x` = `vx`, `y` = `vy`, `z` = `vz`, `w` = `vw`; atoms `L` = `aL`,
`L1` = `aL1`, `L3` = `aL3`; region `R` = `rR`). The program data are generated into `SoCal.Examples.Programs.I27`.

Classification: illegal, `¬ SinglyBound P.main P.funs b.L b.R` (def:singlybound,
uniqueness), with `Typable P b`, `ConsistentAnnotations P b` and
`DeclaredAnnotations P b` all proved; `∀ Θ c₀ τ, ¬ CfgWF` at the initial
configuration.
-/
import SoCal.Examples.Common
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.I27

namespace SoCal.Examples.Illegal.I27

open SoCal SoCal.Examples

def ρ0 : Pos := ⟨rR, []⟩

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [] := rfl
@[simp] theorem P_main : P.main = main := rfl
@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tT := rfl

/-! ### The rejection -/

/-- The atom binders of the main expression: `L1` (the `letloc`), then `L3`
twice (the `A` and `B` clauses). -/
theorem atomBinders_main : P.main.atomBinders.map Prod.fst = [aL1, aL3, aL3] := by
  simp [main, body, pats, Expr.atomBinders, Pat.listAtomBinders, Pat.atomBinders, Loc.root]

theorem rejected : ¬ SinglyBound P.main P.funs b.L b.R := by
  rintro ⟨h, -⟩
  rw [atomBinders_main] at h
  revert h; decide

/-! ### Datatype facts -/

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔
      τ = tT ∧ ((K = kE ∧ τs = []) ∨ (K = kA ∧ τs = [tT]) ∨ (K = kB ∧ τs = [tT])) := by
  simp [InCtors, decls, eq_comm, and_comm]

theorem not_inFac (κ : Key) : ¬ InFac decls tT κ := by
  rintro ⟨τs, τj, hK, -, hj, hne⟩
  rw [inCtors_iff] at hK
  rcases hK with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · simp at hj
  · exact hne (List.mem_singleton.1 (List.mem_of_getElem? hj))
  · exact hne (List.mem_singleton.1 (List.mem_of_getElem? hj))

theorem pathOf_iff (π : Path) : PathOf decls tT π ↔ π = [] := by
  constructor
  · rintro (_ | ⟨_, _, _, _, h, _, _⟩)
    · rfl
    · exact absurd h (not_inFac _)
  · rintro rfl; exact .nil _

theorem typeAt_iff {π : Path} {τ : Ty} : TypeAt decls tT π τ ↔ π = [] ∧ τ = tT := by
  constructor
  · rintro (_ | ⟨_, _, _, _, _, h, _, _⟩)
    · exact ⟨rfl, rfl⟩
    · exact absurd h (not_inFac _)
  · rintro ⟨rfl, rfl⟩; exact .nil _

theorem wfDecl : WfDecl decls where
  names_unique := by decide
  complete := by
    intro d hd K τs hK τ' hτ'
    simp [decls] at hd; subst hd
    simp at hK
    rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp at hτ'
    · simp at hτ'; subst hτ'; exact ⟨_, List.mem_singleton_self _, rfl⟩
    · simp at hτ'; subst hτ'; exact ⟨_, List.mem_singleton_self _, rfl⟩
  ordered := by
    intro d hd K τs hK
    simp [decls] at hd; subst hd
    simp at hK
    refine ⟨0, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · intro j _ h; simp at h
    · intro j _ h; simp at h; subst h; rfl
    · intro j _ h; simp at h; subst h; rfl
  acyclic := by
    intro τ h
    have : ∀ a c, Packs decls a c → False := by
      rintro a c ⟨K, τs, hK, hc, hne⟩
      rw [inCtors_iff] at hK
      rcases hK with ⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · simp at hc
      · exact hne (List.mem_singleton.1 hc)
      · exact hne (List.mem_singleton.1 hc)
    cases h with
    | single h => exact this _ _ h
    | tail _ h => exact this _ _ h
  inhabited := by
    intro d hd; simp [decls] at hd; subst hd; simp

theorem inC_E : InCtors decls tT kE [] := (inCtors_iff _ _ _).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
theorem inC_A : InCtors decls tT kA [tT] := (inCtors_iff _ _ _).2 ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
theorem inC_B : InCtors decls tT kB [tT] := (inCtors_iff _ _ _).2 ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

@[simp] theorem nf_self : numFactored [tT] tT = 0 := by decide
@[simp] theorem nf_E : numFactored [] tT = 0 := rfl

/-! ### The other three conditions of `Admitted` -/

theorem hcons : ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  simp [BRel, P, main, body, pats, b, Expr.letregions, Pat.listLetregions, Pat.letregions]
    at h₁ h₂
  rw [h₁.2, h₂.2]

theorem hdecl : DeclaredAnnotations P b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P, main, body, pats, Expr.letregions, Pat.listLetregions, Pat.letregions]
  · simp [P, main, body, pats, Expr.starts, LocExpr.starts, Pat.listStarts, Pat.starts]
  · simp [P]
  · exact ⟨_, List.mem_singleton_self _, rfl⟩

theorem hΘ : programTheta P b rR = some tT := programTheta_boot hcons

theorem theta_iff {R : Region} {τ : Ty} : programTheta P b R = some τ ↔ R = rR ∧ τ = tT := by
  constructor
  · intro h
    have := brel_of_programTheta h
    simpa [BRel, P, main, body, pats, b, Expr.letregions, Pat.listLetregions, Pat.letregions]
      using this
  · rintro ⟨rfl, rfl⟩; exact hΘ

theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P b) R π ↔ R = rR ∧ π = [] := by
  simp [RegPath, theta_iff, pathOf_iff]

theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P b) R π π' ↔ R = rR ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨rfl, rfl⟩ := theta_iff.1 h1
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _).1 h3
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨tT, tT, [], hΘ, .nil _, .nil _, rfl⟩

attribute [local simp] regPath_iff inDesc_iff typeAt_iff pathOf_iff theta_iff hΘ

local macro "wsimp" : tactic => `(tactic| simp [ρ0, Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, Function.update_apply, InFieldLinks, LocExpr.IsAdvField, aL, aL1,
  aL3, rR, Loc.mk.injEq, Pos.mk.injEq, AtomFreshEnvs, TEnv.atoms, LocSet.atoms, CEnv.atoms,
  AEnv.atoms, locAtoms, LocExpr.locs, AObs] )

/-! ### The T-Program derivation -/

/-- The `case`, at any environments where `y : T@L^R`, `L^R ∈ Σ` and `L3` is
fresh: each binding clause's freshness premise is checked at the same
environments, separately. -/
noncomputable def caseDeriv (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
    (hΓ : Γ vy = some ⟨tT, Loc.root aL rR⟩) (hS : Loc.root aL rR ∈ Sg)
    (hfresh : AtomFreshEnvs aL3 Γ Sg C A N U) :
    HasType P.decls P.funs (programTheta P b)
      ⟨Γ, Sg, C, A, N, U, A, N, U, .case (.var vy) pats, ⟨tT, Loc.root aL rR⟩⟩ :=
  HasType.tCase Γ Sg C A N U A N U (.var vy) tT (Loc.root aL rR) pats ⟨tT, Loc.root aL rR⟩
    (HasType.tVar _ _ _ _ _ _ vy tT tT _ hΓ hS hΘ (.nil _))
    (by decide)
    (fun K' τs' h => by
      rw [P_decls, inCtors_iff] at h
      rcases h with ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
      · exact ⟨_, List.mem_cons_self .., rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
          rfl⟩)
    (fun i => match i with
      | ⟨0, _⟩ =>
        PatType.tPat tT (Loc.root aL rR) Γ Sg C A N U A N U kE [] (.val (.var vy))
          ⟨tT, Loc.root aL rR⟩ [] inC_E rfl (fun i hi => absurd hi (by simp)) (by simp)
          List.nodup_nil List.nodup_nil (by simp)
          (HasType.tVar _ _ _ _ _ _ vy tT tT _ (by simpa [TEnv.extend] using hΓ)
            (Or.inl hS) hΘ (.nil _))
      | ⟨1, _⟩ =>
        PatType.tPat tT (Loc.root aL rR) Γ Sg C A N U A N U kA [(vz, ⟨tT, ⟨aL3, ρ0⟩⟩)]
          (.val (.var vy)) ⟨tT, Loc.root aL rR⟩ [tT] inC_A rfl
          (fun i hi _ => by
            simp at hi; subst hi; simp [Loc.root, ρ0])
          (by simpa using hfresh) (by simp) (by simp)
          (by simp [Loc.root, ρ0, aL, aL3])
          (HasType.tVar _ _ _ _ _ _ vy tT tT _
            (by simpa [TEnv.extend, Function.update_apply, vy, vz] using hΓ)
            (Or.inl hS) hΘ (.nil _))
      | ⟨2, _⟩ =>
        PatType.tPat tT (Loc.root aL rR) Γ Sg C A N U A N U kB [(vw, ⟨tT, ⟨aL3, ρ0⟩⟩)]
          (.val (.var vy)) ⟨tT, Loc.root aL rR⟩ [tT] inC_B rfl
          (fun i hi _ => by
            simp at hi; subst hi; simp [Loc.root, ρ0])
          (by simpa using hfresh) (by simp) (by simp)
          (by simp [Loc.root, ρ0, aL, aL3])
          (HasType.tVar _ _ _ _ _ _ vy tT tT _
            (by simpa [TEnv.extend, Function.update_apply, vy, vw] using hΓ)
            (Or.inl hS) hΘ (.nil _))
      | ⟨n + 3, h⟩ => absurd h (by simp [pats]))

/-- Every atom a family holds is `L` or `L1`. -/
def GoodFam (F : Path → Option Atom) : Prop := ∀ π a, F π = some a → a = aL ∨ a = aL1

theorem goodFam_const : GoodFam (constFam decls (programTheta P b) rR aL) := by
  intro π a h; unfold constFam at h; split_ifs at h; cases h; exact Or.inl rfl

theorem goodFam_fdu {F : Path → Option Atom} {L : Atom} (hF : GoodFam F) (hL : L = aL ∨ L = aL1) :
    GoodFam (famDescUpdate decls (programTheta P b) F rR [] L) := by
  intro π a h; unfold famDescUpdate at h; split_ifs at h
  · cases h; exact hL
  · exact hF π a h

theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tT, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tT wfDecl (fun i => absurd i.2 (by simp)) List.nodup_nil
    ⟨by simp, by simp [main, body, pats, Expr.locvals, Val.locvals, Pat.listLocvals, Pat.locvals]⟩ hΘ
    (HasType.tAdvTags (fun _ => none) ∅
      (Function.update (fun _ => none) (Loc.root aL rR) (some (.start rR tT)))
      (bootA P.decls (programTheta P b) rR aL) (rootFamily P.decls (programTheta P b) aL rR) ∅
      _ _ _ aL1 aL aL ρ0 kA tT tT [tT] (constFam P.decls (programTheta P b) rR aL) body
      ⟨tT, Loc.root aL rR⟩
      (by wsimp) (by wsimp) hΘ (.nil _) inC_A (by decide)
      ⟨rfl, by wsimp, 0, fun _ => aL, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
      ⟨by omega, rfl, fun _ => aL, rfl, rfl, fun k h1 h2 => absurd h2 (by simp; omega)⟩
      (fun κ π' h => absurd ((pathOf_iff _).1 h) (by simp))
      ?hfresh ?hN'' (by wsimp) (by wsimp)
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vx tT (Loc.root aL1 rR) _ _ _
        (HasType.tData _ _ _ _ _ _ kE aL1 ρ0 [] tT tT [] (fun _ => aL1) (fun _ => aL1)
          (famDescUpdate P.decls (programTheta P b) (constFam P.decls (programTheta P b) rR aL)
            rR [] aL1)
          inC_E hΘ (.nil _) rfl rfl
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
        (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vy tT (Loc.root aL rR) _ _ _
          (HasType.tData _ _ _ _ _ _ kA aL ρ0 [.var vx] tT tT [tT] (fun _ => aL) (fun _ => aL1)
            (famDescUpdate P.decls (programTheta P b)
              (famDescUpdate P.decls (programTheta P b) (constFam P.decls (programTheta P b) rR aL)
                rR [] aL1) rR [] aL1)
            inC_A hΘ (.nil _) rfl rfl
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
              | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vx tT tT (Loc.root aL1 rR) (by simp)
                    (by simp) hΘ (.nil _)
              | ⟨n + 1, h⟩ => absurd h (by simp)))
          (caseDeriv _ _ _ _ _ _ (by simp [vx, vy]) (by simp) ?hfresh3))))
    ?hdisch ?hroot⟩⟩
  case hN'' => wsimp
  case hdisch => ext ⟨a, r, p⟩; wsimp; intro h1 h2 h3; simp [h1, h2, h3]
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
          | exact goodFam_const) : GoodFam _) π _ hF
    · rintro ⟨l, hl, he⟩
      simp [rootFamily] at hl
      rcases hl with ⟨⟨h1, -⟩, -⟩
      rcases h1 with h1 | h1 <;> (rw [h1.1] at he; simp [aL, aL1, aL3] at he)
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

theorem typable : Typable P b := by
  obtain ⟨A', N', U', h⟩ := hprog
  exact ⟨A', N', U', _, h⟩

/-- The rejection is attributable to `SinglyBound` alone: the other three
conditions of `Admitted` hold, and `Admitted` fails. -/
theorem only_singlybound :
    ConsistentAnnotations P b ∧ DeclaredAnnotations P b ∧ Typable P b ∧
      ¬ SinglyBound P.main P.funs b.L b.R ∧ ¬ Admitted P b :=
  ⟨hcons, hdecl, typable, rejected, fun h => rejected h.2.2.1⟩

/-- `CfgWF` itself asks `SinglyBound` of the running term (def:cfgwf), so the
initial configuration is not well formed at any `Θ`, zero cursor or result
type: `thm_type_safety`'s conclusion fails at the zero-step run. -/
theorem initial_not_wf (Θ : Theta) (c₀ : Cursor) (τ : Ty) :
    ¬ CfgWF P.decls P.funs Θ b [] (initM b c₀) P.main τ := by
  rintro ⟨-, -, Sg, C, A, N, U, A', N', U', lres, -, -, hsb, -⟩
  exact rejected hsb

/-- The catalog's claim (`Claim.NotSinglyBoundOnly`): `SinglyBound` fails and the other three
conditions of `Admitted` hold. -/
theorem claim_rejection : Claim.NotSinglyBoundOnly P b := ⟨rejected, hcons, hdecl, typable⟩

end SoCal.Examples.Illegal.I27

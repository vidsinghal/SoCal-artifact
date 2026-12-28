/-
Shared definitions for the region-allocation examples: the datatypes `data U = MkU` and
`data Nat = Z | S Nat`, typing helpers for the region-allocation judgment (a nullary
write, the scratch block `letregion; start; let; …` with its masked outputs,
a two-clause `case` on a `Nat`, a call of a parameterless function), freshness
helpers, `Θ_{P;b}` facts, and helpers for runs (`initM`, `ms_cons`, `step_eq`,
location-map freshness, cursors and traversals of `U` and `Nat`).

The typing helpers are stated over the production `HasType`, `PatType`,
`FunOk`, `ProgType`, `programTheta`, `Typable` and `BRel`.

The type-safety theorem (`thm_type_safety`, `SoCal.Results.InitialCfg`)
is instantiated through `TypableAt` (the typing of `Typable` at a fixed result
type) by `TypableAt.initial` and `TypableAt.final`: each legal example states
`safe_initial` and `safe_final` from its `admitted` and the zero cursor.
-/
import SoCal.Admission
import SoCal.Dynamic
import SoCal.Results.InitialCfg

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SoCal.Examples.Region

open SoCal

/-! ### `Θ_{P;b}` read off `B(P;b)`
(local versions of the production statements `SoCal.programTheta_of` and
`SoCal.brel_of_programTheta` of `SoCal.Results.InitialCfg`, imported here; the
examples name them `Region.…` where the two would clash) -/

theorem programTheta_of {P : Program} {b : Boot} (hcons : ConsistentAnnotations P b)
    {R : Region} {τ : Ty} (h : BRel P b R τ) : programTheta P b R = some τ := by
  have hex : ∃ τ, BRel P b R τ := ⟨τ, h⟩
  simp only [programTheta, hex, dite_true, Option.some.injEq]
  exact hcons _ _ _ (Classical.choose_spec hex) h

theorem programTheta_none {P : Program} {b : Boot} {R : Region} (h : ∀ τ, ¬ BRel P b R τ) :
    programTheta P b R = none := by
  have hn : ¬ ∃ τ, BRel P b R τ := fun ⟨τ, hτ⟩ => h τ hτ
  simp only [programTheta, hn, dite_false]

theorem brel_of_programTheta {P : Program} {b : Boot} {R : Region} {τ : Ty}
    (h : programTheta P b R = some τ) : BRel P b R τ := by
  unfold programTheta at h
  split_ifs at h with hex
  rw [← Option.some.inj h]; exact Classical.choose_spec hex

/-- A function-free program's `B(P;b)` is the bootstrap pair alone, so its
annotations are consistent. -/
theorem consistent_nofun {P : Program} (hP : P.funs = []) (b : Boot) :
    ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  simp [BRel, hP] at h₁ h₂
  rw [h₁.2, h₂.2]

/-! ### Datatypes: `data U = MkU`, `data Nat = Z | S Nat` (L08.Probe's `declsQ`) -/

def tU : Ty := ⟨0⟩
def tNat : Ty := ⟨1⟩
def kMkU : Con := ⟨0⟩
def kZ : Con := ⟨1⟩
def kS : Con := ⟨2⟩

def decls : Decls := [⟨tU, [(kMkU, [])]⟩, ⟨tNat, [(kZ, []), (kS, [tNat])]⟩]


theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔
      (τ = tU ∧ K = kMkU ∧ τs = []) ∨ (τ = tNat ∧ K = kZ ∧ τs = []) ∨
        (τ = tNat ∧ K = kS ∧ τs = [tNat]) := by
  simp only [InCtors, decls, List.mem_cons, List.mem_nil_iff, or_false]
  constructor
  · rintro ⟨d, rfl | rfl, rfl, h⟩
    · simp at h; exact .inl ⟨rfl, h.1, h.2⟩
    · simp at h; rcases h with h | h
      · exact .inr (.inl ⟨rfl, h.1, h.2⟩)
      · exact .inr (.inr ⟨rfl, h.1, h.2⟩)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨_, .inl rfl, rfl, by simp⟩
    · exact ⟨_, .inr rfl, rfl, by simp⟩
    · exact ⟨_, .inr rfl, rfl, by simp⟩

theorem inC_MkU : InCtors decls tU kMkU [] := (inCtors_iff _ _ _).2 (.inl ⟨rfl, rfl, rfl⟩)
theorem inC_Z : InCtors decls tNat kZ [] := (inCtors_iff _ _ _).2 (.inr (.inl ⟨rfl, rfl, rfl⟩))
theorem inC_S : InCtors decls tNat kS [tNat] := (inCtors_iff _ _ _).2 (.inr (.inr ⟨rfl, rfl, rfl⟩))

@[simp] theorem nf_nil (τ : Ty) : numFactored [] τ = 0 := rfl
@[simp] theorem nf_S : numFactored [tNat] tNat = 0 := by decide

theorem not_inFac (τ : Ty) (κ : Key) : ¬ InFac decls τ κ := by
  rintro ⟨τs, τj, hK, h1, hj, hne⟩
  rw [inCtors_iff] at hK
  rcases hK with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨rfl, -, rfl⟩
  · simp at hj
  · simp at hj
  · obtain ⟨i, hi⟩ : ∃ i, κ.idx = i + 1 := ⟨κ.idx - 1, by omega⟩
    rw [hi] at hj
    rcases i with _ | i
    · simp at hj; exact hne hj.symm
    · simp at hj

@[simp] theorem pathOf_iff (τ : Ty) (π : Path) : PathOf decls τ π ↔ π = [] := by
  constructor
  · rintro (_ | ⟨_, _, _, _, h, _, _⟩)
    · rfl
    · exact absurd h (not_inFac _ _)
  · rintro rfl; exact .nil _

@[simp] theorem typeAt_iff {τR : Ty} {π : Path} {τ : Ty} :
    TypeAt decls τR π τ ↔ π = [] ∧ τ = τR := by
  constructor
  · rintro (_ | ⟨_, _, _, _, _, h, _, _⟩)
    · exact ⟨rfl, rfl⟩
    · exact absurd h (not_inFac _ _)
  · rintro ⟨rfl, rfl⟩; exact .nil _

@[simp] theorem regPath_iff {Θ : Theta} {R : Region} {π : Path} :
    RegPath decls Θ R π ↔ (∃ τ, Θ R = some τ) ∧ π = [] := by
  simp [RegPath]

@[simp] theorem inDesc_iff {Θ : Theta} {R : Region} {π π' : Path} :
    InDesc decls Θ R π π' ↔ (∃ τ, Θ R = some τ) ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _ _).1 h3
    exact ⟨⟨_, h1⟩, rfl, rfl⟩
  · rintro ⟨⟨τ, h⟩, rfl, rfl⟩
    exact ⟨τ, τ, [], h, .nil _, .nil _, rfl⟩

theorem wfDecl : WfDecl decls where
  names_unique := by decide
  complete := by
    intro d hd K τs hK τ' hτ'
    simp [decls] at hd
    rcases hd with rfl | rfl
    · simp at hK; obtain ⟨-, rfl⟩ := hK; simp at hτ'
    · simp at hK
      rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · simp at hτ'
      · simp at hτ'; subst hτ'; exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩
  ordered := by
    intro d hd K τs hK
    simp [decls] at hd
    rcases hd with rfl | rfl
    · simp at hK; obtain ⟨-, rfl⟩ := hK
      exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => absurd h (by simp)⟩
    · simp at hK
      rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _),
          fun j _ h => absurd h (by simp)⟩
      · refine ⟨0, by simp, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => ?_⟩
        simp at h; subst h; rfl
  acyclic := by
    intro τ h
    have : ∀ a c, Packs decls a c → False := by
      rintro a c ⟨K, τs, hK, hc, hne⟩
      rw [inCtors_iff] at hK
      rcases hK with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨rfl, -, rfl⟩
      · simp at hc
      · simp at hc
      · simp at hc; exact hne hc
    cases h with
    | single h => exact this _ _ h
    | tail _ h => exact this _ _ h
  inhabited := by
    intro d hd; simp [decls] at hd; rcases hd with rfl | rfl <;> simp

/-! ### Environment facts -/

theorem fdu_update {Θ : Theta} {R R₀ : Region} {τ : Ty} (h : R₀ ≠ R) (F : Path → Option Atom)
    (π : Path) (L : Atom) :
    famDescUpdate decls (Function.update Θ R (some τ)) F R₀ π L = famDescUpdate decls Θ F R₀ π L := by
  funext π'
  unfold famDescUpdate InDesc; rw [Function.update_of_ne h]

theorem aobs_update {Θ : Theta} {R : Region} {τ : Ty} {A : AEnv} {ρ : Pos} {o : Obs}
    (h : ρ.region ≠ R) :
    AObs decls (Function.update Θ R (some τ)) A ρ o ↔ AObs decls Θ A ρ o := by
  simp [AObs, Function.update_of_ne h]

theorem atoms_insertUnstarted {a : Atom} {A : AEnv} {R : Region} (h : a ∉ A.atoms) :
    a ∉ (A.insertUnstarted R).atoms := by
  rintro ⟨R', F', π, hA, he⟩
  by_cases h' : R' = R
  · subst h'; simp [AEnv.insertUnstarted] at hA
  · simp [AEnv.insertUnstarted, Function.update_of_ne h'] at hA; exact h ⟨R', F', π, hA, he⟩

/-- `rootFamily` at a region whose type has the root path only. -/
theorem rootFamily_eq {Θ : Theta} {a : Atom} {R : Region} {τ : Ty} (h : Θ R = some τ) :
    rootFamily decls Θ a R = {Loc.root a R} := by
  ext ⟨a', ⟨r, p⟩⟩
  simp only [rootFamily, regPath_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Loc.root,
    Loc.mk.injEq, Pos.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, -, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, ⟨_, h⟩, rfl⟩

/-- Transport a derivation along equations of its three output components. -/
def castOut {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A A₁ A₂ : AEnv} {N U N₁ N₂ U₁ U₂ : LocSet} {e : Expr} {t : LTy}
    (hA : A₁ = A₂) (hN : N₁ = N₂) (hU : U₁ = U₂)
    (D : HasType decls FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, e, t⟩) :
    HasType decls FD Θ ⟨Γ, Sg, C, A, N, U, A₂, N₂, U₂, e, t⟩ := hA ▸ hN ▸ hU ▸ D

/-! ### The write of a field-less constructor, with simplified outputs -/

/-- The output allocation environment of a write at `L^ρ` from `A` (family `F`). -/
noncomputable def wA (Θ : Theta) (A : AEnv) (F : Path → Option Atom) (L : Atom) (ρ : Pos) : AEnv :=
  A.set ρ.region (.started (famDescUpdate decls Θ F ρ.region ρ.path L))

/-- T-DataConstructor for a field-less constructor `K` of `τ` at `L^ρ`, its
outputs simplified to `wA`, `N ∖ {L^ρ}` and `U ∪ {L^ρ}`. -/
noncomputable def writeNullary {FD : List FunDecl} {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv)
    (A : AEnv) (N U : LocSet) (K : Con) (τ : Ty) (L : Atom) (ρ : Pos) (F : Path → Option Atom)
    (hK : InCtors decls τ K []) (hR : Θ ρ.region = some τ) (hp : ρ.path = [])
    (hN : (⟨L, ρ⟩ : Loc) ∈ N) (hlink : ¬ InFieldLinks C ⟨L, ρ⟩)
    (hA : AObs decls Θ A ρ (.loc ⟨L, ρ⟩)) (hF : A ρ.region = some (.started F)) :
    HasType decls FD Θ ⟨Γ, Sg, C, A, N, U, wA Θ A F L ρ, N \ {⟨L, ρ⟩}, insert ⟨L, ρ⟩ U,
      .datacon K ⟨L, ρ⟩ [], ⟨τ, ⟨L, ρ⟩⟩⟩ :=
  castOut rfl
    (by ext l; simp)
    (by ext l; simp [or_comm])
    (HasType.tData Γ Sg C A N U K L ρ [] τ τ [] (fun _ => L) (fun _ => L) F
      hK hR (by rw [hp]; exact .nil _) rfl rfl
      (fun j h1 h2 => absurd h2 (by simp; omega))
      (fun h => absurd h (by simp))
      (fun k h1 h2 => absurd h2 (by simp; omega))
      hN hlink
      (fun j h1 h2 => absurd h2 (by simp; omega))
      (fun π' h hne => absurd ((pathOf_iff _ _).1 h) hne)
      ⟨fun h => absurd h (by simp), fun _ => ⟨hA, hN⟩⟩
      (fun j h1 h2 => absurd h2 (by simp; omega))
      (fun t ht => absurd ht (by simp))
      hF
      (fun j => absurd j.2 (by simp))
      (fun t => absurd t.2 (by simp)))

/-! ### The scratch block: a local region, started, written, and masked

`scratch R τR a x e₁ e₂` is
`letregion R : τR in letloc a^R = start R : τR in let x : τR@a^R = e₁ in e₂`.
`scratchR` types it at `Θ`, from derivations of `e₁` (which writes `a^R`) and
`e₂` (which writes `L^ρ`) at `Θ[R ↦ τR]`, and concludes at exactly the
outputs a bare write of `L^ρ` has at the block's inputs: masking hides every
trace of `R`. This is T-LetRegion's masking at work. -/

def scratch (R : Region) (τR : Ty) (a : Atom) (x : Var) (e₁ e₂ : Expr) : Expr :=
  .letregion R τR (.letloc (Loc.root a R) (.start R τR) (.letE x ⟨τR, Loc.root a R⟩ e₁ e₂))

/-- `A` inside the block, after the `start`. -/
noncomputable def sA2 (Θ : Theta) (A : AEnv) (R : Region) (τR : Ty) (a : Atom) : AEnv :=
  (A.insertUnstarted R).start decls (Function.update Θ R (some τR)) R a

/-- `A` inside the block, after `e₁` wrote `a^R`. -/
noncomputable def sA3 (Θ : Theta) (A : AEnv) (R : Region) (τR : Ty) (a : Atom) : AEnv :=
  wA (Function.update Θ R (some τR)) (sA2 Θ A R τR a)
    (constFam decls (Function.update Θ R (some τR)) R a) a ⟨R, []⟩

noncomputable def scratchR {FD : List FunDecl} {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv)
    (A : AEnv) (N U : LocSet) (R : Region) (τR : Ty) (a : Atom) (x : Var) (e₁ e₂ : Expr)
    (τ : Ty) (L : Atom) (ρ : Pos) (F : Path → Option Atom)
    (hdom : Θ R = none) (hfreshR : RegionFreshEnvs R Γ Sg C A N U)
    (hfreshA : AtomFreshEnvs a Γ Sg C A N U) (hρ : ρ.region ≠ R)
    (D₁ : HasType decls FD (Function.update Θ R (some τR))
      ⟨Γ, Sg, Function.update C (Loc.root a R) (some (.start R τR)), sA2 Θ A R τR a,
        N ∪ rootFamily decls (Function.update Θ R (some τR)) a R, U,
        sA3 Θ A R τR a, (N ∪ rootFamily decls (Function.update Θ R (some τR)) a R) \ {⟨a, ⟨R, []⟩⟩},
        insert ⟨a, ⟨R, []⟩⟩ U, e₁, ⟨τR, Loc.root a R⟩⟩)
    (D₂ : HasType decls FD (Function.update Θ R (some τR))
      ⟨Function.update Γ x (some ⟨τR, Loc.root a R⟩), Sg ∪ {Loc.root a R},
        Function.update C (Loc.root a R) (some (.start R τR)), sA3 Θ A R τR a,
        (N ∪ rootFamily decls (Function.update Θ R (some τR)) a R) \ {⟨a, ⟨R, []⟩⟩},
        insert ⟨a, ⟨R, []⟩⟩ U,
        wA (Function.update Θ R (some τR)) (sA3 Θ A R τR a) F L ρ,
        ((N ∪ rootFamily decls (Function.update Θ R (some τR)) a R) \ {⟨a, ⟨R, []⟩⟩}) \ {⟨L, ρ⟩},
        insert ⟨L, ρ⟩ (insert ⟨a, ⟨R, []⟩⟩ U), e₂, ⟨τ, ⟨L, ρ⟩⟩⟩) :
    HasType decls FD Θ ⟨Γ, Sg, C, A, N, U, wA Θ A F L ρ, N \ {⟨L, ρ⟩}, insert ⟨L, ρ⟩ U,
      scratch R τR a x e₁ e₂, ⟨τ, ⟨L, ρ⟩⟩⟩ := by
  have hτ : Function.update Θ R (some τR) R = some τR := by simp
  have hrf := rootFamily_eq (a := a) hτ
  have hNR0 : ∀ l ∈ N, l.pos.region ≠ R := fun l hl h => hfreshR.2.2.2.2.1 ⟨l, hl, h⟩
  have hUR0 : ∀ l ∈ U, l.pos.region ≠ R := fun l hl h => hfreshR.2.2.2.2.2 ⟨l, hl, h⟩
  have hN3 : (N ∪ rootFamily decls (Function.update Θ R (some τR)) a R) \ {⟨a, ⟨R, []⟩⟩} = N := by
    rw [hrf]; ext l
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Loc.root]
    constructor
    · rintro ⟨h | h, hne⟩
      · exact h
      · exact absurd h hne
    · intro h; refine ⟨.inl h, fun he => hNR0 l h (by rw [he])⟩
  refine castOut ?hA ?hN ?hU
    (HasType.tRegion Γ Sg C A N U _ _ _ R τR _ ⟨τ, ⟨L, ρ⟩⟩ hdom hfreshR
      (HasType.tStart Γ Sg C (A.insertUnstarted R) N U _ _ _ a R τR _ _ ?hAphi hτ ?hfa ?hN'' ?hres
        (HasType.tLet Γ Sg _ _ _ U _ _ _ _ _ _ x τR (Loc.root a R) e₁ e₂ ⟨τ, ⟨L, ρ⟩⟩ D₁ D₂))
      hρ.symm ?hNR ?hUR)
  case hAphi =>
    exact ⟨(regPath_iff).2 ⟨⟨τR, hτ⟩, rfl⟩, .inl ⟨by simp [AEnv.insertUnstarted], rfl⟩⟩
  case hfa =>
    exact ⟨hfreshA.1, hfreshA.2.1, hfreshA.2.2.1, atoms_insertUnstarted hfreshA.2.2.2.1,
      hfreshA.2.2.2.2⟩
  case hN'' =>
    rw [hN3]; rintro ⟨h, -⟩; exact hNR0 _ h rfl
  case hres =>
    intro h; apply hρ
    have := congrArg (fun l : Loc => l.pos.region) h
    simpa [Loc.root] using this
  case hNR =>
    rw [hN3]; rintro l ⟨h, -⟩; exact hNR0 l h
  case hUR =>
    rintro l hl hr
    simp only [Set.mem_insert_iff] at hl
    rcases hl with rfl | rfl | hl
    · exact absurd hr hρ
    · rfl
    · exact absurd hr (hUR0 l hl)
  case hN => rw [hN3]
  case hU =>
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨rfl | rfl | h, hr⟩
      · exact .inl rfl
      · exact absurd rfl hr
      · exact .inr h
    · rintro (rfl | h)
      · exact ⟨.inl rfl, hρ⟩
      · exact ⟨.inr (.inr h), hUR0 l h⟩
  case hA =>
    have hAR : A R = none := by
      cases h : A R with
      | none => rfl
      | some v => exact absurd (by simp [AEnv.regionsOcc, h]) hfreshR.2.2.2.1
    funext r
    simp only [AEnv.remove, wA, sA3, sA2, AEnv.set, AEnv.start, AEnv.insertUnstarted]
    by_cases h1 : r = R
    · subst h1
      rw [Function.update_self, Function.update_of_ne (Ne.symm hρ), hAR]
    · rw [Function.update_of_ne h1]
      by_cases h2 : r = ρ.region
      · subst h2
        rw [Function.update_self, Function.update_self, fdu_update hρ]
      · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1,
          Function.update_of_ne h1, Function.update_of_ne h1]

/-! ### Freshness and environment helpers -/

theorem aobs_of {Θ : Theta} {A : AEnv} {ρ : Pos} {F : Path → Option Atom} {L : Atom} {τ : Ty}
    (hΘ : Θ ρ.region = some τ) (hp : ρ.path = []) (hF : A ρ.region = some (.started F))
    (hFL : F ρ.path = some L) : AObs decls Θ A ρ (.loc ⟨L, ρ⟩) :=
  ⟨regPath_iff.2 ⟨⟨τ, hΘ⟩, hp⟩, .inr ⟨F, L, hF, hFL, rfl⟩⟩

theorem constFam_root {Θ : Theta} {R : Region} {L : Atom} {τ : Ty} (h : Θ R = some τ) :
    constFam decls Θ R L [] = some L := by
  simp [constFam, h]

theorem constFam_some {Θ : Theta} {R : Region} {L a : Atom} {π : Path}
    (h : constFam decls Θ R L π = some a) : a = L := by
  unfold constFam at h; split_ifs at h; exact (Option.some.inj h).symm

theorem fdu_some {Θ : Theta} {F : Path → Option Atom} {R : Region} {π π' : Path} {L a : Atom}
    (h : famDescUpdate decls Θ F R π L π' = some a) : a = L ∨ F π' = some a := by
  unfold famDescUpdate at h; split_ifs at h
  · exact .inl (Option.some.inj h).symm
  · exact .inr h

theorem notin_atoms_wA {Θ : Theta} {A : AEnv} {F : Path → Option Atom} {L a : Atom} {ρ : Pos}
    (h : a ∉ A.atoms) (hF : A ρ.region = some (.started F)) (hL : L ≠ a) :
    a ∉ (wA Θ A F L ρ).atoms := by
  rintro ⟨R', F', π, hA, he⟩
  simp only [wA, AEnv.set] at hA
  by_cases h' : R' = ρ.region
  · subst h'; simp at hA; subst hA
    rcases fdu_some he with he | he
    · exact hL he.symm
    · exact h ⟨_, F, π, hF, he⟩
  · rw [Function.update_of_ne h'] at hA; exact h ⟨R', F', π, hA, he⟩

theorem notin_atoms_start {Θ : Theta} {A : AEnv} {R : Region} {L a : Atom}
    (h : a ∉ A.atoms) (hL : L ≠ a) : a ∉ (A.start decls Θ R L).atoms := by
  rintro ⟨R', F', π, hA, he⟩
  by_cases h' : R' = R
  · subst h'; simp [AEnv.start] at hA; subst hA
    exact hL (constFam_some he).symm
  · simp [AEnv.start, Function.update_of_ne h'] at hA; exact h ⟨R', F', π, hA, he⟩

theorem notin_atoms_bootA {Θ : Theta} {R : Region} {L a : Atom} (hL : L ≠ a) :
    a ∉ (bootA decls Θ R L).atoms := by
  rintro ⟨R', F', π, hA, he⟩
  unfold bootA at hA; split_ifs at hA; cases hA
  exact hL (constFam_some he).symm

theorem notin_occ_wA {Θ : Theta} {A : AEnv} {F : Path → Option Atom} {L : Atom} {ρ : Pos}
    {R : Region} (h : R ∉ A.regionsOcc) (hρ : ρ.region ≠ R) : R ∉ (wA Θ A F L ρ).regionsOcc := by
  simpa [AEnv.regionsOcc, wA, AEnv.set, Function.update_of_ne (Ne.symm hρ)] using h

theorem notin_occ_start {Θ : Theta} {A : AEnv} {R R' : Region} {L : Atom}
    (h : R ∉ A.regionsOcc) (hR : R' ≠ R) : R ∉ (A.start decls Θ R' L).regionsOcc := by
  simpa [AEnv.regionsOcc, AEnv.start, Function.update_of_ne (Ne.symm hR)] using h

theorem notin_occ_ins {A : AEnv} {R R' : Region} (h : R ∉ A.regionsOcc) (hR : R' ≠ R) :
    R ∉ (A.insertUnstarted R').regionsOcc := by
  simpa [AEnv.regionsOcc, AEnv.insertUnstarted, Function.update_of_ne (Ne.symm hR)] using h

theorem notin_occ_bootA {Θ : Theta} {R R' : Region} {L : Atom} (hR : R' ≠ R) :
    R ∉ (bootA decls Θ R' L).regionsOcc := by
  simp [AEnv.regionsOcc, bootA, Ne.symm hR]

theorem notin_tenv_empty_r {R : Region} : R ∉ TEnv.regions (fun _ => none) := by
  rintro ⟨x, t, h, -⟩; cases h
theorem notin_tenv_empty_a {a : Atom} : a ∉ TEnv.atoms (fun _ => none) := by
  rintro ⟨x, t, h, -⟩; cases h

theorem notin_tenv_update_r {R : Region} {Γ : TEnv} {x : Var} {t : LTy} (h : R ∉ Γ.regions)
    (ht : t.loc.pos.region ≠ R) : R ∉ TEnv.regions (Function.update Γ x (some t)) := by
  rintro ⟨y, t', hy, he⟩
  by_cases hxy : y = x
  · subst hxy; simp at hy; subst hy; exact ht he
  · rw [Function.update_of_ne hxy] at hy; exact h ⟨y, t', hy, he⟩

theorem notin_tenv_update_a {a : Atom} {Γ : TEnv} {x : Var} {t : LTy} (h : a ∉ Γ.atoms)
    (ht : t.loc.atom ≠ a) : a ∉ TEnv.atoms (Function.update Γ x (some t)) := by
  rintro ⟨y, t', hy, he⟩
  by_cases hxy : y = x
  · subst hxy; simp at hy; subst hy; exact ht he
  · rw [Function.update_of_ne hxy] at hy; exact h ⟨y, t', hy, he⟩

theorem notin_tenv_extend_r {R : Region} : ∀ {Γ : TEnv} {bs : List (Var × LTy)},
    R ∉ Γ.regions → (∀ b ∈ bs, b.2.loc.pos.region ≠ R) → R ∉ TEnv.regions (TEnv.extend Γ bs)
  | _, [], h, _ => h
  | _, b :: bs, h, hb => by
    simp only [TEnv.extend]
    exact notin_tenv_extend_r (notin_tenv_update_r h (hb b (by simp)))
      (fun b' hb' => hb b' (by simp [hb']))

theorem notin_tenv_extend_a {a : Atom} : ∀ {Γ : TEnv} {bs : List (Var × LTy)},
    a ∉ Γ.atoms → (∀ b ∈ bs, b.2.loc.atom ≠ a) → a ∉ TEnv.atoms (TEnv.extend Γ bs)
  | _, [], h, _ => h
  | _, b :: bs, h, hb => by
    simp only [TEnv.extend]
    exact notin_tenv_extend_a (notin_tenv_update_a h (hb b (by simp)))
      (fun b' hb' => hb b' (by simp [hb']))

theorem notin_cenv_empty_r {R : Region} : R ∉ CEnv.regions (fun _ => none) := by
  rintro ⟨l, le, h, -⟩; cases h
theorem notin_cenv_empty_a {a : Atom} : a ∉ CEnv.atoms (fun _ => none) := by
  rintro ⟨l, le, h, -⟩; cases h

theorem notin_cenv_update_r {R : Region} {C : CEnv} {l : Loc} {le : LocExpr} (h : R ∉ C.regions)
    (hl : l.pos.region ≠ R) (hle : R ∉ locRegions le.locs) (hb : R ∉ le.bareRegions) :
    R ∉ CEnv.regions (Function.update C l (some le)) := by
  rintro ⟨l', le', hl', he⟩
  by_cases h' : l' = l
  · subst h'; simp at hl'; subst hl'
    rcases he with he | he | he
    · exact hl he
    · exact hle he
    · exact hb he
  · rw [Function.update_of_ne h'] at hl'; exact h ⟨l', le', hl', he⟩

theorem notin_cenv_update_a {a : Atom} {C : CEnv} {l : Loc} {le : LocExpr} (h : a ∉ C.atoms)
    (hl : l.atom ≠ a) (hle : a ∉ locAtoms le.locs) :
    a ∉ CEnv.atoms (Function.update C l (some le)) := by
  rintro ⟨l', le', hl', he⟩
  by_cases h' : l' = l
  · subst h'; simp at hl'; subst hl'
    rcases he with he | he
    · exact hl he
    · exact hle he
  · rw [Function.update_of_ne h'] at hl'; exact h ⟨l', le', hl', he⟩

theorem not_links_empty {l : Loc} : ¬ InFieldLinks (fun _ => none) l := by
  rintro ⟨le, h, -⟩; cases h

theorem not_links_update {C : CEnv} {l l' : Loc} {le : LocExpr} (h : ¬ InFieldLinks C l)
    (hle : ¬ le.IsAdvField) : ¬ InFieldLinks (Function.update C l' (some le)) l := by
  rintro ⟨le', h', hadv⟩
  by_cases e : l = l'
  · subst e; simp at h'; subst h'; exact hle hadv
  · rw [Function.update_of_ne e] at h'; exact h ⟨le', h', hadv⟩

/-- The bootstrap `C`, `{L^R ↦ start R τ}`. -/
def bootC (R : Region) (L : Atom) (τ : Ty) : CEnv :=
  Function.update (fun _ => none) (Loc.root L R) (some (.start R τ))

theorem bootC_regions {R R' : Region} {L : Atom} {τ : Ty} (h : R' ≠ R) :
    R ∉ CEnv.regions (bootC R' L τ) :=
  notin_cenv_update_r notin_cenv_empty_r h (by simp [LocExpr.locs, locRegions])
    (by simp [LocExpr.bareRegions, Ne.symm h])

theorem bootC_atoms {a L : Atom} {R : Region} {τ : Ty} (h : L ≠ a) :
    a ∉ CEnv.atoms (bootC R L τ) :=
  notin_cenv_update_a notin_cenv_empty_a h (by simp [LocExpr.locs, locAtoms])

theorem bootC_links {R : Region} {L : Atom} {τ : Ty} {l : Loc} : ¬ InFieldLinks (bootC R L τ) l :=
  not_links_update not_links_empty (by simp [LocExpr.IsAdvField])

theorem start_notAdv {R : Region} {τ : Ty} : ¬ (LocExpr.start R τ).IsAdvField := by
  simp [LocExpr.IsAdvField]

theorem notin_locset_r {R : Region} {X : LocSet} (h : ∀ l ∈ X, l.pos.region ≠ R) :
    R ∉ LocSet.regions X := fun ⟨l, hl, he⟩ => h l hl he
theorem notin_locset_a {a : Atom} {X : LocSet} (h : ∀ l ∈ X, l.atom ≠ a) :
    a ∉ LocSet.atoms X := fun ⟨l, hl, he⟩ => h l hl he

/-! ### Programs without functions: `Θ_{P;b}` and T-Program -/

/-- The bootstrap-only region typing environment `{R_b ↦ τ_b}`. -/
def Θb (b : Boot) : Theta := Function.update (fun _ => none) b.R (some b.τ)

/-! ### Typing at a fixed result type, and the type-safety instantiation -/

/-- `Typable` at a fixed result type `t`: T-Program derives `P` at `Θ_{P;b}`
with main type `t`. -/
def TypableAt (P : Program) (b : Boot) (t : LTy) : Prop :=
  ∃ (A' : AEnv) (N' U' : LocSet), Nonempty (ProgType (programTheta P b) P b.R b.L A' N' U' t)

theorem TypableAt.typable {P : Program} {b : Boot} {t : LTy} (h : TypableAt P b t) :
    Typable P b := by
  obtain ⟨A', N', U', hD⟩ := h; exact ⟨A', N', U', t, hD⟩

theorem programTheta_nofun (e : Expr) (b : Boot) :
    programTheta ⟨decls, [], e⟩ b = Θb b := by
  funext R
  by_cases h : R = b.R
  · subst h
    rw [programTheta_of (b := b) (fun R τ₁ τ₂ h₁ h₂ => ?_) (.inr (.inr ⟨rfl, rfl⟩))]
    · simp [Θb]
    · simp [BRel] at h₁ h₂; rw [h₁.2, h₂.2]
  · rw [programTheta_none (fun τ hτ => ?_)]
    · simp [Θb, h]
    · simp [BRel] at hτ; exact h hτ.1

/-- T-Program for a function-free program, from its main derivation whose
outputs are those of a write of the bootstrap location. -/
theorem typableAt_nofun (e : Expr) (b : Boot) (hloc : e.locvals = []) (τb : Ty) (F : Path → Option Atom)
    (D : HasType decls [] (Θb b) (bootJudg decls (Θb b) b.R b.L
      (wA (Θb b) (bootA decls (Θb b) b.R b.L) F b.L ⟨b.R, []⟩)
      (rootFamily decls (Θb b) b.L b.R \ {⟨b.L, ⟨b.R, []⟩⟩}) (insert ⟨b.L, ⟨b.R, []⟩⟩ ∅) e
      ⟨τb, Loc.root b.L b.R⟩ b.τ)) :
    TypableAt ⟨decls, [], e⟩ b ⟨τb, Loc.root b.L b.R⟩ := by
  unfold TypableAt; rw [programTheta_nofun]
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ b.τ wfDecl (fun i => absurd i.2 (by simp))
    List.nodup_nil ⟨by simp, hloc⟩ (by simp [Θb]) D ?_ ?_⟩⟩
  · rw [rootFamily_eq (τ := b.τ) (by simp [Θb])]
    ext l; simp [Loc.root]
  · intro l hl; simp at hl; subst hl; rfl

theorem typable_nofun (e : Expr) (b : Boot) (hloc : e.locvals = []) (τb : Ty) (F : Path → Option Atom)
    (D : HasType decls [] (Θb b) (bootJudg decls (Θb b) b.R b.L
      (wA (Θb b) (bootA decls (Θb b) b.R b.L) F b.L ⟨b.R, []⟩)
      (rootFamily decls (Θb b) b.L b.R \ {⟨b.L, ⟨b.R, []⟩⟩}) (insert ⟨b.L, ⟨b.R, []⟩⟩ ∅) e
      ⟨τb, Loc.root b.L b.R⟩ b.τ)) :
    Typable ⟨decls, [], e⟩ b :=
  (typableAt_nofun e b hloc τb F D).typable

/-! ### Program level -/

/-- T-Program over `HasType` from a main derivation whose pending set is
`rootFamily ∖ {L^R}` and whose consumable set holds roots only. -/
theorem typableAt_mk (FD : List FunDecl) (main : Expr) (b : Boot) (Θ : Theta)
    (hΘ : programTheta ⟨decls, FD, main⟩ b = Θ) (hRb : Θ b.R = some b.τ)
    (hfuns : (i : Fin FD.length) → FunOk decls FD Θ FD[i]) (hnames : (FD.map (·.name)).Nodup)
    (hnoloc : (∀ fd ∈ FD, fd.body.locvals = []) ∧ main.locvals = [])
    (A' : AEnv) (U' : LocSet) (t : LTy) (hroot : ∀ l ∈ U', l.pos.path = [])
    (D : HasType decls FD Θ (bootJudg decls Θ b.R b.L A'
      (rootFamily decls Θ b.L b.R \ {⟨b.L, ⟨b.R, []⟩⟩}) U' main t b.τ)) :
    TypableAt ⟨decls, FD, main⟩ b t := by
  subst hΘ
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ b.τ wfDecl hfuns hnames hnoloc hRb D ?_ hroot⟩⟩
  rw [rootFamily_eq hRb]; ext l; simp [Loc.root]

theorem typable_mk (FD : List FunDecl) (main : Expr) (b : Boot) (Θ : Theta)
    (hΘ : programTheta ⟨decls, FD, main⟩ b = Θ) (hRb : Θ b.R = some b.τ)
    (hfuns : (i : Fin FD.length) → FunOk decls FD Θ FD[i]) (hnames : (FD.map (·.name)).Nodup)
    (hnoloc : (∀ fd ∈ FD, fd.body.locvals = []) ∧ main.locvals = [])
    (A' : AEnv) (U' : LocSet) (t : LTy) (hroot : ∀ l ∈ U', l.pos.path = [])
    (D : HasType decls FD Θ (bootJudg decls Θ b.R b.L A'
      (rootFamily decls Θ b.L b.R \ {⟨b.L, ⟨b.R, []⟩⟩}) U' main t b.τ)) :
    Typable ⟨decls, FD, main⟩ b :=
  (typableAt_mk FD main b Θ hΘ hRb hfuns hnames hnoloc A' U' t hroot D).typable

/-! ### Freshness inside a scratch block, a clause, and after a write -/

theorem fresh_R_scratchIn {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {R R' : Region} {τR : Ty} {a : Atom} {x : Var} (h : RegionFreshEnvs R' Γ Sg C A N U)
    (hR : R ≠ R') :
    RegionFreshEnvs R' (Function.update Γ x (some ⟨τR, Loc.root a R⟩)) (Sg ∪ {Loc.root a R})
      (Function.update C (Loc.root a R) (some (.start R τR))) (sA3 Θ A R τR a)
      ((N ∪ rootFamily decls (Function.update Θ R (some τR)) a R) \ {⟨a, ⟨R, []⟩⟩})
      (insert ⟨a, ⟨R, []⟩⟩ U) := by
  refine ⟨notin_tenv_update_r h.1 hR, ?_, notin_cenv_update_r h.2.2.1 hR
    (by simp [LocExpr.locs, locRegions]) (by simp [LocExpr.bareRegions]; exact hR.symm), ?_, ?_, ?_⟩
  · rintro ⟨l, hl | hl, he⟩
    · exact h.2.1 ⟨l, hl, he⟩
    · simp at hl; subst hl; exact hR he
  · exact notin_occ_wA (notin_occ_start (notin_occ_ins h.2.2.2.1 hR) hR) hR
  · rintro ⟨l, ⟨hl | hl, -⟩, he⟩
    · exact h.2.2.2.2.1 ⟨l, hl, he⟩
    · simp only [rootFamily, Set.mem_ofPred_eq] at hl; exact hR (hl.2.1 ▸ he)
  · rintro ⟨l, hl, he⟩
    simp only [Set.mem_insert_iff] at hl
    rcases hl with rfl | hl
    · exact hR he
    · exact h.2.2.2.2.2 ⟨l, hl, he⟩

theorem fresh_A_scratchIn {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {R : Region} {τR : Ty} {a a' : Atom} {x : Var} (h : AtomFreshEnvs a' Γ Sg C A N U)
    (ha : a ≠ a') :
    AtomFreshEnvs a' (Function.update Γ x (some ⟨τR, Loc.root a R⟩)) (Sg ∪ {Loc.root a R})
      (Function.update C (Loc.root a R) (some (.start R τR))) (sA3 Θ A R τR a)
      ((N ∪ rootFamily decls (Function.update Θ R (some τR)) a R) \ {⟨a, ⟨R, []⟩⟩})
      (insert ⟨a, ⟨R, []⟩⟩ U) := by
  refine ⟨notin_tenv_update_a h.1 ha, ?_, notin_cenv_update_a h.2.2.1 ha
    (by simp [LocExpr.locs, locAtoms]), ?_, ?_, ?_⟩
  · rintro ⟨l, hl | hl, he⟩
    · exact h.2.1 ⟨l, hl, he⟩
    · simp at hl; subst hl; exact ha he
  · exact notin_atoms_wA (notin_atoms_start (atoms_insertUnstarted h.2.2.2.1) ha)
      (by simp [sA2, AEnv.start]) ha
  · rintro ⟨l, ⟨hl | hl, -⟩, he⟩
    · exact h.2.2.2.2.1 ⟨l, hl, he⟩
    · simp only [rootFamily, Set.mem_ofPred_eq] at hl; exact ha (hl.1 ▸ he)
  · rintro ⟨l, hl, he⟩
    simp only [Set.mem_insert_iff] at hl
    rcases hl with rfl | hl
    · exact ha he
    · exact h.2.2.2.2.2 ⟨l, hl, he⟩

theorem fresh_R_startIn {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {R R' : Region} {τR : Ty} {a : Atom} (h : RegionFreshEnvs R' Γ Sg C A N U) (hR : R ≠ R') :
    RegionFreshEnvs R' Γ Sg (Function.update C (Loc.root a R) (some (.start R τR)))
      (sA2 Θ A R τR a) (N ∪ rootFamily decls (Function.update Θ R (some τR)) a R) U := by
  refine ⟨h.1, h.2.1, notin_cenv_update_r h.2.2.1 hR
    (by simp [LocExpr.locs, locRegions]) (by simp [LocExpr.bareRegions]; exact hR.symm),
    notin_occ_start (notin_occ_ins h.2.2.2.1 hR) hR, ?_, h.2.2.2.2.2⟩
  rintro ⟨l, hl | hl, he⟩
  · exact h.2.2.2.2.1 ⟨l, hl, he⟩
  · simp only [rootFamily, Set.mem_ofPred_eq] at hl; exact hR (hl.2.1 ▸ he)

theorem fresh_A_startIn {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {R : Region} {τR : Ty} {a a' : Atom} (h : AtomFreshEnvs a' Γ Sg C A N U) (ha : a ≠ a') :
    AtomFreshEnvs a' Γ Sg (Function.update C (Loc.root a R) (some (.start R τR)))
      (sA2 Θ A R τR a) (N ∪ rootFamily decls (Function.update Θ R (some τR)) a R) U := by
  refine ⟨h.1, h.2.1, notin_cenv_update_a h.2.2.1 ha (by simp [LocExpr.locs, locAtoms]),
    notin_atoms_start (atoms_insertUnstarted h.2.2.2.1) ha, ?_, h.2.2.2.2.2⟩
  rintro ⟨l, hl | hl, he⟩
  · exact h.2.2.2.2.1 ⟨l, hl, he⟩
  · simp only [rootFamily, Set.mem_ofPred_eq] at hl; exact ha (hl.1 ▸ he)

theorem fresh_R_clause {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {R' : Region} {bs : List (Var × LTy)} (h : RegionFreshEnvs R' Γ Sg C A N U)
    (hb : ∀ b ∈ bs, b.2.loc.pos.region ≠ R') :
    RegionFreshEnvs R' (TEnv.extend Γ bs) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) C A N U := by
  refine ⟨notin_tenv_extend_r h.1 hb, ?_, h.2.2⟩
  rintro ⟨l, hl | ⟨b, hb', rfl⟩, he⟩
  · exact h.2.1 ⟨l, hl, he⟩
  · exact hb b hb' he

theorem fresh_A_clause {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {a' : Atom} {bs : List (Var × LTy)} (h : AtomFreshEnvs a' Γ Sg C A N U)
    (hb : ∀ b ∈ bs, b.2.loc.atom ≠ a') :
    AtomFreshEnvs a' (TEnv.extend Γ bs) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) C A N U := by
  refine ⟨notin_tenv_extend_a h.1 hb, ?_, h.2.2⟩
  rintro ⟨l, hl | ⟨b, hb', rfl⟩, he⟩
  · exact h.2.1 ⟨l, hl, he⟩
  · exact hb b hb' he

/-- Freshness survives a `let` whose bound expression wrote `L^ρ`. -/
theorem fresh_R_afterWrite {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {R' : Region} {F : Path → Option Atom} {L : Atom} {ρ : Pos} {τ : Ty} {x : Var}
    (h : RegionFreshEnvs R' Γ Sg C A N U) (hρ : ρ.region ≠ R') :
    RegionFreshEnvs R' (Function.update Γ x (some ⟨τ, ⟨L, ρ⟩⟩)) (Sg ∪ {⟨L, ρ⟩}) C
      (wA Θ A F L ρ) (N \ {⟨L, ρ⟩}) (insert ⟨L, ρ⟩ U) := by
  refine ⟨notin_tenv_update_r h.1 hρ, ?_, h.2.2.1, notin_occ_wA h.2.2.2.1 hρ, ?_, ?_⟩
  · rintro ⟨l, hl | hl, he⟩
    · exact h.2.1 ⟨l, hl, he⟩
    · simp at hl; subst hl; exact hρ he
  · rintro ⟨l, ⟨hl, -⟩, he⟩; exact h.2.2.2.2.1 ⟨l, hl, he⟩
  · rintro ⟨l, hl, he⟩
    simp only [Set.mem_insert_iff] at hl
    rcases hl with rfl | hl
    · exact hρ he
    · exact h.2.2.2.2.2 ⟨l, hl, he⟩

theorem fresh_A_afterWrite {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {a' : Atom} {F : Path → Option Atom} {L : Atom} {ρ : Pos} {τ : Ty} {x : Var}
    (h : AtomFreshEnvs a' Γ Sg C A N U) (hF : A ρ.region = some (.started F)) (hL : L ≠ a') :
    AtomFreshEnvs a' (Function.update Γ x (some ⟨τ, ⟨L, ρ⟩⟩)) (Sg ∪ {⟨L, ρ⟩}) C
      (wA Θ A F L ρ) (N \ {⟨L, ρ⟩}) (insert ⟨L, ρ⟩ U) := by
  refine ⟨notin_tenv_update_a h.1 hL, ?_, h.2.2.1, notin_atoms_wA h.2.2.2.1 hF hL, ?_, ?_⟩
  · rintro ⟨l, hl | hl, he⟩
    · exact h.2.1 ⟨l, hl, he⟩
    · simp at hl; subst hl; exact hL he
  · rintro ⟨l, ⟨hl, -⟩, he⟩; exact h.2.2.2.2.1 ⟨l, hl, he⟩
  · rintro ⟨l, hl, he⟩
    simp only [Set.mem_insert_iff] at hl
    rcases hl with rfl | hl
    · exact hL he
    · exact h.2.2.2.2.2 ⟨l, hl, he⟩

/-! ### A two-clause `case` on a `Nat` variable -/

/-- `case x of Z -> eZ | S (m : Nat@a3^ρ) -> eS`, T-Case with its two T-Pattern
premises, both clauses at one shared output triple. -/
noncomputable def caseNatR {FD : List FunDecl} {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv)
    (A : AEnv) (N U : LocSet) (A' : AEnv) (N' U' : LocSet) (x : Var) (l1 : Loc) (eZ eS : Expr)
    (m : Var) (a3 : Atom) (t : LTy)
    (hx : Γ x = some ⟨tNat, l1⟩) (hS : l1 ∈ Sg) (hR : Θ l1.pos.region = some tNat)
    (hp : l1.pos.path = [])
    (hfreshS : AtomFreshEnvs a3 Γ Sg C A N U) (hresS : t.loc ≠ ⟨a3, l1.pos⟩)
    (DZ : HasType decls FD Θ ⟨TEnv.extend Γ [], Sg ∪ {l | ∃ b ∈ ([] : List (Var × LTy)), b.2.loc = l},
      C, A, N, U, A', N', U', eZ, t⟩)
    (DS : HasType decls FD Θ ⟨TEnv.extend Γ [(m, ⟨tNat, ⟨a3, l1.pos⟩⟩)],
      Sg ∪ {l | ∃ b ∈ [(m, (⟨tNat, ⟨a3, l1.pos⟩⟩ : LTy))], b.2.loc = l},
      C, A, N, U, A', N', U', eS, t⟩) :
    HasType decls FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U',
      .case (.var x) [.mk kZ [] eZ, .mk kS [(m, ⟨tNat, ⟨a3, l1.pos⟩⟩)] eS], t⟩ :=
  HasType.tCase Γ Sg C A N U A' N' U' (.var x) tNat l1 _ t
    (HasType.tVar Γ Sg C A N U x tNat tNat l1 hx hS hR (by rw [hp]; exact .nil _))
    (by simp [Pat.con, kZ, kS])
    (fun K' τs' h => by
      rw [inCtors_iff] at h
      rcases h with ⟨h, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
      · exact absurd h (by decide)
      · exact ⟨_, List.mem_cons_self .., rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩)
    (fun i => match i with
      | ⟨0, _⟩ => PatType.tPat tNat l1 Γ Sg C A N U A' N' U' kZ [] eZ t [] inC_Z rfl
          (fun i hi => absurd hi (by simp)) (by simp) List.nodup_nil List.nodup_nil (by simp) DZ
      | ⟨1, _⟩ => PatType.tPat tNat l1 Γ Sg C A N U A' N' U' kS [(m, ⟨tNat, ⟨a3, l1.pos⟩⟩)] eS t
          [tNat] inC_S rfl (fun i hi _ => by simp at hi; subst hi; simp)
          (by simpa using hfreshS) (by simp) (by simp) (by simpa using hresS) DS
      | ⟨n + 2, h⟩ => absurd h (by simp))

/-! ### Calls, and writes that leave `A` unchanged -/

/-- Re-writing the root of a region whose family is the constant family of the
same atom leaves `A` unchanged. -/
theorem wA_const {Θ : Theta} {A : AEnv} {F : Path → Option Atom} {L : Atom} {ρ : Pos} {τ : Ty}
    (hF : A ρ.region = some (.started F)) (hFL : ∀ π, F π = if π = [] then some L else none)
    (_hΘ : Θ ρ.region = some τ) (_hp : ρ.path = []) : wA Θ A F L ρ = A := by
  funext r
  by_cases h : r = ρ.region
  · subst h
    simp only [wA, AEnv.set, Function.update_self, hF, Option.some.injEq, AState.started.injEq]
    funext π
    simp only [famDescUpdate, inDesc_iff, _hp, hFL, _hΘ]
    by_cases hπ : π = [] <;> simp [hπ]
  · simp [wA, AEnv.set, Function.update_of_ne h]

theorem fdu_fdu {Θ : Theta} (F : Path → Option Atom) (R : Region) (π : Path) (L₁ L₂ : Atom) :
    famDescUpdate decls Θ (famDescUpdate decls Θ F R π L₁) R π L₂ = famDescUpdate decls Θ F R π L₂ := by
  funext π'; simp only [famDescUpdate]; split_ifs <;> rfl

theorem constFam_eq {Θ : Theta} {R : Region} {L : Atom} {τ : Ty} (h : Θ R = some τ) (π : Path) :
    constFam decls Θ R L π = if π = [] then some L else none := by
  simp [constFam, h]

/-- The scheme `∀ L0^R0. Nat@L0^R0` of a function with no parameters. -/
def sch0 : Scheme := ⟨[(⟨10⟩, ⟨10⟩)], [], ⟨tNat, ⟨⟨10⟩, ⟨⟨10⟩, []⟩⟩⟩⟩

/-- T-App for a call `f [L^ρ] []` of a function with scheme `sch0`, outputs
simplified to `A`, `N ∖ {L^ρ}`, `U ∪ {L^ρ}`. -/
noncomputable def app0 {FD : List FunDecl} {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv)
    (A : AEnv) (N U : LocSet) (f : Var) (body : Expr) (L : Atom) (ρ : Pos)
    (hfun : FunctionLookup FD f sch0 [] body) (hR : Θ ρ.region = some tNat) (hp : ρ.path = [])
    (hN : (⟨L, ρ⟩ : Loc) ∈ N) (hlink : ¬ InFieldLinks C ⟨L, ρ⟩)
    (hA : AObs decls Θ A ρ (.loc ⟨L, ρ⟩)) :
    HasType decls FD Θ ⟨Γ, Sg, C, A, N, U, A, N \ {⟨L, ρ⟩}, insert ⟨L, ρ⟩ U,
      .app f [⟨L, ρ⟩] [], ⟨tNat, ⟨L, ρ⟩⟩⟩ :=
  castOut rfl
    (by
      obtain ⟨r, p⟩ := ρ
      simp only at hp; subst hp
      ext ⟨a, q⟩; simp [Pos.extend])
    (by ext l; simp [or_comm])
    (HasType.tApp Γ Sg C A N U f sch0 [] body [⟨L, ρ⟩] [] ⟨L, ρ⟩ tNat hfun
      ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩ rfl
      (fun i κ hi hκ _ _ _ => by simp [sch0] at hi hκ; subst hi; subst hκ; rfl) rfl hR
      (by rw [hp]; exact .nil _) hN hlink hA
      (fun πc h hne => absurd ((pathOf_iff _ _).1 h) hne)
      (fun πc h hne => absurd ((pathOf_iff _ _).1 h) hne)
      (fun πc h hne => absurd ((pathOf_iff _ _).1 h) hne)
      (fun i => absurd i.2 (by simp)))

/-! ## Names shared by the examples -/

def rR : Region := ⟨0⟩
def rR2 : Region := ⟨1⟩
def rR3 : Region := ⟨3⟩
def rR1 : Region := ⟨5⟩
def rR0 : Region := ⟨10⟩
def rRa : Region := ⟨11⟩
def aL : Atom := ⟨0⟩
def aL1 : Atom := ⟨1⟩
def aL2 : Atom := ⟨2⟩
def aL3 : Atom := ⟨3⟩
def aL4 : Atom := ⟨4⟩
def aL5 : Atom := ⟨5⟩
def aL6 : Atom := ⟨6⟩
def aL7 : Atom := ⟨7⟩
def aL0 : Atom := ⟨10⟩
def aLa : Atom := ⟨11⟩
def vq : Var := ⟨0⟩
def vn : Var := ⟨1⟩
def vm : Var := ⟨2⟩
def vp : Var := ⟨3⟩
def vy : Var := ⟨4⟩
def vf : Var := ⟨5⟩
def vx : Var := ⟨6⟩
def vz : Var := ⟨7⟩

/-- The environment simp set of the typing derivations. -/
macro "rsimp" : tactic => `(tactic| simp [Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, AEnv.start, AEnv.insertUnstarted, AEnv.remove, Function.update_apply,
  InFieldLinks, LocExpr.IsAdvField, Loc.mk.injEq, Pos.mk.injEq, AObs, AtomFreshEnvs,
  RegionFreshEnvs, TEnv.atoms, TEnv.regions, LocSet.atoms, LocSet.regions, CEnv.atoms,
  CEnv.regions, AEnv.atoms, AEnv.regionsOcc, locAtoms, locRegions, LocExpr.locs,
  LocExpr.bareRegions, wA, sA2, sA3, bootJudg, TEnv.extend, paramEnv, Θb, bootC, rR, rR2, rR3, rR1, rR0, rRa, aL, aL1, aL2, aL3, aL4, aL5, aL6,
  aL7, aL0, aLa])



/-- Freshness of a region / atom at the bootstrap environments of T-Program. -/
theorem bootR_fresh {Θ : Theta} {R R' : Region} {L : Atom} {τ : Ty} (h : R' ≠ R) :
    RegionFreshEnvs R (fun _ => none) ∅ (bootC R' L τ) (bootA decls Θ R' L)
      (rootFamily decls Θ L R') ∅ :=
  ⟨notin_tenv_empty_r, by simp [LocSet.regions], bootC_regions h, notin_occ_bootA h,
    notin_locset_r (fun l hl => by simp only [rootFamily, Set.mem_ofPred_eq] at hl; rw [hl.2.1]; exact h),
    by simp [LocSet.regions]⟩

theorem bootA_fresh {Θ : Theta} {R : Region} {L a : Atom} {τ : Ty} (h : L ≠ a) :
    AtomFreshEnvs a (fun _ => none) ∅ (bootC R L τ) (bootA decls Θ R L)
      (rootFamily decls Θ L R) ∅ :=
  ⟨notin_tenv_empty_a, by simp [LocSet.atoms], bootC_atoms h, notin_atoms_bootA h,
    notin_locset_a (fun l hl => by simp only [rootFamily, Set.mem_ofPred_eq] at hl; rw [hl.1]; exact h),
    by simp [LocSet.atoms]⟩


/-! ## Runs -/

/-- The initial location map `M₀ = {L^R ↦ c₀}` of lem:initial-cfgwf (the same
definition as in `SoCal.Examples.Common`). -/
def initM (b : Boot) (c₀ : Cursor) : MEnv :=
  Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀)

/-- Prepend a step to a run (as `ms_cons` in L12). -/
theorem ms_cons {DD : Decls} {FD : List FunDecl} {Θ Θ₁ Θ₂ : Theta} {S S₁ S₂ : Store}
    {M M₁ M₂ : MEnv} {e e₁ e₂ : Expr} (h : Nonempty (Step DD FD Θ S M e Θ₁ S₁ M₁ e₁))
    (r : MultiStep DD FD Θ₁ S₁ M₁ e₁ Θ₂ S₂ M₂ e₂) : MultiStep DD FD Θ S M e Θ₂ S₂ M₂ e₂ := by
  obtain ⟨h⟩ := h; exact .step _ _ _ _ _ _ _ _ _ _ _ _ h r

/-- Restate a step's output (as `step_eq` in L12). -/
theorem step_eq {DD : Decls} {FD : List FunDecl} {Θ Θ' : Theta} {S S' S'' : Store}
    {M M' M'' : MEnv} {e e' e'' : Expr} (h : Step DD FD Θ S M e Θ' S' M' e')
    (hS : S' = S'') (hM : M' = M'') (he : e' = e'') :
    Nonempty (Step DD FD Θ S M e Θ' S'' M'' e'') := by
  subst hS hM he; exact ⟨h⟩

/-- A step whose left-hand term is restated. -/
theorem step_eq' {DD : Decls} {FD : List FunDecl} {Θ Θ' : Theta} {S S' S'' : Store}
    {M M' M'' : MEnv} {e₀ e e' e'' : Expr} (h : Step DD FD Θ S M e Θ' S' M' e')
    (h₀ : e = e₀) (hS : S' = S'') (hM : M' = M'') (he : e' = e'') :
    Nonempty (Step DD FD Θ S M e₀ Θ' S'' M'' e'') := by
  subst h₀ hS hM he; exact ⟨h⟩

theorem notin_M_update {a : Atom} {M : MEnv} {l : Loc} {c : Cursor} (h : a ∉ M.atoms)
    (hl : l.atom ≠ a) : a ∉ MEnv.atoms (Function.update M l (some c)) := by
  rintro ⟨l', hl', he⟩
  by_cases h' : l' = l
  · subst h'; exact hl he
  · rw [Function.update_of_ne h'] at hl'; exact h ⟨l', hl', he⟩

theorem notin_M_update_r {r : Region} {M : MEnv} {l : Loc} {c : Cursor} (h : r ∉ M.regions)
    (hl : l.pos.region ≠ r) : r ∉ MEnv.regions (Function.update M l (some c)) := by
  rintro ⟨l', hl', he⟩
  by_cases h' : l' = l
  · subst h'; exact hl he
  · rw [Function.update_of_ne h'] at hl'; exact h ⟨l', hl', he⟩

theorem notin_M_empty_a {a : Atom} : a ∉ MEnv.atoms (fun _ => none) := by
  rintro ⟨l, hl, -⟩; simp at hl

theorem notin_M_empty_r {r : Region} : r ∉ MEnv.regions (fun _ => none) := by
  rintro ⟨l, hl, -⟩; simp at hl

theorem notin_initM_a {b : Boot} {c : Cursor} {a : Atom} (h : b.L ≠ a) : a ∉ (initM b c).atoms :=
  notin_M_update notin_M_empty_a h

theorem notin_initM_r {b : Boot} {c : Cursor} {r : Region} (h : b.R ≠ r) :
    r ∉ (initM b c).regions :=
  notin_M_update_r notin_M_empty_r h

theorem notin_store_r {S : Store} {r : Region} (h : ∀ e ∈ S, e.1.pos.region ≠ r) :
    r ∉ S.regions := by
  intro hr
  simp only [Store.regions] at hr
  aesop

/-- The cursor `⟨n⟩` of a datatype without factored fields. -/
def cN (n : ℕ) : Cursor := .mk n fun _ => none

/-- The zero cursor `⟨0⟩`. -/
def c0 : Cursor := cN 0

theorem isCursor (τ : Ty) (n : ℕ) : IsCursor decls τ (cN n) :=
  .mk _ _ _ (fun _ => τ) (fun κ => by simpa using not_inFac τ κ) (by simp) (by simp)

theorem hzero (τ : Ty) : IsZeroCursor decls τ c0 :=
  .mk _ _ (fun _ => τ) (fun κ => by simpa using not_inFac τ κ) (by simp) (by simp)

/-- `M(a^{r.ε}) = c` resolves at a region whose type has the root path only. -/
theorem mres {Θ : Theta} {M : MEnv} {a : Atom} {r : Region} {c : Cursor} {τ : Ty}
    (hr : Θ r = some τ) (hM : M ⟨a, ⟨r, []⟩⟩ = some c) : MRes decls Θ M ⟨a, ⟨r, []⟩⟩ c :=
  ⟨[], [], τ, τ, c, hM, rfl, hr, .nil _, .nil _, rfl⟩

/-- The traversal of a field-less constructor `K` of `τ` read at cell `ρ[n]`:
from `⟨n⟩` to `⟨n+1⟩`. -/
def vwfNullary (S : Store) (ρ : Pos) (n : ℕ) (τ : Ty) (K : Con) (hK : InCtors decls τ K [])
    (hread : Holds S ρ n K) : VWF decls S ρ (cN n) τ (cN (n + 1)) :=
  VWF.data ρ n (fun _ => none) τ K [] 0 0 (fun _ => cN n)
    (fun j => j.elim0) (fun j => j.elim0) (fun _ => cN (n + 1)) (isCursor τ n) hread hK
    rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl (fun k => k.elim0)

/-- The traversal of `S Z` from the zero cursor at `ρ`: `S` at `ρ[0]`, then its
self-recursive field, `Z` at `ρ[1]`; it ends at `⟨2⟩` (as `vwfSZ` in
L12). -/
def vwfSZ (S : Store) (ρ : Pos) (h0 : Holds S ρ 0 kS) (h1 : Holds S ρ 1 kZ) :
    VWF decls S ρ c0 tNat (cN 2) :=
  VWF.data ρ 0 (fun _ => none) tNat kS [tNat] 0 1 (fun _ => c0) (fun j => j.elim0)
    (fun j => j.elim0) (fun k => cN (k.1 + 1)) (isCursor tNat 0) h0 inC_S rfl rfl rfl
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
    (fun k => match k with | ⟨0, _⟩ => vwfNullary S ρ 1 tNat kZ inC_Z h1)

/-! ## The type-safety instantiation -/

/-- lem:initial-cfgwf for an admitted program typed at `⟨τ, l⟩`: the initial
configuration `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` is well formed at `τ`. -/
theorem TypableAt.initial {P : Program} {b : Boot} {τ : Ty} {l : Loc} (h : TypableAt P b ⟨τ, l⟩)
    (hadm : Admitted P b) {c₀ : Cursor} (hc₀ : IsZeroCursor P.decls b.τ c₀) :
    CfgWF P.decls P.funs (programTheta P b) b [] (initM b c₀) P.main τ := by
  obtain ⟨hcons, hdecl, hsb, -⟩ := hadm
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := h
  exact (thm_type_safety hcons hdecl hsb Dp hc₀ (.refl _ _ _ _)).2.1

/-- thm:type-safety for an admitted program typed at `⟨τ, l⟩`, at a run to a
value: the reached configuration extends `Θ_{P;b}`, is well formed at `τ`, and
is final. -/
theorem TypableAt.final {P : Program} {b : Boot} {τ : Ty} {l : Loc} (h : TypableAt P b ⟨τ, l⟩)
    (hadm : Admitted P b) {c₀ : Cursor} (hc₀ : IsZeroCursor P.decls b.τ c₀)
    {Θk : Theta} {Sk : Store} {Mk : MEnv} {ek : Expr}
    (hs : MultiStep P.decls P.funs (programTheta P b) [] (initM b c₀) P.main Θk Sk Mk ek)
    (hv : ek.IsVal) :
    Theta.Ext (programTheta P b) Θk ∧ CfgWF P.decls P.funs Θk b Sk Mk ek τ ∧ ek.IsVal := by
  obtain ⟨hcons, hdecl, hsb, -⟩ := hadm
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := h
  have h := thm_type_safety hcons hdecl hsb Dp hc₀ hs
  exact ⟨h.1, h.2.1, hv⟩

end SoCal.Examples.Region

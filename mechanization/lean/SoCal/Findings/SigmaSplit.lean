/-
This module shows that lem:sigma-split's item ss:wf, with the factorization
`σ = σ_par ∘ σ_out` read "as an action on locations" at every location, is
false at a call where a parameter region equals the result region.

At such a call `σ_par` is `σ`'s own action at the
parameter regions other than `R`, together with, "at the one position
`R'_out.π`", the atom map carrying each parameter atom `L_i` at `R` to its
target atom `L_i'`. `R'_out` is a caller region, not a domain region of `σ`,
so `σ` fixes every location standing there; `σ_out` fixes it too (its one
domain region is `R`); but `σ_par` renames a location at `R'_out.π` whose atom
is a parameter atom. So the composite and `σ` differ at `L_i^{R'_out.π}`,
whatever set of positions (containing `R'_out.π`) the atom map is read at.
The locations the proof reads (the freshened body's and its environments')
never carry a parameter atom at `R'_out`, so every use in lem:preservation-ap
stands; the reading refuted here quantifies over every location. The formalism
document states the factorization at the domain regions of `σ`, and remarks
that it fails off them; `lem_sigma_split` (SoCal/Results/SigmaSplit) proves
lem:sigma-split.

Instance (every hypothesis of the lemma holds): one datatype `τ = K` (nullary);
`Θ = {R ↦ τ, R' ↦ τ}`; one declaration
`f : ∀ L₁^R, L^R. τ@L₁^R → τ@L^R`, `f x = K L^R`, typed by T-FunctionDef at a
clause-complete body derivation; the program `f [L₁'^{R'.ε}, L_o^{R'.ε}] (L₁'^{R'.ε})`;
the empty supply (the body binds nothing, so `Freshen` is the identity);
`Σ = {L₁'^{R'.ε}}`, `N = {L_o^{R'.ε}}`. The location `L₁^{R'.ε}` is fixed by
`σ` and sent to `L₁'^{R'.ε}` by `σ_par ∘ σ_out`.

In addition, `σ_par` is not a location substitution in def:locsubst's sense at
such a call (an atom map at a position is not a root with a target), so
def:locsubst's well-formedness does not cover it; ss:wf describes `σ_par` as
a relocation instead.
-/
import SoCal.Findings.RenameAtom
import SoCal.Results.ApChainSigma

namespace SoCal.Findings.SigmaSplit

open Findings.RenameAtom

/-- lem:sigma-split's `σ_par`: `σ`'s own action at
every parameter region other than `R`; at the positions `W` where the atom map
is read ("at the one position `R'_out.π`"), the atom map
carrying each parameter atom at `R` to its target atom and fixing every other
atom (the result atom `L` among them); the identity elsewhere. -/
noncomputable def sigmaPar (σ : LocSubst) (L : Atom) (R : Region) (W : Set Pos) (l : Loc) : Loc :=
  open Classical in
  if l.pos.region ≠ R ∧ σ.IsDomain l.pos.region then σ.loc l
  else if l.pos ∈ W then ⟨if l.atom = L then l.atom else σ.atomMap R l.atom, l.pos⟩ else l

/-- lem:sigma-split, item ss:wf's factorization as an action on locations,
under the lemma's hypotheses: `⊢wfdecl`; the program's binder discipline;
`Function(f)` with its body typed by T-FunctionDef at a clause-complete body
derivation; `e = Freshen(e₀)`; `σ` the call location substitution at a call's
location vector with T-App's consistency premise; the output target in `N`,
the parameter targets in `Σ`, `Σ ∩ N = ∅`. Some reading of "at the one
position `R'_out.π`" (a set `W` of positions containing it) makes
`σ = σ_par ∘ σ_out` on every location. -/
def Statement : Prop :=
  ∀ (DD : Decls) (FD : List FunDecl) (Θ : Theta) (whole : Expr) (Lb : Atom) (Rb : Region)
    (f : Var) (ts : Scheme) (xs : List Var) (e₀ e : Expr) (s rest : Supply) (S : Store) (M : MEnv)
    (fd : FunDecl) (locs : List Loc) (vs : List Val) (lout : Loc) (Sg N : LocSet),
    WfDecl DD → SinglyBound whole FD Lb Rb →
    FunctionLookup FD f ts xs e₀ → fd ∈ FD → fd.name = f →
    (∀ fd' ∈ FD, fd'.name = f → ∃ h : FunOk DD FD Θ fd', h.BodyCC) →
    s.FreshFor FD Θ S M whole → freshenE Ren.id s e₀ = some (e, rest) →
    ts.Shaped vs.length → locs.length = vs.length + 1 →
    (∀ i κ (hi : i < ts.quant.length) (hκ : κ < ts.quant.length)
      (hi' : i < locs.length) (hκ' : κ < locs.length),
      ts.quant[i].2 = ts.quant[κ].2 → locs[i].pos = locs[κ].pos) →
    locs[vs.length]? = some lout → lout ∈ N →
    (∀ l ∈ locs.take vs.length, l ∈ Sg) → Sg ∩ N = ∅ →
    ∃ W : Set Pos, lout.pos ∈ W ∧ ∀ l : Loc,
      (⟨ts.quant, locs⟩ : LocSubst).loc l =
        sigmaPar ⟨ts.quant, locs⟩ ts.res.loc.atom ts.res.loc.pos.region W (sigmaOut fd lout |>.loc l)

/-! ### The instance -/

def R : Region := ⟨10⟩
def R' : Region := ⟨11⟩
def L₁ : Atom := ⟨10⟩
def Lr : Atom := ⟨11⟩
def L₁' : Atom := ⟨12⟩
def Lo : Atom := ⟨13⟩
def fx : Var := ⟨1⟩
def Lb : Atom := ⟨20⟩
def Rb : Region := ⟨20⟩

noncomputable def Θs : Theta := fun r => if r = R ∨ r = R' then some τ else none

def sch : Scheme := ⟨[(L₁, R), (Lr, R)], [⟨τ, Loc.root L₁ R⟩], ⟨τ, Loc.root Lr R⟩⟩
def bodyE : Expr := .datacon K (Loc.root Lr R) []
def fd₀ : FunDecl := ⟨fx, sch, [x], bodyE⟩
def FD₀ : List FunDecl := [fd₀]
def t₁ : Loc := ⟨L₁', ⟨R', []⟩⟩
def lo : Loc := ⟨Lo, ⟨R', []⟩⟩
def locs₀ : List Loc := [t₁, lo]
def vs₀ : List Val := [.locval t₁]
def whole₀ : Expr := .app fx locs₀ vs₀
def s₀ : Supply := ⟨[], [], []⟩

theorem wf : WfDecl DD₀ where
  names_unique := by simp [DD₀]
  complete := by
    intro d hd K' τs hK τ' hτ'
    simp only [DD₀, List.mem_singleton] at hd; subst hd
    simp only [List.mem_singleton, Prod.mk.injEq] at hK; obtain ⟨-, rfl⟩ := hK
    simp at hτ'
  ordered := by
    intro d hd K' τs hK
    simp only [DD₀, List.mem_singleton] at hd; subst hd
    simp only [List.mem_singleton, Prod.mk.injEq] at hK; obtain ⟨-, rfl⟩ := hK
    exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => absurd h (Nat.not_lt_zero _)⟩
  acyclic := by
    have hp : ∀ a b, ¬ Packs DD₀ a b := by
      rintro a b ⟨K', τs, ⟨d, hd, -, hK⟩, hb, -⟩
      simp only [DD₀, List.mem_singleton] at hd; subst hd
      simp only [List.mem_singleton, Prod.mk.injEq] at hK; obtain ⟨-, rfl⟩ := hK
      simp at hb
    intro τ' h
    cases h with
    | single h => exact hp _ _ h
    | tail _ h => exact hp _ _ h
  inhabited := by
    intro d hd
    simp only [DD₀, List.mem_singleton] at hd; subst hd
    simp

theorem hΘR : Θs R = some τ := by simp [Θs]

theorem regPath_R {π : Path} : RegPath DD₀ Θs R π ↔ π = [] := by
  constructor
  · rintro ⟨τ', h1, h2⟩
    rw [hΘR] at h1; cases h1; exact pathOf_τ h2
  · rintro rfl; exact ⟨τ, hΘR, .nil _⟩

/-- T-DataConstructor's output family equals the constant family it wrote. -/
theorem out_A :
    (bootA DD₀ Θs R Lr).set (Loc.root Lr R).pos.region
      (.started (famDescUpdate DD₀ Θs (constFam DD₀ Θs R Lr) (Loc.root Lr R).pos.region
        (Loc.root Lr R).pos.path Lr)) = bootA DD₀ Θs R Lr := by
  have hI : ∀ π, InDesc DD₀ Θs R [] π ↔ π = [] := fun π =>
    ⟨fun ⟨τR, τp, πc, h1, h2, h3, h4⟩ => by
      rw [hΘR] at h1; cases h1; cases h2; simpa [pathOf_τ h3] using h4,
     by rintro rfl; exact ⟨τ, τ, [], hΘR, .nil _, .nil _, rfl⟩⟩
  have hF : famDescUpdate DD₀ Θs (constFam DD₀ Θs R Lr) R [] Lr = constFam DD₀ Θs R Lr := by
    funext π
    simp only [famDescUpdate, constFam, hI, regPath_R]
    split_ifs <;> rfl
  funext R₁
  simp only [AEnv.set, Loc.root, hF]
  by_cases h : R₁ = R
  · subst h; simp [bootA]
  · simp [bootA, h]

theorem mem_family {l : Loc} : l ∈ rootFamily DD₀ Θs Lr R ↔ l = Loc.root Lr R := by
  constructor
  · rintro ⟨ha, hr, hp⟩
    rw [regPath_R] at hp
    obtain ⟨a, ⟨r, p⟩⟩ := l
    simp only at ha hr hp; subst ha hr hp; rfl
  · rintro rfl; exact ⟨rfl, rfl, regPath_R.2 rfl⟩

/-- The body's T-DataConstructor derivation. -/
noncomputable def Dbody : HasType DD₀ FD₀ Θs
    ⟨paramEnv [x] [⟨τ, Loc.root L₁ R⟩], {l | ∃ q ∈ sch.quant.take 1, l = Loc.root q.1 q.2},
      fun _ => none, bootA DD₀ Θs R Lr, rootFamily DD₀ Θs Lr R, ∅,
      (bootA DD₀ Θs R Lr).set (Loc.root Lr R).pos.region
        (.started (famDescUpdate DD₀ Θs (constFam DD₀ Θs R Lr) (Loc.root Lr R).pos.region
          (Loc.root Lr R).pos.path Lr)),
      ((rootFamily DD₀ Θs Lr R \ ({⟨Lr, (Loc.root Lr R).pos⟩} : LocSet)) \
          {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] τ ∧ l = ⟨(fun _ => Lr) j, (Loc.root Lr R).pos⟩}) \
        {l | l.atom = Lr ∧ l.pos.region = (Loc.root Lr R).pos.region ∧ ∃ (κ : Key) (π' : Path),
          PathOf DD₀ τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = (Loc.root Lr R).pos.path ++ κ :: π'},
      ((∅ \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] τ ∧ l = ⟨Lr, (Loc.root Lr R).pos.child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < ([] : List Ty).length - numFactored [] τ ∧
            l = ⟨(fun _ => Lr) t, (Loc.root Lr R).pos⟩}) ∪ {⟨Lr, (Loc.root Lr R).pos⟩},
      bodyE, ⟨τ, Loc.root Lr R⟩⟩ := by
  have hA : bootA DD₀ Θs R Lr (Loc.root Lr R).pos.region = some (.started (constFam DD₀ Θs R Lr)) := by
    simp [bootA, Loc.root]
  have hAobs : AObs DD₀ Θs (bootA DD₀ Θs R Lr) (Loc.root Lr R).pos (.loc ⟨Lr, (Loc.root Lr R).pos⟩) :=
    ⟨⟨τ, hΘR, .nil _⟩, Or.inr ⟨_, Lr, hA, by simp [constFam, Loc.root, regPath_R], rfl⟩⟩
  exact .tData _ _ _ _ _ _ K Lr (Loc.root Lr R).pos [] τ τ [] (fun _ => Lr) (fun _ => Lr) _
    ⟨⟨τ, [(K, [])]⟩, List.mem_singleton_self _, rfl, List.mem_singleton_self _⟩
    hΘR (.nil _) rfl rfl
    (fun j h₁ h₂ => by simp [numFactored] at h₂; omega) (fun h => by simp at h)
    (fun k h₁ h₂ => by simp at h₂; omega) (mem_family.2 rfl) (fun ⟨le, h, _⟩ => by simp at h)
    (fun j h₁ h₂ => by simp [numFactored] at h₂; omega)
    (fun π' hπ hne => absurd (pathOf_τ hπ) hne)
    ⟨fun h => (by simp at h), fun _ => ⟨hAobs, mem_family.2 rfl⟩⟩
    (fun j h₁ h₂ => by simp [numFactored] at h₂; omega) (fun t ht => by simp at ht)
    hA (fun j => Fin.elim0 (by simpa [numFactored] using j))
    (fun t => Fin.elim0 (by simpa using t))

theorem hshape : sch.Shaped 1 := by
  refine ⟨rfl, rfl, fun i hi _ _ => ?_, fun _ => rfl⟩
  obtain rfl : i = 0 := by omega
  rfl

/-- T-FunctionDef for `f`. -/
noncomputable def funOk : FunOk DD₀ FD₀ Θs fd₀ :=
  .tFun fd₀ _ _ hshape (by decide) (List.nodup_singleton x)
    (Dbody.cast (by rw [out_A]; rfl))
    (by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro l ⟨-, ⟨⟨h₁, h₂⟩, -⟩, -⟩
      exact h₂ (mem_family.1 h₁))
    (by
      ext l
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_empty_iff_false, false_and, false_or,
        Set.mem_singleton_iff]
      rfl)
    ⟨τ, by simp [fd₀, sch, Θs, Loc.root]⟩

theorem funOk_cc : funOk.BodyCC := by
  show (Dbody.cast _).ClauseComplete
  refine HasType.cast_cc _ _ ⟨fun j => Fin.elim0 (by simpa [numFactored] using j),
    fun t => Fin.elim0 (by simpa using t)⟩

theorem hsb : SinglyBound whole₀ FD₀ Lb Rb := by
  refine ⟨by decide, by decide, fun ab h => by simp [whole₀, Expr.atomBinders] at h,
    fun rb h => by simp [whole₀, Expr.regionBinders] at h, fun i hi => ?_⟩
  obtain rfl : i = 0 := by simp [FD₀] at hi; omega
  refine ⟨fun a ha => ⟨?_, fun j hj hne => by simp [FD₀] at hj; omega⟩,
    fun r hr => ⟨?_, fun j hj hne => by simp [FD₀] at hj; omega⟩,
    fun ab h => by simp [FD₀, fd₀, bodyE, Expr.atomBinders] at h,
    fun rb h => by simp [FD₀, fd₀, bodyE, Expr.regionBinders] at h⟩
  · simp only [FD₀, fd₀, FunDecl.boundAtoms, sch, bodyE, Expr.atomBinders] at ha
    simp only [whole₀, locs₀, vs₀, Expr.atoms, Expr.locs, locAtoms, t₁, lo]
    simp [Expr.atomBinders] at ha; rcases ha with rfl | rfl <;> decide
  · simp only [FD₀, fd₀, FunDecl.boundRegions, sch, bodyE, Expr.regionBinders] at hr
    simp only [whole₀, locs₀, vs₀, Expr.regions, Expr.locs, Expr.bareRegions, locRegions, t₁, lo]
    simp [Expr.regionBinders] at hr; subst hr; decide

theorem hlookup : FunctionLookup FD₀ fx sch [x] bodyE :=
  ⟨fd₀, by simp [FD₀], rfl, rfl, rfl, rfl, fun fd' h _ => by simpa [FD₀] using h⟩

theorem hfresh : s₀.FreshFor FD₀ Θs [] (fun _ => none) whole₀ :=
  ⟨List.nodup_nil, List.nodup_nil, List.nodup_nil, fun a h => by simp [s₀] at h,
    fun r h => by simp [s₀] at h, fun v h => by simp [s₀] at h⟩

theorem hfr : freshenE Ren.id s₀ bodyE = some (bodyE, s₀) := rfl

theorem hcons : ∀ i κ (hi : i < sch.quant.length) (hκ : κ < sch.quant.length)
    (hi' : i < locs₀.length) (hκ' : κ < locs₀.length),
    sch.quant[i].2 = sch.quant[κ].2 → locs₀[i].pos = locs₀[κ].pos := by
  have hall : ∀ i (h : i < locs₀.length), locs₀[i].pos = ⟨R', []⟩ := by
    intro i h
    match i, h with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, h => exact absurd h (by simp [locs₀])
  intro i κ _ _ hi' hκ' _
  rw [hall i hi', hall κ hκ']

/-- The location `L₁^{R'.ε}`: `σ` fixes it, `σ_par ∘ σ_out` renames it, at every
reading of "the one position `R'_out.π`". -/
theorem counter (W : Set Pos) (hW : lo.pos ∈ W) :
    (⟨sch.quant, locs₀⟩ : LocSubst).loc ⟨L₁, ⟨R', []⟩⟩ ≠
      sigmaPar ⟨sch.quant, locs₀⟩ sch.res.loc.atom sch.res.loc.pos.region W
        ((sigmaOut fd₀ lo).loc ⟨L₁, ⟨R', []⟩⟩) := by
  have h₁ : (⟨sch.quant, locs₀⟩ : LocSubst).loc ⟨L₁, ⟨R', []⟩⟩ = ⟨L₁, ⟨R', []⟩⟩ := by decide
  have h₂ : (sigmaOut fd₀ lo).loc ⟨L₁, ⟨R', []⟩⟩ = ⟨L₁, ⟨R', []⟩⟩ := by decide
  have hdom : ¬ (⟨sch.quant, locs₀⟩ : LocSubst).IsDomain R' := by
    rintro ⟨q, hq, he⟩
    simp only [sch, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact absurd he (by decide)
  have hmap : (⟨sch.quant, locs₀⟩ : LocSubst).atomMap R L₁ = L₁' := by decide
  have hW' : (⟨L₁, ⟨R', []⟩⟩ : Loc).pos ∈ W := hW
  have hne : ¬ ((⟨L₁, ⟨R', []⟩⟩ : Loc).pos.region ≠ sch.res.loc.pos.region ∧
      (⟨sch.quant, locs₀⟩ : LocSubst).IsDomain (⟨L₁, ⟨R', []⟩⟩ : Loc).pos.region) := fun h => hdom h.2
  have hat : ¬ ((⟨L₁, ⟨R', []⟩⟩ : Loc).atom = sch.res.loc.atom) := by decide
  rw [h₁, h₂]
  simp only [sigmaPar, hne, hW', hat, ↓reduceIte]
  simp only [sch, Loc.root, hmap]
  decide

/-- lem:sigma-split's item ss:wf, read as an action on every location, is false. -/
theorem statement_false : ¬ Statement := by
  intro h
  obtain ⟨W, hW, hall⟩ := h DD₀ FD₀ Θs whole₀ Lb Rb fx sch [x] bodyE bodyE s₀ s₀ [] (fun _ => none)
    fd₀ locs₀ vs₀ lo {t₁} {lo} wf hsb hlookup (by simp [FD₀]) rfl
    (fun fd' h _ => by simp [FD₀] at h; subst h; exact ⟨funOk, funOk_cc⟩)
    hfresh hfr hshape rfl hcons rfl rfl
    (fun l hl => by simpa [locs₀, vs₀] using hl)
    (by ext l; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]; rintro rfl; decide)
  exact counter W hW (hall _)

end SoCal.Findings.SigmaSplit

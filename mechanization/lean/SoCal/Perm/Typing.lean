/-
thm:equivariance, typing part: every typing rule is carried by a name
permutation, node for node, in both directions.

`π.hasType` / `π.patType` carry a derivation rule for rule (`DNode.perm_rule`,
`DNode.perm_children`, `DNode.perm_subAt`, `DNode.perm_judgment`); `π.funOk`
and `π.progType` carry T-FunctionDef and T-Program. The converse directions
(`*_iff`) apply `π.symm` and the round-trip laws of `SoCal.Perm.Basic`.
Clause-completeness is preserved and reflected (`hasType_cc_iff`).

What each premise needs of the permutation.
* Surjectivity (a premise quantifies over every name, or reads a pushed-forward
  map or set at a key that need not be an image): T-LetLoc-Advance-Tags
  `hothers` and T-DataConstructor `hbelow` (`∀ Lx`, instantiated at
  `π⁻¹ Lx`); T-LetLoc-After `hbelow`, T-App `hothers` and T-Program `hroot`
  (`∀ l ∈ π N`, read at `π⁻¹ l`); T-App `hsrcs` (`¬ InSources`: the
  source's key ranges over all of `dom (π C)`); and every equation of
  environments in a premise or conclusion (`Function.update`, `A.set`,
  `A.start`, the set differences and comprehensions of `N`, `U`, `Σ`,
  `rootFamily`, `paramEnv`), which reads `π⁻¹ y = x ↔ y = π x`.
* Injectivity only (freshness, distinctness, inequalities, non-membership):
  `AtomFreshEnvs` (T-LetLoc-Start, -Advance-Tags, -Advance-Field, -After,
  T-Pattern) and `RegionFreshEnvs` (T-LetRegion); T-Pattern `hLdistinct`,
  `hxdistinct`, `hres`; T-FunctionDef `hatoms`, `hvars`; the `hres`
  inequalities of the `letloc` rules and T-LetRegion `hne`; T-App `hcons`
  (a region equation in the hypothesis is pulled back); the non-membership
  premises `hN''` and T-LetLoc-After `hN`; and the negated
  `InFieldLinks` premises (read at an image key).
* The remaining premises (memberships, `AObs`, `ChainRoot`, `FieldChain`,
  the `C` entries of T-DataConstructor, the `Θ` reads, `FunctionLookup`,
  `Scheme.Shaped`) need only the forward map and `π⁻¹ ∘ π = id`.
T-DataConstructor's value premises read `vs.getD j (.var ⟨0⟩)`, a fixed
variable, but only at an index below `|vs|` (`getD_map_lt`), where the
default is never read.
-/
import SoCal.Perm.Basic
import SoCal.Results.ShapeCore

namespace SoCal

namespace NamePerm

namespace Typing

variable (π : NamePerm)

/-! ### Names: the equivalences -/

@[simp] theorem loc_mk (a : Atom) (ρ : Pos) : π.loc ⟨a, ρ⟩ = ⟨π.a a, π.pos ρ⟩ := rfl
@[simp] theorem lty_mk (τ : Ty) (l : Loc) : π.lty ⟨τ, l⟩ = ⟨τ, π.loc l⟩ := rfl
@[simp] theorem pos_mk (R : Region) (p : Path) : π.pos ⟨R, p⟩ = ⟨π.r R, p⟩ := rfl

theorem symm_loc_eq {l m : Loc} : π.symm.loc l = m ↔ l = π.loc m := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

theorem symm_pos_eq {ρ σ : Pos} : π.symm.pos ρ = σ ↔ ρ = π.pos σ := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

theorem symm_a_eq {a b : Atom} : π.a.symm a = b ↔ a = π.a b := Equiv.symm_apply_eq _
theorem symm_r_eq {a b : Region} : π.r.symm a = b ↔ a = π.r b := Equiv.symm_apply_eq _

/-! ### Sets of locations: preimages under `π⁻¹` -/

theorem locSet_union (X Y : LocSet) : π.locSet (X ∪ Y) = π.locSet X ∪ π.locSet Y := rfl
theorem locSet_diff (X Y : LocSet) : π.locSet (X \ Y) = π.locSet X \ π.locSet Y := rfl
theorem locSet_inter (X Y : LocSet) : π.locSet (X ∩ Y) = π.locSet X ∩ π.locSet Y := rfl
theorem locSet_empty : π.locSet ∅ = ∅ := rfl

theorem locSet_singleton (l : Loc) : π.locSet {l} = {π.loc l} := by
  ext m; simp only [mem_locSet', Set.mem_singleton_iff, symm_loc_eq]

theorem locSet_fiber (L : Atom) (R : Region) (P : Path → Prop) :
    π.locSet {l | l.atom = L ∧ l.pos.region = R ∧ P l.pos.path} =
      {l | l.atom = π.a L ∧ l.pos.region = π.r R ∧ P l.pos.path} := by
  ext l
  simp only [mem_locSet', Set.mem_ofPred_eq, loc_atom, loc_pos, pos_region, pos_path, symm_a, symm_r,
    symm_a_eq, symm_r_eq]

theorem locSet_below (a : Atom) (q : Pos) (P : Path → Prop) :
    π.locSet {l | l.atom = a ∧ ∃ p, P p ∧ l.pos = q.extend p} =
      {l | l.atom = π.a a ∧ ∃ p, P p ∧ l.pos = (π.pos q).extend p} := by
  ext l
  simp only [mem_locSet', Set.mem_ofPred_eq, loc_atom, loc_pos, symm_a, symm_a_eq, symm_pos_eq,
    pos_extend]

theorem locSet_range {ι : Type} (P : ι → Prop) (f : ι → Loc) :
    π.locSet {l | ∃ j, P j ∧ l = f j} = {l | ∃ j, P j ∧ l = π.loc (f j)} := by
  ext l
  simp only [mem_locSet', Set.mem_ofPred_eq]
  refine exists_congr fun j => and_congr Iff.rfl ?_
  rw [symm_loc_eq]

theorem locSet_binders (bs : List (Var × LTy)) :
    π.locSet {l | ∃ b ∈ bs, b.2.loc = l} =
      {l | ∃ b ∈ bs.map (fun b => (π.v b.1, π.lty b.2)), b.2.loc = l} := by
  ext l
  simp only [mem_locSet', Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨(π.v b.1, π.lty b.2), List.mem_map_of_mem hb, by simp [h]⟩
  · rintro ⟨b', hb', h⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact ⟨b, hb, by rw [← h]; simp⟩

theorem locSet_roots (qs : List (Atom × Region)) :
    π.locSet {l | ∃ q ∈ qs, l = Loc.root q.1 q.2} =
      {l | ∃ q ∈ qs.map (fun q => (π.a q.1, π.r q.2)), l = Loc.root q.1 q.2} := by
  ext l
  simp only [mem_locSet', Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, h⟩
    refine ⟨(π.a q.1, π.r q.2), List.mem_map_of_mem hq, ?_⟩
    rw [symm_loc_eq] at h; rw [h]; rfl
  · rintro ⟨q', hq', h⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
    refine ⟨q, hq, ?_⟩
    rw [symm_loc_eq, h]; rfl


theorem locSet_range₂ {ι : Type} (P Q : ι → Prop) (f : ι → Loc) :
    π.locSet {l | ∃ j, P j ∧ Q j ∧ l = f j} = {l | ∃ j, P j ∧ Q j ∧ l = π.loc (f j)} := by
  ext l
  simp only [mem_locSet', Set.mem_ofPred_eq]
  refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [symm_loc_eq]

theorem mem_mk_pos {X : LocSet} {a : Atom} (q : Pos) :
    (⟨a, π.pos q⟩ : Loc) ∈ π.locSet X ↔ (⟨π.a.symm a, q⟩ : Loc) ∈ X := by
  rw [mem_locSet']; simp [loc]

/-! ### `Θ`-read predicates at a permuted region -/

theorem regPath_theta (DD : Decls) (Θ : Theta) (R : Region) :
    RegPath DD (π.theta Θ) (π.r R) = RegPath DD Θ R := by
  funext p; simp [RegPath]

theorem inDesc_theta (DD : Decls) (Θ : Theta) (R : Region) :
    InDesc DD (π.theta Θ) (π.r R) = InDesc DD Θ R := by
  funext p p'; simp [InDesc]

theorem rootFamily_perm (DD : Decls) (Θ : Theta) (L : Atom) (R : Region) :
    rootFamily DD (π.theta Θ) (π.a L) (π.r R) = π.locSet (rootFamily DD Θ L R) := by
  unfold rootFamily
  rw [locSet_fiber, regPath_theta]

theorem constFam_perm (DD : Decls) (Θ : Theta) (R : Region) (L : Atom) :
    constFam DD (π.theta Θ) (π.r R) (π.a L) = fun p => (constFam DD Θ R L p).map π.a := by
  funext p
  by_cases h : RegPath DD Θ R p <;> simp [constFam, regPath_theta, h]

theorem famUpdate_perm (F : Path → Option Atom) (p₀ : Path) (L : Atom) :
    (fun p => (famUpdate F p₀ L p).map π.a) = famUpdate (fun p => (F p).map π.a) p₀ (π.a L) := by
  funext p
  by_cases h : p = p₀
  · subst h; simp [famUpdate]
  · simp [famUpdate, Function.update_of_ne h]

theorem famDescUpdate_perm (DD : Decls) (Θ : Theta) (F : Path → Option Atom) (R : Region)
    (p₀ : Path) (L : Atom) :
    (fun p => (famDescUpdate DD Θ F R p₀ L p).map π.a) =
      famDescUpdate DD (π.theta Θ) (fun p => (F p).map π.a) (π.r R) p₀ (π.a L) := by
  funext p
  by_cases h : InDesc DD Θ R p₀ p <;> simp [famDescUpdate, inDesc_theta, h]

/-! ### Allocation environments -/

theorem astate_started (F : Path → Option Atom) :
    π.astate (.started F) = .started (fun p => (F p).map π.a) := rfl

theorem astate_unstarted : π.astate .unstarted = .unstarted := rfl

theorem astate_famUpdate (F : Path → Option Atom) (p₀ : Path) (L : Atom) :
    π.astate (.started (famUpdate F p₀ L)) =
      .started (famUpdate (fun p => (F p).map π.a) p₀ (π.a L)) := by
  rw [astate_started, famUpdate_perm]

theorem astate_famDescUpdate (DD : Decls) (Θ : Theta) (F : Path → Option Atom) (R : Region)
    (p₀ : Path) (L : Atom) :
    π.astate (.started (famDescUpdate DD Θ F R p₀ L)) =
      .started (famDescUpdate DD (π.theta Θ) (fun p => (F p).map π.a) (π.r R) p₀ (π.a L)) := by
  rw [astate_started, famDescUpdate_perm]

theorem aenv_update (A : AEnv) (R : Region) (v : Option AState) :
    π.aenv (Function.update A R v) = Function.update (π.aenv A) (π.r R) (v.map π.astate) := by
  funext R'
  by_cases h : R' = π.r R
  · subst h; simp
  · have h' : π.r.symm R' ≠ R := fun e => h (by rw [← e]; simp)
    simp [aenv, Function.update_of_ne h, Function.update_of_ne h']

theorem aenv_set (A : AEnv) (R : Region) (ap : AState) :
    π.aenv (A.set R ap) = (π.aenv A).set (π.r R) (π.astate ap) := by
  simp [AEnv.set, aenv_update]

theorem aenv_insertUnstarted (A : AEnv) (R : Region) :
    π.aenv (A.insertUnstarted R) = (π.aenv A).insertUnstarted (π.r R) := by
  simp [AEnv.insertUnstarted, aenv_update, astate]

theorem aenv_start (DD : Decls) (Θ : Theta) (A : AEnv) (R : Region) (L : Atom) :
    π.aenv (A.start DD Θ R L) = (π.aenv A).start DD (π.theta Θ) (π.r R) (π.a L) := by
  simp [AEnv.start, aenv_update, astate_started, constFam_perm]

theorem aenv_none : π.aenv (fun _ => none) = fun _ => none := rfl

theorem bootA_perm (DD : Decls) (Θ : Theta) (R : Region) (L : Atom) :
    π.aenv (bootA DD Θ R L) = bootA DD (π.theta Θ) (π.r R) (π.a L) := by
  funext R'
  simp only [aenv, bootA, symm_r_eq]
  split_ifs <;> simp [astate_started, constFam_perm]

theorem aenv_started {A : AEnv} {R : Region} {F : Path → Option Atom}
    (h : A R = some (.started F)) :
    π.aenv A (π.r R) = some (.started (fun p => (F p).map π.a)) := by
  simp [h, astate_started]

theorem aobs {DD : Decls} {Θ : Theta} {A : AEnv} {ρ : Pos} {o : Obs} (h : AObs DD Θ A ρ o) :
    AObs DD (π.theta Θ) (π.aenv A) (π.pos ρ) (π.obs o) := by
  obtain ⟨hp, h | ⟨F, L, hF, hL, rfl⟩⟩ := h
  · refine ⟨by simpa [regPath_theta] using hp, Or.inl ?_⟩
    obtain ⟨h1, rfl⟩ := h
    simp [h1, astate, obs]
  · refine ⟨by simpa [regPath_theta] using hp, Or.inr ⟨_, π.a L, aenv_started π hF, by simp [hL], rfl⟩⟩

/-! ### Variable environments and constraint environments -/

theorem tenv_update (Γ : TEnv) (x : Var) (t : Option LTy) :
    π.tenv (Function.update Γ x t) = Function.update (π.tenv Γ) (π.v x) (t.map π.lty) := by
  funext y
  by_cases h : y = π.v x
  · subst h; simp
  · have h' : π.v.symm y ≠ x := fun e => h (by rw [← e]; simp)
    simp [tenv, Function.update_of_ne h, Function.update_of_ne h']

theorem tenv_extend (Γ : TEnv) (bs : List (Var × LTy)) :
    π.tenv (TEnv.extend Γ bs) = TEnv.extend (π.tenv Γ) (bs.map fun b => (π.v b.1, π.lty b.2)) := by
  induction bs generalizing Γ with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨x, t⟩ := b
    simp only [TEnv.extend, List.map_cons, ih, tenv_update, Option.map_some]

theorem tenv_none : π.tenv (fun _ => none) = fun _ => none := rfl

theorem paramEnv_perm (xs : List Var) (ts : List LTy) :
    π.tenv (paramEnv xs ts) = paramEnv (xs.map π.v) (ts.map π.lty) := by
  funext y
  simp only [tenv, paramEnv]
  induction xs generalizing ts with
  | nil => simp
  | cons x xs ih =>
    cases ts with
    | nil => simp
    | cons t ts =>
      simp only [List.zip_cons_cons, List.find?_cons, List.map_cons]
      by_cases h : x = π.v.symm y
      · have h' : π.v x = y := by rw [h]; simp
        simp [h]
      · have h' : π.v x ≠ y := fun e => h (by rw [← e]; simp)
        simp only [h, h', decide_false]
        exact ih ts

theorem cenv_update (C : CEnv) (k : Loc) (v : Option LocExpr) :
    π.cenv (Function.update C k v) = Function.update (π.cenv C) (π.loc k) (v.map π.locExpr) := by
  funext m
  by_cases h : m = π.loc k
  · subst h; simp
  · have h' : π.symm.loc m ≠ k := fun e => h ((symm_loc_eq π).1 e)
    simp [cenv, Function.update_of_ne h, Function.update_of_ne h']

theorem cenv_none : π.cenv (fun _ => none) = fun _ => none := rfl

theorem cenv_eq_some {C : CEnv} {m : Loc} {le' : LocExpr} :
    π.cenv C m = some le' ↔ ∃ le, C (π.symm.loc m) = some le ∧ π.locExpr le = le' := by
  simp [cenv]

@[simp] theorem locExpr_pred (le : LocExpr) : (π.locExpr le).pred = le.pred.map π.loc := by
  cases le <;> rfl

@[simp] theorem locExpr_isAdvField (le : LocExpr) : (π.locExpr le).IsAdvField ↔ le.IsAdvField := by
  cases le <;> rfl

@[simp] theorem locExpr_locs (le : LocExpr) : (π.locExpr le).locs = le.locs.map π.loc := by
  cases le <;> rfl

@[simp] theorem locExpr_bareRegions (le : LocExpr) :
    (π.locExpr le).bareRegions = le.bareRegions.map π.r := by
  cases le <;> rfl

theorem inFieldLinks_iff (C : CEnv) (l : Loc) :
    InFieldLinks (π.cenv C) (π.loc l) ↔ InFieldLinks C l := by
  simp [InFieldLinks]

theorem inSources_iff (C : CEnv) (l : Loc) : InSources (π.cenv C) (π.loc l) ↔ InSources C l := by
  constructor
  · rintro ⟨l₁, le', h, hp⟩
    obtain ⟨le, h₀, rfl⟩ := (cenv_eq_some π).1 h
    rw [locExpr_pred, Option.map_eq_some_iff] at hp
    obtain ⟨m, hm, e⟩ := hp
    exact ⟨_, le, h₀, by rw [hm, π.loc_injective e]⟩
  · rintro ⟨l₁, le, h, hp⟩
    exact ⟨π.loc l₁, π.locExpr le, by simp [h], by simp [hp]⟩

theorem chainRoot {C : CEnv} {l l₀ : Loc} (h : ChainRoot C l l₀) :
    ChainRoot (π.cenv C) (π.loc l) (π.loc l₀) := by
  obtain ⟨hp, hlink, k, ls, h0, hk, hstep⟩ := h
  refine ⟨by simp [hp], by rwa [inFieldLinks_iff], k, fun i => π.a (ls i), by simp [h0],
    by simp [hk], fun i h1 h2 => ?_⟩
  obtain ⟨K, ki, t, e⟩ := hstep i h1 h2
  refine ⟨K, ki, π.lty t, ?_⟩
  have := cenv_apply π C ⟨ls i, l.pos⟩
  simp only [loc_mk, e, Option.map_some] at this
  simpa [locExpr] using this

theorem fieldChain {DD : Decls} {C : CEnv} {l₀ l' : Loc} {K : Con} {j : ℕ}
    (h : FieldChain DD C l₀ K j l') : FieldChain DD (π.cenv C) (π.loc l₀) K j (π.loc l') := by
  obtain ⟨hj, hp, ls, h0, hk, hstep⟩ := h
  refine ⟨hj, by simp [hp], fun i => π.a (ls i), by simp [h0], by simp [hk], fun k h1 h2 => ?_⟩
  obtain ⟨τk, hty, e⟩ := hstep k h1 h2
  refine ⟨τk, hty, ?_⟩
  have := cenv_apply π C ⟨ls k, l₀.pos⟩
  simp only [loc_mk, e, Option.map_some] at this
  simpa [locExpr] using this

/-! ### Freshness (injectivity) -/

theorem locAtoms_map (ls : List Loc) : locAtoms (ls.map π.loc) = (locAtoms ls).map π.a := by
  simp [locAtoms, Function.comp_def]

theorem locRegions_map (ls : List Loc) : locRegions (ls.map π.loc) = (locRegions ls).map π.r := by
  simp [locRegions, Function.comp_def]

theorem atomFresh {a : Atom} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (h : AtomFreshEnvs a Γ Sg C A N U) :
    AtomFreshEnvs (π.a a) (π.tenv Γ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N)
      (π.locSet U) := by
  obtain ⟨hΓ, hS, hC, hA, hN, hU⟩ := h
  have hX : ∀ {X : LocSet}, a ∉ LocSet.atoms X → π.a a ∉ LocSet.atoms (π.locSet X) := by
    rintro X hX ⟨l, hl, e⟩
    exact hX ⟨_, hl, by simp [e]⟩
  refine ⟨?_, hX hS, ?_, ?_, hX hN, hX hU⟩
  · rintro ⟨x, t, hx, e⟩
    simp only [tenv, Option.map_eq_some_iff] at hx
    obtain ⟨t₀, h₀, rfl⟩ := hx
    exact hΓ ⟨_, t₀, h₀, π.a.injective (by simpa using e)⟩
  · rintro ⟨l, le', hl, e⟩
    obtain ⟨le, h₀, rfl⟩ := (cenv_eq_some π).1 hl
    refine hC ⟨_, le, h₀, ?_⟩
    rcases e with e | e
    · exact Or.inl (by simp [e])
    · rw [locExpr_locs, locAtoms_map, List.mem_map] at e
      obtain ⟨b, hb, eb⟩ := e
      exact Or.inr (π.a.injective eb ▸ hb)
  · rintro ⟨R, F', p, hR, hp⟩
    simp only [aenv, Option.map_eq_some_iff] at hR
    obtain ⟨s, hs, e⟩ := hR
    cases s with
    | unstarted => cases e
    | started F =>
      simp only [astate_started, AState.started.injEq] at e
      subst e
      rw [Option.map_eq_some_iff] at hp
      obtain ⟨b, hb, eb⟩ := hp
      exact hA ⟨_, F, p, hs, π.a.injective eb ▸ hb⟩

theorem regionFresh {R : Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (h : RegionFreshEnvs R Γ Sg C A N U) :
    RegionFreshEnvs (π.r R) (π.tenv Γ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N)
      (π.locSet U) := by
  obtain ⟨hΓ, hS, hC, hA, hN, hU⟩ := h
  have hX : ∀ {X : LocSet}, R ∉ LocSet.regions X → π.r R ∉ LocSet.regions (π.locSet X) := by
    rintro X hX ⟨l, hl, e⟩
    exact hX ⟨_, hl, by simp [e]⟩
  refine ⟨?_, hX hS, ?_, ?_, hX hN, hX hU⟩
  · rintro ⟨x, t, hx, e⟩
    simp only [tenv, Option.map_eq_some_iff] at hx
    obtain ⟨t₀, h₀, rfl⟩ := hx
    exact hΓ ⟨_, t₀, h₀, π.r.injective (by simpa using e)⟩
  · rintro ⟨l, le', hl, e⟩
    obtain ⟨le, h₀, rfl⟩ := (cenv_eq_some π).1 hl
    refine hC ⟨_, le, h₀, ?_⟩
    rcases e with e | e | e
    · exact Or.inl (by simp [e])
    · rw [locExpr_locs, locRegions_map, List.mem_map] at e
      obtain ⟨b, hb, eb⟩ := e
      exact Or.inr (Or.inl (π.r.injective eb ▸ hb))
    · rw [locExpr_bareRegions, List.mem_map] at e
      obtain ⟨b, hb, eb⟩ := e
      exact Or.inr (Or.inr (π.r.injective eb ▸ hb))
  · intro hR
    apply hA
    simpa [AEnv.regionsOcc, aenv] using hR

/-! ### Terms -/

theorem pats_eq : ∀ ps : List Pat, π.pats ps = ps.map π.pat
  | [] => rfl
  | p :: ps => by simp [pats, pats_eq ps]

@[simp] theorem pat_con (p : Pat) : (π.pat p).con = p.con := by
  cases p; rfl

mutual
theorem expr_locvals : ∀ e : Expr, (π.expr e).locvals = e.locvals.map π.loc
  | .val v => by cases v <;> rfl
  | .app f ls vs => by
    simp only [expr, Expr.locvals, List.flatMap_map, List.map_flatMap]
    congr 1; funext v; cases v <;> rfl
  | .datacon K l vs => by
    simp only [expr, Expr.locvals, List.flatMap_map, List.map_flatMap]
    congr 1; funext v; cases v <;> rfl
  | .letE x t e₁ e₂ => by simp [expr, Expr.locvals, expr_locvals e₁, expr_locvals e₂]
  | .letloc l le e => by simp [expr, Expr.locvals, expr_locvals e]
  | .letregion R τ e => by simp [expr, Expr.locvals, expr_locvals e]
  | .case v ps => by
    have hv : (π.val v).locvals = v.locvals.map π.loc := by cases v <;> rfl
    simp [expr, Expr.locvals, pats_locvals ps, hv]
theorem pats_locvals : ∀ ps : List Pat, Pat.listLocvals (π.pats ps) = (Pat.listLocvals ps).map π.loc
  | [] => rfl
  | p :: ps => by simp [pats, Pat.listLocvals, pat_locvals p, pats_locvals ps]
theorem pat_locvals : ∀ p : Pat, (π.pat p).locvals = p.locvals.map π.loc
  | .mk K bs e => by simp [pat, Pat.locvals, expr_locvals e]
end

theorem scheme_shaped {ts : Scheme} {n : ℕ} (h : ts.Shaped n) : (π.scheme ts).Shaped n := by
  obtain ⟨hq, ha, hargs, hres⟩ := h
  refine ⟨by simpa [scheme] using hq, by simpa [scheme] using ha, fun i hi h₁ h₂ => ?_, fun h => ?_⟩
  · simp only [scheme, List.getElem_map, lty_loc]
    rw [hargs i hi (by simpa [scheme] using h₁) (by simpa [scheme] using h₂)]
    rfl
  · simp only [scheme, List.getElem_map, lty_loc]
    rw [hres (by simpa [scheme] using h)]
    rfl

theorem functionLookup {FD : List FunDecl} {f : Var} {ts : Scheme} {xs : List Var} {e : Expr}
    (h : FunctionLookup FD f ts xs e) :
    FunctionLookup (π.funs FD) f (π.scheme ts) (xs.map π.v) (π.expr e) := by
  obtain ⟨fd, hfd, hn, hs, hp, hb, huniq⟩ := h
  refine ⟨π.funDecl fd, List.mem_map_of_mem hfd, hn, by simp [funDecl, hs], by simp [funDecl, hp],
    by simp [funDecl, hb], ?_⟩
  intro fd' hfd' hn'
  obtain ⟨fd₀, h₀, rfl⟩ := List.mem_map.1 hfd'
  rw [huniq fd₀ h₀ hn']

@[simp] theorem scheme_res (ts : Scheme) : (π.scheme ts).res = π.lty ts.res := rfl
@[simp] theorem scheme_args (ts : Scheme) : (π.scheme ts).args = ts.args.map π.lty := rfl

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (n : ℕ) (d : α) (d' : β)
    (h : n < l.length) : (l.map f).getD n d' = f (l.getD n d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem numFactored_le (τs : List Ty) (τ : Ty) : numFactored τs τ ≤ τs.length := by
  unfold numFactored; exact List.length_filter_le _ _

/-! ### The facts T-LetRegion needs of a permutation -/

/-- The region typing environment at T-LetRegion's body, carried by the permutation. -/
theorem theta_update_eq (Θ : Theta) (R : Region) (v : Option Ty) :
    π.theta (Function.update Θ R v) = Function.update (π.theta Θ) (π.r R) v := by
  funext R'
  by_cases h : R' = π.r R
  · subst h; simp
  · have h' : π.r.symm R' ≠ R := fun e => h (by rw [← e]; simp)
    simp [theta, Function.update_of_ne h, Function.update_of_ne h']

theorem aenv_remove (A : AEnv) (R : Region) :
    π.aenv (A.remove R) = (π.aenv A).remove (π.r R) := by
  simp [AEnv.remove, aenv_update]

theorem locSet_mask (U : LocSet) (R : Region) :
    π.locSet {l | l ∈ U ∧ l.pos.region ≠ R} = {l | l ∈ π.locSet U ∧ l.pos.region ≠ π.r R} := by
  ext l
  simp only [mem_locSet', Set.mem_ofPred_eq, loc_pos, pos_region, symm_r, ne_eq, symm_r_eq]

end Typing

/-- Transport a derivation along an equation of region typing environments
(T-LetRegion's body is read at `Θ[R ↦ τ_R]`, whose image is `π Θ[π R ↦ τ_R]`). -/
def _root_.SoCal.HasType.castΘ {DD : Decls} {FD : List FunDecl} {Θ Θ' : Theta} {J : Judg} (h : Θ = Θ')
    (D : HasType DD FD Θ J) : HasType DD FD Θ' J := h ▸ D

@[simp] theorem _root_.SoCal.DNode.e_castΘ {DD : Decls} {FD : List FunDecl} {Θ Θ' : Theta} {J : Judg}
    (h : Θ = Θ') (D : HasType DD FD Θ J) :
    DNode.e Θ' J (HasType.castΘ h D) = DNode.e Θ J D := by subst h; rfl

/-- The simp set the judgment equations are closed with. -/
local syntax "perm_typing_comp" : tactic
local macro_rules
  | `(tactic| perm_typing_comp) => `(tactic| first
      | rfl
      | (simp only [Typing.tenv_update, Typing.tenv_extend, Typing.cenv_update, Typing.aenv_set,
          Typing.aenv_start, Typing.aenv_insertUnstarted, Typing.astate_famDescUpdate,
          Typing.astate_famUpdate, Typing.astate_unstarted, Typing.loc_mk, Typing.lty_mk,
          Typing.pos_mk, NamePerm.loc_root, NamePerm.locExpr, Option.map_some, NamePerm.pos_region,
          NamePerm.pos_path, NamePerm.pos_child, NamePerm.pos_extend, Typing.aenv_remove]; done)
      | (ext l
         simp [NamePerm.mem_locSet', Typing.symm_a_eq, Typing.symm_r_eq, Typing.symm_pos_eq,
          Typing.symm_loc_eq, Typing.inDesc_theta, Typing.scheme_res, Typing.regPath_theta, rootFamily]))

local syntax "perm_typing_judg" : tactic
local macro_rules
  | `(tactic| perm_typing_judg) => `(tactic| (
      simp only [NamePerm.judg, NamePerm.pjudg, Judg.mk.injEq, PJudg.mk.injEq]
      repeat' apply And.intro
      all_goals perm_typing_comp))

open Typing in
mutual
/-- A derivation, carried by the permutation. -/
noncomputable def hasType (π : NamePerm) {DD : Decls} {FD : List FunDecl} {Θ : Theta} :
    {J : Judg} → HasType DD FD Θ J → HasType DD (π.funs FD) (π.theta Θ) (π.judg J)
  | _, .tVar Γ Sg C A N U x τ τR l hΓ hS hR hτ =>
    .tVar _ _ _ _ _ _ (π.v x) τ τR (π.loc l) (by simp [hΓ]) ((π.mem_locSet _ _).2 hS)
      (by simpa using hR) hτ
  | _, .tLoc Γ Sg C A N U τ τR l hS hR hτ =>
    .tLoc _ _ _ _ _ _ τ τR (π.loc l) ((π.mem_locSet _ _).2 hS) (by simpa using hR) hτ
  | _, .tLet Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ =>
    .tLet _ _ _ _ _ _ _ _ _ _ _ _ (π.v x) τ₁ (π.loc l) _ _ _ (hasType π D₁)
      (HasType.cast (by perm_typing_judg) (hasType π D₂))
  | _, .tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hdistinct hcover Dpat =>
    .tCase _ _ _ _ _ _ _ _ _ (π.val v) τs'' (π.loc ls) (π.pats pats) (π.lty t) (hasType π Dv)
      (by
        rw [pats_eq, List.map_map]
        have : Pat.con ∘ π.pat = Pat.con := funext fun p => pat_con π p
        rw [this]; exact hdistinct)
      (fun K' τs' h => by
        obtain ⟨p, hp, hc⟩ := hcover K' τs' h
        exact ⟨π.pat p, by rw [pats_eq]; exact List.mem_map_of_mem hp, by simp [hc]⟩)
      (fun i => PatType.cast (by
          simp only [NamePerm.pjudg, PJudg.mk.injEq, true_and, and_true]
          simp [pats_eq])
        (patType π (Dpat (Fin.cast (by simp [pats_eq]) i))))
  | _, .tStart Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D =>
    .tStart _ _ _ _ _ _ _ _ _ (π.a L) (π.r R) τ (π.expr e) (π.lty t)
      (aobs π hA) (by simpa using hτ) (atomFresh π hfresh)
      (by rw [← loc_root]; exact (π.mem_locSet _ _).not.2 hN'')
      (by rw [lty_loc, ← loc_root]; exact fun h => hres (π.loc_injective h))
      (HasType.cast (by perm_typing_judg) (hasType π D))
  | _, .tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot
      hchain hothers hfresh hN'' hres hF D =>
    .tAdvTags _ _ _ _ _ _ _ _ _ (π.a L) (π.a L') (π.a L₀) (π.pos ρ) K τR τp τs
      (fun p => (F p).map π.a) (π.expr e) (π.lty t)
      (aobs π hA) ((π.mem_locSet _ _).2 hN) (by simpa using hR) hτp hK hself
      (chainRoot π hroot) (fieldChain π hchain)
      (fun κ p hp Lx hx => by
        obtain ⟨h1, h2⟩ := hothers κ p hp (π.a.symm Lx) ((mem_mk_pos π (ρ.extend (κ :: p))).1 hx)
        exact ⟨by rw [← h1]; simp, h2⟩)
      (atomFresh π hfresh) ((π.mem_locSet _ _).not.2 hN'')
      (fun h => hres (π.loc_injective h)) (aenv_started π hF)
      (HasType.cast (by perm_typing_judg) (hasType π D))
  | _, .tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh
      hN'' hres hF D =>
    .tAdvField _ _ _ _ _ _ _ _ _ (π.a L) (π.a L') (π.a L₀) (π.pos ρ) K j τ'
      (fun p => (F p).map π.a) (π.expr e) (π.lty t)
      (aobs π hA) ((π.mem_locSet _ _).2 hN) ((π.mem_locSet _ _).2 hS) ((π.mem_locSet _ _).2 hU)
      hty (fieldChain π hchain) (atomFresh π hfresh) ((π.mem_locSet _ _).not.2 hN'')
      (fun h => hres (π.loc_injective h)) (aenv_started π hF)
      (HasType.cast (by perm_typing_judg) (hasType π D))
  | _, .tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow
      hfresh hN'' hres hF D =>
    .tAfter _ _ _ _ _ _ _ _ _ (π.a L) (π.a L') (π.pos ρ) τR τ'
      (fun p => (F p).map π.a) (π.expr e) (π.lty t)
      (aobs π hA) ((π.mem_locSet _ _).2 hS) (by simpa using hR) hτ' ((π.mem_locSet _ _).2 hU)
      ((π.mem_locSet _ _).not.2 hN)
      (fun hp => by
        obtain ⟨Lx, h⟩ := hnonroot hp
        exact ⟨π.a Lx, (π.mem_locSet _ _).2 h⟩)
      (fun πc hp hne l hl heq => hbelow πc hp hne _ hl (by
        rw [loc_pos, heq, ← pos_extend, symm_pos]))
      (atomFresh π hfresh) ((π.mem_locSet _ _).not.2 hN'')
      (fun h => hres (π.loc_injective h)) (aenv_started π hF)
      (HasType.cast (by perm_typing_judg) (hasType π D))
  | _, .tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself =>
    HasType.cast (by perm_typing_judg)
      (.tData (π.tenv Γ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U) K (π.a L)
        (π.pos ρ) (vs.map π.val) τ τR τs (fun j => π.a (ls j)) (fun k => π.a (ls' k))
        (fun p => (F p).map π.a)
        hK (by simpa using hR) hτ (by simpa using hn) (by simp [hl₀])
        (fun j h1 h2 τj hj => by
          rw [show (⟨π.a (ls j), π.pos ρ⟩ : Loc) = π.loc ⟨ls j, ρ⟩ from rfl, cenv_apply,
            hfac j h1 h2 τj hj]
          rfl)
        (fun h => by
          rw [show (⟨π.a (ls' 0), π.pos ρ⟩ : Loc) = π.loc ⟨ls' 0, ρ⟩ from rfl, cenv_apply, htags h]
          rfl)
        (fun k h1 h2 => by
          rw [show (⟨π.a (ls' k), π.pos ρ⟩ : Loc) = π.loc ⟨ls' k, ρ⟩ from rfl, cenv_apply,
            hafter k h1 h2]
          rfl)
        ((π.mem_locSet _ _).2 hN)
        (by
          rw [show (⟨π.a L, π.pos ρ⟩ : Loc) = π.loc ⟨L, ρ⟩ from rfl, inFieldLinks_iff]
          exact hlink)
        (fun j h1 h2 => (π.mem_locSet _ _).2 (hNchain j h1 h2))
        (fun p hp hne Lx hx => by
          obtain ⟨h1, h2⟩ := hbelow p hp hne (π.a.symm Lx) ((mem_mk_pos π (ρ.extend p)).1 hx)
          exact ⟨by rw [← h1]; simp, h2⟩)
        ⟨fun h => aobs π (hAentry.1 h),
          fun h => ⟨aobs π (hAentry.2 h).1, (π.mem_locSet _ _).2 (hAentry.2 h).2⟩⟩
        (fun j h1 h2 => (π.mem_locSet _ _).2 (hUfac j h1 h2))
        (fun k hk => (π.mem_locSet _ _).2 (hUself k hk))
        (aenv_started π hF)
        (fun j => HasType.cast (by
            have hj : (j : ℕ) < vs.length := by
              have := numFactored_le τs τ; omega
            rw [show (vs.map π.val).getD j (.var ⟨0⟩) = π.val (vs.getD j (.var ⟨0⟩)) from
              getD_map_lt _ _ _ _ _ hj]
            rfl)
          (hasType π (Dfac j)))
        (fun k => HasType.cast (by
            have hj : numFactored τs τ + (k : ℕ) < vs.length := by
              have := numFactored_le τs τ; omega
            rw [show (vs.map π.val).getD (numFactored τs τ + k) (.var ⟨0⟩) =
                π.val (vs.getD (numFactored τs τ + k) (.var ⟨0⟩)) from
              getD_map_lt _ _ _ _ _ hj]
            rfl)
          (hasType π (Dself k))))
  | _, .tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs =>
    HasType.cast (by perm_typing_judg)
      (.tApp (π.tenv Γ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U) f
        (π.scheme ts) (xs.map π.v) (π.expr body) (locs.map π.loc) (vs.map π.val) (π.loc lout) τro
        (functionLookup π hfun) (by simpa using scheme_shaped π hshape) (by simpa using hlocs)
        (fun i κ hi hκ hi' hκ' h => by
          simp only [scheme, List.getElem_map] at h ⊢
          simp only [scheme, List.length_map] at hi hκ hi' hκ'
          rw [loc_pos, loc_pos, hcons i κ hi hκ hi' hκ' (π.r.injective h)])
        (by simp [hout]) (by simpa using hR) hτ ((π.mem_locSet _ _).2 hN)
        (by rw [inFieldLinks_iff]; exact hlink) (aobs π hA)
        (fun πc hp hne => by
          rw [show (⟨(π.loc lout).atom, (π.loc lout).pos.extend πc⟩ : Loc) =
            π.loc ⟨lout.atom, lout.pos.extend πc⟩ from rfl, inFieldLinks_iff]
          exact hlinks πc hp hne)
        (fun πc hp hne => by
          rw [show (⟨(π.loc lout).atom, (π.loc lout).pos.extend πc⟩ : Loc) =
            π.loc ⟨lout.atom, lout.pos.extend πc⟩ from rfl, inSources_iff]
          exact hsrcs πc hp hne)
        (fun p hp hne l hl heq => by
          have := hothers p hp hne _ hl (by rw [loc_pos, heq]; exact π.symm_pos (lout.pos.extend p))
          rw [symm_loc_eq] at this
          exact this)
        (fun i => HasType.cast (by
            simp only [NamePerm.judg, Judg.mk.injEq, true_and]
            (try constructor) <;> simp [NamePerm.expr, scheme])
          (hasType π (Dargs (Fin.cast (by simp) i)))))
  | _, .tRegion Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR =>
    HasType.cast (by perm_typing_judg)
      (.tRegion (π.tenv Γ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
        (π.aenv A'') (π.locSet N') (π.locSet U') (π.r R) τ (π.expr e) (π.lty t)
        (by simpa using hdom) (regionFresh π hfresh)
        (HasType.castΘ (theta_update_eq π Θ R (some τ))
          (HasType.cast (by perm_typing_judg) (hasType π D)))
        (fun h => hne (π.r.injective h))
        (fun l hl h => hNR (π.symm.loc l) hl (by simp [h]))
        (fun l hl h => hUR (π.symm.loc l) hl (by simp [h])))

/-- A clause derivation, carried by the permutation. -/
noncomputable def patType (π : NamePerm) {DD : Decls} {FD : List FunDecl} {Θ : Theta} :
    {J : PJudg} → PatType DD FD Θ J → PatType DD (π.funs FD) (π.theta Θ) (π.pjudg J)
  | _, .tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLdistinct hxdistinct
      hres D =>
    .tPat τs'' (π.loc ls) _ _ _ _ _ _ _ _ _ K (bs.map fun (b : Var × LTy) => (π.v b.1, π.lty b.2)) (π.expr e)
      (π.lty t) τs hK (by simpa using hn)
      (fun i hi hi' => by
        have := hbind i (by simpa using hi) hi'
        simp only [List.getElem_map, lty_ty, lty_loc, loc_pos]
        refine ⟨this.1, ?_⟩
        rw [this.2]; split_ifs <;> rfl)
      (fun b hb => by
        obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
        exact atomFresh π (hfresh b₀ hb₀))
      (by simpa [List.map_map, Function.comp_def] using hLdistinct.map π.a.injective)
      (by simpa [List.map_map, Function.comp_def] using hxdistinct.map π.v.injective)
      (fun b hb h => by
        obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
        exact hres b₀ hb₀ (π.loc_injective h))
      (HasType.cast (by
          simp only [NamePerm.judg, tenv_extend, locSet_union, locSet_binders])
        (hasType π D))
end

end NamePerm

/-! ### Node for node -/

/-- A derivation node, carried by the permutation. -/
noncomputable def DNode.perm (π : NamePerm) {DD : Decls} {FD : List FunDecl} :
    DNode DD FD → DNode DD (π.funs FD)
  | .e Θ _ D => .e (π.theta Θ) _ (π.hasType D)
  | .p Θ _ D => .p (π.theta Θ) _ (π.patType D)

namespace NamePerm.Typing

variable (π : NamePerm) {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem perm_e {J : Judg} (D : HasType DD FD Θ J) : (DNode.e _ J D).perm π = .e _ _ (π.hasType D) := rfl
theorem perm_p {J : PJudg} (D : PatType DD FD Θ J) : (DNode.p _ J D).perm π = .p _ _ (π.patType D) :=
  rfl

end NamePerm.Typing

open NamePerm.Typing in
theorem DNode.perm_rule (π : NamePerm) {DD : Decls} {FD : List FunDecl}
    (n : DNode DD FD) : (n.perm π).rule = n.rule := by
  rcases n with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩
  · cases D <;> simp only [DNode.perm, NamePerm.hasType, DNode.e_hcast] <;> rfl
  · cases D; rfl

open NamePerm.Typing in
theorem DNode.perm_children (π : NamePerm) {DD : Decls} {FD : List FunDecl}
    (n : DNode DD FD) : (n.perm π).children = n.children.map (DNode.perm π) := by
  rcases n with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩
  · cases D with
    | tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hdistinct hcover Dpat =>
      simp only [DNode.perm, NamePerm.hasType, DNode.children, DNode.p_pcast, List.map_cons,
        List.map_ofFn]
      congr 1
      rw [List.ofFn_congr (by simp [pats_eq] : (π.pats pats).length = pats.length)]
      rfl
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
        hA hlinks hsrcs hothers Dargs =>
      simp only [DNode.perm, NamePerm.hasType, DNode.e_hcast, DNode.children, List.map_ofFn]
      rw [List.ofFn_congr (by simp : (vs.map π.val).length = vs.length)]
      rfl
    | tData =>
      simp only [DNode.perm, NamePerm.hasType, DNode.e_hcast, DNode.children, List.map_append,
        List.map_ofFn]
      rfl
    | _ =>
      simp only [DNode.perm, NamePerm.hasType, DNode.children, DNode.e_hcast, DNode.e_castΘ,
        List.map_cons, List.map_nil] <;> rfl
  · cases D
    simp only [DNode.perm, NamePerm.patType, DNode.children, DNode.e_hcast, List.map_cons,
      List.map_nil]

theorem DNode.perm_subAt (π : NamePerm) {DD : Decls} {FD : List FunDecl}
    (n : DNode DD FD) (a : List ℕ) : (n.perm π).subAt a = (n.subAt a).map (DNode.perm π) := by
  induction a generalizing n with
  | nil => rfl
  | cons i a ih =>
    simp only [DNode.subAt, DNode.perm_children, List.getElem?_map]
    cases n.children[i]? with
    | none => rfl
    | some c => simp [ih]

theorem DNode.perm_judgment (π : NamePerm) {DD : Decls} {FD : List FunDecl}
    (n : DNode DD FD) : (n.perm π).Judgment = n.Judgment.map π.judg π.pjudg := by
  rcases n with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩ <;> rfl

theorem DNode.perm_caseClauses (π : NamePerm) {DD : Decls} {FD : List FunDecl}
    (n : DNode DD FD) : (n.perm π).CaseClauses ↔ n.CaseClauses := by
  constructor
  · intro h a m hm hr
    have h' := h a (m.perm π) (by rw [DNode.perm_subAt, hm]; rfl) (by rw [DNode.perm_rule, hr])
    rw [DNode.perm_children, List.getElem?_map] at h'
    simpa using h'
  · intro h a m' hm' hr'
    rw [DNode.perm_subAt, Option.map_eq_some_iff] at hm'
    obtain ⟨m, hm, rfl⟩ := hm'
    rw [DNode.perm_rule] at hr'
    rw [DNode.perm_children, List.getElem?_map]
    simpa using h a m hm hr'

namespace NamePerm

variable (π : NamePerm) {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem hasType_cc_iff {J : Judg} (D : HasType DD FD Θ J) :
    (π.hasType D).ClauseComplete ↔ D.ClauseComplete := by
  rw [HasType.cc_iff, HasType.cc_iff, ← Typing.perm_e, DNode.perm_caseClauses]

theorem patType_cc_iff {J : PJudg} (D : PatType DD FD Θ J) :
    (π.patType D).ClauseComplete ↔ D.ClauseComplete := by
  rw [PatType.cc_iff, PatType.cc_iff, ← Typing.perm_p, DNode.perm_caseClauses]


/-! ### Both directions -/

theorem hasType_iff {J : Judg} :
    Nonempty (HasType DD FD Θ J) ↔ Nonempty (HasType DD (π.funs FD) (π.theta Θ) (π.judg J)) := by
  refine ⟨fun ⟨D⟩ => ⟨π.hasType D⟩, fun ⟨D⟩ => ⟨?_⟩⟩
  have D' := π.symm.hasType D
  rwa [symm_funs, symm_theta, symm_judg] at D'

theorem patType_iff {J : PJudg} :
    Nonempty (PatType DD FD Θ J) ↔ Nonempty (PatType DD (π.funs FD) (π.theta Θ) (π.pjudg J)) := by
  refine ⟨fun ⟨D⟩ => ⟨π.patType D⟩, fun ⟨D⟩ => ⟨?_⟩⟩
  have D' := π.symm.patType D
  rwa [symm_funs, symm_theta, symm_pjudg] at D'

/-! ### T-FunctionDef and T-Program -/

open Typing in
/-- A function definition's derivation, carried by the permutation. -/
noncomputable def funOk (π : NamePerm) {DD : Decls} {FD : List FunDecl} {Θ : Theta} :
    {fd : FunDecl} → FunOk DD FD Θ fd → FunOk DD (π.funs FD) (π.theta Θ) (π.funDecl fd)
  | _, .tFun fd N' U' hshape hatoms hvars D hdisch hU hR =>
    .tFun (π.funDecl fd) (π.locSet N') (π.locSet U')
      (by simpa [funDecl] using scheme_shaped π hshape)
      (by simpa [funDecl, scheme, List.map_map, Function.comp_def] using hatoms.map π.a.injective)
      (by simpa [funDecl] using hvars.map π.v.injective)
      (HasType.cast (by
          simp only [NamePerm.judg, Judg.mk.injEq, paramEnv_perm, bootA_perm, locSet_roots,
            ← rootFamily_perm, locSet_empty, cenv_none]
          simp [funDecl, scheme, List.map_take])
        (π.hasType D))
      (by
        have := congrArg π.locSet hdisch
        rw [locSet_inter, locSet_empty, ← rootFamily_perm] at this
        exact this)
      (by rw [hU, locSet_singleton]; rfl)
      (by obtain ⟨τR, h⟩ := hR; exact ⟨τR, by simpa [funDecl, scheme] using h⟩)

theorem funOk_iff {fd : FunDecl} :
    Nonempty (FunOk DD FD Θ fd) ↔ Nonempty (FunOk DD (π.funs FD) (π.theta Θ) (π.funDecl fd)) := by
  refine ⟨fun ⟨D⟩ => ⟨π.funOk D⟩, fun ⟨D⟩ => ⟨?_⟩⟩
  have D' := π.symm.funOk D
  rwa [symm_funs, symm_theta, symm_funDecl] at D'

open Typing in
/-- A program's derivation, carried by the permutation. `ProgType`'s region
typing environment `Θ` is its first explicit argument. -/
noncomputable def progType (π : NamePerm) {Θ : Theta} {P : Program} {R : Region} {L : Atom} :
    {A' : AEnv} → {N' U' : LocSet} → {t : LTy} → ProgType Θ P R L A' N' U' t →
      ProgType (π.theta Θ) (π.program P) (π.r R) (π.a L) (π.aenv A') (π.locSet N') (π.locSet U')
        (π.lty t)
  | _, _, _, _, .tProg A' N' U' t τR hwf hfuns hnames hnoloc hR D hdisch hroot =>
    .tProg _ _ _ _ τR hwf
      (fun i =>
        have hi : (i : ℕ) < P.funs.length := by
          have := i.2; simpa [program, funs] using this
        (show π.funDecl (P.funs[(i : ℕ)]'hi) = (π.program P).funs[i] by
            simp only [program, funs]; exact (List.getElem_map _).symm) ▸
          π.funOk (hfuns ⟨i, hi⟩))
      (by simpa [program, funs, funDecl, List.map_map, Function.comp_def] using hnames)
      (by
        refine ⟨fun fd hfd => ?_, ?_⟩
        · obtain ⟨fd₀, h₀, rfl⟩ := List.mem_map.1 hfd
          simp [funDecl, expr_locvals, hnoloc.1 fd₀ h₀]
        · simp [program, expr_locvals, hnoloc.2])
      (by simpa using hR)
      (HasType.cast (by
          simp only [bootJudg, NamePerm.judg, Judg.mk.injEq, cenv_update, cenv_none, bootA_perm,
            ← rootFamily_perm, locSet_empty, tenv_none]
          simp [program, locExpr])
        (π.hasType D))
      (by
        have := congrArg π.locSet hdisch
        rw [locSet_inter, locSet_empty, ← rootFamily_perm] at this
        exact this)
      (fun l hl => by simpa using hroot _ hl)

theorem progType_iff {Θ : Theta} {P : Program} {R : Region} {L : Atom} {A' : AEnv} {N' U' : LocSet}
    {t : LTy} :
    Nonempty (ProgType Θ P R L A' N' U' t) ↔
      Nonempty (ProgType (π.theta Θ) (π.program P) (π.r R) (π.a L) (π.aenv A') (π.locSet N')
        (π.locSet U') (π.lty t)) := by
  refine ⟨fun ⟨D⟩ => ⟨π.progType D⟩, fun ⟨D⟩ => ⟨?_⟩⟩
  have D' := π.symm.progType D
  simp only [symm_theta, symm_program, symm_r, symm_a, Equiv.symm_apply_apply, symm_aenv,
    symm_locSet, symm_lty] at D'
  exact D'

end NamePerm

end SoCal

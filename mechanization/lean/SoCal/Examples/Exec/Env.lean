/-
Finite representations of the static environments for the verified checkers, and
their interpretations as the production ones: `Θ`, `Γ` and `C` as association lists
(read by first match), `Σ`, `N` and `U` as location lists, and `A` as a list of
region entries whose families are association lists from paths to atoms. Each
operation the typing rules apply to an environment is computed on the list form and
proved to commute with the interpretation.
-/
import SoCal.Examples.Exec.Cursor
import SoCal.Static

namespace SoCal.Exec

open SoCal

/-! ### Association lists -/

theorem lookup_mem' {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp at h
  | (k', v') :: rest, k, v, h => by
    rw [List.lookup_cons] at h
    by_cases hk : k = k'
    · subst hk; simp at h; subst h; exact List.mem_cons_self
    · rw [beq_false_of_ne hk] at h
      exact List.mem_cons_of_mem _ (lookup_mem' h)

theorem lookup_none_of_not_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α}, k ∉ l.map (·.1) → l.lookup k = none
  | [], _, _ => rfl
  | (k', v') :: rest, k, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.lookup_cons, beq_false_of_ne h.1]
    exact lookup_none_of_not_mem h.2

theorem lookup_cons_eq {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (l : List (α × β)) (k : α)
    (v : β) :
    (fun k' => ((k, v) :: l).lookup k') = Function.update (fun k' => l.lookup k') k (some v) := by
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · rw [List.lookup_cons, beq_false_of_ne h, Function.update_of_ne h]

theorem lookup_filter_ne' {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (k k' : α)
    (h : k' ≠ k) : (l.filter (·.1 != k)).lookup k' = l.lookup k' := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨k₁, v₁⟩ := e
    by_cases h₁ : k₁ = k
    · subst h₁
      rw [List.filter_cons_of_neg (by simp), ih, List.lookup_cons, beq_false_of_ne h]
    · rw [List.filter_cons_of_pos (by simpa using h₁), List.lookup_cons, List.lookup_cons, ih]

theorem lookup_filter_eq' {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (k : α) :
    (l.filter (·.1 != k)).lookup k = none := by
  apply lookup_none_of_not_mem
  simp [List.mem_filter]

/-! ### The representations -/

/-- `Θ` as an association list. -/
abbrev ThetaL := List (Region × Ty)
/-- `Γ` as an association list. -/
abbrev TEnvL := List (Var × LTy)
/-- `Σ`, `N`, `U` as location lists. -/
abbrev LocL := List Loc
/-- `C` as an association list. -/
abbrev CEnvL := List (Loc × LocExpr)
/-- An allocation family as an association list. -/
abbrev FamL := List (Path × Atom)
/-- `A` as an association list; `none` is `φ`. -/
abbrev AEnvL := List (Region × Option FamL)

def ThetaL.i (Θ : ThetaL) : Theta := fun R => Θ.lookup R
def TEnvL.i (Γ : TEnvL) : TEnv := fun x => Γ.lookup x
def LocL.i (X : LocL) : LocSet := {l | l ∈ X}
def CEnvL.i (C : CEnvL) : CEnv := fun l => C.lookup l
def FamL.i (F : FamL) : Path → Option Atom := fun π => F.lookup π
def astI : Option FamL → AState
  | none => .unstarted
  | some F => .started F.i
def AEnvL.i (A : AEnvL) : AEnv := fun R => (A.lookup R).map astI

@[simp] theorem LocL.mem_i {X : LocL} {l : Loc} : l ∈ X.i ↔ l ∈ X := Iff.rfl

theorem ThetaL.i_cons (Θ : ThetaL) (R : Region) (τ : Ty) :
    ThetaL.i ((R, τ) :: Θ) = Function.update Θ.i R (some τ) := lookup_cons_eq Θ R τ

theorem TEnvL.i_cons (Γ : TEnvL) (x : Var) (t : LTy) :
    TEnvL.i ((x, t) :: Γ) = Function.update Γ.i x (some t) := lookup_cons_eq Γ x t

theorem CEnvL.i_cons (C : CEnvL) (l : Loc) (le : LocExpr) :
    CEnvL.i ((l, le) :: C) = Function.update C.i l (some le) := lookup_cons_eq C l le

theorem AEnvL.i_cons (A : AEnvL) (R : Region) (F : Option FamL) :
    AEnvL.i ((R, F) :: A) = Function.update A.i R (some (astI F)) := by
  funext R'
  by_cases h : R' = R
  · subst h; simp [AEnvL.i]
  · have : (R' == R) = false := by simpa using h
    simp [AEnvL.i, List.lookup_cons, this, Function.update_of_ne h]

theorem AEnvL.i_remove (A : AEnvL) (R : Region) :
    AEnvL.i (A.filter (·.1 != R)) = (AEnvL.i A).remove R := by
  funext R'
  simp only [AEnv.remove]
  by_cases h : R' = R
  · subst h; simp [AEnvL.i, lookup_filter_eq']
  · simp [AEnvL.i, Function.update_of_ne h, lookup_filter_ne' _ _ _ h]

theorem TEnvL.i_extend : ∀ (Γ : TEnvL) (bs : List (Var × LTy)),
    TEnv.extend Γ.i bs = TEnvL.i (bs.reverse ++ Γ)
  | Γ, [] => rfl
  | Γ, (x, t) :: bs => by
    simp only [TEnv.extend, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [← TEnvL.i_cons, TEnvL.i_extend]

theorem find?_map_eq_lookup {α β : Type} [DecidableEq α] (y : α) :
    ∀ (l : List (α × β)), (l.find? (fun p => decide (p.1 = y))).map (·.2) = l.lookup y
  | [] => rfl
  | (x, t) :: rest => by
    rw [List.find?_cons, List.lookup_cons]
    by_cases h : x = y
    · subst h; simp
    · have h' : (y == x) = false := beq_false_of_ne (Ne.symm h)
      simp only [h, decide_false, h']
      exact find?_map_eq_lookup y rest

theorem paramEnv_eq (xs : List Var) (ts : List LTy) : paramEnv xs ts = TEnvL.i (xs.zip ts) := by
  funext y
  exact find?_map_eq_lookup y _

/-! ### Path and position helpers -/

/-- `q = p ++ r`, returning `r`. -/
def strip : Path → Path → Option Path
  | [], q => some q
  | _ :: _, [] => none
  | k :: p, k' :: q => if k = k' then strip p q else none

theorem strip_eq_some : ∀ {p q r : Path}, strip p q = some r ↔ q = p ++ r
  | [], q, r => by simp [strip]
  | _ :: _, [], r => by simp [strip]
  | k :: p, k' :: q, r => by
    simp only [strip, List.cons_append, List.cons.injEq]
    by_cases h : k = k'
    · subst h; simp [strip_eq_some]
    · simp [h, Ne.symm h]

/-- The path of `l` below position `ρ`, when `l` stands at or below `ρ`. -/
def below (ρ : Pos) (l : Loc) : Option Path :=
  if l.pos.region = ρ.region then strip ρ.path l.pos.path else none

theorem below_eq_some {ρ : Pos} {l : Loc} {r : Path} : below ρ l = some r ↔ l.pos = ρ.extend r := by
  unfold below Pos.extend
  obtain ⟨R, π⟩ := ρ
  obtain ⟨a, ⟨R', π'⟩⟩ := l
  simp only [Pos.mk.injEq]
  by_cases h : R' = R
  · subst h; simp [strip_eq_some]
  · simp [h]

variable (DD : Decls) (n : ℕ)

/-- `typeAt(τ_R, π)` for the region and path of a location, read at `Θ`. -/
def tyAt (Θ : ThetaL) (ρ : Pos) : Option Ty :=
  (Θ.lookup ρ.region).bind fun τR => typeAtB DD τR ρ.path

theorem tyAt_eq_some {Θ : ThetaL} {ρ : Pos} {τ : Ty} :
    tyAt DD Θ ρ = some τ ↔ ∃ τR, Θ.i ρ.region = some τR ∧ TypeAt DD τR ρ.path τ := by
  simp [tyAt, Option.bind_eq_some_iff, ThetaL.i, typeAtB_iff]

/-- `π ∈ paths(R)` at `Θ`. -/
def regPathB (Θ : ThetaL) (R : Region) (π : Path) : Bool :=
  match Θ.lookup R with
  | some τ => pathOfB DD τ π
  | none => false

theorem regPathB_iff {Θ : ThetaL} {R : Region} {π : Path} :
    regPathB DD Θ R π = true ↔ RegPath DD Θ.i R π := by
  unfold regPathB RegPath ThetaL.i
  split
  · rename_i τ hτ; simp [hτ, pathOfB_iff]
  · rename_i hτ; simp [hτ]

/-- The paths of `R`, enumerated to depth `n`. -/
def regPaths (Θ : ThetaL) (R : Region) : List Path :=
  match Θ.lookup R with
  | some τ => pathsB DD n τ
  | none => []

theorem mem_regPaths (hok : pathsOK DD n = true) {Θ : ThetaL} {R : Region} {π : Path} :
    π ∈ regPaths DD n Θ R ↔ RegPath DD Θ.i R π := by
  unfold regPaths RegPath ThetaL.i
  split
  · rename_i τ hτ; simp [hτ, mem_pathsB_iff DD hok]
  · rename_i hτ; simp [hτ]

/-- `π' ∈ desc_R(π)`. -/
def descB (Θ : ThetaL) (R : Region) (π π' : Path) : Bool :=
  match (Θ.lookup R).bind fun τR => typeAtB DD τR π with
  | some τp => match strip π π' with
    | some πc => pathOfB DD τp πc
    | none => false
  | none => false

theorem descB_iff {Θ : ThetaL} {R : Region} {π π' : Path} :
    descB DD Θ R π π' = true ↔ InDesc DD Θ.i R π π' := by
  unfold descB InDesc ThetaL.i
  constructor
  · intro h
    split at h
    · rename_i τp hτp
      obtain ⟨τR, hR, hτ⟩ := Option.bind_eq_some_iff.1 hτp
      split at h
      · rename_i πc hπc
        exact ⟨τR, τp, πc, hR, (typeAtB_iff DD).1 hτ, (pathOfB_iff DD).1 h, strip_eq_some.1 hπc⟩
      · simp at h
    · simp at h
  · rintro ⟨τR, τp, πc, hR, hτ, hπc, rfl⟩
    have : ((Θ.lookup R).bind fun τR => typeAtB DD τR π) = some τp := by
      simp [hR, (typeAtB_iff DD).2 hτ]
    simp only [this]
    have : strip π (π ++ πc) = some πc := strip_eq_some.2 rfl
    simp only [this]
    exact (pathOfB_iff DD).2 hπc

/-- The descendant set `desc_R(π)`, enumerated. -/
def descPaths (Θ : ThetaL) (R : Region) (π : Path) : List Path :=
  match (Θ.lookup R).bind fun τR => typeAtB DD τR π with
  | some τp => (pathsB DD n τp).map (π ++ ·)
  | none => []

theorem mem_descPaths (hok : pathsOK DD n = true) {Θ : ThetaL} {R : Region} {π π' : Path} :
    π' ∈ descPaths DD n Θ R π ↔ InDesc DD Θ.i R π π' := by
  rw [← descB_iff]
  unfold descPaths descB
  split
  · simp only [List.mem_map, mem_pathsB_iff DD hok]
    constructor
    · rintro ⟨πc, hπc, rfl⟩
      rw [strip_eq_some.2 rfl]; exact (pathOfB_iff DD).2 hπc
    · intro h
      split at h
      · rename_i πc hπc; exact ⟨πc, (pathOfB_iff DD).1 h, (strip_eq_some.1 hπc).symm⟩
      · simp at h
  · simp

/-! ### Families -/

/-- `F_L` on `paths(τ_R)`. -/
def constRep (Θ : ThetaL) (R : Region) (L : Atom) : FamL := (regPaths DD n Θ R).map (·, L)

theorem lookup_map_const {π : Path} {L : Atom} :
    ∀ (ps : List Path), (ps.map (·, L)).lookup π = if π ∈ ps then some L else none
  | [] => by simp
  | p :: ps => by
    by_cases h : π = p
    · subst h; simp
    · have : (π == p) = false := by simpa using h
      simp [List.lookup_cons, this, h, lookup_map_const ps]

theorem constRep_i (hok : pathsOK DD n = true) (Θ : ThetaL) (R : Region) (L : Atom) :
    (constRep DD n Θ R L).i = constFam DD Θ.i R L := by
  funext π
  simp only [FamL.i, constRep, constFam, lookup_map_const]
  by_cases h : RegPath DD Θ.i R π
  · simp [h, (mem_regPaths DD n hok).2 h]
  · simp [h, mt (mem_regPaths DD n hok).1 h]

/-- `F[desc_R(π) ↦ L]`. -/
def famDescUpd (F : FamL) (Θ : ThetaL) (R : Region) (π : Path) (L : Atom) : FamL :=
  (descPaths DD n Θ R π).map (·, L) ++ F

theorem lookup_append_map {π : Path} {L : Atom} (ps : List Path) (F : FamL) :
    (ps.map (·, L) ++ F).lookup π = if π ∈ ps then some L else F.lookup π := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    by_cases h : π = p
    · subst h; simp
    · have : (π == p) = false := by simpa using h
      simp [List.lookup_cons, this, h, ih]

theorem famDescUpd_i (hok : pathsOK DD n = true) (F : FamL) (Θ : ThetaL) (R : Region) (π : Path)
    (L : Atom) : (famDescUpd DD n F Θ R π L).i = famDescUpdate DD Θ.i F.i R π L := by
  funext π'
  simp only [FamL.i, famDescUpd, famDescUpdate, lookup_append_map]
  by_cases h : InDesc DD Θ.i R π π'
  · simp [h, (mem_descPaths DD n hok).2 h]
  · simp [h, mt (mem_descPaths DD n hok).1 h]

theorem famUpd_i (F : FamL) (π : Path) (L : Atom) : FamL.i ((π, L) :: F) = famUpdate F.i π L := by
  unfold FamL.i famUpdate; exact lookup_cons_eq F π L

/-- The pending family `{L^{R.π} | π ∈ paths(R)}`, enumerated. -/
def rootFam (Θ : ThetaL) (L : Atom) (R : Region) : LocL :=
  (regPaths DD n Θ R).map fun π => ⟨L, ⟨R, π⟩⟩

theorem rootFam_i (hok : pathsOK DD n = true) (Θ : ThetaL) (L : Atom) (R : Region) :
    (rootFam DD n Θ L R).i = rootFamily DD Θ.i L R := by
  ext l
  simp only [LocL.mem_i, rootFam, List.mem_map, rootFamily, Set.mem_ofPred_eq,
    mem_regPaths DD n hok]
  constructor
  · rintro ⟨π, hπ, rfl⟩; exact ⟨rfl, rfl, hπ⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨l.pos.path, h2 ▸ h3, by subst h1 h2; rfl⟩

/-- The located family `{L^{R.π'} | π' ∈ desc_R(π)}`, enumerated. -/
def descFam (Θ : ThetaL) (L : Atom) (R : Region) (π : Path) : LocL :=
  (descPaths DD n Θ R π).map fun π' => ⟨L, ⟨R, π'⟩⟩

theorem mem_descFam (hok : pathsOK DD n = true) {Θ : ThetaL} {L : Atom} {R : Region} {π : Path}
    {l : Loc} : l ∈ descFam DD n Θ L R π ↔ l.atom = L ∧ l.pos.region = R ∧ InDesc DD Θ.i R π l.pos.path := by
  simp only [descFam, List.mem_map, mem_descPaths DD n hok]
  constructor
  · rintro ⟨π', hπ', rfl⟩; exact ⟨rfl, rfl, hπ'⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨l.pos.path, h2 ▸ h3, by subst h1 h2; rfl⟩

/-! ### Reading `A` -/

/-- `A(ρ) = o`. -/
def aobsB (Θ : ThetaL) (A : AEnvL) (ρ : Pos) (o : Obs) : Bool :=
  regPathB DD Θ ρ.region ρ.path &&
    match A.lookup ρ.region with
    | some none => o == .phi
    | some (some F) => match F.lookup ρ.path with
      | some L => o == .loc ⟨L, ρ⟩
      | none => false
    | none => false

theorem aobs_of_aobsB {Θ : ThetaL} {A : AEnvL} {ρ : Pos} {o : Obs} (h : aobsB DD Θ A ρ o = true) :
    AObs DD Θ.i A.i ρ o := by
  unfold aobsB at h
  rw [Bool.and_eq_true] at h
  refine ⟨(regPathB_iff DD).1 h.1, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i hA
    left; exact ⟨by simp [AEnvL.i, hA, astI], by simpa using h2⟩
  · rename_i F hA
    split at h2
    · rename_i L hL
      right; exact ⟨F.i, L, by simp [AEnvL.i, hA, astI], hL, by simpa using h2⟩
    · simp at h2
  · simp at h2

/-- The family `A` holds at `R`, when `R` is started. -/
def famAt (A : AEnvL) (R : Region) : Option FamL :=
  match A.lookup R with
  | some (some F) => some F
  | _ => none

theorem famAt_i {A : AEnvL} {R : Region} {F : FamL} (h : famAt A R = some F) :
    A.i R = some (.started F.i) := by
  unfold famAt at h
  split at h
  · rename_i F' hA; simp at h; subst h; simp [AEnvL.i, hA, astI]
  · simp at h

/-! ### Freshness -/

def atomFreshB (a : Atom) (Γ : TEnvL) (Sg : LocL) (C : CEnvL) (A : AEnvL) (N U : LocL) : Bool :=
  Γ.all (fun e => e.2.loc.atom != a) && Sg.all (·.atom != a) &&
  C.all (fun e => e.1.atom != a && (locAtoms e.2.locs).all (· != a)) &&
  A.all (fun e => match e.2 with | some F => F.all (·.2 != a) | none => true) &&
  N.all (·.atom != a) && U.all (·.atom != a)

theorem atomFresh_of_atomFreshB {a : Atom} {Γ : TEnvL} {Sg : LocL} {C : CEnvL} {A : AEnvL}
    {N U : LocL} (h : atomFreshB a Γ Sg C A N U = true) :
    AtomFreshEnvs a Γ.i Sg.i C.i A.i N.i U.i := by
  simp only [atomFreshB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hΓ, hS⟩, hC⟩, hA⟩, hN⟩, hU⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, t, hx, rfl⟩; exact hΓ _ (lookup_mem' hx) rfl
  · rintro ⟨l, hl, rfl⟩; exact hS _ hl rfl
  · rintro ⟨l, le, hl, h'⟩
    have := hC _ (lookup_mem' hl)
    rcases h' with rfl | h'
    · exact this.1 rfl
    · exact this.2 _ h' rfl
  · rintro ⟨R, F, π, hR, hπ⟩
    simp only [AEnvL.i, Option.map_eq_some_iff] at hR
    obtain ⟨F', hF', hast⟩ := hR
    have := hA _ (lookup_mem' hF')
    cases F' with
    | none => simp [astI] at hast
    | some F' =>
      simp only [astI, AState.started.injEq] at hast
      subst hast
      simp only [List.all_eq_true, bne_iff_ne, ne_eq] at this
      exact this _ (lookup_mem' hπ) rfl
  · rintro ⟨l, hl, rfl⟩; exact hN _ hl rfl
  · rintro ⟨l, hl, rfl⟩; exact hU _ hl rfl

def regionFreshB (R : Region) (Γ : TEnvL) (Sg : LocL) (C : CEnvL) (A : AEnvL) (N U : LocL) : Bool :=
  Γ.all (fun e => e.2.loc.pos.region != R) && Sg.all (·.pos.region != R) &&
  C.all (fun e => e.1.pos.region != R && (locRegions e.2.locs).all (· != R) &&
    e.2.bareRegions.all (· != R)) &&
  A.all (·.1 != R) && N.all (·.pos.region != R) && U.all (·.pos.region != R)

theorem regionFresh_of_regionFreshB {R : Region} {Γ : TEnvL} {Sg : LocL} {C : CEnvL} {A : AEnvL}
    {N U : LocL} (h : regionFreshB R Γ Sg C A N U = true) :
    RegionFreshEnvs R Γ.i Sg.i C.i A.i N.i U.i := by
  simp only [regionFreshB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hΓ, hS⟩, hC⟩, hA⟩, hN⟩, hU⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, t, hx, rfl⟩; exact hΓ _ (lookup_mem' hx) rfl
  · rintro ⟨l, hl, rfl⟩; exact hS _ hl rfl
  · rintro ⟨l, le, hl, h'⟩
    have := hC _ (lookup_mem' hl)
    rcases h' with rfl | h' | h'
    · exact this.1.1 rfl
    · exact this.1.2 _ h' rfl
    · exact this.2 _ h' rfl
  · intro hR
    simp only [AEnv.regionsOcc, Set.mem_ofPred_eq, AEnvL.i, Option.isSome_map] at hR
    obtain ⟨F, hF⟩ := Option.isSome_iff_exists.1 hR
    exact hA _ (lookup_mem' hF) rfl
  · rintro ⟨l, hl, rfl⟩; exact hN _ hl rfl
  · rintro ⟨l, hl, rfl⟩; exact hU _ hl rfl

/-! ### `C`'s field links and sources -/

def isAdvFieldB : LocExpr → Bool
  | .advField _ _ _ _ => true
  | _ => false

theorem isAdvFieldB_iff {le : LocExpr} : isAdvFieldB le = true ↔ le.IsAdvField := by
  cases le <;> simp [isAdvFieldB, LocExpr.IsAdvField]

/-- `l ∉ fieldLinks(C)`. -/
def notLinkB (C : CEnvL) (l : Loc) : Bool :=
  match C.lookup l with
  | some le => !isAdvFieldB le
  | none => true

theorem not_link_of_notLinkB {C : CEnvL} {l : Loc} (h : notLinkB C l = true) :
    ¬ InFieldLinks C.i l := by
  rintro ⟨le, hle, hadv⟩
  simp only [notLinkB, CEnvL.i] at *
  rw [hle] at h
  simp [isAdvFieldB_iff.2 hadv] at h

/-! ### Semantic equality of outputs -/

def setEqB (X Y : LocL) : Bool := X.all (· ∈ Y) && Y.all (· ∈ X)

theorem setEq_of_setEqB {X Y : LocL} (h : setEqB X Y = true) : X.i = Y.i := by
  simp only [setEqB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  ext l; exact ⟨h.1 l, h.2 l⟩

def famEqB (F G : FamL) : Bool := (F.map (·.1) ++ G.map (·.1)).all fun π => F.lookup π == G.lookup π

theorem famEq_of_famEqB {F G : FamL} (h : famEqB F G = true) : F.i = G.i := by
  funext π
  simp only [famEqB, List.all_eq_true, beq_iff_eq, List.mem_append] at h
  by_cases hF : π ∈ F.map (·.1)
  · exact h π (Or.inl hF)
  · by_cases hG : π ∈ G.map (·.1)
    · exact h π (Or.inr hG)
    · simp only [FamL.i]; rw [lookup_none_of_not_mem hF, lookup_none_of_not_mem hG]

def astEqB : Option (Option FamL) → Option (Option FamL) → Bool
  | none, none => true
  | some none, some none => true
  | some (some F), some (some G) => famEqB F G
  | _, _ => false

def aEqB (A B : AEnvL) : Bool := (A.map (·.1) ++ B.map (·.1)).all fun R => astEqB (A.lookup R) (B.lookup R)

theorem aEq_of_aEqB {A B : AEnvL} (h : aEqB A B = true) : A.i = B.i := by
  funext R
  simp only [aEqB, List.all_eq_true, List.mem_append] at h
  have key : astEqB (A.lookup R) (B.lookup R) = true := by
    by_cases hA : R ∈ A.map (·.1)
    · exact h R (Or.inl hA)
    · by_cases hB : R ∈ B.map (·.1)
      · exact h R (Or.inr hB)
      · rw [lookup_none_of_not_mem hA, lookup_none_of_not_mem hB]; rfl
  simp only [AEnvL.i]
  revert key
  cases A.lookup R with
  | none => cases B.lookup R with
    | none => intro; rfl
    | some b => intro h; simp [astEqB] at h
  | some a => cases B.lookup R with
    | none => cases a <;> intro h <;> simp [astEqB] at h
    | some b =>
      cases a with
      | none => cases b with
        | none => intro; rfl
        | some _ => intro h; simp [astEqB] at h
      | some F => cases b with
        | none => intro h; simp [astEqB] at h
        | some G => intro h; simp [astEqB] at h; simp [astI, famEq_of_famEqB h]

end SoCal.Exec

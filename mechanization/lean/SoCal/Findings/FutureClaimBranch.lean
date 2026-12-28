/-
This module shows that lem:future-claim-branch, read for a T-LetLoc-After node
`R_f` anywhere in `D`, is false: it fails for a T-LetLoc-After node enclosed by
a `letloc` binding the consumer's atom. The formalism document states the
lemma for `R_f` on `D`'s T-Let first-premise descent (`R_f ⪯_let D`,
def:let-descent); `lem_future_claim_branch` (SoCal/Results/FutureClaimBranch)
proves it.

Datatypes `T = K0 T | K S` and `S = Nil | Cons S S` (`K`'s field is factored,
the other fields are self-recursive); `Θ = {R ↦ T}`. The configuration is the
one just after `letloc L_z = start R T`: `C = {L_z^{R.ε} ↦ start R T}`, `A`
the family `L_z` over `paths(T) = {ε, (K,1)}`, `N` that family, `Σ = U = ∅`.
`D` derives

    letloc L_x^{R.ε}      = advTags(L_z^{R.ε}, K0) in
    letloc L'^{R.(K,1)}   = advTags(L_x^{R.(K,1)}, Cons) in
    let v1 = Nil L'^{R.(K,1)} in
    letloc L_f^{R.(K,1)}  = after(S@L'^{R.(K,1)}) in          -- R_f
    let v2 = Nil L_f^{R.(K,1)} in
    let s  = Cons L_x^{R.(K,1)} [v1, v2] in
    letloc L_1^{R.ε}      = advField(L_x^{R.ε}, K, 1, S@L_x^{R.(K,1)}) in
    let t  = K L_x^{R.ε} [s] in
    K0 L_z^{R.ε} [t]

This file first checks `D`'s typing derivation and its clause-completeness.
-/
import SoCal.Results.StrandedChain

namespace SoCal.Findings.FutureClaimBranch

/-! ### Names -/

def T : Ty := ⟨0⟩
def S : Ty := ⟨1⟩
def K0 : Con := ⟨0⟩
def K : Con := ⟨1⟩
def Nil : Con := ⟨2⟩
def Cons : Con := ⟨3⟩
def DD₁ : Decls := [⟨T, [(K0, [T]), (K, [S])]⟩, ⟨S, [(Nil, []), (Cons, [S, S])]⟩]
def R : Region := ⟨0⟩
def Lz : Atom := ⟨0⟩
def Lx : Atom := ⟨1⟩
def Lp : Atom := ⟨2⟩
def Lf : Atom := ⟨3⟩
def L1 : Atom := ⟨4⟩
def v1 : Var := ⟨0⟩
def v2 : Var := ⟨1⟩
def vs : Var := ⟨2⟩
def vt : Var := ⟨3⟩
def κ : Key := ⟨K, 1⟩
def ε : Pos := ⟨R, []⟩
def p1 : Pos := ⟨R, [κ]⟩

noncomputable def Θs : Theta := fun r => if r = R then some T else none

theorem hΘR : Θs R = some T := by simp [Θs]

/-! ### Constructors, paths, types -/

theorem inCtors_iff {τ : Ty} {K' : Con} {τs : List Ty} :
    InCtors DD₁ τ K' τs ↔ (τ = T ∧ K' = K0 ∧ τs = [T]) ∨ (τ = T ∧ K' = K ∧ τs = [S]) ∨
      (τ = S ∧ K' = Nil ∧ τs = []) ∨ (τ = S ∧ K' = Cons ∧ τs = [S, S]) := by
  constructor
  · rintro ⟨d, hd, rfl, hK⟩
    simp only [DD₁, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at hK <;>
      rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨⟨T, [(K0, [T]), (K, [S])]⟩, by simp [DD₁], rfl, by simp⟩
    · exact ⟨⟨T, [(K0, [T]), (K, [S])]⟩, by simp [DD₁], rfl, by simp⟩
    · exact ⟨⟨S, [(Nil, []), (Cons, [S, S])]⟩, by simp [DD₁], rfl, by simp⟩
    · exact ⟨⟨S, [(Nil, []), (Cons, [S, S])]⟩, by simp [DD₁], rfl, by simp⟩

theorem T_ne_S : T ≠ S := by decide

theorem inFac_iff {τ : Ty} {κ' : Key} : InFac DD₁ τ κ' ↔ τ = T ∧ κ' = κ := by
  constructor
  · rintro ⟨τs, τj, hK, h1, hj, hne⟩
    rcases inCtors_iff.1 hK with ⟨rfl, hc, rfl⟩ | ⟨rfl, hc, rfl⟩ | ⟨rfl, hc, rfl⟩ | ⟨rfl, hc, rfl⟩
    · obtain ⟨c, i⟩ := κ'
      simp only at hc h1 hj; subst hc
      match i, h1, hj with
      | 1, _, hj => simp at hj; exact absurd hj.symm hne
      | i + 2, _, hj => simp at hj
    · obtain ⟨c, i⟩ := κ'
      simp only at hc h1 hj; subst hc
      match i, h1, hj with
      | 1, _, _ => exact ⟨rfl, rfl⟩
      | i + 2, _, hj => simp at hj
    · simp at hj
    · obtain ⟨c, i⟩ := κ'
      simp only at hc h1 hj; subst hc
      match i, h1, hj with
      | 1, _, hj => simp at hj; exact absurd hj.symm hne
      | 2, _, hj => simp at hj; exact absurd hj.symm hne
      | i + 3, _, hj => simp at hj
  · rintro ⟨rfl, rfl⟩
    exact ⟨[S], S, inCtors_iff.2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), le_rfl, rfl, T_ne_S.symm⟩

theorem typeOfField_K {τ' : Ty} : TypeOfField DD₁ K 1 τ' ↔ τ' = S := by
  constructor
  · rintro ⟨τ, τs, hK, -, -, hj⟩
    rcases inCtors_iff.1 hK with ⟨-, h, -⟩ | ⟨-, -, rfl⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact absurd h (by decide)
    · simpa using hj.symm
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rintro rfl
    refine ⟨T, [S], inCtors_iff.2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), fun τ₂ τs₂ h => ?_, le_rfl, rfl⟩
    rcases inCtors_iff.1 h with ⟨-, h', -⟩ | ⟨rfl, -, rfl⟩ | ⟨-, h', -⟩ | ⟨-, h', -⟩
    · exact absurd h' (by decide)
    · exact ⟨rfl, rfl⟩
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)

theorem pathOf_S {π : Path} : PathOf DD₁ S π ↔ π = [] := by
  constructor
  · intro h
    cases h with
    | nil => rfl
    | cons _ _ _ _ hf _ _ => exact absurd (inFac_iff.1 hf).1 T_ne_S.symm
  · rintro rfl; exact .nil _

theorem pathOf_T {π : Path} : PathOf DD₁ T π ↔ π = [] ∨ π = [κ] := by
  constructor
  · intro h
    cases h with
    | nil => exact Or.inl rfl
    | cons _ τj κ' π' hf hty hπ =>
      obtain ⟨-, rfl⟩ := inFac_iff.1 hf
      rw [typeOfField_K.1 hty] at hπ
      rw [pathOf_S.1 hπ]; exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact .nil _
    · exact .cons _ S κ [] (inFac_iff.2 ⟨rfl, rfl⟩) (typeOfField_K.2 rfl) (.nil _)

theorem typeAt_T_nil : TypeAt DD₁ T [] T := .nil _
theorem typeAt_T_κ : TypeAt DD₁ T [κ] S :=
  .cons _ S S κ [] (inFac_iff.2 ⟨rfl, rfl⟩) (typeOfField_K.2 rfl) (.nil _)

theorem typeAt_T {π : Path} {τ : Ty} (h : TypeAt DD₁ T π τ) : (π = [] ∧ τ = T) ∨ (π = [κ] ∧ τ = S) := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons _ τj _ κ' π' hf hty h' =>
    obtain ⟨-, rfl⟩ := inFac_iff.1 hf
    rw [typeOfField_K.1 hty] at h'
    cases h' with
    | nil => exact Or.inr ⟨rfl, rfl⟩
    | cons _ _ _ _ _ hf' _ _ => exact absurd (inFac_iff.1 hf').1 T_ne_S.symm

theorem regPath_R {π : Path} : RegPath DD₁ Θs R π ↔ π = [] ∨ π = [κ] := by
  constructor
  · rintro ⟨τ, h, hp⟩; rw [hΘR] at h; cases h; exact pathOf_T.1 hp
  · intro h; exact ⟨T, hΘR, pathOf_T.2 h⟩

theorem inDesc_nil {π : Path} : InDesc DD₁ Θs R [] π ↔ π = [] ∨ π = [κ] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    rw [hΘR] at h1; cases h1; cases h2; simpa using pathOf_T.1 h3
  · intro h; exact ⟨T, T, π, hΘR, .nil _, pathOf_T.2 h, rfl⟩

theorem inDesc_κ {π : Path} : InDesc DD₁ Θs R [κ] π ↔ π = [κ] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    rw [hΘR] at h1; cases h1
    rcases typeAt_T h2 with ⟨h, -⟩ | ⟨-, rfl⟩
    · simp at h
    · rw [pathOf_S.1 h3]; rfl
  · rintro rfl; exact ⟨T, S, [], hΘR, typeAt_T_κ, .nil _, rfl⟩

theorem wf : WfDecl DD₁ where
  names_unique := by decide
  complete := by
    intro d hd K' τs hK τ' hτ'
    have hc : InCtors DD₁ d.name K' τs := ⟨d, hd, rfl, hK⟩
    have : τ' = T ∨ τ' = S := by
      rcases inCtors_iff.1 hc with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp_all
    rcases this with rfl | rfl
    · exact ⟨⟨T, [(K0, [T]), (K, [S])]⟩, by simp [DD₁], rfl⟩
    · exact ⟨⟨S, [(Nil, []), (Cons, [S, S])]⟩, by simp [DD₁], rfl⟩
  ordered := by
    intro d hd K' τs hK
    simp only [DD₁, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at hK <;>
      rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by simp, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => by
        have : j = 0 := by simp at h; omega
        subst this; rfl⟩
    · exact ⟨1, by simp, fun j hj h => by
        have : j = 0 := by omega
        subst this; exact T_ne_S.symm,
        fun j hj h => by simp at h; omega⟩
    · exact ⟨0, by simp, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => by simp at h⟩
    · exact ⟨0, by simp, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => by
        have : j = 0 ∨ j = 1 := by simp at h; omega
        rcases this with rfl | rfl <;> rfl⟩
  acyclic := by
    have hp : ∀ a b, Packs DD₁ a b → a = T ∧ b = S := by
      rintro a b ⟨K', τs, hK, hb, hne⟩
      rcases inCtors_iff.1 hK with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
      · simp at hb; exact absurd hb hne
      · simp at hb; exact ⟨rfl, hb⟩
      · simp at hb
      · simp at hb; exact absurd hb hne
    intro τ h
    have key : ∀ a b, Relation.TransGen (Packs DD₁) a b → a = T ∧ b = S := by
      intro a b h
      induction h with
      | single h => exact hp _ _ h
      | tail _ h ih => exact ⟨ih.1, (hp _ _ h).2⟩
    have hts := key τ τ h
    exact T_ne_S (hts.1.symm.trans hts.2)
  inhabited := by
    intro d hd
    simp only [DD₁, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp

/-! ### Families and allocation environments -/

/-- The family observing `a` at `ε` and `b` at `(K,1)`. -/
def fam (a b : Atom) : Path → Option Atom := fun π => if π = [] then some a else if π = [κ] then some b else none

def aOf (F : Path → Option Atom) : AEnv := fun r => if r = R then some (.started F) else none

theorem κ_ne_nil : ([κ] : Path) ≠ [] := by simp

theorem famDesc_nil (a b L : Atom) : famDescUpdate DD₁ Θs (fam a b) R [] L = fam L L := by
  funext π; simp only [famDescUpdate, inDesc_nil, fam]
  by_cases h0 : π = [] <;> by_cases h1 : π = [κ] <;> simp_all

theorem famDesc_κ (a b L : Atom) : famDescUpdate DD₁ Θs (fam a b) R [κ] L = fam a L := by
  funext π; simp only [famDescUpdate, inDesc_κ, fam]
  by_cases h0 : π = [] <;> by_cases h1 : π = [κ] <;> simp_all

theorem famUpdate_nil (a b L : Atom) : famUpdate (fam a b) [] L = fam L b := by
  funext π; simp only [famUpdate, Function.update_apply, fam]
  by_cases h0 : π = [] <;> simp_all

theorem constFam_eq : constFam DD₁ Θs R Lz = fam Lz Lz := by
  funext π; simp only [constFam, regPath_R, fam]
  by_cases h0 : π = [] <;> by_cases h1 : π = [κ] <;> simp_all

theorem aOf_set (F G : Path → Option Atom) : (aOf F).set R (.started G) = aOf G := by
  funext r; simp only [AEnv.set, Function.update_apply, aOf]; split_ifs <;> rfl

theorem bootA_eq : bootA DD₁ Θs R Lz = aOf (fam Lz Lz) := by
  funext r; simp only [bootA, aOf, constFam_eq]

theorem aobs_aOf {a b : Atom} {ρ : Pos} {l : Loc} :
    AObs DD₁ Θs (aOf (fam a b)) ρ (.loc l) ↔
      (ρ = ε ∧ l = ⟨a, ε⟩) ∨ (ρ = p1 ∧ l = ⟨b, p1⟩) := by
  obtain ⟨r, π⟩ := ρ
  constructor
  · rintro ⟨hrp, (⟨h, -⟩ | ⟨F, L, hF, hL, hl⟩)⟩
    · simp only [aOf] at h; split_ifs at h <;> simp at h
    · simp only [aOf] at hF; split_ifs at hF with hr
      · cases hF; subst hr
        simp only [Obs.loc.injEq] at hl; subst hl
        simp only at hrp; rcases regPath_R.1 hrp with rfl | rfl
        · simp [fam] at hL; subst hL; exact Or.inl ⟨rfl, rfl⟩
        · simp [fam, κ_ne_nil] at hL; subst hL; exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩) <;> simp only [ε, p1, Pos.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact ⟨regPath_R.2 (Or.inl rfl), Or.inr ⟨fam a b, a, by simp [aOf], by simp [fam], rfl⟩⟩
    · exact ⟨regPath_R.2 (Or.inr rfl), Or.inr ⟨fam a b, b, by simp [aOf], by simp [fam], rfl⟩⟩

theorem aOf_atoms {a b : Atom} {x : Atom} : x ∈ (aOf (fam a b)).atoms ↔ x = a ∨ x = b := by
  constructor
  · rintro ⟨r, F, π, hF, hx⟩
    simp only [aOf] at hF; split_ifs at hF; cases hF
    simp only [fam] at hx; split_ifs at hx <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨R, fam x b, [], by simp [aOf], by simp [fam]⟩
    · exact ⟨R, fam a x, [κ], by simp [aOf], by simp [fam]⟩

/-! ### The configuration and the judgments' inputs, in the rules' own forms -/

def ls₀ : Loc := ⟨Lz, ε⟩
def C0 : CEnv := fun l => if l = ⟨Lz, ε⟩ then some (.start R T) else none
noncomputable def F0 : Path → Option Atom := constFam DD₁ Θs R Lz
noncomputable def A0 : AEnv := bootA DD₁ Θs R Lz
noncomputable def N0 : LocSet := rootFamily DD₁ Θs Lz R
def Γ0 : TEnv := fun _ => none

-- J1: after `letloc L_x^{R.ε} = advTags(L_z^{R.ε}, K0)`
def C1 : CEnv := Function.update C0 ⟨Lx, ε⟩ (some (.advTags ⟨Lz, ε⟩ K0))
noncomputable def F1 := famDescUpdate DD₁ Θs F0 ε.region ε.path Lx
noncomputable def A1 : AEnv := A0.set ε.region (.started F1)
noncomputable def N1 : LocSet :=
  (N0 ∪ {l | l.atom = Lx ∧ l.pos.region = ε.region ∧ InDesc DD₁ Θs ε.region ε.path l.pos.path}) \
    {l | l.atom = Lz ∧ l.pos.region = ε.region ∧ ∃ (κ' : Key) (π' : Path),
      PathOf DD₁ T (κ' :: π') ∧ κ'.con ≠ K0 ∧ l.pos.path = ε.path ++ κ' :: π'}

-- J2: after `letloc L'^{R.(K,1)} = advTags(L_x^{R.(K,1)}, Cons)`
def C2 : CEnv := Function.update C1 ⟨Lp, p1⟩ (some (.advTags ⟨Lx, p1⟩ Cons))
noncomputable def F2 := famDescUpdate DD₁ Θs F1 p1.region p1.path Lp
noncomputable def A2 : AEnv := A1.set p1.region (.started F2)
noncomputable def N2 : LocSet :=
  (N1 ∪ {l | l.atom = Lp ∧ l.pos.region = p1.region ∧ InDesc DD₁ Θs p1.region p1.path l.pos.path}) \
    {l | l.atom = Lx ∧ l.pos.region = p1.region ∧ ∃ (κ' : Key) (π' : Path),
      PathOf DD₁ S (κ' :: π') ∧ κ'.con ≠ Cons ∧ l.pos.path = p1.path ++ κ' :: π'}

-- J3: after `let v1 = Nil L'^{R.(K,1)}`
def Γ3 : TEnv := Function.update Γ0 v1 (some ⟨S, ⟨Lp, p1⟩⟩)
def Sg3 : LocSet := ∅ ∪ {⟨Lp, p1⟩}
noncomputable def F3 := famDescUpdate DD₁ Θs F2 p1.region p1.path Lp
noncomputable def A3 : AEnv := A2.set p1.region (.started F3)
noncomputable def N3 : LocSet :=
  ((N2 \ ({⟨Lp, p1⟩} : LocSet)) \
      {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] S ∧ l = ⟨(fun _ => Lp) j, p1⟩}) \
    {l | l.atom = Lp ∧ l.pos.region = p1.region ∧ ∃ (κ' : Key) (π' : Path),
      PathOf DD₁ S (κ' :: π') ∧ κ'.con ≠ Nil ∧ l.pos.path = p1.path ++ κ' :: π'}
def U3 : LocSet :=
  (((∅ : LocSet) \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] S ∧ l = ⟨Lp, p1.child ⟨Nil, j⟩⟩}) \
    {l | ∃ t, t < ([] : List Ty).length - numFactored [] S ∧ l = ⟨(fun _ => Lp) t, p1⟩}) ∪
    ({⟨Lp, p1⟩} : LocSet)

-- J4: after `letloc L_f^{R.(K,1)} = after(S@L'^{R.(K,1)})` (R_f)
def C4 : CEnv := Function.update C2 ⟨Lf, p1⟩ (some (.after ⟨S, ⟨Lp, p1⟩⟩))
noncomputable def F4 := famDescUpdate DD₁ Θs F3 p1.region p1.path Lf
noncomputable def A4 : AEnv := A3.set p1.region (.started F4)
noncomputable def N4 : LocSet :=
  N3 ∪ {l | l.atom = Lf ∧ l.pos.region = p1.region ∧ InDesc DD₁ Θs p1.region p1.path l.pos.path}

-- J5: after `let v2 = Nil L_f^{R.(K,1)}`
def Γ5 : TEnv := Function.update Γ3 v2 (some ⟨S, ⟨Lf, p1⟩⟩)
def Sg5 : LocSet := Sg3 ∪ {⟨Lf, p1⟩}
noncomputable def F5 := famDescUpdate DD₁ Θs F4 p1.region p1.path Lf
noncomputable def A5 : AEnv := A4.set p1.region (.started F5)
noncomputable def N5 : LocSet :=
  ((N4 \ ({⟨Lf, p1⟩} : LocSet)) \
      {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] S ∧ l = ⟨(fun _ => Lf) j, p1⟩}) \
    {l | l.atom = Lf ∧ l.pos.region = p1.region ∧ ∃ (κ' : Key) (π' : Path),
      PathOf DD₁ S (κ' :: π') ∧ κ'.con ≠ Nil ∧ l.pos.path = p1.path ++ κ' :: π'}
def U5 : LocSet :=
  ((U3 \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] S ∧ l = ⟨Lf, p1.child ⟨Nil, j⟩⟩}) \
    {l | ∃ t, t < ([] : List Ty).length - numFactored [] S ∧ l = ⟨(fun _ => Lf) t, p1⟩}) ∪
    ({⟨Lf, p1⟩} : LocSet)

-- J6: after `let s = Cons L_x^{R.(K,1)} [v1, v2]`
def lsC : ℕ → Atom := fun i => if i = 0 then Lp else Lf
def Γ6 : TEnv := Function.update Γ5 vs (some ⟨S, ⟨Lx, p1⟩⟩)
def Sg6 : LocSet := Sg5 ∪ {⟨Lx, p1⟩}
noncomputable def F6 := famDescUpdate DD₁ Θs F5 p1.region p1.path Lx
noncomputable def A6 : AEnv := A5.set p1.region (.started F6)
noncomputable def N6 : LocSet :=
  ((N5 \ ({⟨Lx, p1⟩} : LocSet)) \
      {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [S, S] S ∧ l = ⟨(fun _ => Lx) j, p1⟩}) \
    {l | l.atom = Lx ∧ l.pos.region = p1.region ∧ ∃ (κ' : Key) (π' : Path),
      PathOf DD₁ S (κ' :: π') ∧ κ'.con ≠ Cons ∧ l.pos.path = p1.path ++ κ' :: π'}
def U6 : LocSet :=
  ((U5 \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [S, S] S ∧ l = ⟨Lx, p1.child ⟨Cons, j⟩⟩}) \
    {l | ∃ t, t < [S, S].length - numFactored [S, S] S ∧ l = ⟨lsC t, p1⟩}) ∪
    ({⟨Lx, p1⟩} : LocSet)

-- J7: after `letloc L_1^{R.ε} = advField(L_x^{R.ε}, K, 1, S@L_x^{R.(K,1)})`
def leF : LocExpr := .advField ⟨Lx, ε⟩ K 1 ⟨S, ⟨Lx, ε.child ⟨K, 1⟩⟩⟩
def C7 : CEnv := Function.update C4 ⟨L1, ε⟩ (some leF)
noncomputable def F7 := famUpdate F6 ε.path L1
noncomputable def A7 : AEnv := A6.set ε.region (.started F7)
noncomputable def N7 : LocSet := N6 ∪ {⟨L1, ε⟩}

-- J8: after `let t = K L_x^{R.ε} [s]`
def lsK : ℕ → Atom := fun j => if j = 0 then Lx else L1
def Γ8 : TEnv := Function.update Γ6 vt (some ⟨T, ⟨Lx, ε⟩⟩)
def Sg8 : LocSet := Sg6 ∪ {⟨Lx, ε⟩}
noncomputable def F8 := famDescUpdate DD₁ Θs F7 ε.region ε.path Lx
noncomputable def A8 : AEnv := A7.set ε.region (.started F8)
noncomputable def N8 : LocSet :=
  ((N7 \ ({⟨Lx, ε⟩} : LocSet)) \
      {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [S] T ∧ l = ⟨lsK j, ε⟩}) \
    {l | l.atom = Lx ∧ l.pos.region = ε.region ∧ ∃ (κ' : Key) (π' : Path),
      PathOf DD₁ T (κ' :: π') ∧ κ'.con ≠ K ∧ l.pos.path = ε.path ++ κ' :: π'}
def U8 : LocSet :=
  ((U6 \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [S] T ∧ l = ⟨Lx, ε.child ⟨K, j⟩⟩}) \
    {l | ∃ t, t < [S].length - numFactored [S] T ∧ l = ⟨(fun _ => Lx) t, ε⟩}) ∪
    ({⟨Lx, ε⟩} : LocSet)

/-! ### What the environments hold -/

theorem nf_nil : numFactored [] S = 0 := rfl
theorem nf_SS : numFactored [S, S] S = 0 := by decide
theorem nf_ST : numFactored [S] T = 1 := by decide
theorem nf_TT : numFactored [T] T = 0 := by decide

theorem F_eqs : F0 = fam Lz Lz ∧ F1 = fam Lx Lx ∧ F2 = fam Lx Lp ∧ F3 = fam Lx Lp ∧ F4 = fam Lx Lf ∧
    F5 = fam Lx Lf ∧ F6 = fam Lx Lx ∧ F7 = fam L1 Lx ∧ F8 = fam Lx Lx := by
  have h0 : F0 = fam Lz Lz := constFam_eq
  have h1 : F1 = fam Lx Lx := by simp only [F1, h0, ε]; exact famDesc_nil _ _ _
  have h2 : F2 = fam Lx Lp := by simp only [F2, h1, p1]; exact famDesc_κ _ _ _
  have h3 : F3 = fam Lx Lp := by simp only [F3, h2, p1]; exact famDesc_κ _ _ _
  have h4 : F4 = fam Lx Lf := by simp only [F4, h3, p1]; exact famDesc_κ _ _ _
  have h5 : F5 = fam Lx Lf := by simp only [F5, h4, p1]; exact famDesc_κ _ _ _
  have h6 : F6 = fam Lx Lx := by simp only [F6, h5, p1]; exact famDesc_κ _ _ _
  have h7 : F7 = fam L1 Lx := by simp only [F7, h6, ε]; exact famUpdate_nil _ _ _
  have h8 : F8 = fam Lx Lx := by simp only [F8, h7, ε]; exact famDesc_nil _ _ _
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem A_eqs : A0 = aOf (fam Lz Lz) ∧ A1 = aOf (fam Lx Lx) ∧ A2 = aOf (fam Lx Lp) ∧
    A3 = aOf (fam Lx Lp) ∧ A4 = aOf (fam Lx Lf) ∧ A5 = aOf (fam Lx Lf) ∧ A6 = aOf (fam Lx Lx) ∧
    A7 = aOf (fam L1 Lx) ∧ A8 = aOf (fam Lx Lx) := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8⟩ := F_eqs
  have a0 : A0 = aOf (fam Lz Lz) := bootA_eq
  have a1 : A1 = aOf (fam Lx Lx) := by simp only [A1, a0, h1, ε]; exact aOf_set _ _
  have a2 : A2 = aOf (fam Lx Lp) := by simp only [A2, a1, h2, p1]; exact aOf_set _ _
  have a3 : A3 = aOf (fam Lx Lp) := by simp only [A3, a2, h3, p1]; exact aOf_set _ _
  have a4 : A4 = aOf (fam Lx Lf) := by simp only [A4, a3, h4, p1]; exact aOf_set _ _
  have a5 : A5 = aOf (fam Lx Lf) := by simp only [A5, a4, h5, p1]; exact aOf_set _ _
  have a6 : A6 = aOf (fam Lx Lx) := by simp only [A6, a5, h6, p1]; exact aOf_set _ _
  have a7 : A7 = aOf (fam L1 Lx) := by simp only [A7, a6, h7, ε]; exact aOf_set _ _
  have a8 : A8 = aOf (fam Lx Lx) := by simp only [A8, a7, h8, ε]; exact aOf_set _ _
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩

theorem loc_ext {l : Loc} {a : Atom} {ρ : Pos} : l = ⟨a, ρ⟩ ↔ l.atom = a ∧ l.pos = ρ := by
  obtain ⟨a', ρ'⟩ := l; simp

theorem pos_eq_iff {ρ : Pos} : (ρ = ε ↔ ρ.region = R ∧ ρ.path = []) ∧ (ρ = p1 ↔ ρ.region = R ∧ ρ.path = [κ]) := by
  obtain ⟨r, π⟩ := ρ; simp [ε, p1]

theorem mem_N0 {l : Loc} : l ∈ N0 ↔ l = ⟨Lz, ε⟩ ∨ l = ⟨Lz, p1⟩ := by
  obtain ⟨a, r, π⟩ := l
  simp only [N0, rootFamily, Set.mem_ofPred_eq, regPath_R, ε, p1, Loc.mk.injEq, Pos.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, h | h⟩ <;> simp [h]
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp

theorem mem_N1 {l : Loc} : l ∈ N1 ↔ l = ⟨Lz, ε⟩ ∨ l = ⟨Lx, ε⟩ ∨ l = ⟨Lx, p1⟩ := by
  obtain ⟨a, r, π⟩ := l
  simp only [N1, Set.mem_sdiff, Set.mem_union, mem_N0, Set.mem_ofPred_eq, inDesc_nil, pathOf_T, ε, p1,
    Loc.mk.injEq, Pos.mk.injEq, List.nil_append]
  constructor
  · rintro ⟨(⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, h⟩, hn⟩
    · simp
    · exfalso; exact hn ⟨rfl, rfl, κ, [], by simp, by decide, rfl⟩
    · rcases h with rfl | rfl <;> simp
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨Or.inl (Or.inl ⟨rfl, rfl, rfl⟩), fun ⟨_, _, κ', π', _, _, h⟩ => by simp at h⟩
    · exact ⟨Or.inr ⟨rfl, rfl, Or.inl rfl⟩, fun ⟨h, _⟩ => by simp [Lx, Lz] at h⟩
    · exact ⟨Or.inr ⟨rfl, rfl, Or.inr rfl⟩, fun ⟨h, _⟩ => by simp [Lx, Lz] at h⟩

theorem pathOf_S_cons {κ' : Key} {π' : Path} : ¬ PathOf DD₁ S (κ' :: π') := fun h => by
  have := pathOf_S.1 h; simp at this

theorem pathOf_T_cons {κ' : Key} {π' : Path} : PathOf DD₁ T (κ' :: π') ↔ κ' = κ ∧ π' = [] := by
  rw [pathOf_T]; simp

theorem mem_N2 {l : Loc} : l ∈ N2 ↔ l ∈ N1 ∨ l = ⟨Lp, p1⟩ := by
  obtain ⟨a, r, π⟩ := l
  simp only [N2, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, inDesc_κ, pathOf_S_cons, false_and,
    and_false, exists_false, not_false_eq_true, and_true, p1, Loc.mk.injEq, Pos.mk.injEq]

theorem mem_N3 {l : Loc} : l ∈ N3 ↔ l ∈ N1 := by
  obtain ⟨a, r, π⟩ := l
  simp only [N3, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_N2, nf_nil, pathOf_S_cons,
    false_and, and_false, exists_false, not_false_eq_true, and_true, mem_N1, p1, ε, Loc.mk.injEq,
    Pos.mk.injEq]
  constructor
  · rintro ⟨⟨h, hn⟩, -⟩
    rcases h with h | ⟨rfl, rfl, rfl⟩
    · exact h
    · exact absurd ⟨rfl, rfl, rfl⟩ hn
  · intro h
    refine ⟨⟨Or.inl h, ?_⟩, ?_⟩
    · rintro ⟨rfl, rfl, rfl⟩; simp [Lp, Lz, Lx] at h
    · rintro ⟨j, h1, h2, -⟩; omega

theorem mem_N4 {l : Loc} : l ∈ N4 ↔ l ∈ N1 ∨ l = ⟨Lf, p1⟩ := by
  obtain ⟨a, r, π⟩ := l
  simp only [N4, Set.mem_union, Set.mem_ofPred_eq, inDesc_κ, mem_N3, p1, Loc.mk.injEq, Pos.mk.injEq]

theorem mem_N5 {l : Loc} : l ∈ N5 ↔ l ∈ N1 := by
  obtain ⟨a, r, π⟩ := l
  simp only [N5, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_N4, nf_nil, pathOf_S_cons,
    false_and, and_false, exists_false, not_false_eq_true, and_true, mem_N1, p1, ε, Loc.mk.injEq,
    Pos.mk.injEq]
  constructor
  · rintro ⟨⟨h, hn⟩, -⟩
    rcases h with h | ⟨rfl, rfl, rfl⟩
    · exact h
    · exact absurd ⟨rfl, rfl, rfl⟩ hn
  · intro h
    refine ⟨⟨Or.inl h, ?_⟩, ?_⟩
    · rintro ⟨rfl, rfl, rfl⟩; simp [Lf, Lz, Lx] at h
    · rintro ⟨j, h1, h2, -⟩; omega

theorem mem_N6 {l : Loc} : l ∈ N6 ↔ l = ⟨Lz, ε⟩ ∨ l = ⟨Lx, ε⟩ := by
  obtain ⟨a, r, π⟩ := l
  simp only [N6, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_N5, nf_SS, pathOf_S_cons,
    false_and, and_false, exists_false, not_false_eq_true, and_true, mem_N1, p1, ε, Loc.mk.injEq,
    Pos.mk.injEq]
  constructor
  · rintro ⟨⟨h, hn⟩, -⟩
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hn
  · intro h
    refine ⟨⟨by tauto, ?_⟩, ?_⟩
    · rintro ⟨rfl, rfl, rfl⟩; simp at h
    · rintro ⟨j, h1, h2, -⟩; omega

theorem mem_N7 {l : Loc} : l ∈ N7 ↔ l = ⟨Lz, ε⟩ ∨ l = ⟨Lx, ε⟩ ∨ l = ⟨L1, ε⟩ := by
  simp only [N7, Set.mem_union, mem_N6, Set.mem_singleton_iff, or_assoc]

theorem mem_N8 {l : Loc} : l ∈ N8 ↔ l = ⟨Lz, ε⟩ := by
  obtain ⟨a, r, π⟩ := l
  simp only [N8, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_N7, nf_ST, lsK, ε,
    Loc.mk.injEq, Pos.mk.injEq]
  constructor
  · rintro ⟨⟨⟨h, hn⟩, hc⟩, -⟩
    rcases h with h | h | h
    · exact h
    · exact absurd h hn
    · exact absurd ⟨1, le_rfl, le_rfl, by simp [h.1, h.2.1, h.2.2]⟩ hc
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨⟨⟨Or.inl ⟨rfl, rfl, rfl⟩, by simp [Lz, Lx]⟩, ?_⟩, ?_⟩
    · rintro ⟨j, h1, h2, h3, -⟩
      have : j = 1 := by omega
      subst this; simp [Lz, L1] at h3
    · rintro ⟨h, -⟩; simp [Lz, Lx] at h

theorem mem_U3 {l : Loc} : l ∈ U3 ↔ l = ⟨Lp, p1⟩ := by
  simp [U3]

theorem mem_U5 {l : Loc} : l ∈ U5 ↔ l = ⟨Lp, p1⟩ ∨ l = ⟨Lf, p1⟩ := by
  simp only [U5, Set.mem_union, Set.mem_sdiff, mem_U3, Set.mem_ofPred_eq, Set.mem_singleton_iff, nf_nil]
  constructor
  · rintro (⟨⟨h, -⟩, -⟩ | h) <;> simp_all
  · rintro (h | h)
    · refine Or.inl ⟨⟨h, ?_⟩, ?_⟩
      · rintro ⟨j, h1, h2, -⟩; omega
      · rintro ⟨t, h1, -⟩; simp at h1
    · exact Or.inr h

theorem mem_U6 {l : Loc} : l ∈ U6 ↔ l = ⟨Lx, p1⟩ := by
  simp only [U6, Set.mem_union, Set.mem_sdiff, mem_U5, Set.mem_ofPred_eq, Set.mem_singleton_iff, nf_SS]
  constructor
  · rintro (⟨⟨h, -⟩, hn⟩ | h)
    · exfalso; apply hn
      rcases h with rfl | rfl
      · exact ⟨0, by simp, by simp [lsC]⟩
      · exact ⟨1, by simp, by simp [lsC]⟩
    · exact h
  · exact Or.inr

theorem mem_U8 {l : Loc} : l ∈ U8 ↔ l = ⟨Lx, ε⟩ := by
  simp only [U8, Set.mem_union, Set.mem_sdiff, mem_U6, Set.mem_ofPred_eq, Set.mem_singleton_iff, nf_ST]
  constructor
  · rintro (⟨⟨rfl, hn⟩, -⟩ | h)
    · exact absurd ⟨1, le_rfl, le_rfl, rfl⟩ hn
    · exact h
  · exact Or.inr

theorem mem_Sg3 {l : Loc} : l ∈ Sg3 ↔ l = ⟨Lp, p1⟩ := by simp [Sg3]
theorem mem_Sg5 {l : Loc} : l ∈ Sg5 ↔ l = ⟨Lp, p1⟩ ∨ l = ⟨Lf, p1⟩ := by simp [Sg5, mem_Sg3]; tauto
theorem mem_Sg6 {l : Loc} : l ∈ Sg6 ↔ l = ⟨Lp, p1⟩ ∨ l = ⟨Lf, p1⟩ ∨ l = ⟨Lx, p1⟩ := by
  simp [Sg6, mem_Sg5]; tauto
theorem mem_Sg8 {l : Loc} : l ∈ Sg8 ↔ l = ⟨Lp, p1⟩ ∨ l = ⟨Lf, p1⟩ ∨ l = ⟨Lx, p1⟩ ∨ l = ⟨Lx, ε⟩ := by
  simp [Sg8, mem_Sg6]; tauto

/-! ### The location-constraint environments -/

theorem C7_eq : C7 = fun l =>
    if l = ⟨L1, ε⟩ then some leF else if l = ⟨Lf, p1⟩ then some (.after ⟨S, ⟨Lp, p1⟩⟩)
    else if l = ⟨Lp, p1⟩ then some (.advTags ⟨Lx, p1⟩ Cons) else if l = ⟨Lx, ε⟩ then some (.advTags ⟨Lz, ε⟩ K0)
    else if l = ⟨Lz, ε⟩ then some (.start R T) else none := by
  funext l; simp only [C7, C4, C2, C1, C0, Function.update_apply]

theorem C4_eq : C4 = fun l =>
    if l = ⟨Lf, p1⟩ then some (.after ⟨S, ⟨Lp, p1⟩⟩)
    else if l = ⟨Lp, p1⟩ then some (.advTags ⟨Lx, p1⟩ Cons) else if l = ⟨Lx, ε⟩ then some (.advTags ⟨Lz, ε⟩ K0)
    else if l = ⟨Lz, ε⟩ then some (.start R T) else none := by
  funext l; simp only [C4, C2, C1, C0, Function.update_apply]

theorem C2_eq : C2 = fun l =>
    if l = ⟨Lp, p1⟩ then some (.advTags ⟨Lx, p1⟩ Cons) else if l = ⟨Lx, ε⟩ then some (.advTags ⟨Lz, ε⟩ K0)
    else if l = ⟨Lz, ε⟩ then some (.start R T) else none := by
  funext l; simp only [C2, C1, C0, Function.update_apply]

theorem C1_eq : C1 = fun l =>
    if l = ⟨Lx, ε⟩ then some (.advTags ⟨Lz, ε⟩ K0) else if l = ⟨Lz, ε⟩ then some (.start R T) else none := by
  funext l; simp only [C1, C0, Function.update_apply]

/-! ### The derivation, innermost first -/

/-- `K0 L_z^{R.ε} [t]`. -/
noncomputable def D8 :=
  HasType.tData (DD := DD₁) (FD := []) (Θ := Θs) Γ8 Sg8 C7 A8 N8 U8 K0 Lz ε [.var vt] T T [T] (fun _ => Lz) (fun _ => Lx) F8
    (inCtors_iff.2 (Or.inl ⟨rfl, rfl, rfl⟩)) hΘR (.nil _) rfl rfl
    (fun j h1 h2 => absurd h2 (by rw [nf_TT]; omega))
    (fun _ => by rw [C7_eq]; simp [ε, p1, Lx, L1, Lf, Lp, nf_TT])
    (fun k h1 h2 => absurd h2 (by rw [nf_TT]; simp; omega))
    (mem_N8.2 rfl)
    (by rintro ⟨le, h, hadv⟩; rw [C7_eq] at h; simp [ε, p1, Lx, L1, Lf, Lp, Lz] at h; subst h; exact hadv)
    (fun j h1 h2 => absurd h2 (by rw [nf_TT]; omega))
    (fun π' hπ' hne Lx' h => by
      rcases pathOf_T.1 hπ' with rfl | rfl
      · exact absurd rfl hne
      · have := mem_N8.1 h; simp [ε, Pos.extend] at this)
    ⟨fun _ => by rw [A_eqs.2.2.2.2.2.2.2.2]; exact aobs_aOf.2 (Or.inl ⟨rfl, rfl⟩),
      fun h => absurd h (by rw [nf_TT]; simp)⟩
    (fun j h1 h2 => absurd h2 (by rw [nf_TT]; omega))
    (fun t ht => mem_U8.2 rfl)
    (by simp [A8, AEnv.set, ε, p1])
    (fun j => absurd j.2 (by have := nf_TT; omega))
    (fun t => match t with
      | ⟨0, _⟩ => HasType.tVar Γ8 Sg8 C7 A8 N8 U8 vt T T ⟨Lx, ε⟩ (by simp [Γ8, vt]) (mem_Sg8.2 (by simp))
          hΘR (.nil _)
      | ⟨n + 1, h⟩ => absurd h (by rw [nf_TT]; simp))

/-! ### Atoms occurring in the environments (for the binders' freshness premises) -/

theorem atoms_C1 {a : Atom} (h : a ∈ C1.atoms) : a = Lx ∨ a = Lz := by
  obtain ⟨l, le, hl, ha⟩ := h
  rw [C1_eq] at hl
  simp only at hl
  split_ifs at hl <;> simp_all [locAtoms, LocExpr.locs, LTy.locs] <;> aesop

theorem atoms_C2 {a : Atom} (h : a ∈ C2.atoms) : a = Lp ∨ a = Lx ∨ a = Lz := by
  obtain ⟨l, le, hl, ha⟩ := h
  rw [C2_eq] at hl
  simp only at hl
  split_ifs at hl <;> simp_all [locAtoms, LocExpr.locs, LTy.locs] <;> aesop

theorem atoms_C4 {a : Atom} (h : a ∈ C4.atoms) : a = Lf ∨ a = Lp ∨ a = Lx ∨ a = Lz := by
  obtain ⟨l, le, hl, ha⟩ := h
  rw [C4_eq] at hl
  simp only at hl
  split_ifs at hl <;> simp_all [locAtoms, LocExpr.locs, LTy.locs] <;> aesop

theorem atoms_C0 {a : Atom} (h : a ∈ C0.atoms) : a = Lz := by
  obtain ⟨l, le, hl, ha⟩ := h
  simp only [C0] at hl
  split_ifs at hl with h1 <;> cases hl <;> subst_vars <;> simp [locAtoms, LocExpr.locs] at ha; exact ha.symm

theorem atoms_set {X : LocSet} {P : Loc → Prop} (hX : ∀ l, l ∈ X ↔ P l) {a : Atom} :
    a ∈ LocSet.atoms X ↔ ∃ l, P l ∧ l.atom = a := by
  simp only [LocSet.atoms, Set.mem_ofPred_eq, hX]

theorem Γ6_apply {x : Var} {t : LTy} (h : Γ6 x = some t) :
    t = ⟨S, ⟨Lx, p1⟩⟩ ∨ t = ⟨S, ⟨Lf, p1⟩⟩ ∨ t = ⟨S, ⟨Lp, p1⟩⟩ := by
  simp only [Γ6, Γ5, Γ3, Γ0, Function.update_apply] at h
  split_ifs at h <;> simp_all

theorem Γ3_apply {x : Var} {t : LTy} (h : Γ3 x = some t) : t = ⟨S, ⟨Lp, p1⟩⟩ := by
  simp only [Γ3, Γ0, Function.update_apply] at h
  split_ifs at h <;> simp_all

theorem hN9 {l : Loc} {X Y : LocSet} : l ∉ ((N8 \ ({⟨Lz, ε⟩} : LocSet)) \ X) \ Y := fun h =>
  h.1.1.2 (mem_N8.1 h.1.1.1)

/-! ### The derivation, continued outward -/

/-- `K L_x^{R.ε} [s]`. -/
noncomputable def Dk :=
  HasType.tData (DD := DD₁) (FD := []) (Θ := Θs) Γ6 Sg6 C7 A7 N7 U6 K Lx ε [.var vs] T T [S] lsK
    (fun _ => Lx) F7
    (inCtors_iff.2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hΘR (.nil _) rfl rfl
    (fun j h1 h2 τj hτj => by
      have := nf_ST
      obtain rfl : j = 1 := by omega
      simp at hτj; subst hτj
      rw [C7_eq]; simp [lsK, leF])
    (fun h => absurd h (by rw [nf_ST]; simp))
    (fun k h1 h2 => absurd h2 (by rw [nf_ST]; simp; omega))
    (mem_N7.2 (Or.inr (Or.inl rfl)))
    (by rintro ⟨le, h, hadv⟩; rw [C7_eq] at h; simp [ε, p1, Lx, L1, Lf, Lp, Lz] at h; subst h; exact hadv)
    (fun j h1 h2 => by
      have := nf_ST
      obtain rfl : j = 1 := by omega
      exact mem_N7.2 (Or.inr (Or.inr rfl)))
    (fun π' hπ' hne Lx' h => by
      rcases pathOf_T.1 hπ' with rfl | rfl
      · exact absurd rfl hne
      · have := mem_N7.1 h; simp [ε, Pos.extend] at this)
    ⟨fun h => absurd h (by rw [nf_ST]; simp),
      fun _ => by
        rw [nf_ST, A_eqs.2.2.2.2.2.2.2.1]
        exact ⟨aobs_aOf.2 (Or.inl ⟨rfl, rfl⟩), mem_N7.2 (Or.inr (Or.inr rfl))⟩⟩
    (fun j h1 h2 => by
      have := nf_ST
      obtain rfl : j = 1 := by omega
      exact mem_U6.2 rfl)
    (fun t ht => absurd ht (by rw [nf_ST]; simp))
    (by simp [A7, AEnv.set, ε, p1])
    (fun j => match j with
      | ⟨0, _⟩ => HasType.tVar Γ6 Sg6 C7 A7 N7 U6 vs S T ⟨Lx, p1⟩ (by simp [Γ6, vs])
          (mem_Sg6.2 (by simp)) hΘR typeAt_T_κ
      | ⟨n + 1, h⟩ => absurd h (by have := nf_ST; omega))
    (fun t => absurd t.2 (by have h1 := nf_ST; have h2 : ([S] : List Ty).length = 1 := rfl; omega))

/-- `let t = K L_x^{R.ε} [s] in K0 L_z^{R.ε} [t]`. -/
noncomputable def D7 :=
  HasType.tLet (DD := DD₁) (FD := []) (Θ := Θs) Γ6 Sg6 C7 A7 N7 U6 _ _ _ _ _ _ vt T ⟨Lx, ε⟩ _ _ _ Dk D8

/-- `letloc L_1^{R.ε} = advField(L_x^{R.ε}, K, 1, S@L_x^{R.(K,1)}) in …`. -/
noncomputable def D6 :=
  HasType.tAdvField (DD := DD₁) (FD := []) (Θ := Θs) Γ6 Sg6 C4 A6 N6 U6 _ _ _ L1 Lx Lx ε K 1 S F6 _ _
    (by rw [A_eqs.2.2.2.2.2.2.1]; exact aobs_aOf.2 (Or.inl ⟨rfl, rfl⟩))
    (mem_N6.2 (Or.inr rfl))
    (mem_Sg6.2 (Or.inr (Or.inr rfl)))
    (mem_U6.2 rfl)
    (typeOfField_K.2 rfl)
    ⟨le_rfl, rfl, fun _ => Lx, rfl, rfl, fun k h1 h2 => absurd h2 (by omega)⟩
    (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨x, t, hx, ha⟩
        rcases Γ6_apply hx with rfl | rfl | rfl <;> simp [L1, Lx, Lf, Lp] at ha
      · rintro ⟨l, hl, ha⟩
        rcases mem_Sg6.1 hl with rfl | rfl | rfl <;> simp [L1, Lx, Lf, Lp] at ha
      · intro h; rcases atoms_C4 h with h | h | h | h <;> simp [L1, Lx, Lf, Lp, Lz] at h
      · rw [A_eqs.2.2.2.2.2.2.1, aOf_atoms]; simp [L1, Lx]
      · rintro ⟨l, hl, ha⟩
        rcases mem_N6.1 hl with rfl | rfl <;> simp [L1, Lx, Lz] at ha
      · rintro ⟨l, hl, ha⟩; rw [mem_U6.1 hl] at ha; simp [L1, Lx] at ha)
    (by exact hN9)
    (by simp [L1, Lz])
    (by simp [A6, AEnv.set, ε, p1])
    D7

/-- `Cons L_x^{R.(K,1)} [v1, v2]`. -/
noncomputable def Dcons :=
  HasType.tData (DD := DD₁) (FD := []) (Θ := Θs) Γ5 Sg5 C4 A5 N5 U5 Cons Lx p1 [.var v1, .var v2] S T [S, S]
    (fun _ => Lx) lsC F5
    (inCtors_iff.2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) hΘR typeAt_T_κ rfl rfl
    (fun j h1 h2 => absurd h2 (by rw [nf_SS]; omega))
    (fun _ => by rw [C4_eq]; simp [lsC, p1, ε, Lx, Lf, Lp, nf_SS])
    (fun k h1 h2 => by
      have := nf_SS
      obtain rfl : k = 1 := by simp at h2; omega
      rw [C4_eq]; simp [lsC])
    (mem_N5.2 (mem_N1.2 (Or.inr (Or.inr rfl))))
    (by rintro ⟨le, h, hadv⟩; rw [C4_eq] at h; simp [ε, p1, Lx, Lf, Lp, Lz] at h)
    (fun j h1 h2 => absurd h2 (by rw [nf_SS]; omega))
    (fun π' hπ' hne => absurd (pathOf_S.1 hπ') hne)
    ⟨fun _ => by rw [nf_SS, A_eqs.2.2.2.2.2.1]; exact aobs_aOf.2 (Or.inr ⟨rfl, rfl⟩),
      fun h => absurd h (by rw [nf_SS]; simp)⟩
    (fun j h1 h2 => absurd h2 (by rw [nf_SS]; omega))
    (fun t ht => by
      rw [nf_SS] at ht; simp at ht
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · exact mem_U5.2 (Or.inl rfl)
      · exact mem_U5.2 (Or.inr rfl))
    (by simp [A5, AEnv.set, ε, p1])
    (fun j => absurd j.2 (by have := nf_SS; omega))
    (fun t => match t with
      | ⟨0, _⟩ => HasType.tVar Γ5 Sg5 C4 A5 N5 U5 v1 S T ⟨Lp, p1⟩ (by simp [Γ5, Γ3, v1, v2])
          (mem_Sg5.2 (Or.inl rfl)) hΘR typeAt_T_κ
      | ⟨1, _⟩ => HasType.tVar Γ5 Sg5 C4 A5 N5 U5 v2 S T ⟨Lf, p1⟩ (by simp [Γ5, v1, v2])
          (mem_Sg5.2 (Or.inr rfl)) hΘR typeAt_T_κ
      | ⟨n + 2, h⟩ => absurd h (by have := nf_SS; simp; omega))

noncomputable def D5 :=
  HasType.tLet (DD := DD₁) (FD := []) (Θ := Θs) Γ5 Sg5 C4 A5 N5 U5 _ _ _ _ _ _ vs S ⟨Lx, p1⟩ _ _ _ Dcons D6

/-- `Nil L_f^{R.(K,1)}`. -/
noncomputable def Dnil2 :=
  HasType.tData (DD := DD₁) (FD := []) (Θ := Θs) Γ3 Sg3 C4 A4 N4 U3 Nil Lf p1 [] S T []
    (fun _ => Lf) (fun _ => Lf) F4
    (inCtors_iff.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) hΘR typeAt_T_κ rfl rfl
    (fun j h1 h2 => absurd h2 (by rw [nf_nil]; omega))
    (fun h => absurd h (by simp))
    (fun k h1 h2 => absurd h2 (by simp; omega))
    (mem_N4.2 (Or.inr rfl))
    (by rintro ⟨le, h, hadv⟩; rw [C4_eq] at h; simp [ε, p1, Lx, Lf, Lp, Lz] at h; subst h; exact hadv)
    (fun j h1 h2 => absurd h2 (by rw [nf_nil]; omega))
    (fun π' hπ' hne => absurd (pathOf_S.1 hπ') hne)
    ⟨fun h => absurd h (by simp),
      fun _ => by rw [A_eqs.2.2.2.2.1]; exact ⟨aobs_aOf.2 (Or.inr ⟨rfl, rfl⟩), mem_N4.2 (Or.inr rfl)⟩⟩
    (fun j h1 h2 => absurd h2 (by rw [nf_nil]; omega))
    (fun t ht => absurd ht (by simp))
    (by simp [A4, AEnv.set, ε, p1])
    (fun j => absurd j.2 (by simp [nf_nil]))
    (fun t => absurd t.2 (by simp))

noncomputable def D4 :=
  HasType.tLet (DD := DD₁) (FD := []) (Θ := Θs) Γ3 Sg3 C4 A4 N4 U3 _ _ _ _ _ _ v2 S ⟨Lf, p1⟩ _ _ _ Dnil2 D5

/-- `letloc L_f^{R.(K,1)} = after(S@L'^{R.(K,1)}) in …`, the rule `R_f`. -/
noncomputable def D3 :=
  HasType.tAfter (DD := DD₁) (FD := []) (Θ := Θs) Γ3 Sg3 C2 A3 N3 U3 _ _ _ Lf Lp p1 T S F3 _ _
    (by rw [A_eqs.2.2.2.1]; exact aobs_aOf.2 (Or.inr ⟨rfl, rfl⟩))
    (mem_Sg3.2 rfl) hΘR typeAt_T_κ (mem_U3.2 rfl)
    (by rw [mem_N3, mem_N1]; simp [ε, p1, Lp, Lx, Lz])
    (fun _ => ⟨Lx, mem_N3.2 (mem_N1.2 (Or.inr (Or.inr rfl)))⟩)
    (fun πc hπc hne => absurd (pathOf_S.1 hπc) hne)
    (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨x, t, hx, ha⟩; rw [Γ3_apply hx] at ha; simp [Lf, Lp] at ha
      · rintro ⟨l, hl, ha⟩; rw [mem_Sg3.1 hl] at ha; simp [Lf, Lp] at ha
      · intro h; rcases atoms_C2 h with h | h | h <;> simp [Lx, Lf, Lp, Lz] at h
      · rw [A_eqs.2.2.2.1, aOf_atoms]; simp [Lf, Lx, Lp]
      · rintro ⟨l, hl, ha⟩
        rcases mem_N1.1 (mem_N3.1 hl) with rfl | rfl | rfl <;> simp [Lf, Lx, Lz] at ha
      · rintro ⟨l, hl, ha⟩; rw [mem_U3.1 hl] at ha; simp [Lf, Lp] at ha)
    (by exact hN9)
    (by simp [Lf, Lz])
    (by simp [A3, AEnv.set, ε, p1])
    D4

/-- `Nil L'^{R.(K,1)}`. -/
noncomputable def Dnil1 :=
  HasType.tData (DD := DD₁) (FD := []) (Θ := Θs) Γ0 ∅ C2 A2 N2 ∅ Nil Lp p1 [] S T []
    (fun _ => Lp) (fun _ => Lp) F2
    (inCtors_iff.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) hΘR typeAt_T_κ rfl rfl
    (fun j h1 h2 => absurd h2 (by rw [nf_nil]; omega))
    (fun h => absurd h (by simp))
    (fun k h1 h2 => absurd h2 (by simp; omega))
    (mem_N2.2 (Or.inr rfl))
    (by rintro ⟨le, h, hadv⟩; rw [C2_eq] at h; simp [ε, p1, Lx, Lp, Lz] at h; subst h; exact hadv)
    (fun j h1 h2 => absurd h2 (by rw [nf_nil]; omega))
    (fun π' hπ' hne => absurd (pathOf_S.1 hπ') hne)
    ⟨fun h => absurd h (by simp),
      fun _ => by rw [A_eqs.2.2.1]; exact ⟨aobs_aOf.2 (Or.inr ⟨rfl, rfl⟩), mem_N2.2 (Or.inr rfl)⟩⟩
    (fun j h1 h2 => absurd h2 (by rw [nf_nil]; omega))
    (fun t ht => absurd ht (by simp))
    (by simp [A2, AEnv.set, ε, p1])
    (fun j => absurd j.2 (by simp [nf_nil]))
    (fun t => absurd t.2 (by simp))

noncomputable def D2 :=
  HasType.tLet (DD := DD₁) (FD := []) (Θ := Θs) Γ0 ∅ C2 A2 N2 ∅ _ _ _ _ _ _ v1 S ⟨Lp, p1⟩ _ _ _ Dnil1 D3

/-- `letloc L'^{R.(K,1)} = advTags(L_x^{R.(K,1)}, Cons) in …`. -/
noncomputable def D1 :=
  HasType.tAdvTags (DD := DD₁) (FD := []) (Θ := Θs) Γ0 ∅ C1 A1 N1 ∅ _ _ _ Lp Lx Lx p1 Cons T S [S, S] F1 _ _
    (by rw [A_eqs.2.1]; exact aobs_aOf.2 (Or.inr ⟨rfl, rfl⟩))
    (mem_N1.2 (Or.inr (Or.inr rfl))) hΘR typeAt_T_κ
    (inCtors_iff.2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
    (by simp [nf_SS])
    ⟨rfl, by rintro ⟨le, h, -⟩; rw [C1_eq] at h; simp [ε, p1, Lx, Lz] at h,
      0, fun _ => Lx, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
    ⟨by simp [nf_SS], rfl, fun _ => Lx, rfl, rfl, fun k h1 h2 => absurd h2 (by rw [nf_SS]; omega)⟩
    (fun κ' π' h => absurd h pathOf_S_cons)
    (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [TEnv.atoms, Γ0]
      · simp [LocSet.atoms]
      · intro h; rcases atoms_C1 h with h | h <;> simp [Lx, Lp, Lz] at h
      · rw [A_eqs.2.1, aOf_atoms]; simp [Lx, Lp]
      · rintro ⟨l, hl, ha⟩
        rcases mem_N1.1 hl with rfl | rfl | rfl <;> simp [Lp, Lx, Lz] at ha
      · simp [LocSet.atoms])
    (by exact hN9)
    (by simp [Lp, Lz])
    (by simp [A1, AEnv.set, ε, p1])
    D2

/-- `D`: `letloc L_x^{R.ε} = advTags(L_z^{R.ε}, K0) in …`. -/
noncomputable def D0 :=
  HasType.tAdvTags (DD := DD₁) (FD := []) (Θ := Θs) Γ0 ∅ C0 A0 N0 ∅ _ _ _ Lx Lz Lz ε K0 T T [T] F0 _ _
    (by rw [A_eqs.1]; exact aobs_aOf.2 (Or.inl ⟨rfl, rfl⟩))
    (mem_N0.2 (Or.inl rfl)) hΘR (.nil _)
    (inCtors_iff.2 (Or.inl ⟨rfl, rfl, rfl⟩))
    (by simp [nf_TT])
    ⟨rfl, by rintro ⟨le, h, hadv⟩; simp [C0] at h; subst h; exact hadv,
      0, fun _ => Lz, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
    ⟨by simp [nf_TT], rfl, fun _ => Lz, rfl, rfl, fun k h1 h2 => absurd h2 (by rw [nf_TT]; omega)⟩
    (fun κ' π' h Lx' hm => by
      obtain ⟨rfl, rfl⟩ := pathOf_T_cons.1 h
      rcases mem_N0.1 hm with h' | h'
      · simp [ε, Pos.extend] at h'
      · simp [ε, p1, Pos.extend] at h'; exact ⟨h', by decide⟩)
    (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [TEnv.atoms, Γ0]
      · simp [LocSet.atoms]
      · intro h; have := atoms_C0 h; simp [Lx, Lz] at this
      · rw [A_eqs.1, aOf_atoms]; simp [Lx, Lz]
      · rintro ⟨l, hl, ha⟩
        rcases mem_N0.1 hl with rfl | rfl <;> simp [Lx, Lz] at ha
      · simp [LocSet.atoms])
    (by exact hN9)
    (by simp [Lx, Lz])
    (by simp [A0, bootA, F0, ε])
    D1

/-- Step 2 of the check: `D` is a derivation and it is clause-complete. -/
theorem cc_val : ∀ {J : Judg} (D : HasType DD₁ [] Θs J) {v : Val}, J.e = .val v → D.ClauseComplete := by
  intro J D v h
  cases D <;> first | trivial | simp at h

theorem D0_cc : D0.ClauseComplete := by
  simp only [D0, D1, D2, D3, D4, D5, D6, D7, D8, Dnil1, Dnil2, Dcons, Dk, HasType.ClauseComplete]
  repeat' constructor
  all_goals (intro j; exact cc_val _ rfl)

/-! ### Step 3: the conclusion fails -/

/-- The locations `D`'s constructor instances introduce: its five T-DataConstructor
destinations (`Nil` at `L'` and at `L_f`, `Cons` at `L_x^{R.(K,1)}`, `K` at
`L_x^{R.ε}`, `K0` at `L_z^{R.ε}`), and nothing else. -/
theorem introduced_D0 {l : Loc} (h : l ∈ (DNode.e _ _ D0).introduced) :
    l = ⟨Lp, p1⟩ ∨ l = ⟨Lf, p1⟩ ∨ l = ⟨Lx, p1⟩ ∨ l = ⟨Lx, ε⟩ ∨ l = ⟨Lz, ε⟩ := by
  simp only [DNode.introduced, D0, D1, D2, D3, D4, D5, D6, D7, D8, Dnil1, Dnil2, Dcons, Dk,
    HasType.introduced, Set.mem_union, Set.mem_singleton_iff] at h
  tauto

/-- No judgment of `D` holds `L_z^{R.(K,1)}` in its input `U`: it is neither in
`D`'s input `U` (empty) nor introduced by any constructor of `D`
(lem:claim-removal). -/
theorem no_consumer (c : List ℕ) (n : DNode DD₁ []) (hn : (DNode.e _ _ D0).subAt c = some n) :
    (⟨Lz, p1⟩ : Loc) ∉ n.inU := by
  intro h
  rcases ((lem_claim_removal_at (DNode.e _ _ D0) D0_cc c n hn).2.2 _ (Or.inl h)) with h' | h'
  · exact h'
  · rcases introduced_D0 h' with h' | h' | h' | h' | h' <;> simp [Lz, Lp, Lf, Lx, ε, p1] at h'

/-- The conclusion's core fails at `D`: there is no atom `L_x` with
`L_x^{R.ε}` and `L_x^{R.(K,1)}` in `D`'s input `N` and a judgment of `D`
(on any branch) consuming `L_x^{R.(K,1)}`. -/
theorem conclusion_fails (Lx' : Atom) (c : List ℕ) (n : DNode DD₁ [])
    (hn : (DNode.e _ _ D0).subAt c = some n) (h0 : (⟨Lx', ε⟩ : Loc) ∈ N0) (_h1 : (⟨Lx', p1⟩ : Loc) ∈ N0)
    (hU : (⟨Lx', p1⟩ : Loc) ∈ n.inU) : False := by
  rcases mem_N0.1 h0 with h | h
  · simp only [Loc.mk.injEq, and_true] at h; subst h
    exact no_consumer c n hn hU
  · simp [ε, p1] at h

/-! ### Step 4: the configuration -/

/-- `M(L_z^{R.ε})`: index 0 at the root and at the factored field `(K,1)`. -/
def c1 : Cursor := .mk 0 fun _ => none
def c0 : Cursor := .mk 0 fun k => if k = κ then some c1 else none
def M0 : MEnv := fun l => if l = ⟨Lz, ε⟩ then some c0 else none

theorem c0_proj {π : Path} {c : Cursor} (hπ : π = [] ∨ π = [κ]) (h : c0.proj π = some c) :
    (π = [] ∧ c = c0) ∨ (π = [κ] ∧ c = c1) := by
  rcases hπ with rfl | rfl
  · simp [Cursor.proj] at h; exact Or.inl ⟨rfl, h.symm⟩
  · simp [Cursor.proj, c0, c1] at h; exact Or.inr ⟨rfl, h.symm⟩

theorem mres_iff {l : Loc} {c : Cursor} :
    MRes DD₁ Θs M0 l c ↔ (l = ⟨Lz, ε⟩ ∧ c = c0) ∨ (l = ⟨Lz, p1⟩ ∧ c = c1) := by
  obtain ⟨a, r, π⟩ := l
  constructor
  · rintro ⟨π₀, π₁, τR, τ₀, c', hM, hp, hR, hτ, hπ, hc⟩
    simp only [M0, ε, Loc.mk.injEq, Pos.mk.injEq] at hM
    split_ifs at hM with hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    cases hM
    simp only at hp hR hτ; subst hp
    rw [hΘR] at hR; cases hR; cases hτ
    rcases c0_proj (pathOf_T.1 hπ) hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩) <;> simp only [ε, p1, Loc.mk.injEq, Pos.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h
    · exact ⟨[], [], T, T, c0, by simp [M0, ε], rfl, hΘR, .nil _, .nil _, rfl⟩
    · exact ⟨[], [κ], T, T, c0, by simp [M0, ε], rfl, hΘR, .nil _, pathOf_T.2 (Or.inr rfl),
        by simp [Cursor.proj, c0]⟩

theorem mdef_N0 {l : Loc} (h : l ∈ N0) : MDef DD₁ Θs M0 l := by
  rcases mem_N0.1 h with rfl | rfl
  · exact ⟨c0, mres_iff.2 (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨c1, mres_iff.2 (Or.inr ⟨rfl, rfl⟩)⟩

theorem aobs_A0 {ρ : Pos} {E : Loc} (h : AObs DD₁ Θs A0 ρ (.loc E)) :
    (ρ = ε ∧ E = ⟨Lz, ε⟩) ∨ (ρ = p1 ∧ E = ⟨Lz, p1⟩) := by
  rw [A_eqs.1] at h; exact aobs_aOf.1 h

theorem front_N0 {l : Loc} (h : l ∈ N0) : front DD₁ Θs [] M0 N0 l = MGet DD₁ Θs M0 l := by
  have h1 : ∃ c, MRes DD₁ Θs M0 l c := mdef_N0 h
  have h2 : ¬ (l ∉ N0 ∧ ∃ τR τ c', Θs l.pos.region = some τR ∧ TypeAt DD₁ τR l.pos.path τ ∧
      Nonempty (VWF DD₁ [] l.pos (Classical.choose h1) τ c')) := fun h' => h'.1 h
  simp only [front, MGet, dif_pos h1, dif_neg h2]

theorem storeWF : StoreWF DD₁ Θs ∅ C0 A0 N0 ∅ M0 [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1: no complete location
    intro l hl; exact hl.elim
  · -- 2: the one entry, `start R T` at `L_z^{R.ε}`, realized by index 0 everywhere
    intro l le h
    simp only [C0] at h; split_ifs at h with hl; cases h; subst hl
    refine ⟨⟨c0, mres_iff.2 (Or.inl ⟨rfl, rfl⟩)⟩, fun l' h => by simp [LocExpr.pred] at h,
      fun R' τ he => ⟨by cases he; rfl, fun c hc π n hn => ?_⟩, (fun _ _ h => by cases h),
      (fun _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
    rcases mres_iff.1 hc with ⟨-, rfl⟩ | ⟨h, -⟩
    · simp only [Cursor.rootAt, Option.map_eq_some_iff] at hn
      obtain ⟨c', hc', rfl⟩ := hn
      cases π with
      | nil => simp [Cursor.proj] at hc'; subst hc'; rfl
      | cons k π =>
        simp only [Cursor.proj, c0] at hc'
        split_ifs at hc' with hk
        · cases π with
          | nil => simp [Cursor.proj] at hc'; subst hc'; rfl
          | cons k' π => simp [c1, Cursor.proj] at hc'
        · simp at hc'
    · simp [ε, p1] at h
  · -- 3: allocation: every observed entry is pending, above `MaxIdx = -1`
    refine ⟨fun R' h => ?_, fun ρ _ E hE => ?_⟩
    · rw [A_eqs.1] at h; simp only [aOf] at h; split_ifs at h <;> cases h
    rcases aobs_A0 hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨mdef_N0 (mem_N0.2 (Or.inl rfl)), fun h => absurd (mem_N0.2 (Or.inl rfl)) h, fun _ c hc => ?_⟩
      rcases mres_iff.1 hc with ⟨-, rfl⟩ | ⟨h, -⟩
      · show ((0 : ℕ) : ℤ) > Store.maxIdx [] ε; simp [Store.maxIdx]
      · simp [ε, p1] at h
    · refine ⟨mdef_N0 (mem_N0.2 (Or.inr rfl)), fun h => absurd (mem_N0.2 (Or.inr rfl)) h, fun _ c hc => ?_⟩
      rcases mres_iff.1 hc with ⟨h, -⟩ | ⟨-, rfl⟩
      · simp [ε, p1] at h
      · show ((0 : ℕ) : ℤ) > Store.maxIdx [] p1; simp [Store.maxIdx]
  · -- 4: pending locations name unwritten cells (the store is empty)
    intro l hl
    obtain ⟨c, hc⟩ := mdef_N0 hl
    exact ⟨c, hc, by simp [Store.domAt, Store.addrs]⟩
  · intro l hl; exact hl.elim
  · intro ρ _ i hi; simp [Store.domAt, Store.addrs] at hi
  · intro l₁ hl; exact hl.elim
  · -- 6: one pending location per position; no entry names a predecessor
    refine ⟨fun Lx' Ly ρ hx hy _ _ => ?_, fun lx _ l₁ l₂ le₁ le₂ h => ?_, fun ρ E _ _ h => ?_⟩
    · have ex : ∀ L' : Atom, (⟨L', ρ⟩ : Loc) ∈ N0 → L' = Lz := fun L' h => by
        rcases mem_N0.1 h with h | h <;> simp only [Loc.mk.injEq] at h <;> exact h.1
      obtain rfl := ex _ hx; obtain rfl := ex _ hy
      exact ⟨fun _ => ⟨[Lz], ⟨by simp, fun i h => by simp at h⟩, by simp⟩, fun _ => rfl⟩
    · simp only [C0] at h; split_ifs at h <;> cases h
      intro _ h'; simp [LocExpr.pred] at h'
    · obtain ⟨l₁, le, h, hp⟩ := h
      simp only [C0] at h; split_ifs at h <;> cases h
      simp [LocExpr.pred] at hp
  · -- 7: the entry is the pending location itself
    intro ρ E hE Lx' hx _
    rcases aobs_A0 hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases mem_N0.1 hx with h | h <;> simp [ε, p1] at h <;> subst h <;> exact le_rfl
  · intro lu hu; exact hu.elim
  · intro lx _ _ τ' π₁ π₂ _ _ _ _ c _ i₁ hi₁; simp [Store.domAt, Store.addrs] at hi₁
  · -- 10: `L_z` spans `R.ε`, and it is the chain root of the entry there
    rintro ρ E hE Lx' hx ⟨π', τ', hne, hτ', hπ', hmem⟩
    rcases aobs_A0 hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases mem_N0.1 hx with h | h
      · simp only [Loc.mk.injEq, and_true] at h; subst h
        refine ⟨rfl, fun ⟨le, h, hadv⟩ => ?_, 0, fun _ => Lz, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
        simp [C0] at h; subst h; exact hadv
      · simp [ε, p1] at h
    · obtain ⟨τR, hR, hτ⟩ := hτ'
      simp only [p1] at hR hτ
      rw [hΘR] at hR; cases hR
      rcases typeAt_T hτ with ⟨h, -⟩ | ⟨-, rfl⟩
      · simp [p1] at h
      · exact absurd (pathOf_S.1 hπ') hne
  · -- 11: the member boundary is the entry's own front
    intro ρ E hE Lx' hx _ τ' π' _ _ c hc
    rcases hx with hx | hx
    · rcases aobs_A0 hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases mem_N0.1 hx with h | h <;> simp [ε, p1] at h <;> subst h <;>
        rcases hc with ⟨hN, rfl⟩ | ⟨h', -⟩ <;> (try exact h'.elim) <;> rw [front_N0 hN]
    · exact hx.elim
  · -- 12: one pending location per position
    intro Lx' Ly ρ hx hy _ _ τ' π₁ π₂ _ _ _ _ hlt
    have ex : ∀ L' : Atom, (⟨L', ρ⟩ : Loc) ∈ N0 → L' = Lz := fun L' h => by
      rcases mem_N0.1 h with h | h <;> simp only [Loc.mk.injEq] at h <;> exact h.1
    obtain rfl := ex _ hx; obtain rfl := ex _ hy
    exact absurd hlt (lt_irrefl _)

theorem writeLog : WriteLog (AllocPos DD₁ Θs M0) [] := ⟨fun e h => by simp at h, List.nodup_nil⟩

/-! ### The statement, and its failure at this instance -/

/-- lem:future-claim-branch with `R_f` anywhere in `D`: `⊢wfdecl`; `S` a write log at
`AllocatedPositions(M)`; `D` a clause-complete derivation of the expression
judgment whose inputs are a configuration's (store well-formedness of its
components with `M` and `S`); binder uniqueness and scope discipline; output `U`
at `ε`; `A` holding a location at `R.ε`; `R_f` (at address `a`) a
T-LetLoc-After binding `L_f^{R.π}` with `π = π₀.κ`; `β` a branch containing
`In(R_f)`. Conclusion: an atom `L_x` and a T-DataConstructor `K` of `D` on `β`
with `L_x^{R.π₀}`, `L_x^{R.π}` in `D`'s input `N`, `K`'s destination
`L_x^{R.π₀}`, `K` consuming `L_x^{R.π}` (in its input `U`, not its output; at
`R.π₀.κ` this is the factored-field site of lem:claim-site), and
`L_x^{R.π₀} = root_C(A(R.π₀))`. -/
def Statement : Prop :=
  ∀ (DD : Decls) (FD : List FunDecl) (Θ : Theta) (S : Store) (M : MEnv) (J : Judg) (D : HasType DD FD Θ J)
    (L₀ : Atom) (R₀ : Region) (a : List ℕ) (Rf : DNode DD FD) (lf : Loc) (le : LocExpr) (π₀ : Path)
    (κ' : Key) (β : Set Boundary),
    WfDecl DD → WriteLog (AllocPos DD Θ M) S → D.ClauseComplete →
    StoreWF DD Θ J.Sg J.C J.A J.N J.U M S → SinglyBound J.e FD L₀ R₀ →
    (∀ l ∈ J.U', l.pos.path = []) → (∃ l, AObs DD Θ J.A ⟨lf.pos.region, []⟩ (.loc l)) →
    (DNode.e _ J D).subAt a = some Rf → Rf.rule = .tAfter → Rf.letlocEntry = some (lf, le) →
    lf.pos.path = π₀ ++ [κ'] → IsBranch (DNode.e _ J D) β → (a, false) ∈ β →
    ∃ (Lx' : Atom) (c : List ℕ) (Kn : DNode DD FD), (DNode.e _ J D).subAt c = some Kn ∧
      Kn.rule = .tData ∧ (c, false) ∈ β ∧
      (⟨Lx', ⟨lf.pos.region, π₀⟩⟩ : Loc) ∈ J.N ∧ (⟨Lx', lf.pos⟩ : Loc) ∈ J.N ∧
      Kn.resLoc = ⟨Lx', ⟨lf.pos.region, π₀⟩⟩ ∧
      (⟨Lx', lf.pos⟩ : Loc) ∈ Kn.inU ∧ (⟨Lx', lf.pos⟩ : Loc) ∉ Kn.outU ∧
      ∃ E, AObs DD Θ J.A ⟨lf.pos.region, π₀⟩ (.loc E) ∧ ChainRoot J.C E ⟨Lx', ⟨lf.pos.region, π₀⟩⟩

/-- `D`'s term. -/
def eD : Expr :=
  .letloc ⟨Lx, ε⟩ (.advTags ⟨Lz, ε⟩ K0) <|
  .letloc ⟨Lp, p1⟩ (.advTags ⟨Lx, p1⟩ Cons) <|
  .letE v1 ⟨S, ⟨Lp, p1⟩⟩ (.datacon Nil ⟨Lp, p1⟩ []) <|
  .letloc ⟨Lf, p1⟩ (.after ⟨S, ⟨Lp, p1⟩⟩) <|
  .letE v2 ⟨S, ⟨Lf, p1⟩⟩ (.datacon Nil ⟨Lf, p1⟩ []) <|
  .letE vs ⟨S, ⟨Lx, p1⟩⟩ (.datacon Cons ⟨Lx, p1⟩ [.var v1, .var v2]) <|
  .letloc ⟨L1, ε⟩ leF <|
  .letE vt ⟨T, ⟨Lx, ε⟩⟩ (.datacon K ⟨Lx, ε⟩ [.var vs]) <|
  .datacon K0 ⟨Lz, ε⟩ [.var vt]

/-- Binder uniqueness and scope discipline of `D`'s term, against no
declarations and the bootstrap `L_z^R`. -/
theorem singly : SinglyBound eD [] Lz R :=
  ⟨by decide, by decide, by decide, by decide, fun i hi => absurd hi (by simp)⟩

/-- `In(R_f)` is a boundary of `D`: `R_f` is at address `[0, 0, 1]`. -/
theorem subAt_Rf : (DNode.e _ _ D0).subAt [0, 0, 1] = some (DNode.e _ _ D3) := rfl

theorem bdry_Rf : (([0, 0, 1], false) : Boundary) ∈ Boundaries (DNode.e _ _ D0) := by
  refine ⟨by rw [subAt_Rf]; rfl, ?_⟩
  rintro ⟨a₀, i, h, n, hn, hr⟩
  obtain ⟨rfl, -⟩ : a₀ = [0, 0] ∧ i = 1 := by
    have := List.append_inj' (h.symm.trans (by rfl : ([0, 0, 1] : List ℕ) = [0, 0] ++ [1])) rfl
    exact ⟨this.1, by simpa using this.2⟩
  have : (DNode.e _ _ D0).subAt [0, 0] = some (DNode.e _ _ D2) := rfl
  rw [this] at hn; cases hn
  simp [D2, DNode.rule] at hr

/-- lem:future-claim-branch with `R_f` anywhere in `D` is false. -/
theorem statement_false : ¬ Statement := by
  intro h
  obtain ⟨β, hβ, hbβ, -⟩ := (flow_comparable_iff_branch (DNode.e _ _ D0) bdry_Rf bdry_Rf).1 (Or.inl .refl)
  have hout : ∀ l ∈ ((((U8 \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [T] T ∧ l = ⟨Lz, ε.child ⟨K0, j⟩⟩}) \
      {l | ∃ t, t < [T].length - numFactored [T] T ∧ l = ⟨(fun _ => Lx) t, ε⟩}) ∪
      ({⟨Lz, ε⟩} : LocSet)) : LocSet), l.pos.path = [] := by
    rintro l (⟨⟨hl, -⟩, -⟩ | hl)
    · rw [mem_U8.1 hl]; rfl
    · rw [Set.mem_singleton_iff.1 hl]; rfl
  obtain ⟨Lx', c, Kn, hKn, -, -, h0, h1, -, hU, -⟩ :=
    h DD₁ [] Θs [] M0 _ D0 Lz R [0, 0, 1] (DNode.e _ _ D3) ⟨Lf, p1⟩ (.after ⟨S, ⟨Lp, p1⟩⟩) [] κ β
      wf writeLog D0_cc storeWF singly hout
      ⟨⟨Lz, ε⟩, by rw [A_eqs.1]; exact aobs_aOf.2 (Or.inl ⟨rfl, rfl⟩)⟩
      subAt_Rf rfl rfl rfl hβ hbβ
  exact conclusion_fails Lx' c Kn hKn h0 h1 hU

end SoCal.Findings.FutureClaimBranch

/-
This module shows that an alternative encoding of def:creal makes item 3 of
lem:creal-wellfounded false; it concerns that encoding, not the formalism
document. The development's encoding `CReal` (ConfigWF) satisfies item 3
(`creal_chainRoot_total`, lem:creal-wellfounded).

The alternative encoding (`CRealByForm` below) selects def:creal's branch by
the entry's form and does not ask the entry's predecessor to stand at the
key's own position, although all of the document's patterns write it there
(`advanceTags L'^{R.π}`, `(after τ'@L'^{R.π})`, `advanceField L'^{R.π} …` for
a key `L^{R.π}`). Under it lem:creal-wellfounded's item 3 ("`root_C(L^ρ)` is
defined at every `L^ρ` at which `M` is defined") is false: an `advanceField`
entry whose predecessor stands at another position is realized, puts its key
in `fieldLinks(C)`, and starts no chain at the key's position.
`byForm_item3_false` checks this. `not_creal` checks that `CReal`, which asks
the predecessor to stand at the key's position, rejects the same
configuration; item 3 holds of `CReal` (`creal_chainRoot_total`,
`lem_creal_wellfounded`).

Counterexample. `data U = Z`, `data T₂ = K U`; `Θ = {R_a ↦ T₂, R_b ↦ T₂}`;
`S = [(R_a.(K,1)[0], Z)]`; `M(L_b^{R_b}) = ⟨0⟩(K,1 ↦ ⟨0⟩)`,
`M(L_a^{R_a}) = M(L_b^{R_b})[(K,1) := ⟨1⟩]`;
`C(L_a^{R_a}) = advanceField L_b^{R_b} (K,1) beyond U@L_a^{R_a.(K,1)}`.
-/
import SoCal.Results.CrealWF

namespace SoCal.Findings.EncodingCReal

/-- def:creal encoded by form: each branch selected by the entry's form, the
predecessor's position unconstrained. -/
def CRealByForm (DD : Decls) (Θ : Theta) (S : Store) (C : CEnv) (M : MEnv) : Prop :=
  ∀ l le, C l = some le →
    MDef DD Θ M l ∧ (∀ l', le.pred = some l' → MDef DD Θ M l') ∧
    (∀ R τ, le = .start R τ → l.pos.region = R ∧
      ∀ c, MRes DD Θ M l c → ∀ π n, c.rootAt π = some n → n = 0) ∧
    (∀ l' K, le = .advTags l' K →
      ∀ c c', MRes DD Θ M l c → MRes DD Θ M l' c' → c = c'.tagNext) ∧
    (∀ t, le = .after t →
      ∀ c c', MRes DD Θ M l c → MRes DD Θ M t.loc c' → Nonempty (VWF DD S l.pos c' t.ty c)) ∧
    (∀ l' K j t, le = .advField l' K j t →
      ∀ c c', MRes DD Θ M l c → MRes DD Θ M l' c' →
        ∃ cK g, c'.proj [⟨K, j⟩] = some cK ∧ Nonempty (VWF DD S (l.pos.child ⟨K, j⟩) cK t.ty g) ∧
          c = c'.replace ⟨K, j⟩ g)

/-- lem:creal-wellfounded, item 3, over the by-form encoding (with the lemma's
write-once hypothesis and `⊢data`). -/
def ByFormStatement : Prop :=
  ∀ (DD : Decls) (Θ : Theta) (S : Store) (C : CEnv) (M : MEnv), WfDecl DD → WriteOnce S →
    CRealByForm DD Θ S C M → MEnv.WF DD Θ M → ∀ l, MDef DD Θ M l → ∃ l₀, ChainRoot C l l₀

def U : Ty := ⟨0⟩
def T₂ : Ty := ⟨1⟩
def Z : Con := ⟨0⟩
def K : Con := ⟨1⟩
def DDc : Decls := [⟨U, [(Z, [])]⟩, ⟨T₂, [(K, [U])]⟩]
def Ra : Region := ⟨0⟩
def Rb : Region := ⟨1⟩
def Θc : Theta := fun r => if r = Ra ∨ r = Rb then some T₂ else none
def La : Atom := ⟨0⟩
def Lb : Atom := ⟨1⟩
def la : Loc := ⟨La, ⟨Ra, []⟩⟩
def lb : Loc := ⟨Lb, ⟨Rb, []⟩⟩
def κ : Key := ⟨K, 1⟩
def cz : Cursor := .mk 0 fun _ => none
def g : Cursor := .mk 1 fun _ => none
def cb : Cursor := .mk 0 (Function.update (fun _ => none) κ (some cz))
def ca : Cursor := cb.replace κ g
def t : LTy := ⟨U, ⟨La, la.pos.child κ⟩⟩
def Cc : CEnv := fun l => if l = la then some (.advField lb K 1 t) else none
def Mc : MEnv := fun l => if l = la then some ca else if l = lb then some cb else none
def Sc : Store := [(⟨la.pos.child κ, 0⟩, Z)]

theorem inCtors_iff {τ : Ty} {K' : Con} {τs : List Ty} :
    InCtors DDc τ K' τs ↔ (τ = U ∧ K' = Z ∧ τs = []) ∨ (τ = T₂ ∧ K' = K ∧ τs = [U]) := by
  constructor
  · rintro ⟨d, hd, rfl, hk⟩
    simp only [DDc, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp_all
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨_, List.mem_cons_self .., rfl, List.mem_singleton_self _⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, List.mem_singleton_self _⟩

theorem not_inFac_U (κ' : Key) : ¬ InFac DDc U κ' := by
  rintro ⟨τs, τj, h, -, hj, -⟩
  rcases inCtors_iff.1 h with ⟨-, -, rfl⟩ | ⟨h, -⟩
  · simp at hj
  · exact absurd h (by simp [U, T₂])

theorem inFac_T₂ : InFac DDc T₂ κ :=
  ⟨[U], U, inCtors_iff.2 (Or.inr ⟨rfl, rfl, rfl⟩), le_rfl, rfl, by simp [U, T₂]⟩

theorem inFac_T₂_iff {κ' : Key} : InFac DDc T₂ κ' ↔ κ' = κ := by
  refine ⟨?_, fun h => h ▸ inFac_T₂⟩
  rintro ⟨τs, τj, h, h1, hj, -⟩
  rcases inCtors_iff.1 h with ⟨h, -⟩ | ⟨-, hK, rfl⟩
  · exact absurd h (by simp [U, T₂])
  · obtain ⟨c, j⟩ := κ'
    have : j - 1 = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
    simp only at hK h1 this; subst hK
    simp only [κ, Key.mk.injEq, true_and]; omega

theorem typeOfField_κ : TypeOfField DDc K 1 U :=
  ⟨T₂, [U], inCtors_iff.2 (Or.inr ⟨rfl, rfl, rfl⟩), fun τ₂ τs₂ h => by
    rcases inCtors_iff.1 h with ⟨-, h, -⟩ | ⟨h, -, h'⟩
    · exact absurd h (by simp [Z, K])
    · exact ⟨h, h'⟩, le_rfl, rfl⟩

theorem isCursor_U (i : ℕ) : IsCursor DDc U (.mk i fun _ => none) :=
  .mk U i _ (fun _ => U) (fun κ' => by simp [not_inFac_U κ']) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)

theorem isCursor_T₂ (i : ℕ) (c : Cursor) (hc : IsCursor DDc U c) :
    IsCursor DDc T₂ (.mk i (Function.update (fun _ => none) κ (some c))) := by
  refine .mk T₂ i _ (fun _ => U) (fun κ' => ?_) (fun κ' c' h => ?_) (fun κ' c' h => ?_)
  · rw [inFac_T₂_iff]; by_cases h : κ' = κ <;> simp [h]
  · by_cases h' : κ' = κ
    · subst h'; exact typeOfField_κ
    · simp [h'] at h
  · by_cases h' : κ' = κ
    · subst h'; simp at h; subst h; exact hc
    · simp [h'] at h

theorem isCursor_ca : IsCursor DDc T₂ ca := by
  have : ca = .mk 0 (Function.update (fun _ => none) κ (some g)) := by
    simp [ca, cb, Cursor.replace]
  rw [this]; exact isCursor_T₂ 0 g (isCursor_U 1)

theorem isCursor_cb : IsCursor DDc T₂ cb := isCursor_T₂ 0 cz (isCursor_U 0)

theorem hΘa : Θc Ra = some T₂ := by simp [Θc]
theorem hΘb : Θc Rb = some T₂ := by simp [Θc]
theorem la_ne_lb : la ≠ lb := by simp [la, lb, La, Lb]

/-- `M` read at a root location is its binding there. -/
theorem mres_root {l : Loc} {c : Cursor} (hl : l.pos.path = []) (h : MRes DDc Θc Mc l c) : Mc l = some c := by
  obtain ⟨π₀, π₁, -, -, c₀, hM, hp, -, -, -, hproj⟩ := h
  rw [hl] at hp
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hp.symm
  simp only [Cursor.proj, Option.some.injEq] at hproj; subst hproj
  obtain ⟨La', ⟨R', π'⟩⟩ := l
  simp only at hl; subst hl; exact hM

theorem mres_of {l : Loc} {c : Cursor} (hl : l.pos.path = []) (hΘ : Θc l.pos.region = some T₂)
    (h : Mc l = some c) : MRes DDc Θc Mc l c := by
  obtain ⟨La', ⟨R', π'⟩⟩ := l
  simp only at hl; subst hl
  exact ⟨[], [], T₂, T₂, c, h, rfl, hΘ, .nil _, .nil _, rfl⟩

theorem Mc_la : Mc la = some ca := by simp [Mc]
theorem Mc_lb : Mc lb = some cb := by simp [Mc, la_ne_lb.symm]

def vwf_field : VWF DDc Sc (la.pos.child κ) cz U g :=
  .data (la.pos.child κ) 0 (fun _ => none) U Z [] 0 0 (fun _ => cz) Fin.elim0 Fin.elim0 (fun _ => g)
    (isCursor_U 0) ⟨0, rfl⟩ (inCtors_iff.2 (Or.inl ⟨rfl, rfl, rfl⟩)) (by simp [numFactored])
    rfl rfl (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) rfl
    (fun k => Fin.elim0 k)

theorem creal_byForm : CRealByForm DDc Θc Sc Cc Mc := by
  intro l le h
  simp only [Cc] at h
  split_ifs at h with hl
  subst hl; cases h
  refine ⟨⟨ca, mres_of rfl hΘa Mc_la⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro l' h
    simp only [LocExpr.pred, Option.some.injEq] at h; subst h
    exact ⟨cb, mres_of rfl hΘb Mc_lb⟩
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ h; cases h
  · intro l' K' j t' h
    simp only [LocExpr.advField.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    intro c c' hc hc'
    have e1 := mres_root rfl hc; rw [Mc_la] at e1; cases e1
    have e2 := mres_root rfl hc'; rw [Mc_lb] at e2; cases e2
    exact ⟨cz, g, by simp [cb, Cursor.proj, κ], ⟨vwf_field⟩, rfl⟩

theorem Mc_dom {l : Loc} (h : (Mc l).isSome) : l = la ∨ l = lb := by
  simp only [Mc] at h; split_ifs at h with h1 h2 <;> simp_all

theorem menv_wf : MEnv.WF DDc Θc Mc := by
  refine ⟨Set.Finite.subset (Set.toFinite {la, lb}) fun l hl => Mc_dom hl, fun l c h => ?_, fun l₁ l₂ h₁ h₂ he => ?_⟩
  · rcases Mc_dom (show (Mc l).isSome by simp [h]) with rfl | rfl
    · rw [Mc_la] at h; cases h; exact ⟨T₂, T₂, hΘa, .nil _, isCursor_ca⟩
    · rw [Mc_lb] at h; cases h; exact ⟨T₂, T₂, hΘb, .nil _, isCursor_cb⟩
  · rcases Mc_dom h₁ with rfl | rfl <;> rcases Mc_dom h₂ with rfl | rfl <;> simp_all [la, lb, La, Lb]

theorem wfDecl : WfDecl DDc := by
  refine ⟨by simp [DDc, U, T₂, Z, K], ?_, ?_, ?_, ?_⟩
  · intro d hd K' τs hk τ' hτ'
    simp only [DDc, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp at hk; rw [hk.2] at hτ'; simp at hτ'
    · simp at hk; rw [hk.2] at hτ'; simp only [List.mem_singleton] at hτ'; subst hτ'
      exact ⟨_, List.mem_cons_self .., rfl⟩
  · intro d hd K' τs hk
    simp only [DDc, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp at hk; rw [hk.2]; exact ⟨0, le_rfl, fun j hj => by omega, fun j _ h => by simp at h⟩
    · simp at hk; rw [hk.2]
      refine ⟨1, le_rfl, fun j hj h => ?_, fun j hj h => by simp at h; omega⟩
      obtain rfl : j = 0 := by omega
      simp [U, T₂]
  · have key : ∀ a b, Relation.TransGen (Packs DDc) a b → a = T₂ ∧ b = U := by
      have step : ∀ a b, Packs DDc a b → a = T₂ ∧ b = U := by
        rintro a b ⟨K', τs, h, hm, -⟩
        rcases inCtors_iff.1 h with ⟨-, -, rfl⟩ | ⟨rfl, -, rfl⟩
        · simp at hm
        · simp at hm; exact ⟨rfl, hm⟩
      intro a b h
      induction h with
      | single h => exact step _ _ h
      | tail _ h ih => obtain ⟨-, rfl⟩ := ih; exact absurd (step _ _ h).1 (by simp [U, T₂])
    intro τ h
    obtain ⟨rfl, h⟩ := key τ τ h
    exact absurd h (by simp [U, T₂])
  · intro d hd
    simp only [DDc, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp

theorem no_root (l₀ : Loc) : ¬ ChainRoot Cc la l₀ := by
  rintro ⟨hp, hnf, k, ls, h0, hk, hlinks⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · apply hnf
    obtain ⟨a, ρ⟩ := l₀
    simp only at hp h0; subst hp
    have e : (⟨a, la.pos⟩ : Loc) = la := by rw [← h0, hk]
    rw [e]; exact ⟨.advField lb K 1 t, by simp [Cc], trivial⟩
  · obtain ⟨K', ki, t', h⟩ := hlinks 1 le_rfl hk1
    simp only [Cc] at h
    split_ifs at h
    simp only [Option.some.injEq, LocExpr.advField.injEq] at h
    have := congrArg (fun l : Loc => l.pos.region) h.1
    simp [lb, la, Ra, Rb] at this

theorem byForm_item3_false : ¬ ByFormStatement := by
  intro h
  obtain ⟨l₀, hl₀⟩ := h DDc Θc Sc Cc Mc wfDecl (by simp [WriteOnce, Sc]) creal_byForm menv_wf la
    ⟨ca, mres_of rfl hΘa Mc_la⟩
  exact no_root l₀ hl₀

/-- `CReal` rejects the configuration: the entry's predecessor
stands in another region. -/
theorem not_creal : ¬ CReal DDc Θc Sc Cc Mc := by
  intro h
  have := CReal.pred_pos h la (.advField lb K 1 t) lb (by simp [Cc]) rfl
  simp [la, lb, Ra, Rb] at this

end SoCal.Findings.EncodingCReal

/-
def:value-subst, proved binding-sensitively (definitions in SoCal/CaInst).

- α-equivalence is an equivalence relation (`Alpha.refl`, `Alpha.symm`,
  `Alpha.trans`).
- Any two capture-avoiding instances of a term under one substitution are
  α-equivalent (`caInst_unique`, from `CaInst.compose`).
- Without a clash, the plain replacement is a capture-avoiding instance
  (`caInst_plain`, `caInst_plain_subst1`).
- Freshening with a pairwise-distinct supply avoiding the names of a term is
  α-equivalent to it (`freshenE_alpha`): every bound occurrence keeps its
  binder, every free occurrence stays free. Then the plain replacement into the
  freshened term is a capture-avoiding instance of the term
  (`caInst_freshen`).
-/
import SoCal.CaInst
import SoCal.Results.SubstPlain
import SoCal.Results.FreshNoClash

namespace SoCal

/-! ### Stacks -/

/-- Every pair of the stack relates a name to itself. -/
def IdStack (Γ : BStack) : Prop := ∀ p ∈ Γ, p.1 = p.2

theorem IdStack.nil : IdStack [] := fun _ h => by simp at h

theorem IdStack.cons {Γ : BStack} (h : IdStack Γ) (n : SName) : IdStack ((n, n) :: Γ) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · rfl
  · exact h p hp

theorem IdStack.append {P Γ : BStack} (hP : IdStack P) (hΓ : IdStack Γ) : IdStack (P ++ Γ) := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact hP p hp
  · exact hΓ p hp

/-- The right-hand names of two stacks over the same left-hand names, paired. -/
def zipr : BStack → BStack → BStack
  | (_, b) :: Γ₁, (_, d) :: Γ₂ => (b, d) :: zipr Γ₁ Γ₂
  | _, _ => []

theorem zipr_append : ∀ {P₁ P₂ : BStack} (Γ₁ Γ₂ : BStack), P₁.length = P₂.length →
    zipr (P₁ ++ Γ₁) (P₂ ++ Γ₂) = zipr P₁ P₂ ++ zipr Γ₁ Γ₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | (_, _) :: P₁, (_, _) :: P₂, Γ₁, Γ₂, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, zipr, zipr_append Γ₁ Γ₂ h]

theorem zipr_length : ∀ {Γ₁ Γ₂ : BStack}, Γ₁.length = Γ₂.length → (zipr Γ₁ Γ₂).length = Γ₁.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (_, _) :: Γ₁, (_, _) :: Γ₂, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [zipr, zipr_length h]

theorem clausePairs_swap : ∀ bs₁ bs₂ : List (Var × LTy),
    (clausePairs bs₁ bs₂).map Prod.swap = clausePairs bs₂ bs₁
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | b₁ :: bs₁, b₂ :: bs₂ => by simp [clausePairs, clausePairs_swap bs₁ bs₂]

theorem clausePairs_id : ∀ bs : List (Var × LTy), IdStack (clausePairs bs bs)
  | [] => IdStack.nil
  | b :: bs => ((clausePairs_id bs).cons _).cons _

theorem clausePairs_length : ∀ {bs₁ bs₂ : List (Var × LTy)}, bs₁.length = bs₂.length →
    (clausePairs bs₁ bs₂).length = 2 * bs₁.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: bs₁, _ :: bs₂, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [clausePairs, List.length_cons, clausePairs_length h]; omega

theorem clausePairs_fst : ∀ {bs bs₁ bs₂ : List (Var × LTy)}, bs₁.length = bs.length → bs₂.length = bs.length →
    (clausePairs bs bs₁).map Prod.fst = (clausePairs bs bs₂).map Prod.fst
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | _ :: bs, _ :: bs₁, _ :: bs₂, h₁, h₂ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h₁ h₂
    simp [clausePairs, clausePairs_fst h₁ h₂]

theorem clausePairs_zipr : ∀ {bs bs₁ bs₂ : List (Var × LTy)}, bs₁.length = bs.length → bs₂.length = bs.length →
    zipr (clausePairs bs bs₁) (clausePairs bs bs₂) = clausePairs bs₁ bs₂
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | _ :: bs, _ :: bs₁, _ :: bs₂, h₁, h₂ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h₁ h₂
    simp [clausePairs, zipr, clausePairs_zipr h₁ h₂]

/-- The right-hand names of a binding group's pairs: its variables and its
annotation atoms. -/
theorem mem_clausePairs_snd : ∀ {bs₁ bs₂ : List (Var × LTy)}, bs₁.length = bs₂.length → ∀ {n : SName},
    n ∈ (clausePairs bs₁ bs₂).map Prod.snd ↔
      (∃ x ∈ bs₂.map (·.1), n = .var x) ∨ (∃ a ∈ bs₂.map (·.2.loc.atom), n = .atom a)
  | [], [], _, n => by simp [clausePairs]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b₁ :: bs₁, b₂ :: bs₂, h, n => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [clausePairs, List.map_cons, List.mem_cons, mem_clausePairs_snd h]
    aesop

/-! ### Names related through a stack -/

theorem AlphaName.id : ∀ {Γ : BStack}, IdStack Γ → ∀ n, AlphaName Γ n n
  | [], _, _ => rfl
  | (a, b) :: Γ, h, n => by
    have hab : a = b := h (a, b) List.mem_cons_self
    subst hab
    simp only [AlphaName]
    split_ifs with h'
    · exact h'
    · exact ⟨h', AlphaName.id (fun p hp => h p (List.mem_cons_of_mem _ hp)) n⟩

theorem AlphaName.id_eq : ∀ {Γ : BStack}, IdStack Γ → ∀ {n₁ n₂ : SName}, AlphaName Γ n₁ n₂ → n₁ = n₂
  | [], _, _, _, h => h
  | (a, b) :: Γ, hΓ, n₁, n₂, h => by
    have hab : a = b := hΓ (a, b) List.mem_cons_self
    subst hab
    simp only [AlphaName] at h
    split_ifs at h with h'
    · exact h' ▸ h
    · exact AlphaName.id_eq (fun p hp => hΓ p (List.mem_cons_of_mem _ hp)) h.2

theorem AlphaName.swap : ∀ {Γ : BStack} {n₁ n₂ : SName}, AlphaName Γ n₁ n₂ →
    AlphaName (Γ.map Prod.swap) n₂ n₁
  | [], _, _, h => h.symm
  | (a, b) :: Γ, n₁, n₂, h => by
    simp only [AlphaName, List.map_cons, Prod.swap_prod_mk] at h ⊢
    by_cases ha : a = n₁
    · rw [if_pos ha] at h; rw [if_pos h]; exact ha
    · rw [if_neg ha] at h; rw [if_neg h.1]; exact ⟨ha, AlphaName.swap h.2⟩

/-- A bound occurrence goes to a right-hand bound name. -/
theorem AlphaName.bound : ∀ {Γ : BStack} {n₁ n₂ : SName}, AlphaName Γ n₁ n₂ →
    n₁ ∈ Γ.map Prod.fst → n₂ ∈ Γ.map Prod.snd
  | [], _, _, _, h => by simp at h
  | (a, b) :: Γ, n₁, n₂, h, hm => by
    simp only [AlphaName] at h
    simp only [List.map_cons, List.mem_cons] at hm ⊢
    split_ifs at h with ha
    · exact Or.inl h.symm
    · exact Or.inr (AlphaName.bound h.2 (hm.resolve_left (Ne.symm ha)))

/-- A free occurrence stays, and stays free. -/
theorem AlphaName.free : ∀ {Γ : BStack} {n₁ n₂ : SName}, AlphaName Γ n₁ n₂ →
    n₁ ∉ Γ.map Prod.fst → n₂ = n₁ ∧ n₁ ∉ Γ.map Prod.snd
  | [], _, _, h, _ => ⟨h.symm, by simp⟩
  | (a, b) :: Γ, n₁, n₂, h, hm => by
    simp only [AlphaName] at h
    simp only [List.map_cons, List.mem_cons, not_or] at hm ⊢
    rw [if_neg (Ne.symm hm.1)] at h
    obtain ⟨rfl, h'⟩ := AlphaName.free h.2 hm.2
    exact ⟨rfl, Ne.symm h.1, h'⟩

theorem AlphaName.compose : ∀ {Γ₁ Γ₂ : BStack} {n n₁ n₂ : SName}, Γ₁.map Prod.fst = Γ₂.map Prod.fst →
    AlphaName Γ₁ n n₁ → AlphaName Γ₂ n n₂ → AlphaName (zipr Γ₁ Γ₂) n₁ n₂
  | [], [], _, _, _, _, h₁, h₂ => h₁ ▸ h₂
  | [], _ :: _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl
  | (a, b) :: Γ₁, (c, d) :: Γ₂, n, n₁, n₂, hl, h₁, h₂ => by
    simp only [List.map_cons, List.cons.injEq] at hl
    obtain ⟨rfl, hl⟩ := hl
    simp only [zipr, AlphaName] at h₁ h₂ ⊢
    by_cases ha : a = n
    · rw [if_pos ha] at h₁ h₂; rw [if_pos h₁]; exact h₂
    · rw [if_neg ha] at h₁ h₂; rw [if_neg h₁.1]; exact ⟨h₂.1, AlphaName.compose hl h₁.2 h₂.2⟩

/-- A name free on the right of both stacks is related to itself by their
right-hand names. -/
theorem AlphaName.free_both : ∀ {Γ₁ Γ₂ : BStack} {n : SName}, Γ₁.length = Γ₂.length →
    n ∉ Γ₁.map Prod.snd → n ∉ Γ₂.map Prod.snd → AlphaName (zipr Γ₁ Γ₂) n n
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | (a, b) :: Γ₁, (c, d) :: Γ₂, n, hl, h₁, h₂ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.map_cons, List.mem_cons, not_or] at h₁ h₂
    simp only [zipr, AlphaName]
    rw [if_neg (Ne.symm h₁.1)]
    exact ⟨Ne.symm h₂.1, AlphaName.free_both hl h₁.2 h₂.2⟩

theorem length_eq_of_fst {Γ₁ Γ₂ : BStack} (h : Γ₁.map Prod.fst = Γ₂.map Prod.fst) :
    Γ₁.length = Γ₂.length := by
  simpa using congrArg List.length h

/-! ### Locations, annotations, values -/

theorem AlphaPos.id {Γ : BStack} (h : IdStack Γ) (ρ : Pos) : AlphaPos Γ ρ ρ := ⟨AlphaName.id h _, rfl⟩
theorem AlphaLoc.id {Γ : BStack} (h : IdStack Γ) (l : Loc) : AlphaLoc Γ l l :=
  ⟨AlphaName.id h _, AlphaPos.id h _⟩
theorem AlphaLTy.id {Γ : BStack} (h : IdStack Γ) (t : LTy) : AlphaLTy Γ t t := ⟨rfl, AlphaLoc.id h _⟩
theorem AlphaLE.id {Γ : BStack} (h : IdStack Γ) : ∀ le : LocExpr, AlphaLE Γ le le
  | .start R τ => ⟨AlphaName.id h _, rfl⟩
  | .advTags l K => ⟨AlphaLoc.id h l, rfl⟩
  | .after t => AlphaLTy.id h t
  | .advField l K j t => ⟨AlphaLoc.id h l, rfl, rfl, AlphaLTy.id h t⟩
theorem AlphaVal.id {Γ : BStack} (h : IdStack Γ) : ∀ v : Val, AlphaVal Γ v v
  | .var _ => AlphaName.id h _
  | .locval l => AlphaLoc.id h l
theorem AlphaBinder.id {Γ : BStack} (h : IdStack Γ) (b : Var × LTy) : AlphaBinder Γ b b :=
  ⟨rfl, AlphaPos.id h _⟩

theorem AlphaPos.id_eq {Γ : BStack} (h : IdStack Γ) {ρ₁ ρ₂ : Pos} (hα : AlphaPos Γ ρ₁ ρ₂) : ρ₁ = ρ₂ := by
  obtain ⟨hr, hp⟩ := hα
  have := AlphaName.id_eq h hr
  simp only [SName.region.injEq] at this
  cases ρ₁; cases ρ₂; simp_all
theorem AlphaLoc.id_eq {Γ : BStack} (h : IdStack Γ) {l₁ l₂ : Loc} (hα : AlphaLoc Γ l₁ l₂) : l₁ = l₂ := by
  obtain ⟨ha, hp⟩ := hα
  have h1 := AlphaName.id_eq h ha
  have h2 := AlphaPos.id_eq h hp
  simp only [SName.atom.injEq] at h1
  obtain ⟨a₁, p₁⟩ := l₁; obtain ⟨a₂, p₂⟩ := l₂
  simp only at h1 h2; rw [h1, h2]
theorem AlphaLTy.id_eq {Γ : BStack} (h : IdStack Γ) {t₁ t₂ : LTy} (hα : AlphaLTy Γ t₁ t₂) : t₁ = t₂ := by
  obtain ⟨ht, hl⟩ := hα
  have h2 := AlphaLoc.id_eq h hl
  obtain ⟨τ₁, l₁⟩ := t₁; obtain ⟨τ₂, l₂⟩ := t₂
  simp only at ht h2; rw [ht, h2]
theorem AlphaLE.id_eq {Γ : BStack} (h : IdStack Γ) : ∀ {le₁ le₂ : LocExpr}, AlphaLE Γ le₁ le₂ → le₁ = le₂
  | .start _ _, .start _ _, hα => by
    obtain ⟨hr, rfl⟩ := hα
    have := AlphaName.id_eq h hr
    simp only [SName.region.injEq] at this; rw [this]
  | .advTags _ _, .advTags _ _, hα => by
    obtain ⟨hl, rfl⟩ := hα; rw [AlphaLoc.id_eq h hl]
  | .after _, .after _, hα => by rw [AlphaLTy.id_eq h hα]
  | .advField _ _ _ _, .advField _ _ _ _, hα => by
    obtain ⟨hl, rfl, rfl, ht⟩ := hα; rw [AlphaLoc.id_eq h hl, AlphaLTy.id_eq h ht]
  | .start _ _, .advTags _ _, hα | .start _ _, .after _, hα | .start _ _, .advField _ _ _ _, hα
  | .advTags _ _, .start _ _, hα | .advTags _ _, .after _, hα | .advTags _ _, .advField _ _ _ _, hα
  | .after _, .start _ _, hα | .after _, .advTags _ _, hα | .after _, .advField _ _ _ _, hα
  | .advField _ _ _ _, .start _ _, hα | .advField _ _ _ _, .advTags _ _, hα
  | .advField _ _ _ _, .after _, hα => hα.elim
theorem AlphaVal.id_eq {Γ : BStack} (h : IdStack Γ) : ∀ {v₁ v₂ : Val}, AlphaVal Γ v₁ v₂ → v₁ = v₂
  | .var _, .var _, hα => by
    have := AlphaName.id_eq h hα
    simp only [SName.var.injEq] at this; rw [this]
  | .locval _, .locval _, hα => by rw [AlphaLoc.id_eq h hα]
  | .var _, .locval _, hα | .locval _, .var _, hα => hα.elim

theorem AlphaPos.swap {Γ : BStack} {ρ₁ ρ₂ : Pos} (h : AlphaPos Γ ρ₁ ρ₂) : AlphaPos (Γ.map Prod.swap) ρ₂ ρ₁ :=
  ⟨h.1.swap, h.2.symm⟩
theorem AlphaLoc.swap {Γ : BStack} {l₁ l₂ : Loc} (h : AlphaLoc Γ l₁ l₂) : AlphaLoc (Γ.map Prod.swap) l₂ l₁ :=
  ⟨h.1.swap, h.2.swap⟩
theorem AlphaLTy.swap {Γ : BStack} {t₁ t₂ : LTy} (h : AlphaLTy Γ t₁ t₂) : AlphaLTy (Γ.map Prod.swap) t₂ t₁ :=
  ⟨h.1.symm, h.2.swap⟩
theorem AlphaLE.swap {Γ : BStack} : ∀ {le₁ le₂ : LocExpr}, AlphaLE Γ le₁ le₂ → AlphaLE (Γ.map Prod.swap) le₂ le₁
  | .start _ _, .start _ _, h => ⟨h.1.swap, h.2.symm⟩
  | .advTags _ _, .advTags _ _, h => ⟨h.1.swap, h.2.symm⟩
  | .after _, .after _, h => AlphaLTy.swap h
  | .advField _ _ _ _, .advField _ _ _ _, h => ⟨h.1.swap, h.2.1.symm, h.2.2.1.symm, h.2.2.2.swap⟩
  | .start _ _, .advTags _ _, h | .start _ _, .after _, h | .start _ _, .advField _ _ _ _, h
  | .advTags _ _, .start _ _, h | .advTags _ _, .after _, h | .advTags _ _, .advField _ _ _ _, h
  | .after _, .start _ _, h | .after _, .advTags _ _, h | .after _, .advField _ _ _ _, h
  | .advField _ _ _ _, .start _ _, h | .advField _ _ _ _, .advTags _ _, h
  | .advField _ _ _ _, .after _, h => h.elim
theorem AlphaVal.swap {Γ : BStack} : ∀ {v₁ v₂ : Val}, AlphaVal Γ v₁ v₂ → AlphaVal (Γ.map Prod.swap) v₂ v₁
  | .var _, .var _, h => AlphaName.swap h
  | .locval _, .locval _, h => AlphaLoc.swap h
  | .var _, .locval _, h | .locval _, .var _, h => h.elim
theorem AlphaBinder.swap {Γ : BStack} {b₁ b₂ : Var × LTy} (h : AlphaBinder Γ b₁ b₂) :
    AlphaBinder (Γ.map Prod.swap) b₂ b₁ := ⟨h.1.symm, h.2.swap⟩

section compose
variable {Γ₁ Γ₂ : BStack} (hl : Γ₁.map Prod.fst = Γ₂.map Prod.fst)
include hl

theorem AlphaPos.compose {ρ ρ₁ ρ₂ : Pos} (h₁ : AlphaPos Γ₁ ρ ρ₁) (h₂ : AlphaPos Γ₂ ρ ρ₂) :
    AlphaPos (zipr Γ₁ Γ₂) ρ₁ ρ₂ := ⟨AlphaName.compose hl h₁.1 h₂.1, h₁.2.symm.trans h₂.2⟩
theorem AlphaLoc.compose {l l₁ l₂ : Loc} (h₁ : AlphaLoc Γ₁ l l₁) (h₂ : AlphaLoc Γ₂ l l₂) :
    AlphaLoc (zipr Γ₁ Γ₂) l₁ l₂ := ⟨AlphaName.compose hl h₁.1 h₂.1, AlphaPos.compose hl h₁.2 h₂.2⟩
theorem AlphaLTy.compose {t t₁ t₂ : LTy} (h₁ : AlphaLTy Γ₁ t t₁) (h₂ : AlphaLTy Γ₂ t t₂) :
    AlphaLTy (zipr Γ₁ Γ₂) t₁ t₂ := ⟨h₁.1.symm.trans h₂.1, AlphaLoc.compose hl h₁.2 h₂.2⟩
theorem AlphaLE.compose : ∀ {le le₁ le₂ : LocExpr}, AlphaLE Γ₁ le le₁ → AlphaLE Γ₂ le le₂ →
    AlphaLE (zipr Γ₁ Γ₂) le₁ le₂
  | .start _ _, .start _ _, .start _ _, h₁, h₂ => ⟨AlphaName.compose hl h₁.1 h₂.1, h₁.2.symm.trans h₂.2⟩
  | .advTags _ _, .advTags _ _, .advTags _ _, h₁, h₂ =>
    ⟨AlphaLoc.compose hl h₁.1 h₂.1, h₁.2.symm.trans h₂.2⟩
  | .after _, .after _, .after _, h₁, h₂ => AlphaLTy.compose hl h₁ h₂
  | .advField _ _ _ _, .advField _ _ _ _, .advField _ _ _ _, h₁, h₂ =>
    ⟨AlphaLoc.compose hl h₁.1 h₂.1, h₁.2.1.symm.trans h₂.2.1, h₁.2.2.1.symm.trans h₂.2.2.1,
      AlphaLTy.compose hl h₁.2.2.2 h₂.2.2.2⟩
  | .start _ _, .advTags _ _, _, h₁, _ | .start _ _, .after _, _, h₁, _
  | .start _ _, .advField _ _ _ _, _, h₁, _ | .advTags _ _, .start _ _, _, h₁, _
  | .advTags _ _, .after _, _, h₁, _ | .advTags _ _, .advField _ _ _ _, _, h₁, _
  | .after _, .start _ _, _, h₁, _ | .after _, .advTags _ _, _, h₁, _
  | .after _, .advField _ _ _ _, _, h₁, _ | .advField _ _ _ _, .start _ _, _, h₁, _
  | .advField _ _ _ _, .advTags _ _, _, h₁, _ | .advField _ _ _ _, .after _, _, h₁, _ => h₁.elim
  | .start _ _, .start _ _, .advTags _ _, _, h₂ | .start _ _, .start _ _, .after _, _, h₂
  | .start _ _, .start _ _, .advField _ _ _ _, _, h₂ | .advTags _ _, .advTags _ _, .start _ _, _, h₂
  | .advTags _ _, .advTags _ _, .after _, _, h₂ | .advTags _ _, .advTags _ _, .advField _ _ _ _, _, h₂
  | .after _, .after _, .start _ _, _, h₂ | .after _, .after _, .advTags _ _, _, h₂
  | .after _, .after _, .advField _ _ _ _, _, h₂ | .advField _ _ _ _, .advField _ _ _ _, .start _ _, _, h₂
  | .advField _ _ _ _, .advField _ _ _ _, .advTags _ _, _, h₂
  | .advField _ _ _ _, .advField _ _ _ _, .after _, _, h₂ => h₂.elim
theorem AlphaVal.compose : ∀ {v v₁ v₂ : Val}, AlphaVal Γ₁ v v₁ → AlphaVal Γ₂ v v₂ →
    AlphaVal (zipr Γ₁ Γ₂) v₁ v₂
  | .var _, .var _, .var _, h₁, h₂ => AlphaName.compose hl h₁ h₂
  | .locval _, .locval _, .locval _, h₁, h₂ => AlphaLoc.compose hl h₁ h₂
  | .var _, .locval _, _, h₁, _ | .locval _, .var _, _, h₁, _ => h₁.elim
  | .var _, .var _, .locval _, _, h₂ | .locval _, .locval _, .var _, _, h₂ => h₂.elim
theorem AlphaBinder.compose {b b₁ b₂ : Var × LTy} (h₁ : AlphaBinder Γ₁ b b₁) (h₂ : AlphaBinder Γ₂ b b₂) :
    AlphaBinder (zipr Γ₁ Γ₂) b₁ b₂ := ⟨h₁.1.symm.trans h₂.1, AlphaPos.compose hl h₁.2 h₂.2⟩

end compose

/-! ### Value occurrences under a substitution -/

theorem caVal_none {Γ : BStack} {v₁ v₂ : Val} : CaVal Γ (fun _ => none) v₁ v₂ ↔ AlphaVal Γ v₁ v₂ := by
  cases v₁ <;> simp only [CaVal] <;> split_ifs <;> rfl

/-- A substituted value avoiding the right-hand names of both stacks is related
to itself by their right-hand names. -/
theorem AlphaVal.free_both {Γ₁ Γ₂ : BStack} (hl : Γ₁.length = Γ₂.length) {v : Val}
    (h₁ : ∀ n ∈ v.names, n ∉ Γ₁.map Prod.snd) (h₂ : ∀ n ∈ v.names, n ∉ Γ₂.map Prod.snd) :
    AlphaVal (zipr Γ₁ Γ₂) v v := by
  cases v with
  | var x => exact AlphaName.free_both hl (h₁ _ (by simp [Val.names])) (h₂ _ (by simp [Val.names]))
  | locval l =>
    exact ⟨AlphaName.free_both hl (h₁ _ (by simp [Val.names])) (h₂ _ (by simp [Val.names])),
      AlphaName.free_both hl (h₁ _ (by simp [Val.names])) (h₂ _ (by simp [Val.names])), rfl⟩

theorem CaVal.compose {Γ₁ Γ₂ : BStack} (hl : Γ₁.map Prod.fst = Γ₂.map Prod.fst)
    {θ : Var → Option Val} {v v₁ v₂ : Val} (h₁ : CaVal Γ₁ θ v v₁) (h₂ : CaVal Γ₂ θ v v₂) :
    AlphaVal (zipr Γ₁ Γ₂) v₁ v₂ := by
  cases v with
  | locval l => exact AlphaVal.compose hl h₁ h₂
  | var x =>
    simp only [CaVal] at h₁ h₂
    rw [hl] at h₁
    split_ifs at h₁ h₂ with hb
    · exact AlphaVal.compose hl h₁ h₂
    · revert h₁ h₂
      cases θ x with
      | some w =>
        rintro ⟨rfl, h₁⟩ ⟨rfl, h₂⟩
        exact AlphaVal.free_both (length_eq_of_fst hl) h₁ h₂
      | none => exact fun h₁ h₂ => AlphaVal.compose hl h₁ h₂

/-! ### Lists -/

theorem forall₂_same {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) : ∀ l : List α, List.Forall₂ R l l
  | [] => .nil
  | a :: l => .cons (h a) (forall₂_same h l)

theorem forall₂_flip {α β : Type} {R : α → β → Prop} {S : β → α → Prop} (h : ∀ a b, R a b → S b a) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ S l₂ l₁
  | _, _, .nil => .nil
  | _, _, .cons hab hl => .cons (h _ _ hab) (forall₂_flip h hl)

/-- Two relations from one source list give a relation between their targets. -/
theorem forall₂_join {α β γ : Type} {R : α → β → Prop} {S : α → γ → Prop} {T : β → γ → Prop}
    (h : ∀ a b c, R a b → S a c → T b c) :
    ∀ {l : List α} {l₁ : List β} {l₂ : List γ}, List.Forall₂ R l l₁ → List.Forall₂ S l l₂ →
      List.Forall₂ T l₁ l₂
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ hl₁, .cons h₂ hl₂ => .cons (h _ _ _ h₁ h₂) (forall₂_join h hl₁ hl₂)

theorem forall₂_map_right {α β : Type} {R : α → β → Prop} {S : α → β → Prop} (f : β → β)
    (h : ∀ a b, R a b → S a (f b)) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ S l₁ (l₂.map f)
  | _, _, .nil => .nil
  | _, _, .cons hab hl => .cons (h _ _ hab) (forall₂_map_right f h hl)

theorem forall₂_eq {α : Type} {R : α → α → Prop} (h : ∀ a b, R a b → a = b) :
    ∀ {l₁ l₂ : List α}, List.Forall₂ R l₁ l₂ → l₁ = l₂
  | _, _, .nil => rfl
  | _, _, .cons hab hl => by rw [h _ _ hab, forall₂_eq h hl]

/-! ### α-equivalence is an equivalence -/

private theorem caInst_refl_aux (e : Expr) : ∀ Γ : BStack, IdStack Γ → CaInst Γ (fun _ => none) e e := by
  induction e using Expr.rec (motive_2 := fun p => ∀ Γ : BStack, IdStack Γ →
      CaInstPat Γ (fun _ => none) p p)
    (motive_3 := fun ps => ∀ Γ : BStack, IdStack Γ → CaInstPats Γ (fun _ => none) ps ps) with
  | val v => intro Γ hΓ; simp only [CaInst]; exact caVal_none.2 (AlphaVal.id hΓ v)
  | app f ls vs =>
    intro Γ hΓ; simp only [CaInst]
    exact ⟨trivial, forall₂_same (AlphaLoc.id hΓ) ls, forall₂_same (fun v => caVal_none.2 (AlphaVal.id hΓ v)) vs⟩
  | datacon K l vs =>
    intro Γ hΓ; simp only [CaInst]
    exact ⟨trivial, AlphaLoc.id hΓ l, forall₂_same (fun v => caVal_none.2 (AlphaVal.id hΓ v)) vs⟩
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro Γ hΓ; simp only [CaInst]; exact ⟨AlphaLTy.id hΓ t, ih₁ Γ hΓ, ih₂ _ (hΓ.cons _)⟩
  | letloc l le e ih =>
    intro Γ hΓ; simp only [CaInst]; exact ⟨AlphaPos.id hΓ _, AlphaLE.id hΓ le, ih _ (hΓ.cons _)⟩
  | letregion R τ e ih => intro Γ hΓ; simp only [CaInst]; exact ⟨trivial, ih _ (hΓ.cons _)⟩
  | case v ps ih =>
    intro Γ hΓ; simp only [CaInst]; exact ⟨caVal_none.2 (AlphaVal.id hΓ v), ih Γ hΓ⟩
  | mk K bs e ih =>
    rename_i Γ hΓ; simp only [CaInstPat]
    exact ⟨trivial, forall₂_same (AlphaBinder.id hΓ) bs, ih _ ((clausePairs_id bs).append hΓ)⟩
  | nil => rename_i Γ hΓ; simp only [CaInstPats]
  | cons p ps ihp ihps => rename_i Γ hΓ; simp only [CaInstPats]; exact ⟨ihp Γ hΓ, ihps Γ hΓ⟩

/-- α-equivalence is reflexive. -/
theorem Alpha.refl (e : Expr) : Alpha e e := caInst_refl_aux e [] IdStack.nil

private theorem caInst_symm_aux (e₁ : Expr) : ∀ (Γ : BStack) (e₂ : Expr),
    CaInst Γ (fun _ => none) e₁ e₂ → CaInst (Γ.map Prod.swap) (fun _ => none) e₂ e₁ := by
  induction e₁ using Expr.rec (motive_2 := fun p => ∀ (Γ : BStack) (p₂ : Pat),
      CaInstPat Γ (fun _ => none) p p₂ → CaInstPat (Γ.map Prod.swap) (fun _ => none) p₂ p)
    (motive_3 := fun ps => ∀ (Γ : BStack) (ps₂ : List Pat),
      CaInstPats Γ (fun _ => none) ps ps₂ → CaInstPats (Γ.map Prod.swap) (fun _ => none) ps₂ ps) with
  | val v =>
    intro Γ e₂ h; cases e₂ <;> simp only [CaInst] at h ⊢
    exact caVal_none.2 (caVal_none.1 h).swap
  | app f ls vs =>
    intro Γ e₂ h; cases e₂ <;> simp only [CaInst] at h ⊢
    exact ⟨h.1.symm, forall₂_flip (fun _ _ => AlphaLoc.swap) h.2.1,
      forall₂_flip (fun _ _ hv => caVal_none.2 (caVal_none.1 hv).swap) h.2.2⟩
  | datacon K l vs =>
    intro Γ e₂ h; cases e₂ <;> simp only [CaInst] at h ⊢
    exact ⟨h.1.symm, h.2.1.swap, forall₂_flip (fun _ _ hv => caVal_none.2 (caVal_none.1 hv).swap) h.2.2⟩
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro Γ e h; cases e <;> simp only [CaInst] at h ⊢
    exact ⟨h.1.swap, ih₁ _ _ h.2.1, ih₂ _ _ h.2.2⟩
  | letloc l le e ih =>
    intro Γ e' h; cases e' <;> simp only [CaInst] at h ⊢
    exact ⟨h.1.swap, h.2.1.swap, ih _ _ h.2.2⟩
  | letregion R τ e ih =>
    intro Γ e' h; cases e' <;> simp only [CaInst] at h ⊢
    exact ⟨h.1.symm, ih _ _ h.2⟩
  | case v ps ih =>
    intro Γ e' h; cases e' <;> simp only [CaInst] at h ⊢
    exact ⟨caVal_none.2 (caVal_none.1 h.1).swap, ih _ _ h.2⟩
  | mk K bs e ih =>
    rename_i Γ p₂ h
    obtain ⟨K₂, bs₂, e₂⟩ := p₂
    simp only [CaInstPat] at h ⊢
    refine ⟨h.1.symm, forall₂_flip (fun _ _ => AlphaBinder.swap) h.2.1, ?_⟩
    have := ih _ _ h.2.2
    rwa [List.map_append, clausePairs_swap] at this
  | nil => rename_i Γ ps₂ h; cases ps₂ <;> simp only [CaInstPats] at h ⊢
  | cons p ps ihp ihps =>
    rename_i Γ ps₂ h; cases ps₂ <;> simp only [CaInstPats] at h ⊢
    exact ⟨ihp _ _ h.1, ihps _ _ h.2⟩

/-- α-equivalence is symmetric. -/
theorem Alpha.symm {e₁ e₂ : Expr} (h : Alpha e₁ e₂) : Alpha e₂ e₁ := caInst_symm_aux e₁ [] e₂ h

private theorem caInst_compose_aux (θ : Var → Option Val) (e : Expr) : ∀ (Γ₁ Γ₂ : BStack) (e₁ e₂ : Expr),
    Γ₁.map Prod.fst = Γ₂.map Prod.fst → CaInst Γ₁ θ e e₁ → CaInst Γ₂ θ e e₂ →
      CaInst (zipr Γ₁ Γ₂) (fun _ => none) e₁ e₂ := by
  induction e using Expr.rec (motive_2 := fun p => ∀ (Γ₁ Γ₂ : BStack) (p₁ p₂ : Pat),
      Γ₁.map Prod.fst = Γ₂.map Prod.fst → CaInstPat Γ₁ θ p p₁ → CaInstPat Γ₂ θ p p₂ →
        CaInstPat (zipr Γ₁ Γ₂) (fun _ => none) p₁ p₂)
    (motive_3 := fun ps => ∀ (Γ₁ Γ₂ : BStack) (ps₁ ps₂ : List Pat),
      Γ₁.map Prod.fst = Γ₂.map Prod.fst → CaInstPats Γ₁ θ ps ps₁ → CaInstPats Γ₂ θ ps ps₂ →
        CaInstPats (zipr Γ₁ Γ₂) (fun _ => none) ps₁ ps₂) with
  | val v =>
    intro Γ₁ Γ₂ e₁ e₂ hl h₁ h₂
    cases e₁ <;> simp only [CaInst] at h₁; cases e₂ <;> simp only [CaInst] at h₂ ⊢
    exact caVal_none.2 (CaVal.compose hl h₁ h₂)
  | app f ls vs =>
    intro Γ₁ Γ₂ e₁ e₂ hl h₁ h₂
    cases e₁ <;> simp only [CaInst] at h₁; cases e₂ <;> simp only [CaInst] at h₂ ⊢
    exact ⟨h₁.1.symm.trans h₂.1, forall₂_join (R := AlphaLoc Γ₁) (S := AlphaLoc Γ₂) (T := AlphaLoc (zipr Γ₁ Γ₂)) (fun _ _ _ => AlphaLoc.compose hl) h₁.2.1 h₂.2.1,
      forall₂_join (R := CaVal Γ₁ θ) (S := CaVal Γ₂ θ) (T := CaVal (zipr Γ₁ Γ₂) fun _ => none) (fun _ _ _ a b => caVal_none.2 (CaVal.compose hl a b)) h₁.2.2 h₂.2.2⟩
  | datacon K l vs =>
    intro Γ₁ Γ₂ e₁ e₂ hl h₁ h₂
    cases e₁ <;> simp only [CaInst] at h₁; cases e₂ <;> simp only [CaInst] at h₂ ⊢
    exact ⟨h₁.1.symm.trans h₂.1, AlphaLoc.compose hl h₁.2.1 h₂.2.1,
      forall₂_join (R := CaVal Γ₁ θ) (S := CaVal Γ₂ θ) (T := CaVal (zipr Γ₁ Γ₂) fun _ => none) (fun _ _ _ a b => caVal_none.2 (CaVal.compose hl a b)) h₁.2.2 h₂.2.2⟩
  | letE x t a b iha ihb =>
    intro Γ₁ Γ₂ e₁ e₂ hl h₁ h₂
    cases e₁ <;> simp only [CaInst] at h₁; cases e₂ <;> simp only [CaInst] at h₂ ⊢
    exact ⟨AlphaLTy.compose hl h₁.1 h₂.1, iha _ _ _ _ hl h₁.2.1 h₂.2.1,
      ihb _ _ _ _ (by simp [hl]) h₁.2.2 h₂.2.2⟩
  | letloc l le e ih =>
    intro Γ₁ Γ₂ e₁ e₂ hl h₁ h₂
    cases e₁ <;> simp only [CaInst] at h₁; cases e₂ <;> simp only [CaInst] at h₂ ⊢
    exact ⟨AlphaPos.compose hl h₁.1 h₂.1, AlphaLE.compose hl h₁.2.1 h₂.2.1,
      ih _ _ _ _ (by simp [hl]) h₁.2.2 h₂.2.2⟩
  | letregion R τ e ih =>
    intro Γ₁ Γ₂ e₁ e₂ hl h₁ h₂
    cases e₁ <;> simp only [CaInst] at h₁; cases e₂ <;> simp only [CaInst] at h₂ ⊢
    exact ⟨h₁.1.symm.trans h₂.1, ih _ _ _ _ (by simp [hl]) h₁.2 h₂.2⟩
  | case v ps ih =>
    intro Γ₁ Γ₂ e₁ e₂ hl h₁ h₂
    cases e₁ <;> simp only [CaInst] at h₁; cases e₂ <;> simp only [CaInst] at h₂ ⊢
    exact ⟨caVal_none.2 (CaVal.compose hl h₁.1 h₂.1), ih _ _ _ _ hl h₁.2 h₂.2⟩
  | mk K bs e ih =>
    rename_i Γ₁ Γ₂ p₁ p₂ hl h₁ h₂
    obtain ⟨K₁, bs₁, e₁⟩ := p₁
    obtain ⟨K₂, bs₂, e₂⟩ := p₂
    simp only [CaInstPat] at h₁ h₂ ⊢
    have hl₁ := h₁.2.1.length_eq
    have hl₂ := h₂.2.1.length_eq
    refine ⟨h₁.1.symm.trans h₂.1, forall₂_join (R := AlphaBinder Γ₁) (S := AlphaBinder Γ₂) (T := AlphaBinder (zipr Γ₁ Γ₂)) (fun _ _ _ => AlphaBinder.compose hl) h₁.2.1 h₂.2.1, ?_⟩
    have := ih _ _ _ _ (by simp only [List.map_append, hl, clausePairs_fst hl₁.symm hl₂.symm])
      h₁.2.2 h₂.2.2
    rwa [zipr_append _ _ (by rw [clausePairs_length hl₁, clausePairs_length hl₂]),
      clausePairs_zipr hl₁.symm hl₂.symm] at this
  | nil =>
    rename_i Γ₁ Γ₂ ps₁ ps₂ hl h₁ h₂
    cases ps₁ <;> simp only [CaInstPats] at h₁; cases ps₂ <;> simp only [CaInstPats] at h₂ ⊢
  | cons p ps ihp ihps =>
    rename_i Γ₁ Γ₂ ps₁ ps₂ hl h₁ h₂
    cases ps₁ <;> simp only [CaInstPats] at h₁; cases ps₂ <;> simp only [CaInstPats] at h₂ ⊢
    exact ⟨ihp _ _ _ _ hl h₁.1 h₂.1, ihps _ _ _ _ hl h₁.2 h₂.2⟩

/-- Two capture-avoiding instances of one term at stacks over the same
left-hand names are α-related by the right-hand names. -/
theorem CaInst.compose {Γ₁ Γ₂ : BStack} {θ : Var → Option Val} {e e₁ e₂ : Expr}
    (hl : Γ₁.map Prod.fst = Γ₂.map Prod.fst) (h₁ : CaInst Γ₁ θ e e₁) (h₂ : CaInst Γ₂ θ e e₂) :
    CaInst (zipr Γ₁ Γ₂) (fun _ => none) e₁ e₂ :=
  caInst_compose_aux θ e Γ₁ Γ₂ e₁ e₂ hl h₁ h₂

/-- **Uniqueness up to α** (def:value-subst): any two capture-avoiding
instances of a term under one substitution are α-equivalent. -/
theorem caInst_unique {θ : Var → Option Val} {e e₁ e₂ : Expr} (h₁ : CaInst [] θ e e₁)
    (h₂ : CaInst [] θ e e₂) : Alpha e₁ e₂ :=
  CaInst.compose rfl h₁ h₂

/-- α-equivalence is transitive. -/
theorem Alpha.trans {e₁ e₂ e₃ : Expr} (h₁ : Alpha e₁ e₂) (h₂ : Alpha e₂ e₃) : Alpha e₁ e₃ :=
  caInst_unique h₁.symm h₂

/-! ### Replacement into an α-equivalent term -/

/-- No value `θ` substitutes names a variable of `xs`, an atom of `as` or a
region of `rs` (the binders of a term). -/
def RangeAvoids (θ : Var → Option Val) (xs : List Var) (as : List Atom) (rs : List Region) : Prop :=
  ∀ y v, θ y = some v →
    (∀ x ∈ v.vars, x ∉ xs) ∧ (∀ l ∈ v.locs, l.atom ∉ as) ∧ (∀ l ∈ v.locs, l.pos.region ∉ rs)

theorem RangeAvoids.mono {θ : Var → Option Val} {xs xs' : List Var} {as as' : List Atom}
    {rs rs' : List Region} (h : RangeAvoids θ xs as rs) (hx : ∀ x ∈ xs', x ∈ xs) (ha : ∀ a ∈ as', a ∈ as)
    (hr : ∀ R ∈ rs', R ∈ rs) : RangeAvoids θ xs' as' rs' := fun y v hv =>
  ⟨fun x hx' h' => (h y v hv).1 x hx' (hx x h'), fun l hl h' => (h y v hv).2.1 l hl (ha _ h'),
    fun l hl h' => (h y v hv).2.2 l hl (hr _ h')⟩

theorem Val.var_mem_names {v : Val} {x : Var} : SName.var x ∈ v.names ↔ x ∈ v.vars := by
  cases v <;> simp [Val.names, Val.vars]

theorem Val.atom_mem_names {v : Val} {a : Atom} : SName.atom a ∈ v.names ↔ ∃ l ∈ v.locs, l.atom = a := by
  cases v <;> simp [Val.names, Val.locs, eq_comm]

theorem Val.region_mem_names {v : Val} {R : Region} :
    SName.region R ∈ v.names ↔ ∃ l ∈ v.locs, l.pos.region = R := by
  cases v <;> simp [Val.names, Val.locs, eq_comm]

theorem vecSubst_mem {xs : List Var} {vs : List Val} {y : Var} {v : Val} (h : vecSubst xs vs y = some v) :
    v ∈ vs := by
  simp only [vecSubst, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  exact (List.of_mem_zip (List.mem_of_find?_eq_some hp)).2

/-- Without a clash, no substituted value names a binder of the term. -/
theorem rangeAvoids_of_noClash {xs : List Var} {vs : List Val} {e : Expr} (h : ¬ Clash vs e) :
    RangeAvoids (vecSubst xs vs) e.bvars (e.atomBinders.map Prod.fst) (e.regionBinders.map Prod.fst) :=
  fun _ v hv => have hv := vecSubst_mem hv
  ⟨fun x hx hb => h (Or.inl ⟨v, hv, x, hx, hb⟩), fun l hl hb => h (Or.inr (Or.inl ⟨v, hv, l, hl, hb⟩)),
    fun l hl hb => h (Or.inr (Or.inr ⟨v, hv, l, hl, hb⟩))⟩

section substP
variable {θ : Var → Option Val}

theorem caVal_substV {Γ : BStack} {s : Var → Option Val}
    (hs : ∀ y, s y = if SName.var y ∈ Γ.map Prod.snd then none else θ y)
    (hav : ∀ n ∈ Γ.map Prod.snd, ∀ y v, θ y = some v → n ∉ v.names) :
    ∀ {v v₀ : Val}, AlphaVal Γ v v₀ → CaVal Γ θ v (v₀.substV s)
  | .locval _, .locval _, h => h
  | .var x, .var x₀, h => by
    simp only [CaVal]
    split_ifs with hb
    · have := AlphaName.bound h hb
      simp only [Val.substV, hs, if_pos this, Option.getD_none]
      exact h
    · obtain ⟨hx, hfr⟩ := AlphaName.free h hb
      simp only [SName.var.injEq] at hx; subst hx
      have hsx : s x₀ = θ x₀ := by rw [hs, if_neg hfr]
      cases hθ : θ x₀ with
      | some w =>
        simp only [Val.substV, hsx, hθ, Option.getD_some, true_and]
        exact fun n hn hn' => hav n hn' x₀ w hθ hn
      | none => simp only [Val.substV, hsx, hθ, Option.getD_none]; exact h
  | .var _, .locval _, h | .locval _, .var _, h => h.elim

theorem ite_of_iff {p q : Prop} [Decidable p] [Decidable q] {α : Type} (a b : α) (h : p ↔ q) :
    (if p then a else b) = (if q then a else b) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (mt h.2 hp)]

theorem dropVars_cons_stack {Γ : BStack} {s : Var → Option Val} (n : SName) (x₀ : Var)
    (hs : ∀ y, s y = if SName.var y ∈ Γ.map Prod.snd then none else θ y) :
    ∀ y, dropVars s [x₀] y = if SName.var y ∈ ((n, SName.var x₀) :: Γ).map Prod.snd then none else θ y := by
  intro y
  by_cases hy : y = x₀
  · subst hy; simp [dropVars]
  · rw [show dropVars s [x₀] y = s y by simp [dropVars, hy], hs]
    exact ite_of_iff _ _ (by simp [hy])

theorem stack_cons_other {Γ : BStack} {s : Var → Option Val} (n m : SName) (hm : ∀ y, m ≠ SName.var y)
    (hs : ∀ y, s y = if SName.var y ∈ Γ.map Prod.snd then none else θ y) :
    ∀ y, s y = if SName.var y ∈ ((n, m) :: Γ).map Prod.snd then none else θ y := by
  intro y
  have : SName.var y ≠ m := fun h => hm y h.symm
  rw [hs]
  exact ite_of_iff _ _ (by simp [this])

theorem dropVars_clause_stack {Γ : BStack} {s : Var → Option Val} {bs₁ bs₂ : List (Var × LTy)}
    (hl : bs₁.length = bs₂.length)
    (hs : ∀ y, s y = if SName.var y ∈ Γ.map Prod.snd then none else θ y) :
    ∀ y, dropVars s (bs₂.map (·.1)) y =
      if SName.var y ∈ (clausePairs bs₁ bs₂ ++ Γ).map Prod.snd then none else θ y := by
  intro y
  have hmem : SName.var y ∈ (clausePairs bs₁ bs₂ ++ Γ).map Prod.snd ↔
      y ∈ bs₂.map (·.1) ∨ SName.var y ∈ Γ.map Prod.snd := by
    rw [List.map_append, List.mem_append, mem_clausePairs_snd hl]
    constructor
    · rintro ((⟨x, hx, he⟩ | ⟨a, -, he⟩) | h)
      · simp only [SName.var.injEq] at he; exact Or.inl (he ▸ hx)
      · cases he
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inl ⟨y, h, rfl⟩)
      · exact Or.inr h
  rw [ite_of_iff _ _ hmem]
  simp only [dropVars, hs]
  by_cases hy : y ∈ bs₂.map (·.1)
  · rw [if_pos hy, if_pos (Or.inl hy)]
  · rw [if_neg hy]
    by_cases hΓ : SName.var y ∈ Γ.map Prod.snd
    · rw [if_pos hΓ, if_pos (Or.inr hΓ)]
    · rw [if_neg hΓ, if_neg (by tauto)]

private theorem caInst_substP_aux (e : Expr) : ∀ (Γ : BStack) (e₀ : Expr) (s : Var → Option Val),
    CaInst Γ (fun _ => none) e e₀ →
    (∀ y, s y = if SName.var y ∈ Γ.map Prod.snd then none else θ y) →
    (∀ n ∈ Γ.map Prod.snd, ∀ y v, θ y = some v → n ∉ v.names) →
    RangeAvoids θ e₀.bvars (e₀.atomBinders.map Prod.fst) (e₀.regionBinders.map Prod.fst) →
    CaInst Γ θ e (e₀.substP s) := by
  induction e using Expr.rec (motive_2 := fun p => ∀ (Γ : BStack) (p₀ : Pat) (s : Var → Option Val),
      CaInstPat Γ (fun _ => none) p p₀ →
      (∀ y, s y = if SName.var y ∈ Γ.map Prod.snd then none else θ y) →
      (∀ n ∈ Γ.map Prod.snd, ∀ y v, θ y = some v → n ∉ v.names) →
      RangeAvoids θ p₀.bvars (p₀.atomBinders.map Prod.fst) (p₀.regionBinders.map Prod.fst) →
      CaInstPat Γ θ p (p₀.substP s))
    (motive_3 := fun ps => ∀ (Γ : BStack) (ps₀ : List Pat) (s : Var → Option Val),
      CaInstPats Γ (fun _ => none) ps ps₀ →
      (∀ y, s y = if SName.var y ∈ Γ.map Prod.snd then none else θ y) →
      (∀ n ∈ Γ.map Prod.snd, ∀ y v, θ y = some v → n ∉ v.names) →
      RangeAvoids θ (Pat.listBvars ps₀) ((Pat.listAtomBinders ps₀).map Prod.fst)
        ((Pat.listRegionBinders ps₀).map Prod.fst) →
      CaInstPats Γ θ ps (Pat.listSubstP s ps₀)) with
  | val v =>
    intro Γ e₀ s h hs hav _
    cases e₀ <;> simp only [CaInst] at h
    simp only [Expr.substP, CaInst]
    exact caVal_substV hs hav (caVal_none.1 h)
  | app f ls vs =>
    intro Γ e₀ s h hs hav _
    cases e₀ <;> simp only [CaInst] at h
    simp only [Expr.substP, CaInst]
    exact ⟨h.1, h.2.1, forall₂_map_right _ (fun _ _ hv => caVal_substV hs hav (caVal_none.1 hv)) h.2.2⟩
  | datacon K l vs =>
    intro Γ e₀ s h hs hav _
    cases e₀ <;> simp only [CaInst] at h
    simp only [Expr.substP, CaInst]
    exact ⟨h.1, h.2.1, forall₂_map_right _ (fun _ _ hv => caVal_substV hs hav (caVal_none.1 hv)) h.2.2⟩
  | letE x t a b iha ihb =>
    intro Γ e₀ s h hs hav hra
    cases e₀ with
    | letE x₀ t₀ a₀ b₀ =>
      simp only [CaInst] at h
      simp only [Expr.substP, CaInst]
      refine ⟨h.1, iha _ _ _ h.2.1 hs hav (hra.mono (fun _ hx => by simp [Expr.bvars, hx])
        (fun _ hx => by simp [Expr.atomBinders, hx]) (fun _ hx => by simp [Expr.regionBinders, hx])), ?_⟩
      refine ihb _ _ _ h.2.2 (dropVars_cons_stack _ x₀ hs) ?_
        (hra.mono (fun _ hx => by simp [Expr.bvars, hx]) (fun _ hx => by simp [Expr.atomBinders, hx])
          (fun _ hx => by simp [Expr.regionBinders, hx]))
      intro n hn y v hv
      rcases List.mem_cons.1 hn with rfl | hn
      · exact fun h' => (hra y v hv).1 x₀ (Val.var_mem_names.1 h') (by simp [Expr.bvars])
      · exact hav n hn y v hv
    | _ => simp only [CaInst] at h
  | letloc l le c ih =>
    intro Γ e₀ s h hs hav hra
    cases e₀ with
    | letloc l₀ le₀ c₀ =>
      simp only [CaInst] at h
      simp only [Expr.substP, CaInst]
      refine ⟨h.1, h.2.1, ih _ _ _ h.2.2 (stack_cons_other _ _ (fun _ h => by cases h) hs) ?_
        (hra.mono (fun _ hx => by simp [Expr.bvars, hx]) (fun _ hx => by simp [Expr.atomBinders, hx])
          (fun _ hx => by simp [Expr.regionBinders, hx]))⟩
      intro n hn y v hv
      rcases List.mem_cons.1 hn with rfl | hn
      · intro h'
        obtain ⟨l', hl', he⟩ := Val.atom_mem_names.1 h'
        exact (hra y v hv).2.1 l' hl' (by simp [Expr.atomBinders, he])
      · exact hav n hn y v hv
    | _ => simp only [CaInst] at h
  | letregion R τ c ih =>
    intro Γ e₀ s h hs hav hra
    cases e₀ with
    | letregion R₀ τ₀ c₀ =>
      simp only [CaInst] at h
      simp only [Expr.substP, CaInst]
      refine ⟨h.1, ih _ _ _ h.2 (stack_cons_other _ _ (fun _ h => by cases h) hs) ?_
        (hra.mono (fun _ hx => by simp [Expr.bvars, hx]) (fun _ hx => by simp [Expr.atomBinders, hx])
          (fun _ hx => by simp [Expr.regionBinders, hx]))⟩
      intro n hn y v hv
      rcases List.mem_cons.1 hn with rfl | hn
      · intro h'
        obtain ⟨l', hl', he⟩ := Val.region_mem_names.1 h'
        exact (hra y v hv).2.2 l' hl' (by simp [Expr.regionBinders, he])
      · exact hav n hn y v hv
    | _ => simp only [CaInst] at h
  | case v ps ih =>
    intro Γ e₀ s h hs hav hra
    cases e₀ with
    | case v₀ ps₀ =>
      simp only [CaInst] at h
      simp only [Expr.substP, CaInst]
      exact ⟨caVal_substV hs hav (caVal_none.1 h.1), ih _ _ _ h.2 hs hav
        (hra.mono (fun _ hx => by simpa [Expr.bvars] using hx)
          (fun _ hx => by simpa [Expr.atomBinders] using hx)
          (fun _ hx => by simpa [Expr.regionBinders] using hx))⟩
    | _ => simp only [CaInst] at h
  | mk K bs c ih =>
    rename_i Γ p₀ s h hs hav hra
    obtain ⟨K₀, bs₀, c₀⟩ := p₀
    simp only [CaInstPat] at h
    simp only [Pat.substP, CaInstPat]
    have hl := h.2.1.length_eq
    refine ⟨h.1, h.2.1, ih _ _ _ h.2.2 ?_ ?_ (hra.mono (fun _ hx => by simp [Pat.bvars, hx])
      (fun _ hx => by simp [Pat.atomBinders, hx]) (fun _ hx => by simp [Pat.regionBinders, hx]))⟩
    · exact dropVars_clause_stack hl hs
    · intro n hn y v hv
      rw [List.map_append] at hn
      rcases List.mem_append.1 hn with hn | hn
      · rcases (mem_clausePairs_snd hl).1 hn with ⟨x, hx, rfl⟩ | ⟨a, ha, rfl⟩
        · exact fun h' => (hra y v hv).1 x (Val.var_mem_names.1 h') (by simp [Pat.bvars, hx])
        · intro h'
          obtain ⟨l', hl', he⟩ := Val.atom_mem_names.1 h'
          refine (hra y v hv).2.1 l' hl' ?_
          simp only [Pat.atomBinders, List.map_append, List.map_map, List.mem_append, he]
          left; simpa [Function.comp_def] using ha
      · exact hav n hn y v hv
  | nil =>
    rename_i Γ ps₀ s h _ _ _
    cases ps₀ <;> simp only [CaInstPats] at h
    simp only [Pat.listSubstP, CaInstPats]
  | cons p ps ihp ihps =>
    rename_i Γ ps₀ s h hs hav hra
    cases ps₀ with
    | nil => simp only [CaInstPats] at h
    | cons p₀ ps₀ =>
      simp only [CaInstPats] at h
      simp only [Pat.listSubstP, CaInstPats]
      exact ⟨ihp _ _ _ h.1 hs hav (hra.mono (fun _ hx => by simp [Pat.listBvars, hx])
          (fun _ hx => by simp [Pat.listAtomBinders, hx]) (fun _ hx => by simp [Pat.listRegionBinders, hx])),
        ihps _ _ _ h.2 hs hav (hra.mono (fun _ hx => by simp [Pat.listBvars, hx])
          (fun _ hx => by simp [Pat.listAtomBinders, hx]) (fun _ hx => by simp [Pat.listRegionBinders, hx]))⟩

end substP

/-- The plain replacement into a term α-equivalent to `e` that has no clash is
a capture-avoiding instance of `e`. -/
theorem caInst_of_alpha {e e₀ : Expr} {xs : List Var} {vs : List Val} (hα : Alpha e e₀)
    (hnc : ¬ Clash vs e₀) : CaInst [] (vecSubst xs vs) e (e₀.substVec xs vs) := by
  have hra := rangeAvoids_of_noClash (xs := xs) hnc
  rw [Expr.substVec, Expr.substV_eq_substP e₀ _ (fun y v hv w hw hb => (hra y v hv).1 w hw hb)]
  exact caInst_substP_aux e [] e₀ _ hα (fun y => by simp) (fun n hn => by simp at hn) hra

/-- **Plain branch** (def:value-subst): without a clash, the plain replacement
`e[v⃗/x⃗]` is a capture-avoiding instance of `e`. -/
theorem caInst_plain {e : Expr} {xs : List Var} {vs : List Val} (hnc : ¬ Clash vs e) :
    CaInst [] (vecSubst xs vs) e (e.substVec xs vs) :=
  caInst_of_alpha (Alpha.refl e) hnc

/-- The same for one variable, D-Let-Val's `e[v/x]`. -/
theorem caInst_plain_subst1 {e : Expr} {x : Var} {v : Val} (hnc : ¬ Clash [v] e) :
    CaInst [] (vecSubst [x] [v]) e (e.subst1 x v) :=
  caInst_plain hnc

/-! ### Freshening is an α-equivalence -/

/-- The renaming in force, read on a name of any sort. -/
def Ren.name (ρ : Ren) : SName → SName
  | .atom a => .atom (ρ.atom a)
  | .region R => .region (ρ.region R)
  | .var x => .var (ρ.var x)

/-- The names of a supply. -/
def Supply.names (s : Supply) : List SName :=
  s.atoms.map SName.atom ++ s.regions.map SName.region ++ s.vars.map SName.var

theorem Supply.Rest.names_sub {s' s : Supply} (h : s'.Rest s) : ∀ n ∈ s'.names, n ∈ s.names := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  intro n hn
  simp only [Supply.names, List.mem_append, List.mem_map, ha, hb, hc] at hn ⊢
  rcases hn with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · exact Or.inl (Or.inl ⟨x, List.mem_of_mem_drop hx, rfl⟩)
  · exact Or.inl (Or.inr ⟨x, List.mem_of_mem_drop hx, rfl⟩)
  · exact Or.inr ⟨x, List.mem_of_mem_drop hx, rfl⟩

/-- The supply's names are pairwise distinct, sort by sort. -/
def Supply.Distinct (s : Supply) : Prop := s.atoms.Nodup ∧ s.regions.Nodup ∧ s.vars.Nodup

theorem Supply.Distinct.rest {s' s : Supply} (h : s'.Rest s) (hd : s.Distinct) : s'.Distinct := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  exact ⟨ha ▸ hd.1.sublist (List.drop_sublist _ _), hb ▸ hd.2.1.sublist (List.drop_sublist _ _),
    hc ▸ hd.2.2.sublist (List.drop_sublist _ _)⟩

/-- The renaming `ρ` in force is read by the stack `Γ` at every name of `N`: a
name goes to its image, which is either itself or a right-hand bound name. -/
def RenJ (N : SName → Prop) (ρ : Ren) (Γ : BStack) : Prop :=
  ∀ n, N n → AlphaName Γ n (ρ.name n) ∧ (ρ.name n = n ∨ ρ.name n ∈ Γ.map Prod.snd)

/-- The supply's names are outside `N` and not right-hand names of `Γ`. -/
def SupplyOff (N : SName → Prop) (Γ : BStack) (s : Supply) : Prop :=
  ∀ n ∈ s.names, ¬ N n ∧ n ∉ Γ.map Prod.snd

/-- The names of some locations, bare regions and variables are in `N`. -/
def NamesIn (N : SName → Prop) (ls : List Loc) (rs : List Region) (xs : List Var) : Prop :=
  (∀ l ∈ ls, N (.atom l.atom) ∧ N (.region l.pos.region)) ∧ (∀ R ∈ rs, N (.region R)) ∧
    (∀ x ∈ xs, N (.var x))

theorem NamesIn.mono {N : SName → Prop} {ls ls' : List Loc} {rs rs' : List Region} {xs xs' : List Var}
    (h : NamesIn N ls rs xs) (hl : ∀ l ∈ ls', l ∈ ls) (hr : ∀ R ∈ rs', R ∈ rs) (hx : ∀ x ∈ xs', x ∈ xs) :
    NamesIn N ls' rs' xs' :=
  ⟨fun l h' => h.1 l (hl l h'), fun R h' => h.2.1 R (hr R h'), fun x h' => h.2.2 x (hx x h')⟩

theorem RenJ.congr {N : SName → Prop} {ρ ρ' : Ren} {Γ : BStack} (hJ : RenJ N ρ Γ)
    (h : ∀ n, ρ'.name n = ρ.name n) : RenJ N ρ' Γ := fun n hn => by
  have := hJ n hn
  rwa [← h n] at this

/-- Pushing a binder pair whose right-hand name is fresh. -/
theorem RenJ.push {N : SName → Prop} {ρ ρ' : Ren} {Γ : BStack} (hJ : RenJ N ρ Γ) {b b' : SName}
    (hN : ¬ N b') (hΓ : b' ∉ Γ.map Prod.snd) (hρ : ∀ n, ρ'.name n = if n = b then b' else ρ.name n) :
    RenJ N ρ' ((b, b') :: Γ) := by
  intro n hn
  rw [hρ n]
  by_cases h : n = b
  · subst h
    simp only [if_true, AlphaName, List.map_cons, List.mem_cons, true_or, or_true, and_self]
  · rw [if_neg h]
    obtain ⟨h₁, h₂⟩ := hJ n hn
    have hne : b' ≠ ρ.name n := by
      rintro rfl
      rcases h₂ with h₂ | h₂
      · exact hN (by rw [h₂]; exact hn)
      · exact hΓ h₂
    simp only [AlphaName, List.map_cons, List.mem_cons]
    rw [if_neg (Ne.symm h)]
    exact ⟨⟨hne, h₁⟩, h₂.imp id Or.inr⟩

theorem SupplyOff.rest {N : SName → Prop} {Γ : BStack} {s s' : Supply} (h : SupplyOff N Γ s)
    (hr : s'.Rest s) : SupplyOff N Γ s' := fun n hn => h n (hr.names_sub n hn)

theorem SupplyOff.push {N : SName → Prop} {Γ : BStack} {s s' : Supply} (h : SupplyOff N Γ s)
    (hr : s'.Rest s) {b b' : SName} (hb : b' ∉ s'.names) : SupplyOff N ((b, b') :: Γ) s' := by
  intro n hn
  refine ⟨(h n (hr.names_sub n hn)).1, ?_⟩
  simp only [List.map_cons, List.mem_cons, not_or]
  exact ⟨fun he => hb (he ▸ hn), (h n (hr.names_sub n hn)).2⟩

theorem RenJ.loc {N : SName → Prop} {ρ : Ren} {Γ : BStack} (hJ : RenJ N ρ Γ) {l : Loc}
    (hl : N (.atom l.atom) ∧ N (.region l.pos.region)) : AlphaLoc Γ l (ρ.loc l) :=
  ⟨(hJ _ hl.1).1, (hJ _ hl.2).1, rfl⟩

theorem RenJ.val {N : SName → Prop} {ρ : Ren} {Γ : BStack} (hJ : RenJ N ρ Γ) {v : Val}
    (hl : ∀ l ∈ v.locs, N (.atom l.atom) ∧ N (.region l.pos.region)) (hx : ∀ x ∈ v.vars, N (.var x)) :
    AlphaVal Γ v (ρ.val v) := by
  cases v with
  | var x => exact (hJ _ (hx x (by simp [Val.vars]))).1
  | locval l => exact hJ.loc (hl l (by simp [Val.locs]))

theorem RenJ.locExpr {N : SName → Prop} {ρ : Ren} {Γ : BStack} (hJ : RenJ N ρ Γ) {le : LocExpr}
    (hl : ∀ l ∈ le.locs, N (.atom l.atom) ∧ N (.region l.pos.region)) (hr : ∀ R ∈ le.bareRegions, N (.region R)) :
    AlphaLE Γ le (ρ.locExpr le) := by
  cases le with
  | start R τ => exact ⟨(hJ _ (hr R (by simp [LocExpr.bareRegions]))).1, rfl⟩
  | advTags l K => exact ⟨hJ.loc (hl l (by simp [LocExpr.locs])), rfl⟩
  | after t => exact ⟨rfl, hJ.loc (hl t.loc (by simp [LocExpr.locs]))⟩
  | advField l K j t =>
    exact ⟨hJ.loc (hl l (by simp [LocExpr.locs])), rfl, rfl, rfl, hJ.loc (hl t.loc (by simp [LocExpr.locs]))⟩

theorem forall₂_map_of {α β : Type} {R : α → β → Prop} (f : α → β) :
    ∀ {l : List α}, (∀ a ∈ l, R a (f a)) → List.Forall₂ R l (l.map f)
  | [], _ => .nil
  | a :: l, h => .cons (h a List.mem_cons_self) (forall₂_map_of f fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem Ren.name_update_var (ρ : Ren) (x x' : Var) (n : SName) :
    ({ ρ with var := Function.update ρ.var x x' } : Ren).name n =
      if n = .var x then .var x' else ρ.name n := by
  cases n with
  | var y =>
    by_cases h : y = x
    · subst h; simp [Ren.name]
    · simp [Ren.name, h, Function.update_of_ne h]
  | atom a => simp [Ren.name]
  | region R => simp [Ren.name]

theorem Ren.name_update_atom (ρ : Ren) (a a' : Atom) (n : SName) :
    ({ ρ with atom := Function.update ρ.atom a a' } : Ren).name n =
      if n = .atom a then .atom a' else ρ.name n := by
  cases n with
  | atom b =>
    by_cases h : b = a
    · subst h; simp [Ren.name]
    · simp [Ren.name, h, Function.update_of_ne h]
  | var y => simp [Ren.name]
  | region R => simp [Ren.name]

theorem Ren.name_update_region (ρ : Ren) (R R' : Region) (n : SName) :
    ({ ρ with region := Function.update ρ.region R R' } : Ren).name n =
      if n = .region R then .region R' else ρ.name n := by
  cases n with
  | region Q =>
    by_cases h : Q = R
    · subst h; simp [Ren.name]
    · simp [Ren.name, h, Function.update_of_ne h]
  | var y => simp [Ren.name]
  | atom a => simp [Ren.name]

theorem Ren.clause_nil_name (ρ : Ren) (n : SName) : (ρ.clause [] []).name n = ρ.name n := by
  cases n <;> simp [Ren.name, Ren.clause]

theorem Ren.clause_cons_name (ρ : Ren) (b : Var × LTy) (bs : List (Var × LTy)) (x' : Var) (a' : Atom)
    (ns : List (Var × Atom)) (n : SName) :
    (ρ.clause (b :: bs) ((x', a') :: ns)).name n =
      if n = .var b.1 then .var x' else if n = .atom b.2.loc.atom then .atom a' else (ρ.clause bs ns).name n := by
  cases n with
  | var y =>
    by_cases h : b.1 = y
    · subst h; simp [Ren.name, Ren.clause, List.find?_cons]
    · have h' : y ≠ b.1 := Ne.symm h
      simp [Ren.name, Ren.clause, List.find?_cons, h, h']
  | atom a =>
    by_cases h : b.2.loc.atom = a
    · subst h; simp [Ren.name, Ren.clause, List.find?_cons]
    · have h' : a ≠ b.2.loc.atom := Ne.symm h
      simp [Ren.name, Ren.clause, List.find?_cons, h, h']
  | region R => simp [Ren.name, Ren.clause]

theorem Ren.clauseBinders_cons (ρ : Ren) (b : Var × LTy) (bs : List (Var × LTy)) (x' : Var) (a' : Atom)
    (ns : List (Var × Atom)) :
    ρ.clauseBinders (b :: bs) ((x', a') :: ns) =
      (x', (⟨b.2.ty, ⟨a', (ρ.loc b.2.loc).pos⟩⟩ : LTy)) :: ρ.clauseBinders bs ns := rfl

theorem Ren.clauseBinders_length (ρ : Ren) {bs : List (Var × LTy)} {ns : List (Var × Atom)}
    (hl : ns.length = bs.length) : (ρ.clauseBinders bs ns).length = bs.length := by
  simp [Ren.clauseBinders, hl]

theorem Ren.clauseBinders_rights (ρ : Ren) : ∀ {bs : List (Var × LTy)} {ns : List (Var × Atom)},
    ns.length = bs.length → ∀ {n : SName},
      n ∈ (clausePairs bs (ρ.clauseBinders bs ns)).map Prod.snd ↔
        (∃ x ∈ ns.map Prod.fst, n = .var x) ∨ (∃ a ∈ ns.map Prod.snd, n = .atom a)
  | [], [], _, n => by simp [clausePairs, Ren.clauseBinders]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: bs, (x', a') :: ns, h, n => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [Ren.clauseBinders_cons, clausePairs]
    simp only [List.map_cons, List.mem_cons, Ren.clauseBinders_rights ρ h]
    aesop

/-- The renaming in force in a clause's branch is read by the binding group's
pairs on top of the clause's stack. -/
theorem RenJ.clause {N : SName → Prop} {ρ : Ren} {Γ : BStack} (hJ : RenJ N ρ Γ) :
    ∀ (bs : List (Var × LTy)) (ns : List (Var × Atom)), ns.length = bs.length →
      (ns.map Prod.fst).Nodup → (ns.map Prod.snd).Nodup →
      (∀ x ∈ ns.map Prod.fst, ¬ N (.var x) ∧ SName.var x ∉ Γ.map Prod.snd) →
      (∀ a ∈ ns.map Prod.snd, ¬ N (.atom a) ∧ SName.atom a ∉ Γ.map Prod.snd) →
      RenJ N (ρ.clause bs ns) (clausePairs bs (ρ.clauseBinders bs ns) ++ Γ)
  | [], [], _, _, _, _, _ => hJ.congr (Ren.clause_nil_name ρ)
  | [], _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h
  | b :: bs, (x', a') :: ns, h, hnx, hna, hfx, hfa => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.map_cons, List.nodup_cons] at hnx hna
    have ih := RenJ.clause hJ bs ns h hnx.2 hna.2 (fun x hx => hfx x (List.mem_cons_of_mem _ hx))
      (fun a ha => hfa a (List.mem_cons_of_mem _ ha))
    have hfx' := hfx x' List.mem_cons_self
    have hfa' := hfa a' List.mem_cons_self
    let ρa : Ren := { ρ.clause bs ns with atom := Function.update (ρ.clause bs ns).atom b.2.loc.atom a' }
    have hρa : ∀ n, ρa.name n = if n = .atom b.2.loc.atom then .atom a' else (ρ.clause bs ns).name n :=
      Ren.name_update_atom _ _ _
    have hJa : RenJ N ρa ((.atom b.2.loc.atom, .atom a') :: (clausePairs bs (ρ.clauseBinders bs ns) ++ Γ)) := by
      refine ih.push hfa'.1 ?_ hρa
      intro hm
      rw [List.map_append, List.mem_append] at hm
      rcases hm with hm | hm
      · rcases (Ren.clauseBinders_rights ρ h).1 hm with ⟨x, -, he⟩ | ⟨a, ha, he⟩
        · cases he
        · simp only [SName.atom.injEq] at he; exact hna.1 (he ▸ ha)
      · exact hfa'.2 hm
    rw [Ren.clauseBinders_cons, clausePairs, List.cons_append, List.cons_append]
    refine hJa.push hfx'.1 ?_ (fun n => ?_)
    · intro hm
      simp only [List.map_cons, List.mem_cons, List.map_append, List.mem_append] at hm
      rcases hm with he | hm | hm
      · cases he
      · rcases (Ren.clauseBinders_rights ρ h).1 hm with ⟨x, hx, he⟩ | ⟨a, -, he⟩
        · simp only [SName.var.injEq] at he; exact hnx.1 (he ▸ hx)
        · cases he
      · exact hfx'.2 hm
    · rw [Ren.clause_cons_name, hρa]

/-- The binders of a freshened clause stand at the renamed annotation positions. -/
theorem RenJ.clauseBinders {N : SName → Prop} {ρ : Ren} {Γ : BStack} (hJ : RenJ N ρ Γ) :
    ∀ (bs : List (Var × LTy)) (ns : List (Var × Atom)), ns.length = bs.length →
      (∀ b ∈ bs, N (.region b.2.loc.pos.region)) →
      List.Forall₂ (AlphaBinder Γ) bs (ρ.clauseBinders bs ns)
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: bs, (x', a') :: ns, h, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [Ren.clauseBinders_cons]
    exact .cons ⟨rfl, (hJ _ (hb b List.mem_cons_self)).1, rfl⟩
      (RenJ.clauseBinders hJ bs ns h fun b' hb' => hb b' (List.mem_cons_of_mem _ hb'))

private theorem freshen_alpha_aux (N : SName → Prop) (e : Expr) : ∀ (ρ : Ren) (Γ : BStack) (s rest : Supply)
    (e₀ : Expr), freshenE ρ s e = some (e₀, rest) → RenJ N ρ Γ → s.Distinct → SupplyOff N Γ s →
      NamesIn N e.locs e.bareRegions e.allVars → CaInst Γ (fun _ => none) e e₀ := by
  induction e using Expr.rec (motive_2 := fun p => ∀ (ρ : Ren) (Γ : BStack) (s rest : Supply) (p₀ : Pat),
      freshenPat ρ s p = some (p₀, rest) → RenJ N ρ Γ → s.Distinct → SupplyOff N Γ s →
      NamesIn N p.locs p.bareRegions p.allVars → CaInstPat Γ (fun _ => none) p p₀)
    (motive_3 := fun ps => ∀ (ρ : Ren) (Γ : BStack) (s rest : Supply) (ps₀ : List Pat),
      freshenPats ρ s ps = some (ps₀, rest) → RenJ N ρ Γ → s.Distinct → SupplyOff N Γ s →
      NamesIn N (Pat.listLocs ps) (Pat.listBareRegions ps) (Pat.listAllVars ps) →
      CaInstPats Γ (fun _ => none) ps ps₀) with
  | val v =>
    intro ρ Γ s rest e₀ hfr hJ _ _ hin
    obtain ⟨rfl, -⟩ := freshenE_val hfr
    simp only [CaInst]
    exact caVal_none.2 (hJ.val (fun l hl => hin.1 l hl) (fun x hx => hin.2.2 x hx))
  | app f ls vs =>
    intro ρ Γ s rest e₀ hfr hJ _ _ hin
    obtain ⟨rfl, -⟩ := freshenE_app hfr
    simp only [CaInst]
    refine ⟨trivial, forall₂_map_of _ fun l hl => hJ.loc (hin.1 l (by simp [Expr.locs, hl])),
      forall₂_map_of _ fun v hv => caVal_none.2 (hJ.val (fun l hl => hin.1 l ?_) (fun x hx => hin.2.2 x ?_))⟩
    · simp only [Expr.locs, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨v, hv, hl⟩
    · simp only [Expr.allVars, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨v, hv, hx⟩
  | datacon K l vs =>
    intro ρ Γ s rest e₀ hfr hJ _ _ hin
    obtain ⟨rfl, -⟩ := freshenE_datacon hfr
    simp only [CaInst]
    refine ⟨trivial, hJ.loc (hin.1 l (by simp [Expr.locs])),
      forall₂_map_of _ fun v hv => caVal_none.2 (hJ.val (fun l hl => hin.1 l ?_) (fun x hx => hin.2.2 x ?_))⟩
    · simp only [Expr.locs, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨v, hv, hl⟩
    · simp only [Expr.allVars, List.mem_flatMap]; exact ⟨v, hv, hx⟩
  | letE x t a b iha ihb =>
    intro ρ Γ s rest e₀ hfr hJ hd hoff hin
    obtain ⟨x', s₁, a₀, s₂, b₀, h₁, h₂, h₃, rfl⟩ := freshenE_letE hfr
    obtain ⟨hv₁, -, -⟩ := Supply.takeVar_eq h₁
    have r₁ : s₁.Rest s := .of_takeVar h₁
    have r₂ : s₂.Rest s₁ := freshenE_rest _ _ _ _ _ h₂
    have hx'N : SName.var x' ∈ s.names := by simp [Supply.names, hv₁]
    have hx'₂ : SName.var x' ∉ s₂.names := by
      intro hm
      simp only [Supply.names, List.mem_append, List.mem_map, SName.var.injEq, reduceCtorEq, and_false,
        exists_false, false_or] at hm
      obtain ⟨y, hy, rfl⟩ := hm
      have hnd := hd.2.2; rw [hv₁] at hnd
      exact (List.nodup_cons.1 hnd).1 (r₂.vars_sub hy)
    simp only [CaInst]
    refine ⟨⟨rfl, hJ.loc (hin.1 t.loc (by simp [Expr.locs]))⟩,
      iha ρ Γ s₁ s₂ a₀ h₂ hJ (hd.rest r₁) (hoff.rest r₁)
        (hin.mono (fun _ h => by simp [Expr.locs, h]) (fun _ h => by simp [Expr.bareRegions, h])
          (fun _ h => by simp [Expr.allVars, h])),
      ihb _ _ s₂ rest b₀ h₃ (hJ.push (hoff _ hx'N).1 (hoff _ hx'N).2 (Ren.name_update_var ρ x x'))
        (hd.rest (r₂.trans r₁)) (hoff.push (r₂.trans r₁) hx'₂)
        (hin.mono (fun _ h => by simp [Expr.locs, h]) (fun _ h => by simp [Expr.bareRegions, h])
          (fun _ h => by simp [Expr.allVars, h]))⟩
  | letloc l le c ih =>
    intro ρ Γ s rest e₀ hfr hJ hd hoff hin
    obtain ⟨a', s₁, c₀, h₁, h₂, rfl⟩ := freshenE_letloc hfr
    obtain ⟨ha₁, -, -⟩ := Supply.takeAtom_eq h₁
    have r₁ : s₁.Rest s := .of_takeAtom h₁
    have ha'N : SName.atom a' ∈ s.names := by simp [Supply.names, ha₁]
    have ha'₁ : SName.atom a' ∉ s₁.names := by
      intro hm
      simp only [Supply.names, List.mem_append, List.mem_map, SName.atom.injEq, reduceCtorEq, and_false,
        exists_false, or_false] at hm
      obtain ⟨y, hy, rfl⟩ := hm
      have hnd := hd.1; rw [ha₁] at hnd
      exact (List.nodup_cons.1 hnd).1 hy
    simp only [CaInst]
    exact ⟨(hJ.loc (hin.1 l (by simp [Expr.locs]))).2,
      hJ.locExpr (fun l' hl' => hin.1 l' (by simp [Expr.locs, hl']))
        (fun R hR => hin.2.1 R (by simp [Expr.bareRegions, hR])),
      ih _ _ s₁ rest c₀ h₂ (hJ.push (hoff _ ha'N).1 (hoff _ ha'N).2 (Ren.name_update_atom ρ l.atom a'))
        (hd.rest r₁) (hoff.push r₁ ha'₁)
        (hin.mono (fun _ h => by simp [Expr.locs, h]) (fun _ h => by simp [Expr.bareRegions, h])
          (fun _ h => by simpa [Expr.allVars] using h))⟩
  | letregion R τ c ih =>
    intro ρ Γ s rest e₀ hfr hJ hd hoff hin
    obtain ⟨R', s₁, c₀, h₁, h₂, rfl⟩ := freshenE_letregion hfr
    obtain ⟨hr₁, -, -⟩ := Supply.takeRegion_eq h₁
    have r₁ : s₁.Rest s := .of_takeRegion h₁
    have hR'N : SName.region R' ∈ s.names := by simp [Supply.names, hr₁]
    have hR'₁ : SName.region R' ∉ s₁.names := by
      intro hm
      simp only [Supply.names, List.mem_append, List.mem_map, SName.region.injEq, reduceCtorEq, and_false,
        exists_false, or_false, false_or] at hm
      obtain ⟨y, hy, rfl⟩ := hm
      have hnd := hd.2.1; rw [hr₁] at hnd
      exact (List.nodup_cons.1 hnd).1 hy
    simp only [CaInst]
    exact ⟨trivial, ih _ _ s₁ rest c₀ h₂
      (hJ.push (hoff _ hR'N).1 (hoff _ hR'N).2 (Ren.name_update_region ρ R R'))
      (hd.rest r₁) (hoff.push r₁ hR'₁)
      (hin.mono (fun _ h => by simpa [Expr.locs] using h) (fun _ h => by simp [Expr.bareRegions, h])
        (fun _ h => by simpa [Expr.allVars] using h))⟩
  | case v ps ih =>
    intro ρ Γ s rest e₀ hfr hJ hd hoff hin
    obtain ⟨ps₀, h₁, rfl⟩ := freshenE_case hfr
    simp only [CaInst]
    exact ⟨caVal_none.2 (hJ.val (fun l hl => hin.1 l (by simp [Expr.locs, hl]))
        (fun x hx => hin.2.2 x (by simp [Expr.allVars, hx]))),
      ih ρ Γ s rest ps₀ h₁ hJ hd hoff
        (hin.mono (fun _ h => by simp [Expr.locs, h]) (fun _ h => by simpa [Expr.bareRegions] using h)
          (fun _ h => by simp [Expr.allVars, h]))⟩
  | mk K bs c ih =>
    rename_i ρ Γ s rest p₀ hfr hJ hd hoff hin
    obtain ⟨ns, s₁, c₀, h₁, h₂, rfl⟩ := freshenPat_mk hfr
    obtain ⟨hl, hv₁, ha₁, -⟩ := Supply.takeBinders_eq h₁
    have r₁ : s₁.Rest s := .of_takeBinders h₁
    have hndv := hd.2.2; rw [hv₁] at hndv
    have hnda := hd.1; rw [ha₁] at hnda
    have hfx : ∀ x ∈ ns.map Prod.fst, ¬ N (.var x) ∧ SName.var x ∉ Γ.map Prod.snd := fun x hx =>
      hoff _ (by
        simp only [Supply.names, hv₁, List.mem_append, List.mem_map]
        exact Or.inr ⟨x, Or.inl (List.mem_map.1 hx), rfl⟩)
    have hfa : ∀ a ∈ ns.map Prod.snd, ¬ N (.atom a) ∧ SName.atom a ∉ Γ.map Prod.snd := fun a ha =>
      hoff _ (by
        simp only [Supply.names, ha₁, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨a, Or.inl (List.mem_map.1 ha), rfl⟩))
    simp only [CaInstPat]
    refine ⟨trivial, hJ.clauseBinders bs ns hl fun b hb => (hin.1 b.2.loc (by
        simp only [Pat.locs, List.mem_append, List.mem_map]; exact Or.inl ⟨b, hb, rfl⟩)).2, ?_⟩
    refine ih _ _ s₁ rest c₀ h₂ (hJ.clause bs ns hl (List.nodup_append.1 hndv).1
      (List.nodup_append.1 hnda).1 hfx hfa) (hd.rest r₁) ?_
      (hin.mono (fun _ h => by simp [Pat.locs, h]) (fun _ h => by simpa [Pat.bareRegions] using h)
        (fun _ h => by simp [Pat.allVars, h]))
    intro n hn
    refine ⟨(hoff n (r₁.names_sub n hn)).1, ?_⟩
    rw [List.map_append, List.mem_append, not_or, Ren.clauseBinders_rights ρ hl]
    refine ⟨?_, (hoff n (r₁.names_sub n hn)).2⟩
    rintro (⟨x, hx, rfl⟩ | ⟨a, ha, rfl⟩)
    · simp only [Supply.names, List.mem_append, List.mem_map, SName.var.injEq, reduceCtorEq, and_false,
        exists_false, false_or] at hn
      obtain ⟨y, hy, rfl⟩ := hn
      exact (List.nodup_append.1 hndv).2.2 _ hx _ hy rfl
    · simp only [Supply.names, List.mem_append, List.mem_map, SName.atom.injEq, reduceCtorEq, and_false,
        exists_false, or_false] at hn
      obtain ⟨y, hy, rfl⟩ := hn
      exact (List.nodup_append.1 hnda).2.2 _ ha _ hy rfl
  | nil =>
    rename_i ρ Γ s rest ps₀ hfr _ _ _ _
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at hfr
    obtain ⟨rfl, -⟩ := hfr
    simp only [CaInstPats]
  | cons p ps ihp ihps =>
    rename_i ρ Γ s rest ps₀ hfr hJ hd hoff hin
    obtain ⟨p₀, s₁, ps₁, h₁, h₂, rfl⟩ := freshenPats_cons' hfr
    have r₁ : s₁.Rest s := freshenPat_rest h₁
    simp only [CaInstPats]
    exact ⟨ihp ρ Γ s s₁ p₀ h₁ hJ hd hoff
        (hin.mono (fun _ h => by simp [Pat.listLocs, h]) (fun _ h => by simp [Pat.listBareRegions, h])
          (fun _ h => by simp [Pat.listAllVars, h])),
      ihps ρ Γ s₁ rest ps₁ h₂ hJ (hd.rest r₁) (hoff.rest r₁)
        (hin.mono (fun _ h => by simp [Pat.listLocs, h]) (fun _ h => by simp [Pat.listBareRegions, h])
          (fun _ h => by simp [Pat.listAllVars, h]))⟩

/-- **Freshening is an α-equivalence**: freshening a term with a supply of
pairwise-distinct names (of each sort) that occur nowhere in the term gives an
α-equivalent term. Every bound occurrence is still bound by the (renamed)
binder that bound it, and every free occurrence is unchanged and stays free. -/
theorem freshenE_alpha {s rest : Supply} {e e₀ : Expr} (hfr : freshenE Ren.id s e = some (e₀, rest))
    (hnd : s.atoms.Nodup ∧ s.regions.Nodup ∧ s.vars.Nodup)
    (ha : ∀ a ∈ s.atoms, a ∉ e.atoms) (hr : ∀ R ∈ s.regions, R ∉ e.regions)
    (hv : ∀ x ∈ s.vars, x ∉ e.allVars) : Alpha e e₀ := by
  refine freshen_alpha_aux (· ∈ e.names) e Ren.id [] s rest e₀ hfr ?_ hnd ?_ ?_
  · intro n _
    cases n <;> exact ⟨rfl, Or.inl rfl⟩
  · intro n hn
    refine ⟨fun hm => ?_, by simp⟩
    simp only [Supply.names, List.mem_append, List.mem_map] at hn
    simp only [Expr.names, List.mem_append, List.mem_map] at hm
    rcases hn with (⟨a, h, rfl⟩ | ⟨R, h, rfl⟩) | ⟨x, h, rfl⟩ <;>
      rcases hm with (⟨b, hb, he⟩ | ⟨b, hb, he⟩) | ⟨b, hb, he⟩ <;> cases he
    · exact ha _ h hb
    · exact hr _ h hb
    · exact hv _ h hb
  · refine ⟨fun l hl => ⟨?_, ?_⟩, fun R hR => ?_, fun x hx => ?_⟩
    · simp only [Expr.names, Expr.atoms, locAtoms, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨l.atom, ⟨l, hl, rfl⟩, rfl⟩)
    · simp only [Expr.names, Expr.regions, locRegions, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨l.pos.region, Or.inl ⟨l, hl, rfl⟩, rfl⟩)
    · simp only [Expr.names, Expr.regions, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨R, Or.inr hR, rfl⟩)
    · simp only [Expr.names, List.mem_append, List.mem_map]
      exact Or.inr ⟨x, hx, rfl⟩

/-- Every binder name of a freshened term is a name of the supply. -/
theorem freshenE_binders_supply {ρ : Ren} {s rest : Supply} {e e₀ : Expr}
    (hfr : freshenE ρ s e = some (e₀, rest)) :
    (∀ x ∈ e₀.bvars, x ∈ s.vars) ∧ (∀ a ∈ e₀.atomBinders.map Prod.fst, a ∈ s.atoms) ∧
      (∀ R ∈ e₀.regionBinders.map Prod.fst, R ∈ s.regions) := by
  refine ⟨freshenE_bvars e ρ s rest e₀ hfr, fun a ha => ?_, (freshenE_rb e ρ s hfr).1⟩
  rw [freshenE_atomBinders e ρ s rest e₀ hfr]
  exact List.mem_append_left _ ha

/-- Freshen's variable binders are the supply variables it consumes, in order. -/
theorem freshenE_vars_supply : ∀ (e : Expr) (ρ : Ren) (s s' : Supply) (e' : Expr),
    freshenE ρ s e = some (e', s') → s.vars = e'.bvars ++ s'.vars := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ (ρ : Ren) (s s' : Supply) (e' : Expr),
      freshenE ρ s p.body = some (e', s') → s.vars = e'.bvars ++ s'.vars)
    (motive_3 := fun ps => ∀ (ρ : Ren) (s s' : Supply) (ps' : List Pat),
      freshenPats ρ s ps = some (ps', s') → s.vars = Pat.listBvars ps' ++ s'.vars) with
  | val v => intro ρ s s' e' h; obtain ⟨rfl, rfl⟩ := freshenE_val h; simp [Expr.bvars]
  | app f ls vs => intro ρ s s' e' h; obtain ⟨rfl, rfl⟩ := freshenE_app h; simp [Expr.bvars]
  | datacon K l vs => intro ρ s s' e' h; obtain ⟨rfl, rfl⟩ := freshenE_datacon h; simp [Expr.bvars]
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro ρ s s' e' h
    obtain ⟨x', s₁, e₁', s₂, e₂', h₁, h₂, h₃, rfl⟩ := freshenE_letE h
    obtain ⟨hv, -, -⟩ := Supply.takeVar_eq h₁
    simp only [Expr.bvars, List.cons_append, List.append_assoc]
    rw [hv, ih₁ _ _ _ _ h₂, ih₂ _ _ _ _ h₃]
  | letloc l le e ih =>
    intro ρ s s' e' h
    obtain ⟨a', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letloc h
    obtain ⟨-, -, hv⟩ := Supply.takeAtom_eq h₁
    simp only [Expr.bvars]
    rw [← hv, ih _ _ _ _ h₂]
  | letregion R τ e ih =>
    intro ρ s s' e' h
    obtain ⟨R', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letregion h
    obtain ⟨-, -, hv⟩ := Supply.takeRegion_eq h₁
    simp only [Expr.bvars]
    rw [← hv, ih _ _ _ _ h₂]
  | case v ps ih =>
    intro ρ s s' e' h
    obtain ⟨ps', h₁, rfl⟩ := freshenE_case h
    exact ih _ _ _ _ h₁
  | mk K bs e ih => rename_i ρ s s' e' h; exact ih ρ s s' e' h
  | nil =>
    rename_i ρ s s' ps' h
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [Pat.listBvars]
  | cons p ps ihp ihps =>
    rename_i ρ s s' ps' h
    obtain ⟨K, bs, e⟩ := p
    obtain ⟨names, s₁, e', s₂, ps₁, h₁, h₂, h₃, rfl⟩ := freshenPats_cons h
    obtain ⟨hl, hv, -, -⟩ := Supply.takeBinders_eq h₁
    simp only [Pat.listBvars, Pat.bvars, List.append_assoc]
    rw [hv, ihp _ _ _ _ h₂, ihps _ _ _ _ h₃, clauseBinders_fst hl]

/-- A freshened term's binder names, of each sort, are pairwise distinct when
the supply's are. -/
theorem freshenE_binders_nodup {ρ : Ren} {s rest : Supply} {e e₀ : Expr}
    (hfr : freshenE ρ s e = some (e₀, rest)) (hnd : s.atoms.Nodup ∧ s.regions.Nodup ∧ s.vars.Nodup) :
    e₀.bvars.Nodup ∧ (e₀.atomBinders.map Prod.fst).Nodup ∧ (e₀.regionBinders.map Prod.fst).Nodup := by
  obtain ⟨ha, hr, hv⟩ := hnd
  rw [freshenE_vars_supply e ρ s rest e₀ hfr] at hv
  rw [freshenE_atomBinders e ρ s rest e₀ hfr] at ha
  rw [freshenE_regionBinders_supply e ρ s rest e₀ hfr] at hr
  exact ⟨(List.nodup_append.1 hv).1, (List.nodup_append.1 ha).1, (List.nodup_append.1 hr).1⟩

/-- **Freshening branch** (def:value-subst): the plain replacement into the
freshened term is a capture-avoiding instance of the term, when the freshened
term has no clash. -/
theorem caInst_freshen {s rest : Supply} {e e₀ : Expr} {xs : List Var} {vs : List Val}
    (hfr : freshenE Ren.id s e = some (e₀, rest)) (hnd : s.atoms.Nodup ∧ s.regions.Nodup ∧ s.vars.Nodup)
    (ha : ∀ a ∈ s.atoms, a ∉ e.atoms) (hr : ∀ R ∈ s.regions, R ∉ e.regions)
    (hv : ∀ x ∈ s.vars, x ∉ e.allVars) (hnc : ¬ Clash vs e₀) :
    CaInst [] (vecSubst xs vs) e (e₀.substVec xs vs) :=
  caInst_of_alpha (freshenE_alpha hfr hnd ha hr hv) hnc

/-! ### Binder pairs of an instance -/

/-- A name is a binder of the term given by its binder lists. -/
def InBinders (xs : List Var) (as : List Atom) (rs : List Region) : SName → Prop
  | .var x => x ∈ xs
  | .atom a => a ∈ as
  | .region R => R ∈ rs

theorem InBinders.mono {xs xs' : List Var} {as as' : List Atom} {rs rs' : List Region} {n : SName}
    (h : InBinders xs as rs n) (hx : ∀ x ∈ xs, x ∈ xs') (ha : ∀ a ∈ as, a ∈ as') (hr : ∀ R ∈ rs, R ∈ rs') :
    InBinders xs' as' rs' n := by
  cases n with
  | var x => exact hx x h
  | atom a => exact ha a h
  | region R => exact hr R h

theorem clausePairs_snd_inBinders : ∀ {bs₁ bs₂ : List (Var × LTy)} {p : SName × SName},
    p ∈ clausePairs bs₁ bs₂ → InBinders (bs₂.map (·.1)) (bs₂.map (·.2.loc.atom)) [] p.2
  | [], _, _, h => by simp [clausePairs] at h
  | _ :: _, [], _, h => by simp [clausePairs] at h
  | b₁ :: bs₁, b₂ :: bs₂, p, h => by
    simp only [clausePairs, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · simp [InBinders]
    · simp [InBinders]
    · exact (clausePairs_snd_inBinders h).mono (fun x hx => List.mem_cons_of_mem _ hx)
        (fun a ha => List.mem_cons_of_mem _ ha) (fun R hR => hR)

/-- The right component of every binder pair is a binder of the right term. -/
theorem binderZip_snd (e : Expr) : ∀ (e' : Expr), ∀ p ∈ e.binderZip e',
    InBinders e'.bvars (e'.atomBinders.map Prod.fst) (e'.regionBinders.map Prod.fst) p.2 := by
  induction e using Expr.rec (motive_2 := fun p => ∀ (p' : Pat), ∀ q ∈ p.binderZip p',
      InBinders p'.bvars (p'.atomBinders.map Prod.fst) (p'.regionBinders.map Prod.fst) q.2)
    (motive_3 := fun ps => ∀ (ps' : List Pat), ∀ q ∈ Pat.listBinderZip ps ps',
      InBinders (Pat.listBvars ps') ((Pat.listAtomBinders ps').map Prod.fst)
        ((Pat.listRegionBinders ps').map Prod.fst) q.2) with
  | val v => intro e' p hp; cases e' <;> simp [Expr.binderZip] at hp
  | app f ls vs => intro e' p hp; cases e' <;> simp [Expr.binderZip] at hp
  | datacon K l vs => intro e' p hp; cases e' <;> simp [Expr.binderZip] at hp
  | letE x t a b iha ihb =>
    intro e' p hp
    cases e' with
    | letE x' t' a' b' =>
      simp only [Expr.binderZip, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp | hp
      · simp [InBinders, Expr.bvars]
      · exact (iha a' p hp).mono (fun _ h => by simp [Expr.bvars, h])
          (fun _ h => by simp [Expr.atomBinders, h]) (fun _ h => by simp [Expr.regionBinders, h])
      · exact (ihb b' p hp).mono (fun _ h => by simp [Expr.bvars, h])
          (fun _ h => by simp [Expr.atomBinders, h]) (fun _ h => by simp [Expr.regionBinders, h])
    | _ => simp [Expr.binderZip] at hp
  | letloc l le c ih =>
    intro e' p hp
    cases e' with
    | letloc l' le' c' =>
      simp only [Expr.binderZip, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp [InBinders, Expr.atomBinders]
      · exact (ih c' p hp).mono (fun _ h => by simpa [Expr.bvars] using h)
          (fun _ h => by simp [Expr.atomBinders, h]) (fun _ h => by simpa [Expr.regionBinders] using h)
    | _ => simp [Expr.binderZip] at hp
  | letregion R τ c ih =>
    intro e' p hp
    cases e' with
    | letregion R' τ' c' =>
      simp only [Expr.binderZip, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp [InBinders, Expr.regionBinders]
      · exact (ih c' p hp).mono (fun _ h => by simpa [Expr.bvars] using h)
          (fun _ h => by simpa [Expr.atomBinders] using h) (fun _ h => by simp [Expr.regionBinders, h])
    | _ => simp [Expr.binderZip] at hp
  | case v ps ih =>
    intro e' p hp
    cases e' with
    | case v' ps' =>
      simp only [Expr.binderZip] at hp
      exact (ih ps' p hp).mono (fun _ h => by simpa [Expr.bvars] using h)
        (fun _ h => by simpa [Expr.atomBinders] using h) (fun _ h => by simpa [Expr.regionBinders] using h)
    | _ => simp [Expr.binderZip] at hp
  | mk K bs c ih =>
    rename_i p' q hq
    obtain ⟨K', bs', c'⟩ := p'
    simp only [Pat.binderZip, List.mem_append] at hq
    rcases hq with hq | hq
    · exact (clausePairs_snd_inBinders hq).mono (fun _ h => by simp [Pat.bvars, h])
        (fun _ h => by simp only [Pat.atomBinders, List.map_append, List.map_map, List.mem_append]
                       left; simpa [Function.comp_def] using h)
        (fun _ h => by simp at h)
    · exact (ih c' q hq).mono (fun _ h => by simp [Pat.bvars, h])
        (fun _ h => by simp [Pat.atomBinders, h]) (fun _ h => by simpa [Pat.regionBinders] using h)
  | nil => rename_i ps' q hq; cases ps' <;> simp [Pat.listBinderZip] at hq
  | cons p ps ihp ihps =>
    rename_i ps' q hq
    cases ps' with
    | nil => simp [Pat.listBinderZip] at hq
    | cons p' ps' =>
      simp only [Pat.listBinderZip, List.mem_append] at hq
      rcases hq with hq | hq
      · exact (ihp p' q hq).mono (fun _ h => by simp [Pat.listBvars, h])
          (fun _ h => by simp [Pat.listAtomBinders, h]) (fun _ h => by simp [Pat.listRegionBinders, h])
      · exact (ihps ps' q hq).mono (fun _ h => by simp [Pat.listBvars, h])
          (fun _ h => by simp [Pat.listAtomBinders, h]) (fun _ h => by simp [Pat.listRegionBinders, h])

/-- The number of binders of a sort bearing a name, given the binder lists. -/
def binderCount (xs : List Var) (as : List Atom) (rs : List Region) : SName → Nat
  | .var x => xs.count x
  | .atom a => as.count a
  | .region R => rs.count R

theorem clausePairs_snd_count : ∀ (bs₁ bs₂ : List (Var × LTy)) (n : SName),
    ((clausePairs bs₁ bs₂).map Prod.snd).count n ≤
      binderCount (bs₂.map (·.1)) (bs₂.map (·.2.loc.atom)) [] n
  | [], _, n => by simp [clausePairs]
  | _ :: _, [], n => by simp [clausePairs]
  | b₁ :: bs₁, b₂ :: bs₂, n => by
    have ih := clausePairs_snd_count bs₁ bs₂ n
    cases n <;> simp only [clausePairs, List.map_cons, binderCount, List.count_cons, beq_iff_eq,
      SName.var.injEq, SName.atom.injEq, reduceCtorEq, ite_false] at ih ⊢ <;> (try split_ifs) <;> omega

/-- Each name occurs on the right of the binder pairs at most as often as among
the right term's binders. -/
theorem binderZip_snd_count (e : Expr) : ∀ (e' : Expr) (n : SName),
    ((e.binderZip e').map Prod.snd).count n ≤
      binderCount e'.bvars (e'.atomBinders.map Prod.fst) (e'.regionBinders.map Prod.fst) n := by
  induction e using Expr.rec (motive_2 := fun p => ∀ (p' : Pat) (n : SName),
      ((p.binderZip p').map Prod.snd).count n ≤
        binderCount p'.bvars (p'.atomBinders.map Prod.fst) (p'.regionBinders.map Prod.fst) n)
    (motive_3 := fun ps => ∀ (ps' : List Pat) (n : SName),
      ((Pat.listBinderZip ps ps').map Prod.snd).count n ≤
        binderCount (Pat.listBvars ps') ((Pat.listAtomBinders ps').map Prod.fst)
          ((Pat.listRegionBinders ps').map Prod.fst) n) with
  | val v => intro e' n; cases e' <;> simp [Expr.binderZip]
  | app f ls vs => intro e' n; cases e' <;> simp [Expr.binderZip]
  | datacon K l vs => intro e' n; cases e' <;> simp [Expr.binderZip]
  | letE x t a b iha ihb =>
    intro e' n
    cases e' with
    | letE x' t' a' b' =>
      have h₁ := iha a' n
      have h₂ := ihb b' n
      cases n <;> simp only [Expr.binderZip, Expr.bvars, Expr.atomBinders, Expr.regionBinders,
        List.map_cons, List.map_append, binderCount, List.count_cons, List.count_append, beq_iff_eq,
        SName.var.injEq, reduceCtorEq, ite_false] at h₁ h₂ ⊢ <;> (try split_ifs) <;> omega
    | _ => simp [Expr.binderZip]
  | letloc l le c ih =>
    intro e' n
    cases e' with
    | letloc l' le' c' =>
      have h₁ := ih c' n
      cases n <;> simp only [Expr.binderZip, Expr.bvars, Expr.atomBinders, Expr.regionBinders,
        List.map_cons, binderCount, List.count_cons, beq_iff_eq,
        SName.atom.injEq, reduceCtorEq, ite_false] at h₁ ⊢ <;> (try split_ifs) <;> omega
    | _ => simp [Expr.binderZip]
  | letregion R τ c ih =>
    intro e' n
    cases e' with
    | letregion R' τ' c' =>
      have h₁ := ih c' n
      cases n <;> simp only [Expr.binderZip, Expr.bvars, Expr.atomBinders, Expr.regionBinders,
        List.map_cons, binderCount, List.count_cons, beq_iff_eq,
        SName.region.injEq, reduceCtorEq, ite_false] at h₁ ⊢ <;> (try split_ifs) <;> omega
    | _ => simp [Expr.binderZip]
  | case v ps ih =>
    intro e' n
    cases e' with
    | case v' ps' => simpa [Expr.binderZip, Expr.bvars, Expr.atomBinders, Expr.regionBinders] using ih ps' n
    | _ => simp [Expr.binderZip]
  | mk K bs c ih =>
    rename_i p' n
    obtain ⟨K', bs', c'⟩ := p'
    have h₁ := clausePairs_snd_count bs bs' n
    have h₂ := ih c' n
    cases n <;> simp only [Pat.binderZip, Pat.bvars, Pat.atomBinders, Pat.regionBinders, List.map_append,
      List.map_map, binderCount, List.count_append, List.count_nil, Function.comp_def] at h₁ h₂ ⊢ <;> omega
  | nil => rename_i ps' n; cases ps' <;> simp [Pat.listBinderZip]
  | cons p ps ihp ihps =>
    rename_i ps' n
    cases ps' with
    | nil => simp [Pat.listBinderZip]
    | cons p' ps' =>
      have h₁ := ihp p' n
      have h₂ := ihps ps' n
      cases n <;> simp only [Pat.listBinderZip, Pat.listBvars, Pat.listAtomBinders, Pat.listRegionBinders,
        List.map_append, binderCount, List.count_append] at h₁ h₂ ⊢ <;> omega

/-- Where the right term's binder names of each sort are pairwise distinct, no
name occurs twice on the right of the binder pairs. -/
theorem binderZip_snd_nodup {e e' : Expr} (hx : e'.bvars.Nodup) (ha : (e'.atomBinders.map Prod.fst).Nodup)
    (hr : (e'.regionBinders.map Prod.fst).Nodup) : ((e.binderZip e').map Prod.snd).Nodup := by
  refine List.nodup_iff_count_le_one.2 fun n => (binderZip_snd_count e e' n).trans ?_
  cases n
  · exact List.nodup_iff_count_le_one.1 ha _
  · exact List.nodup_iff_count_le_one.1 hr _
  · exact List.nodup_iff_count_le_one.1 hx _

/-- The plain replacement keeps the binders: on the right of a binder pairing,
plain replacement changes nothing. -/
theorem binderZip_substP (e : Expr) : ∀ (e₀ : Expr) (s : Var → Option Val),
    e.binderZip (e₀.substP s) = e.binderZip e₀ := by
  induction e using Expr.rec (motive_2 := fun p => ∀ (p₀ : Pat) (s : Var → Option Val),
      p.binderZip (p₀.substP s) = p.binderZip p₀)
    (motive_3 := fun ps => ∀ (ps₀ : List Pat) (s : Var → Option Val),
      Pat.listBinderZip ps (Pat.listSubstP s ps₀) = Pat.listBinderZip ps ps₀) with
  | val v => intro e₀ s; cases e₀ <;> rfl
  | app f ls vs => intro e₀ s; cases e₀ <;> rfl
  | datacon K l vs => intro e₀ s; cases e₀ <;> rfl
  | letE x t a b iha ihb =>
    intro e₀ s; cases e₀ <;> simp only [Expr.substP, Expr.binderZip, iha, ihb]
  | letloc l le c ih => intro e₀ s; cases e₀ <;> simp only [Expr.substP, Expr.binderZip, ih]
  | letregion R τ c ih => intro e₀ s; cases e₀ <;> simp only [Expr.substP, Expr.binderZip, ih]
  | case v ps ih => intro e₀ s; cases e₀ <;> simp only [Expr.substP, Expr.binderZip, ih]
  | mk K bs c ih =>
    rename_i p₀ s
    obtain ⟨K₀, bs₀, c₀⟩ := p₀
    simp only [Pat.substP, Pat.binderZip, ih]
  | nil => rename_i ps₀ s; cases ps₀ <;> rfl
  | cons p ps ihp ihps =>
    rename_i ps₀ s
    cases ps₀ with
    | nil => rfl
    | cons p₀ ps₀ => simp only [Pat.listSubstP, Pat.listBinderZip, ihp, ihps]

/-- Plain replacement renames no binder. -/
theorem binderZip_substP_self (e : Expr) (s : Var → Option Val) : ∀ p ∈ e.binderZip (e.substP s), p.1 = p.2 := by
  rw [binderZip_substP]
  induction e using Expr.rec (motive_2 := fun p => ∀ q ∈ p.binderZip p, q.1 = q.2)
    (motive_3 := fun ps => ∀ q ∈ Pat.listBinderZip ps ps, q.1 = q.2) with
  | val v => intro p hp; simp [Expr.binderZip] at hp
  | app f ls vs => intro p hp; simp [Expr.binderZip] at hp
  | datacon K l vs => intro p hp; simp [Expr.binderZip] at hp
  | letE x t a b iha ihb =>
    intro p hp
    simp only [Expr.binderZip, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · rfl
    · exact iha p hp
    · exact ihb p hp
  | letloc l le c ih =>
    intro p hp
    simp only [Expr.binderZip, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact ih p hp
  | letregion R τ c ih =>
    intro p hp
    simp only [Expr.binderZip, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact ih p hp
  | case v ps ih => intro p hp; exact ih p hp
  | mk K bs c ih =>
    rename_i q hq
    simp only [Pat.binderZip, List.mem_append] at hq
    rcases hq with hq | hq
    · exact clausePairs_id bs q hq
    · exact ih q hq
  | nil => rename_i q hq; simp [Pat.listBinderZip] at hq
  | cons p ps ihp ihps =>
    rename_i q hq
    simp only [Pat.listBinderZip, List.mem_append] at hq
    rcases hq with hq | hq
    · exact ihp q hq
    · exact ihps q hq

/-! ### An instance renaming no binder is the plain replacement -/

theorem IdStack.fst_eq_snd : ∀ {Γ : BStack}, IdStack Γ → Γ.map Prod.fst = Γ.map Prod.snd
  | [], _ => rfl
  | (a, b) :: Γ, h => by
    have hab : a = b := h (a, b) List.mem_cons_self
    simp [hab, IdStack.fst_eq_snd (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem caVal_id_eq {Γ : BStack} {θ s : Var → Option Val} (hΓ : IdStack Γ)
    (hs : ∀ y, s y = if SName.var y ∈ Γ.map Prod.snd then none else θ y) :
    ∀ {v v' : Val}, CaVal Γ θ v v' → v' = v.substV s
  | .locval l, v', h => (AlphaVal.id_eq hΓ h).symm
  | .var x, v', h => by
    simp only [CaVal] at h
    rw [hΓ.fst_eq_snd] at h
    split_ifs at h with hb
    · rw [← AlphaVal.id_eq hΓ h]; simp [Val.substV, hs, hb]
    · have hsx : s x = θ x := by rw [hs, if_neg hb]
      revert h
      cases hθ : θ x with
      | some w => rintro ⟨rfl, -⟩; simp [Val.substV, hsx, hθ]
      | none => intro h; rw [← AlphaVal.id_eq hΓ h]; simp [Val.substV, hsx, hθ]

theorem forall₂_caVal_id_eq {Γ : BStack} {θ s : Var → Option Val} (hΓ : IdStack Γ)
    (hs : ∀ y, s y = if SName.var y ∈ Γ.map Prod.snd then none else θ y) :
    ∀ {vs vs' : List Val}, List.Forall₂ (CaVal Γ θ) vs vs' → vs' = vs.map (Val.substV s)
  | _, _, .nil => rfl
  | _, _, .cons h hl => by rw [List.map_cons, caVal_id_eq hΓ hs h, forall₂_caVal_id_eq hΓ hs hl]

theorem binders_id_eq {Γ : BStack} (hΓ : IdStack Γ) : ∀ {bs bs' : List (Var × LTy)},
    List.Forall₂ (AlphaBinder Γ) bs bs' → (∀ p ∈ clausePairs bs bs', p.1 = p.2) → bs = bs'
  | _, _, .nil, _ => rfl
  | b :: bs, b' :: bs', .cons hb hl, hp => by
    have h1 := hp _ List.mem_cons_self
    have h2 := hp _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [SName.var.injEq] at h1
    simp only [SName.atom.injEq] at h2
    have h3 := AlphaPos.id_eq hΓ hb.2
    rw [binders_id_eq hΓ hl fun p h => hp p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))]
    obtain ⟨x, ⟨τ, ⟨a, ρ⟩⟩⟩ := b
    obtain ⟨x', ⟨τ', ⟨a', ρ'⟩⟩⟩ := b'
    have h4 : τ = τ' := hb.1
    simp only at h1 h2 h3
    rw [h1, h2, h3, h4]

private theorem caInst_id_aux (θ : Var → Option Val) (e : Expr) : ∀ (Γ : BStack) (e' : Expr)
    (s : Var → Option Val), IdStack Γ →
    (∀ y, s y = if SName.var y ∈ Γ.map Prod.snd then none else θ y) →
    CaInst Γ θ e e' → (∀ p ∈ e.binderZip e', p.1 = p.2) → e' = e.substP s := by
  induction e using Expr.rec (motive_2 := fun p => ∀ (Γ : BStack) (p' : Pat) (s : Var → Option Val),
      IdStack Γ → (∀ y, s y = if SName.var y ∈ Γ.map Prod.snd then none else θ y) →
      CaInstPat Γ θ p p' → (∀ q ∈ p.binderZip p', q.1 = q.2) → p' = p.substP s)
    (motive_3 := fun ps => ∀ (Γ : BStack) (ps' : List Pat) (s : Var → Option Val),
      IdStack Γ → (∀ y, s y = if SName.var y ∈ Γ.map Prod.snd then none else θ y) →
      CaInstPats Γ θ ps ps' → (∀ q ∈ Pat.listBinderZip ps ps', q.1 = q.2) → ps' = Pat.listSubstP s ps) with
  | val v =>
    intro Γ e' s hΓ hs h _
    cases e' <;> simp only [CaInst] at h
    simp only [Expr.substP, caVal_id_eq hΓ hs h]
  | app f ls vs =>
    intro Γ e' s hΓ hs h _
    cases e' <;> simp only [CaInst] at h
    obtain ⟨rfl, hl, hv⟩ := h
    simp only [Expr.substP, forall₂_eq (fun _ _ => AlphaLoc.id_eq hΓ) hl, forall₂_caVal_id_eq hΓ hs hv]
  | datacon K l vs =>
    intro Γ e' s hΓ hs h _
    cases e' <;> simp only [CaInst] at h
    obtain ⟨rfl, hl, hv⟩ := h
    simp only [Expr.substP, AlphaLoc.id_eq hΓ hl, forall₂_caVal_id_eq hΓ hs hv]
  | letE x t a b iha ihb =>
    intro Γ e' s hΓ hs h hp
    cases e' with
    | letE x' t' a' b' =>
      simp only [CaInst] at h
      have hx : x = x' := by simpa using hp (SName.var x, SName.var x') (by simp [Expr.binderZip])
      subst hx
      simp only [Expr.substP]
      rw [AlphaLTy.id_eq hΓ h.1, iha Γ a' s hΓ hs h.2.1 fun q hq => hp q (by simp [Expr.binderZip, hq]),
        ihb _ b' _ (hΓ.cons _) (dropVars_cons_stack _ x hs) h.2.2 fun q hq => hp q (by simp [Expr.binderZip, hq])]
    | _ => simp only [CaInst] at h
  | letloc l le c ih =>
    intro Γ e' s hΓ hs h hp
    cases e' with
    | letloc l' le' c' =>
      simp only [CaInst] at h
      have ha : l.atom = l'.atom := by
        simpa using hp (SName.atom l.atom, SName.atom l'.atom) (by simp [Expr.binderZip])
      have hl : l = l' := by
        have := AlphaPos.id_eq hΓ h.1
        obtain ⟨a, ρ⟩ := l; obtain ⟨a', ρ'⟩ := l'
        simp only at ha this; rw [ha, this]
      subst hl
      simp only [Expr.substP]
      rw [AlphaLE.id_eq hΓ h.2.1, ih _ c' _ (hΓ.cons _) (stack_cons_other _ _ (fun _ h => by cases h) hs) h.2.2
        fun q hq => hp q (by simp [Expr.binderZip, hq])]
    | _ => simp only [CaInst] at h
  | letregion R τ c ih =>
    intro Γ e' s hΓ hs h hp
    cases e' with
    | letregion R' τ' c' =>
      simp only [CaInst] at h
      have hR : R = R' := by simpa using hp (SName.region R, SName.region R') (by simp [Expr.binderZip])
      subst hR
      simp only [Expr.substP]
      rw [h.1, ih _ c' _ (hΓ.cons _) (stack_cons_other _ _ (fun _ h => by cases h) hs) h.2
        fun q hq => hp q (by simp [Expr.binderZip, hq])]
    | _ => simp only [CaInst] at h
  | case v ps ih =>
    intro Γ e' s hΓ hs h hp
    cases e' with
    | case v' ps' =>
      simp only [CaInst] at h
      simp only [Expr.substP]
      rw [caVal_id_eq hΓ hs h.1, ih Γ ps' s hΓ hs h.2 fun q hq => hp q (by simpa [Expr.binderZip] using hq)]
    | _ => simp only [CaInst] at h
  | mk K bs c ih =>
    rename_i Γ p' s hΓ hs h hp
    obtain ⟨K', bs', c'⟩ := p'
    simp only [CaInstPat] at h
    obtain ⟨rfl, hb, hc⟩ := h
    have hbs := binders_id_eq hΓ hb fun q hq => hp q (by simp [Pat.binderZip, hq])
    subst hbs
    simp only [Pat.substP]
    rw [ih _ c' _ ((clausePairs_id bs).append hΓ) (dropVars_clause_stack rfl hs) hc
      fun q hq => hp q (by simp [Pat.binderZip, hq])]
  | nil =>
    rename_i Γ ps' s _ _ h _
    cases ps' <;> simp only [CaInstPats] at h
    rfl
  | cons p ps ihp ihps =>
    rename_i Γ ps' s hΓ hs h hp
    cases ps' with
    | nil => simp only [CaInstPats] at h
    | cons p' ps' =>
      simp only [CaInstPats] at h
      simp only [Pat.listSubstP]
      rw [ihp Γ p' s hΓ hs h.1 fun q hq => hp q (by simp [Pat.listBinderZip, hq]),
        ihps Γ ps' s hΓ hs h.2 fun q hq => hp q (by simp [Pat.listBinderZip, hq])]

/-- A capture-avoiding instance that renames no binder is the plain
replacement. -/
theorem caInst_noRename_eq {θ : Var → Option Val} {e e' : Expr} (h : CaInst [] θ e e')
    (hp : ∀ p ∈ e.binderZip e', p.1 = p.2) : e' = e.substP θ :=
  caInst_id_aux θ e [] e' θ IdStack.nil (fun y => by simp) h hp

/-! ### Results of a value substitution -/

theorem substVec_eq_substP {e : Expr} {xs : List Var} {vs : List Val} (hnc : ¬ Clash vs e) :
    e.substVec xs vs = e.substP (vecSubst xs vs) :=
  Expr.substV_eq_substP e _ fun y v hv w hw hb => (rangeAvoids_of_noClash hnc y v hv).1 w hw hb

/-- Without a clash, the plain replacement is a result. -/
theorem isResult_plain {Fresh : SName → Prop} {xs : List Var} {vs : List Val} {e : Expr}
    (hnc : ¬ Clash vs e) : IsResult Fresh xs vs e (e.substVec xs vs) := by
  have hid : ∀ p ∈ e.binderZip (e.substVec xs vs), p.1 = p.2 := by
    rw [substVec_eq_substP hnc]; exact binderZip_substP_self e _
  exact ⟨caInst_plain hnc, fun p hp hne => absurd (hid p hp) hne,
    fun p hp _ _ hne _ _ => absurd (hid p hp) hne⟩

/-- **No clash** (def:value-subst, first item): where no binder of `e` clashes,
the plain replacement is a result and nothing else is. -/
theorem isResult_noClash_iff {Fresh : SName → Prop} {xs : List Var} {vs : List Val} {e e' : Expr}
    (hnc : ¬ Clash vs e) : IsResult Fresh xs vs e e' ↔ e' = e.substVec xs vs := by
  refine ⟨fun h => ?_, fun h => h ▸ isResult_plain hnc⟩
  rw [substVec_eq_substP hnc]
  exact caInst_noRename_eq h.1 fun p hp => by_contra fun hne => hnc (h.2.1 p hp hne).1

/-- **Any two results are α-equivalent** (def:value-subst). -/
theorem isResult_unique {F₁ F₂ : SName → Prop} {xs : List Var} {vs : List Val} {e e₁ e₂ : Expr}
    (h₁ : IsResult F₁ xs vs e e₁) (h₂ : IsResult F₂ xs vs e e₂) : Alpha e₁ e₂ :=
  caInst_unique h₁.1 h₂.1

/-- The freshening branch gives a result: at a clash, the plain replacement into
the term freshened by a supply of distinct names, outside the term and fresh,
is a result. Its renamed binders bear supply names, pairwise distinct. -/
theorem isResult_freshen {Fresh : SName → Prop} {s rest : Supply} {e e₀ : Expr} {xs : List Var}
    {vs : List Val} (hfr : freshenE Ren.id s e = some (e₀, rest))
    (hnd : s.atoms.Nodup ∧ s.regions.Nodup ∧ s.vars.Nodup)
    (ha : ∀ a ∈ s.atoms, a ∉ e.atoms) (hr : ∀ R ∈ s.regions, R ∉ e.regions)
    (hv : ∀ x ∈ s.vars, x ∉ e.allVars) (hF : ∀ n ∈ s.names, Fresh n)
    (hclash : Clash vs e) (hnc : ¬ Clash vs e₀) : IsResult Fresh xs vs e (e₀.substVec xs vs) := by
  refine ⟨caInst_freshen hfr hnd ha hr hv hnc, fun p hp _ => ⟨hclash, ?_⟩, ?_⟩
  swap
  · obtain ⟨hbx, hba, hbr⟩ := freshenE_binders_nodup hfr hnd
    have hz := binderZip_snd_nodup (e := e) hbx hba hbr
    intro p hp q hq _ _ h₁ h₂
    rw [substVec_eq_substP hnc, binderZip_substP] at hp hq
    exact h₁ (congrArg Prod.fst (List.inj_on_of_nodup_map hz hp hq h₂))
  rw [substVec_eq_substP hnc, binderZip_substP] at hp
  have hb := binderZip_snd e e₀ p hp
  obtain ⟨hbv, hba, hbr⟩ := freshenE_binders_supply hfr
  obtain ⟨n₁, n₂⟩ := p
  simp only at hb ⊢
  cases n₂ with
  | var x =>
    refine ⟨fun hm => hv x (hbv x hb) ?_, hF _ (by simp [Supply.names, hbv x hb])⟩
    simp only [Expr.names, List.mem_append, List.mem_map] at hm
    rcases hm with (⟨_, _, he⟩ | ⟨_, _, he⟩) | ⟨y, hy, he⟩ <;> cases he; exact hy
  | atom a =>
    refine ⟨fun hm => ha a (hba a hb) ?_, hF _ (by simp [Supply.names, hba a hb])⟩
    simp only [Expr.names, List.mem_append, List.mem_map] at hm
    rcases hm with (⟨y, hy, he⟩ | ⟨_, _, he⟩) | ⟨_, _, he⟩ <;> cases he; exact hy
  | region R =>
    refine ⟨fun hm => hr R (hbr R hb) ?_, hF _ (by simp [Supply.names, hbr R hb])⟩
    simp only [Expr.names, List.mem_append, List.mem_map] at hm
    rcases hm with (⟨_, _, he⟩ | ⟨y, hy, he⟩) | ⟨_, _, he⟩ <;> cases he; exact hy

end SoCal

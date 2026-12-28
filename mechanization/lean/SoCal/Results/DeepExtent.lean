/-
lem:deep-extent (read coverage at each traversal path).
-/
import SoCal.Results.ReadAddress
import SoCal.Results.ChainForward

namespace SoCal

variable {DD : Decls}

/-- The cells a traversal reads at path `π` (def:readdepth), by the
derivation's own shape: the root use's tag read at `ε`; a read of the
subderivation for factored field `j` at `π'` is at `(K,j).π'`; a read of a
self-recursive subderivation at `π` is at `π`. `VWF.readsAt_iff` shows it is
`VWF.ReadAt`. -/
def VWF.readsAt {S : Store} : {ρ : Pos} → {c : Cursor} → {τ : Ty} → {c' : Cursor} →
    VWF DD S ρ c τ c' → Path → Set Addr
  | _, _, _, _, .data ρ i _ _ K _ m _ _ _ _ _ _ _ _ _ _ _ _ fac _ _ self, π =>
    {a | π = [] ∧ a = ⟨ρ, i⟩} ∪
      {a | ∃ (j : Fin m) (π' : Path), π = ⟨K, j.1 + 1⟩ :: π' ∧ a ∈ (fac j).readsAt π'} ∪
      {a | ∃ k, a ∈ (self k).readsAt π}

theorem VWF.readsAt_of_use {S : Store} {D N : VNode DD S} {π : Path} (h : VWF.UseAt D N π) :
    N.2.2.2.2.rootCell DD ∈ D.2.2.2.2.readsAt π := by
  induction h with
  | root D =>
    obtain ⟨ρ, c, τ, c', D⟩ := D
    cases D with
    | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self =>
      exact Or.inl (Or.inl ⟨rfl, rfl⟩)
  | fac N π ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self j hU ih =>
    exact Or.inl (Or.inr ⟨j, π, rfl, ih⟩)
  | self N π ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self k hU ih =>
    exact Or.inr ⟨k, ih⟩

theorem VWF.use_of_readsAt {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (D : VWF DD S ρ c τ c') : ∀ (π : Path) (a : Addr), a ∈ D.readsAt π → VWF.ReadAt ⟨_, _, _, _, D⟩ a π := by
  induction D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self ihfac ihself =>
    intro π a ha
    rcases ha with (⟨rfl, rfl⟩ | ⟨j, π', rfl, ha⟩) | ⟨k, ha⟩
    · exact ⟨_, .root _, rfl⟩
    · obtain ⟨N, hU, rfl⟩ := ihfac j π' a ha
      exact ⟨N, .fac _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hU, rfl⟩
    · obtain ⟨N, hU, rfl⟩ := ihself k π a ha
      exact ⟨N, .self _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hU, rfl⟩

theorem VWF.readsAt_iff {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (D : VWF DD S ρ c τ c') (π : Path) (a : Addr) :
    VWF.ReadAt ⟨_, _, _, _, D⟩ a π ↔ a ∈ D.readsAt π :=
  ⟨fun ⟨_, hU, ha⟩ => ha ▸ VWF.readsAt_of_use hU, D.use_of_readsAt π a⟩

/-! ### Cursor readings -/

theorem Cursor.ix_nil (c : Cursor) : c.ix [] = c.idx := by
  simp [Cursor.ix, Cursor.rootAt, Cursor.proj_nil]

theorem Cursor.ix_cons_of_sub {c c₁ : Cursor} {κ : Key} (h : c.sub κ = some c₁) (π : Path) :
    c.ix (κ :: π) = c₁.ix π := by
  obtain ⟨i, s⟩ := c
  simp only [Cursor.sub] at h
  simp [Cursor.ix, Cursor.rootAt, Cursor.proj, h]

theorem Cursor.ix_cons_congr {c₁ c₂ : Cursor} {κ : Key} (h : c₁.sub κ = c₂.sub κ) (π : Path) :
    c₁.ix (κ :: π) = c₂.ix (κ :: π) := by
  obtain ⟨i₁, s₁⟩ := c₁; obtain ⟨i₂, s₂⟩ := c₂
  simp only [Cursor.sub] at h
  simp [Cursor.ix, Cursor.rootAt, Cursor.proj, h]

theorem Pos.child_extend (ρ : Pos) (κ : Key) (π : Path) : (ρ.child κ).extend π = ρ.extend (κ :: π) := by
  simp [Pos.child, Pos.extend]

theorem Pos.extend_nil (ρ : Pos) : ρ.extend [] = ρ := by simp [Pos.extend]

/-! ### Abutting intervals -/

/-- Intervals `[x k, x (k+1))`, `k < p`, abut; an index of their union lies in
one of them, and where the union is non-empty the least non-empty one starts
at `x 0`. -/
theorem abut_mem (x : ℕ → ℕ) (hx : ∀ k, x k ≤ x (k + 1)) :
    ∀ p n, x 0 ≤ n → n < x p → ∃ k < p, x k ≤ n ∧ n < x (k + 1) := by
  intro p
  induction p with
  | zero => intro n h₁ h₂; omega
  | succ p ih =>
    intro n h₁ h₂
    by_cases hn : n < x p
    · obtain ⟨k, hk, h⟩ := ih n h₁ hn; exact ⟨k, by omega, h⟩
    · exact ⟨p, by omega, by omega, h₂⟩

theorem abut_first (x : ℕ → ℕ) (hx : ∀ k, x k ≤ x (k + 1)) :
    ∀ p, x 0 < x p → ∃ k < p, x k = x 0 ∧ x k < x (k + 1) := by
  intro p
  induction p with
  | zero => intro h; omega
  | succ p ih =>
    intro h
    by_cases hp : x 0 < x p
    · obtain ⟨k, hk, h⟩ := ih hp; exact ⟨k, by omega, h⟩
    · have : x p = x 0 := by
        have hmono : ∀ q, x 0 ≤ x q := by
          intro q; induction q with
          | zero => exact le_refl _
          | succ q ihq => exact ihq.trans (hx q)
        exact le_antisymm (by omega) (hmono p)
      exact ⟨p, by omega, this, by omega⟩

/-! ### The induction -/

/-- The four items at one path, read through `readsAt`, the reads' own
position included. -/
def DeepAt {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor} (D : VWF DD S ρ c τ c')
    (π : Path) : Prop :=
  (∀ a ∈ D.readsAt π, a.pos = ρ.extend π ∧ c.ix π ≤ a.idx ∧ a.idx < c'.ix π) ∧
  (∀ n, c.ix π ≤ n → n < c'.ix π → n ∈ S.domAt (ρ.extend π)) ∧
  (∀ n, c.ix π ≤ n → n < c'.ix π → n = c.ix π ∨ (⟨ρ.extend π, n⟩ : Addr) ∈ D.readsAt π) ∧
  (π ≠ [] → c.ix π < c'.ix π → (⟨ρ.extend π, c.ix π⟩ : Addr) ∈ D.readsAt π)

/-- A traversal reads its own start cell at `ε`. -/
theorem VWF.root_read {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (D : VWF DD S ρ c τ c') : (⟨ρ, c.idx⟩ : Addr) ∈ D.readsAt [] := by
  cases D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self =>
    exact Or.inl (Or.inl ⟨rfl, rfl⟩)

theorem deep_core {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor} (D : VWF DD S ρ c τ c') :
    ∀ π, PathOf DD τ π → DeepAt D π := by
  induction D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self ihfac ihself =>
  -- the self-recursive chain's cursors, indexed by `ℕ`
  let f' : ℕ → Cursor := fun k => if h : k < p + 1 then f ⟨k, h⟩ else f (Fin.last p)
  have hf'c : ∀ (k : Fin p), f' k.1 = f k.castSucc := fun k => by
    simp only [f', dif_pos (show k.1 < p + 1 by omega)]; rfl
  have hf's : ∀ (k : Fin p), f' (k.1 + 1) = f k.succ := fun k => by
    simp only [f', dif_pos (show k.1 + 1 < p + 1 by omega)]; rfl
  have hf'0 : f' 0 = f 0 := by simp only [f', dif_pos (show 0 < p + 1 by omega)]; rfl
  have hf'p : f' p = f (Fin.last p) := by simp only [f', dif_pos (show p < p + 1 by omega)]; rfl
  have hx : ∀ π, PathOf DD τ π → ∀ k, (f' k).ix π ≤ (f' (k + 1)).ix π := by
    intro π hπ k
    by_cases hk : k < p
    · rw [hf'c ⟨k, hk⟩, hf's ⟨k, hk⟩]; exact (self ⟨k, hk⟩).ix_forward hπ
    · have e₁ : f' k = f (Fin.last p) := by
        simp only [f']; split_ifs with h
        · congr 1; ext; simp; omega
        · rfl
      have e₂ : f' (k + 1) = f (Fin.last p) := by
        simp only [f']; split_ifs with h
        · omega
        · rfl
      rw [e₁, e₂]
  -- the factored steps keep the root index and every key but their own
  have hdidx : ∀ n (hn : n < m + 1), (d ⟨n, hn⟩).idx = i := by
    intro n
    induction n with
    | zero => intro hn; show (d 0).idx = i; rw [hd₀]; rfl
    | succ n ih =>
      intro hn
      have e : (⟨n + 1, hn⟩ : Fin (m + 1)) = (⟨n, by omega⟩ : Fin m).succ := rfl
      rw [e, hd]
      rw [Cursor.idx_replace]; exact ih (by omega)
  have hf0idx : (f 0).idx = i + 1 := by
    rw [hf₀, Cursor.idx_tagNext]; exact congrArg (· + 1) (hdidx m (by omega))
  have hdsub : ∀ (κ : Key) n (hn : n < m + 1), (∀ j : Fin m, j.1 < n → κ ≠ ⟨K, j.1 + 1⟩) →
      (d ⟨n, hn⟩).sub κ = CF κ := by
    intro κ n
    induction n with
    | zero => intro hn _; show (d 0).sub κ = CF κ; rw [hd₀]; rfl
    | succ n ih =>
      intro hn hne
      have e : (⟨n + 1, hn⟩ : Fin (m + 1)) = (⟨n, by omega⟩ : Fin m).succ := rfl
      rw [e, hd, Cursor.sub_replace_ne _ _ (hne ⟨n, by omega⟩ (by simp))]
      exact ih (by omega) fun j hj => hne j (by omega)
  have hdsub_g : ∀ (j : Fin m) n (hn : n < m + 1), j.1 < n → (d ⟨n, hn⟩).sub ⟨K, j.1 + 1⟩ = some (g j) := by
    intro j n
    induction n with
    | zero => intro _ h; omega
    | succ n ih =>
      intro hn hj
      have e : (⟨n + 1, hn⟩ : Fin (m + 1)) = (⟨n, by omega⟩ : Fin m).succ := rfl
      rw [e, hd]
      by_cases hjn : j.1 = n
      · have : (⟨n, by omega⟩ : Fin m) = j := Fin.ext hjn.symm
        rw [this, Cursor.sub_replace_self]
      · rw [Cursor.sub_replace_ne _ _ (by simp; omega)]
        exact ih (by omega) (by omega)
  have hf0sub : ∀ κ, (f 0).sub κ = (d (Fin.last m)).sub κ := fun κ => by
    rw [hf₀, Cursor.sub_tagNext]
  have hmono : ∀ π, PathOf DD τ π → ∀ k₁ k₂, k₁ ≤ k₂ → (f' k₁).ix π ≤ (f' k₂).ix π := by
    intro π hπ k₁ k₂ h
    induction k₂, h using Nat.le_induction with
    | base => exact le_refl _
    | succ k _ ih => exact ih.trans (hx π hπ k)
  -- a self-recursive subderivation's items, read at the chain's indices
  have hS : ∀ π, PathOf DD τ π → ∀ k (hk : k < p),
      DeepAt (self ⟨k, hk⟩) π ∧ (f' k).ix π = (f (Fin.castSucc ⟨k, hk⟩)).ix π ∧
        (f' (k + 1)).ix π = (f (Fin.succ ⟨k, hk⟩)).ix π := fun π hπ k hk =>
    ⟨ihself ⟨k, hk⟩ π hπ, by rw [hf'c ⟨k, hk⟩], by rw [hf's ⟨k, hk⟩]⟩
  have hlast : ∀ π, (f (Fin.last p)).ix π = (f' p).ix π := fun π => by rw [hf'p]
  intro π hπ
  cases π with
  | nil =>
    -- A. the root path: the use's own read at `i`, then the self-recursive chain from `i + 1`
    have hcix : (Cursor.mk i CF).ix [] = i := Cursor.ix_nil _
    have hx0 : (f' 0).ix [] = i + 1 := by rw [hf'0, Cursor.ix_nil, hf0idx]
    have hle := hmono [] (.nil _) 0 p (Nat.zero_le _)
    have hdom : (i : ℕ) ∈ S.domAt (ρ.extend []) := by
      obtain ⟨n, hn⟩ := hread
      exact ⟨K, by rw [Pos.extend_nil]; exact List.mem_of_getElem? hn⟩
    refine ⟨?_, ?_, ?_, fun h => absurd rfl h⟩
    · rintro a ((⟨-, rfl⟩ | ⟨j, π', he, -⟩) | ⟨⟨k, hk⟩, ha⟩)
      · refine ⟨(Pos.extend_nil ρ).symm, by rw [hcix], ?_⟩
        rw [hlast]; show i < _; omega
      · cases he
      · obtain ⟨hD, e₁, e₂⟩ := hS [] (.nil _) k hk
        obtain ⟨hpos, h₁, h₂⟩ := hD.1 a ha
        have := hmono [] (.nil _) 0 k (Nat.zero_le _)
        have := hmono [] (.nil _) (k + 1) p (by omega)
        refine ⟨hpos, ?_, ?_⟩
        · rw [hcix]; omega
        · rw [hlast]; omega
    · intro n h₁ h₂
      rw [hcix] at h₁; rw [hlast] at h₂
      by_cases hn : n = i
      · subst hn; exact hdom
      · obtain ⟨k, hk, hk₁, hk₂⟩ := abut_mem (fun k => (f' k).ix []) (hx [] (.nil _)) p n (by omega) h₂
        obtain ⟨hD, e₁, e₂⟩ := hS [] (.nil _) k hk
        exact hD.2.1 n (by rw [← e₁]; exact hk₁) (by rw [← e₂]; exact hk₂)
    · intro n h₁ h₂
      rw [hcix] at h₁ ⊢; rw [hlast] at h₂
      by_cases hn : n = i
      · exact Or.inl hn
      · right
        obtain ⟨k, hk, hk₁, hk₂⟩ := abut_mem (fun k => (f' k).ix []) (hx [] (.nil _)) p n (by omega) h₂
        obtain ⟨hD, e₁, e₂⟩ := hS [] (.nil _) k hk
        rcases hD.2.2.1 n (by rw [← e₁]; exact hk₁) (by rw [← e₂]; exact hk₂) with h | h
        · refine Or.inr ⟨⟨k, hk⟩, ?_⟩
          have := (self ⟨k, hk⟩).root_read
          rw [h, Cursor.ix_nil, Pos.extend_nil]; exact this
        · exact Or.inr ⟨⟨k, hk⟩, h⟩
  | cons κ π' =>
    cases hπ with
    | cons _ τj _ _ hfac hty hπ' =>
    have hπ : PathOf DD τ (κ :: π') := .cons _ τj κ π' hfac hty hπ'
    have hne : κ :: π' ≠ [] := List.cons_ne_nil _ _
    have hle := hmono _ hπ 0 p (Nat.zero_le _)
    -- the self-recursive chain's items at this path
    have selfItems : ∀ n, (f' 0).ix (κ :: π') ≤ n → n < (f' p).ix (κ :: π') →
        n ∈ S.domAt (ρ.extend (κ :: π')) ∧ (⟨ρ.extend (κ :: π'), n⟩ : Addr) ∈
          (VWF.data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self).readsAt (κ :: π') := by
      intro n h₁ h₂
      obtain ⟨k, hk, hk₁, hk₂⟩ := abut_mem (fun k => (f' k).ix (κ :: π')) (hx _ hπ) p n h₁ h₂
      obtain ⟨hD, e₁, e₂⟩ := hS _ hπ k hk
      refine ⟨hD.2.1 n (by rw [← e₁]; exact hk₁) (by rw [← e₂]; exact hk₂), Or.inr ⟨⟨k, hk⟩, ?_⟩⟩
      rcases hD.2.2.1 n (by rw [← e₁]; exact hk₁) (by rw [← e₂]; exact hk₂) with h | h
      · rw [h]; exact hD.2.2.2 hne (by rw [← e₁, ← e₂]; omega)
      · exact h
    have selfFirst : (f' 0).ix (κ :: π') < (f' p).ix (κ :: π') →
        (⟨ρ.extend (κ :: π'), (f' 0).ix (κ :: π')⟩ : Addr) ∈
          (VWF.data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self).readsAt (κ :: π') := by
      intro h
      obtain ⟨k, hk, hk₁, hk₂⟩ := abut_first (fun k => (f' k).ix (κ :: π')) (hx _ hπ) p h
      obtain ⟨hD, e₁, e₂⟩ := hS _ hπ k hk
      refine Or.inr ⟨⟨k, hk⟩, ?_⟩
      have := hD.2.2.2 hne (by rw [← e₁, ← e₂]; exact hk₂)
      have hk₁' : (f' k).ix (κ :: π') = (f' 0).ix (κ :: π') := hk₁
      rwa [← e₁, hk₁'] at this
    have selfReads : ∀ (k : Fin p) a, a ∈ (self k).readsAt (κ :: π') →
        a.pos = ρ.extend (κ :: π') ∧ (f' 0).ix (κ :: π') ≤ a.idx ∧ a.idx < (f' p).ix (κ :: π') := by
      intro ⟨k, hk⟩ a ha
      obtain ⟨hD, e₁, e₂⟩ := hS _ hπ k hk
      obtain ⟨hpos, h₁, h₂⟩ := hD.1 a ha
      have := hmono _ hπ 0 k (Nat.zero_le _)
      have := hmono _ hπ (k + 1) p (by omega)
      exact ⟨hpos, by rw [← e₁] at h₁; omega, by rw [← e₂] at h₂; omega⟩
    by_cases hκ : ∃ j : Fin m, κ = ⟨K, j.1 + 1⟩
    · -- B2. a factored key of this use's constructor
      obtain ⟨j, rfl⟩ := hκ
      have hτj : τs.getD j τ = τj := by
        obtain ⟨σ, σs, hcix', hu, -, hj⟩ := hty
        obtain ⟨rfl, rfl⟩ := hu _ _ hK
        simp only [Nat.add_sub_cancel] at hj
        rw [List.getD_eq_getElem?_getD, hj, Option.getD_some]
      have hπj : PathOf DD (τs.getD j τ) π' := hτj ▸ hπ'
      have hCF : CF ⟨K, j.1 + 1⟩ = some (cj j) := by
        have h₁ := hdsub ⟨K, j.1 + 1⟩ j.1 (by omega) (fun j' hj' he => by
          simp only [Key.mk.injEq] at he; omega)
        have h₂ := Cursor.sub_of_proj (hcj j)
        have e : (⟨j.1, by omega⟩ : Fin (m + 1)) = j.castSucc := rfl
        rw [e] at h₁; rw [← h₁, h₂]
      have hcix : (Cursor.mk i CF).ix (⟨K, j.1 + 1⟩ :: π') = (cj j).ix π' :=
        Cursor.ix_cons_of_sub (c := Cursor.mk i CF) hCF π'
      have hx0 : (f' 0).ix (⟨K, j.1 + 1⟩ :: π') = (g j).ix π' := by
        rw [hf'0]
        refine Cursor.ix_cons_of_sub ?_ π'
        rw [hf0sub, show Fin.last m = (⟨m, by omega⟩ : Fin (m + 1)) from rfl]
        exact hdsub_g j m (by omega) j.2
      have hF := ihfac j π' hπj
      have hfw : (cj j).ix π' ≤ (g j).ix π' := (fac j).ix_forward hπj
      have hpos : (ρ.child ⟨K, j.1 + 1⟩).extend π' = ρ.extend (⟨K, j.1 + 1⟩ :: π') := Pos.child_extend _ _ _
      have lift : ∀ a, a ∈ (fac j).readsAt π' →
          a ∈ (VWF.data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self).readsAt
            (⟨K, j.1 + 1⟩ :: π') := fun a ha => Or.inl (Or.inr ⟨j, π', rfl, ha⟩)
      refine ⟨?_, ?_, ?_, fun _ hlt => ?_⟩
      · rintro a ((⟨he, -⟩ | ⟨j', π'', he, ha⟩) | ⟨k, ha⟩)
        · cases he
        · simp only [List.cons.injEq, Key.mk.injEq, Nat.add_right_cancel_iff] at he
          obtain ⟨⟨-, hj⟩, rfl⟩ := he
          obtain rfl : j' = j := Fin.ext hj.symm
          obtain ⟨hp', h₁, h₂⟩ := hF.1 a ha
          refine ⟨hp'.trans hpos, by rw [hcix]; exact h₁, ?_⟩
          rw [hlast]; rw [← hx0] at h₂; omega
        · obtain ⟨hp', h₁, h₂⟩ := selfReads k a ha
          exact ⟨hp', by rw [hcix]; omega, by rw [hlast]; exact h₂⟩
      · intro n h₁ h₂
        rw [hcix] at h₁; rw [hlast] at h₂
        by_cases hn : n < (g j).ix π'
        · rw [← hpos]; exact hF.2.1 n h₁ hn
        · exact (selfItems n (by omega) h₂).1
      · intro n h₁ h₂
        rw [hcix] at h₁ ⊢; rw [hlast] at h₂
        by_cases hn : n < (g j).ix π'
        · rcases hF.2.2.1 n h₁ hn with h | h
          · exact Or.inl h
          · right; rw [← hpos]; exact lift _ h
        · exact Or.inr (selfItems n (by omega) h₂).2
      · rw [hcix] at hlt ⊢; rw [hlast] at hlt
        by_cases hn : (cj j).ix π' < (g j).ix π'
        · rw [← hpos]
          by_cases hπe : π' = []
          · subst hπe
            have := (fac j).root_read
            rw [Cursor.ix_nil, Pos.extend_nil]; exact lift _ this
          · exact lift _ (hF.2.2.2 hπe hn)
        · have e : (cj j).ix π' = (f' 0).ix (⟨K, j.1 + 1⟩ :: π') := by rw [hx0]; omega
          rw [e]; exact selfFirst (by rw [← e]; exact hlt)
    · -- B1. a key of another constructor: the self-recursive chain alone
      push Not at hκ
      have hcix : (Cursor.mk i CF).ix (κ :: π') = (f' 0).ix (κ :: π') := by
        rw [hf'0]
        refine Cursor.ix_cons_congr ?_ π'
        rw [hf0sub, show Fin.last m = (⟨m, by omega⟩ : Fin (m + 1)) from rfl,
          hdsub κ m (by omega) (fun j _ => hκ j)]
        rfl
      refine ⟨?_, ?_, ?_, fun _ h => ?_⟩
      · rintro a ((⟨he, -⟩ | ⟨j', π'', he, -⟩) | ⟨k, ha⟩)
        · cases he
        · simp only [List.cons.injEq] at he; exact absurd he.1 (hκ j')
        · obtain ⟨hp', h₁, h₂⟩ := selfReads k a ha
          exact ⟨hp', by rw [hcix]; exact h₁, by rw [hlast]; exact h₂⟩
      · intro n h₁ h₂
        rw [hcix] at h₁; rw [hlast] at h₂
        exact (selfItems n h₁ h₂).1
      · intro n h₁ h₂
        rw [hcix] at h₁; rw [hlast] at h₂
        exact Or.inr (selfItems n h₁ h₂).2
      · rw [hcix] at h ⊢; rw [hlast] at h
        exact selfFirst h

/-- lem:deep-extent (Read coverage at each traversal path). Let `S` be
write-once and `S ⊢^ρ_val c : τ ⇝ c'` derived; for `π ∈ paths(τ)` write
`i_π, e_π` for the indices of `c`'s and `c'`'s projections at `π`. Then
(1) every cell the derivation reads at `π` (def:readdepth, `VWF.ReadAt`) has
index in `[i_π, e_π)`; (2) every index there lies in `dom(S(ρ.π))`; (3) every
such index is `i_π` or the index of a cell read at `π`; (4) where `π ≠ ε` and
the interval is non-empty, `i_π` is the index of a cell read at `π`. -/
theorem lem_deep_extent {S : Store} (_hS : WriteOnce S) {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (D : VWF DD S ρ c τ c') (π : Path) (hπ : PathOf DD τ π) :
    (∀ a, VWF.ReadAt ⟨_, _, _, _, D⟩ a π → c.ix π ≤ a.idx ∧ a.idx < c'.ix π) ∧
    (∀ n, c.ix π ≤ n → n < c'.ix π → n ∈ S.domAt (ρ.extend π)) ∧
    (∀ n, c.ix π ≤ n → n < c'.ix π → n = c.ix π ∨ VWF.ReadAt ⟨_, _, _, _, D⟩ ⟨ρ.extend π, n⟩ π) ∧
    (π ≠ [] → c.ix π < c'.ix π → VWF.ReadAt ⟨_, _, _, _, D⟩ ⟨ρ.extend π, c.ix π⟩ π) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := deep_core D π hπ
  refine ⟨fun a ha => (h₁ a ((D.readsAt_iff π a).1 ha)).2, h₂, fun n hn₁ hn₂ => ?_,
    fun hne hlt => (D.readsAt_iff π _).2 (h₄ hne hlt)⟩
  rcases h₃ n hn₁ hn₂ with h | h
  · exact Or.inl h
  · exact Or.inr ((D.readsAt_iff π _).2 h)

end SoCal

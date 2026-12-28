/-
Adequacy and structural facts: resolution in `M` (def:mresolve) is a partial
function and composes along paths; the zero cursor (def:zerocursor) exists and
is unique under `⊢data`; fresh names exist beside finite sets.
-/
import SoCal.Results.Paths
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Card

namespace SoCal

variable {DD : Decls} {Θ : Theta}

/-! ### Resolution -/

/-- Resolution is single-valued: `M`'s keys carry pairwise-distinct atoms, so
at most one key supports a location (def:mresolve). -/
theorem MRes.functional {M : MEnv} (hM : MEnv.WF DD Θ M) {l : Loc} {c₁ c₂ : Cursor}
    (h₁ : MRes DD Θ M l c₁) (h₂ : MRes DD Θ M l c₂) : c₁ = c₂ := by
  obtain ⟨π₀, π₁, τR, τ₀, d, hd, hp, hR, _, _, hc⟩ := h₁
  obtain ⟨π₀', π₁', τR', τ₀', d', hd', hp', _, _, _, hc'⟩ := h₂
  have hk := hM.2.2 ⟨l.atom, ⟨l.pos.region, π₀⟩⟩ ⟨l.atom, ⟨l.pos.region, π₀'⟩⟩
    (by simp [hd]) (by simp [hd']) rfl
  simp only [Loc.mk.injEq, Pos.mk.injEq, true_and] at hk
  subst hk
  rw [hd] at hd'
  cases hd'
  rw [hp] at hp'
  obtain rfl := List.append_cancel_left hp'
  rw [hc] at hc'
  exact Option.some.inj hc'

/-- The position `M` resolves a location at has a type, the type of its
region's tree there. -/
theorem MRes.posTy {M : MEnv} {l : Loc} {c : Cursor} (h : MRes DD Θ M l c) :
    ∃ τR τ, Θ l.pos.region = some τR ∧ TypeAt DD τR l.pos.path τ := by
  obtain ⟨π₀, π₁, τR, τ₀, _, _, hp, hR, h₀, h₁, _⟩ := h
  obtain ⟨τ, hτ⟩ := h₁.typeAt
  exact ⟨τR, τ, hR, hp ▸ (h₀.append π₁ τ).2 hτ⟩

/-- Resolution extends along a path of the resolved cursor's own type: if
`M(L^{R.π}) = c` and `c↓π' = c'` at `π' ∈ paths(typeAt(τ_R, π))`, then
`M(L^{R.π.π'}) = c'`. -/
theorem MRes.extend {M : MEnv} {l : Loc} {c c' : Cursor} (h : MRes DD Θ M l c) {π' : Path}
    {τR τ : Ty} (hR : Θ l.pos.region = some τR) (hτ : TypeAt DD τR l.pos.path τ)
    (hπ' : PathOf DD τ π') (hc' : c.proj π' = some c') :
    MRes DD Θ M ⟨l.atom, l.pos.extend π'⟩ c' := by
  obtain ⟨π₀, π₁, τR₀, τ₀, d, hd, hp, hR₀, h₀, h₁, hc⟩ := h
  rw [hR] at hR₀
  cases hR₀
  refine ⟨π₀, π₁ ++ π', τR, τ₀, d, hd, ?_, hR, h₀, ?_, ?_⟩
  · simp [Pos.extend, hp]
  · rw [hp] at hτ
    exact PathOf.append ((h₀.append π₁ τ).1 hτ) hπ'
  · rw [Cursor.proj_append, hc]; exact hc'

/-- Resolution at a longer path through the same key: if `M(L^{R.π}) = c` and
`M(L^{R.π.π'}) = c'`, then `c↓π' = c'`. -/
theorem MRes.proj_of_extend {M : MEnv} (hM : MEnv.WF DD Θ M) {l : Loc} {c c' : Cursor}
    (h : MRes DD Θ M l c) {π' : Path} (h' : MRes DD Θ M ⟨l.atom, l.pos.extend π'⟩ c') :
    c.proj π' = some c' := by
  obtain ⟨π₀, π₁, τR, τ₀, d, hd, hp, hR, h₀, h₁, hc⟩ := h
  obtain ⟨π₀', π₁', τR', τ₀', d', hd', hp', _, _, _, hc'⟩ := h'
  have hk := hM.2.2 ⟨l.atom, ⟨l.pos.region, π₀⟩⟩ ⟨l.atom, ⟨(l.pos.extend π').region, π₀'⟩⟩
    (by simp [hd]) (by simp [hd']) rfl
  simp only [Pos.extend, Loc.mk.injEq, Pos.mk.injEq, true_and] at hk
  subst hk
  simp only [Pos.extend] at hd'
  rw [hd] at hd'
  cases hd'
  simp only [Pos.extend, hp, List.append_assoc] at hp'
  obtain rfl := List.append_cancel_left hp'
  rw [Cursor.proj_append, hc] at hc'
  exact hc'

/-! ### The zero cursor -/

/-- The factored-field relation: `τ'` is the type of a factored field of `τ`. -/
def FieldTyOf (DD : Decls) (τ' τ : Ty) : Prop := ∃ κ, InFac DD τ κ ∧ TypeOfField DD κ.con κ.idx τ'

/-- A factored field's type is one `τ` factors to. -/
theorem FieldTyOf.packs {τ' τ : Ty} (h : FieldTyOf DD τ' τ) : Packs DD τ τ' := by
  obtain ⟨κ, ⟨τs, τj, hc, hj1, hj, hne⟩, ⟨σ, σs, hc', hu, _, hj'⟩⟩ := h
  obtain ⟨rfl, rfl⟩ := hu _ _ hc
  rw [hj] at hj'
  cases hj'
  exact ⟨κ.con, τs, hc, List.mem_of_getElem? hj, hne⟩

/-- The field types a declaration list names. -/
def fieldTypes (DD : Decls) : List Ty := DD.flatMap fun d => d.ctors.flatMap Prod.snd

theorem Packs.mem_fieldTypes {τ τ' : Ty} (h : Packs DD τ τ') : τ' ∈ fieldTypes DD := by
  obtain ⟨K, τs, ⟨d, hd, _, hk⟩, hmem, _⟩ := h
  exact List.mem_flatMap.2 ⟨d, hd, List.mem_flatMap.2 ⟨(K, τs), hk, hmem⟩⟩

/-- Under `⊢data`, `▷` is well founded (read backwards): it is acyclic, and
every type it reaches is one of finitely many field types. -/
theorem packs_wf (hwf : WfDecl DD) : WellFounded (fun τ' τ => Packs DD τ τ') := by
  -- On the finite type of field types, the transitive closure is a strict order.
  let F := {τ // τ ∈ fieldTypes DD}
  haveI : Finite F := List.finite_toSet (fieldTypes DD) |>.to_subtype
  let r : F → F → Prop := fun a b => Relation.TransGen (fun τ' τ => Packs DD τ τ') a.1 b.1
  haveI : IsTrans F r := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  haveI : Std.Irrefl r := ⟨fun a h => hwf.acyclic a.1 (by
    rw [← Relation.transGen_swap]; exact h)⟩
  have hF : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  -- Every element of `F` is accessible, and every predecessor lies in `F`.
  have accF : ∀ a : F, Acc (fun τ' τ => Packs DD τ τ') a.1 := by
    intro a
    induction a using hF.induction with
    | _ a ih =>
      constructor
      intro y hy
      exact ih ⟨y, hy.mem_fieldTypes⟩ (Relation.TransGen.single hy)
  refine ⟨fun τ => ⟨_, fun y hy => accF ⟨y, hy.mem_fieldTypes⟩⟩⟩

/-- The field relation is well founded under `⊢data`. -/
theorem fieldTyOf_wf (hwf : WfDecl DD) : WellFounded (FieldTyOf DD) :=
  Subrelation.wf (fun h => FieldTyOf.packs h) (packs_wf hwf)

/-- A factored position has a field type (items 1 and 2 of `⊢data`). -/
theorem InFac.typeOfField (hwf : WfDecl DD) {τ : Ty} {κ : Key} (h : InFac DD τ κ) :
    ∃ τ', TypeOfField DD κ.con κ.idx τ' := by
  obtain ⟨τs, τj, hc, hj1, hj, _⟩ := h
  exact ⟨τj, τ, τs, hc, fun τ₂ τs₂ h₂ => (InCtors.unique hwf h₂ hc), hj1, hj⟩

open Classical in
/-- The zero cursor exists at every type, under `⊢data` (def:zerocursor: the
recursion terminates because `▷` is acyclic). -/
theorem zeroCursor_exists (hwf : WfDecl DD) (τ : Ty) : ∃ c, IsZeroCursor DD τ c := by
  induction τ using (fieldTyOf_wf hwf).induction with
  | _ τ ih =>
    have hfield : ∀ κ, InFac DD τ κ → ∃ τ' c, TypeOfField DD κ.con κ.idx τ' ∧ IsZeroCursor DD τ' c :=
      fun κ hκ => by
        obtain ⟨τ', hτ'⟩ := hκ.typeOfField hwf
        obtain ⟨c, hc⟩ := ih τ' ⟨κ, hκ, hτ'⟩
        exact ⟨τ', c, hτ', hc⟩
    let s : Key → Option Cursor := fun κ =>
      if h : InFac DD τ κ then some (Classical.choose (Classical.choose_spec (hfield κ h))) else none
    let fty : Key → Ty := fun κ =>
      if h : InFac DD τ κ then Classical.choose (hfield κ h) else τ
    refine ⟨.mk 0 s, .mk τ s fty ?_ ?_ ?_⟩
    · intro κ; by_cases h : InFac DD τ κ <;> simp [s, h]
    · intro κ c' hc'
      by_cases h : InFac DD τ κ
      · simp only [fty, h, dif_pos]
        exact (Classical.choose_spec (Classical.choose_spec (hfield κ h))).1
      · simp [s, h] at hc'
    · intro κ c' hc'
      by_cases h : InFac DD τ κ
      · simp only [s, h, dif_pos, Option.some.injEq] at hc'
        subst hc'
        simp only [fty, h, dif_pos]
        exact (Classical.choose_spec (Classical.choose_spec (hfield κ h))).2
      · simp [s, h] at hc'

/-- The zero cursor is unique. -/
theorem IsZeroCursor.unique {τ : Ty} {c₁ c₂ : Cursor} (h₁ : IsZeroCursor DD τ c₁)
    (h₂ : IsZeroCursor DD τ c₂) : c₁ = c₂ := by
  induction h₁ generalizing c₂ with
  | mk τ s fty hdom hty hsub ih =>
    cases h₂ with
    | mk _ s' fty' hdom' hty' hsub' =>
      congr 1
      funext κ
      cases hs : s κ with
      | none =>
        cases hs' : s' κ with
        | none => rfl
        | some c' => exact absurd ((hdom κ).2 ((hdom' κ).1 (by rw [hs']; rfl))) (by simp [hs])
      | some c =>
        cases hs' : s' κ with
        | none => exact absurd ((hdom' κ).2 ((hdom κ).1 (by rw [hs]; rfl))) (by simp [hs'])
        | some c' =>
          have e : fty κ = fty' κ := (hty κ c hs).functional (hty' κ c' hs')
          have := ih κ c hs (e ▸ hsub' κ c' hs')
          rw [this]

/-- The zero cursor is a layout cursor of its type. -/
theorem IsZeroCursor.isCursor {τ : Ty} {c : Cursor} (h : IsZeroCursor DD τ c) : IsCursor DD τ c := by
  induction h with
  | mk τ s fty hdom hty _ ih => exact .mk τ 0 s fty hdom hty ih

/-- The zero cursor has root index `0` at every path. -/
theorem IsZeroCursor.rootAt {τ : Ty} {c : Cursor} (h : IsZeroCursor DD τ c) :
    ∀ π n, c.rootAt π = some n → n = 0 := by
  induction h with
  | mk τ s fty hdom hty _ ih =>
    intro π n hn
    cases π with
    | nil => simp [Cursor.rootAt, Cursor.proj_nil, Cursor.idx] at hn; exact hn.symm
    | cons κ π =>
      simp only [Cursor.rootAt, Cursor.proj_cons] at hn
      cases hs : s κ with
      | none => simp [hs] at hn
      | some c' =>
        simp only [hs, Option.bind_some] at hn
        exact ih κ c' hs π n hn

/-! ### Fresh names -/

/-- Beside a finite set of atoms there are `k` pairwise-distinct atoms outside
it. -/
theorem Atom.exists_fresh_list (X : Set Atom) (hX : X.Finite) (k : ℕ) :
    ∃ l : List Atom, l.length = k ∧ l.Nodup ∧ ∀ a ∈ l, a ∉ X := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ a ∈ X, a.id < n := by
    obtain ⟨n, hn⟩ := (hX.image Atom.id).bddAbove
    exact ⟨n + 1, fun a ha => Nat.lt_succ_of_le (hn ⟨a, ha, rfl⟩)⟩
  refine ⟨(List.range k).map fun i => ⟨n + i⟩, by simp, ?_, ?_⟩
  · refine List.Nodup.map (fun i j h => ?_) (List.nodup_range)
    simp only [Atom.mk.injEq] at h; omega
  · intro a ha hX'
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨i, _, rfl⟩ := ha
    have := hn _ hX'
    simp at this; omega

theorem Region.exists_fresh_list (X : Set Region) (hX : X.Finite) (k : ℕ) :
    ∃ l : List Region, l.length = k ∧ l.Nodup ∧ ∀ a ∈ l, a ∉ X := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ a ∈ X, a.id < n := by
    obtain ⟨n, hn⟩ := (hX.image Region.id).bddAbove
    exact ⟨n + 1, fun a ha => Nat.lt_succ_of_le (hn ⟨a, ha, rfl⟩)⟩
  refine ⟨(List.range k).map fun i => ⟨n + i⟩, by simp, ?_, ?_⟩
  · refine List.Nodup.map (fun i j h => ?_) (List.nodup_range)
    simp only [Region.mk.injEq] at h; omega
  · intro a ha hX'
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨i, _, rfl⟩ := ha
    have := hn _ hX'
    simp at this; omega

theorem Var.exists_fresh_list (X : Set Var) (hX : X.Finite) (k : ℕ) :
    ∃ l : List Var, l.length = k ∧ l.Nodup ∧ ∀ a ∈ l, a ∉ X := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ a ∈ X, a.id < n := by
    obtain ⟨n, hn⟩ := (hX.image Var.id).bddAbove
    exact ⟨n + 1, fun a ha => Nat.lt_succ_of_le (hn ⟨a, ha, rfl⟩)⟩
  refine ⟨(List.range k).map fun i => ⟨n + i⟩, by simp, ?_, ?_⟩
  · refine List.Nodup.map (fun i j h => ?_) (List.nodup_range)
    simp only [Var.mk.injEq] at h; omega
  · intro a ha hX'
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨i, _, rfl⟩ := ha
    have := hn _ hX'
    simp at this; omega

end SoCal

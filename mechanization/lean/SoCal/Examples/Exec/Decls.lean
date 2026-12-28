/-
Computable counterparts of the declaration-level predicates (def:ctors-typeoffield,
def:factored, def:pathsof, def:typeat), each proved equivalent to the production
predicate, for the verified checkers of `SoCal.Examples.Exec`.

A checker here is an ordinary function. The kernel evaluates it on a concrete program
(`decide +kernel` or `rfl`), and a soundness theorem turns the result into the
production statement. Nothing is assumed about a program the checker was not run on.
-/
import SoCal.Results.Paths
import Mathlib.Data.List.TakeWhile

namespace SoCal.Exec

open SoCal

variable (DD : Decls)

/-! ### Constructors and field types -/

/-- The constructors declared for `τ`, by every declaration naming it. -/
def ctorsB (τ : Ty) : List (Con × List Ty) :=
  DD.flatMap fun d => if d.name = τ then d.ctors else []

theorem mem_ctorsB {τ : Ty} {K : Con} {τs : List Ty} :
    (K, τs) ∈ ctorsB DD τ ↔ InCtors DD τ K τs := by
  simp only [ctorsB, List.mem_flatMap, InCtors]
  constructor
  · rintro ⟨d, hd, h⟩
    by_cases hn : d.name = τ
    · rw [ite_eq_left hn] at h; exact ⟨d, hd, hn, h⟩
    · rw [ite_eq_right hn] at h; simp at h
  · rintro ⟨d, hd, hn, h⟩
    exact ⟨d, hd, by rw [ite_eq_left hn]; exact h⟩

/-- Every declaration entry for constructor `K`, as `(τ, τs)`. -/
def conEntries (K : Con) : List (Ty × List Ty) :=
  DD.flatMap fun d => d.ctors.filterMap fun e => if e.1 = K then some (d.name, e.2) else none

theorem mem_conEntries {K : Con} {τ : Ty} {τs : List Ty} :
    (τ, τs) ∈ conEntries DD K ↔ InCtors DD τ K τs := by
  simp only [conEntries, List.mem_flatMap, List.mem_filterMap, InCtors]
  constructor
  · rintro ⟨d, hd, ⟨K', τs'⟩, he, h⟩
    by_cases hK : K' = K
    · simp only [hK, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst hK; exact ⟨d, hd, rfl, he⟩
    · simp [hK] at h
  · rintro ⟨d, hd, rfl, he⟩
    exact ⟨d, hd, (K, τs), he, by simp⟩

/-- The declaring type and field vector of `K`, when every entry for `K` agrees. -/
def conOf (K : Con) : Option (Ty × List Ty) :=
  match conEntries DD K with
  | [] => none
  | e :: rest => if rest.all (· == e) then some e else none

theorem conOf_iff {K : Con} {τ : Ty} {τs : List Ty} :
    conOf DD K = some (τ, τs) ↔
      InCtors DD τ K τs ∧ ∀ τ₂ τs₂, InCtors DD τ₂ K τs₂ → τ₂ = τ ∧ τs₂ = τs := by
  unfold conOf
  generalize hE : conEntries DD K = E
  have hmem : ∀ p, p ∈ E ↔ InCtors DD p.1 K p.2 := by
    intro p; rw [← hE]; exact mem_conEntries DD
  cases E with
  | nil =>
    simp only [reduceCtorEq, false_iff, not_and, not_forall]
    intro h; exact absurd ((hmem (τ, τs)).2 h) (by simp)
  | cons e rest =>
    dsimp only
    by_cases hall : rest.all (· == e) = true
    · rw [ite_eq_left hall]
      have hall' : ∀ p ∈ rest, p = e := by
        intro p hp; have := List.all_eq_true.1 hall p hp; simpa using this
      constructor
      · intro h; cases h
        refine ⟨(hmem (τ, τs)).1 (List.mem_cons_self), fun τ₂ τs₂ h₂ => ?_⟩
        have hm := (hmem (τ₂, τs₂)).2 h₂
        rcases List.mem_cons.1 hm with h | h
        · simp_all
        · have := hall' _ h; simp_all
      · rintro ⟨h₁, h₂⟩
        obtain ⟨he₁, he₂⟩ := h₂ e.1 e.2 ((hmem e).1 List.mem_cons_self)
        cases e; simp_all
    · rw [ite_eq_right hall]
      constructor
      · intro h; cases h
      rintro ⟨h₁, h₂⟩
      exfalso
      apply hall
      refine List.all_eq_true.2 fun p hp => ?_
      have hp' := (hmem p).1 (List.mem_cons_of_mem _ hp)
      have he := (hmem e).1 List.mem_cons_self
      obtain ⟨a1, a2⟩ := h₂ _ _ hp'
      obtain ⟨b1, b2⟩ := h₂ _ _ he
      cases p; cases e; simp_all

/-- `TypeOfField(K, j)`, computed. -/
def tofB (K : Con) (j : ℕ) : Option Ty :=
  match conOf DD K with
  | some (_, τs) => if 1 ≤ j then τs[j - 1]? else none
  | none => none

theorem tofB_iff {K : Con} {j : ℕ} {τ' : Ty} : tofB DD K j = some τ' ↔ TypeOfField DD K j τ' := by
  unfold tofB TypeOfField
  constructor
  · intro h
    split at h
    · rename_i τ τs hc
      split_ifs at h with hj
      exact ⟨τ, τs, ((conOf_iff DD).1 hc).1, ((conOf_iff DD).1 hc).2, hj, h⟩
    · simp at h
  · rintro ⟨τ, τs, h₁, h₂, hj, h⟩
    rw [(conOf_iff DD).2 ⟨h₁, h₂⟩]
    simp [hj, h]

/-- `(K, j) ∈ Fac(τ)`, computed. -/
def facB (τ : Ty) (κ : Key) : Bool :=
  (ctorsB DD τ).any fun e =>
    e.1 == κ.con && decide (1 ≤ κ.idx) &&
      match e.2[κ.idx - 1]? with
      | some τj => τj != τ
      | none => false

theorem facB_iff {τ : Ty} {κ : Key} : facB DD τ κ = true ↔ InFac DD τ κ := by
  unfold facB InFac
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨K, τs⟩, he, ⟨hK, hj⟩, h⟩
    simp only at hK h
    subst hK
    split at h
    · rename_i τj hτj
      exact ⟨τs, τj, (mem_ctorsB DD).1 he, hj, hτj, by simpa using h⟩
    · simp at h
  · rintro ⟨τs, τj, hK, hj, hτj, hne⟩
    refine ⟨(κ.con, τs), (mem_ctorsB DD).2 hK, ⟨rfl, hj⟩, ?_⟩
    simp only [hτj]
    simpa using hne

/-- The factored keys of `τ`. -/
def facKeys (τ : Ty) : List Key :=
  (ctorsB DD τ).flatMap fun e =>
    (List.range e.2.length).filterMap fun j =>
      if facB DD τ ⟨e.1, j + 1⟩ then some ⟨e.1, j + 1⟩ else none

theorem mem_facKeys {τ : Ty} {κ : Key} : κ ∈ facKeys DD τ ↔ InFac DD τ κ := by
  unfold facKeys
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨e, -, j, -, h⟩
    split_ifs at h with hf
    cases h; exact (facB_iff DD).1 hf
  · intro h
    obtain ⟨τs, τj, hK, hj, hτj, hne⟩ := h
    refine ⟨(κ.con, τs), (mem_ctorsB DD).2 hK, κ.idx - 1, ?_, ?_⟩
    · have := (List.getElem?_eq_some_iff.1 hτj).1; omega
    · have hk : κ.idx - 1 + 1 = κ.idx := by omega
      simp only [hk]
      rw [ite_eq_left ((facB_iff DD).2 ⟨τs, τj, hK, hj, hτj, hne⟩)]

/-! ### Paths and `typeAt` -/

/-- `π ∈ paths(τ)`, decided along `π`. -/
def pathOfB : Ty → Path → Bool
  | _, [] => true
  | τ, κ :: π => facB DD τ κ &&
      match tofB DD κ.con κ.idx with
      | some τj => pathOfB τj π
      | none => false

theorem pathOfB_iff : ∀ {τ : Ty} {π : Path}, pathOfB DD τ π = true ↔ PathOf DD τ π
  | τ, [] => by simp [pathOfB]; exact .nil τ
  | τ, κ :: π => by
    simp only [pathOfB, Bool.and_eq_true]
    constructor
    · rintro ⟨hf, h⟩
      split at h
      · rename_i τj hτj
        exact .cons τ τj κ π ((facB_iff DD).1 hf) ((tofB_iff DD).1 hτj) ((pathOfB_iff).1 h)
      · simp at h
    · intro h
      cases h with
      | cons _ τj _ _ hf ht hp =>
        refine ⟨(facB_iff DD).2 hf, ?_⟩
        rw [(tofB_iff DD).2 ht]
        exact (pathOfB_iff).2 hp

/-- `typeAt(τ, π)`, computed. -/
def typeAtB : Ty → Path → Option Ty
  | τ, [] => some τ
  | τ, κ :: π =>
    if facB DD τ κ then
      match tofB DD κ.con κ.idx with
      | some τj => typeAtB τj π
      | none => none
    else none

theorem typeAtB_iff : ∀ {τ : Ty} {π : Path} {τ' : Ty}, typeAtB DD τ π = some τ' ↔ TypeAt DD τ π τ'
  | τ, [], τ' => by
    simp only [typeAtB, Option.some.injEq]
    constructor
    · rintro rfl; exact .nil τ
    · intro h; cases h; rfl
  | τ, κ :: π, τ' => by
    simp only [typeAtB]
    constructor
    · intro h
      split_ifs at h with hf
      split at h
      · rename_i τj hτj
        exact .cons τ τj τ' κ π ((facB_iff DD).1 hf) ((tofB_iff DD).1 hτj) ((typeAtB_iff).1 h)
      · simp at h
    · intro h
      cases h with
      | cons _ τj _ _ _ hf ht hp =>
        rw [ite_eq_left ((facB_iff DD).2 hf), (tofB_iff DD).2 ht]
        exact (typeAtB_iff).2 hp

/-- The paths of `τ`, enumerated to depth `n`. -/
def pathsB : ℕ → Ty → List Path
  | 0, _ => [[]]
  | n + 1, τ => [] :: (facKeys DD τ).flatMap fun κ =>
      match tofB DD κ.con κ.idx with
      | some τj => (pathsB n τj).map (κ :: ·)
      | none => []

theorem pathOf_of_mem_pathsB : ∀ {n : ℕ} {τ : Ty} {π : Path}, π ∈ pathsB DD n τ → PathOf DD τ π
  | 0, τ, π, h => by simp [pathsB] at h; subst h; exact .nil τ
  | n + 1, τ, π, h => by
    simp only [pathsB, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨κ, hκ, h⟩
    · exact .nil τ
    · split at h
      · rename_i τj hτj
        obtain ⟨π', hπ', rfl⟩ := List.mem_map.1 h
        exact .cons τ τj κ π' ((mem_facKeys DD).1 hκ) ((tofB_iff DD).1 hτj)
          (pathOf_of_mem_pathsB hπ')
      · simp at h

theorem mem_pathsB_length : ∀ {τ : Ty} {π : Path}, PathOf DD τ π → π ∈ pathsB DD π.length τ
  | τ, [], _ => by simp [pathsB]
  | τ, κ :: π, h => by
    cases h with
    | cons _ τj _ _ hf ht hp =>
      simp only [List.length_cons, pathsB, List.mem_cons, List.mem_flatMap]
      refine Or.inr ⟨κ, (mem_facKeys DD).2 hf, ?_⟩
      rw [(tofB_iff DD).2 ht]
      exact List.mem_map.2 ⟨π, mem_pathsB_length hp, rfl⟩

/-- The completeness certificate: at depth `n` the enumeration is stable for every
declared type. -/
def pathsOK (n : ℕ) : Bool :=
  (DD.map (·.name)).all fun τ => pathsB DD n τ == pathsB DD (n + 1) τ

theorem ctorsB_nil_of_undeclared {τ : Ty} (h : τ ∉ DD.map (·.name)) : ctorsB DD τ = [] := by
  unfold ctorsB
  rw [List.flatMap_eq_nil_iff]
  intro d hd
  have : d.name ≠ τ := fun he => h (List.mem_map.2 ⟨d, hd, he⟩)
  simp [this]

theorem facKeys_nil_of_undeclared {τ : Ty} (h : τ ∉ DD.map (·.name)) : facKeys DD τ = [] := by
  unfold facKeys; rw [ctorsB_nil_of_undeclared DD h]; rfl

theorem pathsB_stable {n : ℕ} (hok : pathsOK DD n = true) :
    ∀ k τ, pathsB DD (n + k) τ = pathsB DD n τ := by
  intro k
  induction k with
  | zero => intro τ; rfl
  | succ k ih =>
    intro τ
    by_cases hτ : τ ∈ DD.map (·.name)
    · have hs : pathsB DD n τ = pathsB DD (n + 1) τ := by
        have := List.all_eq_true.1 hok τ hτ; simpa using this
      rw [hs, show n + (k + 1) = (n + k) + 1 by omega]
      simp only [pathsB, ih]
    · rw [show n + (k + 1) = (n + k) + 1 by omega]
      cases n with
      | zero =>
        simp only [pathsB, facKeys_nil_of_undeclared DD hτ, List.flatMap_nil]
      | succ n =>
        simp only [pathsB, facKeys_nil_of_undeclared DD hτ, List.flatMap_nil]

theorem pathsB_mono_eq {n : ℕ} (hok : pathsOK DD n = true) {m : ℕ} (hm : n ≤ m) (τ : Ty) :
    pathsB DD m τ = pathsB DD n τ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact pathsB_stable DD hok k τ

theorem pathsB_sub_succ : ∀ {m : ℕ} {τ : Ty} {π : Path}, π ∈ pathsB DD m τ → π ∈ pathsB DD (m + 1) τ
  | 0, τ, π, h => by simp [pathsB] at h ⊢; exact Or.inl h
  | m + 1, τ, π, h => by
    simp only [pathsB, List.mem_cons, List.mem_flatMap] at h ⊢
    rcases h with h | ⟨κ, hκ, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨κ, hκ, ?_⟩
      split at h
      · rename_i τj _
        obtain ⟨π', hπ', rfl⟩ := List.mem_map.1 h
        exact List.mem_map.2 ⟨π', pathsB_sub_succ hπ', rfl⟩
      · simp at h

theorem pathsB_sub_le {m m' : ℕ} (h : m ≤ m') {τ : Ty} {π : Path} (hπ : π ∈ pathsB DD m τ) :
    π ∈ pathsB DD m' τ := by
  induction h with
  | refl => exact hπ
  | step _ ih => exact pathsB_sub_succ DD ih

/-- Under the certificate, `pathsB n τ` enumerates exactly `paths(τ)`. -/
theorem mem_pathsB_iff {n : ℕ} (hok : pathsOK DD n = true) {τ : Ty} {π : Path} :
    π ∈ pathsB DD n τ ↔ PathOf DD τ π := by
  refine ⟨pathOf_of_mem_pathsB DD, fun h => ?_⟩
  have h₁ := mem_pathsB_length DD h
  rcases Nat.le_total π.length n with hl | hl
  · exact pathsB_sub_le DD hl h₁
  · rwa [pathsB_mono_eq DD hok hl] at h₁

end SoCal.Exec

namespace SoCal.Exec
open SoCal

variable (DD : Decls)

/-! ### `⊢data` (def:wfdecl) -/

/-- Field ordering of one constructor: after the first field of type `τ`, every
field has type `τ`. -/
def orderedB (τ : Ty) (τs : List Ty) : Bool :=
  (τs.dropWhile (· != τ)).all (· == τ)

theorem ordered_of_orderedB {τ : Ty} {τs : List Ty} (h : orderedB τ τs = true) :
    ∃ m ≤ τs.length, (∀ j < m, ∀ hj : j < τs.length, τs[j] ≠ τ) ∧
      (∀ j, m ≤ j → ∀ hj : j < τs.length, τs[j] = τ) := by
  refine ⟨(τs.takeWhile (· != τ)).length, (List.takeWhile_prefix _).length_le, ?_, ?_⟩
  · intro j hj hj'
    have hp := List.takeWhile_prefix (fun x => x != τ) (l := τs)
    have hget : τs[j] = (τs.takeWhile (· != τ))[j] := (List.IsPrefix.getElem hp hj).symm
    have := List.mem_takeWhile_imp (List.getElem_mem hj)
    rw [hget]; simpa using this
  · intro j hj hj'
    have hsplit := List.takeWhile_append_dropWhile (p := fun x => x != τ) (l := τs)
    have hall := List.all_eq_true.1 h
    have hk : j - (τs.takeWhile (· != τ)).length < (τs.dropWhile (· != τ)).length := by
      have := congrArg List.length hsplit; rw [List.length_append] at this; omega
    have hmem := List.getElem_mem hk
    have heq : τs[j] = (τs.dropWhile (· != τ))[j - (τs.takeWhile (· != τ)).length] := by
      have e1 := List.getElem_of_eq hsplit (i := j) (by rw [hsplit]; exact hj')
      rw [← e1, List.getElem_append_right (by omega)]
    rw [heq]; simpa using hall _ hmem

/-- Index of the first declaration named `τ`. -/
def declIdx (τ : Ty) : ℕ := (DD.map (·.name)).idxOf τ

/-- The acyclicity certificate: every field type of declaration `i` other than its own
name is declared, by a declaration of smaller index. -/
def rankB : Bool :=
  (List.range DD.length).all fun i =>
    match DD[i]? with
    | some d => d.ctors.all fun e => e.2.all fun τ' => τ' == d.name || decide (declIdx DD τ' < i)
    | none => true

/-- The whole `⊢data` check. -/
def wfDeclB : Bool :=
  decide (DD.map (·.name)).Nodup && decide (DD.flatMap fun d => d.ctors.map Prod.fst).Nodup &&
  DD.all (fun d => d.ctors.all fun e => e.2.all fun τ' => DD.any (·.name == τ')) &&
  DD.all (fun d => d.ctors.all fun e => orderedB d.name e.2) &&
  rankB DD &&
  DD.all (fun d => !d.ctors.isEmpty)

theorem declIdx_of_mem {i : ℕ} {d : DataDecl} (hnd : (DD.map (·.name)).Nodup) (hd : DD[i]? = some d) :
    declIdx DD d.name = i := by
  unfold declIdx
  have hi : i < DD.length := (List.getElem?_eq_some_iff.1 hd).1
  have hdi : DD[i] = d := (List.getElem?_eq_some_iff.1 hd).2
  have hm : (DD.map (·.name))[i]'(by simpa using hi) = d.name := by simp [hdi]
  rw [← hm]
  exact List.Nodup.idxOf_getElem hnd i _

theorem wfDecl_of_wfDeclB (h : wfDeclB DD = true) : WfDecl DD := by
  simp only [wfDeclB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨hn1, hn2⟩, hcomp⟩, hord⟩, hrank⟩, hinh⟩ := h
  refine ⟨⟨hn1, hn2⟩, ?_, ?_, ?_, ?_⟩
  · intro d hd K τs he τ' hτ'
    obtain ⟨d', hd', h'⟩ := hcomp d hd (K, τs) he τ' hτ'
    exact ⟨d', hd', h'⟩
  · intro d hd K τs he
    exact ordered_of_orderedB (hord d hd (K, τs) he)
  · -- acyclicity: each `Packs` step lowers the declaration index
    have hstep : ∀ τ τ', Packs DD τ τ' → declIdx DD τ' < declIdx DD τ := by
      rintro τ τ' ⟨K, τs, ⟨d, hd, rfl, he⟩, hmem, hne⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      have hr := List.all_eq_true.1 hrank i (List.mem_range.2 hi)
      simp only [List.getElem?_eq_getElem hi] at hr
      have := List.all_eq_true.1 (List.all_eq_true.1 hr (K, τs) he) τ' hmem
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rw [declIdx_of_mem DD hn1 (List.getElem?_eq_getElem hi)]
      exact this.resolve_left hne
    intro τ hc
    have : ∀ a b, Relation.TransGen (Packs DD) a b → declIdx DD b < declIdx DD a := by
      intro a b hab
      induction hab with
      | single h => exact hstep _ _ h
      | tail _ h ih => exact lt_trans (hstep _ _ h) ih
    exact lt_irrefl _ (this τ τ hc)
  · intro d hd; exact hinh d hd

end SoCal.Exec

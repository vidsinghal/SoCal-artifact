/-
Read-back: the value a VWF-Data traversal reads, as a constructor tree `RVal`
(`VWF.value`: the tag the node reads, applied to the values of its factored and then
its self-recursive fields, in field order), and a computed read-back `readV` with
soundness `readV_sound`: a result `(c', v)` yields a traversal from `c` to `c'`
whose value is `v`.
-/
import SoCal.Examples.Exec.Traverse

namespace SoCal.Exec

open SoCal

/-- A value read off the store: a constructor and its fields' values. -/
inductive RVal where
  | node (K : Con) (fields : List RVal)
deriving Repr

mutual
/-- Equality of values, computed. -/
def RVal.beq : RVal → RVal → Bool
  | .node K fs, .node K' fs' => K == K' && RVal.beqList fs fs'
def RVal.beqList : List RVal → List RVal → Bool
  | [], [] => true
  | a :: as, b :: bs => RVal.beq a b && RVal.beqList as bs
  | _, _ => false
end

mutual
theorem RVal.eq_of_beq : ∀ {a b : RVal}, RVal.beq a b = true → a = b
  | .node K fs, .node K' fs', h => by
    simp only [RVal.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, RVal.eq_of_beqList h.2]
theorem RVal.eq_of_beqList : ∀ {as bs : List RVal}, RVal.beqList as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [RVal.beqList, Bool.and_eq_true] at h
    rw [RVal.eq_of_beq h.1, RVal.eq_of_beqList h.2]
  | [], _ :: _, h => by simp [RVal.beqList] at h
  | _ :: _, [], h => by simp [RVal.beqList] at h
end

variable {DD : Decls}

/-- The value a traversal reads. -/
def _root_.SoCal.VWF.value {S : Store} : {ρ : Pos} → {c : Cursor} → {τ : Ty} → {c' : Cursor} →
    VWF DD S ρ c τ c' → RVal
  | _, _, _, _, .data _ _ _ _ K _ _ _ _ _ _ _ _ _ _ _ _ _ _ fac _ _ self =>
    .node K ((List.ofFn fun j => (fac j).value) ++ List.ofFn fun k => (self k).value)

variable (DD)

def facLoopV (tr : Pos → FCur → Ty → Option (FCur × RVal)) (ρ : Pos) (K : Con) (τs : List Ty)
    (τ : Ty) : ℕ → ℕ → FCur → Option (FCur × List RVal)
  | _, 0, d => some (d, [])
  | j, cnt + 1, d => (d.get ⟨K, j + 1⟩).bind fun cj =>
      (tr (ρ.child ⟨K, j + 1⟩) cj (τs.getD j τ)).bind fun gv =>
        (facLoopV tr ρ K τs τ (j + 1) cnt (d.replace ⟨K, j + 1⟩ gv.1)).map fun r => (r.1, gv.2 :: r.2)

def selfLoopV (tr : FCur → Option (FCur × RVal)) : ℕ → FCur → Option (FCur × List RVal)
  | 0, f => some (f, [])
  | k + 1, f => (tr f).bind fun fv => (selfLoopV tr k fv.1).map fun r => (r.1, fv.2 :: r.2)

/-- The traversal of a `τ` value at `ρ` from `c`, with the value it reads. -/
def readV (S : Store) (cd : ℕ) : ℕ → Pos → FCur → Ty → Option (FCur × RVal)
  | 0, _, _, _ => none
  | fuel + 1, ρ, c, τ =>
    (tagAt S ⟨ρ, c.idx⟩).bind fun K =>
    ((ctorsB DD τ).lookup K).bind fun τs =>
    if isCursorB DD cd τ c then
      (facLoopV (readV S cd fuel) ρ K τs τ 0 (numFactored τs τ) c).bind fun r =>
        (selfLoopV (fun f => readV S cd fuel ρ f τ) (τs.length - numFactored τs τ) r.1.tagNext).map
          fun r' => (r'.1, .node K (r.2 ++ r'.2))
    else none

variable {DD}

/-- A sequence with a new first entry. -/
def cons0 {α : Type} (a : α) (f : ℕ → α) : ℕ → α
  | 0 => a
  | i + 1 => f i

theorem facLoopV_sound {S : Store} {tr : Pos → FCur → Ty → Option (FCur × RVal)} {ρ : Pos} {K : Con}
    {τs : List Ty} {τ : Ty}
    (htr : ∀ ρ' c τ' c' v, tr ρ' c τ' = some (c', v) →
      ∃ D : VWF DD S ρ' c.toCursor τ' c'.toCursor, D.value = v) :
    ∀ (cnt j : ℕ) (d : FCur) (r : FCur × List RVal), facLoopV tr ρ K τs τ j cnt d = some r →
      ∃ dS cS gS : ℕ → FCur, dS 0 = d ∧ dS cnt = r.1 ∧ r.2.length = cnt ∧
        ∀ i < cnt, (dS i).get ⟨K, j + i + 1⟩ = some (cS i) ∧
          (∃ D : VWF DD S (ρ.child ⟨K, j + i + 1⟩) (cS i).toCursor (τs.getD (j + i) τ)
            (gS i).toCursor, D.value = r.2.getD i (.node ⟨0⟩ [])) ∧
          dS (i + 1) = (dS i).replace ⟨K, j + i + 1⟩ (gS i)
  | 0, j, d, r, h => by
    simp only [facLoopV, Option.some.injEq] at h; subst h
    exact ⟨fun _ => d, fun _ => d, fun _ => d, rfl, rfl, rfl, fun i hi => by omega⟩
  | cnt + 1, j, d, r, h => by
    simp only [facLoopV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨cj, hcj, ⟨g, v⟩, hg, r', hr', rfl⟩ := h
    obtain ⟨dS, cS, gS, h0, hend, hlen, hstep⟩ := facLoopV_sound htr cnt (j + 1) _ r' hr'
    refine ⟨cons0 d dS, cons0 cj cS, cons0 g gS, rfl, hend, by simp [hlen], ?_⟩
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      exact ⟨hcj, htr _ _ _ _ _ hg, h0⟩
    | succ i =>
      obtain ⟨h1, h2, h3⟩ := hstep i (by omega)
      have e1 : j + (i + 1) = j + 1 + i := by omega
      rw [e1]
      exact ⟨h1, h2, h3⟩

theorem selfLoopV_sound {S : Store} {ρ : Pos} {τ : Ty} {tr : FCur → Option (FCur × RVal)}
    (htr : ∀ c c' v, tr c = some (c', v) → ∃ D : VWF DD S ρ c.toCursor τ c'.toCursor, D.value = v) :
    ∀ (k : ℕ) (f : FCur) (r : FCur × List RVal), selfLoopV tr k f = some r →
      ∃ fS : ℕ → FCur, fS 0 = f ∧ fS k = r.1 ∧ r.2.length = k ∧
        ∀ i < k, ∃ D : VWF DD S ρ (fS i).toCursor τ (fS (i + 1)).toCursor,
          D.value = r.2.getD i (.node ⟨0⟩ [])
  | 0, f, r, h => by
    simp only [selfLoopV, Option.some.injEq] at h; subst h
    exact ⟨fun _ => f, rfl, rfl, rfl, fun i hi => by omega⟩
  | k + 1, f, r, h => by
    simp only [selfLoopV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨f', v⟩, hf', r', hr', rfl⟩ := h
    obtain ⟨fS, h0, hend, hlen, hstep⟩ := selfLoopV_sound htr k f' r' hr'
    refine ⟨cons0 f fS, rfl, hend, by simp [hlen], ?_⟩
    intro i hi
    cases i with
    | zero =>
      show ∃ D : VWF DD S ρ f.toCursor τ (fS 0).toCursor, D.value = v
      rw [h0]; exact htr _ _ _ hf'
    | succ i => exact hstep i (by omega)

theorem ofFn_getD_eq {m : ℕ} {l : List RVal} (hlen : l.length = m) :
    List.ofFn (fun j : Fin m => l.getD j (.node ⟨0⟩ [])) = l := by
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem readV_sound {S : Store} {cd : ℕ} :
    ∀ {fuel : ℕ} {ρ : Pos} {c : FCur} {τ : Ty} {c' : FCur} {v : RVal},
      readV DD S cd fuel ρ c τ = some (c', v) →
      ∃ D : VWF DD S ρ c.toCursor τ c'.toCursor, D.value = v
  | 0, _, _, _, _, _, h => by simp [readV] at h
  | fuel + 1, ρ, c, τ, c', v, h => by
    unfold readV at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨K, hK, τs, hτs, h⟩ := h
    split at h
    · rename_i hcur
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r, hr, r', hr', rfl, rfl⟩ := h
      obtain ⟨dS, cS, gS, h0, hend, hlen, hfac0⟩ :=
        facLoopV_sound (fun ρ' c τ' c' v h => readV_sound h) _ 0 c r hr
      have hfac : ∀ i < numFactored τs τ, (dS i).get ⟨K, i + 1⟩ = some (cS i) ∧
          (∃ D : VWF DD S (ρ.child ⟨K, i + 1⟩) (cS i).toCursor (τs.getD i τ) (gS i).toCursor,
            D.value = r.2.getD i (.node ⟨0⟩ [])) ∧
          dS (i + 1) = (dS i).replace ⟨K, i + 1⟩ (gS i) := by
        intro i hi; have := hfac0 i hi; rw [Nat.zero_add] at this; exact this
      obtain ⟨fS, hf0, hfend, hflen, hself⟩ :=
        selfLoopV_sound (fun c c' v h => readV_sound h) _ _ r' hr'
      obtain ⟨i, s⟩ := c
      have hc := isCursor_of_isCursorB DD cd τ _ hcur
      have hK' := (mem_ctorsB DD).1 (lookup_mem' hτs)
      set m := numFactored τs τ
      rw [FCur.toCursor_mk] at hc
      have hd0 : (dS 0).toCursor = Cursor.mk i fun κ => (s.lookup κ).map FCur.toCursor := by
        rw [h0, FCur.toCursor_mk]
      let D := VWF.data ρ i _ τ K τs m (τs.length - m) (fun j => (dS j).toCursor)
        (fun j => (cS j).toCursor) (fun j => (gS j).toCursor) (fun k => (fS k).toCursor) hc
        (holds_of_tagAt hK) hK' rfl rfl hd0
        (fun j => by
          simp only [Fin.val_castSucc]
          have := (hfac j j.2).1
          rw [FCur.proj_toCursor]
          unfold FCur.proj; rw [this]; simp [FCur.proj])
        (fun j => Classical.choose (hfac j j.2).2.1)
        (fun j => by
          simp only [Fin.val_castSucc, Fin.val_succ]
          rw [(hfac j j.2).2.2, FCur.replace_toCursor])
        (by simp only [Fin.val_zero, Fin.val_last]; rw [hf0, FCur.tagNext_toCursor, ← hend])
        (fun k => Classical.choose (hself k k.2))
      have hDv : D.value = .node K (r.2 ++ r'.2) := by
        simp only [D, VWF.value]
        congr 1
        congr 1
        · conv_rhs => rw [← ofFn_getD_eq hlen]
          congr 1; funext j
          exact Classical.choose_spec (hfac j j.2).2.1
        · conv_rhs => rw [← ofFn_getD_eq hflen]
          congr 1; funext k
          exact Classical.choose_spec (hself k k.2)
      have e : Cursor.mk i (fun κ => (s.lookup κ).map FCur.toCursor) = (FCur.mk i s).toCursor :=
        (FCur.toCursor_mk i s).symm
      rw [← hfend, ← e]
      exact ⟨D, hDv⟩
    · simp at h

end SoCal.Exec

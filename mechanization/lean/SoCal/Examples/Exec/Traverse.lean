/-
Finite location maps, `M`-resolution, store reads and value traversal for the
interpreter. `trav` computes the end cursor of a traversal (VWF-Data) over a store;
`trav_sound` builds the `VWF` derivation from a successful run of it.
-/
import SoCal.Examples.Exec.Env
import SoCal.Store

namespace SoCal.Exec

open SoCal

/-! ### Location maps -/

/-- `M` as an association list from locations to finite cursors. -/
abbrev MEnvL := List (Loc × FCur)

def MEnvL.i (M : MEnvL) : MEnv := fun l => (M.lookup l).map FCur.toCursor

theorem MEnvL.i_cons (M : MEnvL) (l : Loc) (c : FCur) :
    MEnvL.i ((l, c) :: M) = Function.update M.i l (some c.toCursor) := by
  funext l'
  by_cases h : l' = l
  · subst h; simp [MEnvL.i]
  · rw [Function.update_of_ne h]
    simp only [MEnvL.i, List.lookup_cons, beq_false_of_ne h]

/-- `M ∪ {l_h ↦ c_h}`, the later entries winning. -/
def extendL (M : MEnvL) (es : List (Loc × FCur)) : MEnvL := es.reverse ++ M

theorem extendL_i : ∀ (M : MEnvL) (es : List (Loc × FCur)),
    (extendL M es).i = M.i.extendList (es.map fun e => (e.1, e.2.toCursor))
  | M, [] => by simp [extendL, MEnv.extendList]
  | M, (l, c) :: es => by
    simp only [List.map_cons, MEnv.extendList]
    rw [← MEnvL.i_cons, ← extendL_i]
    simp [extendL]

/-! ### Resolution -/

variable (DD : Decls)

/-- `M(l)` (def:mresolve), searched. -/
def mresB (Θ : ThetaL) (M : MEnvL) (l : Loc) : Option FCur :=
  M.findSome? fun e =>
    if e.1.atom = l.atom ∧ e.1.pos.region = l.pos.region then
      (strip e.1.pos.path l.pos.path).bind fun π₁ =>
      (tyAt DD Θ e.1.pos).bind fun τ₀ =>
      if pathOfB DD τ₀ π₁ then (M.lookup e.1).bind fun c₀ => c₀.proj π₁ else none
    else none

theorem mres_of_mresB {Θ : ThetaL} {M : MEnvL} {l : Loc} {c : FCur} (h : mresB DD Θ M l = some c) :
    MRes DD Θ.i M.i l c.toCursor := by
  obtain ⟨e, -, he⟩ := List.exists_of_findSome?_eq_some h
  split at he
  · rename_i hal
    simp only [Option.bind_eq_some_iff] at he
    obtain ⟨π₁, hπ₁, τ₀, hτ₀, he⟩ := he
    split at he
    · rename_i hpath
      obtain ⟨c₀, hc₀, hproj⟩ := Option.bind_eq_some_iff.1 he
      obtain ⟨τR, hR, hτ⟩ := (tyAt_eq_some DD).1 hτ₀
      have hkey : (⟨l.atom, ⟨l.pos.region, e.1.pos.path⟩⟩ : Loc) = e.1 := by
        rw [← hal.1, ← hal.2]
      refine ⟨e.1.pos.path, π₁, τR, τ₀, c₀.toCursor, ?_, strip_eq_some.1 hπ₁, hal.2 ▸ hR, hτ,
        (pathOfB_iff DD).1 hpath, ?_⟩
      · rw [hkey]; simp [MEnvL.i, hc₀]
      · rw [FCur.proj_toCursor, hproj]; rfl
    · simp at he
  · simp at he

/-! ### Store reads -/

/-- The tag the store holds at an address. -/
def tagAt (S : Store) (a : Addr) : Option Con := (S.find? (·.1 == a)).map (·.2)

theorem holds_of_tagAt {S : Store} {ρ : Pos} {i : ℕ} {K : Con} (h : tagAt S ⟨ρ, i⟩ = some K) :
    Holds S ρ i K := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some he
  have ha : e.1 = ⟨ρ, i⟩ := by simpa using List.find?_some he
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hmem
  refine ⟨n, ?_⟩
  rw [hn]; obtain ⟨a, K'⟩ := e; simp only at ha; subst ha; rfl

/-! ### Traversal -/

/-- The factored fields `j+1 … j+cnt` of a node with tag `K`, from cursor `d`: returns
the cursor after them and the start cursors `c_j` of their traversals. -/
def facLoop (tr : Pos → FCur → Ty → Option FCur) (ρ : Pos) (K : Con) (τs : List Ty) (τ : Ty) :
    ℕ → ℕ → FCur → Option (FCur × List FCur)
  | _, 0, d => some (d, [])
  | j, cnt + 1, d => (d.get ⟨K, j + 1⟩).bind fun cj =>
      (tr (ρ.child ⟨K, j + 1⟩) cj (τs.getD j τ)).bind fun g =>
        (facLoop tr ρ K τs τ (j + 1) cnt (d.replace ⟨K, j + 1⟩ g)).map fun r => (r.1, cj :: r.2)

/-- `k` self-recursive fields from cursor `f`: returns the end cursor and the start
cursors `f_0 … f_{k-1}`. -/
def selfLoop (tr : FCur → Option FCur) : ℕ → FCur → Option (FCur × List FCur)
  | 0, f => some (f, [])
  | k + 1, f => (tr f).bind fun f' => (selfLoop tr k f').map fun r => (r.1, f :: r.2)

/-- The end cursor of the traversal of a `τ` value at `ρ` from cursor `c`, with fuel
bounding the nesting depth; `cd` bounds the cursor depth for the `IsCursor` check. -/
def trav (S : Store) (cd : ℕ) : ℕ → Pos → FCur → Ty → Option FCur
  | 0, _, _, _ => none
  | fuel + 1, ρ, c, τ =>
    (tagAt S ⟨ρ, c.idx⟩).bind fun K =>
    ((ctorsB DD τ).lookup K).bind fun τs =>
    if isCursorB DD cd τ c then
      (facLoop (trav S cd fuel) ρ K τs τ 0 (numFactored τs τ) c).bind fun r =>
        (selfLoop (fun f => trav S cd fuel ρ f τ) (τs.length - numFactored τs τ) r.1.tagNext).map
          (·.1)
    else none

variable {DD}

/-- What `facLoop` computed, as the sequences VWF-Data and D-Case quantify. -/
theorem facLoop_sound {S : Store} {tr : Pos → FCur → Ty → Option FCur} {ρ : Pos} {K : Con}
    {τs : List Ty} {τ : Ty}
    (htr : ∀ ρ' c τ' c', tr ρ' c τ' = some c' → Nonempty (VWF DD S ρ' c.toCursor τ' c'.toCursor)) :
    ∀ (cnt j : ℕ) (d : FCur) (r : FCur × List FCur), facLoop tr ρ K τs τ j cnt d = some r →
      ∃ dS cS gS : ℕ → FCur, dS 0 = d ∧ dS cnt = r.1 ∧ r.2.length = cnt ∧
        (∀ i < cnt, r.2.getD i (.mk 0 []) = cS i) ∧
        ∀ i < cnt, (dS i).get ⟨K, j + i + 1⟩ = some (cS i) ∧
          Nonempty (VWF DD S (ρ.child ⟨K, j + i + 1⟩) (cS i).toCursor (τs.getD (j + i) τ)
            (gS i).toCursor) ∧
          dS (i + 1) = (dS i).replace ⟨K, j + i + 1⟩ (gS i)
  | 0, j, d, r, h => by
    simp only [facLoop, Option.some.injEq] at h; subst h
    exact ⟨fun _ => d, fun _ => d, fun _ => d, rfl, rfl, rfl, fun i hi => by omega,
      fun i hi => by omega⟩
  | cnt + 1, j, d, r, h => by
    simp only [facLoop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨cj, hcj, g, hg, r', hr', rfl⟩ := h
    obtain ⟨dS, cS, gS, h0, hend, hlen, hget, hstep⟩ := facLoop_sound htr cnt (j + 1) _ r' hr'
    refine ⟨fun i => if i = 0 then d else dS (i - 1), fun i => if i = 0 then cj else cS (i - 1),
      fun i => if i = 0 then g else gS (i - 1), by simp, by simp [hend], by simp [hlen], ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp
      | succ i => simpa using hget i (by omega)
    · intro i hi
      cases i with
      | zero =>
        simp only [ite_true, Nat.add_zero, Nat.add_sub_cancel, show (0 + 1 = 0) = False by simp,
          ite_false]
        exact ⟨hcj, htr _ _ _ _ hg, by rw [h0]⟩
      | succ i =>
        obtain ⟨h1, h2, h3⟩ := hstep i (by omega)
        have e1 : j + (i + 1) = j + 1 + i := by omega
        simp only [show (i + 1 = 0) = False by simp, ite_false, Nat.add_sub_cancel,
          show (i + 1 + 1 = 0) = False by simp, e1]
        exact ⟨h1, h2, h3⟩

/-- What `selfLoop` computed. -/
theorem selfLoop_sound {S : Store} {ρ : Pos} {τ : Ty} {tr : FCur → Option FCur}
    (htr : ∀ c c', tr c = some c' → Nonempty (VWF DD S ρ c.toCursor τ c'.toCursor)) :
    ∀ (k : ℕ) (f : FCur) (r : FCur × List FCur), selfLoop tr k f = some r →
      ∃ fS : ℕ → FCur, fS 0 = f ∧ fS k = r.1 ∧ r.2.length = k ∧
        (∀ i < k, r.2.getD i (.mk 0 []) = fS i) ∧
        ∀ i < k, Nonempty (VWF DD S ρ (fS i).toCursor τ (fS (i + 1)).toCursor)
  | 0, f, r, h => by
    simp only [selfLoop, Option.some.injEq] at h; subst h
    exact ⟨fun _ => f, rfl, rfl, rfl, fun i hi => by omega, fun i hi => by omega⟩
  | k + 1, f, r, h => by
    simp only [selfLoop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f', hf', r', hr', rfl⟩ := h
    obtain ⟨fS, h0, hend, hlen, hget, hstep⟩ := selfLoop_sound htr k f' r' hr'
    refine ⟨fun i => if i = 0 then f else fS (i - 1), by simp, by simp [hend], by simp [hlen],
      ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp
      | succ i => simpa using hget i (by omega)
    · intro i hi
      cases i with
      | zero => simpa [h0] using htr _ _ hf'
      | succ i => simpa using hstep i (by omega)

/-- The VWF-Data instance a node's sequences give. -/
theorem vwf_node {S : Store} {ρ : Pos} {i : ℕ} {s : List (Key × FCur)} {τ : Ty} {K : Con}
    {τs : List Ty} {m p : ℕ} (dS cS gS fS : ℕ → FCur)
    (hc : IsCursor DD τ (FCur.mk i s).toCursor) (hread : Holds S ρ i K)
    (hK : InCtors DD τ K τs) (hm : m = numFactored τs τ) (hp : p = τs.length - m)
    (h0 : dS 0 = .mk i s)
    (hfac : ∀ j < m, (dS j).get ⟨K, j + 1⟩ = some (cS j) ∧
      Nonempty (VWF DD S (ρ.child ⟨K, j + 1⟩) (cS j).toCursor (τs.getD j τ) (gS j).toCursor) ∧
      dS (j + 1) = (dS j).replace ⟨K, j + 1⟩ (gS j))
    (hf0 : fS 0 = (dS m).tagNext)
    (hself : ∀ k < p, Nonempty (VWF DD S ρ (fS k).toCursor τ (fS (k + 1)).toCursor)) :
    Nonempty (VWF DD S ρ (FCur.mk i s).toCursor τ (fS p).toCursor) := by
  have hc' := hc
  rw [FCur.toCursor_mk] at hc' ⊢
  refine ⟨VWF.data ρ i _ τ K τs m p (fun j => (dS j).toCursor) (fun j => (cS j).toCursor)
    (fun j => (gS j).toCursor) (fun k => (fS k).toCursor) hc' hread hK hm hp ?_ ?_
    (fun j => Classical.choice (hfac j j.2).2.1) ?_ ?_ (fun k => Classical.choice (hself k k.2))⟩
  · simp [h0, FCur.toCursor_mk]
  · intro j
    simp only [Fin.val_castSucc, FCur.proj_toCursor, FCur.proj, FCur.get] at *
    rw [(hfac j j.2).1]; rfl
  · intro j
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [(hfac j j.2).2.2, FCur.replace_toCursor]
  · simp [hf0, FCur.tagNext_toCursor]

theorem trav_sound {S : Store} {cd : ℕ} :
    ∀ {fuel : ℕ} {ρ : Pos} {c : FCur} {τ : Ty} {c' : FCur}, trav DD S cd fuel ρ c τ = some c' →
      Nonempty (VWF DD S ρ c.toCursor τ c'.toCursor)
  | 0, _, _, _, _, h => by simp [trav] at h
  | fuel + 1, ρ, c, τ, c', h => by
    unfold trav at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨K, hK, τs, hτs, h⟩ := h
    split at h
    · rename_i hcur
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, r', hr', rfl⟩ := h
      obtain ⟨dS, cS, gS, h0, hend, -, -, hfac⟩ :=
        facLoop_sound (fun ρ' c τ' c' h => trav_sound h) _ 0 c r hr
      obtain ⟨fS, hf0, hfend, -, -, hself⟩ :=
        selfLoop_sound (fun c c' h => trav_sound h) _ _ r' hr'
      obtain ⟨i, s⟩ := c
      rw [← hfend]
      exact vwf_node dS cS gS fS (isCursor_of_isCursorB DD cd τ _ hcur)
        (holds_of_tagAt hK) ((mem_ctorsB DD).1 (lookup_mem' hτs)) rfl rfl h0
        (fun j hj => by simpa using hfac j hj) (by rw [hf0, hend]) hself
    · simp at h

end SoCal.Exec

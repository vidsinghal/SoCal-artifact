/-
Trace skeletons: a trace with every key sent through `f` and every write's
installed observation erased. `W`, `W_all`, `FirstRead` and `MustAgree` read
only the keys of a trace, so derivations whose trace sets have the same
skeleton agree on all four (lem:mustagree-rename).
-/
import SoCal.Results.ShapeCore

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- An event with its key sent through `f` and its observation erased. -/
def AEvent.skel (f : Pos → Pos) : AEvent → AEvent
  | .read q => .read (f q)
  | .write q _ => .write (f q) .phi

theorem AEvent.key_skel (f : Pos → Pos) (ev : AEvent) : (ev.skel f).key = f ev.key := by
  cases ev <;> rfl

/-- The skeleton of a set of traces. -/
def trSkel (f : Pos → Pos) (T : Set (List (Set AEvent))) : Set (List (Set AEvent)) :=
  List.map (Set.image (AEvent.skel f)) '' T

theorem write_mem_skel {f : Pos → Pos} {b : Set AEvent} {q : Pos} {o : Obs} :
    AEvent.write q o ∈ AEvent.skel f '' b ↔ o = .phi ∧ ∃ q' o', AEvent.write q' o' ∈ b ∧ f q' = q := by
  constructor
  · rintro ⟨ev, hev, he⟩
    cases ev with
    | read _ => simp [AEvent.skel] at he
    | write q' o' =>
      simp only [AEvent.skel, AEvent.write.injEq] at he
      exact ⟨he.2.symm, q', o', hev, he.1⟩
  · rintro ⟨rfl, q', o', h, rfl⟩
    exact ⟨_, h, rfl⟩

theorem read_mem_skel {f : Pos → Pos} {b : Set AEvent} {q : Pos} :
    AEvent.read q ∈ AEvent.skel f '' b ↔ ∃ q', AEvent.read q' ∈ b ∧ f q' = q := by
  constructor
  · rintro ⟨ev, hev, he⟩
    cases ev with
    | read q' => simp only [AEvent.skel, AEvent.read.injEq] at he; exact ⟨q', hev, he⟩
    | write _ _ => simp [AEvent.skel] at he
  · rintro ⟨q', h, rfl⟩
    exact ⟨_, h, rfl⟩

/-- `W` of a skeleton is the image of `W`. -/
theorem tracesW_skel (f : Pos → Pos) (T : Set (List (Set AEvent))) :
    tracesW (trSkel f T) = f '' tracesW T := by
  ext q
  simp only [tracesW, trSkel, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, _, hb, o, hw⟩
    obtain ⟨b, hbt, rfl⟩ := List.mem_map.1 hb
    obtain ⟨-, q', o', hw', rfl⟩ := write_mem_skel.1 hw
    exact ⟨q', ⟨t, ht, b, hbt, o', hw'⟩, rfl⟩
  · rintro ⟨q', ⟨t, ht, b, hbt, o', hw'⟩, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, _, List.mem_map_of_mem hbt, .phi, write_mem_skel.2 ⟨rfl, q', o', hw', rfl⟩⟩

theorem tracesW_skel_id (T : Set (List (Set AEvent))) : tracesW (trSkel id T) = tracesW T := by
  rw [tracesW_skel, Set.image_id]

theorem tracesWall_skel_id (T : Set (List (Set AEvent))) : tracesWall (trSkel id T) = tracesWall T := by
  ext q
  simp only [tracesWall, trSkel, Set.mem_image, Set.mem_setOf_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun t _ => ⟨fun ⟨_, hb, o, hw⟩ => ?_, fun ⟨b, hbt, o, hw⟩ => ?_⟩
  · obtain ⟨b, hbt, rfl⟩ := List.mem_map.1 hb
    obtain ⟨-, q', o', hw', rfl⟩ := write_mem_skel.1 hw
    exact ⟨b, hbt, o', hw'⟩
  · exact ⟨_, List.mem_map_of_mem hbt, .phi, write_mem_skel.2 ⟨rfl, q, o, hw, rfl⟩⟩

/-- `FirstRead` of a skeleton under an injective key map is the image. -/
theorem tracesFirstRead_skel {f : Pos → Pos} (hf : Function.Injective f) (T : Set (List (Set AEvent))) :
    tracesFirstRead (trSkel f T) = f '' tracesFirstRead T := by
  ext q
  simp only [tracesFirstRead, trSkel, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, i, hi, hr, hbefore⟩
    have hi' : i < t.length := by simpa using hi
    rw [List.getElem_map] at hr
    obtain ⟨q', hr', rfl⟩ := read_mem_skel.1 hr
    refine ⟨q', ⟨t, ht, i, hi', hr', fun j hj ev hev he => ?_⟩, rfl⟩
    have := hbefore j hj (ev.skel f) (by rw [List.getElem_map]; exact ⟨ev, hev, rfl⟩)
    exact this (by rw [AEvent.key_skel, he])
  · rintro ⟨q', ⟨t, ht, i, hi, hr, hbefore⟩, rfl⟩
    refine ⟨_, ⟨t, ht, rfl⟩, i, by simpa using hi, ?_, fun j hj ev hev he => ?_⟩
    · rw [List.getElem_map]; exact read_mem_skel.2 ⟨q', hr, rfl⟩
    · rw [List.getElem_map] at hev
      obtain ⟨ev', hev', rfl⟩ := hev
      rw [AEvent.key_skel] at he
      exact hbefore j (by simpa using hj) ev' hev' (hf he)

theorem tracesFirstRead_skel_id (T : Set (List (Set AEvent))) :
    tracesFirstRead (trSkel id T) = tracesFirstRead T := by
  rw [tracesFirstRead_skel Function.injective_id, Set.image_id]

/-! ### Skeletons through the trace constructors -/

theorem trSkel_pre_congr {f : Pos → Pos} {T T' : Set (List (Set AEvent))} (h : trSkel f T = trSkel f T')
    {pre pre' : List (Set AEvent)} (hp : pre.map (Set.image (AEvent.skel f)) = pre'.map (Set.image (AEvent.skel f))) :
    trSkel f {t | ∃ t' ∈ T, t = pre ++ t'} = trSkel f {t | ∃ t' ∈ T', t = pre' ++ t'} := by
  have key : ∀ (T T' : Set (List (Set AEvent))) (pre pre' : List (Set AEvent)),
      trSkel f T = trSkel f T' → pre.map (Set.image (AEvent.skel f)) = pre'.map (Set.image (AEvent.skel f)) →
      trSkel f {t | ∃ t' ∈ T, t = pre ++ t'} ⊆ trSkel f {t | ∃ t' ∈ T', t = pre' ++ t'} := by
    rintro T T' pre pre' h hp _ ⟨_, ⟨t', ht', rfl⟩, rfl⟩
    obtain ⟨u, hu, hue⟩ : List.map (Set.image (AEvent.skel f)) t' ∈ trSkel f T' := h ▸ ⟨t', ht', rfl⟩
    exact ⟨pre' ++ u, ⟨u, hu, rfl⟩, by rw [List.map_append, List.map_append, hp, hue]⟩
  exact Set.Subset.antisymm (key T T' pre pre' h hp) (key T' T pre' pre h.symm hp.symm)

theorem trSkel_append_congr {f : Pos → Pos} {T₁ T₁' T₂ T₂' : Set (List (Set AEvent))}
    (h₁ : trSkel f T₁ = trSkel f T₁') (h₂ : trSkel f T₂ = trSkel f T₂') :
    trSkel f {t | ∃ t₁ ∈ T₁, ∃ t₂ ∈ T₂, t = t₁ ++ t₂} = trSkel f {t | ∃ t₁ ∈ T₁', ∃ t₂ ∈ T₂', t = t₁ ++ t₂} := by
  have key : ∀ (T₁ T₁' T₂ T₂' : Set (List (Set AEvent))), trSkel f T₁ = trSkel f T₁' →
      trSkel f T₂ = trSkel f T₂' →
      trSkel f {t | ∃ t₁ ∈ T₁, ∃ t₂ ∈ T₂, t = t₁ ++ t₂} ⊆ trSkel f {t | ∃ t₁ ∈ T₁', ∃ t₂ ∈ T₂', t = t₁ ++ t₂} := by
    rintro T₁ T₁' T₂ T₂' h₁ h₂ _ ⟨_, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, rfl⟩
    obtain ⟨u₁, hu₁, he₁⟩ : List.map (Set.image (AEvent.skel f)) t₁ ∈ trSkel f T₁' := h₁ ▸ ⟨t₁, ht₁, rfl⟩
    obtain ⟨u₂, hu₂, he₂⟩ : List.map (Set.image (AEvent.skel f)) t₂ ∈ trSkel f T₂' := h₂ ▸ ⟨t₂, ht₂, rfl⟩
    exact ⟨u₁ ++ u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, by rw [List.map_append, List.map_append, he₁, he₂]⟩
  exact Set.Subset.antisymm (key _ _ _ _ h₁ h₂) (key _ _ _ _ h₁.symm h₂.symm)

theorem trSkel_iUnion {f : Pos → Pos} {ι : Type} (T : ι → Set (List (Set AEvent))) :
    trSkel f (⋃ i, T i) = ⋃ i, trSkel f (T i) := by
  ext t
  simp only [trSkel, Set.mem_image, Set.mem_iUnion]
  exact ⟨fun ⟨u, ⟨i, hu⟩, he⟩ => ⟨i, u, hu, he⟩, fun ⟨i, u, hu, he⟩ => ⟨u, ⟨i, hu⟩, he⟩⟩

/-- Erasing a region's events commutes with a key map that sends exactly that
region's positions to the image region's. -/
theorem trSkel_erase {f : Pos → Pos} {R R' : Region} {T : Set (List (Set AEvent))}
    (hf : ∀ t ∈ T, ∀ blk ∈ t, ∀ ev ∈ blk, ((f (AEvent.key ev)).region = R' ↔ (AEvent.key ev).region = R)) :
    trSkel f {t | ∃ t' ∈ T, t = traceErase R t'} = {u | ∃ u' ∈ trSkel f T, u = traceErase R' u'} := by
  have hblk : ∀ t' ∈ T, (traceErase R t').map (Set.image (AEvent.skel f)) =
      traceErase R' (t'.map (Set.image (AEvent.skel f))) := by
    intro t' ht'
    simp only [traceErase, List.map_map]
    refine List.map_congr_left fun blk hb => ?_
    ext ev
    simp only [Function.comp_apply, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨ev₀, ⟨h₀, hr⟩, rfl⟩
      exact ⟨⟨ev₀, h₀, rfl⟩, by rw [AEvent.key_skel]; exact fun h => hr ((hf t' ht' blk hb ev₀ h₀).1 h)⟩
    · rintro ⟨⟨ev₀, h₀, rfl⟩, hr⟩
      exact ⟨ev₀, ⟨h₀, fun h => hr (by rw [AEvent.key_skel]; exact (hf t' ht' blk hb ev₀ h₀).2 h)⟩, rfl⟩
  ext u
  constructor
  · rintro ⟨_, ⟨t', ht', rfl⟩, rfl⟩
    exact ⟨_, ⟨t', ht', rfl⟩, hblk t' ht'⟩
  · rintro ⟨_, ⟨t', ht', rfl⟩, rfl⟩
    exact ⟨_, ⟨t', ht', rfl⟩, hblk t' ht'⟩

theorem trSkel_singleton (f : Pos → Pos) (t : List (Set AEvent)) :
    trSkel f {t} = {t.map (Set.image (AEvent.skel f))} := Set.image_singleton

/-- A write block's skeleton does not see which atom the write installs. -/
theorem skel_descWrites (f : Pos → Pos) (ρ : Pos) (L L' : Atom) :
    AEvent.skel f '' descWrites (DD := DD) (Θ := Θ) ρ L = AEvent.skel f '' descWrites (DD := DD) (Θ := Θ) ρ L' := by
  ext ev
  constructor <;> rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩ <;> exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩

theorem skel_famWritesLoc (f : Pos → Pos) (R : Region) (L L' : Atom) :
    AEvent.skel f '' famWritesLoc (DD := DD) (Θ := Θ) R L = AEvent.skel f '' famWritesLoc (DD := DD) (Θ := Θ) R L' := by
  ext ev
  constructor <;> rintro ⟨_, ⟨π, hπ, rfl⟩, rfl⟩ <;> exact ⟨_, ⟨π, hπ, rfl⟩, rfl⟩

theorem skel_write_single (f : Pos → Pos) (q : Pos) (o o' : Obs) :
    AEvent.skel f '' ({.write q o} : Set AEvent) = AEvent.skel f '' {.write q o'} := by
  simp [AEvent.skel]

/-! ### Casts -/

theorem HasType.traces_cast {J J' : Judg} (h : J = J') (D : HasType DD FD Θ J) :
    (HasType.cast h D).traces = D.traces := by subst h; rfl

theorem PatType.traces_cast {J J' : PJudg} (h : J = J') (D : PatType DD FD Θ J) :
    (PatType.cast h D).traces = D.traces := by subst h; rfl

theorem HasType.mustAgree_cast {J J' : Judg} (h : J = J') (D : HasType DD FD Θ J) :
    (HasType.cast h D).mustAgree = D.mustAgree := by subst h; rfl

theorem PatType.mustAgree_cast {J J' : PJudg} (h : J = J') (D : PatType DD FD Θ J) :
    (PatType.mustAgree (PatType.cast h D)) = D.mustAgree := by subst h; rfl

/-- The root of a rewritten derivation built by a rule and cast to the
rewritten judgment corresponds to the original root when its rule and
children do. -/
theorem DNode.Corr.root_cast {fe : Judg → Judg} {fp : PJudg → PJudg} {Θ' : Theta} {J : Judg}
    {D : HasType DD FD Θ J} {Jn : Judg} {Dn : HasType DD FD Θ' Jn} (h : Jn = fe J)
    (hr : (DNode.e _ J D).rule = (DNode.e _ Jn Dn).rule)
    (hl : (DNode.e _ J D).children.length = (DNode.e _ Jn Dn).children.length)
    (hc : ∀ i (h : i < (DNode.e _ J D).children.length) (h' : i < (DNode.e _ Jn Dn).children.length),
      DNode.Corr fe fp (DNode.e _ J D).children[i] (DNode.e _ Jn Dn).children[i]) :
    DNode.Corr fe fp (DNode.e _ J D) (DNode.e _ (fe J) (HasType.cast h Dn)) :=
  DNode.Corr.cast_right h (DNode.Corr.of_children hr h hl hc)

theorem DNode.Corr.proot_cast {fe : Judg → Judg} {fp : PJudg → PJudg} {Θ' : Theta} {J : PJudg}
    {D : PatType DD FD Θ J} {Jn : PJudg} {Dn : PatType DD FD Θ' Jn} (h : Jn = fp J)
    (hr : (DNode.p _ J D).rule = (DNode.p _ Jn Dn).rule)
    (hl : (DNode.p _ J D).children.length = (DNode.p _ Jn Dn).children.length)
    (hc : ∀ i (h : i < (DNode.p _ J D).children.length) (h' : i < (DNode.p _ Jn Dn).children.length),
      DNode.Corr fe fp (DNode.p _ J D).children[i] (DNode.p _ Jn Dn).children[i]) :
    DNode.Corr fe fp (DNode.p _ J D) (DNode.p _ (fp J) (PatType.cast h Dn)) :=
  DNode.Corr.pcast_right h (DNode.Corr.of_children hr h hl hc)

end SoCal

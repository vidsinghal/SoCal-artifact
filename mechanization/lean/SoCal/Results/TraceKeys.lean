/-
Traces and `MustAgree` are read off a derivation's keyed shape.

A derivation's traces (def:aenv-traces) are built from its rule tree and, at
each node, the node's own key (`DNode.key`) together with the key sets its
rule writes (a region family, `famKeys`, or a descendant set, `descKeys`).
So two derivations of corresponding keyed shape (`DNode.ShapeK f`) have
corresponding trace skeletons, provided `f` carries each family and
descendant set the first derivation writes onto the one the second writes
(`DNode.KCompat`). `MustAgree` (def:mustagree) is then contained in the image
of the first one's; at `f = id` the two are equal.

This is the relation lem:mustagree-rename states for its renamings, and the
one lem:preservation-ap's agreement paragraph reads for each transformation
the D-App reduct's derivation is built by.
-/
import SoCal.Results.TraceSkel
import SoCal.Results.Traces

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ Θ' : Theta}

/-! ### Traces and `MustAgree` of a node -/

def DNode.traces : DNode DD FD → Set (List (Set AEvent))
  | .e _ _ D => D.traces
  | .p _ _ D => D.traces

def DNode.mustAgree : DNode DD FD → Set Pos
  | .e _ _ D => D.mustAgree
  | .p _ _ D => D.mustAgree

/-! ### The key sets a node's rule writes correspond -/

/-- At corresponding nodes `m` (of the first derivation) and `m'` (of the
second): where `m` writes a region family or a descendant set, `f` carries that
key set, read at `m`'s `Θ`, onto the one written at the corresponding key,
read at `m'`'s `Θ`; and where `m` is a T-LetRegion node at region `R`, `f`
sends the positions of `R` to positions of `m'`'s region, and no other key an
event of its body names there, so that erasing `R`'s events commutes with `f`
(region-allocation extension: each node reads its own `Θ`, and T-LetRegion's
traces erase its region). -/
def DNode.NodeCompat (f : Pos → Pos) (m m' : DNode DD FD) : Prop :=
  (∀ R, m.rule = .tStart → m.key = some ⟨R, []⟩ →
    f '' famKeys DD m.theta R = famKeys DD m'.theta (f ⟨R, []⟩).region) ∧
  (∀ ρ, (m.rule = .tAdvTags ∨ m.rule = .tAfter ∨ m.rule = .tData) → m.key = some ρ →
    f '' descKeys DD m.theta ρ = descKeys DD m'.theta (f ρ)) ∧
  (∀ R, m.rule = .tRegion → m.key = some ⟨R, []⟩ →
    (∀ q, q.region = R → (f q).region = (f ⟨R, []⟩).region) ∧
    ∀ c ∈ m.children, ∀ t ∈ c.traces, ∀ blk ∈ t, ∀ ev ∈ blk,
      (f (AEvent.key ev)).region = (f ⟨R, []⟩).region → (AEvent.key ev).region = R)

/-- `NodeCompat` at every pair of corresponding nodes. -/
def DNode.KCompat (f : Pos → Pos) (n n' : DNode DD FD) : Prop :=
  ∀ a m m', n.subAt a = some m → n'.subAt a = some m' → DNode.NodeCompat f m m'

theorem DNode.KCompat.root {f : Pos → Pos} {n n' : DNode DD FD} (h : DNode.KCompat f n n') :
    DNode.NodeCompat f n n' := h [] n n' rfl rfl

theorem DNode.KCompat.child {f : Pos → Pos} {n n' c c' : DNode DD FD} (h : DNode.KCompat f n n')
    {i : ℕ} (hc : n.children[i]? = some c) (hc' : n'.children[i]? = some c') :
    DNode.KCompat f c c' := fun a m m' hm hm' =>
  h (i :: a) m m' (by simp [DNode.subAt, hc, hm]) (by simp [DNode.subAt, hc', hm'])

/-- Under `id`, compatibility holds wherever corresponding nodes have one `Θ`. -/
theorem DNode.KCompat.id_of_theta {n n' : DNode DD FD}
    (h : ∀ a m m', n.subAt a = some m → n'.subAt a = some m' → m'.theta = m.theta) :
    DNode.KCompat id n n' := fun a m m' hm hm' => by
  have e := h a m m' hm hm'
  exact ⟨fun _ _ _ => by simp [e], fun _ _ _ => by simp [e],
    fun _ _ _ => ⟨fun _ h => h, fun _ _ _ _ _ _ _ _ h => h⟩⟩

theorem DNode.KCompat.id (n : DNode DD FD) : DNode.KCompat id n n :=
  DNode.KCompat.id_of_theta fun a m m' hm hm' => by rw [hm] at hm'; cases hm'; rfl

/-! ### Skeleton algebra with two key maps -/

theorem trSkel_pre_congr₂ {f g : Pos → Pos} {T T' : Set (List (Set AEvent))}
    (h : trSkel g T' = trSkel f T) {pre pre' : List (Set AEvent)}
    (hp : pre'.map (Set.image (AEvent.skel g)) = pre.map (Set.image (AEvent.skel f))) :
    trSkel g {t | ∃ t' ∈ T', t = pre' ++ t'} = trSkel f {t | ∃ t' ∈ T, t = pre ++ t'} := by
  ext u
  constructor
  · rintro ⟨_, ⟨t', ht', rfl⟩, rfl⟩
    obtain ⟨v, hv, hve⟩ : List.map (Set.image (AEvent.skel g)) t' ∈ trSkel f T := h ▸ ⟨t', ht', rfl⟩
    exact ⟨pre ++ v, ⟨v, hv, rfl⟩, by rw [List.map_append, List.map_append, hp, hve]⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨v, hv, hve⟩ : List.map (Set.image (AEvent.skel f)) t ∈ trSkel g T' := h.symm ▸ ⟨t, ht, rfl⟩
    exact ⟨pre' ++ v, ⟨v, hv, rfl⟩, by rw [List.map_append, List.map_append, hp, hve]⟩

theorem trSkel_append_congr₂ {f g : Pos → Pos} {T₁ T₁' T₂ T₂' : Set (List (Set AEvent))}
    (h₁ : trSkel g T₁' = trSkel f T₁) (h₂ : trSkel g T₂' = trSkel f T₂) :
    trSkel g {t | ∃ t₁ ∈ T₁', ∃ t₂ ∈ T₂', t = t₁ ++ t₂} = trSkel f {t | ∃ t₁ ∈ T₁, ∃ t₂ ∈ T₂, t = t₁ ++ t₂} := by
  ext u
  constructor
  · rintro ⟨_, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, rfl⟩
    obtain ⟨v₁, hv₁, he₁⟩ : List.map (Set.image (AEvent.skel g)) t₁ ∈ trSkel f T₁ := h₁ ▸ ⟨t₁, ht₁, rfl⟩
    obtain ⟨v₂, hv₂, he₂⟩ : List.map (Set.image (AEvent.skel g)) t₂ ∈ trSkel f T₂ := h₂ ▸ ⟨t₂, ht₂, rfl⟩
    exact ⟨v₁ ++ v₂, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, by rw [List.map_append, List.map_append, he₁, he₂]⟩
  · rintro ⟨_, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, rfl⟩
    obtain ⟨v₁, hv₁, he₁⟩ : List.map (Set.image (AEvent.skel f)) t₁ ∈ trSkel g T₁' := h₁.symm ▸ ⟨t₁, ht₁, rfl⟩
    obtain ⟨v₂, hv₂, he₂⟩ : List.map (Set.image (AEvent.skel f)) t₂ ∈ trSkel g T₂' := h₂.symm ▸ ⟨t₂, ht₂, rfl⟩
    exact ⟨v₁ ++ v₂, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, by rw [List.map_append, List.map_append, he₁, he₂]⟩

theorem tracesW_rel {f : Pos → Pos} {T T' : Set (List (Set AEvent))} (h : trSkel id T' = trSkel f T) :
    tracesW T' = f '' tracesW T := by
  rw [← tracesW_skel_id T', h, tracesW_skel]

theorem image_diff_sub {α β : Type} (f : α → β) (A B : Set α) : f '' A \ f '' B ⊆ f '' (A \ B) := by
  rintro _ ⟨⟨a, ha, rfl⟩, hb⟩
  exact ⟨a, ⟨ha, fun h => hb ⟨a, h, rfl⟩⟩, rfl⟩

theorem skel_read (f : Pos → Pos) (q : Pos) :
    AEvent.skel f '' ({.read q} : Set AEvent) = AEvent.skel id '' {.read (f q)} := by
  simp [AEvent.skel]

theorem skel_write₁ (f : Pos → Pos) (q : Pos) (o o' : Obs) :
    AEvent.skel f '' ({.write q o} : Set AEvent) = AEvent.skel id '' {.write (f q) o'} := by
  simp [AEvent.skel]

theorem skel_writes_of {f : Pos → Pos} {K K' : Set Pos} (hK : f '' K = K') (o : Pos → Obs) (o' : Pos → Obs) :
    AEvent.skel f '' {ev | ∃ q ∈ K, ev = .write q (o q)} = AEvent.skel id '' {ev | ∃ q ∈ K', ev = .write q (o' q)} := by
  subst hK
  ext ev
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨f q, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩

theorem famWritesPhi_eq (R : Region) :
    famWritesPhi (DD := DD) (Θ := Θ) R = {ev | ∃ q ∈ famKeys DD Θ R, ev = .write q .phi} := by
  ext ev
  constructor
  · rintro ⟨π, hπ, rfl⟩; exact ⟨⟨R, π⟩, ⟨rfl, hπ⟩, rfl⟩
  · rintro ⟨⟨R', π⟩, ⟨h₁, h₂⟩, rfl⟩
    simp only at h₁; subst h₁; exact ⟨π, h₂, rfl⟩

theorem famWritesLoc_eq (R : Region) (L : Atom) :
    famWritesLoc (DD := DD) (Θ := Θ) R L = {ev | ∃ q ∈ famKeys DD Θ R, ev = .write q (.loc ⟨L, q⟩)} := by
  ext ev
  constructor
  · rintro ⟨π, hπ, rfl⟩; exact ⟨⟨R, π⟩, ⟨rfl, hπ⟩, rfl⟩
  · rintro ⟨⟨R', π⟩, ⟨h₁, h₂⟩, rfl⟩
    simp only at h₁; subst h₁; exact ⟨π, h₂, rfl⟩

theorem descWrites_eq (ρ : Pos) (L : Atom) :
    descWrites (DD := DD) (Θ := Θ) ρ L = {ev | ∃ q ∈ descKeys DD Θ ρ, ev = .write q (.loc ⟨L, q⟩)} := by
  ext ev
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨⟨ρ.region, q⟩, ⟨rfl, hq⟩, rfl⟩
  · rintro ⟨⟨R', q⟩, ⟨h₁, h₂⟩, rfl⟩
    simp only at h₁; subst h₁; exact ⟨q, h₂, rfl⟩

theorem iUnion_fin_congr' {α : Type} {n m : ℕ} (h : n = m) {F : Fin n → Set α} {G : Fin m → Set α}
    (hFG : ∀ i : Fin n, F i = G ⟨i, h ▸ i.2⟩) : (⋃ i, F i) = ⋃ i, G i := by
  subst h; exact Set.iUnion_congr hFG

theorem iInter_fin_congr' {α : Type} {n m : ℕ} (h : n = m) {F : Fin n → Set α} {G : Fin m → Set α}
    (hFG : ∀ i : Fin n, F i = G ⟨i, h ▸ i.2⟩) : (⋂ i, F i) = ⋂ i, G i := by
  subst h; exact Set.iInter_congr hFG

theorem asym_image_sub {α β : Type} {ι : Type} (f : α → β) (W : ι → Set α) :
    (⋃ i, f '' W i) \ (⋂ i, f '' W i) ⊆ f '' ((⋃ i, W i) \ ⋂ i, W i) := by
  rintro _ ⟨hu, hi⟩
  obtain ⟨i, a, ha, rfl⟩ := Set.mem_iUnion.1 hu
  refine ⟨a, ⟨Set.mem_iUnion.2 ⟨i, ha⟩, fun h => hi (Set.mem_iInter.2 fun j => ⟨a, Set.mem_iInter.1 h j, rfl⟩)⟩, rfl⟩

/-! ### The theorem -/

/-- The goal at an expression node. -/
def TKGoal (f : Pos → Pos) {J : Judg} (D : HasType DD FD Θ J) : Prop :=
  ∀ n' : DNode DD FD, DNode.ShapeK f (DNode.e _ J D) n' →
    DNode.KCompat f (DNode.e _ J D) n' →
    trSkel id n'.traces = trSkel f D.traces ∧ n'.mustAgree ⊆ f '' D.mustAgree

/-- The goal at a clause node. -/
def TKPGoal (f : Pos → Pos) {J : PJudg} (D : PatType DD FD Θ J) : Prop :=
  ∀ n' : DNode DD FD, DNode.ShapeK f (DNode.p _ J D) n' →
    DNode.KCompat f (DNode.p _ J D) n' →
    trSkel id n'.traces = trSkel f D.traces ∧ n'.mustAgree ⊆ f '' D.mustAgree

theorem trSkel_nil (f : Pos → Pos) : trSkel f ({[]} : Set (List (Set AEvent))) = {[]} := by
  simp [trSkel]

/-- Corresponding derivations of compatible keyed shape have corresponding trace
skeletons, and `MustAgree` of the second lies in `f`'s image of the first's.
The key-set compatibility (`DNode.KCompat`) relates the two derivations node by
node, each node read at its own `Θ` (one `Θ'` for every node of the second
derivation would be false under `letregion` binders). -/
theorem HasType.traceKeys (f : Pos → Pos) {J : Judg} (D : HasType DD FD Θ J) :
    TKGoal f D := by
  refine HasType.rec (motive_1 := fun Θ J D => TKGoal f D) (motive_2 := fun Θ J D => TKPGoal f D)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ n' hs _
    obtain ⟨hr, -⟩ := hs.root
    rcases n' with ⟨Θn, J', D'⟩ | ⟨Θn, J', D'⟩
    · cases D' <;> first
        | (simp [DNode.rule, RuleMatch] at hr; done)
        | simp [DNode.traces, DNode.mustAgree, HasType.traces, HasType.mustAgree, trSkel_nil]
    · cases D'; simp [DNode.rule, RuleMatch] at hr
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ n' hs _
    obtain ⟨hr, -⟩ := hs.root
    rcases n' with ⟨Θn, J', D'⟩ | ⟨Θn, J', D'⟩
    · cases D' <;> first
        | (simp [DNode.rule, RuleMatch] at hr; done)
        | simp [DNode.traces, DNode.mustAgree, HasType.traces, HasType.mustAgree, trSkel_nil]
    · cases D'; simp [DNode.rule, RuleMatch] at hr
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ n' hs hc
    obtain ⟨hr, -⟩ := hs.root
    rcases n' with ⟨Θn, J', D'⟩ | ⟨Θn, J', D'⟩
    · cases D' with
      | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁' D₂' =>
        obtain ⟨t₁, m₁⟩ := ih₁ _ (hs.child (i := 0) rfl rfl) (hc.child (i := 0) rfl rfl)
        obtain ⟨t₂, m₂⟩ := ih₂ _ (hs.child (i := 1) rfl rfl) (hc.child (i := 1) rfl rfl)
        simp only [DNode.traces, DNode.mustAgree] at t₁ m₁ t₂ m₂
        simp only [DNode.traces, DNode.mustAgree, HasType.traces, HasType.mustAgree]
        refine ⟨trSkel_append_congr₂ t₁ t₂, ?_⟩
        rw [tracesW_rel t₁, Set.image_union]
        exact Set.union_subset_union m₁
          ((Set.sdiff_subset_sdiff_left m₂).trans (image_diff_sub f _ _))
      | _ => simp [DNode.rule, RuleMatch] at hr
    · cases D'; simp [DNode.rule, RuleMatch] at hr
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hcov Dpat ihv ihp n' hs hc
    obtain ⟨hr, -⟩ := hs.root
    rcases n' with ⟨Θn, J', D'⟩ | ⟨Θn, J', D'⟩
    · cases D' with
      | tCase _ _ _ _ _ _ _ _ _ _ _ _ pats' _ _ _ _ Dpat' =>
        have hlen : pats.length = pats'.length := by
          have := hs.length
          simpa [DNode.children] using this
        have hch : ∀ i : Fin pats.length, trSkel id (Dpat' ⟨i, hlen ▸ i.2⟩).traces = trSkel f (Dpat i).traces ∧
            (Dpat' ⟨i, hlen ▸ i.2⟩).mustAgree ⊆ f '' (Dpat i).mustAgree := by
          intro i
          have h := ihp i _ (hs.child (i := i.1 + 1) (c' := DNode.p _ _ (Dpat' ⟨i, hlen ▸ i.2⟩))
            (by simp [DNode.children, List.getElem?_ofFn])
            (by simp [DNode.children, List.getElem?_ofFn, (hlen ▸ i.2 : i.1 < pats'.length)]))
            (hc.child (i := i.1 + 1) (by simp [DNode.children, List.getElem?_ofFn])
              (by simp [DNode.children, List.getElem?_ofFn, (hlen ▸ i.2 : i.1 < pats'.length)]))
          simpa only [DNode.traces, DNode.mustAgree] using h
        simp only [DNode.traces, DNode.mustAgree, HasType.traces, HasType.mustAgree, trSkel_iUnion]
        have hW : ∀ i : Fin pats.length, tracesW (Dpat' ⟨i, hlen ▸ i.2⟩).traces = f '' tracesW (Dpat i).traces :=
          fun i => tracesW_rel (hch i).1
        refine ⟨(iUnion_fin_congr' hlen (F := fun i => trSkel f (Dpat i).traces)
          (G := fun i => trSkel id (Dpat' i).traces) fun i => (hch i).1.symm).symm, ?_⟩
        rw [← iUnion_fin_congr' hlen (F := fun i => tracesW (Dpat' ⟨i, hlen ▸ i.2⟩).traces)
            (G := fun i => tracesW (Dpat' i).traces) fun i => rfl,
          ← iInter_fin_congr' hlen (F := fun i => tracesW (Dpat' ⟨i, hlen ▸ i.2⟩).traces)
            (G := fun i => tracesW (Dpat' i).traces) fun i => rfl,
          ← iUnion_fin_congr' hlen (F := fun i => (Dpat' ⟨i, hlen ▸ i.2⟩).mustAgree)
            (G := fun i => (Dpat' i).mustAgree) fun i => rfl]
        simp only [hW, Set.image_union, Set.image_iUnion]
        exact Set.union_subset_union (Set.iUnion_mono fun i => (hch i).2) (asym_image_sub f _)
      | _ => simp [DNode.rule, RuleMatch] at hr
    · cases D'; simp [DNode.rule, RuleMatch] at hr
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih n' hs hc
    obtain ⟨hr, hk⟩ := hs.root
    have hreg := hc.root.2.2 R rfl rfl
    rcases n' with ⟨Θn, J', D'⟩ | ⟨Θn, J', D'⟩
    · cases D' with
      | tRegion _ _ _ _ _ _ _ _ _ R' _ _ _ _ _ D₁' =>
        simp only [DNode.key, Option.map_some, Option.some.injEq] at hk
        obtain ⟨t₁, m₁⟩ := ih _ (hs.child (i := 0) rfl rfl) (hc.child (i := 0) rfl rfl)
        simp only [DNode.traces, DNode.mustAgree] at t₁ m₁
        simp only [DNode.traces, DNode.mustAgree, HasType.traces, HasType.mustAgree]
        have hR' : R' = (f ⟨R, []⟩).region := by rw [← hk]
        rw [← hR'] at hreg
        obtain ⟨hreg₁, hreg₂⟩ := hreg
        refine ⟨?_, ?_⟩
        · rw [trSkel_erase (f := id) (R' := R') (fun _ _ _ _ _ _ => Iff.rfl),
            trSkel_erase (T := D.traces) (fun t ht blk hb ev hev => ⟨hreg₂ _ (List.mem_singleton_self _) t ht blk hb ev hev,
              hreg₁ _⟩), t₁]
        · rintro q ⟨hq, hqR⟩
          obtain ⟨p, hp, rfl⟩ := m₁ hq
          exact ⟨p, ⟨hp, fun h => hqR (hreg₁ p h)⟩, rfl⟩
      | _ => simp [DNode.rule, RuleMatch] at hr
    · cases D'; simp [DNode.rule, RuleMatch] at hr
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih n' hs hc
    obtain ⟨hr, hk⟩ := hs.root
    have hfam := hc.root.1 R rfl rfl
    rcases n' with ⟨Θn, J', D'⟩ | ⟨Θn, J', D'⟩
    · cases D' with
      | tStart _ _ _ _ _ _ _ _ _ L' R' _ _ _ _ _ _ _ _ D₁' =>
        simp only [DNode.key, Option.map_some, Option.some.injEq] at hk
        obtain ⟨t₁, m₁⟩ := ih _ (hs.child (i := 0) rfl rfl) (hc.child (i := 0) rfl rfl)
        simp only [DNode.traces, DNode.mustAgree] at t₁ m₁
        simp only [DNode.traces, DNode.mustAgree, HasType.traces, HasType.mustAgree]
        have hR' : R' = (f ⟨R, []⟩).region := by rw [← hk]
        refine ⟨trSkel_pre_congr₂ (pre := [_, _]) (pre' := [_, _]) t₁ ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          refine ⟨by rw [skel_read f, hk], ?_⟩
          rw [famWritesLoc_eq, famWritesLoc_eq, hR']
          exact (skel_writes_of hfam _ _).symm
        · have : {q : Pos | q.region = R' ∧ RegPath DD Θn R' q.path} =
              f '' {q : Pos | q.region = R ∧ RegPath DD Θ R q.path} := by rw [hR']; exact hfam.symm
          rw [this, Set.image_union, Set.image_singleton, hk]
          exact Set.union_subset_union_right _
            ((Set.sdiff_subset_sdiff_left m₁).trans (image_diff_sub f _ _))
      | _ => simp [DNode.rule, RuleMatch] at hr
    · cases D'; simp [DNode.rule, RuleMatch] at hr
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih n' hs hc
    obtain ⟨hr, hk⟩ := hs.root
    have hdesc := hc.root.2.1 ρ (Or.inl rfl) rfl
    rcases n' with ⟨Θn, J', D'⟩ | ⟨Θn, J', D'⟩
    · cases D' with
      | tAdvTags _ _ _ _ _ _ _ _ _ L₁ _ _ ρ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁' =>
        simp only [DNode.key, Option.map_some, Option.some.injEq] at hk
        subst hk
        obtain ⟨t₁, m₁⟩ := ih _ (hs.child (i := 0) rfl rfl) (hc.child (i := 0) rfl rfl)
        simp only [DNode.traces, DNode.mustAgree] at t₁ m₁
        simp only [DNode.traces, DNode.mustAgree, HasType.traces, HasType.mustAgree]
        refine ⟨trSkel_pre_congr₂ (pre := [_, _]) (pre' := [_, _]) t₁ ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          refine ⟨skel_read f ρ |>.symm, ?_⟩
          rw [descWrites_eq, descWrites_eq]
          exact (skel_writes_of hdesc _ _).symm
        · have hd' : {q : Pos | q.region = (f ρ).region ∧ InDesc DD Θn (f ρ).region (f ρ).path q.path} =
              f '' {q : Pos | q.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path q.path} := hdesc.symm
          rw [hd', Set.image_union, Set.image_singleton]
          exact Set.union_subset_union_right _
            ((Set.sdiff_subset_sdiff_left m₁).trans (image_diff_sub f _ _))
      | _ => simp [DNode.rule, RuleMatch] at hr
    · cases D'; simp [DNode.rule, RuleMatch] at hr
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih n' hs hc
    obtain ⟨hr, hk⟩ := hs.root
    have hdesc := hc.root.2.1 ρ (Or.inr (Or.inl rfl)) rfl
    rcases n' with ⟨Θn, J', D'⟩ | ⟨Θn, J', D'⟩
    · cases D' with
      | tAfter _ _ _ _ _ _ _ _ _ L₁ _ ρ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁' =>
        simp only [DNode.key, Option.map_some, Option.some.injEq] at hk
        subst hk
        obtain ⟨t₁, m₁⟩ := ih _ (hs.child (i := 0) rfl rfl) (hc.child (i := 0) rfl rfl)
        simp only [DNode.traces, DNode.mustAgree] at t₁ m₁
        simp only [DNode.traces, DNode.mustAgree, HasType.traces, HasType.mustAgree]
        refine ⟨trSkel_pre_congr₂ (pre := [_, _]) (pre' := [_, _]) t₁ ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          refine ⟨skel_read f ρ |>.symm, ?_⟩
          rw [descWrites_eq, descWrites_eq]
          exact (skel_writes_of hdesc _ _).symm
        · have hd' : {q : Pos | q.region = (f ρ).region ∧ InDesc DD Θn (f ρ).region (f ρ).path q.path} =
              f '' {q : Pos | q.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path q.path} := hdesc.symm
          rw [hd', Set.image_union, Set.image_singleton]
          exact Set.union_subset_union_right _
            ((Set.sdiff_subset_sdiff_left m₁).trans (image_diff_sub f _ _))
      | _ => simp [DNode.rule, RuleMatch] at hr
    · cases D'; simp [DNode.rule, RuleMatch] at hr
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih n' hs hc
    obtain ⟨hr, hk⟩ := hs.root
    rcases n' with ⟨Θn, J', D'⟩ | ⟨Θn, J', D'⟩
    · cases D' with
      | tAdvField _ _ _ _ _ _ _ _ _ L₁ _ _ ρ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁' =>
        simp only [DNode.key, Option.map_some, Option.some.injEq] at hk
        subst hk
        obtain ⟨t₁, m₁⟩ := ih _ (hs.child (i := 0) rfl rfl) (hc.child (i := 0) rfl rfl)
        simp only [DNode.traces, DNode.mustAgree] at t₁ m₁
        simp only [DNode.traces, DNode.mustAgree, HasType.traces, HasType.mustAgree]
        refine ⟨trSkel_pre_congr₂ (pre := [_, _]) (pre' := [_, _]) t₁ ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          exact ⟨skel_read f ρ |>.symm, skel_write₁ f ρ _ _ |>.symm⟩
        · rw [Set.image_union, Set.image_singleton]
          refine Set.union_subset_union_right _ ((Set.sdiff_subset_sdiff_left m₁).trans ?_)
          have := image_diff_sub f D.mustAgree {ρ}
          rwa [Set.image_singleton] at this
      | _ => simp [DNode.rule, RuleMatch] at hr
    · cases D'; simp [DNode.rule, RuleMatch] at hr
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself n' hs hc
    obtain ⟨hr, hk⟩ := hs.root
    have hdesc := hc.root.2.1 ρ (Or.inr (Or.inr rfl)) rfl
    rcases n' with ⟨Θn, J', D'⟩ | ⟨Θn, J', D'⟩
    · cases D' with
      | tData _ _ _ _ _ _ _ L₁ ρ' =>
        simp only [DNode.key, Option.map_some, Option.some.injEq] at hk
        subst hk
        simp only [DNode.traces, DNode.mustAgree, HasType.traces, HasType.mustAgree, trSkel_singleton,
          List.map_cons, List.map_nil, Set.singleton_eq_singleton_iff, List.cons.injEq, and_true,
          Set.image_singleton]
        refine ⟨⟨rfl, ?_⟩, subset_refl _⟩
        rw [descWrites_eq, descWrites_eq]
        exact (skel_writes_of hdesc _ _).symm
      | _ => simp [DNode.rule, RuleMatch] at hr
    · cases D'; simp [DNode.rule, RuleMatch] at hr
  case tApp =>
    intro Θ Γ Sg C A N U fn ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs n' hs hc
    obtain ⟨hr, hk⟩ := hs.root
    rcases n' with ⟨Θn, J', D'⟩ | ⟨Θn, J', D'⟩
    · cases D' with
      | tApp _ _ _ _ _ _ _ _ _ _ _ _ lout' =>
        simp only [DNode.key, Option.map_some, Option.some.injEq] at hk
        simp only [DNode.traces, DNode.mustAgree, HasType.traces, HasType.mustAgree, trSkel_singleton,
          List.map_cons, List.map_nil, Set.singleton_eq_singleton_iff, List.cons.injEq, and_true,
          Set.image_singleton, hk]
        exact ⟨rfl, subset_refl _⟩
      | _ => simp [DNode.rule, RuleMatch] at hr
    · cases D'; simp [DNode.rule, RuleMatch] at hr
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih n' hs hc
    obtain ⟨hr, -⟩ := hs.root
    rcases n' with ⟨Θn, J', D'⟩ | ⟨Θn, J', D'⟩
    · cases D' <;> simp [DNode.rule, RuleMatch] at hr
    · cases D' with
      | tPat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁' =>
        obtain ⟨t₁, m₁⟩ := ih _ (hs.child (i := 0) rfl rfl) (hc.child (i := 0) rfl rfl)
        simp only [DNode.traces, DNode.mustAgree] at t₁ m₁
        simp only [DNode.traces, DNode.mustAgree, PatType.traces, PatType.mustAgree]
        exact ⟨t₁, m₁⟩

/-! ### At `f = id` -/

theorem RuleMatch.symm {r r' : Rule} (h : RuleMatch r r') : RuleMatch r' r := by
  rcases h with h | ⟨h₁, h₂⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨h₂, h₁⟩

theorem DNode.ShapeK.symm_id {n n' : DNode DD FD} (h : DNode.ShapeK id n n') : DNode.ShapeK id n' n := by
  intro a
  refine ⟨fun m' hm' => ?_, fun m hm => ?_⟩
  · obtain ⟨m, hm⟩ := (h a).2 m' hm'
    obtain ⟨m'', hm'', hr, hk, ha⟩ := (h a).1 m hm
    rw [hm'] at hm''
    cases hm''
    exact ⟨m, hm, hr.symm, by rw [hk]; simp, ha.symm⟩
  · obtain ⟨m', hm', -⟩ := (h a).1 m hm
    exact ⟨m', hm'⟩

/-- Two derivations of one keyed shape under `id`, at one `Θ`, have the same
trace skeleton, hence the same `W`, `W_all` and `FirstRead`, and the same
`MustAgree`. -/
theorem HasType.traceKeys_id {J J' : Judg} (D : HasType DD FD Θ J) (D' : HasType DD FD Θ J')
    (h : DNode.ShapeK id (DNode.e _ J D) (DNode.e _ J' D')) :
    trSkel id D'.traces = trSkel id D.traces ∧ tracesW D'.traces = tracesW D.traces ∧
      tracesWall D'.traces = tracesWall D.traces ∧
      tracesFirstRead D'.traces = tracesFirstRead D.traces ∧ D'.mustAgree = D.mustAgree := by
  obtain ⟨t, m⟩ := D.traceKeys id _ h (DNode.KCompat.id_of_theta (h.theta_id rfl))
  obtain ⟨-, m'⟩ := D'.traceKeys id _ h.symm_id (DNode.KCompat.id_of_theta (h.symm_id.theta_id rfl))
  simp only [DNode.traces, DNode.mustAgree, Set.image_id] at t m m'
  refine ⟨t, ?_, ?_, ?_, Set.Subset.antisymm m m'⟩
  · rw [← tracesW_skel_id D'.traces, t, tracesW_skel_id]
  · rw [← tracesWall_skel_id D'.traces, t, tracesWall_skel_id]
  · rw [← tracesFirstRead_skel_id D'.traces, t, tracesFirstRead_skel_id]

theorem PatType.traceKeys_id {J J' : PJudg} (D : PatType DD FD Θ J) (D' : PatType DD FD Θ J')
    (h : DNode.ShapeK id (DNode.p _ J D) (DNode.p _ J' D')) :
    trSkel id D'.traces = trSkel id D.traces ∧ D'.mustAgree = D.mustAgree := by
  cases D with
  | tPat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dc =>
    cases D' with
    | tPat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dc' =>
      obtain ⟨t, -, -, -, m⟩ := Dc.traceKeys_id Dc' (h.child (i := 0) rfl rfl)
      exact ⟨t, m⟩

/-! ### Keys are read off the rule and the judgment -/

/-- The position an expression's head names: a `letregion`'s region root, a
`letloc`'s or a data constructor's location's position. -/
def Expr.headPos : Expr → Option Pos
  | .letregion R _ _ => some ⟨R, []⟩
  | .letloc l _ _ => some l.pos
  | .datacon _ l _ => some l.pos
  | _ => none

/-- A node's key, read off its rule and judgment: an application's output
position is its result type's location. -/
def Judg.keyOf (r : Rule) (J : Judg) : Option Pos :=
  match r with
  | .tApp => some J.t.loc.pos
  | .tVar | .tLoc | .tLet | .tCase | .tPat => none
  | _ => J.e.headPos

theorem DNode.key_e {J : Judg} (D : HasType DD FD Θ J) :
    (DNode.e _ J D).key = Judg.keyOf (DNode.e _ J D).rule J := by
  cases D <;> rfl

theorem DNode.key_p {J : PJudg} (D : PatType DD FD Θ J) : (DNode.p _ J D).key = none := by
  cases D; rfl

/-- A `letregion`'s annotation, read off the subject. -/
def Expr.regionAnnot : Expr → Option Ty
  | .letregion _ τ _ => some τ
  | _ => none

/-- A node's annotation, read off its rule and judgment. -/
def Judg.annotOf (r : Rule) (J : Judg) : Option Ty :=
  match r with
  | .tRegion => J.e.regionAnnot
  | _ => none

theorem DNode.annot_e {J : Judg} (D : HasType DD FD Θ J) :
    (DNode.e _ J D).annot = Judg.annotOf (DNode.e _ J D).rule J := by
  cases D <;> rfl

theorem DNode.annot_p {J : PJudg} (D : PatType DD FD Θ J) : (DNode.p _ J D).annot = none := by
  cases D; rfl

/-- A node-for-node correspondence whose judgment rewriting carries keys
through `f` and keeps `letregion` annotations is a keyed shape. -/
theorem DNode.Corr.shapeK {fe : Judg → Judg} {fp : PJudg → PJudg} {f : Pos → Pos}
    (hk : ∀ r J, Judg.keyOf r (fe J) = (Judg.keyOf r J).map f)
    {n : DNode DD FD} {n' : DNode DD FD} (h : DNode.Corr fe fp n n')
    (ha : ∀ r J, Judg.annotOf r (fe J) = Judg.annotOf r J := by
      intro r J; cases r <;> first | rfl | simp [Judg.annotOf]) : DNode.ShapeK f n n' := by
  intro a
  refine ⟨fun m hm => ?_, (h a).2⟩
  obtain ⟨m', h₁, hr, hj⟩ := (h a).1 m hm
  refine ⟨m', h₁, Or.inl hr, ?_⟩
  rcases m with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩ <;> rcases m' with ⟨_, J', D'⟩ | ⟨_, J', D'⟩ <;> simp only [DNode.JRel] at hj
  · refine ⟨?_, ?_⟩
    · rw [DNode.key_e, DNode.key_e, ← hr, hj, hk]
    · rw [DNode.annot_e, DNode.annot_e, ← hr, hj, ha]
  · rw [DNode.key_p, DNode.key_p, DNode.annot_p, DNode.annot_p]; exact ⟨rfl, rfl⟩

end SoCal

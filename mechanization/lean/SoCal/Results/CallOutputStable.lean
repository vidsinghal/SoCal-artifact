/-
lem:call-output-stable (Call-output location along the root-to-call branch).

Pending membership: no `letloc` of `D` binds `L_out`, so a location on it can
only leave the pending-location set along `⪯` (`free_not_reenter`), and it
stands in `N(In(K))`. Entry equality: at a boundary where `A` observes a
location there, lem:entry-provenance's three cases leave only the empty
sequence (a `letloc` installs an atom it binds; a T-DataConstructor removes the
installed location from its output pending-location set, lem:entry-follows'
second bullet, and absence propagates to `In(K)`). Where `A` observes no
location there, the first observation of one along `⪯` is installed by a
T-LetLoc-Start (`FlowLe.loc_first`), and the same reading from its
continuation's input refutes it. `A`'s sort (families total on paths,
def:aenv-core) is read at every boundary, from the root's (`BoundaryA_wf`).
-/
import SoCal.Results.EntryProvenance
import SoCal.Results.LivePrefix
import SoCal.Results.Transport
import SoCal.Adequacy.Finite

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### The allocation sort at every judgment -/

theorem DNode.child_awf (n c : DNode DD FD) (hc : c ∈ n.children) (hcc : n.CC)
    (h : AEnv.WF DD n.theta n.inA) : AEnv.WF DD c.theta c.inA := by
  cases n with
  | e Θ J D =>
    cases D with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ l _ _ _ D₁ D₂ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact h
      · exact D₁.awf_out hcc.1 h
    | tCase =>
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩ <;> exact h
    | tStart _ _ _ _ _ _ _ _ _ L R τ _ _ _ hτ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact AEnv.WF.start (DD := DD) h hτ L
    | tAdvTags _ _ _ _ _ _ _ _ _ L _ _ ρ _ _ _ _ F _ _ _ _ hR _ _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact h.descUpdate hF ρ.path L
    | tAdvField _ _ _ _ _ _ _ _ _ L _ _ ρ _ _ _ F _ _ hA' _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact h.pointUpdate hF hA'.regPath L
    | tAfter _ _ _ _ _ _ _ _ _ L _ ρ _ _ F _ _ _ _ hR _ _ _ _ _ _ _ _ hF =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact h.descUpdate hF ρ.path L
    | tData =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;> exact h
    | tApp =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      exact h
    | tRegion _ _ _ _ _ _ _ _ _ R =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact h.insertUnstarted_ext R _
  | p Θ J D =>
    cases D with
    | tPat =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact h

theorem DNode.out_awf (n : DNode DD FD) (hcc : n.CC) (h : AEnv.WF DD n.theta n.inA) :
    AEnv.WF DD n.theta n.outA := by
  cases n with
  | e Θ J D => exact D.awf_out hcc h
  | p Θ J D => exact PatType.awf_out' D hcc h

/-- At a clause-complete derivation whose input allocation environment is of
its sort, every judgment's input and output allocation environments are. -/
theorem DNode.awf_nodes (root : DNode DD FD) (hcc : root.CC) (h : AEnv.WF DD root.theta root.inA) :
    ∀ (a : List ℕ) (n : DNode DD FD), root.subAt a = some n →
      AEnv.WF DD n.theta n.inA ∧ AEnv.WF DD n.theta n.outA := by
  intro a
  induction a generalizing root with
  | nil =>
    intro n hn
    simp only [DNode.subAt, Option.some.injEq] at hn
    subst hn
    exact ⟨h, root.out_awf hcc h⟩
  | cons i a ih =>
    intro n hn
    simp only [DNode.subAt] at hn
    cases hc : root.children[i]? with
    | none => simp [hc] at hn
    | some c =>
      rw [hc, Option.bind_some] at hn
      have hmem : c ∈ root.children := List.mem_of_getElem? hc
      exact ih c ((DNode.child_facts root c hmem).1 hcc) (root.child_awf c hmem hcc h) n hn

/-- The allocation sort read only at the regions `Θ` types: every started
family at a region of `dom Θ` is total on that region's paths. -/
def AEnv.WFAt (DD : Decls) (Θ : Theta) (A : AEnv) : Prop :=
  ∀ R F τ, A R = some (.started F) → Θ R = some τ → ∀ π, (F π).isSome ↔ PathOf DD τ π

/-- The sort at an extension of `Θ` gives the sort read at `Θ`'s regions. -/
theorem AEnv.WF.wfAt {Θ' : Theta} {A : AEnv} (h : AEnv.WF DD Θ' A) (e : Theta.Ext Θ Θ') :
    AEnv.WFAt DD Θ A := by
  intro R F τ hF hτ
  obtain ⟨τ', hτ', hdom⟩ := h R F hF
  rw [e R τ hτ] at hτ'; cases hτ'
  exact hdom

/-- The allocation sort at every boundary is read at the
root's `Θ` only where it types the region (`AEnv.WFAt`); a region a T-LetRegion
binds lies outside the root's `Θ`, and a family started there is of its sort at
the node's own `Θ` only. -/
theorem BoundaryA_wf (E : DNode DD FD) (hcc : E.CC) (h : AEnv.WF DD E.theta E.inA) (b : Boundary) :
    AEnv.WFAt DD E.theta (BoundaryA E b) := by
  unfold BoundaryA
  split
  · rename_i n hn
    obtain ⟨h₁, h₂⟩ := E.awf_nodes hcc h _ n hn
    split
    · exact h₂.wfAt (DNode.subAt_theta_ext hn)
    · exact h₁.wfAt (DNode.subAt_theta_ext hn)
  · intro R F τ hF; simp at hF

/-! ### Where no location is observed, the first one is a start's -/

/-- A write to a started region keeps a location observed wherever one appears. -/
theorem AObs.of_set_started {A : AEnv} (hwf : AEnv.WFAt DD Θ A) {R : Region} {F G : Path → Option Atom}
    (hF : A R = some (.started F)) {ρ : Pos} {l : Loc} (h : AObs DD Θ (A.set R (.started G)) ρ (.loc l)) :
    ∃ l', AObs DD Θ A ρ (.loc l') := by
  obtain ⟨hrp, h'⟩ := h
  by_cases hr : ρ.region = R
  · subst hr
    obtain ⟨τ, hτ, hp⟩ := hrp
    have hdom := hwf _ F τ hF hτ
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hdom ρ.path).2 hp)
    exact ⟨⟨x, ρ⟩, ⟨τ, hτ, hp⟩, Or.inr ⟨F, x, hF, hx, rfl⟩⟩
  · refine ⟨l, hrp, ?_⟩
    simpa [AEnv.set, Function.update_of_ne hr] using h'

/-- One edge of `◁`: where the source observes no location at `ρ` and the
target does, the edge enters a T-LetLoc-Start's continuation at `ρ`'s region,
and the location is on the atom it binds. -/
theorem FlowEdge.loc_appear {E : DNode DD FD} {u v : Boundary} (he : FlowEdge E u v)
    (hwf : AEnv.WFAt DD E.theta (BoundaryA E u)) {ρ : Pos} (hno : ∀ l, ¬ AObs DD E.theta (BoundaryA E u) ρ (.loc l))
    {l : Loc} (hl : AObs DD E.theta (BoundaryA E v) ρ (.loc l)) :
    ∃ a n, E.subAt a = some n ∧ u = (a, false) ∧ v = (a ++ [0], false) ∧ n.rule = .tStart ∧
      n.binder = some (Loc.root l.atom ρ.region) := by
  obtain ⟨a, n, hn, h⟩ := he
  rcases h with ⟨hr, hnv, rfl, rfl⟩ | ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
      ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hr, k, hk, hkl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · -- a leaf: only T-DataConstructor writes, to a started region
    rw [BoundaryA_at hn] at hl hwf hno
    simp only [Bool.false_eq_true, ite_false, ite_true] at hl hwf hno
    exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D with
      | tVar => exact hno _ hl
      | tLoc => exact hno _ hl
      | tApp => exact hno _ hl
      | tData Γ Sg C A N U K L ρb vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN hlink hNchain
          hbelow hAentry hUfac hUself hF =>
        obtain ⟨l', hl'⟩ := AObs.of_set_started hwf hF hl
        exact hno _ hl'
      | _ => simp [DNode.rule] at hr
  · -- a continuation premise's input
    cases n with
    | p Θ J D =>
      cases D with
      | tPat =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at *
        exact absurd hl (hno _)
    | e Θ J D =>
      cases D with
      | tRegion Γ Sg C A N U A'' N' U' R₀ τ e t hdom hfresh D hne hNR hUR =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, ite_false, DNode.inA] at hl hno
        exfalso
        obtain ⟨hrp, h'⟩ := hl
        by_cases hr : ρ.region = R₀
        · rcases h' with ⟨-, h'⟩ | ⟨F, L, hF, -, -⟩
          · cases h'
          · simp [AEnv.insertUnstarted, hr] at hF
        · exact hno l ⟨hrp, by simpa [AEnv.insertUnstarted, Function.update_of_ne hr] using h'⟩
      | tStart Γ Sg C A N U A'' N'' U' L R₀ τ e t hA₀ hτ hfresh hN'' hres D =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, ite_false, DNode.inA] at hl hno
        obtain ⟨hrp, h'⟩ := hl
        by_cases hr : ρ.region = R₀
        · refine ⟨a, _, hn, rfl, rfl, rfl, ?_⟩
          rcases h' with ⟨h', -⟩ | ⟨F, L', hF, hL', e'⟩
          · simp [AEnv.start, hr] at h'
          · simp only [AEnv.start, hr, Function.update_self, Option.some.injEq, AState.started.injEq] at hF
            subst hF
            simp only [constFam] at hL'
            split_ifs at hL' with hp
            · cases hL'; cases e'; simp [DNode.binder, hr]
        · exact absurd ⟨hrp, by simpa [AEnv.start, Function.update_of_ne hr] using h'⟩ (hno l)
      | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρb K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
          hothers hfresh hN'' hres hF D =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, ite_false, DNode.inA] at hl hno hwf
        obtain ⟨l', hl'⟩ := AObs.of_set_started hwf hF hl
        exact absurd hl' (hno _)
      | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρb K j τ' F e t hA hN hS hU hty hchain hfresh hN''
          hres hF D =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, ite_false, DNode.inA] at hl hno hwf
        obtain ⟨l', hl'⟩ := AObs.of_set_started hwf hF hl
        exact absurd hl' (hno _)
      | tAfter Γ Sg C A N U A'' N'' U' L L' ρb τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
          hN'' hres hF D =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, ite_false, DNode.inA] at hl hno hwf
        obtain ⟨l', hl'⟩ := AObs.of_set_started hwf hF hl
        exact absurd hl' (hno _)
      | _ => simp [DNode.rule] at hr
  · -- a continuation premise's output is the rule's
    exfalso
    cases n with
    | p Θ J D =>
      cases D with
      | tPat => rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact hno _ hl
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      case tRegion R₀ τ e t hfresh hne hNR hUR hdom D =>
        -- the exit drops `R₀`'s family: an observation after it is one before
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [ite_true, DNode.outA] at hl hno
        obtain ⟨hrp, h'⟩ := hl
        by_cases hr₀ : ρ.region = R₀
        · rcases h' with ⟨h', -⟩ | ⟨F, L, hF, -, -⟩ <;> simp [AEnv.remove, hr₀] at *
        · exact hno l ⟨hrp, by simpa [AEnv.remove, Function.update_of_ne hr₀] using h'⟩
      all_goals
        (rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact hno _ hl)
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact hno _ hl
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at hno
      rw [BoundaryA_child hn (k := 1) (c := .e _ _ _) rfl] at hl
      exact hno _ (by simpa [DNode.outA, DNode.inA] using hl)
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryA_at hn, BoundaryA_child hn (k := 1) (c := .e _ _ _) rfl] at *; exact hno _ hl
  · exfalso
    obtain ⟨c, hc⟩ : ∃ c, n.children[k]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [BoundaryA_at hn, BoundaryA_child hn hc] at *
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact hno _ hl
      · cases hc
  · exfalso
    obtain ⟨c, hc⟩ : ∃ c, n.children[k]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [BoundaryA_at hn, BoundaryA_child hn hc] at *
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact hno _ hl
      · cases hc

/-- Along `⪯`, the first boundary observing a location at `ρ`, from one
observing none, follows a T-LetLoc-Start at `ρ`'s region standing between,
whose continuation's input observes the location on the atom it binds. -/
theorem FlowLe.loc_first {E : DNode DD FD} (hwf : ∀ b, AEnv.WFAt DD E.theta (BoundaryA E b)) {u w : Boundary}
    (h : FlowLe E u w) {ρ : Pos} (hno : ∀ l, ¬ AObs DD E.theta (BoundaryA E u) ρ (.loc l)) {l : Loc}
    (hl : AObs DD E.theta (BoundaryA E w) ρ (.loc l)) :
    ∃ a n L, E.subAt a = some n ∧ n.rule = .tStart ∧ n.binder = some (Loc.root L ρ.region) ∧
      FlowLe E u (a, false) ∧ FlowLe E (a ++ [0], false) w ∧
      AObs DD E.theta (BoundaryA E (a ++ [0], false)) ρ (.loc ⟨L, ρ⟩) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hl (hno _)
  | head he hrest ih =>
    rename_i u x
    by_cases hx : ∃ l', AObs DD E.theta (BoundaryA E x) ρ (.loc l')
    · obtain ⟨l', hl'⟩ := hx
      obtain ⟨a, n, hn, rfl, rfl, hr, hb⟩ := he.loc_appear (hwf _) hno hl'
      have hp := hl'.pos
      obtain ⟨la, lq⟩ := l'
      simp only at hp; subst hp
      exact ⟨a, n, la, hn, hr, hb, .refl, hrest, hl'⟩
    · obtain ⟨a, n, L, hn, hr, hb, h₁, h₂, h₃⟩ := ih (fun l' h' => hx ⟨l', h'⟩)
      exact ⟨a, n, L, hn, hr, hb, h₁.head he, h₂, h₃⟩

/-! ### lem:call-output-stable -/

/-- T-App's own premises at its input: the output location stands in `N` and
`A` observes it at its position. -/
theorem DNode.app_in {K : DNode DD FD} (hK : K.rule = .tApp) :
    K.resLoc ∈ K.inN ∧ AObs DD K.theta K.inA K.resLoc.pos (.loc K.resLoc) := by
  cases K with
  | p Θ J D => cases D; simp [DNode.rule] at hK
  | e Θ J D =>
    cases D with
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA =>
      exact ⟨hN, hA⟩
    | _ => simp [DNode.rule] at hK

/-- Down a branch along which every node's input `N` holds `l`, the region
typing environments agree at `l`'s region: a T-LetRegion on the way binds a
region fresh for its input `N`. -/
theorem DNode.theta_agree_inN : ∀ (a : List ℕ) (root n : DNode DD FD) (l : Loc),
    root.subAt a = some n →
    (∀ a₁ a₂ m, a = a₁ ++ a₂ → root.subAt a₁ = some m → l ∈ m.inN) →
    root.theta l.pos.region = n.theta l.pos.region
  | [], root, n, l, h, _ => by
    simp only [DNode.subAt, Option.some.injEq] at h; subst h; rfl
  | i :: a, root, n, l, h, hN => by
    simp only [DNode.subAt] at h
    cases hc : root.children[i]? with
    | none => simp [hc] at h
    | some c =>
      rw [hc, Option.bind_some] at h
      have hmem := List.mem_of_getElem? hc
      have h0 : l ∈ root.inN := hN [] (i :: a) root rfl rfl
      have hstep : root.theta l.pos.region = c.theta l.pos.region := by
        by_cases hr : root.rule = .tRegion
        · cases root with
          | p Θ J D => cases D; simp [DNode.rule] at hr
          | e Θ J D =>
            cases D with
            | tRegion Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR =>
              simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hmem
              subst hmem
              have hne' : l.pos.region ≠ R := fun e => hfresh.2.2.2.2.1 ⟨l, h0, e⟩
              simp [DNode.theta, Function.update_of_ne hne']
            | _ => simp [DNode.rule] at hr
        · rw [DNode.child_theta_of_ne hmem hr]
      rw [hstep]
      exact DNode.theta_agree_inN a c n l h fun a₁ a₂ m e hm =>
        hN (i :: a₁) a₂ m (by simp [e]) (by simp [DNode.subAt, hc, hm])

/-- A T-App node whose output atom no `letloc` binds reads its output region
at the root's `Θ`: the output stands in every ancestor's input `N`. -/
theorem DNode.app_theta_root {E : DNode DD FD} (hcc : E.CC) {aK : List ℕ} {K : DNode DD FD}
    (hK : E.subAt aK = some K) (hKr : K.rule = .tApp) (hfree : FreeAtom E K.resLoc.atom) :
    E.theta K.resLoc.pos.region = K.theta K.resLoc.pos.region := by
  obtain ⟨hN, -⟩ := DNode.app_in hKr
  refine DNode.theta_agree_inN aK E K K.resLoc hK fun a₁ a₂ m e hm => ?_
  subst e
  have hKnv : ¬ E.IsValuePremiseAt (a₁ ++ a₂) := fun hv => by
    rcases DNode.rule_of_valuePremise hK hv with h | h <;> rw [hKr] at h <;> cases h
  have hle := (flow_below E hcc a₂ K hK hKnv).1
  by_contra hl
  have := free_not_reenter E hfree hle (by rw [BoundaryN_at hm]; exact hl)
  rw [BoundaryN_at hK] at this
  exact this hN

/-- From a T-DataConstructor's input boundary, any other boundary it precedes
is preceded by its output boundary. -/
theorem FlowLe.leaf_out {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    (hr : n.rule = .tData) {w : Boundary} (h : FlowLe E (a, false) w) (hw : w ≠ (a, false)) :
    FlowLe E (a, true) w := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨x, he, hx⟩
  · exact absurd rfl hw
  · rcases FlowEdge.from_in hn he with ⟨-, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩
    · exact hx
    · rw [hr] at h'; simp at h'
    · rw [hr] at h'; simp at h'

/-- The entry at a boundary before `In(K)` that observes a location at the
output's position is the output. -/
theorem call_entry_eq {J : Judg} (D : HasType DD FD Θ J) {aK : List ℕ} {K : DNode DD FD}
    (hK : (DNode.e _ J D).subAt aK = some K) (hKr : K.rule = .tApp)
    (hfree : FreeAtom (DNode.e _ J D) K.resLoc.atom) {b : Boundary} (hb : FlowLe (DNode.e _ J D) b (aK, false))
    {E₀ : Loc} (h₀ : AObs DD Θ (BoundaryA (DNode.e _ J D) b) K.resLoc.pos (.loc E₀)) : E₀ = K.resLoc := by
  obtain ⟨hN, hA⟩ := DNode.app_in hKr
  have hAK : AObs DD Θ (BoundaryA (DNode.e _ J D) (aK, false)) K.resLoc.pos (.loc K.resLoc) := by
    -- `K`'s `Θ` extends the root's, which types the output's region (`h₀`)
    rw [BoundaryA_at hK]
    exact (AObs.theta_congr (h₀.theta_ext_eq (DNode.subAt_theta_ext hK)) _).2 hA
  obtain ⟨ss, hss, hcase, -⟩ := lem_entry_provenance _ hb h₀ hAK
  rcases hcase with ⟨-, h⟩ | ⟨a, n, -, hn, -, ⟨ρb, le, hle⟩, -⟩ | ⟨a, n, hlast, hn, hr, -, -, -, -, -, -, -, -, hb₂⟩
  · exact h.symm
  · exact absurd ⟨a, n, _, hn, DNode.letlocEntry_binder hle, rfl⟩ hfree
  · exfalso
    obtain ⟨lp, a', hlast', -, -, n', hn', -, ⟨-, hout, -⟩, -⟩ := EntrySeq.last hss (by rintro rfl; simp at hlast)
    rw [hlast] at hlast'; cases hlast'
    rw [hn] at hn'; cases hn'
    have hne : (aK, false) ≠ (a, false) := by
      intro e; cases e; rw [hn] at hK; cases hK; rw [hr] at hKr; simp at hKr
    have hle := FlowLe.leaf_out hn hr hb₂ hne
    have habs : K.resLoc ∉ BoundaryN (DNode.e _ J D) (a, true) := by
      rw [BoundaryN_at hn]; exact hout hr
    have := free_not_reenter _ hfree hle habs
    rw [BoundaryN_at hK] at this
    exact this hN

/-- An observation after a family update that keeps each old value or writes
`L`: one the old family already made, or `L` at a position the old family left
undefined. No allocation sort is read. -/
theorem AObs.set_new {A : AEnv} {R : Region} {F G : Path → Option Atom} {L : Atom}
    (hF : A R = some (.started F)) (hG : ∀ π, G π = F π ∨ G π = some L) {ρ : Pos} {l : Loc}
    (h : AObs DD Θ (A.set R (.started G)) ρ (.loc l)) :
    (∃ l', AObs DD Θ A ρ (.loc l')) ∨
      (ρ.region = R ∧ l = ⟨L, ρ⟩ ∧ F ρ.path = none ∧ G ρ.path = some L) := by
  obtain ⟨hrp, h'⟩ := h
  by_cases hr : ρ.region = R
  · subst hr
    rcases h' with ⟨h', -⟩ | ⟨F', x, hF', hx, e'⟩
    · simp [AEnv.set] at h'
    · simp only [AEnv.set, Function.update_self, Option.some.injEq, AState.started.injEq] at hF'
      subst hF'
      cases e'
      cases hFp : F ρ.path with
      | some y => exact Or.inl ⟨⟨y, ρ⟩, hrp, Or.inr ⟨F, y, hF, hFp, rfl⟩⟩
      | none =>
        rcases hG ρ.path with h1 | h1
        · rw [h1, hFp] at hx; cases hx
        · rw [h1] at hx; cases hx
          exact Or.inr ⟨rfl, rfl, rfl, h1⟩
  · exact Or.inl ⟨l, hrp, by simpa [AEnv.set, Function.update_of_ne hr] using h'⟩

theorem famDescUpdate_cases (Θn : Theta) (F : Path → Option Atom) (R : Region) (π : Path) (L : Atom) :
    ∀ π', famDescUpdate DD Θn F R π L π' = F π' ∨ famDescUpdate DD Θn F R π L π' = some L := by
  intro π'; unfold famDescUpdate; split_ifs <;> simp

theorem famUpdate_cases (F : Path → Option Atom) (π : Path) (L : Atom) :
    ∀ π', famUpdate F π L π' = F π' ∨ famUpdate F π L π' = some L := by
  intro π'; unfold famUpdate; by_cases h : π' = π
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- One edge of `◁`, read without any allocation sort: where the source
observes no location at `ρ` and the target observes `l`, the edge enters the
continuation of a `letloc` binding `l`'s atom, or it is a T-DataConstructor
leaf whose output `N` does not hold `l` (the installed location is its
destination or a location on the destination's atom below it, both outside the
output pending set: lem:constructor-nursery-clear). -/
theorem FlowEdge.loc_install {E : DNode DD FD} {u v : Boundary} (he : FlowEdge E u v)
    {ρ : Pos} (hno : ∀ l, ¬ AObs DD E.theta (BoundaryA E u) ρ (.loc l))
    {l : Loc} (hl : AObs DD E.theta (BoundaryA E v) ρ (.loc l)) :
    (∃ a n b, E.subAt a = some n ∧ u = (a, false) ∧ n.binder = some b ∧ b.atom = l.atom) ∨
      (∃ a n, E.subAt a = some n ∧ u = (a, false) ∧ v = (a, true) ∧ l ∉ n.outN) := by
  obtain ⟨a, n, hn, h⟩ := he
  rcases h with ⟨hr, hnv, rfl, rfl⟩ | ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
      ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hr, k, hk, hkl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · -- a leaf: only T-DataConstructor writes
    rw [BoundaryA_at hn] at hl hno
    simp only [Bool.false_eq_true, ite_false, ite_true] at hl hno
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θn J D =>
      have hcl : ∀ {K : Con} {l : Loc} {vs : List Val}, J.e = .datacon K l vs → ∀ {τR τ : Ty},
          Θn l.pos.region = some τR → TypeAt DD τR l.pos.path τ → ∀ {π' : Path}, PathOf DD τ π' →
          π' ≠ [] → ∀ x ∈ J.N', x.pos ≠ l.pos.extend π' :=
        by
          intro K l vs he τR τ hR hτ π' hπ' hne
          exact lem_constructor_nursery_clear D he hR hτ hπ' hne
      cases D with
      | tVar => exact absurd hl (hno _)
      | tLoc => exact absurd hl (hno _)
      | tApp => exact absurd hl (hno _)
      | tData Γ Sg C A N U K L ρb vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN hlink hNchain
          hbelow hAentry hUfac hUself hF =>
        right
        refine ⟨a, _, hn, rfl, rfl, ?_⟩
        rcases AObs.set_new hF (famDescUpdate_cases Θn F ρb.region ρb.path L) hl with
          ⟨l', hl'⟩ | ⟨hreg, rfl, hFn, hGs⟩
        · exact absurd hl' (hno _)
        · have hd : InDesc DD Θn ρb.region ρb.path ρ.path := by
            by_contra hnd
            simp only [famDescUpdate, hnd, ite_false, hFn] at hGs
            cases hGs
          obtain ⟨τR', τp, πc, hR', hτp, hπc, hpath⟩ := hd
          rw [hR] at hR'; cases hR'
          obtain rfl := hτp.functional hτ
          have hρ : ρ = ρb.extend πc := by
            obtain ⟨r, p⟩ := ρ; obtain ⟨rb, pb⟩ := ρb
            simp only [Pos.extend, Pos.mk.injEq] at hreg hpath ⊢
            exact ⟨hreg, hpath⟩
          intro hx
          by_cases hπ : πc = []
          · subst hπ
            refine hx.1.1.2 ?_
            show (⟨L, ρ⟩ : Loc) = ⟨L, ρb⟩
            rw [hρ]; simp [Pos.extend]
          · exact hcl rfl hR hτ hπc hπ _ hx hρ
      | _ => simp [DNode.rule] at hr
  · -- a continuation premise's input
    cases n with
    | p Θ J D =>
      cases D with
      | tPat =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at *
        exact absurd hl (hno _)
    | e Θ J D =>
      cases D with
      | tRegion Γ Sg C A N U A'' N' U' R₀ τ e t hdom hfresh D hne hNR hUR =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, ite_false, DNode.inA] at hl hno
        exfalso
        obtain ⟨hrp, h'⟩ := hl
        by_cases hr : ρ.region = R₀
        · rcases h' with ⟨-, h'⟩ | ⟨F, L, hF, -, -⟩
          · cases h'
          · simp [AEnv.insertUnstarted, hr] at hF
        · exact hno l ⟨hrp, by simpa [AEnv.insertUnstarted, Function.update_of_ne hr] using h'⟩
      | tStart Γ Sg C A N U A'' N'' U' L R₀ τ e t hA₀ hτ hfresh hN'' hres D =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, ite_false, DNode.inA] at hl hno
        obtain ⟨hrp, h'⟩ := hl
        by_cases hr : ρ.region = R₀
        · left
          refine ⟨a, _, _, hn, rfl, rfl, ?_⟩
          rcases h' with ⟨h', -⟩ | ⟨F, L', hF, hL', e'⟩
          · simp [AEnv.start, hr] at h'
          · simp only [AEnv.start, hr, Function.update_self, Option.some.injEq, AState.started.injEq] at hF
            subst hF
            simp only [constFam] at hL'
            split_ifs at hL' with hp
            · cases hL'; cases e'; rfl
        · exact absurd ⟨hrp, by simpa [AEnv.start, Function.update_of_ne hr] using h'⟩ (hno l)
      | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρb K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
          hothers hfresh hN'' hres hF D =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, ite_false, DNode.inA] at hl hno
        rcases AObs.set_new hF (famDescUpdate_cases Θ F ρb.region ρb.path L) hl with
          ⟨l', hl'⟩ | ⟨-, rfl, -, -⟩
        · exact absurd hl' (hno _)
        · exact Or.inl ⟨a, _, _, hn, rfl, rfl, rfl⟩
      | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρb K j τ' F e t hA hN hS hU hty hchain hfresh hN''
          hres hF D =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, ite_false, DNode.inA] at hl hno
        rcases AObs.set_new hF (famUpdate_cases F ρb.path L) hl with ⟨l', hl'⟩ | ⟨-, rfl, -, -⟩
        · exact absurd hl' (hno _)
        · exact Or.inl ⟨a, _, _, hn, rfl, rfl, rfl⟩
      | tAfter Γ Sg C A N U A'' N'' U' L L' ρb τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
          hN'' hres hF D =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [Bool.false_eq_true, ite_false, DNode.inA] at hl hno
        rcases AObs.set_new hF (famDescUpdate_cases Θ F ρb.region ρb.path L) hl with
          ⟨l', hl'⟩ | ⟨-, rfl, -, -⟩
        · exact absurd hl' (hno _)
        · exact Or.inl ⟨a, _, _, hn, rfl, rfl, rfl⟩
      | _ => simp [DNode.rule] at hr
  · -- a continuation premise's output is the rule's
    exfalso
    cases n with
    | p Θ J D =>
      cases D with
      | tPat => rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact hno _ hl
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      case tRegion R₀ τ e t hfresh hne hNR hUR hdom D =>
        rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ D) rfl] at *
        simp only [ite_true, DNode.outA] at hl hno
        obtain ⟨hrp, h'⟩ := hl
        by_cases hr₀ : ρ.region = R₀
        · rcases h' with ⟨h', -⟩ | ⟨F, L, hF, -, -⟩ <;> simp [AEnv.remove, hr₀] at *
        · exact hno l ⟨hrp, by simpa [AEnv.remove, Function.update_of_ne hr₀] using h'⟩
      all_goals
        (rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact hno _ hl)
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryA_at hn, BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact hno _ hl
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryA_child hn (k := 0) (c := .e _ _ _) rfl] at hno
      rw [BoundaryA_child hn (k := 1) (c := .e _ _ _) rfl] at hl
      exact hno _ (by simpa [DNode.outA, DNode.inA] using hl)
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryA_at hn, BoundaryA_child hn (k := 1) (c := .e _ _ _) rfl] at *; exact hno _ hl
  · exfalso
    obtain ⟨c, hc⟩ : ∃ c, n.children[k]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [BoundaryA_at hn, BoundaryA_child hn hc] at *
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact hno _ hl
      · cases hc
  · exfalso
    obtain ⟨c, hc⟩ : ∃ c, n.children[k]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [BoundaryA_at hn, BoundaryA_child hn hc] at *
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact hno _ hl
      · cases hc

/-- Along `⪯`, from a boundary observing no location at `ρ` to one observing
`l`: some boundary between observes a location installed there, by a `letloc`
binding its atom or by a T-DataConstructor leaving it out of its output `N`. -/
theorem FlowLe.loc_install_first {E : DNode DD FD} {u w : Boundary} (h : FlowLe E u w) {ρ : Pos}
    (hno : ∀ l, ¬ AObs DD E.theta (BoundaryA E u) ρ (.loc l)) {l : Loc}
    (hl : AObs DD E.theta (BoundaryA E w) ρ (.loc l)) :
    ∃ v l', FlowLe E v w ∧ AObs DD E.theta (BoundaryA E v) ρ (.loc l') ∧
      ((∃ a n b, E.subAt a = some n ∧ n.binder = some b ∧ b.atom = l'.atom) ∨
       (∃ a n, E.subAt a = some n ∧ v = (a, true) ∧ l' ∉ n.outN)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hl (hno _)
  | head he hrest ih =>
    rename_i u x
    by_cases hx : ∃ l', AObs DD E.theta (BoundaryA E x) ρ (.loc l')
    · obtain ⟨l', hl'⟩ := hx
      rcases he.loc_install hno hl' with ⟨a, n, b, hn, -, hb, hba⟩ | ⟨a, n, hn, -, hv, hout⟩
      · exact ⟨x, l', hrest, hl', Or.inl ⟨a, n, b, hn, hb, hba⟩⟩
      · exact ⟨x, l', hrest, hl', Or.inr ⟨a, n, hn, hv, hout⟩⟩
    · exact ih (fun l' h' => hx ⟨l', h'⟩)

/-- lem:call-output-stable. `K` is a T-App instance of the clause-complete `D`
at address `aK`, with output location `L_out^{ρ_out} = K.resLoc`, and no
`letloc` of `D` binds `L_out` (`FreeAtom`). At every boundary `b ⪯ In(K)`,
`L_out^{ρ_out} ∈ N(b)` and `A(b)(ρ_out) = L_out^{ρ_out}`. No allocation sort is
assumed (as in the statement): where `A(b)` observes no location at `ρ_out`, the
location observed at `In(K)` was installed between, by a `letloc` binding
`L_out` (excluded) or by a T-DataConstructor leaving it out of its output `N`
(excluded by the pending membership along the way; `FlowLe.loc_install_first`). -/
theorem lem_call_output_stable {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    {aK : List ℕ} {K : DNode DD FD}
    (hK : (DNode.e _ J D).subAt aK = some K) (hKr : K.rule = .tApp)
    (hfree : FreeAtom (DNode.e _ J D) K.resLoc.atom) :
    ∀ b, FlowLe (DNode.e _ J D) b (aK, false) →
      K.resLoc ∈ BoundaryN (DNode.e _ J D) b ∧
        AObs DD Θ (BoundaryA (DNode.e _ J D) b) K.resLoc.pos (.loc K.resLoc) := by
  obtain ⟨hN, hA⟩ := DNode.app_in hKr
  have hpend : ∀ b, FlowLe (DNode.e _ J D) b (aK, false) → K.resLoc ∈ BoundaryN (DNode.e _ J D) b := by
    intro b hb
    by_contra hn
    have := free_not_reenter _ hfree hb hn
    rw [BoundaryN_at hK] at this
    exact this hN
  intro b hb
  refine ⟨hpend b hb, ?_⟩
  by_cases hx : ∃ E₀, AObs DD Θ (BoundaryA (DNode.e _ J D) b) K.resLoc.pos (.loc E₀)
  · obtain ⟨E₀, h₀⟩ := hx
    rwa [call_entry_eq D hK hKr hfree hb h₀] at h₀
  · -- no location observed at `b`: the one observed at `In(K)` was installed in between
    exfalso
    have hAK : AObs DD Θ (BoundaryA (DNode.e _ J D) (aK, false)) K.resLoc.pos (.loc K.resLoc) := by
      rw [BoundaryA_at hK]
      exact (AObs.theta_congr (DNode.app_theta_root (E := DNode.e _ J D) hcc hK hKr hfree) _).2 hA
    obtain ⟨v, l', hvw, hobs, hcase⟩ := FlowLe.loc_install_first hb (fun l h => hx ⟨l, h⟩) hAK
    have heq := call_entry_eq D hK hKr hfree hvw hobs
    subst heq
    rcases hcase with ⟨a, n, b', hn, hbind, hba⟩ | ⟨a, n, hn, rfl, hout⟩
    · exact hfree ⟨a, n, b', hn, hbind, hba⟩
    · have := hpend _ hvw
      rw [BoundaryN_at hn] at this
      exact hout this

end SoCal

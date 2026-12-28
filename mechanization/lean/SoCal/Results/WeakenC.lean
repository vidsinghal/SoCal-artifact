/-
lem:weaken-c: weakening the location-constraint environment.

The weakened derivation is built node for node (`DNode.Corr`): at every
judgment the location-constraint environment is the judgment's own overlaid
on `C₁`, so `C₁`'s added entries sit under the entries the enclosing
`letloc`s add. At the root, where `C ⊆ C₁`, that is `C₁`.

The statement's restriction 2 is indexed by the judgments of the derivation
and reads each at that judgment's own environment (`CRootOK`, `NodeCOK`);
restriction 3 is stated at the T-App nodes it concerns. "Added entry" is an
entry of `C₁` at a key the environment in question does not carry.
-/
import SoCal.Results.TransformTraces

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- `C` overlaid on `C₁`: `C`'s entry where it has one, `C₁`'s elsewhere. -/
def CEnv.overlay (C C₁ : CEnv) : CEnv := fun k => (C k).or (C₁ k)

theorem CEnv.overlay_of_le {C C₁ : CEnv} (h : ∀ k le, C k = some le → C₁ k = some le) :
    C.overlay C₁ = C₁ := by
  funext k
  cases hk : C k with
  | none => simp [CEnv.overlay, hk]
  | some le => simp [CEnv.overlay, hk, h k le hk]

theorem CEnv.overlay_update (C C₁ : CEnv) (k : Loc) (v : LocExpr) :
    CEnv.overlay (Function.update C k (some v)) C₁ = Function.update (C.overlay C₁) k (some v) := by
  funext k'
  by_cases e : k' = k
  · subst e; simp [CEnv.overlay]
  · simp [CEnv.overlay, Function.update_of_ne e]

theorem CEnv.overlay_some {C C₁ : CEnv} {k : Loc} {le : LocExpr} (h : C.overlay C₁ k = some le) :
    C k = some le ∨ (C k = none ∧ C₁ k = some le) := by
  cases hk : C k with
  | none => simp only [CEnv.overlay, hk, Option.none_or] at h; exact Or.inr ⟨rfl, h⟩
  | some le' => simp only [CEnv.overlay, hk, Option.some_or] at h; exact Or.inl h

theorem CEnv.overlay_of_some {C C₁ : CEnv} {k : Loc} {le : LocExpr} (h : C k = some le) :
    C.overlay C₁ k = some le := by
  simp [CEnv.overlay, h]

/-- The rewriting of a judgment. -/
def cwJ (C₁ : CEnv) (J : Judg) : Judg := { J with C := J.C.overlay C₁ }
def cwP (C₁ : CEnv) (J : PJudg) : PJudg := { J with C := J.C.overlay C₁ }

/-! ### The restrictions -/

/-- An entry `k ↦ le` avoids the binders `ab`, `rb` (def:avoids: key and value
are both checked). -/
def EntryAvoids (k : Loc) (le : LocExpr) (ab : List (Atom × Expr)) (rb : List (Region × Expr)) : Prop :=
  (k.atom ∉ ab.map Prod.fst ∧ ∀ l ∈ le.locs, l.atom ∉ ab.map Prod.fst) ∧
  (k.pos.region ∉ rb.map Prod.fst ∧ (∀ l ∈ le.locs, l.pos.region ∉ rb.map Prod.fst) ∧
    ∀ R ∈ le.bareRegions, R ∉ rb.map Prod.fst)

/-- Restriction 1: every entry `C₁` adds to `C` avoids the binders. -/
def CkOK (C₁ C : CEnv) (ab : List (Atom × Expr)) (rb : List (Region × Expr)) : Prop :=
  ∀ k le, C₁ k = some le → C k = none → EntryAvoids k le ab rb

theorem CkOK.mono {C₁ C C' : CEnv} {ab ab' : List (Atom × Expr)} {rb rb' : List (Region × Expr)}
    (h : CkOK C₁ C ab rb) (hC : ∀ k, C' k = none → C k = none) (ha : ∀ a ∈ ab', a ∈ ab)
    (hr : ∀ r ∈ rb', r ∈ rb) : CkOK C₁ C' ab' rb' := by
  have ha' : ∀ a, a ∈ ab'.map Prod.fst → a ∈ ab.map Prod.fst := by
    intro a h; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h; exact List.mem_map_of_mem (ha p hp)
  have hr' : ∀ a, a ∈ rb'.map Prod.fst → a ∈ rb.map Prod.fst := by
    intro a h; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h; exact List.mem_map_of_mem (hr p hp)
  intro k le h₁ h₂
  obtain ⟨⟨a₁, a₂⟩, r₁, r₂, r₃⟩ := h k le h₁ (hC k h₂)
  exact ⟨⟨fun h => a₁ (ha' _ h), fun l hl h => a₂ l hl (ha' _ h)⟩,
    fun h => r₁ (hr' _ h), fun l hl h => r₂ l hl (hr' _ h), fun R hR h => r₃ R hR (hr' _ h)⟩

/-- No entry `C₁` adds to `C` is an `advanceField` form at `k`. -/
def NoAdvAdded (C₁ C : CEnv) (k : Loc) : Prop := ∀ le, C₁ k = some le → C k = none → ¬ le.IsAdvField

/-- Restrictions 2 and 3 at one node, read at the environment `C`: a data
constructor's destination; an application's output root and the non-root
positions of its output family, none of which an added entry names as its
predecessor; and the chain root T-LetLoc-Advance-Tags reads. -/
def NodeCOK (C₁ C : CEnv) : DNode DD FD → Prop
  | .e _ _ (.tData (L := L) (ρ := ρ) ..) => NoAdvAdded C₁ C ⟨L, ρ⟩
  | .e _ _ (.tApp (ts := ts) (lout := lout) ..) => NoAdvAdded C₁ C lout ∧
      ∀ πc, PathOf DD ts.res.ty πc → πc ≠ [] → NoAdvAdded C₁ C ⟨lout.atom, lout.pos.extend πc⟩ ∧
        ∀ k le, C₁ k = some le → C k = none → le.pred ≠ some ⟨lout.atom, lout.pos.extend πc⟩
  | .e _ _ (.tAdvTags (L₀ := L₀) (ρ := ρ) ..) => NoAdvAdded C₁ C ⟨L₀, ρ⟩
  | _ => True

/-- Restrictions 2 and 3 at every node of a derivation, each read at the
node's own environment when `C` is that node's (the root reading). -/
def CRootOK (C₁ : CEnv) (n : DNode DD FD) : Prop :=
  ∀ a m, n.subAt a = some m → NodeCOK C₁ (match m with | .e _ J _ => J.C | .p _ J _ => J.C) m

theorem NoAdvAdded.mono {C₁ C C' : CEnv} {k : Loc} (h : NoAdvAdded C₁ C k) (hC : ∀ k, C' k = none → C k = none) :
    NoAdvAdded C₁ C' k := fun le h₁ h₂ => h le h₁ (hC k h₂)

/-- A node's own environment. -/
def DNode.cenv : DNode DD FD → CEnv
  | .e _ J _ => J.C
  | .p _ J _ => J.C

theorem CRootOK.child {C₁ : CEnv} {n c : DNode DD FD} (h : CRootOK C₁ n) {i : ℕ}
    (hc : n.children[i]? = some c) : CRootOK C₁ c := fun a m hm =>
  h (i :: a) m (by simp [DNode.subAt, hc, hm])

theorem CRootOK.root {C₁ : CEnv} {n : DNode DD FD} (h : CRootOK C₁ n) :
    NodeCOK C₁ n.cenv n := by
  have := h [] n rfl
  cases n <;> exact this

/-! ### Reading the overlaid environment -/

theorem inFieldLinks_overlay {C₁ C : CEnv} {l : Loc} (h : ¬ InFieldLinks C l) (hn : NoAdvAdded C₁ C l) :
    ¬ InFieldLinks (C.overlay C₁) l := by
  rintro ⟨le, hle, hadv⟩
  rcases CEnv.overlay_some hle with h' | ⟨h₁, h₂⟩
  · exact h ⟨le, h', hadv⟩
  · exact hn le h₂ h₁ hadv

theorem inSources_overlay {C₁ C : CEnv} {l : Loc} (h : ¬ InSources C l)
    (hn : ∀ k le, C₁ k = some le → C k = none → le.pred ≠ some l) : ¬ InSources (C.overlay C₁) l := by
  rintro ⟨k, le, hle, hp⟩
  rcases CEnv.overlay_some hle with h' | ⟨h₁, h₂⟩
  · exact h ⟨k, le, h', hp⟩
  · exact hn k le h₂ h₁ hp

theorem chainRoot_overlay {C₁ C : CEnv} {l l₀ : Loc} (h : ChainRoot C l l₀) (hn : NoAdvAdded C₁ C l₀) :
    ChainRoot (C.overlay C₁) l l₀ := by
  obtain ⟨hp, hnl, k, ls, h₀, hk, hlinks⟩ := h
  refine ⟨hp, inFieldLinks_overlay hnl hn, k, ls, h₀, hk, fun i h₁ h₂ => ?_⟩
  obtain ⟨K, ki, t, e⟩ := hlinks i h₁ h₂
  exact ⟨K, ki, t, CEnv.overlay_of_some e⟩

theorem fieldChain_overlay {C₁ C : CEnv} {l₀ : Loc} {K : Con} {j : ℕ} {l' : Loc}
    (h : FieldChain DD C l₀ K j l') : FieldChain DD (C.overlay C₁) l₀ K j l' := by
  obtain ⟨h₁, h₂, ls, h₀, hj, hlinks⟩ := h
  refine ⟨h₁, h₂, ls, h₀, hj, fun k hk₁ hk₂ => ?_⟩
  obtain ⟨τk, ht, e⟩ := hlinks k hk₁ hk₂
  exact ⟨τk, ht, CEnv.overlay_of_some e⟩

theorem atomFresh_cw {C₁ : CEnv} {L : Atom} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {ab : List (Atom × Expr)} {rb : List (Region × Expr)}
    (h : AtomFreshEnvs L Γ Sg C A N U) (hw : CkOK C₁ C ab rb) (hL : L ∈ ab.map Prod.fst) :
    AtomFreshEnvs L Γ Sg (C.overlay C₁) A N U := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  rintro ⟨k, le, hle, hk⟩
  rcases CEnv.overlay_some hle with h' | ⟨h₁, h₂⟩
  · exact h.2.2.1 ⟨k, le, h', hk⟩
  · obtain ⟨⟨a₁, a₂⟩, -⟩ := hw k le h₂ h₁
    rcases hk with rfl | hk
    · exact a₁ hL
    · simp only [locAtoms, List.mem_map] at hk
      obtain ⟨l, hl, rfl⟩ := hk
      exact a₂ l hl hL

theorem regionFresh_cw {C₁ : CEnv} {R : Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {ab : List (Atom × Expr)} {rb : List (Region × Expr)}
    (h : RegionFreshEnvs R Γ Sg C A N U) (hw : CkOK C₁ C ab rb) (hR : R ∈ rb.map Prod.fst) :
    RegionFreshEnvs R Γ Sg (C.overlay C₁) A N U := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  rintro ⟨k, le, hle, hk⟩
  rcases CEnv.overlay_some hle with h' | ⟨h₁, h₂⟩
  · exact h.2.2.1 ⟨k, le, h', hk⟩
  · obtain ⟨-, r₁, r₂, r₃⟩ := hw k le h₂ h₁
    rcases hk with rfl | hk | hk
    · exact r₁ hR
    · simp only [locRegions, List.mem_map] at hk
      obtain ⟨l, hl, rfl⟩ := hk
      exact r₂ l hl hR
    · exact r₃ _ hk hR

theorem update_none {C : CEnv} {k k' : Loc} {v : LocExpr} (h : Function.update C k (some v) k' = none) :
    C k' = none := by
  by_cases e : k' = k
  · subst e; simp at h
  · simpa [Function.update_of_ne e] using h

/-! ### The induction -/

/-- The weakening, node for node. -/
theorem HasType.weakenC (C₁ : CEnv) {J : Judg} (D : HasType DD FD Θ J) :
    CkOK C₁ J.C J.e.atomBinders J.e.regionBinders → CRootOK C₁ (DNode.e _ J D) →
    ∃ D' : HasType DD FD Θ (cwJ C₁ J), DNode.Corr (cwJ C₁) (cwP C₁) (DNode.e _ J D) (DNode.e _ _ D') := by
  refine HasType.rec
    (motive_1 := fun Θ J D => CkOK C₁ J.C J.e.atomBinders J.e.regionBinders → CRootOK C₁ (DNode.e _ J D) →
      ∃ D' : HasType DD FD Θ (cwJ C₁ J), DNode.Corr (cwJ C₁) (cwP C₁) (DNode.e _ J D) (DNode.e _ _ D'))
    (motive_2 := fun Θ J D => CkOK C₁ J.C J.pat.atomBinders J.pat.regionBinders →
      CRootOK C₁ (DNode.p _ J D) →
      ∃ D' : PatType DD FD Θ (cwP C₁ J), DNode.Corr (cwJ C₁) (cwP C₁) (DNode.p _ J D) (DNode.p _ _ D'))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _ _
    exact ⟨.tVar _ _ _ _ _ _ x τ τR l hΓ hS hR hτ, DNode.Corr.leaf rfl rfl rfl rfl⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _ _
    exact ⟨.tLoc _ _ _ _ _ _ τ τR l hS hR hτ, DNode.Corr.leaf rfl rfl rfl rfl⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hw hr
    obtain ⟨D₁', c₁⟩ := ih₁ (hw.mono (fun _ h => h)
      (fun a h => by simp [Expr.atomBinders, h]) (fun r h => by simp [Expr.regionBinders, h]))
      (hr.child (i := 0) rfl)
    obtain ⟨D₂', c₂⟩ := ih₂ (hw.mono (fun _ h => h)
      (fun a h => by simp [Expr.atomBinders, h]) (fun r h => by simp [Expr.regionBinders, h]))
      (hr.child (i := 1) rfl)
    exact ⟨.tLet _ _ _ _ _ _ _ _ _ _ _ _ x τ₁ l _ _ _ D₁' D₂',
      DNode.Corr.of_children rfl rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact c₁
        | 1, _ => exact c₂⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hw hr
    obtain ⟨Dv', cv⟩ := ihv (hw.mono (fun _ h => h)
      (fun a h => by simp [Expr.atomBinders] at h) (fun r h => by simp [Expr.regionBinders] at h))
      (hr.child (i := 0) rfl)
    have hpe := fun i : Fin pats.length => ihp i (hw.mono (fun _ h => h)
      (fun a h => by
        simp only [Expr.atomBinders, Pat.mem_listAtomBinders]
        exact ⟨_, List.getElem_mem _, h⟩)
      (fun r h => by
        simp only [Expr.regionBinders, Pat.mem_listRegionBinders]
        exact ⟨_, List.getElem_mem _, h⟩))
      (hr.child (i := i.1 + 1) (by simp [DNode.children, List.getElem?_ofFn]))
    let Dp' := fun i => Classical.choose (hpe i)
    have cp : ∀ i, DNode.Corr (cwJ C₁) (cwP C₁) (DNode.p _ _ (Dpat i)) (DNode.p _ _ (Dp' i)) :=
      fun i => Classical.choose_spec (hpe i)
    refine ⟨.tCase _ _ _ _ _ _ _ _ _ v τs'' ls pats _ Dv' hd hc Dp', ?_⟩
    refine DNode.Corr.of_children rfl rfl (by simp [DNode.children]) fun i h h' => ?_
    cases i with
    | zero => exact cv
    | succ i =>
      have hi : i < pats.length := by simpa [DNode.children] using h
      simp only [DNode.children, List.getElem_cons_succ, List.getElem_ofFn]
      exact cp ⟨i, hi⟩
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hw hr
    obtain ⟨D', c⟩ := ih (hw.mono (fun _ h => update_none h)
      (fun a h => by simp [Expr.atomBinders, h]) (fun r h => by simp [Expr.regionBinders, h]))
      (hr.child (i := 0) rfl)
    have h₁ := D'.judg_eq
    conv at h₁ => rhs; simp only [cwJ, CEnv.overlay_update]
    refine ⟨.tStart _ _ _ _ _ _ _ _ _ L R τ _ _ hA hτ
      (atomFresh_cw hfresh hw (by simp [Expr.atomBinders, Loc.root])) hN'' hres (HasType.cast h₁ D'), ?_⟩
    exact DNode.Corr.of_children rfl rfl rfl fun i h h' => by
      match i, h with
      | 0, _ => exact c.cast_right h₁
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hw hr
    obtain ⟨D', c⟩ := ih (hw.mono (fun _ h => update_none h)
      (fun a h => by simp [Expr.atomBinders, h]) (fun r h => by simp [Expr.regionBinders, h]))
      (hr.child (i := 0) rfl)
    have hn : NoAdvAdded C₁ C ⟨L₀, ρ⟩ := hr.root
    have hD := D'.judg_eq
    conv at hD => rhs; simp only [cwJ, CEnv.overlay_update]
    refine ⟨(.tAdvTags _ _ _ _ _ _ _ _ _ L L' L₀ ρ K τR τp τs F _ _ hA hN hR hτp hK
      hself (chainRoot_overlay hroot hn) (fieldChain_overlay hchain)
      hothers (atomFresh_cw hfresh hw (by simp [Expr.atomBinders])) hN'' hres hF
      (HasType.cast hD D')), ?_⟩
    exact DNode.Corr.of_children rfl rfl rfl fun i h h' => by
      match i, h with
      | 0, _ => exact c.cast_right hD
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hw hr
    obtain ⟨D', c⟩ := ih (hw.mono (fun _ h => update_none h)
      (fun a h => by simp [Expr.atomBinders, h]) (fun r h => by simp [Expr.regionBinders, h]))
      (hr.child (i := 0) rfl)
    have hD := D'.judg_eq
    conv at hD => rhs; simp only [cwJ, CEnv.overlay_update]
    refine ⟨(.tAdvField _ _ _ _ _ _ _ _ _ L L' L₀ ρ K j τ' F _ _ hA hN hS hU hty
      (fieldChain_overlay hchain) (atomFresh_cw hfresh hw (by simp [Expr.atomBinders])) hN'' hres hF
      (HasType.cast hD D')), ?_⟩
    exact DNode.Corr.of_children rfl rfl rfl fun i h h' => by
      match i, h with
      | 0, _ => exact c.cast_right hD
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hw hr
    obtain ⟨D', c⟩ := ih (hw.mono (fun _ h => update_none h)
      (fun a h => by simp [Expr.atomBinders, h]) (fun r h => by simp [Expr.regionBinders, h]))
      (hr.child (i := 0) rfl)
    have hD := D'.judg_eq
    conv at hD => rhs; simp only [cwJ, CEnv.overlay_update]
    refine ⟨(.tAfter _ _ _ _ _ _ _ _ _ L L' ρ τR τ' F _ _ hA hS hR hτ' hU hN hnonroot
      hbelow (atomFresh_cw hfresh hw (by simp [Expr.atomBinders])) hN'' hres hF
      (HasType.cast hD D')), ?_⟩
    exact DNode.Corr.of_children rfl rfl rfl fun i h h' => by
      match i, h with
      | 0, _ => exact c.cast_right hD
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hw hr
    have hw' := hw.mono (ab' := []) (rb' := []) (fun _ h => h) (by simp) (by simp)
    have hnl : NoAdvAdded C₁ C ⟨L, ρ⟩ := hr.root
    have hfe := fun j => ihfac j (by simpa [Expr.atomBinders, Expr.regionBinders] using hw')
      (hr.child (i := j.1) (by simp [DNode.children, List.getElem?_append_left, List.getElem?_ofFn]))
    have hse := fun t => ihself t (by simpa [Expr.atomBinders, Expr.regionBinders] using hw')
      (hr.child (i := numFactored τs τ + t.1) (by
        simp [DNode.children, List.getElem?_append_right, List.getElem?_ofFn]))
    refine ⟨.tData _ _ _ _ _ _ K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀
      (fun j h₁ h₂ τj hτj => CEnv.overlay_of_some (hfac j h₁ h₂ τj hτj))
      (fun h => CEnv.overlay_of_some (htags h)) (fun k h₁ h₂ => CEnv.overlay_of_some (hafter k h₁ h₂))
      hN (inFieldLinks_overlay hlink hnl) hNchain hbelow hAentry hUfac hUself hF
      (fun j => Classical.choose (hfe j)) (fun t => Classical.choose (hse t)), ?_⟩
    refine DNode.Corr.of_children rfl rfl (by simp [DNode.children]) ?_
    exact DNode.Corr.ofFn_append (fun j => Classical.choose_spec (hfe j))
      (fun t => Classical.choose_spec (hse t))
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
      hlinks hsrcs hothers Dargs ih hw hr
    have hw' := hw.mono (ab' := []) (rb' := []) (fun _ h => h) (by simp) (by simp)
    obtain ⟨hn₀, hnf⟩ : NoAdvAdded C₁ C lout ∧
        ∀ πc, PathOf DD ts.res.ty πc → πc ≠ [] → NoAdvAdded C₁ C ⟨lout.atom, lout.pos.extend πc⟩ ∧
          ∀ k le, C₁ k = some le → C k = none → le.pred ≠ some ⟨lout.atom, lout.pos.extend πc⟩ := hr.root
    have hae := fun i => ih i (by simpa [Expr.atomBinders, Expr.regionBinders] using hw')
      (hr.child (i := i.1) (by simp [DNode.children, List.getElem?_ofFn]))
    refine ⟨.tApp _ _ _ _ _ _ f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN
      (inFieldLinks_overlay hlink hn₀) hA
      (fun πc hp hne => inFieldLinks_overlay (hlinks πc hp hne) (hnf πc hp hne).1)
      (fun πc hp hne => inSources_overlay (hsrcs πc hp hne) (hnf πc hp hne).2)
      hothers (fun i => Classical.choose (hae i)), ?_⟩
    refine DNode.Corr.of_children rfl rfl (by simp [DNode.children]) ?_
    exact DNode.Corr.ofFn (fun i => Classical.choose_spec (hae i))
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hw hr
    obtain ⟨D', c⟩ := ih (hw.mono (fun _ h => h)
      (fun a h => by simp [Expr.atomBinders, h]) (fun r h => by simp [Expr.regionBinders, h]))
      (hr.child (i := 0) rfl)
    refine ⟨.tRegion _ _ _ _ _ _ _ _ _ R τ _ _ hdom
      (regionFresh_cw hfresh hw (by simp [Expr.regionBinders])) D' hne hNR hUR, ?_⟩
    exact DNode.Corr.of_children rfl rfl rfl fun i h h' => by
      match i, h with
      | 0, _ => exact c
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hw hr
    obtain ⟨D', c⟩ := ih (hw.mono (fun _ h => h)
      (fun a h => by simp [Pat.atomBinders, h]) (fun r h => by simp [Pat.regionBinders, h]))
      (hr.child (i := 0) rfl)
    refine ⟨.tPat τs'' ls _ _ _ _ _ _ _ _ _ K bs e t τs hK hn hbind
      (fun b hb => atomFresh_cw (hfresh b hb) hw (by
        simp only [Pat.atomBinders, List.map_append, List.map_map, List.mem_append, List.mem_map]
        exact Or.inl ⟨b, hb, rfl⟩)) hLd hxd hres D', ?_⟩
    exact DNode.Corr.of_children rfl rfl rfl fun i h h' => by
      match i, h with
      | 0, _ => exact c

/-- lem:weaken-c (Weakening the location-constraint environment). If
`Γ;Σ;C;A;N;U ⊢ A';N';U';e : τ̂`, `C ⊆ C₁` as a set of pairs, and
1. every entry `C₁` adds avoids `e` (def:avoids);
2. no added entry is an `advanceField` form at a data constructor's
   destination, at a T-App's output root or non-root output-family position,
   or at the chain root a T-LetLoc-Advance-Tags judgment reads, each read at
   that judgment's own environment (`CRootOK`);
3. no added entry names, as its predecessor, a non-root position of a
   T-App's output family (`CRootOK`, at the T-App nodes);
then the judgment holds at `C₁`, with the same outputs, by a derivation
corresponding node for node to the given one (at every judgment the
environment overlaid on `C₁`). Restriction 2 at the non-root output-family
positions of a data constructor is read by no rule and is not required
(stronger). -/
theorem lem_weaken_c {Γ : TEnv} {Sg : LocSet} {C C₁ : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {e : Expr} {t : LTy} (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩)
    (hsub : ∀ k le, C k = some le → C₁ k = some le)
    (havoid : ∀ k le, C₁ k = some le → C k = none →
      k.Avoids e ∧ (∀ l ∈ le.locs, l.Avoids e) ∧ ∀ R ∈ le.bareRegions, R ∉ e.boundRegions)
    (hroot : CRootOK C₁ (DNode.e _ _ D)) :
    ∃ D' : HasType DD FD Θ ⟨Γ, Sg, C₁, A, N, U, A', N', U', e, t⟩,
      DNode.Corr (cwJ C₁) (cwP C₁) (DNode.e _ _ D) (DNode.e _ _ D') := by
  have hw : CkOK C₁ C e.atomBinders e.regionBinders := by
    intro k le h₁ h₂
    obtain ⟨⟨ka, kr⟩, hl, hR⟩ := havoid k le h₁ h₂
    exact ⟨⟨ka _ rfl, fun l hl' => (hl l hl').1 _ rfl⟩,
      kr _ rfl, fun l hl' => (hl l hl').2 _ rfl, fun R hR' => hR R hR'⟩
  obtain ⟨D', c⟩ := D.weakenC C₁ hw hroot
  have hJ : cwJ C₁ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩ = ⟨Γ, Sg, C₁, A, N, U, A', N', U', e, t⟩ := by
    simp only [cwJ, CEnv.overlay_of_le hsub]
  exact ⟨HasType.cast hJ D', by rw [DNode.e_hcast]; exact c⟩

/-- lem:weaken-c, with what it keeps (clause-completeness, the trace keys and
`MustAgree`). -/
theorem lem_weaken_c_keeps {Γ : TEnv} {Sg : LocSet} {C C₁ : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {e : Expr} {t : LTy} (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩)
    (hsub : ∀ k le, C k = some le → C₁ k = some le)
    (havoid : ∀ k le, C₁ k = some le → C k = none →
      k.Avoids e ∧ (∀ l ∈ le.locs, l.Avoids e) ∧ ∀ R ∈ le.bareRegions, R ∉ e.boundRegions)
    (hroot : CRootOK C₁ (DNode.e _ _ D)) :
    ∃ D' : HasType DD FD Θ ⟨Γ, Sg, C₁, A, N, U, A', N', U', e, t⟩,
      DNode.ShapeK id (DNode.e _ _ D) (DNode.e _ _ D') ∧ KeepsKeys D D' := by
  obtain ⟨D', c⟩ := lem_weaken_c D hsub havoid hroot
  have h : DNode.ShapeK id (DNode.e _ _ D) (DNode.e _ _ D') :=
    c.shapeK fun r J => by cases r <;> simp [Judg.keyOf, cwJ]
  exact ⟨D', h, h.keepsKeys⟩

end SoCal

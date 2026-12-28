/-
lem:future-claim-branch (factored-field consumption of an after-bound
location), with `R_f` on `D`'s T-Let first-premise descent
(`Findings.FutureClaimBranch` shows that hypothesis is needed).
Steps A–F of the proof, read along the branch `β`:
A. `β` passes through `In(J_c)` and `Out(R_f)`.
B. the first removal of `L_f^{R.π}` from `N` on `β` (lem:nursery-exit-branch,
   up to `Out(R_f)`) is a T-DataConstructor or T-App at `L_f^{R.π}` itself
   (after-confined's first conclusion along `⪯`, its second at every node, and
   for T-LetLoc-Advance-Tags, the `N_r` removal argument below);
C/D. successive first consumptions (cor:claim-removal-first, lem:claim-site),
   by well-founded induction on lem:stranded-chain's rank, end at a
   factored-field site;
E. the consumer's atom is bound by no `letloc` of `D` (the chain reaches
   `R_f`'s argument, in `D`'s input `Σ`), so both locations stand in `D`'s
   input `N` (an entry would be at a binder of that atom);
F. swf:straddler names the chain root.
-/
import SoCal.Results.StrandedChain
import SoCal.Results.ResultLoc

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### `Σ` only grows into premises -/

theorem DNode.child_inSg {n c : DNode DD FD} (hc : c ∈ n.children) {l : Loc} (hl : l ∈ n.inSg) :
    l ∈ c.inSg := by
  cases n with
  | p Θ J D =>
    cases D
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    exact Or.inl hl
  | e Θ J D =>
    cases D with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hl
      · exact Or.inl hl
    | tCase =>
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩ <;> exact hl
    | tData =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;> exact hl
    | tApp =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc; exact hl
    | tStart | tAdvTags | tAdvField | tAfter | tRegion =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hl

theorem DNode.sub_inSg : ∀ (r : List ℕ) (n m : DNode DD FD), n.subAt r = some m →
    ∀ l, l ∈ n.inSg → l ∈ m.inSg
  | [], n, m, h, l, hl => by simp only [DNode.subAt, Option.some.injEq] at h; subst h; exact hl
  | i :: r, n, m, h, l, hl => by
    simp only [DNode.subAt, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    exact DNode.sub_inSg r c m h l (DNode.child_inSg (List.mem_of_getElem? hc) hl)

/-! ### The T-Let first-premise descent at addresses (def:let-descent) -/

/-- The address `a` follows `D`'s T-Let first-premise descent: every step is
into premise `0` of a T-Let node. -/
def DNode.OnLetDescent : DNode DD FD → List ℕ → Prop
  | _, [] => True
  | n, i :: a => i = 0 ∧ n.rule = .tLet ∧ ∀ c, n.children[0]? = some c → c.OnLetDescent a

/-- lem:descent's reading at addresses: a node on the descent has the root's
input `Σ`. -/
theorem DNode.OnLetDescent.inSg : ∀ (a : List ℕ) (n m : DNode DD FD), n.OnLetDescent a →
    n.subAt a = some m → m.inSg = n.inSg
  | [], n, m, _, h => by simp only [DNode.subAt, Option.some.injEq] at h; subst h; rfl
  | i :: a, n, m, hd, h => by
    obtain ⟨rfl, hr, hc⟩ := hd
    simp only [DNode.subAt, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc0, h⟩ := h
    rw [DNode.OnLetDescent.inSg a c m (hc c hc0) h]
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc0
      subst hc0; rfl

/-! ### `R_f`'s own facts -/

/-- T-LetLoc-After's entry, argument, typing and output premises, read at a node. -/
theorem DNode.after_facts {n : DNode DD FD} (hr : n.rule = .tAfter) {lf : Loc} {le : LocExpr}
    (hle : n.letlocEntry = some (lf, le)) :
    ∃ τ' L' τR, le = .after ⟨τ', ⟨L', lf.pos⟩⟩ ∧ (⟨L', lf.pos⟩ : Loc) ∈ n.inSg ∧
      n.theta lf.pos.region = some τR ∧ TypeAt DD τR lf.pos.path τ' ∧ lf ∉ n.outN := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh hN'' hres
        hF D =>
      simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq] at hle
      obtain ⟨rfl, rfl⟩ := hle
      exact ⟨τ', L', τR, rfl, hS, hR, hτ', hN''⟩
    | _ => simp [DNode.rule] at hr

/-- The one edge out of a T-LetLoc-After node's `In` enters its continuation. -/
theorem FlowEdge.from_after {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD}
    (hn : E.subAt a = some n) (hr : n.rule = .tAfter) {w : Boundary} (he : FlowEdge E (a, false) w) :
    w = (a ++ [0], false) := by
  obtain ⟨a', n', hn', h⟩ := he
  rcases h with ⟨hr', -, h1, rfl⟩ | ⟨hr', (⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩ |
      ⟨hr', (⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩ | ⟨hr', k, hk, -, (⟨h1, rfl⟩ | ⟨h1, rfl⟩)⟩
  all_goals simp only [Prod.mk.injEq, and_true, and_false, Bool.false_eq_true] at h1
  all_goals subst h1; rw [DNode.subAt_functional hn' hn, hr] at hr'
  all_goals first | rfl | simp at hr'

/-- lem:after-confined's second conclusion, at every node of `E`: an entry keyed
on `L_f`'s atom is `R_f`'s own. A root entry would put the atom in `R_f`'s input
`C` (lem:cenv), against its freshness; an entry a `letloc` records is `R_f`'s
(binder uniqueness). -/
theorem after_entry_all (E : DNode DD FD) (hnd : E.boundList.Nodup) {a : List ℕ} {n : DNode DD FD}
    (hn : E.subAt a = some n) {lf : Loc} {le : LocExpr} (hle : n.letlocEntry = some (lf, le))
    {p : List ℕ} {m : DNode DD FD} (hm : E.subAt p = some m) {k : Loc} {e : LocExpr}
    (hk : m.inC k = some e) (hka : k.atom = lf.atom) : k = lf ∧ e = le := by
  rcases E.inC_decomp p m hm k e hk with hroot | ⟨a₀, r, B, -, -, hB, hBe⟩
  · exact absurd ⟨k, e, E.inC_mono a n hn k e hroot, Or.inl hka⟩ (n.letlocEntry_atomFresh hle).inC
  · have := DNode.binder_unique a₀ a E B n hnd hB hn (DNode.letlocEntry_binder hBe)
      (DNode.letlocEntry_binder hle) hka
    subst this
    rw [DNode.subAt_functional hB hn, hle] at hBe
    simp only [Option.some.injEq, Prod.mk.injEq] at hBe
    exact ⟨hBe.1.symm, hBe.2.symm⟩

/-- A T-LetLoc-Advance-Field's argument stands in its input `N`. -/
theorem DNode.advField_arg_inN {n : DNode DD FD} {k l : Loc} {K : Con} {j : ℕ} {t : LTy}
    (h : n.letlocEntry = some (k, .advField l K j t)) : l ∈ n.inN := by
  cases n with
  | p Θ J D => cases D; simp [DNode.letlocEntry] at h
  | e Θ J D =>
    cases D with
    | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K' j' τ' F e t' hA hN hS hU hty hchain hfresh hN'' hres
        hF D =>
      simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq, LocExpr.advField.injEq] at h
      obtain ⟨-, rfl, -, -, -⟩ := h
      exact hN
    | _ => simp [DNode.letlocEntry] at h

/-- A T-DataConstructor or T-App records its own result location. -/
theorem DNode.records_resLoc {n : DNode DD FD} (hr : n.rule = .tData ∨ n.rule = .tApp) :
    n.Records n.resLoc := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tData => exact Or.inl rfl
    | tApp => exact rfl
    | _ => simp [DNode.rule] at hr

/-! ### Atoms no `letloc` binds -/

/-- No `letloc` of `E` binds the atom. -/
def FreeAtom (E : DNode DD FD) (x : Atom) : Prop :=
  ¬ ∃ a B b, E.subAt a = some B ∧ B.binder = some b ∧ b.atom = x

/-- An atom of `E`'s input `Σ` is bound by no `letloc` of `E` (`Σ` only grows,
and a `letloc`'s freshness premise reads it). -/
theorem freeAtom_of_inSg (E : DNode DD FD) {l : Loc} (hl : l ∈ E.inSg) : FreeAtom E l.atom := by
  rintro ⟨a, B, b, hB, hb, hba⟩
  obtain ⟨le, hle⟩ := DNode.binder_letlocEntry hb
  have hf := B.letlocEntry_atomFresh hle
  have hlB := DNode.sub_inSg a E B hB l hl
  cases B with
  | e Θ J D => exact hf.2.1 ⟨l, hlB, hba.symm⟩
  | p Θ J D => exact hf.2.1 ⟨l, hlB, hba.symm⟩

theorem freeAtom_of_rank_lt (hwf : WfDecl DD) {E : DNode DD FD} (hnd : E.boundList.Nodup) (M : MEnv)
    {x : Loc} {r : ℕ ×ₗ ℕ} (hr : r.1 = 0) (h : rankLoc E hwf M x < r) : FreeAtom E x.atom := by
  rintro ⟨a, B, b, hB, hb, hba⟩
  rw [rankLoc_bound hnd hwf M hB hb hba] at h
  obtain ⟨r₁, r₂⟩ := r
  simp only at hr; subst hr
  rcases Prod.Lex.toLex_lt_toLex.1 h with h | ⟨h, -⟩ <;> simp at h

theorem rankLoc_free_fst (hwf : WfDecl DD) {E : DNode DD FD} (M : MEnv) {x : Loc}
    (h : FreeAtom E x.atom) : (rankLoc E hwf M x).1 = 0 := by
  rw [rankLoc_free hwf M h]; rfl

/-- A pending location on an atom no `letloc` binds, at any boundary, stands in
`E`'s input `N`: an entry along `⪯` is at a `letloc` binding its atom. -/
theorem free_pending_root (E : DNode DD FD) (hcc : E.CC) {x : Loc} (hx : FreeAtom E x.atom)
    {b : Boundary} (hb : b ∈ Boundaries E) (hxb : x ∈ BoundaryN E b) : x ∈ BoundaryN E ([], false) := by
  by_contra h
  obtain ⟨u', v', -, he, -, hu, hv⟩ := (flow_sandwich E hcc b hb).1.pending_enters h hxb
  obtain ⟨a, n, l, le, hn, rfl, hle, hxl, -⟩ := he.pending_entry hu hv
  exact hx ⟨a, n, l, hn, DNode.letlocEntry_binder hle, hxl.symm⟩

/-! ### Step B: the first removal of `L_f` is at `L_f` itself -/

/-- A pending location on `L_f` at a boundary after `In(J_c)` stands at `R.π` or
below, so at no proper ancestor (after-confined's first conclusion). -/
theorem after_not_anc (E : DNode DD FD) (hnd : E.boundList.Nodup) {a : List ℕ} {n : DNode DD FD}
    (hn : E.subAt a = some n) (hr : n.rule = .tAfter) {lf : Loc} {le : LocExpr}
    (hle : n.letlocEntry = some (lf, le)) {b : Boundary} (hb : FlowLe E (a ++ [0], false) b) {ρ : Pos}
    (hx : (⟨lf.atom, ρ⟩ : Loc) ∈ BoundaryN E b) {κ' : Key} {π' : Path}
    (hp : lf.pos.path = ρ.path ++ κ' :: π') : False := by
  obtain ⟨-, -, τR, τp, πc, -, -, -, h⟩ := after_confined_flow E hnd hn hr hle b hb ⟨lf.atom, ρ⟩ rfl hx
  simp only at h
  rw [hp] at h
  have := congrArg List.length h
  simp only [List.length_append, List.length_cons] at this
  omega

theorem stepB (E : DNode DD FD) (hcc : E.CC) (hnd : E.boundList.Nodup) (hsc : E.Scoped)
    {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n) (hr : n.rule = .tAfter)
    {lf : Loc} {le : LocExpr} (hle : n.letlocEntry = some (lf, le))
    {a₀ : List ℕ} {B : DNode DD FD} (hB : E.subAt a₀ = some B) (hrem : B.RemovesAs lf)
    (hle₀ : FlowLe E (a ++ [0], false) (a₀, false)) :
    (B.rule = .tData ∨ B.rule = .tApp) ∧ B.resLoc = lf := by
  obtain ⟨τ', L', -, rfl, -, -, -, -⟩ := DNode.after_facts hr hle
  have hN0 : ∀ {x : Loc}, x ∈ B.inN → x ∈ BoundaryN E (a₀, false) := fun h => by
    rw [BoundaryN_at hB]; exact h
  cases B with
  | p Θ J D => cases D; simp [DNode.RemovesAs] at hrem
  | e Θ J D =>
    cases D with
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN hlink hNchain
        hbelow hAentry hUfac hUself hF Dfac Dself =>
      simp only [DNode.RemovesAs] at hrem
      rcases hrem with h | ⟨j, hj1, hj2, h⟩ | ⟨hat, -, κ', π', hp⟩
      · exact ⟨Or.inl rfl, h.symm⟩
      · -- a field link: `C` would record an `advanceField` at `L_f^{R.π}`
        exfalso
        have hlt : j - 1 < τs.length := by have := numFactored_le τs τ; omega
        have hC := hfac j hj1 hj2 τs[j - 1] (List.getElem?_eq_getElem hlt)
        rw [← h] at hC
        have := (after_entry_all E hnd hn hle hB (m := .e _ _ _) hC rfl).2
        cases this
      · -- the destination on `L_f` at a proper ancestor of `R.π`
        exfalso
        subst hat
        exact after_not_anc E hnd hn hr hle hle₀ (hN0 hN) hp
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
        hlinks hsrcs hothers Dargs =>
      simp only [DNode.RemovesAs] at hrem
      obtain ⟨hat, π'', -, hpos⟩ := hrem
      obtain ⟨-, hreg, τR', τp, πc, -, -, -, hpath⟩ :=
        after_confined_flow E hnd hn hr hle _ hle₀ lout hat.symm (hN0 hN)
      refine ⟨Or.inr rfl, ?_⟩
      show lout = lf
      rw [hpos] at hpath
      simp only [Pos.extend, List.append_assoc] at hpath
      have h2 : π'' = [] := by
        have := congrArg List.length hpath
        simp only [List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst h2
      obtain ⟨la, lp⟩ := lout
      obtain ⟨lfa, lfp⟩ := lf
      simp only [Pos.extend, List.append_nil] at hpos hat
      subst hat hpos
      rfl
    | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
        hothers hfresh hN'' hres hF D =>
      -- the `N_r` removal on the chain root's atom
      exfalso
      simp only [DNode.RemovesAs] at hrem
      obtain ⟨hat, -, κ', π', hp⟩ := hrem
      have hroot' := hroot
      obtain ⟨-, -, k, ls, h0, hk, hlinks⟩ := hroot'
      cases k with
      | zero =>
        -- the chain root is the rule's own argument, pending at its input
        have : L' = L₀ := by simp only at hk h0; rw [← hk, h0]
        subst this
        rw [← hat] at hN
        exact after_not_anc E hnd hn hr hle hle₀ (hN0 hN) hp
      | succ k =>
        -- the first link records `advanceField` naming `L₀^ρ`; a `letloc` inside `J_c` records it
        obtain ⟨K₁, k₁, t₁, hC⟩ := hlinks 1 le_rfl (by omega)
        simp only at hC h0
        rw [h0] at hC
        rcases E.inC_decomp a₀ _ hB _ _ hC with hroot | ⟨a₂, r, Bq, -, -, hBq, hBe⟩
        · exact (n.letlocEntry_atomFresh hle).inC (hat ▸ ⟨_, _, E.inC_mono a n hn _ _ hroot,
            Or.inr (by simp [LocExpr.locs, locAtoms])⟩)
        · have harg := DNode.advField_arg_inN hBe
          obtain ⟨r', rfl⟩ := DNode.scope_below a E n hsc hn (DNode.letlocEntry_binder hle) a₂ Bq
            hBq hBe (by rw [hat]; simp [LocExpr.locs, locAtoms])
          have hBnv : ¬ E.IsValuePremiseAt (a ++ 0 :: r') := by
            intro hv
            refine Bq.children_ne_nil_of_rule ?_ (DNode.children_of_valuePremise hBq hv)
            have := Bq.letlocEntry_rule hBe
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
            tauto
          have hBq3 : E.subAt (a ++ [0] ++ r') = some Bq := by simpa using hBq
          have hfl := (flow_below E hcc r' Bq hBq3 (by simpa using hBnv)).1
          have hx : (⟨lf.atom, ρ⟩ : Loc) ∈ BoundaryN E (a ++ [0] ++ r', false) := by
            rw [BoundaryN_at hBq3, hat]; exact harg
          exact after_not_anc E hnd hn hr hle hfl hx hp
    | _ => simp [DNode.RemovesAs] at hrem

/-! ### Steps C and D: successive consumptions end at a factored-field site -/

/-- Steps C and D, by well-founded induction on lem:stranded-chain's rank. From
a T-DataConstructor or T-App `B` on `β` (after `In(J_c)`) introducing `l` at
`R.π` (`l = L_f^{R.π}`, or `l` on an atom no `letloc` binds), the least
consumer of `l` on `β` is either a factored-field consumer `K` at `R.π₀` (the
witness), or consumes `l` at its chain site and introduces its destination,
of lower rank and again on a free atom. -/
theorem stepCD (hwf : WfDecl DD) (E : DNode DD FD) (hcc : E.CC) (hnd : E.boundList.Nodup)
    (hsc : E.Scoped) {S : Store} {M : MEnv} (hcr : CReal DD E.theta S E.inC M) (hM : MEnv.WF DD E.theta M)
    (hout : ∀ l ∈ E.outU, l.pos.path = [])
    {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n) (hr : n.rule = .tAfter)
    {lf : Loc} {τ' : Ty} {L' : Atom} (hle : n.letlocEntry = some (lf, .after ⟨τ', ⟨L', lf.pos⟩⟩))
    (hL' : FreeAtom E L') {π₀ : Path} {κ : Key} (hπ : lf.pos.path = π₀ ++ [κ])
    {β : Set Boundary} (hβ : IsBranch E β) :
    ∀ (r : ℕ ×ₗ ℕ) (l : Loc) (p : List ℕ) (B : DNode DD FD), rankLoc E hwf M l = r →
      E.subAt p = some B → (B.rule = .tData ∨ B.rule = .tApp) → l = B.resLoc → (p, false) ∈ β →
      l.pos = lf.pos → FlowLe E (a ++ [0], false) (p, false) → (l = lf ∨ FreeAtom E l.atom) →
      ∃ (Lx : Atom) (p' c : List ℕ) (B' Kn : DNode DD FD), FreeAtom E Lx ∧ E.subAt p' = some B' ∧
        (⟨Lx, lf.pos⟩ : Loc) ∈ B'.inN ∧ (p', false) ∈ Boundaries E ∧ E.subAt c = some Kn ∧
        Kn.rule = .tData ∧ (c, false) ∈ β ∧ Kn.resLoc = ⟨Lx, ⟨lf.pos.region, π₀⟩⟩ ∧
        (⟨Lx, lf.pos⟩ : Loc) ∈ Kn.inU ∧ (⟨Lx, lf.pos⟩ : Loc) ∉ Kn.outU ∧
        (⟨Lx, ⟨lf.pos.region, π₀⟩⟩ : Loc) ∈ Kn.inN := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
  intro l p B hrk hB hrule hlB hpβ hlpos hflow hfree
  have hBnv : ¬ E.IsValuePremiseAt p := (hβ.1 hpβ).2
  have hxE : l ∉ BoundaryU E ([], true) := by
    intro h
    have h' := hout _ (by simpa [BoundaryU, DNode.subAt] using h)
    rw [hlpos, hπ] at h'; simp at h'
  obtain ⟨c, ⟨Cn, hCn, hrC, hciβ, -, hxC, hxC'⟩, hpc, -, -⟩ :=
    cor_claim_removal_first E hcc hB hrule hlB hxE (Or.inr (by rw [hlpos, hπ]; simp)) hβ hpβ
  have hflowc : FlowLe E (a ++ [0], false) (c, false) :=
    hflow.trans ((flow_in_le_out E B p hB hBnv (lem_claim_removal_at E hcc p B hB).1).trans hpc)
  have hs := lem_claim_site Cn hrC hxC hxC'
  have hlB' : l ∈ B.inN := hlB ▸ (DNode.records_resLoc hrule).inN
  cases Cn with
  | p Θ JC DC => cases DC; simp [DNode.rule] at hrC
  | e Θ JC DC =>
    cases DC with
    | tData Γc Sgc Cc Ac Nc Uc K L ρC vsC τC τRC τs ls ls' F hK hRC hτC hnC hl₀' hfac htags hafter hNC
        hlinkC hNchain hbelow hAentry hUfac hUself hFC Dfac Dself =>
      have hNc : ∀ {x : Loc}, x ∈ Nc → x ∈ BoundaryN E (c, false) := fun h => by
        rw [BoundaryN_at hCn]; exact h
      rcases hs.1 with ⟨⟨hxa, j, -, -, hxp⟩, -⟩ | ⟨⟨hxp, t, ht, hxt, -⟩, -⟩
      · -- the factored-field site: `C`'s destination is `L^{R.π₀}`
        have hρ : ρC = ⟨lf.pos.region, π₀⟩ := by
          rw [hlpos] at hxp
          obtain ⟨R₁, p₁⟩ := ρC
          obtain ⟨la, R₂, p₂⟩ := lf
          simp only [Pos.child, Pos.mk.injEq] at hxp hπ ⊢
          obtain ⟨rfl, hp⟩ := hxp
          rw [hπ] at hp
          exact ⟨rfl, (List.append_inj' hp rfl).1.symm⟩
        rcases hfree with rfl | hfr
        · -- at `L_f` itself the destination would be pending on `L_f` above `R.π`
          exfalso
          subst hxa
          exact after_not_anc E hnd hn hr hle hflowc (ρ := ρC) (hNc hNC)
            (κ' := κ) (π' := []) (by rw [hρ]; exact hπ)
        · subst hxa
          have hl : l = ⟨l.atom, lf.pos⟩ := by rw [← hlpos]
          refine ⟨l.atom, p, c, B, _, hfr, hB, hl ▸ hlB', hβ.1 hpβ, hCn, rfl, hciβ, ?_, hl ▸ hxC,
            hl ▸ hxC', ?_⟩
          · show (⟨l.atom, ρC⟩ : Loc) = _; rw [hρ]
          · show (⟨l.atom, _⟩ : Loc) ∈ Nc; rw [← hρ]; exact hNC
      · -- the self-recursive chain site: the destination is a successor of lower rank
        have link : ∀ k₁ k₂ : Atom, IsSucc Cc ⟨k₁, ρC⟩ ⟨k₂, ρC⟩ →
            rankLoc E hwf M ⟨k₂, ρC⟩ < rankLoc E hwf M ⟨k₁, ρC⟩ :=
          fun k₁ k₂ h => rank_link hwf E hnd hsc hcr hM (n := .e _ _ _) hCn h
        set m := numFactored τs τC with hm
        have hmle : m ≤ τs.length := numFactored_le τs τC
        have fields : ∀ i, i ≤ m → rankLoc E hwf M ⟨ls 0, ρC⟩ ≤ rankLoc E hwf M ⟨ls i, ρC⟩ := by
          intro i
          induction i with
          | zero => intro _; exact le_rfl
          | succ i ih' =>
            intro hi
            have hlt : i < τs.length := by omega
            have hf := hfac (i + 1) (by omega) hi τs[i] (by simp [List.getElem?_eq_getElem hlt])
            have := link (ls (i + 1)) (ls i) ⟨rfl, Or.inr (Or.inr ⟨K, i + 1, _, by simpa using hf⟩)⟩
            exact (ih' (by omega)).trans this.le
        have hp : τs.length - m > 0 := by omega
        have htag := link (ls' 0) (ls m) ⟨rfl, Or.inl ⟨K, htags hp⟩⟩
        have chain : ∀ k, k ≤ t → rankLoc E hwf M ⟨L, ρC⟩ < rankLoc E hwf M ⟨ls' k, ρC⟩ := by
          intro k
          induction k with
          | zero => intro _; rw [← hl₀']; exact lt_of_le_of_lt (fields m le_rfl) htag
          | succ k ih' =>
            intro hk
            have ha := hafter (k + 1) (by omega) (by omega)
            have := link (ls' (k + 1)) (ls' k) ⟨rfl, Or.inr (Or.inl ⟨τC, by simpa using ha⟩)⟩
            exact (ih' (by omega)).trans this
        have hlt : rankLoc E hwf M ⟨L, ρC⟩ < rankLoc E hwf M l := by rw [hxt]; exact chain t le_rfl
        -- the destination's atom is free
        have hdfree : FreeAtom E L := by
          rcases hfree with rfl | hfr
          · -- from `L_f`: its entry is `R_f`'s `after`, naming `R_f`'s argument, a free atom
            cases t with
            | zero =>
              exfalso
              have hC := htags hp
              rw [← hxt] at hC
              have := (after_entry_all E hnd hn hle hCn (m := .e _ _ _) hC rfl).2
              cases this
            | succ t =>
              have hC := hafter (t + 1) (by omega) (by omega)
              rw [← hxt] at hC
              have := (after_entry_all E hnd hn hle hCn (m := .e _ _ _) hC rfl).2
              simp only [LocExpr.after.injEq, LTy.mk.injEq, Loc.mk.injEq] at this
              obtain ⟨-, hL, -⟩ := this
              have h1 := chain t (by omega)
              simp only [Nat.add_sub_cancel] at hL
              rw [hL] at h1
              exact freeAtom_of_rank_lt hwf hnd M (rankLoc_free_fst hwf M hL') h1
          · exact freeAtom_of_rank_lt hwf hnd M (hrk ▸ rankLoc_free_fst hwf M hfr) (hrk ▸ hlt)
        have hdpos : (⟨L, ρC⟩ : Loc).pos = lf.pos := by
          show ρC = lf.pos; rw [← hlpos, hxt]
        exact ih _ (hrk ▸ hlt) ⟨L, ρC⟩ c _ rfl hCn (Or.inl rfl) rfl hciβ hdpos hflowc (Or.inr hdfree)
    | _ => simp [DNode.rule] at hrC

/-! ### lem:future-claim-branch -/

/-- lem:future-claim-branch (Factored-field consumption of an after-bound
location). Let `⊢wfdecl` hold; `D` be a clause-complete
derivation of the expression judgment whose inputs are a configuration's, with
store well-formedness of its components with `M` and `S` (`M` and `A` of their
sorts, the formation readings); its term under binder uniqueness and scope
discipline; its output `U` at `ε`; `A` holding a location at `R.ε`. Let `R_f`,
at address `a` on `D`'s T-Let first-premise descent, be T-LetLoc-After binding
`L_f^{R.π}` with `π = π₀.κ`, and `β` a branch containing `In(R_f)`. Then there
are `L_x` and a T-DataConstructor `K` of `D` on `β` with `L_x^{R.π₀}` and
`L_x^{R.π}` in `D`'s input `N`, `K`'s destination `L_x^{R.π₀}`, `K` consuming
`L_x^{R.π}`, and `L_x^{R.π₀} = root_C(A(R.π₀))`. The write-log condition on
`S` is not used and is dropped (stronger). -/
theorem lem_future_claim_branch (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg}
    (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S)
    (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A) {L₀ : Atom} {R₀ : Region}
    (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {a : List ℕ} {Rf : DNode DD FD} {lf : Loc} {le : LocExpr}
    (hRf : (DNode.e _ J D).subAt a = some Rf) (hdesc : (DNode.e _ J D).OnLetDescent a)
    (hr : Rf.rule = .tAfter) (hle : Rf.letlocEntry = some (lf, le))
    (hA : ∃ l, AObs DD Θ J.A ⟨lf.pos.region, []⟩ (.loc l)) {π₀ : Path} {κ : Key}
    (hπ : lf.pos.path = π₀ ++ [κ]) {β : Set Boundary} (hβ : IsBranch (DNode.e _ J D) β)
    (haβ : (a, false) ∈ β) :
    ∃ (Lx' : Atom) (c : List ℕ) (Kn : DNode DD FD), (DNode.e _ J D).subAt c = some Kn ∧
      Kn.rule = .tData ∧ (c, false) ∈ β ∧
      (⟨Lx', ⟨lf.pos.region, π₀⟩⟩ : Loc) ∈ J.N ∧ (⟨Lx', lf.pos⟩ : Loc) ∈ J.N ∧
      Kn.resLoc = ⟨Lx', ⟨lf.pos.region, π₀⟩⟩ ∧
      (⟨Lx', lf.pos⟩ : Loc) ∈ Kn.inU ∧ (⟨Lx', lf.pos⟩ : Loc) ∉ Kn.outU ∧
      ∃ E, AObs DD Θ J.A ⟨lf.pos.region, π₀⟩ (.loc E) ∧ ChainRoot J.C E ⟨Lx', ⟨lf.pos.region, π₀⟩⟩ := by
  set E := DNode.e _ J D with hE
  have hcc' : E.CC := hcc
  have hnd : E.boundList.Nodup := (List.nodup_append.1 (List.nodup_append.1 hsb.1).1).1
  have hsc : E.Scoped := ⟨hnd, hsb.2.2.1⟩
  obtain ⟨τ', L', τR, rfl, hL'S, hRR, hτR, hlfout⟩ := DNode.after_facts hr hle
  have hRR' : Θ lf.pos.region = some τR := by
    -- the root's `A` observes at `lf`'s region, so the root's `Θ` covers it, as the node's does
    obtain ⟨-, ⟨τ₀, hτ₀, -⟩, -⟩ := hA
    have h := DNode.subAt_theta_ext hRf _ _ hτ₀
    rw [hRR] at h; rw [hτ₀, h]
  have hL' : FreeAtom E L' := by
    have := hL'S
    rw [DNode.OnLetDescent.inSg a E Rf hdesc hRf] at this
    exact freeAtom_of_inSg E this
  -- A. `β` passes through `In(J_c)` and `Out(R_f)`
  obtain ⟨cJ, hch, hcN⟩ := DNode.after_child hr hle
  have hc0 : Rf.children[0]? = some cJ := by simp [hch]
  have hc : E.subAt (a ++ [0]) = some cJ := by rw [E.subAt_append a 0 Rf hRf, hc0]
  have hcnv : ¬ E.IsValuePremiseAt (a ++ [0]) := not_valuePremise_child hRf (by rw [hr]; simp)
  have hcb : ((a ++ [0], false) : Boundary) ∈ Boundaries E := ⟨by simp [hc], hcnv⟩
  have hedge : FlowEdge E (a, false) (a ++ [0], false) :=
    ⟨a, Rf, hRf, Or.inr (Or.inl ⟨by rw [hr]; simp, Or.inl ⟨rfl, rfl⟩⟩)⟩
  have hcβ : ((a ++ [0], false) : Boundary) ∈ β :=
    hβ.succ_mem haβ hcb hedge (fun z hz => FlowEdge.from_after hRf hr hz)
  have hRfnv : ¬ E.IsValuePremiseAt a := (hβ.1 haβ).2
  have hoβ : ((a, true) : Boundary) ∈ β := hβ.out_mem hcc' hRf hRfnv haβ (InSubtree.self a false)
  have hlfc : lf ∈ BoundaryN E (a ++ [0], false) := by
    rw [BoundaryN_at hc]
    simp only [Bool.false_eq_true, ite_false]
    rw [hcN]
    exact Or.inr ⟨rfl, rfl, τR, τ', [], hRR, hτR, .nil _, by simp⟩
  have hlfo : lf ∉ BoundaryN E (a, true) := by
    rw [BoundaryN_at hRf]; simpa using hlfout
  have hflo : FlowLe E (a ++ [0], false) (a, true) :=
    (flow_in_le_out E cJ (a ++ [0]) hc hcnv (lem_claim_removal_at E hcc' _ cJ hc).1).trans
      (flow_parent_child E hRf hc0 hcnv (lem_claim_removal_at E hcc' _ Rf hRf).1).2
  -- B. the first removal of `L_f^{R.π}` on `β` introduces it
  obtain ⟨a₀, B₀, hB₀, hrem, hB₀β, hcB₀, -, -, -, -, -, -⟩ :=
    nursery_exit_branch_upto E hβ hcβ hlfc hoβ hflo hlfo
  obtain ⟨hrule₀, hres₀⟩ := stepB E hcc' hnd hsc hRf hr hle hB₀ hrem hcB₀
  -- C, D. successive consumptions end at a factored-field site
  obtain ⟨Lx, p', c, B', Kn, hfree, hB', hxB', hp'b, hKn, hrK, hcβ', hresK, hUK, hUK', hNK⟩ :=
    stepCD hwf E hcc' hnd hsc hswf.constraints hM hout hRf hr hle hL' hπ hβ _ lf a₀ B₀ rfl hB₀ hrule₀
      hres₀.symm hB₀β rfl hcB₀ (Or.inl rfl)
  -- E. both locations stand in `D`'s input `N`: no `letloc` binds `L_x`
  have hroot : E.subAt [] = some E := rfl
  have hN1 : (⟨Lx, lf.pos⟩ : Loc) ∈ J.N := by
    have := free_pending_root E hcc' hfree hp'b (by rw [BoundaryN_at hB']; exact hxB')
    rw [BoundaryN_at hroot] at this; exact this
  have hN0 : (⟨Lx, ⟨lf.pos.region, π₀⟩⟩ : Loc) ∈ J.N := by
    have := free_pending_root E hcc' hfree (hβ.1 hcβ') (by rw [BoundaryN_at hKn]; exact hNK)
    rw [BoundaryN_at hroot] at this; exact this
  -- F. the chain root (swf:straddler)
  obtain ⟨l₀, -, hobs₀⟩ := hA
  obtain ⟨F, L₁, hF, -, -⟩ := hobs₀.resolve_left (fun ⟨_, h⟩ => by cases h)
  obtain ⟨τ₁, hΘ₁, htot⟩ := hAwf _ F hF
  rw [hRR'] at hΘ₁; cases hΘ₁
  have hpath := hτR.pathOf
  rw [hπ] at hpath
  obtain ⟨τ₀, hτ₀, hκ⟩ := PathOf.split hpath
  obtain ⟨L₂, hL₂⟩ := Option.isSome_iff_exists.1 ((htot π₀).2 hτ₀.pathOf)
  have hobs : AObs DD Θ J.A ⟨lf.pos.region, π₀⟩ (.loc ⟨L₂, ⟨lf.pos.region, π₀⟩⟩) :=
    ⟨⟨τR, hRR', hτ₀.pathOf⟩, Or.inr ⟨F, L₂, hF, hL₂, rfl⟩⟩
  have hext : (⟨lf.pos.region, π₀⟩ : Pos).extend [κ] = lf.pos := by
    show (⟨lf.pos.region, π₀ ++ [κ]⟩ : Pos) = lf.pos
    rw [← hπ]
  have hspan : Spans DD Θ J.N Lx ⟨lf.pos.region, π₀⟩ :=
    ⟨[κ], τ₀, by simp, ⟨τR, hRR', hτ₀⟩, hκ, by rw [hext]; exact hN1⟩
  exact ⟨Lx, c, Kn, hKn, hrK, hcβ', hN0, hN1, hresK, hUK, hUK', _, hobs,
    hswf.straddler _ _ hobs Lx hN0 hspan⟩

/-- lem:future-claim (Existence of a factored-field consumer): in
lem:future-claim-branch's setting, some branch of `D` contains
`In(R_f)` (lem:uenv-flow-facts (5)), and the witness it gives is the one
asked, forgetting the branch. -/
theorem lem_future_claim (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg}
    (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S)
    (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A) {L₀ : Atom} {R₀ : Region}
    (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {a : List ℕ} {Rf : DNode DD FD} {lf : Loc} {le : LocExpr}
    (hRf : (DNode.e _ J D).subAt a = some Rf) (hdesc : (DNode.e _ J D).OnLetDescent a)
    (hr : Rf.rule = .tAfter) (hle : Rf.letlocEntry = some (lf, le))
    (hA : ∃ l, AObs DD Θ J.A ⟨lf.pos.region, []⟩ (.loc l)) {π₀ : Path} {κ : Key}
    (hπ : lf.pos.path = π₀ ++ [κ]) :
    ∃ (Lx' : Atom) (c : List ℕ) (Kn : DNode DD FD), (DNode.e _ J D).subAt c = some Kn ∧
      Kn.rule = .tData ∧
      (∃ β, IsBranch (DNode.e _ J D) β ∧ ((a, false) : Boundary) ∈ β ∧ ((c, false) : Boundary) ∈ β) ∧
      (⟨Lx', ⟨lf.pos.region, π₀⟩⟩ : Loc) ∈ J.N ∧ (⟨Lx', lf.pos⟩ : Loc) ∈ J.N ∧
      Kn.resLoc = ⟨Lx', ⟨lf.pos.region, π₀⟩⟩ ∧
      (⟨Lx', lf.pos⟩ : Loc) ∈ Kn.inU ∧ (⟨Lx', lf.pos⟩ : Loc) ∉ Kn.outU ∧
      ∃ E, AObs DD Θ J.A ⟨lf.pos.region, π₀⟩ (.loc E) ∧ ChainRoot J.C E ⟨Lx', ⟨lf.pos.region, π₀⟩⟩ := by
  have hnv : ¬ (DNode.e _ J D).IsValuePremiseAt a := by
    intro hv
    rcases DNode.rule_of_valuePremise hRf hv with h | h <;> rw [hr] at h <;> cases h
  have hb : ((a, false) : Boundary) ∈ Boundaries (DNode.e _ J D) := ⟨by simp [hRf], hnv⟩
  obtain ⟨β, hβ, haβ, -⟩ := (flow_comparable_iff_branch (DNode.e _ J D) hb hb).1 (Or.inl .refl)
  obtain ⟨Lx', c, Kn, h1, h2, hcβ, h3⟩ :=
    lem_future_claim_branch hwf D hcc hswf hM hAwf hsb hout hRf hdesc hr hle hA hπ hβ haβ
  exact ⟨Lx', c, Kn, h1, h2, ⟨β, hβ, haβ, hcβ⟩, h3⟩

end SoCal

/-
Structure of derivations read rule by rule: lem:cenv, lem:read-wants-nursery,
lem:constructor-nursery-clear, lem:straddle, lem:claim-removal.
-/
import SoCal.Results.VWFFun

namespace SoCal

noncomputable section

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### lem:cenv -/

/-- A node's input location-constraint environment. -/
def DNode.inC : DNode DD FD → CEnv
  | .e _ J _ => J.C
  | .p _ J _ => J.C

/-- The entry a `letloc` rule adds for its continuation: its bound location and
its location expression. -/
def DNode.letlocEntry : DNode DD FD → Option (Loc × LocExpr)
  | .e _ _ (.tStart (L := L) (R := R) (τ := τ) ..) => some (Loc.root L R, .start R τ)
  | .e _ _ (.tAdvTags (L := L) (L' := L') (ρ := ρ) (K := K) ..) => some (⟨L, ρ⟩, .advTags ⟨L', ρ⟩ K)
  | .e _ _ (.tAdvField (L := L) (L' := L') (L₀ := L₀) (ρ := ρ) (K := K) (j := j) (τ' := τ') ..) =>
    some (⟨L, ρ⟩, .advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)
  | .e _ _ (.tAfter (L := L) (L' := L') (ρ := ρ) (τ' := τ') ..) => some (⟨L, ρ⟩, .after ⟨τ', ⟨L', ρ⟩⟩)
  | _ => none

/-- The `C` a node hands its premises. -/
def DNode.childC (n : DNode DD FD) : CEnv :=
  match n.letlocEntry with
  | some (l, le) => Function.update n.inC l (some le)
  | none => n.inC

/-- A node's `C`-extension for its premises, applied to a given `C`: the
`letloc` rules add their entry, every other rule adds nothing. -/
def DNode.extendC (n : DNode DD FD) (C : CEnv) : CEnv :=
  match n.letlocEntry with
  | some (l, le) => Function.update C l (some le)
  | none => C

/-- `C` carried from a node down a path of addresses, extended at each node the
path leaves by that node's `letloc` entry (if any): the root's own `C` and the
entries of the `letloc` binders enclosing the end of the path, and nothing
else. -/
def DNode.cFrom : DNode DD FD → List ℕ → CEnv → CEnv
  | _, [], C => C
  | n, i :: a, C => match n.children[i]? with
    | some c => c.cFrom a (n.extendC C)
    | none => C

/-- The body derivation T-FunctionDef carries, as a node. -/
def FunOk.bodyNode {fd : FunDecl} : FunOk DD FD Θ fd → DNode DD FD
  | .tFun _ _ _ _ _ _ D _ _ _ => DNode.e _ _ D

/-- The program premise T-Program carries, as a node, and its bootstrap type. -/
def ProgType.mainNode {P : Program} {R : Region} {L : Atom} {A' : AEnv} {N' U' : LocSet} {t : LTy} :
    ProgType Θ P R L A' N' U' t → DNode P.decls P.funs
  | .tProg (D := D) .. => DNode.e _ _ D
/-- T-Program's `i`-th function premise. -/
def ProgType.funAt {P : Program} {R : Region} {L : Atom} {A' : AEnv} {N' U' : LocSet} {t : LTy} :
    ProgType Θ P R L A' N' U' t → (i : Fin P.funs.length) → FunOk P.decls P.funs Θ P.funs[i]
  | .tProg (hfuns := hfuns) .., i => hfuns i
def ProgType.bootTy {P : Program} {R : Region} {L : Atom} {A' : AEnv} {N' U' : LocSet} {t : LTy} :
    ProgType Θ P R L A' N' U' t → Ty
  | .tProg (τR := τR) .. => τR

/-- The `C` at the end of a path of addresses from a node: its own, with the
entries of the `letloc` binders the path passes through. -/
def DNode.cAlong : DNode DD FD → List ℕ → CEnv
  | n, [] => n.inC
  | n, i :: a => match n.children[i]? with
    | some c => c.cAlong a
    | none => n.inC

theorem DNode.children_inC (n : DNode DD FD) {c : DNode DD FD} (hc : c ∈ n.children) :
    c.inC = n.childC := by
  cases n with
  | e Θ J D =>
    cases D with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> rfl
    | tCase =>
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨_, rfl⟩ <;> rfl
    | tStart | tAdvTags | tAdvField | tAfter | tRegion =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; rfl
    | tData =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    | tApp =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨_, rfl⟩ := hc; rfl
  | p Θ J D =>
    cases D
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; rfl

/-- A `letloc` rule's new key is absent from its input `C` (its atom is fresh
for `C`). -/
theorem DNode.letlocEntry_fresh (n : DNode DD FD) {l : Loc} {le : LocExpr}
    (h : n.letlocEntry = some (l, le)) : n.inC l = none := by
  have key : ∀ (C : CEnv) (l : Loc), l.atom ∉ C.atoms → C l = none := by
    intro C l hL
    cases hC : C l with
    | none => rfl
    | some le' => exact absurd ⟨l, le', hC, Or.inl rfl⟩ hL
  cases n with
  | e Θ J D =>
    cases D with
    | tStart _ _ _ _ _ _ _ _ _ L R τ e t _ _ hfresh =>
      simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact key _ _ hfresh.2.2.1
    | tAdvTags _ _ _ _ _ _ _ _ _ L L' L₀ ρ K τR τp τs F e t _ _ _ _ _ _ _ _ _ hfresh =>
      simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact key _ _ hfresh.2.2.1
    | tAdvField _ _ _ _ _ _ _ _ _ L L' L₀ ρ K j τ' F e t _ _ _ _ _ _ hfresh =>
      simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact key _ _ hfresh.2.2.1
    | tAfter _ _ _ _ _ _ _ _ _ L L' ρ τR τ' F e t _ _ _ _ _ _ _ _ hfresh =>
      simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact key _ _ hfresh.2.2.1
    | _ => simp [DNode.letlocEntry] at h
  | p Θ J D => cases D; simp [DNode.letlocEntry] at h

/-- A node's `C` is the one read along its address (`cAlong`); used by the
proofs that read `C` at a node through its ancestors. -/
theorem DNode.inC_cAlong (root : DNode DD FD) (a : List ℕ) (n : DNode DD FD)
    (h : root.subAt a = some n) : n.inC = root.cAlong a := by
  induction a generalizing root with
  | nil => simp only [DNode.subAt, Option.some.injEq] at h; subst h; rfl
  | cons i a ih =>
    simp only [DNode.subAt] at h
    cases hc : root.children[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      simp only [DNode.cAlong, hc]
      exact ih c h

/-- lem:cenv (Structure of the location-constraint environment). Every rule
passes `C` to each premise unchanged, except the four `letloc` rules, which
pass their continuation `C` extended by one fresh entry at the location they
bind; T-FunctionDef types its body at `C = ∅` (`FunOk.bodyNode`) and T-Program
its program premise at a single `start` entry (`ProgType.mainNode`).
Consequently the `C` at any judgment of a derivation is exactly the root's
input `C` together with the entries of the `letloc` binders enclosing that
judgment on the path from the root, and nothing besides (`cFrom`, which starts
from the root's `C` and adds at each node the path leaves that node's `letloc`
entry). `DNode.inC_cAlong` gives the consequence through `cAlong`, which reads
the end node's own `C`. -/
theorem lem_cenv :
    (∀ (n c : DNode DD FD), c ∈ n.children → c.inC = n.childC) ∧
    (∀ (n : DNode DD FD) l le, n.letlocEntry = some (l, le) → n.inC l = none) ∧
    (∀ fd (F : FunOk DD FD Θ fd), F.bodyNode.inC = fun _ => none) ∧
    (∀ (P : Program) (R : Region) (L : Atom) (A' : AEnv) (N' U' : LocSet) (t : LTy)
      (Dp : ProgType Θ P R L A' N' U' t),
      Dp.mainNode.inC = Function.update (fun _ => none) (Loc.root L R) (some (.start R Dp.bootTy))) ∧
    (∀ (root : DNode DD FD) (a : List ℕ) (n : DNode DD FD), root.subAt a = some n →
      n.inC = root.cFrom a root.inC) := by
  refine ⟨fun n c hc => n.children_inC hc, fun n l le h => n.letlocEntry_fresh h,
    fun fd F => by cases F; rfl, fun P R L A' N' U' t Dp => by cases Dp; rfl, ?_⟩
  intro root a
  induction a generalizing root with
  | nil => intro n h; simp only [DNode.subAt, Option.some.injEq] at h; subst h; rfl
  | cons i a ih =>
    intro n h
    simp only [DNode.subAt] at h
    cases hc : root.children[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      have hcC : c.inC = root.extendC root.inC :=
        (root.children_inC (List.mem_of_getElem? hc)).trans (by simp only [DNode.childC, DNode.extendC])
      simp only [DNode.cFrom, hc, ← hcC]
      exact ih c n h

/-! ### lem:read-wants-nursery -/

/-- The allocation lookups a rule instance carries: premises `A(R.π) = X` at
one exact key. T-LetLoc-Start reads the root `φ`; the three other `letloc`
rules, T-DataConstructor and T-App read a location (the census of
lem:read-wants-nursery's proof). -/
def DNode.aLookups : DNode DD FD → Set (Pos × Obs)
  | .e _ _ (.tStart (R := R) ..) => {(⟨R, []⟩, .phi)}
  | .e _ _ (.tAdvTags (L' := L') (ρ := ρ) ..) => {(ρ, .loc ⟨L', ρ⟩)}
  | .e _ _ (.tAdvField (L' := L') (ρ := ρ) ..) => {(ρ, .loc ⟨L', ρ⟩)}
  | .e _ _ (.tAfter (L' := L') (ρ := ρ) ..) => {(ρ, .loc ⟨L', ρ⟩)}
  | .e _ _ (.tData (ρ := ρ) (τ := τ) (τs := τs) (ls := ls) (ls' := ls') ..) =>
    if τs.length - numFactored τs τ > 0 then
      {(ρ, .loc ⟨ls' (τs.length - numFactored τs τ - 1), ρ⟩)}
    else {(ρ, .loc ⟨ls (numFactored τs τ), ρ⟩)}
  | .e _ _ (.tApp (lout := lout) ..) => {(lout.pos, .loc lout)}
  | _ => ∅

/-- Each lookup of the census is a premise the rule instance carries: it holds
of the node's input `A`. -/
theorem DNode.aLookups_hold (n : DNode DD FD) {ρ : Pos} {o : Obs} (h : (ρ, o) ∈ n.aLookups) :
    AObs DD n.theta n.inA ρ o := by
  cases n with
  | e Θ J D =>
    cases D with
    | tStart _ _ _ _ _ _ _ _ _ L R τ e t hA =>
      simp only [DNode.aLookups, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hA
    | tAdvTags _ _ _ _ _ _ _ _ _ L L' L₀ ρ' K τR τp τs F e t hA =>
      simp only [DNode.aLookups, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hA
    | tAdvField _ _ _ _ _ _ _ _ _ L L' L₀ ρ' K j τ' F e t hA =>
      simp only [DNode.aLookups, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hA
    | tAfter _ _ _ _ _ _ _ _ _ L L' ρ' τR τ' F e t hA =>
      simp only [DNode.aLookups, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hA
    | tData _ _ _ _ _ _ K L ρ' vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ _ _ _ _ hAentry =>
      simp only [DNode.aLookups] at h
      split_ifs at h with hp
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hAentry.1 hp
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact (hAentry.2 (by omega)).1
    | tApp _ _ _ _ _ _ f ts xs body locs vs lout τro _ _ _ _ _ _ _ _ _ hA =>
      simp only [DNode.aLookups, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hA
    | _ => simp [DNode.aLookups] at h
  | p Θ J D => cases D; simp [DNode.aLookups] at h

/-- lem:read-wants-nursery (Nonroot allocation lookup requires pending
occupancy). A node whose rule instance carries a lookup `A(R.π) = E`, `E` a
location and `π ≠ ε`, has some `L_x^{R.π}` in its input `N`. -/
theorem lem_read_wants_nursery (n : DNode DD FD) {ρ : Pos} {E : Loc}
    (h : (ρ, Obs.loc E) ∈ n.aLookups) (hπ : ρ.path ≠ []) : ∃ Lx, (⟨Lx, ρ⟩ : Loc) ∈ n.inN := by
  cases n with
  | e Θ J D =>
    cases D with
    | tStart =>
      simp only [DNode.aLookups, Set.mem_singleton_iff, Prod.mk.injEq, reduceCtorEq, and_false] at h
    | tAdvTags _ _ _ _ _ _ _ _ _ L L' L₀ ρ' K τR τp τs F e t hA hN =>
      simp only [DNode.aLookups, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact ⟨_, hN⟩
    | tAdvField _ _ _ _ _ _ _ _ _ L L' L₀ ρ' K j τ' F e t hA hN =>
      simp only [DNode.aLookups, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact ⟨_, hN⟩
    | tAfter _ _ _ _ _ _ _ _ _ L L' ρ' τR τ' F e t hA hS hR hτ' hU hN hnonroot =>
      simp only [DNode.aLookups, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact hnonroot hπ
    | tData _ _ _ _ _ _ K L ρ' vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ hN =>
      simp only [DNode.aLookups] at h
      split_ifs at h
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h; exact ⟨_, hN⟩
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h; exact ⟨_, hN⟩
    | tApp _ _ _ _ _ _ f ts xs body locs vs lout τro _ _ _ _ _ _ _ hN =>
      simp only [DNode.aLookups, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact ⟨_, hN⟩
    | _ => simp [DNode.aLookups] at h
  | p Θ J D => cases D; simp [DNode.aLookups] at h

/-- lem:read-wants-nursery's closing sentence: at the census rule
T-LetLoc-After, the location `L_x^{R.π}` the lemma finds in `N` is not the
entry `E` the rule looks up (the rule's own premise `L'^ρ ∉ N`). -/
theorem lem_read_wants_nursery_after {J : Judg} (D : HasType DD FD Θ J) (hrule : (DNode.e _ J D).rule = .tAfter)
    {ρ : Pos} {E : Loc} (h : (ρ, Obs.loc E) ∈ (DNode.e _ J D).aLookups) :
    E ∉ J.N ∧ ∀ Lx, (⟨Lx, ρ⟩ : Loc) ∈ J.N → (⟨Lx, ρ⟩ : Loc) ≠ E := by
  cases D with
  | tAfter _ _ _ _ _ _ _ _ _ L L' ρ' τR τ' F e t hA hS hR hτ' hU hN =>
    simp only [DNode.aLookups, Set.mem_singleton_iff, Prod.mk.injEq, Obs.loc.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hN, fun Lx hx he => hN (he ▸ hx)⟩
  | _ => simp [DNode.rule] at hrule

/-! ### lem:constructor-nursery-clear -/

/-- lem:constructor-nursery-clear (Constructor removal below its destination).
At a T-DataConstructor building `K` at `L^{R.π}`, with `τ = typeAt(τ_R, π)`:
for every `π' ∈ paths(τ)` other than `ε`, no member of the output `N'` stands
at `R.π.π'`. -/
theorem lem_constructor_nursery_clear {J : Judg} (D : HasType DD FD Θ J) {K : Con} {l : Loc}
    {vs : List Val} (he : J.e = .datacon K l vs) {τR τ : Ty} (hR : Θ l.pos.region = some τR)
    (hτ : TypeAt DD τR l.pos.path τ) {π' : Path} (hπ' : PathOf DD τ π') (hne : π' ≠ []) :
    ∀ x ∈ J.N', x.pos ≠ l.pos.extend π' := by
  cases D with
  | tData Γ Sg C A N U K' L ρ vs' τ' τR' τs ls ls' F hK hR' hτ' _ _ _ _ _ _ _ _ hbelow =>
    simp only [Expr.datacon.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hR] at hR'
    cases hR'
    have hτeq := hτ'.functional hτ
    subst hτeq
    rintro x hx hpos
    simp only [Set.mem_diff, Set.mem_singleton_iff, Set.mem_setOf_eq, not_exists, not_and] at hx
    obtain ⟨⟨⟨hxN, -⟩, -⟩, hxr⟩ := hx
    have hx' : x = ⟨x.atom, (⟨L, ρ⟩ : Loc).pos.extend π'⟩ := by rw [← hpos]
    rw [hx'] at hxN
    obtain ⟨hxa, κ, π'', rfl, hκ⟩ := hbelow π' hπ' hne x.atom hxN
    exact hxr (by rw [hxa]) (by simp [hpos, Pos.extend]) κ π'' hπ' hκ (by simp [hpos, Pos.extend])
  | _ => simp_all

/-! ### lem:straddle -/

/-- A location outside the field links is its own chain root. -/
theorem ChainRoot.self_of_not_fieldLink {C : CEnv} {l l₀ : Loc} (h : ChainRoot C l l₀)
    (hl : ¬ InFieldLinks C l) : l₀ = l := by
  obtain ⟨hpos, -, k, ls, h₀, hk, hlinks⟩ := h
  cases k with
  | zero =>
    rw [h₀] at hk
    cases l₀; cases l; simp_all
  | succ k =>
    obtain ⟨K, ki, t, hC⟩ := hlinks (k + 1) (by omega) le_rfl
    rw [hk] at hC
    exact absurd ⟨_, hC, trivial⟩ hl

/-- lem:straddle (Uniqueness of a position-spanning atom at a call output).
Under `⊢data`, the write-log condition and store well-formedness, at a T-App
instance read at the configuration's components, with output `L_out^{ρ_out}`
and result type `τ`: an atom `L_x` with `L_x^{ρ_out} ∈ N` and
`L_x^{ρ_out.π} ∈ N` for some non-empty `π ∈ paths(τ)` is `L_out`. -/
theorem lem_straddle (_hwf : WfDecl DD) {S : Store} {M : MEnv}
    (_hlog : WriteLog (AllocPos DD Θ M) S) {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (hswf : StoreWF DD Θ Sg C A N U M S) {J : Judg} (D : HasType DD FD Θ J)
    (hC : J.C = C) (hA : J.A = A) (hN : J.N = N) {f : Var} {locs : List Loc} {vs : List Val}
    (he : J.e = .app f locs vs) {Lx : Atom} (hx₀ : (⟨Lx, J.t.loc.pos⟩ : Loc) ∈ N) {π : Path}
    (hπ : PathOf DD J.t.ty π) (hne : π ≠ []) (hx : (⟨Lx, J.t.loc.pos.extend π⟩ : Loc) ∈ N) :
    Lx = J.t.loc.atom := by
  cases D with
  | tApp Γ Sg' C' A' N' U' f' ts xs body locs' vs' lout τro _ _ _ _ _ hR hτ _ hlink hAo =>
    subst hC hA hN
    simp only at hx₀ hx hπ ⊢
    have hspans : Spans DD Θ N' Lx lout.pos := ⟨π, ts.res.ty, hne, ⟨τro, hR, hτ⟩, hπ, hx⟩
    have hroot := hswf.straddler lout.pos lout hAo Lx hx₀ hspans
    have := hroot.self_of_not_fieldLink hlink
    rw [← this]
  | _ => simp_all

/-! ### lem:claim-removal -/

mutual
/-- The destinations and call outputs a derivation's T-DataConstructor and
T-App nodes introduce into `U`. -/
def HasType.introduced : {Θ : Theta} → {J : Judg} → HasType DD FD Θ J → LocSet
  | _, _, .tVar .. => ∅
  | _, _, .tLoc .. => ∅
  | _, _, .tApp (lout := lout) .. => {lout}
  | _, _, .tData (L := L) (ρ := ρ) .. => {⟨L, ρ⟩}
  | _, _, .tLet (D₁ := D₁) (D₂ := D₂) .. => D₁.introduced ∪ D₂.introduced
  | _, _, .tCase (Dpat := Dpat) .. => ⋃ i, (Dpat i).introduced
  | _, _, .tStart (D := D) .. => D.introduced
  | _, _, .tAdvTags (D := D) .. => D.introduced
  | _, _, .tAdvField (D := D) .. => D.introduced
  | _, _, .tAfter (D := D) .. => D.introduced
  | _, _, .tRegion (D := D) .. => D.introduced
def PatType.introduced : {Θ : Theta} → {J : PJudg} → PatType DD FD Θ J → LocSet
  | _, _, .tPat (D := D) .. => D.introduced
end

/-- lem:claim-removal (Consumable-value removal), the rule-local part: at a
T-DataConstructor the output `U` is its input less exactly the factored-field
locations of its destination and its self-recursive chain locations, with the
destination added; at T-App it is its input with the call's output added. -/
theorem lem_claim_removal_local {J : Judg} (D : HasType DD FD Θ J) :
    (∀ K L ρ vs, J.e = .datacon K ⟨L, ρ⟩ vs → ∃ (τ : Ty) (τs : List Ty) (ls' : ℕ → Atom),
      J.U' = ((J.U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩}) \
        {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩}) ∪ {⟨L, ρ⟩}) ∧
    (∀ f locs vs, J.e = .app f locs vs → J.U' = J.U ∪ {J.t.loc}) := by
  cases D with
  | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' =>
    refine ⟨?_, fun _ _ _ h => by simp at h⟩
    intro K' L' ρ' vs' h
    simp only [Expr.datacon.injEq, Loc.mk.injEq] at h
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨τ, τs, ls', rfl⟩
  | tApp => exact ⟨fun _ _ _ _ h => by simp at h, fun _ _ _ _ => rfl⟩
  | _ => exact ⟨fun _ _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩

/-- lem:claim-removal, the consequences, within a clause-complete derivation:
a location in the input `U` and not in the output was consumed by some
T-DataConstructor of it; and a location in the output `U` was in the input or
is introduced by some T-DataConstructor or T-App of it. -/
theorem lem_claim_removal {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    (∀ l ∈ J.U, l ∉ J.U' → l ∈ D.consumed) ∧ (∀ l ∈ J.U', l ∈ J.U ∨ l ∈ D.introduced) := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete →
      (∀ l ∈ J.U, l ∉ J.U' → l ∈ D.consumed) ∧ (∀ l ∈ J.U', l ∈ J.U ∨ l ∈ D.introduced))
    (motive_2 := fun Θ J D => D.ClauseComplete →
      (∀ l ∈ J.U, l ∉ J.U' → l ∈ D.consumed) ∧ (∀ l ∈ J.U', l ∈ J.U ∨ l ∈ D.introduced))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intros; exact ⟨fun l h h' => absurd h h', fun l h => Or.inl h⟩
  case tLoc => intros; exact ⟨fun l h h' => absurd h h', fun l h => Or.inl h⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc
    obtain ⟨h₁a, h₁b⟩ := ih₁ hcc.1
    obtain ⟨h₂a, h₂b⟩ := ih₂ hcc.2
    refine ⟨fun l hl hl' => ?_, fun l hl => ?_⟩
    · by_cases hm : l ∈ U'
      · exact Or.inr (h₂a l hm hl')
      · exact Or.inl (h₁a l hl hm)
    · rcases h₂b l hl with h | h
      · rcases h₁b l h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    obtain ⟨ha, hb⟩ := ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩)
    refine ⟨fun l hl hl' => ?_, fun l hl => ?_⟩
    · exact Set.mem_iUnion.2 ⟨⟨0, h0⟩, ha l hl hl'⟩
    · rcases hb l hl with h | h
      · exact Or.inl h
      · exact Or.inr (Set.mem_iUnion.2 ⟨⟨0, h0⟩, h⟩)
  case tStart => intros; rename_i ih hcc; exact ih hcc
  case tAdvTags => intros; rename_i ih hcc; exact ih hcc
  case tAdvField => intros; rename_i ih hcc; exact ih hcc
  case tAfter => intros; rename_i ih hcc; exact ih hcc
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F
    intros
    refine ⟨fun l hl hl' => ?_, fun l hl => ?_⟩
    · simp only [HasType.consumed, Set.mem_union, Set.mem_setOf_eq]
      by_cases h1 : ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩
      · exact Or.inl (Or.inl (Or.inl h1))
      · by_cases h2 : ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩
        · exact Or.inl (Or.inl (Or.inr h2))
        · exact absurd (Or.inl ⟨⟨hl, h1⟩, h2⟩) hl'
    · simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hl
      rcases hl with ⟨⟨h, -⟩, -⟩ | h
      · exact Or.inl h
      · exact Or.inr (by simp [HasType.introduced, h])
  case tApp =>
    intros
    refine ⟨fun l hl hl' => absurd (Set.mem_union_left _ hl) hl', fun l hl => ?_⟩
    rcases hl with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [HasType.introduced] using h)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc
    obtain ⟨ha, hb⟩ := ih hcc
    -- no input member stands at the bound region `R` (freshness)
    have hUfr : ∀ l ∈ U, l.pos.region ≠ R := fun l hl hR => hfresh.2.2.2.2.2 ⟨l, hl, hR⟩
    refine ⟨fun l hl hl' => ha l hl fun hm => hl' ⟨hm, hUfr l hl⟩, fun l hl => hb l hl.1⟩
  case tPat => intros; rename_i ih hcc; exact ih hcc

/-- Clause-completeness and the introduced set of a node, uniformly. -/
def DNode.CC : DNode DD FD → Prop
  | .e _ _ D => D.ClauseComplete
  | .p _ _ D => D.ClauseComplete
def DNode.introduced : DNode DD FD → LocSet
  | .e _ _ D => D.introduced
  | .p _ _ D => D.introduced

/-- A value derivation introduces nothing. -/
theorem HasType.introduced_of_val {J : Judg} (D : HasType DD FD Θ J) (h : J.e.IsVal) :
    D.introduced = ∅ := by
  cases D <;> simp_all [HasType.introduced, Expr.IsVal]

/-- A premise of a clause-complete node is clause-complete, its introduced set
lies in the node's, and its input `U` is the node's input or (T-Let's second
premise) the first premise's output. -/
theorem DNode.child_facts (n c : DNode DD FD) (hc : c ∈ n.children) :
    (n.CC → c.CC) ∧ c.introduced ⊆ n.introduced ∧
    (c.inU = n.inU ∨ ∃ c₁ ∈ n.children, c.inU = c₁.outU ∧ c₁.inU = n.inU ∧ (n.CC → c₁.CC) ∧
      c₁.introduced ⊆ n.introduced) := by
  cases n with
  | e Θ J D =>
    cases D with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨fun h => h.1, Set.subset_union_left, Or.inl rfl⟩
      · refine ⟨fun h => h.2, Set.subset_union_right, Or.inr ⟨.e _ _ D₁, by simp [DNode.children],
          rfl, rfl, fun h => h.1, Set.subset_union_left⟩⟩
    | tCase _ _ _ _ _ _ _ _ _ v τs'' ls pats t Dv _ _ Dpat =>
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩
      · refine ⟨fun h => h.2.1, ?_, Or.inl rfl⟩
        -- a value premise introduces nothing
        simp [DNode.introduced, Dv.introduced_of_val trivial]
      · exact ⟨fun h => h.2.2 i, Set.subset_iUnion (fun i => (Dpat i).introduced) i, Or.inl rfl⟩
    | tStart | tAdvTags | tAdvField | tAfter | tRegion =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact ⟨id, subset_rfl, Or.inl rfl⟩
    | tData _ _ _ _ _ _ K L ρ vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dfac Dself =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨t, rfl⟩
      · refine ⟨fun h => h.1 j, ?_, Or.inl rfl⟩
        simp [DNode.introduced, (Dfac j).introduced_of_val trivial]
      · refine ⟨fun h => h.2 t, ?_, Or.inl rfl⟩
        simp [DNode.introduced, (Dself t).introduced_of_val trivial]
    | tApp _ _ _ _ _ _ f ts xs body locs vs lout τro _ _ _ _ _ _ _ _ _ _ _ _ _ Dargs =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      refine ⟨fun h => h i, ?_, Or.inl rfl⟩
      simp [DNode.introduced, (Dargs i).introduced_of_val trivial]
  | p Θ J D =>
    cases D
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact ⟨id, subset_rfl, Or.inl rfl⟩

/-- lem:claim-removal's global consequence at a node: G2 for the node's own
derivation. -/
theorem DNode.claim_out (n : DNode DD FD) (hcc : n.CC) : ∀ l ∈ n.outU, l ∈ n.inU ∨ l ∈ n.introduced := by
  cases n with
  | e Θ J D => exact (lem_claim_removal D hcc).2
  | p Θ J D =>
    cases D with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs _ _ _ _ _ _ _ D =>
      exact (lem_claim_removal D hcc).2

/-- lem:claim-removal's two consequences at T-Pattern's clause judgment: a
clause derivation's consumable-value sets are its body's, so the expression
case carries over. -/
theorem lem_claim_removal_pat {J : PJudg} (P : PatType DD FD Θ J) (hcc : P.ClauseComplete) :
    (∀ l ∈ J.U, l ∉ J.U' → l ∈ P.consumed) ∧ (∀ l ∈ J.U', l ∈ J.U ∨ l ∈ P.introduced) := by
  cases P with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    exact lem_claim_removal D hcc

/-- lem:claim-removal, last sentence: within a clause-complete derivation, a
location standing in `U` at any judgment (input or output) was already present
at the derivation's own input, or is a destination or call output some
T-DataConstructor or T-App of the derivation introduces. -/
theorem lem_claim_removal_at (root : DNode DD FD) (hcc : root.CC) :
    ∀ (a : List ℕ) (n : DNode DD FD), root.subAt a = some n →
      n.CC ∧ n.introduced ⊆ root.introduced ∧
      ∀ l, l ∈ n.inU ∨ l ∈ n.outU → l ∈ root.inU ∨ l ∈ root.introduced := by
  intro a
  induction a generalizing root with
  | nil =>
    intro n h
    simp only [DNode.subAt, Option.some.injEq] at h
    subst h
    refine ⟨hcc, subset_rfl, fun l hl => ?_⟩
    rcases hl with hl | hl
    · exact Or.inl hl
    · exact root.claim_out hcc l hl
  | cons i a ih =>
    intro n h
    simp only [DNode.subAt] at h
    cases hc : root.children[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      have hmem : c ∈ root.children := List.mem_of_getElem? hc
      obtain ⟨hcc', hsub, hin⟩ := root.child_facts c hmem
      -- the child's own input lies in the root's input or introduced set
      have hcin : ∀ l ∈ c.inU, l ∈ root.inU ∨ l ∈ root.introduced := by
        intro l hl
        rcases hin with e | ⟨c₁, hc₁, e, e₁, hcc₁, hsub₁⟩
        · rw [e] at hl; exact Or.inl hl
        · rw [e] at hl
          rcases c₁.claim_out (hcc₁ hcc) l hl with h' | h'
          · rw [e₁] at h'; exact Or.inl h'
          · exact Or.inr (hsub₁ h')
      obtain ⟨hccn, hsubn, hn⟩ := ih c (hcc' hcc) n h
      refine ⟨hccn, hsubn.trans hsub, fun l hl => ?_⟩
      rcases hn l hl with h' | h'
      · exact hcin l h'
      · exact Or.inr (hsub h')

end

end SoCal

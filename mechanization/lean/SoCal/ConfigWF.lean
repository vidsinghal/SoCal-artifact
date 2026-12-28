/-
Section "Configuration Well-Formedness": def:grounded,
def:region-environment-adequacy, def:creal, def:allocwf, def:storewf (with
def:endof, def:memberreadset, def:memberboundary), def:wfinv, def:settled; and
from Section "Metatheory": def:cfgwf, def:step-ready.

Cursor indices. `c(π)` is partial (defined on the paths of the cursor's type);
the clauses read it only where it is defined, and `Cursor.ix` reads it with
default `0` elsewhere, which no clause consults.

Functions the document defines by uniqueness (`M(l)`, `end(l)`, `reads(l)`)
are read by choice: where the document's uniqueness holds they are its
functions. The piecewise `mfront(l)` is a relation, one case per guard.
-/
import SoCal.Dynamic

namespace SoCal

/-- `c(π)`, read as a number (default `0` off the cursor's paths). -/
def Cursor.ix (c : Cursor) (π : Path) : ℕ := (c.rootAt π).getD 0

/-- `π₁` is a prefix of `π₂`. -/
def Path.IsPrefix (π₁ π₂ : Path) : Prop := ∃ π, π₂ = π₁ ++ π

/-! ### Located types occurring in a term -/

def LocExpr.ltys : LocExpr → List LTy
  | .start _ _ => []
  | .advTags _ _ => []
  | .after t => [t]
  | .advField _ _ _ t => [t]

mutual
/-- Every located-type annotation of a term: `let` annotations, the located
types of `after` and `advanceField` forms, and clause binder annotations. -/
def Expr.ltys : Expr → List LTy
  | .val _ => []
  | .app _ _ _ => []
  | .datacon _ _ _ => []
  | .letE _ t e₁ e₂ => t :: (e₁.ltys ++ e₂.ltys)
  | .letloc _ le e => le.ltys ++ e.ltys
  | .letregion _ _ e => e.ltys
  | .case _ ps => Pat.listLtys ps
def Pat.listLtys : List Pat → List LTy
  | [] => []
  | p :: ps => p.ltys ++ Pat.listLtys ps
def Pat.ltys : Pat → List LTy
  | .mk _ bs e => bs.map (·.2) ++ e.ltys
end

variable (DD : Decls) (FD : List FunDecl) (Θ : Theta)

/-! ### Environment-name containment (def:grounded) -/

/-- Every location atom and region occurring in `Γ, Σ, C, A, N, U` occurs in
`M`, in `e`, or in the declarations (`dd⃗` names neither). -/
def Grounded (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (e : Expr) :
    Prop :=
  (Γ.atoms ∪ LocSet.atoms Sg ∪ C.atoms ∪ A.atoms ∪ LocSet.atoms N ∪ LocSet.atoms U ⊆
    M.atoms ∪ {a | a ∈ e.atoms} ∪ {a | a ∈ funsAtoms FD}) ∧
  (Γ.regions ∪ LocSet.regions Sg ∪ C.regions ∪ A.regionsOcc ∪ LocSet.regions N ∪
      LocSet.regions U ⊆
    M.regions ∪ {R | R ∈ e.regions} ∪ {R | R ∈ funsRegions FD})

/-! ### Adequate region typing environments (def:region-environment-adequacy)

The document states adequacy for a generic `J`, reading `regions(J)` off `J`'s
subject, its selected static components, its runtime state and the declarations
beside it; `AdeqScope` lists those objects for a given `J`. -/

structure AdeqScope where
  subjects : List Expr := []
  tenvs    : List TEnv := []
  locsets  : List LocSet := []
  cenvs    : List CEnv := []
  aenvs    : List AEnv := []
  results  : List LTy := []
  stores   : List Store := []
  menvs    : List MEnv := []
  boot     : Option Boot := none

/-- `regions(J)`. -/
def AdeqScope.regions (J : AdeqScope) : Set Region :=
  {R | (∃ e ∈ J.subjects, R ∈ e.regions) ∨ (∃ Γ ∈ J.tenvs, R ∈ TEnv.regions Γ) ∨
    (∃ X ∈ J.locsets, R ∈ LocSet.regions X) ∨ (∃ C ∈ J.cenvs, R ∈ CEnv.regions C) ∨
    (∃ A ∈ J.aenvs, R ∈ A.regionsOcc) ∨ (∃ t ∈ J.results, t.loc.pos.region = R) ∨
    (∃ S ∈ J.stores, R ∈ S.regions) ∨ (∃ M ∈ J.menvs, R ∈ MEnv.regions M) ∨
    R ∈ funsRegions FD}

/-- The located type `τ@L^{R.π}` is coherent at `Θ`: `π ∈ paths(τ_R)` and
`typeAt(τ_R, π) = τ` (path agreement; def:coherent-context). -/
def LTy.Coherent (t : LTy) : Prop :=
  ∃ τR, Θ t.loc.pos.region = some τR ∧ PathOf DD τR t.loc.pos.path ∧
    TypeAt DD τR t.loc.pos.path t.ty

/-- The declared-datatype test `∃ d ∈ dd⃗. d.name = τ`. -/
def Declared (τ : Ty) : Prop := ∃ d ∈ DD, d.name = τ

/-! ### Binder-sensitive adequacy of a term

A term is read with its binder structure: a `letregion R : τ_R` extends `Θ` by
`R ↦ τ_R` for its body, and asks `R ∉ dom Θ`. Every other form asks that each
located type, bare location and location expression written directly in it be
adequate at the current `Θ`. -/

/-- A location's region is covered at `Θ`, at a declared datatype. -/
def LocAdeq (Θ : Theta) (l : Loc) : Prop := ∃ τ, Θ l.pos.region = some τ ∧ Declared DD τ

/-- A value is adequate: a location value's location is. -/
def ValAdeq (Θ : Theta) : Val → Prop
  | .var _ => True
  | .locval l => LocAdeq DD Θ l

/-- A located type is adequate: its location is covered and it is coherent. -/
def LTyAdeq (Θ : Theta) (t : LTy) : Prop := LocAdeq DD Θ t.loc ∧ t.Coherent DD Θ

/-- A location expression is adequate: `start R : τ` has `Θ(R) = τ`, and the
other forms' argument locations and located types are adequate. -/
def LocExprAdeq (Θ : Theta) : LocExpr → Prop
  | .start R τ => Θ R = some τ ∧ Declared DD τ
  | .advTags l _ => LocAdeq DD Θ l
  | .after t => LTyAdeq DD Θ t
  | .advField l _ _ t => LocAdeq DD Θ l ∧ LTyAdeq DD Θ t

mutual
/-- `Θ ⊢_adq e`: adequacy of a subject, read with its binders. -/
def Expr.Adeq : Theta → Expr → Prop
  | Θ, .val v => ValAdeq DD Θ v
  | Θ, .app _ locs vs => (∀ l ∈ locs, LocAdeq DD Θ l) ∧ ∀ v ∈ vs, ValAdeq DD Θ v
  | Θ, .datacon _ l vs => LocAdeq DD Θ l ∧ ∀ v ∈ vs, ValAdeq DD Θ v
  | Θ, .letE _ t e₁ e₂ => LTyAdeq DD Θ t ∧ Expr.Adeq Θ e₁ ∧ Expr.Adeq Θ e₂
  | Θ, .letloc l le e => LocAdeq DD Θ l ∧ LocExprAdeq DD Θ le ∧ Expr.Adeq Θ e
  | Θ, .letregion R τ e =>
      Θ R = none ∧ Declared DD τ ∧ Expr.Adeq (Function.update Θ R (some τ)) e
  | Θ, .case v ps => ValAdeq DD Θ v ∧ Pat.listAdeq Θ ps
/-- Adequacy of a clause list. -/
def Pat.listAdeq : Theta → List Pat → Prop
  | _, [] => True
  | Θ, p :: ps => Pat.adeq Θ p ∧ Pat.listAdeq Θ ps
/-- Adequacy of a clause: its binder annotations and its body. -/
def Pat.adeq : Theta → Pat → Prop
  | Θ, .mk _ bs e => (∀ b ∈ bs, LTyAdeq DD Θ b.2) ∧ Expr.Adeq Θ e
end

/-- The regions of the free components of `J`: the static components, the
results, the runtime state and the declarations' schemes. A subject's and a
declaration body's regions are read with their binders (`Expr.Adeq`) instead. -/
def AdeqScope.compRegions (J : AdeqScope) : Set Region :=
  {R | (∃ Γ ∈ J.tenvs, R ∈ TEnv.regions Γ) ∨
    (∃ X ∈ J.locsets, R ∈ LocSet.regions X) ∨ (∃ C ∈ J.cenvs, R ∈ CEnv.regions C) ∨
    (∃ A ∈ J.aenvs, R ∈ A.regionsOcc) ∨ (∃ t ∈ J.results, t.loc.pos.region = R) ∨
    (∃ S ∈ J.stores, R ∈ S.regions) ∨ (∃ M ∈ J.menvs, R ∈ MEnv.regions M) ∨
    R ∈ locRegions (FD.flatMap (·.scheme.locs))}

/-- `Θ` is adequate for `J` (def:region-environment-adequacy read with binders).
The nine conjuncts have the shape of the fixed-environment calculus's, except
conjunct 3: in place of root agreement at a `letregion` (which cannot hold
while the binder is present), it asks the binder-sensitive adequacy of the
subjects and declaration bodies, where their own `start`s and located types are
read. -/
def Adequate (J : AdeqScope) : Prop :=
  -- Coverage (free occurrences).
  (∀ R ∈ J.compRegions FD, (Θ R).isSome) ∧ (∀ b ∈ J.boot, (Θ b.R).isSome) ∧
  -- Subjects and declaration bodies, read with their binders.
  ((∀ e ∈ J.subjects, Expr.Adeq DD Θ e) ∧ ∀ fd ∈ FD, Expr.Adeq DD Θ fd.body) ∧
  -- Root agreement.
  (∀ Rτ : Region × Ty, (∃ C ∈ J.cenvs, ∃ l, C l = some (.start Rτ.1 Rτ.2)) → Θ Rτ.1 = some Rτ.2) ∧
  (∀ fd ∈ FD, (∀ t ∈ fd.scheme.args, Θ t.loc.pos.region = some t.ty) ∧
      Θ fd.scheme.res.loc.pos.region = some fd.scheme.res.ty) ∧
  (∀ b ∈ J.boot, Θ b.R = some b.τ) ∧
  -- Path agreement (free occurrences).
  (∀ t, ((∃ Γ ∈ J.tenvs, ∃ x, Γ x = some t) ∨
      (∃ C ∈ J.cenvs, ∃ l le, C l = some le ∧ t ∈ le.ltys) ∨ t ∈ J.results) →
    t.Coherent DD Θ) ∧
  -- Declaredness.
  (∀ R ∈ J.compRegions FD, ∃ τ, Θ R = some τ ∧ Declared DD τ) ∧
  (∀ b ∈ J.boot, ∃ τ, Θ b.R = some τ ∧ Declared DD τ)

/-! ### Location-constraint realization (def:creal) -/

/-- `S ⊢cr C; M`. For every `l ∈ dom C`: `M` is defined at `l` and at the
argument location its entry names, and the entry and `M(l)` agree as the four
forms say. Each branch is read at its pattern: `start` at the key's region,
and the other three with their predecessor at the
key's own position `R.π`, as the patterns `advanceTags L'^{R.π}`,
`(after τ'@L'^{R.π})` and `advanceField L'^{R.π} …` write it. A located type is
otherwise read for its type alone
(Interpretation point 2: the document's own proofs read the `advanceField`
branch at an entry whose located type they leave unspecified,
lem:field-projection), and the traversals are read at the key's own position
`R.π`. -/
def CReal (S : Store) (C : CEnv) (M : MEnv) : Prop :=
  ∀ l le, C l = some le →
    MDef DD Θ M l ∧ (∀ l', le.pred = some l' → MDef DD Θ M l') ∧
    (∀ R τ, le = .start R τ → l.pos.region = R ∧
      ∀ c, MRes DD Θ M l c → ∀ π n, c.rootAt π = some n → n = 0) ∧
    (∀ l' K, le = .advTags l' K → l'.pos = l.pos ∧
      ∀ c c', MRes DD Θ M l c → MRes DD Θ M l' c' → c = c'.tagNext) ∧
    (∀ t, le = .after t → t.loc.pos = l.pos ∧
      ∀ c c', MRes DD Θ M l c → MRes DD Θ M t.loc c' → Nonempty (VWF DD S l.pos c' t.ty c)) ∧
    (∀ l' K j t, le = .advField l' K j t → l'.pos = l.pos ∧
      ∀ c c', MRes DD Θ M l c → MRes DD Θ M l' c' →
        ∃ cK g, c'.proj [⟨K, j⟩] = some cK ∧ Nonempty (VWF DD S (l.pos.child ⟨K, j⟩) cK t.ty g) ∧
          c = c'.replace ⟨K, j⟩ g)

/-! ### Allocation well-formedness (def:allocwf) -/

/-- `typeAt(τ_R, π)` at a position. -/
def PosTy (ρ : Pos) (τ : Ty) : Prop := ∃ τR, Θ ρ.region = some τR ∧ TypeAt DD τR ρ.path τ

/-- `S; M ⊢alloc A; N`. -/
def AllocWF (S : Store) (M : MEnv) (A : AEnv) (N : LocSet) : Prop :=
  -- Item 1, unstarted region.
  (∀ R, A R = some .unstarted → ∀ Lx π, RegPath DD Θ R π → ¬ MDef DD Θ M ⟨Lx, ⟨R, π⟩⟩) ∧
  -- Item 2, entry.
  (∀ ρ ∈ AEnv.positions DD Θ A, ∀ E : Loc, AObs DD Θ A ρ (.loc E) →
    MDef DD Θ M E ∧
    -- (a) completed-or-unwritten entry
    (E ∉ N → ∀ c τ, MRes DD Θ M E c → PosTy DD Θ ρ τ →
      (∃ c', Nonempty (VWF DD S ρ c τ c')) ∨ c.idx ∉ S.domAt ρ) ∧
    -- (b) pending entry
    (E ∈ N → ∀ c, MRes DD Θ M E c → (c.idx : ℤ) > S.maxIdx ρ))

/-! ### Store well-formedness (def:storewf) -/

open Classical in
/-- `M(l)`, read by choice where defined. -/
noncomputable def MGet (M : MEnv) (l : Loc) : Cursor :=
  if h : ∃ c, MRes DD Θ M l c then Classical.choose h else .mk 0 fun _ => none

open Classical in
/-- `end(L_u) = c_u` (def:endof): the end cursor of the traversal clause 5(a)
supplies for a consumable location. -/
noncomputable def endOf (S : Store) (M : MEnv) (l : Loc) : Cursor :=
  if h : ∃ τ c', PosTy DD Θ l.pos τ ∧ Nonempty (VWF DD S l.pos (MGet DD Θ M l) τ c') then
    Classical.choose (Classical.choose_spec h)
  else .mk 0 fun _ => none

open Classical in
/-- `reads(L_u) = reads(D_u)` (def:memberreadset): the read set of the
traversal clause 5(a) supplies. -/
noncomputable def memberReads (S : Store) (M : MEnv) (l : Loc) : Set Addr :=
  if h : ∃ τ c', PosTy DD Θ l.pos τ ∧ Nonempty (VWF DD S l.pos (MGet DD Θ M l) τ c') then
    (Classical.choice (Classical.choose_spec (Classical.choose_spec h)).2).reads
  else ∅

/-- `c = mfront(L_x)` (def:memberboundary), read as the piecewise definition
states it: `mfront(L_x) = M(L_x)` where `L_x ∈ N`, and `mfront(L_x) = end(L_x)`
where `L_x ∈ U`. The two guards are disjoint at every resolved location under
clauses 4 and 5(a) (the document's remark); a clause reading `mfront` is asked
of every case that applies. -/
def MFront (S : Store) (M : MEnv) (N U : LocSet) (l : Loc) (c : Cursor) : Prop :=
  (l ∈ N ∧ c = MGet DD Θ M l) ∨ (l ∈ U ∧ c = endOf DD Θ S M l)

/-- `Spans_N(L_x, R.π)` (swf:straddler). -/
def Spans (N : LocSet) (Lx : Atom) (ρ : Pos) : Prop :=
  ∃ π' τ, π' ≠ [] ∧ PosTy DD Θ ρ τ ∧ PathOf DD τ π' ∧ (⟨Lx, ρ.extend π'⟩ : Loc) ∈ N

/-- Clause 1, complete-location consistency. -/
def SWFComplete (Sg : LocSet) (M : MEnv) (S : Store) : Prop :=
  ∀ l ∈ Sg, MDef DD Θ M l ∧
    ∃ τ c c', PosTy DD Θ l.pos τ ∧ MRes DD Θ M l c ∧ Nonempty (VWF DD S l.pos c τ c')

/-- Clause 4, pending locations name unwritten cells. -/
def SWFNursery (N : LocSet) (M : MEnv) (S : Store) : Prop :=
  ∀ l ∈ N, ∃ c, MRes DD Θ M l c ∧ c.idx ∉ S.domAt l.pos

/-- Clause 5(a). Every consumable value resolves and traverses. -/
def SWFClaimsWalk (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store) :
    Prop :=
  ∀ l ∈ U, ∃ c, MRes DD Θ M l c ∧ c.idx ∈ S.domAt l.pos ∧
    ∃ τ cu, PosTy DD Θ l.pos τ ∧ Nonempty (VWF DD S l.pos c τ cu)

/-- Clause 5(b). Every written cell lies under some traversal. -/
def SWFClaimsCover (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store) :
    Prop :=
  ∀ ρ ∈ AllocPos DD Θ M, ∀ i ∈ S.domAt ρ, ∃ lu ∈ U, ∃ π' τ,
    PosTy DD Θ lu.pos τ ∧ PathOf DD τ π' ∧ ρ = lu.pos.extend π' ∧
    (MGet DD Θ M lu).ix π' ≤ i ∧ i < (endOf DD Θ S M lu).ix π'

/-- Clause 5(c). Distinct members read disjoint cells. -/
def SWFClaimsDisjoint (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store) :
    Prop :=
  ∀ l₁ ∈ U, ∀ l₂ ∈ U, l₁ ≠ l₂ →
    memberReads DD Θ S M l₁ ∩ memberReads DD Θ S M l₂ = ∅

/-- Clause 6. Pending-location chain coherence, its three conjuncts. -/
def SWFChains (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store) :
    Prop :=
    (∀ Lx Ly ρ, (⟨Lx, ρ⟩ : Loc) ∈ N → (⟨Ly, ρ⟩ : Loc) ∈ N →
      MDef DD Θ M ⟨Lx, ρ⟩ → MDef DD Θ M ⟨Ly, ρ⟩ →
      ((MGet DD Θ M ⟨Lx, ρ⟩).idx = (MGet DD Θ M ⟨Ly, ρ⟩).idx ↔
        ∃ ls : List Atom, PosChain
          (fun l' l => ∃ K k t, C l' = some (.advField l K k t)) ρ ls ∧
          ({ls.head?, ls.getLast?} : Set (Option Atom)) = {some Lx, some Ly})) ∧
    (∀ lx ∈ N, ∀ l₁ l₂ le₁ le₂, C l₁ = some le₁ → C l₂ = some le₂ →
      le₁.pred = some lx → le₂.pred = some lx → l₁ = l₂) ∧
    (∀ ρ (E : Loc), AObs DD Θ A ρ (.loc E) → E ∈ N → ¬ InSources C E)
/-- Clause 7. Allocation entry is maximal. -/
def SWFEntryMax (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store) :
    Prop :=
  ∀ ρ (E : Loc), AObs DD Θ A ρ (.loc E) →
    ∀ Lx, (⟨Lx, ρ⟩ : Loc) ∈ N → MDef DD Θ M ⟨Lx, ρ⟩ →
      (MGet DD Θ M ⟨Lx, ρ⟩).idx ≤ (MGet DD Θ M E).idx

/-- Clause 8. Constructor tag follows its contents in write order. -/
def SWFNodeOrder (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store) :
    Prop :=
  ∀ lu ∈ U, ∀ τ cu (Du : VWF DD S lu.pos (MGet DD Θ M lu) τ cu),
    PosTy DD Θ lu.pos τ →
    ∀ (x : Σ ρ c τ c', VWF DD S ρ c τ c'), VWF.SubDeriv DD x ⟨_, _, _, _, Du⟩ →
      ∀ a ∈ x.2.2.2.2.reads DD, a ≠ x.2.2.2.2.rootCell DD →
        ∀ n₀ n, Stamp S (x.2.2.2.2.rootCell DD) n₀ → Stamp S a n → n₀ > n

/-- Clause 9. Boundary-cursor write-order separation. -/
def SWFCursorCut (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store) :
    Prop :=
  ∀ lx : Loc, (lx ∈ N ∨ lx ∈ U) → MDef DD Θ M lx →
    ∀ τ π₁ π₂, PosTy DD Θ lx.pos τ → PathOf DD τ π₁ → PathOf DD τ π₂ → π₁.IsPrefix π₂ →
      ∀ c, MFront DD Θ S M N U lx c →
      ∀ i₁ ∈ S.domAt (lx.pos.extend π₁), i₁ < c.ix π₁ →
      ∀ i₂ ∈ S.domAt (lx.pos.extend π₂), i₂ ≥ c.ix π₂ →
        ∀ n₁ n₂, Stamp S ⟨lx.pos.extend π₁, i₁⟩ n₁ → Stamp S ⟨lx.pos.extend π₂, i₂⟩ n₂ → n₁ < n₂

/-- Clause 10. At most the chain root spans a position. -/
def SWFStraddler (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store) :
    Prop :=
  ∀ ρ (E : Loc), AObs DD Θ A ρ (.loc E) →
    ∀ Lx, (⟨Lx, ρ⟩ : Loc) ∈ N → Spans DD Θ N Lx ρ → ChainRoot C E ⟨Lx, ρ⟩

/-- Clause 11. Member boundary lies within the allocation frontier. -/
def SWFMemberFront (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store) :
    Prop :=
  ∀ ρ (E : Loc), AObs DD Θ A ρ (.loc E) →
    ∀ Lx, ((⟨Lx, ρ⟩ : Loc) ∈ N ∨ (⟨Lx, ρ⟩ : Loc) ∈ U) → MDef DD Θ M ⟨Lx, ρ⟩ →
      ∀ τ π', PosTy DD Θ ρ τ → PathOf DD τ π' →
        ∀ c, MFront DD Θ S M N U ⟨Lx, ρ⟩ c → c.ix π' ≤ (front DD Θ S M N E).ix π'

/-- Clause 12. Pending cursors do not reverse order below a strict lead. -/
def SWFNurseryCross (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store) :
    Prop :=
  ∀ Lx Ly ρ, (⟨Lx, ρ⟩ : Loc) ∈ N → (⟨Ly, ρ⟩ : Loc) ∈ N →
    MDef DD Θ M ⟨Lx, ρ⟩ → MDef DD Θ M ⟨Ly, ρ⟩ →
    ∀ τ π₁ π₂, PosTy DD Θ ρ τ → PathOf DD τ π₁ → PathOf DD τ π₂ → π₁.IsPrefix π₂ →
      (MGet DD Θ M ⟨Lx, ρ⟩).ix π₁ < (MGet DD Θ M ⟨Ly, ρ⟩).ix π₁ →
      (MGet DD Θ M ⟨Lx, ρ⟩).ix π₂ ≤ (MGet DD Θ M ⟨Ly, ρ⟩).ix π₂

/-- `Σ;C;A;N;U ⊢wf M;S`: the twelve clauses. -/
structure StoreWF (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store) :
    Prop where
  /-- 1. Complete-location consistency. -/
  complete : SWFComplete DD Θ Sg M S
  /-- 2. Location constraints realized. -/
  constraints : CReal DD Θ S C M
  /-- 3. Allocation state consistent. -/
  allocation : AllocWF DD Θ S M A N
  /-- 4. Pending locations name unwritten cells. -/
  nursery : SWFNursery DD Θ N M S
  /-- 5(a). Every consumable value resolves and traverses. -/
  claimsWalk : SWFClaimsWalk DD Θ Sg C A N U M S
  /-- 5(b). Every written cell lies under some traversal. -/
  claimsCover : SWFClaimsCover DD Θ Sg C A N U M S
  /-- 5(c). Distinct members read disjoint cells. -/
  claimsDisjoint : SWFClaimsDisjoint DD Θ Sg C A N U M S
  /-- 6. Pending-location chain coherence, its three conjuncts. -/
  chains : SWFChains DD Θ Sg C A N U M S
  /-- 7. Allocation entry is maximal. -/
  entryMax : SWFEntryMax DD Θ Sg C A N U M S
  /-- 8. Constructor tag follows its contents in write order. -/
  nodeOrder : SWFNodeOrder DD Θ Sg C A N U M S
  /-- 9. Boundary-cursor write-order separation. -/
  cursorCut : SWFCursorCut DD Θ Sg C A N U M S
  /-- 10. At most the chain root spans a position. -/
  straddler : SWFStraddler DD Θ Sg C A N U M S
  /-- 11. Member boundary lies within the allocation frontier. -/
  memberFront : SWFMemberFront DD Θ Sg C A N U M S
  /-- 12. Pending cursors do not reverse order below a strict lead. -/
  nurseryCross : SWFNurseryCross DD Θ Sg C A N U M S

/-! ### The static/runtime invariant (def:wfinv) -/

/-- The adequacy scope item 4 of def:wfinv names: the six components, the
runtime state, and the declarations and bootstrap data beside them. -/
def invScope (b : Boot) (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
    (M : MEnv) (S : Store) (e : Expr) : AdeqScope :=
  { subjects := [e], tenvs := [Γ], locsets := [Sg, N, U], cenvs := [C], aenvs := [A],
    stores := [S], menvs := [M], boot := some b }

/-- `Θ; Γ;Σ;C;A;N;U ⊢inv M;S;e`. -/
def WfInv (b : Boot) (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
    (M : MEnv) (S : Store) (e : Expr) : Prop :=
  WriteLog (AllocPos DD Θ M) S ∧ WfDecl DD ∧ StoreWF DD Θ Sg C A N U M S ∧
    Adequate DD FD Θ (invScope b Γ Sg C A N U M S e)

/-! ### Discharge (def:settled) -/

/-- A derivation with input pending set `N` is discharged against `(N_f, U_f)`. -/
def DischargedAgainst (N Nf Uf : LocSet) : Prop :=
  N ∩ Nf = ∅ ∧ ∀ l ∈ Uf, l.pos.path = []

/-- Discharged outright: against the derivation's own output pair. -/
def DischargedOutright (J : Judg) : Prop := DischargedAgainst J.N J.N' J.U'

/-! ### The grammar's sort conditions on a configuration's objects -/

/-- The sort conditions the grammar puts on the objects a configuration
carries: `Θ` finite; `M` finite, well-typed, atom-distinct; the static sets and
maps finite; allocation families canonical. -/
def Sorts (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) : Prop :=
  Θ.Finite ∧ MEnv.WF DD Θ M ∧ Sg.Finite ∧ MapFinite C ∧ MapFinite A ∧ N.Finite ∧ U.Finite ∧
    AEnv.WF DD Θ A

/-! ### Well-typed configuration (def:cfgwf) -/

/-- `⊢ ⟨Θ; S; M; e⟩ : τ`, relative to `dd⃗`, `fd⃗` and the bootstrap data `b`. -/
def CfgWF (b : Boot) (S : Store) (M : MEnv) (e : Expr) (τ : Ty) : Prop :=
  WfDecl DD ∧ (∀ fd ∈ FD, Nonempty (FunOk DD FD Θ fd)) ∧
  ∃ (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (A' : AEnv) (N' U' : LocSet) (lres : Loc)
    (_D : HasType DD FD Θ ⟨fun _ => none, Sg, C, A, N, U, A', N', U', e, ⟨τ, lres⟩⟩),
    DischargedOutright ⟨fun _ => none, Sg, C, A, N, U, A', N', U', e, ⟨τ, lres⟩⟩ ∧
    SinglyBound e FD b.L b.R ∧
    Grounded FD (fun _ => none) Sg C A N U M e ∧
    WfInv DD FD Θ b (fun _ => none) Sg C A N U M S e ∧
    Sorts DD Θ Sg C A N U M ∧
    -- Item cfgwf:boot: `M` binds the bootstrap location.
    (M (Loc.root b.L b.R)).isSome

/-! ### Step-ready (def:step-ready) -/

/-- A derivation of `∅;Σ;C;A;N;U ⊢ A';N';U'; e : τ@L_res^{R_r.π_r}` is
step-ready at `Θ`. -/
def StepReady (b : Boot) (S : Store) (M : MEnv) (J : Judg) : Prop :=
  WfDecl DD ∧ (∀ fd ∈ FD, Nonempty (FunOk DD FD Θ fd)) ∧ WriteLog (AllocPos DD Θ M) S ∧
    SWFComplete DD Θ J.Sg M S ∧ CReal DD Θ S J.C M ∧ SWFNursery DD Θ J.N M S ∧
    Adequate DD FD Θ (invScope b J.Γ J.Sg J.C J.A J.N J.U M S J.e)

end SoCal

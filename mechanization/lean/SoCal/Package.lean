/-
The definitions Preservation's case analysis concludes with: def:writes-forward,
def:pending-update, def:local-provenance, def:reduct-package.
-/
import SoCal.WholeTerm

namespace SoCal

noncomputable section

variable {DD : Decls} {FD : List FunDecl}

/-! ### The call cone (def:reduct-package, item rp:aenv's cone clause) -/

/-- Agreement of two allocation environments at one position, as observations. -/
def ObsEq (DD : Decls) (Θ : Theta) (A₁ A₂ : AEnv) (q : Pos) : Prop := ∀ o, AObs DD Θ A₁ q o ↔ AObs DD Θ A₂ q o

/-- `C° = C ∖ {ρ_out}`: the proper descendants of the call output's position. -/
def coneIn (DD : Decls) (Θ : Theta) (ρo : Pos) : Set Pos := descKeys DD Θ ρo \ {ρo}

/-- The three conditions at an allocation environment `A` and pending-location
set `N`, relative to the call's own input `Ab`: (1) no member of `N` stands in
`C°`; (2) `L_out^{ρ_out} ∉ N`; (3) `A` observes as `Ab` at every position of
`desc(ρ_out)`. -/
def ConeInv (DD : Decls) (Θ : Theta) (lout : Loc) (Ab A : AEnv) (N : LocSet) : Prop :=
  (∀ l ∈ N, l.pos ∉ coneIn DD Θ lout.pos) ∧ lout ∉ N ∧
    ∀ q ∈ descKeys DD Θ lout.pos, ∀ o, AObs DD Θ A q o ↔ AObs DD Θ Ab q o

/-- A D-App contraction's output location `L_out^{ρ_out}` (the call's last
location); none at the other contractions. -/
def BStep.callOut {whole : Expr} {Θ₀ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ₁ : Theta} {S₁ : Store} {M₁ : MEnv} {r₁ : Expr} :
    BStep DD FD whole Θ₀ S M r Θ₁ S₁ M₁ r₁ → Option Loc
  | .app (locs := locs) (vs := vs) .. => locs[vs.length]?
  | _ => none

/-- The region a D-LetRegion contraction freshens; none at the others. -/
def BStep.lrFresh {whole : Expr} {Θ₀ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ₁ : Theta} {S₁ : Store} {M₁ : MEnv} {r₁ : Expr} :
    BStep DD FD whole Θ₀ S M r Θ₁ S₁ M₁ r₁ → List Region
  | .letRegion (Rf := Rf) .. => [Rf]
  | _ => []

/-! ### Writing forward (def:writes-forward) -/

/-- The reduction `S;M;e ⟶ S'';M'';e''` lifting `B` writes forward against the
pre-reduction `C`: at every event it appends, at address `R.π[i]` with `B`'s
destination `L_w^{R.π}`, every construction ancestor `L_y^{R.π₀}` of `L_w` in
`C` that `M` resolves has `(M(L_y)↓π₁)(ε) ≤ i`, where `π = π₀.π₁`. -/
def WritesForward (Θ : Theta) (C : CEnv) (S S'' : Store) (M : MEnv) (lw : Option Loc) : Prop :=
  ∀ n ev, S.length ≤ n → S''[n]? = some ev → ∀ l, lw = some l →
    ∀ ly, ConstrAncestor C ly l → MDef DD Θ M ly →
      ∀ π₁, l.pos.path = ly.pos.path ++ π₁ →
        (((MGet DD Θ M ly).proj π₁).map Cursor.idx).getD 0 ≤ ev.1.idx

/-! ### Pending-location update (def:pending-update) -/

/-- `PendUp(B, D_B, N_B'')`: the row `B`'s rule selects. `D_B` derives the
judgment whose subject is `B`'s redex. -/
def PendUp (Θ : Theta) {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ₁ : Theta}
    {S₁ : Store} {M₁ : MEnv} {r₁ : Expr}
    (B : BStep DD FD whole Θ S M r Θ₁ S₁ M₁ r₁) (DB : DNode DD FD) (N'' : LocSet) : Prop :=
  match B, DB with
  | .letVal .., d => N'' = d.inN
  | .letRegion .., d => N'' = d.inN
  | .case .., d => N'' = d.inN
  | .letLocStart (R := R) (Lf := Lf) .., d =>
      N'' = d.inN ∪ {l | l.atom = Lf ∧ l.pos.region = R ∧ RegPath DD Θ R l.pos.path}
  | .letLocField (ρ := ρ) (Lf := Lf) .., d => N'' = d.inN ∪ {⟨Lf, ρ⟩}
  | .letLocTags (ρ := ρ) (K := K) (Lf := Lf) .., .e _ _ (.tAdvTags (N := NB) (L₀ := L₀) (τp := τp) ..) =>
      N'' = (NB ∪ {l | l.atom = Lf ∧ l.pos.region = ρ.region ∧ ∃ πc, PathOf DD τp πc ∧
                l.pos.path = ρ.path ++ πc}) \
            {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
                PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}
  | .letLocTags .., _ => False
  | .letLocAfter (ρ := ρ) (Lf := Lf) .., d =>
      N'' = d.inN ∪ {l | l.atom = Lf ∧ l.pos.region = ρ.region ∧ ∃ τ πc, PosTy DD Θ ρ τ ∧
                PathOf DD τ πc ∧ l.pos.path = ρ.path ++ πc}
  | .app (locs := locs) (vs := vs) (ts := ts) .., d =>
      ∃ lout, locs[vs.length]? = some lout ∧
        N'' = d.inN ∪ {l | l.atom = lout.atom ∧ ∃ π, PathOf DD ts.res.ty π ∧
                l.pos = lout.pos.extend π}
  | .dataCon .., .e _ J _ => N'' = J.N'
  | .dataCon .., _ => False

/-! ### Local provenance (def:local-provenance) -/

/-- A name is locally provided: it occurs in the subject `e` or is one of the
names the contraction freshens. -/
def AtomLocal (e : Expr) (fa : List Atom) (a : Atom) : Prop := a ∈ e.atoms ∨ a ∈ fa
def RegionLocal (e : Expr) (fr : List Region) (R : Region) : Prop := R ∈ e.regions ∨ R ∈ fr

def LocLocal (e : Expr) (fa : List Atom) (fr : List Region) (l : Loc) : Prop :=
  AtomLocal e fa l.atom ∧ RegionLocal e fr l.pos.region

/-- Every new entry of the six components, against their renamed
counterparts, is locally provided at the subject `e`. -/
def LocallyProvided (Θ'' : Theta) (e : Expr) (fa : List Atom) (fr : List Region)
    (Sg'' Sgρ N'' Nρ U'' Uρ : LocSet) (C'' Cρ : CEnv) (A'' Aρ A''' Aoρ : AEnv) (V : LocSet) :
    Prop :=
  -- 0. the revealed consumable members (region-allocation extension): every
  -- member of the output consumable set that is not in `U_oρ`
  (∀ l ∈ V, LocLocal e fa fr l) ∧
  -- 1. the three sets
  (∀ l ∈ Sg'', l ∉ Sgρ → LocLocal e fa fr l) ∧
  (∀ l ∈ N'', l ∉ Nρ → LocLocal e fa fr l) ∧
  (∀ l ∈ U'', l ∉ Uρ → LocLocal e fa fr l) ∧
  -- 2. the location-constraint environment: a new key with its value
  (∀ l le, C'' l = some le → Cρ l = none →
    LocLocal e fa fr l ∧ (∀ l' ∈ le.locs, LocLocal e fa fr l') ∧
      ∀ R ∈ le.bareRegions, RegionLocal e fr R) ∧
  -- 3. the allocation environment: a new region key with its family's atoms, or
  -- a position where both observe different locations
  (∀ R, (A'' R).isSome → Aρ R = none →
    RegionLocal e fr R ∧ ∀ F π a, A'' R = some (.started F) → F π = some a → AtomLocal e fa a) ∧
  (∀ ρ l₁ l₂, AObs DD Θ'' A'' ρ (.loc l₁) → AObs DD Θ'' Aρ ρ (.loc l₂) → l₁ ≠ l₂ →
    RegionLocal e fr ρ.region ∧ AtomLocal e fa l₁.atom) ∧
  -- 4. the exhibited allocation environment: a position where both observe
  -- different locations, or a region key of `A'''` that is not a key of `A_oρ`
  -- (region-allocation extension: the region D-LetRegion reveals)
  (∀ ρ l₁ l₂, AObs DD Θ'' A''' ρ (.loc l₁) → AObs DD Θ'' Aoρ ρ (.loc l₂) → l₁ ≠ l₂ →
    RegionLocal e fr ρ.region ∧ AtomLocal e fa l₁.atom) ∧
  (∀ R, (A''' R).isSome → Aoρ R = none →
    RegionLocal e fr R ∧ ∀ F π a, A''' R = some (.started F) → F π = some a → AtomLocal e fa a)

/-! ### Reduct package (def:reduct-package) -/

/-- Two allocation environments agree at a position: both observations defined
and the same. -/
def AgreeAt (Θ : Theta) (A₁ A₂ : AEnv) (ρ : Pos) : Prop :=
  ∃ o, AObs DD Θ A₁ ρ o ∧ AObs DD Θ A₂ ρ o

/-- The thirteen items of the reduct package (item 10 with the cone clause) at given components
`Σ'', C'', A'', N'', U'', A'''` and a given derivation `D''` of item rp:typing, for
`D_step` deriving `J` at `Θ` (discharged against `(N_tgt, U_tgt)`), a step from
`S;M;J.e` lifting `B` under `E`, and bootstrap data `b`. -/
def ReductPackageAt (b : Boot) (Θ : Theta) (J : Judg) (Dstep : HasType DD FD Θ J)
    (Ntgt Utgt : LocSet) (S : Store) (M : MEnv) (Θ'' : Theta) (S'' : Store) (M'' : MEnv)
    (e'' : Expr) (F : Ctx) (E : Ctx) (r r' : Expr)
    (B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r')
    (Sg'' : LocSet) (C'' : CEnv) (A'' : AEnv) (N'' U'' : LocSet) (A''' : AEnv) (V : LocSet)
    (D'' : HasType DD FD Θ'' ⟨J.Γ, Sg'', C'', A'', N'', U'', A''', B.renaming.locSet J.N',
      B.renaming.locSet J.U' ∪ V, e'', B.renaming.lty J.t⟩) : Prop :=
  let ρ := B.renaming
  -- 1. theta
  Theta.Ext Θ Θ'' ∧
  -- 2, 3. typing and outputs: `D''` (its outputs are `N_oρ` and `U_oρ ∪ V` by
  -- its type). The revealed members `V` (region-allocation extension) stand at
  -- the region the contraction reveals, at its root, and `U_oρ` has no member
  -- there; at every contraction but D-LetRegion there is no such region, so
  -- `V = ∅`.
  (∀ l ∈ V, l.pos.region ∈ B.lrFresh ∧ l.pos.path = []) ∧
  (∀ l ∈ ρ.locSet J.U', l.pos.region ∉ B.lrFresh) ∧
  -- 4. settled, against the targets extended by the revealed members
  DischargedAgainst N'' (ρ.locSet Ntgt) (ρ.locSet Utgt ∪ V) ∧
  -- 5. grounded, at the whole reduct `F[e'']`
  Grounded FD J.Γ Sg'' C'' A'' N'' U'' M'' (F.fill e'') ∧
  -- 6. singly
  SinglyBound e'' FD b.L b.R ∧
  -- 7. invariant
  WfInv DD FD Θ'' b J.Γ Sg'' C'' A'' N'' U'' M'' S'' e'' ∧
  -- 8. senv
  ρ.locSet J.Sg ⊆ Sg'' ∧
  -- 9. cenv, the added key at the entry the contracted rule records
  (∀ l le, ρ.cenv J.C l = some le → C'' l = some le) ∧
  (∀ l le, C'' l = some le → ρ.cenv J.C l = none → B.boundLoc = some l ∧ B.boundEntry = some le) ∧
  -- 10. aenv
  (∀ ρ₀, (∃ l ∈ ρ.locSet J.N', l.pos = ρ₀) → AgreeAt (DD := DD) Θ'' A''' (ρ.aenv J.A') ρ₀) ∧
  (∀ R, (J.A R).isSome → AgreeAt (DD := DD) Θ'' A''' (ρ.aenv J.A') ⟨R, []⟩) ∧
  (∀ R F π a, A''' R = some (.started F) → F π = some a →
    a ∈ TEnv.atoms J.Γ ∨ a ∈ LocSet.atoms J.Sg ∨ a ∈ CEnv.atoms J.C ∨ a ∈ AEnv.atoms J.A ∨
      a ∈ LocSet.atoms J.N ∨ a ∈ LocSet.atoms J.U ∨ a ∈ J.e.atoms ∨ a ∈ B.freshAtoms) ∧
  -- 10. aenv, the cone clause: `A'''` observes as `A_oρ` at every
  -- position, except at the region D-LetRegion reveals, where `A_oρ` has no
  -- key (the redex's output was masked) and nothing is asked of `A'''`
  -- (region-allocation extension), and, at D-App, in `C°`, where it
  -- observes `L_out^q`; and wherever the two disagree in `C°`, the three
  -- conditions hold at the output, relative to the input of the node `D_B`
  -- item 11 names
  (∀ R ∈ B.lrFresh, ρ.aenv J.A' R = none) ∧
  (∀ q, ObsEq DD Θ'' A''' (ρ.aenv J.A') q ∨ q.region ∈ B.lrFresh ∨
    ∃ lout, B.callOut = some lout ∧ q ∈ coneIn DD Θ'' lout.pos ∧
      AObs DD Θ'' A''' q (.loc ⟨lout.atom, q⟩)) ∧
  (∀ lout DB, B.callOut = some lout → (DNode.e _ _ Dstep).descendLet E.depth = some DB →
    (∃ q ∈ coneIn DD Θ'' lout.pos, ¬ ObsEq DD Θ'' A''' (ρ.aenv J.A') q) →
    ConeInv DD Θ'' lout DB.inA (ρ.aenv J.A') (ρ.locSet J.N')) ∧
  -- 11. pending: the nodes the descent of `E`'s layer count reaches
  (∀ DB DB'', (DNode.e _ _ Dstep).descendLet E.depth = some DB →
    (DNode.e _ _ D'').descendLet E.depth = some DB'' → PendUp Θ B DB DB''.inN) ∧
  -- 12. forward
  WritesForward (DD := DD) Θ J.C S S'' M B.writeDest ∧
  -- 13. local
  LocallyProvided (DD := DD) Θ'' J.e B.freshAtoms B.freshRegions
    Sg'' (ρ.locSet J.Sg) N'' (ρ.locSet J.N) U'' (ρ.locSet J.U) C'' (ρ.cenv J.C)
    A'' (ρ.aenv J.A) A''' (ρ.aenv J.A') V

/-- The conclusion every Preservation case lemma states: the reduct package at
given components and derivation, together with the sort facts `CfgWF` asks of
the next configuration (`Sorts`, gr:environments-ap and its neighbours): the
reduct's input allocation environment `A''` and its exhibited output `A'''` of
their sort at `Θ''`, and the input components' `Sorts` carried to the reduct's
(`Θ''`, `Σ''`, `C''`, `A''`, `N''`, `U''`, `M''`). -/
def CasePackage (b : Boot) (Θ : Theta) (J : Judg) (Dstep : HasType DD FD Θ J)
    (Ntgt Utgt : LocSet) (S : Store) (M : MEnv) (Θ'' : Theta) (S'' : Store) (M'' : MEnv)
    (e'' : Expr) (F : Ctx) (E : Ctx) (r r' : Expr)
    (B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r')
    (Sg'' : LocSet) (C'' : CEnv) (A'' : AEnv) (N'' U'' : LocSet) (A''' : AEnv) (V : LocSet)
    (D'' : HasType DD FD Θ'' ⟨J.Γ, Sg'', C'', A'', N'', U'', A''', B.renaming.locSet J.N',
      B.renaming.locSet J.U' ∪ V, e'', B.renaming.lty J.t⟩) : Prop :=
  ReductPackageAt b Θ J Dstep Ntgt Utgt S M Θ'' S'' M'' e'' F E r r' B Sg'' C'' A'' N'' U'' A''' V D'' ∧
  AEnv.WF DD Θ'' A'' ∧ AEnv.WF DD Θ'' A''' ∧
  (Sorts DD Θ J.Sg J.C J.A J.N J.U M → Sorts DD Θ'' Sg'' C'' A'' N'' U'' M'')

/-- The reduct package, for `D_step` deriving `J` at `Θ` (discharged against
`(N_tgt, U_tgt)`), a step `st` from `S;M;J.e` lifting `B` under `E`, and
bootstrap data `b`: some components and derivation at which its thirteen
clauses hold. -/
def ReductPackage (b : Boot) (Θ : Theta) (J : Judg) (Dstep : HasType DD FD Θ J)
    (Ntgt Utgt : LocSet) (S : Store) (M : MEnv) (Θ'' : Theta) (S'' : Store) (M'' : MEnv)
    (e'' : Expr) (F : Ctx) (E : Ctx) (r r' : Expr)
    (B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r') : Prop :=
  ∃ (Sg'' : LocSet) (C'' : CEnv) (A'' : AEnv) (N'' U'' : LocSet) (A''' : AEnv) (V : LocSet)
    (D'' : HasType DD FD Θ'' ⟨J.Γ, Sg'', C'', A'', N'', U'', A''', B.renaming.locSet J.N',
      B.renaming.locSet J.U' ∪ V, e'', B.renaming.lty J.t⟩),
    ReductPackageAt b Θ J Dstep Ntgt Utgt S M Θ'' S'' M'' e'' F E r r' B Sg'' C'' A'' N'' U'' A''' V D''

end

end SoCal

namespace SoCal

variable {DD : Decls} {FD : List FunDecl}

/-- The wrapper is exactly the existential closure of the clauses over the six
components and the derivation of item rp:typing; nothing else is bound. -/
theorem ReductPackage_iff (b : Boot) (Θ : Theta) (J : Judg) (Dstep : HasType DD FD Θ J)
    (Ntgt Utgt : LocSet) (S : Store) (M : MEnv) (Θ'' : Theta) (S'' : Store) (M'' : MEnv)
    (e'' : Expr) (F : Ctx) (E : Ctx) (r r' : Expr) (B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r') :
    ReductPackage b Θ J Dstep Ntgt Utgt S M Θ'' S'' M'' e'' F E r r' B ↔
      ∃ (Sg'' : LocSet) (C'' : CEnv) (A'' : AEnv) (N'' U'' : LocSet) (A''' : AEnv) (V : LocSet)
        (D'' : HasType DD FD Θ'' ⟨J.Γ, Sg'', C'', A'', N'', U'', A''', B.renaming.locSet J.N',
          B.renaming.locSet J.U' ∪ V, e'', B.renaming.lty J.t⟩),
        ReductPackageAt b Θ J Dstep Ntgt Utgt S M Θ'' S'' M'' e'' F E r r' B
          Sg'' C'' A'' N'' U'' A''' V D'' := Iff.rfl

end SoCal

/-
The statements the lem:preservation-core skeleton is assembled from: the
configuration hypotheses every Preservation case reads (`ConfigHyps`), the case
conclusion (`PackageAt`), and the nine cases' Lean statements. Split from
`Skeleton/Core` so that a case proved after the skeleton (ap) can state its
result against them and Core can instantiate it.
-/
import SoCal.Skeleton.Support
import SoCal.Results.PreservationLR

namespace SoCal

variable (DD : Decls) (FD : List FunDecl) (Θ : Theta)

/-! ### The shared hypotheses and conclusion -/

/-- lem:preservation-lv's configuration hypotheses at `D`, the root derivation
among them, together with `M` of its sort (a formation condition of the
grammar, which lem:preservation-ca's statement reads). -/
def ConfigHyps (b : Boot) {J : Judg} (D : HasType DD FD Θ J) (S : Store) (M : MEnv)
    (Ntgt Utgt : LocSet) (F : Ctx) : Prop :=
  WfInv DD FD Θ b J.Γ J.Sg J.C J.A J.N J.U M S J.e ∧ DischargedAgainst J.N Ntgt Utgt ∧
    Grounded FD J.Γ J.Sg J.C J.A J.N J.U M (F.fill J.e) ∧ LocsIn J.Γ J.Sg ∧ SinglyBound J.e FD b.L b.R ∧
    (∃ Droot : Node Θ DD FD, Rooted (Θ := Θ) (DD := DD) (FD := FD) M b.L b.R ⟨J, D⟩ Droot ∧
      Droot.2.ClauseComplete ∧ AEnv.WF DD Θ Droot.1.A) ∧
    MEnv.WF DD Θ M

/-- The reduct package with the sorts, at some components and derivation, for a
given set `V` of revealed consumable members: the existential
closure of `CasePackage` over the components and derivation (def:reduct-package
with the sorts of its components).
Item rp:typing's derivation concludes with output consumable set
`ρ.locSet J.U' ∪ V`. -/
def PackageAtV (b : Boot) {J : Judg} (D : HasType DD FD Θ J) (Ntgt Utgt : LocSet) (S : Store)
    (M : MEnv) {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r r' : Expr} (F : Ctx) (E : Ctx)
    (B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r') (V : LocSet) : Prop :=
  ∃ (Sg'' : LocSet) (C'' : CEnv) (A'' : AEnv) (N'' U'' : LocSet) (A''' : AEnv)
    (D'' : HasType DD FD Θ'' ⟨J.Γ, Sg'', C'', A'', N'', U'', A''', B.renaming.locSet J.N',
      B.renaming.locSet J.U' ∪ V, E.fill r', B.renaming.lty J.t⟩),
    CasePackage b Θ J D Ntgt Utgt S M Θ'' S'' M'' (E.fill r') F E r r' B Sg'' C'' A'' N'' U'' A''' V D''

/-- The reduct package with the sorts, for some revealed set `V` (the
existential closure of `PackageAtV`).
`V` is existential here; every contraction but
D-LetRegion gives it as `∅` (`PackageWith.toAt`). -/
def PackageAt (b : Boot) {J : Judg} (D : HasType DD FD Θ J) (Ntgt Utgt : LocSet) (S : Store)
    (M : MEnv) {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r r' : Expr} (F : Ctx) (E : Ctx)
    (B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r') : Prop :=
  ∃ V : LocSet, PackageAtV DD FD Θ b D Ntgt Utgt S M F E B V

/-- The reduct package at components satisfying `P`, for a given revealed set
`V`: the case lemmas state the components the document names through `P` (`PackageAt` alone leaves them existential). `P` also reads item
rp:typing's derivation, as a node. -/
def PackageWithV (b : Boot) {J : Judg} (D : HasType DD FD Θ J) (Ntgt Utgt : LocSet) (S : Store)
    (M : MEnv) {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r r' : Expr} (F : Ctx) (E : Ctx)
    (B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r') (V : LocSet)
    (P : LocSet → CEnv → AEnv → LocSet → LocSet → AEnv → DNode DD FD → Prop) : Prop :=
  ∃ (Sg'' : LocSet) (C'' : CEnv) (A'' : AEnv) (N'' U'' : LocSet) (A''' : AEnv)
    (D'' : HasType DD FD Θ'' ⟨J.Γ, Sg'', C'', A'', N'', U'', A''', B.renaming.locSet J.N',
      B.renaming.locSet J.U' ∪ V, E.fill r', B.renaming.lty J.t⟩),
    P Sg'' C'' A'' N'' U'' A''' (DNode.e _ _ D'') ∧
    CasePackage b Θ J D Ntgt Utgt S M Θ'' S'' M'' (E.fill r') F E r r' B Sg'' C'' A'' N'' U'' A''' V D''

/-- The reduct package at components satisfying `P`, revealing nothing
(`V = ∅`): the form of every case but D-LetRegion and the evaluation-context
case (which carries its inner step's `V`). -/
def PackageWith (b : Boot) {J : Judg} (D : HasType DD FD Θ J) (Ntgt Utgt : LocSet) (S : Store)
    (M : MEnv) {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r r' : Expr} (F : Ctx) (E : Ctx)
    (B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r')
    (P : LocSet → CEnv → AEnv → LocSet → LocSet → AEnv → DNode DD FD → Prop) : Prop :=
  PackageWithV DD FD Θ b D Ntgt Utgt S M F E B ∅ P

theorem PackageWithV.toAtV {b : Boot} {J : Judg} {D : HasType DD FD Θ J} {Ntgt Utgt : LocSet} {S : Store}
    {M : MEnv} {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r r' : Expr} {F : Ctx} {E : Ctx}
    {B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r'} {V : LocSet}
    {P : LocSet → CEnv → AEnv → LocSet → LocSet → AEnv → DNode DD FD → Prop}
    (h : PackageWithV DD FD Θ b D Ntgt Utgt S M F E B V P) : PackageAtV DD FD Θ b D Ntgt Utgt S M F E B V :=
  let ⟨Sg'', C'', A'', N'', U'', A''', D'', _, h⟩ := h
  ⟨Sg'', C'', A'', N'', U'', A''', D'', h⟩

theorem PackageWithV.toAt {b : Boot} {J : Judg} {D : HasType DD FD Θ J} {Ntgt Utgt : LocSet} {S : Store}
    {M : MEnv} {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r r' : Expr} {F : Ctx} {E : Ctx}
    {B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r'} {V : LocSet}
    {P : LocSet → CEnv → AEnv → LocSet → LocSet → AEnv → DNode DD FD → Prop}
    (h : PackageWithV DD FD Θ b D Ntgt Utgt S M F E B V P) : PackageAt DD FD Θ b D Ntgt Utgt S M F E B :=
  ⟨V, PackageWithV.toAtV DD FD Θ h⟩

theorem PackageWith.toAt {b : Boot} {J : Judg} {D : HasType DD FD Θ J} {Ntgt Utgt : LocSet} {S : Store}
    {M : MEnv} {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r r' : Expr} {F : Ctx} {E : Ctx}
    {B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r'}
    {P : LocSet → CEnv → AEnv → LocSet → LocSet → AEnv → DNode DD FD → Prop}
    (h : PackageWith DD FD Θ b D Ntgt Utgt S M F E B P) : PackageAt DD FD Θ b D Ntgt Utgt S M F E B :=
  PackageWithV.toAt DD FD Θ h

/-- `⊢fun FD_i` for every declaration, each at a clause-complete body derivation. -/
def FunsOkCC : Prop := ∀ fd ∈ FD, ∃ h : FunOk DD FD Θ fd, h.BodyCC

/-! ### The nine cases, as their Lean statements

Every case but D-LetRegion
concludes the package at `V = ∅` (`PackageAtV … ∅`); D-LetRegion's carries the
revealed set (`PackageAt`, existential in `V`). -/

section
variable (b : Boot)

def LVStmt : Prop :=
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {x : Var} {t₁ : LTy} {v₁ : Val} {e₂ : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letE x t₁ (.val v₁) e₂, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
    ∀ (hcd : e₂.ClauseDistinct) (hnc : ¬ Clash [v₁] e₂),
    WholeFresh (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.letE x t₁ (.val v₁) e₂)) F (.letVal Θ S M x t₁ v₁ e₂ hcd hnc) →
    PackageAtV DD FD Θ b D Ntgt Utgt S M F .hole
      (.letVal Θ S M x t₁ v₁ e₂ hcd hnc) ∅


def LRStmt : Prop :=
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {R : Region} {τr : Ty} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letregion R τr e, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
    ∀ (Rf : Region) (hfresh : FreshRegionDyn FD Θ S M (.letregion R τr e) Rf)
      {e' : Expr} (hred : e' = e.openRegion R Rf),
    WholeFresh (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.letregion R τr e)) F (.letRegion Θ S M R τr e Rf hfresh hred) →
    PackageAt DD FD Θ b D Ntgt Utgt S M F .hole
      (.letRegion Θ S M R τr e Rf hfresh hred)

def LSStmt : Prop :=
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {L : Atom} {R : Region} {τ : Ty} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letloc (Loc.root L R) (.start R τ) e, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
    (∀ l ∈ Ntgt, l.atom ≠ L) →
    ∀ {Lf : Atom} {c : Cursor} (hτ : Θ R = some τ) (hc : IsZeroCursor DD τ c)
      (hfresh : FreshAtomDyn FD M (.letloc (Loc.root L R) (.start R τ) e) Lf)
      {e' : Expr} (hred : e' = e.openAtom L Lf),
    (∀ l ∈ Ntgt, l.atom ≠ Lf) →
    WholeFresh (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.letloc (Loc.root L R) (.start R τ) e)) F (.letLocStart Θ S M L R τ e Lf c hτ hc hfresh hred) →
    PackageAtV DD FD Θ b D Ntgt Utgt S M F .hole
      (.letLocStart Θ S M L R τ e Lf c hτ hc hfresh hred) ∅


def LTStmt : Prop :=
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {L L' : Atom} {ρ : Pos} {K : Con} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
    (∀ l ∈ Ntgt, l.atom ≠ L) →
    ∀ {Lf : Atom} {c : Cursor} (hc : MRes DD Θ M ⟨L', ρ⟩ c)
      (hfresh : FreshAtomDyn FD M (.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e) Lf)
      {e' : Expr} (hred : e' = e.openAtom L Lf),
    (∀ l ∈ Ntgt, l.atom ≠ Lf) →
    WholeFresh (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e)) F (.letLocTags Θ S M L L' ρ K e Lf c hc hfresh hred) →
    PackageAtV DD FD Θ b D Ntgt Utgt S M F .hole
      (.letLocTags Θ S M L L' ρ K e Lf c hc hfresh hred) ∅


def LFStmt : Prop :=
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {L L' L₀ : Atom} {ρ : Pos} {K : Con} {j : ℕ} {τ' : Ty} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo,
      .letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
    (∀ l ∈ Ntgt, l.atom ≠ L) →
    ∀ {Lf : Atom} {c cK g : Cursor} (hc : MRes DD Θ M ⟨L', ρ⟩ c) (hcK : c.proj [⟨K, j⟩] = some cK)
      (Dv : VWF DD S (ρ.child ⟨K, j⟩) cK τ' g)
      (hfresh : FreshAtomDyn FD M (.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e) Lf)
      {e' : Expr} (hred : e' = e.openAtom L Lf) (hwo : WriteOnce S),
    (∀ l ∈ Ntgt, l.atom ≠ Lf) →
    WholeFresh (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e)) F (.letLocField Θ S M L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hfresh hred hwo) →
    PackageAtV DD FD Θ b D Ntgt Utgt S M F .hole
      (.letLocField Θ S M L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hfresh hred hwo) ∅


def LAStmt : Prop :=
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {L L' : Atom} {ρ : Pos} {τ' : Ty} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
    (∀ l ∈ Ntgt, l.atom ≠ L) →
    ∀ {Lf : Atom} {c c' : Cursor} (hc : MRes DD Θ M ⟨L', ρ⟩ c) (Dv : VWF DD S ρ c τ' c')
      (hfresh : FreshAtomDyn FD M (.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e) Lf)
      {e' : Expr} (hred : e' = e.openAtom L Lf) (hwo : WriteOnce S),
    (∀ l ∈ Ntgt, l.atom ≠ Lf) →
    WholeFresh (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e)) F (.letLocAfter Θ S M L L' ρ τ' e Lf c c' hc Dv hfresh hred hwo) →
    PackageAtV DD FD Θ b D Ntgt Utgt S M F .hole
      (.letLocAfter Θ S M L L' ρ τ' e Lf c c' hc Dv hfresh hred hwo) ∅


def DCStmt : Prop :=
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {K : Con} {l : Loc} {vs : List Val} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K l vs, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
    ∀ {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M l (.mk i CF)),
    WholeFresh (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.datacon K l vs)) F (.dataCon Θ S M K l vs i CF hc) →
    PackageAtV DD FD Θ b D Ntgt Utgt S M F .hole
      (.dataCon Θ S M K l vs i CF hc) ∅


def CAStmt : Prop :=
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {ls : Loc} {pats : List Pat} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .case (.locval ls) pats, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
    ∀ {i : ℕ} {CF : Key → Option Cursor} {K : Con} {τ : Ty} {τs : List Ty} {κ : ℕ}
      {bs : List (Var × LTy)} {eκ : Expr} {m p : ℕ}
      {d : Fin (m + 1) → Cursor} {cj g : Fin m → Cursor} {f : Fin (p + 1) → Cursor} {Lfs : List Atom}
      (hc : MRes DD Θ M ls (.mk i CF)) (hread : Holds S ls.pos i K) (hK : InCtors DD τ K τs)
      (hpat : pats[κ]? = some (.mk K bs eκ))
    (_huniq : ∀ κ' bs' e', pats[κ']? = some (.mk K bs' e') → κ' = κ) (hn : bs.length = τs.length)
    (_hbty : ∀ h (hh : h < bs.length) (hh' : h < τs.length), bs[h].2.ty = τs[h]) (hm : m = numFactored τs τ)
      (hp : p = τs.length - m) (hd₀ : d 0 = .mk i CF)
      (hcj : ∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j))
      (fac : (j : Fin m) → VWF DD S (ls.pos.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j))
      (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j))
      (hf₀ : f 0 = (d (Fin.last m)).tagNext)
      (self : (k : Fin p) → VWF DD S ls.pos (f k.castSucc) τ (f k.succ))
      (hLfs : Lfs.length = τs.length) (hLnd : Lfs.Nodup)
      (hfresh : ∀ a ∈ Lfs, FreshAtomDyn FD M (.case (.locval ls) pats) a)
      (hpos : ∀ h (hh : h < bs.length), (bs[h]'hh).2.loc.pos = casePos ls.pos K m h)
      (hxnd : (bs.map fun b : Var × LTy => b.1).Nodup)
      (hand : (bs.map fun b : Var × LTy => b.2.loc.atom).Nodup) (hcd : eκ.ClauseDistinct)
      (hnc : ¬ Clash ((List.range τs.length).map fun h =>
          Val.locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩)
        (eκ.openAtoms ((bs.map fun b : Var × LTy => b.2.loc.atom).zip Lfs)))
      {e' : Expr}
      (hred : e' = (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)).substVec (bs.map (·.1))
        ((List.range τs.length).map fun h => .locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩))
      (hwo : WriteOnce S),
    WholeFresh (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.case (.locval ls) pats)) F (.case Θ S M ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd
        hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc hred hwo) →
    PackageAtV DD FD Θ b D Ntgt Utgt S M F .hole
      (.case Θ S M ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd
        hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc hred hwo) ∅


def APStmt : Prop :=
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {f : Var} {locs : List Loc} {vs : List Val} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .app f locs vs, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
    (M (Loc.root b.L b.R)).isSome →
    (∀ lout : Loc, locs[vs.length]? = some lout → ∀ l ∈ Ntgt, l.atom ≠ lout.atom) →
    (∀ fd ∈ FD, fd.name = f → ∃ h : FunOk DD FD Θ fd, h.BodyCC) →
    ∀ {ts : Scheme} {xs : List Var} {e e₀ : Expr} {s rest : Supply}
      (hfun : FunctionLookup FD f ts xs e) (hshape : ts.Shaped vs.length) (hxs : xs.length = vs.length)
      (hlocs : locs.length = vs.length + 1)
      (hcons : ∀ i κ (hi : i < ts.quant.length) (hκ : κ < ts.quant.length)
        (hi' : i < locs.length) (hκ' : κ < locs.length),
        ts.quant[i].2 = ts.quant[κ].2 → locs[i].pos = locs[κ].pos)
      (hs : s.FreshFor FD Θ S M (.app f locs vs)) (hfr : freshenE Ren.id s e = some (e₀, rest))
      (hxnd : xs.Nodup) (hqnd : (ts.quant.map (·.1)).Nodup) (hcd : e.ClauseDistinct),
    WholeFresh (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.app f locs vs)) F (.app Θ S M f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr hxnd hqnd hcd) →
    PackageAtV DD FD Θ b D Ntgt Utgt S M F .hole
      (.app Θ S M f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr hxnd hqnd hcd) ∅

/-! ### lem:preservation-le, as two theorems -/

/-- lem:preservation-le's paragraph "Unstarted families the inner term does not
name": each region of `Q'` is absent from `D_1`'s own static components and
located type (strengthen-a's hypotheses), and containment holds of `D_1^-`'s
components for the whole term (containment is read against `F[let x = e₁ in e₂]`). -/
def LERemovalStmt : Prop :=
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A₁ : AEnv} {N₁ U₁ : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {x : Var} {τ₁ : Ty} {l : Loc} {e₁ e₂ : Expr} {t : LTy}
    (D₁ : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, e₁, ⟨τ₁, l⟩⟩)
    (D₂ : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A₁, N₁, U₁,
      Ao, No, Uo, e₂, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx},
    ConfigHyps DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l e₁ e₂ t D₁ D₂) S M Ntgt Utgt F →
    (∀ R ∈ Qle A e₁ e₂, R ∉ TEnv.regions Γ ∧ R ∉ LocSet.regions Sg ∧ R ∉ CEnv.inertRegions C ∧
      R ∉ LocSet.regions N ∧ R ∉ LocSet.regions U ∧ R ≠ l.pos.region) ∧
    Grounded FD Γ Sg C (A.removeSet (Qle A e₁ e₂)) N U M (F.fill (.letE x ⟨τ₁, l⟩ e₁ e₂))

/-- lem:preservation-le's assembly: from the supposition (the reduct package of
the inner step at `D_1^-`), the reduct package of the whole step at `J`.
`D_1^-` is any `Q'`-restriction of `D_1` against `M`. The freshened names avoid
the whole term (`WholeFresh`), as at every case.
The outer package carries the inner package's revealed set `V` (the extension
at the region D-LetRegion reveals propagates through every `let` layer). -/
def LEStmt : Prop :=
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A₁ : AEnv} {N₁ U₁ : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {x : Var} {τ₁ : Ty} {l : Loc} {E' : Ctx} {r : Expr} {e₂ : Expr}
    {t : LTy}
    (D₁ : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩)
    (D₂ : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A₁, N₁, U₁,
      Ao, No, Uo, e₂, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx},
    ConfigHyps DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l (E'.fill r) e₂ t D₁ D₂) S M Ntgt Utgt F →
    FunsOkCC DD FD Θ →
    ∀ {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r' : Expr}
      (B : BStep DD FD ((Ctx.letC x ⟨τ₁, l⟩ E' e₂).fill r) Θ S M r Θ'' S'' M'' r'),
      WholeFresh (DD := DD) (FD := FD) F B →
      ∀ (D₁m : HasType DD FD Θ ((⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩ : Judg).restrict
        (Qle A (E'.fill r) e₂))),
      QRestriction (Qle A (E'.fill r) e₂) M ⟨_, D₁m⟩ ⟨_, D₁⟩ →
      ∀ V : LocSet,
      PackageAtV DD FD Θ b D₁m Ntgt Utgt S M (F.plug (.letC x ⟨τ₁, l⟩ .hole e₂)) E'
        (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)) V →
      PackageAtV DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l (E'.fill r) e₂ t D₁ D₂)
        Ntgt Utgt S M F (.letC x ⟨τ₁, l⟩ E' e₂) B V

end

end SoCal

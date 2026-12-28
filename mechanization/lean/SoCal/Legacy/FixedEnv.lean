/-
The fixed-environment typing judgment and its source-admission predicate.

In the fixed-environment judgment T-LetRegion reads one region typing
environment: a derivation, the `letregion` bodies included, is read at one
global `Θ` (for a program, `Θ_{P;b}`, whose `B(P;b)` includes the `letregion`
annotations), T-LetRegion's annotation is its result type (premise
`hty : t.ty = τ`), and its outputs are unmasked. This module defines, in the
namespace `SoCal.Legacy`, the expression and clause judgments, T-FunctionDef,
T-Program, `B(P;b)` with its `letregion` family, ConsistentAnnotations,
`Θ_{P;b}`, DeclaredAnnotations and SinglyBound for that judgment. `Typable` and
`Admitted` (at the end) package the source hypotheses of type safety on `P`
and `b` (consistent and declared annotations, binder discipline, a T-Program
derivation), in the same shape as the region-allocation calculus's `Admitted`.
The helpers they read (`AObs`, `RegPath`, the syntax functions, ...) are the
ones the region-allocation calculus reads.

The judgment is kept so that admission compatibility (`admission_compat :
Legacy.Admitted P b → Admitted P b`) compares the region-allocation calculus
with it, rather than with a predicate defined to make the comparison trivial.
-/
import SoCal.StaticDefs

namespace SoCal.Legacy

open SoCal

variable (DD : Decls) (FD : List FunDecl) (Θ : Theta)

/-- The pending family `{L^{R.π} | π ∈ paths(R)}` (T-LetLoc-Start,
T-FunctionDef, T-Program). -/
def rootFamily (L : Atom) (R : Region) : LocSet := {l | l.atom = L ∧ l.pos.region = R ∧ RegPath DD Θ R l.pos.path}

/-- The allocation environment `{R ↦ F_L}` of T-FunctionDef and T-Program. -/
noncomputable def bootA (R : Region) (L : Atom) : AEnv :=
  fun R' => if R' = R then some (.started (constFam DD Θ R L)) else none

/-- A scheme of the shape the typing rules read,
`∀_{L⃗_i^{R_i}, L^R}. τ⃗_i@L⃗_i^{R_i} → τ@L^R`: `n+1` quantified root locations,
the `i`-th argument at the `i`-th and the result at the last. -/
def Scheme.Shaped (ts : Scheme) (n : ℕ) : Prop :=
  ts.quant.length = n + 1 ∧ ts.args.length = n ∧
  (∀ i (hi : i < n) (h₁ : i < ts.args.length) (h₂ : i < ts.quant.length),
      ts.args[i].loc = Loc.root ts.quant[i].1 ts.quant[i].2) ∧
  ∀ (h : n < ts.quant.length), ts.res.loc = Loc.root ts.quant[n].1 ts.quant[n].2

mutual
/-- The expression judgment (Section "Static Semantics"). -/
inductive HasType : Judg → Type where
  /-- T-Var -/
  | tVar (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (x : Var) (τ τR : Ty) (l : Loc)
      (hΓ : Γ x = some ⟨τ, l⟩) (hS : l ∈ Sg)
      (hR : Θ l.pos.region = some τR) (hτ : TypeAt DD τR l.pos.path τ) :
      HasType ⟨Γ, Sg, C, A, N, U, A, N, U, .val (.var x), ⟨τ, l⟩⟩
  /-- T-Concrete-Loc -/
  | tLoc (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (τ τR : Ty) (l : Loc)
      (hS : l ∈ Sg) (hR : Θ l.pos.region = some τR) (hτ : TypeAt DD τR l.pos.path τ) :
      HasType ⟨Γ, Sg, C, A, N, U, A, N, U, .val (.locval l), ⟨τ, l⟩⟩
  /-- T-Let -/
  | tLet (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (A' : AEnv) (N' U' : LocSet) (A'' : AEnv) (N'' U'' : LocSet)
      (x : Var) (τ₁ : Ty) (l : Loc) (e₁ e₂ : Expr) (t₂ : LTy)
      (D₁ : HasType ⟨Γ, Sg, C, A, N, U, A', N', U', e₁, ⟨τ₁, l⟩⟩)
      (D₂ : HasType ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A', N', U',
        A'', N'', U'', e₂, t₂⟩) :
      HasType ⟨Γ, Sg, C, A, N, U, A'', N'', U'', .letE x ⟨τ₁, l⟩ e₁ e₂, t₂⟩
  /-- T-Case -/
  | tCase (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (A' : AEnv) (N' U' : LocSet) (v : Val) (τs'' : Ty) (ls : Loc) (pats : List Pat) (t : LTy)
      (Dv : HasType ⟨Γ, Sg, C, A, N, U, A, N, U, .val v, ⟨τs'', ls⟩⟩)
      (hdistinct : (pats.map Pat.con).Nodup)
      (hcover : ∀ K' τs', InCtors DD τs'' K' τs' → ∃ p ∈ pats, p.con = K')
      (Dpat : (i : Fin pats.length) →
        PatType ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, A', N', U', pats[i], t⟩) :
      HasType ⟨Γ, Sg, C, A, N, U, A', N', U', .case v pats, t⟩
  /-- T-LetLoc-Start -/
  | tStart (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (A'' : AEnv) (N'' U' : LocSet) (L : Atom) (R : Region) (τ : Ty) (e : Expr) (t : LTy)
      (hA : AObs DD Θ A ⟨R, []⟩ .phi) (hτ : Θ R = some τ)
      (hfresh : AtomFreshEnvs L Γ Sg C A N U)
      (hN'' : Loc.root L R ∉ N'') (hres : t.loc ≠ Loc.root L R)
      (D : HasType ⟨Γ, Sg, Function.update C (Loc.root L R) (some (.start R τ)),
        A.start DD Θ R L, N ∪ rootFamily DD Θ L R, U, A'', N'', U', e, t⟩) :
      HasType ⟨Γ, Sg, C, A, N, U, A'', N'', U', .letloc (Loc.root L R) (.start R τ) e, t⟩
  /-- T-LetLoc-Advance-Tags -/
  | tAdvTags (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (A'' : AEnv) (N'' U' : LocSet) (L L' L₀ : Atom) (ρ : Pos) (K : Con)
      (τR τp : Ty) (τs : List Ty) (F : Path → Option Atom) (e : Expr) (t : LTy)
      (hA : AObs DD Θ A ρ (.loc ⟨L', ρ⟩)) (hN : (⟨L', ρ⟩ : Loc) ∈ N)
      (hR : Θ ρ.region = some τR) (hτp : TypeAt DD τR ρ.path τp)
      (hK : InCtors DD τp K τs) (hself : τs.length > numFactored τs τp)
      (hroot : ChainRoot C ⟨L', ρ⟩ ⟨L₀, ρ⟩)
      (hchain : FieldChain DD C ⟨L₀, ρ⟩ K (numFactored τs τp + 1) ⟨L', ρ⟩)
      (hothers : ∀ (κ : Key) (π' : Path), PathOf DD τp (κ :: π') → ∀ Lx,
        (⟨Lx, ρ.extend (κ :: π')⟩ : Loc) ∈ N → Lx = L₀ ∧ κ.con ≠ K)
      (hfresh : AtomFreshEnvs L Γ Sg C A N U)
      (hN'' : (⟨L, ρ⟩ : Loc) ∉ N'') (hres : t.loc ≠ ⟨L, ρ⟩)
      (hF : A ρ.region = some (.started F))
      (D : HasType ⟨Γ, Sg, Function.update C ⟨L, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)),
        A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)),
        (N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
          {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'},
        U, A'', N'', U', e, t⟩) :
      HasType ⟨Γ, Sg, C, A, N, U, A'', N'', U', .letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e, t⟩
  /-- T-LetLoc-Advance-Field -/
  | tAdvField (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (A'' : AEnv) (N'' U' : LocSet) (L L' L₀ : Atom) (ρ : Pos) (K : Con) (j : ℕ) (τ' : Ty)
      (F : Path → Option Atom) (e : Expr) (t : LTy)
      (hA : AObs DD Θ A ρ (.loc ⟨L', ρ⟩)) (hN : (⟨L', ρ⟩ : Loc) ∈ N)
      (hS : (⟨L₀, ρ.child ⟨K, j⟩⟩ : Loc) ∈ Sg) (hU : (⟨L₀, ρ.child ⟨K, j⟩⟩ : Loc) ∈ U)
      (hty : TypeOfField DD K j τ')
      (hchain : FieldChain DD C ⟨L₀, ρ⟩ K j ⟨L', ρ⟩)
      (hfresh : AtomFreshEnvs L Γ Sg C A N U)
      (hN'' : (⟨L, ρ⟩ : Loc) ∉ N'') (hres : t.loc ≠ ⟨L, ρ⟩)
      (hF : A ρ.region = some (.started F))
      (D : HasType ⟨Γ, Sg,
        Function.update C ⟨L, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)),
        A.set ρ.region (.started (famUpdate F ρ.path L)), N ∪ {⟨L, ρ⟩},
        U, A'', N'', U', e, t⟩) :
      HasType ⟨Γ, Sg, C, A, N, U, A'', N'', U',
        .letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e, t⟩
  /-- T-LetLoc-After -/
  | tAfter (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (A'' : AEnv) (N'' U' : LocSet) (L L' : Atom) (ρ : Pos) (τR τ' : Ty)
      (F : Path → Option Atom) (e : Expr) (t : LTy)
      (hA : AObs DD Θ A ρ (.loc ⟨L', ρ⟩)) (hS : (⟨L', ρ⟩ : Loc) ∈ Sg)
      (hR : Θ ρ.region = some τR) (hτ' : TypeAt DD τR ρ.path τ')
      (hU : (⟨L', ρ⟩ : Loc) ∈ U) (hN : (⟨L', ρ⟩ : Loc) ∉ N)
      (hnonroot : ρ.path ≠ [] → ∃ Lx, (⟨Lx, ρ⟩ : Loc) ∈ N)
      (hbelow : ∀ πc, PathOf DD τ' πc → πc ≠ [] → ∀ l ∈ N, l.pos ≠ ρ.extend πc)
      (hfresh : AtomFreshEnvs L Γ Sg C A N U)
      (hN'' : (⟨L, ρ⟩ : Loc) ∉ N'') (hres : t.loc ≠ ⟨L, ρ⟩)
      (hF : A ρ.region = some (.started F))
      (D : HasType ⟨Γ, Sg, Function.update C ⟨L, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)),
        A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)),
        N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path},
        U, A'', N'', U', e, t⟩) :
      HasType ⟨Γ, Sg, C, A, N, U, A'', N'', U', .letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e, t⟩
  /-- T-DataConstructor. `ls` names `L₀ … L_m` (with `L₀ = L`) and `ls'` names
  `L'₀ … L'_{p-1}`, the chain locations the rule quantifies. -/
  | tData (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (K : Con) (L : Atom) (ρ : Pos) (vs : List Val) (τ τR : Ty) (τs : List Ty)
      (ls ls' : ℕ → Atom) (F : Path → Option Atom)
      (hK : InCtors DD τ K τs) (hR : Θ ρ.region = some τR) (hτ : TypeAt DD τR ρ.path τ)
      (hn : vs.length = τs.length)
      (hl₀ : ls 0 = L)
      (hfac : ∀ j, 1 ≤ j → j ≤ numFactored τs τ → ∀ τj, τs[j - 1]? = some τj →
        C ⟨ls j, ρ⟩ = some (.advField ⟨ls (j - 1), ρ⟩ K j ⟨τj, ⟨L, ρ.child ⟨K, j⟩⟩⟩))
      (htags : τs.length - numFactored τs τ > 0 →
        C ⟨ls' 0, ρ⟩ = some (.advTags ⟨ls (numFactored τs τ), ρ⟩ K))
      (hafter : ∀ k, 1 ≤ k → k ≤ τs.length - numFactored τs τ - 1 →
        C ⟨ls' k, ρ⟩ = some (.after ⟨τ, ⟨ls' (k - 1), ρ⟩⟩))
      (hN : (⟨L, ρ⟩ : Loc) ∈ N) (hlink : ¬ InFieldLinks C ⟨L, ρ⟩)
      (hNchain : ∀ j, 1 ≤ j → j ≤ numFactored τs τ → (⟨ls j, ρ⟩ : Loc) ∈ N)
      (hbelow : ∀ π', PathOf DD τ π' → π' ≠ [] → ∀ Lx, (⟨Lx, ρ.extend π'⟩ : Loc) ∈ N →
        Lx = L ∧ ∃ (κ : Key) (π'' : Path), π' = κ :: π'' ∧ κ.con ≠ K)
      (hAentry : (τs.length - numFactored τs τ > 0 →
          AObs DD Θ A ρ (.loc ⟨ls' (τs.length - numFactored τs τ - 1), ρ⟩)) ∧
        (τs.length - numFactored τs τ = 0 →
          AObs DD Θ A ρ (.loc ⟨ls (numFactored τs τ), ρ⟩) ∧
            (⟨ls (numFactored τs τ), ρ⟩ : Loc) ∈ N))
      (hUfac : ∀ j, 1 ≤ j → j ≤ numFactored τs τ → (⟨L, ρ.child ⟨K, j⟩⟩ : Loc) ∈ U)
      (hUself : ∀ t, t < τs.length - numFactored τs τ → (⟨ls' t, ρ⟩ : Loc) ∈ U)
      (hF : A ρ.region = some (.started F))
      (Dfac : (j : Fin (numFactored τs τ)) →
        HasType ⟨Γ, Sg, C, A, N, U, A, N, U, .val (vs.getD j (.var ⟨0⟩)),
          ⟨τs.getD j τ, ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩⟩⟩)
      (Dself : (t : Fin (τs.length - numFactored τs τ)) →
        HasType ⟨Γ, Sg, C, A, N, U, A, N, U, .val (vs.getD (numFactored τs τ + t) (.var ⟨0⟩)),
          ⟨τ, ⟨ls' t, ρ⟩⟩⟩) :
      HasType ⟨Γ, Sg, C, A, N, U,
        A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)),
        (((N \ ({⟨L, ρ⟩} : LocSet)) \
            {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩}) \
          {l | l.atom = L ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}),
        (((U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩}) ∪ ({⟨L, ρ⟩} : LocSet)),
        .datacon K ⟨L, ρ⟩ vs, ⟨τ, ⟨L, ρ⟩⟩⟩
  /-- T-App. `ts` is `Function(f)`'s scheme, of the shape
  `∀_{L⃗_i^{R_i}, L^R}. τ⃗_i@L⃗_i^{R_i} → τ@L^R`; `lout` is the call's
  `(n+1)`-th location `L'_out^{R'_out.π}`. -/
  | tApp (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (f : Var) (ts : Scheme) (xs : List Var) (body : Expr) (locs : List Loc) (vs : List Val)
      (lout : Loc) (τro : Ty)
      (hfun : FunctionLookup FD f ts xs body)
      (hshape : ts.Shaped vs.length)
      (hlocs : locs.length = vs.length + 1)
      (hcons : ∀ i κ (hi : i < ts.quant.length) (hκ : κ < ts.quant.length)
        (hi' : i < locs.length) (hκ' : κ < locs.length),
        ts.quant[i].2 = ts.quant[κ].2 → locs[i].pos = locs[κ].pos)
      (hout : locs[vs.length]? = some lout)
      (hR : Θ lout.pos.region = some τro) (hτ : TypeAt DD τro lout.pos.path ts.res.ty)
      (hN : lout ∈ N) (hlink : ¬ InFieldLinks C lout)
      (hA : AObs DD Θ A lout.pos (.loc lout))
      (hlinks : ∀ πc, PathOf DD ts.res.ty πc → πc ≠ [] →
        ¬ InFieldLinks C ⟨lout.atom, lout.pos.extend πc⟩)
      (hsrcs : ∀ πc, PathOf DD ts.res.ty πc → πc ≠ [] →
        ¬ InSources C ⟨lout.atom, lout.pos.extend πc⟩)
      (hothers : ∀ π'', PathOf DD ts.res.ty π'' → π'' ≠ [] → ∀ l ∈ N,
        l.pos = lout.pos.extend π'' → l = ⟨lout.atom, lout.pos.extend π''⟩)
      (Dargs : (i : Fin vs.length) →
        HasType ⟨Γ, Sg, C, A, N, U, A, N, U, .val (vs[i]),
          ⟨(ts.args.getD i ts.res).ty, locs.getD i lout⟩⟩) :
      HasType ⟨Γ, Sg, C, A, N, U, A,
        N \ {l | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧ l.pos = lout.pos.extend π''},
        U ∪ {lout}, .app f locs vs, ⟨ts.res.ty, lout⟩⟩
  /-- T-LetRegion. The rule writes one `τ` for the annotation and the result type (`hty`). -/
  | tRegion (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (A'' : AEnv) (N' U' : LocSet) (R : Region) (τ : Ty) (e : Expr) (t : LTy)
      (hfresh : RegionFreshEnvs R Γ Sg C A N U)
      (D : HasType ⟨Γ, Sg, C, A.insertUnstarted R, N, U, A'', N', U', e, t⟩)
      (hne : R ≠ t.loc.pos.region) (hty : t.ty = τ) :
      HasType ⟨Γ, Sg, C, A, N, U, A'', N', U', .letregion R τ e, t⟩

/-- The clause judgment, T-Pattern. `bls` names the binders' atoms `L'_i`. -/
inductive PatType : PJudg → Type where
  | tPat (τs'' : Ty) (ls : Loc) (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (A' : AEnv) (N' U' : LocSet) (K : Con) (bs : List (Var × LTy)) (e : Expr) (t : LTy)
      (τs : List Ty)
      (hK : InCtors DD τs'' K τs) (hn : bs.length = τs.length)
      (hbind : ∀ i (hi : i < bs.length) (hi' : i < τs.length), bs[i].2.ty = τs[i] ∧
        bs[i].2.loc.pos =
          (if i + 1 ≤ numFactored τs τs'' then ls.pos.child ⟨K, i + 1⟩ else ls.pos))
      (hfresh : ∀ b ∈ bs, AtomFreshEnvs b.2.loc.atom Γ Sg C A N U)
      (hLdistinct : (bs.map (·.2.loc.atom)).Nodup)
      (hxdistinct : (bs.map (·.1)).Nodup)
      (hres : ∀ b ∈ bs, t.loc ≠ b.2.loc)
      (D : HasType ⟨TEnv.extend Γ bs, Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}, C, A, N, U, A', N', U', e, t⟩) :
      PatType ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, A', N', U', .mk K bs e, t⟩
end

/-- T-FunctionDef: `⊢fun fd`, carrying its body derivation. -/
inductive FunOk : FunDecl → Type where
  | tFun (fd : FunDecl) (N' U' : LocSet)
      (hshape : fd.scheme.Shaped fd.params.length)
      (hatoms : (fd.scheme.quant.map Prod.fst).Nodup)
      (hvars : fd.params.Nodup)
      (D : HasType DD FD Θ ⟨paramEnv fd.params fd.scheme.args,
        {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
        fun _ => none,
        bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
        rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region, ∅,
        bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom, N', U',
        fd.body, fd.scheme.res⟩)
      (hdisch : rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region ∩ N' = ∅)
      (hU : U' = {fd.scheme.res.loc}) :
      FunOk fd

/-- The bootstrap static components of T-Program, at bootstrap region `R` and
atom `L`. -/
noncomputable def bootJudg (R : Region) (L : Atom) (A' : AEnv) (N' U' : LocSet) (e : Expr)
    (t : LTy) (τR : Ty) : Judg :=
  ⟨fun _ => none, ∅, Function.update (fun _ => none) (Loc.root L R) (some (.start R τR)),
    bootA DD Θ R L, rootFamily DD Θ L R, ∅, A', N', U', e, t⟩


/-! ### T-Program and the source-admission predicate -/

variable (Θ : Theta)

/-- `⊢prog A';N';U'; dd⃗ ; fd⃗ ; e : τ̂` (T-Program), at the bootstrap region
`R` and atom `L` its derivation takes. -/
inductive ProgType (P : Program) (R : Region) (L : Atom) :
    AEnv → LocSet → LocSet → LTy → Type where
  | tProg (A' : AEnv) (N' U' : LocSet) (t : LTy) (τR : Ty)
      (hwf : WfDecl P.decls)
      (hfuns : (i : Fin P.funs.length) → FunOk P.decls P.funs Θ P.funs[i])
      (hnames : (P.funs.map (·.name)).Nodup)
      (hnoloc : (∀ fd ∈ P.funs, fd.body.locvals = []) ∧ P.main.locvals = [])
      (hR : Θ R = some τR)
      (D : HasType P.decls P.funs Θ (bootJudg P.decls Θ R L A' N' U' P.main t τR))
      (hdisch : rootFamily P.decls Θ L R ∩ N' = ∅)
      (hroot : ∀ l ∈ U', l.pos.path = []) :
      ProgType P R L A' N' U' t


variable (DD : Decls) (FD : List FunDecl)

/-! ### The program region typing environment
(def:program-region-typing-environment) -/

/-- `(R, τ) ∈ B(P; b)`: a `letregion R : τ` of the main expression or of a
declaration body; a scheme's result region at its result type; a scheme's
argument region at that argument's type; or the bootstrap pair. -/
def BRel (P : Program) (b : Boot) (R : Region) (τ : Ty) : Prop :=
  (R, τ) ∈ P.main.letregions ∨ (∃ fd ∈ P.funs, (R, τ) ∈ fd.body.letregions) ∨
  (∃ fd ∈ P.funs, fd.scheme.res.loc.pos.region = R ∧ fd.scheme.res.ty = τ) ∨
  (∃ fd ∈ P.funs, ∃ t ∈ fd.scheme.args, t.loc.pos.region = R ∧ t.ty = τ) ∨
  (R = b.R ∧ τ = b.τ)

/-- `P` has consistent region annotations at `b`: `B(P; b)` is single-valued. -/
def ConsistentAnnotations (P : Program) (b : Boot) : Prop :=
  ∀ R τ₁ τ₂, BRel P b R τ₁ → BRel P b R τ₂ → τ₁ = τ₂

open Classical in
/-- `Θ_{P;b}`: `B(P; b)` read as the partial function it is where consistent. -/
noncomputable def programTheta (P : Program) (b : Boot) : Theta :=
  fun R => if h : ∃ τ, BRel P b R τ then some (Classical.choose h) else none

/-- `P` has declared annotations at `b` (def:declared-annotations). -/
def DeclaredAnnotations (P : Program) (b : Boot) : Prop :=
  let declared := fun τ : Ty => ∃ d ∈ P.decls, d.name = τ
  (∀ Rτ ∈ P.main.letregions ++ P.funs.flatMap (·.body.letregions), declared Rτ.2) ∧
  (∀ Rτ ∈ P.main.starts ++ P.funs.flatMap (·.body.starts), declared Rτ.2) ∧
  (∀ fd ∈ P.funs, (∀ t ∈ fd.scheme.args, declared t.ty) ∧ declared fd.scheme.res.ty) ∧
  declared b.τ

/-! ### Global binder uniqueness and scope discipline (def:singlybound)

Scope is stated by counting occurrences: "the binder's own binding occurrence
is permitted, and every other occurrence stands inside the binder's body"
holds exactly when the name occurs in the whole scope once more than in the
body. -/

/-- The atoms a declaration's binders bind: its scheme's quantified atoms, and
the `letloc` and clause binders of its body. -/
def FunDecl.boundAtoms (fd : FunDecl) : List Atom :=
  fd.scheme.quant.map Prod.fst ++ fd.body.atomBinders.map Prod.fst

/-- The regions a declaration binds: the regions its scheme quantifies (each
region once, several quantified locations may share one), and the
`letregion`s of its body. -/
def FunDecl.boundRegions (fd : FunDecl) : List Region :=
  (fd.scheme.quant.map Prod.snd).dedup ++ fd.body.regionBinders.map Prod.fst

/-- `e` satisfies global binder uniqueness and scope discipline against `FD`
and the bootstrap location `L^R`. -/
def SinglyBound (e : Expr) (FD : List FunDecl) (L : Atom) (R : Region) : Prop :=
  -- Uniqueness.
  (e.atomBinders.map Prod.fst ++ FD.flatMap FunDecl.boundAtoms ++ [L]).Nodup ∧
  (e.regionBinders.map Prod.fst ++ FD.flatMap FunDecl.boundRegions ++ [R]).Nodup ∧
  -- Main-expression scope.
  (∀ ab ∈ e.atomBinders, e.atoms.count ab.1 = ab.2.atoms.count ab.1 + 1) ∧
  (∀ rb ∈ e.regionBinders, e.regions.count rb.1 = rb.2.regions.count rb.1 + 1) ∧
  -- Declaration scope: every name a declaration binds occurs in the main
  -- expression nowhere and in another declaration nowhere; a body binder is
  -- moreover scoped to its own body within the declaration.
  (∀ i (hi : i < FD.length),
    (∀ a ∈ FD[i].boundAtoms, a ∉ e.atoms ∧
      ∀ j (hj : j < FD.length), j ≠ i → a ∉ FD[j].atoms) ∧
    (∀ r ∈ FD[i].boundRegions, r ∉ e.regions ∧
      ∀ j (hj : j < FD.length), j ≠ i → r ∉ FD[j].regions) ∧
    (∀ ab ∈ FD[i].body.atomBinders,
      FD[i].atoms.count ab.1 = ab.2.atoms.count ab.1 + 1) ∧
    (∀ rb ∈ FD[i].body.regionBinders,
      FD[i].regions.count rb.1 = rb.2.regions.count rb.1 + 1))


/-- T-Program derives `⊢prog` at `Θ_{P;b}`, with `b`'s bootstrap region and
atom, for some outputs and some located type (the fixed-environment judgment). -/
def Typable (P : Program) (b : Boot) : Prop :=
  ∃ (A' : AEnv) (N' U' : LocSet) (t : LTy),
    Nonempty (ProgType (programTheta P b) P b.R b.L A' N' U' t)

/-- The fixed-environment source-admission predicate: the source hypotheses of
type safety about `P` and `b`, read in the fixed-environment judgment. -/
def Admitted (P : Program) (b : Boot) : Prop :=
  ConsistentAnnotations P b ∧ DeclaredAnnotations P b ∧
    SinglyBound P.main P.funs b.L b.R ∧ Typable P b

end SoCal.Legacy

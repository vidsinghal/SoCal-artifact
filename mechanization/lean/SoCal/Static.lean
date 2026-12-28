/-
Section "Static Semantics": def:derivation and the typing rules T-Var,
T-Concrete-Loc, T-Let, T-Pattern, T-Case, T-LetLoc-Start,
T-LetLoc-Advance-Tags, T-LetLoc-Advance-Field, T-LetLoc-After,
T-DataConstructor, T-App and T-LetRegion (the constructors of `HasType` and
`PatType`, named after the rule: `HasType.tLet` is T-Let), and T-FunctionDef
(`FunOk`). T-Program, def:clause-complete,
def:program-region-typing-environment, def:declared-annotations,
def:singlybound and def:let-descent are in `SoCal.StaticDefs`.

Derivations are data: each judgment is a `Type`-valued
family, so a derivation is a tree whose nodes can be named, compared and
descended. A judgment's eleven (twelve for a clause) components are bundled
into one record, so that every node of every derivation has one type
`Σ J, HasType J`.

The rules are read under the fixed data `DD` (declarations) and `FD` (function
declarations). The region typing environment `Θ` is an index of each judgment,
as in the document's judgments, so T-LetRegion can read its body at
`Θ[R ↦ τ_ann]`.
Set comprehensions are predicates (CORRESPONDENCE.md, "Representation choices").
-/
import SoCal.Subst

namespace SoCal

/-- An expression judgment `Ψ; Ω ⊢ e : τ̂ ⊣ Ω'`, with `Ψ = (Γ, Σ, C)`,
`Ω = (A, N, U)` and `Ω' = (A', N', U')`: its input components, output
components, subject and located type (def:derivation, item 5). -/
structure Judg where
  Γ : TEnv
  Sg : LocSet
  C : CEnv
  A : AEnv
  N : LocSet
  U : LocSet
  A' : AEnv
  N' : LocSet
  U' : LocSet
  e : Expr
  t : LTy

/-- A clause judgment `τ''@L_s; Ψ; Ω ⊢pat pat : τ̂ ⊣ Ω'`, with the contexts
as in `Judg`. -/
structure PJudg where
  scrut : LTy
  Γ : TEnv
  Sg : LocSet
  C : CEnv
  A : AEnv
  N : LocSet
  U : LocSet
  A' : AEnv
  N' : LocSet
  U' : LocSet
  pat : Pat
  t : LTy

/-- `Γ[x₁ ↦ τ̂₁, …, xₙ ↦ τ̂ₙ]`. -/
def TEnv.extend (Γ : TEnv) : List (Var × LTy) → TEnv
  | [] => Γ
  | (x, t) :: bs => TEnv.extend (Function.update Γ x (some t)) bs

/-- The number of fields of `τs` that are factored against `τ`:
`m = |{j | τ'_j ≠ τ}|`. -/
def numFactored (τs : List Ty) (τ : Ty) : ℕ := (τs.filter (· ≠ τ)).length

/-- The variable environment `{x_i ↦ τ̂_i}` from a parameter vector (T-FunctionDef). -/
def paramEnv (xs : List Var) (ts : List LTy) : TEnv :=
  fun y => ((xs.zip ts).find? (·.1 = y)).map (·.2)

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

/- `Θ` is an index of both judgments, not a parameter: every rule passes its
own `Θ` unchanged to every premise except T-LetRegion, which reads its body at
`Θ[R ↦ τ_ann]` (region-allocation extension, lexical region typing).
`autoPromoteIndices` is disabled, so `Θ` is an index of the inductive types
whether or not Lean could promote it to a parameter. -/
set_option inductive.autoPromoteIndices false in
mutual
/-- The expression judgment (Section "Static Semantics"). -/
inductive HasType : Theta → Judg → Type where
  /-- T-Var -/
  | tVar {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (x : Var) (τ τR : Ty) (l : Loc)
      (hΓ : Γ x = some ⟨τ, l⟩) (hS : l ∈ Sg)
      (hR : Θ l.pos.region = some τR) (hτ : TypeAt DD τR l.pos.path τ) :
      HasType Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val (.var x), ⟨τ, l⟩⟩
  /-- T-Concrete-Loc -/
  | tLoc {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (τ τR : Ty) (l : Loc)
      (hS : l ∈ Sg) (hR : Θ l.pos.region = some τR) (hτ : TypeAt DD τR l.pos.path τ) :
      HasType Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val (.locval l), ⟨τ, l⟩⟩
  /-- T-Let -/
  | tLet {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (A' : AEnv) (N' U' : LocSet) (A'' : AEnv) (N'' U'' : LocSet)
      (x : Var) (τ₁ : Ty) (l : Loc) (e₁ e₂ : Expr) (t₂ : LTy)
      (D₁ : HasType Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e₁, ⟨τ₁, l⟩⟩)
      (D₂ : HasType Θ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A', N', U',
        A'', N'', U'', e₂, t₂⟩) :
      HasType Θ ⟨Γ, Sg, C, A, N, U, A'', N'', U'', .letE x ⟨τ₁, l⟩ e₁ e₂, t₂⟩
  /-- T-Case -/
  | tCase {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (A' : AEnv) (N' U' : LocSet) (v : Val) (τs'' : Ty) (ls : Loc) (pats : List Pat) (t : LTy)
      (Dv : HasType Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val v, ⟨τs'', ls⟩⟩)
      (hdistinct : (pats.map Pat.con).Nodup)
      (hcover : ∀ K' τs', InCtors DD τs'' K' τs' → ∃ p ∈ pats, p.con = K')
      (Dpat : (i : Fin pats.length) →
        PatType Θ ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, A', N', U', pats[i], t⟩) :
      HasType Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .case v pats, t⟩
  /-- T-LetLoc-Start -/
  | tStart {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (A'' : AEnv) (N'' U' : LocSet) (L : Atom) (R : Region) (τ : Ty) (e : Expr) (t : LTy)
      (hA : AObs DD Θ A ⟨R, []⟩ .phi) (hτ : Θ R = some τ)
      (hfresh : AtomFreshEnvs L Γ Sg C A N U)
      (hN'' : Loc.root L R ∉ N'') (hres : t.loc ≠ Loc.root L R)
      (D : HasType Θ ⟨Γ, Sg, Function.update C (Loc.root L R) (some (.start R τ)),
        A.start DD Θ R L, N ∪ rootFamily DD Θ L R, U, A'', N'', U', e, t⟩) :
      HasType Θ ⟨Γ, Sg, C, A, N, U, A'', N'', U', .letloc (Loc.root L R) (.start R τ) e, t⟩
  /-- T-LetLoc-Advance-Tags -/
  | tAdvTags {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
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
      (D : HasType Θ ⟨Γ, Sg, Function.update C ⟨L, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)),
        A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)),
        (N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
          {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'},
        U, A'', N'', U', e, t⟩) :
      HasType Θ ⟨Γ, Sg, C, A, N, U, A'', N'', U', .letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e, t⟩
  /-- T-LetLoc-Advance-Field -/
  | tAdvField {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (A'' : AEnv) (N'' U' : LocSet) (L L' L₀ : Atom) (ρ : Pos) (K : Con) (j : ℕ) (τ' : Ty)
      (F : Path → Option Atom) (e : Expr) (t : LTy)
      (hA : AObs DD Θ A ρ (.loc ⟨L', ρ⟩)) (hN : (⟨L', ρ⟩ : Loc) ∈ N)
      (hS : (⟨L₀, ρ.child ⟨K, j⟩⟩ : Loc) ∈ Sg) (hU : (⟨L₀, ρ.child ⟨K, j⟩⟩ : Loc) ∈ U)
      (hty : TypeOfField DD K j τ')
      (hchain : FieldChain DD C ⟨L₀, ρ⟩ K j ⟨L', ρ⟩)
      (hfresh : AtomFreshEnvs L Γ Sg C A N U)
      (hN'' : (⟨L, ρ⟩ : Loc) ∉ N'') (hres : t.loc ≠ ⟨L, ρ⟩)
      (hF : A ρ.region = some (.started F))
      (D : HasType Θ ⟨Γ, Sg,
        Function.update C ⟨L, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)),
        A.set ρ.region (.started (famUpdate F ρ.path L)), N ∪ {⟨L, ρ⟩},
        U, A'', N'', U', e, t⟩) :
      HasType Θ ⟨Γ, Sg, C, A, N, U, A'', N'', U',
        .letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e, t⟩
  /-- T-LetLoc-After -/
  | tAfter {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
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
      (D : HasType Θ ⟨Γ, Sg, Function.update C ⟨L, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)),
        A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)),
        N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path},
        U, A'', N'', U', e, t⟩) :
      HasType Θ ⟨Γ, Sg, C, A, N, U, A'', N'', U', .letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e, t⟩
  /-- T-DataConstructor. `ls` names `L₀ … L_m` (with `L₀ = L`) and `ls'` names
  `L'₀ … L'_{p-1}`, the chain locations the rule quantifies. -/
  | tData {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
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
        HasType Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val (vs.getD j (.var ⟨0⟩)),
          ⟨τs.getD j τ, ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩⟩⟩)
      (Dself : (t : Fin (τs.length - numFactored τs τ)) →
        HasType Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val (vs.getD (numFactored τs τ + t) (.var ⟨0⟩)),
          ⟨τ, ⟨ls' t, ρ⟩⟩⟩) :
      HasType Θ ⟨Γ, Sg, C, A, N, U,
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
  | tApp {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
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
        HasType Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val (vs[i]),
          ⟨(ts.args.getD i ts.res).ty, locs.getD i lout⟩⟩) :
      HasType Θ ⟨Γ, Sg, C, A, N, U, A,
        N \ {l | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧ l.pos = lout.pos.extend π''},
        U ∪ {lout}, .app f locs vs, ⟨ts.res.ty, lout⟩⟩
  /-- T-LetRegion. `R ∉ dom Θ`; the
  body is read at `Θ[R ↦ τ_ann]` with input `A[R ↦ φ]`; the annotation `τ_ann` is
  independent of the result type; the result lies outside `R`; no pending
  location at `R` survives the body, and every consumable location left at `R`
  is a root. The conclusion removes `R` from the output allocation environment
  and from the output consumable set (scope masking). -/
  | tRegion {Θ : Theta} (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (A'' : AEnv) (N' U' : LocSet) (R : Region) (τ : Ty) (e : Expr) (t : LTy)
      (hdom : Θ R = none)
      (hfresh : RegionFreshEnvs R Γ Sg C A N U)
      (D : HasType (Function.update Θ R (some τ))
        ⟨Γ, Sg, C, A.insertUnstarted R, N, U, A'', N', U', e, t⟩)
      (hne : R ≠ t.loc.pos.region)
      (hNR : ∀ l ∈ N', l.pos.region ≠ R)
      (hUR : ∀ l ∈ U', l.pos.region = R → l.pos.path = []) :
      HasType Θ ⟨Γ, Sg, C, A, N, U, A''.remove R, N', {l | l ∈ U' ∧ l.pos.region ≠ R},
        .letregion R τ e, t⟩

/-- The clause judgment, T-Pattern. `bls` names the binders' atoms `L'_i`. -/
inductive PatType : Theta → PJudg → Type where
  | tPat {Θ : Theta} (τs'' : Ty) (ls : Loc) (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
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
      (D : HasType Θ ⟨TEnv.extend Γ bs, Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}, C, A, N, U, A', N', U', e, t⟩) :
      PatType Θ ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, A', N', U', .mk K bs e, t⟩
end

/-- T-FunctionDef: `⊢fun fd`, carrying its body derivation. The where-block
reads `τ_R` (`F_L`, `paths(R)`), so by def:derivation's convention the rule
applies only where the result region `R` is in `dom Θ` (`hR`). -/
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
      (hU : U' = {fd.scheme.res.loc})
      (hR : ∃ τR, Θ fd.scheme.res.loc.pos.region = some τR) :
      FunOk fd

/-- The bootstrap static components of T-Program, at bootstrap region `R` and
atom `L`. -/
noncomputable def bootJudg (R : Region) (L : Atom) (A' : AEnv) (N' U' : LocSet) (e : Expr)
    (t : LTy) (τR : Ty) : Judg :=
  ⟨fun _ => none, ∅, Function.update (fun _ => none) (Loc.root L R) (some (.start R τR)),
    bootA DD Θ R L, rootFamily DD Θ L R, ∅, A', N', U', e, t⟩

end SoCal

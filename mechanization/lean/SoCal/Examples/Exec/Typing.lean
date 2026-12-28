/-
The typing checker: a computable function over the finite environments of
`SoCal.Examples.Exec.Env` that follows the expression and clause judgments rule by
rule and returns the outputs `A'; N'; U'` and the located type. Every premise of the
rule it applies is checked; nothing is assumed. `SoCal.Examples.Exec.TypingSound`
proves that a result `some o` yields a derivation of the production judgment.
-/
import SoCal.Examples.Exec.Env

namespace SoCal.Exec

open SoCal

/-- The input environments of a judgment. -/
structure SEnv where
  Γ : TEnvL
  Sg : LocL
  C : CEnvL
  A : AEnvL
  N : LocL
  U : LocL

/-- The outputs of a judgment and its located type. -/
structure SOut where
  A : AEnvL
  N : LocL
  U : LocL
  t : LTy

/-- Continue with `k` when the check `b` holds. -/
def req {α : Type} (b : Bool) (k : Option α) : Option α := if b then k else none

@[simp] theorem req_eq_some {α : Type} {b : Bool} {k : Option α} {a : α} :
    req b k = some a ↔ b = true ∧ k = some a := by
  unfold req; cases b <;> simp

/-- A placeholder located type, for `getD`. -/
def dLTy : LTy := ⟨⟨0⟩, ⟨⟨0⟩, ⟨⟨0⟩, []⟩⟩⟩

instance (ts : Scheme) (k : ℕ) : Decidable (ts.Shaped k) := by
  unfold Scheme.Shaped; exact inferInstance

/-- `outEqB o o'`: the two outputs denote the same `A'; N'; U'` and located type. -/
def outEqB (o o' : SOut) : Bool :=
  aEqB o.A o'.A && setEqB o.N o'.N && setEqB o.U o'.U && o.t == o'.t

variable (DD : Decls) (FD : List FunDecl) (n : ℕ)

/-! ### Values -/

/-- T-Var and T-Concrete-Loc: the located type of a value. -/
def tcV (Θ : ThetaL) (Γ : TEnvL) (Sg : LocL) : Val → Option LTy
  | .var x => match Γ.lookup x with
    | some t => req (decide (t.loc ∈ Sg) && tyAt DD Θ t.loc.pos == some t.ty) (some t)
    | none => none
  | .locval l => match tyAt DD Θ l.pos with
    | some τ => req (decide (l ∈ Sg)) (some ⟨τ, l⟩)
    | none => none

/-- The located types of a vector of values. -/
def tcVs (Θ : ThetaL) (Γ : TEnvL) (Sg : LocL) : List Val → Option (List LTy)
  | [] => some []
  | v :: vs => (tcV DD Θ Γ Sg v).bind fun t => (tcVs Θ Γ Sg vs).map (t :: ·)

/-! ### Chains in `C` -/

/-- `root_C(l)`, walking back through `advanceField` entries (with fuel). -/
def chainRootB (C : CEnvL) : ℕ → Loc → Option Atom
  | 0, _ => none
  | k + 1, l => match C.lookup l with
    | some (.advField l' _ _ _) => if l'.pos = l.pos then chainRootB C k l' else none
    | _ => some l.atom

/-- `C ⊢ l₀ ↣_{K, k+1} ⟨a, l₀.pos⟩`, walking back `k` links from `a`. -/
def fieldChainAux (C : CEnvL) (l₀ : Loc) (K : Con) : ℕ → Atom → Bool
  | 0, a => a == l₀.atom
  | k + 1, a => match C.lookup ⟨a, l₀.pos⟩ with
    | some (.advField p K' k' t) =>
        p.pos == l₀.pos && K' == K && k' == k + 1 && tofB DD K (k + 1) == some t.ty &&
          t.loc == ⟨l₀.atom, l₀.pos.child ⟨K, k + 1⟩⟩ && fieldChainAux C l₀ K k p.atom
    | _ => false

/-- `C ⊢ l₀ ↣_{K,j} l'`. -/
def fieldChainB (C : CEnvL) (l₀ : Loc) (K : Con) (j : ℕ) (l' : Loc) : Bool :=
  1 ≤ j && l'.pos == l₀.pos && fieldChainAux DD C l₀ K (j - 1) l'.atom

/-- The factored chain `L₀ … L_m` of T-DataConstructor, found in `C` (`L₀ = L`). -/
def lsF (C : CEnvL) (ρ : Pos) (K : Con) (L : Atom) (τs : List Ty) : ℕ → Atom
  | 0 => L
  | j + 1 =>
    ((C.find? fun e => e.1.pos == ρ &&
        e.2 == .advField ⟨lsF C ρ K L τs j, ρ⟩ K (j + 1) ⟨τs.getD j ⟨0⟩, ⟨L, ρ.child ⟨K, j + 1⟩⟩⟩).map
      (·.1.atom)).getD L

/-- `l` stands at `ρ.(κ.π')` for a path `κ.π'` of `τ` with `κ`'s constructor not `K`. -/
def otherB (τ : Ty) (K : Con) (ρ : Pos) (l : Loc) : Bool :=
  match below ρ l with
  | some (κ :: π') => pathOfB DD τ (κ :: π') && κ.con != K
  | _ => false

/-- `l` stands at `ρ.π` for a non-empty path `π` of `τ`. -/
def strictBelowB (τ : Ty) (ρ : Pos) (l : Loc) : Bool :=
  match below ρ l with
  | some (κ :: π') => pathOfB DD τ (κ :: π')
  | _ => false

/-- `l` stands at `ρ.π` for a path `π` of `τ`. -/
def atOrBelowB (τ : Ty) (ρ : Pos) (l : Loc) : Bool :=
  match below ρ l with
  | some π => pathOfB DD τ π
  | none => false

/-! ### Function lookup and the call's location constraint -/

/-- `Function(f)`: the one declaration named `f`. -/
def funB (f : Var) : Option FunDecl :=
  match FD.filter (·.name == f) with
  | [fd] => some fd
  | _ => none

/-- T-App's and D-App's `hcons`: quantified locations sharing a region are sent to
locations at one position. -/
def consB (ts : Scheme) (locs : List Loc) : Bool :=
  (List.range ts.quant.length).all fun i => (List.range ts.quant.length).all fun κ =>
    !(i < locs.length && κ < locs.length) ||
      ((ts.quant.getD i (⟨0⟩, ⟨0⟩)).2 != (ts.quant.getD κ (⟨0⟩, ⟨0⟩)).2 ||
        (locs.getD i dLTy.loc).pos == (locs.getD κ dLTy.loc).pos)

/-! ### The non-recursive rules -/

/-- T-App. -/
def tcApp (Θ : ThetaL) (E : SEnv) (f : Var) (locs : List Loc) (vs : List Val) : Option SOut :=
  (funB FD f).bind fun fd =>
  (tcVs DD Θ E.Γ E.Sg vs).bind fun ats =>
  match locs[vs.length]? with
  | none => none
  | some lout =>
    let ts := fd.scheme
    req (decide (ts.Shaped vs.length) && locs.length == vs.length + 1 && consB ts locs &&
        tyAt DD Θ lout.pos == some ts.res.ty && decide (lout ∈ E.N) && notLinkB E.C lout &&
        aobsB DD Θ E.A lout.pos (.loc lout) &&
        E.C.all (fun e => !(isAdvFieldB e.2 && e.1.atom == lout.atom &&
          strictBelowB DD ts.res.ty lout.pos e.1)) &&
        E.C.all (fun e => match e.2.pred with
          | some l => !(l.atom == lout.atom && strictBelowB DD ts.res.ty lout.pos l)
          | none => true) &&
        E.N.all (fun l => !strictBelowB DD ts.res.ty lout.pos l || l.atom == lout.atom) &&
        (List.range vs.length).all (fun i =>
          ats.getD i dLTy == ⟨(ts.args.getD i ts.res).ty, locs.getD i lout⟩))
      (some ⟨E.A,
        E.N.filter (fun l => !(l.atom == lout.atom && atOrBelowB DD ts.res.ty lout.pos l)),
        E.U ++ [lout], ⟨ts.res.ty, lout⟩⟩)

/-- T-DataConstructor. -/
def tcData (Θ : ThetaL) (E : SEnv) (K : Con) (l : Loc) (vs : List Val) : Option SOut :=
  let L := l.atom
  let ρ := l.pos
  (tyAt DD Θ ρ).bind fun τ =>
  ((ctorsB DD τ).lookup K).bind fun τs =>
  (famAt E.A ρ.region).bind fun F =>
  (tcVs DD Θ E.Γ E.Sg vs).bind fun ats =>
    let m := numFactored τs τ
    let p := τs.length - m
    let ls := lsF E.C ρ K L τs
    let ls' := fun t => (ats.getD (m + t) dLTy).loc.atom
    req (vs.length == τs.length &&
        (List.range m).all (fun j => E.C.lookup ⟨ls (j + 1), ρ⟩ ==
          some (.advField ⟨ls j, ρ⟩ K (j + 1) ⟨τs.getD j ⟨0⟩, ⟨L, ρ.child ⟨K, j + 1⟩⟩⟩)) &&
        (p == 0 || E.C.lookup ⟨ls' 0, ρ⟩ == some (.advTags ⟨ls m, ρ⟩ K)) &&
        (List.range (p - 1)).all (fun k => E.C.lookup ⟨ls' (k + 1), ρ⟩ ==
          some (.after ⟨τ, ⟨ls' k, ρ⟩⟩)) &&
        decide (l ∈ E.N) && notLinkB E.C l &&
        (List.range m).all (fun j => decide ((⟨ls (j + 1), ρ⟩ : Loc) ∈ E.N)) &&
        E.N.all (fun l' => match below ρ l' with
          | some (κ :: π') => !pathOfB DD τ (κ :: π') || (l'.atom == L && κ.con != K)
          | _ => true) &&
        (if p = 0 then aobsB DD Θ E.A ρ (.loc ⟨ls m, ρ⟩) && decide ((⟨ls m, ρ⟩ : Loc) ∈ E.N)
         else aobsB DD Θ E.A ρ (.loc ⟨ls' (p - 1), ρ⟩)) &&
        (List.range m).all (fun j => decide ((⟨L, ρ.child ⟨K, j + 1⟩⟩ : Loc) ∈ E.U)) &&
        (List.range p).all (fun t => decide ((⟨ls' t, ρ⟩ : Loc) ∈ E.U)) &&
        (List.range m).all (fun j => ats.getD j dLTy == ⟨τs.getD j τ, ⟨L, ρ.child ⟨K, j + 1⟩⟩⟩) &&
        (List.range p).all (fun t => ats.getD (m + t) dLTy == ⟨τ, ⟨ls' t, ρ⟩⟩))
      (some ⟨(ρ.region, some (famDescUpd DD n F Θ ρ.region ρ.path L)) :: E.A,
        E.N.filter (fun l' => l' != l && !((List.range m).any fun j => l' == ⟨ls (j + 1), ρ⟩) &&
          !(l'.atom == L && otherB DD τ K ρ l')),
        (E.U.filter (fun l' => !((List.range m).any fun j => l' == ⟨L, ρ.child ⟨K, j + 1⟩⟩) &&
          !((List.range p).any fun t => l' == ⟨ls' t, ρ⟩))) ++ [l],
        ⟨τ, l⟩⟩)

/-! ### The checker -/

mutual
/-- The expression judgment at `Θ` and inputs `E`. -/
def tcE (Θ : ThetaL) (E : SEnv) : Expr → Option SOut
  | .val v => (tcV DD Θ E.Γ E.Sg v).map fun t => ⟨E.A, E.N, E.U, t⟩
  | .app f locs vs => tcApp DD FD Θ E f locs vs
  | .datacon K l vs => tcData DD n Θ E K l vs
  | .letE x t e₁ e₂ =>
    (tcE Θ E e₁).bind fun o₁ =>
      req (o₁.t == t) (tcE Θ ⟨(x, t) :: E.Γ, E.Sg ++ [t.loc], E.C, o₁.A, o₁.N, o₁.U⟩ e₂)
  | .letloc l le e =>
    match le with
    | .start R τ =>
      req (l.pos == ⟨R, []⟩ && aobsB DD Θ E.A ⟨R, []⟩ .phi && Θ.lookup R == some τ &&
          atomFreshB l.atom E.Γ E.Sg E.C E.A E.N E.U)
        ((tcE Θ ⟨E.Γ, E.Sg, (l, .start R τ) :: E.C,
            (R, some (constRep DD n Θ R l.atom)) :: E.A, E.N ++ rootFam DD n Θ l.atom R, E.U⟩ e).bind
          fun o => req (!decide (l ∈ o.N) && o.t.loc != l) (some o))
    | .advTags l' K =>
      let ρ := l.pos
      (tyAt DD Θ ρ).bind fun τp =>
      ((ctorsB DD τp).lookup K).bind fun τs =>
      (famAt E.A ρ.region).bind fun F =>
      (chainRootB E.C (E.C.length + 1) l').bind fun L₀ =>
      req (l'.pos == ρ && aobsB DD Θ E.A ρ (.loc l') && decide (l' ∈ E.N) &&
          decide (τs.length > numFactored τs τp) &&
          fieldChainB DD E.C ⟨L₀, ρ⟩ K (numFactored τs τp + 1) l' &&
          E.N.all (fun l'' => match below ρ l'' with
            | some (κ :: π') => !pathOfB DD τp (κ :: π') || (l''.atom == L₀ && κ.con != K)
            | _ => true) &&
          atomFreshB l.atom E.Γ E.Sg E.C E.A E.N E.U)
        ((tcE Θ ⟨E.Γ, E.Sg, (l, .advTags l' K) :: E.C,
            (ρ.region, some (famDescUpd DD n F Θ ρ.region ρ.path l.atom)) :: E.A,
            (E.N ++ descFam DD n Θ l.atom ρ.region ρ.path).filter
              (fun l'' => !(l''.atom == L₀ && otherB DD τp K ρ l'')), E.U⟩ e).bind
          fun o => req (!decide (l ∈ o.N) && o.t.loc != l) (some o))
    | .advField l' K j t' =>
      let ρ := l.pos
      (famAt E.A ρ.region).bind fun F =>
      req (l'.pos == ρ && t'.loc.pos == ρ.child ⟨K, j⟩ && aobsB DD Θ E.A ρ (.loc l') &&
          decide (l' ∈ E.N) && decide (t'.loc ∈ E.Sg) && decide (t'.loc ∈ E.U) &&
          tofB DD K j == some t'.ty && fieldChainB DD E.C ⟨t'.loc.atom, ρ⟩ K j l' &&
          atomFreshB l.atom E.Γ E.Sg E.C E.A E.N E.U)
        ((tcE Θ ⟨E.Γ, E.Sg, (l, .advField l' K j t') :: E.C,
            (ρ.region, some ((ρ.path, l.atom) :: F)) :: E.A, E.N ++ [l], E.U⟩ e).bind
          fun o => req (!decide (l ∈ o.N) && o.t.loc != l) (some o))
    | .after t' =>
      let ρ := l.pos
      let l' := t'.loc
      (famAt E.A ρ.region).bind fun F =>
      req (l'.pos == ρ && aobsB DD Θ E.A ρ (.loc l') && decide (l' ∈ E.Sg) &&
          tyAt DD Θ ρ == some t'.ty && decide (l' ∈ E.U) && !decide (l' ∈ E.N) &&
          (ρ.path == [] || E.N.any (·.pos == ρ)) &&
          E.N.all (fun l'' => !strictBelowB DD t'.ty ρ l'') &&
          atomFreshB l.atom E.Γ E.Sg E.C E.A E.N E.U)
        ((tcE Θ ⟨E.Γ, E.Sg, (l, .after t') :: E.C,
            (ρ.region, some (famDescUpd DD n F Θ ρ.region ρ.path l.atom)) :: E.A,
            E.N ++ descFam DD n Θ l.atom ρ.region ρ.path, E.U⟩ e).bind
          fun o => req (!decide (l ∈ o.N) && o.t.loc != l) (some o))
  | .letregion R τ e =>
    req (Θ.lookup R == none && regionFreshB R E.Γ E.Sg E.C E.A E.N E.U)
      ((tcE ((R, τ) :: Θ) ⟨E.Γ, E.Sg, E.C, (R, none) :: E.A, E.N, E.U⟩ e).bind fun o =>
        req (R != o.t.loc.pos.region && o.N.all (·.pos.region != R) &&
            o.U.all (fun l => l.pos.region != R || l.pos.path == []))
          (some ⟨o.A.filter (·.1 != R), o.N, o.U.filter (·.pos.region != R), o.t⟩))
  | .case v pats =>
    (tcV DD Θ E.Γ E.Sg v).bind fun sc =>
      req (decide ((pats.map Pat.con).Nodup) &&
          (ctorsB DD sc.ty).all (fun e => pats.any (·.con == e.1)))
        (tcPats Θ E sc pats)

/-- The clauses of a `case` at scrutinee type `sc`: each clause by T-Pattern, all at
one output. -/
def tcPats (Θ : ThetaL) (E : SEnv) (sc : LTy) : List Pat → Option SOut
  | [] => none
  | .mk K bs e :: ps =>
    ((ctorsB DD sc.ty).lookup K).bind fun τs =>
    req (bs.length == τs.length &&
        decide (∀ i (hi : i < bs.length) (hi' : i < τs.length), bs[i].2.ty = τs[i] ∧
          bs[i].2.loc.pos = (if i + 1 ≤ numFactored τs sc.ty then sc.loc.pos.child ⟨K, i + 1⟩
            else sc.loc.pos)) &&
        bs.all (fun b => atomFreshB b.2.loc.atom E.Γ E.Sg E.C E.A E.N E.U) &&
        decide ((bs.map (·.2.loc.atom)).Nodup) && decide ((bs.map (·.1)).Nodup))
      ((tcE Θ ⟨bs.reverse ++ E.Γ, E.Sg ++ bs.map (·.2.loc), E.C, E.A, E.N, E.U⟩ e).bind fun o =>
        req (bs.all fun b => o.t.loc != b.2.loc)
          (match ps with
           | [] => some o
           | _ => (tcPats Θ E sc ps).bind fun o' => req (outEqB o o') (some o)))
end

end SoCal.Exec

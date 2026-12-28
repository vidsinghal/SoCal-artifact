/-
Section "Dynamic Semantics": the dynamic freshness convention, def:freshen,
rule:dctx (D-Ctx), the nine basic contractions (D-Let-Val, D-LetRegion,
D-LetLoc-Start, D-LetLoc-Advance-Tags, D-LetLoc-Advance-Field, D-LetLoc-After,
D-DataConstructor, D-Case, D-App), and def:multistep.

A basic contraction is stated at a redex, but its fresh-name premises are read
against the complete term `E[r]` the one D-Ctx instance lifting it derives
from (the dynamic freshness convention). The contraction therefore takes that
complete term, `whole`, as a parameter, and D-Ctx supplies it.

A rule applies only where the operations its where-block names are defined:
distinct parameters and quantified atoms (D-App), distinct clause variables
and annotation atoms (D-Case), clause-distinct subjects (`ClauseDistinct`). A
repeated name therefore gives no step. Binders are opened lexically
(def:binder-opening, `SoCal.Open`).

D-Let-Val and D-Case are each stated twice: `BStep` at a redex where no binder
of the subject clashes with a substituted value, whose contractum is the plain
replacement, and `FStep` at a clash, which freshens the subject's binders
first. `Step.ctx` and `Step.ctxFresh` lift them. No `FStep` applies inside a
term typed at the empty variable environment (`FStep.not_typed`,
`SoCal/Results/NoClash.lean`), so from a well-formed configuration every step
is a `Step.ctx`.

Steps are data, like typing derivations: the rule a step used, and the name it
freshened, are read off it (def:step-renaming, def:reduct-package).
-/
import SoCal.Store
import SoCal.Open
import SoCal.Guards

namespace SoCal

variable (DD : Decls) (FD : List FunDecl)

/-! ### Dynamic freshness

A name picked fresh without qualification is fresh for `S`, `M`, the complete
term `E[r]` and `fd⃗`; a fresh region also avoids `dom Θ`. A store names no
atom and no variable; a location map names no variable. -/

def FreshAtomDyn (M : MEnv) (whole : Expr) (a : Atom) : Prop :=
  a ∉ M.atoms ∧ a ∉ whole.atoms ∧ a ∉ funsAtoms FD

def FreshRegionDyn (Θ : Theta) (S : Store) (M : MEnv) (whole : Expr) (R : Region) : Prop :=
  R ∉ S.regions ∧ R ∉ M.regions ∧ R ∉ whole.regions ∧ R ∉ funsRegions FD ∧ Θ R = none

def FreshVarDyn (whole : Expr) (x : Var) : Prop :=
  x ∉ whole.allVars ∧ x ∉ funsVars FD

/-! ### Freshen (def:freshen)

The binding occurrences of a body are its `letloc` atoms, `letregion` regions,
clause binder atoms, and `let` and clause binder variables. Each gets a fresh
name, taken from a supply in a fixed (preorder) order; the binding occurrence
and every occurrence of the bound name in that binder's own lexical scope are
replaced by it, and nothing else. `Freshen` holds for every supply of fresh,
pairwise-distinct names. The function position of an application is a
function name, not a term-variable occurrence, and is left alone. -/

/-- A supply of names, consumed in order. -/
structure Supply where
  atoms   : List Atom
  regions : List Region
  vars    : List Var

/-- The renamings in force: names bound by an enclosing binder of the body map
to their chosen names; every other name to itself. -/
structure Ren where
  atom : Atom → Atom
  region : Region → Region
  var : Var → Var

def Ren.loc (ρn : Ren) (l : Loc) : Loc := ⟨ρn.atom l.atom, ⟨ρn.region l.pos.region, l.pos.path⟩⟩
def Ren.lty (ρn : Ren) (t : LTy) : LTy := ⟨t.ty, ρn.loc t.loc⟩
def Ren.val (ρn : Ren) : Val → Val
  | .var x => .var (ρn.var x)
  | .locval l => .locval (ρn.loc l)
def Ren.locExpr (ρn : Ren) (le : LocExpr) : LocExpr := le.mapLocs ρn.loc ρn.region

/-- Take one name of each kind from the supply. -/
def Supply.takeAtom (s : Supply) : Option (Atom × Supply) :=
  match s.atoms with | a :: as => some (a, { s with atoms := as }) | [] => none
def Supply.takeRegion (s : Supply) : Option (Region × Supply) :=
  match s.regions with | r :: rs => some (r, { s with regions := rs }) | [] => none
def Supply.takeVar (s : Supply) : Option (Var × Supply) :=
  match s.vars with | x :: xs => some (x, { s with vars := xs }) | [] => none

/-- Take a clause's binder names: one variable and one atom per binder. -/
def Supply.takeBinders (s : Supply) : List (Var × LTy) → Option (List (Var × Atom) × Supply)
  | [] => some ([], s)
  | _ :: bs => do
    let (x, s) ← s.takeVar
    let (a, s) ← s.takeAtom
    let (r, s) ← s.takeBinders bs
    return ((x, a) :: r, s)

mutual
/-- Freshen a body under the renamings in force, consuming the supply. -/
def freshenE (ρn : Ren) (s : Supply) : Expr → Option (Expr × Supply)
  | .val v => some (.val (ρn.val v), s)
  | .app f ls vs => some (.app f (ls.map ρn.loc) (vs.map ρn.val), s)
  | .datacon K l vs => some (.datacon K (ρn.loc l) (vs.map ρn.val), s)
  | .letE x t e₁ e₂ => do
    let (x', s) ← s.takeVar
    let (e₁', s) ← freshenE ρn s e₁
    let (e₂', s) ← freshenE { ρn with var := Function.update ρn.var x x' } s e₂
    return (.letE x' (ρn.lty t) e₁' e₂', s)
  | .letloc l le e => do
    let (a', s) ← s.takeAtom
    let (e', s) ← freshenE { ρn with atom := Function.update ρn.atom l.atom a' } s e
    return (.letloc ⟨a', (ρn.loc l).pos⟩ (ρn.locExpr le) e', s)
  | .letregion R τ e => do
    let (R', s) ← s.takeRegion
    let (e', s) ← freshenE { ρn with region := Function.update ρn.region R R' } s e
    return (.letregion R' τ e', s)
  | .case v ps => do
    let (ps', s) ← freshenPats ρn s ps
    return (.case (ρn.val v) ps', s)
def freshenPats (ρn : Ren) (s : Supply) : List Pat → Option (List Pat × Supply)
  | [] => some ([], s)
  | .mk K bs e :: ps => do
    let (names, s) ← s.takeBinders bs
    let ρb : Ren :=
      { ρn with
        var := fun y => ((bs.zip names).find? (·.1.1 = y)).map (·.2.1) |>.getD (ρn.var y)
        atom := fun a => ((bs.zip names).find? (·.1.2.loc.atom = a)).map (·.2.2) |>.getD (ρn.atom a) }
    let (e', s) ← freshenE ρb s e
    let bs' := (bs.zip names).map fun (b, n) => (n.1, (⟨b.2.ty, ⟨n.2, (ρn.loc b.2.loc).pos⟩⟩ : LTy))
    let (ps', s) ← freshenPats ρn s ps
    return (.mk K bs' e' :: ps', s)
end

/-- The identity renaming. -/
def Ren.id : Ren := ⟨fun a => a, fun r => r, fun x => x⟩

/-- A supply of names fit for Freshen at the transition at `Θ`, `S`, `M`,
`whole`: every name fresh for the transition, the names pairwise distinct. -/
def Supply.FreshFor (Θ : Theta) (S : Store) (M : MEnv) (whole : Expr) (s : Supply) : Prop :=
  s.atoms.Nodup ∧ s.regions.Nodup ∧ s.vars.Nodup ∧
    (∀ a ∈ s.atoms, FreshAtomDyn FD M whole a) ∧
    (∀ R ∈ s.regions, FreshRegionDyn FD Θ S M whole R) ∧
    (∀ x ∈ s.vars, FreshVarDyn FD whole x)

/-- `e' = Freshen(e)` for the transition at `Θ`, `S`, `M`, `whole`: freshening
`e` with some fit supply gives `e'`. -/
def Freshen (Θ : Theta) (S : Store) (M : MEnv) (whole : Expr) (e e' : Expr) : Prop :=
  ∃ s rest, s.FreshFor FD Θ S M whole ∧ freshenE Ren.id s e = some (e', rest)

/-! ### Basic contractions `⟨Θ; S; M; r⟩ ⟹_b ⟨Θ'; S'; M'; r'⟩`

The four configuration components of each side are the relation's indices, source
then target; `whole` is the enclosing term `E[r]` the fresh-name premises read. -/

/-- D-Case's binder positions `ρ_h` (0-based `h`): `R_s.π_s.(K, h+1)` for the
factored binders, `R_s.π_s` for the rest. -/
def casePos (ρs : Pos) (K : Con) (m h : ℕ) : Pos := if h < m then ρs.child ⟨K, h + 1⟩ else ρs

/-- `M ∪ {L_{f,h}^{ρ_h} ↦ c_h}` for a list of new entries. -/
def MEnv.extendList (M : MEnv) : List (Loc × Cursor) → MEnv
  | [] => M
  | (l, c) :: es => MEnv.extendList (Function.update M l (some c)) es

inductive BStep (whole : Expr) : Theta → Store → MEnv → Expr → Theta → Store → MEnv → Expr → Type where
  /-- D-Let-Val, at a redex without clash. The substitution is defined on a
  clause-distinct `e₂` (`hcd`); no binder of `e₂` bears a name of `v₁` (`hnc`),
  so the contractum is the plain replacement. (At a clash the rule is
  `FStep.letVal`.) -/
  | letVal (Θ : Theta) (S : Store) (M : MEnv) (x : Var) (t : LTy) (v₁ : Val) (e₂ : Expr)
      (hcd : e₂.ClauseDistinct) (hnc : ¬ Clash [v₁] e₂) :
      BStep whole Θ S M (.letE x t (.val v₁) e₂) Θ S M (e₂.subst1 x v₁)
  /-- D-LetRegion. The contractum is the body opened: `e{R_f/R}` (`hred`). -/
  | letRegion (Θ : Theta) (S : Store) (M : MEnv) (R : Region) (τ : Ty) (e : Expr) (Rf : Region)
      (hfresh : FreshRegionDyn FD Θ S M whole Rf) {e' : Expr} (hred : e' = e.openRegion R Rf) :
      BStep whole Θ S M (.letregion R τ e) (Function.update Θ Rf (some τ)) S M e'
  /-- D-LetLoc-Start. The contractum is the continuation opened: `e{L_f/L}`
  (`hred`); likewise at the other three `letloc` rules. -/
  | letLocStart (Θ : Theta) (S : Store) (M : MEnv) (L : Atom) (R : Region) (τ : Ty) (e : Expr)
      (Lf : Atom) (c : Cursor)
      (hτ : Θ R = some τ) (hc : IsZeroCursor DD τ c) (hfresh : FreshAtomDyn FD M whole Lf) {e' : Expr} (hred : e' = e.openAtom L Lf) :
      BStep whole Θ S M (.letloc (Loc.root L R) (.start R τ) e)
        Θ S (Function.update M (Loc.root Lf R) (some c)) e'
  /-- D-LetLoc-Advance-Tags -/
  | letLocTags (Θ : Theta) (S : Store) (M : MEnv) (L L' : Atom) (ρ : Pos) (K : Con) (e : Expr)
      (Lf : Atom) (c : Cursor)
      (hc : MRes DD Θ M ⟨L', ρ⟩ c) (hfresh : FreshAtomDyn FD M whole Lf) {e' : Expr} (hred : e' = e.openAtom L Lf) :
      BStep whole Θ S M (.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e)
        Θ S (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) e'
  /-- D-LetLoc-Advance-Field. The traversal `D` reads the store's derived view
  `S(ρ)(i)`, which def:storeview defines only at a store writing no address
  twice (`hwo`); likewise at D-LetLoc-After and D-Case. -/
  | letLocField (Θ : Theta) (S : Store) (M : MEnv) (L L' L₀ : Atom) (ρ : Pos) (K : Con) (j : ℕ)
      (τ' : Ty) (e : Expr) (Lf : Atom) (c cK g : Cursor)
      (hc : MRes DD Θ M ⟨L', ρ⟩ c) (hcK : c.proj [⟨K, j⟩] = some cK)
      (D : VWF DD S (ρ.child ⟨K, j⟩) cK τ' g)
      (hfresh : FreshAtomDyn FD M whole Lf) {e' : Expr} (hred : e' = e.openAtom L Lf)
      (hwo : WriteOnce S) :
      BStep whole Θ S M (.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e)
        Θ S (Function.update M ⟨Lf, ρ⟩ (some (c.replace ⟨K, j⟩ g))) e'
  /-- D-LetLoc-After (`hwo`: the traversal's store reads are defined). -/
  | letLocAfter (Θ : Theta) (S : Store) (M : MEnv) (L L' : Atom) (ρ : Pos) (τ' : Ty) (e : Expr)
      (Lf : Atom) (c c' : Cursor)
      (hc : MRes DD Θ M ⟨L', ρ⟩ c) (D : VWF DD S ρ c τ' c')
      (hfresh : FreshAtomDyn FD M whole Lf) {e' : Expr} (hred : e' = e.openAtom L Lf)
      (hwo : WriteOnce S) :
      BStep whole Θ S M (.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e)
        Θ S (Function.update M ⟨Lf, ρ⟩ (some c')) e'
  /-- D-DataConstructor -/
  | dataCon (Θ : Theta) (S : Store) (M : MEnv) (K : Con) (l : Loc) (vs : List Val) (i : ℕ)
      (CF : Key → Option Cursor) (hc : MRes DD Θ M l (.mk i CF)) :
      BStep whole Θ S M (.datacon K l vs) Θ (S ++ [(⟨l.pos, i⟩, K)]) M (.val (.locval l))
  /-- D-Case. `κ` is the clause for `K`, the only one (`huniq`), and its binder types are `K`'s field types `τs` (`hbty`); `Lfs` are the `n` fresh atoms. The clause's binder locations stand at the where-clause's positions `ρ_h` (`hpos`), as the rule's shared metavariable `ρ` requires. The where-block is defined: the clause's variables are pairwise distinct (`hxnd`), its annotation atoms are pairwise distinct (`hand`), and the selected branch is clause-distinct (`hcd`). No binder of the opened branch bears a name of a field location (`hnc`; at a clash the rule is `FStep.case`). The contractum (`hred`) is the branch opened along the annotation atoms, its variables then replaced by the field locations. The store read `S(R_s.π_s)(i) = K` and the traversals are defined only at a write-once store (`hwo`, def:storeview). -/
  | case (Θ : Theta) (S : Store) (M : MEnv) (ls : Loc) (pats : List Pat) (i : ℕ)
      (CF : Key → Option Cursor) (K : Con) (τ : Ty) (τs : List Ty) (κ : ℕ)
      (bs : List (Var × LTy)) (eκ : Expr) (m p : ℕ)
      (d : Fin (m + 1) → Cursor) (cj g : Fin m → Cursor) (f : Fin (p + 1) → Cursor)
      (Lfs : List Atom)
      (hc : MRes DD Θ M ls (.mk i CF))
      (hread : Holds S ls.pos i K)
      (hK : InCtors DD τ K τs)
      (hpat : pats[κ]? = some (.mk K bs eκ))
      (huniq : ∀ κ' bs' e', pats[κ']? = some (.mk K bs' e') → κ' = κ)
      (hn : bs.length = τs.length)
      (hbty : ∀ h (hh : h < bs.length) (hh' : h < τs.length), bs[h].2.ty = τs[h])
      (hm : m = numFactored τs τ)
      (hp : p = τs.length - m)
      (hd₀ : d 0 = .mk i CF)
      (hcj : ∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j))
      (fac : (j : Fin m) → VWF DD S (ls.pos.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j))
      (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j))
      (hf₀ : f 0 = (d (Fin.last m)).tagNext)
      (self : (k : Fin p) → VWF DD S ls.pos (f k.castSucc) τ (f k.succ))
      (hLfs : Lfs.length = τs.length) (hLnd : Lfs.Nodup)
      (hfresh : ∀ a ∈ Lfs, FreshAtomDyn FD M whole a)
      (hpos : ∀ h (hh : h < bs.length), (bs[h]'hh).2.loc.pos = casePos ls.pos K m h)
      (hxnd : (bs.map (·.1)).Nodup) (hand : (bs.map (·.2.loc.atom)).Nodup)
      (hcd : eκ.ClauseDistinct)
      (hnc : ¬ Clash ((List.range τs.length).map fun h =>
          Val.locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩)
        (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)))
      {e' : Expr}
      (hred : e' = (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)).substVec
          (bs.map (·.1))
          ((List.range τs.length).map fun h => .locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩))
      (hwo : WriteOnce S) :
      BStep whole Θ S M (.case (.locval ls) pats) Θ S
        (M.extendList ((List.range τs.length).map fun h =>
          (⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩,
           ((List.ofFn cj) ++ (List.ofFn fun k : Fin p => f k.castSucc)).getD h (.mk 0 fun _ => none))))
        e'
  /-- D-App. `σ` substitutes the call's locations for the scheme's quantified
  ones; `e₀` is `Freshen(e)`, with the supply `s` of names it chose kept as
  data (the names this contraction freshens). The where-block is defined: the
  formal parameters are pairwise distinct (`hxnd`), the quantified atoms are
  pairwise distinct (`hqnd`; with `hshape`, `hlocs` and `hcons` this is
  `LocSubst.WF` of `σ`, `BStep.app_locSubst_wf`), and the declared body is
  clause-distinct (`hcd`). -/
  | app (Θ : Theta) (S : Store) (M : MEnv) (f : Var) (locs : List Loc) (vs : List Val)
      (ts : Scheme) (xs : List Var) (e e₀ : Expr) (s rest : Supply)
      (hfun : FunctionLookup FD f ts xs e)
      (hshape : ts.Shaped vs.length) (hxs : xs.length = vs.length)
      (hlocs : locs.length = vs.length + 1)
      (hcons : ∀ i κ (hi : i < ts.quant.length) (hκ : κ < ts.quant.length)
        (hi' : i < locs.length) (hκ' : κ < locs.length),
        ts.quant[i].2 = ts.quant[κ].2 → locs[i].pos = locs[κ].pos)
      (hs : s.FreshFor FD Θ S M whole) (hfr : freshenE Ren.id s e = some (e₀, rest))
      (hxnd : xs.Nodup) (hqnd : (ts.quant.map (·.1)).Nodup) (hcd : e.ClauseDistinct) :
      BStep whole Θ S M (.app f locs vs) Θ S M
        ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs)

/-! ### Contractions at a clash

Value substitution is capture-avoiding in the three namespaces. When a binder
of the subject bears a name of a substituted value (`Clash`), D-Let-Val and
D-Case first rename the binders of the subject: every binder gets a name of a
supply fresh for the transition (`Freshen`'s `freshenE`), and the plain
replacement is applied to the result, which has no clash. The supply is kept as
data. A well-formed redex has no clash (Results/NoClash), so these contractions
occur at raw terms only. They are the clash halves of the two rules; the
relation of basic contractions is `BStep` together with `FStep`, and D-Ctx
lifts both (`Step.ctx`, `Step.ctxFresh`). -/

inductive FStep (whole : Expr) : Theta → Store → MEnv → Expr → Theta → Store → MEnv → Expr → Type where
  /-- D-Let-Val at a clash: `e₀` is `e₂` with every binder freshened. -/
  | letVal (Θ : Theta) (S : Store) (M : MEnv) (x : Var) (t : LTy) (v₁ : Val) (e₂ e₀ : Expr)
      (s rest : Supply)
      (hcd : e₂.ClauseDistinct) (hclash : Clash [v₁] e₂)
      (hs : s.FreshFor FD Θ S M whole) (hfr : freshenE Ren.id s e₂ = some (e₀, rest)) :
      FStep whole Θ S M (.letE x t (.val v₁) e₂) Θ S M (e₀.subst1 x v₁)
  /-- D-Case at a clash: the premises of `BStep.case`; `e₀` is the opened
  branch with every binder freshened, by a supply whose atoms are not the
  rule's own fresh atoms `Lfs` (`hsL`). -/
  | case (Θ : Theta) (S : Store) (M : MEnv) (ls : Loc) (pats : List Pat) (i : ℕ)
      (CF : Key → Option Cursor) (K : Con) (τ : Ty) (τs : List Ty) (κ : ℕ)
      (bs : List (Var × LTy)) (eκ : Expr) (m p : ℕ)
      (d : Fin (m + 1) → Cursor) (cj g : Fin m → Cursor) (f : Fin (p + 1) → Cursor)
      (Lfs : List Atom) (e₀ : Expr) (s rest : Supply)
      (hc : MRes DD Θ M ls (.mk i CF))
      (hread : Holds S ls.pos i K)
      (hK : InCtors DD τ K τs)
      (hpat : pats[κ]? = some (.mk K bs eκ))
      (huniq : ∀ κ' bs' e', pats[κ']? = some (.mk K bs' e') → κ' = κ)
      (hn : bs.length = τs.length)
      (hbty : ∀ h (hh : h < bs.length) (hh' : h < τs.length), bs[h].2.ty = τs[h])
      (hm : m = numFactored τs τ)
      (hp : p = τs.length - m)
      (hd₀ : d 0 = .mk i CF)
      (hcj : ∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j))
      (fac : (j : Fin m) → VWF DD S (ls.pos.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j))
      (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j))
      (hf₀ : f 0 = (d (Fin.last m)).tagNext)
      (self : (k : Fin p) → VWF DD S ls.pos (f k.castSucc) τ (f k.succ))
      (hLfs : Lfs.length = τs.length) (hLnd : Lfs.Nodup)
      (hfresh : ∀ a ∈ Lfs, FreshAtomDyn FD M whole a)
      (hpos : ∀ h (hh : h < bs.length), (bs[h]'hh).2.loc.pos = casePos ls.pos K m h)
      (hxnd : (bs.map (·.1)).Nodup) (hand : (bs.map (·.2.loc.atom)).Nodup)
      (hcd : eκ.ClauseDistinct)
      (hclash : Clash ((List.range τs.length).map fun h =>
          Val.locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩)
        (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)))
      (hs : s.FreshFor FD Θ S M whole) (hsL : ∀ a ∈ s.atoms, a ∉ Lfs)
      (hfr : freshenE Ren.id s (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)) = some (e₀, rest))
      (hwo : WriteOnce S) :
      FStep whole Θ S M (.case (.locval ls) pats) Θ S
        (M.extendList ((List.range τs.length).map fun h =>
          (⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩,
           ((List.ofFn cj) ++ (List.ofFn fun k : Fin p => f k.castSucc)).getD h (.mk 0 fun _ => none))))
        (e₀.substVec (bs.map (·.1))
          ((List.range τs.length).map fun h => .locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩))

/-- `⟨Θ; S; M; e⟩ ⟶ ⟨Θ'; S'; M'; e'⟩` (D-Ctx): one basic contraction lifted under
an evaluation context; its freshness is read against the complete term. The
contraction is a `BStep`, or, at a D-Let-Val or D-Case redex with a clash, an
`FStep`. -/
inductive Step : Theta → Store → MEnv → Expr → Theta → Store → MEnv → Expr → Type where
  | ctx (E : Ctx) (Θ : Theta) (S : Store) (M : MEnv) (r : Expr)
      (Θ' : Theta) (S' : Store) (M' : MEnv) (r' : Expr)
      (B : BStep DD FD (E.fill r) Θ S M r Θ' S' M' r') :
      Step Θ S M (E.fill r) Θ' S' M' (E.fill r')
  | ctxFresh (E : Ctx) (Θ : Theta) (S : Store) (M : MEnv) (r : Expr)
      (Θ' : Theta) (S' : Store) (M' : MEnv) (r' : Expr)
      (B : FStep DD FD (E.fill r) Θ S M r Θ' S' M' r') :
      Step Θ S M (E.fill r) Θ' S' M' (E.fill r')

/-- Discharges D-Case's `hpos` at a clause whose binders are written out
concretely (the example traces): each binder's position is computed and compared
with `casePos`. -/
macro "case_pos" : tactic =>
  `(tactic| (intro h hh; rcases h with _ | _ | _ | _ | h <;>
    first | rfl | (simp at hh) | (simp_all [casePos, numFactored]) | omega))

/-- Discharges the reduct premise of a `letloc` contraction at a concrete
continuation that does not rebind the consumed atom: the opening is then the
atom renaming (`Expr.openAtom_eq_rename`), which the trace states. -/
macro "open_atom" : tactic =>
  `(tactic| exact (Expr.openAtom_eq_rename _ (by decide)).symm)

/-- The same for D-LetRegion and the region renaming. -/
macro "open_region" : tactic =>
  `(tactic| exact (Expr.openRegion_eq_rename _ _ _ (by decide)).symm)

/-- The same for D-Case: the selected branch rebinds no annotation atom of its
clause, so the simultaneous opening is the simultaneous renaming. -/
macro "open_case" : tactic =>
  `(tactic| exact (congrArg (fun t => Expr.substVec t _ _)
      (Expr.openAtoms_eq_mapLocs _ _ (by decide))).symm)

/-- `⟨Θ; S; M; e⟩ ⟶* ⟨Θ'; S'; M'; e'⟩` (def:multistep): MS-Refl and MS-Step. -/
inductive MultiStep : Theta → Store → MEnv → Expr → Theta → Store → MEnv → Expr → Prop where
  | refl (Θ : Theta) (S : Store) (M : MEnv) (e : Expr) : MultiStep Θ S M e Θ S M e
  | step (Θ : Theta) (S : Store) (M : MEnv) (e : Expr) (Θ₁ : Theta) (S₁ : Store) (M₁ : MEnv)
      (e₁ : Expr) (Θ₂ : Theta) (S₂ : Store) (M₂ : MEnv) (e₂ : Expr) :
      Step DD FD Θ S M e Θ₁ S₁ M₁ e₁ → MultiStep Θ₁ S₁ M₁ e₁ Θ₂ S₂ M₂ e₂ →
      MultiStep Θ S M e Θ₂ S₂ M₂ e₂

end SoCal

/-
The shared library of the recursive examples (L27–L56). Its datatype and function declarations
are maintained in `mechanization/examples/programs/recursive.library.json` and generated into
`SoCal.Examples.Programs.RecursiveLib` (imported here, same names and namespace); this module adds
the function names, the templates several declarations instantiate, builders for the input values
the main expressions construct, and the values results are read back as.

Every function declaration `f` has its own name range: its name is the variable `⟨b⟩`
and its binders use atoms, regions and variables from `b+1` up, for the base `b` given
beside it. A program may therefore include any subset of these declarations and still
satisfy global binder uniqueness (def:singlybound). The main expressions use names
below 100; the bootstrap location is `L0^R0`.

Nat is unary: `n` is `S(…S(Z))`, one cell per constructor, so a payload `n` occupies
`n + 1` cells and its traversal reads each of them.
-/
import SoCal.Examples.Exec.Harness
import SoCal.Examples.Exec.Pretty
import SoCal.Examples.Programs.RecursiveLib

namespace SoCal.Examples.Recursive

open SoCal SoCal.Exec

/-! ### Datatypes and function declarations

The types `tNat`, `tTree`, `tList`, `tBool`, `tShape`, their constructors (`kZ`, `kS`, …), the
datatype declarations `dNat`, `dTree`, `dList`, `dBool`, `dShape` and the 34 function declarations
(`copyNat`, `inc`, …, `member`) are maintained once, in the shared library
`mechanization/examples/programs/recursive.library.json`, and generated into
`SoCal.Examples.Programs.RecursiveLib` under these names, in this namespace. Canonical programs select
them by name. This module keeps the function names (`fCopyNat`, …: `names_agree` checks them against
the declarations), the templates that describe several declarations (`treeMap`, `treeFold`,
`listMap`; each instance is checked by `rfl`), and the builders of inputs and values. -/

/-! ### Name helpers -/

def A (i : ℕ) : Atom := ⟨i⟩
def R (i : ℕ) : Region := ⟨i⟩
def V (i : ℕ) : Var := ⟨i⟩
def v (i : ℕ) : Val := .var ⟨i⟩
/-- `Li^Rj` -/
def rt (a r : ℕ) : Loc := Loc.root ⟨a⟩ ⟨r⟩
/-- `Li^{Rj.(K,1)}`, the first field of `K` below the root of `Rj`. -/
def fld (a r : ℕ) (K : Con) : Loc := ⟨⟨a⟩, ⟨⟨r⟩, [⟨K, 1⟩]⟩⟩

/-- A declaration named `⟨f⟩` whose `i`-th quantified location is `Lq^Rq` for the `i`-th
entry `(q, τ)` of `args ++ [out]`. -/
def mkFun (f : ℕ) (args : List (ℕ × Ty)) (out : ℕ × Ty) (body : Expr) : FunDecl :=
  ⟨V f, ⟨(args ++ [out]).map (fun p => (A p.1, R p.1)), args.map (fun p => ⟨p.2, rt p.1 p.1⟩),
    ⟨out.2, rt out.1 out.1⟩⟩, args.map (fun p => V p.1), body⟩

/-! ### Function names -/

def fCopyNat : ℕ := 100
def fInc : ℕ := 200
def fDouble : ℕ := 300
def fAdd : ℕ := 400
def fMax : ℕ := 500
def fMul : ℕ := 600
def fFib : ℕ := 700
def fEven : ℕ := 800
def fOdd : ℕ := 900
def fEqNat : ℕ := 1000
def fCopyTree : ℕ := 1100
def fIncTree : ℕ := 1200
def fDoubleTree : ℕ := 1300
def fZeroTree : ℕ := 1400
def fMirror : ℕ := 1500
def fMirrorInc : ℕ := 1600
def fShape : ℕ := 1700
def fSize : ℕ := 1800
def fLeaves : ℕ := 1900
def fHeight : ℕ := 2000
def fSumTree : ℕ := 2100
def fMaxTree : ℕ := 2200
def fCountZeros : ℕ := 2300
def fToList : ℕ := 2400
def fCopyList : ℕ := 2500
def fAppend : ℕ := 2600
def fMapSucc : ℕ := 2700
def fLength : ℕ := 2800
def fSumList : ℕ := 2900
def fRev : ℕ := 3000
def fReverse : ℕ := 3100
def fAllZero : ℕ := 3200
def fMember : ℕ := 3300
def fZipAdd : ℕ := 3400

/-- A call `f [locs] [args]`. -/
def call (f : ℕ) (locs : List Loc) (args : List ℕ) : Expr := .app (V f) locs (args.map v)

/-- Each declaration of the library is named by its function name here (the templates and `mainCall`
use the numbers). -/
theorem names_agree :
    [copyNat, inc, double, add, max, mul, fib, even, odd, eqNat, copyTree, incTree, doubleTree, zeroTree, mirror, mirrorInc, shape, size, leaves, height, sumTree, maxTree, countZeros, toList, copyList, append, mapSucc, length, sumList, rev, reverse, allZero, member, zipAdd].map (·.name) =
      [fCopyNat, fInc, fDouble, fAdd, fMax, fMul, fFib, fEven, fOdd, fEqNat, fCopyTree, fIncTree, fDoubleTree, fZeroTree, fMirror, fMirrorInc, fShape, fSize, fLeaves, fHeight, fSumTree, fMaxTree, fCountZeros, fToList, fCopyList, fAppend, fMapSucc, fLength, fSumList, fRev, fReverse, fAllZero, fMember, fZipAdd].map V := rfl

/-! ### Tree map templates -/

/-- The payload a tree map writes at `L_out^{R_out.(Node,1)}` from the payload binder
at `L_in^{R_in.(Node,1)}`: a call of a `Nat → Nat` function, or the constant `Z`. -/
inductive Payload where
  | call (g : ℕ)
  | zero

def payloadExpr : Payload → (src dst : Loc) → (x : ℕ) → Expr
  | .call g, src, dst, x => call g [src, dst] [x]
  | .zero, _, dst, _ => .datacon kZ dst []

/-- A tree map: `f Leaf = Leaf`, `f (Node n l r) = Node (g n) (f l) (f r)`, or, with
`swap`, `Node (g n) (f r) (f l)`. -/
def treeMap (b : ℕ) (g : Payload) (swap : Bool) : FunDecl :=
  let first := if swap then (b + 5, b + 4) else (b + 4, b + 3)
  let second := if swap then (b + 4, b + 3) else (b + 5, b + 4)
  mkFun b [(b + 1, tTree)] (b + 2, tTree)
    (.case (v (b + 1))
      [.mk kLeaf [] (.datacon kLeaf (rt (b + 2) (b + 2)) []),
       .mk kNode [(V (b + 2), ⟨tNat, fld (b + 3) (b + 1) kNode⟩), (V (b + 3), ⟨tTree, rt (b + 4) (b + 1)⟩),
          (V (b + 4), ⟨tTree, rt (b + 5) (b + 1)⟩)]
        (.letE (V (b + 5)) ⟨tNat, fld (b + 2) (b + 2) kNode⟩
          (payloadExpr g (fld (b + 3) (b + 1) kNode) (fld (b + 2) (b + 2) kNode) (b + 2))
          (.letloc (rt (b + 6) (b + 2)) (.advField (rt (b + 2) (b + 2)) kNode 1 ⟨tNat, fld (b + 2) (b + 2) kNode⟩)
            (.letloc (rt (b + 7) (b + 2)) (.advTags (rt (b + 6) (b + 2)) kNode)
              (.letE (V (b + 6)) ⟨tTree, rt (b + 7) (b + 2)⟩
                (call b [rt first.1 (b + 1), rt (b + 7) (b + 2)] [first.2])
                (.letloc (rt (b + 8) (b + 2)) (.after ⟨tTree, rt (b + 7) (b + 2)⟩)
                  (.letE (V (b + 7)) ⟨tTree, rt (b + 8) (b + 2)⟩
                    (call b [rt second.1 (b + 1), rt (b + 8) (b + 2)] [second.2])
                    (.datacon kNode (rt (b + 2) (b + 2)) [v (b + 5), v (b + 6), v (b + 7)])))))))])

theorem copyTree_eq : copyTree = treeMap fCopyTree (.call fCopyNat) false := rfl
theorem incTree_eq : incTree = treeMap fIncTree (.call fInc) false := rfl
theorem doubleTree_eq : doubleTree = treeMap fDoubleTree (.call fDouble) false := rfl
theorem zeroTree_eq : zeroTree = treeMap fZeroTree .zero false := rfl
theorem mirror_eq : mirror = treeMap fMirror (.call fCopyNat) true := rfl
theorem mirrorInc_eq : mirrorInc = treeMap fMirrorInc (.call fInc) true := rfl

/-! ### Tree reduction templates -/

/-- A tree reduction to a `Nat`: `f Leaf = leaf`, and at `Node n l r` the results of
`f l` and `f r` are computed into two local regions and then combined by `combine`.
`combine b n a c` receives the base and the variables of the payload and of the two
results; the payload stands at `L(b+3)^{R(b+1).(Node,1)}`, the results at
`L(b+7)^R(b+6)` and `L(b+9)^R(b+8)`, and the output at `L(b+2)^R(b+2)`. -/
def treeFold (b : ℕ) (leaf : Expr) (combine : Expr) : FunDecl :=
  mkFun b [(b + 1, tTree)] (b + 2, tNat)
    (.case (v (b + 1))
      [.mk kLeaf [] leaf,
       .mk kNode [(V (b + 2), ⟨tNat, fld (b + 3) (b + 1) kNode⟩), (V (b + 3), ⟨tTree, rt (b + 4) (b + 1)⟩),
          (V (b + 4), ⟨tTree, rt (b + 5) (b + 1)⟩)]
        (.letregion (R (b + 6)) tNat
          (.letloc (rt (b + 7) (b + 6)) (.start (R (b + 6)) tNat)
            (.letE (V (b + 5)) ⟨tNat, rt (b + 7) (b + 6)⟩ (call b [rt (b + 4) (b + 1), rt (b + 7) (b + 6)] [b + 3])
              (.letregion (R (b + 8)) tNat
                (.letloc (rt (b + 9) (b + 8)) (.start (R (b + 8)) tNat)
                  (.letE (V (b + 6)) ⟨tNat, rt (b + 9) (b + 8)⟩
                    (call b [rt (b + 5) (b + 1), rt (b + 9) (b + 8)] [b + 4])
                    combine))))))])

/-- `S (g a c)` at the output. -/
def succOf (b g : ℕ) : Expr :=
  .letloc (rt (b + 10) (b + 2)) (.advTags (rt (b + 2) (b + 2)) kS)
    (.letE (V (b + 7)) ⟨tNat, rt (b + 10) (b + 2)⟩
      (call g [rt (b + 7) (b + 6), rt (b + 9) (b + 8), rt (b + 10) (b + 2)] [b + 5, b + 6])
      (.datacon kS (rt (b + 2) (b + 2)) [v (b + 7)]))

/-- `g n (g a c)` at the output, the inner result in a third local region. -/
def withPayload (b g : ℕ) : Expr :=
  .letregion (R (b + 10)) tNat
    (.letloc (rt (b + 11) (b + 10)) (.start (R (b + 10)) tNat)
      (.letE (V (b + 7)) ⟨tNat, rt (b + 11) (b + 10)⟩
        (call g [rt (b + 7) (b + 6), rt (b + 9) (b + 8), rt (b + 11) (b + 10)] [b + 5, b + 6])
        (call g [fld (b + 3) (b + 1) kNode, rt (b + 11) (b + 10), rt (b + 2) (b + 2)] [b + 2, b + 7])))

/-- `size Leaf = Z`, `size (Node n l r) = S (add (size l) (size r))`. -/
theorem size_eq : size = (
  treeFold fSize (.datacon kZ (rt (fSize + 2) (fSize + 2)) []) (succOf fSize fAdd)) := rfl

/-- `leaves Leaf = S Z`, `leaves (Node n l r) = add (leaves l) (leaves r)`. -/
theorem leaves_eq : leaves = (
  let b := fLeaves
  treeFold b
    (.letloc (rt (b + 12) (b + 2)) (.advTags (rt (b + 2) (b + 2)) kS)
      (.letE (V (b + 8)) ⟨tNat, rt (b + 12) (b + 2)⟩ (.datacon kZ (rt (b + 12) (b + 2)) [])
        (.datacon kS (rt (b + 2) (b + 2)) [v (b + 8)])))
    (call fAdd [rt (b + 7) (b + 6), rt (b + 9) (b + 8), rt (b + 2) (b + 2)] [b + 5, b + 6])) := rfl

/-- `height Leaf = Z`, `height (Node n l r) = S (max (height l) (height r))`. -/
theorem height_eq : height = (
  treeFold fHeight (.datacon kZ (rt (fHeight + 2) (fHeight + 2)) []) (succOf fHeight fMax)) := rfl

/-- `sumTree Leaf = Z`, `sumTree (Node n l r) = add n (add (sumTree l) (sumTree r))`. -/
theorem sumTree_eq : sumTree = (
  treeFold fSumTree (.datacon kZ (rt (fSumTree + 2) (fSumTree + 2)) []) (withPayload fSumTree fAdd)) := rfl

/-- `maxTree Leaf = Z`, `maxTree (Node n l r) = max n (max (maxTree l) (maxTree r))`. -/
theorem maxTree_eq : maxTree = (
  treeFold fMaxTree (.datacon kZ (rt (fMaxTree + 2) (fMaxTree + 2)) []) (withPayload fMaxTree fMax)) := rfl

/-- `countZeros`: the number of nodes whose payload is `Z`. -/
theorem countZeros_eq : countZeros = (
  let b := fCountZeros
  treeFold b (.datacon kZ (rt (b + 2) (b + 2)) [])
    (.case (v (b + 2))
      [.mk kZ [] (succOf b fAdd),
       .mk kS [(V (b + 8), ⟨tNat, fld (b + 11) (b + 1) kNode⟩)]
        (call fAdd [rt (b + 7) (b + 6), rt (b + 9) (b + 8), rt (b + 2) (b + 2)] [b + 5, b + 6])])) := rfl

/-! ### List map template -/

/-- A list map: `f Nil = Nil`, `f (Cons h t) = Cons (g h) (f t)`. -/
def listMap (b : ℕ) (g : ℕ) : FunDecl :=
  mkFun b [(b + 1, tList)] (b + 2, tList)
    (.case (v (b + 1))
      [.mk kNil [] (.datacon kNil (rt (b + 2) (b + 2)) []),
       .mk kCons [(V (b + 2), ⟨tNat, fld (b + 3) (b + 1) kCons⟩), (V (b + 3), ⟨tList, rt (b + 4) (b + 1)⟩)]
        (.letE (V (b + 4)) ⟨tNat, fld (b + 2) (b + 2) kCons⟩
          (call g [fld (b + 3) (b + 1) kCons, fld (b + 2) (b + 2) kCons] [b + 2])
          (.letloc (rt (b + 5) (b + 2)) (.advField (rt (b + 2) (b + 2)) kCons 1 ⟨tNat, fld (b + 2) (b + 2) kCons⟩)
            (.letloc (rt (b + 6) (b + 2)) (.advTags (rt (b + 5) (b + 2)) kCons)
              (.letE (V (b + 5)) ⟨tList, rt (b + 6) (b + 2)⟩
                (call b [rt (b + 4) (b + 1), rt (b + 6) (b + 2)] [b + 3])
                (.datacon kCons (rt (b + 2) (b + 2)) [v (b + 4), v (b + 5)])))))])

theorem copyList_eq : copyList = listMap fCopyList fCopyNat := rfl
theorem mapSucc_eq : mapSucc = listMap fMapSucc fInc := rfl

/-! ### Building inputs in a main expression

Each builder writes a value at a location, consuming names from a counter `c` (atoms and
variables share it), and returns the expression prefix, the variable bound to the
value and the next counter. -/

/-- A unary numeral at `L^ρ`. -/
def buildNat : ℕ → Atom → Pos → ℕ → (Expr → Expr) × ℕ × ℕ
  | 0, L, ρ, c => (fun k => .letE (V c) ⟨tNat, ⟨L, ρ⟩⟩ (.datacon kZ ⟨L, ρ⟩ []) k, c, c + 1)
  | k + 1, L, ρ, c =>
    let (bld, w, c') := buildNat k (A c) ρ (c + 1)
    (fun e => .letloc ⟨A c, ρ⟩ (.advTags ⟨L, ρ⟩ kS)
      (bld (.letE (V c') ⟨tNat, ⟨L, ρ⟩⟩ (.datacon kS ⟨L, ρ⟩ [v w]) e)), c', c' + 1)

/-- A tree, described by its payloads. -/
inductive NTree where
  | leaf
  | node (n : ℕ) (l r : NTree)
deriving Repr, DecidableEq

/-- A tree at `L^ρ`. -/
def buildTree : NTree → Atom → Pos → ℕ → (Expr → Expr) × ℕ × ℕ
  | .leaf, L, ρ, c => (fun k => .letE (V c) ⟨tTree, ⟨L, ρ⟩⟩ (.datacon kLeaf ⟨L, ρ⟩ []) k, c, c + 1)
  | .node k l r, L, ρ, c =>
    let (bp, p, c1) := buildNat k L (ρ.child ⟨kNode, 1⟩) c
    let (bl, vl, c2) := buildTree l (A (c1 + 1)) ρ (c1 + 2)
    let (br, vr, c3) := buildTree r (A (c2)) ρ (c2 + 1)
    (fun e => bp (.letloc ⟨A c1, ρ⟩ (.advField ⟨L, ρ⟩ kNode 1 ⟨tNat, ⟨L, ρ.child ⟨kNode, 1⟩⟩⟩)
      (.letloc ⟨A (c1 + 1), ρ⟩ (.advTags ⟨A c1, ρ⟩ kNode)
        (bl (.letloc ⟨A c2, ρ⟩ (.after ⟨tTree, ⟨A (c1 + 1), ρ⟩⟩)
          (br (.letE (V c3) ⟨tTree, ⟨L, ρ⟩⟩ (.datacon kNode ⟨L, ρ⟩ [v p, v vl, v vr]) e)))))),
     c3, c3 + 1)

/-- A list at `L^ρ`. -/
def buildList : List ℕ → Atom → Pos → ℕ → (Expr → Expr) × ℕ × ℕ
  | [], L, ρ, c => (fun k => .letE (V c) ⟨tList, ⟨L, ρ⟩⟩ (.datacon kNil ⟨L, ρ⟩ []) k, c, c + 1)
  | n :: ns, L, ρ, c =>
    let (bh, h, c1) := buildNat n L (ρ.child ⟨kCons, 1⟩) c
    let (bt, t, c2) := buildList ns (A (c1 + 1)) ρ (c1 + 2)
    (fun e => bh (.letloc ⟨A c1, ρ⟩ (.advField ⟨L, ρ⟩ kCons 1 ⟨tNat, ⟨L, ρ.child ⟨kCons, 1⟩⟩⟩)
      (.letloc ⟨A (c1 + 1), ρ⟩ (.advTags ⟨A c1, ρ⟩ kCons)
        (bt (.letE (V c2) ⟨tList, ⟨L, ρ⟩⟩ (.datacon kCons ⟨L, ρ⟩ [v h, v t]) e)))),
     c2, c2 + 1)

/-- An input value. -/
inductive Input where
  | nat (n : ℕ)
  | tree (t : NTree)
  | list (ns : List ℕ)

def Input.ty : Input → Ty
  | .nat _ => tNat
  | .tree _ => tTree
  | .list _ => tList

def Input.build : Input → Atom → Pos → ℕ → (Expr → Expr) × ℕ × ℕ
  | .nat n => buildNat n
  | .tree t => buildTree t
  | .list ns => buildList ns

/-- `letregion R : τ in letloc L^R = start R : τ in <build the input at L^R> …`, with
the region, atom and the builder's counter all starting at `c`. -/
def withInput (x : Input) (c : ℕ) : (Expr → Expr) × ℕ × ℕ :=
  let (bld, w, c') := x.build (A c) ⟨R c, []⟩ (c + 1)
  (fun e => .letregion (R c) x.ty (.letloc (rt c c) (.start (R c) x.ty) (bld e)), w, c')

/-- A main expression that builds each input in its own region, from the first
counter value on, and ends with `k` applied to the input variables and roots. -/
def withInputs : List Input → ℕ → (List (ℕ × Loc) → Expr) → Expr
  | [], _, k => k []
  | x :: xs, c, k =>
    let (bld, w, c') := withInput x c
    bld (withInputs xs c' (fun ws => k ((w, rt c c) :: ws)))

/-- As `withInputs`, the continuation also receiving the next free counter value. -/
def withInputsC : List Input → ℕ → (List (ℕ × Loc) → ℕ → Expr) → Expr
  | [], c, k => k [] c
  | x :: xs, c, k =>
    let (bld, w, c') := withInput x c
    bld (withInputsC xs c' (fun ws c'' => k ((w, rt c c) :: ws) c''))

/-- A result of type `τ` computed into a fresh local region `Rc` by `f` on arguments
`ws`, bound to the variable `xc`, before the continuation. -/
def intoRegion (c : ℕ) (τ : Ty) (f : ℕ) (ws : List (ℕ × Loc)) (k : Expr) : Expr :=
  .letregion (R c) τ (.letloc (rt c c) (.start (R c) τ)
    (.letE (V c) ⟨τ, rt c c⟩ (call f (ws.map (·.2) ++ [rt c c]) (ws.map (·.1))) k))

/-- `main` computing `g (f x)`: `f x` in a local region of type `τ`, then `g` of it
written at the bootstrap location. -/
def mainCompose (f : ℕ) (τ : Ty) (g : ℕ) (x : Input) : Expr :=
  withInputsC [x] 1 fun ws c => intoRegion c τ f ws (call g [rt c c, rt 0 0] [c])

/-- `main` computing `h (f x) (g x)`: `f x` and `g x` in two local `Nat` regions, then
`h` of both written at the bootstrap location. -/
def mainTwoRegions (f g h : ℕ) (x : Input) : Expr :=
  withInputsC [x] 1 fun ws c =>
    intoRegion c tNat f ws (intoRegion (c + 1) tNat g ws
      (call h [rt c c, rt (c + 1) (c + 1), rt 0 0] [c, c + 1]))

/-- `main` calling `f` on the inputs, writing its result at the bootstrap `L0^R0`. -/
def mainCall (f : ℕ) (xs : List Input) : Expr :=
  withInputs xs 1 fun ws => call f (ws.map (·.2) ++ [rt 0 0]) (ws.map (·.1))

/-! ### Values read back -/

def natV : ℕ → RVal
  | 0 => .node kZ []
  | n + 1 => .node kS [natV n]

def treeV : NTree → RVal
  | .leaf => .node kLeaf []
  | .node n l r => .node kNode [natV n, treeV l, treeV r]

def listV : List ℕ → RVal
  | [] => .node kNil []
  | n :: ns => .node kCons [natV n, listV ns]

def boolV (b : Bool) : RVal := .node (if b then kT else kF) []

/-- A tree's shape. -/
inductive NShape where
  | tip
  | fork (l r : NShape)

def shapeV : NShape → RVal
  | .tip => .node kTip []
  | .fork l r => .node kFork [shapeV l, shapeV r]

/-! ### Lean reference functions

The intended functions, on Lean values. They document what each program computes and
are compared with the expected results; the proofs about the programs do not use them. -/

namespace NTree

def mapP (g : ℕ → ℕ) : NTree → NTree
  | .leaf => .leaf
  | .node n l r => .node (g n) (mapP g l) (mapP g r)

def mirror : NTree → NTree
  | .leaf => .leaf
  | .node n l r => .node n (mirror r) (mirror l)

def shape : NTree → NShape
  | .leaf => .tip
  | .node _ l r => .fork (shape l) (shape r)

def size : NTree → ℕ
  | .leaf => 0
  | .node _ l r => size l + size r + 1

def leaves : NTree → ℕ
  | .leaf => 1
  | .node _ l r => leaves l + leaves r

def height : NTree → ℕ
  | .leaf => 0
  | .node _ l r => Nat.max (height l) (height r) + 1

def sum : NTree → ℕ
  | .leaf => 0
  | .node n l r => n + (sum l + sum r)

def maxP : NTree → ℕ
  | .leaf => 0
  | .node n l r => Nat.max n (Nat.max (maxP l) (maxP r))

def countZeros : NTree → ℕ
  | .leaf => 0
  | .node n l r => (if n = 0 then 1 else 0) + (countZeros l + countZeros r)

def toList : NTree → List ℕ
  | .leaf => []
  | .node n l r => n :: (toList l ++ toList r)

def allZero : NTree → Bool
  | .leaf => true
  | .node n l r => n == 0 && allZero l && allZero r

def member (k : ℕ) : NTree → Bool
  | .leaf => false
  | .node n l r => n == k || member k l || member k r

end NTree

def fibN : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibN (n + 1) + fibN n

deriving instance DecidableEq for NShape

/-! ### Result events -/

/-- An event at the bootstrap region `R0`: tag `K` at `R0.π[i]`. -/
def ev (π : Path) (i : ℕ) (K : Con) : Event := (⟨⟨R 0, π⟩, i⟩, K)

/-- The paths `(Node,1)` and `(Cons,1)`. -/
def pN : Path := [⟨kNode, 1⟩]
def pC : Path := [⟨kCons, 1⟩]

/-! ### Names for listings -/

def names : Pretty.Names where
  tys := [(0, "Nat"), (1, "Tree"), (2, "List"), (3, "Bool"), (4, "Shape")]
  cons := [(0, "Z"), (1, "S"), (2, "Leaf"), (3, "Node"), (4, "Nil"), (5, "Cons"), (6, "F"), (7, "T"),
    (8, "Tip"), (9, "Fork")]
  vars := [(fCopyNat, "copyNat"), (fInc, "inc"), (fDouble, "double"), (fAdd, "add"), (fMax, "max"),
    (fMul, "mul"), (fFib, "fib"), (fEven, "even"), (fOdd, "odd"), (fEqNat, "eqNat"),
    (fCopyTree, "copyTree"), (fIncTree, "incTree"), (fDoubleTree, "doubleTree"),
    (fZeroTree, "zeroTree"), (fMirror, "mirror"), (fMirrorInc, "mirrorInc"), (fShape, "shape"),
    (fSize, "size"), (fLeaves, "leaves"), (fHeight, "height"), (fSumTree, "sumTree"),
    (fMaxTree, "maxTree"), (fCountZeros, "countZeros"), (fToList, "toList"),
    (fCopyList, "copyList"), (fAppend, "append"), (fMapSucc, "mapSucc"), (fLength, "length"),
    (fSumList, "sumList"), (fRev, "rev"), (fReverse, "reverse"), (fAllZero, "allZero"),
    (fMember, "member"), (fZipAdd, "zipAdd")]

/-- The bootstrap data of every example: `(R0, L0, τ)`. -/
def boot (τ : Ty) : Boot := ⟨R 0, A 0, τ⟩

end SoCal.Examples.Recursive

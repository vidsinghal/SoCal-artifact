/-
Compatibility evidence for the canonical example programs: the program data each example's
proofs used before the migration, copied verbatim from the hand-written modules, and the equality of
each with the data now generated from mechanization/examples/programs/. No proof depends on it. It
pins the pilot programs: after an intentional change to one of them, update or remove its entries here.
-/
import SoCal.Examples.Programs.L07
import SoCal.Examples.Programs.L12
import SoCal.Examples.Programs.I05

namespace SoCal.Examples.ProgramsCompat

open SoCal

namespace OldL07
def tP : Ty := ⟨0⟩
def tTree : Ty := ⟨1⟩
def kMkP : Con := ⟨0⟩
def kLeaf : Con := ⟨1⟩
def kNode : Con := ⟨2⟩
def rR : Region := ⟨0⟩
def aL : Atom := ⟨0⟩
def aL1 : Atom := ⟨1⟩
def aL2 : Atom := ⟨2⟩
def aL3 : Atom := ⟨3⟩
def aF1 : Atom := ⟨4⟩
def aF2 : Atom := ⟨5⟩
def aF3 : Atom := ⟨6⟩
def vp : Var := ⟨0⟩
def vl : Var := ⟨1⟩
def vr : Var := ⟨2⟩

/-- The field key `(Node, 1)`. -/
def kN1 : Key := ⟨kNode, 1⟩
def ρ0 : Pos := ⟨rR, []⟩
/-- `R.(Node,1)`. -/
def ρN1 : Pos := ρ0.child kN1
/-- `L^{R.(Node,1)}`. -/
def lN1 : Loc := ⟨aL, ρN1⟩

def decls : Decls := [⟨tP, [(kMkP, [])]⟩, ⟨tTree, [(kLeaf, []), (kNode, [tP, tTree, tTree])]⟩]

def main : Expr :=
  .letE vp ⟨tP, lN1⟩ (.datacon kMkP lN1 [])
    (.letloc ⟨aL1, ρ0⟩ (.advField ⟨aL, ρ0⟩ kNode 1 ⟨tP, ⟨aL, ρ0.child ⟨kNode, 1⟩⟩⟩)
      (.letloc ⟨aL2, ρ0⟩ (.advTags ⟨aL1, ρ0⟩ kNode)
        (.letE vl ⟨tTree, ⟨aL2, ρ0⟩⟩ (.datacon kLeaf ⟨aL2, ρ0⟩ [])
          (.letloc ⟨aL3, ρ0⟩ (.after ⟨tTree, ⟨aL2, ρ0⟩⟩)
            (.letE vr ⟨tTree, ⟨aL3, ρ0⟩⟩ (.datacon kLeaf ⟨aL3, ρ0⟩ [])
              (.datacon kNode ⟨aL, ρ0⟩ [.var vp, .var vl, .var vr]))))))

def P : Program := ⟨decls, [], main⟩

def b : Boot := ⟨rR, aL, tTree⟩
end OldL07

theorem L07_P : OldL07.P = SoCal.Examples.Legal.L07.P := rfl
theorem L07_b : OldL07.b = SoCal.Examples.Legal.L07.b := rfl
theorem L07_decls : OldL07.decls = SoCal.Examples.Legal.L07.decls := rfl
theorem L07_main : OldL07.main = SoCal.Examples.Legal.L07.main := rfl

namespace OldL12
def tNat : Ty := ⟨0⟩
def kZ : Con := ⟨0⟩
def kS : Con := ⟨1⟩

/-- `R`, the bootstrap region. -/
def rR : Region := ⟨0⟩
/-- `R0`, `copy`'s output region. -/
def rR0 : Region := ⟨1⟩
/-- `R1`, `copy`'s input region. -/
def rR1 : Region := ⟨2⟩
/-- `R2`, the main expression's `letregion`. -/
def rR2 : Region := ⟨3⟩

def aL : Atom := ⟨0⟩
def aL0 : Atom := ⟨1⟩
def aL1 : Atom := ⟨2⟩
def aL2 : Atom := ⟨3⟩
def aL3 : Atom := ⟨4⟩
def aL5 : Atom := ⟨5⟩
def aL6 : Atom := ⟨6⟩

/-- `copy`, the function name. -/
def vcopy : Var := ⟨0⟩
def vx : Var := ⟨1⟩
def vy : Var := ⟨2⟩
def vz : Var := ⟨3⟩
def vw : Var := ⟨4⟩
def vm : Var := ⟨5⟩

def decls : Decls := [⟨tNat, [(kZ, []), (kS, [tNat])]⟩]

/-- `∀ L1^R1, L0^R0. Nat@L1^R1 → Nat@L0^R0`. -/
def scheme : Scheme :=
  ⟨[(aL1, rR1), (aL0, rR0)], [⟨tNat, Loc.root aL1 rR1⟩], ⟨tNat, Loc.root aL0 rR0⟩⟩

/-- The `S` clause's body. -/
def bodyS : Expr :=
  .letloc (Loc.root aL3 rR0) (.advTags (Loc.root aL0 rR0) kS)
    (.letE vz ⟨tNat, Loc.root aL3 rR0⟩ (.app vcopy [Loc.root aL2 rR1, Loc.root aL3 rR0] [.var vy])
      (.datacon kS (Loc.root aL0 rR0) [.var vz]))

def pats : List Pat :=
  [.mk kZ [] (.datacon kZ (Loc.root aL0 rR0) []),
   .mk kS [(vy, ⟨tNat, Loc.root aL2 rR1⟩)] bodyS]

def body : Expr := .case (.var vx) pats

def fdCopy : FunDecl := ⟨vcopy, scheme, [vx], body⟩

def main : Expr :=
  .letregion rR2 tNat
    (.letloc (Loc.root aL5 rR2) (.start rR2 tNat)
      (.letloc (Loc.root aL6 rR2) (.advTags (Loc.root aL5 rR2) kS)
        (.letE vw ⟨tNat, Loc.root aL6 rR2⟩ (.datacon kZ (Loc.root aL6 rR2) [])
          (.letE vm ⟨tNat, Loc.root aL5 rR2⟩ (.datacon kS (Loc.root aL5 rR2) [.var vw])
            (.app vcopy [Loc.root aL5 rR2, Loc.root aL rR] [.var vm])))))

def P : Program := ⟨decls, [fdCopy], main⟩

def b : Boot := ⟨rR, aL, tNat⟩
end OldL12

theorem L12_P : OldL12.P = SoCal.Examples.Legal.L12.P := rfl
theorem L12_b : OldL12.b = SoCal.Examples.Legal.L12.b := rfl
theorem L12_fdCopy : OldL12.fdCopy = SoCal.Examples.Legal.L12.fdCopy := rfl
theorem L12_main : OldL12.main = SoCal.Examples.Legal.L12.main := rfl

namespace OldI05
def rR : Region := ⟨0⟩
def aL : Atom := ⟨0⟩
def aL1 : Atom := ⟨1⟩
def tP : Ty := ⟨0⟩
def tTree : Ty := ⟨1⟩
def kMkP : Con := ⟨0⟩
def kLeaf : Con := ⟨1⟩
def kNode : Con := ⟨2⟩
def aL2 : Atom := ⟨2⟩
def aL3 : Atom := ⟨3⟩
def vp : Var := ⟨0⟩
def vl : Var := ⟨1⟩
def vr : Var := ⟨2⟩
def ρ0 : Pos := ⟨rR, []⟩
/-- `L^{R.(Node,1)}`. -/
def lN1 : Loc := ⟨aL, ρ0.child ⟨kNode, 1⟩⟩

def declsTree : Decls :=
  [⟨tP, [(kMkP, [])]⟩, ⟨tTree, [(kLeaf, []), (kNode, [tP, tTree, tTree])]⟩]

def mainTree : Expr :=
  .letE vp ⟨tP, lN1⟩ (.datacon kMkP lN1 [])
    (.letloc ⟨aL1, ρ0⟩ (.advField ⟨aL, ρ0⟩ kNode 1 ⟨tP, ⟨aL, ρ0.child ⟨kNode, 1⟩⟩⟩)
      (.letloc ⟨aL2, ρ0⟩ (.advTags ⟨aL1, ρ0⟩ kNode)
        (.letloc ⟨aL3, ρ0⟩ (.after ⟨tTree, ⟨aL2, ρ0⟩⟩)
          (.letE vl ⟨tTree, ⟨aL2, ρ0⟩⟩ (.datacon kLeaf ⟨aL2, ρ0⟩ [])
            (.letE vr ⟨tTree, ⟨aL3, ρ0⟩⟩ (.datacon kLeaf ⟨aL3, ρ0⟩ [])
              (.datacon kNode ⟨aL, ρ0⟩ [.var vp, .var vl, .var vr]))))))

def PTree : Program := ⟨declsTree, [], mainTree⟩

def bTree : Boot := ⟨rR, aL, tTree⟩
end OldI05

theorem I05_PTree : OldI05.PTree = SoCal.Examples.Illegal.I05.PTree := rfl
theorem I05_bTree : OldI05.bTree = SoCal.Examples.Illegal.I05.bTree := rfl

end SoCal.Examples.ProgramsCompat

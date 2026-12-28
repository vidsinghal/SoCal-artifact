/-
Build-time tests of the checkers of `SoCal.Examples.Exec` against the example
collection, whose classifications are proved by hand-written Lean proofs. They are compiled tests (`#guard`), not proofs, and no theorem depends on them:
- the typing checker accepts every legal example L01–L26;
- it rejects the illegal examples of the typing kinds, I01–I19, I25 and I26;
- the interpreter reaches a value in the number of steps each legal example's own `run`
  establishes.
-/
import SoCal.Examples.Recursive.Lib
import SoCal.Examples.Region.All
import SoCal.Examples.Legal.L01_Unit
import SoCal.Examples.Legal.L02_NatSZ
import SoCal.Examples.Legal.L03_NatCase
import SoCal.Examples.Legal.L04_NatCall
import SoCal.Examples.Legal.L05_BoxField
import SoCal.Examples.Legal.L06_PairFields
import SoCal.Examples.Legal.L07_TreeNode
import SoCal.Examples.Legal.L08_LetRegion
import SoCal.Examples.Legal.L09_CallCase
import SoCal.Examples.Legal.L10_AliasArgs
import SoCal.Examples.Legal.L11_ParamResultRegion
import SoCal.Examples.Legal.L12_CopyNat
import SoCal.Examples.Legal.L13_Shadow
import SoCal.Examples.Legal.L14_TreeCase
import SoCal.Examples.Legal.L15_ListCons
import SoCal.Examples.Legal.L16_TwoCalls
import SoCal.Examples.Legal.L17_TempRegion
import SoCal.Examples.Illegal.I01_DoubleWrite
import SoCal.Examples.Illegal.I02_Arity
import SoCal.Examples.Illegal.I03_WrongDatatype
import SoCal.Examples.Illegal.I04_UnboundVar
import SoCal.Examples.Illegal.I05_AfterUnwritten
import SoCal.Examples.Illegal.I06_NonExhaustive
import SoCal.Examples.Illegal.I07_DuplicateClause
import SoCal.Examples.Illegal.I08_EmptyCase
import SoCal.Examples.Illegal.I09_BranchMismatch
import SoCal.Examples.Illegal.I10_BranchBinderResult
import SoCal.Examples.Illegal.I11_LetRegionTypeMismatch
import SoCal.Examples.Illegal.I12_LetRegionEscape
import SoCal.Examples.Illegal.I13_FieldBeforeWrite
import SoCal.Examples.Illegal.I14_SkippedFieldChain
import SoCal.Examples.Illegal.I15_CallArgType
import SoCal.Examples.Illegal.I16_CallArity
import SoCal.Examples.Illegal.I17_CallOutputWritten
import SoCal.Examples.Illegal.I18_CallInconsistentRegions
import SoCal.Examples.Illegal.I19_FunBodyIllTyped
import SoCal.Examples.Illegal.I25_DupFunctionName
import SoCal.Examples.Illegal.I26_SourceLocval

namespace SoCal.Examples.Recursive.Validation

open SoCal SoCal.Exec

#guard typableB 3 SoCal.Examples.Legal.L01.P SoCal.Examples.Legal.L01.b
#guard typableB 3 SoCal.Examples.Legal.L02.P SoCal.Examples.Legal.L02.b
#guard typableB 3 SoCal.Examples.Legal.L03.P SoCal.Examples.Legal.L03.b
#guard typableB 3 SoCal.Examples.Legal.L04.P SoCal.Examples.Legal.L04.b
#guard typableB 3 SoCal.Examples.Legal.L05.P SoCal.Examples.Legal.L05.b
#guard typableB 3 SoCal.Examples.Legal.L06.P SoCal.Examples.Legal.L06.b
#guard typableB 3 SoCal.Examples.Legal.L07.P SoCal.Examples.Legal.L07.b
#guard typableB 3 SoCal.Examples.Legal.L08.P SoCal.Examples.Legal.L08.b
#guard typableB 3 SoCal.Examples.Legal.L09.P SoCal.Examples.Legal.L09.b
#guard typableB 3 SoCal.Examples.Legal.L10.P SoCal.Examples.Legal.L10.b
#guard typableB 3 SoCal.Examples.Legal.L11.P SoCal.Examples.Legal.L11.b
#guard typableB 3 SoCal.Examples.Legal.L12.P SoCal.Examples.Legal.L12.b
#guard typableB 3 SoCal.Examples.Legal.L13.P SoCal.Examples.Legal.L13.b
#guard typableB 3 SoCal.Examples.Legal.L14.P SoCal.Examples.Legal.L14.b
#guard typableB 3 SoCal.Examples.Legal.L15.P SoCal.Examples.Legal.L15.b
#guard typableB 3 SoCal.Examples.Legal.L16.P SoCal.Examples.Legal.L16.b
#guard typableB 3 SoCal.Examples.Legal.L17.P SoCal.Examples.Legal.L17.b
#guard typableB 3 SoCal.Examples.Legal.L18.P SoCal.Examples.Legal.L18.b
#guard typableB 3 SoCal.Examples.Legal.L19.P SoCal.Examples.Legal.L19.b
#guard typableB 3 SoCal.Examples.Legal.L20.P SoCal.Examples.Legal.L20.b
#guard typableB 3 SoCal.Examples.Legal.L21.P SoCal.Examples.Legal.L21.b
#guard typableB 3 SoCal.Examples.Legal.L22.P SoCal.Examples.Legal.L21.b
#guard typableB 3 SoCal.Examples.Legal.L23.P SoCal.Examples.Legal.L23.b
#guard typableB 3 SoCal.Examples.Legal.L24.P SoCal.Examples.Legal.L24.b
#guard typableB 3 SoCal.Examples.Legal.L25.P SoCal.Examples.Legal.L25.b
#guard typableB 3 SoCal.Examples.Legal.L26.P SoCal.Examples.Legal.L26.b

#guard !typableB 3 SoCal.Examples.Illegal.I01.P SoCal.Examples.Illegal.I01.b
#guard !typableB 3 SoCal.Examples.Illegal.I02.P SoCal.Examples.Illegal.I02.b
#guard !typableB 3 SoCal.Examples.Illegal.I03.P SoCal.Examples.Illegal.I03.b
#guard !typableB 3 SoCal.Examples.Illegal.I04.P SoCal.Examples.Illegal.I04.b
#guard !typableB 3 SoCal.Examples.Illegal.I05.P SoCal.Examples.Illegal.I05.b
#guard !typableB 3 SoCal.Examples.Illegal.I06.P SoCal.Examples.Illegal.I06.b
#guard !typableB 3 SoCal.Examples.Illegal.I07.P SoCal.Examples.Illegal.I07.b
#guard !typableB 3 SoCal.Examples.Illegal.I08.P SoCal.Examples.Illegal.I08.b
#guard !typableB 3 SoCal.Examples.Illegal.I09.P SoCal.Examples.Illegal.I09.b
#guard !typableB 3 SoCal.Examples.Illegal.I10.P SoCal.Examples.Illegal.I10.b
#guard !typableB 3 SoCal.Examples.Illegal.I11.P SoCal.Examples.Illegal.I11.b
#guard !typableB 3 SoCal.Examples.Illegal.I12.P SoCal.Examples.Illegal.I12.b
#guard !typableB 3 SoCal.Examples.Illegal.I13.P SoCal.Examples.Illegal.I13.b
#guard !typableB 3 SoCal.Examples.Illegal.I14.P SoCal.Examples.Illegal.I14.b
#guard !typableB 3 SoCal.Examples.Illegal.I15.P SoCal.Examples.Illegal.I15.b
#guard !typableB 3 SoCal.Examples.Illegal.I16.P SoCal.Examples.Illegal.I16.b
#guard !typableB 3 SoCal.Examples.Illegal.I17.P SoCal.Examples.Illegal.I17.b
#guard !typableB 3 SoCal.Examples.Illegal.I18.P SoCal.Examples.Illegal.I18.b
#guard !typableB 3 SoCal.Examples.Illegal.I19.P SoCal.Examples.Illegal.I19.b
#guard !typableB 3 SoCal.Examples.Illegal.I25.P SoCal.Examples.Illegal.I25.b
#guard !typableB 3 SoCal.Examples.Illegal.I26.P SoCal.Examples.Illegal.I26.b

#guard stepsToValue SoCal.Examples.Legal.L01.P.decls SoCal.Examples.Legal.L01.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L01.P SoCal.Examples.Legal.L01.b 4) == some 1
#guard stepsToValue SoCal.Examples.Legal.L02.P.decls SoCal.Examples.Legal.L02.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L02.P SoCal.Examples.Legal.L02.b 4) == some 4
#guard stepsToValue SoCal.Examples.Legal.L03.P.decls SoCal.Examples.Legal.L03.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L03.P SoCal.Examples.Legal.L03.b 4) == some 6
#guard stepsToValue SoCal.Examples.Legal.L04.P.decls SoCal.Examples.Legal.L04.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L04.P SoCal.Examples.Legal.L04.b 4) == some 5
#guard stepsToValue SoCal.Examples.Legal.L05.P.decls SoCal.Examples.Legal.L05.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L05.P SoCal.Examples.Legal.L05.b 4) == some 4
#guard stepsToValue SoCal.Examples.Legal.L06.P.decls SoCal.Examples.Legal.L06.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L06.P SoCal.Examples.Legal.L06.b 4) == some 7
#guard stepsToValue SoCal.Examples.Legal.L07.P.decls SoCal.Examples.Legal.L07.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L07.P SoCal.Examples.Legal.L07.b 4) == some 10
#guard stepsToValue SoCal.Examples.Legal.L08.P.decls SoCal.Examples.Legal.L08.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L08.P SoCal.Examples.Legal.L08.b 4) == some 5
#guard stepsToValue SoCal.Examples.Legal.L09.P.decls SoCal.Examples.Legal.L09.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L09.P SoCal.Examples.Legal.L09.b 4) == some 7
#guard stepsToValue SoCal.Examples.Legal.L10.P.decls SoCal.Examples.Legal.L10.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L10.P SoCal.Examples.Legal.L10.b 4) == some 7
#guard stepsToValue SoCal.Examples.Legal.L11.P.decls SoCal.Examples.Legal.L11.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L11.P SoCal.Examples.Legal.L11.b 4) == some 10
#guard stepsToValue SoCal.Examples.Legal.L12.P.decls SoCal.Examples.Legal.L12.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L12.P SoCal.Examples.Legal.L12.b 4) == some 15
#guard stepsToValue SoCal.Examples.Legal.L13.P.decls SoCal.Examples.Legal.L13.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L13.P SoCal.Examples.Legal.L13.b 4) == some 5
#guard stepsToValue SoCal.Examples.Legal.L14.P.decls SoCal.Examples.Legal.L14.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L14.P SoCal.Examples.Legal.L14.b 4) == some 15
#guard stepsToValue SoCal.Examples.Legal.L15.P.decls SoCal.Examples.Legal.L15.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L15.P SoCal.Examples.Legal.L15.b 4) == some 7
#guard stepsToValue SoCal.Examples.Legal.L16.P.decls SoCal.Examples.Legal.L16.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L16.P SoCal.Examples.Legal.L16.b 4) == some 13
#guard stepsToValue SoCal.Examples.Legal.L17.P.decls SoCal.Examples.Legal.L17.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L17.P SoCal.Examples.Legal.L17.b 4) == some 5
#guard stepsToValue SoCal.Examples.Legal.L18.P.decls SoCal.Examples.Legal.L18.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L18.P SoCal.Examples.Legal.L18.b 4) == some 10
#guard stepsToValue SoCal.Examples.Legal.L19.P.decls SoCal.Examples.Legal.L19.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L19.P SoCal.Examples.Legal.L19.b 4) == some 10
#guard stepsToValue SoCal.Examples.Legal.L20.P.decls SoCal.Examples.Legal.L20.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L20.P SoCal.Examples.Legal.L20.b 4) == some 10
#guard stepsToValue SoCal.Examples.Legal.L21.P.decls SoCal.Examples.Legal.L21.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L21.P SoCal.Examples.Legal.L21.b 4) == some 6
#guard stepsToValue SoCal.Examples.Legal.L22.P.decls SoCal.Examples.Legal.L22.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L22.P SoCal.Examples.Legal.L21.b 4) == some 15
#guard stepsToValue SoCal.Examples.Legal.L23.P.decls SoCal.Examples.Legal.L23.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L23.P SoCal.Examples.Legal.L23.b 4) == some 23
#guard stepsToValue SoCal.Examples.Legal.L24.P.decls SoCal.Examples.Legal.L24.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L24.P SoCal.Examples.Legal.L24.b 4) == some 9
#guard stepsToValue SoCal.Examples.Legal.L25.P.decls SoCal.Examples.Legal.L25.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L25.P SoCal.Examples.Legal.L25.b 4) == some 9
#guard stepsToValue SoCal.Examples.Legal.L26.P.decls SoCal.Examples.Legal.L26.P.funs 1000 4 1000 0 (cfg0 SoCal.Examples.Legal.L26.P SoCal.Examples.Legal.L26.b 4) == some 8

end SoCal.Examples.Recursive.Validation

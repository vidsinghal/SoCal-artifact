/-
The region-allocation examples:
legal programs L18–L26 and illegal programs I34–I40, against the
region-allocation typing judgment.
-/
import SoCal.Admission
import SoCal.Examples.Region.Common
import SoCal.Examples.Region.LegacyRejection
import SoCal.Examples.Region.L18_CaseBranchRegion
import SoCal.Examples.Region.L19_BranchRegionsDiffer
import SoCal.Examples.Region.L20_BranchRegionTypes
import SoCal.Examples.Region.L21_FunLocalRegion
import SoCal.Examples.Region.L22_RepeatedCalls
import SoCal.Examples.Region.L23_RecursiveLocal
import SoCal.Examples.Region.L24_NestedScopes
import SoCal.Examples.Region.L25_CallerRegionAfterLocal
import SoCal.Examples.Region.L26_FactoredTempRegion
import SoCal.Examples.Region.I34_RegionEscape
import SoCal.Examples.Region.I35_OutOfScopeUse
import SoCal.Examples.Region.I36_ScopeDoubleWrite
import SoCal.Examples.Region.I37_LocalPending
import SoCal.Examples.Region.I38_NonRootRetained
import SoCal.Examples.Region.I39_LocalNameInContinuation
import SoCal.Examples.Region.I40_HneOnly

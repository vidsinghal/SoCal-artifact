(** * The whole Rocq development

    Imports every module of [SoCal], so that one [Require] reaches all of
    them: the assumption report ([Check/Assumptions.v], [tools/rocq-check.py])
    and the independent kernel re-check ([rocqchk]) start here, and
    [tools/rocq-check.py sources] fails if a module under [SoCal/] is not
    reached from this file. *)

From SoCal Require Export Base Regions Cursors Results.Cursor Layout Results.Layout
  Store Results.Store Traversal Results.Traversal Syntax Results.Syntax Envs Results.Envs
  Resolve Results.Resolve StoreView Names Results.Names Deriv Results.Deriv Decide FinEnvs Results.FinEnvs
  Chains Results.Chains Typing Results.Typing Results.AllocDomain Flow Results.Flow Traces Results.Traces
  Effects Results.Effects Rename Results.Rename Subst Results.Subst CASubst Results.CASubst Prepare Results.Prepare
  Dynamic Results.Dynamic Admission Results.Admission
  Coherent Results.Coherent Results.Adequacy Results.InitPrereq
  Alloc Results.Alloc Results.AllocInit StoreWF Results.StoreWF Results.InitCfg
  Results.VWFMeta Rank Results.CrealWF Results.CfgClause
  Results.Inversion Results.Descent StepReady Results.StepReady Results.Progress
  AtomMap Results.OutputAtoms Results.AtomMap Results.AtomEquiv Results.RenameAtom Results.TraceRename
  KeyImage Results.KeyImage RegionMap Results.RegionMap Results.RegionEquiv Results.SubstReg Results.TraceRegion
  Results.SourceOcc Results.MustAgreeRename ValSubst Results.ValSubst Results.SubstVal OpSubst Results.OpSubst
  Results.SubstBridge Results.Nursery Results.CaseAtoms Results.RegionSupport Results.FreshenInv Results.FreshenVar
  Results.SubstFresh Results.RegionSupportJ LocAction Results.LocAction Results.SubstLoc
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar
  Results.PendingOut Results.FunBodyFresh Results.SigmaCarry Results.ResultRoot Results.StartBound Results.CallStage
  Results.SimSubst Results.ArgStage Results.Weaken Results.Reconstruct Results.Census Results.DAppCensus
  Results.ClaimFlow Results.CEnv Results.CallDisjoint Results.DAppDisjoint
  Results.TraceMap Results.TraceDom Results.TraceFreshen Results.TraceSubstLoc Results.TraceRelocate Results.TraceChain
  Results.DAppCfg Results.TransportDefs Results.Transport
  Results.PendingCensus Results.WritesIn Results.CallTransport Results.DAppTransport
  CallOutput Results.CallSafety Results.FrontWitness
  Results.ChainDense Results.BinderScope Results.RootAtom Results.ClaimDescends Results.ClaimAscent
  Results.NurseryClear Results.EntryFollows Results.ChainForward Results.LivePrefix Results.ClaimDescendsFull
  Results.ClaimBelow Results.ClaimBelowCfg
  Results.ReadAddress Results.DeepExtent Results.MaxStamp Results.PartAShapes
  Results.PartA Results.ApSetup Results.ApInvariant Results.DAppInvariant
  Results.ScopeTransport Results.ReductScope Results.ReductSingly Results.ReductAdequacy Results.DAppReduct
  Package Results.UnkeyedPending Results.DAppPackage Results.Restriction Results.InertRestore Results.Rooted
  Results.InertWeaken Results.ApRooted Results.PreservationAP
  Results.TsFacts Results.PendingPaths Results.PreservationLV Results.WorldWeaken
  Results.AllocPosCone Results.EnvInConfig Results.ClaimRemoval Results.StrengthenRegion Results.StrengthenMasks
  Results.LRCensus Results.LRBridge Results.PreservationLR Results.MapFresh Results.StoreStart Results.LSBridge
  Results.PreservationLS Results.PackageFocus Results.PackageFocusCases
  Results.ChainWalk Results.ConstructorClaimBelow
  Results.FamilyFrontier Results.AdvanceClaimBelow Results.LTBridge Results.StoreTags Results.PreservationLT
  Results.LFBridge Results.StoreField Results.PreservationLF
  Results.NurseryExit Results.StraddleBack Results.AfterConfined Results.NurseryExitBranch Results.Stranded Results.StrandedChain Results.FutureClaimBranch
  Results.LABridge Results.StoreAfter Results.PreservationLA
  Results.CABridge Results.StoreCase Results.NameCensus Results.CaseReduct Results.PreservationCA
  Results.DCStep Results.WriteOnceDatacon Results.CoverDatacon
  Results.CtorAdvanceRead Results.ReadySurvivor Results.ReadyNursery
  Results.ParentNodeClear Results.RootClear Results.ConstructorFrontierClear
  Results.CtorOutPending Results.ReadySurvivorFamily Results.CtorOutEntry Results.CtorOutConsumable
  Results.ConstructorRestores Results.AncestryBound Results.AncestorClear Results.DCRoot
  Results.DCWhere Results.DCAlloc Results.DCStoreWF1 Results.DCNodeOrder Results.DCMemberFront
  Results.DCCursorCut Results.DCStoreWF Results.PreservationDC Results.LERemoval Results.LEScope
  Results.WorldWeakenTraces Results.LECarry Results.LEKeyRestrict Results.LEWeaken Results.StepMeta
  Results.LELinked Results.CallOutputStable Results.LEValueAscent
  Results.LEValueSite Results.LEValueRoot Results.LEValue Results.ReductNames Results.LERestore Results.LEReconcile
  Results.ConeBlock Results.CallCone Results.LEInterface Results.LERestoreWF Results.LERebuild
  Results.LEOuterStatic Results.LEOuterSingly Results.LEOuterAenv Results.LEOuter
  Results.PairConditions Results.CoreHole Results.PreservationCore Results.CfgPreservation Results.TypeSafety Results.SemanticsReadings Results.FirstMatchOps Results.FirstMatchSteps Results.AllocPosStep Results.NurseryWriteGeometry Results.EntryProvenance Results.CallOrder Results.LetlocRename Results.SubstValTree Results.ClauseCompleteStable Results.LogView Results.UnstartedEmpty Results.WriteOnceStep Results.BodyLocalRegions Results.BodyAfter Results.ReadWantsNursery Results.Straddle Results.WorldAdequacy Perm Results.PermLaws Results.PermTyping Results.PermStore Results.PermStoreWF Results.PermCfg Results.PermOps Results.PermStep Results.PermSafety
  Avoids Results.Avoids Relocation Results.Relocation LocSubstEnv Results.LocSubstEnv
  TraversalDecide Results.TraversalDecide Results.ClauseDistinct.
From SoCal Require Examples.Foundations Examples.Layout Examples.Traversal Examples.Syntax
  Examples.Envs Examples.Deriv Examples.FinEnvs Examples.TypingLib Examples.Typing
  Examples.TypingMore Examples.TypingReject Examples.TypingCycle Examples.Flow Examples.Traces
  Examples.TraceCycle Examples.TraceCase Examples.TraceEffects Examples.Subst Examples.CASubst
  Examples.Dynamic Examples.Admission Examples.Coherent Examples.Alloc Examples.StoreWF
  Examples.VWFMeta Examples.CrealWF Examples.Descent Examples.Progress Examples.RenameAtom Examples.SubstReg Examples.SubstVal Examples.OpSubst
  Examples.Nursery Examples.OpSubstCase Examples.SubstFresh Examples.SubstLoc Examples.CallSplit
  Examples.Relocate Examples.SigmaPar Examples.PendingOut Examples.CallStage Examples.ResultRoot Examples.SimSubst Examples.ArgStage Examples.Weaken
  Examples.Census Examples.CensusRegion Examples.ClaimFlow Examples.ClaimMask Examples.CallDisjoint
  Examples.TraceMap Examples.TraceChain Examples.DAppCfg Examples.Transport
  Examples.CallTransport Examples.CallTransportStep Examples.CallTransportLocal
  Examples.CallSafety Examples.FrontWitness Examples.RootAtom Examples.ClaimDescends Examples.EntryFollows Examples.LivePrefix Examples.ClaimBelow Examples.MaxStamp Examples.ClaimBelowWrapper Examples.PartA Examples.ApInvariant Examples.DAppReduct Examples.ReductScope Examples.DAppPackage Examples.Rooted Examples.PreservationAP Examples.PreservationLV Examples.WorldWeaken Examples.SupportLR Examples.PreservationLR Examples.PreservationLS Examples.PackageFocus Examples.ChainWalk Examples.ConstructorClaimBelow Examples.AdvanceClaimBelow Examples.PreservationLT Examples.PreservationLF Examples.FutureClaim Examples.PreservationLA Examples.PreservationCA Examples.CoverDatacon Examples.NameCensus Examples.Readiness Examples.FrontierClear Examples.ConstructorRestores Examples.DCRoot Examples.DCStoreWF1 Examples.DCStoreWF Examples.PreservationDC Examples.LERemoval Examples.LECarry Examples.StepMeta Examples.CallOutputStable Examples.LEValue Examples.LEReconcile Examples.LERebuild Examples.LEOuter Examples.PreservationCore Examples.CfgPreservation Examples.TypeSafety Examples.SemanticsReadings Examples.FirstMatch Examples.AllocPosStep Examples.EntryProvenance Examples.LetlocRename Examples.LogView Examples.WriteOnceStep Examples.UnstartedEmpty Examples.BodyLocalRegions Examples.BodyAfter Examples.ReadWantsNursery Examples.Straddle Examples.WorldAdequacy Examples.Perm Examples.PermCfg Examples.PermStep Examples.ProgRun Examples.ProgramsCompat Examples.ClaimShapes Examples.TreeNode Examples.AfterUnwritten Examples.Copy Examples.Programs.Claims Examples.PermCopy Examples.Avoids Examples.Relocation Examples.LocSubstEnv Examples.TraversalDecide Examples.RawContract Examples.RawCase Index.

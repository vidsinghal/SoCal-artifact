(** * lem:write-once: examples

    Labels. "complete application": [Results.WriteOnceStep.lem_write_once]
    (or [write_once_store_iff]) applied with every hypothesis discharged at
    an actual valid derivation, an actual store and location map carrying
    all fourteen [StoreWF] clauses at the derivation's root input, the
    write log, [MWF] and [⊢data], and an actual [Step] built from an actual
    [BasicStep] under a nonempty evaluation context, the conclusion read
    off. Nothing about the post-state is supplied.

    States (none rebuilt).
    - [tBz] ([Examples.ClaimDescends]) at [St4], [M4], [storewf4]
      ([Examples.ClaimBelowWrapper]): [let z = Leaf Lc3^ρB in eBw]; the step
      is [Examples.DCRoot.exdr_step], D-DataConstructor under
      [E = let z = □ in eBw].
    - [exls_troot] ([Examples.PreservationLS]) at [exlv_S], [exls_M],
      [exls_swf]: [let z = (letloc L_T^{R_T} = start R_T Tree in …) in k₃];
      the step is [exls_step], D-LetLoc-Start under
      [E₃ = let z = □ in k₃].

    - [exwo_ctor] (complete application, case B, constructor under a
      nonempty context): A fails ([S'' = St4 · (ρB[2], Leaf)] is one event
      longer); B's context is [let z = □ in eBw], its address [[0]] in
      [tBz], its redex [Leaf Lc3^ρB], the root index 2 of the unique
      [M4(Lc3^ρB) = ⟨2⟩(⟨1⟩)], [ρB[2] ∉ addrs St4], the node at [[0]] is
      [tBleaf], a T-DataConstructor instance whose input [N] is the root's
      [NB0] and contains [Lc3^ρB], and whose own output [N] does not.
    - [exwo_map] (complete application, case A, map-growing step): the
      store is unchanged while [M] gains the key [L_f^{R_T}], allocating
      [R_T.ε], which [exls_M] did not allocate; the same store is a write
      log at the grown map (lem:logview item 5), and B is excluded.
    - [exwo_iff] (complete application of [write_once_store_iff] on the
      map step; on the constructor step, its decomposition with
      [step_store_basic] and the length change): each step's own redex is,
      or is not, a constructor application. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Decide Store Results.Store Syntax
  Results.Syntax Names Envs Results.Envs Resolve Results.Resolve StoreView Traversal Deriv Results.Deriv Chains
  Typing Results.Typing Alloc Results.Alloc StoreWF Dynamic Results.Dynamic Results.Descent Results.LogView
  Results.AllocPosStep Results.WriteOnceStep
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.DCRoot
  Examples.PreservationLV Examples.PreservationLS.

(** ** Case B: D-DataConstructor under [let z = □ in eBw] *)

Lemma exwo_step : Step DD [] (MkCfg Θh St4 M4 (fill exdr_E exdr_eL)) (MkCfg Θh S4'' M4 (fill exdr_E (EVal (VLoc lc3)))).
Proof. exact (D_Ctx DD [] _ _ _ _ _ _ _ _ _ exdr_step). Qed.

Lemma exwo_concl : tconcl tBz = JExp (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr) (MkAlCtx AB0 NB0 UB0) (fill exdr_E exdr_eL) tBx ΩBe).
Proof. reflexivity. Qed.

(** The only context putting a constructor application in [eBz]. *)
Lemma exwo_ctx E K l vs : fill E (EData K l vs) = fill exdr_E exdr_eL → E = exdr_E ∧ K = Leaf ∧ l = lc3 ∧ vs = [].
Proof.
  destruct E as [|x t E e2]; simpl; [discriminate|]. intros [= -> -> HE ->].
  destruct E; simpl in HE; [|discriminate]. injection HE as -> -> ->. done.
Qed.

Example exwo_ctor :
  S4'' ≠ St4 ∧
  ∃ k τs Ls Ls' ks Ω0 τ0 Ω0',
    WriteOnceB (DD := DD) (FD := []) tBz Θh (MkTyCtx ∅ ΣB0 CBr) (MkAlCtx AB0 NB0 UB0) St4 M4 (fill exdr_E exdr_eL)
      Θh S4'' M4 (fill exdr_E (EVal (VLoc lc3))) ∧
    ctx_addr exdr_E = [0] ∧ subtree_at tBz [0] = Some k ∧ k = tBleaf ∧
    k = RNode (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr) Ω0 exdr_eL τ0 Ω0'))) ks ∧
    ac_N Ω0 = NB0 ∧ lc3 ∈ ac_N Ω0 ∧ lc3 ∉ ac_N Ω0' ∧
    S4'' = snoc St4 (MkAddr ρB 2) Leaf ∧ MkAddr ρB 2 ∉ addrs St4 ∧
    (∀ c, MRes DD Θh M4 lc3 c → c = CMk 2 CF4).
Proof.
  destruct (lem_write_once (DD := DD) (FD := []) tBz Θh ∅ ΣB0 CBr AB0 NB0 UB0 _ tBx ΩBe St4 M4 Θh S4'' M4 _
    DD_wf wlog4 M4_wf valid_tBz exwo_concl storewf4 exwo_step) as [[HA|HB] _].
  { exfalso. apply (f_equal length) in HA. unfold S4'', snoc in HA. rewrite length_app in HA. simpl in HA. lia. }
  assert (Hne : S4'' ≠ St4).
  { intros HA. apply (f_equal length) in HA. unfold S4'', snoc in HA. rewrite length_app in HA. simpl in HA. lia. }
  split; [exact Hne|].
  pose proof HB as (E & K & l & vs & i & CF & k & τs & Ls & Ls' & ks & Ω0 & τ0 & Ω0' & He & He'' & Hb & _ & _ & Hres &
    Hu & HS & Hfr & Hk & _ & _ & Hkeq & _ & HΩ & HlN & HlN').
  destruct (exwo_ctx E K l vs (eq_sym He)) as (-> & -> & -> & ->).
  pose proof (Hu _ M4_res_lc3) as Hi. change (cTree 2 1) with (CMk 2 CF4) in Hi. injection Hi as <- <-.
  exists k, τs, Ls, Ls', ks, Ω0, τ0, Ω0'.
  assert (Hk0 : subtree_at tBz [0] = Some tBleaf) by reflexivity.
  change (ctx_addr exdr_E) with [0] in Hk. rewrite Hk0 in Hk. injection Hk as <-.
  split_and!; try done. destruct HΩ as (_ & HN & _). exact HN.
Qed.

(** ** Case A: D-LetLoc-Start under [E₃], the map grows *)

Lemma exwo_step_ls :
  Step DD [] (MkCfg exls_Θ exlv_S exls_M (fill exlv_E3 exls_e)) (MkCfg exls_Θ exlv_S exls_M' (fill exlv_E3 exls_r)).
Proof. exact (D_Ctx DD [] _ _ _ _ _ _ _ _ _ exls_step). Qed.

Lemma exwo_concl_ls : tconcl exls_troot =
  JExp (MkEJ exls_Θ (MkTyCtx ∅ exlv_Σ exls_C) (MkAlCtx exls_A exls_N exlv_U) (fill exlv_E3 exls_e) tT exls_Ωd).
Proof. reflexivity. Qed.

Lemma exwo_alloc_RT : AllocPos DD exls_Θ exls_M' (MkPos RT []).
Proof. exists LF, (cTree 0 0). apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.

Lemma exwo_not_alloc_RT : ¬ AllocPos DD exls_Θ exls_M (MkPos RT []).
Proof.
  intros (Lx & c & π0 & π1 & τR & τ0 & c0 & HM & _). unfold exls_M, exlv_M in HM. simpl in HM.
  apply lookup_insert_Some in HM as [[HM _]|[_ HM]]; [by injection HM|].
  apply lookup_singleton_Some in HM as [HM _]. by injection HM.
Qed.

Lemma exwo_incl ρ : AllocPos DD exls_Θ exls_M ρ → AllocPos DD exls_Θ exls_M' ρ.
Proof.
  intros (Lx & c & Hc). exists Lx, c. apply MRes_extend; [|done].
  intros l c' Hl. unfold exls_M, exlv_M in Hl.
  apply lookup_insert_Some in Hl as [[<- _]|[_ Hl]]; [by intros [=]|].
  apply lookup_singleton_Some in Hl as [<- _]. by intros [=].
Qed.

Example exwo_map :
  exls_M' ≠ exls_M ∧ exls_M !! lF = None ∧ exls_M' !! lF = Some (cTree 0 0) ∧
  AllocPos DD exls_Θ exls_M' (MkPos RT []) ∧ ¬ AllocPos DD exls_Θ exls_M (MkPos RT []) ∧
  WLog (AllocPos DD exls_Θ exls_M') exlv_S ∧
  ¬ WriteOnceB (DD := DD) (FD := []) exls_troot exls_Θ (MkTyCtx ∅ exlv_Σ exls_C) (MkAlCtx exls_A exls_N exlv_U) exlv_S
      exls_M (fill exlv_E3 exls_e) exls_Θ exlv_S exls_M' (fill exlv_E3 exls_r).
Proof.
  destruct (lem_write_once (DD := DD) (FD := []) exls_troot exls_Θ ∅ exlv_Σ exls_C exls_A exls_N exlv_U _ tT exls_Ωd
    exlv_S exls_M exls_Θ exlv_S exls_M' _ DD_wf exls_wlog exls_mwf exls_valid_troot exwo_concl_ls exls_swf exwo_step_ls)
    as [_ Hexcl].
  assert (HM' : exls_M' !! lF = Some (cTree 0 0)) by (unfold exls_M'; by rewrite lookup_insert).
  split_and!; [|exact exls_M_LF|exact HM'|exact exwo_alloc_RT|exact exwo_not_alloc_RT| |].
  - intros Heq. rewrite Heq in HM'. by rewrite exls_M_LF in HM'.
  - exact (proj1 (logview_widen _ _ _ exls_wlog exwo_incl)).
  - intros HB. by apply Hexcl.
Qed.

(** ** The step's own decomposition *)

Example exwo_iff :
  (∃ E r r', fill exdr_E exdr_eL = fill E r ∧ BasicStep DD [] Θh St4 M4 E r Θh S4'' M4 r' ∧
     ∃ K l vs, r = EData K l vs) ∧
  (∃ E r r', fill exlv_E3 exls_e = fill E r ∧ BasicStep DD [] exls_Θ exlv_S exls_M E r exls_Θ exlv_S exls_M' r' ∧
     ¬ ∃ K l vs, r = EData K l vs).
Proof.
  split.
  - destruct (write_once_store_iff _ _ _ _ _ _ _ _ exwo_step) as (E & r & r' & He & _ & Hb & Hiff & _).
    exists E, r, r'. split_and!; [done|done|].
    destruct (step_store_basic _ _ _ _ _ _ _ _ _ Hb) as [Hn|(K & l & vs & _ & _ & -> & _)]; [|by exists K, l, vs].
    exfalso. apply (f_equal length) in Hn. unfold S4'', snoc in Hn. rewrite length_app in Hn. simpl in Hn. lia.
  - destruct (write_once_store_iff _ _ _ _ _ _ _ _ exwo_step_ls) as (E & r & r' & He & _ & Hb & Hiff & _).
    exists E, r, r'. split_and!; [done|done|]. by apply Hiff.
Qed.

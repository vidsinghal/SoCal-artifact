(** * Progress examples

    **From well-formed configurations** (full witnesses):
    - [ex_progress_node], [ex_progress_f]: the initial configurations of the
      two admitted programs ([Examples.StoreWF.ex_cfgwf_node],
      [ex_cfgwf_f]) step, by [thm_progress].

    **Structural examples** (no typing derivation or configuration is
    claimed; each states exactly the store, map and constraint facts it
    uses, with realization proved where read):
    - [ex_fresh_outer]: a name occurring only in the outer continuation is
      fresh for the redex alone but not for the transition, and every
      D-LetLoc-Start step in that context avoids it.
    - [ex_field_after_replacement]: [MkBox]'s field chain for [(MkBox, 2)]
      passes an earlier [(MkBox, 1)] replacement. The argument's cursor
      differs from the root's, but the [(MkBox, 2)] entry is the root's
      ([field_chain_entry]), and D-LetLoc-Advance-Field steps.
    - [ex_case_node]: D-Case on [Node(MkP, Leaf, Leaf)], with one factored
      and two self-recursive binders.
    - [ex_app_shared]: D-App at a scheme whose two arguments share a
      region, called with both at one position. [ex_app_shared_split]
      calls it with them at two positions, where the substitution is ill
      formed and no step exists. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve StoreView Traversal
  Results.Traversal Deriv Results.Deriv Chains Typing Results.Typing Rename Subst Prepare Results.Prepare
  Dynamic Results.Dynamic Admission Coherent Results.Coherent Alloc Results.Alloc StoreWF Results.StoreWF
  Results.InitCfg Results.VWFMeta Results.Inversion Results.Descent StepReady Results.StepReady
  Results.Progress
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.TypingMore
  Examples.Admission Examples.Dynamic Examples.StoreWF.

(** ** From well-formed configurations *)

Example ex_progress_node :
  ∃ Θ'' S'' M'' e'', Θb ⊆ Θ'' ∧ Step DD [] (MkCfg Θb [] (init_menv DD bN) e1) (MkCfg Θ'' S'' M'' e'').
Proof.
  destruct (thm_progress (DD := DD) (FD := []) (b := bN) e1 Tree (proj1 ex_cfgwf_node)) as [[v Hv]|H]; [discriminate Hv|done].
Qed.

Example ex_progress_f :
  ∃ Θ'' S'' M'' e'', Θf ⊆ Θ'' ∧
    Step (top_decls prog_f) (top_funs prog_f)
      (MkCfg Θf [] (init_menv (top_decls prog_f) bN) (top_main prog_f)) (MkCfg Θ'' S'' M'' e'').
Proof.
  destruct (thm_progress (DD := top_decls prog_f) (FD := top_funs prog_f) (b := bN) _ _ ex_cfgwf_f) as [[v Hv]|H];
    [discriminate Hv|done].
Qed.

(** ** Freshness against the whole term *)

Notation Lo := (MkAtom 121).
Definition E_out : Ctx := CLet (MkVar 50) (MkLTy Tree (loc_root (MkAtom 120) Rb)) CHole (EData Leaf (loc_root Lo Rb) []).
Definition r_out : Expr := ELetLoc (loc_root (MkAtom 122) Rb) (LStart Rb Tree) (EVal (VVar (MkVar 51))).

Example ex_fresh_outer :
  NAtom Lo ∉ expr_names r_out ∧
  FreshForTransition Θb [] ∅ CHole r_out [] (NAtom Lo) ∧
  ¬ FreshForTransition Θb [] ∅ E_out r_out [] (NAtom Lo) ∧
  (∀ Θ'' S'' M'' r', BasicStep DD [] Θb [] ∅ E_out r_out Θ'' S'' M'' r' →
     ∃ Lf, Lf ≠ Lo ∧ r' = atom_rename (MkAtom 122) Lf (EVal (VVar (MkVar 51)))).
Proof.
  split_and!.
  - by_decide.
  - fresh_ok.
  - intros [H _]. apply H. simpl. set_solver.
  - intros Θ'' S'' M'' r' Hs. inversion Hs as [| |Θ1 S1 M1 E1 L R τ e Lf c HR Hz HF| | | | | |]; subst.
    exists Lf. split; [|done]. intros ->. destruct HF as [HF _]. apply HF. simpl. set_solver.
Qed.

(** ** Advance-Field after an earlier field replacement *)

Definition Θbx : Theta := {[MkRegion 0 := Box]}.
Definition lB0 : Loc := MkLoc (MkAtom 80) ρ0.
Definition lB1 : Loc := MkLoc (MkAtom 81) ρ0.
Definition lB2 : Loc := MkLoc (MkAtom 82) ρ0.

(** [lB1] is [lB0] with its [(MkBox,1)] entry advanced past the tree at
    [ρ0.(MkBox,1)]. *)
Definition M_bx : MEnv := {[lB0 := cBox 0 0 0 0; lB1 := cBox 0 3 1 0]}.
Definition C_bx : CEnv := {[lB1 := LAdvField lB0 MkBox 1 (MkLTy Tree (MkLoc (MkAtom 80) ρB1))]}.

Lemma M_bx_unique : MAtomsUnique M_bx.
Proof.
  intros l1 l2 c1 c2 H1 H2 Ha. unfold M_bx in H1, H2.
  apply lookup_insert_Some in H1 as [[<- _]|[_ H1]]; apply lookup_insert_Some in H2 as [[<- _]|[_ H2]]; try done;
    try (apply lookup_singleton_Some in H1 as [<- _]); try (apply lookup_singleton_Some in H2 as [<- _]); done.
Qed.

Ltac mresb := eapply (MRes_at _ _ _ _ _ Box Box); [reflexivity|reflexivity|constructor].

Lemma tree_at_B1 : VWF DD St_box ρB1 (cTree 0 0) Tree (cTree 3 1).
Proof.
  assert (Hv : Valid DD St_box (node ρB1 0 0)).
  { apply node_valid; (split; [by_decide|]); [by exists 3|by exists 0|by exists 1|by exists 2]. }
  by apply VWF_of_tree in Hv.
Qed.

Lemma payload_at_B2 : VWF DD St_box (pos_child ρ0 (MkKey MkBox 2)) (cP 0) P (cP 1).
Proof.
  assert (Hv : Valid DD St_box (mkp ρB2 0)) by (apply mkp_valid; split; [by_decide|by exists 4]).
  by apply VWF_of_tree in Hv.
Qed.

Lemma C_bx_real : CReal DD Θbx St_box C_bx M_bx.
Proof.
  intros l le H. unfold C_bx in H. apply lookup_singleton_Some in H as [<- <-].
  eapply Real_Field; [reflexivity|mresb|mresb|reflexivity|apply tree_at_B1|reflexivity].
Qed.

Example ex_field_after_replacement :
  FieldChain DD C_bx lB0 MkBox 2 lB1 ∧ cBox 0 3 1 0 ≠ cBox 0 0 0 0 ∧
  (∃ d0, MRes DD Θbx M_bx lB0 d0 ∧ cur_sub (cBox 0 3 1 0) !! MkKey MkBox 2 = cur_sub d0 !! MkKey MkBox 2) ∧
  ∀ E e, ∃ M'' r', BasicStep DD [] Θbx St_box M_bx E
    (ELetLoc lB2 (LAdvField lB1 MkBox 2 (MkLTy P (MkLoc (MkAtom 80) (pos_child ρ0 (MkKey MkBox 2))))) e)
    Θbx St_box M'' r'.
Proof.
  assert (Hch : FieldChain DD C_bx lB0 MkBox 2 lB1).
  { split_and!; [lia|done|]. exists [MkAtom 80; MkAtom 81]. split_and!; [done|done|done|].
    intros k Hk1 Hk2. assert (k = 1) as -> by lia. exists (MkAtom 81), (MkAtom 80), Tree.
    split_and!; [done|done|apply tof_MkBox_1|reflexivity]. }
  assert (Hr1 : MRes DD Θbx M_bx lB1 (cBox 0 3 1 0)) by mresb.
  split_and!; [done| |by apply (field_chain_entry St_box C_bx M_bx lB0 MkBox 2 lB1 _ C_bx_real M_bx_unique)|].
  - intros H. apply (f_equal (λ c, cur_sub c !! MkKey MkBox 1)) in H. cbn [cBox cur_sub] in H.
    rewrite !lookup_insert in H. unfold cTree in H. congruence.
  - intros E e. apply (step_field E (MkAtom 82) ρ0 (MkAtom 81) MkBox 2 P (MkAtom 80) e (cBox 0 3 1 0) (cP 0) (cP 1));
      [exact Hr1|reflexivity|exact payload_at_B2].
Qed.

(** ** D-Case at a [Node]: one factored and two self-recursive binders *)

Definition pats_case : list Pat :=
  [PClause Leaf [] (EVal (VLoc ls0));
   PClause Node [(MkVar 30, MkLTy P (MkLoc (MkAtom 90) ρ1)); (MkVar 31, MkLTy Tree (MkLoc (MkAtom 91) ρ0));
                 (MkVar 32, MkLTy Tree (MkLoc (MkAtom 92) ρ0))] (EVal (VVar (MkVar 30)))].

Lemma pats_case_rule i p :
  pats_case !! i = Some p →
  ∃ Θ1 G1 Ω1 t1 Ω1', Rule_Pattern DD (MkPJ Θ1 (MkLTy Tree ls0) G1 Ω1 p t1 Ω1').
Proof.
  intros Hp. exists Θ_n, (MkTyCtx ∅ ∅ ∅), (MkAlCtx ∅ ∅ ∅), (MkLTy Tree (MkLoc (MkAtom 99) ρ0)), (MkAlCtx ∅ ∅ ∅).
  destruct i as [|[|i]]; simpl in Hp; injection Hp as <- || discriminate Hp; simpl.
  - split_and!; [by_decide|intros ? ? H; by rewrite lookup_nil in H|constructor|constructor|
      intros ? ? H; by rewrite lookup_nil in H|intros ? ? H; by rewrite lookup_nil in H].
  - split_and!.
    + by_decide.
    + intros i b Hb. split_and!; try (unfold Fresh; set_solver). intros (R & s & HR & _). simpl in HR. by apply lookup_empty_Some in HR.
    + by_decide.
    + by_decide.
    + intros [|[|[|i]]] b Hb; simpl in Hb; try discriminate; injection Hb as <-; simpl; intros [=].
    + intros [|[|[|i]]] b Hb; simpl in Hb; try discriminate; injection Hb as <-; reflexivity.
Qed.

Example ex_case_node :
  ∀ E, ∃ M'' r', BasicStep DD [] Θ_n St_node M_n E (ECase (VLoc ls0) pats_case) Θ_n St_node M'' r'.
Proof.
  intros E. destruct ex_node as (Hv & Hc & _). pose proof (VWF_of_tree _ _ Hv) as Hw. rewrite Hc in Hw.
  apply (step_case E ls0 pats_case (MkLTy Tree ls0) (cTree 0 0) (cTree 3 1)).
  - apply DD_names_unique.
  - apply ls0_res.
  - exact Hw.
  - done.
  - by_decide.
  - intros K' τs' Hc'. apply Ctors_Tree in Hc' as [-> | ->]; simpl; set_solver.
  - apply pats_case_rule.
  - by_decide.
Qed.

(** ** D-App with shared source regions *)

Notation R1s := (MkRegion 5).
Notation R2s := (MkRegion 6).
Definition ts_share : Scheme :=
  MkScheme [(MkAtom 100, R1s); (MkAtom 101, R1s); (MkAtom 102, R2s)]
    [MkLTy P (loc_root (MkAtom 100) R1s); MkLTy P (loc_root (MkAtom 101) R1s)] (MkLTy P (loc_root (MkAtom 102) R2s)).
Definition fd_sh : FunDecl := MkFunDecl (MkVar 40) ts_share [MkVar 41; MkVar 42] (EVal (VVar (MkVar 41))).
Definition FD_sh : list FunDecl := [fd_sh].
Definition Θa : Theta := {[R1s := P; R2s := P; MkRegion 7 := P]}.

Definition ρs : Pos := MkPos (MkRegion 7) [].
Definition locs_sh : list Loc := [MkLoc (MkAtom 110) ρs; MkLoc (MkAtom 111) ρs; MkLoc (MkAtom 112) ρs].
Definition args_sh : list Val := [VLoc (MkLoc (MkAtom 110) ρs); VLoc (MkLoc (MkAtom 111) ρs)].

Lemma fd_sh_rule fd : fd ∈ FD_sh → ∃ Nb, Rule_FunDef DD Nb (MkFJ Θa fd).
Proof.
  intros Hfd. apply elem_of_list_singleton in Hfd as ->. exists ∅. simpl.
  split_and!; [| |by_decide|by_decide|by eexists|set_solver].
  - split_and!; [done| |].
    + intros [|[|i]] a Ha; simpl in Ha; try discriminate; injection Ha as <-; by eexists.
    + by eexists.
  - done.
Qed.

Example ex_app_shared :
  LSWF (dapp_sigma ts_share locs_sh) ∧
  ∀ E, ∃ r', BasicStep DD FD_sh Θa [] ∅ E (EApp (MkVar 40) locs_sh args_sh) Θa [] ∅ r'.
Proof.
  assert (Hshare : ∀ i k qi qk li lk, sch_quant ts_share !! i = Some qi → sch_quant ts_share !! k = Some qk →
            locs_sh !! i = Some li → locs_sh !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk).
  { intros [|[|[|i]]] [|[|[|k]]] qi qk li lk Hi Hk Hli Hlk; simpl in *; try discriminate;
      injection Hli as <-; injection Hlk as <-; done. }
  split.
  - apply dapp_sigma_wf; [done|by_decide|exact Hshare].
  - intros E. apply (step_app_core (FD := FD_sh) E (MkVar 40) locs_sh args_sh ts_share [MkVar 41; MkVar 42]
      (EVal (VVar (MkVar 41)))); [|split_and!|done|done|exact Hshare|apply fd_sh_rule|by_decide].
    + exists fd_sh. split_and!; [by left|done|done|done|done|]. by intros fd' ->%elem_of_list_singleton.
    + done.
    + intros [|[|i]] a Ha; simpl in Ha; try discriminate; injection Ha as <-; by eexists.
    + by eexists.
Qed.

(** The two shared-region arguments at two positions: the substitution is
    ill formed, and no step exists. *)
Definition locs_split : list Loc :=
  [MkLoc (MkAtom 110) ρs; MkLoc (MkAtom 111) (MkPos (MkRegion 8) []); MkLoc (MkAtom 112) ρs].

Example ex_app_shared_split :
  ¬ LSWF (dapp_sigma ts_share locs_split) ∧
  ∀ E Θ'' S'' M'' r', ¬ BasicStep DD FD_sh Θa [] ∅ E (EApp (MkVar 40) locs_split args_sh) Θ'' S'' M'' r'.
Proof.
  assert (Hbad : ¬ LSWF (dapp_sigma ts_share locs_split)).
  { intros (_ & _ & H & _). specialize (H 0 1 _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl). discriminate H. }
  split; [done|]. intros E Θ'' S'' M'' r' Hs. inversion Hs as [| | | | | | | |Θ1 S1 M1 E1 fn locs vs ts xs e quant args res sup e1' θ
    Hlook Hts Hform Hl1 Hl2 Hl3 Hsh Hwf HF Hfr Hθ]; subst.
  destruct Hlook as (fd & Hfd & Hn & Hsch & _). apply elem_of_list_singleton in Hfd as ->.
  rewrite <-Hsch in Hwf. by apply Hbad.
Qed.

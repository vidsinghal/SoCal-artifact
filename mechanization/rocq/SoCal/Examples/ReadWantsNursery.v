(** * lem:read-wants-nursery: examples

    Labels as in [Examples.BodyLocalRegions]. Every example below reads a
    node of an actual valid derivation, its label computed at its address.

    Nonroot lookups, at [Examples.ResultRoot]'s [D₂] (the freshened body of
    [h] sent by [σ_out] to [L_o^{R_o.(MkBox,1)}], valid by
    [ex_call_stage_prefix]): every position is under [R_o.(MkBox,1)].
    - [exrw_after] (complete application of [read_wants_nursery_at] and
      [rwn_after]): the T-LetLoc-After at [[1;0;0;1]] reads
      [A(R_o.(MkBox,1)) = L₂'^{R_o.(MkBox,1)}]; that entry is not pending,
      and a pending location at the same position exists and differs from
      it.
    - [exrw_field], [exrw_tags] (complete applications of
      [read_wants_nursery_at] and [rwn_entry_pending]): Advance-Field at
      [[1]], Advance-Tags at [[1;0]]; the entry itself is pending.
    - [exrw_data_p0] (T-DataConstructor, [p = 0], [MkP] at
      [R_o.(MkBox,1).(Node,1)], node [[0]]) and [exrw_data_p] ([p = 2],
      [Node] at [R_o.(MkBox,1)], node [[1;0;0;1;0;1]]) (complete
      applications of [read_wants_nursery_at] and [rwn_data]): the
      destination is pending at the lookup's position; at [p = 0] so is the
      entry.
    - [exrw_app] (complete application at [Examples.ResultRoot.tapp_h]):
      T-App's output [L_o^{R_o.(MkBox,1)}] is the entry, and pending.
    - [exrw_start] (complete application of [a_lookup_holds] and
      [rwn_start] at [Examples.PendingOut]'s T-FunctionDef derivation): the
      [start] under the [letregion] reads [A(R₅.ε) = φ]; it is outside the
      statement on both counts.
    - [exrw_root_after] (counterexample, [π ≠ ε]): at
      [Examples.BodyLocalRegions.ta]'s After node ([[1;0]]), the lookup
      [A(R_b.ε) = L_b^{R_b}] holds, at a region root, and the node's input
      pending set is empty: the conclusion fails at a root-position lookup.
    - [exrw_census] (computed): the T-Let and T-Var nodes of [ta] carry no
      counted lookup ([a_lookup] is [None] there). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Decide
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Results.AllocDomain Results.Nursery Results.ReadWantsNursery
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.BodyLocalRegions.
From SoCal Require Examples.ResultRoot Examples.PendingOut.

Lemma rc_at t a lab : TValid DD [ResultRoot.fd_h] t → label_at t a = Some lab → RuleConcl DD [ResultRoot.fd_h] lab.
Proof.
  intros Hv Hl. unfold label_at in Hl. destruct (subtree_at t a) as [s|] eqn:Hs; [|done]. injection Hl as Hl.
  pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab0 ks]. simpl in Hl. subst lab0.
  by apply TValid_adequacy in Hvs as [Hr _].
Qed.

Lemma valid_D2h : TValid DD [ResultRoot.fd_h] ResultRoot.D2h.
Proof.
  destruct ResultRoot.ex_call_stage_prefix as (_ & _ & _ & _ & H). cbv zeta in H. destruct H as (_ & _ & _ & HD2v & _).
  exact HD2v.
Qed.

Notation ρo := (MkPos (MkRegion 92) [MkKey MkBox 1]).

Example exrw_after :
  ∃ lab E, label_at ResultRoot.D2h [1; 0; 0; 1] = Some lab ∧ lrule lab = RAfter ∧ a_lookup lab = Some (ρo, OLoc E) ∧
    E = MkLoc (MkAtom 96) ρo ∧
    ∃ Θ Ω, jinputs lab = Some (Θ, Ω) ∧ ObsAt DD Θ (ac_A Ω) ρo (OLoc E) ∧ E ∉ ac_N Ω ∧
      ∃ Lx, MkLoc Lx ρo ∈ ac_N Ω ∧ MkLoc Lx ρo ≠ E.
Proof.
  eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  destruct (read_wants_nursery_at _ [1; 0; 0; 1] _ _ _ valid_D2h eq_refl eq_refl ltac:(done)) as (Θ & Ω & Hj & Ho & Lx & Hx).
  pose proof (rwn_after (FD := [ResultRoot.fd_h]) _ _ _ (rc_at _ [1; 0; 0; 1] _ valid_D2h eq_refl) eq_refl) as (Hn & _ & Hne).
  injection Hj as <- <-. eexists _, _. split_and!; [reflexivity|exact Ho|exact Hn|].
  exists Lx. split; [exact Hx|by apply Hne].
Qed.

Example exrw_field :
  ∃ lab E, label_at ResultRoot.D2h [1] = Some lab ∧ lrule lab = RField ∧ a_lookup lab = Some (ρo, OLoc E) ∧
    loc_pos E = ρo ∧ ∃ Θ Ω, jinputs lab = Some (Θ, Ω) ∧ ObsAt DD Θ (ac_A Ω) ρo (OLoc E) ∧ E ∈ ac_N Ω.
Proof.
  eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  destruct (read_wants_nursery_at _ [1] _ _ _ valid_D2h eq_refl eq_refl ltac:(done)) as (Θ & Ω & Hj & Ho & _).
  destruct (rwn_entry_pending (FD := [ResultRoot.fd_h]) _ _ _ (rc_at _ [1] _ valid_D2h eq_refl) eq_refl ltac:(right; by left))
    as (Hp & Θ' & Ω' & Hj' & HE).
  rewrite Hj in Hj'. injection Hj' as <- <-. split; [exact Hp|]. by exists Θ, Ω.
Qed.

Example exrw_tags :
  ∃ lab E, label_at ResultRoot.D2h [1; 0] = Some lab ∧ (∃ τs L0, lrule lab = RTags τs L0) ∧
    a_lookup lab = Some (ρo, OLoc E) ∧ loc_pos E = ρo ∧
    ∃ Θ Ω, jinputs lab = Some (Θ, Ω) ∧ ObsAt DD Θ (ac_A Ω) ρo (OLoc E) ∧ E ∈ ac_N Ω.
Proof.
  eexists _, _. split; [reflexivity|]. split; [by eexists _, _|]. split; [reflexivity|].
  destruct (read_wants_nursery_at _ [1; 0] _ _ _ valid_D2h eq_refl eq_refl ltac:(done)) as (Θ & Ω & Hj & Ho & _).
  destruct (rwn_entry_pending (FD := [ResultRoot.fd_h]) _ _ _ (rc_at _ [1; 0] _ valid_D2h eq_refl) eq_refl ltac:(by left))
    as (Hp & Θ' & Ω' & Hj' & HE).
  rewrite Hj in Hj'. injection Hj' as <- <-. split; [exact Hp|]. by exists Θ, Ω.
Qed.

Example exrw_data_p0 :
  ∃ τs Ls Ls' j E, label_at ResultRoot.D2h [0] = Some (MkTLabel (RData τs Ls Ls') (JExp j)) ∧
    a_lookup (MkTLabel (RData τs Ls Ls') (JExp j)) = Some (MkPos (MkRegion 92) [MkKey MkBox 1; MkKey Node 1], OLoc E) ∧
    ∃ K l args, ej_e j = EData K l args ∧ loc_pos l = MkPos (MkRegion 92) [MkKey MkBox 1; MkKey Node 1] ∧
      l ∈ ac_N (ej_in j) ∧ length args - num_factored τs (lty_ty (ej_t j)) = 0 ∧ E ∈ ac_N (ej_in j).
Proof.
  do 5 eexists. split; [reflexivity|]. split; [reflexivity|].
  destruct (rwn_data (FD := [ResultRoot.fd_h]) _ _ _ _ _ _ (rc_at _ [0] _ valid_D2h eq_refl) eq_refl)
    as (K & l & args & He & Hl & _ & HN & HE).
  exists K, l, args. split_and!; [exact He|exact Hl|exact HN| |].
  - by injection He as _ _ <-.
  - apply HE. by injection He as _ _ <-.
Qed.

Example exrw_data_p :
  ∃ τs Ls Ls' j E, label_at ResultRoot.D2h [1; 0; 0; 1; 0; 1] = Some (MkTLabel (RData τs Ls Ls') (JExp j)) ∧
    a_lookup (MkTLabel (RData τs Ls Ls') (JExp j)) = Some (ρo, OLoc E) ∧ E = MkLoc (MkAtom 97) ρo ∧
    length Ls' = 2 ∧
    ∃ K l args, ej_e j = EData K l args ∧ loc_pos l = ρo ∧ l ∈ ac_N (ej_in j) ∧
      length args - num_factored τs (lty_ty (ej_t j)) = 2 ∧ l ≠ E ∧
      ∃ Θ Ω, jinputs (MkTLabel (RData τs Ls Ls') (JExp j)) = Some (Θ, Ω) ∧ ObsAt DD Θ (ac_A Ω) ρo (OLoc E).
Proof.
  do 5 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  destruct (rwn_data (FD := [ResultRoot.fd_h]) _ _ _ _ _ _ (rc_at _ [1; 0; 0; 1; 0; 1] _ valid_D2h eq_refl) eq_refl)
    as (K & l & args & He & Hl & _ & HN & _).
  destruct (a_lookup_holds (FD := [ResultRoot.fd_h]) _ _ _ (rc_at _ [1; 0; 0; 1; 0; 1] _ valid_D2h eq_refl) eq_refl) as (Θ & Ω & Hj & Ho).
  exists K, l, args. split_and!; [exact He|exact Hl|exact HN| | |by exists Θ, Ω].
  - by injection He as _ _ <-.
  - injection He as _ <- _. by intros [=].
Qed.

Example exrw_app :
  ∃ E, a_lookup (rlabel ResultRoot.tapp_h) = Some (ρo, OLoc E) ∧
    ∃ Θ Ω, jinputs (rlabel ResultRoot.tapp_h) = Some (Θ, Ω) ∧ ObsAt DD Θ (ac_A Ω) ρo (OLoc E) ∧ E ∈ ac_N Ω.
Proof.
  eexists. split; [reflexivity|].
  destruct (read_wants_nursery_at ResultRoot.tapp_h [] _ _ _ ResultRoot.valid_tapp_h eq_refl eq_refl ltac:(done))
    as (Θ & Ω & Hj & Ho & _).
  destruct (rwn_entry_pending (FD := [ResultRoot.fd_h]) _ _ _ (rc_at _ [] _ ResultRoot.valid_tapp_h eq_refl) eq_refl
    ltac:(by right; right)) as (_ & Θ' & Ω' & Hj' & HE).
  rewrite Hj in Hj'. injection Hj' as <- <-. by exists Θ, Ω.
Qed.

Example exrw_start :
  ∃ lab, label_at PendingOut.tfun_g [0; 0] = Some lab ∧ lrule lab = RStart ∧
    a_lookup lab = Some (MkPos (MkRegion 82) [], OPhi) ∧
    (∀ ρ o, a_lookup lab = Some (ρ, o) → pos_path ρ = [] ∧ o = OPhi) ∧
    ∃ Θ Ω, jinputs lab = Some (Θ, Ω) ∧ ObsAt DD Θ (ac_A Ω) (MkPos (MkRegion 82) []) OPhi.
Proof.
  eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [intros ρ o Ho; exact (rwn_start _ ρ o Ho)|].
  apply (a_lookup_holds (DD := DD) (FD := PendingOut.FDg)); [|reflexivity].
  pose proof (TValid_subtree _ [0; 0] _ PendingOut.valid_tfun_g eq_refl) as Hv. by apply TValid_adequacy in Hv as [Hr _].
Qed.

Example exrw_root_after :
  label_at ta [1; 0] = Some (rlabel ta_after) ∧ a_lookup (rlabel ta_after) = Some (pR, OLoc (lr Lb)) ∧
  pos_path pR = [] ∧ jinputs (rlabel ta_after) = Some (Θb, ΩA1) ∧
  ObsAt DD Θb (ac_A ΩA1) pR (OLoc (lr Lb)) ∧ ¬ ∃ Lx, MkLoc Lx pR ∈ ac_N ΩA1.
Proof.
  split_and!; [reflexivity|reflexivity|reflexivity|reflexivity| |].
  - destruct (a_lookup_holds (DD := DD) (FD := []) (rlabel ta_after) pR (OLoc (lr Lb))) as (Θ & Ω & Hj & Ho).
    + pose proof (TValid_subtree _ [1; 0] _ valid_ta eq_refl) as Hv. by apply TValid_adequacy in Hv as [Hr _].
    + reflexivity.
    + simpl in Hj. by injection Hj as <- <-.
  - intros (Lx & Hx). simpl in Hx. set_solver.
Qed.

Example exrw_census :
  a_lookup (rlabel ta) = None ∧ a_lookup (rlabel ta_w) = None ∧ a_lookup (rlabel ta_let2) = None.
Proof. split_and!; reflexivity. Qed.

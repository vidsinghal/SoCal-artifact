(** * Rejections, chain roots on a cyclic [C], and observations

    Each rejection is proved from the rule's adequacy statement: the
    offending condition is shown false, not left to failed automation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore.

(** ** Child order and count *)

(** [Node L^R [y; p; z]]'s children in the wrong order: child 0 must be the
    factored field [p : P@L^{R.(Node,1)}]. *)
Definition t7_swapped : rtree TLabel :=
  RNode (MkTLabel (RData [P; Tree; Tree] [L1] [L2; L3]) (JExp (MkEJ Θb (MkTyCtx Γ6 Σ6 C3) Ω6 e7 tT Ωf)))
    [leaf RVar (jv vy (MkLTy Tree (lr L2))); leaf RVar (jv vp (MkLTy P lf)); leaf RVar (jv vz (MkLTy Tree (lr L3)))].

Theorem ex_reject_child_order : ¬ TValid DD [] t7_swapped.
Proof.
  intros (_ & _ & Hl)%adequacy_Data.
  destruct (Hl 0 (VVar vp) (leaf RVar (jv vy (MkLTy Tree (lr L2)))) eq_refl eq_refl) as (_ & Hlo & _).
  assert (Hm : num_factored [P; Tree; Tree] (lty_ty tT) = 1) by reflexivity. rewrite Hm in Hlo.
  destruct (Hlo ltac:(lia)) as (τj & Hτ & Hp). simpl in Hτ. injection Hτ as <-.
  simpl in Hp. destruct Hp as (_ & _ & _ & _ & _ & He & Ht & _). discriminate Ht.
Qed.

(** [MkP L^{R.(Node,1)}] with a child: a nullary constructor has none. *)
Theorem ex_reject_child_count k : ¬ TValid DD [] (RNode (rlabel t1leaf) [k]).
Proof. intros (_ & Hlen & _)%adequacy_Data. discriminate Hlen. Qed.

(** ** Annotations *)

(** A clause binding [Node]'s factored field at the scrutinee's position
    instead of its field position [ρ_s.(Node,1)]. *)
Definition bsBad : list (Var * LTy) :=
  [(MkVar 7, MkLTy P (MkLoc (MkAtom 7) pR)); (MkVar 8, MkLTy Tree (MkLoc (MkAtom 8) pR));
   (MkVar 9, MkLTy Tree (MkLoc (MkAtom 9) pR))].

Theorem ex_reject_binder_position :
  ¬ TValid DD [] (tcl (PClause Node bsBad (EVal (VVar vw))) bsBad).
Proof.
  intros [Hr _]%adequacy_Pattern. unfold Rule_Pattern in Hr. simpl in Hr.
  destruct Hr as (_ & _ & _ & _ & _ & Hpos). specialize (Hpos 0 _ eq_refl). simpl in Hpos.
  discriminate Hpos.
Qed.

(** A variable at a type other than the one [Γ] records for it. *)
Theorem ex_reject_var_type : ¬ TValid DD [] (leaf RVar (jv vy (MkLTy P (lr L2)))).
Proof. intros [Hr _]%adequacy_Var. simpl in Hr. destruct Hr as (HΓ & _). discriminate HΓ. Qed.

(** A constructor destination at a type other than the region's type at
    its path: [MkP L2^R] at the root of a [Tree] region. *)
Theorem ex_reject_destination_type Ω' :
  ¬ TValid DD [] (leaf (RData [] [] []) (MkEJ Θb (MkTyCtx Γ1 Σ1 C2) Ω3 (EData MkP (lr L2) []) (MkLTy P (lr L2)) Ω')).
Proof.
  destruct Ω' as [A' N' U']. intros [Hr _]%adequacy_Data. unfold Rule_Data in Hr. simpl in Hr.
  destruct Hr as (_ & _ & HT & _). apply TyAt_root_Tree in HT. discriminate HT.
Qed.

(** ** Constructor threading *)

(** [Node L^R [p; y; z]] with its self-recursive chain locations swapped:
    [C(L3^R)] is an [after] link, not the tag advance from [L1^R]. *)
Definition t7_bad_chain : rtree TLabel :=
  RNode (MkTLabel (RData [P; Tree; Tree] [L1] [L3; L2]) (JExp (MkEJ Θb (MkTyCtx Γ6 Σ6 C3) Ω6 e7 tT Ωf)))
    [leaf RVar (jv vp (MkLTy P lf)); leaf RVar (jv vy (MkLTy Tree (lr L2))); leaf RVar (jv vz (MkLTy Tree (lr L3)))].

Theorem ex_reject_threading : ¬ TValid DD [] t7_bad_chain.
Proof.
  intros [Hr _]%adequacy_Data. unfold Rule_Data in Hr. simpl in Hr.
  change (num_factored [P; Tree; Tree] Tree) with 1 in Hr.
  destruct Hr as (_ & _ & _ & _ & _ & _ & _ & Htag & _).
  destruct (Htag ltac:(simpl; lia)) as (a0 & am & H0 & Hm & HC). simpl in H0, Hm. injection H0 as <-.
  injection Hm as <-. unfold C3 in HC. rewrite lookup_insert in HC. discriminate HC.
Qed.

(** ** Missing premises *)

(** [start] at a region already started: [A(R.ε)] is a location, not [φ]. *)
Theorem ex_reject_start_started e t Ω' ks :
  ¬ TValid DD [] (RNode (MkTLabel RStart
      (JExp (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ω0 (ELetLoc (lr (MkAtom 9)) (LStart Rb Tree) e) t Ω'))) ks).
Proof.
  intros [Hr _]%adequacy_Start. unfold Rule_Start in Hr. simpl in Hr. destruct Hr as (_ & Hphi & _).
  assert (Hloc : ObsAt DD Θb (Ac Lb) pR (OLoc (lr Lb))) by obs.
  pose proof (Observe_functional _ _ _ _ _ Hphi Hloc). discriminate.
Qed.

(** [letregion] at a region already in [dom Θ]. *)
Theorem ex_reject_letregion_bound A2 U2 e t Ω' ks :
  ¬ TValid DD [] (RNode (MkTLabel (RLetRegion A2 U2)
      (JExp (MkEJ Θg (MkTyCtx Γd Σd ∅) Ωc (ELetRegion Rb P e) t Ω'))) ks).
Proof.
  destruct Ω' as [A' N' U']. intros [Hr _]%adequacy_LetRegion. unfold Rule_LetRegion in Hr. simpl in Hr.
  destruct Hr as (HΘ & _). discriminate HΘ.
Qed.

(** A call whose result location is not pending. *)
Theorem ex_reject_call_not_pending :
  ¬ TValid DD FDf (leaf (RApp ts_f [] body_f)
      (MkEJ Θf (MkTyCtx ∅ ∅ C0) (MkAlCtx (Ac Lb) ∅ ∅) main_f tT Ωm)).
Proof.
  intros [Hr _]%adequacy_App. unfold Rule_App in Hr. simpl in Hr.
  destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & HN & _). set_solver.
Qed.

(** ** Chain roots on a cyclic [C] *)

(** Two [advanceField] links pointing at each other: no chain reaches a
    location outside [FieldLinks(C)], so neither has a root. *)
Definition C_cyc : CEnv :=
  {[lr L1 := LAdvField (lr L2) Node 1 (MkLTy P lf); lr L2 := LAdvField (lr L1) Node 1 (MkLTy P lf)]}.

Theorem ex_chainroot_cycle r : ¬ ChainRoot C_cyc (lr L1) r ∧ ¬ ChainRoot C_cyc (lr L2) r.
Proof.
  assert (H : ∀ l r0, ChainRoot C_cyc l r0 → l = lr L1 ∨ l = lr L2 → False).
  { induction 1 as [l Hn|l l' K k t r1 Hc Hp _ IH]; intros [->| ->].
    - apply Hn. by eexists _, _, _, _.
    - apply Hn. by eexists _, _, _, _.
    - apply IH. unfold C_cyc in Hc. rewrite lookup_insert in Hc. injection Hc as <- _ _ _. by right.
    - apply IH. unfold C_cyc in Hc. rewrite lookup_insert_ne, lookup_singleton in Hc by done.
      injection Hc as <- _ _ _. by left. }
  split; intros Hr; eapply H; [exact Hr|by left|exact Hr|by right].
Qed.

(** A root is defined at a location outside [FieldLinks(C)], and the field
    chain before the first link is its start, with no [C] equation. *)
Theorem ex_chainroot_base_fieldchain :
  ChainRoot C_cyc (lr Lb) (lr Lb) ∧ FieldChain DD ∅ (lr Lb) Node 1 (lr Lb).
Proof.
  split; [apply CR_base; apply notin_fieldlinks_none; reflexivity|by apply FieldChain_one].
Qed.

(** ** Observations do not determine an environment without matching
    domains and unstarted states

    A missing region and an empty started family make the same (no)
    observations, everywhere, yet the environments are not equivalent:
    [AEnvEq_of_observe] needs its domain and unstarted-state premises. *)
Definition A_missing : AEnv := ∅.
Definition A_emptyfam : AEnv := {[Rb := Started (λ _, None)]}.

Theorem ex_observe_not_extensional :
  (∀ R π o, Observe DD Θb A_missing R π o ↔ Observe DD Θb A_emptyfam R π o) ∧
  ¬ AEnvEq A_missing A_emptyfam.
Proof.
  split.
  - intros R π o. split.
    + intros Ho. by apply Observe_no_entry in Ho.
    + intros (τR & _ & _ & [[Ha _]|(f & L & Ha & Hf & _)]); unfold A_emptyfam in Ha.
      * apply lookup_singleton_Some in Ha as [_ [=]].
      * apply lookup_singleton_Some in Ha as [_ [= <-]]. discriminate Hf.
  - intros H. specialize (H Rb). unfold A_missing, A_emptyfam in H. rewrite lookup_empty, lookup_singleton in H. done.
Qed.

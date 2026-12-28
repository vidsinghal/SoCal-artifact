(** * lem:straddle: examples

    Each example is labelled:
    - complete application: a Results theorem applied at an actual valid
      T-App derivation, every hypothesis discharged;
    - counterexample: an actual valid T-App derivation at which a dropped
      hypothesis makes the conclusion false.

    - [exst_root] (complete application of [lem_straddle_node], all the
      source's hypotheses): [Examples.TypingMore]'s call [tmain],
      [f [L_b^{R_b}] ()] at output [L_b^{R_b.ε}], [N = {L_b^{R_b},
      L_b^{R_b.(Node,1)}}]. [⊢data] is [DD_wf]; the write-log condition and
      store well-formedness at the call's own [Σ, C, A, N, U] are read off
      [prog_f]'s initial configuration witness ([exap_cfg_at]): this
      instance additionally satisfies [CfgWF]. The output prefix is empty.
    - [exst_prefix] (complete application of [straddle_core] and
      [straddle_by_rule], no configuration witness): [Examples.ResultRoot]'s
      call [tapp_h], [h [L_a^{R_o.(MkBox,2)}; L_o^{R_o.(MkBox,1)}] (a)], an
      open term at [Γ = {a ↦ P@L_a}], output [L_o^{R_o.(MkBox,1)}] at a
      nonempty prefix, [N = {L_o^{R_o.(MkBox,1)}, L_o^{R_o.(MkBox,1).(Node,1)}}].
      swf:straddler is proved directly at the call's [C = ∅], [A] and [N]
      ([exst_straddler_h]); the T-App clauses are read off [valid_tapp_h].
      The spanning atom at the genuine descendant [(Node,1)] is [L_o].
    - [exst_focus] (counterexample, at an actual valid T-App derivation
      [tfocus]): [f [L_b^{R_b}] ()] with an atom [L_z ≠ L_b] pending at the
      output position itself and at [R_b.(Node,3)], a nonempty path that is
      not a path of [Tree]. At [π = ε] (nonempty dropped) and at
      [π = (Node,3)] (validity dropped) both memberships hold and
      [L_z ≠ L_b]; at the valid nonempty [(Node,1)], [straddle_by_rule]
      gives [L_b]. swf:straddler holds at the call's own [C, A, N]
      ([exst_straddler_focus]), so the dropped conditions are needed by
      [straddle_core] as well as by [straddle_by_rule]. No full StoreWF is
      built there, so [lem_straddle] itself is not refuted. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Alloc Resolve StoreWF Results.StoreWF Results.Straddle
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.DAppCfg Examples.PreservationAP
  Examples.ResultRoot.

(** ** At a configuration's root call (all the source's hypotheses) *)

Example exst_root :
  MkLoc Lb (MkPos Rb []) ∈ N0 ∧ MkLoc Lb (pos_extend (MkPos Rb []) [κN1]) ∈ N0 ∧
  ∀ Lx π, MkLoc Lx (MkPos Rb []) ∈ N0 → PathOf DD Tree π → π ≠ [] → MkLoc Lx (pos_extend (MkPos Rb []) π) ∈ N0 →
    Lx = Lb.
Proof.
  pose proof exap_cfg_at as (_ & _ & _ & _ & _ & _ & (Hlog & Hwf & Hswf & _) & _). cbn in Hswf.
  split_and!; [unfold N0; set_solver|unfold N0; simpl; set_solver|].
  intros Lx π Hx0 Hπ Hne Hx.
  exact (lem_straddle_node (DD := DD) (FD := FDf) Θf [] Mf ∅ ∅ C0 (Ac Lb) N0 ∅ ts_f [] body_f vf [lr Lb] [] tT Ωm []
    Lx π Hwf Hlog Hswf valid_tmain Hx0 Hπ Hne Hx).
Qed.

(** ** At a nonempty output prefix, from swf:straddler alone *)

Lemma exst_fam_const τ L π L' : fam_const DD τ L π = Some L' → L' = L.
Proof. unfold fam_const. destruct (decide _); congruence. Qed.

Lemma exst_straddler_h : Straddler DD Θh ∅ Acall Ncall.
Proof.
  intros R π E x (τR & HR & Hp & [[HA _]|(f & L & HA & Hf & [= ->])]) Hx Hpos (π' & τ & Hne & _ & _ & Hin).
  - unfold Acall in HA. apply lookup_singleton_Some in HA as [_ [=]].
  - unfold Acall in HA. apply lookup_singleton_Some in HA as [<- [= <-]]. apply exst_fam_const in Hf as ->.
    unfold Ncall in Hx. set_unfold in Hx. destruct Hx as [->| ->]; simpl in Hpos; injection Hpos as <-.
    + apply ChainRoot_self. by apply notin_fieldlinks_none.
    + exfalso. unfold Ncall in Hin. set_unfold in Hin. simpl in Hin.
      destruct Hin as [Hin|Hin]; inversion Hin; subst; done.
Qed.

Lemma exst_rule_h : Rule_App DD FDh ts_h [vx] e1
  (MkEJ Θh (MkTyCtx Γc Σc ∅) Ωcall main_h (MkLTy Tree lout) (MkAlCtx Acall ∅ (∅ ∪ {[lout]}))).
Proof. pose proof valid_tapp_h as Hv. unfold tapp_h in Hv. apply adequacy_App in Hv as [Hr _]. exact Hr. Qed.

Example exst_prefix :
  lout ∈ Ncall ∧ MkLoc Lo (pos_extend (loc_pos lout) [κN1]) ∈ Ncall ∧ pos_path (loc_pos lout) ≠ [] ∧
  (∀ Lx π, MkLoc Lx (loc_pos lout) ∈ Ncall → PathOf DD Tree π → π ≠ [] →
     MkLoc Lx (pos_extend (loc_pos lout) π) ∈ Ncall → Lx = Lo) ∧
  (∀ Lx π, PathOf DD Tree π → π ≠ [] → MkLoc Lx (pos_extend (loc_pos lout) π) ∈ Ncall → Lx = Lo).
Proof.
  pose proof exst_rule_h as Hr. pose proof Hr as Hr'. unfold Rule_App in Hr'. simpl in Hr'.
  destruct Hr' as (_ & _ & _ & _ & _ & _ & _ & HT & _ & Hfl & Hobs & _).
  split_and!; [unfold Ncall; set_solver|unfold Ncall; simpl; set_solver|done| |].
  - intros Lx π Hx0 Hπ Hne Hx.
    exact (straddle_core Θh ∅ Acall Ncall lout Tree π Lx exst_straddler_h Hobs Hfl HT Hπ Hne Hx0 Hx).
  - intros Lx π Hπ Hne Hx.
    exact (straddle_by_rule (DD := DD) (FD := FDh) Θh Γc Σc ∅ Acall Ncall ∅ ts_h [vx] e1 vh [la; lout] [VVar va]
      (MkLTy Tree lout) (MkAlCtx Acall ∅ (∅ ∪ {[lout]})) Lx π Hr Hπ Hne Hx).
Qed.

(** ** Why the descendant must be a nonempty path of the result type *)

Notation Lz := (MkAtom 120).
Notation κN3 := (MkKey Node 3).
Notation lz := (MkLoc Lz (MkPos Rb [])).
Notation lzN3 := (MkLoc Lz (MkPos Rb [κN3])).

Definition Nfoc : LocSet := {[lr Lb; lf; lz; lzN3]}.
Definition Nfoc' : LocSet := {[lz; lzN3]}.
Definition Ωfoc : AlCtx := MkAlCtx (Ac Lb) Nfoc' (∅ ∪ {[lr Lb]}).
Definition tfocus : rtree TLabel :=
  leaf (RApp ts_f [] body_f) (MkEJ Θf (MkTyCtx ∅ ∅ C0) (MkAlCtx (Ac Lb) Nfoc ∅) main_f tT Ωfoc).

Lemma valid_tfocus : TValid DD FDf tfocus.
Proof.
  apply adequacy_App. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_App. simpl. split_and!.
  - apply FunctionLookup_f.
  - split_and!; [done|intros i a Ha; done|]. exists (Lf, Rf). split; done.
  - done.
  - done.
  - intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - done.
  - done.
  - tyat.
  - unfold Nfoc. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - obs.
  - intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
    + apply notin_fieldlinks_none. reflexivity.
    + intros (l1 & le & Hl1 & Hs). unfold C0 in Hl1. apply lookup_singleton_Some in Hl1 as [_ <-]. done.
    + intros Lx Hin. unfold Nfoc in Hin. set_unfold in Hin. simpl in Hin.
      destruct Hin as [[[[=]|[= ->]]|[=]]|[=]]. done.
  - reflexivity.
  - intros x. unfold Nfoc', Nfoc. split.
    + intros Hx. set_unfold in Hx. split; [set_solver|]. intros (π'' & Hp & ->). apply paths_Tree in Hp as [->| ->];
        destruct Hx as [[=]|[=]].
    + intros (Hx & Hn). set_unfold in Hx. set_unfold. destruct Hx as [[[->| ->]| ->]| ->]; [| |by left|by right];
        exfalso; apply Hn; [exists []|exists [κN1]]; split; [constructor|done|apply PathOf_Tree_N1|done].
  - done.
Qed.

Lemma Θf_Rf' : Θf !! Rb = Some Tree.
Proof. reflexivity. Qed.

Lemma exst_not_path : ¬ PathOf DD Tree [κN3].
Proof. intros Hp. apply paths_Tree in Hp as [[=]|[=]]. Qed.

(** swf:straddler holds at [tfocus]'s own [C, A, N]: [L_z] spans nowhere, its
    second location lying at no path of [Tree]. *)
Lemma exst_straddler_focus : Straddler DD Θf C0 (Ac Lb) Nfoc.
Proof.
  intros R π E x (τR & HR & Hp & [[HA _]|(f & L & HA & Hf & [= ->])]) Hx Hpos (π' & τ & Hne & HT & Hp' & Hin).
  - apply lookup_singleton_Some in HA as [_ [=]].
  - apply lookup_singleton_Some in HA as [<- [= <-]]. apply exst_fam_const in Hf as ->.
    assert (HτR : τR = Tree) by (change (Θf !! Rb = Some τR) in HR; rewrite Θf_Rf' in HR; congruence).
    subst τR. unfold Nfoc in Hx. set_unfold in Hx.
    destruct Hx as [[[->| ->]| ->]| ->]; simpl in Hpos; injection Hpos as <-.
    + apply ChainRoot_self. eapply notin_fieldlinks_other; [reflexivity|done].
    + exfalso. unfold Nfoc in Hin. set_unfold in Hin. simpl in Hin.
      destruct Hin as [[[Hin|Hin]|Hin]|Hin]; inversion Hin; subst; done.
    + exfalso. destruct HT as (τ0 & H0 & HT). change (Θf !! Rb = Some τ0) in H0. rewrite Θf_Rf' in H0.
      injection H0 as <-. simpl in HT. apply TypeAt_nil_inv in HT as ->.
      unfold Nfoc in Hin. set_unfold in Hin. simpl in Hin.
      destruct Hin as [[[Hin|Hin]|Hin]|Hin]; inversion Hin; subst; try done. by apply exst_not_path.
    + exfalso. by apply exst_not_path.
Qed.

Example exst_focus :
  TValid DD FDf tfocus ∧ Lz ≠ Lb ∧
  (* π = ε: nonempty dropped *)
  MkLoc Lz (MkPos Rb []) ∈ Nfoc ∧ MkLoc Lz (pos_extend (MkPos Rb []) []) ∈ Nfoc ∧
  (* π = (Node,3): nonempty but not a path of Tree *)
  [κN3] ≠ [] ∧ ¬ PathOf DD Tree [κN3] ∧ MkLoc Lz (pos_extend (MkPos Rb []) [κN3]) ∈ Nfoc ∧
  (* swf:straddler holds there, so the counterexample also bears on straddle_core's conditions *)
  Straddler DD Θf C0 (Ac Lb) Nfoc ∧
  (* the valid nonempty path: the conclusion holds *)
  (∀ Lx, MkLoc Lx (pos_extend (MkPos Rb []) [κN1]) ∈ Nfoc → Lx = Lb).
Proof.
  split_and!; [exact valid_tfocus|done|unfold Nfoc; set_solver|unfold Nfoc; simpl; set_solver|done|exact exst_not_path|
    unfold Nfoc; simpl; set_solver|exact exst_straddler_focus|].
  intros Lx Hx. pose proof valid_tfocus as Hv. unfold tfocus in Hv. apply adequacy_App in Hv as [Hr _].
  exact (straddle_by_rule (DD := DD) (FD := FDf) Θf ∅ ∅ C0 (Ac Lb) Nfoc ∅ ts_f [] body_f vf [lr Lb] [] tT Ωfoc Lx [κN1]
    Hr PathOf_Tree_N1 ltac:(done) Hx).
Qed.

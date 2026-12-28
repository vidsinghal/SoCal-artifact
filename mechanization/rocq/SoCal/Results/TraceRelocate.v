(** * D-App trace transport, stage 3: the σ_out image to its σ_par relocation

    [σ_par] ([par_loc σ R R'], [SoCal.CallSplit]) is the parameter-only
    component of D-App's call substitution: it moves each location at a
    parameter region (a domain region of [σ] other than the result region
    [R]) to its target position, renames atoms at the output region [R'],
    and fixes every other location. As a position map it is not injective:
    a parameter region's positions go into the target region, whose own
    positions are fixed ([Examples.TraceChain]'s [ex_k_chain]).

    Typing transport ([SoCal.Results.Relocate]) does not say what happens
    to trace keys. The argument here is direct:
    - a relocation keeps the rule names, the bound regions, the [start]
      regions and every node's [Θ]; it changes an own block only through
      the positions of the locations the rule reads ([own_block_rl]);
    - every own key stands at a region of its node's input allocation
      domain, and a set of regions inside the root's [Θ] and off its input
      domain is off every node's ([SoCal.Results.TraceDom.TKey_avoid]).
      The parameter regions are such a set at σ_out's image of
      T-FunctionDef's derivation: they are scheme regions (so in [Θ]), and
      the input domain is the output region alone (discharged in
      [SoCal.Results.TraceChain.dapp_trace_chain], with [quant_arg_region]);
    - so [σ_par] fixes the position of every location a rule reads, every
      own block is kept, and the relocated tree keeps every trace up to
      extensional block equality, with the same [W], [W_all], [FirstRead]
      and [MustAgree] ([trace_relocate]). No injectivity is used. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction CallSplit Results.CallSplit
  Relocate Results.Relocate Flow Results.Flow Traces Results.Traces Results.TraceMap Results.TraceDom Results.ClaimFlow.

Lemma letregion_of_rl f lab : letregion_of (rl_lab f lab) = letregion_of lab.
Proof. destruct lab as [r [[Θ G Ω e t Ω']|j|j|j]]; unfold letregion_of; simpl; try done. by destruct e. Qed.

Section rl.
  Context (DD : Decls) (FD : list FunDecl) (f : Loc → Loc) (X : Region → Prop).
  Context (Hf : ∀ l, ¬ X (pos_region (loc_pos l)) → loc_pos (f l) = loc_pos l).

  Ltac key Hk := apply Hk; unfold OwnKey, own_block; simpl; apply TrKey_cons; left; done.

  (** A node whose own keys avoid [X] keeps its own block. *)
  Lemma own_block_rl lab : (∀ q, OwnKey DD lab q → ¬ X (pos_region q)) →
    TraceEq (own_block DD lab) (own_block DD (rl_lab f lab)).
  Proof.
    intros Hk. destruct lab as [r [[Θ G Ω e t Ω']|j|j|j]]; unfold rl_lab; [|destruct r; apply TE_refl..].
    destruct r; try apply TE_refl.
    - (* T-App *) unfold own_block. simpl. rewrite (Hf (lty_loc t)); [apply TE_refl|key Hk].
    - (* T-DataConstructor *) destruct e as [| |K l args| | | |]; try apply TE_refl.
      unfold own_block. simpl. rewrite (Hf l); [apply TE_refl|key Hk].
    - (* T-LetLoc-Start *) destruct e as [| | | |l [R τ| | |] e0| |]; apply TE_refl.
    - (* T-LetLoc-Advance-Tags *) destruct e as [| | | |l le e0| |]; try apply TE_refl.
      unfold own_block. simpl. rewrite (Hf l); [apply TE_refl|key Hk].
    - (* T-LetLoc-Advance-Field *) destruct e as [| | | |l [| | |l' K jj t0] e0| |]; try apply TE_refl.
      unfold own_block. simpl. rewrite (Hf l); [apply TE_refl|key Hk].
    - (* T-LetLoc-After *) destruct e as [| | | |l le e0| |]; try apply TE_refl.
      unfold own_block. simpl. rewrite (Hf l); [apply TE_refl|key Hk].
  Qed.

  Section tree.
    Context (t : rtree TLabel) (A : AEnv) (Hv : TValid DD FD t) (Hcc : ClauseComplete t)
      (Hin : jin (tconcl t) = Some A) (HX : ∀ R, X R → is_Some (judg_theta (tconcl t) !! R) ∧ A !! R = None).

    Lemma rl_keeps : rtree_rel (NodeKeeps DD) t (rl_tree f t).
    Proof.
      apply rtree_rel_addr.
      - intros p. unfold rl_tree. rewrite subtree_at_tmap. by destruct (subtree_at t p).
      - intros p a b Ha Hb. unfold rl_tree in Hb. rewrite label_at_tmap, Ha in Hb. injection Hb as <-.
        split_and!; [apply rule_name_rl| |apply letregion_of_rl].
        apply own_block_rl. intros q Hq. apply (TKey_avoid (DD := DD) (FD := FD) t X A Hv Hcc Hin HX).
        by exists p, a.
    Qed.

    Theorem trace_relocate :
      (∀ tr, IsTrace DD t tr → ∃ tr', IsTrace DD (rl_tree f t) tr' ∧ TraceEq tr tr') ∧
      (∀ tr', IsTrace DD (rl_tree f t) tr' → ∃ tr, IsTrace DD t tr ∧ TraceEq tr tr') ∧
      ∀ q, (W DD (rl_tree f t) q ↔ W DD t q) ∧ (W_all DD (rl_tree f t) q ↔ W_all DD t q) ∧
           (FirstRead DD (rl_tree f t) q ↔ FirstRead DD t q) ∧ (MustAgree DD (rl_tree f t) q ↔ MustAgree DD t q).
    Proof. apply keeps_traces, rl_keeps. Qed.

    (** At every address, the relocated subtree keeps its traces. *)
    Corollary trace_relocate_at p s : subtree_at t p = Some s →
      subtree_at (rl_tree f t) p = Some (rl_tree f s) ∧ rtree_rel (NodeKeeps DD) s (rl_tree f s).
    Proof.
      intros Hs. assert (Hs' : subtree_at (rl_tree f t) p = Some (rl_tree f s)) by (unfold rl_tree; by rewrite subtree_at_tmap, Hs).
      split; [done|]. destruct (rtree_rel_subtree _ _ _ p s rl_keeps Hs) as (s' & Hs2 & Hr).
      rewrite Hs' in Hs2. by injection Hs2 as <-.
    Qed.
  End tree.
End rl.

(** ** σ_par *)

(** [σ_par] fixes the position of every location off the parameter regions. *)
Lemma par_loc_pos σ R R' l : ¬ par_MR σ R (pos_region (loc_pos l)) → loc_pos (par_loc σ R R' l) = loc_pos l.
Proof.
  intros H. unfold par_loc. case_decide; [done|].
  destruct (ls_pos σ (pos_region (loc_pos l))) eqn:E; [|done]. case_decide; [done|].
  exfalso. apply H. split; [by eexists|done].
Qed.

Lemma ls_pos_quant σ r : is_Some (ls_pos σ r) → r ∈ (ls_roots σ).*2.
Proof.
  intros Hs. destruct (decide (r ∈ (ls_roots σ).*2)) as [H|H]; [done|]. exfalso.
  rewrite ls_pos_None in Hs; [by destruct Hs|]. intros q Hq He. apply H. apply elem_of_list_fmap. by exists q.
Qed.

(** A scheme's parameter region is an argument's region. *)
Lemma quant_arg_region ts r : SchemeForm ts → r ∈ (sch_quant ts).*2 → r ≠ pos_region (loc_pos (lty_loc (sch_res ts))) →
  ∃ a, a ∈ sch_args ts ∧ pos_region (loc_pos (lty_loc a)) = r.
Proof.
  intros (Hlen & Hargs & (qn & Hqn & Hres)) (q & -> & Hq)%elem_of_list_fmap Hne.
  apply elem_of_list_lookup in Hq as (i & Hi).
  assert (Hil : i < length (sch_args ts)).
  { pose proof (lookup_lt_Some _ _ _ Hi) as Hi'. destruct (decide (i = length (sch_args ts))) as [->|]; [|lia].
    rewrite Hqn in Hi. injection Hi as ->. exfalso. apply Hne. by rewrite Hres. }
  destruct (lookup_lt_is_Some_2 _ _ Hil) as [a Ha]. destruct (Hargs i a Ha) as (q' & Hq' & Hloc).
  rewrite Hi in Hq'. injection Hq' as <-. exists a. split; [by eapply elem_of_list_lookup_2|]. by rewrite Hloc.
Qed.

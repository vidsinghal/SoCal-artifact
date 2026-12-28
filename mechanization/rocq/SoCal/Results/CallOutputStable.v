(** * lem:call-output-stable: a call's output location along the derivation

    The Rocq counterpart of Lean's [lem_call_output_stable]
    ([mechanization/lean/SoCal/Results/CallOutputStable.lean]) and of
    lem:call-output-stable ([main-fragments/results/lem-call-output-stable.tex]).

    A T-App instance [K] at [pK] of a valid, clause-complete derivation [t]
    of an expression judgment ([AppAt t pK lout]: its output location is
    [lout]), and no [letloc] of [t] binding [lout]'s atom ([FreeAtom]).
    Then at every boundary [b ⪯ In(K)] ([Flow t b (MkBnd pK SIn)]; the
    root's input and [In(K)] among them, no branch chosen):
    - [lout ∈ N(b)] ([BN]);
    - [A(b)] observes [lout] at [lout]'s position ([ObsAt ... (OLoc lout)],
      [BA]): the observation is defined and is that location — not a
      missing region, not [φ], not a family undefined there.

    Proof, by the source's steps.
    - Pending membership (proof l.4-16): [pending_back], lem:nursery's
      edge form; T-App's [lout ∈ N] premise.
    - One [Θ] at [R_out] (proof l.18-55; [call_theta_agree],
      [theta_agree_pending]): a node's [Θ] is the root's followed by the
      extensions of the T-LetRegion nodes strictly above it
      ([theta_at_valid]); at each such node [q], [In(q) ⪯ In(K)]
      ([sandwich_at]), so [lout] is pending at [In(q)] and the region's
      freshness for that [N] puts it apart from [R_out]
      ([ins_all_lookup_ne], [lr_exts_mem]). So [K]'s premise
      [A(R_out.π_out) = lout], read at [K]'s [Θ], is read at the root's.
    - The observation, edge by edge from [b] towards [In(K)]. Where [A(b)]
      observes a location [E] at [ρ_out] (proof l.57-79, [call_entry_eq]):
      lem:entry-follows ([lem_entry_follows]) from [b] to [In(K)]; its last
      replacement, if any, is a [letloc] rule installing its bound atom
      (refused by [FreeAtom]) or a T-DataConstructor whose output [N] lacks
      the installed location (refused by pending membership after it).
      Where [A(b)] observes no location there (missing region, [φ], or a
      family undefined at the path; proof l.81-94): the first edge
      [b ◁ b₂] makes one appear ([Gen_loc_appear]), so it leaves the input
      of a rule installing it ([Installs]): the same two refusals.
    - T-Let's intermediate state is the edge [Out(J₁) ◁ In(J₂)], T-Case's
      clauses the edges into and out of each clause; boundaries of a
      sibling clause are not [⪯ In(K)] and are not quantified (proof
      l.96-101).

    Sort-free. Lean takes the input allocation sort [hAwf : AEnv.WF DD Θ J.A]
    and uses it only for the no-location case: a write into a started,
    sorted family cannot make a location appear where none was observed,
    so the start of the region is the only such edge ([FlowEdge.loc_appear],
    [FlowLe.loc_first]). Here families are partial by design (Envs.v), and
    no sort is assumed: [Gen_A_back] reads every edge backwards (an
    observed location at the edge's target is observed at its source, or
    the edge leaves the input of a rule installing it — a [letloc] rule's
    bound atom, T-LetLoc-Start's included, or a T-DataConstructor's
    destination atom outside its output [N]), and both kinds are refuted
    by the hypotheses. No decision on a function-valued family is made:
    whether [A(b)] observes a location is computed by [observe].

    [Θ] reading: every observation of the conclusions is at the root's [Θ]
    ([lem_entry_follows], [Gen_A_step] read there too); [call_theta_agree]
    states that [K]'s own [Θ] agrees with it at [R_out], and
    [call_theta_nodes] that every node's does.

    Names: [lem_call_output_stable] (TeX lem:call-output-stable, Lean
    [lem_call_output_stable]); [call_output_root] (its root-input reading,
    Lean's use at [([], false)] in [le_value_ok]); [call_theta_agree] (Lean
    [DNode.app_theta_root] / [DNode.theta_agree_inN]); [call_entry_eq]
    (Lean [call_entry_eq]); [Gen_loc_appear] (Lean [FlowEdge.loc_appear],
    sort-free); [cos_app_in] (Lean [DNode.app_in], [app_out]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Decide Names Envs Results.Envs Deriv Results.Deriv
  Chains Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Flow Results.Flow Results.Nursery
  Results.OutputAtoms Results.ClaimFlow Results.NurseryClear Results.EntryFollows Results.WorldWeaken
  Results.CallDisjoint Results.RootAtom.

(** ** The call *)

(** [K] at [pK] is a T-App instance with output location [lout]. *)
Definition AppAt (t : rtree TLabel) (pK : NodeAddr) (lout : Loc) : Prop :=
  ∃ ts xs ef ΘK GK ΩK f locs args τo ΩK',
    label_at t pK = Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘK GK ΩK (EApp f locs args) τo ΩK'))) ∧
    lty_loc τo = lout.

Lemma cos_label_at_node (t : rtree TLabel) (p : NodeAddr) (lab : TLabel) :
  label_at t p = Some lab → ∃ ks, subtree_at t p = Some (RNode lab ks).
Proof. unfold label_at. destruct (subtree_at t p) as [[lab' ks]|]; simpl; [|done]. intros [= ->]. by exists ks. Qed.

(** ** [Θ] along the address *)

Lemma ins_all_lookup_ne bs Θ R : R ∉ bs.*1 → ins_all bs Θ !! R = Θ !! R.
Proof.
  revert Θ. induction bs as [|[R' τ'] bs IH]; intros Θ Hn; [done|].
  simpl in Hn. apply not_elem_of_cons in Hn as [Hne Hn].
  change (ins_all ((R', τ') :: bs) Θ) with (ins_all bs (<[R' := τ']> Θ)).
  rewrite (IH _ Hn). rewrite lookup_insert_ne; [done|]. by intros ->.
Qed.

(** An extension above [p] is made by a node at a strict prefix of [p]. *)
Lemma lr_exts_mem t p R τ :
  (R, τ) ∈ lr_exts t p → ∃ q i r lab, p = q ++ i :: r ∧ label_at t q = Some lab ∧ (R, τ) ∈ lr_here lab.
Proof.
  revert t. induction p as [|i p IH]; intros [lab ks] Hin; simpl in Hin.
  - by apply elem_of_nil in Hin.
  - apply elem_of_app in Hin as [Hin|Hin].
    + exists [], i, p, lab. split_and!; [done|reflexivity|done].
    + destruct (ks !! i) as [k|] eqn:Hk; simpl in Hin; [|by apply elem_of_nil in Hin].
      destruct (IH k Hin) as (q & i' & r & lab' & -> & Hl & Hh).
      exists (i :: q), i', r, lab'. split_and!; [done| |done].
      unfold label_at in *. rewrite subtree_at_cons, Hk. simpl. exact Hl.
Qed.

Lemma lr_here_mem lab R τ :
  (R, τ) ∈ lr_here lab →
  ∃ A2 U2 Θ G Ω e t Ω', lab = MkTLabel (RLetRegion A2 U2) (JExp (MkEJ Θ G Ω (ELetRegion R τ e) t Ω')).
Proof.
  destruct lab as [r J]. unfold lr_here. simpl.
  destruct r; try (intros Hx; by apply elem_of_nil in Hx).
  destruct J as [[Θ G Ω e t Ω']| | |]; try (intros Hx; by apply elem_of_nil in Hx). simpl.
  destruct e; try (intros Hx; by apply elem_of_nil in Hx).
  intros [= -> ->]%elem_of_list_singleton. eauto 10.
Qed.

(** A region fresh for a pending set is not the region of any member. *)
Lemma fresh_region_pending R G Ω x : x ∈ ac_N Ω → FreshCtx (NRegion R) G Ω → R ≠ pos_region (loc_pos x).
Proof.
  intros Hx (_ & _ & _ & _ & HN & _) ->. apply HN. apply elem_of_locset_names. exists x. split; [done|].
  unfold loc_names, pos_names. set_solver.
Qed.

Section theta.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A node with [x] pending at its input reads [x]'s region as the root
      does: no T-LetRegion above it binds that region. *)
  Lemma theta_agree_pending t Θ G Ω e τ Ω' pK lab x :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    label_at t pK = Some lab → HasBnd t pK → x ∈ BN t (MkBnd pK SIn) → FreeAtom t (loc_atom x) →
    judg_theta (lconcl lab) !! pos_region (loc_pos x) = Θ !! pos_region (loc_pos x).
  Proof.
    intros Hv Hcc Hc Hl HbK Hx Hfree.
    destruct (cos_label_at_node t pK lab Hl) as (ks & Hs).
    pose proof (theta_at_valid (DD := DD) (FD := FD) t pK _ Hv Hs) as Hth.
    assert (HΘr : judg_theta (tconcl t) = Θ) by (rewrite Hc; reflexivity).
    change (tconcl (RNode lab ks)) with (lconcl lab) in Hth. rewrite HΘr in Hth. rewrite Hth.
    apply ins_all_lookup_ne. intros ((R & τa) & HR & Hin)%elem_of_list_fmap. simpl in HR.
    destruct (lr_exts_mem t pK R τa Hin) as (q & i & r & labq & -> & Hlq & Hh).
    destruct (lr_here_mem labq R τa Hh) as (A2 & U2 & Θq & Gq & Ωq & e0 & tq & Ωq' & ->).
    assert (Hq : HasBnd t q) by (eapply HasBnd_nonval; [exact Hv|exact Hlq|reflexivity|by intros ?]).
    destruct (sandwich_at (DD := DD) (FD := FD) t q (MkBnd (q ++ i :: r) SIn) Hv Hcc Hq HbK) as [Hf _];
      [by exists (i :: r)|].
    pose proof (pending_back (DD := DD) (FD := FD) t _ _ x Hv Hf Hx Hfree) as Hxq.
    unfold BN, nodeJ in Hxq. cbn [b_addr b_side] in Hxq. rewrite Hlq in Hxq. simpl in Hxq.
    destruct (cos_label_at_node t q _ Hlq) as (ksq & Hsq).
    pose proof (TValid_subtree _ _ _ Hv Hsq) as Hvq.
    destruct Ωq as [Aq Nq Uq], Ωq' as [Aq' Nq' Uq'].
    apply adequacy_LetRegion in Hvq as (Hr & _). simpl in Hr. destruct Hr as (_ & Hfr & _).
    exact (fresh_region_pending R Gq (MkAlCtx Aq Nq Uq) x Hxq Hfr (eq_sym HR)).
  Qed.

  (** T-App's own premises, read off the node: it has boundaries, [lout] is
      pending at its input and not at its output, and its input [A]
      observes [lout] there, at its own [Θ]. *)
  Lemma cos_app_in t pK lout :
    TValid DD FD t → AppAt t pK lout →
    HasBnd t pK ∧ lout ∈ BN t (MkBnd pK SIn) ∧ lout ∉ BN t (MkBnd pK SOut) ∧
    ∃ lab, label_at t pK = Some lab ∧
      ObsAt DD (judg_theta (lconcl lab)) (BA t (MkBnd pK SIn)) (loc_pos lout) (OLoc lout).
  Proof.
    intros Hv (ts & xs & ef & ΘK & GK & ΩK & f & locs & args & τo & ΩK' & Hl & <-).
    destruct (cos_label_at_node t pK _ Hl) as (ks & Hs).
    pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs.
    destruct GK as [Γ Σ C], ΩK as [A N U], ΩK' as [A' N' U'].
    apply adequacy_App in Hvs as (Hr & _). simpl in Hr.
    destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & HN & _ & HO & _ & _ & HN' & _).
    split_and!.
    - eapply HasBnd_nonval; [exact Hv|exact Hl|reflexivity|by intros ?].
    - unfold BN, nodeJ. cbn [b_addr b_side]. rewrite Hl. simpl. exact HN.
    - unfold BN, nodeJ. cbn [b_addr b_side]. rewrite Hl. simpl. intros Hx. apply HN' in Hx as [_ Hx]. apply Hx.
      exists []. split; [constructor|]. destruct (lty_loc τo) as [a [R π]]. unfold pos_extend. simpl.
      by rewrite app_nil_r.
    - eexists. split; [exact Hl|]. unfold BA, nodeJ. cbn [b_addr b_side]. rewrite Hl. simpl. exact HO.
  Qed.

  (** lem:call-output-stable, the [Θ] step: [K]'s [Θ] and the root's agree
      at [R_out], and both are defined there. *)
  Theorem call_theta_agree t Θ G Ω e τ Ω' pK ts xs ef ΘK GK ΩK f locs args τo ΩK' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    label_at t pK = Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘK GK ΩK (EApp f locs args) τo ΩK'))) →
    FreeAtom t (loc_atom (lty_loc τo)) →
    ∃ τR, Θ !! pos_region (loc_pos (lty_loc τo)) = Some τR ∧ ΘK !! pos_region (loc_pos (lty_loc τo)) = Some τR.
  Proof.
    intros Hv Hcc Hc Hl Hfree.
    assert (Happ : AppAt t pK (lty_loc τo)) by (exists ts, xs, ef, ΘK, GK, ΩK, f, locs, args, τo, ΩK'; done).
    destruct (cos_app_in t pK _ Hv Happ) as (HbK & HN & _ & lab & Hl' & HO).
    rewrite Hl in Hl'. injection Hl' as <-. simpl in HO.
    pose proof (theta_agree_pending t Θ G Ω e τ Ω' pK _ (lty_loc τo) Hv Hcc Hc Hl HbK HN Hfree) as HΘ.
    simpl in HΘ. destruct HO as (τR & HΘK & _). exists τR. split; [|done]. by rewrite <-HΘ.
  Qed.

  (** Every node's [Θ] agrees with the root's at [R_out]. *)
  Corollary call_theta_nodes t Θ G Ω e τ Ω' pK lout :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    AppAt t pK lout → FreeAtom t (loc_atom lout) →
    is_Some (Θ !! pos_region (loc_pos lout)) ∧
    ∀ p lab, label_at t p = Some lab → judg_theta (lconcl lab) !! pos_region (loc_pos lout) = Θ !! pos_region (loc_pos lout).
  Proof.
    intros Hv Hcc Hc Happ Hfree. pose proof Happ as (ts & xs & ef & ΘK & GK & ΩK & f & locs & args & τo & ΩK' & Hl & <-).
    destruct (call_theta_agree t Θ G Ω e τ Ω' pK ts xs ef ΘK GK ΩK f locs args τo ΩK' Hv Hcc Hc Hl Hfree)
      as (τR & HΘ & _).
    split; [by eexists|]. intros p lab Hp.
    assert (Hs : judg_theta (tconcl t) ⊆ judg_theta (lconcl lab)).
    { apply (theta_grows (DD := DD) (FD := FD) t p lab Hv); [by rewrite Hc|done]. }
    rewrite Hc in Hs. simpl in Hs. rewrite HΘ. exact (lookup_weaken _ _ _ _ HΘ Hs).
  Qed.
End theta.

(** ** Reading an edge backwards *)

Section back.
  Context (DD : Decls).

  Lemma desc_obs_back Θ A Rb πb L A' ρ l :
    a_desc DD Θ A Rb πb L = Some A' → ObsAt DD Θ A' ρ (OLoc l) →
    (Rb = pos_region ρ ∧ DescAt DD Θ (MkPos Rb πb) (pos_path ρ) ∧ l = MkLoc L ρ) ∨ ObsAt DD Θ A ρ (OLoc l).
  Proof.
    intros Hd Hl. unfold ObsAt in *. destruct ρ as [R π]. simpl in *.
    destruct (decide (Rb = R)) as [->|Hne].
    - destruct (decide (Desc DD (default (MkTy 0) (Θ !! R)) πb π)) as [HD|HD].
      + left. pose proof (a_desc_observe_in (DD := DD) (Θ := Θ) A R πb L A' π Hd HD) as Ho.
        pose proof (Observe_functional _ _ _ _ _ Hl Ho) as Heq. injection Heq as ->.
        apply a_desc_Some in Hd as (τR & f & HΘ & _ & _ & _). split_and!; [done| |done].
        exists τR. split; [done|]. simpl. by rewrite HΘ in HD.
      + right. exact (proj1 (a_desc_observe_out (DD := DD) (Θ := Θ) A R πb L A' π _ Hd HD) Hl).
    - right. refine (proj1 (a_desc_other (DD := DD) (Θ := Θ) A Rb πb L A' _ _ _ Hd _) Hl). by intros ->.
  Qed.

  Lemma point_obs_back Θ A Rb πb L A' ρ l :
    a_point DD Θ A Rb πb L = Some A' → ObsAt DD Θ A' ρ (OLoc l) →
    l = MkLoc L ρ ∨ ObsAt DD Θ A ρ (OLoc l).
  Proof.
    intros Hp Hl. unfold ObsAt in *. destruct ρ as [R π]. simpl in *.
    destruct (decide (Rb = R)) as [<-|Hne].
    - destruct (decide (πb = π)) as [<-|Hπ].
      + left. pose proof (a_point_observe_at (DD := DD) (Θ := Θ) A Rb πb L A' Hp) as Ho.
        pose proof (Observe_functional _ _ _ _ _ Hl Ho) as Heq. by injection Heq.
      + right. refine (proj1 (a_point_observe_ne (DD := DD) (Θ := Θ) A Rb πb L A' π _ Hp _) Hl). congruence.
    - right. refine (proj1 (a_point_other (DD := DD) (Θ := Θ) A Rb πb L A' R π _ Hp _) Hl). congruence.
  Qed.

  Lemma start_obs_back Θ A R L A' ρ l :
    a_start DD Θ A R L = Some A' → ObsAt DD Θ A' ρ (OLoc l) → l = MkLoc L ρ ∨ ObsAt DD Θ A ρ (OLoc l).
  Proof.
    intros Hs Hl. unfold ObsAt in *. destruct ρ as [R' π]. simpl in *.
    destruct (decide (R' = R)) as [->|Hne].
    - left. apply (a_start_observe (DD := DD) (Θ := Θ) A R L A' π _ Hs) in Hl as [_ Heq]. by injection Heq.
    - right. exact (proj1 (a_start_other (DD := DD) (Θ := Θ) A R L A' R' π _ Hs Hne) Hl).
  Qed.

  Lemma insert_obs_back Θ A R A' ρ l : a_insert A R = Some A' → ObsAt DD Θ A' ρ (OLoc l) → ObsAt DD Θ A ρ (OLoc l).
  Proof.
    intros Hi Hl. unfold ObsAt in *. destruct (decide (pos_region ρ = R)) as [<-|Hne].
    - apply (a_insert_observe (DD := DD) (Θ := Θ) A _ A' _ _ Hi) in Hl as [? _]. discriminate.
    - exact (proj1 (a_insert_other (DD := DD) (Θ := Θ) A R A' _ _ _ Hi Hne) Hl).
  Qed.

  Lemma remove_obs_back Θ A R ρ l : ObsAt DD Θ (a_remove A R) ρ (OLoc l) → ObsAt DD Θ A ρ (OLoc l).
  Proof.
    intros Hl. unfold ObsAt in *. destruct (decide (pos_region ρ = R)) as [<-|Hne].
    - exfalso. exact (a_remove_observe (DD := DD) (Θ := Θ) A _ _ _ Hl).
    - exact (proj1 (a_remove_other (DD := DD) (Θ := Θ) A R _ _ _ Hne) Hl).
  Qed.
End back.

(** The rule at a node installs [l] where an observation appears: a
    [letloc] rule (T-LetLoc-Start included) its bound atom, or a
    T-DataConstructor a location its output [N] lacks. *)
Definition Installs (l : Loc) (lab : TLabel) : Prop :=
  match lconcl lab with
  | JExp j =>
      match lrule lab, ej_e j with
      | (RStart | RTags _ _ | RField | RAfter), ELetLoc lb _ _ => loc_atom l = loc_atom lb
      | RData _ _ _, EData _ _ _ => l ∉ ac_N (ej_out j)
      | _, _ => False
      end
  | _ => False
  end.

Lemma StepFacts_Installs l lab : StepFacts l lab → Installs l lab.
Proof.
  destruct lab as [r [j| | |]]; unfold StepFacts, Installs; simpl; try done.
  destruct r; destruct (ej_e j); try done.
  all: first [intros (H & _ & H' & _); exact H' | intros [H _]; exact H].
Qed.

Local Tactic Notation "body_prem" hyp(Hvs) uconstr(adeq) :=
  apply adeq in Hvs as (Hrule & k & -> & _ & Hp);
  first [apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & HAk & HNk & HUk & HOk)
        |apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & HAk & HNk & HUk & HOk)].

Local Ltac aeq :=
  first [eassumption | apply AEnvEq_sym; eassumption | apply AlCtxEq_A; eassumption
        | apply AEnvEq_sym, AlCtxEq_A; eassumption].

Section aback.
  Context {DD : Decls} {FD : list FunDecl}.

  (** T-DataConstructor, backwards: an observation of its output [A] at
      [ρ] is its input's, or the installed location, outside its output
      [N]. *)
  Lemma data_back Θr Θn τs Ls Ls' Γ Σ C A N U K ld args tt A' N' U' ρ l :
    Rule_Data DD τs Ls Ls' (MkEJ Θn (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K ld args) tt (MkAlCtx A' N' U')) →
    Θn !! pos_region ρ = Θr !! pos_region ρ → ObsAt DD Θr A' ρ (OLoc l) →
    ObsAt DD Θr A ρ (OLoc l) ∨ l ∉ N'.
  Proof.
    intros Hr HΘ Hl. unfold ObsAt in Hl |- *. rewrite <-(Observe_theta DD _ _ _ _ _ _ HΘ) in Hl.
    rewrite <-(Observe_theta DD _ _ _ _ _ _ HΘ).
    pose proof Hr as Hr'. simpl in Hr'.
    destruct Hr' as (_ & _ & HT & _ & _ & _ & _ & _ & _ & HlN & _ & _ & _ & _ & _ & _ & _ & HAd & HN' & _).
    destruct (opt_rel_Some_r _ _ HAd) as (A'' & Hd & HEq).
    pose proof (Observe_proper_1 _ _ _ _ _ (AEnvEq_sym _ _ HEq) Hl) as Hl''.
    destruct ld as [Ld ρb]. simpl in HT, HlN, HAd, HN'.
    destruct (desc_obs_back DD Θn A (pos_region ρb) (pos_path ρb) Ld A'' ρ l Hd Hl'') as [(Hreg & HD & ->)|Hold];
      [right|by left].
    assert (Hρb : MkPos (pos_region ρb) (pos_path ρb) = ρb) by (by destruct ρb). rewrite Hρb in HD.
    destruct (DescAt_extend DD Θn ρb (pos_path ρ) _ HD HT) as (πc & Hπc & Hpath).
    assert (Hρ : ρ = pos_extend ρb πc) by (destruct ρ, ρb; unfold pos_extend; simpl in *; by subst).
    destruct (decide (MkLoc Ld ρ = MkLoc Ld ρb)) as [Heq|Hne].
    - rewrite Heq. intros Hx. apply HN' in Hx as (_ & Hx & _). by apply Hx.
    - assert (Hπ : πc ≠ []) by (intros ->; apply Hne; rewrite Hρ; destruct ρb; unfold pos_extend; simpl;
        by rewrite app_nil_r).
      intros Hx. exact (lem_constructor_nursery_clear DD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr HT Hπc Hπ Hx
        ltac:(by rewrite Hρ)).
  Qed.

  (** One edge of [◁], backwards: an observed location at the edge's
      target is observed at its source, or the edge leaves the input of the
      rule installing it. No allocation sort is read. *)
  Theorem Gen_A_back t b1 b2 ρ lo :
    TValid DD FD t → IsExpOrPat (tconcl t) → Gen t b1 b2 →
    ObsAt DD (judg_theta (tconcl t)) (BA t b2) ρ (OLoc lo) →
    ObsAt DD (judg_theta (tconcl t)) (BA t b1) ρ (OLoc lo) ∨
    ∃ p lab, label_at t p = Some lab ∧ b1 = MkBnd p SIn ∧ Installs lo lab.
  Proof.
    intros Hv HE Hg Hl. set (Θr := judg_theta (tconcl t)) in *.
    destruct Hg as [p r Hr Hos Hb|p r Hr Hbr Hb Hb0|p r Hr Hbr Hb Hb0|p Hr Hb Hb0|p Hr Hb0 Hb1|p Hr Hb Hb1
      |p i Hr Hi Hb Hbi|p i Hr Hi Hb Hbi];
      destruct (rname_at_Some _ _ _ Hr) as (s & Hs & Hrn); pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs;
      assert (HΘs : Θr ⊆ judg_theta (tconcl s))
        by (apply (theta_grows (DD := DD) (FD := FD) t p (rlabel s) Hv HE); unfold label_at; by rewrite Hs);
      destruct s as [lab ks].
    - (* a one-step node *)
      shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hos); simpl in HΘs.
      + destruct j as [Θ0 [Γ Σ C] Ω0 e τ0 Ω1]. apply adequacy_Var in Hvs as [Hr' _].
        destruct e as [[z|l']| | | | | |]; try done. destruct Hr' as (_ & _ & _ & HO).
        rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hl. rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl).
        left. simpl in *. refine (pass_obs DD _ _ _ _ _ _ Hl). aeq.
      + destruct j as [Θ0 [Γ Σ C] Ω0 e τ0 Ω1]. apply adequacy_ConcLoc in Hvs as [Hr' _].
        destruct e as [[z|l']| | | | | |]; try done. destruct Hr' as (_ & _ & _ & HO).
        rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hl. rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl).
        left. simpl in *. refine (pass_obs DD _ _ _ _ _ _ Hl). aeq.
      + destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
        apply adequacy_App in Hvs as (Hr' & _). simpl in Hr'.
        destruct Hr' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _).
        rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hl. rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl).
        left. simpl in *. refine (pass_obs DD _ _ _ _ _ _ Hl). aeq.
      + destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
        apply adequacy_Data in Hvs as (Hr' & _).
        rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hl. rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl).
        simpl in Hl |- *.
        assert (HΘ : Θ0 !! pos_region ρ = Θr !! pos_region ρ) by (eapply Observe_theta_sub; [exact HΘs|exact Hl]).
        destruct (data_back Θr Θ0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ lo Hr' HΘ Hl) as [H|H]; [by left|right].
        exists p; eexists. split_and!; [unfold label_at; rewrite Hs; reflexivity|done|exact H].
    - (* into a body *)
      shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr); simpl in HΘs.
      + (* T-Pattern *)
        body_prem Hvs adequacy_Pattern. left.
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl).
        rewrite (BA_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hl. simpl in *.
        refine (pass_obs DD _ _ _ _ _ _ Hl). aeq.
      + (* T-LetLoc-Start: the started region observes the bound atom *)
        body_prem Hvs adequacy_Start.
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl).
        rewrite (BA_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hl. simpl in Hl |- *.
        assert (HΘ : Θ0 !! pos_region ρ = Θr !! pos_region ρ) by (eapply Observe_theta_sub; [exact HΘs|exact Hl]).
        destruct (opt_rel_Some_r _ _ HAk) as (A'' & Hd & HEq).
        pose proof (pass_obs DD _ _ _ _ _ (AEnvEq_sym _ _ HEq) Hl) as Hl'. unfold ObsAt in Hl'.
        apply (Observe_theta DD _ _ _ _ _ _ HΘ) in Hl'.
        destruct (start_obs_back DD Θ0 A R (loc_atom l) A'' ρ lo Hd Hl') as [->|Ho].
        * right. exists p; eexists. split_and!; [unfold label_at; rewrite Hs; reflexivity|done|simpl; done].
        * left. unfold ObsAt. apply (Observe_theta DD _ _ _ _ _ _ HΘ). exact Ho.
      + (* T-LetLoc-Advance-Tags *)
        body_prem Hvs adequacy_Tags.
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl).
        rewrite (BA_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hl. simpl in Hl |- *.
        assert (HΘ : Θ0 !! pos_region ρ = Θr !! pos_region ρ) by (eapply Observe_theta_sub; [exact HΘs|exact Hl]).
        destruct (opt_rel_Some_r _ _ HAk) as (A'' & Hd & HEq).
        pose proof (pass_obs DD _ _ _ _ _ (AEnvEq_sym _ _ HEq) Hl) as Hl'. unfold ObsAt in Hl'.
        apply (Observe_theta DD _ _ _ _ _ _ HΘ) in Hl'.
        destruct (desc_obs_back DD Θ0 A _ _ _ A'' ρ lo Hd Hl') as [(_ & _ & ->)|Ho].
        * right. exists p; eexists. split_and!; [unfold label_at; rewrite Hs; reflexivity|done|simpl; done].
        * left. unfold ObsAt. apply (Observe_theta DD _ _ _ _ _ _ HΘ). exact Ho.
      + (* T-LetLoc-Advance-Field *)
        body_prem Hvs adequacy_Field.
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl).
        rewrite (BA_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hl. simpl in Hl |- *.
        assert (HΘ : Θ0 !! pos_region ρ = Θr !! pos_region ρ) by (eapply Observe_theta_sub; [exact HΘs|exact Hl]).
        destruct (opt_rel_Some_r _ _ HAk) as (A'' & Hd & HEq).
        pose proof (pass_obs DD _ _ _ _ _ (AEnvEq_sym _ _ HEq) Hl) as Hl'. unfold ObsAt in Hl'.
        apply (Observe_theta DD _ _ _ _ _ _ HΘ) in Hl'.
        destruct (point_obs_back DD Θ0 A _ _ _ A'' ρ lo Hd Hl') as [->|Ho].
        * right. exists p; eexists. split_and!; [unfold label_at; rewrite Hs; reflexivity|done|simpl; done].
        * left. unfold ObsAt. apply (Observe_theta DD _ _ _ _ _ _ HΘ). exact Ho.
      + (* T-LetLoc-After *)
        body_prem Hvs adequacy_After.
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl).
        rewrite (BA_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hl. simpl in Hl |- *.
        assert (HΘ : Θ0 !! pos_region ρ = Θr !! pos_region ρ) by (eapply Observe_theta_sub; [exact HΘs|exact Hl]).
        destruct (opt_rel_Some_r _ _ HAk) as (A'' & Hd & HEq).
        pose proof (pass_obs DD _ _ _ _ _ (AEnvEq_sym _ _ HEq) Hl) as Hl'. unfold ObsAt in Hl'.
        apply (Observe_theta DD _ _ _ _ _ _ HΘ) in Hl'.
        destruct (desc_obs_back DD Θ0 A _ _ _ A'' ρ lo Hd Hl') as [(_ & _ & ->)|Ho].
        * right. exists p; eexists. split_and!; [unfold label_at; rewrite Hs; reflexivity|done|simpl; done].
        * left. unfold ObsAt. apply (Observe_theta DD _ _ _ _ _ _ HΘ). exact Ho.
      + (* T-LetRegion: the inserted region observes φ *)
        destruct Ω1 as [A1 N1 U1]. body_prem Hvs adequacy_LetRegion. left.
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl).
        rewrite (BA_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hl. simpl in *.
        destruct (opt_rel_Some_r _ _ HAk) as (A'' & Hd & HEq).
        apply (insert_obs_back DD Θr A R A'' ρ lo Hd). exact (pass_obs DD _ _ _ _ _ (AEnvEq_sym _ _ HEq) Hl).
    - (* out of a body *)
      shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr); simpl in HΘs; left.
      6: { (* T-LetRegion: the erased region observes nothing *)
        destruct Ω1 as [A' N' U']. body_prem Hvs adequacy_LetRegion. destruct HOk as (HA2 & _ & _).
        rewrite (BA_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)).
        rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hl. simpl in *.
        destruct Hrule as (HR & _ & _ & _ & _ & HA' & _).
        refine (pass_obs DD _ _ _ _ _ _ (remove_obs_back DD Θr A2 R _ _ (pass_obs DD _ _ _ _ _ _ Hl))); aeq. }
      1: body_prem Hvs adequacy_Pattern. 2: body_prem Hvs adequacy_Start. 3: body_prem Hvs adequacy_Tags.
      4: body_prem Hvs adequacy_Field. 5: body_prem Hvs adequacy_After.
      all: rewrite (BA_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc));
        rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hl; simpl in *;
        refine (pass_obs DD _ _ _ _ _ _ Hl); aeq.
    - (* T-Let: into the first premise *)
      left. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & _).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & HAk & _ & _ & _).
      rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl).
      rewrite (BA_child t p _ 0 k0 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hl. simpl in *.
      refine (pass_obs DD _ _ _ _ _ _ Hl). aeq.
    - (* T-Let: the intermediate state, from the first premise to the second *)
      left. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & H1).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HO0).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & HA1 & _ & _ & _).
      rewrite (BA_child t p _ 0 k0 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)).
      rewrite (BA_child t p _ 1 k1 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)) in Hl. simpl in *.
      refine (pass_obs DD _ _ _ _ _ _ (pass_obs DD _ _ (ac_A mid) _ _ _ Hl)); aeq.
    - (* T-Let: the second premise's output *)
      left. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & _ & H1).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & _ & _ & _ & HO1).
      rewrite (BA_child t p _ 1 k1 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)).
      rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hl. simpl in *.
      refine (pass_obs DD _ _ _ _ _ _ Hl). aeq.
    - (* T-Case: into a clause *)
      left. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & HAk & _ & _ & _).
      rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl).
      rewrite (BA_child t p _ (S i) k SIn _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)) in Hl. simpl in *.
      refine (pass_obs DD _ _ _ _ _ _ Hl). aeq.
    - (* T-Case: a clause's output *)
      left. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HOk).
      rewrite (BA_child t p _ (S i) k SOut _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)).
      rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hl. simpl in *.
      refine (pass_obs DD _ _ _ _ _ _ Hl). aeq.
  Qed.

  (** The appear-edge lemma, sort-free: where no location is observed at
      [ρ] at an edge's source and one is at its target, the edge leaves the
      input of the rule installing it. *)
  Corollary Gen_loc_appear t b1 b2 ρ lo :
    TValid DD FD t → IsExpOrPat (tconcl t) → Gen t b1 b2 →
    (∀ E, ¬ ObsAt DD (judg_theta (tconcl t)) (BA t b1) ρ (OLoc E)) →
    ObsAt DD (judg_theta (tconcl t)) (BA t b2) ρ (OLoc lo) →
    ∃ p lab, label_at t p = Some lab ∧ b1 = MkBnd p SIn ∧ Installs lo lab.
  Proof.
    intros Hv HE Hg Hn Ho. destruct (Gen_A_back t b1 b2 ρ lo Hv HE Hg Ho) as [H|H]; [|done].
    by destruct (Hn lo).
  Qed.

  (** An installed location on a free atom is not pending after the
      installing rule's input: a [letloc] rule would bind its atom; a
      T-DataConstructor's input leads only to its output, whose [N] lacks
      it. *)
  Lemma Installs_absurd t p lab x v :
    TValid DD FD t → label_at t p = Some lab → Installs x lab → Gen t (MkBnd p SIn) v →
    FreeAtom t (loc_atom x) → x ∈ BN t v → False.
  Proof.
    intros Hv Hl Hi Hg Hfree Hx. destruct lab as [r [j| | |]]; unfold Installs in Hi; simpl in Hi; try done.
    destruct j as [Θ G Ω e τ Ω']. simpl in Hi.
    destruct r; destruct e; try done.
    all: try (refine (Hfree p _ _ _ (eq_sym Hi)); do 7 eexists; split_and!; [exact Hl|reflexivity|reflexivity]).
    assert (Hr : rname_at t p = Some NDataR) by (unfold rname_at; rewrite Hl; reflexivity).
    rewrite (Gen_from_in_data t p v Hg Hr) in Hx. unfold BN, nodeJ in Hx. cbn [b_addr b_side] in Hx.
    rewrite Hl in Hx. simpl in Hx. by apply Hi.
  Qed.
End aback.

(** ** lem:call-output-stable *)

Section stable.
  Context {DD : Decls} {FD : list FunDecl}.

  (** The located case (proof l.57-79): a location observed at [ρ_out] at
      a boundary [b ⪯ In(K)] is [lout]. *)
  Lemma call_entry_eq t Θ G Ω e τ Ω' pK lout b E :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    lout ∈ BN t (MkBnd pK SIn) → FreeAtom t (loc_atom lout) →
    ObsAt DD Θ (BA t (MkBnd pK SIn)) (loc_pos lout) (OLoc lout) →
    Flow t b (MkBnd pK SIn) → ObsAt DD Θ (BA t b) (loc_pos lout) (OLoc E) → E = lout.
  Proof.
    intros Hv Hcc Hc HN Hfree HK Hf HE.
    assert (HEc : ExpClause (tconcl t)) by (by rewrite Hc).
    assert (HΘr : judg_theta (tconcl t) = Θ) by (by rewrite Hc).
    rewrite <-HΘr in HK, HE.
    destruct (lem_entry_follows (DD := DD) (FD := FD) t b (MkBnd pK SIn) (loc_pos lout) E Hv Hcc HEc Hf HE)
      as (E' & HE' & Hs & _).
    unfold ObsAt in HE', HK. pose proof (Observe_functional _ _ _ _ _ HE' HK) as Heq. injection Heq as ->.
    apply rtc_inv_r in Hs as [->|(y & _ & (_ & _ & p & lab & v & Hl & _ & Hsf & _ & Hg & Hfv))]; [done|].
    exfalso. apply (Installs_absurd t p lab lout v Hv Hl (StepFacts_Installs _ _ Hsf) Hg Hfree).
    exact (pending_back (DD := DD) (FD := FD) t v (MkBnd pK SIn) lout Hv Hfv HN Hfree).
  Qed.

  (** lem:call-output-stable: at every boundary [b ⪯ In(K)], [lout] is
      pending and observed at its position, read at the root's [Θ]. *)
  Theorem lem_call_output_stable t Θ G Ω e τ Ω' pK lout :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    AppAt t pK lout → FreeAtom t (loc_atom lout) →
    ∀ b, Flow t b (MkBnd pK SIn) →
      lout ∈ BN t b ∧ ObsAt DD Θ (BA t b) (loc_pos lout) (OLoc lout).
  Proof.
    intros Hv Hcc Hc Happ Hfree.
    destruct (cos_app_in t pK lout Hv Happ) as (HbK & HN & _ & lab & Hl & HO).
    pose proof (theta_agree_pending t Θ G Ω e τ Ω' pK lab lout Hv Hcc Hc Hl HbK HN Hfree) as HΘ.
    assert (HK : ObsAt DD Θ (BA t (MkBnd pK SIn)) (loc_pos lout) (OLoc lout)).
    { unfold ObsAt in *. exact (proj1 (Observe_theta DD _ _ _ _ _ _ HΘ) HO). }
    assert (HC1 : ∀ b, Flow t b (MkBnd pK SIn) → lout ∈ BN t b).
    { intros b Hf. exact (pending_back (DD := DD) (FD := FD) t b _ lout Hv Hf HN Hfree). }
    assert (HE : IsExpOrPat (tconcl t)) by (by rewrite Hc).
    assert (HΘr : judg_theta (tconcl t) = Θ) by (by rewrite Hc).
    intros b Hf. split; [by apply HC1|].
    destruct Hf as (Hb & HbK' & Hr).
    revert Hb. refine (rtc_ind_l (λ b, BndIn t b → ObsAt DD Θ (BA t b) (loc_pos lout) (OLoc lout))
      (MkBnd pK SIn) _ _ b Hr); [intros _; exact HK|].
    intros b1 b2 Hg Hr2 IH Hb1.
    destruct (Gen_BndIn _ _ _ Hg) as [_ Hb2].
    assert (Hf2 : Flow t b2 (MkBnd pK SIn)) by (split_and!; done).
    specialize (IH Hb2).
    (* does [A(b1)] observe a location at [ρ_out]? computed, not decided classically *)
    destruct (observe DD Θ (BA t b1) (pos_region (loc_pos lout)) (pos_path (loc_pos lout))) as [[|E]|] eqn:Ho.
    3: exfalso.
    2: { assert (HE1 : ObsAt DD Θ (BA t b1) (loc_pos lout) (OLoc E)) by (apply observe_spec; exact Ho).
         assert (Hf1 : Flow t b1 (MkBnd pK SIn)) by (split_and!; [done|done|by eapply rtc_l]).
         rewrite (call_entry_eq t Θ G Ω e τ Ω' pK lout b1 E Hv Hcc Hc HN Hfree HK Hf1 HE1) in HE1. exact HE1. }
    1: exfalso.
    all: assert (Hn : ∀ E, ¬ ObsAt DD (judg_theta (tconcl t)) (BA t b1) (loc_pos lout) (OLoc E))
      by (intros E HE1; rewrite HΘr in HE1; apply observe_spec in HE1; congruence).
    all: rewrite <-HΘr in IH.
    all: destruct (Gen_loc_appear t b1 b2 _ lout Hv HE Hg Hn IH) as (p & lab' & Hl' & -> & Hi).
    all: exact (Installs_absurd t p lab' lout b2 Hv Hl' Hi Hg Hfree (HC1 b2 Hf2)).
  Qed.

  (** At the root's input boundary: [lout ∈ N] and [A(ρ_out) = lout], at
      [D]'s own [Ω] and [Θ]. *)
  Corollary call_output_root t Θ G Ω e τ Ω' pK lout :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    AppAt t pK lout → FreeAtom t (loc_atom lout) →
    lout ∈ ac_N Ω ∧ ObsAt DD Θ (ac_A Ω) (loc_pos lout) (OLoc lout).
  Proof.
    intros Hv Hcc Hc Happ Hfree.
    destruct (cos_app_in t pK lout Hv Happ) as (HbK & _).
    assert (HEc : ExpClause (tconcl t)) by (by rewrite Hc).
    destruct (sandwich (DD := DD) (FD := FD) t Hv Hcc HEc (MkBnd pK SIn) HbK) as [Hf _].
    destruct (lem_call_output_stable t Θ G Ω e τ Ω' pK lout Hv Hcc Hc Happ Hfree _ Hf) as [H1 H2].
    assert (Hj : JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω')) by (by rewrite Hc).
    rewrite (BN_at t [] t SIn _ _ _ _ _ (subtree_at_root t) Hj) in H1.
    rewrite (BA_at t [] t SIn _ _ _ _ _ (subtree_at_root t) Hj) in H2.
    split; [exact H1|exact H2].
  Qed.
End stable.

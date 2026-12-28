(** * Exclusion of a consumption succession without a parent pending site
    (def:consumption-succession, lem:stranded-chain)

    The Rocq counterpart of Lean's [ConsSucc], [ConsSuccession], [muLoc],
    [IsSucc.mu_lt], [rankLoc], [rank_link], [stranded_chain_core],
    [lem_stranded_chain_node] and [lem_stranded_chain]
    ([Results/StrandedChain.lean]), on the boundary sets of
    [Results.ClaimFlow] ([BU], [BN]) and the [C] at an address ([nodeC],
    [Results.CEnv]).

    Contract (lem:stranded-chain): [⊢data]; [S] a write log at
    [AllocPos(M)]; [t] a valid, clause-complete derivation of an expression
    judgment whose output [U] stands wholly at the empty path, its input [A]
    and [M] of their sorts at its [Θ], store well-formedness of its own
    input components with [M] and [S] (at the root only), its term under
    global binder uniqueness and scope discipline. Fix [R.π₀.(K,j)], a
    judgment [J] of [t] and [L_succ,0] at [R.π₀.(K,j)]. If no member of
    [L_succ,0]'s consumption succession has, on its own atom, [R.π₀] in the
    input [N] of a T-DataConstructor of [t] consuming it, then [J]'s input
    [U] does not hold [L_succ,0].

    - [ConsSucc] (def:consumption-succession): the least set containing the
      start and closed under one rule: a T-DataConstructor of [t] consuming
      a member at lem:claim-site's self-recursive chain site
      ([ChainConsumes]) adds its own destination. Factored-field
      consumption adds nothing. [ConsSucc_pos]: every member stands at the
      start's position.
    - [CLink t k k']: some judgment's [C] records at [k'] a form naming
      [k] at [k']'s position ([Pred]). [link_wf]: [CLink t] is well
      founded (steps B and C). The measure is the proof's rank, fixed once
      for [t]: a location whose atom a [letloc] at [a] binds ranks
      [(1, |a|)], any other [(0, μ)], [μ] the sum of [M]'s indices over the
      paths of its position's type at [t]'s [Θ] ([path_rank]). A link into
      a free key is a root entry ([link_free], lem:cenv), whose argument is
      free and resolved and of smaller [μ] ([creal_rank_lt], one link of
      lem:chain-forward, strict by lem:vwf-forward); a link into a bound key is
      its binder's entry ([letloc_unique]), whose argument is free or bound
      by a strictly enclosing binder ([link_bound], [scope_own]). The
      lexicographic order is read as two nested inductions on [nat]
      ([free_acc], [bound_acc]); no location's rank is required to exist
      (an unresolved free location has no predecessor), so [M] is never
      decided, and binders are decided over the finite address list.
    - [data_chain] (step D): a T-DataConstructor's own [C] links its
      destination, through the field links, the [advanceTags] entry and the
      [after] chain, to each chain location.
    - [chain_core] (steps A and E): by induction on [Acc (tc (CLink t))], no
      member stands in [U] at any boundary. A member in [U] is consumed on a
      branch (cor:claim-removal-reader-first); the factored-field site puts
      the member's atom at [R.π₀] in the consumer's input [N], against the
      hypothesis; at the chain site the destination is a member, in the
      consumer's output [U], and strictly below.
    - [valprem_in], [valprem_in_at]: a judgment with no boundaries is a
      value premise, whose input [U] is its parent's.
    - [lem_stranded_chain_core]: the conclusion for an expression or clause
      judgment, an arbitrary key [κ] below an arbitrary [ρ₀], scope
      discipline of the root subject; [lem_stranded_chain]: the TeX's form.

    Each consumer is read at its own [Θ] (lem:claim-site); [μ] and
    realization at the root's. Of store well-formedness only
    swf:constraints ([CReal]) is read; of the sorts, [M]'s ([MWF]); of
    [SinglyBoundAgainst], scope discipline. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Names Results.Names Rename Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta
  Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Prepare Admission
  Results.Admission Alloc Results.Alloc StoreWF Rank Results.CrealWF Results.AllocDomain Results.OutputAtoms Flow
  Results.Flow Results.Weaken Results.CEnv Results.Nursery Results.ClaimFlow Results.CallDisjoint
  Results.BinderScope Results.RootAtom Results.ClaimDescends Results.StraddleBack Results.Stranded.

(** ** The consumption succession (def:consumption-succession) *)

(** The consumption succession of [l0] in [t]. *)
Inductive ConsSucc (DD : Decls) (t : rtree TLabel) (l0 : Loc) : Loc → Prop :=
  | CSucc_start : ConsSucc DD t l0 l0
  | CSucc_step l c d : ConsSucc DD t l0 l → Consumes t c l → ChainConsumes DD t c l d → ConsSucc DD t l0 d.

(** Every member stands at the start's position: a chain location stands
    at its rule's destination's position. *)
Lemma ConsSucc_pos DD t l0 l : ConsSucc DD t l0 l → loc_pos l = loc_pos l0.
Proof.
  induction 1 as [|l c d _ IH _ Hch]; [done|].
  destruct Hch as (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tyc & Ac' & Nc' & Uc' & tt & a
    & _ & _ & ->).
  exact IH.
Qed.

(** ** Links and binders *)

(** Some judgment's [C] records at [k'] a form naming [k], at one position. *)
Definition CLink (t : rtree TLabel) (k k' : Loc) : Prop := ∃ p C, nodeC t p = Some C ∧ Pred C k k'.

Lemma Pred_source C k k' : Pred C k k' → ∃ e, C !! k' = Some e ∧ le_source e = Some k.
Proof. intros [_ [(K & H)|[(τ & H)|(K & j & t0 & H)]]]; eexists; (split; [exact H|done]). Qed.

#[local] Instance Binds_decision t a L : Decision (Binds t a L).
Proof.
  unfold Binds. destruct (label_at t a) as [lab|]; [|right; by intros (? & ? & ? & ? & _)].
  destruct (letloc_entry lab) as [[l le]|] eqn:He.
  - destruct (decide (loc_atom l = L)) as [HL|HL]; [left; by exists lab, l, le|].
    right. intros (lab' & l' & le' & [= <-] & He' & HL'). rewrite He in He'. injection He' as <- <-. done.
  - right. intros (lab' & l' & le' & [= <-] & He' & _). congruence.
Defined.

(** An atom is bound by some [letloc] of [t] or by none: decided over the
    finite address list. *)
Lemma binds_or_free t L : (∃ a, Binds t a L) ∨ FreeAtom t L.
Proof.
  destruct (decide (Exists (λ a, Binds t a L) (addrs t))) as [(a & _ & Ha)%Exists_exists|Hn]; [left; by exists a|right].
  apply FreeAtom_intro. intros a Ha. apply Hn, Exists_exists. exists a. split; [|done]. apply elem_of_addrs.
  destruct Ha as (lab & _ & _ & Hl & _). unfold label_at in Hl. destruct (subtree_at t a); [by eexists|done].
Qed.

Lemma Binds_not_free t a L : Binds t a L → FreeAtom t L → False.
Proof. intros (lab & l & le & Hl & He & <-) Hf. exact (Hf a l le (entry_LetlocAt t a lab l le Hl He) eq_refl). Qed.

(** A chain of [C]'s links lifts to [CLink]. *)
Lemma tc_Pred_CLink t p C k k' : nodeC t p = Some C → tc (Pred C) k k' → tc (CLink t) k k'.
Proof.
  intros HC. induction 1 as [x y Hxy|x y z Hxy _ IH]; [apply tc_once|eapply tc_l; [|exact IH]]; by exists p, C.
Qed.

(** [Acc R] carries to [Acc (tc R)]. *)
Lemma Acc_tc {A} (R : relation A) x : Acc R x → Acc (tc R) x.
Proof.
  induction 1 as [x _ IH]. constructor. intros y Hy.
  assert (Hlast : ∀ y x, tc R y x → ∃ z, rtc R y z ∧ R z x).
  { clear. intros y x. induction 1 as [y x H|y w x H _ (z & Hz & Hzx)]; [by exists y|].
    exists z. split; [by eapply rtc_l|done]. }
  destruct (Hlast y x Hy) as (z & Hyz & Hzx). pose proof (IH z Hzx) as Hz.
  apply rtc_tc in Hyz as [->|Hyz]; [done|]. by apply (Acc_inv Hz).
Qed.

(** ** The rank is well founded (steps B and C) *)

Section links.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (C0 : CEnv) (s : Subj).
  Context (Hv : TValid DD FD t) (HE : ExpClause (tconcl t)) (H0 : JC (tconcl t) = Some C0)
    (Hs : jsubj (tconcl t) = Some s) (Hsc : s_scope s).

  (** lem:cenv: a link is a root entry's or a [letloc]'s own. *)
  Lemma link_cases k k' : CLink t k k' →
    Pred C0 k k' ∨ ∃ a0 lab e, label_at t a0 = Some lab ∧ letloc_entry lab = Some (k', e) ∧ le_source e = Some k.
  Proof.
    intros (p & C & HC & Hp). destruct (Pred_source _ _ _ Hp) as (e & He & Hsrc).
    destruct (cenv_decomp p t C0 C Hv H0 HC k' e He) as [Hr|(a0 & r & lab & _ & Hl & Hle)].
    - left. destruct Hp as [Hpos Hf]. assert (Heq : C !! k' = C0 !! k') by congruence.
      split; [done|]. by rewrite <-Heq.
    - right. by exists a0, lab, e.
  Qed.

  (** An atom occurring in the root [C] is free (lem:pinned through lem:cenv). *)
  Lemma root_free_atom L : NAtom L ∈ cenv_names C0 → FreeAtom t L.
  Proof. intros Hn p l le Hl <-. exact (letloc_not_rootC t C0 p l le Hv H0 Hl Hn). Qed.

  (** A link into a free key: the root's entry, its argument free. *)
  Lemma link_free k k' : FreeAtom t (loc_atom k') → CLink t k k' → Pred C0 k k' ∧ FreeAtom t (loc_atom k).
  Proof.
    intros Hf Hl. destruct (link_cases k k' Hl) as [Hp|(a0 & lab & e & Hla & Hle & _)].
    - split; [done|]. apply root_free_atom. destruct (Pred_source _ _ _ Hp) as (e & He & Hsrc).
      apply elem_of_cenv_names. exists k', e. split; [done|]. right.
      apply (le_source_loc_names e k Hsrc). by apply atom_loc_names.
    - exfalso. exact (Hf a0 k' e (entry_LetlocAt t a0 lab k' e Hla Hle) eq_refl).
  Qed.

  (** A link into a key bound at [a]: its binder's own entry, whose argument
      is free or bound by a binder strictly enclosing [a]. *)
  Lemma link_bound a k k' : Binds t a (loc_atom k') → CLink t k k' →
    FreeAtom t (loc_atom k) ∨ ∃ aB, Binds t aB (loc_atom k) ∧ length aB < length a.
  Proof.
    intros HB Hl. destruct (link_cases k k' Hl) as [Hp|(a0 & lab & e & Hla & Hle & Hsrc)].
    - (* a root entry's key is free *)
      exfalso. apply (Binds_not_free t a (loc_atom k') HB). apply root_free_atom.
      destruct (Pred_source _ _ _ Hp) as (e & He & _). exact (cenv_key_atom C0 k' e He).
    - destruct HB as (labB & l & le & HlB & HeB & Hat).
      assert (a0 = a) as -> by exact (letloc_unique a0 t s a lab labB k' e l le Hv HE Hs Hsc Hla Hle HlB HeB
        (eq_sym Hat)).
      destruct (binds_or_free t (loc_atom k)) as [(aB & HB')|Hf]; [right|by left].
      exists aB. split; [done|]. pose proof HB' as (labK & lK & leK & HlK & HeK & HatK).
      (* the argument is among the recording binder's own names *)
      assert (Hown : own_names lab (NAtom (loc_atom lK))).
      { destruct (letloc_entry_subj _ _ _ Hle) as [e2 Hs2]. exists (SExp (ELetLoc k' e e2)). split; [done|]. simpl.
        apply elem_of_cons. right. apply (le_source_loc_names e k Hsrc). rewrite HatK. by apply atom_loc_names. }
      destruct (scope_own aB t s labK lK leK a lab Hv HE Hs Hsc HlK HeK Hla Hown) as [r ->].
      rewrite length_app. simpl. lia.
  Qed.

  Context (St : Store) (M : MEnv) (Θ : Theta).
  Context (Hwf : WfDecl DD) (Hwo : WriteOnce St) (HM : MWF DD Θ M) (Hcr : CReal DD Θ St C0 M).

  (** Free keys: by [μ], the inner component. *)
  Lemma free_acc_aux n : ∀ k c τ, FreeAtom t (loc_atom k) → MRes DD Θ M k c → TyAt DD Θ (loc_pos k) τ →
    path_rank DD τ c < n → Acc (CLink t) k.
  Proof.
    induction n as [|n IH]; intros k c τ Hf Hc Hτ Hlt; [lia|]. constructor. intros k0 Hl.
    destruct (link_free k0 k Hf Hl) as [Hp Hf0].
    destruct (Pred_resolved St C0 M k0 k Hcr Hp) as [[c0 Hc0] _].
    pose proof (creal_rank_lt St C0 M k0 k τ c0 c Hwf HM Hwo Hcr Hp Hτ Hc0 Hc) as Hr.
    apply (IH k0 c0 τ Hf0 Hc0); [by rewrite (proj1 Hp)|lia].
  Qed.

  Lemma free_acc k : FreeAtom t (loc_atom k) → Acc (CLink t) k.
  Proof.
    intros Hf. constructor. intros k0 Hl. destruct (link_free k0 k Hf Hl) as [Hp Hf0].
    destruct (Pred_resolved St C0 M k0 k Hcr Hp) as [[c0 Hc0] [c Hc]].
    destruct (MRes_TyAt M k c (proj1 HM) Hc) as (τ & Hτ & _).
    pose proof (creal_rank_lt St C0 M k0 k τ c0 c Hwf HM Hwo Hcr Hp Hτ Hc0 Hc) as Hr.
    apply (free_acc_aux (path_rank DD τ c) k0 c0 τ Hf0 Hc0); [by rewrite (proj1 Hp)|done].
  Qed.

  (** Bound keys: by the binder's depth, the outer component. *)
  Lemma bound_acc n : ∀ a k, Binds t a (loc_atom k) → length a < n → Acc (CLink t) k.
  Proof.
    induction n as [|n IH]; intros a k HB Hlt; [lia|]. constructor. intros k0 Hl.
    destruct (link_bound a k0 k HB Hl) as [Hf|(aB & HB' & Hlt')]; [by apply free_acc|].
    apply (IH aB k0 HB'). lia.
  Qed.

  (** The links of [t]'s judgments are well founded. *)
  Theorem link_wf : well_founded (CLink t).
  Proof.
    intros k. destruct (binds_or_free t (loc_atom k)) as [(a & HB)|Hf]; [|by apply free_acc].
    exact (bound_acc (S (length a)) a k HB ltac:(lia)).
  Qed.
End links.

(** ** A constructor's chain (step D) *)

(** A T-DataConstructor's own [C] links its destination to each of its
    chain locations: field links, the [advanceTags] entry, the [after]
    chain. *)
Lemma data_chain {DD : Decls} τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K l args tyc Ac' Nc' Uc' tt a :
  Rule_Data DD τs Ls Ls' (MkEJ Θc (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) (EData K l args) tyc (MkAlCtx Ac' Nc' Uc')) →
  Ls' !! tt = Some a → tc (Pred Cc) l (MkLoc a (loc_pos l)).
Proof.
  intros Hr Ha. simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & D6 & D7 & D8 & D9 & _).
  set (ρ := loc_pos l) in *. set (L := loc_atom l) in *. set (m := num_factored τs (lty_ty tyc)) in *.
  (* the field links, from the destination *)
  assert (HF : ∀ jj, jj ≤ m → ∃ aj, (L :: Ls) !! jj = Some aj ∧ rtc (Pred Cc) l (MkLoc aj ρ)).
  { induction jj as [|jj IH]; intros Hjj.
    - exists L. split; [done|]. subst ρ L. destruct l. apply rtc_refl.
    - destruct (D7 (S jj) ltac:(lia) Hjj) as (aj & aj1 & τj & Hj & Hj1 & _ & HC).
      replace (S jj - 1) with jj in Hj1 by lia.
      destruct (IH ltac:(lia)) as (aj' & Hj' & Hr'). rewrite Hj' in Hj1. injection Hj1 as <-.
      exists aj. split; [done|]. eapply rtc_r; [exact Hr'|]. split; [done|]. right. right. by do 3 eexists. }
  assert (Hp : length args - m > 0) by (apply lookup_lt_Some in Ha; lia).
  destruct (D8 Hp) as (a0 & am & Ha0 & Ham & HC0).
  destruct (HF m ltac:(lia)) as (am' & Ham' & Hrm). rewrite Ham in Ham'. injection Ham' as <-.
  (* the [advanceTags] entry, then the [after] chain *)
  assert (HT : ∀ k, k < length args - m → ∃ ak, Ls' !! k = Some ak ∧ tc (Pred Cc) l (MkLoc ak ρ)).
  { induction k as [|k IH]; intros Hk.
    - exists a0. split; [done|]. eapply tc_rtc_l; [exact Hrm|]. apply tc_once. split; [done|]. left. by eexists.
    - destruct (D9 (S k) ltac:(lia) ltac:(lia)) as (ak & ak1 & Hk1 & Hk0 & HC).
      replace (S k - 1) with k in Hk0 by lia.
      destruct (IH ltac:(lia)) as (ak' & Hk' & Ht). rewrite Hk' in Hk0. injection Hk0 as <-.
      exists ak. split; [done|]. eapply tc_r; [exact Ht|]. split; [done|]. right. left. by eexists. }
  destruct (HT tt ltac:(apply lookup_lt_Some in Ha; lia)) as (ak & Hak & Ht). rewrite Ha in Hak.
  injection Hak as <-. exact Ht.
Qed.

Section chain.
  Context {DD : Decls} {FD : list FunDecl}.

  (** ** Value premises *)

  (** A value premise is read at its parent's input [U]. *)
  Lemma valprem_in lab ks i k :
    TValid DD FD (RNode lab ks) → ks !! i = Some k → child_role lab i = RoleValuePrem →
    ∃ j Θk Gk Ωk τk Ωk', lconcl lab = JExp j ∧ JStat (tconcl k) = Some (Θk, Gk, Ωk, τk, Ωk') ∧
      ac_U Ωk = ac_U (ej_in j).
  Proof.
    intros Hv Hk Hrole. shapes Hv; unfold child_role in Hrole; simpl in Hrole; try discriminate; try (case_decide; discriminate).
    - (* T-App *)
      apply adequacy_App in Hv as (_ & Hlen & Hks).
      destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hvi Hk) as (_ & a & l' & _ & _ & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & HU & _).
      eexists _, _, Gk, (MkAlCtx Ak Nk Uk), _, Ok. split_and!; [done|by rewrite Hc|done].
    - (* T-DataConstructor *)
      apply adequacy_Data in Hv as (_ & Hlen & Hks).
      destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hvi Hk) as (_ & H1 & H2).
      assert (Hp : ∃ tk, ExpPrem Θ0 (eq G0) (AEnvEq (ac_A Ω0)) (eq (ac_N Ω0)) (eq (ac_U Ω0)) (EVal v) tk
        (AlCtxEq Ω0) (tconcl k)).
      { destruct (decide (i < num_factored τs (lty_ty t0))) as [Hlt|Hge].
        - destruct (H1 Hlt) as (τj & _ & Hp). by eexists.
        - destruct (H2 ltac:(lia)) as (a & _ & Hp). by eexists. }
      destruct Hp as [tk Hp].
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & HU & _).
      eexists _, _, Gk, (MkAlCtx Ak Nk Uk), _, Ok. split_and!; [done|by rewrite Hc|done].
    - (* T-Case's scrutinee *)
      case_decide as Hi; [subst i|discriminate].
      apply adequacy_Case in Hv as (_ & _ & (k0 & Hk0 & _ & Hp) & _). rewrite Hk in Hk0. injection Hk0 as <-.
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & HU & _).
      eexists _, _, Gk, (MkAlCtx Ak Nk Uk), _, Ok. split_and!; [done|by rewrite Hc|done].
  Qed.

  (** A judgment with no boundaries has its parent's input [U], at a parent
      with boundaries. *)
  Lemma valprem_in_at t p lab Θj Gj Ωj τj Ωj' :
    TValid DD FD t → ExpClause (tconcl t) → label_at t p = Some lab →
    JStat (lconcl lab) = Some (Θj, Gj, Ωj, τj, Ωj') → ¬ HasBnd t p →
    ∃ q, HasBnd t q ∧ BU t (MkBnd q SIn) = ac_U Ωj.
  Proof.
    intros Hv HE Hl HJ Hnb. destruct p as [|i q _] using rev_ind; [by destruct Hnb; apply HasBnd_root|].
    unfold label_at in Hl. rewrite subtree_at_snoc in Hl.
    destruct (subtree_at t q) as [s|] eqn:Hs; simpl in Hl; [|done].
    destruct (rkids s !! i) as [k|] eqn:Hk; simpl in Hl; [|done]. injection Hl as Hl.
    assert (Hsk : subtree_at t (q ++ [i]) = Some k) by (rewrite subtree_at_snoc, Hs; done).
    pose proof (expclause_sub _ t k Hv HE Hsk) as HEk.
    assert (Hrole : child_role (rlabel s) i = RoleValuePrem).
    { destruct (decide (child_role (rlabel s) i = RoleValuePrem)) as [?|Hne]; [done|]. exfalso. apply Hnb. split.
      - exists (rlabel k). split; [unfold label_at; by rewrite Hsk|exact HEk].
      - rewrite role_at_snoc. unfold label_at. rewrite Hs. simpl. intros [= ?]. done. }
    destruct s as [labs ks]. simpl in Hk, Hrole.
    destruct (valprem_in labs ks i k (TValid_subtree _ _ _ Hv Hs) Hk Hrole)
      as (j & Θk & Gk & Ωk & τk & Ωk' & Hlj & HJk & HU).
    unfold tconcl in HJk. rewrite Hl, HJ in HJk. injection HJk as <- <- <- <- <-.
    assert (HJq : JStat (tconcl (RNode labs ks)) = Some (ej_theta j, ej_ty j, ej_in j, ej_t j, ej_out j))
      by (unfold tconcl; simpl; by rewrite Hlj).
    exists q. split.
    - pose proof (valprem_out labs ks i k (TValid_subtree _ _ _ Hv Hs) Hk Hrole) as (j' & _ & _ & _ & _ & _ & Hlj'
        & Hnv & _). rewrite Hlj in Hlj'. injection Hlj' as <-.
      apply (HasBnd_nonval t q labs j Hv); [unfold label_at; by rewrite Hs|done|done].
    - rewrite (BU_at t q _ SIn _ _ _ _ _ Hs HJq). simpl. by rewrite HU.
  Qed.

  (** ** No member in [U] (steps A and E) *)

  (** The core: no member of [l0]'s succession stands in [U] at any boundary
      of [t], for [l0] at [ρ0.κ], an arbitrary key [κ]. *)
  Theorem chain_core t Θ G Ω τ Ω' s St M l0 ρ0 κ :
    WfDecl DD → WriteOnce St → MWF DD Θ M → CReal DD Θ St (tc_C G) M →
    TValid DD FD t → ClauseComplete t → JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') →
    jsubj (tconcl t) = Some s → s_scope s →
    (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
    loc_pos l0 = pos_extend ρ0 [κ] →
    (∀ l c, ConsSucc DD t l0 l → Consumes t c l → MkLoc (loc_atom l) ρ0 ∉ BN t (MkBnd c SIn)) →
    ∀ l, ConsSucc DD t l0 l → ∀ b, BndIn t b → l ∉ BU t b.
  Proof.
    intros Hwf Hwo HM Hcr Hv Hcc Hj Hs Hsc Hout Hl0 Hhyp.
    assert (HE : ExpClause (tconcl t)) by (exact (JStat_ExpClause _ _ _ _ _ _ Hj)).
    assert (H0 : JC (tconcl t) = Some (tc_C G)) by (exact (JC_JStat _ _ _ _ _ _ Hj)).
    assert (Hout' : ∀ y, y ∈ BU t (MkBnd [] SOut) → pos_path (loc_pos y) = []).
    { intros y Hy. rewrite (BU_root_out t Θ G Ω τ Ω' Hj) in Hy. by apply Hout. }
    intros l Hl. pose proof (Acc_tc _ l (link_wf t (tc_C G) s Hv HE H0 Hs Hsc St M Θ Hwf Hwo HM Hcr l)) as Hacc.
    revert Hl. induction Hacc as [x _ IH]. intros Hx b Hb HxU.
    pose proof (ConsSucc_pos DD t l0 x Hx) as Hxpos. rewrite Hl0 in Hxpos.
    (* a branch through [b] *)
    destruct (proj1 (comparable_iff_branch t b b) (Comparable_refl t b Hb)) as (S & HS & HbS & _).
    pose proof HS as [[HSin _] _].
    assert (Hpath : pos_path (loc_pos x) ≠ []).
    { rewrite Hxpos. simpl. intros Hn. apply app_eq_nil in Hn as [_ ?]. done. }
    assert (Hxr : x ∉ BU t (MkBnd [] SOut)) by (intros Hin; by apply Hpath, Hout').
    (* the first consumer after [b] (cor:claim-removal-reader-first) *)
    destruct (cor_claim_removal_reader_first (DD := DD) (FD := FD) t S b x Hv Hcc HE HS HbS HxU Hxr (or_intror Hpath))
      as (c & (Hcons & _ & HcoS) & _).
    pose proof (Hhyp x c Hx Hcons) as Hno. pose proof Hcons as Hcons0.
    destruct Hcons as ((sc & τs & Ls & Ls' & Hsub & Hrc) & Hxin & Hxout).
    pose proof (TValid_subtree _ _ _ Hv Hsub) as Hvc. destruct sc as [labc ksc]. simpl in Hrc.
    destruct (data_label labc ksc τs Ls Ls' Hvc Hrc) as (Θ0 & [Γc Σc Cc] & [Ac Nc Uc] & K & lC & args & τC
      & [Ac' Nc' Uc'] & ->).
    pose proof Hvc as Hvc'. apply adequacy_Data in Hvc' as (Hrd & _).
    assert (HJc : JStat (tconcl (RNode (MkTLabel (RData τs Ls Ls')
      (JExp (MkEJ Θ0 (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) (EData K lC args) τC (MkAlCtx Ac' Nc' Uc')))) ksc)) =
      Some (Θ0, MkTyCtx Γc Σc Cc, MkAlCtx Ac Nc Uc, τC, MkAlCtx Ac' Nc' Uc')) by reflexivity.
    rewrite (BU_at t c _ SIn _ _ _ _ _ Hsub HJc) in Hxin. rewrite (BU_at t c _ SOut _ _ _ _ _ Hsub HJc) in Hxout.
    simpl in Hxin, Hxout.
    rewrite (BN_at t c _ SIn _ _ _ _ _ Hsub HJc) in Hno. simpl in Hno.
    destruct (lem_claim_site DD τs Ls Ls' Θ0 Γc Σc Cc Ac Nc Uc K lC args τC Ac' Nc' Uc' x Hrd Hxin Hxout)
      as (Hsite & _ & HlN).
    destruct Hsite as [((jj & _ & _ & Hxeq) & _)|((tt & a & Hta & Hxeq & _) & _)].
    - (* the factored-field site: the destination is the member's atom at [ρ0], pending at [In(C)] *)
      apply Hno. assert (HlC : MkLoc (loc_atom x) ρ0 = lC).
      { rewrite Hxeq in Hxpos |- *. destruct lC as [aC [rC pC]], ρ0 as [r0 p0]. unfold pos_extend in Hxpos.
        simpl in *. injection Hxpos as Hr Hp. apply app_inj_tail in Hp as [Hp _]. by subst. }
      by rewrite HlC.
    - (* the self-recursive chain site: the destination is a member, in [Out(C)]'s [U], strictly below *)
      assert (Hdn : DataNode DD t c τs Ls Ls' Θ0 Γc Σc Cc Ac Nc Uc K lC args τC Ac' Nc' Uc').
      { split; [unfold label_at; by rewrite Hsub|exact Hrd]. }
      assert (Hsucc : ConsSucc DD t l0 lC).
      { apply (CSucc_step DD t l0 x c lC Hx Hcons0).
        exists τs, Ls, Ls', Θ0, Γc, Σc, Cc, Ac, Nc, Uc, K, args, τC, Ac', Nc', Uc', tt, a. done. }
      assert (HnC : nodeC t c = Some Cc) by (unfold nodeC, label_at; by rewrite Hsub).
      assert (Htc : tc (CLink t) lC x).
      { rewrite Hxeq. exact (tc_Pred_CLink t c Cc _ _ HnC (data_chain τs Ls Ls' Θ0 Γc Σc Cc Ac Nc Uc K lC args τC
          Ac' Nc' Uc' tt a Hrd Hta)). }
      assert (HlU : lC ∈ BU t (MkBnd c SOut)).
      { rewrite (BU_at t c _ SOut _ _ _ _ _ Hsub HJc). simpl.
        pose proof Hrd as Hrd'. simpl in Hrd'. destruct Hrd' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
          & _ & _ & _ & _ & _ & _ & D20). apply D20. by right. }
      exact (IH lC Htc Hsucc (MkBnd c SOut) (HSin _ HcoS) HlU).
  Qed.

  (** ** lem:stranded-chain *)

  (** lem:stranded-chain, for an expression or clause judgment, an arbitrary
      key [κ] below an arbitrary position [ρ0], and scope discipline of the
      root subject. [J] is any judgment of [t], at an actual address [p]
      (value premises included), with its own components. *)
  Theorem lem_stranded_chain_core t Θ G Ω τ Ω' s St M l0 ρ0 κ :
    WfDecl DD → WriteOnce St → MWF DD Θ M → CReal DD Θ St (tc_C G) M →
    TValid DD FD t → ClauseComplete t → JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') →
    jsubj (tconcl t) = Some s → s_scope s →
    (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
    loc_pos l0 = pos_extend ρ0 [κ] →
    (∀ l c, ConsSucc DD t l0 l → Consumes t c l → MkLoc (loc_atom l) ρ0 ∉ BN t (MkBnd c SIn)) →
    ∀ p lab Θj Gj Ωj τj Ωj', label_at t p = Some lab → JStat (lconcl lab) = Some (Θj, Gj, Ωj, τj, Ωj') →
      l0 ∉ ac_U Ωj.
  Proof.
    intros Hwf Hwo HM Hcr Hv Hcc Hj Hs Hsc Hout Hl0 Hhyp p lab Θj Gj Ωj τj Ωj' Hl HJ Hin.
    pose proof (chain_core t Θ G Ω τ Ω' s St M l0 ρ0 κ Hwf Hwo HM Hcr Hv Hcc Hj Hs Hsc Hout Hl0 Hhyp l0
      (CSucc_start DD t l0)) as Hcore.
    destruct (decide (HasBnd t p)) as [Hb|Hnb].
    - (* a judgment with boundaries: its input boundary *)
      assert (Hnj : nodeJ t p = Some (Θj, Gj, Ωj, τj, Ωj')) by (unfold nodeJ; by rewrite Hl).
      apply (Hcore (MkBnd p SIn) Hb). unfold BU. simpl. by rewrite Hnj.
    - (* a value premise: its parent's input boundary *)
      destruct (valprem_in_at t p lab Θj Gj Ωj τj Ωj' Hv (JStat_ExpClause _ _ _ _ _ _ Hj) Hl HJ Hnb)
        as (q & Hq & HU).
      apply (Hcore (MkBnd q SIn) Hq). by rewrite HU.
  Qed.
End chain.

(** lem:stranded-chain (Exclusion of a consumption succession without a
    parent pending site), at the source's hypotheses: [⊢data]; [S] a write
    log at [AllocPos(M)]; [t] a valid, clause-complete derivation of the
    expression judgment, its input [A] and [M] of their sorts at its [Θ],
    store well-formedness of its own input components with [M] and [S],
    its term under global binder uniqueness and scope discipline
    ([SinglyBoundAgainst]), its output [U] wholly at [ε]. Fix [R.π0.(K,j)]
    and [L_succ,0] at it. If no member of [L_succ,0]'s consumption
    succession has, on its own atom, [R.π0] in the input [N] of a
    T-DataConstructor of [t] consuming it, then no judgment [J] of [t] holds
    [L_succ,0] in its input [U]. Of [StoreWF] only [CReal] is read; the
    sort of [A] is not used. The source's "as in lem:stranded" also admits
    T-Pattern's clause judgment; this form states the expression judgment
    (where [SinglyBoundAgainst] is defined), and [lem_stranded_chain_core]
    covers both judgments under the clause's scope discipline. *)
Theorem lem_stranded_chain DD FD t Θ G Ω e τ Ω' St M Lb Rb R π0 K j L0 :
  WfDecl DD → WLog (AllocPos DD Θ M) St →
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
  AOfSort DD Θ (ac_A Ω) → MWF DD Θ M →
  StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St →
  SinglyBoundAgainst e FD Lb Rb →
  (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
  (∀ l c, ConsSucc DD t (MkLoc L0 (MkPos R (π0 ++ [MkKey K j]))) l → Consumes t c l →
     MkLoc (loc_atom l) (MkPos R π0) ∉ BN t (MkBnd c SIn)) →
  ∀ p lab Θj Gj Ωj τj Ωj', label_at t p = Some lab → JStat (lconcl lab) = Some (Θj, Gj, Ωj, τj, Ωj') →
    MkLoc L0 (MkPos R (π0 ++ [MkKey K j])) ∉ ac_U Ωj.
Proof.
  intros Hwf Hlog Hv Hcc Hc _ HM Hswf Hsb Hout Hhyp.
  destruct Hswf as (_ & Hcr & _).
  apply (lem_stranded_chain_core (DD := DD) (FD := FD) t Θ G Ω τ Ω' (SExp e) St M _ (MkPos R π0) (MkKey K j) Hwf
    (proj2 Hlog) HM Hcr Hv Hcc); [by rewrite Hc|by rewrite Hc|exact (SinglyBound_ScopeDisc_main _ _ _ _ Hsb)|done|done|done].
Qed.

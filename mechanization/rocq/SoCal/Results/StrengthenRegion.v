(** * Strengthening off a set of regions (lem:strengthen-region), transport

    [Q : Region → Prop] is arbitrary. A derivation at [Θ₁] is carried to one
    at any [Θ₂] agreeing with [Θ₁] outside [Q], with [Q]'s keys removed from
    every allocation environment and [Q]'s members from every consumable
    set, everything else unchanged.

    - Masks are relations ([MaskA], [MaskU], [MaskO]): [A ∖ Q] is any map
      agreeing with [A] off [Q] and undefined on [Q]. A mask is unique up to
      pointwise equality of states ([MaskA_AEnvEq]) and, for [U], up to
      equality ([MaskU_unique]), constructively: no decision on [Q] is
      used to compare two masks.
    - [SQ Q Θ₂ t t']: [t'] has [t]'s shape, rules and every component, each
      node's [Θ] being [Θ₂] followed by the [letregion] extensions above it
      (as in [Results.WorldWeaken]), and each [A], [U] (inputs, outputs, and
      the rule data T-Let's intermediate state and T-LetRegion's body
      output) a mask of [t]'s. The intermediate states are masked
      explicitly, at their own nodes.
    - [TValid_sq] (lem:strengthen-region, transport given masks): under the
      source's three hypotheses only ([StrHyp]: [Θ₂] agrees with [Θ₁] off
      [Q]; no region of [Q] occurs in the subject, free or bound; [Σ] has
      no location at [Q]), [t'] is valid. No clause-completeness, no
      well-formedness, no avoidance on [Γ], [C], [N] or [A].
    - Shape: addresses, premise order, roles and clause-completeness are
      kept ([SQ_subtree], [IsNode_sq], [role_at_sq], [ClauseComplete_sq]).

    Existence of the masks and the executable restriction are in
    [Results.StrengthenMasks]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Results.Layout Syntax Results.Syntax Names Results.Names Envs
  Results.Envs Store Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Results.OutputAtoms Results.TransportDefs Results.WorldWeaken.

(** ** Masks *)

Definition MaskA (Q : Region → Prop) (A Am : AEnv) : Prop :=
  ∀ R, (Q R → Am !! R = None) ∧ (¬ Q R → Am !! R = A !! R).

Definition MaskU (Q : Region → Prop) (U Um : LocSet) : Prop :=
  ∀ x, x ∈ Um ↔ x ∈ U ∧ ¬ Q (pos_region (loc_pos x)).

Definition MaskO (Q : Region → Prop) (Ω Ωm : AlCtx) : Prop :=
  MaskA Q (ac_A Ω) (ac_A Ωm) ∧ ac_N Ωm = ac_N Ω ∧ MaskU Q (ac_U Ω) (ac_U Ωm).

Section masks.
  Context (Q : Region → Prop).

  (** Pointwise equality of optional states is stable under double
      negation: families are compared at each path, where atoms have
      decidable equality. *)
  Lemma opt_rel_stable o1 o2 : ¬ ¬ opt_rel AStateEq o1 o2 → opt_rel AStateEq o1 o2.
  Proof.
    destruct o1 as [[|f]|], o2 as [[|g]|]; simpl; try tauto.
    intros H π. destruct (decide (f π = g π)) as [?|Hne]; [done|]. exfalso. apply H. intros Hfg. apply Hne, Hfg.
  Qed.

  Lemma opt_rel_refl (o : option AState) : opt_rel AStateEq o o.
  Proof. by destruct o as [[|f]|]. Qed.

  Lemma opt_rel_trans (o1 o2 o3 : option AState) : opt_rel AStateEq o1 o2 → opt_rel AStateEq o2 o3 → opt_rel AStateEq o1 o3.
  Proof.
    destruct o1 as [[|f]|], o2 as [[|g]|], o3 as [[|h]|]; simpl; try tauto. intros H1 H2 π. by rewrite H1, H2.
  Qed.

  Lemma opt_rel_sym (o1 o2 : option AState) : opt_rel AStateEq o1 o2 → opt_rel AStateEq o2 o1.
  Proof. destruct o1 as [[|f]|], o2 as [[|g]|]; simpl; try tauto. intros H π. by rewrite H. Qed.

  (** Masks of pointwise-equal environments are pointwise equal; in
      particular a mask is unique up to [AEnvEq]. *)
  Lemma MaskA_AEnvEq A B Am Bm : MaskA Q A Am → MaskA Q B Bm → AEnvEq A B → AEnvEq Am Bm.
  Proof.
    intros HA HB HAB R. apply opt_rel_stable. intros Hn. apply (nn_lem (Q R)). intros [HQ|HQ]; apply Hn.
    - rewrite (proj1 (HA R) HQ), (proj1 (HB R) HQ). done.
    - rewrite (proj2 (HA R) HQ), (proj2 (HB R) HQ). apply HAB.
  Qed.

  Lemma MaskU_unique U Um Um' : MaskU Q U Um → MaskU Q U Um' → Um = Um'.
  Proof. intros H H'. apply set_eq. intros x. by rewrite (H x), (H' x). Qed.

  Lemma MaskU_sub U Um x : MaskU Q U Um → x ∈ Um → x ∈ U.
  Proof. intros H Hx. by apply H in Hx as [? _]. Qed.

  Lemma MaskU_keep U Um x : MaskU Q U Um → ¬ Q (pos_region (loc_pos x)) → x ∈ U → x ∈ Um.
  Proof. intros H HQ Hx. by apply H. Qed.

  Lemma MaskA_keep A Am R : MaskA Q A Am → ¬ Q R → Am !! R = A !! R.
  Proof. intros H HQ. by apply H. Qed.

  Lemma MaskO_AlCtxEq Ω O Ωm Om : MaskO Q Ω Ωm → MaskO Q O Om → AlCtxEq Ω O → AlCtxEq Ωm Om.
  Proof.
    intros (HA1 & HN1 & HU1) (HA2 & HN2 & HU2) (HA & HN & HU). split_and!.
    - by eapply MaskA_AEnvEq.
    - by rewrite HN1, HN2.
    - rewrite HU in HU1. by eapply MaskU_unique.
  Qed.

  (** Masking commutes with an update at a region outside [Q]. *)
  Lemma MaskA_insert_eq A Am B Bm R s :
    MaskA Q A Am → MaskA Q B Bm → ¬ Q R → AEnvEq (<[R := s]> A) B → AEnvEq (<[R := s]> Am) Bm.
  Proof.
    intros HA HB HR HAB R0. destruct (decide (R0 = R)) as [->|Hne].
    - rewrite lookup_insert, (MaskA_keep B Bm R HB HR). specialize (HAB R). by rewrite lookup_insert in HAB.
    - rewrite lookup_insert_ne by done. specialize (HAB R0). rewrite lookup_insert_ne in HAB by done.
      apply opt_rel_stable. intros Hn. apply (nn_lem (Q R0)). intros [HQ|HQ]; apply Hn.
      + rewrite (proj1 (HA R0) HQ), (proj1 (HB R0) HQ). done.
      + rewrite (proj2 (HA R0) HQ), (proj2 (HB R0) HQ). done.
  Qed.

  Lemma MaskA_delete A Am R : MaskA Q A Am → MaskA Q (delete R A) (delete R Am).
  Proof.
    intros H R0. destruct (decide (R0 = R)) as [->|Hne].
    - rewrite !lookup_delete. done.
    - rewrite !lookup_delete_ne by done. apply H.
  Qed.

  Lemma AFresh_mask a A Am : MaskA Q A Am → AFresh a A → AFresh a Am.
  Proof.
    intros H Hf (R & s & Hs & Ho). apply (nn_lem (Q R)). intros [HQ|HQ].
    - rewrite (proj1 (H R) HQ) in Hs. discriminate.
    - apply Hf. exists R, s. split; [|done]. by rewrite <-(proj2 (H R) HQ).
  Qed.

  Lemma Fresh_locset_mask a U Um : MaskU Q U Um → Fresh a (locset_names U) → Fresh a (locset_names Um).
  Proof.
    intros H Hf Ha. apply Hf. apply elem_of_locset_names in Ha as (x & Hx & Ha).
    apply elem_of_locset_names. exists x. split; [by eapply MaskU_sub|done].
  Qed.

  Lemma FreshCtx_mask a G Ω Ωm : MaskO Q Ω Ωm → FreshCtx a G Ω → FreshCtx a G Ωm.
  Proof.
    destruct Ω as [A N U], Ωm as [Am Nm Um]. intros (HA & HN & HU) (H1 & H2 & H3 & H4 & H5 & H6). simpl in *. subst Nm.
    unfold FreshCtx. simpl. split_and!; try done; [by eapply AFresh_mask|by eapply Fresh_locset_mask].
  Qed.

  (** The environment operations at a region outside [Q], read at
      environments agreeing there. *)
  Context (DD : Decls).

  Lemma Observe_mask Θ1 Θ2 A Am R π o :
    MaskA Q A Am → ¬ Q R → Θ2 !! R = Θ1 !! R → Observe DD Θ1 A R π o → Observe DD Θ2 Am R π o.
  Proof.
    intros HA HR HΘ Ho. unfold Observe in *. rewrite HΘ, (MaskA_keep _ _ _ HA HR). done.
  Qed.

  Lemma a_start_mask Θ1 Θ2 A Am R L A1 A1m :
    MaskA Q A Am → MaskA Q A1 A1m → ¬ Q R → Θ2 !! R = Θ1 !! R →
    opt_rel AEnvEq (a_start DD Θ1 A R L) (Some A1) → opt_rel AEnvEq (a_start DD Θ2 Am R L) (Some A1m).
  Proof.
    intros HA HA1 HR HΘ. unfold a_start. rewrite HΘ. destruct (Θ1 !! R) as [τR|]; simpl; [|done].
    by apply MaskA_insert_eq.
  Qed.

  Lemma a_point_mask Θ1 Θ2 A Am R π L A1 A1m :
    MaskA Q A Am → MaskA Q A1 A1m → ¬ Q R → Θ2 !! R = Θ1 !! R →
    opt_rel AEnvEq (a_point DD Θ1 A R π L) (Some A1) → opt_rel AEnvEq (a_point DD Θ2 Am R π L) (Some A1m).
  Proof.
    intros HA HA1 HR HΘ. unfold a_point. rewrite HΘ, (MaskA_keep _ _ _ HA HR).
    destruct (Θ1 !! R) as [τR|]; simpl; [|done]. destruct (decide _); [|done].
    destruct (A !! R) as [[|f]|]; simpl; try done. by apply MaskA_insert_eq.
  Qed.

  Lemma a_desc_mask Θ1 Θ2 A Am R π L A1 A1m :
    MaskA Q A Am → MaskA Q A1 A1m → ¬ Q R → Θ2 !! R = Θ1 !! R →
    opt_rel AEnvEq (a_desc DD Θ1 A R π L) (Some A1) → opt_rel AEnvEq (a_desc DD Θ2 Am R π L) (Some A1m).
  Proof.
    intros HA HA1 HR HΘ. unfold a_desc. rewrite HΘ, (MaskA_keep _ _ _ HA HR).
    destruct (Θ1 !! R) as [τR|]; simpl; [|done]. destruct (decide _); [|done].
    destruct (A !! R) as [[|f]|]; simpl; try done. by apply MaskA_insert_eq.
  Qed.

  Lemma a_insert_mask A Am R A1 A1m :
    MaskA Q A Am → MaskA Q A1 A1m → ¬ Q R →
    opt_rel AEnvEq (a_insert A R) (Some A1) → opt_rel AEnvEq (a_insert Am R) (Some A1m).
  Proof.
    intros HA HA1 HR. unfold a_insert. rewrite (MaskA_keep _ _ _ HA HR).
    destruct (A !! R); simpl; [done|]. by apply MaskA_insert_eq.
  Qed.
End masks.

(** ** The related derivation *)

(** A judgment read at [Θ'] with its allocation contexts masked. *)
Definition MaskJ (Q : Region → Prop) (Θ' : Theta) (J J' : Judg) : Prop :=
  match J, J' with
  | JExp (MkEJ _ G Ω e t Ω'), JExp (MkEJ Θc Gc Ωc ec tc Ωc') =>
      Θc = Θ' ∧ Gc = G ∧ MaskO Q Ω Ωc ∧ ec = e ∧ tc = t ∧ MaskO Q Ω' Ωc'
  | JPat (MkPJ _ s G Ω p t Ω'), JPat (MkPJ Θc sc Gc Ωc pc tc Ωc') =>
      Θc = Θ' ∧ sc = s ∧ Gc = G ∧ MaskO Q Ω Ωc ∧ pc = p ∧ tc = t ∧ MaskO Q Ω' Ωc'
  | JFun (MkFJ _ fd), JFun (MkFJ Θc fdc) => Θc = Θ' ∧ fdc = fd
  | JProg (MkPrJ _ P t Ω'), JProg (MkPrJ Θc Pc tc Ωc') => Θc = Θ' ∧ Pc = P ∧ tc = t ∧ Ωc' = Ω'
  | _, _ => False
  end.

(** Rule data masked: T-Let's intermediate state, T-LetRegion's body
    output; every other rule's data unchanged. *)
Definition MaskR (Q : Region → Prop) (r r' : TRule) : Prop :=
  match r, r' with
  | RLet mid, RLet mid' => MaskO Q mid mid'
  | RLetRegion A2 U2, RLetRegion A2' U2' => MaskA Q A2 A2' ∧ MaskU Q U2 U2'
  | RLet _, _ | RLetRegion _ _, _ => False
  | _, _ => r' = r
  end.

Fixpoint SQ (Q : Region → Prop) (Θ' : Theta) (t t' : rtree TLabel) {struct t} : Prop :=
  match t, t' with
  | RNode lab ks, RNode lab' ks' =>
      MaskR Q (lrule lab) (lrule lab') ∧ MaskJ Q Θ' (lconcl lab) (lconcl lab') ∧
      (fix go (ks ks' : list (rtree TLabel)) : Prop :=
         match ks, ks' with
         | [], [] => True
         | k :: ks0, k' :: ks0' => SQ Q (ins_all (lr_here lab) Θ') k k' ∧ go ks0 ks0'
         | _, _ => False
         end) ks ks'
  end.

Lemma SQ_node Q Θ' lab ks lab' ks' :
  SQ Q Θ' (RNode lab ks) (RNode lab' ks') ↔
  MaskR Q (lrule lab) (lrule lab') ∧ MaskJ Q Θ' (lconcl lab) (lconcl lab') ∧
  Forall2 (SQ Q (ins_all (lr_here lab) Θ')) ks ks'.
Proof.
  simpl. apply and_iff_compat_l, and_iff_compat_l. revert ks'. induction ks as [|k ks IH]; intros [|k' ks'].
  - split; [constructor|done].
  - split; [done|intros H; inversion H].
  - split; [done|intros H; inversion H].
  - rewrite Forall2_cons, <-IH. done.
Qed.

Lemma SQ_root Q Θ' t t' : SQ Q Θ' t t' → MaskR Q (lrule (rlabel t)) (lrule (rlabel t')) ∧ MaskJ Q Θ' (tconcl t) (tconcl t').
Proof. destruct t, t'. intros (H1 & H2 & _)%SQ_node. done. Qed.

(** The source's hypotheses, at a judgment. *)
Definition subj_names (J : Judg) : list Name :=
  match J with JExp j => expr_names (ej_e j) | JPat j => pat_names (pj_pat j) | _ => [] end.

Definition subj_Sigma (J : Judg) : LocSet :=
  match J with JExp j => tc_S (ej_ty j) | JPat j => tc_S (pj_ty j) | _ => ∅ end.

Definition StrHyp (Q : Region → Prop) (Θ1 Θ2 : Theta) (J : Judg) : Prop :=
  (∀ R, ¬ Q R → Θ2 !! R = Θ1 !! R) ∧
  (∀ R, Q R → NRegion R ∉ subj_names J) ∧
  (∀ l, l ∈ subj_Sigma J → ¬ Q (pos_region (loc_pos l))) ∧
  IsExpOrPat J.

(** ** Premises *)

Section prems.
  Context (Q : Region → Prop).

  Lemma ExpPrem_sq Θ Θ' PG PA PN PU e t PO c c' (PA' : AEnv → Prop) (PN' : LocSet → Prop) (PU' : LocSet → Prop)
      (PO' : AlCtx → Prop) :
    ExpPrem Θ PG PA PN PU e t PO c → MaskJ Q Θ' c c' →
    (∀ A Am, PA A → MaskA Q A Am → PA' Am) → (∀ N, PN N → PN' N) → (∀ U Um, PU U → MaskU Q U Um → PU' Um) →
    (∀ O Om, PO O → MaskO Q O Om → PO' Om) → ExpPrem Θ' PG PA' PN' PU' e t PO' c'.
  Proof.
    destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done.
    destruct c' as [[Θc' Gc' [Ac' Nc' Uc'] ec' tc' Oc']|[]|[]|[]]; simpl; try done.
    intros (-> & HG & HA & HN & HU & -> & -> & HO) (-> & -> & (HAm & HNm & HUm) & -> & -> & HOm) H1 H2 H3 H4.
    simpl in *. subst Nc'. split_and!; eauto.
  Qed.

  Lemma PatPrem_sq Θ Θ' s PG PA PN PU p t PO c c' (PA' : AEnv → Prop) (PU' : LocSet → Prop) (PO' : AlCtx → Prop) :
    PatPrem Θ s PG PA PN PU p t PO c → MaskJ Q Θ' c c' →
    (∀ A Am, PA A → MaskA Q A Am → PA' Am) → (∀ U Um, PU U → MaskU Q U Um → PU' Um) →
    (∀ O Om, PO O → MaskO Q O Om → PO' Om) → PatPrem Θ' s PG PA' PN PU' p t PO' c'.
  Proof.
    destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done.
    destruct c' as [[]|[Θc' sc' Gc' [Ac' Nc' Uc'] pc' tc' Oc']|[]|[]]; simpl; try done.
    intros (-> & -> & HG & HA & HN & HU & -> & -> & HO) (-> & -> & -> & (HAm & HNm & HUm) & -> & -> & HOm) H1 H2 H3.
    simpl in *. subst Nc'. split_and!; eauto.
  Qed.

  (** The usual premise components: [A] up to [AEnvEq], [U] exact, the
      output up to [AlCtxEq]. *)
  Lemma pa_eq A Am : MaskA Q A Am → ∀ B Bm, AEnvEq A B → MaskA Q B Bm → AEnvEq Am Bm.
  Proof. intros HA B Bm HAB HB. by eapply MaskA_AEnvEq. Qed.

  Lemma pu_eq U Um : MaskU Q U Um → ∀ V Vm, U = V → MaskU Q V Vm → Um = Vm.
  Proof. intros HU V Vm <- HV. by eapply MaskU_unique. Qed.

  Lemma po_eq Ω Ωm : MaskO Q Ω Ωm → ∀ O Om, AlCtxEq Ω O → MaskO Q O Om → AlCtxEq Ωm Om.
  Proof. intros HΩ O Om HO HOm. by eapply MaskO_AlCtxEq. Qed.

  Lemma ExpPrem_sq_theta Θ (PG : TyCtx → Prop) (PA : AEnv → Prop) (PN PU : LocSet → Prop) e t (PO : AlCtx → Prop) c :
    ExpPrem Θ PG PA PN PU e t PO c → judg_theta c = Θ ∧ subj_names c = expr_names e ∧ IsExpOrPat c.
  Proof. destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done. by intros (-> & _ & _ & _ & _ & -> & _). Qed.

  Lemma PatPrem_sq_theta Θ s (PG : TyCtx → Prop) (PA : AEnv → Prop) (PN PU : LocSet → Prop) p t (PO : AlCtx → Prop) c :
    PatPrem Θ s PG PA PN PU p t PO c → judg_theta c = Θ ∧ subj_names c = pat_names p ∧ IsExpOrPat c.
  Proof. destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done. by intros (-> & -> & _ & _ & _ & _ & -> & _). Qed.

  Lemma ExpPrem_Sigma Θ (PA : AEnv → Prop) (PN PU : LocSet → Prop) e t (PO : AlCtx → Prop) c G :
    ExpPrem Θ (eq G) PA PN PU e t PO c → subj_Sigma c = tc_S G.
  Proof. destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done. by intros (_ & <- & _). Qed.

  Lemma PatPrem_Sigma Θ s (PA : AEnv → Prop) (PN PU : LocSet → Prop) p t (PO : AlCtx → Prop) c G :
    PatPrem Θ s (eq G) PA PN PU p t PO c → subj_Sigma c = tc_S G.
  Proof. destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done. by intros (_ & _ & <- & _). Qed.

  (** A premise's hypotheses, from the conclusion's: the same [Θ]s (or both
      extended by the same binder), a part of the subject, and [Σ] extended
      at most by locations the subject writes. *)
  Lemma StrHyp_child Θ1 Θ2 (ns : list Name) (Σ : LocSet) J :
    (∀ R, ¬ Q R → Θ2 !! R = Θ1 !! R) → (∀ R, Q R → NRegion R ∉ ns) →
    (∀ l, l ∈ Σ → ¬ Q (pos_region (loc_pos l))) →
    judg_theta J = Θ1 → subj_names J ⊆ ns → (∀ l, l ∈ subj_Sigma J → l ∈ Σ ∨ NRegion (pos_region (loc_pos l)) ∈ ns) →
    IsExpOrPat J → StrHyp Q (judg_theta J) Θ2 J.
  Proof.
    intros HΘ HN HS <- Hsub HSig HE. split_and!; [done| | |done].
    - intros R HR Hin. apply (HN R HR). by apply Hsub.
    - intros l Hl HQ. destruct (HSig l Hl) as [Hl'|Hl']; [by apply (HS l Hl')|by apply (HN _ HQ)].
  Qed.
End prems.

Lemma ins_all_one R τ Θ : ins_all [(R, τ)] Θ = <[R := τ]> Θ.
Proof. done. Qed.

Lemma agree_insert (Q : Region → Prop) (Θ1 Θ2 : Theta) R τ :
  (∀ R0, ¬ Q R0 → Θ2 !! R0 = Θ1 !! R0) → ∀ R0, ¬ Q R0 → <[R := τ]> Θ2 !! R0 = <[R := τ]> Θ1 !! R0.
Proof.
  intros H R0 HR0. destruct (decide (R0 = R)) as [->|Hne]; [by rewrite !lookup_insert|].
  rewrite !lookup_insert_ne by done. by apply H.
Qed.

Lemma NRegion_loc_names l : NRegion (pos_region (loc_pos l)) ∈ loc_names l.
Proof. unfold loc_names, pos_names. set_solver. Qed.

Lemma NRegion_lty_names t : NRegion (pos_region (loc_pos (lty_loc t))) ∈ lty_names t.
Proof. destruct t as [τ l]. unfold lty_names. simpl. pose proof (NRegion_loc_names l). set_solver. Qed.

Lemma mjoin_fmap_mem {X Y} (f : X → list Y) (l : list X) x y : x ∈ l → y ∈ f x → y ∈ mjoin (f <$> l).
Proof. intros Hx Hy. apply elem_of_list_join. exists (f x). split; [done|]. by apply elem_of_list_fmap_1. Qed.

Lemma bind_locs_inv Σ bs l : l ∈ bind_locs Σ bs → l ∈ Σ ∨ ∃ b, b ∈ bs ∧ l = lty_loc b.2.
Proof.
  unfold bind_locs. rewrite elem_of_union, elem_of_list_to_set, elem_of_list_fmap.
  intros [?|(b & -> & Hb)]; [by left|right; by exists b].
Qed.

Lemma pat_names_binder K bs e b : b ∈ bs → lty_names b.2 ⊆ pat_names (PClause K bs e).
Proof.
  intros Hb n Hn. cbn [pat_names]. apply elem_of_app. left. apply elem_of_list_join.
  exists (NVar b.1 :: lty_names b.2). split; [set_solver|]. apply elem_of_list_fmap. by exists b.
Qed.

(** ** Validity (lem:strengthen-region, transport given masks) *)

Section valid_sq.
  Context (DD : Decls) (FD : list FunDecl) (Q : Region → Prop).

  Ltac notQ HN := intros ?HQ; eapply HN; [eassumption|]; cbn [expr_names pat_names locexpr_names]; try set_solver.

  Theorem TValid_sq t : ∀ Θ2 t', TValid DD FD t → SQ Q Θ2 t t' →
    StrHyp Q (judg_theta (tconcl t)) Θ2 (tconcl t) → TValid DD FD t'.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Θ2 [lab' ks'] Hv Hsq HS.
    apply SQ_node in Hsq as (HR & HJ & Hks).
    assert (IHk : ∀ k k' Θk, k ∈ ks → TValid DD FD k → SQ Q Θk k k' →
      StrHyp Q (judg_theta (tconcl k)) Θk (tconcl k) → TValid DD FD k').
    { intros k k' Θk Hk. rewrite Forall_forall in IH. by apply IH. }
    assert (Hlen : length ks' = length ks) by (symmetry; by eapply Forall2_length).
    destruct lab' as [r' J']. cbn [lrule lconcl] in HR, HJ.
    destruct HS as (HΘ & HN & HSig & HE). cbn [tconcl rlabel] in HΘ, HN, HSig, HE.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      destruct j as [Θ G Ω e τ Ω']. simpl in HR. subst r'.
      destruct J' as [[Θc Gc Ωc ec τc Ωc']|[]|[]|[]]; simpl in HJ; try done.
      destruct HJ as (-> & -> & HΩ & -> & -> & HΩ').
      apply adequacy_Var in Hv as [Hr ->]. apply Forall2_nil_inv_l in Hks as ->.
      apply adequacy_Var. split; [|done]. destruct e as [[z|l]| | | | | |]; try done. destruct G as [Γ Σ C].
      destruct Hr as (Hz & HSm & HT & HAl). simpl in *. split_and!; [done|done| |by eapply MaskO_AlCtxEq].
      apply (TyAt_agree _ _ Θ); [apply HΘ, (HSig _ HSm)|done].
    - (* T-Concrete-Loc *)
      destruct j as [Θ G Ω e τ Ω']. simpl in HR. subst r'.
      destruct J' as [[Θc Gc Ωc ec τc Ωc']|[]|[]|[]]; simpl in HJ; try done.
      destruct HJ as (-> & -> & HΩ & -> & -> & HΩ').
      apply adequacy_ConcLoc in Hv as [Hr ->]. apply Forall2_nil_inv_l in Hks as ->.
      apply adequacy_ConcLoc. split; [|done]. destruct e as [[z|l]| | | | | |]; try done. destruct G as [Γ Σ C].
      destruct Hr as (Hl & HSm & HT & HAl). simpl in *. split_and!; [done|done| |by eapply MaskO_AlCtxEq].
      apply (TyAt_agree _ _ Θ); [apply HΘ, (HSig _ HSm)|done].
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & fn & locs & args & τ & [A' N' U'] & ->).
      simpl in HR. subst r'.
      destruct J' as [[Θc Gc [Am Nm Um] ec τc [A'm N'm U'm]]|[]|[]|[]]; simpl in HJ; try done.
      destruct HJ as (-> & -> & (HAm & HNm & HUm) & -> & -> & (HA'm & HN'm & HU'm)). simpl in *. subst Nm N'm.
      apply adequacy_App in Hv as (Hr & Hlen0 & Hkids). simpl in Hr.
      destruct Hr as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15).
      assert (HQl : ¬ Q (pos_region (loc_pos (lty_loc τ)))).
      { intros HQ. apply (HN _ HQ). cbn [expr_names]. apply elem_of_cons. right. apply elem_of_app. left.
        eapply mjoin_fmap_mem; [by eapply elem_of_list_lookup_2|apply NRegion_loc_names]. }
      assert (Hag := HΘ _ HQl).
      apply adequacy_App. split_and!.
      + simpl. split_and!; try done.
        * apply (TyAt_agree _ _ Θ); done.
        * by eapply Observe_mask.
        * eapply MaskA_AEnvEq; [exact HA'm|exact HAm|done].
        * apply set_eq. intros x. rewrite (HU'm x), R15, elem_of_union, elem_of_union, (HUm x), elem_of_singleton.
          split; [intros [[Hx| ->] HQ]; [by left|by right]|intros [[Hx HQ]| ->]; [split; [by left|done]|split; [by right|done]]].
      + by rewrite Hlen.
      + intros i v k' Hvi Hk'. destruct (Forall2_lookup_r _ _ _ _ _ Hks Hk') as (k & Hk & Hkk').
        destruct (Hkids i v k Hvi Hk) as (Hvk & a & l' & Ha & Hl' & Hp). cbn [lr_here lrule lconcl ins_all foldl] in Hkk'.
        destruct (ExpPrem_sq_theta _ _ _ _ _ _ _ _ _ Hp) as (Ht & Hn & HEk).
        split.
        * apply (IHk k k' Θ2); [by eapply elem_of_list_lookup_2|done|done|].
          eapply (StrHyp_child Q Θ Θ2 (expr_names (EApp fn locs args)) Σ); try done.
          -- rewrite Hn. intros n Hn'. cbn [expr_names]. apply elem_of_cons. right. apply elem_of_app. right.
             eapply mjoin_fmap_mem; [by eapply elem_of_list_lookup_2|done].
          -- intros l Hl. left. by rewrite (ExpPrem_Sigma _ _ _ _ _ _ _ _ _ Hp) in Hl.
        * exists a, l'. split_and!; [done|done|].
          eapply (ExpPrem_sq Q); [exact Hp|exact (proj2 (SQ_root _ _ _ _ Hkk'))| | | |].
          -- intros B Bm HB HBm. by eapply MaskA_AEnvEq.
          -- done.
          -- intros V Vm <- HVm. by eapply MaskU_unique.
          -- intros O Om HO HOm. eapply (MaskO_AlCtxEq Q (MkAlCtx A N U)); [|exact HOm|exact HO]. by split_and!.
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & τ & [A' N' U'] & ->).
      simpl in HR. subst r'.
      destruct J' as [[Θc Gc [Am Nm Um] ec τc [A'm N'm U'm]]|[]|[]|[]]; simpl in HJ; try done.
      destruct HJ as (-> & -> & (HAm & HNm & HUm) & -> & -> & (HA'm & HN'm & HU'm)). simpl in *. subst Nm N'm.
      apply adequacy_Data in Hv as (Hr & Hlen0 & Hkids). unfold Rule_Data in Hr. simpl in Hr.
      destruct Hr as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14 & D15 & D16 & D17 & D18 & D19 & D20).
      assert (HQl : ¬ Q (pos_region (loc_pos l))).
      { intros HQ. apply (HN _ HQ). pose proof (NRegion_loc_names l) as Hnl. cbn [expr_names]. set_solver. }
      assert (Hag := HΘ _ HQl).
      apply adequacy_Data. split_and!.
      + unfold Rule_Data. simpl.
        split_and!; [done|done|by apply (TyAt_agree _ _ Θ)|done|done|done|done|done|done|done|done|done|done| | | | | |done|].
        * intros Hp. destruct (D14 Hp) as (a & Ha & Ho). exists a. split; [done|]. by eapply Observe_mask.
        * intros Hp. destruct (D15 Hp) as (a & Ha & Ho & HaN). exists a. split_and!; [done| |done]. by eapply Observe_mask.
        * intros jj H1 H2. apply HUm. split; [by apply D16|done].
        * intros tt a Ha. apply HUm. split; [by apply (D17 tt)|done].
        * by eapply a_desc_mask.
        * intros x. rewrite (HU'm x), D20, (HUm x). split.
          -- intros [[(Hx & Hf & Hc)| ->] HQ]; [left; by split_and!|by right].
          -- intros [((Hx & HQ) & Hf & Hc)| ->]; [split; [left; by split_and!|done]|split; [by right|done]].
      + by rewrite Hlen.
      + intros i v k' Hvi Hk'. destruct (Forall2_lookup_r _ _ _ _ _ Hks Hk') as (k & Hk & Hkk').
        destruct (Hkids i v k Hvi Hk) as (Hvk & H1 & H2). cbn [lr_here lrule lconcl ins_all foldl] in Hkk'.
        assert (Hchild : ∀ PA PN PU e0 t0 PO, ExpPrem Θ (eq (MkTyCtx Γ Σ C)) PA PN PU e0 t0 PO (tconcl k) →
          e0 = EVal v → TValid DD FD k').
        { intros PA PN PU e0 t0 PO Hp ->. destruct (ExpPrem_sq_theta _ _ _ _ _ _ _ _ _ Hp) as (Ht & Hn & HEk).
          apply (IHk k k' Θ2); [by eapply elem_of_list_lookup_2|done|done|].
          eapply (StrHyp_child Q Θ Θ2 (expr_names (EData K l args)) Σ); try done.
          - rewrite Hn. intros n Hn'. cbn [expr_names]. apply elem_of_app. right.
            eapply mjoin_fmap_mem; [by eapply elem_of_list_lookup_2|done].
          - intros l0 Hl0. left. by rewrite (ExpPrem_Sigma _ _ _ _ _ _ _ _ _ Hp) in Hl0. }
        assert (Hprem : ∀ t0, ExpPrem Θ (eq (MkTyCtx Γ Σ C)) (AEnvEq A) (eq N) (eq U) (EVal v) t0
            (AlCtxEq (MkAlCtx A N U)) (tconcl k) →
          ExpPrem Θ2 (eq (MkTyCtx Γ Σ C)) (AEnvEq Am) (eq N) (eq Um) (EVal v) t0 (AlCtxEq (MkAlCtx Am N Um)) (tconcl k')).
        { intros t0 Hp. eapply (ExpPrem_sq Q); [exact Hp|exact (proj2 (SQ_root _ _ _ _ Hkk'))| | | |].
          - intros B Bm HB HBm. by eapply MaskA_AEnvEq.
          - done.
          - intros V Vm <- HVm. by eapply MaskU_unique.
          - intros O Om HO HOm. eapply (MaskO_AlCtxEq Q (MkAlCtx A N U)); [|exact HOm|exact HO]. by split_and!. }
        split_and!.
        * destruct (decide (i < num_factored τs (lty_ty τ))) as [Hi|Hi].
          -- destruct (H1 Hi) as (τj & _ & Hp). by eapply Hchild.
          -- destruct (H2 ltac:(lia)) as (a & _ & Hp). by eapply Hchild.
        * intros Hi. destruct (H1 Hi) as (τj & Hτ & Hp). exists τj. split; [done|]. by apply Hprem.
        * intros Hi. destruct (H2 Hi) as (a & Ha & Hp). exists a. split; [done|]. by apply Hprem.
    - (* T-Let: the intermediate state masked *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & τ & Ω' & ->).
      destruct r' as [| | | |mid'| | | | | | | | |]; simpl in HR; try done.
      destruct J' as [[Θc Gc Ωc ec τc Ωc']|[]|[]|[]]; simpl in HJ; try done.
      destruct HJ as (-> & -> & HΩ & -> & -> & HΩ').
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
      apply Forall2_cons_inv_l in Hks as (k0' & ks1' & Hk0 & Hks1 & ->).
      apply Forall2_cons_inv_l in Hks1 as (k1' & ks2' & Hk1 & Hks2 & ->). apply Forall2_nil_inv_l in Hks2 as ->. cbn [lr_here lrule lconcl ins_all foldl] in Hk0, Hk1.
      apply adequacy_Let. exists k0', k1'. split_and!; [done| | | |].
      + apply (IHk k0 k0' Θ2); [by left|done|done|]. destruct (ExpPrem_sq_theta _ _ _ _ _ _ _ _ _ H0) as (Ht & Hn & HEk).
        eapply (StrHyp_child Q Θ Θ2 (expr_names (ELet x t1 e1 e2)) Σ); try done.
        * rewrite Hn. cbn [expr_names]. set_solver.
        * intros l Hl. left. by rewrite (ExpPrem_Sigma _ _ _ _ _ _ _ _ _ H0) in Hl.
      + apply (IHk k1 k1' Θ2); [by right; left|done|done|]. destruct (ExpPrem_sq_theta _ _ _ _ _ _ _ _ _ H1) as (Ht & Hn & HEk).
        eapply (StrHyp_child Q Θ Θ2 (expr_names (ELet x t1 e1 e2)) Σ); try done.
        * rewrite Hn. cbn [expr_names]. set_solver.
        * intros l Hl. rewrite (ExpPrem_Sigma _ _ _ _ _ _ _ _ _ H1) in Hl. simpl in Hl.
          apply elem_of_union in Hl as [Hl|Hl]; [by left|right]. apply elem_of_singleton in Hl as ->.
          cbn [expr_names]. pose proof (NRegion_lty_names t1). set_solver.
      + eapply (ExpPrem_sq Q); [exact H0|exact (proj2 (SQ_root _ _ _ _ Hk0))| | | |].
        * intros B Bm HB HBm. destruct HΩ as (HA & _). by eapply MaskA_AEnvEq.
        * intros N0 HN0. destruct HΩ as (_ & HNe & _). by rewrite HNe.
        * intros V Vm HV HVm. destruct HΩ as (_ & _ & HU). rewrite <-HV in HVm. by eapply MaskU_unique.
        * intros O Om HO HOm. by eapply MaskO_AlCtxEq.
      + eapply (ExpPrem_sq Q); [exact H1|exact (proj2 (SQ_root _ _ _ _ Hk1))| | | |].
        * intros B Bm HB HBm. destruct HR as (HA & _). by eapply MaskA_AEnvEq.
        * intros N0 HN0. destruct HR as (_ & HNe & _). by rewrite HNe.
        * intros V Vm HV HVm. destruct HR as (_ & _ & HU). rewrite <-HV in HVm. by eapply MaskU_unique.
        * intros O Om HO HOm. by eapply MaskO_AlCtxEq.
    - (* T-Pattern *)
      destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & τ & Ω' & ->).
      simpl in HR. subst r'.
      destruct J' as [[]|[Θc sc Gc Ωc pc τc Ωc']|[]|[]]; simpl in HJ; try done.
      destruct HJ as (-> & -> & -> & HΩ & -> & -> & HΩ').
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk & Hp).
      apply Forall2_cons_inv_l in Hks as (k' & ks1' & Hk & Hks1 & ->). apply Forall2_nil_inv_l in Hks1 as ->. cbn [lr_here lrule lconcl ins_all foldl] in Hk.
      apply adequacy_Pattern. split.
      + destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6). split_and!; try done.
        intros i b Hb. eapply FreshCtx_mask; [exact HΩ|by apply (H2 i b)].
      + exists k'. split_and!; [done| |].
        * apply (IHk k k' Θ2); [by left|done|done|]. destruct (ExpPrem_sq_theta _ _ _ _ _ _ _ _ _ Hp) as (Ht & Hn & HEk).
          eapply (StrHyp_child Q Θ Θ2 (pat_names (PClause K bs e)) Σ); try done.
          -- rewrite Hn. cbn [pat_names]. set_solver.
          -- intros l Hl. rewrite (ExpPrem_Sigma _ _ _ _ _ _ _ _ _ Hp) in Hl. simpl in Hl.
             apply bind_locs_inv in Hl as [Hl|(b & Hb & ->)]; [by left|right].
             apply (pat_names_binder K bs e b Hb). apply NRegion_lty_names.
        * eapply (ExpPrem_sq Q); [exact Hp|exact (proj2 (SQ_root _ _ _ _ Hk))| | | |].
          -- intros B Bm HB HBm. destruct HΩ as (HA & _). by eapply MaskA_AEnvEq.
          -- intros N0 HN0. destruct HΩ as (_ & HNe & _). by rewrite HNe.
          -- intros V Vm HV HVm. destruct HΩ as (_ & _ & HU). rewrite <-HV in HVm. by eapply MaskU_unique.
          -- intros O Om HO HOm. by eapply MaskO_AlCtxEq.
    - (* T-Case *)
      destruct Hs as (s0 & Θ & G & Ω & v & pats & τ & Ω' & ->).
      simpl in HR. subst r'.
      destruct J' as [[Θc Gc Ωc ec τc Ωc']|[]|[]|[]]; simpl in HJ; try done.
      destruct HJ as (-> & -> & HΩ & -> & -> & HΩ').
      apply adequacy_Case in Hv as (Hr & Hlen0 & (k0 & Hk0 & Hv0 & Hp0) & Hkids).
      apply adequacy_Case. split_and!.
      + exact Hr.
      + by rewrite Hlen.
      + destruct (Forall2_lookup_l _ _ _ _ _ Hks Hk0) as (k0' & Hk0' & Hkk0). cbn [lr_here lrule lconcl ins_all foldl] in Hkk0.
        exists k0'. split_and!; [done| |].
        * apply (IHk k0 k0' Θ2); [by eapply elem_of_list_lookup_2|done|done|].
          destruct (ExpPrem_sq_theta _ _ _ _ _ _ _ _ _ Hp0) as (Ht & Hn & HEk).
          eapply (StrHyp_child Q Θ Θ2 (expr_names (ECase v pats)) (tc_S G)); try done.
          -- rewrite Hn. cbn [expr_names]. set_solver.
          -- intros l Hl. left. by rewrite (ExpPrem_Sigma _ _ _ _ _ _ _ _ _ Hp0) in Hl.
        * eapply (ExpPrem_sq Q); [exact Hp0|exact (proj2 (SQ_root _ _ _ _ Hkk0))| | | |].
          -- intros B Bm HB HBm. destruct HΩ as (HA & _). by eapply MaskA_AEnvEq.
          -- intros N0 HN0. destruct HΩ as (_ & HNe & _). by rewrite HNe.
          -- intros V Vm HV HVm. destruct HΩ as (_ & _ & HU). rewrite <-HV in HVm. by eapply MaskU_unique.
          -- intros O Om HO HOm. by eapply MaskO_AlCtxEq.
      + intros i p k' Hpi Hk'. destruct (Forall2_lookup_r _ _ _ _ _ Hks Hk') as (k & Hk & Hkk').
        cbn [lr_here lrule lconcl ins_all foldl] in Hkk'. destruct (Hkids i p k Hpi Hk) as (Hvk & Hp).
        split.
        * apply (IHk k k' Θ2); [by eapply elem_of_list_lookup_2|done|done|].
          destruct (PatPrem_sq_theta _ _ _ _ _ _ _ _ _ _ Hp) as (Ht & Hn & HEk).
          eapply (StrHyp_child Q Θ Θ2 (expr_names (ECase v pats)) (tc_S G)); try done.
          -- rewrite Hn. intros n Hn'. cbn [expr_names]. apply elem_of_app. right. apply elem_of_list_join.
             exists (pat_names p). split; [done|]. apply elem_of_list_In, in_map_iff. exists p. split; [done|].
             apply elem_of_list_In. by eapply elem_of_list_lookup_2.
          -- intros l Hl. left. by rewrite (PatPrem_Sigma _ _ _ _ _ _ _ _ _ _ Hp) in Hl.
        * rewrite (proj1 (proj2 HΩ)). eapply (PatPrem_sq Q); [exact Hp|exact (proj2 (SQ_root _ _ _ _ Hkk'))| | |].
          -- intros B Bm HB HBm. destruct HΩ as (HA & _). by eapply MaskA_AEnvEq.
          -- intros V Vm HV HVm. destruct HΩ as (_ & _ & HU). rewrite <-HV in HVm. by eapply MaskU_unique.
          -- intros O Om HO HOm. by eapply MaskO_AlCtxEq.
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ0 & e & τ & Ω' & ->).
      simpl in HR. subst r'.
      destruct J' as [[Θc Gc [Am Nm Um] ec τc Ωc']|[]|[]|[]]; simpl in HJ; try done.
      destruct HJ as (-> & -> & (HAm & HNm & HUm) & -> & -> & HΩ'). simpl in HNm. subst Nm.
      apply adequacy_Start in Hv as (Hr & k & -> & Hvk & Hp).
      apply Forall2_cons_inv_l in Hks as (k' & ks1' & Hk & Hks1 & ->). apply Forall2_nil_inv_l in Hks1 as ->. cbn [lr_here lrule lconcl ins_all foldl] in Hk.
      destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6).
      assert (HQR : ¬ Q R). { intros HQ. apply (HN _ HQ). cbn [expr_names locexpr_names]. set_solver. }
      assert (Hag := HΘ _ HQR).
      apply adequacy_Start. split.
      + split_and!; try done.
        * unfold ObsAt in *. simpl in *. by eapply Observe_mask.
        * by rewrite Hag.
        * eapply FreshCtx_mask; [|exact H4]. by split_and!.
        * by destruct HΩ' as (_ & -> & _).
      + exists k'. split_and!; [done| |].
        * apply (IHk k k' Θ2); [by left|done|done|]. destruct (ExpPrem_sq_theta _ _ _ _ _ _ _ _ _ Hp) as (Ht & Hn & HEk).
          eapply (StrHyp_child Q Θ Θ2 (expr_names (ELetLoc l (LStart R τ0) e)) Σ); try done.
          -- rewrite Hn. cbn [expr_names]. set_solver.
          -- intros l0 Hl. left. by rewrite (ExpPrem_Sigma _ _ _ _ _ _ _ _ _ Hp) in Hl.
        * eapply (ExpPrem_sq Q); [exact Hp|exact (proj2 (SQ_root _ _ _ _ Hk))| | | |].
          -- intros B Bm HB HBm. by eapply a_start_mask.
          -- intros N0 HN0 x. cbv beta in HN0 |- *. rewrite HN0. by setoid_rewrite (PathsReg_agree _ Θ Θ2 R _ (eq_sym Hag)).
          -- intros V Vm <- HVm. by eapply MaskU_unique.
          -- intros O Om HO HOm. by eapply MaskO_AlCtxEq.
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & τ & Ω' & ->).
      simpl in HR. subst r'.
      destruct J' as [[Θc Gc [Am Nm Um] ec τc Ωc']|[]|[]|[]]; simpl in HJ; try done.
      destruct HJ as (-> & -> & (HAm & HNm & HUm) & -> & -> & HΩ'). simpl in HNm. subst Nm.
      apply adequacy_Tags in Hv as (Hr & k & -> & Hvk & Hp).
      apply Forall2_cons_inv_l in Hks as (k' & ks1' & Hk & Hks1 & ->). apply Forall2_nil_inv_l in Hks1 as ->. cbn [lr_here lrule lconcl ins_all foldl] in Hk.
      simpl in Hr. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
      assert (HQR : ¬ Q (pos_region (loc_pos l))).
      { intros HQ. apply (HN _ HQ). pose proof (NRegion_loc_names l) as Hnl. cbn [expr_names]. set_solver. }
      assert (Hag := HΘ _ HQR).
      apply adequacy_Tags. split.
      + simpl. split_and!; try done.
        * unfold ObsAt in *. by eapply Observe_mask.
        * destruct H4 as (τρ & Hτ & Hrest). exists τρ. split; [|done]. by apply (TyAt_agree _ _ Θ).
        * intros κ π' Lx Hpa. apply H6. by apply (PathsAt_agree _ Θ2 Θ).
        * eapply FreshCtx_mask; [|exact H7]. by split_and!.
        * by destruct HΩ' as (_ & -> & _).
      + exists k'. split_and!; [done| |].
        * apply (IHk k k' Θ2); [by left|done|done|]. destruct (ExpPrem_sq_theta _ _ _ _ _ _ _ _ _ Hp) as (Ht & Hn & HEk).
          eapply (StrHyp_child Q Θ Θ2 (expr_names (ELetLoc l (LAdvTags l' K) e)) Σ); try done.
          -- rewrite Hn. cbn [expr_names]. set_solver.
          -- intros l0 Hl. left. by rewrite (ExpPrem_Sigma _ _ _ _ _ _ _ _ _ Hp) in Hl.
        * eapply (ExpPrem_sq Q); [exact Hp|exact (proj2 (SQ_root _ _ _ _ Hk))| | | |].
          -- intros B Bm HB HBm. by eapply a_desc_mask.
          -- intros N0 HN0 x. cbv beta in HN0 |- *. rewrite HN0. setoid_rewrite (DescAt_agree _ Θ Θ2 _ _ (eq_sym Hag)).
             by setoid_rewrite (PathsAt_agree _ Θ Θ2 _ _ (eq_sym Hag)).
          -- intros V Vm <- HVm. by eapply MaskU_unique.
          -- intros O Om HO HOm. by eapply MaskO_AlCtxEq.
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & τ & Ω' & ->).
      simpl in HR. subst r'.
      destruct J' as [[Θc Gc [Am Nm Um] ec τc Ωc']|[]|[]|[]]; simpl in HJ; try done.
      destruct HJ as (-> & -> & (HAm & HNm & HUm) & -> & -> & HΩ'). simpl in HNm. subst Nm.
      apply adequacy_Field in Hv as (Hr & k & -> & Hvk & Hp).
      apply Forall2_cons_inv_l in Hks as (k' & ks1' & Hk & Hks1 & ->). apply Forall2_nil_inv_l in Hks1 as ->. cbn [lr_here lrule lconcl ins_all foldl] in Hk.
      simpl in Hr. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
      assert (HQR : ¬ Q (pos_region (loc_pos l))).
      { intros HQ. apply (HN _ HQ). pose proof (NRegion_loc_names l) as Hnl. cbn [expr_names]. set_solver. }
      assert (HQt : ¬ Q (pos_region (loc_pos (lty_loc t0)))).
      { intros HQ. apply (HN _ HQ). cbn [expr_names locexpr_names]. pose proof (NRegion_lty_names t0). set_solver. }
      assert (Hag := HΘ _ HQR).
      apply adequacy_Field. split.
      + simpl. split_and!; try done.
        * unfold ObsAt in *. by eapply Observe_mask.
        * by apply HUm.
        * eapply FreshCtx_mask; [|exact H9]. by split_and!.
        * by destruct HΩ' as (_ & -> & _).
      + exists k'. split_and!; [done| |].
        * apply (IHk k k' Θ2); [by left|done|done|]. destruct (ExpPrem_sq_theta _ _ _ _ _ _ _ _ _ Hp) as (Ht & Hn & HEk).
          eapply (StrHyp_child Q Θ Θ2 (expr_names (ELetLoc l (LAdvField l' K jj t0) e)) Σ); try done.
          -- rewrite Hn. cbn [expr_names]. set_solver.
          -- intros l0 Hl. left. by rewrite (ExpPrem_Sigma _ _ _ _ _ _ _ _ _ Hp) in Hl.
        * eapply (ExpPrem_sq Q); [exact Hp|exact (proj2 (SQ_root _ _ _ _ Hk))| | | |].
          -- intros B Bm HB HBm. by eapply a_point_mask.
          -- done.
          -- intros V Vm <- HVm. by eapply MaskU_unique.
          -- intros O Om HO HOm. by eapply MaskO_AlCtxEq.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & τ & Ω' & ->).
      simpl in HR. subst r'.
      destruct J' as [[Θc Gc [Am Nm Um] ec τc Ωc']|[]|[]|[]]; simpl in HJ; try done.
      destruct HJ as (-> & -> & (HAm & HNm & HUm) & -> & -> & HΩ'). simpl in HNm. subst Nm.
      apply adequacy_After in Hv as (Hr & k & -> & Hvk & Hp).
      apply Forall2_cons_inv_l in Hks as (k' & ks1' & Hk & Hks1 & ->). apply Forall2_nil_inv_l in Hks1 as ->. cbn [lr_here lrule lconcl ins_all foldl] in Hk.
      simpl in Hr. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
      assert (HQR : ¬ Q (pos_region (loc_pos l))).
      { intros HQ. apply (HN _ HQ). pose proof (NRegion_loc_names l) as Hnl. cbn [expr_names]. set_solver. }
      assert (Hag := HΘ _ HQR).
      apply adequacy_After. split.
      + simpl. split_and!; try done.
        * unfold ObsAt in *. by eapply Observe_mask.
        * by apply (TyAt_agree _ _ Θ).
        * apply HUm. split; [done|]. by rewrite H1.
        * intros πc Lx Hpa. apply H8. by apply (PathsAt_agree _ Θ2 Θ).
        * eapply FreshCtx_mask; [|exact H9]. by split_and!.
        * by destruct HΩ' as (_ & -> & _).
      + exists k'. split_and!; [done| |].
        * apply (IHk k k' Θ2); [by left|done|done|]. destruct (ExpPrem_sq_theta _ _ _ _ _ _ _ _ _ Hp) as (Ht & Hn & HEk).
          eapply (StrHyp_child Q Θ Θ2 (expr_names (ELetLoc l (LAfter t') e)) Σ); try done.
          -- rewrite Hn. cbn [expr_names]. set_solver.
          -- intros l0 Hl. left. by rewrite (ExpPrem_Sigma _ _ _ _ _ _ _ _ _ Hp) in Hl.
        * eapply (ExpPrem_sq Q); [exact Hp|exact (proj2 (SQ_root _ _ _ _ Hk))| | | |].
          -- intros B Bm HB HBm. by eapply a_desc_mask.
          -- intros N0 HN0 x. cbv beta in HN0 |- *. rewrite HN0. by setoid_rewrite (DescAt_agree _ Θ Θ2 _ _ (eq_sym Hag)).
          -- intros V Vm <- HVm. by eapply MaskU_unique.
          -- intros O Om HO HOm. by eapply MaskO_AlCtxEq.
    - (* T-LetRegion: the body at both environments extended by the binder *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & τ & [A' N' U'] & ->).
      destruct r' as [| | | | | | | | | | |A2m U2m| |]; simpl in HR; try done. destruct HR as (HA2 & HU2).
      destruct J' as [[Θc Gc [Am Nm Um] ec τc [A'm N'm U'm]]|[]|[]|[]]; simpl in HJ; try done.
      destruct HJ as (-> & -> & (HAm & HNm & HUm) & -> & -> & (HA'm & HN'm & HU'm)).
      simpl in HAm, HNm, HUm, HA'm, HN'm, HU'm. subst Nm N'm.
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & Hp).
      apply Forall2_cons_inv_l in Hks as (k' & ks1' & Hk & Hks1 & ->). apply Forall2_nil_inv_l in Hks1 as ->. cbn [lr_here lrule lconcl ins_all foldl fst snd ej_e] in Hk.
      simpl in Hr. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7).
      assert (HQR : ¬ Q R). { intros HQ. apply (HN _ HQ). cbn [expr_names]. by left. }
      assert (Hag := HΘ _ HQR).
      apply adequacy_LetRegion. split.
      + simpl. split_and!; try done.
        * by rewrite Hag.
        * eapply FreshCtx_mask; [|exact H2]. by split_and!.
        * intros x Hx. apply H5. by eapply MaskU_sub.
        * unfold a_remove in *. eapply MaskA_AEnvEq; [exact HA'm|by apply MaskA_delete|done].
        * apply set_eq. intros x. rewrite (HU'm x), H7, !elem_of_filter, (HU2 x). tauto.
      + exists k'. split_and!; [done| |].
        * apply (IHk k k' (<[R := τa]> Θ2)); [by left|done|done|].
          destruct (ExpPrem_sq_theta _ _ _ _ _ _ _ _ _ Hp) as (Ht & Hn & HEk).
          eapply (StrHyp_child Q (<[R := τa]> Θ) (<[R := τa]> Θ2) (expr_names (ELetRegion R τa e)) (tc_S G)); try done.
          -- by apply agree_insert.
          -- rewrite Hn. cbn [expr_names]. set_solver.
          -- intros l0 Hl. left. by rewrite (ExpPrem_Sigma _ _ _ _ _ _ _ _ _ Hp) in Hl.
        * eapply (ExpPrem_sq Q); [exact Hp|exact (proj2 (SQ_root _ _ _ _ Hk))| | | |].
          -- intros B Bm HB HBm. by eapply a_insert_mask.
          -- done.
          -- intros V Vm <- HVm. by eapply MaskU_unique.
          -- intros O Om (HO1 & HO2 & HO3) (HOm1 & HOm2 & HOm3). split_and!.
             ++ eapply MaskA_AEnvEq; [exact HOm1|exact HA2|done].
             ++ by rewrite HOm2.
             ++ rewrite HO3 in HOm3. by eapply MaskU_unique.
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R & L & Θ & P & τ & Ω' & ->). done.
  Qed.
End valid_sq.

(** ** Shape: addresses, premise order, roles, clause-completeness *)

Section shape.
  Context (Q : Region → Prop).

  Theorem SQ_subtree Θ' t t' p s :
    SQ Q Θ' t t' → subtree_at t p = Some s →
    ∃ s', subtree_at t' p = Some s' ∧ SQ Q (ins_all (lr_exts t p) Θ') s s'.
  Proof.
    revert Θ' t t' s. induction p as [|i p IH]; intros Θ' [lab ks] [lab' ks'] s Hsq Hs.
    - rewrite subtree_at_root in Hs. injection Hs as <-. exists (RNode lab' ks'). by split.
    - rewrite subtree_at_cons in Hs. destruct (ks !! i) as [k|] eqn:Hk; simpl in Hs; [|done].
      apply SQ_node in Hsq as (_ & _ & Hks). destruct (Forall2_lookup_l _ _ _ _ _ Hks Hk) as (k' & Hk' & Hkk').
      destruct (IH _ k k' s Hkk' Hs) as (s' & Hs' & Hss'). exists s'. split.
      + by rewrite subtree_at_cons, Hk'.
      + cbn [lr_exts]. rewrite Hk. simpl. by rewrite ins_all_app.
  Qed.

  Theorem SQ_subtree_r Θ' t t' p s' :
    SQ Q Θ' t t' → subtree_at t' p = Some s' →
    ∃ s, subtree_at t p = Some s ∧ SQ Q (ins_all (lr_exts t p) Θ') s s'.
  Proof.
    revert Θ' t t' s'. induction p as [|i p IH]; intros Θ' [lab ks] [lab' ks'] s' Hsq Hs.
    - rewrite subtree_at_root in Hs. injection Hs as <-. exists (RNode lab ks). by split.
    - rewrite subtree_at_cons in Hs. destruct (ks' !! i) as [k'|] eqn:Hk'; simpl in Hs; [|done].
      apply SQ_node in Hsq as (_ & _ & Hks). destruct (Forall2_lookup_r _ _ _ _ _ Hks Hk') as (k & Hk & Hkk').
      destruct (IH _ k k' s' Hkk' Hs) as (s & Hs0 & Hss'). exists s. split.
      + by rewrite subtree_at_cons, Hk.
      + cbn [lr_exts]. rewrite Hk. simpl. by rewrite ins_all_app.
  Qed.

  Corollary IsNode_sq Θ' t t' p : SQ Q Θ' t t' → IsNode t' p ↔ IsNode t p.
  Proof.
    intros Hsq. unfold IsNode. split.
    - intros [s' Hs']. destruct (SQ_subtree_r _ _ _ _ _ Hsq Hs') as (s & Hs & _). by eexists.
    - intros [s Hs]. destruct (SQ_subtree _ _ _ _ _ Hsq Hs) as (s' & Hs' & _). by eexists.
  Qed.

  (** At every address the same rule (data masked) and the same judgment
      but for [Θ] and the masked [A], [U]. *)
  Corollary label_at_sq Θ' t t' p lab :
    SQ Q Θ' t t' → label_at t p = Some lab →
    ∃ lab', label_at t' p = Some lab' ∧ MaskR Q (lrule lab) (lrule lab') ∧
      MaskJ Q (ins_all (lr_exts t p) Θ') (lconcl lab) (lconcl lab').
  Proof.
    intros Hsq Hl. unfold label_at in Hl. destruct (subtree_at t p) as [s|] eqn:Hs; [|done]. injection Hl as <-.
    destruct (SQ_subtree _ _ _ _ _ Hsq Hs) as (s' & Hs' & Hss'). exists (rlabel s'). split.
    - unfold label_at. by rewrite Hs'.
    - by apply SQ_root in Hss'.
  Qed.

  Lemma rule_name_sq r r' : MaskR Q r r' → rule_name r' = rule_name r.
  Proof. destruct r, r'; simpl; try done; intros H; try (by subst); done. Qed.

  Lemma child_role_sq Θ' lab lab' i :
    MaskR Q (lrule lab) (lrule lab') → MaskJ Q Θ' (lconcl lab) (lconcl lab') → child_role lab' i = child_role lab i.
  Proof.
    destruct lab as [r J], lab' as [r' J']. unfold child_role. simpl. intros HR HJ.
    destruct r, r'; simpl in HR; try done; try (injection HR as <- <- <-); try (injection HR as <- <-);
      try (injection HR as <-); try (by subst); try done.
    destruct J as [[]|[]|[]|[Θ0 P τ Ω']], J' as [[]|[]|[]|[Θc Pc τc Ωc']]; simpl in HJ; try done.
    by destruct HJ as (_ & -> & _).
  Qed.

  Theorem role_at_sq Θ' t t' p : SQ Q Θ' t t' → role_at t' p = role_at t p.
  Proof.
    intros Hsq. unfold role_at. destruct p as [|i p]; [done|]. destruct (last (i :: p)) as [n|]; [|done].
    destruct (label_at t (take (length (i :: p) - 1) (i :: p))) as [lab|] eqn:Hl.
    - destruct (label_at_sq _ _ _ _ _ Hsq Hl) as (lab' & Hl' & HR & HJ). rewrite Hl'. simpl.
      f_equal. by eapply child_role_sq.
    - destruct (label_at t' (take (length (i :: p) - 1) (i :: p))) as [lab'|] eqn:Hl'; [|done].
      unfold label_at in Hl, Hl'. destruct (subtree_at t' _) as [s'|] eqn:Hs'; [|done].
      destruct (SQ_subtree_r _ _ _ _ _ Hsq Hs') as (s & Hs & _). rewrite Hs in Hl. done.
  Qed.

  Lemma case_clauses_sq Θ' lab lab' :
    MaskR Q (lrule lab) (lrule lab') → MaskJ Q Θ' (lconcl lab) (lconcl lab') → case_clauses lab' = case_clauses lab.
  Proof.
    destruct lab as [r J], lab' as [r' J']. unfold case_clauses. simpl. intros HR HJ.
    destruct r; simpl in HR; try (by destruct r'); try (subst r'; done).
    subst r'. destruct J as [[Θ0 G Ω e τ Ω']|[]|[]|[]], J' as [[Θc Gc Ωc ec τc Ωc']|[]|[]|[]]; simpl in HJ; try done.
    by destruct HJ as (_ & _ & _ & -> & _).
  Qed.

  (** Clause-completeness, separately: the masked tree is clause-complete
      exactly when [t] is. *)
  Theorem ClauseComplete_sq Θ' t t' : SQ Q Θ' t t' → ClauseComplete t' ↔ ClauseComplete t.
  Proof.
    intros Hsq. split; intros H p lab n Hl Hn.
    - destruct (label_at_sq _ _ _ _ _ Hsq Hl) as (lab' & Hl' & HR & HJ).
      apply (H p lab' n Hl'). by rewrite (case_clauses_sq _ _ _ HR HJ).
    - unfold label_at in Hl. destruct (subtree_at t' p) as [s'|] eqn:Hs'; [|done]. injection Hl as <-.
      destruct (SQ_subtree_r _ _ _ _ _ Hsq Hs') as (s & Hs & Hss'). apply SQ_root in Hss' as [HR HJ].
      apply (H p (rlabel s) n); [unfold label_at; by rewrite Hs|]. by rewrite <-(case_clauses_sq _ _ _ HR HJ).
  Qed.
End shape.

(** ** lem:strengthen-region, given masks *)

(** At an expression judgment: the root's components exactly the source's
    — [Γ, Σ, C, N, N'], subject and result unchanged, [A, U, A', U']
    masked — and every node at [Θ₂] followed by its enclosing extensions. *)
Theorem lem_strengthen_region_rel DD FD (Q : Region → Prop) t t' Θ1 Θ2 G Ω e τ Ω' :
  TValid DD FD t → tconcl t = JExp (MkEJ Θ1 G Ω e τ Ω') →
  (∀ R, Q R → NRegion R ∉ expr_names e) → (∀ l, l ∈ tc_S G → ¬ Q (pos_region (loc_pos l))) →
  (∀ R, ¬ Q R → Θ2 !! R = Θ1 !! R) →
  SQ Q Θ2 t t' →
  TValid DD FD t' ∧
  ∃ Ωm Ω'm, tconcl t' = JExp (MkEJ Θ2 G Ωm e τ Ω'm) ∧ MaskO Q Ω Ωm ∧ MaskO Q Ω' Ω'm.
Proof.
  intros Hv Hc He HS HΘ Hsq. split.
  - apply (TValid_sq DD FD Q t Θ2 t' Hv Hsq). rewrite Hc. by split_and!.
  - apply SQ_root in Hsq as [_ HJ]. rewrite Hc in HJ.
    destruct (tconcl t') as [[Θc Gc Ωc ec τc Ωc']|[]|[]|[]]; simpl in HJ; try done.
    destruct HJ as (-> & -> & HΩ & -> & -> & HΩ'). by exists Ωc, Ωc'.
Qed.

(** The clause form. *)
Theorem lem_strengthen_region_rel_pat DD FD (Q : Region → Prop) t t' Θ1 Θ2 s G Ω p τ Ω' :
  TValid DD FD t → tconcl t = JPat (MkPJ Θ1 s G Ω p τ Ω') →
  (∀ R, Q R → NRegion R ∉ pat_names p) → (∀ l, l ∈ tc_S G → ¬ Q (pos_region (loc_pos l))) →
  (∀ R, ¬ Q R → Θ2 !! R = Θ1 !! R) →
  SQ Q Θ2 t t' →
  TValid DD FD t' ∧
  ∃ Ωm Ω'm, tconcl t' = JPat (MkPJ Θ2 s G Ωm p τ Ω'm) ∧ MaskO Q Ω Ωm ∧ MaskO Q Ω' Ω'm.
Proof.
  intros Hv Hc He HS HΘ Hsq. split.
  - apply (TValid_sq DD FD Q t Θ2 t' Hv Hsq). rewrite Hc. by split_and!.
  - apply SQ_root in Hsq as [_ HJ]. rewrite Hc in HJ.
    destruct (tconcl t') as [[]|[Θc sc Gc Ωc pc τc Ωc']|[]|[]]; simpl in HJ; try done.
    destruct HJ as (-> & -> & -> & HΩ & -> & -> & HΩ'). by exists Ωc, Ωc'.
Qed.

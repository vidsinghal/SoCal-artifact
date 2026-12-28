(** * After arguments in a function body (lem:body-after)

    The census the source proof runs, over an actual derivation, by
    address:
    - [consumable_prov] (consumable provenance): at every node of a valid,
      clause-complete derivation of an expression or clause judgment, every
      member of the node's input or output consumable-value set [U] is in
      the root's input [U], or is the destination of an actual
      T-DataConstructor or T-App occurrence of the tree, which asks it of
      its own input pending set ([DestReq]). The invariant is propagated
      through every premise: T-Let's continuation reads the first
      premise's output, each clause and T-Pattern's body read their node's
      input, a [letloc]'s continuation and a [letregion]'s body read their
      node's [U], and a [letregion]'s output [U] is its body's, filtered.
      A clause-less T-Case concludes at any output; clause-completeness
      excludes it.
    - [Nursery.pending_prov] (pending provenance, lem:nursery): every
      pending member at every node is in the root's input pending set, or
      is added by an actual [letloc] occurrence of the tree, on the atom
      that occurrence binds.
    - [body_after_core] (address-level): a T-LetLoc-After node's argument
      [L'^ρ] is in the node's input [U] (its own premise); so it was
      written by an occurrence that required it pending; so it is in the
      root's input [N], or a [letloc] occurrence binds its atom. At a root
      whose [U] is empty and whose [N] holds only locations on [L], the
      argument is on [L], or a [letloc] occurrence binds its atom.
    - [lem_body_after]: at a T-FunctionDef derivation with a
      clause-complete body, the function rule's own bootstrap components
      ([U = ∅], [N] the result atom's family) instantiate the core: every
      After argument of the body is built on the scheme's result atom, or
      on an atom a [letloc] occurrence of the body binds, at an address of
      the body; that atom is among the [letloc] binders of the body
      expression ([expr_letlocs]), which count neither clause binders'
      annotation atoms nor parameter atoms.

    No [CfgWF], store, preservation, binder-uniqueness or scope hypothesis
    is read. The rest of T-FunctionDef (its output conditions, [Nb]) is not
    used. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Names Results.Names
  Rename Envs Results.Envs Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent
  Results.Coherent Prepare Admission Results.Admission Results.AllocDomain Results.OutputAtoms Flow Results.Flow
  Results.Weaken Results.CEnv Results.Nursery Results.ClaimFlow Results.BinderScope Results.BodyLocalRegions.

(** ** The atoms a [letloc] of an expression binds *)

(** Clause binders' annotation atoms are not [letloc] binders and are not
    counted; nor are [let]-bound variables or [letregion] regions. *)
Fixpoint expr_letlocs (e : Expr) : list Atom :=
  match e with
  | EVal _ | EApp _ _ _ | EData _ _ _ => []
  | ELet _ _ e1 e2 => expr_letlocs e1 ++ expr_letlocs e2
  | ELetLoc l _ e0 => loc_atom l :: expr_letlocs e0
  | ELetRegion _ _ e0 => expr_letlocs e0
  | ECase _ pats => mjoin (List.map pat_letlocs pats)
  end
with pat_letlocs (p : Pat) : list Atom :=
  match p with PClause _ _ e => expr_letlocs e end.

Definition s_letlocs (s : Subj) : list Atom := match s with SExp e => expr_letlocs e | SPat p => pat_letlocs p end.

Lemma mjoin_map_elem_atom {A} (f : A → list Atom) (xs : list A) a x : x ∈ xs → a ∈ f x → a ∈ mjoin (List.map f xs).
Proof.
  induction xs as [|y xs IH]; intros Hx Ha; [by apply elem_of_nil in Hx|]. simpl. apply elem_of_app.
  apply elem_of_cons in Hx as [->|Hx]; [by left|right; by apply IH].
Qed.

Lemma sub_letlocs s i s' a : SubChild s i s' → a ∈ s_letlocs s' → a ∈ s_letlocs s.
Proof.
  destruct s as [[v|f locs args|K l args|x t e1 e2|l le e0|R τ e0|v pats]|[K bs e]]; simpl; try done.
  - by intros (v & _ & ->).
  - by intros (v & _ & ->).
  - intros [[-> ->]|[-> ->]] Ha; simpl in Ha; apply elem_of_app; tauto.
  - intros [-> ->] Ha. by right.
  - intros [-> ->] Ha. done.
  - intros [[-> ->]|(b & p & -> & Hp & ->)] Ha; simpl in Ha; [by apply elem_of_nil in Ha|].
    by apply (mjoin_map_elem_atom _ _ _ p); [eapply elem_of_list_lookup_2|].
  - by intros [-> ->].
Qed.

Section letlocs.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A [letloc] occurrence at any address binds an atom among the root
      subject's [letloc] binders. *)
  Theorem binder_in_letlocs a : ∀ t lab L ρ,
    TValid DD FD t → ExpClause (tconcl t) → label_at t a = Some lab → letloc_bind lab = Some (L, ρ) →
    ∃ s, jsubj (tconcl t) = Some s ∧ L ∈ s_letlocs s.
  Proof.
    induction a as [|i a IH]; intros [lab0 ks] lab L ρ Hv He Hl Hb.
    - unfold label_at in Hl. simpl in Hl. injection Hl as <-. unfold letloc_bind in Hb.
      destruct (is_letloc_rule (lrule lab0)); [|done].
      unfold tconcl. simpl. destruct (lconcl lab0) as [[Θ G Ω e τ Ω']| | |]; try done. destruct e; try done.
      injection Hb as <- _. eexists. split; [reflexivity|]. simpl. by left.
    - apply label_at_cons_inv in Hl as (k & Hk & Hl).
      destruct (child_subject lab0 ks i k Hv He Hk) as (s0 & s1 & Hs0 & Hs1 & Hsub).
      destruct (IH k lab L ρ (TValid_child _ _ _ _ Hv Hk) (TValid_child_expclause _ _ _ _ Hv He Hk) Hl Hb)
        as (s1' & Hs1' & HL). rewrite Hs1 in Hs1'. injection Hs1' as <-.
      exists s0. split; [done|]. by apply (sub_letlocs s0 i s1).
  Qed.
End letlocs.

(** ** Consumable provenance *)

(** [x] is the destination of an actual T-DataConstructor or T-App
    occurrence of [t], which requires it in its own input pending set. *)
Definition WriterIn (t : rtree TLabel) (x : Loc) : Prop := ∃ q lab, label_at t q = Some lab ∧ DestReq lab x.

Lemma WriterIn_child (lab : TLabel) ks i k x : ks !! i = Some k → WriterIn k x → WriterIn (RNode lab ks) x.
Proof. intros Hk (q & lab' & Hl & Hd). exists (i :: q), lab'. split; [by eapply label_at_child|done]. Qed.

Lemma WriterIn_root (lab : TLabel) ks x : DestReq lab x → WriterIn (RNode lab ks) x.
Proof. intros Hd. by exists [], lab. Qed.

Section cons.
  Context {DD : Decls} {FD : list FunDecl}.

  Local Ltac stat H := simpl in H; injection H as <- <- <- <- <-.
  Local Ltac bad Hv := apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction.

  Definition ConsProv (t : rtree TLabel) (Ur : LocSet) : Prop :=
    ∀ p lab, label_at t p = Some lab → ∀ Θ G Ω τ Ω', JStat (lconcl lab) = Some (Θ, G, Ω, τ, Ω') →
      ∀ x, x ∈ ac_U Ω ∨ x ∈ ac_U Ω' → x ∈ Ur ∨ WriterIn t x.

  Lemma cp_root k Ur Θ G Ω τ Ω' x : ConsProv k Ur → JStat (tconcl k) = Some (Θ, G, Ω, τ, Ω') → x ∈ ac_U Ω' →
    x ∈ Ur ∨ WriterIn k x.
  Proof. intros H Hs Hx. apply (H [] (rlabel k) ltac:(by destruct k) Θ G Ω τ Ω'); [by rewrite tconcl_rlabel|by right]. Qed.

  (** A [letregion]'s output [U] is its body's, filtered. *)
  Lemma letregion_U lab k Θ G A N U R τa e τ A' N' U' Θk Gk Ωk ek τk Ok :
    TValid DD FD (RNode lab [k]) →
    lconcl lab = JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) τ (MkAlCtx A' N' U')) →
    tconcl k = JExp (MkEJ Θk Gk Ωk ek τk Ok) → ∀ x, x ∈ U' → x ∈ ac_U Ok.
  Proof.
    intros Hv Hl Hk. destruct lab as [r J]. simpl in Hl. subst J. destruct G as [Γ Σ C].
    destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|Rp L]; try (bad Hv).
    apply adequacy_LetRegion in Hv as (Hr & k' & Hks & _ & H0). injection Hks as <-.
    simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & _ & HU).
    apply ExpPrem_inv in H0 as (Gk' & Ak & Nk & Uk & Ok' & Hck & _ & _ & _ & _ & (_ & _ & HUo)).
    rewrite Hk in Hck. injection Hck as _ _ _ _ _ ->.
    intros x Hx. rewrite HU in Hx. apply elem_of_filter in Hx as [_ Hx]. by rewrite HUo.
  Qed.

  Theorem consumable_prov t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) →
    ∀ Ur, (∀ Θ G Ω τ Ω', JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') → ac_U Ω ⊆ Ur) → ConsProv t Ur.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep Ur Hin.
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) →
      ∀ Θ G Ω τ Ω', JStat (tconcl k) = Some (Θ, G, Ω, τ, Ω') → ConsProv k (ac_U Ω)).
    { intros i k Hk He Θ G Ω τ Ω' Hs. destruct (child_ok _ _ _ _ Hv Hcc Hk) as [Hvk Hck]. rewrite Forall_forall in IH.
      apply IH; [by eapply elem_of_list_lookup_2|done|done|done|]. intros ? ? ? ? ? Hs'. rewrite Hs in Hs'. by stat Hs'. }
    assert (Hfin : ∀ (ChildIn : ∀ i k Θ G Ω τ Ω', ks !! i = Some k → JStat (tconcl k) = Some (Θ, G, Ω, τ, Ω') →
                      ∀ x, x ∈ ac_U Ω → x ∈ Ur ∨ WriterIn (RNode lab ks) x)
                   (RootOut : ∀ Θ G Ω τ Ω', JStat (lconcl lab) = Some (Θ, G, Ω, τ, Ω') →
                      ∀ x, x ∈ ac_U Ω' → x ∈ Ur ∨ WriterIn (RNode lab ks) x),
                 ConsProv (RNode lab ks) Ur).
    { intros ChildIn RootOut [|i p] lab' Hl Θ G Ω τ Ω' Hs x Hx.
      - unfold label_at in Hl. simpl in Hl. injection Hl as <-. destruct Hx as [Hx|Hx].
        + left. apply (Hin Θ G Ω τ Ω'); [done|done].
        + by apply (RootOut Θ G Ω τ Ω').
      - apply label_at_cons_inv in Hl as (k & Hk & Hl').
        assert (He : IsExpOrPat (tconcl k)).
        { apply (TValid_child_expclause (DD := DD) (FD := FD) lab ks i k Hv); [|done].
          unfold tconcl in Hep. simpl in Hep. destruct (lconcl lab); done. }
        destruct (tconcl k) as [jk|jk| |] eqn:Hck; try done.
        + destruct jk as [Θk Gk Ωk ek τk Ωk'].
          destruct (IHk i k Hk ltac:(by rewrite Hck) Θk Gk Ωk τk Ωk' ltac:(by rewrite Hck) p lab' Hl' Θ G Ω τ Ω' Hs x Hx)
            as [Hy|Hy]; [|right; by eapply WriterIn_child].
          by apply (ChildIn i k Θk Gk Ωk τk Ωk'); [|rewrite Hck|].
        + destruct jk as [Θk sk Gk Ωk pk τk Ωk'].
          destruct (IHk i k Hk ltac:(by rewrite Hck) Θk Gk Ωk τk Ωk' ltac:(by rewrite Hck) p lab' Hl' Θ G Ω τ Ω' Hs x Hx)
            as [Hy|Hy]; [|right; by eapply WriterIn_child].
          by apply (ChildIn i k Θk Gk Ωk τk Ωk'); [|rewrite Hck|]. }
    unfold tconcl in Hin. simpl in Hin.
    destruct (node_view _ Hv Hep) as
      [lab0 Θ Γ Σ C Ω e τ Ω' Ht Hl _ HΩ Hτ
      |lab0 ks0 Θ Γ Σ C A N U e τ A' N' U' Ht Hl Hd _ _ _ _ HU' _ Hch
      |lab0 mid k0 k1 Θ Γ Σ C Ω x t1 e1 e2 τ Ω' Ω0 O0 Ω1 O1 Ht Hl Hc0 HΩ0 HO0 Hc1 HΩ1 HO1
      |lab0 k Θ Γ Σ C C' A N U l le e τ Ω' A1 N1 Ok Ht Hl Hlb Hck HOk _ HN1 _
      |lab0 k Θ G A N U R τa e τ A' N' U' A1 Ok Ht Hl Hck _ HON _
      |lab0 ks0 s Θ G Ω v pats τ Ω' Ht Hl Hr Hlen Hk0 Hcl
      |lab0 k Θ s Γ Σ C Ω K bs e τ Ω' Ωb Ob Ht Hl _ Hck HΩb HOb];
      injection Ht as <- ->; rewrite Hl in Hin; specialize (Hin _ _ _ _ _ eq_refl); simpl in Hin; apply Hfin;
      try (intros ? ? ? ? ? Hs y Hy; rewrite Hl in Hs; stat Hs; simpl in Hy).
    - intros i k ? ? ? ? ? Hk. done.
    - left. apply Hin. destruct HΩ as (_ & _ & <-). done.
    - intros i k ? ? ? ? ? Hk Hs y Hy. destruct (Hch i k Hk) as (v & τk & Ωk & Ok & Hck & (_ & _ & HUk)).
      rewrite Hck in Hs. stat Hs. left. apply Hin. simpl in HUk. by rewrite <-HUk.
    - destruct (HU' y Hy) as [Hy' | Hy']; [|subst y]; [left; by apply Hin|right; by apply WriterIn_root].
    - (* T-Let: the continuation reads the first premise's output *)
      assert (P0 : ConsProv k0 (ac_U Ω0)) by (eapply (IHk 0 k0 eq_refl); [by rewrite Hc0|by rewrite Hc0]).
      assert (B0 : ∀ y, y ∈ ac_U O0 → y ∈ Ur ∨ WriterIn (RNode lab [k0; k1]) y).
      { intros y Hy. destruct (cp_root k0 _ _ _ _ _ _ y P0 ltac:(by rewrite Hc0) Hy) as [Hy'|Hy'].
        - left. apply Hin. destruct HΩ0 as (_ & _ & <-). done.
        - right. by apply (WriterIn_child lab [k0; k1] 0 k0). }
      intros [|[|i]] k ? ? ? ? ? Hk Hs y Hy; simpl in Hk; try discriminate Hk; injection Hk as <-.
      + rewrite Hc0 in Hs. stat Hs. left. apply Hin. destruct HΩ0 as (_ & _ & <-). done.
      + rewrite Hc1 in Hs. stat Hs. apply B0. destruct HO0 as (_ & _ & ->). destruct HΩ1 as (_ & _ & <-). done.
    - assert (P0 : ConsProv k0 (ac_U Ω0)) by (eapply (IHk 0 k0 eq_refl); [by rewrite Hc0|by rewrite Hc0]).
      assert (P1 : ConsProv k1 (ac_U Ω1)) by (eapply (IHk 1 k1 eq_refl); [by rewrite Hc1|by rewrite Hc1]).
      destruct HO1 as (_ & _ & HU1). rewrite <-HU1 in Hy.
      destruct (cp_root k1 _ _ _ _ _ _ y P1 ltac:(by rewrite Hc1) Hy) as [Hy'|Hy'];
        [|right; by apply (WriterIn_child lab [k0; k1] 1 k1)].
      destruct HΩ1 as (_ & _ & HUm). destruct HO0 as (_ & _ & HU0). rewrite HUm, <-HU0 in Hy'.
      destruct (cp_root k0 _ _ _ _ _ _ y P0 ltac:(by rewrite Hc0) Hy') as [Hy''|Hy''];
        [|right; by apply (WriterIn_child lab [k0; k1] 0 k0)].
      left. apply Hin. destruct HΩ0 as (_ & _ & <-). done.
    - (* the four letloc rules: the continuation reads the node's [U] *)
      intros [|i] k' ? ? ? ? ? Hk Hs y Hy; simpl in Hk; [injection Hk as <-|discriminate Hk].
      rewrite Hck in Hs. stat Hs. left. by apply Hin.
    - assert (P : ConsProv k (ac_U (MkAlCtx A1 N1 U))) by (eapply (IHk 0 k eq_refl); [by rewrite Hck|by rewrite Hck]).
      destruct HOk as (_ & _ & HUk). rewrite <-HUk in Hy.
      destruct (cp_root k _ _ _ _ _ _ y P ltac:(by rewrite Hck) Hy) as [Hy'|Hy'];
        [left; by apply Hin|right; by apply (WriterIn_child lab [k] 0 k)].
    - (* T-LetRegion: the body reads the node's [U] *)
      intros [|i] k' ? ? ? ? ? Hk Hs y Hy; simpl in Hk; [injection Hk as <-|discriminate Hk].
      rewrite Hck in Hs. stat Hs. left. by apply Hin.
    - assert (P : ConsProv k (ac_U (MkAlCtx A1 N U))) by (eapply (IHk 0 k eq_refl); [by rewrite Hck|by rewrite Hck]).
      pose proof (letregion_U lab k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hl Hck y Hy) as Hy'.
      destruct (cp_root k _ _ _ _ _ _ y P ltac:(by rewrite Hck) Hy') as [Hy''|Hy''];
        [left; by apply Hin|right; by apply (WriterIn_child lab [k] 0 k)].
    - intros [|i] k ? ? ? ? ? Hk Hs y Hy.
      + destruct (Hk0 k Hk) as (Ωs & Os & Hc0 & (_ & _ & HU0)). rewrite Hc0 in Hs. stat Hs. left. apply Hin.
        simpl in HU0. by rewrite <-HU0.
      + destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hk; lia|].
        destruct (Hcl i p k Hp Hk) as (Ωc & Oc & Hc & (_ & _ & HUc) & _). rewrite Hc in Hs. stat Hs. left. apply Hin.
        simpl in HUc. by rewrite <-HUc.
    - (* T-Case: its output is a clause's (clause-completeness) *)
      destruct (cc_clause _ _ _ _ _ _ _ _ _ _ Hcc Hl Hr) as [p Hp].
      destruct (lookup_lt_is_Some_2 ks0 1) as [k Hk]; [rewrite Hlen; apply lookup_lt_Some in Hp; lia|].
      destruct (Hcl 0 p k Hp Hk) as (Ωc & Oc & Hc & (_ & _ & HUc) & (_ & _ & HUo)).
      assert (P : ConsProv k (ac_U Ωc)) by (eapply (IHk 1 k Hk); [by rewrite Hc|by rewrite Hc]).
      rewrite <-HUo in Hy. destruct (cp_root k _ _ _ _ _ _ y P ltac:(by rewrite Hc) Hy) as [Hy'|Hy'];
        [left; apply Hin; simpl in HUc; by rewrite <-HUc|right; by apply (WriterIn_child lab ks0 1 k)].
    - intros [|i] k' ? ? ? ? ? Hk Hs y Hy; simpl in Hk; [injection Hk as <-|discriminate Hk].
      rewrite Hck in Hs. stat Hs. left. apply Hin. destruct HΩb as (_ & _ & <-). done.
    - assert (P : ConsProv k (ac_U Ωb)) by (eapply (IHk 0 k eq_refl); [by rewrite Hck|by rewrite Hck]).
      destruct HOb as (_ & _ & HUo). rewrite <-HUo in Hy.
      destruct (cp_root k _ _ _ _ _ _ y P ltac:(by rewrite Hck) Hy) as [Hy'|Hy'];
        [left; apply Hin; destruct HΩb as (_ & _ & <-); done|right; by apply (WriterIn_child lab [k] 0 k)].
  Qed.
End cons.

(** ** lem:body-after *)

Section after.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A T-LetLoc-After node: its argument is in its own input [U]. *)
  Lemma after_arg_U t a lab :
    TValid DD FD t → label_at t a = Some lab → lrule lab = RAfter →
    ∃ Θ G Ω e0 τ Ω' l t', lconcl lab = JExp (MkEJ Θ G Ω (ELetLoc l (LAfter t') e0) τ Ω') ∧ lty_loc t' ∈ ac_U Ω.
  Proof.
    intros Hv Hl Hr. unfold label_at in Hl. destruct (subtree_at t a) as [s|] eqn:Hs; [|done]. injection Hl as Hl.
    pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab0 ks]. simpl in Hl. subst lab0.
    destruct lab as [r J]. simpl in Hr. subst r.
    destruct J as [[Θ [Γ Σ C] [A N U] e τ Ω']| | |];
      try (apply TValid_adequacy in Hvs as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
    destruct e as [| | | |l [| |t'|] e0| |];
      try (apply TValid_adequacy in Hvs as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; destruct Ω'; contradiction).
    apply adequacy_After in Hvs as [Hr _]. unfold Rule_After in Hr. destruct Hr as (_ & _ & _ & _ & HU & _).
    exists Θ, (MkTyCtx Γ Σ C), (MkAlCtx A N U), e0, τ, Ω', l, t'. done.
  Qed.

  (** The address-level form, at any valid clause-complete derivation of an
      expression or clause judgment: an After argument was written by an
      actual T-DataConstructor or T-App occurrence that required it pending
      (unless the root's input [U] already held it), and is in the root's
      input pending set or on an atom an actual [letloc] occurrence binds. *)
  Theorem after_provenance t a lab :
    TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → label_at t a = Some lab → lrule lab = RAfter →
    ∃ Θ G Ω e0 τ Ω' l t', lconcl lab = JExp (MkEJ Θ G Ω (ELetLoc l (LAfter t') e0) τ Ω') ∧ lty_loc t' ∈ ac_U Ω ∧
      ∀ Θr Gr Ωr τr Ωr', JStat (tconcl t) = Some (Θr, Gr, Ωr, τr, Ωr') →
        lty_loc t' ∈ ac_U Ωr ∨
        (WriterIn t (lty_loc t') ∧ (lty_loc t' ∈ ac_N Ωr ∨ IntroIn DD t (lty_loc t'))).
  Proof.
    intros Hv Hcc He Hl Hr. destruct (after_arg_U t a lab Hv Hl Hr) as (Θ & G & Ω & e0 & τ & Ω' & l & t' & Hc & HU).
    exists Θ, G, Ω, e0, τ, Ω', l, t'. split_and!; [done|done|]. intros Θr Gr Ωr τr Ωr' Hs.
    pose proof (consumable_prov t Hv Hcc He (ac_U Ωr) ltac:(intros ? ? ? ? ? Hs'; rewrite Hs in Hs'; by injection Hs' as <- <- <- <- <-))
      as Hcp.
    destruct (Hcp a lab Hl Θ G Ω τ Ω' ltac:(by rewrite Hc) (lty_loc t') (or_introl HU)) as [Hy|Hw]; [by left|right].
    split; [done|]. destruct Hw as (q & labq & Hq & Hd).
    pose proof (pending_prov t Hv Hcc He (ac_N Ωr) ltac:(intros ? ? ? ? ? Hs'; rewrite Hs in Hs'; by injection Hs' as <- <- <- <- <-))
      as Hpp.
    assert (HJ : ∃ Θq Gq Ωq τq Ωq', JStat (lconcl labq) = Some (Θq, Gq, Ωq, τq, Ωq') ∧ lty_loc t' ∈ ac_N Ωq).
    { unfold DestReq in Hd. destruct (lrule labq), (lconcl labq) as [jq| | |]; try contradiction;
        destruct Hd as [_ Hd]; exists (ej_theta jq), (ej_ty jq), (ej_in jq), (ej_t jq), (ej_out jq); done. }
    destruct HJ as (Θq & Gq & Ωq & τq & Ωq' & HJ & HN).
    exact (Hpp q labq Hq Θq Gq Ωq τq Ωq' HJ (lty_loc t') (or_introl HN)).
  Qed.

  (** The core: a root with empty input [U] and an input [N] on [L] only. *)
  Theorem body_after_core t Θ G A N e τ Ω' L :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G (MkAlCtx A N ∅) e τ Ω') →
    (∀ x, x ∈ N → loc_atom x = L) →
    ∀ a lab, label_at t a = Some lab → lrule lab = RAfter →
    ∃ Θk Gk Ωk e0 τk Ωk' l t', lconcl lab = JExp (MkEJ Θk Gk Ωk (ELetLoc l (LAfter t') e0) τk Ωk') ∧
      WriterIn t (lty_loc t') ∧
      ((lty_loc t' ∈ N ∧ loc_atom (lty_loc t') = L) ∨
       ∃ q labq ρ, label_at t q = Some labq ∧ letloc_bind labq = Some (loc_atom (lty_loc t'), ρ)).
  Proof.
    intros Hv Hcc Hc HN a lab Hl Hr.
    destruct (after_provenance t a lab Hv Hcc ltac:(by rewrite Hc) Hl Hr)
      as (Θk & Gk & Ωk & e0 & τk & Ωk' & l & t' & Hck & _ & H).
    destruct (H Θ G (MkAlCtx A N ∅) τ Ω' ltac:(by rewrite Hc)) as [Hy|[Hw Hp]]; [by apply elem_of_empty in Hy|].
    exists Θk, Gk, Ωk, e0, τk, Ωk', l, t'. split_and!; [done|done|]. destruct Hp as [Hp|Hp].
    - left. split; [done|]. by apply HN.
    - right. destruct Hp as (q & labq & ρ & ? & ? & ? & ? & ? & Hq & Hb & _). by exists q, labq, ρ.
  Qed.

  (** lem:body-after: at a T-FunctionDef derivation whose body derivation
      is clause-complete, every T-LetLoc-After node of the body (address
      [0 :: a]) has its argument on the scheme's result atom, or on an atom
      an actual [letloc] occurrence of the body binds (address [0 :: q]);
      that atom is a [letloc] binder of the body expression. *)
  Theorem lem_body_after t Θ fd :
    TValid DD FD t → tconcl t = JFun (MkFJ Θ fd) → (∀ k, subtree_at t [0] = Some k → ClauseComplete k) →
    ∀ a lab, label_at t (0 :: a) = Some lab → lrule lab = RAfter →
    ∃ Θk Gk Ωk e0 τk Ωk' l t', lconcl lab = JExp (MkEJ Θk Gk Ωk (ELetLoc l (LAfter t') e0) τk Ωk') ∧
      (loc_atom (lty_loc t') = loc_atom (lty_loc (sch_res (fd_scheme fd))) ∨
       ((∃ q labq ρ, label_at t (0 :: q) = Some labq ∧ letloc_bind labq = Some (loc_atom (lty_loc t'), ρ)) ∧
        loc_atom (lty_loc t') ∈ expr_letlocs (fd_body fd))).
  Proof.
    intros Hv Hc Hcc a lab Hl Hr.
    destruct t as [[r J] ks]. unfold tconcl in Hc. simpl in Hc. subst J.
    destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R0 L];
      try (apply TValid_adequacy in Hv as [Hr' _]; unfold RuleConcl in Hr'; simpl in Hr'; contradiction).
    apply adequacy_FunDef in Hv as (_ & k & -> & Hvk & H0). specialize (Hcc k eq_refl).
    apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hck & _ & _ & HN & <- & _).
    unfold label_at in Hl. simpl in Hl. change (label_at k a = Some lab) in Hl.
    assert (HNL : ∀ x, x ∈ Nk → loc_atom x = loc_atom (lty_loc (sch_res (fd_scheme fd)))).
    { intros x Hx. apply HN in Hx as (π & _ & ->). done. }
    destruct (body_after_core k _ _ _ _ _ _ _ _ Hvk Hcc Hck HNL a lab Hl Hr)
      as (Θk & Gk' & Ωk & e0 & τk & Ωk' & l & t' & Hlab & _ & H).
    exists Θk, Gk', Ωk, e0, τk, Ωk', l, t'. split; [done|]. destruct H as [[_ H]|(q & labq & ρ & Hq & Hb)]; [by left|right].
    split; [exists q, labq, ρ; split; [unfold label_at; simpl; exact Hq|done]|].
    destruct (binder_in_letlocs q k labq _ ρ Hvk ltac:(by rewrite Hck) Hq Hb) as (s & Hs & Hin).
    rewrite Hck in Hs. injection Hs as <-. exact Hin.
  Qed.
End after.

(** * Clause-completeness, coherence: results

    - [TValid_shape]: a valid node is an instance of one of the rules, at
      the subject form that rule types; each proof below then reads the
      rule's own adequacy statement ([SoCal.Results.Typing]).
    - [AllNodes_node]: a property of every node, at a node.
    - [lem_clause_complete_declared], [lem_clause_complete_declared_pat]
      (lem:clause-complete-declared): under [⊢data], declared [Θ] lookups at
      the regions of the subject, the variable environment and (for a
      clause) the scrutinee, and declared [letregion] annotations, the
      derivation is clause-complete. The proof follows region support
      through the derivation's inputs; it reads no coherence or adequacy
      result.
    - [lem_located_coherent] (lem:located-coherent): a clause-complete
      derivation's located result agrees with its position. No [⊢data], no
      coherent inputs.
    - [lem_annotations_coherent] (lem:annotations-coherent, both parts): result
      coherence, subject located types coherent under the subject's
      [letregion] binders, the [start] property, and every node's triple
      coherent at that node's own [Θ]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Rename Admission Coherent.

(** Membership in a concrete list, case by case. *)
Ltac list_mem H :=
  repeat match type of H with
  | _ ∈ [] => by apply not_elem_of_nil in H
  | _ ∈ _ :: _ => apply elem_of_cons in H as [H|H]
  end.

(** ** Valid nodes, by rule *)

Section shape.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma TValid_RuleConcl lab ks : TValid DD FD (RNode lab ks) → RuleConcl DD FD lab.
  Proof. by intros [H _]%TValid_adequacy. Qed.

  Theorem TValid_shape lab ks :
    TValid DD FD (RNode lab ks) →
    (∃ j, lab = MkTLabel RVar (JExp j)) ∨
    (∃ j, lab = MkTLabel RConcLoc (JExp j)) ∨
    (∃ ts xs ef Θ G Ω f locs args t Ω',
       lab = MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω (EApp f locs args) t Ω'))) ∨
    (∃ τs Ls Ls' Θ G Ω K l args t Ω',
       lab = MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θ G Ω (EData K l args) t Ω'))) ∨
    (∃ mid Θ Γ Σ C Ω x t1 e1 e2 t Ω',
       lab = MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) t Ω'))) ∨
    (∃ Θ s Γ Σ C Ω K bs e t Ω',
       lab = MkTLabel RPattern (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) t Ω'))) ∨
    (∃ s Θ G Ω v pats t Ω', lab = MkTLabel (RCase s) (JExp (MkEJ Θ G Ω (ECase v pats) t Ω'))) ∨
    (∃ Θ Γ Σ C A N U l R τ e t Ω',
       lab = MkTLabel RStart (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) t Ω'))) ∨
    (∃ τs L0 Θ Γ Σ C A N U l l' K e t Ω',
       lab = MkTLabel (RTags τs L0) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) t Ω'))) ∨
    (∃ Θ Γ Σ C A N U l l' K jj t0 e t Ω',
       lab = MkTLabel RField (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) t Ω'))) ∨
    (∃ Θ Γ Σ C A N U l t' e t Ω',
       lab = MkTLabel RAfter (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) t Ω'))) ∨
    (∃ A2 U2 Θ G A N U R τa e t Ω',
       lab = MkTLabel (RLetRegion A2 U2) (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t Ω'))) ∨
    (∃ Nb Θ fd, lab = MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ∨
    (∃ R L Θ P t Ω', lab = MkTLabel (RProgram R L) (JProg (MkPrJ Θ P t Ω'))).
  Proof.
    intros Hv%TValid_RuleConcl. destruct lab as [r J].
    Ltac pick := repeat (match goal with
                         | |- _ ∨ _ => first [left; repeat eexists; reflexivity | right]
                         | _ => repeat eexists; reflexivity
                         end).
    destruct r; destruct J as [[Θ [Γ Σ C] [A N U] e t [A' N' U']]|[Θ sc [Γ Σ C] [A N U] p t [A' N' U']]|[Θ fd]|[Θ P t Ω']];
      unfold RuleConcl in Hv; simpl in Hv; try contradiction;
      try (destruct e as [| | | | l [] | |]; simpl in Hv; try contradiction);
      try (destruct p; simpl in Hv); pick.
  Qed.
End shape.

Lemma AllNodes_node (P : TLabel → Prop) lab ks :
  AllNodes P (RNode lab ks) ↔ P lab ∧ Forall (AllNodes P) ks.
Proof.
  unfold AllNodes. split.
  - intros H. split; [by apply (H [])|]. apply Forall_forall. intros k Hk p l Hl.
    apply elem_of_list_lookup in Hk as [i Hi]. apply (H (i :: p)). unfold label_at in *. by rewrite subtree_at_cons, Hi.
  - intros [H0 Hks] [|i p] l Hl.
    + by injection Hl as <-.
    + unfold label_at in Hl. rewrite subtree_at_cons in Hl. destruct (ks !! i) as [k|] eqn:Hk; [|done].
      simpl in Hl. eapply Forall_lookup_1 in Hks; [|exact Hk]. by apply (Hks p l).
Qed.

(** ** Names *)

Lemma elem_of_tenv_names Γ n : n ∈ tenv_names Γ ↔ ∃ x t, Γ !! x = Some t ∧ (n = NVar x ∨ n ∈ lty_names t).
Proof.
  unfold tenv_names. rewrite elem_of_list_join. split.
  - intros (l & Hn & Hl). apply elem_of_list_fmap in Hl as ([x t] & -> & Hxt). apply elem_of_map_to_list in Hxt.
    exists x, t. split; [done|]. by apply elem_of_cons in Hn.
  - intros (x & t & Hxt & Hn). exists (NVar x :: lty_names t). split; [by apply elem_of_cons|].
    apply elem_of_list_fmap. exists (x, t). split; [done|]. by apply elem_of_map_to_list.
Qed.

Lemma tenv_names_insert Γ x t n : n ∈ tenv_names (<[x := t]> Γ) → n = NVar x ∨ n ∈ lty_names t ∨ n ∈ tenv_names Γ.
Proof.
  intros (y & u & Hy & Hn)%elem_of_tenv_names. apply lookup_insert_Some in Hy as [[<- <-]|[Hne Hy]].
  - destruct Hn as [->|Hn]; [by left|by right; left].
  - right; right. apply elem_of_tenv_names. by exists y, u.
Qed.

Lemma tenv_names_bind_vars Γ bs n :
  n ∈ tenv_names (bind_vars Γ bs) → n ∈ tenv_names Γ ∨ ∃ b, b ∈ bs ∧ (n = NVar b.1 ∨ n ∈ lty_names b.2).
Proof.
  unfold bind_vars. revert Γ. induction bs as [|b bs IH]; intros Γ Hn; simpl in Hn; [by left|].
  destruct (IH _ Hn) as [Hn'|(b' & Hb' & Hn')].
  - apply tenv_names_insert in Hn' as [->|[Hn'|Hn']]; [right; exists b; split; [by left|by left]
      |right; exists b; split; [by left|by right]|by left].
  - right. exists b'. split; [by right|done].
Qed.

Lemma lookup_bind_vars Γ bs x t : bind_vars Γ bs !! x = Some t → Γ !! x = Some t ∨ (x, t) ∈ bs.
Proof.
  unfold bind_vars. revert Γ. induction bs as [|[y u] bs IH]; intros Γ H; simpl in H; [by left|].
  destruct (IH _ H) as [H'|H']; [|by right; right].
  apply lookup_insert_Some in H' as [[<- <-]|[_ H']]; [right; left|by left].
Qed.

Lemma elem_of_pat_names_binder K bs e b n : b ∈ bs → n ∈ lty_names b.2 → n ∈ pat_names (PClause K bs e).
Proof.
  intros Hb Hn. simpl. apply elem_of_app. left. apply elem_of_list_join. exists (NVar b.1 :: lty_names b.2).
  split; [by right|]. apply elem_of_list_fmap. by exists b.
Qed.

Lemma elem_of_case_names v pats i p n : pats !! i = Some p → n ∈ pat_names p → n ∈ expr_names (ECase v pats).
Proof.
  intros Hi Hn. simpl. apply elem_of_app. right. apply elem_of_list_join. exists (pat_names p).
  split; [done|]. apply elem_of_list_In, in_map, elem_of_list_In. by eapply elem_of_list_lookup_2.
Qed.

Lemma elem_of_case_lr v pats i p x : pats !! i = Some p → x ∈ pat_lr_binders p → x ∈ lr_binders (ECase v pats).
Proof.
  intros Hi Hx. simpl. apply elem_of_list_join. exists (pat_lr_binders p).
  split; [done|]. apply elem_of_list_In, in_map, elem_of_list_In. by eapply elem_of_list_lookup_2.
Qed.

Lemma elem_of_mjoin_args (args : list Val) i v n : args !! i = Some v → n ∈ val_names v → n ∈ mjoin (val_names <$> args).
Proof.
  intros Hi Hn. apply elem_of_list_join. exists (val_names v). split; [done|].
  apply elem_of_list_fmap. exists v. split; [done|]. by eapply elem_of_list_lookup_2.
Qed.

(** ** Declared types and constructors *)

(** A datatype reached from a declared one along a path is declared. *)
Lemma TypeAt_declared DD τ π τ' : WfDecl DD → Declared DD τ → TypeAt DD τ π τ' → Declared DD τ'.
Proof.
  intros Hwf Hd Ht. induction Ht as [τ|τ τj τ' κ π _ Htf _ IH]; [done|].
  apply IH. by eapply TypeOfField_declared.
Qed.

(** ** Value premises (lem:inversion at a value subject) *)

Section value.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A valid derivation of a value is T-Var or T-Concrete-Loc: its located
      type is [Γ(x)] or stands in the subject; it is in [Σ]; and it agrees
      with its position. *)
  Lemma value_premise k Θ G Ω v s Ω' :
    TValid DD FD k → tconcl k = JExp (MkEJ Θ G Ω (EVal v) s Ω') →
    TyAt DD Θ (loc_pos (lty_loc s)) (lty_ty s) ∧ lty_loc s ∈ tc_S G ∧
    match v with VVar x => tc_G G !! x = Some s | VLoc l => lty_loc s = l end.
  Proof.
    destruct k as [[r J] ks]. intros Hv Hc. unfold tconcl in Hc. simpl in Hc. subst J. pose proof (TValid_shape _ _ Hv) as Hs.
    destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U'].
    destruct Hs as [(j & Hj)|[(j & Hj)|Hs]].
    - injection Hj as -> <-. apply adequacy_Var in Hv as [Hr _]. destruct v; simpl in Hr; [|done].
      destruct Hr as (? & ? & ? & _). done.
    - injection Hj as -> <-. apply adequacy_ConcLoc in Hv as [Hr _]. destruct v; simpl in Hr; [done|].
      destruct Hr as (<- & ? & ? & _). done.
    - exfalso. repeat match goal with
        | H : _ ∨ _ |- _ => destruct H as [H|H]
        | H : ∃ _, _ |- _ => destruct H as [? H]
        end; discriminate.
  Qed.
End value.

(** ** lem:clause-complete-declared *)

Lemma DeclaredAt_mono DD Θ (occ occ' : Region → Prop) :
  DeclaredAt DD Θ occ → (∀ R, occ' R → occ R) → DeclaredAt DD Θ occ'.
Proof. intros H Hs R τ HR. by apply H, Hs. Qed.

Lemma Forall_snd_sub {A B} (P : B → Prop) (l1 l2 : list (A * B)) :
  Forall P l1.*2 → (∀ x, x ∈ l2 → x ∈ l1) → Forall P l2.*2.
Proof.
  rewrite !Forall_forall. intros H Hs y (x & -> & Hx)%elem_of_list_fmap. apply H.
  apply elem_of_list_fmap. exists x. split; [done|]. by apply Hs.
Qed.

Section clause_complete.
  Context {DD : Decls} {FD : list FunDecl} (Hwf : WfDecl DD).

  Lemma cc_finish lab ks :
    (∀ n, case_clauses lab = Some n → 1 ≤ n) →
    Forall (λ k, TValid DD FD k → CCHyp DD (tconcl k) → ClauseComplete k) ks →
    Forall (TValid DD FD) ks → (∀ k, k ∈ ks → CCHyp DD (tconcl k)) → ClauseComplete (RNode lab ks).
  Proof.
    intros Hr IH Hv Hk. apply ClauseComplete_node. split; [done|]. rewrite Forall_forall in IH, Hv |- *.
    intros k Hin. apply IH; [done|by apply Hv|by apply Hk].
  Qed.

  Lemma cc_val_child Θ G e v Ω2 s Ω2' :
    (∀ n, n ∈ val_names v → n ∈ expr_names e) →
    DeclaredAt DD Θ (λ R, NRegion R ∈ expr_names e ∨ NRegion R ∈ tenv_names (tc_G G)) →
    CCHyp DD (JExp (MkEJ Θ G Ω2 (EVal v) s Ω2')).
  Proof.
    intros Hsub H1. split; [|constructor]. eapply DeclaredAt_mono; [exact H1|]. simpl.
    intros R [HR|HR]; [left; by apply Hsub|by right].
  Qed.

  (** The derivation is clause-complete. Every hypothesis is read at the
      root: [Θ(R)] declared at the regions [R ∈ dom Θ] of the subject, [Γ]
      and (at a clause) the scrutinee's located type; and the subject's
      [letregion] annotations declared. *)
  Theorem lem_clause_complete_declared t :
    TValid DD FD t → CCHyp DD (tconcl t) → ClauseComplete t.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hh.
    pose proof (proj2 (proj1 (TValid_node _ _) Hv)) as Hks.
    pose proof (TValid_shape _ _ Hv) as Hs. simpl in Hh.
    destruct Hs as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *) apply adequacy_Var in Hv as [_ ->].
      apply cc_finish; [by intros ? [=]|done|done|by intros ? ?%not_elem_of_nil].
    - (* T-Concrete-Loc *) apply adequacy_ConcLoc in Hv as [_ ->].
      apply cc_finish; [by intros ? [=]|done|done|by intros ? ?%not_elem_of_nil].
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & G & Ω & f & locs & args & t & Ω' & ->).
      apply adequacy_App in Hv as (_ & Hlen & Hk). apply cc_finish; [by intros ? [=]|done|done|].
      intros k Hin. apply elem_of_list_lookup in Hin as [i Hi].
      destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hk i v k Hvi Hi) as (_ & a & l' & _ & _ & Hp).
      apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & -> & <- & _).
      apply (cc_val_child Θ G (EApp f locs args)); [|exact (proj1 Hh)]. intros n Hn. simpl. right. apply elem_of_app. right.
      by eapply elem_of_mjoin_args.
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & G & Ω & K & l & args & t & Ω' & ->).
      apply adequacy_Data in Hv as (_ & Hlen & Hk). apply cc_finish; [by intros ? [=]|done|done|].
      intros k Hin. apply elem_of_list_lookup in Hin as [i Hi].
      destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hk i v k Hvi Hi) as (_ & H1 & H2).
      assert (Hsub : ∀ n, n ∈ val_names v → n ∈ expr_names (EData K l args)).
      { intros n Hn. simpl. do 2 right. by eapply elem_of_mjoin_args. }
      destruct (decide (i < num_factored τs (lty_ty t))) as [Hm|Hm].
      + destruct (H1 Hm) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & -> & <- & _).
        exact (cc_val_child Θ G (EData K l args) v _ _ _ Hsub (proj1 Hh)).
      + destruct (H2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & -> & <- & _).
        exact (cc_val_child Θ G (EData K l args) v _ _ _ Hsub (proj1 Hh)).
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1). destruct Hh as [Hd Hl].
      apply cc_finish; [by intros ? [=]|done|done|]. intros k Hin. list_mem Hin; subst.
      + apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & -> & <- & _). split.
        * eapply DeclaredAt_mono; [exact Hd|]. simpl. intros R [HR|HR]; [left; set_solver|by right].
        * eapply Forall_snd_sub; [exact Hl|]. simpl. set_solver.
      + apply ExpPrem_inv in H1 as (G' & A0 & N0 & U0 & Oc & -> & <- & _). split.
        * eapply DeclaredAt_mono; [exact Hd|]. simpl. intros R [HR|HR]; [left; set_solver|].
          apply tenv_names_insert in HR as [HR|[HR|HR]]; [done|left; set_solver|by right].
        * eapply Forall_snd_sub; [exact Hl|]. simpl. set_solver.
    - (* T-Pattern *)
      destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (_ & k & -> & _ & H0). destruct Hh as [Hd Hl].
      apply cc_finish; [by intros ? [=]|done|done|]. intros k' Hin. list_mem Hin; subst.
      apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & -> & <- & _). split.
      + eapply DeclaredAt_mono; [exact Hd|]. simpl. intros R [HR|HR].
        * left. apply elem_of_app. by right.
        * apply tenv_names_bind_vars in HR as [HR|(b & Hb & [HR|HR])]; [by right; left|done|].
          left. by eapply (elem_of_pat_names_binder K).
      + done.
    - (* T-Case *)
      destruct Hs as (s & Θ & G & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as ((_ & Hcov) & Hlen & (k0 & Hk0 & Hv0 & H0) & Hk). destruct Hh as [Hd Hl].
      pose proof H0 as H0'. apply ExpPrem_inv in H0' as (G' & A0 & N0 & U0 & Oc & Hc0 & <- & _).
      destruct (value_premise _ _ _ _ _ _ _ Hv0 Hc0) as ((τR & HΘ & Ht) & _ & Hvs).
      (* The scrutinee's region occurs in [Γ] or in the subject. *)
      assert (Hocc : NRegion (pos_region (loc_pos (lty_loc s))) ∈ expr_names (ECase v pats) ∨
                     NRegion (pos_region (loc_pos (lty_loc s))) ∈ tenv_names (tc_G G)).
      { destruct v as [x|l].
        - right. apply elem_of_tenv_names. exists x, s. split; [done|]. right. unfold lty_names, loc_names. set_solver.
        - left. subst l. simpl. unfold loc_names. set_solver. }
      assert (Hdecl : Declared DD (lty_ty s)).
      { eapply TypeAt_declared; [done| |exact Ht]. by apply (Hd _ _ Hocc). }
      apply cc_finish.
      + intros n [= <-]. destruct (Ctors_nonempty _ Hwf Hdecl) as (K & τs & Hc).
        pose proof (Hcov K τs Hc) as HK. destruct pats; [by apply not_elem_of_nil in HK|simpl; lia].
      + done.
      + done.
      + intros k Hin. apply elem_of_list_lookup in Hin as [[|i] Hi].
        * rewrite Hk0 in Hi. injection Hi as <-. rewrite Hc0. apply (cc_val_child Θ G (ECase v pats)); [|exact Hd].
          intros n Hn. simpl. apply elem_of_app. by left.
        * destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hi; lia|].
          destruct (Hk i p k Hp Hi) as (_ & Hpp). apply PatPrem_inv in Hpp as (G2 & A2 & N2 & U2 & O2 & -> & <- & _).
          split.
          -- eapply DeclaredAt_mono; [exact Hd|]. simpl. intros R [HR|[HR|HR]].
             ++ left. by eapply elem_of_case_names.
             ++ by right.
             ++ unfold lty_names, loc_names, pos_names in HR. apply elem_of_cons in HR as [HR|HR]; [done|].
                apply elem_of_list_singleton in HR. injection HR as ->. done.
          -- eapply Forall_snd_sub; [exact Hl|]. intros x Hx. by eapply elem_of_case_lr.
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (_ & k & -> & _ & H0). destruct Hh as [Hd Hl].
      apply cc_finish; [by intros ? [=]|done|done|]. intros k' Hin. list_mem Hin; subst.
      apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & -> & <- & _). split; [|done].
      eapply DeclaredAt_mono; [exact Hd|]. simpl. intros R' [HR|HR]; [left; set_solver|by right].
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (_ & k & -> & _ & H0). destruct Hh as [Hd Hl].
      apply cc_finish; [by intros ? [=]|done|done|]. intros k' Hin. list_mem Hin; subst.
      apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & -> & <- & _). split; [|done].
      eapply DeclaredAt_mono; [exact Hd|]. simpl. intros R' [HR|HR]; [left; set_solver|by right].
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (_ & k & -> & _ & H0). destruct Hh as [Hd Hl].
      apply cc_finish; [by intros ? [=]|done|done|]. intros k' Hin. list_mem Hin; subst.
      apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & -> & <- & _). split; [|done].
      eapply DeclaredAt_mono; [exact Hd|]. simpl. intros R' [HR|HR]; [left; set_solver|by right].
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (_ & k & -> & _ & H0). destruct Hh as [Hd Hl].
      apply cc_finish; [by intros ? [=]|done|done|]. intros k' Hin. list_mem Hin; subst.
      apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & -> & <- & _). split; [|done].
      eapply DeclaredAt_mono; [exact Hd|]. simpl. intros R' [HR|HR]; [left; set_solver|by right].
    - (* T-LetRegion: the child is read at [Θ[R ↦ τ_ann]] *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & t & Ω' & ->).
      apply adequacy_LetRegion in Hv as (_ & k & -> & _ & H0). destruct Hh as [Hd Hl].
      apply cc_finish; [by intros ? [=]|done|done|]. intros k' Hin. list_mem Hin; subst.
      apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & -> & <- & _). simpl in Hl.
      apply Forall_cons in Hl as [Hτa Hl]. split; [|done].
      intros R' τ HR' HL. apply lookup_insert_Some in HL as [[<- <-]|[Hne HL]]; [done|].
      apply (Hd R' τ); [|done]. simpl in *. destruct HR' as [HR'|HR']; [left; set_solver|by right].
    - (* T-FunctionDef: not an expression or clause judgment *)
      destruct Hs as (Nb & Θ & fd & ->). done.
    - (* T-Program *)
      destruct Hs as (R & L & Θ & P & t & Ω' & ->). done.
  Qed.
End clause_complete.

Corollary lem_clause_complete_declared_exp {DD FD} t Θ G Ω e τ̂ Ω' :
  WfDecl DD → TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
  DeclaredAt DD Θ (λ R, NRegion R ∈ expr_names e ∨ NRegion R ∈ tenv_names (tc_G G)) →
  Forall (Declared DD) (lr_binders e).*2 → ClauseComplete t.
Proof. intros Hwf Hv Hc Hd Hl. apply (lem_clause_complete_declared (FD := FD) Hwf); [done|]. rewrite Hc. by split. Qed.

Corollary lem_clause_complete_declared_pat {DD FD} t Θ s G Ω p τ̂ Ω' :
  WfDecl DD → TValid DD FD t → tconcl t = JPat (MkPJ Θ s G Ω p τ̂ Ω') →
  DeclaredAt DD Θ (λ R, NRegion R ∈ pat_names p ∨ NRegion R ∈ tenv_names (tc_G G) ∨ NRegion R ∈ lty_names s) →
  Forall (Declared DD) (pat_lr_binders p).*2 → ClauseComplete t.
Proof. intros Hwf Hv Hc Hd Hl. apply (lem_clause_complete_declared (FD := FD) Hwf); [done|]. rewrite Hc. by split. Qed.

(** ** lem:located-coherent *)

Lemma LtyCoherent_TyAt DD Θ t : LtyCoherent DD Θ t ↔ TyAt DD Θ (loc_pos (lty_loc t)) (lty_ty t).
Proof.
  split.
  - intros (τR & HΘ & _ & Ht). by exists τR.
  - intros (τR & HΘ & Ht). exists τR. split_and!; [done|by eapply TypeAt_PathOf|done].
Qed.

(** The located result of a judgment, at its own [Θ]. *)
Definition ResultAgrees (DD : Decls) (J : Judg) : Prop :=
  match J with
  | JExp j => TyAt DD (ej_theta j) (loc_pos (lty_loc (ej_t j))) (lty_ty (ej_t j))
  | JPat j => TyAt DD (pj_theta j) (loc_pos (lty_loc (pj_t j))) (lty_ty (pj_t j))
  | _ => True
  end.

Section located.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A clause-complete derivation's located result agrees with its
      position. *)
  Theorem lem_located_coherent t : TValid DD FD t → ClauseComplete t → ResultAgrees DD (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc.
    apply ClauseComplete_node in Hcc as [Hroot Hcck].
    assert (Hk : ∀ k, k ∈ ks → TValid DD FD k → ResultAgrees DD (tconcl k)).
    { intros k Hk Hvk. rewrite Forall_forall in IH, Hcck. by apply IH, Hcck. }
    pose proof (TValid_shape _ _ Hv) as Hs.
    destruct Hs as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - apply adequacy_Var in Hv as [Hr _]. destruct j as [Θ [Γ Σ C] Ω [[x|l]| | | | | |] t Ω']; try done.
      by destruct Hr as (_ & _ & ? & _).
    - apply adequacy_ConcLoc in Hv as [Hr _]. destruct j as [Θ [Γ Σ C] Ω [[x|l]| | | | | |] t Ω']; try done.
      destruct Hr as (<- & _ & ? & _). done.
    - destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & f & locs & args & t & [A' N' U'] & ->).
      apply adequacy_App in Hv as (Hr & _). by destruct Hr as (_ & _ & _ & _ & _ & _ & _ & ? & _).
    - destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & t & [A' N' U'] & ->).
      apply adequacy_Data in Hv as (Hr & _). destruct Hr as (<- & _ & ? & _). done.
    - destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & _ & Hv1 & _ & H1).
      apply ExpPrem_inv in H1 as (G' & A0 & N0 & U0 & Oc & Hc & _). pose proof (Hk k1 ltac:(set_solver) Hv1) as H.
      by rewrite Hc in H.
    - destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (_ & k & -> & Hvk & H0).
      apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & Hc & _). pose proof (Hk k ltac:(set_solver) Hvk) as H.
      by rewrite Hc in H.
    - destruct Hs as (s & Θ & G & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (_ & Hlen & _ & Hkp).
      destruct pats as [|p pats]; [specialize (Hroot 0 eq_refl); lia|].
      destruct (lookup_lt_is_Some_2 ks 1) as [k Hk1]; [simpl in Hlen; lia|].
      destruct (Hkp 0 p k eq_refl Hk1) as [Hvk Hp].
      apply PatPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & Hc & _).
      pose proof (Hk k ltac:(by eapply elem_of_list_lookup_2) Hvk) as H. by rewrite Hc in H.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (_ & k & -> & Hvk & H0).
      apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & Hc & _). pose proof (Hk k ltac:(set_solver) Hvk) as H.
      by rewrite Hc in H.
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (_ & k & -> & Hvk & H0).
      apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & Hc & _). pose proof (Hk k ltac:(set_solver) Hvk) as H.
      by rewrite Hc in H.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (_ & k & -> & Hvk & H0).
      apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & Hc & _). pose proof (Hk k ltac:(set_solver) Hvk) as H.
      by rewrite Hc in H.
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (_ & k & -> & Hvk & H0).
      apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & Hc & _). pose proof (Hk k ltac:(set_solver) Hvk) as H.
      by rewrite Hc in H.
    - (* T-LetRegion: the premise's agreement at [Θ[R ↦ τ_ann]], at a region other than [R]. *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & t & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & H0). destruct Hr as (_ & _ & Hne & _).
      apply ExpPrem_inv in H0 as (G' & A0 & N0 & U0 & Oc & Hc & _). pose proof (Hk k ltac:(set_solver) Hvk) as H.
      rewrite Hc in H. simpl in *. destruct H as (τR & HΘ & Ht). exists τR. split; [|done].
      by rewrite lookup_insert_ne in HΘ.
    - by destruct Hs as (Nb & Θ & fd & ->).
    - by destruct Hs as (R & L & Θ & P & t & Ω' & ->).
  Qed.
End located.

(** ** lem:annotations-coherent *)

Section coherence_facts.
  Context {DD : Decls}.

  (** Coherence reads [Θ] only at the located type's own region. *)
  Lemma LtyCoherent_ext Θ1 Θ2 t :
    Θ1 !! pos_region (loc_pos (lty_loc t)) = Θ2 !! pos_region (loc_pos (lty_loc t)) →
    LtyCoherent DD Θ1 t → LtyCoherent DD Θ2 t.
  Proof. intros Heq (τR & H & ?). exists τR. by rewrite <-Heq. Qed.

  Lemma LtyCoherent_insert_fresh Θ R τ t : Θ !! R = None → LtyCoherent DD Θ t → LtyCoherent DD (<[R := τ]> Θ) t.
  Proof.
    intros HR Hc. apply (LtyCoherent_ext Θ); [|done]. destruct Hc as (τR & H & _).
    rewrite lookup_insert_ne; [done|]. intros ->. congruence.
  Qed.

  (** A triple coherent at [Θ] is coherent at [Θ[R ↦ τ]], [R ∉ dom Θ]. *)
  Lemma CoherentCtx_insert_fresh Θ R τ G : Θ !! R = None → CoherentCtx DD Θ G → CoherentCtx DD (<[R := τ]> Θ) G.
  Proof.
    intros HR (H1 & H2 & H3 & H4). split_and!.
    - intros x t Hx. apply LtyCoherent_insert_fresh; [done|by eapply H1].
    - intros l Hl. destruct (H2 l Hl) as (τR & HL & Hp). exists τR. split; [|done].
      rewrite lookup_insert_ne; [done|]. intros ->. congruence.
    - intros l R' τ' Hl. pose proof (H3 _ _ _ Hl) as HL. rewrite lookup_insert_ne; [done|]. intros ->. congruence.
    - intros l le t Hl Ht. apply LtyCoherent_insert_fresh; [done|by eapply H4].
  Qed.

  Lemma CoherentUnder_of Θ bs t : LtyCoherent DD Θ t → CoherentUnder DD Θ bs t.
  Proof. by left. Qed.

  Lemma CoherentUnder_mono Θ bs bs' t : (∀ x, x ∈ bs → x ∈ bs') → CoherentUnder DD Θ bs t → CoherentUnder DD Θ bs' t.
  Proof. intros Hs [H|(τ & Hb & H)]; [by left|right; exists τ; split; [by apply Hs|done]]. Qed.

  (** Read under a [letregion R : τ_a] binder: coherent at [Θ[R ↦ τ_a]] under
      the body's binders is coherent at [Θ] under them and that binder. *)
  Lemma CoherentUnder_letregion Θ R τa bs t :
    Θ !! R = None → CoherentUnder DD (<[R := τa]> Θ) bs t → CoherentUnder DD Θ ((R, τa) :: bs) t.
  Proof.
    intros HR [H|(τ & Hb & H)].
    - destruct (decide (pos_region (loc_pos (lty_loc t)) = R)) as [Heq|Hne].
      + right. exists τa. rewrite Heq. split; [by left|]. apply (LtyCoherent_ext (<[R := τa]> Θ)); [|done].
        by rewrite Heq.
      + left. apply (LtyCoherent_ext (<[R := τa]> Θ)); [by rewrite lookup_insert_ne|done].
    - right. exists τ. split; [by right|]. apply (LtyCoherent_ext (<[pos_region (loc_pos (lty_loc t)) := τ]> (<[R := τa]> Θ)));
        [by rewrite !lookup_insert|done].
  Qed.

  (** [⊢data]'s field ordering: within a constructor of [τ], the field at
      index [i] (zero-based) is factored exactly when [i < m]. *)
  Lemma filter_len_prefix (l : list Ty) τ m :
    m ≤ length l → (∀ i x, i < m → l !! i = Some x → x ≠ τ) → (∀ i x, m ≤ i → l !! i = Some x → x = τ) →
    length (filter (λ x, x ≠ τ) l) = m.
  Proof.
    revert m. induction l as [|x l IH]; intros m Hm H1 H2; simpl in *; [lia|].
    rewrite filter_cons. destruct m as [|m].
    - rewrite decide_False; [|specialize (H2 0 x ltac:(lia) eq_refl); tauto].
      apply IH; [lia|intros; lia|]. intros i y _ Hy. by apply (H2 (Datatypes.S i)); [lia|].
    - rewrite decide_True; [|by apply (H1 0 x); [lia|]]. simpl. f_equal. apply IH; [lia| |].
      + intros i y Hi Hy. by apply (H1 (Datatypes.S i)); [lia|].
      + intros i y Hi Hy. by apply (H2 (Datatypes.S i)); [lia|].
  Qed.

  Lemma num_factored_spec τ K τs i τi :
    WfDecl DD → InCtors DD τ K τs → τs !! i = Some τi → (i < num_factored τs τ ↔ τi ≠ τ).
  Proof.
    intros Hwf (d & Hd & Hn & HK) Hi. destruct (wf_ordered _ Hwf d K τs Hd HK) as (m & Hm & Hf & Hs).
    rewrite Hn in Hf, Hs.
    assert (Hnf : num_factored τs τ = m).
    { apply filter_len_prefix; [done| |].
      - intros j x Hj Hx. apply (Hf (Datatypes.S j)); [lia|lia|]. by rewrite Nat.sub_1_r.
      - intros j x Hj Hx. apply (Hs (Datatypes.S j)); [lia|]. by rewrite Nat.sub_1_r. }
    rewrite Hnf. split.
    - intros Him. apply (Hf (Datatypes.S i)); [lia|lia|]. by rewrite Nat.sub_1_r.
    - intros Hne. destruct (decide (i < m)); [done|]. exfalso. apply Hne. apply (Hs (Datatypes.S i)); [lia|].
      by rewrite Nat.sub_1_r.
  Qed.

  (** A clause binder's annotation, at the position T-Pattern gives it, is
      coherent when the scrutinee's is. *)
  Lemma binder_coherent Θ s K τs i τi (ρ : Pos) :
    WfDecl DD → LtyCoherent DD Θ s → InCtors DD (lty_ty s) K τs → τs !! i = Some τi →
    ρ = (if decide (i < num_factored τs (lty_ty s)) then pos_extend (loc_pos (lty_loc s)) [MkKey K (Datatypes.S i)]
         else loc_pos (lty_loc s)) →
    ∀ L, LtyCoherent DD Θ (MkLTy τi (MkLoc L ρ)).
  Proof.
    intros Hwf (τR & HΘ & Hp & Ht) Hc Hi -> L. pose proof (num_factored_spec _ _ _ _ _ Hwf Hc Hi) as Hm.
    destruct (decide _) as [Hlt|Hge].
    - assert (Hfac : InFac DD (lty_ty s) (MkKey K (Datatypes.S i))).
      { exists τs, τi. simpl. rewrite Nat.sub_0_r. split_and!; [done|lia|done|by apply Hm]. }
      assert (Htf : TypeOfField DD K (Datatypes.S i) τi).
      { apply (TypeOfField_of_InCtors (lty_ty s) K τs); [apply Hwf|done|lia|simpl; by rewrite Nat.sub_0_r]. }
      exists τR. simpl. split_and!; [done| |].
      + apply (PathOf_app _ _ (lty_ty s)); [done|]. econstructor; [done|exact Htf|constructor].
      + apply (TypeAt_app _ _ (lty_ty s)); [done|]. econstructor; [done|exact Htf|constructor].
    - assert (τi = lty_ty s) as -> by (destruct (decide (τi = lty_ty s)); [done|]; exfalso; apply Hge, Hm; done).
      exists τR. split_and!; done.
  Qed.
End coherence_facts.

(** The subject conclusions: every located type coherent under the
    subject's [letregion] binders, and every [start R : τ] with [Θ(R) = τ]
    or a binder [letregion R : τ]. *)
Definition SubjCoherent (DD : Decls) (Θ : Theta) (ltys : list LTy) (starts lrs : list (Region * Ty)) : Prop :=
  (∀ t, t ∈ ltys → CoherentUnder DD Θ lrs t) ∧ (∀ R τ, (R, τ) ∈ starts → Θ !! R = Some τ ∨ (R, τ) ∈ lrs).

(** The four conclusions, at a judgment's own [Θ], given a coherent input
    triple (and, at a clause, a coherent scrutinee). *)
Definition AnnCoherent (DD : Decls) (J : Judg) (t : rtree TLabel) : Prop :=
  match J with
  | JExp (MkEJ Θ G _ e τ̂ _) =>
      CoherentCtx DD Θ G →
      LtyCoherent DD Θ τ̂ ∧ SubjCoherent DD Θ (expr_ltys e) (expr_starts e) (lr_binders e) ∧ AllNodes (NodeCoherent DD) t
  | JPat (MkPJ Θ s G _ p τ̂ _) =>
      CoherentCtx DD Θ G → LtyCoherent DD Θ s →
      LtyCoherent DD Θ τ̂ ∧ SubjCoherent DD Θ (pat_ltys p) (pat_starts p) (pat_lr_binders p) ∧ AllNodes (NodeCoherent DD) t
  | _ => True
  end.

Section annotations.
  Context {DD : Decls} {FD : list FunDecl} (Hwf : WfDecl DD).

  Lemma subj_nil Θ lrs : SubjCoherent DD Θ [] [] lrs.
  Proof. split; [by intros ? ?%not_elem_of_nil|by intros ? ? ?%not_elem_of_nil]. Qed.

  Lemma subj_app Θ l1 l2 s1 s2 b1 b2 :
    SubjCoherent DD Θ l1 s1 b1 → SubjCoherent DD Θ l2 s2 b2 → SubjCoherent DD Θ (l1 ++ l2) (s1 ++ s2) (b1 ++ b2).
  Proof.
    intros [H1 S1] [H2 S2]. split.
    - intros t [Ht|Ht]%elem_of_app; eapply CoherentUnder_mono; [|by apply H1| |by apply H2]; set_solver.
    - intros R τ [Hr|Hr]%elem_of_app; [destruct (S1 _ _ Hr) as [?|?]|destruct (S2 _ _ Hr) as [?|?]];
        [by left|right; set_solver|by left|right; set_solver].
  Qed.

  Lemma subj_mjoin Θ (f : Pat → list LTy) (g h : Pat → list (Region * Ty)) pats :
    (∀ p, p ∈ pats → SubjCoherent DD Θ (f p) (g p) (h p)) →
    SubjCoherent DD Θ (mjoin (List.map f pats)) (mjoin (List.map g pats)) (mjoin (List.map h pats)).
  Proof.
    induction pats as [|p pats IH]; intros H; simpl; [apply subj_nil|].
    apply subj_app; [apply H; by left|apply IH; intros q Hq; apply H; by right].
  Qed.

  Lemma ctx_insert_lty Θ Γ Σ C x t :
    CoherentCtx DD Θ (MkTyCtx Γ Σ C) → LtyCoherent DD Θ t →
    CoherentCtx DD Θ (MkTyCtx (<[x := t]> Γ) (Σ ∪ {[lty_loc t]}) C).
  Proof.
    intros (H1 & H2 & H3 & H4) Ht. split_and!; try done; simpl in *.
    - intros y u Hy. apply lookup_insert_Some in Hy as [[_ <-]|[_ Hy]]; [done|by eapply H1].
    - intros l [Hl|Hl]%elem_of_union; [by apply H2|]. apply elem_of_singleton in Hl as ->.
      destruct Ht as (τR & ? & ? & _). by exists τR.
  Qed.

  Lemma ctx_insert_le Θ Γ Σ C l le :
    CoherentCtx DD Θ (MkTyCtx Γ Σ C) →
    (∀ R τ, le = LStart R τ → Θ !! R = Some τ) → (∀ t, t ∈ le_ltys le → LtyCoherent DD Θ t) →
    CoherentCtx DD Θ (MkTyCtx Γ Σ (<[l := le]> C)).
  Proof.
    intros (H1 & H2 & H3 & H4) Hs Hl. split_and!; try done; simpl in *.
    - intros l' R τ Hl'. apply lookup_insert_Some in Hl' as [[_ Heq]|[_ Hl']]; [by apply (Hs _ _ Heq)|by eapply H3].
    - intros l' le' t Hl' Ht. apply lookup_insert_Some in Hl' as [[_ <-]|[_ Hl']]; [by apply Hl|by eapply H4].
  Qed.

  Theorem lem_annotations_coherent t : TValid DD FD t → ClauseComplete t → AnnCoherent DD (tconcl t) t.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc.
    pose proof (lem_located_coherent _ Hv Hcc) as Hres.
    apply ClauseComplete_node in Hcc as [Hroot Hcck].
    assert (IHk : ∀ k, k ∈ ks → TValid DD FD k → AnnCoherent DD (tconcl k) k).
    { intros k Hk Hvk. rewrite Forall_forall in IH, Hcck. by apply IH, Hcck. }
    assert (Hfin : NodeCoherent DD lab → (∀ k, k ∈ ks → AllNodes (NodeCoherent DD) k) →
                   AllNodes (NodeCoherent DD) (RNode lab ks)).
    { intros H0 Hk. apply AllNodes_node. split; [done|]. by apply Forall_forall. }
    pose proof (TValid_shape _ _ Hv) as Hs.
    destruct Hs as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      apply adequacy_Var in Hv as [Hr ->]. destruct j as [Θ [Γ Σ C] Ω e τ̂ Ω'].
      destruct e as [| | | | | |]; simpl in Hr; try contradiction. simpl in *. intros Hctx.
      split_and!; [by apply LtyCoherent_TyAt|apply subj_nil|by apply Hfin; [|intros ? ?%not_elem_of_nil]].
    - (* T-Concrete-Loc *)
      apply adequacy_ConcLoc in Hv as [Hr ->]. destruct j as [Θ [Γ Σ C] Ω e τ̂ Ω'].
      destruct e as [| | | | | |]; simpl in Hr; try contradiction. simpl in *. intros Hctx.
      split_and!; [by apply LtyCoherent_TyAt|apply subj_nil|by apply Hfin; [|intros ? ?%not_elem_of_nil]].
    - (* T-App: value premises at the conclusion's components *)
      destruct Hs as (ts & xs & ef & Θ & G & Ω & f & locs & args & τ̂ & Ω' & ->).
      apply adequacy_App in Hv as (_ & Hlen & Hk). simpl in *. intros Hctx.
      split_and!; [by apply LtyCoherent_TyAt|apply subj_nil|]. apply Hfin; [done|].
      intros k Hin. apply elem_of_list_lookup in Hin as [i Hi].
      destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hk i v k Hvi Hi) as (Hvk & a & l' & _ & _ & Hp).
      apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & Hc & <- & _).
      pose proof (IHk k ltac:(by eapply elem_of_list_lookup_2) Hvk) as H. rewrite Hc in H. by apply H.
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & G & Ω & K & l & args & τ̂ & Ω' & ->).
      apply adequacy_Data in Hv as (_ & Hlen & Hk). simpl in *. intros Hctx.
      split_and!; [by apply LtyCoherent_TyAt|apply subj_nil|]. apply Hfin; [done|].
      intros k Hin. apply elem_of_list_lookup in Hin as [i Hi].
      destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hk i v k Hvi Hi) as (Hvk & H1 & H2).
      pose proof (IHk k ltac:(by eapply elem_of_list_lookup_2) Hvk) as H.
      destruct (decide (i < num_factored τs (lty_ty τ̂))) as [Hm|Hm].
      + destruct (H1 Hm) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & Hc & <- & _).
        rewrite Hc in H. by apply H.
      + destruct (H2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & Oc & Hc & <- & _).
        rewrite Hc in H. by apply H.
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & τ̂ & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). simpl in *. intros Hctx.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _).
      apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & _).
      pose proof (IHk k0 ltac:(set_solver) Hv0) as IH0. rewrite Hc0 in IH0. destruct (IH0 Hctx) as (Ht1 & Hs1 & Ha1).
      pose proof (IHk k1 ltac:(set_solver) Hv1) as IH1. rewrite Hc1 in IH1.
      destruct (IH1 (ctx_insert_lty _ _ _ _ _ _ Hctx Ht1)) as (Ht & Hs2 & Ha2).
      split_and!; [done| |].
      + destruct (subj_app _ _ _ _ _ _ _ Hs1 Hs2) as [Hl Hst]. split; [|done].
        intros u [->|Hu]%elem_of_cons; [by apply CoherentUnder_of|by apply Hl].
      + apply Hfin; [done|]. intros k Hk. list_mem Hk; by subst.
    - (* T-Pattern: the binders at the scrutinee's position and field positions *)
      destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & τ̂ & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk & H0). simpl in *. intros Hctx Hsc.
      destruct Hr as (Hc & _ & _ & _ & _ & Hpos).
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _).
      assert (Hb : ∀ b, b ∈ bs → LtyCoherent DD Θ b.2).
      { intros [x [τi [L ρ]]] Hb. apply elem_of_list_lookup in Hb as [i Hi].
        eapply (binder_coherent _ s K _ i τi); [done|done|exact Hc| |].
        - by rewrite list_lookup_fmap, Hi.
        - apply (Hpos i (x, MkLTy τi (MkLoc L ρ)) Hi). }
      assert (Hctx' : CoherentCtx DD Θ (MkTyCtx (bind_vars Γ bs) (bind_locs Σ bs) C)).
      { destruct Hctx as (H1 & H2 & H3 & H4). split_and!; try done; simpl in *.
        - intros y u Hy. apply lookup_bind_vars in Hy as [Hy|Hy]; [by eapply H1|by apply (Hb (y, u))].
        - intros l Hl. unfold bind_locs in Hl. apply elem_of_union in Hl as [Hl|Hl]; [by apply H2|].
          apply elem_of_list_to_set, elem_of_list_fmap in Hl as (b & -> & Hbin).
          destruct (Hb b Hbin) as (τR & ? & ? & _). by exists τR. }
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0. destruct (IH0 Hctx') as (Ht & [Hl Hst] & Ha).
      split_and!; [done| |].
      + split; [|done]. intros u [Hu|Hu]%elem_of_app; [|by apply Hl].
        apply elem_of_list_fmap in Hu as (b & -> & Hbin). by apply CoherentUnder_of, Hb.
      + apply Hfin; [done|]. intros k' Hk. list_mem Hk; by subst.
    - (* T-Case: the scrutinee's coherence is the clauses' extra hypothesis *)
      destruct Hs as (s & Θ & G & Ω & v & pats & τ̂ & Ω' & ->).
      apply adequacy_Case in Hv as (_ & Hlen & (k0 & Hk0 & Hv0 & H0) & Hkp). simpl in *. intros Hctx.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _).
      pose proof (IHk k0 ltac:(by eapply elem_of_list_lookup_2) Hv0) as IH0. rewrite Hc0 in IH0.
      destruct (IH0 Hctx) as (Hs & _ & Ha0).
      assert (Hcl : ∀ i p k, pats !! i = Some p → ks !! Datatypes.S i = Some k →
                SubjCoherent DD Θ (pat_ltys p) (pat_starts p) (pat_lr_binders p) ∧ AllNodes (NodeCoherent DD) k).
      { intros i p k Hp Hk. destruct (Hkp i p k Hp Hk) as [Hvk Hpp].
        apply PatPrem_inv in Hpp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & _).
        pose proof (IHk k ltac:(by eapply elem_of_list_lookup_2) Hvk) as IH1. rewrite Hc1 in IH1.
        by destruct (IH1 Hctx Hs) as (_ & ? & ?). }
      split_and!; [by apply LtyCoherent_TyAt| |].
      + apply subj_mjoin. intros p Hp. apply elem_of_list_lookup in Hp as [i Hp].
        destruct (lookup_lt_is_Some_2 ks (Datatypes.S i)) as [k Hk]; [apply lookup_lt_Some in Hp; lia|].
        by destruct (Hcl i p k Hp Hk).
      + apply Hfin; [done|]. intros k Hin. apply elem_of_list_lookup in Hin as [[|i] Hi].
        * rewrite Hk0 in Hi. by injection Hi as <-.
        * destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hi; lia|].
          by destruct (Hcl i p k Hp Hi).
    - (* T-LetLoc-Start: the new entry agrees at its root *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & τ̂ & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hvk & H0). destruct Hr as (_ & _ & HR & _). simpl in *. intros Hctx.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0.
      assert (Hs0 : ∀ R0 τ0, LStart R τ = LStart R0 τ0 → Θ !! R0 = Some τ0).
      { intros R0 τ0 Heq. injection Heq as <- <-. done. }
      assert (Hl0 : ∀ u, u ∈ le_ltys (LStart R τ) → LtyCoherent DD Θ u) by (intros ? ?%not_elem_of_nil; done).
      destruct (IH0 (ctx_insert_le _ _ _ _ _ _ Hctx Hs0 Hl0))
        as (Ht & [Hl Hst] & Ha).
      split_and!; [done| |].
      + split; [done|]. intros R' τ' [Hr|Hr]%elem_of_cons; [injection Hr as -> ->; by left|by apply Hst].
      + apply Hfin; [done|]. intros k' Hk. list_mem Hk; by subst.
    - (* T-LetLoc-Advance-Tags: no located type *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & τ̂ & Ω' & ->).
      apply adequacy_Tags in Hv as (_ & k & -> & Hvk & H0). simpl in *. intros Hctx.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0.
      assert (Hs0 : ∀ R0 τ0, LAdvTags l' K = LStart R0 τ0 → Θ !! R0 = Some τ0) by (intros ? ? Heq; discriminate Heq).
      assert (Hl0 : ∀ u, u ∈ le_ltys (LAdvTags l' K) → LtyCoherent DD Θ u) by (intros ? ?%not_elem_of_nil; done).
      destruct (IH0 (ctx_insert_le _ _ _ _ _ _ Hctx Hs0 Hl0)) as (Ht & Hsub & Ha).
      split_and!; [done|done|]. apply Hfin; [done|]. intros k' Hk. list_mem Hk; by subst.
    - (* T-LetLoc-Advance-Field: the path half from [Σ]'s coherence (no chain
         equation at [j = 1]), the type from [TypeOfField] *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & τ̂ & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hvk & H0). simpl in *. intros Hctx.
      destruct Hr as (_ & Hp0 & _ & _ & HΣ & _ & Htf & _).
      assert (Ht0 : LtyCoherent DD Θ t0).
      { destruct Hctx as (_ & H2 & _ & _). destruct (H2 _ HΣ) as (τR & HΘ & Hpo). simpl in HΣ.
        rewrite Hp0 in HΘ, Hpo. simpl in HΘ, Hpo.
        destruct (PathOf_TypeAt _ _ Hpo) as [τ' Ht'].
        destruct (TypeAt_app_inv _ _ _ _ Ht') as (τπ & _ & Hκ).
        apply TypeAt_cons_inv in Hκ as (_ & τj & Htj & Hnil). apply TypeAt_nil_inv in Hnil. subst τ'. simpl in Htj.
        assert (τj = lty_ty t0) as Hj by exact (TypeOfField_functional _ _ _ _ Htj Htf). subst τj.
        unfold LtyCoherent. rewrite Hp0. simpl. exists τR. split_and!; done. }
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0.
      assert (Hs0 : ∀ R0 τ0, (LAdvField l' K jj t0) = LStart R0 τ0 → Θ !! R0 = Some τ0) by (intros ? ? Heq; discriminate Heq).
      assert (Hl0 : ∀ u, u ∈ le_ltys (LAdvField l' K jj t0) → LtyCoherent DD Θ u) by (intros u Hu; apply elem_of_list_singleton in Hu; by subst).
      destruct (IH0 (ctx_insert_le _ _ _ _ _ _ Hctx Hs0 Hl0)) as (Ht & [Hl Hst] & Ha).
      split_and!; [done| |].
      + split; [|done]. intros u [->|Hu]%elem_of_cons; [by apply CoherentUnder_of|by apply Hl].
      + apply Hfin; [done|]. intros k' Hk. list_mem Hk; by subst.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & τ̂ & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hvk & H0). simpl in *. intros Hctx.
      destruct Hr as (Hpl & _ & _ & HT & _).
      assert (Ht' : LtyCoherent DD Θ t') by (apply LtyCoherent_TyAt; by rewrite Hpl).
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0.
      assert (Hs0 : ∀ R0 τ0, (LAfter t') = LStart R0 τ0 → Θ !! R0 = Some τ0) by (intros ? ? Heq; discriminate Heq).
      assert (Hl0 : ∀ u, u ∈ le_ltys (LAfter t') → LtyCoherent DD Θ u) by (intros u Hu; apply elem_of_list_singleton in Hu; by subst).
      destruct (IH0 (ctx_insert_le _ _ _ _ _ _ Hctx Hs0 Hl0)) as (Ht & [Hl Hst] & Ha).
      split_and!; [done| |].
      + split; [|done]. intros u [->|Hu]%elem_of_cons; [by apply CoherentUnder_of|by apply Hl].
      + apply Hfin; [done|]. intros k' Hk. list_mem Hk; by subst.
    - (* T-LetRegion: the body read at [Θ[R ↦ τ_ann]], its own environment *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & τ̂ & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & H0). destruct Hr as (HR & _). simpl in *. intros Hctx.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _).
      pose proof (IHk k ltac:(set_solver) Hvk) as IH0. rewrite Hc0 in IH0.
      destruct (IH0 (CoherentCtx_insert_fresh _ _ _ _ HR Hctx)) as (_ & [Hl Hst] & Ha).
      split_and!; [by apply LtyCoherent_TyAt| |].
      + split.
        * intros u Hu. by apply CoherentUnder_letregion, Hl.
        * intros R' τ' Hr. destruct (Hst _ _ Hr) as [HL|HL].
          -- apply lookup_insert_Some in HL as [[-> ->]|[_ HL]]; [right; by left|by left].
          -- right. by right.
      + apply Hfin; [done|]. intros k' Hk. list_mem Hk; by subst.
    - by destruct Hs as (Nb & Θ & fd & ->).
    - by destruct Hs as (R & L & Θ & P & τ̂ & Ω' & ->).
  Qed.
End annotations.

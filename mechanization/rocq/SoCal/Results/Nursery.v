(** * Pending provenance, pinning, disjointness, and result classification

    Statements are over actual node occurrences of valid derivation trees
    ([label_at t p = Some lab]), each read at the node's own [Θ] and
    environments.
    - [node_view]: one uniform description of an expression or clause
      node, built once from the inversion lemmas ([SoCal.Results.Inversion]).
    - lem:pinned ([lem_pinned]): a [letloc] node's bound atom occurs in
      none of its own six inputs.
    - lem:nursery:
      - item 1, rule-local ([nursery_intro]). A member of a child's input
        pending set that is not in the set the node threads to that child
        is added by the node itself. The node is then one of the four
        [letloc] rules, and the member is on its bound atom, at its own
        position or a valid descendant ([ValidDesc]). T-Pattern adds none
        ([nursery_pattern]). The source the node threads is its own input,
        except T-Let's continuation, which reads the first premise's
        output. A [letloc] node's conclusion carries its continuation's
        outputs, so its own additions are read at the continuation's input,
        not at its conclusion.
      - the whole subderivation ([pending_prov]): every pending member at
        every node is in the root's input or is added by an actual [letloc]
        occurrence of the tree, on its atom, at its position or a valid
        descendant. Clause-completeness is needed: a T-Case with no clause
        concludes at any outputs ([SoCal.Examples.Nursery]).
      - the output side at one node ([nursery_out], clause-complete):
        a node's output pending set holds only members of its input or of
        a child's output. [LocalAdd] reads children's inputs only, so a
        zero-clause T-Case's arbitrary output is invisible to it;
        [nursery_out] and [pending_prov] need clause-completeness.
      - item 2, locally (the last conjunct of [nursery_intro]): at the adding node, no member
        of that node's own input [U] is on the added member's atom. This is
        about the adding node's own environments. It says nothing about an
        atom that has left [U].
    - Atom provenance ([atom_prov]): an atom absent from the root's inputs
      and bound by no [letloc] occurrence is absent from every node's
      inputs and outputs, families read propositionally ([AEnvOcc]).
    - lem:disjoint-descends ([disjoint_descends]): from [Σ ∩ N = ∅] at the
      root, every node's [Σ] meets neither its input nor its output pending
      set, and every node's result is outside its output pending set.
      [WfDecl] is not needed ([lem_disjoint_descends] is the source-facing
      form).
    - lem:result-loc ([result_dest]): a result outside [Σ] is the
      destination of an actual T-DataConstructor or T-App occurrence, which
      requires it in that occurrence's input pending set. This is the
      source's first alternative. The source's second alternative is never
      needed, and disjointness and [WfDecl] are unused.
      [lem_result_loc] states the source's disjunction, with its
      hypotheses.
    - lem:disjoint ([lem_disjoint]): swf:complete and swf:nursery, at a
      location map with distinct key atoms (the formation condition that
      makes resolution single-valued), give [Σ ∩ N = ∅]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Chains Typing Results.Typing Rename Admission Coherent Results.Coherent Alloc Results.Alloc
  StoreWF Results.AllocDomain Results.OutputAtoms Results.Inversion Decide Flow Results.Flow.

(** ** Reading a judgment *)

(** The node's own [Θ], typing context, input, result and output. *)
Definition JStat (J : Judg) : option (Theta * TyCtx * AlCtx * LTy * AlCtx) :=
  match J with
  | JExp j => Some (ej_theta j, ej_ty j, ej_in j, ej_t j, ej_out j)
  | JPat j => Some (pj_theta j, pj_ty j, pj_in j, pj_t j, pj_out j)
  | _ => None
  end.

(** [ρ'] is [ρ] or a descendant position of it at [Θ]
    (def:aenv-core's descendant set). *)
Definition ValidDesc (DD : Decls) (Θ : Theta) (ρ ρ' : Pos) : Prop :=
  pos_region ρ' = pos_region ρ ∧ (pos_path ρ' = pos_path ρ ∨ DescAt DD Θ ρ (pos_path ρ')).

Lemma ValidDesc_prefix DD Θ ρ ρ' : ValidDesc DD Θ ρ ρ' → pos_region ρ' = pos_region ρ ∧ ∃ πc, pos_path ρ' = pos_path ρ ++ πc.
Proof.
  intros [Hr [Hp|(τR & _ & τ & πc & _ & _ & Hq)]]; split; [done| |done|]; [exists []; by rewrite app_nil_r, Hp|by exists πc].
Qed.

Definition is_letloc_rule (r : TRule) : bool :=
  match r with RStart | RTags _ _ | RField | RAfter => true | _ => false end.

(** A [letloc] node: its bound atom and position. *)
Definition letloc_bind (lab : TLabel) : option (Atom * Pos) :=
  if is_letloc_rule (lrule lab) then
    match lconcl lab with
    | JExp j => match ej_e j with ELetLoc l _ _ => Some (loc_atom l, loc_pos l) | _ => None end
    | _ => None
    end
  else None.

(** A T-DataConstructor or T-App node requiring [x] as a member of its own
    input pending set, [x] being its destination and result. *)
Definition DestReq (lab : TLabel) (x : Loc) : Prop :=
  match lrule lab, lconcl lab with
  | RData _ _ _, JExp j | RApp _ _ _, JExp j => lty_loc (ej_t j) = x ∧ x ∈ ac_N (ej_in j)
  | _, _ => False
  end.

(** ** One view of every expression and clause node *)

Section view.
  Context {DD : Decls} {FD : list FunDecl}.

  Inductive View (t : rtree TLabel) : Prop :=
    | V_val lab Θ Γ Σ C Ω e τ Ω' :
        t = RNode lab [] → lconcl lab = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ Ω') → is_letloc_rule (lrule lab) = false →
        AlCtxEq Ω' Ω → lty_loc τ ∈ Σ → View t
    | V_dest lab ks Θ Γ Σ C A N U e τ A' N' U' :
        t = RNode lab ks → lconcl lab = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ (MkAlCtx A' N' U')) →
        DestReq lab (lty_loc τ) → (∀ x t1 e1 e2, e ≠ ELet x t1 e1 e2) →
        lty_loc τ ∈ N → lty_loc τ ∉ N' → (∀ x, x ∈ N' → x ∈ N) → (∀ x, x ∈ U' → x ∈ U ∨ x = lty_loc τ) →
        (∀ La, AEnvOcc A' (NAtom La) → AEnvOcc A (NAtom La) ∨ La = loc_atom (lty_loc τ)) →
        (∀ i k, ks !! i = Some k → ∃ v τk Ωk Ok, tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωk (EVal v) τk Ok) ∧
           AlCtxEq Ωk (MkAlCtx A N U)) →
        View t
    | V_let lab mid k0 k1 Θ Γ Σ C Ω x t1 e1 e2 τ Ω' Ω0 O0 Ω1 O1 :
        t = RNode lab [k0; k1] → lconcl lab = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) τ Ω') →
        tconcl k0 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω0 e1 t1 O0) → AlCtxEq Ω0 Ω → AlCtxEq O0 mid →
        tconcl k1 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 τ O1) →
        AlCtxEq Ω1 mid → AlCtxEq O1 Ω' → View t
    | V_letloc lab k Θ Γ Σ C C' A N U l le e τ Ω' A1 N1 Ok :
        t = RNode lab [k] → lconcl lab = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l le e) τ Ω') →
        letloc_bind lab = Some (loc_atom l, loc_pos l) →
        tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ C') (MkAlCtx A1 N1 U) e τ Ok) → AlCtxEq Ok Ω' →
        FreshCtx (NAtom (loc_atom l)) (MkTyCtx Γ Σ C) (MkAlCtx A N U) →
        (∀ x, x ∈ N1 → x ∈ N ∨ (loc_atom x = loc_atom l ∧ ValidDesc DD Θ (loc_pos l) (loc_pos x))) →
        (∀ La, AEnvOcc A1 (NAtom La) → AEnvOcc A (NAtom La) ∨ La = loc_atom l) →
        View t
    | V_letregion lab k Θ G A N U R τa e τ A' N' U' A1 Ok :
        t = RNode lab [k] → lconcl lab = JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) τ (MkAlCtx A' N' U')) →
        tconcl k = JExp (MkEJ (<[R := τa]> Θ) G (MkAlCtx A1 N U) e τ Ok) →
        (∀ La, AEnvOcc A1 (NAtom La) → AEnvOcc A (NAtom La)) →
        ac_N Ok = N' → (∀ La, OutOcc (MkAlCtx A' N' U') (NAtom La) → OutOcc Ok (NAtom La)) →
        View t
    | V_case lab ks s Θ G Ω v pats τ Ω' :
        t = RNode lab ks → lconcl lab = JExp (MkEJ Θ G Ω (ECase v pats) τ Ω') → lrule lab = RCase s →
        length ks = S (length pats) →
        (∀ k0, ks !! 0 = Some k0 → ∃ Ω0 O0, tconcl k0 = JExp (MkEJ Θ G Ω0 (EVal v) s O0) ∧ AlCtxEq Ω0 Ω) →
        (∀ i p k, pats !! i = Some p → ks !! S i = Some k →
           ∃ Ωc Oc, tconcl k = JPat (MkPJ Θ s G Ωc p τ Oc) ∧ AlCtxEq Ωc Ω ∧ AlCtxEq Oc Ω') →
        View t
    | V_pat lab k Θ s Γ Σ C Ω K bs e τ Ω' Ωb Ob :
        t = RNode lab [k] → lconcl lab = JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) τ Ω') →
        Rule_Pattern DD (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) τ Ω') →
        tconcl k = JExp (MkEJ Θ (MkTyCtx (bind_vars Γ bs) (bind_locs Σ bs) C) Ωb e τ Ob) →
        AlCtxEq Ωb Ω → AlCtxEq Ob Ω' → View t.

  Lemma PathOf_nil' τ : PathOf DD τ [].
  Proof. constructor. Qed.

  Lemma pos_extend_nil ρ : pos_extend ρ [] = ρ.
  Proof. destruct ρ. unfold pos_extend. simpl. by rewrite app_nil_r. Qed.

  Lemma ValidDesc_start Θ R π : PathsReg DD Θ R π → ValidDesc DD Θ (MkPos R []) (MkPos R π).
  Proof.
    intros (τR & HR & Hp). split; [done|]. right. exists τR. split; [done|]. exists τR, π. simpl.
    split_and!; [constructor|done|done].
  Qed.

  Lemma ValidDesc_desc Θ ρ q : DescAt DD Θ ρ q → ValidDesc DD Θ ρ (MkPos (pos_region ρ) q).
  Proof. intros H. split; [done|]. by right. Qed.

  Lemma AlCtxEq_mk_l A A0 N U : AEnvEq A0 A → AlCtxEq (MkAlCtx A0 N U) (MkAlCtx A N U).
  Proof. intros H. by split_and!. Qed.

  Theorem node_view t : TValid DD FD t → IsExpOrPat (tconcl t) → View t.
  Proof.
    intros Hv Hep. destruct t as [[r J] ks]. unfold tconcl in Hep. simpl in Hep.
    destruct J as [j|j| |]; try contradiction.
    - destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']].
      assert (Hc : tconcl (RNode (MkTLabel r (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ (MkAlCtx A' N' U')))) ks) =
                   JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ (MkAlCtx A' N' U'))) by reflexivity.
      destruct e as [[x|l]|f locs args|K l args|x t1 e1 e2|l le e0|R τa e0|v pats].
      + destruct (tinv_var _ _ _ _ _ _ _ Hv Hc) as (Ht & Hr). injection Ht as -> ->.
        simpl in Hr. destruct Hr as (_ & HS & _ & HΩ). by eapply V_val.
      + destruct (tinv_concloc _ _ _ _ _ _ _ Hv Hc) as (Ht & Hr). injection Ht as -> ->.
        simpl in Hr. destruct Hr as (Hl & HS & _ & HΩ). eapply V_val; [done|done|done|done|by rewrite Hl].
      + destruct (tinv_app _ _ _ _ _ _ _ _ _ Hv Hc) as (ts & xs & ef & ks' & Ht & Hr & Hlen & Hk). injection Ht as -> ->.
        simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & HN & _ & _ & _ & HA & HN' & HU).
        eapply V_dest; [done|done| |done|done| | | | |].
        * simpl. by split.
        * intros Hin. apply HN' in Hin as [_ Hn]. apply Hn. exists []. split; [constructor|].
          destruct (lty_loc τ). simpl. by rewrite pos_extend_nil.
        * intros y Hy. by apply HN' in Hy as [? _].
        * intros y Hy. rewrite HU in Hy. set_solver.
        * intros La Ho. left. by apply (AEnvOcc_proper _ _ _ HA).
        * intros i k Hki. destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
          destruct (Hk i v k Hv0 Hki) as (_ & a & l' & _ & _ & Hp).
          apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & <- & <- & _).
          exists v. eexists. exists (MkAlCtx A0 N U), O0. split; [exact Hc0|]. apply AlCtxEq_mk_l. by symmetry.
      + destruct (tinv_data _ _ _ _ _ _ _ _ _ Hv Hc) as (τs & Ls & Ls' & ks' & Ht & Hr & Hlen & Hk). injection Ht as -> ->.
        simpl in Hr.
        destruct Hr as (Hl & _ & _ & _ & _ & _ & _ & _ & _ & HlN & _ & _ & _ & _ & _ & _ & _ & HA & HN' & HU').
        eapply V_dest; [done|done| |done| | | | | |].
        * simpl. by rewrite Hl.
        * by rewrite Hl.
        * rewrite Hl. intros Hin. by apply HN' in Hin as (_ & ? & _).
        * intros y Hy. by apply HN' in Hy as [? _].
        * intros y Hy. rewrite Hl. apply HU' in Hy as [(? & _)|?]; [by left|by right].
        * intros La Ho. rewrite Hl. destruct (optrel_desc_occ (DD := DD) (Θ := Θ) _ _ _ _ _ _ HA Ho) as [->|?]; [by right|by left].
        * intros i k Hki. destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
          destruct (Hk i v k Hv0 Hki) as (_ & H1 & H2).
          destruct (decide (i < num_factored τs (lty_ty τ))) as [Hm|Hm].
          -- destruct (H1 Hm) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & <- & <- & _).
             exists v. eexists. exists (MkAlCtx A0 N U), O0. split; [exact Hc0|]. apply AlCtxEq_mk_l. by symmetry.
          -- destruct (H2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & <- & <- & _).
             exists v. eexists. exists (MkAlCtx A0 N U), O0. split; [exact Hc0|]. apply AlCtxEq_mk_l. by symmetry.
      + destruct (tinv_let _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (mid & k0 & k1 & Ht & _ & _ & H0 & H1). injection Ht as -> ->.
        apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & <- & <- & HO0).
        apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & <- & <- & HO1).
        eapply (V_let _ _ mid k0 k1); [done|done|exact Hc0| |by symmetry|exact Hc1| |by symmetry].
        * apply AlCtxEq_mk_l. by symmetry.
        * destruct mid. apply AlCtxEq_mk_l. by symmetry.
      + destruct le as [R τ0|l' K|t'|l' K jj t0].
        * destruct (tinv_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (Hpos & _ & _ & Hfr & _ & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & HN1 & <- & HO1).
          eapply V_letloc; [done|done|done|exact Hc1|by symmetry|exact Hfr| |].
          -- intros y Hy. apply HN1 in Hy as [Hy|(π & Hπ & ->)]; [by left|right]. split; [done|]. rewrite Hpos.
             by apply ValidDesc_start.
          -- intros La Ho. destruct (optrel_start_occ (DD := DD) (Θ := Θ) _ _ _ _ _ HA1 Ho) as [->|?]; [by right|by left].
        * destruct (tinv_tags _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (τs & L0 & k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & _ & Hfr & _ & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & HN1 & <- & HO1).
          eapply V_letloc; [done|done|done|exact Hc1|by symmetry|exact Hfr| |].
          -- intros y Hy. apply HN1 in Hy as [[Hy|(q & Hq & ->)] _]; [by left|right]. split; [done|].
             by apply ValidDesc_desc.
          -- intros La Ho. destruct (optrel_desc_occ (DD := DD) (Θ := Θ) _ _ _ _ _ _ HA1 Ho) as [->|?]; [by right|by left].
        * destruct (tinv_after _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & Hfr & _ & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & HN1 & <- & HO1).
          eapply V_letloc; [done|done|done|exact Hc1|by symmetry|exact Hfr| |].
          -- intros y Hy. apply HN1 in Hy as [Hy|(q & Hq & ->)]; [by left|right]. split; [done|].
             by apply ValidDesc_desc.
          -- intros La Ho. destruct (optrel_desc_occ (DD := DD) (Θ := Θ) _ _ _ _ _ _ HA1 Ho) as [->|?]; [by right|by left].
        * destruct (tinv_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & Hfr & _ & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & <- & <- & HO1).
          eapply V_letloc; [done|done|done|exact Hc1|by symmetry|exact Hfr| |].
          -- intros y Hy. apply elem_of_union in Hy as [Hy|Hy]; [by left|right]. apply elem_of_singleton in Hy as ->. split; [done|]. split; [done|by left].
          -- intros La Ho. destruct (optrel_point_occ (DD := DD) (Θ := Θ) _ _ _ _ _ _ HA1 Ho) as [->|?]; [by right|by left].
      + destruct (tinv_letregion _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (A2 & U2 & k & Ht & Hr & _ & Hp). injection Ht as -> ->.
        simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & HA' & HU').
        apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & <- & <- & (HOA & HON & HOU)).
        eapply V_letregion; [done|done|exact Hc1| |exact HON|].
        * intros La Ho. exact (optrel_insert_occ _ _ _ _ HA1 Ho).
        * intros La [Ho|[Ho|Ho]]; simpl in Ho.
          -- left. apply (AEnvOcc_proper _ _ _ HOA). apply (AEnvOcc_proper _ _ _ HA') in Ho.
             unfold a_remove in Ho. by eapply AEnvOcc_delete_sub.
          -- right; left. by rewrite HON.
          -- right; right. rewrite HOU. apply elem_of_locset_names in Ho as (y & Hy & Hn). apply elem_of_locset_names.
             exists y. split; [|done]. rewrite HU' in Hy. by apply elem_of_filter in Hy as [_ ?].
      + destruct (tinv_case _ _ _ _ _ _ _ _ Hv Hc) as (s & ks' & Ht & _ & Hlen & (k0 & Hk0 & _ & Hp0) & Hcl). injection Ht as -> ->.
        eapply V_case; [done|done|done|done| |].
        * intros k0' Hk0'. rewrite Hk0 in Hk0'. injection Hk0' as <-.
          apply ExpPrem_inv in Hp0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & <- & <- & _).
          exists (MkAlCtx A0 N U), O0. split; [exact Hc0|]. apply AlCtxEq_mk_l. by symmetry.
        * intros i p k Hp Hk. destruct (Hcl i p k Hp Hk) as (_ & Hpp).
          apply PatPrem_inv in Hpp as (Gc & Ac & Nc & Uc & Oc & Hcc & <- & HA0 & <- & <- & HO).
          exists (MkAlCtx Ac N U), Oc. split_and!; [exact Hcc| |by symmetry]. apply AlCtxEq_mk_l. by symmetry.
    - destruct j as [Θ s [Γ Σ C] Ω [K bs e] τ Ω'].
      assert (Hc : tconcl (RNode (MkTLabel r (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) τ Ω'))) ks) =
                   JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) τ Ω')) by reflexivity.
      destruct (tinv_pattern _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
      apply ExpPrem_inv in Hp as (Gb & Ab & Nb & Ub & Ob & Hcb & <- & HAb & <- & <- & HOb).
      eapply V_pat; [done|done|exact Hr|exact Hcb| |by symmetry].
      destruct Ω. apply AlCtxEq_mk_l. by symmetry.
  Qed.
End view.

(** ** Tree plumbing *)

Section plumbing.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma child_ok lab ks i k :
    TValid DD FD (RNode lab ks) → ClauseComplete (RNode lab ks) → ks !! i = Some k →
    TValid DD FD k ∧ ClauseComplete k.
  Proof. intros Hv Hcc Hk. split; [by eapply TValid_child|by eapply ClauseComplete_child]. Qed.

  Lemma AllNodes_root (P : TLabel → Prop) k : AllNodes P k → P (rlabel k).
  Proof. intros H. apply (H []). by destruct k. Qed.

  Lemma tconcl_rlabel k : lconcl (rlabel k) = tconcl k.
  Proof. by destruct k. Qed.

  (** A T-Case node of a clause-complete tree has a clause. *)
  Lemma cc_clause lab ks s v pats Θ G Ω τ Ω' :
    ClauseComplete (RNode lab ks) → lconcl lab = JExp (MkEJ Θ G Ω (ECase v pats) τ Ω') → lrule lab = RCase s →
    ∃ p, pats !! 0 = Some p.
  Proof.
    intros Hcc Hl Hr. apply ClauseComplete_node in Hcc as [Hn _].
    assert (H1 : 1 ≤ length pats) by (apply Hn; unfold case_clauses; by rewrite Hr, Hl).
    destruct pats as [|p pats]; [simpl in H1; lia|by exists p].
  Qed.

  (** The node at a child address. *)
  Lemma label_at_child (lab : TLabel) ks i k p lab' : ks !! i = Some k → label_at k p = Some lab' →
    label_at (RNode lab ks) (i :: p) = Some lab'.
  Proof. intros Hk Hl. unfold label_at in *. rewrite subtree_at_cons, Hk. done. Qed.

  Lemma label_at_cons_inv (lab : TLabel) ks i p lab' : label_at (RNode lab ks) (i :: p) = Some lab' →
    ∃ k, ks !! i = Some k ∧ label_at k p = Some lab'.
  Proof.
    unfold label_at. rewrite subtree_at_cons. destruct (ks !! i) as [k|]; simpl; [|done]. intros H. by exists k.
  Qed.
End plumbing.

Lemma fresh_loc_notin a (X : LocSet) x : Fresh (NAtom a) (locset_names X) → loc_atom x = a → x ∉ X.
Proof. intros Hf <- Hx. apply Hf, elem_of_locset_names. exists x. split; [done|by left]. Qed.

Lemma bind_locs_elem Σ bs x : x ∈ bind_locs Σ bs ↔ x ∈ Σ ∨ ∃ i b, bs !! i = Some b ∧ x = lty_loc b.2.
Proof.
  unfold bind_locs. rewrite elem_of_union, elem_of_list_to_set, elem_of_list_fmap. split.
  - intros [?|(b & -> & Hb)]; [by left|]. right. apply elem_of_list_lookup in Hb as (i & Hi). by exists i, b.
  - intros [?|(i & b & Hb & ->)]; [by left|]. right. exists b. split; [done|]. by eapply elem_of_list_lookup_2.
Qed.

(** ** lem:disjoint-descends *)

Section disjoint.
  Context {DD : Decls} {FD : list FunDecl}.

  Definition InDisj (J : Judg) : Prop :=
    ∀ Θ G Ω τ Ω', JStat J = Some (Θ, G, Ω, τ, Ω') → tc_S G ## ac_N Ω.

  (** Conclusions 1 and 2 at one node. *)
  Definition NodeDisj (lab : TLabel) : Prop :=
    ∀ Θ G Ω τ Ω', JStat (lconcl lab) = Some (Θ, G, Ω, τ, Ω') →
      tc_S G ## ac_N Ω ∧ tc_S G ## ac_N Ω' ∧ lty_loc τ ∉ ac_N Ω'.

  Lemma nd_root k Θ G Ω τ Ω' : AllNodes NodeDisj k → JStat (tconcl k) = Some (Θ, G, Ω, τ, Ω') →
    tc_S G ## ac_N Ω' ∧ lty_loc τ ∉ ac_N Ω'.
  Proof.
    intros H Hs. pose proof (AllNodes_root _ _ H) as Hr. unfold NodeDisj in Hr. rewrite tconcl_rlabel in Hr.
    destruct (Hr _ _ _ _ _ Hs) as (_ & ? & ?). done.
  Qed.

  Local Ltac stat H := simpl in H; injection H as <- <- <- <- <-.
  Local Ltac fa := repeat (apply Forall_cons_2; [assumption|]); apply Forall_nil_2.

  Theorem disjoint_descends t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → InDisj (tconcl t) →
    AllNodes NodeDisj t.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep Hd.
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) → InDisj (tconcl k) → AllNodes NodeDisj k).
    { intros i k Hk He Hdk. destruct (child_ok _ _ _ _ Hv Hcc Hk) as [Hvk Hck]. rewrite Forall_forall in IH.
      apply IH; [by eapply elem_of_list_lookup_2|done|done|done|done]. }
    unfold tconcl in Hd. simpl in Hd. apply AllNodes_node.
    destruct (node_view _ Hv Hep) as
      [lab0 Θ Γ Σ C Ω e τ Ω' Ht Hl _ HΩ Hτ
      |lab0 ks0 Θ Γ Σ C A N U e τ A' N' U' Ht Hl _ _ HτN HτN' HN' _ _ Hch
      |lab0 mid k0 k1 Θ Γ Σ C Ω x t1 e1 e2 τ Ω' Ω0 O0 Ω1 O1 Ht Hl Hc0 HΩ0 HO0 Hc1 HΩ1 HO1
      |lab0 k Θ Γ Σ C C' A N U l le e τ Ω' A1 N1 Ok Ht Hl _ Hck HOk Hfr HN1 _
      |lab0 k Θ G A N U R τa e τ A' N' U' A1 Ok Ht Hl Hck _ HON _
      |lab0 ks0 s Θ G Ω v pats τ Ω' Ht Hl Hr Hlen Hk0 Hcl
      |lab0 k Θ s Γ Σ C Ω K bs e τ Ω' Ωb Ob Ht Hl Hrp Hck HΩb HOb];
      injection Ht as <- ->; rewrite Hl in Hd; specialize (Hd _ _ _ _ _ eq_refl); simpl in Hd.
    - (* T-Var, T-Concrete-Loc *)
      split; [|apply Forall_nil_2]. intros ? ? ? ? ? Hs. rewrite Hl in Hs. stat Hs. simpl.
      destruct HΩ as (_ & HN & _). rewrite HN. split_and!; [done|done|]. intros Hin. set_solver.
    - (* T-DataConstructor, T-App *)
      split.
      + intros ? ? ? ? ? Hs. rewrite Hl in Hs. stat Hs. simpl. split_and!; [done| |done]. set_solver.
      + apply Forall_forall. intros k Hk. apply elem_of_list_lookup in Hk as (i & Hi).
        destruct (Hch i k Hi) as (v & τk & Ωk & Ok & Hck & (_ & HNk & _)).
        apply (IHk i k Hi); [by rewrite Hck|]. intros ? ? ? ? ? Hs. rewrite Hck in Hs. stat Hs. simpl. by rewrite HNk.
    - (* T-Let *)
      assert (H0 : AllNodes NodeDisj k0).
      { apply (IHk 0 k0 eq_refl); [by rewrite Hc0|]. intros ? ? ? ? ? Hs. rewrite Hc0 in Hs. stat Hs. simpl.
        destruct HΩ0 as (_ & -> & _). done. }
      destruct (nd_root k0 _ _ _ _ _ H0 ltac:(by rewrite Hc0)) as [HS0 Ht0]. simpl in HS0.
      destruct HO0 as (_ & HN0 & _). destruct HΩ1 as (_ & HN1 & _).
      assert (H1 : AllNodes NodeDisj k1).
      { apply (IHk 1 k1 eq_refl); [by rewrite Hc1|]. intros ? ? ? ? ? Hs. rewrite Hc1 in Hs. stat Hs. simpl.
        rewrite HN1, <-HN0. set_solver. }
      destruct (nd_root k1 _ _ _ _ _ H1 ltac:(by rewrite Hc1)) as [HS1 Ht1]. simpl in HS1.
      destruct HO1 as (_ & HN2 & _).
      split; [|fa].
      intros ? ? ? ? ? Hs. rewrite Hl in Hs. stat Hs. simpl. rewrite <-HN2. split_and!; [done|set_solver|done].
    - (* the four letloc rules *)
      destruct Hfr as (_ & HfS & _ & _ & _ & _). simpl in HfS.
      assert (H : AllNodes NodeDisj k).
      { apply (IHk 0 k eq_refl); [by rewrite Hck|]. intros ? ? ? ? ? Hs. rewrite Hck in Hs. stat Hs. simpl.
        intros x HxS HxN. apply HN1 in HxN as [HxN|[Hx _]]; [exact (Hd x HxS HxN)|].
        exact (fresh_loc_notin _ _ _ HfS Hx HxS). }
      destruct (nd_root k _ _ _ _ _ H ltac:(by rewrite Hck)) as [HS1 Ht1]. simpl in HS1.
      destruct HOk as (_ & HNk & _).
      split; [|fa].
      intros ? ? ? ? ? Hs. rewrite Hl in Hs. stat Hs. simpl. rewrite <-HNk. done.
    - (* T-LetRegion *)
      assert (H : AllNodes NodeDisj k).
      { apply (IHk 0 k eq_refl); [by rewrite Hck|]. intros ? ? ? ? ? Hs. rewrite Hck in Hs. stat Hs. done. }
      destruct (nd_root k _ _ _ _ _ H ltac:(by rewrite Hck)) as [HS1 Ht1].
      split; [|fa].
      intros ? ? ? ? ? Hs. rewrite Hl in Hs. stat Hs. simpl. rewrite <-HON. done.
    - (* T-Case *)
      assert (Hkid : ∀ i k, ks0 !! i = Some k → AllNodes NodeDisj k).
      { intros [|i] k Hk.
        + destruct (Hk0 k Hk) as (Ω0 & O0 & Hc0 & (_ & HN0 & _)).
          apply (IHk 0 k Hk); [by rewrite Hc0|]. intros ? ? ? ? ? Hs. rewrite Hc0 in Hs. stat Hs. by rewrite HN0.
        + destruct (lookup_lt_is_Some_2 pats i) as [p Hp].
          { apply lookup_lt_Some in Hk. lia. }
          destruct (Hcl i p k Hp Hk) as (Ωc & Oc & Hc & (_ & HNc & _) & _).
          apply (IHk (S i) k Hk); [by rewrite Hc|]. intros ? ? ? ? ? Hs. rewrite Hc in Hs. stat Hs. by rewrite HNc. }
      split; [|apply Forall_forall; intros k Hk; apply elem_of_list_lookup in Hk as (i & Hi); by apply (Hkid i)].
      intros ? ? ? ? ? Hs. rewrite Hl in Hs. stat Hs.
      destruct (cc_clause _ _ _ _ _ _ _ _ _ _ Hcc Hl Hr) as [p Hp].
      destruct (lookup_lt_is_Some_2 ks0 1) as [k Hk]; [rewrite Hlen; apply lookup_lt_Some in Hp; lia|].
      destruct (Hcl 0 p k Hp Hk) as (Ωc & Oc & Hc & _ & (_ & HNc & _)).
      destruct (nd_root k _ _ _ _ _ (Hkid 1 k Hk) ltac:(by rewrite Hc)) as [HS1 Ht1]. simpl in *.
      rewrite <-HNc. split_and!; done.
    - (* T-Pattern *)
      simpl in Hrp. destruct Hrp as (_ & Hfr & _ & _ & _ & _).
      destruct HΩb as (_ & HNb & _).
      assert (H : AllNodes NodeDisj k).
      { apply (IHk 0 k eq_refl); [by rewrite Hck|]. intros ? ? ? ? ? Hs. rewrite Hck in Hs. stat Hs. simpl.
        rewrite HNb. intros x HxS HxN. apply bind_locs_elem in HxS as [HxS|(i & b & Hb & ->)]; [exact (Hd x HxS HxN)|].
        destruct (Hfr i b Hb) as (_ & _ & _ & _ & HfN & _). exact (fresh_loc_notin _ _ _ HfN eq_refl HxN). }
      destruct (nd_root k _ _ _ _ _ H ltac:(by rewrite Hck)) as [HS1 Ht1]. simpl in HS1.
      destruct HOb as (_ & HNo & _).
      split; [|fa].
      intros ? ? ? ? ? Hs. rewrite Hl in Hs. stat Hs. simpl. rewrite <-HNo. split_and!; [done| |done].
      intros x Hx1 Hx2. apply (HS1 x); [apply bind_locs_elem; by left|done].
  Qed.

  (** lem:disjoint-descends, as the source states it. [WfDecl] is the
      source's hypothesis and is not used. *)
  Corollary lem_disjoint_descends t Θ G Ω e τ Ω' :
    WfDecl DD → TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → tc_S G ## ac_N Ω →
    AllNodes NodeDisj t ∧ lty_loc τ ∉ ac_N Ω'.
  Proof.
    intros _ Hv Hcc Hc Hd.
    assert (H : AllNodes NodeDisj t).
    { apply disjoint_descends; [done|done|by rewrite Hc|]. intros ? ? ? ? ? Hs. rewrite Hc in Hs. stat Hs. done. }
    split; [done|]. by destruct (nd_root t _ _ _ _ _ H ltac:(by rewrite Hc)).
  Qed.

  Corollary lem_disjoint_descends_pat t Θ s G Ω p τ Ω' :
    WfDecl DD → TValid DD FD t → ClauseComplete t → tconcl t = JPat (MkPJ Θ s G Ω p τ Ω') → tc_S G ## ac_N Ω →
    AllNodes NodeDisj t ∧ lty_loc τ ∉ ac_N Ω'.
  Proof.
    intros _ Hv Hcc Hc Hd.
    assert (H : AllNodes NodeDisj t).
    { apply disjoint_descends; [done|done|by rewrite Hc|]. intros ? ? ? ? ? Hs. rewrite Hc in Hs. stat Hs. done. }
    split; [done|]. by destruct (nd_root t _ _ _ _ _ H ltac:(by rewrite Hc)).
  Qed.
End disjoint.

(** ** [letloc] occurrences *)

Lemma letloc_bind_exp lab j : lconcl lab = JExp j → (∀ l le e, ej_e j ≠ ELetLoc l le e) → letloc_bind lab = None.
Proof.
  intros Hl Hn. unfold letloc_bind. rewrite Hl. destruct (is_letloc_rule (lrule lab)); [|done].
  destruct (ej_e j); try done. exfalso. by eapply Hn.
Qed.

Lemma letloc_bind_pat lab j : lconcl lab = JPat j → letloc_bind lab = None.
Proof. intros Hl. unfold letloc_bind. rewrite Hl. by destruct (is_letloc_rule (lrule lab)). Qed.

Lemma letloc_bind_rule lab : is_letloc_rule (lrule lab) = false → letloc_bind lab = None.
Proof. intros H. unfold letloc_bind. by rewrite H. Qed.

Lemma DestReq_rule lab x : DestReq lab x → is_letloc_rule (lrule lab) = false.
Proof. unfold DestReq. destruct (lrule lab), (lconcl lab); simpl; try done. Qed.

(** A [letloc] occurrence binding [L] somewhere in [t]. *)
Definition BindsIn (t : rtree TLabel) (L : Atom) : Prop :=
  ∃ p lab ρ, label_at t p = Some lab ∧ letloc_bind lab = Some (L, ρ).

Lemma BindsIn_child (lab : TLabel) ks i k L : ks !! i = Some k → BindsIn k L → BindsIn (RNode lab ks) L.
Proof. intros Hk (p & lab' & ρ & Hl & Hb). exists (i :: p), lab', ρ. split; [by eapply label_at_child|done]. Qed.

Lemma BindsIn_root (lab : TLabel) ks L ρ : letloc_bind lab = Some (L, ρ) → BindsIn (RNode lab ks) L.
Proof. intros H. by exists [], lab, ρ. Qed.

(** An actual [letloc] occurrence adding [x]: on its bound atom, at its
    position or a valid descendant, at its own [Θ]. *)
Definition IntroIn (DD : Decls) (t : rtree TLabel) (x : Loc) : Prop :=
  ∃ p lab ρ Θ G Ω τ Ω', label_at t p = Some lab ∧ letloc_bind lab = Some (loc_atom x, ρ) ∧
    JStat (lconcl lab) = Some (Θ, G, Ω, τ, Ω') ∧ ValidDesc DD Θ ρ (loc_pos x).

Lemma IntroIn_child DD (lab : TLabel) ks i k x : ks !! i = Some k → IntroIn DD k x → IntroIn DD (RNode lab ks) x.
Proof.
  intros Hk (p & lab' & ρ & Θ & G & Ω & τ & Ω' & Hl & Hb & Hs & Hd). exists (i :: p), lab', ρ, Θ, G, Ω, τ, Ω'.
  split; [by eapply label_at_child|done].
Qed.

Lemma FreshCtx_not_static a G Ω : FreshCtx a G Ω → ¬ StaticOcc G Ω a.
Proof. unfold FreshCtx, StaticOcc, Fresh, AFresh. tauto. Qed.

(** ** Σ grows inward *)

Section sigma.
  Context {DD : Decls} {FD : list FunDecl}.

  Local Ltac stat H := simpl in H; injection H as <- <- <- <- <-.

  Definition SigmaHas (X : LocSet) (lab : TLabel) : Prop :=
    ∀ Θ G Ω τ Ω', JStat (lconcl lab) = Some (Θ, G, Ω, τ, Ω') → X ⊆ tc_S G.

  Theorem sigma_grows t X : TValid DD FD t → IsExpOrPat (tconcl t) →
    (∀ Θ G Ω τ Ω', JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') → X ⊆ tc_S G) → AllNodes (SigmaHas X) t.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hep Hx.
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) →
              (∀ Θ G Ω τ Ω', JStat (tconcl k) = Some (Θ, G, Ω, τ, Ω') → X ⊆ tc_S G) → AllNodes (SigmaHas X) k).
    { intros i k Hk He Hk'. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2| |done|done].
      by eapply TValid_child. }
    unfold tconcl in Hx. simpl in Hx. apply AllNodes_node. split; [exact Hx|].
    apply Forall_forall. intros k Hk. apply elem_of_list_lookup in Hk as (i & Hi).
    destruct (node_view _ Hv Hep) as
      [lab0 Θ Γ Σ C Ω e τ Ω' Ht Hl _ HΩ Hτ
      |lab0 ks0 Θ Γ Σ C A N U e τ A' N' U' Ht Hl _ _ _ _ _ _ _ Hch
      |lab0 mid k0 k1 Θ Γ Σ C Ω x t1 e1 e2 τ Ω' Ω0 O0 Ω1 O1 Ht Hl Hc0 _ _ Hc1 _ _
      |lab0 k' Θ Γ Σ C C' A N U l le e τ Ω' A1 N1 Ok Ht Hl _ Hck _ _ _ _
      |lab0 k' Θ G A N U R τa e τ A' N' U' A1 Ok Ht Hl Hck _ _ _
      |lab0 ks0 s Θ G Ω v pats τ Ω' Ht Hl Hr Hlen Hk0 Hcl
      |lab0 k' Θ s Γ Σ C Ω K bs e τ Ω' Ωb Ob Ht Hl _ Hck _ _];
      injection Ht as <- ->; rewrite Hl in Hx; specialize (Hx _ _ _ _ _ eq_refl); simpl in Hx.
    - done.
    - destruct (Hch i k Hi) as (v & τk & Ωk & Ok & Hck & _).
      apply (IHk i k Hi); [by rewrite Hck|]. intros ? ? ? ? ? Hs. rewrite Hck in Hs. by stat Hs.
    - destruct i as [|[|i]]; simpl in Hi; injection Hi as -> || discriminate Hi.
      + apply (IHk 0 k eq_refl); [by rewrite Hc0|]. intros ? ? ? ? ? Hs. rewrite Hc0 in Hs. by stat Hs.
      + apply (IHk 1 k eq_refl); [by rewrite Hc1|]. intros ? ? ? ? ? Hs. rewrite Hc1 in Hs. stat Hs. simpl. set_solver.
    - destruct i as [|i]; simpl in Hi; [injection Hi as ->|discriminate Hi].
      apply (IHk 0 k eq_refl); [by rewrite Hck|]. intros ? ? ? ? ? Hs. rewrite Hck in Hs. by stat Hs.
    - destruct i as [|i]; simpl in Hi; [injection Hi as ->|discriminate Hi].
      apply (IHk 0 k eq_refl); [by rewrite Hck|]. intros ? ? ? ? ? Hs. rewrite Hck in Hs. by stat Hs.
    - destruct i as [|i].
      + destruct (Hk0 k Hi) as (Ω0 & O0 & Hc0 & _).
        apply (IHk 0 k Hi); [by rewrite Hc0|]. intros ? ? ? ? ? Hs. rewrite Hc0 in Hs. by stat Hs.
      + destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hi; lia|].
        destruct (Hcl i p k Hp Hi) as (Ωc & Oc & Hc & _).
        apply (IHk (S i) k Hi); [by rewrite Hc|]. intros ? ? ? ? ? Hs. rewrite Hc in Hs. by stat Hs.
    - destruct i as [|i]; simpl in Hi; [injection Hi as ->|discriminate Hi].
      apply (IHk 0 k eq_refl); [by rewrite Hck|]. intros ? ? ? ? ? Hs. rewrite Hck in Hs. stat Hs. simpl.
      intros y Hy. apply bind_locs_elem. left. by apply Hx.
  Qed.

  (** Every [letloc] occurrence of [t] binds an atom fresh for its own
      [Σ] ([lem_pinned] below), so none binds an atom with a location in
      the root's [Σ]. *)
  Lemma letloc_fresh_node t p lab L ρ : TValid DD FD t → label_at t p = Some lab → letloc_bind lab = Some (L, ρ) →
    ∃ Θ G Ω τ Ω', JStat (lconcl lab) = Some (Θ, G, Ω, τ, Ω') ∧ FreshCtx (NAtom L) G Ω.
  Proof.
    intros Hv Hl Hb. unfold label_at in Hl. destruct (subtree_at t p) as [s|] eqn:Hs; [|done].
    simpl in Hl. injection Hl as <-. pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs.
    assert (Hep : IsExpOrPat (tconcl s)).
    { unfold letloc_bind in Hb. rewrite <-tconcl_rlabel. destruct (is_letloc_rule _); [|done].
      destruct (lconcl (rlabel s)); simpl; done. }
    destruct (node_view _ Hvs Hep) as
      [lab0 Θ Γ Σ C Ω e τ Ω' Ht Hl Hrl _ _
      |lab0 ks0 Θ Γ Σ C A N U e τ A' N' U' Ht Hl Hdr _ _ _ _ _ _ _
      |lab0 mid k0 k1 Θ Γ Σ C Ω x t1 e1 e2 τ Ω' Ω0 O0 Ω1 O1 Ht Hl _ _ _ _ _ _
      |lab0 k' Θ Γ Σ C C' A N U l le e τ Ω' A1 N1 Ok Ht Hl Hlb _ _ Hfr _ _
      |lab0 k' Θ G A N U R τa e τ A' N' U' A1 Ok Ht Hl _ _ _ _
      |lab0 ks0 s0 Θ G Ω v pats τ Ω' Ht Hl _ _ _ _
      |lab0 k' Θ s0 Γ Σ C Ω K bs e τ Ω' Ωb Ob Ht Hl _ _ _ _]; subst s; cbn [rlabel] in Hb.
    - by rewrite (letloc_bind_rule _ Hrl) in Hb.
    - by rewrite (letloc_bind_rule _ (DestReq_rule _ _ Hdr)) in Hb.
    - by rewrite (letloc_bind_exp _ _ Hl) in Hb.
    - rewrite Hlb in Hb. injection Hb as <- <-. exists Θ, (MkTyCtx Γ Σ C), (MkAlCtx A N U), τ, Ω'.
      split; [simpl; by rewrite Hl|done].
    - by rewrite (letloc_bind_exp _ _ Hl) in Hb.
    - by rewrite (letloc_bind_exp _ _ Hl) in Hb.
    - by rewrite (letloc_bind_pat _ _ Hl) in Hb.
  Qed.

  (** No [letloc] occurrence binds an atom with a location in the root's
      complete-location set. *)
  Theorem no_bind_sigma t L x : TValid DD FD t → IsExpOrPat (tconcl t) →
    (∀ Θ G Ω τ Ω', JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') → x ∈ tc_S G) → loc_atom x = L → ¬ BindsIn t L.
  Proof.
    intros Hv Hep Hx HL (p & lab & ρ & Hl & Hb).
    destruct (letloc_fresh_node t p lab L ρ Hv Hl Hb) as (Θ & G & Ω & τ & Ω' & Hs & Hfr).
    pose proof (sigma_grows t {[x]} Hv Hep ltac:(intros ? ? ? ? ? H; specialize (Hx _ _ _ _ _ H); set_solver)) as Hg.
    specialize (Hg p lab Hl _ _ _ _ _ Hs). destruct Hfr as (_ & HfS & _).
    apply (fresh_loc_notin _ _ x HfS HL). set_solver.
  Qed.
End sigma.

(** ** Atom provenance *)

Lemma OutOcc_mk_N A N U L x : x ∈ N → loc_atom x = L → OutOcc (MkAlCtx A N U) (NAtom L).
Proof. intros Hx <-. right; left. simpl. apply atom_locset. by exists x. Qed.

Section atoms.
  Context {DD : Decls} {FD : list FunDecl}.

  Local Ltac stat H := simpl in H; injection H as <- <- <- <- <-.
  Local Ltac fa := repeat (apply Forall_cons_2; [assumption|]); apply Forall_nil_2.

  Definition NoAt (L : Atom) (Ω : AlCtx) : Prop := ¬ OutOcc Ω (NAtom L).

  Definition NodeNoAt (L : Atom) (lab : TLabel) : Prop :=
    ∀ Θ G Ω τ Ω', JStat (lconcl lab) = Some (Θ, G, Ω, τ, Ω') → NoAt L Ω ∧ NoAt L Ω'.

  Lemma NoAt_proper L Ω1 Ω2 : AlCtxEq Ω1 Ω2 → NoAt L Ω2 → NoAt L Ω1.
  Proof. intros H Hn Ho. apply Hn. eapply OutOcc_proper; [exact H|exact Ho]. Qed.

  Lemma noat_root L k Θ G Ω τ Ω' : AllNodes (NodeNoAt L) k → JStat (tconcl k) = Some (Θ, G, Ω, τ, Ω') → NoAt L Ω'.
  Proof.
    intros H Hs. pose proof (AllNodes_root _ _ H) as Hr. unfold NodeNoAt in Hr. rewrite tconcl_rlabel in Hr.
    by destruct (Hr _ _ _ _ _ Hs).
  Qed.

  (** An atom absent from the root's inputs, and bound by no [letloc]
      occurrence of a clause-complete tree, is absent from every node's
      inputs and outputs: [A] (propositional occurrence, families of any
      support), [N] and [U]. *)
  Theorem atom_prov t L : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) →
    (∀ Θ G Ω τ Ω', JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') → NoAt L Ω) → ¬ BindsIn t L →
    AllNodes (NodeNoAt L) t.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep Hin Hnb.
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) →
              (∀ Θ G Ω τ Ω', JStat (tconcl k) = Some (Θ, G, Ω, τ, Ω') → NoAt L Ω) → AllNodes (NodeNoAt L) k).
    { intros i k Hk He Hik. destruct (child_ok _ _ _ _ Hv Hcc Hk) as [Hvk Hck]. rewrite Forall_forall in IH.
      apply IH; [by eapply elem_of_list_lookup_2|done|done|done|done|]. intros Hb. apply Hnb. by eapply BindsIn_child. }
    unfold tconcl in Hin. simpl in Hin. apply AllNodes_node.
    destruct (node_view _ Hv Hep) as
      [lab0 Θ Γ Σ C Ω e τ Ω' Ht Hl _ HΩ Hτ
      |lab0 ks0 Θ Γ Σ C A N U e τ A' N' U' Ht Hl _ _ HτN _ HN' HU' HA' Hch
      |lab0 mid k0 k1 Θ Γ Σ C Ω x t1 e1 e2 τ Ω' Ω0 O0 Ω1 O1 Ht Hl Hc0 HΩ0 HO0 Hc1 HΩ1 HO1
      |lab0 k Θ Γ Σ C C' A N U l le e τ Ω' A1 N1 Ok Ht Hl Hlb Hck HOk _ HN1 HA1
      |lab0 k Θ G A N U R τa e τ A' N' U' A1 Ok Ht Hl Hck HA1 _ HOut
      |lab0 ks0 s Θ G Ω v pats τ Ω' Ht Hl Hr Hlen Hk0 Hcl
      |lab0 k Θ s Γ Σ C Ω K bs e τ Ω' Ωb Ob Ht Hl _ Hck HΩb HOb];
      injection Ht as <- ->; rewrite Hl in Hin; specialize (Hin _ _ _ _ _ eq_refl); simpl in Hin.
    - split; [|apply Forall_nil_2]. intros ? ? ? ? ? Hs. rewrite Hl in Hs. stat Hs.
      split; [done|]. by eapply NoAt_proper.
    - split.
      + intros ? ? ? ? ? Hs. rewrite Hl in Hs. stat Hs. split; [done|].
        intros [Ho|[Ho|Ho]]; simpl in Ho.
        * destruct (HA' L Ho) as [Ho'| ->]; [apply Hin; by left|].
          apply Hin. by apply (OutOcc_mk_N _ _ _ _ (lty_loc τ)).
        * apply atom_locset in Ho as (y & Hy & <-). apply Hin. apply (OutOcc_mk_N _ _ _ _ y); [by apply HN'|done].
        * apply atom_locset in Ho as (y & Hy & <-). apply HU' in Hy as [Hy| ->].
          -- apply Hin. right; right. simpl. apply atom_locset. by exists y.
          -- apply Hin. by apply (OutOcc_mk_N _ _ _ _ (lty_loc τ)).
      + apply Forall_forall. intros k Hk. apply elem_of_list_lookup in Hk as (i & Hi).
        destruct (Hch i k Hi) as (v & τk & Ωk & Ok & Hck & HΩk).
        apply (IHk i k Hi); [by rewrite Hck|]. intros ? ? ? ? ? Hs. rewrite Hck in Hs. stat Hs. by eapply NoAt_proper.
    - assert (H0 : AllNodes (NodeNoAt L) k0).
      { apply (IHk 0 k0 eq_refl); [by rewrite Hc0|]. intros ? ? ? ? ? Hs. rewrite Hc0 in Hs. stat Hs. by eapply NoAt_proper. }
      pose proof (noat_root L k0 _ _ _ _ _ H0 ltac:(by rewrite Hc0)) as HO0'.
      assert (H1 : AllNodes (NodeNoAt L) k1).
      { apply (IHk 1 k1 eq_refl); [by rewrite Hc1|]. intros ? ? ? ? ? Hs. rewrite Hc1 in Hs. stat Hs.
        eapply NoAt_proper; [exact HΩ1|]. eapply NoAt_proper; [symmetry; exact HO0|exact HO0']. }
      pose proof (noat_root L k1 _ _ _ _ _ H1 ltac:(by rewrite Hc1)) as HO1'.
      split; [|fa]. intros ? ? ? ? ? Hs. rewrite Hl in Hs. stat Hs. split; [done|].
      eapply NoAt_proper; [symmetry; exact HO1|exact HO1'].
    - assert (HLb : loc_atom l ≠ L) by (intros <-; apply Hnb; by eapply BindsIn_root).
      assert (H : AllNodes (NodeNoAt L) k).
      { apply (IHk 0 k eq_refl); [by rewrite Hck|]. intros ? ? ? ? ? Hs. rewrite Hck in Hs. stat Hs.
        intros [Ho|[Ho|Ho]]; simpl in Ho.
        - destruct (HA1 L Ho) as [Ho'|?]; [apply Hin; by left|done].
        - apply atom_locset in Ho as (y & Hy & <-). apply HN1 in Hy as [Hy|[Hy _]]; [|done].
          apply Hin. by apply (OutOcc_mk_N _ _ _ _ y).
        - apply Hin. by right; right. }
      pose proof (noat_root L k _ _ _ _ _ H ltac:(by rewrite Hck)) as HOk'.
      split; [|fa]. intros ? ? ? ? ? Hs. rewrite Hl in Hs. stat Hs. split; [done|].
      eapply NoAt_proper; [symmetry; exact HOk|exact HOk'].
    - assert (H : AllNodes (NodeNoAt L) k).
      { apply (IHk 0 k eq_refl); [by rewrite Hck|]. intros ? ? ? ? ? Hs. rewrite Hck in Hs. stat Hs.
        intros [Ho|[Ho|Ho]]; simpl in Ho; apply Hin; [left; by apply HA1|by right; left|by right; right]. }
      pose proof (noat_root L k _ _ _ _ _ H ltac:(by rewrite Hck)) as HOk'.
      split; [|fa]. intros ? ? ? ? ? Hs. rewrite Hl in Hs. stat Hs. split; [done|].
      intros Ho. by apply HOk', HOut.
    - assert (Hkid : ∀ i k, ks0 !! i = Some k → AllNodes (NodeNoAt L) k).
      { intros [|i] k Hk.
        + destruct (Hk0 k Hk) as (Ω0 & O0 & Hc0 & HΩ0).
          apply (IHk 0 k Hk); [by rewrite Hc0|]. intros ? ? ? ? ? Hs. rewrite Hc0 in Hs. stat Hs. by eapply NoAt_proper.
        + destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hk; lia|].
          destruct (Hcl i p k Hp Hk) as (Ωc & Oc & Hc & HΩc & _).
          apply (IHk (S i) k Hk); [by rewrite Hc|]. intros ? ? ? ? ? Hs. rewrite Hc in Hs. stat Hs. by eapply NoAt_proper. }
      split; [|apply Forall_forall; intros k Hk; apply elem_of_list_lookup in Hk as (i & Hi); by apply (Hkid i)].
      intros ? ? ? ? ? Hs. rewrite Hl in Hs. stat Hs. split; [done|].
      destruct (cc_clause _ _ _ _ _ _ _ _ _ _ Hcc Hl Hr) as [p Hp].
      destruct (lookup_lt_is_Some_2 ks0 1) as [k Hk]; [rewrite Hlen; apply lookup_lt_Some in Hp; lia|].
      destruct (Hcl 0 p k Hp Hk) as (Ωc & Oc & Hc & _ & HOc).
      pose proof (noat_root L k _ _ _ _ _ (Hkid 1 k Hk) ltac:(by rewrite Hc)) as HOc'.
      eapply NoAt_proper; [symmetry; exact HOc|exact HOc'].
    - assert (H : AllNodes (NodeNoAt L) k).
      { apply (IHk 0 k eq_refl); [by rewrite Hck|]. intros ? ? ? ? ? Hs. rewrite Hck in Hs. stat Hs. by eapply NoAt_proper. }
      pose proof (noat_root L k _ _ _ _ _ H ltac:(by rewrite Hck)) as HOb'.
      split; [|fa]. intros ? ? ? ? ? Hs. rewrite Hl in Hs. stat Hs. split; [done|].
      eapply NoAt_proper; [symmetry; exact HOb|exact HOb'].
  Qed.
End atoms.

(** ** lem:result-loc *)

Section result.
  Context {DD : Decls} {FD : list FunDecl}.

  Local Ltac stat H := simpl in H; injection H as <- <- <- <- <-.

  (** The stronger form: a result outside the node's own [Σ] is the
      destination of an actual T-DataConstructor or T-App occurrence,
      which requires it in its own input pending set. Neither
      disjointness nor [WfDecl] is read. At T-Let, a result equal to the
      bound expression's comes from the first premise, at the [let]'s own
      [Σ]. At T-Pattern, the clause's result disequalities carry the
      hypothesis through the extended [Σ]. *)
  Theorem result_dest t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) →
    ∀ Θ G Ω τ Ω', JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') → lty_loc τ ∉ tc_S G →
    ∃ p lab, label_at t p = Some lab ∧ DestReq lab (lty_loc τ).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep Θr Gr Ωr τr Ωr' Hs Hn.
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) →
      ∀ Θ G Ω τ Ω', JStat (tconcl k) = Some (Θ, G, Ω, τ, Ω') → lty_loc τ ∉ tc_S G →
      ∃ p lab, label_at k p = Some lab ∧ DestReq lab (lty_loc τ)).
    { intros i k Hk He. destruct (child_ok _ _ _ _ Hv Hcc Hk) as [Hvk Hck]. rewrite Forall_forall in IH.
      apply IH; [by eapply elem_of_list_lookup_2|done|done|done]. }
    assert (Lift : ∀ i k x, ks !! i = Some k → (∃ p lab, label_at k p = Some lab ∧ DestReq lab x) →
              ∃ p lab', label_at (RNode lab ks) p = Some lab' ∧ DestReq lab' x).
    { intros i k x Hk (p & lab' & Hl & Hd). exists (i :: p), lab'. split; [by eapply label_at_child|done]. }
    unfold tconcl in Hs. simpl in Hs.
    destruct (node_view _ Hv Hep) as
      [lab0 Θ Γ Σ C Ω e τ Ω' Ht Hl _ HΩ Hτ
      |lab0 ks0 Θ Γ Σ C A N U e τ A' N' U' Ht Hl Hdr _ _ _ _ _ _ _
      |lab0 mid k0 k1 Θ Γ Σ C Ω x t1 e1 e2 τ Ω' Ω0 O0 Ω1 O1 Ht Hl Hc0 _ _ Hc1 _ _
      |lab0 k Θ Γ Σ C C' A N U l le e τ Ω' A1 N1 Ok Ht Hl _ Hck _ _ _ _
      |lab0 k Θ G A N U R τa e τ A' N' U' A1 Ok Ht Hl Hck _ _ _
      |lab0 ks0 s Θ G Ω v pats τ Ω' Ht Hl Hr Hlen Hk0 Hcl
      |lab0 k Θ s Γ Σ C Ω K bs e τ Ω' Ωb Ob Ht Hl Hrp Hck _ _];
      injection Ht as <- ->; rewrite Hl in Hs; stat Hs; simpl in Hn.
    - done.
    - exists [], lab. split; [done|exact Hdr].
    - destruct (decide (lty_loc τ = lty_loc t1)) as [Heq|Hne].
      + rewrite Heq. apply (Lift 0 k0); [done|]. eapply (IHk 0 k0 eq_refl); [by rewrite Hc0| |]; [by rewrite Hc0|].
        simpl. by rewrite <-Heq.
      + apply (Lift 1 k1); [done|]. eapply (IHk 1 k1 eq_refl); [by rewrite Hc1| |]; [by rewrite Hc1|]. simpl. set_solver.
    - apply (Lift 0 k); [done|]. eapply (IHk 0 k eq_refl); [by rewrite Hck| |]; [by rewrite Hck|done].
    - apply (Lift 0 k); [done|]. eapply (IHk 0 k eq_refl); [by rewrite Hck| |]; [by rewrite Hck|done].
    - destruct (cc_clause _ _ _ _ _ _ _ _ _ _ Hcc Hl Hr) as [p Hp].
      destruct (lookup_lt_is_Some_2 ks0 1) as [k Hk]; [rewrite Hlen; apply lookup_lt_Some in Hp; lia|].
      destruct (Hcl 0 p k Hp Hk) as (Ωc & Oc & Hc & _ & _).
      apply (Lift 1 k); [done|]. eapply (IHk 1 k Hk); [by rewrite Hc| |]; [by rewrite Hc|done].
    - simpl in Hrp. destruct Hrp as (_ & _ & _ & _ & Hneq & _).
      apply (Lift 0 k); [done|]. eapply (IHk 0 k eq_refl); [by rewrite Hck| |]; [by rewrite Hck|]. simpl.
      intros Hin. apply bind_locs_elem in Hin as [Hin|(i & b & Hb & Heq)]; [done|]. exact (Hneq i b Hb Heq).
  Qed.

  (** lem:result-loc, as the source states it: [WfDecl], a
      clause-complete derivation, [Σ ∩ N = ∅], and the result outside [Σ]
      give one of the two alternatives. Not exclusive. The first always
      holds ([result_dest]); the hypotheses beyond validity,
      clause-completeness and the result's position are unused. *)
  Corollary lem_result_loc t Θ G Ω e τ Ω' :
    WfDecl DD → TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → tc_S G ## ac_N Ω →
    lty_loc τ ∉ tc_S G →
    (∃ p lab, label_at t p = Some lab ∧ DestReq lab (lty_loc τ)) ∨
    (∃ p lab ρ Θp Gp Ωp τp Ωp', label_at t p = Some lab ∧ letloc_bind lab = Some (loc_atom (lty_loc τ), ρ) ∧
       JStat (lconcl lab) = Some (Θp, Gp, Ωp, τp, Ωp') ∧ ValidDesc DD Θp ρ (loc_pos (lty_loc τ))).
  Proof.
    intros _ Hv Hcc Hc _ Hn. left. apply (result_dest t Hv Hcc ltac:(by rewrite Hc) Θ G Ω τ Ω'); [by rewrite Hc|done].
  Qed.
End result.

(** ** lem:nursery over a whole subderivation *)

Section pending.
  Context {DD : Decls} {FD : list FunDecl}.

  Local Ltac stat H := simpl in H; injection H as <- <- <- <- <-.

  Definition PendProv (t : rtree TLabel) (Nr : LocSet) : Prop :=
    ∀ p lab, label_at t p = Some lab → ∀ Θ G Ω τ Ω', JStat (lconcl lab) = Some (Θ, G, Ω, τ, Ω') →
      ∀ x, x ∈ ac_N Ω ∨ x ∈ ac_N Ω' → x ∈ Nr ∨ IntroIn DD t x.

  Lemma pp_root k Nr Θ G Ω τ Ω' x : PendProv k Nr → JStat (tconcl k) = Some (Θ, G, Ω, τ, Ω') → x ∈ ac_N Ω' →
    x ∈ Nr ∨ IntroIn DD k x.
  Proof. intros H Hs Hx. apply (H [] (rlabel k) ltac:(by destruct k) Θ G Ω τ Ω'); [by rewrite tconcl_rlabel|by right]. Qed.

  (** Every pending member at every node of a clause-complete tree is in
      the root's input pending set, or is added by an actual [letloc]
      occurrence of the tree: on that occurrence's bound atom, at its
      position or a valid descendant, at its own [Θ]. *)
  Theorem pending_prov t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) →
    ∀ Nr, (∀ Θ G Ω τ Ω', JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') → ac_N Ω ⊆ Nr) → PendProv t Nr.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep Nr Hin.
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) →
      ∀ Θ G Ω τ Ω', JStat (tconcl k) = Some (Θ, G, Ω, τ, Ω') → PendProv k (ac_N Ω)).
    { intros i k Hk He Θ G Ω τ Ω' Hs. destruct (child_ok _ _ _ _ Hv Hcc Hk) as [Hvk Hck]. rewrite Forall_forall in IH.
      apply IH; [by eapply elem_of_list_lookup_2|done|done|done|]. intros ? ? ? ? ? Hs'. rewrite Hs in Hs'. by stat Hs'. }
    (* the children's inputs, and the root's output, against [Nr] *)
    assert (Hfin : ∀ (ChildIn : ∀ i k Θ G Ω τ Ω', ks !! i = Some k → JStat (tconcl k) = Some (Θ, G, Ω, τ, Ω') →
                      ∀ x, x ∈ ac_N Ω → x ∈ Nr ∨ IntroIn DD (RNode lab ks) x)
                   (RootOut : ∀ Θ G Ω τ Ω', JStat (lconcl lab) = Some (Θ, G, Ω, τ, Ω') →
                      ∀ x, x ∈ ac_N Ω' → x ∈ Nr ∨ IntroIn DD (RNode lab ks) x),
                 PendProv (RNode lab ks) Nr).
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
            as [Hy|Hy]; [|right; by eapply IntroIn_child].
          by apply (ChildIn i k Θk Gk Ωk τk Ωk'); [|rewrite Hck|].
        + destruct jk as [Θk sk Gk Ωk pk τk Ωk'].
          destruct (IHk i k Hk ltac:(by rewrite Hck) Θk Gk Ωk τk Ωk' ltac:(by rewrite Hck) p lab' Hl' Θ G Ω τ Ω' Hs x Hx)
            as [Hy|Hy]; [|right; by eapply IntroIn_child].
          by apply (ChildIn i k Θk Gk Ωk τk Ωk'); [|rewrite Hck|]. }
    unfold tconcl in Hin. simpl in Hin.
    destruct (node_view _ Hv Hep) as
      [lab0 Θ Γ Σ C Ω e τ Ω' Ht Hl _ HΩ Hτ
      |lab0 ks0 Θ Γ Σ C A N U e τ A' N' U' Ht Hl _ _ _ _ HN' _ _ Hch
      |lab0 mid k0 k1 Θ Γ Σ C Ω x t1 e1 e2 τ Ω' Ω0 O0 Ω1 O1 Ht Hl Hc0 HΩ0 HO0 Hc1 HΩ1 HO1
      |lab0 k Θ Γ Σ C C' A N U l le e τ Ω' A1 N1 Ok Ht Hl Hlb Hck HOk _ HN1 _
      |lab0 k Θ G A N U R τa e τ A' N' U' A1 Ok Ht Hl Hck _ HON _
      |lab0 ks0 s Θ G Ω v pats τ Ω' Ht Hl Hr Hlen Hk0 Hcl
      |lab0 k Θ s Γ Σ C Ω K bs e τ Ω' Ωb Ob Ht Hl _ Hck HΩb HOb];
      injection Ht as <- ->; rewrite Hl in Hin; specialize (Hin _ _ _ _ _ eq_refl); simpl in Hin; apply Hfin;
      try (intros ? ? ? ? ? Hs y Hy; rewrite Hl in Hs; stat Hs; simpl in Hy).
    - intros i k ? ? ? ? ? Hk. done.
    - left. apply Hin. destruct HΩ as (_ & <- & _). done.
    - intros i k ? ? ? ? ? Hk Hs y Hy. destruct (Hch i k Hk) as (v & τk & Ωk & Ok & Hck & (_ & HNk & _)).
      rewrite Hck in Hs. stat Hs. left. apply Hin. simpl in HNk. by rewrite <-HNk.
    - left. apply Hin. by apply HN'.
    - (* T-Let: the continuation reads the first premise's output *)
      assert (P0 : PendProv k0 (ac_N Ω0)) by (eapply (IHk 0 k0 eq_refl); [by rewrite Hc0|by rewrite Hc0]).
      assert (B0 : ∀ y, y ∈ ac_N O0 → y ∈ Nr ∨ IntroIn DD (RNode lab [k0; k1]) y).
      { intros y Hy. destruct (pp_root k0 _ _ _ _ _ _ y P0 ltac:(by rewrite Hc0) Hy) as [Hy'|Hy'].
        - left. apply Hin. destruct HΩ0 as (_ & <- & _). done.
        - right. by apply (IntroIn_child DD lab [k0; k1] 0 k0). }
      intros [|[|i]] k ? ? ? ? ? Hk Hs y Hy; simpl in Hk; try discriminate Hk; injection Hk as <-.
      + rewrite Hc0 in Hs. stat Hs. left. apply Hin. destruct HΩ0 as (_ & <- & _). done.
      + rewrite Hc1 in Hs. stat Hs. apply B0. destruct HO0 as (_ & -> & _). destruct HΩ1 as (_ & <- & _). done.
    - assert (P0 : PendProv k0 (ac_N Ω0)) by (eapply (IHk 0 k0 eq_refl); [by rewrite Hc0|by rewrite Hc0]).
      assert (P1 : PendProv k1 (ac_N Ω1)) by (eapply (IHk 1 k1 eq_refl); [by rewrite Hc1|by rewrite Hc1]).
      destruct HO1 as (_ & HN1 & _). rewrite <-HN1 in Hy.
      destruct (pp_root k1 _ _ _ _ _ _ y P1 ltac:(by rewrite Hc1) Hy) as [Hy'|Hy']; [|right; by apply (IntroIn_child DD lab [k0; k1] 1 k1)].
      destruct HΩ1 as (_ & HNm & _). destruct HO0 as (_ & HN0 & _). rewrite HNm, <-HN0 in Hy'.
      destruct (pp_root k0 _ _ _ _ _ _ y P0 ltac:(by rewrite Hc0) Hy') as [Hy''|Hy''];
        [|right; by apply (IntroIn_child DD lab [k0; k1] 0 k0)].
      left. apply Hin. destruct HΩ0 as (_ & <- & _). done.
    - (* the four letloc rules: their own additions *)
      intros [|i] k' ? ? ? ? ? Hk Hs y Hy; simpl in Hk; [injection Hk as <-|discriminate Hk].
      rewrite Hck in Hs. stat Hs. apply HN1 in Hy as [Hy|[Ha Hd]]; [left; by apply Hin|right].
      exists [], lab, (loc_pos l), Θ, (MkTyCtx Γ Σ C), (MkAlCtx A N U), τ, Ω'. split_and!; [done| |by rewrite Hl|done].
      by rewrite Hlb, Ha.
    - assert (P : PendProv k (ac_N (MkAlCtx A1 N1 U))) by (eapply (IHk 0 k eq_refl); [by rewrite Hck|by rewrite Hck]).
      destruct HOk as (_ & HNk & _). rewrite <-HNk in Hy.
      destruct (pp_root k _ _ _ _ _ _ y P ltac:(by rewrite Hck) Hy) as [Hy'|Hy']; [|right; by apply (IntroIn_child DD lab [k] 0 k)].
      simpl in Hy'. apply HN1 in Hy' as [Hy'|[Ha Hd]]; [left; by apply Hin|right].
      exists [], lab, (loc_pos l), Θ, (MkTyCtx Γ Σ C), (MkAlCtx A N U), τ, Ω'. split_and!; [done| |by rewrite Hl|done].
      by rewrite Hlb, Ha.
    - intros [|i] k' ? ? ? ? ? Hk Hs y Hy; simpl in Hk; [injection Hk as <-|discriminate Hk].
      rewrite Hck in Hs. stat Hs. left. by apply Hin.
    - assert (P : PendProv k (ac_N (MkAlCtx A1 N U))) by (eapply (IHk 0 k eq_refl); [by rewrite Hck|by rewrite Hck]).
      rewrite <-HON in Hy.
      destruct (pp_root k _ _ _ _ _ _ y P ltac:(by rewrite Hck) Hy) as [Hy'|Hy']; [left; by apply Hin|right].
      by apply (IntroIn_child DD lab [k] 0 k).
    - intros [|i] k ? ? ? ? ? Hk Hs y Hy.
      + destruct (Hk0 k Hk) as (Ωs & Os & Hc0 & (_ & HN0 & _)). rewrite Hc0 in Hs. stat Hs. left. apply Hin. simpl in HN0.
        by rewrite <-HN0.
      + destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hk; lia|].
        destruct (Hcl i p k Hp Hk) as (Ωc & Oc & Hc & (_ & HNc & _) & _). rewrite Hc in Hs. stat Hs. left. apply Hin. simpl in HNc.
        by rewrite <-HNc.
    - destruct (cc_clause _ _ _ _ _ _ _ _ _ _ Hcc Hl Hr) as [p Hp].
      destruct (lookup_lt_is_Some_2 ks0 1) as [k Hk]; [rewrite Hlen; apply lookup_lt_Some in Hp; lia|].
      destruct (Hcl 0 p k Hp Hk) as (Ωc & Oc & Hc & (_ & HNc & _) & (_ & HNo & _)).
      assert (P : PendProv k (ac_N Ωc)) by (eapply (IHk 1 k Hk); [by rewrite Hc|by rewrite Hc]).
      rewrite <-HNo in Hy. destruct (pp_root k _ _ _ _ _ _ y P ltac:(by rewrite Hc) Hy) as [Hy'|Hy'];
        [left; apply Hin; simpl in HNc; by rewrite <-HNc|right; by apply (IntroIn_child DD lab ks0 1 k)].
    - intros [|i] k' ? ? ? ? ? Hk Hs y Hy; simpl in Hk; [injection Hk as <-|discriminate Hk].
      rewrite Hck in Hs. stat Hs. left. apply Hin. destruct HΩb as (_ & <- & _). done.
    - assert (P : PendProv k (ac_N Ωb)) by (eapply (IHk 0 k eq_refl); [by rewrite Hck|by rewrite Hck]).
      destruct HOb as (_ & HNo & _). rewrite <-HNo in Hy.
      destruct (pp_root k _ _ _ _ _ _ y P ltac:(by rewrite Hck) Hy) as [Hy'|Hy'];
        [left; apply Hin; destruct HΩb as (_ & <- & _); done|right; by apply (IntroIn_child DD lab [k] 0 k)].
  Qed.
End pending.

(** ** lem:nursery at one node, and lem:pinned *)

Section local.
  Context {DD : Decls} {FD : list FunDecl}.

  Local Ltac stat H := simpl in H; injection H as <- <- <- <- <-.

  (** [x] is in the node's own input pending set. *)
  Definition InN (lab : TLabel) (x : Loc) : Prop :=
    ∃ Θ G Ω τ Ω', JStat (lconcl lab) = Some (Θ, G, Ω, τ, Ω') ∧ x ∈ ac_N Ω.

  (** The pending set a node threads to its child [i]: T-Let's
      continuation reads the first premise's output; every other child
      reads the node's own input. *)
  Definition ThreadN (s : rtree TLabel) (i : nat) (x : Loc) : Prop :=
    match lconcl (rlabel s) with
    | JExp (MkEJ _ _ _ (ELet _ _ _ _) _ _) =>
        if decide (i = 1) then ∃ c0 Θ G Ω τ Ω', rkids s !! 0 = Some c0 ∧ JStat (tconcl c0) = Some (Θ, G, Ω, τ, Ω') ∧
          x ∈ ac_N Ω'
        else InN (rlabel s) x
    | _ => InN (rlabel s) x
    end.

  (** A rule-local addition: [x] stands in child [i]'s input pending set
      and not in the set the node threads there. *)
  Definition LocalAdd (s : rtree TLabel) (i : nat) (x : Loc) : Prop :=
    ∃ c Θ G Ω τ Ω', rkids s !! i = Some c ∧ JStat (tconcl c) = Some (Θ, G, Ω, τ, Ω') ∧ x ∈ ac_N Ω ∧ ¬ ThreadN s i x.

  Local Lemma not_inN lab x Θ G A N U τ Ω' :
    JStat (lconcl lab) = Some (Θ, G, MkAlCtx A N U, τ, Ω') → ¬ InN lab x → x ∉ N.
  Proof. intros Hs Hn Hx. apply Hn. by exists Θ, G, (MkAlCtx A N U), τ, Ω'. Qed.

  Local Lemma not_inN' lab x Θ G Ω τ Ω' : JStat (lconcl lab) = Some (Θ, G, Ω, τ, Ω') → ¬ InN lab x → x ∉ ac_N Ω.
  Proof. intros Hs Hn Hx. apply Hn. by exists Θ, G, Ω, τ, Ω'. Qed.

  (** lem:nursery item 1, rule-local, and item 2 at the adding node. *)
  Theorem nursery_intro s i x : TValid DD FD s → IsExpOrPat (tconcl s) → LocalAdd s i x →
    ∃ ρ Θ G Ω τ Ω', letloc_bind (rlabel s) = Some (loc_atom x, ρ) ∧ JStat (lconcl (rlabel s)) = Some (Θ, G, Ω, τ, Ω') ∧
      ValidDesc DD Θ ρ (loc_pos x) ∧ (∀ u, u ∈ ac_U Ω → loc_atom u ≠ loc_atom x).
  Proof.
    intros Hv Hep (c & Θc & Gc & Ωc & τc & Oc & Hc & Hs & Hx & Hnt).
    destruct (node_view _ Hv Hep) as
      [lab0 Θ Γ Σ C Ω e τ Ω' Ht Hl _ HΩ Hτ
      |lab0 ks0 Θ Γ Σ C A N U e τ A' N' U' Ht Hl _ Hnl _ _ _ _ _ Hch
      |lab0 mid k0 k1 Θ Γ Σ C Ω x' t1 e1 e2 τ Ω' Ω0 O0 Ω1 O1 Ht Hl Hc0 HΩ0 HO0 Hc1 HΩ1 HO1
      |lab0 k Θ Γ Σ C C' A N U l le e τ Ω' A1 N1 Ok Ht Hl Hlb Hck HOk Hfr HN1 _
      |lab0 k Θ G A N U R τa e τ A' N' U' A1 Ok Ht Hl Hck _ _ _
      |lab0 ks0 s0 Θ G Ω v pats τ Ω' Ht Hl Hr Hlen Hk0 Hcl
      |lab0 k Θ s0 Γ Σ C Ω K bs e τ Ω' Ωb Ob Ht Hl _ Hck HΩb HOb]; subst s; simpl in Hc; unfold ThreadN in Hnt;
      cbn [rlabel] in Hnt; rewrite Hl in Hnt.
    - done.
    - destruct (Hch i c Hc) as (v & τk & Ωk & Ok & Hck & (_ & HNk & _)). rewrite Hck in Hs. stat Hs.
      assert (Hnt' : ¬ InN lab0 x) by (destruct e; try (exfalso; by eapply Hnl); exact Hnt).
      exfalso. apply Hnt'. exists Θ, (MkTyCtx Γ Σ C), (MkAlCtx A N U), τ, (MkAlCtx A' N' U'). split; [by rewrite Hl|].
      simpl in HNk. by rewrite <-HNk.
    - exfalso. destruct i as [|[|i]]; simpl in Hc; try discriminate Hc; injection Hc as <-; simpl in Hnt.
      + rewrite Hc0 in Hs. stat Hs. apply Hnt. exists Θ, (MkTyCtx Γ Σ C), Ω, τ, Ω'. split; [by rewrite Hl|].
        destruct HΩ0 as (_ & <- & _). done.
      + rewrite Hc1 in Hs. stat Hs. apply Hnt. exists k0, Θ, (MkTyCtx Γ Σ C), Ω0, t1, O0. split_and!; [done|by rewrite Hc0|].
        destruct HO0 as (_ & -> & _). destruct HΩ1 as (_ & <- & _). done.
    - destruct i as [|i]; simpl in Hc; [injection Hc as <-|discriminate Hc]. rewrite Hck in Hs. stat Hs. simpl in Hx.
      apply HN1 in Hx as [Hx|[Ha Hd]].
      + exfalso. apply Hnt. exists Θ, (MkTyCtx Γ Σ C), (MkAlCtx A N U), τ, Ω'. split; [by rewrite Hl|done].
      + exists (loc_pos l), Θ, (MkTyCtx Γ Σ C), (MkAlCtx A N U), τ, Ω'. cbn [rlabel]. split_and!.
        * by rewrite Hlb, Ha.
        * by rewrite Hl.
        * done.
        * intros u Hu Hau. destruct Hfr as (_ & _ & _ & _ & _ & HfU). simpl in Hu.
          exact (fresh_loc_notin _ _ u HfU (eq_trans Hau Ha) Hu).
    - exfalso. destruct i as [|i]; simpl in Hc; [injection Hc as <-|discriminate Hc]. rewrite Hck in Hs. stat Hs.
      apply Hnt. exists Θ, G, (MkAlCtx A N U), τ, (MkAlCtx A' N' U'). split; [by rewrite Hl|done].
    - exfalso. destruct i as [|i].
      + destruct (Hk0 c Hc) as (Ωs & Os & Hc0 & (_ & HN0 & _)). rewrite Hc0 in Hs. stat Hs.
        apply Hnt. exists Θ, G, Ω, τ, Ω'. split; [by rewrite Hl|]. by rewrite <-HN0.
      + destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hc; lia|].
        destruct (Hcl i p c Hp Hc) as (Ωs & Os & Hcc & (_ & HNc & _) & _). rewrite Hcc in Hs. stat Hs.
        apply Hnt. exists Θ, G, Ω, τ, Ω'. split; [by rewrite Hl|]. by rewrite <-HNc.
    - exfalso. destruct i as [|i]; simpl in Hc; [injection Hc as <-|discriminate Hc]. rewrite Hck in Hs. stat Hs.
      apply Hnt. exists Θ, (MkTyCtx Γ Σ C), Ω, τ, Ω'. split; [by rewrite Hl|]. destruct HΩb as (_ & <- & _). done.
  Qed.

  (** lem:nursery item 1, the output side, at one node of a
      clause-complete tree: a node's output pending set holds only
      members of its own input or of a child's output. Clause-completeness
      is needed: a T-Case with no clause concludes at any output pending
      set, and [LocalAdd], which reads children's inputs, cannot see
      that. *)
  Theorem nursery_out s : TValid DD FD s → ClauseComplete s → IsExpOrPat (tconcl s) →
    ∀ Θ G Ω τ Ω', JStat (lconcl (rlabel s)) = Some (Θ, G, Ω, τ, Ω') → ∀ x, x ∈ ac_N Ω' →
      x ∈ ac_N Ω ∨ ∃ i c Θc Gc Ωc τc Oc, rkids s !! i = Some c ∧ JStat (tconcl c) = Some (Θc, Gc, Ωc, τc, Oc) ∧
        x ∈ ac_N Oc.
  Proof.
    intros Hv Hcc Hep Θr Gr Ωr τr Ωr' Hs x Hx.
    destruct (node_view _ Hv Hep) as
      [lab0 Θ Γ Σ C Ω e τ Ω' Ht Hl _ HΩ Hτ
      |lab0 ks0 Θ Γ Σ C A N U e τ A' N' U' Ht Hl _ _ _ _ HN' _ _ _
      |lab0 mid k0 k1 Θ Γ Σ C Ω x' t1 e1 e2 τ Ω' Ω0 O0 Ω1 O1 Ht Hl Hc0 HΩ0 HO0 Hc1 HΩ1 HO1
      |lab0 k Θ Γ Σ C C' A N U l le e τ Ω' A1 N1 Ok Ht Hl Hlb Hck HOk Hfr HN1 _
      |lab0 k Θ G A N U R τa e τ A' N' U' A1 Ok Ht Hl Hck _ HON _
      |lab0 ks0 s0 Θ G Ω v pats τ Ω' Ht Hl Hr Hlen Hk0 Hcl
      |lab0 k Θ s0 Γ Σ C Ω K bs e τ Ω' Ωb Ob Ht Hl _ Hck HΩb HOb]; subst s; cbn [rlabel rkids] in *;
      rewrite Hl in Hs; stat Hs.
    - left. destruct HΩ as (_ & <- & _). done.
    - left. by apply HN'.
    - right. exists 1, k1, Θ, (MkTyCtx (<[x' := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C), Ω1, τ, O1. split_and!; [done|by rewrite Hc1|]. destruct HO1 as (_ & -> & _). done.
    - right. exists 0, k, Θ, (MkTyCtx Γ Σ C'), (MkAlCtx A1 N1 U), τ, Ok. split_and!; [done|by rewrite Hck|]. destruct HOk as (_ & -> & _). done.
    - right. exists 0, k, (<[R := τa]> Θ), G, (MkAlCtx A1 N U), τ, Ok. split_and!; [done|by rewrite Hck|]. by rewrite HON.
    - destruct (cc_clause _ _ _ _ _ _ _ _ _ _ Hcc Hl Hr) as [p Hp].
      destruct (lookup_lt_is_Some_2 ks0 1) as [k Hk]; [rewrite Hlen; apply lookup_lt_Some in Hp; lia|].
      destruct (Hcl 0 p k Hp Hk) as (Ωc & Oc & Hc & _ & (_ & HNc & _)).
      right. exists 1, k, Θ, G, Ωc, τ, Oc. split_and!; [done|by rewrite Hc|]. by rewrite HNc.
    - right. exists 0, k, Θ, (MkTyCtx (bind_vars Γ bs) (bind_locs Σ bs) C), Ωb, τ, Ob. split_and!; [done|by rewrite Hck|]. destruct HOb as (_ & -> & _). done.
  Qed.

  (** T-Pattern adds no pending member. *)
  Corollary nursery_pattern s i x : TValid DD FD s → (∃ j, lconcl (rlabel s) = JPat j) → ¬ LocalAdd s i x.
  Proof.
    intros Hv (j & Hj) Ha. destruct (nursery_intro s i x Hv ltac:(rewrite <-tconcl_rlabel, Hj; done) Ha)
      as (ρ & _ & _ & _ & _ & _ & Hb & _). by rewrite (letloc_bind_pat _ _ Hj) in Hb.
  Qed.

  (** lem:nursery item 1 at an actual occurrence of a tree. *)
  Corollary nursery_intro_at t p s i x : TValid DD FD t → subtree_at t p = Some s → IsExpOrPat (tconcl s) →
    LocalAdd s i x →
    ∃ ρ Θ G Ω τ Ω', label_at t p = Some (rlabel s) ∧ letloc_bind (rlabel s) = Some (loc_atom x, ρ) ∧
      JStat (lconcl (rlabel s)) = Some (Θ, G, Ω, τ, Ω') ∧ ValidDesc DD Θ ρ (loc_pos x) ∧
      (∀ u, u ∈ ac_U Ω → loc_atom u ≠ loc_atom x).
  Proof.
    intros Hv Hs He Ha. destruct (nursery_intro s i x (TValid_subtree _ _ _ Hv Hs) He Ha)
      as (ρ & Θ & G & Ω & τ & Ω' & H1 & H2 & H3 & H4).
    exists ρ, Θ, G, Ω, τ, Ω'. split_and!; [unfold label_at; by rewrite Hs|done|done|done|done].
  Qed.

  (** lem:pinned: a [letloc] occurrence's bound atom occurs in none of its
      own six inputs. *)
  Theorem lem_pinned t p lab L ρ : TValid DD FD t → label_at t p = Some lab → letloc_bind lab = Some (L, ρ) →
    ∃ Θ G Ω τ Ω', JStat (lconcl lab) = Some (Θ, G, Ω, τ, Ω') ∧ ¬ StaticOcc G Ω (NAtom L).
  Proof.
    intros Hv Hl Hb. destruct (letloc_fresh_node t p lab L ρ Hv Hl Hb) as (Θ & G & Ω & τ & Ω' & Hs & Hf).
    exists Θ, G, Ω, τ, Ω'. split; [done|]. by apply FreshCtx_not_static.
  Qed.
End local.

(** ** lem:disjoint *)

(** swf:complete and swf:nursery at a location map whose keys carry
    distinct atoms (the formation condition that makes resolution
    single-valued) give [Σ ∩ N = ∅]. *)
Theorem lem_disjoint DD Θ S M Σ N : MAtomsUnique M → Complete DD Θ S M Σ → Nursery DD Θ S M N → Σ ## N.
Proof.
  intros Hu Hc Hn x HxS HxN. destruct (Hc x HxS) as (c & Hr & τ & c' & _ & Hw).
  destruct (Hn x HxN) as (c2 & Hr2 & Hnw). rewrite (MRes_functional (DD := DD) (Θ := Θ) _ _ _ _ Hu Hr Hr2) in Hw.
  exact (Hnw (VWF_root_written (DD := DD) _ _ _ _ _ Hw)).
Qed.

(** The source's statement, with its write-once hypothesis on the store.
    It is not used: the traversal's tag read already carries it
    ([TagAt]). *)
Corollary lem_disjoint_src DD Θ S M Σ N :
  WriteOnce S → MAtomsUnique M → Complete DD Θ S M Σ → Nursery DD Θ S M N → Σ ## N.
Proof. intros _. apply lem_disjoint. Qed.

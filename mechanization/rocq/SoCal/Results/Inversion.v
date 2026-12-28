(** * lem:inversion: the last rule of an expression derivation

    - [lem_inversion_rule]: the rule a valid expression derivation ends in
      is the one its subject's outer form names ([expr_rule]). The rule is
      determined; its data are not: T-Let's intermediate triple [mid], for
      one, is fixed by the derivation, not by the subject, and a judgment's
      derivation need not be unique.
    - One lemma per form ([tinv_var] … [tinv_letregion]): the node is
      [RNode (MkTLabel r (JExp j)) ks] for the rule's own data [r], with the
      rule's conditions ([Rule_X], its output equations among them) and its
      ordered children, each child's conclusion given by the rule's premise
      ([ExpPrem]/[PatPrem]: its [Θ], its typing context, its inputs and its
      outputs, allocation environments up to [AEnvEq]). These read the
      existing per-rule adequacy lemmas at the node.
    - Output slots ([tinv_outputs_let], [tinv_outputs_letloc], [tinv_outputs_case], [tinv_outputs_letregion],
      [tinv_outputs_value]):
      - T-Var and T-Concrete-Loc repeat their inputs;
      - T-Let, the four [letloc] rules and T-Case copy a premise's outputs:
        T-Let's second premise, the [letloc] continuation, every clause; a
        T-Case with no clause constrains no output;
      - T-LetRegion masks its body's outputs at its region;
      - T-DataConstructor and T-App state their outputs in [Rule_Data],
        [Rule_App].
    - A [letloc] rule's own pending set is its continuation's input
      ([tinv_start] … [tinv_after] read it there); the conclusion's [N'] is the
      continuation's output, so the intermediate set is not an output.
    - [Θ]: every child is read at the node's [Θ] except T-LetRegion's body,
      read at [Θ[R ↦ τ]] ([TValid_child_theta], [SoCal.Results.Typing]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Rename Admission Coherent
  Results.Coherent Results.Envs.

(** The rule an expression's outer form names: one per production, the
    value and [letloc] productions split by their own sub-grammars. *)
Definition expr_rule (e : Expr) : RuleName :=
  match e with
  | EVal (VVar _) => NVarR
  | EVal (VLoc _) => NConcLocR
  | EApp _ _ _ => NAppR
  | EData _ _ _ => NDataR
  | ELet _ _ _ _ => NLetR
  | ELetLoc _ (LStart _ _) _ => NStartR
  | ELetLoc _ (LAdvTags _ _) _ => NTagsR
  | ELetLoc _ (LAdvField _ _ _ _) _ => NFieldR
  | ELetLoc _ (LAfter _) _ => NAfterR
  | ELetRegion _ _ _ => NLetRegionR
  | ECase _ _ => NCaseR
  end.

Section inversion.
  Context {DD : Decls} {FD : list FunDecl}.

  (** The node an expression derivation ends in, with its rule named by
      the subject. *)
  Lemma tinv_node t j :
    TValid DD FD t → tconcl t = JExp j →
    ∃ r ks, t = RNode (MkTLabel r (JExp j)) ks ∧ TValid DD FD (RNode (MkTLabel r (JExp j)) ks) ∧
      rule_name r = expr_rule (ej_e j).
  Proof.
    intros Hv Hc. destruct t as [[r J] ks]. unfold tconcl in Hc. simpl in Hc. subst J.
    exists r, ks. split_and!; [done|done|].
    pose proof (TValid_shape _ _ Hv) as Hs.
    repeat match type of Hs with
    | _ ∨ _ => destruct Hs as [Hs|Hs]
    end; destruct Hs as [? Hs]; repeat (match type of Hs with ∃ _, _ => destruct Hs as [? Hs] end);
      injection Hs; intros; subst; simpl; try done;
      apply TValid_RuleConcl in Hv; unfold RuleConcl in Hv; simpl in Hv;
      match goal with j : EJ |- _ => destruct j as [Θ0 [] Ω0 e0 t0 Ω0'] end; simpl in *;
      destruct e0 as [[]| | | | | |]; simpl in *; done.
  Qed.

  (** lem:inversion, the rule: fixed by the subject's outer form. *)
  Theorem lem_inversion_rule t j :
    TValid DD FD t → tconcl t = JExp j → rule_name (lrule (rlabel t)) = expr_rule (ej_e j).
  Proof. intros Hv Hc. destruct (tinv_node t j Hv Hc) as (r & ks & -> & _ & H). exact H. Qed.

  Local Ltac pick_rule Hn :=
    let r := match type of Hn with rule_name ?r = _ => r end in
    destruct r; simpl in Hn; try discriminate Hn.

  (** *** One lemma per form *)

  Theorem tinv_var t Θ G Ω x τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (EVal (VVar x)) τ̂ Ω') →
    t = RNode (MkTLabel RVar (JExp (MkEJ Θ G Ω (EVal (VVar x)) τ̂ Ω'))) [] ∧
    Rule_Var DD (MkEJ Θ G Ω (EVal (VVar x)) τ̂ Ω').
  Proof.
    intros Hv Hc. destruct (tinv_node _ _ Hv Hc) as (r & ks & -> & Hv' & Hn). pick_rule Hn.
    apply adequacy_Var in Hv' as [? ->]. done.
  Qed.

  Theorem tinv_concloc t Θ G Ω l τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (EVal (VLoc l)) τ̂ Ω') →
    t = RNode (MkTLabel RConcLoc (JExp (MkEJ Θ G Ω (EVal (VLoc l)) τ̂ Ω'))) [] ∧
    Rule_ConcLoc DD (MkEJ Θ G Ω (EVal (VLoc l)) τ̂ Ω').
  Proof.
    intros Hv Hc. destruct (tinv_node _ _ Hv Hc) as (r & ks & -> & Hv' & Hn). pick_rule Hn.
    apply adequacy_ConcLoc in Hv' as [? ->]. done.
  Qed.

  Theorem tinv_app t Θ G Ω f locs args τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (EApp f locs args) τ̂ Ω') →
    ∃ ts xs ef ks, t = RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω (EApp f locs args) τ̂ Ω'))) ks ∧
      Rule_App DD FD ts xs ef (MkEJ Θ G Ω (EApp f locs args) τ̂ Ω') ∧
      length ks = length args ∧
      (∀ i v k, args !! i = Some v → ks !! i = Some k →
         TValid DD FD k ∧
         ∃ a l', sch_args ts !! i = Some a ∧ locs !! i = Some l' ∧
           ExpPrem Θ (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) (EVal v) (MkLTy (lty_ty a) l')
             (AlCtxEq Ω) (tconcl k)).
  Proof.
    intros Hv Hc. destruct (tinv_node _ _ Hv Hc) as (r & ks & -> & Hv' & Hn). pick_rule Hn.
    apply adequacy_App in Hv'. by eexists _, _, _, ks.
  Qed.

  Theorem tinv_data t Θ G Ω K l args τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (EData K l args) τ̂ Ω') →
    ∃ τs Ls Ls' ks, t = RNode (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θ G Ω (EData K l args) τ̂ Ω'))) ks ∧
      Rule_Data DD τs Ls Ls' (MkEJ Θ G Ω (EData K l args) τ̂ Ω') ∧
      length ks = length args ∧
      (∀ i v k, args !! i = Some v → ks !! i = Some k →
         TValid DD FD k ∧
         (i < num_factored τs (lty_ty τ̂) →
            ∃ τj, τs !! i = Some τj ∧
              ExpPrem Θ (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) (EVal v)
                (MkLTy τj (MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K (S i)]))) (AlCtxEq Ω) (tconcl k)) ∧
         (num_factored τs (lty_ty τ̂) ≤ i →
            ∃ a, Ls' !! (i - num_factored τs (lty_ty τ̂)) = Some a ∧
              ExpPrem Θ (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) (EVal v)
                (MkLTy (lty_ty τ̂) (MkLoc a (loc_pos l))) (AlCtxEq Ω) (tconcl k))).
  Proof.
    intros Hv Hc. destruct (tinv_node _ _ Hv Hc) as (r & ks & -> & Hv' & Hn). pick_rule Hn.
    apply adequacy_Data in Hv'. by eexists _, _, _, ks.
  Qed.

  (** T-Let: the intermediate triple [mid] is the rule's own data, an
      existential of the derivation. The first child is read at the node's
      six inputs; the second at [Γ[x ↦ τ̂₁]], [Σ ∪ {L₁}] and [mid]. *)
  Theorem tinv_let t Θ Γ Σ C Ω x t1 e1 e2 τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) τ̂ Ω') →
    ∃ mid k0 k1, t = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) τ̂ Ω'))) [k0; k1] ∧
      TValid DD FD k0 ∧ TValid DD FD k1 ∧
      ExpPrem Θ (eq (MkTyCtx Γ Σ C)) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) e1 t1 (AlCtxEq mid)
        (tconcl k0) ∧
      ExpPrem Θ (eq (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C))
        (AEnvEq (ac_A mid)) (eq (ac_N mid)) (eq (ac_U mid)) e2 τ̂ (AlCtxEq Ω') (tconcl k1).
  Proof.
    intros Hv Hc. destruct (tinv_node _ _ Hv Hc) as (r & ks & -> & Hv' & Hn). pick_rule Hn.
    apply adequacy_Let in Hv' as (k0 & k1 & -> & H). by eexists _, k0, k1.
  Qed.

  (** T-Case: child 0 is the scrutinee, kept with no clause; children
      [1 … n] the clauses, every one at the shared output [Ω']. *)
  Theorem tinv_case t Θ G Ω v pats τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (ECase v pats) τ̂ Ω') →
    ∃ s ks, t = RNode (MkTLabel (RCase s) (JExp (MkEJ Θ G Ω (ECase v pats) τ̂ Ω'))) ks ∧
      Rule_Case DD s (MkEJ Θ G Ω (ECase v pats) τ̂ Ω') ∧
      length ks = S (length pats) ∧
      (∃ k0, ks !! 0 = Some k0 ∧ TValid DD FD k0 ∧
         ExpPrem Θ (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) (EVal v) s (AlCtxEq Ω) (tconcl k0)) ∧
      (∀ i p k, pats !! i = Some p → ks !! S i = Some k →
         TValid DD FD k ∧
         PatPrem Θ s (eq G) (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) p τ̂ (AlCtxEq Ω') (tconcl k)).
  Proof.
    intros Hv Hc. destruct (tinv_node _ _ Hv Hc) as (r & ks & -> & Hv' & Hn). pick_rule Hn.
    apply adequacy_Case in Hv'. by eexists _, ks.
  Qed.

  (** T-Pattern, at a clause judgment. *)
  Theorem tinv_pattern t Θ s Γ Σ C Ω K bs e τ̂ Ω' :
    TValid DD FD t → tconcl t = JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) τ̂ Ω') →
    ∃ k, t = RNode (MkTLabel RPattern (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) τ̂ Ω'))) [k] ∧
      Rule_Pattern DD (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) τ̂ Ω') ∧ TValid DD FD k ∧
      ExpPrem Θ (eq (MkTyCtx (bind_vars Γ bs) (bind_locs Σ bs) C))
        (AEnvEq (ac_A Ω)) (eq (ac_N Ω)) (eq (ac_U Ω)) e τ̂ (AlCtxEq Ω') (tconcl k).
  Proof.
    intros Hv Hc. destruct t as [[r J] ks]. unfold tconcl in Hc. simpl in Hc. subst J.
    pose proof (TValid_shape _ _ Hv) as Hs.
    repeat match type of Hs with _ ∨ _ => destruct Hs as [Hs|Hs] end;
      destruct Hs as [? Hs]; repeat (match type of Hs with ∃ _, _ => destruct Hs as [? Hs] end);
      injection Hs; intros; subst; try discriminate.
    apply adequacy_Pattern in Hv as (Hr & k & -> & Hk & HP). by exists k.
  Qed.

  Theorem tinv_start t Θ Γ Σ C A N U l R τ e τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) τ̂ Ω') →
    ∃ k, t = RNode (MkTLabel RStart (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) τ̂ Ω'))) [k] ∧
      Rule_Start DD (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LStart R τ) e) τ̂ Ω') ∧ TValid DD FD k ∧
      ExpPrem Θ (eq (MkTyCtx Γ Σ (<[l := LStart R τ]> C)))
        (λ Ac, opt_rel AEnvEq (a_start DD Θ A R (loc_atom l)) (Some Ac))
        (λ Nc, ∀ x, x ∈ Nc ↔ x ∈ N ∨ ∃ π, PathsReg DD Θ R π ∧ x = MkLoc (loc_atom l) (MkPos R π))
        (eq U) e τ̂ (AlCtxEq Ω') (tconcl k).
  Proof.
    intros Hv Hc. destruct (tinv_node _ _ Hv Hc) as (r & ks & -> & Hv' & Hn). pick_rule Hn.
    apply adequacy_Start in Hv' as (Hr & k & -> & Hk & HP). by exists k.
  Qed.

  Theorem tinv_tags t Θ Γ Σ C A N U l l' K e τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) τ̂ Ω') →
    ∃ τs L0 k,
      t = RNode (MkTLabel (RTags τs L0) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) τ̂ Ω'))) [k] ∧
      Rule_Tags DD τs L0 (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvTags l' K) e) τ̂ Ω') ∧ TValid DD FD k ∧
      ExpPrem Θ (eq (MkTyCtx Γ Σ (<[l := LAdvTags l' K]> C)))
        (λ Ac, opt_rel AEnvEq (a_desc DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) (Some Ac))
        (λ Nc, ∀ x, x ∈ Nc ↔
           (x ∈ N ∨ ∃ q, DescAt DD Θ (loc_pos l) q ∧ x = MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) q)) ∧
           ¬ ∃ κ π', PathsAt DD Θ (loc_pos l) (κ :: π') ∧ kcon κ ≠ K ∧
             x = MkLoc L0 (pos_extend (loc_pos l) (κ :: π')))
        (eq U) e τ̂ (AlCtxEq Ω') (tconcl k).
  Proof.
    intros Hv Hc. destruct (tinv_node _ _ Hv Hc) as (r & ks & -> & Hv' & Hn). pick_rule Hn.
    apply adequacy_Tags in Hv' as (Hr & k & -> & Hk & HP). by eexists _, _, k.
  Qed.

  Theorem tinv_field t Θ Γ Σ C A N U l l' K jj t0 e τ̂ Ω' :
    TValid DD FD t →
    tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) τ̂ Ω') →
    ∃ k,
      t = RNode (MkTLabel RField (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) τ̂ Ω'))) [k] ∧
      Rule_Field DD (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAdvField l' K jj t0) e) τ̂ Ω') ∧ TValid DD FD k ∧
      ExpPrem Θ (eq (MkTyCtx Γ Σ (<[l := LAdvField l' K jj t0]> C)))
        (λ Ac, opt_rel AEnvEq (a_point DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) (Some Ac))
        (eq (N ∪ {[l]})) (eq U) e τ̂ (AlCtxEq Ω') (tconcl k).
  Proof.
    intros Hv Hc. destruct (tinv_node _ _ Hv Hc) as (r & ks & -> & Hv' & Hn). pick_rule Hn.
    apply adequacy_Field in Hv' as (Hr & k & -> & Hk & HP). by exists k.
  Qed.

  Theorem tinv_after t Θ Γ Σ C A N U l t' e τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) τ̂ Ω') →
    ∃ k, t = RNode (MkTLabel RAfter (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) τ̂ Ω'))) [k] ∧
      Rule_After DD (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l (LAfter t') e) τ̂ Ω') ∧ TValid DD FD k ∧
      ExpPrem Θ (eq (MkTyCtx Γ Σ (<[l := LAfter t']> C)))
        (λ Ac, opt_rel AEnvEq (a_desc DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) (Some Ac))
        (λ Nc, ∀ x, x ∈ Nc ↔ x ∈ N ∨
           ∃ q, DescAt DD Θ (loc_pos l) q ∧ x = MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) q))
        (eq U) e τ̂ (AlCtxEq Ω') (tconcl k).
  Proof.
    intros Hv Hc. destruct (tinv_node _ _ Hv Hc) as (r & ks & -> & Hv' & Hn). pick_rule Hn.
    apply adequacy_After in Hv' as (Hr & k & -> & Hk & HP). by exists k.
  Qed.

  (** T-LetRegion: the body child at [Θ[R ↦ τ_a]]; the rule data [A₂],
      [U₂] are the body's own outputs, masked at [R] in the conclusion. *)
  Theorem tinv_letregion t Θ G A N U R τa e τ̂ A' N' U' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) τ̂ (MkAlCtx A' N' U')) →
    ∃ A2 U2 k,
      t = RNode (MkTLabel (RLetRegion A2 U2) (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) τ̂ (MkAlCtx A' N' U')))) [k] ∧
      Rule_LetRegion A2 U2 (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) τ̂ (MkAlCtx A' N' U')) ∧ TValid DD FD k ∧
      ExpPrem (<[R := τa]> Θ) (eq G) (λ Ac, opt_rel AEnvEq (a_insert A R) (Some Ac)) (eq N) (eq U) e τ̂
        (λ Oc, AEnvEq (ac_A Oc) A2 ∧ ac_N Oc = N' ∧ ac_U Oc = U2) (tconcl k).
  Proof.
    intros Hv Hc. destruct (tinv_node _ _ Hv Hc) as (r & ks & -> & Hv' & Hn). pick_rule Hn.
    apply adequacy_LetRegion in Hv' as (Hr & k & -> & Hk & HP). by eexists _, _, k.
  Qed.

  (** *** Output slots *)

  (** T-Var and T-Concrete-Loc repeat their inputs. *)
  Corollary tinv_outputs_value t Θ G Ω v τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (EVal v) τ̂ Ω') → AlCtxEq Ω' Ω.
  Proof.
    intros Hv Hc. destruct v as [x|l].
    - destruct (tinv_var _ _ _ _ _ _ _ Hv Hc) as [_ H]. destruct G. apply H.
    - destruct (tinv_concloc _ _ _ _ _ _ _ Hv Hc) as [_ H]. destruct G. apply H.
  Qed.

  (** T-Let, the [letloc] rules and T-Case copy a premise's outputs: the
      conclusion's [Ω'] is, up to [AEnvEq], the output of the continuation
      child (T-Let's child 1, a [letloc]'s child 0) and of every clause
      child. *)
  Corollary tinv_outputs_let t Θ Γ Σ C Ω x t1 e1 e2 τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) τ̂ Ω') →
    ∃ k1 Θ1 G1 Ω1 Ω1', subtree_at t [1] = Some k1 ∧ tconcl k1 = JExp (MkEJ Θ1 G1 Ω1 e2 τ̂ Ω1') ∧ AlCtxEq Ω1' Ω'.
  Proof.
    intros Hv Hc. destruct (tinv_let _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (mid & k0 & k1 & -> & _ & _ & _ & H1).
    apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & E & _ & _ & _ & _ & HO).
    exists k1, Θ, G1, (MkAlCtx A1 N1 U1), O1. split_and!; [done|done|done].
  Qed.

  Corollary tinv_outputs_letloc t Θ G Ω l le e τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (ELetLoc l le e) τ̂ Ω') →
    ∃ k Θ1 G1 Ω1 Ω1', subtree_at t [0] = Some k ∧ tconcl k = JExp (MkEJ Θ1 G1 Ω1 e τ̂ Ω1') ∧ AlCtxEq Ω1' Ω'.
  Proof.
    intros Hv Hc. destruct G as [Γ Σ C], Ω as [A N U].
    destruct le as [R τ|l' K|t'|l' K jj t0].
    - destruct (tinv_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & -> & _ & _ & H).
      apply ExpPrem_inv in H as (G1 & A1 & N1 & U1 & O1 & E & _ & _ & _ & _ & HO). by eexists k, _, _, _, O1.
    - destruct (tinv_tags _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (τs & L0 & k & -> & _ & _ & H).
      apply ExpPrem_inv in H as (G1 & A1 & N1 & U1 & O1 & E & _ & _ & _ & _ & HO). by eexists k, _, _, _, O1.
    - destruct (tinv_after _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & -> & _ & _ & H).
      apply ExpPrem_inv in H as (G1 & A1 & N1 & U1 & O1 & E & _ & _ & _ & _ & HO). by eexists k, _, _, _, O1.
    - destruct (tinv_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & -> & _ & _ & H).
      apply ExpPrem_inv in H as (G1 & A1 & N1 & U1 & O1 & E & _ & _ & _ & _ & HO). by eexists k, _, _, _, O1.
  Qed.

  (** At T-Case every clause child returns the shared [Ω']; with no clause
      nothing does, and [Ω'] is unconstrained by any premise. *)
  Corollary tinv_outputs_case t Θ G Ω v pats τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (ECase v pats) τ̂ Ω') →
    ∀ i p, pats !! i = Some p →
      ∃ k Θ1 s G1 Ω1 Ω1', subtree_at t [S i] = Some k ∧ tconcl k = JPat (MkPJ Θ1 s G1 Ω1 p τ̂ Ω1') ∧ AlCtxEq Ω1' Ω'.
  Proof.
    intros Hv Hc i p Hp. destruct (tinv_case _ _ _ _ _ _ _ _ Hv Hc) as (s & ks & -> & _ & Hlen & _ & Hcl).
    destruct (lookup_lt_is_Some_2 ks (S i)) as [k Hk]; [apply lookup_lt_Some in Hp; lia|].
    destruct (Hcl i p k Hp Hk) as [_ H]. apply PatPrem_inv in H as (G1 & A1 & N1 & U1 & O1 & E & _ & _ & _ & _ & HO).
    exists k, Θ, s, G1, (MkAlCtx A1 N1 U1), O1. split_and!; [by rewrite subtree_at_child|done|done].
  Qed.

  (** T-LetRegion's outputs are its body's, masked at [R]. *)
  Corollary tinv_outputs_letregion t Θ G A N U R τa e τ̂ A' N' U' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) τ̂ (MkAlCtx A' N' U')) →
    ∃ k G1 Ω1 A2 U2, subtree_at t [0] = Some k ∧
      tconcl k = JExp (MkEJ (<[R := τa]> Θ) G1 Ω1 e τ̂ (MkAlCtx A2 N' U2)) ∧
      AEnvEq A' (a_remove A2 R) ∧ U' = filter (λ x, pos_region (loc_pos x) ≠ R) U2.
  Proof.
    intros Hv Hc. destruct (tinv_letregion _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (A2 & U2 & k & -> & Hr & _ & H).
    apply ExpPrem_inv in H as (G1 & A1 & N1 & U1 & [A2' N2' U2'] & E & _ & _ & _ & _ & (HA2 & HN2 & HU2)).
    simpl in HA2, HN2, HU2. subst N2' U2'.
    destruct Hr as (_ & _ & _ & _ & _ & HA & HU). exists k, G1, (MkAlCtx A1 N1 U1), A2', U2.
    split_and!; [done|done| |done]. rewrite HA. apply a_remove_proper. by symmetry.
  Qed.
End inversion.

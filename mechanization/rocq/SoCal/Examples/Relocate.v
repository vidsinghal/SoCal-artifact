(** * Typing transport under a relocation: examples

    **Valid derivations carried by a relocation** ([relocate_exp], every
    hypothesis checked). The relocations are [σ_par]'s
    ([par_loc σ R_r R_x] at a location substitution [σ] whose result root
    [L_r^{R_r}] is sent to [L_o^{R_x}]), so [par_relocation] supplies the
    relocation conditions.
    - [ex_merge_locations]: two source locations [L_w^{R₂}] and
      [L_q^{R_q}], both in [Γ] and [Σ], merged into one actual location
      [L_a^{R_o}]: the relocation is not injective, and the T-Let
      reading both is carried.
    - [ex_reloc_shared_region]: the same derivation, the two source positions
      [R₂.ε] and [R_q.ε] sent to two positions of one actual region
      [R_k : Box], [R_k.(MkBox,2)] and [R_k.(MkBox,1).(Node,1)].
    - [ex_reloc_local_region]: [Examples.TypingMore]'s
      [letregion R₅ in letloc L₅^{R₅} = start in let q = MkP L₅^{R₅} in w]:
      the body is read at [Θ[R₅ ↦ P]], and the relocation's type
      preservation is carried there ([RelTy_extend]); the bound region is
      neither moved nor an image.
    - [ex_let_state] and [ex_result_disequality]: a [letloc]-start body
      over the two merged parameters. Its T-Let's first premise, a
      T-DataConstructor, empties the pending set and fills the consumable
      set; the second premise is read at that intermediate state. The
      T-LetLoc-Start node's result disequality [L_w^{R₂} ≠ L₅^{R₅}] is
      kept at [L_a^{R_o} ≠ L₅^{R₅}]: the result is moved, by a relocation
      that sends [L_w^{R₂}] and [L_q^{R_q}] to one image (the proof uses
      no injectivity).
    - [ex_clause_binder]: a two-clause case whose result [w] is moved to
      the position of a clause binder; T-Pattern's disequality is kept,
      the binder atoms being neither moved nor targets ([PatA] nonempty).

    **A binder condition is necessary** ([ex_binder_target]): with
    [L_w^{R₂}] sent to [L₅^{R_b.(Node,1)}], the [letloc]-bound atom [L₅]
    is a target atom. Every other hypothesis holds (type preservation, the
    input contract, the bound region's condition), and the relocated
    derivation is not valid: T-LetLoc-Start's freshness premise fails at
    the relocated variable environment.

    **Algebraic facts** (computed, no derivation) are the stated values of
    the relocations at single locations, inside the examples above. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Subst Results.Subst CallSplit Results.CallSplit
  Relocate Results.Relocate Results.SigmaPar
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore.

Notation Rq := (MkRegion 61).
Notation Ro := (MkRegion 62).
Notation Rk := (MkRegion 63).
Notation Rr := (MkRegion 64).
Notation Rx := (MkRegion 65).
Notation Lq := (MkAtom 61).
Notation La := (MkAtom 62).
Notation Lc := (MkAtom 63).
Notation Lr := (MkAtom 64).
Notation Lo := (MkAtom 65).
Notation vs := (MkVar 61).
Notation lq := (MkLoc Lq (MkPos Rq [])).
Notation la := (MkLoc La (MkPos Ro [])).
Notation lo := (MkLoc Lo (MkPos Rx [])).
Notation tq := (MkLTy P lq).

(** The relocation of a substitution [σ] with result root at [R_r] and
    output region [R_x]. *)
Notation rf σ := (par_loc σ Rr Rx).
Notation rg σ := (par_pos σ Rr).

Ltac allnodes :=
  repeat match goal with
  | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
  | |- Forall _ _ => constructor
  end.

(** No [letloc] or clause binder, no bound region. *)
Lemma RelSubj_none g MR (e : Expr) :
  ll_atoms e = [] → pb_atoms e = [] → region_binders e = [] → RelSubj g MR (λ _, False) (λ _, False) e.
Proof. intros H1 H2 H3. split_and!; intros ? Hin; [rewrite H1 in Hin|rewrite H2 in Hin|rewrite H3 in Hin]; set_solver. Qed.

Lemma RelIn_empty MA MR LetA PatA G :
  (∀ l, l ∈ tc_S G → LetA (loc_atom l) → False) → RelIn MA MR LetA PatA G (MkAlCtx ∅ ∅ ∅).
Proof.
  intros HS. split; simpl; [set_solver|set_solver| |by intros l Hl HL; destruct (HS l Hl HL)].
  intros R st Hst. by rewrite lookup_empty in Hst.
Qed.

(** ** Two locations merged, two positions in one region *)

Definition Θ2 : Theta := {[R2 := P; Rq := P; Ro := P; Rk := Box]}.
Definition Γ2 : TEnv := {[vw := tw; vs := tq]}.
Definition Σ2 : LocSet := {[lw; lq]}.
Definition er2 : Expr := ELet vq tw (EVal (VVar vw)) (EVal (VVar vs)).
Definition tr2 : rtree TLabel :=
  RNode (MkTLabel (RLet Ωc) (JExp (MkEJ Θ2 (MkTyCtx Γ2 Σ2 ∅) Ωc er2 tq Ωc)))
    [leaf RVar (MkEJ Θ2 (MkTyCtx Γ2 Σ2 ∅) Ωc (EVal (VVar vw)) tw Ωc);
     leaf RVar (MkEJ Θ2 (MkTyCtx (<[vq := tw]> Γ2) (Σ2 ∪ {[lw]}) ∅) Ωc (EVal (VVar vs)) tq Ωc)].

Lemma valid_tr2 : TValid DD [] tr2.
Proof.
  apply adequacy_Let. eexists _, _. split_and!; [done| | |eprem|eprem];
    (apply adequacy_Var; split; [|done]; simpl; split_and!; [reflexivity|unfold Σ2; set_solver|tyat|reflexivity]).
Qed.

Lemma cc_tr2 : ClauseComplete tr2.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) tr2) by (unfold tr2, leaf; allnodes).
  by rewrite (H p lab Hl) in Hn.
Qed.

(** Every relocation of this shape whose type preservation holds at [Θ₂]
    carries [tr2]. *)
Lemma tr2_relocate σ :
  ls_pos σ Rx = None → RelTy DD (rg σ) Θ2 →
  TValid DD [] (rl_tree (rf σ) tr2) ∧ ClauseComplete (rl_tree (rf σ) tr2) ∧
  tconcl (rl_tree (rf σ) tr2) =
    JExp (MkEJ Θ2 (MkTyCtx (lm_tenv (rf σ) Γ2) (lm_locset (rf σ) Σ2) ∅) Ωc (lm_expr (rf σ) er2) (lm_lty (rf σ) tq) Ωc).
Proof.
  intros Hx Hty.
  destruct (relocate_exp (rf σ) (rg σ) (par_MA σ) (par_TA σ) (par_MR σ Rr) DD [] (λ _, False) (λ _, False) tr2 Θ2 Γ2 Σ2 ∅
    Ωc er2 tq Ωc (par_relocation σ Rr Rx Hx) (par_MA_dec σ) (par_MR_dec σ Rr) (λ _ H _, H) (λ _ H, match H with
    | or_introl H | or_intror H => False_ind _ H end) valid_tr2 cc_tr2 eq_refl Hty (RelIn_empty _ _ _ _ _ (λ _ _ H, H))
    (RelSubj_none _ _ er2 eq_refl eq_refl eq_refl)) as (H1 & H2 & H3 & _).
  by split_and!.
Qed.

Definition σa : LocSubst := MkLS [(Lw, R2); (Lq, Rq); (Lr, Rr)] [la; la; lo].

Lemma RelTy_σa : RelTy DD (rg σa) Θ2.
Proof.
  apply par_RelTy. intros [|[|[|i]]] L r t Hr Ht Hne; simpl in *; simplify_eq; try done;
    (eexists _, _; split_and!; [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity]).
Qed.

Example ex_merge_locations :
  TValid DD [] (rl_tree (rf σa) tr2) ∧ ClauseComplete (rl_tree (rf σa) tr2) ∧
  rf σa lw = la ∧ rf σa lq = la ∧ lw ≠ lq.
Proof.
  destruct (tr2_relocate σa eq_refl RelTy_σa) as (H1 & H2 & _). split_and!; [done|done|reflexivity|reflexivity|done].
Qed.

Definition lk2 : Loc := MkLoc La (MkPos Rk [MkKey MkBox 2]).
Definition lk1 : Loc := MkLoc Lc (MkPos Rk [MkKey MkBox 1; κN1]).
Definition σb : LocSubst := MkLS [(Lw, R2); (Lq, Rq); (Lr, Rr)] [lk2; lk1; lo].

Lemma RelTy_σb : RelTy DD (rg σb) Θ2.
Proof.
  apply par_RelTy. intros [|[|[|i]]] L r t Hr Ht Hne; simpl in *; simplify_eq; try done;
    (eexists _, _; split_and!; [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity]).
Qed.

Example ex_reloc_shared_region :
  TValid DD [] (rl_tree (rf σb) tr2) ∧ ClauseComplete (rl_tree (rf σb) tr2) ∧
  rf σb lw = lk2 ∧ rf σb lq = lk1 ∧ pos_region (loc_pos lk2) = pos_region (loc_pos lk1) ∧ loc_pos lk2 ≠ loc_pos lk1.
Proof.
  destruct (tr2_relocate σb eq_refl RelTy_σb) as (H1 & H2 & _). split_and!; [done|done|reflexivity|reflexivity|done|done].
Qed.

(** ** A local region *)

Definition σc : LocSubst := MkLS [(Lw, R2); (Lr, Rr)] [MkLoc La pRN; lo].

Lemma valid_tlrc : TValid DD [] (tlr F5c).
Proof. apply valid_tlr. by intros π. Qed.

Lemma cc_tlr F : ClauseComplete (tlr F).
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) (tlr F))
    by (unfold tlr, tst, tlet5, tmkp, tw2, leaf; allnodes). by rewrite (H p lab Hl) in Hn.
Qed.

(** [L₅] is neither moved nor a target. *)
Lemma L5_free σ : (∀ q, q ∈ ls_roots σ → q.1 ≠ L5) → (∀ t, t ∈ ls_targets σ → loc_atom t ≠ L5) →
  ¬ par_MA σ L5 ∧ ¬ par_TA σ L5.
Proof.
  intros Hr Ht. unfold par_MA, par_TA. split.
  - intros (q & Hq & Hin)%elem_of_list_fmap. by apply (Hr q Hin).
  - intros [(q & Hq & Hin)%elem_of_list_fmap|(t & Hin & He)]; [by apply (Hr q Hin)|by apply (Ht t Hin)].
Qed.

(** [R₅] is not moved, and no moved position's image stands there. *)
Lemma R5_bound σ : (∀ q, q ∈ ls_roots σ → q.2 ≠ R5) →
  (∀ i L r t, ls_roots σ !! i = Some (L, r) → ls_targets σ !! i = Some t → r ≠ Rr → pos_region (loc_pos t) ≠ R5) →
  RelBound (rg σ) (par_MR σ Rr) R5.
Proof.
  intros Hr Ht. split.
  - intros [[ρ Hρ] _]. apply ls_pos_Some in Hρ as (i & L & t & Hi & _). apply (Hr (L, R5)); [|done].
    by eapply elem_of_list_lookup_2.
  - intros ρ [[ρ' Hρ'] Hne]. unfold par_pos. rewrite Hρ', decide_False by done.
    apply ls_pos_Some in Hρ' as (i & L & t & Hi & Hti & ->). simpl. by apply (Ht i L (pos_region ρ) t).
Qed.

Lemma tlr_relocate σ :
  ls_pos σ Rx = None → RelTy DD (rg σ) Θg →
  (∀ q, q ∈ ls_roots σ → q.1 ≠ L5 ∧ q.1 ≠ Lw → q.2 ≠ R5) →
  (∀ q, q ∈ ls_roots σ → q.1 ≠ L5) → (∀ t, t ∈ ls_targets σ → loc_atom t ≠ L5) →
  (∀ q, q ∈ ls_roots σ → q.2 ≠ R5) →
  (∀ i L r t, ls_roots σ !! i = Some (L, r) → ls_targets σ !! i = Some t → r ≠ Rr → pos_region (loc_pos t) ≠ R5) →
  TValid DD [] (rl_tree (rf σ) (tlr F5c)) ∧ ClauseComplete (rl_tree (rf σ) (tlr F5c)).
Proof.
  intros Hx Hty _ Hr5 Ht5 HR5 Hti.
  destruct (relocate_exp (rf σ) (rg σ) (par_MA σ) (par_TA σ) (par_MR σ Rr) DD [] (λ a, a = L5) (λ _, False) (tlr F5c)
    Θg Γd Σd ∅ Ωc elr tw Ωc (par_relocation σ Rr Rx Hx) (par_MA_dec σ) (par_MR_dec σ Rr)) as (H1 & H2 & _).
  - by intros a _ [].
  - intros a [->|[]]. by apply L5_free.
  - apply valid_tlrc.
  - apply cc_tlr.
  - reflexivity.
  - done.
  - apply RelIn_empty. intros l Hl Ha. unfold Σd in Hl. simpl in Hl. apply elem_of_singleton in Hl as ->. done.
  - split_and!.
    + intros a Ha. simpl in Ha. set_solver.
    + intros a Ha. simpl in Ha. set_solver.
    + intros R0 HR0. simpl in HR0. apply elem_of_list_singleton in HR0 as ->. by apply R5_bound.
  - by split.
Qed.

Lemma RelTy_σc : RelTy DD (rg σc) Θg.
Proof.
  apply par_RelTy. intros [|[|i]] L r t Hr Ht Hne; simpl in *; simplify_eq; try done.
  eexists _, _. split_and!; [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity].
Qed.

(** The body under the [letregion] is read at [Θ[R₅ ↦ P]]; the moved
    variable [w] now stands at [R_b.(Node,1)]. *)
Example ex_reloc_local_region :
  TValid DD [] (rl_tree (rf σc) (tlr F5c)) ∧ ClauseComplete (rl_tree (rf σc) (tlr F5c)) ∧
  judg_theta (tconcl (rl_tree (rf σc) (tst F5c))) = <[R5 := P]> Θg ∧ Θg !! R5 = None ∧
  rf σc lw = MkLoc La pRN.
Proof.
  destruct (tlr_relocate σc eq_refl RelTy_σc) as [H1 H2].
  - intros q Hq _. simpl in Hq. set_solver.
  - intros q Hq. simpl in Hq. set_solver.
  - intros t Ht. simpl in Ht. set_solver.
  - intros q Hq. simpl in Hq. set_solver.
  - intros [|[|i]] L r t Hr Ht Hne; simpl in *; simplify_eq; done.
  - split_and!; [done|done|reflexivity|reflexivity|reflexivity].
Qed.

(** ** A binder condition is necessary *)

(** [L_w^{R₂}] goes to [L₅^{R_b.(Node,1)}]: [L₅] is a target atom. *)
Definition σf : LocSubst := MkLS [(Lw, R2); (Lr, Rr)] [MkLoc L5 pRN; lo].

Example ex_binder_target :
  RelTy DD (rg σf) Θg ∧ RelBound (rg σf) (par_MR σf Rr) R5 ∧
  RelIn (par_MA σf) (par_MR σf Rr) (λ a, a = L5) (λ _, False) (MkTyCtx Γd Σd ∅) Ωc ∧
  RelSubj (rg σf) (par_MR σf Rr) (λ a, a = L5) (λ _, False) elr ∧
  IsRelocation (rf σf) (rg σf) (par_MA σf) (par_TA σf) (par_MR σf Rr) ∧
  ¬ par_MA σf L5 ∧ par_TA σf L5 ∧ L5 ∈ ll_atoms elr ∧
  TValid DD [] (tlr F5c) ∧ ClauseComplete (tlr F5c) ∧ ¬ TValid DD [] (rl_tree (rf σf) (tlr F5c)).
Proof.
  assert (HB : RelBound (rg σf) (par_MR σf Rr) R5).
  { apply R5_bound; [intros q Hq; simpl in Hq; set_solver|].
    intros [|[|i]] L r t Hr Ht Hne; simpl in *; simplify_eq; done. }
  split_and!.
  - apply par_RelTy. intros [|[|i]] L r t Hr Ht Hne; simpl in *; simplify_eq; try done.
    eexists _, _. split_and!; [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity].
  - exact HB.
  - apply RelIn_empty. intros l Hl Ha. unfold Σd in Hl. simpl in Hl. apply elem_of_singleton in Hl as ->. done.
  - split_and!.
    + intros a Ha. simpl in Ha. set_solver.
    + intros a Ha. simpl in Ha. set_solver.
    + intros R0 HR0. simpl in HR0. apply elem_of_list_singleton in HR0 as ->. exact HB.
  - by apply par_relocation.
  - unfold par_MA. simpl. set_solver.
  - right. exists (MkLoc L5 pRN). split; [simpl; set_solver|done].
  - simpl. set_solver.
  - apply valid_tlrc.
  - apply cc_tlr.
  - intros Hv. unfold tlr in Hv. rewrite rl_tree_node in Hv. unfold rl_lab, rl_judg, rl_ej, rl_tyctx in Hv.
    cbn [lrule lconcl rl_rule ej_theta ej_ty ej_in ej_e ej_t ej_out tc_G tc_S tc_C lm_expr fmap list_fmap] in Hv.
    apply adequacy_LetRegion in Hv as (_ & k & [= <-] & Hvk & _).
    unfold tst in Hvk. rewrite rl_tree_node in Hvk. unfold rl_lab, rl_judg, rl_ej, rl_tyctx in Hvk.
    cbn [lrule lconcl rl_rule ej_theta ej_ty ej_in ej_e ej_t ej_out tc_G tc_S tc_C lm_expr lm_le] in Hvk.
    apply adequacy_Start in Hvk as (Hr & _). destruct Hr as (_ & _ & _ & (Hf & _) & _).
    apply Hf. apply elem_of_tenv_names. exists vw, (MkLTy P (MkLoc L5 pRN)). split; [reflexivity|]. right. by_decide.
Qed.

(** ** An intermediate allocation state, and a result disequality *)

(** [letloc L₅^{R₅} = start in let q : P@L₅^{R₅} = MkP L₅^{R₅} in w], at
    [Γ₂], [Σ₂] (the two parameters [w], [s]), [R₅] in [Θ]. *)
Definition Θe : Theta := <[R5 := P]> Θ2.
Definition A5e : AEnv := {[R5 := Started F5c]}.
Definition C5e : CEnv := <[l5 := LStart R5 P]> ∅.

Definition tw2e : rtree TLabel :=
  leaf RVar (MkEJ Θe (MkTyCtx (<[vq := MkLTy P l5]> Γ2) (Σ2 ∪ {[l5]}) C5e) (MkAlCtx A5e ∅ U5) (EVal (VVar vw)) tw
    (MkAlCtx A5e ∅ U5)).
Definition tmkpe : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θe (MkTyCtx Γ2 Σ2 C5e) (MkAlCtx A5e {[l5]} ∅) (EData MkP l5 []) (MkLTy P l5)
    (MkAlCtx A5e ∅ U5)).
Definition tlete : rtree TLabel :=
  RNode (MkTLabel (RLet (MkAlCtx A5e ∅ U5)) (JExp (MkEJ Θe (MkTyCtx Γ2 Σ2 C5e) (MkAlCtx A5e {[l5]} ∅) elet tw
    (MkAlCtx A5e ∅ U5)))) [tmkpe; tw2e].
Definition tste : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ Θe (MkTyCtx Γ2 Σ2 ∅) (MkAlCtx {[R5 := Unstarted]} ∅ ∅) estart tw
    (MkAlCtx A5e ∅ U5)))) [tlete].

Lemma valid_tmkpe : TValid DD [] tmkpe.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] P) with 0. simpl. split_and!.
  - done.
  - apply InCtors_P_MkP.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne. apply paths_P in Hp. done.
  - intros H. lia.
  - intros _. exists L5. split_and!; [done|obs|set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_const_singleton; [reflexivity|constructor].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. unfold U5. split; [intros ->%elem_of_singleton; by right|intros [(Hx & _ & _)| ->]; set_solver].
Qed.

Lemma valid_tste : TValid DD [] tste.
Proof.
  apply adequacy_Start. split.
  - unfold Rule_Start. simpl. split_and!.
    + done.
    + obs.
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
      split_and!; [| |unfold Fresh; by_decide| |unfold Fresh; by_decide|unfold Fresh; by_decide].
      * apply Fresh_tenv_iff. intros x t Hx. unfold Γ2 in Hx. map_cases Hx; split; try by_decide; intros [=].
      * apply Fresh_locset_iff. intros x Hx. unfold Σ2 in Hx. set_unfold in Hx. destruct Hx as [->| ->]; by_decide.
      * apply AFresh_atom. intros R f π L' HA. apply lookup_singleton_Some in HA as [_ [=]].
    + set_solver.
    + done.
  - exists tlete. split_and!; [done| |].
    + apply adequacy_Let. exists tmkpe, tw2e. split_and!; [done|apply valid_tmkpe| |eprem|eprem].
      apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σ2; set_solver|tyat|reflexivity].
    + simpl. split_and!; try done.
      * intros x. split.
        -- intros ->%elem_of_singleton. right. exists []. split; [|done]. exists P. split; [done|constructor].
        -- intros [Hx|(π & (τR & [= <-] & Hp%paths_P) & ->)]; [set_solver|subst; set_solver].
Qed.

Lemma cc_tste : ClauseComplete tste.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) tste)
    by (unfold tste, tlete, tmkpe, tw2e, leaf; allnodes). by rewrite (H p lab Hl) in Hn.
Qed.

Lemma RelTy_σa_e : RelTy DD (rg σa) Θe.
Proof.
  apply par_RelTy. intros [|[|[|i]]] L r t Hr Ht Hne; simpl in *; simplify_eq; try done;
    (eexists _, _; split_and!; [reflexivity|reflexivity|apply type_at_exact_spec; reflexivity]).
Qed.

Lemma tste_relocate :
  TValid DD [] (rl_tree (rf σa) tste) ∧ ClauseComplete (rl_tree (rf σa) tste) ∧
  tconcl (rl_tree (rf σa) tste) =
    JExp (MkEJ Θe (MkTyCtx (lm_tenv (rf σa) Γ2) (lm_locset (rf σa) Σ2) ∅) (MkAlCtx {[R5 := Unstarted]} ∅ ∅)
      (lm_expr (rf σa) estart) (lm_lty (rf σa) tw) (MkAlCtx A5e ∅ U5)).
Proof.
  destruct (relocate_exp (rf σa) (rg σa) (par_MA σa) (par_TA σa) (par_MR σa Rr) DD [] (λ a, a = L5) (λ _, False) tste
    Θe Γ2 Σ2 ∅ (MkAlCtx {[R5 := Unstarted]} ∅ ∅) estart tw (MkAlCtx A5e ∅ U5) (par_relocation σa Rr Rx eq_refl)
    (par_MA_dec σa) (par_MR_dec σa Rr)) as (H1 & H2 & H3 & _).
  - by intros a _ [].
  - intros a [->|[]]. apply L5_free; intros q Hq; simpl in Hq; set_solver.
  - apply valid_tste.
  - apply cc_tste.
  - reflexivity.
  - apply RelTy_σa_e.
  - split; simpl; [set_solver|set_solver| |].
    + intros R st Hst. apply lookup_singleton_Some in Hst as [<- <-]. split; [|done].
      intros [[ρ Hρ] _]. discriminate.
    + intros l Hl Ha. unfold Σ2 in Hl. set_unfold in Hl. destruct Hl as [->| ->]; discriminate.
  - split_and!; intros ? Hin; simpl in Hin; set_solver.
  - by split_and!.
Qed.

(** The T-Let's first premise moves [L₅^{R₅}] from the pending to the
    consumable set, and the second is read there; the relocated tree
    keeps both states. *)
Example ex_let_state :
  TValid DD [] (rl_tree (rf σa) tste) ∧
  label_at (rl_tree (rf σa) tste) [0] = Some (rl_lab (rf σa) (rlabel tlete)) ∧
  lrule (rlabel tlete) = RLet (MkAlCtx A5e ∅ U5) ∧
  (∃ j, lconcl (rlabel tlete) = JExp j ∧ ej_in j = MkAlCtx A5e {[l5]} ∅).
Proof. split_and!; [apply tste_relocate|reflexivity|reflexivity|eexists; split; reflexivity]. Qed.

(** The relocation identifies the two parameters; the start rule's result
    disequality is kept at the image. *)
Example ex_result_disequality :
  TValid DD [] (rl_tree (rf σa) tste) ∧ rf σa lw = rf σa lq ∧ lw ≠ lq ∧
  lty_loc (lm_lty (rf σa) tw) = la ∧ la ≠ l5 ∧ lty_loc tw ≠ l5.
Proof. split_and!; [apply tste_relocate|reflexivity|done|reflexivity|done|done]. Qed.

(** ** Clauses: the result moved onto a binder's position *)

(** [Examples.TypingMore]'s two-clause case on [y : Tree@L_y^{R_b}],
    each clause returning [w]. [σ_c] sends [w]'s [L_w^{R₂}] to
    [L_a^{R_b.(Node,1)}], the position of the [Node] clause's first binder
    [L₇^{R_b.(Node,1)}]; T-Pattern's disequality between the result and
    that binder is kept, the atoms differing. *)
Lemma tcase_relocate :
  TValid DD [] (rl_tree (rf σc) tcase) ∧ ClauseComplete (rl_tree (rf σc) tcase).
Proof.
  destruct (relocate_exp (rf σc) (rg σc) (par_MA σc) (par_TA σc) (par_MR σc Rr) DD [] (λ _, False)
    (λ a, a = MkAtom 7 ∨ a = MkAtom 8 ∨ a = MkAtom 9) tcase Θg Γc Σc ∅ Ωc ecase tw Ωc
    (par_relocation σc Rr Rx eq_refl) (par_MA_dec σc) (par_MR_dec σc Rr)) as (H1 & H2 & _).
  - by intros a [].
  - intros a [[]|Ha]. unfold par_MA, par_TA. simpl.
    destruct Ha as [->|[->| ->]]; split; [set_solver| |set_solver| |set_solver|];
      intros [Hq|(t & Ht & He)]; [set_solver| |set_solver| |set_solver|];
      set_unfold in Ht; destruct Ht as [->|[->|[]]]; discriminate.
  - apply valid_tcase.
  - apply ex_case_two.
  - reflexivity.
  - apply RelTy_σc.
  - apply RelIn_empty. by intros l Hl [].
  - split_and!.
    + intros a Ha. simpl in Ha. set_solver.
    + intros a Ha. simpl in Ha. set_unfold in Ha. naive_solver.
    + intros R0 HR0. simpl in HR0. set_solver.
  - by split.
Qed.

Example ex_clause_binder :
  TValid DD [] (rl_tree (rf σc) tcase) ∧ ClauseComplete (rl_tree (rf σc) tcase) ∧
  lty_loc (lm_lty (rf σc) tw) = MkLoc La pRN ∧ rf σc (MkLoc (MkAtom 7) pRN) = MkLoc (MkAtom 7) pRN ∧
  loc_pos (MkLoc La pRN) = loc_pos (MkLoc (MkAtom 7) pRN) ∧ MkLoc La pRN ≠ MkLoc (MkAtom 7) pRN.
Proof. destruct tcase_relocate as [H1 H2]. split_and!; [done|done|reflexivity|reflexivity|reflexivity|done]. Qed.

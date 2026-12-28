(** * The D-App reduct's scope, binders and binder uniqueness: richer examples

    None of these examples is a full configuration: no [CfgWF] example
    has been constructed for a call with a local region, a nonempty
    supply, an enclosing context or shared actual regions. That is an
    absent example, not an impossibility; building one would take a whole
    admission witness for a new program. The full
    configuration-level instance ([prog_f]) is
    [Examples.DAppReduct.ex_cfg_reduct_facts].

    Labels: step-level = an actual D-App reduct, computed from an actual
    supply, σ and [vsub], with every hypothesis of the lemma proved
    ([dapp_state]'s: function lookup, scheme form, freshness of the picks,
    the call's valid T-App node, def:singlybound of the call in its
    context, the function's valid, clause-complete T-FunctionDef tree,
    scheme agreement), no configuration claimed; syntactic = a generic
    lemma applied to concrete syntax.

    (a) A local region and a nonempty supply: [Examples.CensusRegion]'s
        call [g [L_o^{R_o}] ()], [g]'s body
        [letregion R₅ : P in letloc L₅^{R₅} = start R₅ in …], at the supply
        [R₅', L₅', y', q'].
    - [ex_g_reduct_scope] (step-level): [reduct_scope_core] at that step:
      the exact reduct is
      [letregion R₅' : P in letloc L₅'^{R₅'} = start R₅' in
       let y' : Tree@L_o^{R_o} = Leaf L_o^{R_o} in
       let q' : P@L₅'^{R₅'} = MkP L₅'^{R₅'} in y'];
      [ScopeDisc] of the σ-stage and of the reduct, [MainScope], binders
      exactly the supply, every atom or region a pick or a name of the
      call; the [letregion] annotation [P] kept ([lr_reduct]); and
      def:singlybound of the reduct against [g]'s declarations and the
      bootstrap [L₈₉, R₈₉] ([SinglyBound_replace]). Limitations: [g]
      takes no parameter ([θ = ∅]); the context is empty; [dapp_singly]
      itself is not applied, since it asks for the bootstrap root in [M]
      ([MDef]) and this step's [M] is empty; the replacement lemma it is
      built on is applied directly instead.
    - [ex_g_scope_chain] (syntactic, on that step's own data): the three
      transport lemmas one at a time, with their hypotheses discharged:
      [fr_scope] (no pick is a free name of the body), [lm_scope] (σ keeps
      the picks' atoms and brings in only [L_o, R_o], no pick) and
      [vsub_scope] (θ = ∅ names nothing).

    (b) An enclosing context [E = let z : Tree@L_o^{R_o} = □ in Leaf L^{R_o}]
        whose continuation names an atom [L]. The context is not typed: the
        lemmas ask only for def:singlybound of [E[g [L_o^{R_o}] ()]], not
        for its derivation.
    - [ex_ctx_fresh] (predicate-level): with [L = L₅'] the supply
      [R₅', L₅', y', q'] is not [FreshPicks] (the pick [L₅'] occurs in the
      continuation), and the reduct it would give breaks [ScopeDisc] and
      def:singlybound in [E]; the same supply is fresh when the
      continuation names another atom, and the supply [R₅', L₆, y', q']
      is fresh for [L = L₅'].
    - [ex_ctx_reduct] (step-level): [reduct_scope_core] at the call in
      that context with the supply [R₅', L₆, y', q'], then
      [SinglyBound_replace] and [ScopeDisc_fill_replace]: the reduct and
      [E[r']] satisfy def:singlybound, and [E[r']] is scope-disciplined.
      Limitations as in (a), and the context is untyped.

    (c) Shared actual regions and two parameters:
        [Examples.ArgStage]'s [k : ∀_{L_x^{R_x}, L_y^{R_y}, L_f^{R_f}}.
        P@L_x^{R_x} → P@L_y^{R_y} → Tree@L_f^{R_f}], called as
        [k [L_a^{R_a}; L_a^{R_a}; L_o^{R_o}] (a; L_a^{R_a})].
    - [ex_k_reduct_scope] (step-level): σ sends the distinct scheme
      regions [R_x ≠ R_y] (and roots) to the same actual [R_a] (σ not
      injective), [θ = {x₁ ↦ a, x₂ ↦ L_a^{R_a}}] substitutes both
      parameters simultaneously; [reduct_scope_core] gives [ScopeDisc],
      [MainScope], binders = the supply [z₁', z₂'] and the names
      condition for the exact reduct
      [let z₁' = a in let z₂' = L_a^{R_a} in Leaf L_o^{R_o}], and
      [SinglyBound_replace] its def:singlybound. Limitation: [k]'s body
      binds only variables, so the atom/region scope constraints are
      vacuous there.
    - [ex_k_shared_binders] (syntactic): the same σ and θ applied, by
      [lm_scope] and [vsub_scope], to a body that does bind a region and an
      atom ([letregion R₉ : P in letloc L₉^{R₉} = start R₉ in …] around
      [k]'s body): scope discipline survives the non-injective σ and the
      two-parameter substitution. The body is not a declared function's.

    (d) Discharge against a target pair (def:settled), predicate-level, on
        the output [L_b^{R_b}] with family [F = {L_b^{R_b},
        L_b^{R_b.(Node,1)}}] and a pending member [L₅₀^{R_b}] outside it.
    - [ex_discharge_target]: a target pair whose pending set
      [{L₅₁^{R_b.(Node,1)}}] holds no location on [L_b]:
      [discharge_replacement] gives [Discharged (N ∪ F) N_tgt U_tgt].
    - [ex_discharge_on_atom]: a target pending set [{L_b^{R_b.(Node,1)}}]
      on the output atom: [N] is discharged against it, every member of
      [F] is on [L_b], but [N ∪ F] is not discharged.
    - [ex_tapp_pair_not_target]: T-App's own output pair
      [(N ∖ F, {L_b^{R_b}} ∪ U)] satisfies the target condition (no member
      on [L_b]) but [N] is not discharged against it, nor is [N ∪ F]:
      [N ∖ F] keeps [L₅₀^{R_b}]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Typing Results.Typing
  Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction
  Results.SubstLoc Rename Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic
  Results.SubstFresh CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar
  Results.SigmaCarry Results.PendingOut Results.FunBodyFresh Results.ResultRoot Results.StartBound Results.CallStage
  Traces Results.SimSubst Results.ArgStage Chains Results.Chains Results.Weaken Results.Reconstruct Results.Census
  Results.DAppCensus Results.FreshenInv Results.ScopeTransport Results.ReductScope Results.ReductSingly
  Results.ReductAdequacy Results.DAppReduct
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.ArgStage Examples.PendingOut Examples.CensusRegion.

(** ** Helpers *)

Lemma disjoint_lists (A B : list Name) : Forall (λ n, n ∉ B) A → ∀ n, n ∈ A → n ∈ B → False.
Proof. rewrite Forall_forall. intros H n HA HB. by apply (H n HA). Qed.

(** [SinglyBound_replace] at a D-App replacement, from the picks' freshness
    and [reduct_scope_core]'s binder and name facts, when the bootstrap
    names are no pick. ([dapp_singly] reads the latter off [MDef].) *)
Lemma sb_replace_picks Θ S M E r FD sup r' Lb Rb :
  SinglyBoundAgainst (fill E r) FD Lb Rb → expr_binders r = [] → FreshPicks Θ S M E r FD sup →
  ScopeDisc r' → expr_binders r' = sup →
  (∀ n, n ∈ expr_names r' → sort_of n ≠ 2 → n ∈ sup ∨ n ∈ expr_names r) →
  NAtom Lb ∉ sup → NRegion Rb ∉ sup → SinglyBoundAgainst (fill E r') FD Lb Rb.
Proof.
  intros Hsb H0 Hpk HS Hb Hnm HLb HRb. apply (SinglyBound_replace E r r' FD Lb Rb Hsb H0 HS).
  - rewrite Hb. apply Hpk.
  - intros n Hn. rewrite Hb in Hn. split_and!.
    + by apply (pick_not_expr Θ S M E r FD sup Hpk).
    + by apply (pick_not_fd Θ S M E r FD sup Hpk).
    + by intros ->.
    + by intros ->.
  - intros n Hn Hs. destruct (Hnm n Hn Hs) as [H|H]; [right; by rewrite Hb|by left].
Qed.

Ltac sd := repeat first [done | by_decide | apply Forall_forall; by_decide | split].

(** * (a) A local region and a nonempty supply *)

Definition red_g (R : Region) (L : Atom) (y q : Var) : Expr :=
  ELetRegion R P (ELetLoc (MkLoc L (MkPos R [])) (LStart R P)
    (ELet y (MkLTy Tree lout) (EData Leaf lout [])
      (ELet q (MkLTy P (MkLoc L (MkPos R []))) (EData MkP (MkLoc L (MkPos R [])) []) (EVal (VVar y))))).

Lemma red_g_eq : vsub ∅ e2g = red_g R5' L5' vy' vq'.
Proof. reflexivity. Qed.

Theorem ex_g_reduct_scope :
  vsub ∅ e2g = red_g R5' L5' vy' vq' ∧
  ScopeDisc e2g ∧ ScopeDisc (vsub ∅ e2g) ∧ MainScope (vsub ∅ e2g) ∧
  expr_binders (vsub ∅ e2g) = [NRegion R5'; NAtom L5'; NVar vy'; NVar vq'] ∧
  (∀ n, n ∈ expr_names (vsub ∅ e2g) → sort_of n ≠ 2 → n ∈ sup_g ∨ n ∈ expr_names main_g) ∧
  lr_binders (vsub ∅ e2g) = [(R5', P)] ∧
  (lr_binders (vsub ∅ e2g)).*2 = (lr_binders (body_g R5 L5 vy vq)).*2 ∧
  SinglyBoundAgainst (vsub ∅ e2g) FDg (MkAtom 89) (MkRegion 89).
Proof.
  pose proof (reduct_scope_core DD FDg Θg [] ∅ CHole vg [lout] [] ts_g [] (body_g R5 L5 vy vq) sup_g
    (body_g R5' L5' vy' vq') ∅ (MkAtom 89) (MkRegion 89) _ _ _ _ _ _ _ _ _ _ _ _ fd_g ∅ [t_body R5 L5 vy vq]
    lookup_g form_g eq_refl cons_g picks_g freshen_g valid_tapp_g sb_main_g ok_g agree_g ltac:(by left) eq_refl
    valid_tfun_g cc_tfun_g eq_refl) as H.
  cbv zeta in H. destruct H as (HS2 & HS & HM & Hb & Hnm).
  split_and!; [done|done|done|done|done|done|reflexivity| |].
  - exact (lr_reduct ts_g [lout] sup_g (body_g R5 L5 vy vq) (body_g R5' L5' vy' vq') ∅ freshen_g).
  - apply (sb_replace_picks Θg [] ∅ CHole main_g FDg sup_g (vsub ∅ e2g) (MkAtom 89) (MkRegion 89) sb_main_g eq_refl
      picks_g HS Hb Hnm); by_decide.
Qed.

Example ex_g_scope_chain :
  let σ := dapp_sigma ts_g [lout] in
  fr [] (body_g R5 L5 vy vq) sup_g = Some (body_g R5' L5' vy' vq', []) ∧
  ScopeDisc (body_g R5' L5' vy' vq') ∧
  ScopeDisc (ls_expr σ (body_g R5' L5' vy' vq')) ∧
  ScopeDisc (vsub ∅ (ls_expr σ (body_g R5' L5' vy' vq'))) ∧
  vsub ∅ (ls_expr σ (body_g R5' L5' vy' vq')) = vsub ∅ e2g.
Proof.
  cbv zeta. set (σ := dapp_sigma ts_g [lout]).
  assert (Hfr : fr [] (body_g R5 L5 vy vq) sup_g = Some (body_g R5' L5' vy' vq', [])) by reflexivity.
  (* Freshen: no pick is a free name of the body *)
  assert (HS1 : ScopeDisc (body_g R5' L5' vy' vq')).
  { apply (proj1 fr_scope _ [] sup_g _ [] Hfr).
    - intros a b Hab. by apply elem_of_nil in Hab.
    - apply picks_g.
    - intros q m Hq _ Hm Heq. simpl in Heq. subst m. apply (proj1 FreeIn_names) in Hm.
      exact (disjoint_lists sup_g (expr_names (body_g R5 L5 vy vq)) ltac:(by_decide) q Hq Hm). }
  (* σ: keeps the picks' atoms, brings in only the call's names *)
  assert (HS2 : ScopeDisc (ls_expr σ (body_g R5' L5' vy' vq'))).
  { rewrite (proj1 (lm_expr_ls σ)). apply (proj1 (lm_scope (ls_loc σ) _ (ls_loc_names σ))); [done| |].
    - intros l Hl. apply ls_loc_atom_not_root. apply (proj2 (elem_of_atoms_of _ _)) in Hl.
      change (loc_atom l ∈ [L5']) in Hl. apply elem_of_list_singleton in Hl. rewrite Hl. by_decide.
    - apply Forall_forall. by_decide. }
  (* vsub: θ = ∅ names nothing *)
  assert (HS3 : ScopeDisc (vsub ∅ (ls_expr σ (body_g R5' L5' vy' vq')))).
  { apply (proj1 vsub_scope); [done|]. intros n _ (x & w & Hx & _). by rewrite lookup_empty in Hx. }
  split_and!; done.
Qed.

(** * (b) An enclosing context whose continuation names an atom *)

Notation Lk1 := (MkAtom 91).
Notation L6 := (MkAtom 92).
Notation vz9 := (MkVar 91).

Definition Ek (L : Atom) : Ctx := CLet vz9 (MkLTy Tree lout) CHole (EData Leaf (MkLoc L (MkPos Ro [])) []).
Definition sup_g6 : list Name := [NRegion R5'; NAtom L6; NVar vy'; NVar vq'].

Lemma picks_ctx_other : FreshPicks Θg [] ∅ (Ek Lk1) main_g FDg sup_g.
Proof. split; [by_decide|]. repeat (apply Forall_cons_2; [apply fresh_transition_iff; by_decide|]). apply Forall_nil_2. Qed.

Lemma picks_ctx6 : FreshPicks Θg [] ∅ (Ek L5') main_g FDg sup_g6.
Proof. split; [by_decide|]. repeat (apply Forall_cons_2; [apply fresh_transition_iff; by_decide|]). apply Forall_nil_2. Qed.

Lemma picks_g6 : FreshPicks Θg [] ∅ CHole main_g FDg sup_g6.
Proof. split; [by_decide|]. repeat (apply Forall_cons_2; [apply fresh_transition_iff; by_decide|]). apply Forall_nil_2. Qed.

Lemma sb_ctx : SinglyBoundAgainst (fill (Ek L5') main_g) FDg (MkAtom 89) (MkRegion 89).
Proof. by_decide. Qed.

Example ex_ctx_fresh :
  ¬ FreshPicks Θg [] ∅ (Ek L5') main_g FDg sup_g ∧
  ¬ ScopeDisc (fill (Ek L5') (vsub ∅ e2g)) ∧
  ¬ SinglyBoundAgainst (fill (Ek L5') (vsub ∅ e2g)) FDg (MkAtom 89) (MkRegion 89) ∧
  FreshPicks Θg [] ∅ (Ek Lk1) main_g FDg sup_g ∧
  FreshPicks Θg [] ∅ (Ek L5') main_g FDg sup_g6.
Proof.
  split_and!.
  - intros [_ H]. rewrite Forall_forall in H. destruct (H (NAtom L5') ltac:(by_decide)) as [Hf _].
    apply Hf. by_decide.
  - intros (_ & _ & H & _). destruct (H (NAtom L5') ltac:(by_decide)) as [_ H2]. apply H2. by_decide.
  - by_decide.
  - apply picks_ctx_other.
  - apply picks_ctx6.
Qed.

Theorem ex_ctx_reduct :
  let r' := vsub ∅ (dapp_stage2 ts_g [lout] (body_g R5' L6 vy' vq')) in
  freshen sup_g6 (body_g R5 L5 vy vq) = Some (body_g R5' L6 vy' vq') ∧
  r' = red_g R5' L6 vy' vq' ∧
  ScopeDisc r' ∧ expr_binders r' = sup_g6 ∧
  SinglyBoundAgainst r' FDg (MkAtom 89) (MkRegion 89) ∧
  SinglyBoundAgainst (fill (Ek L5') r') FDg (MkAtom 89) (MkRegion 89) ∧
  ScopeDisc (fill (Ek L5') r').
Proof.
  assert (Hfr : freshen sup_g6 (body_g R5 L5 vy vq) = Some (body_g R5' L6 vy' vq')) by reflexivity.
  pose proof (reduct_scope_core DD FDg Θg [] ∅ (Ek L5') vg [lout] [] ts_g [] (body_g R5 L5 vy vq) sup_g6
    (body_g R5' L6 vy' vq') ∅ (MkAtom 89) (MkRegion 89) _ _ _ _ _ _ _ _ _ _ _ _ fd_g ∅ [t_body R5 L5 vy vq]
    lookup_g form_g eq_refl cons_g picks_ctx6 Hfr valid_tapp_g sb_ctx ok_g agree_g ltac:(by left) eq_refl
    valid_tfun_g cc_tfun_g eq_refl) as H.
  cbv zeta in H |- *. destruct H as (_ & HS & _ & Hb & Hnm).
  assert (HL : NAtom (MkAtom 89) ∉ sup_g6) by by_decide. assert (HR : NRegion (MkRegion 89) ∉ sup_g6) by by_decide.
  split_and!; try done.
  - exact (sb_replace_picks Θg [] ∅ CHole main_g FDg sup_g6 _ (MkAtom 89) (MkRegion 89) sb_main_g eq_refl picks_g6
      HS Hb Hnm HL HR).
  - by apply (sb_replace_picks Θg [] ∅ (Ek L5') main_g FDg sup_g6 _ (MkAtom 89) (MkRegion 89) sb_ctx eq_refl picks_ctx6).
  - apply (ScopeDisc_fill_replace (Ek L5') main_g _ eq_refl); [sd|done| |].
    + intros n Hn. rewrite Hb in Hn. by apply (pick_not_expr Θg [] ∅ (Ek L5') main_g FDg sup_g6 picks_ctx6).
    + intros n Hn Hs. destruct (Hnm n Hn Hs) as [H|H]; [right; by rewrite Hb|by left].
Qed.

(** * (c) Shared actual regions and two parameters *)

Theorem ex_k_reduct_scope :
  let σ := dapp_sigma ts_k [la2; la2; lo2] in
  let r' := vsub θk (dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2')) in
  Rx2 ≠ Ry2 ∧ lx2 ≠ ly2 ∧ ls_loc σ lx2 = la2 ∧ ls_loc σ ly2 = la2 ∧
  vec_subst [x1; x2] [VVar va2; VLoc la2] = Some θk ∧
  r' = ELet z1' (MkLTy P la2) (EVal (VVar va2)) (ELet z2' (MkLTy P la2) (EVal (VLoc la2)) (EData Leaf lo2 [])) ∧
  ScopeDisc r' ∧ MainScope r' ∧ expr_binders r' = sup_k ∧
  (∀ n, n ∈ expr_names r' → sort_of n ≠ 2 → n ∈ sup_k ∨ n ∈ expr_names main_k) ∧
  SinglyBoundAgainst r' FDk (MkAtom 130) (MkRegion 130).
Proof.
  pose proof (reduct_scope_core DD FDk Θk [] ∅ CHole vk [la2; la2; lo2] [VVar va2; VLoc la2] ts_k [x1; x2]
    (body_k z1 z2) sup_k (body_k z1' z2') θk (MkAtom 130) (MkRegion 130) _ _ _ _ _ _ _ _ _ _ _ _ fd_k ∅ [kbody]
    lookup_k form_k eq_refl cons_k picks_k freshen_k valid_tapp_k sb_main_k ok_k agree_k ltac:(by left) eq_refl
    valid_tfun_k cc_tfun_k vec_subst_k) as H.
  cbv zeta in H |- *. destruct H as (_ & HS & HM & Hb & Hnm).
  split_and!; try done.
  apply (sb_replace_picks Θk [] ∅ CHole main_k FDk sup_k _ (MkAtom 130) (MkRegion 130) sb_main_k eq_refl picks_k);
    try done; by_decide.
Qed.

Notation R9 := (MkRegion 119).
Notation L9 := (MkAtom 119).

(** [k]'s body under a local region and a [letloc] (not a declared body). *)
Definition e_bk : Expr :=
  ELetRegion R9 P (ELetLoc (MkLoc L9 (MkPos R9 [])) (LStart R9 P)
    (ELet z1' (MkLTy P lx2) (EVal (VVar x1)) (ELet z2' (MkLTy P ly2) (EVal (VVar x2)) (EData Leaf lf2 [])))).

Example ex_k_shared_binders :
  let σ := dapp_sigma ts_k [la2; la2; lo2] in
  ScopeDisc e_bk ∧ ScopeDisc (ls_expr σ e_bk) ∧ ScopeDisc (vsub θk (ls_expr σ e_bk)) ∧
  vsub θk (ls_expr σ e_bk) =
    ELetRegion R9 P (ELetLoc (MkLoc L9 (MkPos R9 [])) (LStart R9 P)
      (ELet z1' (MkLTy P la2) (EVal (VVar va2)) (ELet z2' (MkLTy P la2) (EVal (VLoc la2)) (EData Leaf lo2 [])))) ∧
  expr_binders (vsub θk (ls_expr σ e_bk)) = expr_binders e_bk.
Proof.
  cbv zeta. set (σ := dapp_sigma ts_k [la2; la2; lo2]).
  assert (HS0 : ScopeDisc e_bk) by sd.
  assert (HS1 : ScopeDisc (ls_expr σ e_bk)).
  { rewrite (proj1 (lm_expr_ls σ)). apply (proj1 (lm_scope (ls_loc σ) _ (ls_loc_names σ))); [done| |].
    - intros l Hl. apply ls_loc_atom_not_root. apply (proj2 (elem_of_atoms_of _ _)) in Hl.
      change (loc_atom l ∈ [L9]) in Hl. apply elem_of_list_singleton in Hl. rewrite Hl. by_decide.
    - apply Forall_forall. by_decide. }
  assert (HS2 : ScopeDisc (vsub θk (ls_expr σ e_bk))).
  { apply (proj1 vsub_scope); [done|]. intros n Hn (x & w & Hx & Hw). unfold θk in Hx. simpl in Hx.
    apply lookup_insert_Some in Hx as [[_ <-]|[_ Hx]].
    - exact (disjoint_lists (ar (expr_binders (ls_expr σ e_bk))) (val_names (VVar va2)) ltac:(by_decide) n Hn Hw).
    - apply lookup_insert_Some in Hx as [[_ <-]|[_ Hx]]; [|by rewrite lookup_empty in Hx].
      exact (disjoint_lists (ar (expr_binders (ls_expr σ e_bk))) (val_names (VLoc la2)) ltac:(by_decide) n Hn Hw). }
  split_and!; try done; reflexivity.
Qed.

(** * (d) Discharge against a target pair *)

Notation l50 := (MkLoc (MkAtom 50) pR).
Notation l51N := (MkLoc (MkAtom 51) pRN).

Definition Fb : LocSet := {[lr Lb; lf]}.
Definition Nd : LocSet := {[l50]}.

Lemma Fb_atom : ∀ x, x ∈ Fb → loc_atom x = loc_atom (lr Lb).
Proof. intros x Hx. unfold Fb in Hx. set_unfold in Hx. by destruct Hx as [->| ->]. Qed.

Lemma Fb_OutFam x : x ∈ Fb ↔ OutFam DD (lr Lb) Tree x.
Proof.
  unfold Fb, OutFam. set_unfold. split.
  - intros [->| ->]; [exists []|exists [κN1]]; split; [constructor|reflexivity|apply PathOf_Tree_N1|reflexivity].
  - intros (πc & Hp & ->). apply paths_Tree in Hp as [->| ->]; [by left|by right].
Qed.

Lemma roots_lrLb : ∀ l, l ∈ ({[lr Lb]} : LocSet) → pos_path (loc_pos l) = [].
Proof. intros l ->%elem_of_singleton. reflexivity. Qed.

Example ex_discharge_target :
  Discharged Nd {[l51N]} {[lr Lb]} ∧ (∀ l, l ∈ ({[l51N]} : LocSet) → loc_atom l ≠ loc_atom (lr Lb)) ∧
  Discharged (Nd ∪ Fb) {[l51N]} {[lr Lb]}.
Proof.
  assert (Hd : Discharged Nd {[l51N]} {[lr Lb]}) by (split; [unfold Nd; by_decide|apply roots_lrLb]).
  assert (Ht : ∀ l, l ∈ ({[l51N]} : LocSet) → loc_atom l ≠ loc_atom (lr Lb)) by (intros l ->%elem_of_singleton; done).
  split_and!; [done|done|]. exact (discharge_replacement Nd Fb {[l51N]} {[lr Lb]} (lr Lb) Hd Fb_atom Ht).
Qed.

Example ex_discharge_on_atom :
  Discharged Nd {[lf]} {[lr Lb]} ∧ (∀ x, x ∈ Fb → loc_atom x = loc_atom (lr Lb)) ∧
  ¬ (∀ l, l ∈ ({[lf]} : LocSet) → loc_atom l ≠ loc_atom (lr Lb)) ∧
  ¬ Discharged (Nd ∪ Fb) {[lf]} {[lr Lb]}.
Proof.
  split_and!.
  - split; [unfold Nd; by_decide|apply roots_lrLb].
  - apply Fb_atom.
  - intros H. by apply (H lf); [apply elem_of_singleton|].
  - intros [H _]. assert (Hin : lf ∈ (Nd ∪ Fb) ∩ {[lf]}) by (unfold Fb; set_solver). rewrite H in Hin. set_solver.
Qed.

Example ex_tapp_pair_not_target :
  let N := Nd ∪ Fb in
  (∀ l, l ∈ N ∖ Fb → loc_atom l ≠ loc_atom (lr Lb)) ∧
  ¬ Discharged N (N ∖ Fb) ({[lr Lb]} ∪ ∅) ∧ ¬ Discharged (N ∪ Fb) (N ∖ Fb) ({[lr Lb]} ∪ ∅).
Proof.
  cbv zeta. assert (HN : (Nd ∪ Fb) ∖ Fb = Nd) by (unfold Nd, Fb; by_decide).
  rewrite HN. split_and!.
  - intros l Hl. unfold Nd in Hl. apply elem_of_singleton in Hl as ->. done.
  - intros [H _]. assert (Hin : l50 ∈ (Nd ∪ Fb) ∩ Nd) by (unfold Nd; set_solver). rewrite H in Hin. set_solver.
  - intros [H _]. assert (Hin : l50 ∈ (Nd ∪ Fb ∪ Fb) ∩ Nd) by (unfold Nd; set_solver). rewrite H in Hin. set_solver.
Qed.

(** * lem:cenv: the structure of the location-constraint environment

    - Rule by rule ([cenv_child]): every expression or clause rule passes its
      [C] to each premise unchanged, except the four [letloc] rules, which
      pass their continuation [C] extended by one entry at the bound
      location — a key absent from [C], the bound atom being fresh;
      T-FunctionDef types its body at [C = ∅] ([cenv_fundef]); T-Program
      types its main expression at one [start] entry ([cenv_program]).
    - Along a derivation ([lem_cenv]): the [C] at any judgment of an
      expression or clause derivation is exactly the root's input [C]
      together with the entries of the [letloc] binders enclosing it — each
      at an address [a₀] of which the judgment's address is [a₀ ++ 0 :: r],
      inside the binder's continuation — and nothing besides; an entry is a
      whole binding, its key and its value.
    - Consequences: an atom occurring in the root's [C] — in a key or in a
      value — is bound by no [letloc] of the derivation
      ([letloc_not_rootC], lem:pinned read through lem:cenv), so an entry of
      any judgment's [C] at a key on such an atom is the root's own
      ([root_entry]).

    Constraint lookup is exact-key lookup throughout. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Names Envs Results.Envs Traversal Deriv Results.Deriv
  Chains Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Flow
  Results.Flow Results.Nursery Results.Weaken Results.ClaimFlow.

(** A [letloc] node's own entry. *)
Definition letloc_entry (lab : TLabel) : option (Loc * LocExpr) :=
  if is_letloc_rule (lrule lab) then
    match lconcl lab with
    | JExp j => match ej_e j with ELetLoc l le _ => Some (l, le) | _ => None end
    | _ => None
    end
  else None.

(** The [C] a node passes to its continuation. *)
Definition pass_C (lab : TLabel) (C : CEnv) : CEnv :=
  match letloc_entry lab with Some (l, le) => <[l := le]> C | None => C end.

(** The [C] at an address. *)
Definition nodeC (t : rtree TLabel) (p : NodeAddr) : option CEnv := label_at t p ≫= λ lab, JC (lconcl lab).

Lemma LetlocAt_entry t p l le : LetlocAt t p l le → ∃ lab, label_at t p = Some lab ∧ letloc_entry lab = Some (l, le).
Proof.
  intros (lab & e & Θ & G & Ω & τ & Ω' & Hl & Hr & Hc). exists lab. split; [done|].
  unfold letloc_entry. by rewrite Hr, Hc.
Qed.

Lemma fresh_cenv_key a C (k : Loc) : Fresh (NAtom a) (cenv_names C) → loc_atom k = a → C !! k = None.
Proof.
  intros Hf Ha. destruct (C !! k) as [le|] eqn:Hk; [|done]. exfalso. apply Hf. apply elem_of_cenv_names.
  exists k, le. split; [done|left]. rewrite <-Ha. by left.
Qed.

Section rules.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A [letloc] node's bound atom is fresh for its six inputs. *)
  Lemma letloc_entry_fresh lab ks l le :
    TValid DD FD (RNode lab ks) → letloc_entry lab = Some (l, le) →
    ∃ Θ G Ω τ Ω', JStat (lconcl lab) = Some (Θ, G, Ω, τ, Ω') ∧ FreshCtx (NAtom (loc_atom l)) G Ω.
  Proof.
    intros Hv He. assert (Hb : letloc_bind lab = Some (loc_atom l, loc_pos l)).
    { unfold letloc_entry, letloc_bind in *. destruct (is_letloc_rule (lrule lab)); [|done].
      destruct (lconcl lab) as [j| | |]; try done. destruct (ej_e j); try done. by injection He as -> ->. }
    destruct (letloc_fresh_node (DD := DD) (FD := FD) (RNode lab ks) [] lab (loc_atom l) (loc_pos l) Hv eq_refl Hb)
      as (Θ & G & Ω & τ & Ω' & Hj & Hf).
    by exists Θ, G, Ω, τ, Ω'.
  Qed.

  (** Rule by rule: a child's [C] is the node's, or the node's with its
      [letloc] entry added at a key it did not have. *)
  Theorem cenv_child lab ks i k Cn :
    TValid DD FD (RNode lab ks) → JC (lconcl lab) = Some Cn → ks !! i = Some k →
    JC (tconcl k) = Some (pass_C lab Cn) ∧ ∀ l le, letloc_entry lab = Some (l, le) → Cn !! l = None.
  Proof.
    intros Hv HC Hk. split.
    2: { intros l le He. destruct (letloc_entry_fresh lab ks l le Hv He) as (Θ & G & Ω & τ & Ω' & Hj & Hf).
         destruct (lconcl lab) as [j|j| |] eqn:Hlc; simpl in HC, Hj; try done.
         - injection Hj as _ <- _ _ _. destruct j as [? [] ? ? ? ?]. simpl in HC |- *. injection HC as ->.
           by apply (fresh_cenv_key (loc_atom l)); [apply Hf|].
         - unfold letloc_entry in He. rewrite Hlc in He. by destruct (is_letloc_rule (lrule lab)). }
    unfold pass_C. shapes Hv; simpl in HC |- *; try done.
    - apply adequacy_Var in Hv as [_ ->]. done.
    - apply adequacy_ConcLoc in Hv as [_ ->]. done.
    - destruct G0 as [Γ Σ C0]. injection HC as <-.
      apply adequacy_App in Hv as (_ & Hlen & Hks). destruct (lookup_lt_is_Some_2 args i) as [v Hvi];
        [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hvi Hk) as (_ & a & l' & _ & _ & Hp). by apply JC_ExpPrem in Hp.
    - destruct G0 as [Γ Σ C0]. injection HC as <-.
      apply adequacy_Data in Hv as (_ & Hlen & Hks). destruct (lookup_lt_is_Some_2 args i) as [v Hvi];
        [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hvi Hk) as (_ & H1 & H2).
      destruct (decide (i < num_factored τs (lty_ty t0))) as [Hi|Hi].
      + destruct (H1 Hi) as (? & _ & Hp). by apply JC_ExpPrem in Hp.
      + destruct (H2 ltac:(lia)) as (? & _ & Hp). by apply JC_ExpPrem in Hp.
    - injection HC as <-. apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1).
      destruct i as [|[|i]]; simpl in Hk; injection Hk as <- || done; [by apply JC_ExpPrem in H0|by apply JC_ExpPrem in H1].
    - injection HC as <-. apply adequacy_Pattern in Hv as (_ & k0 & -> & _ & Hp).
      destruct i as [|i]; simpl in Hk; [|done]. injection Hk as <-. by apply JC_ExpPrem in Hp.
    - destruct G0 as [Γ Σ C0]. injection HC as <-.
      apply adequacy_Case in Hv as (_ & Hlen & (k0 & Hk0 & _ & Hp0) & Hks). destruct i as [|i].
      + rewrite Hk0 in Hk. injection Hk as <-. by apply JC_ExpPrem in Hp0.
      + destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
        destruct (Hks i pt k Hpt Hk) as (_ & Hp). by apply JC_PatPrem in Hp.
    - injection HC as <-. apply adequacy_Start in Hv as (_ & k0 & -> & _ & Hp).
      destruct i as [|i]; simpl in Hk; [|done]. injection Hk as <-. by apply JC_ExpPrem in Hp.
    - injection HC as <-. apply adequacy_Tags in Hv as (_ & k0 & -> & _ & Hp).
      destruct i as [|i]; simpl in Hk; [|done]. injection Hk as <-. by apply JC_ExpPrem in Hp.
    - injection HC as <-. apply adequacy_Field in Hv as (_ & k0 & -> & _ & Hp).
      destruct i as [|i]; simpl in Hk; [|done]. injection Hk as <-. by apply JC_ExpPrem in Hp.
    - injection HC as <-. apply adequacy_After in Hv as (_ & k0 & -> & _ & Hp).
      destruct i as [|i]; simpl in Hk; [|done]. injection Hk as <-. by apply JC_ExpPrem in Hp.
    - destruct G0 as [Γ Σ C0]. injection HC as <-.
      apply adequacy_LetRegion in Hv as (_ & k0 & -> & _ & Hp).
      destruct i as [|i]; simpl in Hk; [|done]. injection Hk as <-. by apply JC_ExpPrem in Hp.
  Qed.

  (** T-FunctionDef types its body at [C = ∅]. *)
  Lemma cenv_fundef Nb Θ fd ks k :
    TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) → ks !! 0 = Some k → JC (tconcl k) = Some ∅.
  Proof.
    intros Hv Hk. apply adequacy_FunDef in Hv as (_ & k0 & -> & _ & Hp). simpl in Hk. injection Hk as <-.
    apply ExpPrem_inv in Hp as (G & A & N & U & O & -> & <- & _). done.
  Qed.

  (** T-Program types its main expression at one [start] entry. *)
  Lemma cenv_program R L Θ P t Ω' ks k :
    TValid DD FD (RNode (MkTLabel (RProgram R L) (JProg (MkPrJ Θ P t Ω'))) ks) →
    ks !! length (top_funs P) = Some k → ∃ τR, Θ !! R = Some τR ∧ JC (tconcl k) = Some {[loc_root L R := LStart R τR]}.
  Proof.
    intros Hv Hk. apply adequacy_Program in Hv as (_ & _ & _ & (k0 & Hk0 & _ & Hp)). rewrite Hk in Hk0.
    injection Hk0 as <-. apply ExpPrem_inv in Hp as (G & A & N & U & O & -> & (τR & HR & ->) & _).
    by exists τR.
  Qed.
End rules.

Lemma nodeC_nil t : nodeC t [] = JC (tconcl t).
Proof. done. Qed.

Lemma nodeC_cons lab ks i k p : ks !! i = Some k → nodeC (RNode lab ks) (i :: p) = nodeC k p.
Proof. intros Hk. unfold nodeC, label_at. simpl. by rewrite Hk. Qed.

Lemma entry_LetlocAt t p lab l le : label_at t p = Some lab → letloc_entry lab = Some (l, le) → LetlocAt t p l le.
Proof.
  intros Hl He. unfold letloc_entry in He. destruct (is_letloc_rule (lrule lab)) eqn:Hr; [|done].
  destruct (lconcl lab) as [j| | |] eqn:Hc; try done. destruct j as [Θ G Ω e τ Ω']. simpl in He.
  destruct e; try done. injection He as -> ->. by exists lab, e, Θ, G, Ω, τ, Ω'.
Qed.

Lemma JC_JStat J Θ G Ω τ Ω' : JStat J = Some (Θ, G, Ω, τ, Ω') → JC J = Some (tc_C G).
Proof.
  destruct J as [[? [] ? ? ? ?]|[? ? [] ? ? ? ?]| |]; simpl; intros H; try done; injection H; intros; by subst.
Qed.

Section derivation.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma letloc_one_child lab ks bl ble : TValid DD FD (RNode lab ks) → letloc_entry lab = Some (bl, ble) → length ks = 1.
  Proof.
    intros Hv He. unfold letloc_entry in He. shapes Hv; simpl in He; try done.
    - by apply adequacy_Start in Hv as (_ & ? & -> & _).
    - by apply adequacy_Tags in Hv as (_ & ? & -> & _).
    - by apply adequacy_Field in Hv as (_ & ? & -> & _).
    - by apply adequacy_After in Hv as (_ & ? & -> & _).
  Qed.

  Lemma pass_C_keeps lab C k e : (∀ l le, letloc_entry lab = Some (l, le) → C !! l = None) →
    C !! k = Some e → pass_C lab C !! k = Some e.
  Proof.
    intros Hf Hk. unfold pass_C. destruct (letloc_entry lab) as [[l le]|] eqn:He; [|done].
    rewrite lookup_insert_ne; [done|]. intros Heq. subst. rewrite (Hf _ _ eq_refl) in Hk. done.
  Qed.

  (** The root's entries stand in the [C] of every judgment. *)
  Theorem cenv_mono p : ∀ t C0 C, TValid DD FD t → JC (tconcl t) = Some C0 → nodeC t p = Some C →
    ∀ k e, C0 !! k = Some e → C !! k = Some e.
  Proof.
    induction p as [|i p IH]; intros [lab ks] C0 C Hv H0 HC k e Hk.
    - rewrite nodeC_nil, H0 in HC. by injection HC as <-.
    - unfold nodeC, label_at in HC. simpl in HC. destruct (ks !! i) as [kk|] eqn:Hkk; [|done]. simpl in HC.
      destruct (cenv_child lab ks i kk C0 Hv H0 Hkk) as [Hc Hf].
      apply (IH kk (pass_C lab C0) C); [by eapply TValid_child|done|unfold nodeC, label_at; done|].
      by apply pass_C_keeps.
  Qed.

  (** An entry of a judgment's [C] is the root's, or the entry of a [letloc]
      binder at an address [a₀] enclosing the judgment in its continuation. *)
  Theorem cenv_decomp p : ∀ t C0 C, TValid DD FD t → JC (tconcl t) = Some C0 → nodeC t p = Some C →
    ∀ k e, C !! k = Some e →
    C0 !! k = Some e ∨ ∃ a0 r lab, p = a0 ++ 0 :: r ∧ label_at t a0 = Some lab ∧ letloc_entry lab = Some (k, e).
  Proof.
    induction p as [|i p IH]; intros [lab ks] C0 C Hv H0 HC k e Hk.
    - left. rewrite nodeC_nil, H0 in HC. by injection HC as ->.
    - unfold nodeC, label_at in HC. simpl in HC. destruct (ks !! i) as [kk|] eqn:Hkk; [|done]. simpl in HC.
      destruct (cenv_child lab ks i kk C0 Hv H0 Hkk) as [Hc Hf].
      destruct (IH kk (pass_C lab C0) C ltac:(by eapply TValid_child) Hc ltac:(unfold nodeC, label_at; done) k e Hk)
        as [Hp|(a0 & r & lab' & -> & Hl & He)].
      + unfold pass_C in Hp. destruct (letloc_entry lab) as [[l le]|] eqn:He; [|by left].
        apply lookup_insert_Some in Hp as [[<- <-]|[_ Hp]]; [|by left].
        right. pose proof (letloc_one_child lab ks _ _ Hv He) as Hlen.
        assert (i = 0) as -> by (apply lookup_lt_Some in Hkk; lia).
        exists [], p, lab. split_and!; [done|unfold label_at; done|done].
      + right. exists (i :: a0), r, lab'. split_and!; [done| |done]. unfold label_at in *. simpl. by rewrite Hkk.
  Qed.

  (** lem:cenv: exactly the root's entries and the enclosing binders'. *)
  Theorem lem_cenv t p C0 C :
    TValid DD FD t → JC (tconcl t) = Some C0 → nodeC t p = Some C →
    ∀ k e, C !! k = Some e ↔
      C0 !! k = Some e ∨ ∃ a0 r lab, p = a0 ++ 0 :: r ∧ label_at t a0 = Some lab ∧ letloc_entry lab = Some (k, e).
  Proof.
    intros Hv H0 HC k e. split; [by apply (cenv_decomp p t C0 C)|].
    intros [Hk|(a0 & r & lab & -> & Hl & He)]; [by apply (cenv_mono p t C0 C)|].
    unfold label_at in Hl. destruct (subtree_at t a0) as [s|] eqn:Hs; [|done]. injection Hl as Hl.
    pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab0 ks]. simpl in Hl. subst lab0.
    assert (HCs : ∃ Cs, JC (lconcl lab) = Some Cs).
    { unfold letloc_entry in He. destruct (is_letloc_rule (lrule lab)); [|done].
      destruct (lconcl lab) as [[? [] ? ? ? ?]| | |]; try done. by eexists. }
    destruct HCs as (Cs & HCs). destruct (lookup_lt_is_Some_2 ks 0) as [k0 Hk0].
    { rewrite (letloc_one_child lab ks _ _ Hvs He). lia. }
    destruct (cenv_child lab ks 0 k0 Cs Hvs HCs Hk0) as [Hc0 _].
    assert (HCr : nodeC k0 r = Some C).
    { rewrite <-HC. unfold nodeC, label_at. rewrite subtree_at_app, Hs. simpl. by rewrite Hk0. }
    apply (cenv_mono r k0 (pass_C lab Cs) C ltac:(by eapply TValid_child) Hc0 HCr).
    unfold pass_C. rewrite He. apply lookup_insert.
  Qed.

  (** lem:pinned read through lem:cenv: an atom occurring in the root's [C],
      in a key or in a value, is bound by no [letloc] of the derivation. *)
  Theorem letloc_not_rootC t C0 a0 l le :
    TValid DD FD t → JC (tconcl t) = Some C0 → LetlocAt t a0 l le → NAtom (loc_atom l) ∉ cenv_names C0.
  Proof.
    intros Hv H0 Hl Hin. destruct (LetlocAt_entry t a0 l le Hl) as (lab & Hla & He).
    unfold label_at in Hla. destruct (subtree_at t a0) as [s|] eqn:Hs; [|done]. injection Hla as Hla.
    pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab0 ks]. simpl in Hla. subst lab0.
    destruct (letloc_entry_fresh lab ks l le Hvs He) as (Θ & G & Ω & τ & Ω' & Hj & (_ & _ & Hf & _)).
    apply Hf. apply elem_of_cenv_names in Hin as (k & e & Hk & Hn). apply elem_of_cenv_names. exists k, e.
    split; [|done]. apply (cenv_mono a0 t C0 (tc_C G) Hv H0); [|done].
    unfold nodeC, label_at. rewrite Hs. simpl. by apply (JC_JStat _ Θ G Ω τ Ω').
  Qed.

  (** An entry of any judgment's [C] at a key on an atom occurring in the
      root's [C] is the root's own. *)
  Corollary root_entry t C0 p C k e :
    TValid DD FD t → JC (tconcl t) = Some C0 → nodeC t p = Some C → C !! k = Some e →
    NAtom (loc_atom k) ∈ cenv_names C0 → C0 !! k = Some e.
  Proof.
    intros Hv H0 HC Hk Hat. destruct (cenv_decomp p t C0 C Hv H0 HC k e Hk) as [?|(a0 & r & lab & -> & Hl & He)]; [done|].
    exfalso. exact (letloc_not_rootC t C0 a0 k e Hv H0 (entry_LetlocAt t a0 lab k e Hl He) Hat).
  Qed.
End derivation.

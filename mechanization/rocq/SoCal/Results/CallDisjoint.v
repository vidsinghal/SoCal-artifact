(** * lem:claim-site and lem:call-disjoint

    - lem:claim-site ([lem_claim_site]): a location leaving [U] at a
      T-DataConstructor is exactly one of a factored field (on the
      destination's atom, at [ρ'.(K, j)], [1 ≤ j ≤ m]) or a self-recursive
      chain location (at [ρ'], one of the rule's [L'_t], a key of the rule's
      own [C]); the field-link locations [L_j^{ρ'}] stand at [ρ'], are
      neither, are pending and leave [N]; the destination is pending.
      [⊢data] is not used ([lem_claim_site_src] keeps it).
    - lem:call-disjoint ([call_disjoint_core], [lem_call_disjoint]): in a
      valid, clause-complete expression or clause derivation whose output
      [U] stands wholly at the empty path, no T-App instance's input [U]
      holds a proper member of that call's output family. [⊢data] is not
      used ([lem_call_disjoint_src] keeps it).

    The proof follows the source's: the first consumer of a member
    [L'^{ρ.π'}] after the call on a branch through the call
    (cor:claim-removal-reader-first), the output family kept out of [N] up
    to it (lem:nonreintro, the member's atom occurring in [U] all the way),
    then the consumer's two shapes. A factored field puts its destination,
    a member of the family, in [N]. A chain location is a key of the
    consumer's [C], which lem:cenv traces to the root's [C] — down the
    chain's [after] entries to its [advanceTags] entry, by exact-key lookup,
    each predecessor's atom occurring in the root's [C] — or to an enclosing
    [letloc], which its freshness excludes. No acyclicity of [C], global
    binder uniqueness, store well-formedness or preservation is used. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Syntax Names Envs Results.Envs Traversal Deriv
  Results.Deriv Chains Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Flow
  Results.Flow Results.Nursery Results.Weaken Results.ClaimFlow Results.CEnv.

(** ** lem:claim-site *)

(** A bounded index search is decidable. *)
#[local] Instance bounded_ex_dec (P : nat → Prop) `{∀ n, Decision (P n)} (m : nat) :
  Decision (∃ jj, 1 ≤ jj ∧ jj ≤ m ∧ P jj).
Proof.
  destruct (decide (Exists P (seq 1 m))) as [HE|HE]; [left|right].
  - apply Exists_exists in HE as (jj & Hjj & HP). apply elem_of_seq in Hjj. exists jj. split_and!; [lia|lia|done].
  - intros (jj & H1 & H2 & HP). apply HE, Exists_exists. exists jj. split; [|done]. apply elem_of_seq. lia.
Defined.

#[local] Instance list_ex_dec {A} (P : A → Prop) `{∀ a, Decision (P a)} (l : list A) :
  Decision (∃ a, a ∈ l ∧ P a).
Proof.
  destruct (decide (Exists P l)) as [HE|HE]; [left|right].
  - by apply Exists_exists in HE.
  - intros Hx. apply HE, Exists_exists. done.
Defined.

Section site.
  Context (DD : Decls).

  (** The rule's facts, by its own components. [m] factored fields, [p]
      chain locations. *)
  Theorem lem_claim_site τs Ls Ls' Θ Γ Σ C A N U K l args t A' N' U' x :
    Rule_Data DD τs Ls Ls' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U')) →
    x ∈ U → x ∉ U' →
    let ρ := loc_pos l in let L := loc_atom l in let m := num_factored τs (lty_ty t) in
    (* exactly one of the two *)
    (((∃ jj, 1 ≤ jj ∧ jj ≤ m ∧ x = MkLoc L (pos_extend ρ [MkKey K jj])) ∧
       ¬ ∃ tt a, Ls' !! tt = Some a ∧ x = MkLoc a ρ) ∨
     ((∃ tt a, Ls' !! tt = Some a ∧ x = MkLoc a ρ ∧ is_Some (C !! x)) ∧
       ¬ ∃ jj, 1 ≤ jj ∧ jj ≤ m ∧ x = MkLoc L (pos_extend ρ [MkKey K jj]))) ∧
    (* the field links *)
    (∀ jj a, 1 ≤ jj → jj ≤ m → Ls !! (jj - 1) = Some a →
       (¬ ∃ jj', 1 ≤ jj' ∧ jj' ≤ m ∧ MkLoc a ρ = MkLoc L (pos_extend ρ [MkKey K jj'])) ∧
       (¬ ∃ tt a', Ls' !! tt = Some a' ∧ MkLoc a ρ = MkLoc a' ρ) ∧
       MkLoc a ρ ∈ N ∧ MkLoc a ρ ∉ N') ∧
    l ∈ N.
  Proof.
    intros Hr Hx Hx' ρ L m. simpl in Hr.
    destruct Hr as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14 & D15 & D16 & D17
      & D18 & D19 & D20).
    fold ρ L m in D5, D6, D7, D8, D9, D12, D15, D16, D17, D19, D20.
    assert (Hne : ∀ jj, pos_extend ρ [MkKey K jj] ≠ ρ).
    { intros jj Heq. apply (f_equal (λ q, length (pos_path q))) in Heq. unfold pos_extend in Heq. simpl in Heq.
      rewrite length_app in Heq. simpl in Heq. lia. }
    (* the chain locations are keys of [C], not in [advanceField] form *)
    assert (Hchain : ∀ tt a, Ls' !! tt = Some a →
      ∃ e, C !! MkLoc a ρ = Some e ∧ ∀ l0 K0 j0 t0, e ≠ LAdvField l0 K0 j0 t0).
    { intros tt a Ha. pose proof (lookup_lt_Some _ _ _ Ha) as Hlt. destruct tt as [|tt].
      - destruct (D8 ltac:(lia)) as (a0 & am & Ha0 & _ & HC). rewrite Ha in Ha0. injection Ha0 as <-.
        eexists. split; [exact HC|done].
      - destruct (D9 (S tt) ltac:(lia) ltac:(lia)) as (ak & ak1 & Hak & _ & HC). rewrite Ha in Hak. injection Hak as <-.
        eexists. split; [exact HC|done]. }
    split_and!.
    - destruct (decide (∃ jj, 1 ≤ jj ∧ jj ≤ m ∧ x = MkLoc L (pos_extend ρ [MkKey K jj]))) as [Hf|Hf].
      + left. split; [done|]. intros (tt & a & Ha & ->). destruct Hf as (jj & _ & _ & Heq). injection Heq as _ Hp.
        by apply (Hne jj).
      + right. split; [|done].
        assert (Hc : ∃ a, a ∈ Ls' ∧ x = MkLoc a ρ).
        { destruct (decide (∃ a, a ∈ Ls' ∧ x = MkLoc a ρ)) as [?|Hc]; [done|]. exfalso. apply Hx'.
          apply D20. left. split_and!; [done| |].
          - intros jj H1 H2 Heq. apply Hf. by exists jj.
          - intros a Ha Heq. apply Hc. by exists a. }
        destruct Hc as (a & Ha & ->). apply elem_of_list_lookup_1 in Ha as [tt Ha].
        destruct (Hchain tt a Ha) as (e & He & _). exists tt, a. split_and!; [done|done|by eexists].
    - intros jj a H1 H2 Ha. split_and!.
      + intros (jj' & _ & _ & Heq). injection Heq as _ Hp. by apply (Hne jj').
      + intros (tt & a' & Ha' & Heq). injection Heq as <-.
        destruct (D7 jj H1 H2) as (aj & aj1 & τj & Haj & _ & _ & HC). simpl in Haj.
        destruct jj as [|jj]; [lia|]. simpl in Haj. replace (S jj - 1) with jj in Ha by lia. rewrite Ha in Haj. injection Haj as <-.
        destruct (Hchain tt a Ha') as (e & He & Hnf). rewrite HC in He. injection He as <-. by eapply Hnf.
      + by apply (D12 jj a).
      + intros Hin. apply D19 in Hin as (_ & _ & Hnot & _). apply (Hnot a); [by eapply elem_of_list_lookup_2|done].
    - done.
  Qed.

  (** At the source's hypotheses ([⊢data] unused). *)
  Corollary lem_claim_site_src τs Ls Ls' Θ Γ Σ C A N U K l args t A' N' U' x :
    WfDecl DD →
    Rule_Data DD τs Ls Ls' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U')) →
    x ∈ U → x ∉ U' →
    let ρ := loc_pos l in let L := loc_atom l in let m := num_factored τs (lty_ty t) in
    (((∃ jj, 1 ≤ jj ∧ jj ≤ m ∧ x = MkLoc L (pos_extend ρ [MkKey K jj])) ∧
       ¬ ∃ tt a, Ls' !! tt = Some a ∧ x = MkLoc a ρ) ∨
     ((∃ tt a, Ls' !! tt = Some a ∧ x = MkLoc a ρ ∧ is_Some (C !! x)) ∧
       ¬ ∃ jj, 1 ≤ jj ∧ jj ≤ m ∧ x = MkLoc L (pos_extend ρ [MkKey K jj]))) ∧
    (∀ jj a, 1 ≤ jj → jj ≤ m → Ls !! (jj - 1) = Some a →
       (¬ ∃ jj', 1 ≤ jj' ∧ jj' ≤ m ∧ MkLoc a ρ = MkLoc L (pos_extend ρ [MkKey K jj'])) ∧
       (¬ ∃ tt a', Ls' !! tt = Some a' ∧ MkLoc a ρ = MkLoc a' ρ) ∧
       MkLoc a ρ ∈ N ∧ MkLoc a ρ ∉ N') ∧
    l ∈ N.
  Proof. intros _. apply lem_claim_site. Qed.
End site.

(** ** Small facts *)

(** The first step at which a decidable property starts to hold along a
    path. *)
Lemma rtc_first_entry {A} (R : A → A → Prop) (P : A → Prop) `{∀ a, Decision (P a)} u v :
  rtc R u v → ¬ P u → P v → ∃ b1 b2, rtc R u b1 ∧ R b1 b2 ∧ ¬ P b1 ∧ P b2 ∧ rtc R b2 v.
Proof.
  induction 1 as [x|x y z Hxy Hyz IH]; intros Hu Hv; [done|].
  destruct (decide (P y)) as [Hy|Hy].
  - exists x, y. split_and!; [constructor|done|done|done|done].
  - destruct (IH Hy Hv) as (b1 & b2 & H1 & H2 & H3 & H4 & H5). exists b1, b2. split_and!; [by eapply rtc_l|done..].
Qed.

Section facts.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A node whose subject is no value is no value premise: it has
      boundaries. *)
  Lemma HasBnd_nonval t p lab j :
    TValid DD FD t → label_at t p = Some lab → lconcl lab = JExp j → (∀ v, ej_e j ≠ EVal v) → HasBnd t p.
  Proof.
    intros Hv Hl Hj Hnv. split; [exists lab; split; [done|by rewrite Hj]|].
    destruct p as [|i q _] using rev_ind; [done|].
    rewrite role_at_snoc. unfold label_at in Hl |- *. rewrite subtree_at_snoc in Hl.
    destruct (subtree_at t q) as [s|] eqn:Hs; [|done]. simpl in Hl |- *.
    destruct (rkids s !! i) as [k|] eqn:Hk; [|done]. simpl in Hl. injection Hl as Hl.
    intros [= Hrole]. destruct s as [labq ks]. simpl in Hk.
    destruct (TValid_value_premise (DD := DD) (FD := FD) labq ks i k (TValid_subtree _ _ _ Hv Hs) Hk Hrole)
      as (Θ & G & Ω & v & t' & Ω' & Hc & _).
    unfold tconcl in Hc. rewrite Hl, Hj in Hc. injection Hc as Hc. apply (Hnv v). by rewrite Hc.
  Qed.

  (** A path between two boundaries of a subtree stays in the subtree. *)
  Lemma rtc_stays t a0 u v w :
    is_Some (subtree_at t a0) → rtc (Gen t) u v → rtc (Gen t) v w →
    a0 `prefix_of` b_addr u → a0 `prefix_of` b_addr w → a0 `prefix_of` b_addr v.
  Proof.
    intros Hs Huv Hvw Hu Hw. destruct (decide (a0 `prefix_of` b_addr v)) as [?|Hv]; [done|]. exfalso.
    destruct (rtc_exit t a0 u v Huv Hu Hv) as (b & _ & Hob & Hbv).
    destruct (rtc_enter t a0 v w Hvw Hv Hw) as (b' & Hvb' & Hb'i & _).
    assert (Hoi : rtc (Gen t) (MkBnd a0 SOut) (MkBnd a0 SIn)).
    { eapply rtc_l; [exact Hob|]. eapply rtc_transitive; [exact Hbv|]. eapply rtc_transitive; [exact Hvb'|].
      by apply rtc_once. }
    apply rtc_rank in Hoi. pose proof (rank_in_lt_out t a0 Hs). lia.
  Qed.
End facts.

(** ** Down a constructor's self-recursive chain *)

Section chain.
  Context {DD : Decls} {FD : list FunDecl}.

  (** If the entry at the chain location [L'_t] stands in the root's [C],
      so does every entry below it, down to [L'_0]'s [advanceTags]: each
      [after] entry names its predecessor, whose atom then occurs in the
      root's [C], and an entry at a key on such an atom is the root's
      (lem:cenv). Exact-key lookup throughout. *)
  Lemma chain_down t C0 c Cc (ρ : Pos) (L : Atom) (Ls Ls' : list Atom) m p0 τ K tt a e :
    TValid DD FD t → JC (tconcl t) = Some C0 → nodeC t c = Some Cc →
    length Ls' = p0 →
    (p0 > 0 → ∃ a0 am, Ls' !! 0 = Some a0 ∧ (L :: Ls) !! m = Some am ∧
       Cc !! MkLoc a0 ρ = Some (LAdvTags (MkLoc am ρ) K)) →
    (∀ k, 1 ≤ k → k ≤ p0 - 1 → ∃ ak ak1, Ls' !! k = Some ak ∧ Ls' !! (k - 1) = Some ak1 ∧
       Cc !! MkLoc ak ρ = Some (LAfter (MkLTy τ (MkLoc ak1 ρ)))) →
    Ls' !! tt = Some a → Cc !! MkLoc a ρ = Some e → C0 !! MkLoc a ρ = Some e →
    ∃ a0 am, Ls' !! 0 = Some a0 ∧ (L :: Ls) !! m = Some am ∧ C0 !! MkLoc a0 ρ = Some (LAdvTags (MkLoc am ρ) K).
  Proof.
    intros Hv H0 HC Hlen D8 D9 Ha HCa H0a. pose proof (lookup_lt_Some _ _ _ Ha) as Htt.
    assert (Hexists : ∀ k ak, Ls' !! k = Some ak → ∃ ek, Cc !! MkLoc ak ρ = Some ek).
    { intros k ak Hk. pose proof (lookup_lt_Some _ _ _ Hk). destruct k as [|k].
      - destruct (D8 ltac:(lia)) as (a0 & am & Ha0 & _ & HCa0). rewrite Hk in Ha0. injection Ha0 as <-. by eexists.
      - destruct (D9 (S k) ltac:(lia) ltac:(lia)) as (ak' & ak1 & Hak & _ & HCak). rewrite Hk in Hak.
        injection Hak as <-. by eexists. }
    assert (Hq : ∀ n k, k + n = tt → ∀ ak, Ls' !! k = Some ak → C0 !! MkLoc ak ρ = Cc !! MkLoc ak ρ).
    { induction n as [|n IH]; intros k Hkn ak Hk.
      - rewrite Nat.add_0_r in Hkn. subst k. rewrite Ha in Hk. injection Hk as <-. by rewrite H0a, HCa.
      - destruct (D9 (S k) ltac:(lia) ltac:(lia)) as (a1 & ak1 & Ha1 & Hak1 & HCa1).
        replace (S k - 1) with k in Hak1 by lia. rewrite Hk in Hak1. injection Hak1 as <-.
        pose proof (IH (S k) ltac:(lia) a1 Ha1) as Heq. rewrite HCa1 in Heq.
        destruct (Hexists k ak Hk) as (ek & Hek). rewrite Hek.
        apply (root_entry t C0 c Cc _ ek Hv H0 HC Hek). apply elem_of_cenv_names.
        exists (MkLoc a1 ρ), (LAfter (MkLTy τ (MkLoc ak ρ))). split; [done|right]. simpl. unfold lty_names, loc_names.
        by left. }
    destruct (D8 ltac:(lia)) as (a0 & am & Ha0 & Ham & HCa0). exists a0, am. split_and!; [done|done|].
    rewrite (Hq tt 0 ltac:(lia) a0 Ha0). done.
  Qed.
End chain.

(** ** lem:call-disjoint *)

Section disjoint.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma JC_of_ExpClause J : ExpClause J → ∃ C, JC J = Some C.
  Proof. destruct J as [[? [] ? ? ? ?]|[? ? [] ? ? ? ?]| |]; simpl; try done; intros _; by eexists. Qed.

  Lemma nodeC_of_nodeJ t p Θ G Ω τ Ω' : nodeJ t p = Some (Θ, G, Ω, τ, Ω') → nodeC t p = Some (tc_C G).
  Proof.
    unfold nodeJ, nodeC. destruct (label_at t p) as [lab|]; simpl; [|done]. apply JC_JStat.
  Qed.

  (** A T-DataConstructor node's judgment. *)
  Lemma data_label lab ks τs1 Ls1 Ls1' :
    TValid DD FD (RNode lab ks) → lrule lab = RData τs1 Ls1 Ls1' →
    ∃ Θ G Ω K l args t Ω', lab = MkTLabel (RData τs1 Ls1 Ls1') (JExp (MkEJ Θ G Ω (EData K l args) t Ω')).
  Proof.
    intros Hv Hr. shapes Hv; simpl in Hr; try discriminate. injection Hr as -> -> ->. by do 8 eexists.
  Qed.

  Theorem call_disjoint_core t p lab Θ Γ Σ C A N U fJ locsJ argsJ τl A' N' U' :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) →
    (∀ y, y ∈ BU t (MkBnd [] SOut) → pos_path (loc_pos y) = []) →
    label_at t p = Some lab → (∃ tsJ xsJ efJ, lrule lab = RApp tsJ xsJ efJ) →
    lconcl lab = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp fJ locsJ argsJ) τl (MkAlCtx A' N' U')) →
    ∀ π', PathOf DD (lty_ty τl) π' → π' ≠ [] →
      MkLoc (loc_atom (lty_loc τl)) (pos_extend (loc_pos (lty_loc τl)) π') ∉ U.
  Proof.
    intros Hv Hcc HE Hout Hl (tsJ & xsJ & efJ & Hr) Hc π' Hπ' Hne HxU.
    set (lo := lty_loc τl) in *. set (τ := lty_ty τl) in *.
    set (x := MkLoc (loc_atom lo) (pos_extend (loc_pos lo) π')) in *.
    (* the call node *)
    pose proof Hl as Hl'. unfold label_at in Hl'. destruct (subtree_at t p) as [s|] eqn:Hs; [|done].
    injection Hl' as Hl'. pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab0 ks].
    simpl in Hl'. subst lab0. destruct lab as [r J]. simpl in Hr, Hc. subst r J.
    apply adequacy_App in Hvs as (HR & _). simpl in HR.
    destruct HR as (_ & _ & _ & _ & _ & _ & _ & _ & R9 & _ & _ & R12 & _ & R14 & R15).
    fold lo τ in R9, R12, R14, R15.
    assert (Hb : HasBnd t p) by (eapply HasBnd_nonval; [exact Hv|exact Hl|reflexivity|done]).
    assert (HJ : JStat (tconcl (RNode (MkTLabel (RApp tsJ xsJ efJ)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp fJ locsJ argsJ) τl (MkAlCtx A' N' U')))) ks)) =
      Some (Θ, MkTyCtx Γ Σ C, MkAlCtx A N U, τl, MkAlCtx A' N' U')) by reflexivity.
    (* a branch through Out(J) *)
    destruct (proj1 (comparable_iff_branch t (MkBnd p SOut) (MkBnd p SOut)) (Comparable_refl t (MkBnd p SOut) Hb))
      as (S & HS & HpS & _). pose proof HS as [[HSin HScmp] _].
    assert (Hxo : x ∈ BU t (MkBnd p SOut)).
    { rewrite (BU_at t p _ SOut _ _ _ _ _ Hs HJ). simpl. rewrite R15. set_solver. }
    assert (Hxr : x ∉ BU t (MkBnd [] SOut)).
    { intros Hin. apply Hout in Hin. subst x. simpl in Hin. apply app_eq_nil in Hin as [_ ?]. done. }
    assert (Hreg : is_Some (judg_theta (tconcl t) !! pos_region (loc_pos x)) ∨ pos_path (loc_pos x) ≠ []).
    { right. subst x. simpl. intros Hn. apply app_eq_nil in Hn as [_ ?]. done. }
    destruct (cor_claim_removal_reader_first (DD := DD) (FD := FD) t S (MkBnd p SOut) x Hv Hcc HE HS HpS Hxo Hxr Hreg)
      as (c & (Hcons & HciS & HcoS) & Hpc & _ & Hcont).
    (* the output family stays out of [N] up to the consumer (lem:nonreintro) *)
    assert (Hint : ∀ π'', PathOf DD τ π'' → ∀ d, d ∈ S → Flow t (MkBnd p SOut) d → Flow t d (MkBnd c SIn) →
      MkLoc (loc_atom lo) (pos_extend (loc_pos lo) π'') ∉ BN t d).
    { intros π'' Hπ'' d Hd H1 H2. apply (nonreintro_core (DD := DD) (FD := FD) t S (MkBnd p SOut) (MkBnd c SIn));
        [done|done|done| |intros d' Hd' H1' H2'; exact (BU_occ t d' x (Hcont d' Hd' H1' H2'))|done|done|done].
      rewrite (BN_at t p _ SOut _ _ _ _ _ Hs HJ). simpl. intros Hin. apply R14 in Hin as [_ Hn]. apply Hn.
      by exists π''. }
    assert (Hpio : Flow t (MkBnd p SIn) (MkBnd p SOut)).
    { apply Flow_of_Gen. eapply (G_step t p NAppR); [|by right; right; right|done].
      unfold rname_at. by rewrite Hl. }
    assert (HJin : Flow t (MkBnd p SIn) (MkBnd c SIn)) by (by eapply Flow_trans).
    (* the consumer *)
    destruct Hcons as ((sc & τsc & Lsc & Lsc' & Hsc & Hrc) & Hxin & Hxout).
    pose proof (TValid_subtree _ _ _ Hv Hsc) as Hvc. destruct sc as [labc ksc]. simpl in Hrc.
    destruct (data_label labc ksc τsc Lsc Lsc' Hvc Hrc) as (Θ0 & [Γc Σc Cc] & [Ac Nc Uc] & K & lC & args & τC
      & [Ac' Nc' Uc'] & ->).
    rename τsc into τs, Lsc into Ls, Lsc' into Ls'.
    pose proof Hvc as Hvc'. apply adequacy_Data in Hvc' as (Hrd & _).
    assert (HJc : JStat (tconcl (RNode (MkTLabel (RData τs Ls Ls')
      (JExp (MkEJ Θ0 (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) (EData K lC args) τC (MkAlCtx Ac' Nc' Uc')))) ksc)) =
      Some (Θ0, MkTyCtx Γc Σc Cc, MkAlCtx Ac Nc Uc, τC, MkAlCtx Ac' Nc' Uc')) by reflexivity.
    rewrite (BU_at t c _ SIn _ _ _ _ _ Hsc HJc) in Hxin. rewrite (BU_at t c _ SOut _ _ _ _ _ Hsc HJc) in Hxout.
    simpl in Hxin, Hxout.
    assert (HNc : BN t (MkBnd c SIn) = Nc) by (by rewrite (BN_at t c _ SIn _ _ _ _ _ Hsc HJc)).
    assert (HciS' := HciS).
    destruct (lem_claim_site DD τs Ls Ls' Θ0 Γc Σc Cc Ac Nc Uc K lC args τC Ac' Nc' Uc' x Hrd Hxin Hxout)
      as (Hsite & _ & HlN).
    pose proof Hrd as Hrd'. simpl in Hrd'.
    destruct Hrd' as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14 & D15 & D16 & D17
      & D18 & D19 & D20).
    destruct Hsite as [((jj & Hj1 & Hj2 & Hxeq) & _)|((tt & a & Hta & Hxeq & HCx) & _)].
    - (* a factored field: its destination is a member of the family, pending at the consumer *)
      subst x. injection Hxeq as Hat Hreg' Hpath.
      destruct π' as [|κ π'' _] using rev_ind; [done|].
      rewrite app_assoc in Hpath. apply app_inj_tail in Hpath as [Hpath _].
      assert (Hπ'' : PathOf DD τ π'') by (destruct (PathOf_app_inv _ _ _ Hπ') as (τ0 & H0 & _); by eapply TypeAt_PathOf).
      apply (Hint π'' Hπ'' (MkBnd c SIn) HciS Hpc (Flow_refl _ _ (HSin _ HciS))). rewrite HNc.
      replace (MkLoc (loc_atom lo) (pos_extend (loc_pos lo) π'')) with lC; [done|].
      destruct lC as [aC [rC pC]]. simpl in *. unfold pos_extend. rewrite Hreg', Hpath. by rewrite Hat.
    - (* a self-recursive chain location: a key of the consumer's [C] *)
      destruct (JC_of_ExpClause _ HE) as (C0 & H0).
      assert (HnC : nodeC t c = Some Cc) by (unfold nodeC, label_at; by rewrite Hsc).
      destruct HCx as (e & He).
      subst x. injection Hxeq as Hat Hpos.
      (* where the entry comes from (lem:cenv) *)
      destruct (cenv_decomp (DD := DD) (FD := FD) c t C0 Cc Hv H0 HnC _ e He) as [Hroot|(a0 & r & labB & Hca0 & HlB & HeB)].
      + (* the root's: walk down the chain *)
        destruct (chain_down (DD := DD) (FD := FD) t C0 c Cc (loc_pos lC) (loc_atom lC) Ls Ls'
          (num_factored τs (lty_ty τC)) (length args - num_factored τs (lty_ty τC)) (lty_ty τC) K tt a e Hv H0 HnC
          D6 D8 D9 Hta) as (a0 & am & Ha0 & Ham & HC0).
        { by rewrite <-Hat, <-Hpos. }
        { by rewrite <-Hat, <-Hpos. }
        assert (Hamat : NAtom am ∈ cenv_names C0).
        { apply elem_of_cenv_names. exists (MkLoc a0 (loc_pos lC)), (LAdvTags (MkLoc am (loc_pos lC)) K).
          split; [done|right]. simpl. by left. }
        assert (Hno : ∀ p' l' le', LetlocAt t p' l' le' → loc_atom l' ≠ loc_atom (MkLoc am (loc_pos lC))).
        { intros p' l' le' Hl'' Heq. simpl in Heq. apply (letloc_not_rootC (DD := DD) (FD := FD) t C0 p' l' le' Hv H0 Hl'').
          by rewrite Heq. }
        assert (Hy : MkLoc am (loc_pos lC) ∈ Nc).
        { destruct (num_factored τs (lty_ty τC)) as [|m'] eqn:Hm.
          - simpl in Ham. injection Ham as <-. destruct lC as [? ?]. exact D10.
          - simpl in Ham. apply (D12 (Datatypes.S m') am); [lia|lia|]. by replace (Datatypes.S m' - 1) with m' by lia. }
        assert (HyJ : MkLoc am (loc_pos lC) ∈ N).
        { pose proof (pending_back (DD := DD) (FD := FD) t (MkBnd p SIn) (MkBnd c SIn) _ Hv HJin
            ltac:(by rewrite HNc) Hno) as Hb'.
          by rewrite (BN_at t p _ SIn _ _ _ _ _ Hs HJ) in Hb'. }
        rewrite <-Hpos in HyJ. destruct (R12 π' Hπ' Hne) as (_ & _ & Hothers).
        pose proof (Hothers am HyJ) as Ham'.
        apply (Hint π' Hπ' (MkBnd c SIn) HciS Hpc (Flow_refl _ _ (HSin _ HciS))). rewrite HNc.
        rewrite <-Ham', Hpos. done.
      + (* an enclosing binder's: its freshness excludes it *)
        assert (HLB : LetlocAt t a0 (MkLoc (loc_atom lo) (pos_extend (loc_pos lo) π')) e)
          by (exact (entry_LetlocAt t a0 labB _ e HlB HeB)).
        pose proof HlB as HlB0. unfold label_at in HlB0.
        destruct (subtree_at t a0) as [sB|] eqn:HsB; [|done]. injection HlB0 as HlB0.
        pose proof (TValid_subtree _ _ _ Hv HsB) as HvB. destruct sB as [labB0 ksB]. simpl in HlB0. subst labB0.
        destruct (letloc_entry_fresh labB ksB _ e HvB HeB) as (ΘB & GB & ΩB & τB & ΩB' & HjB & HfB).
        simpl in HfB. destruct HfB as (_ & _ & _ & _ & HfN & HfU).
        assert (HbB : HasBnd t a0).
        { destruct HLB as (labB' & eB & ΘB' & GB' & ΩB0 & τB' & ΩB0' & HlB' & _ & HcB).
          eapply HasBnd_nonval; [exact Hv|exact HlB'|exact HcB|done]. }
        assert (Hca : a0 `prefix_of` c) by (exists (0 :: r); done).
        destruct (decide (a0 `prefix_of` p)) as [Hin|Hnin].
        * (* the call inside the binder: [L_out^ρ] could not become pending there *)
          assert (Hlo0 : lo ∉ BN t (MkBnd a0 SIn)).
          { rewrite (BN_at t a0 _ SIn _ _ _ _ _ HsB HjB). simpl. by apply (fresh_loc_notin (loc_atom lo)). }
          assert (Hlo1 : lo ∈ BN t (MkBnd p SIn)) by (by rewrite (BN_at t p _ SIn _ _ _ _ _ Hs HJ)).
          destruct (sandwich_at (DD := DD) (FD := FD) t a0 (MkBnd p SIn) Hv Hcc HbB Hb Hin) as [(_ & _ & Hap) _].
          destruct (rtc_first_entry (Gen t) (λ b, lo ∈ BN t b) _ _ Hap Hlo0 Hlo1)
            as (b1 & b2 & Hab1 & Hg & Hn1 & Hn2 & Hb2p).
          destruct (Gen_N_step (DD := DD) (FD := FD) t b1 b2 lo Hv Hg Hn1 Hn2)
            as (p' & l' & le' & Θ' & G' & Ω' & τ' & Ω'' & -> & -> & HL' & Hj' & Hat' & Hf' & Hvd).
          assert (Hap' : a0 `prefix_of` p').
          { apply (rtc_stays t a0 (MkBnd a0 SIn) (MkBnd p' SIn) (MkBnd p SIn)); [by rewrite HsB|done| |done|done].
            by eapply rtc_l. }
          destruct (decide (p' = a0)) as [->|Hpne].
          -- (* the same binder: its bound position is strictly below [ρ] *)
             destruct (LetlocAt_entry t a0 l' le' HL') as (lab' & Hl'' & He').
             unfold label_at in Hl''. rewrite HsB in Hl''. injection Hl'' as <-. rewrite HeB in He'.
             injection He' as <- _. apply ValidDesc_prefix in Hvd as (_ & πc & Hpp). simpl in Hpp.
             apply (f_equal length) in Hpp. rewrite !length_app in Hpp. destruct π'; [done|simpl in Hpp; lia].
          -- (* a binder below it: its [C] holds the entry, on [L_out]'s atom *)
             destruct Hap' as [r' ->]. destruct r' as [|j r'']; [rewrite app_nil_r in Hpne; done|].
             assert (j = 0) as ->.
             { unfold nodeJ, label_at in Hj'. rewrite subtree_at_app, HsB in Hj'. simpl in Hj'.
               destruct (ksB !! j) as [kj|] eqn:Hkj; [|done].
               pose proof (letloc_one_child labB ksB _ e HvB HeB) as Hlen1. apply lookup_lt_Some in Hkj. lia. }
             pose proof (nodeC_of_nodeJ t _ _ _ _ _ _ Hj') as HnC'.
             assert (HCe : tc_C G' !! MkLoc (loc_atom lo) (pos_extend (loc_pos lo) π') = Some e).
             { apply (lem_cenv (DD := DD) (FD := FD) t (a0 ++ 0 :: r'') C0 (tc_C G') Hv H0 HnC'). right.
               exists a0, r'', labB. split_and!; [done|unfold label_at; by rewrite HsB|done]. }
             destruct Hf' as (_ & _ & Hfc & _). apply Hfc. rewrite <-Hat'. apply elem_of_cenv_names.
             eexists _, e. split; [exact HCe|left]. by left.
        * (* the call outside the binder: the binder's input lies on the branch, where [L'] is in [U] *)
          pose proof Hpc as (_ & _ & Hpc').
          destruct (rtc_enter t a0 (MkBnd p SOut) (MkBnd c SIn) Hpc' Hnin Hca) as (b & Hpb & Hba & Hac).
          assert (HaS : MkBnd a0 SIn ∈ S) by (exact (branch_in_mem t S a0 (MkBnd c SIn) Hv Hcc HS HbB HciS Hca)).
          assert (Hxa : MkLoc (loc_atom lo) (pos_extend (loc_pos lo) π') ∈ BU t (MkBnd a0 SIn)).
          { apply Hcont; [done|split_and!; [done|done|by eapply rtc_r]|split_and!; [done|by apply HSin|done]]. }
          rewrite (BU_at t a0 _ SIn _ _ _ _ _ HsB HjB) in Hxa. simpl in Hxa.
          exact (fresh_loc_notin (loc_atom lo) _ (MkLoc (loc_atom lo) (pos_extend (loc_pos lo) π')) HfU eq_refl Hxa).
  Qed.
End disjoint.

(** lem:call-disjoint's conclusion at a node: at a T-App instance with
    output location [L'_out^ρ] and result type [τ], no proper member
    [L'_out^{ρ.π'}] of the output family is in the node's input [U]. Other
    rules: no content. *)
Definition CallDisjoint (DD : Decls) (lab : TLabel) : Prop :=
  match lrule lab, lconcl lab with
  | RApp _ _ _, JExp (MkEJ _ _ (MkAlCtx _ _ U) (EApp _ _ _) τl _) =>
      ∀ π', PathOf DD (lty_ty τl) π' → π' ≠ [] →
        MkLoc (loc_atom (lty_loc τl)) (pos_extend (loc_pos (lty_loc τl)) π') ∉ U
  | _, _ => True
  end.

Section source.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma BU_root_out t Θ G Ω τ Ω' : JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') → BU t (MkBnd [] SOut) = ac_U Ω'.
  Proof. intros Hj. by rewrite (BU_at t [] t SOut Θ G Ω τ Ω' eq_refl Hj). Qed.

  (** lem:call-disjoint, without [⊢data]: in a valid, clause-complete
      derivation of an expression or clause judgment whose output [U] stands
      wholly at the empty path, at every T-App instance. *)
  Theorem lem_call_disjoint_core t Θ G Ω τ Ω' :
    TValid DD FD t → ClauseComplete t → JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') →
    (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
    ∀ p lab, label_at t p = Some lab → CallDisjoint DD lab.
  Proof.
    intros Hv Hcc Hj Hout p lab Hl. unfold CallDisjoint.
    destruct lab as [r J]. simpl. destruct r as [| |ts xs ef| | | | | | | | | | |]; try done.
    destruct J as [[Θn [Γn Σn Cn] [An Nn Un] e τl [An' Nn' Un']]| | |]; try done. destruct e; try done.
    assert (HE : ExpClause (tconcl t)) by (destruct (tconcl t); simpl in Hj; done).
    eapply (call_disjoint_core t p); [exact Hv|exact Hcc|exact HE| |exact Hl|by do 3 eexists|reflexivity].
    intros y Hy. rewrite (BU_root_out t Θ G Ω τ Ω' Hj) in Hy. by apply Hout.
  Qed.

  (** lem:call-disjoint at the source's hypotheses ([⊢data] unused). *)
  Corollary lem_call_disjoint t Θ G Ω τ Ω' :
    WfDecl DD → TValid DD FD t → ClauseComplete t → JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') →
    (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
    ∀ p lab, label_at t p = Some lab → CallDisjoint DD lab.
  Proof. intros _. apply lem_call_disjoint_core. Qed.
End source.

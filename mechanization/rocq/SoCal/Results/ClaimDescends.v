(** * Decreasing constructor-consumption sequence (lem:claim-descends)

    The Rocq counterpart of Lean's [lem_claim_descends], [chain_site_step]
    and [DescendsWith] ([Results/ClaimDescends.lean]), on an actual valid,
    clause-complete derivation [t] of an expression judgment and a given
    branch [S].

    Fixed throughout, at the root's own state: [Θ], the root input
    [(A, N, U)] and constraint environment [C], the location map [M] and the
    store [S]. Read of them (store well-formedness at the root input only,
    never at an interior judgment): swf:constraints ([CReal]),
    swf:nursery, swf:straddler; [A] of its sort and keying a location at
    [R.ε]; distinct key atoms; the root output's [U] at [ε]; scope
    discipline of the root subject.

    - [chain_step] (Lean [chain_site_step]): a constructor consuming a
      location on a free atom (lem:root-atom-unbound) at a self-recursive
      chain site has a free destination atom, its destination pending at
      the root input, and a strictly smaller root index. The entries its
      premises read, from the chain location down through the [after]
      chain, the [advanceTags] entry and the field chain to the
      destination, are each keyed by a free atom and so the root [C]'s
      ([free_key_root], lem:cenv); each names its predecessor, whose atom
      therefore occurs in the root [C] and is free ([rootC_free]). They are
      lem:chain-dense's shape at the root ([chain_dense_core]).
    - [claim_descends_sequence]: the sequence [L_{s,0} … L_{s,n}] at [R.π₀.κ]
      with the constructors' actual addresses [ks i] on [S]; each [K_{i+1}]
      the first consumer of [L_{s,i}] after [Out(K_i)] on [S]
      (cor:claim-removal-first), at the self-recursive chain site
      (lem:claim-site), with destination [L_{s,i+1}]; every [L_{s,i}^{R.π}]
      pending at the root input; root indices strictly decreasing (read at
      every resolution); and the terminal factored consumer [K_z] at [cz],
      the first consumer of [L_z = L_{s,n}] after [Out(K_n)], with
      destination [L_z^{R.π₀}] pending at the root input and the chain root
      of [A(R.π₀)] (swf:straddler). The construction is a strong induction
      on the natural-number root index of [M(L_{s,i})]; no terminal consumer
      and no sequence is assumed.

    The source's closing consequences, [A(R.π₀) ∈ N] (lem:live-prefix)
    and the projection equation (lem:field-projection), are drawn from the
    terminal witnesses in [Results.ClaimDescendsFull]'s
    [lem_claim_descends]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Names Results.Names Rename Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta
  Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Prepare Admission
  Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain Results.OutputAtoms Flow Results.Flow
  Results.Weaken Results.CEnv Results.Nursery Results.ClaimFlow Results.CallDisjoint Results.BinderScope
  Results.RootAtom Results.ChainDense.

(** ** The data of a constructor node *)

(** A T-DataConstructor node at [c], with its rule. *)
Definition DataNode (DD : Decls) (t : rtree TLabel) (c : NodeAddr) (τs : list Ty) (Ls Ls' : list Atom)
    (Θc : Theta) (Γc : TEnv) (Σc : LocSet) (Cc : CEnv) (Ac : AEnv) (Nc Uc : LocSet) (K : Con) (l : Loc)
    (args : list Val) (tc : LTy) (Ac' : AEnv) (Nc' Uc' : LocSet) : Prop :=
  label_at t c = Some (MkTLabel (RData τs Ls Ls')
    (JExp (MkEJ Θc (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) (EData K l args) tc (MkAlCtx Ac' Nc' Uc')))) ∧
  Rule_Data DD τs Ls Ls' (MkEJ Θc (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) (EData K l args) tc (MkAlCtx Ac' Nc' Uc')).

(** [x] is consumed at [c] as a self-recursive chain location; [d] is [c]'s destination. *)
Definition ChainConsumes (DD : Decls) (t : rtree TLabel) (c : NodeAddr) (x d : Loc) : Prop :=
  ∃ τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K args tc Ac' Nc' Uc' tt a,
    DataNode DD t c τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K d args tc Ac' Nc' Uc' ∧
    Ls' !! tt = Some a ∧ x = MkLoc a (loc_pos d).

(** [x] is consumed at [c] as the factored field [κ] of [c]'s destination [d]. *)
Definition FieldConsumes (DD : Decls) (t : rtree TLabel) (c : NodeAddr) (x d : Loc) (κ : Key) : Prop :=
  ∃ τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K args tc Ac' Nc' Uc' jj,
    DataNode DD t c τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K d args tc Ac' Nc' Uc' ∧
    κ = MkKey K jj ∧ 1 ≤ jj ∧ jj ≤ num_factored τs (lty_ty tc) ∧
    x = MkLoc (loc_atom d) (pos_extend (loc_pos d) [κ]).

Section descends.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ Ω'))
    (Hsc : ScopeDisc e).
  Context (St : Store) (M : MEnv).

  (** A consumer's node data. *)
  Lemma consumes_data c x :
    Consumes t c x →
    ∃ τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K l args tc Ac' Nc' Uc',
      DataNode DD t c τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K l args tc Ac' Nc' Uc' ∧ x ∈ Uc ∧ x ∉ Uc' ∧
      nodeC t c = Some Cc ∧ BN t (MkBnd c SIn) = Nc.
  Proof.
    intros ((s & τs & Ls & Ls' & Hs & Hrl) & HxIn & HxOut).
    pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab ks]. simpl in Hrl.
    destruct (data_label lab ks τs Ls Ls' Hvs Hrl) as (Θc & [Γc Σc Cc] & [Ac Nc Uc] & K & l & args & tc & [Ac' Nc' Uc'] & ->).
    rewrite (BU_at t c _ SIn _ _ _ _ _ Hs eq_refl) in HxIn. rewrite (BU_at t c _ SOut _ _ _ _ _ Hs eq_refl) in HxOut.
    simpl in HxIn, HxOut. apply adequacy_Data in Hvs as (Hrule & _).
    assert (Hl : label_at t c = Some (MkTLabel (RData τs Ls Ls')
      (JExp (MkEJ Θc (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) (EData K l args) tc (MkAlCtx Ac' Nc' Uc')))))
      by (unfold label_at; by rewrite Hs).
    do 17 eexists. split_and!; [split; [exact Hl|exact Hrule]|done|done|by rewrite (nodeC_label _ _ _ Hl)|].
    by rewrite (BN_at t c _ SIn _ _ _ _ _ Hs eq_refl).
  Qed.

  (** An entry keyed by a free atom is the root [C]'s. *)
  Lemma free_key_root c Cc k le : nodeC t c = Some Cc → Cc !! k = Some le → FreeAtom t (loc_atom k) → tc_C G !! k = Some le.
  Proof.
    intros HC Hk Hf. destruct (proj1 (lem_cenv t c (tc_C G) Cc Hv (root_C t Θ G Ω e τ Ω' Hc) HC k le) Hk)
      as [Hr|(a0 & r & lab & _ & Hl & He)]; [done|].
    exfalso. exact (Hf a0 k le (entry_LetlocAt _ _ _ _ _ Hl He) eq_refl).
  Qed.

  (** The argument of a root entry has a free atom. *)
  Lemma source_free k le r : tc_C G !! k = Some le → le_source le = Some r → FreeAtom t (loc_atom r).
  Proof.
    intros Hk Hs. apply (rootC_free t Θ G Ω e τ Ω' Hv Hc). apply elem_of_cenv_names. exists k, le.
    split; [done|]. right. apply (le_source_loc_names le r Hs). by left.
  Qed.

  (** At a chain-consumption site: a free destination atom, the destination
      pending at the root input, a strictly smaller root index. *)
  Theorem chain_step c x d :
    MAtomsUnique M → CReal DD Θ St (tc_C G) M →
    ChainConsumes DD t c x d → BndIn t (MkBnd c SIn) → FreeAtom t (loc_atom x) →
    FreeAtom t (loc_atom d) ∧ d ∈ ac_N Ω ∧
    ∀ cx cd, MRes DD Θ M x cx → MRes DD Θ M d cd → cur_idx cd < cur_idx cx.
  Proof.
    intros Hu Hcr (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & tt & a &
      [Hl Hrule] & Htt & ->) HbIn Hfx.
    assert (HC : nodeC t c = Some Cc) by (by rewrite (nodeC_label _ _ _ Hl)).
    simpl in Hrule. set (ρ := loc_pos d) in *. set (L := loc_atom d) in *. set (m := num_factored τs (lty_ty tc)) in *.
    destruct Hrule as (_ & _ & _ & _ & HLs & HLs' & Hfc & Htg & Haf & HdN & _).
    set (p := length args - m) in *.
    assert (Htp : tt < p) by (rewrite <-HLs'; by eapply lookup_lt_Some).
    set (ls := λ j, default L ((L :: Ls) !! j)). set (ls' := λ k, default a (Ls' !! k)).
    assert (Hls' : ∀ k, k ≤ tt → Ls' !! k = Some (ls' k)).
    { intros k Hk. unfold ls'. destruct (lookup_lt_is_Some_2 Ls' k) as [b Hb]; [lia|]. by rewrite Hb. }
    assert (Hls : ∀ j, j ≤ m → (L :: Ls) !! j = Some (ls j)).
    { intros j Hj. unfold ls. destruct (lookup_lt_is_Some_2 (L :: Ls) j) as [b Hb]; [simpl; lia|]. by rewrite Hb. }
    (* the [after] chain: every link's atom free, every entry the root's *)
    assert (Faft : ∀ j, j ≤ tt → FreeAtom t (ls' (tt - j))).
    { intros j. induction j as [|j IH]; intros Hj.
      - rewrite Nat.sub_0_r. unfold ls'. rewrite Htt. exact Hfx.
      - destruct (Haf (tt - j) ltac:(lia) ltac:(lia)) as (ak & ak1 & Hak & Hak1 & HCk).
        rewrite (Hls' (tt - j) ltac:(lia)) in Hak. injection Hak as <-.
        replace (tt - j - 1) with (tt - S j) in Hak1 by lia. rewrite (Hls' (tt - S j) ltac:(lia)) in Hak1.
        injection Hak1 as <-. pose proof (free_key_root c Cc _ _ HC HCk (IH ltac:(lia))) as Hr.
        exact (source_free _ _ _ Hr eq_refl). }
    assert (Faft0 : ∀ k, k ≤ tt → FreeAtom t (ls' k)).
    { intros k Hk. replace k with (tt - (tt - k)) by lia. apply Faft. lia. }
    (* the [advanceTags] entry *)
    destruct (Htg ltac:(lia)) as (a0 & am & Ha0 & Ham & HCt).
    rewrite (Hls' 0 ltac:(lia)) in Ha0. injection Ha0 as <-. rewrite (Hls m ltac:(lia)) in Ham. injection Ham as <-.
    pose proof (free_key_root c Cc _ _ HC HCt (Faft0 0 ltac:(lia))) as HCt0.
    pose proof (source_free _ _ _ HCt0 eq_refl) as Fm. simpl in Fm.
    (* the field chain *)
    assert (Ffc : ∀ j, j ≤ m → FreeAtom t (ls (m - j))).
    { intros j. induction j as [|j IH]; intros Hj.
      - by rewrite Nat.sub_0_r.
      - destruct (Hfc (m - j) ltac:(lia) ltac:(lia)) as (aj & aj1 & τj & Haj & Haj1 & _ & HCj).
        rewrite (Hls (m - j) ltac:(lia)) in Haj. injection Haj as <-.
        replace (m - j - 1) with (m - S j) in Haj1 by lia. rewrite (Hls (m - S j) ltac:(lia)) in Haj1.
        injection Haj1 as <-. pose proof (free_key_root c Cc _ _ HC HCj (IH ltac:(lia))) as Hr.
        exact (source_free _ _ _ Hr eq_refl). }
    assert (Ffc0 : ∀ j, j ≤ m → FreeAtom t (ls j)).
    { intros j Hj. replace j with (m - (m - j)) by lia. apply Ffc. lia. }
    assert (HFd : FreeAtom t L) by (exact (Ffc0 0 ltac:(lia))).
    (* the chain's shape in the root [C] *)
    assert (Hsh : ChainShape (tc_C G) ρ K m tt ls ls').
    { split_and!.
      - intros j Hj1 Hj2. destruct (Hfc j Hj1 Hj2) as (aj & aj1 & τj & Haj & Haj1 & _ & HCj).
        rewrite (Hls j Hj2) in Haj. injection Haj as <-. rewrite (Hls (j - 1) ltac:(lia)) in Haj1. injection Haj1 as <-.
        eexists. exact (free_key_root c Cc _ _ HC HCj (Ffc0 j Hj2)).
      - exact HCt0.
      - intros k Hk1 Hk2. destruct (Haf k Hk1 ltac:(lia)) as (ak & ak1 & Hak & Hak1 & HCk).
        rewrite (Hls' k Hk2) in Hak. injection Hak as <-. rewrite (Hls' (k - 1) ltac:(lia)) in Hak1. injection Hak1 as <-.
        eexists. exact (free_key_root c Cc _ _ HC HCk (Faft0 k Hk2)). }
    destruct (chain_dense_core St (tc_C G) M ρ K m tt ls ls' Hu Hcr Hsh) as (_ & I2 & I3 & _).
    destruct (chain_dense_defined St (tc_C G) M ρ K m tt ls ls' Hcr Hsh) as [_ Hdef'].
    assert (Hd : d = MkLoc (ls 0) ρ) by (unfold ls; simpl; by destruct d).
    split_and!; [exact HFd| |].
    - (* the destination, pending at the consumer's input, is pending at the root input *)
      apply (free_pending_root t Θ G Ω e τ Ω' Hv Hcc Hc d (MkBnd c SIn) HFd HbIn).
      unfold BN, nodeJ. simpl. rewrite Hl. simpl. exact HdN.
    - intros cx cd Hcx Hcd.
      assert (Hup : ∀ k, k ≤ tt → ∀ ck, MRes DD Θ M (MkLoc (ls' k) ρ) ck → cur_idx cd + 1 ≤ cur_idx ck).
      { intros k. induction k as [|k IH]; intros Hk ck Hck.
        - rewrite (I2 cd ck ltac:(by rewrite <-Hd) Hck). lia.
        - destruct (Hdef' k ltac:(lia)) as [ck' Hck']. pose proof (I3 k ltac:(lia) ck' ck Hck' Hck). pose proof (IH ltac:(lia) ck' Hck'). lia. }
      assert (Hx : MkLoc a ρ = MkLoc (ls' tt) ρ) by (unfold ls'; by rewrite Htt).
      pose proof (Hup tt ltac:(lia) cx ltac:(by rewrite <-Hx)). lia.
  Qed.

  (** ** The sequence *)

  (** [c] is a T-DataConstructor node with destination [d]. *)
  Definition DestAt (c : NodeAddr) (d : Loc) : Prop :=
    ∃ τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K args tc Ac' Nc' Uc', DataNode DD t c τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K d args tc Ac' Nc' Uc'.

  (** [c] is the first consumer of [x] on [Sb] after the boundary [b]. *)
  Definition FirstAfter (Sb : list Bnd) (x : Loc) (b : Bnd) (c : NodeAddr) : Prop :=
    ConsumesOn t Sb x c ∧ Flow t b (MkBnd c SIn) ∧
    (∀ c', ConsumesOn t Sb x c' → Flow t b (MkBnd c' SIn) → Flow t (MkBnd c SIn) (MkBnd c' SIn)).

  (** lem:claim-descends's conclusions, at the sequence's data. *)
  Definition DescendsWith (Sb : list Bnd) (ρ0 : Pos) (κ : Key) (a : Atom) (p : NodeAddr)
      (n : nat) (ls : nat → Atom) (ks : nat → NodeAddr) (cz : NodeAddr) : Prop :=
    let at_κ i := MkLoc (ls i) (pos_extend ρ0 [κ]) in
    ls 0 = a ∧ ks 0 = p ∧
    (∀ i, i ≤ n → DestAt (ks i) (at_κ i) ∧ MkBnd (ks i) SIn ∈ Sb) ∧
    (∀ i, i < n → FirstAfter Sb (at_κ i) (MkBnd (ks i) SOut) (ks (S i)) ∧
       ChainConsumes DD t (ks (S i)) (at_κ i) (at_κ (S i))) ∧
    (∀ i, i ≤ n → at_κ i ∈ ac_N Ω) ∧
    (∀ i, i < n → ∀ c c', MRes DD Θ M (at_κ i) c → MRes DD Θ M (at_κ (S i)) c' → cur_idx c' < cur_idx c) ∧
    (* the terminal factored-field consumer *)
    FirstAfter Sb (at_κ n) (MkBnd (ks n) SOut) cz ∧
    FieldConsumes DD t cz (at_κ n) (MkLoc (ls n) ρ0) κ ∧
    MkLoc (ls n) ρ0 ∈ ac_N Ω ∧
    ∃ E, Observe DD Θ (ac_A Ω) (pos_region ρ0) (pos_path ρ0) (OLoc E) ∧ ChainRoot (tc_C G) E (MkLoc (ls n) ρ0).

  Lemma DestAt_IntroAt c d : DestAt c d → IntroAt t c d.
  Proof.
    intros (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & Hl & Hr).
    simpl in Hr. destruct Hr as (Hlt & _). eexists _, _. split_and!; [exact Hl|reflexivity|exact Hlt|]. left. by do 3 eexists.
  Qed.

  Lemma DestAt_TyAt c d : DestAt c d → ∃ lab τd, label_at t c = Some lab ∧ TyAt DD (judg_theta (lconcl lab)) (loc_pos d) τd.
  Proof.
    intros (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & Hl & Hr).
    simpl in Hr. destruct Hr as (_ & _ & HT & _). by eexists _, _.
  Qed.

  Lemma branch_BndIn Sb b : Branch t Sb → b ∈ Sb → BndIn t b.
  Proof. intros [[H _] _] Hb. by apply H. Qed.

  (** A family total on its region's paths observes a location at every path of the region's type. *)
  Lemma observe_path R τR π E0 :
    AOfSort DD Θ (ac_A Ω) → Observe DD Θ (ac_A Ω) R [] (OLoc E0) → Θ !! R = Some τR → PathOf DD τR π →
    ∃ E, Observe DD Θ (ac_A Ω) R π (OLoc E).
  Proof.
    intros Hs (τR' & HΘ & _ & [(_ & [=])|(f & L & HR & _ & _)]) HΘ' Hp.
    destruct (Hs R f HR) as (τR2 & HΘ2 & Hdom). rewrite HΘ' in HΘ2. injection HΘ2 as <-.
    destruct (proj2 (Hdom π) Hp) as [L' HL']. exists (MkLoc L' (MkPos R π)), τR. split_and!; [done|done|]. right.
    by exists f, L'.
  Qed.

  Context (Hu : MAtomsUnique M) (Hcr : CReal DD Θ St (tc_C G) M) (Hnur : Nursery DD Θ St M (ac_N Ω))
    (Hstr : Straddler DD Θ (tc_C G) (ac_A Ω) (ac_N Ω)) (Hsort : AOfSort DD Θ (ac_A Ω))
    (Hout : ∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []).

  Theorem descends_core Sb ρ0 κ E0 :
    Branch t Sb → Observe DD Θ (ac_A Ω) (pos_region ρ0) [] (OLoc E0) →
    ∀ Nb a p, DestAt p (MkLoc a (pos_extend ρ0 [κ])) → MkBnd p SIn ∈ Sb → MkLoc a (pos_extend ρ0 [κ]) ∈ ac_N Ω →
      FreeAtom t a → (∀ c, MRes DD Θ M (MkLoc a (pos_extend ρ0 [κ])) c → cur_idx c < Nb) →
      ∃ n ls ks cz, DescendsWith Sb ρ0 κ a p n ls ks cz.
  Proof.
    intros HS HA0 Nb. induction Nb as [Nb IH] using lt_wf_ind. intros a p Hd HpS HaN Hfa Hb.
    set (x := MkLoc a (pos_extend ρ0 [κ])) in *.
    assert (Hxp : pos_path (loc_pos x) ≠ []) by (unfold x, pos_extend; simpl; by destruct (pos_path ρ0)).
    assert (Hxo : x ∉ BU t (MkBnd [] SOut)).
    { rewrite (BU_root_out t Θ G Ω τ Ω' ltac:(by rewrite Hc)). intros Hx. by apply Hxp, Hout. }
    destruct (cor_claim_removal_first t Sb p x Hv Hcc (root_expclause t Θ G Ω e τ Ω' Hc) (DestAt_IntroAt p x Hd) Hxo
      (or_intror Hxp) HS HpS) as (c & Hcon & Hfl & Hleast & _).
    assert (Hfirst : FirstAfter Sb x (MkBnd p SOut) c) by (split_and!; done).
    destruct (consumes_data c x (proj1 Hcon)) as (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & d & args & tc & Ac' &
      Nc' & Uc' & HD & HxIn & HxOut & HCc & HBN).
    pose proof HD as [Hld Hrd].
    pose proof (branch_BndIn Sb _ HS (proj1 (proj2 Hcon))) as HcIn.
    destruct (lem_claim_site DD τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K d args tc Ac' Nc' Uc' x Hrd HxIn HxOut)
      as ([((jj & Hj1 & Hj2 & Hxf) & _)|((tt & a' & Htt & Hxc & _) & _)] & _ & HdN); cbv zeta in *.
    - (* the factored-field site: the sequence ends here *)
      unfold x, pos_extend in Hxf. destruct d as [Ld [Rd πd]]. destruct ρ0 as [R0 π0]. simpl in *.
      injection Hxf as Hat HRr Hπ. subst Ld Rd. apply app_inj_tail in Hπ as [<- ->].
      set (z := MkLoc a (MkPos R0 π0)).
      assert (HzN : z ∈ ac_N Ω).
      { apply (free_pending_root t Θ G Ω e τ Ω' Hv Hcc Hc z (MkBnd c SIn) Hfa HcIn). by rewrite HBN. }
      (* the position's type, from the starting destination's typing *)
      destruct HA0 as (τR & HΘR & _ & HA0').
      destruct (DestAt_TyAt p x Hd) as (labp & τp & Hlp & (τR' & HΘp & HTp)).
      assert (HΘsub := theta_grows t p labp Hv ltac:(by rewrite Hc) Hlp). rewrite Hc in HΘsub. simpl in HΘsub.
      unfold x, pos_extend in HΘp, HTp. simpl in HΘp, HTp. rewrite (lookup_weaken _ _ _ _ HΘR HΘsub) in HΘp. injection HΘp as <-.
      destruct (TypeAt_app_inv _ _ _ _ HTp) as (τ0 & H0 & H1).
      destruct (observe_path R0 τR π0 E0 Hsort ltac:(exists τR; split_and!; [done|constructor|exact HA0']) HΘR
        (TypeAt_PathOf _ _ _ H0)) as [E HE].
      assert (Hspan : Spans DD Θ (ac_N Ω) a (MkPos R0 π0)).
      { exists [MkKey K jj], τ0. split_and!; [done|by exists τR|exact (TypeAt_PathOf _ _ _ H1)|exact HaN]. }
      pose proof (Hstr R0 π0 E z HE HzN eq_refl Hspan) as Hroot.
      exists 0, (λ _, a), (λ _, p), c. split_and!; try done.
      + intros i Hi. lia.
      + intros i Hi. lia.
      + exists τs, Ls, Ls', Θc, Γc, Σc, Cc, Ac, Nc, Uc, K, args, tc, Ac', Nc', Uc', jj. split_and!; done.
      + by exists E.
    - (* the self-recursive chain site: the destination continues the sequence *)
      assert (Hcc' : ChainConsumes DD t c x d).
      { exists τs, Ls, Ls', Θc, Γc, Σc, Cc, Ac, Nc, Uc, K, args, tc, Ac', Nc', Uc', tt, a'. split_and!; done. }
      destruct (chain_step c x d Hu Hcr Hcc' HcIn Hfa) as (Hfd & HdNr & Hlt).
      assert (Hdpos : loc_pos d = pos_extend ρ0 [κ]) by (rewrite Hxc in *; unfold x in *; simplify_eq; done).
      assert (Hdeq : d = MkLoc (loc_atom d) (pos_extend ρ0 [κ])) by (destruct d; simpl in *; by subst).
      destruct (Hnur x HaN) as (cx & Hcx & _).
      assert (HdD : DestAt c (MkLoc (loc_atom d) (pos_extend ρ0 [κ]))) by (rewrite <-Hdeq; by do 16 eexists).
      destruct (IH (cur_idx cx) (Hb cx Hcx) (loc_atom d) c HdD (proj1 (proj2 Hcon)) ltac:(by rewrite <-Hdeq) Hfd
        ltac:(intros c' Hc'; rewrite <-Hdeq in Hc'; exact (Hlt cx c' Hcx Hc'))) as (n & ls & ks & cz & Hds).
      destruct Hds as (H0 & Hk0 & Hnodes & Hcons & Hpend & Hidx & Hfa' & Hfc' & HzN' & HE').
      exists (S n), (λ i, match i with 0 => a | S i' => ls i' end), (λ i, match i with 0 => p | S i' => ks i' end), cz.
      split_and!; try done; try exact Hfa'; try exact Hfc'; try exact HzN'; try exact HE'.
      + intros [|i] Hi; [split; [exact Hd|exact HpS]|]. apply Hnodes. lia.
      + intros [|i] Hi.
        * simpl. rewrite H0, Hk0. split; [exact Hfirst|]. by rewrite <-Hdeq.
        * apply Hcons. lia.
      + intros [|i] Hi; [exact HaN|]. apply Hpend. lia.
      + intros [|i] Hi c1 c2 H1 H2.
        * simpl in *. rewrite H0 in H2. rewrite <-Hdeq in H2. exact (Hlt c1 c2 H1 H2).
        * apply (Hidx i ltac:(lia)); done.
  Qed.
End descends.

(** lem:claim-descends' sequence, at the source's hypotheses: ⊢data, a write log at the allocated
    positions, a clause-complete derivation of the expression judgment, its
    input allocation environment and [M] of their sorts, store
    well-formedness of its input components with [M] and [S], global binder
    uniqueness and scope discipline, the output's [U] at [ε], [A] holding a
    location at [R.ε]; [π = π₀.κ] non-empty; [K₀] at [p₀] a T-DataConstructor
    with destination [L_{s,0}^{R.π}] in the root input [N]; [S] a branch
    containing [In(K₀)]. Read: [CReal], swf:nursery, swf:straddler, [A]'s
    sort, distinct key atoms, scope discipline; [⊢data] and the write log are
    not. *)
Theorem claim_descends_sequence DD FD t Θ G Ω e τ Ω' St M Lb Rb Sb ρ0 κ E0 a0 p0 :
  WfDecl DD → WLog (AllocPos DD Θ M) St →
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
  AOfSort DD Θ (ac_A Ω) → MWF DD Θ M →
  StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St →
  SinglyBoundAgainst e FD Lb Rb →
  (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
  Observe DD Θ (ac_A Ω) (pos_region ρ0) [] (OLoc E0) →
  DestAt (DD := DD) t p0 (MkLoc a0 (pos_extend ρ0 [κ])) → MkLoc a0 (pos_extend ρ0 [κ]) ∈ ac_N Ω →
  Branch t Sb → MkBnd p0 SIn ∈ Sb →
  ∃ n ls ks cz, DescendsWith (DD := DD) t Θ G Ω M Sb ρ0 κ a0 p0 n ls ks cz.
Proof.
  intros _ _ Hv Hcc Hc Hsort [_ Hu] Hswf Hsb Hout HA0 Hd HaN HS HpS.
  destruct Hswf as (_ & Hcr & _ & Hnur & _ & _ & _ & _ & _ & _ & _ & Hstr & _).
  pose proof (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) as Hsc.
  destruct (Hnur _ HaN) as (c0 & Hc0 & _).
  apply (descends_core t Θ G Ω e τ Ω' Hv Hcc Hc St M Hu Hcr Hnur Hstr Hsort Hout Sb ρ0 κ E0 HS HA0 (S (cur_idx c0))
    a0 p0 Hd HpS HaN (rootN_free t Θ G Ω e τ Ω' Hv Hcc Hc Hsc _ HaN)).
  intros c Hc'. rewrite (MRes_functional _ _ _ _ Hu Hc' Hc0). lia.
Qed.

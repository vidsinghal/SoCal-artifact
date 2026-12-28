(** * lem:preservation-ap's store half: the replacement state's allocation and store well-formedness

    The Rocq counterpart of Lean's [ApSetup.allocWF] and [ApSetup.storeWF]
    ([Results/ApInvariant.lean]). At the call's facts ([ApSetup]), the
    replacement state is [call_aenv] (the caller's [A] with [L_out]'s
    atom written over [Desc(ρ_out)], every other entry kept, entries of the
    same region outside the output subtree included) and the pending set
    [N ∪ F], [F] the output family [{L_out^{ρ_out.π} | π ∈ paths(τ)}]; [Σ],
    [C], [U], [M] and [S] are unchanged.

    - [rep_allocwf]: def:allocwf at [A₁] and [N ∪ F]. The output family's
      entries are pending (they are members of [F]); their resolutions are
      [M(L_out)]'s projections, and their pending bound
      [M(L_out)(π) > MaxIdx(ρ_out.π)] is lem:parta's written-index bound.
      Every other entry is [A]'s, off the family, where [N ∪ F] and [N]
      agree.
    - [rep_storewf]: all fourteen clauses (the table in the correspondence).
      Unchanged: swf:complete, swf:constraints, swf:claims-walk,
      swf:claims-cover, swf:claims-disjoint, swf:node-order. Proved:
      swf:allocation, swf:nursery (parta), swf:chains (sole occupancy,
      sources), swf:entry-max, swf:cursor-cut (parta beneath [ρ_out]),
      swf:straddler, swf:member-front (universal: existence and every
      bound; beneath [ρ_out] the frontier is [M(L_out)]'s projection and a
      consumable member's boundary is bounded by lem:claim-below at every
      further path), swf:nursery-cross. Store well-formedness is read at
      the caller's root components only. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Decide Names Envs
  Results.Envs Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta Chains Results.Chains Typing
  Results.Typing Alloc Results.Alloc StoreWF Results.StoreWF CallOutput Results.CallSafety Effects Traces
  Results.TransportDefs Results.CallTransport Results.DAppCensus Results.DAppTransport Results.ApSetup
  Results.EntryFollows Results.PartAShapes.

(** Boundaries and frontiers read a pending set at their own location only. *)
Lemma MemBoundary_cong DD Θ S M N N' U l c : (l ∈ N ↔ l ∈ N') →
  MemBoundary DD Θ S M N U l c ↔ MemBoundary DD Θ S M N' U l c.
Proof. unfold MemBoundary. tauto. Qed.

Lemma Front_cong DD Θ S M N N' l c : (l ∈ N ↔ l ∈ N') → Front DD Θ S M N l c ↔ Front DD Θ S M N' l c.
Proof. intros H. unfold Front. split; intros (c0 & Hc & Hd); exists c0; split; [done| |done|]; tauto. Qed.

Section rep.
  Context {DD : Decls} {Θ : Theta}.
  Context (Σ : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store) (lout : Loc) (τ : Ty).
  Context (h : ApSetup DD Θ Σ C A N U M S lout τ).
  Context (A1 : AEnv) (HA1 : call_aenv (DD := DD) Θ A lout = Some A1).
  Context (F : LocSet) (HF : ∀ x, x ∈ F ↔ OutFam DD lout τ x).

  Notation ρ := (loc_pos lout).
  Notation L := (loc_atom lout).

  Lemma rep_lout_eta : lout = MkLoc L (pos_extend ρ []).
  Proof. rewrite pos_extend_nil. by destruct lout. Qed.

  Lemma rep_fam_iff q : desc_set DD Θ ρ q = true ↔ ∃ πc, PathOf DD τ πc ∧ q = pos_extend ρ πc.
  Proof. exact (desc_set_out DD Θ ρ τ q (as_T _ _ _ _ _ _ _ _ _ _ _ h)). Qed.

  Lemma rep_memF x : x ∈ F ↔ ∃ π, PathOf DD τ π ∧ x = MkLoc L (pos_extend ρ π).
  Proof. rewrite HF. done. Qed.

  (** [M(L_out)] and its projections, which resolve the family's members. *)
  Lemma rep_resF π : PathOf DD τ π →
    ∃ co c, MRes DD Θ M lout co ∧ proj co π = Some c ∧ MRes DD Θ M (MkLoc L (pos_extend ρ π)) c.
  Proof.
    intros Hπ. destruct (as_swf _ _ _ _ _ _ _ _ _ _ _ h) as (_ & _ & _ & Hnur & _).
    destruct (Hnur _ (as_N _ _ _ _ _ _ _ _ _ _ _ h)) as (co & Hco & _).
    destruct (as_T _ _ _ _ _ _ _ _ _ _ _ h) as (τR & HΘ & Ht).
    destruct (MRes_proj (DD := DD) (Θ := Θ) M L (pos_region ρ) (pos_path ρ) co τR τ π
      (proj1 (as_M _ _ _ _ _ _ _ _ _ _ _ h)) ltac:(by destruct lout as [? []]) HΘ Ht Hπ) as (c & Hc & Hr).
    exists co, c. split_and!; [done|done|]. by destruct lout as [? []].
  Qed.

  (** lem:parta at a family member's resolution. *)
  Lemma rep_below π c : PathOf DD τ π → MRes DD Θ M (MkLoc L (pos_extend ρ π)) c →
    (Z.of_nat (cur_idx c) > max_idx S (pos_extend ρ π))%Z.
  Proof.
    intros Hπ Hc. destruct (rep_resF π Hπ) as (co & c' & Hco & Hp & Hc').
    rewrite (MRes_functional _ _ _ _ (proj2 (as_M _ _ _ _ _ _ _ _ _ _ _ h)) Hc Hc').
    apply ((as_parta _ _ _ _ _ _ _ _ _ _ _ h) π Hπ). by exists co, c'.
  Qed.

  Lemma rep_below_written π c i : PathOf DD τ π → MRes DD Θ M (MkLoc L (pos_extend ρ π)) c →
    i ∈ written_at S (pos_extend ρ π) → i < cur_idx c.
  Proof. intros Hπ Hc Hi. pose proof (rep_below π c Hπ Hc). pose proof (max_idx_upper S _ i Hi). lia. Qed.

  (** A member of [N ∪ F] is [N]'s, or the family's strictly beneath [ρ_out]. *)
  Lemma rep_nf x : x ∈ N ∪ F → x ∈ N ∨ ∃ π, PathOf DD τ π ∧ π ≠ [] ∧ x = MkLoc L (pos_extend ρ π).
  Proof.
    intros [Hx|Hx]%elem_of_union; [by left|]. apply rep_memF in Hx as (π & Hπ & ->).
    destruct (decide (π = [])) as [->|Hne]; [left; rewrite <-rep_lout_eta; apply h|right; by exists π].
  Qed.

  (** Strictly beneath [ρ_out], [N ∪ F] holds [L_out]'s member only. *)
  Lemma rep_sole π x : PathOf DD τ π → π ≠ [] → x ∈ N ∪ F → loc_pos x = pos_extend ρ π → x = MkLoc L (pos_extend ρ π).
  Proof.
    intros Hπ Hne Hx Hp. destruct (rep_nf x Hx) as [HxN|(π' & _ & _ & ->)].
    - destruct x as [Lx q]. simpl in Hp. subst q. by rewrite ((as_others _ _ _ _ _ _ _ _ _ _ _ h) π Hπ Hne Lx HxN).
    - simpl in Hp. by rewrite Hp.
  Qed.

  (** Off the family's positions, [N ∪ F] is [N]. *)
  Lemma rep_mem_off x : desc_set DD Θ ρ (loc_pos x) = false → x ∈ N ∪ F ↔ x ∈ N.
  Proof.
    intros Hq. rewrite elem_of_union. split; [|by left]. intros [?|Hx]; [done|].
    apply rep_memF in Hx as (π & Hπ & ->). simpl in Hq. apply not_true_iff_false in Hq. exfalso. apply Hq.
    apply rep_fam_iff. by exists π.
  Qed.

  (** At [ρ_out], [N ∪ F] is [N]. *)
  Lemma rep_mem_at_out x : loc_pos x = ρ → x ∈ N ∪ F ↔ x ∈ N.
  Proof.
    intros Hp. rewrite elem_of_union. split; [|by left]. intros [?|Hx]; [done|].
    apply rep_memF in Hx as (π & Hπ & ->). simpl in Hp. destruct π as [|κ π]; [rewrite <-rep_lout_eta; apply h|].
    exfalso. apply (f_equal (λ q, length (pos_path q))) in Hp. unfold pos_extend in Hp. simpl in Hp.
    rewrite length_app in Hp. simpl in Hp. lia.
  Qed.

  (** What [A₁] observes. *)
  Lemma rep_obs R π o : Observe DD Θ A1 R π o ↔
    (desc_set DD Θ ρ (MkPos R π) = true ∧ o = OLoc (MkLoc L (MkPos R π))) ∨
    (desc_set DD Θ ρ (MkPos R π) = false ∧ Observe DD Θ A R π o).
  Proof.
    change (Observe DD Θ A1 R π o) with (ObsAt DD Θ A1 (MkPos R π) o).
    change (Observe DD Θ A R π o) with (ObsAt DD Θ A (MkPos R π) o).
    rewrite <-!obs_at_spec. destruct (desc_set DD Θ ρ (MkPos R π)) eqn:Hq.
    - rewrite (call_aenv_in Θ A lout A1 _ HA1 Hq). split; [intros [= <-]; by left|]. by intros [[_ ->]|[[=] _]].
    - rewrite (call_aenv_out Θ A lout A1 _ HA1 Hq). split; [intros Ho; by right|]. by intros [[[=] _]|[_ Ho]].
  Qed.

  (** The type at a family position is the result type's at its path. *)
  Lemma rep_typeAt_below π τ' : TyAt DD Θ (pos_extend ρ π) τ' → TypeAt DD τ π τ'.
  Proof.
    intros (τR' & HΘ' & Ht'). destruct (as_T _ _ _ _ _ _ _ _ _ _ _ h) as (τR & HΘ & Ht).
    simpl in HΘ'. rewrite HΘ in HΘ'. injection HΘ' as <-. simpl in Ht'.
    destruct (TypeAt_app_inv _ _ _ _ Ht') as (τ0 & Ht0 & Hrest). by rewrite (TypeAt_functional _ _ _ _ Ht0 Ht) in Hrest.
  Qed.

  Lemma rep_TyAt_below π : PathOf DD τ π → ∃ τ', TyAt DD Θ (pos_extend ρ π) τ'.
  Proof.
    intros Hπ. destruct (as_T _ _ _ _ _ _ _ _ _ _ _ h) as (τR & HΘ & Ht). destruct (PathOf_TypeAt _ _ Hπ) as [τ' Ht'].
    exists τ', τR. split; [done|]. simpl. by apply (TypeAt_app _ _ τ).
  Qed.

  (** [A₁]'s unstarted regions are [A]'s. *)
  Lemma rep_unstarted R : A1 !! R = Some Unstarted → A !! R = Some Unstarted.
  Proof.
    unfold call_aenv in HA1. apply a_desc_Some in HA1 as (τR & f & _ & _ & _ & ->).
    destruct (decide (R = pos_region ρ)) as [->|Hne]; [by rewrite lookup_insert|by rewrite lookup_insert_ne].
  Qed.

  (** ** swf:allocation *)
  Theorem rep_allocwf : AllocWF DD Θ S M A1 (N ∪ F).
  Proof.
    destruct (as_swf _ _ _ _ _ _ _ _ _ _ _ h) as (_ & _ & [Hun Hent] & _).
    split.
    - intros R HR. by apply Hun, rep_unstarted.
    - intros R π E HE. apply rep_obs in HE as [(Hq & [= ->])|(Hq & HE)].
      + apply rep_fam_iff in Hq as (πc & Hπc & Hpos).
        destruct (rep_resF πc Hπc) as (co & c & _ & _ & Hc). destruct (rep_TyAt_below πc Hπc) as [τ' HT'].
        rewrite <-Hpos in Hc, HT'. exists c, τ'. split_and!; [done|done| |].
        * intros HnF. exfalso. apply HnF. apply elem_of_union_r, rep_memF. exists πc. split; [done|]. by rewrite <-Hpos.
        * intros _. unfold EntryPending. rewrite Hpos in Hc |- *. exact (rep_below πc c Hπc Hc).
      + destruct (Hent R π E HE) as (c & τ' & Hc & HT' & Hw & Hp). exists c, τ'. split_and!; [done|done| |].
        * intros HnN. apply Hw. intros HN. apply HnN. by apply elem_of_union_l.
        * intros HNF. apply Hp. rewrite <-(rep_mem_off E); [done|].
          pose proof (Observe_loc_pos DD _ _ _ _ _ HE) as HEp. by rewrite HEp.
  Qed.
  (** Two members of [N ∪ F] at one position are equal, or both [N]'s. *)
  Lemma rep_pair x y : x ∈ N ∪ F → y ∈ N ∪ F → loc_pos x = loc_pos y → x = y ∨ (x ∈ N ∧ y ∈ N).
  Proof.
    intros Hx Hy Hp. destruct (rep_nf x Hx) as [HxN|(π & Hπ & Hne & ->)].
    - destruct (rep_nf y Hy) as [HyN|(π & Hπ & Hne & ->)]; [by right|left].
      simpl in Hp. by rewrite (rep_sole π x Hπ Hne Hx Hp).
    - left. symmetry. apply (rep_sole π y Hπ Hne Hy). by rewrite <-Hp.
  Qed.

  (** An entry of [A₁] is a new family entry strictly beneath [ρ_out], or
      [A]'s entry at a position where [N ∪ F] and [N] agree. *)
  Lemma rep_obs_cases R π E : Observe DD Θ A1 R π (OLoc E) →
    (∃ πc, PathOf DD τ πc ∧ πc ≠ [] ∧ MkPos R π = pos_extend ρ πc ∧ E = MkLoc L (MkPos R π)) ∨
    (Observe DD Θ A R π (OLoc E) ∧ ∀ x, loc_pos x = MkPos R π → x ∈ N ∪ F ↔ x ∈ N).
  Proof.
    intros HE. apply rep_obs in HE as [(Hq & HE)|(Hq & HE)].
    - injection HE as ->. apply rep_fam_iff in Hq as (πc & Hπc & Hpos).
      destruct (decide (πc = [])) as [->|Hne]; [|left; by exists πc].
      rewrite pos_extend_nil in Hpos. right. split.
      + pose proof (as_obs _ _ _ _ _ _ _ _ _ _ _ h) as Ho. unfold ObsAt in Ho.
        replace (MkLoc L (MkPos R π)) with lout by (rewrite Hpos; by destruct lout).
        rewrite <-Hpos in Ho. exact Ho.
      + intros x Hx. apply rep_mem_at_out. by rewrite Hx.
    - right. split; [done|]. intros x Hx. apply rep_mem_off. by rewrite Hx.
  Qed.

  (** lem:parta beneath a family member: its root index at a further path
      exceeds every index written there. *)
  Lemma rep_root_below π c τπ π' k : PathOf DD τ π → MRes DD Θ M (MkLoc L (pos_extend ρ π)) c →
    TypeAt DD τ π τπ → PathOf DD τπ π' → root_at c π' = Some k →
    (Z.of_nat k > max_idx S (pos_extend ρ (π ++ π')))%Z.
  Proof.
    intros Hπ Hc Ht Hπ' Hk. destruct (rep_resF π Hπ) as (co & c' & Hco & Hp & Hc').
    rewrite (MRes_functional _ _ _ _ (proj2 (as_M _ _ _ _ _ _ _ _ _ _ _ h)) Hc Hc') in Hk.
    apply ((as_parta _ _ _ _ _ _ _ _ _ _ _ h) (π ++ π')); [by eapply PathOf_app|].
    apply (OutIdx_of_res M lout co); [done|]. by rewrite root_at_app, Hp.
  Qed.

  (** ** def:storewf at the replacement state *)
  Theorem rep_storewf : StoreWF DD Θ Σ C A1 (N ∪ F) U M S.
  Proof.
    pose proof (as_swf _ _ _ _ _ _ _ _ _ _ _ h) as
      (Hcomp & Hcr & Hal & Hnur & Hcw & Hcc & Hcd & (Hch1 & Hch2 & Hch3) & Hem & Hno & Hcut & Hst & Hmf & Hnc).
    pose proof (proj2 (as_M _ _ _ _ _ _ _ _ _ _ _ h)) as Hu.
    split_and!; try done; try match goal with |- Chains _ _ _ _ _ _ => unfold Chains; split_and! end.
    - (* swf:allocation *) apply rep_allocwf.
    - (* swf:nursery *) intros l Hl. destruct (rep_nf l Hl) as [HN|(π & Hπ & _ & ->)]; [by apply Hnur|].
      destruct (rep_resF π Hπ) as (co & c & _ & _ & Hc). exists c. split; [done|]. intros Hi.
      pose proof (rep_below_written π c _ Hπ Hc Hi). lia.
    - (* swf:chains, roots *) intros x y cx cy Hx Hy Hp Hcx Hcy.
      destruct (rep_pair x y Hx Hy Hp) as [<-|[HxN HyN]]; [|by apply Hch1].
      rewrite (MRes_functional _ _ _ _ Hu Hcx Hcy). split; [intros _; by apply FieldJoined_refl|done].
    - (* swf:chains, uses *) intros x l1 l2 le1 le2 Hx H1 H2 Hs1 Hs2.
      destruct (rep_nf x Hx) as [HN|(π & Hπ & Hne & ->)]; [by eapply Hch2|].
      exfalso. apply (proj2 ((as_links _ _ _ _ _ _ _ _ _ _ _ h) π Hπ Hne)). by exists l1, le1.
    - (* swf:chains, entry *) intros R π E HE HEN. destruct (rep_obs_cases R π E HE) as [(πc & Hπc & Hne & Hq & ->)|[HA Hiff]].
      + rewrite Hq. exact (proj2 ((as_links _ _ _ _ _ _ _ _ _ _ _ h) πc Hπc Hne)).
      + apply (Hch3 R π E HA). by rewrite <-(Hiff E (Observe_loc_pos DD _ _ _ _ _ HA)).
    - (* swf:entry-max *) intros R π E x cx cE HE Hx Hp Hcx HcE.
      destruct (rep_obs_cases R π E HE) as [(πc & Hπc & Hne & Hq & ->)|[HA Hiff]].
      + rewrite Hq in Hp. rewrite (rep_sole πc x Hπc Hne Hx Hp), <-Hq in Hcx.
        by rewrite (MRes_functional _ _ _ _ Hu Hcx HcE).
      + apply (Hem R π E x cx cE HA); [by rewrite <-(Hiff x Hp)|done|done|done].
    - (* swf:cursor-cut *) intros lx c τx π1 π3 k1 k2 i1 i2 Hlx Hb HT Hπ1 Hπ3 Hk1 Hk2 Hi1 Hlt1 Hi2 Hle2.
      destruct Hb as [[HxNF Hc]|[HxU He]].
      + destruct (rep_nf lx HxNF) as [HN|(π & Hπ & Hne & ->)].
        * apply (Hcut lx c τx π1 π3 k1 k2 i1 i2); try done; [by apply elem_of_union_l|by left].
        * exfalso. simpl in *. pose proof (rep_root_below π c τx (π1 ++ π3) k2 Hπ Hc (rep_typeAt_below π τx HT) Hπ3 Hk2).
          pose proof (max_idx_upper S _ i2 Hi2). unfold Below in *. rewrite pos_extend_app in *. lia.
      + apply (Hcut lx c τx π1 π3 k1 k2 i1 i2); try done; [by apply elem_of_union_r|by right].
    - (* swf:straddler *) intros R π E x HE Hx Hp (π' & τ' & Hne' & HT' & Hπ' & Hm).
      apply rep_obs in HE as [(Hq & HE)|(Hq & HE)].
      + injection HE as ->. apply rep_fam_iff in Hq as (πc & Hπc & Hq). rewrite Hq in Hp.
        destruct (decide (πc = [])) as [->|Hne].
        * (* the root entry: the spanning member is L_out's own *)
          rewrite pos_extend_nil in Hq, Hp. rewrite Hq in HT', Hm.
          rewrite (TyAt_functional _ _ _ HT' (as_T _ _ _ _ _ _ _ _ _ _ _ h)) in Hπ'.
          pose proof (rep_sole π' _ Hπ' Hne' Hm ltac:(done)) as Hx'. injection Hx' as HLx.
          assert (x = lout) as -> by (destruct x, lout; simpl in *; by subst).
          rewrite Hq. replace (MkLoc L ρ) with lout by (by destruct lout). apply CR_base, h.
        * rewrite (rep_sole πc x Hπc Hne Hx Hp), <-Hq. apply CR_base. rewrite Hq.
          exact (proj1 ((as_links _ _ _ _ _ _ _ _ _ _ _ h) πc Hπc Hne)).
      + (* off the family: a family member beneath [R.π] puts [L_out] beneath it *)
        apply (Hst R π E x HE); [by rewrite <-(rep_mem_off x); [|rewrite Hp]|done|].
        apply elem_of_union in Hm as [Hm|Hm]; [by exists π', τ'|].
        apply rep_memF in Hm as (π'' & Hπ'' & Heq). injection Heq as HLx HR Hpth.
        destruct (app_eq_app _ _ _ _ Hpth) as (δ & [[Hπ Hπ''e]|[Hρ Hπ'e]]).
        * exfalso. apply not_true_iff_false in Hq. apply Hq, rep_fam_iff. exists δ. split.
          -- rewrite Hπ''e in Hπ''. destruct (PathOf_app_inv _ _ _ Hπ'') as (τ0 & Ht0 & _). by eapply TypeAt_PathOf.
          -- unfold pos_extend. by rewrite <-HR, <-Hπ.
        * destruct (decide (δ = [])) as [->|Hδ].
          -- exfalso. apply not_true_iff_false in Hq. apply Hq, rep_fam_iff. exists []. split; [constructor|].
             rewrite pos_extend_nil, app_nil_r in *. destruct lout as [? []]. simpl in *. by subst.
          -- exists δ, τ'. split_and!; [done|done| |].
             ++ rewrite Hπ'e in Hπ'. destruct (PathOf_app_inv _ _ _ Hπ') as (τ0 & Ht0 & _). by eapply TypeAt_PathOf.
             ++ rewrite HLx. unfold Below, pos_extend. simpl. rewrite HR, <-Hρ.
                destruct lout as [? []]. apply h.
    - (* swf:member-front *) intros R π E lx HE Hlx Hp HD.
      destruct (rep_obs_cases R π E HE) as [(πc & Hπc & Hne & Hq & ->)|[HA Hiff]].
      + (* a new family entry strictly beneath [ρ_out]: its frontier is [M(L_out)↓π_c] *)
        rewrite Hq in Hp |- *. rewrite Hq in HE.
        assert (HEF : MkLoc L (pos_extend ρ πc) ∈ N ∪ F) by (apply elem_of_union_r, rep_memF; by exists πc).
        assert (Hfr : ∀ cf, Front DD Θ S M (N ∪ F) (MkLoc L (pos_extend ρ πc)) cf →
          MRes DD Θ M (MkLoc L (pos_extend ρ πc)) cf).
        { intros cf (c0 & Hc0 & [[Hn _]|[_ ->]]); [done|done]. }
        destruct (rep_resF πc Hπc) as (co & c & Hco & Hpc & Hc).
        destruct (decide (lx ∈ N ∪ F)) as [HxNF|HxNF].
        * (* the member is [L_out]'s own: boundary and frontier are one cursor *)
          rewrite (rep_sole πc lx Hπc Hne HxNF Hp) in HD |- *. split.
          -- exists c, c. split; [by left|by apply Front_pending].
          -- intros cb cf τ' π' Hb Hf HT Hπ'. apply Hfr in Hf.
             assert (Hcb : MRes DD Θ M (MkLoc L (pos_extend ρ πc)) cb).
             { destruct Hb as [[_ ?]|[HU _]]; [done|]. by apply (as_Uout _ _ _ _ _ _ _ _ _ _ _ h) in HU. }
             rewrite (MRes_functional _ _ _ _ Hu Hf Hcb).
             destruct (MRes_typed (DD := DD) (Θ := Θ) M _ cb (proj1 (as_M _ _ _ _ _ _ _ _ _ _ _ h)) Hcb)
               as (τR & τ0 & HR0 & Ht0 & Hcur).
             rewrite (TyAt_functional _ _ _ HT (ex_intro _ τR (conj HR0 Ht0))) in Hπ'.
             destruct (root_at_defined τ0 cb π' Hcur Hπ') as [k Hk]. exists k, k. split_and!; [done|done|lia].
        * (* a consumable member: lem:claim-below at every further path *)
          apply elem_of_union in Hlx as [Hlx|HxU]; [done|]. destruct lx as [Lx q]. simpl in Hp. subst q. split.
          -- destruct (Hcw _ HxU) as (cx & Hcx & _ & τx & cx' & HTx & Hv).
             exists cx', c. split; [right; split; [done|by exists cx, τx]|by apply Front_pending].
          -- intros cb cf τ' π' Hb Hf HT Hπ'. apply Hfr in Hf.
             rewrite (MRes_functional _ _ _ _ Hu Hf Hc).
             destruct Hb as [[Hn _]|[_ Hend]]; [done|].
             destruct ((as_cb _ _ _ _ _ _ _ _ _ _ _ h) Lx πc Hπc Hne HxU cb co Hend Hco τ' π' (rep_typeAt_below πc τ' HT) Hπ')
               as (i & i' & Hi & Hi' & Hle).
             exists i, i'. split_and!; [done| |done]. by rewrite root_at_app, Hpc in Hi'.
      + (* [A]'s entry, where [N ∪ F] and [N] agree *)
        assert (HEp := Observe_loc_pos DD _ _ _ _ _ HA).
        assert (Hlx' : lx ∈ N ∪ U).
        { apply elem_of_union in Hlx as [Hlx|Hlx]; [apply elem_of_union_l; by rewrite <-(Hiff lx Hp)|by apply elem_of_union_r]. }
        destruct (Hmf R π E lx HA Hlx' Hp HD) as [(cb & cf & Hb & Hf) Hbd]. split.
        * exists cb, cf. rewrite (MemBoundary_cong _ _ _ _ _ N _ _ _ (Hiff lx Hp)), (Front_cong _ _ _ _ _ N _ _ (Hiff E HEp)).
          by split.
        * intros cb' cf' τ' π' Hb' Hf'. rewrite (MemBoundary_cong _ _ _ _ _ N _ _ _ (Hiff lx Hp)) in Hb'.
          rewrite (Front_cong _ _ _ _ _ N _ _ (Hiff E HEp)) in Hf'. by apply Hbd.
    - (* swf:nursery-cross *) intros x y cx cy τx π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ3 H1 H2 H3 H4 Hlt.
      destruct (rep_pair x y Hx Hy Hp) as [<-|[HxN HyN]]; [|exact (Hnc x y cx cy τx π1 π3 kx1 ky1 kx2 ky2 HxN HyN Hp Hcx Hcy HT Hπ1 Hπ3 H1 H2 H3 H4 Hlt)].
      rewrite (MRes_functional _ _ _ _ Hu Hcx Hcy), H2 in H1. injection H1 as ->. lia.
  Qed.
End rep.

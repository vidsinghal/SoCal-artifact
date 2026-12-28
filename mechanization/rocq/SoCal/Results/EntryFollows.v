(** * lem:entry-follows: allocation-entry replacement along a derivation

    The Rocq counterpart of Lean's [lem_entry_follows]
    ([Results/EntryFollows.lean]) and of def:aenv-replacement (Lean's
    [Replaces], [ReplacesStar] in [DerivDefs.lean]).

    - [BA t b]: the allocation environment threaded at a boundary, read off
      the node at its address, as [BN] and [BU] are.
    - [RepBy ρ l' l lab]: the node [lab] makes [l] replace [l'] at [ρ], by
      one of def:aenv-replacement's four productions: a [letloc] rule at
      [ρ] itself whose form's argument is [l'] (1), T-DataConstructor at
      [ρ] reading [l'] at its [A] premise (2), T-LetLoc-Advance-Tags or
      T-LetLoc-After (3), or T-DataConstructor (4), at a strict prefix of
      [ρ], their descendant-set update writing over [l'], the observation
      there before the update. [AReplaces t ρ] is [≺_A^ρ] in the tree [t];
      [AReplStar] its reflexive-transitive closure [⪯_A^ρ]. A replacement
      relates two locations through a producing rule occurrence: it is not
      constraint-chain reachability, and [l = l'] (a constructor writing
      back the entry it read) is a replacement, by a producing rule.
    - [StepFacts l lab]: the lemma's two bullets at the producing rule. A
      [letloc] replacement installs the bound atom, fresh for the rule's six
      inputs; a T-DataConstructor replacement installs the destination's
      atom, the destination in the input [N], the installed location not in
      the output [N], and, where it is not the destination (a strict
      prefix), no member of the output [N] at its position at all
      (lem:constructor-nursery-clear).
    - [Gen_A_step]: one edge of [◁] either threads the observation at [ρ]
      or crosses the one rule making one replacement there.
    - [lem_entry_follows_core], [lem_entry_follows]: from an observed
      location at [K] and [K ⪯ K'], an observed location at [K'] and some
      witnessing sequence ([EntryStep]) whose every step is produced by a
      rule whose input boundary stands after [K] and whose crossed edge ends
      at or before [K']. Clause completeness is not read.

    Observations are read at the root's [Θ]. Each node carries its own
    [Θ], which extends the root's ([theta_grows]); the rules' own readings
    of [A] are at the node's [Θ], which agrees with the root's at every
    region the root types. T-LetRegion's local region is fresh at the
    binding node: outside that node's [Θ], which extends the root's, so
    outside the root's [Θ] too, and never a region observed there. Its
    body is read at the extended [Θ[R ↦ τ]], where the region is typed;
    the insertion on entry and the erasure on exit leave every observation
    at the root's [Θ]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Decide Names Envs Results.Envs Deriv Results.Deriv
  Chains Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Flow Results.Flow Results.Nursery
  Results.OutputAtoms Results.ClaimFlow Results.NurseryClear.

(** ** The allocation environment at a boundary *)

Definition BA (t : rtree TLabel) (b : Bnd) : AEnv :=
  match nodeJ t (b_addr b) with Some (_, _, Ω, _, Ω') => ac_A (side_ctx (b_side b) Ω Ω') | None => ∅ end.

Lemma BA_at t p s sd Θ G Ω τ Ω' :
  subtree_at t p = Some s → JStat (tconcl s) = Some (Θ, G, Ω, τ, Ω') → BA t (MkBnd p sd) = ac_A (side_ctx sd Ω Ω').
Proof. intros Hs Hj. unfold BA. simpl. by rewrite (nodeJ_at t p s Hs), Hj. Qed.

Lemma BA_child t p s i k sd Θ G Ω τ Ω' :
  subtree_at t p = Some s → rkids s !! i = Some k → JStat (tconcl k) = Some (Θ, G, Ω, τ, Ω') →
  BA t (MkBnd (p ++ [i]) sd) = ac_A (side_ctx sd Ω Ω').
Proof. intros Hs Hk Hj. unfold BA. simpl. by rewrite (nodeJ_child t p s i k Hs Hk), Hj. Qed.

(** ** def:aenv-replacement *)

Section replacement.
  Context (DD : Decls).

  (** Productions 3 and 4: the rule at [loc_pos lb], a strict prefix of
      [ρ], its descendant-set update covering [ρ] with [lb]'s atom, over
      the observation [l'] there. *)
  Definition DeepRep (Θn : Theta) (A : AEnv) (lb : Loc) (ρ : Pos) (l' l : Loc) : Prop :=
    loc_atom lb = loc_atom l ∧ pos_region (loc_pos lb) = pos_region ρ ∧
    (∃ π1, π1 ≠ [] ∧ pos_path ρ = pos_path (loc_pos lb) ++ π1) ∧
    DescAt DD Θn (loc_pos lb) (pos_path ρ) ∧ ObsAt DD Θn A ρ (OLoc l').

  (** The node [lab] makes [l] replace [l'] at [ρ]. *)
  Definition RepBy (ρ : Pos) (l' l : Loc) (lab : TLabel) : Prop :=
    match lconcl lab with
    | JExp j =>
        match lrule lab, ej_e j with
        | RField, ELetLoc lb (LAdvField la _ _ _) _ => loc_pos lb = ρ ∧ loc_atom lb = loc_atom l ∧ la = l'
        | RTags _ _, ELetLoc lb (LAdvTags la _) _ =>
            (loc_pos lb = ρ ∧ loc_atom lb = loc_atom l ∧ la = l') ∨
            DeepRep (ej_theta j) (ac_A (ej_in j)) lb ρ l' l
        | RAfter, ELetLoc lb (LAfter ta) _ =>
            (loc_pos lb = ρ ∧ loc_atom lb = loc_atom l ∧ lty_loc ta = l') ∨
            DeepRep (ej_theta j) (ac_A (ej_in j)) lb ρ l' l
        | RData _ _ _, EData _ ld _ =>
            (loc_pos ld = ρ ∧ loc_atom ld = loc_atom l ∧ ObsAt DD (ej_theta j) (ac_A (ej_in j)) ρ (OLoc l')) ∨
            DeepRep (ej_theta j) (ac_A (ej_in j)) ld ρ l' l
        | _, _ => False
        end
    | _ => False
    end.

  (** [l' ≺_A^ρ l] in [t]. *)
  Definition AReplaces (t : rtree TLabel) (ρ : Pos) (l' l : Loc) : Prop :=
    loc_pos l = ρ ∧ loc_pos l' = ρ ∧ ∃ p lab, label_at t p = Some lab ∧ RepBy ρ l' l lab.

  (** [⪯_A^ρ]. *)
  Definition AReplStar (t : rtree TLabel) (ρ : Pos) : Loc → Loc → Prop := rtc (AReplaces t ρ).

  (** The two bullets, at the producing rule. *)
  Definition StepFacts (l : Loc) (lab : TLabel) : Prop :=
    match lconcl lab with
    | JExp j =>
        match lrule lab, ej_e j with
        | (RField | RTags _ _ | RAfter), ELetLoc lb _ _ =>
            loc_atom l = loc_atom lb ∧ FreshCtx (NAtom (loc_atom lb)) (ej_ty j) (ej_in j)
        | RData _ _ _, EData _ ld _ =>
            loc_atom l = loc_atom ld ∧ ld ∈ ac_N (ej_in j) ∧ l ∉ ac_N (ej_out j) ∧
            (l ≠ ld → ∀ x, x ∈ ac_N (ej_out j) → loc_pos x ≠ loc_pos l)
        | _, _ => False
        end
    | _ => False
    end.
End replacement.

(** ** Observations across [Θ] and the update operations *)

Section obs.
  Context (DD : Decls).

  (** An observation reads [Θ] only at its own region. *)
  Lemma Observe_theta Θ1 Θ2 A R π o : Θ1 !! R = Θ2 !! R → Observe DD Θ1 A R π o ↔ Observe DD Θ2 A R π o.
  Proof. intros H. unfold Observe. by rewrite H. Qed.

  Lemma Observe_theta_sub Θ1 Θ2 A R π o : Θ1 ⊆ Θ2 → Observe DD Θ1 A R π o → Θ2 !! R = Θ1 !! R.
  Proof. intros Hs (τR & HΘ & _). rewrite HΘ. by eapply lookup_weaken. Qed.

  Lemma Observe_loc_started Θ A R π l : Observe DD Θ A R π (OLoc l) → ∃ f, A !! R = Some (Started f).
  Proof. intros (τR & f & L & _ & _ & HA & _)%Observe_loc_iff. by exists f. Qed.

  Lemma Observe_loc_pos Θ A R π l : Observe DD Θ A R π (OLoc l) → loc_pos l = MkPos R π.
  Proof. intros (τR & f & L & _ & _ & _ & _ & ->)%Observe_loc_iff. done. Qed.

  Lemma opt_rel_Some_r (o : option AEnv) A' : opt_rel AEnvEq o (Some A') → ∃ A'', o = Some A'' ∧ AEnvEq A'' A'.
  Proof. destruct o as [A''|]; simpl; [eauto|done]. Qed.

  Lemma AEnvEq_sym A1 A2 : AEnvEq A1 A2 → AEnvEq A2 A1.
  Proof.
    intros H R. specialize (H R). destruct (A1 !! R) as [[|f]|], (A2 !! R) as [[|g]|]; simpl in *; try done;
      intros π; by rewrite H.
  Qed.

  (** A descendant-set update at [Rb.πb] with atom [L]: inside [Desc], the
      new observation; outside, the old one. *)
  Lemma desc_obs Θ A Rb πb L A' ρ l :
    a_desc DD Θ A Rb πb L = Some A' → ObsAt DD Θ A ρ (OLoc l) →
    (Rb = pos_region ρ ∧ DescAt DD Θ (MkPos Rb πb) (pos_path ρ) ∧ ObsAt DD Θ A' ρ (OLoc (MkLoc L ρ))) ∨
    (¬ (Rb = pos_region ρ ∧ DescAt DD Θ (MkPos Rb πb) (pos_path ρ)) ∧ ObsAt DD Θ A' ρ (OLoc l)).
  Proof.
    intros Hd Hl. unfold ObsAt in *. destruct ρ as [R π]. simpl in *.
    destruct (decide (Rb = R)) as [->|Hne].
    - destruct (decide (Desc DD (default (MkTy 0) (Θ !! R)) πb π)) as [HD|HD].
      + left. split; [done|]. pose proof (a_desc_observe_in (DD := DD) (Θ := Θ) A R πb L A' π Hd HD) as Ho.
        apply a_desc_Some in Hd as (τR & f & HΘ & _ & _ & _). split; [|exact Ho].
        exists τR. split; [done|]. simpl. by rewrite HΘ in HD.
      + right. split.
        * intros (_ & τR & HΘ & HD'). apply HD. simpl in HΘ. by rewrite HΘ.
        * by apply (a_desc_observe_out (DD := DD) (Θ := Θ) A R πb L A' π _ Hd HD).
    - right. split; [by intros []|]. apply (a_desc_other (DD := DD) (Θ := Θ) A Rb πb L A' _ _ _ Hd); [|done]. by intros ->.
  Qed.

  (** A point update at [Rb.πb]: there, the new observation; elsewhere, the
      old one. *)
  Lemma point_obs Θ A Rb πb L A' ρ l :
    a_point DD Θ A Rb πb L = Some A' → ObsAt DD Θ A ρ (OLoc l) →
    (MkPos Rb πb = ρ ∧ ObsAt DD Θ A' ρ (OLoc (MkLoc L ρ))) ∨ (MkPos Rb πb ≠ ρ ∧ ObsAt DD Θ A' ρ (OLoc l)).
  Proof.
    intros Hp Hl. unfold ObsAt in *. destruct ρ as [R π]. simpl in *.
    destruct (decide (Rb = R)) as [<-|Hne].
    - destruct (decide (πb = π)) as [<-|Hπ].
      + left. split; [done|]. exact (a_point_observe_at (DD := DD) (Θ := Θ) A Rb πb L A' Hp).
      + right. split; [congruence|]. by apply (a_point_observe_ne (DD := DD) (Θ := Θ) A Rb πb L A' π _ Hp).
    - right. split; [congruence|]. apply (a_point_other (DD := DD) (Θ := Θ) A Rb πb L A' R π _ Hp); [|done]. by intros ->.
  Qed.

  (** [Desc] at [ρb] reaching [ρ]: the path of [ρ] is [ρb]'s extended by a
      path of the type at [ρb]. *)
  Lemma DescAt_extend Θ ρb q τ : DescAt DD Θ ρb q → TyAt DD Θ ρb τ → ∃ πc, PathOf DD τ πc ∧ q = pos_path ρb ++ πc.
  Proof.
    intros (τR & HΘ & τ' & πc & Ht & Hp & ->) (τR' & HΘ' & Ht'). rewrite HΘ in HΘ'. injection HΘ' as <-.
    rewrite (TypeAt_functional _ _ _ _ Ht Ht') in Hp. by exists πc.
  Qed.
End obs.

(** ** One rule's write, at the root's [Θ] *)

Section rules.
  Context (DD : Decls).

  (** Passing [A] unchanged up to equality. *)
  Lemma pass_obs Θ A A' ρ o : AEnvEq A A' → ObsAt DD Θ A ρ o → ObsAt DD Θ A' ρ o.
  Proof. intros H. unfold ObsAt. by apply Observe_proper_1. Qed.

  (** T-DataConstructor: productions 2 and 4, at the node's [Θn]; the
      observation is read at [Θr], which agrees with [Θn] at [ρ]'s
      region. *)
  Lemma data_step Θr Θn τs Ls Ls' Γ Σ C A N U K ld args tt A' N' U' ρ l :
    Rule_Data DD τs Ls Ls' (MkEJ Θn (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K ld args) tt (MkAlCtx A' N' U')) →
    Θn !! pos_region ρ = Θr !! pos_region ρ → ObsAt DD Θr A ρ (OLoc l) →
    ObsAt DD Θr A' ρ (OLoc l) ∨
    ∃ l1, RepBy DD ρ l l1 (MkTLabel (RData τs Ls Ls')
            (JExp (MkEJ Θn (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K ld args) tt (MkAlCtx A' N' U')))) ∧
      StepFacts l1 (MkTLabel (RData τs Ls Ls')
            (JExp (MkEJ Θn (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K ld args) tt (MkAlCtx A' N' U')))) ∧
      loc_pos l1 = ρ ∧ ObsAt DD Θr A' ρ (OLoc l1).
  Proof.
    intros Hr HΘ Hl. unfold ObsAt in Hl |- *. rewrite <-(Observe_theta DD _ _ _ _ _ _ HΘ) in Hl.
    pose proof Hr as Hr'. simpl in Hr'.
    destruct Hr' as (_ & _ & HT & _ & _ & _ & _ & _ & _ & HlN & _ & _ & _ & _ & _ & _ & _ & HAd & HN' & _).
    destruct (opt_rel_Some_r _ _ HAd) as (A'' & Hd & HEq).
    destruct ld as [Ld ρb]. simpl in HT, HlN, HAd, HN'.
    destruct (desc_obs DD Θn A (pos_region ρb) (pos_path ρb) Ld A'' ρ l Hd Hl) as [(Hreg & HD & Hnew)|(_ & Hold)].
    - right. exists (MkLoc Ld ρ).
      assert (Hρb : MkPos (pos_region ρb) (pos_path ρb) = ρb) by (by destruct ρb). rewrite Hρb in HD.
      destruct (DescAt_extend DD Θn ρb (pos_path ρ) _ HD HT) as (πc & Hπc & Hpath).
      assert (Hρ : ρ = pos_extend ρb πc) by (destruct ρ, ρb; unfold pos_extend; simpl in *; by subst).
      split_and!.
      + simpl. destruct (decide (πc = [])) as [->|Hne].
        * left. split_and!; [|done|done]. rewrite Hρ. destruct ρb. unfold pos_extend. simpl. by rewrite app_nil_r.
        * right. split_and!; [done|done|by exists πc|done|done].
      + simpl. split_and!; [done|done| |].
        * destruct (decide (MkLoc Ld ρ = MkLoc Ld ρb)) as [Heq|Hne].
          -- rewrite Heq. intros Hx. apply HN' in Hx as (_ & Hx & _). by apply Hx.
          -- assert (Hπ : πc ≠ []) by (intros ->; apply Hne; rewrite Hρ; destruct ρb; unfold pos_extend; simpl;
               by rewrite app_nil_r).
             intros Hx. exact (lem_constructor_nursery_clear DD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr HT Hπc Hπ Hx
               ltac:(by rewrite Hρ)).
        * intros Hne x Hx. simpl. rewrite Hρ.
          assert (Hπ : πc ≠ []) by (intros ->; apply Hne; rewrite Hρ; destruct ρb; unfold pos_extend; simpl;
            by rewrite app_nil_r).
          exact (lem_constructor_nursery_clear DD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr HT Hπc Hπ Hx).
      + done.
      + apply (Observe_theta DD Θn Θr _ _ _ _ HΘ), (Observe_proper_1 _ _ _ _ _ HEq). destruct ρ. exact Hnew.
    - left. apply (Observe_theta DD Θn Θr _ _ _ _ HΘ). exact (Observe_proper_1 _ _ _ _ _ HEq Hold).
  Qed.

  (** T-LetLoc-Advance-Tags: productions 1 and 3. *)
  Lemma tags_step Θr Θn τs L0 Γ Σ C A N U lb la K e tt Ω' Ac ρ l :
    Rule_Tags DD τs L0 (MkEJ Θn (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc lb (LAdvTags la K) e) tt Ω') →
    opt_rel AEnvEq (a_desc DD Θn A (pos_region (loc_pos lb)) (pos_path (loc_pos lb)) (loc_atom lb)) (Some Ac) →
    Θn !! pos_region ρ = Θr !! pos_region ρ → ObsAt DD Θr A ρ (OLoc l) →
    ObsAt DD Θr Ac ρ (OLoc l) ∨
    ∃ l1, RepBy DD ρ l l1 (MkTLabel (RTags τs L0)
            (JExp (MkEJ Θn (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc lb (LAdvTags la K) e) tt Ω'))) ∧
      StepFacts l1 (MkTLabel (RTags τs L0)
            (JExp (MkEJ Θn (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc lb (LAdvTags la K) e) tt Ω'))) ∧
      loc_pos l1 = ρ ∧ ObsAt DD Θr Ac ρ (OLoc l1).
  Proof.
    intros Hr HAd HΘ Hl. unfold ObsAt in Hl |- *. rewrite <-(Observe_theta DD _ _ _ _ _ _ HΘ) in Hl.
    simpl in Hr. destruct Hr as (Hpa & Hoa & _ & _ & _ & _ & Hfr & _).
    destruct (opt_rel_Some_r _ _ HAd) as (A'' & Hd & HEq).
    destruct (desc_obs DD Θn A _ _ _ A'' ρ l Hd Hl) as [(Hreg & HD & Hnew)|(_ & Hold)].
    - right. exists (MkLoc (loc_atom lb) ρ).
      assert (Hρb : MkPos (pos_region (loc_pos lb)) (pos_path (loc_pos lb)) = loc_pos lb) by (by destruct (loc_pos lb)).
      rewrite Hρb in HD. pose proof HD as (τR & HΘb & τ' & πc & _ & _ & Hpath).
      split_and!.
      + simpl. destruct (decide (πc = [])) as [->|Hne].
        * left. split_and!; [|done|].
          -- destruct ρ, lb as [? []]. simpl in *. rewrite app_nil_r in Hpath. by subst.
          -- assert (Heq : loc_pos lb = ρ) by (destruct ρ, lb as [? []]; simpl in *; rewrite app_nil_r in Hpath; by subst).
             unfold ObsAt in Hoa. rewrite Heq in Hoa. pose proof (Observe_functional _ _ _ _ _ Hoa Hl) as Ho.
             by injection Ho.
        * right. split_and!; [done|done|by exists πc|done|done].
      + simpl. split; [done|exact Hfr].
      + done.
      + apply (Observe_theta DD Θn Θr _ _ _ _ HΘ), (Observe_proper_1 _ _ _ _ _ HEq). destruct ρ. exact Hnew.
    - left. apply (Observe_theta DD Θn Θr _ _ _ _ HΘ). exact (Observe_proper_1 _ _ _ _ _ HEq Hold).
  Qed.

  (** T-LetLoc-After: productions 1 and 3. *)
  Lemma after_step Θr Θn Γ Σ C A N U lb ta e tt Ω' Ac ρ l :
    Rule_After DD (MkEJ Θn (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc lb (LAfter ta) e) tt Ω') →
    opt_rel AEnvEq (a_desc DD Θn A (pos_region (loc_pos lb)) (pos_path (loc_pos lb)) (loc_atom lb)) (Some Ac) →
    Θn !! pos_region ρ = Θr !! pos_region ρ → ObsAt DD Θr A ρ (OLoc l) →
    ObsAt DD Θr Ac ρ (OLoc l) ∨
    ∃ l1, RepBy DD ρ l l1 (MkTLabel RAfter
            (JExp (MkEJ Θn (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc lb (LAfter ta) e) tt Ω'))) ∧
      StepFacts l1 (MkTLabel RAfter
            (JExp (MkEJ Θn (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc lb (LAfter ta) e) tt Ω'))) ∧
      loc_pos l1 = ρ ∧ ObsAt DD Θr Ac ρ (OLoc l1).
  Proof.
    intros Hr HAd HΘ Hl. unfold ObsAt in Hl |- *. rewrite <-(Observe_theta DD _ _ _ _ _ _ HΘ) in Hl.
    simpl in Hr. destruct Hr as (Hpa & Hoa & _ & _ & _ & _ & _ & _ & Hfr & _).
    destruct (opt_rel_Some_r _ _ HAd) as (A'' & Hd & HEq).
    destruct (desc_obs DD Θn A _ _ _ A'' ρ l Hd Hl) as [(Hreg & HD & Hnew)|(_ & Hold)].
    - right. exists (MkLoc (loc_atom lb) ρ).
      assert (Hρb : MkPos (pos_region (loc_pos lb)) (pos_path (loc_pos lb)) = loc_pos lb) by (by destruct (loc_pos lb)).
      rewrite Hρb in HD. pose proof HD as (τR & HΘb & τ' & πc & _ & _ & Hpath).
      split_and!.
      + simpl. destruct (decide (πc = [])) as [->|Hne].
        * left. split_and!; [|done|].
          -- destruct ρ, lb as [? []]. simpl in *. rewrite app_nil_r in Hpath. by subst.
          -- assert (Heq : loc_pos lb = ρ) by (destruct ρ, lb as [? []]; simpl in *; rewrite app_nil_r in Hpath; by subst).
             unfold ObsAt in Hoa. rewrite Heq in Hoa. pose proof (Observe_functional _ _ _ _ _ Hoa Hl) as Ho.
             by injection Ho.
        * right. split_and!; [done|done|by exists πc|done|done].
      + simpl. split; [done|exact Hfr].
      + done.
      + apply (Observe_theta DD Θn Θr _ _ _ _ HΘ), (Observe_proper_1 _ _ _ _ _ HEq). destruct ρ. exact Hnew.
    - left. apply (Observe_theta DD Θn Θr _ _ _ _ HΘ). exact (Observe_proper_1 _ _ _ _ _ HEq Hold).
  Qed.

  (** T-LetLoc-Advance-Field: production 1. *)
  Lemma field_step Θr Θn Γ Σ C A N U lb la K jj t0 e tt Ω' Ac ρ l :
    Rule_Field DD (MkEJ Θn (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc lb (LAdvField la K jj t0) e) tt Ω') →
    opt_rel AEnvEq (a_point DD Θn A (pos_region (loc_pos lb)) (pos_path (loc_pos lb)) (loc_atom lb)) (Some Ac) →
    Θn !! pos_region ρ = Θr !! pos_region ρ → ObsAt DD Θr A ρ (OLoc l) →
    ObsAt DD Θr Ac ρ (OLoc l) ∨
    ∃ l1, RepBy DD ρ l l1 (MkTLabel RField
            (JExp (MkEJ Θn (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc lb (LAdvField la K jj t0) e) tt Ω'))) ∧
      StepFacts l1 (MkTLabel RField
            (JExp (MkEJ Θn (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc lb (LAdvField la K jj t0) e) tt Ω'))) ∧
      loc_pos l1 = ρ ∧ ObsAt DD Θr Ac ρ (OLoc l1).
  Proof.
    intros Hr HAd HΘ Hl. unfold ObsAt in Hl |- *. rewrite <-(Observe_theta DD _ _ _ _ _ _ HΘ) in Hl.
    simpl in Hr. destruct Hr as (Hpa & _ & Hoa & _ & _ & _ & _ & _ & Hfr & _).
    destruct (opt_rel_Some_r _ _ HAd) as (A'' & Hd & HEq).
    destruct (point_obs DD Θn A _ _ _ A'' ρ l Hd Hl) as [(Heq & Hnew)|(_ & Hold)].
    - right. exists (MkLoc (loc_atom lb) ρ).
      assert (Hρb : loc_pos lb = ρ) by (rewrite <-Heq; by destruct (loc_pos lb)).
      split_and!.
      + simpl. split_and!; [done|done|]. unfold ObsAt in Hoa. rewrite Hρb in Hoa.
        pose proof (Observe_functional _ _ _ _ _ Hoa Hl) as Ho. by injection Ho.
      + simpl. split; [done|exact Hfr].
      + done.
      + apply (Observe_theta DD Θn Θr _ _ _ _ HΘ). by apply (Observe_proper_1 _ _ _ _ _ HEq).
    - left. apply (Observe_theta DD Θn Θr _ _ _ _ HΘ). exact (Observe_proper_1 _ _ _ _ _ HEq Hold).
  Qed.
End rules.

(** ** One edge of [◁] *)

Local Tactic Notation "body_prem" hyp(Hvs) uconstr(adeq) :=
  apply adeq in Hvs as (Hrule & k & -> & _ & Hp);
  first [apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & HAk & HNk & HUk & HOk)
        |apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & HAk & HNk & HUk & HOk)].

Section astep.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma AlCtxEq_A O1 O2 : AlCtxEq O1 O2 → AEnvEq (ac_A O1) (ac_A O2).
  Proof. by intros (? & _ & _). Qed.

  (** One edge of [◁]: the observation at [ρ], read at the root's [Θ],
      is threaded unchanged, or the edge leaves the input of the one rule
      making one replacement there, with its side facts. *)
  Theorem Gen_A_step t b1 b2 ρ lo :
    TValid DD FD t → IsExpOrPat (tconcl t) → Gen t b1 b2 →
    ObsAt DD (judg_theta (tconcl t)) (BA t b1) ρ (OLoc lo) →
    ObsAt DD (judg_theta (tconcl t)) (BA t b2) ρ (OLoc lo) ∨
    ∃ p lab l1, label_at t p = Some lab ∧ b1 = MkBnd p SIn ∧ RepBy DD ρ lo l1 lab ∧ StepFacts l1 lab ∧
      loc_pos l1 = ρ ∧ ObsAt DD (judg_theta (tconcl t)) (BA t b2) ρ (OLoc l1).
  Proof.
    intros Hv HE Hg Hl. set (Θr := judg_theta (tconcl t)) in *.
    destruct Hg as [p r Hr Hos Hb|p r Hr Hbr Hb Hb0|p r Hr Hbr Hb Hb0|p Hr Hb Hb0|p Hr Hb0 Hb1|p Hr Hb Hb1
      |p i Hr Hi Hb Hbi|p i Hr Hi Hb Hbi];
      destruct (rname_at_Some _ _ _ Hr) as (s & Hs & Hrn); pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs;
      assert (HΘs : Θr ⊆ judg_theta (tconcl s))
        by (apply (theta_grows (DD := DD) (FD := FD) t p (rlabel s) Hv HE); unfold label_at; by rewrite Hs);
      destruct s as [lab ks].
    - (* a one-step node *)
      shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hos); simpl in HΘs.
      + destruct j as [Θ0 [Γ Σ C] Ω0 e τ0 Ω1]. apply adequacy_Var in Hvs as [Hr' _].
        destruct e as [[z|l']| | | | | |]; try done. destruct Hr' as (_ & _ & _ & HO).
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hl. rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl).
        left. apply (pass_obs DD _ (ac_A Ω0)); [apply AEnvEq_sym, (AlCtxEq_A _ _ HO)|done].
      + destruct j as [Θ0 [Γ Σ C] Ω0 e τ0 Ω1]. apply adequacy_ConcLoc in Hvs as [Hr' _].
        destruct e as [[z|l']| | | | | |]; try done. destruct Hr' as (_ & _ & _ & HO).
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hl. rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl).
        left. apply (pass_obs DD _ (ac_A Ω0)); [apply AEnvEq_sym, (AlCtxEq_A _ _ HO)|done].
      + destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
        apply adequacy_App in Hvs as (Hr' & _). simpl in Hr'.
        destruct Hr' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _).
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hl. rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl).
        left. simpl in *. apply (pass_obs DD _ A); [by apply AEnvEq_sym|done].
      + destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
        apply adequacy_Data in Hvs as (Hr' & _).
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hl. rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl).
        simpl in Hl |- *.
        assert (HΘ : Θ0 !! pos_region ρ = Θr !! pos_region ρ) by (eapply Observe_theta_sub; [exact HΘs|exact Hl]).
        destruct (data_step DD Θr Θ0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ lo Hr' HΘ Hl) as [H|(l1 & H1 & H2 & H3 & H4)];
          [by left|right].
        exists p; eexists; exists l1. split_and!; [unfold label_at; rewrite Hs; reflexivity|done|exact H1|exact H2|done|done].
    - (* into a body *)
      shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr); simpl in HΘs.
      + (* T-Pattern *)
        body_prem Hvs adequacy_Pattern. left.
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hl.
        rewrite (BA_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)). simpl in *.
        apply (pass_obs DD _ (ac_A Ω0)); [by apply AEnvEq_sym|done].
      + (* T-LetLoc-Start: another region *)
        body_prem Hvs adequacy_Start. left.
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hl.
        rewrite (BA_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)). simpl in *.
        destruct Hrule as (_ & Hphi & _). destruct (opt_rel_Some_r _ _ HAk) as (A'' & Hd & HEq).
        apply (pass_obs DD _ A''); [done|]. unfold ObsAt in *.
        apply a_start_Some in Hd as (τR & _ & ->). apply (Observe_same_entry (DD := DD) (Θ := Θr) A); [|done].
        rewrite lookup_insert_ne; [done|]. intros HR.
        apply Observe_phi_iff in Hphi as (Hu & _). destruct (Observe_loc_started DD _ _ _ _ _ Hl) as (f & Hf).
        simpl in Hu. rewrite HR in Hu. rewrite Hu in Hf. discriminate.
      + (* T-LetLoc-Advance-Tags *)
        body_prem Hvs adequacy_Tags.
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hl.
        rewrite (BA_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)). simpl in Hl |- *.
        assert (HΘ : Θ0 !! pos_region ρ = Θr !! pos_region ρ) by (eapply Observe_theta_sub; [exact HΘs|exact Hl]).
        destruct (tags_step DD Θr Θ0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ lo Hrule HAk HΘ Hl) as [H|(l1 & H1 & H2 & H3 & H4)];
          [by left|right].
        exists p; eexists; exists l1. split_and!; [unfold label_at; rewrite Hs; reflexivity|done|exact H1|exact H2|done|done].
      + (* T-LetLoc-Advance-Field *)
        body_prem Hvs adequacy_Field.
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hl.
        rewrite (BA_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)). simpl in Hl |- *.
        assert (HΘ : Θ0 !! pos_region ρ = Θr !! pos_region ρ) by (eapply Observe_theta_sub; [exact HΘs|exact Hl]).
        destruct (field_step DD Θr Θ0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ lo Hrule HAk HΘ Hl) as [H|(l1 & H1 & H2 & H3 & H4)];
          [by left|right].
        exists p; eexists; exists l1. split_and!; [unfold label_at; rewrite Hs; reflexivity|done|exact H1|exact H2|done|done].
      + (* T-LetLoc-After *)
        body_prem Hvs adequacy_After.
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hl.
        rewrite (BA_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)). simpl in Hl |- *.
        assert (HΘ : Θ0 !! pos_region ρ = Θr !! pos_region ρ) by (eapply Observe_theta_sub; [exact HΘs|exact Hl]).
        destruct (after_step DD Θr Θ0 _ _ _ _ _ _ _ _ _ _ _ _ ρ lo Hrule HAk HΘ Hl) as [H|(l1 & H1 & H2 & H3 & H4)];
          [by left|right].
        exists p; eexists; exists l1. split_and!; [unfold label_at; rewrite Hs; reflexivity|done|exact H1|exact H2|done|done].
      + (* T-LetRegion: insertion of a region fresh at the node (outside its Θ and the root's) *)
        destruct Ω1 as [A1 N1 U1]. body_prem Hvs adequacy_LetRegion. left.
        rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hl.
        rewrite (BA_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)). simpl in *.
        destruct Hrule as (HR & _). destruct (opt_rel_Some_r _ _ HAk) as (A'' & Hd & HEq).
        apply (pass_obs DD _ A''); [done|]. unfold ObsAt in *.
        apply (a_insert_other (DD := DD) (Θ := Θr) A R A'' _ _ _ Hd); [|done].
        intros HRe. pose proof (Observe_theta_sub DD _ _ _ _ _ _ HΘs Hl) as HΘ. rewrite HRe, HR in HΘ.
        destruct Hl as (τR & HΘr & _). congruence.
    - (* out of a body *)
      shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr); simpl in HΘs; left.
      6: { (* T-LetRegion: erasure of that region, outside the node's Θ and the root's *)
        destruct Ω1 as [A' N' U']. body_prem Hvs adequacy_LetRegion. destruct HOk as (HA2 & _ & _).
        rewrite (BA_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hl.
        rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl). simpl in *.
        destruct Hrule as (HR & _ & _ & _ & _ & HA' & _).
        apply (pass_obs DD _ (a_remove A2 R)); [by apply AEnvEq_sym|]. unfold ObsAt in *.
        apply (a_remove_other (DD := DD) (Θ := Θr) A2 R).
        - intros HRe. destruct Hl as (τR & HΘr & _). pose proof (lookup_weaken _ _ _ _ HΘr HΘs) as H. rewrite HRe, HR in H.
          done.
        - by apply (Observe_proper_1 _ _ _ _ _ HA2). }
      1: body_prem Hvs adequacy_Pattern. 2: body_prem Hvs adequacy_Start. 3: body_prem Hvs adequacy_Tags.
      4: body_prem Hvs adequacy_Field. 5: body_prem Hvs adequacy_After.
      all: rewrite (BA_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hl;
        rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl); simpl in *;
        exact (pass_obs DD _ _ _ _ _ (AEnvEq_sym _ _ (AlCtxEq_A _ _ HOk)) Hl).
    - (* T-Let: into the first premise *)
      left. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & _).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & HAk & _ & _ & _).
      rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hl.
      rewrite (BA_child t p _ 0 k0 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)). simpl in *.
      apply (pass_obs DD _ (ac_A Ω0)); [by apply AEnvEq_sym|done].
    - (* T-Let: from the first premise to the second *)
      left. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & H1).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HO0).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & HA1 & _ & _ & _).
      rewrite (BA_child t p _ 0 k0 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hl.
      rewrite (BA_child t p _ 1 k1 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)). simpl in *.
      apply (pass_obs DD _ (ac_A mid)); [by apply AEnvEq_sym|exact (pass_obs DD _ _ _ _ _ (AEnvEq_sym _ _ (AlCtxEq_A _ _ HO0)) Hl)].
    - (* T-Let: the second premise's output *)
      left. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & _ & H1).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & _ & _ & _ & HO1).
      rewrite (BA_child t p _ 1 k1 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)) in Hl.
      rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl). simpl in *.
      exact (pass_obs DD _ _ _ _ _ (AEnvEq_sym _ _ (AlCtxEq_A _ _ HO1)) Hl).
    - (* T-Case: into a clause *)
      left. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & HAk & _ & _ & _).
      rewrite (BA_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hl.
      rewrite (BA_child t p _ (S i) k SIn _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)). simpl in *.
      apply (pass_obs DD _ (ac_A Ω0)); [by apply AEnvEq_sym|done].
    - (* T-Case: a clause's output *)
      left. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HOk).
      rewrite (BA_child t p _ (S i) k SOut _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)) in Hl.
      rewrite (BA_at t p _ SOut _ _ _ _ _ Hs eq_refl). simpl in *.
      exact (pass_obs DD _ _ _ _ _ (AEnvEq_sym _ _ (AlCtxEq_A _ _ HOk)) Hl).
  Qed.
End astep.

(** ** lem:entry-follows *)

Section follows.
  Context {DD : Decls} {FD : list FunDecl}.

  (** One replacement of the witnessing sequence: produced by the rule at
      [p], whose input boundary stands at or after [K] and whose crossed
      edge [In(p) ◁ v] ends at or before [K'], with its side facts. *)
  Definition EntryStep (t : rtree TLabel) (K K' : Bnd) (ρ : Pos) (l' l : Loc) : Prop :=
    loc_pos l = ρ ∧ loc_pos l' = ρ ∧
    ∃ p lab v, label_at t p = Some lab ∧ RepBy DD ρ l' l lab ∧ StepFacts l lab ∧
      Flow t K (MkBnd p SIn) ∧ Gen t (MkBnd p SIn) v ∧ Flow t v K'.

  Lemma EntryStep_AReplaces t K K' ρ l' l : EntryStep t K K' ρ l' l → AReplaces DD t ρ l' l.
  Proof. intros (H1 & H2 & p & lab & v & Hl & Hr & _). split_and!; [done|done|]. by exists p, lab. Qed.

  Lemma ObsAt_loc_pos Θ A ρ l : ObsAt DD Θ A ρ (OLoc l) → loc_pos l = ρ.
  Proof. intros H. rewrite (Observe_loc_pos DD _ _ _ _ _ H). by destruct ρ. Qed.

  (** The core: no clause completeness. *)
  Theorem lem_entry_follows_core t K K' ρ l :
    TValid DD FD t → IsExpOrPat (tconcl t) → Flow t K K' →
    ObsAt DD (judg_theta (tconcl t)) (BA t K) ρ (OLoc l) →
    ∃ l', ObsAt DD (judg_theta (tconcl t)) (BA t K') ρ (OLoc l') ∧
      rtc (EntryStep t K K' ρ) l l' ∧ AReplStar DD t ρ l l'.
  Proof.
    intros Hv HE (HK & HK' & Hr) Hl.
    cut (∃ l', ObsAt DD (judg_theta (tconcl t)) (BA t K') ρ (OLoc l') ∧ rtc (EntryStep t K K' ρ) l l').
    { intros (l' & Ho & Hs). exists l'. split_and!; [done|done|]. eapply rtc_subrel; [|exact Hs].
      intros x y. apply EntryStep_AReplaces. }
    revert K' Hr HK'.
    refine (rtc_ind_r (λ z, BndIn t z → ∃ l', ObsAt DD (judg_theta (tconcl t)) (BA t z) ρ (OLoc l') ∧
              rtc (EntryStep t K z ρ) l l') K _ _).
    - intros _. exists l. split; [done|apply rtc_refl].
    - intros y z Hr Hg IH Hz. destruct (Gen_BndIn _ _ _ Hg) as [Hy _].
      destruct (IH Hy) as (l1 & Ho1 & Hs1).
      assert (Hmono : ∀ x x', EntryStep t K y ρ x x' → EntryStep t K z ρ x x').
      { intros x x' (Ha & Hb & p & lab & v & H1 & H2 & H3 & H4 & H5 & H6). split_and!; [done|done|].
        exists p, lab, v. split_and!; try done. exact (Flow_Gen_r _ _ _ _ H6 Hg). }
      destruct (Gen_A_step (DD := DD) (FD := FD) t y z ρ l1 Hv HE Hg Ho1)
        as [Ho2|(p & lab & l2 & Hlab & -> & Hrep & Hsf & Hp2 & Ho2)].
      + exists l1. split; [done|]. eapply rtc_subrel; [exact Hmono|exact Hs1].
      + exists l2. split; [done|]. eapply rtc_r; [eapply rtc_subrel; [exact Hmono|exact Hs1]|].
        split_and!; [done|exact (ObsAt_loc_pos _ _ _ _ Ho1)|].
        exists p, lab, z. split_and!; try done.
  Qed.

  (** lem:entry-follows, as stated: a clause-complete derivation of the
      expression judgment or of T-Pattern's clause judgment, [K ⪯ K'],
      [A] at [K] holding [E] at [R.π], both readings at the derivation's
      [Θ]: [A] at [K'] holds some [E'] at [R.π], and some witnessing
      sequence from [E] to [E'], each replacement produced by a rule
      standing between [K] and [K'], with the two bullets' side facts
      ([StepFacts]); in particular [E ⪯_A^{R.π} E']. Clause completeness
      is not read. *)
  Theorem lem_entry_follows t K K' ρ E :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → Flow t K K' →
    ObsAt DD (judg_theta (tconcl t)) (BA t K) ρ (OLoc E) →
    ∃ E', ObsAt DD (judg_theta (tconcl t)) (BA t K') ρ (OLoc E') ∧
      rtc (EntryStep t K K' ρ) E E' ∧ AReplStar DD t ρ E E'.
  Proof.
    intros Hv _ HE Hf Ho. apply (lem_entry_follows_core t K K' ρ E Hv); [|done|done].
    destruct (tconcl t); done.
  Qed.
End follows.

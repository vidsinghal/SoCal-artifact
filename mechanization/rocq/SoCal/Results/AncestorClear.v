(** * lem:ancestor-clear: the ancestor member-boundary bound

    The Rocq counterpart of Lean's [lem_ancestor_clear] and
    [ancestor_entry] ([Results/AncestorClear.lean]).

    The setting is lem:constructor-claim-below's ([Results.ConstructorClaimBelow],
    section [ccb], copied): lem:claim-descends's, read at the root input
    only — clause-complete [t], its input [A] and [M] of their sorts, store
    well-formedness at [t]'s **own input** components (never at an interior
    node), binder uniqueness, output [U] at [ε], [A] holding a location at
    [R.ε] ([E0]) — with a T-DataConstructor [J] of [t] at [pJ] whose [C],
    [A] (pointwise), [N] and [U] are the root's, at destination [L^{R.π}].
    The TeX's [π ≠ ε] follows from [α ≠ ε] below.

    Three things are kept apart: a proper prefix position [ρ_q] with
    [ρ_q.α = R.π] ([α ≠ ε]); the field projection along [α]
    ([proj · α], composed from one-key projections); and same-position
    predecessor chains (lem:claim-descends's self-recursive sequence, used
    only inside that lemma).

    Exports.
    - [ac_node_theta]: every T-DataConstructor node of [t] (in particular
      each [K_i] the descent produces) has its [Θ] agreeing with the
      root's at [R].
    - [ancestor_entry c]: the source's induction invariant, at every proper
      prefix [ρ_q]: [E = A(ρ_q) ∈ N], [M(E)↓α] exhibited with root index
      [≤ idx c], and a T-DataConstructor on the branch at a destination
      [L_z^{ρ_q} ∈ N]. Base: lem:claim-descends at [J] (closing conclusion,
      one key; the indices decrease from [c]'s). Step: lem:claim-descends at
      the constructor one position below; swf:member-front at that position
      with entry [E'] and member [L_z^{ρ_q.κ} ∈ N] (boundary [M(·)],
      def:memberboundary's pending case; frontier [M(E')], def:front's
      pending case); [M(E)↓κ = M(L_z^{ρ_q.κ})] and [proj_one] compose.
    - [ancestor_clear_core c]: at a member [L_x^{ρ_q} ∈ N ∪ U] at which [M]
      is defined: the entry, its unique frontier [M(E)] and [M(E)↓α];
      [L_x]'s resolution; a member boundary; and at **every** member
      boundary [cb] (the relation [MemBoundary]), [cb↓α] exhibited with root
      index [≤ idx c]. Indices are read in [S(R.π)].
    - [ancestor_clear_pending], [ancestor_clear_consumable]: the two
      readings separately — every [M(L_x)] for a pending member, every
      [EndOf(L_x)] (over [S]) for a consumable one; [M] defined is derived.
    - [lem_ancestor_clear]: source-facing: the destination's resolution
      [⟨i⟩CF] exhibited and unique ([chain_walk_dest]), and the bound by [i].

    Not assumed: store well-formedness at an interior node, [Θ_J = Θ],
    readiness, restoration, a default cursor or index. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Deriv Typing Results.Typing Admission Alloc Results.Alloc StoreWF
  Results.StoreWF Flow Results.ClaimDescends Results.ClaimDescendsFull Results.ChainWalk Results.ChainForward
  Results.OutputAtoms Results.ClaimFlow Results.EntryFollows Results.ConstructorClaimBelow Results.ParentNodeClear.

(** A type at an extended position splits at the prefix. *)
Lemma ac_split_ty {DD} Θ ρ1 α τ : TyAt DD Θ (pos_extend ρ1 α) τ →
  ∃ τ1, TyAt DD Θ ρ1 τ1 ∧ TypeAt DD τ1 α τ ∧ PathOf DD τ1 α.
Proof.
  intros (τR & HΘ & Ht). destruct ρ1 as [R π]. unfold pos_extend in *. simpl in *.
  destruct (TypeAt_app_inv _ _ _ _ Ht) as (τ1 & H1 & H2). exists τ1. split_and!; [by exists τR|done|].
  by eapply TypeAt_PathOf.
Qed.

Lemma ac_pos_eta ρ : MkPos (pos_region ρ) (pos_path ρ) = ρ.
Proof. by destruct ρ. Qed.

Lemma ac_region_extend ρ α : pos_region (pos_extend ρ α) = pos_region ρ.
Proof. by destruct ρ. Qed.

Section ac.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ̂ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω')).
  Context (St : Store) (M : MEnv) (Lb : Atom) (Rb : Region).
  Context (Hwf : WfDecl DD) (Hwl : WLog (AllocPos DD Θ M) St) (Hsort : AOfSort DD Θ (ac_A Ω)) (HM : MWF DD Θ M)
    (Hswf : StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St)
    (Hsb : SinglyBoundAgainst e FD Lb Rb) (Hout : ∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []).
  Context (pJ : NodeAddr) (τs : list Ty) (Ls Ls' : list Atom) (ΘJ : Theta) (GJ : TyCtx) (ΩJ : AlCtx)
    (K : Con) (l : Loc) (args : list Val) (tJ : LTy) (ΩJ' : AlCtx).
  Context (HJ : label_at t pJ = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ ΘJ GJ ΩJ (EData K l args) tJ ΩJ'))))
    (HCJ : tc_C GJ = tc_C G) (HAJ : AEnvEq (ac_A ΩJ) (ac_A Ω)) (HNJ : ac_N ΩJ = ac_N Ω) (HUJ : ac_U ΩJ = ac_U Ω).
  Context (E0 : Loc) (HE0 : Observe DD Θ (ac_A Ω) (pos_region (loc_pos l)) [] (OLoc E0)).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation N := (ac_N Ω).
  Local Notation U := (ac_U Ω).

  Lemma ac_nur : Nursery DD Θ St M N. Proof. apply Hswf. Qed.
  Lemma ac_walk : ClaimsWalk DD Θ St M U. Proof. apply Hswf. Qed.
  Lemma ac_mf : MemberFront DD Θ St (ac_A Ω) M N U. Proof. apply Hswf. Qed.

  Lemma ac_dest : DestAt (DD := DD) t pJ l.
  Proof. exact (pnc_destat t pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ (cw_rule t Hv pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ)). Qed.

  Lemma ac_lN : l ∈ N.
  Proof. by destruct (cw_facts t Θ G Ω e τ̂ Ω' Hv Hc St M ac_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ)
    as (_ & _ & _ & _ & _ & _ & _ & ? & _). Qed.

  (** Every node of [t] has its [Θ] agreeing with the root's at [R]; in
      particular every T-DataConstructor the descent selects. *)
  Lemma ac_node_theta c lab : label_at t c = Some lab → judg_theta (lconcl lab) !! pos_region ρ = Θ !! pos_region ρ.
  Proof.
    intros Hl. assert (HEP : IsExpOrPat (tconcl t)) by (by rewrite Hc).
    pose proof (theta_grows (DD := DD) (FD := FD) t c lab Hv HEP Hl) as Hsub. rewrite Hc in Hsub.
    exact (Observe_theta_sub DD _ _ _ _ _ _ Hsub HE0).
  Qed.

  Lemma ac_dest_theta c d : DestAt (DD := DD) t c d →
    ∃ lab, label_at t c = Some lab ∧ judg_theta (lconcl lab) !! pos_region ρ = Θ !! pos_region ρ.
  Proof.
    intros (τs2 & Ls2 & Ls2' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K2 & args2 & tc & Ac' & Nc' & Uc' & Hl & _).
    eexists. split; [exact Hl|]. exact (ac_node_theta c _ Hl).
  Qed.

  (** [E ∈ N]: its frontier is its resolution, and only that. *)
  Lemma ac_front_pending E cE : E ∈ N → MRes DD Θ M E cE →
    Front DD Θ St M N E cE ∧ ∀ cf, Front DD Θ St M N E cf → cf = cE.
  Proof.
    intros HEN HcE. split.
    - exists cE. split; [done|]. right. split; [by left|done].
    - intros cf (c0 & Hc0 & [[Hn _]|[_ ->]]); [done|]. exact (MRes_functional _ _ _ _ (proj2 HM) Hc0 HcE).
  Qed.

  (** ** The induction *)

  Theorem ancestor_entry c Sb :
    Branch t Sb → MkBnd pJ SIn ∈ Sb → MRes DD Θ M l c →
    ∀ α, α ≠ [] → ∀ ρq, pos_extend ρq α = ρ →
      ∃ E cE cα, ObsAt DD Θ (ac_A Ω) ρq (OLoc E) ∧ E ∈ N ∧ MRes DD Θ M E cE ∧
        proj cE α = Some cα ∧ cur_idx cα ≤ cur_idx c ∧
        ∃ cz z, DestAt (DD := DD) t cz (MkLoc z ρq) ∧ MkBnd cz SIn ∈ Sb ∧ MkLoc z ρq ∈ N.
  Proof.
    intros HS HJS Hcl. pose proof (proj2 HM) as Hu.
    induction α as [|κ α' IH]; intros Hne ρq Hq; [done|].
    assert (HE0' : Observe DD Θ (ac_A Ω) (pos_region ρq) [] (OLoc E0)).
    { rewrite <-(ac_region_extend ρq (κ :: α')), Hq. exact HE0. }
    assert (Hq1 : pos_extend (pos_extend ρq [κ]) α' = ρ) by (rewrite pos_extend_app; exact Hq).
    destruct (decide (α' = [])) as [->|Hα'].
    - (* base: lem:claim-descends at [J] *)
      rewrite pos_extend_nil in Hq1.
      assert (Hd : DestAt (DD := DD) t pJ (MkLoc L (pos_extend ρq [κ]))) by (rewrite Hq1, cw_loc_eta; exact ac_dest).
      assert (HlN : MkLoc L (pos_extend ρq [κ]) ∈ N) by (rewrite Hq1, cw_loc_eta; exact ac_lN).
      destruct (lem_claim_descends DD FD t Θ G Ω e τ̂ Ω' St M Lb Rb Sb ρq κ E0 L pJ Hwf Hwl Hv Hcc Hc Hsort HM Hswf Hsb
        Hout HE0' Hd HlN HS HJS) as (n & ls & ks & cz & Hds & E & HE & HEN & (cE & cn & HcE & Hcn & Hproj) & _).
      pose proof Hds as (Hls0 & _ & _ & _ & Hpend & Hdec & ((_ & HczS & _) & _ & _) & Hfc & HzN & _).
      (* the indices decrease from the destination's *)
      assert (Hdesc : ∀ k, k ≤ n → ∀ ck, MRes DD Θ M (MkLoc (ls k) (pos_extend ρq [κ])) ck → cur_idx ck ≤ cur_idx c).
      { induction k as [|k IHk]; intros Hk ck Hck.
        - rewrite Hls0, Hq1, cw_loc_eta in Hck. rewrite (MRes_functional _ _ _ _ Hu Hck Hcl). lia.
        - destruct (ac_nur _ (Hpend k ltac:(lia))) as (ck' & Hck' & _).
          pose proof (IHk ltac:(lia) ck' Hck'). pose proof (Hdec k ltac:(lia) ck' ck Hck' Hck). lia. }
      exists E, cE, cn. split_and!; [exact HE|exact HEN|exact HcE|exact Hproj|exact (Hdesc n ltac:(lia) cn Hcn)|].
      exists cz, (ls n). split_and!; [exact (FieldConsumes_DestAt _ _ _ _ _ Hfc)|exact HczS|exact HzN].
    - (* step: lem:claim-descends at the constructor one position below *)
      destruct (IH Hα' (pos_extend ρq [κ]) Hq1)
        as (E' & cE' & cα' & HE' & HE'N & HcE' & Hpα' & Hle' & cz' & z' & Hd' & Hcz'S & Hz'N).
      destruct (lem_claim_descends DD FD t Θ G Ω e τ̂ Ω' St M Lb Rb Sb ρq κ E0 z' cz' Hwf Hwl Hv Hcc Hc Hsort HM Hswf Hsb
        Hout HE0' Hd' Hz'N HS Hcz'S) as (n & ls & ks & cz & Hds & E & HE & HEN & (cE & cn & HcE & Hcn & Hproj) & _).
      pose proof Hds as (_ & _ & _ & _ & Hpend & _ & ((_ & HczS & _) & _ & _) & Hfc & HzN & _).
      (* the type at [ρ_q.κ] and [α'] a path of it *)
      destruct (MRes_typed M l c (proj1 HM) Hcl) as (τR & τd & HΘ & Hτd & _).
      assert (HTd : TyAt DD Θ (pos_extend (pos_extend ρq [κ]) α') τd) by (rewrite Hq1; by exists τR).
      destruct (ac_split_ty Θ _ _ _ HTd) as (τ1 & HT1 & _ & Hpα1).
      (* swf:member-front at [ρ_q.κ]: entry [E'], member [L_z^{ρ_q.κ}] *)
      assert (HxN : MkLoc (ls n) (pos_extend ρq [κ]) ∈ N) by exact (Hpend n ltac:(lia)).
      destruct (ac_mf _ _ E' (MkLoc (ls n) (pos_extend ρq [κ])) HE' ltac:(set_solver)
        (eq_sym (ac_pos_eta _)) ltac:(by exists cn)) as [_ Hmf].
      destruct (Hmf cn cE' τ1 α' (or_introl (conj HxN Hcn)) (proj1 (ac_front_pending E' cE' HE'N HcE'))
        ltac:(by rewrite ac_pos_eta) Hpα1) as (kb & kf & Hkb & Hkf & Hle).
      rewrite (root_at_of_proj _ _ _ Hpα') in Hkf. injection Hkf as <-.
      unfold root_at in Hkb. destruct (proj cn α') as [cnα|] eqn:Hcnα; [|done]. simpl in Hkb. injection Hkb as <-.
      exists E, cE, cnα. split_and!; [exact HE|exact HEN|exact HcE| |lia|].
      + by rewrite (proj_one _ _ _ Hproj α').
      + exists cz, (ls n). split_and!; [exact (FieldConsumes_DestAt _ _ _ _ _ Hfc)|exact HczS|exact HzN].
  Qed.

  (** ** The arbitrary member *)

  Theorem ancestor_clear_core c ρq α Lx :
    MRes DD Θ M l c → pos_extend ρq α = ρ → α ≠ [] →
    MkLoc Lx ρq ∈ N ∪ U → MDef DD Θ M (MkLoc Lx ρq) →
    (* the entry above: pending, its frontier its resolution, projected to the destination *)
    (∃ E cE cα, ObsAt DD Θ (ac_A Ω) ρq (OLoc E) ∧ E ∈ N ∧ MRes DD Θ M E cE ∧
       Front DD Θ St M N E cE ∧ (∀ cf, Front DD Θ St M N E cf → cf = cE) ∧
       proj cE α = Some cα ∧ cur_idx cα ≤ cur_idx c) ∧
    (* the member *)
    (∃ cx, MRes DD Θ M (MkLoc Lx ρq) cx) ∧
    (∃ cb, MemBoundary DD Θ St M N U (MkLoc Lx ρq) cb) ∧
    ∀ cb, MemBoundary DD Θ St M N U (MkLoc Lx ρq) cb → ∃ cbα, proj cb α = Some cbα ∧ cur_idx cbα ≤ cur_idx c.
  Proof.
    intros Hcl Hq Hne Hx Hdef.
    destruct (ccb_branch t Θ G Ω e τ̂ Ω' Hv Hcc Hc pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ) as (Sb & HS & _ & HJS).
    destruct (ancestor_entry c Sb HS HJS Hcl α Hne ρq Hq) as (E & cE & cα & HE & HEN & HcE & Hpα & Hle & _).
    destruct (ac_front_pending E cE HEN HcE) as [Hfr Hfu].
    destruct (MRes_typed M l c (proj1 HM) Hcl) as (τR & τd & HΘ & Hτd & _).
    assert (HTd : TyAt DD Θ (pos_extend ρq α) τd) by (rewrite Hq; by exists τR).
    destruct (ac_split_ty Θ _ _ _ HTd) as (τq & HTq & _ & Hpq).
    destruct (ac_mf _ _ E (MkLoc Lx ρq) HE Hx (eq_sym (ac_pos_eta _)) Hdef) as [(cb0 & _ & Hb0 & _) Hmf].
    split_and!; [by exists E, cE, cα|exact Hdef|by exists cb0|].
    intros cb Hb.
    destruct (Hmf cb cE τq α Hb Hfr ltac:(by rewrite ac_pos_eta) Hpq) as (kb & kf & Hkb & Hkf & Hk).
    rewrite (root_at_of_proj _ _ _ Hpα) in Hkf. injection Hkf as <-.
    unfold root_at in Hkb. destruct (proj cb α) as [cbα|]; [|done]. simpl in Hkb. injection Hkb as <-.
    exists cbα. split; [done|lia].
  Qed.

  (** The pending reading: [mfront(L_x) = M(L_x)]. *)
  Corollary ancestor_clear_pending c ρq α Lx :
    MRes DD Θ M l c → pos_extend ρq α = ρ → α ≠ [] → MkLoc Lx ρq ∈ N →
    ∃ cx, MRes DD Θ M (MkLoc Lx ρq) cx ∧
      ∀ cx', MRes DD Θ M (MkLoc Lx ρq) cx' → ∃ cxα, proj cx' α = Some cxα ∧ cur_idx cxα ≤ cur_idx c.
  Proof.
    intros Hcl Hq Hne HxN.
    destruct (ac_nur _ HxN) as (cx & Hcx & _).
    destruct (ancestor_clear_core c ρq α Lx Hcl Hq Hne ltac:(set_solver) ltac:(by exists cx)) as (_ & _ & _ & Hb).
    exists cx. split; [done|]. intros cx' Hcx'. apply Hb. left. by split.
  Qed.

  (** The consumable reading: [mfront(L_x) = EndOf(L_x)], over [S]. *)
  Corollary ancestor_clear_consumable c ρq α Lx :
    MRes DD Θ M l c → pos_extend ρq α = ρ → α ≠ [] → MkLoc Lx ρq ∈ U →
    ∃ ex, EndOf DD Θ St M (MkLoc Lx ρq) ex ∧
      ∀ ex', EndOf DD Θ St M (MkLoc Lx ρq) ex' → ∃ exα, proj ex' α = Some exα ∧ cur_idx exα ≤ cur_idx c.
  Proof.
    intros Hcl Hq Hne HxU.
    destruct (ac_walk _ HxU) as (cx & Hcx & _ & τx & ex & HTx & Hex).
    destruct (ancestor_clear_core c ρq α Lx Hcl Hq Hne ltac:(set_solver) ltac:(by exists cx)) as (_ & _ & _ & Hb).
    exists ex. split; [by exists cx, τx|]. intros ex' Hex'. apply Hb. right. by split.
  Qed.

  (** lem:ancestor-clear, source-facing: [d] is the root index of the
      destination's (unique) resolution. *)
  Theorem lem_ancestor_clear :
    ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
    ∀ ρq α Lx, pos_extend ρq α = ρ → α ≠ [] → MkLoc Lx ρq ∈ N ∪ U → MDef DD Θ M (MkLoc Lx ρq) →
      (∃ cb, MemBoundary DD Θ St M N U (MkLoc Lx ρq) cb) ∧
      ∀ cb, MemBoundary DD Θ St M N U (MkLoc Lx ρq) cb → ∃ cbα, proj cb α = Some cbα ∧ cur_idx cbα ≤ i.
  Proof.
    destruct (chain_walk_dest t Θ Ω Hv St M HM ac_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ)
      as (i & CF & Hcl & Hcuniq & _).
    exists i, CF. split_and!; [done|done|].
    intros ρq α Lx Hq Hne Hx Hdef.
    destruct (ancestor_clear_core (CMk i CF) ρq α Lx Hcl Hq Hne Hx Hdef) as (_ & _ & Hex & Hb).
    split; [exact Hex|exact Hb].
  Qed.
End ac.

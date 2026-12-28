(** * lem:claim-descends, with its closing consequences

    [lem_claim_descends]: [claim_descends_sequence]'s sequence (the
    construction in [Results.ClaimDescends]) and, read off its terminal
    witnesses — the factored consumer [K_z] at its address [cz], its
    destination [L_z^{R.π₀}] and field [L_z^{R.π₀.κ}], both pending at the
    root input, and [L_z^{R.π₀} = root_C(A(R.π₀))] — the source's two
    closing consequences:
    - lem:live-prefix at [L_z] and [K_z]: [A(R.π₀) ∈ N];
    - with lem:field-projection: [M(A(R.π₀))↓κ = M(L_z^{R.π₀.κ})], both
      cursors given (resolved, through swf:nursery, at two pending
      locations) and the equation holding at every resolution.

    The equation is whole sub-cursor equality at the single key [κ]: it
    orders no deeper projection. The live-prefix sequence is the chain
    root's own witnessing sequence ([ChainRoot_seq]); its indices
    [1, …, r] with [r < j] are what lem:field-projection asks of it. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Names Envs Results.Envs
  Resolve Results.Resolve Traversal Deriv Chains Results.Chains Typing Results.Typing Admission Results.Admission
  Alloc Results.Alloc StoreWF Flow Results.Flow Results.ClaimFlow Results.ClaimDescends Results.ChainForward
  Results.LivePrefix.

(** The closing consequences, from any sequence [DescendsWith] specifies,
    at the root clauses they read: a write-once store, [A] and [M] of their
    sorts, constraint realization, swf:nursery, swf:chains' use
    uniqueness. *)
Theorem descends_closing DD FD t Θ G Ω e τ Ω' St M Sb ρ0 κ a p n ls ks cz :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
  WriteOnce St → AOfSort DD Θ (ac_A Ω) → MWF DD Θ M → CReal DD Θ St (tc_C G) M →
  Nursery DD Θ St M (ac_N Ω) → ChainsUses (tc_C G) (ac_N Ω) →
  DescendsWith (DD := DD) t Θ G Ω M Sb ρ0 κ a p n ls ks cz →
  ∃ E, ObsAt DD Θ (ac_A Ω) ρ0 (OLoc E) ∧ E ∈ ac_N Ω ∧
    (∃ cE cz', MRes DD Θ M E cE ∧ MRes DD Θ M (MkLoc (ls n) (pos_extend ρ0 [κ])) cz' ∧ proj cE [κ] = Some cz') ∧
    (∀ cE cz', MRes DD Θ M E cE → MRes DD Θ M (MkLoc (ls n) (pos_extend ρ0 [κ])) cz' → proj cE [κ] = Some cz').
Proof.
  intros Hv Hcc Hc Hwo Hsort HM Hcr Hnur Huse Hds.
  pose proof Hds as (_ & _ & _ & _ & Hpend & _ & _ & Hfc & HzN & E & HE & Hroot).
  pose proof (Hpend n ltac:(lia)) as HxN. simpl in HxN.
  destruct κ as [DC j].
  destruct (ChainRoot_seq _ _ _ Hroot) as (Hpos & k & sq & Hs0 & Hsk & Hlinks). simpl in Hpos.
  rewrite <-Hpos in Hlinks.
  destruct (live_prefix_core t Θ G Ω e τ Ω' Hv Hcc Hc St M HM Hcr Hnur Huse ρ0 DC j E (ls n) cz HE Hroot HzN HxN Hfc
    k sq Hs0 Hsk Hlinks) as (Hl1 & Hl2 & Hrj).
  assert (HEe : E = MkLoc (sq k) ρ0) by (rewrite Hsk, Hpos; by destruct E).
  assert (HEN : E ∈ ac_N Ω) by (rewrite HEe; apply Hl1; lia).
  exists E. split_and!; [exact HE|exact HEN| |].
  all: destruct ρ0 as [R π0]; simpl in *.
  all: destruct (lem_field_projection (DD := DD) (Θ := Θ) St (tc_C G) (ac_A Ω) (ac_N Ω) M R π0 DC j E (ls n)
    Hwo Hsort HM Hcr HE Hroot HxN
    ltac:(destruct (Hnur _ HEN) as (cE & HcE & _); by exists cE)
    ltac:(destruct (Hnur _ HxN) as (cx & Hcx & _); by exists cx)
    ltac:(exists k, sq; split_and!; [done|done|]; intros i Hi1 Hi2; destruct (Hl2 i Hi1 Hi2) as (tt & Htt);
          exists i, tt; split; [lia|exact Htt]))
    as [Hex Hall]; done.
Qed.

(** lem:claim-descends, as stated, with every source conclusion. *)
Theorem lem_claim_descends DD FD t Θ G Ω e τ Ω' St M Lb Rb Sb ρ0 κ E0 a0 p0 :
  WfDecl DD → WLog (AllocPos DD Θ M) St →
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
  AOfSort DD Θ (ac_A Ω) → MWF DD Θ M →
  StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St →
  SinglyBoundAgainst e FD Lb Rb →
  (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
  Observe DD Θ (ac_A Ω) (pos_region ρ0) [] (OLoc E0) →
  DestAt (DD := DD) t p0 (MkLoc a0 (pos_extend ρ0 [κ])) → MkLoc a0 (pos_extend ρ0 [κ]) ∈ ac_N Ω →
  Branch t Sb → MkBnd p0 SIn ∈ Sb →
  ∃ n ls ks cz, DescendsWith (DD := DD) t Θ G Ω M Sb ρ0 κ a0 p0 n ls ks cz ∧
    ∃ E, ObsAt DD Θ (ac_A Ω) ρ0 (OLoc E) ∧ E ∈ ac_N Ω ∧
      (∃ cE cz', MRes DD Θ M E cE ∧ MRes DD Θ M (MkLoc (ls n) (pos_extend ρ0 [κ])) cz' ∧ proj cE [κ] = Some cz') ∧
      (∀ cE cz', MRes DD Θ M E cE → MRes DD Θ M (MkLoc (ls n) (pos_extend ρ0 [κ])) cz' → proj cE [κ] = Some cz').
Proof.
  intros Hwf Hlog Hv Hcc Hc Hsort HM Hswf Hsb Hout HA0 Hd HaN HS HpS.
  destruct (claim_descends_sequence DD FD t Θ G Ω e τ Ω' St M Lb Rb Sb ρ0 κ E0 a0 p0 Hwf Hlog Hv Hcc Hc Hsort HM Hswf
    Hsb Hout HA0 Hd HaN HS HpS) as (n & ls & ks & cz & Hds).
  pose proof Hswf as (_ & Hcr & _ & Hnur & _ & _ & _ & (_ & Huse & _) & _).
  exists n, ls, ks, cz. split; [exact Hds|].
  exact (descends_closing DD FD t Θ G Ω e τ Ω' St M Sb ρ0 κ a0 p0 n ls ks cz Hv Hcc Hc (proj2 Hlog) Hsort HM Hcr Hnur
    Huse Hds).
Qed.

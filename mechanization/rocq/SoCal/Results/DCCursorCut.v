(** * lem:preservation-dc: swf:cursor-cut at the constructor post-state

    The -dc proof's paragraph "Clause swf:cursor-cut", the Rocq
    counterpart of Lean's [dc_cursorCut] ([Results/DCCursorCut.lean]),
    read at the post-state's members ([N_o ∪ U_o]) and their boundaries
    over [S⁺ = S · (ρ[i], K)].

    A written cell of [S⁺] is a cell of [S] or the appended [ρ[i]]
    ([dc_append_written]); a cell of [S] keeps its stamp, below [|S|]
    ([Extends_Stamp], [Stamp_lt]); the appended one is stamped [|S|]
    ([Stamp_snoc_last]). The cases, explicit:
    - the member is the destination: its boundary is [f]
      ([dcm_boundary_dest]), and (R2) [DCPostBound] puts every written
      index at [ρ.π₂] strictly below [f(π₂)]: no upper-side cell exists;
    - otherwise the boundary is the input's ([dcm_boundary_back]), and
      - both cells old: the input clause, stamps carried;
      - the upper cell new: the lower stamp is below [|S|], the new one is
        [|S|];
      - the lower cell new: impossible. At [π₁ = ε] the member stands at
        [ρ]: pending, [DCReady] (lem:ready-nursery) gives [M(lx)(ε) ≤ i];
        a retained consumable, [DCReadyU] (lem:ready-survivor) gives
        [EndOf(lx)(ε) ≤ i]. At [π₁ ≠ ε] the member stands at a proper
        prefix of [ρ], and (R3) [DCAncestorBound] exhibits the boundary's
        projection [cb↓π₁] with index at most [i]. Each contradicts
        [i < cb(π₁)].
    The readiness facts are premises here ([DCReady], [DCReadyU]); the
    applications derive them. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Results.VWFMeta Decide Deriv Typing Alloc Results.Alloc StoreWF
  Results.StoreWF Results.ChainWalk Results.DCStep Results.CoverDatacon Results.DCRoot Results.DCWhere
  Results.DCAlloc Results.DCStoreWF1 Results.DCMemberFront.

(** lem:ready-survivor's conclusion, read as a premise: every retained
    consumable member at [l]'s position ends at or below [M(l)]'s root. *)
Definition DCReadyU (DD : Decls) (Θ : Theta) (St : Store) (M : MEnv) (U U' : LocSet) (l : Loc) : Prop :=
  ∀ lu c ce, lu ∈ U → lu ∈ U' → loc_pos lu = loc_pos l → MRes DD Θ M l c → EndOf DD Θ St M lu ce →
    cur_idx ce ≤ cur_idx c.

Section dcc.
  Context {DD : Decls}.
  Context {τs : list Ty} {Ls Ls' : list Atom} {Θ : Theta} {Γ : TEnv} {Σ : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {K : Con} {l : Loc} {vs : list Val} {t : LTy} {A' : AEnv} {N' U' : LocSet}.
  Context (Hr : Rule_Data DD τs Ls Ls'
    (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U'))).
  Context (St : Store) (M : MEnv) (i : nat) (CF : gmap Key cursor) (f : cursor).
  Context (Hwf : WfDecl DD) (HM : MWF DD Θ M).
  Context (Hext : Extends St (snoc St (MkAddr (loc_pos l) i) K)) (Hwo : WriteOnce (snoc St (MkAddr (loc_pos l) i) K)).
  Context (Hw : ClaimsWalk DD Θ St M U) (Hc : MRes DD Θ M l (CMk i CF)).
  Context (Hf : VWF DD (snoc St (MkAddr (loc_pos l) i) K) (loc_pos l) (CMk i CF) (lty_ty t) f).

  Local Notation ρ := (loc_pos l).
  Local Notation τ := (lty_ty t).
  Local Notation Sp := (snoc St (MkAddr (loc_pos l) i) K).

  (** A written cell of [S]: a stamp in [S] below [|S|], the same in [S⁺]. *)
  Lemma dcc_old_stamp q n : n ∈ written_at St q → ∃ k, Stamp Sp (MkAddr q n) k ∧ k < length St.
  Proof.
    intros Hn. rewrite written_at_spec in Hn. apply Stamp_iff_addrs in Hn as [k Hk].
    exists k. split; [by eapply Extends_Stamp|by eapply Stamp_lt].
  Qed.

  Theorem dc_cursorcut_core :
    CursorCut DD Θ St M N U → DCReady DD Θ M N' l → DCReadyU DD Θ St M U U' l →
    DCPostBound DD St l K τ i f → DCAncestorBound DD Θ St M l N U i →
    CursorCut DD Θ Sp M N' U'.
  Proof.
    intros Hcc Hrd HrdU HR2 HR3 lx c τx π1 π3 k1 k2 i1 i2 Hlx Hmb HTx Hp1 Hp13 Hk1 Hk2 Hi1 Hlt Hi2 Hge.
    destruct (decide (lx = l)) as [->|Hne].
    - (* the destination: nothing is written at or above [f] *)
      rewrite (dcm_boundary_dest Hr St M i CF f Hwf HM Hc Hf c Hmb) in Hk2.
      rewrite (TyAt_functional _ _ _ HTx (dcw_tyat Hr)) in Hp13.
      destruct (proj2 HR2 (π1 ++ π3) Hp13) as (k & Hk & Hbelow & _).
      rewrite Hk2 in Hk. injection Hk as <-. unfold Below in Hi2. specialize (Hbelow i2 Hi2). lia.
    - pose proof (dcm_boundary_back Hr St M i Hwf HM Hext Hwo Hw lx c Hne Hmb) as Hmb'.
      pose proof (dcm_member_back Hr lx Hne Hlx) as Hlx'.
      apply dc_append_written in Hi1 as [Hi1o|[Hq1 ->]].
      + apply dc_append_written in Hi2 as [Hi2o|[Hq2 ->]].
        * (* both cells old: the input clause, stamps carried *)
          destruct (Hcc lx c τx π1 π3 k1 k2 i1 i2 Hlx' Hmb' HTx Hp1 Hp13 Hk1 Hk2 Hi1o Hlt Hi2o Hge)
            as (n1 & n2 & Hn1 & Hn2 & Hlt').
          exists n1, n2. split_and!; [by eapply Extends_Stamp|by eapply Extends_Stamp|done].
        * (* the upper cell is the appended one, stamped last *)
          destruct (dcc_old_stamp _ _ Hi1o) as (n1 & Hn1 & Hl1).
          exists n1, (length St). split_and!; [done| |done]. rewrite Hq2. apply Stamp_snoc_last.
      + (* the appended cell on the lower side: refuted *)
        exfalso. unfold Below in Hq1.
        destruct (decide (π1 = [])) as [->|Hπ1].
        * rewrite pos_extend_nil in Hq1. rewrite root_at_nil in Hk1. injection Hk1 as <-.
          destruct Hmb as [(HxN & Hres)|(HxU & He)].
          -- (* pending at [ρ]: lem:ready-nursery *)
             pose proof (Hrd lx (CMk i CF) c HxN Hq1 Hc Hres) as Hle. simpl in Hle. lia.
          -- (* a retained consumable at [ρ]: lem:ready-survivor, at its end over [S] *)
             destruct (dcw_U_cases Hr lx HxU) as [->|HxU0]; [done|].
             destruct (cov_member_extend St Sp M U lx Hwf (proj2 HM) Hext Hwo Hw HxU0)
               as (c0 & τ0 & c0' & tr & _ & _ & _ & _ & _ & HE & HE' & _).
             assert (He0 : EndOf DD Θ St M lx c) by (apply HE; by apply HE' in He).
             pose proof (HrdU lx (CMk i CF) c HxU0 HxU Hq1 Hc He0) as Hle. simpl in Hle. lia.
        * (* a proper prefix position: lem:ancestor-clear *)
          assert (Hdef : MDef DD Θ M lx).
          { destruct Hmb' as [(_ & Hres)|(_ & c0 & τ0 & Hres & _)]; by eexists. }
          destruct lx as [Lx q]. simpl in Hq1.
          destruct (HR3 q π1 Lx Hq1 Hπ1 Hlx' Hdef) as (_ & _ & Hall).
          destruct (Hall c Hmb') as (cα & Hcα & Hle).
          unfold root_at in Hk1. rewrite Hcα in Hk1. injection Hk1 as <-. lia.
  Qed.
End dcc.

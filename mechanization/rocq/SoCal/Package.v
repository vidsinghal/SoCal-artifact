(** * The reduct package and the definitions it reads

    def:reduct-package and the definitions its items read, in the form of
    Lean's [Package.lean]:
    - item rp:aenv's relations at a position: agreement ([ObsAgree], both
      observations defined and the same) and equality of the optional
      observations ([ObsEq], both possibly undefined); the call cone
      [𝒞 = {R'.π_c | π_c ∈ Desc(R', π₀)}] ([InCone]), its proper part
      [𝒞° = 𝒞 ∖ {ρ_out}] ([InConeProper]), and the three cone conditions
      ([ConeInv]);
    - def:construction-ancestry ([ConstrAncestor]) and def:writes-forward
      ([WritesForward]);
    - def:pending-update ([PendUp]), its nine rows by [PendRow];
    - def:local-provenance ([LocallyProvided]);
    - def:reduct-package itself ([ReductPackageAt], [ReductPackage]).

    What the source reads off the basic contraction [B] is an explicit
    parameter, [StepData]: the induced renaming ρ (def:step-renaming), the
    regions [Q_B] D-LetRegion allocates, D-App's output location, the key
    and entry the contraction binds in [C], the names it freshens, the
    location it writes at, and the row of def:pending-update it selects.
    Computing [StepData] from a [BasicStep] is encoded per contraction beside
    each package ([DAppStepOf], [LetValStepOf], [LetRegionStepOf],
    [StartStepOf], [TagsStepOf], [FieldStepOf], [AfterStepOf], [CaseStepOf]). The pending raw
    renaming and duplicate-domain choices are not touched.

    [D_step] is the derivation of the stepping judgment [J]; [E] is the
    context of the D-Ctx instance (its layer count selects [D_B] by
    let-descent, at [ctx_addr E]); [Fout] is the context of the whole
    expression containment is read against. The derivation of item
    rp:typing is a valid tree, as the source asks; nothing more. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Syntax Names Envs Resolve Traversal Deriv Chains Typing
  Admission Coherent Alloc StoreWF Results.Descent.

Section package.
  Context (DD : Decls) (FD : list FunDecl).

  (** ** Item rp:aenv's relations *)

  (** The optional observations are equal: both undefined, or both the same. *)
  Definition ObsEq (Θ : Theta) (A1 A2 : AEnv) (q : Pos) : Prop :=
    ∀ o, ObsAt DD Θ A1 q o ↔ ObsAt DD Θ A2 q o.

  (** Agreement: both defined and the same (def:aenv-core's [ObsAgree]). *)
  Definition AgreeAt (Θ : Theta) (A1 A2 : AEnv) (q : Pos) : Prop :=
    ObsAgree DD Θ A1 A2 (pos_region q) (pos_path q).

  (** [q ∈ 𝒞 = {R'.π_c | π_c ∈ Desc(R', π₀)}], [ρ_out = R'.π₀]. *)
  Definition InCone (Θ : Theta) (ρo q : Pos) : Prop :=
    pos_region q = pos_region ρo ∧ DescAt DD Θ ρo (pos_path q).

  (** [q ∈ 𝒞° = 𝒞 ∖ {ρ_out}]. *)
  Definition InConeProper (Θ : Theta) (ρo q : Pos) : Prop := InCone Θ ρo q ∧ q ≠ ρo.

  (** The three cone conditions at [A₁], [N₁], relative to [A_•]:
      no member of [N₁] in [𝒞°]; [L_out ∉ N₁]; [A₁] observes as [A_•] at
      every position of [𝒞]. *)
  Definition ConeInv (Θ : Theta) (lout : Loc) (Ab A1 : AEnv) (N1 : LocSet) : Prop :=
    (∀ l, l ∈ N1 → ¬ InConeProper Θ (loc_pos lout) (loc_pos l)) ∧ lout ∉ N1 ∧
    ∀ q, InCone Θ (loc_pos lout) q → ObsEq Θ A1 Ab q.

  (** ** def:construction-ancestry, def:writes-forward *)

  (** [L_y^{ρ_y}] is a construction ancestor of [L_x^{R.π}] at [C]: some
      predecessor chain from [L_x] ends at [L_anc^{R.π}], and [L_y^{ρ_y}] is
      that location or the one on its atom at a proper prefix position. *)
  Definition ConstrAncestor (C : CEnv) (ly lx : Loc) : Prop :=
    ∃ la, rtc (λ a b, Pred C b a) lx la ∧
      (ly = la ∨ (loc_atom ly = loc_atom la ∧ pos_region (loc_pos ly) = pos_region (loc_pos la) ∧
                  ∃ π1, π1 ≠ [] ∧ pos_path (loc_pos la) = pos_path (loc_pos ly) ++ π1)).

  (** Every appended event, at the destination [L_w] the contraction writes
      at, is at or beyond every construction ancestor's projected index that
      [M] resolves. *)
  Definition WritesForward (Θ : Theta) (C : CEnv) (S S'' : Store) (M : MEnv) (lw : option Loc) : Prop :=
    ∀ n ev, length S ≤ n → S'' !! n = Some ev → ∀ l, lw = Some l →
      ∀ ly, ConstrAncestor C ly l → MDef DD Θ M ly →
        ∀ π1 c c', pos_path (loc_pos l) = pos_path (loc_pos ly) ++ π1 → MRes DD Θ M ly c → proj c π1 = Some c' →
          cur_idx c' ≤ addr_idx ev.1.

  (** ** def:pending-update *)

  (** The row a contraction selects, with the data it reads at [B]. *)
  Inductive PendRow :=
    | PR_Same                         (* D-Let-Val, D-LetRegion, D-Case *)
    | PR_Start (Lf : Atom) (R : Region)
    | PR_Field (Lf : Atom) (ρ : Pos)
    | PR_Tags (Lf : Atom) (ρ : Pos)
    | PR_After (Lf : Atom) (ρ : Pos)
    | PR_App (lout : Loc) (τ : Ty)
    | PR_Data.

  (** [PendUp(B, D_B, N_B'')]: [D_B] derives the redex's expression
      judgment, input [N_B], output [N_{B,o}]; at D-LetLoc-Advance-Tags,
      [N_r] is read at [D_B]'s own rule instance (its chain root [L₀] and
      the tag [K] of its subject). *)
  Definition PendUp (row : PendRow) (DB : rtree TLabel) (N'' : LocSet) : Prop :=
    ∃ j, tconcl DB = JExp j ∧
      let Θ := ej_theta j in let NB := ac_N (ej_in j) in
      match row with
      | PR_Same => N'' = NB
      | PR_Start Lf R => ∀ x, x ∈ N'' ↔ x ∈ NB ∨ ∃ π, PathsReg DD Θ R π ∧ x = MkLoc Lf (MkPos R π)
      | PR_Field Lf ρ => N'' = NB ∪ {[MkLoc Lf ρ]}
      | PR_Tags Lf ρ =>
          ∃ τs L0 ks l l' K e0, DB = RNode (MkTLabel (RTags τs L0) (JExp j)) ks ∧
            ej_e j = ELetLoc l (LAdvTags l' K) e0 ∧
            ∀ x, x ∈ N'' ↔
              (x ∈ NB ∨ ∃ q, DescAt DD Θ ρ q ∧ x = MkLoc Lf (MkPos (pos_region ρ) q)) ∧
              ¬ ∃ κ π', PathsAt DD Θ ρ (κ :: π') ∧ kcon κ ≠ K ∧ x = MkLoc L0 (pos_extend ρ (κ :: π'))
      | PR_After Lf ρ => ∀ x, x ∈ N'' ↔ x ∈ NB ∨ ∃ q, DescAt DD Θ ρ q ∧ x = MkLoc Lf (MkPos (pos_region ρ) q)
      | PR_App lout τ =>
          ∀ x, x ∈ N'' ↔ x ∈ NB ∨ ∃ π, PathOf DD τ π ∧ x = MkLoc (loc_atom lout) (pos_extend (loc_pos lout) π)
      | PR_Data => N'' = ac_N (ej_out j)
      end.

  (** ** def:local-provenance *)

  Definition AtomLocal (e : Expr) (fa : list Atom) (a : Atom) : Prop := NAtom a ∈ expr_names e ∨ a ∈ fa.
  Definition RegionLocal (e : Expr) (fr : list Region) (R : Region) : Prop := NRegion R ∈ expr_names e ∨ R ∈ fr.
  Definition LocLocal (e : Expr) (fa : list Atom) (fr : list Region) (l : Loc) : Prop :=
    AtomLocal e fa (loc_atom l) ∧ RegionLocal e fr (pos_region (loc_pos l)).

  (** Every new entry of each component, against its renamed counterpart,
      is locally provided at the subject [e]. *)
  Definition LocallyProvided (Θ'' : Theta) (e : Expr) (fa : list Atom) (fr : list Region)
      (Σ'' Σρ N'' Nρ U'' Uρ : LocSet) (C'' Cρ : CEnv) (A'' Aρ A''' Aoρ : AEnv) (V : LocSet) : Prop :=
    (* loc:revealed *)
    (∀ l, l ∈ V → LocLocal e fa fr l) ∧
    (* loc:sets *)
    (∀ l, l ∈ Σ'' → l ∉ Σρ → LocLocal e fa fr l) ∧
    (∀ l, l ∈ N'' → l ∉ Nρ → LocLocal e fa fr l) ∧
    (∀ l, l ∈ U'' → l ∉ Uρ → LocLocal e fa fr l) ∧
    (* loc:cenv: a new key with its value *)
    (∀ l le, C'' !! l = Some le → Cρ !! l = None →
       LocLocal e fa fr l ∧
       ∀ n, n ∈ locexpr_names le → (∀ a, n = NAtom a → AtomLocal e fa a) ∧ (∀ R, n = NRegion R → RegionLocal e fr R)) ∧
    (* loc:aenv: a new region key with its family's atoms; a position observing different locations *)
    (∀ R s, A'' !! R = Some s → Aρ !! R = None →
       RegionLocal e fr R ∧ ∀ f π a, s = Started f → f π = Some a → AtomLocal e fa a) ∧
    (∀ q l1 l2, ObsAt DD Θ'' A'' q (OLoc l1) → ObsAt DD Θ'' Aρ q (OLoc l2) → l1 ≠ l2 →
       RegionLocal e fr (pos_region q) ∧ AtomLocal e fa (loc_atom l1)) ∧
    (* loc:aenv3 *)
    (∀ q l1 l2, ObsAt DD Θ'' A''' q (OLoc l1) → ObsAt DD Θ'' Aoρ q (OLoc l2) → l1 ≠ l2 →
       RegionLocal e fr (pos_region q) ∧ AtomLocal e fa (loc_atom l1)) ∧
    (∀ R s, A''' !! R = Some s → Aoρ !! R = None →
       RegionLocal e fr R ∧ ∀ f π a, s = Started f → f π = Some a → AtomLocal e fa a).

  (** ** The step's data *)

  (** The induced renaming ρ, as its actions on the components. *)
  Record Renaming := MkRen {
    rn_locset : LocSet → LocSet;
    rn_cenv : CEnv → CEnv;
    rn_aenv : AEnv → AEnv;
    rn_lty : LTy → LTy
  }.

  Definition ren_id : Renaming := MkRen id id id id.

  (** What def:reduct-package reads off the basic contraction [B]. *)
  Record StepData := MkSD {
    sd_ren : Renaming;                    (* def:step-renaming *)
    sd_QB : list Region;                  (* the regions D-LetRegion allocates *)
    sd_callOut : option Loc;              (* D-App's output location *)
    sd_bound : option (Loc * LocExpr);    (* the key and entry B binds in C *)
    sd_atoms : list Atom;                 (* the atoms B freshens *)
    sd_regions : list Region;             (* the regions B freshens *)
    sd_wdest : option Loc;                (* the destination B writes at *)
    sd_row : PendRow                      (* def:pending-update's row *)
  }.

  (** ** def:reduct-package *)

  (** At given components [Σ'', C'', A'', N'', U'', A''', 𝒱] and a derivation
      [D''] of item rp:typing, for [D_step] deriving [J] (discharged against
      [N_tgt, U_tgt]), a step from [S;M;e] lifting [B] (data [sd]) under
      [E], bootstrap data [b], and containment read in [Fout]. *)
  Definition ReductPackageAt (b : Boot) (Dstep : rtree TLabel) (J : EJ) (Ntgt Utgt : LocSet)
      (S : Store) (M : MEnv) (Θ'' : Theta) (S'' : Store) (M'' : MEnv) (e'' : Expr) (Fout E : Ctx) (sd : StepData)
      (Σ'' : LocSet) (C'' : CEnv) (A'' : AEnv) (N'' U'' : LocSet) (A''' : AEnv) (V : LocSet) (D'' : rtree TLabel) : Prop :=
    let ρ := sd_ren sd in
    let Θ := ej_theta J in let G := ej_ty J in let Ω := ej_in J in let Ωo := ej_out J in
    let G'' := MkTyCtx (tc_G G) Σ'' C'' in let Ω'' := MkAlCtx A'' N'' U'' in
    tconcl Dstep = JExp J ∧
    (* rp:theta *)
    ThetaExt Θ Θ'' ∧
    (* rp:typing, rp:outputs *)
    TValid DD FD D'' ∧
    tconcl D'' = JExp (MkEJ Θ'' G'' Ω'' e'' (rn_lty ρ (ej_t J))
      (MkAlCtx A''' (rn_locset ρ (ac_N Ωo)) (rn_locset ρ (ac_U Ωo) ∪ V))) ∧
    (∀ l, l ∈ V → pos_region (loc_pos l) ∈ sd_QB sd ∧ pos_path (loc_pos l) = []) ∧
    (∀ l, l ∈ rn_locset ρ (ac_U Ωo) → pos_region (loc_pos l) ∉ sd_QB sd) ∧
    (* rp:settled *)
    Discharged N'' (rn_locset ρ Ntgt) (rn_locset ρ Utgt ∪ V) ∧
    (* rp:grounded, at the whole reduct expression *)
    Grounded G'' Ω'' M'' (fill Fout e'') FD ∧
    (* rp:singly *)
    SinglyBoundAgainst e'' FD (b_atom b) (b_reg b) ∧
    (* rp:invariant *)
    WfInv DD FD b Θ'' G'' Ω'' M'' S'' e'' ∧
    (* rp:senv *)
    rn_locset ρ (tc_S G) ⊆ Σ'' ∧
    (* rp:cenv *)
    (∀ l le, rn_cenv ρ (tc_C G) !! l = Some le → C'' !! l = Some le) ∧
    (∀ l le, C'' !! l = Some le → rn_cenv ρ (tc_C G) !! l = None → sd_bound sd = Some (l, le)) ∧
    (* rp:aenv: agreement *)
    (∀ q, (∃ l, l ∈ rn_locset ρ (ac_N Ωo) ∧ loc_pos l = q) → AgreeAt Θ'' A''' (rn_aenv ρ (ac_A Ωo)) q) ∧
    (∀ R, is_Some (ac_A Ω !! R) → AgreeAt Θ'' A''' (rn_aenv ρ (ac_A Ωo)) (MkPos R [])) ∧
    (* rp:aenv: entry names *)
    (∀ R f π a, A''' !! R = Some (Started f) → f π = Some a →
       StaticOcc G Ω (NAtom a) ∨ NAtom a ∈ expr_names (ej_e J) ∨ a ∈ sd_atoms sd) ∧
    (* rp:aenv: the cone clause *)
    (∀ R, R ∈ sd_QB sd → rn_aenv ρ (ac_A Ωo) !! R = None) ∧
    (∀ q, ObsEq Θ'' A''' (rn_aenv ρ (ac_A Ωo)) q ∨ pos_region q ∈ sd_QB sd ∨
       ∃ lout, sd_callOut sd = Some lout ∧ InConeProper Θ'' (loc_pos lout) q ∧
         ObsAt DD Θ'' A''' q (OLoc (MkLoc (loc_atom lout) q))) ∧
    (∀ lout DB, sd_callOut sd = Some lout → subtree_at Dstep (ctx_addr E) = Some DB →
       (∃ q, InConeProper Θ'' (loc_pos lout) q ∧ ¬ ObsEq Θ'' A''' (rn_aenv ρ (ac_A Ωo)) q) →
       ∃ jB, tconcl DB = JExp jB ∧
         ConeInv Θ'' lout (ac_A (ej_in jB)) (rn_aenv ρ (ac_A Ωo)) (rn_locset ρ (ac_N Ωo))) ∧
    (* rp:pending *)
    (∀ DB DB'' jB'', subtree_at Dstep (ctx_addr E) = Some DB → subtree_at D'' (ctx_addr E) = Some DB'' →
       tconcl DB'' = JExp jB'' → PendUp (sd_row sd) DB (ac_N (ej_in jB''))) ∧
    (* rp:forward *)
    WritesForward Θ (tc_C G) S S'' M (sd_wdest sd) ∧
    (* rp:local *)
    LocallyProvided Θ'' (ej_e J) (sd_atoms sd) (sd_regions sd)
      Σ'' (rn_locset ρ (tc_S G)) N'' (rn_locset ρ (ac_N Ω)) U'' (rn_locset ρ (ac_U Ω))
      C'' (rn_cenv ρ (tc_C G)) A'' (rn_aenv ρ (ac_A Ω)) A''' (rn_aenv ρ (ac_A Ωo)) V.

  (** The package: some components and derivation at which every item holds. *)
  Definition ReductPackage (b : Boot) (Dstep : rtree TLabel) (J : EJ) (Ntgt Utgt : LocSet)
      (S : Store) (M : MEnv) (Θ'' : Theta) (S'' : Store) (M'' : MEnv) (e'' : Expr) (Fout E : Ctx) (sd : StepData) : Prop :=
    ∃ Σ'' C'' A'' N'' U'' A''' V D'',
      ReductPackageAt b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd Σ'' C'' A'' N'' U'' A''' V D''.
End package.

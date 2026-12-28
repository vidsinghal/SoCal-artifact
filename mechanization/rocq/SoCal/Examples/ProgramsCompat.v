(** Compatibility evidence for the canonical example programs: the program data the
    examples' proofs used before the migration, copied verbatim from the hand-written modules, and the
    equality of each with the data now generated from mechanization/examples/programs/. No proof
    depends on it. It pins the pilot programs: after an intentional change to one of them, update or
    remove its entries here. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Admission Examples.Foundations.
From SoCal Require Examples.Programs.L07 Examples.Programs.L12 Examples.Programs.I05.

Module OldL07.
Notation Rb := (MkRegion 0).
Notation Lb := (MkAtom 0).
Notation L1 := (MkAtom 1).
Notation L2 := (MkAtom 2).
Notation L3 := (MkAtom 3).
Notation vp := (MkVar 0).
Notation vy := (MkVar 1).
Notation vz := (MkVar 2).
Notation κN1 := (MkKey Node 1).
Notation pR := (MkPos Rb []).
Notation pRN := (MkPos Rb [MkKey Node 1]).
Notation lr a := (MkLoc a pR).
Notation lf := (MkLoc Lb pRN).
Definition DDt : Decls := [
  MkDataDecl P [(MkP, [])];
  MkDataDecl Tree [(Leaf, []); (Node, [P; Tree; Tree])]
].
Definition e7 : Expr := EData Node (lr Lb) [VVar vp; VVar vy; VVar vz].
Definition e6 : Expr := ELet vz (MkLTy Tree (lr L3)) (EData Leaf (lr L3) []) e7.
Definition e5 : Expr := ELetLoc (lr L3) (LAfter (MkLTy Tree (lr L2))) e6.
Definition e4 : Expr := ELet vy (MkLTy Tree (lr L2)) (EData Leaf (lr L2) []) e5.
Definition e3 : Expr := ELetLoc (lr L2) (LAdvTags (lr L1) Node) e4.
Definition e2 : Expr := ELetLoc (lr L1) (LAdvField (lr Lb) Node 1 (MkLTy P lf)) e3.
Definition e1 : Expr := ELet vp (MkLTy P lf) (EData MkP lf []) e2.
Definition prog_node : Top := MkTop DDt [] e1.
Definition tn_boot : Boot := MkBoot Rb Lb Tree.
End OldL07.

Lemma L07_prog : OldL07.prog_node = SoCal.Examples.Programs.L07.prog_node. Proof. reflexivity. Qed.
Lemma L07_boot : OldL07.tn_boot = SoCal.Examples.Programs.L07.tn_boot. Proof. reflexivity. Qed.
Lemma L07_decls : OldL07.DDt = SoCal.Examples.Programs.L07.DDt. Proof. reflexivity. Qed.
Lemma L07_main : OldL07.e1 = SoCal.Examples.Programs.L07.e1. Proof. reflexivity. Qed.

Module OldL12.
Notation Rb := (MkRegion 0).
Notation R0 := (MkRegion 1).
Notation R1 := (MkRegion 2).
Notation R2 := (MkRegion 3).
Notation Lb := (MkAtom 0).
Notation L0 := (MkAtom 1).
Notation L1 := (MkAtom 2).
Notation L2 := (MkAtom 3).
Notation L3 := (MkAtom 4).
Notation L5 := (MkAtom 5).
Notation L6 := (MkAtom 6).
Notation vcopy := (MkVar 0).
Notation vx := (MkVar 1).
Notation vy := (MkVar 2).
Notation vz := (MkVar 3).
Notation vw := (MkVar 4).
Notation vm := (MkVar 5).
Notation lb := (loc_root Lb Rb).
Notation l0 := (loc_root L0 R0).
Notation l1 := (loc_root L1 R1).
Notation l2 := (loc_root L2 R1).
Notation l3 := (loc_root L3 R0).
Notation l5 := (loc_root L5 R2).
Notation l6 := (loc_root L6 R2).
Notation nat_at l := (MkLTy Nat l).
Definition DDn : Decls := [MkDataDecl Nat [(Zero, []); (Succ, [Nat])]].
Definition cp_scheme : Scheme := MkScheme [(L1, R1); (L0, R0)] [nat_at l1] (nat_at l0).
Definition cp_bodyS : Expr :=
  ELetLoc l3 (LAdvTags l0 Succ)
    (ELet vz (nat_at l3) (EApp vcopy [l2; l3] [VVar vy])
      (EData Succ l0 [VVar vz])).
Definition cp_patZ : Pat := PClause Zero [] (EData Zero l0 []).
Definition cp_patS : Pat := PClause Succ [(vy, nat_at l2)] cp_bodyS.
Definition cp_body : Expr := ECase (VVar vx) [cp_patZ; cp_patS].
Definition cp_fd : FunDecl := MkFunDecl vcopy cp_scheme [vx] cp_body.
Definition cp_e6 : Expr := EApp vcopy [l5; lb] [VVar vm].
Definition cp_e5 : Expr := ELet vm (nat_at l5) (EData Succ l5 [VVar vw]) cp_e6.
Definition cp_e4 : Expr := ELet vw (nat_at l6) (EData Zero l6 []) cp_e5.
Definition cp_e3 : Expr := ELetLoc l6 (LAdvTags l5 Succ) cp_e4.
Definition cp_e2 : Expr := ELetLoc l5 (LStart R2 Nat) cp_e3.
Definition cp_main : Expr := ELetRegion R2 Nat cp_e2.
Definition cp_prog : Top := MkTop DDn [cp_fd] cp_main.
Definition cp_boot : Boot := MkBoot Rb Lb Nat.
End OldL12.

Lemma L12_prog : OldL12.cp_prog = SoCal.Examples.Programs.L12.cp_prog. Proof. reflexivity. Qed.
Lemma L12_boot : OldL12.cp_boot = SoCal.Examples.Programs.L12.cp_boot. Proof. reflexivity. Qed.
Lemma L12_fd : OldL12.cp_fd = SoCal.Examples.Programs.L12.cp_fd. Proof. reflexivity. Qed.

Module OldI05.
Notation Rb := (MkRegion 0).
Notation Lb := (MkAtom 0).
Notation L1 := (MkAtom 1).
Notation L2 := (MkAtom 2).
Notation L3 := (MkAtom 3).
Notation vp := (MkVar 0).
Notation vy := (MkVar 1).
Notation vz := (MkVar 2).
Notation κN1 := (MkKey Node 1).
Notation pR := (MkPos Rb []).
Notation pRN := (MkPos Rb [MkKey Node 1]).
Notation lr a := (MkLoc a pR).
Notation lf := (MkLoc Lb pRN).
Definition DDt : Decls := OldL07.DDt.
Definition au_prefix (e : Expr) : Expr :=
  ELet vp (MkLTy P lf) (EData MkP lf [])
    (ELetLoc (lr L1) (LAdvField (lr Lb) Node 1 (MkLTy P lf))
      (ELetLoc (lr L2) (LAdvTags (lr L1) Node) e)).
Definition au_rest : Expr :=
  ELet vz (MkLTy Tree (lr L3)) (EData Leaf (lr L3) []) (EData Node (lr Lb) [VVar vp; VVar vy; VVar vz]).
Definition au_main : Expr :=
  au_prefix (ELetLoc (lr L3) (LAfter (MkLTy Tree (lr L2)))
    (ELet vy (MkLTy Tree (lr L2)) (EData Leaf (lr L2) []) au_rest)).
Definition au_prog : Top := MkTop DDt [] au_main.
End OldI05.

Lemma I05_prog : OldI05.au_prog = SoCal.Examples.Programs.I05.au_prog. Proof. reflexivity. Qed.

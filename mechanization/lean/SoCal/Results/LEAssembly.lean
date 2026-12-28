/-
lem:preservation-le (Preservation: D-Ctx), the assembly from the inner package
at `D₁^-` (LE-A restoring, LE-B carrying, LE-C reconciling, LE-D rebuilding),
where
the inner package's revealed consumable members `V` (at the region D-LetRegion
reveals) are added to the continuation's consumable sets by lem:weaken-u, and
the outer package carries the same `V`. Binder discipline of the reassembled
term (`le_singly`) is read as a hypothesis here and supplied in
`Results/PreservationLE`. Two readings stay explicit hypotheses: `LEValueOK`,
weaken-c's value restriction at `D₂`'s T-App nodes, and `CValueAt`, that the
inner package's added `C` entry is the one the contracted rule records.
-/
import SoCal.Results.LEReconcile
import SoCal.Results.CallCone
import SoCal.Results.WeakenU

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- Lemma weaken-c's value restriction at `D₂`, read off the entry the contracted
rule records: that entry's predecessor is at no non-root position of a T-App
node's output family.
The T-App nodes are quantified with their own `Θn` (nodes under a T-LetRegion
read an extended `Θ`). -/
def LEValueOK {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ'' : Theta} {S'' : Store} {M'' : MEnv}
    {r' : Expr} (B : BStep DD FD whole Θ S M r Θ'' S'' M'' r') {J₂ : Judg} (D₂ : HasType DD FD Θ J₂) : Prop :=
  ∀ le, B.boundEntry = some le → ∀ Θn a J (D : HasType DD FD Θn J), (DNode.e _ _ D₂).subAt a = some (.e _ J D) →
    (DNode.e _ J D).rule = .tApp → ∀ πc, PathOf DD J.t.ty πc → πc ≠ [] →
      le.pred ≠ some ⟨J.t.loc.atom, J.t.loc.pos.extend πc⟩

/-- Item rp:cenv's reading at the added key: the one key `C''` adds holds the
entry the contracted rule records. -/
def CValueAt {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ'' : Theta} {S'' : Store} {M'' : MEnv}
    {r' : Expr} (B : BStep DD FD whole Θ S M r Θ'' S'' M'' r') (C C'' : CEnv) : Prop :=
  ∀ k le, C'' k = some le → B.renaming.cenv C k = none → B.boundEntry = some le

/-- (The reading of `AtomRen.cenv_self'` in `Results/CaseRename`, restated here
so that this module does not wait on the case modules.) -/
theorem AtomRen.cenv_self_ne {L Lf : Atom} {C : CEnv} (h : L ∉ C.atoms) : AtomRen.cenv L Lf C = C := by
  refine mapKeys_self (fun k hk => ?_) (fun k le hk => ?_)
  · obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 hk
    exact AtomRen.loc_self_ne fun he => h ⟨k, le, hle, Or.inl he⟩
  · have hl : ∀ l ∈ le.locs, l.atom ≠ L := fun l hl he =>
      h ⟨k, le, hk, Or.inr (he ▸ List.mem_map.2 ⟨l, hl, rfl⟩)⟩
    cases le with
    | start R' τ => rfl
    | advTags l K => simp [LocExpr.mapLocs, AtomRen.loc_self_ne (hl l (by simp [LocExpr.locs]))]
    | after t => simp [LocExpr.mapLocs, LTy.mapLoc_self (AtomRen.loc_self_ne (hl t.loc (by simp [LocExpr.locs])))]
    | advField l K j t =>
      simp [LocExpr.mapLocs, AtomRen.loc_self_ne (hl l (by simp [LocExpr.locs])),
        LTy.mapLoc_self (AtomRen.loc_self_ne (hl t.loc (by simp [LocExpr.locs])))]

/-! ### The region typing environment a contraction reaches -/

/-- A contraction keeps `Θ` except at the regions it freshens. -/
theorem BStep.theta_off_fresh {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') {R : Region}
    (hR : R ∉ B.freshRegions) : Θ' R = Θ R := by
  cases B with
  | letRegion R₀ τ e Rf hf =>
    have : R ≠ Rf := fun h => hR (by simp [BStep.freshRegions, h])
    exact Function.update_of_ne this _ _
  | _ => rfl

/-- The region D-LetRegion reveals is one it freshens. -/
theorem BStep.lrFresh_sub {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') :
    ∀ R ∈ B.lrFresh, R ∈ B.freshRegions := by
  cases B <;> simp [BStep.lrFresh, BStep.freshRegions]

/-! ### Consumed locations stand at regions the subject names -/

/-- Every location a derivation consumes stands at a region its subject names
(a T-DataConstructor's destination region). -/
theorem HasType.consumed_regions {J : Judg} (D : HasType DD FD Θ J) :
    ∀ l ∈ D.consumed, l.pos.region ∈ J.e.regions := by
  refine HasType.rec
    (motive_1 := fun Θ J D => ∀ l ∈ D.consumed, l.pos.region ∈ J.e.regions)
    (motive_2 := fun Θ J D => ∀ l ∈ D.consumed, l.pos.region ∈ J.pat.regions)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros; simp_all [HasType.consumed]
  case tLoc => intros; simp_all [HasType.consumed]
  case tApp => intros; simp_all [HasType.consumed]
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l₀ e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ l hl
    rcases hl with hl | hl
    · exact Expr.regions_letE_left (ih₁ l hl)
    · exact Expr.regions_letE_right (ih₂ l hl)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp l hl
    obtain ⟨_, ⟨i, rfl⟩, hl⟩ := hl
    exact Pat.regions_of_list (List.getElem_mem i.2) (ihp i l hl)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih l hl
    exact Expr.regions_letloc_e (ih l hl)
  case tAdvTags => intros; rename_i ih l hl; exact Expr.regions_letloc_e (ih l hl)
  case tAdvField => intros; rename_i ih l hl; exact Expr.regions_letloc_e (ih l hl)
  case tAfter => intros; rename_i ih l hl; exact Expr.regions_letloc_e (ih l hl)
  case tRegion => intros; rename_i ih l hl; exact Expr.regions_letregion (ih l hl)
  case tPat => intros; rename_i ih l hl; exact Pat.regions_mk_e (ih l hl)
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself l hl
    have hd : ρ.region ∈ (Expr.datacon K ⟨L, ρ⟩ vs).regions := Expr.regions_mem_loc (l := ⟨L, ρ⟩) (by simp [Expr.locs])
    have hv : ∀ n R, R ∈ (Expr.val (vs.getD n (.var ⟨0⟩))).regions → R ∈ (Expr.datacon K ⟨L, ρ⟩ vs).regions := by
      intro n R hR
      by_cases hn' : n < vs.length
      · exact Expr.regions_datacon_arg (getD_mem hn' _) hR
      · have : vs.getD n (.var ⟨0⟩) = .var ⟨0⟩ := by simp [List.getD_eq_getElem?_getD, hn']
        rw [this] at hR
        simp [Expr.regions, Expr.locs, Val.locs, Expr.bareRegions, locRegions] at hR
    simp only [HasType.consumed, Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion] at hl
    rcases hl with ((⟨j, -, -, rfl⟩ | ⟨t, -, rfl⟩) | ⟨j, hl⟩) | ⟨t, hl⟩
    · exact hd
    · exact hd
    · exact hv _ _ (ihfac j l hl)
    · exact hv _ _ (ihself t l hl)

/-! ### Adequacy at the reassembled reduct -/

/-- Adequacy at the reassembled reduct: the static components, runtime state and
bootstrap are read by the inner package's adequacy, the whole reduct's term by
its own binder-sensitive adequacy, and a restored `φ` key stands at a
region `Θ'` types at a declared datatype.
The subject is read with its binders (`he : Expr.Adeq DD Θ' e`), and coverage
does not read the subject's regions, so each restored region is asked to be
typed by `Θ'` at a declared type (`hQ`). -/
theorem Adequate.le_merge {Θ' : Theta} {b : Boot} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {M : MEnv} {S : Store} {e₁ e : Expr} {Q : Finset Region}
    (hin : Adequate DD FD Θ' (invScope b Γ Sg C A N U M S e₁)) (he : Expr.Adeq DD Θ' e)
    (hQ : ∀ R ∈ Q, ∃ τ, Θ' R = some τ ∧ Declared DD τ) :
    Adequate DD FD Θ' (invScope b Γ Sg C (A.restoreSet Q) N U M S e) := by
  have hreg : ∀ R ∈ (invScope b Γ Sg C (A.restoreSet Q) N U M S e).compRegions FD,
      R ∈ (invScope b Γ Sg C A N U M S e₁).compRegions FD ∨ R ∈ Q := by
    intro R hR
    rcases invScope_compRegions_cases hR with h | h
    · by_cases hq : R ∈ Q
      · exact Or.inr hq
      · left
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨A, by simp [invScope], ?_⟩)))
        simpa [AEnv.regionsOcc, AEnv.restoreSet, hq] using h
    · exact Or.inl (h e₁ A)
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hin
  refine ⟨fun R hR => ?_, i2, ⟨fun e' he' => ?_, i3.2⟩, i4, i5, i6, i7, fun R hR => ?_, i9⟩
  · rcases hreg R hR with h | h
    · exact i1 R h
    · obtain ⟨τ, hτ, -⟩ := hQ R h; simp [hτ]
  · simp only [invScope, List.mem_singleton] at he'; subst he'; exact he
  · rcases hreg R hR with h | h
    · exact i8 R h
    · exact hQ R h

/-- A located type's adequacy reads `Θ` at its region alone. -/
theorem LTyAdeq.congr {Θ₁ Θ₂ : Theta} {t : LTy} (h : Θ₂ t.loc.pos.region = Θ₁ t.loc.pos.region)
    (ht : LTyAdeq DD Θ₁ t) : LTyAdeq DD Θ₂ t := by
  simp only [LTyAdeq, LocAdeq, LTy.Coherent, h] at ht ⊢; exact ht

/-! ### The `let`-descent keeps `Θ` -/

theorem DNode.descendLet_theta : ∀ (k : ℕ) (n m : DNode DD FD), n.descendLet k = some m → m.theta = n.theta
  | 0, n, m, h => by simp only [DNode.descendLet, Option.some.injEq] at h; subst h; rfl
  | k + 1, .e _ _ (.tLet (D₁ := D₁) ..), m, h => by
    simp only [DNode.descendLet] at h
    exact DNode.descendLet_theta k (DNode.e _ _ D₁) m h
  | k + 1, .e _ _ (.tVar ..), m, h | k + 1, .e _ _ (.tLoc ..), m, h | k + 1, .e _ _ (.tCase ..), m, h
  | k + 1, .e _ _ (.tStart ..), m, h | k + 1, .e _ _ (.tAdvTags ..), m, h | k + 1, .e _ _ (.tAdvField ..), m, h
  | k + 1, .e _ _ (.tAfter ..), m, h | k + 1, .e _ _ (.tData ..), m, h | k + 1, .e _ _ (.tApp ..), m, h
  | k + 1, .e _ _ (.tRegion ..), m, h | k + 1, .p _ _ _, m, h => by simp [DNode.descendLet] at h

/-! ### Small facts the assembly reads -/

theorem Ctx.letregions_fill (E : Ctx) (r : Expr) {p : Region × Ty} (h : p ∈ r.letregions) :
    p ∈ (E.fill r).letregions := by
  induction E with
  | hole => exact h
  | letC x t E e₂ ih => simp [Ctx.fill, Expr.letregions, ih]

theorem BStep.callOut_mem {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') {lout : Loc}
    (h : B.callOut = some lout) : lout ∈ r.locs := by
  cases B with
  | app f locs vs =>
    simp only [BStep.callOut] at h
    simp only [Expr.locs, List.mem_append]
    exact Or.inl (List.mem_of_getElem? h)
  | _ => simp [BStep.callOut] at h

/-- Restoring `φ` keys at regions the term names keeps environment-name
containment: a `φ` entry names no atom. -/
theorem Grounded.restoreSet {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv}
    {e : Expr} (h : Grounded FD Γ Sg C A N U M e) {Q : Finset Region} (hQ : ∀ R ∈ Q, R ∈ e.regions) :
    Grounded FD Γ Sg C (A.restoreSet Q) N U M e := by
  refine ⟨fun a ha => h.1 ?_, fun R hR => ?_⟩
  · rcases ha with ((((ha | ha) | ha) | ha) | ha) | ha
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ha))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
    · obtain ⟨R, F, π, hR, hF⟩ := ha
      by_cases hq : R ∈ Q
      · simp [AEnv.restoreSet, hq] at hR
      · simp only [AEnv.restoreSet, hq, if_false] at hR
        exact Or.inl (Or.inl (Or.inr ⟨R, F, π, hR, hF⟩))
    · exact Or.inl (Or.inr ha)
    · exact Or.inr ha
  · rcases hR with ((((hR | hR) | hR) | hR) | hR) | hR
    · exact h.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hR)))))
    · exact h.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hR)))))
    · exact h.2 (Or.inl (Or.inl (Or.inl (Or.inr hR))))
    · by_cases hq : R ∈ Q
      · exact Or.inl (Or.inr (hQ R hq))
      · have : (A R).isSome := by simpa [AEnv.regionsOcc, AEnv.restoreSet, hq] using hR
        exact h.2 (Or.inl (Or.inl (Or.inr this)))
    · exact h.2 (Or.inl (Or.inr hR))
    · exact h.2 (Or.inr hR)

theorem AEnv.WF.restoreSet {Θ' : Theta} {A : AEnv} (h : AEnv.WF DD Θ' A) (Q : Finset Region) :
    AEnv.WF DD Θ' (A.restoreSet Q) := by
  intro R F hR
  by_cases hq : R ∈ Q
  · simp [AEnv.restoreSet, hq] at hR
  · simp only [AEnv.restoreSet, hq, if_false] at hR; exact h R F hR

/-- An atom no binder of the subject takes is free for the derivation. -/
theorem freeAtom_of_notBound {J : Judg} (D : HasType DD FD Θ J) {x : Atom} (h : x ∉ J.e.boundAtoms) :
    FreeAtom (DNode.e _ J D) x := by
  rintro ⟨a, B, b, hB, hb, rfl⟩
  exact h (DNode.binder_mem_bound a _ _ hB hb)

/-- At a D-App contraction the redex's typing node is its T-App, whose output
is the call's, at a position of a declared type; the region typing
environment and the renaming do not move. -/
theorem le_app_node {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') {lout : Loc} (hl : B.callOut = some lout)
    {Jr : Judg} (Dr : HasType DD FD Θ Jr) (hr : Jr.e = r) :
    Θ' = Θ ∧ B.renaming = .id ∧ (DNode.e _ Jr Dr).rule = .tApp ∧ (DNode.e _ Jr Dr).resLoc = lout ∧
      ∃ τR τo, Θ lout.pos.region = some τR ∧ TypeAt DD τR lout.pos.path τo := by
  cases B with
  | app f locs vs =>
    simp only [BStep.callOut] at hl
    cases Dr with
    | tApp Γ Sg C A N U f' ts xs body locs' vs' lout' τro hfun hshape hlocs hcons hout hR hτ =>
      simp only [Expr.app.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      rw [hl] at hout; cases hout
      exact ⟨rfl, rfl, rfl, rfl, τro, ts.res.ty, hR, hτ⟩
    | _ => simp at hr
  | _ => simp [BStep.callOut] at hl

theorem AObs.loc_atoms {A : AEnv} {q : Pos} {l : Loc} (h : AObs DD Θ A q (.loc l)) : l.atom ∈ A.atoms := by
  rcases h.2 with ⟨-, h⟩ | ⟨F, L, hF, hL, h⟩
  · cases h
  · cases h; exact ⟨q.region, F, q.path, hF, hL⟩

theorem AObs.loc_entry {A : AEnv} {q : Pos} {l : Loc} (h : AObs DD Θ A q (.loc l)) :
    ∃ F, A q.region = some (.started F) ∧ F q.path = some l.atom ∧ l.pos = q := by
  rcases h.2 with ⟨-, h⟩ | ⟨F, L, hF, hL, h⟩
  · cases h
  · cases h; exact ⟨F, hF, hL, rfl⟩

theorem AObs.not_loc_unstarted {A : AEnv} {q : Pos} {l : Loc} (h : AObs DD Θ A q (.loc l))
    (hA : A q.region = some .unstarted) : False := by
  obtain ⟨F, hF, -⟩ := h.loc_entry; rw [hA] at hF; cases hF

theorem AObs.of_entry {A : AEnv} (hwf : AEnv.WF DD Θ A) {R : Region} {F : Path → Option Atom} {π : Path}
    {a : Atom} (hR : A R = some (.started F)) (hF : F π = some a) : AObs DD Θ A ⟨R, π⟩ (.loc ⟨a, ⟨R, π⟩⟩) := by
  obtain ⟨τ, hτ, hpath⟩ := hwf R F hR
  exact ⟨⟨τ, hτ, (hpath π).1 (by simp [hF])⟩, Or.inr ⟨F, a, hR, hF, rfl⟩⟩

/-- A renamed allocation environment names the original's atoms, or the atom
an atom renaming renames to. -/
theorem Renaming.aenv_atoms_sub (ρ : Renaming) (X : AEnv) {a : Atom} (h : a ∈ (ρ.aenv X).atoms) :
    a ∈ X.atoms ∨ ∃ L Lf, ρ = .atom L Lf ∧ a = Lf := by
  cases ρ with
  | id => exact Or.inl h
  | atom L Lf =>
    simp only [Renaming.aenv] at h
    rw [AtomRen.aenv_atoms] at h
    obtain ⟨a₀, h₀, rfl⟩ := h
    by_cases he : a₀ = L
    · right; exact ⟨L, Lf, rfl, by simp [Atom.rename, he]⟩
    · left; rw [AtomRen.rename_ne he]; exact h₀
  | region R Rf =>
    left
    obtain ⟨R', F, π, hR, hF⟩ := h
    simp only [Renaming.aenv, RegRen.aenv, mapKeys] at hR
    split_ifs at hR with hex
    cases hv : X (Classical.choose hex) with
    | none => rw [hv] at hR; cases hR
    | some s =>
      rw [hv] at hR
      simp only [Option.map_some, Option.some.injEq] at hR
      subst hR
      exact ⟨_, F, π, hv, hF⟩


theorem BStep.menv_eq {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') {l : Loc} (h : (M l).isSome) :
    M' l = M l := by
  have hlM : l.atom ∈ M.atoms := ⟨l, h, rfl⟩
  have upd : ∀ (k : Loc) (c : Cursor), k.atom ∉ M.atoms → Function.update M k (some c) l = M l := by
    intro k c hk
    rw [Function.update_of_ne (fun (he : l = k) => hk (he ▸ hlM))]
  cases B with
  | letVal => rfl
  | letRegion => rfl
  | dataCon => rfl
  | app => rfl
  | letLocStart L R τ e Lf c hτ hc hfresh => exact upd _ _ hfresh.1
  | letLocTags L L' ρ K e Lf c hc hfresh => exact upd _ _ hfresh.1
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hfresh => exact upd _ _ hfresh.1
  | letLocAfter L L' ρ τ' e Lf c c' hc Dv hfresh => exact upd _ _ hfresh.1
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd hf₀ self
      hLfs hLnd hfresh =>
    rw [MEnv.extendList_notKey]
    intro e he hel
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
    have hkL : Lfs.getD k ⟨0⟩ ∈ Lfs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hk; omega)]
      exact List.getElem_mem _
    exact (hfresh _ hkL).1 (by rw [← hel] at hlM; exact hlM)

theorem MEnv.extendList_keys {M : MEnv} : ∀ (es : List (Loc × Cursor)) {l : Loc},
    (M.extendList es l).isSome → (M l).isSome ∨ ∃ e ∈ es, e.1 = l
  | [], l, h => Or.inl h
  | (k, c) :: es, l, h => by
    rcases MEnv.extendList_keys (M := Function.update M k (some c)) es h with h | ⟨e, he, rfl⟩
    · by_cases hk : l = k
      · exact Or.inr ⟨(k, c), List.mem_cons_self .., hk.symm⟩
      · rw [Function.update_of_ne hk] at h; exact Or.inl h
    · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, rfl⟩

/-- A contraction binds `M` anew only at locations on regions its redex names. -/
theorem BStep.menv_new {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') {l : Loc} (h : (M' l).isSome) :
    (M l).isSome ∨ l.pos.region ∈ r.regions := by
  have upd : ∀ (k : Loc) (c : Cursor), k.pos.region ∈ r.regions →
      (Function.update M k (some c) l).isSome → (M l).isSome ∨ l.pos.region ∈ r.regions := by
    intro k c hk h
    by_cases e : l = k
    · subst e; exact Or.inr hk
    · rw [Function.update_of_ne e] at h; exact Or.inl h
  cases B with
  | letVal => exact Or.inl h
  | letRegion => exact Or.inl h
  | dataCon => exact Or.inl h
  | app => exact Or.inl h
  | letLocStart L R τ e Lf c hτ hc hfresh =>
    exact upd _ _ (by simp [Expr.regions, Expr.locs, locRegions, Loc.root]) h
  | letLocTags L L' ρ K e Lf c hc hfresh => exact upd _ _ (by simp [Expr.regions, Expr.locs, locRegions]) h
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hfresh =>
    exact upd _ _ (by simp [Expr.regions, Expr.locs, locRegions]) h
  | letLocAfter L L' ρ τ' e Lf c c' hc Dv hfresh => exact upd _ _ (by simp [Expr.regions, Expr.locs, locRegions]) h
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs =>
    rcases MEnv.extendList_keys _ h with h | ⟨e, he, rfl⟩
    · exact Or.inl h
    · right
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
      have : (casePos ls.pos K m k).region = ls.pos.region := by
        simp only [casePos]; split_ifs <;> rfl
      simp only [this, Expr.regions, Expr.locs, Val.locs, locRegions, List.map_append, List.map_cons,
        List.mem_append, List.mem_cons]
      simp

/-- Scope discipline at a `let`, atoms: an atom occurring in the bound
expression is bound by no binder of the continuation. -/
theorem singlyBound_let_scope_atoms {L₀ : Atom} {R₀ : Region} {x : Var} {t : LTy} {e₁ e₂ : Expr}
    (hsb : SinglyBound (.letE x t e₁ e₂) FD L₀ R₀) : ∀ a ∈ e₁.atoms, a ∉ e₂.boundAtoms := by
  intro a ha hb
  obtain ⟨⟨a', b⟩, hb', rfl⟩ := List.mem_map.1 hb
  have hbin : (a', b) ∈ (Expr.letE x t e₁ e₂).atomBinders := by simp [Expr.atomBinders, hb']
  have hscope := hsb.2.2.1 _ hbin
  have h₂ := Expr.count_atomBinder e₂ a' b hb'
  have h₁ : 0 < e₁.atoms.count a' := List.count_pos_iff.2 ha
  have hlet : e₁.atoms.count a' + e₂.atoms.count a' ≤ (Expr.letE x t e₁ e₂).atoms.count a' := by
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.count_append,
      List.count_cons]
    omega
  simp only at hscope
  omega

/-- A name locally provided at `e₁` (an atom or region of `e₁`, or one the
contraction freshens, fresh for the whole `let`) avoids `e₂`. -/
theorem le_local_avoids {L₀ : Atom} {R₀ : Region} {x : Var} {t : LTy} {e₁ e₂ : Expr}
    (hsb : SinglyBound (.letE x t e₁ e₂) FD L₀ R₀) {fa : List Atom} {fr : List Region}
    (hfa : ∀ a ∈ fa, a ∉ (Expr.letE x t e₁ e₂).atoms) (hfr : ∀ R ∈ fr, R ∉ (Expr.letE x t e₁ e₂).regions)
    {l : Loc} (h : LocLocal e₁ fa fr l) : l.Avoids e₂ := by
  have he₂a : ∀ a ∈ e₂.atoms, a ∈ (Expr.letE x t e₁ e₂).atoms := fun a ha => by
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append] at ha ⊢
    exact Or.inr (Or.inr ha)
  have he₂r : ∀ R ∈ e₂.regions, R ∈ (Expr.letE x t e₁ e₂).regions := fun R hR => by
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.mem_cons, List.mem_append] at hR ⊢
    tauto
  refine ⟨fun a ha hb => ?_, fun R hR hb => ?_⟩
  · rw [Set.mem_singleton_iff] at ha; subst ha
    rcases h.1 with h' | h'
    · exact singlyBound_let_scope_atoms hsb _ h' hb
    · exact hfa _ h' (he₂a _ (Expr.boundAtoms_atoms hb))
  · rw [Set.mem_singleton_iff] at hR; subst hR
    rcases h.2 with h' | h'
    · exact singlyBound_let_scope hsb .hole rfl _ h' hb
    · exact hfr _ h' (he₂r _ (Expr.regionBinders_mem_regions hb))

section
variable (b : Boot)

set_option maxHeartbeats 8000000 in
/-- lem:preservation-le, from the inner package, with the value restriction
(`hvalue`), the inner item rp:cenv's added entry (`hcval`), and the binder
discipline of the reassembled term (`hsingly`, `le_singly`).
The inner package reveals `V`
(members at the region D-LetRegion reveals); the carried continuation is read
at `Θ''` (lem:world-weaken), transported to the inner output, and weakened by
`V` (lem:weaken-u); the outer package carries the same `V`. -/
theorem le_package_core {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A₁ : AEnv} {N₁ U₁ : LocSet} {Ao : AEnv} {No Uo : LocSet} {x : Var} {τ₁ : Ty} {l : Loc} {E' : Ctx}
    {r : Expr} {e₂ : Expr} {t : LTy}
    (D₁ : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩)
    (D₂ : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A₁, N₁, U₁,
      Ao, No, Uo, e₂, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}
    (hyp : ConfigHyps DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l (E'.fill r) e₂ t D₁ D₂)
      S M Ntgt Utgt F)
    {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r' : Expr}
    (B : BStep DD FD ((Ctx.letC x ⟨τ₁, l⟩ E' e₂).fill r) Θ S M r Θ'' S'' M'' r')
    (hWF : WholeFresh (DD := DD) (FD := FD) F B)
    (D₁m : HasType DD FD Θ ((⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩ : Judg).restrict
      (Qle A (E'.fill r) e₂)))
    (hq : QRestriction (Qle A (E'.fill r) e₂) M ⟨_, D₁m⟩ ⟨_, D₁⟩)
    {Sg₁ : LocSet} {C₁ : CEnv} {A₁'' : AEnv} {N₁'' U₁'' : LocSet} {A₁''' : AEnv} {V : LocSet}
    {D₁'' : HasType DD FD Θ'' ⟨((⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩ : Judg).restrict (Qle A (E'.fill r) e₂)).Γ, Sg₁, C₁, A₁'', N₁'', U₁'', A₁''',
      (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.locSet ((⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩ : Judg).restrict (Qle A (E'.fill r) e₂)).N',
      (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.locSet ((⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩ : Judg).restrict (Qle A (E'.fill r) e₂)).U' ∪ V,
      E'.fill r', (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.lty ((⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩ : Judg).restrict (Qle A (E'.fill r) e₂)).t⟩}
    (hpk : CasePackage b Θ _ D₁m Ntgt Utgt S M Θ'' S'' M'' (E'.fill r') (F.plug (.letC x ⟨τ₁, l⟩ .hole e₂)) E' r r'
      (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)) Sg₁ C₁ A₁'' N₁'' U₁'' A₁''' V D₁'')
    (hcval : ∀ {Sg'' : LocSet} {C'' : CEnv} {A'' : AEnv} {N'' U'' : LocSet} {A''' : AEnv} {V'' : LocSet}
      {D'' : HasType DD FD Θ'' ⟨Γ, Sg'', C'', A'', N'', U'', A''',
        (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.locSet N₁,
        (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.locSet U₁ ∪ V'',
        E'.fill r', (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.lty ⟨τ₁, l⟩⟩},
      CasePackage b Θ _ D₁m Ntgt Utgt S M Θ'' S'' M'' (E'.fill r') (F.plug (.letC x ⟨τ₁, l⟩ .hole e₂)) E' r r'
        (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)) Sg'' C'' A'' N'' U'' A''' V'' D'' →
      CValueAt B C C'')
    (hvalue : LEValueOK B D₂)
    (hsingly : SinglyBound (E'.fill r') FD b.L b.R →
      SinglyBound (.letE x ⟨τ₁, l⟩ (E'.fill r') e₂) FD b.L b.R) :
    PackageWithV DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l (E'.fill r) e₂ t D₁ D₂)
      Ntgt Utgt S M F (.letC x ⟨τ₁, l⟩ E' e₂) B V
      (fun Sg'' C'' A'' N'' U'' A''' n => Sg'' = Sg₁ ∧ C'' = C₁ ∧
        A'' = A₁''.restoreSet (Qle A (E'.fill r) e₂) ∧ N'' = N₁'' ∧ U'' = U₁'' ∧
        (∃ c, n.children[0]? = some c ∧ c.outA = A₁'''.restoreSet (Qle A (E'.fill r) e₂)) ∧
        TOut (DD := DD) (Θ := Θ'') (B.renaming.aenv A₁) (B.renaming.aenv Ao)
          (A₁'''.restoreSet (Qle A (E'.fill r) e₂)) A''' (B.renaming.pos '' tracesW D₂.traces)) := by
  revert D₁''
  set h := Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂ with hh
  intro D₁'' hpk
  have hcv := hcval hpk
  obtain ⟨⟨hΘ, hVfr, hUoff, hset, hgr₁, hsb₁, hinv₁, hsenv, hcenv₁, hcenv₂, hagN, hagK, hent, hlrkey,
    hcone₁, hcone₂, hpend, hfwd, hloc⟩, hwfA'', hwfA''', hsorts₁⟩ := hpk
  have hρ : (B.reWhole h).renaming = B.renaming := BStep.reWhole_renaming h B
  have hfA' : (B.reWhole h).freshAtoms = B.freshAtoms := BStep.reWhole_freshAtoms h B
  have hfR' : (B.reWhole h).freshRegions = B.freshRegions := BStep.reWhole_freshRegions h B
  rw [hρ] at hset hsenv hcenv₁ hcenv₂ hagN hagK hcone₁ hcone₂ hUoff hlrkey
  rw [BStep.reWhole_boundLoc h B, BStep.reWhole_boundEntry h B] at hcenv₂
  rw [BStep.reWhole_callOut h B, BStep.reWhole_lrFresh h B] at hcone₁
  rw [BStep.reWhole_callOut h B] at hcone₂
  rw [BStep.reWhole_lrFresh h B] at hVfr hUoff hlrkey
  obtain ⟨hinv, hdis, hgr, hLocs, hsb, ⟨Droot, hrt, hccR, hsortR⟩, hMwf⟩ := hyp
  have hccD := Rooted.cc hrt hccR
  have hcc₁ : D₁.ClauseComplete := hccD.1
  have hcc₂ : D₂.ClauseComplete := hccD.2
  have hwf : WfDecl DD := hinv.2.1
  -- the names the contraction freshens
  have hfa : ∀ a ∈ B.freshAtoms, AtomFreshEnvs a Γ Sg C A N U ∧
      a ∉ (Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂).atoms := by
    intro a ha
    have hd := B.freshAtoms_fresh a ha
    exact ⟨(lem_env_in_config (S := S) hgr).1 a ⟨hd.1, hWF.1 a ha, hd.2.2⟩, hd.2.1⟩
  have hfr : ∀ R ∈ B.freshRegions, RegionFreshEnvs R Γ Sg C A N U ∧
      R ∉ (Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂).regions := by
    intro R hR
    have hd := B.freshRegions_fresh R hR
    exact ⟨(lem_env_in_config (S := S) hgr).2.1 R ⟨hd.1, hd.2.1, hWF.2 R hR, hd.2.2.2.1⟩, hd.2.2.1⟩
  -- LE-B: carrying the continuation
  obtain ⟨D₂ρ, hcc₂ρ, hW₂ρ, hMA₂ρ, hcorr⟩ := le_carry_rename B E' rfl D₁ hcc₁ D₂ hcc₂ hsb hfa hfr
  rw [hρ, hfA', hfR'] at hloc
  rw [hfA'] at hent
  have hfaL : ∀ a ∈ B.freshAtoms, a ∉ (Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂).atoms := fun a ha => (hfa a ha).2
  have hfrL : ∀ R ∈ B.freshRegions, R ∉ (Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂).regions :=
    fun R ha => (hfr R ha).2
  have hregloc : ∀ R, RegionLocal (E'.fill r) B.freshRegions R → R ∉ e₂.boundRegions := by
    intro R hR hb
    rcases hR with h' | h'
    · exact singlyBound_let_scope hsb .hole rfl _ h' hb
    · exact hfrL _ h' (by
        have := Expr.regionBinders_mem_regions hb
        simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
          List.mem_cons, List.mem_append] at this ⊢
        tauto)
  -- the atom a `letloc` contraction renames from is absent from `e₂` and from `C`
  have hatom : ∀ L Lf, B.renaming = .atom L Lf →
      L ∉ e₂.atoms ∧ AtomFreshEnvs L Γ Sg C A N U ∧ B.freshAtoms = [Lf] := by
    intro L Lf hB
    rcases B.renaming_cases with hid | ⟨L', Lf', b', hB', hbin, hfA⟩ | ⟨R, Rf, b', hB', -, -⟩
    · rw [hB] at hid; cases hid
    · rw [hB] at hB'; simp only [Renaming.atom.injEq] at hB'; obtain ⟨rfl, rfl⟩ := hB'
      exact ⟨(singlyBound_let_scope_atom hsb .hole rfl (Ctx.atomBinders_fill E' r hbin)).1,
        B.renaming_atom_fresh hB D₁ E' rfl, hfA⟩
    · rw [hB] at hB'; cases hB'
  -- weaken-gs and weaken-c
  have hSsub : B.renaming.locSet Sg ∪ {l} ⊆ Sg₁ ∪ {l} := Set.union_subset_union_left _ hsenv
  have havS : ∀ l' ∈ Sg₁ ∪ {l}, l' ∉ B.renaming.locSet Sg ∪ {l} → l'.Avoids e₂ := by
    intro l' h1 h2
    rcases h1 with h1 | h1
    · exact le_local_avoids hsb hfaL hfrL (hloc.2.1 l' h1 (fun h => h2 (Or.inl h)))
    · exact absurd (Or.inr h1) h2
  have havoid : ∀ k le, C₁ k = some le → B.renaming.cenv C k = none →
      k.Avoids e₂ ∧ (∀ l' ∈ le.locs, l'.Avoids e₂) ∧ ∀ R ∈ le.bareRegions, R ∉ e₂.boundRegions := by
    intro k le h1 h2
    obtain ⟨hk, hl', hR⟩ := hloc.2.2.2.2.1 k le h1 h2
    exact ⟨le_local_avoids hsb hfaL hfrL hk, fun l' h' => le_local_avoids hsb hfaL hfrL (hl' l' h'),
      fun R h' => hregloc R (hR R h')⟩
  have hadd : ∀ k le, C₁ k = some le → B.renaming.cenv C k = none →
      k.atom ∉ (B.renaming.cenv C).atoms ∧ k.atom ∉ e₂.atoms ∧
      ∀ Θn a J (D' : HasType DD FD Θn J), (DNode.e _ _ D₂ρ).subAt a = some (.e _ J D') →
        (DNode.e _ J D').rule = .tApp → ∀ πc, PathOf DD J.t.ty πc → πc ≠ [] →
          le.pred ≠ some ⟨J.t.loc.atom, J.t.loc.pos.extend πc⟩ := by
    intro k le h1 h2
    obtain ⟨L, hB, -⟩ := BStep.boundLoc_atom B (hcenv₂ k le h1 h2).1
    obtain ⟨hL₂, hLin, hfA⟩ := hatom L k.atom hB
    have hkf := hfa k.atom (by rw [hfA]; exact List.mem_singleton_self _)
    have hCeq : B.renaming.cenv C = C := by rw [hB]; exact AtomRen.cenv_self_ne hLin.2.2.1
    have hbe : B.boundEntry = some le := hcv k le h1 h2
    refine ⟨by rw [hCeq]; exact hkf.1.2.2.1, fun h' => hkf.2 (by
      simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
        List.mem_append] at h' ⊢
      exact Or.inr (Or.inr h')), ?_⟩
    intro Θn a J D' hm' hr πc hπ hne
    have hc := hcorr L k.atom hB
    obtain ⟨m, hm⟩ := (hc a).2 _ hm'
    obtain ⟨m'', hm'', hrule, hj⟩ := (hc a).1 m hm
    rw [hm'] at hm''; cases hm''
    cases m with
    | p _ J₀ D₀ => simp [DNode.JRel] at hj
    | e Θm J₀ D₀ =>
      simp only [DNode.JRel] at hj
      subst hj
      have hr₀ : (DNode.e _ J₀ D₀).rule = .tApp := hrule.trans hr
      have hin : J₀.t.loc ∈ e₂.locs :=
        DNode.sub_subjLocs a _ _ hm _ (DNode.resLoc_subj (Or.inr hr₀))
      have hne' : J₀.t.loc.atom ≠ L := fun he => hL₂ (he ▸ List.mem_map_of_mem hin)
      have ht : (AtomRen.judg L k.atom J₀).t = J₀.t := AtomRen.lty_self_ne hne'
      rw [ht] at hπ ⊢
      exact hvalue le hbe Θm a J₀ D₀ hm hr₀ πc hπ hne
  obtain ⟨D₂c, hcc₂c, hW₂c, hMA₂c⟩ := le_carry_weaken D₂ρ hcc₂ρ hSsub havS hcenv₁ havoid hadd
  -- LE-A: restoring the dropped families
  have hcc₁'' : D₁''.ClauseComplete := ReductPackage.cc_of_invariant D₁'' hinv₁ rfl
  have hQmem : ∀ R ∈ (Qle A (E'.fill r) e₂), R ∈ e₂.regions ∧ A R = some .unstarted ∧ R ∉ (E'.fill r).regions :=
    fun R hR => mem_Qle.1 hR
  have hQwhole : ∀ R ∈ (Qle A (E'.fill r) e₂), R ∈ (Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂).regions := by
    intro R hR
    have := (hQmem R hR).1
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.mem_cons, List.mem_append] at this ⊢
    tauto
  -- the region a D-LetRegion contraction renames is bound in `e₁`, and so is no member of `Q'`
  have hsrcQ : ∀ R Rf, B.renaming = .region R Rf → R ∉ (Qle A (E'.fill r) e₂) ∧ Rf ∉ (Qle A (E'.fill r) e₂) := by
    intro R Rf hB
    rcases B.renaming_cases with hid | ⟨L', Lf', b', hB', -, -⟩ | ⟨R', Rf', b', hB', hbin, hfR⟩
    · rw [hB] at hid; cases hid
    · rw [hB] at hB'; cases hB'
    · rw [hB] at hB'; simp only [Renaming.region.injEq] at hB'; obtain ⟨rfl, rfl⟩ := hB'
      refine ⟨fun hq => (hQmem R hq).2.2 ?_, fun hq => hfrL Rf (by rw [hfR]; simp) (hQwhole Rf hq)⟩
      exact Expr.regionBinders_mem_regions (List.mem_map_of_mem (f := Prod.fst)
        (Ctx.regionBinders_fill E' r hbin))
  have hρnone : ∀ (X : AEnv), ∀ R ∈ (Qle A (E'.fill r) e₂), B.renaming.aenv (X.removeSet (Qle A (E'.fill r) e₂)) R = none := by
    intro X R hR
    cases hB : B.renaming with
    | id => simp [Renaming.aenv, AEnv.removeSet, hR]
    | atom L Lf => simp [Renaming.aenv, AtomRen.aenv, AEnv.removeSet, hR]
    | region R₀ Rf =>
      obtain ⟨h₀, hf⟩ := hsrcQ R₀ Rf hB
      simp only [Renaming.aenv]
      cases hv : RegRen.aenv R₀ Rf (X.removeSet (Qle A (E'.fill r) e₂)) R with
      | none => rfl
      | some s =>
        exfalso
        simp only [RegRen.aenv, mapKeys] at hv
        split_ifs at hv with hex
        obtain ⟨he, hs⟩ := Classical.choose_spec hex
        set R₁ := Classical.choose hex
        have hR₁ : R₁ ∉ (Qle A (E'.fill r) e₂) := fun hq => by simp [AEnv.removeSet, hq] at hs
        by_cases h₁ : R₁ = R₀
        · rw [h₁] at he; simp only [Region.rename, if_true] at he; exact hf (he ▸ hR)
        · simp only [Region.rename, h₁, if_false] at he; exact hR₁ (he ▸ hR)
  have hA''Q : ∀ R ∈ (Qle A (E'.fill r) e₂), A₁'' R = none := by
    intro R hR
    by_contra hne
    have hsome : (A₁'' R).isSome := Option.ne_none_iff_isSome.1 hne
    have hnone := hρnone A R hR
    rcases (hloc.2.2.2.2.2.1 R hsome hnone).1 with h' | h'
    · exact (hQmem R hR).2.2 h'
    · exact hfrL R h' (hQwhole R hR)
  have hQ'' : ∀ R ∈ (Qle A (E'.fill r) e₂), A₁'' R = none ∧ R ∉ (E'.fill r').boundRegions := fun R hR =>
    ⟨hA''Q R hR, le_restore_hkey B E' (hQmem R hR).2.2 (hQwhole R hR)⟩
  obtain ⟨D₁r⟩ := D₁''.restoreQ' (Qle A (E'.fill r) e₂) hcc₁'' hQ''
  -- LE-C: reconciling the allocation environments
  have hA₁keys : ∀ R Rf, B.renaming = .region R Rf → ∀ r₀, (A₁ r₀).isSome → r₀ ≠ Rf := by
    intro R Rf hB r₀ hr₀ he
    subst he
    rcases B.renaming_cases with hid | ⟨L', Lf', b', hB', -, -⟩ | ⟨R', Rf', b', hB', -, hfR⟩
    · rw [hB] at hid; cases hid
    · rw [hB] at hB'; cases hB'
    · rw [hB] at hB'; simp only [Renaming.region.injEq] at hB'; obtain ⟨rfl, rfl⟩ := hB'
      have hRf := hfr r₀ (by rw [hfR]; simp)
      rcases D₁.outKeys hcc₁ r₀ hr₀ with h' | h'
      · exact hRf.1.2.2.2.1 h'
      · exact hRf.2 (by
          have := Expr.regionBinders_mem_regions h'
          simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
            List.mem_cons, List.mem_append] at this ⊢
          tauto)
  -- a region of `Q'` is a key of `A`, typed by `Θ` at a declared datatype (adequacy)
  have hQθ : ∀ R ∈ (Qle A (E'.fill r) e₂), ∃ τ, Θ R = some τ ∧ Declared DD τ := by
    intro R hR
    refine hinv.2.2.2.2.2.2.2.2.2.2.1 R (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, by simp [invScope], ?_⟩))))
    show (A R).isSome
    rw [(hQmem R hR).2.1]; rfl
  have hA₁Q : ∀ R ∈ (Qle A (E'.fill r) e₂), A₁ R = some .unstarted := by
    intro R hR
    obtain ⟨τ, hτ, -⟩ := hQθ R hR
    have hA : AObs DD Θ A ⟨R, []⟩ .phi := ⟨⟨τ, hτ, .nil τ⟩, Or.inl ⟨(hQmem R hR).2.1, rfl⟩⟩
    have hnw : (⟨R, []⟩ : Pos) ∉ tracesW D₁.traces := fun hw => (hQmem R hR).2.2 (D₁.tracesW_region hw)
    exact AObs.phi_unstarted ((D₁.obs_of_not_written hcc₁ hnw .phi).2 hA)
  have hρA₁ : ∀ R', (∀ R₀ Rf, B.renaming = .region R₀ Rf → R' ≠ R₀ ∧ R' ≠ Rf) →
      B.renaming.aenv A₁ R' = (A₁ R').map (fun s => match s with | .unstarted => .unstarted | s => s) ∨
        ∃ L Lf, B.renaming = .atom L Lf ∧ B.renaming.aenv A₁ R' = (A₁ R').map (AtomRen.astate L Lf) := by
    intro R' hR'
    cases hB : B.renaming with
    | id => left; cases h : A₁ R' with
      | none => simp [Renaming.aenv, h]
      | some s => cases s <;> simp [Renaming.aenv, h]
    | atom L Lf => right; exact ⟨L, Lf, rfl, rfl⟩
    | region R₀ Rf =>
      left
      obtain ⟨h₀, hf⟩ := hR' R₀ Rf hB
      simp only [Renaming.aenv]
      have := RegRen.aenv_apply (R := R₀) (hA₁keys R₀ Rf hB) hf
      simp only [Region.rename, h₀, if_false] at this
      rw [this]
      cases h : A₁ R' with
      | none => rfl
      | some s => cases s <;> rfl
  have hQρ : ∀ R ∈ (Qle A (E'.fill r) e₂), B.renaming.aenv A₁ R = some .unstarted := by
    intro R hR
    have hne : ∀ R₀ Rf, B.renaming = .region R₀ Rf → R ≠ R₀ ∧ R ≠ Rf := fun R₀ Rf hB =>
      ⟨fun he => (hsrcQ R₀ Rf hB).1 (he ▸ hR), fun he => (hsrcQ R₀ Rf hB).2 (he ▸ hR)⟩
    rcases hρA₁ R hne with h' | ⟨L, Lf, -, h'⟩ <;> rw [h', hA₁Q R hR] <;> rfl
  have hrm : ∀ R' ∉ (Qle A (E'.fill r) e₂), B.renaming.aenv (A₁.removeSet (Qle A (E'.fill r) e₂)) R' = B.renaming.aenv A₁ R' := fun R' hR' =>
    B.renaming.aenv_removeSet_eq hR' fun R₀ Rf hB => ⟨(hsrcQ R₀ Rf hB).1, hA₁keys R₀ Rf hB⟩
  obtain ⟨Jm, Dm, hdescm, hJm⟩ := D₁m.descend_fill E' r rfl
  obtain ⟨Jr, Dr, hdesc₁, hre, -⟩ := D₁.descend_fill E' r rfl
  -- `D₁^-`'s redex node is `D₁`'s with `A` restricted
  have hJmr : Jm.A = Jr.A.removeSet (Qle A (E'.fill r) e₂) := by
    have hr := hq.2 (List.replicate E'.depth 0)
    rw [DNode.descendLet_subAt _ _ _ hdescm, DNode.descendLet_subAt _ _ _ hdesc₁] at hr
    simp only [DNode.Judgment, DNode.JudgR, Sum.inl.injEq] at hr
    rw [hr.2]; rfl
  -- the call's output position stands off `Q'`
  have hlQ : ∀ lout, B.callOut = some lout → ∀ q ∈ descKeys DD Θ'' lout.pos,
      q.region ∉ Qle A (E'.fill r) e₂ := by
    intro lout hl q hq hqQ
    have hin : lout ∈ (E'.fill r).locs := Ctx.locs_fill' E' (B.callOut_mem hl)
    exact (hQmem _ hqQ).2.2 (by rw [hq.1]; exact Expr.regions_mem_loc hin)
  have hJobs : ∀ q : Pos, q.region ∉ Qle A (E'.fill r) e₂ → ∀ o,
      AObs DD Θ'' Jm.A q o ↔ AObs DD Θ'' Jr.A q o := by
    intro q hq o; rw [hJmr]; exact AObs.congr_region (by simp [AEnv.removeSet, hq]) o
  have hcone : ConeExR DD Θ'' (DNode.e _ Jm Dm).inA A₁''' (B.renaming.aenv (A₁.removeSet (Qle A (E'.fill r) e₂)))
      (B.renaming.locSet N₁) B.lrFresh B.callOut :=
    ⟨hcone₁, fun lout hl hq => hcone₂ lout _ hl hdescm hq⟩
  have hcca : ∀ lout, B.callOut = some lout →
      ConeInv DD Θ'' lout (DNode.e _ Jm Dm).inA (B.renaming.aenv (A₁.removeSet (Qle A (E'.fill r) e₂))) (B.renaming.locSet N₁) →
      ∀ q ∈ D₂c.mustAgree, q ∈ coneIn DD Θ'' lout.pos → AObs DD Θ'' (DNode.e _ Jm Dm).inA q (.loc ⟨lout.atom, q⟩) := by
    intro lout hl hinv q hq hqC
    obtain ⟨hΘeq, hid, hKr, hKl, -⟩ := le_app_node B hl Dr hre
    have hlQ' := hlQ lout hl
    subst hΘeq
    rw [hMA₂c, hMA₂ρ, hid] at hq
    simp only [Renaming.pos, Set.image_id'] at hq
    simp only [hid, Renaming.aenv, Renaming.locSet_id] at hinv
    have hK := DNode.descendLet_subAt _ _ _ hdesc₁
    have hA₁obs : ∀ q ∈ descKeys DD Θ'' lout.pos, ∀ o,
        AObs DD Θ'' (A₁.removeSet (Qle A (E'.fill r) e₂)) q o ↔ AObs DD Θ'' A₁ q o := fun q hq o =>
      AObs.congr_region (by simp [AEnv.removeSet, hlQ' q hq]) o
    obtain ⟨hc1, -⟩ := cor_call_cone_agreement hwf D₁ D₂ hccD hsb hK hKr
      (fun l' hl' => hKl ▸ hinv.1 l' hl') (hKl ▸ hinv.2.1)
      (fun q' hq' o => by
        rw [hKl] at hq'
        exact ((hA₁obs q' hq' o).symm.trans (hinv.2.2 q' hq' o)).trans (hJobs q' (hlQ' q' hq') o))
    have h₁ := hc1 q hq (hKl ▸ hqC)
    rw [hKl] at h₁
    exact (hJobs q (hlQ' q hqC.1) _).2 h₁
  have hfrMA : ∀ q ∈ D₂c.mustAgree, q.region ∉ B.lrFresh := by
    intro q hq hqf
    rw [hMA₂c, hMA₂ρ] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    have hreg := D₂.mustAgree_region hq₀
    have hne : ∀ R₀ Rf, B.renaming = .region R₀ Rf → q₀.region ≠ R₀ := by
      intro R₀ Rf hB he
      rcases B.renaming_cases with hid | ⟨L', Lf', b', hB', -, -⟩ | ⟨R', Rf', b', hB', hbin, -⟩
      · rw [hB] at hid; cases hid
      · rw [hB] at hB'; cases hB'
      · rw [hB] at hB'; simp only [Renaming.region.injEq] at hB'; obtain ⟨rfl, rfl⟩ := hB'
        exact (singlyBound_let_scope_region hsb .hole rfl (Ctx.regionBinders_fill E' r hbin)).1 (he ▸ hreg)
    exact hfrL _ (B.pos_lrFresh hne hqf) (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
        List.mem_cons, List.mem_append] at hreg ⊢
      tauto)
  have hout : ∀ lout, B.callOut = some lout → lout.atom ∉ e₂.boundAtoms ∧ lout.pos.region ∉ e₂.boundRegions := by
    intro lout hl
    have hin : lout ∈ (E'.fill r).locs := Ctx.locs_fill' E' (B.callOut_mem hl)
    exact ⟨singlyBound_let_scope_atoms hsb _ (List.mem_map_of_mem hin),
      singlyBound_let_scope hsb .hole rfl _ (Expr.regions_mem_loc hin)⟩
  have hkey : ∀ R, ((A₁'''.restoreSet (Qle A (E'.fill r) e₂)) R).isSome → B.renaming.aenv A₁ R = none → R ∉ e₂.boundRegions :=
    le_continuation_hkey_assembled hsb .hole E' rfl B D₁'' rfl hcc₁''
      (lem_aenv_domain_grows D₁ hcc₁).1 (fun R hR => by show (A R).isSome; rw [(hQmem R hR).2.1]; rfl)
      (fun R hR => (hQmem R hR).2.2) (fun R h₁ h₂ => (hloc.2.2.2.2.2.1 R h₁ h₂).1)
  have hwfA₁ : AEnv.WF DD Θ'' (A₁'''.restoreSet (Qle A (E'.fill r) e₂)) := by
    intro R F hR
    by_cases hq : R ∈ (Qle A (E'.fill r) e₂)
    · rw [AEnv.restoreSet_mem hq] at hR; cases hR
    · rw [AEnv.restoreSet_ne hq] at hR; exact hwfA''' R F hR
  -- the entries `A₁'''` observes at the revealed region avoid `e₂`'s binders: the
  -- region is fresh, and its family's atoms are locally provided at `e₁` (rp:local)
  have hfav : ∀ q o, q.region ∈ B.lrFresh → AObs DD Θ'' A₁''' q o →
      q.region ∉ e₂.boundRegions ∧ ∀ l' : Loc, o = .loc l' → l'.atom ∉ e₂.boundAtoms := by
    intro q o hf ho
    refine ⟨hregloc _ (Or.inr (B.lrFresh_sub _ hf)), fun l' hol hb => ?_⟩
    subst hol
    obtain ⟨F', hF', hF'π, -⟩ := AObs.loc_entry ho
    have hat := (hloc.2.2.2.2.2.2.2.2 q.region (by rw [hF']; rfl) (hlrkey _ hf)).2 F' q.path l'.atom hF' hF'π
    rcases hat with h' | h'
    · exact singlyBound_let_scope_atoms hsb _ h' hb
    · exact hfaL _ h' (Expr.atoms_letE_right (Expr.boundAtoms_atoms hb))
  obtain ⟨A''', D₂t, hcc₂t, hTO⟩ :=
    le_reconcile hwf B D₂c hcc₂c (Qle A (E'.fill r) e₂) hcone hcca hQρ hrm hfrMA hout hkey hfav hwfA₁
  -- LE-D': the revealed members, added to the continuation's consumable sets
  -- (lem:weaken-u): they avoid `e₂` (locally provided at `e₁`), and `e₂` consumes
  -- nothing at the revealed region (it names no fresh region)
  have hVav : ∀ l' ∈ V, l'.Avoids e₂ := fun l' hl' => le_local_avoids hsb hfaL hfrL (hloc.1 l' hl')
  have hVcons : V ∩ D₂t.consumed = ∅ := by
    ext l'
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hl' hc
    exact hfrL _ (B.lrFresh_sub _ (hVfr l' hl').1) (Expr.regions_letE_right (D₂t.consumed_regions l' hc))
  obtain ⟨D₂w, hs₂w⟩ := D₂t.weakenU_shape V hVav hVcons
  have hcc₂w : D₂w.ClauseComplete := HasType.cc_of_shape hs₂w.shape hcc₂t
  -- the cone clause, restored and carried through the transport (coneExR_step)
  have hconeQ : ConeExR DD Θ'' Jr.A (A₁'''.restoreSet (Qle A (E'.fill r) e₂)) (B.renaming.aenv A₁) (B.renaming.locSet N₁)
      B.lrFresh B.callOut := by
    refine ⟨fun q => ?_, fun lout hl ⟨q, hqC, hq⟩ => ?_⟩
    · by_cases hqQ : q.region ∈ (Qle A (E'.fill r) e₂)
      · exact Or.inl fun o => AObs.congr_region (by rw [AEnv.restoreSet_mem hqQ, hQρ _ hqQ]) o
      · have e1 : ∀ o, AObs DD Θ'' (A₁'''.restoreSet (Qle A (E'.fill r) e₂)) q o ↔ AObs DD Θ'' A₁''' q o :=
          AObs.congr_region (AEnv.restoreSet_ne hqQ)
        have e2 : ∀ o, AObs DD Θ'' (B.renaming.aenv (A₁.removeSet (Qle A (E'.fill r) e₂))) q o ↔ AObs DD Θ'' (B.renaming.aenv A₁) q o :=
          AObs.congr_region (hrm _ hqQ)
        rcases hcone.1 q with h' | hf | ⟨lout, hl, hC, hlo⟩
        · exact Or.inl fun o => (e1 o).trans ((h' o).trans (e2 o))
        · exact Or.inr (Or.inl hf)
        · exact Or.inr (Or.inr ⟨lout, hl, hC, (e1 _).2 hlo⟩)
    · have hqQ := hlQ lout hl q hqC.1
      have e1 : ∀ o, AObs DD Θ'' (A₁'''.restoreSet (Qle A (E'.fill r) e₂)) q o ↔ AObs DD Θ'' A₁''' q o :=
        AObs.congr_region (AEnv.restoreSet_ne hqQ)
      have e2 : ∀ o, AObs DD Θ'' (B.renaming.aenv (A₁.removeSet (Qle A (E'.fill r) e₂))) q o ↔ AObs DD Θ'' (B.renaming.aenv A₁) q o :=
        AObs.congr_region (hrm _ hqQ)
      have hne : ¬ ObsEq DD Θ'' A₁''' (B.renaming.aenv (A₁.removeSet (Qle A (E'.fill r) e₂))) q := fun h' =>
        hq fun o => (e1 o).trans ((h' o).trans (e2 o))
      have hinv := hcone.2 lout hl ⟨q, hqC, hne⟩
      refine ⟨hinv.1, hinv.2.1, fun q' hq' o => ?_⟩
      have hq'Q := hlQ lout hl q' hq'
      exact (AObs.congr_region (hrm _ hq'Q) o).symm.trans ((hinv.2.2 q' hq' o).trans (hJobs q' hq'Q o))
  have hcall : ∀ lout, B.callOut = some lout → AObs DD Θ'' Jr.A lout.pos (.loc lout) ∧
      ∃ τR τo, Θ'' lout.pos.region = some τR ∧ TypeAt DD τR lout.pos.path τo := by
    intro lout hl
    obtain ⟨hΘeq, -, hKr, hKl, τR, τo, hR, hτ⟩ := le_app_node B hl Dr hre
    subst hΘeq
    have := (DNode.app_in hKr).2
    rw [hKl] at this
    exact ⟨this, τR, τo, hR, hτ⟩
  have hcx := coneExR_step hcall D₂c hcc₂c (fun lout hl => freeAtom_of_notBound D₂c (hout lout hl).1) hTO hconeQ
  -- LE-D: rebuilding
  have hlty : B.renaming.lty ⟨τ₁, l⟩ = ⟨τ₁, l⟩ := by
    rcases B.renaming_cases with hid | ⟨L', Lf', b', hB', hbin, -⟩ | ⟨R', Rf', b', hB', hbin, -⟩
    · rw [hid]; exact Renaming.lty_id _
    · rw [hB']
      exact AtomRen.lty_self_ne (singlyBound_let_scope_atom hsb .hole rfl (Ctx.atomBinders_fill E' r hbin)).2.1
    · rw [hB']
      exact LTy.mapLoc_self (RegRen.loc_self
        (singlyBound_let_scope_region hsb .hole rfl (Ctx.regionBinders_fill E' r hbin)).2.1)
  have hJr : Judg.restore (Qle A (E'.fill r) e₂) ⟨Γ, Sg₁, C₁, A₁'', N₁'', U₁'', A₁''', (B.reWhole h).renaming.locSet N₁,
        (B.reWhole h).renaming.locSet U₁ ∪ V, E'.fill r', (B.reWhole h).renaming.lty ⟨τ₁, l⟩⟩ =
      ⟨Γ, Sg₁, C₁, A₁''.restoreSet (Qle A (E'.fill r) e₂), N₁'', U₁'', A₁'''.restoreSet (Qle A (E'.fill r) e₂), B.renaming.locSet N₁,
        B.renaming.locSet U₁ ∪ V, E'.fill r', ⟨τ₁, l⟩⟩ := by
    simp only [Judg.restore, hρ, hlty]
  let D'' : HasType DD FD Θ'' ⟨Γ, Sg₁, C₁, A₁''.restoreSet (Qle A (E'.fill r) e₂), N₁'', U₁'', A''', B.renaming.locSet No,
      B.renaming.locSet Uo ∪ V, (Ctx.letC x ⟨τ₁, l⟩ E' e₂).fill r', B.renaming.lty t⟩ :=
    .tLet Γ Sg₁ C₁ (A₁''.restoreSet (Qle A (E'.fill r) e₂)) N₁'' U₁'' (A₁'''.restoreSet (Qle A (E'.fill r) e₂)) (B.renaming.locSet N₁)
      (B.renaming.locSet U₁ ∪ V) A''' (B.renaming.locSet No) (B.renaming.locSet Uo ∪ V) x τ₁ l (E'.fill r') e₂
      (B.renaming.lty t) (HasType.cast hJr D₁r) D₂w
  -- the keys of `A_o` are `A₁`'s (the continuation keeps its keys)
  have hAoA₁ : ∀ R, (Ao R).isSome ↔ (A₁ R).isSome := by
    intro R
    have := D₂.aenv_regions_eq hcc₂
    exact ⟨fun h => (Set.ext_iff.1 this R).1 h, fun h => (Set.ext_iff.1 this R).2 h⟩
  refine ⟨Sg₁, C₁, A₁''.restoreSet (Qle A (E'.fill r) e₂), N₁'', U₁'', A''', D'',
    ⟨rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, by rw [← hW₂ρ, ← hW₂c]; exact hTO⟩, ⟨?theta, ?vfr, ?uoff, ?settled,
    ?grounded, ?singly, ?inv, ?senv, ?cenv₁, ?cenv₂, ?agN, ?agK, ?ent, ?lrkey, ?cone₁, ?cone₂, ?pend, ?fwd, ?loc⟩,
    ?wf₁, ?wf₂, ?sorts⟩
  case theta => exact hΘ
  case vfr => exact hVfr
  case uoff =>
    -- a member of `U_oρ` is one of `U₁ρ` (off the revealed region, inner rp:outputs)
    -- or a location `e₂` names (no fresh region)
    intro l' hl' hf
    rcases D₂c.uCensus hcc₂c l' hl' with h' | h'
    · exact hUoff l' h' hf
    · exact hfrL _ (B.lrFresh_sub _ hf) (Expr.regions_letE_right (Expr.regions_mem_loc h'))
  case lrkey =>
    intro R hR
    have hRQ : R ∉ Qle A (E'.fill r) e₂ := fun hq => hfrL R (B.lrFresh_sub _ hR) (hQwhole R hq)
    have h₁ : B.renaming.aenv A₁ R = none := by rw [← hrm R hRQ]; exact hlrkey R hR
    cases h₂ : B.renaming.aenv Ao R with
    | none => rfl
    | some s =>
      have := B.renaming.aenv_keys_mono (fun R' h => (hAoA₁ R').1 h) R (by rw [h₂]; rfl)
      rw [h₁] at this; cases this
  case settled => exact hset
  case senv => exact hsenv
  case cenv₁ => exact hcenv₁
  case cenv₂ => exact hcenv₂
  case fwd => have e := BStep.reWhole_writeDest h B; rw [e] at hfwd; exact hfwd
  case wf₁ => exact hwfA''.restoreSet _
  case wf₂ => exact D₂w.awf_out hcc₂w hwfA₁
  case grounded =>
    have hg := hgr₁
    rw [Ctx.fill_plug] at hg
    refine Grounded.restoreSet hg fun R hR => Ctx.regions_fill' F ?_
    have := (hQmem R hR).1
    simp only [Ctx.fill, Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
      List.map_append, List.mem_cons, List.mem_append] at this ⊢
    tauto
  case pend =>
    intro DB DB'' hDB hDB''
    simp only [DNode.descendLet, Ctx.depth] at hDB hDB''
    obtain ⟨J₁'', D₁n, hdesc'', -⟩ := D₁''.descend_fill E' r' rfl
    have hinN : DB''.inN = N₁'' := by
      rw [DNode.descendLet_inN _ _ _ hDB'']; rfl
    have hinN' : (DNode.e _ J₁'' D₁n).inN = N₁'' := by
      rw [DNode.descendLet_inN _ _ _ hdesc'']; rfl
    have hp := hpend _ _ hdescm hdesc''
    rw [BStep.reWhole_pendUp h B, hinN'] at hp
    rw [hinN]
    have hr := hq.2 (List.replicate E'.depth 0)
    rw [DNode.descendLet_subAt _ _ _ hdescm, DNode.descendLet_subAt _ _ _ hDB] at hr
    -- the `let`-descent keeps `Θ`: both nodes are read at `Θ`
    have hθ : _ = DB.theta := (DNode.descendLet_theta _ _ _ hdescm).trans
      (DNode.descendLet_theta _ _ _ hDB).symm
    exact PendUp.of_restrict B hr.1 hr.2 hθ hp
  case cone₁ => exact hcx.1
  case cone₂ =>
    intro lout DB hl hDB hq'
    simp only [DNode.descendLet, Ctx.depth] at hDB
    rw [hdesc₁] at hDB; cases hDB
    exact hcx.2 lout hl hq'
  case agN =>
    rintro q ⟨lo, hlo, rfl⟩
    by_cases hW : lo.pos ∈ tracesW D₂c.traces
    · obtain ⟨o, ho⟩ := D₂c.obs_of_written hwf hcc₂c hW
      exact ⟨o, (hTO.1 _ hW o).2 ho, ho⟩
    · have hin : ∃ l' ∈ B.renaming.locSet N₁, l'.pos = lo.pos := by
        by_contra hne
        push_neg at hne
        exact hW (lem_nursery_write_geometry D₂c hcc₂c lo hlo hne)
      obtain ⟨o, h₁, h₂⟩ := hagN lo.pos hin
      replace h₂ : AObs DD Θ'' (B.renaming.aenv (A₁.removeSet (Qle A (E'.fill r) e₂))) lo.pos o := h₂
      have hqQ : lo.pos.region ∉ (Qle A (E'.fill r) e₂) := fun hq => by
        obtain ⟨-, h | ⟨F, L, h, -⟩⟩ := h₂ <;> rw [hρnone A₁ _ hq] at h <;> simp at h
      refine ⟨o, (hTO.2.1 _ hW o).2 ((AObs.congr_region (AEnv.restoreSet_ne hqQ) o).2 h₁), ?_⟩
      exact (D₂c.obs_of_not_written hcc₂c hW o).2 ((AObs.congr_region (hrm _ hqQ) o).1 h₂)
  case agK =>
    intro R hR
    by_cases hW : (⟨R, []⟩ : Pos) ∈ tracesW D₂c.traces
    · obtain ⟨o, ho⟩ := D₂c.obs_of_written hwf hcc₂c hW
      exact ⟨o, (hTO.1 _ hW o).2 ho, ho⟩
    · by_cases hRQ : R ∈ (Qle A (E'.fill r) e₂)
      · obtain ⟨τ, hτ, -⟩ := hQθ R hRQ
        have hφ : AObs DD Θ'' (A₁'''.restoreSet (Qle A (E'.fill r) e₂)) ⟨R, []⟩ .phi :=
          ⟨⟨τ, hΘ R τ hτ, .nil τ⟩, Or.inl ⟨AEnv.restoreSet_mem hRQ, rfl⟩⟩
        refine ⟨.phi, (hTO.2.1 _ hW _).2 hφ, (D₂c.obs_of_not_written hcc₂c hW _).2 ?_⟩
        exact (AObs.congr_region (show (A₁'''.restoreSet (Qle A (E'.fill r) e₂)) R = B.renaming.aenv A₁ R by
          rw [AEnv.restoreSet_mem hRQ, hQρ R hRQ]) _).1 hφ
      · have hRm : ((A.removeSet (Qle A (E'.fill r) e₂)) R).isSome := by simp [AEnv.removeSet, hRQ, hR]
        obtain ⟨o, h₁, h₂⟩ := hagK R hRm
        replace h₂ : AObs DD Θ'' (B.renaming.aenv (A₁.removeSet (Qle A (E'.fill r) e₂))) ⟨R, []⟩ o := h₂
        refine ⟨o, (hTO.2.1 _ hW o).2 ((AObs.congr_region (AEnv.restoreSet_ne hRQ) o).2 h₁), ?_⟩
        exact (D₂c.obs_of_not_written hcc₂c hW o).2 ((AObs.congr_region (hrm _ hRQ) o).1 h₂)
  case ent =>
    intro R F π a hR hF
    have hobs := AObs.of_entry (D₂w.awf_out hcc₂w hwfA₁) hR hF
    -- the outer judgment's six input components and its subject
    have hJe : ∀ y, y ∈ (E'.fill r).atoms ∨ y = l.atom ∨ y ∈ e₂.atoms →
        y ∈ (Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂).atoms := by
      intro y hy
      simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
        List.mem_append] at hy ⊢
      tauto
    have hin : a ∈ InputAtoms Γ Sg C A N U (E'.fill r).locs →
        a ∈ TEnv.atoms Γ ∨ a ∈ LocSet.atoms Sg ∨ a ∈ CEnv.atoms C ∨ a ∈ AEnv.atoms A ∨
          a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U ∨ a ∈ (Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂).atoms ∨
            a ∈ B.freshAtoms := by
      rintro ((((((h | h) | h) | h) | h) | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hJe a (Or.inl h))))))))
    have hlJ : a = l.atom → a ∈ (Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂).atoms := fun h => hJe a (Or.inr (Or.inl h))
    by_cases hW : (⟨R, π⟩ : Pos) ∈ tracesW D₂c.traces
    · have h₁ := (hTO.1 _ hW _).1 hobs
      rcases Renaming.aenv_atoms_sub _ _ (AObs.loc_atoms h₁) with ha | ⟨L, Lf, hB, rfl⟩
      · have hout₂ := lem_output_atoms D₂ hcc₂
        have hout₁ := lem_output_atoms D₁ hcc₁
        rcases hout₂ (Or.inl (Or.inl ha)) with ((((((h | h) | h) | h) | h) | h) | h)
        · rcases TEnv.atoms_update h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hlJ (Set.mem_singleton_iff.1 h))))))))
        · rcases LocSet.atoms_union_single h with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hlJ (Set.mem_singleton_iff.1 h))))))))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact hin (hout₁ (Or.inl (Or.inl h)))
        · exact hin (hout₁ (Or.inl (Or.inr h)))
        · exact hin (hout₁ (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hJe _ (Or.inr (Or.inr h)))))))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
        rw [(hatom L _ hB).2.2]; exact List.mem_singleton_self _
    · have h₁ := (hTO.2.1 _ hW _).1 hobs
      have hqQ : R ∉ (Qle A (E'.fill r) e₂) := fun hq => AObs.not_loc_unstarted h₁ (AEnv.restoreSet_mem hq)
      have h₂ := (AObs.congr_region (AEnv.restoreSet_ne hqQ) _).1 h₁
      obtain ⟨F', hR', hF', -⟩ := AObs.loc_entry h₂
      rcases hent R F' π a hR' hF' with h | h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (AEnv.atoms_removeSet h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hJe a (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  case sorts =>
    intro hs
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
    have hs' : Sorts DD Θ Sg C (A.removeSet (Qle A (E'.fill r) e₂)) N U M := by
      refine ⟨h1, h2, h3, h4, h5.subset fun R hR => ?_, h6, h7, fun R F hR => ?_⟩
      · simp only [Set.mem_setOf_eq, AEnv.removeSet] at hR ⊢
        split_ifs at hR
        · simp at hR
        · exact hR
      · simp only [AEnv.removeSet] at hR
        split_ifs at hR
        exact h8 R F hR
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hsorts₁ hs'
    refine ⟨g1, g2, g3, g4, ?_, g6, g7, g8.restoreSet _⟩
    refine (g5.union (Finset.finite_toSet (Qle A (E'.fill r) e₂))).subset fun R hR => ?_
    by_cases hq : R ∈ (Qle A (E'.fill r) e₂)
    · exact Or.inr hq
    · left; simpa [AEnv.restoreSet, hq] using hR
  case loc =>
    have mA : ∀ y, y ∈ (E'.fill r).atoms → y ∈ (Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂).atoms :=
      fun y hy => Expr.atoms_letE_left hy
    have mR : ∀ y, y ∈ (E'.fill r).regions → y ∈ (Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂).regions :=
      fun y hy => Expr.regions_letE_left hy
    have mAL : ∀ y, AtomLocal (E'.fill r) B.freshAtoms y →
        AtomLocal (Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂) B.freshAtoms y := fun y h =>
      h.imp (mA y) id
    have mRL : ∀ y, RegionLocal (E'.fill r) B.freshRegions y →
        RegionLocal (Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂) B.freshRegions y := fun y h =>
      h.imp (mR y) id
    have mLL : ∀ y, LocLocal (E'.fill r) B.freshAtoms B.freshRegions y →
        LocLocal (Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂) B.freshAtoms B.freshRegions y := fun y h =>
      ⟨mAL _ h.1, mRL _ h.2⟩
    have hAkeys : ∀ R₀ Rf, B.renaming = .region R₀ Rf → ∀ r₀, (A r₀).isSome → r₀ ≠ Rf := by
      intro R₀ Rf hB r₀ hr₀ he
      subst he
      rcases B.renaming_cases with hid | ⟨L', Lf', b', hB', -, -⟩ | ⟨R', Rf', b', hB', -, hfR⟩
      · rw [hB] at hid; cases hid
      · rw [hB] at hB'; cases hB'
      · rw [hB] at hB'; simp only [Renaming.region.injEq] at hB'; obtain ⟨rfl, rfl⟩ := hB'
        exact (hfr r₀ (by rw [hfR]; simp)).1.2.2.2.1 hr₀
    have hrmA : ∀ R' ∉ (Qle A (E'.fill r) e₂), B.renaming.aenv (A.removeSet (Qle A (E'.fill r) e₂)) R' = B.renaming.aenv A R' := fun R' hR' =>
      B.renaming.aenv_removeSet_eq hR' fun R₀ Rf hB => ⟨(hsrcQ R₀ Rf hB).1, hAkeys R₀ Rf hB⟩
    obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8⟩ := hloc
    refine ⟨fun y h1 => mLL _ (l0 y h1), fun y h1 h2 => mLL _ (l1 y h1 h2), fun y h1 h2 => mLL _ (l2 y h1 h2),
      fun y h1 h2 => mLL _ (l3 y h1 h2), fun k le h1 h2 => ?_, fun R h1 h2 => ?_,
      fun q l₁ l₂ h1 h2 hne => ?_, fun q l₁ l₂ h1 h2 hne => ?_, fun R h1 h2 => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := l4 k le h1 h2
      exact ⟨mLL _ a1, fun l' h' => mLL _ (a2 l' h'), fun R h' => mRL _ (a3 R h')⟩
    · by_cases hq : R ∈ (Qle A (E'.fill r) e₂)
      · exfalso
        have hsome : (B.renaming.aenv A R).isSome := B.renaming.aenv_fixed
          (by rw [(hQmem R hq).2.1]; rfl)
          (B.renaming_region_fix fun h' => (hQmem R hq).2.2 (Ctx.regions_fill h'))
        rw [h2] at hsome; cases hsome
      · rw [AEnv.restoreSet_ne hq] at h1
        obtain ⟨b1, b2⟩ := l5 R h1 (show B.renaming.aenv (A.removeSet (Qle A (E'.fill r) e₂)) R = none by rw [hrmA R hq]; exact h2)
        refine ⟨mRL _ b1, fun F π a hF ha => mAL _ (b2 F π a ?_ ha)⟩
        rwa [AEnv.restoreSet_ne hq] at hF
    · have hq : q.region ∉ (Qle A (E'.fill r) e₂) := fun hq => AObs.not_loc_unstarted h1 (AEnv.restoreSet_mem hq)
      obtain ⟨b1, b2⟩ := l6 q l₁ l₂ ((AObs.congr_region (AEnv.restoreSet_ne hq) _).1 h1)
        ((AObs.congr_region (hrmA _ hq) _).2 h2) hne
      exact ⟨mRL _ b1, mAL _ b2⟩
    · by_cases hW : q ∈ tracesW D₂c.traces
      · exact absurd (by
          have := AObs.functional ((hTO.1 q hW _).1 h1) h2
          cases this; rfl) hne
      · have h1' := (hTO.2.1 q hW _).1 h1
        have hq : q.region ∉ (Qle A (E'.fill r) e₂) := fun hq => AObs.not_loc_unstarted h1' (AEnv.restoreSet_mem hq)
        have h2' := (D₂c.obs_of_not_written hcc₂c hW _).1 h2
        obtain ⟨b1, b2⟩ := l7 q l₁ l₂ ((AObs.congr_region (AEnv.restoreSet_ne hq) _).1 h1')
          ((AObs.congr_region (hrm _ hq) _).2 h2') hne
        exact ⟨mRL _ b1, mAL _ b2⟩
    · -- a key of `A'''` that `A_oρ` lacks: the transport's key formula puts it in the
      -- restored first-premise output, off `Q'`, where `A₁ρ` lacks it too; its entries
      -- are at positions `D₂` does not write (else `A_oρ` would observe there)
      have hA₁ρ : B.renaming.aenv A₁ R = none := by
        cases h₃ : B.renaming.aenv A₁ R with
        | none => rfl
        | some s =>
          have := B.renaming.aenv_keys_mono (fun R' h => (hAoA₁ R').2 h) R (by rw [h₃]; rfl)
          rw [h2] at this; cases this
      rcases (hTO.2.2 R).1 h1 with hk | ⟨hk, -⟩
      · have hq : R ∉ (Qle A (E'.fill r) e₂) := fun hq => by rw [hQρ R hq] at hA₁ρ; cases hA₁ρ
        rw [AEnv.restoreSet_ne hq] at hk
        obtain ⟨b1, b2⟩ := l8 R hk
          (show B.renaming.aenv (A₁.removeSet (Qle A (E'.fill r) e₂)) R = none by rw [hrm R hq]; exact hA₁ρ)
        refine ⟨mRL _ b1, fun F π a hF ha => ?_⟩
        have hobs := AObs.of_entry (D₂w.awf_out hcc₂w hwfA₁) hF ha
        have hW : (⟨R, π⟩ : Pos) ∉ tracesW D₂c.traces := fun hW => by
          obtain ⟨F', hF', -⟩ := AObs.loc_entry ((hTO.1 _ hW _).1 hobs)
          simp only at hF'
          rw [h2] at hF'; cases hF'
        obtain ⟨F', hF', hF'π, -⟩ := AObs.loc_entry
          ((AObs.congr_region (AEnv.restoreSet_ne hq) _).1 ((hTO.2.1 _ hW _).1 hobs))
        exact mAL _ (b2 F' π a hF' hF'π)
      · rw [h2] at hk; cases hk
  case inv =>
    obtain ⟨hlog, hwf', hswf₁, hadq₁⟩ := hinv₁
    have hθoff : ∀ R, R ∉ B.freshRegions → Θ'' R = Θ R := fun R hR => B.theta_off_fresh hR
    refine ⟨hlog, hwf', ?_, ?_⟩
    · refine lem_inert_restore hswf₁ hA''Q fun R hR Lx π hπ hdef => ?_
      obtain ⟨c, π₀, π₁, τR, τ₀, c₀, hM₀, hpath, hΘR, hτ₀, hπ₁, hproj⟩ := hdef
      have hk : (M'' ⟨Lx, ⟨R, π₀⟩⟩).isSome := by rw [hM₀]; rfl
      rcases B.menv_new hk with hold | hnew
      · obtain ⟨τ, hτ, -⟩ := hQθ R hR
        have hτR : τ = τR := by have := hΘ R τ hτ; rw [hΘR] at this; exact (Option.some.inj this).symm
        subst hτR
        have hdef₀ : MDef DD Θ M ⟨Lx, ⟨R, π⟩⟩ :=
          ⟨c, π₀, π₁, τ, τ₀, c₀, by rw [← B.menv_eq hold]; exact hM₀, hpath, hτ, hτ₀, hπ₁, hproj⟩
        exact hinv.2.2.1.allocation.1 R (hQmem R hR).2.1 Lx π hdef₀.regPath hdef₀
      · exact (hQmem R hR).2.2 (Ctx.regions_fill hnew)
    · -- the reassembled term, read with its binders at `Θ''`: its first premise's subject by
      -- the inner invariant, its annotation and continuation as at `Θ` (they name no fresh
      -- region, where alone `Θ''` differs)
      have hold : Expr.Adeq DD Θ (Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂) := hinv.2.2.2.2.2.1.1 _ (by simp [invScope])
      have hnew : Expr.Adeq DD Θ'' ((Ctx.letC x ⟨τ₁, l⟩ E' e₂).fill r') := by
        refine ⟨LTyAdeq.congr (hθoff _ fun hf => hfrL _ hf ?_) hold.1, hadq₁.2.2.1.1 _ (by simp [invScope]),
          Expr.adeq_congr (fun R hR => hθoff R fun hf => hfrL _ hf (Expr.regions_letE_right hR)) hold.2.2⟩
        simp [Expr.regions, Expr.locs, locRegions]
      exact Adequate.le_merge hadq₁ hnew fun R hR => by
        obtain ⟨τ, hτ, hd⟩ := hQθ R hR
        exact ⟨τ, hΘ R τ hτ, hd⟩
  case singly => exact hsingly hsb₁

end

end SoCal

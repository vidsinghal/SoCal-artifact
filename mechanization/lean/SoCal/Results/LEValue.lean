/-
lem:preservation-le, weaken-c's value restriction (`LEValueOK`), assembled at
`D_root` (steps V0–V5 below).

The contracted `letloc` records an entry whose predecessor `⟨L', ρ⟩` is its own
argument. Were it `⟨L_out, ρ_out.π_v⟩` for a T-App `K` of `D₂` at output
`L_out^{ρ_out}` and non-empty `π_v`: `D_step` is a node of `D_root` up to the
restriction (V0), `L_out` is free there (V1), the root reads `A(ρ_out) = L_out`
and `L_out` is its own chain root (V2), the contracted rule's continuation or
first consumer yields a T-DataConstructor whose destination stands in the
root's pending set (V3), and the ascent and the refutation close it (V4, V5).
-/
import SoCal.Results.LEValueSite
import SoCal.Results.PreservationLE

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The entry a contracted `letloc` records names its own argument as its
predecessor. -/
theorem BStep.boundEntry_pred {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') {le : LocExpr} (hle : B.boundEntry = some le)
    {q : Loc} (hq : le.pred = some q) :
    (∃ L K e, r = .letloc ⟨L, q.pos⟩ (.advTags q K) e) ∨
      (∃ L K j τ' L₀ e, r = .letloc ⟨L, q.pos⟩ (.advField q K j ⟨τ', ⟨L₀, q.pos.child ⟨K, j⟩⟩⟩) e) ∨
      (∃ L τ' e, r = .letloc ⟨L, q.pos⟩ (.after ⟨τ', q⟩) e) := by
  cases B with
  | letLocStart => simp only [BStep.boundEntry, Option.some.injEq] at hle; subst hle; simp [LocExpr.pred] at hq
  | letLocTags L L' ρ K e Lf c hc hf =>
    simp only [BStep.boundEntry, Option.some.injEq] at hle; subst hle
    simp only [LocExpr.pred, Option.some.injEq] at hq; subst hq
    exact Or.inl ⟨L, K, e, rfl⟩
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hf =>
    simp only [BStep.boundEntry, Option.some.injEq] at hle; subst hle
    simp only [LocExpr.pred, Option.some.injEq] at hq; subst hq
    exact Or.inr (Or.inl ⟨L, K, j, τ', L₀, e, rfl⟩)
  | letLocAfter L L' ρ τ' e Lf c c' hc Dv hf =>
    simp only [BStep.boundEntry, Option.some.injEq] at hle; subst hle
    simp only [LocExpr.pred, Option.some.injEq] at hq; subst hq
    exact Or.inr (Or.inr ⟨L, τ', e, rfl⟩)
  | _ => simp [BStep.boundEntry] at hle

/-- A T-App's own root field-link premise, read at its node. -/
theorem DNode.app_link {n : DNode DD FD} (hr : n.rule = .tApp) : ¬ InFieldLinks n.inC n.resLoc := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink => exact hlink
    | _ => simp [DNode.rule] at hr

theorem HasType.letloc_rule {J : Judg} (D : HasType DD FD Θ J) {l : Loc} {le : LocExpr} {e : Expr}
    (he : J.e = .letloc l le e) : (DNode.e _ J D).rule ≠ .tVar ∧ (DNode.e _ J D).rule ≠ .tLoc := by
  cases D <;> first | (simp at he; done) | exact ⟨nofun, nofun⟩

theorem Pos.extend_eq_child {ρo ρ' : Pos} {πc : Path} {κ : Key} (hne : πc ≠ [])
    (h : ρo.extend πc = ρ'.child κ) : ρ' = ρo.extend πc.dropLast := by
  obtain ⟨hr, hp⟩ := Pos.mk.inj h
  have hsplit := List.dropLast_append_getLast hne
  rw [← hsplit, ← List.append_assoc] at hp
  obtain ⟨hp', -⟩ := List.append_inj' hp rfl
  cases ρ'
  simp only [Pos.extend] at hr hp' ⊢
  rw [hr, hp']

/-- Down a chain of first premises of T-Let nodes, `Θ` does not move; a tree of
the same rules at every address (a `Q`-restriction's source) is read at its
root's `Θ` at the same addresses. -/
theorem DNode.theta_along_lets : ∀ (k : ℕ) (n n₀ m m₀ : DNode DD FD),
    n.descendLet k = some m → n₀.subAt (List.replicate k 0) = some m₀ →
    (∀ a x x₀, n.subAt a = some x → n₀.subAt a = some x₀ → x.rule = x₀.rule) → m₀.theta = n₀.theta
  | 0, n, n₀, m, m₀, _, h₀, _ => by
    simp only [List.replicate, DNode.subAt, Option.some.injEq] at h₀; subst h₀; rfl
  | k + 1, .e _ _ (.tLet (D₁ := D₁) ..), n₀, m, m₀, h, h₀, hr => by
    simp only [DNode.descendLet] at h
    simp only [List.replicate_succ, DNode.subAt] at h₀
    cases hc : n₀.children[0]? with
    | none => rw [hc] at h₀; cases h₀
    | some c₀ =>
      rw [hc, Option.bind_some] at h₀
      have hrule : n₀.rule = .tLet := (hr [] _ _ rfl rfl).symm
      have hθ : c₀.theta = n₀.theta :=
        DNode.child_theta_of_ne (List.mem_of_getElem? hc) (by rw [hrule]; decide)
      rw [← hθ]
      refine DNode.theta_along_lets k (DNode.e _ _ D₁) c₀ m m₀ h h₀ fun a x x₀ hx hx₀ => ?_
      exact hr (0 :: a) x x₀ (by simp [DNode.subAt, DNode.children, hx]) (by simp [DNode.subAt, hc, hx₀])
  | k + 1, .e _ _ (.tVar ..), _, _, _, h, _, _ | k + 1, .e _ _ (.tLoc ..), _, _, _, h, _, _
  | k + 1, .e _ _ (.tCase ..), _, _, _, h, _, _ | k + 1, .e _ _ (.tStart ..), _, _, _, h, _, _
  | k + 1, .e _ _ (.tAdvTags ..), _, _, _, h, _, _ | k + 1, .e _ _ (.tAdvField ..), _, _, _, h, _, _
  | k + 1, .e _ _ (.tAfter ..), _, _, _, h, _, _ | k + 1, .e _ _ (.tData ..), _, _, _, h, _, _
  | k + 1, .e _ _ (.tApp ..), _, _, _, h, _, _ | k + 1, .e _ _ (.tRegion ..), _, _, _, h, _, _
  | k + 1, .p _ _ _, _, _, _, h, _, _ => by simp [DNode.descendLet] at h

section
variable (b : Boot)

set_option maxHeartbeats 2000000 in
/-- lem:preservation-le's value restriction: no entry a contracted `letloc`
records names, as its predecessor, a non-root position of the output family
of a T-App of `D₂`. -/
theorem le_value_ok {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A₁ : AEnv} {N₁ U₁ : LocSet} {Ao : AEnv} {No Uo : LocSet} {x : Var} {τ₁ : Ty} {l : Loc} {E' : Ctx}
    {r : Expr} {e₂ : Expr} {t : LTy}
    (D₁ : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩)
    (D₂ : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A₁, N₁, U₁,
      Ao, No, Uo, e₂, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}
    (hyp : ConfigHyps DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l (E'.fill r) e₂ t D₁ D₂)
      S M Ntgt Utgt F)
    {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r' : Expr}
    (B : BStep DD FD ((Ctx.letC x ⟨τ₁, l⟩ E' e₂).fill r) Θ S M r Θ'' S'' M'' r') :
    LEValueOK B D₂ := by
  intro le hle ΘKa aK JK DK hKa hKr πc hπ hne heq
  obtain ⟨hinv, -, -, -, hsb, ⟨Droot, hrt, hccR, hsortR⟩, hMwf⟩ := hyp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hswfR, houtR, hsbR, -⟩ := Rooted.node hrt hinv.2.2.1
  have hccD := Rooted.cc hrt hccR
  obtain ⟨D₀, Q₀, hd, hq, -, -⟩ := hrt
  obtain ⟨p, hp, -⟩ := hd.path
  obtain ⟨Jrt, Drt⟩ := Droot
  set E := DNode.e _ Jrt Drt with hE
  have hcc' : E.CC := hccR
  have hnd : E.boundList.Nodup := (List.nodup_append.1 (List.nodup_append.1 hsbR.1).1).1
  have hsc : E.Scoped := ⟨hnd, hsbR.2.2.1⟩
  set Dl := HasType.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l (E'.fill r) e₂ t D₁ D₂ with hDl
  -- V0: the call and the redex as nodes of `D_root`
  have hKl : (DNode.e _ _ Dl).subAt (1 :: aK) = some (DNode.e _ JK DK) := by
    simp only [DNode.subAt, hDl, DNode.children, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.bind_some]
    exact hKa
  obtain ⟨Kn, hKn₀, hKrule, hKj⟩ := hq.exists_node hKl
  obtain ⟨Jr, Dr, hdesc, hre, -⟩ := D₁.descend_fill E' r rfl
  have hRl : (DNode.e _ _ Dl).subAt (0 :: List.replicate E'.depth 0) = some (DNode.e _ Jr Dr) := by
    simp only [DNode.subAt, hDl, DNode.children, List.getElem?_cons_zero, Option.bind_some]
    exact DNode.descendLet_subAt _ _ _ hdesc
  obtain ⟨Rn, hRn₀, hRrule, hRj⟩ := hq.exists_node hRl
  have hKE : E.subAt (p ++ 1 :: aK) = some Kn := by rw [DNode.subAt_append_bind, hp]; exact hKn₀
  have hRE : E.subAt (p ++ 0 :: List.replicate E'.depth 0) = some Rn := by
    rw [DNode.subAt_append_bind, hp]; exact hRn₀
  cases Kn with
  | p _ _ _ => simp [DNode.Judgment, DNode.JudgR] at hKj
  | e ΘK J₀K D₀K =>
  -- the redex node is reached down T-Let first premises: it is read at `Θ`
  have hΘR : Rn.theta = Θ :=
    DNode.theta_along_lets (E'.depth + 1) (DNode.e _ _ Dl) (DNode.e _ _ D₀.2) _ _
      (by simpa [DNode.descendLet, hDl] using hdesc) (by simpa [List.replicate_succ] using hRn₀)
      fun a x x₀ hx hx₀ => by
        have := hq.2 a
        rw [hx, hx₀] at this
        exact this.1
  cases Rn with
  | p _ _ _ => simp [DNode.Judgment, DNode.JudgR] at hRj
  | e ΘR J₀r D₀r =>
  obtain rfl : Θ = ΘR := hΘR.symm
  simp only [DNode.Judgment, DNode.JudgR, Sum.inl.injEq] at hKj hRj
  have hKt : J₀K.t = JK.t := by rw [hKj]; rfl
  have hRe : J₀r.e = r := by rw [← hre, hRj]; rfl
  have hKr' : (DNode.e _ J₀K D₀K).rule = .tApp := hKrule ▸ hKr
  have hKres : (DNode.e _ J₀K D₀K).resLoc = JK.t.loc := hKt ▸ rfl
  -- V1: the output's atom is free in `D_root`
  have hLo₂ : JK.t.loc.atom ∈ e₂.atoms := by
    have := DNode.sub_subjLocs aK _ _ hKa _ (DNode.resLoc_subj (Or.inr hKr))
    exact List.mem_map_of_mem (f := fun l : Loc => l.atom) this
  obtain ⟨G, hG⟩ := hd.ctx
  have hJe : D₀.1.e = Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂ := by
    have := congrArg Judg.e hq.root
    simpa [Judg.restrict] using this.symm
  rw [hJe] at hG
  have hfree : FreeAtom E JK.t.loc.atom := by
    rcases B.boundEntry_pred hle heq with ⟨L, K, e, hr⟩ | ⟨L, K, j, τ', L₀, e, hr⟩ | ⟨L, τ', e, hr⟩ <;>
    · have hLo₁ : JK.t.loc.atom ∈ (E'.fill r).atoms := by
        apply Ctx.atoms_fill'
        rw [hr]; simp [Expr.atoms, Expr.locs, LocExpr.locs, locAtoms]
      have hsbG : SinglyBound (G.fill (.letE x ⟨τ₁, l⟩ (E'.fill r) e₂)) FD b.L b.R := by
        rw [← hG]; exact hsbR
      have := singlyBound_both_free hsbG hLo₁ hLo₂
      rw [← hG] at this
      exact freeAtom_of_notBound Drt this
  -- V2: the root reads the output at its position, and it is its own chain root there
  have hbK := DNode.boundary_of_rule hKE (by rw [hKr']; simp) false
  have hA0 : AObs DD Θ Jrt.A JK.t.loc.pos (.loc JK.t.loc) := by
    have h := (lem_call_output_stable Drt hccR hKE hKr' (by rw [hKres]; exact hfree) ([], false)
      (flow_sandwich E hcc' _ hbK).1).2
    rw [BoundaryA_at (show E.subAt [] = some E from rfl), hKres] at h
    exact h
  have hCR : ChainRoot Jrt.C JK.t.loc JK.t.loc := by
    refine ⟨rfl, fun h => DNode.app_link hKr' ?_, 0, fun _ => JK.t.loc.atom, rfl, rfl,
      fun i h₁ h₂ => absurd (h₁.trans h₂) (by omega)⟩
    rw [hKres]
    refine InFieldLinks.mono (fun k le' hk => ?_) h
    rw [DNode.inC_cAlong E _ _ hKE]
    exact DNode.cAlong_mono _ E hk
  -- the redex's subtree precedes the call
  have hrule₀ : (DNode.e _ _ D₀.2).rule = .tLet := by
    have := (hq.node (a := []) rfl rfl).1
    rw [← this]; rfl
  have hc₀ : ∃ c₀, E.subAt (p ++ [0]) = some c₀ := by
    have h := hRE
    rw [show p ++ 0 :: List.replicate E'.depth 0 = (p ++ [0]) ++ List.replicate E'.depth 0 by simp,
      DNode.subAt_append_bind] at h
    cases hs : E.subAt (p ++ [0]) with
    | none => rw [hs] at h; cases h
    | some c₀ => exact ⟨c₀, rfl⟩
  obtain ⟨c₀, hc₀⟩ := hc₀
  have hnv₀ : ¬ E.IsValuePremiseAt (p ++ [0]) := by
    rintro ⟨a₀, i, he, m, hm, hr⟩
    obtain ⟨rfl, -⟩ := List.append_inj' he rfl
    rw [hp] at hm; cases hm
    rw [hrule₀] at hr; simp at hr
  have hnvK : ¬ E.IsValuePremiseAt ((p ++ [1]) ++ aK) := fun hv =>
    (DNode.valuePremise_rule (by simpa using hKE) hv).elim (by rw [hKr']; simp) (by rw [hKr']; simp)
  have hRK : ∀ y ∈ Boundaries E, InSubtree (p ++ 0 :: List.replicate E'.depth 0) y →
      FlowLe E y (p ++ 1 :: aK, false) := by
    intro y hy ⟨s, hs⟩
    have h₁ := (flow_subtree_sandwich hcc' hc₀ hnv₀ hy ⟨List.replicate E'.depth 0 ++ s, by rw [hs]; simp⟩).2
    have h₂ : FlowEdge E (p ++ [0], true) (p ++ [1], false) :=
      ⟨p, _, hp, Or.inr (Or.inr (Or.inl ⟨hrule₀, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))⟩
    have h₃ := (flow_below E hcc' (c := p ++ [1]) aK _ (by simpa using hKE) hnvK).1
    rw [show p ++ 1 :: aK = (p ++ [1]) ++ aK by simp]
    exact (h₁.tail h₂).trans h₃
  -- V3–V5, by the contracted rule
  have hρne : (JK.t.loc.pos.extend πc).path ≠ [] := by simp [Pos.extend, hne]
  have hRr : (DNode.e _ J₀r D₀r).rule ≠ .tVar ∧ (DNode.e _ J₀r D₀r).rule ≠ .tLoc := by
    rcases B.boundEntry_pred hle heq with ⟨L, K, e, hr⟩ | ⟨L, K, j, τ', L₀, e, hr⟩ | ⟨L, τ', e, hr⟩ <;>
    exact HasType.letloc_rule D₀r (hRe.trans hr)
  have hbR := DNode.boundary_of_rule hRE hRr false
  have hRK₀ := hRK _ hbR ⟨[], by simp⟩
  have hfreeK : FreeAtom E (DNode.e _ J₀K D₀K).resLoc.atom := by rw [hKres]; exact hfree
  have hA0K : AObs DD Θ Jrt.A (DNode.e _ J₀K D₀K).resLoc.pos (.loc (DNode.e _ J₀K D₀K).resLoc) := by
    rw [hKres]; exact hA0
  have hCRK : ChainRoot Jrt.C (DNode.e _ J₀K D₀K).resLoc (DNode.e _ J₀K D₀K).resLoc := by rw [hKres]; exact hCR
  have close := fun {p₀ : List ℕ} {K₀ : DNode DD FD} {a₀ : Atom} {πv : Path} =>
    le_close (p₀ := p₀) (K₀ := K₀) (a₀ := a₀) (πv := πv) Drt hccR hinv.1 hswfR hMwf hsortR hsbR houtR hKE hKr'
      hfreeK hA0K hCRK
  rcases B.boundEntry_pred hle heq with ⟨L, K, e, hr⟩ | ⟨L, K, j, τ', L₀, e, hr⟩ | ⟨L, τ', e, hr⟩
  · obtain ⟨p₀, K₀, a₀, hK₀, hr₀, hres₀, hN₀, hcomp⟩ :=
      le_site_tags hccR hnd hsc houtR hRE (hRe.trans hr) hfree hρne hbK hRK
    exact close hK₀ hr₀ (by rw [hres₀, hKres]) (by rw [hKres]; exact hN₀) hcomp (Or.inl hne)
  · obtain ⟨p₀, K₀, a₀, hK₀, hr₀, hres₀, hN₀, hsub⟩ := le_site_field hccR hnd hsc hRE (hRe.trans hr) hfree
    have hb₀ := DNode.boundary_of_rule hK₀ (by rw [hr₀]; simp) false
    exact close hK₀ hr₀ (by rw [hres₀, hKres]) (by rw [hKres]; exact hN₀) (Or.inl (hRK _ hb₀ hsub)) (Or.inl hne)
  · obtain ⟨p₀, K₀, a₀, ρ', hK₀, hr₀, hres₀, hN₀, hcomp, hρ'⟩ :=
      le_site_after hccR houtR hRE (hRe.trans hr) hfree hρne hKE hKr' hRK₀
    rcases hρ' with rfl | ⟨ha₀, κ, hκ⟩
    · exact close hK₀ hr₀ (by rw [hres₀, hKres]) (by rw [hKres]; exact hN₀) hcomp (Or.inl hne)
    · have hρ'' := Pos.extend_eq_child hne hκ
      subst hρ''
      exact close (πv := πc.dropLast) hK₀ hr₀ (by rw [hres₀, hKres]) (by rw [hKres]; exact hN₀) hcomp
        (Or.inr (by rw [hKres]; exact ha₀))

/-- lem:preservation-le, with the value restriction discharged: the reduct
package of the whole step from the inner one, where the inner package's added
`C` entry is the one the contracted rule records (item rp:cenv, `hcval`).
The inner and the outer package are at one revealed set `V`. -/
theorem lem_preservation_le_cv {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A₁ : AEnv} {N₁ U₁ : LocSet} {Ao : AEnv} {No Uo : LocSet} {x : Var} {τ₁ : Ty} {l : Loc} {E' : Ctx}
    {r : Expr} {e₂ : Expr} {t : LTy}
    (D₁ : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩)
    (D₂ : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A₁, N₁, U₁,
      Ao, No, Uo, e₂, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}
    (hyp : ConfigHyps DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l (E'.fill r) e₂ t D₁ D₂)
      S M Ntgt Utgt F)
    (hfok : FunsOkCC DD FD Θ) {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r' : Expr}
    (B : BStep DD FD ((Ctx.letC x ⟨τ₁, l⟩ E' e₂).fill r) Θ S M r Θ'' S'' M'' r')
    (hWF : WholeFresh (DD := DD) (FD := FD) F B)
    (D₁m : HasType DD FD Θ ((⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩ : Judg).restrict
      (Qle A (E'.fill r) e₂)))
    (hq : QRestriction (Qle A (E'.fill r) e₂) M ⟨_, D₁m⟩ ⟨_, D₁⟩) {V : LocSet}
    (inner : PackageAtV DD FD Θ b D₁m Ntgt Utgt S M (F.plug (.letC x ⟨τ₁, l⟩ .hole e₂)) E'
      (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)) V)
    (hcval : ∀ {Sg'' : LocSet} {C'' : CEnv} {A'' : AEnv} {N'' U'' : LocSet} {A''' : AEnv} {V'' : LocSet}
      {D'' : HasType DD FD Θ'' ⟨Γ, Sg'', C'', A'', N'', U'', A''',
        (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.locSet N₁,
        (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.locSet U₁ ∪ V'',
        E'.fill r', (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.lty ⟨τ₁, l⟩⟩},
      CasePackage b Θ _ D₁m Ntgt Utgt S M Θ'' S'' M'' (E'.fill r') (F.plug (.letC x ⟨τ₁, l⟩ .hole e₂)) E' r r'
        (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)) Sg'' C'' A'' N'' U'' A''' V'' D'' →
      CValueAt B C C'') :
    PackageAtV DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l (E'.fill r) e₂ t D₁ D₂)
      Ntgt Utgt S M F (.letC x ⟨τ₁, l⟩ E' e₂) B V :=
  lem_preservation_le_of b D₁ D₂ hyp hfok B hWF D₁m hq inner hcval (le_value_ok b D₁ D₂ hyp B)


/-- lem:preservation-le with the components the document names: from the inner
package at `D_1^-` with components `Σ₁'', C₁'', A₁'', N₁'', U₁''` and `A₁'''`, the
package of the whole step with `Σ'' = Σ₁''`, `C'' = C₁''`, `A'' = A₁''^{+Q'}`,
`N'' = N₁''`, `U'' = U₁''`, and the reassembled T-Let's first premise ending at
`A₁'''^{+Q'}` (`restoreSet`), at the same `ρ` (`LEStmt` leaves them existential). `A'''` is the environment lem:transport
returns when it carries `D_2` from `ρA₁` to the restored output `A₁'''^{+Q'}`:
`TOut` at `ρA₁`, `D_2`'s output `ρA_o`, the restored output and `A'''`, over
`D_2`'s written positions under `ρ` (`lem_transport`'s output relation, which
fixes `A'''`'s keys and observations).
The inner and the outer package are at one revealed set `V`. -/
theorem lem_preservation_le_package {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A₁ : AEnv} {N₁ U₁ : LocSet} {Ao : AEnv} {No Uo : LocSet} {x : Var} {τ₁ : Ty} {l : Loc} {E' : Ctx}
    {r : Expr} {e₂ : Expr} {t : LTy}
    (D₁ : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩)
    (D₂ : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A₁, N₁, U₁,
      Ao, No, Uo, e₂, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}
    (hyp : ConfigHyps DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l (E'.fill r) e₂ t D₁ D₂)
      S M Ntgt Utgt F)
    (hfok : FunsOkCC DD FD Θ) {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r' : Expr}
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
      (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)) Sg₁ C₁ A₁'' N₁'' U₁'' A₁''' V D₁'') :
    PackageWithV DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l (E'.fill r) e₂ t D₁ D₂)
      Ntgt Utgt S M F (.letC x ⟨τ₁, l⟩ E' e₂) B V
      (fun Sg'' C'' A'' N'' U'' A''' n => Sg'' = Sg₁ ∧ C'' = C₁ ∧
        A'' = A₁''.restoreSet (Qle A (E'.fill r) e₂) ∧ N'' = N₁'' ∧ U'' = U₁'' ∧
        (∃ c, n.children[0]? = some c ∧ c.outA = A₁'''.restoreSet (Qle A (E'.fill r) e₂)) ∧
        TOut (DD := DD) (Θ := Θ'') (B.renaming.aenv A₁) (B.renaming.aenv Ao)
          (A₁'''.restoreSet (Qle A (E'.fill r) e₂)) A''' (B.renaming.pos '' tracesW D₂.traces)) := by
  refine lem_preservation_le_package_of b D₁ D₂ hyp hfok B hWF D₁m hq hpk (fun hpk' k le h1 h2 => ?_)
    (le_value_ok b D₁ D₂ hyp B)
  have e1 : (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming = B.renaming := by
    cases B <;> rfl
  have e2 : (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).boundEntry = B.boundEntry := by
    cases B <;> rfl
  have h := hpk'.1.2.2.2.2.2.2.2.2.2.1 k le h1 (by rw [e1]; exact h2)
  rw [e2] at h
  exact h.2

/-- lem:preservation-le (Preservation: D-Let-Ctx), as the skeleton states it
(`LEStmt`): `lem_preservation_le_cv`, with `hcval` supplied by the inner
package's own item rp:cenv, which names the entry the contracted rule
records.
The inner and the outer package are at one revealed set `V`. -/
theorem lem_preservation_le : LEStmt DD FD Θ b := by
  intro Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l E' r e₂ t D₁ D₂ S M Ntgt Utgt F hyp hfok Θ'' S'' M'' r' B hWF
    D₁m hq V inner
  refine lem_preservation_le_cv b D₁ D₂ hyp hfok B hWF D₁m hq inner (fun hpk k le h1 h2 => ?_)
  have e1 : (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming = B.renaming := by
    cases B <;> rfl
  have e2 : (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).boundEntry = B.boundEntry := by
    cases B <;> rfl
  have h := hpk.1.2.2.2.2.2.2.2.2.2.1 k le h1 (by rw [e1]; exact h2)
  rw [e2] at h
  exact h.2

end

end SoCal

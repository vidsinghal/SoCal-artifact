/-
Section "Progress": lem:progress-core (Progress, step-ready form) and
thm:progress (Progress).

The proof follows lem:progress-core's own: induction on the typing
derivation, on the rule lem:inversion fixes from the subject, through T-Let's
first premise (lem:descent). As the document's T-Let case says, the base step
is re-derived at the whole term, a rule's freshness premises reading the term
of the transition being derived; the induction therefore establishes, for the
redex it finds, a base step at every enclosing term `W`.

Sort hypotheses. The fresh picks exist because the objects the
freshness convention names are finite (the document's own reason): `Θ` and `M`
are finite by their sorts, and `M`'s keys carry distinct atoms, which the
T-LetLoc-Advance-Field case reads.
-/
import SoCal.Results.NoClash
import SoCal.Results.ProgressAux
import SoCal.Results.ClauseDistinct

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The number of leading `let`s, the induction measure. -/
def Expr.letDepth : Expr → ℕ
  | .letE _ _ e₁ _ => e₁.letDepth + 1
  | _ => 0

theorem Cursor.proj_replace_ne (c : Cursor) {κ κ' : Key} (g : Cursor) (h : κ' ≠ κ) :
    (c.replace κ g).proj [κ'] = c.proj [κ'] := by
  cases c with
  | mk i s => simp [Cursor.replace, Cursor.proj_cons, Function.update_of_ne h]

/-- Clause inversion: a clause judgment names its pattern's constructor and the
field vector `Ctors` gives it, of the binders' length. -/
theorem PatType.inv {J : PJudg} (P : PatType DD FD Θ J) :
    ∃ K bs e τs, J.pat = .mk K bs e ∧ InCtors DD J.scrut.ty K τs ∧ bs.length = τs.length ∧
      (∀ h (hh : h < bs.length) (hh' : h < τs.length), bs[h].2.ty = τs[h]) ∧
      ∀ h (hh : h < bs.length), (bs[h]'hh).2.loc.pos =
        casePos J.scrut.loc.pos K (numFactored τs J.scrut.ty) h := by
  cases P with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind =>
    refine ⟨K, bs, e, τs, rfl, hK, hn, fun h hh hh' => (hbind h hh hh').1, fun h hh => ?_⟩
    rw [(hbind h hh (hn ▸ hh)).2]
    simp only [casePos, Nat.succ_le_iff]

/-- Inversion at a variable subject: T-Var, reading `Γ`. -/
theorem HasType.inv_var {J : Judg} (D : HasType DD FD Θ J) {x : Var} (h : J.e = .val (.var x)) :
    J.Γ x = some J.t := by
  cases D <;> simp_all

/-- Inversion at a location value: T-Concrete-Loc. -/
theorem HasType.inv_locval {J : Judg} (D : HasType DD FD Θ J) {l : Loc}
    (h : J.e = .val (.locval l)) :
    J.t.loc = l ∧ l ∈ J.Sg ∧ (∃ τR, Θ l.pos.region = some τR ∧ TypeAt DD τR l.pos.path J.t.ty) ∧
      J.A' = J.A ∧ J.N' = J.N ∧ J.U' = J.U := by
  cases D with
  | tLoc Γ Sg C A N U τ τR l' hS hR hτ =>
    simp only [Expr.val.injEq, Val.locval.injEq] at h
    subst h
    exact ⟨rfl, hS, ⟨τR, hR, hτ⟩, rfl, rfl, rfl⟩
  | _ => simp_all

/-- The redex form of Progress. A step-ready derivation at `Γ = ∅` whose
subject is not a value exhibits `e = E[r]` and, at every enclosing term `W`,
a basic contraction of `r` whose fresh picks avoid `W`. -/
theorem progress_redex (b : Boot) {S : Store} {M : MEnv} (hΘ : Θ.Finite) (hM : MEnv.WF DD Θ M) :
    ∀ (n : ℕ) (J : Judg) (_D : HasType DD FD Θ J), J.e.letDepth = n →
      J.Γ = (fun _ => none) → StepReady DD FD Θ b S M J → ¬ J.e.IsVal →
      ∃ (E : Ctx) (r : Expr), J.e = E.fill r ∧ ∀ W : Expr,
        ∃ (Θ'' : Theta) (S'' : Store) (M'' : MEnv) (r' : Expr), Theta.Ext Θ Θ'' ∧
          Nonempty (BStep DD FD W Θ S M r Θ'' S'' M'' r') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro J D hn hΓ hready hnv
  have hwf := hready.1
  have hfuns := hready.2.1
  have hlog := hready.2.2.1
  have hcomp := hready.2.2.2.1
  have hcr := hready.2.2.2.2.1
  have hnur := hready.2.2.2.2.2.1
  have hfin : MapFinite M := hM.1
  -- a fresh atom and a fresh region, at any enclosing term
  have freshA : ∀ W, ∃ a, FreshAtomDyn FD M W a := fun W => by
    obtain ⟨l, hl, -, hfr⟩ := freshAtomDyn_exists_list (FD := FD) hfin W 1
    match l, hl with
    | [a], _ => exact ⟨a, hfr a (by simp)⟩
  have freshR : ∀ W, ∃ R, FreshRegionDyn FD Θ S M W R := fun W => by
    obtain ⟨l, hl, -, hfr⟩ := freshRegionDyn_exists_list (FD := FD) (S := S) hfin hΘ W 1
    match l, hl with
    | [R], _ => exact ⟨R, hfr R (by simp)⟩
  cases D with
  | tVar Γ Sg C A N U x τ τR l hx _ _ _ =>
    simp only at hΓ
    rw [hΓ] at hx
    cases hx
  | tLoc => exact absurd trivial hnv
  | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ =>
    by_cases hv : e₁.IsVal
    · cases e₁ with
      | val v =>
        refine ⟨.hole, _, rfl, fun W => ⟨Θ, S, M, _, fun _ _ h => h, ⟨BStep.letVal Θ S M x ⟨τ₁, l⟩ v e₂ D₂.clauseDistinct
          ((HasType.tLet Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l (.val v) e₂ t₂ D₁ D₂).noClash_letVal
            (fun y => congrFun hΓ y))⟩⟩⟩
      | _ => exact hv.elim
    · have hr₁ : StepReady DD FD Θ b S M ⟨Γ, Sg, C, A, N, U, A', N', U', e₁, ⟨τ₁, l⟩⟩ :=
        StepReady.letE (J := ⟨Γ, Sg, C, A, N, U, A'', N'', U'', .letE x ⟨τ₁, l⟩ e₁ e₂, t₂⟩)
          rfl hready _ rfl rfl rfl rfl rfl rfl rfl
      have hlt : e₁.letDepth < n := by simp only [Expr.letDepth] at hn; omega
      obtain ⟨E₁, r, he₁, hstep⟩ := ih _ hlt _ D₁ rfl hΓ hr₁ hv
      refine ⟨.letC x ⟨τ₁, l⟩ E₁ e₂, r, ?_, hstep⟩
      simp only at he₁
      simp [Ctx.fill, he₁]
  | tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hdistinct hcover Dpat =>
    cases v with
    | var x =>
      have hx := Dv.inv_var rfl
      simp only at hΓ hx
      rw [hΓ] at hx
      cases hx
    | locval l =>
      obtain ⟨hl, hS, ⟨τR, hR, hτ⟩, -⟩ := Dv.inv_locval rfl
      simp only at hl hS hR hτ
      subst hl
      refine ⟨.hole, _, rfl, fun W => ?_⟩
      -- clause 1 at the scrutinee: a resolution and a traversal there
      obtain ⟨-, τv, c, c', ⟨τR', hR', hτv⟩, hc, ⟨Dc⟩⟩ := hcomp _ hS
      rw [hR] at hR'
      cases hR'
      have hτeq := hτv.functional hτ
      subst τv
      cases Dc with
      | data _ i CF _ K τs m p d cj g f hcc hread hK hm hp hd₀ hcj fac hd hf₀ self =>
        -- the clause the tag selects
        obtain ⟨pk, hpk, hpkK⟩ := hcover K τs hK
        obtain ⟨κ, hκ, hκp⟩ := List.getElem_of_mem hpk
        obtain ⟨K₂, bs, eκ, τs₂, hpat, hK₂, hbs, hbty, hbpos⟩ := (Dpat ⟨κ, hκ⟩).inv
        have hpcd := (Dpat ⟨κ, hκ⟩).clauseDistinct
        simp only at hpat hK₂
        have hpκ : pats[κ] = .mk K₂ bs eκ := hpat
        simp only [Fin.getElem_fin, hpκ] at hpcd
        obtain ⟨hxnd, hand, hcdκ⟩ := Pat.clauseDistinct_mk.1 hpcd
        have hK₂K : K₂ = K := by rw [← hpkK, ← hκp, hpκ]; rfl
        subst K₂
        have hτs := (InCtors.unique hwf hK₂ hK).2
        subst τs₂
        -- fresh atoms for the enclosing term and for the redex (whose branch binders they avoid)
        obtain ⟨Lfs, hLl, hLnd, hLfr'⟩ := freshAtomDyn_exists_list (FD := FD) hfin
          (.letE ⟨0⟩ ⟨⟨0⟩, ⟨⟨0⟩, ⟨⟨0⟩, []⟩⟩⟩ W (.case (.locval ls) pats)) τs.length
        have hLsplit := fun a ha => Expr.atoms_letE_split (hLfr' a ha).2.1
        have hLfr : ∀ a ∈ Lfs, FreshAtomDyn FD M W a := fun a ha =>
          ⟨(hLfr' a ha).1, (hLsplit a ha).1, (hLfr' a ha).2.2⟩
        have hnc := noClash_caseVals (K := K) (m := m) (ρs := ls.pos)
          ((bs.map (·.2.loc.atom)).zip Lfs) hLl.ge
          (fun a ha hb => (hLsplit a ha).2
            (Pat.branch_binders_sub_case (hpκ ▸ List.getElem_mem hκ) a hb))
          ((Dpat ⟨κ, hκ⟩).branch_region_fresh hpκ (by simp [hR]))
        refine ⟨Θ, S, _, _, fun _ _ h => h, ⟨BStep.case Θ S M _ pats i CF K τs'' τs κ bs eκ m p d cj g f
          Lfs hc hread hK ?_ ?_ hbs hbty hm hp hd₀ hcj fac hd hf₀ self hLl hLnd hLfr ?_ hxnd hand hcdκ hnc rfl hlog.2⟩⟩
        · rw [List.getElem?_eq_getElem hκ, hpκ]
        · -- the clause for `K` is the only one: T-Case's constructors are distinct
          intro κ' bs' e' hκ'
          obtain ⟨hκ'l, hκ'e⟩ := List.getElem?_eq_some_iff.1 hκ'
          have hc₁ : (pats.map Pat.con)[κ']'(by simpa using hκ'l) = K := by
            simp [hκ'e, Pat.con]
          have hc₂ : (pats.map Pat.con)[κ]'(by simpa using hκ) = K := by
            simp [hpκ, Pat.con]
          exact (List.Nodup.getElem_inj_iff hdistinct).1 (hc₁.trans hc₂.symm)
        · -- the clause's binders stand at the where-clause's positions (T-Pattern)
          intro h hh
          rw [hbpos h hh, hm]
  | tStart Γ Sg C A N U A'' N'' U' L R τ e t hA hτ _ _ _ D =>
    refine ⟨.hole, _, rfl, fun W => ?_⟩
    obtain ⟨c, hc⟩ := zeroCursor_exists hwf τ
    obtain ⟨Lf, hLf⟩ := freshA W
    exact ⟨Θ, S, _, _, fun _ _ h => h, ⟨BStep.letLocStart Θ S M L R τ e Lf c hτ hc hLf rfl⟩⟩
  | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN =>
    refine ⟨.hole, _, rfl, fun W => ?_⟩
    obtain ⟨c, hc, -⟩ := hnur _ hN
    obtain ⟨Lf, hLf⟩ := freshA W
    exact ⟨Θ, S, _, _, fun _ _ h => h, ⟨BStep.letLocTags Θ S M L L' ρ K e Lf c hc hLf rfl⟩⟩
  | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain =>
    refine ⟨.hole, _, rfl, fun W => ?_⟩
    obtain ⟨c, hc, -⟩ := hnur _ hN
    -- the field value's own resolution and traversal (clause 1)
    obtain ⟨-, τc, c₀, c₀', ⟨τR, hR, hτc⟩, hc₀, ⟨D₀⟩⟩ := hcomp _ hS
    replace hR : Θ ρ.region = some τR := hR
    -- its type is the field's: `typeAt(τ_R, π.(K,j)) = TypeOfField(K,j)`
    obtain ⟨⟨τR₁, hR₁, hπ⟩, -⟩ := hA
    rw [hR] at hR₁
    cases hR₁
    obtain ⟨τp, hτp⟩ := hπ.typeAt
    have hτc' : TypeAt DD τp [⟨K, j⟩] τc := (hτp.append [⟨K, j⟩] τc).1 hτc
    have hτeq : τc = τ' := by
      cases hτc' with
      | cons _ τj _ _ _ _ htyj ht =>
        cases ht
        exact htyj.functional hty
    subst hτeq
    -- the argument's cursor projects at `(K, j)` to the field value's cursor:
    -- the chain's links each replace their own key only (clause 2)
    obtain ⟨hj1, -, ls, hls0, hlsj, hlinks⟩ := hchain
    have hbase : ∃ d₀, MRes DD Θ M ⟨L₀, ρ⟩ d₀ := by
      by_cases hj : j = 1
      · subst hj
        simp only [Nat.sub_self] at hlsj
        rw [hls0] at hlsj
        subst hlsj
        exact ⟨c, hc⟩
      · obtain ⟨τk, -, hCk⟩ := hlinks 1 le_rfl (by omega)
        obtain ⟨-, hpred, -⟩ := hcr _ _ hCk
        have := hpred ⟨ls 0, ρ⟩ rfl
        rw [hls0] at this
        exact this
    obtain ⟨d₀, hd₀⟩ := hbase
    have hproj₀ : d₀.proj [⟨K, j⟩] = some c₀ :=
      MRes.proj_of_extend hM hd₀ (π' := [⟨K, j⟩]) hc₀
    have hchainP : ∀ k, k ≤ j - 1 → ∃ ck, MRes DD Θ M ⟨ls k, ρ⟩ ck ∧ ck.proj [⟨K, j⟩] = some c₀ := by
      intro k
      induction k with
      | zero => intro _; exact ⟨d₀, hls0 ▸ hd₀, hproj₀⟩
      | succ k ihk =>
        intro hk
        obtain ⟨ck, hck, hpk⟩ := ihk (by omega)
        obtain ⟨τk, -, hCk⟩ := hlinks (k + 1) (by omega) hk
        obtain ⟨⟨ck', hck'⟩, -, -, -, -, hfield⟩ := hcr _ _ hCk
        obtain ⟨cK, g, -, -, hrep⟩ := (hfield _ _ _ _ rfl).2 ck' ck hck' (by simpa using hck)
        refine ⟨ck', hck', ?_⟩
        rw [hrep, Cursor.proj_replace_ne _ _ (by simp only [ne_eq, Key.mk.injEq, true_and]; omega)]
        exact hpk
    obtain ⟨cj, hcj, hpj⟩ := hchainP (j - 1) le_rfl
    rw [hlsj] at hcj
    obtain rfl := MRes.functional hM hcj hc
    obtain ⟨Lf, hLf⟩ := freshA W
    exact ⟨Θ, S, _, _, fun _ _ h => h,
      ⟨BStep.letLocField Θ S M L L' L₀ ρ K j τc e Lf cj c₀ c₀' hcj hpj D₀ hLf rfl hlog.2⟩⟩
  | tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' =>
    refine ⟨.hole, _, rfl, fun W => ?_⟩
    obtain ⟨-, τv, c, c', ⟨τR', hR', hτv⟩, hc, ⟨Dc⟩⟩ := hcomp _ hS
    rw [hR] at hR'
    cases hR'
    obtain rfl := hτv.functional hτ'
    obtain ⟨Lf, hLf⟩ := freshA W
    exact ⟨Θ, S, _, _, fun _ _ h => h, ⟨BStep.letLocAfter Θ S M L L' ρ τv e Lf c c' hc Dc hLf rfl hlog.2⟩⟩
  | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN =>
    refine ⟨.hole, _, rfl, fun W => ?_⟩
    obtain ⟨c, hc, -⟩ := hnur _ hN
    cases c with
    | mk i CF => exact ⟨Θ, _, M, _, fun _ _ h => h, ⟨BStep.dataCon Θ S M K ⟨L, ρ⟩ vs i CF hc⟩⟩
  | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons =>
    refine ⟨.hole, _, rfl, fun W => ?_⟩
    obtain ⟨fd, hfd, hname, hts, hxs, hbody, -⟩ := id hfun
    obtain ⟨Dfd⟩ := hfuns fd hfd
    have hxlen : xs.length = vs.length := by
      cases Dfd with
      | tFun _ _ hshape' =>
        unfold Scheme.Shaped at hshape' hshape
        have h₁ := hshape'.1
        have h₂ := hshape.1
        rw [hts] at h₁
        rw [← hxs]; omega
    obtain ⟨s, e₀, rest, hs, hfr⟩ := freshen_exists (FD := FD) (S := S) hfin hΘ W body
    obtain ⟨hxnd, hqnd, hcdb⟩ := Dfd.guards
    rw [hts, hxs, hbody] at *
    exact ⟨Θ, S, M, _, fun _ _ h => h,
      ⟨BStep.app Θ S M f locs vs ts xs body e₀ s rest hfun hshape hxlen hlocs hcons hs hfr hxnd hqnd hcdb⟩⟩
  | tRegion Γ Sg C A N U A'' N' U' R τ e t _ D _ =>
    refine ⟨.hole, _, rfl, fun W => ?_⟩
    obtain ⟨Rf, hRf⟩ := freshR W
    refine ⟨Function.update Θ Rf (some τ), S, M, _, ?_, ⟨BStep.letRegion Θ S M R τ e Rf hRf rfl⟩⟩
    intro R' τ₀ h
    have hne : R' ≠ Rf := by
      rintro rfl
      rw [hRf.2.2.2.2] at h
      cases h
    rw [Function.update_of_ne hne]
    exact h

/-- lem:progress-core (Progress, step-ready form). Let a derivation of
`∅;Σ;C;A;N;U ⊢ A';N';U'; e : τ@L_res^{R_r.π_r}` be step-ready at `Θ`. Then
either `e` is a value, or there are `S'', M'', e''` and `Θ''` with
`Θ ⊑ Θ''` and `⟨Θ; S; M; e⟩ ⟶ ⟨Θ''; S''; M''; e''⟩`.

Sort hypotheses: `Θ` finite and `M` a location map (finite, well-typed,
atom-distinct) — the grammar's own conditions on these objects. -/
theorem lem_progress_core (b : Boot) {S : Store} {M : MEnv} (hΘ : Θ.Finite)
    (hM : MEnv.WF DD Θ M) {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {e : Expr} {τ : Ty} {lres : Loc}
    (D : HasType DD FD Θ ⟨fun _ => none, Sg, C, A, N, U, A', N', U', e, ⟨τ, lres⟩⟩)
    (hready : StepReady DD FD Θ b S M ⟨fun _ => none, Sg, C, A, N, U, A', N', U', e, ⟨τ, lres⟩⟩) :
    e.IsVal ∨ ∃ (Θ'' : Theta) (S'' : Store) (M'' : MEnv) (e'' : Expr),
      Theta.Ext Θ Θ'' ∧ Nonempty (Step DD FD Θ S M e Θ'' S'' M'' e'') := by
  by_cases hv : e.IsVal
  · exact Or.inl hv
  · obtain ⟨E, r, he, hstep⟩ := progress_redex b hΘ hM _ _ D rfl rfl hready hv
    simp only at he
    obtain ⟨Θ'', S'', M'', r', hext, ⟨B⟩⟩ := hstep e
    rw [he] at B ⊢
    exact Or.inr ⟨Θ'', S'', M'', E.fill r', hext, ⟨Step.ctx E Θ S M r Θ'' S'' M'' r' B⟩⟩

/-- thm:progress (Progress). Let `⊢ ⟨Θ; S; M; e⟩ : τ` hold. Then either `e` is a
value, or there are `S'', M'', e''` and `Θ''` with `Θ ⊑ Θ''` and
`⟨Θ; S; M; e⟩ ⟶ ⟨Θ''; S''; M''; e''⟩`. -/
theorem thm_progress (b : Boot) {S : Store} {M : MEnv} {e : Expr} {τ : Ty}
    (h : CfgWF DD FD Θ b S M e τ) :
    e.IsVal ∨ ∃ (Θ'' : Theta) (S'' : Store) (M'' : MEnv) (e'' : Expr),
      Theta.Ext Θ Θ'' ∧ Nonempty (Step DD FD Θ S M e Θ'' S'' M'' e'') := by
  obtain ⟨hwf, hfuns, Sg, C, A, N, U, A', N', U', lres, D, -, -, -, hinv, hsorts, -⟩ := h
  obtain ⟨hlog, -, hswf, hadq⟩ := hinv
  exact lem_progress_core b hsorts.1 hsorts.2.1 D
    ⟨hwf, hfuns, hlog, hswf.complete, hswf.constraints, hswf.nursery, hadq⟩

end SoCal

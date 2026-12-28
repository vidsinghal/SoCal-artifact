/-
The located location of an `advanceField` entry stays meaningful
(CORRESPONDENCE.md, Interpretation point 2). At every `advanceField` entry
`L ↦ advanceField(L'^{R.π}, K, j, τ'@L₀^{R.π.(K,j)})` of the location-constraint
environment `C` that the preservation chain exhibits for a reachable
configuration, the location `L₀^{R.π.(K,j)}` is in `Σ`, and so is resolved by `M`
(clause 1 of def:storewf, `SWFComplete`).

The invariant carried is `AdvFieldInSigma Σ C`. T-LetLoc-Advance-Field puts
`L₀^{R.π.(K,j)}` in `Σ` when its entry is created (`hS`); the redex of a step
sits under T-Let first premises only, which keep `Σ`, so the root `Σ` holds it;
preservation's witnesses keep `Σρ ⊆ Σ'`, `Cρ ⊆ C'`, and add at most the
contracted rule's own entry. Nothing here is used by type safety, which is
proved with `CReal` reading the located type for its type alone.
-/
import SoCal.Results.NoClash
import SoCal.Results.InitialCfg

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- Every `advanceField` entry of `C` has its located location in `Σ`. -/
def AdvFieldInSigma (Sg : LocSet) (C : CEnv) : Prop :=
  ∀ l l' K j t, C l = some (.advField l' K j t) → t.loc ∈ Sg

variable (DD FD Θ) in
/-- `CfgWF`, with the witnesses satisfying `AdvFieldInSigma`. -/
def CfgWFPinned (b : Boot) (S : Store) (M : MEnv) (e : Expr) (τ : Ty) : Prop :=
  WfDecl DD ∧ (∀ fd ∈ FD, Nonempty (FunOk DD FD Θ fd)) ∧
  ∃ (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (A' : AEnv) (N' U' : LocSet) (lres : Loc)
    (_D : HasType DD FD Θ ⟨fun _ => none, Sg, C, A, N, U, A', N', U', e, ⟨τ, lres⟩⟩),
    DischargedOutright ⟨fun _ => none, Sg, C, A, N, U, A', N', U', e, ⟨τ, lres⟩⟩ ∧
    SinglyBound e FD b.L b.R ∧
    Grounded FD (fun _ => none) Sg C A N U M e ∧
    WfInv DD FD Θ b (fun _ => none) Sg C A N U M S e ∧
    Sorts DD Θ Sg C A N U M ∧
    (M (Loc.root b.L b.R)).isSome ∧
    AdvFieldInSigma Sg C

/-- The image of a map under `mapKeys` comes from an entry of the map. -/
theorem mapKeys_some_inv {α β : Type} {f : α → α} {g : β → β} {m : α → Option β} {a' : α}
    {v : β} (h : mapKeys f g m a' = some v) : ∃ a u, f a = a' ∧ m a = some u ∧ v = g u := by
  unfold mapKeys at h
  split_ifs at h with hex
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, u, (Classical.choose_spec hex).1, hu, rfl⟩

/-- An `advanceField` entry of a renamed `C` is the renaming of one of `C`'s,
its located location renamed. -/
theorem Renaming.cenv_advField (ρ : Renaming) {C : CEnv} {l l' : Loc} {K : Con} {j : ℕ} {t : LTy}
    (h : ρ.cenv C l = some (.advField l' K j t)) :
    ∃ l₀ l'₀ t₀, C l₀ = some (.advField l'₀ K j t₀) ∧ t.loc = ρ.loc t₀.loc := by
  cases ρ with
  | id => exact ⟨l, l', t, h, rfl⟩
  | atom L Lf =>
    obtain ⟨a, u, -, hu, hv⟩ := mapKeys_some_inv h
    cases u <;> simp only [LocExpr.mapLocs, reduceCtorEq] at hv
    case advField l'₀ K₀ j₀ t₀ =>
      simp only [LocExpr.advField.injEq] at hv
      obtain ⟨-, rfl, rfl, rfl⟩ := hv
      exact ⟨a, l'₀, t₀, hu, rfl⟩
  | region R Rf =>
    obtain ⟨a, u, -, hu, hv⟩ := mapKeys_some_inv h
    cases u <;> simp only [LocExpr.mapLocs, reduceCtorEq] at hv
    case advField l'₀ K₀ j₀ t₀ =>
      simp only [LocExpr.advField.injEq] at hv
      obtain ⟨-, rfl, rfl, rfl⟩ := hv
      exact ⟨a, l'₀, t₀, hu, rfl⟩

/-- A T-LetLoc-Advance-Field redex under an evaluation context: the root `Σ`
holds its located location (T-Let's first premise keeps `Σ`), and the bound
atom is fresh for it. -/
theorem advField_redex_sigma : ∀ (E : Ctx) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {A' : AEnv} {N' U' : LocSet} {t : LTy} {L L' L₀ : Atom} {ρ : Pos} {K : Con}
    {j : ℕ} {τ' : Ty} {e : Expr},
    HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U',
      E.fill (.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e), t⟩ →
    (⟨L₀, ρ.child ⟨K, j⟩⟩ : Loc) ∈ Sg ∧ L ∉ LocSet.atoms Sg
  | .hole, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, D => by
    dsimp only [Ctx.fill] at D
    cases D with
    | tAdvField _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hN hS hU hty hchain hfresh =>
      exact ⟨hS, hfresh.2.1⟩
  | .letC _ _ E _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, D => by
    dsimp only [Ctx.fill] at D
    cases D with
    | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ _ => exact advField_redex_sigma E D₁

/-- The entry a contraction records at the location it binds, if an
`advanceField` entry, has its located location in the renamed root `Σ`. -/
theorem boundEntry_advField_sigma {E : Ctx} {r : Expr} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A : AEnv} {N U : LocSet} {A' : AEnv} {N' U' : LocSet} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', E.fill r, t⟩)
    {S : Store} {M : MEnv} {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r' : Expr}
    (B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r')
    {l' : Loc} {K : Con} {j : ℕ} {t' : LTy} (h : B.boundEntry = some (.advField l' K j t')) :
    t'.loc ∈ B.renaming.locSet Sg := by
  cases B <;> simp only [BStep.boundEntry, reduceCtorEq, Option.some.injEq,
    LocExpr.advField.injEq] at h
  case letLocField L L'' L₀ ρ K₀ j₀ τ' e Lf c cK g hc hcK Dv hfresh hred _ =>
    obtain ⟨-, -, -, rfl⟩ := h
    obtain ⟨hS, hL⟩ := advField_redex_sigma E D
    have hne : L₀ ≠ L := fun h' => hL ⟨_, hS, h'⟩
    refine ⟨_, hS, ?_⟩
    simp [BStep.renaming, Renaming.loc, AtomRen.loc, Loc.mapAtom, Atom.rename, hne]

/-- One step keeps `CfgWFPinned`: preservation's witnesses, with the invariant. -/
theorem CfgWFPinned.step (b : Boot) {S : Store} {M : MEnv} {e : Expr} {τ : Ty}
    (h : CfgWFPinned DD FD Θ b S M e τ)
    {Θ' : Theta} {S' : Store} {M' : MEnv} {e' : Expr} (st : Step DD FD Θ S M e Θ' S' M' e') :
    Theta.Ext Θ Θ' ∧ CfgWFPinned DD FD Θ' b S' M' e' τ := by
  obtain ⟨hwf, hok, Sg, C, A, N, U, A', N', U', lres, D, hdis, hsb, hgr, hinv, hsorts, hboot,
    hpin⟩ := h
  have hboot' := st.menv_keep hboot
  have hadq := hinv.2.2.2
  have hdecl : ∀ R ∈ (invScope b (fun _ => none) Sg C A N U M S e).compRegions FD, DeclaredAt DD Θ R :=
    fun R hR τR hτR => by
      obtain ⟨τ', hτ', hd⟩ := hadq.2.2.2.2.2.2.2.1 R hR
      rw [hτR] at hτ'; cases hτ'; exact hd
  have hcc : D.ClauseComplete := ReductPackage.cc_of_invariant D hinv rfl
  have hfok : FunsOkCC DD FD Θ := funsOkCC_of hwf hok (fun R hR => hdecl R (by
    simp only [AdeqScope.compRegions, Set.mem_setOf_eq]; tauto)) hadq.2.2.1.2
  have hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M b.L b.R ⟨_, D⟩ ⟨_, D⟩ :=
    ⟨⟨_, D⟩, ∅, .refl _, QRestriction.refl M _, hdis, hsb⟩
  have hyp : ConfigHyps DD FD Θ b D S M N' U' .hole :=
    ⟨hinv, hdis, hgr, fun z t h => by simp at h, hsb, ⟨⟨_, D⟩, hrt, hcc, hsorts.2.2.2.2.2.2.2⟩,
      hsorts.2.1⟩
  cases st
  case ctxFresh => rename_i E r r' B; exact (FStep.not_typed D (fun _ => rfl) rfl B).elim
  rename_i E r r' B
  have hfr : ∀ l ∈ N', l.atom ∉ B.freshAtoms := fun l hl ha =>
    (lem_pair_conditions_census D hcc).2 M hgr _ (B.freshAtoms_fresh _ ha) l hl rfl
  obtain ⟨V, Sg'', C'', A₂, N₂, U₂, A₃, D'', hrp, -, -, hsrt⟩ :=
    lem_preservation_core b hfok E D hyp hboot (fun l hl _ => hl) (fun l hl _ => hl) B hfr
      ⟨fun a ha => (B.freshAtoms_fresh a ha).2.1, fun R hR => B.fresh_not_whole R hR⟩
  obtain ⟨hth, -, -, hset'', hgr'', hsb'', hinv'', hsenv, hcenv₁, hcenv₂, -⟩ := hrp
  refine ⟨hth, hwf, fun fd hfd => ?_, Sg'', C'', A₂, N₂, U₂, A₃, _, _, _, D'', hset'', hsb'',
    hgr'', hinv'', hsrt hsorts, hboot', ?_⟩
  · obtain ⟨h⟩ := hok fd hfd
    -- the new keys of `Θ'` are regions the contraction freshens, bound in no declaration body
    exact h.worldWeaken hth (by rw [(hadq.2.2.2.2.1 fd hfd).2]; rfl) fun R h₁ h₂ hb => by
      by_cases hf : R ∈ B.freshRegions
      · exact (B.freshRegions_fresh R hf).2.2.2.1 (List.mem_flatMap.2 ⟨fd, hfd, by
          simp only [FunDecl.regions, List.mem_append]
          exact Or.inr (Expr.boundRegions_bare fd.body hb)⟩)
      · rw [B.theta_off_fresh hf, h₁] at h₂; cases h₂
  · -- the invariant at the reduct's `C''`
    intro l l' K j t hl
    cases hc : B.renaming.cenv C l with
    | none =>
      -- the key the contracted rule adds: its own entry
      have hb := (hcenv₂ l _ hl hc).2
      exact hsenv (boundEntry_advField_sigma D B hb)
    | some le =>
      -- a key carried from `C`, renamed
      have hle := hcenv₁ l le hc
      rw [hl] at hle
      cases hle
      obtain ⟨l₀, l'₀, t₀, h₀, ht⟩ := B.renaming.cenv_advField hc
      exact hsenv ⟨t₀.loc, hpin l₀ l'₀ K j t₀ h₀, ht.symm⟩

/-- Multistep: `CfgWFPinned` holds at every configuration reached. -/
theorem CfgWFPinned.multi (b : Boot) {Θ₀ : Theta} {S₀ : Store} {M₀ : MEnv} {e₀ : Expr} {τ : Ty}
    (h : CfgWFPinned DD FD Θ₀ b S₀ M₀ e₀ τ) {Θn : Theta} {Sn : Store} {Mn : MEnv} {en : Expr}
    (hs : MultiStep DD FD Θ₀ S₀ M₀ e₀ Θn Sn Mn en) :
    Theta.Ext Θ₀ Θn ∧ CfgWFPinned DD FD Θn b Sn Mn en τ := by
  induction hs with
  | refl => exact ⟨fun _ _ h => h, h⟩
  | step Θ S M e Θ₁ S₁ M₁ e₁ Θ₂ S₂ M₂ e₂ st _ ih =>
    obtain ⟨hext₁, h₁⟩ := CfgWFPinned.step b h st
    obtain ⟨hext₂, h₂⟩ := ih h₁
    exact ⟨fun R τ' hR => hext₂ R τ' (hext₁ R τ' hR), h₂⟩

/-- `CfgWFPinned` forgets to `CfgWF`. -/
theorem CfgWFPinned.cfgWF {b : Boot} {S : Store} {M : MEnv} {e : Expr} {τ : Ty}
    (h : CfgWFPinned DD FD Θ b S M e τ) : CfgWF DD FD Θ b S M e τ := by
  obtain ⟨hwf, hok, Sg, C, A, N, U, A', N', U', lres, D, h1, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨hwf, hok, Sg, C, A, N, U, A', N', U', lres, D, h1, h2, h3, h4, h5, h6⟩

/-- lem:initial-cfgwf, with the invariant: the initial `C` has no
`advanceField` entry. The proof is lem:initial-cfgwf's, at its own witnesses. -/
theorem lem_initial_cfgwf_pinned {P : Program} {b : Boot} (hcons : ConsistentAnnotations P b)
    (hdecl : DeclaredAnnotations P b) (hsb : SinglyBound P.main P.funs b.L b.R)
    {A' : AEnv} {N' U' : LocSet} {τ : Ty} {lres : Loc}
    (Dp : ProgType (programTheta P b) P b.R b.L A' N' U' ⟨τ, lres⟩)
    {c₀ : Cursor} (hc₀ : IsZeroCursor P.decls b.τ c₀) :
    CfgWFPinned P.decls P.funs (programTheta P b) b []
      (Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀)) P.main τ := by
  obtain ⟨hwf, hok, D, h1, h2, h3, h4, h5, h6, -⟩ := lem_initial_cfgwf_at hcons hdecl hsb Dp hc₀
  refine ⟨hwf, hok, ∅, _, _, _, ∅, A', N', U', lres, D, h1, h2, h3, h4, h5, h6, ?_⟩
  -- the initial `C` holds only the bootstrap `start` entry
  intro l l' K j t h
  by_cases hl : l = Loc.root b.L b.R
  · subst hl; simp at h
  · simp [Function.update_of_ne hl] at h

/-- The pinned property. Under thm:type-safety's hypotheses, every configuration
`⟨S_k;M_k;e_k⟩` reached from the initial one is well typed with witnesses
(those preservation exhibits) at which every `advanceField` entry
`L ↦ advanceField(L'^{R.π}, K, j, τ'@L₀^{R.π.(K,j)})` of `C` has
`L₀^{R.π.(K,j)}` in `Σ` and resolved by `M_k`. -/
theorem advfield_pinned {P : Program} {b : Boot} (hcons : ConsistentAnnotations P b)
    (hdecl : DeclaredAnnotations P b) (hsb : SinglyBound P.main P.funs b.L b.R)
    {A' : AEnv} {N' U' : LocSet} {τ : Ty} {lres : Loc}
    (Dp : ProgType (programTheta P b) P b.R b.L A' N' U' ⟨τ, lres⟩)
    {c₀ : Cursor} (hc₀ : IsZeroCursor P.decls b.τ c₀)
    {Θk : Theta} {Sk : Store} {Mk : MEnv} {ek : Expr}
    (hs : MultiStep P.decls P.funs (programTheta P b) []
      (Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀)) P.main Θk Sk Mk ek) :
    ∃ (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (A' : AEnv) (N' U' : LocSet) (lres : Loc)
      (_D : HasType P.decls P.funs Θk ⟨fun _ => none, Sg, C, A, N, U, A', N', U', ek, ⟨τ, lres⟩⟩),
      DischargedOutright ⟨fun _ => none, Sg, C, A, N, U, A', N', U', ek, ⟨τ, lres⟩⟩ ∧
      SinglyBound ek P.funs b.L b.R ∧
      Grounded P.funs (fun _ => none) Sg C A N U Mk ek ∧
      WfInv P.decls P.funs Θk b (fun _ => none) Sg C A N U Mk Sk ek ∧
      Sorts P.decls Θk Sg C A N U Mk ∧
      ∀ l l' K j t, C l = some (.advField l' K j t) → t.loc ∈ Sg ∧ MDef P.decls Θk Mk t.loc := by
  obtain ⟨-, h⟩ := CfgWFPinned.multi b (lem_initial_cfgwf_pinned hcons hdecl hsb Dp hc₀) hs
  obtain ⟨-, -, Sg, C, A, N, U, A', N', U', lres, D, h1, h2, h3, h4, h5, -, hpin⟩ := h
  refine ⟨Sg, C, A, N, U, A', N', U', lres, D, h1, h2, h3, h4, h5, fun l l' K j t hl => ?_⟩
  have hS := hpin l l' K j t hl
  exact ⟨hS, (h4.2.2.1.complete _ hS).1⟩

end SoCal

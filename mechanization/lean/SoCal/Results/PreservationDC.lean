/-
lem:preservation-dc (Preservation: D-DataConstructor): the output store
well-formedness assembled, and the reduct package.
-/
import SoCal.Results.DCCursorCut
import SoCal.Skeleton.Stmts
import SoCal.Results.AncestryBound

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### The redex's own names -/

/-- T-DataConstructor's result type is the destination's position type, and
every location a field value names is complete. -/
theorem HasType.datacon_more {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv}
    {No Uo : LocSet} {K : Con} {l : Loc} {vs : List Val} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K l vs, t⟩) :
    (∃ τ, t = ⟨τ, l⟩ ∧ PosTy DD Θ l.pos τ) ∧ ∀ l' ∈ vs.flatMap Val.locs, l' ∈ Sg := by
  cases D with
  | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself =>
    refine ⟨⟨τ, rfl, τR, hR, hτ⟩, fun l' hl' => ?_⟩
    obtain ⟨v, hv, hl'v⟩ := List.mem_flatMap.1 hl'
    obtain ⟨h, hh, rfl⟩ := List.getElem_of_mem hv
    have hget : vs.getD h (.var ⟨0⟩) = vs[h] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]; rfl
    by_cases hm : h < numFactored τs τ
    · have hf := (Dfac ⟨h, hm⟩).val_facts rfl
      simp only at hf
      rw [hget] at hf
      rw [hf.2.2.2.2 l' hl'v]; exact hf.2.2.2.1
    · have hp : h - numFactored τs τ < τs.length - numFactored τs τ := by omega
      have hf := (Dself ⟨h - numFactored τs τ, hp⟩).val_facts rfl
      simp only at hf
      have e : numFactored τs τ + (h - numFactored τs τ) = h := by omega
      rw [e, hget] at hf
      rw [hf.2.2.2.2 l' hl'v]; exact hf.2.2.2.1
  | _ => simp_all

/-- Binder discipline at a subject without binders whose names are among
another's (also without binders). -/
theorem SinglyBound.of_names {e e' : Expr} {L : Atom} {R : Region} (h : SinglyBound e FD L R)
    (hb : e.atomBinders = [] ∧ e.regionBinders = []) (hb' : e'.atomBinders = [] ∧ e'.regionBinders = [])
    (ha : ∀ a ∈ e'.atoms, a ∈ e.atoms) (hr : ∀ r ∈ e'.regions, r ∈ e.regions) : SinglyBound e' FD L R := by
  obtain ⟨h1, h2, -, -, h5⟩ := h
  rw [hb.1] at h1; rw [hb.2] at h2
  refine ⟨by rw [hb'.1]; exact h1, by rw [hb'.2]; exact h2, by simp [hb'.1], by simp [hb'.2],
    fun i hi => ?_⟩
  obtain ⟨h5a, h5b, h5c, h5d⟩ := h5 i hi
  exact ⟨fun a hai => ⟨fun h => (h5a a hai).1 (ha a h), (h5a a hai).2⟩,
    fun r hri => ⟨fun h => (h5b r hri).1 (hr r h), (h5b r hri).2⟩, h5c, h5d⟩

/-- Adequacy after the append: the new scope names no region the old did not,
beside `R₀`, covered by `Θ` at a declared type; the reduct is adequate
whenever the redex is.

Subjects are read with their binders and their regions do not count toward
coverage, so `R₀` is asked to be typed by `Θ` at a declared type (`hR₀`);
`R₀`'s coverage comes from the redex's adequate destination. The subject
hypothesis is `hsub : Expr.Adeq DD Θ e → Expr.Adeq DD Θ e''`. -/
theorem Adequate.dc {b : Boot} {Γ : TEnv} {Sg Sg'' : LocSet} {C : CEnv} {A A'' : AEnv} {N N'' U U'' : LocSet}
    {M : MEnv} {S S'' : Store} {e e'' : Expr} {R₀ : Region}
    (h : Adequate DD FD Θ (invScope b Γ Sg C A N U M S e)) (hR₀ : ∃ τ, Θ R₀ = some τ ∧ Declared DD τ)
    (hSg : ∀ R ∈ LocSet.regions Sg'', R ∈ LocSet.regions Sg ∨ R = R₀)
    (hA : ∀ R, (A'' R).isSome → (A R).isSome ∨ R = R₀) (hN : N'' ⊆ N)
    (hU : ∀ R ∈ LocSet.regions U'', R ∈ LocSet.regions U ∨ R = R₀)
    (hS : ∀ R ∈ S''.regions, R ∈ S.regions ∨ R = R₀)
    (hsub : Expr.Adeq DD Θ e → Expr.Adeq DD Θ e'') :
    Adequate DD FD Θ (invScope b Γ Sg'' C A'' N'' U'' M S'' e'') := by
  have hreg : ∀ R ∈ (invScope b Γ Sg'' C A'' N'' U'' M S'' e'').compRegions FD,
      R ∈ (invScope b Γ Sg C A N U M S e).compRegions FD ∨ R = R₀ := by
    rintro R (h | ⟨X, hX, hR⟩ | h | ⟨A', hA', hR⟩ | h | ⟨S', hS', hR⟩ | h | h)
    · exact Or.inl (Or.inl h)
    · simp only [invScope, List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · rcases hSg R hR with h | rfl
        · exact Or.inl (Or.inr (Or.inl ⟨Sg, by simp [invScope], h⟩))
        · exact Or.inr rfl
      · obtain ⟨l, hl, rfl⟩ := hR
        exact Or.inl (Or.inr (Or.inl ⟨N, by simp [invScope], ⟨l, hN hl, rfl⟩⟩))
      · rcases hU R hR with h | rfl
        · exact Or.inl (Or.inr (Or.inl ⟨U, by simp [invScope], h⟩))
        · exact Or.inr rfl
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · simp only [invScope, List.mem_singleton] at hA'; subst hA'
      rcases hA R hR with h | rfl
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, by simp [invScope], h⟩))))
      · exact Or.inr rfl
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · simp only [invScope, List.mem_singleton] at hS'; subst hS'
      rcases hS R hR with h | rfl
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨S, by simp [invScope], h⟩))))))
      · exact Or.inr rfl
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
  obtain ⟨h1, h2, ⟨h3s, h3b⟩, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨fun R hR => ?_, h2, ⟨fun x hx => ?_, h3b⟩, fun Rτ hRτ => h4 Rτ ?_, h5, h6,
    fun t ht' => h7 t ?_, fun R hR => ?_, h9⟩
  · rcases hreg R hR with hR | rfl
    · exact h1 R hR
    · obtain ⟨τ, hτ, -⟩ := hR₀; rw [hτ]; rfl
  · simp only [invScope, List.mem_singleton] at hx; subst hx
    exact hsub (h3s e (by simp [invScope]))
  · simpa [invScope] using hRτ
  · simpa [invScope] using ht'
  · rcases hreg R hR with hR | rfl
    · exact h8 R hR
    · exact hR₀

/-! ### Output store well-formedness -/

/-- lem:preservation-dc: `Σ ∪ {L^ρ}; C; A_o; N_o; U_o ⊢wf M; S⁺`, the twelve
clauses assembled. -/
theorem dc_storeWF (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K ⟨L, ρ⟩ vs, t⟩)
    {S : Store} {M : MEnv} (hM : MEnv.WF DD Θ M) (hlog : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ Sg C A N U M S) {i : ℕ} {CF : Key → Option Cursor}
    (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF)) {τ : Ty} {f : Cursor} (hτ : PosTy DD Θ ρ τ)
    (Df : VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (.mk i CF) τ f)
    (hfam : DCFam (DD := DD) (Θ := Θ) Ao No Uo S M K L ρ i CF τ f)
    (hR2 : ∀ π', PathOf DD τ π' → (f.ix π' : ℤ) > Store.maxIdx (S ++ [(⟨ρ, i⟩, K)]) (ρ.extend π'))
    (hR3 : ∀ (ρq : Pos) (α : Path), ρq.extend α = ρ → α ≠ [] →
      ∀ Lx, ((⟨Lx, ρq⟩ : Loc) ∈ N ∨ (⟨Lx, ρq⟩ : Loc) ∈ U) → MDef DD Θ M ⟨Lx, ρq⟩ →
        ∀ cx, MFront DD Θ S M N U ⟨Lx, ρq⟩ cx → cx.ix α ≤ i) :
    StoreWF DD Θ (Sg ∪ {⟨L, ρ⟩}) C Ao No Uo M (S ++ [(⟨ρ, i⟩, K)]) := by
  obtain ⟨c₀, hc₀, hci⟩ := hswf.nursery _ (dc_where D).2.2.1
  obtain rfl := MRes.functional hM hc₀ hc
  have hfree : (⟨ρ, i⟩ : Addr) ∉ S.addrs := hci
  obtain ⟨hw, hcov, hdis⟩ := lem_cover_datacon hwf hM hlog hswf D hc hfree
  have hfam' : ∀ π', PathOf DD τ π' → ∃ iπ, (Cursor.mk i CF).proj π' = some iπ ∧
      AObs DD Θ Ao (ρ.extend π') (.loc ⟨L, ρ.extend π'⟩) ∧ (⟨L, ρ.extend π'⟩ : Loc) ∉ No ∧
      MRes DD Θ M ⟨L, ρ.extend π'⟩ iπ ∧
      ∀ τ', TypeAt DD τ π' τ' →
        (∃ g, Nonempty (VWF DD (S ++ [(⟨ρ, i⟩, K)]) (ρ.extend π') iπ τ' g)) ∨
          iπ.idx ∉ Store.domAt (S ++ [(⟨ρ, i⟩, K)]) (ρ.extend π') := fun π' hπ' => by
    obtain ⟨iπ, h1, h2, h3, h4, h5, -⟩ := hfam π' hπ'
    exact ⟨iπ, h1, h2, h3, h4, h5⟩
  exact
  { complete := dc_complete hswf hc hτ Df
    constraints := hswf.constraints.extend ⟨_, rfl⟩
    allocation := dc_allocWF D hM hswf.allocation hτ hfam'
    nursery := dc_nursery hM hswf D hc
    claimsWalk := hw
    claimsCover := hcov
    claimsDisjoint := hdis
    chains := dc_chains hswf D hτ hfam _
    entryMax := dc_entryMax hwf hM hlog hswf D hc hτ hfam _
    nodeOrder := dc_nodeOrder hwf D hM hlog hswf hc _
    cursorCut := dc_cursorCut hwf D hM hlog hswf hc hτ Df hR2 hR3 _
    straddler := dc_straddler hswf D hτ hfam _
    memberFront := dc_memberFront hwf hM hlog hswf D hc hτ Df hfam _
    nurseryCross := dc_nurseryCross hswf D _ }


/-! ### The package -/

section
variable (b : Boot)

theorem DNode.rule_cast {J J' : Judg} (h : J = J') (D : HasType DD FD Θ J) :
    (DNode.e _ J' (HasType.cast h D)).rule = (DNode.e _ J D).rule := by subst h; rfl

/-- lem:preservation-dc with the reduct's components the document names: `ρ` the
identity, `Σ'' = Σ ∪ {L^ρ}`, `C'' = C`, `A'' = A_o`, `N'' = N_o`, `U'' = U_o`,
`A''' = A_o`, and item rp:typing's derivation the one-node T-Concrete-Loc
instance (`DCStmt` leaves them existential).
`WholeFresh` is not read (the contraction binds nothing). -/
theorem lem_preservation_dc_package :
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {K : Con} {l : Loc} {vs : List Val} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K l vs, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
    ∀ {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M l (.mk i CF)),
    WholeFresh (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.datacon K l vs)) F (.dataCon Θ S M K l vs i CF hc) →
    (BStep.dataCon (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.datacon K l vs))
        Θ S M K l vs i CF hc).renaming = .id ∧
    PackageWith DD FD Θ b D Ntgt Utgt S M F .hole (.dataCon Θ S M K l vs i CF hc)
      (fun Sg'' C'' A'' N'' U'' A''' n => Sg'' = Sg ∪ {l} ∧ C'' = C ∧ A'' = Ao ∧ N'' = No ∧ U'' = Uo ∧
        A''' = Ao ∧ n.rule = .tLoc) := by
  intro Γ Sg C A N U Ao No Uo K l vs t D S M Ntgt Utgt F
    ⟨hinv, hset, hgr, hΓ, hsb, ⟨Droot, hrt, hcc, hsort⟩, hMwf⟩ i CF hc _
  refine ⟨rfl, ?_⟩
  obtain ⟨L, ρ⟩ := l
  have hwf : WfDecl DD := hinv.2.1
  have hlog : WriteLog (AllocPos DD Θ M) S := hinv.1
  have hswf : StoreWF DD Θ Sg C A N U M S := hinv.2.2.1
  have hccD : D.ClauseComplete := Rooted.cc hrt hcc
  have hsortA : AEnv.WF DD Θ A := Rooted.awf hrt hsort
  have hAo : AEnv.WF DD Θ Ao := D.awf_out hccD hsortA
  -- rp:aenv's agreement sets and entries, as in lv
  have hNpaths : ∀ l ∈ N, RegPath DD Θ l.pos.region l.pos.path := by
    intro l hl
    obtain ⟨c, ⟨π₀, π₁, τR, τ₀, c₀, -, hp, hθ, ht, hpo, -⟩, -⟩ := hswf.nursery l hl
    exact ⟨τR, hθ, hp ▸ PathOf.append ht hpo⟩
  have hNo : ∀ l ∈ No, ∃ o, AObs DD Θ Ao l.pos o := fun l hl =>
    ((cor_rooted_nursery_keyed hrt hcc).2.2 hsortA).2 l hl (D.pending_paths hccD hNpaths l hl)
  have hkeys : ∀ R, (A R).isSome → ∃ o, AObs DD Θ Ao ⟨R, []⟩ o := by
    intro R hR
    have hθ : (Θ R).isSome := hinv.2.2.2.1 R (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, by simp [invScope], hR⟩))))
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hθ
    exact AObs.defined hAo ((lem_aenv_domain_grows D hccD).1 hR) ⟨τ, hτ, .nil τ⟩
  have hout := lem_output_atoms D hccD
  -- the rule, the chain walk, the root readings
  obtain ⟨⟨τ, rfl, hτ⟩, hvals⟩ := D.datacon_more
  obtain ⟨hsub, hLNo, hLN, hLUo, hUo, hfamio, hAR, hobs, F₀, hF₀, -⟩ := dc_where D
  obtain ⟨c₀, hc₀, hci⟩ := hswf.nursery _ hLN
  obtain rfl := MRes.functional hMwf hc₀ hc
  have hfree : (⟨ρ, i⟩ : Addr) ∉ S.addrs := hci
  obtain ⟨τR', τ₀, τs, m, p, d, cj, g, fs, ls, ls', hR', hτ₀, hcur, hhold, hK, hm, hpp, hd₀, hcj, hfacN, hd, hf₀,
    hselfN, -, -, -, -⟩ := lem_chain_walk hMwf hswf.constraints hswf.nursery hswf.claimsWalk D hc
  obtain rfl : τ = τ₀ := PosTy.functional hτ ⟨τR', hR', hτ₀⟩
  obtain ⟨Df⟩ := chainWalk_instance hcur hhold hK hm hpp hd₀ hcj hfacN hd hf₀ hselfN
  obtain ⟨hR1, hR2, hR3⟩ := dc_root_facts hwf D hlog hswf hMwf hrt hcc hsort hc hτ Df
  have hswf'' := dc_storeWF hwf D hMwf hlog hswf hc hτ Df hR1 hR2 hR3
  -- the redex's names
  have hML := MDef.names (DD := DD) (Θ := Θ) ⟨_, hc⟩
  have hredA : ∀ a ∈ (Expr.datacon K ⟨L, ρ⟩ vs).atoms, a ∈ M.atoms := by
    intro a ha
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨l', hl', rfl⟩
    · exact hML.1
    · exact (MDef.names (hswf.complete l' (hvals l' hl')).1).1
  have hredR : ∀ R ∈ (Expr.datacon K ⟨L, ρ⟩ vs).regions, R ∈ MEnv.regions M := by
    intro R hR
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.mem_append,
      List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | ⟨l', hl', rfl⟩
    · exact hML.2
    · exact (MDef.names (hswf.complete l' (hvals l' hl')).1).2
  have hLe : L ∈ (Expr.datacon K ⟨L, ρ⟩ vs).atoms := by simp [Expr.atoms, Expr.locs, locAtoms]
  have hρe : ρ.region ∈ (Expr.datacon K ⟨L, ρ⟩ vs).regions := by simp [Expr.regions, Expr.locs, locRegions]
  -- the reduct's typing: T-Concrete-Loc
  obtain ⟨τR, hR, hτR⟩ := hτ
  let D'' : HasType DD FD Θ ⟨Γ, Sg ∪ {⟨L, ρ⟩}, C, Ao, No, Uo, Ao, Renaming.id.locSet No,
      Renaming.id.locSet Uo ∪ ∅, .val (.locval ⟨L, ρ⟩), Renaming.id.lty ⟨τ, ⟨L, ρ⟩⟩⟩ :=
    (HasType.tLoc Γ (Sg ∪ {⟨L, ρ⟩}) C Ao No Uo τ τR ⟨L, ρ⟩ (Or.inr rfl) hR hτR).cast
      (by rw [Renaming.locSet_id, Renaming.locSet_id, Renaming.lty_id, Set.union_empty])
  refine ⟨Sg ∪ {⟨L, ρ⟩}, C, Ao, No, Uo, Ao, D'',
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, DNode.rule_cast _ _⟩, ?_, hAo, hAo, ?sorts⟩
  case sorts =>
    rintro ⟨hΘ, hMw, hSgf, hCf, hAf, hNf, hUf, -⟩
    refine ⟨hΘ, hMw, hSgf.union (Set.finite_singleton _), hCf, ?_, hNf.subset hsub,
      (hUf.union (Set.finite_singleton (⟨L, ρ⟩ : Loc))).subset fun x hx => ?_, hAo⟩
    · refine (hAf.union (Set.finite_singleton ρ.region)).subset fun R hR => ?_
      by_cases h : R = ρ.region
      · exact Or.inr h
      · exact Or.inl (by simpa [hAR R h] using hR)
    · rcases hUo x hx with h | h
      · exact Or.inr h
      · exact Or.inl h
  simp only [ReductPackageAt, BStep.renaming]
  refine ⟨fun R τ h => h, fun l hl => absurd hl (Set.notMem_empty l),
    fun l _ h => by simp [BStep.lrFresh] at h, ?settled, ?grounded, ?singly, ?inv, ?senv, fun l le h => h,
    ?newkey, ?agree₁, ?agree₂, ?entries, fun R h => by simp [BStep.lrFresh] at h,
    fun q => Or.inl fun _ => Iff.rfl,
    fun _ _ _ _ ⟨_, _, hq⟩ => absurd (fun _ => Iff.rfl) hq, ?pend, ?fwd, ?loc⟩
  case settled =>
    rw [Renaming.locSet_id, Renaming.locSet_id, Set.union_empty]
    exact ⟨Set.eq_empty_of_subset_empty fun x hx => hset.1 ▸ ⟨hsub hx.1, hx.2⟩, hset.2⟩
  case grounded =>
    have hsp := Grounded.split F (.val (.locval ⟨L, ρ⟩)) hgr
    refine ⟨fun a ha => ?_, fun R hR => ?_⟩
    · have hin : ∀ a ∈ Γ.atoms ∪ LocSet.atoms Sg ∪ C.atoms ∪ A.atoms ∪ LocSet.atoms N ∪ LocSet.atoms U,
          a ∈ M.atoms ∪ {a | a ∈ (F.fill (.val (.locval ⟨L, ρ⟩))).atoms} ∪ {a | a ∈ funsAtoms FD} := by
        intro a ha
        rcases hsp.1 a ha with ((h | h) | h) | ⟨h, -⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inl (hredA a h))
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      have hLin : L ∈ M.atoms ∪ {a | a ∈ (F.fill (.val (.locval ⟨L, ρ⟩))).atoms} ∪ {a | a ∈ funsAtoms FD} :=
        Or.inl (Or.inl hML.1)
      have houtA : ∀ a ∈ OutputAtoms Ao No Uo,
          a ∈ M.atoms ∪ {a | a ∈ (F.fill (.val (.locval ⟨L, ρ⟩))).atoms} ∪ {a | a ∈ funsAtoms FD} := by
        intro a ha
        rcases hout ha with ((((((h | h) | h) | h) | h) | h) | h)
        · exact hin a (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
        · exact hin a (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        · exact hin a (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · exact hin a (Or.inl (Or.inl (Or.inr h)))
        · exact hin a (Or.inl (Or.inr h))
        · exact hin a (Or.inr h)
        · exact Or.inl (Or.inl (hredA a h))
      rcases ha with (((((h | ⟨l', hl', rfl⟩) | h) | h) | h) | h)
      · exact hin a (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      · rcases hl' with hl' | hl'
        · exact hin _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨l', hl', rfl⟩)))))
        · simp only [Set.mem_singleton_iff] at hl'; subst hl'; exact hLin
      · exact hin a (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact houtA a (Or.inl (Or.inl h))
      · exact houtA a (Or.inl (Or.inr h))
      · exact houtA a (Or.inr h)
    · have hin : ∀ R ∈ Γ.regions ∪ LocSet.regions Sg ∪ C.regions ∪ A.regionsOcc ∪ LocSet.regions N ∪
            LocSet.regions U,
          R ∈ MEnv.regions M ∪ {R | R ∈ (F.fill (.val (.locval ⟨L, ρ⟩))).regions} ∪
            {R | R ∈ funsRegions FD} := by
        intro R hR
        rcases hsp.2 R hR with ((h | h) | h) | ⟨h, -⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inl (hredR R h))
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      have hρin : ρ.region ∈ MEnv.regions M ∪ {R | R ∈ (F.fill (.val (.locval ⟨L, ρ⟩))).regions} ∪
          {R | R ∈ funsRegions FD} := Or.inl (Or.inl hML.2)
      rcases hR with (((((h | ⟨l', hl', rfl⟩) | h) | h) | ⟨l', hl', rfl⟩) | ⟨l', hl', rfl⟩)
      · exact hin R (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      · rcases hl' with hl' | hl'
        · exact hin _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨l', hl', rfl⟩)))))
        · simp only [Set.mem_singleton_iff] at hl'; subst hl'; exact hρin
      · exact hin R (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · by_cases hr : R = ρ.region
        · subst hr; exact hρin
        · exact hin R (Or.inl (Or.inl (Or.inr (by simpa [AEnv.regionsOcc, hAR R hr] using h))))
      · exact hin _ (Or.inl (Or.inr ⟨l', hsub hl', rfl⟩))
      · rcases hUo l' hl' with rfl | h
        · exact hρin
        · exact hin _ (Or.inr ⟨l', h, rfl⟩)
  case singly =>
    exact hsb.of_names ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun a ha => by simp [Ctx.fill, Expr.atoms, Expr.locs, locAtoms, Val.locs] at ha ⊢; exact Or.inl ha)
      (fun r hr => by
        simp [Ctx.fill, Expr.regions, Expr.locs, locRegions, Val.locs, Expr.bareRegions] at hr ⊢; exact Or.inl hr)
  case inv =>
    refine ⟨hlog.snoc K ⟨L, _, hc⟩ hfree, hwf, hswf'', Adequate.dc hinv.2.2.2
      (show Expr.Adeq DD Θ (.datacon K ⟨L, ρ⟩ vs) from hinv.subjAdeq).1 ?_ ?_ hsub ?_ ?_
      (fun h => (show Expr.Adeq DD Θ (.val (.locval ⟨L, ρ⟩)) from h.1))⟩
    · rintro R ⟨l', hl' | hl', rfl⟩
      · exact Or.inl ⟨l', hl', rfl⟩
      · simp only [Set.mem_singleton_iff] at hl'; subst hl'; exact Or.inr rfl
    · intro R hR
      by_cases hr : R = ρ.region
      · exact Or.inr hr
      · exact Or.inl (by rw [hAR R hr] at hR; exact hR)
    · rintro R ⟨l', hl', rfl⟩
      rcases hUo l' hl' with rfl | h
      · exact Or.inr rfl
      · exact Or.inl ⟨l', h, rfl⟩
    · intro R hR
      simp only [Store.regions, List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton] at hR
      rcases hR with h | h
      · exact Or.inl h
      · exact Or.inr h
  case senv => rw [Renaming.locSet_id]; exact Set.subset_union_left
  case newkey => intro l' le h h'; simp [Renaming.cenv] at h'; rw [h'] at h; cases h
  case agree₁ =>
    rintro ρ₀ ⟨l', hl', rfl⟩
    rw [Renaming.locSet_id] at hl'
    obtain ⟨o, ho⟩ := hNo l' hl'
    exact ⟨o, ho, ho⟩
  case agree₂ =>
    intro R hR
    obtain ⟨o, ho⟩ := hkeys R hR
    exact ⟨o, ho, ho⟩
  case entries =>
    intro R F π a hR hF
    rcases hout (Or.inl (Or.inl ⟨R, F, π, hR, hF⟩)) with ((((((h | h) | h) | h) | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  case pend =>
    intro DB DB'' h h''
    simp only [Ctx.depth, DNode.descendLet, Option.some.injEq] at h h''
    subst h h''
    rfl
  case fwd =>
    intro n ev hn hev l' hl' ly hanc hdef π₁ hπ
    rw [List.getElem?_append_right hn] at hev
    have hn0 : n - S.length = 0 := by
      by_contra h0
      rw [List.getElem?_eq_none (by simp; omega)] at hev; cases hev
    rw [hn0] at hev
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hev
    subst hev
    simp only [BStep.writeDest, Option.some.injEq] at hl'
    subst hl'
    obtain ⟨c₁, hproj, hle⟩ := lem_ancestry_bound hlog hswf hMwf hanc hπ hc (MGet_spec hdef)
    rw [hproj]
    exact hle
  case loc =>
    simp only [Renaming.locSet_id]
    refine ⟨fun l hl => absurd hl (Set.notMem_empty l), fun l' h h' => ?_, fun l' h h' => absurd (hsub h) h',
      fun l' h h' => ?_, fun l' le h h' => ?_, fun R h h' => ?_, fun q l₁ l₂ h₁ h₂ hne => ?_,
      fun q l₁ l₂ h₁ h₂ hne => ?_, fun R h h' => by simp [Renaming.aenv] at h'; rw [h'] at h; cases h⟩
    · rcases h with h | h
      · exact absurd h h'
      · simp only [Set.mem_singleton_iff] at h; subst h; exact ⟨Or.inl hLe, Or.inl hρe⟩
    · rcases hUo l' h with rfl | h
      · exact ⟨Or.inl hLe, Or.inl hρe⟩
      · exact absurd h h'
    · simp [Renaming.cenv] at h'; rw [h'] at h; cases h
    · simp only [Renaming.aenv] at h'
      by_cases hr : R = ρ.region
      · subst hr; simp [hF₀] at h'
      · rw [hAR R hr, h'] at h; cases h
    · by_cases hin : InFam ρ q
      · obtain ⟨-, -, -, rfl, -, -⟩ := DCFam.at (DD := DD) (Θ := Θ) hR1 ⟨τR, hR, hτR⟩ hin h₁
        exact ⟨Or.inl (hin.1 ▸ hρe), Or.inl hLe⟩
      · exact absurd (Obs.loc.inj (AObs.functional ((hobs q _ hin).1 h₁) h₂)) hne
    · exact absurd (Obs.loc.inj (AObs.functional h₁ h₂)) hne

/-- lem:preservation-dc as the skeleton states it (`DCStmt`): the package, its
components left existential. -/
theorem lem_preservation_dc : DCStmt DD FD Θ b := by
  intro Γ Sg C A N U Ao No Uo K l vs t D S M Ntgt Utgt F hyp i CF hc hWF
  exact PackageWithV.toAtV DD FD Θ (lem_preservation_dc_package b D hyp hc hWF).2

end

end SoCal

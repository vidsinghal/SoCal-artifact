/-
lem:preservation-ca, step 2 assembled: from the T-Case derivation of the
redex and D-Case's data, a derivation of D-Case's own reduct at
`Σ'' = Σ ∪ {L_{f,h}^{ρ_h}}`, with the redex's outputs and result type
(step 3 makes the renamings fix them).
-/
import SoCal.Results.CaseSubst

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The complete locations D-Case adds: `L_{f,h}^{ρ_h}`. -/
def caseNewSg (Lfs : List Atom) (ρs : Pos) (K : Con) (m n : ℕ) : LocSet :=
  {l | ∃ h < n, l = ⟨Lfs.getD h ⟨0⟩, casePos ρs K m h⟩}

/-- D-Case's reduct. -/
def caseReduct (eκ : Expr) (bs : List (Var × LTy)) (Lfs : List Atom) (ρs : Pos) (K : Con) (m n : ℕ) : Expr :=
  (eκ.mapLocs (Loc.mapAtom (Atom.renameVec ((bs.map (·.2.loc.atom)).zip Lfs))) id).substVec
    (bs.map (·.1)) ((List.range n).map fun h => .locval ⟨Lfs.getD h ⟨0⟩, casePos ρs K m h⟩)

/-- At a singly bound redex the reduct is the selected branch opened along the
clause's annotation atoms, its variables then replaced: no annotation atom is
bound in the branch, so the opening is the renaming. -/
theorem caseReduct_eq_open {v : Val} {pats : List Pat} {K : Con} {bs : List (Var × LTy)} {eκ : Expr}
    {FD : List FunDecl} {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound (.case v pats) FD L₀ R₀) {κ : ℕ}
    (hpat : pats[κ]? = some (.mk K bs eκ)) (Lfs : List Atom) (ρs : Pos) (m n : ℕ) :
    caseReduct eκ bs Lfs ρs K m n =
      (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)).substVec (bs.map (·.1))
        ((List.range n).map fun h => .locval ⟨Lfs.getD h ⟨0⟩, casePos ρs K m h⟩) := by
  unfold caseReduct
  rw [hsb.openAtoms_eq (List.mem_of_getElem? hpat)]

theorem ca_typing (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {ls : Loc} {pats : List Pat} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .case (.locval ls) pats, t⟩)
    (hcc : D.ClauseComplete) (hΓ : LocsIn Γ Sg) {M : MEnv}
    {F : Ctx} (hgr : Grounded FD Γ Sg C A N U M (F.fill (.case (.locval ls) pats)))
    {Lm : Atom} {Rm : Region} (hsb : SinglyBound (.case (.locval ls) pats) FD Lm Rm)
    {κ : ℕ} {K : Con} {bs : List (Var × LTy)} {eκ : Expr} {τ : Ty} {τs : List Ty} {Lfs : List Atom}
    (hpat : pats[κ]? = some (.mk K bs eκ)) (hK : InCtors DD τ K τs)
    (hLfs : Lfs.length = τs.length) (hLnd : Lfs.Nodup)
    (hfresh : ∀ a ∈ Lfs, FreshAtomDyn FD M (.case (.locval ls) pats) a)
    (hWF : ∀ a ∈ Lfs, a ∉ (F.fill (.case (.locval ls) pats)).atoms) :
    Nonempty (HasType DD FD Θ ⟨Γ, Sg ∪ caseNewSg Lfs ls.pos K (numFactored τs τ) τs.length, C, A, N, U,
      Ao, No, Uo, caseReduct eκ bs Lfs ls.pos K (numFactored τs τ) τs.length, t⟩) := by
  cases D with
  | tCase _ _ _ _ _ _ _ _ _ v τs'' ls' _ _ Dv hdist hcov Dpat =>
  obtain ⟨-, hccv, hcl⟩ := hcc
  -- the scrutinee: a location value, so its result location is `ls`, coherent
  obtain ⟨-, -, -, -, hls⟩ := Dv.val_facts rfl
  have hls' : ls = ls' := hls ls (by simp [Val.locs])
  subst hls'
  obtain ⟨τR, hRs, hτs⟩ := lem_located_coherent Dv hccv
  -- the clause D-Case selects
  obtain ⟨hκ, hpκ⟩ := List.getElem?_eq_some_iff.1 hpat
  have hmem : Pat.mk K bs eκ ∈ pats := hpκ ▸ List.getElem_mem hκ
  have hJeq : (⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, Ao, No, Uo, pats[(⟨κ, hκ⟩ : Fin pats.length)], t⟩ : PJudg) =
      ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, Ao, No, Uo, .mk K bs eκ, t⟩ := by simp [hpκ]
  obtain ⟨Dκ', hccκ⟩ : ∃ D' : PatType DD FD Θ ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, Ao, No, Uo, .mk K bs eκ, t⟩,
      D'.ClauseComplete := ⟨_, PatType.cast_cc hJeq _ (hcl ⟨κ, hκ⟩)⟩
  cases Dκ' with
  | tPat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τsp hK' hn hbind hfb hLd hxd hres Db =>
  have hccb : Db.ClauseComplete := hccκ
  obtain ⟨rfl, rfl⟩ := InCtors.unique hwf hK hK'
  -- names: the clause's locations stand in the redex
  set Ls := bs.map (·.2.loc.atom) with hLs
  have hpl : ∀ l ∈ (Pat.mk K bs eκ).locs, l ∈ (Expr.case (.locval ls) pats).locs := fun l hl => by
    simp only [Expr.locs]; exact List.mem_append_right _ (Pat.locs_sub_list hmem hl)
  have hLw : ∀ L ∈ Ls, L ∈ (Expr.case (.locval ls) pats).atoms := by
    intro L hL
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hL
    have hbl : b.2.loc ∈ (Pat.mk K bs eκ).locs := by
      simp only [Pat.locs]; exact List.mem_append_left _ (List.mem_map.2 ⟨b, hb, rfl⟩)
    exact List.mem_map.2 ⟨b.2.loc, hpl _ hbl, rfl⟩
  have hew : ∀ a ∈ eκ.atoms, a ∈ (Expr.case (.locval ls) pats).atoms := by
    intro a ha
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    exact List.mem_map.2 ⟨l, hpl _ (by simp only [Pat.locs]; exact List.mem_append_right _ hl), rfl⟩
  -- binder uniqueness: the clause's binders are bound nowhere in its body
  have hb : ∀ L ∈ Ls, L ∉ eκ.boundAtoms := by
    have hnd := (List.nodup_append.1 (List.nodup_append.1 hsb.1).1).1
    have hsub := Pat.atomBinders_sublist_list hmem
    have hnd' := hnd.sublist (by simpa [Expr.atomBinders] using hsub)
    simp only [Pat.atomBinders, List.map_append, List.map_map] at hnd'
    intro L hL hL'
    exact (List.nodup_append.1 hnd').2.2 L (by simpa [Ls, Function.comp_def] using hL) L hL' rfl
  have hfenv₀ : ∀ f ∈ Lfs, AtomFreshEnvs f Γ Sg C A N U := fun f hf =>
    (lem_env_in_config (S := []) hgr).1 f ⟨(hfresh f hf).1, hWF f hf, (hfresh f hf).2.2⟩
  have hfLs : ∀ f ∈ Lfs, f ∉ Ls := fun f hf h => (hfresh f hf).2.1 (hLw f h)
  -- the renamings (step 2a)
  have hl : Ls.length = Lfs.length := by simp [Ls, hn, hLfs]
  obtain ⟨D₁, -⟩ := HasType.renameSeq Ls Lfs _ Db hccb hl hLnd hfLs
    (fun f hf h => (hfresh f hf).2.1 (hew f h))
    (fun f hf => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfenv₀ f hf
      refine ⟨fun ⟨z, u, hz, he⟩ => ?_, fun ⟨l, hl', he⟩ => ?_, h3, h4, h5, h6⟩
      · rcases TEnv.extend_apply Γ bs z u hz with h | h
        · exact h1 ⟨z, u, h, he⟩
        · exact hfLs f hf (he ▸ List.mem_map.2 ⟨(z, u), h, rfl⟩)
      · rcases hl' with h | ⟨b, hbm, rfl⟩
        · exact h2 ⟨l, h, he⟩
        · exact hfLs f hf (he ▸ List.mem_map.2 ⟨b, hbm, rfl⟩))
    hb
  -- step 3: the renamed atoms occur in no output and not at the result
  have hout : ∀ L ∈ Ls, L ∉ C.atoms ∧ L ∉ A.atoms ∧ L ∉ LocSet.atoms N ∧ L ∉ LocSet.atoms U ∧
      L ∉ Ao.atoms ∧ L ∉ LocSet.atoms No ∧ L ∉ LocSet.atoms Uo ∧ t.loc.atom ≠ L := by
    intro L hL
    obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hL
    obtain ⟨-, h2, h3, h4, h5, h6⟩ := hfb b hbm
    obtain ⟨o1, o2, o3, o4⟩ := freshOut_rec.1 _ Db hccb _ h4 h5 h6 (hb _ hL)
    refine ⟨h3, h4, h5, h6, o1, o2, o3, fun he => ?_⟩
    rcases o4 he with h | ⟨b', hb', hbl⟩
    · exact h2 ⟨_, h, he⟩
    · -- the result is a binder's location: `b'`'s atom is `b`'s, so `b' = b`
      have hbb : b' = b := List.inj_on_of_nodup_map hLd hb' hbm (by rw [hbl]; exact he)
      subst hbb
      exact hres b' hb' hbl.symm
  -- the renamed judgment (step 2a's output), reshaped
  set g := Atom.renameSeq Ls Lfs with hg
  set bs' := bs.map fun b => (b.1, b.2.mapLoc (Loc.mapAtom g)) with hbs'
  have hgLs : ∀ h (hh : h < bs.length), g (bs[h].2.loc.atom) = Lfs.getD h ⟨0⟩ := by
    intro h hh
    have hh' : h < Ls.length := by simpa [Ls] using hh
    have := Atom.renameVec_at Ls Lfs hLd hl h hh'
    simp only [Ls, List.getElem_map] at this
    rw [hg, Atom.renameSeq_eq Ls Lfs hl hfLs, ← this]
  have hgfix : ∀ a, a ∉ Ls → g a = a := fun a ha => Atom.renameSeq_fix Ls Lfs a ha
  have hpos : ∀ h (hh : h < bs.length), bs[h].2.loc.pos = casePos ls.pos K (numFactored τs τ) h := by
    intro h hh
    rw [(hbind h hh (by omega)).2]
    unfold casePos; split_ifs <;> first | rfl | omega
  have hΓg : TEnv.mapAtom g (TEnv.extend Γ bs) = TEnv.extend Γ bs' := by
    rw [TEnv.mapAtom_extend, TEnv.mapAtom_self fun a ha => hgfix a fun hL => by
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hL
      exact (hfb b hbm).1 ha]
  have hSgg : setImage (Loc.mapAtom g) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) =
      Sg ∪ caseNewSg Lfs ls.pos K (numFactored τs τ) τs.length := by
    ext l
    constructor
    · rintro ⟨l₀, hl₀ | ⟨b, hbm, rfl⟩, rfl⟩
      · left
        have : l₀.atom ∉ Ls := fun hL => by
          obtain ⟨b, hbm, he⟩ := List.mem_map.1 hL
          exact (hfb b hbm).2.1 ⟨l₀, hl₀, he.symm⟩
        rwa [show Loc.mapAtom g l₀ = l₀ by cases l₀; simp [Loc.mapAtom, hgfix _ this]]
      · right
        obtain ⟨h, hh, rfl⟩ := List.getElem_of_mem hbm
        exact ⟨h, by omega, by simp [Loc.mapAtom, hgLs h hh, hpos h hh]⟩
    · rintro (hl₀ | ⟨h, hh, rfl⟩)
      · refine ⟨l, Or.inl hl₀, ?_⟩
        have : l.atom ∉ Ls := fun hL => by
          obtain ⟨b, hbm, he⟩ := List.mem_map.1 hL
          exact (hfb b hbm).2.1 ⟨l, hl₀, he.symm⟩
        cases l; simp [Loc.mapAtom, hgfix _ this]
      · have hh' : h < bs.length := by omega
        refine ⟨bs[h].2.loc, Or.inr ⟨bs[h], List.getElem_mem hh', rfl⟩, ?_⟩
        simp [Loc.mapAtom, hgLs h hh', hpos h hh']
  have D₂ : HasType DD FD Θ ⟨TEnv.extend Γ bs', Sg ∪ caseNewSg Lfs ls.pos K (numFactored τs τ) τs.length,
      C, A, N, U, Ao, No, Uo, eκ.renameAtomsSeq Ls Lfs, t⟩ :=
    D₁.cast (by rw [judgSeq_eq Ls Lfs _ hl hout]; simp only [← hg, hΓg, hSgg])
  -- the substitutions (step 2b)
  have hbs'len : bs'.length = τs.length := by simp [bs', hn]
  obtain ⟨D₃⟩ := HasType.substSeq bs' D₂ (by simpa [bs', Function.comp_def] using hxd)
    (fun b hb => by
      obtain ⟨h, hh, rfl⟩ := List.getElem_of_mem hb
      have hh' : h < bs.length := by simpa [bs'] using hh
      refine Or.inr ⟨h, by omega, ?_⟩
      simp [bs', LTy.mapLoc, Loc.mapAtom, hgLs h hh', hpos h hh'])
    (fun b hb => by
      obtain ⟨h, hh, rfl⟩ := List.getElem_of_mem hb
      have hh' : h < bs.length := by simpa [bs'] using hh
      have hτh : h < τs.length := by omega
      obtain ⟨τR', hR', hτ'⟩ := case_binder_typed hwf hK' hRs hτs hτh
      refine ⟨τR', ?_, ?_⟩
      · simpa [bs', LTy.mapLoc, Loc.mapAtom, hpos h hh'] using hR'
      · have hty : bs[h].2.ty = τs[h] := (hbind h hh' hτh).1
        simpa [bs', LTy.mapLoc, Loc.mapAtom, hpos h hh', hty] using hτ')
    (fun z u hz => Or.inl (hΓ z u hz))
  -- the result is D-Case's reduct (step 1)
  refine ⟨D₃.cast ?_⟩
  congr 1
  unfold caseReduct
  rw [case_reduct_eq eκ Ls Lfs _ _ hl hfLs (by simp [hn]) (by simpa using hxd)
    (by intro v hv; simp only [List.mem_map, List.mem_range] at hv; obtain ⟨h, -, rfl⟩ := hv; rfl)]
  congr 1
  · simp [bs']
  · apply List.ext_getElem
    · simp [bs', hn]
    · intro h h₁ h₂
      have hh' : h < bs.length := by simpa [bs'] using h₁
      simp [bs', LTy.mapLoc, Loc.mapAtom, hgLs h hh', hpos h hh']

end SoCal

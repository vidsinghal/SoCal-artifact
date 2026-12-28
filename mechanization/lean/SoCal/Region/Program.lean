/-
Program-level parts of admission compatibility: the two program region typing
environments, the facts def:singlybound gives about region binders, and the translation of T-FunctionDef and of
T-Program's main premise.

`Θ_L` is the fixed-environment `Legacy.programTheta P b` (with the `letregion`
family), `Θ_R` the region-allocation `programTheta P b` (without it). Under the
fixed-environment ConsistentAnnotations they agree wherever `Θ_R` is defined,
and differ only at the regions some `letregion` of the program binds
(`theta_diff`).
-/
import SoCal.Region.Translate
import SoCal.Admission

namespace SoCal.RegionAlloc

open SoCal

variable {P : Program} {b : Boot}

/-! ### The two program region typing environments -/

theorem brel_legacy {R : Region} {τ : Ty} (h : BRel P b R τ) : Legacy.BRel P b R τ := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- The region-allocation ConsistentAnnotations follows from the fixed-environment
one: the region-allocation `B(P;b)` is contained in the fixed-environment one. -/
theorem consistent_of_legacy (h : Legacy.ConsistentAnnotations P b) : ConsistentAnnotations P b :=
  fun R τ₁ τ₂ h₁ h₂ => h R τ₁ τ₂ (brel_legacy h₁) (brel_legacy h₂)

theorem legacy_theta_iff (hc : Legacy.ConsistentAnnotations P b) {R : Region} {τ : Ty} :
    Legacy.programTheta P b R = some τ ↔ Legacy.BRel P b R τ := by
  unfold Legacy.programTheta
  constructor
  · intro h
    by_cases hh : ∃ τ, Legacy.BRel P b R τ
    · rw [dite_eq_left hh] at h; cases h; exact Classical.choose_spec hh
    · rw [dite_eq_right hh] at h; cases h
  · intro h
    rw [dite_eq_left ⟨τ, h⟩]
    exact congrArg some (hc R _ _ (Classical.choose_spec ⟨τ, h⟩) h)

theorem theta_iff (hc : Legacy.ConsistentAnnotations P b) {R : Region} {τ : Ty} :
    programTheta P b R = some τ ↔ BRel P b R τ := by
  unfold programTheta
  constructor
  · intro h
    by_cases hh : ∃ τ, BRel P b R τ
    · rw [dite_eq_left hh] at h; cases h; exact Classical.choose_spec hh
    · rw [dite_eq_right hh] at h; cases h
  · intro h
    rw [dite_eq_left ⟨τ, h⟩]
    exact congrArg some (consistent_of_legacy hc R _ _ (Classical.choose_spec ⟨τ, h⟩) h)

theorem theta_agree (hc : Legacy.ConsistentAnnotations P b) {R : Region} {τ : Ty}
    (h : BRel P b R τ) : Legacy.programTheta P b R = programTheta P b R := by
  rw [(theta_iff hc).2 h, (legacy_theta_iff hc).2 (brel_legacy h)]

/-- Where the two environments differ, the region is the binder of some
`letregion` of the main expression or of a declaration body. -/
theorem theta_diff (hc : Legacy.ConsistentAnnotations P b) {R : Region}
    (h : programTheta P b R ≠ Legacy.programTheta P b R) :
    R ∈ binds P.main ∨ ∃ fd ∈ P.funs, R ∈ binds fd.body := by
  rcases hR : programTheta P b R with _ | τ
  · rcases hL : Legacy.programTheta P b R with _ | τ
    · rw [hR, hL] at h; exact absurd rfl h
    · rcases (legacy_theta_iff hc).1 hL with h1 | ⟨fd, hfd, h2⟩ | h3
      · exact Or.inl (mem_binds_of_letregions h1)
      · exact Or.inr ⟨fd, hfd, mem_binds_of_letregions h2⟩
      · have : BRel P b R τ := h3
        rw [(theta_iff hc).2 this] at hR; cases hR
  · exact absurd (hR.trans ((legacy_theta_iff hc).2 (brel_legacy ((theta_iff hc).1 hR))).symm) h

/-- `Θ_L` has declared types (`DeclOK`), from ⊢data and the fixed-environment
DeclaredAnnotations. -/
theorem declOK_legacy (hc : Legacy.ConsistentAnnotations P b) (hda : Legacy.DeclaredAnnotations P b)
    (hwf : WfDecl P.decls) : Legacy.DeclOK P.decls (Legacy.programTheta P b) := by
  refine ⟨hwf, fun R τ h => ?_⟩
  obtain ⟨h1, -, h3, h4⟩ := hda
  rcases (legacy_theta_iff hc).1 h with h | ⟨fd, hfd, h⟩ | ⟨fd, hfd, -, rfl⟩ | ⟨fd, hfd, t, ht, -, rfl⟩ |
      ⟨-, rfl⟩
  · exact h1 (R, τ) (List.mem_append_left _ h)
  · exact h1 (R, τ) (List.mem_append_right _ (List.mem_flatMap.2 ⟨fd, hfd, h⟩))
  · exact (h3 fd hfd).2
  · exact (h3 fd hfd).1 t ht
  · exact h4

/-! ### Schemes of the shape T-FunctionDef asks -/

theorem shaped_res {ts : Scheme} {n : ℕ} (h : Scheme.Shaped ts n) :
    ts.res.loc.pos.region ∈ ts.quant.map Prod.snd ∧ ts.res.loc.pos.path = [] := by
  obtain ⟨hq, -, -, hr⟩ := h
  have hn : n < ts.quant.length := by omega
  rw [hr hn]
  exact ⟨List.mem_map.2 ⟨_, List.getElem_mem hn, rfl⟩, rfl⟩

theorem shaped_arg {ts : Scheme} {n : ℕ} (h : Scheme.Shaped ts n) {t : LTy} (ht : t ∈ ts.args) :
    t.loc.pos.region ∈ ts.quant.map Prod.snd := by
  obtain ⟨hq, ha, hi, -⟩ := h
  obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 ht
  have h1 : i < n := ha ▸ hi'
  have h2 : i < ts.quant.length := by omega
  rw [hi i h1 hi' h2]
  exact List.mem_map.2 ⟨_, List.getElem_mem h2, rfl⟩

/-! ### Region binders under def:singlybound -/

theorem mem_boundRegions_quant {fd : FunDecl} {R : Region} (h : R ∈ fd.scheme.quant.map Prod.snd) :
    R ∈ fd.boundRegions := List.mem_append_left _ (List.mem_dedup.2 h)

theorem mem_boundRegions_body {fd : FunDecl} {R : Region} (h : R ∈ binds fd.body) :
    R ∈ fd.boundRegions := List.mem_append_right _ h

section Singly

variable (hSB : SinglyBound P.main P.funs b.L b.R)
include hSB

theorem sb_reg : ((binds P.main ++ P.funs.flatMap FunDecl.boundRegions) ++ [b.R]).Nodup := hSB.2.1

theorem sb_main_nodup : (binds P.main).Nodup :=
  (List.nodup_append.1 (List.nodup_append.1 (sb_reg hSB)).1).1

theorem sb_funs_nodup : (P.funs.flatMap FunDecl.boundRegions).Nodup :=
  (List.nodup_append.1 (List.nodup_append.1 (sb_reg hSB)).1).2.1

theorem sb_main_ne_boot {R : Region} (h : R ∈ binds P.main) : R ≠ b.R :=
  (List.nodup_append.1 (sb_reg hSB)).2.2 R (List.mem_append_left _ h) b.R (List.mem_singleton_self _)

theorem sb_fun_ne_boot {fd : FunDecl} (hfd : fd ∈ P.funs) {R : Region} (h : R ∈ fd.boundRegions) :
    R ≠ b.R :=
  (List.nodup_append.1 (sb_reg hSB)).2.2 R
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨fd, hfd, h⟩)) b.R (List.mem_singleton_self _)

theorem sb_main_not_fun {fd : FunDecl} (hfd : fd ∈ P.funs) {R : Region} (h : R ∈ binds P.main)
    (h' : R ∈ fd.boundRegions) : False :=
  (List.nodup_append.1 (List.nodup_append.1 (sb_reg hSB)).1).2.2 R h R
    (List.mem_flatMap.2 ⟨fd, hfd, h'⟩) rfl

theorem sb_fun_nodup {fd : FunDecl} (hfd : fd ∈ P.funs) : fd.boundRegions.Nodup :=
  (sb_funs_nodup hSB).sublist (sublist_flatMap_of_mem _ hfd)

/-- A region bound by two declarations is bound by one declaration. -/
theorem sb_fun_unique {i j : ℕ} (hi : i < P.funs.length) (hj : j < P.funs.length) {R : Region}
    (h₁ : R ∈ P.funs[i].boundRegions) (h₂ : R ∈ P.funs[j].boundRegions) : i = j := by
  have hp := (List.nodup_flatMap.1 (sb_funs_nodup hSB)).2
  rw [List.pairwise_iff_getElem] at hp
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hp i j hi hj h h₁ h₂
  · exact hp j i hj hi h h₂ h₁

theorem sb_quant_body {fd : FunDecl} (hfd : fd ∈ P.funs) {R : Region}
    (hq : R ∈ fd.scheme.quant.map Prod.snd) (hb : R ∈ binds fd.body) : False :=
  (List.nodup_append.1 (sb_fun_nodup hSB hfd)).2.2 R (List.mem_dedup.2 hq) R hb rfl

/-- A scheme region of one declaration is not bound in the body of a
declaration. -/
theorem sb_quant_fun {i : ℕ} (hi : i < P.funs.length) {fd' : FunDecl} (hfd' : fd' ∈ P.funs)
    {R : Region} (hq : R ∈ fd'.scheme.quant.map Prod.snd) (hb : R ∈ binds P.funs[i].body) : False := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hfd'
  obtain rfl := sb_fun_unique hSB hi hj (mem_boundRegions_body hb) (mem_boundRegions_quant hq)
  exact sb_quant_body hSB (List.getElem_mem hi) hq hb

theorem sb_main_atoms : (batoms P.main).Nodup :=
  (List.nodup_append.1 (List.nodup_append.1 hSB.1).1).1

theorem sb_fun_atoms {fd : FunDecl} (hfd : fd ∈ P.funs) : (batoms fd.body).Nodup :=
  ((List.nodup_append.1 (List.nodup_append.1 hSB.1).1).2.1.sublist
    (sublist_flatMap_of_mem _ hfd)).sublist (List.sublist_append_right _ _)

theorem sb_main_scoped : Scoped P.main := hSB.2.2.2.1

theorem sb_fun_scoped {i : ℕ} (hi : i < P.funs.length) : Scoped P.funs[i].body := by
  have h := ((hSB.2.2.2.2 i hi).2.2.2)
  refine scoped_of_le h (fun rb h => h) (fun r => ?_) (fun rb h => lb_expr _ rb h)
  simp only [FunDecl.regions, Expr.regions, locRegions, List.map_append, List.count_append]
  omega

end Singly

/-! ### T-FunctionDef -/

theorem mem_bootA {DD : Decls} {Θ : Theta} {R₀ R : Region} {L : Atom} (h : R ≠ R₀) :
    Legacy.bootA DD Θ R₀ L R = none := by
  simp [Legacy.bootA, h]

theorem mem_bootA' {DD : Decls} {Θ : Theta} {R₀ R : Region} {L : Atom} (h : R ≠ R₀) :
    bootA DD Θ R₀ L R = none := by
  simp [bootA, h]

/-- **T-FunctionDef translates.** Under the fixed-environment
ConsistentAnnotations, DeclaredAnnotations and def:singlybound, and ⊢data, a
fixed-environment `⊢fun` of the `i`-th declaration at `Θ_L` gives a
region-allocation `⊢fun` at `Θ_R`. `hsh` (every declaration's scheme has
T-FunctionDef's shape) holds since every declaration has a fixed-environment
`⊢fun`. -/
theorem funOk_compat (hc : Legacy.ConsistentAnnotations P b) (hda : Legacy.DeclaredAnnotations P b)
    (hSB : SinglyBound P.main P.funs b.L b.R) (hwf : WfDecl P.decls)
    (hsh : ∀ fd ∈ P.funs, Scheme.Shaped fd.scheme fd.params.length)
    {i : ℕ} (hi : i < P.funs.length)
    (F : Legacy.FunOk P.decls P.funs (Legacy.programTheta P b) P.funs[i]) :
    Nonempty (FunOk P.decls P.funs (programTheta P b) P.funs[i]) := by
  have hfd : P.funs[i] ∈ P.funs := List.getElem_mem hi
  generalize hfe : P.funs[i] = fd at F hfd
  cases F with
  | tFun N' U' hshape hatoms hvars D hdisch hU =>
  subst hU
  have hbody : ∀ {R}, R ∈ binds fd.body → R ∈ binds P.funs[i].body := fun h => hfe ▸ h
  have hres := shaped_res (hsh fd hfd)
  have hresB : BRel P b fd.scheme.res.loc.pos.region fd.scheme.res.ty := Or.inl ⟨fd, hfd, rfl, rfl⟩
  have hθres := theta_agree hc hresB
  have hok := declOK_legacy hc hda hwf
  -- Every region outside the scheme's regions is dead for the body's inputs.
  have hdead : ∀ R, R ∉ fd.scheme.quant.map Prod.snd →
      Legacy.Dead (Legacy.bootA P.decls (Legacy.programTheta P b) fd.scheme.res.loc.pos.region
        fd.scheme.res.loc.atom)
        {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2} ∅ R := by
    intro R hR
    refine ⟨mem_bootA fun h => hR (h ▸ hres.1), fun l hl => ?_, fun l hl => absurd hl (Set.notMem_empty l)⟩
    obtain ⟨q, hq, rfl⟩ := hl
    exact fun h => hR (h ▸ List.mem_map.2 ⟨q, List.mem_of_mem_take hq, rfl⟩)
  have H : Hyp (Legacy.programTheta P b) (programTheta P b) ∅
      ⟨paramEnv fd.params fd.scheme.args,
        {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
        fun _ => none,
        Legacy.bootA P.decls (Legacy.programTheta P b) fd.scheme.res.loc.pos.region
          fd.scheme.res.loc.atom,
        Legacy.rootFamily P.decls (Legacy.programTheta P b) fd.scheme.res.loc.atom
          fd.scheme.res.loc.pos.region, ∅,
        Legacy.bootA P.decls (Legacy.programTheta P b) fd.scheme.res.loc.pos.region
          fd.scheme.res.loc.atom, N', {fd.scheme.res.loc}, fd.body, fd.scheme.res⟩ :=
    { bnd := (List.nodup_append.1 (sb_fun_nodup hSB hfd)).2.1
      atm := sb_fun_atoms hSB hfd
      sc := hfe ▸ sb_fun_scoped hSB hi
      lr := fun p hp => (legacy_theta_iff hc).2 (Or.inr (Or.inl ⟨fd, hfd, hp⟩))
      dom := fun R hR => by
        rcases hθ : programTheta P b R with _ | τ
        · rfl
        · exfalso
          rcases (theta_iff hc).1 hθ with ⟨fd', hfd', hr, -⟩ | ⟨fd', hfd', t, ht, hr, -⟩ | ⟨hr, -⟩
          · exact sb_quant_fun hSB hi hfd' (hr ▸ (shaped_res (hsh fd' hfd')).1) (hbody hR)
          · exact sb_quant_fun hSB hi hfd' (hr ▸ shaped_arg (hsh fd' hfd') ht) (hbody hR)
          · exact sb_fun_ne_boot hSB hfd (mem_boundRegions_body hR) hr
      agree := fun R hb _ hne => by
        refine hdead R fun hq => ?_
        rcases theta_diff hc hne with hm | ⟨fd', hfd', hm⟩
        · exact sb_main_not_fun hSB hfd hm (mem_boundRegions_quant hq)
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hfd'
          obtain ⟨i', hi', hi'e⟩ := List.mem_iff_getElem.1 hfd
          obtain rfl := sb_fun_unique hSB hj hi' (mem_boundRegions_body hm)
            (hi'e ▸ mem_boundRegions_quant hq)
          exact hb (hi'e ▸ hm)
      dead := fun R hR => hdead R fun hq => sb_quant_body hSB hfd hq hR
      qe := fun R h => absurd h (Set.notMem_empty R)
      qs := fun R h => absurd h (Set.notMem_empty R)
      roots := fun m hm _ => by rw [Set.mem_singleton_iff] at hm; subst hm; exact hres.2 }
  obtain ⟨D'⟩ := translate hok D H
  dsimp only at D'
  have hA : maskA (· ∈ binds fd.body) (Legacy.bootA P.decls (Legacy.programTheta P b)
      fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom) =
      bootA P.decls (programTheta P b) fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom := by
    funext R
    by_cases hR : R ∈ binds fd.body
    · rw [(maskA_spec _ _ R).1 hR]
      exact (mem_bootA' fun h => sb_quant_body hSB hfd (h ▸ hres.1) hR).symm
    · rw [(maskA_spec _ _ R).2 hR, bootA_congr hθres]
  have hU : maskU (· ∈ binds fd.body) {fd.scheme.res.loc} = {fd.scheme.res.loc} := by
    ext m
    simp only [maskU, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, fun h => sb_quant_body hSB hfd hres.1 h⟩
  rw [hA, hU, bootA_congr hθres, rootFamily_congr hθres] at D'
  have hdisch' : rootFamily P.decls (programTheta P b) fd.scheme.res.loc.atom
      fd.scheme.res.loc.pos.region ∩ N' = ∅ := by
    rw [← rootFamily_congr hθres]; exact hdisch
  exact ⟨FunOk.tFun fd N' {fd.scheme.res.loc} hshape hatoms hvars D' hdisch' rfl ⟨_, (theta_iff hc).2 hresB⟩⟩

/-! ### T-Program's main premise -/

/-- **The main premise translates.** Under the fixed-environment
ConsistentAnnotations, DeclaredAnnotations and def:singlybound, and ⊢data, a
fixed-environment derivation of T-Program's main premise at `Θ_L`, discharged
(`hdisch`, `hroot`), gives a region-allocation derivation of the main premise
at `Θ_R`, with the output allocation
environment and consumable set masked at the main expression's `letregion`
binders. `hsh` as in `funOk_compat`. -/
theorem main_compat (hc : Legacy.ConsistentAnnotations P b) (hda : Legacy.DeclaredAnnotations P b)
    (hSB : SinglyBound P.main P.funs b.L b.R) (hwf : WfDecl P.decls)
    (hsh : ∀ fd ∈ P.funs, Scheme.Shaped fd.scheme fd.params.length)
    {A' : AEnv} {N' U' : LocSet} {t : LTy} {τR : Ty}
    (D : Legacy.HasType P.decls P.funs (Legacy.programTheta P b)
      (Legacy.bootJudg P.decls (Legacy.programTheta P b) b.R b.L A' N' U' P.main t τR))
    (hroot : ∀ l ∈ U', l.pos.path = []) :
    Nonempty (HasType P.decls P.funs (programTheta P b)
      (bootJudg P.decls (programTheta P b) b.R b.L (maskA (· ∈ binds P.main) A') N'
        (maskU (· ∈ binds P.main) U') P.main t τR)) := by
  have hθb := theta_agree hc (P := P) (b := b) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hok := declOK_legacy hc hda hwf
  have hdead : ∀ R, R ≠ b.R →
      Legacy.Dead (Legacy.bootA P.decls (Legacy.programTheta P b) b.R b.L) ∅ ∅ R := fun R hR =>
    ⟨mem_bootA hR, fun l hl => absurd hl (Set.notMem_empty l), fun l hl => absurd hl (Set.notMem_empty l)⟩
  have H : Hyp (Legacy.programTheta P b) (programTheta P b) ∅
      (Legacy.bootJudg P.decls (Legacy.programTheta P b) b.R b.L A' N' U' P.main t τR) :=
    { bnd := sb_main_nodup hSB
      atm := sb_main_atoms hSB
      sc := sb_main_scoped hSB
      lr := fun p hp => (legacy_theta_iff hc).2 (Or.inl hp)
      dom := fun R hR => by
        rcases hθ : programTheta P b R with _ | τ
        · rfl
        · exfalso
          rcases (theta_iff hc).1 hθ with ⟨fd', hfd', hr, -⟩ | ⟨fd', hfd', t, ht, hr, -⟩ | ⟨hr, -⟩
          · exact sb_main_not_fun hSB hfd' hR
              (mem_boundRegions_quant (hr ▸ (shaped_res (hsh fd' hfd')).1))
          · exact sb_main_not_fun hSB hfd' hR (mem_boundRegions_quant (hr ▸ shaped_arg (hsh fd' hfd') ht))
          · exact sb_main_ne_boot hSB hR hr
      agree := fun R hb _ hne => by
        rcases theta_diff hc hne with hm | ⟨fd', hfd', hm⟩
        · exact absurd hm hb
        · exact hdead R (sb_fun_ne_boot hSB hfd' (mem_boundRegions_body hm))
      dead := fun R hR => hdead R (sb_main_ne_boot hSB hR)
      qe := fun R h => absurd h (Set.notMem_empty R)
      qs := fun R h => absurd h (Set.notMem_empty R)
      roots := fun m hm _ => hroot m hm }
  obtain ⟨D'⟩ := translate hok D H
  simp only [Legacy.bootJudg] at D'
  rw [bootA_congr hθb, rootFamily_congr hθb] at D'
  exact ⟨D'⟩

end SoCal.RegionAlloc

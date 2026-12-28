/-
Step 3 of lem:preservation-ap's chain: the parameter-only component
`σ_par` carries step 2's derivation (`HasType.relocate` at `CallData.reloc`),
without injectivity; the invariant the relocation reads is established at
step 2's actual components.
-/
import SoCal.Results.CallSubst
import SoCal.Results.RelocateRegion

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem mapKeys_none {α β : Type} (f : α → α) (g : β → β) :
    mapKeys f g (fun _ : α => (none : Option β)) = fun _ => none := by
  funext a'
  simp [mapKeys]

namespace CallData
variable (c : CallData DD Θ)

/-- The one-root substitution `σ_out` of this call. -/
def out : LocSubst := LocSubst.one c.L c.lout.atom c.R c.lout.pos.region c.lout.pos.path

theorem R_ne_R' : c.R ≠ c.lout.pos.region := c.hR'root _ c.hres

theorem lout_mem : c.lout ∈ c.σ.targets := by
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem c.hres
  rw [← c.hout k hk he]; exact List.getElem_mem _

theorem L_mem : c.L ∈ c.σ.roots.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) c.hres

end CallData

/-- Step 3: relocation by `σ_par` at step 2's output, the body's picks `P`
(its binder atoms) being no quantified atom and no target atom, and its region
binders no quantified region and no target region.

The body may bind regions; `hrb₀` holds vacuously when it binds none. The
relocation is `HasType.relocateR`. -/
theorem ap_stage_par (c : CallData DD Θ) {fd : FunDecl} (hq : fd.scheme.quant = c.σ.roots)
    (hresl : fd.scheme.res.loc = Loc.root c.L c.R) (hshape : fd.scheme.Shaped fd.params.length)
    {e₀ : Expr} (P : Set Atom) (hP : ∀ a ∈ e₀.atomBinders.map Prod.fst, a ∈ P)
    (hnd₀ : (e₀.atomBinders.map Prod.fst).Nodup)
    (hrb₀ : ∀ R ∈ e₀.boundRegions, R ∉ c.σ.roots.map Prod.snd ∧ ∀ t ∈ c.σ.targets, t.pos.region ≠ R)
    (hPMA : ∀ a ∈ P, a ∉ c.σ.roots.map Prod.fst) (hPT : ∀ a ∈ P, ∀ t ∈ c.σ.targets, t.atom ≠ a)
    (D₂ : HasType DD FD Θ
      ⟨c.out.tenv (bodyJudg DD Θ fd e₀).Γ, c.out.locSet (bodyJudg DD Θ fd e₀).Sg,
        c.out.cenv (bodyJudg DD Θ fd e₀).C, c.out.aenv (bodyJudg DD Θ fd e₀).A,
        c.out.locSet (bodyJudg DD Θ fd e₀).N, c.out.locSet (bodyJudg DD Θ fd e₀).U,
        c.out.aenv (bodyJudg DD Θ fd e₀).A', c.out.locSet (bodyJudg DD Θ fd e₀).N',
        c.out.locSet (bodyJudg DD Θ fd e₀).U', c.out.expr e₀, c.out.lty (bodyJudg DD Θ fd e₀).t⟩)
    (hcc : D₂.ClauseComplete) :
    ∃ D₃ : HasType DD FD Θ
      ⟨c.reloc.tenv (c.out.tenv (bodyJudg DD Θ fd e₀).Γ), c.reloc.locSet (c.out.locSet (bodyJudg DD Θ fd e₀).Sg),
        c.out.cenv (bodyJudg DD Θ fd e₀).C, c.out.aenv (bodyJudg DD Θ fd e₀).A,
        c.out.locSet (bodyJudg DD Θ fd e₀).N, c.out.locSet (bodyJudg DD Θ fd e₀).U,
        c.out.aenv (bodyJudg DD Θ fd e₀).A', c.out.locSet (bodyJudg DD Θ fd e₀).N',
        c.out.locSet (bodyJudg DD Θ fd e₀).U', c.reloc.expr (c.out.expr e₀),
        c.reloc.lty (c.out.lty (bodyJudg DD Θ fd e₀).t)⟩,
      DNode.ShapeKE id (DNode.e _ _ D₂) (DNode.e _ _ D₃) ∧ D₃.ClauseComplete := by
  have hRR' := c.R_ne_R'
  have hL'P : c.lout.atom ∉ P := fun h => hPT _ h _ c.lout_mem rfl
  -- step 2 keeps the body's binders
  have hab : (c.out.expr e₀).atomBinders.map Prod.fst = e₀.atomBinders.map Prod.fst := by
    refine Expr.abFst_mapLocs _ _ e₀ fun l _ ha => ?_
    simp only [CallData.out, LocSubst.one_loc]
    split_ifs with h₁ h₂
    · exact absurd (h₂ ▸ c.L_mem) (hPMA _ (hP _ ha))
    · rfl
    · rfl
  have hB₂ : ∀ a ∈ (c.out.expr e₀).atomBinders.map Prod.fst, a ∈ P := fun a h => hP a (hab ▸ h)
  let LetA : Set Atom := {a | a ∈ (c.out.expr e₀).llAtoms}
  let PatA : Set Atom := {a | a ∈ (c.out.expr e₀).pbAtoms}
  have hLP : ∀ a ∈ LetA, a ∉ PatA := Expr.ll_pb_disjoint (hab ▸ hnd₀)
  have hfr : ∀ a, (a ∈ LetA ∨ a ∈ PatA) → a ∉ c.reloc.MA ∧ a ∉ c.reloc.TA := by
    intro a ha
    have hp : a ∈ P := hB₂ a (ha.elim Expr.ll_sub Expr.pb_sub)
    refine ⟨hPMA a hp, ?_⟩
    rintro (h | ⟨t, ht, rfl⟩)
    · exact hPMA _ hp h
    · exact hPT _ hp t ht rfl
  have hnotP : ∀ a, (a ∈ c.σ.roots.map Prod.fst ∨ a = c.lout.atom) → a ∉ LetA ∧ a ∉ PatA := by
    rintro a ha
    have : a ∉ P := by
      rcases ha with h | rfl
      · exact fun hp => hPMA a hp h
      · exact hL'P
    exact ⟨fun h => this (hB₂ a (Expr.ll_sub h)), fun h => this (hB₂ a (Expr.pb_sub h))⟩
  -- the step-2 environments
  have hbootR : bootA DD Θ c.R c.L c.R = some (.started (constFam DD Θ c.R c.L)) := by simp [bootA]
  have hbootR' : bootA DD Θ c.R c.L c.lout.pos.region = none := by simp [bootA, Ne.symm hRR']
  have hA₂ : c.out.aenv (bootA DD Θ c.R c.L) = Function.update (Function.update (bootA DD Θ c.R c.L) c.R none)
      c.lout.pos.region (some (.started (LocSubst.moveFam c.L c.lout.atom c.lout.pos.path
        (constFam DD Θ c.R c.L)))) := LocSubst.one_aenv hRR' hbootR hbootR'
  have hSgq : ∀ l ∈ (bodyJudg DD Θ fd e₀).Sg, l.atom ∈ c.σ.roots.map Prod.fst := by
    rintro l ⟨q, hqm, rfl⟩
    rw [← hq]; exact List.mem_map_of_mem (List.mem_of_mem_take hqm)
  have hout_atom : ∀ l : Loc, l.atom ∈ c.σ.roots.map Prod.fst →
      (c.out.loc l).atom ∈ c.σ.roots.map Prod.fst ∨ (c.out.loc l).atom = c.lout.atom := by
    intro l hl
    simp only [CallData.out, LocSubst.one_loc]
    split_ifs with h₁ h₂
    · exact Or.inr rfl
    · exact Or.inl hl
    · exact Or.inl hl
  have hparam := paramEnv_loc hshape
  have I : RelocIn c.reloc LetA PatA (c.out.tenv (bodyJudg DD Θ fd e₀).Γ)
      (c.out.locSet (bodyJudg DD Θ fd e₀).Sg) (c.out.cenv (bodyJudg DD Θ fd e₀).C)
      (c.out.aenv (bodyJudg DD Θ fd e₀).A) (c.out.locSet (bodyJudg DD Θ fd e₀).N)
      (c.out.locSet (bodyJudg DD Θ fd e₀).U) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro l ⟨m, ⟨hma, hmr, -⟩, rfl⟩
      simp only [bodyJudg, hresl, Loc.root] at hma hmr
      have hl : c.out.loc m = ⟨c.lout.atom, ⟨c.lout.pos.region, c.lout.pos.path ++ m.pos.path⟩⟩ := by
        simp only [CallData.out, LocSubst.one_loc, if_pos hmr, if_pos hma]
      rw [hl]
      exact ⟨⟨c.hL'root, c.not_par_R'⟩, (hnotP _ (Or.inr rfl)).2⟩
    · rintro l ⟨m, hm, -⟩; simp [bodyJudg] at hm
    · intro l le h
      simp [bodyJudg, LocSubst.cenv, mapKeys_none] at h
    · intro R st h
      simp only [bodyJudg, hresl, Loc.root] at h
      rw [hA₂] at h
      by_cases hR : R = c.lout.pos.region
      · subst hR
        simp only [Function.update_self, Option.some.injEq] at h
        refine ⟨c.not_par_R', fun G π a hG hGa => ?_⟩
        subst h
        simp only [AState.started.injEq] at hG; subst hG
        by_cases hπ : ∃ π'', π = c.lout.pos.path ++ π''
        · obtain ⟨π'', rfl⟩ := hπ
          rw [LocSubst.moveFam_app] at hGa
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hGa
          have hbL : b = c.L := by
            simp only [constFam] at hb; split_ifs at hb; exact (Option.some.inj hb).symm
          subst hbL; simp only [if_pos rfl]; exact c.hL'root
        · rw [LocSubst.moveFam_not _ hπ] at hGa; cases hGa
      · rw [Function.update_of_ne hR] at h
        by_cases hR₂ : R = c.R
        · subst hR₂; simp at h
        · rw [Function.update_of_ne hR₂] at h; simp [bootA, hR₂] at h
    · rintro l ⟨m, hm, rfl⟩ ha
      exact absurd ha ((hnotP _ (hout_atom m (hSgq m hm))).1)
    · rintro l₁ ⟨m, hm, rfl⟩ l₂ - - ha
      exact absurd ha ((hnotP _ (hout_atom m (hSgq m hm))).2)
    · intro z t hz
      simp only [LocSubst.tenv, Option.map_eq_some_iff] at hz
      obtain ⟨t₀, ht₀, rfl⟩ := hz
      exact ⟨t₀.loc, hparam z t₀ ht₀, rfl⟩
  have hrb₂ : RelocBound c.reloc ((c.out.expr e₀).regionBinders.map Prod.fst) := by
    have h := Expr.rb_mapLocs e₀ c.out.loc id
    simp only [List.map_id] at h
    intro R hR
    have hR₀ : R ∈ e₀.boundRegions := by
      have : (c.out.expr e₀).regionBinders.map Prod.fst = e₀.regionBinders.map Prod.fst := h
      rw [this] at hR; exact hR
    obtain ⟨hq, ht⟩ := hrb₀ R hR₀
    refine ⟨fun hpar => hq ?_, fun ρ hpar he => ?_⟩
    · obtain ⟨⟨q, hqm, hqe⟩, -⟩ := hpar
      exact hqe ▸ List.mem_map_of_mem hqm
    · obtain ⟨k, hk, -, htp⟩ := c.targetPos_dom hpar.1
      have hg : c.reloc.g ρ = c.σ.pos ρ := by
        show c.g ρ = c.σ.pos ρ
        simp only [CallData.g]; rw [if_pos (show c.IsPar ρ.region from hpar)]
      rw [hg] at he
      simp only [LocSubst.pos, htp] at he
      exact ht _ (List.getElem_mem _) he
  obtain ⟨-, D₃, sh⟩ := D₂.relocateR c.reloc LetA PatA hLP hfr hcc hrb₂
    (fun a h => h) (fun a h => h) I
  exact ⟨D₃, sh, HasType.cc_of_shape sh.shapeK.shape hcc⟩

end SoCal

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

namespace CallData
variable (c : CallData DD Θ)

theorem targetPos_R : c.σ.targetPos c.R = some c.lout.pos := by
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem c.hres
  have := LocSubst.targetPos_of c.hlen c.hcons hk
  rw [he] at this; rw [this, c.hout k hk he]

/-- `σ_par ∘ σ_out = σ` at every location of a quantified region not on the
call's output atom. -/
theorem comp_loc {l : Loc} (hr : l.pos.region ∈ c.σ.roots.map Prod.snd) (ha : l.atom ≠ c.lout.atom) :
    c.f (c.out.loc l) = c.σ.loc l := by
  simp only [out, LocSubst.one_loc]
  by_cases hR : l.pos.region = c.R
  · rw [if_pos hR]
    have hu : c.unOut (if l.atom = c.L then c.lout.atom else l.atom) = l.atom := by
      simp only [unOut]; split_ifs with h₁ h₂ h₂ <;> simp_all
    simp only [f, if_pos rfl, hu, if_true]
    simp only [LocSubst.loc, hR, c.targetPos_R, Pos.extend]
  · rw [if_neg hR]
    have hne : l.pos.region ≠ c.lout.pos.region := by
      obtain ⟨q, hq, he⟩ := List.mem_map.1 hr
      exact he ▸ c.hR'root q hq
    have hpar : c.IsPar l.pos.region := by
      obtain ⟨q, hq, he⟩ := List.mem_map.1 hr
      exact ⟨⟨q, hq, he⟩, hR⟩
    simp only [f, if_neg hne, if_pos hpar]

/-- At a region that is neither quantified nor the call's output region (a
fresh region a freshened body binds), `σ_out`, `σ_par` and `σ` all fix a
location. -/
theorem comp_loc_fix {l : Loc} (hr : l.pos.region ∉ c.σ.roots.map Prod.snd)
    (hro : l.pos.region ≠ c.lout.pos.region) : c.f (c.out.loc l) = c.σ.loc l := by
  have hR : l.pos.region ≠ c.R := fun h => hr (h ▸ List.mem_map_of_mem (f := Prod.snd) c.hres)
  have hpar : ¬ c.IsPar l.pos.region := fun h => hr (by
    obtain ⟨⟨q, hq, he⟩, -⟩ := h; exact he ▸ List.mem_map_of_mem hq)
  have hdom : ¬ c.σ.IsDomain l.pos.region := fun ⟨q, hq, he⟩ => hr (he ▸ List.mem_map_of_mem hq)
  have h1 : c.out.loc l = l := by simp only [out, LocSubst.one_loc]; rw [if_neg hR]
  rw [h1]
  simp only [f, if_neg hro, if_neg hpar]
  simp only [LocSubst.loc, LocSubst.targetPos_none hdom]

end CallData

end SoCal

/-
lem:subst-fresh (Freshening).

`Freshen` (def:freshen, `freshenE`) renames each binding occurrence of a body,
in that binder's own lexical scope, to a fresh name from a supply. The proof
is by induction on the body's derivation, carrying, at each judgment,
* the renaming in force in the subject's scope (`ρ`: variables and atoms, as
  `freshenE` itself carries it, with shadowing), and
* the renaming the judgment's environments are read through (`f`, atoms):
  the atoms bound so far in the traversal, each at its fresh name.
The two agree on every atom the subject names (`FH.agree`); they differ on an
atom a finished sibling bound, whose name the environments still carry (it
may stand in an allocation family, a pending set or a consumable set) while
the subject names it nowhere (the scope discipline, `ScopeA`). A judgment's
inputs are read through `f`, its outputs and type through the map `f'` after
its own binders (`FOut`). At the root both maps are the identity on every
name the judgment's components carry, which the lemma's hypothesis `hbin`
provides (no atom the body binds occurs in
the components, the outputs or the type).
-/
import SoCal.Results.FreshenFacts
import SoCal.Findings.SubstFresh
import SoCal.Results.WeakenGS
import SoCal.Results.TransformTraces

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Names of a judgment's environments -/

def EnvAtoms (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) : Set Atom :=
  Γ.atoms ∪ Sg.atoms ∪ C.atoms ∪ A.atoms ∪ N.atoms ∪ U.atoms

theorem HasType.out_env {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    J.A'.atoms ∪ J.N'.atoms ∪ J.U'.atoms ⊆ EnvAtoms J.Γ J.Sg J.C J.A J.N J.U ∪ {a | a ∈ J.e.atoms} :=
  lem_output_atoms D hcc

theorem HasType.t_env {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    J.t.loc.atom ∈ EnvAtoms J.Γ J.Sg J.C J.A J.N J.U ∪ {a | a ∈ J.e.atoms} :=
  (D.outputNames hcc).2

/-! ### The context, read through the renamings -/

/-- `Γ'` is `Γ` read through the renamings: each free variable at its renamed
variable with its type's atom mapped by `f`; every entry `Γ'` has is a type
at a location of `Σ`, mapped by `f`. -/
def CtxF (ρ : Ren) (f : Atom → Atom) (Γ Γ' : TEnv) (Sg : LocSet) (fv : List Var) : Prop :=
  (∀ x ∈ fv, ∀ t, Γ x = some t → Γ' (ρ.var x) = some (FR.lty f t)) ∧
  (∀ y t', Γ' y = some t' → ∃ t : LTy, t.loc ∈ Sg ∧ t' = FR.lty f t)

/-- The hypotheses carried at a judgment. `Orig` is a fixed set of atoms,
every name the given derivation's judgments carry; the supply's names lie
outside it. -/
structure FH (Orig : Set Atom) (ρ : Ren) (f : Atom → Atom) (s : Supply) (Γ' Γ : TEnv) (Sg : LocSet)
    (C : CEnv) (A : AEnv) (N U : LocSet) (eAtoms eBound : List Atom) (eFree eAll : List Var) : Prop where
  reg : ∀ r, ρ.region r = r
  agree : ∀ a ∈ eAtoms, ρ.atom a = f a
  ctx : CtxF ρ f Γ Γ' Sg eFree
  locs : ∀ x t, Γ x = some t → t.loc ∈ Sg
  origE : EnvAtoms Γ Sg C A N U ⊆ Orig
  origA : ∀ a ∈ eAtoms, a ∈ Orig
  nb : ∀ a ∈ eBound, a ∉ EnvAtoms Γ Sg C A N U
  sa : s.atoms.Nodup
  sv : s.vars.Nodup
  saO : ∀ a ∈ s.atoms, a ∉ Orig
  svE : ∀ x ∈ s.vars, x ∉ eAll
  finj : Set.InjOn f Orig
  fs : ∀ a, f a ≠ a → f a ∉ s.atoms
  fO : ∀ a ∈ Orig, f a ≠ a → f a ∉ Orig
  ρv : ∀ x, ρ.var x ≠ x → ρ.var x ∉ s.vars

/-- What a judgment gives: the map after its own binders (`f'`), agreeing with
`f` off them, new values taken from the supply's consumed part, injective on
`Orig`, and the rewritten derivation. -/
def FOut (Orig : Set Atom) (f : Atom → Atom) (s s' : Supply) (eBound : List Atom)
    (P : (Atom → Atom) → Prop) : Prop :=
  ∃ f' : Atom → Atom, (∀ a, a ∉ eBound → f' a = f a) ∧
    (∀ a, f' a ≠ f a → f' a ∈ s.atoms ∧ f' a ∉ s'.atoms) ∧ Set.InjOn f' Orig ∧ P f'

/-! ### Renamings at unrenamed regions -/

theorem Ren.loc_FR {ρ : Ren} {f : Atom → Atom} (hreg : ∀ r, ρ.region r = r) {l : Loc}
    (h : ρ.atom l.atom = f l.atom) : ρ.loc l = FR.loc f l := by
  simp [Ren.loc, FR.loc, hreg, h]

theorem Ren.lty_FR {ρ : Ren} {f : Atom → Atom} (hreg : ∀ r, ρ.region r = r) {t : LTy}
    (h : ρ.atom t.loc.atom = f t.loc.atom) : ρ.lty t = FR.lty f t := by
  simp [Ren.lty, FR.lty, Ren.loc_FR hreg h]

/-! ### Carrying the hypotheses -/

theorem EnvAtoms.intro {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {a : Atom}
    (h : a ∈ Γ.atoms ∨ a ∈ Sg.atoms ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨ a ∈ N.atoms ∨ a ∈ U.atoms) :
    a ∈ EnvAtoms Γ Sg C A N U := by
  simp only [EnvAtoms, Set.mem_union]; tauto

theorem EnvAtoms.elim {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {a : Atom}
    (h : a ∈ EnvAtoms Γ Sg C A N U) :
    a ∈ Γ.atoms ∨ a ∈ Sg.atoms ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨ a ∈ N.atoms ∨ a ∈ U.atoms := by
  simp only [EnvAtoms, Set.mem_union] at h; tauto

/-- The same judgment environments, a part of the subject, and what remains
of the supply. -/
theorem FH.sub {Orig : Set Atom} {ρ : Ren} {f : Atom → Atom} {s s₁ : Supply} {Γ' Γ : TEnv} {Sg : LocSet}
    {C : CEnv} {A : AEnv} {N U : LocSet} {ats ats₁ bd bd₁ : List Atom} {fv fv₁ av av₁ : List Var}
    (H : FH Orig ρ f s Γ' Γ Sg C A N U ats bd fv av) (hs : s₁.Rest s) (hat : ∀ a ∈ ats₁, a ∈ ats)
    (hbd : ∀ a ∈ bd₁, a ∈ bd) (hfv : ∀ x ∈ fv₁, x ∈ fv) (hav : ∀ x ∈ av₁, x ∈ av) :
    FH Orig ρ f s₁ Γ' Γ Sg C A N U ats₁ bd₁ fv₁ av₁ where
  reg := H.reg
  agree a ha := H.agree a (hat a ha)
  ctx := ⟨fun x hx t ht => H.ctx.1 x (hfv x hx) t ht, H.ctx.2⟩
  locs := H.locs
  origE := H.origE
  origA a ha := H.origA a (hat a ha)
  nb a ha := H.nb a (hbd a ha)
  sa := hs.atoms_nodup H.sa
  sv := hs.vars_nodup H.sv
  saO a ha := H.saO a (hs.atoms_sub ha)
  svE x hx h := H.svE x (hs.vars_sub hx) (hav x h)
  finj := H.finj
  fs a ha h := H.fs a ha (hs.atoms_sub h)
  fO := H.fO
  ρv x hx h := H.ρv x hx (hs.vars_sub h)

/-- A map after a finished part keeps the carried properties at what remains
of the supply. -/
theorem FH.fs_after {f f₁ : Atom → Atom} {s s₂ : Supply}
    (hfs : ∀ a, f a ≠ a → f a ∉ s.atoms) (hs₂ : s₂.Rest s)
    (hn₁ : ∀ a, f₁ a ≠ f a → f₁ a ∈ s.atoms ∧ f₁ a ∉ s₂.atoms) :
    ∀ a, f₁ a ≠ a → f₁ a ∉ s₂.atoms := by
  intro a ha h
  by_cases e : f₁ a = f a
  · rw [e] at ha h; exact hfs a ha (hs₂.atoms_sub h)
  · exact (hn₁ a e).2 h

theorem FH.fO_after {Orig : Set Atom} {f f₁ : Atom → Atom} {s s₂ : Supply}
    (hfO : ∀ a ∈ Orig, f a ≠ a → f a ∉ Orig) (hsO : ∀ a ∈ s.atoms, a ∉ Orig)
    (hn₁ : ∀ a, f₁ a ≠ f a → f₁ a ∈ s.atoms ∧ f₁ a ∉ s₂.atoms) :
    ∀ a ∈ Orig, f₁ a ≠ a → f₁ a ∉ Orig := by
  intro a ha hne
  by_cases e : f₁ a = f a
  · rw [e] at hne ⊢; exact hfO a ha hne
  · exact hsO _ (hn₁ a e).1

/-- Two maps agreeing off `B` agree on a set missing `B`. -/
theorem agree_on {f f' : Atom → Atom} {B : List Atom} (h : ∀ a, a ∉ B → f' a = f a) {X : Set Atom}
    (hX : ∀ a ∈ X, a ∉ B) : ∀ a ∈ X, f a = f' a := fun a ha => (h a (hX a ha)).symm

theorem FR.keyInj_orig {Orig : Set Atom} {f : Atom → Atom} (hf : Set.InjOn f Orig) {C : CEnv}
    (hC : C.atoms ⊆ Orig) : FR.KeyInj f C :=
  FR.keyInj_of_injOn hf fun k hk => by
    obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 hk
    exact hC ⟨k, le, hle, Or.inl rfl⟩

/-! ### Binders and the maps -/

/-- A supply name is no image of a name the judgments carry. -/
theorem FH.notin_img {Orig : Set Atom} {ρ : Ren} {f : Atom → Atom} {s : Supply} {Γ' Γ : TEnv}
    {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {ats bd : List Atom} {fv av : List Var}
    (H : FH Orig ρ f s Γ' Γ Sg C A N U ats bd fv av) {a : Atom} (ha : a ∈ s.atoms) {X : Set Atom}
    (hX : X ⊆ Orig) : a ∉ f '' X := by
  rintro ⟨b, hb, e⟩
  by_cases hfb : f b = b
  · rw [hfb] at e; subst e; exact H.saO b ha (hX hb)
  · exact H.fs b hfb (e ▸ ha)

theorem FH.fresh {Orig : Set Atom} {ρ : Ren} {f : Atom → Atom} {s : Supply} {Γ' Γ : TEnv}
    {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {ats bd : List Atom} {fv av : List Var}
    (H : FH Orig ρ f s Γ' Γ Sg C A N U ats bd fv av) {a : Atom} (ha : a ∈ s.atoms) :
    AtomFreshEnvs a Γ' (FR.locSet f Sg) (FR.cenv f C) (FR.aenv f A) (FR.locSet f N) (FR.locSet f U) := by
  have hE := H.origE
  have sub : ∀ {Y : Set Atom}, Y ⊆ EnvAtoms Γ Sg C A N U → a ∉ f '' Y :=
    fun hY => H.notin_img ha (hY.trans hE)
  have hKC : FR.KeyInj f C := FR.keyInj_orig H.finj fun b hb => hE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y, t', hy, rfl⟩
    obtain ⟨t, htS, rfl⟩ := H.ctx.2 y t' hy
    exact sub (Y := Sg.atoms) (fun b hb => EnvAtoms.intro (Or.inr (Or.inl hb))) ⟨t.loc.atom, ⟨t.loc, htS, rfl⟩, rfl⟩
  · rw [FR.locSet_atoms]; exact sub fun b hb => EnvAtoms.intro (Or.inr (Or.inl hb))
  · exact fun h => sub (fun b hb => EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb)))) (FR.cenv_atoms hKC h)
  · rw [FR.aenv_atoms]; exact sub fun b hb => EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inl hb))))
  · rw [FR.locSet_atoms]; exact sub fun b hb => EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))
  · rw [FR.locSet_atoms]; exact sub fun b hb => EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb)))))

theorem FH.injOn_update {Orig : Set Atom} {ρ : Ren} {f : Atom → Atom} {s : Supply} {Γ' Γ : TEnv}
    {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {ats bd : List Atom} {fv av : List Var}
    (H : FH Orig ρ f s Γ' Γ Sg C A N U ats bd fv av) {L a : Atom} (ha : a ∈ s.atoms) :
    Set.InjOn (Function.update f L a) Orig := by
  intro b₁ h₁ b₂ h₂ e
  by_cases e₁ : b₁ = L <;> by_cases e₂ : b₂ = L
  · rw [e₁, e₂]
  · subst e₁; simp only [Function.update_self, Function.update_of_ne e₂] at e
    exact absurd ⟨b₂, rfl, e.symm⟩ (H.notin_img ha (X := {b₂}) (by simpa using h₂))
  · subst e₂; simp only [Function.update_self, Function.update_of_ne e₁] at e
    exact absurd ⟨b₁, rfl, e⟩ (H.notin_img ha (X := {b₁}) (by simpa using h₁))
  · simp only [Function.update_of_ne e₁, Function.update_of_ne e₂] at e
    exact H.finj h₁ h₂ e

theorem Ren.locExpr_FR {ρ : Ren} {f : Atom → Atom} (hreg : ∀ r, ρ.region r = r) {le : LocExpr}
    (h : ∀ a ∈ locAtoms le.locs, ρ.atom a = f a) : ρ.locExpr le = FR.lexpr f le := by
  cases le <;> simp_all [Ren.locExpr, LocExpr.mapLocs, FR.lexpr, Ren.loc, FR.loc, LocExpr.locs, locAtoms,
    LTy.mapLoc, FR.lty]

/-- The hypotheses at a `letloc`'s continuation: the bound atom at its fresh
name in both renamings, the environments the rule's where-clause extends. -/
theorem FH.letloc_child {Orig : Set Atom} {ρ : Ren} {f : Atom → Atom} {s s₁ : Supply} {Γ' Γ : TEnv}
    {Sg : LocSet} {C C₁ : CEnv} {A A₁ : AEnv} {N N₁ U : LocSet} {l : Loc} {le : LocExpr} {e : Expr}
    {a' : Atom}
    (H : FH Orig ρ f s Γ' Γ Sg C A N U (Expr.letloc l le e).atoms (Expr.letloc l le e).boundAtoms
      (Expr.letloc l le e).freeVars (Expr.letloc l le e).allVars)
    (hsc : ScopeA (.letloc l le e)) (hta : s.takeAtom = some (a', s₁))
    (hfr : l.atom ∉ EnvAtoms Γ Sg C A N U)
    (henv : EnvAtoms Γ Sg C₁ A₁ N₁ U ⊆ EnvAtoms Γ Sg C A N U ∪ {l.atom} ∪ {a | a ∈ locAtoms le.locs}) :
    FH Orig { ρ with atom := Function.update ρ.atom l.atom a' } (Function.update f l.atom a') s₁ Γ' Γ Sg
      C₁ A₁ N₁ U e.atoms e.boundAtoms e.freeVars e.allVars := by
  obtain ⟨sce, hLb, hLle, hble⟩ := hsc.letloc
  obtain ⟨hsa, hsr, hsv⟩ := Supply.takeAtom_eq hta
  have ha's : a' ∈ s.atoms := by rw [hsa]; exact List.mem_cons_self
  have ha's₁ : a' ∉ s₁.atoms := by have := H.sa; rw [hsa] at this; exact (List.nodup_cons.1 this).1
  have hs₁ : ∀ b ∈ s₁.atoms, b ∈ s.atoms := fun b hb => by rw [hsa]; exact List.mem_cons_of_mem _ hb
  have hat : ∀ a ∈ e.atoms, a ∈ (Expr.letloc l le e).atoms := by
    intro a ha; simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append] at ha ⊢; exact Or.inr (Or.inr ha)
  have hatl : l.atom ∈ (Expr.letloc l le e).atoms := by simp [Expr.atoms, Expr.locs, locAtoms]
  have hatle : ∀ a ∈ locAtoms le.locs, a ∈ (Expr.letloc l le e).atoms := by
    intro a ha; simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append] at ha ⊢; exact Or.inr (Or.inl ha)
  have hbd : ∀ a ∈ e.boundAtoms, a ∈ (Expr.letloc l le e).boundAtoms := by
    intro a ha; simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons] at ha ⊢
    exact Or.inr ha
  have hSg : ∀ t : LTy, t.loc ∈ Sg → t.loc.atom ≠ l.atom := fun t ht e =>
    hfr (EnvAtoms.intro (Or.inr (Or.inl ⟨t.loc, ht, e⟩)))
  refine
    { reg := H.reg
      agree := fun a ha => ?_
      ctx := ⟨fun z hz t ht => ?_, fun y t' hy => ?_⟩
      locs := H.locs
      origE := fun a ha => ?_
      origA := fun a ha => H.origA a (hat a ha)
      nb := fun a ha hin => ?_
      sa := by have := H.sa; rw [hsa] at this; exact (List.nodup_cons.1 this).2
      sv := by rw [hsv]; exact H.sv
      saO := fun a ha => H.saO a (hs₁ a ha)
      svE := fun x hx => by rw [hsv] at hx; exact H.svE x hx
      finj := H.injOn_update ha's
      fs := fun a ha h => ?_
      fO := fun a ha h => ?_
      ρv := fun x hx h => H.ρv x hx (by rw [← hsv]; exact h) }
  · show Function.update ρ.atom l.atom a' a = Function.update f l.atom a' a
    by_cases e : a = l.atom
    · subst e; simp
    · simp only [Function.update_of_ne e]; exact H.agree a (hat a ha)
  · have := H.ctx.1 z hz t ht
    rw [this]
    simp [FR.lty, FR.loc, Function.update_of_ne (hSg t (H.locs z t ht))]
  · obtain ⟨t, htS, rfl⟩ := H.ctx.2 y t' hy
    exact ⟨t, htS, by simp [FR.lty, FR.loc, Function.update_of_ne (hSg t htS)]⟩
  · rcases henv ha with (h | h) | h
    · exact H.origE h
    · rw [Set.mem_singleton_iff.1 h]; exact H.origA _ hatl
    · exact H.origA _ (hatle _ h)
  · rcases henv hin with (h | h) | h
    · exact H.nb a (hbd a ha) h
    · exact hLb (Set.mem_singleton_iff.1 h ▸ ha)
    · exact (hble a ha).1 h
  · by_cases e : a = l.atom
    · subst e; simp only [Function.update_self] at h; exact ha's₁ h
    · simp only [Function.update_of_ne e] at ha h; exact H.fs a ha (hs₁ _ h)
  · by_cases e : a = l.atom
    · subst e; simp only [Function.update_self]; exact H.saO _ ha's
    · simp only [Function.update_of_ne e] at h ⊢; exact H.fO a ha h

/-- The output of a `letloc`, from its continuation's. -/
theorem letloc_out {f f' : Atom → Atom} {s s₁ s' : Supply} {l : Loc} {le : LocExpr} {e : Expr} {a' : Atom}
    (hta : s.takeAtom = some (a', s₁)) (hs' : s'.Rest s₁) (hLb : l.atom ∉ e.boundAtoms)
    (fa : ∀ a, a ∉ e.boundAtoms → f' a = Function.update f l.atom a' a)
    (fn : ∀ a, f' a ≠ Function.update f l.atom a' a → f' a ∈ s₁.atoms ∧ f' a ∉ s'.atoms)
    (hns : s.atoms.Nodup) :
    (∀ a, a ∉ (Expr.letloc l le e).boundAtoms → f' a = f a) ∧
      (∀ a, f' a ≠ f a → f' a ∈ s.atoms ∧ f' a ∉ s'.atoms) := by
  obtain ⟨hsa, -, -⟩ := Supply.takeAtom_eq hta
  have hs₁ : ∀ b ∈ s₁.atoms, b ∈ s.atoms := fun b hb => by rw [hsa]; exact List.mem_cons_of_mem _ hb
  have ha's₁ : a' ∉ s₁.atoms := by rw [hsa] at hns; exact (List.nodup_cons.1 hns).1
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at ha
    rw [fa a ha.2, Function.update_of_ne ha.1]
  · by_cases e : f' a = Function.update f l.atom a' a
    · by_cases hal : a = l.atom
      · subst hal
        rw [e, Function.update_self] at ha ⊢
        exact ⟨by rw [hsa]; exact List.mem_cons_self, fun h => ha's₁ (hs'.atoms_sub h)⟩
      · rw [e, Function.update_of_ne hal] at ha; exact absurd rfl ha
    · obtain ⟨h₁, h₂⟩ := fn a e
      exact ⟨hs₁ _ h₁, h₂⟩

theorem LocSet.atoms_union_single {N : LocSet} {l : Loc} : (N ∪ {l}).atoms ⊆ N.atoms ∪ {l.atom} := by
  intro a ha
  rcases LocSet.atoms_union ha with h | ⟨m, hm, rfl⟩
  · exact Or.inl h
  · rw [Set.mem_singleton_iff.1 hm]; exact Or.inr rfl

theorem fresh_env {L : Atom} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (h : AtomFreshEnvs L Γ Sg C A N U) : L ∉ EnvAtoms Γ Sg C A N U := fun hin => by
  rcases EnvAtoms.elim hin with h' | h' | h' | h' | h' | h'
  exacts [h.1 h', h.2.1 h', h.2.2.1 h', h.2.2.2.1 h', h.2.2.2.2.1 h', h.2.2.2.2.2 h']

theorem envAtoms_letloc {Γ : TEnv} {Sg : LocSet} {C C₁ : CEnv} {A A₁ : AEnv} {N N₁ U : LocSet} {L : Atom}
    {ls : List Atom} (hC : C₁.atoms ⊆ C.atoms ∪ {a | a = L ∨ a ∈ ls}) (hA : A₁.atoms ⊆ A.atoms ∪ {L})
    (hN : N₁.atoms ⊆ N.atoms ∪ {L}) :
    EnvAtoms Γ Sg C₁ A₁ N₁ U ⊆ EnvAtoms Γ Sg C A N U ∪ {L} ∪ {a | a ∈ ls} := by
  intro a ha
  rcases EnvAtoms.elim ha with h | h | h | h | h | h
  · exact Or.inl (Or.inl (EnvAtoms.intro (Or.inl h)))
  · exact Or.inl (Or.inl (EnvAtoms.intro (Or.inr (Or.inl h))))
  · rcases hC h with h | h | h
    · exact Or.inl (Or.inl (EnvAtoms.intro (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rcases hA h with h | h
    · exact Or.inl (Or.inl (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inl (Or.inr h)
  · rcases hN h with h | h
    · exact Or.inl (Or.inl (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

/-- A name the rewritten output or type carries at the bound atom's fresh name
is the bound atom itself. -/
theorem out_bound {Orig : Set Atom} {f' : Atom → Atom} (hi : Set.InjOn f' Orig) {L a' : Atom}
    (hL : f' L = a') (hLO : L ∈ Orig) {m : Loc} (hm : m.atom ∈ Orig) {ρ : Pos}
    (e : FR.loc f' m = ⟨a', ρ⟩) : m = ⟨L, ρ⟩ := by
  obtain ⟨b, q⟩ := m
  simp only [FR.loc, Loc.mk.injEq] at e
  obtain ⟨e₁, rfl⟩ := e
  simp only at hm
  rw [hi hm hLO (e₁.trans hL.symm)]

theorem chainRoot_atom {C : CEnv} {l l₀ : Loc} (h : ChainRoot C l l₀) : l₀.atom = l.atom ∨ l₀.atom ∈ C.atoms := by
  obtain ⟨hp, -, k, ls, h₀, hk, hlinks⟩ := h
  cases k with
  | zero => left; rw [← h₀, ← hk]
  | succ k =>
    right
    obtain ⟨K, ki, t, e⟩ := hlinks 1 le_rfl (by omega)
    refine ⟨_, _, e, Or.inr ?_⟩
    simp only [LocExpr.locs, locAtoms, List.map_cons, List.mem_cons]
    left; rw [← h₀]

theorem atoms_fiber {L : Atom} {P : Pos → Prop} : LocSet.atoms {l : Loc | l.atom = L ∧ P l.pos} ⊆ {L} := by
  rintro a ⟨l, ⟨h, -⟩, rfl⟩; exact h

theorem rootFamily_fiber {DD : Decls} {Θ : Theta} (L : Atom) (R : Region) :
    rootFamily DD Θ L R = {l | l.atom = L ∧ (fun q : Pos => q.region = R ∧ RegPath DD Θ R q.path) l.pos} := rfl

theorem famMap_congr {f g : Atom → Atom} {A : AEnv} {R : Region} {F : Path → Option Atom}
    (hF : A R = some (.started F)) (h : ∀ b ∈ A.atoms, g b = f b) :
    (fun π => (F π).map g) = fun π => (F π).map f := by
  funext π; cases hπ : F π with
  | none => rfl
  | some b => simp [h b ⟨R, F, π, hF, hπ⟩]

/-- A judgment that binds nothing keeps the map. -/
theorem FOut.nil {Orig : Set Atom} {f : Atom → Atom} {s s' : Supply} {P : (Atom → Atom) → Prop}
    (h : FOut Orig f s s' [] P) : P f := by
  obtain ⟨f', h₁, -, -, hP⟩ := h
  have : f' = f := funext fun a => h₁ a (by simp)
  rwa [this] at hP

theorem scopeA_val (v : Val) : ScopeA (.val v) := ⟨by simp [Expr.atomBinders], by simp [Expr.atomBinders]⟩

/-! ### A clause's binder names -/

theorem find_zip_atom : ∀ (bs : List (Var × LTy)) (names : List (Var × Atom)) (_ : names.length = bs.length)
    (_ : (bs.map (·.2.loc.atom)).Nodup) (i : ℕ) (hi : i < bs.length),
    (bs.zip names).find? (·.1.2.loc.atom = bs[i].2.loc.atom) = some (bs[i], names[i]'(by omega))
  | [], _, _, _, i, hi => by simp at hi
  | b :: bs, n :: ns, hl, hnd, i, hi => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < bs.length := by simpa using hi
      have hne : ¬ (b.2.loc.atom = bs[i].2.loc.atom) := fun e => hnd.1 _ (List.getElem_mem hi') e.symm
      simp only [List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ, hne, decide_false]
      exact find_zip_atom bs ns (by simpa using hl) hnd.2 i hi'
  | _ :: _, [], hl, _, _, _ => by simp at hl

theorem find_zip_atom_none : ∀ (bs : List (Var × LTy)) (names : List (Var × Atom)) (a : Atom),
    (∀ b ∈ bs, b.2.loc.atom ≠ a) → (bs.zip names).find? (·.1.2.loc.atom = a) = none
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | b :: bs, n :: ns, a, h => by
    simp only [List.zip_cons_cons, List.find?_cons, h b List.mem_cons_self, decide_false]
    exact find_zip_atom_none bs ns a fun b' hb' => h b' (List.mem_cons_of_mem _ hb')

theorem find_zip_var : ∀ (bs : List (Var × LTy)) (names : List (Var × Atom)) (_ : names.length = bs.length)
    (_ : (bs.map (·.1)).Nodup) (i : ℕ) (hi : i < bs.length),
    (bs.zip names).find? (·.1.1 = bs[i].1) = some (bs[i], names[i]'(by omega))
  | [], _, _, _, i, hi => by simp at hi
  | b :: bs, n :: ns, hl, hnd, i, hi => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < bs.length := by simpa using hi
      have hne : ¬ (b.1 = bs[i].1) := fun e => hnd.1 _ (List.getElem_mem hi') e.symm
      simp only [List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ, hne, decide_false]
      exact find_zip_var bs ns (by simpa using hl) hnd.2 i hi'
  | _ :: _, [], hl, _, _, _ => by simp at hl

theorem find_zip_var_none : ∀ (bs : List (Var × LTy)) (names : List (Var × Atom)) (y : Var),
    (∀ b ∈ bs, b.1 ≠ y) → (bs.zip names).find? (·.1.1 = y) = none
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | b :: bs, n :: ns, y, h => by
    simp only [List.zip_cons_cons, List.find?_cons, h b List.mem_cons_self, decide_false]
    exact find_zip_var_none bs ns y fun b' hb' => h b' (List.mem_cons_of_mem _ hb')

/-- The environment map in a clause's branch: each binder atom at its fresh
name, every other atom as before. -/
def clauseMap (f : Atom → Atom) (bs : List (Var × LTy)) (names : List (Var × Atom)) (a : Atom) : Atom :=
  ((bs.zip names).find? (·.1.2.loc.atom = a)).map (·.2.2) |>.getD (f a)

theorem clauseMap_bind {f : Atom → Atom} {bs : List (Var × LTy)} {names : List (Var × Atom)}
    (hl : names.length = bs.length) (hnd : (bs.map (·.2.loc.atom)).Nodup) (i : ℕ) (hi : i < bs.length) :
    clauseMap f bs names bs[i].2.loc.atom = (names[i]'(by omega)).2 := by
  simp [clauseMap, find_zip_atom bs names hl hnd i hi]

theorem clauseMap_other {f : Atom → Atom} {bs : List (Var × LTy)} {names : List (Var × Atom)} {a : Atom}
    (h : ∀ b ∈ bs, b.2.loc.atom ≠ a) : clauseMap f bs names a = f a := by
  simp [clauseMap, find_zip_atom_none bs names a h]

theorem clause_atom_bind {ρ : Ren} {bs : List (Var × LTy)} {names : List (Var × Atom)}
    (hl : names.length = bs.length) (hnd : (bs.map (·.2.loc.atom)).Nodup) (i : ℕ) (hi : i < bs.length) :
    (ρ.clause bs names).atom bs[i].2.loc.atom = (names[i]'(by omega)).2 := by
  simp [Ren.clause, find_zip_atom bs names hl hnd i hi]

theorem clause_atom_other {ρ : Ren} {bs : List (Var × LTy)} {names : List (Var × Atom)} {a : Atom}
    (h : ∀ b ∈ bs, b.2.loc.atom ≠ a) : (ρ.clause bs names).atom a = ρ.atom a := by
  simp [Ren.clause, find_zip_atom_none bs names a h]

theorem clause_var_bind {ρ : Ren} {bs : List (Var × LTy)} {names : List (Var × Atom)}
    (hl : names.length = bs.length) (hnd : (bs.map (·.1)).Nodup) (i : ℕ) (hi : i < bs.length) :
    (ρ.clause bs names).var bs[i].1 = (names[i]'(by omega)).1 := by
  simp [Ren.clause, find_zip_var bs names hl hnd i hi]

theorem clause_var_other {ρ : Ren} {bs : List (Var × LTy)} {names : List (Var × Atom)} {y : Var}
    (h : ∀ b ∈ bs, b.1 ≠ y) : (ρ.clause bs names).var y = ρ.var y := by
  simp [Ren.clause, find_zip_var_none bs names y h]

theorem clauseBinders_length {ρ : Ren} {bs : List (Var × LTy)} {names : List (Var × Atom)}
    (hl : names.length = bs.length) : (ρ.clauseBinders bs names).length = bs.length := by
  simp [Ren.clauseBinders, hl]

theorem clauseBinders_get {ρ : Ren} {bs : List (Var × LTy)} {names : List (Var × Atom)}
    (hl : names.length = bs.length) (i : ℕ) (hi : i < (ρ.clauseBinders bs names).length) :
    (ρ.clauseBinders bs names)[i] = ((names[i]'(by rw [clauseBinders_length hl] at hi; omega)).1,
      (⟨(bs[i]'(by rw [clauseBinders_length hl] at hi; exact hi)).2.ty,
        ⟨(names[i]'(by rw [clauseBinders_length hl] at hi; omega)).2,
          (ρ.loc (bs[i]'(by rw [clauseBinders_length hl] at hi; exact hi)).2.loc).pos⟩⟩ : LTy)) := by
  simp [Ren.clauseBinders]

theorem clauseBinders_fst {ρ : Ren} {bs : List (Var × LTy)} {names : List (Var × Atom)}
    (hl : names.length = bs.length) : (ρ.clauseBinders bs names).map (·.1) = names.map (·.1) := by
  apply List.ext_getElem (by simp [clauseBinders_length hl, hl])
  intro i h₁ h₂
  simp [Ren.clauseBinders]

theorem clauseBinders_atoms {ρ : Ren} {bs : List (Var × LTy)} {names : List (Var × Atom)}
    (hl : names.length = bs.length) : (ρ.clauseBinders bs names).map (·.2.loc.atom) = names.map (·.2) := by
  apply List.ext_getElem (by simp [clauseBinders_length hl, hl])
  intro i h₁ h₂
  simp [Ren.clauseBinders]

/-! ### A clause's outputs -/

theorem PatType.out_env {J : PJudg} (D : PatType DD FD Θ J) (hcc : D.ClauseComplete) :
    J.A'.atoms ∪ J.N'.atoms ∪ J.U'.atoms ∪ {J.t.loc.atom} ⊆
      EnvAtoms J.Γ J.Sg J.C J.A J.N J.U ∪ {a | a ∈ J.pat.atoms} := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D₁ =>
    have ho := D₁.out_env hcc
    have ht := D₁.t_env hcc
    have hlift : ∀ a ∈ EnvAtoms (TEnv.extend Γ bs) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) C A N U ∪ {a | a ∈ e.atoms},
        a ∈ EnvAtoms Γ Sg C A N U ∪ {a | a ∈ (Pat.mk K bs e).atoms} := by
      have hbat : ∀ b ∈ bs, b.2.loc.atom ∈ (Pat.mk K bs e).atoms := fun b hb => by
        simp only [Pat.atoms, Pat.locs, locAtoms, List.map_append, List.mem_append, List.mem_map]
        exact Or.inl ⟨b.2.loc, ⟨b, hb, rfl⟩, rfl⟩
      rintro a (ha | ha)
      · rcases EnvAtoms.elim ha with h | h | h | h | h | h
        · rcases TEnv.atoms_extend h with h | ⟨b, hb, rfl⟩
          · exact Or.inl (EnvAtoms.intro (Or.inl h))
          · exact Or.inr (hbat b hb)
        · rcases LocSet.atoms_union h with h | ⟨m, ⟨b, hb, rfl⟩, rfl⟩
          · exact Or.inl (EnvAtoms.intro (Or.inr (Or.inl h)))
          · exact Or.inr (hbat b hb)
        all_goals exact Or.inl (EnvAtoms.intro (by tauto))
      · right
        simp only [Pat.atoms, Pat.locs, locAtoms, List.map_append, List.mem_append, Set.mem_setOf_eq]
        exact Or.inr ha
    rintro a (((ha | ha) | ha) | ha)
    · exact hlift a (ho (Or.inl (Or.inl ha)))
    · exact hlift a (ho (Or.inl (Or.inr ha)))
    · exact hlift a (ho (Or.inr ha))
    · rw [Set.mem_singleton_iff.1 ha]; exact hlift _ ht

theorem freshenPat_con {ρ : Ren} {s s' : Supply} {p p' : Pat} (h : freshenPat ρ s p = some (p', s')) :
    p'.con = p.con := by
  obtain ⟨K, bs, e⟩ := p
  obtain ⟨names, s₁, e', -, -, rfl⟩ := freshenPat_mk h
  rfl

/-! ### Region binders against the supply (region-allocation extension)

A body's `letregion` binders may already carry the names Freshen gives them
(lem:subst-fresh renames the binders beforehand, one lem:subst-reg step each):
then the binders, in preorder, are a prefix of the supply's regions, and
Freshen renames each binder to itself. -/

theorem prefix_split' {α : Type} {a b x y : List α} (h : a ++ b <+: x ++ y) (hl : a.length = x.length) :
    b <+: y := by
  obtain ⟨t, ht⟩ := h
  rw [List.append_assoc] at ht
  exact ⟨t, (List.append_inj ht hl).2⟩

/-- Freshen consumes one supply region per `letregion` binder, in preorder. -/
theorem freshenE_supply_regions : ∀ (e : Expr) (ρ : Ren) (s s' : Supply) (e' : Expr),
    freshenE ρ s e = some (e', s') →
      ∃ X : List Region, s.regions = X ++ s'.regions ∧ X.length = e.regionBinders.length := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ (ρ : Ren) (s s' : Supply) (e' : Expr),
      freshenE ρ s p.body = some (e', s') →
        ∃ X : List Region, s.regions = X ++ s'.regions ∧ X.length = p.body.regionBinders.length)
    (motive_3 := fun ps => ∀ (ρ : Ren) (s s' : Supply) (ps' : List Pat),
      freshenPats ρ s ps = some (ps', s') →
        ∃ X : List Region, s.regions = X ++ s'.regions ∧ X.length = (Pat.listRegionBinders ps).length) with
  | val v => intro ρ s s' e' h; rw [(freshenE_val h).2]; exact ⟨[], rfl, rfl⟩
  | app f ls vs => intro ρ s s' e' h; rw [(freshenE_app h).2]; exact ⟨[], rfl, rfl⟩
  | datacon K l vs => intro ρ s s' e' h; rw [(freshenE_datacon h).2]; exact ⟨[], rfl, rfl⟩
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro ρ s s' e' h
    obtain ⟨x', s₁, e₁', s₂, e₂', h₁, h₂, h₃, -⟩ := freshenE_letE h
    obtain ⟨X₁, hX₁, hl₁⟩ := ih₁ _ _ _ _ h₂
    obtain ⟨X₂, hX₂, hl₂⟩ := ih₂ _ _ _ _ h₃
    refine ⟨X₁ ++ X₂, ?_, ?_⟩
    · rw [← (Supply.takeVar_eq h₁).2.1, hX₁, hX₂, List.append_assoc]
    · simp [Expr.regionBinders, hl₁, hl₂]
  | letloc l le e ih =>
    intro ρ s s' e' h
    obtain ⟨a', s₁, e₁', h₁, h₂, -⟩ := freshenE_letloc h
    obtain ⟨X, hX, hl⟩ := ih _ _ _ _ h₂
    exact ⟨X, by rw [← (Supply.takeAtom_eq h₁).2.1, hX], by simpa [Expr.regionBinders] using hl⟩
  | letregion R τ e ih =>
    intro ρ s s' e' h
    obtain ⟨R', s₁, e₁', h₁, h₂, -⟩ := freshenE_letregion h
    obtain ⟨X, hX, hl⟩ := ih _ _ _ _ h₂
    exact ⟨R' :: X, by rw [(Supply.takeRegion_eq h₁).1, hX]; rfl, by simp [Expr.regionBinders, hl]⟩
  | case v ps ih =>
    intro ρ s s' e' h
    obtain ⟨ps', h₁, -⟩ := freshenE_case h
    obtain ⟨X, hX, hl⟩ := ih _ _ _ _ h₁
    exact ⟨X, hX, by simpa [Expr.regionBinders] using hl⟩
  | mk K bs e ih => rename_i ρ s s' e' h; exact ih ρ s s' e' h
  | nil =>
    rename_i ρ s s' ps' h
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact ⟨[], rfl, rfl⟩
  | cons p ps ihp ihps =>
    rename_i ρ s s' ps' h
    obtain ⟨K, bs, e⟩ := p
    obtain ⟨names, s₁, e', s₂, ps₁, h₁, h₂, h₃, -⟩ := freshenPats_cons h
    obtain ⟨X₁, hX₁, hl₁⟩ := ihp _ _ _ _ h₂
    obtain ⟨X₂, hX₂, hl₂⟩ := ihps _ _ _ _ h₃
    refine ⟨X₁ ++ X₂, ?_, ?_⟩
    · rw [← (Supply.takeBinders_eq h₁).2.2.2, hX₁, hX₂, List.append_assoc]
    · simp only [Pat.body] at hl₁
      simp [Pat.listRegionBinders, Pat.regionBinders, hl₁, hl₂]

theorem freshenPat_supply_regions {ρ : Ren} {s s' : Supply} {p p' : Pat}
    (h : freshenPat ρ s p = some (p', s')) :
    ∃ X : List Region, s.regions = X ++ s'.regions ∧ X.length = p.regionBinders.length := by
  obtain ⟨K, bs, e⟩ := p
  obtain ⟨names, s₁, e', h₁, h₂, -⟩ := freshenPat_mk h
  obtain ⟨X, hX, hl⟩ := freshenE_supply_regions _ _ _ _ _ h₂
  exact ⟨X, by rw [← (Supply.takeBinders_eq h₁).2.2.2, hX], by simpa [Pat.regionBinders] using hl⟩

/-- `freshenPats_nth`, with each clause's binders a prefix of its supply's
regions when the whole list's are. -/
theorem freshenPats_nth_rb : ∀ {ρ : Ren} {s s' : Supply} {ps ps' : List Pat},
    freshenPats ρ s ps = some (ps', s') → (Pat.listRegionBinders ps).map Prod.fst <+: s.regions →
    ∃ hl : ps'.length = ps.length,
      ∀ i (hi : i < ps.length), ∃ sᵢ sᵢ', freshenPat ρ sᵢ ps[i] = some (ps'[i]'(hl ▸ hi), sᵢ') ∧
        sᵢ.Rest s ∧ s'.Rest sᵢ' ∧ ps[i].regionBinders.map Prod.fst <+: sᵢ.regions
  | ρ, s, s', [], ps', h, _ => by
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun i hi => by simp at hi⟩
  | ρ, s, s', p :: ps, ps', h, hp => by
    obtain ⟨p', s₁, ps₁, h₁, h₂, rfl⟩ := freshenPats_cons' h
    simp only [Pat.listRegionBinders, List.map_append] at hp
    obtain ⟨X, hX, hl⟩ := freshenPat_supply_regions h₁
    have hp₂ : (Pat.listRegionBinders ps).map Prod.fst <+: s₁.regions :=
      prefix_split' (hX ▸ hp) (by simp [hl])
    obtain ⟨hl', ih⟩ := freshenPats_nth_rb h₂ hp₂
    refine ⟨by simp [hl'], fun i hi => ?_⟩
    cases i with
    | zero =>
      exact ⟨s, s₁, by simpa using h₁, .refl _, freshenPats_rest h₂,
        by simpa using (List.prefix_append _ _).trans hp⟩
    | succ i =>
      obtain ⟨sᵢ, sᵢ', h₃, h₄, h₅, h₆⟩ := ih i (by simpa using hi)
      exact ⟨sᵢ, sᵢ', by simpa using h₃, h₄.trans (freshenPat_rest h₁), h₅, by simpa using h₆⟩

theorem AEnv.atoms_insertUnstarted_sub (A : AEnv) (R : Region) :
    (A.insertUnstarted R).atoms ⊆ A.atoms := by
  rintro a ⟨R', F, π, h, hF⟩
  by_cases hR : R' = R
  · subst hR; simp [AEnv.insertUnstarted] at h
  · rw [AEnv.insertUnstarted, Function.update_of_ne hR] at h
    exact ⟨R', F, π, h, hF⟩

/-- The carried hypotheses at a `letregion` body: the same, with the body's
allocation environment (which gains an unstarted key and no atom). -/
theorem FH.insertUnstarted {Orig : Set Atom} {ρ : Ren} {f : Atom → Atom} {s : Supply} {Γ' Γ : TEnv}
    {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {ats bd : List Atom} {fv av : List Var}
    (H : FH Orig ρ f s Γ' Γ Sg C A N U ats bd fv av) (R : Region) :
    FH Orig ρ f s Γ' Γ Sg C (A.insertUnstarted R) N U ats bd fv av := by
  have hsub : EnvAtoms Γ Sg C (A.insertUnstarted R) N U ⊆ EnvAtoms Γ Sg C A N U := by
    rintro a ((((( h | h) | h) | h) | h) | h)
    · exact EnvAtoms.intro (Or.inl h)
    · exact EnvAtoms.intro (Or.inr (Or.inl h))
    · exact EnvAtoms.intro (Or.inr (Or.inr (Or.inl h)))
    · exact EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inl (AEnv.atoms_insertUnstarted_sub A R h)))))
    · exact EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  exact { H with origE := hsub.trans H.origE, nb := fun a ha h => H.nb a ha (hsub h) }

theorem FR.locSet_mask (f : Atom → Atom) (U : LocSet) (R : Region) :
    FR.locSet f {l | l ∈ U ∧ l.pos.region ≠ R} = {l | l ∈ FR.locSet f U ∧ l.pos.region ≠ R} := by
  ext l
  constructor
  · rintro ⟨m, ⟨hm, hr⟩, rfl⟩; exact ⟨⟨m, hm, rfl⟩, hr⟩
  · rintro ⟨⟨m, hm, rfl⟩, hr⟩; exact ⟨m, ⟨hm, hr⟩, rfl⟩

/-! ### The induction -/


set_option maxHeartbeats 8000000 in
theorem HasType.freshen {J : Judg} (D : HasType DD FD Θ J) :
    ∀ (Orig : Set Atom) (ρ : Ren) (f : Atom → Atom) (s : Supply) (e' : Expr) (s' : Supply) (Γ' : TEnv),
      freshenE ρ s J.e = some (e', s') → J.e.regionBinders.map Prod.fst <+: s.regions → ScopeA J.e → D.ClauseComplete →
      FH Orig ρ f s Γ' J.Γ J.Sg J.C J.A J.N J.U J.e.atoms J.e.boundAtoms J.e.freeVars J.e.allVars →
      FOut Orig f s s' J.e.boundAtoms fun f' => ∃ D' : HasType DD FD Θ
        ⟨Γ', FR.locSet f J.Sg, FR.cenv f J.C, FR.aenv f J.A, FR.locSet f J.N, FR.locSet f J.U,
          FR.aenv f' J.A', FR.locSet f' J.N', FR.locSet f' J.U', e', FR.lty f' J.t⟩,
        DNode.ShapeKE id (DNode.e _ J D) (DNode.e _ _ D') := by
  refine HasType.rec
    (motive_1 := fun Θ J D => ∀ (Orig : Set Atom) (ρ : Ren) (f : Atom → Atom) (s : Supply) (e' : Expr)
      (s' : Supply) (Γ' : TEnv),
      freshenE ρ s J.e = some (e', s') → J.e.regionBinders.map Prod.fst <+: s.regions → ScopeA J.e → D.ClauseComplete →
      FH Orig ρ f s Γ' J.Γ J.Sg J.C J.A J.N J.U J.e.atoms J.e.boundAtoms J.e.freeVars J.e.allVars →
      FOut Orig f s s' J.e.boundAtoms fun f' => ∃ D' : HasType DD FD Θ
        ⟨Γ', FR.locSet f J.Sg, FR.cenv f J.C, FR.aenv f J.A, FR.locSet f J.N, FR.locSet f J.U,
          FR.aenv f' J.A', FR.locSet f' J.N', FR.locSet f' J.U', e', FR.lty f' J.t⟩,
        DNode.ShapeKE id (DNode.e _ J D) (DNode.e _ _ D'))
    (motive_2 := fun Θ J D => ∀ (Orig : Set Atom) (ρ : Ren) (f : Atom → Atom) (s : Supply) (p' : Pat)
      (s' : Supply) (Γ' : TEnv),
      freshenPat ρ s J.pat = some (p', s') → J.pat.regionBinders.map Prod.fst <+: s.regions → ScopeAP J.pat → D.ClauseComplete →
      FH Orig ρ f s Γ' J.Γ J.Sg J.C J.A J.N J.U J.pat.atoms (J.pat.atomBinders.map Prod.fst)
        J.pat.freeVars J.pat.allVars →
      FOut Orig f s s' (J.pat.atomBinders.map Prod.fst) fun f' => ∃ D' : PatType DD FD Θ
        ⟨FR.lty f J.scrut, Γ', FR.locSet f J.Sg, FR.cenv f J.C, FR.aenv f J.A, FR.locSet f J.N,
          FR.locSet f J.U, FR.aenv f' J.A', FR.locSet f' J.N', FR.locSet f' J.U', p', FR.lty f' J.t⟩,
        DNode.ShapeKE id (DNode.p _ J D) (DNode.p _ _ D'))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ Orig ρ f s e' s' Γ' hfr _ _ _ H
    obtain ⟨rfl, rfl⟩ := freshenE_val hfr
    refine ⟨f, fun _ _ => rfl, fun a h => absurd rfl h, H.finj, ?_⟩
    have hx : Γ' (ρ.var x) = some (FR.lty f ⟨τ, l⟩) :=
      H.ctx.1 x (by simp [Expr.freeVars, Val.vars]) _ hΓ
    exact ⟨.tVar Γ' (FR.locSet f Sg) (FR.cenv f C) (FR.aenv f A) (FR.locSet f N) (FR.locSet f U)
      (ρ.var x) τ τR (FR.loc f l) hx (FR.mem_locSet_of hS) hR hτ, DNode.ShapeKE.leaf rfl rfl rfl rfl⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ Orig ρ f s e' s' Γ' hfr _ _ _ H
    obtain ⟨rfl, rfl⟩ := freshenE_val hfr
    refine ⟨f, fun _ _ => rfl, fun a h => absurd rfl h, H.finj, ?_⟩
    have hl : ρ.loc l = FR.loc f l :=
      Ren.loc_FR H.reg (H.agree l.atom (by simp [Expr.atoms, Expr.locs, Val.locs, locAtoms]))
    refine ⟨HasType.cast (by simp [Ren.val, hl]) (.tLoc Γ' (FR.locSet f Sg) (FR.cenv f C) (FR.aenv f A)
      (FR.locSet f N) (FR.locSet f U) τ τR (FR.loc f l) (FR.mem_locSet_of hS) hR hτ),
      DNode.ShapeKE.cast_right _ (DNode.ShapeKE.leaf rfl rfl rfl rfl)⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih Orig ρ f s e' s' Γ' hfr hnr
      hsc hcc H
    obtain ⟨R', s₁, e₁', htr, h₁, rfl⟩ := freshenE_letregion hfr
    have hsr := (Supply.takeRegion_eq htr).1
    obtain ⟨-, hsa₁, -⟩ := Supply.takeRegion_eq htr
    simp only [Expr.regionBinders, List.map_cons] at hnr
    rw [hsr] at hnr
    obtain ⟨hRR, hnr₁⟩ := List.cons_prefix_cons.1 hnr
    have hRR' : R' = R := hRR.symm
    subst R'
    have hupd : Function.update ρ.region R R = ρ.region := by
      funext r
      by_cases hr : r = R
      · subst hr; simp [H.reg]
      · simp [Function.update_of_ne hr]
    have hρ : ({ ρ with region := Function.update ρ.region R R } : Ren) = ρ := by rw [hupd]
    rw [hρ] at h₁
    have H' := (H.sub (.of_takeRegion htr) (fun a ha => ha) (fun a ha => ha) (fun x hx => hx)
      (fun x hx => hx)).insertUnstarted R
    obtain ⟨f', fa', fn', fi', D', sh⟩ := ih Orig ρ f s₁ e₁' s' Γ' h₁ hnr₁ hsc hcc H'
    have hKC : FR.KeyInj f C := FR.keyInj_orig H.finj fun b hb =>
      H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))
    have haeq : FR.aenv f (A.insertUnstarted R) = (FR.aenv f A).insertUnstarted R := by
      simp [AEnv.insertUnstarted, FR.aenv_update, FR.astate]
    obtain ⟨hΓR, hSR, hCR, hAR, hNR₀, hUR₀⟩ := hfresh
    have hfresh' : RegionFreshEnvs R Γ' (FR.locSet f Sg) (FR.cenv f C) (FR.aenv f A) (FR.locSet f N)
        (FR.locSet f U) := by
      refine ⟨?_, by rw [FR.locSet_regions]; exact hSR, fun h => hCR (FR.cenv_regions hKC h),
        by rw [FR.aenv_regionsOcc]; exact hAR, by rw [FR.locSet_regions]; exact hNR₀,
        by rw [FR.locSet_regions]; exact hUR₀⟩
      rintro ⟨y, t', hy, he⟩
      obtain ⟨t₀, ht₀, rfl⟩ := H.ctx.2 y t' hy
      exact hSR ⟨t₀.loc, ht₀, he⟩
    let Dn := HasType.tRegion Γ' (FR.locSet f Sg) (FR.cenv f C) (FR.aenv f A) (FR.locSet f N)
      (FR.locSet f U) (FR.aenv f' A'') (FR.locSet f' N') (FR.locSet f' U') R τ e₁' (FR.lty f' t) hdom
      hfresh' (HasType.cast (by rw [haeq]) D') hne
      (by rintro l ⟨m, hm, rfl⟩; exact hNR m hm) (by rintro l ⟨m, hm, rfl⟩; exact hUR m hm)
    refine ⟨f', fa', fun a ha => ?_, fi', HasType.cast ?_ Dn,
      DNode.ShapeKE.cast_right _ (DNode.ShapeKE.of_children rfl rfl rfl fun i h h' => ?_)⟩
    · rw [← hsa₁]; exact fn' a ha
    · simp only [AEnv.remove, FR.aenv_update, FR.locSet_mask, Option.map_none]
    · match i, h with
      | 0, _ => exact DNode.ShapeKE.cast_right _ sh
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ Orig ρ f s e' s' Γ' hfr hnr
      hsc hcc H
    obtain ⟨x', s₁, e₁', s₂, e₂', hx, h₁, h₂, rfl⟩ := freshenE_letE hfr
    simp only [Expr.regionBinders, List.map_append] at hnr
    rw [← (Supply.takeVar_eq hx).2.1] at hnr
    have hnr₁ : e₁.regionBinders.map Prod.fst <+: s₁.regions := (List.prefix_append _ _).trans hnr
    have hnr₂ : e₂.regionBinders.map Prod.fst <+: s₂.regions := by
      obtain ⟨X, hX, hl⟩ := freshenE_supply_regions _ _ _ _ _ h₁
      rw [hX] at hnr
      exact prefix_split' hnr (by simp [hl])
    obtain ⟨sc₁, sc₂, hb₁, hb₂⟩ := hsc.letE
    obtain ⟨hxs, -, hs₁a⟩ := Supply.takeVar_eq hx
    have hr₁ : s₁.Rest s := .of_takeVar hx
    have hr₂ : s₂.Rest s₁ := freshenE_rest _ _ _ _ _ h₁
    have hr' : s'.Rest s₂ := freshenE_rest _ _ _ _ _ h₂
    have hat₁ : ∀ a ∈ e₁.atoms, a ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).atoms := by
      intro a ha; simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append,
        List.mem_cons, List.mem_append] at ha ⊢; exact Or.inr (Or.inl ha)
    have hat₂ : ∀ a ∈ e₂.atoms, a ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).atoms := by
      intro a ha; simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append,
        List.mem_cons, List.mem_append] at ha ⊢; exact Or.inr (Or.inr ha)
    have hatl : l.atom ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).atoms := by simp [Expr.atoms, Expr.locs, locAtoms]
    have hbd₁ : ∀ a ∈ e₁.boundAtoms, a ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).boundAtoms := by
      intro a ha; simp only [Expr.boundAtoms, Expr.atomBinders, List.map_append, List.mem_append] at ha ⊢
      exact Or.inl ha
    have hbd₂ : ∀ a ∈ e₂.boundAtoms, a ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).boundAtoms := by
      intro a ha; simp only [Expr.boundAtoms, Expr.atomBinders, List.map_append, List.mem_append] at ha ⊢
      exact Or.inr ha
    have hav₁ : ∀ z ∈ e₁.allVars, z ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).allVars := by
      intro z hz; simp only [Expr.allVars, List.mem_cons, List.mem_append]; tauto
    have hav₂ : ∀ z ∈ e₂.allVars, z ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).allVars := by
      intro z hz; simp only [Expr.allVars, List.mem_cons, List.mem_append]; tauto
    have hfv₁ : ∀ z ∈ e₁.freeVars, z ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).freeVars := by
      intro z hz; simp only [Expr.freeVars, List.mem_append]; exact Or.inl hz
    obtain ⟨f₁, fa₁, fn₁, fi₁, D₁', sh₁⟩ :=
      ih₁ Orig ρ f s₁ e₁' s₂ Γ' h₁ hnr₁ sc₁ hcc.1 (H.sub hr₁ hat₁ hbd₁ hfv₁ hav₁)
    -- `f₁` is `f` wherever the context and the other parts are read
    have hl₁ : l.atom ∉ e₁.boundAtoms := fun h => (hb₁ _ h).2 rfl
    have hnbE : ∀ a ∈ EnvAtoms Γ Sg C A N U, a ∉ e₁.boundAtoms := fun a ha h => H.nb a (hbd₁ a h) ha
    have hx'e : x' ∉ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).allVars := H.svE x' (by rw [hxs]; exact List.mem_cons_self)
    have hx's₁ : x' ∉ s₁.vars := by
      have := H.sv; rw [hxs] at this; exact (List.nodup_cons.1 this).1
    have hout₁ := D₁.out_env hcc.1
    have hKC : FR.KeyInj f₁ C := FR.keyInj_orig fi₁ fun a ha =>
      H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl ha))))
    let ρ₂ : Ren := { ρ with var := Function.update ρ.var x x' }
    let Γ₂' : TEnv := Function.update Γ' x' (some (FR.lty f₁ ⟨τ₁, l⟩))
    have H₂ : FH Orig ρ₂ f₁ s₂ Γ₂' (Function.update Γ x (some ⟨τ₁, l⟩)) (Sg ∪ {l}) C A' N' U'
        e₂.atoms e₂.boundAtoms e₂.freeVars e₂.allVars := by
      refine
        { reg := H.reg
          agree := fun a ha => by
            show ρ.atom a = f₁ a
            rw [H.agree a (hat₂ a ha), fa₁ a fun h => (hb₁ a h).1 ha]
          ctx := ⟨fun z hz t ht => ?_, fun y t' hy => ?_⟩
          locs := fun z t ht => ?_
          origE := fun a ha => ?_
          origA := fun a ha => H.origA a (hat₂ a ha)
          nb := fun a ha hin => ?_
          sa := (hr₂.trans hr₁).atoms_nodup H.sa
          sv := (hr₂.trans hr₁).vars_nodup H.sv
          saO := fun a ha => H.saO a ((hr₂.trans hr₁).atoms_sub ha)
          svE := fun z hz h => H.svE z ((hr₂.trans hr₁).vars_sub hz) (hav₂ z h)
          finj := fi₁
          fs := FH.fs_after (fun a ha h => H.fs a ha (hr₁.atoms_sub h)) hr₂ fn₁
          fO := FH.fO_after H.fO (fun a ha => H.saO a (hr₁.atoms_sub ha)) fn₁
          ρv := fun y hy h => ?_ }
      · -- forward
        by_cases hzx : z = x
        · subst hzx
          simp only [Function.update_self, Option.some.injEq] at ht; subst ht
          show Γ₂' (Function.update ρ.var z x' z) = _
          simp [Γ₂']
        · rw [Function.update_of_ne hzx] at ht
          have hz' : z ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).freeVars := by
            simp only [Expr.freeVars, List.mem_append, List.mem_filter]
            exact Or.inr ⟨hz, by simpa using hzx⟩
          have hΓz := H.ctx.1 z hz' t ht
          have hne : ρ.var z ≠ x' := by
            by_cases hv : ρ.var z = z
            · rw [hv]; exact fun e => hx'e (e ▸ Expr.freeVars_sub_allVars hz')
            · exact fun e => H.ρv z hv (by rw [e, hxs]; exact List.mem_cons_self)
          show Γ₂' (Function.update ρ.var x x' z) = _
          rw [Function.update_of_ne hzx]
          simp only [Γ₂', Function.update_of_ne hne, hΓz]
          have ht' : t.loc.atom ∈ EnvAtoms Γ Sg C A N U :=
            EnvAtoms.intro (Or.inr (Or.inl ⟨t.loc, H.locs z t ht, rfl⟩))
          simp [FR.lty, FR.loc, fa₁ _ (hnbE _ ht')]
      · -- backward
        by_cases hyx : y = x'
        · subst hyx
          simp only [Γ₂', Function.update_self, Option.some.injEq] at hy
          exact ⟨⟨τ₁, l⟩, Or.inr rfl, hy.symm⟩
        · simp only [Γ₂', Function.update_of_ne hyx] at hy
          obtain ⟨t, htS, rfl⟩ := H.ctx.2 y t' hy
          refine ⟨t, Or.inl htS, ?_⟩
          have ht' : t.loc.atom ∈ EnvAtoms Γ Sg C A N U :=
            EnvAtoms.intro (Or.inr (Or.inl ⟨t.loc, htS, rfl⟩))
          simp [FR.lty, FR.loc, fa₁ _ (hnbE _ ht')]
      · by_cases hzx : z = x
        · subst hzx; simp only [Function.update_self, Option.some.injEq] at ht; subst ht
          exact Or.inr rfl
        · rw [Function.update_of_ne hzx] at ht; exact Or.inl (H.locs z t ht)
      · rcases EnvAtoms.elim ha with h | h | h | h | h | h
        · rcases TEnv.atoms_update h with h | h
          · exact H.origE (EnvAtoms.intro (Or.inl h))
          · rw [Set.mem_singleton_iff.1 h]; exact H.origA _ hatl
        · rcases LocSet.atoms_union h with h | h
          · exact H.origE (EnvAtoms.intro (Or.inr (Or.inl h)))
          · obtain ⟨m, hm, rfl⟩ := h; rw [Set.mem_singleton_iff.1 hm]; exact H.origA _ hatl
        · exact H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl h))))
        all_goals
          rcases hout₁ (by simp only [Set.mem_union]; tauto) with h' | h'
          · exact H.origE h'
          · exact H.origA _ (hat₁ _ h')
      · rcases EnvAtoms.elim hin with h | h | h | h | h | h
        · rcases TEnv.atoms_update h with h | h
          · exact H.nb a (hbd₂ a ha) (EnvAtoms.intro (Or.inl h))
          · exact (hb₂ a ha).2 (Set.mem_singleton_iff.1 h)
        · rcases LocSet.atoms_union h with h | h
          · exact H.nb a (hbd₂ a ha) (EnvAtoms.intro (Or.inr (Or.inl h)))
          · obtain ⟨m, hm, rfl⟩ := h; rw [Set.mem_singleton_iff.1 hm] at ha; exact (hb₂ _ ha).2 rfl
        · exact H.nb a (hbd₂ a ha) (EnvAtoms.intro (Or.inr (Or.inr (Or.inl h))))
        all_goals
          rcases hout₁ (by simp only [Set.mem_union]; tauto) with h' | h'
          · exact H.nb a (hbd₂ a ha) h'
          · exact (hb₂ a ha).1 h'
      · by_cases hyx : y = x
        · subst hyx
          simp only [ρ₂, Function.update_self] at h ⊢
          exact hx's₁ (hr₂.vars_sub h)
        · simp only [ρ₂, Function.update_of_ne hyx] at hy h
          exact H.ρv y hy (hr₁.vars_sub (hr₂.vars_sub h))
    obtain ⟨f₂, fa₂, fn₂, fi₂, D₂', sh₂⟩ := ih₂ Orig ρ₂ f₁ s₂ e₂' s' Γ₂' h₂ hnr₂ sc₂ hcc.2 H₂
    have hlf : FR.loc f₁ l = FR.loc f l := FR.loc_congr (fa₁ _ hl₁)
    have hSg : FR.locSet f₁ Sg = FR.locSet f Sg :=
      FR.locSet_congr fun a ha => fa₁ a (hnbE a (EnvAtoms.intro (Or.inr (Or.inl ha))))
    have hC : FR.cenv f₁ C = FR.cenv f C :=
      FR.cenv_congr hKC fun a ha => fa₁ a (hnbE a (EnvAtoms.intro (Or.inr (Or.inr (Or.inl ha)))))
    have hρl : ρ.loc l = FR.loc f l := Ren.loc_FR H.reg (H.agree _ hatl)
    have hc₁ : (⟨Γ', FR.locSet f Sg, FR.cenv f C, FR.aenv f A, FR.locSet f N, FR.locSet f U,
        FR.aenv f₁ A', FR.locSet f₁ N', FR.locSet f₁ U', e₁', FR.lty f₁ ⟨τ₁, l⟩⟩ : Judg) =
        ⟨Γ', FR.locSet f Sg, FR.cenv f C, FR.aenv f A, FR.locSet f N, FR.locSet f U,
        FR.aenv f₁ A', FR.locSet f₁ N', FR.locSet f₁ U', e₁', ⟨τ₁, FR.loc f l⟩⟩ := by
      simp only [FR.lty_mk, hlf]
    have hc₂ : (⟨Γ₂', FR.locSet f₁ (Sg ∪ {l}), FR.cenv f₁ C, FR.aenv f₁ A', FR.locSet f₁ N',
        FR.locSet f₁ U', FR.aenv f₂ A'', FR.locSet f₂ N'', FR.locSet f₂ U'', e₂', FR.lty f₂ t₂⟩ : Judg) =
        ⟨Function.update Γ' x' (some ⟨τ₁, FR.loc f l⟩), FR.locSet f Sg ∪ {FR.loc f l}, FR.cenv f C,
          FR.aenv f₁ A', FR.locSet f₁ N', FR.locSet f₁ U', FR.aenv f₂ A'', FR.locSet f₂ N'',
          FR.locSet f₂ U'', e₂', FR.lty f₂ t₂⟩ := by
      simp only [Γ₂', FR.lty_mk, hlf, FR.locSet_union, FR.locSet_singleton, hSg, hC]
    let Dn := HasType.tLet Γ' (FR.locSet f Sg) (FR.cenv f C) (FR.aenv f A) (FR.locSet f N)
      (FR.locSet f U) (FR.aenv f₁ A') (FR.locSet f₁ N') (FR.locSet f₁ U') (FR.aenv f₂ A'')
      (FR.locSet f₂ N'') (FR.locSet f₂ U'') x' τ₁ (FR.loc f l) e₁' e₂' (FR.lty f₂ t₂)
      (HasType.cast hc₁ D₁') (HasType.cast hc₂ D₂')
    refine ⟨f₂, fun a ha => ?_, fun a ha => ?_, fi₂, HasType.cast (by simp [Ren.lty, hρl]) Dn,
      DNode.ShapeKE.cast_right _ (DNode.ShapeKE.of_children rfl rfl rfl fun i h h' => ?_)⟩
    · rw [fa₂ a fun h => ha (hbd₂ a h), fa₁ a fun h => ha (hbd₁ a h)]
    · by_cases e : f₂ a = f₁ a
      · rw [e] at ha ⊢
        obtain ⟨h₃, h₄⟩ := fn₁ a ha
        exact ⟨hr₁.atoms_sub h₃, fun h => h₄ (hr'.atoms_sub h)⟩
      · obtain ⟨h₃, h₄⟩ := fn₂ a e
        exact ⟨hr₁.atoms_sub (hr₂.atoms_sub h₃), h₄⟩
    · match i, h with
      | 0, _ => exact DNode.ShapeKE.cast_right _ sh₁
      | 1, _ => exact DNode.ShapeKE.cast_right _ sh₂
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih Orig ρn f s e' s' Γ' hfr hnr hsc hcc H
    obtain ⟨a', s₁, e₁', hta, h₁, rfl⟩ := freshenE_letloc hfr
    simp only [Expr.regionBinders] at hnr
    rw [← (Supply.takeAtom_eq hta).2.1] at hnr
    obtain ⟨sce, hLb, hLle, hble⟩ := hsc.letloc
    have hL := fresh_env hfresh
    have Hc := FH.letloc_child (C₁ := Function.update C ⟨L, ρ⟩
        (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)))
      (A₁ := A.set ρ.region (.started (famUpdate F ρ.path L))) (N₁ := N ∪ {⟨L, ρ⟩})
      H hsc hta hL (envAtoms_letloc (L := L) (ls := locAtoms
      (LocExpr.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩).locs) CEnv.atoms_update
      (AEnv.atoms_set hF famUpdate_values)
      LocSet.atoms_union_single)
    obtain ⟨f', fa', fn', fi', Dc', shc⟩ := ih Orig _ _ s₁ e₁' s' Γ' h₁ hnr sce hcc Hc
    obtain ⟨hsa, -, -⟩ := Supply.takeAtom_eq hta
    have ha's : a' ∈ s.atoms := by rw [hsa]; exact List.mem_cons_self
    have hLO : L ∈ Orig := H.origA L (by simp [Expr.atoms, Expr.locs, locAtoms])
    have hf'L : f' L = a' := by rw [fa' L hLb]; simp
    have hfc : ∀ b ∈ EnvAtoms Γ Sg C A N U, Function.update f L a' b = f b := fun b hb =>
      Function.update_of_ne (fun e => hL (by rw [← e]; exact hb)) _ _
    have hKC : FR.KeyInj f C := FR.keyInj_orig H.finj fun b hb =>
      H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))
    have hKC' : FR.KeyInj (Function.update f L a') (Function.update C ⟨L, ρ⟩
        (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩))) :=
      FR.keyInj_orig Hc.finj fun b hb => Hc.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))
    have hle : FR.lexpr (Function.update f L a') (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) =
        FR.lexpr f (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) :=
      FR.lexpr_congr fun b hb => Function.update_of_ne (fun e => hLle (by rw [← e]; exact hb)) _ _
    have hceq : FR.cenv (Function.update f L a') (Function.update C ⟨L, ρ⟩
        (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩))) =
        Function.update (FR.cenv f C) ⟨a', ρ⟩
          (some (FR.lexpr f (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩))) := by
      rw [FR.cenv_update hKC', hle, FR.cenv_congr (FR.KeyInj.of_update hKC') fun b hb =>
        hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))]
      simp
    have hFf : (fun π => (F π).map (Function.update f L a')) = fun π => (F π).map f := by
      funext π; cases hπ : F π with
      | none => rfl
      | some b => simp [hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, F, π, hF, hπ⟩)))))]
    have haeq : FR.aenv (Function.update f L a') (A.set ρ.region (.started (famUpdate F ρ.path L))) =
        (FR.aenv f A).set ρ.region (.started (famUpdate (fun π => (F π).map f) ρ.path a')) := by
      rw [FR.aenv_set, FR.famUpdate_map, hFf, FR.aenv_congr fun b hb =>
        hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inl hb)))))]
      simp
    have hNeq : FR.locSet (Function.update f L a') (N ∪ {⟨L, ρ⟩}) = FR.locSet f N ∪ {⟨a', ρ⟩} := by
      rw [FR.locSet_union, FR.locSet_singleton, FR.locSet_congr fun b hb =>
        hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))))]
      simp
    have hSgeq : FR.locSet (Function.update f L a') Sg = FR.locSet f Sg :=
      FR.locSet_congr fun b hb => hfc b (EnvAtoms.intro (Or.inr (Or.inl hb)))
    have hUeq : FR.locSet (Function.update f L a') U = FR.locSet f U :=
      FR.locSet_congr fun b hb => hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))))
    have houtc := D.out_env hcc
    have htc := D.t_env hcc
    have hNo : (⟨a', ρ⟩ : Loc) ∉ FR.locSet f' N'' := by
      rintro ⟨m, hm, e⟩
      have hmO : m.atom ∈ Orig := by
        rcases houtc (Or.inl (Or.inr ⟨m, hm, rfl⟩)) with h | h
        · exact Hc.origE h
        · exact Hc.origA _ h
      exact hN'' (out_bound fi' hf'L hLO hmO e ▸ hm)
    have hres' : (FR.lty f' t).loc ≠ ⟨a', ρ⟩ := by
      intro e
      have htO : t.loc.atom ∈ Orig := by
        rcases htc with h | h
        · exact Hc.origE h
        · exact Hc.origA _ h
      exact hres (out_bound fi' hf'L hLO htO e)
    have hc : (⟨Γ', FR.locSet (Function.update f L a') Sg, FR.cenv (Function.update f L a')
        (Function.update C ⟨L, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩))),
        FR.aenv (Function.update f L a') (A.set ρ.region (.started (famUpdate F ρ.path L))),
        FR.locSet (Function.update f L a') (N ∪ {⟨L, ρ⟩}),
        FR.locSet (Function.update f L a') U, FR.aenv f' A'', FR.locSet f' N'', FR.locSet f' U', e₁',
        FR.lty f' t⟩ : Judg) =
        ⟨Γ', FR.locSet f Sg, Function.update (FR.cenv f C) ⟨a', ρ⟩
          (some (.advField ⟨f L', ρ⟩ K j ⟨τ', ⟨f L₀, ρ.child ⟨K, j⟩⟩⟩)),
          (FR.aenv f A).set ρ.region (.started (famUpdate (fun π => (F π).map f) ρ.path a')),
          FR.locSet f N ∪ {⟨a', ρ⟩}, FR.locSet f U, FR.aenv f' A'', FR.locSet f' N'', FR.locSet f' U', e₁',
          FR.lty f' t⟩ := by
      rw [hSgeq, hceq, haeq, hNeq, hUeq]; rfl
    let Dn := HasType.tAdvField Γ' (FR.locSet f Sg) (FR.cenv f C) (FR.aenv f A) (FR.locSet f N)
      (FR.locSet f U) (FR.aenv f' A'') (FR.locSet f' N'') (FR.locSet f' U') a' (f L') (f L₀) ρ K j τ'
      (fun π => (F π).map f) e₁' (FR.lty f' t) (FR.aobs_map hA) (FR.mem_locSet_of hN)
      (FR.mem_locSet_of hS) (FR.mem_locSet_of hU) hty (FR.fieldChain_map hKC hchain) (H.fresh ha's)
      hNo hres' (FR.aenv_started hF) (HasType.cast hc Dc')
    have hfin : ρn.locExpr (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) =
        .advField ⟨f L', ρ⟩ K j ⟨τ', ⟨f L₀, ρ.child ⟨K, j⟩⟩⟩ := by
      rw [Ren.locExpr_FR H.reg fun b hb => H.agree b (by
        simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
          List.mem_append] at hb ⊢; tauto)]
      rfl
    obtain ⟨fo₁, fo₂⟩ := letloc_out (le := .advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) hta
      (freshenE_rest _ _ _ _ _ h₁) hLb fa' fn' H.sa
    refine ⟨f', fo₁, fo₂, fi', HasType.cast (by simp [hfin, Ren.loc, H.reg]) Dn,
      DNode.ShapeKE.cast_right _ (DNode.ShapeKE.of_children rfl rfl rfl fun i h h' => ?_)⟩
    match i, h with
    | 0, _ => exact DNode.ShapeKE.cast_right _ shc
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih Orig ρn f s e' s' Γ' hfr hnr
      hsc hcc H
    obtain ⟨a', s₁, e₁', hta, h₁, rfl⟩ := freshenE_letloc hfr
    simp only [Expr.regionBinders] at hnr
    rw [← (Supply.takeAtom_eq hta).2.1] at hnr
    obtain ⟨sce, hLb, hLle, hble⟩ := hsc.letloc
    have hL := fresh_env hfresh
    have Hc := FH.letloc_child (C₁ := Function.update C (Loc.root L R) (some (.start R τ)))
      (A₁ := A.start DD Θ R L) (N₁ := N ∪ rootFamily DD Θ L R)
      H hsc hta hL (envAtoms_letloc (L := L) (ls := locAtoms (LocExpr.start R τ).locs) CEnv.atoms_update
        AEnv.atoms_start (fun a ha => by
          rcases LocSet.atoms_union ha with h | h
          · exact Or.inl h
          · obtain ⟨m, hm, rfl⟩ := h; exact Or.inr hm.1))
    obtain ⟨f', fa', fn', fi', Dc', shc⟩ := ih Orig _ _ s₁ e₁' s' Γ' h₁ hnr sce hcc Hc
    obtain ⟨hsa, -, -⟩ := Supply.takeAtom_eq hta
    have ha's : a' ∈ s.atoms := by rw [hsa]; exact List.mem_cons_self
    have hLO : L ∈ Orig := H.origA L (by simp [Expr.atoms, Expr.locs, locAtoms, Loc.root])
    have hf'L : f' L = a' := by rw [fa' L hLb]; simp [Loc.root]
    have hfc : ∀ b ∈ EnvAtoms Γ Sg C A N U, Function.update f L a' b = f b := fun b hb =>
      Function.update_of_ne (fun e => hL (by rw [← e]; exact hb)) _ _
    have hKC' : FR.KeyInj (Function.update f L a') (Function.update C (Loc.root L R) (some (.start R τ))) :=
      FR.keyInj_orig Hc.finj fun b hb => Hc.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))
    have hceq : FR.cenv (Function.update f L a') (Function.update C (Loc.root L R) (some (.start R τ))) =
        Function.update (FR.cenv f C) (Loc.root a' R) (some (.start R τ)) := by
      rw [FR.cenv_update hKC', FR.cenv_congr (FR.KeyInj.of_update hKC') fun b hb =>
        hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))]
      simp [Loc.root]
    have haeq : FR.aenv (Function.update f L a') (A.start DD Θ R L) = (FR.aenv f A).start DD Θ R a' := by
      rw [FR.aenv_start, FR.aenv_congr fun b hb => hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inl hb)))))]
      simp
    have hNeq : FR.locSet (Function.update f L a') (N ∪ rootFamily DD Θ L R) =
        FR.locSet f N ∪ rootFamily DD Θ a' R := by
      rw [FR.locSet_union, FR.locSet_congr fun b hb =>
        hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))),
        rootFamily_fiber, FR.locSet_fiber L (fun q => q.region = R ∧ RegPath DD Θ R q.path)]
      simp [rootFamily]
    have hSgeq : FR.locSet (Function.update f L a') Sg = FR.locSet f Sg :=
      FR.locSet_congr fun b hb => hfc b (EnvAtoms.intro (Or.inr (Or.inl hb)))
    have hUeq : FR.locSet (Function.update f L a') U = FR.locSet f U :=
      FR.locSet_congr fun b hb => hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))))
    have houtc := D.out_env hcc
    have htc := D.t_env hcc
    have hNo : Loc.root a' R ∉ FR.locSet f' N'' := by
      rintro ⟨m, hm, e⟩
      have hmO : m.atom ∈ Orig := by
        rcases houtc (Or.inl (Or.inr ⟨m, hm, rfl⟩)) with h | h
        · exact Hc.origE h
        · exact Hc.origA _ h
      have := out_bound (ρ := ⟨R, []⟩) fi' hf'L hLO hmO e
      rw [this] at hm; exact hN'' hm
    have hres' : (FR.lty f' t).loc ≠ Loc.root a' R := by
      intro e
      have htO : t.loc.atom ∈ Orig := by
        rcases htc with h | h
        · exact Hc.origE h
        · exact Hc.origA _ h
      exact hres (out_bound (ρ := ⟨R, []⟩) fi' hf'L hLO htO e)
    have hc : (⟨Γ', FR.locSet (Function.update f L a') Sg,
        FR.cenv (Function.update f L a') (Function.update C (Loc.root L R) (some (.start R τ))),
        FR.aenv (Function.update f L a') (A.start DD Θ R L),
        FR.locSet (Function.update f L a') (N ∪ rootFamily DD Θ L R),
        FR.locSet (Function.update f L a') U, FR.aenv f' A'', FR.locSet f' N'', FR.locSet f' U', e₁',
        FR.lty f' t⟩ : Judg) =
        ⟨Γ', FR.locSet f Sg, Function.update (FR.cenv f C) (Loc.root a' R) (some (.start R τ)),
          (FR.aenv f A).start DD Θ R a', FR.locSet f N ∪ rootFamily DD Θ a' R, FR.locSet f U,
          FR.aenv f' A'', FR.locSet f' N'', FR.locSet f' U', e₁', FR.lty f' t⟩ := by
      rw [hSgeq, hceq, haeq, hNeq, hUeq]
    let Dn := HasType.tStart Γ' (FR.locSet f Sg) (FR.cenv f C) (FR.aenv f A) (FR.locSet f N)
      (FR.locSet f U) (FR.aenv f' A'') (FR.locSet f' N'') (FR.locSet f' U') a' R τ e₁' (FR.lty f' t)
      (FR.aobs_map hA) hτ (H.fresh ha's) hNo hres' (HasType.cast hc Dc')
    obtain ⟨fo₁, fo₂⟩ := letloc_out (le := .start R τ) hta (freshenE_rest _ _ _ _ _ h₁) hLb fa' fn' H.sa
    refine ⟨f', fo₁, fo₂, fi', HasType.cast (by simp [Ren.loc, Ren.locExpr, LocExpr.mapLocs, H.reg, Loc.root]) Dn,
      DNode.ShapeKE.cast_right _ (DNode.ShapeKE.of_children rfl rfl rfl fun i h h' => ?_)⟩
    match i, h with
    | 0, _ => exact DNode.ShapeKE.cast_right _ shc
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih Orig ρn f s e' s' Γ' hfr hnr hsc hcc H
    obtain ⟨a', s₁, e₁', hta, h₁, rfl⟩ := freshenE_letloc hfr
    simp only [Expr.regionBinders] at hnr
    rw [← (Supply.takeAtom_eq hta).2.1] at hnr
    obtain ⟨sce, hLb, hLle, hble⟩ := hsc.letloc
    have hL := fresh_env hfresh
    have Hc := FH.letloc_child (C₁ := Function.update C ⟨L, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)))
      (A₁ := A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)))
      (N₁ := N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path})
      H hsc hta hL (envAtoms_letloc (L := L) (ls := locAtoms (LocExpr.after ⟨τ', ⟨L', ρ⟩⟩).locs)
        CEnv.atoms_update (AEnv.atoms_set hF famDescUpdate_values) (fun a ha => by
          rcases LocSet.atoms_union ha with h | h
          · exact Or.inl h
          · obtain ⟨m, hm, rfl⟩ := h; exact Or.inr hm.1))
    obtain ⟨f', fa', fn', fi', Dc', shc⟩ := ih Orig _ _ s₁ e₁' s' Γ' h₁ hnr sce hcc Hc
    obtain ⟨hsa, -, -⟩ := Supply.takeAtom_eq hta
    have ha's : a' ∈ s.atoms := by rw [hsa]; exact List.mem_cons_self
    have hLO : L ∈ Orig := H.origA L (by simp [Expr.atoms, Expr.locs, locAtoms])
    have hf'L : f' L = a' := by rw [fa' L hLb]; simp
    have hfc : ∀ b ∈ EnvAtoms Γ Sg C A N U, Function.update f L a' b = f b := fun b hb =>
      Function.update_of_ne (fun e => hL (by rw [← e]; exact hb)) _ _
    have hKC' : FR.KeyInj (Function.update f L a') (Function.update C ⟨L, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩))) :=
      FR.keyInj_orig Hc.finj fun b hb => Hc.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))
    have hL'S : L' ∈ Sg.atoms := ⟨_, hS, rfl⟩
    have hle : FR.lexpr (Function.update f L a') (.after ⟨τ', ⟨L', ρ⟩⟩) = FR.lexpr f (.after ⟨τ', ⟨L', ρ⟩⟩) :=
      FR.lexpr_congr fun b hb => Function.update_of_ne (fun e => hLle (by rw [← e]; exact hb)) _ _
    have hceq : FR.cenv (Function.update f L a') (Function.update C ⟨L, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩))) =
        Function.update (FR.cenv f C) ⟨a', ρ⟩ (some (.after ⟨τ', ⟨f L', ρ⟩⟩)) := by
      rw [FR.cenv_update hKC', hle, FR.cenv_congr (FR.KeyInj.of_update hKC') fun b hb =>
        hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))]
      simp
    have haeq : FR.aenv (Function.update f L a') (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))) =
        (FR.aenv f A).set ρ.region (.started (famDescUpdate DD Θ (fun π => (F π).map f) ρ.region ρ.path a')) := by
      rw [FR.aenv_set, FR.famDescUpdate_map, famMap_congr hF fun b hb =>
        hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inl hb))))), FR.aenv_congr fun b hb =>
        hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inl hb)))))]
      simp
    have hNeq : FR.locSet (Function.update f L a')
        (N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) =
        FR.locSet f N ∪ {l | l.atom = a' ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path} := by
      rw [FR.locSet_union, FR.locSet_congr fun b hb =>
        hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))),
        FR.locSet_fiber L (fun q => q.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path q.path)]
      simp
    have hSgeq : FR.locSet (Function.update f L a') Sg = FR.locSet f Sg :=
      FR.locSet_congr fun b hb => hfc b (EnvAtoms.intro (Or.inr (Or.inl hb)))
    have hUeq : FR.locSet (Function.update f L a') U = FR.locSet f U :=
      FR.locSet_congr fun b hb => hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))))
    have houtc := D.out_env hcc
    have htc := D.t_env hcc
    have hNo : (⟨a', ρ⟩ : Loc) ∉ FR.locSet f' N'' := by
      rintro ⟨m, hm, e⟩
      have hmO : m.atom ∈ Orig := by
        rcases houtc (Or.inl (Or.inr ⟨m, hm, rfl⟩)) with h | h
        · exact Hc.origE h
        · exact Hc.origA _ h
      exact hN'' (out_bound fi' hf'L hLO hmO e ▸ hm)
    have hres' : (FR.lty f' t).loc ≠ ⟨a', ρ⟩ := by
      intro e
      have htO : t.loc.atom ∈ Orig := by
        rcases htc with h | h
        · exact Hc.origE h
        · exact Hc.origA _ h
      exact hres (out_bound fi' hf'L hLO htO e)
    have hNorig : ∀ m ∈ N, m.atom ∈ Orig := fun m hm =>
      H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm, rfl⟩))))))
    have hL'O : L' ∈ Orig := H.origE (EnvAtoms.intro (Or.inr (Or.inl hL'S)))
    have hc : (⟨Γ', FR.locSet (Function.update f L a') Sg,
        FR.cenv (Function.update f L a') (Function.update C ⟨L, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩))),
        FR.aenv (Function.update f L a') (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))),
        FR.locSet (Function.update f L a')
          (N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}),
        FR.locSet (Function.update f L a') U, FR.aenv f' A'', FR.locSet f' N'', FR.locSet f' U', e₁',
        FR.lty f' t⟩ : Judg) =
        ⟨Γ', FR.locSet f Sg, Function.update (FR.cenv f C) ⟨a', ρ⟩ (some (.after ⟨τ', ⟨f L', ρ⟩⟩)),
          (FR.aenv f A).set ρ.region (.started (famDescUpdate DD Θ (fun π => (F π).map f) ρ.region ρ.path a')),
          FR.locSet f N ∪ {l | l.atom = a' ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path},
          FR.locSet f U, FR.aenv f' A'', FR.locSet f' N'', FR.locSet f' U', e₁', FR.lty f' t⟩ := by
      rw [hSgeq, hceq, haeq, hNeq, hUeq]
    let Dn := HasType.tAfter Γ' (FR.locSet f Sg) (FR.cenv f C) (FR.aenv f A) (FR.locSet f N)
      (FR.locSet f U) (FR.aenv f' A'') (FR.locSet f' N'') (FR.locSet f' U') a' (f L') ρ τR τ'
      (fun π => (F π).map f) e₁' (FR.lty f' t) (FR.aobs_map hA) (FR.mem_locSet_of hS) hR hτ'
      (FR.mem_locSet_of hU)
      (fun h => hN ((FR.mem_locSet_iff H.finj hNorig (l := ⟨L', ρ⟩) hL'O).1 h))
      (fun hp => by obtain ⟨Lx, hx⟩ := hnonroot hp; exact ⟨f Lx, FR.mem_locSet_of hx⟩)
      (by rintro πc hp hne _ ⟨m, hm, rfl⟩; exact hbelow πc hp hne m hm)
      (H.fresh ha's) hNo hres' (FR.aenv_started hF) (HasType.cast hc Dc')
    have hfin : ρn.locExpr (.after ⟨τ', ⟨L', ρ⟩⟩) = .after ⟨τ', ⟨f L', ρ⟩⟩ := by
      rw [Ren.locExpr_FR H.reg fun b hb => H.agree b (by
        simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
          List.mem_append] at hb ⊢; tauto)]
      rfl
    obtain ⟨fo₁, fo₂⟩ := letloc_out (le := .after ⟨τ', ⟨L', ρ⟩⟩) hta (freshenE_rest _ _ _ _ _ h₁) hLb fa' fn' H.sa
    refine ⟨f', fo₁, fo₂, fi', HasType.cast (by simp [hfin, Ren.loc, H.reg]) Dn,
      DNode.ShapeKE.cast_right _ (DNode.ShapeKE.of_children rfl rfl rfl fun i h h' => ?_)⟩
    match i, h with
    | 0, _ => exact DNode.ShapeKE.cast_right _ shc
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih Orig ρn f s e' s' Γ' hfr hnr hsc hcc H
    obtain ⟨a', s₁, e₁', hta, h₁, rfl⟩ := freshenE_letloc hfr
    simp only [Expr.regionBinders] at hnr
    rw [← (Supply.takeAtom_eq hta).2.1] at hnr
    obtain ⟨sce, hLb, hLle, hble⟩ := hsc.letloc
    have hL := fresh_env hfresh
    have Hc := FH.letloc_child (C₁ := Function.update C ⟨L, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)))
      (A₁ := A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)))
      (N₁ := (N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
          {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'})
      H hsc hta hL (envAtoms_letloc (L := L) (ls := locAtoms (LocExpr.advTags ⟨L', ρ⟩ K).locs)
        CEnv.atoms_update (AEnv.atoms_set hF famDescUpdate_values)
        (LocSet.atoms_diff_union fun l hl => hl.1))
    obtain ⟨f', fa', fn', fi', Dc', shc⟩ := ih Orig _ _ s₁ e₁' s' Γ' h₁ hnr sce hcc Hc
    obtain ⟨hsa, -, -⟩ := Supply.takeAtom_eq hta
    have ha's : a' ∈ s.atoms := by rw [hsa]; exact List.mem_cons_self
    have hLO : L ∈ Orig := H.origA L (by simp [Expr.atoms, Expr.locs, locAtoms])
    have hf'L : f' L = a' := by rw [fa' L hLb]; simp
    have hfc : ∀ b ∈ EnvAtoms Γ Sg C A N U, Function.update f L a' b = f b := fun b hb =>
      Function.update_of_ne (fun e => hL (by rw [← e]; exact hb)) _ _
    have hKC : FR.KeyInj f C := FR.keyInj_orig H.finj fun b hb =>
      H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))
    have hKC' : FR.KeyInj (Function.update f L a') (Function.update C ⟨L, ρ⟩ (some (.advTags ⟨L', ρ⟩ K))) :=
      FR.keyInj_orig Hc.finj fun b hb => Hc.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))
    have hL'E : L' ∈ EnvAtoms Γ Sg C A N U :=
      EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hN, rfl⟩)))))
    have hL₀E : L₀ ∈ EnvAtoms Γ Sg C A N U := by
      rcases chainRoot_atom hroot with h | h
      · simp only at h; rw [h]; exact hL'E
      · exact EnvAtoms.intro (Or.inr (Or.inr (Or.inl h)))
    have hle : FR.lexpr (Function.update f L a') (.advTags ⟨L', ρ⟩ K) = FR.lexpr f (.advTags ⟨L', ρ⟩ K) :=
      FR.lexpr_congr fun b hb => Function.update_of_ne (fun e => hLle (by rw [← e]; exact hb)) _ _
    have hceq : FR.cenv (Function.update f L a') (Function.update C ⟨L, ρ⟩ (some (.advTags ⟨L', ρ⟩ K))) =
        Function.update (FR.cenv f C) ⟨a', ρ⟩ (some (.advTags ⟨f L', ρ⟩ K)) := by
      rw [FR.cenv_update hKC', hle, FR.cenv_congr (FR.KeyInj.of_update hKC') fun b hb =>
        hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))]
      simp
    have haeq : FR.aenv (Function.update f L a') (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))) =
        (FR.aenv f A).set ρ.region (.started (famDescUpdate DD Θ (fun π => (F π).map f) ρ.region ρ.path a')) := by
      rw [FR.aenv_set, FR.famDescUpdate_map, famMap_congr hF fun b hb =>
        hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inl hb))))), FR.aenv_congr fun b hb =>
        hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inl hb)))))]
      simp
    have hNorig : ∀ m ∈ N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path},
        m.atom ∈ Orig := by
      rintro m (hm | ⟨hm, -⟩)
      · exact H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm, rfl⟩))))))
      · rw [hm]; exact hLO
    have hNeq : FR.locSet (Function.update f L a')
        ((N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
          {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}) =
        (FR.locSet f N ∪ {l | l.atom = a' ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
          {l | l.atom = f L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'} := by
      rw [FR.locSet_diff Hc.finj hNorig (fun m hm => by rw [hm.1]; exact H.origE hL₀E), FR.locSet_union,
        FR.locSet_congr fun b hb => hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))),
        FR.locSet_fiber L (fun q => q.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path q.path),
        FR.locSet_fiber L₀ (fun q => q.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ q.path = ρ.path ++ κ :: π'), hfc L₀ hL₀E]
      simp
    have hSgeq : FR.locSet (Function.update f L a') Sg = FR.locSet f Sg :=
      FR.locSet_congr fun b hb => hfc b (EnvAtoms.intro (Or.inr (Or.inl hb)))
    have hUeq : FR.locSet (Function.update f L a') U = FR.locSet f U :=
      FR.locSet_congr fun b hb => hfc b (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))))
    have houtc := D.out_env hcc
    have htc := D.t_env hcc
    have hNo : (⟨a', ρ⟩ : Loc) ∉ FR.locSet f' N'' := by
      rintro ⟨m, hm, e⟩
      have hmO : m.atom ∈ Orig := by
        rcases houtc (Or.inl (Or.inr ⟨m, hm, rfl⟩)) with h | h
        · exact Hc.origE h
        · exact Hc.origA _ h
      exact hN'' (out_bound fi' hf'L hLO hmO e ▸ hm)
    have hres' : (FR.lty f' t).loc ≠ ⟨a', ρ⟩ := by
      intro e
      have htO : t.loc.atom ∈ Orig := by
        rcases htc with h | h
        · exact Hc.origE h
        · exact Hc.origA _ h
      exact hres (out_bound fi' hf'L hLO htO e)
    have hroot' : ChainRoot (FR.cenv f C) ⟨f L', ρ⟩ ⟨f L₀, ρ⟩ :=
      FR.chainRoot_map hKC hroot fun k hk e => FR.loc_inj H.finj (by
        obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 hk
        exact H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl ⟨k, le, hle, Or.inl rfl⟩))))) (H.origE hL₀E) e
    have hc : (⟨Γ', FR.locSet (Function.update f L a') Sg,
        FR.cenv (Function.update f L a') (Function.update C ⟨L, ρ⟩ (some (.advTags ⟨L', ρ⟩ K))),
        FR.aenv (Function.update f L a') (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))),
        FR.locSet (Function.update f L a')
          ((N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
            {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
              PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}),
        FR.locSet (Function.update f L a') U, FR.aenv f' A'', FR.locSet f' N'', FR.locSet f' U', e₁',
        FR.lty f' t⟩ : Judg) =
        ⟨Γ', FR.locSet f Sg, Function.update (FR.cenv f C) ⟨a', ρ⟩ (some (.advTags ⟨f L', ρ⟩ K)),
          (FR.aenv f A).set ρ.region (.started (famDescUpdate DD Θ (fun π => (F π).map f) ρ.region ρ.path a')),
          (FR.locSet f N ∪ {l | l.atom = a' ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
            {l | l.atom = f L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
              PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'},
          FR.locSet f U, FR.aenv f' A'', FR.locSet f' N'', FR.locSet f' U', e₁', FR.lty f' t⟩ := by
      rw [hSgeq, hceq, haeq, hNeq, hUeq]
    let Dn := HasType.tAdvTags Γ' (FR.locSet f Sg) (FR.cenv f C) (FR.aenv f A) (FR.locSet f N)
      (FR.locSet f U) (FR.aenv f' A'') (FR.locSet f' N'') (FR.locSet f' U') a' (f L') (f L₀) ρ K τR τp τs
      (fun π => (F π).map f) e₁' (FR.lty f' t) (FR.aobs_map hA) (FR.mem_locSet_of hN) hR hτp hK hself
      hroot' (FR.fieldChain_map hKC hchain)
      (by
        rintro κ π' hp Lx ⟨m, hm, e⟩
        obtain ⟨b, q⟩ := m
        simp only [FR.loc, Loc.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨h₁, h₂⟩ := hothers κ π' hp b hm
        exact ⟨by rw [h₁], h₂⟩)
      (H.fresh ha's) hNo hres' (FR.aenv_started hF) (HasType.cast hc Dc')
    have hfin : ρn.locExpr (.advTags ⟨L', ρ⟩ K) = .advTags ⟨f L', ρ⟩ K := by
      rw [Ren.locExpr_FR H.reg fun b hb => H.agree b (by
        simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
          List.mem_append] at hb ⊢; tauto)]
      rfl
    obtain ⟨fo₁, fo₂⟩ := letloc_out (le := .advTags ⟨L', ρ⟩ K) hta (freshenE_rest _ _ _ _ _ h₁) hLb fa' fn' H.sa
    refine ⟨f', fo₁, fo₂, fi', HasType.cast (by simp [hfin, Ren.loc, H.reg]) Dn,
      DNode.ShapeKE.cast_right _ (DNode.ShapeKE.of_children rfl rfl rfl fun i h h' => ?_)⟩
    match i, h with
    | 0, _ => exact DNode.ShapeKE.cast_right _ shc
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself Orig ρn f s e' s' Γ' hfr hnr hsc hcc H
    obtain ⟨rfl, hs⟩ := freshenE_datacon hfr
    have hs' := hs.symm; subst hs'
    have hmf := numFactored_le τs τ
    have hmem : ∀ n, n < vs.length → vs.getD n (.var ⟨0⟩) ∈ vs := fun n hn' => getD_mem hn' _
    have hsubv : ∀ n, n < vs.length → FH Orig ρn f s Γ' Γ Sg C A N U (Expr.val (vs.getD n (.var ⟨0⟩))).atoms
        (Expr.val (vs.getD n (.var ⟨0⟩))).boundAtoms (Expr.val (vs.getD n (.var ⟨0⟩))).freeVars
        (Expr.val (vs.getD n (.var ⟨0⟩))).allVars := fun n hn' =>
      H.sub (.refl _)
        (fun a ha => by
          simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.mem_cons, List.mem_map,
            List.mem_flatMap] at ha ⊢
          obtain ⟨l, hl, rfl⟩ := ha; exact Or.inr ⟨l, ⟨_, hmem n hn', hl⟩, rfl⟩)
        (fun a ha => by simp [Expr.boundAtoms, Expr.atomBinders] at ha)
        (fun x hx => by
          simp only [Expr.freeVars, List.mem_flatMap] at hx ⊢; exact ⟨_, hmem n hn', hx⟩)
        (fun x hx => by
          simp only [Expr.allVars, List.mem_flatMap] at hx ⊢; exact ⟨_, hmem n hn', hx⟩)
    have hfe := fun j : Fin (numFactored τs τ) => (ihfac j Orig ρn f s _ s Γ' rfl List.nil_prefix (scopeA_val _) (hcc.1 j)
      (hsubv j (by omega))).nil
    have hse := fun t : Fin (τs.length - numFactored τs τ) => (ihself t Orig ρn f s _ s Γ' rfl List.nil_prefix
      (scopeA_val _) (hcc.2 t) (hsubv _ (by omega))).nil
    have hLat : L ∈ (Expr.datacon K ⟨L, ρ⟩ vs).atoms := by simp [Expr.atoms, Expr.locs, locAtoms]
    have hLO : L ∈ Orig := H.origA _ hLat
    have hρl : ρn.loc ⟨L, ρ⟩ = ⟨f L, ρ⟩ := Ren.loc_FR H.reg (H.agree _ hLat)
    have hKC : FR.KeyInj f C := FR.keyInj_orig H.finj fun b hb =>
      H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))
    have hNO : ∀ m ∈ N, m.atom ∈ Orig := fun m hm =>
      H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm, rfl⟩))))))
    have hUO : ∀ m ∈ U, m.atom ∈ Orig := fun m hm =>
      H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, hm, rfl⟩))))))
    have hKO : ∀ k, (C k).isSome → k.atom ∈ Orig := fun k hk => by
      obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 hk
      exact H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl ⟨k, le, hle, Or.inl rfl⟩))))
    have hNeq : FR.locSet f (((N \ ({⟨L, ρ⟩} : LocSet)) \
            {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩}) \
          {l | l.atom = L ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}) =
        ((FR.locSet f N \ ({⟨f L, ρ⟩} : LocSet)) \
            {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨f (ls j), ρ⟩}) \
          {l | l.atom = f L ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'} := by
      rw [FR.locSet_diff H.finj (fun m hm => hNO m hm.1.1) (fun m hm => by rw [hm.1]; exact hLO),
        FR.locSet_diff H.finj (Y := N \ ({⟨L, ρ⟩} : LocSet))
          (Z := {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩}) (fun m hm => hNO m hm.1)
          (fun m hm => by obtain ⟨j, h₁, h₂, e⟩ := hm; rw [e]; exact hNO _ (hNchain j h₁ h₂)),
        FR.locSet_diff H.finj hNO (fun m hm => by rw [Set.mem_singleton_iff.1 hm]; exact hLO),
        FR.locSet_singleton,
        FR.locSet_fiber L (fun q => q.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ q.path = ρ.path ++ κ :: π')]
      congr 2
      ext m; constructor
      · rintro ⟨_, ⟨j, h₁, h₂, rfl⟩, rfl⟩; exact ⟨j, h₁, h₂, rfl⟩
      · rintro ⟨j, h₁, h₂, rfl⟩; exact ⟨_, ⟨j, h₁, h₂, rfl⟩, rfl⟩
    have hUeq : FR.locSet f (((U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩}) ∪ ({⟨L, ρ⟩} : LocSet)) =
        ((FR.locSet f U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨f L, ρ.child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨f (ls' t), ρ⟩}) ∪ ({⟨f L, ρ⟩} : LocSet) := by
      rw [FR.locSet_union, FR.locSet_singleton,
        FR.locSet_diff H.finj (Y := U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩})
          (Z := {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩}) (fun m hm => hUO m hm.1)
          (fun m hm => by obtain ⟨t, h₁, e⟩ := hm; rw [e]; exact hUO _ (hUself t h₁)),
        FR.locSet_diff H.finj (Y := U) (Z := {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩})
          hUO (fun m hm => by obtain ⟨j, -, -, e⟩ := hm; rw [e]; exact hLO)]
      congr 3
      · ext m; constructor
        · rintro ⟨_, ⟨j, h₁, h₂, rfl⟩, rfl⟩; exact ⟨j, h₁, h₂, rfl⟩
        · rintro ⟨j, h₁, h₂, rfl⟩; exact ⟨_, ⟨j, h₁, h₂, rfl⟩, rfl⟩
      · ext m; constructor
        · rintro ⟨_, ⟨t, h₁, rfl⟩, rfl⟩; exact ⟨t, h₁, rfl⟩
        · rintro ⟨t, h₁, rfl⟩; exact ⟨_, ⟨t, h₁, rfl⟩, rfl⟩
    have hAeq : FR.aenv f (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))) =
        (FR.aenv f A).set ρ.region (.started (famDescUpdate DD Θ (fun π => (F π).map f) ρ.region ρ.path (f L))) := by
      rw [FR.aenv_set, FR.famDescUpdate_map]
    have hget : ∀ n, n < vs.length → (vs.map ρn.val).getD n (.var ⟨0⟩) = ρn.val (vs.getD n (.var ⟨0⟩)) :=
      fun n hn' => getD_map_lt _ hn' _ _
    let Dn := HasType.tData Γ' (FR.locSet f Sg) (FR.cenv f C) (FR.aenv f A) (FR.locSet f N) (FR.locSet f U)
      K (f L) ρ (vs.map ρn.val) τ τR τs (fun j => f (ls j)) (fun t => f (ls' t)) (fun π => (F π).map f)
      hK hR hτ (by simpa using hn) (by simp [hl₀])
      (fun j h₁ h₂ τj hτj => by simpa using FR.cenv_apply hKC (hfac j h₁ h₂ τj hτj))
      (fun h => by simpa using FR.cenv_apply hKC (htags h))
      (fun k h₁ h₂ => by simpa [FR.lty] using FR.cenv_apply hKC (hafter k h₁ h₂))
      (FR.mem_locSet_of hN)
      (fun h => hlink ((FR.inFieldLinks_iff hKC (l := ⟨L, ρ⟩) fun k hk e =>
        FR.loc_inj H.finj (hKO k hk) hLO e).1 h))
      (fun j h₁ h₂ => FR.mem_locSet_of (hNchain j h₁ h₂))
      (by
        rintro π' hp hne Lx ⟨⟨b, q⟩, hm, e⟩
        simp only [FR.loc, Loc.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨h₁, h₂⟩ := hbelow π' hp hne b hm
        exact ⟨by rw [h₁], h₂⟩)
      ⟨fun h => FR.aobs_map (hAentry.1 h), fun h => ⟨FR.aobs_map (hAentry.2 h).1, FR.mem_locSet_of (hAentry.2 h).2⟩⟩
      (fun j h₁ h₂ => FR.mem_locSet_of (hUfac j h₁ h₂)) (fun t ht => FR.mem_locSet_of (hUself t ht))
      (FR.aenv_started hF)
      (fun j => HasType.cast (by rw [hget j (by omega)]; rfl) (Classical.choose (hfe j)))
      (fun t => HasType.cast (by rw [hget _ (by omega)]; rfl) (Classical.choose (hse t)))
    refine ⟨f, fun _ _ => rfl, fun a h => absurd rfl h, H.finj,
      HasType.cast (by rw [hAeq, hNeq, hUeq, hρl]; rfl) Dn, DNode.ShapeKE.cast_right _ ?_⟩
    refine DNode.ShapeKE.of_children rfl rfl (by simp [Dn, DNode.children]) ?_
    exact DNode.ShapeKE.ofFn_append (fun j => DNode.ShapeKE.cast_right _ (Classical.choose_spec (hfe j)))
      (fun t => DNode.ShapeKE.cast_right _ (Classical.choose_spec (hse t)))
  case tApp =>
    intro Θ Γ Sg C A N U fn ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs Orig ρn f s e' s' Γ' hfr hnr hsc hcc H
    obtain ⟨rfl, hs⟩ := freshenE_app hfr
    have hs' := hs.symm; subst hs'
    have hlen : (vs.map ρn.val).length = vs.length := List.length_map _
    have hsubv : ∀ i : Fin vs.length, FH Orig ρn f s Γ' Γ Sg C A N U (Expr.val vs[i]).atoms
        (Expr.val vs[i]).boundAtoms (Expr.val vs[i]).freeVars (Expr.val vs[i]).allVars := fun i =>
      H.sub (.refl _)
        (fun a ha => by
          simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.mem_append, List.mem_map,
            List.mem_flatMap] at ha ⊢
          obtain ⟨l, hl, rfl⟩ := ha; exact Or.inr ⟨l, ⟨_, List.getElem_mem i.2, hl⟩, rfl⟩)
        (fun a ha => by simp [Expr.boundAtoms, Expr.atomBinders] at ha)
        (fun x hx => by
          simp only [Expr.freeVars, List.mem_flatMap] at hx ⊢; exact ⟨_, List.getElem_mem i.2, hx⟩)
        (fun x hx => by
          simp only [Expr.allVars, List.mem_cons, List.mem_flatMap] at hx ⊢
          exact Or.inr ⟨_, List.getElem_mem i.2, hx⟩)
    have hae := fun i : Fin vs.length => (ihargs i Orig ρn f s _ s Γ' rfl List.nil_prefix (scopeA_val _) (hcc i)
      (hsubv i)).nil
    have hloutm : lout ∈ locs := List.mem_of_getElem? hout
    have hlocsat : ∀ l ∈ locs, l.atom ∈ (Expr.app fn locs vs).atoms := fun l hl => by
      simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.mem_append, List.mem_map]
      exact Or.inl ⟨l, hl, rfl⟩
    have hloutO : lout.atom ∈ Orig := H.origA _ (hlocsat lout hloutm)
    have hlocs' : locs.map ρn.loc = locs.map (FR.loc f) :=
      List.map_congr_left fun l hl => Ren.loc_FR H.reg (H.agree _ (hlocsat l hl))
    have hKC : FR.KeyInj f C := FR.keyInj_orig H.finj fun b hb =>
      H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))
    have hKO : ∀ k, (C k).isSome → k.atom ∈ Orig := fun k hk => by
      obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 hk
      exact H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl ⟨k, le, hle, Or.inl rfl⟩))))
    have hPO : ∀ k le p, C k = some le → le.pred = some p → p.atom ∈ Orig := fun k le p hle hp =>
      H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl ⟨k, le, hle, Or.inr
        (List.mem_map_of_mem (SubstOne.pred_mem_locs hp))⟩))))
    have hNO : ∀ m ∈ N, m.atom ∈ Orig := fun m hm =>
      H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm, rfl⟩))))))
    have hNeq : FR.locSet f (N \ {l | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧
        l.pos = lout.pos.extend π''}) =
        FR.locSet f N \ {l | l.atom = (FR.loc f lout).atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧
          l.pos = (FR.loc f lout).pos.extend π''} := by
      rw [FR.locSet_diff H.finj hNO (fun m hm => by rw [hm.1]; exact hloutO),
        FR.locSet_fiber lout.atom (fun q => ∃ π'', PathOf DD ts.res.ty π'' ∧ q = lout.pos.extend π'')]
      rfl
    have hUeq : FR.locSet f (U ∪ {lout}) = FR.locSet f U ∪ {FR.loc f lout} := by
      rw [FR.locSet_union, FR.locSet_singleton]
    let Dn := HasType.tApp Γ' (FR.locSet f Sg) (FR.cenv f C) (FR.aenv f A) (FR.locSet f N)
      (FR.locSet f U) fn ts xs body (locs.map (FR.loc f)) (vs.map ρn.val) (FR.loc f lout) τro hfun
      (by rw [hlen]; exact hshape) (by simpa using hlocs)
      (fun i κ hi hκ hi' hκ' hq => by
        simp only [List.getElem_map, FR.loc_pos]
        exact hcons i κ hi hκ (by simpa using hi') (by simpa using hκ') hq)
      (by simp [List.getElem?_map, hout]) hR hτ (FR.mem_locSet_of hN)
      (fun h => hlink ((FR.inFieldLinks_iff hKC fun k hk e =>
        FR.loc_inj H.finj (hKO k hk) hloutO e).1 h))
      (FR.aobs_map hA)
      (fun πc hp hne h => hlinks πc hp hne ((FR.inFieldLinks_iff hKC (l := ⟨lout.atom, lout.pos.extend πc⟩)
        fun k hk e => FR.loc_inj H.finj (hKO k hk) hloutO e).1 h))
      (fun πc hp hne h => hsrcs πc hp hne ((FR.inSources_iff hKC (l := ⟨lout.atom, lout.pos.extend πc⟩)
        fun k le p hle hp' e => FR.loc_inj H.finj (hPO k le p hle hp') hloutO e).1 h))
      (by
        rintro π'' hp hne _ ⟨m, hm, rfl⟩ hpos
        rw [hothers π'' hp hne m hm hpos]; rfl)
      (fun i => HasType.cast (by simp [List.getElem_map, AtomRen.list_getD_map, FR.lty])
        (Classical.choose (hae ⟨i.1, hlen ▸ i.2⟩)))
    refine ⟨f, fun _ _ => rfl, fun a h => absurd rfl h, H.finj,
      HasType.cast (by rw [hNeq, hUeq, hlocs']; rfl) Dn, DNode.ShapeKE.cast_right _ ?_⟩
    refine DNode.ShapeKE.of_children rfl rfl (by simp [Dn, DNode.children]) fun i h h' => ?_
    simp only [Dn, DNode.children, List.getElem_ofFn]
    exact DNode.ShapeKE.cast_right _ (Classical.choose_spec (hae ⟨i, by simpa [DNode.children] using h⟩))
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih Orig ρn f s p' s'
      Γ' hfr hnr hsc hcc H
    obtain ⟨names, s₁, e', htb, h₁, rfl⟩ := freshenPat_mk hfr
    obtain ⟨hl, hsv, hsa, -⟩ := Supply.takeBinders_eq htb
    simp only [Pat.regionBinders] at hnr
    rw [← (Supply.takeBinders_eq htb).2.2.2] at hnr
    obtain ⟨sce, -, hbe, heb⟩ := hsc.mk
    have hr₁ : s₁.Rest s := .of_takeBinders htb
    have hsaN := H.sa; rw [hsa] at hsaN
    have hsvN := H.sv; rw [hsv] at hsvN
    have hnda := (List.nodup_append.1 hsaN).1
    have hndv := (List.nodup_append.1 hsvN).1
    have hdisa := (List.nodup_append.1 hsaN).2.2
    have hdisv := (List.nodup_append.1 hsvN).2.2
    have hnameS : ∀ i (hi : i < names.length), (names[i]).2 ∈ s.atoms := fun i hi => by
      rw [hsa]; exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi))
    have hnameS₁ : ∀ i (hi : i < names.length), (names[i]).2 ∉ s₁.atoms := fun i hi h =>
      hdisa _ (List.mem_map_of_mem (List.getElem_mem hi)) _ h rfl
    have hnameV₁ : ∀ i (hi : i < names.length), (names[i]).1 ∉ s₁.vars := fun i hi h =>
      hdisv _ (List.mem_map_of_mem (List.getElem_mem hi)) _ h rfl
    have hpatat : ∀ a, a ∈ (Pat.mk K bs e).atoms ↔ a ∈ bs.map (·.2.loc.atom) ∨ a ∈ e.atoms := by
      intro a; simp [Pat.atoms, Pat.locs, locAtoms, Expr.atoms]
    have hbO : ∀ b ∈ bs, b.2.loc.atom ∈ Orig := fun b hb =>
      H.origA _ ((hpatat _).2 (Or.inl (List.mem_map_of_mem hb)))
    have hbE : ∀ b ∈ bs, b.2.loc.atom ∉ EnvAtoms Γ Sg C A N U := fun b hb => fresh_env (hfresh b hb)
    have hfb : ∀ a ∈ EnvAtoms Γ Sg C A N U, clauseMap f bs names a = f a := fun a ha =>
      clauseMap_other fun b hb e => hbE b hb (e ▸ ha)
    have hbs'len := clauseBinders_length (ρ := ρn) hl
    have hbs'fst := clauseBinders_fst (ρ := ρn) hl
    have hbs'at := clauseBinders_atoms (ρ := ρn) hl
    have hbget : ∀ i (hi : i < bs.length), TEnv.extend Γ' (ρn.clauseBinders bs names) (names[i]'(by omega)).1 =
        some (FR.lty (clauseMap f bs names) bs[i].2) := by
      intro i hi
      have := TEnv.extend_get Γ' (ρn.clauseBinders bs names) (by rw [hbs'fst]; exact hndv) i (by omega)
      rw [clauseBinders_get hl] at this
      rw [this]
      simp [FR.lty, FR.loc, clauseMap_bind hl hLd i hi, Ren.loc, H.reg]
    have Hc : FH Orig (ρn.clause bs names) (clauseMap f bs names) s₁ (TEnv.extend Γ' (ρn.clauseBinders bs names))
        (TEnv.extend Γ bs) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) C A N U e.atoms e.boundAtoms e.freeVars
        e.allVars := by
      refine
        { reg := H.reg
          agree := fun a ha => ?_
          ctx := ⟨fun z hz t' ht => ?_, fun y t' hy => ?_⟩
          locs := fun z t' ht => ?_
          origE := fun a ha => ?_
          origA := fun a ha => H.origA a ((hpatat a).2 (Or.inr ha))
          nb := fun a ha hin => ?_
          sa := hr₁.atoms_nodup H.sa
          sv := hr₁.vars_nodup H.sv
          saO := fun a ha => H.saO a (hr₁.atoms_sub ha)
          svE := fun x hx h => H.svE x (hr₁.vars_sub hx) (by
            simp only [Pat.allVars, List.mem_append]; exact Or.inr h)
          finj := fun a₁ h₁ a₂ h₂ e => ?_
          fs := fun a ha h => ?_
          fO := fun a ha h => ?_
          ρv := fun x hx h => ?_ }
      · -- agreement
        simp only [Ren.clause, clauseMap]
        cases hfd : (bs.zip names).find? (·.1.2.loc.atom = a) with
        | some p => rfl
        | none => exact H.agree a ((hpatat a).2 (Or.inr ha))
      · -- forward
        by_cases hzb : z ∈ bs.map (·.1)
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzb
          have hi' : i < bs.length := by simpa using hi
          simp only [List.getElem_map] at ht ⊢
          rw [TEnv.extend_get Γ bs hxd i hi'] at ht
          cases ht
          rw [clause_var_bind hl hxd i hi']
          exact hbget i hi'
        · rw [TEnv.extend_not_mem Γ bs z hzb] at ht
          have hz' : z ∈ (Pat.mk K bs e).freeVars := by
            simp only [Pat.freeVars, List.mem_filter]; exact ⟨hz, by simpa using hzb⟩
          have hΓz := H.ctx.1 z hz' t' ht
          rw [clause_var_other fun b hb e => hzb (List.mem_map.2 ⟨b, hb, e⟩)]
          have hnot : ρn.var z ∉ (ρn.clauseBinders bs names).map (·.1) := by
            rw [hbs'fst]
            intro h
            have hs : ρn.var z ∈ s.vars := by rw [hsv]; exact List.mem_append_left _ h
            by_cases hv : ρn.var z = z
            · rw [hv] at hs
              exact H.svE z hs (by simp only [Pat.allVars, List.mem_append]
                                   exact Or.inr (Expr.freeVars_sub_allVars hz))
            · exact H.ρv z hv hs
          rw [TEnv.extend_not_mem _ _ _ hnot, hΓz]
          have ht' : t'.loc.atom ∈ EnvAtoms Γ Sg C A N U :=
            EnvAtoms.intro (Or.inr (Or.inl ⟨t'.loc, H.locs z t' ht, rfl⟩))
          simp [FR.lty, FR.loc, hfb _ ht']
      · -- backward
        rcases TEnv.extend_some Γ' _ y t' hy with h | ⟨b', hb', rfl⟩
        · obtain ⟨t, htS, rfl⟩ := H.ctx.2 y t' h
          have ht' : t.loc.atom ∈ EnvAtoms Γ Sg C A N U := EnvAtoms.intro (Or.inr (Or.inl ⟨t.loc, htS, rfl⟩))
          exact ⟨t, Or.inl htS, by simp [FR.lty, FR.loc, hfb _ ht']⟩
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb'
          have hi' : i < bs.length := by omega
          refine ⟨bs[i].2, Or.inr ⟨bs[i], List.getElem_mem hi', rfl⟩, ?_⟩
          rw [clauseBinders_get hl]
          simp [FR.lty, FR.loc, clauseMap_bind hl hLd i hi', Ren.loc, H.reg]
      · rcases TEnv.extend_some Γ bs z t' ht with h | ⟨b, hb, rfl⟩
        · exact Or.inl (H.locs z t' h)
        · exact Or.inr ⟨b, hb, rfl⟩
      · rcases EnvAtoms.elim ha with h | h | h | h | h | h
        · rcases TEnv.atoms_extend h with h | ⟨b, hb, rfl⟩
          · exact H.origE (EnvAtoms.intro (Or.inl h))
          · exact hbO b hb
        · rcases LocSet.atoms_union h with h | ⟨m, ⟨b, hb, rfl⟩, rfl⟩
          · exact H.origE (EnvAtoms.intro (Or.inr (Or.inl h)))
          · exact hbO b hb
        all_goals exact H.origE (EnvAtoms.intro (by tauto))
      · have hpb : a ∈ (Pat.mk K bs e).atomBinders.map Prod.fst := by
          simp only [Pat.atomBinders, List.map_append, List.map_map, List.mem_append]
          right; exact ha
        rcases EnvAtoms.elim hin with h | h | h | h | h | h
        · rcases TEnv.atoms_extend h with h | ⟨b, hb, rfl⟩
          · exact H.nb a hpb (EnvAtoms.intro (Or.inl h))
          · exact heb _ ha (List.mem_map_of_mem hb)
        · rcases LocSet.atoms_union h with h | ⟨m, ⟨b, hb, rfl⟩, rfl⟩
          · exact H.nb a hpb (EnvAtoms.intro (Or.inr (Or.inl h)))
          · exact heb _ ha (List.mem_map_of_mem hb)
        all_goals exact H.nb a hpb (EnvAtoms.intro (by tauto))
      · -- injectivity
        by_cases e₁ : a₁ ∈ bs.map (·.2.loc.atom) <;> by_cases e₂ : a₂ ∈ bs.map (·.2.loc.atom)
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem e₁
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem e₂
          simp only [List.getElem_map] at e ⊢
          rw [clauseMap_bind hl hLd i (by simpa using hi), clauseMap_bind hl hLd j (by simpa using hj)] at e
          have : i = j := by
            have := (List.Nodup.getElem_inj_iff hnda (i := i) (j := j)
              (hi := by simp only [List.length_map] at hi ⊢; omega)
              (hj := by simp only [List.length_map] at hj ⊢; omega)).1 (by simpa using e)
            exact this
          subst this; rfl
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem e₁
          simp only [List.getElem_map] at e
          rw [clauseMap_bind hl hLd i (by simpa using hi),
            clauseMap_other fun b hb h => e₂ (List.mem_map.2 ⟨b, hb, h⟩)] at e
          exact absurd ⟨a₂, h₂, e.symm⟩ (H.notin_img (hnameS i (by simp at hi; omega)) (X := Orig) le_rfl)
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem e₂
          simp only [List.getElem_map] at e
          rw [clauseMap_bind hl hLd j (by simpa using hj),
            clauseMap_other fun b hb h => e₁ (List.mem_map.2 ⟨b, hb, h⟩)] at e
          exact absurd ⟨a₁, h₁, e⟩ (H.notin_img (hnameS j (by simp at hj; omega)) (X := Orig) le_rfl)
        · rw [clauseMap_other fun b hb h => e₁ (List.mem_map.2 ⟨b, hb, h⟩),
            clauseMap_other fun b hb h => e₂ (List.mem_map.2 ⟨b, hb, h⟩)] at e
          exact H.finj h₁ h₂ e
      · by_cases e₁ : a ∈ bs.map (·.2.loc.atom)
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem e₁
          simp only [List.getElem_map] at h
          rw [clauseMap_bind hl hLd i (by simpa using hi)] at h
          exact hnameS₁ i (by simp at hi; omega) h
        · rw [clauseMap_other fun b hb h => e₁ (List.mem_map.2 ⟨b, hb, h⟩)] at ha h
          exact H.fs a ha (hr₁.atoms_sub h)
      · by_cases e₁ : a ∈ bs.map (·.2.loc.atom)
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem e₁
          simp only [List.getElem_map]
          rw [clauseMap_bind hl hLd i (by simpa using hi)]
          exact H.saO _ (hnameS i (by simp at hi; omega))
        · rw [clauseMap_other fun b hb h => e₁ (List.mem_map.2 ⟨b, hb, h⟩)] at h ⊢
          exact H.fO a ha h
      · by_cases e₁ : x ∈ bs.map (·.1)
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem e₁
          simp only [List.getElem_map] at h
          rw [clause_var_bind hl hxd i (by simpa using hi)] at h
          exact hnameV₁ i (by simp at hi; omega) h
        · rw [clause_var_other fun b hb h => e₁ (List.mem_map.2 ⟨b, hb, h⟩)] at hx h
          exact H.ρv x hx (hr₁.vars_sub h)
    obtain ⟨f', fa', fn', fi', Dc', shc⟩ := ih Orig _ _ s₁ e' s' _ h₁ hnr sce hcc Hc
    -- the rewritten clause
    have hSgeq : FR.locSet (clauseMap f bs names) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) =
        FR.locSet f Sg ∪ {l | ∃ b ∈ ρn.clauseBinders bs names, b.2.loc = l} := by
      rw [FR.locSet_union, FR.locSet_congr fun a ha => hfb a (EnvAtoms.intro (Or.inr (Or.inl ha)))]
      congr 1
      ext m; constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        refine ⟨(ρn.clauseBinders bs names)[i]'(by omega), List.getElem_mem _, ?_⟩
        rw [clauseBinders_get hl]
        simp [FR.loc, clauseMap_bind hl hLd i hi, Ren.loc, H.reg]
      · rintro ⟨b', hb', rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb'
        have hi' : i < bs.length := by omega
        refine ⟨bs[i].2.loc, ⟨bs[i], List.getElem_mem hi', rfl⟩, ?_⟩
        rw [clauseBinders_get hl]
        simp [FR.loc, clauseMap_bind hl hLd i hi', Ren.loc, H.reg]
    have hKC : FR.KeyInj (clauseMap f bs names) C := FR.keyInj_orig Hc.finj fun b hb =>
      H.origE (EnvAtoms.intro (Or.inr (Or.inr (Or.inl hb))))
    have hc : (⟨TEnv.extend Γ' (ρn.clauseBinders bs names),
        FR.locSet (clauseMap f bs names) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}),
        FR.cenv (clauseMap f bs names) C, FR.aenv (clauseMap f bs names) A,
        FR.locSet (clauseMap f bs names) N, FR.locSet (clauseMap f bs names) U,
        FR.aenv f' A', FR.locSet f' N', FR.locSet f' U', e', FR.lty f' t⟩ : Judg) =
        ⟨TEnv.extend Γ' (ρn.clauseBinders bs names),
          FR.locSet f Sg ∪ {l | ∃ b ∈ ρn.clauseBinders bs names, b.2.loc = l}, FR.cenv f C, FR.aenv f A,
          FR.locSet f N, FR.locSet f U, FR.aenv f' A', FR.locSet f' N', FR.locSet f' U', e', FR.lty f' t⟩ := by
      rw [hSgeq, FR.cenv_congr hKC fun a ha => hfb a (EnvAtoms.intro (Or.inr (Or.inr (Or.inl ha)))),
        FR.aenv_congr fun a ha => hfb a (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inl ha))))),
        FR.locSet_congr fun a ha => hfb a (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))),
        FR.locSet_congr (X := U) fun a ha => hfb a (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha))))))]
    have htc := D.t_env hcc
    have htO : t.loc.atom ∈ Orig := by
      rcases htc with h | h
      · exact Hc.origE h
      · exact Hc.origA _ h
    let Dn := PatType.tPat τs'' (FR.loc f ls) Γ' (FR.locSet f Sg) (FR.cenv f C) (FR.aenv f A) (FR.locSet f N)
      (FR.locSet f U) (FR.aenv f' A') (FR.locSet f' N') (FR.locSet f' U') K (ρn.clauseBinders bs names) e'
      (FR.lty f' t) τs hK (by rw [hbs'len]; exact hn)
      (fun i hi hi' => by
        have hib : i < bs.length := by omega
        obtain ⟨h₁, h₂⟩ := hbind i hib hi'
        rw [clauseBinders_get hl]
        refine ⟨h₁, ?_⟩
        simp only [Ren.loc, H.reg, FR.loc]
        exact h₂)
      (fun b' hb' => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb'
        rw [clauseBinders_get hl]
        exact H.fresh (hnameS i (by omega)))
      (by rw [hbs'at]; exact hnda) (by rw [hbs'fst]; exact hndv)
      (fun b' hb' e => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb'
        have hi' : i < bs.length := by omega
        rw [clauseBinders_get hl] at e
        have hbL : f' bs[i].2.loc.atom = (names[i]'(by omega)).2 := by
          rw [fa' _ (hbe _ (List.getElem_mem hi')), clauseMap_bind hl hLd i hi']
        have := out_bound (ρ := bs[i].2.loc.pos) fi' hbL (hbO _ (List.getElem_mem hi')) htO
          (by simpa [FR.lty, FR.loc, Ren.loc, H.reg] using e)
        exact hres bs[i] (List.getElem_mem hi') (by rw [this]))
      (HasType.cast hc Dc')
    refine ⟨f', fun a ha => ?_, fun a ha => ?_, fi', Dn,
      DNode.ShapeKE.of_children rfl rfl rfl fun i h h' => ?_⟩
    · simp only [Pat.atomBinders, List.map_append, List.map_map, List.mem_append, not_or] at ha
      rw [fa' a ha.2, clauseMap_other fun b hb e => ha.1 (by rw [← e]; exact List.mem_map_of_mem (f := fun b => b.2.loc.atom) hb)]
    · by_cases e : f' a = clauseMap f bs names a
      · rw [e] at ha ⊢
        by_cases e₁ : a ∈ bs.map (·.2.loc.atom)
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem e₁
          simp only [List.getElem_map]
          rw [clauseMap_bind hl hLd i (by simpa using hi)]
          exact ⟨hnameS i (by simp at hi; omega),
            fun h => hnameS₁ i (by simp at hi; omega) ((freshenE_rest _ _ _ _ _ h₁).atoms_sub h)⟩
        · rw [clauseMap_other fun b hb h => e₁ (List.mem_map.2 ⟨b, hb, h⟩)] at ha; exact absurd rfl ha
      · obtain ⟨h₃, h₄⟩ := fn' a e
        exact ⟨hr₁.atoms_sub h₃, h₄⟩
    · match i, h with
      | 0, _ => exact DNode.ShapeKE.cast_right _ shc
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp Orig ρn f s e' s' Γ' hfr hnr hsc
      hcc H
    obtain ⟨ps', hps, rfl⟩ := freshenE_case hfr
    obtain ⟨hlen, hnth⟩ := freshenPats_nth_rb hps (by simpa [Expr.regionBinders] using hnr)
    obtain ⟨hne, hccv, hccp⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    have hvat : ∀ a ∈ (Expr.val v).atoms, a ∈ (Expr.case v pats).atoms := fun a ha => by
      simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.mem_append] at ha ⊢; exact Or.inl ha
    obtain ⟨Dv', shv⟩ := (ihv Orig ρn f s _ s Γ' rfl List.nil_prefix (scopeA_val v) hccv
      (H.sub (.refl _) hvat (fun a ha => by simp [Expr.boundAtoms, Expr.atomBinders] at ha)
        (fun x hx => by simp only [Expr.freeVars, List.mem_append]; exact Or.inl hx)
        (fun x hx => by simp only [Expr.allVars, List.mem_append]; exact Or.inl hx))).nil
    have hpm : ∀ i : Fin pats.length, pats[i] ∈ pats := fun i => List.getElem_mem i.2
    have hcl : ∀ i : Fin pats.length, ∃ sᵢ sᵢ', freshenPat ρn sᵢ pats[i] = some (ps'[i.1]'(by omega), sᵢ') ∧
        sᵢ.Rest s ∧ s'.Rest sᵢ' ∧ FOut Orig f sᵢ sᵢ' (pats[i].atomBinders.map Prod.fst) fun f' =>
          ∃ D' : PatType DD FD Θ ⟨FR.lty f ⟨τs'', ls⟩, Γ', FR.locSet f Sg, FR.cenv f C, FR.aenv f A,
            FR.locSet f N, FR.locSet f U, FR.aenv f' A', FR.locSet f' N', FR.locSet f' U', ps'[i.1]'(by omega),
            FR.lty f' t⟩, DNode.ShapeKE id (DNode.p _ _ (Dpat i)) (DNode.p _ _ D') := by
      intro i
      obtain ⟨sᵢ, sᵢ', hfp, h₁, h₂, h₃⟩ := hnth i i.2
      refine ⟨sᵢ, sᵢ', hfp, h₁, h₂, ihp i Orig ρn f sᵢ _ sᵢ' Γ' hfp h₃ (hsc.case i i.2).1 (hccp i)
        (H.sub h₁ (fun a ha => ?_) (fun a ha => ?_) (fun x hx => ?_) (fun x hx => ?_))⟩
      · simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.mem_append]
        simp only [Pat.atoms] at ha
        exact Or.inr (List.map_subset _ (Pat.locs_sub_list (hpm i)) ha)
      · simp only [Expr.boundAtoms, Expr.atomBinders]
        exact List.map_subset _ (Pat.listAtomBinders_mem (hpm i)) ha
      · simp only [Expr.freeVars, List.mem_append]; exact Or.inr (Pat.freeVars_sub_list (hpm i) hx)
      · simp only [Expr.allVars, List.mem_append]; exact Or.inr (Pat.allVars_sub_list (hpm i) hx)
    choose sc sc' hfp hr₁ hr₂ F hFa hFn hFi DP hDP using hcl
    let i₀ : Fin pats.length := ⟨0, h0⟩
    -- a name the outputs carry is bound in no clause, or there is only one clause
    have hbnd : ∀ i : Fin pats.length, ∀ a, a ∈ A'.atoms ∪ N'.atoms ∪ U'.atoms ∪ {t.loc.atom} →
        a ∈ pats[i].atomBinders.map Prod.fst → ∀ j : Fin pats.length, j = i := by
      intro i a ha hb j
      by_contra hji
      have hbc : a ∈ (Expr.case v pats).boundAtoms := by
        simp only [Expr.boundAtoms, Expr.atomBinders]
        exact List.map_subset _ (Pat.listAtomBinders_mem (hpm i)) hb
      rcases (Dpat j).out_env (hccp j) ha with h | h
      · exact H.nb a hbc h
      · exact ((hsc.case i i.2).2 a hb).2 j j.2 (fun e => hji (Fin.ext e)) h
    have hagree : ∀ i : Fin pats.length, ∀ a, a ∈ A'.atoms ∪ N'.atoms ∪ U'.atoms ∪ {t.loc.atom} →
        F i a = F i₀ a := by
      intro i a ha
      by_cases hbi : a ∈ pats[i].atomBinders.map Prod.fst
      · rw [hbnd i a ha hbi i₀]
      · by_cases hb0 : a ∈ pats[i₀].atomBinders.map Prod.fst
        · rw [hbnd i₀ a ha hb0 i]
        · rw [hFa i a hbi, hFa i₀ a hb0]
    have hcast : ∀ i : Fin pats.length,
        (⟨FR.lty f ⟨τs'', ls⟩, Γ', FR.locSet f Sg, FR.cenv f C, FR.aenv f A, FR.locSet f N, FR.locSet f U,
          FR.aenv (F i) A', FR.locSet (F i) N', FR.locSet (F i) U', ps'[i.1]'(by omega), FR.lty (F i) t⟩ : PJudg) =
        ⟨⟨τs'', FR.loc f ls⟩, Γ', FR.locSet f Sg, FR.cenv f C, FR.aenv f A, FR.locSet f N, FR.locSet f U,
          FR.aenv (F i₀) A', FR.locSet (F i₀) N', FR.locSet (F i₀) U', ps'[i.1]'(by omega), FR.lty (F i₀) t⟩ := by
      intro i
      rw [FR.aenv_congr fun a h => hagree i a (Or.inl (Or.inl (Or.inl h))),
        FR.locSet_congr fun a h => hagree i a (Or.inl (Or.inl (Or.inr h))),
        FR.locSet_congr (X := U') fun a h => hagree i a (Or.inl (Or.inr h))]
      simp [FR.lty, FR.loc, hagree i t.loc.atom (Or.inr rfl)]
    have hd' : (ps'.map Pat.con).Nodup := by
      have : ps'.map Pat.con = pats.map Pat.con := by
        apply List.ext_getElem (by simp [hlen])
        intro i h₁ h₂
        simp only [List.getElem_map]
        exact freshenPat_con (hfp ⟨i, by simpa using h₂⟩)
      rw [this]; exact hd
    have hc' : ∀ K' τs', InCtors DD τs'' K' τs' → ∃ p ∈ ps', p.con = K' := by
      intro K' τs' hK
      obtain ⟨p, hp, hpK⟩ := hc K' τs' hK
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ⟨ps'[i]'(by omega), List.getElem_mem _, by rw [freshenPat_con (hfp ⟨i, hi⟩)]; exact hpK⟩
    let Dn := HasType.tCase Γ' (FR.locSet f Sg) (FR.cenv f C) (FR.aenv f A) (FR.locSet f N) (FR.locSet f U)
      (FR.aenv (F i₀) A') (FR.locSet (F i₀) N') (FR.locSet (F i₀) U') (ρn.val v) τs'' (FR.loc f ls) ps'
      (FR.lty (F i₀) t) Dv' hd' hc' fun i => PatType.cast (hcast ⟨i.1, by omega⟩) (DP ⟨i.1, by omega⟩)
    refine ⟨F i₀, fun a ha => ?_, fun a ha => ?_, hFi i₀, Dn, ?_⟩
    · exact hFa i₀ a fun h => ha (by
        simp only [Expr.boundAtoms, Expr.atomBinders]
        exact List.map_subset _ (Pat.listAtomBinders_mem (hpm i₀)) h)
    · obtain ⟨h₁, h₂⟩ := hFn i₀ a ha
      exact ⟨(hr₁ i₀).atoms_sub h₁, fun h => h₂ ((hr₂ i₀).atoms_sub h)⟩
    · refine DNode.ShapeKE.of_children rfl rfl (by simp [Dn, DNode.children, hlen]) fun i h h' => ?_
      cases i with
      | zero => exact shv
      | succ i =>
        have hi : i < pats.length := by simpa [DNode.children] using h
        simp only [Dn, DNode.children, List.getElem_cons_succ, List.getElem_ofFn]
        exact DNode.ShapeKE.pcast_right _ (hDP ⟨i, hi⟩)

/-! ### At the identity -/

theorem FR.loc_id (l : Loc) : FR.loc id l = l := rfl
theorem FR.lty_id (t : LTy) : FR.lty id t = t := rfl
theorem FR.locSet_id (X : LocSet) : FR.locSet id X = X := Set.image_id X
theorem FR.aenv_id (A : AEnv) : FR.aenv id A = A := by
  funext R; simp only [FR.aenv]
  cases h : A R with
  | none => rfl
  | some st => cases st <;> simp [FR.astate]
theorem FR.lexpr_id (le : LocExpr) : FR.lexpr id le = le := by
  cases le <;> rfl
theorem FR.cenv_id (C : CEnv) : FR.cenv id C = C := by
  have hk : FR.KeyInj id C := fun k₁ k₂ _ _ e => e
  funext k
  apply Option.ext; intro v
  rw [FR.cenv_eq_some hk]
  constructor
  · rintro ⟨k', le, h, rfl, rfl⟩; rw [FR.lexpr_id]; exact h
  · intro h; exact ⟨k, v, h, rfl, FR.lexpr_id v⟩

/-! ### lem:subst-fresh -/

/-- lem:subst-fresh (Freshening) at a body whose `letregion` binders already
carry the names Freshen gives them (`hal`: the binders, in preorder, are a
prefix of the supply's regions). This is the second half of the
lemma (without the hypothesis that no name the body binds occurs in the
outputs, `Findings.SubstFresh.statement_false` refutes the statement in the
judgment without region masking, `SoCal.Legacy.HasType`); `lem_subst_fresh`
(Results/SubstFreshRegion) first renames the binders by lem:subst-reg.

At a clause-complete derivation of `e` at `Γ;Σ;C;A;N;U ⊢ A';N';U'; e : τ̂`,
whose atoms and variables are declaration names (`hat`, `hvr`: `e` is a
declaration body up to its region binders), whose six components satisfy
environment-name containment for the configuration `S;M;whole`
(`Grounded`), and for every Freshen supply fit for that transition:
`Freshen(e)` is derivable at the same `Γ;Σ;C;A;N;U ⊢ A';N';U'` and type, by
a derivation of `D`'s keyed shape with the same rule at every node
(`DNode.ShapeKE id`), provided the body keeps the declaration scope
discipline on its atom binders (`ScopeA`), no atom the body binds occurs in
the six input components, the outputs or the type, and every location `Γ`
carries is in `Σ` (`LocsIn`, as in lem:rename-var and lem:subst-val).

`hat`/`hvr` hold at every declaration body, and `hal` at every body with no
region binder. The lemma for a body with region binders is `lem_subst_fresh`. -/
theorem lem_subst_fresh_aligned {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩) (hcc : D.ClauseComplete)
    (hat : ∀ a ∈ e.atoms, a ∈ funsAtoms FD) (hvr : ∀ x ∈ e.allVars, x ∈ funsVars FD)
    {S : Store} {M : MEnv} {whole : Expr}
    (hgr : Grounded FD Γ Sg C A N U M whole) {s rest : Supply} {e' : Expr}
    (hs : s.FreshFor FD Θ S M whole) (hfr : freshenE Ren.id s e = some (e', rest))
    (hscope : ScopeA e) (hal : e.regionBinders.map Prod.fst <+: s.regions)
    (hbin : ∀ a ∈ e.boundAtoms, a ∉ EnvAtoms Γ Sg C A N U ∧ a ∉ A'.atoms ∧ a ∉ N'.atoms ∧ a ∉ U'.atoms ∧
      a ≠ t.loc.atom)
    (hΓ : ∀ x t', Γ x = some t' → t'.loc ∈ Sg) :
    ∃ D' : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e', t⟩,
      DNode.ShapeKE id (DNode.e _ _ D) (DNode.e _ _ D') := by
  obtain ⟨hna, -, hnv, hfa, -, hfv⟩ := hs
  let Orig : Set Atom := EnvAtoms Γ Sg C A N U ∪ {a | a ∈ e.atoms}
  have hsO : ∀ a ∈ s.atoms, a ∉ Orig := by
    intro a ha hO
    obtain ⟨hM, hw, hF⟩ := hfa a ha
    rcases hO with h | h
    · rcases hgr.1 (by
        rcases EnvAtoms.elim h with h | h | h | h | h | h
        all_goals simp only [Set.mem_union]; tauto) with (h' | h') | h'
      exacts [hM h', hw h', hF h']
    · exact hF (hat a h)
  have H : FH Orig Ren.id id s Γ Γ Sg C A N U e.atoms e.boundAtoms e.freeVars e.allVars :=
    { reg := fun _ => rfl
      agree := fun _ _ => rfl
      ctx := ⟨fun x _ t' h => by simpa [Ren.id, FR.lty_id] using h,
        fun y t' h => ⟨t', hΓ y t' h, (FR.lty_id t').symm⟩⟩
      locs := hΓ
      origE := fun a h => Or.inl h
      origA := fun a h => Or.inr h
      nb := fun a h => (hbin a h).1
      sa := hna
      sv := hnv
      saO := hsO
      svE := fun x hx h => (hfv x hx).2 (hvr x h)
      finj := Set.injOn_id _
      fs := fun a h => absurd rfl h
      fO := fun a _ h => absurd rfl h
      ρv := fun x h => absurd rfl h }
  obtain ⟨f', hfa', -, -, D', sh⟩ := D.freshen Orig Ren.id id s e' rest Γ hfr hal hscope hcc H
  have hout : ∀ a, a ∈ A'.atoms ∨ a ∈ N'.atoms ∨ a ∈ U'.atoms ∨ a = t.loc.atom → f' a = a := by
    intro a ha
    refine hfa' a fun hb => ?_
    obtain ⟨-, h₁, h₂, h₃, h₄⟩ := hbin a hb
    rcases ha with h | h | h | h
    exacts [h₁ h, h₂ h, h₃ h, h₄ h]
  have hJ : (⟨Γ, FR.locSet id Sg, FR.cenv id C, FR.aenv id A, FR.locSet id N, FR.locSet id U,
      FR.aenv f' A', FR.locSet f' N', FR.locSet f' U', e', FR.lty f' t⟩ : Judg) =
      ⟨Γ, Sg, C, A, N, U, A', N', U', e', t⟩ := by
    rw [FR.locSet_id, FR.cenv_id, FR.aenv_id, FR.locSet_id, FR.locSet_id,
      FR.aenv_congr (g := id) (fun a h => hout a (Or.inl h)), FR.aenv_id,
      FR.locSet_congr (g := id) (fun a h => hout a (Or.inr (Or.inl h))), FR.locSet_id,
      FR.locSet_congr (X := U') (g := id) (fun a h => hout a (Or.inr (Or.inr (Or.inl h)))), FR.locSet_id]
    simp [FR.lty, FR.loc, hout t.loc.atom (Or.inr (Or.inr (Or.inr rfl)))]
  exact ⟨HasType.cast hJ D', DNode.ShapeKE.cast_right hJ sh⟩

/-- A declaration body's atoms and variables are declaration names. -/
theorem FunDecl.body_names {fd : FunDecl} (hfd : fd ∈ FD) :
    (∀ a ∈ fd.body.atoms, a ∈ funsAtoms FD) ∧ (∀ x ∈ fd.body.allVars, x ∈ funsVars FD) := by
  refine ⟨fun a ha => ?_, fun x hx => ?_⟩
  · simp only [funsAtoms, List.mem_flatMap]
    refine ⟨fd, hfd, ?_⟩
    simp only [FunDecl.atoms, locAtoms, List.map_append, List.mem_append]
    exact Or.inr ha
  · simp only [funsVars, List.mem_flatMap]
    exact ⟨fd, hfd, by simp only [FunDecl.vars, List.mem_cons, List.mem_append]; tauto⟩

/-! ### The hypotheses of lem:subst-fresh at the caller (lem:preservation-ap) -/

theorem sublist_flatMap_of_mem' {α β : Type} {g : α → List β} : ∀ {l : List α} {a : α}, a ∈ l →
    (g a).Sublist (l.flatMap g)
  | b :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (sublist_flatMap_of_mem' h).trans (List.sublist_append_right _ _)

/-- The declaration scope discipline of `SinglyBound`, read at one body. -/
theorem scopeA_of_singlyBound {whole : Expr} {L : Atom} {R : Region} (hsb : SinglyBound whole FD L R)
    {i : ℕ} (hi : i < FD.length) : ScopeA FD[i].body := by
  obtain ⟨hnd, -, -, -, hdecl⟩ := hsb
  obtain ⟨-, -, hcnt, -⟩ := hdecl i hi
  refine ⟨?_, fun ab hab => ?_⟩
  · have hsub : (FD[i].body.atomBinders.map Prod.fst).Sublist (FD.flatMap FunDecl.boundAtoms) := by
      have h₁ : (FD[i].body.atomBinders.map Prod.fst).Sublist FD[i].boundAtoms :=
        List.sublist_append_right _ _
      exact h₁.trans (sublist_flatMap_of_mem' (List.getElem_mem hi))
    exact (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.1.sublist hsub
  · have h₁ := hcnt ab hab
    have h₂ := Expr.count_atomBinder _ ab.1 ab.2 hab
    simp only [FunDecl.atoms, Expr.atoms, locAtoms, List.map_append, List.count_append] at h₁ h₂ ⊢
    omega

/-- At a `⊢fun` body, the body's atom binders are none of the scheme's
quantified atoms (`SinglyBound`'s uniqueness). -/
theorem binders_not_quant {whole : Expr} {L : Atom} {R : Region} (hsb : SinglyBound whole FD L R)
    {i : ℕ} (hi : i < FD.length) {a : Atom} (ha : a ∈ FD[i].body.boundAtoms) :
    a ∉ FD[i].scheme.quant.map Prod.fst := by
  intro hq
  obtain ⟨hnd, -⟩ := hsb
  have hnd' := (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.1
  have hsub : FD[i].boundAtoms.Sublist (FD.flatMap FunDecl.boundAtoms) :=
    sublist_flatMap_of_mem' (List.getElem_mem hi)
  have hnd'' := hnd'.sublist hsub
  simp only [FunDecl.boundAtoms] at hnd''
  exact (List.nodup_append.1 hnd'').2.2 a hq a ha rfl

/-- At a `⊢fun` body (T-FunctionDef's judgment for `FD[i]`), the
hypotheses of lem:subst-fresh other than the output pending set hold: every
name the inputs, the output allocation environment and consumable set, and
the type carry is a quantified atom of the scheme, which the body binds
nowhere; the parameters' locations are in `Σ_b`; the body keeps the scope
discipline. (That no name the body binds stands in the output pending set
is lem:preservation-ap's own step: `N_b' = ∅`.) -/
theorem funBody_subst_fresh_hyps {whole : Expr} {L : Atom} {R : Region} (hsb : SinglyBound whole FD L R)
    {i : ℕ} (hi : i < FD.length) (hshape : FD[i].scheme.Shaped FD[i].params.length) :
    (∀ a ∈ FD[i].body.boundAtoms,
      a ∉ EnvAtoms (paramEnv FD[i].params FD[i].scheme.args)
        {l | ∃ q ∈ FD[i].scheme.quant.take FD[i].params.length, l = Loc.root q.1 q.2} (fun _ => none)
        (bootA DD Θ FD[i].scheme.res.loc.pos.region FD[i].scheme.res.loc.atom)
        (rootFamily DD Θ FD[i].scheme.res.loc.atom FD[i].scheme.res.loc.pos.region) ∅ ∧
      a ∉ (bootA DD Θ FD[i].scheme.res.loc.pos.region FD[i].scheme.res.loc.atom).atoms ∧
      a ∉ LocSet.atoms ({FD[i].scheme.res.loc} : LocSet) ∧ a ≠ FD[i].scheme.res.loc.atom) ∧
    (∀ x t, paramEnv FD[i].params FD[i].scheme.args x = some t →
      t.loc ∈ {l | ∃ q ∈ FD[i].scheme.quant.take FD[i].params.length, l = Loc.root q.1 q.2}) ∧
    ScopeA FD[i].body := by
  obtain ⟨hql, hal, hargs, hres⟩ := hshape
  set fd := FD[i] with hfd
  have hresq : fd.scheme.res.loc.atom ∈ fd.scheme.quant.map Prod.fst := by
    rw [hres (by omega)]
    exact List.mem_map_of_mem (List.getElem_mem _)
  have hparam : ∀ x t, paramEnv fd.params fd.scheme.args x = some t →
      ∃ j, ∃ hj : j < fd.params.length, t = fd.scheme.args[j]'(by omega) := by
    intro x t h
    simp only [paramEnv, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    have hm := List.mem_of_find?_eq_some hp
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
    have hj' : j < fd.params.length := by simp at hj; omega
    refine ⟨j, hj', ?_⟩
    rw [← e]; simp
  have hloc : ∀ x t, paramEnv fd.params fd.scheme.args x = some t →
      t.loc ∈ {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2} := by
    intro x t h
    obtain ⟨j, hj, rfl⟩ := hparam x t h
    refine ⟨fd.scheme.quant[j]'(by omega), ?_, hargs j hj (by omega) (by omega)⟩
    exact List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩
  have hquant : ∀ l ∈ {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
      l.atom ∈ fd.scheme.quant.map Prod.fst := by
    rintro l ⟨q, hq, rfl⟩
    exact List.mem_map_of_mem (List.mem_of_mem_take hq)
  have hboot : ∀ a ∈ (bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom).atoms,
      a = fd.scheme.res.loc.atom := by
    rintro a ⟨R', F, π, h, hF⟩
    simp only [bootA] at h
    split_ifs at h
    simp only [Option.some.injEq, AState.started.injEq] at h
    subst h
    simp only [constFam] at hF
    split_ifs at hF
    simp only [Option.some.injEq] at hF
    exact hF.symm
  refine ⟨fun a ha => ?_, hloc, scopeA_of_singlyBound hsb hi⟩
  have hnq := binders_not_quant hsb hi ha
  refine ⟨fun hin => ?_, fun h => hnq (hboot a h ▸ hresq), fun h => ?_, fun h => hnq (h ▸ hresq)⟩
  · rcases EnvAtoms.elim hin with h | h | h | h | h | h
    · obtain ⟨x, t, hx, rfl⟩ := h
      exact hnq (hquant _ (hloc x t hx))
    · obtain ⟨l, hl, rfl⟩ := h
      exact hnq (hquant l hl)
    · obtain ⟨k, le, hk, -⟩ := h; simp at hk
    · exact hnq (hboot a h ▸ hresq)
    · obtain ⟨l, ⟨hl, -⟩, rfl⟩ := h
      exact hnq (hl ▸ hresq)
    · obtain ⟨l, hl, -⟩ := h; simp at hl
  · obtain ⟨l, hl, rfl⟩ := h
    rw [Set.mem_singleton_iff.1 hl] at hnq
    exact hnq hresq

end SoCal

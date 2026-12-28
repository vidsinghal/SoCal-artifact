/-
Name facts the application chain reads: Freshen's binders are exactly the
supply atoms it consumes, it adds no bare region to a term without one, and
every location of a derivation's subject is named by its environments or by
one of its own binders.
-/
import SoCal.Results.Relocate
import SoCal.Results.ResultRootPending
import SoCal.Results.PreservationLV

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- Freshen's atom binders are the supply atoms it consumes, in order. -/
theorem freshenE_atomBinders : ∀ (e : Expr) (ρ : Ren) (s s' : Supply) (e' : Expr),
    freshenE ρ s e = some (e', s') → s.atoms = e'.atomBinders.map Prod.fst ++ s'.atoms := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ (ρ : Ren) (s s' : Supply) (e' : Expr),
      freshenE ρ s p.body = some (e', s') → s.atoms = e'.atomBinders.map Prod.fst ++ s'.atoms)
    (motive_3 := fun ps => ∀ (ρ : Ren) (s s' : Supply) (ps' : List Pat),
      freshenPats ρ s ps = some (ps', s') →
        s.atoms = (Pat.listAtomBinders ps').map Prod.fst ++ s'.atoms) with
  | val v => intro ρ s s' e' h; obtain ⟨rfl, rfl⟩ := freshenE_val h; simp [Expr.atomBinders]
  | app f ls vs => intro ρ s s' e' h; obtain ⟨rfl, rfl⟩ := freshenE_app h; simp [Expr.atomBinders]
  | datacon K l vs => intro ρ s s' e' h; obtain ⟨rfl, rfl⟩ := freshenE_datacon h; simp [Expr.atomBinders]
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro ρ s s' e' h
    obtain ⟨x', s₁, e₁', s₂, e₂', h₁, h₂, h₃, rfl⟩ := freshenE_letE h
    obtain ⟨-, -, ha⟩ := Supply.takeVar_eq h₁
    simp only [Expr.atomBinders, List.map_append, List.append_assoc]
    rw [← ha, ih₁ _ _ _ _ h₂, ih₂ _ _ _ _ h₃]
  | letloc l le e ih =>
    intro ρ s s' e' h
    obtain ⟨a', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letloc h
    obtain ⟨ha, -, -⟩ := Supply.takeAtom_eq h₁
    simp only [Expr.atomBinders, List.map_cons, List.cons_append]
    rw [ha, ih _ _ _ _ h₂]
  | letregion R τ e ih =>
    intro ρ s s' e' h
    obtain ⟨R', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letregion h
    obtain ⟨-, ha, -⟩ := Supply.takeRegion_eq h₁
    simp only [Expr.atomBinders]
    rw [← ha, ih _ _ _ _ h₂]
  | case v ps ih =>
    intro ρ s s' e' h
    obtain ⟨ps', h₁, rfl⟩ := freshenE_case h
    exact ih _ _ _ _ h₁
  | mk K bs e ih => rename_i ρ s s' e' h; exact ih ρ s s' e' h
  | nil =>
    rename_i ρ s s' ps' h
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [Pat.listAtomBinders]
  | cons p ps ihp ihps =>
    rename_i ρ s s' ps' h
    obtain ⟨K, bs, e⟩ := p
    obtain ⟨names, s₁, e', s₂, ps₁, h₁, h₂, h₃, rfl⟩ := freshenPats_cons h
    obtain ⟨hl, -, ha, -⟩ := Supply.takeBinders_eq h₁
    simp only [Pat.listAtomBinders, Pat.atomBinders, List.map_append, List.map_map, List.append_assoc]
    rw [ha, ihp _ _ _ _ h₂, ihps _ _ _ _ h₃]
    congr 1
    have hz : (bs.zip names).map Prod.snd = names := List.map_snd_zip (by omega)
    conv_lhs => rw [← hz]
    simp [Ren.clauseBinders, Function.comp_def]

mutual
theorem Expr.bareRegions_nil_letloc {l : Loc} {le : LocExpr} {e : Expr}
    (h : (Expr.letloc l le e).bareRegions = []) : le.bareRegions = [] ∧ e.bareRegions = [] := by
  simpa [Expr.bareRegions] using h
end

/-- Freshen adds no bare region to a term that has none. -/
theorem freshenE_bare : ∀ (e : Expr) (ρ : Ren) (s s' : Supply) (e' : Expr),
    freshenE ρ s e = some (e', s') → e.bareRegions = [] → e'.bareRegions = [] := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ (ρ : Ren) (s s' : Supply) (e' : Expr),
      freshenE ρ s p.body = some (e', s') → p.body.bareRegions = [] → e'.bareRegions = [])
    (motive_3 := fun ps => ∀ (ρ : Ren) (s s' : Supply) (ps' : List Pat),
      freshenPats ρ s ps = some (ps', s') → Pat.listBareRegions ps = [] →
        Pat.listBareRegions ps' = []) with
  | val v => intro ρ s s' e' h _; obtain ⟨rfl, rfl⟩ := freshenE_val h; rfl
  | app f ls vs => intro ρ s s' e' h _; obtain ⟨rfl, rfl⟩ := freshenE_app h; rfl
  | datacon K l vs => intro ρ s s' e' h _; obtain ⟨rfl, rfl⟩ := freshenE_datacon h; rfl
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro ρ s s' e' h hb
    obtain ⟨x', s₁, e₁', s₂, e₂', h₁, h₂, h₃, rfl⟩ := freshenE_letE h
    simp only [Expr.bareRegions, List.append_eq_nil_iff] at hb ⊢
    exact ⟨ih₁ _ _ _ _ h₂ hb.1, ih₂ _ _ _ _ h₃ hb.2⟩
  | letloc l le e ih =>
    intro ρ s s' e' h hb
    obtain ⟨a', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letloc h
    simp only [Expr.bareRegions, List.append_eq_nil_iff] at hb ⊢
    refine ⟨?_, ih _ _ _ _ h₂ hb.2⟩
    cases le <;> simp_all [LocExpr.bareRegions, Ren.locExpr, LocExpr.mapLocs]
  | letregion R τ e ih =>
    intro ρ s s' e' h hb
    simp [Expr.bareRegions] at hb
  | case v ps ih =>
    intro ρ s s' e' h hb
    obtain ⟨ps', h₁, rfl⟩ := freshenE_case h
    exact ih _ _ _ _ h₁ hb
  | mk K bs e ih => rename_i ρ s s' e' h hb; exact ih ρ s s' e' h hb
  | nil =>
    rename_i ρ s s' ps' h _
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | cons p ps ihp ihps =>
    rename_i ρ s s' ps' h hb
    obtain ⟨K, bs, e⟩ := p
    obtain ⟨names, s₁, e', s₂, ps₁, h₁, h₂, h₃, rfl⟩ := freshenPats_cons h
    simp only [Pat.listBareRegions, Pat.bareRegions, List.append_eq_nil_iff] at hb ⊢
    exact ⟨ihp _ _ _ _ h₂ hb.1, ihps _ _ _ _ h₃ hb.2⟩

/-- Names allowed at a judgment: its environments' atoms among `NA ∪ BA`,
their regions among `NR`. -/
def NamedIn (NA BA : Set Atom) (NR : Set Region) (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv)
    (N U : LocSet) : Prop :=
  (∀ a ∈ EnvAtoms Γ Sg C A N U, a ∈ NA ∨ a ∈ BA) ∧ InputRegions Γ Sg C A N U [] ⊆ NR

def LocNamed (NA BA : Set Atom) (NR : Set Region) (l : Loc) : Prop :=
  (l.atom ∈ NA ∨ l.atom ∈ BA) ∧ l.pos.region ∈ NR

section
variable {NA BA : Set Atom} {NR : Set Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
  {N U : LocSet}

theorem NamedIn.atomOf (h : NamedIn NA BA NR Γ Sg C A N U) {a : Atom}
    (ha : a ∈ Γ.atoms ∨ a ∈ Sg.atoms ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨ a ∈ N.atoms ∨ a ∈ U.atoms) :
    a ∈ NA ∨ a ∈ BA := h.1 a (EnvAtoms.intro ha)

theorem NamedIn.sg (h : NamedIn NA BA NR Γ Sg C A N U) {l : Loc} (hl : l ∈ Sg) : LocNamed NA BA NR l :=
  ⟨h.atomOf (Or.inr (Or.inl ⟨l, hl, rfl⟩)), h.2 (InputRegions.inSg ⟨l, hl, rfl⟩)⟩

theorem NamedIn.n (h : NamedIn NA BA NR Γ Sg C A N U) {l : Loc} (hl : l ∈ N) : LocNamed NA BA NR l :=
  ⟨h.atomOf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl, rfl⟩))))), h.2 (InputRegions.inN ⟨l, hl, rfl⟩)⟩

theorem NamedIn.u (h : NamedIn NA BA NR Γ Sg C A N U) {l : Loc} (hl : l ∈ U) : LocNamed NA BA NR l :=
  ⟨h.atomOf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, hl, rfl⟩))))), h.2 (InputRegions.inU ⟨l, hl, rfl⟩)⟩

theorem NamedIn.keyed (h : NamedIn NA BA NR Γ Sg C A N U) {R : Region} (hR : (A R).isSome) : R ∈ NR :=
  h.2 (InputRegions.inA hR)

/-- Moving to a premise's environments. -/
theorem NamedIn.to (h : NamedIn NA BA NR Γ Sg C A N U) {Γ' : TEnv} {Sg' : LocSet} {C' : CEnv}
    {A' : AEnv} {N' U' : LocSet}
    (ha : ∀ a, (a ∈ Γ'.atoms ∨ a ∈ Sg'.atoms ∨ a ∈ C'.atoms ∨ a ∈ A'.atoms ∨ a ∈ N'.atoms ∨ a ∈ U'.atoms) →
      (a ∈ Γ.atoms ∨ a ∈ Sg.atoms ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨ a ∈ N.atoms ∨ a ∈ U.atoms) ∨
        a ∈ NA ∨ a ∈ BA)
    (hr : ∀ R ∈ InputRegions Γ' Sg' C' A' N' U' [], R ∈ InputRegions Γ Sg C A N U [] ∨ R ∈ NR) :
    NamedIn NA BA NR Γ' Sg' C' A' N' U' := by
  refine ⟨fun a ha' => ?_, fun R hR => ?_⟩
  · rcases ha a (EnvAtoms.elim ha') with h' | h'
    · exact h.atomOf h'
    · exact h'
  · rcases hr R hR with h' | h'
    · exact h.2 h'
    · exact h'
end

theorem HasType.val_named {NA BA : Set Atom} {NR : Set Region} {J : Judg} (D : HasType DD FD Θ J)
    {v : Val} (hv : J.e = .val v) (hin : NamedIn NA BA NR J.Γ J.Sg J.C J.A J.N J.U) :
    ∀ l, (l ∈ J.e.locs ∨ l = J.t.loc) → LocNamed NA BA NR l := by
  obtain ⟨-, -, -, hS, hl⟩ := D.val_facts hv
  rintro l (h | rfl)
  · rw [hv] at h; exact hin.sg (hl l h ▸ hS)
  · exact hin.sg hS

/-- The outputs of a clause-complete derivation of a subject with no bare
region, whose locations are named, are named when its inputs are. -/
theorem HasType.named_out {NA BA : Set Atom} {NR : Set Region} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hbare : J.e.bareRegions = [])
    (hin : NamedIn NA BA NR J.Γ J.Sg J.C J.A J.N J.U) (he : ∀ l ∈ J.e.locs, LocNamed NA BA NR l)
    {Γ' : TEnv} {Sg' : LocSet} (hΓ' : ∀ a ∈ Γ'.atoms, a ∈ J.Γ.atoms ∨ a ∈ NA ∨ a ∈ BA)
    (hSg' : ∀ a ∈ LocSet.atoms Sg', a ∈ J.Sg.atoms ∨ a ∈ NA ∨ a ∈ BA)
    (hΓr : ∀ R ∈ Γ'.regions, R ∈ J.Γ.regions ∨ R ∈ NR) (hSgr : ∀ R ∈ LocSet.regions Sg', R ∈ J.Sg.regions ∨ R ∈ NR) :
    NamedIn NA BA NR Γ' Sg' J.C J.A' J.N' J.U' := by
  have hout := lem_output_atoms D hcc
  have hreg := (D.outputNames hcc).1
  have hloca : ∀ a ∈ locAtoms J.e.locs, a ∈ NA ∨ a ∈ BA := by
    intro a ha; obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha; exact (he l hl).1
  have hInA : ∀ a ∈ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.e.locs, a ∈ NA ∨ a ∈ BA := by
    rintro a ((((((h | h) | h) | h) | h) | h) | h)
    · exact hin.atomOf (Or.inl h)
    · exact hin.atomOf (Or.inr (Or.inl h))
    · exact hin.atomOf (Or.inr (Or.inr (Or.inl h)))
    · exact hin.atomOf (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact hin.atomOf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact hin.atomOf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact hloca a h
  have hInR : ∀ R ∈ InputRegions J.Γ J.Sg J.C J.A J.N J.U J.e.regions, R ∈ NR := by
    rintro R ((((((h | h) | h) | h) | h) | h) | h)
    · exact hin.2 (InputRegions.inΓ h)
    · exact hin.2 (InputRegions.inSg h)
    · exact hin.2 (InputRegions.inC h)
    · exact hin.2 (InputRegions.inA h)
    · exact hin.2 (InputRegions.inN h)
    · exact hin.2 (InputRegions.inU h)
    · simp only [Expr.regions, hbare, List.append_nil, locRegions, Set.mem_setOf_eq, List.mem_map] at h
      obtain ⟨l, hl, rfl⟩ := h; exact (he l hl).2
  refine ⟨fun a ha => ?_, fun R hR => ?_⟩
  · rcases EnvAtoms.elim ha with h | h | h | h | h | h
    · rcases hΓ' a h with h' | h'
      · exact hin.atomOf (Or.inl h')
      · exact h'
    · rcases hSg' a h with h' | h'
      · exact hin.atomOf (Or.inr (Or.inl h'))
      · exact h'
    · exact hin.atomOf (Or.inr (Or.inr (Or.inl h)))
    · exact hInA a (hout (Or.inl (Or.inl h)))
    · exact hInA a (hout (Or.inl (Or.inr h)))
    · exact hInA a (hout (Or.inr h))
  · rcases hR with ((((((h | h) | h) | h) | h) | h) | h)
    · rcases hΓr R h with h' | h'
      · exact hin.2 (InputRegions.inΓ h')
      · exact h'
    · rcases hSgr R h with h' | h'
      · exact hin.2 (InputRegions.inSg h')
      · exact h'
    · exact hin.2 (InputRegions.inC h)
    · exact hInR R (hreg (Or.inl (Or.inl (Or.inl h))))
    · exact hInR R (hreg (Or.inl (Or.inl (Or.inr h))))
    · exact hInR R (hreg (Or.inl (Or.inr h)))
    · simp at h

theorem Pat.mem_listLocs_iff {l : Loc} : ∀ {ps : List Pat}, l ∈ Pat.listLocs ps ↔ ∃ p ∈ ps, l ∈ p.locs
  | [] => by simp [Pat.listLocs]
  | q :: ps => by simp [Pat.listLocs, Pat.mem_listLocs_iff]

/-- Census: at a clause-complete derivation of a subject with no bare region,
whose binders are among `BA` and whose inputs are named, every location of the
subject and the result location are named. -/
theorem HasType.named {NA BA : Set Atom} {NR : Set Region} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hbare : J.e.bareRegions = [])
    (hB : ∀ a ∈ J.e.atomBinders.map Prod.fst, a ∈ BA)
    (hin : NamedIn NA BA NR J.Γ J.Sg J.C J.A J.N J.U) :
    ∀ l, (l ∈ J.e.locs ∨ l = J.t.loc) → LocNamed NA BA NR l := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → J.e.bareRegions = [] →
      (∀ a ∈ J.e.atomBinders.map Prod.fst, a ∈ BA) → NamedIn NA BA NR J.Γ J.Sg J.C J.A J.N J.U →
      ∀ l, (l ∈ J.e.locs ∨ l = J.t.loc) → LocNamed NA BA NR l)
    (motive_2 := fun Θ J D => D.ClauseComplete → J.pat.bareRegions = [] →
      (∀ a ∈ J.pat.atomBinders.map Prod.fst, a ∈ BA) → NamedIn NA BA NR J.Γ J.Sg J.C J.A J.N J.U →
      J.scrut.loc.pos.region ∈ NR →
      ∀ l, (l ∈ J.pat.locs ∨ l = J.t.loc) → LocNamed NA BA NR l)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat
    D hcc hbare hB hin
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _ _ _ hin l' hl'
    rcases hl' with h | rfl
    · simp [Expr.locs, Val.locs] at h
    · exact hin.sg hS
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _ _ _ hin l' hl'
    rcases hl' with h | rfl
    · simp only [Expr.locs, Val.locs, List.mem_singleton] at h; subst h; exact hin.sg hS
    · exact hin.sg hS
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hbare hB hin l' hl'
    simp only [Expr.bareRegions, List.append_eq_nil_iff] at hbare
    simp only [Expr.atomBinders, List.map_append, List.mem_append] at hB
    have h₁ := ih₁ hcc.1 hbare.1 (fun a h => hB a (Or.inl h)) hin
    have hl := h₁ l (Or.inr rfl)
    have hin₂ : NamedIn NA BA NR (Function.update Γ x (some ⟨τ₁, l⟩)) (Sg ∪ {l}) C A' N' U' :=
      D₁.named_out hcc.1 hbare.1 hin (fun m hm => h₁ m (Or.inl hm))
        (fun a ha => (TEnv.atoms_update ha).elim Or.inl
          (fun h => Or.inr (by rw [Set.mem_singleton_iff.1 h]; exact hl.1)))
        (fun a ha => (LocSet.atoms_union ha).elim Or.inl
          (fun ⟨m, hm, he⟩ => Or.inr (by rw [← he, Set.mem_singleton_iff.1 hm]; exact hl.1)))
        (fun R hR => (TEnv.regions_update hR).elim Or.inl
          (fun h => Or.inr (by rw [Set.mem_singleton_iff.1 h]; exact hl.2)))
        (fun R hR => (LocSet.regions_union hR).elim Or.inl
          (fun ⟨m, hm, he⟩ => Or.inr (by rw [← he, Set.mem_singleton_iff.1 hm]; exact hl.2)))
    have h₂ := ih₂ hcc.2 hbare.2 (fun a h => hB a (Or.inr h)) hin₂
    simp only [Expr.locs, List.mem_cons, List.mem_append] at hl'
    rcases hl' with (rfl | h | h) | rfl
    · exact hl
    · exact h₁ l' (Or.inl h)
    · exact h₂ l' (Or.inl h)
    · exact h₂ _ (Or.inr rfl)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hbare hB hin l' hl'
    obtain ⟨hne, hccv, hcl⟩ := hcc
    simp only [Expr.bareRegions] at hbare
    simp only [Expr.atomBinders] at hB
    obtain ⟨-, -, -, hS, -⟩ := Dv.val_facts rfl
    have hsc : ls.pos.region ∈ NR := (hin.sg hS).2
    have hcl' : ∀ i : Fin pats.length, ∀ m, (m ∈ pats[i].locs ∨ m = t.loc) → LocNamed NA BA NR m :=
      fun i => ihp i (hcl i) (by
          rw [List.eq_nil_iff_forall_not_mem] at hbare ⊢
          exact fun R hR => hbare R (Pat.bareRegions_sub_list (List.getElem_mem i.2) hR))
        (fun a h => hB a (by
          obtain ⟨ab, hab, rfl⟩ := List.mem_map.1 h
          exact List.mem_map.2 ⟨ab, Pat.mem_listAtomBinders_iff'.2 ⟨_, List.getElem_mem i.2, hab⟩, rfl⟩))
        hin hsc
    simp only [Expr.locs, List.mem_append] at hl'
    rcases hl' with (h | h) | rfl
    · exact Dv.val_named rfl hin l' (Or.inl h)
    · obtain ⟨p, hp, hlp⟩ := Pat.mem_listLocs_iff.1 h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact hcl' ⟨i, hi⟩ l' (Or.inl hlp)
    · exact hcl' ⟨0, List.length_pos_of_ne_nil hne⟩ _ (Or.inr rfl)
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hbare hB
      hin hsc l' hl'
    simp only [Pat.bareRegions] at hbare
    simp only [Pat.atomBinders, List.map_append, List.mem_append, List.map_map] at hB
    have hbs : ∀ b ∈ bs, LocNamed NA BA NR b.2.loc := by
      intro b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      refine ⟨Or.inr (hB _ (Or.inl (List.mem_map.2 ⟨bs[i], List.getElem_mem hi, rfl⟩))), ?_⟩
      rw [(hbind i hi (hn ▸ hi)).2]
      split_ifs <;> exact hsc
    have hin' : NamedIn NA BA NR (TEnv.extend Γ bs) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) C A N U := by
      refine hin.to (fun a ha => ?_) (fun R hR => ?_)
      · rcases ha with h | h | h
        · rcases TEnv.atoms_extend h with h | ⟨b, hb, rfl⟩
          · exact Or.inl (Or.inl h)
          · exact Or.inr (hbs b hb).1
        · rcases LocSet.atoms_union h with h | ⟨m, ⟨b, hb, rfl⟩, rfl⟩
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inr (hbs b hb).1
        · exact Or.inl (Or.inr (Or.inr h))
      · rcases hR with ((((((h | h) | h) | h) | h) | h) | h)
        · rcases TEnv.regions_extend h with h | ⟨b, hb, rfl⟩
          · exact Or.inl (InputRegions.inΓ h)
          · exact Or.inr (hbs b hb).2
        · rcases LocSet.regions_union h with h | ⟨m, ⟨b, hb, rfl⟩, rfl⟩
          · exact Or.inl (InputRegions.inSg h)
          · exact Or.inr (hbs b hb).2
        · exact Or.inl (InputRegions.inC h)
        · exact Or.inl (InputRegions.inA h)
        · exact Or.inl (InputRegions.inN h)
        · exact Or.inl (InputRegions.inU h)
        · simp at h
    have h' := ih hcc hbare (fun a h => hB a (Or.inr h)) hin'
    simp only [Pat.locs, List.mem_append, List.mem_map] at hl'
    rcases hl' with (⟨b, hb, rfl⟩ | h) | rfl
    · exact hbs b hb
    · exact h' l' (Or.inl h)
    · exact h' _ (Or.inr rfl)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb R' τ e t hA hτ hfresh hN'' hres D ih hcc hbare
    simp [Expr.bareRegions, LocExpr.bareRegions] at hbare
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K τR τp τs G e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hbare hB hin l' hl'
    simp only [Expr.bareRegions, LocExpr.bareRegions, List.nil_append] at hbare
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at hB
    have hLb : Lb ∈ NA ∨ Lb ∈ BA := Or.inr (hB Lb (Or.inl rfl))
    have hρ : ρ.region ∈ NR := hin.keyed (by simp [hF])
    have hL' := hin.n hN
    have hin' : NamedIn NA BA NR Γ Sg (Function.update C ⟨Lb, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)))
        (A.set ρ.region (.started (famDescUpdate DD Θ G ρ.region ρ.path Lb)))
        ((N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
          {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}) U := by
      refine hin.to (fun a ha => ?_) (fun R hR => ?_)
      · rcases ha with h | h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · rcases CEnv.atoms_update h with h | h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · rw [h]; exact Or.inr hLb
          · simp only [LocExpr.locs, locAtoms, List.map_cons, List.map_nil, List.mem_singleton] at h
            rw [h]; exact Or.inr hL'.1
        · rcases AEnv.atoms_set hF famDescUpdate_values h with h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hLb
        · rcases LocSet.atoms_union (LocSet.atoms_mono Set.sdiff_subset h) with h | ⟨m, hm, rfl⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · rw [hm.1]; exact Or.inr hLb
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · rcases hR with ((((((h | h) | h) | h) | h) | h) | h)
        · exact Or.inl (InputRegions.inΓ h)
        · exact Or.inl (InputRegions.inSg h)
        · rcases CEnv.regions_update h with h | h | h | h
          · exact Or.inl (InputRegions.inC h)
          · rw [h]; exact Or.inr hρ
          · simp only [LocExpr.locs, locRegions, List.map_cons, List.map_nil, List.mem_singleton] at h
            rw [h]; exact Or.inr hL'.2
          · simp [LocExpr.bareRegions] at h
        · rcases AEnv.regionsOcc_set_of h with h | h
          · exact Or.inl (InputRegions.inA h)
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hρ
        · rcases LocSet.regions_union (LocSet.regions_mono Set.sdiff_subset h) with h | ⟨m, hm, rfl⟩
          · exact Or.inl (InputRegions.inN h)
          · rw [hm.2.1]; exact Or.inr hρ
        · exact Or.inl (InputRegions.inU h)
        · simp at h
    have h' := ih hcc hbare (fun a h => hB a (Or.inr h)) hin'
    simp only [Expr.locs, List.mem_cons, List.mem_append, LocExpr.locs, List.not_mem_nil,
      or_false] at hl'
    rcases hl' with (rfl | rfl | h) | rfl
    · exact ⟨hLb, hρ⟩
    · exact hL'
    · exact h' l' (Or.inl h)
    · exact h' _ (Or.inr rfl)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K j τ' G e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hbare hB hin l' hl'
    simp only [Expr.bareRegions, LocExpr.bareRegions, List.nil_append] at hbare
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at hB
    have hLb : Lb ∈ NA ∨ Lb ∈ BA := Or.inr (hB Lb (Or.inl rfl))
    have hρ : ρ.region ∈ NR := hin.keyed (by simp [hF])
    have hL' := hin.n hN
    have hL₀ := hin.sg hS
    have hin' : NamedIn NA BA NR Γ Sg
        (Function.update C ⟨Lb, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)))
        (A.set ρ.region (.started (famUpdate G ρ.path Lb))) (N ∪ {⟨Lb, ρ⟩}) U := by
      refine hin.to (fun a ha => ?_) (fun R hR => ?_)
      · rcases ha with h | h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · rcases CEnv.atoms_update h with h | h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · rw [h]; exact Or.inr hLb
          · simp only [LocExpr.locs, locAtoms, List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl
            · exact Or.inr hL'.1
            · exact Or.inr hL₀.1
        · rcases AEnv.atoms_set hF famUpdate_values h with h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hLb
        · rcases LocSet.atoms_union h with h | ⟨m, hm, rfl⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · rw [Set.mem_singleton_iff.1 hm]; exact Or.inr hLb
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · rcases hR with ((((((h | h) | h) | h) | h) | h) | h)
        · exact Or.inl (InputRegions.inΓ h)
        · exact Or.inl (InputRegions.inSg h)
        · rcases CEnv.regions_update h with h | h | h | h
          · exact Or.inl (InputRegions.inC h)
          · rw [h]; exact Or.inr hρ
          · simp only [LocExpr.locs, locRegions, List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl
            · exact Or.inr hL'.2
            · exact Or.inr hL₀.2
          · simp [LocExpr.bareRegions] at h
        · rcases AEnv.regionsOcc_set_of h with h | h
          · exact Or.inl (InputRegions.inA h)
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hρ
        · rcases LocSet.regions_union h with h | ⟨m, hm, rfl⟩
          · exact Or.inl (InputRegions.inN h)
          · rw [Set.mem_singleton_iff.1 hm]; exact Or.inr hρ
        · exact Or.inl (InputRegions.inU h)
        · simp at h
    have h' := ih hcc hbare (fun a h => hB a (Or.inr h)) hin'
    simp only [Expr.locs, List.mem_cons, List.mem_append, LocExpr.locs, List.not_mem_nil, or_false] at hl'
    rcases hl' with (rfl | (rfl | rfl) | h) | rfl
    · exact ⟨hLb, hρ⟩
    · exact hL'
    · exact hL₀
    · exact h' l' (Or.inl h)
    · exact h' _ (Or.inr rfl)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' ρ τR τ' G e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hbare hB hin l' hl'
    simp only [Expr.bareRegions, LocExpr.bareRegions, List.nil_append] at hbare
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at hB
    have hLb : Lb ∈ NA ∨ Lb ∈ BA := Or.inr (hB Lb (Or.inl rfl))
    have hρ : ρ.region ∈ NR := hin.keyed (by simp [hF])
    have hL' := hin.sg hS
    have hin' : NamedIn NA BA NR Γ Sg (Function.update C ⟨Lb, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)))
        (A.set ρ.region (.started (famDescUpdate DD Θ G ρ.region ρ.path Lb)))
        (N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) U := by
      refine hin.to (fun a ha => ?_) (fun R hR => ?_)
      · rcases ha with h | h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · rcases CEnv.atoms_update h with h | h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · rw [h]; exact Or.inr hLb
          · simp only [LocExpr.locs, locAtoms, List.map_cons, List.map_nil, List.mem_singleton] at h
            rw [h]; exact Or.inr hL'.1
        · rcases AEnv.atoms_set hF famDescUpdate_values h with h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hLb
        · rcases LocSet.atoms_union h with h | ⟨m, hm, rfl⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · rw [hm.1]; exact Or.inr hLb
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · rcases hR with ((((((h | h) | h) | h) | h) | h) | h)
        · exact Or.inl (InputRegions.inΓ h)
        · exact Or.inl (InputRegions.inSg h)
        · rcases CEnv.regions_update h with h | h | h | h
          · exact Or.inl (InputRegions.inC h)
          · rw [h]; exact Or.inr hρ
          · simp only [LocExpr.locs, locRegions, List.map_cons, List.map_nil, List.mem_singleton] at h
            rw [h]; exact Or.inr hL'.2
          · simp [LocExpr.bareRegions] at h
        · rcases AEnv.regionsOcc_set_of h with h | h
          · exact Or.inl (InputRegions.inA h)
          · rw [Set.mem_singleton_iff.1 h]; exact Or.inr hρ
        · rcases LocSet.regions_union h with h | ⟨m, hm, rfl⟩
          · exact Or.inl (InputRegions.inN h)
          · rw [hm.2.1]; exact Or.inr hρ
        · exact Or.inl (InputRegions.inU h)
        · simp at h
    have h' := ih hcc hbare (fun a h => hB a (Or.inr h)) hin'
    simp only [Expr.locs, List.mem_cons, List.mem_append, LocExpr.locs, List.not_mem_nil,
      or_false] at hl'
    rcases hl' with (rfl | rfl | h) | rfl
    · exact ⟨hLb, hρ⟩
    · exact hL'
    · exact h' l' (Or.inl h)
    · exact h' _ (Or.inr rfl)
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' G hK hR hτ hn hl₀ hfac htags hafter hNd hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hcc hbare hB hin l' hl'
    have hmf := numFactored_le τs τ
    have hval : ∀ v ∈ vs, ∀ m ∈ v.locs, LocNamed NA BA NR m := by
      intro v hv m hm
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      have hk' : vs[k] = vs.getD k (.var ⟨0⟩) := by simp [List.getD_eq_getElem?_getD, hk]
      by_cases hkm : k < numFactored τs τ
      · exact (Dfac ⟨k, hkm⟩).val_named rfl hin m (Or.inl (by rw [← hk']; exact hm))
      · have hk2 : k - numFactored τs τ < τs.length - numFactored τs τ := by omega
        have := (Dself ⟨k - numFactored τs τ, hk2⟩).val_named rfl hin m (Or.inl (by
          simp only [Expr.locs]
          have : numFactored τs τ + (k - numFactored τs τ) = k := by omega
          rw [this, ← hk']; exact hm))
        exact this
    simp only [Expr.locs, List.mem_cons, List.mem_flatMap] at hl'
    rcases hl' with (rfl | ⟨v, hv, hm⟩) | rfl
    · exact hin.n hNd
    · exact hval v hv l' hm
    · exact hin.n hNd
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ih hcc hbare hB hin l' hl'
    have hlo := hin.n hN
    simp only [Expr.locs, List.mem_append, List.mem_flatMap] at hl'
    rcases hl' with (h | ⟨v, hv, hm⟩) | rfl
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
      by_cases hkn : k < vs.length
      · have := (Dargs ⟨k, hkn⟩).val_named rfl hin _ (Or.inr rfl)
        simpa [List.getD_eq_getElem?_getD, hk] using this
      · have hkeq : k = vs.length := by omega
        subst hkeq
        rw [List.getElem?_eq_getElem hk] at hout
        rw [Option.some.inj hout]; exact hlo
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      exact (Dargs ⟨k, hk⟩).val_named rfl hin l' (Or.inl hm)
    · exact hlo
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc hbare
    simp [Expr.bareRegions] at hbare

end SoCal

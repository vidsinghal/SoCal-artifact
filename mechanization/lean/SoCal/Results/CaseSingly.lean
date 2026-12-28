/-
lem:preservation-ca, item rp:singly: the D-Case reduct (the selected clause's
body, its binders' atoms renamed to fresh ones and its variables replaced by
location values) keeps global binder uniqueness and scope discipline.
-/
import SoCal.Results.CaseTyping
import SoCal.Results.SubstVSyntax
import SoCal.Results.RegionBinders
import SoCal.Results.FreshenScope
import SoCal.Results.PreservationLR

namespace SoCal

section MapAtomFull
variable (g : Atom → Atom)

mutual
theorem Expr.ab_mapAtom : ∀ e : Expr,
    (e.mapLocs (Loc.mapAtom g) id).atomBinders =
      e.atomBinders.map (fun p => (g p.1, p.2.mapLocs (Loc.mapAtom g) id))
  | .val v => rfl
  | .app _ ls vs => rfl
  | .datacon _ l vs => rfl
  | .letE x t e₁ e₂ => by
    simp [Expr.mapLocs, Expr.atomBinders, Expr.ab_mapAtom e₁, Expr.ab_mapAtom e₂]
  | .letloc l le e => by
    simp [Expr.mapLocs, Expr.atomBinders, Expr.ab_mapAtom e, Loc.mapAtom]
  | .letregion R τ e => by simp [Expr.mapLocs, Expr.atomBinders, Expr.ab_mapAtom e]
  | .case v ps => by simp [Expr.mapLocs, Expr.atomBinders, Pat.listAb_mapAtom ps]
theorem Pat.listAb_mapAtom : ∀ ps : List Pat,
    Pat.listAtomBinders (Pat.listMapLocs (Loc.mapAtom g) id ps) =
      (Pat.listAtomBinders ps).map (fun p => (g p.1, p.2.mapLocs (Loc.mapAtom g) id))
  | [] => rfl
  | .mk K bs e :: ps => by
    simp [Pat.listMapLocs, Pat.mapLocs, Pat.listAtomBinders, Pat.atomBinders, Expr.ab_mapAtom e,
      Pat.listAb_mapAtom ps, LTy.mapLoc, Loc.mapAtom, Function.comp_def]
end

theorem Expr.regions_mapAtom (e : Expr) : (e.mapLocs (Loc.mapAtom g) id).regions = e.regions := by
  simp only [Expr.regions, Expr.locs_mapLocs', Expr.bare_mapLocs', locRegions, List.map_map, List.map_id]
  rfl

end MapAtomFull

/-- Counting under a map injective at the counted element. -/
theorem List.count_map_of_inj_at {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (l : List α)
    (b : α) (h : ∀ x ∈ l, f x = f b → x = b) : (l.map f).count (f b) = l.count b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.count_cons]
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    congr 1
    by_cases hx : x = b
    · subst hx; simp
    · have : f x ≠ f b := fun he => hx (h x List.mem_cons_self he)
      simp [hx, this]

/-- The selected clause's body's locations are a sublist of the redex's. -/
theorem case_body_listLocs_sublist {pats : List Pat} {K : Con} {bs : List (Var × LTy)} {e : Expr}
    (h : Pat.mk K bs e ∈ pats) : e.locs.Sublist (Pat.listLocs pats) := by
  induction pats with
  | nil => simp at h
  | cons p ps ih =>
    simp only [Pat.listLocs]
    rcases List.mem_cons.1 h with rfl | h
    · exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    · exact (ih h).trans (List.sublist_append_right _ _)

theorem case_body_locs_sublist {v : Val} {pats : List Pat} {K : Con} {bs : List (Var × LTy)} {e : Expr}
    (h : Pat.mk K bs e ∈ pats) : e.locs.Sublist (Expr.case v pats).locs := by
  simp only [Expr.locs]
  refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
  induction pats with
  | nil => simp at h
  | cons p ps ih =>
    simp only [Pat.listLocs]
    rcases List.mem_cons.1 h with rfl | h
    · exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    · exact (ih h).trans (List.sublist_append_right _ _)

theorem case_body_bare_sublist {v : Val} {pats : List Pat} {K : Con} {bs : List (Var × LTy)} {e : Expr}
    (h : Pat.mk K bs e ∈ pats) : e.bareRegions.Sublist (Expr.case v pats).bareRegions := by
  simp only [Expr.bareRegions]
  induction pats with
  | nil => simp at h
  | cons p ps ih =>
    simp only [Pat.listBareRegions]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

theorem Expr.count_atomBinder_le : ∀ (e : Expr) (a : Atom) (b : Expr), (a, b) ∈ e.atomBinders →
    ∀ x, b.atoms.count x ≤ e.atoms.count x := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ a b, (a, b) ∈ p.atomBinders →
      ∀ x, b.atoms.count x ≤ (locAtoms p.locs).count x)
    (motive_3 := fun ps => ∀ a b, (a, b) ∈ Pat.listAtomBinders ps →
      ∀ x, b.atoms.count x ≤ (locAtoms (Pat.listLocs ps)).count x) with
  | val v => intro a b h; simp [Expr.atomBinders] at h
  | app f ls vs => intro a b h; simp [Expr.atomBinders] at h
  | datacon K l vs => intro a b h; simp [Expr.atomBinders] at h
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro a b h y
    simp only [Expr.atomBinders, List.mem_append] at h
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append,
      List.count_append, List.count_cons] at ih₁ ih₂ ⊢
    rcases h with h | h
    · have := ih₁ a b h y; split_ifs <;> omega
    · have := ih₂ a b h y; split_ifs <;> omega
  | letloc l le e ih =>
    intro a b h y
    simp only [Expr.atomBinders, List.mem_cons, Prod.mk.injEq] at h
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append,
      List.count_append, List.count_cons] at ih ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · omega
    · have := ih a b h y; split_ifs <;> omega
  | letregion R τ e ih =>
    intro a b h y
    simp only [Expr.atomBinders] at h
    simp only [Expr.atoms, Expr.locs] at ih ⊢
    exact ih a b h y
  | case v ps ih =>
    intro a b h y
    simp only [Expr.atomBinders] at h
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.count_append] at ih ⊢
    have := ih a b h y; omega
  | mk K bs e ih =>
    rename_i a b h y
    simp only [Pat.atomBinders, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    simp only [Pat.locs, locAtoms, List.map_append, List.count_append, Expr.atoms] at ih ⊢
    rcases h with ⟨b', hb', rfl, rfl⟩ | h
    · omega
    · have := ih a b h y; omega
  | nil => rename_i a b h y; simp [Pat.listAtomBinders] at h
  | cons p ps ihp ihps =>
    rename_i a b h y
    simp only [Pat.listAtomBinders, List.mem_append] at h
    simp only [Pat.listLocs, locAtoms, List.map_append, List.count_append] at ihp ihps ⊢
    rcases h with h | h
    · have := ihp a b h y; omega
    · have := ihps a b h y; omega

theorem Pat.ab_mem_list {p : Pat} : ∀ {ps : List Pat}, p ∈ ps → ∀ x ∈ p.atomBinders, x ∈ Pat.listAtomBinders ps
  | q :: ps, h, x, hx => by
    simp only [Pat.listAtomBinders, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hx
    · exact Or.inr (Pat.ab_mem_list h x hx)

theorem Pat.rb_mem_list {p : Pat} : ∀ {ps : List Pat}, p ∈ ps → ∀ x ∈ p.regionBinders, x ∈ Pat.listRegionBinders ps
  | q :: ps, h, x, hx => by
    simp only [Pat.listRegionBinders, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hx
    · exact Or.inr (Pat.rb_mem_list h x hx)

theorem sublist_count_le {α : Type} [DecidableEq α] {l₁ l₂ : List α} (h : l₁.Sublist l₂) (x : α) :
    l₁.count x ≤ l₂.count x := h.count_le x

theorem Atom.renameVec_fix {ps : List (Atom × Atom)} {a : Atom} (h : a ∉ ps.map Prod.fst) :
    Atom.renameVec ps a = a := by
  unfold Atom.renameVec
  rw [show ps.find? (fun p => decide (p.1 = a)) = none from List.find?_eq_none.2 fun p hp he => h
    (List.mem_map.2 ⟨p, hp, by simpa using he⟩)]

theorem Atom.renameVec_mem {ps : List (Atom × Atom)} {a : Atom} (h : a ∈ ps.map Prod.fst) :
    Atom.renameVec ps a ∈ ps.map Prod.snd := by
  unfold Atom.renameVec
  cases hf : ps.find? (fun p => decide (p.1 = a)) with
  | none =>
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact absurd (List.find?_eq_none.1 hf p hp) (by simp)
  | some p => exact List.mem_map.2 ⟨p, List.mem_of_find?_eq_some hf, rfl⟩

theorem Pat.rb_sublist_list {p : Pat} : ∀ {ps : List Pat}, p ∈ ps →
    (p.regionBinders.map Prod.fst).Sublist ((Pat.listRegionBinders ps).map Prod.fst)
  | q :: ps, h => by
    simp only [Pat.listRegionBinders, List.map_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (Pat.rb_sublist_list h).trans (List.sublist_append_right _ _)

theorem FunDecl.boundAtoms_sub (fd : FunDecl) {a : Atom} (h : a ∈ fd.boundAtoms) : a ∈ fd.atoms := by
  simp only [FunDecl.boundAtoms, List.mem_append, List.mem_map] at h
  simp only [FunDecl.atoms, locAtoms, List.map_append, List.mem_append, List.mem_map]
  rcases h with ⟨q, hq, rfl⟩ | ⟨ab, hab, rfl⟩
  · exact Or.inl ⟨Loc.root q.1 q.2, by simp [Scheme.locs]; exact Or.inl ⟨q.1, q.2, hq, rfl⟩, rfl⟩
  · obtain ⟨l, hl, he⟩ := List.mem_map.1 (Expr.atomBinders_sub _ _ _ hab)
    exact Or.inr ⟨l, hl, he⟩

/-- lem:preservation-ca, item rp:singly: the reduct keeps global binder
uniqueness and scope discipline. The renaming fixes every binder of the body
(each fresh for the pattern's binders) and sends the pattern's binders to atoms
the redex and the declarations do not name; the substitution brings location
values on those atoms at the scrutinee's region. Counts in the body are pinned
between the binder's own lower bound and the redex's count. -/
theorem SinglyBound.caseReduct {ls : Loc} {pats : List Pat} {K : Con} {bs : List (Var × LTy)} {eκ : Expr}
    (hmem : Pat.mk K bs eκ ∈ pats) {FD : List FunDecl} {L : Atom} {R : Region}
    (hsb : SinglyBound (.case (.locval ls) pats) FD L R) {Lfs : List Atom}
    (hLfs : Lfs.length = bs.length)
    (hfr : ∀ a ∈ Lfs, a ∉ (Expr.case (.locval ls) pats).atoms ∧ a ∉ funsAtoms FD)
    (s : Var → Option Val) (hs : ∀ l ∈ ValLocs s, l.atom ∈ Lfs ∧ l.pos.region = ls.pos.region) :
    SinglyBound ((eκ.mapLocs (Loc.mapAtom (Atom.renameVec ((bs.map (·.2.loc.atom)).zip Lfs))) id).substV s)
      FD L R := by
  set Ls := bs.map (·.2.loc.atom) with hLsdef
  set g := Atom.renameVec (Ls.zip Lfs) with hgdef
  obtain ⟨hna, hnr, hsa, hsr, hdecl⟩ := hsb
  have hlen : Ls.length = Lfs.length := by simp [Ls, hLfs]
  have hzfst : (Ls.zip Lfs).map Prod.fst = Ls := List.map_fst_zip (le_of_eq hlen)
  have hzsnd : (Ls.zip Lfs).map Prod.snd = Lfs := List.map_snd_zip (le_of_eq hlen.symm)
  have hsubA : (Ls ++ eκ.atomBinders.map Prod.fst).Sublist
      ((Expr.case (.locval ls) pats).atomBinders.map Prod.fst) := by
    have := Pat.atomBinders_sublist_list hmem
    simpa [Expr.atomBinders, Pat.atomBinders, List.map_append, List.map_map, Ls, Function.comp_def]
      using this
  have hndA := (List.nodup_append.1 (List.nodup_append.1 hna).1).1
  have hdisj : ∀ a ∈ eκ.atomBinders.map Prod.fst, a ∉ Ls := fun a ha hL =>
    (List.nodup_append.1 (hndA.sublist hsubA)).2.2 a hL a ha rfl
  have hgfix : ∀ a ∉ Ls, g a = a := fun a ha => Atom.renameVec_fix (by rwa [hzfst])
  have hgLs : ∀ a ∈ Ls, g a ∈ Lfs := fun a ha => by
    have := Atom.renameVec_mem (ps := Ls.zip Lfs) (a := a) (by rwa [hzfst]); rwa [hzsnd] at this
  have hlocsW := case_body_locs_sublist (v := .locval ls) hmem
  have hbareW := case_body_bare_sublist (v := .locval ls) hmem
  have hatomsW : ∀ a ∈ eκ.atoms, a ∈ (Expr.case (.locval ls) pats).atoms := fun a ha => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha; exact List.mem_map.2 ⟨l, hlocsW.subset hl, rfl⟩
  have hcountW : ∀ a, eκ.atoms.count a ≤ (Expr.case (.locval ls) pats).atoms.count a := fun a => by
    simpa [Expr.atoms, locAtoms] using (hlocsW.map (fun l : Loc => l.atom)).count_le a
  have hcountWR : ∀ r, eκ.regions.count r + (if ls.pos.region = r then 1 else 0) ≤
      (Expr.case (.locval ls) pats).regions.count r := by
    intro r
    have h₁ := ((case_body_listLocs_sublist hmem).map (fun l : Loc => l.pos.region)).count_le r
    have h₂ := (case_body_bare_sublist (v := .locval ls) hmem).count_le r
    simp only [Expr.regions, locRegions, Expr.locs, Expr.bareRegions, Val.locs, List.map_append,
      List.count_append, List.map_cons, List.map_nil, List.count_cons, List.count_nil,
      beq_iff_eq] at h₁ h₂ ⊢
    split_ifs <;> omega
  have hcount : ∀ (e : Expr) (s' : Var → Option Val), ValLocs s' ⊆ ValLocs s →
      ∀ a, a ∉ Ls → a ∉ Lfs → ((e.mapLocs (Loc.mapAtom g) id).substV s').atoms.count a = e.atoms.count a := by
    intro e s' hs' a haL haF
    rw [Expr.atoms_count, Expr.count_substV (·.atom) a _ s' (fun l hl hla => haF (hla ▸ (hs l (hs' hl)).1)),
      ← Expr.atoms_count, Expr.atoms_mapAtom]
    conv_lhs => rw [← hgfix a haL]
    refine List.count_map_of_inj_at g e.atoms a fun x _ hgx => ?_
    by_cases hxL : x ∈ Ls
    · exact absurd (hgx ▸ hgLs x hxL) (by rw [hgfix a haL]; exact haF)
    · rwa [hgfix x hxL, hgfix a haL] at hgx
  have hcountR : ∀ (e : Expr) (s' : Var → Option Val), ValLocs s' ⊆ ValLocs s → ∀ r, r ≠ ls.pos.region →
      ((e.mapLocs (Loc.mapAtom g) id).substV s').regions.count r = e.regions.count r := by
    intro e s' hs' r hr
    rw [Expr.regions_count, Expr.count_substV (·.pos.region) r _ s'
      (fun l hl hlr => hr (hlr ▸ (hs l (hs' hl)).2)), Expr.bareRegions_substV, ← Expr.regions_count,
      Expr.regions_mapAtom]
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · -- atom uniqueness: the body's binders, a part of the redex's
    rw [Expr.abFst_substV, Expr.binders_mapAtom, List.map_congr_left (g := id) fun a ha =>
      hgfix a (hdisj a ha), List.map_id]
    exact hna.sublist ((((List.sublist_append_right _ _).trans hsubA).append (List.Sublist.refl _)).append
      (List.Sublist.refl _))
  · -- region uniqueness
    rw [Expr.rb_substV, Expr.regionBinders_mapLocs' (Loc.mapAtom g) id eκ, List.map_map]
    have hsubR : (eκ.regionBinders.map Prod.fst).Sublist
        ((Expr.case (.locval ls) pats).regionBinders.map Prod.fst) := by
      have := Pat.rb_sublist_list hmem
      simpa [Expr.regionBinders, Pat.regionBinders] using this
    have hsubR' : (eκ.regionBinders.map (fun x => (Prod.fst ∘ Prod.map id (Expr.mapLocs (Loc.mapAtom g) id)) x)).Sublist
        ((Expr.case (.locval ls) pats).regionBinders.map Prod.fst) := by
      simpa [Function.comp_def] using hsubR
    exact hnr.sublist ((hsubR'.append (List.Sublist.refl _)).append (List.Sublist.refl _))
  · -- atom scope
    intro ab hab
    obtain ⟨ab₁, h₁, s', hs', he₁, he₂⟩ := Expr.ab_substV _ s ab hab
    rw [Expr.ab_mapAtom] at h₁
    obtain ⟨⟨a, body⟩, hb, rfl⟩ := List.mem_map.1 h₁
    have haL : a ∉ Ls := hdisj a (List.mem_map.2 ⟨_, hb, rfl⟩)
    have haF : a ∉ Lfs := fun h => (hfr a h).1 (hatomsW a (Expr.mem_atoms_of_binder hb))
    simp only at he₁ he₂
    rw [he₁, he₂, hgfix a haL, hcount eκ s (fun _ h => h) a haL haF, hcount body s' hs' a haL haF]
    have hw := hsa (a, body) (by
      simp only [Expr.atomBinders]
      exact Pat.ab_mem_list hmem _ (by simp only [Pat.atomBinders, List.mem_append]; exact Or.inr hb))
    have hlo := Expr.count_atomBinder eκ a body hb
    have hup := hcountW a
    simp only at hw
    omega
  · -- region scope
    intro rb hrb
    obtain ⟨rb₁, h₁, s', hs', he₁, he₂⟩ := Expr.rbody_substV _ s rb hrb
    rw [Expr.regionBinders_mapLocs'] at h₁
    obtain ⟨⟨r, body⟩, hb, rfl⟩ := List.mem_map.1 h₁
    have hw := hsr (r, body) (by
      simp only [Expr.regionBinders]
      exact Pat.rb_mem_list hmem _ (by simpa [Pat.regionBinders] using hb))
    have hlo := Expr.count_regionBinder eκ r body hb
    have hup := hcountWR r
    simp only at hw
    have hr : r ≠ ls.pos.region := by
      intro he; subst he; simp only [ite_true] at hup; omega
    simp only [id] at he₁ he₂
    rw [he₁, he₂, hcountR eκ s (fun _ h => h) r hr, hcountR body s' hs' r hr]
    simp only [show ¬ (ls.pos.region = r) from fun h => hr h.symm, ite_false] at hup
    omega
  · -- declaration scope
    obtain ⟨hA, hR, hBA, hBR⟩ := hdecl i hi
    refine ⟨fun a ha => ⟨fun hm => ?_, (hA a ha).2⟩, fun r hr => ⟨fun hm => ?_, (hR r hr).2⟩, hBA, hBR⟩
    · have haFD : a ∈ funsAtoms FD :=
        List.mem_flatMap.2 ⟨FD[i], List.getElem_mem hi, FunDecl.boundAtoms_sub _ ha⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hm
      rcases Expr.locs_substV_sub _ s l hl with hl | hl
      · rw [Expr.locs_mapLocs'] at hl
        obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
        by_cases hL : l₀.atom ∈ Ls
        · exact (hfr _ (hgLs _ hL)).2 haFD
        · have : (Loc.mapAtom g l₀).atom = l₀.atom := by simp [Loc.mapAtom, hgfix _ hL]
          exact (hA _ ha).1 (this ▸ hatomsW _ (List.mem_map.2 ⟨l₀, hl₀, rfl⟩))
      · exact (hfr _ (hs l hl).1).2 haFD
    · have hW : r ∈ (Expr.case (.locval ls) pats).regions := by
        simp only [Expr.regions, List.mem_append, locRegions, List.mem_map] at hm ⊢
        rcases hm with ⟨l, hl, rfl⟩ | hm
        · rcases Expr.locs_substV_sub _ s l hl with hl | hl
          · rw [Expr.locs_mapLocs'] at hl
            obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
            exact Or.inl ⟨l₀, hlocsW.subset hl₀, rfl⟩
          · exact Or.inl ⟨ls, by simp [Expr.locs, Val.locs], (hs l hl).2.symm⟩
        · rw [Expr.bareRegions_substV, Expr.bare_mapLocs', List.map_id] at hm
          exact Or.inr (hbareW.subset hm)
      exact (hR r hr).1 hW

end SoCal

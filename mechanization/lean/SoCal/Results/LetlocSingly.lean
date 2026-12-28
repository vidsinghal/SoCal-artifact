/-
Binder discipline carried across a `letloc` contraction: the continuation with
the bound atom renamed to a fresh one (items rp:singly of the four `letloc`
cases).
-/
import SoCal.Results.CaseSingly

namespace SoCal

/-- The continuation of `letloc L^ρ = le in e`, its atom `L` renamed to `L_f`
fresh for the whole term and the declarations, keeps global binder uniqueness
and scope discipline. `e`'s binders are not `L` (uniqueness), so the renaming
fixes them; their counts in `e` are pinned between the binder's own lower
bound and the redex's count. -/
theorem SinglyBound.letlocRename {L : Atom} {ρ : Pos} {le : LocExpr} {e : Expr} {FD : List FunDecl}
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound (.letloc ⟨L, ρ⟩ le e) FD L₀ R₀) {Lf : Atom}
    (hLe : Lf ∉ (Expr.letloc ⟨L, ρ⟩ le e).atoms) (hLFD : Lf ∉ funsAtoms FD) :
    SinglyBound (AtomRen.expr L Lf e) FD L₀ R₀ := by
  obtain ⟨hna, hnr, hsa, hsr, hdecl⟩ := hsb
  set g := Atom.rename L Lf with hg
  have hex : AtomRen.expr L Lf e = e.mapLocs (Loc.mapAtom g) id := rfl
  rw [hex]
  have hnd := (List.nodup_append.1 (List.nodup_append.1 hna).1).1
  simp only [Expr.atomBinders, List.map_cons, List.nodup_cons] at hnd
  have hLb : ∀ a ∈ e.atomBinders.map Prod.fst, a ≠ L := fun a ha he => hnd.1 (he ▸ ha)
  have hgfix : ∀ a, a ≠ L → g a = a := fun a ha => by simp [g, Atom.rename, ha]
  have hlocs : ∀ l ∈ e.locs, l ∈ (Expr.letloc ⟨L, ρ⟩ le e).locs := fun l hl => by
    simp only [Expr.locs]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hl)
  have hatomsW : ∀ a ∈ e.atoms, a ∈ (Expr.letloc ⟨L, ρ⟩ le e).atoms := fun a ha => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha; exact List.mem_map.2 ⟨l, hlocs l hl, rfl⟩
  have hcountW : ∀ a, e.atoms.count a ≤ (Expr.letloc ⟨L, ρ⟩ le e).atoms.count a := fun a => by
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.count_cons,
      List.count_append]
    split_ifs <;> omega
  have hcountWR : ∀ r, e.regions.count r ≤ (Expr.letloc ⟨L, ρ⟩ le e).regions.count r := fun r => by
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.count_cons, List.count_append]
    split_ifs <;> omega
  have hcount : ∀ (b : Expr) (a : Atom), a ≠ L → a ≠ Lf →
      (b.mapLocs (Loc.mapAtom g) id).atoms.count a = b.atoms.count a := by
    intro b a haL haF
    rw [Expr.atoms_mapAtom]
    conv_lhs => rw [← hgfix a haL]
    refine List.count_map_of_inj_at g b.atoms a fun x _ hgx => ?_
    by_cases hx : x = L
    · subst hx; simp [g, Atom.rename, hgfix a haL] at hgx; exact absurd hgx.symm haF
    · rwa [hgfix x hx, hgfix a haL] at hgx
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · -- uniqueness of atom binders: `e`'s, fixed by the renaming, among the redex's
    rw [Expr.binders_mapAtom, List.map_congr_left (g := id) fun a ha => hgfix a (hLb a ha), List.map_id]
    refine hna.sublist ((List.Sublist.append ?_ (List.Sublist.refl _)).append (List.Sublist.refl _))
    simp only [Expr.atomBinders, List.map_cons]
    exact List.sublist_cons_self _ _
  · -- uniqueness of region binders: the same list
    rw [Expr.regionBinders_mapLocs', List.map_map]
    simpa [Expr.regionBinders, Function.comp_def] using hnr
  · -- atom scope
    intro ab hab
    rw [Expr.ab_mapAtom] at hab
    obtain ⟨⟨a, body⟩, hb, rfl⟩ := List.mem_map.1 hab
    have haL : a ≠ L := hLb a (List.mem_map.2 ⟨_, hb, rfl⟩)
    have haF : a ≠ Lf := fun he => hLe (he ▸ hatomsW a (Expr.mem_atoms_of_binder hb))
    simp only
    rw [hgfix a haL, hcount e a haL haF, hcount body a haL haF]
    have hw := hsa (a, body) (List.mem_cons_of_mem _ hb)
    have hlo := Expr.count_atomBinder e a body hb
    have hup := hcountW a
    simp only at hw
    omega
  · -- region scope
    intro rb hrb
    rw [Expr.regionBinders_mapLocs'] at hrb
    obtain ⟨⟨r, body⟩, hb, rfl⟩ := List.mem_map.1 hrb
    simp only [id]
    rw [Expr.regions_mapAtom, Expr.regions_mapAtom]
    have hw := hsr (r, body) (by simpa [Expr.regionBinders] using hb)
    have hlo := Expr.count_regionBinder e r body hb
    have hup := hcountWR r
    simp only at hw
    omega
  · -- declaration scope
    obtain ⟨hA, hR, hBA, hBR⟩ := hdecl i hi
    refine ⟨fun a ha => ⟨fun hm => ?_, (hA a ha).2⟩, fun r hr => ⟨fun hm => ?_, (hR r hr).2⟩, hBA, hBR⟩
    · rw [Expr.atoms_mapAtom] at hm
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 hm
      by_cases h₀ : a₀ = L
      · subst h₀
        simp only [g, Atom.rename, ite_true] at ha
        exact hLFD (List.mem_flatMap.2 ⟨FD[i], List.getElem_mem hi, FunDecl.boundAtoms_sub _ ha⟩)
      · rw [hgfix a₀ h₀] at ha
        exact (hA a₀ ha).1 (hatomsW a₀ ha₀)
    · rw [Expr.regions_mapAtom] at hm
      refine (hR r hr).1 ?_
      simp only [Expr.regions, List.mem_append, locRegions, List.mem_map] at hm ⊢
      rcases hm with ⟨l, hl, rfl⟩ | hm
      · exact Or.inl ⟨l, hlocs l hl, rfl⟩
      · exact Or.inr (by simp [Expr.bareRegions, hm])

end SoCal

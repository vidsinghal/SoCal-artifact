/-
The call location substitution of D-App, `σ = ⟨quant, locs⟩`, read at a call
whose scheme quantifies pairwise distinct atoms and whose location vector
satisfies T-App's consistency premise: its target at a quantified region is
the position every root at that region is sent to, and its atom map sends each
quantified atom at its own region to the corresponding actual atom and fixes
every other atom.
-/
import SoCal.Results.ApChain

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

namespace LocSubst

theorem mem_pairs_iff {σ : LocSubst} {x : (Atom × Region) × Loc} (hlen : σ.roots.length = σ.targets.length) :
    x ∈ σ.pairs ↔ ∃ k, ∃ (h : k < σ.roots.length), x = (σ.roots[k], σ.targets[k]'(hlen ▸ h)) := by
  simp only [pairs]
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_zip] at hk
    exact ⟨k, by omega, by simp⟩
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp [List.length_zip]; omega, by simp⟩

/-- Under consistency, the target at a quantified region is the position of any
root there. -/
theorem targetPos_of {σ : LocSubst} (hlen : σ.roots.length = σ.targets.length)
    (hcons : ∀ i j (hi : i < σ.roots.length) (hj : j < σ.roots.length),
      σ.roots[i].2 = σ.roots[j].2 → (σ.targets[i]'(hlen ▸ hi)).pos = (σ.targets[j]'(hlen ▸ hj)).pos)
    {k : ℕ} (hk : k < σ.roots.length) :
    σ.targetPos σ.roots[k].2 = some (σ.targets[k]'(hlen ▸ hk)).pos := by
  simp only [targetPos]
  have hex : ∃ x ∈ σ.pairs, x.1.2 = σ.roots[k].2 :=
    ⟨_, (mem_pairs_iff hlen).2 ⟨k, hk, rfl⟩, rfl⟩
  obtain ⟨x₀, hx₀, hx₀e⟩ := hex
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨x₀, hx₀, by simp [hx₀e]⟩ : (σ.pairs.find? fun p => p.1.2 = σ.roots[k].2).isSome)
  rw [hx]
  have hmem := List.mem_of_find?_eq_some hx
  have hp : x.1.2 = σ.roots[k].2 := by simpa using List.find?_some hx
  obtain ⟨j, hj, rfl⟩ := (mem_pairs_iff hlen).1 hmem
  simp only [Option.map_some, Option.some.injEq]
  exact hcons j k hj hk hp

/-- A region no root stands at has no target. -/
theorem targetPos_none {σ : LocSubst} {R : Region} (h : ¬ σ.IsDomain R) : σ.targetPos R = none := by
  simp only [targetPos, Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx he
  simp only [decide_eq_true_eq] at he
  exact h ⟨x.1, List.of_mem_zip hx |>.1, he⟩

/-- Under distinct root atoms, the atom map at a root's region sends its atom to
its target's atom. -/
theorem atomMap_root {σ : LocSubst} (hlen : σ.roots.length = σ.targets.length)
    (hnd : (σ.roots.map Prod.fst).Nodup) {k : ℕ} (hk : k < σ.roots.length) :
    σ.atomMap σ.roots[k].2 σ.roots[k].1 = (σ.targets[k]'(hlen ▸ hk)).atom := by
  simp only [atomMap]
  have hsome : (σ.pairs.find? fun p => p.1 = (σ.roots[k].1, σ.roots[k].2)).isSome :=
    List.find?_isSome.2 ⟨_, (mem_pairs_iff hlen).2 ⟨k, hk, rfl⟩, by simp⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
  rw [hx]
  have hmem := List.mem_of_find?_eq_some hx
  have hp : x.1 = (σ.roots[k].1, σ.roots[k].2) := by simpa using List.find?_some hx
  obtain ⟨j, hj, rfl⟩ := (mem_pairs_iff hlen).1 hmem
  have hjk : j = k := by
    have h1 : (σ.roots.map Prod.fst)[j]'(by simpa using hj) = (σ.roots.map Prod.fst)[k]'(by simpa using hk) := by
      simp only [List.getElem_map]; exact congrArg Prod.fst hp
    exact (List.Nodup.getElem_inj_iff hnd).1 h1
  subst hjk; rfl

/-- The atom map fixes an atom that is no root's. -/
theorem atomMap_other {σ : LocSubst} {R : Region} {a : Atom} (h : a ∉ σ.roots.map Prod.fst) :
    σ.atomMap R a = a := by
  simp only [atomMap]
  have : (σ.pairs.find? fun p => p.1 = (a, R)) = none := by
    rw [List.find?_eq_none]
    intro x hx he
    simp only [decide_eq_true_eq] at he
    exact h (List.mem_map.2 ⟨x.1, (List.of_mem_zip hx).1, by rw [he]⟩)
  rw [this]

/-- The atom map at a region sends each atom to a root's target atom or fixes it. -/
theorem atomMap_cases (σ : LocSubst) (R : Region) (a : Atom) :
    σ.atomMap R a = a ∨ ∃ x ∈ σ.pairs, x.1 = (a, R) ∧ σ.atomMap R a = x.2.atom := by
  simp only [atomMap]
  cases hx : σ.pairs.find? (fun p => p.1 = (a, R)) with
  | none => exact Or.inl rfl
  | some x =>
    refine Or.inr ⟨x, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx, rfl⟩

end LocSubst

namespace LocSubst

theorem loc_pos' (σ : LocSubst) (l : Loc) : (σ.loc l).pos = σ.pos l.pos := by
  simp only [loc, pos]
  cases σ.targetPos l.pos.region <;> rfl

theorem pos_extend (σ : LocSubst) (ρ : Pos) (π : Path) : σ.pos (ρ.extend π) = (σ.pos ρ).extend π := by
  simp only [pos, Pos.extend]
  cases σ.targetPos ρ.region <;> simp [Pos.extend, List.append_assoc]

theorem loc_atom (σ : LocSubst) (l : Loc) :
    (σ.loc l).atom = l.atom ∨ (σ.loc l).atom = σ.atomMap l.pos.region l.atom := by
  simp only [loc]
  cases σ.targetPos l.pos.region
  · exact Or.inl rfl
  · exact Or.inr rfl

end LocSubst

/-- The call data a relocation for the parameter-only component reads. -/
structure CallData (DD : Decls) (Θ : Theta) where
  σ : LocSubst
  R : Region
  L : Atom
  lout : Loc
  hlen : σ.roots.length = σ.targets.length
  hnd : (σ.roots.map Prod.fst).Nodup
  hcons : ∀ i j (hi : i < σ.roots.length) (hj : j < σ.roots.length),
    σ.roots[i].2 = σ.roots[j].2 → (σ.targets[i]'(hlen ▸ hi)).pos = (σ.targets[j]'(hlen ▸ hj)).pos
  hres : (L, R) ∈ σ.roots
  hout : ∀ k (hk : k < σ.roots.length), σ.roots[k] = (L, R) → σ.targets[k]'(hlen ▸ hk) = lout
  hR'root : ∀ q ∈ σ.roots, q.2 ≠ lout.pos.region
  hL'root : lout.atom ∉ σ.roots.map Prod.fst
  htyp : ∀ k (hk : k < σ.roots.length), ∃ τk τ', Θ σ.roots[k].2 = some τk ∧
    Θ (σ.targets[k]'(hlen ▸ hk)).pos.region = some τ' ∧
    TypeAt DD τ' (σ.targets[k]'(hlen ▸ hk)).pos.path τk

namespace CallData
variable (c : CallData DD Θ)

/-- A parameter region: a quantified region other than the result region. -/
def IsPar (r : Region) : Prop := c.σ.IsDomain r ∧ r ≠ c.R

def unOut (a : Atom) : Atom := if a = c.lout.atom then c.L else a

open Classical in
noncomputable def f (l : Loc) : Loc :=
  if l.pos.region = c.lout.pos.region then ⟨c.σ.atomMap c.R (c.unOut l.atom), l.pos⟩
  else if c.IsPar l.pos.region then c.σ.loc l else l

open Classical in
noncomputable def g (ρ : Pos) : Pos := if c.IsPar ρ.region then c.σ.pos ρ else ρ

theorem not_par_R' : ¬ c.IsPar c.lout.pos.region := fun ⟨⟨q, hq, he⟩, _⟩ => c.hR'root q hq he

theorem atomMap_R_L : c.σ.atomMap c.R c.L = c.lout.atom := by
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem c.hres
  have := LocSubst.atomMap_root c.hlen c.hnd hk
  rw [he] at this; rw [this, c.hout k hk he]

theorem targetPos_dom {r : Region} (h : c.σ.IsDomain r) :
    ∃ k, ∃ hk : k < c.σ.roots.length, c.σ.roots[k].2 = r ∧
      c.σ.targetPos r = some (c.σ.targets[k]'(c.hlen ▸ hk)).pos := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
  exact ⟨k, hk, rfl, LocSubst.targetPos_of c.hlen c.hcons hk⟩

/-- The relocation of the parameter-only component. -/
noncomputable def reloc : Reloc DD Θ where
  f := c.f
  g := c.g
  MA := {a | a ∈ c.σ.roots.map Prod.fst}
  TA := {a | a ∈ c.σ.roots.map Prod.fst} ∪ {a | ∃ t ∈ c.σ.targets, t.atom = a}
  MR := {r | c.IsPar r}
  pos := by
    intro l
    simp only [f, g]
    by_cases h₁ : l.pos.region = c.lout.pos.region
    · rw [if_pos h₁, if_neg (h₁ ▸ c.not_par_R')]
    · rw [if_neg h₁]
      by_cases h₂ : c.IsPar l.pos.region
      · rw [if_pos h₂, if_pos h₂, LocSubst.loc_pos']
      · rw [if_neg h₂, if_neg h₂]
  ext := by
    intro ρ π
    simp only [g]
    by_cases h : c.IsPar ρ.region
    · rw [if_pos h, if_pos (show c.IsPar (ρ.extend π).region from h), LocSubst.pos_extend]
    · rw [if_neg h, if_neg (show ¬ c.IsPar (ρ.extend π).region from h)]
  fix := by
    intro l ha hr
    simp only [Set.mem_setOf_eq] at ha hr
    simp only [f]
    by_cases h₁ : l.pos.region = c.lout.pos.region
    · rw [if_pos h₁]
      by_cases hL : l.atom = c.lout.atom
      · simp only [unOut, if_pos hL, atomMap_R_L]; rw [← hL]
      · simp only [unOut, if_neg hL, LocSubst.atomMap_other ha]
    · rw [if_neg h₁, if_neg hr]
  fixPos := by
    intro ρ hr
    simp only [Set.mem_setOf_eq] at hr
    simp only [g, if_neg hr]
  atom := by
    intro l ha
    simp only [Set.mem_setOf_eq] at ha
    simp only [f]
    by_cases h₁ : l.pos.region = c.lout.pos.region
    · rw [if_pos h₁]
      by_cases hL : l.atom = c.lout.atom
      · simp only [unOut, if_pos hL, atomMap_R_L]; rw [hL]
      · simp only [unOut, if_neg hL, LocSubst.atomMap_other ha]
    · rw [if_neg h₁]
      split_ifs
      · rcases LocSubst.loc_atom c.σ l with h | h
        · exact h
        · rw [h, LocSubst.atomMap_other ha]
      · rfl
  tgt := by
    intro l ha
    simp only [Set.mem_setOf_eq] at ha
    have hcase : ∀ r, c.σ.atomMap r l.atom ∈ ({a | a ∈ c.σ.roots.map Prod.fst} ∪
        {a | ∃ t ∈ c.σ.targets, t.atom = a}) := by
      intro r
      rcases LocSubst.atomMap_cases c.σ r l.atom with h | ⟨x, hx, -, h⟩
      · rw [h]; exact Or.inl ha
      · rw [h]; exact Or.inr ⟨x.2, (List.of_mem_zip hx).2, rfl⟩
    simp only [f]
    by_cases h₁ : l.pos.region = c.lout.pos.region
    · rw [if_pos h₁]
      have hL : l.atom ≠ c.lout.atom := fun h => c.hL'root (h ▸ ha)
      simp only [unOut, if_neg hL]
      exact hcase c.R
    · rw [if_neg h₁]
      split_ifs
      · rcases LocSubst.loc_atom c.σ l with h | h
        · rw [h]; exact Or.inl ha
        · rw [h]; exact hcase _
      · exact Or.inl ha
  ty := by
    intro ρ τR τ hθ ht
    simp only [g]
    by_cases h : c.IsPar ρ.region
    · rw [if_pos h]
      obtain ⟨k, hk, hkr, htp⟩ := c.targetPos_dom h.1
      obtain ⟨τk, τ', hθk, hθ', htk⟩ := c.htyp k hk
      rw [hkr, hθ] at hθk; cases hθk
      simp only [LocSubst.pos, htp]
      exact ⟨τ', hθ', (htk.append ρ.path τ).2 ht⟩
    · rw [if_neg h]; exact ⟨τR, hθ, ht⟩

end CallData

/-! ### Binders and location maps -/

mutual
theorem Expr.ll_pb_perm : ∀ e : Expr, (e.llAtoms ++ e.pbAtoms).Perm (e.atomBinders.map Prod.fst)
  | .val _ => by simp [Expr.llAtoms, Expr.pbAtoms, Expr.atomBinders]
  | .app _ _ _ => by simp [Expr.llAtoms, Expr.pbAtoms, Expr.atomBinders]
  | .datacon _ _ _ => by simp [Expr.llAtoms, Expr.pbAtoms, Expr.atomBinders]
  | .letE _ _ e₁ e₂ => by
    simp only [Expr.llAtoms, Expr.pbAtoms, Expr.atomBinders, List.map_append]
    have h₁ := Expr.ll_pb_perm e₁
    have h₂ := Expr.ll_pb_perm e₂
    rw [List.perm_iff_count]; intro a
    have c₁ := List.perm_iff_count.1 h₁ a
    have c₂ := List.perm_iff_count.1 h₂ a
    simp only [List.count_append] at c₁ c₂ ⊢; omega
  | .letloc l _ e => by
    simp only [Expr.llAtoms, Expr.pbAtoms, Expr.atomBinders, List.map_cons, List.cons_append]
    exact (Expr.ll_pb_perm e).cons _
  | .letregion _ _ e => by simpa [Expr.llAtoms, Expr.pbAtoms, Expr.atomBinders] using Expr.ll_pb_perm e
  | .case _ ps => by
    simpa [Expr.llAtoms, Expr.pbAtoms, Expr.atomBinders] using Pat.ll_pb_perm ps
theorem Pat.ll_pb_perm : ∀ ps : List Pat,
    (Pat.listLlAtoms ps ++ Pat.listPbAtoms ps).Perm ((Pat.listAtomBinders ps).map Prod.fst)
  | [] => by simp [Pat.listLlAtoms, Pat.listPbAtoms, Pat.listAtomBinders]
  | .mk K bs e :: ps => by
    simp only [Pat.listLlAtoms, Pat.listPbAtoms, Pat.listAtomBinders, Pat.llAtoms, Pat.pbAtoms,
      Pat.atomBinders, List.map_append, List.map_map]
    have h₁ := Expr.ll_pb_perm e
    have h₂ := Pat.ll_pb_perm ps
    have hb : (bs.map fun b => b.2.loc.atom) = bs.map (Prod.fst ∘ fun b => (b.2.loc.atom, e)) := rfl
    rw [← hb]
    rw [List.perm_iff_count]; intro a
    have c₁ := List.perm_iff_count.1 h₁ a
    have c₂ := List.perm_iff_count.1 h₂ a
    simp only [List.count_append] at c₁ c₂ ⊢; omega
end

theorem Expr.ll_pb_disjoint {e : Expr} (hnd : (e.atomBinders.map Prod.fst).Nodup) :
    ∀ a ∈ e.llAtoms, a ∉ e.pbAtoms := by
  have h := (Expr.ll_pb_perm e).nodup_iff.2 hnd
  exact fun a ha hb => (List.nodup_append.1 h).2.2 a ha a hb rfl

theorem Expr.ll_sub {e : Expr} {a : Atom} (h : a ∈ e.llAtoms) : a ∈ e.atomBinders.map Prod.fst :=
  (Expr.ll_pb_perm e).subset (List.mem_append_left _ h)

theorem Expr.pb_sub {e : Expr} {a : Atom} (h : a ∈ e.pbAtoms) : a ∈ e.atomBinders.map Prod.fst :=
  (Expr.ll_pb_perm e).subset (List.mem_append_right _ h)

mutual
/-- A location map fixing the atoms of the binders' locations keeps the binders. -/
theorem Expr.abFst_mapLocs (f : Loc → Loc) (gr : Region → Region) :
    ∀ e : Expr, (∀ l ∈ e.locs, l.atom ∈ e.atomBinders.map Prod.fst → (f l).atom = l.atom) →
      (e.mapLocs f gr).atomBinders.map Prod.fst = e.atomBinders.map Prod.fst
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, h => by
    simp only [Expr.mapLocs, Expr.atomBinders, List.map_append]
    rw [Expr.abFst_mapLocs f gr e₁ (fun l hl ha => h l (by simp [Expr.locs, hl])
        (by simp only [Expr.atomBinders, List.map_append, List.mem_append]; exact Or.inl ha)),
      Expr.abFst_mapLocs f gr e₂ (fun l hl ha => h l (by simp [Expr.locs, hl])
        (by simp only [Expr.atomBinders, List.map_append, List.mem_append]; exact Or.inr ha))]
  | .letloc l le e, h => by
    simp only [Expr.mapLocs, Expr.atomBinders, List.map_cons]
    rw [h l (by simp [Expr.locs]) (by simp [Expr.atomBinders]),
      Expr.abFst_mapLocs f gr e (fun l' hl ha => h l' (by simp [Expr.locs, hl])
        (by simp only [Expr.atomBinders, List.map_cons, List.mem_cons]; exact Or.inr ha))]
  | .letregion R τ e, h => by
    simp only [Expr.mapLocs, Expr.atomBinders]
    exact Expr.abFst_mapLocs f gr e (fun l hl ha => h l (by simpa [Expr.locs] using hl)
      (by simpa [Expr.atomBinders] using ha))
  | .case v ps, h => by
    simp only [Expr.mapLocs, Expr.atomBinders]
    exact Pat.abFst_listMapLocs f gr ps (fun l hl ha => h l (by simp [Expr.locs, hl])
      (by simpa [Expr.atomBinders] using ha))
theorem Pat.abFst_listMapLocs (f : Loc → Loc) (gr : Region → Region) :
    ∀ ps : List Pat, (∀ l ∈ Pat.listLocs ps, l.atom ∈ (Pat.listAtomBinders ps).map Prod.fst →
      (f l).atom = l.atom) →
      (Pat.listAtomBinders (Pat.listMapLocs f gr ps)).map Prod.fst = (Pat.listAtomBinders ps).map Prod.fst
  | [], _ => rfl
  | .mk K bs e :: ps, h => by
    simp only [Pat.listMapLocs, Pat.mapLocs, Pat.listAtomBinders, Pat.atomBinders, List.map_append,
      List.map_map]
    have hbs : ∀ b ∈ bs, (f b.2.loc).atom = b.2.loc.atom := fun b hb =>
      h b.2.loc (by simp only [Pat.listLocs, Pat.locs, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨b, hb, rfl⟩))
        (by simp only [Pat.listAtomBinders, Pat.atomBinders, List.map_append, List.mem_append, List.map_map,
              List.mem_map]; exact Or.inl (Or.inl ⟨b, hb, rfl⟩))
    rw [Expr.abFst_mapLocs f gr e (fun l hl ha => h l
        (by simp only [Pat.listLocs, Pat.locs, List.mem_append]; exact Or.inl (Or.inr hl))
        (by simp only [Pat.listAtomBinders, Pat.atomBinders, List.map_append, List.mem_append]
            exact Or.inl (Or.inr ha))),
      Pat.abFst_listMapLocs f gr ps (fun l hl ha => h l
        (by simp only [Pat.listLocs, List.mem_append]; exact Or.inr hl)
        (by simp only [Pat.listAtomBinders, List.map_append, List.mem_append]; exact Or.inr ha))]
    have hm : bs.map (fun b => (f b.2.loc).atom) = bs.map (fun b => b.2.loc.atom) :=
      List.map_congr_left fun b hb => hbs b hb
    simp only [Function.comp_def, LTy.mapLoc]
    rw [hm]
end

mutual
theorem Expr.mapLocs_comp (f₁ f₂ : Loc → Loc) :
    ∀ e : Expr, (e.mapLocs f₁ id).mapLocs f₂ id = e.mapLocs (f₂ ∘ f₁) id
  | .val v => by cases v <;> rfl
  | .app _ ls vs => by
    simp only [Expr.mapLocs, List.map_map]
    congr 1; exact List.map_congr_left fun v _ => by cases v <;> rfl
  | .datacon _ l vs => by
    simp only [Expr.mapLocs, List.map_map]
    congr 1; exact List.map_congr_left fun v _ => by cases v <;> rfl
  | .letE x t e₁ e₂ => by
    simp only [Expr.mapLocs, Expr.mapLocs_comp f₁ f₂ e₁, Expr.mapLocs_comp f₁ f₂ e₂]; rfl
  | .letloc l le e => by
    simp only [Expr.mapLocs, Expr.mapLocs_comp f₁ f₂ e]
    congr 1; cases le <;> rfl
  | .letregion R τ e => by simp only [Expr.mapLocs, Expr.mapLocs_comp f₁ f₂ e]; rfl
  | .case v ps => by
    simp only [Expr.mapLocs, Pat.listMapLocs_comp f₁ f₂ ps]
    congr 1; cases v <;> rfl
theorem Pat.listMapLocs_comp (f₁ f₂ : Loc → Loc) :
    ∀ ps : List Pat, Pat.listMapLocs f₂ id (Pat.listMapLocs f₁ id ps) = Pat.listMapLocs (f₂ ∘ f₁) id ps
  | [] => rfl
  | .mk K bs e :: ps => by
    simp only [Pat.listMapLocs, Pat.mapLocs, Expr.mapLocs_comp f₁ f₂ e, Pat.listMapLocs_comp f₁ f₂ ps,
      List.map_map]
    rfl
end

mutual
theorem Expr.mapLocs_congr {f₁ f₂ : Loc → Loc} :
    ∀ e : Expr, (∀ l ∈ e.locs, f₁ l = f₂ l) → e.mapLocs f₁ id = e.mapLocs f₂ id
  | .val v, h => by cases v <;> simp_all [Expr.mapLocs, Expr.locs, Val.locs, Val.mapLocs]
  | .app _ ls vs, h => by
    simp only [Expr.mapLocs, Expr.locs, List.mem_append, List.mem_flatMap] at h ⊢
    congr 1
    · exact List.map_congr_left fun l hl => h l (Or.inl hl)
    · exact List.map_congr_left fun v hv => by
        cases v with
        | var _ => rfl
        | locval l => simp only [Val.mapLocs]; rw [h l (Or.inr ⟨_, hv, by simp [Val.locs]⟩)]
  | .datacon _ l vs, h => by
    simp only [Expr.mapLocs, Expr.locs, List.mem_cons, List.mem_flatMap] at h ⊢
    rw [h l (Or.inl rfl)]
    congr 1
    exact List.map_congr_left fun v hv => by
      cases v with
      | var _ => rfl
      | locval l => simp only [Val.mapLocs]; rw [h l (Or.inr ⟨_, hv, by simp [Val.locs]⟩)]
  | .letE x t e₁ e₂, h => by
    simp only [Expr.mapLocs, Expr.locs, List.mem_cons, List.mem_append] at h ⊢
    rw [Expr.mapLocs_congr e₁ fun l hl => h l (Or.inr (Or.inl hl)),
      Expr.mapLocs_congr e₂ fun l hl => h l (Or.inr (Or.inr hl))]
    simp [LTy.mapLoc, h t.loc (Or.inl rfl)]
  | .letloc l le e, h => by
    simp only [Expr.mapLocs, Expr.locs, List.mem_cons, List.mem_append] at h ⊢
    rw [Expr.mapLocs_congr e fun l hl => h l (Or.inr (Or.inr hl)), h l (Or.inl rfl)]
    congr 1
    cases le <;> simp_all [LocExpr.mapLocs, LocExpr.locs, LTy.mapLoc]
  | .letregion R τ e, h => by
    simp only [Expr.mapLocs, Expr.locs] at h ⊢
    rw [Expr.mapLocs_congr e h]
  | .case v ps, h => by
    simp only [Expr.mapLocs, Expr.locs, List.mem_append] at h ⊢
    rw [Pat.listMapLocs_congr ps fun l hl => h l (Or.inr hl)]
    congr 1
    cases v with
    | var _ => rfl
    | locval l => simp only [Val.mapLocs]; rw [h l (Or.inl (by simp [Val.locs]))]
theorem Pat.listMapLocs_congr {f₁ f₂ : Loc → Loc} :
    ∀ ps : List Pat, (∀ l ∈ Pat.listLocs ps, f₁ l = f₂ l) → Pat.listMapLocs f₁ id ps = Pat.listMapLocs f₂ id ps
  | [], _ => rfl
  | .mk K bs e :: ps, h => by
    simp only [Pat.listMapLocs, Pat.mapLocs, Pat.listLocs, Pat.locs, List.mem_append, List.mem_map] at h ⊢
    rw [Expr.mapLocs_congr e fun l hl => h l (Or.inl (Or.inr hl)),
      Pat.listMapLocs_congr ps fun l hl => h l (Or.inr hl)]
    congr 2
    exact List.map_congr_left fun b hb => by
      simp only [LTy.mapLoc]; rw [h b.2.loc (Or.inl (Or.inl ⟨b, hb, rfl⟩))]
end

end SoCal

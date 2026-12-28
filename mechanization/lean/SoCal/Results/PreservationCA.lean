/-
lem:preservation-ca (Preservation: D-Case), with its complete reduct package.
-/
import SoCal.Results.CaseSingly
import SoCal.Results.CaseGround
import SoCal.Results.StoreFresh
import SoCal.Results.AllocPosStep

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### The scrutinee and the selected clause -/

/-- At a T-Case node on a location value whose clause for `K` is selected,
with `K` declared in `τ`: the scrutinee is complete, stands at a position of
type `τ`, and every binder of the clause stands in the scrutinee's region
(T-Concrete-Loc, lem:located-coherent, item 1 of `⊢wfdecl`, T-Pattern). -/
theorem ca_facts (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {ls : Loc} {pats : List Pat} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .case (.locval ls) pats, t⟩)
    (hcc : D.ClauseComplete) {κ : ℕ} {K : Con} {bs : List (Var × LTy)} {eκ : Expr} {τ : Ty}
    {τs : List Ty} (hpat : pats[κ]? = some (.mk K bs eκ)) (hK : InCtors DD τ K τs) :
    ls ∈ Sg ∧ (∃ τR, Θ ls.pos.region = some τR ∧ TypeAt DD τR ls.pos.path τ) ∧
      ∀ b ∈ bs, b.2.loc.pos.region = ls.pos.region := by
  cases D with
  | tCase _ _ _ _ _ _ _ _ _ v τs'' ls' _ _ Dv hdist hcov Dpat =>
  obtain ⟨-, hccv, hcl⟩ := hcc
  obtain ⟨-, -, -, hlS, hls⟩ := Dv.val_facts rfl
  have hls' : ls = ls' := hls ls (by simp [Val.locs])
  subst hls'
  obtain ⟨τR, hRs, hτs⟩ := lem_located_coherent Dv hccv
  obtain ⟨hκ, hpκ⟩ := List.getElem?_eq_some_iff.1 hpat
  have hJeq : (⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, Ao, No, Uo, pats[(⟨κ, hκ⟩ : Fin pats.length)], t⟩ : PJudg) =
      ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, Ao, No, Uo, .mk K bs eκ, t⟩ := by simp [hpκ]
  obtain ⟨Dκ', -⟩ : ∃ D' : PatType DD FD Θ ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, Ao, No, Uo, .mk K bs eκ, t⟩,
      D'.ClauseComplete := ⟨_, PatType.cast_cc hJeq _ (hcl ⟨κ, hκ⟩)⟩
  cases Dκ' with
  | tPat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τsp hK' hn hbind hfb hLd hxd hres Db =>
  obtain ⟨rfl, rfl⟩ := InCtors.unique hwf hK hK'
  refine ⟨hlS, ⟨τR, hRs, hτs⟩, fun b hb => ?_⟩
  obtain ⟨h, hh, rfl⟩ := List.getElem_of_mem hb
  rw [(hbind h hh (by omega)).2]
  split_ifs <;> rfl

/-- The locations a vector substitution brings are its values'. -/
theorem ValLocs.vecSubst_sub {xs : List Var} {vs : List Val} {l : Loc}
    (h : l ∈ ValLocs (vecSubst xs vs)) : ∃ v ∈ vs, l ∈ v.locs := by
  obtain ⟨y, v, hy, hl⟩ := h
  simp only [vecSubst, Option.map_eq_some_iff] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  exact ⟨p.2, (List.of_mem_zip (List.mem_of_find?_eq_some hp)).2, hl⟩

/-- `M` resolves a key it binds, at the key's own type. -/
theorem MRes.of_key {M : MEnv} {l : Loc} {c : Cursor} (h : M l = some c) {τR τ : Ty}
    (hR : Θ l.pos.region = some τR) (hτ : TypeAt DD τR l.pos.path τ) : MRes DD Θ M l c :=
  ⟨l.pos.path, [], τR, τ, c, by simpa using h, by simp, hR, hτ, .nil _, Cursor.proj_nil _⟩

/-- A serialized-value traversal starts at a cursor of its type. -/
theorem VWF.isCursor {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (h : VWF DD S ρ c τ c') : IsCursor DD τ c := by
  cases h with
  | data _ _ _ _ _ _ _ _ _ _ _ _ hc => exact hc


/-! ### The extended location map -/

section Extend

variable {M : MEnv} {n : ℕ} {key : ℕ → Loc} {val : ℕ → Cursor}

/-- The entries D-Case adds: `n` keys with their cursors. -/
abbrev entries (n : ℕ) (key : ℕ → Loc) (val : ℕ → Cursor) : List (Loc × Cursor) :=
  (List.range n).map fun h => (key h, val h)

theorem entries_keys_nodup (hinj : ∀ h₁ < n, ∀ h₂ < n, (key h₁).atom = (key h₂).atom → h₁ = h₂) :
    ((entries n key val).map Prod.fst).Nodup := by
  simp only [entries, List.map_map]
  refine List.Nodup.map_on (fun h₁ hh₁ h₂ hh₂ he => hinj h₁ (List.mem_range.1 hh₁) h₂
    (List.mem_range.1 hh₂) (by simp only [Function.comp_apply] at he; rw [he])) List.nodup_range

theorem extend_new (hinj : ∀ h₁ < n, ∀ h₂ < n, (key h₁).atom = (key h₂).atom → h₁ = h₂)
    {h : ℕ} (hh : h < n) : M.extendList (entries n key val) (key h) = some (val h) :=
  MEnv.extendList_key M _ (entries_keys_nodup hinj) _ _ (List.mem_map.2 ⟨h, List.mem_range.2 hh, rfl⟩)

theorem extend_old {l : Loc} (hl : ∀ h < n, (key h).atom ≠ l.atom) :
    M.extendList (entries n key val) l = M l :=
  MEnv.extendList_other M _ l fun hm => by
    obtain ⟨⟨k, c⟩, hk, rfl⟩ := List.mem_map.1 hm
    obtain ⟨h, hh, he⟩ := List.mem_map.1 hk
    simp only [Prod.mk.injEq] at he
    exact hl h (List.mem_range.1 hh) (by rw [he.1])

theorem extend_cases (hinj : ∀ h₁ < n, ∀ h₂ < n, (key h₁).atom = (key h₂).atom → h₁ = h₂)
    {l : Loc} {c : Cursor} (hc : M.extendList (entries n key val) l = some c) :
    M l = some c ∨ ∃ h < n, l = key h ∧ c = val h := by
  by_cases hm : l ∈ (entries n key val).map Prod.fst
  · obtain ⟨⟨k, c'⟩, hk', rfl⟩ := List.mem_map.1 hm
    obtain ⟨h, hh, he⟩ := List.mem_map.1 hk'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [extend_new hinj (List.mem_range.1 hh)] at hc
    exact Or.inr ⟨h, List.mem_range.1 hh, rfl, (Option.some.inj hc).symm⟩
  · rw [MEnv.extendList_other M _ l hm] at hc; exact Or.inl hc

theorem extend_mono (hfr : ∀ h < n, (key h).atom ∉ M.atoms) {l : Loc} {c : Cursor}
    (hc : M l = some c) : M.extendList (entries n key val) l = some c := by
  rw [extend_old fun h hh he => hfr h hh ⟨l, by simp [hc], he.symm⟩, hc]

theorem MapFinite.extendList {M : MEnv} (hM : MapFinite M) :
    ∀ es : List (Loc × Cursor), MapFinite (M.extendList es)
  | [] => hM
  | (l, c) :: es => MapFinite.extendList (hM.update l (some c)) es

/-- The extended map keeps its sort: the new keys stand at typed positions with
cursors of their type, on atoms `M` does not carry and pairwise distinct. -/
theorem MEnv.WF.extend (hM : MEnv.WF DD Θ M)
    (hinj : ∀ h₁ < n, ∀ h₂ < n, (key h₁).atom = (key h₂).atom → h₁ = h₂)
    (hfr : ∀ h < n, (key h).atom ∉ M.atoms)
    (hty : ∀ h < n, ∃ τR τ, Θ (key h).pos.region = some τR ∧ TypeAt DD τR (key h).pos.path τ ∧
      IsCursor DD τ (val h)) :
    MEnv.WF DD Θ (M.extendList (entries n key val)) := by
  refine ⟨MapFinite.extendList hM.1 _, fun l c hc => ?_, fun l₁ l₂ h₁ h₂ ha => ?_⟩
  · rcases extend_cases hinj hc with h | ⟨h, hh, rfl, rfl⟩
    · exact hM.2.1 l c h
    · exact hty h hh
  · obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.1 h₁
    obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.1 h₂
    rcases extend_cases hinj hc₁ with e₁ | ⟨k₁, hk₁, rfl, -⟩ <;>
      rcases extend_cases hinj hc₂ with e₂ | ⟨k₂, hk₂, rfl, -⟩
    · exact hM.2.2 l₁ l₂ (by simp [e₁]) (by simp [e₂]) ha
    · exact absurd ⟨l₁, by simp [e₁], ha⟩ (hfr k₂ hk₂)
    · exact absurd ⟨l₂, by simp [e₂], ha.symm⟩ (hfr k₁ hk₁)
    · rw [hinj k₁ hk₁ k₂ hk₂ ha]

end Extend


/-- The cursor vector D-Case binds, entry by entry: the factored fields' start
cursors, then the self-recursive ones. -/
abbrev caseCursors {m p : ℕ} (cj : Fin m → Cursor) (f : Fin (p + 1) → Cursor) : List Cursor :=
  List.ofFn cj ++ List.ofFn fun k : Fin p => f k.castSucc

/-- Each new location D-Case binds stands at a typed position and starts a
serialized-value traversal there: `fac` for a factored field (one key below
the scrutinee), `self` for a self-recursive one (at the scrutinee's position,
at its type). -/
theorem case_entry_vwf (hwf : WfDecl DD) {S : Store} {ρs : Pos} {K : Con} {τ : Ty} {τs : List Ty}
    {m p : ℕ} {cj g : Fin m → Cursor} {f : Fin (p + 1) → Cursor}
    (hK : InCtors DD τ K τs) (hm : m = numFactored τs τ) (hp : p = τs.length - m)
    (fac : (j : Fin m) → VWF DD S (ρs.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j))
    (self : (k : Fin p) → VWF DD S ρs (f k.castSucc) τ (f k.succ))
    {τR : Ty} (hR : Θ ρs.region = some τR) (hτ : TypeAt DD τR ρs.path τ) {h : ℕ} (hh : h < τs.length) :
    ∃ τR' τh c', Θ (casePos ρs K m h).region = some τR' ∧ TypeAt DD τR' (casePos ρs K m h).path τh ∧
      Nonempty (VWF DD S (casePos ρs K m h) ((caseCursors cj f).getD h (.mk 0 fun _ => none)) τh c') := by
  obtain ⟨τR', hR', hτ'⟩ := case_binder_typed hwf hK hR hτ hh
  rw [← hm] at hR' hτ'
  by_cases hlt : h < m
  · have hc : (caseCursors cj f).getD h (.mk 0 fun _ => none) = cj ⟨h, hlt⟩ := by
      rw [caseCursors, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simpa using hlt : h < (List.ofFn cj).length), List.getElem?_ofFn]
      simp [hlt]
    have hpos : casePos ρs K m h = ρs.child ⟨K, h + 1⟩ := by simp [casePos, hlt]
    refine ⟨τR', τs[h], g ⟨h, hlt⟩, hR', hτ', ?_⟩
    rw [hc, hpos]
    have e : τs.getD h τ = τs[h] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
    exact ⟨e ▸ fac ⟨h, hlt⟩⟩
  · have hk : h - m < p := by omega
    have hc : (caseCursors cj f).getD h (.mk 0 fun _ => none) = f (Fin.castSucc ⟨h - m, hk⟩) := by
      rw [caseCursors, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simpa using (not_lt.1 hlt) : (List.ofFn cj).length ≤ h),
        List.getElem?_ofFn]
      simp [hk]
    have hpos : casePos ρs K m h = ρs := by simp [casePos, hlt]
    refine ⟨τR, τ, f (Fin.succ ⟨h - m, hk⟩), by rw [hpos]; exact hR, by rw [hpos]; exact hτ, ?_⟩
    rw [hc, hpos]
    exact ⟨self ⟨h - m, hk⟩⟩


/-! ### Adequacy at the reduct -/

theorem case_body_letregions {v : Val} {pats : List Pat} {K : Con} {bs : List (Var × LTy)} {e : Expr}
    (h : Pat.mk K bs e ∈ pats) : ∀ x ∈ e.letregions, x ∈ (Expr.case v pats).letregions := by
  intro x hx
  simp only [Expr.letregions]
  induction pats with
  | nil => simp at h
  | cons p ps ih =>
    simp only [Pat.listLetregions, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hx
    · exact Or.inr (ih h)

theorem case_body_starts {v : Val} {pats : List Pat} {K : Con} {bs : List (Var × LTy)} {e : Expr}
    (h : Pat.mk K bs e ∈ pats) : ∀ x ∈ e.starts, x ∈ (Expr.case v pats).starts := by
  intro x hx
  simp only [Expr.starts]
  induction pats with
  | nil => simp at h
  | cons p ps ih =>
    simp only [Pat.listStarts, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hx
    · exact Or.inr (ih h)

theorem case_body_ltys {v : Val} {pats : List Pat} {K : Con} {bs : List (Var × LTy)} {e : Expr}
    (h : Pat.mk K bs e ∈ pats) : ∀ x ∈ e.ltys, x ∈ (Expr.case v pats).ltys := by
  intro x hx
  simp only [Expr.ltys]
  induction pats with
  | nil => simp at h
  | cons p ps ih =>
    simp only [Pat.listLtys, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl (by simp only [Pat.ltys, List.mem_append]; exact Or.inr hx)
    · exact Or.inr (ih h)

/-- Coherence reads a located type's position and type alone. -/
theorem LTy.coherent_of {t t' : LTy} (h : t.Coherent DD Θ) (hty : t.ty = t'.ty)
    (hpos : t.loc.pos = t'.loc.pos) : t'.Coherent DD Θ := by
  obtain ⟨τR, h1, h2, h3⟩ := h
  exact ⟨τR, hpos ▸ h1, hpos ▸ h2, hty ▸ hpos ▸ h3⟩

/-- Adequacy carried to a scope whose subject is adequate whenever the old one
is (subjects are read with their binders), whose `Σ` and `M` add
only regions `Σ` already names, the other components unchanged.

The hypothesis on the subject is `Expr.Adeq DD Θ e → Expr.Adeq DD Θ e''`.
Asking only that the regions, `letregion` annotations, `start`s and located
types of `e''` be among `e`'s would not imply it (a `letregion` of `e''` asks
its region to be outside `dom Θ`). -/
theorem Adequate.reduct {b : Boot} {Γ : TEnv} {Sg Sg'' : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {M M'' : MEnv} {S : Store} {e e'' : Expr}
    (h : Adequate DD FD Θ (invScope b Γ Sg C A N U M S e))
    (hsub : Expr.Adeq DD Θ e → Expr.Adeq DD Θ e'') (hSg : LocSet.regions Sg'' ⊆ LocSet.regions Sg)
    (hM : MEnv.regions M'' ⊆ MEnv.regions M ∪ LocSet.regions Sg) :
    Adequate DD FD Θ (invScope b Γ Sg'' C A N U M'' S e'') := by
  have hSgR : ∀ R ∈ LocSet.regions Sg, R ∈ (invScope b Γ Sg C A N U M S e).compRegions FD := fun R hR =>
    Or.inr (Or.inl ⟨Sg, by simp [invScope], hR⟩)
  have hreg : (invScope b Γ Sg'' C A N U M'' S e'').compRegions FD ⊆
      (invScope b Γ Sg C A N U M S e).compRegions FD := by
    rintro R (h | ⟨X, hX, hR⟩ | h | h | h | h | ⟨M', hM', hR⟩ | h)
    · exact Or.inl h
    · simp only [invScope, List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · exact hSgR R (hSg hR)
      · exact Or.inr (Or.inl ⟨_, by simp [invScope], hR⟩)
      · exact Or.inr (Or.inl ⟨_, by simp [invScope], hR⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · simp only [invScope, List.mem_singleton] at hM'; subst hM'
      rcases hM hR with hR | hR
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, by simp [invScope], hR⟩))))))
      · exact hSgR R hR
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  obtain ⟨h1, h2, ⟨h3s, h3b⟩, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨fun R hR => h1 R (hreg hR), h2, ⟨fun x hx => ?_, h3b⟩, fun Rτ hRτ => h4 Rτ ?_, h5, h6,
    fun t ht' => h7 t ?_, fun R hR => h8 R (hreg hR), h9⟩
  · simp only [invScope, List.mem_singleton] at hx; subst hx
    exact hsub (h3s e (by simp [invScope]))
  · simpa [invScope] using hRτ
  · simpa [invScope] using ht'

/-! ### Adequacy under a position-preserving location map (atom renaming) -/

section AdeqPos
variable {f : Loc → Loc}

theorem LocAdeq.mapPos (hf : ∀ l, (f l).pos = l.pos) {Θ : Theta} {l : Loc} (h : LocAdeq DD Θ l) :
    LocAdeq DD Θ (f l) := by
  obtain ⟨τ, hτ, hd⟩ := h; exact ⟨τ, by rw [hf]; exact hτ, hd⟩

theorem LTyAdeq.mapPos (hf : ∀ l, (f l).pos = l.pos) {Θ : Theta} {t : LTy} (h : LTyAdeq DD Θ t) :
    LTyAdeq DD Θ (t.mapLoc f) := by
  obtain ⟨h1, τR, hθ, hp, ht⟩ := h
  exact ⟨LocAdeq.mapPos hf h1, τR, by simp only [LTy.mapLoc]; rw [hf]; exact hθ,
    by simp only [LTy.mapLoc]; rw [hf]; exact hp, by simp only [LTy.mapLoc]; rw [hf]; exact ht⟩

theorem ValAdeq.mapPos (hf : ∀ l, (f l).pos = l.pos) {Θ : Theta} {v : Val} (h : ValAdeq DD Θ v) :
    ValAdeq DD Θ (v.mapLocs f) := by
  cases v with
  | var => trivial
  | locval l => exact LocAdeq.mapPos hf h

theorem LocExprAdeq.mapPos (hf : ∀ l, (f l).pos = l.pos) {Θ : Theta} {le : LocExpr}
    (h : LocExprAdeq DD Θ le) : LocExprAdeq DD Θ (le.mapLocs f id) := by
  cases le with
  | start R τ => exact h
  | advTags l K => exact LocAdeq.mapPos hf h
  | after t => exact LTyAdeq.mapPos hf h
  | advField l K j t => exact ⟨LocAdeq.mapPos hf h.1, LTyAdeq.mapPos hf h.2⟩

mutual
/-- Adequacy is kept by a location map that keeps every position
(an atom renaming); the bare regions and binders are untouched. -/
theorem Expr.adeq_mapPos (hf : ∀ l, (f l).pos = l.pos) :
    ∀ (e : Expr) {Θ : Theta}, Expr.Adeq DD Θ e → Expr.Adeq DD Θ (e.mapLocs f id)
  | .val v, _, h => ValAdeq.mapPos hf h
  | .app _ ls vs, _, h =>
    ⟨fun l' hl' => by
        obtain ⟨l, hlm, rfl⟩ := List.mem_map.1 hl'
        exact LocAdeq.mapPos hf (h.1 l hlm),
      fun v' hv' => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
        exact ValAdeq.mapPos hf (h.2 v hv)⟩
  | .datacon _ l vs, _, h =>
    ⟨LocAdeq.mapPos hf h.1, fun v' hv' => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
        exact ValAdeq.mapPos hf (h.2 v hv)⟩
  | .letE _ t e₁ e₂, _, h =>
    ⟨LTyAdeq.mapPos hf h.1, Expr.adeq_mapPos hf e₁ h.2.1, Expr.adeq_mapPos hf e₂ h.2.2⟩
  | .letloc l le e, _, h =>
    ⟨LocAdeq.mapPos hf h.1, LocExprAdeq.mapPos hf h.2.1, Expr.adeq_mapPos hf e h.2.2⟩
  | .letregion R τ e, _, h => ⟨h.1, h.2.1, Expr.adeq_mapPos hf e h.2.2⟩
  | .case v ps, _, h => ⟨ValAdeq.mapPos hf h.1, Pat.listAdeq_mapPos hf ps h.2⟩
theorem Pat.listAdeq_mapPos (hf : ∀ l, (f l).pos = l.pos) :
    ∀ (ps : List Pat) {Θ : Theta}, Pat.listAdeq DD Θ ps → Pat.listAdeq DD Θ (Pat.listMapLocs f id ps)
  | [], _, _ => trivial
  | p :: ps, _, h => ⟨Pat.adeq_mapPos hf p h.1, Pat.listAdeq_mapPos hf ps h.2⟩
theorem Pat.adeq_mapPos (hf : ∀ l, (f l).pos = l.pos) :
    ∀ (p : Pat) {Θ : Theta}, Pat.adeq DD Θ p → Pat.adeq DD Θ (p.mapLocs f id)
  | .mk K bs e, _, h =>
    ⟨fun b' hb' => by
        obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hb'
        exact LTyAdeq.mapPos hf (h.1 b hbm),
      Expr.adeq_mapPos hf e h.2⟩
end

end AdeqPos

/-- A clause of an adequate clause list is adequate. -/
theorem Pat.listAdeq_mem {Θ : Theta} : ∀ {ps : List Pat} {p : Pat}, p ∈ ps → Pat.listAdeq DD Θ ps →
    Pat.adeq DD Θ p
  | _ :: _, _, .head _, h => h.1
  | _ :: _, _, .tail _ hp, h => Pat.listAdeq_mem hp h.2

/-! ### The reduct's names -/

theorem casePos_region (ρs : Pos) (K : Con) (m h : ℕ) : (casePos ρs K m h).region = ρs.region := by
  unfold casePos; split_ifs <;> rfl

/-- D-Case's reduct is adequate when the redex is: the selected body under the
atom renaming, with location values at the scrutinee's region substituted. -/
theorem caseReduct_adeq {ls : Loc} {pats : List Pat} {K : Con} {bs : List (Var × LTy)} {eκ : Expr}
    (hmem : Pat.mk K bs eκ ∈ pats) (Lfs : List Atom) (m n : ℕ)
    (h : Expr.Adeq DD Θ (.case (.locval ls) pats)) :
    Expr.Adeq DD Θ (caseReduct eκ bs Lfs ls.pos K m n) := by
  unfold caseReduct Expr.substVec
  refine Expr.adeq_substV _ ?_ (Expr.adeq_mapPos (f := Loc.mapAtom _) (fun _ => rfl) _ (Pat.listAdeq_mem hmem h.2).2)
  intro z w hz
  simp only [vecSubst, Option.map_eq_some_iff] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  obtain ⟨j, -, hj⟩ := List.mem_map.1 (List.of_mem_zip (List.mem_of_find?_eq_some hp)).2
  rw [← hj]
  obtain ⟨τ, hτ, hd⟩ := h.1
  exact ⟨τ, by rw [casePos_region]; exact hτ, hd⟩


/-- The locations D-Case's substitution brings: the `n` new locations. -/
theorem caseVals_locs {xs : List Var} {Lfs : List Atom} {ρs : Pos} {K : Con} {m n : ℕ} {l : Loc}
    (h : l ∈ ValLocs (vecSubst xs ((List.range n).map fun h => .locval ⟨Lfs.getD h ⟨0⟩, casePos ρs K m h⟩))) :
    ∃ h < n, l = ⟨Lfs.getD h ⟨0⟩, casePos ρs K m h⟩ := by
  obtain ⟨v, hv, hl⟩ := ValLocs.vecSubst_sub h
  obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hv
  simp only [Val.locs, List.mem_singleton] at hl
  exact ⟨h, List.mem_range.1 hh, hl⟩

/-- The reduct's regions are the selected body's, and the scrutinee's region
where a substituted value stands. -/
theorem caseReduct_regions (eκ : Expr) (bs : List (Var × LTy)) (Lfs : List Atom) (ρs : Pos) (K : Con)
    (m n : ℕ) :
    (∀ R ∈ (caseReduct eκ bs Lfs ρs K m n).regions, R ∈ eκ.regions ∨ R = ρs.region) ∧
      ∀ R ∈ eκ.regions, R ∈ (caseReduct eκ bs Lfs ρs K m n).regions := by
  unfold caseReduct Expr.substVec
  refine ⟨fun R hR => ?_, fun R hR => ?_⟩
  · simp only [Expr.regions, List.mem_append, locRegions, List.mem_map] at hR
    rcases hR with ⟨l, hl, rfl⟩ | hR
    · rcases Expr.locs_substV_sub _ _ l hl with hl | hl
      · rw [Expr.locs_mapLocs'] at hl
        obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
        exact Or.inl (List.mem_append_left _ (List.mem_map.2 ⟨l₀, hl₀, rfl⟩))
      · obtain ⟨h, -, rfl⟩ := caseVals_locs hl
        exact Or.inr (casePos_region ..)
    · rw [Expr.bareRegions_substV, Expr.bare_mapLocs', List.map_id] at hR
      exact Or.inl (List.mem_append_right _ hR)
  · rw [← Expr.regions_mapAtom (g := Atom.renameVec ((bs.map (·.2.loc.atom)).zip Lfs))] at hR
    simp only [Expr.regions, List.mem_append, locRegions, List.mem_map] at hR ⊢
    rcases hR with ⟨l, hl, rfl⟩ | hR
    · exact Or.inl ⟨l, Expr.locs_substV_sup _ _ hl, rfl⟩
    · exact Or.inr (by rw [Expr.bareRegions_substV]; exact hR)

theorem caseReduct_letregions (eκ : Expr) (bs : List (Var × LTy)) (Lfs : List Atom) (ρs : Pos) (K : Con)
    (m n : ℕ) : (caseReduct eκ bs Lfs ρs K m n).letregions = eκ.letregions := by
  unfold caseReduct Expr.substVec
  rw [Expr.letregions_substV, Expr.letregions_mapLocs']
  simp

theorem caseReduct_starts (eκ : Expr) (bs : List (Var × LTy)) (Lfs : List Atom) (ρs : Pos) (K : Con)
    (m n : ℕ) : (caseReduct eκ bs Lfs ρs K m n).starts = eκ.starts := by
  unfold caseReduct Expr.substVec
  rw [Expr.starts_substV, Expr.starts_mapLocs']
  simp

theorem caseReduct_ltys (eκ : Expr) (bs : List (Var × LTy)) (Lfs : List Atom) (ρs : Pos) (K : Con)
    (m n : ℕ) : ∀ t ∈ (caseReduct eκ bs Lfs ρs K m n).ltys, ∃ t' ∈ eκ.ltys,
      t'.ty = t.ty ∧ t'.loc.pos = t.loc.pos := by
  unfold caseReduct Expr.substVec
  rw [Expr.ltys_substV, Expr.ltys_mapLocs']
  intro t ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  exact ⟨t', ht', rfl, rfl⟩

theorem Pat.exists_of_mem_listLocs : ∀ {ps : List Pat} {l : Loc}, l ∈ Pat.listLocs ps →
    ∃ j : Fin ps.length, l ∈ ps[j].locs
  | p :: ps, l, h => by
    simp only [Pat.listLocs, List.mem_append] at h
    rcases h with h | h
    · exact ⟨⟨0, by simp⟩, by simpa using h⟩
    · obtain ⟨j, hj⟩ := Pat.exists_of_mem_listLocs h
      exact ⟨j.succ, by simpa using hj⟩

theorem Pat.exists_of_mem_listBare : ∀ {ps : List Pat} {R : Region}, R ∈ Pat.listBareRegions ps →
    ∃ j : Fin ps.length, R ∈ ps[j].bareRegions
  | p :: ps, R, h => by
    simp only [Pat.listBareRegions, List.mem_append] at h
    rcases h with h | h
    · exact ⟨⟨0, by simp⟩, by simpa using h⟩
    · obtain ⟨j, hj⟩ := Pat.exists_of_mem_listBare h
      exact ⟨j.succ, by simpa using hj⟩

/-- Item rp:grounded at D-Case (lem:name-census). A name of the components is
`M`'s, the declarations', or the redex's; a redex name is the scrutinee's
(complete, so `M`'s) or a clause's: an atom `M`'s, a region `M`'s or one every
clause names, the selected clause among them, whose binders stand in the
scrutinee's region and whose body the reduct keeps. -/
theorem ca_grounded (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {ls : Loc} {pats : List Pat} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .case (.locval ls) pats, t⟩)
    (hcc : D.ClauseComplete) {M : MEnv} {S : Store} (hswf : StoreWF DD Θ Sg C A N U M S)
    (hA : AEnv.WF DD Θ A) (hΓ : LocsIn Γ Sg)
    {F : Ctx} (hgr : Grounded FD Γ Sg C A N U M (F.fill (.case (.locval ls) pats)))
    {κ : ℕ} {K : Con} {bs : List (Var × LTy)} {eκ : Expr} {τ : Ty} {τs : List Ty}
    (hpat : pats[κ]? = some (.mk K bs eκ)) (hK : InCtors DD τ K τs)
    {M'' : MEnv} (hMM : ∀ l c, M l = some c → M'' l = some c) {Sg'' : LocSet}
    (hSg'' : ∀ l ∈ Sg'', l ∈ Sg ∨ l.atom ∈ M''.atoms ∧ l.pos.region = ls.pos.region)
    {e'' : Expr} (he'' : ∀ R ∈ eκ.regions, R ∈ e''.regions) :
    Grounded FD Γ Sg'' C A N U M'' (F.fill e'') := by
  obtain ⟨hlS, -, hbreg⟩ := ca_facts hwf D hcc hpat hK
  have hlM := (hswf.complete ls hlS).1.names
  have hMa : ∀ a ∈ M.atoms, a ∈ M''.atoms := by
    rintro a ⟨l, hs, rfl⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨l, by simp [hMM l c hc], rfl⟩
  have hMr : ∀ R ∈ MEnv.regions M, R ∈ MEnv.regions M'' := by
    rintro R ⟨l, hs, rfl⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨l, by simp [hMM l c hc], rfl⟩
  have census := lem_name_census D hcc hswf hA hΓ
  obtain ⟨hκ, hpκ⟩ := List.getElem?_eq_some_iff.1 hpat
  refine ⟨fun a ha => ?_, fun R hR => ?_⟩
  · simp only [Set.mem_union] at ha
    have key : a ∈ M''.atoms ∨ (a ∈ Γ.atoms ∨ a ∈ LocSet.atoms Sg ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨
        a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U) := by
      rcases ha with ((((h | ⟨l, hl, rfl⟩) | h) | h) | h) | h
      · exact Or.inr (Or.inl h)
      · rcases hSg'' l hl with h | ⟨h, -⟩
        · exact Or.inr (Or.inr (Or.inl ⟨l, h, rfl⟩))
        · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    rcases key with h | hsix
    · exact Or.inl (Or.inl h)
    have hold : a ∈ Γ.atoms ∪ LocSet.atoms Sg ∪ C.atoms ∪ A.atoms ∪ LocSet.atoms N ∪ LocSet.atoms U := by
      simp only [Set.mem_union]
      rcases hsix with h | h | h | h | h | h
      exacts [Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))), Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))),
        Or.inl (Or.inl (Or.inl (Or.inr h))), Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h), Or.inr h]
    rcases (Grounded.split F e'' hgr).1 a hold with ((h | h) | h) | ⟨h, -⟩
    · exact Or.inl (Or.inl (hMa a h))
    · -- a redex atom: the scrutinee's, or a clause's (item 1 of lem:name-census)
      simp only [Set.mem_ofPred_eq, Expr.atoms, Expr.locs, Val.locs, locAtoms, List.map_append,
        List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at h
      rcases h with rfl | ⟨l, hl, rfl⟩
      · exact Or.inl (Or.inl (hMa _ hlM.1))
      · obtain ⟨j, hj⟩ := Pat.exists_of_mem_listLocs hl
        exact Or.inl (Or.inl (hMa _ ((census j).1 _ hsix (List.mem_map.2 ⟨l, hj, rfl⟩))))
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  · simp only [Set.mem_union] at hR
    have key : R ∈ MEnv.regions M'' ∨ (R ∈ Γ.regions ∨ R ∈ LocSet.regions Sg ∨ R ∈ C.regions ∨
        R ∈ A.regionsOcc ∨ R ∈ LocSet.regions N ∨ R ∈ LocSet.regions U) := by
      rcases hR with ((((h | ⟨l, hl, rfl⟩) | h) | h) | h) | h
      · exact Or.inr (Or.inl h)
      · rcases hSg'' l hl with h | ⟨-, h⟩
        · exact Or.inr (Or.inr (Or.inl ⟨l, h, rfl⟩))
        · exact Or.inl (h ▸ hMr _ hlM.2)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    rcases key with h | hsix
    · exact Or.inl (Or.inl h)
    have hold : R ∈ Γ.regions ∪ LocSet.regions Sg ∪ C.regions ∪ A.regionsOcc ∪ LocSet.regions N ∪
        LocSet.regions U := by
      simp only [Set.mem_union]
      rcases hsix with h | h | h | h | h | h
      exacts [Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))), Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))),
        Or.inl (Or.inl (Or.inl (Or.inr h))), Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h), Or.inr h]
    rcases (Grounded.split F e'' hgr).2 R hold with ((h | h) | h) | ⟨h, -⟩
    · exact Or.inl (Or.inl (hMr R h))
    · -- a redex region: the scrutinee's, or a clause's (item 2 of lem:name-census)
      have hj : R = ls.pos.region ∨ ∃ j : Fin pats.length, R ∈ pats[j].regions := by
        simp only [Set.mem_ofPred_eq, Expr.regions, Expr.locs, Val.locs, locRegions, Expr.bareRegions,
          List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map] at h
        rcases h with (rfl | ⟨l, hl, rfl⟩) | h
        · exact Or.inl rfl
        · obtain ⟨j, hj⟩ := Pat.exists_of_mem_listLocs hl
          exact Or.inr ⟨j, List.mem_append_left _ (List.mem_map.2 ⟨l, hj, rfl⟩)⟩
        · obtain ⟨j, hj⟩ := Pat.exists_of_mem_listBare h
          exact Or.inr ⟨j, List.mem_append_right _ hj⟩
      rcases hj with rfl | ⟨j, hj⟩
      · exact Or.inl (Or.inl (hMr _ hlM.2))
      rcases (census j).2 R hsix hj with h | ⟨hall, -, -⟩
      · exact Or.inl (Or.inl (hMr R h))
      · -- the selected clause names it: at a binder (the scrutinee's region) or in its body
        have hκR := hall ⟨κ, hκ⟩
        simp only [Fin.getElem_fin, hpκ, Pat.regions, Pat.locs, Pat.bareRegions, locRegions,
          List.map_append, List.mem_append, List.mem_map] at hκR
        rcases hκR with (⟨l, ⟨b, hb, rfl⟩, rfl⟩ | ⟨l, hl, rfl⟩) | hb
        · exact Or.inl (Or.inl (by rw [hbreg b hb]; exact hMr _ hlM.2))
        · exact Or.inl (Or.inr (Ctx.regions_fill' F (he'' _ (List.mem_append_left _ (List.mem_map.2 ⟨l, hl, rfl⟩)))))
        · exact Or.inl (Or.inr (Ctx.regions_fill' F (he'' _ (List.mem_append_right _ hb))))
    · exact Or.inr h
    · exact Or.inl (Or.inr h)


/-! ### lem:preservation-ca -/

/-- lem:preservation-ca (Preservation: D-Case), in the case-lemma conclusion
shape (`CasePackage`). At `D_step` deriving `case L_s^{R_s.π_s} of p⃗` under
lem:preservation-lv's configuration hypotheses (`WfInv` with `⊢wfdecl`,
`DischargedAgainst`, `Grounded`, `LocsIn Γ Σ`, `SinglyBound` against `b.L, b.R`,
`Rooted` with `D_root` clause-complete, the allocation sort of `D_root`'s input),
with `M` of its sort (`MEnv.WF`, which lem:allocpos-step reads; the
configuration's `Sorts` supply it), and the D-Case contraction with its data
(the selected clause `κ`, the fresh atoms `L⃗_f`, the start cursors of `fac` and
`self`): the reduct package holds with `ρ` the identity (D-Case's row of
def:step-renaming), `Θ'' = Θ`, `S'' = S`, `M''` the extended map,
`Σ'' = Σ ∪ {L_{f,h}^{ρ_h} | h < n}` (`caseNewSg`), and
`C'',A'',N'',U'',A''' = C,A,N,U,A_o`; `A` and `A_o` are of their sort, and the
configuration's `Sorts` carry to the reduct's. -/
theorem lem_preservation_ca (b : Boot) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {ls : Loc} {pats : List Pat} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .case (.locval ls) pats, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet}
    (hinv : WfInv DD FD Θ b Γ Sg C A N U M S (.case (.locval ls) pats))
    (hset : DischargedAgainst N Ntgt Utgt)
    {F : Ctx} (hgr : Grounded FD Γ Sg C A N U M (F.fill (.case (.locval ls) pats)))
    (hΓ : LocsIn Γ Sg)
    (hsb : SinglyBound (.case (.locval ls) pats) FD b.L b.R)
    {Droot : Node Θ DD FD} (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M b.L b.R ⟨_, D⟩ Droot)
    (hcc : Droot.2.ClauseComplete)
    (hsort : AEnv.WF DD Θ Droot.1.A) (hMwf : MEnv.WF DD Θ M)
    {i : ℕ} {CF : Key → Option Cursor} {K : Con} {τ : Ty} {τs : List Ty} {κ : ℕ}
    {bs : List (Var × LTy)} {eκ : Expr} {m p : ℕ}
    {d : Fin (m + 1) → Cursor} {cj g : Fin m → Cursor} {f : Fin (p + 1) → Cursor} {Lfs : List Atom}
    (hc : MRes DD Θ M ls (.mk i CF)) (hread : Holds S ls.pos i K) (hK : InCtors DD τ K τs)
    (hpat : pats[κ]? = some (.mk K bs eκ))
    (_huniq : ∀ κ' bs' e', pats[κ']? = some (.mk K bs' e') → κ' = κ) (hn : bs.length = τs.length)
    (_hbty : ∀ h (hh : h < bs.length) (hh' : h < τs.length), bs[h].2.ty = τs[h]) (hm : m = numFactored τs τ)
    (hp : p = τs.length - m) (hd₀ : d 0 = .mk i CF)
    (hcj : ∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j))
    (fac : (j : Fin m) → VWF DD S (ls.pos.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j))
    (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j))
    (hf₀ : f 0 = (d (Fin.last m)).tagNext)
    (self : (k : Fin p) → VWF DD S ls.pos (f k.castSucc) τ (f k.succ))
    (hLfs : Lfs.length = τs.length) (hLnd : Lfs.Nodup)
    (hfresh : ∀ a ∈ Lfs, FreshAtomDyn FD M (.case (.locval ls) pats) a)
    (hpos : ∀ h (hh : h < bs.length), (bs[h]'hh).2.loc.pos = casePos ls.pos K m h)
    (hxnd : (bs.map fun b : Var × LTy => b.1).Nodup)
      (hand : (bs.map fun b : Var × LTy => b.2.loc.atom).Nodup) (hcd : eκ.ClauseDistinct)
    (hnc : ¬ Clash ((List.range τs.length).map fun h =>
        Val.locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩)
      (eκ.openAtoms ((bs.map fun b : Var × LTy => b.2.loc.atom).zip Lfs)))
    (hWF : ∀ a ∈ Lfs, a ∉ (F.fill (.case (.locval ls) pats)).atoms) :
    ∃ D'' : HasType DD FD Θ ⟨Γ, Sg ∪ caseNewSg Lfs ls.pos K m τs.length, C, A, N, U, Ao,
        Renaming.id.locSet No, Renaming.id.locSet Uo ∪ ∅, caseReduct eκ bs Lfs ls.pos K m τs.length,
        Renaming.id.lty t⟩,
      CasePackage b Θ _ D Ntgt Utgt S M Θ S
        (M.extendList (entries τs.length (fun h => ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩)
          (fun h => (caseCursors cj f).getD h (.mk 0 fun _ => none))))
        (caseReduct eκ bs Lfs ls.pos K m τs.length) F .hole (.case (.locval ls) pats)
        (caseReduct eκ bs Lfs ls.pos K m τs.length)
        (BStep.case (whole := .case (.locval ls) pats) Θ S M ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs
          hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos
          hxnd hand hcd hnc (caseReduct_eq_open hsb hpat _ _ _ _) hinv.1.2)
        (Sg ∪ caseNewSg Lfs ls.pos K m τs.length) C A N U Ao ∅ D'' := by
  have hwf : WfDecl DD := hinv.2.1
  have hccD : D.ClauseComplete := Rooted.cc hrt hcc
  replace hsort : AEnv.WF DD Θ A := Rooted.awf hrt hsort
  have hAo : AEnv.WF DD Θ Ao := D.awf_out hccD hsort
  -- rp:aenv's definedness of `A_o`, as in lem:preservation-lv
  have hNpaths : ∀ l ∈ N, RegPath DD Θ l.pos.region l.pos.path := by
    intro l hl
    obtain ⟨c, ⟨π₀, π₁, τR, τ₀, c₀, -, hp, hθ, ht, hpo, -⟩, -⟩ := hinv.2.2.1.nursery l hl
    exact ⟨τR, hθ, hp ▸ PathOf.append ht hpo⟩
  have hNo : ∀ l ∈ No, ∃ o, AObs DD Θ Ao l.pos o := fun l hl =>
    ((cor_rooted_nursery_keyed hrt hcc).2.2 hsort).2 l hl (D.pending_paths hccD hNpaths l hl)
  have hkeys : ∀ R, (A R).isSome → ∃ o, AObs DD Θ Ao ⟨R, []⟩ o := by
    intro R hR
    have hθ : (Θ R).isSome := hinv.2.2.2.1 R (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, by simp [invScope], hR⟩))))
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hθ
    exact AObs.defined hAo ((lem_aenv_domain_grows D hccD).1 hR) ⟨τ, hτ, .nil τ⟩
  have hout := lem_output_atoms D hccD
  -- lem:allocpos-step at D-Case
  have hAP := ((lem_allocpos_step hMwf (BStep.case (DD := DD) (FD := FD) (whole := .case (.locval ls) pats)
    Θ S M ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd hf₀ self
    hLfs hLnd hfresh hpos hxnd hand hcd hnc (caseReduct_eq_open hsb hpat _ _ _ _) hinv.1.2)).2 (Or.inr ⟨_, _, rfl⟩)).2
  subst hm
  obtain ⟨hlS, ⟨τR, hR, hτ⟩, -⟩ := ca_facts hwf D hccD hpat hK
  obtain ⟨D₀⟩ := ca_typing hwf D hccD hΓ hgr hsb hpat hK hLfs hLnd hfresh hWF
  have hmem : Pat.mk K bs eκ ∈ pats := by
    obtain ⟨hκ, hpκ⟩ := List.getElem?_eq_some_iff.1 hpat
    exact hpκ ▸ List.getElem_mem hκ
  set key : ℕ → Loc := fun h => ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K (numFactored τs τ) h⟩ with hkey
  set val : ℕ → Cursor := fun h => (caseCursors cj f).getD h (.mk 0 fun _ => none) with hval
  have hLget : ∀ h < τs.length, Lfs.getD h ⟨0⟩ ∈ Lfs := fun h hh => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  have hinj : ∀ h₁ < τs.length, ∀ h₂ < τs.length, (key h₁).atom = (key h₂).atom → h₁ = h₂ := by
    intro h₁ hh₁ h₂ hh₂ he
    simp only [key, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show h₁ < Lfs.length by omega),
      List.getElem?_eq_getElem (show h₂ < Lfs.length by omega), Option.getD_some] at he
    exact (hLnd.getElem_inj_iff).1 he
  have hfrM : ∀ h < τs.length, (key h).atom ∉ M.atoms := fun h hh => (hfresh _ (hLget h hh)).1
  have hentry := fun h (hh : h < τs.length) => case_entry_vwf hwf hK rfl hp fac self hR hτ hh
  have hlE : ls.pos.region ∈ (Expr.case (.locval ls) pats).regions :=
    List.mem_append_left _ (List.mem_map.2 ⟨ls, by simp [Expr.locs, Val.locs], rfl⟩)
  -- the extended location map
  have hMM : ∀ l : Loc, l.atom ∉ {a | a ∈ Lfs} → M.extendList (entries τs.length key val) l = M l :=
    fun l hl => extend_old fun h hh he => hl (he ▸ hLget h hh)
  have hMwf'' : MEnv.WF DD Θ (M.extendList (entries τs.length key val)) :=
    MEnv.WF.extend hMwf hinj hfrM fun h hh => by
      obtain ⟨τR', τh, c', hR', hτ', ⟨V⟩⟩ := hentry h hh
      exact ⟨τR', τh, hR', hτ', V.isCursor⟩
  -- rp:invariant, store well-formedness: the old clauses read old bindings
  -- (`StoreWF.freshM`); awf:unstarted through `AllocPos M'' = AllocPos M`
  have hX : ∀ a ∈ {a | a ∈ Lfs}, a ∉ LocSet.atoms Sg ∧ a ∉ C.atoms ∧ a ∉ A.atoms ∧
      a ∉ LocSet.atoms N ∧ a ∉ LocSet.atoms U := fun a ha => by
    obtain ⟨-, h2, h3, h4, h5, h6⟩ := (lem_env_in_config (S := S) hgr).1 a ⟨(hfresh a ha).1, hWF a ha, (hfresh a ha).2.2⟩
    exact ⟨h2, h3, h4, h5, h6⟩
  have hun : ∀ R, A R = some .unstarted → ∀ Lx π, RegPath DD Θ R π →
      ¬ MDef DD Θ (M.extendList (entries τs.length key val)) ⟨Lx, ⟨R, π⟩⟩ := by
    intro R hRu Lx π hπ hdef
    have hmem : (⟨R, π⟩ : Pos) ∈ AllocPos DD Θ (M.extendList (entries τs.length key val)) := ⟨Lx, hdef⟩
    rw [hAP] at hmem
    obtain ⟨Lx', hd'⟩ := hmem
    exact hinv.2.2.1.allocation.1 R hRu Lx' π hπ hd'
  have hswf₀ := StoreWF.freshM hinv.2.2.1 hMM hX hAP hun
  -- swf:complete at the new members: bound to `c_h`, which `fac`/`self` traverse
  have hswf : StoreWF DD Θ (Sg ∪ caseNewSg Lfs ls.pos K (numFactored τs τ) τs.length) C A N U
      (M.extendList (entries τs.length key val)) S := by
    refine ⟨fun l hl => ?_, hswf₀.constraints, hswf₀.allocation, hswf₀.nursery, hswf₀.claimsWalk,
      hswf₀.claimsCover, hswf₀.claimsDisjoint, hswf₀.chains, hswf₀.entryMax, hswf₀.nodeOrder,
      hswf₀.cursorCut, hswf₀.straddler, hswf₀.memberFront, hswf₀.nurseryCross⟩
    rcases hl with hl | ⟨h, hh, rfl⟩
    · exact hswf₀.complete l hl
    · obtain ⟨τR', τh, c', hR', hτ', hV⟩ := hentry h hh
      have hres : MRes DD Θ (M.extendList (entries τs.length key val)) (key h) (val h) :=
        MRes.of_key (extend_new hinj hh) hR' hτ'
      exact ⟨⟨_, hres⟩, τh, val h, c', ⟨τR', hR', hτ'⟩, hres, hV⟩
  have hSgR : ∀ l ∈ Sg ∪ caseNewSg Lfs ls.pos K (numFactored τs τ) τs.length,
      l ∈ Sg ∨ (l.atom ∈ MEnv.atoms (M.extendList (entries τs.length key val)) ∧
        l.pos.region = ls.pos.region) := by
    rintro l (hl | ⟨h, hh, rfl⟩)
    · exact Or.inl hl
    · exact Or.inr ⟨⟨key h, by rw [extend_new hinj hh]; rfl, rfl⟩, casePos_region ..⟩
  have hbody : ∀ R ∈ eκ.regions, R ∈ (Expr.case (.locval ls) pats).regions := by
    intro R hR
    simp only [Expr.regions, List.mem_append, locRegions, List.mem_map] at hR ⊢
    rcases hR with ⟨l, hl, rfl⟩ | hR
    · exact Or.inl ⟨l, (case_body_locs_sublist hmem).subset hl, rfl⟩
    · exact Or.inr ((case_body_bare_sublist hmem).subset hR)
  have D'' : HasType DD FD Θ ⟨Γ, Sg ∪ caseNewSg Lfs ls.pos K (numFactored τs τ) τs.length, C, A, N, U, Ao,
      Renaming.id.locSet No, Renaming.id.locSet Uo ∪ ∅,
      caseReduct eκ bs Lfs ls.pos K (numFactored τs τ) τs.length, Renaming.id.lty t⟩ :=
    D₀.cast (by rw [Renaming.locSet_id, Renaming.locSet_id, Renaming.lty_id, Set.union_empty])
  refine ⟨D'', ?_, hsort, hAo, ?_⟩
  swap
  · -- the sorts carried: `M''` of its sort, `Σ''` finite
    rintro ⟨hΘ, -, hSgf, hC, hAf, hN, hU, hAw⟩
    refine ⟨hΘ, hMwf'', hSgf.union (((Set.finite_lt_nat τs.length).image key).subset ?_), hC, hAf, hN, hU, hAw⟩
    rintro l ⟨h, hh, rfl⟩
    exact ⟨h, hh, rfl⟩
  simp only [ReductPackageAt, BStep.renaming]
  refine ⟨fun R τ h => h, fun l hl => absurd hl (Set.notMem_empty l),
    fun l _ h => by simp [BStep.lrFresh] at h, ?settled, ?grounded, ?singly, ?inv, ?senv, fun l le h => h,
    ?newkey, ?agree₁, ?agree₂, ?entries, fun R h => by simp [BStep.lrFresh] at h,
    fun q => Or.inl fun _ => Iff.rfl,
    fun _ _ _ _ ⟨_, _, hq⟩ => absurd (fun _ => Iff.rfl) hq, ?pend, ?fwd, ?loc⟩
  case settled => rw [Renaming.locSet_id, Renaming.locSet_id, Set.union_empty]; exact hset
  case grounded =>
    exact ca_grounded hwf D hccD hinv.2.2.1 hsort hΓ hgr hpat hK (fun l c hc => extend_mono hfrM hc) hSgR
      (caseReduct_regions ..).2
  case singly =>
    unfold caseReduct Expr.substVec
    exact SinglyBound.caseReduct hmem hsb (hn.trans hLfs.symm).symm
      (fun a ha => ⟨(hfresh a ha).2.1, (hfresh a ha).2.2⟩) _ fun l hl => by
        obtain ⟨h, hh, rfl⟩ := caseVals_locs hl
        exact ⟨hLget h hh, casePos_region ..⟩
  case inv =>
    refine ⟨by rw [hAP]; exact hinv.1, hwf, hswf, Adequate.reduct hinv.2.2.2
      (caseReduct_adeq hmem _ _ _) ?_ ?_⟩
    · rintro R ⟨l, hl | ⟨h, hh, rfl⟩, rfl⟩
      · exact ⟨l, hl, rfl⟩
      · exact ⟨ls, hlS, (casePos_region ..).symm⟩
    · rintro R ⟨l, hs, rfl⟩
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
      rcases extend_cases hinj hc with h | ⟨h, hh, rfl, -⟩
      · exact Or.inl ⟨l, by simp [h], rfl⟩
      · exact Or.inr ⟨ls, hlS, (casePos_region ..).symm⟩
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
    intro n ev hn hev
    rw [List.getElem?_eq_none hn] at hev; cases hev
  case loc =>
    simp only [Renaming.locSet_id]
    refine ⟨fun l hl => absurd hl (Set.notMem_empty l), fun l' h h' => ?_, fun l' h h' => absurd h h',
      fun l' h h' => absurd h h', fun l' le h h' => ?_, fun R h h' => ?_, fun ρ l₁ l₂ h₁ h₂ hne => ?_,
      fun ρ l₁ l₂ h₁ h₂ hne => ?_, fun R h h' => ?_⟩
    · rcases h with h | ⟨h, hh, rfl⟩
      · exact absurd h h'
      · exact ⟨Or.inr (hLget h hh), Or.inl (by rw [casePos_region]; exact hlE)⟩
    · simp [Renaming.cenv] at h'; rw [h'] at h; cases h
    · simp [Renaming.aenv] at h'; rw [h'] at h; cases h
    · exact absurd (Obs.loc.inj (AObs.functional h₁ h₂)) hne
    · exact absurd (Obs.loc.inj (AObs.functional h₁ h₂)) hne
    · simp [Renaming.aenv] at h'; rw [h'] at h; cases h

/-- lem:preservation-ca, read as def:reduct-package states it (some components
and derivation). -/
theorem lem_preservation_ca_package (b : Boot) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {Ao : AEnv} {No Uo : LocSet} {ls : Loc} {pats : List Pat} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .case (.locval ls) pats, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet}
    (hinv : WfInv DD FD Θ b Γ Sg C A N U M S (.case (.locval ls) pats))
    (hset : DischargedAgainst N Ntgt Utgt)
    {F : Ctx} (hgr : Grounded FD Γ Sg C A N U M (F.fill (.case (.locval ls) pats)))
    (hΓ : LocsIn Γ Sg)
    (hsb : SinglyBound (.case (.locval ls) pats) FD b.L b.R)
    {Droot : Node Θ DD FD} (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M b.L b.R ⟨_, D⟩ Droot)
    (hcc : Droot.2.ClauseComplete)
    (hsort : AEnv.WF DD Θ Droot.1.A) (hMwf : MEnv.WF DD Θ M)
    {i : ℕ} {CF : Key → Option Cursor} {K : Con} {τ : Ty} {τs : List Ty} {κ : ℕ}
    {bs : List (Var × LTy)} {eκ : Expr} {m p : ℕ}
    {d : Fin (m + 1) → Cursor} {cj g : Fin m → Cursor} {f : Fin (p + 1) → Cursor} {Lfs : List Atom}
    (hc : MRes DD Θ M ls (.mk i CF)) (hread : Holds S ls.pos i K) (hK : InCtors DD τ K τs)
    (hpat : pats[κ]? = some (.mk K bs eκ))
    (_huniq : ∀ κ' bs' e', pats[κ']? = some (.mk K bs' e') → κ' = κ) (hn : bs.length = τs.length)
    (_hbty : ∀ h (hh : h < bs.length) (hh' : h < τs.length), bs[h].2.ty = τs[h]) (hm : m = numFactored τs τ)
    (hp : p = τs.length - m) (hd₀ : d 0 = .mk i CF)
    (hcj : ∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j))
    (fac : (j : Fin m) → VWF DD S (ls.pos.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j))
    (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j))
    (hf₀ : f 0 = (d (Fin.last m)).tagNext)
    (self : (k : Fin p) → VWF DD S ls.pos (f k.castSucc) τ (f k.succ))
    (hLfs : Lfs.length = τs.length) (hLnd : Lfs.Nodup)
    (hfresh : ∀ a ∈ Lfs, FreshAtomDyn FD M (.case (.locval ls) pats) a)
    (hpos : ∀ h (hh : h < bs.length), (bs[h]'hh).2.loc.pos = casePos ls.pos K m h)
    (hxnd : (bs.map fun b : Var × LTy => b.1).Nodup)
      (hand : (bs.map fun b : Var × LTy => b.2.loc.atom).Nodup) (hcd : eκ.ClauseDistinct)
    (hnc : ¬ Clash ((List.range τs.length).map fun h =>
        Val.locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩)
      (eκ.openAtoms ((bs.map fun b : Var × LTy => b.2.loc.atom).zip Lfs)))
    (hWF : ∀ a ∈ Lfs, a ∉ (F.fill (.case (.locval ls) pats)).atoms) :
    ReductPackage b Θ _ D Ntgt Utgt S M Θ S
      (M.extendList (entries τs.length (fun h => ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩)
        (fun h => (caseCursors cj f).getD h (.mk 0 fun _ => none))))
      (caseReduct eκ bs Lfs ls.pos K m τs.length) F .hole (.case (.locval ls) pats)
      (caseReduct eκ bs Lfs ls.pos K m τs.length)
      (BStep.case (whole := .case (.locval ls) pats) Θ S M ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs
        hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc (caseReduct_eq_open hsb hpat _ _ _ _) hinv.1.2) :=
  let ⟨D'', h⟩ := lem_preservation_ca b D hinv hset hgr hΓ hsb hrt hcc hsort hMwf hc hread hK hpat _huniq hn _hbty hm hp
    hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc hWF
  ⟨_, _, _, _, _, _, ∅, D'', h.1⟩

end SoCal

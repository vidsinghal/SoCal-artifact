/-
The callers of lem:transport: its region-key avoidance hypothesis,
discharged at each application in lem:preservation-ap and
lem:preservation-le from hypotheses those lemmas already carry.

Applications:
* (AP) lem:preservation-ap, *Transport*: the carried body derivation, subject
  the D-App reduct `e''`, carried to `A''`. Every region `e''` binds is one the
  call's supply chose, outside `dom Θ` (`app_reduct_rb_fresh`), while every key
  of `A₁` is typed by `Θ` (adequacy's coverage), so the hypothesis holds
  (`app_transport_hkey`).
* (LE-R) lem:preservation-le, *Restoring them*: the inner package's
  derivation, subject `e₁''`, carried to its input with one key `R_d ∈ Q'`
  restored. `R_d` occurs in `e₂` and not in `e₁`, and `e₁''` binds only
  regions of `e₁` or fresh ones (`le_restore_hkey`).
* (LE-C) lem:preservation-le, *Reconciling the allocation environments*:
  `D₂`, subject `e₂`, carried from `A₁ρ` to `A₁'''^{+Q'}`. A key of the latter
  outside `A₁ρ` is a key the inner derivation's input adds (locally provided:
  a region of `e₁` or a fresh one, package item 13) or one its output adds
  (a region `e₁''` binds, `HasType.outKeys`), and neither is bound in `e₂`
  (`le_continuation_hkey`).
-/
import SoCal.Results.RegionBinders

namespace SoCal

variable {DD : Decls} {FD : List FunDecl}

/-! ### Occurrence counts -/

theorem Pat.listLocs_count_le {p : Pat} {ps : List Pat} (hp : p ∈ ps) (l : Loc) :
    (locRegions p.locs).count l.pos.region ≤ (locRegions (Pat.listLocs ps)).count l.pos.region := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    simp only [Pat.listLocs, locRegions, List.map_append, List.count_append] at ih ⊢
    rcases List.mem_cons.1 hp with rfl | hp
    · omega
    · have := ih hp; omega

theorem Pat.count_regions_le {p : Pat} {ps : List Pat} (hp : p ∈ ps) (R : Region) :
    (locRegions p.locs).count R ≤ (locRegions (Pat.listLocs ps)).count R ∧
      p.bareRegions.count R ≤ (Pat.listBareRegions ps).count R := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    simp only [Pat.listLocs, Pat.listBareRegions, locRegions, List.map_append, List.count_append] at ih ⊢
    rcases List.mem_cons.1 hp with rfl | hp
    · omega
    · have := ih hp; omega

/-- A binder's region occurs in the term once more than in the binder's body. -/
theorem Expr.count_binder : ∀ (e : Expr) (R : Region) (b : Expr), (R, b) ∈ e.regionBinders →
    b.regions.count R + 1 ≤ e.regions.count R := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ R b, (R, b) ∈ p.regionBinders →
      b.regions.count R + 1 ≤ (locRegions p.locs ++ p.bareRegions).count R)
    (motive_3 := fun ps => ∀ R b, (R, b) ∈ Pat.listRegionBinders ps →
      b.regions.count R + 1 ≤ (locRegions (Pat.listLocs ps) ++ Pat.listBareRegions ps).count R) with
  | val v => intro R b h; simp [Expr.regionBinders] at h
  | app f ls vs => intro R b h; simp [Expr.regionBinders] at h
  | datacon K l vs => intro R b h; simp [Expr.regionBinders] at h
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro R b h
    simp only [Expr.regionBinders, List.mem_append] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.count_append, List.count_cons] at ih₁ ih₂ ⊢
    rcases h with h | h
    · have := ih₁ R b h; omega
    · have := ih₂ R b h; omega
  | letloc l le e ih =>
    intro R b h
    simp only [Expr.regionBinders] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.count_append, List.count_cons] at ih ⊢
    have := ih R b h; omega
  | letregion R' τ e ih =>
    intro R b h
    simp only [Expr.regionBinders, List.mem_cons, Prod.mk.injEq] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_append,
      List.count_append, List.count_cons] at ih ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · simp; exact Nat.le_of_eq (Nat.add_assoc _ _ _)
    · have := ih R b h; split_ifs <;> omega
  | case v ps ih =>
    intro R b h
    simp only [Expr.regionBinders] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_append,
      List.count_append] at ih ⊢
    have := ih R b h; omega
  | mk K bs e ih =>
    rename_i R b h
    simp only [Pat.regionBinders] at h
    simp only [Pat.locs, Pat.bareRegions, locRegions, List.map_append, List.count_append,
      Expr.regions] at ih ⊢
    have := ih R b h; omega
  | nil => rename_i R b h; simp [Pat.listRegionBinders] at h
  | cons p ps ihp ihps =>
    rename_i R b h
    simp only [Pat.listRegionBinders, List.mem_append] at h
    simp only [Pat.listLocs, Pat.listBareRegions, locRegions, List.map_append, List.count_append] at ihp ihps ⊢
    rcases h with h | h
    · have := ihp R b h; omega
    · have := ihps R b h; omega

theorem Ctx.count_fill (E : Ctx) (r : Expr) (R : Region) : r.regions.count R ≤ (E.fill r).regions.count R := by
  induction E with
  | hole => simp [Ctx.fill]
  | letC x t E e₂ ih =>
    simp only [Ctx.fill, Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
      List.map_append, List.count_append, List.count_cons] at ih ⊢
    omega

theorem Ctx.regionBinders_fill (E : Ctx) (r : Expr) {p : Region × Expr} (h : p ∈ r.regionBinders) :
    p ∈ (E.fill r).regionBinders := by
  induction E with
  | hole => exact h
  | letC x t E e₂ ih => simp [Ctx.fill, Expr.regionBinders, ih]

theorem Expr.regions_mem_of_count {e : Expr} {R : Region} (h : 0 < e.regions.count R) : R ∈ e.regions :=
  List.count_pos_iff.1 h

/-- Scope discipline at a `let` of the whole term: a region occurring in its
bound expression is bound by no binder of its continuation. -/
theorem singlyBound_let_scope {whole : Expr} {L : Atom} {R₀ : Region} (hsb : SinglyBound whole FD L R₀)
    (C : Ctx) {x : Var} {t : LTy} {e₁ e₂ : Expr} (hw : whole = C.fill (.letE x t e₁ e₂)) :
    ∀ R ∈ e₁.regions, R ∉ e₂.boundRegions := by
  intro R hR hb
  obtain ⟨⟨R', b⟩, hb', rfl⟩ := List.mem_map.1 hb
  have hbin : (R', b) ∈ whole.regionBinders := by
    rw [hw]; apply Ctx.regionBinders_fill; simp [Expr.regionBinders, hb']
  have hscope := hsb.2.2.2.1 _ hbin
  have h₂ := Expr.count_binder e₂ R' b hb'
  have h₁ : 0 < e₁.regions.count R' := List.count_pos_iff.2 hR
  have hle := Ctx.count_fill C (.letE x t e₁ e₂) R'
  rw [← hw] at hle
  have hlet : e₁.regions.count R' + e₂.regions.count R' ≤ (Expr.letE x t e₁ e₂).regions.count R' := by
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.count_append, List.count_cons]
    omega
  simp only at hscope
  omega

/-! ### Key sets under the step renamings -/

/-- The region map of a step renaming. -/
def Renaming.regionMap : Renaming → Region → Region
  | .region R Rf => Region.rename R Rf
  | _ => fun R => R

theorem Renaming.aenv_isSome (ρ : Renaming) (A : AEnv) (R' : Region) :
    (ρ.aenv A R').isSome ↔ ∃ R, ρ.regionMap R = R' ∧ (A R).isSome := by
  cases ρ with
  | id => simp [Renaming.aenv, Renaming.regionMap]
  | atom L Lf => simp [Renaming.aenv, Renaming.regionMap, AtomRen.aenv]
  | region R Rf =>
    simp only [Renaming.aenv, Renaming.regionMap, RegRen.aenv, mapKeys]
    split_ifs with h
    · simp only [Option.isSome_map]
      exact ⟨fun _ => ⟨_, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩,
        fun _ => (Classical.choose_spec h).2⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact h

theorem Renaming.aenv_keys_mono (ρ : Renaming) {A A' : AEnv} (h : ∀ R, (A R).isSome → (A' R).isSome)
    (R' : Region) : (ρ.aenv A R').isSome → (ρ.aenv A' R').isSome := by
  rw [ρ.aenv_isSome, ρ.aenv_isSome]
  rintro ⟨R, hR, hA⟩; exact ⟨R, hR, h R hA⟩

theorem Renaming.aenv_fixed (ρ : Renaming) {A : AEnv} {R : Region} (hA : (A R).isSome) (hfix : ρ.regionMap R = R) :
    (ρ.aenv A R).isSome := (ρ.aenv_isSome A R).2 ⟨R, hfix, hA⟩

/-- The region a step renaming renames stands in the redex. -/
theorem BStep.renaming_region_fix {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta}
    {S' : Store} {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') {R : Region}
    (hR : R ∉ r.regions) : B.renaming.regionMap R = R := by
  cases B with
  | letRegion R₀ τ e Rf hfresh =>
    simp only [BStep.renaming, Renaming.regionMap, Region.rename]
    rw [if_neg]; rintro rfl; exact hR (by simp [Expr.regions, Expr.bareRegions])
  | _ => simp [BStep.renaming, Renaming.regionMap]

/-! ### Declaredness read off binder-sensitive adequacy -/

theorem LocAdeq.declaredAt {Θ : Theta} {l : Loc} (h : LocAdeq DD Θ l) : DeclaredAt DD Θ l.pos.region := by
  obtain ⟨τ, hτ, hd⟩ := h
  intro τ' hτ'; rw [hτ] at hτ'; cases hτ'; exact hd

theorem DeclaredAt.update_ne {Θ : Theta} {R R' : Region} {τ : Ty} (hne : R' ≠ R)
    (h : DeclaredAt DD (Function.update Θ R (some τ)) R') : DeclaredAt DD Θ R' := by
  intro τ' hτ'; exact h τ' (by rw [Function.update_of_ne hne]; exact hτ')

theorem DeclaredAt.of_none {Θ : Theta} {R : Region} (h : Θ R = none) : DeclaredAt DD Θ R := by
  intro τ hτ; rw [h] at hτ; cases hτ

mutual
/-- Binder-sensitive adequacy of a subject gives declaredness at every
region it names that `Θ` types (a region a `letregion` of the subject binds is
outside `dom Θ`), and declares every `letregion` annotation. -/
theorem Expr.adeq_declared : ∀ (e : Expr) {Θ : Theta}, Expr.Adeq DD Θ e →
    (∀ l ∈ e.locs, DeclaredAt DD Θ l.pos.region) ∧ (∀ R ∈ e.bareRegions, DeclaredAt DD Θ R) ∧
      ∀ p ∈ e.letregions, Declared DD p.2
  | .val v, _, h => by
    refine ⟨fun l hl => ?_, by simp [Expr.bareRegions], by simp [Expr.letregions]⟩
    cases v with
    | var x => simp [Expr.locs, Val.locs] at hl
    | locval l' =>
      simp only [Expr.locs, Val.locs, List.mem_singleton] at hl; subst hl; exact LocAdeq.declaredAt h
  | .app _ ls vs, _, h => by
    refine ⟨fun l hl => ?_, by simp [Expr.bareRegions], by simp [Expr.letregions]⟩
    simp only [Expr.locs, List.mem_append, List.mem_flatMap] at hl
    rcases hl with hl | ⟨v, hv, hl⟩
    · exact LocAdeq.declaredAt (h.1 l hl)
    · have := h.2 v hv
      cases v with
      | var x => simp [Val.locs] at hl
      | locval l' => simp only [Val.locs, List.mem_singleton] at hl; subst hl; exact LocAdeq.declaredAt this
  | .datacon _ l₀ vs, _, h => by
    refine ⟨fun l hl => ?_, by simp [Expr.bareRegions], by simp [Expr.letregions]⟩
    simp only [Expr.locs, List.mem_cons, List.mem_flatMap] at hl
    rcases hl with rfl | ⟨v, hv, hl⟩
    · exact LocAdeq.declaredAt h.1
    · have := h.2 v hv
      cases v with
      | var x => simp [Val.locs] at hl
      | locval l' => simp only [Val.locs, List.mem_singleton] at hl; subst hl; exact LocAdeq.declaredAt this
  | .letE _ t e₁ e₂, _, h => by
    obtain ⟨a₁, b₁, c₁⟩ := Expr.adeq_declared e₁ h.2.1
    obtain ⟨a₂, b₂, c₂⟩ := Expr.adeq_declared e₂ h.2.2
    refine ⟨fun l hl => ?_, fun R hR => ?_, fun p hp => ?_⟩
    · simp only [Expr.locs, List.mem_cons, List.mem_append] at hl
      rcases hl with rfl | hl | hl
      · exact LocAdeq.declaredAt h.1.1
      · exact a₁ l hl
      · exact a₂ l hl
    · simp only [Expr.bareRegions, List.mem_append] at hR
      rcases hR with hR | hR
      · exact b₁ R hR
      · exact b₂ R hR
    · simp only [Expr.letregions, List.mem_append] at hp
      rcases hp with hp | hp
      · exact c₁ p hp
      · exact c₂ p hp
  | .letloc l₀ le e, _, h => by
    obtain ⟨a, b, c⟩ := Expr.adeq_declared e h.2.2
    refine ⟨fun l hl => ?_, fun R hR => ?_, fun p hp => c p (by simpa [Expr.letregions] using hp)⟩
    · simp only [Expr.locs, List.mem_cons, List.mem_append] at hl
      rcases hl with rfl | hl | hl
      · exact LocAdeq.declaredAt h.1
      · have hle := h.2.1
        cases le with
        | start R τ => simp [LocExpr.locs] at hl
        | advTags l' K =>
          simp only [LocExpr.locs, List.mem_singleton] at hl; subst hl; exact LocAdeq.declaredAt hle
        | after t =>
          simp only [LocExpr.locs, List.mem_singleton] at hl; subst hl; exact LocAdeq.declaredAt hle.1
        | advField l' K j t =>
          simp only [LocExpr.locs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact LocAdeq.declaredAt hle.1
          · exact LocAdeq.declaredAt hle.2.1
      · exact a l hl
    · simp only [Expr.bareRegions, List.mem_append] at hR
      rcases hR with hR | hR
      · have hle := h.2.1
        cases le with
        | start R' τ =>
          simp only [LocExpr.bareRegions, List.mem_singleton] at hR; subst hR
          intro τ' hτ'; rw [hle.1] at hτ'; cases hτ'; exact hle.2
        | _ => simp [LocExpr.bareRegions] at hR
      · exact b R hR
  | .letregion R τ e, Θ, h => by
    obtain ⟨a, b, c⟩ := Expr.adeq_declared e h.2.2
    have hR := h.1
    refine ⟨fun l hl => ?_, fun R' hR' => ?_, fun p hp => ?_⟩
    · by_cases he : l.pos.region = R
      · rw [he]; exact DeclaredAt.of_none hR
      · exact (a l (by simpa [Expr.locs] using hl)).update_ne he
    · by_cases he : R' = R
      · rw [he]; exact DeclaredAt.of_none hR
      · simp only [Expr.bareRegions, List.mem_cons] at hR'
        rcases hR' with rfl | hR'
        · exact absurd rfl he
        · exact (b R' hR').update_ne he
    · simp only [Expr.letregions, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h.2.1
      · exact c p hp
  | .case v ps, _, h => by
    obtain ⟨a, b, c⟩ := Pat.listAdeq_declared ps h.2
    refine ⟨fun l hl => ?_, fun R hR => b R (by simpa [Expr.bareRegions] using hR),
      fun p hp => c p (by simpa [Expr.letregions] using hp)⟩
    simp only [Expr.locs, List.mem_append] at hl
    rcases hl with hl | hl
    · cases v with
      | var x => simp [Val.locs] at hl
      | locval l' => simp only [Val.locs, List.mem_singleton] at hl; subst hl; exact LocAdeq.declaredAt h.1
    · exact a l hl
theorem Pat.listAdeq_declared : ∀ (ps : List Pat) {Θ : Theta}, Pat.listAdeq DD Θ ps →
    (∀ l ∈ Pat.listLocs ps, DeclaredAt DD Θ l.pos.region) ∧
      (∀ R ∈ Pat.listBareRegions ps, DeclaredAt DD Θ R) ∧ ∀ p ∈ Pat.listLetregions ps, Declared DD p.2
  | [], _, _ => by simp [Pat.listLocs, Pat.listBareRegions, Pat.listLetregions]
  | p :: ps, _, h => by
    obtain ⟨a₁, b₁, c₁⟩ := Pat.adeq_declared p h.1
    obtain ⟨a₂, b₂, c₂⟩ := Pat.listAdeq_declared ps h.2
    refine ⟨fun l hl => ?_, fun R hR => ?_, fun q hq => ?_⟩
    · simp only [Pat.listLocs, List.mem_append] at hl
      rcases hl with hl | hl
      · exact a₁ l hl
      · exact a₂ l hl
    · simp only [Pat.listBareRegions, List.mem_append] at hR
      rcases hR with hR | hR
      · exact b₁ R hR
      · exact b₂ R hR
    · simp only [Pat.listLetregions, List.mem_append] at hq
      rcases hq with hq | hq
      · exact c₁ q hq
      · exact c₂ q hq
theorem Pat.adeq_declared : ∀ (p : Pat) {Θ : Theta}, Pat.adeq DD Θ p →
    (∀ l ∈ p.locs, DeclaredAt DD Θ l.pos.region) ∧ (∀ R ∈ p.bareRegions, DeclaredAt DD Θ R) ∧
      ∀ q ∈ p.letregions, Declared DD q.2
  | .mk K bs e, _, h => by
    obtain ⟨a, b, c⟩ := Expr.adeq_declared e h.2
    refine ⟨fun l hl => ?_, fun R hR => b R (by simpa [Pat.bareRegions] using hR),
      fun q hq => c q (by simpa [Pat.letregions] using hq)⟩
    simp only [Pat.locs, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨b', hb', rfl⟩ | hl
    · exact LocAdeq.declaredAt (h.1 b' hb').1
    · exact a l hl
end

/-- Every region a subject names is declared at `Θ` where `Θ` types it. -/
theorem Expr.adeq_declaredAt {Θ : Theta} {e : Expr} (h : Expr.Adeq DD Θ e) :
    ∀ R ∈ e.regions, DeclaredAt DD Θ R := by
  intro R hR
  simp only [Expr.regions, locRegions, List.mem_append, List.mem_map] at hR
  rcases hR with ⟨l, hl, rfl⟩ | hR
  · exact (Expr.adeq_declared e h).1 l hl
  · exact (Expr.adeq_declared e h).2.1 R hR

/-! ### What the inner reduct package supplies -/

variable {Θ : Theta}

/-- The reduct package's derivation is clause-complete: its item 7 carries
`⊢wfdecl`, adequacy's declaredness at its variable environment's regions, and
the binder-sensitive adequacy of its subject, which declares the regions
the subject names and its `letregion` annotations; lem:clause-complete-declared
applies. -/
theorem ReductPackage.cc_of_invariant {b : Boot} {Θ'' : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A : AEnv} {N U : LocSet} {M : MEnv} {S : Store} {J : Judg} (D : HasType DD FD Θ'' J)
    (hinv : WfInv DD FD Θ'' b Γ Sg C A N U M S J.e) (hΓ : J.Γ = Γ) : D.ClauseComplete := by
  obtain ⟨-, hwf, -, hadq⟩ := hinv
  have hsub : Expr.Adeq DD Θ'' J.e := hadq.2.2.1.1 J.e (by simp [invScope])
  refine lem_clause_complete_declared hwf D (fun R hR => ?_) (Expr.adeq_declared J.e hsub).2.2
  rcases hR with hR | hR
  · exact Expr.adeq_declaredAt hsub R hR
  · intro τ hτ
    obtain ⟨τ', hτ', hd⟩ := hadq.2.2.2.2.2.2.2.1 R (by
      simp only [AdeqScope.compRegions, invScope, List.mem_singleton, Set.mem_setOf_eq]
      exact Or.inl ⟨Γ, rfl, hΓ ▸ hR⟩)
    rw [hτ] at hτ'; cases hτ'; exact hd

/-! ### (AP) lem:preservation-ap -/

/-- The D-App reduct's region binders are regions its supply chose, each
outside `dom Θ` (def:fresh-dynamic). A function body may bind regions
(`SoCal.Examples.Legal.L21.funOk`), so the reduct may as well. -/
theorem app_reduct_rb_fresh {whole : Expr} {S : Store} {M : MEnv} {f : Var} {locs : List Loc}
    {vs : List Val} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.app f locs vs) Θ' S' M' r') :
    ∀ R ∈ r'.boundRegions, Θ R = none := by
  intro R hR
  rcases B.rb_reduct R hR with h | h
  · simp [Expr.boundRegions, Expr.regionBinders] at h
  · cases B with
    | app _ _ _ ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr =>
      exact (hs.2.2.2.2.1 R h).2.2.2.2

/-- (AP) discharge: lem:transport's region-key hypothesis (`hkey`) holds
at lem:preservation-ap's application, for any source and any replacement whose
keys `Θ` types (adequacy's coverage of the configuration's allocation
environment).
The body may bind regions: Freshen gives them names fresh for the transition,
in particular outside `dom Θ`, hence not keys of `A₁` (`hA₁`). -/
theorem app_transport_hkey {whole : Expr} {S : Store} {M : MEnv} {f : Var} {locs : List Loc}
    {vs : List Val} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.app f locs vs) Θ' S' M' r') (A A₁ : AEnv)
    (hA₁ : ∀ R, (A₁ R).isSome → (Θ R).isSome) :
    ∀ R, (A₁ R).isSome → A R = none → R ∉ r'.boundRegions := by
  intro R h₁ _ h
  have := hA₁ R h₁
  rw [app_reduct_rb_fresh B R h] at this; simp at this

/-! ### (LE-R) lem:preservation-le, restoring the dropped keys -/

/-- The reduct's region binders are its redex's, or fresh. -/
theorem fill_reduct_rb {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') (E' : Ctx) :
    ∀ R ∈ (E'.fill r').boundRegions, R ∈ (E'.fill r).regions ∨ R ∈ B.freshRegions := by
  intro R hR
  rcases (Ctx.boundRegions_fill E' r').1 hR with h | h
  · rcases B.rb_reduct R h with h | h
    · exact Or.inl (Expr.regionBinders_mem_regions ((Ctx.boundRegions_fill E' r).2 (Or.inl h)))
    · exact Or.inr h
  · exact Or.inl (Expr.regionBinders_mem_regions ((Ctx.boundRegions_fill E' r).2 (Or.inr h)))

/-- (LE-R) discharge: a restored key `R_d` (occurring in `e₂`, which the whole
term contains, and not in `e₁ = E'[r]`) is bound by no `letregion` of the inner
reduct `e₁'' = E'[r']`. -/
theorem le_restore_hkey {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') (E' : Ctx) {Rd : Region}
    (hnot : Rd ∉ (E'.fill r).regions) (hwhole : Rd ∈ whole.regions) :
    Rd ∉ (E'.fill r').boundRegions := by
  intro h
  rcases fill_reduct_rb B E' Rd h with h | h
  · exact hnot h
  · exact B.fresh_not_whole Rd h hwhole

/-! ### (LE-C) lem:preservation-le, reconciling the continuation -/

/-- (LE-C) discharge. `D''` is the inner package's derivation (clause-complete,
`ReductPackage.cc_of_invariant`), subject `e₁'' = E'[r']`, input `A''`,
output `A'''`; `Ain` is the inner package's renamed input `ρ(A^{-Q'})`, against
which item 13 says every new key of `A''` is locally provided; `Asrc = ρA₁` is
the continuation's own input, containing `Ain`'s keys and `Q'`. Then every key
of the replacement `A'''^{+Q'}` outside `Asrc` is bound by no `letregion` of
`e₂`. -/
theorem le_continuation_hkey {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ'' : Theta} {S'' : Store}
    {M'' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ'' S'' M'' r') (E' : Ctx) {e₂ : Expr}
    (hscope : ∀ R ∈ (E'.fill r).regions, R ∉ e₂.boundRegions)
    (he₂ : ∀ R ∈ e₂.boundRegions, R ∈ whole.regions)
    {J'' : Judg} (D'' : HasType DD FD Θ'' J'') (he : J''.e = E'.fill r') (hcc : D''.ClauseComplete)
    {Ain Asrc : AEnv} {Q : Finset Region}
    (hloc : ∀ R, (J''.A R).isSome → Ain R = none → R ∈ (E'.fill r).regions ∨ R ∈ B.freshRegions)
    (hin : ∀ R, (Ain R).isSome → (Asrc R).isSome) (hQ : ∀ R ∈ Q, (Asrc R).isSome) :
    ∀ R, ((J''.A'.restoreSet Q) R).isSome → Asrc R = none → R ∉ e₂.boundRegions := by
  intro R hR hsrc hb
  have local_ok : R ∈ (E'.fill r).regions ∨ R ∈ B.freshRegions → False := by
    rintro (h | h)
    · exact hscope R h hb
    · exact B.fresh_not_whole R h (he₂ R hb)
  by_cases hq : R ∈ Q
  · have := hQ R hq; simp [hsrc] at this
  · simp only [AEnv.restoreSet, hq, if_false] at hR
    rcases D''.outKeys hcc R hR with h | h
    · cases hA : Ain R with
      | some _ => have := hin R (by simp [hA]); simp [hsrc] at this
      | none => exact local_ok (hloc R h hA)
    · rw [he] at h
      exact local_ok (fill_reduct_rb B E' R h)

/-! ### The continuation discharge from the inner package and the configuration -/

/-- What (LE-C) reads from the inner reduct package: its derivation is
clause-complete, and every key its input adds against `ρA` is a region of the
redex's subject or one the contraction freshens (item 13). -/
theorem ReductPackage.transport_facts {b : Boot} {J : Judg} {Dstep : HasType DD FD Θ J} {Ntgt Utgt : LocSet}
    {S : Store} {M : MEnv} {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {e'' : Expr} {F E : Ctx} {r r' : Expr}
    {B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r'}
    (h : ReductPackage b Θ J Dstep Ntgt Utgt S M Θ'' S'' M'' e'' F E r r' B) :
    ∃ (Sg'' : LocSet) (C'' : CEnv) (A'' : AEnv) (N'' U'' : LocSet) (A''' : AEnv) (V : LocSet)
      (D'' : HasType DD FD Θ'' ⟨J.Γ, Sg'', C'', A'', N'', U'', A''', B.renaming.locSet J.N',
        B.renaming.locSet J.U' ∪ V, e'', B.renaming.lty J.t⟩),
      D''.ClauseComplete ∧
      ∀ R, (A'' R).isSome → B.renaming.aenv J.A R = none → R ∈ J.e.regions ∨ R ∈ B.freshRegions := by
  obtain ⟨Sg'', C'', A'', N'', U'', A''', V, D'', -, -, -, -, -, -, hinv, -, -, -, -, -, -, -, -, -,
    -, -, hloc⟩ := h
  exact ⟨Sg'', C'', A'', N'', U'', A''', V, D'', ReductPackage.cc_of_invariant D'' hinv rfl,
    fun R h₁ h₂ => (hloc.2.2.2.2.2.1 R h₁ h₂).1⟩

theorem Ctx.regions_fill {E : Ctx} {r : Expr} {R : Region} (h : R ∈ r.regions) : R ∈ (E.fill r).regions :=
  List.count_pos_iff.1 (lt_of_lt_of_le (List.count_pos_iff.2 h) (Ctx.count_fill E r R))

/-- (LE-C), assembled: at the whole configuration term `C[let x = E'[r] in e₂]`
under binder uniqueness and scope discipline, with `D₁` (subject `E'[r]`,
input `A`, output `A₁`) growing `A`'s keys and `Q' ⊆ dom A` of regions not in
`E'[r]`, the inner package's facts give the region-key hypothesis of
lem:transport at the continuation's application. -/
theorem le_continuation_hkey_assembled {whole : Expr} {Lb : Atom} {Rb : Region}
    (hsb : SinglyBound whole FD Lb Rb) (C : Ctx) {x : Var} {t : LTy} (E' : Ctx) {r r' e₂ : Expr}
    (hw : whole = C.fill (.letE x t (E'.fill r) e₂))
    {S : Store} {M : MEnv} {Θ'' : Theta} {S'' : Store} {M'' : MEnv}
    (B : BStep DD FD whole Θ S M r Θ'' S'' M'' r')
    {J'' : Judg} (D'' : HasType DD FD Θ'' J'') (he : J''.e = E'.fill r') (hcc : D''.ClauseComplete)
    {A A₁ : AEnv} (hgrow : ∀ R, (A R).isSome → (A₁ R).isSome) {Q : Finset Region}
    (hQA : ∀ R ∈ Q, (A R).isSome) (hQe : ∀ R ∈ Q, R ∉ (E'.fill r).regions)
    (hloc : ∀ R, (J''.A R).isSome → B.renaming.aenv (A.removeSet Q) R = none →
      R ∈ (E'.fill r).regions ∨ R ∈ B.freshRegions) :
    ∀ R, ((J''.A'.restoreSet Q) R).isSome → B.renaming.aenv A₁ R = none → R ∉ e₂.boundRegions := by
  refine le_continuation_hkey B E' (singlyBound_let_scope hsb C hw) (fun R hR => ?_) D'' he hcc hloc
    (B.renaming.aenv_keys_mono (fun R h => hgrow R (by
      simp only [AEnv.removeSet] at h; split_ifs at h; exacts [absurd h (by simp), h])))
    (fun R hR => B.renaming.aenv_fixed (hgrow R (hQA R hR))
      (B.renaming_region_fix fun h => hQe R hR (Ctx.regions_fill h)))
  rw [hw]
  apply Ctx.regions_fill
  have := Expr.regionBinders_mem_regions hR
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
    List.mem_append, List.mem_cons] at this ⊢
  tauto

end SoCal

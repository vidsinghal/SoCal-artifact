/-
Store well-formedness carried across D-LetLoc-Start: the location map gains the
one key `L_f^R ↦ 0_τ`, `C` gains `L_f^R ↦ start R τ`, `A` starts `R` with the
constant family on `L_f`, and `N` gains that family.
-/
import SoCal.Results.StoreFresh
import SoCal.Results.AllocPosStep

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

section Start

variable {M : MEnv} {Lf : Atom} {R : Region} {τ : Ty} {c : Cursor}

theorem start_hMM (l : Loc) (hl : l.atom ∉ ({Lf} : Set Atom)) :
    Function.update M (Loc.root Lf R) (some c) l = M l :=
  Function.update_of_ne (fun h => hl (by rw [h]; rfl)) _ _

/-- A resolution on the new atom is a projection of `c` along a path of `τ`,
in `R`. -/
theorem start_mres_new (hLf : Lf ∉ M.atoms) (hτ : Θ R = some τ) {ρ : Pos} {c' : Cursor}
    (h : MRes DD Θ (Function.update M (Loc.root Lf R) (some c)) ⟨Lf, ρ⟩ c') :
    ρ.region = R ∧ PathOf DD τ ρ.path ∧ c.proj ρ.path = some c' := by
  obtain ⟨π₀, π₁, τR, τ₀, c₀, hM, hp, hR, h₀, h₁, hc⟩ := h
  by_cases hk : (⟨Lf, ⟨ρ.region, π₀⟩⟩ : Loc) = Loc.root Lf R
  · simp only [Loc.root, Loc.mk.injEq, Pos.mk.injEq, true_and] at hk
    obtain ⟨hreg, rfl⟩ := hk
    have hk' : (⟨Lf, ⟨ρ.region, []⟩⟩ : Loc) = Loc.root Lf R := by simp [Loc.root, hreg]
    rw [hk', Function.update_self, Option.some.injEq] at hM
    subst hM
    cases h₀
    rw [hreg, hτ, Option.some.injEq] at hR
    subst hR
    simp only [List.nil_append] at hp
    exact ⟨hreg, hp ▸ h₁, hp ▸ hc⟩
  · rw [Function.update_of_ne hk] at hM
    exact absurd ⟨_, by rw [hM]; rfl, rfl⟩ hLf

theorem start_mres_intro (hτ : Θ R = some τ) (hc : IsZeroCursor DD τ c) {ρ : Pos}
    (hreg : ρ.region = R) (hp : PathOf DD τ ρ.path) :
    ∃ c', c.proj ρ.path = some c' ∧
      MRes DD Θ (Function.update M (Loc.root Lf R) (some c)) ⟨Lf, ρ⟩ c' := by
  obtain ⟨τ₁, hτ₁⟩ := hp.typeAt
  obtain ⟨c', hc', -⟩ := hc.isCursor.proj hτ₁
  refine ⟨c', hc', [], ρ.path, τ, τ, c, ?_, by simp, hreg ▸ hτ, .nil _, hp, hc'⟩
  have hk : (⟨Lf, ⟨ρ.region, []⟩⟩ : Loc) = Loc.root Lf R := by simp [Loc.root, hreg]
  rw [hk, Function.update_self]

theorem zero_proj_idx (hc : IsZeroCursor DD τ c) {π : Path} {c' : Cursor} (h : c.proj π = some c') :
    c'.idx = 0 :=
  hc.rootAt π c'.idx (by simp [Cursor.rootAt, h])

theorem zero_proj_ix (hc : IsZeroCursor DD τ c) {π : Path} {c' : Cursor} (h : c.proj π = some c')
    (π' : Path) : c'.ix π' = 0 := by
  unfold Cursor.ix
  cases hr : c'.rootAt π' with
  | none => rfl
  | some n =>
    have : c.rootAt (π ++ π') = some n := by
      simp only [Cursor.rootAt] at hr ⊢
      rw [Cursor.proj_append, h]; simpa using hr
    simpa using hc.rootAt _ n this

/-- The read of the new map at a family location. -/
theorem start_mget_new (hLf : Lf ∉ M.atoms) (hτ : Θ R = some τ) (hc : IsZeroCursor DD τ c) {ρ : Pos}
    (hreg : ρ.region = R) (hp : PathOf DD τ ρ.path) {c' : Cursor} (hc' : c.proj ρ.path = some c') :
    MGet DD Θ (Function.update M (Loc.root Lf R) (some c)) ⟨Lf, ρ⟩ = c' ∧
      MRes DD Θ (Function.update M (Loc.root Lf R) (some c)) ⟨Lf, ρ⟩ c' := by
  obtain ⟨c'', h1, h2⟩ := start_mres_intro (M := M) (Lf := Lf) hτ hc hreg hp
  rw [hc'] at h1; cases h1
  refine ⟨?_, h2⟩
  have hex : ∃ x, MRes DD Θ (Function.update M (Loc.root Lf R) (some c)) ⟨Lf, ρ⟩ x := ⟨_, h2⟩
  unfold MGet
  split
  · rename_i hex'
    have := (start_mres_new hLf hτ (Classical.choose_spec hex')).2.2
    rw [hc'] at this; exact (Option.some.inj this).symm
  · exact absurd hex ‹_›

theorem Store.maxIdx_none {S : Store} {ρ : Pos} (h : ∀ e ∈ S, e.1.pos ≠ ρ) : S.maxIdx ρ = -1 := by
  unfold Store.maxIdx
  rw [List.filterMap_eq_nil_iff.2 fun e he => by simp [h e he]]
  rfl

end Start


/-! ### The started allocation environment -/

section StartA

variable {A : AEnv} {R : Region} {Lf : Atom}

theorem aobs_start_eq {ρ : Pos} {o : Obs} (h : AObs DD Θ (A.start DD Θ R Lf) ρ o) (hr : ρ.region = R) :
    o = .loc ⟨Lf, ρ⟩ ∧ RegPath DD Θ R ρ.path := by
  obtain ⟨hp, ⟨hA, -⟩ | ⟨F, L, hF, hL, rfl⟩⟩ := h
  · simp [AEnv.start, hr] at hA
  · simp only [AEnv.start, hr, Function.update_self, Option.some.injEq, AState.started.injEq] at hF
    subst hF
    simp only [constFam] at hL
    split_ifs at hL with hrp
    cases hL
    exact ⟨rfl, hrp⟩

theorem aobs_start_ne {ρ : Pos} {o : Obs} (hr : ρ.region ≠ R) :
    AObs DD Θ (A.start DD Θ R Lf) ρ o ↔ AObs DD Θ A ρ o := by
  unfold AObs AEnv.start; rw [Function.update_of_ne hr]

theorem aobs_start_intro {ρ : Pos} (hr : ρ.region = R) (hp : RegPath DD Θ R ρ.path) :
    AObs DD Θ (A.start DD Θ R Lf) ρ (.loc ⟨Lf, ρ⟩) :=
  ⟨hr ▸ hp, Or.inr ⟨constFam DD Θ R Lf, Lf, by simp [AEnv.start, hr], by simp [constFam, hp], rfl⟩⟩

end StartA

theorem front_N_congr {S : Store} {M : MEnv} {N N' : LocSet} {l : Loc} (h : l ∈ N ↔ l ∈ N') :
    front DD Θ S M N l = front DD Θ S M N' l := by
  unfold front
  dsimp only
  split_ifs <;> first | rfl | (exfalso; rename_i a b; exact b ⟨fun hm => a.1 (h.2 hm), a.2⟩) | (exfalso; rename_i a b; exact a ⟨fun hm => b.1 (h.1 hm), b.2⟩)

theorem front_of_mem {S : Store} {M : MEnv} {N : LocSet} {l : Loc} (hl : l ∈ N) {c : Cursor}
    (hc : MRes DD Θ M l c) (hfun : ∀ c', MRes DD Θ M l c' → c' = c) : front DD Θ S M N l = c := by
  have hM : ∃ c, MRes DD Θ M l c := ⟨c, hc⟩
  unfold front
  simp only [hM, hl, not_true_eq_false, false_and, ↓reduceDIte]
  exact hfun _ (Classical.choose_spec hM)

/-- Store well-formedness carried across D-LetLoc-Start (lem:preservation-ls,
item rp:invariant): `M` gains `L_f^R ↦ 0_τ`, `C` the entry `start R τ` at
`L_f^R`, `A` the constant family on `L_f` at `R` (unstarted before), `N` that
family. The new family's positions are allocated by no binding of `M` and
written by no event of `S` (awf:unstarted, the write log). Every clause is
named as it is discharged. -/
theorem StoreWF.start {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv} {S : Store}
    {Lf : Atom} {R : Region} {τ : Ty} {c : Cursor}
    (h : StoreWF DD Θ Sg C A N U M S) (hW : WriteLog (AllocPos DD Θ M) S)
    (hAR : A R = some .unstarted) (hτ : Θ R = some τ) (hc : IsZeroCursor DD τ c)
    (hLf : Lf ∉ M.atoms) (hSg : Lf ∉ LocSet.atoms Sg) (hC : Lf ∉ C.atoms) (hA : Lf ∉ A.atoms)
    (hN : Lf ∉ LocSet.atoms N) (hU : Lf ∉ LocSet.atoms U) :
    StoreWF DD Θ Sg (Function.update C (Loc.root Lf R) (some (.start R τ))) (A.start DD Θ R Lf)
      (N ∪ rootFamily DD Θ Lf R) U (Function.update M (Loc.root Lf R) (some c)) S := by
  obtain ⟨hcomplete, hcons, halloc, hnur, hwalk, hcover, hdisj, ⟨hch₁, hch₂, hch₃⟩, hmax, hnode, hcut, hstr,
    hmf, hcross⟩ := h
  have hMM : ∀ l : Loc, l.atom ∉ ({Lf} : Set Atom) → Function.update M (Loc.root Lf R) (some c) l = M l :=
    start_hMM
  have ne : ∀ {a : Atom}, a ≠ Lf → a ∉ ({Lf} : Set Atom) := fun h h' => h h'
  have nS : ∀ l ∈ Sg, l.atom ≠ Lf := fun l hl he => hSg ⟨l, hl, he⟩
  have nN : ∀ l ∈ N, l.atom ≠ Lf := fun l hl he => hN ⟨l, hl, he⟩
  have nU : ∀ l ∈ U, l.atom ≠ Lf := fun l hl he => hU ⟨l, hl, he⟩
  have nA : ∀ ρ E, AObs DD Θ A ρ (.loc E) → E.atom ≠ Lf := fun ρ E hE he => hA (he ▸ hE.loc_atom)
  have nCk : ∀ l le, C l = some le → l.atom ≠ Lf := fun l le hl he => hC ⟨l, le, hl, Or.inl he⟩
  have nCp : ∀ l le l', C l = some le → le.pred = some l' → l'.atom ≠ Lf := fun l le l' hl hp he =>
    hC ⟨l, le, hl, Or.inr (List.mem_map.2 ⟨l', LocExpr.pred_mem_locs hp, he⟩)⟩
  have hCroot : C (Loc.root Lf R) = none := by
    cases h' : C (Loc.root Lf R) with
    | none => rfl
    | some le => exact absurd rfl (nCk _ le h')
  have hCC : ∀ l le, C l = some le →
      Function.update C (Loc.root Lf R) (some (.start R τ)) l = some le := by
    intro l le hl
    rw [Function.update_of_ne (by rintro rfl; rw [hCroot] at hl; cases hl)]; exact hl
  -- the family: positions of `R` at paths of `τ`, on `L_f`
  have hRP : ∀ π, RegPath DD Θ R π ↔ PathOf DD τ π := fun π =>
    ⟨fun ⟨τ', h1, h2⟩ => by rw [hτ] at h1; cases h1; exact h2, fun h => ⟨τ, hτ, h⟩⟩
  have hN'' : ∀ l : Loc, l.atom ≠ Lf → (l ∈ N ∪ rootFamily DD Θ Lf R ↔ l ∈ N) :=
    fun l hl => ⟨fun h => h.elim id (fun h => absurd h.1 hl), Or.inl⟩
  have hnoM : ∀ Lx (ρ : Pos), ρ.region = R → PathOf DD τ ρ.path → ¬ MDef DD Θ M ⟨Lx, ρ⟩ := by
    intro Lx ρ hr hp hd
    have e : ρ = ⟨R, ρ.path⟩ := by cases ρ; simp_all
    exact halloc.1 R hAR Lx ρ.path ⟨τ, hτ, hp⟩ (e ▸ hd)
  have hdom : ∀ (ρ : Pos), ρ.region = R → PathOf DD τ ρ.path → ∀ i, i ∉ S.domAt ρ := by
    rintro ρ hr hp i ⟨K, hK⟩
    obtain ⟨Lx, hd⟩ := hW.1 _ hK
    exact hnoM Lx ρ hr hp hd
  have hmax1 : ∀ (ρ : Pos), ρ.region = R → PathOf DD τ ρ.path → S.maxIdx ρ = -1 := fun ρ hr hp =>
    Store.maxIdx_none fun e he heq => by
      obtain ⟨Lx, hd⟩ := hW.1 e he
      exact hnoM Lx ρ hr hp (heq ▸ hd)
  have hnoM'' : ∀ Lx (ρ : Pos), Lx ≠ Lf → ρ.region = R → PathOf DD τ ρ.path →
      ¬ MDef DD Θ (Function.update M (Loc.root Lf R) (some c)) ⟨Lx, ρ⟩ :=
    fun Lx ρ hne hr hp hd => hnoM Lx ρ hr hp ((mdef_agree hMM (ne hne)).1 hd)
  have hnew : ∀ {ρ : Pos} {c' : Cursor},
      MRes DD Θ (Function.update M (Loc.root Lf R) (some c)) ⟨Lf, ρ⟩ c' →
      ρ.region = R ∧ PathOf DD τ ρ.path ∧ c.proj ρ.path = some c' := fun h => start_mres_new hLf hτ h
  have hnewD : ∀ {ρ : Pos}, MDef DD Θ (Function.update M (Loc.root Lf R) (some c)) ⟨Lf, ρ⟩ →
      ρ.region = R ∧ PathOf DD τ ρ.path := fun ⟨_, h⟩ => ⟨(hnew h).1, (hnew h).2.1⟩
  -- a pending location at an `R` position whose atom is not `L_f` would be resolved by `M`
  have hNfam : ∀ Lx (ρ : Pos), (⟨Lx, ρ⟩ : Loc) ∈ N → ρ.region = R → PathOf DD τ ρ.path → False :=
    fun Lx ρ hx hr hp => by
      obtain ⟨c', hc', -⟩ := hnur _ hx
      exact hnoM Lx ρ hr hp ⟨c', hc'⟩
  refine ⟨?complete, ?constraints, ?allocation, ?nursery, ?walk, ?cover, ?disjoint, ?chains, ?entryMax,
    ?nodeOrder, ?cursorCut, ?straddler, ?memberFront, ?nurseryCross⟩
  case complete =>
    -- swf:complete, at `Σ`'s members (none on `L_f`)
    intro l hl
    obtain ⟨hd, τ', c', c'', hp, hr, hv⟩ := hcomplete l hl
    exact ⟨(mdef_agree hMM (ne (nS l hl))).2 hd, τ', c', c'', hp,
      by rw [mres_agree hMM (ne (nS l hl))]; exact hr, hv⟩
  case constraints =>
    -- swf:constraints: the new `start` entry realized by `0_τ`; old entries as before
    intro l le hl
    by_cases hk : l = Loc.root Lf R
    · subst hk
      rw [Function.update_self, Option.some.injEq] at hl
      subst hl
      obtain ⟨c₀, -, hc₀⟩ := start_mres_intro (M := M) (Lf := Lf) (ρ := ⟨R, []⟩) hτ hc rfl (.nil _)
      refine ⟨⟨c₀, hc₀⟩, fun l' hp => (by simp [LocExpr.pred] at hp), fun R' τ' he' => ⟨by cases he'; rfl, fun c' hc' π n hn => ?_⟩,
        fun l' K he => (by cases he), fun t he => (by cases he), fun l' K j t he => (by cases he)⟩
      -- the new entry is in pattern shape: keyed at `Loc.root Lf R`, region `R`
      obtain ⟨-, -, hpc⟩ := hnew (ρ := ⟨R, []⟩) hc'
      simp only [Cursor.proj_nil, Option.some.injEq] at hpc
      subst hpc
      exact hc.rootAt π n hn
    · rw [Function.update_of_ne hk] at hl
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcons l le hl
      have ek := mres_agree (DD := DD) (Θ := Θ) hMM (ne (nCk l le hl))
      refine ⟨(mdef_agree hMM (ne (nCk l le hl))).2 h1,
        fun l' hp => (mdef_agree hMM (ne (nCp l le l' hl hp))).2 (h2 l' hp),
        fun R τ he => ⟨(h3 R τ he).1, fun c hc => (h3 R τ he).2 c (by rwa [ek] at hc)⟩, fun l' K he => ⟨(h4 l' K he).1, fun c c' hc hc' => ?_⟩,
        fun t he => ⟨(h5 t he).1, fun c c' hc hc' => ?_⟩,
        fun l' K j t he => ⟨(h6 l' K j t he).1, fun c c' hc hc' => ?_⟩⟩
      · have ep := mres_agree (DD := DD) (Θ := Θ) hMM (ne (nCp l le l' hl (by rw [he]; rfl)))
        exact (h4 l' K he).2 c c' (by rwa [ek] at hc) (by rwa [ep] at hc')
      · have ep := mres_agree (DD := DD) (Θ := Θ) hMM (ne (nCp l le t.loc hl (by rw [he]; rfl)))
        exact (h5 t he).2 c c' (by rwa [ek] at hc) (by rwa [ep] at hc')
      · have ep := mres_agree (DD := DD) (Θ := Θ) hMM (ne (nCp l le l' hl (by rw [he]; rfl)))
        exact (h6 l' K j t he).2 c c' (by rwa [ek] at hc) (by rwa [ep] at hc')
  case allocation =>
    refine ⟨fun R' hR' Lx π hπ hd => ?_, fun ρ hρ E hE => ?_⟩
    · -- awf:unstarted: `R` is started now; elsewhere `M''` resolves only what `M` did
      have hne : R' ≠ R := by rintro rfl; simp [AEnv.start] at hR'
      simp only [AEnv.start, Function.update_of_ne hne] at hR'
      by_cases hL : Lx = Lf
      · subst hL; exact hne (hnewD hd).1
      · exact halloc.1 R' hR' Lx π hπ ((mdef_agree hMM (ne hL)).1 hd)
    · -- awf:entry
      by_cases hr : ρ.region = R
      · obtain ⟨he, hp⟩ := aobs_start_eq hE hr
        cases he
        rw [hRP] at hp
        obtain ⟨c', -, hc'⟩ := start_mres_intro (M := M) (Lf := Lf) hτ hc hr hp
        refine ⟨⟨c', hc'⟩, fun hn => absurd (Or.inr ⟨rfl, hr, (hRP _).2 hp⟩) hn, fun _ c'' hc'' => ?_⟩
        rw [zero_proj_idx hc (hnew hc'').2.2, hmax1 ρ hr hp]; simp
      · have hE' := (aobs_start_ne hr).1 hE
        have hρ' : ρ ∈ AEnv.positions DD Θ A := by
          obtain ⟨h1, h2⟩ := hρ
          simp only [AEnv.start, Function.update_of_ne hr] at h1
          exact ⟨h1, h2⟩
        have hEa := nA ρ E hE'
        obtain ⟨hd, ha, hb⟩ := halloc.2 ρ hρ' E hE'
        have e := mres_agree (DD := DD) (Θ := Θ) hMM (ne hEa)
        exact ⟨(mdef_agree hMM (ne hEa)).2 hd,
          fun hn c τ' hc' hp => ha (fun h => hn (Or.inl h)) c τ' (by rwa [e] at hc') hp,
          fun hn c hc' => hb ((hN'' E hEa).1 hn) c (by rwa [e] at hc')⟩
  case nursery =>
    -- swf:nursery: the family's cells are unwritten
    rintro l (hl | ⟨hla, hlr, hlp⟩)
    · obtain ⟨c', hc', hi⟩ := hnur l hl
      exact ⟨c', by rw [mres_agree hMM (ne (nN l hl))]; exact hc', hi⟩
    · rw [hRP] at hlp
      obtain ⟨c', hpc, hc'⟩ := start_mres_intro (M := M) (Lf := Lf) hτ hc hlr hlp
      obtain ⟨la, lp⟩ := l
      simp only at hla; subst hla
      exact ⟨c', hc', hdom _ hlr hlp _⟩
  case walk =>
    -- swf:claims-walk, at `U` (none on `L_f`)
    intro l hl
    obtain ⟨c', hc', rest⟩ := hwalk l hl
    exact ⟨c', by rw [mres_agree hMM (ne (nU l hl))]; exact hc', rest⟩
  case cover =>
    -- swf:claims-cover: the family's positions carry no written cell
    intro ρ hρ i hi
    obtain ⟨Lx, hd⟩ := hρ
    by_cases hL : Lx = Lf
    · subst hL
      obtain ⟨hr, hp⟩ := hnewD hd
      exact absurd hi (hdom ρ hr hp i)
    · obtain ⟨lu, hlu, π', τ', hp, hπ, hρe, h₁, h₂⟩ :=
        hcover ρ ⟨Lx, (mdef_agree hMM (ne hL)).1 hd⟩ i hi
      exact ⟨lu, hlu, π', τ', hp, hπ, hρe, by rw [mget_agree hMM (ne (nU lu hlu))]; exact h₁,
        by rw [endOf_agree hMM (ne (nU lu hlu))]; exact h₂⟩
  case disjoint =>
    -- swf:claims-disjoint
    intro l₁ h₁ l₂ h₂ hne'
    rw [memberReads_agree hMM (ne (nU l₁ h₁)), memberReads_agree hMM (ne (nU l₂ h₂))]
    exact hdisj l₁ h₁ l₂ h₂ hne'
  case chains =>
    -- swf:chains
    have hrel : (fun l' l => ∃ K k t,
        Function.update C (Loc.root Lf R) (some (.start R τ)) l' = some (.advField l K k t)) =
        (fun l' l => ∃ K k t, C l' = some (.advField l K k t)) := by
      funext l' l
      by_cases hk : l' = Loc.root Lf R
      · subst hk; simp [hCroot]
      · simp [Function.update_of_ne hk]
    refine ⟨fun Lx Ly ρ hx hy hdx hdy => ?_, fun lx hlx l₁ l₂ le₁ le₂ h₁ h₂ hp₁ hp₂ => ?_,
      fun ρ E hE hEN hsrc => ?_⟩
    · by_cases hx' : Lx = Lf <;> by_cases hy' : Ly = Lf
      · rw [hx', hy']
        exact ⟨fun _ => ⟨[Lf], ⟨by simp, fun i hi => by simp at hi⟩, rfl⟩, fun _ => rfl⟩
      · subst hx'; obtain ⟨hr, hp⟩ := hnewD hdx; exact absurd hdy (hnoM'' Ly ρ hy' hr hp)
      · subst hy'; obtain ⟨hr, hp⟩ := hnewD hdy; exact absurd hdx (hnoM'' Lx ρ hx' hr hp)
      · rw [hrel, mget_agree hMM (ne hx'), mget_agree hMM (ne hy')]
        exact hch₁ Lx Ly ρ ((hN'' _ hx').1 hx) ((hN'' _ hy').1 hy)
          ((mdef_agree hMM (ne hx')).1 hdx) ((mdef_agree hMM (ne hy')).1 hdy)
    · have hold : ∀ l le, Function.update C (Loc.root Lf R) (some (.start R τ)) l = some le →
          le.pred = some lx → C l = some le := by
        intro l le hl hp
        by_cases hk : l = Loc.root Lf R
        · subst hk; rw [Function.update_self, Option.some.injEq] at hl; subst hl; cases hp
        · rwa [Function.update_of_ne hk] at hl
      have h₁' := hold _ _ h₁ hp₁
      exact hch₂ lx ((hN'' lx (nCp _ _ _ h₁' hp₁)).1 hlx) l₁ l₂ le₁ le₂ h₁' (hold _ _ h₂ hp₂) hp₁ hp₂
    · obtain ⟨l₁, le, hl₁, hp⟩ := hsrc
      have hl₁' : C l₁ = some le := by
        by_cases hk : l₁ = Loc.root Lf R
        · subst hk; rw [Function.update_self, Option.some.injEq] at hl₁; subst hl₁; cases hp
        · rwa [Function.update_of_ne hk] at hl₁
      have hEa := nCp _ _ _ hl₁' hp
      by_cases hr : ρ.region = R
      · obtain ⟨he, -⟩ := aobs_start_eq hE hr
        cases he; exact hEa rfl
      · exact hch₃ ρ E ((aobs_start_ne hr).1 hE) ((hN'' E hEa).1 hEN) ⟨l₁, le, hl₁', hp⟩
  case entryMax =>
    -- swf:entry-max
    intro ρ E hE Lx hx hd
    by_cases hr : ρ.region = R
    · obtain ⟨he, hp⟩ := aobs_start_eq hE hr
      cases he
      by_cases hL : Lx = Lf
      · subst hL; exact le_refl _
      · exact absurd hd (hnoM'' Lx ρ hL hr ((hRP _).1 hp))
    · have hE' := (aobs_start_ne hr).1 hE
      have hL : Lx ≠ Lf := by
        rintro rfl
        rcases hx with hx | ⟨-, hx, -⟩
        · exact nN _ hx rfl
        · exact hr hx
      rw [mget_agree hMM (ne hL), mget_agree hMM (ne (nA ρ E hE'))]
      exact hmax ρ E hE' Lx ((hN'' _ hL).1 hx) ((mdef_agree hMM (ne hL)).1 hd)
  case nodeOrder =>
    -- swf:node-order
    intro lu hlu
    rw [mget_agree hMM (ne (nU lu hlu))]
    exact hnode lu hlu
  case cursorCut =>
    -- swf:cursor-cut: at the family no cell is written
    intro lx hlx hd τ' π₁ π₂ hp h₁ h₂ hpre c' hc' i₁ hi₁
    by_cases hL : lx.atom = Lf
    · obtain ⟨la, lp⟩ := lx
      simp only at hL; subst hL
      obtain ⟨hr, hpath⟩ := hnewD hd
      obtain ⟨τR, hτR, hτ'⟩ := hp
      rw [hr, hτ, Option.some.injEq] at hτR; subst hτR
      exact absurd hi₁ (hdom (lp.extend π₁) hr (PathOf.append hτ' h₁) i₁)
    · have hlx' : lx ∈ N ∨ lx ∈ U := hlx.imp (hN'' lx hL).1 id
      have hc'' : MFront DD Θ S M N U lx c' := by
        refine (mfront_agree hMM (ne hL) c').1 ?_
        unfold MFront at hc' ⊢
        rwa [hN'' lx hL] at hc'
      exact hcut lx hlx' ((mdef_agree hMM (ne hL)).1 hd) τ' π₁ π₂ hp h₁ h₂ hpre c' hc'' i₁ hi₁
  case straddler =>
    -- swf:straddler: at `R` the only pending member is `L_f`'s own, its own chain root
    intro ρ E hE Lx hx hsp
    by_cases hr : ρ.region = R
    · obtain ⟨he, hp⟩ := aobs_start_eq hE hr
      cases he
      have hL : Lx = Lf := by
        by_contra hL
        rcases hx with hx | ⟨hx, -⟩
        · exact hNfam Lx ρ hx hr ((hRP _).1 hp)
        · exact hL hx
      subst hL
      refine ⟨rfl, fun ⟨le, hle, hadv⟩ => ?_, 0, fun _ => Lx, rfl, rfl, fun i h1 h2 => by omega⟩
      by_cases hk : (⟨Lx, ρ⟩ : Loc) = Loc.root Lx R
      · rw [hk, Function.update_self, Option.some.injEq] at hle; subst hle; exact hadv
      · rw [Function.update_of_ne hk] at hle; exact nCk _ _ hle rfl
    · have hE' := (aobs_start_ne hr).1 hE
      have hL : Lx ≠ Lf := by
        rintro rfl
        rcases hx with hx | ⟨-, hx, -⟩
        · exact nN _ hx rfl
        · exact hr hx
      obtain ⟨π', τ', hne', hpt, hpo, hm⟩ := hsp
      obtain ⟨hpos, hfl, k, ls, h0, hk, hch⟩ :=
        hstr ρ E hE' Lx ((hN'' _ hL).1 hx) ⟨π', τ', hne', hpt, hpo, (hN'' _ hL).1 hm⟩
      refine ⟨hpos, fun ⟨le, hle, hadv⟩ => hfl ⟨le, ?_, hadv⟩, k, ls, h0, hk, fun i h1 h2 => ?_⟩
      · rwa [Function.update_of_ne (fun h => hL (by rw [← show (⟨Lx, ρ⟩ : Loc).atom = Lx from rfl, h]; rfl))]
          at hle
      · obtain ⟨K, ki, t, hC'⟩ := hch i h1 h2
        exact ⟨K, ki, t, hCC _ _ hC'⟩
  case memberFront =>
    -- swf:member-front
    intro ρ E hE Lx hx hd τ' π' hp hπ c' hc'
    by_cases hr : ρ.region = R
    · obtain ⟨he, hpR⟩ := aobs_start_eq hE hr
      cases he
      have hL : Lx = Lf := by
        by_contra hL; obtain ⟨hr', hp'⟩ := (⟨hr, (hRP _).1 hpR⟩ : ρ.region = R ∧ PathOf DD τ ρ.path)
        exact hnoM'' Lx ρ hL hr' hp' hd
      subst hL
      obtain ⟨cp, hpc, hres⟩ := start_mres_intro (M := M) (Lf := Lx) hτ hc hr ((hRP _).1 hpR)
      have hfun : ∀ c'', MRes DD Θ (Function.update M (Loc.root Lx R) (some c)) ⟨Lx, ρ⟩ c'' → c'' = cp :=
        fun c'' h => by have := (hnew h).2.2; rw [hpc] at this; exact (Option.some.inj this).symm
      have hfam : (⟨Lx, ρ⟩ : Loc) ∈ N ∪ rootFamily DD Θ Lx R := Or.inr ⟨rfl, hr, hpR⟩
      rw [front_of_mem hfam hres hfun]
      rcases hc' with ⟨-, rfl⟩ | ⟨hu, -⟩
      · rw [(start_mget_new hLf hτ hc hr ((hRP _).1 hpR) hpc).1]
      · exact absurd rfl (nU _ hu)
    · have hE' := (aobs_start_ne hr).1 hE
      have hEa := nA ρ E hE'
      have hL : Lx ≠ Lf := by
        rintro rfl
        rcases hx with (hx | ⟨-, hx, -⟩) | hx
        · exact nN _ hx rfl
        · exact hr hx
        · exact nU _ hx rfl
      have hx' : (⟨Lx, ρ⟩ : Loc) ∈ N ∨ (⟨Lx, ρ⟩ : Loc) ∈ U := hx.imp (hN'' _ hL).1 id
      have hc'' : MFront DD Θ S M N U ⟨Lx, ρ⟩ c' := by
        refine (mfront_agree hMM (ne hL) c').1 ?_
        unfold MFront at hc' ⊢
        rwa [hN'' _ hL] at hc'
      rw [front_agree hMM (ne hEa), front_N_congr (hN'' E hEa)]
      exact hmf ρ E hE' Lx hx' ((mdef_agree hMM (ne hL)).1 hd) τ' π' hp hπ c' hc''
  case nurseryCross =>
    -- swf:nursery-cross
    intro Lx Ly ρ hx hy hdx hdy τ' π₁ π₂ hp h₁ h₂ hpre hlt
    by_cases hx' : Lx = Lf <;> by_cases hy' : Ly = Lf
    · subst hx' hy'; exact absurd hlt (lt_irrefl _)
    · subst hx'; obtain ⟨hr, hp'⟩ := hnewD hdx; exact absurd hdy (hnoM'' Ly ρ hy' hr hp')
    · subst hy'; obtain ⟨hr, hp'⟩ := hnewD hdy; exact absurd hdx (hnoM'' Lx ρ hx' hr hp')
    · rw [mget_agree hMM (ne hx'), mget_agree hMM (ne hy')] at hlt ⊢
      exact hcross Lx Ly ρ ((hN'' _ hx').1 hx) ((hN'' _ hy').1 hy)
        ((mdef_agree hMM (ne hx')).1 hdx) ((mdef_agree hMM (ne hy')).1 hdy) τ' π₁ π₂ hp h₁ h₂ hpre hlt

end SoCal

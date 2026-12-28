/-
Store well-formedness carried to a location map that differs only at fresh
atoms (the D-Case reduct's `M''`, which adds bindings on the fresh atoms
`L_{f,h}` alone).
-/
import SoCal.Results.NameCensus
import SoCal.Results.WorldWeaken

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

section Agree
variable {M M' : MEnv} {X : Set Atom} (hMM : ∀ l : Loc, l.atom ∉ X → M' l = M l)
include hMM

theorem mres_agree {l : Loc} (hl : l.atom ∉ X) : MRes DD Θ M' l = MRes DD Θ M l := by
  funext c
  unfold MRes
  apply propext
  constructor <;> rintro ⟨π₀, π₁, τR, τ₀, c₀, hM, h⟩
  · exact ⟨π₀, π₁, τR, τ₀, c₀, by rw [← hMM ⟨l.atom, ⟨l.pos.region, π₀⟩⟩ hl]; exact hM, h⟩
  · exact ⟨π₀, π₁, τR, τ₀, c₀, by rw [hMM ⟨l.atom, ⟨l.pos.region, π₀⟩⟩ hl]; exact hM, h⟩

theorem mdef_agree {l : Loc} (hl : l.atom ∉ X) : MDef DD Θ M' l ↔ MDef DD Θ M l := by
  unfold MDef; rw [mres_agree hMM hl]

theorem mget_agree {l : Loc} (hl : l.atom ∉ X) : MGet DD Θ M' l = MGet DD Θ M l := by
  unfold MGet; rw [mres_agree hMM hl]

theorem endOf_agree {S : Store} {l : Loc} (hl : l.atom ∉ X) : endOf DD Θ S M' l = endOf DD Θ S M l := by
  calc endOf DD Θ S M' l = endOfG DD (PosTy DD Θ l.pos) (MGet DD Θ M' l) S l.pos := rfl
    _ = endOfG DD (PosTy DD Θ l.pos) (MGet DD Θ M l) S l.pos := by rw [mget_agree hMM hl]
    _ = endOf DD Θ S M l := rfl

theorem memberReads_agree {S : Store} {l : Loc} (hl : l.atom ∉ X) :
    memberReads DD Θ S M' l = memberReads DD Θ S M l := by
  calc memberReads DD Θ S M' l = memberReadsG DD (PosTy DD Θ l.pos) (MGet DD Θ M' l) S l.pos := rfl
    _ = memberReadsG DD (PosTy DD Θ l.pos) (MGet DD Θ M l) S l.pos := by rw [mget_agree hMM hl]
    _ = memberReads DD Θ S M l := rfl

theorem front_agree {S : Store} {N : LocSet} {l : Loc} (hl : l.atom ∉ X) :
    front DD Θ S M' N l = front DD Θ S M N l := by
  calc front DD Θ S M' N l = frontG DD (MRes DD Θ M' l) (Θ l.pos.region) S N l := rfl
    _ = frontG DD (MRes DD Θ M l) (Θ l.pos.region) S N l := by rw [mres_agree hMM hl]
    _ = front DD Θ S M N l := rfl

theorem mfront_agree {S : Store} {N U : LocSet} {l : Loc} (hl : l.atom ∉ X) (c : Cursor) :
    MFront DD Θ S M' N U l c ↔ MFront DD Θ S M N U l c := by
  unfold MFront; rw [mget_agree hMM hl, endOf_agree hMM hl]

end Agree

theorem AObs.loc_atom {A : AEnv} {ρ : Pos} {E : Loc} (h : AObs DD Θ A ρ (.loc E)) : E.atom ∈ A.atoms := by
  obtain ⟨-, ⟨-, he⟩ | ⟨F, L, hF, hL, he⟩⟩ := h
  · cases he
  · simp only [Obs.loc.injEq] at he; subst he; exact ⟨ρ.region, F, ρ.path, hF, hL⟩

theorem LocExpr.pred_mem_locs {le : LocExpr} {l : Loc} (h : le.pred = some l) : l ∈ le.locs := by
  cases le <;> simp_all [LocExpr.pred, LocExpr.locs]

/-- Store well-formedness carried to a location map `M'` that agrees with `M`
off the atoms `X`, none of which the five components name, with the same
allocated positions; item awf:unstarted is asked of `M'` directly (it quantifies
over every atom). Every clause is named as it is discharged. -/
theorem StoreWF.freshM {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M M' : MEnv} {S : Store}
    {X : Set Atom} (h : StoreWF DD Θ Sg C A N U M S) (hMM : ∀ l : Loc, l.atom ∉ X → M' l = M l)
    (hX : ∀ a ∈ X, a ∉ LocSet.atoms Sg ∧ a ∉ C.atoms ∧ a ∉ A.atoms ∧ a ∉ LocSet.atoms N ∧
      a ∉ LocSet.atoms U)
    (hAP : AllocPos DD Θ M' = AllocPos DD Θ M)
    (hun : ∀ R, A R = some .unstarted → ∀ Lx π, RegPath DD Θ R π → ¬ MDef DD Θ M' ⟨Lx, ⟨R, π⟩⟩) :
    StoreWF DD Θ Sg C A N U M' S := by
  obtain ⟨hcomplete, hcons, halloc, hnur, hwalk, hcover, hdisj, ⟨hch₁, hch₂, hch₃⟩, hmax, hnode, hcut, hstr,
    hmf, hcross⟩ := h
  have nS : ∀ l ∈ Sg, l.atom ∉ X := fun l hl ha => (hX _ ha).1 ⟨l, hl, rfl⟩
  have nN : ∀ l ∈ N, l.atom ∉ X := fun l hl ha => (hX _ ha).2.2.2.1 ⟨l, hl, rfl⟩
  have nU : ∀ l ∈ U, l.atom ∉ X := fun l hl ha => (hX _ ha).2.2.2.2 ⟨l, hl, rfl⟩
  have nA : ∀ ρ E, AObs DD Θ A ρ (.loc E) → E.atom ∉ X := fun ρ E hE ha => (hX _ ha).2.2.1 hE.loc_atom
  have nCk : ∀ l le, C l = some le → l.atom ∉ X := fun l le hl ha => (hX _ ha).2.1 ⟨l, le, hl, Or.inl rfl⟩
  have nCp : ∀ l le l', C l = some le → le.pred = some l' → l'.atom ∉ X := fun l le l' hl hp ha =>
    (hX _ ha).2.1 ⟨l, le, hl, Or.inr (List.mem_map.2 ⟨l', LocExpr.pred_mem_locs hp, rfl⟩)⟩
  refine ⟨?complete, ?constraints, ?allocation, ?nursery, ?walk, ?cover, ?disjoint, ?chains, ?entryMax,
    ?nodeOrder, ?cursorCut, hstr, ?memberFront, ?nurseryCross⟩
  case complete =>
    -- swf:complete
    intro l hl
    obtain ⟨hd, τ, c, c', hp, hr, hv⟩ := hcomplete l hl
    exact ⟨(mdef_agree hMM (nS l hl)).2 hd, τ, c, c', hp, by rw [mres_agree hMM (nS l hl)]; exact hr, hv⟩
  case constraints =>
    -- swf:constraints (def:creal), at each key and at the location its entry reads
    intro l le hl
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcons l le hl
    have ek := mres_agree (DD := DD) (Θ := Θ) hMM (nCk l le hl)
    refine ⟨(mdef_agree hMM (nCk l le hl)).2 h1, fun l' hp => (mdef_agree hMM (nCp l le l' hl hp)).2 (h2 l' hp),
      fun R τ he => ⟨(h3 R τ he).1, fun c hc => (h3 R τ he).2 c (by rwa [ek] at hc)⟩, fun l' K he => ⟨(h4 l' K he).1, fun c c' hc hc' => ?_⟩,
      fun t he => ⟨(h5 t he).1, fun c c' hc hc' => ?_⟩, fun l' K j t he => ⟨(h6 l' K j t he).1, fun c c' hc hc' => ?_⟩⟩
    · have ep := mres_agree (DD := DD) (Θ := Θ) hMM (nCp l le l' hl (by rw [he]; rfl))
      exact (h4 l' K he).2 c c' (by rwa [ek] at hc) (by rwa [ep] at hc')
    · have ep := mres_agree (DD := DD) (Θ := Θ) hMM (nCp l le t.loc hl (by rw [he]; rfl))
      exact (h5 t he).2 c c' (by rwa [ek] at hc) (by rwa [ep] at hc')
    · have ep := mres_agree (DD := DD) (Θ := Θ) hMM (nCp l le l' hl (by rw [he]; rfl))
      exact (h6 l' K j t he).2 c c' (by rwa [ek] at hc) (by rwa [ep] at hc')
  case allocation =>
    -- swf:allocation: awf:unstarted asked directly, awf:entry at entries (atoms of `A`)
    refine ⟨hun, fun ρ hρ E hE => ?_⟩
    obtain ⟨hd, ha, hb⟩ := halloc.2 ρ hρ E hE
    have e := mres_agree (DD := DD) (Θ := Θ) hMM (nA ρ E hE)
    exact ⟨(mdef_agree hMM (nA ρ E hE)).2 hd, fun hn c τ hc hp => ha hn c τ (by rwa [e] at hc) hp,
      fun hn c hc => hb hn c (by rwa [e] at hc)⟩
  case nursery =>
    -- swf:nursery
    intro l hl
    obtain ⟨c, hc, hi⟩ := hnur l hl
    exact ⟨c, by rw [mres_agree hMM (nN l hl)]; exact hc, hi⟩
  case walk =>
    -- swf:claims-walk
    intro l hl
    obtain ⟨c, hc, rest⟩ := hwalk l hl
    exact ⟨c, by rw [mres_agree hMM (nU l hl)]; exact hc, rest⟩
  case cover =>
    -- swf:claims-cover
    intro ρ hρ i hi
    rw [hAP] at hρ
    obtain ⟨lu, hlu, π', τ, hp, hπ, hρe, h₁, h₂⟩ := hcover ρ hρ i hi
    exact ⟨lu, hlu, π', τ, hp, hπ, hρe, by rw [mget_agree hMM (nU lu hlu)]; exact h₁,
      by rw [endOf_agree hMM (nU lu hlu)]; exact h₂⟩
  case disjoint =>
    -- swf:claims-disjoint
    intro l₁ h₁ l₂ h₂ hne
    rw [memberReads_agree hMM (nU l₁ h₁), memberReads_agree hMM (nU l₂ h₂)]
    exact hdisj l₁ h₁ l₂ h₂ hne
  case chains =>
    -- swf:chains (its first conjunct reads `M` at two pending members)
    refine ⟨fun Lx Ly ρ hx hy hdx hdy => ?_, hch₂, hch₃⟩
    rw [mget_agree hMM (nN _ hx), mget_agree hMM (nN _ hy)]
    exact hch₁ Lx Ly ρ hx hy ((mdef_agree hMM (nN _ hx)).1 hdx) ((mdef_agree hMM (nN _ hy)).1 hdy)
  case entryMax =>
    -- swf:entry-max
    intro ρ E hE Lx hx hd
    rw [mget_agree hMM (nN _ hx), mget_agree hMM (nA ρ E hE)]
    exact hmax ρ E hE Lx hx ((mdef_agree hMM (nN _ hx)).1 hd)
  case nodeOrder =>
    -- swf:node-order
    intro lu hlu
    rw [mget_agree hMM (nU lu hlu)]
    exact hnode lu hlu
  case cursorCut =>
    -- swf:cursor-cut
    intro lx hlx hd τ π₁ π₂ hp h₁ h₂ hpre c hc
    have hn : lx.atom ∉ X := hlx.elim (nN lx) (nU lx)
    exact hcut lx hlx ((mdef_agree hMM hn).1 hd) τ π₁ π₂ hp h₁ h₂ hpre c ((mfront_agree hMM hn c).1 hc)
  case memberFront =>
    -- swf:member-front
    intro ρ E hE Lx hx hd τ π' hp hπ c hc
    have hn : (⟨Lx, ρ⟩ : Loc).atom ∉ X := hx.elim (nN _) (nU _)
    rw [front_agree hMM (nA ρ E hE)]
    exact hmf ρ E hE Lx hx ((mdef_agree hMM hn).1 hd) τ π' hp hπ c ((mfront_agree hMM hn c).1 hc)
  case nurseryCross =>
    -- swf:nursery-cross
    intro Lx Ly ρ hx hy hdx hdy
    rw [mget_agree hMM (nN _ hx), mget_agree hMM (nN _ hy)]
    exact hcross Lx Ly ρ hx hy ((mdef_agree hMM (nN _ hx)).1 hdx) ((mdef_agree hMM (nN _ hy)).1 hdy)

/-! ### D-Case's extended location map -/

theorem MEnv.extendList_other : ∀ (M : MEnv) (es : List (Loc × Cursor)) (l : Loc),
    l ∉ es.map Prod.fst → M.extendList es l = M l
  | M, [], l, _ => rfl
  | M, (k, c) :: es, l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [MEnv.extendList]
    rw [MEnv.extendList_other _ es l h.2, Function.update_of_ne h.1]

theorem MEnv.extendList_key : ∀ (M : MEnv) (es : List (Loc × Cursor)), (es.map Prod.fst).Nodup →
    ∀ k c, (k, c) ∈ es → M.extendList es k = some c
  | M, [], _, _, _, h => by simp at h
  | M, (k', c') :: es, hnd, k, c, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [MEnv.extendList]
    rcases List.mem_cons.1 h with he | h
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      rw [MEnv.extendList_other _ es k hnd.1, Function.update_self]
    · exact MEnv.extendList_key _ es hnd.2 k c h

end SoCal

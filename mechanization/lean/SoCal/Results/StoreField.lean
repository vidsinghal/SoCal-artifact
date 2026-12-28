/-
Store well-formedness carried across D-LetLoc-Advance-Field
(lem:preservation-lf, item rp:invariant, the text's paragraph on store
well-formedness): the location map gains `L_f^{R.π} ↦ c[(K,j) := g]` with
`c = M(L'^{R.π})` and `g` the end of the traversal at the field position,
`C` the entry `advanceField L'^{R.π} (K,j) beyond τ'@L₀^{R.π.(K,j)}`, `A` the
point update writing `L_f` at `R.π`, and `N` the one location `L_f^{R.π}`.
-/
import SoCal.Results.StoreTags
import SoCal.Results.VWFFun

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Position chains -/

section Chains
variable {R R' : Loc → Loc → Prop} {ρ : Pos}

theorem PosChain.mono (h : ∀ l' l, R l' l → R' l' l) {ls : List Atom} (hc : PosChain R ρ ls) :
    PosChain R' ρ ls :=
  ⟨hc.1, fun i hi => h _ _ (hc.2 i hi)⟩

/-- An atom no link arrives at stands last in a chain. -/
theorem PosChain.last_of_noPred {ls : List Atom} (hc : PosChain R ρ ls) {a : Atom}
    (hno : ∀ l', ¬ R l' ⟨a, ρ⟩) {i : ℕ} (hi : i < ls.length) (ha : ls[i] = a) : i + 1 = ls.length := by
  by_contra h
  exact hno _ (ha ▸ hc.2 i (by omega))

theorem PosChain.snoc {ls : List Atom} (hc : PosChain R ρ ls) {b : Atom}
    (hl : R ⟨b, ρ⟩ ⟨ls.getLast hc.1, ρ⟩) : PosChain R ρ (ls ++ [b]) := by
  refine ⟨by simp, fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases h : i + 1 < ls.length
  · rw [List.getElem_append_left h, List.getElem_append_left (by omega)]
    exact hc.2 i h
  · have hi' : i + 1 = ls.length := by omega
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    simp only [hi', Nat.sub_self, List.getElem_singleton]
    rw [List.getLast_eq_getElem] at hl
    simpa [show ls.length - 1 = i by omega] using hl

theorem PosChain.of_snoc {ls : List Atom} {b : Atom} (hc : PosChain R ρ (ls ++ [b])) (hne : ls ≠ []) :
    PosChain R ρ ls ∧ R ⟨b, ρ⟩ ⟨ls.getLast hne, ρ⟩ := by
  refine ⟨⟨hne, fun i hi => ?_⟩, ?_⟩
  · have := hc.2 i (by simp; omega)
    rwa [List.getElem_append_left hi, List.getElem_append_left (by omega)] at this
  · have hlen : 0 < ls.length := List.length_pos_iff.2 hne
    have := hc.2 (ls.length - 1) (by simp; omega)
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at this
    simp only [show ls.length - 1 + 1 - ls.length = 0 by omega, List.getElem_singleton] at this
    rwa [List.getLast_eq_getElem]

end Chains

/-! ### The location map extended at one fresh key -/

section Upd
variable {M : MEnv} {Lf : Atom} {ρ : Pos} {d : Cursor} {τR τp : Ty}

theorem upd_mres_new (hLf : Lf ∉ M.atoms) (hR : Θ ρ.region = some τR) (hτp : TypeAt DD τR ρ.path τp)
    {q : Pos} {c' : Cursor} (h : MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some d)) ⟨Lf, q⟩ c') :
    ∃ πc, q = ρ.extend πc ∧ PathOf DD τp πc ∧ d.proj πc = some c' := by
  obtain ⟨π₀, π₁, τR', τ₀, c₀, hM, hp, hR', h₀, h₁, hc⟩ := h
  by_cases hk : (⟨Lf, ⟨q.region, π₀⟩⟩ : Loc) = ⟨Lf, ρ⟩
  · rw [hk, Function.update_self, Option.some.injEq] at hM
    subst hM
    simp only [Loc.mk.injEq, true_and] at hk
    have hreg : q.region = ρ.region := by rw [← hk]
    have hpath : π₀ = ρ.path := by rw [← hk]
    subst hpath
    rw [hreg, hR, Option.some.injEq] at hR'
    subst hR'
    obtain rfl := TypeAt.functional h₀ hτp
    refine ⟨π₁, ?_, h₁, hc⟩
    obtain ⟨qr, qp⟩ := q
    simp only at hreg hp
    simp [Pos.extend, hreg, hp]
  · rw [Function.update_of_ne hk] at hM
    exact absurd ⟨_, by rw [hM]; rfl, rfl⟩ hLf

theorem upd_mres_intro (hR : Θ ρ.region = some τR) (hτp : TypeAt DD τR ρ.path τp) {πc : Path}
    (hπ : PathOf DD τp πc) {c' : Cursor} (hc' : d.proj πc = some c') :
    MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some d)) ⟨Lf, ρ.extend πc⟩ c' :=
  ⟨ρ.path, πc, τR, τp, d, by simp [Pos.extend], rfl, hR, hτp, hπ, hc'⟩

end Upd

theorem Pos.child_eq_extend (ρ : Pos) (κ : Key) : ρ.child κ = ρ.extend [κ] := rfl

/-- The replaced cursor stands at or above the old one at every path of the
position's type: equal off the replaced key, and at or above it inside by
lem:vwf-forward at the traversal. -/
theorem replace_ix_ge {c cK g : Cursor} {K : Con} {j : ℕ} {τp τ' : Ty} {S : Store} {ρ : Pos}
    (hty : TypeOfField DD K j τ') (hcK : c.proj [⟨K, j⟩] = some cK)
    (Dv : VWF DD S (ρ.child ⟨K, j⟩) cK τ' g) :
    ∀ π, PathOf DD τp π → c.ix π ≤ (c.replace ⟨K, j⟩ g).ix π := by
  intro π hπ
  cases hπ with
  | nil => rw [Cursor.ix_replace_nil]
  | cons τ τj κ π hκ hτj hπ' =>
    by_cases hk : κ = ⟨K, j⟩
    · subst hk
      obtain rfl := TypeOfField.functional hτj hty
      rw [Cursor.ix_replace_self, Cursor.ix_sub hcK]
      exact Dv.ix_forward hπ'
    · rw [Cursor.ix_replace_ne _ _ hk]

/-! ### Layout cursors under replacement and at a traversal's end -/

theorem IsCursor.replace {τ : Ty} {c g : Cursor} {κ : Key} (hc : IsCursor DD τ c) (hs : (c.sub κ).isSome)
    (hg : ∀ τκ, TypeOfField DD κ.con κ.idx τκ → IsCursor DD τκ g) : IsCursor DD τ (c.replace κ g) := by
  cases hc with
  | mk τ i s fty hdom hty hsub =>
    simp only [Cursor.sub] at hs
    obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.1 hs
    refine .mk τ i (Function.update s κ (some g)) fty (fun κ' => ?_) (fun κ' c' h => ?_) (fun κ' c' h => ?_)
    · by_cases e : κ' = κ
      · subst e; rw [Function.update_self]; exact ⟨fun _ => (hdom κ').1 hs, fun _ => rfl⟩
      · rw [Function.update_of_ne e]; exact hdom κ'
    · by_cases e : κ' = κ
      · subst e; exact hty _ c₀ hc₀
      · rw [Function.update_of_ne e] at h; exact hty κ' c' h
    · by_cases e : κ' = κ
      · subst e
        rw [Function.update_self, Option.some.injEq] at h; subst h
        exact hg _ (hty _ c₀ hc₀)
      · rw [Function.update_of_ne e] at h; exact hsub κ' c' h

/-- A traversal ends at a layout cursor of its type (its own type index, as the
document's judgment is stated over `LayoutCursor(τ)`). -/
theorem VWF.end_isCursor (hwf : WfDecl DD) {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (D : VWF DD S ρ c τ c') : IsCursor DD τ c' := by
  induction D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self ihfac ihself =>
    have hdcur : ∀ n (hn : n < m + 1), IsCursor DD τ (d ⟨n, hn⟩) := by
      intro n
      induction n with
      | zero => intro hn; rw [show (⟨0, hn⟩ : Fin (m + 1)) = 0 from rfl, hd₀]; exact hc
      | succ n ih =>
        intro hn
        have hj : n < m := by omega
        rw [show (⟨n + 1, hn⟩ : Fin (m + 1)) = (⟨n, hj⟩ : Fin m).succ from rfl, hd ⟨n, hj⟩]
        refine IsCursor.replace (ih (by omega)) ?_ fun τκ hτκ => ?_
        · rw [Cursor.sub_of_proj (hcj ⟨n, hj⟩)]; rfl
        · obtain ⟨τ₁, τs₁, hK₁, -, -, hidx⟩ := hτκ
          obtain ⟨-, rfl⟩ := InCtors.unique hwf hK hK₁
          have hge : τs.getD n τ = τκ := by
            simp only [List.getD_eq_getElem?_getD]
            simp only [show n + 1 - 1 = n by omega] at hidx
            rw [hidx]; rfl
          rw [← hge]; exact ihfac ⟨n, hj⟩
    have hlast : IsCursor DD τ (d (Fin.last m)) := hdcur m (by omega)
    cases p with
    | zero => rw [show Fin.last 0 = 0 from rfl, hf₀]; exact hlast.tagNext
    | succ p => exact ihself (Fin.last p)

/-- What the point-updated allocation environment observes, at a location. -/
theorem aobs_famUpdate {A : AEnv} {ρ : Pos} {F : Path → Option Atom} {Lf : Atom}
    (hF : A ρ.region = some (.started F)) (hρ : RegPath DD Θ ρ.region ρ.path) {q : Pos} {E : Loc} :
    AObs DD Θ (A.set ρ.region (.started (famUpdate F ρ.path Lf))) q (.loc E) ↔
      (q = ρ ∧ E = ⟨Lf, ρ⟩) ∨ (q ≠ ρ ∧ AObs DD Θ A q (.loc E)) := by
  constructor
  · rintro ⟨hrp, ⟨-, he⟩ | ⟨G, L₁, hG, hL₁, he⟩⟩
    · cases he
    · cases he
      by_cases hr : q.region = ρ.region
      · rw [hr] at hG
        simp only [AEnv.set, Function.update_self, Option.some.injEq, AState.started.injEq] at hG
        subst hG
        by_cases hp : q.path = ρ.path
        · have hq : q = ρ := by obtain ⟨qr, qp⟩ := q; obtain ⟨rr, rp⟩ := ρ; simp_all
          subst hq
          simp [famUpdate] at hL₁; subst hL₁
          exact Or.inl ⟨rfl, rfl⟩
        · have hq : q ≠ ρ := fun e => hp (by rw [e])
          simp only [famUpdate, Function.update_of_ne hp] at hL₁
          exact Or.inr ⟨hq, hrp, Or.inr ⟨F, L₁, by rw [hr]; exact hF, hL₁, rfl⟩⟩
      · simp only [AEnv.set, Function.update_of_ne hr] at hG
        exact Or.inr ⟨fun e => hr (by rw [e]), hrp, Or.inr ⟨G, L₁, hG, hL₁, rfl⟩⟩
  · rintro (⟨hq, rfl⟩ | ⟨hq, hrp, ⟨hA', he⟩ | ⟨G, L₁, hG, hL₁, he⟩⟩)
    · rw [hq]
      exact ⟨hρ, Or.inr ⟨famUpdate F ρ.path Lf, Lf, by simp [AEnv.set], by simp [famUpdate], rfl⟩⟩
    · cases he
    · cases he
      by_cases hr : q.region = ρ.region
      · have hp : q.path ≠ ρ.path := fun e => hq (by obtain ⟨qr, qp⟩ := q; obtain ⟨rr, rp⟩ := ρ; simp_all)
        rw [hr, hF] at hG; cases hG
        exact ⟨hrp, Or.inr ⟨famUpdate F ρ.path Lf, L₁, by rw [hr]; simp [AEnv.set],
          by simp [famUpdate, Function.update_of_ne hp, hL₁], rfl⟩⟩
      · exact ⟨hrp, Or.inr ⟨G, L₁, by simp [AEnv.set, Function.update_of_ne hr, hG], hL₁, rfl⟩⟩

/-- Store well-formedness carried across D-LetLoc-Advance-Field. `c` is `M`'s
binding at the argument `L'^{R.π}`, the redex's allocation entry and a member
of `N`; `D_v` is the traversal at the field position from `c↓(K,j)` ending at
`g`; `L_f` is fresh for `M` and the five components. -/
theorem StoreWF.field {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv} {S : Store}
    {L' L₀ Lf : Atom} {ρ : Pos} {K : Con} {j : ℕ} {τR τp τ' : Ty} {F : Path → Option Atom}
    {c cK g : Cursor}
    (h : StoreWF DD Θ Sg C A N U M S) (hM : MEnv.WF DD Θ M) (hwf : WfDecl DD) (hWO : WriteOnce S)
    (hA : AObs DD Θ A ρ (.loc ⟨L', ρ⟩)) (hN : (⟨L', ρ⟩ : Loc) ∈ N)
    (hU₀ : (⟨L₀, ρ.child ⟨K, j⟩⟩ : Loc) ∈ U)
    (hR : Θ ρ.region = some τR) (hτp : TypeAt DD τR ρ.path τp)
    (hty : TypeOfField DD K j τ') (hchain : FieldChain DD C ⟨L₀, ρ⟩ K j ⟨L', ρ⟩)
    (hF : A ρ.region = some (.started F)) (hc : MRes DD Θ M ⟨L', ρ⟩ c)
    (hcK : c.proj [⟨K, j⟩] = some cK) (Dv : VWF DD S (ρ.child ⟨K, j⟩) cK τ' g)
    (hLf : Lf ∉ M.atoms) (hSg : Lf ∉ LocSet.atoms Sg) (hC : Lf ∉ C.atoms) (hAa : Lf ∉ A.atoms)
    (hNa : Lf ∉ LocSet.atoms N) (hU : Lf ∉ LocSet.atoms U) :
    StoreWF DD Θ Sg (Function.update C ⟨Lf, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)))
      (A.set ρ.region (.started (famUpdate F ρ.path Lf))) (N ∪ {⟨Lf, ρ⟩}) U
      (Function.update M ⟨Lf, ρ⟩ (some (c.replace ⟨K, j⟩ g))) S := by
  obtain ⟨hcomplete, hcons, halloc, hnur, hwalk, hcover, hdisj, ⟨hch₁, hch₂, hch₃⟩, hmax, hnode, hcut, hstr,
    hmf, hcross⟩ := h
  have hMM : ∀ l : Loc, l.atom ∉ ({Lf} : Set Atom) →
      Function.update M ⟨Lf, ρ⟩ (some (c.replace ⟨K, j⟩ g)) l = M l :=
    fun l hl => Function.update_of_ne (fun e => hl (by rw [e]; rfl)) _ _
  have ne : ∀ {a : Atom}, a ≠ Lf → a ∉ ({Lf} : Set Atom) := fun h h' => h h'
  have nS : ∀ l ∈ Sg, l.atom ≠ Lf := fun l hl he => hSg ⟨l, hl, he⟩
  have nN : ∀ l ∈ N, l.atom ≠ Lf := fun l hl he => hNa ⟨l, hl, he⟩
  have nU : ∀ l ∈ U, l.atom ≠ Lf := fun l hl he => hU ⟨l, hl, he⟩
  have nA : ∀ q E, AObs DD Θ A q (.loc E) → E.atom ≠ Lf := fun q E hE he => hAa (he ▸ hE.loc_atom)
  have nCk : ∀ l le, C l = some le → l.atom ≠ Lf := fun l le hl he => hC ⟨l, le, hl, Or.inl he⟩
  have nCp : ∀ l le l', C l = some le → le.pred = some l' → l'.atom ≠ Lf := fun l le l' hl hp he =>
    hC ⟨l, le, hl, Or.inr (List.mem_map.2 ⟨l', LocExpr.pred_mem_locs hp, he⟩)⟩
  have hL' : L' ≠ Lf := nA ρ _ hA
  have hCρ : C ⟨Lf, ρ⟩ = none := by
    cases h' : C ⟨Lf, ρ⟩ with
    | none => rfl
    | some le => exact absurd rfl (nCk _ le h')
  have hCC : ∀ l le, C l = some le →
      Function.update C ⟨Lf, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)) l = some le := by
    intro l le hl
    rw [Function.update_of_ne (by rintro rfl; rw [hCρ] at hl; cases hl)]; exact hl
  have hCold : ∀ l le, Function.update C ⟨Lf, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)) l
      = some le → l ≠ ⟨Lf, ρ⟩ → C l = some le := fun l le h hk => by rwa [Function.update_of_ne hk] at h
  -- the cursors
  have hge : ∀ π, PathOf DD τp π → c.ix π ≤ (c.replace ⟨K, j⟩ g).ix π := replace_ix_ge hty hcK Dv
  have hidx : (c.replace ⟨K, j⟩ g).idx = c.idx := by
    have := Cursor.ix_replace_nil c g ⟨K, j⟩
    simpa [Cursor.ix, Cursor.rootAt, Cursor.proj_nil] using this
  have hnew := fun {q : Pos} {c₁ : Cursor}
      (h' : MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some (c.replace ⟨K, j⟩ g))) ⟨Lf, q⟩ c₁) =>
    upd_mres_new hLf hR hτp h'
  have hr0 : MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some (c.replace ⟨K, j⟩ g))) ⟨Lf, ρ⟩ (c.replace ⟨K, j⟩ g) := by
    simpa [Pos.extend_nil] using upd_mres_intro (M := M) (Lf := Lf) (d := c.replace ⟨K, j⟩ g) hR hτp (.nil _)
      (Cursor.proj_nil _)
  have hnewD : ∀ {q : Pos}, MDef DD Θ (Function.update M ⟨Lf, ρ⟩ (some (c.replace ⟨K, j⟩ g))) ⟨Lf, q⟩ →
      ∃ πc, q = ρ.extend πc ∧ PathOf DD τp πc := fun ⟨_, h'⟩ => by
    obtain ⟨πc, he, hπ, -⟩ := hnew h'; exact ⟨πc, he, hπ⟩
  have hfun0 : ∀ c₁, MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some (c.replace ⟨K, j⟩ g))) ⟨Lf, ρ⟩ c₁ →
      c₁ = c.replace ⟨K, j⟩ g := by
    intro c₁ h'
    obtain ⟨π, he, -, hp⟩ := hnew h'
    have : π = [] := by
      have := congrArg Pos.path he; simp [Pos.extend] at this; exact this
    subst this
    rw [Cursor.proj_nil, Option.some.injEq] at hp; exact hp.symm
  have hget0 : MGet DD Θ (Function.update M ⟨Lf, ρ⟩ (some (c.replace ⟨K, j⟩ g))) ⟨Lf, ρ⟩ =
      c.replace ⟨K, j⟩ g := by
    have hex : ∃ x, MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some (c.replace ⟨K, j⟩ g))) ⟨Lf, ρ⟩ x := ⟨_, hr0⟩
    unfold MGet; rw [dif_pos hex]; exact hfun0 _ (Classical.choose_spec hex)
  have hN_of : ∀ l : Loc, l.atom ≠ Lf → l ∈ N ∪ {(⟨Lf, ρ⟩ : Loc)} → l ∈ N := fun l ha hl =>
    hl.elim id (fun h' => absurd (by rw [Set.mem_singleton_iff.1 h']) ha)
  have hsrcL' : ¬ InSources C ⟨L', ρ⟩ := hch₃ ρ _ hA hN
  have hL'd : MDef DD Θ M ⟨L', ρ⟩ := ⟨c, hc⟩
  have hρrp : RegPath DD Θ ρ.region ρ.path := hA.1
  have hobs := fun (q : Pos) (E : Loc) => aobs_famUpdate (Lf := Lf) hF hρrp (q := q) (E := E)
  -- the field value: `M` resolves it to `c↓(K,j)`, and its end cursor is `g`
  obtain ⟨cx, hcx, -, τx, cu, hτx, ⟨Du⟩⟩ := hwalk _ hU₀
  have hcxK : cK = cx := by
    obtain ⟨hj1, -, ls, h0, hk, hlinks⟩ := hchain
    have hx₀ : ∃ c₀, MRes DD Θ M ⟨ls 0, ρ⟩ c₀ := by
      rcases Nat.lt_or_ge 1 j with hj | hj
      · obtain ⟨τk, -, hC'⟩ := hlinks 1 le_rfl (by omega)
        exact (hcons _ _ hC').2.1 _ rfl
      · have hj' : j = 1 := by omega
        subst hj'
        exact ⟨c, by simpa [hk] using hc⟩
    obtain ⟨c₀, hc₀⟩ := hx₀
    have hκ : c₀.proj [⟨K, j⟩] = some cx :=
      MRes.proj_of_extend hM hc₀ (π' := [⟨K, j⟩]) (by rw [h0]; exact hcx)
    obtain ⟨ck, hck, hpk⟩ := chain_proj_preserved hM hcons ls (j - 1)
      (fun i h1 h2 => by
        obtain ⟨τk, -, hC'⟩ := hlinks i h1 h2
        exact ⟨i, _, by omega, hC'⟩) hc₀ hκ (j - 1) le_rfl
    simp only [hk] at hck
    obtain rfl := MRes.functional hM hck hc
    rw [hcK] at hpk; exact Option.some.inj hpk
  subst hcxK
  have hτx' : τx = τ' := by
    obtain ⟨τR', hθ, hT⟩ := hτx
    simp only [Pos.child] at hθ hT
    rw [hR] at hθ; cases hθ
    have hT' := (hτp.append [⟨K, j⟩] τx).1 hT
    cases hT' with
    | cons τ τj τ'' κ π hκ' hτj hT'' =>
      cases hT''
      exact TypeOfField.functional hτj hty
  subst hτx'
  have hcu : cu = g := (lem_vwf_fun_functional hwf hWO Du Dv).1
  subst hcu
  have hend : endOf DD Θ S M ⟨L₀, ρ.child ⟨K, j⟩⟩ = cu := by
    have hMx : MGet DD Θ M ⟨L₀, ρ.child ⟨K, j⟩⟩ = cK := MGet_eq hM hcx
    have hex : ∃ τ c', PosTy DD Θ (ρ.child ⟨K, j⟩) τ ∧
        Nonempty (VWF DD S (ρ.child ⟨K, j⟩) (MGet DD Θ M ⟨L₀, ρ.child ⟨K, j⟩⟩) τ c') :=
      ⟨τx, cu, hτx, ⟨hMx ▸ Du⟩⟩
    have key : ∀ τ₁ c₁, PosTy DD Θ (ρ.child ⟨K, j⟩) τ₁ →
        VWF DD S (ρ.child ⟨K, j⟩) (MGet DD Θ M ⟨L₀, ρ.child ⟨K, j⟩⟩) τ₁ c₁ → c₁ = cu := by
      intro τ₁ c₁ hp D₁
      obtain rfl := PosTy.functional hp hτx
      rw [hMx] at D₁
      exact (lem_vwf_fun_functional hwf hWO D₁ Du).1
    simp only [endOf, dif_pos hex]
    obtain ⟨hp₁, ⟨D₁⟩⟩ := Classical.choose_spec (Classical.choose_spec hex)
    exact key _ _ hp₁ D₁
  -- the input's member-front at the entry: every member at `R.π` is at or below `c`
  have hfront₀ : front DD Θ S M N ⟨L', ρ⟩ = c := front_of_mem hN hc fun c' h' => MRes.functional hM h' hc
  have hmf₀ : ∀ Lx, ((⟨Lx, ρ⟩ : Loc) ∈ N ∨ (⟨Lx, ρ⟩ : Loc) ∈ U) → MDef DD Θ M ⟨Lx, ρ⟩ →
      ∀ π', PathOf DD τp π' → ∀ c', MFront DD Θ S M N U ⟨Lx, ρ⟩ c' → c'.ix π' ≤ c.ix π' := by
    intro Lx hx hd π' hπ' c' hc'
    have := hmf ρ _ hA Lx hx hd τp π' ⟨τR, hR, hτp⟩ hπ' c' hc'
    rwa [hfront₀] at this
  have hpos : ρ ∈ AEnv.positions DD Θ A := by
    obtain ⟨hrp, ⟨hA', -⟩ | ⟨F', L₁, hF', -, -⟩⟩ := hA
    · rw [hF] at hA'; cases hA'
    · exact ⟨by rw [hF']; rfl, hrp⟩
  have hi : (c.idx : ℤ) > S.maxIdx ρ := (halloc.2 ρ hpos _ hA).2.2 hN c hc
  have hentry : ∀ Lx, (⟨Lx, ρ⟩ : Loc) ∈ N → MDef DD Θ M ⟨Lx, ρ⟩ → (MGet DD Θ M ⟨Lx, ρ⟩).idx ≤ c.idx := by
    intro Lx hx hd
    have := hmax ρ _ hA Lx hx hd
    rwa [MGet_eq hM hc] at this
  have hcur : IsCursor DD τp c := MRes.isCursor hM hc hR hτp
  have hmemρ : ∀ Lx, (⟨Lx, ρ⟩ : Loc) ∈ N ∪ {(⟨Lf, ρ⟩ : Loc)} → Lx = Lf ∨ (⟨Lx, ρ⟩ : Loc) ∈ N := by
    rintro Lx (h' | h')
    · exact Or.inr h'
    · exact Or.inl (congrArg Loc.atom (Set.mem_singleton_iff.1 h'))
  have hmemq : ∀ (l : Loc), l.pos ≠ ρ → (l ∈ N ∪ {(⟨Lf, ρ⟩ : Loc)} ↔ l ∈ N) := by
    intro l hq
    refine ⟨fun h' => h'.elim id (fun h'' => absurd (by rw [Set.mem_singleton_iff.1 h'']) hq), Or.inl⟩
  have hposeq : ∀ β, (ρ.child ⟨K, j⟩).extend β = ρ.extend (⟨K, j⟩ :: β) := fun β => by
    simp [Pos.child, Pos.extend]
  refine ⟨?complete, ?constraints, ?allocation, ?nursery, ?walk, ?cover, ?disjoint, ?chains, ?entryMax,
    ?nodeOrder, ?cursorCut, ?straddler, ?memberFront, ?nurseryCross⟩
  case complete =>
    intro l hl
    obtain ⟨hd, τ'', c', c'', hp, hr, hv⟩ := hcomplete l hl
    exact ⟨(mdef_agree hMM (ne (nS l hl))).2 hd, τ'', c', c'', hp,
      by rw [mres_agree hMM (ne (nS l hl))]; exact hr, hv⟩
  case constraints =>
    intro l le hl
    by_cases hk : l = ⟨Lf, ρ⟩
    · subst hk
      rw [Function.update_self, Option.some.injEq] at hl
      subst hl
      have hcL' : MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some (c.replace ⟨K, j⟩ cu))) ⟨L', ρ⟩ c := by
        rw [mres_agree hMM (ne hL')]; exact hc
      refine ⟨⟨_, hr0⟩, fun l' hp => ?_, fun R' τ'' he => (by cases he), fun l' K' he => (by cases he),
        fun t he => (by cases he), fun l' K' j' t he => ⟨?_, fun c₁ c₂ h₁ h₂ => ?_⟩⟩
      · simp only [LocExpr.pred, Option.some.injEq] at hp; subst hp; exact ⟨_, hcL'⟩
      · simp only [LocExpr.advField.injEq] at he; obtain ⟨rfl, -⟩ := he; rfl
      · simp only [LocExpr.advField.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        rw [mres_agree hMM (ne hL')] at h₂
        obtain rfl := MRes.functional hM h₂ hc
        rw [hfun0 c₁ h₁]
        exact ⟨cK, cu, hcK, ⟨Dv⟩, rfl⟩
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
    refine ⟨fun R' hR' Lx π hπ hd => ?_, fun q _ E hE => ?_⟩
    · have hne : R' ≠ ρ.region := by rintro rfl; simp [AEnv.set] at hR'
      simp only [AEnv.set, Function.update_of_ne hne] at hR'
      by_cases hL : Lx = Lf
      · subst hL
        obtain ⟨π₀, hp, -⟩ := hnewD hd
        exact hne (congrArg Pos.region hp)
      · exact halloc.1 R' hR' Lx π hπ ((mdef_agree hMM (ne hL)).1 hd)
    · rcases (hobs q E).1 hE with ⟨rfl, rfl⟩ | ⟨hq, hE'⟩
      · refine ⟨⟨_, hr0⟩, fun hn => absurd (Or.inr rfl) hn, fun _ c₁ hc₁ => ?_⟩
        rw [hfun0 c₁ hc₁, hidx]; exact hi
      · have hpos' : q ∈ AEnv.positions DD Θ A := by
          obtain ⟨hrp, ⟨-, he⟩ | ⟨F', L₁, hF', -, -⟩⟩ := hE'
          · cases he
          · exact ⟨by rw [hF']; rfl, hrp⟩
        obtain ⟨hd, ha, hb⟩ := halloc.2 q hpos' E hE'
        have hEa := nA q E hE'
        have e := mres_agree (DD := DD) (Θ := Θ) hMM (ne hEa)
        have hEq : E.pos ≠ ρ := by rw [AObs.loc_pos hE']; exact hq
        exact ⟨(mdef_agree hMM (ne hEa)).2 hd,
          fun hn c τ'' hc' hp => ha (fun h' => hn (Or.inl h')) c τ'' (by rwa [e] at hc') hp,
          fun hn c hc' => hb ((hmemq E hEq).1 hn) c (by rwa [e] at hc')⟩
  case nursery =>
    rintro l (hl | hl)
    · obtain ⟨c', hc', hi'⟩ := hnur l hl
      exact ⟨c', by rw [mres_agree hMM (ne (nN l hl))]; exact hc', hi'⟩
    · rw [Set.mem_singleton_iff.1 hl]
      obtain ⟨c₀, hc₀, hni⟩ := hnur _ hN
      obtain rfl := MRes.functional hM hc₀ hc
      exact ⟨_, hr0, by rw [hidx]; exact hni⟩
  case walk =>
    intro l hl
    obtain ⟨c', hc', rest⟩ := hwalk l hl
    exact ⟨c', by rw [mres_agree hMM (ne (nU l hl))]; exact hc', rest⟩
  case cover =>
    intro q hq i hi'
    obtain ⟨Lx, hd⟩ := hq
    have hqM : q ∈ AllocPos DD Θ M := by
      by_cases hL : Lx = Lf
      · subst hL
        obtain ⟨πc, rfl, hπ⟩ := hnewD hd
        obtain ⟨τ₁, hτ₁⟩ := hπ.typeAt
        obtain ⟨c₁, hc₁, -⟩ := hcur.proj hτ₁
        exact ⟨L', _, hc.extend hR hτp hπ hc₁⟩
      · exact ⟨Lx, (mdef_agree hMM (ne hL)).1 hd⟩
    obtain ⟨lu, hlu, π', τ'', hp, hπ, hρe, h₁, h₂⟩ := hcover q hqM i hi'
    exact ⟨lu, hlu, π', τ'', hp, hπ, hρe, by rw [mget_agree hMM (ne (nU lu hlu))]; exact h₁,
      by rw [endOf_agree hMM (ne (nU lu hlu))]; exact h₂⟩
  case disjoint =>
    intro l₁ h₁ l₂ h₂ hne'
    rw [memberReads_agree hMM (ne (nU l₁ h₁)), memberReads_agree hMM (ne (nU l₂ h₂))]
    exact hdisj l₁ h₁ l₂ h₂ hne'
  case chains =>
    have hlinkEq : ∀ l' l : Loc, (∃ K₁ k t, Function.update C ⟨Lf, ρ⟩
        (some (.advField ⟨L', ρ⟩ K j ⟨τx, ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)) l' = some (.advField l K₁ k t)) ↔
        (∃ K₁ k t, C l' = some (.advField l K₁ k t)) ∨ (l' = ⟨Lf, ρ⟩ ∧ l = ⟨L', ρ⟩) := by
      intro l' l
      by_cases hk : l' = ⟨Lf, ρ⟩
      · subst hk
        rw [Function.update_self, hCρ]
        constructor
        · rintro ⟨K₁, k, t, he⟩
          simp only [Option.some.injEq, LocExpr.advField.injEq] at he
          exact Or.inr ⟨rfl, he.1.symm⟩
        · rintro (⟨K₁, k, t, he⟩ | ⟨-, rfl⟩)
          · cases he
          · exact ⟨K, j, _, rfl⟩
      · rw [Function.update_of_ne hk]
        exact ⟨Or.inl, fun h' => h'.resolve_right fun h'' => hk h''.1⟩
    have hnoLf : ∀ l' (q : Pos), ¬ (∃ K₁ k t, Function.update C ⟨Lf, ρ⟩
        (some (.advField ⟨L', ρ⟩ K j ⟨τx, ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)) l' = some (.advField ⟨Lf, q⟩ K₁ k t)) := by
      intro l' q h'
      rcases (hlinkEq _ _).1 h' with ⟨K₁, k, t, hC'⟩ | ⟨-, he⟩
      · exact nCp _ _ _ hC' rfl rfl
      · exact hL' (congrArg Loc.atom he).symm
    have hnoL' : ∀ l', ¬ (∃ K₁ k t, C l' = some (.advField ⟨L', ρ⟩ K₁ k t)) :=
      fun l' ⟨K₁, k, t, hC'⟩ => hsrcL' ⟨l', _, hC', rfl⟩
    have hmono : ∀ (q : Pos) (ls : List Atom),
        PosChain (fun l' l => ∃ K₁ k t, C l' = some (.advField l K₁ k t)) q ls →
        PosChain (fun l' l => ∃ K₁ k t, Function.update C ⟨Lf, ρ⟩
          (some (.advField ⟨L', ρ⟩ K j ⟨τx, ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)) l' = some (.advField l K₁ k t)) q ls :=
      fun q ls hc => hc.mono fun l' l h' => (hlinkEq _ _).2 (Or.inl h')
    have hback : ∀ (q : Pos) (ls : List Atom),
        PosChain (fun l' l => ∃ K₁ k t, Function.update C ⟨Lf, ρ⟩
          (some (.advField ⟨L', ρ⟩ K j ⟨τx, ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)) l' = some (.advField l K₁ k t)) q ls →
        (q ≠ ρ ∨ Lf ∉ ls) →
        PosChain (fun l' l => ∃ K₁ k t, C l' = some (.advField l K₁ k t)) q ls := by
      intro q ls hc hno
      refine ⟨hc.1, fun i hi => ((hlinkEq _ _).1 (hc.2 i hi)).resolve_right fun h' => ?_⟩
      rcases hno with hq | hLf'
      · exact hq (congrArg Loc.pos h'.1)
      · have he : ls[i + 1] = Lf := congrArg Loc.atom h'.1
        exact hLf' (he ▸ List.getElem_mem _)
    -- `L_f` stands only last in a chain
    have hlastLf : ∀ (ls : List Atom), PosChain (fun l' l => ∃ K₁ k t, Function.update C ⟨Lf, ρ⟩
          (some (.advField ⟨L', ρ⟩ K j ⟨τx, ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)) l' = some (.advField l K₁ k t)) ρ ls →
        ∀ i (hi : i < ls.length), ls[i] = Lf → i + 1 = ls.length :=
      fun ls hc i hi he => hc.last_of_noPred (fun l' => hnoLf l' ρ) hi he
    have hends_mem : ∀ (ls : List Atom) (a b : Atom),
        ({ls.head?, ls.getLast?} : Set (Option Atom)) = {some a, some b} → a ∈ ls ∧ b ∈ ls := by
      intro ls a b he
      have hm : ∀ x, some x ∈ ({ls.head?, ls.getLast?} : Set (Option Atom)) → x ∈ ls := by
        rintro x (h' | h')
        · exact List.mem_of_mem_head? h'.symm
        · exact List.mem_of_getLast? (Set.mem_singleton_iff.1 h').symm
      exact ⟨hm a (by rw [he]; simp), hm b (by rw [he]; simp)⟩
    -- the core: a pair with `L_f` at `R.π`
    have hcore : ∀ Ly, Ly ≠ Lf → (⟨Ly, ρ⟩ : Loc) ∈ N → MDef DD Θ M ⟨Ly, ρ⟩ →
        (c.idx = (MGet DD Θ M ⟨Ly, ρ⟩).idx ↔ ∃ ls, PosChain (fun l' l => ∃ K₁ k t, Function.update C ⟨Lf, ρ⟩
          (some (.advField ⟨L', ρ⟩ K j ⟨τx, ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)) l' = some (.advField l K₁ k t)) ρ ls ∧
          ({ls.head?, ls.getLast?} : Set (Option Atom)) = {some Lf, some Ly}) := by
      intro Ly hyL hyN hdy
      have hin := hch₁ Ly L' ρ hyN hN hdy hL'd
      rw [MGet_eq hM hc] at hin
      have hlk : ∀ a, a = L' → (∃ K₁ k t, Function.update C ⟨Lf, ρ⟩
          (some (.advField ⟨L', ρ⟩ K j ⟨τx, ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)) ⟨Lf, ρ⟩ = some (.advField ⟨a, ρ⟩ K₁ k t)) :=
        fun a ha => (hlinkEq _ _).2 (Or.inr ⟨rfl, by rw [ha]⟩)
      constructor
      · intro heq
        obtain ⟨ls, hc, hends⟩ := hin.1 heq.symm
        by_cases hyL' : Ly = L'
        · subst hyL'
          refine ⟨[Ly, Lf], ⟨by simp, fun i hi => ?_⟩, ?_⟩
          · simp only [List.length_cons, List.length_nil] at hi
            obtain rfl : i = 0 := by omega
            exact hlk Ly rfl
          · simp [Set.pair_comm]
        · obtain ⟨hyls, hL'ls⟩ := hends_mem ls Ly L' hends
          obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hL'ls
          have hlast := hc.last_of_noPred hnoL' hi hie
          have hne : ls ≠ [] := hc.1
          have hgl : ls.getLast hne = L' := by
            rw [List.getLast_eq_getElem]; simp only [show ls.length - 1 = i by omega]; exact hie
          have hhead : ls.head? = some Ly := by
            have : some Ly ∈ ({ls.head?, ls.getLast?} : Set (Option Atom)) := by rw [hends]; simp
            rcases this with h' | h'
            · exact h'.symm
            · rw [List.getLast?_eq_getLast hne, hgl] at h'
              exact absurd (Option.some.inj (Set.mem_singleton_iff.1 h')) hyL'
          refine ⟨ls ++ [Lf], (hmono ρ ls hc).snoc (hlk _ hgl), ?_⟩
          rw [List.head?_append_of_ne_nil _ hne, hhead]
          simp [Set.pair_comm]
      · rintro ⟨ls, hc, hends⟩
        obtain ⟨hLfls, -⟩ := hends_mem ls Lf Ly hends
        have hne : ls ≠ [] := hc.1
        have hglLf : ls.getLast hne = Lf := by
          obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hLfls
          have := hlastLf ls hc i hi hie
          rw [List.getLast_eq_getElem]; simp only [show ls.length - 1 = i by omega]; exact hie
        have hsplit : ls = ls.dropLast ++ [Lf] := by
          rw [← hglLf]; exact (List.dropLast_append_getLast hne).symm
        set ls' := ls.dropLast with hls'
        have hne' : ls' ≠ [] := by
          intro h0
          rw [h0, List.nil_append] at hsplit
          rw [hsplit] at hends
          have : some Ly ∈ ({some Lf, some Lf} : Set (Option Atom)) := by
            simp only [List.head?_cons, List.getLast?_singleton] at hends; rw [hends]; simp
          simp at this; exact hyL this
        rw [hsplit] at hc hends
        obtain ⟨hc', hlink⟩ := hc.of_snoc hne'
        have hgl' : ls'.getLast hne' = L' := by
          rcases (hlinkEq _ _).1 hlink with ⟨K₁, k, t, hC'⟩ | ⟨-, he⟩
          · rw [hCρ] at hC'; cases hC'
          · exact congrArg Loc.atom he
        have hnoLf' : Lf ∉ ls' := by
          intro hm
          obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hm
          have := hlastLf (ls' ++ [Lf]) (by rw [← hsplit]; exact hsplit ▸ hc) i (by simp; omega)
            (by rw [List.getElem_append_left hi]; exact hie)
          simp at this; omega
        have hcC := hback ρ ls' hc' (Or.inr hnoLf')
        have hhead : ls'.head? = some Ly := by
          have : some Ly ∈ ({(ls' ++ [Lf]).head?, (ls' ++ [Lf]).getLast?} : Set (Option Atom)) := by
            rw [hends]; simp
          rw [List.head?_append_of_ne_nil _ hne', List.getLast?_append, List.getLast?_singleton] at this
          rcases this with h' | h'
          · exact h'.symm
          · exact absurd (Option.some.inj (Set.mem_singleton_iff.1 h')) hyL
        have hends' : ({ls'.head?, ls'.getLast?} : Set (Option Atom)) = {some Ly, some L'} := by
          rw [hhead, List.getLast?_eq_getLast hne', hgl']
        exact (hin.2 ⟨ls', hcC, hends'⟩).symm
    refine ⟨fun Lx Ly q hx hy hdx hdy => ?_, fun lx hlx l₁ l₂ le₁ le₂ h₁ h₂ hp₁ hp₂ => ?_,
      fun q E hE hEN hsrc => ?_⟩
    · by_cases hq : q = ρ
      · subst q
        by_cases hx' : Lx = Lf <;> by_cases hy' : Ly = Lf
        · rw [hx', hy']
          exact ⟨fun _ => ⟨[Lf], ⟨by simp, fun i hi => by simp at hi⟩, by simp⟩, fun _ => rfl⟩
        · rw [hx', hget0, hidx, mget_agree hMM (ne hy')]
          exact hcore Ly hy' ((hmemρ Ly hy).resolve_left hy') ((mdef_agree hMM (ne hy')).1 hdy)
        · rw [hy', hget0, hidx, mget_agree hMM (ne hx'), eq_comm, Set.pair_comm]
          exact hcore Lx hx' ((hmemρ Lx hx).resolve_left hx') ((mdef_agree hMM (ne hx')).1 hdx)
        · have hxN := (hmemρ Lx hx).resolve_left hx'
          have hyN := (hmemρ Ly hy).resolve_left hy'
          rw [mget_agree hMM (ne hx'), mget_agree hMM (ne hy'), hch₁ Lx Ly ρ hxN hyN
            ((mdef_agree hMM (ne hx')).1 hdx) ((mdef_agree hMM (ne hy')).1 hdy)]
          refine ⟨fun ⟨ls, hc, he⟩ => ⟨ls, hmono ρ ls hc, he⟩, fun ⟨ls, hc, he⟩ => ⟨ls, hback ρ ls hc
            (Or.inr fun hm => ?_), he⟩⟩
          obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hm
          have hl := hlastLf ls hc i hi hie
          have : some Lf ∈ ({ls.head?, ls.getLast?} : Set (Option Atom)) := by
            right
            rw [List.getLast?_eq_getLast hc.1, List.getLast_eq_getElem]
            simp only [show ls.length - 1 = i by omega, hie]; rfl
          rw [he] at this
          rcases this with h' | h'
          · exact hx' (Option.some.inj h').symm
          · exact hy' (Option.some.inj (Set.mem_singleton_iff.1 h')).symm
      · have hxN := (hmemq ⟨Lx, q⟩ hq).1 hx
        have hyN := (hmemq ⟨Ly, q⟩ hq).1 hy
        rw [mget_agree hMM (ne (nN _ hxN)), mget_agree hMM (ne (nN _ hyN)), hch₁ Lx Ly q hxN hyN
          ((mdef_agree hMM (ne (nN _ hxN))).1 hdx) ((mdef_agree hMM (ne (nN _ hyN))).1 hdy)]
        exact ⟨fun ⟨ls, hc, he⟩ => ⟨ls, hmono q ls hc, he⟩,
          fun ⟨ls, hc, he⟩ => ⟨ls, hback q ls hc (Or.inl hq), he⟩⟩
    · by_cases hk₁ : l₁ = ⟨Lf, ρ⟩ <;> by_cases hk₂ : l₂ = ⟨Lf, ρ⟩
      · rw [hk₁, hk₂]
      · subst hk₁
        rw [Function.update_self, Option.some.injEq] at h₁; subst h₁
        simp only [LocExpr.pred, Option.some.injEq] at hp₁; subst hp₁
        exact absurd ⟨l₂, le₂, hCold _ _ h₂ hk₂, hp₂⟩ hsrcL'
      · subst hk₂
        rw [Function.update_self, Option.some.injEq] at h₂; subst h₂
        simp only [LocExpr.pred, Option.some.injEq] at hp₂; subst hp₂
        exact absurd ⟨l₁, le₁, hCold _ _ h₁ hk₁, hp₁⟩ hsrcL'
      · have h₁' := hCold _ _ h₁ hk₁
        exact hch₂ lx (hN_of lx (nCp _ _ _ h₁' hp₁) hlx) l₁ l₂ le₁ le₂ h₁' (hCold _ _ h₂ hk₂) hp₁ hp₂
    · obtain ⟨l₁, le, hl₁, hp⟩ := hsrc
      rcases (hobs q E).1 hE with ⟨hqρ, rfl⟩ | ⟨hq, hE'⟩
      · by_cases hk : l₁ = ⟨Lf, ρ⟩
        · subst hk
          rw [Function.update_self, Option.some.injEq] at hl₁; subst hl₁
          simp only [LocExpr.pred, Option.some.injEq, Loc.mk.injEq] at hp
          exact hL' hp.1
        · exact nCp _ _ _ (hCold _ _ hl₁ hk) hp rfl
      · have hEq : E.pos ≠ ρ := by rw [AObs.loc_pos hE']; exact hq
        by_cases hk : l₁ = ⟨Lf, ρ⟩
        · subst hk
          rw [Function.update_self, Option.some.injEq] at hl₁; subst hl₁
          simp only [LocExpr.pred, Option.some.injEq] at hp
          exact hEq (by rw [← hp])
        · exact hch₃ q E hE' ((hmemq E hEq).1 hEN) ⟨l₁, le, hCold _ _ hl₁ hk, hp⟩
  case entryMax =>
    intro q E hE Lx hx hd
    rcases (hobs q E).1 hE with ⟨rfl, rfl⟩ | ⟨hq, hE'⟩
    · rcases hmemρ Lx hx with rfl | hxN
      · exact le_refl _
      · have hL : Lx ≠ Lf := nN _ hxN
        rw [hget0, mget_agree hMM (ne hL), hidx]
        exact hentry Lx hxN ((mdef_agree hMM (ne hL)).1 hd)
    · have hxN := (hmemq ⟨Lx, q⟩ hq).1 hx
      rw [mget_agree hMM (ne (nN _ hxN)), mget_agree hMM (ne (nA q E hE'))]
      exact hmax q E hE' Lx hxN ((mdef_agree hMM (ne (nN _ hxN))).1 hd)
  case nodeOrder =>
    intro lu hlu
    rw [mget_agree hMM (ne (nU lu hlu))]
    exact hnode lu hlu
  case cursorCut =>
    intro lx hlx hd τ'' π₁ π₂ hp h₁ h₂ hpre c₀ hc₀ i₁ hi₁ hlt i₂ hi₂ hge' n₁ n₂ hs₁ hs₂
    by_cases hL : lx.atom = Lf
    · have hlxe : lx = ⟨Lf, ρ⟩ := by
        rcases hlx with (hl | hl) | hl
        · exact absurd hL (nN _ hl)
        · exact Set.mem_singleton_iff.1 hl
        · exact absurd hL (nU _ hl)
      subst hlxe
      have hc₀' : c₀ = c.replace ⟨K, j⟩ cu := by
        rcases hc₀ with ⟨-, rfl⟩ | ⟨hu, -⟩
        · exact hget0
        · exact absurd rfl (nU _ hu)
      subst hc₀'
      have hτ'' : τ'' = τp := PosTy.functional hp ⟨τR, hR, hτp⟩
      subst τ''
      obtain ⟨γ, rfl⟩ := hpre
      have houtside : ∀ π₁, PathOf DD τp π₁ → PathOf DD τp (π₁ ++ γ) →
          (c.replace ⟨K, j⟩ cu).ix π₁ = c.ix π₁ →
          i₁ ∈ S.domAt (ρ.extend π₁) → i₁ < (c.replace ⟨K, j⟩ cu).ix π₁ →
          i₂ ∈ S.domAt (ρ.extend (π₁ ++ γ)) → i₂ ≥ (c.replace ⟨K, j⟩ cu).ix (π₁ ++ γ) →
          Stamp S ⟨ρ.extend π₁, i₁⟩ n₁ → Stamp S ⟨ρ.extend (π₁ ++ γ), i₂⟩ n₂ → n₁ < n₂ := by
        intro π₁ h₁ h₂ heq hi₁ hlt hi₂ hge' hs₁ hs₂
        exact hcut ⟨L', ρ⟩ (Or.inl hN) hL'd τp π₁ (π₁ ++ γ) ⟨τR, hR, hτp⟩ h₁ h₂ ⟨γ, rfl⟩ c
          (Or.inl ⟨hN, (MGet_eq hM hc).symm⟩) i₁ hi₁ (by rwa [heq] at hlt) i₂ hi₂
          (le_trans (hge _ h₂) hge') n₁ n₂ hs₁ hs₂
      cases π₁ with
      | nil => exact houtside [] h₁ h₂ (Cursor.ix_replace_nil c cu _) hi₁ hlt hi₂ hge' hs₁ hs₂
      | cons κ' β =>
        by_cases hk : κ' = ⟨K, j⟩
        · subst hk
          cases h₁ with
          | cons _ τj _ _ _ hτj hβ =>
            obtain rfl := TypeOfField.functional hτj hty
            simp only [List.cons_append] at h₂ hi₂ hge' hs₂
            cases h₂ with
            | cons _ τj' _ _ _ hτj' hβγ =>
              obtain rfl := TypeOfField.functional hτj' hty
              rw [Cursor.ix_replace_self] at hlt hge'
              rw [← hposeq] at hi₁ hi₂ hs₁ hs₂
              exact hcut ⟨L₀, ρ.child ⟨K, j⟩⟩ (Or.inr hU₀) ⟨cK, hcx⟩ _ β (β ++ γ) hτx hβ hβγ ⟨γ, rfl⟩ cu
                (Or.inr ⟨hU₀, hend.symm⟩) i₁ hi₁ hlt i₂ hi₂ hge' n₁ n₂ hs₁ hs₂
        · exact houtside (κ' :: β) h₁ h₂ (Cursor.ix_replace_ne c cu hk β) hi₁ hlt hi₂ hge' hs₁ hs₂
    · have hlxN : lx ∈ N ∨ lx ∈ U := hlx.imp (hN_of lx hL) id
      have hc'' : MFront DD Θ S M N U lx c₀ := by
        refine (mfront_agree hMM (ne hL) c₀).1 ?_
        rcases hc₀ with ⟨hn, e⟩ | ⟨hu, e⟩
        · exact Or.inl ⟨hN_of lx hL hn, e⟩
        · exact Or.inr ⟨hu, e⟩
      exact hcut lx hlxN ((mdef_agree hMM (ne hL)).1 hd) τ'' π₁ π₂ hp h₁ h₂ hpre c₀ hc'' i₁ hi₁ hlt i₂ hi₂
        hge' n₁ n₂ hs₁ hs₂
  case straddler =>
    intro q E hE Lx hx hsp
    rcases (hobs q E).1 hE with ⟨hqρ, rfl⟩ | ⟨hq, hE'⟩
    · subst q
      by_cases hL : Lx = Lf
      · exfalso
        obtain ⟨π', τ'', hne', -, -, hm⟩ := hsp
        subst hL
        rcases hm with hm | hm
        · exact nN _ hm rfl
        · exact StoreTags.extend_ne hne' (congrArg Loc.pos (Set.mem_singleton_iff.1 hm))
      · have hxN := (hmemρ Lx hx).resolve_left hL
        obtain ⟨π', τ'', hne', hpt, hpo, hm⟩ := hsp
        obtain ⟨hpos', hfl, k, ls, h0, hk, hch⟩ :=
          hstr ρ _ hA Lx hxN ⟨π', τ'', hne', hpt, hpo, hN_of _ hL hm⟩
        refine ⟨hpos', fun ⟨le, hle, hadv⟩ => hfl ⟨le, hCold _ _ hle (fun e => hL (congrArg Loc.atom e)), hadv⟩,
          k + 1, fun i => if i ≤ k then ls i else Lf, by simp [h0], by simp, fun i h1 h2 => ?_⟩
        by_cases hik : i ≤ k
        · obtain ⟨K', ki, t, hC'⟩ := hch i h1 hik
          refine ⟨K', ki, t, ?_⟩
          simp only [hik, if_true, show i - 1 ≤ k by omega]
          exact hCC _ _ hC'
        · have hi : i = k + 1 := by omega
          subst hi
          refine ⟨K, j, ⟨τx, ⟨L₀, ρ.child ⟨K, j⟩⟩⟩, ?_⟩
          simp only [show ¬ (k + 1 ≤ k) by omega, if_false, show k + 1 - 1 = k by omega, le_refl, if_true]
          simp only at hk
          rw [hk]
          exact Function.update_self _ _ _
    · have hxN := (hmemq ⟨Lx, q⟩ hq).1 hx
      have hL : Lx ≠ Lf := nN _ hxN
      obtain ⟨π', τ'', hne', hpt, hpo, hm⟩ := hsp
      obtain ⟨hpos', hfl, k, ls, h0, hk, hch⟩ :=
        hstr q E hE' Lx hxN ⟨π', τ'', hne', hpt, hpo, hN_of _ hL hm⟩
      have hkey : (⟨Lx, q⟩ : Loc) ≠ ⟨Lf, ρ⟩ := fun e => hL (congrArg Loc.atom e)
      refine ⟨hpos', fun ⟨le, hle, hadv⟩ => hfl ⟨le, hCold _ _ hle hkey, hadv⟩, k, ls, h0, hk,
        fun i h1 h2 => ?_⟩
      obtain ⟨K', ki, t, hC'⟩ := hch i h1 h2
      exact ⟨K', ki, t, hCC _ _ hC'⟩
  case memberFront =>
    intro q E hE Lx hx hd τ'' π' hp hπ' c₀ hc₀
    rcases (hobs q E).1 hE with ⟨hqρ, rfl⟩ | ⟨hq, hE'⟩
    · subst q
      rw [front_of_mem (Or.inr rfl) hr0 hfun0]
      have hτ'' : τ'' = τp := PosTy.functional hp ⟨τR, hR, hτp⟩
      subst τ''
      by_cases hL : Lx = Lf
      · subst hL
        rcases hc₀ with ⟨-, rfl⟩ | ⟨hu, -⟩
        · rw [hget0]
        · exact absurd rfl (nU _ hu)
      · have hx' : (⟨Lx, ρ⟩ : Loc) ∈ N ∨ (⟨Lx, ρ⟩ : Loc) ∈ U := hx.imp (hN_of _ hL) id
        have hc'' : MFront DD Θ S M N U ⟨Lx, ρ⟩ c₀ := by
          refine (mfront_agree hMM (ne hL) c₀).1 ?_
          rcases hc₀ with ⟨hn, e⟩ | ⟨hu, e⟩
          · exact Or.inl ⟨hN_of _ hL hn, e⟩
          · exact Or.inr ⟨hu, e⟩
        exact le_trans (hmf₀ Lx hx' ((mdef_agree hMM (ne hL)).1 hd) π' hπ' c₀ hc'') (hge π' hπ')
    · have hEa := nA q E hE'
      have hEq : E.pos ≠ ρ := by rw [AObs.loc_pos hE']; exact hq
      have hL : Lx ≠ Lf := by
        rintro rfl
        rcases hx with hx | hx
        · exact nN _ ((hmemq _ hq).1 hx) rfl
        · exact nU _ hx rfl
      have hx' : (⟨Lx, q⟩ : Loc) ∈ N ∨ (⟨Lx, q⟩ : Loc) ∈ U := hx.imp (hmemq _ hq).1 id
      have hc'' : MFront DD Θ S M N U ⟨Lx, q⟩ c₀ := by
        refine (mfront_agree hMM (ne hL) c₀).1 ?_
        rcases hc₀ with ⟨hn, e⟩ | ⟨hu, e⟩
        · exact Or.inl ⟨(hmemq _ hq).1 hn, e⟩
        · exact Or.inr ⟨hu, e⟩
      rw [front_agree hMM (ne hEa), front_N_congr (hmemq E hEq)]
      exact hmf q E hE' Lx hx' ((mdef_agree hMM (ne hL)).1 hd) τ'' π' hp hπ' c₀ hc''
  case nurseryCross =>
    intro Lx Ly q hx hy hdx hdy τ'' π₁ π₂ hp h₁ h₂ hpre hlt
    by_cases hq : q = ρ
    · subst q
      have hτ'' : τ'' = τp := PosTy.functional hp ⟨τR, hR, hτp⟩
      subst τ''
      have hbd : ∀ Lz, (⟨Lz, ρ⟩ : Loc) ∈ N → Lz ≠ Lf → MDef DD Θ M ⟨Lz, ρ⟩ →
          ∀ π', PathOf DD τp π' → (MGet DD Θ M ⟨Lz, ρ⟩).ix π' ≤ (c.replace ⟨K, j⟩ cu).ix π' := by
        intro Lz hz hzL hdz π' hπ'
        exact le_trans (hmf₀ Lz (Or.inl hz) hdz π' hπ' _ (Or.inl ⟨hz, rfl⟩)) (hge π' hπ')
      by_cases hx' : Lx = Lf <;> by_cases hy' : Ly = Lf
      · rw [hx', hy'] at hlt; exact absurd hlt (lt_irrefl _)
      · rw [hx'] at hlt
        have hyN := (hmemρ Ly hy).resolve_left hy'
        rw [hget0, mget_agree hMM (ne hy')] at hlt
        exact absurd (hbd Ly hyN hy' ((mdef_agree hMM (ne hy')).1 hdy) π₁ h₁) (not_le.2 hlt)
      · rw [hy', hget0, mget_agree hMM (ne hx')]
        exact hbd Lx ((hmemρ Lx hx).resolve_left hx') hx' ((mdef_agree hMM (ne hx')).1 hdx) π₂ h₂
      · rw [mget_agree hMM (ne hx'), mget_agree hMM (ne hy')] at hlt ⊢
        exact hcross Lx Ly ρ ((hmemρ Lx hx).resolve_left hx') ((hmemρ Ly hy).resolve_left hy')
          ((mdef_agree hMM (ne hx')).1 hdx) ((mdef_agree hMM (ne hy')).1 hdy) τp π₁ π₂ hp h₁ h₂ hpre hlt
    · have hxN := (hmemq ⟨Lx, q⟩ hq).1 hx
      have hyN := (hmemq ⟨Ly, q⟩ hq).1 hy
      rw [mget_agree hMM (ne (nN _ hxN)), mget_agree hMM (ne (nN _ hyN))] at hlt ⊢
      exact hcross Lx Ly q hxN hyN ((mdef_agree hMM (ne (nN _ hxN))).1 hdx)
        ((mdef_agree hMM (ne (nN _ hyN))).1 hdy) τ'' π₁ π₂ hp h₁ h₂ hpre hlt


end SoCal

/-
Store well-formedness carried across D-LetLoc-After (lem:preservation-la, item
rp:invariant, the text's paragraphs on store well-formedness): the location map
gains `L_f^{R.π} ↦ c'`, `c'` the end of the traversal from `c = M(L'^{R.π})`
at `τ' = typeAt(τ_R, π)`; `C` the entry `after τ'@L'^{R.π}` at `L_f^{R.π}`;
`A` the descendant-set update writing `L_f` on `desc_R(π)`; and `N` the family
of `L_f` beneath `R.π`, with no subtraction. The written-index bound (†) at
`R.π` is proved first: at `π = ε` by lem:front-witness, at `π = π₀.κ` by the
text's contradiction through the write order at the parent position.
-/
import SoCal.Results.StoreField
import SoCal.Results.EntryFrontIdentity

namespace SoCal

variable {DD : Decls} {Θ : Theta}

theorem AObs.loc_mem_positions {A : AEnv} {q : Pos} {E : Loc} (h : AObs DD Θ A q (.loc E)) :
    q ∈ AEnv.positions DD Θ A := by
  obtain ⟨hrp, ⟨-, he⟩ | ⟨F, L, hF, -, -⟩⟩ := h
  · cases he
  · exact ⟨by rw [hF]; rfl, hrp⟩

/-- (†) at `R.π` with `π = ε` (lem:preservation-la, *Where `π = ε`*):
lem:front-witness at the input, whose only prefix split of `ε` is `ε.ε`, so
the entry it names is `L'^R` and its frontier is `c'`. -/
theorem la_dagger_root {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv} {S : Store}
    (h : StoreWF DD Θ Sg C A N U M S) (hwf : WfDecl DD) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hAwf : AEnv.WF DD Θ A) {L' : Atom} {ρ : Pos} {c' : Cursor}
    (hA : AObs DD Θ A ρ (.loc ⟨L', ρ⟩)) (hπ : ρ.path = [])
    (hfront : front DD Θ S M N ⟨L', ρ⟩ = c') :
    (c'.idx : ℤ) > S.maxIdx ρ := by
  obtain ⟨R, π⟩ := ρ
  simp only at hπ; subst hπ
  obtain ⟨π₀, π₁, E, he, hE, hgt, -⟩ :=
    lem_front_witness hwf hwl hAwf h.claimsWalk h.claimsCover h.memberFront h.allocation.2 hA
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he.symm
  obtain rfl := Obs.loc.inj (AObs.functional hE hA)
  rw [hfront, Cursor.ix_nil] at hgt
  exact hgt

/-- (†) at `R.π` with `π = π₀.κ` (lem:preservation-la, *Where `π` is not
empty*), by contradiction. A written `b ≥ c'(ε)` at `R.π` is covered by some
`L_w ∈ U` at `R.π₁` (swf:claims-cover). At `π'' = ε`, swf:member-front against
`front(L') = c'` refuses it. Otherwise the covering traversal reads `b` inside
factored field `κ` of a use `N` at the parent position (lem:deep-extent,
lem:read-address), whose tag cell `t` is stamped above `b` (swf:node-order);
swf:cursor-cut at the parent entry `E ∈ N`, with `t` below `f_E(ε)`
(awf:above-mark) and `b` at or above `f_E(κ) = M(L_v^{R.π})(ε) ≤ c(ε) < c'(ε)`,
puts it below. `E`, `L_v` and the projection are the parent-position facts
lem:future-claim, lem:live-prefix and lem:field-projection supply. -/
theorem la_dagger_deep {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv} {S : Store}
    (h : StoreWF DD Θ Sg C A N U M S) (hM : MEnv.WF DD Θ M) (hwf : WfDecl DD) (hWO : WriteOnce S)
    {L' : Atom} {ρ : Pos} {τR τ' : Ty} {c c' : Cursor}
    (hA : AObs DD Θ A ρ (.loc ⟨L', ρ⟩)) (hR : Θ ρ.region = some τR) (hτ' : TypeAt DD τR ρ.path τ')
    (hN : (⟨L', ρ⟩ : Loc) ∉ N) (hc : MRes DD Θ M ⟨L', ρ⟩ c) (Dv : VWF DD S ρ c τ' c')
    {π₀ : Path} {κ : Key} (hπ : ρ.path = π₀ ++ [κ])
    {E : Loc} (hE : AObs DD Θ A ⟨ρ.region, π₀⟩ (.loc E)) (hEN : E ∈ N)
    {Lv : Atom} (hLv : (⟨Lv, ρ⟩ : Loc) ∈ N)
    (hproj : ∀ cE cx, MRes DD Θ M E cE → MRes DD Θ M ⟨Lv, ρ⟩ cx → cE.proj [κ] = some cx) :
    (c'.idx : ℤ) > S.maxIdx ρ := by
  by_contra hlt
  replace hlt := not_lt.1 hlt
  have hfront : front DD Θ S M N ⟨L', ρ⟩ = c' := front_of_vwf hwf hWO hM hN hc ⟨τR, hR, hτ'⟩ Dv
  -- a written `b ≥ c'(ε)` at `R.π`
  have hne : (S.domAt ρ).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    have := (Store.maxIdx_spec S ρ).2.2.1 h0
    omega
  obtain ⟨b, hb, hbeq⟩ := (Store.maxIdx_spec S ρ).2.2.2 hne
  have hbge : c'.idx ≤ b := by omega
  -- its covering member and that member's traversal
  obtain ⟨lu, hlu, π', τu, hpu, hπ', hρe, h₁, h₂⟩ := h.claimsCover ρ ⟨L', ⟨c, hc⟩⟩ b hb
  obtain ⟨cu₀, hcu₀, -, τw, cu, hτw, ⟨Du⟩⟩ := h.claimsWalk lu hlu
  obtain rfl : τw = τu := PosTy.functional hτw hpu
  have hG := MGet_eq hM hcu₀
  have hend : endOf DD Θ S M lu = cu := endOf_of_vwf hwf hWO hM hcu₀ hτw Du
  rw [hend] at h₂
  have Dw : VWF DD S lu.pos (MGet DD Θ M lu) τw cu := hG ▸ Du
  -- `c(ε) < c'(ε)` (lem:vwf-forward)
  have hcc' : c.idx < c'.idx := by
    obtain ⟨n, n', h0, h0', -, hlt'⟩ := lem_vwf_forward Dv [] (.nil _)
    rw [Cursor.rootAt_nil] at h0 h0'
    cases h0; cases h0'
    exact hlt' rfl
  rcases List.eq_nil_or_concat π' with rfl | ⟨α, κ', rfl⟩
  · -- `π'' = ε`: swf:member-front at `R.π` against `front(L') = c'`
    have hlpos : lu.pos = ρ := by rw [hρe, Pos.extend_nil]
    obtain ⟨Lu, q⟩ := lu
    simp only at hlpos
    subst hlpos
    have hmf := h.memberFront q ⟨L', q⟩ hA Lu (Or.inr hlu) ⟨cu₀, hcu₀⟩ τ' [] ⟨τR, hR, hτ'⟩ (.nil _) cu
      (Or.inr ⟨hlu, hend.symm⟩)
    rw [hfront, Cursor.ix_nil, Cursor.ix_nil] at hmf
    rw [Cursor.ix_nil] at h₂
    omega
  · -- `π''` non-empty: the parent position `R.π₀`
    simp only [List.concat_eq_append] at hπ' hρe h₁ h₂ Dw
    have hpath : ρ.path = lu.pos.path ++ (α ++ [κ']) := by rw [hρe]; rfl
    have hreg : ρ.region = lu.pos.region := by rw [hρe]; rfl
    rw [hπ, ← List.append_assoc] at hpath
    obtain ⟨hα, hκ⟩ := List.append_inj' hpath rfl
    simp only [List.cons.injEq, and_true] at hκ
    subst hκ
    obtain ⟨DC, j⟩ := κ
    -- `b` is read by the covering traversal at `α.κ` (lem:deep-extent, items 3 and 4)
    obtain ⟨-, -, h3, h4⟩ := lem_deep_extent hWO Dw (α ++ [⟨DC, j⟩]) hπ'
    have hread : VWF.ReadAt ⟨_, _, _, _, Dw⟩ ⟨lu.pos.extend (α ++ [⟨DC, j⟩]), b⟩ (α ++ [⟨DC, j⟩]) := by
      rcases h3 b h₁ h₂ with hb0 | hr
      · rw [hb0]; exact h4 (by simp) (lt_of_le_of_lt h₁ h₂)
      · exact hr
    -- the use `N` at `α` whose field-`j` subderivation reads `b` (lem:read-address)
    obtain ⟨Nn, hUse, -, Nj, hNj, hRj, -⟩ := lem_read_address hWO _ _ α [] DC j hread
    have hbR : (⟨lu.pos.extend (α ++ [⟨DC, j⟩]), b⟩ : Addr) ∈ Nn.2.2.2.2.reads DD :=
      (VWF.facSub_subDeriv hNj).reads_sub hRj.mem_reads
    have hNpos : Nn.1 = lu.pos.extend α := hUse.pos
    have hEpos : E.pos = ⟨ρ.region, π₀⟩ := AObs.loc_pos hE
    have hNE : Nn.1 = E.pos := by
      rw [hNpos, hEpos, hreg, hα]; rfl
    have htb : (⟨lu.pos.extend (α ++ [⟨DC, j⟩]), b⟩ : Addr) ≠ Nn.2.2.2.2.rootCell DD := by
      intro he
      have := congrArg (fun a : Addr => a.pos.path.length) he
      simp only [VWF.rootCell, hNpos, Pos.extend, List.length_append, List.length_singleton] at this
      omega
    have hbw : (⟨lu.pos.extend (α ++ [⟨DC, j⟩]), b⟩ : Addr) ∈ S.addrs := by rw [← hρe]; exact hb
    obtain ⟨nt, hnt⟩ := stamp_of_mem (VWF.rootCell_written Nn)
    obtain ⟨nb, hnb⟩ := stamp_of_mem hbw
    -- swf:node-order at `N`: `stamp(t) > stamp(b)`
    have hord := h.nodeOrder lu hlu τw cu Dw hτw Nn hUse.subDeriv _ hbR htb nt nb hnt hnb
    -- swf:cursor-cut at `E ∈ N`, `π₁ = ε`, `π₂ = κ`: `stamp(t) < stamp(b)`
    obtain ⟨hdE, -, hbE⟩ := h.allocation.2 _ (AObs.loc_mem_positions hE) E hE
    obtain ⟨cE, hcE⟩ := hdE
    obtain ⟨cx, hcx, -⟩ := h.nursery _ hLv
    have hpr := hproj cE cx hcE hcx
    have hGE := MGet_eq hM hcE
    obtain ⟨τE, hτE, hκE⟩ := PathOf.split (τ := τR) (π₀ := π₀) (π₁ := [⟨DC, j⟩]) (by rw [← hπ]; exact hτ'.pathOf)
    have hPE : PosTy DD Θ E.pos τE := ⟨τR, by rw [hEpos]; exact hR, by rw [hEpos]; exact hτE⟩
    have ht₁ : Nn.2.1.idx ∈ S.domAt (E.pos.extend []) := by
      rw [Pos.extend_nil, ← hNE]; exact VWF.rootCell_written Nn
    have ht₁' : Nn.2.1.idx < (MGet DD Θ M E).ix [] := by
      rw [Cursor.ix_nil, hGE]
      have := (Store.maxIdx_spec S E.pos).1 _ (by rw [← hNE]; exact VWF.rootCell_written Nn)
      have := hbE hEN cE hcE
      rw [← hEpos] at this
      omega
    have hb₂ : b ∈ S.domAt (E.pos.extend [⟨DC, j⟩]) := by
      have : E.pos.extend [⟨DC, j⟩] = ρ := by
        rw [hEpos]; obtain ⟨ρr, ρp⟩ := ρ; simp only at hπ; simp [Pos.extend, hπ]
      rw [this]; exact hb
    have hb₂' : b ≥ (MGet DD Θ M E).ix [⟨DC, j⟩] := by
      have hix : (MGet DD Θ M E).ix [⟨DC, j⟩] = cx.idx := by
        simp [Cursor.ix, Cursor.rootAt, hGE, hpr]
      have hmax := h.entryMax ρ _ hA Lv hLv ⟨cx, hcx⟩
      rw [MGet_eq hM hcx, MGet_eq hM hc] at hmax
      omega
    have hs₁ : Stamp S ⟨E.pos.extend [], Nn.2.1.idx⟩ nt := by
      rw [Pos.extend_nil, ← hNE]; exact hnt
    have hs₂ : Stamp S ⟨E.pos.extend [⟨DC, j⟩], b⟩ nb := by
      have : E.pos.extend [⟨DC, j⟩] = lu.pos.extend (α ++ [⟨DC, j⟩]) := by
        rw [hEpos, hreg, hα]; simp [Pos.extend]
      rw [this]; exact hnb
    have hcut := h.cursorCut E (Or.inl hEN) ⟨cE, hcE⟩ τE [] [⟨DC, j⟩] hPE (.nil _) hκE ⟨_, rfl⟩
      (MGet DD Θ M E) (Or.inl ⟨hEN, rfl⟩) _ ht₁ ht₁' b hb₂ hb₂' nt nb hs₁ hs₂
    omega

/-- Store well-formedness carried across D-LetLoc-After. `c` is `M`'s binding at
the argument `L'^{R.π}`, the redex's allocation entry, complete, consumable and
not pending; `c'` is the traversal's end; `L_f` is fresh for `M` and the five
components; no member of `N` stands strictly beneath `R.π` (the sole-occupancy
premise); the whole family sits above the store's marks ((†) at `ε`,
lem:family-frontier beneath), and a consumable member beneath ends within `c'`
(lem:advance-claim-below, part 3). -/
theorem StoreWF.after {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv} {S : Store}
    {L' Lf : Atom} {ρ : Pos} {τR τp : Ty} {F : Path → Option Atom} {c c' : Cursor}
    (h : StoreWF DD Θ Sg C A N U M S) (hM : MEnv.WF DD Θ M) (hwf : WfDecl DD) (hWO : WriteOnce S)
    (hA : AObs DD Θ A ρ (.loc ⟨L', ρ⟩)) (hN : (⟨L', ρ⟩ : Loc) ∉ N) (hUL : (⟨L', ρ⟩ : Loc) ∈ U)
    (hR : Θ ρ.region = some τR) (hτp : TypeAt DD τR ρ.path τp)
    (hbelow : ∀ πc, PathOf DD τp πc → πc ≠ [] → ∀ l ∈ N, l.pos ≠ ρ.extend πc)
    (hF : A ρ.region = some (.started F)) (hc : MRes DD Θ M ⟨L', ρ⟩ c) (Dv : VWF DD S ρ c τp c')
    (hLf : Lf ∉ M.atoms) (hSg : Lf ∉ LocSet.atoms Sg) (hC : Lf ∉ C.atoms) (hAa : Lf ∉ A.atoms)
    (hNa : Lf ∉ LocSet.atoms N) (hU : Lf ∉ LocSet.atoms U)
    (hff : ∀ πc, PathOf DD τp πc → (c'.ix πc : ℤ) > S.maxIdx (ρ.extend πc))
    (hacb : ∀ Lu π'', PathOf DD τp π'' → π'' ≠ [] → (⟨Lu, ρ.extend π''⟩ : Loc) ∈ U →
      ∀ τκ, TypeAt DD τp π'' τκ → ∀ πe, PathOf DD τκ πe →
        (endOf DD Θ S M ⟨Lu, ρ.extend π''⟩).ix πe ≤ c'.ix (π'' ++ πe)) :
    StoreWF DD Θ Sg (Function.update C ⟨Lf, ρ⟩ (some (.after ⟨τp, ⟨L', ρ⟩⟩))) (apA DD Θ A ⟨Lf, ρ⟩ F)
      (N ∪ outFam DD ⟨Lf, ρ⟩ τp) U (Function.update M ⟨Lf, ρ⟩ (some c')) S := by
  obtain ⟨hcomplete, hcons, halloc, hnur, hwalk, hcover, hdisj, ⟨hch₁, hch₂, hch₃⟩, hmax, hnode, hcut, hstr,
    hmf, hcross⟩ := h
  have hMM : ∀ l : Loc, l.atom ∉ ({Lf} : Set Atom) → Function.update M ⟨Lf, ρ⟩ (some c') l = M l :=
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
      Function.update C ⟨Lf, ρ⟩ (some (.after ⟨τp, ⟨L', ρ⟩⟩)) l = some le := by
    intro l le hl
    rw [Function.update_of_ne (by rintro rfl; rw [hCρ] at hl; cases hl)]; exact hl
  have hCold : ∀ l le, Function.update C ⟨Lf, ρ⟩ (some (.after ⟨τp, ⟨L', ρ⟩⟩)) l = some le →
      l ≠ ⟨Lf, ρ⟩ → C l = some le := fun l le h hk => by rwa [Function.update_of_ne hk] at h
  -- `c` and `c'`, layout cursors of `τ_p`
  have hcur₀ : IsCursor DD τp c := MRes.isCursor hM hc hR hτp
  have hcur : IsCursor DD τp c' := VWF.end_isCursor hwf Dv
  have hproj : ∀ π, PathOf DD τp π → ∃ c'', c'.proj π = some c'' := by
    intro π hπ
    obtain ⟨τ', hτ'⟩ := hπ.typeAt
    obtain ⟨c'', hc'', -⟩ := hcur.proj hτ'
    exact ⟨c'', hc''⟩
  have hnew := fun {q : Pos} {c'' : Cursor} (h' : MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c')) ⟨Lf, q⟩ c'') =>
    upd_mres_new hLf hR hτp h'
  have hnewD : ∀ {q : Pos}, MDef DD Θ (Function.update M ⟨Lf, ρ⟩ (some c')) ⟨Lf, q⟩ →
      q ∈ outPos DD ⟨Lf, ρ⟩ τp := fun ⟨_, h'⟩ => by
    obtain ⟨πc, rfl, hπ, -⟩ := hnew h'
    exact ⟨πc, hπ, rfl⟩
  have hget : ∀ {πc}, PathOf DD τp πc → ∀ {c''}, c'.proj πc = some c'' →
      MGet DD Θ (Function.update M ⟨Lf, ρ⟩ (some c')) ⟨Lf, ρ.extend πc⟩ = c'' ∧
      MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c')) ⟨Lf, ρ.extend πc⟩ c'' := by
    intro πc hπ c'' hc''
    have hr := upd_mres_intro (M := M) (Lf := Lf) hR hτp hπ hc''
    refine ⟨?_, hr⟩
    have hex : ∃ x, MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c')) ⟨Lf, ρ.extend πc⟩ x := ⟨_, hr⟩
    unfold MGet; rw [dif_pos hex]
    obtain ⟨πc', he, -, hpc⟩ := hnew (Classical.choose_spec hex)
    have : πc' = πc := by
      have := congrArg Pos.path he; simp [Pos.extend] at this; exact this.symm
    subst this; rw [hc''] at hpc; exact (Option.some.inj hpc).symm
  have hfun : ∀ {q : Pos} {c₁ c₂ : Cursor},
      MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c')) ⟨Lf, q⟩ c₁ →
      MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c')) ⟨Lf, q⟩ c₂ → c₁ = c₂ := by
    intro q c₁ c₂ h₁ h₂
    obtain ⟨π₁, e₁, -, p₁⟩ := hnew h₁
    obtain ⟨π₂, e₂, -, p₂⟩ := hnew h₂
    have : π₁ = π₂ := by
      have := congrArg Pos.path (e₁.symm.trans e₂); simp [Pos.extend] at this; exact this
    subst this; rw [p₁] at p₂; exact Option.some.inj p₂
  have hgetρ : MGet DD Θ (Function.update M ⟨Lf, ρ⟩ (some c')) ⟨Lf, ρ⟩ = c' := by
    simpa [Pos.extend_nil] using (hget (.nil _) (Cursor.proj_nil c')).1
  have hix : ∀ {πc c''}, c'.proj πc = some c'' → c''.idx = c'.ix πc := fun h' => by
    simp [Cursor.ix, Cursor.rootAt, h']
  -- the family's positions are above the store's marks
  have hfb : ∀ πc, PathOf DD τp πc → ∀ i ∈ S.domAt (ρ.extend πc), i < c'.ix πc := by
    intro πc hπ i hi'
    have := (Store.maxIdx_spec S (ρ.extend πc)).1 i hi'
    have := hff πc hπ; omega
  -- `c(ε) < c'(ε)` (lem:vwf-forward)
  have hcc' : c.idx < c'.idx := by
    obtain ⟨n, n', h0, h0', -, hlt'⟩ := lem_vwf_forward Dv [] (.nil _)
    rw [Cursor.rootAt_nil] at h0 h0'
    cases h0; cases h0'
    exact hlt' rfl
  -- the members of `N''`
  have hFam : ∀ l, l ∈ outFam DD ⟨Lf, ρ⟩ τp ↔ ∃ π, PathOf DD τp π ∧ l = ⟨Lf, ρ.extend π⟩ := by
    intro l; rw [mem_outFam]
    constructor
    · rintro ⟨ha, π, hπ, hp⟩; exact ⟨π, hπ, by obtain ⟨a, q⟩ := l; simp only at ha hp; subst ha hp; rfl⟩
    · rintro ⟨π, hπ, rfl⟩; exact ⟨rfl, π, hπ, rfl⟩
  have hN_of : ∀ l, l.atom ≠ Lf → l ∈ N ∪ outFam DD ⟨Lf, ρ⟩ τp → l ∈ N :=
    fun l ha hl => hl.elim id (fun h' => absurd (mem_outFam.1 h').1 ha)
  have hoff : ∀ l : Loc, l.pos ∉ outPos DD ⟨Lf, ρ⟩ τp → (l ∈ N ∪ outFam DD ⟨Lf, ρ⟩ τp ↔ l ∈ N) := by
    intro l hq
    constructor
    · rintro (hl | hl)
      · exact hl
      · exact absurd (mem_outFam.1 hl).2 hq
    · exact Or.inl
  -- strictly beneath `R.π` only `L_f`'s member stands
  have hsole : ∀ πc, PathOf DD τp πc → πc ≠ [] → ∀ Lx,
      (⟨Lx, ρ.extend πc⟩ : Loc) ∈ N ∪ outFam DD ⟨Lf, ρ⟩ τp → Lx = Lf := by
    rintro πc hπ hne Lx (hl | hl)
    · exact absurd rfl (hbelow πc hπ hne _ hl)
    · exact (mem_outFam.1 hl).1
  have hatρ : ∀ Lx, (⟨Lx, ρ⟩ : Loc) ∈ N ∪ outFam DD ⟨Lf, ρ⟩ τp → Lx = Lf ∨ (⟨Lx, ρ⟩ : Loc) ∈ N := by
    rintro Lx (hl | hl)
    · exact Or.inr hl
    · exact Or.inl (mem_outFam.1 hl).1
  have hfamπ : ∀ πc, PathOf DD τp πc → (⟨Lf, ρ.extend πc⟩ : Loc) ∈ N ∪ outFam DD ⟨Lf, ρ⟩ τp :=
    fun πc hπ => Or.inr ((hFam _).2 ⟨πc, hπ, rfl⟩)
  -- the input's bounds at the entry `L'^{R.π}`: members of `N` at or below `c`, frontier `c'`
  have hentry : ∀ Lx, (⟨Lx, ρ⟩ : Loc) ∈ N → MDef DD Θ M ⟨Lx, ρ⟩ → (MGet DD Θ M ⟨Lx, ρ⟩).idx ≤ c.idx := by
    intro Lx hx hd
    have := hmax ρ _ hA Lx hx hd
    rwa [MGet_eq hM hc] at this
  have hfront₀ : front DD Θ S M N ⟨L', ρ⟩ = c' := front_of_vwf hwf hWO hM hN hc ⟨τR, hR, hτp⟩ Dv
  have hend₀ : endOf DD Θ S M ⟨L', ρ⟩ = c' := endOf_of_vwf hwf hWO hM hc ⟨τR, hR, hτp⟩ Dv
  have hmf₀ : ∀ Lx, ((⟨Lx, ρ⟩ : Loc) ∈ N ∨ (⟨Lx, ρ⟩ : Loc) ∈ U) → MDef DD Θ M ⟨Lx, ρ⟩ →
      ∀ π', PathOf DD τp π' → ∀ c'', MFront DD Θ S M N U ⟨Lx, ρ⟩ c'' → c''.ix π' ≤ c'.ix π' := by
    intro Lx hx hd π' hπ' c'' hc''
    have := hmf ρ _ hA Lx hx hd τp π' ⟨τR, hR, hτp⟩ hπ' c'' hc''
    rwa [hfront₀] at this
  have hobs := fun (q : Pos) (E : Loc) => (obs_apA (DD := DD) (lout := ⟨Lf, ρ⟩) hR hτp hF q (.loc E))
  refine ⟨?complete, ?constraints, ?allocation, ?nursery, ?walk, ?cover, ?disjoint, ?chains, ?entryMax,
    ?nodeOrder, ?cursorCut, ?straddler, ?memberFront, ?nurseryCross⟩
  case complete =>
    intro l hl
    obtain ⟨hd, τ', c₁, c₂, hp, hr, hv⟩ := hcomplete l hl
    exact ⟨(mdef_agree hMM (ne (nS l hl))).2 hd, τ', c₁, c₂, hp,
      by rw [mres_agree hMM (ne (nS l hl))]; exact hr, hv⟩
  case constraints =>
    intro l le hl
    by_cases hk : l = ⟨Lf, ρ⟩
    · subst hk
      rw [Function.update_self, Option.some.injEq] at hl
      subst hl
      have hr0 : MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c')) ⟨Lf, ρ⟩ c' := by
        simpa [Pos.extend] using upd_mres_intro (M := M) (Lf := Lf) (d := c') hR hτp (.nil _) (Cursor.proj_nil _)
      have hcL' : MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c')) ⟨L', ρ⟩ c := by
        rw [mres_agree hMM (ne hL')]; exact hc
      refine ⟨⟨_, hr0⟩, fun l' hp => ?_, fun R' τ' he => (by cases he), fun l' K' he => (by cases he),
        fun t he => ⟨?_, fun c₁ c₂ h₁ h₂ => ?_⟩, fun l' K' j t he => (by cases he)⟩
      · simp only [LocExpr.pred, Option.some.injEq] at hp; subst hp; exact ⟨_, hcL'⟩
      · simp only [LocExpr.after.injEq] at he; subst he; rfl
      · simp only [LocExpr.after.injEq] at he; subst he
        rw [mres_agree hMM (ne hL')] at h₂
        rw [hfun h₁ hr0, MRes.functional hM h₂ hc]
        exact ⟨Dv⟩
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
    · have hne : R' ≠ ρ.region := by rintro rfl; simp [apA, AEnv.set] at hR'
      simp only [apA, AEnv.set, Function.update_of_ne hne] at hR'
      by_cases hL : Lx = Lf
      · subst hL
        obtain ⟨π₀, -, hp⟩ := hnewD hd
        exact hne (congrArg Pos.region hp)
      · exact halloc.1 R' hR' Lx π hπ ((mdef_agree hMM (ne hL)).1 hd)
    · rcases (hobs q E).1 hE with ⟨⟨πc, hπ, rfl⟩, he⟩ | ⟨hq', hE'⟩
      · obtain rfl := Obs.loc.inj he
        obtain ⟨c'', hc''⟩ := hproj πc hπ
        obtain ⟨-, hr⟩ := hget hπ hc''
        refine ⟨⟨c'', hr⟩, fun hn => absurd (hfamπ πc hπ) hn, fun _ c₂ hc₂ => ?_⟩
        rw [hfun hc₂ hr, hix hc'']
        exact hff πc hπ
      · obtain ⟨hd, ha, hb⟩ := halloc.2 q (AObs.loc_mem_positions hE') E hE'
        have hEa := nA q E hE'
        have e := mres_agree (DD := DD) (Θ := Θ) hMM (ne hEa)
        have hoffE : E.pos ∉ outPos DD ⟨Lf, ρ⟩ τp := by rw [AObs.loc_pos hE']; exact hq'
        exact ⟨(mdef_agree hMM (ne hEa)).2 hd,
          fun hn c τ' hc' hp => ha (fun h' => hn ((hoff E hoffE).2 h')) c τ' (by rwa [e] at hc') hp,
          fun hn c hc' => hb ((hoff E hoffE).1 hn) c (by rwa [e] at hc')⟩
  case nursery =>
    intro l hl
    by_cases ha : l.atom = Lf
    · obtain ⟨la, lq⟩ := l
      simp only at ha; subst ha
      have hq : lq ∈ outPos DD ⟨la, ρ⟩ τp := by
        rcases hl with h' | h'
        · exact absurd rfl (nN _ h')
        · exact (mem_outFam.1 h').2
      obtain ⟨πc, hπ, rfl⟩ := hq
      obtain ⟨c'', hc''⟩ := hproj πc hπ
      obtain ⟨-, hr⟩ := hget hπ hc''
      refine ⟨c'', hr, fun hin => ?_⟩
      have := hfb πc hπ _ hin
      rw [← hix hc''] at this; omega
    · obtain ⟨c₁, hc₁, hi'⟩ := hnur l (hN_of l ha hl)
      exact ⟨c₁, by rw [mres_agree hMM (ne ha)]; exact hc₁, hi'⟩
  case walk =>
    intro l hl
    obtain ⟨c₁, hc₁, rest⟩ := hwalk l hl
    exact ⟨c₁, by rw [mres_agree hMM (ne (nU l hl))]; exact hc₁, rest⟩
  case cover =>
    intro q hq i hi'
    obtain ⟨Lx, hd⟩ := hq
    have hqM : q ∈ AllocPos DD Θ M := by
      by_cases hL : Lx = Lf
      · subst hL
        obtain ⟨πc, hπ, rfl⟩ := hnewD hd
        obtain ⟨τ₁, hτ₁⟩ := hπ.typeAt
        obtain ⟨c₁, hc₁, -⟩ := hcur₀.proj hτ₁
        exact ⟨L', _, hc.extend hR hτp hπ hc₁⟩
      · exact ⟨Lx, (mdef_agree hMM (ne hL)).1 hd⟩
    obtain ⟨lu, hlu, π', τ', hp, hπ, hρe, h₁, h₂⟩ := hcover q hqM i hi'
    exact ⟨lu, hlu, π', τ', hp, hπ, hρe, by rw [mget_agree hMM (ne (nU lu hlu))]; exact h₁,
      by rw [endOf_agree hMM (ne (nU lu hlu))]; exact h₂⟩
  case disjoint =>
    intro l₁ h₁ l₂ h₂ hne'
    rw [memberReads_agree hMM (ne (nU l₁ h₁)), memberReads_agree hMM (ne (nU l₂ h₂))]
    exact hdisj l₁ h₁ l₂ h₂ hne'
  case chains =>
    have hrel : (fun l' l => ∃ K₁ k t,
        Function.update C ⟨Lf, ρ⟩ (some (.after ⟨τp, ⟨L', ρ⟩⟩)) l' = some (.advField l K₁ k t)) =
        (fun l' l => ∃ K₁ k t, C l' = some (.advField l K₁ k t)) := by
      funext l' l
      by_cases hk : l' = ⟨Lf, ρ⟩
      · subst hk; simp [hCρ]
      · simp [Function.update_of_ne hk]
    -- no `C` chain of two or more entries passes through `L_f`
    have hchainLf : ∀ (q : Pos) (ls : List Atom),
        PosChain (fun l' l => ∃ K k t, C l' = some (.advField l K k t)) q ls → Lf ∈ ls → ls = [Lf] := by
      intro q ls ⟨hne, hlk⟩ hm
      obtain ⟨i, hi, hiL⟩ := List.getElem_of_mem hm
      have hlen : ls.length = 1 := by
        by_contra hlen
        by_cases hi1 : i + 1 < ls.length
        · obtain ⟨K', k, t, hk⟩ := hlk i hi1
          exact nCp _ _ _ hk rfl (by rw [hiL])
        · have hi0 : 0 < i := by
            rcases Nat.eq_zero_or_pos i with rfl | h'
            · have : 1 ≤ ls.length := by omega
              omega
            · exact h'
          obtain ⟨K', k, t, hk⟩ := hlk (i - 1) (by omega)
          have : i - 1 + 1 = i := by omega
          simp only [this] at hk
          exact nCk _ _ hk (by simp [hiL])
      match ls, hlen with
      | [a], _ => simp_all
    refine ⟨fun Lx Ly q hx hy hdx hdy => ?_, fun lx hlx l₁ l₂ le₁ le₂ h₁ h₂ hp₁ hp₂ => ?_,
      fun q E hE hEN hsrc => ?_⟩
    · rw [hrel]
      by_cases hq : q ∈ outPos DD ⟨Lf, ρ⟩ τp
      · obtain ⟨πc, hπ, rfl⟩ := hq
        by_cases hne : πc = []
        · subst hne
          simp only [Pos.extend_nil] at hx hy hdx hdy ⊢
          have hends : ∀ ls : List Atom, PosChain (fun l' l => ∃ K k t, C l' = some (.advField l K k t)) ρ ls →
              ({ls.head?, ls.getLast?} : Set (Option Atom)) = {some Lx, some Ly} → (Lx = Lf ∨ Ly = Lf) →
              Lx = Ly := by
            intro ls hc hends hL
            have hm : ∀ a, (a = Lx ∨ a = Ly) → a ∈ ls := by
              rintro a ha
              have : some a ∈ ({ls.head?, ls.getLast?} : Set (Option Atom)) := by
                rw [hends]; rcases ha with rfl | rfl <;> simp
              rcases this with h' | h'
              · exact List.mem_of_mem_head? h'.symm
              · exact List.mem_of_getLast? (Set.mem_singleton_iff.1 h').symm
            have hls : ls = [Lf] := hchainLf ρ ls hc (hm Lf (hL.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)))
            have hx' := hm Lx (Or.inl rfl); have hy' := hm Ly (Or.inr rfl)
            rw [hls] at hx' hy'; simp at hx' hy'; rw [hx', hy']
          by_cases hx' : Lx = Lf <;> by_cases hy' : Ly = Lf
          · rw [hx', hy']
            exact ⟨fun _ => ⟨[Lf], ⟨by simp, fun i hi => by simp at hi⟩, by simp⟩, fun _ => rfl⟩
          · subst hx'
            have hyN := (hatρ Ly hy).resolve_left hy'
            have hle := hentry Ly hyN ((mdef_agree hMM (ne hy')).1 hdy)
            rw [hgetρ, mget_agree hMM (ne hy')]
            exact ⟨fun h' => by omega, fun ⟨ls, hc, he⟩ => absurd (hends ls hc he (Or.inl rfl)) (Ne.symm hy')⟩
          · subst hy'
            have hxN := (hatρ Lx hx).resolve_left hx'
            have hle := hentry Lx hxN ((mdef_agree hMM (ne hx')).1 hdx)
            rw [hgetρ, mget_agree hMM (ne hx')]
            exact ⟨fun h' => by omega, fun ⟨ls, hc, he⟩ => absurd (hends ls hc he (Or.inr rfl)) hx'⟩
          · rw [mget_agree hMM (ne hx'), mget_agree hMM (ne hy')]
            exact hch₁ Lx Ly ρ ((hatρ Lx hx).resolve_left hx') ((hatρ Ly hy).resolve_left hy')
              ((mdef_agree hMM (ne hx')).1 hdx) ((mdef_agree hMM (ne hy')).1 hdy)
        · rw [hsole πc hπ hne Lx hx, hsole πc hπ hne Ly hy]
          exact ⟨fun _ => ⟨[Lf], ⟨by simp, fun i hi => by simp at hi⟩, by simp⟩, fun _ => rfl⟩
      · have hxN := (hoff ⟨Lx, q⟩ hq).1 hx
        have hyN := (hoff ⟨Ly, q⟩ hq).1 hy
        rw [mget_agree hMM (ne (nN _ hxN)), mget_agree hMM (ne (nN _ hyN))]
        exact hch₁ Lx Ly q hxN hyN ((mdef_agree hMM (ne (nN _ hxN))).1 hdx)
          ((mdef_agree hMM (ne (nN _ hyN))).1 hdy)
    · -- the added entry's argument `L'^{R.π}` is not in `N''`, so the second
      -- conjunct is not reached at it
      have hL'N : (⟨L', ρ⟩ : Loc) ∉ N ∪ outFam DD ⟨Lf, ρ⟩ τp := by
        rintro (h' | h')
        · exact hN h'
        · exact hL' (mem_outFam.1 h').1
      by_cases hk₁ : l₁ = ⟨Lf, ρ⟩ <;> by_cases hk₂ : l₂ = ⟨Lf, ρ⟩
      · rw [hk₁, hk₂]
      · subst hk₁
        rw [Function.update_self, Option.some.injEq] at h₁; subst h₁
        simp only [LocExpr.pred, Option.some.injEq] at hp₁; subst hp₁
        exact absurd hlx hL'N
      · subst hk₂
        rw [Function.update_self, Option.some.injEq] at h₂; subst h₂
        simp only [LocExpr.pred, Option.some.injEq] at hp₂; subst hp₂
        exact absurd hlx hL'N
      · have h₁' := hCold _ _ h₁ hk₁
        exact hch₂ lx (hN_of lx (nCp _ _ _ h₁' hp₁) hlx) l₁ l₂ le₁ le₂ h₁' (hCold _ _ h₂ hk₂) hp₁ hp₂
    · obtain ⟨l₁, le, hl₁, hp⟩ := hsrc
      rcases (hobs q E).1 hE with ⟨⟨πc, hπ, rfl⟩, he⟩ | ⟨hq', hE'⟩
      · obtain rfl := Obs.loc.inj he
        by_cases hk : l₁ = ⟨Lf, ρ⟩
        · subst hk
          rw [Function.update_self, Option.some.injEq] at hl₁; subst hl₁
          simp only [LocExpr.pred, Option.some.injEq, Loc.mk.injEq] at hp
          exact hL' hp.1
        · exact nCp _ _ _ (hCold _ _ hl₁ hk) hp rfl
      · have hoffE : E.pos ∉ outPos DD ⟨Lf, ρ⟩ τp := by rw [AObs.loc_pos hE']; exact hq'
        by_cases hk : l₁ = ⟨Lf, ρ⟩
        · subst hk
          rw [Function.update_self, Option.some.injEq] at hl₁; subst hl₁
          simp only [LocExpr.pred, Option.some.injEq] at hp
          exact hoffE (by rw [← hp]; exact ⟨[], .nil _, by simp [Pos.extend]⟩)
        · exact hch₃ q E hE' ((hoff E hoffE).1 hEN) ⟨l₁, le, hCold _ _ hl₁ hk, hp⟩
  case entryMax =>
    intro q E hE Lx hx hd
    rcases (hobs q E).1 hE with ⟨⟨πc, hπ, rfl⟩, he⟩ | ⟨hq', hE'⟩
    · obtain rfl := Obs.loc.inj he
      by_cases hne : πc = []
      · subst hne
        simp only [Pos.extend_nil] at hx hd ⊢
        rcases hatρ Lx hx with rfl | hxN
        · exact le_refl _
        · have hL : Lx ≠ Lf := nN _ hxN
          rw [hgetρ, mget_agree hMM (ne hL)]
          have := hentry Lx hxN ((mdef_agree hMM (ne hL)).1 hd); omega
      · obtain rfl := hsole πc hπ hne Lx hx
        exact le_refl _
    · have hxN := (hoff ⟨Lx, q⟩ hq').1 hx
      rw [mget_agree hMM (ne (nN _ hxN)), mget_agree hMM (ne (nA q E hE'))]
      exact hmax q E hE' Lx hxN ((mdef_agree hMM (ne (nN _ hxN))).1 hd)
  case nodeOrder =>
    intro lu hlu
    rw [mget_agree hMM (ne (nU lu hlu))]
    exact hnode lu hlu
  case cursorCut =>
    intro lx hlx hd τ' π₁ π₂ hp h₁ h₂ hpre c₀ hc₀ i₁ hi₁ hlt i₂ hi₂ hge n₁ n₂ hs₁ hs₂
    by_cases hL : lx.atom = Lf
    · obtain ⟨la, lq⟩ := lx
      simp only at hL; subst hL
      obtain ⟨πc, hπ, rfl⟩ := hnewD hd
      obtain ⟨c₁, hc₁⟩ := hproj πc hπ
      obtain ⟨hg, -⟩ := hget hπ hc₁
      have hc₀e : c₀ = c₁ := by
        rcases hc₀ with ⟨-, rfl⟩ | ⟨hu, -⟩
        · exact hg
        · exact absurd rfl (nU _ hu)
      subst hc₀e
      have hT := PosTy.typeAt_below' hR hτp hp
      by_cases hne : πc = []
      · -- the input's instance at `L'^{R.π} ∈ U`, whose member-boundary cursor is `end(L') = c'`
        subst hne
        rw [Cursor.proj_nil, Option.some.injEq] at hc₁; subst hc₁
        simp only [Pos.extend_nil] at hi₁ hi₂ hT hs₁ hs₂ hp
        exact hcut ⟨L', ρ⟩ (Or.inr hUL) ⟨c, hc⟩ τ' π₁ π₂ hp h₁ h₂ hpre c'
          (Or.inr ⟨hUL, hend₀.symm⟩) i₁ hi₁ hlt i₂ hi₂ hge n₁ n₂ hs₁ hs₂
      · -- the upper side is empty
        exfalso
        have hP : PathOf DD τp (πc ++ π₂) := PathOf.append hT h₂
        rw [StoreTags.extend_extend] at hi₂
        have hb := hfb (πc ++ π₂) hP i₂ hi₂
        have hix' : c₀.ix π₂ = c'.ix (πc ++ π₂) := by
          simp [Cursor.ix, Cursor.rootAt, Cursor.proj_append, hc₁]
        omega
    · have hlxN : lx ∈ N ∨ lx ∈ U := hlx.imp (hN_of lx hL) id
      have hc'' : MFront DD Θ S M N U lx c₀ := by
        refine (mfront_agree hMM (ne hL) c₀).1 ?_
        rcases hc₀ with ⟨hn, e⟩ | ⟨hu, e⟩
        · exact Or.inl ⟨hN_of lx hL hn, e⟩
        · exact Or.inr ⟨hu, e⟩
      exact hcut lx hlxN ((mdef_agree hMM (ne hL)).1 hd) τ' π₁ π₂ hp h₁ h₂ hpre c₀ hc'' i₁ hi₁ hlt i₂ hi₂
        hge n₁ n₂ hs₁ hs₂
  case straddler =>
    intro q E hE Lx hx hsp
    rcases (hobs q E).1 hE with ⟨⟨πc, hπ, rfl⟩, he⟩ | ⟨hq', hE'⟩
    · obtain rfl := Obs.loc.inj he
      have hnf : ∀ πc', ¬ InFieldLinks (Function.update C ⟨Lf, ρ⟩ (some (.after ⟨τp, ⟨L', ρ⟩⟩)))
          ⟨Lf, ρ.extend πc'⟩ := by
        rintro πc' ⟨le, hle, hadv⟩
        by_cases hk : (⟨Lf, ρ.extend πc'⟩ : Loc) = ⟨Lf, ρ⟩
        · rw [hk, Function.update_self, Option.some.injEq] at hle; subst hle; exact hadv
        · rw [Function.update_of_ne hk] at hle; exact nCk _ _ hle rfl
      by_cases hne : πc = []
      · subst hne
        obtain ⟨π', τ', hne', hpt, hpo, hm⟩ := hsp
        simp only [Pos.extend_nil] at hpt hm ⊢
        have hτ' : τ' = τp := PosTy.functional hpt ⟨τR, hR, hτp⟩
        subst τ'
        obtain rfl := hsole π' hpo hne' Lx hm
        simpa [Pos.extend_nil] using StoreTags.chainRoot_self
          (C := Function.update C ⟨Lx, ρ⟩ (some (.after ⟨τp, ⟨L', ρ⟩⟩))) (hnf [])
      · obtain rfl := hsole πc hπ hne Lx hx
        exact StoreTags.chainRoot_self (hnf πc)
    · have hxN := (hoff ⟨Lx, q⟩ hq').1 hx
      have hL : Lx ≠ Lf := nN _ hxN
      obtain ⟨π', τ', hne', hpt, hpo, hm⟩ := hsp
      obtain ⟨hpos, hfl, k, ls, h0, hk, hch⟩ :=
        hstr q E hE' Lx hxN ⟨π', τ', hne', hpt, hpo, hN_of _ hL hm⟩
      have hkey : (⟨Lx, q⟩ : Loc) ≠ ⟨Lf, ρ⟩ := fun e => hL (congrArg Loc.atom e)
      refine ⟨hpos, fun ⟨le, hle, hadv⟩ => hfl ⟨le, hCold _ _ hle hkey, hadv⟩, k, ls, h0, hk,
        fun i h1 h2 => ?_⟩
      obtain ⟨K', ki, t, hC'⟩ := hch i h1 h2
      exact ⟨K', ki, t, hCC _ _ hC'⟩
  case memberFront =>
    intro q E hE Lx hx hd τ' π' hp hπ' c₀ hc₀
    rcases (hobs q E).1 hE with ⟨⟨πc, hπ, rfl⟩, he⟩ | ⟨hq', hE'⟩
    · obtain rfl := Obs.loc.inj he
      obtain ⟨cE, hcE⟩ := hproj πc hπ
      obtain ⟨hgE, hrE⟩ := hget hπ hcE
      rw [front_of_mem (hfamπ πc hπ) hrE (fun c'' h'' => hfun h'' hrE)]
      have hT := PosTy.typeAt_below' hR hτp hp
      by_cases hL : Lx = Lf
      · subst hL
        rcases hc₀ with ⟨-, rfl⟩ | ⟨hu, -⟩
        · rw [hgE]
        · exact absurd rfl (nU _ hu)
      · by_cases hne : πc = []
        · -- the frontier at `R.π` is `c'` before and after
          subst hne
          rw [Cursor.proj_nil, Option.some.injEq] at hcE; subst hcE
          simp only [Pos.extend_nil] at hx hd hT hc₀
          have hτ'' := TypeAt.functional hT (.nil _); subst τ'
          have hx' : (⟨Lx, ρ⟩ : Loc) ∈ N ∨ (⟨Lx, ρ⟩ : Loc) ∈ U := hx.imp (hN_of _ hL) id
          have hc'' : MFront DD Θ S M N U ⟨Lx, ρ⟩ c₀ := by
            refine (mfront_agree hMM (ne hL) c₀).1 ?_
            rcases hc₀ with ⟨hn, e⟩ | ⟨hu, e⟩
            · exact Or.inl ⟨hN_of _ hL hn, e⟩
            · exact Or.inr ⟨hu, e⟩
          exact hmf₀ Lx hx' ((mdef_agree hMM (ne hL)).1 hd) π' hπ' c₀ hc''
        · have hU' : (⟨Lx, ρ.extend πc⟩ : Loc) ∈ U := by
            rcases hx with hx | hx
            · exact absurd (hsole πc hπ hne Lx hx) hL
            · exact hx
          rcases hc₀ with ⟨hn, -⟩ | ⟨-, rfl⟩
          · exact absurd (hsole πc hπ hne Lx hn) hL
          · rw [endOf_agree hMM (ne hL)]
            have := hacb Lx πc hπ hne hU' τ' hT π' hπ'
            have hix' : cE.ix π' = c'.ix (πc ++ π') := by
              simp [Cursor.ix, Cursor.rootAt, Cursor.proj_append, hcE]
            rw [hix']; exact this
    · have hEa := nA q E hE'
      have hoffE : E.pos ∉ outPos DD ⟨Lf, ρ⟩ τp := by rw [AObs.loc_pos hE']; exact hq'
      have hL : Lx ≠ Lf := by
        rintro rfl
        rcases hx with hx | hx
        · exact nN _ ((hoff _ hq').1 hx) rfl
        · exact nU _ hx rfl
      have hx' : (⟨Lx, q⟩ : Loc) ∈ N ∨ (⟨Lx, q⟩ : Loc) ∈ U := hx.imp (hoff _ hq').1 id
      have hc'' : MFront DD Θ S M N U ⟨Lx, q⟩ c₀ := by
        refine (mfront_agree hMM (ne hL) c₀).1 ?_
        rcases hc₀ with ⟨hn, e⟩ | ⟨hu, e⟩
        · exact Or.inl ⟨(hoff _ hq').1 hn, e⟩
        · exact Or.inr ⟨hu, e⟩
      rw [front_agree hMM (ne hEa), front_N_congr (hoff E hoffE)]
      exact hmf q E hE' Lx hx' ((mdef_agree hMM (ne hL)).1 hd) τ' π' hp hπ' c₀ hc''
  case nurseryCross =>
    intro Lx Ly q hx hy hdx hdy τ' π₁ π₂ hp h₁ h₂ hpre hlt
    by_cases hq : q ∈ outPos DD ⟨Lf, ρ⟩ τp
    · obtain ⟨πc, hπ, rfl⟩ := hq
      by_cases hne : πc = []
      · subst hne
        simp only [Pos.extend_nil] at hx hy hdx hdy hp hlt ⊢
        have hτ' : τ' = τp := PosTy.functional hp ⟨τR, hR, hτp⟩
        subst τ'
        have hbd : ∀ Lz, (⟨Lz, ρ⟩ : Loc) ∈ N → MDef DD Θ M ⟨Lz, ρ⟩ →
            ∀ π', PathOf DD τp π' → (MGet DD Θ M ⟨Lz, ρ⟩).ix π' ≤ c'.ix π' :=
          fun Lz hz hdz π' hπ' => hmf₀ Lz (Or.inl hz) hdz π' hπ' _ (Or.inl ⟨hz, rfl⟩)
        by_cases hx' : Lx = Lf <;> by_cases hy' : Ly = Lf
        · subst hx' hy'; exact absurd hlt (lt_irrefl _)
        · subst hx'
          have hyN := (hatρ Ly hy).resolve_left hy'
          rw [hgetρ, mget_agree hMM (ne hy')] at hlt
          exact absurd (hbd Ly hyN ((mdef_agree hMM (ne hy')).1 hdy) π₁ h₁) (not_le.2 hlt)
        · subst hy'
          have hxN := (hatρ Lx hx).resolve_left hx'
          rw [hgetρ, mget_agree hMM (ne hx')]
          exact hbd Lx hxN ((mdef_agree hMM (ne hx')).1 hdx) π₂ h₂
        · rw [mget_agree hMM (ne hx'), mget_agree hMM (ne hy')] at hlt ⊢
          exact hcross Lx Ly ρ ((hatρ Lx hx).resolve_left hx') ((hatρ Ly hy).resolve_left hy')
            ((mdef_agree hMM (ne hx')).1 hdx) ((mdef_agree hMM (ne hy')).1 hdy) τp π₁ π₂ hp h₁ h₂ hpre hlt
      · obtain rfl := hsole πc hπ hne Lx hx
        obtain rfl := hsole πc hπ hne Ly hy
        exact absurd hlt (lt_irrefl _)
    · have hxN := (hoff ⟨Lx, q⟩ hq).1 hx
      have hyN := (hoff ⟨Ly, q⟩ hq).1 hy
      rw [mget_agree hMM (ne (nN _ hxN)), mget_agree hMM (ne (nN _ hyN))] at hlt ⊢
      exact hcross Lx Ly q hxN hyN ((mdef_agree hMM (ne (nN _ hxN))).1 hdx)
        ((mdef_agree hMM (ne (nN _ hyN))).1 hdy) τ' π₁ π₂ hp h₁ h₂ hpre hlt

end SoCal

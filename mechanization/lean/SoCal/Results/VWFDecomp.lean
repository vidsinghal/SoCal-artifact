/-
lem:vwf-decomp (Traversal decomposition at a path). CORRESPONDENCE.md's step
map: by induction on the traversal, carrying the factored replacements and the
self-recursive chain as invariants.
-/
import SoCal.Results.DeepExtent
import SoCal.Results.MaxStamp

namespace SoCal

variable {DD : Decls}

theorem Cursor.ix_of_proj {c₁ c₂ : Cursor} {π : Path} (h : c₁.proj π = c₂.proj π) : c₁.ix π = c₂.ix π := by
  simp [Cursor.ix, Cursor.rootAt, h]

theorem Cursor.proj_cons_sub {c : Cursor} {κ : Key} {π : Path} : c.proj (κ :: π) = (c.sub κ).bind (·.proj π) := by
  cases c; rfl

/-- The two alternatives at one path. -/
def VWF.DecAt {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor} (D : VWF DD S ρ c τ c') (π : Path) :
    Prop :=
  c'.proj π = c.proj π ∨
    ∃ N : VNode DD S, VWF.UseAt ⟨_, _, _, _, D⟩ N π ∧ N.1 = ρ.extend π ∧ TypeAt DD τ π N.2.2.1 ∧
      c.proj π = some N.2.1 ∧ c.ix π < c'.ix π

theorem vwf_decomp_core {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor} (D : VWF DD S ρ c τ c') :
    ∀ π, PathOf DD τ π → D.DecAt π := by
  induction D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self ihfac ihself =>
  set Dd := VWF.data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self with hDd
  let f' : ℕ → Cursor := fun k => if h : k < p + 1 then f ⟨k, h⟩ else f (Fin.last p)
  have hf'c : ∀ (k : Fin p), f' k.1 = f k.castSucc := fun k => by
    simp only [f', dif_pos (show k.1 < p + 1 by omega)]; rfl
  have hf's : ∀ (k : Fin p), f' (k.1 + 1) = f k.succ := fun k => by
    simp only [f', dif_pos (show k.1 + 1 < p + 1 by omega)]; rfl
  have hf'0 : f' 0 = f 0 := by simp only [f', dif_pos (show 0 < p + 1 by omega)]; rfl
  have hf'p : f' p = f (Fin.last p) := by simp only [f', dif_pos (show p < p + 1 by omega)]; rfl
  intro π hπ
  cases π with
  | nil =>
    right
    obtain ⟨n, n', h, h', -, hlt⟩ := lem_vwf_forward Dd [] hπ
    refine ⟨⟨_, _, _, _, Dd⟩, .root _, (Pos.extend_nil ρ).symm, .nil _, rfl, ?_⟩
    simp only [Cursor.ix, h, h', Option.getD_some]
    exact hlt rfl
  | cons κ π'' =>
    obtain ⟨-, τj, -, -, hInFac, hty, hπ''⟩ : ∃ τ₀ τj κ₀ π₀, InFac DD τ κ ∧ TypeOfField DD κ.con κ.idx τj ∧
        PathOf DD τj π'' := by
      cases hπ with
      | cons _ τj _ _ hfac hty hπ' => exact ⟨τ, τj, κ, π'', hfac, hty, hπ'⟩
    -- the factored replacements
    have hdseq : ∀ n (hn : n ≤ m), (d ⟨n, by omega⟩).proj (κ :: π'') = (Cursor.mk i CF).proj (κ :: π'') ∨
        ∃ N : VNode DD S, VWF.UseAt ⟨_, _, _, _, Dd⟩ N (κ :: π'') ∧ N.1 = ρ.extend (κ :: π'') ∧
          TypeAt DD τ (κ :: π'') N.2.2.1 ∧ (Cursor.mk i CF).proj (κ :: π'') = some N.2.1 ∧
          (Cursor.mk i CF).ix (κ :: π'') < (d ⟨n, by omega⟩).ix (κ :: π'') := by
      intro n
      induction n with
      | zero => intro _; left; show (d 0).proj _ = _; rw [hd₀]
      | succ n ih =>
        intro hn
        have e : (⟨n + 1, by omega⟩ : Fin (m + 1)) = (⟨n, by omega⟩ : Fin m).succ := rfl
        rw [e, hd]
        by_cases hκ : κ = ⟨K, n + 1⟩
        · -- the replacement at `κ` itself: the induction hypothesis at the factored traversal
          subst hκ
          have hsub : (d (⟨n, by omega⟩ : Fin m).castSucc).sub ⟨K, n + 1⟩ = CF ⟨K, n + 1⟩ := by
            have hall : ∀ n' (hn' : n' ≤ n), (d ⟨n', by omega⟩).sub ⟨K, n + 1⟩ = CF ⟨K, n + 1⟩ := by
              intro n'
              induction n' with
              | zero => intro _; show (d 0).sub _ = _; rw [hd₀]; rfl
              | succ n' ih' =>
                intro hn'
                have e' : (⟨n' + 1, by omega⟩ : Fin (m + 1)) = (⟨n', by omega⟩ : Fin m).succ := rfl
                rw [e', hd, Cursor.sub_replace_ne _ _ (by simp; omega)]
                exact ih' (by omega)
            exact hall n le_rfl
          have hCF : CF ⟨K, n + 1⟩ = some (cj ⟨n, by omega⟩) := by
            have := hcj ⟨n, by omega⟩
            rw [Cursor.proj_cons_sub, hsub] at this
            cases h : CF ⟨K, n + 1⟩ with
            | none => rw [h] at this; cases this
            | some c₀ => rw [h] at this; simp only [Option.bind_some, Cursor.proj] at this; rw [this]
          have hcproj : (Cursor.mk i CF).proj (⟨K, n + 1⟩ :: π'') = (cj ⟨n, by omega⟩).proj π'' := by
            rw [Cursor.proj_cons_sub]; show (CF ⟨K, n + 1⟩).bind _ = _; rw [hCF]; rfl
          have hcix : (Cursor.mk i CF).ix (⟨K, n + 1⟩ :: π'') = (cj ⟨n, by omega⟩).ix π'' := by
            unfold Cursor.ix Cursor.rootAt; rw [hcproj]
          have hdproj : ((d (⟨n, by omega⟩ : Fin m).castSucc).replace ⟨K, n + 1⟩ (g ⟨n, by omega⟩)).proj
              (⟨K, n + 1⟩ :: π'') = (g ⟨n, by omega⟩).proj π'' := by
            rw [Cursor.proj_cons_sub, Cursor.sub_replace_self]; rfl
          have hdix : ((d (⟨n, by omega⟩ : Fin m).castSucc).replace ⟨K, n + 1⟩ (g ⟨n, by omega⟩)).ix
              (⟨K, n + 1⟩ :: π'') = (g ⟨n, by omega⟩).ix π'' := by
            unfold Cursor.ix Cursor.rootAt; rw [hdproj]
          -- the field's type is the path's next type
          have hτj : τs.getD n τ = τj := by
            obtain ⟨τ₀, τs₀, -, huniq, -, hj⟩ := hty
            obtain ⟨rfl, rfl⟩ := huniq _ _ hK
            simp only [Nat.add_sub_cancel] at hj
            rw [List.getD_eq_getElem?_getD, hj]; rfl
          have hπf : PathOf DD (τs.getD n τ) π'' := by rw [hτj]; exact hπ''
          rcases ihfac ⟨n, by omega⟩ π'' hπf with h | ⟨N, hU, hpos, hT, hstart, hlt⟩
          · left; rw [hdproj, h, hcproj]
          · right
            refine ⟨N, VWF.UseAt.fac N π'' ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self
                ⟨n, by omega⟩ hU, by rw [hpos, Pos.child_extend], ?_, by rw [hcproj]; exact hstart,
              by rw [hcix, hdix]; exact hlt⟩
            rw [hτj] at hT
            exact .cons _ _ _ _ _ hInFac hty hT
        · -- another key: the projection and its index are kept
          have hkeep : ((d (⟨n, by omega⟩ : Fin m).castSucc).replace ⟨K, n + 1⟩ (g ⟨n, by omega⟩)).proj
              (κ :: π'') = (d (⟨n, by omega⟩ : Fin m).castSucc).proj (κ :: π'') := by
            rw [Cursor.proj_cons_sub, Cursor.proj_cons_sub, Cursor.sub_replace_ne _ _ hκ]
          rcases ih (by omega) with h | ⟨N, hU, hpos, hT, hstart, hlt⟩
          · left; rw [hkeep]; exact h
          · right; refine ⟨N, hU, hpos, hT, hstart, ?_⟩
            rw [Cursor.ix_of_proj hkeep]; exact hlt
    -- the tag advance
    have hf0 : (f 0).proj (κ :: π'') = (d (Fin.last m)).proj (κ :: π'') := by
      rw [hf₀, Cursor.proj_cons_sub, Cursor.proj_cons_sub, Cursor.sub_tagNext]
    -- the self-recursive traversals
    have hfseq : ∀ k, k ≤ p → (f' k).proj (κ :: π'') = (Cursor.mk i CF).proj (κ :: π'') ∨
        ∃ N : VNode DD S, VWF.UseAt ⟨_, _, _, _, Dd⟩ N (κ :: π'') ∧ N.1 = ρ.extend (κ :: π'') ∧
          TypeAt DD τ (κ :: π'') N.2.2.1 ∧ (Cursor.mk i CF).proj (κ :: π'') = some N.2.1 ∧
          (Cursor.mk i CF).ix (κ :: π'') < (f' k).ix (κ :: π'') := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [hf'0]
        rcases hdseq m le_rfl with h | ⟨N, hU, hpos, hT, hstart, hlt⟩
        · left; rw [hf0]; exact h
        · right; refine ⟨N, hU, hpos, hT, hstart, ?_⟩
          rw [Cursor.ix_of_proj hf0]; exact hlt
      | succ k ih =>
        intro hk
        rw [hf's ⟨k, by omega⟩]
        rcases ih (by omega) with h | ⟨N, hU, hpos, hT, hstart, hlt⟩
        · rw [hf'c ⟨k, by omega⟩] at h
          rcases ihself ⟨k, by omega⟩ (κ :: π'') hπ with h' | ⟨N, hU, hpos, hT, hstart, hlt⟩
          · left; rw [h', h]
          · right
            refine ⟨N, VWF.UseAt.self N (κ :: π'') ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self
              ⟨k, by omega⟩ hU, hpos, hT, by rw [← h]; exact hstart, ?_⟩
            rw [← Cursor.ix_of_proj h]; exact hlt
        · right; refine ⟨N, hU, hpos, hT, hstart, lt_of_lt_of_le hlt ?_⟩
          rw [hf'c ⟨k, by omega⟩]
          exact (self ⟨k, by omega⟩).ix_forward hπ
    rcases hfseq p le_rfl with h | ⟨N, hU, hpos, hT, hstart, hlt⟩
    · left; rw [← hf'p]; exact h
    · right; exact ⟨N, hU, hpos, hT, hstart, by rw [← hf'p]; exact hlt⟩

/-- lem:vwf-decomp. For a traversal `D` of `S ⊢^ρ_val c : τ ⇝ c'` and
`π' ∈ paths(τ)`, exactly one of: the sub-cursors at `π'` agree,
`c'↓π' = c↓π'`; or `D` contains a use of VWF-Data at `ρ.π'`, of type
`typeAt(τ, π')`, whose own start cursor is `c↓π'` (its derivation is the
use's), and `c(π') < c'(π')`. (`⊢wfdecl` and write-once are not needed and are
dropped: a stronger statement.) -/
theorem lem_vwf_decomp {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor} (D : VWF DD S ρ c τ c')
    (π' : Path) (hπ : PathOf DD τ π') :
    Xor' (c'.proj π' = c.proj π')
      (∃ N : VNode DD S, VWF.UseAt ⟨_, _, _, _, D⟩ N π' ∧ N.1 = ρ.extend π' ∧ TypeAt DD τ π' N.2.2.1 ∧
        c.proj π' = some N.2.1 ∧ c.ix π' < c'.ix π') := by
  rcases vwf_decomp_core D π' hπ with h | h
  · refine Or.inl ⟨h, fun ⟨_, _, _, _, _, hlt⟩ => ?_⟩
    rw [Cursor.ix_of_proj h] at hlt; exact lt_irrefl _ hlt
  · refine Or.inr ⟨h, fun h' => ?_⟩
    obtain ⟨N, -, -, -, -, hlt⟩ := h
    rw [Cursor.ix_of_proj h'] at hlt; exact lt_irrefl _ hlt

end SoCal

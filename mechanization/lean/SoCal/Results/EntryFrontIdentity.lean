/-
lem:entry-front-identity (constructor result at nonroot paths), as stated.
-/
import SoCal.Results.StoreField
import SoCal.Results.ChainWalk
import SoCal.Results.PartA

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem Cursor.tagNext_proj_cons (c : Cursor) (κ : Key) (π : Path) :
    c.tagNext.proj (κ :: π) = c.proj (κ :: π) := by
  obtain ⟨i, s⟩ := c; rfl

/-- `front(l)` of a pending location is `M(l)`. -/
theorem front_eq_of_mem {S : Store} {M : MEnv} {N : LocSet} {l : Loc} (hM : MEnv.WF DD Θ M) (hl : l ∈ N)
    {c : Cursor} (hc : MRes DD Θ M l c) : front DD Θ S M N l = c := by
  have hex : ∃ c, MRes DD Θ M l c := ⟨c, hc⟩
  have hn : ¬ (l ∉ N ∧ ∃ τR τ c', Θ l.pos.region = some τR ∧ TypeAt DD τR l.pos.path τ ∧
      Nonempty (VWF DD S l.pos (Classical.choose hex) τ c')) := fun h => h.1 hl
  simp only [front, dif_pos hex, dif_neg hn]
  exact MRes.functional hM (Classical.choose_spec hex) hc

/-- `front(l)` of a location outside `N` with a traversal from `M(l)` at its
position's type is that traversal's end (lem:vwf-fun (1)). -/
theorem front_of_vwf (hwf : WfDecl DD) {S : Store} (hS : WriteOnce S) {M : MEnv} {N : LocSet} {l : Loc}
    (hM : MEnv.WF DD Θ M) (hl : l ∉ N) {c : Cursor} (hc : MRes DD Θ M l c) {τ : Ty}
    (hτ : PosTy DD Θ l.pos τ) {g : Cursor} (D : VWF DD S l.pos c τ g) : front DD Θ S M N l = g := by
  have hex : ∃ c, MRes DD Θ M l c := ⟨c, hc⟩
  have hc₀ := MRes.functional hM (Classical.choose_spec hex) hc
  obtain ⟨τR, hR, hτ'⟩ := hτ
  have h : l ∉ N ∧ ∃ τR τ c', Θ l.pos.region = some τR ∧ TypeAt DD τR l.pos.path τ ∧
      Nonempty (VWF DD S l.pos (Classical.choose hex) τ c') := ⟨hl, τR, τ, g, hR, hτ', ⟨hc₀ ▸ D⟩⟩
  simp only [front, dif_pos hex, dif_pos h]
  obtain ⟨hR₀, hτ₀, ⟨D₀⟩⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h.2))
  have eR : Classical.choose h.2 = τR := Option.some.inj (hR₀.symm.trans hR)
  have hτ'' : TypeAt DD (Classical.choose h.2) l.pos.path τ := eR ▸ hτ'
  have eτ : Classical.choose (Classical.choose_spec h.2) = τ := hτ₀.functional hτ''
  have D' : VWF DD S l.pos (Classical.choose hex) (Classical.choose (Classical.choose_spec h.2)) g := by
    rw [eτ, hc₀]; exact D
  exact (lem_vwf_fun_functional hwf hS D₀ D').1

/-- lem:entry-front-identity. For a T-DataConstructor `J` whose inputs are the
configuration's, at destination `L^ρ` with `M(L^ρ) = ⟨i⟩ CF`, and `E` the
allocation entry at `ρ`: the result cursor of the traversal lem:chain-walk
assembles (over `S` extended by the tag write) agrees with `front(E)` at every
non-empty path of `ρ`'s type. The result cursor is any end of that traversal
(lem:vwf-fun (1) makes it one). -/
theorem lem_entry_front_identity (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {A' : AEnv} {N' U' : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy}
    {M : MEnv} {S : Store} (hwl : WriteLog (AllocPos DD Θ M) S)
    (hM : MEnv.WF DD Θ M) (hcr : CReal DD Θ S C M) (hnur : SWFNursery DD Θ N M S)
    (hwalk : SWFClaimsWalk DD Θ Sg C A N U M S)
    (J : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .datacon K ⟨L, ρ⟩ vs, t⟩)
    {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF))
    {E : Loc} (hE : AObs DD Θ A ρ (.loc E)) :
    ∃ (τ : Ty) (fc : Cursor), PosTy DD Θ ρ τ ∧
      Nonempty (VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (.mk i CF) τ fc) ∧
      ∀ π', PathOf DD τ π' → π' ≠ [] →
        (fc.proj π').isSome ∧ fc.proj π' = (front DD Θ S M N E).proj π' := by
  obtain ⟨τR, τ, τs, m, p, d, cj, g, f, ls, ls', hR, hτ, hcur, hread, hK, hm, hp, hd₀, hcj, hfac, hd,
    hf₀, hself, -, -, -, -, hdres, hfres, hAp, hA0, hUls, -, -, -⟩ :=
    lem_chain_walk hM hcr hnur hwalk J hc
  have hPT : PosTy DD Θ ρ τ := ⟨τR, hR, hτ⟩
  have hinst := chainWalk_instance hcur hread hK hm hp hd₀ hcj hfac hd hf₀ hself
  refine ⟨τ, f (Fin.last p), hPT, hinst, fun π' hπ' hne => ⟨?_, ?_⟩⟩
  · -- both projections exist: the result cursor is a layout cursor of `τ`
    obtain ⟨Df⟩ := hinst
    obtain ⟨τ', hT⟩ := hπ'.typeAt
    obtain ⟨c', hc', -⟩ := (Df.end_isCursor hwf).proj hT
    simp [hc']
  obtain ⟨κ, π, rfl⟩ : ∃ κ π, π' = κ :: π := by
    cases π' with
    | nil => exact absurd rfl hne
    | cons κ π => exact ⟨κ, π, rfl⟩
  rcases Nat.eq_zero_or_pos p with hp0 | hp0
  · -- B. no self-recursive field: `front(E) = M(E) = d_m`, and `f = tagNext(d_m)`
    obtain ⟨hAE, hEN⟩ := hA0 hp0
    have hEeq := AObs.loc_functional hE hAE
    subst hEeq
    rw [front_eq_of_mem hM hEN (hdres (Fin.last m))]
    have e : f (Fin.last p) = f 0 := by congr 1; ext; simp [hp0]
    rw [e, hf₀, Cursor.tagNext_proj_cons]
  · -- A. `E = L'_{p-1}`, consumable, so outside `N`; its traversal is the last one
    have hEeq := AObs.loc_functional hE (hAp hp0)
    subst hEeq
    have hEU := hUls (p - 1) (by omega)
    obtain ⟨cE, hcE, hdom, τ', cu, hτ', ⟨DE⟩⟩ := hwalk _ hEU
    have hEN : (⟨ls' (p - 1), ρ⟩ : Loc) ∉ N := fun h => by
      obtain ⟨c', hc', hund⟩ := hnur _ h
      rw [MRes.functional hM hc' hcE] at hund
      exact hund hdom
    obtain rfl : τ' = τ := PosTy.functional hτ' hPT
    have hWO : WriteOnce S := hwl.2
    rw [front_of_vwf hwf hWO hM hEN hcE hτ' DE]
    -- carry `E`'s traversal to the extended store and compare with the last self-recursive one
    have hLN : (⟨L, ρ⟩ : Loc) ∈ N := by
      cases J with
      | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
          hbelow hAentry hUfac hUself hF Dfac Dself => exact hN
    obtain ⟨c₀, hc₀, hund⟩ := hnur _ hLN
    rw [MRes.functional hM hc₀ hc] at hund
    have hWO' : WriteOnce (S ++ [(⟨ρ, i⟩, K)]) := by
      unfold WriteOnce
      rw [List.map_append, List.nodup_append]
      refine ⟨hWO, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb hab
      obtain ⟨e, he, hfe⟩ := List.mem_map.1 ha
      have e' : e = (⟨ρ, i⟩, e.2) := Prod.ext hfe rfl
      rw [e'] at he
      exact hund ⟨e.2, he⟩
    have DE' := DE.extend (S' := S ++ [(⟨ρ, i⟩, K)]) ⟨_, rfl⟩
    have hk : (⟨p - 1, by omega⟩ : Fin p).castSucc = ⟨p - 1, by omega⟩ := rfl
    obtain ⟨Dl⟩ := hself ⟨p - 1, by omega⟩
    have hfE := hfres ⟨p - 1, by omega⟩
    rw [MRes.functional hM hfE hcE] at Dl
    have hlast : (⟨p - 1, by omega⟩ : Fin p).succ = Fin.last p := by ext; simp; omega
    rw [hlast] at Dl
    rw [(lem_vwf_fun_functional hwf hWO' Dl DE').1]

end SoCal

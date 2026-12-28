/-
Soundness of the interpreter: a computed contraction is a basic contraction
(`contract_sound`), a computed step is a production step (`step_sound`), and a run
of `k` computed steps is `NSteps k` (`run_sound`).
-/
import SoCal.Examples.Exec.Run
import SoCal.Examples.Exec.TypingSound

namespace SoCal.Exec

open SoCal

variable {DD : Decls} {FD : List FunDecl} {fb cd : ℕ}

theorem fcur_proj_single (c : FCur) (κ : Key) : c.proj [κ] = c.get κ := by
  unfold FCur.proj
  cases c.get κ <;> simp [FCur.proj]

theorem toCursor_proj_single {c cK : FCur} {κ : Key} (h : c.get κ = some cK) :
    c.toCursor.proj [κ] = some cK.toCursor := by
  rw [FCur.proj_toCursor, fcur_proj_single, h]; rfl

theorem nodup_range_map {base : ℕ} {α : Type} (mk : ℕ → α) (hmk : ∀ a b, mk a = mk b → a = b)
    (k : ℕ) : ((List.range k).map fun i => mk (base + i)).Nodup :=
  (List.nodup_range).map (fun a b h => by have := hmk _ _ h; omega)

theorem ofFn_eq_map {α : Type} {m : ℕ} {l : List FCur} {cS : ℕ → FCur} (hlen : l.length = m)
    (hget : ∀ i < m, l.getD i (.mk 0 []) = cS i) (f : FCur → α) :
    List.ofFn (fun j : Fin m => f (cS j)) = l.map f := by
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_map]
  have := hget i (by simpa using h1)
  rw [List.getD_eq_getElem _ _ (by simpa using h2)] at this
  rw [this]

variable (hfb : fdOK FD fb = true)
include hfb

theorem caseStep_sound {whole : Expr} {Θ : ThetaL} {S : Store} {M : MEnvL} {ls : Loc}
    {pats : List Pat} {Θ' : ThetaL} {S' : Store} {M' : MEnvL} {r' : Expr}
    (h : caseStep DD fb cd whole Θ S M ls pats = some (Θ', S', M', r')) :
    Nonempty (BStep DD FD whole Θ.i S M.i (.case (.locval ls) pats) Θ'.i S' M'.i r') := by
  unfold caseStep at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, K, hK, ⟨τ, τs⟩, hττs, κ, -, h⟩ := h
  split at h
  · rename_i K' bs eκ hpat
    simp only [req_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨hb, r, hr, rr, hrr, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hwo, hKK⟩, huniq⟩, hn⟩, hbty⟩, hpos⟩, hxnd⟩, hand⟩, hcd⟩, hnc⟩ := hb
    subst K'
    have hK' := ((conOf_iff DD).1 hττs).1
    set m := numFactored τs τ with hm
    obtain ⟨dS, cS, gS, h0, hend, hlen, hget, hfac⟩ :=
      facLoop_sound (DD := DD) (S := S) (fun ρ' c τ' c' h => trav_sound h) _ 0 c r hr
    obtain ⟨fS, hf0, hfend, hflen, hfget, hself⟩ :=
      selfLoop_sound (fun c c' h => trav_sound h) _ _ rr hrr
    obtain ⟨i, s⟩ := c
    have hmres := mres_of_mresB DD hc
    rw [FCur.toCursor_mk] at hmres
    set base := atomBase fb M whole with hbase
    have hext := extendL_i M ((List.range τs.length).map fun h =>
      ((⟨((List.range τs.length).map fun h => (⟨base + h⟩ : Atom)).getD h ⟨0⟩,
        casePos ls.pos K m h⟩ : Loc), (r.2 ++ rr.2).getD h (.mk 0 [])))
    have hlist : ((List.range τs.length).map fun h =>
          ((⟨((List.range τs.length).map fun h => (⟨base + h⟩ : Atom)).getD h ⟨0⟩,
            casePos ls.pos K m h⟩ : Loc), (r.2 ++ rr.2).getD h (.mk 0 []))).map
          (fun e => (e.1, e.2.toCursor)) =
        (List.range τs.length).map fun h =>
          ((⟨((List.range τs.length).map fun h => (⟨base + h⟩ : Atom)).getD h ⟨0⟩,
            casePos ls.pos K m h⟩ : Loc),
           ((List.ofFn fun j : Fin m => (cS j).toCursor) ++
             (List.ofFn fun k : Fin (τs.length - m) => (fS k).toCursor)).getD h
             (.mk 0 fun _ => none)) := by
      rw [List.map_map]
      congr 1; funext h
      simp only [Function.comp, Prod.mk.injEq, true_and]
      rw [ofFn_eq_map hlen hget, ofFn_eq_map hflen hfget, ← List.map_append]
      exact (List.getD_map (l := r.2 ++ rr.2) (d := .mk 0 []) (n := h) FCur.toCursor).symm
    rw [hlist] at hext
    rw [hext]
    refine ⟨.case Θ.i S M.i ls pats i _ K τ τs κ bs eκ m (τs.length - m)
      (fun j => (dS j).toCursor) (fun j => (cS j).toCursor) (fun j => (gS j).toCursor)
      (fun k => (fS k).toCursor) _ hmres (holds_of_tagAt hK) hK' hpat ?_ hn ?_ rfl rfl ?_ ?_
      (fun j => Classical.choice (by simpa using (hfac j j.2).2.1)) ?_ ?_
      (fun k => Classical.choice (hself k k.2)) (by simp)
      (nodup_range_map (fun i => (⟨i⟩ : Atom)) (fun a b h => by simpa using h) _) ?_ ?_ hxnd hand hcd (by simpa using hnc) rfl hwo⟩
    · intro κ' bs' e' h'
      have hlt : κ' < pats.length := (List.getElem?_eq_some_iff.1 h').1
      rcases huniq κ' hlt with h1 | h1
      · exact h1
      · exfalso; apply h1
        rw [List.getD_eq_getElem?_getD, h']; rfl
    · intro h hh hh'; exact hbty h hh hh'
    · simp [h0, FCur.toCursor_mk]
    · intro j
      simp only [Fin.val_castSucc]
      exact toCursor_proj_single (by simpa using (hfac j j.2).1)
    · intro j
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [(by simpa using (hfac j j.2).2.2 : dS (j + 1) = (dS j).replace ⟨K, j + 1⟩ (gS j)),
        FCur.replace_toCursor]
    · simp [hf0, hend, FCur.tagNext_toCursor]
    · intro a ha
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨h, -, rfl⟩ := ha
      exact freshAtom hfb (by simp [← hbase])
    · intro h hh; exact hpos h hh
  · simp at h

theorem appStep_sound {whole : Expr} {Θ : ThetaL} {S : Store} {M : MEnvL} {f : Var}
    {locs : List Loc} {vs : List Val} {Θ' : ThetaL} {S' : Store} {M' : MEnvL} {r' : Expr}
    (h : appStep FD fb whole Θ S M f locs vs = some (Θ', S', M', r')) :
    Nonempty (BStep DD FD whole Θ.i S M.i (.app f locs vs) Θ'.i S' M'.i r') := by
  unfold appStep at h
  simp only [Option.bind_eq_some_iff, req_eq_some, Option.map_eq_some_iff] at h
  obtain ⟨fd, hfd, hb, ⟨e₀, rest⟩, hfr, heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hsh, hxs⟩, hlocs⟩, hcons⟩, hxnd⟩, hqnd⟩, hcd⟩ := hb
  refine ⟨.app Θ.i S M.i f locs vs fd.scheme fd.params fd.body e₀ _ rest (funB_sound hfd) hsh hxs
    hlocs (consB_sound hcons) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hfr hxnd hqnd hcd⟩
  · exact nodup_range_map (fun i => (⟨i⟩ : Atom)) (fun a b h => by simpa using h) _
  · exact nodup_range_map (fun i => (⟨i⟩ : Region)) (fun a b h => by simpa using h) _
  · exact nodup_range_map (fun i => (⟨i⟩ : Var)) (fun a b h => by simpa using h) _
  · intro a ha
    simp only [appSupply, List.mem_map, List.mem_range] at ha
    obtain ⟨i, -, rfl⟩ := ha
    exact freshAtom hfb (by simp)
  · intro R hR
    simp only [appSupply, List.mem_map, List.mem_range] at hR
    obtain ⟨i, -, rfl⟩ := hR
    exact freshRegion hfb (by simp)
  · intro x hx
    simp only [appSupply, List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact freshVar hfb (by simp)

theorem contract_sound {whole : Expr} {Θ : ThetaL} {S : Store} {M : MEnvL} {r : Expr}
    {Θ' : ThetaL} {S' : Store} {M' : MEnvL} {r' : Expr}
    (h : contract DD FD fb cd whole Θ S M r = some (Θ', S', M', r')) :
    Nonempty (BStep DD FD whole Θ.i S M.i r Θ'.i S' M'.i r') := by
  cases r with
  | letE x t e₁ e₂ =>
    cases e₁ with
    | val v =>
      simp only [contract, req_eq_some, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at h
      obtain ⟨⟨hcd, hnc⟩, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.letVal Θ.i S M.i x t v e₂ hcd hnc⟩
    | _ => simp [contract] at h
  | letregion R τ e =>
    simp only [contract, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [ThetaL.i_cons]
    exact ⟨.letRegion Θ.i S M.i R τ e _ (freshRegion hfb le_rfl) rfl⟩
  | letloc l le e =>
    obtain ⟨L, ρ⟩ := l
    cases le with
    | start R τ =>
      simp only [contract, req_eq_some, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true,
        beq_iff_eq] at h
      obtain ⟨⟨⟨hρ, hτ⟩, hz⟩, rfl, rfl, rfl, rfl⟩ := h
      subst hρ
      rw [MEnvL.i_cons]
      exact ⟨.letLocStart Θ.i S M.i L R τ e _ _ hτ (isZero_of_isZeroB DD cd τ _ hz)
        (freshAtom hfb le_rfl) rfl⟩
    | advTags l' K =>
      simp only [contract, req_eq_some, Option.map_eq_some_iff, Prod.mk.injEq, beq_iff_eq] at h
      obtain ⟨hpos, c, hc, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨L', ρ'⟩ := l'
      simp only at hpos; subst ρ'
      rw [MEnvL.i_cons, FCur.tagNext_toCursor]
      exact ⟨.letLocTags Θ.i S M.i L L' ρ K e _ _ (mres_of_mresB DD hc) (freshAtom hfb le_rfl) rfl⟩
    | advField l' K j t' =>
      simp only [contract, req_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hpos, hpos'⟩, hwo⟩, c, hc, cK, hcK, g, hg, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨L', ρ'⟩ := l'
      obtain ⟨τ', ⟨L₀, ρ₀⟩⟩ := t'
      simp only at hpos hpos'; subst ρ' ρ₀
      rw [MEnvL.i_cons, FCur.replace_toCursor]
      exact ⟨.letLocField Θ.i S M.i L L' L₀ ρ K j τ' e _ _ _ _ (mres_of_mresB DD hc)
        (toCursor_proj_single hcK) (Classical.choice (trav_sound hg)) (freshAtom hfb le_rfl) rfl hwo⟩
    | after t' =>
      simp only [contract, req_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨hpos, hwo⟩, c, hc, c', hc', rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨τ', ⟨L', ρ'⟩⟩ := t'
      simp only at hpos; subst ρ'
      rw [MEnvL.i_cons]
      exact ⟨.letLocAfter Θ.i S M.i L L' ρ τ' e _ _ _ (mres_of_mresB DD hc)
        (Classical.choice (trav_sound hc')) (freshAtom hfb le_rfl) rfl hwo⟩
  | datacon K l vs =>
    simp only [contract, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨c, hc, rfl, rfl, rfl, rfl⟩ := h
    have hm := mres_of_mresB DD hc
    obtain ⟨i, s⟩ := c
    rw [FCur.toCursor_mk] at hm
    exact ⟨.dataCon Θ.i S M.i K l vs i _ hm⟩
  | case v pats =>
    cases v with
    | locval ls => exact caseStep_sound hfb h
    | var _ => simp [contract] at h
  | app f locs vs => exact appStep_sound hfb h
  | val v => simp [contract] at h

theorem step_sound {c c' : Cfg} (h : step DD FD fb cd c = some c') :
    Nonempty (Step DD FD c.Θ.i c.S c.M.i c.e c'.Θ.i c'.S c'.M.i c'.e) := by
  unfold step at h
  obtain ⟨⟨Θ', S', M', r'⟩, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨B⟩ := contract_sound hfb hc
  have e := decomp_fill c.e
  generalize decomp c.e = p at B e ⊢
  obtain ⟨E, r⟩ := p
  simp only at B e ⊢
  rw [← e] at B ⊢
  exact ⟨Step.ctx E _ _ _ r _ _ _ r' B⟩

theorem run_sound : ∀ {k : ℕ} {c c' : Cfg}, run DD FD fb cd k c = some c' →
    NSteps DD FD k c.Θ.i c.S c.M.i c.e c'.Θ.i c'.S c'.M.i c'.e
  | 0, c, c', h => by
    simp only [run, Option.some.injEq] at h; subst h; exact .zero _ _ _ _
  | k + 1, c, c', h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨c₁, h₁, h₂⟩ := h
    exact .succ (step_sound hfb h₁) (run_sound h₂)

end SoCal.Exec

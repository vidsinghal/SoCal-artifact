/-
lem:letloc-rename: renaming a location binder to its contraction's fresh atom,
at a clause-complete continuation derivation.
-/
import SoCal.Results.SubstReg

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem Pat.mem_listAtomBinders {x : Atom × Expr} {ps : List Pat} :
    x ∈ Pat.listAtomBinders ps ↔ ∃ p ∈ ps, x ∈ p.atomBinders := by
  induction ps with
  | nil => simp [Pat.listAtomBinders]
  | cons q ps ih => simp [Pat.listAtomBinders, ih]

/-- An atom keying an entry of the location-constraint environment is bound
by no binder of the subject: each binding rule asks its atom fresh for `C`,
and `C` only grows into premises (lem:pinned, lem:cenv). -/
theorem HasType.key_not_bound {J : Judg} (D : HasType DD FD Θ J) {L : Atom}
    (h : ∃ k le, J.C k = some le ∧ k.atom = L) : L ∉ J.e.boundAtoms := by
  refine HasType.rec
    (motive_1 := fun Θ J D => (∃ k le, J.C k = some le ∧ k.atom = L) → L ∉ J.e.boundAtoms)
    (motive_2 := fun Θ J D => (∃ k le, J.C k = some le ∧ k.atom = L) → L ∉ J.pat.atomBinders.map Prod.fst)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D h
  case tVar => intros; simp [Expr.boundAtoms, Expr.atomBinders]
  case tLoc => intros; simp [Expr.boundAtoms, Expr.atomBinders]
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ h
    simp only [Expr.boundAtoms, Expr.atomBinders, List.map_append, List.mem_append, not_or]
    exact ⟨ih₁ h, ih₂ h⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp h hm
    simp only [Expr.boundAtoms, Expr.atomBinders] at hm
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hm
    obtain ⟨p, hp, hin⟩ := Pat.mem_listAtomBinders.1 hab
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ihp ⟨i, hi⟩ h (List.mem_map_of_mem hin)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L' R τ e t hA hτ hfresh hN'' hres D ih h
    obtain ⟨k, le, hk, rfl⟩ := h
    simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons, not_or]
    refine ⟨fun e' => hfresh.2.2.1 ⟨k, le, hk, Or.inl (by rw [e']; rfl)⟩, ih ⟨k, le, ?_, rfl⟩⟩
    by_cases e' : k = Loc.root L' R
    · subst e'; exact absurd ⟨_, le, hk, Or.inl rfl⟩ hfresh.2.2.1
    · simpa [Function.update_of_ne e'] using hk
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L' L₁ L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih h
    obtain ⟨k, le, hk, rfl⟩ := h
    simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons, not_or]
    refine ⟨fun e' => hfresh.2.2.1 ⟨k, le, hk, Or.inl e'⟩, ih ⟨k, le, ?_, rfl⟩⟩
    by_cases e' : k = ⟨L', ρ⟩
    · subst e'; exact absurd ⟨_, le, hk, Or.inl rfl⟩ hfresh.2.2.1
    · simpa [Function.update_of_ne e'] using hk
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L' L₁ L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih h
    obtain ⟨k, le, hk, rfl⟩ := h
    simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons, not_or]
    refine ⟨fun e' => hfresh.2.2.1 ⟨k, le, hk, Or.inl e'⟩, ih ⟨k, le, ?_, rfl⟩⟩
    by_cases e' : k = ⟨L', ρ⟩
    · subst e'; exact absurd ⟨_, le, hk, Or.inl rfl⟩ hfresh.2.2.1
    · simpa [Function.update_of_ne e'] using hk
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L' L₁ ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih h
    obtain ⟨k, le, hk, rfl⟩ := h
    simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons, not_or]
    refine ⟨fun e' => hfresh.2.2.1 ⟨k, le, hk, Or.inl e'⟩, ih ⟨k, le, ?_, rfl⟩⟩
    by_cases e' : k = ⟨L', ρ⟩
    · subst e'; exact absurd ⟨_, le, hk, Or.inl rfl⟩ hfresh.2.2.1
    · simpa [Function.update_of_ne e'] using hk
  case tData => intros; simp [Expr.boundAtoms, Expr.atomBinders]
  case tApp => intros; simp [Expr.boundAtoms, Expr.atomBinders]
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih h
    simpa [Expr.boundAtoms, Expr.atomBinders] using ih h
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih h
    obtain ⟨k, le, hk, rfl⟩ := h
    have hbody := ih ⟨k, le, hk, rfl⟩
    intro hm
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hm
    simp only [Pat.atomBinders, List.mem_append, List.mem_map] at hab
    rcases hab with ⟨b', hb', e'⟩ | hab
    · simp only [Prod.mk.injEq] at e'
      exact (hfresh b' hb').2.2.1 ⟨k, le, hk, Or.inl e'.1.symm⟩
    · exact hbody (List.mem_map_of_mem hab)

/-- lem:letloc-rename's first claim, that lem:rename-atom applies to the
continuation premise's derivation at `L ↦ L_f`: its hypotheses hold (the
derivation is clause-complete by hypothesis; `L_f` occurs in neither the
continuation's subject nor its six input components; no binder of the subject
binds `L`). -/
theorem lem_letloc_rename_applies {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A'' : AEnv}
    {N'' U' : LocSet} {L : Atom} {ρ : Pos} {le : LocExpr} {e : Expr} {t : LTy}
    (Dl : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A'', N'', U', .letloc ⟨L, ρ⟩ le e, t⟩)
    {Jc : Judg} {Dc : HasType DD FD Θ Jc} (hch : (DNode.e _ _ Dl).children = [DNode.e _ Jc Dc])
    (hcc : Dc.ClauseComplete) {M : MEnv} (Lf : Atom)
    {W : Expr} (hW : ∀ a ∈ (Expr.letloc ⟨L, ρ⟩ le e).atoms, a ∈ W.atoms)
    (hLe : Lf ∉ W.atoms) (hLM : Lf ∉ M.atoms) (hLFD : Lf ∉ funsAtoms FD)
    (hgr : Grounded FD Jc.Γ Jc.Sg Jc.C Jc.A Jc.N Jc.U M W) :
    Lf ∉ Jc.e.atoms ∧ AtomFreshEnvs Lf Jc.Γ Jc.Sg Jc.C Jc.A Jc.N Jc.U ∧ L ∉ Jc.e.boundAtoms := by
  -- the continuation: its subject is `e`, its `C` keys `L^ρ`
  have hcont : Jc.e = e ∧ ∃ le', Jc.C ⟨L, ρ⟩ = some le' := by
    cases Dl with
    | tStart =>
      simp only [DNode.children, List.cons.injEq, DNode.e.injEq, and_true, true_and] at hch
      obtain ⟨rfl, -⟩ := hch; exact ⟨rfl, _, Function.update_self _ _ _⟩
    | tAdvTags =>
      simp only [DNode.children, List.cons.injEq, DNode.e.injEq, and_true, true_and] at hch
      obtain ⟨rfl, -⟩ := hch; exact ⟨rfl, _, Function.update_self _ _ _⟩
    | tAdvField =>
      simp only [DNode.children, List.cons.injEq, DNode.e.injEq, and_true, true_and] at hch
      obtain ⟨rfl, -⟩ := hch; exact ⟨rfl, _, Function.update_self _ _ _⟩
    | tAfter =>
      simp only [DNode.children, List.cons.injEq, DNode.e.injEq, and_true, true_and] at hch
      obtain ⟨rfl, -⟩ := hch; exact ⟨rfl, _, Function.update_self _ _ _⟩
  obtain ⟨he, le', hle⟩ := hcont
  have hbound : L ∉ Jc.e.boundAtoms := Dc.key_not_bound ⟨_, le', hle, rfl⟩
  have hsub : ∀ a, a ∈ Jc.e.atoms → a ∈ (Expr.letloc ⟨L, ρ⟩ le e).atoms := by
    intro a ha
    rw [he] at ha
    simp only [Expr.atoms, locAtoms, Expr.locs, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append] at ha ⊢
    tauto
  have hfr : AtomFreshEnvs Lf Jc.Γ Jc.Sg Jc.C Jc.A Jc.N Jc.U := by
    have hn : ∀ X : Set Atom, X ⊆ M.atoms ∪ {a | a ∈ W.atoms} ∪
        {a | a ∈ funsAtoms FD} → Lf ∉ X := by
      intro X hX h
      rcases hX h with (h | h) | h
      exacts [hLM h, hLe h, hLFD h]
    have g := hgr.1
    refine ⟨hn _ fun a h => g (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))),
      hn _ fun a h => g (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))),
      hn _ fun a h => g (Or.inl (Or.inl (Or.inl (Or.inr h)))),
      hn _ fun a h => g (Or.inl (Or.inl (Or.inr h))),
      hn _ fun a h => g (Or.inl (Or.inr h)), hn _ fun a h => g (Or.inr h)⟩
  exact ⟨fun h => hLe (hW _ (hsub _ h)), hfr, hbound⟩

/-- lem:letloc-rename (Renaming a location binder to its contraction's fresh
atom): let one of the four `letloc` rules conclude at
`letloc L^ρ = le in e`, with a clause-complete continuation derivation, and
let `L_f` occur in neither the configuration's term `W` nor `M` nor the declarations, where the
continuation's components satisfy environment-name containment for the
configuration `S;M;W`, `W` the configuration's term, containing the redex. Then
lem:rename-atom applies (`lem_letloc_rename_applies`) to the continuation's
derivation at `L ↦ L_f`, giving a derivation of `e[L/L_f]` at the renamed
components, outputs and result type. -/
theorem lem_letloc_rename {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A'' : AEnv}
    {N'' U' : LocSet} {L : Atom} {ρ : Pos} {le : LocExpr} {e : Expr} {t : LTy}
    (Dl : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A'', N'', U', .letloc ⟨L, ρ⟩ le e, t⟩)
    {Jc : Judg} {Dc : HasType DD FD Θ Jc} (hch : (DNode.e _ _ Dl).children = [DNode.e _ Jc Dc])
    (hcc : Dc.ClauseComplete) {M : MEnv} (Lf : Atom)
    {W : Expr} (hW : ∀ a ∈ (Expr.letloc ⟨L, ρ⟩ le e).atoms, a ∈ W.atoms)
    (hLe : Lf ∉ W.atoms) (hLM : Lf ∉ M.atoms) (hLFD : Lf ∉ funsAtoms FD)
    (hgr : Grounded FD Jc.Γ Jc.Sg Jc.C Jc.A Jc.N Jc.U M W) :
    Nonempty (HasType DD FD Θ
      ⟨AtomRen.tenv L Lf Jc.Γ, AtomRen.locSet L Lf Jc.Sg, AtomRen.cenv L Lf Jc.C, AtomRen.aenv L Lf Jc.A,
        AtomRen.locSet L Lf Jc.N, AtomRen.locSet L Lf Jc.U, AtomRen.aenv L Lf Jc.A',
        AtomRen.locSet L Lf Jc.N', AtomRen.locSet L Lf Jc.U', AtomRen.expr L Lf Jc.e,
        AtomRen.lty L Lf Jc.t⟩) := by
  obtain ⟨ha, hf, hb⟩ := lem_letloc_rename_applies Dl hch hcc Lf hW hLe hLM hLFD hgr
  obtain ⟨Γc, Sgc, Cc, Ac, Nc, Uc, A'c, N'c, U'c, ec, tc⟩ := Jc
  exact lem_rename_atom Dc hcc L Lf ha hf hb

end SoCal

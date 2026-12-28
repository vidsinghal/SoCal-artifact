/-
Facts about the fixed-environment judgment `Legacy.HasType` (one global `Θ`,
unmasked T-LetRegion), used by admission compatibility.

All four inductions read T-Case through its first clause, or through every
clause; a zero-clause T-Case, whose outputs are arbitrary, is excluded by
`case_nonempty` under the declaredness hypotheses `DeclOK` (⊢data, and every
type `Θ` assigns declared), as in lem:clause-complete-declared.

* `surv_U`: a consumable member at a region the subject does not mention
  survives to the output `U'`.
* `dead_out`: a region absent from the input allocation environment, from `Σ`
  and from `U`, and not bound in the subject, stays absent from the output
  allocation environment and from `U'`, and the result avoids it.
* `fam_disch`: along a derivation whose subject does not bind the atom `L`,
  the pending members of atom `L` only leave `N`, and a family of `L` whose
  root `L^ρ` has left `N` has left it entirely.
* `n_sub`: the output pending set is contained in the input pending set. With
  T-LetRegion's freshness premise it gives the no-pending premise of the
  region-allocation T-LetRegion.
-/
import SoCal.Region.Types

namespace SoCal.Legacy

open SoCal SoCal.RegionAlloc

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The declaredness hypotheses of the zero-clause argument: `⊢data`, and every
type `Θ` assigns is declared. For `Θ = Legacy.programTheta P b` they follow from
T-Program's `⊢data` premise and DeclaredAnnotations. -/
structure DeclOK (DD : Decls) (Θ : Theta) : Prop where
  wf : WfDecl DD
  decl : ∀ R τ, Θ R = some τ → Declared DD τ

/-- Inversion of a value judgment: T-Var or T-Concrete-Loc. The location is in
`Σ`, its region is typed by `Θ`, and the outputs are the inputs. -/
theorem val_inv {J : Judg} (D : HasType DD FD Θ J) {v : Val} (he : J.e = .val v) :
    J.t.loc ∈ J.Sg ∧ (∃ τR, Θ J.t.loc.pos.region = some τR ∧ TypeAt DD τR J.t.loc.pos.path J.t.ty) ∧
      J.A' = J.A ∧ J.N' = J.N ∧ J.U' = J.U := by
  cases D with
  | tVar _ _ _ _ _ _ _ _ τR _ _ hS hR hτ => exact ⟨hS, ⟨τR, hR, hτ⟩, rfl, rfl, rfl⟩
  | tLoc _ _ _ _ _ _ _ τR _ hS hR hτ => exact ⟨hS, ⟨τR, hR, hτ⟩, rfl, rfl, rfl⟩
  | _ => cases he

/-- A T-Case of the fixed-environment judgment has a clause, under `DeclOK`: the
scrutinee's type is `typeAt` of a declared region type, hence declared, hence
has a constructor (⊢data's inhabitation), which the coverage premise matches. -/
theorem case_nonempty (hok : DeclOK DD Θ) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {v : Val} {τs'' : Ty} {ls : Loc} {pats : List Pat}
    (Dv : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val v, ⟨τs'', ls⟩⟩)
    (hcover : ∀ K' τs', InCtors DD τs'' K' τs' → ∃ p ∈ pats, p.con = K') : pats ≠ [] := by
  obtain ⟨-, ⟨τR, hR, hτ⟩, -⟩ := val_inv Dv rfl
  obtain ⟨K, τs, hK⟩ := declared_ctor hok.wf (declared_typeAt hok.wf hτ (hok.decl _ _ hR))
  obtain ⟨p, hp, -⟩ := hcover K τs hK
  exact List.ne_nil_of_mem hp

/-- The scrutinee of a T-Case is in `Σ`. -/
theorem case_scrut_mem {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {v : Val} {τs'' : Ty} {ls : Loc}
    (Dv : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val v, ⟨τs'', ls⟩⟩) : ls ∈ Sg :=
  (val_inv Dv rfl).1

theorem first_clause {pats : List Pat} (h : pats ≠ []) : 0 < pats.length :=
  List.length_pos_of_ne_nil h

/-! ### Survival of consumable members at unmentioned regions -/

/-- `surv_U`, both judgments. -/
theorem surv_U_aux (hok : DeclOK DD Θ) {J : Judg} (D : HasType DD FD Θ J) :
    ∀ l ∈ J.U, l.pos.region ∉ J.e.regions → l ∈ J.U' := by
  refine HasType.rec
    (motive_1 := fun J _ => ∀ l ∈ J.U, l.pos.region ∉ J.e.regions → l ∈ J.U')
    (motive_2 := fun J _ => ∀ l ∈ J.U, l.pos.region ∉ patRegions J.pat → l ∈ J.U')
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros _ _ _ _ _ _ _ _ _ _ _ _ _ _ l hl _; exact hl
  case tLoc => intros _ _ _ _ _ _ _ _ _ _ _ _ l hl _; exact hl
  case tLet =>
    intro Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ m hm hr
    exact ih₂ m (ih₁ m hm fun h => hr (regions_letE₁ h)) fun h => hr (regions_letE₂ h)
  case tCase =>
    intro Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp m hm hr
    have h0 := first_clause (case_nonempty hok Dv hc)
    exact ihp ⟨0, h0⟩ m hm fun h => hr (regions_case (List.getElem_mem h0) h)
  case tStart =>
    intro Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih m hm hr
    exact ih m hm fun h => hr (regions_letloc h)
  case tAdvTags =>
    intro Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih m hm hr
    exact ih m hm fun h => hr (regions_letloc h)
  case tAdvField =>
    intro Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih m hm hr
    exact ih m hm fun h => hr (regions_letloc h)
  case tAfter =>
    intro Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih m hm hr
    exact ih m hm fun h => hr (regions_letloc h)
  case tData =>
    intro Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs m hm hr
    have hρ : ρ.region ∈ (Expr.datacon K ⟨L, ρ⟩ vs).regions :=
      regions_of_loc (l := ⟨L, ρ⟩) (by simp [Expr.locs])
    refine Or.inl ⟨⟨hm, ?_⟩, ?_⟩
    · rintro ⟨j, -, -, rfl⟩; exact hr hρ
    · rintro ⟨j, -, rfl⟩; exact hr hρ
  case tApp =>
    intro Γ Sg C A N U f ts xs body locs vs lout τro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hm _
    exact Or.inl hm
  case tRegion =>
    intro Γ Sg C A N U A'' N' U' R τ e t hfresh D hne hty ih m hm hr
    exact ih m hm fun h => hr (regions_letregion h)
  case tPat =>
    intro τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih m hm hr
    exact ih m hm fun h => hr (regions_pat h)

/-- A consumable member at a region the subject does not mention survives to
the output. Hypothesis `hok`: excludes zero-clause T-Case nodes. -/
theorem surv_U (hok : DeclOK DD Θ) {J : Judg} (D : HasType DD FD Θ J) {l : Loc} (hl : l ∈ J.U)
    (hr : l.pos.region ∉ J.e.regions) : l ∈ J.U' :=
  surv_U_aux hok D l hl hr

/-! ### Regions absent from the inputs stay absent -/

/-- `R` is dead for inputs `A`, `Σ`, `U`: no key of `A`, no member of `Σ` or of
`U` at `R`. -/
def Dead (A : AEnv) (Sg U : LocSet) (R : Region) : Prop :=
  A R = none ∧ (∀ l ∈ Sg, l.pos.region ≠ R) ∧ ∀ l ∈ U, l.pos.region ≠ R

/-- A clause binder stands at the scrutinee's region (T-Pattern's `hbind`). -/
theorem binder_region {bs : List (Var × LTy)} {τs : List Ty} {ls : Loc} {K : Con} {τs'' : Ty}
    (hn : bs.length = τs.length)
    (hbind : ∀ i (hi : i < bs.length) (hi' : i < τs.length), bs[i].2.ty = τs[i] ∧
        bs[i].2.loc.pos =
          (if i + 1 ≤ numFactored τs τs'' then ls.pos.child ⟨K, i + 1⟩ else ls.pos))
    {b : Var × LTy} (hb : b ∈ bs) : b.2.loc.pos.region = ls.pos.region := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
  rw [(hbind i hi (hn ▸ hi)).2]
  split_ifs <;> rfl

/-- `dead_out`, both judgments. -/
theorem dead_out_aux (hok : DeclOK DD Θ) {J : Judg} (D : HasType DD FD Θ J) :
    ∀ R, Dead J.A J.Sg J.U R → R ∉ binds J.e →
      J.A' R = none ∧ (∀ l ∈ J.U', l.pos.region ≠ R) ∧ J.t.loc.pos.region ≠ R := by
  refine HasType.rec
    (motive_1 := fun J _ => ∀ R, Dead J.A J.Sg J.U R → R ∉ binds J.e →
      J.A' R = none ∧ (∀ l ∈ J.U', l.pos.region ≠ R) ∧ J.t.loc.pos.region ≠ R)
    (motive_2 := fun J _ => ∀ R, Dead J.A J.Sg J.U R → J.scrut.loc.pos.region ≠ R →
      R ∉ pbinds J.pat →
      J.A' R = none ∧ (∀ l ∈ J.U', l.pos.region ≠ R) ∧ J.t.loc.pos.region ≠ R)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Γ Sg C A N U x τ τR l hΓ hS hR hτ R hd _
    exact ⟨hd.1, hd.2.2, hd.2.1 l hS⟩
  case tLoc =>
    intro Γ Sg C A N U τ τR l hS hR hτ R hd _
    exact ⟨hd.1, hd.2.2, hd.2.1 l hS⟩
  case tLet =>
    intro Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ R hd hb
    rw [binds_letE, List.mem_append, not_or] at hb
    obtain ⟨a₁, u₁, r₁⟩ := ih₁ R hd hb.1
    refine ih₂ R ⟨a₁, fun m hm => ?_, u₁⟩ hb.2
    rcases hm with hm | hm
    · exact hd.2.1 m hm
    · rw [Set.mem_singleton_iff] at hm; subst hm; exact r₁
  case tCase =>
    intro Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp R hdd hb
    have h0 := first_clause (case_nonempty hok Dv hc)
    refine ihp ⟨0, h0⟩ R hdd (hdd.2.1 _ (case_scrut_mem Dv)) fun h => hb ?_
    rw [binds_case]; exact pbinds_sub_case (List.getElem_mem h0) h
  case tStart =>
    intro Γ Sg C A N U A'' N'' U' L R₀ τ e t hA hτ hfresh hN'' hres D ih R hd hb
    have hne : R₀ ≠ R := fun h => aobs_some hA (h ▸ hd.1)
    refine ih R ⟨?_, hd.2.1, hd.2.2⟩ (by rwa [binds_letloc] at hb)
    show (A.start DD Θ R₀ L) R = none
    simp only [AEnv.start, Function.update_of_ne (Ne.symm hne)]; exact hd.1
  case tAdvTags =>
    intro Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih R hd hb
    have hne : ρ.region ≠ R := fun h => by
      have h1 : A R = none := hd.1
      rw [h, h1] at hF; cases hF
    refine ih R ⟨?_, hd.2.1, hd.2.2⟩ (by rwa [binds_letloc] at hb)
    show (A.set ρ.region _) R = none
    simp only [AEnv.set, Function.update_of_ne (Ne.symm hne)]; exact hd.1
  case tAdvField =>
    intro Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih R hd hb
    have hne : ρ.region ≠ R := fun h => by
      have h1 : A R = none := hd.1
      rw [h, h1] at hF; cases hF
    refine ih R ⟨?_, hd.2.1, hd.2.2⟩ (by rwa [binds_letloc] at hb)
    show (A.set ρ.region _) R = none
    simp only [AEnv.set, Function.update_of_ne (Ne.symm hne)]; exact hd.1
  case tAfter =>
    intro Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih R hd hb
    have hne : ρ.region ≠ R := fun h => by
      have h1 : A R = none := hd.1
      rw [h, h1] at hF; cases hF
    refine ih R ⟨?_, hd.2.1, hd.2.2⟩ (by rwa [binds_letloc] at hb)
    show (A.set ρ.region _) R = none
    simp only [AEnv.set, Function.update_of_ne (Ne.symm hne)]; exact hd.1
  case tData =>
    intro Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs R hd _
    have hne : ρ.region ≠ R := fun h => by
      have h1 : A R = none := hd.1
      rw [h, h1] at hF; cases hF
    refine ⟨?_, fun m hm => ?_, hne⟩
    · show (A.set ρ.region _) R = none
      simp only [AEnv.set, Function.update_of_ne (Ne.symm hne)]; exact hd.1
    · rcases hm with hm | hm
      · exact hd.2.2 m hm.1.1
      · rw [Set.mem_singleton_iff] at hm; subst hm; exact hne
  case tApp =>
    intro Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ih R hd _
    have hne : lout.pos.region ≠ R := fun h => aobs_some hA (h ▸ hd.1)
    refine ⟨hd.1, fun m hm => ?_, hne⟩
    rcases hm with hm | hm
    · exact hd.2.2 m hm
    · rw [Set.mem_singleton_iff] at hm; subst hm; exact hne
  case tRegion =>
    intro Γ Sg C A N U A'' N' U' R' τ e t hfresh D hne hty ih R hd hb
    rw [binds_letregion, List.mem_cons, not_or] at hb
    refine ih R ⟨?_, hd.2.1, hd.2.2⟩ hb.2
    show (A.insertUnstarted R') R = none
    simp only [AEnv.insertUnstarted, Function.update_of_ne hb.1]; exact hd.1
  case tPat =>
    intro τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih R hd hs hb
    refine ih R ⟨hd.1, fun m hm => ?_, hd.2.2⟩ (by rwa [pbinds_mk] at hb)
    rcases hm with hm | ⟨b, hb', rfl⟩
    · exact hd.2.1 m hm
    · rw [binder_region hn hbind hb']; exact hs

/-- A region dead for the inputs and not bound in the subject: absent from the
output allocation environment and from `U'`, and the result avoids it.
Hypothesis `hok`: excludes zero-clause T-Case nodes. -/
theorem dead_out (hok : DeclOK DD Θ) {J : Judg} (D : HasType DD FD Θ J) {R : Region}
    (hd : Dead J.A J.Sg J.U R) (hb : R ∉ binds J.e) :
    J.A' R = none ∧ (∀ l ∈ J.U', l.pos.region ≠ R) ∧ J.t.loc.pos.region ≠ R :=
  dead_out_aux hok D R hd hb

/-- The clause form of `dead_out`. -/
theorem dead_out_pat (hok : DeclOK DD Θ) {J : PJudg} (D : PatType DD FD Θ J) {R : Region}
    (hd : Dead J.A J.Sg J.U R) (hs : J.scrut.loc.pos.region ≠ R) (hb : R ∉ pbinds J.pat) :
    J.A' R = none ∧ (∀ l ∈ J.U', l.pos.region ≠ R) ∧ J.t.loc.pos.region ≠ R := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    refine dead_out hok D ⟨hd.1, fun m hm => ?_, hd.2.2⟩ (by rwa [pbinds_mk] at hb)
    rcases hm with hm | ⟨b, hb', rfl⟩
    · exact hd.2.1 m hm
    · rw [binder_region hn hbind hb']; exact hs

/-! ### Families of pending locations are discharged whole -/

/-- The positions of the family of an atom bound at `ρ`, where `ρ` has type
`τρ`: `ρ`'s region, below `ρ` along a path of `τρ`. -/
def FamPos (DD : Decls) (ρ : Pos) (τρ : Ty) (q : Pos) : Prop :=
  q.region = ρ.region ∧ ∃ π, q.path = ρ.path ++ π ∧ PathOf DD τρ π

/-- A family position of `ρ`, where `ρ` stands at `σ` below `ρ'`, stands below
`ρ'` along a path of `ρ'`'s type that extends `σ`. -/
theorem fam_below {ρ ρ' q : Pos} {τR τR' τ τρ : Ty} {σ : Path}
    (hΘ : Θ ρ.region = some τR) (hT : TypeAt DD τR ρ.path τρ) (hR' : Θ ρ'.region = some τR')
    (hτ' : TypeAt DD τR' ρ'.path τ) (hreg : ρ.region = ρ'.region) (hpath : ρ.path = ρ'.path ++ σ)
    (hq : FamPos DD ρ τρ q) :
    q.region = ρ'.region ∧ ∃ π, q.path = ρ'.path ++ (σ ++ π) ∧ PathOf DD τ (σ ++ π) := by
  obtain ⟨hr, π, hqp, hπ⟩ := hq
  have : τR' = τR := by rw [← hreg] at hR'; rw [hR'] at hΘ; exact Option.some.inj hΘ
  subst this
  rw [hpath] at hT
  exact ⟨hr.trans hreg, π, by rw [hqp, hpath, List.append_assoc], desc_path hτ' hT hπ⟩

theorem pos_ext' {q : Pos} {R : Region} {π : Path} (h1 : q.region = R) (h2 : q.path = π) :
    q = ⟨R, π⟩ := by
  cases q; simp_all

/-- `fam_disch`, both judgments. -/
theorem fam_disch_aux {L : Atom} {ρ : Pos} {τR τρ : Ty} (hΘ : Θ ρ.region = some τR)
    (hT : TypeAt DD τR ρ.path τρ) (hok : DeclOK DD Θ) {J : Judg} (D : HasType DD FD Θ J) :
    L ∉ batoms J.e → (∀ q, (⟨L, q⟩ : Loc) ∈ J.N → FamPos DD ρ τρ q) →
      ((∃ q, (⟨L, q⟩ : Loc) ∈ J.N) → (⟨L, ρ⟩ : Loc) ∈ J.N) →
      (∀ q, (⟨L, q⟩ : Loc) ∈ J.N' → (⟨L, q⟩ : Loc) ∈ J.N) ∧
        ((∃ q, (⟨L, q⟩ : Loc) ∈ J.N') → (⟨L, ρ⟩ : Loc) ∈ J.N') := by
  refine HasType.rec
    (motive_1 := fun J _ => L ∉ batoms J.e → (∀ q, (⟨L, q⟩ : Loc) ∈ J.N → FamPos DD ρ τρ q) →
      ((∃ q, (⟨L, q⟩ : Loc) ∈ J.N) → (⟨L, ρ⟩ : Loc) ∈ J.N) →
      (∀ q, (⟨L, q⟩ : Loc) ∈ J.N' → (⟨L, q⟩ : Loc) ∈ J.N) ∧
        ((∃ q, (⟨L, q⟩ : Loc) ∈ J.N') → (⟨L, ρ⟩ : Loc) ∈ J.N'))
    (motive_2 := fun J _ => L ∉ pbatoms J.pat → (∀ q, (⟨L, q⟩ : Loc) ∈ J.N → FamPos DD ρ τρ q) →
      ((∃ q, (⟨L, q⟩ : Loc) ∈ J.N) → (⟨L, ρ⟩ : Loc) ∈ J.N) →
      (∀ q, (⟨L, q⟩ : Loc) ∈ J.N' → (⟨L, q⟩ : Loc) ∈ J.N) ∧
        ((∃ q, (⟨L, q⟩ : Loc) ∈ J.N') → (⟨L, ρ⟩ : Loc) ∈ J.N'))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intro Γ Sg C A N U x τ τR' l hΓ hS hR hτ _ _ hcl; exact ⟨fun q h => h, hcl⟩
  case tLoc => intro Γ Sg C A N U τ τR' l hS hR hτ _ _ hcl; exact ⟨fun q h => h, hcl⟩
  case tLet =>
    intro Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hL hI hcl
    rw [batoms_letE, List.mem_append, not_or] at hL
    obtain ⟨s₁, c₁⟩ := ih₁ hL.1 hI hcl
    obtain ⟨s₂, c₂⟩ := ih₂ hL.2 (fun q h => hI q (s₁ q h)) c₁
    exact ⟨fun q h => s₁ q (s₂ q h), c₂⟩
  case tCase =>
    intro Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hL hI hcl
    have h0 := first_clause (case_nonempty hok Dv hc)
    refine ihp ⟨0, h0⟩ (fun h => hL ?_) hI hcl
    rw [batoms_case]; exact List.mem_flatMap.2 ⟨_, List.getElem_mem h0, h⟩
  case tStart =>
    intro Γ Sg C A N U A'' N'' U' L₁ R₀ τ e t hA hτ hfresh hN'' hres D ih hL hI hcl
    rw [batoms_letloc, List.mem_cons, not_or] at hL
    have hsub : ∀ q, (⟨L, q⟩ : Loc) ∈ N ∪ Legacy.rootFamily DD Θ L₁ R₀ → (⟨L, q⟩ : Loc) ∈ N := by
      rintro q (h | h)
      · exact h
      · exact absurd h.1 hL.1
    obtain ⟨s, c⟩ := ih hL.2 (fun q h => hI q (hsub q h)) (fun ⟨q, h⟩ => Or.inl (hcl ⟨q, hsub q h⟩))
    exact ⟨fun q h => hsub q (s q h), c⟩
  case tAdvTags =>
    intro Γ Sg C A N U A'' N'' U' L₁ L' L₀ ρ' K τR' τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hL hI hcl
    rw [batoms_letloc, List.mem_cons, not_or] at hL
    have hsub : ∀ q, (⟨L, q⟩ : Loc) ∈ (N ∪ {l | l.atom = L₁ ∧ l.pos.region = ρ'.region ∧
        InDesc DD Θ ρ'.region ρ'.path l.pos.path}) \ {l | l.atom = L₀ ∧ l.pos.region = ρ'.region ∧
        ∃ (κ : Key) (π' : Path), PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧
          l.pos.path = ρ'.path ++ κ :: π'} → (⟨L, q⟩ : Loc) ∈ N := by
      rintro q ⟨h | h, -⟩
      · exact h
      · exact absurd h.1 hL.1
    obtain ⟨s, c⟩ := ih hL.2 (fun q h => hI q (hsub q h)) (fun ⟨q, h⟩ => by
      refine ⟨Or.inl (hcl ⟨q, hsub q h⟩), fun hx => h.2 ?_⟩
      obtain ⟨hx1, hx2, κ, π', -, hcon, hx3⟩ := hx
      obtain ⟨hr, π, hqp, hπ⟩ := fam_below hΘ hT hR hτp hx2 hx3 (hI q (hsub q h))
      exact ⟨hx1, hr, κ, π' ++ π, hπ, hcon, hqp⟩)
    exact ⟨fun q h => hsub q (s q h), c⟩
  case tAdvField =>
    intro Γ Sg C A N U A'' N'' U' L₁ L' L₀ ρ' K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hL hI hcl
    rw [batoms_letloc, List.mem_cons, not_or] at hL
    have hsub : ∀ q, (⟨L, q⟩ : Loc) ∈ N ∪ {(⟨L₁, ρ'⟩ : Loc)} → (⟨L, q⟩ : Loc) ∈ N := by
      rintro q (h | h)
      · exact h
      · rw [Set.mem_singleton_iff] at h; exact absurd (congrArg Loc.atom h) hL.1
    obtain ⟨s, c⟩ := ih hL.2 (fun q h => hI q (hsub q h)) (fun ⟨q, h⟩ => Or.inl (hcl ⟨q, hsub q h⟩))
    exact ⟨fun q h => hsub q (s q h), c⟩
  case tAfter =>
    intro Γ Sg C A N U A'' N'' U' L₁ L' ρ' τR' τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hL hI hcl
    rw [batoms_letloc, List.mem_cons, not_or] at hL
    have hsub : ∀ q, (⟨L, q⟩ : Loc) ∈ N ∪ {l | l.atom = L₁ ∧ l.pos.region = ρ'.region ∧
        InDesc DD Θ ρ'.region ρ'.path l.pos.path} → (⟨L, q⟩ : Loc) ∈ N := by
      rintro q (h | h)
      · exact h
      · exact absurd h.1 hL.1
    obtain ⟨s, c⟩ := ih hL.2 (fun q h => hI q (hsub q h)) (fun ⟨q, h⟩ => Or.inl (hcl ⟨q, hsub q h⟩))
    exact ⟨fun q h => hsub q (s q h), c⟩
  case tData =>
    intro Γ Sg C A N U K L₁ ρ' vs τ τR' τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs _ hI hcl
    refine ⟨fun q h => h.1.1.1, ?_⟩
    rintro ⟨q, hq⟩
    have hqN : (⟨L, q⟩ : Loc) ∈ N := hq.1.1.1
    have hρN := hcl ⟨q, hqN⟩
    obtain ⟨hr, π, hqp, hπ⟩ := hI q hqN
    -- If `ρ = ρ'` and `L^q` is strictly below `L^ρ`, T-DataConstructor's `hbelow` puts `L^q`
    -- in the removed family `N_r`.
    have hsame : ρ = ρ' → π ≠ [] → False := by
      intro hρ hπ0
      subst hρ
      have hτeq : τ = τρ := by
        rw [hΘ] at hR; cases hR; exact typeAt_functional hτ hT
      subst hτeq
      have hqe : (⟨L, ρ.extend π⟩ : Loc) = ⟨L, q⟩ := by
        rw [pos_ext' hr hqp]; rfl
      obtain ⟨hL1, κ, π'', hπe, hcon⟩ := hbelow π hπ hπ0 L (hqe ▸ hqN)
      subst hπe
      exact hq.2 ⟨hL1, hr, κ, π'', hπ, hcon, hqp⟩
    have hroot : π = [] → q = ρ := fun h => by
      rw [pos_ext' hr (by rw [hqp, h, List.append_nil])]
    refine ⟨⟨⟨hρN, fun h => ?_⟩, fun h => ?_⟩, fun hx => ?_⟩
    · rw [Set.mem_singleton_iff] at h
      by_cases hπ0 : π = []
      · rw [hroot hπ0] at hq; exact hq.1.1.2 (Set.mem_singleton_iff.2 h)
      · exact hsame (congrArg Loc.pos h) hπ0
    · by_cases hπ0 : π = []
      · rw [hroot hπ0] at hq; exact hq.1.2 h
      · obtain ⟨j, -, -, hj⟩ := h
        exact hsame (congrArg Loc.pos hj) hπ0
    · obtain ⟨hx1, hx2, κ, π', -, hcon, hx3⟩ := hx
      obtain ⟨hr', π₂, hqp', hπ'⟩ := fam_below hΘ hT hR hτ hx2 hx3 (hI q hqN)
      exact hq.2 ⟨hx1, hr', κ, π' ++ π₂, hπ', hcon, hqp'⟩
  case tApp =>
    intro Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ih _ hI hcl
    refine ⟨fun q h => h.1, ?_⟩
    rintro ⟨q, hq⟩
    refine ⟨hcl ⟨q, hq.1⟩, fun hy => ?_⟩
    obtain ⟨hy1, π'', -, hy2⟩ := hy
    replace hy2 : ρ = lout.pos.extend π'' := hy2
    have hreg : ρ.region = lout.pos.region := by rw [hy2]; rfl
    have hpath : ρ.path = lout.pos.path ++ π'' := by rw [hy2]; rfl
    obtain ⟨hr, π, hqp, hπ⟩ := fam_below hΘ hT hR hτ hreg hpath (hI q hq.1)
    exact hq.2 ⟨hy1, π'' ++ π, hπ, pos_ext' hr hqp⟩
  case tRegion =>
    intro Γ Sg C A N U A'' N' U' R' τ e t hfresh D hne hty ih hL hI hcl
    rw [batoms_letregion] at hL
    exact ih hL hI hcl
  case tPat =>
    intro τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hL hI hcl
    rw [pbatoms_mk, List.mem_append, not_or] at hL
    exact ih hL.2 hI hcl

/-- Family discharge. Let `L` be an atom the subject does not bind, `ρ` a
position of type `τρ` (at `Θ`), every pending member of atom `L` in the input
`N` a family position of `ρ`, and `L^ρ` pending whenever some member of atom
`L` is. Then the output's pending members of atom `L` are input members, and
again `L^ρ` is pending whenever some member of atom `L` is. Hypothesis `hok`:
excludes zero-clause T-Case nodes. -/
theorem fam_disch {L : Atom} {ρ : Pos} {τR τρ : Ty} (hΘ : Θ ρ.region = some τR)
    (hT : TypeAt DD τR ρ.path τρ) (hok : DeclOK DD Θ) {J : Judg} (D : HasType DD FD Θ J)
    (hL : L ∉ batoms J.e) (hI : ∀ q, (⟨L, q⟩ : Loc) ∈ J.N → FamPos DD ρ τρ q)
    (hcl : (∃ q, (⟨L, q⟩ : Loc) ∈ J.N) → (⟨L, ρ⟩ : Loc) ∈ J.N) :
    (∀ q, (⟨L, q⟩ : Loc) ∈ J.N' → (⟨L, q⟩ : Loc) ∈ J.N) ∧
      ((∃ q, (⟨L, q⟩ : Loc) ∈ J.N') → (⟨L, ρ⟩ : Loc) ∈ J.N') :=
  fam_disch_aux hΘ hT hok D hL hI hcl

/-! ### The pending set only shrinks -/

theorem loc_eta_atom {m : Loc} {L : Atom} (h : m.atom = L) : m = ⟨L, m.pos⟩ := by
  cases m; simp_all

/-- `n_sub`, both judgments. -/
theorem n_sub_aux (hok : DeclOK DD Θ) {J : Judg} (D : HasType DD FD Θ J) :
    (batoms J.e).Nodup → J.N' ⊆ J.N := by
  refine HasType.rec
    (motive_1 := fun J _ => (batoms J.e).Nodup → J.N' ⊆ J.N)
    (motive_2 := fun J _ => (pbatoms J.pat).Nodup → J.N' ⊆ J.N)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros; exact fun _ h => h
  case tLoc => intros; exact fun _ h => h
  case tLet =>
    intro Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hnd
    rw [batoms_letE] at hnd
    exact (ih₂ (hnd.sublist (List.sublist_append_right _ _))).trans
      (ih₁ (hnd.sublist (List.sublist_append_left _ _)))
  case tCase =>
    intro Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hnd
    have h0 := first_clause (case_nonempty hok Dv hc)
    rw [batoms_case] at hnd
    exact ihp ⟨0, h0⟩ (hnd.sublist (sublist_flatMap_of_mem pbatoms (List.getElem_mem h0)))
  case tStart =>
    intro Γ Sg C A N U A'' N'' U' L R₀ τ e t hA hτ hfresh hN'' hres D ih hnd
    rw [batoms_letloc] at hnd
    obtain ⟨hL, hnd⟩ := List.nodup_cons.1 hnd
    obtain ⟨-, c⟩ := fam_disch (L := L) (ρ := ⟨R₀, []⟩) (τρ := τ) hτ (TypeAt.nil τ) hok D hL
      (fun q h => by
        rcases h with h | ⟨-, hr, τ', hτ', hp⟩
        · exact absurd ⟨_, h, rfl⟩ hfresh.2.2.2.2.1
        · rw [hτ] at hτ'; cases hτ'
          exact ⟨hr, q.path, (List.nil_append _).symm, hp⟩)
      (fun _ => Or.inr ⟨rfl, rfl, τ, hτ, PathOf.nil τ⟩)
    intro m hm
    rcases ih hnd hm with h | h
    · exact h
    · rw [loc_eta_atom h.1] at hm
      exact absurd (c ⟨_, hm⟩) hN''
  case tAdvTags =>
    intro Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hnd
    rw [batoms_letloc] at hnd
    obtain ⟨hL, hnd⟩ := List.nodup_cons.1 hnd
    obtain ⟨-, c⟩ := fam_disch (L := L) (ρ := ρ) hR hτp hok D hL
      (fun q h => by
        rcases h.1 with h | ⟨-, hr, τR', τp', πc, hR', hτp', hp, hqp⟩
        · exact absurd ⟨_, h, rfl⟩ hfresh.2.2.2.2.1
        · rw [hR] at hR'; cases hR'
          obtain rfl := typeAt_functional hτp hτp'
          exact ⟨hr, πc, hqp, hp⟩)
      (fun _ => ⟨Or.inr ⟨rfl, rfl, τR, τp, [], hR, hτp, PathOf.nil τp, (List.append_nil _).symm⟩,
        fun hx => by
          obtain ⟨-, -, κ, π', -, -, hx⟩ := hx
          have := congrArg List.length hx
          simp at this⟩)
    intro m hm
    rcases (ih hnd hm).1 with h | h
    · exact h
    · rw [loc_eta_atom h.1] at hm
      exact absurd (c ⟨_, hm⟩) hN''
  case tAdvField =>
    intro Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hnd
    rw [batoms_letloc] at hnd
    obtain ⟨hL, hnd⟩ := List.nodup_cons.1 hnd
    obtain ⟨τR, hΘ, hp⟩ := aobs_regPath hA
    obtain ⟨τρ, hT⟩ := typeAt_of_pathOf hp
    obtain ⟨-, c⟩ := fam_disch (L := L) (ρ := ρ) hΘ hT hok D hL
      (fun q h => by
        rcases h with h | h
        · exact absurd ⟨_, h, rfl⟩ hfresh.2.2.2.2.1
        · rw [Set.mem_singleton_iff] at h
          have hq : q = ρ := congrArg Loc.pos h
          subst hq
          exact ⟨rfl, [], (List.append_nil _).symm, PathOf.nil τρ⟩)
      (fun _ => Or.inr rfl)
    intro m hm
    rcases ih hnd hm with h | h
    · exact h
    · rw [Set.mem_singleton_iff] at h; subst h
      exact absurd (c ⟨_, hm⟩) hN''
  case tAfter =>
    intro Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hnd
    rw [batoms_letloc] at hnd
    obtain ⟨hL, hnd⟩ := List.nodup_cons.1 hnd
    obtain ⟨-, c⟩ := fam_disch (L := L) (ρ := ρ) hR hτ' hok D hL
      (fun q h => by
        rcases h with h | ⟨-, hr, τR', τp', πc, hR', hτp', hp, hqp⟩
        · exact absurd ⟨_, h, rfl⟩ hfresh.2.2.2.2.1
        · rw [hR] at hR'; cases hR'
          obtain rfl := typeAt_functional hτ' hτp'
          exact ⟨hr, πc, hqp, hp⟩)
      (fun _ => Or.inr ⟨rfl, rfl, τR, τ', [], hR, hτ', PathOf.nil τ', (List.append_nil _).symm⟩)
    intro m hm
    rcases ih hnd hm with h | h
    · exact h
    · rw [loc_eta_atom h.1] at hm
      exact absurd (c ⟨_, hm⟩) hN''
  case tData =>
    intro Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs _
    exact fun m hm => hm.1.1.1
  case tApp =>
    intro Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ih _
    exact fun m hm => hm.1
  case tRegion =>
    intro Γ Sg C A N U A'' N' U' R' τ e t hfresh D hne hty ih hnd
    rw [batoms_letregion] at hnd
    exact ih hnd
  case tPat =>
    intro τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hnd
    rw [pbatoms_mk] at hnd
    exact ih (hnd.sublist (List.sublist_append_right _ _))

/-- The output pending set of a derivation is contained in its input pending
set: every `letloc`'s family leaves `N` within its scope (`L^ρ ∉ N''` and
`fam_disch`), and no other rule adds to `N`. Hypotheses: `hok` excludes
zero-clause T-Case nodes; `hnd`, binder uniqueness of atoms
(def:singlybound), makes every `letloc`'s atom unbound in its body. -/
theorem n_sub (hok : DeclOK DD Θ) {J : Judg} (D : HasType DD FD Θ J) (hnd : (batoms J.e).Nodup) :
    J.N' ⊆ J.N :=
  n_sub_aux hok D hnd

end SoCal.Legacy

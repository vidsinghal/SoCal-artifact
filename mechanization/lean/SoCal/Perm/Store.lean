/-
Name permutations, part 2 (thm:equivariance): the store model, the value
traversal and configuration well-formedness are equivariant.

A permutation acts on a store by renaming the regions of its addresses
(`π.store`), and on the name-keyed maps by pushforward (`SoCal.Perm.Basic`).
Every predicate of `SoCal.Store`, `SoCal.Envs`, `SoCal.ConfigWF` and
`SinglyBound` is transported here, in the form `P (π data) ↔ P data`.

`memberReads` (def:memberreadset) reads the read set of a traversal chosen by
`Classical.choice`; it is equivariant only where that traversal is unique
(lem:vwf-fun (1): `WfDecl` and a write-once store), so clause 5(c) and
`StoreWF` are transported under those two hypotheses, which `WfInv` supplies.
-/
import SoCal.Perm.Basic
import SoCal.Results.VWFFun

namespace SoCal

namespace NamePerm

namespace Store

/-- Two `Classical.choose`s over one predicate agree. -/
theorem choose_congr {α : Sort _} {p q : α → Prop} (hpq : ∀ a, p a ↔ q a) (hp : ∃ a, p a)
    (hq : ∃ a, q a) : Classical.choose hp = Classical.choose hq := by
  have : p = q := funext fun a => propext (hpq a)
  subst this; rfl

theorem choose2_congr {α β : Sort _} {p q : α → β → Prop} (hpq : ∀ a b, p a b ↔ q a b)
    (hp : ∃ a b, p a b) (hq : ∃ a b, q a b) :
    Classical.choose (Classical.choose_spec hp) = Classical.choose (Classical.choose_spec hq) := by
  have : p = q := funext fun a => funext fun b => propext (hpq a b)
  subst this; rfl

theorem choose3_congr {α β γ : Sort _} {p q : α → β → γ → Prop} (hpq : ∀ a b c, p a b c ↔ q a b c)
    (hp : ∃ a b c, p a b c) (hq : ∃ a b c, q a b c) :
    Classical.choose (Classical.choose_spec (Classical.choose_spec hp)) =
      Classical.choose (Classical.choose_spec (Classical.choose_spec hq)) := by
  have : p = q := funext fun a => funext fun b => funext fun c => propext (hpq a b c)
  subst this; rfl

theorem forall4_eq {α β γ δ : Sort _} {a : α} {b : β} {c : γ} {d : δ} {P : α → β → γ → δ → Prop} :
    (∀ w x y z, a = w → b = x → c = y → d = z → P w x y z) ↔ P a b c d :=
  ⟨fun h => h _ _ _ _ rfl rfl rfl rfl, fun h _ _ _ _ e₁ e₂ e₃ e₄ => e₁ ▸ e₂ ▸ e₃ ▸ e₄ ▸ h⟩

end Store

variable (π : NamePerm)

/-! ### Addresses and surjectivity -/

@[local simp] private theorem addr_pos (a : Addr) : (π.addr a).pos = π.pos a.pos := rfl
@[local simp] private theorem addr_idx (a : Addr) : (π.addr a).idx = a.idx := rfl
@[local simp] private theorem symm_addr (a : Addr) : π.symm.addr (π.addr a) = a := by
  cases a; simp only [addr, symm_pos]
@[local simp] private theorem addr_symm (a : Addr) : π.addr (π.symm.addr a) = a := by
  cases a; simp only [addr, pos_symm]
private theorem addr_injective : Function.Injective π.addr := fun a b h => by
  simpa using congrArg π.symm.addr h
@[local simp] private theorem addr_inj {a b : Addr} : π.addr a = π.addr b ↔ a = b := π.addr_injective.eq_iff
@[local simp] private theorem addr_mk (ρ : Pos) (i : ℕ) : (⟨π.pos ρ, i⟩ : Addr) = π.addr ⟨ρ, i⟩ := rfl

private theorem pos_surjective : Function.Surjective π.pos := fun ρ => ⟨π.symm.pos ρ, by simp⟩
private theorem loc_surjective : Function.Surjective π.loc := fun l => ⟨π.symm.loc l, by simp⟩
private theorem addr_surjective : Function.Surjective π.addr := fun a => ⟨π.symm.addr a, by simp⟩
private theorem a_surjective : Function.Surjective π.a := π.a.surjective
private theorem r_surjective : Function.Surjective π.r := π.r.surjective

@[local simp] private theorem pos_mk (R : Region) (p : Path) : (⟨π.r R, p⟩ : Pos) = π.pos ⟨R, p⟩ := rfl
@[local simp] private theorem loc_mk (L : Atom) (ρ : Pos) : (⟨π.a L, π.pos ρ⟩ : Loc) = π.loc ⟨L, ρ⟩ := rfl

@[local simp] private theorem symm_obs' (o : Obs) : π.obs (π.symm.obs o) = o := by
  simpa using π.symm.symm_obs o

/-! ### The store's derived view -/

private theorem store_getElem? (S : Store) (n : ℕ) :
    (π.store S)[n]? = (S[n]?).map fun e => (π.addr e.1, e.2) := by
  simp [store]

@[simp] theorem holds_iff {S : Store} {ρ : Pos} {i : ℕ} {K : Con} :
    Holds (π.store S) (π.pos ρ) i K ↔ Holds S ρ i K := by
  unfold Holds
  refine exists_congr fun n => ?_
  rw [store_getElem?]
  cases S[n]? with
  | none => simp
  | some e =>
    obtain ⟨⟨ρ', i'⟩, K'⟩ := e
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, addr_mk, addr_inj]

@[simp] theorem stamp_iff {S : Store} {a : Addr} {n : ℕ} :
    Stamp (π.store S) (π.addr a) n ↔ Stamp S a n := by
  unfold Stamp
  refine exists_congr fun K => ?_
  rw [store_getElem?]
  cases S[n]? with
  | none => simp
  | some e => simp [Prod.ext_iff]

@[simp] theorem mem_addrs {S : Store} {a : Addr} : π.addr a ∈ (π.store S).addrs ↔ a ∈ S.addrs := by
  simp [Store.addrs, store]

@[simp] theorem domAt_eq (S : Store) (ρ : Pos) : (π.store S).domAt (π.pos ρ) = S.domAt ρ := by
  ext i; exact π.mem_addrs (a := ⟨ρ, i⟩)

@[simp] theorem mem_domAt {S : Store} {ρ : Pos} {i : ℕ} :
    i ∈ (π.store S).domAt (π.pos ρ) ↔ i ∈ S.domAt ρ := by rw [domAt_eq]

@[simp] theorem maxIdx_eq (S : Store) (ρ : Pos) : (π.store S).maxIdx (π.pos ρ) = S.maxIdx ρ := by
  unfold Store.maxIdx store
  rw [List.filterMap_map]
  congr 2
  funext e
  simp

theorem writeOnce_iff {S : Store} : WriteOnce (π.store S) ↔ WriteOnce S := by
  unfold WriteOnce store
  rw [List.map_map]
  have : (Prod.fst ∘ fun e : Event => (π.addr e.1, e.2)) = π.addr ∘ Prod.fst := rfl
  rw [this, ← List.map_map]
  exact List.nodup_map_iff π.addr_injective

theorem writeLog_iff {W : Set Pos} {S : Store} :
    WriteLog W (π.store S) ↔ WriteLog (π.pos ⁻¹' W) S := by
  unfold WriteLog
  rw [← WriteOnce, ← WriteOnce, writeOnce_iff]
  simp only [store, List.forall_mem_map, addr_pos, Set.mem_preimage]

/-! ### The value traversal -/

/-- A traversal over `S` at `ρ` is one over `π S` at `π ρ`, read for read. -/
def vwf {DD : Decls} {S : Store} : {ρ : Pos} → {c : Cursor} → {τ : Ty} → {c' : Cursor} →
    VWF DD S ρ c τ c' → VWF DD (π.store S) (π.pos ρ) c τ c'
  | _, _, _, _, .data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self =>
    .data (π.pos ρ) i CF τ K τs m p d cj g f hc ((π.holds_iff).2 hread) hK hm hp hd₀ hcj
      (fun j => vwf (fac j)) hd hf₀ (fun k => vwf (self k))

@[simp] theorem vwf_iff {DD : Decls} {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor} :
    Nonempty (VWF DD (π.store S) (π.pos ρ) c τ c') ↔ Nonempty (VWF DD S ρ c τ c') := by
  constructor
  · rintro ⟨D⟩
    have := π.symm.vwf D
    rw [symm_store, symm_pos] at this
    exact ⟨this⟩
  · rintro ⟨D⟩; exact ⟨π.vwf D⟩

theorem vwf_reads {DD : Decls} {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (D : VWF DD S ρ c τ c') : (π.vwf D).reads = π.addr '' D.reads := by
  induction D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self ihfac ihself =>
    simp only [vwf, VWF.reads, Set.image_union, Set.image_iUnion, Set.image_singleton]
    congr 1
    · congr 1
      exact congrArg _ (funext ihfac)
    · exact congrArg _ (funext ihself)

theorem vwf_rootCell {DD : Decls} {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (D : VWF DD S ρ c τ c') : (π.vwf D).rootCell DD = π.addr (D.rootCell DD) := rfl

/-- The action on a traversal node. -/
def vwfNode {DD : Decls} {S : Store} (x : Σ ρ c τ c', VWF DD S ρ c τ c') :
    Σ ρ c τ c', VWF DD (π.store S) ρ c τ c' :=
  ⟨π.pos x.1, x.2.1, x.2.2.1, x.2.2.2.1, π.vwf x.2.2.2.2⟩

theorem vwf_subDeriv {DD : Decls} {S : Store} {x y : Σ ρ c τ c', VWF DD S ρ c τ c'}
    (h : VWF.SubDeriv DD x y) : VWF.SubDeriv DD (π.vwfNode x) (π.vwfNode y) := by
  induction h with
  | refl => exact .refl _
  | fac ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self j _ ih =>
    exact VWF.SubDeriv.fac _ (π.pos ρ) i CF τ K τs m p d cj g f hc _ hK hm hp hd₀ hcj _ hd hf₀ _ j ih
  | self ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self k _ ih =>
    exact VWF.SubDeriv.self _ (π.pos ρ) i CF τ K τs m p d cj g f hc _ hK hm hp hd₀ hcj _ hd hf₀ _ k ih


/-! ### Finiteness under a bijection -/

theorem Store.finite_comp_iff {α : Type} (f g : α → α) (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x)
    (P : α → Prop) : {x | P (g x)}.Finite ↔ {x | P x}.Finite := by
  have : {x | P (g x)} = f '' {x | P x} := by
    ext x; constructor
    · intro h; exact ⟨g x, h, fg x⟩
    · rintro ⟨y, hy, rfl⟩; simpa [Set.mem_setOf_eq, gf] using hy
  rw [this, Set.finite_image_iff]
  intro a _ b _ h; simpa [gf] using congrArg g h

theorem locSet_finite_iff {X : LocSet} : (π.locSet X).Finite ↔ X.Finite :=
  Store.finite_comp_iff π.loc π.symm.loc π.symm_loc π.loc_symm (· ∈ X)

theorem mapFinite_menv_iff {M : MEnv} : MapFinite (π.menv M) ↔ MapFinite M :=
  Store.finite_comp_iff π.loc π.symm.loc π.symm_loc π.loc_symm (fun l => (M l).isSome)

theorem mapFinite_cenv_iff {C : CEnv} : MapFinite (π.cenv C) ↔ MapFinite C := by
  unfold MapFinite cenv
  simp only [Option.isSome_map]
  exact Store.finite_comp_iff π.loc π.symm.loc π.symm_loc π.loc_symm (fun l => (C l).isSome)

theorem mapFinite_aenv_iff {A : AEnv} : MapFinite (π.aenv A) ↔ MapFinite A := by
  unfold MapFinite aenv
  simp only [Option.isSome_map]
  exact Store.finite_comp_iff π.r π.r.symm π.r.symm_apply_apply π.r.apply_symm_apply
    (fun R => (A R).isSome)

theorem theta_finite_iff {Θ : Theta} : (π.theta Θ).Finite ↔ Θ.Finite :=
  Store.finite_comp_iff π.r π.r.symm π.r.symm_apply_apply π.r.apply_symm_apply
    (fun R => (Θ R).isSome)

/-! ### Resolution through `M` -/

@[local simp] private theorem menv_mk (M : MEnv) (L : Atom) (R : Region) (p : Path) :
    π.menv M ⟨π.a L, ⟨π.r R, p⟩⟩ = M ⟨L, ⟨R, p⟩⟩ := π.menv_apply M ⟨L, ⟨R, p⟩⟩

variable {DD : Decls} {Θ : Theta}

@[simp] theorem mres_iff {M : MEnv} {l : Loc} {c : Cursor} :
    MRes DD (π.theta Θ) (π.menv M) (π.loc l) c ↔ MRes DD Θ M l c := by
  simp only [MRes, loc_atom, loc_pos, pos_region, pos_path, menv_mk, theta_apply]

@[simp] theorem mdef_iff {M : MEnv} {l : Loc} :
    MDef DD (π.theta Θ) (π.menv M) (π.loc l) ↔ MDef DD Θ M l := by
  simp only [MDef, mres_iff]

@[simp] theorem mget_eq (M : MEnv) (l : Loc) :
    MGet DD (π.theta Θ) (π.menv M) (π.loc l) = MGet DD Θ M l := by
  unfold MGet
  by_cases h : ∃ c, MRes DD Θ M l c
  · have h' : ∃ c, MRes DD (π.theta Θ) (π.menv M) (π.loc l) c := by simpa using h
    rw [dif_pos h, dif_pos h']
    exact Store.choose_congr (fun c => π.mres_iff) h' h
  · have h' : ¬ ∃ c, MRes DD (π.theta Θ) (π.menv M) (π.loc l) c := by simpa using h
    rw [dif_neg h, dif_neg h']

@[simp] theorem mem_allocPos_iff {M : MEnv} {ρ : Pos} :
    π.pos ρ ∈ AllocPos DD (π.theta Θ) (π.menv M) ↔ ρ ∈ AllocPos DD Θ M := by
  simp only [AllocPos, Set.mem_setOf_eq]
  constructor
  · rintro ⟨Lx, h⟩
    obtain ⟨L, rfl⟩ := π.a_surjective Lx
    exact ⟨L, by simpa [loc_mk] using h⟩
  · rintro ⟨L, h⟩
    exact ⟨π.a L, by rw [loc_mk, mdef_iff]; exact h⟩

theorem allocPos_preimage (M : MEnv) :
    π.pos ⁻¹' AllocPos DD (π.theta Θ) (π.menv M) = AllocPos DD Θ M := by
  ext ρ; exact π.mem_allocPos_iff

@[simp] theorem regPath_iff {R : Region} {p : Path} :
    RegPath DD (π.theta Θ) (π.r R) p ↔ RegPath DD Θ R p := by
  simp only [RegPath, theta_apply]

@[simp] theorem posTy_iff {ρ : Pos} {τ : Ty} :
    PosTy DD (π.theta Θ) (π.pos ρ) τ ↔ PosTy DD Θ ρ τ := by
  simp only [PosTy, pos_region, pos_path, theta_apply]

@[local simp] private theorem astate_unstarted : π.astate .unstarted = .unstarted := rfl
@[local simp] private theorem astate_started (F : Path → Option Atom) :
    π.astate (.started F) = .started fun p => (F p).map π.a := rfl

private theorem astate_eq_started {s : AState} {F : Path → Option Atom} :
    π.astate s = .started F ↔ ∃ F₀, s = .started F₀ ∧ F = fun p => (F₀ p).map π.a := by
  cases s with
  | unstarted => simp [astate]
  | started F₀ =>
    simp only [astate_started, AState.started.injEq, exists_eq_left']
    exact eq_comm

@[simp] theorem aobs_iff {A : AEnv} {ρ : Pos} {o : Obs} :
    AObs DD (π.theta Θ) (π.aenv A) (π.pos ρ) (π.obs o) ↔ AObs DD Θ A ρ o := by
  simp only [AObs, pos_region, pos_path, regPath_iff, aenv_apply]
  refine and_congr_right fun _ => or_congr ?_ ?_
  · cases o <;> cases h : A ρ.region <;> simp [obs]
    rename_i s; cases s <;> simp [astate]
  · constructor
    · rintro ⟨F, L, hA, hF, ho⟩
      obtain ⟨s, hs, hsF⟩ := Option.map_eq_some_iff.1 hA
      obtain ⟨F₀, rfl, rfl⟩ := π.astate_eq_started.1 hsF
      obtain ⟨L₀, hL₀, rfl⟩ := Option.map_eq_some_iff.1 hF
      refine ⟨F₀, L₀, hs, hL₀, ?_⟩
      cases o with
      | phi => simp [obs] at ho
      | loc l => simpa [obs, loc_mk] using ho
    · rintro ⟨F, L, hA, hF, rfl⟩
      exact ⟨_, π.a L, by rw [hA]; rfl, by simp [hF], rfl⟩

theorem aobs_loc_iff {A : AEnv} {ρ : Pos} {E : Loc} :
    AObs DD (π.theta Θ) (π.aenv A) (π.pos ρ) (.loc (π.loc E)) ↔ AObs DD Θ A ρ (.loc E) :=
  π.aobs_iff (o := .loc E)

/-! ### The sort conditions -/

theorem aenvWF_iff {A : AEnv} : AEnv.WF DD (π.theta Θ) (π.aenv A) ↔ AEnv.WF DD Θ A := by
  unfold AEnv.WF
  constructor
  · intro h R F hA
    obtain ⟨τ, hτ, hF⟩ := h (π.r R) (fun p => (F p).map π.a) (by simp [hA])
    exact ⟨τ, by simpa using hτ, fun p => by simpa using hF p⟩
  · intro h R' F' hA
    obtain ⟨R, rfl⟩ := π.r_surjective R'
    rw [aenv_apply] at hA
    obtain ⟨s, hs, hsF⟩ := Option.map_eq_some_iff.1 hA
    obtain ⟨F₀, rfl, rfl⟩ := π.astate_eq_started.1 hsF
    obtain ⟨τ, hτ, hF⟩ := h R F₀ hs
    exact ⟨τ, by simpa using hτ, fun p => by simpa using hF p⟩

theorem menvWF_iff {M : MEnv} : MEnv.WF DD (π.theta Θ) (π.menv M) ↔ MEnv.WF DD Θ M := by
  unfold MEnv.WF
  refine and_congr π.mapFinite_menv_iff (and_congr ?_ ?_)
  · constructor
    · intro h l c hM
      simpa using h (π.loc l) c (by simpa using hM)
    · intro h l' c hM
      obtain ⟨l, rfl⟩ := π.loc_surjective l'
      simpa using h l c (by simpa using hM)
  · constructor
    · intro h l₁ l₂ h₁ h₂ ha
      exact π.loc_injective (h _ _ (by simpa using h₁) (by simpa using h₂) (by simp [ha]))
    · intro h l₁' l₂' h₁ h₂ ha
      obtain ⟨l₁, rfl⟩ := π.loc_surjective l₁'
      obtain ⟨l₂, rfl⟩ := π.loc_surjective l₂'
      simp only [menv_apply, loc_atom, EmbeddingLike.apply_eq_iff_eq] at h₁ h₂ ha
      rw [h l₁ l₂ h₁ h₂ ha]


/-! ### Positions below a permuted position -/

@[local simp] private theorem vwf_child_iff {S : Store} {ρ : Pos} {κ : Key} {c : Cursor} {τ : Ty} {c' : Cursor} :
    Nonempty (VWF DD (π.store S) ((π.pos ρ).child κ) c τ c') ↔
      Nonempty (VWF DD S (ρ.child κ) c τ c') := π.vwf_iff (ρ := ρ.child κ)

@[local simp] private theorem domAt_extend (S : Store) (ρ : Pos) (p : Path) :
    (π.store S).domAt ((π.pos ρ).extend p) = S.domAt (ρ.extend p) := π.domAt_eq S (ρ.extend p)

@[local simp] private theorem stamp_extend_iff {S : Store} {ρ : Pos} {p : Path} {i n : ℕ} :
    Stamp (π.store S) ⟨(π.pos ρ).extend p, i⟩ n ↔ Stamp S ⟨ρ.extend p, i⟩ n :=
  π.stamp_iff (a := ⟨ρ.extend p, i⟩)

@[local simp] private theorem loc_extend (L : Atom) (ρ : Pos) (p : Path) :
    (⟨π.a L, (π.pos ρ).extend p⟩ : Loc) = π.loc ⟨L, ρ.extend p⟩ := rfl

/-! ### The functions read by choice -/

@[simp] theorem endOf_eq (S : Store) (M : MEnv) (l : Loc) :
    endOf DD (π.theta Θ) (π.store S) (π.menv M) (π.loc l) = endOf DD Θ S M l := by
  unfold endOf
  have hpq : ∀ τ c', (PosTy DD (π.theta Θ) (π.loc l).pos τ ∧
      Nonempty (VWF DD (π.store S) (π.loc l).pos (MGet DD (π.theta Θ) (π.menv M) (π.loc l)) τ c')) ↔
      (PosTy DD Θ l.pos τ ∧ Nonempty (VWF DD S l.pos (MGet DD Θ M l) τ c')) := by
    intro τ c'; simp only [loc_pos, posTy_iff, mget_eq, vwf_iff]
  by_cases h : ∃ τ c', PosTy DD Θ l.pos τ ∧ Nonempty (VWF DD S l.pos (MGet DD Θ M l) τ c')
  · have h' : ∃ τ c', PosTy DD (π.theta Θ) (π.loc l).pos τ ∧
        Nonempty (VWF DD (π.store S) (π.loc l).pos (MGet DD (π.theta Θ) (π.menv M) (π.loc l)) τ c') := by
      simpa only [hpq] using h
    rw [dif_pos h, dif_pos h']
    exact Store.choose2_congr hpq h' h
  · have h' : ¬ ∃ τ c', PosTy DD (π.theta Θ) (π.loc l).pos τ ∧
        Nonempty (VWF DD (π.store S) (π.loc l).pos (MGet DD (π.theta Θ) (π.menv M) (π.loc l)) τ c') := by
      simpa only [hpq] using h
    rw [dif_neg h, dif_neg h']

/-- `reads(L_u)` is the read set of any traversal from `M(L_u)` at its
position's type, under write-once (lem:vwf-fun (1)). -/
theorem Store.memberReads_eq (hwf : WfDecl DD) {S : Store} (hS : WriteOnce S) {M : MEnv} {l : Loc}
    {c : Cursor} (hc : MGet DD Θ M l = c) {τ : Ty} (hτ : PosTy DD Θ l.pos τ) {g : Cursor}
    (D : VWF DD S l.pos c τ g) : memberReads DD Θ S M l = D.reads := by
  subst hc
  have h : ∃ τ c', PosTy DD Θ l.pos τ ∧ Nonempty (VWF DD S l.pos (MGet DD Θ M l) τ c') :=
    ⟨τ, g, hτ, ⟨D⟩⟩
  have key : ∀ (τ₀ : Ty) (c₀ : Cursor) (D₀ : VWF DD S l.pos (MGet DD Θ M l) τ₀ c₀),
      PosTy DD Θ l.pos τ₀ → D₀.reads = D.reads := by
    intro τ₀ c₀ D₀ h₀
    obtain ⟨τR, hR, h₁⟩ := h₀
    obtain ⟨τR', hR', h₂⟩ := hτ
    rw [hR] at hR'; cases hR'
    obtain rfl := h₁.functional h₂
    obtain ⟨rfl, hh⟩ := VWF.unique hwf hS D₀ D
    cases hh; rfl
  simp only [memberReads, dif_pos h]
  exact key _ _ _ (Classical.choose_spec (Classical.choose_spec h)).1

theorem memberReads_eq (hwf : WfDecl DD) {S : Store} (hS : WriteOnce S) (M : MEnv) (l : Loc) :
    memberReads DD (π.theta Θ) (π.store S) (π.menv M) (π.loc l) =
      π.addr '' memberReads DD Θ S M l := by
  by_cases h : ∃ τ c', PosTy DD Θ l.pos τ ∧ Nonempty (VWF DD S l.pos (MGet DD Θ M l) τ c')
  · obtain ⟨τ, g, hτ, ⟨D⟩⟩ := h
    rw [Store.memberReads_eq hwf hS rfl hτ D,
      Store.memberReads_eq hwf ((π.writeOnce_iff).2 hS) (π.mget_eq M l) (by simpa using hτ) (π.vwf D)]
    exact π.vwf_reads D
  · have h' : ¬ ∃ τ c', PosTy DD (π.theta Θ) (π.loc l).pos τ ∧
        Nonempty (VWF DD (π.store S) (π.loc l).pos (MGet DD (π.theta Θ) (π.menv M) (π.loc l)) τ c') := by
      simpa using h
    simp only [memberReads, dif_neg h, dif_neg h', Set.image_empty]

@[simp] theorem front_eq (S : Store) (M : MEnv) (N : LocSet) (l : Loc) :
    front DD (π.theta Θ) (π.store S) (π.menv M) (π.locSet N) (π.loc l) = front DD Θ S M N l := by
  unfold front
  by_cases hM : ∃ c, MRes DD Θ M l c
  · have hM' : ∃ c, MRes DD (π.theta Θ) (π.menv M) (π.loc l) c := by simpa using hM
    have hc : Classical.choose hM' = Classical.choose hM :=
      Store.choose_congr (fun c => π.mres_iff) hM' hM
    rw [dif_pos hM, dif_pos hM']
    dsimp only
    have hpq : ∀ τR τ c', ((π.theta Θ) (π.loc l).pos.region = some τR ∧
        TypeAt DD τR (π.loc l).pos.path τ ∧
        Nonempty (VWF DD (π.store S) (π.loc l).pos (Classical.choose hM') τ c')) ↔
        (Θ l.pos.region = some τR ∧ TypeAt DD τR l.pos.path τ ∧
          Nonempty (VWF DD S l.pos (Classical.choose hM) τ c')) := by
      intro τR τ c'; rw [hc]; simp only [loc_pos, pos_region, theta_apply, pos_path, vwf_iff]
    by_cases h : l ∉ N ∧ ∃ τR τ c', Θ l.pos.region = some τR ∧ TypeAt DD τR l.pos.path τ ∧
        Nonempty (VWF DD S l.pos (Classical.choose hM) τ c')
    · have h' : π.loc l ∉ π.locSet N ∧ ∃ τR τ c', (π.theta Θ) (π.loc l).pos.region = some τR ∧
          TypeAt DD τR (π.loc l).pos.path τ ∧
          Nonempty (VWF DD (π.store S) (π.loc l).pos (Classical.choose hM') τ c') := by
        simp only [hpq, mem_locSet]; exact h
      rw [dif_pos h, dif_pos h']
      exact Store.choose3_congr hpq h'.2 h.2
    · have h' : ¬ (π.loc l ∉ π.locSet N ∧ ∃ τR τ c', (π.theta Θ) (π.loc l).pos.region = some τR ∧
          TypeAt DD τR (π.loc l).pos.path τ ∧
          Nonempty (VWF DD (π.store S) (π.loc l).pos (Classical.choose hM') τ c')) := by
        simp only [hpq, mem_locSet]; exact h
      rw [dif_neg h, dif_neg h', hc]
  · have hM' : ¬ ∃ c, MRes DD (π.theta Θ) (π.menv M) (π.loc l) c := by simpa using hM
    rw [dif_neg hM, dif_neg hM']

@[simp] theorem mfront_iff {S : Store} {M : MEnv} {N U : LocSet} {l : Loc} {c : Cursor} :
    MFront DD (π.theta Θ) (π.store S) (π.menv M) (π.locSet N) (π.locSet U) (π.loc l) c ↔
      MFront DD Θ S M N U l c := by
  simp only [MFront, mem_locSet, mget_eq, endOf_eq]

@[simp] theorem spans_iff {N : LocSet} {Lx : Atom} {ρ : Pos} :
    Spans DD (π.theta Θ) (π.locSet N) (π.a Lx) (π.pos ρ) ↔ Spans DD Θ N Lx ρ := by
  simp only [Spans, posTy_iff, loc_extend, mem_locSet]


/-! ### Location expressions and `C` -/

@[local simp] private theorem locExpr_symm (le : LocExpr) : π.locExpr (π.symm.locExpr le) = le := by
  simpa using π.symm.symm_locExpr le
private theorem locExpr_injective : Function.Injective π.locExpr := fun a b h => by
  simpa using congrArg π.symm.locExpr h
@[local simp] private theorem locExpr_inj {a b : LocExpr} : π.locExpr a = π.locExpr b ↔ a = b :=
  π.locExpr_injective.eq_iff
private theorem locExpr_surjective : Function.Surjective π.locExpr := fun le => ⟨π.symm.locExpr le, by simp⟩
@[local simp] private theorem lty_symm' (t : LTy) : π.lty (π.symm.lty t) = t := π.lty_symm t
private theorem lty_surjective : Function.Surjective π.lty := fun t => ⟨π.symm.lty t, by simp⟩

@[local simp] private theorem lty_mk (τ : Ty) (l : Loc) : (⟨τ, π.loc l⟩ : LTy) = π.lty ⟨τ, l⟩ := rfl
@[local simp] private theorem locExpr_start (R : Region) (τ : Ty) :
    LocExpr.start (π.r R) τ = π.locExpr (.start R τ) := rfl
@[local simp] private theorem locExpr_advTags (l : Loc) (K : Con) :
    LocExpr.advTags (π.loc l) K = π.locExpr (.advTags l K) := rfl
@[local simp] private theorem locExpr_after (t : LTy) : LocExpr.after (π.lty t) = π.locExpr (.after t) := rfl
@[local simp] private theorem locExpr_advField (l : Loc) (K : Con) (j : ℕ) (t : LTy) :
    LocExpr.advField (π.loc l) K j (π.lty t) = π.locExpr (.advField l K j t) := rfl

@[local simp] private theorem pred_locExpr (le : LocExpr) : (π.locExpr le).pred = le.pred.map π.loc := by
  cases le <;> rfl

@[local simp] private theorem isAdvField_iff (le : LocExpr) : (π.locExpr le).IsAdvField ↔ le.IsAdvField := by
  cases le <;> exact Iff.rfl

@[local simp] private theorem cenv_eq_some_iff {C : CEnv} {l : Loc} {le : LocExpr} :
    π.cenv C (π.loc l) = some (π.locExpr le) ↔ C l = some le := by
  rw [cenv_apply]
  cases C l <;> simp

@[simp] theorem inSources_iff {C : CEnv} {l : Loc} :
    InSources (π.cenv C) (π.loc l) ↔ InSources C l := by
  unfold InSources
  constructor
  · rintro ⟨l₁', le', h, hp⟩
    obtain ⟨l₁, rfl⟩ := π.loc_surjective l₁'
    obtain ⟨le, rfl⟩ := π.locExpr_surjective le'
    rw [cenv_eq_some_iff] at h
    rw [pred_locExpr] at hp
    obtain ⟨l₂, h₂, e⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨l₁, le, h, by rw [h₂, π.loc_injective e]⟩
  · rintro ⟨l₁, le, h, hp⟩
    exact ⟨π.loc l₁, π.locExpr le, by simpa using h, by simp [hp]⟩

@[simp] theorem inFieldLinks_iff {C : CEnv} {l : Loc} :
    InFieldLinks (π.cenv C) (π.loc l) ↔ InFieldLinks C l := by
  unfold InFieldLinks
  constructor
  · rintro ⟨le', h, hp⟩
    obtain ⟨le, rfl⟩ := π.locExpr_surjective le'
    exact ⟨le, by simpa using h, by simpa using hp⟩
  · rintro ⟨le, h, hp⟩
    exact ⟨π.locExpr le, by simpa using h, by simpa using hp⟩

private theorem cenv_advField_iff {C : CEnv} {l l' : Loc} {K : Con} {k : ℕ} :
    (∃ t', π.cenv C (π.loc l) = some (.advField (π.loc l') K k t')) ↔
      ∃ t, C l = some (.advField l' K k t) := by
  constructor
  · rintro ⟨t', h⟩
    obtain ⟨t, rfl⟩ := π.lty_surjective t'
    exact ⟨t, by simpa using h⟩
  · rintro ⟨t, h⟩; exact ⟨π.lty t, by simpa using h⟩

private theorem chainRoot_of {C : CEnv} {l l₀ : Loc} (h : ChainRoot C l l₀) :
    ChainRoot (π.cenv C) (π.loc l) (π.loc l₀) := by
  obtain ⟨hp, hf, k, ls, h0, hk, hs⟩ := h
  refine ⟨by simp [hp], by simpa using hf, k, fun i => π.a (ls i), by simp [h0], by simp [hk], ?_⟩
  intro i h1 h2
  obtain ⟨K, ki, t, ht⟩ := hs i h1 h2
  exact ⟨K, ki, π.lty t, by simpa using ht⟩

@[simp] theorem chainRoot_iff {C : CEnv} {l l₀ : Loc} :
    ChainRoot (π.cenv C) (π.loc l) (π.loc l₀) ↔ ChainRoot C l l₀ :=
  ⟨fun h => by simpa using π.symm.chainRoot_of h, π.chainRoot_of⟩

theorem posChain_iff {link' link : Loc → Loc → Prop}
    (hlink : ∀ l' l, link' (π.loc l') (π.loc l) ↔ link l' l) {ρ : Pos} {ls : List Atom} :
    PosChain link' (π.pos ρ) (ls.map π.a) ↔ PosChain link ρ ls := by
  unfold PosChain
  simp only [ne_eq, List.map_eq_nil_iff, List.length_map, List.getElem_map, loc_mk, hlink]

/-! ### Clauses 2 and 3: constraints realized, allocation well-formed -/

/-- The body of def:creal at one entry `l ↦ le`. -/
private def CRealAt (DD : Decls) (Θ : Theta) (S : Store) (M : MEnv) (l : Loc) (le : LocExpr) : Prop :=
    MDef DD Θ M l ∧ (∀ l', le.pred = some l' → MDef DD Θ M l') ∧
    (∀ R τ, le = .start R τ → l.pos.region = R ∧
      ∀ c, MRes DD Θ M l c → ∀ π n, c.rootAt π = some n → n = 0) ∧
    (∀ l' K, le = .advTags l' K → l'.pos = l.pos ∧
      ∀ c c', MRes DD Θ M l c → MRes DD Θ M l' c' → c = c'.tagNext) ∧
    (∀ t, le = .after t → t.loc.pos = l.pos ∧
      ∀ c c', MRes DD Θ M l c → MRes DD Θ M t.loc c' → Nonempty (VWF DD S l.pos c' t.ty c)) ∧
    (∀ l' K j t, le = .advField l' K j t → l'.pos = l.pos ∧
      ∀ c c', MRes DD Θ M l c → MRes DD Θ M l' c' →
        ∃ cK g, c'.proj [⟨K, j⟩] = some cK ∧ Nonempty (VWF DD S (l.pos.child ⟨K, j⟩) cK t.ty g) ∧
          c = c'.replace ⟨K, j⟩ g)

private theorem crealAt_iff {S : Store} {M : MEnv} {l : Loc} {le : LocExpr} :
    CRealAt DD (π.theta Θ) (π.store S) (π.menv M) (π.loc l) (π.locExpr le) ↔
      CRealAt DD Θ S M l le := by
  unfold CRealAt
  refine and_congr (π.mdef_iff) (and_congr ?_ ?_)
  · rw [pred_locExpr]
    cases le.pred <;> simp
  · cases le <;> simp [locExpr, -locExpr_start, -locExpr_advTags, -locExpr_after, -locExpr_advField,
      -lty_mk, Store.forall4_eq]

theorem creal_iff {S : Store} {C : CEnv} {M : MEnv} :
    CReal DD (π.theta Θ) (π.store S) (π.cenv C) (π.menv M) ↔ CReal DD Θ S C M := by
  show (∀ l le, _ → CRealAt DD _ _ _ l le) ↔ ∀ l le, _ → CRealAt DD _ _ _ l le
  constructor
  · intro h l le hC
    exact (π.crealAt_iff).1 (h _ _ (by simpa using hC))
  · intro h l' le' hC
    obtain ⟨l, rfl⟩ := π.loc_surjective l'
    obtain ⟨le, rfl⟩ := π.locExpr_surjective le'
    exact (π.crealAt_iff).2 (h l le (by simpa using hC))

@[local simp] private theorem aenv_eq_unstarted {A : AEnv} {R : Region} :
    π.aenv A (π.r R) = some .unstarted ↔ A R = some .unstarted := by
  rw [aenv_apply]
  cases h : A R with
  | none => simp
  | some s => cases s <;> simp

@[local simp] private theorem mem_positions {A : AEnv} {ρ : Pos} :
    π.pos ρ ∈ AEnv.positions DD (π.theta Θ) (π.aenv A) ↔ ρ ∈ AEnv.positions DD Θ A := by
  simp [AEnv.positions]

private theorem allocWF_of {S : Store} {M : MEnv} {A : AEnv} {N : LocSet} (h : AllocWF DD Θ S M A N) :
    AllocWF DD (π.theta Θ) (π.store S) (π.menv M) (π.aenv A) (π.locSet N) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · intro R' hA Lx' p hp
    obtain ⟨R, rfl⟩ := π.r_surjective R'
    obtain ⟨Lx, rfl⟩ := π.a_surjective Lx'
    simp only [aenv_eq_unstarted, regPath_iff] at hA hp
    simpa using h1 R hA Lx p hp
  · intro ρ' hρ E' hE
    obtain ⟨ρ, rfl⟩ := π.pos_surjective ρ'
    obtain ⟨E, rfl⟩ := π.loc_surjective E'
    rw [mem_positions] at hρ
    rw [aobs_loc_iff] at hE
    simpa using h2 ρ hρ E hE

theorem allocWF_iff {S : Store} {M : MEnv} {A : AEnv} {N : LocSet} :
    AllocWF DD (π.theta Θ) (π.store S) (π.menv M) (π.aenv A) (π.locSet N) ↔ AllocWF DD Θ S M A N :=
  ⟨fun h => by simpa using π.symm.allocWF_of h, π.allocWF_of⟩


/-! ### The clauses of def:storewf -/

section Clauses

variable {S : Store} {Sg N U : LocSet} {C : CEnv} {A : AEnv} {M : MEnv}

private theorem swfComplete_of (h : SWFComplete DD Θ Sg M S) :
    SWFComplete DD (π.theta Θ) (π.locSet Sg) (π.menv M) (π.store S) := by
  intro l' hl
  obtain ⟨l, rfl⟩ := π.loc_surjective l'
  rw [mem_locSet] at hl
  obtain ⟨h1, τ, c, c', h2, h3, h4⟩ := h l hl
  exact ⟨by simpa using h1, τ, c, c', by simpa using h2, by simpa using h3, by simpa using h4⟩

theorem swfComplete_iff :
    SWFComplete DD (π.theta Θ) (π.locSet Sg) (π.menv M) (π.store S) ↔ SWFComplete DD Θ Sg M S :=
  ⟨fun h => by simpa using π.symm.swfComplete_of h, π.swfComplete_of⟩

private theorem swfNursery_of (h : SWFNursery DD Θ N M S) :
    SWFNursery DD (π.theta Θ) (π.locSet N) (π.menv M) (π.store S) := by
  intro l' hl
  obtain ⟨l, rfl⟩ := π.loc_surjective l'
  rw [mem_locSet] at hl
  obtain ⟨c, h1, h2⟩ := h l hl
  exact ⟨c, by simpa using h1, by simpa using h2⟩

theorem swfNursery_iff :
    SWFNursery DD (π.theta Θ) (π.locSet N) (π.menv M) (π.store S) ↔ SWFNursery DD Θ N M S :=
  ⟨fun h => by simpa using π.symm.swfNursery_of h, π.swfNursery_of⟩

private theorem swfClaimsWalk_of (h : SWFClaimsWalk DD Θ Sg C A N U M S) :
    SWFClaimsWalk DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) := by
  intro l' hl
  obtain ⟨l, rfl⟩ := π.loc_surjective l'
  rw [mem_locSet] at hl
  obtain ⟨c, h1, h2, τ, cu, h3, h4⟩ := h l hl
  exact ⟨c, by simpa using h1, by simpa using h2, τ, cu, by simpa using h3, by simpa using h4⟩

theorem swfClaimsWalk_iff :
    SWFClaimsWalk DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) ↔ SWFClaimsWalk DD Θ Sg C A N U M S :=
  ⟨fun h => by simpa using π.symm.swfClaimsWalk_of h, π.swfClaimsWalk_of⟩

private theorem swfClaimsCover_of (h : SWFClaimsCover DD Θ Sg C A N U M S) :
    SWFClaimsCover DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) := by
  intro ρ' hρ i hi
  obtain ⟨ρ, rfl⟩ := π.pos_surjective ρ'
  rw [mem_allocPos_iff] at hρ
  rw [mem_domAt] at hi
  obtain ⟨lu, hlu, p, τ, h1, h2, h3, h4, h5⟩ := h ρ hρ i hi
  refine ⟨π.loc lu, by simpa using hlu, p, τ, by simpa using h1, h2, by rw [h3]; rfl,
    by simpa using h4, by simpa using h5⟩

theorem swfClaimsCover_iff :
    SWFClaimsCover DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) ↔ SWFClaimsCover DD Θ Sg C A N U M S :=
  ⟨fun h => by simpa using π.symm.swfClaimsCover_of h, π.swfClaimsCover_of⟩

theorem swfClaimsDisjoint_iff (hwf : WfDecl DD) (hS : WriteOnce S) :
    SWFClaimsDisjoint DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N)
      (π.locSet U) (π.menv M) (π.store S) ↔ SWFClaimsDisjoint DD Θ Sg C A N U M S := by
  unfold SWFClaimsDisjoint
  have key : ∀ l₁ l₂ : Loc,
      memberReads DD (π.theta Θ) (π.store S) (π.menv M) (π.loc l₁) ∩
        memberReads DD (π.theta Θ) (π.store S) (π.menv M) (π.loc l₂) = ∅ ↔
      memberReads DD Θ S M l₁ ∩ memberReads DD Θ S M l₂ = ∅ := by
    intro l₁ l₂
    rw [π.memberReads_eq hwf hS, π.memberReads_eq hwf hS,
      ← Set.image_inter π.addr_injective, Set.image_eq_empty]
  constructor
  · intro h l₁ h₁ l₂ h₂ hne
    exact (key l₁ l₂).1 (h _ (by simpa using h₁) _ (by simpa using h₂) (by simpa using hne))
  · intro h l₁' h₁ l₂' h₂ hne
    obtain ⟨l₁, rfl⟩ := π.loc_surjective l₁'
    obtain ⟨l₂, rfl⟩ := π.loc_surjective l₂'
    exact (key l₁ l₂).2 (h l₁ (by simpa using h₁) l₂ (by simpa using h₂) (by simpa using hne))

theorem Store.pair_map_iff {α β : Type} {f : α → β} (hf : Function.Injective f) {x y : Option α} {a b : α} :
    ({x.map f, y.map f} : Set (Option β)) = {some (f a), some (f b)} ↔
      ({x, y} : Set (Option α)) = {some a, some b} := by
  have hg : Function.Injective (Option.map f) := Option.map_injective hf
  rw [show ({some (f a), some (f b)} : Set (Option β)) = {(some a).map f, (some b).map f} from rfl,
    ← Set.image_pair, ← Set.image_pair]
  exact (Set.image_injective.2 hg).eq_iff

private theorem swfChains_of (h : SWFChains DD Θ Sg C A N U M S) :
    SWFChains DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlink : ∀ l' l, (fun l' l => ∃ K k t, π.cenv C l' = some (.advField l K k t))
      (π.loc l') (π.loc l) ↔ (fun l' l => ∃ K k t, C l' = some (.advField l K k t)) l' l := by
    intro l' l
    exact exists_congr fun K => exists_congr fun k => π.cenv_advField_iff
  refine ⟨?_, ?_, ?_⟩
  · intro Lx' Ly' ρ' hx hy hdx hdy
    obtain ⟨Lx, rfl⟩ := π.a_surjective Lx'
    obtain ⟨Ly, rfl⟩ := π.a_surjective Ly'
    obtain ⟨ρ, rfl⟩ := π.pos_surjective ρ'
    simp only [loc_mk, mem_locSet, mdef_iff, mget_eq] at hx hy hdx hdy ⊢
    rw [h1 Lx Ly ρ hx hy hdx hdy]
    constructor
    · rintro ⟨ls, hc, hs⟩
      refine ⟨ls.map π.a, (π.posChain_iff hlink).2 hc, ?_⟩
      rw [List.head?_map, List.getLast?_map]
      exact (Store.pair_map_iff π.a.injective).2 hs
    · rintro ⟨ls', hc, hs⟩
      have e : ls' = (ls'.map π.a.symm).map π.a := by simp
      rw [e] at hc hs
      refine ⟨ls'.map π.a.symm, (π.posChain_iff hlink).1 hc, ?_⟩
      rw [List.head?_map, List.getLast?_map] at hs
      exact (Store.pair_map_iff π.a.injective).1 hs
  · intro lx' hx l₁' l₂' le₁' le₂' e₁ e₂ p₁ p₂
    obtain ⟨lx, rfl⟩ := π.loc_surjective lx'
    obtain ⟨l₁, rfl⟩ := π.loc_surjective l₁'
    obtain ⟨l₂, rfl⟩ := π.loc_surjective l₂'
    obtain ⟨le₁, rfl⟩ := π.locExpr_surjective le₁'
    obtain ⟨le₂, rfl⟩ := π.locExpr_surjective le₂'
    rw [mem_locSet] at hx
    rw [cenv_eq_some_iff] at e₁ e₂
    rw [pred_locExpr, Option.map_eq_some_iff] at p₁ p₂
    obtain ⟨m₁, q₁, r₁⟩ := p₁
    obtain ⟨m₂, q₂, r₂⟩ := p₂
    rw [π.loc_inj] at r₁ r₂
    subst r₁ r₂
    rw [h2 _ hx l₁ l₂ le₁ le₂ e₁ e₂ q₁ q₂]
  · intro ρ' E' hE hN
    obtain ⟨ρ, rfl⟩ := π.pos_surjective ρ'
    obtain ⟨E, rfl⟩ := π.loc_surjective E'
    rw [aobs_loc_iff] at hE
    rw [mem_locSet] at hN
    rw [inSources_iff]
    exact h3 ρ E hE hN

theorem swfChains_iff :
    SWFChains DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) ↔ SWFChains DD Θ Sg C A N U M S :=
  ⟨fun h => by simpa using π.symm.swfChains_of h, π.swfChains_of⟩

private theorem swfEntryMax_of (h : SWFEntryMax DD Θ Sg C A N U M S) :
    SWFEntryMax DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) := by
  intro ρ' E' hE Lx' hN hd
  obtain ⟨ρ, rfl⟩ := π.pos_surjective ρ'
  obtain ⟨E, rfl⟩ := π.loc_surjective E'
  obtain ⟨Lx, rfl⟩ := π.a_surjective Lx'
  rw [aobs_loc_iff] at hE
  simp only [loc_mk, mem_locSet, mdef_iff, mget_eq] at hN hd ⊢
  exact h ρ E hE Lx hN hd

theorem swfEntryMax_iff :
    SWFEntryMax DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) ↔ SWFEntryMax DD Θ Sg C A N U M S :=
  ⟨fun h => by simpa using π.symm.swfEntryMax_of h, π.swfEntryMax_of⟩

/-- Clause 8 is read back through `π`: a traversal quantified over at the
source is pushed forward, so the direction needs no cast. -/
private theorem swfNodeOrder_back
    (h : SWFNodeOrder DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S)) : SWFNodeOrder DD Θ Sg C A N U M S := by
  intro lu hlu τ cu Du hP x hx a ha hne n₀ n h₀ h₁
  have h' := h (π.loc lu) (by simpa using hlu) τ cu
  rw [mget_eq] at h'
  have := h' (π.vwf Du) (by simpa using hP) (π.vwfNode x) (π.vwf_subDeriv hx) (π.addr a)
    (by rw [vwfNode, vwf_reads]; exact Set.mem_image_of_mem _ ha)
    (by rw [vwfNode, vwf_rootCell]; simpa using hne) n₀ n
    (by rw [vwfNode, vwf_rootCell, stamp_iff]; exact h₀) (by rw [stamp_iff]; exact h₁)
  exact this

theorem swfNodeOrder_iff :
    SWFNodeOrder DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) ↔ SWFNodeOrder DD Θ Sg C A N U M S :=
  ⟨π.swfNodeOrder_back, fun h => π.symm.swfNodeOrder_back (by simpa using h)⟩

private theorem swfCursorCut_of (h : SWFCursorCut DD Θ Sg C A N U M S) :
    SWFCursorCut DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) := by
  intro lx' hN hd τ p₁ p₂ hP h₁ h₂ hpre c hc i₁ hi₁ hlt₁ i₂ hi₂ hge₂ n₁ n₂ hs₁ hs₂
  obtain ⟨lx, rfl⟩ := π.loc_surjective lx'
  simp only [mem_locSet, mdef_iff, loc_pos, posTy_iff, mfront_iff, domAt_extend,
    stamp_extend_iff] at hN hd hP hc hi₁ hi₂ hs₁ hs₂
  exact h lx hN hd τ p₁ p₂ hP h₁ h₂ hpre c hc i₁ hi₁ hlt₁ i₂ hi₂ hge₂ n₁ n₂ hs₁ hs₂

theorem swfCursorCut_iff :
    SWFCursorCut DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) ↔ SWFCursorCut DD Θ Sg C A N U M S :=
  ⟨fun h => by simpa using π.symm.swfCursorCut_of h, π.swfCursorCut_of⟩

private theorem swfStraddler_of (h : SWFStraddler DD Θ Sg C A N U M S) :
    SWFStraddler DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) := by
  intro ρ' E' hE Lx' hN hs
  obtain ⟨ρ, rfl⟩ := π.pos_surjective ρ'
  obtain ⟨E, rfl⟩ := π.loc_surjective E'
  obtain ⟨Lx, rfl⟩ := π.a_surjective Lx'
  rw [aobs_loc_iff] at hE
  rw [spans_iff] at hs
  simp only [loc_mk, mem_locSet] at hN ⊢
  rw [chainRoot_iff]
  exact h ρ E hE Lx hN hs

theorem swfStraddler_iff :
    SWFStraddler DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) ↔ SWFStraddler DD Θ Sg C A N U M S :=
  ⟨fun h => by simpa using π.symm.swfStraddler_of h, π.swfStraddler_of⟩

private theorem swfMemberFront_of (h : SWFMemberFront DD Θ Sg C A N U M S) :
    SWFMemberFront DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) := by
  intro ρ' E' hE Lx' hN hd τ p hP hp c hc
  obtain ⟨ρ, rfl⟩ := π.pos_surjective ρ'
  obtain ⟨E, rfl⟩ := π.loc_surjective E'
  obtain ⟨Lx, rfl⟩ := π.a_surjective Lx'
  rw [aobs_loc_iff] at hE
  simp only [loc_mk, mem_locSet, mdef_iff, posTy_iff, mfront_iff] at hN hd hP hc
  rw [front_eq]
  exact h ρ E hE Lx hN hd τ p hP hp c hc

theorem swfMemberFront_iff :
    SWFMemberFront DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) ↔ SWFMemberFront DD Θ Sg C A N U M S :=
  ⟨fun h => by simpa using π.symm.swfMemberFront_of h, π.swfMemberFront_of⟩

private theorem swfNurseryCross_of (h : SWFNurseryCross DD Θ Sg C A N U M S) :
    SWFNurseryCross DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) := by
  intro Lx' Ly' ρ' hx hy hdx hdy τ p₁ p₂ hP h₁ h₂ hpre hlt
  obtain ⟨Lx, rfl⟩ := π.a_surjective Lx'
  obtain ⟨Ly, rfl⟩ := π.a_surjective Ly'
  obtain ⟨ρ, rfl⟩ := π.pos_surjective ρ'
  simp only [loc_mk, mem_locSet, mdef_iff, posTy_iff, mget_eq] at hx hy hdx hdy hP hlt ⊢
  exact h Lx Ly ρ hx hy hdx hdy τ p₁ p₂ hP h₁ h₂ hpre hlt

theorem swfNurseryCross_iff :
    SWFNurseryCross DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) ↔ SWFNurseryCross DD Θ Sg C A N U M S :=
  ⟨fun h => by simpa using π.symm.swfNurseryCross_of h, π.swfNurseryCross_of⟩

/-- `StoreWF`, under the hypotheses that make `reads(L_u)` a function of the
state (clause 5(c)): `WfDecl` and a write-once store. -/
theorem storeWF_iff (hwf : WfDecl DD) (hS : WriteOnce S) :
    StoreWF DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) ↔ StoreWF DD Θ Sg C A N U M S := by
  constructor
  · intro h
    exact ⟨π.swfComplete_iff.1 h.1, π.creal_iff.1 h.2, π.allocWF_iff.1 h.3, π.swfNursery_iff.1 h.4,
      π.swfClaimsWalk_iff.1 h.5, π.swfClaimsCover_iff.1 h.6, (π.swfClaimsDisjoint_iff hwf hS).1 h.7,
      π.swfChains_iff.1 h.8, π.swfEntryMax_iff.1 h.9, π.swfNodeOrder_iff.1 h.10,
      π.swfCursorCut_iff.1 h.11, π.swfStraddler_iff.1 h.12, π.swfMemberFront_iff.1 h.13,
      π.swfNurseryCross_iff.1 h.14⟩
  · intro h
    exact ⟨π.swfComplete_iff.2 h.1, π.creal_iff.2 h.2, π.allocWF_iff.2 h.3, π.swfNursery_iff.2 h.4,
      π.swfClaimsWalk_iff.2 h.5, π.swfClaimsCover_iff.2 h.6, (π.swfClaimsDisjoint_iff hwf hS).2 h.7,
      π.swfChains_iff.2 h.8, π.swfEntryMax_iff.2 h.9, π.swfNodeOrder_iff.2 h.10,
      π.swfCursorCut_iff.2 h.11, π.swfStraddler_iff.2 h.12, π.swfMemberFront_iff.2 h.13,
      π.swfNurseryCross_iff.2 h.14⟩

end Clauses


/-! ### Names read off terms -/

namespace Store

theorem val_locs (v : Val) : (π.val v).locs = v.locs.map π.loc := by cases v <;> rfl

theorem vals_locs (vs : List Val) : (vs.map π.val).flatMap Val.locs = (vs.flatMap Val.locs).map π.loc := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, List.flatMap_cons, List.map_append, val_locs, ih]

theorem locExpr_locs (le : LocExpr) : (π.locExpr le).locs = le.locs.map π.loc := by
  cases le <;> rfl
theorem locExpr_bareRegions (le : LocExpr) : (π.locExpr le).bareRegions = le.bareRegions.map π.r := by
  cases le <;> rfl
theorem locExpr_starts (le : LocExpr) :
    (π.locExpr le).starts = le.starts.map fun Rτ => (π.r Rτ.1, Rτ.2) := by
  cases le <;> rfl
theorem locExpr_ltys (le : LocExpr) : (π.locExpr le).ltys = le.ltys.map π.lty := by
  cases le <;> rfl

mutual
theorem expr_locs : ∀ e : Expr, (π.expr e).locs = e.locs.map π.loc
  | .val v => by simp [expr, Expr.locs, val_locs]
  | .app f ls vs => by simp [expr, Expr.locs, vals_locs]
  | .datacon K l vs => by simp [expr, Expr.locs, vals_locs]
  | .letE x t e₁ e₂ => by simp [expr, Expr.locs, expr_locs e₁, expr_locs e₂]
  | .letloc l le e => by simp [expr, Expr.locs, locExpr_locs, expr_locs e]
  | .letregion R τ e => by simp [expr, Expr.locs, expr_locs e]
  | .case v ps => by simp [expr, Expr.locs, val_locs, pats_locs ps]
theorem pats_locs : ∀ ps : List Pat, Pat.listLocs (π.pats ps) = (Pat.listLocs ps).map π.loc
  | [] => rfl
  | p :: ps => by simp [pats, Pat.listLocs, pat_locs p, pats_locs ps]
theorem pat_locs : ∀ p : Pat, (π.pat p).locs = p.locs.map π.loc
  | .mk K bs e => by simp [pat, Pat.locs, expr_locs e, Function.comp_def]
end

mutual
theorem expr_bareRegions : ∀ e : Expr, (π.expr e).bareRegions = e.bareRegions.map π.r
  | .val v => rfl
  | .app f ls vs => rfl
  | .datacon K l vs => rfl
  | .letE x t e₁ e₂ => by simp [expr, Expr.bareRegions, expr_bareRegions e₁, expr_bareRegions e₂]
  | .letloc l le e => by simp [expr, Expr.bareRegions, locExpr_bareRegions, expr_bareRegions e]
  | .letregion R τ e => by simp [expr, Expr.bareRegions, expr_bareRegions e]
  | .case v ps => by simp [expr, Expr.bareRegions, pats_bareRegions ps]
theorem pats_bareRegions : ∀ ps : List Pat,
    Pat.listBareRegions (π.pats ps) = (Pat.listBareRegions ps).map π.r
  | [] => rfl
  | p :: ps => by simp [pats, Pat.listBareRegions, pat_bareRegions p, pats_bareRegions ps]
theorem pat_bareRegions : ∀ p : Pat, (π.pat p).bareRegions = p.bareRegions.map π.r
  | .mk K bs e => by simp [pat, Pat.bareRegions, expr_bareRegions e]
end

mutual
theorem expr_letregions : ∀ e : Expr,
    (π.expr e).letregions = e.letregions.map fun Rτ => (π.r Rτ.1, Rτ.2)
  | .val v => rfl
  | .app f ls vs => rfl
  | .datacon K l vs => rfl
  | .letE x t e₁ e₂ => by simp [expr, Expr.letregions, expr_letregions e₁, expr_letregions e₂]
  | .letloc l le e => by simp [expr, Expr.letregions, expr_letregions e]
  | .letregion R τ e => by simp [expr, Expr.letregions, expr_letregions e]
  | .case v ps => by simp [expr, Expr.letregions, pats_letregions ps]
theorem pats_letregions : ∀ ps : List Pat,
    Pat.listLetregions (π.pats ps) = (Pat.listLetregions ps).map fun Rτ => (π.r Rτ.1, Rτ.2)
  | [] => rfl
  | p :: ps => by simp [pats, Pat.listLetregions, pat_letregions p, pats_letregions ps]
theorem pat_letregions : ∀ p : Pat,
    (π.pat p).letregions = p.letregions.map fun Rτ => (π.r Rτ.1, Rτ.2)
  | .mk K bs e => by simp [pat, Pat.letregions, expr_letregions e]
end

mutual
theorem expr_starts : ∀ e : Expr,
    (π.expr e).starts = e.starts.map fun Rτ => (π.r Rτ.1, Rτ.2)
  | .val v => rfl
  | .app f ls vs => rfl
  | .datacon K l vs => rfl
  | .letE x t e₁ e₂ => by simp [expr, Expr.starts, expr_starts e₁, expr_starts e₂]
  | .letloc l le e => by simp [expr, Expr.starts, locExpr_starts, expr_starts e]
  | .letregion R τ e => by simp [expr, Expr.starts, expr_starts e]
  | .case v ps => by simp [expr, Expr.starts, pats_starts ps]
theorem pats_starts : ∀ ps : List Pat,
    Pat.listStarts (π.pats ps) = (Pat.listStarts ps).map fun Rτ => (π.r Rτ.1, Rτ.2)
  | [] => rfl
  | p :: ps => by simp [pats, Pat.listStarts, pat_starts p, pats_starts ps]
theorem pat_starts : ∀ p : Pat,
    (π.pat p).starts = p.starts.map fun Rτ => (π.r Rτ.1, Rτ.2)
  | .mk K bs e => by simp [pat, Pat.starts, expr_starts e]
end

mutual
theorem expr_ltys : ∀ e : Expr, (π.expr e).ltys = e.ltys.map π.lty
  | .val v => rfl
  | .app f ls vs => rfl
  | .datacon K l vs => rfl
  | .letE x t e₁ e₂ => by simp [expr, Expr.ltys, expr_ltys e₁, expr_ltys e₂]
  | .letloc l le e => by simp [expr, Expr.ltys, locExpr_ltys, expr_ltys e]
  | .letregion R τ e => by simp [expr, Expr.ltys, expr_ltys e]
  | .case v ps => by simp [expr, Expr.ltys, pats_ltys ps]
theorem pats_ltys : ∀ ps : List Pat, Pat.listLtys (π.pats ps) = (Pat.listLtys ps).map π.lty
  | [] => rfl
  | p :: ps => by simp [pats, Pat.listLtys, pat_ltys p, pats_ltys ps]
theorem pat_ltys : ∀ p : Pat, (π.pat p).ltys = p.ltys.map π.lty
  | .mk K bs e => by simp [pat, Pat.ltys, expr_ltys e, Function.comp_def]
end

mutual
theorem expr_atomBinders : ∀ e : Expr,
    (π.expr e).atomBinders = e.atomBinders.map fun ab => (π.a ab.1, π.expr ab.2)
  | .val v => rfl
  | .app f ls vs => rfl
  | .datacon K l vs => rfl
  | .letE x t e₁ e₂ => by simp [expr, Expr.atomBinders, expr_atomBinders e₁, expr_atomBinders e₂]
  | .letloc l le e => by simp [expr, Expr.atomBinders, expr_atomBinders e]
  | .letregion R τ e => by simp [expr, Expr.atomBinders, expr_atomBinders e]
  | .case v ps => by simp [expr, Expr.atomBinders, pats_atomBinders ps]
theorem pats_atomBinders : ∀ ps : List Pat,
    Pat.listAtomBinders (π.pats ps) = (Pat.listAtomBinders ps).map fun ab => (π.a ab.1, π.expr ab.2)
  | [] => rfl
  | p :: ps => by simp [pats, Pat.listAtomBinders, pat_atomBinders p, pats_atomBinders ps]
theorem pat_atomBinders : ∀ p : Pat,
    (π.pat p).atomBinders = p.atomBinders.map fun ab => (π.a ab.1, π.expr ab.2)
  | .mk K bs e => by simp [pat, Pat.atomBinders, expr_atomBinders e, Function.comp_def]
end

mutual
theorem expr_regionBinders : ∀ e : Expr,
    (π.expr e).regionBinders = e.regionBinders.map fun rb => (π.r rb.1, π.expr rb.2)
  | .val v => rfl
  | .app f ls vs => rfl
  | .datacon K l vs => rfl
  | .letE x t e₁ e₂ => by
    simp [expr, Expr.regionBinders, expr_regionBinders e₁, expr_regionBinders e₂]
  | .letloc l le e => by simp [expr, Expr.regionBinders, expr_regionBinders e]
  | .letregion R τ e => by simp [expr, Expr.regionBinders, expr_regionBinders e]
  | .case v ps => by simp [expr, Expr.regionBinders, pats_regionBinders ps]
theorem pats_regionBinders : ∀ ps : List Pat,
    Pat.listRegionBinders (π.pats ps) =
      (Pat.listRegionBinders ps).map fun rb => (π.r rb.1, π.expr rb.2)
  | [] => rfl
  | p :: ps => by simp [pats, Pat.listRegionBinders, pat_regionBinders p, pats_regionBinders ps]
theorem pat_regionBinders : ∀ p : Pat,
    (π.pat p).regionBinders = p.regionBinders.map fun rb => (π.r rb.1, π.expr rb.2)
  | .mk K bs e => by simp [pat, Pat.regionBinders, expr_regionBinders e]
end

theorem expr_atoms (e : Expr) : (π.expr e).atoms = e.atoms.map π.a := by
  simp [Expr.atoms, locAtoms, expr_locs, Function.comp_def]
theorem expr_regions (e : Expr) : (π.expr e).regions = e.regions.map π.r := by
  simp [Expr.regions, locRegions, expr_locs, expr_bareRegions, Function.comp_def]

theorem scheme_locs (ts : Scheme) : (π.scheme ts).locs = ts.locs.map π.loc := by
  simp [scheme, Scheme.locs, Function.comp_def]

theorem funDecl_atoms (fd : FunDecl) : (π.funDecl fd).atoms = fd.atoms.map π.a := by
  simp [funDecl, FunDecl.atoms, locAtoms, scheme_locs, expr_locs, Function.comp_def]
theorem funDecl_regions (fd : FunDecl) : (π.funDecl fd).regions = fd.regions.map π.r := by
  simp [funDecl, FunDecl.regions, locRegions, scheme_locs, expr_locs, expr_bareRegions,
    Function.comp_def]
theorem funDecl_boundAtoms (fd : FunDecl) : (π.funDecl fd).boundAtoms = fd.boundAtoms.map π.a := by
  simp [funDecl, FunDecl.boundAtoms, scheme, expr_atomBinders, Function.comp_def]
theorem funDecl_boundRegions (fd : FunDecl) :
    (π.funDecl fd).boundRegions = fd.boundRegions.map π.r := by
  simp only [funDecl, FunDecl.boundRegions, scheme, List.map_map, expr_regionBinders, List.map_append]
  have : (Prod.snd ∘ fun q : Atom × Region => (π.a q.1, π.r q.2)) = π.r ∘ Prod.snd := rfl
  rw [this, ← List.map_map, List.dedup_map_of_injective π.r.injective]
  rfl

theorem funsAtoms_eq (FD : List FunDecl) : funsAtoms (π.funs FD) = (funsAtoms FD).map π.a := by
  simp [funsAtoms, funs, List.flatMap_map, funDecl_atoms, List.map_flatMap]
theorem funsRegions_eq (FD : List FunDecl) : funsRegions (π.funs FD) = (funsRegions FD).map π.r := by
  simp [funsRegions, funs, List.flatMap_map, funDecl_regions, List.map_flatMap]

end Store


/-! ### def:singlybound -/

open _root_.SoCal.NamePerm.Store in
theorem singlyBound_iff {e : Expr} {FD : List FunDecl} {L : Atom} {R : Region} :
    SinglyBound (π.expr e) (π.funs FD) (π.a L) (π.r R) ↔ SinglyBound e FD L R := by
  unfold SinglyBound
  have h1 : (π.expr e).atomBinders.map Prod.fst ++ (π.funs FD).flatMap FunDecl.boundAtoms ++ [π.a L] =
      (e.atomBinders.map Prod.fst ++ FD.flatMap FunDecl.boundAtoms ++ [L]).map π.a := by
    simp [expr_atomBinders, funs, List.flatMap_map, funDecl_boundAtoms, List.map_flatMap,
      Function.comp_def]
  have h2 : (π.expr e).regionBinders.map Prod.fst ++ (π.funs FD).flatMap FunDecl.boundRegions ++
      [π.r R] = (e.regionBinders.map Prod.fst ++ FD.flatMap FunDecl.boundRegions ++ [R]).map π.r := by
    simp [expr_regionBinders, funs, List.flatMap_map, funDecl_boundRegions, List.map_flatMap,
      Function.comp_def]
  rw [h1, h2, List.nodup_map_iff π.a.injective, List.nodup_map_iff π.r.injective]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_)))
  · simp only [expr_atomBinders, expr_atoms, List.forall_mem_map,
      List.count_map_of_injective _ _ π.a.injective]
  · simp only [expr_regionBinders, expr_regions, List.forall_mem_map,
      List.count_map_of_injective _ _ π.r.injective]
  · have hb : ∀ fd : FunDecl, (π.funDecl fd).body = π.expr fd.body := fun _ => rfl
    simp only [funs, List.length_map, List.getElem_map, funDecl_boundAtoms, funDecl_boundRegions,
      funDecl_atoms, funDecl_regions, expr_atoms, expr_regions, List.forall_mem_map, hb,
      expr_atomBinders, expr_regionBinders, List.mem_map_of_injective π.a.injective,
      List.mem_map_of_injective π.r.injective, List.count_map_of_injective _ _ π.a.injective,
      List.count_map_of_injective _ _ π.r.injective]


/-! ### Names of environments -/

namespace Store

theorem eq_image_of {α : Type} {f : α → α} (hs : Function.Surjective f) (hi : Function.Injective f)
    {X Y : Set α} (h : ∀ x, f x ∈ Y ↔ x ∈ X) : Y = f '' X := by
  ext y
  obtain ⟨x, rfl⟩ := hs y
  rw [h, hi.mem_set_image]

theorem v_surjective : Function.Surjective π.v := π.v.surjective

theorem tenv_eq_some_iff {Γ : TEnv} {x : Var} {t : LTy} :
    π.tenv Γ (π.v x) = some (π.lty t) ↔ Γ x = some t := by
  rw [tenv_apply]; cases Γ x <;> simp

theorem tenv_atoms (Γ : TEnv) : TEnv.atoms (π.tenv Γ) = π.a '' Γ.atoms := by
  refine eq_image_of π.a_surjective π.a.injective fun a => ?_
  simp only [TEnv.atoms, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x', t', h, ha⟩
    obtain ⟨x, rfl⟩ := v_surjective π x'
    obtain ⟨t, rfl⟩ := π.lty_surjective t'
    exact ⟨x, t, (tenv_eq_some_iff π).1 h, by simpa using ha⟩
  · rintro ⟨x, t, h, rfl⟩
    exact ⟨π.v x, π.lty t, (tenv_eq_some_iff π).2 h, rfl⟩

theorem tenv_regions (Γ : TEnv) : TEnv.regions (π.tenv Γ) = π.r '' Γ.regions := by
  refine eq_image_of π.r_surjective π.r.injective fun R => ?_
  simp only [TEnv.regions, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x', t', h, ha⟩
    obtain ⟨x, rfl⟩ := v_surjective π x'
    obtain ⟨t, rfl⟩ := π.lty_surjective t'
    exact ⟨x, t, (tenv_eq_some_iff π).1 h, by simpa using ha⟩
  · rintro ⟨x, t, h, rfl⟩
    exact ⟨π.v x, π.lty t, (tenv_eq_some_iff π).2 h, rfl⟩

theorem locSet_atoms (X : LocSet) : LocSet.atoms (π.locSet X) = π.a '' LocSet.atoms X := by
  refine eq_image_of π.a_surjective π.a.injective fun a => ?_
  simp only [LocSet.atoms, Set.mem_setOf_eq]
  constructor
  · rintro ⟨l', h, ha⟩
    obtain ⟨l, rfl⟩ := π.loc_surjective l'
    exact ⟨l, by simpa using h, by simpa using ha⟩
  · rintro ⟨l, h, rfl⟩
    exact ⟨π.loc l, by simpa using h, rfl⟩

theorem locSet_regions (X : LocSet) : LocSet.regions (π.locSet X) = π.r '' LocSet.regions X := by
  refine eq_image_of π.r_surjective π.r.injective fun R => ?_
  simp only [LocSet.regions, Set.mem_setOf_eq]
  constructor
  · rintro ⟨l', h, ha⟩
    obtain ⟨l, rfl⟩ := π.loc_surjective l'
    exact ⟨l, by simpa using h, by simpa using ha⟩
  · rintro ⟨l, h, rfl⟩
    exact ⟨π.loc l, by simpa using h, rfl⟩

theorem locAtoms_locExpr (le : LocExpr) :
    locAtoms (π.locExpr le).locs = (locAtoms le.locs).map π.a := by
  simp [locAtoms, locExpr_locs, Function.comp_def]
theorem locRegions_locExpr (le : LocExpr) :
    locRegions (π.locExpr le).locs = (locRegions le.locs).map π.r := by
  simp [locRegions, locExpr_locs, Function.comp_def]

theorem cenv_atoms (C : CEnv) : CEnv.atoms (π.cenv C) = π.a '' C.atoms := by
  refine eq_image_of π.a_surjective π.a.injective fun a => ?_
  simp only [CEnv.atoms, Set.mem_setOf_eq]
  constructor
  · rintro ⟨l', le', h, ha⟩
    obtain ⟨l, rfl⟩ := π.loc_surjective l'
    obtain ⟨le, rfl⟩ := π.locExpr_surjective le'
    refine ⟨l, le, by simpa using h, ?_⟩
    simpa [locAtoms_locExpr, List.mem_map_of_injective π.a.injective] using ha
  · rintro ⟨l, le, h, ha⟩
    refine ⟨π.loc l, π.locExpr le, by simpa using h, ?_⟩
    simpa [locAtoms_locExpr, List.mem_map_of_injective π.a.injective] using ha

theorem cenv_regions (C : CEnv) : CEnv.regions (π.cenv C) = π.r '' C.regions := by
  refine eq_image_of π.r_surjective π.r.injective fun R => ?_
  simp only [CEnv.regions, Set.mem_setOf_eq]
  constructor
  · rintro ⟨l', le', h, ha⟩
    obtain ⟨l, rfl⟩ := π.loc_surjective l'
    obtain ⟨le, rfl⟩ := π.locExpr_surjective le'
    refine ⟨l, le, by simpa using h, ?_⟩
    simpa [locRegions_locExpr, locExpr_bareRegions, List.mem_map_of_injective π.r.injective] using ha
  · rintro ⟨l, le, h, ha⟩
    refine ⟨π.loc l, π.locExpr le, by simpa using h, ?_⟩
    simpa [locRegions_locExpr, locExpr_bareRegions, List.mem_map_of_injective π.r.injective] using ha

theorem aenv_atoms (A : AEnv) : AEnv.atoms (π.aenv A) = π.a '' A.atoms := by
  refine eq_image_of π.a_surjective π.a.injective fun a => ?_
  simp only [AEnv.atoms, Set.mem_setOf_eq]
  constructor
  · rintro ⟨R', F', p, h, ha⟩
    obtain ⟨R, rfl⟩ := π.r_surjective R'
    rw [aenv_apply] at h
    obtain ⟨s, hs, hsF⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨F₀, rfl, rfl⟩ := π.astate_eq_started.1 hsF
    obtain ⟨a₀, h₀, e⟩ := Option.map_eq_some_iff.1 ha
    rw [π.a.injective e] at h₀
    exact ⟨R, F₀, p, hs, h₀⟩
  · rintro ⟨R, F, p, h, ha⟩
    exact ⟨π.r R, _, p, by rw [aenv_apply, h]; rfl, by simp [ha]⟩

theorem aenv_regionsOcc (A : AEnv) : AEnv.regionsOcc (π.aenv A) = π.r '' A.regionsOcc := by
  refine eq_image_of π.r_surjective π.r.injective fun R => ?_
  simp [AEnv.regionsOcc]

theorem menv_atoms (M : MEnv) : MEnv.atoms (π.menv M) = π.a '' M.atoms := by
  refine eq_image_of π.a_surjective π.a.injective fun a => ?_
  simp only [MEnv.atoms, Set.mem_setOf_eq]
  constructor
  · rintro ⟨l', h, ha⟩
    obtain ⟨l, rfl⟩ := π.loc_surjective l'
    exact ⟨l, by simpa using h, by simpa using ha⟩
  · rintro ⟨l, h, rfl⟩
    exact ⟨π.loc l, by simpa using h, rfl⟩

theorem menv_regions (M : MEnv) : MEnv.regions (π.menv M) = π.r '' M.regions := by
  refine eq_image_of π.r_surjective π.r.injective fun R => ?_
  simp only [MEnv.regions, Set.mem_setOf_eq]
  constructor
  · rintro ⟨l', h, ha⟩
    obtain ⟨l, rfl⟩ := π.loc_surjective l'
    exact ⟨l, by simpa using h, by simpa using ha⟩
  · rintro ⟨l, h, rfl⟩
    exact ⟨π.loc l, by simpa using h, rfl⟩

theorem list_setOf {α : Type} (f : α → α) (l : List α) :
    {a | a ∈ l.map f} = f '' {a | a ∈ l} := by
  ext a; simp only [Set.mem_setOf_eq, List.mem_map, Set.mem_image]

theorem exists_mem_map {α β : Type} {f : α → β} {l : List α} {P : β → Prop} :
    (∃ b ∈ l.map f, P b) ↔ ∃ a ∈ l, P (f a) := by
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨f a, List.mem_map_of_mem ha, h⟩

theorem store_regions (S : Store) : Store.regions (π.store S) = S.regions.map π.r := by
  simp [Store.regions, store, Function.comp_def]

end Store

open _root_.SoCal.NamePerm.Store in
theorem grounded_iff {FD : List FunDecl} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {M : MEnv} {e : Expr} :
    Grounded (π.funs FD) (π.tenv Γ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.expr e) ↔ Grounded FD Γ Sg C A N U M e := by
  unfold Grounded
  rw [tenv_atoms, locSet_atoms, cenv_atoms, aenv_atoms, locSet_atoms, locSet_atoms, menv_atoms,
    expr_atoms, funsAtoms_eq, list_setOf _, list_setOf _,
    tenv_regions, locSet_regions, cenv_regions, aenv_regionsOcc, locSet_regions, locSet_regions,
    menv_regions, expr_regions, funsRegions_eq, list_setOf _,
    list_setOf _]
  simp only [← Set.image_union]
  rw [Set.image_subset_image_iff π.a.injective, Set.image_subset_image_iff π.r.injective]


/-! ### def:region-environment-adequacy -/

/-- The action on an adequacy scope, component by component. -/
def Store.adeqScope (J : AdeqScope) : AdeqScope :=
  { subjects := J.subjects.map π.expr, tenvs := J.tenvs.map π.tenv,
    locsets := J.locsets.map π.locSet, cenvs := J.cenvs.map π.cenv, aenvs := J.aenvs.map π.aenv,
    results := J.results.map π.lty, stores := J.stores.map π.store, menvs := J.menvs.map π.menv,
    boot := J.boot.map π.boot }

@[simp] theorem Store.symm_adeqScope (J : AdeqScope) :
    Store.adeqScope π.symm (Store.adeqScope π J) = J := by
  cases J with
  | mk sub te ls ce ae re st me bo =>
    simp only [Store.adeqScope, List.map_map, Option.map_map, Function.comp_def, symm_expr,
      symm_tenv, symm_locSet, symm_cenv, symm_aenv, symm_lty, symm_store, symm_menv, symm_boot,
      List.map_id', Option.map_id']

theorem invScope_eq (b : Boot) (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
    (M : MEnv) (S : Store) (e : Expr) :
    invScope (π.boot b) (π.tenv Γ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U)
      (π.menv M) (π.store S) (π.expr e) = Store.adeqScope π (invScope b Γ Sg C A N U M S e) := rfl

open _root_.SoCal.NamePerm.Store in
private theorem mem_adeqRegions {FD : List FunDecl} {J : AdeqScope} {R : Region} :
    π.r R ∈ (Store.adeqScope π J).regions (π.funs FD) ↔ R ∈ J.regions FD := by
  simp only [AdeqScope.regions, Store.adeqScope, Set.mem_setOf_eq, Store.exists_mem_map,
    expr_regions, List.mem_map_of_injective π.r.injective, tenv_regions, locSet_regions,
    cenv_regions, aenv_regionsOcc, menv_regions, π.r.injective.mem_set_image, lty_loc, loc_pos,
    pos_region, EmbeddingLike.apply_eq_iff_eq, store_regions, funsRegions_eq]

private theorem adeqRegions_eq {FD : List FunDecl} {J : AdeqScope} :
    (Store.adeqScope π J).regions (π.funs FD) = π.r '' J.regions FD :=
  Store.eq_image_of π.r_surjective π.r.injective fun _ => π.mem_adeqRegions

@[simp] theorem coherent_iff {t : LTy} :
    LTy.Coherent DD (π.theta Θ) (π.lty t) ↔ LTy.Coherent DD Θ t := by
  simp only [LTy.Coherent, lty_loc, loc_pos, pos_region, pos_path, theta_apply, lty_ty]

/-! Binder-sensitive adequacy of a term (def:region-environment-adequacy), carried by the
permutation. -/

private theorem theta_update_adeq (Θ : Theta) (R : Region) (v : Option Ty) :
    π.theta (Function.update Θ R v) = Function.update (π.theta Θ) (π.r R) v := by
  funext R'
  by_cases h : R' = π.r R
  · subst h; simp
  · have h' : π.r.symm R' ≠ R := fun e => h (by rw [← e]; simp)
    simp [theta, Function.update_of_ne h, Function.update_of_ne h']

@[simp] theorem locAdeq_iff {Θ : Theta} {l : Loc} :
    LocAdeq DD (π.theta Θ) (π.loc l) ↔ LocAdeq DD Θ l := by
  simp only [LocAdeq, loc_pos, pos_region, theta_apply]

@[simp] theorem valAdeq_iff {Θ : Theta} : ∀ v : Val, ValAdeq DD (π.theta Θ) (π.val v) ↔ ValAdeq DD Θ v
  | .var _ => Iff.rfl
  | .locval _ => π.locAdeq_iff

@[simp] theorem ltyAdeq_iff {Θ : Theta} {t : LTy} :
    LTyAdeq DD (π.theta Θ) (π.lty t) ↔ LTyAdeq DD Θ t := by
  simp only [LTyAdeq, lty_loc, locAdeq_iff, coherent_iff]

@[simp] theorem locExprAdeq_iff {Θ : Theta} :
    ∀ le : LocExpr, LocExprAdeq DD (π.theta Θ) (π.locExpr le) ↔ LocExprAdeq DD Θ le
  | .start R τ => by simp only [locExpr, LocExprAdeq, theta_apply]
  | .advTags _ _ => π.locAdeq_iff
  | .after _ => π.ltyAdeq_iff
  | .advField _ _ _ _ => and_congr π.locAdeq_iff π.ltyAdeq_iff

mutual
/-- `Θ ⊢_adq e` is equivariant; the motive is read at every `Θ`, since a
`letregion` extends it for its body. -/
theorem expr_adeq_iff : ∀ (Θ : Theta) (e : Expr),
    Expr.Adeq DD (π.theta Θ) (π.expr e) ↔ Expr.Adeq DD Θ e
  | Θ, .val v => by simp only [expr, Expr.Adeq]; exact π.valAdeq_iff v
  | Θ, .app f ls vs => by
    simp only [expr, Expr.Adeq, List.forall_mem_map, locAdeq_iff, valAdeq_iff]
  | Θ, .datacon K l vs => by
    simp only [expr, Expr.Adeq, List.forall_mem_map, locAdeq_iff, valAdeq_iff]
  | Θ, .letE x t e₁ e₂ => by
    simp only [expr, Expr.Adeq, ltyAdeq_iff, expr_adeq_iff Θ e₁, expr_adeq_iff Θ e₂]
  | Θ, .letloc l le e => by
    simp only [expr, Expr.Adeq, locAdeq_iff, locExprAdeq_iff, expr_adeq_iff Θ e]
  | Θ, .letregion R τ e => by
    simp only [expr, Expr.Adeq, theta_apply, ← theta_update_adeq,
      expr_adeq_iff (Function.update Θ R (some τ)) e]
  | Θ, .case v ps => by
    simp only [expr, Expr.Adeq, valAdeq_iff, pats_adeq_iff Θ ps]
theorem pats_adeq_iff : ∀ (Θ : Theta) (ps : List Pat),
    Pat.listAdeq DD (π.theta Θ) (π.pats ps) ↔ Pat.listAdeq DD Θ ps
  | _, [] => Iff.rfl
  | Θ, p :: ps => by
    simp only [pats, Pat.listAdeq, pat_adeq_iff Θ p, pats_adeq_iff Θ ps]
theorem pat_adeq_iff : ∀ (Θ : Theta) (p : Pat), Pat.adeq DD (π.theta Θ) (π.pat p) ↔ Pat.adeq DD Θ p
  | Θ, .mk K bs e => by
    simp only [pat, Pat.adeq, List.forall_mem_map, ltyAdeq_iff, expr_adeq_iff Θ e]
end

private theorem funs_schemeRegions (FD : List FunDecl) :
    locRegions ((π.funs FD).flatMap (·.scheme.locs)) =
      (locRegions (FD.flatMap (·.scheme.locs))).map π.r := by
  simp [funs, funDecl, Store.scheme_locs, locRegions, List.flatMap_map, List.map_flatMap,
    Function.comp_def]

open _root_.SoCal.NamePerm.Store in
private theorem mem_adeqCompRegions {FD : List FunDecl} {J : AdeqScope} {R : Region} :
    π.r R ∈ (Store.adeqScope π J).compRegions (π.funs FD) ↔ R ∈ J.compRegions FD := by
  simp only [AdeqScope.compRegions, Store.adeqScope, Set.mem_ofPred_eq, Store.exists_mem_map,
    tenv_regions, locSet_regions, cenv_regions, aenv_regionsOcc, menv_regions,
    π.r.injective.mem_set_image, lty_loc, loc_pos, pos_region, EmbeddingLike.apply_eq_iff_eq,
    store_regions, funs_schemeRegions, List.mem_map_of_injective π.r.injective]

open _root_.SoCal.NamePerm.Store in
private theorem adequate_of {FD : List FunDecl} {J : AdeqScope} (h : Adequate DD FD Θ J) :
    Adequate DD (π.funs FD) (π.theta Θ) (Store.adeqScope π J) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R' hR
    obtain ⟨R, rfl⟩ := π.r_surjective R'
    rw [mem_adeqCompRegions] at hR
    simpa using h1 R hR
  · intro b' hb
    simp only [Store.adeqScope, Option.mem_def, Option.map_eq_some_iff] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    simpa [boot] using h2 b hb
  · refine ⟨fun e' he => ?_, fun fd' hfd => ?_⟩
    · simp only [Store.adeqScope, List.mem_map] at he
      obtain ⟨e, he, rfl⟩ := he
      exact (π.expr_adeq_iff Θ e).2 (h3.1 e he)
    · simp only [funs, List.mem_map] at hfd
      obtain ⟨fd, hfd, rfl⟩ := hfd
      exact (π.expr_adeq_iff Θ fd.body).2 (h3.2 fd hfd)
  · rintro ⟨R', τ⟩ hmem
    obtain ⟨R, rfl⟩ := π.r_surjective R'
    have : ∃ C ∈ J.cenvs, ∃ l, C l = some (.start R τ) := by
      simp only [Store.adeqScope, Store.exists_mem_map] at hmem
      obtain ⟨C, hC, l', hl⟩ := hmem
      obtain ⟨l, rfl⟩ := π.loc_surjective l'
      rw [locExpr_start, cenv_eq_some_iff] at hl
      exact ⟨C, hC, l, hl⟩
    simpa using h4 (R, τ) this
  · intro fd' hfd
    simp only [funs, List.mem_map] at hfd
    obtain ⟨fd, hfd, rfl⟩ := hfd
    obtain ⟨ha, hr⟩ := h5 fd hfd
    refine ⟨?_, by simpa [funDecl, scheme] using hr⟩
    intro t' ht
    simp only [funDecl, scheme, List.mem_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    simpa using ha t ht
  · intro b' hb
    simp only [Store.adeqScope, Option.mem_def, Option.map_eq_some_iff] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    simpa [boot] using h6 b hb
  · intro t' ht
    obtain ⟨t, rfl⟩ := π.lty_surjective t'
    rw [coherent_iff]
    apply h7
    simp only [Store.adeqScope, Store.exists_mem_map,
      List.mem_map_of_injective π.lty_injective] at ht
    rcases ht with ⟨Γ, hΓ, x', hx⟩ | ⟨C, hC, l', le', hl, hle⟩ | hm
    · obtain ⟨x, rfl⟩ := v_surjective π x'
      exact Or.inl ⟨Γ, hΓ, x, (tenv_eq_some_iff π).1 hx⟩
    · obtain ⟨l, rfl⟩ := π.loc_surjective l'
      obtain ⟨le, rfl⟩ := π.locExpr_surjective le'
      rw [cenv_eq_some_iff] at hl
      rw [locExpr_ltys, List.mem_map_of_injective π.lty_injective] at hle
      exact Or.inr (Or.inl ⟨C, hC, l, le, hl, hle⟩)
    · exact Or.inr (Or.inr hm)
  · intro R' hR
    obtain ⟨R, rfl⟩ := π.r_surjective R'
    rw [mem_adeqCompRegions] at hR
    simpa using h8 R hR
  · intro b' hb
    simp only [Store.adeqScope, Option.mem_def, Option.map_eq_some_iff] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    simpa [boot] using h9 b hb

theorem adequate_iff {FD : List FunDecl} {J : AdeqScope} :
    Adequate DD (π.funs FD) (π.theta Θ) (Store.adeqScope π J) ↔ Adequate DD FD Θ J :=
  ⟨fun h => by simpa using π.symm.adequate_of h, π.adequate_of⟩

theorem adequate_invScope_iff {FD : List FunDecl} {b : Boot} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A : AEnv} {N U : LocSet} {M : MEnv} {S : Store} {e : Expr} :
    Adequate DD (π.funs FD) (π.theta Θ) (invScope (π.boot b) (π.tenv Γ) (π.locSet Sg) (π.cenv C)
      (π.aenv A) (π.locSet N) (π.locSet U) (π.menv M) (π.store S) (π.expr e)) ↔
      Adequate DD FD Θ (invScope b Γ Sg C A N U M S e) := by
  rw [invScope_eq]; exact π.adequate_iff


/-! ### def:settled, the sort conditions, def:wfinv -/

private theorem locSet_eq_image (X : LocSet) : π.locSet X = π.loc '' X :=
  Store.eq_image_of π.loc_surjective π.loc_injective fun _ => π.mem_locSet X _

theorem dischargedOutright_iff (J : Judg) : DischargedOutright (π.judg J) ↔ DischargedOutright J := by
  unfold DischargedOutright DischargedAgainst
  simp only [judg]
  rw [locSet_eq_image, locSet_eq_image, ← Set.image_inter π.loc_injective, Set.image_eq_empty]
  refine and_congr Iff.rfl ⟨fun h l hl => ?_, fun h l' hl => ?_⟩
  · simpa using h (π.loc l) (by simpa using hl)
  · obtain ⟨l, rfl⟩ := π.loc_surjective l'
    simpa using h l (by simpa using hl)

theorem sorts_iff {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv} :
    Sorts DD (π.theta Θ) (π.locSet Sg) (π.cenv C) (π.aenv A) (π.locSet N) (π.locSet U) (π.menv M) ↔
      Sorts DD Θ Sg C A N U M := by
  unfold Sorts
  rw [theta_finite_iff, menvWF_iff, locSet_finite_iff, mapFinite_cenv_iff, mapFinite_aenv_iff,
    locSet_finite_iff, locSet_finite_iff, aenvWF_iff]

theorem writeLog_allocPos_iff {M : MEnv} {S : Store} :
    WriteLog (AllocPos DD (π.theta Θ) (π.menv M)) (π.store S) ↔ WriteLog (AllocPos DD Θ M) S := by
  rw [writeLog_iff, allocPos_preimage]

theorem wfInv_iff {FD : List FunDecl} {b : Boot} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {M : MEnv} {S : Store} {e : Expr} :
    WfInv DD (π.funs FD) (π.theta Θ) (π.boot b) (π.tenv Γ) (π.locSet Sg) (π.cenv C) (π.aenv A)
      (π.locSet N) (π.locSet U) (π.menv M) (π.store S) (π.expr e) ↔
      WfInv DD FD Θ b Γ Sg C A N U M S e := by
  unfold WfInv
  rw [writeLog_allocPos_iff, adequate_invScope_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, (π.storeWF_iff h2 h1.2).1 h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, (π.storeWF_iff h2 h1.2).2 h3, h4⟩

/-! ### def:cfgwf -/

/-- `CfgWF` is equivariant, given the typing transport (the expression and
declaration judgments). -/
theorem cfgWF_of {FD : List FunDecl} {b : Boot} {S : Store} {M : MEnv} {e : Expr} {τ : Ty}
    (hT : ∀ {J : Judg}, HasType DD FD Θ J → HasType DD (π.funs FD) (π.theta Θ) (π.judg J))
    (hF : ∀ {fd : FunDecl}, FunOk DD FD Θ fd → FunOk DD (π.funs FD) (π.theta Θ) (π.funDecl fd))
    (h : CfgWF DD FD Θ b S M e τ) :
    CfgWF DD (π.funs FD) (π.theta Θ) (π.boot b) (π.store S) (π.menv M) (π.expr e) τ := by
  obtain ⟨hwf, hfuns, Sg, C, A, N, U, A', N', U', lres, D, hdis, hsb, hgr, hinv, hsorts, hboot⟩ := h
  refine ⟨hwf, ?_, π.locSet Sg, π.cenv C, π.aenv A, π.locSet N, π.locSet U, π.aenv A', π.locSet N',
    π.locSet U', π.loc lres, hT D, (π.dischargedOutright_iff _).2 hdis, π.singlyBound_iff.2 hsb,
    (π.grounded_iff (Γ := fun _ => none)).2 hgr, (π.wfInv_iff (Γ := fun _ => none)).2 hinv,
    π.sorts_iff.2 hsorts, ?_⟩
  · intro fd' hfd
    obtain ⟨fd, hmem, rfl⟩ := List.mem_map.1 hfd
    exact ⟨hF (hfuns fd hmem).some⟩
  · show (π.menv M (Loc.root (π.a b.L) (π.r b.R))).isSome
    rw [← loc_root, menv_apply]
    exact hboot

end NamePerm

end SoCal

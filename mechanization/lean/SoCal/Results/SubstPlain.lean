/-
Syntactic identities for lem:preservation-ap's parameter steps: with the
parameters renamed to fresh variables and the arguments then substituted one
at a time, the result is D-App's own simultaneous substitution
`e[x⃗/v⃗]` (`Expr.substVec`), whenever no argument's variable is a binder of the
term. Stated over `Expr` alone, through plain (non-renaming) substitution
`Expr.substP`, which the encoding's capture-avoiding `Expr.substV` equals
exactly when no substituted value's variable is a binder of the term.
-/
import SoCal.Results.SubstVSyntax
import SoCal.Guards

namespace SoCal

mutual
/-- Plain substitution: at a binder the bound variables are dropped from the
substitution and nothing is renamed. -/
def Expr.substP (s : Var → Option Val) : Expr → Expr
  | .val v => .val (v.substV s)
  | .app f ls vs => .app f ls (vs.map (Val.substV s))
  | .datacon K l vs => .datacon K l (vs.map (Val.substV s))
  | .letE x t e₁ e₂ => .letE x t (e₁.substP s) (e₂.substP (dropVars s [x]))
  | .letloc l le e => .letloc l le (e.substP s)
  | .letregion R τ e => .letregion R τ (e.substP s)
  | .case v ps => .case (v.substV s) (Pat.listSubstP s ps)
def Pat.listSubstP (s : Var → Option Val) : List Pat → List Pat
  | [] => []
  | p :: ps => p.substP s :: Pat.listSubstP s ps
def Pat.substP (s : Var → Option Val) : Pat → Pat
  | .mk K bs e => .mk K bs (e.substP (dropVars s (bs.map (·.1))))
end

/-- No value a substitution sends a variable to names a variable of `X`. -/
def RangeFree (s : Var → Option Val) (X : List Var) : Prop :=
  ∀ y v, s y = some v → ∀ w ∈ v.vars, w ∉ X

theorem RangeFree.mono {s : Var → Option Val} {X Y : List Var} (h : RangeFree s X) (hY : ∀ w ∈ Y, w ∈ X) :
    RangeFree s Y := fun y v hv w hw hwY => h y v hv w hw (hY w hwY)

theorem RangeFree.drop {s : Var → Option Val} {X : List Var} (h : RangeFree s X) (xs : List Var) :
    RangeFree (dropVars s xs) X := by
  intro y v hv
  simp only [dropVars] at hv
  split_ifs at hv
  exact h y v hv

theorem renameBinders_nocap (avoid cap : List Var) :
    ∀ xs : List Var, (∀ x ∈ xs, x ∉ cap) → renameBinders avoid cap xs = (xs, fun _ => none)
  | [], _ => rfl
  | x :: xs, h => by
    unfold renameBinders
    rw [if_neg (h x List.mem_cons_self)]
    rw [renameBinders_nocap avoid cap xs fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp only [Prod.mk.injEq, true_and]
    funext y; split_ifs <;> rfl

theorem rangeVars_sub {s : Var → Option Val} {fv : List Var} {w : Var} (h : w ∈ rangeVars s fv) :
    ∃ y v, s y = some v ∧ w ∈ v.vars := by
  simp only [rangeVars, List.mem_flatMap] at h
  obtain ⟨y, -, hw⟩ := h
  cases hs : s y with
  | none => rw [hs] at hw; simp at hw
  | some v => rw [hs] at hw; exact ⟨y, v, hs, hw⟩

mutual
/-- Without capture, the capture-avoiding substitution is the plain one. -/
theorem Expr.substV_eq_substP : ∀ (e : Expr) (s : Var → Option Val), RangeFree s e.bvars →
    e.substV s = e.substP s
  | .val _, _, _ => rfl
  | .app _ _ _, _, _ => rfl
  | .datacon _ _ _, _, _ => rfl
  | .letE x t e₁ e₂, s, h => by
    simp only [Expr.bvars] at h
    have hnc : ∀ z ∈ [x], z ∉ rangeVars (dropVars s [x]) e₂.freeVars := by
      intro z hz hc
      simp only [List.mem_singleton] at hz; subst hz
      obtain ⟨y, v, hv, hw⟩ := rangeVars_sub hc
      exact (h.drop [z]) y v hv z hw List.mem_cons_self
    simp only [Expr.substV, Expr.substP]
    rw [renameBinders_nocap _ _ [x] hnc, overlay_none,
      Expr.substV_eq_substP e₁ s (h.mono fun w hw => List.mem_cons_of_mem _ (List.mem_append_left _ hw)),
      Expr.substV_eq_substP e₂ _ ((h.drop [x]).mono fun w hw =>
        List.mem_cons_of_mem _ (List.mem_append_right _ hw))]
    rfl
  | .letloc l le e, s, h => by
    simp only [Expr.substV, Expr.substP]; rw [Expr.substV_eq_substP e s h]
  | .letregion R τ e, s, h => by
    simp only [Expr.substV, Expr.substP]; rw [Expr.substV_eq_substP e s h]
  | .case v ps, s, h => by
    simp only [Expr.substV, Expr.substP]; rw [Pat.listSubstV_eq_substP ps s h]
theorem Pat.listSubstV_eq_substP : ∀ (ps : List Pat) (s : Var → Option Val),
    RangeFree s (Pat.listBvars ps) → Pat.listSubstV s ps = Pat.listSubstP s ps
  | [], _, _ => rfl
  | .mk K bs e :: ps, s, h => by
    simp only [Pat.listBvars, Pat.bvars] at h
    have hnc : ∀ z ∈ bs.map (·.1), z ∉ rangeVars (dropVars s (bs.map (·.1))) e.freeVars := by
      intro z hz hc
      obtain ⟨y, v, hv, hw⟩ := rangeVars_sub hc
      exact (h.drop _) y v hv z hw (List.mem_append_left _ (List.mem_append_left _ hz))
    simp only [Pat.listSubstV, Pat.substV, Pat.listSubstP, Pat.substP]
    rw [renameBinders_nocap _ _ _ hnc, overlay_none,
      Expr.substV_eq_substP e _ ((h.drop _).mono fun w hw =>
        List.mem_append_left _ (List.mem_append_right _ hw)),
      Pat.listSubstV_eq_substP ps s (h.mono fun w hw => List.mem_append_right _ hw)]
    congr 2
    exact zip_map_fst_snd bs
end

/-- Sequential composition of substitutions: `s₁`, then `s₂`. -/
def compSubst (s₁ s₂ : Var → Option Val) : Var → Option Val :=
  fun y => ((s₁ y).map (Val.substV s₂)).orElse fun _ => s₂ y

theorem Val.substV_comp (s₁ s₂ : Var → Option Val) (v : Val) :
    (v.substV s₁).substV s₂ = v.substV (compSubst s₁ s₂) := by
  cases v with
  | locval l => rfl
  | var y =>
    simp only [Val.substV, compSubst]
    cases s₁ y with
    | none => rfl
    | some w => rfl

theorem compSubst_drop {s₁ s₂ : Var → Option Val} {xs : List Var}
    (h : ∀ y v, s₁ y = some v → ∀ w ∈ v.vars, w ∉ xs) :
    compSubst (dropVars s₁ xs) (dropVars s₂ xs) = dropVars (compSubst s₁ s₂) xs := by
  funext y
  simp only [compSubst, dropVars]
  by_cases hy : y ∈ xs
  · simp [hy]
  · simp only [if_neg hy]
    cases hs : s₁ y with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.orElse_some, Option.some.injEq]
      cases v with
      | locval l => rfl
      | var w =>
        have hw : w ∉ xs := h y _ hs w (by simp [Val.vars])
        simp [Val.substV, dropVars, hw]

mutual
/-- Plain substitutions compose, when no value of the first names a binder. -/
theorem Expr.substP_comp : ∀ (e : Expr) (s₁ s₂ : Var → Option Val), RangeFree s₁ e.bvars →
    (e.substP s₁).substP s₂ = e.substP (compSubst s₁ s₂)
  | .val v, s₁, s₂, _ => by simp only [Expr.substP, Val.substV_comp]
  | .app f ls vs, s₁, s₂, _ => by
    simp only [Expr.substP, List.map_map]; congr 1
    exact List.map_congr_left fun v _ => Val.substV_comp s₁ s₂ v
  | .datacon K l vs, s₁, s₂, _ => by
    simp only [Expr.substP, List.map_map]; congr 1
    exact List.map_congr_left fun v _ => Val.substV_comp s₁ s₂ v
  | .letE x t e₁ e₂, s₁, s₂, h => by
    simp only [Expr.bvars] at h
    simp only [Expr.substP]
    rw [Expr.substP_comp e₁ s₁ s₂ (h.mono fun w hw => List.mem_cons_of_mem _ (List.mem_append_left _ hw)),
      Expr.substP_comp e₂ _ _ ((h.drop [x]).mono fun w hw => List.mem_cons_of_mem _ (List.mem_append_right _ hw)),
      compSubst_drop (fun y v hv w hw hx => h y v hv w hw (by simp at hx; subst hx; exact List.mem_cons_self))]
  | .letloc l le e, s₁, s₂, h => by
    simp only [Expr.substP]; rw [Expr.substP_comp e s₁ s₂ h]
  | .letregion R τ e, s₁, s₂, h => by
    simp only [Expr.substP]; rw [Expr.substP_comp e s₁ s₂ h]
  | .case v ps, s₁, s₂, h => by
    simp only [Expr.substP, Val.substV_comp]; rw [Pat.listSubstP_comp ps s₁ s₂ h]
theorem Pat.listSubstP_comp : ∀ (ps : List Pat) (s₁ s₂ : Var → Option Val),
    RangeFree s₁ (Pat.listBvars ps) →
    Pat.listSubstP s₂ (Pat.listSubstP s₁ ps) = Pat.listSubstP (compSubst s₁ s₂) ps
  | [], _, _, _ => rfl
  | .mk K bs e :: ps, s₁, s₂, h => by
    simp only [Pat.listBvars, Pat.bvars] at h
    simp only [Pat.listSubstP, Pat.substP]
    rw [Expr.substP_comp e _ _ ((h.drop _).mono fun w hw =>
        List.mem_append_left _ (List.mem_append_right _ hw)),
      compSubst_drop (fun y v hv w hw hx => h y v hv w hw (List.mem_append_left _ (List.mem_append_left _ hx))),
      Pat.listSubstP_comp ps s₁ s₂ (h.mono fun w hw => List.mem_append_right _ hw)]
end

mutual
/-- Plain substitution depends only on the substitution at the term's variables. -/
theorem Expr.substP_congr : ∀ (e : Expr) (s₁ s₂ : Var → Option Val),
    (∀ y ∈ e.allVars, s₁ y = s₂ y) → e.substP s₁ = e.substP s₂
  | .val v, s₁, s₂, h => by
    cases v with
    | locval l => rfl
    | var y => simp only [Expr.substP, Val.substV]; rw [h y (by simp [Expr.allVars, Val.vars])]
  | .app f ls vs, s₁, s₂, h => by
    simp only [Expr.substP]; congr 1
    refine List.map_congr_left fun v hv => ?_
    cases v with
    | locval l => rfl
    | var y => simp only [Val.substV]; rw [h y (by simp [Expr.allVars]; exact Or.inr ⟨_, hv, by simp [Val.vars]⟩)]
  | .datacon K l vs, s₁, s₂, h => by
    simp only [Expr.substP]; congr 1
    refine List.map_congr_left fun v hv => ?_
    cases v with
    | locval l => rfl
    | var y => simp only [Val.substV]; rw [h y (by simp [Expr.allVars]; exact ⟨_, hv, by simp [Val.vars]⟩)]
  | .letE x t e₁ e₂, s₁, s₂, h => by
    simp only [Expr.substP]
    rw [Expr.substP_congr e₁ s₁ s₂ fun y hy => h y (by simp [Expr.allVars, hy]),
      Expr.substP_congr e₂ (dropVars s₁ [x]) (dropVars s₂ [x]) fun y hy => by
        simp only [dropVars]; split_ifs
        · rfl
        · exact h y (by simp [Expr.allVars, hy])]
  | .letloc l le e, s₁, s₂, h => by
    simp only [Expr.substP]; rw [Expr.substP_congr e s₁ s₂ fun y hy => h y (by simpa [Expr.allVars] using hy)]
  | .letregion R τ e, s₁, s₂, h => by
    simp only [Expr.substP]; rw [Expr.substP_congr e s₁ s₂ fun y hy => h y (by simpa [Expr.allVars] using hy)]
  | .case v ps, s₁, s₂, h => by
    simp only [Expr.substP]
    rw [Pat.listSubstP_congr ps s₁ s₂ fun y hy => h y (by simp [Expr.allVars, hy])]
    congr 1
    cases v with
    | locval l => rfl
    | var y => simp only [Val.substV]; rw [h y (by simp [Expr.allVars, Val.vars])]
theorem Pat.listSubstP_congr : ∀ (ps : List Pat) (s₁ s₂ : Var → Option Val),
    (∀ y ∈ Pat.listAllVars ps, s₁ y = s₂ y) → Pat.listSubstP s₁ ps = Pat.listSubstP s₂ ps
  | [], _, _, _ => rfl
  | .mk K bs e :: ps, s₁, s₂, h => by
    simp only [Pat.listSubstP, Pat.substP]
    rw [Expr.substP_congr e (dropVars s₁ (bs.map (·.1))) (dropVars s₂ (bs.map (·.1))) fun y hy => by
        simp only [dropVars]; split_ifs
        · rfl
        · exact h y (by simp [Pat.listAllVars, Pat.allVars, hy]),
      Pat.listSubstP_congr ps s₁ s₂ fun y hy => h y (by simp [Pat.listAllVars, hy])]
end

end SoCal

namespace SoCal

theorem vecSubst_cons (x : Var) (xs : List Var) (w : Val) (ws : List Val) (y : Var) :
    vecSubst (x :: xs) (w :: ws) y = if y = x then some w else vecSubst xs ws y := by
  simp only [vecSubst, List.zip_cons_cons, List.find?_cons]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

theorem vecSubst_nil (ws : List Val) (y : Var) : vecSubst [] ws y = none := by simp [vecSubst]

mutual
theorem Expr.substP_none : ∀ e : Expr, e.substP (fun _ => none) = e
  | .val v => by cases v <;> rfl
  | .app f ls vs => by
    simp only [Expr.substP]; congr 1
    conv_rhs => rw [← List.map_id vs]
    exact List.map_congr_left fun v _ => by cases v <;> rfl
  | .datacon K l vs => by
    simp only [Expr.substP]; congr 1
    conv_rhs => rw [← List.map_id vs]
    exact List.map_congr_left fun v _ => by cases v <;> rfl
  | .letE x t e₁ e₂ => by
    simp only [Expr.substP]
    have : dropVars (fun _ => none) [x] = fun _ => none := by funext y; simp [dropVars]
    rw [this, Expr.substP_none e₁, Expr.substP_none e₂]
  | .letloc l le e => by simp only [Expr.substP]; rw [Expr.substP_none e]
  | .letregion R τ e => by simp only [Expr.substP]; rw [Expr.substP_none e]
  | .case v ps => by
    simp only [Expr.substP]; rw [Pat.listSubstP_none ps]; cases v <;> rfl
theorem Pat.listSubstP_none : ∀ ps : List Pat, Pat.listSubstP (fun _ => none) ps = ps
  | [] => rfl
  | .mk K bs e :: ps => by
    simp only [Pat.listSubstP, Pat.substP]
    have : dropVars (fun _ => none) (bs.map (·.1)) = fun _ => none := by funext y; simp [dropVars]
    rw [this, Expr.substP_none e, Pat.listSubstP_none ps]
end

mutual
theorem Expr.bvars_substP : ∀ (e : Expr) (s : Var → Option Val), (e.substP s).bvars = e.bvars
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, s => by simp only [Expr.substP, Expr.bvars, Expr.bvars_substP]
  | .letloc l le e, s => by simp only [Expr.substP, Expr.bvars, Expr.bvars_substP]
  | .letregion R τ e, s => by simp only [Expr.substP, Expr.bvars, Expr.bvars_substP]
  | .case v ps, s => by simp only [Expr.substP, Expr.bvars]; exact Pat.listBvars_substP ps s
theorem Pat.listBvars_substP : ∀ (ps : List Pat) (s : Var → Option Val),
    Pat.listBvars (Pat.listSubstP s ps) = Pat.listBvars ps
  | [], _ => rfl
  | .mk K bs e :: ps, s => by
    simp only [Pat.listSubstP, Pat.substP, Pat.listBvars, Pat.bvars, Expr.bvars_substP,
      Pat.listBvars_substP ps s]
end

mutual
theorem Expr.bvars_sub : ∀ (e : Expr), ∀ w ∈ e.bvars, w ∈ e.allVars
  | .val _, w, h => by simp [Expr.bvars] at h
  | .app _ _ _, w, h => by simp [Expr.bvars] at h
  | .datacon _ _ _, w, h => by simp [Expr.bvars] at h
  | .letE x t e₁ e₂, w, h => by
    simp only [Expr.bvars, List.mem_cons, List.mem_append] at h
    simp only [Expr.allVars, List.mem_cons, List.mem_append]
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Expr.bvars_sub e₁ w h))
    · exact Or.inr (Or.inr (Expr.bvars_sub e₂ w h))
  | .letloc l le e, w, h => by simpa [Expr.allVars] using Expr.bvars_sub e w (by simpa [Expr.bvars] using h)
  | .letregion R τ e, w, h => by simpa [Expr.allVars] using Expr.bvars_sub e w (by simpa [Expr.bvars] using h)
  | .case v ps, w, h => by
    simp only [Expr.bvars] at h
    simp only [Expr.allVars, List.mem_append]; exact Or.inr (Pat.listBvars_sub ps w h)
theorem Pat.listBvars_sub : ∀ (ps : List Pat), ∀ w ∈ Pat.listBvars ps, w ∈ Pat.listAllVars ps
  | [], w, h => by simp [Pat.listBvars] at h
  | .mk K bs e :: ps, w, h => by
    simp only [Pat.listBvars, Pat.bvars, List.mem_append] at h
    simp only [Pat.listAllVars, Pat.allVars, List.mem_append]
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Expr.bvars_sub e w h))
    · exact Or.inr (Pat.listBvars_sub ps w h)
end

mutual
/-- The variables of a plain substitution's result: the term's, or a
substituted value's. -/
theorem Expr.allVars_substP : ∀ (e : Expr) (s : Var → Option Val), ∀ w ∈ (e.substP s).allVars,
    w ∈ e.allVars ∨ ∃ y v, s y = some v ∧ w ∈ v.vars
  | .val v, s, w, h => by
    cases v with
    | locval l => exact Or.inl h
    | var y =>
      simp only [Expr.substP, Val.substV, Expr.allVars] at h
      cases hs : s y with
      | none => rw [hs] at h; exact Or.inl h
      | some u => rw [hs] at h; exact Or.inr ⟨y, u, hs, h⟩
  | .app f ls vs, s, w, h => by
    simp only [Expr.substP, Expr.allVars, List.mem_cons, List.mem_flatMap, List.mem_map] at h
    rcases h with rfl | ⟨_, ⟨v, hv, rfl⟩, hw⟩
    · exact Or.inl (by simp [Expr.allVars])
    · cases v with
      | locval l => simp [Val.substV, Val.vars] at hw
      | var y =>
        simp only [Val.substV] at hw
        cases hs : s y with
        | none => rw [hs] at hw; exact Or.inl (by simp [Expr.allVars]; exact Or.inr ⟨_, hv, hw⟩)
        | some u => rw [hs] at hw; exact Or.inr ⟨y, u, hs, hw⟩
  | .datacon K l vs, s, w, h => by
    simp only [Expr.substP, Expr.allVars, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, ⟨v, hv, rfl⟩, hw⟩ := h
    cases v with
    | locval l => simp [Val.substV, Val.vars] at hw
    | var y =>
      simp only [Val.substV] at hw
      cases hs : s y with
      | none => rw [hs] at hw; exact Or.inl (by simp [Expr.allVars]; exact ⟨_, hv, hw⟩)
      | some u => rw [hs] at hw; exact Or.inr ⟨y, u, hs, hw⟩
  | .letE x t e₁ e₂, s, w, h => by
    simp only [Expr.substP, Expr.allVars, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact Or.inl (by simp [Expr.allVars])
    · rcases Expr.allVars_substP e₁ s w h with h | h
      · exact Or.inl (by simp [Expr.allVars, h])
      · exact Or.inr h
    · rcases Expr.allVars_substP e₂ _ w h with h | ⟨y, v, hv, hw⟩
      · exact Or.inl (by simp [Expr.allVars, h])
      · simp only [dropVars] at hv; split_ifs at hv; exact Or.inr ⟨y, v, hv, hw⟩
  | .letloc l le e, s, w, h => by
    simp only [Expr.substP, Expr.allVars] at h ⊢; exact Expr.allVars_substP e s w h
  | .letregion R τ e, s, w, h => by
    simp only [Expr.substP, Expr.allVars] at h ⊢; exact Expr.allVars_substP e s w h
  | .case v ps, s, w, h => by
    simp only [Expr.substP, Expr.allVars, List.mem_append] at h
    rcases h with h | h
    · cases v with
      | locval l => simp [Val.substV, Val.vars] at h
      | var y =>
        simp only [Val.substV] at h
        cases hs : s y with
        | none => rw [hs] at h; exact Or.inl (by simp [Expr.allVars]; exact Or.inl h)
        | some u => rw [hs] at h; exact Or.inr ⟨y, u, hs, h⟩
    · rcases Pat.listAllVars_substP ps s w h with h | h
      · exact Or.inl (by simp [Expr.allVars, h])
      · exact Or.inr h
theorem Pat.listAllVars_substP : ∀ (ps : List Pat) (s : Var → Option Val),
    ∀ w ∈ Pat.listAllVars (Pat.listSubstP s ps), w ∈ Pat.listAllVars ps ∨ ∃ y v, s y = some v ∧ w ∈ v.vars
  | [], _, w, h => by simp [Pat.listSubstP, Pat.listAllVars] at h
  | .mk K bs e :: ps, s, w, h => by
    simp only [Pat.listSubstP, Pat.substP, Pat.listAllVars, Pat.allVars, List.mem_append] at h
    rcases h with (h | h) | h
    · exact Or.inl (by simp [Pat.listAllVars, Pat.allVars, h])
    · rcases Expr.allVars_substP e _ w h with h | ⟨y, v, hv, hw⟩
      · exact Or.inl (by simp [Pat.listAllVars, Pat.allVars, h])
      · simp only [dropVars] at hv; split_ifs at hv; exact Or.inr ⟨y, v, hv, hw⟩
    · rcases Pat.listAllVars_substP ps s w h with h | h
      · exact Or.inl (by simp [Pat.listAllVars, h])
      · exact Or.inr h
end

/-- Rename the listed variables in turn (lem:rename-var, applied once per
parameter). -/
def Expr.renameAll : Expr → List Var → List Var → Expr
  | e, x :: xs, z :: zs => (e.subst1 x (.var z)).renameAll xs zs
  | e, _, _ => e

/-- Substitute the listed values in turn (lem:subst-val, applied once per
parameter). -/
def Expr.substAll : Expr → List Var → List Val → Expr
  | e, z :: zs, v :: vs => (e.subst1 z v).substAll zs vs
  | e, _, _ => e

theorem Expr.subst1_eq_substP {e : Expr} {x : Var} {v : Val} (h : ∀ w ∈ v.vars, w ∉ e.bvars) :
    e.subst1 x v = e.substP (vecSubst [x] [v]) := by
  refine Expr.substV_eq_substP e _ fun y u hu w hw => ?_
  rw [vecSubst_cons, vecSubst_nil] at hu
  split_ifs at hu
  simp only [Option.some.injEq] at hu; subst hu; exact h w hw

theorem Expr.renameAll_eq : ∀ (e : Expr) (xs zs : List Var), xs.length = zs.length → zs.Nodup →
    (∀ z ∈ zs, z ∉ e.allVars) → (∀ z ∈ zs, z ∉ xs) →
    e.renameAll xs zs = e.substP (vecSubst xs (zs.map .var))
  | e, [], [], _, _, _, _ => by
    simp only [Expr.renameAll, List.map_nil]
    rw [show vecSubst [] [] = fun _ => none from funext fun y => vecSubst_nil _ y, Expr.substP_none]
  | e, x :: xs, z :: zs, hl, hnd, hze, hzx => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hzb : ∀ w ∈ (Val.var z).vars, w ∉ e.bvars := by
      intro w hw hb; simp [Val.vars] at hw; subst hw
      exact hze w List.mem_cons_self (Expr.bvars_sub e w hb)
    have h₁ := Expr.subst1_eq_substP (x := x) hzb
    have hfree : ∀ z' ∈ zs, z' ∉ (e.subst1 x (.var z)).allVars := by
      intro z' hz' h'
      rw [h₁] at h'
      rcases Expr.allVars_substP e _ z' h' with h' | ⟨y, u, hu, hw⟩
      · exact hze z' (List.mem_cons_of_mem _ hz') h'
      · rw [vecSubst_cons, vecSubst_nil] at hu
        split_ifs at hu
        simp only [Option.some.injEq] at hu; subst hu
        simp [Val.vars] at hw; subst hw
        exact (List.nodup_cons.1 hnd).1 hz'
    have hrf : RangeFree (vecSubst [x] [.var z]) e.bvars := by
      intro y u hu w hw
      rw [vecSubst_cons, vecSubst_nil] at hu
      split_ifs at hu
      simp only [Option.some.injEq] at hu; subst hu
      exact hzb w hw
    have hzn : vecSubst xs (zs.map .var) z = none := by
      simp only [vecSubst, Option.map_eq_none_iff, List.find?_eq_none]
      intro p hp he
      simp only [decide_eq_true_eq] at he
      exact hzx z List.mem_cons_self (List.mem_cons_of_mem _ (he ▸ (List.of_mem_zip hp).1))
    simp only [Expr.renameAll]
    rw [Expr.renameAll_eq _ xs zs hl (List.nodup_cons.1 hnd).2 hfree
      (fun z' hz' h' => hzx z' (List.mem_cons_of_mem _ hz') (List.mem_cons_of_mem _ h')), h₁,
      Expr.substP_comp _ _ _ hrf]
    congr 1
    funext y
    simp only [compSubst, vecSubst_cons, vecSubst_nil, List.map_cons]
    by_cases hy : y = x
    · simp only [hy, ↓reduceIte, Option.map_some, Option.orElse_some, Val.substV, hzn,
        Option.getD_none]
    · simp [hy]
  | e, [], _ :: _, hl, _, _, _ => by simp at hl
  | e, _ :: _, [], hl, _, _, _ => by simp at hl


theorem Val.substV_fix {v : Val} {s : Var → Option Val} (h : ∀ w ∈ v.vars, s w = none) : v.substV s = v := by
  cases v with
  | locval l => rfl
  | var y => simp only [Val.substV]; rw [h y (by simp [Val.vars])]; rfl

theorem vecSubst_not_mem {xs : List Var} {ws : List Val} {y : Var} (h : y ∉ xs) : vecSubst xs ws y = none := by
  simp only [vecSubst, Option.map_eq_none_iff, List.find?_eq_none]
  intro p hp he
  simp only [decide_eq_true_eq] at he
  exact h (he ▸ (List.of_mem_zip hp).1)

theorem Expr.substAll_eq : ∀ (e : Expr) (zs : List Var) (vs : List Val), zs.length = vs.length → zs.Nodup →
    (∀ v ∈ vs, ∀ w ∈ v.vars, w ∉ e.bvars) → (∀ v ∈ vs, ∀ z ∈ zs, z ∉ v.vars) →
    e.substAll zs vs = e.substP (vecSubst zs vs)
  | e, [], [], _, _, _, _ => by
    simp only [Expr.substAll]
    rw [show vecSubst [] [] = fun _ => none from funext fun y => vecSubst_nil _ y, Expr.substP_none]
  | e, z :: zs, v :: vs, hl, hnd, hvb, hvz => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hv : ∀ w ∈ v.vars, w ∉ e.bvars := hvb v List.mem_cons_self
    have h₁ := Expr.subst1_eq_substP (x := z) hv
    have hrf : RangeFree (vecSubst [z] [v]) e.bvars := by
      intro y u hu w hw
      rw [vecSubst_cons, vecSubst_nil] at hu
      split_ifs at hu
      simp only [Option.some.injEq] at hu; subst hu
      exact hv w hw
    simp only [Expr.substAll]
    rw [Expr.substAll_eq _ zs vs hl (List.nodup_cons.1 hnd).2
      (fun v' hv' => by rw [h₁, Expr.bvars_substP]; exact hvb v' (List.mem_cons_of_mem _ hv'))
      (fun v' hv' z' hz' => hvz v' (List.mem_cons_of_mem _ hv') z' (List.mem_cons_of_mem _ hz')), h₁,
      Expr.substP_comp _ _ _ hrf]
    congr 1
    funext y
    simp only [compSubst, vecSubst_cons, vecSubst_nil]
    by_cases hy : y = z
    · subst hy
      simp only [↓reduceIte, Option.map_some, Option.orElse_some, Option.some.injEq]
      exact Val.substV_fix fun w hw => vecSubst_not_mem fun hm =>
        hvz v List.mem_cons_self w (List.mem_cons_of_mem _ hm) hw
    · simp [hy]
  | e, [], _ :: _, hl, _, _, _ => by simp at hl
  | e, _ :: _, [], hl, _, _, _ => by simp at hl

theorem vecSubst_rename_then : ∀ (xs zs : List Var) (vs : List Val), xs.length = zs.length →
    zs.length = vs.length → ∀ (s : Var → Option Val), (∀ zj ∈ zs, s zj = vecSubst zs vs zj) → zs.Nodup →
    ∀ y, (vecSubst xs (zs.map .var) y).map (Val.substV s) = vecSubst xs vs y
  | [], [], [], _, _, _, _, _, y => by simp [vecSubst_nil]
  | x :: xs, z :: zs, v :: vs, h₁, h₂, s, hs, hnd, y => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h₁ h₂
    simp only [List.map_cons, vecSubst_cons]
    by_cases hy : y = x
    · simp only [hy, ↓reduceIte, Option.map_some, Val.substV, Option.some.injEq]
      rw [hs z List.mem_cons_self, vecSubst_cons, if_pos rfl]; rfl
    · simp only [hy, ↓reduceIte]
      refine vecSubst_rename_then xs zs vs h₁ h₂ s (fun zj hzj => ?_) (List.nodup_cons.1 hnd).2 y
      rw [hs zj (List.mem_cons_of_mem _ hzj), vecSubst_cons,
        if_neg (fun (he : zj = z) => (List.nodup_cons.1 hnd).1 (he ▸ hzj))]
  | [], _ :: _, _, h₁, _, _, _, _, _ => by simp at h₁
  | _ :: _, [], _, h₁, _, _, _, _, _ => by simp at h₁
  | _ :: _, _ :: _, [], _, h₂, _, _, _, _ => by simp at h₂
  | [], [], _ :: _, _, h₂, _, _, _, _ => by simp at h₂

/-- The parameter substitution identity. Renaming the parameters `x⃗` to variables `z⃗`
fresh for the term and for `x⃗`, then substituting the arguments `v⃗` for `z⃗`
one at a time, gives D-App's simultaneous `e[x⃗/v⃗]`, provided no argument
names a `z` or a variable the term binds. -/
theorem Expr.rename_then_subst (e : Expr) (xs zs : List Var) (vs : List Val)
    (h₁ : xs.length = zs.length) (h₂ : zs.length = vs.length) (hnd : zs.Nodup)
    (hze : ∀ z ∈ zs, z ∉ e.allVars) (hzx : ∀ z ∈ zs, z ∉ xs)
    (hvb : ∀ v ∈ vs, ∀ w ∈ v.vars, w ∉ e.bvars) (hvz : ∀ v ∈ vs, ∀ z ∈ zs, z ∉ v.vars) :
    (e.renameAll xs zs).substAll zs vs = e.substVec xs vs := by
  have hzb : RangeFree (vecSubst xs (zs.map .var)) e.bvars := by
    intro y u hu w hw hb
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hu
    have hmem := (List.of_mem_zip (List.mem_of_find?_eq_some hp)).2
    obtain ⟨z, hz, hzp⟩ := List.mem_map.1 hmem
    rw [← hzp] at hw; simp [Val.vars] at hw; subst hw
    exact hze w hz (Expr.bvars_sub e w hb)
  rw [Expr.renameAll_eq e xs zs h₁ hnd hze hzx,
    Expr.substAll_eq _ zs vs h₂ hnd (fun v hv => by rw [Expr.bvars_substP]; exact hvb v hv) hvz,
    Expr.substP_comp _ _ _ hzb, Expr.substVec,
    Expr.substV_eq_substP e _ (fun y u hu w hw => by
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hu
      exact hvb _ (List.of_mem_zip (List.mem_of_find?_eq_some hp)).2 w hw)]
  refine Expr.substP_congr e _ _ fun y hy => ?_
  have hyz : y ∉ zs := fun h => hze y h hy
  simp only [compSubst, vecSubst_not_mem hyz]
  rw [vecSubst_rename_then xs zs vs h₁ h₂ _ (fun _ _ => rfl) hnd y]
  cases vecSubst xs vs y <;> rfl

/-- The parameter substitution identity at closed arguments (the configuration's term is closed, so
D-App's arguments carry no variable): renaming the parameters to distinct
variables fresh for the term and for the parameters, then substituting the
arguments one at a time, is D-App's simultaneous substitution, syntactically.
Capture-avoiding renaming never fires. -/
theorem Expr.rename_then_subst_closed (e : Expr) (xs zs : List Var) (vs : List Val)
    (h₁ : xs.length = zs.length) (h₂ : zs.length = vs.length) (hnd : zs.Nodup)
    (hze : ∀ z ∈ zs, z ∉ e.allVars) (hzx : ∀ z ∈ zs, z ∉ xs)
    (hclosed : ∀ v ∈ vs, v.vars = []) :
    (e.renameAll xs zs).substAll zs vs = e.substVec xs vs :=
  Expr.rename_then_subst e xs zs vs h₁ h₂ hnd hze hzx
    (fun v hv w hw => by rw [hclosed v hv] at hw; cases hw)
    (fun v hv z _ hz => by rw [hclosed v hv] at hz; cases hz)

end SoCal

import RqcLean.Haar.Weingarten.GluingRegion

/-!
# Gluing two Haar twirls on overlapping regions (Schuster–Haferkamp–Huang Lemma 8, upper half, qudits)

Three subsystems `A, B, C` with bases `α, β, γ` (any finite dimensions `D_A, D_B, D_C`), `k` copies, index set
`Trip α β γ k = (Fin k → α) × (Fin k → β) × (Fin k → γ)`.  The twirls

* `twAB X = ∫ (U_{AB}^{⊗k} ⊗ 1_C) X (·)† dU_{AB}` (Haar on `U(α × β)`),
* `twBC X = ∫ (1_A ⊗ U_{BC}^{⊗k}) X (·)† dU_{BC}` (Haar on `U(β × γ)`),
* `twABC X = ∫ U^{⊗k} X U^{⊗k †} dU` (Haar on `U(α × β × γ)`)

satisfy, with the Gershgorin constants `γ_X = γ(D_X, k) = Π_{j<k} (1 + j/D_X) - 1` (`glueGamma`),

  **`twBC ∘ twAB ≤_CP (1 + γ_B) (1 + γ_{ABC}) / ((1 - γ_{AB}) (1 - γ_{BC})) · twABC`**  (`twBC_comp_twAB_cpLe`)

whenever `k ≤ D_B` and `γ_B < 1` (`k ≤ D_B` is needed for the Weingarten calculus; the other dimensions are at least
`D_B`).  If `2 k² ≤ D_B`, the constant is at most `exp (4 k² / D_B)` (`twBC_comp_twAB_cpLe_exp`).  This is the
upper half of the CP sandwich of SHH Lemma 8 (arXiv 2407.07754, Eq. (B.25)), for qudits of arbitrary dimension; it is
the gluing input of the additive form of Eisert's Lemma 4.4: by operator monotonicity of the logarithm it gives
`D(ρ ‖ F ρ) ≤ D(ρ ‖ P ρ) + log(1 + ε)` for the glued product `P`.

## Proof (SHH Appendix B.3, with the Weingarten absolute-sum identity replaced by Gram/Gershgorin)

1. `twAB ≤_CP (1 - γ_{AB})⁻¹ Φ_a^{AB}` and `twBC ≤_CP (1 - γ_{BC})⁻¹ Φ_a^{BC}` (`regionTwirl_cpLe_approxMap`).
2. `Φ_a^{BC} ∘ Φ_a^{AB} ≤_CP (1 + γ_B) Φ_a^{ABC}` (`approxMap_comp_cpLe`).  The Choi matrix of the composition is
   `D_{AB}^{-k} D_{BC}^{-k} Σ_{σ, τ} N_B(σ, τ) [j = (i_A σ, i_B σ, i_C τ)] [b = (a_A σ, a_B τ, a_C τ)]` with
   `N_B(σ, τ) = #{c : Fin k → β | c ∘ σ = c ∘ τ}` (`choi_approxMap_comp`).  Both sides are invariant under the
   simultaneous permutation of the copies, so it suffices to compare them at symmetric vectors `y`, where the
   composition gives `D_{AB}^{-k} D_{BC}^{-k} k! Σ_ρ N_B(ρ, 1) ⟨y, y ∘ R_ρ⟩` for coordinate permutations `R_ρ`, and
   `|⟨y, y ∘ R_ρ⟩| ≤ ‖y‖²`, `Σ_ρ N_B(ρ, 1) = D_B^k (1 + γ_B)`, `D_{AB} D_{BC} = D_B D_{ABC}`.
3. `Φ_a^{ABC} ≤_CP (1 + γ_{ABC}) twABC` (`approxMap_cpLe_regionTwirl`).

## Main results

* `Trip`, `eAB`, `eBC`, `eABC`, `twAB`, `twBC`, `twABC`, `glueConst`;
* `choi_approxMap_comp`, `approxMap_comp_cpLe`;
* `twBC_comp_twAB_cpLe` (explicit constant `glueConst`), `twBC_comp_twAB_cpLe_exp` (`exp (4 k² / D_B)` for
  `2 k² ≤ D_B`).
-/

open Equiv Equiv.Perm Finset
open scoped Matrix ComplexOrder InnerProductSpace

namespace Rqc.Weingarten

/-! ## Matrices of the form `c Σ_σ [v = act σ u]` -/

section PermSum

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-- the quadratic form of `c Σ_σ [v = act σ u]` at a symmetric vector is `c k! Σ_u ȳ_u y_u` -/
theorem qform_of_permSum_of_symm (act : Perm (Fin k) → X ≃ X) (c : ℂ) (M : Matrix X X ℂ)
    (hM : ∀ u v, M u v = c * ∑ σ : Perm (Fin k), if v = act σ u then 1 else 0)
    (y : X → ℂ) (hy : ∀ π u, y (act π u) = y u) :
    qform M y = c * ((Nat.factorial k : ℕ) : ℂ) * ∑ u, star (y u) * y u := by
  rw [qform_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h : ∑ v, M u v * y v = c * (((Nat.factorial k : ℕ) : ℂ) * y u) := by
    calc ∑ v, M u v * y v
        = ∑ σ : Perm (Fin k), c * ∑ v, (if v = act σ u then 1 else 0) * y v := by
          simp only [hM, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ σ : Perm (Fin k), c * y u := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp [ite_mul, hy]
      _ = c * (((Nat.factorial k : ℕ) : ℂ) * y u) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [h]
  ring

omit [Fintype X] in
/-- matrices `c Σ_σ [v = act σ u]` are invariant on the left -/
theorem permSum_left (act : Perm (Fin k) → X ≃ X) (hact : ∀ π ρ u, act π (act ρ u) = act (ρ * π) u)
    (c : ℂ) (M : Matrix X X ℂ) (hM : ∀ u v, M u v = c * ∑ σ : Perm (Fin k), if v = act σ u then 1 else 0)
    (π : Perm (Fin k)) (u v : X) : M (act π u) v = M u v := by
  rw [hM, hM]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => by rw [hact]; rfl

omit [Fintype X] in
/-- matrices `c Σ_σ [v = act σ u]` are invariant on the right -/
theorem permSum_right (act : Perm (Fin k) → X ≃ X) (hact : ∀ π ρ u, act π (act ρ u) = act (ρ * π) u)
    (hone : ∀ u, act 1 u = u)
    (c : ℂ) (M : Matrix X X ℂ) (hM : ∀ u v, M u v = c * ∑ σ : Perm (Fin k), if v = act σ u then 1 else 0)
    (π : Perm (Fin k)) (u v : X) : M u (act π v) = M u v := by
  rw [hM, hM]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun σ => ?_
  have hiff : act π v = act σ u ↔ v = act (σ * π⁻¹) u := by
    constructor
    · intro h
      have := congrArg (act π⁻¹) h
      rwa [hact, hact, mul_inv_cancel, hone] at this
    · intro h
      rw [h, hact, inv_mul_cancel_right]
  exact if_congr hiff rfl rfl

end PermSum

/-! ## Three subsystems -/

section Triple

variable (α β γ : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] (k : ℕ)

/-- the index set of `(ℂ^{α} ⊗ ℂ^{β} ⊗ ℂ^{γ})^{⊗k}`, split by subsystem -/
abbrev Trip := (Fin k → α) × (Fin k → β) × (Fin k → γ)

/-- the region `AB` with spectator `C` -/
def eAB : Trip α β γ k ≃ (Fin k → α × β) × (Fin k → γ) where
  toFun x := (fun m => (x.1 m, x.2.1 m), x.2.2)
  invFun p := (fun m => (p.1 m).1, fun m => (p.1 m).2, p.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- the region `BC` with spectator `A` -/
def eBC : Trip α β γ k ≃ (Fin k → β × γ) × (Fin k → α) where
  toFun x := (fun m => (x.2.1 m, x.2.2 m), x.1)
  invFun p := (p.2, fun m => (p.1 m).1, fun m => (p.1 m).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- the whole system `ABC` (trivial spectator) -/
def eABC : Trip α β γ k ≃ (Fin k → α × β × γ) × Unit where
  toFun x := (fun m => (x.1 m, x.2.1 m, x.2.2 m), ())
  invFun p := (fun m => (p.1 m).1, fun m => (p.1 m).2.1, fun m => (p.1 m).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- the Haar twirl of `U_{AB}^{⊗k} ⊗ 1_C` -/
noncomputable def twAB : Matrix (Trip α β γ k) (Trip α β γ k) ℂ →ₗ[ℂ] Matrix (Trip α β γ k) (Trip α β γ k) ℂ :=
  regionTwirl (α × β) k (eAB α β γ k)

/-- the Haar twirl of `1_A ⊗ U_{BC}^{⊗k}` -/
noncomputable def twBC : Matrix (Trip α β γ k) (Trip α β γ k) ℂ →ₗ[ℂ] Matrix (Trip α β γ k) (Trip α β γ k) ℂ :=
  regionTwirl (β × γ) k (eBC α β γ k)

/-- the Haar twirl of `U_{ABC}^{⊗k}` -/
noncomputable def twABC : Matrix (Trip α β γ k) (Trip α β γ k) ℂ →ₗ[ℂ] Matrix (Trip α β γ k) (Trip α β γ k) ℂ :=
  regionTwirl (α × β × γ) k (eABC α β γ k)

/-- the gluing constant `(1 + γ_B) (1 + γ_{ABC}) / ((1 - γ_{AB}) (1 - γ_{BC}))` -/
noncomputable def glueConst : ℝ :=
  (1 + glueGamma (Fintype.card β) k) * (1 + glueGamma (Fintype.card (α × β × γ)) k) /
    ((1 - glueGamma (Fintype.card (α × β)) k) * (1 - glueGamma (Fintype.card (β × γ)) k))

variable {α β γ k}

/-- the simultaneous permutation of the copies of all three subsystems -/
def permT (π : Perm (Fin k)) (x : Trip α β γ k) : Trip α β γ k := (x.1 ∘ π, x.2.1 ∘ π, x.2.2 ∘ π)

/-- `(i, a) ↦ (i ∘ π, a ∘ π)` on `Trip × Trip` -/
def tAct (π : Perm (Fin k)) : Trip α β γ k × Trip α β γ k ≃ Trip α β γ k × Trip α β γ k where
  toFun u := (permT π u.1, permT π u.2)
  invFun u := (permT π⁻¹ u.1, permT π⁻¹ u.2)
  left_inv u := by
    ext m <;> simp [permT]
  right_inv u := by
    ext m <;> simp [permT]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] in
theorem tAct_apply (π : Perm (Fin k)) (u : Trip α β γ k × Trip α β γ k) :
    tAct π u = (permT π u.1, permT π u.2) := rfl

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] in
theorem tAct_tAct (π ρ : Perm (Fin k)) (u : Trip α β γ k × Trip α β γ k) :
    tAct π (tAct ρ u) = tAct (ρ * π) u := rfl

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] in
theorem tAct_one (u : Trip α β γ k × Trip α β γ k) : tAct 1 u = u := rfl

/-- the three-permutation action `x ↦ (x_A ∘ σ_A, x_B ∘ σ_B, x_C ∘ σ_C)` -/
def mixT (x : Trip α β γ k) (σA σB σC : Perm (Fin k)) : Trip α β γ k := (x.1 ∘ σA, x.2.1 ∘ σB, x.2.2 ∘ σC)

variable (β) in
/-- `N_B(σ, τ) = #{c : Fin k → β | c ∘ σ = c ∘ τ}` -/
def ncnt (σ τ : Perm (Fin k)) : ℕ := (Finset.univ.filter fun c : Fin k → β => c ∘ ⇑σ = c ∘ ⇑τ).card

theorem ncnt_mul_left (π σ τ : Perm (Fin k)) : ncnt β (π * σ) (π * τ) = ncnt β σ τ := by
  unfold ncnt
  refine Finset.card_bij' (fun c _ => c ∘ ⇑π) (fun c _ => c ∘ ⇑π⁻¹) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    simpa [Function.comp_assoc, Perm.coe_mul] using hc
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have h : (c ∘ ⇑π⁻¹) ∘ ⇑(π * σ) = c ∘ ⇑σ := by funext m; simp
    have h' : (c ∘ ⇑π⁻¹) ∘ ⇑(π * τ) = c ∘ ⇑τ := by funext m; simp
    rw [h, h', hc]
  · intro c _; funext m; simp
  · intro c _; funext m; simp

theorem ncnt_mul_right (π σ τ : Perm (Fin k)) : ncnt β (σ * π) (τ * π) = ncnt β σ τ := by
  unfold ncnt
  congr 1
  refine Finset.filter_congr fun c _ => ?_
  simp only [Perm.coe_mul]
  constructor
  · intro h
    funext m
    have := congrFun h (π⁻¹ m)
    simpa using this
  · intro h
    rw [← Function.comp_assoc, h, Function.comp_assoc]

theorem ncnt_eq (σ τ : Perm (Fin k)) : ncnt β σ τ = ncnt β (σ * τ⁻¹) 1 := by
  rw [← ncnt_mul_right τ⁻¹ σ τ, mul_inv_cancel]

/-- `Σ_ρ N_B(ρ, 1) = D_B^k (1 + γ_B)` -/
theorem sum_ncnt_eq [Nonempty β] :
    ∑ ρ : Perm (Fin k), (ncnt β ρ 1 : ℝ) = (Fintype.card β : ℝ) ^ k * (1 + glueGamma (Fintype.card β) k) := by
  rw [← sum_pow_numCycles_eq Fintype.card_pos k]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h : ncnt β ρ 1 = Fintype.card β ^ numCycles ρ := by
    rw [numCycles_eq_card_parts_partition, ← card_fun_comp_perm_eq ρ, ncnt, Fintype.card_subtype]
    congr 1
  rw [h, Nat.cast_pow]

/-- decidable equality of pairs of `Trip` indices (not found by instance search through the `abbrev`) -/
instance instDecidableEqTripPair : DecidableEq (Trip α β γ k × Trip α β γ k) :=
  fun u v => (inferInstance : Decidable (u.1 = v.1 ∧ u.2 = v.2)) |>.byCases
    (fun h => isTrue (Prod.ext h.1 h.2)) (fun h => isFalse fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)

/-- the composite Choi formula -/
noncomputable def compChoi : Matrix (Trip α β γ k × Trip α β γ k) (Trip α β γ k × Trip α β γ k) ℂ :=
  Matrix.of fun u v => ((Fintype.card (α × β) : ℂ) ^ k)⁻¹ * ((Fintype.card (β × γ) : ℂ) ^ k)⁻¹ *
    ∑ σ : Perm (Fin k), ∑ τ : Perm (Fin k),
      (ncnt β σ τ : ℂ) * (if v.1 = mixT u.1 σ σ τ ∧ v.2 = mixT u.2 σ τ τ then 1 else 0)

/-! ### Entries of the lifted approximate Choi matrices -/

theorem zip_eq_comp_iff {δ ε : Type*} (f f' : Fin k → δ) (g g' : Fin k → ε) (σ : Perm (Fin k)) :
    ((fun m => (f m, g m)) = (fun m => (f' m, g' m)) ∘ ⇑σ) ↔ (f = f' ∘ ⇑σ ∧ g = g' ∘ ⇑σ) := by
  constructor
  · intro h
    exact ⟨funext fun m => congrArg Prod.fst (congrFun h m), funext fun m => congrArg Prod.snd (congrFun h m)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Fintype γ] in
theorem liftChoi_eAB_apply (i c j d : Trip α β γ k) :
    liftChoi (eAB α β γ k) (approxChoi (α × β) k) (i, c) (j, d)
      = ((Fintype.card (α × β) : ℂ) ^ k)⁻¹ * ∑ σ : Perm (Fin k),
          (if c.2.2 = i.2.2 then 1 else 0) * (if d.2.2 = j.2.2 then 1 else 0) *
          (if (j.1 = i.1 ∘ ⇑σ ∧ j.2.1 = i.2.1 ∘ ⇑σ) ∧ (d.1 = c.1 ∘ ⇑σ ∧ d.2.1 = c.2.1 ∘ ⇑σ) then 1 else 0) := by
  have e1 : liftChoi (eAB α β γ k) (approxChoi (α × β) k) (i, c) (j, d)
      = (if c.2.2 = i.2.2 then 1 else 0) * (if d.2.2 = j.2.2 then 1 else 0) *
        (((Fintype.card (α × β) : ℂ) ^ k)⁻¹ * ∑ σ : Perm (Fin k),
          if ((fun m => (j.1 m, j.2.1 m)), (fun m => (d.1 m, d.2.1 m)))
              = pairAct (α × β) σ ((fun m => (i.1 m, i.2.1 m)), (fun m => (c.1 m, c.2.1 m))) then 1 else 0) :=
    rfl
  rw [e1]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hiff : (((fun m => (j.1 m, j.2.1 m)), (fun m => (d.1 m, d.2.1 m)))
      = pairAct (α × β) σ ((fun m => (i.1 m, i.2.1 m)), (fun m => (c.1 m, c.2.1 m))))
      ↔ (j.1 = i.1 ∘ ⇑σ ∧ j.2.1 = i.2.1 ∘ ⇑σ) ∧ (d.1 = c.1 ∘ ⇑σ ∧ d.2.1 = c.2.1 ∘ ⇑σ) := by
    rw [pairAct_apply, Prod.mk.injEq, zip_eq_comp_iff, zip_eq_comp_iff]
  rw [if_congr hiff rfl rfl]
  ring

omit [Fintype α] in
theorem liftChoi_eBC_apply (c a d b : Trip α β γ k) :
    liftChoi (eBC α β γ k) (approxChoi (β × γ) k) (c, a) (d, b)
      = ((Fintype.card (β × γ) : ℂ) ^ k)⁻¹ * ∑ τ : Perm (Fin k),
          (if a.1 = c.1 then 1 else 0) * (if b.1 = d.1 then 1 else 0) *
          (if (d.2.1 = c.2.1 ∘ ⇑τ ∧ d.2.2 = c.2.2 ∘ ⇑τ) ∧ (b.2.1 = a.2.1 ∘ ⇑τ ∧ b.2.2 = a.2.2 ∘ ⇑τ) then 1 else 0) := by
  have e1 : liftChoi (eBC α β γ k) (approxChoi (β × γ) k) (c, a) (d, b)
      = (if a.1 = c.1 then 1 else 0) * (if b.1 = d.1 then 1 else 0) *
        (((Fintype.card (β × γ) : ℂ) ^ k)⁻¹ * ∑ τ : Perm (Fin k),
          if ((fun m => (d.2.1 m, d.2.2 m)), (fun m => (b.2.1 m, b.2.2 m)))
              = pairAct (β × γ) τ ((fun m => (c.2.1 m, c.2.2 m)), (fun m => (a.2.1 m, a.2.2 m))) then 1 else 0) :=
    rfl
  rw [e1]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hiff : (((fun m => (d.2.1 m, d.2.2 m)), (fun m => (b.2.1 m, b.2.2 m)))
      = pairAct (β × γ) τ ((fun m => (c.2.1 m, c.2.2 m)), (fun m => (a.2.1 m, a.2.2 m))))
      ↔ (d.2.1 = c.2.1 ∘ ⇑τ ∧ d.2.2 = c.2.2 ∘ ⇑τ) ∧ (b.2.1 = a.2.1 ∘ ⇑τ ∧ b.2.2 = a.2.2 ∘ ⇑τ) := by
    rw [pairAct_apply, Prod.mk.injEq, zip_eq_comp_iff, zip_eq_comp_iff]
  rw [if_congr hiff rfl rfl]
  ring

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] in
theorem zip3_eq_comp_iff (x y : Trip α β γ k) (σ : Perm (Fin k)) :
    ((fun m => (x.1 m, x.2.1 m, x.2.2 m)) = (fun m => (y.1 m, y.2.1 m, y.2.2 m)) ∘ ⇑σ) ↔ x = permT σ y := by
  constructor
  · intro h
    refine Prod.ext (funext fun m => congrArg Prod.fst (congrFun h m))
      (Prod.ext (funext fun m => congrArg (fun p => p.2.1) (congrFun h m))
        (funext fun m => congrArg (fun p => p.2.2) (congrFun h m)))
  · rintro rfl
    rfl

theorem liftChoi_eABC_apply (u v : Trip α β γ k × Trip α β γ k) :
    liftChoi (eABC α β γ k) (approxChoi (α × β × γ) k) u v
      = ((Fintype.card (α × β × γ) : ℂ) ^ k)⁻¹ * ∑ σ : Perm (Fin k), if v = tAct σ u then 1 else 0 := by
  simp only [liftChoi, approxChoi, Matrix.of_apply, eABC, Equiv.coe_fn_mk, pairAct_apply, Prod.mk.injEq,
    zip3_eq_comp_iff, ite_true, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [tAct_apply]
  exact if_congr ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩ rfl rfl

/-! ### The link sum -/

/-- the sum over the intermediate indices of the link product, for fixed `σ, τ` -/
theorem sum_link (σ τ : Perm (Fin k)) (i a j b : Trip α β γ k) :
    ∑ c : Trip α β γ k, ∑ d : Trip α β γ k,
      ((if c.2.2 = i.2.2 then (1 : ℂ) else 0) * (if d.2.2 = j.2.2 then 1 else 0) *
        (if (j.1 = i.1 ∘ ⇑σ ∧ j.2.1 = i.2.1 ∘ ⇑σ) ∧ (d.1 = c.1 ∘ ⇑σ ∧ d.2.1 = c.2.1 ∘ ⇑σ) then 1 else 0)) *
      ((if a.1 = c.1 then 1 else 0) * (if b.1 = d.1 then 1 else 0) *
        (if (d.2.1 = c.2.1 ∘ ⇑τ ∧ d.2.2 = c.2.2 ∘ ⇑τ) ∧ (b.2.1 = a.2.1 ∘ ⇑τ ∧ b.2.2 = a.2.2 ∘ ⇑τ) then 1 else 0))
      = (ncnt β σ τ : ℂ) * (if j = mixT i σ σ τ ∧ b = mixT a σ τ τ then 1 else 0) := by
  set F : Trip α β γ k → Trip α β γ k → ℂ := fun c d =>
    ((if c.2.2 = i.2.2 then (1 : ℂ) else 0) * (if d.2.2 = j.2.2 then 1 else 0) *
        (if (j.1 = i.1 ∘ ⇑σ ∧ j.2.1 = i.2.1 ∘ ⇑σ) ∧ (d.1 = c.1 ∘ ⇑σ ∧ d.2.1 = c.2.1 ∘ ⇑σ) then 1 else 0)) *
      ((if a.1 = c.1 then 1 else 0) * (if b.1 = d.1 then 1 else 0) *
        (if (d.2.1 = c.2.1 ∘ ⇑τ ∧ d.2.2 = c.2.2 ∘ ⇑τ) ∧ (b.2.1 = a.2.1 ∘ ⇑τ ∧ b.2.2 = a.2.2 ∘ ⇑τ) then 1 else 0))
    with hF
  -- step 1: `d` is determined by `c`
  have h1 : ∀ c, ∑ d, F c d = F c (c.1 ∘ ⇑σ, c.2.1 ∘ ⇑σ, j.2.2) := by
    intro c
    refine Finset.sum_eq_single _ (fun d _ hd => ?_) (by simp)
    by_cases e3 : d.2.2 = j.2.2
    · by_cases e1 : d.1 = c.1 ∘ ⇑σ
      · by_cases e2 : d.2.1 = c.2.1 ∘ ⇑σ
        · exact absurd (show d = (c.1 ∘ ⇑σ, c.2.1 ∘ ⇑σ, j.2.2) from Prod.ext e1 (Prod.ext e2 e3)) hd
        · simp [hF, e2]
      · simp [hF, e1]
    · simp [hF, e3]
  -- step 2: `c = (a_A, c_B, i_C)`
  have h2 : ∑ c, F c (c.1 ∘ ⇑σ, c.2.1 ∘ ⇑σ, j.2.2)
      = ∑ cB : Fin k → β, F (a.1, cB, i.2.2) (a.1 ∘ ⇑σ, cB ∘ ⇑σ, j.2.2) := by
    refine sum_eq_sum_comp_of_injective (fun cB => (a.1, cB, i.2.2)) ?_ _ ?_
    · intro x y h
      simpa using congrArg (fun p : Trip α β γ k => p.2.1) h
    · intro c hc
      by_cases e1 : a.1 = c.1
      · by_cases e3 : c.2.2 = i.2.2
        · exact absurd ⟨c.2.1, Prod.ext e1 (Prod.ext rfl e3.symm)⟩ hc
        · simp [hF, e3]
      · simp [hF, e1]
  -- step 3: evaluate the indicators
  have h3 : ∀ cB : Fin k → β, F (a.1, cB, i.2.2) (a.1 ∘ ⇑σ, cB ∘ ⇑σ, j.2.2)
      = if (j = mixT i σ σ τ ∧ b = mixT a σ τ τ) ∧ cB ∘ ⇑σ = cB ∘ ⇑τ then 1 else 0 := by
    intro cB
    have hiff : ((j.1 = i.1 ∘ ⇑σ ∧ j.2.1 = i.2.1 ∘ ⇑σ) ∧ (b.1 = a.1 ∘ ⇑σ) ∧
        ((cB ∘ ⇑σ = cB ∘ ⇑τ ∧ j.2.2 = i.2.2 ∘ ⇑τ) ∧ (b.2.1 = a.2.1 ∘ ⇑τ ∧ b.2.2 = a.2.2 ∘ ⇑τ)))
        ↔ (j = mixT i σ σ τ ∧ b = mixT a σ τ τ) ∧ cB ∘ ⇑σ = cB ∘ ⇑τ := by
      simp only [mixT, Prod.ext_iff]
      tauto
    rw [hF]
    simp only [ite_true, one_mul, mul_one, and_true]
    rw [← if_congr hiff (rfl : (1 : ℂ) = 1) (rfl : (0 : ℂ) = 0)]
    by_cases hA : j.1 = i.1 ∘ ⇑σ ∧ j.2.1 = i.2.1 ∘ ⇑σ
    · by_cases hB : b.1 = a.1 ∘ ⇑σ
      · by_cases hC : (cB ∘ ⇑σ = cB ∘ ⇑τ ∧ j.2.2 = i.2.2 ∘ ⇑τ) ∧ (b.2.1 = a.2.1 ∘ ⇑τ ∧ b.2.2 = a.2.2 ∘ ⇑τ)
        · simp [hA, hB, hC]
        · simp [hA, hB, hC]
      · simp [hA, hB]
    · simp [hA]
  rw [Finset.sum_congr rfl fun c _ => h1 c, h2]
  simp only [h3]
  by_cases hR : j = mixT i σ σ τ ∧ b = mixT a σ τ τ
  · simp only [hR, true_and]
    rw [Finset.sum_boole, ncnt]
    simp
  · simp [hR]

/-- **The Choi matrix of `Φ_a^{BC} ∘ Φ_a^{AB}`** -/
theorem choi_approxMap_comp :
    choi (approxMap (β × γ) k (eBC α β γ k) ∘ₗ approxMap (α × β) k (eAB α β γ k)) = compChoi := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [choi_comp]
  set C : ℂ := ((Fintype.card (α × β) : ℂ) ^ k)⁻¹ * ((Fintype.card (β × γ) : ℂ) ^ k)⁻¹ with hC
  set G : Trip α β γ k → Trip α β γ k → Perm (Fin k) → Perm (Fin k) → ℂ := fun c d σ τ =>
    ((if c.2.2 = i.2.2 then (1 : ℂ) else 0) * (if d.2.2 = j.2.2 then 1 else 0) *
      (if (j.1 = i.1 ∘ ⇑σ ∧ j.2.1 = i.2.1 ∘ ⇑σ) ∧ (d.1 = c.1 ∘ ⇑σ ∧ d.2.1 = c.2.1 ∘ ⇑σ) then 1 else 0)) *
    ((if a.1 = c.1 then 1 else 0) * (if b.1 = d.1 then 1 else 0) *
      (if (d.2.1 = c.2.1 ∘ ⇑τ ∧ d.2.2 = c.2.2 ∘ ⇑τ) ∧ (b.2.1 = a.2.1 ∘ ⇑τ ∧ b.2.2 = a.2.2 ∘ ⇑τ)
        then 1 else 0)) with hG
  have h : ∀ c d : Trip α β γ k,
      choi (approxMap (α × β) k (eAB α β γ k)) (i, c) (j, d) * choi (approxMap (β × γ) k (eBC α β γ k)) (c, a) (d, b)
        = C * ∑ σ : Perm (Fin k), ∑ τ : Perm (Fin k), G c d σ τ := by
    intro c d
    rw [choi_approxMap, choi_approxMap, liftChoi_eAB_apply, liftChoi_eBC_apply, mul_mul_mul_comm,
      Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => h c d]
  have hswap : ∑ c, ∑ d, C * ∑ σ : Perm (Fin k), ∑ τ : Perm (Fin k), G c d σ τ
      = C * ∑ σ : Perm (Fin k), ∑ τ : Perm (Fin k), ∑ c, ∑ d, G c d σ τ := by
    calc ∑ c, ∑ d, C * ∑ σ : Perm (Fin k), ∑ τ : Perm (Fin k), G c d σ τ
        = C * ∑ c, ∑ d, ∑ σ : Perm (Fin k), ∑ τ : Perm (Fin k), G c d σ τ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
      _ = C * ∑ σ : Perm (Fin k), ∑ τ : Perm (Fin k), ∑ c, ∑ d, G c d σ τ := by
          congr 1
          calc ∑ c, ∑ d, ∑ σ : Perm (Fin k), ∑ τ : Perm (Fin k), G c d σ τ
              = ∑ c, ∑ σ : Perm (Fin k), ∑ d, ∑ τ : Perm (Fin k), G c d σ τ :=
                Finset.sum_congr rfl fun c _ => Finset.sum_comm
            _ = ∑ σ : Perm (Fin k), ∑ c, ∑ d, ∑ τ : Perm (Fin k), G c d σ τ := Finset.sum_comm
            _ = ∑ σ : Perm (Fin k), ∑ c, ∑ τ : Perm (Fin k), ∑ d, G c d σ τ :=
                Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
            _ = ∑ σ : Perm (Fin k), ∑ τ : Perm (Fin k), ∑ c, ∑ d, G c d σ τ :=
                Finset.sum_congr rfl fun σ _ => Finset.sum_comm
  rw [hswap, compChoi, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => sum_link σ τ i a j b

/-! ### Invariance and the symmetric-vector bound -/

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] in
theorem mixT_permT (x : Trip α β γ k) (π σA σB σC : Perm (Fin k)) :
    mixT (permT π x) σA σB σC = mixT x (π * σA) (π * σB) (π * σC) := rfl

theorem compChoi_left (π : Perm (Fin k)) (u v : Trip α β γ k × Trip α β γ k) :
    compChoi (tAct π u) v = compChoi u v := by
  simp only [compChoi, Matrix.of_apply, tAct_apply, mixT_permT]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun τ => ?_
  simp only [Equiv.coe_mulLeft, ncnt_mul_left]
  rfl

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] in
theorem permT_eq_mixT_iff (x y : Trip α β γ k) (π σA σB σC : Perm (Fin k)) :
    permT π x = mixT y σA σB σC ↔ x = mixT y (σA * π⁻¹) (σB * π⁻¹) (σC * π⁻¹) := by
  simp only [permT, mixT, Prod.mk.injEq, Perm.coe_mul]
  rw [comp_perm_eq_iff, comp_perm_eq_iff (x.2.1), comp_perm_eq_iff (x.2.2)]
  simp only [Function.comp_assoc, Perm.coe_inv]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact Prod.ext h1 (Prod.ext h2 h3)
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩

theorem compChoi_right (π : Perm (Fin k)) (u v : Trip α β γ k × Trip α β γ k) :
    compChoi u (tAct π v) = compChoi u v := by
  simp only [compChoi, Matrix.of_apply, tAct_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun σ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun τ => ?_
  simp only [Equiv.coe_mulRight, ncnt_mul_right, permT_eq_mixT_iff]
  rfl

/-- the coordinate permutation `R_ρ (i, a) = ((i_A ρ, i_B ρ, i_C), (a_A ρ, a_B, a_C))` -/
def rAct (ρ : Perm (Fin k)) : Trip α β γ k × Trip α β γ k ≃ Trip α β γ k × Trip α β γ k where
  toFun u := (mixT u.1 ρ ρ 1, mixT u.2 ρ 1 1)
  invFun u := (mixT u.1 ρ⁻¹ ρ⁻¹ 1, mixT u.2 ρ⁻¹ 1 1)
  left_inv u := by ext m <;> simp [mixT]
  right_inv u := by ext m <;> simp [mixT]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] in
theorem tAct_mix (σ τ : Perm (Fin k)) (u : Trip α β γ k × Trip α β γ k) :
    tAct τ⁻¹ (mixT u.1 σ σ τ, mixT u.2 σ τ τ) = rAct (σ * τ⁻¹) u := by
  ext m <;> simp [tAct_apply, rAct, permT, mixT]

/-- at a symmetric vector: `⟨y, J y⟩ = D_{AB}^{-k} D_{BC}^{-k} k! Σ_ρ N_B(ρ, 1) ⟨y, y ∘ R_ρ⟩` -/
theorem qform_compChoi_of_symm (y : Trip α β γ k × Trip α β γ k → ℂ) (hy : ∀ π u, y (tAct π u) = y u) :
    qform compChoi y = ((Fintype.card (α × β) : ℂ) ^ k)⁻¹ * ((Fintype.card (β × γ) : ℂ) ^ k)⁻¹ *
      ((Nat.factorial k : ℕ) : ℂ) * ∑ ρ : Perm (Fin k), (ncnt β ρ 1 : ℂ) * ∑ u, star (y u) * y (rAct ρ u) := by
  have hv : ∀ (u : Trip α β γ k × Trip α β γ k) (σ τ : Perm (Fin k)), ∑ v : Trip α β γ k × Trip α β γ k,
      (ncnt β σ τ : ℂ) * (if v.1 = mixT u.1 σ σ τ ∧ v.2 = mixT u.2 σ τ τ then 1 else 0) * y v
      = (ncnt β (σ * τ⁻¹) 1 : ℂ) * y (rAct (σ * τ⁻¹) u) := by
    intro u σ τ
    rw [Finset.sum_eq_single (mixT u.1 σ σ τ, mixT u.2 σ τ τ)]
    · rw [ite_eq_left ⟨rfl, rfl⟩, mul_one, ncnt_eq, ← hy τ⁻¹, tAct_mix]
    · intro v _ hv
      have : ¬ (v.1 = mixT u.1 σ σ τ ∧ v.2 = mixT u.2 σ τ τ) := fun h => hv (Prod.ext h.1 h.2)
      rw [ite_eq_right this]
      ring
    · simp
  have hrow : ∀ u, ∑ v, compChoi u v * y v
      = ((Fintype.card (α × β) : ℂ) ^ k)⁻¹ * ((Fintype.card (β × γ) : ℂ) ^ k)⁻¹ *
        (((Nat.factorial k : ℕ) : ℂ) * ∑ ρ : Perm (Fin k), (ncnt β ρ 1 : ℂ) * y (rAct ρ u)) := by
    intro u
    have h1 : ∑ v, compChoi u v * y v
        = ((Fintype.card (α × β) : ℂ) ^ k)⁻¹ * ((Fintype.card (β × γ) : ℂ) ^ k)⁻¹ *
          ∑ σ : Perm (Fin k), ∑ τ : Perm (Fin k), ∑ v : Trip α β γ k × Trip α β γ k,
            (ncnt β σ τ : ℂ) * (if v.1 = mixT u.1 σ σ τ ∧ v.2 = mixT u.2 σ τ τ then 1 else 0) * y v := by
      simp only [compChoi, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun v _ => by ring
    rw [h1]
    congr 1
    simp only [hv]
    have h2 : ∀ σ : Perm (Fin k), ∑ τ : Perm (Fin k), (ncnt β (σ * τ⁻¹) 1 : ℂ) * y (rAct (σ * τ⁻¹) u)
        = ∑ ρ : Perm (Fin k), (ncnt β ρ 1 : ℂ) * y (rAct ρ u) := fun σ =>
      Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft σ)) _ _ fun τ => rfl
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [qform_eq_sum_mul]
  simp only [hrow, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun u _ => by ring

/-- the real part of `Σ_u ȳ_u y_u` is the squared norm -/
theorem re_sum_star_mul_self {Y : Type*} [Fintype Y] (y : Y → ℂ) :
    (∑ u, star (y u) * y u).re = ‖(WithLp.toLp 2 y : EuclideanSpace ℂ Y)‖ ^ 2 := by
  rw [sum_star_mul_eq_inner, ← RCLike.re_to_complex, inner_self_eq_norm_sq]

/-- `re Σ_u ȳ_u y_{R u} ≤ ‖y‖²` for a permutation `R` of the coordinates -/
theorem re_sum_star_mul_comp_le {Y : Type*} [Fintype Y] (y : Y → ℂ) (R : Y ≃ Y) :
    (∑ u, star (y u) * y (R u)).re ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℂ Y)‖ ^ 2 := by
  have h := sum_star_mul_eq_inner y (y ∘ R)
  simp only [Function.comp_apply] at h
  rw [h]
  refine (Complex.re_le_norm _).trans ?_
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_toLp_comp_equiv, sq]

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem card_mul_card (k : ℕ) :
    ((Fintype.card (α × β) : ℝ) ^ k)⁻¹ * ((Fintype.card (β × γ) : ℝ) ^ k)⁻¹ * (Fintype.card β : ℝ) ^ k
      = ((Fintype.card (α × β × γ) : ℝ) ^ k)⁻¹ := by
  simp only [Fintype.card_prod, Nat.cast_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card β) with hB | hB
  · rw [hB]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · simp [zero_pow hk.ne']
  · have : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
    field_simp

/-- **The composite approximate twirl at the quadratic-form level**:
`re ⟨x, J_{BC∘AB} x⟩ ≤ (1 + γ_B) re ⟨x, J_a^{ABC} x⟩` -/
theorem re_qform_compChoi_le [Nonempty β] (x : Trip α β γ k × Trip α β γ k → ℂ) :
    (qform compChoi x).re
      ≤ (1 + glueGamma (Fintype.card β) k) * (qform (liftChoi (eABC α β γ k) (approxChoi (α × β × γ) k)) x).re := by
  set J3 := liftChoi (eABC α β γ k) (approxChoi (α × β × γ) k)
  have hJ3 : ∀ u v, J3 u v = ((Fintype.card (α × β × γ) : ℂ) ^ k)⁻¹ *
      ∑ σ : Perm (Fin k), if v = tAct σ u then 1 else 0 := fun u v => liftChoi_eABC_apply u v
  set act : Perm (Fin k) → Trip α β γ k × Trip α β γ k ≃ Trip α β γ k × Trip α β γ k := tAct with hact_def
  have hact : ∀ (π ρ : Perm (Fin k)) (u : Trip α β γ k × Trip α β γ k),
      act π (act ρ u) = act (ρ * π) u := fun π ρ u => tAct_tAct π ρ u
  set y := symmVec act x
  have hy : ∀ π u, y (act π u) = y u := symmVec_act act hact x
  have hC := qform_symmVec act compChoi compChoi_left compChoi_right x
  have hA := qform_symmVec act J3 (permSum_left act hact _ J3 hJ3)
    (permSum_right act hact tAct_one _ J3 hJ3) x
  rw [qform_compChoi_of_symm y hy] at hC
  rw [qform_of_permSum_of_symm act _ J3 hJ3 y hy] at hA
  have hf : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  -- real parts of the symmetrized identities
  have hC' : (Nat.factorial k : ℝ) ^ 2 * (qform compChoi x).re
      = ((Fintype.card (α × β) : ℝ) ^ k)⁻¹ * ((Fintype.card (β × γ) : ℝ) ^ k)⁻¹ * (Nat.factorial k : ℝ) *
        ∑ ρ : Perm (Fin k), (ncnt β ρ 1 : ℝ) * (∑ u, star (y u) * y (rAct ρ u)).re := by
    have := congrArg Complex.re hC
    have e1 : ((Nat.factorial k : ℕ) : ℂ) ^ 2 * qform compChoi x = (((Nat.factorial k : ℝ) ^ 2 : ℝ) : ℂ) * qform compChoi x := by
      push_cast; ring
    rw [e1, Complex.re_ofReal_mul] at this
    rw [← this]
    have e2 : ((Fintype.card (α × β) : ℂ) ^ k)⁻¹ * ((Fintype.card (β × γ) : ℂ) ^ k)⁻¹ *
        ((Nat.factorial k : ℕ) : ℂ) = ((((Fintype.card (α × β) : ℝ) ^ k)⁻¹ *
          ((Fintype.card (β × γ) : ℝ) ^ k)⁻¹ * (Nat.factorial k : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [e2, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [show (ncnt β ρ 1 : ℂ) = ((ncnt β ρ 1 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  have hA' : (Nat.factorial k : ℝ) ^ 2 * (qform J3 x).re = ((Fintype.card (α × β × γ) : ℝ) ^ k)⁻¹ * (Nat.factorial k : ℝ) * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Trip α β γ k × Trip α β γ k))‖ ^ 2 := by
    have := congrArg Complex.re hA
    have e1 : ((Nat.factorial k : ℕ) : ℂ) ^ 2 * qform J3 x = (((Nat.factorial k : ℝ) ^ 2 : ℝ) : ℂ) * qform J3 x := by
      push_cast; ring
    rw [e1, Complex.re_ofReal_mul] at this
    rw [← this]
    have e2 : ((Fintype.card (α × β × γ) : ℂ) ^ k)⁻¹ * ((Nat.factorial k : ℕ) : ℂ)
        = ((((Fintype.card (α × β × γ) : ℝ) ^ k)⁻¹ * (Nat.factorial k : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [e2, Complex.re_ofReal_mul, re_sum_star_mul_self]
  -- the bound at the symmetric vector
  have hsum : ∑ ρ : Perm (Fin k), (ncnt β ρ 1 : ℝ) * (∑ u, star (y u) * y (rAct ρ u)).re
      ≤ (Fintype.card β : ℝ) ^ k * (1 + glueGamma (Fintype.card β) k) * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Trip α β γ k × Trip α β γ k))‖ ^ 2 := by
    calc ∑ ρ : Perm (Fin k), (ncnt β ρ 1 : ℝ) * (∑ u, star (y u) * y (rAct ρ u)).re
        ≤ ∑ ρ : Perm (Fin k), (ncnt β ρ 1 : ℝ) * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Trip α β γ k × Trip α β γ k))‖ ^ 2 :=
          Finset.sum_le_sum fun ρ _ =>
            mul_le_mul_of_nonneg_left (re_sum_star_mul_comp_le y (rAct ρ)) (Nat.cast_nonneg _)
      _ = (Fintype.card β : ℝ) ^ k * (1 + glueGamma (Fintype.card β) k) * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Trip α β γ k × Trip α β γ k))‖ ^ 2 := by
          rw [← Finset.sum_mul, sum_ncnt_eq]
  have hc0 : 0 ≤ ((Fintype.card (α × β) : ℝ) ^ k)⁻¹ * ((Fintype.card (β × γ) : ℝ) ^ k)⁻¹ * (Nat.factorial k : ℝ) := by positivity
  have key : (Nat.factorial k : ℝ) ^ 2 * (qform compChoi x).re
      ≤ (Nat.factorial k : ℝ) ^ 2 * ((1 + glueGamma (Fintype.card β) k) * (qform J3 x).re) := by
    rw [hC', mul_left_comm, hA']
    calc ((Fintype.card (α × β) : ℝ) ^ k)⁻¹ * ((Fintype.card (β × γ) : ℝ) ^ k)⁻¹ * (Nat.factorial k : ℝ) *
          ∑ ρ : Perm (Fin k), (ncnt β ρ 1 : ℝ) * (∑ u, star (y u) * y (rAct ρ u)).re
        ≤ ((Fintype.card (α × β) : ℝ) ^ k)⁻¹ * ((Fintype.card (β × γ) : ℝ) ^ k)⁻¹ * (Nat.factorial k : ℝ) *
          ((Fintype.card β : ℝ) ^ k * (1 + glueGamma (Fintype.card β) k) * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Trip α β γ k × Trip α β γ k))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hc0
      _ = (1 + glueGamma (Fintype.card β) k) * (((Fintype.card (α × β × γ) : ℝ) ^ k)⁻¹ * (Nat.factorial k : ℝ) * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Trip α β γ k × Trip α β γ k))‖ ^ 2) := by
          rw [← card_mul_card (α := α) (β := β) (γ := γ) k]
          ring
  exact le_of_mul_le_mul_left key (by positivity)

/-- `card β ≤ card (α × β)` -/
theorem card_le_card_prod_left (δ ε : Type*) [Fintype δ] [Fintype ε] [Nonempty δ] :
    Fintype.card ε ≤ Fintype.card (δ × ε) := by
  rw [Fintype.card_prod]
  exact Nat.le_mul_of_pos_left _ Fintype.card_pos

/-- `card β ≤ card (β × γ)` -/
theorem card_le_card_prod_right (δ ε : Type*) [Fintype δ] [Fintype ε] [Nonempty ε] :
    Fintype.card δ ≤ Fintype.card (δ × ε) := by
  rw [Fintype.card_prod]
  exact Nat.le_mul_of_pos_right _ Fintype.card_pos

theorem card_le_card_trip (α β γ : Type*) [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty γ] :
    Fintype.card β ≤ Fintype.card (α × β × γ) :=
  (card_le_card_prod_right β γ).trans (card_le_card_prod_left α (β × γ))

variable [Nonempty α] [Nonempty β] [Nonempty γ]

/-- **`Φ_a^{BC} ∘ Φ_a^{AB} ≤_CP (1 + γ_B) Φ_a^{ABC}`** (`k ≤ D_B`) -/
theorem approxMap_comp_cpLe (hk : k ≤ Fintype.card β) :
    CPLe (approxMap (β × γ) k (eBC α β γ k) ∘ₗ approxMap (α × β) k (eAB α β γ k))
      ((((1 + glueGamma (Fintype.card β) k) : ℝ) : ℂ) • approxMap (α × β × γ) k (eABC α β γ k)) := by
  have hAB : k ≤ Fintype.card (α × β) := hk.trans (card_le_card_prod_left α β)
  have hBC : k ≤ Fintype.card (β × γ) := hk.trans (card_le_card_prod_right β γ)
  have hcp : IsCP (approxMap (β × γ) k (eBC α β γ k) ∘ₗ approxMap (α × β) k (eAB α β γ k)) :=
    (isCP_approxMap hBC _).comp (isCP_approxMap hAB _)
  refine cpLe_of_re_qform_le ?_ fun x => ?_
  · rw [choi_smul, choi_approxMap]
    exact (isHermitian_real_smul (isHermitian_liftChoi _ isHermitian_approxChoi) _).sub
      hcp.posSemidef_choi.isHermitian
  · rw [choi_smul, qform_smul, choi_approxMap, choi_approxMap_comp, Complex.re_ofReal_mul]
    exact re_qform_compChoi_le x

/-- monotonicity of `c • T` in a real scalar `c`, for a CP map `T` -/
theorem cpLe_real_smul_of_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {T : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hT : IsCP T) {c c' : ℝ} (h : c ≤ c') :
    CPLe ((c : ℂ) • T) ((c' : ℂ) • T) := by
  have h' : (c' : ℂ) • T - (c : ℂ) • T = ((c' - c : ℝ) : ℂ) • T := by
    rw [Complex.ofReal_sub]
    exact (sub_smul _ _ _).symm
  unfold CPLe
  rw [h']
  exact hT.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr h))

/-- the chain of CP comparisons behind the gluing lemma, for abstract maps -/
theorem cpLe_glue_chain {n : Type*} [Fintype n] [DecidableEq n]
    {T1 T2 T3 A1 A2 A3 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {c1 c2 c3 c4 : ℝ}
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hT1 : IsCP T1) (hA2 : IsCP A2)
    (h1 : CPLe T1 ((c1 : ℂ) • A1)) (h2 : CPLe T2 ((c2 : ℂ) • A2)) (h3 : CPLe (A2 ∘ₗ A1) ((c3 : ℂ) • A3))
    (h4 : CPLe A3 ((c4 : ℂ) • T3)) :
    CPLe (T2 ∘ₗ T1) (((c2 * c1 * c3 * c4 : ℝ) : ℂ) • T3) := by
  have h12 : CPLe (T2 ∘ₗ T1) (((c2 : ℂ) • A2) ∘ₗ ((c1 : ℂ) • A1)) :=
    CPLe.comp (hA2.smul (Complex.zero_le_real.mpr hc2)) hT1 h2 h1
  have hcomp : ((c2 : ℂ) • A2) ∘ₗ ((c1 : ℂ) • A1) = ((c2 : ℂ) * c1) • (A2 ∘ₗ A1) := by
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
    rw [mul_comm]
  rw [hcomp] at h12
  have p21 : (0 : ℂ) ≤ (c2 : ℂ) * c1 := by
    rw [← Complex.ofReal_mul]; exact Complex.zero_le_real.mpr (mul_nonneg hc2 hc1)
  have p213 : (0 : ℂ) ≤ (c2 : ℂ) * c1 * c3 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact Complex.zero_le_real.mpr (mul_nonneg (mul_nonneg hc2 hc1) hc3)
  have h3' : CPLe (((c2 : ℂ) * c1) • (A2 ∘ₗ A1)) (((c2 : ℂ) * c1 * c3) • A3) := by
    have := h3.smul p21
    rwa [smul_smul] at this
  have h4' : CPLe (((c2 : ℂ) * c1 * c3) • A3) (((c2 : ℂ) * c1 * c3 * c4) • T3) := by
    have := h4.smul p213
    rwa [smul_smul] at this
  have hfin := (h12.trans h3').trans h4'
  have e : ((c2 * c1 * c3 * c4 : ℝ) : ℂ) = (c2 : ℂ) * c1 * c3 * c4 := by push_cast; ring
  rw [e]
  exact hfin

/-- **Gluing two Haar twirls (SHH Lemma 8, upper CP half, qudits).**  For `k ≤ D_B` and `γ(D_B, k) < 1`:
`twBC ∘ twAB ≤_CP glueConst · twABC` with
`glueConst = (1 + γ_B) (1 + γ_{ABC}) / ((1 - γ_{AB}) (1 - γ_{BC}))`, `γ_X = Π_{j<k} (1 + j/D_X) - 1`. -/
theorem twBC_comp_twAB_cpLe (hk : k ≤ Fintype.card β) (hγ : glueGamma (Fintype.card β) k < 1) :
    CPLe (twBC α β γ k ∘ₗ twAB α β γ k) (((glueConst α β γ k : ℝ) : ℂ) • twABC α β γ k) := by
  have hB : 0 < Fintype.card β := Fintype.card_pos
  have hAB : k ≤ Fintype.card (α × β) := hk.trans (card_le_card_prod_left α β)
  have hBC : k ≤ Fintype.card (β × γ) := hk.trans (card_le_card_prod_right β γ)
  have hABC : k ≤ Fintype.card (α × β × γ) := hk.trans (card_le_card_trip α β γ)
  have gAB : glueGamma (Fintype.card (α × β)) k < 1 :=
    (glueGamma_anti hB (card_le_card_prod_left α β)).trans_lt hγ
  have gBC : glueGamma (Fintype.card (β × γ)) k < 1 :=
    (glueGamma_anti hB (card_le_card_prod_right β γ)).trans_lt hγ
  have gABC : glueGamma (Fintype.card (α × β × γ)) k < 1 :=
    (glueGamma_anti hB (card_le_card_trip α β γ)).trans_lt hγ
  have hconst : glueConst α β γ k = (1 - glueGamma (Fintype.card (β × γ)) k)⁻¹ *
      (1 - glueGamma (Fintype.card (α × β)) k)⁻¹ * (1 + glueGamma (Fintype.card β) k) *
      (1 + glueGamma (Fintype.card (α × β × γ)) k) := by
    rw [glueConst, div_eq_mul_inv, mul_inv]
    ring
  rw [hconst]
  exact cpLe_glue_chain (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith))
    (by linarith [glueGamma_nonneg (Fintype.card β) k]) (isCP_regionTwirl _) (isCP_approxMap hBC _)
    (regionTwirl_cpLe_approxMap hAB gAB _) (regionTwirl_cpLe_approxMap hBC gBC _)
    (approxMap_comp_cpLe hk) (approxMap_cpLe_regionTwirl hABC gABC.le _)

end Triple

/-! ## The constant for `2 k² ≤ D_B` -/

section Exp

theorem one_le_cube_mul_two_sub {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 4 / 3) : 1 ≤ t ^ 3 * (2 - t) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2), mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1)) (sub_nonneg.mpr h2)]

theorem exp_quarter_le : Real.exp (1 / 4) ≤ 4 / 3 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
  linarith [show (1 : ℝ) / (1 - 1 / 4) = 4 / 3 by norm_num]

/-- `(t / (2 - t))² ≤ t⁸` for `1 ≤ t ≤ 4/3` -/
theorem sq_div_two_sub_le_pow {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 4 / 3) : t * t / ((2 - t) * (2 - t)) ≤ t ^ 8 := by
  have hpos : 0 < 2 - t := by linarith
  have hc := one_le_cube_mul_two_sub h1 h2
  rw [div_le_iff₀ (mul_pos hpos hpos)]
  have ht : 0 ≤ t := by linarith
  have : t * t * 1 ≤ t * t * ((t ^ 3 * (2 - t)) * (t ^ 3 * (2 - t))) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  nlinarith [this]

/-- the bound `1 + γ(D, k) ≤ exp (k² / (2 D'))` for `D' ≤ D` -/
theorem one_add_glueGamma_le_exp_of_le {D D' k : ℕ} (hD' : 0 < D') (h : D' ≤ D) :
    1 + glueGamma D k ≤ Real.exp ((k : ℝ) ^ 2 / (2 * D')) := by
  refine (one_add_glueGamma_le_exp D k).trans (Real.exp_le_exp.mpr ?_)
  have hD'r : (0 : ℝ) < D' := by exact_mod_cast hD'
  have hle : (D' : ℝ) ≤ D := by exact_mod_cast h
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * k ^ 2)]

end Exp

section TripleExp

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] {k : ℕ} [Nonempty α] [Nonempty β] [Nonempty γ]

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
/-- for `2 k² ≤ D_B`: `glueConst ≤ exp (4 k² / D_B)` -/
theorem glueConst_le_exp (h2k : 2 * k ^ 2 ≤ Fintype.card β) :
    glueConst α β γ k ≤ Real.exp (4 * (k : ℝ) ^ 2 / Fintype.card β) := by
  have hB : 0 < Fintype.card β := Fintype.card_pos
  have hBr : (0 : ℝ) < Fintype.card β := by exact_mod_cast hB
  set t := Real.exp ((k : ℝ) ^ 2 / (2 * Fintype.card β)) with ht
  have hx : (k : ℝ) ^ 2 / (2 * Fintype.card β) ≤ 1 / 4 := by
    rw [div_le_iff₀ (mul_pos two_pos hBr)]
    have : (2 * (k : ℝ) ^ 2) ≤ Fintype.card β := by exact_mod_cast h2k
    linarith
  have ht1 : 1 ≤ t := Real.one_le_exp (by positivity)
  have ht2 : t ≤ 4 / 3 := (Real.exp_le_exp.mpr hx).trans exp_quarter_le
  have eB := one_add_glueGamma_le_exp_of_le (D := Fintype.card β) (k := k) hB le_rfl
  have eAB := one_add_glueGamma_le_exp_of_le (k := k) hB (card_le_card_prod_left α β)
  have eBC := one_add_glueGamma_le_exp_of_le (k := k) hB (card_le_card_prod_right β γ)
  have eABC := one_add_glueGamma_le_exp_of_le (k := k) hB (card_le_card_trip α β γ)
  have g0 := fun D => glueGamma_nonneg D k
  have hden1 : 2 - t ≤ 1 - glueGamma (Fintype.card (α × β)) k := by linarith
  have hden2 : 2 - t ≤ 1 - glueGamma (Fintype.card (β × γ)) k := by linarith
  have hpos : 0 < 2 - t := by linarith
  have hnum : (1 + glueGamma (Fintype.card β) k) * (1 + glueGamma (Fintype.card (α × β × γ)) k) ≤ t * t :=
    mul_le_mul eB eABC (by linarith [g0 (Fintype.card (α × β × γ))]) (by linarith)
  have h8 : t ^ 8 = Real.exp (4 * (k : ℝ) ^ 2 / Fintype.card β) := by
    rw [ht, ← Real.exp_nat_mul]
    congr 1
    field_simp
    ring
  rw [glueConst, ← h8]
  refine le_trans ?_ (sq_div_two_sub_le_pow ht1 ht2)
  exact div_le_div₀ (by positivity) hnum (mul_pos hpos hpos) (mul_le_mul hden1 hden2 hpos.le (by linarith))

/-- **Gluing with a simple constant**: for `2 k² ≤ D_B`,
`twBC ∘ twAB ≤_CP exp (4 k² / D_B) · twABC`, i.e. the multiplicative error has logarithm at most `4 k² / D_B`. -/
theorem twBC_comp_twAB_cpLe_exp (h2k : 2 * k ^ 2 ≤ Fintype.card β) :
    CPLe (twBC α β γ k ∘ₗ twAB α β γ k)
      (((Real.exp (4 * (k : ℝ) ^ 2 / Fintype.card β) : ℝ) : ℂ) • twABC α β γ k) := by
  have hB : 0 < Fintype.card β := Fintype.card_pos
  have hk : k ≤ Fintype.card β := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · nlinarith
  have hγ : glueGamma (Fintype.card β) k < 1 := by
    have e := one_add_glueGamma_le_exp_of_le (D := Fintype.card β) (k := k) hB le_rfl
    have hBr : (0 : ℝ) < Fintype.card β := by exact_mod_cast hB
    have hx : (k : ℝ) ^ 2 / (2 * Fintype.card β) ≤ 1 / 4 := by
      rw [div_le_iff₀ (mul_pos two_pos hBr)]
      have : (2 * (k : ℝ) ^ 2) ≤ Fintype.card β := by exact_mod_cast h2k
      linarith
    have := (Real.exp_le_exp.mpr hx).trans exp_quarter_le
    linarith
  exact (twBC_comp_twAB_cpLe hk hγ).trans
    (cpLe_real_smul_of_le (isCP_regionTwirl _) (glueConst_le_exp h2k))

end TripleExp

end Rqc.Weingarten

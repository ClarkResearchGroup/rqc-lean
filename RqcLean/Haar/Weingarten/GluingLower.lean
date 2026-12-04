import RqcLean.Haar.Weingarten.GluingSpectator

/-!
# Gluing two Haar twirls on overlapping regions: the lower half (SHH Lemma 8)

`RqcLean/Haar/Weingarten/Gluing.lean` proves `twBC ∘ twAB ≤_CP glueConst · twABC`. This file proves the other half
of the Schuster–Haferkamp–Huang CP sandwich with the same Gram/Gershgorin argument and the inequality reversed:

  **`glueConstLow · twABC ≤_CP twBC ∘ twAB`**  (`twBC_comp_twAB_cpLe_lower`),
  `glueConstLow = (1 - γ_B) (1 - γ_{ABC}) / ((1 + γ_{AB}) (1 + γ_{BC}))`,  `γ_X = Π_{j<k} (1 + j/D_X) - 1`,

for `k ≤ D_B` and `γ_B < 1`. For `2 k² ≤ D_B` the constant is at least `exp (-3 k² / D_B)`
(`twBC_comp_twAB_cpLe_lower_exp`), and the two halves combine to `(1 - δ) twABC ≤_CP twBC ∘ twAB ≤_CP (1 + δ) twABC`
with `δ = exp (4 k² / D_B) - 1` (`twBC_comp_twAB_cpLe_two_sided`).

## Proof

1. `(1 - γ_{ABC}) twABC ≤_CP Φ_a^{ABC}` (`regionTwirl_cpLe_approxMap`), and `Φ_a^{AB} ≤_CP (1 + γ_{AB}) twAB`,
   `Φ_a^{BC} ≤_CP (1 + γ_{BC}) twBC` (`approxMap_cpLe_regionTwirl`).
2. `(1 - γ_B) Φ_a^{ABC} ≤_CP Φ_a^{BC} ∘ Φ_a^{AB}` (`approxMap_comp_cpGe`). At a symmetric vector `y` the quadratic
   form of the Choi matrix of the composition is `D_{AB}^{-k} D_{BC}^{-k} k! Σ_ρ N_B(ρ, 1) ⟨y, y ∘ R_ρ⟩`. The term
   `ρ = 1` is `D_B^k ‖y‖²` and the others are at least `-N_B(ρ, 1) ‖y‖²`, with `Σ_{ρ ≠ 1} N_B(ρ, 1) = D_B^k γ_B`.
   This is where the upper half used `⟨y, y ∘ R_ρ⟩ ≤ ‖y‖²` for all `ρ`.
3. Composition is monotone for CP maps (`cpLe_glue_chain_lower`).

## Main results

* `re_qform_compChoi_ge`, `approxMap_comp_cpGe`;
* `glueConstLow`, `twBC_comp_twAB_cpLe_lower`;
* `glueConstLow_ge_exp`, `twBC_comp_twAB_cpLe_lower_exp`: for `2 k² ≤ D_B`,
  `exp (-3 k² / D_B) · twABC ≤_CP twBC ∘ twAB`;
* `twBC_comp_twAB_cpLe_two_sided`: both halves, with `δ = exp (4 k² / D_B) - 1`.
-/

open Equiv Equiv.Perm Finset
open scoped Matrix ComplexOrder InnerProductSpace

namespace Rqc.Weingarten

/-! ## The quadratic form of the composite Choi matrix, lower bound -/

section Qform

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] {k : ℕ}

/-- `-‖y‖² ≤ re Σ_u ȳ_u y_{R u}` for a permutation `R` of the coordinates -/
theorem neg_norm_sq_le_re_sum_star_mul_comp {Y : Type*} [Fintype Y] (y : Y → ℂ) (R : Y ≃ Y) :
    -‖(WithLp.toLp 2 y : EuclideanSpace ℂ Y)‖ ^ 2 ≤ (∑ u, star (y u) * y (R u)).re := by
  have h := sum_star_mul_eq_inner y (y ∘ R)
  simp only [Function.comp_apply] at h
  rw [h]
  have h1 : -‖inner ℂ (WithLp.toLp 2 y : EuclideanSpace ℂ Y) (WithLp.toLp 2 (y ∘ R))‖ ≤
      (inner ℂ (WithLp.toLp 2 y : EuclideanSpace ℂ Y) (WithLp.toLp 2 (y ∘ R))).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 y : EuclideanSpace ℂ Y) (WithLp.toLp 2 (y ∘ R))
  rw [norm_toLp_comp_equiv, ← sq] at h2
  linarith

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] in
theorem rAct_one (u : Trip α β γ k × Trip α β γ k) : rAct 1 u = u := by
  ext m <;> simp [rAct, mixT]

theorem ncnt_one_one : ncnt β (1 : Perm (Fin k)) 1 = Fintype.card β ^ k := by
  simp [ncnt]

variable [Nonempty β]

/-- **The composite approximate twirl at the quadratic-form level, lower bound**:
`(1 - γ_B) re ⟨x, J_a^{ABC} x⟩ ≤ re ⟨x, J_{BC∘AB} x⟩` -/
theorem re_qform_compChoi_ge (x : Trip α β γ k × Trip α β γ k → ℂ) :
    (1 - glueGamma (Fintype.card β) k) * (qform (liftChoi (eABC α β γ k) (approxChoi (α × β × γ) k)) x).re
      ≤ (qform compChoi x).re := by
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
  set nrm := ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Trip α β γ k × Trip α β γ k))‖ ^ 2 with hnrm
  have hf : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hC' : (Nat.factorial k : ℝ) ^ 2 * (qform compChoi x).re
      = ((Fintype.card (α × β) : ℝ) ^ k)⁻¹ * ((Fintype.card (β × γ) : ℝ) ^ k)⁻¹ * (Nat.factorial k : ℝ) *
        ∑ ρ : Perm (Fin k), (ncnt β ρ 1 : ℝ) * (∑ u, star (y u) * y (rAct ρ u)).re := by
    have := congrArg Complex.re hC
    have e1 : ((Nat.factorial k : ℕ) : ℂ) ^ 2 * qform compChoi x
        = (((Nat.factorial k : ℝ) ^ 2 : ℝ) : ℂ) * qform compChoi x := by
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
  have hA' : (Nat.factorial k : ℝ) ^ 2 * (qform J3 x).re
      = ((Fintype.card (α × β × γ) : ℝ) ^ k)⁻¹ * (Nat.factorial k : ℝ) * nrm := by
    have := congrArg Complex.re hA
    have e1 : ((Nat.factorial k : ℕ) : ℂ) ^ 2 * qform J3 x
        = (((Nat.factorial k : ℝ) ^ 2 : ℝ) : ℂ) * qform J3 x := by
      push_cast; ring
    rw [e1, Complex.re_ofReal_mul] at this
    rw [← this]
    have e2 : ((Fintype.card (α × β × γ) : ℂ) ^ k)⁻¹ * ((Nat.factorial k : ℕ) : ℂ)
        = ((((Fintype.card (α × β × γ) : ℝ) ^ k)⁻¹ * (Nat.factorial k : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [e2, Complex.re_ofReal_mul, re_sum_star_mul_self]
  -- the bound at the symmetric vector: the term `ρ = 1` dominates
  have hterm : ∀ ρ : Perm (Fin k), (-nrm + 2 * nrm * (if ρ = 1 then 1 else 0))
      ≤ (∑ u, star (y u) * y (rAct ρ u)).re := by
    intro ρ
    by_cases hρ : ρ = 1
    · subst hρ
      simp only [rAct_one, ite_true, hnrm]
      rw [re_sum_star_mul_self]
      linarith
    · simp only [hρ, ite_false, mul_zero, add_zero]
      exact neg_norm_sq_le_re_sum_star_mul_comp y (rAct ρ)
  have hsum : (Fintype.card β : ℝ) ^ k * (1 - glueGamma (Fintype.card β) k) * nrm
      ≤ ∑ ρ : Perm (Fin k), (ncnt β ρ 1 : ℝ) * (∑ u, star (y u) * y (rAct ρ u)).re := by
    calc (Fintype.card β : ℝ) ^ k * (1 - glueGamma (Fintype.card β) k) * nrm
        = ∑ ρ : Perm (Fin k), (ncnt β ρ 1 : ℝ) * (-nrm + 2 * nrm * (if ρ = 1 then 1 else 0)) := by
          have e : ∀ ρ : Perm (Fin k), (ncnt β ρ 1 : ℝ) * (-nrm + 2 * nrm * (if ρ = 1 then 1 else 0))
              = -nrm * (ncnt β ρ 1 : ℝ) + 2 * nrm * (if ρ = 1 then (ncnt β ρ 1 : ℝ) else 0) := by
            intro ρ
            split_ifs <;> ring
          simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_ncnt_eq, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true, ncnt_one_one, Nat.cast_pow]
          ring
      _ ≤ _ := Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hterm ρ) (Nat.cast_nonneg _)
  have hc0 : 0 ≤ ((Fintype.card (α × β) : ℝ) ^ k)⁻¹ * ((Fintype.card (β × γ) : ℝ) ^ k)⁻¹ * (Nat.factorial k : ℝ) := by
    positivity
  have key : (Nat.factorial k : ℝ) ^ 2 * ((1 - glueGamma (Fintype.card β) k) * (qform J3 x).re)
      ≤ (Nat.factorial k : ℝ) ^ 2 * (qform compChoi x).re := by
    rw [hC', mul_left_comm, hA']
    calc (1 - glueGamma (Fintype.card β) k) *
          (((Fintype.card (α × β × γ) : ℝ) ^ k)⁻¹ * (Nat.factorial k : ℝ) * nrm)
        = ((Fintype.card (α × β) : ℝ) ^ k)⁻¹ * ((Fintype.card (β × γ) : ℝ) ^ k)⁻¹ * (Nat.factorial k : ℝ) *
          ((Fintype.card β : ℝ) ^ k * (1 - glueGamma (Fintype.card β) k) * nrm) := by
          rw [← card_mul_card (α := α) (β := β) (γ := γ) k]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hc0
  exact le_of_mul_le_mul_left key (by positivity)

end Qform

/-! ## The composite approximate twirl and the chain of comparisons -/

section Chain

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] {k : ℕ} [Nonempty α] [Nonempty β] [Nonempty γ]

/-- **`(1 - γ_B) Φ_a^{ABC} ≤_CP Φ_a^{BC} ∘ Φ_a^{AB}`** (`k ≤ D_B`) -/
theorem approxMap_comp_cpGe (hk : k ≤ Fintype.card β) :
    CPLe ((((1 - glueGamma (Fintype.card β) k) : ℝ) : ℂ) • approxMap (α × β × γ) k (eABC α β γ k))
      (approxMap (β × γ) k (eBC α β γ k) ∘ₗ approxMap (α × β) k (eAB α β γ k)) := by
  have hAB : k ≤ Fintype.card (α × β) := hk.trans (card_le_card_prod_left α β)
  have hBC : k ≤ Fintype.card (β × γ) := hk.trans (card_le_card_prod_right β γ)
  have hcp : IsCP (approxMap (β × γ) k (eBC α β γ k) ∘ₗ approxMap (α × β) k (eAB α β γ k)) :=
    (isCP_approxMap hBC _).comp (isCP_approxMap hAB _)
  refine cpLe_of_re_qform_le ?_ fun x => ?_
  · rw [choi_smul, choi_approxMap]
    exact hcp.posSemidef_choi.isHermitian.sub
      (isHermitian_real_smul (isHermitian_liftChoi _ isHermitian_approxChoi) _)
  · rw [choi_smul, qform_smul, choi_approxMap, choi_approxMap_comp, Complex.re_ofReal_mul]
    exact re_qform_compChoi_ge x

/-- from `T ≤_CP c⁻¹ A` to `c T ≤_CP A` -/
theorem cpLe_smul_of_cpLe_inv_smul {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {T A : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {c : ℝ} (hc : 0 < c) (h : CPLe T (((c⁻¹ : ℝ) : ℂ) • A)) :
    CPLe ((c : ℂ) • T) A := by
  have h' := h.smul (Complex.zero_le_real.mpr hc.le)
  rwa [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul] at h'

/-- the chain of CP comparisons behind the lower half of the gluing lemma, for abstract maps -/
theorem cpLe_glue_chain_lower {n : Type*} [Fintype n] [DecidableEq n]
    {T1 T2 T3 A1 A2 A3 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {c1 c2 c3 c4 : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 ≤ c3) (hT2 : IsCP T2) (hA1 : IsCP A1)
    (h1 : CPLe A1 ((c1 : ℂ) • T1)) (h2 : CPLe A2 ((c2 : ℂ) • T2)) (h3 : CPLe ((c3 : ℂ) • A3) (A2 ∘ₗ A1))
    (h4 : CPLe ((c4 : ℂ) • T3) A3) :
    CPLe ((((c3 * c4) / (c2 * c1) : ℝ) : ℂ) • T3) (T2 ∘ₗ T1) := by
  have h12 : CPLe (A2 ∘ₗ A1) (((c2 : ℂ) • T2) ∘ₗ ((c1 : ℂ) • T1)) :=
    CPLe.comp (hT2.smul (Complex.zero_le_real.mpr hc2.le)) hA1 h2 h1
  have hcomp : ((c2 : ℂ) • T2) ∘ₗ ((c1 : ℂ) • T1) = ((c2 * c1 : ℝ) : ℂ) • (T2 ∘ₗ T1) := by
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
    push_cast
    rw [mul_comm]
  rw [hcomp] at h12
  have h4' := h4.smul (Complex.zero_le_real.mpr hc3)
  rw [smul_smul, ← Complex.ofReal_mul] at h4'
  have hfin := (h4'.trans h3).trans h12
  have hinv : (0 : ℂ) ≤ (((c2 * c1)⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr (mul_pos hc2 hc1).le)
  have hfin' := hfin.smul hinv
  rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    mul_comm (c2 * c1)⁻¹ (c2 * c1), mul_inv_cancel₀ (mul_pos hc2 hc1).ne', Complex.ofReal_one, one_smul] at hfin'
  rw [div_eq_mul_inv, mul_comm (c3 * c4)]
  exact hfin'

variable (α β γ k) in
/-- the lower gluing constant `(1 - γ_B) (1 - γ_{ABC}) / ((1 + γ_{AB}) (1 + γ_{BC}))` -/
noncomputable def glueConstLow : ℝ :=
  (1 - glueGamma (Fintype.card β) k) * (1 - glueGamma (Fintype.card (α × β × γ)) k) /
    ((1 + glueGamma (Fintype.card (α × β)) k) * (1 + glueGamma (Fintype.card (β × γ)) k))

/-- **Gluing two Haar twirls (SHH Lemma 8, lower CP half, qudits).** For `k ≤ D_B` and `γ(D_B, k) < 1`:
`glueConstLow · twABC ≤_CP twBC ∘ twAB` with
`glueConstLow = (1 - γ_B) (1 - γ_{ABC}) / ((1 + γ_{AB}) (1 + γ_{BC}))`, `γ_X = Π_{j<k} (1 + j/D_X) - 1`. -/
theorem twBC_comp_twAB_cpLe_lower (hk : k ≤ Fintype.card β) (hγ : glueGamma (Fintype.card β) k < 1) :
    CPLe (((glueConstLow α β γ k : ℝ) : ℂ) • twABC α β γ k) (twBC α β γ k ∘ₗ twAB α β γ k) := by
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
  have n1 := glueGamma_nonneg (Fintype.card (α × β)) k
  have n2 := glueGamma_nonneg (Fintype.card (β × γ)) k
  have hpos3 : 0 < 1 - glueGamma (Fintype.card (α × β × γ)) k := by linarith
  have hconst : glueConstLow α β γ k = ((1 - glueGamma (Fintype.card β) k) *
      (1 - glueGamma (Fintype.card (α × β × γ)) k)) /
      ((1 + glueGamma (Fintype.card (β × γ)) k) * (1 + glueGamma (Fintype.card (α × β)) k)) := by
    rw [glueConstLow, mul_comm (1 + glueGamma (Fintype.card (β × γ)) k)]
  rw [hconst]
  exact cpLe_glue_chain_lower (c4 := 1 - glueGamma (Fintype.card (α × β × γ)) k)
    (by linarith) (by linarith) (by linarith) (isCP_regionTwirl _) (isCP_approxMap hAB _)
    (approxMap_cpLe_regionTwirl hAB gAB.le _) (approxMap_cpLe_regionTwirl hBC gBC.le _)
    (approxMap_comp_cpGe hk)
    (cpLe_smul_of_cpLe_inv_smul hpos3 (regionTwirl_cpLe_approxMap hABC gABC _))

end Chain

/-! ## The constant for `2 k² ≤ D_B` -/

section Exp

theorem one_le_sq_mul_two_sub {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 4 / 3) : 1 ≤ t ^ 2 * (2 - t) := by
  have h3 : 0 ≤ 1 + t - t ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) h3]

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] {k : ℕ} [Nonempty α] [Nonempty β] [Nonempty γ]

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
/-- for `2 k² ≤ D_B`: `exp (-3 k² / D_B) ≤ glueConstLow` -/
theorem glueConstLow_ge_exp (h2k : 2 * k ^ 2 ≤ Fintype.card β) :
    Real.exp (-(3 * (k : ℝ) ^ 2 / Fintype.card β)) ≤ glueConstLow α β γ k := by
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
  have hpos : 0 < 2 - t := by linarith
  have hd : (1 + glueGamma (Fintype.card (α × β)) k) * (1 + glueGamma (Fintype.card (β × γ)) k) ≤ t * t :=
    mul_le_mul eAB eBC (by linarith [g0 (Fintype.card (β × γ))]) (by linarith)
  have hdpos : 0 < (1 + glueGamma (Fintype.card (α × β)) k) * (1 + glueGamma (Fintype.card (β × γ)) k) :=
    mul_pos (by linarith [g0 (Fintype.card (α × β))]) (by linarith [g0 (Fintype.card (β × γ))])
  have hnum : (2 - t) * (2 - t) ≤ (1 - glueGamma (Fintype.card β) k) * (1 - glueGamma (Fintype.card (α × β × γ)) k) :=
    mul_le_mul (by linarith) (by linarith) hpos.le (by linarith)
  have h6 : t ^ 6 = Real.exp (3 * (k : ℝ) ^ 2 / Fintype.card β) := by
    rw [ht, ← Real.exp_nat_mul]
    congr 1
    field_simp
    ring
  have hlow : (2 - t) * (2 - t) / (t * t) ≤ glueConstLow α β γ k :=
    div_le_div₀ (mul_nonneg (by linarith [hpos.le]) (by linarith [hpos.le]) |>.trans hnum) hnum hdpos hd
  refine le_trans ?_ hlow
  rw [Real.exp_neg, ← h6, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hs := one_le_sq_mul_two_sub ht1 ht2
  have hs2 : 1 ≤ (t ^ 2 * (2 - t)) ^ 2 := one_le_pow₀ hs
  have h1 : t * t * 1 ≤ t * t * ((t ^ 2 * (2 - t)) ^ 2) := mul_le_mul_of_nonneg_left hs2 (by positivity)
  have e : (2 - t) * (2 - t) * t ^ 6 = t * t * ((t ^ 2 * (2 - t)) ^ 2) := by ring
  rw [e]
  linarith

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem glueGamma_lt_one_of_two_sq_le (h2k : 2 * k ^ 2 ≤ Fintype.card β) :
    glueGamma (Fintype.card β) k < 1 := by
  have hB : 0 < Fintype.card β := Fintype.card_pos
  have e := one_add_glueGamma_le_exp_of_le (D := Fintype.card β) (k := k) hB le_rfl
  have hBr : (0 : ℝ) < Fintype.card β := by exact_mod_cast hB
  have hx : (k : ℝ) ^ 2 / (2 * Fintype.card β) ≤ 1 / 4 := by
    rw [div_le_iff₀ (mul_pos two_pos hBr)]
    have : (2 * (k : ℝ) ^ 2) ≤ Fintype.card β := by exact_mod_cast h2k
    linarith
  have := (Real.exp_le_exp.mpr hx).trans exp_quarter_le
  linarith

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty β] in
theorem le_card_of_two_sq_le (h2k : 2 * k ^ 2 ≤ Fintype.card β) : k ≤ Fintype.card β := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0]; exact Nat.zero_le _
  · nlinarith

/-- **Lower gluing with a simple constant**: for `2 k² ≤ D_B`,
`exp (-3 k² / D_B) · twABC ≤_CP twBC ∘ twAB`. -/
theorem twBC_comp_twAB_cpLe_lower_exp (h2k : 2 * k ^ 2 ≤ Fintype.card β) :
    CPLe (((Real.exp (-(3 * (k : ℝ) ^ 2 / Fintype.card β)) : ℝ) : ℂ) • twABC α β γ k)
      (twBC α β γ k ∘ₗ twAB α β γ k) :=
  (cpLe_real_smul_of_le (isCP_regionTwirl _) (glueConstLow_ge_exp (α := α) (γ := γ) h2k)).trans
    (twBC_comp_twAB_cpLe_lower (le_card_of_two_sq_le h2k) (glueGamma_lt_one_of_two_sq_le h2k))

/-- `2 - exp y ≤ exp (-y)` -/
theorem two_sub_exp_le_exp_neg (y : ℝ) : 2 - Real.exp y ≤ Real.exp (-y) := by
  have h : 0 < Real.exp y := Real.exp_pos y
  rw [Real.exp_neg, ← one_div, le_div_iff₀ h]
  nlinarith [sq_nonneg (Real.exp y - 1)]

variable (k) in
/-- the two-sided gluing error `δ = exp (4 k² / D_B) - 1` -/
noncomputable def glueDelta (D : ℕ) : ℝ := Real.exp (4 * (k : ℝ) ^ 2 / D) - 1

/-- **Two-sided gluing (SHH Lemma 8 for qudits)**: for `2 k² ≤ D_B` and `δ = exp (4 k² / D_B) - 1`,
`(1 - δ) twABC ≤_CP twBC ∘ twAB ≤_CP (1 + δ) twABC`. -/
theorem twBC_comp_twAB_cpLe_two_sided (h2k : 2 * k ^ 2 ≤ Fintype.card β) :
    CPLe (((1 - glueDelta k (Fintype.card β) : ℝ) : ℂ) • twABC α β γ k) (twBC α β γ k ∘ₗ twAB α β γ k) ∧
      CPLe (twBC α β γ k ∘ₗ twAB α β γ k) (((1 + glueDelta k (Fintype.card β) : ℝ) : ℂ) • twABC α β γ k) := by
  have hx : 0 ≤ (k : ℝ) ^ 2 / Fintype.card β := by positivity
  refine ⟨?_, ?_⟩
  · refine (cpLe_real_smul_of_le (isCP_regionTwirl _) ?_).trans (twBC_comp_twAB_cpLe_lower_exp h2k)
    have h1 := two_sub_exp_le_exp_neg (4 * (k : ℝ) ^ 2 / Fintype.card β)
    have h2 : Real.exp (-(4 * (k : ℝ) ^ 2 / Fintype.card β)) ≤ Real.exp (-(3 * (k : ℝ) ^ 2 / Fintype.card β)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [mul_div_assoc, mul_div_assoc]
      linarith
    rw [glueDelta]
    linarith
  · have := twBC_comp_twAB_cpLe_exp (α := α) (γ := γ) h2k
    rwa [glueDelta, add_sub_cancel] 

end Exp

end Rqc.Weingarten

import ExactEntropy.Spectral.Alternant

/-!
# The basic scalars of the per-step perturbation `c = y_A − 1`

Namespace `CChannel` (shared with the rest of `ExactEntropy/CChannel/`).

* labels `emLabel d n m = δ + n e_m` (`m` 1-indexed), `partLabel d μ = δ + μ` (partition as a list),
  `emLabel_eq_shift : emLabel d n m = shift (staircase d) n ⟨m-1,_⟩`;
* power sums `p c j = Σ_i c_i^j`; `ε c = ‖c‖` (sup norm), `κ d c = d p₂/(d²−1)`, `xx c = p₂/ε²`;
* the elementary bounds `|c_i| ≤ ε`, `0 ≤ p₂ ≤ d ε²`, `|p₃| ≤ ε p₂`, `|p₄| ≤ ε² p₂`.
-/

open Spherical Finset

namespace CChannel

/-! ## Labels -/

/-- the paper's label `δ + n e_m`, `m` 1-indexed (`1 ≤ m ≤ d`) -/
def emLabel (d : ℕ) (n : ℝ) (m : ℕ) : Fin d → ℝ :=
  fun j => staircase d j + if (j : ℕ) + 1 = m then n else 0

/-- `δ + μ` for a partition `μ` given as a list (padded by zeros) -/
def partLabel (d : ℕ) (μ : List ℕ) : Fin d → ℝ :=
  fun j => staircase d j + (μ.getD j 0 : ℝ)

theorem emLabel_eq_shift (d : ℕ) (n : ℝ) (m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d) :
    emLabel d n m = shift (staircase d) n ⟨m - 1, by omega⟩ := by
  funext j
  simp only [emLabel, shift, Fin.ext_iff]
  congr 1
  apply if_congr _ rfl rfl
  omega

theorem emLabel_apply (d : ℕ) (n : ℝ) (m : ℕ) (j : Fin d) :
    emLabel d n m j = staircase d j + if (j : ℕ) + 1 = m then n else 0 := rfl

/-! ## Power sums -/

/-- power sums `p_j(c) = Σ_i c_i^j` of the perturbation -/
noncomputable def p {d : ℕ} (c : Fin d → ℝ) (j : ℕ) : ℝ := ∑ i, c i ^ j

/-! ## Scalar statistics of `c` -/

/-- `ε = ‖C‖ = max_i |c_i|` (sup norm on `Fin d → ℝ`) -/
noncomputable def ε {d : ℕ} (c : Fin d → ℝ) : ℝ := ‖c‖

/-- `κ = d p₂/(d²−1)` -/
noncomputable def κ (d : ℕ) (c : Fin d → ℝ) : ℝ := d * p c 2 / ((d : ℝ) ^ 2 - 1)

/-- `x = p₂/ε² ∈ [1, d]` -/
noncomputable def xx {d : ℕ} (c : Fin d → ℝ) : ℝ := p c 2 / ε c ^ 2

/-! ## Elementary bounds -/

theorem abs_le_eps {d : ℕ} (c : Fin d → ℝ) (i : Fin d) : |c i| ≤ ε c := by
  have := norm_le_pi_norm c i
  simpa [ε, Real.norm_eq_abs] using this

theorem p2_nonneg {d : ℕ} (c : Fin d → ℝ) : 0 ≤ p c 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem p2_le {d : ℕ} (c : Fin d → ℝ) : p c 2 ≤ d * ε c ^ 2 := by
  unfold p
  calc ∑ i, c i ^ 2 ≤ ∑ _i : Fin d, ε c ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_eps c i) 2
    _ = d * ε c ^ 2 := by simp

theorem abs_p3_le {d : ℕ} (c : Fin d → ℝ) : |p c 3| ≤ ε c * p c 2 := by
  unfold p
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_pow, pow_succ, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le_eps c i) (sq_nonneg _)

theorem abs_p4_le {d : ℕ} (c : Fin d → ℝ) : |p c 4| ≤ ε c ^ 2 * p c 2 := by
  unfold p
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h2 : |c i| ^ 2 ≤ ε c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_le_eps c i) 2
  have e : |c i ^ 4| = |c i| ^ 2 * c i ^ 2 := by rw [abs_pow, ← sq_abs (c i)]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

end CChannel

#print axioms CChannel.emLabel_eq_shift
#print axioms CChannel.abs_p4_le

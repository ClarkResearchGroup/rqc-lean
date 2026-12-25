import Designs.Strong.Additive.HigherMoments.Criteria.WitnessWeight
import Designs.KCopies.Pairs.IndependentPairs

/-!
# The averaged pair projector `K_A` and the weight `W_A`

Sector `(r + 1, r' + 1)`, `P = (r + 1)(r' + 1)`, `Ω_{ij,A} = latPair α A i j` the projector onto the normalized
maximally entangled vector of the forward copy `i` and the conjugate copy `j` on the sites of `A`, and
`F_A = latIndepCE A` the independent twirl of `A`.

The theorem on two cliques joined by few edges, for which these tools were written, is in
`Misc/Designs/StrongKDesign/RandomEdge/Window/`.

## Main definitions

* `bellU q A = q^{−2|A|}`, written `u_A`;
* `bellK α A = P⁻¹ Σ_{ij} Ω_{ij,A}`, written `K_A`;
* `bellW α R A = K_A + R u_A · 1`, written `W_A`, with a real parameter `R`.

## Main results

* **`latIndepCE_bellK`**: `F_A(K_A) = u_A · 1`, for `1 ≤ q`;
* `bellU_pos`, `bellU_nonneg`, `posSemidef_bellK`, `posSemidef_bellW`;
* `re_trace_latPair_le_one`, `re_trace_bellK_le_of_latPair`: the weight of a pair in a state is at most 1, and a bound
  on all pair weights bounds the weight of `K_A`;
* `win_bellU_pos`: the pair weight `bellU q S = q^(−2|S|)` is positive.
* `win_re_trace_combo`: the real trace against a convex combination.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q : ℕ}

/-! ## The averaged pair projection -/

section PairOperator

variable {r r' : ℕ}

section Defs

/-- `u_A = q^{−2|A|}`. -/
def bellU (q : ℕ) (A : Finset (Fin n)) : ℝ := (((q : ℝ) ^ A.card) ^ 2)⁻¹

variable (α : Type) [Fintype α] [DecidableEq α]

/-- **The Bell defect** `K_A = ((r + 1)(r' + 1))⁻¹ Σ_{ij} Ω_{ij,A}`. -/
def bellK (A : Finset (Fin n)) :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  ((((r + 1) * (r' + 1) : ℕ) : ℂ))⁻¹ • ∑ i, ∑ j, latPair α A i j

/-- `W_A = K_A + R u_A · 1`. -/
def bellW (R : ℝ) (A : Finset (Fin n)) :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  bellK α A + ((R * bellU q A : ℝ) : ℂ) • 1

end Defs

section Indep

variable (α : Type) [Fintype α] [DecidableEq α]

/-- **`F_A(K_A) = u_A · 1`** (fact 2). -/
theorem latIndepCE_bellK (hq : 1 ≤ q) (A : Finset (Fin n)) :
    latIndepCE (q := q) (r + 1) (r' + 1) α A (bellK α A) = (bellU q A : ℂ) • 1 := by
  have hP : ((((r + 1) * (r' + 1) : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (show (r + 1) * (r' + 1) ≠ 0 by positivity)
  rw [bellK, map_smul, latIndepCE_sum_latPair hq A, smul_smul, bellU]
  congr 1
  push_cast
  field_simp

end Indep

end PairOperator

section Signs

variable {r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

theorem bellU_nonneg (A : Finset (Fin n)) : 0 ≤ bellU q A := by
  unfold bellU
  positivity

end Signs

section SignsW

variable {r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

variable {α}

/-- `W_A ⪰ 0` for `R ≥ 0`. -/
theorem posSemidef_bellW (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) :
    (bellW (q := q) (r := r) (r' := r') α R A).PosSemidef := by
  have hc : (0 : ℂ) ≤ ((((r + 1) * (r' + 1) : ℕ) : ℂ))⁻¹ := by
    rw [show ((((r + 1) * (r' + 1) : ℕ) : ℂ))⁻¹ = ((((((r + 1) * (r' + 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.2 (by positivity)
  have hK : (bellK (q := q) (r := r) (r' := r') α A).PosSemidef :=
    (posSemidef_sum _ fun i _ => posSemidef_sum _ fun j _ => posSemidef_latPair α hq A i j).smul hc
  exact hK.add (PosSemidef.one.smul (Complex.zero_le_real.2 (mul_nonneg hR (bellU_nonneg A))))

end SignsW

section SignK

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

theorem posSemidef_bellK (hq : 1 ≤ q) (A : Finset (Fin n)) :
    (bellK (q := q) (r := r) (r' := r') α A).PosSemidef := by
  have h := posSemidef_bellW (q := q) (r := r) (r' := r') (α := α) hq (le_refl (0 : ℝ)) A
  simpa [bellW] using h

end SignK

section PosU

variable {r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

theorem bellU_pos (hq : 1 ≤ q) (A : Finset (Fin n)) : 0 < bellU q A := by
  have : (0 : ℝ) < q := by exact_mod_cast hq
  unfold bellU
  positivity

end PosU

theorem win_bellU_pos (hq : 1 ≤ q) (S : Finset (Fin n)) : 0 < bellU q S := by
  have : (0 : ℝ) < q := by exact_mod_cast hq
  unfold bellU
  positivity

/-- `tr((a X + b Y) σ) = a tr(X σ) + b tr(Y σ)` for real `a`, `b`. -/
theorem win_re_trace_combo {ι : Type*} [Fintype ι] (a b : ℝ) (X Y σ : Matrix ι ι ℂ) :
    ((((a : ℂ) • X + (b : ℂ) • Y) * σ).trace).re = a * (X * σ).trace.re + b * (Y * σ).trace.re := by
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul, trace_smul, Complex.add_re,
    smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-! ## Weights of states -/

section Weights

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The weight of a pair projector in a state is at most `1`. -/
theorem re_trace_latPair_le_one (hq : 1 ≤ q) {σ : LatM} (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) : (latPair α A i j * σ).trace.re ≤ 1 := by
  have h := Rqc.re_trace_mul_nonneg (posSemidef_one_sub_latPair α hq A i j) hσ.1
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hσ.2] at h
  linarith

/-- If every pair weight at `A` is at most `B`, so is the weight of the Bell defect `K_A`. -/
theorem re_trace_bellK_le_of_latPair {σ : LatM} {A : Finset (Fin n)} {B : ℝ}
    (h : ∀ i j, (latPair α A i j * σ).trace.re ≤ B) : (bellK α A * σ).trace.re ≤ B := by
  have hN : (0 : ℝ) < (((r + 1) * (r' + 1) : ℕ) : ℝ) := by positivity
  have hc : ((((r + 1) * (r' + 1) : ℕ) : ℂ))⁻¹ = (((((r + 1) * (r' + 1) : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hs : ∑ i, ∑ j, (latPair α A i j * σ).trace.re ≤ (((r + 1) * (r' + 1) : ℕ) : ℝ) * B := by
    calc _ ≤ ∑ _i : Fin (r + 1), ∑ _j : Fin (r' + 1), B :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
      _ = _ := by simp [mul_assoc]
  rw [bellK, hc, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [Finset.sum_mul, trace_sum, Complex.re_sum]
  rw [inv_mul_le_iff₀ hN]
  exact hs

end Weights

end StrongKDesign

end

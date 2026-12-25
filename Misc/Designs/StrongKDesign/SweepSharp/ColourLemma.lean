import Designs.Strong.Additive.HigherMoments.Sweeps.Colouring
import Designs.Strong.Additive.HigherMoments.Sweeps.ColouringSites

/-!
# Simultaneous Bell bounds by colouring the sites: superseded part

The part of `Designs/Strong/Additive/HigherMoments/Sweeps/Colouring.lean` that the main line does not use.

## Main declarations

* **`simultaneous_bell`**: `σ` harmonic, `|tr M ρ - tr M σ| ≤ √(4 (r+1)(r'+1) z)` for every effect `M`, and
  `tr(Ω_{ij,A} σ) ≤ max 4 z⁻¹ · α^{|A|}` with `α = 1 - (1 - q⁻²)/d`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.SweepColour

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q r r' d : ℕ}

/-! ## The lemma -/

section Main

variable {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- **PDF Lemma 5.1, simultaneous Bell bounds.** `ρ` a harmonic state of the sector `(r + 1, r' + 1)` with any finite
reference, `d ≥ r + 1, r' + 1`, and every two-copy marginal within `z` of the harmonic Haar marginal,
`8 (r+1)(r'+1) z ≤ 1`. Then there is a harmonic state `σ`, within half trace norm `√(4 (r+1)(r'+1) z)` of `ρ`, with
`tr(Ω_{ij,A} σ) ≤ max 4 z⁻¹ · α^{|A|}` for all pairs and all regions, `α = 1 - (1 - q⁻²)/d`. -/
theorem simultaneous_bell (hq : 2 ≤ q) (hn : 1 ≤ n) (hr : r + 1 ≤ d) (hr' : r' + 1 ≤ d) {z : ℝ} (hz : 0 < z)
    (hz1 : 8 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * z ≤ 1) {ρ : LatW}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) (hm : PairMarg ρ z) :
    ∃ σ : LatW, σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) ∧
      (1 - pairProj (n := n) (q := q) r r' α) * σ = σ ∧
      EffClose ρ σ (Real.sqrt (4 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * z)) ∧
      ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
        (latPair α A i j * σ).trace.re ≤ max 4 z⁻¹ * colourAlpha q d ^ A.card := by
  have hq1 : 1 ≤ q := by omega
  have hd1 : 1 ≤ d := by omega
  have hα0 := colourAlpha_pos hq1 hd1
  have hα1 := colourAlpha_le_one (d := d) hq1
  have hpr : (0 : ℝ) < ((r : ℝ) + 1) * ((r' : ℝ) + 1) := by positivity
  by_cases hcase : z < colourAlpha q d ^ n
  · -- few sites: `ρ` itself
    refine ⟨ρ, hρ, hQ, fun M _ _ => by simp, fun A i j => ?_⟩
    have h1 : (latPair α A i j * ρ).trace.re ≤ 1 := by
      have h := Rqc.re_trace_mul_nonneg (posSemidef_one_sub_latPair α hq1 A i j) hρ.1
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hρ.2] at h
      linarith
    have hA : A.card ≤ n := by simpa using Finset.card_le_univ A
    have h2 : z ≤ colourAlpha q d ^ A.card := hcase.le.trans (pow_le_pow_of_le_one hα0.le hα1 hA)
    have h3 : 1 ≤ z⁻¹ * colourAlpha q d ^ A.card := by
      rw [le_inv_mul_iff₀ hz, mul_one]; exact h2
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · push Not at hcase
    have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
    choose P hP hkill hmass hcap using fun c : Fin n → Fin d =>
      exists_colour_proj hq hn hr hr' hρ hm c
    set N : ℝ := (Fintype.card (Fin n → Fin d) : ℝ) with hN
    have hNd : N = (d : ℝ) ^ n := by rw [hN, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    have hN0 : 0 < N := by rw [hNd]; exact pow_pos (by exact_mod_cast (by omega : 0 < d)) n
    set s : ℝ := N⁻¹ * ∑ c, (P c * ρ).trace.re with hs
    have havg : ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
        N⁻¹ * ∑ c : Fin n → Fin d, (((q : ℝ) ^ 2)⁻¹) ^ (A ∩ colourSet c i j).card = colourAlpha q d ^ A.card := by
      intro A i j
      rw [sum_colourSet_pow hd1, ← hNd, inv_mul_cancel_left₀ hN0.ne']
    have havgU : ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)),
        N⁻¹ * ∑ c : Fin n → Fin d, (((q : ℝ) ^ 2)⁻¹) ^ (colourSet c i j).card = colourAlpha q d ^ n := by
      intro i j
      have h := havg Finset.univ i j
      simpa using h
    have h1s : 1 - s ≤ 4 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * z := by
      have e1 : 1 - s = N⁻¹ * ∑ c, ((1 - P c) * ρ).trace.re := by
        have : ∀ c, ((1 - P c) * ρ).trace.re = 1 - (P c * ρ).trace.re := fun c => by
          rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hρ.2]
        simp_rw [this]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hN, mul_sub,
          inv_mul_cancel₀ hN0.ne']
      rw [e1]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hmass c) (inv_nonneg.2 hN0.le)).trans ?_
      have e2 : N⁻¹ * ∑ c : Fin n → Fin d, ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1),
          (2 * z + 2 * (((q : ℝ) ^ 2)⁻¹) ^ (colourSet c i j).card) =
          ∑ _i : Fin (r + 1), ∑ _j : Fin (r' + 1), (2 * z + 2 * colourAlpha q d ^ n) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, ← Finset.mul_sum,
          mul_add, inv_mul_cancel_left₀ hN0.ne', ← havgU i j]
        ring
      rw [e2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have h := mul_le_mul_of_nonneg_left hcase hpr.le
      linarith
    have hs2 : 1 / 2 ≤ s := by linarith
    have hs0 : 0 < s := by linarith
    set Φ : LatW := N⁻¹ • ∑ c, P c * ρ * P c with hΦ
    set σ : LatW := s⁻¹ • Φ with hσ
    have htrP : ∀ c, (P c * ρ * P c).trace = (P c * ρ).trace := fun c => by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hP c).2]
    have hpsdc : ∀ c, (P c * ρ * P c).PosSemidef := fun c => by
      have h := hρ.1.mul_mul_conjTranspose_same (P c)
      rwa [(hP c).1] at h
    have htrσ : σ.trace.re = 1 := by
      rw [hσ, hΦ, trace_smul, trace_smul, Complex.smul_re, Complex.smul_re, trace_sum, Complex.re_sum,
        smul_eq_mul, smul_eq_mul]
      simp_rw [htrP]
      rw [← hs, inv_mul_cancel₀ hs0.ne']
    have hσpsd : σ.PosSemidef :=
      ((Matrix.posSemidef_sum _ fun c _ => hpsdc c).smul (inv_nonneg.2 hN0.le)).smul (inv_nonneg.2 hs0.le)
    have hkillσ : ∀ i j, globalPair α i j * σ = 0 := by
      intro i j
      have : globalPair α i j * ∑ c, P c * ρ * P c = 0 := by
        rw [Matrix.mul_sum]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hkill, Matrix.zero_mul, Matrix.zero_mul]
      rw [hσ, hΦ, Matrix.mul_smul, Matrix.mul_smul, this, smul_zero, smul_zero]
    refine ⟨σ, ⟨hσpsd, htrσ⟩, ?_, ?_, fun A i j => ?_⟩
    · rw [Matrix.sub_mul, Matrix.one_mul, pairProj_mul_eq_zero hkillσ, sub_zero]
    · intro M hM hM1
      have h := gentle_average hP hρ.1 hρ.2 hM hM1 hs0 (by rw [← hN])
      rw [← hN] at h
      exact h.trans (Real.sqrt_le_sqrt h1s)
    · have e : (latPair α A i j * σ).trace.re =
          s⁻¹ * (N⁻¹ * ∑ c, (latPair α A i j * (P c * ρ * P c)).trace.re) := by
        rw [hσ, hΦ, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, Complex.smul_re, Complex.smul_re,
          Matrix.mul_sum, trace_sum, Complex.re_sum, smul_eq_mul, smul_eq_mul]
      have h2 : N⁻¹ * ∑ c, (latPair α A i j * (P c * ρ * P c)).trace.re ≤ 2 * colourAlpha q d ^ A.card := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcap c A i j)
          (inv_nonneg.2 hN0.le)).trans (le_of_eq ?_)
        rw [← Finset.mul_sum, ← havg A i j]
        ring
      have hs' : s⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hs0 two_pos]; linarith
      have hA0 : 0 ≤ colourAlpha q d ^ A.card := pow_nonneg hα0.le _
      rw [e]
      calc _ ≤ s⁻¹ * (2 * colourAlpha q d ^ A.card) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hs0.le)
        _ ≤ 2 * (2 * colourAlpha q d ^ A.card) := mul_le_mul_of_nonneg_right hs' (by positivity)
        _ = 4 * colourAlpha q d ^ A.card := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hA0

end Main

end StrongKDesign.SweepColour

end

import Designs.Model.MatchingStatement
import Designs.Operational.AdaptiveExperiments
import Designs.Operational.Relative
import Designs.Strong.Additive.HigherMoments.Matchings.LawSpace
import Designs.Strong.Relative.Contraction
import Designs.Strong.Relative.MatchingNorm
import Results.Definitions.DesignVariants
import Results.Definitions.ScheduleLaw
import Results.Strong.Relative
import RqcLean.Channel.HSToRelativeError

/-!
# Strong relative-error `k`-designs from independent random matchings

`T` layers of independent uniform maximum matchings of the complete graph with independent Haar gates have two-sided
relative error `ε` in every sector `p + p' ≤ k`, for `T ≥ (2 n k log q + log (1/ε)) / log (1/κ)`, if one layer contracts
towards the global twirl by the factor `κ` in Hilbert–Schmidt norm. Here `κ = (q + 1)² / (2 (q² + 1))` is used, which
holds for all `n ≥ 2`; for large `n` see `Designs/Strong/Relative/Matchings/Design.lean`.

## Proof

Fix a sector `(p, p')`, and let `ω` be the unnormalized maximally entangled state between the register `PReg n q p p'`
and a second copy of it (`bellOmega`).

* `matchAvgC n q T` is the complex expectation of the ensemble. It gives the same Choi matrices as `matchLaw n q T`
  (`secChoi_matchLaw`).
* The Choi matrix of the circuit in this sector is `Φ_T ω`, with `Φ_T` the averaged channel `matchOut` of the `T`
  layers, and the one of Haar is `E ω`, with `E` the global twirl `haarCE` (`secChoi_matchAvgC`, `secChoi_haarAvgC`).
* `‖Φ_T X − E X‖ ≤ κ^T ‖X‖`, for `κ = (q + 1)² / (2 (q² + 1))` by `hsN_matchOut_sub_haarCE_le_rate`. By `relSandwich_of_contraction` the relative error is at most `κ^T N`, where
  `N ≤ q^(2nk)` is the dimension of register and copy. The bound on `T` gives `κ^T q^(2nk) ≤ ε`
  (`layerFactor_pow_mul_le`).
* Relative error `ε` of the Choi matrices in every sector is equivalent to the operational definition
  (`isStrongRelativeDesign_matchingSchedule_iff`).

## Main results

* **`isStrongRelativeDesign_of_layerFactor`**: the strong `k`-design with relative error `ε` from the contraction by `κ^T`;
* **`matchingRelDesign_all : MatchingRelDesignAll`**: the result for all `n ≥ 2`, with `κ = (q + 1)² / (2 (q² + 1))`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The complex average -/

/-- The complex expectation of `T` independent uniform maximum matchings with independent Haar gates. `matchLaw n q T`
is the real one. -/
def matchAvgC (n q T : ℕ) : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ :=
  fun F => ∑ σ : Fin T → Equiv.Perm (Fin n), (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℂ)⁻¹ *
    ∫ g, F (circuit (matchSched σ).get g) ∂gateMeasure q (matchSched σ).length

/-- `matchLaw` and `matchAvgC` have the same Choi matrices. -/
theorem secChoi_matchLaw (n q p p' T : ℕ) :
    secChoi p p' (cAvg (matchLaw n q T)) = secChoi p p' (matchAvgC n q T) := by
  rw [← randLaw_matchingSchedule, secChoi_randLaw]
  ext s s'
  show ∑ σ : Fin T → Equiv.Perm (Fin n), (((Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ g, parRep p p' (circuit (matchSched σ).get g) s.1 s.2 *
        star (parRep p p' (circuit (matchSched σ).get g) s'.1 s'.2) ∂gateMeasure q (matchSched σ).length =
    ∑ σ : Fin T → Equiv.Perm (Fin n), (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℂ)⁻¹ *
      ∫ g, parRep p p' (circuit (matchSched σ).get g) s.1 s.2 *
        star (parRep p p' (circuit (matchSched σ).get g) s'.1 s'.2) ∂gateMeasure q (matchSched σ).length
  rw [Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Strong relative error of `T` random matching layers, with the complex averages `matchAvgC` and `haarAvgC`. -/
theorem strongRelLe_matchLaw_iff (n q T k : ℕ) (ε : ℝ) :
    StrongRelLe (matchLaw n q T) k ε ↔ ∀ p p' : ℕ, p + p' ≤ k →
      (secChoi p p' (matchAvgC n q T) - ((1 - ε : ℝ) : ℂ) • secChoi p p' (haarAvgC n q)).PosSemidef ∧
        (((1 + ε : ℝ) : ℂ) • secChoi p p' (haarAvgC n q) - secChoi p p' (matchAvgC n q T)).PosSemidef :=
  strongRelLe_iff_of_secChoi (fun p p' => secChoi_matchLaw n q p p' T) k ε

/-! ## The Choi matrices as values of the channels -/

/-- The Choi matrix of `T` random matching layers is the image of the entangled state under the averaged channel. -/
theorem secChoi_matchAvgC (n q p p' T : ℕ) :
    secChoi p p' (matchAvgC n q T) =
      matchOut p p' (PReg n q p p') n T (bellOmega (PReg n q p p')) := by
  ext s s'
  have key : ∀ l : List (Edge n), chanList p p' (PReg n q p p') l (bellOmega (PReg n q p p')) s s' =
      ∫ g, parRep p p' (circuit l.get g) s.1 s.2 * star (parRep p p' (circuit l.get g) s'.1 s'.2)
        ∂gateMeasure q l.length := by
    intro l
    rw [← secChoi_circuitAvgC]
    rfl
  have hL : secChoi p p' (matchAvgC n q T) s s' = ∑ σ : Fin T → Equiv.Perm (Fin n),
      (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℂ)⁻¹ *
        ∫ g, parRep p p' (circuit (matchSched σ).get g) s.1 s.2 *
          star (parRep p p' (circuit (matchSched σ).get g) s'.1 s'.2) ∂gateMeasure q (matchSched σ).length := rfl
  rw [hL, matchOut_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.smul_apply, key, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-! ## The averaged channel -/

section Channel

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The averaged channel is positive. -/
theorem posSemidef_matchOut (T : ℕ) {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : X.PosSemidef) :
    (matchOut p p' α n T X).PosSemidef := by
  rw [matchOut_apply]
  exact Rqc.posSemidef_sum_smul _ _ _ (fun _ _ => inv_nonneg.2 (card_matchIdx_pos).le)
    (fun σ _ => posSemidef_chanList p p' α _ hX)

/-- The averaged channel fixes the range of the global twirl. -/
theorem matchOut_haarCE (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    matchOut p p' α n T (haarCE p p' α X) = haarCE p p' α X := by
  rw [matchOut_apply]
  simp only [chanList_haarCE]
  rw [← Finset.sum_smul, sum_matchWeight, one_smul]

/-- The averaged channel is bimodular over the matrices fixed by the global twirl. -/
theorem matchOut_mul_mul_of_haarCE_fixed (T : ℕ) {A B : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hA : haarCE p p' α A = A) (hB : haarCE p p' α B = B) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    matchOut p p' α n T (A * X * B) = A * matchOut p p' α n T X * B := by
  rw [matchOut_apply, matchOut_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [chanList_mul_mul_of_haarCE_fixed p p' α _ hA hB, Matrix.mul_smul, Matrix.smul_mul]

/-- If the averaged channel of `T` layers is within `δ` of the global twirl in Hilbert–Schmidt norm, it is within a
factor `1 ± δ N` of it on every positive matrix, where `N` is the dimension of register and reference. -/
theorem matchOut_sandwich {T : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      hsN (matchOut p p' α n T X - haarCE p p' α X) ≤ δ ^ 2 * hsN X)
    {Ω : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hΩ : Ω.PosSemidef) :
    (matchOut p p' α n T Ω - ((1 - δ * Fintype.card (PReg n q p p' × α) : ℝ) : ℂ) • haarCE p p' α Ω).PosSemidef ∧
      (((1 + δ * Fintype.card (PReg n q p p' × α) : ℝ) : ℂ) • haarCE p p' α Ω - matchOut p p' α n T Ω).PosSemidef :=
  relSandwich_of_contraction (M := matchOut p p' α n T) (isCondExp_haarCE p p' α)
    (fun _ hX => posSemidef_matchOut p p' α T hX) (matchOut_haarCE p p' α T)
    (fun _ _ X hA hB => matchOut_mul_mul_of_haarCE_fixed p p' α T hA hB X) hδ h hΩ

end Channel

/-! ## The number of layers -/

/-- The rate `log (2 (q² + 1) / (q + 1)²)` of one random matching layer. -/
def matchRate (q : ℕ) : ℝ := Real.log (2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) + 1) ^ 2)

/-- The rate of a random matching layer is positive for `q ≥ 2`. -/
theorem matchRate_pos {q : ℕ} (hq : 2 ≤ q) : 0 < matchRate q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 < ((q : ℝ) - 1) ^ 2 := pow_pos (by linarith only [hq']) 2
  unfold matchRate
  refine Real.log_pos ?_
  rw [lt_div_iff₀ (by positivity), one_mul]
  nlinarith only [h1]

/-- For `T ≥ (2 n k log q + log (1/ε)) / log (1/κ)` the contraction factor `κ^T` of `T` layers times `q^(2nk)` is at most
`ε`. -/
theorem layerFactor_pow_mul_le {q k n T : ℕ} {ε κ : ℝ} (hq : 1 ≤ q) (hε : 0 < ε) (hκ : 0 < κ) (hκ1 : κ < 1)
    (hT : (2 * n * k * Real.log q + Real.log (1 / ε)) / Real.log (1 / κ) ≤ T) :
    κ ^ T * ((q : ℝ) ^ (k * n) * (q : ℝ) ^ (k * n)) ≤ ε := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hQ : (0 : ℝ) < (q : ℝ) ^ (k * n) := pow_pos hq0 _
  have hκT := pow_pos hκ T
  rw [div_le_iff₀ (Real.log_pos ((one_lt_div hκ).2 hκ1)), Real.log_div one_ne_zero hε.ne', Real.log_one,
    Real.log_div one_ne_zero hκ.ne', Real.log_one] at hT
  refine (Real.log_le_log_iff (mul_pos hκT (mul_pos hQ hQ)) hε).1 ?_
  rw [Real.log_mul hκT.ne' (mul_pos hQ hQ).ne', Real.log_mul hQ.ne' hQ.ne', Real.log_pow, Real.log_pow, Nat.cast_mul]
  linarith only [hT]

/-! ## Relative error of the Choi matrices -/

/-- **Strong relative error from the contraction of the layers.** If `T` layers contract by `κ^T` in every sector
`p + p' ≤ k`, and `T ≥ (2 n k log q + log (1/ε)) / log (1/κ)`, then they form a strong `k`-design with relative error `ε`. -/
theorem isStrongRelativeDesign_of_layerFactor {q k n T : ℕ} {ε κ : ℝ} (hq : 1 ≤ q) (hε : 0 < ε) (hκ : 0 < κ)
    (hκ1 : κ < 1) (h : ∀ p p' : ℕ, p + p' ≤ k →
      ∀ X : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ,
        hsN (matchOut p p' (PReg n q p p') n T X - haarCE p p' (PReg n q p p') X) ≤ (κ ^ T) ^ 2 * hsN X)
    (hT : (2 * n * k * Real.log q + Real.log (1 / ε)) / Real.log (1 / κ) ≤ T) :
    ApproxDesign.IsStrongRelativeDesign (ApproxDesign.scheduleLaw q (matchingSchedule n T)) k ε := by
  refine (isStrongRelativeDesign_matchingSchedule_iff (by omega) T k ε).2
    ((strongRelLe_matchLaw_iff n q T k ε).2 fun p p' hpk => ?_)
  have hΩ := posSemidef_bellOmega (PReg n q p p')
  have hδ : (0 : ℝ) ≤ κ ^ T := (pow_pos hκ T).le
  have hs := matchOut_sandwich p p' (PReg n q p p') hδ (h p p' hpk) hΩ
  have hN : (Fintype.card (PReg n q p p') : ℝ) ≤ (q : ℝ) ^ (k * n) := card_preg_le (by omega) hpk
  have hc0 : (0 : ℝ) ≤ Fintype.card (PReg n q p p') := Nat.cast_nonneg _
  have hcard : (Fintype.card (PReg n q p p' × PReg n q p p') : ℝ) =
      Fintype.card (PReg n q p p') * Fintype.card (PReg n q p p') := by
    rw [Fintype.card_prod (PReg n q p p') (PReg n q p p'), Nat.cast_mul]
  have hle : κ ^ T * (Fintype.card (PReg n q p p' × PReg n q p p') : ℝ) ≤ ε := by
    rw [hcard]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hN hN hc0 (hc0.trans hN)) hδ).trans
      (layerFactor_pow_mul_le hq hε hκ hκ1 hT)
  rw [secChoi_matchAvgC, secChoi_haarAvgC]
  exact relBound_mono (posSemidef_haarCE p p' (PReg n q p p') hΩ) hle hs

/-- **Strong relative-error `k`-designs from independent random matchings, for every number `n ≥ 2` of sites and every
`ε > 0`**, in depth `(2 n k log q + log (1/ε)) / log (2 (q² + 1) / (q + 1)²)`. For many sites and `ε ≤ 1`, `MatchingRelDesign`
(`Results/Strong/Relative.lean`) has a burn-in and, for `r` close to `2 / (q² + 1)`, less than half of the main term. -/
def MatchingRelDesignAll : Prop :=
  ∀ (q k n : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε →
    ∀ T : ℕ, (2 * n * k * Real.log q + Real.log (1 / ε)) /
        Real.log (2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) + 1) ^ 2) ≤ T →
      ApproxDesign.IsStrongRelativeDesign (ApproxDesign.scheduleLaw q (matchingSchedule n T)) k ε

theorem matchingRelDesign_all : MatchingRelDesignAll := by
  intro q k n ε hq hn hε T hT
  have hκ : (0 : ℝ) < ((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) := by positivity
  have e : 1 / (((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))) = 2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) + 1) ^ 2 := one_div_div _ _
  refine isStrongRelativeDesign_of_layerFactor (by omega) hε hκ ?_ (fun p p' _ X =>
    hsN_matchOut_sub_haarCE_le_rate p p' (PReg n q p p') hq hn T X) (by rwa [e])
  have h1 : 1 < 2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) + 1) ^ 2 := (Real.log_pos_iff (by positivity)).1 (matchRate_pos hq)
  rw [← e] at h1
  exact (one_lt_div hκ).1 h1

end StrongKDesign

end

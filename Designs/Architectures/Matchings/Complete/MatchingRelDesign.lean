import StrongKDesign.Matching.LawSpace
import StrongKDesign.Matching.LayerNorm
import StrongKDesign.Matching.RelStatement
import StrongKDesign.RelDesign.RelSandwich
import StrongKDesign.StrongRelAdaptive

/-!
# Strong relative-error `k`-designs from independent random matchings

`T` layers of independent uniform maximum matchings of the complete graph with independent Haar gates have two-sided
relative error `ε` in every sector `p + p' ≤ k`, for `T ≥ (2 n k log q + log (1/ε)) / matchRate q`.

## Proof

Fix a sector `(p, p')`, and let `ω` be the unnormalized maximally entangled state between the register `PReg n q p p'`
and a second copy of it (`bellOmega`).

* The Choi matrix of the circuit in this sector is `Φ_T ω`, with `Φ_T` the averaged channel `matchOut` of the `T`
  layers, and the one of Haar is `E ω`, with `E` the global twirl `haarCE` (`secChoi_matchAvgC`, `secChoi_haarAvgC`).
* `‖Φ_T X − E X‖ ≤ κ^T ‖X‖` with `κ = (q + 1)² / (2 (q² + 1)) = exp (− matchRate q)`
  (`hsN_matchOut_sub_haarCE_le_rate`). By `relSandwich_of_contraction` the relative error is at most `κ^T N`, where
  `N ≤ q^(2nk)` is the dimension of register and copy. The bound on `T` gives `κ^T q^(2nk) ≤ ε`
  (`layerFactor_pow_mul_le`).
* The ensemble is the image of one probability measure under a continuous map (`matchAvgC_eq_integral`), so
  `strongRelProbLe_of_strongRelLe` gives the bound for adaptive experiments.

## Main results

* **`matchingRelDesign : MatchingRelDesign`**: relative error `ε` for the Choi matrices in every sector `p + p' ≤ k`.
* **`matchingRelDesignAdaptive : MatchingRelDesignAdaptive`**: every outcome of every adaptive experiment with at most
  `k` queries `U, Uᵀ, U†, Ū` has a probability within a factor `1 ± ε` of its Haar value.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The maximally entangled state -/

/-- The unnormalized maximally entangled vector `∑ₓ eₓ ⊗ eₓ`. -/
def bellVec (X : Type*) [DecidableEq X] (x : X × X) : ℂ := if x.1 = x.2 then 1 else 0

/-- The unnormalized maximally entangled state `|v⟩⟨v|`, `v = bellVec X`. -/
def bellOmega (X : Type*) [DecidableEq X] : Matrix (X × X) (X × X) ℂ :=
  Matrix.vecMulVec (bellVec X) (star (bellVec X))

/-- The entangled state is positive semidefinite. -/
theorem posSemidef_bellOmega (X : Type*) [Fintype X] [DecidableEq X] : (bellOmega X).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

/-- `M ⊗ 1` maps the entangled vector to the vector of the entries of `M`. -/
theorem kron_one_mulVec_bellVec {X : Type*} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) (s : X × X) :
    ((M ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ bellVec X) s = M s.1 s.2 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, bellVec, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  simp

/-- Conjugation of the entangled state by `M ⊗ 1` has the entries `M_s conj M_{s'}`. -/
theorem bellOmega_conj_apply {X : Type*} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) (s s' : X × X) :
    ((M ⊗ₖ (1 : Matrix X X ℂ)) * bellOmega X * (M ⊗ₖ (1 : Matrix X X ℂ))ᴴ : Matrix (X × X) (X × X) ℂ) s s' =
      M s.1 s.2 * star (M s'.1 s'.2) := by
  rw [bellOmega, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.vecMulVec_apply,
    Pi.star_apply, kron_one_mulVec_bellVec, kron_one_mulVec_bellVec]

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
    have h := circChan_eq_chanList p p' (PReg n q p p') l.get (bellOmega (PReg n q p p'))
    rw [List.ofFn_get] at h
    rw [← h]
    simp only [circChan, Matrix.of_apply, bellOmega_conj_apply]
  have hL : secChoi p p' (matchAvgC n q T) s s' = ∑ σ : Fin T → Equiv.Perm (Fin n),
      (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℂ)⁻¹ *
        ∫ g, parRep p p' (circuit (matchSched σ).get g) s.1 s.2 *
          star (parRep p p' (circuit (matchSched σ).get g) s'.1 s'.2) ∂gateMeasure q (matchSched σ).length := rfl
  rw [hL, matchOut_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.smul_apply, key, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- The Choi matrix of Haar is the image of the entangled state under the global twirl. -/
theorem secChoi_haarAvgC (n q p p' : ℕ) :
    secChoi p p' (haarAvgC n q) = haarCE p p' (PReg n q p p') (bellOmega (PReg n q p p')) := by
  ext s s'
  rw [haarCE, Rqc.groupTwirl_apply]
  simp only [secChoi, haarAvgC, Rqc.mint, Matrix.of_apply, coe_parRepA, bellOmega_conj_apply]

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

/-- A list of gate twirls is bimodular over the matrices fixed by the global twirl, in every sector `(p, p')`. -/
theorem chanList_mul_mul_of_haarCE_fixed (l : List (Edge n))
    {A B : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hA : haarCE p p' α A = A) (hB : haarCE p p' α B = B)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α l (A * X * B) = A * chanList p p' α l X * B := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    have hA' : gateCE p p' α e A = A := by rw [← hA, gateCE_haarCE]
    have hB' : gateCE p p' α e B = B := by rw [← hB, gateCE_haarCE]
    rw [chanList_cons, chanList_cons, (isCondExp_gateCE p p' α e).map_mul_mul_of_fixed hA' hB', ih]

/-- The averaged channel is bimodular over the matrices fixed by the global twirl. -/
theorem matchOut_mul_mul_of_haarCE_fixed (T : ℕ) {A B : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hA : haarCE p p' α A = A) (hB : haarCE p p' α B = B) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    matchOut p p' α n T (A * X * B) = A * matchOut p p' α n T X * B := by
  rw [matchOut_apply, matchOut_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [chanList_mul_mul_of_haarCE_fixed p p' α _ hA hB, Matrix.mul_smul, Matrix.smul_mul]

/-- The global twirl is positive. -/
theorem posSemidef_haarCE {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : X.PosSemidef) :
    (haarCE p p' α X).PosSemidef :=
  (isCondExp_haarCE p p' α).posSemidef X hX

/-- The averaged channel of `T` layers is within a factor `1 ± κ^T N` of the global twirl on every positive matrix, where
`κ = (q + 1)² / (2 (q² + 1))` and `N` is the dimension of register and reference. -/
theorem matchOut_sandwich (hq : 2 ≤ q) (hn : 2 ≤ n) (T : ℕ)
    {Ω : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hΩ : Ω.PosSemidef) :
    (matchOut p p' α n T Ω - ((1 - (((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))) ^ T *
        Fintype.card (PReg n q p p' × α) : ℝ) : ℂ) • haarCE p p' α Ω).PosSemidef ∧
      (((1 + (((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))) ^ T *
        Fintype.card (PReg n q p p' × α) : ℝ) : ℂ) • haarCE p p' α Ω - matchOut p p' α n T Ω).PosSemidef :=
  relSandwich_of_contraction (M := matchOut p p' α n T) (isCondExp_haarCE p p' α)
    (fun _ hX => posSemidef_matchOut p p' α T hX) (matchOut_haarCE p p' α T)
    (fun _ _ X hA hB => matchOut_mul_mul_of_haarCE_fixed p p' α T hA hB X) (by positivity)
    (hsN_matchOut_sub_haarCE_le_rate p p' α hq hn T) hΩ

end Channel

/-! ## The number of layers -/

/-- The rate of a random matching layer is positive for `q ≥ 2`. -/
theorem matchRate_pos {q : ℕ} (hq : 2 ≤ q) : 0 < matchRate q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 < ((q : ℝ) - 1) ^ 2 := pow_pos (by linarith only [hq']) 2
  unfold matchRate
  refine Real.log_pos ?_
  rw [lt_div_iff₀ (by positivity), one_mul]
  nlinarith only [h1]

/-- `log ((q + 1)² / (2 (q² + 1))) = − matchRate q`. -/
theorem log_layerFactor (q : ℕ) :
    Real.log (((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))) = -matchRate q := by
  rw [matchRate, ← Real.log_inv, inv_div]

/-- For `T ≥ (2 n k log q + log (1/ε)) / matchRate q` the contraction factor of `T` layers times `q^(2nk)` is at most
`ε`. -/
theorem layerFactor_pow_mul_le {q k n T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hε : 0 < ε)
    (hT : (2 * n * k * Real.log q + Real.log (1 / ε)) / matchRate q ≤ T) :
    (((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))) ^ T * ((q : ℝ) ^ (k * n) * (q : ℝ) ^ (k * n)) ≤ ε := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hκ : (0 : ℝ) < ((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) := by positivity
  have hQ : (0 : ℝ) < (q : ℝ) ^ (k * n) := pow_pos hq0 _
  have hκT := pow_pos hκ T
  rw [div_le_iff₀ (matchRate_pos hq), Real.log_div one_ne_zero hε.ne', Real.log_one] at hT
  refine (Real.log_le_log_iff (mul_pos hκT (mul_pos hQ hQ)) hε).1 ?_
  rw [Real.log_mul hκT.ne' (mul_pos hQ hQ).ne', Real.log_mul hQ.ne' hQ.ne', Real.log_pow, Real.log_pow,
    log_layerFactor, Nat.cast_mul]
  linarith only [hT]

/-! ## Relative error of the Choi matrices -/

/-- A two-sided relative bound with error `a` implies the one with every error `b ≥ a`. -/
theorem relBound_mono {ι : Type*} [Fintype ι] {J J₀ : Matrix ι ι ℂ} (hJ₀ : J₀.PosSemidef) {a b : ℝ} (hab : a ≤ b)
    (h : (J - ((1 - a : ℝ) : ℂ) • J₀).PosSemidef ∧ (((1 + a : ℝ) : ℂ) • J₀ - J).PosSemidef) :
    (J - ((1 - b : ℝ) : ℂ) • J₀).PosSemidef ∧ (((1 + b : ℝ) : ℂ) • J₀ - J).PosSemidef := by
  have hd : (((b - a : ℝ) : ℂ) • J₀).PosSemidef := hJ₀.smul (Complex.zero_le_real.2 (sub_nonneg.2 hab))
  have e1 : ((1 - b : ℝ) : ℂ) = ((1 - a : ℝ) : ℂ) - ((b - a : ℝ) : ℂ) := by
    push_cast
    ring
  have e2 : ((1 + b : ℝ) : ℂ) = ((1 + a : ℝ) : ℂ) + ((b - a : ℝ) : ℂ) := by
    push_cast
    ring
  constructor
  · rw [e1, sub_smul, ← sub_add]
    exact h.1.add hd
  · rw [e2, add_smul, add_sub_right_comm]
    exact h.2.add hd

/-- **Strong relative-error `k`-designs from independent random matchings** in depth
`(2 n k log q + log (1/ε)) / matchRate q`, for all `q ≥ 2`, `n ≥ 2`, `k` and `ε > 0`. -/
theorem matchingRelDesign : MatchingRelDesign := by
  intro q k n ε hq hn hε T hT p p' hpk
  have hΩ := posSemidef_bellOmega (PReg n q p p')
  have hδ : (0 : ℝ) ≤ (((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))) ^ T := by positivity
  have hs := matchOut_sandwich p p' (PReg n q p p') hq hn T hΩ
  have hN : (Fintype.card (PReg n q p p') : ℝ) ≤ (q : ℝ) ^ (k * n) := card_preg_le (by omega) hpk
  have hc0 : (0 : ℝ) ≤ Fintype.card (PReg n q p p') := Nat.cast_nonneg _
  have hcard : (Fintype.card (PReg n q p p' × PReg n q p p') : ℝ) =
      Fintype.card (PReg n q p p') * Fintype.card (PReg n q p p') := by
    rw [Fintype.card_prod (PReg n q p p') (PReg n q p p'), Nat.cast_mul]
  have hle : (((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))) ^ T *
      (Fintype.card (PReg n q p p' × PReg n q p p') : ℝ) ≤ ε := by
    rw [hcard]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hN hN hc0 (hc0.trans hN)) hδ).trans
      (layerFactor_pow_mul_le hq hε hT)
  rw [secChoi_matchAvgC, secChoi_haarAvgC]
  exact relBound_mono (posSemidef_haarCE p p' (PReg n q p p') hΩ) hle hs

/-! ## Adaptive experiments -/

/-- `matchAvgC` is the complex expectation of `matchA` over the sample space of matchings and gates, on every continuous
test function. -/
theorem matchAvgC_eq_integral {n q T : ℕ} (F : Matrix (Reg n q) (Reg n q) ℂ → ℂ) (hF : Continuous F) :
    matchAvgC n q T F = ∫ x, F (matchA (n := n) (q := q) (T := T) x).1 ∂matchMeasure n q T := by
  have key : ∀ L : ℂ →L[ℝ] ℝ, L (matchAvgC n q T F) =
      L (∫ x, F (matchA (n := n) (q := q) (T := T) x).1 ∂matchMeasure n q T) := by
    intro L
    have h1 := matchLaw_eq_integral (T := T) (fun U => L (F U)) (L.continuous.comp hF)
    have h2 := L.integral_comp_comm (Rqc.integrable_of_continuous (matchMeasure n q T)
      (hF.comp (continuous_subtype_val.comp (continuous_matchA (n := n) (q := q) (T := T)))))
    have h3 : matchLaw n q T (fun U => L (F U)) = ∑ σ : Fin T → Equiv.Perm (Fin n),
        (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          ∫ g, L (F (circuit (matchSched σ).get g)) ∂gateMeasure q (matchSched σ).length := rfl
    have h4 : matchAvgC n q T F = ∑ σ : Fin T → Equiv.Perm (Fin n),
        (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℂ)⁻¹ *
          ∫ g, F (circuit (matchSched σ).get g) ∂gateMeasure q (matchSched σ).length := rfl
    have h5 : L (matchAvgC n q T F) = matchLaw n q T fun U => L (F U) := by
      rw [h3, h4, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hc := L.integral_comp_comm
        (integrable_gate_of_continuous (hF.comp (continuous_circuit (q := q) (matchSched σ).get)))
      have e : ∀ z : ℂ, (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℂ)⁻¹ * z =
          (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ • z := fun z => by
        rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [e, map_smul, smul_eq_mul]
      exact congrArg (fun y : ℝ => (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ * y) hc.symm
    exact (h5.trans h1).trans h2
  refine Complex.ext ?_ ?_
  · simpa only [Complex.reCLM_apply] using key Complex.reCLM
  · simpa only [Complex.imCLM_apply] using key Complex.imCLM

/-- **Adaptive experiments**: after `(2 n k log q + log (1/ε)) / matchRate q` random matching layers, every outcome of
every adaptive experiment with at most `k` queries `U, Uᵀ, U†, Ū` has a probability within a factor `1 ± ε` of its Haar
value. -/
theorem matchingRelDesignAdaptive : MatchingRelDesignAdaptive := by
  intro q k n ε hq hn hε T hT r hr w α κ Ω _ _ _ _ _ c o
  have h' : StrongRelLe (n := n) (q := q)
      (fun F => ∫ x, F (matchA (n := n) (q := q) (T := T) x).1 ∂matchMeasure n q T) k ε := by
    intro p p' hpk
    have e : secChoi (n := n) (q := q) p p'
        (fun F => ∫ x, F (matchA (n := n) (q := q) (T := T) x).1 ∂matchMeasure n q T) =
          secChoi p p' (matchAvgC n q T) := by
      ext s s'
      have hR : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => parRep p p' U := continuous_parRep p p' continuous_id
      exact (matchAvgC_eq_integral (T := T) (fun U => parRep p p' U s.1 s.2 * star (parRep p p' U s'.1 s'.2))
        ((hR.matrix_elem s.1 s.2).mul (hR.matrix_elem s'.1 s'.2).star)).symm
    rw [e]
    exact matchingRelDesign q k n ε hq hn hε T hT p p' hpk
  have hp := strongRelProbLe_of_strongRelLe (matchMeasure n q T)
    (Ψ := fun x => (matchA (n := n) (q := q) (T := T) x).1) (continuous_subtype_val.comp continuous_matchA) h'
    r hr w α κ Ω c o
  have el := matchLaw_eq_integral (T := T) (fun U => kProb w c U o) (continuous_kProb w c continuous_id o)
  rw [el]
  exact hp

end StrongKDesign

end

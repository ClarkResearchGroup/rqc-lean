import Designs.Operational.Coherent.Basic
import Designs.Operational.Graph
import Designs.Strong.Additive.HigherMoments.RandomEdges.Cascade
import Designs.Strong.Additive.HigherMoments.RandomEdges.Design
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.CountBound
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.Middle

/-!
# Random edges of any connected graph: strong `k`-designs with a count polynomial in `k`

Proofs of `RandomEdgeSharpDesign`, `RandomEdgeMatchedLogPoly` and `RandomEdgeMatchedDegAnyPoly`
(`Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph.lean`). The middle `aFwdLe_of_seed_polyK` is run at the
accuracy `β = θ²/(2 (4k + 2)²)`, and `randomEdgeStrongOfParallel` with `j = 1` turns two halves of it into a coherent
`k`-design with error `θ`. The path gap is `pathGapGe_value`.

## Main results

* `isCoherentDesign_of_seed_polyK`: from the `(1,1)` parallel error `θ⁴/(160000 k⁶)` of the seed;
* `matchedLogPoly_of_aFwdLe`: from the parallel 2-error `θ` in every sector;
* **`randomEdgeSharpDesign`**, **`randomEdgeMatchedLogPoly`**, **`randomEdgeMatchedDegAnyPoly`**.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsCoherentDesign randomEdgeLaw)

variable {n q k : ℕ} {θ : ℝ}

theorem randomEdgePolyC_pos (hq : 2 ≤ q) : 0 < randomEdgePolyC q := by
  have h := log_nonneg_of_two_le hq
  unfold randomEdgePolyC
  positivity

theorem le_randomEdgePolyC (hq : 2 ≤ q) : 2 * 10 ^ 9 ≤ randomEdgePolyC q := by
  have h1 : (1 : ℝ) ≤ (1 + Real.log q) ^ 2 := one_le_pow₀ (by linarith [log_nonneg_of_two_le hq])
  unfold randomEdgePolyC
  exact le_mul_of_one_le_right (by norm_num) h1

/-- **From the seed to a coherent design.** -/
theorem isCoherentDesign_of_seed_polyK (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : IsMinCut G c) {T₁ T : ℕ}
    (hseed : ParErrLe (iidLawW n q (reW G) T₁) 1 1 (θ ^ 4 / (160000 * (k : ℝ) ^ 6)))
    (hT : 2 * (T₁ : ℝ) + randomEdgePolyC q * ((reE G : ℝ) / c * rowA k n θ) ≤ T) :
    IsCoherentDesign (randomEdgeLaw q (reW G) T) k θ := by
  obtain ⟨hc1, hcE, -⟩ := hc.bounds hconn
  have hcount := two_mul_pkCount_le hq hk hn (one_fifth_le_pathGapGe_value hq) hc1 hcE hθ hθ4
  have hseed' := parErrLe_mono hseed (seed_accuracy_le hθ hk)
  obtain ⟨hβ0, hβθ, -, hβ⟩ := casc_beta_facts hθ hθ4 k
  set β : ℝ := θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)
  have hM := aFwdLe_of_seed_polyK hq hk (pathGapGe_value_pos hq) (pathGapGe_value hq k) hn hconn hc.1 hc1 hβ0
    (by linarith) hseed' le_rfl
  set N : ℕ := pkCount n q k (reE G) c (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) β
  have h2M : 2 * (1 * (T₁ + N)) ≤ T := by
    have h4 : ((2 * (1 * (T₁ + N)) : ℕ) : ℝ) ≤ T := by
      push_cast
      linarith only [hcount, hT]
    exact_mod_cast h4
  have h1T : 1 ≤ T := by
    have h5 := one_le_of_parErrLe hq hn (reW_nonneg G) (sum_reW (reE_pos hn hconn)) (by linarith only [hβθ, hθ4])
      (hM 2 0 (by omega))
    omega
  have h := randomEdgeStrongOfParallel n q k (reW G) (reW_nonneg G) (sum_reW (reE_pos hn hconn)) _ 1 T β le_rfl h1T hM h2M
  rwa [hβ] at h

/-- **From the parallel 2-error in every sector to a coherent design**, with an additional term `(E/c) log n`. -/
theorem matchedLogPoly_of_aFwdLe (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : IsMinCut G c) {T₂ T : ℕ}
    (hA : AFwdLe (iidLawW n q (reW G) T₂) 2 θ)
    (hT : 25 * randomEdgePolyC q * (k * Real.log (2 * k) ^ 2) * ((T₂ : ℝ) + (reE G : ℝ) / c * Real.log n) ≤ T) :
    IsCoherentDesign (randomEdgeLaw q (reW G) T) k θ := by
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hW0 : 0 ≤ (reE G : ℝ) / c := by positivity
  rcases hn.eq_or_lt with h2 | h3
  · -- two sites: one gate is Haar
    subst h2
    have hT2 : (1 : ℝ) ≤ T₂ := by
      exact_mod_cast one_le_of_parErrLe hq le_rfl hw0 hw1 (by linarith) (hA 2 0 (by omega))
    have hC : 1 ≤ randomEdgePolyC q := le_trans (by norm_num) (le_randomEdgePolyC hq)
    have hl : 1 ≤ Real.log (2 * k) := by
      have h4 : Real.log 4 ≤ Real.log (2 * k) := Real.log_le_log (by norm_num) (by linarith)
      linarith [ma_log_four.1]
    have h5 : (1 : ℝ) ≤ k * Real.log (2 * k) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hl)
    have h6 : (1 : ℝ) ≤ (T₂ : ℝ) + (reE G : ℝ) / c * Real.log (2 : ℕ) := by
      linarith [mul_nonneg hW0 (Real.log_natCast_nonneg 2)]
    have h7 : (1 : ℝ) ≤ T := by
      refine le_trans ?_ hT
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith) h5) h6
    exact mc_two_sites hw0 hw1 hθ.le (by exact_mod_cast h7)
  · have hlow : 1 / 24 * ((reE G : ℝ) / c) * Real.log (1 / θ) ≤ T₂ := by
      obtain ⟨-, A, hA1, hA2, hcard⟩ := hc
      exact graph_log_lower_of_parErrLe hq h3 hA1 hA2 hcard hθ4 (hA 2 0 (by omega))
    have hη0 : 0 < θ ^ 4 / (160000 * (k : ℝ) ^ 6) := by positivity
    have hη1 : θ ^ 4 / (160000 * (k : ℝ) ^ 6) < 1 := by
      rw [div_lt_one (by positivity)]
      have h4 : θ ^ 4 ≤ 1 := pow_le_one₀ hθ.le (by linarith)
      have h5 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by linarith)
      linarith
    set R : ℕ := maReps θ (θ ^ 4 / (160000 * (k : ℝ) ^ 6)) with hR
    have hseed : ParErrLe (iidLawW n q (reW G) (R * T₂)) 1 1 (θ ^ 4 / (160000 * (k : ℝ) ^ 6)) :=
      parErrLe_mono (parErrLe_iidLawW_iterate hw0 hw1 (hA 1 1 (by omega)) (one_le_maReps hθ hθ4 hη0 hη1) le_rfl)
        (maReps_spec hθ hθ4 hη0 le_rfl)
    refine isCoherentDesign_of_seed_polyK hq hk hn hθ hθ4 hconn hc hseed (le_trans ?_ hT)
    rw [Nat.cast_mul]
    exact matched_count_le hq hk h3 hθ hθ4 hW0 hlow

/-- **Strong `k`-designs from a 2-design of error of order `θ⁴/k⁶`**, coefficient `2` on its gate count. -/
theorem randomEdgeSharpDesign : RandomEdgeSharpDesign := by
  intro q k hq hk n c θ G _ T₂ T hn hθ hθ4 hconn hc hS hT
  exact isCoherentDesign_of_seed_polyK hq hk hn hθ hθ4 hconn hc
    (ApproxDesign.aFwdLe_iidLawW_of_isStrongDesign (by omega) (reW_nonneg G) hS 1 1 (by omega)) hT

/-- **From a 2-design to a `k`-design of the same error**, polynomial in `k`, with an additional term `(E/c) log n`. -/
theorem randomEdgeMatchedLogPoly : RandomEdgeMatchedLogPoly := by
  intro q k hq hk n c θ G _ T₂ T hn hθ hθ4 hconn hc hS hT
  exact matchedLogPoly_of_aFwdLe hq hk hn hθ hθ4 hconn hc
    (ApproxDesign.aFwdLe_iidLawW_of_isStrongDesign (by omega) (reW_nonneg G) hS) hT

/-- **From a 2-design to a `k`-design of the same error at bounded degree**, polynomial in `k`. -/
theorem randomEdgeMatchedDegAnyPoly : RandomEdgeMatchedDegAnyPoly := by
  intro q k D hq hk n θ G _ T₂ T hn hθ hθ4 hconn hD hS hT
  have hA : AFwdLe (iidLawW n q (reW G) T₂) 2 θ :=
    ApproxDesign.aFwdLe_iidLawW_of_isStrongDesign (by omega) (reW_nonneg G) hS
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  refine matchedLogPoly_of_aFwdLe hq hk hn hθ hθ4 hconn hc hA (le_trans ?_ hT)
  have hC : 0 ≤ 25 * randomEdgePolyC q * (k * Real.log (2 * k) ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (randomEdgePolyC_pos hq).le)
      (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _))
  have h := mul_le_mul_of_nonneg_left (ml_div_mul_log_le_of_aFwdLe hq hn hconn hc hD hθ hθ4 hA) hC
  linarith only [h]

end StrongKDesign

end

import Designs.Graphs.GraphPacking
import Designs.Graphs.GridDAdj
import Designs.Graphs.GridDBrick
import Designs.Model.Windows
import Designs.Strong.Relative.FromWeak
import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Designs.Weak.Relative.HigherMoments.RandomEdges.Proof
import Results.Strong.Relative
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.CompleteGraph

/-!
# Strong relative-error `k`-designs on every architecture

A circuit that is a weak `k`-design with relative error `ε / q^(2nk)` is a strong `k`-design with relative error `ε`
(`isStrongRelativeDesign_of_div_pow`). The number of windows or gates for a weak design depends on the error through
`relCount k n δ = k min(L, n) + L log n + log(1/δ)`, `L = log(2k)`. At `δ = ε / q^(2nk)` this is at most
`4 n k log q + log(1/ε)` (`relCount_div_pow_le`), so the theorems on weak designs for every architecture give strong
designs with a count of order `n k + log(1/ε)` for fixed `q`.

## Main results

* **`strongRelKDesign : StrongRelKDesign`**: every fixed schedule, from `relKDesign`;
* **`strongRelRandomEdge : StrongRelRandomEdge`**: independent random gates, from `relRandomEdge`;
* `gridBrickworkRelDesign`: brickwork in `D` dimensions;
* `strongRelRandomEdgeGraph`, `strongRelRandomPairs`: random edges of a connected graph, and random pairs of sites.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The count -/

/-- `log m ≤ (2/5) m`, because `log m ≤ m / e`. -/
private theorem log_natCast_le (m : ℕ) : Real.log (m : ℝ) ≤ 2 / 5 * (m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 := Real.log_le_sub_one_of_pos (div_pos hm0 (Real.exp_pos 1))
    rw [Real.log_div hm0.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
    have h2 : Real.log (m : ℝ) ≤ m / Real.exp 1 := by linarith only [h1]
    rw [le_div_iff₀ (Real.exp_pos 1)] at h2
    have h3 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.log_natCast_nonneg m)
    linarith only [h2, h4]

/-- `relCount` at the error `ε / q^(2nk)`. -/
theorem relCount_div_pow_le {q k n : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    relCount k n (ε / (q : ℝ) ^ (2 * n * k)) ≤ 4 * (n * k * Real.log q) + Real.log (1 / ε) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hnk : (0 : ℝ) ≤ n * k := mul_nonneg (Nat.cast_nonneg n) hk0
  have h1 : Real.log (1 / (ε / (q : ℝ) ^ (2 * n * k))) = 2 * (n * k * Real.log q) + Real.log (1 / ε) := by
    rw [one_div_div, div_eq_mul_one_div ((q : ℝ) ^ (2 * n * k)) ε,
      Real.log_mul (pow_pos hq0 _).ne' (one_div_pos.2 hε).ne', Real.log_pow]
    push_cast
    ring
  have h2 : k * min (Real.log (2 * k)) (n : ℝ) ≤ (n : ℝ) * k :=
    (mul_le_mul_of_nonneg_left (min_le_right (Real.log (2 * k)) (n : ℝ)) hk0).trans_eq (mul_comm _ _)
  -- the second term, `log(2k) log n ≤ (4/5) k · (2/5) n`
  have h3 : Real.log (2 * k) ≤ 4 / 5 * (k : ℝ) := by
    have h := log_natCast_le (2 * k)
    push_cast at h
    linarith only [h]
  have h4 : Real.log (2 * k) * Real.log n ≤ 8 / 25 * ((n : ℝ) * k) :=
    (mul_le_mul h3 (log_natCast_le n) (Real.log_natCast_nonneg n) (mul_nonneg (by norm_num) hk0)).trans_eq (by ring)
  have h5 : (69 / 100 : ℝ) ≤ Real.log q := by
    have h : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast hq)
    linarith only [h, Real.log_two_gt_d9]
  have h6 := mul_le_mul_of_nonneg_left h5 hnk
  rw [relCount, h1]
  linarith only [h2, h4, h6, hnk]

/-- The error `ε / q^(2nk)` is in `(0, 1]`. -/
private theorem div_pow_mem {q : ℕ} (hq : 2 ≤ q) (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 < ε / (q : ℝ) ^ m ∧ ε / (q : ℝ) ^ m ≤ 1 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hQ : 1 ≤ (q : ℝ) ^ m := one_le_pow₀ hq1
  exact ⟨div_pos hε (zero_lt_one.trans_le hQ), (div_le_self hε.le hQ).trans hε1⟩

/-- The comparison of the counts for the weak design at the error `ε / q^(2nk)` with those of the strong design. -/
private theorem strongCount_le {q k n : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {a b l : ℝ}
    (ha : 0 ≤ a) (hab : 4 * a ≤ b) (hl : 0 ≤ l) :
    a * l * relCount k n (ε / (q : ℝ) ^ (2 * n * k)) ≤ b * l * (n * k * Real.log q + Real.log (1 / ε)) := by
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hX : 0 ≤ n * k * Real.log q :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg k)) (Real.log_natCast_nonneg q)
  have hR : relCount k n (ε / (q : ℝ) ^ (2 * n * k)) ≤ 4 * (n * k * Real.log q + Real.log (1 / ε)) := by
    linarith only [relCount_div_pow_le (k := k) (n := n) hq hε, hE]
  calc a * l * relCount k n (ε / (q : ℝ) ^ (2 * n * k))
      ≤ a * l * (4 * (n * k * Real.log q + Real.log (1 / ε))) := mul_le_mul_of_nonneg_left hR (mul_nonneg ha hl)
    _ = 4 * a * (l * (n * k * Real.log q + Real.log (1 / ε))) := by ring
    _ ≤ b * (l * (n * k * Real.log q + Real.log (1 / ε))) :=
        mul_le_mul_of_nonneg_right hab (mul_nonneg hl (add_nonneg hX hE))
    _ = b * l * (n * k * Real.log q + Real.log (1 / ε)) := by ring

/-! ## The two theorems for every architecture -/

/-- **Strong relative-error `k`-designs on every architecture**: the proof of `StrongRelKDesign`. -/
theorem strongRelKDesign : StrongRelKDesign := by
  intro q k n L K S ε hq hk hn hε hε1 hS hK
  obtain ⟨hδ0, hδ1⟩ := div_pow_mem hq (2 * n * k) hε hε1
  have hc : 4 * 10 ^ 11 * Real.log q * relCount k n (ε / (q : ℝ) ^ (2 * n * k)) ≤
      2 * 10 ^ 12 * Real.log q * (n * k * Real.log q + Real.log (1 / ε)) :=
    strongCount_le hq hε hε1 (by norm_num) (by norm_num) (Real.log_natCast_nonneg q)
  exact isStrongRelativeDesign_of_div_pow (by omega) hε.le
    (relKDesign q k n L K S _ hq hk hn hδ0 hδ1 hS (hc.trans hK))

/-- **Strong relative-error `k`-designs from random edges**: the proof of `StrongRelRandomEdge`. -/
theorem strongRelRandomEdge : StrongRelRandomEdge := by
  intro q k n w c T ε hq hk hn hε hε1 hc hw hT
  obtain ⟨hδ0, hδ1⟩ := div_pow_mem hq (2 * n * k) hε hε1
  have h1 : 2 * 10 ^ 12 * (Real.log q / c) * relCount k n (ε / (q : ℝ) ^ (2 * n * k)) ≤
      10 ^ 13 * (Real.log q / c) * (n * k * Real.log q + Real.log (1 / ε)) :=
    strongCount_le hq hε hε1 (by norm_num) (by norm_num) (div_nonneg (Real.log_natCast_nonneg q) hc.le)
  have h2 : 2 * 10 ^ 12 * Real.log q / c * relCount k n (ε / (q : ℝ) ^ (2 * n * k)) ≤ T := by
    rw [mul_div_assoc] at hT ⊢
    exact h1.trans hT
  exact isStrongRelativeDesign_of_div_pow (by omega) hε.le
    (relRandomEdge q k n w c T _ hq hk hn hδ0 hδ1 hc hw h2)

/-! ## Special cases -/

/-- **Brickwork in `D` dimensions**: the proof of `GridBrickworkRelDesign`. -/
theorem gridBrickworkRelDesign : GridBrickworkRelDesign := by
  intro q D k L s M ε σ S hq hD hk hL hε hε1 hσ hS hs
  have h := GridDBrick.hasWindows_brickwork hσ hS
  rw [Nat.mul_div_cancel_left s (by omega : 0 < 2 * D)] at h
  have h1 : HasWindows S s IsWindow :=
    StrongKDesign.hasWindows_mono h fun _ hB => GridD.isWindow_of_gridD (by omega) hB
  exact strongRelKDesign q k (L ^ D) M s S ε hq hk (GridD.two_le_pow hD hL) hε hε1 h1 hs

/-- **Random edges of a connected graph**: the proof of `StrongRelRandomEdgeGraph`. -/
theorem strongRelRandomEdgeGraph : StrongRelRandomEdgeGraph := by
  intro q k n m T G _ ε hq hk hn hm hconn hedge hε hε1 hT
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hconn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine strongRelRandomEdge q k n (reW G) ((m : ℝ) / reE G) T ε hq hk hn hε hε1 (div_pos hm0 hE)
    (isCutBoundE_reW hn hconn hedge) ?_
  rw [div_div_eq_mul_div, mul_div_assoc]
  exact hT

/-- **Uniformly random pairs of sites**: the proof of `StrongRelRandomPairs`, from the complete graph, which has edge
connectivity `n - 1` and `n (n - 1) / 2` edges. -/
theorem strongRelRandomPairs : StrongRelRandomPairs := by
  intro q k n T ε hq hk hn hε hε1 hT
  rw [← me_reW_top hn]
  refine strongRelRandomEdgeGraph q k n (n - 1) T ⊤ ε hq hk hn (by omega) (connected_top hn)
    (isEdgeConnected_top hn) hε hε1 ?_
  rw [reE_top_div hn]
  refine (le_of_eq ?_).trans hT
  ring

end StrongKDesign

end

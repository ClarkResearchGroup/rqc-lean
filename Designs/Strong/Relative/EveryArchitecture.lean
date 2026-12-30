import Designs.Graphs.GraphPacking
import Designs.Graphs.GridDAdj
import Designs.Graphs.GridDBrick
import Designs.Model.Windows
import Designs.Strong.Relative.BrickworkDesign
import Designs.Strong.Relative.RandomGateGap
import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Designs.Weak.Relative.HigherMoments.RandomEdges.Proof
import Results.Strong.Relative
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.CompleteGraph

/-!
# Strong relative-error `k`-designs on every architecture

The first windows, or the first random gates, are a burn-in: they are a weak `k`-design with relative error `1`
(`relKDesign`, `relRandomEdge`). This takes a multiple of `log(q) relCount k n 1` windows, where
`relCount k n 1 = k min(L, n) + L log n` and `L = log(2k)`. Every further window multiplies the squared distance to the
global twirl by at most `2q/(q² + 1)`, for all numbers of copies of the unitary and of its conjugate
(`hsN_chanList_le_of_isWindow`). A random gate multiplies the distance by at most `1 - c (q - 1)²/(2 (q² + 1))`, if every
cut is crossed with probability at least `c` (`hsN_annChanW_sub_haarCE_le_of_cut`). The count follows from
`isStrongRelativeDesign_of_burnIn_count`: the distance must fall to `ε q^(-nk)`, up to terms of the order of the
burn-in.

## Main results

* **`strongRelKDesign : StrongRelKDesign`**: every fixed schedule;
* **`strongRelRandomEdge : StrongRelRandomEdge`**: independent random gates;
* `gridBrickworkRelDesign`: brickwork in `D` dimensions;
* `strongRelRandomEdgeGraph`, `strongRelRandomPairs`: random edges of a connected graph, and random pairs of sites.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw randomEdgeLaw circuitLaw_get_ofFn)

/-! ## The two theorems for every architecture -/

/-- **Strong relative-error `k`-designs on every architecture**: the proof of `StrongRelKDesign`. -/
theorem strongRelKDesign : StrongRelKDesign := by
  intro q k n L K S ε hq hk hn hε hε1 hS hK
  have hρ := brickRate_pos hq
  have hW := one_le_log_mul_relCount hq hk (by omega : 1 ≤ n)
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hQ : 0 ≤ n * k * Real.log q :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
  change 2 * (n * k * Real.log q + Real.log (1 / ε)) / brickRate q + _ ≤ (K : ℝ) at hK
  rw [mul_assoc (3 * 10 ^ 6 : ℝ)] at hK
  set K₀ := ⌈2 * 10 ^ 6 * Real.log q * relCount k n 1⌉₊ with hK₀
  rw [mul_assoc] at hK₀
  set W := Real.log q * relCount k n 1 with hWdef
  have hK1 : (K₀ : ℝ) < 2 * 10 ^ 6 * W + 1 := hK₀ ▸ Nat.ceil_lt_add_one (by linarith only [hW])
  have hmain : 2 * (n * k * Real.log q + Real.log (1 / ε) + 6 * W) / brickRate q + K₀ ≤ K := by
    have h1 : 2 * (6 * W) / brickRate q ≤ 60 * W := by
      rw [div_le_iff₀ hρ]
      have := mul_le_mul_of_nonneg_left (one_le_five_mul_brickRate hq) (by linarith only [hW] : 0 ≤ 12 * W)
      linarith only [this]
    rw [mul_add, add_div]
    linarith only [hK1, hW, h1, hK]
  have h0 : 0 ≤ 2 * (n * k * Real.log q + Real.log (1 / ε) + 6 * W) / brickRate q :=
    div_nonneg (by linarith only [hQ, hE, hW]) hρ.le
  obtain ⟨T, rfl⟩ : ∃ T, K = K₀ + T := by
    have h1 : K₀ ≤ K := by
      have : (K₀ : ℝ) ≤ K := by linarith only [hmain, h0]
      exact_mod_cast this
    exact ⟨K - K₀, by omega⟩
  obtain ⟨l₁, l₂, hl, h₁, h₂⟩ := hasWindowsL_split K₀ T _ ((hasWindows_iff _ _ _).1 hS)
  have hburn : IsRelativeDesign (circuitLaw q l₁.get) k 1 :=
    relKDesign q k n _ K₀ _ 1 hq hk hn one_pos le_rfl ((hasWindows_get_iff _ _ _).2 h₁) (Nat.le_ceil _)
  have := nonempty_reg (n := n) (show 1 ≤ q by omega)
  rw [← circuitLaw_get_ofFn, hl]
  refine isStrongRelativeDesign_of_burnIn_count (D := T * (brickRate q / 2)) hq hk hε (fun p p' hp V =>
    (formAvg_sectorVec_le hburn hp V).trans (by linarith only [(Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ _)]))
    (fun p p' _ => ?_) ?_
  · have h := hsN_chanList_sub_haarCE_le_of_windows (t := p) (t' := p') (α := PReg n q p p') (windowFactor_mem hq).1.le
      (fun hB _ hY => hsN_chanList_le_of_isWindow hq hn hB hY) h₂ (measChoi p p' (circuitLaw q l₁.get))
    have e : Real.exp (-((T : ℝ) * (brickRate q / 2))) ^ 2 = (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ T := by
      rw [← exp_neg_brickRate hq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [measChoi_circuitLaw, ← chanList_append, haarCE_chanList, ← measChoi_haar] at h
    rwa [measChoi_circuitLaw, measChoi_circuitLaw, e]
  · push_cast at hmain
    have h1 : 2 * (n * k * Real.log q + Real.log (1 / ε) + 6 * W) / brickRate q ≤ T := by linarith only [hmain]
    rw [div_le_iff₀ hρ] at h1
    linarith only [h1]

/-- `1/10 ≤ (q - 1)²/(2 (q² + 1))`, with equality for qubits. -/
theorem one_le_ten_mul_gateRate {q : ℕ} (hq : 2 ≤ q) : 1 ≤ 10 * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [mul_div_assoc', one_le_div (by positivity)]
  nlinarith only [hq2]

/-- **Strong relative-error `k`-designs from random edges**: the proof of `StrongRelRandomEdge`. -/
theorem strongRelRandomEdge : StrongRelRandomEdge := by
  intro q k n w c T ε hq hk hn hε hε1 hc hw hT
  have hW := one_le_log_mul_relCount hq hk (by omega : 1 ≤ n)
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hQ : 0 ≤ n * k * Real.log q :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
  have hc1 := IsCutBoundE.le_one hn hw
  have hρ1 := one_le_ten_mul_gateRate hq
  have hκ := gateFactor_pos hq hn hw
  have hq1 : ((q : ℝ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (by exact_mod_cast (by omega : q ≠ 1)))
  have hgap := fun (p p' : ℕ) (T : ℕ) => hsN_annChanW_sub_haarCE_le_of_cut (p := p) (p' := p') (α := PReg n q p p')
    hq hn hw T
  have hρe : 2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) - 1) ^ 2 = (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)))⁻¹ := by
    rw [inv_div]
  rw [hρe] at hT
  generalize ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) = ρ at hT hρ1 hκ hgap
  have hρ : 0 < ρ := by linarith only [hρ1]
  rw [mul_assoc (3 * 10 ^ 6 : ℝ)] at hT
  set T₀ := ⌈2 * 10 ^ 6 * Real.log q / c * relCount k n 1⌉₊ with hT₀
  have hburn : IsRelativeDesign (randomEdgeLaw q w T₀) k 1 :=
    relRandomEdge q k n w c T₀ 1 hq hk hn one_pos le_rfl hc hw (Nat.le_ceil _)
  rw [show 2 * 10 ^ 6 * Real.log q / c * relCount k n 1 = 2 * 10 ^ 6 * (Real.log q * relCount k n 1) / c by ring] at hT₀
  set W := Real.log q * relCount k n 1 with hWdef
  have hW0 : 0 ≤ W := by linarith only [hW]
  have hT1 : (T₀ : ℝ) < 2 * 10 ^ 6 * W / c + 1 := hT₀ ▸ Nat.ceil_lt_add_one (by positivity)
  have hmain : (n * k * Real.log q + Real.log (1 / ε) + 6 * W) / (ρ * c) + T₀ ≤ T := by
    have h1 : 6 * W / (ρ * c) ≤ 60 * W / c := by
      rw [div_le_div_iff₀ (by positivity) hc]
      have := mul_le_mul_of_nonneg_left hρ1 (mul_nonneg (by linarith only [hW0] : 0 ≤ 6 * W) hc.le)
      linarith only [this]
    have h2 : 1 ≤ 6 * W / c := (one_le_div hc).2 (hc1.trans hW)
    have h3 : (ρ⁻¹ * (n * k * Real.log q + Real.log (1 / ε)) + 3 * 10 ^ 6 * W) / c =
        (n * k * Real.log q + Real.log (1 / ε)) / (ρ * c) + 3 * 10 ^ 6 * W / c := by
      field_simp
    rw [h3] at hT
    have h4 : 0 ≤ W / c := div_nonneg hW0 hc.le
    rw [add_div, mul_div_assoc 6 W]
    rw [mul_div_assoc] at h1 h2 hT hT1
    rw [mul_div_assoc 60] at h1
    linarith only [hT1, h1, h2, h4, hT]
  have h0 : 0 ≤ (n * k * Real.log q + Real.log (1 / ε) + 6 * W) / (ρ * c) :=
    div_nonneg (by linarith only [hQ, hE, hW]) (by positivity)
  obtain ⟨T₁, rfl⟩ : ∃ T₁, T = T₀ + T₁ := by
    have h1 : T₀ ≤ T := by
      have : (T₀ : ℝ) ≤ T := by linarith only [hmain, h0]
      exact_mod_cast this
    exact ⟨T - T₀, by omega⟩
  have := nonempty_reg (n := n) (show 1 ≤ q by omega)
  have := hburn.1
  have := ApproxDesign.isProbabilityMeasure_randomEdgeLaw (q := q) hw.1 hw.2.1 (T₀ + T₁)
  refine isStrongRelativeDesign_of_burnIn_count (D := T₁ * (c * ρ)) hq hk hε (fun p p' hp V =>
    (formAvg_sectorVec_le hburn hp V).trans (by linarith only [(Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ _)]))
    (fun p p' _ => ?_) ?_
  · have h := hgap p p' T₁ (measChoi p p' (randomEdgeLaw q w T₀))
    rw [measChoi_randomEdgeLaw p p' hw.1 hw.2.1 T₀, ← annChanW_add, haarCE_annChanW _ _ _ _ hw.2.1,
      ← measChoi_haar, ← measChoi_randomEdgeLaw p p' hw.1 hw.2.1, ← measChoi_randomEdgeLaw p p' hw.1 hw.2.1] at h
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_pos hκ _).le ?_ 2) (hsN_nonneg _))
    rw [← mul_neg, Real.exp_nat_mul]
    refine pow_le_pow_left₀ hκ.le ?_ T₁
    have h1 := Real.add_one_le_exp (-(c * ρ))
    linarith only [h1]
  · push_cast at hmain
    have h1 : (n * k * Real.log q + Real.log (1 / ε) + 6 * W) / (ρ * c) ≤ T₁ := by linarith only [hmain]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith only [h1]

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
  rw [div_div_eq_mul_div, mul_div_assoc, mul_comm]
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

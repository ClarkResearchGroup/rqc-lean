import Designs.Operational.Graph
import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.Middle
import Designs.Strong.Additive.HigherMoments.RandomEdges.Cascade
import Designs.Strong.Additive.HigherMoments.RandomEdges.Design
import Results.Strong.Additive.HigherMoments.RandomEdges.Architectures

/-!
# Strong `k`-designs from gates on uniformly random pairs

`T` gates on uniformly random pairs of the `n` sites are split in two halves. Each half has parallel error at most
`β = θ² / (2 (4k + 2)²)`, `θ = min ε (1/4)`, in every sector `p + p' ≤ k` (`middleAllToAll`), and the cascade lift
(`randomEdgeStrongOfParallel`) joins them.

## Main results

* **`randomEdgeAllToAllConstCasc : RandomEdgeAllToAllConstCasc`**: strong error `ε` for
  `T ≥ 3 · 10⁷ (1 + log q)² n k log(2k) log(2nk/ε)` gates.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Strong `k`-designs from gates on uniformly random pairs**, `3 · 10⁷ (1 + log q)² n k log(2k) log(2nk/ε)` gates. -/
theorem randomEdgeAllToAllConstCasc : RandomEdgeAllToAllConstCasc := by
  intro q k n ε T hq hk hn hε hε1 hT
  have hlq := log_nonneg_of_two_le hq
  set Cm : ℝ := 24 * 10 ^ 5 * (1 + Real.log q) ^ 2 with hCmd
  have hCm : 0 < Cm := by positivity
  have hCA : 12 * Cm + 2 ≤ 3 * 10 ^ 7 * (1 + Real.log q) ^ 2 := by
    have h : 1 ≤ (1 + Real.log q) ^ 2 := one_le_pow₀ (by linarith)
    rw [hCmd]
    linarith only [h]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set θ : ℝ := min ε (1 / 4) with hθdef
  have hθ : 0 < θ := lt_min hε (by norm_num)
  have hθ4 : θ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨hβ0, hβθ, -, hβe⟩ := casc_beta_facts hθ hθ4 k
  set β : ℝ := θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2) with hβ
  obtain ⟨hΛ1, hL1, -, -⟩ := mw_logs hk hn hβ0 (by linarith)
  set Λε := Real.log (2 * n * k / ε) with hΛε
  set L := Real.log (2 * k) with hL
  -- `log (2nk/β) ≤ 6 log (2nk/ε)`
  set X : ℝ := 2 * n * k / ε with hX
  have hnk : 4 * (k : ℝ) ≤ 2 * n * k := by nlinarith
  have hXm : 2 * (n : ℝ) * k ≤ X := by
    rw [hX, le_div_iff₀ hε]
    exact mul_le_of_le_one_right (by positivity) hε1
  have hX8 : (8 : ℝ) ≤ X := by linarith
  have hθX : 1 / θ ≤ X := by
    rw [div_le_iff₀ hθ]
    rcases min_choice ε (1 / 4) with h | h
    · rw [hθdef, h, hX, div_mul_cancel₀ _ hε.ne']
      linarith
    · rw [hθdef, h]
      linarith
  have hΛ6 : Real.log (2 * n * k / β) ≤ 6 * Λε := by
    have h1 : 2 * n * k / β ≤ X ^ 6 := by
      have e : 2 * n * k / β = 2 * n * k * 2 * (4 * k + 2) ^ 2 * (1 / θ) ^ 2 := by
        rw [hβ]
        field_simp
      have h2 : 2 * (4 * (k : ℝ) + 2) ^ 2 ≤ X ^ 3 := by
        have h3 : 4 * (k : ℝ) + 2 ≤ 5 / 4 * X := by linarith
        have h4 : (4 * (k : ℝ) + 2) ^ 2 ≤ (5 / 4 * X) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        have h5 : 8 * X ^ 2 ≤ X * X ^ 2 := mul_le_mul_of_nonneg_right hX8 (sq_nonneg X)
        have h6 := sq_nonneg X
        rw [show X ^ 3 = X * X ^ 2 by ring]
        rw [mul_pow] at h4
        linarith
      have h7 : (1 / θ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hθX 2
      rw [e, show X ^ 6 = X * X ^ 3 * X ^ 2 by ring, mul_assoc (2 * (n : ℝ) * k)]
      exact mul_le_mul (mul_le_mul hXm h2 (by positivity) (by linarith)) h7 (by positivity) (by positivity)
    have h8 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, ← hΛε, Nat.cast_ofNat] at h8
  have hΛε1 : 1 ≤ Λε := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 8) hX8
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, ← hΛε] at h
    have := Real.log_two_gt_d9
    push_cast at h
    linarith
  set P : ℝ := n * k * L * Λε with hP
  have hnk1 : (1 : ℝ) ≤ n * k := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hnk1 hL1) hΛε1
  set T₀ : ℕ := ⌈6 * Cm * P⌉₊ with hT₀
  have hF : AFwdLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T₀) k β := by
    refine middleAllToAll hq hk hn hβ0 (by linarith) (le_trans ?_ (Nat.le_ceil _))
    have h1 := mul_le_mul_of_nonneg_left hΛ6 (show 0 ≤ Cm * n * k * L by
      have : 0 ≤ L := by linarith
      positivity)
    refine h1.trans (le_of_eq ?_)
    rw [hP]
    ring
  have h2T : 2 * (1 * T₀) ≤ T := by
    have h1 : (T₀ : ℝ) ≤ 6 * Cm * P + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : ((2 * (1 * T₀) : ℕ) : ℝ) ≤ T := by
      refine le_trans ?_ hT
      have h3 := mul_le_mul_of_nonneg_right hCA (show 0 ≤ P by linarith)
      have e : 3 * 10 ^ 7 * (1 + Real.log q) ^ 2 * n * k * L * Λε = 3 * 10 ^ 7 * (1 + Real.log q) ^ 2 * P := by
        rw [hP]
        ring
      rw [e]
      push_cast
      linarith only [h1, h3, hP1]
    exact_mod_cast h2
  have h := randomEdgeStrongOfParallel n q k (reW (⊤ : SimpleGraph (Fin n))) (reW_nonneg _)
    (sum_reW (reE_top_pos hn)) T₀ 1 T β le_rfl hF h2T
  rw [hβe] at h
  rw [← ApproxDesign.randomEdgeLaw_reW_top hn]
  exact (ApproxDesign.isStrongDesign_reW_iff hn (connected_top hn) T k ε).2 (sErrLe_mono h (min_le_left _ _))

end StrongKDesign

end

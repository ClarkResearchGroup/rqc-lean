import Designs.Operational.AdditiveFromRelative
import Misc.Designs.Sharpenings.SlowestGraphConstants.StrongRelLower
import Misc.Designs.Sharpenings.SlowestGraphConstants.StrongRelUpper
import Misc.Designs.Sharpenings.SlowestGraphConstants.WeakAdditiveLower

/-!
# The slowest graph for weak additive and for strong relative error

* `weakAddConnected : WeakAddConnected`: from the bound for weak relative error `ε²` with twice as many gates.
* `slowestGraphWeakAdditive : SlowestGraphWeakAdditive`: `n² log n / (4 weakGap q)` gates, for qubits `1.25 n² log n`.
* `slowestGraphStrongRel : SlowestGraphStrongRel`: `n³ log q / weakGap q` gates, for qubits `3.47 n³`.
-/

noncomputable section

namespace StrongKDesign.SlowestGraphConstants

open StrongDesign StrongDesign.SlowestGraphWeak
open ApproxDesign (DiamondLe IsStrongRelativeDesign randomEdgeLaw)

/-- **Weak additive 2-designs on every connected graph** (`WeakAddConnected`). -/
theorem weakAddConnected : WeakAddConnected := by
  intro q δ hq hδ
  obtain ⟨n₀, h₀⟩ := weakRelConnected q δ hq hδ
  refine ⟨max n₀ 2, fun n hn G _ hG ε hε hε1 T hT => ?_⟩
  obtain ⟨hn₀, hn2⟩ : n₀ ≤ n ∧ 2 ≤ n := max_le_iff.1 hn
  have hrel := h₀ n hn₀ G hG (ε ^ 2) (pow_pos hε 2) (pow_le_one₀ hε.le hε1) (2 * T) (by
    push_cast
    have e : (1 + δ) * ((reE G : ℝ) * Real.log ((n : ℝ) / ε ^ 2) / weakGap q) =
        2 * ((1 + δ) * ((reE G : ℝ) * Real.log ((n : ℝ) / ε ^ 2) / (2 * weakGap q))) := by
      ring
    rw [e]
    linarith only [hT])
  exact ApproxDesign.additiveOfRelativeDepth n q (reW G) T (2 * T) 2 ε (by omega) (reW_nonneg G)
    (sum_reW (reE_pos hn2 hG)) hε.le le_rfl hrel

/-- **The lollipop is the slowest graph for weak additive error**, to leading order. -/
theorem slowestGraphWeakAdditive : SlowestGraphWeakAdditive := by
  intro q ε δ hq hε hε1 hδ
  obtain ⟨n₁, h₁⟩ := weakAddConnected q (δ / 2) hq (half_pos hδ)
  obtain ⟨n₂, h₂⟩ := lollipopWeakAddLower q ε δ hq hε hε1 hδ
  obtain ⟨n₃, h₃⟩ := exists_log_div_le hδ (pow_pos hε 2)
  refine ⟨max (max n₁ n₂) n₃, fun n hn => ?_⟩
  obtain ⟨hn₁, hn₂⟩ : n₁ ≤ n ∧ n₂ ≤ n := max_le_iff.1 ((le_max_left _ _).trans hn)
  have hn₃ : n₃ ≤ n := (le_max_right _ _).trans hn
  refine ⟨fun G _ hG T hT => ?_, h₂ n hn₂⟩
  have hg := weakGap_pos hq
  have hlog := h₃ n hn₃
  have h4 := h₁ n hn₁ G hG ε hε hε1.le T (by
    refine le_trans ?_ hT
    have hE0 : (0 : ℝ) ≤ (reE G : ℝ) := Nat.cast_nonneg _
    have h5 := mul_le_mul_of_nonneg_left hlog hE0
    have h6 := mul_le_mul_of_nonneg_right (SlowestGraph.two_mul_reE_le_sq G)
      (mul_nonneg (by linarith only [hδ] : 0 ≤ 1 + δ) (Real.log_natCast_nonneg n))
    have e1 : (1 + δ / 2) * ((reE G : ℝ) * Real.log ((n : ℝ) / ε ^ 2) / (2 * weakGap q)) =
        2 * ((reE G : ℝ) * ((1 + δ / 2) * Real.log ((n : ℝ) / ε ^ 2))) / (4 * weakGap q) := by
      ring
    have e2 : (1 + δ) * ((n : ℝ) ^ 2 * Real.log n / (4 * weakGap q)) =
        (n : ℝ) ^ 2 * ((1 + δ) * Real.log n) / (4 * weakGap q) := by ring
    rw [e1, e2]
    refine div_le_div_of_nonneg_right ?_ (by linarith only [hg])
    linarith only [h5, h6])
  intro R _ _ X hX hX1
  exact (h4 R X hX hX1).trans (by linarith only [hε])

/-- The path of `n / log₂ n` sites is long. -/
theorem exists_path_ge (L₀ : ℕ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → L₀ ≤ n / Nat.log 2 n := by
  obtain ⟨n₁, h₁⟩ := path_length one_pos
  obtain ⟨x₁, hx₁⟩ := TorusWeak.poly_le_exp one_pos (4 * (L₀ : ℝ)) 1
  obtain ⟨n₂, h₂⟩ := exists_log_ge (max 1 x₁)
  refine ⟨max n₁ (max n₂ 1), fun n hn => ?_⟩
  obtain ⟨hn₁, hn₃⟩ : n₁ ≤ n ∧ max n₂ 1 ≤ n := max_le_iff.1 hn
  obtain ⟨hn₂, hn1⟩ : n₂ ≤ n ∧ 1 ≤ n := max_le_iff.1 hn₃
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨-, -, hnL⟩ := h₁ n hn₁
  have hxm := h₂ n hn₂
  have hx1 : 1 ≤ Real.log n := (le_max_left _ _).trans hxm
  have h3 := hx₁ (Real.log n) ((le_max_right _ _).trans hxm)
  rw [pow_one, one_mul, Real.exp_log hn0] at h3
  have h4 : 4 * Real.log n * (L₀ : ℝ) ≤ 4 * Real.log n * ((n / Nat.log 2 n : ℕ) : ℝ) := by
    linarith only [h3, hnL]
  have h5 : (L₀ : ℝ) ≤ ((n / Nat.log 2 n : ℕ) : ℝ) := le_of_mul_le_mul_left h4 (by linarith only [hx1])
  exact Nat.cast_le.1 h5

/-- A graph has at most `n²/2` edges, and a fixed `ε` does not change the leading term. -/
theorem strongRel_edges_le (q : ℕ) (ε δ : ℝ) (hq : 2 ≤ q) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (1 + δ / 2) * ((reE G : ℝ) * (2 * n * Real.log q + Real.log (1 / ε)) / weakGap q) ≤
        (1 + δ) * ((n : ℝ) ^ 3 * Real.log q / weakGap q) := by
  have hg := weakGap_pos hq
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have _ := hε
  have _ := hε1
  obtain ⟨n₀, h₀⟩ := exists_nat_ge ((1 + δ / 2) * Real.log (1 / ε) / (δ * Real.log q))
  refine ⟨n₀, fun n hn G _ => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hE0 : (0 : ℝ) ≤ (reE G : ℝ) := Nat.cast_nonneg _
  have h1 : (1 + δ / 2) * Real.log (1 / ε) ≤ n * (δ * Real.log q) :=
    (div_le_iff₀ (mul_pos hδ hL)).1 (h₀.trans (Nat.cast_le.2 hn))
  have h2 : (1 + δ / 2) * (2 * n * Real.log q + Real.log (1 / ε)) ≤ (1 + δ) * (2 * n * Real.log q) := by
    linarith only [h1]
  have h3 := mul_le_mul_of_nonneg_left h2 hE0
  have h4 := mul_le_mul_of_nonneg_right (SlowestGraph.two_mul_reE_le_sq G)
    (mul_nonneg (by linarith only [hδ] : 0 ≤ 1 + δ) (mul_nonneg hn0 hL.le))
  have e1 : (1 + δ / 2) * ((reE G : ℝ) * (2 * n * Real.log q + Real.log (1 / ε)) / weakGap q) =
      (reE G : ℝ) * ((1 + δ / 2) * (2 * n * Real.log q + Real.log (1 / ε))) / weakGap q := by
    ring
  have e2 : (1 + δ) * ((n : ℝ) ^ 3 * Real.log q / weakGap q) =
      (n : ℝ) ^ 2 * ((1 + δ) * (n * Real.log q)) / weakGap q := by
    ring
  rw [e1, e2]
  refine div_le_div_of_nonneg_right ?_ hg.le
  linarith only [h3, h4]

/-- **The lollipop is the slowest graph for strong relative error**, to leading order. -/
theorem slowestGraphStrongRel : SlowestGraphStrongRel := by
  intro q ε δ hq hε hε1 hδ
  obtain ⟨n₁, h₁⟩ := strongRelConnected q (δ / 2) hq (half_pos hδ)
  obtain ⟨n₂, L₀, a, ha, h₂⟩ := lollipopStrongRelLower q ε δ hq hε hδ
  obtain ⟨n₃, h₃⟩ := strongRel_edges_le q ε δ hq hε hε1 hδ
  obtain ⟨n₄, h₄⟩ := path_length ha
  obtain ⟨n₅, h₅⟩ := exists_path_ge L₀
  refine ⟨max (max n₁ n₂) (max n₃ (max n₄ n₅)), fun n hn => ?_⟩
  obtain ⟨hn₁, hn₂⟩ : n₁ ≤ n ∧ n₂ ≤ n := max_le_iff.1 ((le_max_left _ _).trans hn)
  obtain ⟨hn₃, hn₆⟩ : n₃ ≤ n ∧ max n₄ n₅ ≤ n := max_le_iff.1 ((le_max_right _ _).trans hn)
  obtain ⟨hn₄, hn₅⟩ : n₄ ≤ n ∧ n₅ ≤ n := max_le_iff.1 hn₆
  exact ⟨fun G _ hG T hT => h₁ n hn₁ G hG ε hε hε1 T ((h₃ n hn₃ G).trans hT),
    h₂ n _ hn₂ (h₅ n hn₅) (h₄ n hn₄).2.1⟩

end StrongKDesign.SlowestGraphConstants

end

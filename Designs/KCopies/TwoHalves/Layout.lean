import Designs.KCopies.TwoHalves.Proof
import Designs.Model.TwoCopies
import Designs.Model.MiddleStatement
import Mathlib.Basic.Real.Basic
import Designs.Constants.Basic
import Designs.Graphs.TiledSweeps
import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.Strong.Additive.HigherMoments.Sweeps.Statement

/-!
# Seed, middle, middle, seed

The part of the proof of `SweepSharpDesign` that does not depend on how the middle theorem is proved.

## Main results

* **`sErrLe_of_middleWinAt`**: a middle theorem for `N` sweeps with seed accuracy `η`, a 2-design bound for the sweeps
  and `cascadeLift` give a strong `k`-design after `2 ⌈R₂ ε'⌉ + 2 N` sweeps, `ε' ≤ η`;
* `headline_log`: `log (2nk/θ) ≤ 5 log (2nk/ε)` at `θ = ε² / (8 (2k+1)²)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

/-- The law of a schedule depends only on its list of gates. -/
theorem headline_lawAvg_congr {L L' : ℕ} {S : Fin L → Edge n} {S' : Fin L' → Edge n}
    (h : List.ofFn S = List.ofFn S') : lawAvg (q := q) S = lawAvg S' := by
  have hL : L = L' := by simpa using congrArg List.length h
  subst hL
  rw [List.ofFn_inj.1 h]

/-- The half-norm target of the two middle parts. -/
def headlineTheta (ε : ℝ) (k : ℕ) : ℝ := ε ^ 2 / (8 * (2 * (k : ℝ) + 1) ^ 2)

theorem headlineTheta_pos {ε : ℝ} (hε : 0 < ε) : 0 < headlineTheta ε k := by
  unfold headlineTheta
  positivity

theorem headlineTheta_le_half {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : headlineTheta ε k ≤ 1 / 2 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have h2 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
  unfold headlineTheta
  rw [div_le_iff₀ (by positivity)]
  linarith only [h1, h2]

/-- The error of the two-block lift at `θ = headlineTheta ε k` is `ε`. -/
theorem headline_error {ε : ℝ} (hε : 0 < ε) :
    (2 * (k : ℝ) + 1) * (√(2 * headlineTheta ε k) + √(2 * headlineTheta ε k)) = ε := by
  have hk : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have h : 2 * headlineTheta ε k = (ε / (2 * (2 * (k : ℝ) + 1))) ^ 2 := by
    unfold headlineTheta
    field_simp
    ring
  rw [h, Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- `log (2nk/θ) ≤ 5 log (2nk/ε)` at `θ = headlineTheta ε k`. -/
theorem headline_log {ε : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (2 * n * k / headlineTheta ε k) ≤ 5 * Real.log (2 * n * k / ε) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ := headlineTheta_pos (k := k) hε
  have h : 2 * (n : ℝ) * k / headlineTheta ε k ≤ (2 * n * k / ε) ^ 5 := by
    have h25 : (2 * (k : ℝ) + 1) ^ 2 ≤ (5 / 2 * k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hA : 2 * (n : ℝ) * k / headlineTheta ε k = 16 * n * k * (2 * k + 1) ^ 2 / ε ^ 2 := by
      unfold headlineTheta
      field_simp
      ring
    have hB : 16 * (n : ℝ) * k * (2 * k + 1) ^ 2 ≤ (2 * n * k) ^ 5 := by
      have h1 : 16 * (n : ℝ) * k * (2 * k + 1) ^ 2 ≤ 100 * n * k ^ 3 := by
        have := mul_le_mul_of_nonneg_left h25 (by positivity : (0 : ℝ) ≤ 16 * n * k)
        linear_combination this
      have h2 : (100 : ℝ) ≤ 32 * n ^ 4 * k ^ 2 := by
        have hn4 : (16 : ℝ) ≤ n ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn2 4
          linarith only [this]
        have hk4 : (4 : ℝ) ≤ k ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hk2 2
          linarith only [this]
        have := mul_le_mul hn4 hk4 (by norm_num) (by positivity)
        linarith only [this]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ n * k ^ 3)
      calc 16 * (n : ℝ) * k * (2 * k + 1) ^ 2 ≤ 100 * (n * k ^ 3) := by linarith only [h1]
        _ ≤ 32 * (n : ℝ) ^ 4 * (k : ℝ) ^ 2 * ((n : ℝ) * (k : ℝ) ^ 3) := h3
        _ = (2 * (n : ℝ) * k) ^ 5 := by ring
    rw [hA, div_pow]
    exact div_le_div₀ (by positivity) hB (by positivity) (pow_le_pow_of_le_one hε.le hε1 (by norm_num))
  have := Real.log_le_log (by positivity) h
  rwa [Real.log_pow] at this

/-- `1 ≤ log (2k)`, `2 ≤ log (2nk/ε)`. -/
theorem headline_logs {ε : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ Real.log (2 * k) ∧ 2 ≤ Real.log (2 * n * k / ε) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := Real.log_two_gt_d9
  constructor
  · have h4 : Real.log (2 ^ 2) ≤ Real.log (2 * k) := Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_pow] at h4
    push_cast at h4
    linarith only [h2, h4]
  · have h8 : (2 : ℝ) ^ 3 ≤ 2 * n * k / ε := by
      rw [le_div_iff₀ hε]
      have := mul_le_mul hn2 hk2 (by norm_num) (by positivity)
      linarith only [this, hε1]
    have h4 := Real.log_le_log (by norm_num) h8
    rw [Real.log_pow] at h4
    push_cast at h4
    linarith only [h2, h4]

/-- **Seed, middle, middle, seed.** `hmid` is used twice: forward on the first half and for the inverse law on the
second one. -/
theorem sErrLe_of_middleWinAt {Pw : List (Edge n) → Prop} {R₂ : ℝ → ℝ} {N R M : ℕ} {η ε ε' : ℝ}
    {S : Fin M → Edge n} (hK : K2Tiled n q Pw R₂) (hmid : MiddleWinAt n q k (Tiled N Pw) (headlineTheta ε k) 1 η)
    (hε : 0 < ε) (h0 : 0 < ε') (h1 : ε' ≤ 1) (hη : ε' ≤ η) (hS : HasWindows S 1 (Tiled R Pw))
    (hR : 2 * ⌈R₂ ε'⌉₊ + 2 * N ≤ R) : SErrLe (lawAvg (q := q) S) k ε := by
  set s := ⌈R₂ ε'⌉₊ with hs
  obtain ⟨x, l, y, hl, hSl⟩ := hasWindowsL_one_tiled.1 ((hasWindows_iff S 1 _).1 hS)
  rw [show R = s + (N + (N + (s + (R - (2 * s + 2 * N))))) by omega] at hl
  obtain ⟨l₁, m₁, rfl, h₁, hm₁⟩ := tiled_split hl
  obtain ⟨l₂, m₂, rfl, h₂, hm₂⟩ := tiled_split hm₁
  obtain ⟨l₃, m₃, rfl, h₃, hm₃⟩ := tiled_split hm₂
  obtain ⟨l₄, z, rfl, h₄, -⟩ := tiled_split hm₃
  have hseed : ∀ w : List (Edge n), Tiled s Pw w → MErrLe (q := q) w.get η := fun w hw =>
    mErrLe_mono (mErrLe_of_sErrLe_two ((ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe w.get 2 ε').1
      (hK ε' h0 h1 s _ w.get (by rwa [List.ofFn_get]) (Nat.le_ceil _)))) hη
  have hwin : ∀ t : List (Edge n), Tiled N Pw t → HasWindows t.get 1 (Tiled N Pw) := fun t ht =>
    (hasWindows_get_iff _ _ _).2 (hasWindowsL_one_tiled.2 ⟨[], t, [], ht, by simp⟩)
  have hA := (hmid _ _ l₁.get l₂.get (hseed _ h₁) (hwin _ h₂)).1
  have hB := (hmid _ _ l₄.get l₃.get (hseed _ h₄) (hwin _ h₃)).2
  have h := cascadeLift n q k _ _ (cat l₁.get l₂.get) (cat l₃.get l₄.get) _ _ hA hB
  rw [headline_error hε] at h
  have h' := sErrLe_cat_sandwich x.get _ (z ++ y).get h
  have e : List.ofFn S = List.ofFn (cat (cat x.get (cat (cat l₁.get l₂.get) (cat l₃.get l₄.get))) (z ++ y).get) := by
    simp only [cat, List.ofFn_fin_append, List.ofFn_get]
    rw [hSl]
    simp only [List.append_assoc]
  rw [headline_lawAvg_congr e]
  exact h'

end StrongKDesign

end

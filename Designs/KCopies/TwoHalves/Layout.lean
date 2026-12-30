import Designs.KCopies.Averages.OverlapError
import Designs.KCopies.TwoHalves.Lift
import Designs.Model.TwoCopies
import Designs.Model.MiddleStatement
import Mathlib.Basic.Real.Basic
import Designs.Constants.Basic
import Designs.Graphs.TiledSweeps
import Designs.Operational.Strong
import Designs.Operational.TwoQuery

/-!
# Seed, middle, middle, seed

The part of the proof of `SweepSharpDesign` that does not depend on how the middle theorem is proved.

## Main results

* **`isCoherentDesign_of_middleOvl`**: a middle theorem for `N` sweeps with seed accuracy `δ`, which bounds the overlap error of
  up to `2k` parallel queries, a 2-design bound for the sweeps and the two-block lift give a coherent `k`-design after
  `2 ⌈R₂ ε'⌉ + 2 N` sweeps, `ε' ≤ δ`. The target of the two middle parts is `headlineEta ε k = ε / (24 (2k+1)²)`;
* `rowA_headlineEta_le`: the count `rowA` at order `2k` and target `headlineEta ε k / 4` is at most `18 rowA k n ε`;
* **`isCoherentDesign_of_middleWinAt`**: the same from a middle theorem in total variation distance for up to `k` parallel
  queries, with the target `headlineTheta ε k = ε² / (8 (2k+1)²)`;
* `headline_log`: `log (2nk/θ) ≤ 5 log (2nk/ε)` at `θ = headlineTheta ε k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsCoherentDesign circuitLaw)

variable {n q k : ℕ}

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

/-! ## Middle parts with small overlap error -/

/-- The overlap error that the two halves may have for up to `2k` parallel queries. -/
def headlineEta (ε : ℝ) (k : ℕ) : ℝ := ε / (24 * (2 * (k : ℝ) + 1) ^ 2)

theorem headlineEta_pos {ε : ℝ} (hε : 0 < ε) : 0 < headlineEta ε k := by
  unfold headlineEta
  positivity

theorem headlineEta_le_half {ε : ℝ} (hε1 : ε ≤ 1) : headlineEta ε k ≤ 1 / 2 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
  unfold headlineEta
  rw [div_le_iff₀ (by positivity)]
  linarith only [hε1, h2]

/-- The error of the two-block lift at overlap error `headlineEta ε k` is `ε`. -/
theorem headlineEta_error {ε : ℝ} (hε : 0 < ε) :
    3 * ((2 * (k : ℝ) + 1) * (√(2 * headlineEta ε k) + √(2 * headlineEta ε k))) ^ 2 = ε := by
  have hη := headlineEta_pos (k := k) hε
  have h : √(2 * headlineEta ε k) ^ 2 = 2 * headlineEta ε k := Real.sq_sqrt (by linarith only [hη])
  have h' : headlineEta ε k * (24 * (2 * (k : ℝ) + 1) ^ 2) = ε := by
    have h0 : 24 * (2 * (k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    unfold headlineEta
    exact div_mul_cancel₀ ε h0
  linear_combination 12 * (2 * (k : ℝ) + 1) ^ 2 * h + h'

/-- `log (4nk/(η/4)) ≤ 6 log (2nk/ε)` at `η = headlineEta ε k`. -/
theorem headlineEta_log {ε : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (2 * n * (2 * k) / (headlineEta ε k / 4)) ≤ 6 * Real.log (2 * n * k / ε) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hη := headlineEta_pos (k := k) hε
  have h : 2 * (n : ℝ) * (2 * k) / (headlineEta ε k / 4) ≤ (2 * n * k / ε) ^ 6 := by
    have h25 : (2 * (k : ℝ) + 1) ^ 2 ≤ (5 / 2 * k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hk2]) 2
    have hA : 2 * (n : ℝ) * (2 * k) / (headlineEta ε k / 4) = 384 * n * k * (2 * k + 1) ^ 2 / ε := by
      unfold headlineEta
      rw [div_div, div_div_eq_mul_div]
      ring
    have hB : 384 * (n : ℝ) * k * (2 * k + 1) ^ 2 ≤ (2 * n * k) ^ 6 := by
      have h1 : 384 * (n : ℝ) * k * (2 * k + 1) ^ 2 ≤ 2400 * (n * k ^ 3) := by
        have := mul_le_mul_of_nonneg_left h25 (by positivity : (0 : ℝ) ≤ 384 * n * k)
        linear_combination this
      have h2 : (2400 : ℝ) ≤ 64 * n ^ 5 * k ^ 3 := by
        have hn5 : (32 : ℝ) ≤ n ^ 5 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn2 5
          linarith only [this]
        have hk3 : (8 : ℝ) ≤ k ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hk2 3
          linarith only [this]
        have := mul_le_mul hn5 hk3 (by norm_num) (by positivity)
        linarith only [this]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ n * k ^ 3)
      calc 384 * (n : ℝ) * k * (2 * k + 1) ^ 2 ≤ 2400 * (n * k ^ 3) := h1
        _ ≤ 64 * (n : ℝ) ^ 5 * (k : ℝ) ^ 3 * ((n : ℝ) * (k : ℝ) ^ 3) := h3
        _ = (2 * (n : ℝ) * k) ^ 6 := by ring
    rw [hA, div_pow]
    exact div_le_div₀ (by positivity) hB (by positivity) (pow_le_of_le_one hε.le hε1 (by norm_num))
  have := Real.log_le_log (by positivity) h
  rwa [Real.log_pow] at this

/-- The count of sweeps at order `2k` and target `headlineEta ε k / 4`, in terms of that at order `k` and target `ε`. -/
theorem rowA_headlineEta_le {ε : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    rowA (2 * k) n (headlineEta ε k / 4) ≤ 18 * rowA k n ε := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by linarith only [hk2]
  have hη := headlineEta_pos (k := k) hε
  have hlog := headlineEta_log hk hn hε hε1
  have hl2k := (headline_logs hk hn hε hε1).1
  have h4k : Real.log (2 * (2 * (k : ℝ))) ≤ 3 / 2 * Real.log (2 * k) := by
    have h4 : Real.log (2 ^ 2) ≤ Real.log (2 * k) := Real.log_le_log (by norm_num) (by linarith only [hk2])
    rw [Real.log_pow] at h4
    push_cast at h4
    have h2k : 2 * (k : ℝ) ≠ 0 := by positivity
    rw [Real.log_mul two_ne_zero h2k]
    linarith only [h4]
  have hlog0 : 0 ≤ Real.log (2 * n * (2 * k) / (headlineEta ε k / 4)) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ (by positivity), one_mul]
    have h5 := mul_le_mul hn2 hk2 (by norm_num) (by linarith only [hn2])
    linarith only [h5, headlineEta_le_half (k := k) hε1]
  have h := mul_le_mul h4k hlog hlog0 (by linarith only [hl2k])
  have h6 := mul_le_mul_of_nonneg_left h (by linarith only [hk0] : (0 : ℝ) ≤ 2 * k)
  unfold rowA
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linear_combination h6

/-- A block of at least one non-empty sweep has a gate. -/
theorem one_le_length_of_tiled {Pw : List (Edge n) → Prop} (hne : ∀ B, Pw B → B ≠ []) {N : ℕ} (hN : 1 ≤ N)
    {B : List (Edge n)} (h : Tiled N Pw B) : 1 ≤ B.length := by
  obtain ⟨L, hl, hL, rfl⟩ := tiled_iff.1 h
  cases L with
  | nil =>
    rw [List.length_nil] at hl
    omega
  | cons b L =>
    have hb := List.length_pos_iff.2 (hne b (hL b (by simp)))
    rw [List.flatten_cons, List.length_append]
    omega

/-- **Seed, middle, middle, seed, with overlap errors.** `hmid` is used twice: forward on the first half and for the inverse
law on the second one. It bounds the overlap error for up to `2k` parallel queries, and the lift is of second order in the
square root of this error, so `ε` enters linearly. -/
theorem isCoherentDesign_of_middleOvl {Pw : List (Edge n) → Prop} {R₂ : ℝ → ℝ} {N R M : ℕ} {δ ε ε' : ℝ}
    {S : Fin M → Edge n} (hK : K2Tiled n q Pw R₂) (hne : ∀ B, Pw B → B ≠ []) (hN : 1 ≤ N)
    (hmid : ∀ (a b : ℕ) (W : Fin a → Edge n) (T : Fin b → Edge n), MErrLe (q := q) W δ →
      HasWindows T 1 (Tiled N Pw) → AOvlLe (lawAvg (q := q) (cat W T)) (2 * k) (headlineEta ε k) ∧
        AOvlLe (lawInvAvg (q := q) (cat T W)) (2 * k) (headlineEta ε k))
    (hε : 0 < ε) (h0 : 0 < ε') (h1 : ε' ≤ 1) (hδ : ε' ≤ δ) (hS : HasWindows S 1 (Tiled R Pw))
    (hR : 2 * ⌈R₂ ε'⌉₊ + 2 * N ≤ R) : IsCoherentDesign (circuitLaw q S) k ε := by
  set s := ⌈R₂ ε'⌉₊ with hs
  obtain ⟨x, l, y, hl, hSl⟩ := hasWindowsL_one_tiled.1 ((hasWindows_iff S 1 _).1 hS)
  rw [show R = s + (N + (N + (s + (R - (2 * s + 2 * N))))) by omega] at hl
  obtain ⟨l₁, m₁, rfl, h₁, hm₁⟩ := tiled_split hl
  obtain ⟨l₂, m₂, rfl, h₂, hm₂⟩ := tiled_split hm₁
  obtain ⟨l₃, m₃, rfl, h₃, hm₃⟩ := tiled_split hm₂
  obtain ⟨l₄, z, rfl, h₄, -⟩ := tiled_split hm₃
  have hseed : ∀ w : List (Edge n), Tiled s Pw w → MErrLe (q := q) w.get δ := fun w hw =>
    mErrLe_mono (mErrLe_of_sErrLe_two ((ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe w.get 2 ε').1
      (hK ε' h0 h1 s _ w.get (by rwa [List.ofFn_get]) (Nat.le_ceil _)))) hδ
  have hwin : ∀ t : List (Edge n), Tiled N Pw t → HasWindows t.get 1 (Tiled N Pw) := fun t ht =>
    (hasWindows_get_iff _ _ _).2 (hasWindowsL_one_tiled.2 ⟨[], t, [], ht, by simp⟩)
  have hA := (hmid _ _ l₁.get l₂.get (hseed _ h₁) (hwin _ h₂)).1
  have hB := (hmid _ _ l₄.get l₃.get (hseed _ h₄) (hwin _ h₃)).2
  have hpos : 1 ≤ x.length + (l₁.length + l₂.length) := by
    have := one_le_length_of_tiled hne hN h₂
    omega
  have h := isCoherentDesign_cat_of_aOvlLe hpos (cat x.get (cat l₁.get l₂.get))
    (cat (cat l₃.get l₄.get) (z ++ y).get) (aOvlLe_cat_left x.get _ hA) (aOvlLe_inv_cat_right _ (z ++ y).get hB)
  rw [headlineEta_error hε] at h
  have e : List.ofFn S =
      List.ofFn (cat (cat x.get (cat l₁.get l₂.get)) (cat (cat l₃.get l₄.get) (z ++ y).get)) := by
    simp only [cat, List.ofFn_fin_append, List.ofFn_get]
    rw [hSl]
    simp only [List.append_assoc]
  rw [circuitLaw_congr e]
  exact h

/-! ## Middle parts with small total variation distance -/

/-- **Seed, middle, middle, seed.** `hmid` is used twice: forward on the first half and for the inverse law on the
second one. The gates before and after the four parts are added to the halves, which does not increase their parallel
errors. -/
theorem isCoherentDesign_of_middleWinAt (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : 2 ≤ k)
    {Pw : List (Edge n) → Prop} {R₂ : ℝ → ℝ} {N R M : ℕ} {η ε ε' : ℝ}
    {S : Fin M → Edge n} (hK : K2Tiled n q Pw R₂) (hmid : MiddleWinAt n q k (Tiled N Pw) (headlineTheta ε k) 1 η)
    (hε : 0 < ε) (h0 : 0 < ε') (h1 : ε' ≤ 1) (hη : ε' ≤ η) (hS : HasWindows S 1 (Tiled R Pw))
    (hR : 2 * ⌈R₂ ε'⌉₊ + 2 * N ≤ R) : IsCoherentDesign (circuitLaw q S) k ε := by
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
  have h := isCoherentDesign_cat_of_aFwdLe hq hn hk (cat x.get (cat l₁.get l₂.get))
    (cat (cat l₃.get l₄.get) (z ++ y).get) (aFwdLe_cat_left x.get _ hA) (aFwdLe_inv_cat_right _ (z ++ y).get hB)
  rw [headline_error hε] at h
  have e : List.ofFn S =
      List.ofFn (cat (cat x.get (cat l₁.get l₂.get)) (cat (cat l₃.get l₄.get) (z ++ y).get)) := by
    simp only [cat, List.ofFn_fin_append, List.ofFn_get]
    rw [hSl]
    simp only [List.append_assoc]
  rw [circuitLaw_congr e]
  exact h

end StrongKDesign

end

import Mathlib

/-!
# The one-layer inequality for the potential `1 + (S/N)²`

`meanPot R N M₂ M₄ M₆` is the mean of the potential after one random matching layer on the event that a difference of
type P stays of type P, for `N` sites besides the two sites of the difference, `R = η²`, and means `M₂`, `M₄`, `M₆` of the
products of two, four and six labels. With `S² = Y`, `R = 2u - u²` and the values of these means, `meanPot_le` says that a
layer reduces the potential by the factor `1/2 + 2u/3 - u²/6` for `N ≥ 8` and `u ≤ 2/5`.

Multiplied by the denominators the inequality is that a cubic in `Y` is nonnegative on `[0, N²]`. Its four Bernstein
coefficients are polynomials in `N` and `u`, with positive coefficients in `N - 8`, `5u/2`, `1 - 5u/2`.
-/

noncomputable section

namespace StrongDesign

/-- The mean of the potential after a layer; see the header. -/
def meanPot (R N M₂ M₄ M₆ : ℝ) : ℝ :=
  let l := (N - 2) / 2
  let X := l * (1 + M₂)
  let vX := l * (M₂ + M₄)
  let X2 := 2 * l * (1 + M₂) + l * (l - 1) * (1 + 2 * M₂ + M₄)
  let vX2 := 2 * l * (M₂ + M₄) + l * (l - 1) * (M₂ + 2 * M₄ + M₆)
  (1 + R * M₂ + (R * X2 + 2 * (1 - R) * X + R * (R * vX2 + 2 * (1 - R) * vX)) / N ^ 2 +
    (2 + 2 * R) * (1 + M₂) / N ^ 2 + 4 * R * (X + vX) / N ^ 2) / 2

/-- A cubic with nonnegative Bernstein coefficients on `[0, Z]` is nonnegative there. -/
theorem cubic_nonneg {c₀ c₁ c₂ c₃ Y Z : ℝ} (hZ : 0 < Z) (h0 : 0 ≤ Y) (h1 : Y ≤ Z) (b0 : 0 ≤ c₀)
    (b1 : 0 ≤ 3 * c₀ + c₁ * Z) (b2 : 0 ≤ 3 * c₀ + 2 * c₁ * Z + c₂ * Z ^ 2)
    (b3 : 0 ≤ c₀ + c₁ * Z + c₂ * Z ^ 2 + c₃ * Z ^ 3) : 0 ≤ c₀ + c₁ * Y + c₂ * Y ^ 2 + c₃ * Y ^ 3 := by
  have h2 : 0 ≤ Z - Y := by linarith
  have key : Z ^ 3 * (c₀ + c₁ * Y + c₂ * Y ^ 2 + c₃ * Y ^ 3) =
      c₀ * (Z - Y) ^ 3 + (3 * c₀ + c₁ * Z) * (Y * (Z - Y) ^ 2) +
        (3 * c₀ + 2 * c₁ * Z + c₂ * Z ^ 2) * (Y ^ 2 * (Z - Y)) +
        (c₀ + c₁ * Z + c₂ * Z ^ 2 + c₃ * Z ^ 3) * Y ^ 3 := by ring
  refine nonneg_of_mul_nonneg_right (a := Z ^ 3) ?_ (by positivity)
  rw [key]
  positivity

/-- The coefficient of `Y ^ 0`. -/
def potC0 (N u : ℝ) : ℝ :=
  -N ^ 6 * u ^ 2 + 10 * N ^ 6 * u + 3 * N ^ 5 * u ^ 4 - 12 * N ^ 5 * u ^ 3 + 5 * N ^ 5 * u ^ 2 - 50 * N ^ 5 * u
  - 60 * N ^ 4 * u ^ 4 + 240 * N ^ 4 * u ^ 3 - 152 * N ^ 4 * u ^ 2 - 64 * N ^ 4 * u + 12 * N ^ 4 + 456 * N ^ 3 *
  u ^ 4 - 1824 * N ^ 3 * u ^ 3 + 1864 * N ^ 3 * u ^ 2 - 16 * N ^ 3 * u - 96 * N ^ 3 - 1416 * N ^ 2 * u ^ 4 +
  5664 * N ^ 2 * u ^ 3 - 6852 * N ^ 2 * u ^ 2 + 2256 * N ^ 2 * u + 180 * N ^ 2 + 1440 * N * u ^ 4 - 5760 * N * u
  ^ 3 + 7200 * N * u ^ 2 - 2880 * N * u

/-- The coefficient of `Y ^ 1`. -/
def potC1 (N u : ℝ) : ℝ :=
  -3 * N ^ 4 * u ^ 4 + 12 * N ^ 4 * u ^ 3 + 2 * N ^ 4 * u ^ 2 - 20 * N ^ 4 * u + 12 * N ^ 4 + 78 * N ^ 3 * u ^ 4
  - 312 * N ^ 3 * u ^ 3 + 206 * N ^ 3 * u ^ 2 + 148 * N ^ 3 * u - 108 * N ^ 3 - 720 * N ^ 2 * u ^ 4 + 2880 * N ^
  2 * u ^ 3 - 2936 * N ^ 2 * u ^ 2 + 224 * N ^ 2 * u + 264 * N ^ 2 + 2244 * N * u ^ 4 - 8976 * N * u ^ 3 + 10480
  * N * u ^ 2 - 2944 * N * u - 84 * N - 1872 * u ^ 4 + 7488 * u ^ 3 - 9108 * u ^ 2 + 3120 * u - 180

/-- The coefficient of `Y ^ 2`. -/
def potC2 (N u : ℝ) : ℝ :=
  -6 * N ^ 2 * u ^ 4 + 24 * N ^ 2 * u ^ 3 - 21 * N ^ 2 * u ^ 2 - 6 * N ^ 2 * u + 99 * N * u ^ 4 - 396 * N * u ^
  3 + 405 * N * u ^ 2 - 18 * N * u - 240 * u ^ 4 + 960 * u ^ 3 - 1080 * u ^ 2 + 240 * u

/-- The coefficient of `Y ^ 3`. -/
def potC3 (u : ℝ) : ℝ :=
  -3 * u ^ 4 + 12 * u ^ 3 - 12 * u ^ 2

theorem potB0_nonneg {N u : ℝ} (hN : 8 ≤ N) (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) :
    0 ≤ potC0 N u := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℝ, 0 ≤ m ∧ N = 8 + m := ⟨N - 8, by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ u = 2 / 5 * t := ⟨5 / 2 * u, by linarith, by ring⟩
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℝ, 0 ≤ w ∧ w = 1 - t := ⟨1 - t, by linarith, rfl⟩
  have key : potC0 (8 + m) (2 / 5 * t) =
      (8 + m) * ((96 * m ^ 5 / 25 + 83568 * m ^ 4 / 625 + 1123116 * m ^ 3 / 625 + 7209408 * m ^ 2 / 625 + 21902724 * m
          / 625 + 24996384 / 625) * t ^ 4 +
        (292 * m ^ 5 / 25 + 51004 * m ^ 4 / 125 + 689968 * m ^ 3 / 125 + 4458464 * m ^ 2 / 125 + 13616592 * m
          / 125 + 15593472 / 125) * t ^ 3 * w ^ 1 +
        (296 * m ^ 5 / 25 + 2072 * m ^ 4 / 5 + 141352 * m ^ 3 / 25 + 922304 * m ^ 2 / 25 + 2839752 * m / 25 +
          3269952 / 25) * t ^ 2 * w ^ 2 +
        (4 * m ^ 5 + 140 * m ^ 4 + 9712 * m ^ 3 / 5 + 64736 * m ^ 2 / 5 + 203184 * m / 5 + 237312 / 5) * t ^ 1
          * w ^ 3 +
        (12 * m ^ 3 + 192 * m ^ 2 + 948 * m + 1440) * w ^ 4) := by
    rw [hw']
    simp only [potC0]
    ring
  rw [key]
  positivity

theorem potB1_nonneg {N u : ℝ} (hN : 8 ≤ N) (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) :
    0 ≤ 3 * potC0 N u + potC1 N u * N ^ 2 := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℝ, 0 ≤ m ∧ N = 8 + m := ⟨N - 8, by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ u = 2 / 5 * t := ⟨5 / 2 * u, by linarith, by ring⟩
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℝ, 0 ≤ w ∧ w = 1 - t := ⟨1 - t, by linarith, rfl⟩
  have key : 3 * potC0 (8 + m) (2 / 5 * t) + potC1 (8 + m) (2 / 5 * t) * (8 + m) ^ 2 =
      (8 + m) * ((10332 * m ^ 5 / 625 + 354852 * m ^ 4 / 625 + 4728684 * m ^ 3 / 625 + 6046332 * m ^ 2 / 125 + 91548648
          * m / 625 + 103112256 / 625) * t ^ 4 +
        (7556 * m ^ 5 / 125 + 253996 * m ^ 4 / 125 + 3339952 * m ^ 3 / 125 + 848144 * m ^ 2 / 5 + 64096224 * m
          / 125 + 72451968 / 125) * t ^ 3 * w ^ 1 +
        (2096 * m ^ 5 / 25 + 68464 * m ^ 4 / 25 + 35272 * m ^ 3 + 5523272 * m ^ 2 / 25 + 16586928 * m / 25 +
          750720) * t ^ 2 * w ^ 2 +
        (52 * m ^ 5 + 8236 * m ^ 4 / 5 + 103216 * m ^ 3 / 5 + 632336 * m ^ 2 / 5 + 1869408 * m / 5 + 2100096 /
          5) * t ^ 1 * w ^ 3 +
        (12 * m ^ 5 + 372 * m ^ 4 + 4524 * m ^ 3 + 26796 * m ^ 2 + 76584 * m + 83520) * w ^ 4) := by
    rw [hw']
    simp only [potC0, potC1]
    ring
  rw [key]
  positivity

theorem potB2_nonneg {N u : ℝ} (hN : 8 ≤ N) (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) :
    0 ≤ 3 * potC0 N u + 2 * potC1 N u * N ^ 2 + potC2 N u * (N ^ 2) ^ 2 := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℝ, 0 ≤ m ∧ N = 8 + m := ⟨N - 8, by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ u = 2 / 5 * t := ⟨5 / 2 * u, by linarith, by ring⟩
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℝ, 0 ≤ w ∧ w = 1 - t := ⟨1 - t, by linarith, rfl⟩
  have key : 3 * potC0 (8 + m) (2 / 5 * t) + 2 * potC1 (8 + m) (2 / 5 * t) * (8 + m) ^ 2
        + potC2 (8 + m) (2 / 5 * t) * ((8 + m) ^ 2) ^ 2 =
      (8 + m) * ((10728 * m ^ 5 / 625 + 371304 * m ^ 4 / 625 + 5019348 * m ^ 3 / 625 + 32853912 * m ^ 2 / 625 +
          103307076 * m / 625 + 123764256 / 625) * t ^ 4 +
        (9184 * m ^ 5 / 125 + 303392 * m ^ 4 / 125 + 3950384 * m ^ 3 / 125 + 25085056 * m ^ 2 / 125 + 76891728
          * m / 125 + 89964288 / 125) * t ^ 3 * w ^ 1 +
        (608 * m ^ 5 / 5 + 96368 * m ^ 4 / 25 + 1208024 * m ^ 3 / 25 + 7411792 * m ^ 2 / 25 + 4402536 * m / 5
          + 24973632 / 25) * t ^ 2 * w ^ 2 +
        (448 * m ^ 5 / 5 + 13856 * m ^ 4 / 5 + 168944 * m ^ 3 / 5 + 201344 * m ^ 2 + 2901936 * m / 5 + 3193344
          / 5) * t ^ 1 * w ^ 3 +
        (24 * m ^ 5 + 744 * m ^ 4 + 9012 * m ^ 3 + 53016 * m ^ 2 + 150324 * m + 162720) * w ^ 4) := by
    rw [hw']
    simp only [potC0, potC1, potC2]
    ring
  rw [key]
  positivity

theorem potB3_nonneg {N u : ℝ} (hN : 8 ≤ N) (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) :
    0 ≤ potC0 N u + potC1 N u * N ^ 2 + potC2 N u * (N ^ 2) ^ 2 + potC3 u * (N ^ 2) ^ 3 := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℝ, 0 ≤ m ∧ N = 8 + m := ⟨N - 8, by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ u = 2 / 5 * t := ⟨5 / 2 * u, by linarith, by ring⟩
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℝ, 0 ≤ w ∧ w = 1 - t := ⟨1 - t, by linarith, rfl⟩
  have key : potC0 (8 + m) (2 / 5 * t) + potC1 (8 + m) (2 / 5 * t) * (8 + m) ^ 2
        + potC2 (8 + m) (2 / 5 * t) * ((8 + m) ^ 2) ^ 2
        + potC3 (2 / 5 * t) * ((8 + m) ^ 2) ^ 3 =
      (8 + m) * ((2028 * m ^ 5 / 625 + 2772 * m ^ 4 / 25 + 184452 * m ^ 3 / 125 + 47196 * m ^ 2 / 5 + 17932512 * m /
          625 + 4096512 / 125) * t ^ 4 +
        (2704 * m ^ 5 / 125 + 17008 * m ^ 4 / 25 + 210928 * m ^ 3 / 25 + 1274768 * m ^ 2 / 25 + 18547776 * m /
          125 + 4104576 / 25) * t ^ 3 * w ^ 1 +
        (1192 * m ^ 5 / 25 + 36344 * m ^ 4 / 25 + 436856 * m ^ 3 / 25 + 2565064 * m ^ 2 / 25 + 7282464 * m /
          25 + 1580544 / 5) * t ^ 2 * w ^ 2 +
        (208 * m ^ 5 / 5 + 1264 * m ^ 4 + 15088 * m ^ 3 + 87824 * m ^ 2 + 1235712 * m / 5 + 266112) * t ^ 1 *
          w ^ 3 +
        (12 * m ^ 5 + 372 * m ^ 4 + 4500 * m ^ 3 + 26412 * m ^ 2 + 74688 * m + 80640) * w ^ 4) := by
    rw [hw']
    simp only [potC0, potC1, potC2, potC3]
    ring
  rw [key]
  positivity

/-- The means of the products of two, four and six labels, for `N` labels with `S² = Y`. -/
def labM2 (N Y : ℝ) : ℝ := (Y - N) / (N * (N - 1))
def labM4 (N Y : ℝ) : ℝ :=
  (3 * N ^ 2 - 6 * N * Y - 6 * N + Y ^ 2 + 8 * Y) / (N * (N - 1) * (N - 2) * (N - 3))
def labM6 (N Y : ℝ) : ℝ :=
  -(15 * N ^ 3 - 45 * N ^ 2 * Y - 90 * N ^ 2 + 15 * N * Y ^ 2 + 210 * N * Y + 120 * N - Y ^ 3 - 40 * Y ^ 2 - 184 * Y) /
    (N * (N - 1) * (N - 2) * (N - 3) * (N - 4) * (N - 5))

theorem meanPot_eq {N u Y : ℝ} (hN : 8 ≤ N) :
    (1 / 2 + 2 * u / 3 - u ^ 2 / 6) * (1 + Y / N ^ 2) -
        N / (N + 1) * meanPot (2 * u - u ^ 2) N (labM2 N Y) (labM4 N Y) (labM6 N Y) =
      (potC0 N u + potC1 N u * Y + potC2 N u * Y ^ 2 + potC3 u * Y ^ 3) /
        (24 * N ^ 2 * (N - 5) * (N - 3) * (N - 1) * (N + 1)) := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N - 1 ≠ 0 := by intro h; linarith
  have h2 : N - 2 ≠ 0 := by intro h; linarith
  have h3 : N - 3 ≠ 0 := by intro h; linarith
  have h4 : N - 4 ≠ 0 := by intro h; linarith
  have h5 : N - 5 ≠ 0 := by intro h; linarith
  have h6 : N + 1 ≠ 0 := by intro h; linarith
  simp only [meanPot, labM2, labM4, labM6, potC0, potC1, potC2, potC3]
  field_simp
  ring

/-- **One layer reduces the potential by the factor `1/2 + 2u/3 - u²/6`.** -/
theorem meanPot_le {N u Y : ℝ} (hN : 8 ≤ N) (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) (hY0 : 0 ≤ Y) (hY1 : Y ≤ N ^ 2) :
    N / (N + 1) * meanPot (2 * u - u ^ 2) N (labM2 N Y) (labM4 N Y) (labM6 N Y) ≤
      (1 / 2 + 2 * u / 3 - u ^ 2 / 6) * (1 + Y / N ^ 2) := by
  rw [← sub_nonneg, meanPot_eq hN]
  have h2 := cubic_nonneg (by positivity) hY0 hY1 (potB0_nonneg hN h0 h1) (potB1_nonneg hN h0 h1)
    (potB2_nonneg hN h0 h1) (potB3_nonneg hN h0 h1)
  have h3 : 0 < N - 5 := by linarith
  have h4 : 0 < N - 3 := by linarith
  have h5 : 0 < N - 1 := by linarith
  positivity

/-- A difference of type P becomes one of type S with probability at most `1/2` in a layer. -/
theorem flipProb_le {N u Y : ℝ} (hN : 8 ≤ N) (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) (hY0 : 0 ≤ Y) :
    N / (N + 1) * (1 - (2 * u - u ^ 2) * labM2 N Y) ≤ 1 := by
  have h2 : -(1 / (N - 1)) ≤ labM2 N Y := by
    have h3 : 0 < N - 1 := by linarith
    have h4 : 0 < N := by linarith
    have : labM2 N Y = -(1 / (N - 1)) + Y / (N * (N - 1)) := by
      unfold labM2
      field_simp
      ring
    rw [this]
    have : 0 ≤ Y / (N * (N - 1)) := by positivity
    linarith
  have h3 : 1 / (N - 1) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h5 : 1 / (N - 1) * N = 1 + 1 / (N - 1) := by
    have : N - 1 ≠ 0 := by intro h; linarith
    field_simp
    ring
  have hR0 : 0 ≤ 2 * u - u ^ 2 := by nlinarith
  have hR1 : 2 * u - u ^ 2 ≤ 16 / 25 := by nlinarith
  have h6 : 0 ≤ 1 / (N - 1) := one_div_nonneg.2 (by linarith)
  rw [div_mul_eq_mul_div, div_le_one (by linarith)]
  have h7 : N * (1 - (2 * u - u ^ 2) * labM2 N Y) ≤ N * (1 + (2 * u - u ^ 2) * (1 / (N - 1))) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have h8 : N * (1 + (2 * u - u ^ 2) * (1 / (N - 1))) = N + (2 * u - u ^ 2) * (1 + 1 / (N - 1)) := by
    rw [← h5]
    ring
  nlinarith

end StrongDesign

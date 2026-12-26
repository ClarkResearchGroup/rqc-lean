import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.ConstantBounds
import Results.Constants
import Results.Strong.Additive.HigherMoments.RandomEdges.AnyGraph

/-!
# The gate count in closed form

Twice the number `pkCount` of gates after the seed is at most `10¹² (1 + log q)³ (E/c) k log(2k) log(2nk/θ)` when the
parallel error to reach is `β = θ²/(2 (4k + 2)²)`, the accuracy of one half of the circuit in the cascade lift.

## Derivation

Notation: `ℓ = 1 + log q`, `λ = log (2k) ≥ 1.38`, `X = log (2nk/θ) ≥ log 32 ≥ 3.46`, `t = β²/16`,
`Es = E/rcSigma c ≤ 2 E/c`, `C₀ = randomEdgePolyC q = 10¹² ℓ³`. The constants `M`, `a`, `C₇`, `B` are bounded in
`ConstantBounds.lean`.

* `4 k + 2 ≤ 5 k`, so `1/β ≤ 50 k²/θ²` and `log (1/β) ≤ 3 X`; `log (k/β²) ≤ 8 X`;
  `D₀ = max 4 (64 k²/β²) ≤ 160000 k⁶/θ⁴`, so `log D₀ ≤ 9.5 X`.
* `2 Z/t = 128 n⁴ (2 a k log q + 14 C₇ B)/β²`, so `log (2 Z/t) ≤ 38 ℓ X` (the numerical factor is dominated by
  `log (14 · 504000 · 2⁹⁹) ≤ 84.5`, and `ℓ X ≥ 5.8`).
* `Y = 18432 a C₇ B n⁴/β²`, so `log Y ≤ 45 ℓ X`.
* `L = 2 max ⌈log Y/log q⌉ (5 M + 1)`: `L ≤ 6300 ℓ² X` and `L log q ≤ 4300 ℓ² X` (from `M ≤ 400 ℓ λ` and `λ ≤ X`).
* decay: `16 a Es log (2 Z/t) ≤ 16 · 4·10⁷ · 38 ℓ³ k λ Es X ≤ 2.44·10¹⁰ ℓ³ k λ Es X`.
* growth: `(25 k/9) Es (log D₀ + 2 L log q) ≤ 2.4·10⁴ ℓ² k Es X`.
* contraction: `(2/Δ²) Es log (k/β²) ≤ 50 · 8 Es X = 400 Es X`.
* The three sums rounded up, times two, with `Es ≤ 2 E/c` and `E/c ≥ 1`: at most `10¹¹ ℓ³ (E/c) k λ X ≤ C₀ (E/c) k λ X`.
* small systems, `n < L`: `mlSmallC ≤ 400 k ℓ` and `n + log (1/β) ≤ 6303 ℓ² X`, together at most `2.6·10⁶ ℓ³ k (E/c) X`.

Matched form: with `W = E/c`, `x = log (1/θ) ≥ 1.38`, the seed is repeated `R = maReps θ (θ⁴/(160000 k⁶))` times,
`R = ⌈8 + (2 log 160000 + 12 log k)/x⌉ ≤ 27 + 9 log k`, so `2 R ≤ 54 + 18 log k ≤ C₀ k λ²/2`. In
`C₀ W k λ (λ + log n + x)` the lower bound `W x ≤ 24 T₂` gives `C₀ W k λ x ≤ 24 C₀ k λ T₂ ≤ 18 C₀ k λ² T₂`, and
`λ + log n ≤ 2 λ log n` for `n ≥ 3`, `k ≥ 2`. The total is at most `25 C₀ k λ² (T₂ + W log n)`.

## Main results

* **`two_mul_pkCount_le`**: the count after the seed, for two halves;
* `seed_accuracy_le`: `θ⁴/(160000 k⁶) ≤ β²/(64 k²)`;
* `two_mul_maReps_le`, **`matched_count_le`**: the count when the seed consists of repetitions of a 2-design.
-/

noncomputable section

namespace StrongKDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-- **The gates after the seeds of the two halves**, at the accuracy `β = θ²/(2 (4k + 2)²)`. -/
theorem two_mul_pkCount_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 1 / 5 ≤ Δ) {E c : ℕ} (hc1 : 1 ≤ c)
    (hcE : c ≤ E) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    2 * (pkCount n q k E c Δ (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) : ℝ) ≤
      randomEdgePolyC q * ((E : ℝ) / c * rowA k n θ) := by
  sorry

/-- The accuracy of the 2-design in `RandomEdgeSharpDesign` suffices for a seed of the accuracy `β²/(64 k²)`. -/
theorem seed_accuracy_le (hθ : 0 < θ) (hk : 2 ≤ k) :
    θ ^ 4 / (160000 * (k : ℝ) ^ 6) ≤ (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) ^ 2 / (64 * (k : ℝ) ^ 2) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have e : (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) ^ 2 / (64 * (k : ℝ) ^ 2) =
      θ ^ 4 / (256 * (4 * (k : ℝ) + 2) ^ 4 * (k : ℝ) ^ 2) := by
    rw [div_pow, div_div, show (θ ^ 2) ^ 2 = θ ^ 4 by ring,
      show (2 * (4 * (k : ℝ) + 2) ^ 2) ^ 2 * (64 * (k : ℝ) ^ 2) =
        256 * (4 * (k : ℝ) + 2) ^ 4 * (k : ℝ) ^ 2 by ring]
  rw [e]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have h1 : (4 * (k : ℝ) + 2) ^ 4 ≤ (5 * (k : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 256 * (k : ℝ) ^ 2 by positivity)
  calc 256 * (4 * (k : ℝ) + 2) ^ 4 * (k : ℝ) ^ 2 = (4 * (k : ℝ) + 2) ^ 4 * (256 * (k : ℝ) ^ 2) := by ring
    _ ≤ (5 * (k : ℝ)) ^ 4 * (256 * (k : ℝ) ^ 2) := h2
    _ = 160000 * (k : ℝ) ^ 6 := by ring

/-- The number of repetitions of a 2-design of error `θ` that reach the accuracy of the seed. -/
theorem two_mul_maReps_le (hk : 2 ≤ k) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    2 * (maReps θ (θ ^ 4 / (160000 * (k : ℝ) ^ 6)) : ℝ) ≤ 54 + 18 * Real.log k := by
  sorry

/-- **The matched count**: repetitions of the 2-design and the gates after them, for `n ≥ 3`; `W` stands for `E/c`. -/
theorem matched_count_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 3 ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) {W T₂ : ℝ}
    (hW : 0 ≤ W) (hlow : 1 / 24 * W * Real.log (1 / θ) ≤ T₂) :
    2 * ((maReps θ (θ ^ 4 / (160000 * (k : ℝ) ^ 6)) : ℝ) * T₂) + randomEdgePolyC q * (W * rowA k n θ) ≤
      25 * randomEdgePolyC q * (k * Real.log (2 * k) ^ 2) * (T₂ + W * Real.log n) := by
  sorry

end StrongKDesign

end

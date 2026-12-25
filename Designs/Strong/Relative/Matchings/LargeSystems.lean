import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Designs.Strong.Relative.Matchings.RandomPair

/-!
# The norm of a random matching for many sites

The step `avgLe_step` from `m` to `m + 2` sites takes the bound `c = t + x` to `t + x (1 − ρ s)`, `s = 2 / (m + 2)`, if
`t ≤ c ≤ 1 − ρ` and `m` is so large that `E ‖F_e x‖² ≤ t s ‖x‖²` (`avgLe_step_of_ge`). By the row-sum bound this holds for
`t > 2 v` and large `m`. The product of the factors tends to zero like a power of the number of sites. So the bounds
that start from `avgLe_start`, once for an even and once for an odd number of sites, have a limit at most `t`.

## Main results

* **`exists_avgLe`**: for `t > 2 v` there is `n₀`, which depends only on `v`, `l₀` and `t`, such that `AvgLe P n t` for all
  `n ≥ n₀` and all `P` with the block bounds `BlockBounds P v l₀`.
-/

open Finset Filter

noncomputable section

namespace StrongKDesign

open Rqc

universe u w

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type w} [DecidableEq ι]
variable {P : Finset ι → V →ₗ[ℂ] V}

theorem AvgLe.mono (h : RegionProj P) {m : ℕ} {b c : ℝ} (hA : AvgLe P m b) (hbc : b ≤ c) : AvgLe P m c := by
  intro t x
  refine (hA t x).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.norm_le (univ.map t) x) 2)
    (sub_nonneg.2 hbc)
  linarith only [h1]

/-- The condition on `m` under which the step contracts towards `t`. -/
def LargeFor (v t : ℝ) (m : ℕ) : Prop :=
  4 * ((m : ℝ) + 2) * (v + 2 / 2 ^ (m - 1)) + 2 + ((m : ℝ) + 2) ^ 2 * (2 / 2 ^ (m - 2)) ≤ 2 * t * (m + 1)

theorem exists_largeFor {v t : ℝ} (ht : 2 * v < t) (ht1 : t ≤ 1) : ∃ M, ∀ m, M ≤ m → LargeFor v t m := by
  have h1 : ∀ᶠ m : ℕ in atTop, ((m : ℝ) ^ 2 / 2 ^ m) < 1 :=
    (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).eventually_lt_const one_pos
  have h2 : ∀ᶠ m : ℕ in atTop, 100 / (2 * t - 4 * v) ≤ (m : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨M + 2, fun m hm => ?_⟩
  obtain ⟨h3, h4⟩ := hM (m + 2) (by omega)
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hd : 0 < 2 * t - 4 * v := by linarith only [ht]
  rw [div_le_iff₀ hd] at h4
  unfold LargeFor
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  push_cast at h3 h4 ⊢
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  rw [show (2 : ℝ) ^ (m + 2 + 2) = 16 * 2 ^ m by ring, div_lt_one (by positivity)] at h3
  rw [show (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m by ring]
  -- the two exponentially small terms are at most `64` and `32`
  have h5 : 4 * ((m : ℝ) + 2 + 2) * (2 / (2 * 2 ^ m)) ≤ 64 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h6 : (m : ℝ) + 2 + 2 ≤ ((m : ℝ) + 2 + 2) ^ 2 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith only [this]
    linarith only [h6, h3]
  have h7 : ((m : ℝ) + 2 + 2) ^ 2 * (2 / 2 ^ m) ≤ 32 := by
    rw [mul_div_assoc', div_le_iff₀ h2m]
    linarith only [h3]
  linarith only [h4, h5, h7, ht1]

/-- **The step for large `m`**: from `t + x` to `t + x (1 − 2 ρ / (m + 2))`. -/
theorem avgLe_step_of_ge (h : RegionProj P) {v : ℝ} {l₀ : ℕ} (hB : BlockBounds P v l₀) (hv : 0 ≤ v) {t : ℝ} (ht0 : 0 ≤ t)
    {m : ℕ} (hm : l₀ + 2 ≤ m) (hL : LargeFor v t m) {x ρ : ℝ} (hx : 0 ≤ x) (hρ : 0 ≤ ρ) (hxρ : t + x ≤ 1 - ρ)
    (hA : AvgLe P m (t + x)) : AvgLe P (m + 2) (t + x * (1 - ρ * (2 / ((m : ℝ) + 2)))) := by
  have hm0 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 / ((m : ℝ) + 2) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  refine avgLe_step h hB hv hm (c := t + x) (μ := t * s) (add_nonneg ht0 hx) (by linarith only [hxρ, hρ]) (hL.trans ?_) ?_ hA
  · refine le_of_eq ?_
    rw [hs]
    field_simp
  · rw [← hs]
    have h1 : 0 ≤ ρ * ((t + x) * s) := mul_nonneg hρ (mul_nonneg (add_nonneg ht0 hx) hs0)
    have h2 : 0 ≤ s * x * (1 - (t + x) - ρ * (1 - (t + x) * s)) :=
      mul_nonneg (mul_nonneg hs0 hx) (by linarith only [h1, hxρ])
    linarith only [h2]

/-- The factors of the steps, against a power of the number of sites. -/
theorem factor_mul_rpow_le {θ y : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hy : 2 ≤ y) :
    (1 - 2 * θ * (2 / (y + 2))) * (y + 2) ^ θ ≤ y ^ θ := by
  have hy0 : 0 < y := by linarith only [hy]
  have h1 : (y + 2) ^ θ ≤ y ^ θ * (1 + θ * (2 / y)) := by
    have e : y + 2 = y * (1 + 2 / y) := by field_simp
    rw [e, Real.mul_rpow hy0.le (by positivity)]
    exact mul_le_mul_of_nonneg_left (rpow_one_add_le_one_add_mul_self (by
      have : (0 : ℝ) ≤ 2 / y := by positivity
      linarith only [this]) hθ hθ1) (Real.rpow_nonneg hy0.le _)
  have h2 : 0 ≤ (y + 2) ^ θ := Real.rpow_nonneg (by linarith only [hy0]) _
  have h3 : 0 ≤ y ^ θ := Real.rpow_nonneg hy0.le _
  rcases le_total (1 - 2 * θ * (2 / (y + 2))) 0 with h0 | h0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 h2).trans h3
  · refine (mul_le_mul_of_nonneg_left h1 h0).trans ?_
    have h4 : (1 - 2 * θ * (2 / (y + 2))) * (1 + θ * (2 / y)) ≤ 1 := by
      have h5 : 1 / y ≤ 2 / (y + 2) := by
        rw [div_le_div_iff₀ hy0 (by linarith only [hy0])]
        linarith only [hy]
      have h6 : 0 ≤ θ * (2 / (y + 2)) * (θ * (1 / y)) := by positivity
      have h7 := mul_le_mul_of_nonneg_left h5 hθ
      have e2 : (2 : ℝ) / y = 2 * (1 / y) := by ring
      rw [e2]
      linarith only [h6, h7]
    calc (1 - 2 * θ * (2 / (y + 2))) * (y ^ θ * (1 + θ * (2 / y))) =
        y ^ θ * ((1 - 2 * θ * (2 / (y + 2))) * (1 + θ * (2 / y))) := by ring
      _ ≤ y ^ θ * 1 := mul_le_mul_of_nonneg_left h4 h3
      _ = y ^ θ := mul_one _

/-- The bounds that start from a bound `t + x` for `m₀` sites, in steps of two sites. -/
theorem avgLe_iterate (h : RegionProj P) {v : ℝ} {l₀ : ℕ} (hB : BlockBounds P v l₀) (hv : 0 ≤ v) {t : ℝ} (ht0 : 0 ≤ t)
    {M : ℕ} (hM : ∀ m, M ≤ m → LargeFor v t m) {m₀ : ℕ} (hm₀ : M ≤ m₀) (hm₀' : l₀ + 2 ≤ m₀) {x θ : ℝ} (hx : 0 ≤ x)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hxθ : t + x ≤ 1 - 2 * θ) (hA : AvgLe P m₀ (t + x)) (j : ℕ) :
    AvgLe P (m₀ + 2 * j) (t + x * ((m₀ : ℝ) ^ θ / ((m₀ + 2 * j : ℕ) : ℝ) ^ θ)) := by
  have hm2 : (2 : ℝ) ≤ m₀ := by exact_mod_cast (by omega : 2 ≤ m₀)
  have hp : 0 < (m₀ : ℝ) ^ θ := Real.rpow_pos_of_pos (by linarith only [hm2]) _
  induction j with
  | zero => simpa [div_self hp.ne'] using hA
  | succ j ih =>
    have hy2 : (2 : ℝ) ≤ ((m₀ + 2 * j : ℕ) : ℝ) := hm2.trans (by exact_mod_cast Nat.le_add_right _ _)
    have hyp : 0 < ((m₀ + 2 * j : ℕ) : ℝ) ^ θ := Real.rpow_pos_of_pos (by linarith only [hy2]) _
    have hle : (m₀ : ℝ) ^ θ / ((m₀ + 2 * j : ℕ) : ℝ) ^ θ ≤ 1 := by
      rw [div_le_one hyp]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_right _ _) hθ
    have h1 := avgLe_step_of_ge h hB hv ht0 (m := m₀ + 2 * j) (by omega) (hM _ (by omega))
      (mul_nonneg hx (div_nonneg hp.le hyp.le)) (ρ := 2 * θ) (by linarith only [hθ])
      (by linarith only [hxθ, mul_le_mul_of_nonneg_left hle hx]) ih
    refine AvgLe.mono h h1 (add_le_add_right ?_ t)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hx
    have h2 := factor_mul_rpow_le hθ hθ1 hy2
    have e : ((m₀ + 2 * (j + 1) : ℕ) : ℝ) = ((m₀ + 2 * j : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [e]
    have hyp2 : 0 < (((m₀ + 2 * j : ℕ) : ℝ) + 2) ^ θ := Real.rpow_pos_of_pos (by linarith only [hy2]) _
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hyp hyp2, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hp.le

/-- **The norm of a random matching for many sites.** The number `n₀` depends only on `v`, `l₀` and `t`. -/
theorem exists_avgLe {v : ℝ} (hv : 0 ≤ v) (l₀ : ℕ) {t : ℝ} (ht : 2 * v < t) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type w} [DecidableEq ι]
      {P : Finset ι → V →ₗ[ℂ] V}, RegionProj P → BlockBounds P v l₀ → ∀ n, n₀ ≤ n → AvgLe P n t := by
  -- it is enough to consider `t < 1`
  rcases le_or_gt 1 t with ht1 | ht1
  · refine ⟨2, fun {V} _ _ {ι} _ {P} h hB n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    refine (avgLe_start h hB m).mono h (le_trans ?_ ht1)
    have hK : (0 : ℝ) < 2 ^ (m + 3) - 2 := by
      have : (2 : ℝ) ^ 2 ≤ 2 ^ (m + 3) := pow_le_pow_right₀ one_le_two (by omega)
      linarith only [this]
    exact sub_le_self _ (by positivity)
  obtain ⟨r, hr1, hr2⟩ := exists_between ht
  have hr0 : 0 ≤ r := by linarith only [hv, hr1]
  obtain ⟨M, hM⟩ := exists_largeFor hr1 (hr2.trans ht1).le
  -- the two starting points
  let L : ℕ → ℝ := fun m => 1 - 1 / ((2 ^ (m + 3) - 2) * ((m + 2) * (m + 1)))
  have hL : ∀ m, L m < 1 := fun m => by
    have hK : (0 : ℝ) < 2 ^ (m + 3) - 2 := by
      have : (2 : ℝ) ^ 2 ≤ 2 ^ (m + 3) := pow_le_pow_right₀ one_le_two (by omega)
      linarith only [this]
    exact sub_lt_self _ (by positivity)
  let m₀ := M + l₀
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = max r (max (L m₀) (L (m₀ + 1))) := ⟨_, rfl⟩
  have hΛ1 : Λ < 1 := by rw [hΛ]; exact max_lt (hr2.trans ht1) (max_lt (hL _) (hL _))
  have hrΛ : r ≤ Λ := hΛ ▸ le_max_left _ _
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (1 - Λ) / 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; linarith only [hΛ1]
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith only [hrΛ, hr0]
  have hxθ : r + (Λ - r) ≤ 1 - 2 * θ := by rw [hθ]; linarith only
  -- the powers tend to zero
  have hlim : ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → r + (Λ - r) * ((m : ℝ) ^ θ / (n : ℝ) ^ θ) ≤ t := fun m => by
    have h1 : Tendsto (fun n : ℕ => r + (Λ - r) * ((m : ℝ) ^ θ / (n : ℝ) ^ θ)) atTop (nhds (r + (Λ - r) * 0)) :=
      ((((tendsto_rpow_atTop hθ0).comp tendsto_natCast_atTop_atTop).const_div_atTop _).const_mul _).const_add _
    rw [mul_zero, add_zero] at h1
    exact eventually_atTop.1 (h1.eventually_le_const hr2)
  obtain ⟨N0, hN0⟩ := hlim (m₀ + 2)
  obtain ⟨N1, hN1⟩ := hlim (m₀ + 1 + 2)
  refine ⟨N0 + N1 + m₀ + 3, fun {V} _ _ {ι} _ {P} h hB n hn => ?_⟩
  have start : ∀ m, L m ≤ Λ → AvgLe P (m + 2) (r + (Λ - r)) := fun m hm =>
    AvgLe.mono h (avgLe_start h hB m) (by linarith only [show 1 - 1 / ((2 ^ (m + 3) - 2) * (((m : ℝ) + 2) * (m + 1))) ≤ Λ
      from hm])
  rcases Nat.even_or_odd' (n - (m₀ + 2)) with ⟨j, hj | hj⟩
  · have h1 := avgLe_iterate h hB hv hr0 hM (m₀ := m₀ + 2) (by omega) (by omega) (sub_nonneg.2 hrΛ) hθ0.le hθ1 hxθ
      (start m₀ (hΛ ▸ (le_max_left _ _).trans (le_max_right _ _))) j
    have e : m₀ + 2 + 2 * j = n := by omega
    rw [e] at h1
    exact h1.mono h (hN0 n (by omega))
  · have h1 := avgLe_iterate h hB hv hr0 hM (m₀ := m₀ + 1 + 2) (by omega) (by omega) (sub_nonneg.2 hrΛ) hθ0.le hθ1 hxθ
      (start (m₀ + 1) (hΛ ▸ (le_max_right _ _).trans (le_max_right _ _))) j
    have e : m₀ + 1 + 2 + 2 * j = n := by omega
    rw [e] at h1
    exact h1.mono h (hN1 n (by omega))

end StrongKDesign

end

import PathGap.Modes
import PathGap.Twirl

/-!
# Sharpness of the path gap constant

For `t ≥ 2` copies the constant `1 − 2 overlap(q) cos (π / n)` in the gap inequality of the path Hamiltonian cannot be
improved.

The test operator is `sineMode n q t = ∑_{1 ≤ k < n} sin (π k / n) • mode k`. The twirls act on the modes as a hopping
problem on the path `0 — 1 — ⋯ — n`, and the sine profile solves it in the interior, so that
`∑_i (Z − E_i Z) = λ Z − (a combination of mode 0 and mode n)` with `λ = 1 − 2 overlap(q) cos (π / n)`. The global twirl
`G` annihilates the left side and fixes `mode 0` and `mode n`, which identifies the boundary terms as `λ G Z`.

## Main results

* `sum_sub_edgeTwirl_sineMode`: `∑_i (Z − E_i Z) = λ (Z − G Z)` for `Z = sineMode n q t`;
* `globalTwirl_sineMode_ne`: `G Z ≠ Z`;
* `sharpTheorem`: the proposition `SharpTheorem`.
-/

open Matrix Rqc

noncomputable section

namespace PathGap

variable {n q t : ℕ}

/-! ## The test operator -/

/-- The sine profile `∑_{1 ≤ k < n} sin (π k / n) • mode k`. -/
def sineMode (n q t : ℕ) : Op n q t :=
  ∑ k ∈ Finset.Ico 1 n, ((Real.sin (Real.pi * k / n) : ℝ) : ℂ) • mode n q t k

/-- Summation by parts for the hopping term on the path. -/
theorem sum_hop {V : Type*} [AddCommGroup V] [Module ℂ V] (s : ℕ → ℂ) (m : ℕ → V) (N : ℕ) :
    ∑ i ∈ Finset.range N, s (i + 1) • (m i + m (i + 2)) =
      ∑ i ∈ Finset.range N, (s i + s (i + 2)) • m (i + 1) + s 1 • m 0 + s N • m (N + 1) - s 0 • m 1 -
        s (N + 1) • m N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    module

/-- The edge twirl moves only the term `k = i + 1` of a combination of modes. -/
theorem sub_edgeTwirl_sum_mode (hq : 2 ≤ q) (ht : 2 ≤ t) (i : Fin (n - 1)) (c : ℕ → ℂ) :
    (∑ k ∈ Finset.Ico 1 n, c k • mode n q t k) - edgeTwirl q t i (∑ k ∈ Finset.Ico 1 n, c k • mode n q t k) =
      c (i.1 + 1) • (mode n q t (i.1 + 1) - (overlap q : ℂ) • (mode n q t i.1 + mode n q t (i.1 + 2))) := by
  rw [← edgeTwirlL_apply, map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single (i.1 + 1)]
  · rw [map_smul, edgeTwirlL_apply, edgeTwirl_mode_succ hq ht, smul_sub]
  · intro k _ hk
    rw [map_smul, edgeTwirlL_apply, edgeTwirl_mode_of_ne hq ht i hk, sub_self]
  · intro h
    exact absurd (Finset.mem_Ico.2 ⟨by omega, by have := i.2; omega⟩) h

/-- The sine profile solves the hopping equation. -/
theorem sin_add_sin_hop (θ : ℝ) (i : ℕ) :
    Real.sin (θ * i) + Real.sin (θ * (i + 2 : ℕ)) = 2 * Real.cos θ * Real.sin (θ * (i + 1 : ℕ)) := by
  have h1 : θ * i = θ * (i + 1 : ℕ) - θ := by push_cast; ring
  have h2 : θ * (i + 2 : ℕ) = θ * (i + 1 : ℕ) + θ := by push_cast; ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  ring

/-- On the sine profile the path Hamiltonian is `λ = 1 − 2 overlap(q) cos (π / n)` up to the two end modes. -/
theorem sum_sub_edgeTwirl_sineMode_ends (hq : 2 ≤ q) (ht : 2 ≤ t) (hn : 2 ≤ n) :
    ∃ a b : ℂ, ∑ i : Fin (n - 1), (sineMode n q t - edgeTwirl q t i (sineMode n q t)) =
      ((1 - 2 * overlap q * Real.cos (Real.pi / n) : ℝ) : ℂ) • sineMode n q t -
        (a • mode n q t 0 + b • mode n q t n) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  set θ : ℝ := Real.pi / (N + 1 : ℕ) with hθ
  let s : ℕ → ℂ := fun k => ((Real.sin (θ * k) : ℝ) : ℂ)
  have hZ : sineMode (N + 1) q t = ∑ k ∈ Finset.Ico 1 (N + 1), s k • mode (N + 1) q t k :=
    Finset.sum_congr rfl fun k _ => by simp only [s, hθ, div_mul_eq_mul_div]
  have hZ' : sineMode (N + 1) q t = ∑ i ∈ Finset.range N, s (i + 1) • mode (N + 1) q t (i + 1) := by
    rw [hZ, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, add_comm 1]
  have h0 : s 0 = 0 := by simp [s]
  have hN : s (N + 1) = 0 := by
    have h : θ * (N + 1 : ℕ) = Real.pi := div_mul_cancel₀ _ (by positivity)
    simp only [s, h, Real.sin_pi, Complex.ofReal_zero]
  have hs : ∀ i, s i + s (i + 2) = ((2 * Real.cos θ : ℝ) : ℂ) * s (i + 1) := fun i => by
    simp only [s]
    rw [← Complex.ofReal_add, sin_add_sin_hop, Complex.ofReal_mul]
  refine ⟨overlap q * s 1, overlap q * s N, ?_⟩
  have h1 : ∑ i : Fin (N + 1 - 1), (sineMode (N + 1) q t - edgeTwirl q t i (sineMode (N + 1) q t)) =
      ∑ i ∈ Finset.range N, s (i + 1) • (mode (N + 1) q t (i + 1) -
        (overlap q : ℂ) • (mode (N + 1) q t i + mode (N + 1) q t (i + 2))) := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hZ]
    exact sub_edgeTwirl_sum_mode hq ht i s
  have h2 := sum_hop s (mode (N + 1) q t) N
  simp only [hs, h0, hN, mul_smul, ← Finset.smul_sum, ← hZ', zero_smul, sub_zero] at h2
  rw [h1]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_comm _ (overlap q : ℂ), ← Finset.smul_sum]
  rw [h2, ← hZ']
  push_cast
  module

/-- `∑_i (Z − E_i Z) = λ (Z − G Z)` for the sine profile `Z`, with `λ = 1 − 2 overlap(q) cos (π / n)`. -/
theorem sum_sub_edgeTwirl_sineMode (hq : 2 ≤ q) (ht : 2 ≤ t) (hn : 2 ≤ n) :
    ∑ i : Fin (n - 1), (sineMode n q t - edgeTwirl q t i (sineMode n q t)) =
      ((1 - 2 * overlap q * Real.cos (Real.pi / n) : ℝ) : ℂ) •
        (sineMode n q t - globalTwirl q t n (sineMode n q t)) := by
  obtain ⟨a, b, h⟩ := sum_sub_edgeTwirl_sineMode_ends hq ht hn
  have hG := congrArg (globalTwirlL q t n) h
  simp only [map_sum, map_sub, map_add, map_smul, globalTwirlL_apply, globalTwirl_edgeTwirl, sub_self,
    Finset.sum_const_zero, globalTwirl_mode_zero, globalTwirl_mode_last] at hG
  rw [h, smul_sub, ← sub_eq_zero.1 hG.symm]

/-- The sine profile is not fixed by the global twirl. -/
theorem globalTwirl_sineMode_ne (hq : 2 ≤ q) (ht : 2 ≤ t) (hn : 2 ≤ n) :
    globalTwirl q t n (sineMode n q t) ≠ sineMode n q t := by
  intro h
  refine edgeTwirl_first_sum_mode_ne hq ht hn (fun k => ((Real.sin (Real.pi * k / n) : ℝ) : ℂ)) ?_ ?_
  · have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    refine Complex.ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
    · have := Real.pi_pos
      positivity
    · rw [Nat.cast_one, mul_one]
      exact div_lt_self Real.pi_pos hn'
  · change edgeTwirl q t _ (sineMode n q t) = sineMode n q t
    rw [← h, edgeTwirl_globalTwirl]

/-- For `t ≥ 2` copies the gap constant `1 − 2 overlap(q) cos (π / n)` cannot be improved. -/
theorem sharpTheorem : SharpTheorem := by
  intro q t n hq ht hn Δ hΔ
  set Z := sineMode n q t with hZ
  have hpos : 0 < hsRe Z (Z - globalTwirl q t n Z) := by
    rw [← globalTwirlL_apply, hsRe_sub_proj (isHSProjection_globalTwirlL q t n)]
    exact hsRe_self_pos (sub_ne_zero.2 (globalTwirl_sineMode_ne hq ht hn).symm)
  have h := hΔ Z
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, sum_sub_edgeTwirl_sineMode hq ht hn, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h
  exact le_of_mul_le_mul_right h hpos

end PathGap

end

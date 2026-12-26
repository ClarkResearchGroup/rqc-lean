import ExactEntropy.LogFree.StepTools
import ExactEntropy.OneStep.Rel
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.Master
import RqcLean.Spectral.PowerSums
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# LogFree/HalfMoment: the moment of order `1/2` from the exact formula, and `E Z⁻²`

For the walk `X_t` with `tr BᴴB = d`, `τ = κ t`, `Z = tr X_t / d`:

* **`sqrt_mul_E_halfTr_le`**: `√(1+τ) · E[(1/d) tr X_t^{1/2}] ≤ (9/4) e^{τ/(6d)}`;
* **`E_invZSq_le`**: `E[Z⁻²] ≤ e^{4τ/d}`.

The first bound evaluates `Walk.E_trace_rpow` at the exponent `1/2`:
`E tr X_t^{1/2} = Σ_m c_m ψ_m^t`, where

* `cm_half`: `c_m = p_m g_{d−1−m}` with `p_n = ∏_{i≤n} (1 − 1/(2i))` (`halfP`) and `g_n = ∏_{i≤n} (1 + 1/(2i))`
  (`halfG`), and `g_n² ≤ 4n/3 + 1` (`halfG_sq_le`);
* `sum_halfP_pow_sq_le`: `(1−y) (Σ_{r<n} p_r y^r)² ≤ 1` for `0 ≤ y ≤ 1`;
* `psi_half_le`: `ψ_m = E_V π_m(V BᴴB Vᴴ)^{1/2} ≤ 1 − κ m/(3d)`, from `√x ≤ (1+x)/2` and the exact mean of the pivot
  `π_m` (`OneStep.pivR_integrated`).

The second bound is a one-step recursion: `Z` is multiplied by `1 + ξ` with `E ξ = 0`, `|ξ| ≤ ε`, `E ξ² ≤ κ/d`, and
`(1+ξ)⁻² ≤ 1 − 2ξ + 4ξ²`.
-/

open Matrix MeasureTheory Rqc
open Rqc.Spherical (staircase shift cm staircase_injective vand_shift_div)
open scoped ComplexOrder

noncomputable section

namespace LogFree

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

open ThetaFree

/-! ## The weights `c_m(1/2)` -/

/-- `p_n = ∏_{i=1}^n (1 − 1/(2i))` -/
def halfP (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, (1 - 1 / (2 * ((i : ℝ) + 1)))

/-- `g_n = ∏_{i=1}^n (1 + 1/(2i))` -/
def halfG (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, (1 + 1 / (2 * ((i : ℝ) + 1)))

theorem half_unit (n : ℕ) : 2 * ((n : ℝ) + 1) * (1 / (2 * ((n : ℝ) + 1))) = 1 :=
  mul_one_div_cancel (by positivity)

theorem halfP_nonneg (n : ℕ) : 0 ≤ halfP n := by
  refine Finset.prod_nonneg fun i _ => ?_
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [sub_nonneg, div_le_one (by positivity)]
  linarith

theorem halfP_succ (n : ℕ) : 2 * ((n : ℝ) + 1) * halfP (n + 1) = (2 * n + 1) * halfP n := by
  have e : halfP (n + 1) = halfP n * (1 - 1 / (2 * ((n : ℝ) + 1))) := Finset.prod_range_succ _ _
  rw [e]
  linear_combination (-(halfP n)) * half_unit n

theorem halfG_sq_le (n : ℕ) : halfG n ^ 2 ≤ 4 * (n : ℝ) / 3 + 1 := by
  induction n with
  | zero => simp [halfG]
  | succ n ih =>
    have e : halfG (n + 1) = halfG n * (1 + 1 / (2 * ((n : ℝ) + 1))) := Finset.prod_range_succ _ _
    have hu := half_unit n
    generalize 1 / (2 * ((n : ℝ) + 1)) = u at e hu
    have key : (4 * (n : ℝ) / 3 + 1) * (1 + u) ^ 2 = 4 * ((n : ℝ) + 1) / 3 + 1 - u ^ 2 / 3 := by
      linear_combination (4 / 3 + 2 / 3 * u) * hu
    rw [e, mul_pow]
    push_cast
    calc halfG n ^ 2 * (1 + u) ^ 2 ≤ (4 * (n : ℝ) / 3 + 1) * (1 + u) ^ 2 :=
          mul_le_mul_of_nonneg_right ih (sq_nonneg _)
      _ ≤ 4 * ((n : ℝ) + 1) / 3 + 1 := by rw [key]; linarith [sq_nonneg u]

/-- `c_m(1/2) = p_m g_{d−1−m}` (`m` is `0`-indexed) -/
theorem cm_half (m : Fin d) : cm d m (1 / 2) = halfP m * halfG (d - 1 - (m : ℕ)) := by
  have hm := m.isLt
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ l, F l =
      if l = (m : ℕ) then 1 else ((l : ℝ) - (m : ℕ) + 1 / 2) / ((l : ℝ) - (m : ℕ)) :=
    ⟨fun l => if l = (m : ℕ) then 1 else ((l : ℝ) - (m : ℕ) + 1 / 2) / ((l : ℝ) - (m : ℕ)), fun _ => rfl⟩
  have hFm : F (m : ℕ) = 1 := by rw [hF, ite_eq_left rfl]
  have hFne : ∀ l : ℕ, l ≠ (m : ℕ) → F l = ((l : ℝ) - (m : ℕ) + 1 / 2) / ((l : ℝ) - (m : ℕ)) :=
    fun l hl => by rw [hF, ite_eq_right hl]
  have h1 : cm d m (1 / 2) = ∏ l ∈ Finset.range d, F l := by
    have e1 : cm d m (1 / 2) = ∏ j ∈ Finset.univ.erase m, F (j : ℕ) := by
      unfold cm
      rw [vand_shift_div _ staircase_injective]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj' : (j : ℕ) ≠ (m : ℕ) := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
      rw [hFne _ hj']
      simp only [staircase]
      congr 1 <;> ring
    have e2 : ∏ j ∈ Finset.univ.erase m, F (j : ℕ) = ∏ j : Fin d, F (j : ℕ) :=
      Finset.prod_erase (f := fun j : Fin d => F (j : ℕ)) (a := m) Finset.univ hFm
    rw [e1, e2, Fin.prod_univ_eq_prod_range F d]
  have hr : Finset.range d = Finset.range ((m : ℕ) + 1 + (d - 1 - (m : ℕ))) :=
    congrArg Finset.range (by omega)
  rw [h1, hr, Finset.prod_range_add, Finset.prod_range_succ, hFm, mul_one]
  have hlow : ∏ l ∈ Finset.range (m : ℕ), F l = halfP m := by
    unfold halfP
    rw [← Finset.prod_range_reflect F (m : ℕ)]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have hi0 : (i : ℝ) + 1 ≠ 0 := by positivity
    have hc : (((m : ℕ) - 1 - i : ℕ) : ℝ) - (m : ℕ) = -((i : ℝ) + 1) := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hFne ((m : ℕ) - 1 - i) (by omega), hc, div_eq_iff (neg_ne_zero.2 hi0)]
    linear_combination (-(1 / 2) : ℝ) * half_unit i
  have hhigh : ∏ i ∈ Finset.range (d - 1 - (m : ℕ)), F ((m : ℕ) + 1 + i) = halfG (d - 1 - (m : ℕ)) := by
    unfold halfG
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi0 : (i : ℝ) + 1 ≠ 0 := by positivity
    have hc : (((m : ℕ) + 1 + i : ℕ) : ℝ) - (m : ℕ) = (i : ℝ) + 1 := by
      push_cast
      ring
    rw [hFne ((m : ℕ) + 1 + i) (by omega), hc, div_eq_iff hi0]
    linear_combination (-(1 / 2) : ℝ) * half_unit i
  rw [hlow, hhigh]

/-- `c_m(1/2) ≤ p_m √(4d/3)` -/
theorem cm_half_le (m : Fin d) : cm d m (1 / 2) ≤ halfP m * √(4 * (d : ℝ) / 3) := by
  rw [cm_half]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ((halfG_sq_le _).trans ?_)) (halfP_nonneg _)
  have h : ((d - 1 - (m : ℕ) : ℕ) : ℝ) + 1 ≤ d := by
    have := m.isLt
    exact_mod_cast (by omega : d - 1 - (m : ℕ) + 1 ≤ d)
  linarith

/-! ## The sum `Σ p_r y^r` -/

/-- the derivative of `Σ_{r<n} p_r y^r` against the sum itself; the difference is one boundary term -/
theorem sum_halfP_deriv (n : ℕ) (y : ℝ) :
    2 * (1 - y) * ∑ r ∈ Finset.range n, halfP r * ((r : ℝ) * y ^ (r - 1))
        + 2 * (n : ℝ) * halfP n * y ^ (n - 1)
      = ∑ r ∈ Finset.range n, halfP r * y ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := halfP_succ n
    have hy : (n : ℝ) * y ^ (n - 1) * y = n * y ^ n := by
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih, Nat.add_sub_cancel]
    push_cast
    linear_combination (y ^ n) * hs - 2 * halfP n * hy

/-- `(1−y) (Σ_{r<n} p_r y^r)² ≤ 1` for `0 ≤ y ≤ 1`: the left side is nonincreasing in `y`, and at most `1` at `y = 0` -/
theorem sum_halfP_pow_sq_le (n : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    (1 - y) * (∑ r ∈ Finset.range n, halfP r * y ^ r) ^ 2 ≤ 1 := by
  have h00 : ∑ r ∈ Finset.range n, halfP r * (0 : ℝ) ^ r ≤ 1 := by
    rcases n with _ | n
    · simp
    · rw [Finset.sum_range_succ']
      simp [halfP]
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun x => ∑ r ∈ Finset.range n, halfP r * x ^ r := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => ∑ r ∈ Finset.range n, halfP r * ((r : ℝ) * x ^ (r - 1)) :=
    ⟨_, rfl⟩
  have hfd : ∀ x, HasDerivAt f (g x) x := fun x => by
    rw [hf, hg]
    exact HasDerivAt.fun_sum fun r _ => (hasDerivAt_pow r x).const_mul (halfP r)
  have hf0 : ∀ x, 0 ≤ x → 0 ≤ f x := fun x hx => by
    rw [hf]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (halfP_nonneg r) (pow_nonneg hx r)
  have hfg : ∀ x, 0 ≤ x → 2 * (1 - x) * g x - f x ≤ 0 := fun x hx => by
    have e := sum_halfP_deriv n x
    have hb : 0 ≤ 2 * (n : ℝ) * halfP n * x ^ (n - 1) :=
      mul_nonneg (mul_nonneg (by positivity) (halfP_nonneg n)) (pow_nonneg hx _)
    simp only [hf, hg]
    linarith
  have hd : ∀ x, HasDerivAt (fun x => (1 - x) * (f x * f x)) (f x * (2 * (1 - x) * g x - f x)) x := fun x => by
    have h := ((hasDerivAt_id' x).const_sub 1).mul ((hfd x).mul (hfd x))
    refine h.congr_deriv ?_
    show -1 * (f x * f x) + (1 - x) * (g x * f x + f x * g x) = _
    ring
  have hanti : AntitoneOn (fun x => (1 - x) * (f x * f x)) (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (f' := fun x => f x * (2 * (1 - x) * g x - f x))
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
      fun x hx => by
        have hx' : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
        exact mul_nonpos_of_nonneg_of_nonpos (hf0 x hx'.1) (hfg x hx'.1)
  have h : (1 - y) * (f y * f y) ≤ (1 - 0) * (f 0 * f 0) :=
    hanti (Set.left_mem_Icc.2 zero_le_one) ⟨h0, h1⟩ h0
  have h0' : f 0 ≤ 1 := by rw [hf]; exact h00
  have h2 : f 0 * f 0 ≤ 1 * 1 := mul_le_mul h0' h0' (hf0 0 le_rfl) zero_le_one
  have e : ∑ r ∈ Finset.range n, halfP r * y ^ r = f y := by rw [hf]
  rw [e, sq]
  linarith

/-! ## One step: `ψ_m = E π_m^{1/2}` -/

/-- the third-moment term of `OneStep.pivR_integrated` is at most `ε` times the main term -/
theorem pivot_third_le {D k p2 p3 ε : ℝ} (hD : 3 ≤ D) (hk : k = 0 ∨ 1 ≤ k) (hkD : k ≤ D - 1)
    (hp3 : |p3| ≤ ε * p2) :
    k * (D * k - 2) * p3 / ((D - 2) * (D - 1) * (D + 1) * (D + 2)) ≤ ε * (k * p2 / (D ^ 2 - 1)) := by
  rcases hk with rfl | hk
  · simp
  have h1 : 0 < D ^ 2 - 1 := by nlinarith
  have h4 : 0 < D ^ 2 - 4 := by nlinarith
  have hσ0 : 0 ≤ D * k - 2 := by nlinarith
  have hσ1 : D * k - 2 ≤ D ^ 2 - 4 := by nlinarith
  have hq : 0 ≤ ε * p2 := (abs_nonneg _).trans hp3
  have hc : k * p2 / (D ^ 2 - 1) * (D ^ 2 - 1) = k * p2 := div_mul_cancel₀ _ h1.ne'
  rw [show (D - 2) * (D - 1) * (D + 1) * (D + 2) = (D ^ 2 - 1) * (D ^ 2 - 4) by ring,
    div_le_iff₀ (mul_pos h1 h4)]
  calc k * (D * k - 2) * p3 ≤ k * (D * k - 2) * (ε * p2) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hp3) (mul_nonneg (by linarith) hσ0)
    _ ≤ k * (D ^ 2 - 4) * (ε * p2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ1 (by linarith)) hq
    _ = ε * (k * p2 / (D ^ 2 - 1)) * ((D ^ 2 - 1) * (D ^ 2 - 4)) := by
        linear_combination (-(ε * (D ^ 2 - 4))) * hc

theorem psi_half_nonneg {B : Mat} (hB : IsUnit B.det) (i : Fin d) :
    0 ≤ Rqc.Spectral.psi (shift (staircase d) (1 / 2) i) (Bᴴ * B) := by
  have hA := Rqc.posDef_conjTranspose_mul_self_of_isUnit hB
  rw [Walk.Moments_psi_shift]
  exact integral_nonneg fun V => Real.rpow_nonneg (Rqc.pivots_pos (Rqc.cj_posDef hA V) i).le _

/-- `ψ_{δ+e_i/2}(BᴴB) = E π_i^{1/2} ≤ 1 − κ i/(3d)` -/
theorem psi_half_le {B : Mat} (hB : IsUnit B.det) (hd : 3 ≤ d) (htr : (Bᴴ * B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (i : Fin d) :
    Rqc.Spectral.psi (shift (staircase d) (1 / 2) i) (Bᴴ * B)
      ≤ 1 - Rqc.PowerSums.κ d (Setting.stepC B) * ((i : ℕ) : ℝ) / (3 * d) := by
  have hA := Rqc.posDef_conjTranspose_mul_self_of_isUnit hB
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  -- the square root against the mean of the pivot
  have h1 : Rqc.Spectral.psi (shift (staircase d) (1 / 2) i) (Bᴴ * B)
      ≤ (1 + Rqc.Spectral.psi (shift (staircase d) 1 i) (Bᴴ * B)) / 2 := by
    rw [Walk.Moments_psi_shift i (1 / 2), Walk.Moments_psi_shift i 1]
    simp only [Real.rpow_one]
    have hc := Rqc.Spectral.continuous_pivot_cj hA i
    have hp : ∀ V : Rqc.UG d, 0 < Rqc.pivots (Rqc.cj V (Bᴴ * B)) i := fun V =>
      Rqc.pivots_pos (Rqc.cj_posDef hA V) i
    have i1 : Integrable (fun V => Rqc.pivots (Rqc.cj V (Bᴴ * B)) i) Rqc.haarU :=
      Rqc.integrable_haarU_of_continuous _ hc
    have i2 : Integrable (fun V => Rqc.pivots (Rqc.cj V (Bᴴ * B)) i ^ (1 / 2 : ℝ)) Rqc.haarU :=
      Rqc.integrable_haarU_of_continuous _ (hc.rpow_const fun V => Or.inl (hp V).ne')
    have i3 : Integrable (fun V => (1 + Rqc.pivots (Rqc.cj V (Bᴴ * B)) i) / 2) Rqc.haarU :=
      ((integrable_const 1).add i1).div_const 2
    have h := integral_mono i2 i3 fun V => by
      show Rqc.pivots (Rqc.cj V (Bᴴ * B)) i ^ (1 / 2 : ℝ) ≤ (1 + Rqc.pivots (Rqc.cj V (Bᴴ * B)) i) / 2
      rw [← Real.sqrt_eq_rpow]
      nlinarith [Real.sq_sqrt (hp V).le, sq_nonneg (√(Rqc.pivots (Rqc.cj V (Bᴴ * B)) i) - 1)]
    rw [integral_div, integral_add (integrable_const 1) i1, integral_const,
      probReal_univ, one_smul] at h
    exact h
  -- the mean of the pivot
  have hz : Rqc.Spectral.psi (shift (staircase d) 1 i) (Bᴴ * B)
      = OneStep.zetaP (Setting.stepEig B) ((i : ℕ) + 1) :=
    (OneStep.psi_shift_one_eq_zeta B i).trans (OneStep.zeta_eq_zetaP B _)
  have hi := i.isLt
  have hk : (i : ℕ) + 1 - 1 < d := by omega
  obtain ⟨G, -, hG, hI⟩ := OneStep.pivR_integrated (fun j => Setting.stepEig B j - 1)
    (Setting.sum_stepC B htr) hd hε ((i : ℕ) + 1 - 1) hk
  rw [← OneStep.zetaP_eq_one_add (Setting.stepEig B) ((i : ℕ) + 1) hk, ← hz, ← Setting.stepC_def B,
    Nat.add_sub_cancel] at hI
  set c := Setting.stepC B
  have hp2 := Rqc.PowerSums.p2_nonneg c
  have h3 := pivot_third_le (D := d) (k := ((i : ℕ) : ℝ)) hdR
    ((Nat.eq_zero_or_pos (i : ℕ)).imp (fun h => by rw [h, Nat.cast_zero]) fun h => by exact_mod_cast h)
    (by
      have : ((i : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast hi
      linarith) (Rqc.PowerSums.abs_p3_le c)
  have hd1 : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hd3 : (3 * (d : ℝ)) ≠ 0 := (by linarith : (0 : ℝ) < 3 * d).ne'
  set q := ((i : ℕ) : ℝ) * Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1) with hq
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hp2) hd1.le
  have hεq : Rqc.PowerSums.ε c * q ≤ 1 / 33 * q := mul_le_mul_of_nonneg_right hε hq0
  have hκq : Rqc.PowerSums.κ d c * ((i : ℕ) : ℝ) / (3 * d) = q / 3 := by
    rw [div_eq_iff hd3, hq]
    unfold Rqc.PowerSums.κ
    ring
  rw [hκq]
  linarith

/-! ## The normalised trace of the square root -/

/-- `μ(X) = (1/d) tr X^{1/2}` -/
def halfTr (X : Mat) : ℝ := Rqc.specSum Real.sqrt X / d

theorem halfTr_nonneg (X : Mat) : 0 ≤ halfTr X := by
  unfold halfTr Rqc.specSum
  split
  · exact div_nonneg (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _) (Nat.cast_nonneg d)
  · simp

theorem halfTr_pos (hd : 0 < d) {X : Mat} (hX : X.PosDef) : 0 < halfTr X := by
  unfold halfTr
  rw [Rqc.specSum_of_isHermitian hX.1]
  exact div_pos (Finset.sum_pos (fun i _ => Real.sqrt_pos.2 (hX.eigenvalues_pos i))
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩) (by exact_mod_cast hd)

theorem continuous_halfTr_X {B : Mat} (hB : IsUnit B.det) (t : ℕ) :
    Continuous fun V => halfTr (Walk.X B t V) :=
  (Walk.continuous_specSum_X B hB t Real.continuous_sqrt.continuousOn).div_const _

theorem E_halfTr_le_one {B : Mat} (hB : IsUnit B.det) (hd : 0 < d) (htr : (Bᴴ * B).trace.re = d) (t : ℕ) :
    ∫ V, halfTr (Walk.X B t V) ∂Walk.P t ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have iZ := Walk.integrable_Z B hB t
  have i3 : Integrable (fun V => (1 + Walk.Z B t V) / 2) (Walk.P t) :=
    ((integrable_const 1).add iZ).div_const 2
  have h := integral_mono (Walk.integrable_of_continuous_path (continuous_halfTr_X hB t)) i3 fun V => by
    show halfTr (Walk.X B t V) ≤ (1 + Walk.Z B t V) / 2
    have hX := Walk.X_posDef B hB t V
    unfold halfTr Walk.Z
    rw [Rqc.specSum_of_isHermitian hX.1, Rqc.specSum_of_isHermitian hX.1, div_le_iff₀ hdR]
    have hs : ∑ i, √(hX.1.eigenvalues i) ≤ ∑ i, (1 + hX.1.eigenvalues i) / 2 :=
      Finset.sum_le_sum fun i _ => by
        nlinarith [Real.sq_sqrt (hX.eigenvalues_pos i).le, sq_nonneg (√(hX.1.eigenvalues i) - 1)]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hs
    refine hs.trans (le_of_eq ?_)
    simp only [id_eq]
    linear_combination (-(1 / 2) : ℝ) * div_mul_cancel₀ (∑ i, hX.1.eigenvalues i) hdR.ne'
  rw [integral_div, integral_add (integrable_const 1) iZ, integral_const, Walk.EZ B hd hB htr t,
    probReal_univ, one_smul] at h
  linarith

/-- the exact formula at the exponent `1/2` -/
theorem E_halfTr_eq {B : Mat} (hB : IsUnit B.det) (t : ℕ) :
    ∫ V, halfTr (Walk.X B t V) ∂Walk.P t
      = (∑ m, cm d m (1 / 2) * Rqc.Spectral.psi (shift (staircase d) (1 / 2) m) (Bᴴ * B) ^ t) / d := by
  have e : (fun x : ℝ => x ^ (1 / 2 : ℝ)) = Real.sqrt := funext fun x => by rw [Real.sqrt_eq_rpow]
  have h := Walk.E_trace_rpow B hB t (1 / 2)
  rw [e] at h
  unfold halfTr
  rw [integral_div, h]

/-- the scalar end of the bound: `D M` is the sum over the labels, `S = Σ p_r e^{−xr}`, `x = τ/(3D)` -/
theorem half_scalar {D τ M S : ℝ} (hD : 0 < D) (hτ : 0 ≤ τ) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMS : (D * M) ^ 2 ≤ 4 * D / 3 * S ^ 2) (hS : (1 - Real.exp (-(τ / (3 * D)))) * S ^ 2 ≤ 1) :
    (1 + τ) * M ^ 2 ≤ 5 * Real.exp (τ / (3 * D)) := by
  have hτx : τ = 3 * (D * (τ / (3 * D))) := by
    linear_combination (-1 : ℝ) * mul_div_cancel₀ τ (by positivity : (3 * D) ≠ 0)
  have hx0 : 0 ≤ τ / (3 * D) := by positivity
  generalize τ / (3 * D) = x at hτx hx0 hS ⊢
  have hex : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hee : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h1 : x ≤ (1 + x) * (1 - Real.exp (-x)) := by
    have := mul_le_mul_of_nonneg_right hex (Real.exp_pos (-x)).le
    rw [hee] at this
    linarith
  have h2 : D * M ^ 2 ≤ 4 / 3 * S ^ 2 :=
    le_of_mul_le_mul_left (by linarith : D * (D * M ^ 2) ≤ D * (4 / 3 * S ^ 2)) hD
  have h3 : (1 - Real.exp (-x)) * (D * M ^ 2) ≤ 4 / 3 := by
    have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - Real.exp (-x))
    linarith
  have h4 : x * (D * M ^ 2) ≤ (1 + x) * (4 / 3) :=
    calc x * (D * M ^ 2) ≤ (1 + x) * (1 - Real.exp (-x)) * (D * M ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 + x) * ((1 - Real.exp (-x)) * (D * M ^ 2)) := by ring
      _ ≤ (1 + x) * (4 / 3) := mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : M ^ 2 ≤ 1 := pow_le_one₀ hM0 hM1
  have h6 : (1 + τ) * M ^ 2 = M ^ 2 + 3 * (x * (D * M ^ 2)) := by rw [hτx]; ring
  rw [h6]
  linarith

/-- **the moment of order `1/2`**: `√(1+τ) E[(1/d) tr X_t^{1/2}] ≤ (9/4) e^{τ/(6d)}`, `τ = κ t` -/
theorem sqrt_mul_E_halfTr_le {B : Mat} (hB : IsUnit B.det) (hd : 3 ≤ d) (htr : (Bᴴ * B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (t : ℕ) :
    √(1 + Rqc.PowerSums.κ d (Setting.stepC B) * t) * ∫ V, halfTr (Walk.X B t V) ∂Walk.P t
      ≤ 9 / 4 * Real.exp (Rqc.PowerSums.κ d (Setting.stepC B) * t / (6 * d)) := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set κ := Rqc.PowerSums.κ d (Setting.stepC B) with hκdef
  have hκ0 : 0 ≤ κ := Rqc.PowerSums.κ_nonneg (by omega) _
  have hτ : 0 ≤ κ * t := mul_nonneg hκ0 (Nat.cast_nonneg t)
  set M := ∫ V, halfTr (Walk.X B t V) ∂Walk.P t with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun V => halfTr_nonneg _
  have hM1 : M ≤ 1 := E_halfTr_le_one hB hd0 htr t
  set y := Real.exp (-(κ * t / (3 * d))) with hy
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hy1 : y ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg hτ (by positivity)))
  set S := ∑ r ∈ Finset.range d, halfP r * y ^ r with hSdef
  have hterm : ∀ m : Fin d, cm d m (1 / 2) * Rqc.Spectral.psi (shift (staircase d) (1 / 2) m) (Bᴴ * B) ^ t
      ≤ √(4 * (d : ℝ) / 3) * (halfP m * y ^ (m : ℕ)) := fun m => by
    have hψ0 := psi_half_nonneg hB m
    have hψ : Rqc.Spectral.psi (shift (staircase d) (1 / 2) m) (Bᴴ * B) ^ t ≤ y ^ (m : ℕ) := by
      have h := pow_le_pow_left₀ hψ0
        ((psi_half_le hB hd htr hε m).trans (Real.one_sub_le_exp_neg _)) t
      rw [← hκdef, ← Real.exp_nat_mul] at h
      refine h.trans (le_of_eq ?_)
      rw [hy, ← Real.exp_nat_mul]
      congr 1
      ring
    calc cm d m (1 / 2) * Rqc.Spectral.psi (shift (staircase d) (1 / 2) m) (Bᴴ * B) ^ t
        ≤ halfP m * √(4 * (d : ℝ) / 3) * y ^ (m : ℕ) :=
          mul_le_mul (cm_half_le m) hψ (pow_nonneg hψ0 t) (mul_nonneg (halfP_nonneg _) (Real.sqrt_nonneg _))
      _ = √(4 * (d : ℝ) / 3) * (halfP m * y ^ (m : ℕ)) := by ring
  have hMS : (d : ℝ) * M ≤ √(4 * (d : ℝ) / 3) * S := by
    rw [hMdef, E_halfTr_eq hB t, mul_div_cancel₀ _ hdR.ne', hSdef,
      ← Fin.sum_univ_eq_sum_range (fun r => halfP r * y ^ r) d, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => hterm m
  have hMS2 : ((d : ℝ) * M) ^ 2 ≤ 4 * d / 3 * S ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hdR.le hM0) hMS 2
    rwa [mul_pow (√(4 * (d : ℝ) / 3)) S 2, Real.sq_sqrt (by positivity)] at h
  have hfin := half_scalar hdR hτ hM0 hM1 hMS2 (sum_halfP_pow_sq_le d hy0 hy1)
  refine (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) hM0) (by positivity) two_ne_zero).1 ?_
  have e2 : Real.exp (κ * t / (6 * d)) ^ 2 = Real.exp (κ * t / (3 * d)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), e2]
  have := Real.exp_pos (κ * t / (3 * d))
  linarith

/-! ## `E Z⁻²` -/

/-- `Z⁻² = (d / tr X)²` -/
def invZSq (X : Mat) : ℝ := ((d : ℝ) / X.trace.re) ^ 2

theorem invZSq_spectral : Rqc.IsSpectral (invZSq (d := d)) := by
  intro Q hQ X
  have hQ' : Qᴴ * Q = 1 := Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hQ
  unfold invZSq
  rw [Rqc.trace_conj_of_isometry hQ']

theorem WinReg_invZSq : Variance.WinReg (invZSq (d := d)) := by
  have h : Variance.WinReg (fun X : Mat => (d : ℝ) / X.trace.re) := by
    intro a b ha
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have h0 : ContinuousOn (fun _ : Matrix (Fin 0) (Fin 0) ℂ => (0 : ℝ)) (Rqc.specIn a b) := continuousOn_const
      exact ⟨h0.congr fun X _ => by simp, 0, fun X _ => by simp⟩
    refine ⟨continuousOn_const.div Rqc.continuous_trace_re.continuousOn fun X hX =>
      (Rqc.trace_re_pos hd (Rqc.specIn_posDef ha hX)).ne', 1 / a, fun X hX => ?_⟩
    have hT := Rqc.trace_re_pos hd (Rqc.specIn_posDef ha hX)
    have hs : ∑ _i : Fin d, a ≤ ∑ i, hX.1.eigenvalues i :=
      Finset.sum_le_sum fun i _ => (Rqc.eigenvalues_mem hX i).1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Rqc.re_trace_eq_sum_eigenvalues hX.1] at hs
    show |(d : ℝ) / X.trace.re| ≤ 1 / a
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) hT.le), div_le_div_iff₀ hT ha, one_mul]
    exact hs
  exact h.sq

theorem inv_one_add_sq_le {a : ℝ} (ha : -(1 / 33) ≤ a) : ((1 + a) ^ 2)⁻¹ ≤ 1 - 2 * a + 4 * a ^ 2 := by
  have h1 : 0 < 1 + a := by linarith
  rw [inv_le_iff_one_le_mul₀ (pow_pos h1 2)]
  have h : 0 ≤ a ^ 2 * (1 + 6 * a + 4 * a ^ 2) :=
    mul_nonneg (sq_nonneg a) (by linarith [sq_nonneg a])
  linear_combination h

/-- one step of `Z⁻²`: `P Z⁻² (Y) ≤ (1 + 4κ/d) Z⁻²(Y)`, `κ = d tr C²/(d²−1)` -/
theorem P1_invZSq_le {B C : Mat} {ε : ℝ} (hd : 2 ≤ d) (hBB : B * Bᴴ = 1 + C) (hC : C.IsHermitian)
    (hC0 : C.trace = 0) (hε : ε ≤ 1 / 33) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    (hhi : (ε • (1 : Mat) - C).PosSemidef) {Y : Mat} (hY : Y.PosDef) :
    Variance.P1 B invZSq Y
      ≤ (1 + 4 * ((d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1)) / d) * invZSq Y := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hB : IsUnit B.det := Variance.isUnit_det_of_BB (by linarith) hBB hlo
  obtain ⟨F, hF, rfl⟩ := exists_frame hY
  have hT : 0 < Tr F := Tr_pos hd0 hF
  have hq1 := re_trace_Gam_sq_le_one hd0 hF hY
  have hint := integrable_frame WinReg_invZSq invZSq_spectral hBB hB (C := C) hY
  rw [P1_frame invZSq_spectral hBB F, invZSq_spectral.swap F]
  set N := invZSq (Fᴴ * F)
  have hN0 : 0 ≤ N := sq_nonneg _
  have hpt : ∀ u, invZSq (Fᴴ * (1 + cj u C) * F)
      ≤ N + (-2 * N) * reTrCp (Gam F) C u + (4 * N) * reTrCp (Gam F) C u ^ 2 := fun u => by
    have ha : |reTrCp (Gam F) C u| ≤ ε := abs_a_le hT (cj_lo hlo u) (cj_hi hhi u)
    have hstep : (Fᴴ * (1 + cj u C) * F).trace.re = Tr F * (1 + reTrCp (Gam F) C u) := Tr_step hT
    have e : invZSq (Fᴴ * (1 + cj u C) * F) = N * ((1 + reTrCp (Gam F) C u) ^ 2)⁻¹ := by
      show ((d : ℝ) / (Fᴴ * (1 + cj u C) * F).trace.re) ^ 2 = ((d : ℝ) / Tr F) ^ 2 * _
      rw [hstep, ← div_div, div_pow]
      exact div_eq_mul_inv _ _
    rw [e]
    have h := mul_le_mul_of_nonneg_left
      (inv_one_add_sq_le (a := reTrCp (Gam F) C u) (by linarith [(abs_le.1 ha).1])) hN0
    linarith
  have i1 : Integrable (fun u => reTrCp (Gam F) C u) haarU :=
    integrable_haarU_of_continuous _ (continuous_reTrCp _ _)
  have i2 : Integrable (fun u => reTrCp (Gam F) C u ^ 2) haarU :=
    integrable_haarU_of_continuous _ ((continuous_reTrCp _ _).pow 2)
  have i3 : Integrable (fun u => N + (-2 * N) * reTrCp (Gam F) C u) haarU :=
    (integrable_const N).add (i1.const_mul _)
  have i4 : Integrable (fun u => N + (-2 * N) * reTrCp (Gam F) C u
      + (4 * N) * reTrCp (Gam F) C u ^ 2) haarU := i3.add (i2.const_mul _)
  have hmono := integral_mono hint i4 hpt
  rw [integral_add i3 (i2.const_mul _), integral_add (integrable_const N) (i1.const_mul _), integral_const,
    integral_const_mul, integral_const_mul, int_reTrCp_zero _ _ hd0 hC0,
    int_reTrCp_sq _ _ hd (Gam_isHermitian F) hC hC0, re_trace_Gam hT, probReal_univ, one_smul] at hmono
  have hk : 0 ≤ (C * C).trace.re / ((d : ℝ) ^ 2 - 1) := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_nonneg (trace_herm_sq_re_nonneg C hC) (by nlinarith)
  have hκ : (d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1) = d * ((C * C).trace.re / ((d : ℝ) ^ 2 - 1)) :=
    mul_div_assoc _ _ _
  rw [hκ]
  generalize (C * C).trace.re / ((d : ℝ) ^ 2 - 1) = k at hmono hk ⊢
  have hb : k * ((Gam F * Gam F).trace.re - 1 ^ 2 / (d : ℝ)) ≤ k := by
    have h1d : (0 : ℝ) ≤ 1 ^ 2 / (d : ℝ) := by positivity
    exact mul_le_of_le_one_right hk (by linarith)
  have hb' := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 4 * N)
  have e : (1 + 4 * ((d : ℝ) * k) / d) * N = N + 4 * N * k := by
    linear_combination (4 * N) * mul_div_cancel_left₀ k hdR.ne'
  rw [e]
  linarith

theorem invZSq_one (hd : 0 < d) : invZSq (1 : Mat) = 1 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold invZSq
  rw [trace_one, Fintype.card_fin, Complex.natCast_re, div_self hdR, one_pow]

/-- **`E[Z_t⁻²] ≤ e^{4τ/d}`**, `Z_t = tr X_t / d`, `τ = κ t` -/
theorem E_invZSq_le (B : Mat) (hd : 2 ≤ d) (htr : (Bᴴ * B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (t : ℕ) :
    ∫ V, invZSq (Walk.X B t V) ∂Walk.P t
      ≤ Real.exp (4 * (Rqc.PowerSums.κ d (Setting.stepC B) * t) / d) := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hε1 : Rqc.PowerSums.ε (Setting.stepC B) < 1 := by linarith
  obtain ⟨C, hBB, hC, hC0, hlo, hhi, hκ⟩ := setupC B htr hε1
  have hB : IsUnit B.det := Variance.isUnit_det_of_BB hε1 hBB hlo
  set κ := Rqc.PowerSums.κ d (Setting.stepC B) with hκdef
  have hκ0 : 0 ≤ κ := Rqc.PowerSums.κ_nonneg hd _
  have hlam : 1 ≤ 1 + 4 * κ / d := by
    have : 0 ≤ 4 * κ / d := by positivity
    linarith
  have h := iter_lin (u := fun t => ∫ V, invZSq (Walk.X B t V) ∂Walk.P t) (c := 0) hlam le_rfl
    (by
      show ∫ V, invZSq (Walk.X B 0 V) ∂Walk.P 0 ≤ 1
      rw [int_X_zero invZSq B, invZSq_one hd0])
    (fun k => by
      have hs := int_step_le WinReg_invZSq hB (g := fun _ => 1) (fun a b _ => ⟨continuousOn_const,
        1, fun _ _ => by simp⟩) 0 (lam := 1 + 4 * κ / d)
        (fun Y hY => by
          have h1 := P1_invZSq_le hd hBB hC hC0 hε hlo hhi hY
          rw [hκ] at h1
          exact h1.trans (le_of_eq (by ring))) k
      simpa using hs) t
  rw [mul_zero, add_zero, mul_one] at h
  exact h.trans (pow_le_exp (by norm_num) le_rfl hκ0 hdR t)

end LogFree

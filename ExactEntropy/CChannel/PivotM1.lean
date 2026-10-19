import ExactEntropy.CChannel.PivotAlgebra
import ExactEntropy.HaarCubic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The label `m = 1` from the pivot formula (Lemma `m1new` of the pivot note, crude quartic bound)

For `m = 1` the pivot is `π₀(M) = M₀₀` (empty block). With `PivotFacts` (Theorem `pivot`(iii)),
`ψ_{δ+ne₁}(1 + c) = E (1 + u)^n`, `u = Re (U diag(c) U†)₀₀ ∈ [−ε, ε]`. Hence
`g₁ = ∂_n ψ|₁ = E[(1+u) log(1+u)]` (derivative under the integral), and with
`(1+u) log(1+u) = u + u²/2 − u³/6 + F(u)`, `0 ≤ F(u) ≤ u⁴/(12(1−ε)) ≤ ε² u²/(12(1−ε)³)`
(`F'' (u) = u²/(1+u)`), and the Haar moments `E u = 0`, `E u² = p₂/(d(d+1))`,
`E u³ = 2p₃/(d(d+1)(d+2))` of `HaarCubic`:

* `m1P_hasDerivAt`: `HasDerivAt (fun n => ψ_{δ+ne₁}(A)) g₁ 1`, `g₁ = E[w log w]`;
* `m1P_rel`: `g₁ = κ(d−1)/(2d²) (1 + η₁)`, `|η₁| ≤ ρ₁P d c`;
* `m1P_rel_model`: the drop-in form of `M1Label.m1_rel_model` (without AX1/AX3);
* `ρ₁P_term`: `τ(d−1)ρ₁P/(2d²) ≤ τε/d² + τε²/(10d)`.

No use of `SchurFacts`, `ZetaLimit`, `CrudeAndTail`, `SmoothRegime`, `Sigma6`.
-/

open Matrix MeasureTheory Spherical HaarTwirl Filter Topology

namespace CChannel

noncomputable section

/-! ## Calculus: the quartic Taylor bound -/

/-- If `f(0) = f'(0) = 0` and `f'' ≥ 0` on `[a, ∞)` (`a ≤ 0`), then `f ≥ 0` on `[a, ∞)`. -/
theorem pm1_nonneg_of_deriv2 {a : ℝ} (ha : a ≤ 0) {f f1 f2 : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivAt f (f1 x) x) (hf1 : ∀ x, a ≤ x → HasDerivAt f1 (f2 x) x)
    (hf2 : ∀ x, a < x → 0 ≤ f2 x) (h0 : f 0 = 0) (h10 : f1 0 = 0) {x : ℝ} (hx : a ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f1 (Set.Ici a) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
      (fun y hy => (hf1 y hy).continuousAt.continuousWithinAt)
    · intro y hy; rw [interior_Ici] at hy; exact (hf1 y (le_of_lt hy)).hasDerivWithinAt
    · intro y hy; rw [interior_Ici] at hy; exact hf2 y hy
  rcases le_total 0 x with h | h
  · have hm : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun y hy => (hf y (ha.trans hy)).continuousAt.continuousWithinAt)
      · intro y hy; rw [interior_Ici] at hy; exact (hf y (ha.trans hy.le)).hasDerivWithinAt
      · intro y hy; rw [interior_Ici] at hy
        rw [← h10]
        exact hmono (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hy.le)) hy.le
    have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
    rwa [h0] at this
  · have hm : AntitoneOn f (Set.Icc x 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x 0)
        (fun y hy => (hf y (hx.trans hy.1)).continuousAt.continuousWithinAt)
      · intro y hy; rw [interior_Icc] at hy; exact (hf y (hx.trans hy.1.le)).hasDerivWithinAt
      · intro y hy; rw [interior_Icc] at hy
        rw [← h10]
        exact hmono (Set.mem_Ici.2 (hx.trans hy.1.le)) (Set.mem_Ici.2 ha) hy.2.le
    have := hm ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    rwa [h0] at this

/-- the Taylor remainder `F(u) = (1+u) log(1+u) − u − u²/2 + u³/6` -/
def pm1F (u : ℝ) : ℝ := (1 + u) * Real.log (1 + u) - u - u ^ 2 / 2 + u ^ 3 / 6

/-- `F' = log(1+u) − u + u²/2` -/
def pm1G (u : ℝ) : ℝ := Real.log (1 + u) - u + u ^ 2 / 2

theorem pm1F_hasDerivAt {u : ℝ} (hu : 0 < 1 + u) : HasDerivAt pm1F (pm1G u) u := by
  have hl : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + u)) u := by
    have := ((hasDerivAt_id u).const_add 1).log hu.ne'
    simpa using this
  have h1 : HasDerivAt (fun y => 1 + y) 1 u := by simpa using (hasDerivAt_id u).const_add 1
  have := ((h1.mul hl).sub (hasDerivAt_id u)).sub ((hasDerivAt_pow 2 u).div_const 2)
    |>.add ((hasDerivAt_pow 3 u).div_const 6)
  convert this using 1
  · funext y; simp [pm1F]
  · simp only [pm1G]
    field_simp
    ring

theorem pm1G_hasDerivAt {u : ℝ} (hu : 0 < 1 + u) : HasDerivAt pm1G (u ^ 2 / (1 + u)) u := by
  have hl : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + u)) u := by
    have := ((hasDerivAt_id u).const_add 1).log hu.ne'
    simpa using this
  have := (hl.sub (hasDerivAt_id u)).add ((hasDerivAt_pow 2 u).div_const 2)
  convert this using 1
  · funext y; simp [pm1G]
  · field_simp
    ring

/-- **quartic Taylor bound**: `0 ≤ F(u) ≤ u⁴/(12(1−e))` for `|u| ≤ e < 1` -/
theorem pm1F_bounds {e u : ℝ} (he : e < 1) (hu : |u| ≤ e) :
    0 ≤ pm1F u ∧ pm1F u ≤ u ^ 4 / (12 * (1 - e)) := by
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  have hue : -e ≤ u := (abs_le.1 hu).1
  have hpos : ∀ x, -e ≤ x → 0 < 1 + x := fun x hx => by linarith
  constructor
  · refine pm1_nonneg_of_deriv2 (a := -e) (by linarith) (f1 := pm1G) (f2 := fun x => x ^ 2 / (1 + x))
      (fun x hx => pm1F_hasDerivAt (hpos x hx)) (fun x hx => pm1G_hasDerivAt (hpos x hx))
      (fun x hx => div_nonneg (sq_nonneg _) (hpos x hx.le).le) (by simp [pm1F]) (by simp [pm1G]) hue
  · set K : ℝ := 1 / (12 * (1 - e)) with hK
    have h1e : 0 < 1 - e := by linarith
    have key : 0 ≤ K * u ^ 4 - pm1F u := by
      refine pm1_nonneg_of_deriv2 (a := -e) (by linarith) (f := fun x => K * x ^ 4 - pm1F x)
        (f1 := fun x => K * (4 * x ^ 3) - pm1G x)
        (f2 := fun x => K * (4 * (3 * x ^ 2)) - x ^ 2 / (1 + x)) ?_ ?_ ?_ (by simp [pm1F])
        (by simp [pm1G]) hue
      · intro x hx
        have := ((hasDerivAt_pow 4 x).const_mul K).sub (pm1F_hasDerivAt (hpos x hx))
        convert this using 1
      · intro x hx
        have := (((hasDerivAt_pow 3 x).const_mul 4).const_mul K).sub (pm1G_hasDerivAt (hpos x hx))
        convert this using 1
      · intro x hx
        have h1x : 0 < 1 + x := by linarith
        have hle : 1 - e ≤ 1 + x := by linarith
        have : x ^ 2 / (1 + x) ≤ x ^ 2 / (1 - e) :=
          div_le_div_of_nonneg_left (sq_nonneg _) h1e hle
        have : K * (4 * (3 * x ^ 2)) = x ^ 2 / (1 - e) := by
          rw [hK]; field_simp; ring
        linarith
    have : K * u ^ 4 = u ^ 4 / (12 * (1 - e)) := by rw [hK]; field_simp
    linarith

/-- the crude form: `0 ≤ F(u) ≤ e²/(12(1−e)³) · u²` for `|u| ≤ e < 1` -/
theorem pm1F_bounds_crude {e u : ℝ} (he : e < 1) (hu : |u| ≤ e) :
    0 ≤ pm1F u ∧ pm1F u ≤ e ^ 2 / (12 * (1 - e) ^ 3) * u ^ 2 := by
  obtain ⟨h0, h1⟩ := pm1F_bounds he hu
  refine ⟨h0, h1.trans ?_⟩
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  have h1e : 0 < 1 - e := by linarith
  have hu2 : u ^ 2 ≤ e ^ 2 := by
    rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hc : (1 - e) ^ 3 ≤ 1 - e := by
    have : (1 - e) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h4 : u ^ 4 ≤ e ^ 2 * u ^ 2 := by
    have := mul_le_mul_of_nonneg_right hu2 (sq_nonneg u)
    nlinarith
  have h3 : 0 < (1 - e) ^ 3 := by positivity
  calc u ^ 4 / (12 * (1 - e)) ≤ e ^ 2 * u ^ 2 / (12 * (1 - e)) :=
        div_le_div_of_nonneg_right h4 (by positivity)
    _ ≤ e ^ 2 * u ^ 2 / (12 * (1 - e) ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = e ^ 2 / (12 * (1 - e) ^ 3) * u ^ 2 := by ring

/-! ## The `m = 1` pivot -/

/-- for `m = 1` the pivot is the `(0,0)` entry (the block above is empty) -/
theorem pm1_schurPivot_zero {d : ℕ} (h : 0 < d) (X : Matrix (Fin d) (Fin d) ℂ) :
    schurPivot 0 h X = (X ⟨0, h⟩ ⟨0, h⟩).re := by
  simp [schurPivot, dotProduct]

/-- the label `δ + n e₁` has distinct entries for `n > 0` -/
theorem pm1_emLabel_one_injective (d : ℕ) (n : ℝ) (hn : 0 < n) :
    Function.Injective (emLabel d n 1) := by
  intro j j' h
  simp only [emLabel, staircase] at h
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hj0' : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
  by_cases hj : (j : ℕ) + 1 = 1 <;> by_cases hj' : (j' : ℕ) + 1 = 1 <;>
    simp only [hj, hj', ite_true, ite_false] at h
  · exact Fin.ext (by omega)
  · exfalso
    have : ((j : ℕ) : ℝ) = 0 := by exact_mod_cast (by omega : (j : ℕ) = 0)
    linarith
  · exfalso
    have : ((j' : ℕ) : ℝ) = 0 := by exact_mod_cast (by omega : (j' : ℕ) = 0)
    linarith
  · exact Fin.ext (by exact_mod_cast (by linarith : ((j : ℕ) : ℝ) = j'))

theorem pm1_abs_le_eps {d : ℕ} (c : Fin d → ℝ) (i : Fin d) : |c i| ≤ ε c := by
  have := norm_le_pi_norm c i
  rwa [Real.norm_eq_abs] at this

section haar

variable {k : ℕ} (c : Fin (k + 1) → ℝ)

/-- `u(U) = Re (U diag(c) U†)₀₀` -/
abbrev pm1u (U : UG (k + 1)) : ℝ := (HaarCubic.Ct c U 0 0).re

theorem pm1u_abs_le (U : UG (k + 1)) : |pm1u c U| ≤ ε c :=
  pivA_diag_re_le U c (pm1_abs_le_eps c) 0

theorem pm1u_continuous : Continuous (pm1u c) :=
  Complex.continuous_re.comp (HaarCubic.continuous_Ct_apply c 0 0)

theorem pm1_integrable_of_continuous {f : UG (k + 1) → ℝ} (hf : Continuous f) :
    Integrable f (haarU (d := k + 1)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem pm1_pivot_eq (U : UG (k + 1)) :
    schurPivot 0 (Nat.succ_pos k) (cj U (diagonal fun i => ((1 + c i : ℝ) : ℂ))) = 1 + pm1u c U := by
  rw [pm1_schurPivot_zero, pivA_cj_one_add]
  simp [pm1u, HaarCubic.Ct, HaarCubic.Dm, pivCt]

/-- **Theorem pivot(iii) at `m = 1`**: `ψ_{δ+ne₁}(1 + c) = E (1 + u)^n` for `0 < n < 2` -/
theorem pm1_psi_eq (P : PivotFacts (k + 1)) (hinj : Function.Injective c) (hε : ε c ≤ 1 / 33)
    {n : ℝ} (hn0 : 0 < n) (hn2 : n < 2) :
    psi (emLabel (k + 1) n 1) (fun i => 1 + c i) = ∫ U, (1 + pm1u c U) ^ n ∂haarU := by
  have hy : ∀ i, |(1 + c i) - 1| ≤ 1 / 3 := fun i => by
    rw [add_sub_cancel_left]; linarith [pm1_abs_le_eps c i]
  have hyinj : Function.Injective fun i => 1 + c i := fun i j h => hinj (by simpa using h)
  rw [P.psi_emLabel _ hy hyinj 1 le_rfl (by omega) n hn0 hn2 (pm1_emLabel_one_injective _ n hn0)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only
  rw [← pm1_pivot_eq c U]

variable {c}

theorem pm1_w_mem (hε : ε c ≤ 1 / 33) (U : UG (k + 1)) :
    32 / 33 ≤ 1 + pm1u c U ∧ 1 + pm1u c U ≤ 34 / 33 := by
  have := abs_le.1 ((pm1u_abs_le c U).trans hε)
  constructor <;> linarith [this.1, this.2]

/-- derivative under the integral: `∂_n E(1+u)^n |₁ = E[(1+u) log(1+u)]` -/
theorem pm1_hasDerivAt_integral (hε : ε c ≤ 1 / 33) :
    HasDerivAt (fun n : ℝ => ∫ U, (1 + pm1u c U) ^ n ∂haarU)
      (∫ U, (1 + pm1u c U) * Real.log (1 + pm1u c U) ∂haarU) 1 := by
  have hw := pm1_w_mem hε
  have hwpos : ∀ U, 0 < 1 + pm1u c U := fun U => by linarith [(hw U).1]
  have hwc : Continuous fun U => 1 + pm1u c U := continuous_const.add (pm1u_continuous c)
  have hFc : ∀ n : ℝ, Continuous fun U => (1 + pm1u c U) ^ n := fun n =>
    hwc.rpow_const fun U => Or.inl (hwpos U).ne'
  have hF'c : ∀ n : ℝ, Continuous fun U => (1 + pm1u c U) ^ n * Real.log (1 + pm1u c U) :=
    fun n => (hFc n).mul (hwc.log fun U => (hwpos U).ne')
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarU (d := k + 1))
    (F := fun (n : ℝ) U => (1 + pm1u c U) ^ n)
    (F' := fun (n : ℝ) U => (1 + pm1u c U) ^ n * Real.log (1 + pm1u c U))
    (x₀ := 1) (bound := fun _ => 2) (s := Set.Ioo (1 / 2) (3 / 2))
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun n => (hFc n).aestronglyMeasurable)
    (pm1_integrable_of_continuous (hFc 1)) (hF'c 1).aestronglyMeasurable
    (ae_of_all _ fun U x hx => ?_) (integrable_const _)
    (ae_of_all _ fun U x _ => Real.hasStrictDerivAt_const_rpow (hwpos U) x |>.hasDerivAt)
  · have h := key.2
    simp only [Real.rpow_one] at h
    exact h
  · obtain ⟨h1, h2⟩ := hw U
    have hwp := hwpos U
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hpow : (1 + pm1u c U) ^ x ≤ 2 := by
      rcases le_total (1 + pm1u c U) 1 with h | h
      · exact (Real.rpow_le_one hwp.le h hx0).trans (by norm_num)
      · calc (1 + pm1u c U) ^ x ≤ (1 + pm1u c U) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h (by linarith [hx.2])
          _ = (1 + pm1u c U) ^ 2 := by norm_cast
          _ ≤ 2 := by nlinarith
    have hlog : |Real.log (1 + pm1u c U)| ≤ 1 := by
      have a1 := Real.log_le_sub_one_of_pos hwp
      have a2 := Real.one_sub_inv_le_log_of_pos hwp
      have : (1 + pm1u c U)⁻¹ ≤ 33 / 32 := by
        rw [inv_le_comm₀ hwp (by norm_num)]; linarith
      rw [abs_le]; constructor <;> linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hwp.le _)]
    calc (1 + pm1u c U) ^ x * |Real.log (1 + pm1u c U)| ≤ 2 * 1 :=
          mul_le_mul hpow hlog (abs_nonneg _) (by norm_num)
      _ = 2 := by norm_num

end haar

/-! ## `ρ₁P` and the relation -/

/-- the pivot-route `ρ₁` (crude quartic bound `u⁴ ≤ ε²u²`) -/
noncomputable def ρ₁P (d : ℕ) (c : Fin d → ℝ) : ℝ :=
  2 * (|p c 3| / p c 2) / (3 * (d + 2)) + ε c ^ 2 / (6 * (1 - ε c) ^ 3)

/-- `κ(d−1)/(2d²) = p₂/(2d(d+1))` -/
theorem pm1_kappa_form {d : ℕ} (hd : 2 ≤ d) (c : Fin d → ℝ) :
    κ d c * ((d : ℝ) - 1) / (2 * (d : ℝ) ^ 2) = p c 2 / (2 * d * ((d : ℝ) + 1)) := by
  unfold κ
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : (d : ℝ) - 1 ≠ 0 := by intro h; linarith
  have hd3 : (d : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (d : ℝ) ^ 2 - 1 = ((d : ℝ) - 1) * ((d : ℝ) + 1) := by ring
    rw [this]; exact mul_ne_zero hd2 hd1
  field_simp
  ring

/-- **Lemma m1new (crude form)**: `g₁ = E[(1+u) log(1+u)] = κ(d−1)/(2d²)(1+η₁)`, `|η₁| ≤ ρ₁P` -/
theorem m1P_rel {k : ℕ} (hd : 3 ≤ k + 1) (c : Fin (k + 1) → ℝ) (hc0 : ∑ i, c i = 0)
    (hε : ε c ≤ 1 / 33) (hp2 : 0 < p c 2) :
    ∃ η₁ : ℝ, ∫ U, (1 + pm1u c U) * Real.log (1 + pm1u c U) ∂haarU
        = κ (k + 1) c * (((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) * (1 + η₁)
      ∧ |η₁| ≤ ρ₁P (k + 1) c := by
  set d : ℝ := ((k + 1 : ℕ) : ℝ) with hdd
  have hd' : (3 : ℝ) ≤ d := by rw [hdd]; exact_mod_cast hd
  have hε1 : ε c < 1 := by linarith
  have hε0 : 0 ≤ ε c := norm_nonneg c
  set A : ℝ := κ (k + 1) c * (d - 1) / (2 * d ^ 2) with hA
  have hAeq : A = p c 2 / (2 * d * ((d : ℝ) + 1)) := pm1_kappa_form (by omega) c
  have hApos : 0 < A := by rw [hAeq]; positivity
  -- moments
  have hc1 : Continuous (pm1u c) := pm1u_continuous c
  have hE1 : ∫ U, pm1u c U ∂haarU = 0 := HaarCubic.E_diag hc0 0
  have hE2 : ∫ U, pm1u c U ^ 2 ∂haarU = 2 * A := by
    rw [HaarCubic.E_diag_sq hc0 (by omega) 0, hAeq, hdd]
    field_simp
  have hE3 : ∫ U, pm1u c U ^ 3 ∂haarU = 2 * p c 3 / ((d : ℝ) * (d + 1) * (d + 2)) :=
    HaarCubic.E_diag_cube hc0 hd 0
  -- remainder
  set K : ℝ := ε c ^ 2 / (12 * (1 - ε c) ^ 3) with hK
  have hFb : ∀ U, 0 ≤ pm1F (pm1u c U) ∧ pm1F (pm1u c U) ≤ K * pm1u c U ^ 2 := fun U =>
    pm1F_bounds_crude hε1 (pm1u_abs_le c U)
  have hFc : Continuous fun U => pm1F (pm1u c U) := by
    unfold pm1F
    have hw : Continuous fun U => 1 + pm1u c U := continuous_const.add hc1
    have hwpos : ∀ U, 1 + pm1u c U ≠ 0 := fun U => by
      have := abs_le.1 ((pm1u_abs_le c U).trans hε); linarith [this.1]
    exact (((hw.mul (hw.log hwpos)).sub hc1).sub ((hc1.pow 2).div_const 2)).add
      ((hc1.pow 3).div_const 6)
  set B : ℝ := ∫ U, pm1F (pm1u c U) ∂haarU with hB
  have hB0 : 0 ≤ B := integral_nonneg fun U => (hFb U).1
  have hB1 : B ≤ K * (2 * A) := by
    rw [← hE2, ← integral_const_mul]
    exact integral_mono (pm1_integrable_of_continuous hFc)
      (pm1_integrable_of_continuous (continuous_const.mul (hc1.pow 2))) fun U => (hFb U).2
  -- decomposition of g₁
  have hg : ∫ U, (1 + pm1u c U) * Real.log (1 + pm1u c U) ∂haarU
      = A - p c 3 / (3 * d * (d + 1) * (d + 2)) + B := by
    have hpt : ∀ U, (1 + pm1u c U) * Real.log (1 + pm1u c U)
        = pm1u c U + (1 / 2) * pm1u c U ^ 2 - (1 / 6) * pm1u c U ^ 3 + pm1F (pm1u c U) := by
      intro U; simp only [pm1F]; ring
    simp_rw [hpt]
    have i1 : Integrable (fun U => pm1u c U) haarU := pm1_integrable_of_continuous hc1
    have i2 : Integrable (fun U => (1 / 2 : ℝ) * pm1u c U ^ 2) haarU :=
      pm1_integrable_of_continuous (continuous_const.mul (hc1.pow 2))
    have i3 : Integrable (fun U => (1 / 6 : ℝ) * pm1u c U ^ 3) haarU :=
      pm1_integrable_of_continuous (continuous_const.mul (hc1.pow 3))
    have i4 := pm1_integrable_of_continuous hFc
    have i12 : Integrable (fun U => pm1u c U + (1 / 2 : ℝ) * pm1u c U ^ 2) haarU := i1.add i2
    have i123 : Integrable (fun U => pm1u c U + (1 / 2 : ℝ) * pm1u c U ^ 2
        - (1 / 6 : ℝ) * pm1u c U ^ 3) haarU := i12.sub i3
    rw [integral_add i123 i4, integral_sub i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, hE1, hE2, hE3, ← hB]
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨(-(p c 3 / (3 * d * (d + 1) * (d + 2))) + B) / A, ?_, ?_⟩
  · rw [hg]
    field_simp
    ring
  · unfold ρ₁P
    rw [← hdd]
    have ht1 : -(p c 3 / (3 * d * (d + 1) * (d + 2))) / A = -(2 * (p c 3 / p c 2) / (3 * (d + 2))) := by
      rw [hAeq]
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      field_simp
    rw [add_div, ht1]
    have hBA : B / A ≤ ε c ^ 2 / (6 * (1 - ε c) ^ 3) := by
      rw [div_le_iff₀ hApos]
      calc B ≤ K * (2 * A) := hB1
        _ = ε c ^ 2 / (6 * (1 - ε c) ^ 3) * A := by
          rw [hK]; have : (1 - ε c) ^ 3 ≠ 0 := by positivity
          field_simp; ring
    have hBA0 : 0 ≤ B / A := div_nonneg hB0 hApos.le
    have habs : |-(2 * (p c 3 / p c 2) / (3 * (d + 2)))| = 2 * (|p c 3| / p c 2) / (3 * (d + 2)) := by
      rw [abs_neg, abs_div, abs_mul, abs_div, abs_of_pos hp2, abs_of_pos (by positivity : (0 : ℝ) < 3 * (d + 2)),
        abs_two]
    calc |-(2 * (p c 3 / p c 2) / (3 * (d + 2))) + B / A|
        ≤ |-(2 * (p c 3 / p c 2) / (3 * (d + 2)))| + |B / A| := abs_add_le _ _
      _ ≤ _ := by rw [habs, abs_of_nonneg hBA0]; linarith


/-! ## How `ρ₁P` enters Theorem 2 -/

theorem pm1_abs_p3_le {d : ℕ} (c : Fin d → ℝ) : |p c 3| ≤ ε c * p c 2 := by
  unfold p
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_pow, pow_succ, mul_comm, sq_abs]
  exact mul_le_mul_of_nonneg_right (pm1_abs_le_eps c i) (sq_nonneg _)

/-- `τ(d−1)ρ₁P/(2d²) ≤ τε/d² + τε²/(10d)` (for `ε ≤ 1/33`; `d ≥ 1` suffices) -/
theorem ρ₁P_term {d : ℕ} (hd : 1 ≤ d) (c : Fin d → ℝ) (hε : ε c ≤ 1 / 33) (hp2 : 0 < p c 2)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    τ * ((d : ℝ) - 1) * ρ₁P d c / (2 * (d : ℝ) ^ 2) ≤ τ * ε c / (d : ℝ) ^ 2 + τ * ε c ^ 2 / (10 * d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hε0 : 0 ≤ ε c := norm_nonneg c
  set e := ε c with he
  set q : ℝ := |p c 3| / p c 2 with hq
  have hq0 : 0 ≤ q := div_nonneg (abs_nonneg _) hp2.le
  have hqe : q ≤ e := by rw [hq, div_le_iff₀ hp2]; exact pm1_abs_p3_le c
  set a : ℝ := 2 * q / (3 * (d + 2)) with ha
  set X : ℝ := e ^ 2 / (6 * (1 - e) ^ 3) with hX
  have hρ : ρ₁P d c = a + X := rfl
  have ha0 : 0 ≤ a := by positivity
  have hda : ((d : ℝ) - 1) * a ≤ 2 * e := by
    have : ((d : ℝ) - 1) * a ≤ 2 * q := by
      rw [ha, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have h1e : (32 / 33 : ℝ) ≤ 1 - e := by linarith
  have hX5 : X ≤ e ^ 2 / 5 := by
    rw [hX]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    have : (32 / 33 : ℝ) ^ 3 ≤ (1 - e) ^ 3 := pow_le_pow_left₀ (by norm_num) h1e 3
    nlinarith
  have hX0 : 0 ≤ X := by rw [hX]; have : 0 < 1 - e := by linarith
                         positivity
  rw [hρ]
  have hd0 : (0 : ℝ) < d := by linarith
  have e1 : τ * ((d : ℝ) - 1) * (a + X) / (2 * (d : ℝ) ^ 2)
      = τ * (((d : ℝ) - 1) * a) / (2 * (d : ℝ) ^ 2) + τ * (((d : ℝ) - 1) * X) / (2 * (d : ℝ) ^ 2) := by
    ring
  rw [e1]
  have t1 : τ * (((d : ℝ) - 1) * a) / (2 * (d : ℝ) ^ 2) ≤ τ * e / (d : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hda hτ
    nlinarith [sq_nonneg (d : ℝ)]
  have t2 : τ * (((d : ℝ) - 1) * X) / (2 * (d : ℝ) ^ 2) ≤ τ * e ^ 2 / (10 * d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((d : ℝ) - 1) * X ≤ d * (e ^ 2 / 5) :=
      mul_le_mul (by linarith) hX5 hX0 hd0.le
    have h2 := mul_le_mul_of_nonneg_left h1 hτ
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 10 * d)
    nlinarith
  linarith

end

end CChannel

#print axioms CChannel.pm1F_bounds
#print axioms CChannel.m1P_rel
#print axioms CChannel.ρ₁P_term

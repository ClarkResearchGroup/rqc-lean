import ExactEntropy.CChannel.PivotAlgebra
import ExactEntropy.HaarCubic
import ExactEntropy.ChebSplit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Proposition `relnew` of `exact_entropy_pivot.tex` (the per-step eigenvalue via the pivot formula)

With `y` the spectrum (`c = y − 1`, `Σ c = 0`, `ε = ‖c‖ ≤ 1/33`) and `2 ≤ m ≤ d`:

* `zetaP y m := E_U π_{m−1}(U diag(y) U†)` (0-indexed Cholesky pivot, Haar measure on `U(d)`);
* `pivot_tendsto`, `pivot_tendsto_shift`: `ψ_{δ+ne_m}(y) → zetaP y m` as `n → 1`, `n ≠ 1`
  (Theorem `pivot`(ii): `PivotFacts` at `n ∈ (0,2) \ {1}` and dominated convergence, `π ∈ [1/2, 2]`);
* `pivot_rel`: `zetaP y m − 1 = −(κ(m−1)/d)(1 + η')`, `|η'| ≤ ρmP d m c` with
  `ρmP = |p₃|/p₂ · σ_m + ε²/(1−ε)`, `σ_m = (d(m−1)−2)/(d²−4)` (integrate Lemma `schur`(ii),
  `E C̃_kk = 0`, `E|b|² = κ(m−1)/d`, `E b†C'b = E₃`, `0 ≤ E R ≤ ε²/(1−ε) E|b|²`);
* `pivot_rel_log`: the log form; `ρmP_le`, `κρP_le_half`: the scalar bounds.

No dependence on `SchurFacts`-based files (`ZetaLimit`, `PerStepRel`, `CrudeAndTail`, `SmoothRegime`, …):
small helper lemmas are copied here with the prefix `pivR_`.
-/

open Matrix MeasureTheory Spherical Filter Topology

namespace CChannel

noncomputable section

/-! ## Local scalar helpers (copies, to avoid importing the AX1/AX3 files) -/

theorem pivR_abs_le_eps {d : ℕ} (c : Fin d → ℝ) (i : Fin d) : |c i| ≤ ε c := by
  have := norm_le_pi_norm c i
  rwa [Real.norm_eq_abs] at this

theorem pivR_eps_nonneg {d : ℕ} (c : Fin d → ℝ) : 0 ≤ ε c := norm_nonneg c

theorem pivR_p2_nonneg {d : ℕ} (c : Fin d → ℝ) : 0 ≤ p c 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pivR_p2_le {d : ℕ} (c : Fin d → ℝ) : p c 2 ≤ d * ε c ^ 2 := by
  unfold p
  calc ∑ i, c i ^ 2 ≤ ∑ _i : Fin d, ε c ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (pivR_abs_le_eps c i) 2
    _ = d * ε c ^ 2 := by simp

theorem pivR_abs_p3_le {d : ℕ} (c : Fin d → ℝ) : |p c 3| ≤ ε c * p c 2 := by
  unfold p
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_pow, pow_succ, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (pivR_abs_le_eps c i) (sq_nonneg _)

theorem pivR_κ_pos {d : ℕ} (hd : 2 ≤ d) (c : Fin d → ℝ) (hp2 : 0 < p c 2) : 0 < κ d c := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold κ
  apply div_pos (mul_pos (by linarith) hp2)
  nlinarith

/-- `κ ≤ 2 ε²` for `d ≥ 2` -/
theorem pivR_κ_le_two {d : ℕ} (hd : 2 ≤ d) (c : Fin d → ℝ) : κ d c ≤ 2 * ε c ^ 2 := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp2le := pivR_p2_le c
  have hesq : (0 : ℝ) ≤ ε c ^ 2 := sq_nonneg _
  have hd21 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  unfold κ
  rw [div_le_iff₀ hd21]
  nlinarith [mul_le_mul_of_nonneg_left hp2le (by linarith : (0 : ℝ) ≤ (d : ℝ)),
    mul_nonneg hesq (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 2)]

/-- `κ ≤ 1.004 ε²` for `d ≥ 16` (copy of `MeanSimple.κ_le_eps`) -/
theorem pivR_κ_le_eps {d : ℕ} (hd : 16 ≤ d) (c : Fin d → ℝ) : κ d c ≤ 1.004 * ε c ^ 2 := by
  have hd' : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp2le := pivR_p2_le c
  have hesq : (0 : ℝ) ≤ ε c ^ 2 := sq_nonneg _
  have hd256 : (256 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [sq_nonneg ((d : ℝ) - 16)]
  have hd21 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hfactor : (0 : ℝ) ≤ 0.004 * (d : ℝ) ^ 2 - 1.004 := by linarith
  unfold κ
  rw [div_le_iff₀ hd21]
  nlinarith [mul_le_mul_of_nonneg_left hp2le (by linarith : (0 : ℝ) ≤ (d : ℝ)),
    mul_nonneg hesq hfactor]

/-- `δ + n e_m` has distinct entries for `0 < n < 2`, `n ≠ 1` (copy of `zetaLimit_emLabel_injective`) -/
theorem pivR_emLabel_injective (d : ℕ) (n : ℝ) (m : ℕ) (hn0 : 0 < n) (hn2 : n < 2)
    (hn1 : n ≠ 1) : Function.Injective (emLabel d n m) := by
  intro j j' h
  simp only [emLabel, staircase] at h
  by_cases hj : (j : ℕ) + 1 = m
  · by_cases hj' : (j' : ℕ) + 1 = m
    · exact Fin.ext (by omega)
    · exfalso
      rw [ite_eq_left hj, ite_eq_right hj'] at h
      have hlt : (j' : ℕ) < j := by
        have : ((j' : ℕ) : ℝ) < j := by linarith
        exact_mod_cast this
      have hlt2 : (j : ℕ) < j' + 2 := by
        have : ((j : ℕ) : ℝ) < (j' : ℕ) + 2 := by linarith
        exact_mod_cast this
      have hjj : ((j : ℕ) : ℝ) = ((j' : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : (j : ℕ) = j' + 1)
      exact hn1 (by linarith)
  · by_cases hj' : (j' : ℕ) + 1 = m
    · exfalso
      rw [ite_eq_right hj, ite_eq_left hj'] at h
      have hlt : (j : ℕ) < j' := by
        have : ((j : ℕ) : ℝ) < j' := by linarith
        exact_mod_cast this
      have hlt2 : (j' : ℕ) < j + 2 := by
        have : ((j' : ℕ) : ℝ) < (j : ℕ) + 2 := by linarith
        exact_mod_cast this
      have hjj : ((j' : ℕ) : ℝ) = ((j : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : (j' : ℕ) = j + 1)
      exact hn1 (by linarith)
    · rw [ite_eq_right hj, ite_eq_right hj'] at h
      exact Fin.ext (by exact_mod_cast (by linarith : ((j : ℕ) : ℝ) = j'))

/-! ## The pivot mean `ζ_m` -/

/-- `ζ_m = E_U π_{m−1}(U diag(y) U†)` (paper's `m` 1-indexed; `0` when `m − 1 ≥ d`) -/
def zetaP {d : ℕ} (y : Fin d → ℝ) (m : ℕ) : ℝ :=
  if h : m - 1 < d then
    ∫ U, schurPivot (m - 1) h (HaarTwirl.cj U (diagonal fun i => (y i : ℂ))) ∂HaarTwirl.haarU
  else 0

theorem zetaP_eq {d : ℕ} (y : Fin d → ℝ) (m : ℕ) (h : m - 1 < d) :
    zetaP y m =
      ∫ U, schurPivot (m - 1) h (HaarTwirl.cj U (diagonal fun i => (y i : ℂ))) ∂HaarTwirl.haarU :=
  by simp only [zetaP, h, dite_true]

theorem pivR_diag_y {d : ℕ} (y : Fin d → ℝ) :
    (diagonal fun i => (y i : ℂ)) = diagonal fun i => ((1 + (y i - 1) : ℝ) : ℂ) := by
  congr 1
  funext i
  congr 1
  ring

/-- `zetaP` in the `1 + C̃` form -/
theorem zetaP_eq_one_add {d : ℕ} (y : Fin d → ℝ) (m : ℕ) (h : m - 1 < d) :
    zetaP y m = ∫ U, schurPivot (m - 1) h (1 + pivCt U (fun i => y i - 1)) ∂HaarTwirl.haarU := by
  rw [zetaP_eq y m h, pivR_diag_y]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only
  rw [pivA_cj_one_add]

theorem pivR_integrable_of_continuous {d : ℕ} {f : HaarTwirl.UG d → ℝ} (hf : Continuous f) :
    Integrable f HaarTwirl.haarU :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## Target 1: the confluent limit -/

variable {d : ℕ}

/-- **Theorem pivot (ii)**: `ψ_{δ+ne_m}(y) → ζ_m = E π_{m−1}(U diag(y) U†)` as `n → 1`, `n ≠ 1` -/
theorem pivot_tendsto (P : PivotFacts d) (y : Fin d → ℝ) (hinj : Function.Injective y)
    (hε : ε (fun i => y i - 1) ≤ 1 / 33) (m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d) :
    Tendsto (fun n : ℝ => psi (emLabel d n m) y) (𝓝[≠] 1) (𝓝 (zetaP y m)) := by
  have hk : m - 1 < d := by omega
  have hεc := pivR_abs_le_eps (fun i => y i - 1)
  have hε0 := pivR_eps_nonneg (fun i => y i - 1)
  have hy3 : ∀ i, |y i - 1| ≤ 1 / 3 := fun i => (hεc i).trans (by linarith)
  set π : HaarTwirl.UG d → ℝ :=
    fun U => schurPivot (m - 1) hk (HaarTwirl.cj U (diagonal fun i => (y i : ℂ))) with hπ
  have hbd : ∀ U, 1 / 2 ≤ π U ∧ π U ≤ 2 := by
    intro U
    have := pivA_schurPivot_mem_y U (fun i => y i - 1) hεc (by linarith) (m - 1) hk
    rw [← pivR_diag_y] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hcont : Continuous π := by
    have := pivA_continuous_schurPivot (fun i => y i - 1) hεc (by linarith) (m - 1) hk
    rw [← pivR_diag_y] at this
    exact this
  have hmem : Set.Ioo (0 : ℝ) 2 ∈ 𝓝[≠] (1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hT : Tendsto (fun n : ℝ => ∫ U, π U ^ n ∂HaarTwirl.haarU) (𝓝[≠] 1)
      (𝓝 (∫ U, π U ∂HaarTwirl.haarU)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 4) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun n =>
        (hcont.rpow_const fun U => Or.inl (by linarith [(hbd U).1])).aestronglyMeasurable
    · filter_upwards [hmem] with n hn
      refine Eventually.of_forall fun U => ?_
      have h0 : 0 ≤ π U := by linarith [(hbd U).1]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
      calc π U ^ n ≤ 2 ^ n := Real.rpow_le_rpow h0 (hbd U).2 hn.1.le
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hn.2.le
        _ = 4 := by norm_num
    · refine Eventually.of_forall fun U => ?_
      have h := (tendsto_const_nhds (x := π U)).rpow (tendsto_id (x := 𝓝 (1 : ℝ)))
        (Or.inr one_pos)
      rw [Real.rpow_one] at h
      exact h.mono_left nhdsWithin_le_nhds
  rw [zetaP_eq y m hk]
  refine hT.congr' ?_
  filter_upwards [hmem, self_mem_nhdsWithin] with n hn hn1
  have hn1' : n ≠ 1 := hn1
  rw [P.psi_emLabel y hy3 hinj m hm hmd n hn.1 hn.2 (pivR_emLabel_injective d n m hn.1 hn.2 hn1')]

/-- the same in the `shift (staircase d) n j` form consumed by `Spherical.ED` -/
theorem pivot_tendsto_shift (P : PivotFacts d) (y : Fin d → ℝ) (hinj : Function.Injective y)
    (hε : ε (fun i => y i - 1) ≤ 1 / 33) (j : Fin d) :
    Tendsto (fun n : ℝ => psi (shift (staircase d) n j) y) (𝓝[≠] 1)
      (𝓝 (zetaP y ((j : ℕ) + 1))) := by
  have hjd : (j : ℕ) < d := j.isLt
  have h := pivot_tendsto P y hinj hε ((j : ℕ) + 1) (by omega) (by omega)
  have heq : (fun n : ℝ => psi (emLabel d n ((j : ℕ) + 1)) y)
      = fun n : ℝ => psi (shift (staircase d) n j) y := by
    funext n
    rw [emLabel_eq_shift d n ((j : ℕ) + 1) (by omega) (by omega)]
    have hj' : (⟨(j : ℕ) + 1 - 1, by omega⟩ : Fin d) = j :=
      Fin.ext (by show (j : ℕ) + 1 - 1 = j; omega)
    rw [hj']
  rwa [heq] at h

/-! ## Target 2: Proposition relnew -/

/-- `ρ_m = |p₃|/p₂ · (d(m−1)−2)/(d²−4) + ε²/(1−ε)` (eq:rhonew) -/
def ρmP (d m : ℕ) (c : Fin d → ℝ) : ℝ :=
  |p c 3| / p c 2 * ((d * ((m : ℝ) - 1) - 2) / ((d : ℝ) ^ 2 - 4)) + ε c ^ 2 / (1 - ε c)

/-- the integrated identity with the remainder `G = −E R ∈ [−ε²/(1−ε) E|b|², 0]` -/
theorem pivR_integrated (c : Fin d → ℝ) (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) (hε : ε c ≤ 1 / 33)
    (k : ℕ) (hk : k < d) :
    ∃ G : ℝ, -(ε c ^ 2 / (1 - ε c)) * (k * p c 2 / ((d : ℝ) ^ 2 - 1)) ≤ G ∧ G ≤ 0 ∧
      (∫ U, schurPivot k hk (1 + pivCt U c) ∂HaarTwirl.haarU) - 1 =
        -(k * p c 2 / ((d : ℝ) ^ 2 - 1))
          + k * (d * k - 2) * p c 3 / (((d : ℝ) - 2) * (d - 1) * (d + 1) * (d + 2)) + G := by
  have hεc := pivR_abs_le_eps c
  have hε0 := pivR_eps_nonneg c
  have hε1 : ε c < 1 := by linarith
  set K := ε c ^ 2 / (1 - ε c) with hK
  have hK0 : 0 ≤ K := div_nonneg (sq_nonneg _) (by linarith)
  -- the pieces
  set π : HaarTwirl.UG d → ℝ := fun U => schurPivot k hk (1 + pivCt U c) with hπ
  set a : HaarTwirl.UG d → ℝ := fun U => (pivCt U c ⟨k, hk⟩ ⟨k, hk⟩).re with ha
  set B : HaarTwirl.UG d → ℝ := fun U => ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2 with hB
  set Q : HaarTwirl.UG d → ℝ := fun U => (star (colAbove k hk (pivCt U c)) ⬝ᵥ
      topLeft k hk.le (pivCt U c) *ᵥ colAbove k hk (pivCt U c)).re with hQ
  -- integrability
  have hM : Continuous fun U : HaarTwirl.UG d => pivCt U c :=
    HaarTwirl.continuous_conj _
  have hπi : Integrable π HaarTwirl.haarU := by
    have := pivA_integrable_schurPivot c hεc hε1 k hk
    simp only [pivA_cj_one_add] at this
    exact this
  have hai : Integrable a HaarTwirl.haarU :=
    pivR_integrable_of_continuous (Complex.continuous_re.comp (hM.matrix_elem _ _))
  have hb : Continuous fun U : HaarTwirl.UG d => colAbove k hk (pivCt U c) :=
    continuous_pi fun i => hM.matrix_elem _ _
  have hBi : Integrable B HaarTwirl.haarU :=
    pivR_integrable_of_continuous (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hb).norm.pow 2)
  have hT : Continuous fun U : HaarTwirl.UG d => topLeft k hk.le (pivCt U c) :=
    continuous_matrix fun i j => hM.matrix_elem _ _
  have hQi : Integrable Q HaarTwirl.haarU :=
    pivR_integrable_of_continuous
      (Complex.continuous_re.comp (hb.star.dotProduct (hT.matrix_mulVec hb)))
  -- the integrals
  have Ea : ∫ U, a U ∂HaarTwirl.haarU = 0 := HaarCubic.E_diag hc0 ⟨k, hk⟩
  have EB : ∫ U, B U ∂HaarTwirl.haarU = k * p c 2 / ((d : ℝ) ^ 2 - 1) :=
    HaarCubic.E_colAbove_normSq hc0 k hk
  have EQ : ∫ U, Q U ∂HaarTwirl.haarU
      = k * (d * k - 2) * p c 3 / (((d : ℝ) - 2) * (d - 1) * (d + 1) * (d + 2)) :=
    HaarCubic.E_bCb hc0 hd k hk
  -- the pointwise remainder
  set g : HaarTwirl.UG d → ℝ := fun U => π U - 1 - (a U - B U + Q U) with hg
  have hgi : Integrable g HaarTwirl.haarU :=
    (hπi.sub (integrable_const 1)).sub ((hai.sub hBi).add hQi)
  have hgb : ∀ U, -K * B U ≤ g U ∧ g U ≤ 0 := by
    intro U
    have hid := pivA_pivot_identity U c hεc hε1 k hk
    obtain ⟨hR0, hR1⟩ := pivA_R_bounds U c hεc hε1 k hk
    simp only [hg, hπ, ha, hB, hQ]
    constructor <;> linarith
  have hint : ∫ U, g U ∂HaarTwirl.haarU
      = (∫ U, π U ∂HaarTwirl.haarU) - 1 - ((∫ U, a U ∂HaarTwirl.haarU) - ∫ U, B U ∂HaarTwirl.haarU
          + ∫ U, Q U ∂HaarTwirl.haarU) := by
    have h1 : Integrable (fun U => π U - 1) HaarTwirl.haarU := hπi.sub (integrable_const 1)
    have h2 : Integrable (fun U => a U - B U) HaarTwirl.haarU := hai.sub hBi
    have h3 : Integrable (fun U => a U - B U + Q U) HaarTwirl.haarU := h2.add hQi
    simp only [hg]
    rw [integral_sub h1 h3, integral_sub hπi (integrable_const 1), integral_add h2 hQi,
      integral_sub hai hBi, integral_const]
    simp
  refine ⟨∫ U, g U ∂HaarTwirl.haarU, ?_, ?_, ?_⟩
  · have := integral_mono (hBi.const_mul (-K)) hgi (fun U => (hgb U).1)
    rw [integral_const_mul, EB] at this
    exact this
  · exact integral_nonpos fun U => (hgb U).2
  · rw [hint, Ea, EB, EQ]
    ring

/-- **Proposition relnew, (eq:relnew)/(eq:rhonew).** `ζ_m − 1 = −(κ(m−1)/d)(1 + η')`, `|η'| ≤ ρ_m` -/
theorem pivot_rel (y : Fin d → ℝ) (hd : 3 ≤ d) (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d)
    (hc0 : ∑ i, (y i - 1) = 0) (hp2 : 0 < p (fun i => y i - 1) 2)
    (hε : ε (fun i => y i - 1) ≤ 1 / 33) :
    ∃ η' : ℝ, |η'| ≤ ρmP d m (fun i => y i - 1) ∧
      zetaP y m - 1 = -(κ d (fun i => y i - 1) * ((m : ℝ) - 1) / d) * (1 + η') := by
  have hk : m - 1 < d := by omega
  obtain ⟨G, hG1, hG2, hI⟩ := pivR_integrated (fun i => y i - 1) hc0 hd hε (m - 1) hk
  rw [← zetaP_eq_one_add y m hk] at hI
  set c : Fin d → ℝ := fun i => y i - 1 with hc
  have hε0 := pivR_eps_nonneg c
  have hmc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hmc] at hG1 hI
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd0 : (0 : ℝ) < d := by linarith
  have hd21 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hd24 : (0 : ℝ) < (d : ℝ) ^ 2 - 4 := by nlinarith
  set A := κ d c * ((m : ℝ) - 1) / d with hA
  have hAeq : A = ((m : ℝ) - 1) * p c 2 / ((d : ℝ) ^ 2 - 1) := by
    rw [hA]; unfold κ; field_simp
  have hApos : 0 < A := by
    rw [hAeq]; apply div_pos (mul_pos (by linarith) hp2) hd21
  set σ := ((d : ℝ) * ((m : ℝ) - 1) - 2) / ((d : ℝ) ^ 2 - 4) with hσ
  have hσ0 : 0 ≤ σ := div_nonneg (by nlinarith) hd24.le
  set s := p c 3 / p c 2 * σ with hs
  have hE3 : ((m : ℝ) - 1) * (d * ((m : ℝ) - 1) - 2) * p c 3
      / (((d : ℝ) - 2) * (d - 1) * (d + 1) * (d + 2)) = A * s := by
    rw [hAeq, hs, hσ]
    have h1 : (d : ℝ) - 2 ≠ 0 := by linarith
    have h2 : (d : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (d : ℝ) + 1 ≠ 0 := by linarith
    have h4 : (d : ℝ) + 2 ≠ 0 := by linarith
    have h5 : (d : ℝ) ^ 2 - 1 ≠ 0 := hd21.ne'
    have h6 : (d : ℝ) ^ 2 - 4 ≠ 0 := hd24.ne'
    field_simp
    ring
  rw [← hAeq] at hG1
  rw [hE3, ← hAeq] at hI
  refine ⟨-s - G / A, ?_, ?_⟩
  · have hsabs : |s| = |p c 3| / p c 2 * σ := by
      rw [hs, abs_mul, abs_div, abs_of_pos hp2, abs_of_nonneg hσ0]
    have hGA : |G / A| ≤ ε c ^ 2 / (1 - ε c) := by
      rw [abs_div, abs_of_pos hApos, div_le_iff₀ hApos, abs_of_nonpos hG2]
      linarith
    have := abs_sub (-s) (G / A)
    rw [abs_neg] at this
    unfold ρmP
    rw [← hσ]
    linarith
  · rw [hI]
    field_simp
    ring

/-- **Proposition relnew, (eq:lognew).** If moreover `κ(1 + ρ_m) ≤ 1/2`, then `ζ_m > 0` and
`log ζ_m = −(κ(m−1)/d)(1 + η)` with `|η| ≤ ρ_m + κ(1 + ρ_m)²`. -/
theorem pivot_rel_log (y : Fin d → ℝ) (hd : 3 ≤ d) (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d)
    (hc0 : ∑ i, (y i - 1) = 0) (hp2 : 0 < p (fun i => y i - 1) 2)
    (hε : ε (fun i => y i - 1) ≤ 1 / 33)
    (hκ : κ d (fun i => y i - 1) * (1 + ρmP d m (fun i => y i - 1)) ≤ 1 / 2) :
    0 < zetaP y m ∧
    ∃ η : ℝ, |η| ≤ ρmP d m (fun i => y i - 1) + κ d (fun i => y i - 1) *
        (1 + ρmP d m (fun i => y i - 1)) ^ 2 ∧
      Real.log (zetaP y m) = -(κ d (fun i => y i - 1) * ((m : ℝ) - 1) / d) * (1 + η) := by
  obtain ⟨η', hη', hy⟩ := pivot_rel y hd m hm hmd hc0 hp2 hε
  set c : Fin d → ℝ := fun i => y i - 1 with hc
  have hκpos := pivR_κ_pos (by omega) c hp2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hmd' : (m : ℝ) ≤ d := by exact_mod_cast hmd
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set a := κ d c * ((m : ℝ) - 1) / d with ha_def
  have ha : 0 < a := div_pos (mul_pos hκpos (by linarith)) hd0
  have haκ : a ≤ κ d c := by
    rw [ha_def, div_le_iff₀ hd0]
    nlinarith
  have hρ0 : 0 ≤ ρmP d m c := (abs_nonneg _).trans hη'
  set y' := zetaP y m - 1 with hy'_def
  have hz : zetaP y m = 1 + y' := by rw [hy'_def]; ring
  have hyabs : |y'| ≤ a * (1 + ρmP d m c) := by
    rw [hy, abs_mul, abs_neg, abs_of_pos ha]
    have : |1 + η'| ≤ 1 + ρmP d m c := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    exact mul_le_mul_of_nonneg_left this ha.le
  have hy12 : |y'| ≤ 1 / 2 :=
    hyabs.trans ((mul_le_mul_of_nonneg_right haκ (by linarith)).trans hκ)
  have hy1 : -1 / 2 ≤ y' := by have := (abs_le.mp hy12).1; linarith
  have hpos : 0 < 1 + y' := by have := (abs_le.mp hy12).1; linarith
  rw [hz]
  refine ⟨hpos, ?_⟩
  have hr := ChebSplit.abs_r_le_sq y' hy1
  set r := Real.log (1 + y') - y' with hr_def
  have hr2 : |r| ≤ a * (κ d c * (1 + ρmP d m c) ^ 2) := by
    calc |r| ≤ y' ^ 2 := hr
      _ = |y'| ^ 2 := (sq_abs y').symm
      _ ≤ (a * (1 + ρmP d m c)) ^ 2 := by gcongr
      _ = a * (a * (1 + ρmP d m c) ^ 2) := by ring
      _ ≤ a * (κ d c * (1 + ρmP d m c) ^ 2) := by gcongr
  refine ⟨η' - r / a, ?_, ?_⟩
  · have h1 : |η' - r / a| ≤ |η'| + |r / a| := by
      rw [sub_eq_add_neg, ← abs_neg (r / a)]
      exact abs_add_le _ _
    have h2 : |r / a| ≤ κ d c * (1 + ρmP d m c) ^ 2 := by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
      linarith
    linarith
  · have hlog : Real.log (1 + y') = y' + r := by rw [hr_def]; ring
    rw [hlog, hy]
    field_simp
    ring

/-! ## Target 4: scalar bounds on `ρmP` -/

/-- `σ_m = (d(m−1)−2)/(d²−4) ∈ [0, 1]` for `2 ≤ m ≤ d`, `d ≥ 3` -/
theorem pivR_sigma_mem (hd : 3 ≤ d) (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    0 ≤ ((d : ℝ) * ((m : ℝ) - 1) - 2) / ((d : ℝ) ^ 2 - 4) ∧
      ((d : ℝ) * ((m : ℝ) - 1) - 2) / ((d : ℝ) ^ 2 - 4) ≤ 1 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmd' : (m : ℝ) ≤ d := by exact_mod_cast hmd
  have hd24 : (0 : ℝ) < (d : ℝ) ^ 2 - 4 := by nlinarith
  refine ⟨div_nonneg (by nlinarith) hd24.le, ?_⟩
  rw [div_le_one hd24]
  nlinarith

/-- `ρ_m ≤ ε + ε²/(1−ε)` -/
theorem ρmP_le (hd : 3 ≤ d) (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) (c : Fin d → ℝ) :
    ρmP d m c ≤ ε c + ε c ^ 2 / (1 - ε c) := by
  obtain ⟨hσ0, hσ1⟩ := pivR_sigma_mem hd m hm hmd
  have hq : |p c 3| / p c 2 ≤ ε c :=
    div_le_of_le_mul₀ (pivR_p2_nonneg c) (pivR_eps_nonneg c) (pivR_abs_p3_le c)
  have hq0 : 0 ≤ |p c 3| / p c 2 := div_nonneg (abs_nonneg _) (pivR_p2_nonneg c)
  unfold ρmP
  have : |p c 3| / p c 2 * (((d : ℝ) * ((m : ℝ) - 1) - 2) / ((d : ℝ) ^ 2 - 4)) ≤ ε c :=
    (mul_le_of_le_one_right hq0 hσ1).trans hq
  linarith

/-- `κ(1 + ρ_m) ≤ 1/2` for `d ≥ 3`, `ε ≤ 1/33` -/
theorem κρP_le_half (hd : 3 ≤ d) (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) (c : Fin d → ℝ)
    (hε : ε c ≤ 1 / 33) : κ d c * (1 + ρmP d m c) ≤ 1 / 2 := by
  have hε0 := pivR_eps_nonneg c
  have hρ := ρmP_le hd m hm hmd c
  have hκ := pivR_κ_le_two (by omega) c
  have hκ0 : 0 ≤ κ d c := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    unfold κ
    exact div_nonneg (mul_nonneg (by linarith) (pivR_p2_nonneg c)) (by nlinarith)
  have hK : ε c ^ 2 / (1 - ε c) ≤ 1 := by
    rw [div_le_one (by linarith)]; nlinarith
  have hρ1 : ρmP d m c ≤ 2 := by linarith
  have hκs : κ d c ≤ 1 / 8 := by nlinarith
  have hρ0 : 0 ≤ 1 + ρmP d m c ∨ 1 + ρmP d m c < 0 := le_or_gt _ _
  rcases hρ0 with h | h
  · calc κ d c * (1 + ρmP d m c) ≤ 1 / 8 * 3 := by
          apply mul_le_mul hκs (by linarith) h (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  · nlinarith

end

end CChannel

#print axioms CChannel.pivot_tendsto
#print axioms CChannel.pivot_tendsto_shift
#print axioms CChannel.pivot_rel
#print axioms CChannel.pivot_rel_log
#print axioms CChannel.ρmP_le
#print axioms CChannel.κρP_le_half

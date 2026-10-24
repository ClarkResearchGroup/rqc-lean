import Noisy.NoiseFloorUniformProof

/-!
# Corollary N(a): the noise-dominated regime

Proof of `NoisyStatement.CorollaryN`. Fix `x, δ > 0`, put `u = eˣ − 1` (so `log(1+u) = x`), `s = 1/2`, and a constant
`c ∈ (0, 1]` (`c = min(1, δu/8)`). For each `n` take the restart depth `k_n = ⌈log((d_n−1)/c)/(1−p_n)⌉₊`. Then
(`k_bounds`) `p^k (d−1) ≤ c`, so `A_k ≤ ȳ + c`, and `Γ_k ≤ ρ (1 + ȳ (2 + log(1/c)))` with
`ρ = v♯/((d+1)(1−p))`. By Theorem N(2) the probability is at most
`F_n = (ȳ_n + c) e^{Γ'_n}/((1/2)² u) + (e^{Γ'_n} − 1)/(1/2)²`, `Γ'_n = ρ_n (1 + ȳ_n (2 + log(1/c)))`, for all `t`,
and `F_n → 4c/u ≤ δ/2 < δ`.

Headline label: `NoisyStatement.corollaryN` (the file-to-label table is in `Noisy/Proof.lean`).
-/

open Matrix MeasureTheory Rqc Filter Topology
open scoped ComplexOrder

noncomputable section

namespace NoisyStatement

open ExactEntropyStatement (U haar pathMeasure)

/-- the choice `k = ⌈log((d−1)/c)/(1−p)⌉₊`: `p^k (d−1) ≤ c` and
`ε (k ȳ + (d−1)/(1−p)) ≤ ρ (1 + ȳ (2 + log(1/c)))`, `ε = v♯/(d²−1)`, `ȳ = v/(1−p)`, `ρ = v♯/((d+1)(1−p))` -/
theorem k_bounds {d p c v w : ℝ} (hd : 2 ≤ d) (hp0 : 0 ≤ p) (hp1 : p < 1) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hv : 0 ≤ v) (hw : 0 ≤ w) :
    p ^ ⌈Real.log ((d - 1) / c) / (1 - p)⌉₊ * (d - 1) ≤ c
    ∧ w / (d ^ 2 - 1) * (⌈Real.log ((d - 1) / c) / (1 - p)⌉₊ * (v / (1 - p)) + (d - 1) / (1 - p))
        ≤ w / ((d + 1) * (1 - p)) * (1 + v / (1 - p) * (2 + Real.log (1 / c))) := by
  set L := Real.log ((d - 1) / c) with hLdef
  set k := ⌈L / (1 - p)⌉₊ with hk
  have h1p : 0 < 1 - p := by linarith
  have hd1 : 1 ≤ d - 1 := by linarith
  have hdc : 1 ≤ (d - 1) / c := by rw [le_div_iff₀ hc0]; linarith
  have hL0 : 0 ≤ L := Real.log_nonneg hdc
  have hlc : 0 ≤ Real.log (1 / c) := Real.log_nonneg (one_le_one_div hc0 hc1)
  refine ⟨?_, ?_⟩
  · -- `p^k ≤ e^{−(1−p)k} ≤ e^{−L} = c/(d−1)`
    have hpe : p ≤ Real.exp (p - 1) := by linarith [Real.add_one_le_exp (p - 1)]
    have hpk : p ^ k ≤ Real.exp (k * (p - 1)) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hp0 hpe k
    have hkL : L ≤ (1 - p) * k := by
      have := Nat.le_ceil (L / (1 - p))
      rw [← hk, div_le_iff₀ h1p] at this
      linarith
    have he : Real.exp (k * (p - 1)) ≤ c / (d - 1) := by
      have : Real.exp (-L) = c / (d - 1) := by
        rw [Real.exp_neg, hLdef, Real.exp_log (by positivity)]
        field_simp
      rw [← this]
      exact Real.exp_le_exp.mpr (by linarith)
    calc p ^ k * (d - 1) ≤ c / (d - 1) * (d - 1) :=
          mul_le_mul_of_nonneg_right (hpk.trans he) (by linarith)
      _ = c := by field_simp
  · set yb := v / (1 - p) with hyb
    set ε := w / (d ^ 2 - 1) with hε
    set ρ := w / ((d + 1) * (1 - p)) with hρ
    have hyb0 : 0 ≤ yb := div_nonneg hv h1p.le
    have hε0 : 0 ≤ ε := div_nonneg hw (by nlinarith)
    have hρ0 : 0 ≤ ρ := div_nonneg hw (by positivity)
    have hερ : ε * (d - 1) = ρ * (1 - p) := by
      rw [hε, hρ]
      have : d ^ 2 - 1 = (d - 1) * (d + 1) := by ring
      rw [this]
      field_simp
    have hεd : ε * (d - 1) / (1 - p) = ρ := by rw [hερ]; field_simp
    have hερ' : ε ≤ ρ := by
      have : ε * (d - 1) ≤ ρ * (d - 1) := by rw [hερ]; nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    have hkle : (k : ℝ) ≤ L / (1 - p) + 1 := (Nat.ceil_lt_add_one (div_nonneg hL0 h1p.le)).le
    have hLle : L ≤ (d - 1) * (1 + Real.log (1 / c)) := by
      have e : L = Real.log (d - 1) + Real.log (1 / c) := by
        rw [hLdef, div_eq_mul_one_div, Real.log_mul (by linarith) (by positivity)]
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d - 1)
      rw [e]
      nlinarith
    have h1 : ε * (k * yb) ≤ ε * yb * (L / (1 - p) + 1) := by
      rw [show ε * (k * yb) = ε * yb * k by ring]
      exact mul_le_mul_of_nonneg_left hkle (mul_nonneg hε0 hyb0)
    have h2 : ε * yb * (L / (1 - p)) ≤ ρ * yb * (1 + Real.log (1 / c)) := by
      have : ε * yb * (L / (1 - p)) ≤ ε * yb * ((d - 1) * (1 + Real.log (1 / c)) / (1 - p)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hε0 hyb0)
        exact div_le_div_of_nonneg_right hLle h1p.le
      refine this.trans (le_of_eq ?_)
      rw [← hεd]
      ring
    have h3 : ε * yb ≤ ρ * yb := mul_le_mul_of_nonneg_right hερ' hyb0
    calc ε * (k * yb + (d - 1) / (1 - p)) = ε * (k * yb) + ε * (d - 1) / (1 - p) := by ring
      _ ≤ ε * yb * (L / (1 - p)) + ε * yb + ρ := by rw [hεd]; nlinarith
      _ ≤ ρ * yb * (1 + Real.log (1 / c)) + ρ * yb + ρ := by linarith
      _ = ρ * (1 + yb * (2 + Real.log (1 / c))) := by ring

theorem corollaryN : CorollaryN := by
  intro d ι _ K hd hL hp1 hyb hρ x hx δ hδ
  set u := Real.exp x - 1 with hudef
  have hu : 0 < u := by have := Real.add_one_lt_exp hx.ne'; linarith
  have hlog : Real.log (1 + u) = x := by rw [hudef]; simp
  set c := min 1 (δ * u / 8) with hcdef
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c ≤ δ * u / 8 := min_le_right _ _
  set M := 2 + Real.log (1 / c) with hM
  set yb : ℕ → ℝ := fun n => vS (K n) / (1 - purity (K n)) with hybdef
  set ρ : ℕ → ℝ := fun n => vF (K n) / (((d n : ℝ) + 1) * (1 - purity (K n))) with hρdef
  set G : ℕ → ℝ := fun n => ρ n * (1 + yb n * M) with hGdef
  set F : ℕ → ℝ := fun n =>
    (yb n + c) * Real.exp (G n) / ((1 - 1 / 2) ^ 2 * u) + (Real.exp (G n) - 1) / (1 / 2) ^ 2 with hFdef
  -- `F_n → 4c/u`
  have hG : Tendsto G atTop (𝓝 0) := by
    have := hρ.mul ((hyb.mul_const M).const_add 1)
    simpa [hGdef] using this
  have hexp : Tendsto (fun n => Real.exp (G n)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp hG
    rw [Real.exp_zero] at this
    exact this
  have hF : Tendsto F atTop (𝓝 (c / ((1 - 1 / 2) ^ 2 * u))) := by
    have := (((hyb.add_const c).mul hexp).div_const ((1 - 1 / 2) ^ 2 * u)).add
      ((hexp.sub_const 1).div_const ((1 / 2) ^ 2))
    simpa [hFdef] using this
  have hlim : c / ((1 - 1 / 2) ^ 2 * u) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hF.eventually (eventually_lt_nhds hlim)] with n hn
  intro t
  -- Theorem N(2) with `k_n = ⌈log((d_n−1)/c)/(1−p_n)⌉₊`, `s = 1/2`
  have hdn : (2 : ℝ) ≤ d n := by exact_mod_cast hd n
  obtain ⟨hA, hΓ⟩ := k_bounds hdn (purity_nonneg (K n)) (hp1 n) hc0 hc1 (vS_nonneg (K n)) (vF_nonneg (K n))
  set k := ⌈Real.log (((d n : ℝ) - 1) / c) / (1 - purity (K n))⌉₊ with hk
  have h2 := theoremN2 (d n) (hd n) (ι n) (K n) (hL n) (hp1 n) k t (1 / 2) u (by norm_num) (by norm_num) hu
  rw [hlog] at h2
  refine h2.trans (le_trans ?_ hn.le)
  have hAk : Ak (K n) k ≤ yb n + c := by
    unfold Ak yBar
    simp only [hybdef]
    linarith
  have hGk : Gk (K n) k ≤ G n := by
    unfold Gk yBar epsK
    simp only [hGdef, hρdef, hybdef, hM]
    exact hΓ
  have h1p : 0 < 1 - purity (K n) := by linarith [hp1 n]
  have hyb0 : 0 ≤ yb n := div_nonneg (vS_nonneg (K n)) h1p.le
  have hA0 : 0 ≤ Ak (K n) k := by
    unfold Ak
    have : (0 : ℝ) ≤ d n - 1 := by linarith
    exact add_nonneg (div_nonneg (vS_nonneg (K n)) h1p.le) (mul_nonneg (pow_nonneg (purity_nonneg _) _) this)
  have hexpG := Real.exp_le_exp.mpr hGk
  simp only [hFdef]
  gcongr

end NoisyStatement

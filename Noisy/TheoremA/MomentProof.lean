import Noisy.TheoremA.ChainVsEuler

/-!
# Noisy/TheoremA/MomentProof: proof of Theorem A (moment part), `TheoremA_b` and `TheoremA_a`

Plan `writeups/noisy/thmA_formal_plan.md`, §4 rows `Prop11`, `Statement/Proof`; tex: proof of Theorem A
(moments) via Proposition 11.

* `bound_b`, `bound_a` (one system, explicit thresholds): with `S = errScale = (Δ + Δ₂)/(v + γ) + (v + γ)`,
  `E (m̃_k(X_t) − m_k(vt, γt))² ≤ A · S` for all `t` (resp. all `t` with `(v + γ) t ≤ T`). Proof:
  `E (m̃_k − a)² = X_{k,k} − 2a X_k + (eul_k − a)²` (`ChainVsEuler.integral_sq_sub_eq`, `q_{k,k} = q_k²`), Proposition 11
  (`ChainVsEuler.prop11_b/_a` with `W = 2k`) for `X_{k,k}`, `X_k`, the bridge `|eul_k − m_k| ≤ C (v + γ)`
  (`bridge_b/_a_family_moment`) and `eul_k ≤ M` (`eul_le_stat`, `eul_le_noiseless_exp`).
* `limits`: under `d → ∞`, `ε, η → 0`, `0 < v + γ` and (H): `v + γ → 0` (`v ≤ (4/3)(3ε + η)²`, `γ ≤ η`) and
  `S → 0` (`S ≤ 3 (ε³ + εη + η²)/(v + γ) + 2/d + (v + γ)`, `ChainVsEuler.errScale_le`).
* `theoremA_b`, `theoremA_a`: eventually all thresholds hold (`ε + η ≤ 1/6`, `η ≤ c`, `γ·2k ≤ 1`, `v + γ ≤ 1`,
  `Δ ≤ c γ` from `Δ ≤ S (v + γ) ≤ S (1 + 2/θ₀) γ`, resp. `Δ ≤ v + γ` from `S ≤ 1`), and `A S ≤ δ`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

noncomputable section

namespace NoisyA.MomentProof

open ExactEntropyStatement (pathMeasure)
open NoisyStatement (chain)
open ChainVsEuler (errScale Xc)

universe u

theorem pair_mem_PW {k : ℕ} (hk : 2 ≤ k) : ({k, k} : Multiset ℕ) ∈ PW (2 * k) :=
  mem_PW.mpr ⟨fun x hx => by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hx
    omega, by simp; omega⟩

theorem single_mem_PW {k : ℕ} (hk : 2 ≤ k) : ({k} : Multiset ℕ) ∈ PW (2 * k) :=
  mem_PW.mpr ⟨fun x hx => by rw [Multiset.mem_singleton.mp hx]; exact hk, by simp; omega⟩

/-- the final algebra: `X₂ − 2a X₁ + (e − a)² ≤ (A(1 + 2(M + C)) + C²) S` -/
theorem final_bound {X₂ X₁ a e A S M C v : ℝ} (hC : 0 ≤ C) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hvS : v ≤ S) (hX₂ : |X₂| ≤ A * S) (hX₁ : |X₁| ≤ A * S) (he0 : 0 ≤ e) (heM : e ≤ M)
    (hea : |e - a| ≤ C * v) :
    X₂ - 2 * a * X₁ + (e - a) ^ 2 ≤ (A * (1 + 2 * (M + C)) + C ^ 2) * S := by
  have hM0 : 0 ≤ M := he0.trans heM
  have ha : |a| ≤ M + C := by
    have h1 : |a| ≤ |e| + |e - a| := by
      have := abs_sub_abs_le_abs_sub e a
      have := abs_sub_comm e a
      have := abs_sub_abs_le_abs_sub a e
      linarith
    rw [abs_of_nonneg he0] at h1
    have : C * v ≤ C := mul_le_of_le_one_right hC hv1
    linarith
  have h1 : X₂ ≤ A * S := (le_abs_self X₂).trans hX₂
  have h2 : -(2 * a * X₁) ≤ 2 * ((M + C) * (A * S)) := by
    have : |2 * a * X₁| = 2 * (|a| * |X₁|) := by rw [abs_mul, abs_mul, abs_two]; ring
    have h3 : |a| * |X₁| ≤ (M + C) * (A * S) := mul_le_mul ha hX₁ (abs_nonneg _) (by positivity)
    linarith [neg_abs_le (2 * a * X₁)]
  have h4 : (e - a) ^ 2 ≤ C ^ 2 * S := by
    have h5 : (e - a) ^ 2 ≤ (C * v) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hea 2
    have h6 : (C * v) ^ 2 ≤ C ^ 2 * S := by
      have : v ^ 2 ≤ v := by nlinarith
      have : v ^ 2 ≤ S := this.trans hvS
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left this (sq_nonneg C)
    linarith
  nlinarith

/-! ## One system, case (b) -/

theorem bound_b {k : ℕ} (hk : 2 ≤ k) {θ₀ : ℝ} (hθ : 0 < θ₀) : ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧
    ∀ (m : ℝ → ℝ → ℕ → ℝ → ℝ), (∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l)) →
    ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      2 ≤ d → NF B K ε η → ε + η ≤ 1 / 6 → θ₀ * vRate (kraus B K) ≤ 2 * gRate (kraus B K) →
      0 < vRate (kraus B K) + gRate (kraus B K) → gRate (kraus B K) * ((2 * k : ℕ) : ℝ) ≤ 1 →
      vRate (kraus B K) + gRate (kraus B K) ≤ 1 → η ≤ c →
      Rates.Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η ≤ c * gRate (kraus B K) →
      ∀ t : ℕ, ∫ V, (mt k (chain (kraus B K) t 1 V)
            - m (vRate (kraus B K) * t) (gRate (kraus B K) * t) k 1) ^ 2 ∂(pathMeasure t)
          ≤ A * errScale d (vRate (kraus B K)) (gRate (kraus B K)) ε η := by
  obtain ⟨A, c, hA0, hc0, hP⟩ := ChainVsEuler.prop11_b.{u} (2 * k) hθ
  set C := |bridgeCb k θ₀| with hC_def
  set M := statSup (1 + 1 / θ₀) k with hM_def
  have hC0 : 0 ≤ C := abs_nonneg _
  have hM1 : 1 ≤ M := one_le_statSup (by have : 0 < 1 / θ₀ := (by positivity); linarith) k
  refine ⟨A * (1 + 2 * (M + C)) + C ^ 2, c, by positivity, hc0, ?_⟩
  intro m hmf d ι _ B K ε η hd h hεη hθv hpos hW hvγ1 hη hΔ t
  set v := vRate (kraus B K) with hv_def
  set γ := gRate (kraus B K) with hγ_def
  have hd0 : 0 < d := by omega
  have hv0 : 0 ≤ v := Rates.vRate_nonneg _ hd
  have hγ0 : 0 ≤ γ := Rates.gRate_nonneg h hd
  have hε0 : 0 ≤ ε := Rates.eps_nonneg h hd0
  have hη0 : 0 ≤ η := Rates.eta_nonneg h hd0
  have hγ : 0 < γ := by
    rcases hγ0.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have : θ₀ * v ≤ 0 := by rw [← heq] at hθv; linarith
      have : v ≤ 0 := by
        by_contra hc; have := mul_pos hθ (not_le.mp hc); linarith
      linarith
  have hWk : γ * k ≤ 1 := by
    have : γ * k ≤ γ * ((2 * k : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hγ0; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  have hX2 := hP B K hd h hεη hθv hpos hW hvγ1 hη hΔ t _ (pair_mem_PW hk)
  have hX1 := hP B K hd h hεη hθv hpos hW hvγ1 hη hΔ t _ (single_mem_PW hk)
  have hbr := bridge_b_family_moment hmf hv0 hγ hθ hθv hk hWk hvγ1 t
  have he1 : 1 ≤ eul v γ t k := (eul_basic hv0 hγ0 hWk t).1 k le_rfl
  have heM : eul v γ t k ≤ M := eul_le_stat hv0 hγ0 hθ hθv hWk t k le_rfl
  rw [ChainVsEuler.integral_sq_sub_eq (kraus B K) (by omega) v γ t]
  exact final_bound hC0 (by linarith) hvγ1
    (ChainVsEuler.vg_le_errScale hv0 hγ0 hε0 hη0) hX2 hX1 (by linarith) heM
    (hbr.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)))

/-! ## One system, case (a) -/

theorem bound_a {k : ℕ} (hk : 2 ≤ k) {T : ℝ} (hT : 0 ≤ T) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (m : ℝ → ℝ → ℕ → ℝ → ℝ), (∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l)) →
    ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      2 ≤ d → NF B K ε η → ε + η ≤ 1 / 6 →
      0 < vRate (kraus B K) + gRate (kraus B K) → gRate (kraus B K) * ((2 * k : ℕ) : ℝ) ≤ 1 →
      vRate (kraus B K) + gRate (kraus B K) ≤ 1 →
      Rates.Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η ≤ vRate (kraus B K) + gRate (kraus B K) →
      ∀ t : ℕ, (vRate (kraus B K) + gRate (kraus B K)) * t ≤ T →
        ∫ V, (mt k (chain (kraus B K) t 1 V)
            - m (vRate (kraus B K) * t) (gRate (kraus B K) * t) k 1) ^ 2 ∂(pathMeasure t)
          ≤ A * errScale d (vRate (kraus B K)) (gRate (kraus B K)) ε η := by
  obtain ⟨A, hA0, hP⟩ := ChainVsEuler.prop11_a.{u} (2 * k) hT
  set C := |bridgeCa k T| with hC_def
  set M : ℝ := 4 ^ (k - 1) * Real.exp (k * T) with hM_def
  have hC0 : 0 ≤ C := abs_nonneg _
  refine ⟨A * (1 + 2 * (M + C)) + C ^ 2, by positivity, ?_⟩
  intro m hmf d ι _ B K ε η hd h hεη hpos hW hvγ1 hΔ t ht
  set v := vRate (kraus B K) with hv_def
  set γ := gRate (kraus B K) with hγ_def
  have hd0 : 0 < d := by omega
  have hv0 : 0 ≤ v := Rates.vRate_nonneg _ hd
  have hγ0 : 0 ≤ γ := Rates.gRate_nonneg h hd
  have hε0 : 0 ≤ ε := Rates.eps_nonneg h hd0
  have hη0 : 0 ≤ η := Rates.eta_nonneg h hd0
  have hWk : γ * k ≤ 1 := by
    have : γ * k ≤ γ * ((2 * k : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hγ0; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  have hvt : v * t ≤ T := by
    have : (0 : ℝ) ≤ γ * t := by positivity
    nlinarith
  have hX2 := hP B K hd h hεη hpos hW hvγ1 hΔ t ht _ (pair_mem_PW hk)
  have hX1 := hP B K hd h hεη hpos hW hvγ1 hΔ t ht _ (single_mem_PW hk)
  have hbr := bridge_a_family_moment hmf hv0 hγ0 hk hWk hvγ1 ht
  have he1 : 1 ≤ eul v γ t k := (eul_basic hv0 hγ0 hWk t).1 k le_rfl
  have heM : eul v γ t k ≤ M := eul_le_noiseless_exp hv0 hγ0 hWk hvt le_rfl
  rw [ChainVsEuler.integral_sq_sub_eq (kraus B K) (by omega) v γ t]
  exact final_bound hC0 (by linarith) hvγ1
    (ChainVsEuler.vg_le_errScale hv0 hγ0 hε0 hη0) hX2 hX1 (by linarith) heM
    (hbr.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)))

/-! ## Limits along the sequence -/

/-- under the hypotheses of Theorem A: `v + γ → 0` and `errScale → 0` -/
theorem limits {d : ℕ → ℕ} {ι : ℕ → Type u} [∀ n, Fintype (ι n)] {B : ∀ n, Mat (d n)}
    {K : ∀ n, ι n → Mat (d n)} {ε η : ℕ → ℝ} (hd : ∀ n, 2 ≤ d n) (hNF : ∀ n, NF (B n) (K n) (ε n) (η n))
    (hdlim : Tendsto (fun n => (d n : ℝ)) atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hη : Tendsto η atTop (𝓝 0))
    (hpos : ∀ n, 0 < vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))
    (hH : Tendsto (fun n => (ε n ^ 3 + ε n * η n + η n ^ 2)
        / (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))) atTop (𝓝 0)) :
    Tendsto (fun n => vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n))) atTop (𝓝 0) ∧
      Tendsto (fun n => errScale (d n) (vRate (kraus (B n) (K n))) (gRate (kraus (B n) (K n))) (ε n) (η n))
        atTop (𝓝 0) := by
  have hε1 : ∀ᶠ n in atTop, ε n < 1 := (tendsto_order.1 hε).2 1 one_pos
  have hvg : Tendsto (fun n => vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => 4 / 3 * (3 * ε n + η n) ^ 2 + η n) atTop (𝓝 0) := by
      have := (((hε.const_mul 3).add hη).pow 2).const_mul (4 / 3) |>.add hη
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n => (hpos n).le) ?_ hlim
    filter_upwards [hε1] with n hn
    have h := hNF n
    have hd0 : 0 < d n := by have := hd n; omega
    have h1 := Rates.vRate_le h (hd n) hn.le
    have h2 := (Rates.gRate_le_eta1 h hd0).trans (Rates.eta1_le h hd0)
    linarith
  refine ⟨hvg, ?_⟩
  have hlim : Tendsto (fun n => 3 * ((ε n ^ 3 + ε n * η n + η n ^ 2)
      / (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))) + 2 * (d n : ℝ)⁻¹
      + (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))) atTop (𝓝 0) := by
    have := ((hH.const_mul 3).add ((tendsto_inv_atTop_zero.comp hdlim).const_mul 2)).add hvg
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hlim
  · have h := hNF n
    have hd0 : 0 < d n := by have := hd n; omega
    exact ChainVsEuler.errScale_nonneg (Rates.vRate_nonneg _ (hd n)) (Rates.gRate_nonneg h (hd n))
      (Rates.eps_nonneg h hd0) (Rates.eta_nonneg h hd0)
  · filter_upwards [hε1] with n hn
    have h := hNF n
    have hd0 : 0 < d n := by have := hd n; omega
    exact ChainVsEuler.errScale_le (by have := hd n; omega) (Rates.vRate_nonneg _ (hd n))
      (Rates.gRate_nonneg h (hd n)) (Rates.eps_nonneg h hd0) hn.le (Rates.eta_nonneg h hd0) (hpos n)

/-- eventual thresholds on `γ · 2k` and `v + γ` from `v + γ < 1/(2k+1)` -/
theorem small_rates {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {k : ℕ} (h : v + γ < 1 / (2 * k + 1)) :
    γ * ((2 * k : ℕ) : ℝ) ≤ 1 ∧ v + γ ≤ 1 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpos : (0 : ℝ) < 2 * k + 1 := by positivity
  have h' : (v + γ) * (2 * k + 1) < 1 := by rwa [lt_div_iff₀ hpos] at h
  have h1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 := by rw [div_le_one hpos]; linarith
  refine ⟨?_, by linarith⟩
  push_cast
  nlinarith

/-! ## Theorem A -/

/-- **Theorem A(b)** (moments): `E |m̃_k(ρ_t) − m_k(vt, γt)|² → 0` uniformly in `t ∈ ℕ` when `θ ≥ θ₀`. -/
theorem theoremA_b : TheoremA_b := by
  intro θ₀ hθ k hk m hmf d ι _ B K ε η hd hNF hdlim hεlim hηlim hpos hH hθv δ hδ
  obtain ⟨A, c, hA0, hc0, hbound⟩ := bound_b.{0} hk hθ
  obtain ⟨hvg, hS⟩ := limits hd hNF hdlim hεlim hηlim hpos hH
  have hεη : Tendsto (fun n => ε n + η n) atTop (𝓝 0) := by simpa using hεlim.add hηlim
  set ρ : ℝ := 1 + 2 / θ₀ with hρ_def
  have hρ : 0 < ρ := by positivity
  filter_upwards [(tendsto_order.1 hεη).2 (1 / 6) (by norm_num), (tendsto_order.1 hηlim).2 c hc0,
    (tendsto_order.1 hvg).2 (1 / (2 * k + 1)) (by positivity), (tendsto_order.1 hS).2 (c / ρ) (by positivity),
    (tendsto_order.1 hS).2 (δ / (A + 1)) (by positivity)] with n h1 h2 h3 h4 h5
  intro t
  have h := hNF n
  have hd0 : 0 < d n := by have := hd n; omega
  have hv0 := Rates.vRate_nonneg (kraus (B n) (K n)) (hd n)
  have hγ0 := Rates.gRate_nonneg h (hd n)
  have hε0 := Rates.eps_nonneg h hd0
  have hη0 := Rates.eta_nonneg h hd0
  obtain ⟨hW, hvγ1⟩ := small_rates hv0 hγ0 h3
  set v := vRate (kraus (B n) (K n)) with hv_def
  set γ := gRate (kraus (B n) (K n)) with hγ_def
  set S := errScale (d n) v γ (ε n) (η n) with hS_def
  have hS0 : 0 ≤ S := ChainVsEuler.errScale_nonneg hv0 hγ0 hε0 hη0
  have hΔ : Rates.Delta (d n) v γ (ε n) (η n) ≤ c * γ := by
    have hDD := ChainVsEuler.Delta_le_errScale (d := d n) hv0 hε0 hη0 (hpos n) (γ := γ)
    have hD2 := Rates.Delta2_nonneg (d := d n) hv0 hε0 hη0
    have hvρ : v + γ ≤ ρ * γ := by
      have : v ≤ 2 * γ / θ₀ := by rw [le_div_iff₀ hθ]; linarith [hθv n]
      have e : ρ * γ = γ + 2 * γ / θ₀ := by rw [hρ_def]; ring
      linarith
    have hSρ : S * ρ ≤ c := by
      have := h4.le; rw [le_div_iff₀ hρ] at this; exact this
    calc Rates.Delta (d n) v γ (ε n) (η n) ≤ S * (v + γ) := by linarith
      _ ≤ S * (ρ * γ) := mul_le_mul_of_nonneg_left hvρ hS0
      _ = (S * ρ) * γ := by ring
      _ ≤ c * γ := mul_le_mul_of_nonneg_right hSρ hγ0
  have hb := hbound m hmf (B n) (K n) (hd n) h h1.le (hθv n) (hpos n) hW hvγ1 h2.le hΔ t
  have hAS : A * S ≤ δ := by
    have := h5.le
    rw [le_div_iff₀ (by linarith)] at this
    nlinarith
  exact hb.trans hAS

/-- **Theorem A(a)** (moments): `E |m̃_k(ρ_t) − m_k(vt, γt)|² → 0` uniformly in `t` with `(v + γ) t ≤ T`. -/
theorem theoremA_a : TheoremA_a := by
  intro T hT k hk m hmf d ι _ B K ε η hd hNF hdlim hεlim hηlim hpos hH δ hδ
  obtain ⟨A, hA0, hbound⟩ := bound_a.{0} hk hT
  obtain ⟨hvg, hS⟩ := limits hd hNF hdlim hεlim hηlim hpos hH
  have hεη : Tendsto (fun n => ε n + η n) atTop (𝓝 0) := by simpa using hεlim.add hηlim
  filter_upwards [(tendsto_order.1 hεη).2 (1 / 6) (by norm_num),
    (tendsto_order.1 hvg).2 (1 / (2 * k + 1)) (by positivity), (tendsto_order.1 hS).2 1 one_pos,
    (tendsto_order.1 hS).2 (δ / (A + 1)) (by positivity)] with n h1 h3 h4 h5
  intro t ht
  have h := hNF n
  have hd0 : 0 < d n := by have := hd n; omega
  have hv0 := Rates.vRate_nonneg (kraus (B n) (K n)) (hd n)
  have hγ0 := Rates.gRate_nonneg h (hd n)
  have hε0 := Rates.eps_nonneg h hd0
  have hη0 := Rates.eta_nonneg h hd0
  obtain ⟨hW, hvγ1⟩ := small_rates hv0 hγ0 h3
  set v := vRate (kraus (B n) (K n)) with hv_def
  set γ := gRate (kraus (B n) (K n)) with hγ_def
  set S := errScale (d n) v γ (ε n) (η n) with hS_def
  have hS0 : 0 ≤ S := ChainVsEuler.errScale_nonneg hv0 hγ0 hε0 hη0
  have hΔ : Rates.Delta (d n) v γ (ε n) (η n) ≤ v + γ := by
    have hDD := ChainVsEuler.Delta_le_errScale (d := d n) hv0 hε0 hη0 (hpos n) (γ := γ)
    have hD2 := Rates.Delta2_nonneg (d := d n) hv0 hε0 hη0
    have : S * (v + γ) ≤ 1 * (v + γ) := mul_le_mul_of_nonneg_right h4.le (hpos n).le
    linarith
  have hb := hbound m hmf (B n) (K n) (hd n) h h1.le (hpos n) hW hvγ1 hΔ t ht
  have hAS : A * S ≤ δ := by
    have := h5.le
    rw [le_div_iff₀ (by linarith)] at this
    nlinarith
  exact hb.trans hAS

end NoisyA.MomentProof

end

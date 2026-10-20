import ExactEntropy.NoisyA.OneStep
import ExactEntropy.NoisyA.ChainMarkov
import RqcLean.Analysis.Moments

/-!
# NoisyA/Apriori: Lemma 8 of `moment_theorem.tex` (a priori moment bounds)

Plan `thmA_formal_plan.md`, §4 row `Apriori`. Effect-chain convention of `NoisyA/Statement.lean`; `v = vRate`,
`γ = gRate` of `kraus B K`, `Δ = ε³ + εη + η² + (v + γ)/d` (`Delta`), `u_k(t) = E m̃_k(X_t)` for the chain started
at `X_0 = 1` (`Emt`).

**Main results.**
* `hA_mt_le`: `𝖠_k(m̃) ≤ k(k−1)/2 · m̃_{k−1}` (anchored log-convexity `m̃_a m̃_b ≤ m̃_{a+b−1}`, tex Lemma 3(ii)).
* `oneStep_le` (pointwise one-step inequality; `StepLe k C`): for `k ≥ 2` there is `C_k ≥ 0` such that for `d ≥ 2`,
  `NF B K ε η`, `ε + η ≤ 1/6`, `X ⪰ 0`, `tr X > 0`:
  `E_u m̃_k(Φ*(u†Xu)) ≤ (1 − γk + C_k Δ) m̃_k(X) + (v k(k−1)/2 + γk) m̃_{k−1}(X)`
  (Lemma 5 = `OneStep.oneStep`, `hA_mt_le`, `𝖡_k = −k(m̃_k − m̃_{k−1})`).
* `Emt_succ_le`, `chain_step`: `u_k(t+1) ≤ (1 − γk + C_k Δ) u_k(t) + (v k(k−1)/2 + γk) u_{k−1}(t)`.
* `apriori_a_of` (**Lemma 8(a)**): if `Δ ≤ v + γ` then `u_k(t) ≤ boundA C T k` whenever `(v + γ) t ≤ T`, with
  `boundA C T 1 = 1`, `boundA C T k = e^{C_k T} (1 + k² T · boundA C T (k−1))`.
* `apriori_b_of` (**Lemma 8(b)**): if `θ₀ v ≤ 2γ`, `γ k ≤ 2` and `2 C_j Δ ≤ γ j` for `2 ≤ j ≤ k`, then
  `u_k(t) ≤ boundB θ₀ k` for all `t`, with `boundB θ₀ 1 = 1`, `boundB θ₀ k = (2(k−1)/θ₀ + 2) · boundB θ₀ (k−1)`.
* `apriori`: one constant sequence `C` for which all three hold. Threshold forms for the limit theorem:
  `apriori_a'` (`∃ M`, hypothesis `Δ ≤ v + γ`) and `apriori_b'` (`∃ c > 0`, hypotheses `η ≤ c`, `Δ ≤ c γ`;
  `γ ≤ η` by `Rates.gRate_le_eta1`).

Under (H) and `d → ∞`, `Δ/(v + γ) = (ε³ + εη + η²)/(v + γ) + 1/d → 0`; under `θ₀ v ≤ 2γ` also
`v + γ ≤ (1 + 2/θ₀) γ`, so `Δ/γ → 0`; and `η → 0`. Hence the hypotheses on `Δ`, `η` hold eventually.
-/

open Matrix MeasureTheory HaarTwirl Finset
open scoped ComplexOrder

noncomputable section

namespace NoisyA.Apriori

open ExactEntropyStatement (pathMeasure)
open NoisyStatement (chain effStep chain_posSemidef)

universe u

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- `Δ = ε³ + εη + η² + (v + γ)/d` -/
def Delta (d : ℕ) (v γ ε η : ℝ) : ℝ := ε ^ 3 + ε * η + η ^ 2 + (v + γ) / d

/-! ## Log-convexity bound on `𝖠_k` -/

theorem pos_of_trace {X : Mat d} (hT : 0 < X.trace.re) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp at hT
  · exact h

/-- `𝖠_k(m̃) ≤ k(k−1)/2 · m̃_{k−1}` (anchored log-convexity, tex Lemma 3(ii)) -/
theorem hA_mt_le {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) {k : ℕ} (hk : 2 ≤ k) :
    hA (fun j => mt j X) k ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * mt (k - 1) X := by
  have hd := pos_of_trace hT
  have key : ∀ i ∈ range (k - 1), mt (i + 1) X * mt (k - 1 - i) X ≤ mt (k - 1) X := by
    intro i hi
    rw [mem_range] at hi
    have h := Rqc.LogConvex.mt_mul_le hd (eigNorm_nonneg hX) (eigNorm_sum hX hT)
      (by omega : 1 ≤ i + 1) (by omega : 1 ≤ k - 1 - i)
    have e : i + 1 + (k - 1 - i) - 1 = k - 1 := by omega
    rw [e] at h
    rwa [mt_eq_logConvex hX hT (by omega : 1 ≤ i + 1), mt_eq_logConvex hX hT (by omega : 1 ≤ k - 1 - i),
      mt_eq_logConvex hX hT (by omega : 1 ≤ k - 1)]
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
  rw [hk1] at hs
  unfold hA
  calc (k : ℝ) / 2 * ∑ i ∈ range (k - 1), mt (i + 1) X * mt (k - 1 - i) X
      ≤ (k : ℝ) / 2 * (((k : ℝ) - 1) * mt (k - 1) X) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-! ## Pointwise one-step inequality -/

/-- the one-step inequality with constant `C` for the moment `k`:
`E_u m̃_k(Φ*(u†Xu)) ≤ (1 − γk + C Δ) m̃_k(X) + (v k(k−1)/2 + γk) m̃_{k−1}(X)` -/
def StepLe (k : ℕ) (C : ℝ) : Prop :=
  ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ} (X : Mat d),
    2 ≤ d → NF B K ε η → ε + η ≤ 1 / 6 → X.PosSemidef → 0 < X.trace.re →
    Pstep (kraus B K) (mt k) X
      ≤ (1 - gRate (kraus B K) * k + C * Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η) * mt k X
        + (vRate (kraus B K) * (k * (k - 1) / 2) + gRate (kraus B K) * k) * mt (k - 1) X

/-- **Pointwise one-step inequality** (from Lemma 5 and Lemma 3(ii)). -/
theorem oneStep_le (k : ℕ) (hk : 2 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ StepLe.{u} k C := by
  obtain ⟨C, hC, hmain⟩ := OneStep.oneStep.{u} k hk
  refine ⟨C, hC, ?_⟩
  intro d ι _ B K ε η X hd h hs hX hT
  have h1 := (abs_le.1 (hmain B K X hd h hs hX hT)).2
  set v := vRate (kraus B K)
  set γ := gRate (kraus B K)
  have hv : 0 ≤ v := Rates.vRate_nonneg _ hd
  have h2 : v * hA (fun j => mt j X) k ≤ v * ((k : ℝ) * ((k : ℝ) - 1) / 2 * mt (k - 1) X) :=
    mul_le_mul_of_nonneg_left (hA_mt_le hX hT hk) hv
  have h3 : hB (fun j => mt j X) k = -(k : ℝ) * (mt k X - mt (k - 1) X) := rfl
  rw [h3] at h1
  change ∫ u, mt k (effStep (kraus B K) u X) ∂haarU - mt k X - v * hA (fun j => mt j X) k
    - γ * (-(k : ℝ) * (mt k X - mt (k - 1) X)) ≤ _ at h1
  unfold Pstep Delta
  nlinarith [h1, h2]

/-! ## Chain version -/

/-- `u_k(t) = E m̃_k(X_t)` for the chain started at `X_0 = 1` -/
def Emt (K : ι → Mat d) (k t : ℕ) : ℝ := ∫ V, mt k (chain K t 1 V) ∂(pathMeasure t)

theorem Emt_nonneg (K : ι → Mat d) (k t : ℕ) : 0 ≤ Emt K k t :=
  integral_nonneg fun V => mt_nonneg (chain_posSemidef K t 1 V Matrix.PosSemidef.one) k

theorem mt_one_mat (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) : mt k (1 : Mat d) = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold mt
  simp only [one_pow, Matrix.trace_one, Fintype.card_fin, Nat.add_sub_cancel, Complex.natCast_re]
  rw [pow_succ]
  field_simp

theorem Emt_zero (hd : 0 < d) (K : ι → Mat d) {k : ℕ} (hk : 1 ≤ k) : Emt K k 0 = 1 := by
  unfold Emt
  simp only [chain]
  rw [mt_one_mat hd hk]
  simp

theorem mt_one_le (X : Mat d) : mt 1 X ≤ 1 := by
  unfold mt
  simp only [Nat.sub_self, pow_zero, one_mul, pow_one]
  exact div_self_le_one _

theorem Emt_one_le (K : ι → Mat d) (t : ℕ) : Emt K 1 t ≤ 1 := by
  unfold Emt
  have h := integral_mono (integrable_mt_chain K Matrix.PosSemidef.one le_rfl t)
    (integrable_const (1 : ℝ)) (fun V => mt_one_le (chain K t 1 V))
  simpa using h

/-- **Chain version** of the one-step inequality:
`u_k(t+1) ≤ (1 − γk + C Δ) u_k(t) + (v k(k−1)/2 + γk) u_{k−1}(t)`. -/
theorem Emt_succ_le {k : ℕ} (hk : 2 ≤ k) {C : ℝ} (hC : StepLe.{u} k C) {d : ℕ} {ι : Type u} [Fintype ι]
    (B : Mat d) (K : ι → Mat d) {ε η : ℝ} (hd : 2 ≤ d) (h : NF B K ε η) (hs : ε + η ≤ 1 / 6) (t : ℕ) :
    Emt (kraus B K) k (t + 1)
      ≤ (1 - gRate (kraus B K) * k + C * Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η)
          * Emt (kraus B K) k t
        + (vRate (kraus B K) * (k * (k - 1) / 2) + gRate (kraus B K) * k) * Emt (kraus B K) (k - 1) t := by
  set a := 1 - gRate (kraus B K) * k + C * Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η
  set b := vRate (kraus B K) * (k * (k - 1) / 2) + gRate (kraus B K) * k
  unfold Emt
  rw [tower_mt (kraus B K) Matrix.PosSemidef.one (by omega : 1 ≤ k) t]
  have hi1 := integrable_mt_chain (kraus B K) Matrix.PosSemidef.one (by omega : 1 ≤ k) t
  have hi2 := integrable_mt_chain (kraus B K) Matrix.PosSemidef.one (by omega : 1 ≤ k - 1) t
  have hiP := integrable_Pstep_chain (kraus B K) (measurable_mt k) (fun _ hY => abs_mt_le hY (by omega))
    Matrix.PosSemidef.one t
  have hmono : ∫ W, Pstep (kraus B K) (mt k) (chain (kraus B K) t 1 W) ∂(pathMeasure t)
      ≤ ∫ W, (a * mt k (chain (kraus B K) t 1 W) + b * mt (k - 1) (chain (kraus B K) t 1 W))
          ∂(pathMeasure t) := by
    refine integral_mono_ae hiP ((hi1.const_mul a).add (hi2.const_mul b)) ?_
    filter_upwards [chain_trace_pos_ae_NF h hd t] with W hW
    exact hC B K _ hd h hs (chain_posSemidef _ t 1 W Matrix.PosSemidef.one) hW
  rw [integral_add (hi1.const_mul a) (hi2.const_mul b), integral_const_mul, integral_const_mul] at hmono
  exact hmono

/-- **Chain version**, with the constant existential. -/
theorem chain_step (k : ℕ) (hk : 2 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      2 ≤ d → NF B K ε η → ε + η ≤ 1 / 6 → ∀ t : ℕ,
      Emt (kraus B K) k (t + 1)
        ≤ (1 - gRate (kraus B K) * k + C * Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η)
            * Emt (kraus B K) k t
          + (vRate (kraus B K) * (k * (k - 1) / 2) + gRate (kraus B K) * k) * Emt (kraus B K) (k - 1) t := by
  obtain ⟨C, hC0, hC⟩ := oneStep_le.{u} k hk
  refine ⟨C, hC0, ?_⟩
  intro d ι _ B K ε η hd h hs t
  exact Emt_succ_le hk hC B K hd h hs t

/-! ## Scalar recursions -/

/-- `x_{s+1} ≤ A x_s + b` (`A ≥ 1`, `b ≥ 0`) for `s < t` gives `x_t ≤ A^t (x_0 + t b)` -/
theorem rec_growth {x : ℕ → ℝ} {A b : ℝ} (hA : 1 ≤ A) (hb : 0 ≤ b) :
    ∀ t : ℕ, (∀ s < t, x (s + 1) ≤ A * x s + b) → x t ≤ A ^ t * (x 0 + t * b) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro h
    have ht := ih fun s hs => h s (by omega)
    have hst := h t (by omega)
    have hp : 1 ≤ A ^ (t + 1) := one_le_pow₀ hA
    have hA0 : 0 ≤ A := by linarith
    calc x (t + 1) ≤ A * x t + b := hst
      _ ≤ A * (A ^ t * (x 0 + t * b)) + A ^ (t + 1) * b := by
          gcongr
          nlinarith
      _ = A ^ (t + 1) * (x 0 + ((t + 1 : ℕ) : ℝ) * b) := by push_cast; ring

/-- `x_{s+1} ≤ A x_s + b` with `0 ≤ A`, `b ≤ (1 − A) M`, `x_0 ≤ M` gives `x_t ≤ M` for all `t` -/
theorem rec_stat {x : ℕ → ℝ} {A b M : ℝ} (hA : 0 ≤ A) (h0 : x 0 ≤ M) (hb : b ≤ (1 - A) * M)
    (h : ∀ s, x (s + 1) ≤ A * x s + b) : ∀ t, x t ≤ M := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    calc x (t + 1) ≤ A * x t + b := h t
      _ ≤ A * M + (1 - A) * M := by gcongr
      _ = M := by ring

/-! ## Lemma 8(a): bounded windows -/

/-- the explicit bound of Lemma 8(a): `boundA C T 1 = 1`,
`boundA C T k = e^{C_k T} (1 + k² T · boundA C T (k−1))` -/
def boundA (C : ℕ → ℝ) (T : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => Real.exp (C (k + 2) * T) * (1 + ((k : ℝ) + 2) ^ 2 * T * boundA C T (k + 1))

theorem one_le_boundA {C : ℕ → ℝ} (hC0 : ∀ k, 0 ≤ C k) {T : ℝ} (hT : 0 ≤ T) : ∀ k, 1 ≤ boundA C T k
  | 0 => le_rfl
  | 1 => le_rfl
  | k + 2 => by
    have ih := one_le_boundA hC0 hT (k + 1)
    have he : 1 ≤ Real.exp (C (k + 2) * T) := Real.one_le_exp (mul_nonneg (hC0 _) hT)
    have h2 : 1 ≤ 1 + ((k : ℝ) + 2) ^ 2 * T * boundA C T (k + 1) := by
      have : 0 ≤ ((k : ℝ) + 2) ^ 2 * T * boundA C T (k + 1) := by positivity
      linarith
    show 1 ≤ Real.exp (C (k + 2) * T) * (1 + ((k : ℝ) + 2) ^ 2 * T * boundA C T (k + 1))
    nlinarith

/-- **Lemma 8(a).** If `Δ ≤ v + γ`, then `u_k(t) ≤ boundA C T k` for `k ≥ 1` and `(v + γ) t ≤ T`. -/
theorem apriori_a_of {C : ℕ → ℝ} (hC0 : ∀ k, 0 ≤ C k) (hC : ∀ k, 2 ≤ k → StepLe.{u} k (C k))
    {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η T : ℝ} (hd : 2 ≤ d)
    (h : NF B K ε η) (hs : ε + η ≤ 1 / 6) (hT : 0 ≤ T)
    (hΔ : Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η ≤ vRate (kraus B K) + gRate (kraus B K)) :
    ∀ k, 1 ≤ k → ∀ t : ℕ, (vRate (kraus B K) + gRate (kraus B K)) * t ≤ T →
      Emt (kraus B K) k t ≤ boundA C T k := by
  set v := vRate (kraus B K)
  set γ := gRate (kraus B K)
  set Δ := Delta d v γ ε η
  have hv : 0 ≤ v := Rates.vRate_nonneg _ hd
  have hγ : 0 ≤ γ := Rates.gRate_nonneg h hd
  have hd0 : 0 < d := by omega
  suffices H : ∀ n : ℕ, ∀ t : ℕ, (v + γ) * t ≤ T → Emt (kraus B K) (n + 1) t ≤ boundA C T (n + 1) by
    intro k hk t ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact H n t ht
  intro n
  induction n with
  | zero => intro t _; exact Emt_one_le _ t
  | succ n ih =>
    intro t ht
    set U := boundA C T (n + 1)
    have hU1 : 1 ≤ U := one_le_boundA hC0 hT (n + 1)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hJ : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    have hC2 : StepLe.{u} (n + 2) (C (n + 2)) := hC (n + 2) (by omega)
    set A := 1 + C (n + 2) * (v + γ) with hA
    set b := ((n : ℝ) + 2) ^ 2 * (v + γ) * U with hb
    have hA1 : 1 ≤ A := by
      have : 0 ≤ C (n + 2) * (v + γ) := mul_nonneg (hC0 _) (by linarith)
      linarith
    have hb0 : 0 ≤ b := by rw [hb]; positivity
    have hcoef2 : v * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) / 2) + γ * ((n + 2 : ℕ) : ℝ)
        ≤ ((n : ℝ) + 2) ^ 2 * (v + γ) := by
      rw [hJ]
      have e1 : ((n : ℝ) + 2) * ((n : ℝ) + 2 - 1) / 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
      have e2 : ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
      calc v * (((n : ℝ) + 2) * ((n : ℝ) + 2 - 1) / 2) + γ * ((n : ℝ) + 2)
          ≤ v * ((n : ℝ) + 2) ^ 2 + γ * ((n : ℝ) + 2) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left e1 hv) (mul_le_mul_of_nonneg_left e2 hγ)
        _ = ((n : ℝ) + 2) ^ 2 * (v + γ) := by ring
    have hcoef2' : 0 ≤ v * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) / 2) + γ * ((n + 2 : ℕ) : ℝ) := by
      rw [hJ]
      have : 0 ≤ ((n : ℝ) + 2) * ((n : ℝ) + 2 - 1) / 2 := by nlinarith
      positivity
    have hrec : ∀ s < t, Emt (kraus B K) (n + 2) (s + 1) ≤ A * Emt (kraus B K) (n + 2) s + b := by
      intro s hst
      have h1 := Emt_succ_le (by omega) hC2 B K hd h hs s
      have hsT : (v + γ) * s ≤ T := by
        have : (s : ℝ) ≤ t := by exact_mod_cast hst.le
        nlinarith
      have hU := ih s hsT
      have hx := Emt_nonneg (kraus B K) (n + 2) s
      have hcoef1 : (1 - γ * ((n + 2 : ℕ) : ℝ) + C (n + 2) * Δ) ≤ A := by
        have : C (n + 2) * Δ ≤ C (n + 2) * (v + γ) := mul_le_mul_of_nonneg_left hΔ (hC0 _)
        have : 0 ≤ γ * ((n + 2 : ℕ) : ℝ) := by positivity
        rw [hA]; linarith
      calc Emt (kraus B K) (n + 2) (s + 1)
          ≤ (1 - γ * ((n + 2 : ℕ) : ℝ) + C (n + 2) * Δ) * Emt (kraus B K) (n + 2) s
            + (v * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) / 2) + γ * ((n + 2 : ℕ) : ℝ))
              * Emt (kraus B K) (n + 1) s := h1
        _ ≤ A * Emt (kraus B K) (n + 2) s + b :=
            add_le_add (mul_le_mul_of_nonneg_right hcoef1 hx)
              ((mul_le_mul_of_nonneg_left hU hcoef2').trans
                (mul_le_mul_of_nonneg_right hcoef2 (by linarith)))
    have hg := rec_growth hA1 hb0 t hrec
    rw [Emt_zero hd0 _ (by omega)] at hg
    have hpow : A ^ t ≤ Real.exp (C (n + 2) * T) := by
      have h1 : A ≤ Real.exp (C (n + 2) * (v + γ)) := by
        have := Real.add_one_le_exp (C (n + 2) * (v + γ)); rw [hA]; linarith
      calc A ^ t ≤ Real.exp (C (n + 2) * (v + γ)) ^ t := pow_le_pow_left₀ (by linarith) h1 t
        _ = Real.exp (t * (C (n + 2) * (v + γ))) := (Real.exp_nat_mul _ t).symm
        _ ≤ Real.exp (C (n + 2) * T) := by
            apply Real.exp_le_exp.2
            have : t * (C (n + 2) * (v + γ)) = C (n + 2) * ((v + γ) * t) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left ht (hC0 _)
    have htb : 1 + t * b ≤ 1 + ((n : ℝ) + 2) ^ 2 * T * U := by
      have : t * b = ((n : ℝ) + 2) ^ 2 * ((v + γ) * t) * U := by rw [hb]; ring
      rw [this]
      gcongr
    have hboundA : boundA C T (n + 1 + 1) = Real.exp (C (n + 2) * T) * (1 + ((n : ℝ) + 2) ^ 2 * T * U) := rfl
    rw [hboundA]
    calc Emt (kraus B K) (n + 1 + 1) t ≤ A ^ t * (1 + t * b) := hg
      _ ≤ Real.exp (C (n + 2) * T) * (1 + ((n : ℝ) + 2) ^ 2 * T * U) :=
          mul_le_mul hpow htb (by positivity) (Real.exp_pos _).le

/-! ## Lemma 8(b): uniform in time for `θ ≥ θ₀` -/

/-- the explicit bound of Lemma 8(b): `boundB θ₀ 1 = 1`, `boundB θ₀ k = (2(k−1)/θ₀ + 2) · boundB θ₀ (k−1)` -/
def boundB (θ₀ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => (2 * ((k : ℝ) + 1) / θ₀ + 2) * boundB θ₀ (k + 1)

theorem one_le_boundB {θ₀ : ℝ} (hθ : 0 < θ₀) : ∀ k, 1 ≤ boundB θ₀ k
  | 0 => le_rfl
  | 1 => le_rfl
  | k + 2 => by
    have ih := one_le_boundB hθ (k + 1)
    have h2 : 2 ≤ 2 * ((k : ℝ) + 1) / θ₀ + 2 := by
      have : 0 ≤ 2 * ((k : ℝ) + 1) / θ₀ := by positivity
      linarith
    show 1 ≤ (2 * ((k : ℝ) + 1) / θ₀ + 2) * boundB θ₀ (k + 1)
    nlinarith

/-- **Lemma 8(b).** If `θ₀ v ≤ 2γ` (i.e. `θ = 2γ/v ≥ θ₀`), `γ k ≤ 2` and `2 C_j Δ ≤ γ j` for `2 ≤ j ≤ k`, then
`u_k(t) ≤ boundB θ₀ k` for all `t` (`k ≥ 1`). -/
theorem apriori_b_of {C : ℕ → ℝ} (hC : ∀ k, 2 ≤ k → StepLe.{u} k (C k))
    {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η θ₀ : ℝ} (hd : 2 ≤ d)
    (h : NF B K ε η) (hs : ε + η ≤ 1 / 6) (hθ : 0 < θ₀)
    (hvγ : θ₀ * vRate (kraus B K) ≤ 2 * gRate (kraus B K)) (k : ℕ) (hk : 1 ≤ k)
    (hγk : gRate (kraus B K) * k ≤ 2)
    (hΔ : ∀ j : ℕ, 2 ≤ j → j ≤ k →
      2 * C j * Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η ≤ gRate (kraus B K) * j) :
    ∀ t : ℕ, Emt (kraus B K) k t ≤ boundB θ₀ k := by
  set v := vRate (kraus B K)
  set γ := gRate (kraus B K)
  set Δ := Delta d v γ ε η
  have hv : 0 ≤ v := Rates.vRate_nonneg _ hd
  have hγ : 0 ≤ γ := Rates.gRate_nonneg h hd
  have hd0 : 0 < d := by omega
  suffices H : ∀ n : ℕ, n + 1 ≤ k → ∀ t : ℕ, Emt (kraus B K) (n + 1) t ≤ boundB θ₀ (n + 1) by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact H n le_rfl
  intro n
  induction n with
  | zero => intro _ t; exact Emt_one_le _ t
  | succ n ih =>
    intro hnk
    have ih' := ih (by omega)
    set U := boundB θ₀ (n + 1)
    have hU1 : 1 ≤ U := one_le_boundB hθ (n + 1)
    have hC2 : StepLe.{u} (n + 2) (C (n + 2)) := hC (n + 2) (by omega)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hθ' : θ₀ ≠ 0 := hθ.ne'
    have hJ : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    have hjk : γ * ((n + 2 : ℕ) : ℝ) ≤ 2 := by
      have : ((n + 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast hnk
      nlinarith
    have hΔj : 2 * C (n + 2) * Δ ≤ γ * ((n + 2 : ℕ) : ℝ) := hΔ (n + 2) (by omega) hnk
    set A := 1 - γ * ((n + 2 : ℕ) : ℝ) / 2 with hA
    set M := (2 * ((n : ℝ) + 1) / θ₀ + 2) * U with hM
    have hA0 : 0 ≤ A := by rw [hA]; linarith
    have hMdef : boundB θ₀ (n + 1 + 1) = M := rfl
    rw [hMdef]
    have hcoef2' : 0 ≤ v * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) / 2) + γ * ((n + 2 : ℕ) : ℝ) := by
      rw [hJ]
      have : 0 ≤ ((n : ℝ) + 2) * ((n : ℝ) + 2 - 1) / 2 := by nlinarith
      positivity
    have hrec : ∀ s, Emt (kraus B K) (n + 2) (s + 1) ≤ A * Emt (kraus B K) (n + 2) s
        + (v * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) / 2) + γ * ((n + 2 : ℕ) : ℝ)) * U := by
      intro s
      have h1 := Emt_succ_le (by omega) hC2 B K hd h hs s
      have hx := Emt_nonneg (kraus B K) (n + 2) s
      have hcoef1 : (1 - γ * ((n + 2 : ℕ) : ℝ) + C (n + 2) * Δ) ≤ A := by rw [hA]; linarith
      calc Emt (kraus B K) (n + 2) (s + 1)
          ≤ (1 - γ * ((n + 2 : ℕ) : ℝ) + C (n + 2) * Δ) * Emt (kraus B K) (n + 2) s
            + (v * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) / 2) + γ * ((n + 2 : ℕ) : ℝ))
              * Emt (kraus B K) (n + 1) s := h1
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcoef1 hx)
              (mul_le_mul_of_nonneg_left (ih' s) hcoef2')
    have h0 : Emt (kraus B K) (n + 2) 0 ≤ M := by
      rw [Emt_zero hd0 _ (by omega), hM]
      have : 2 ≤ 2 * ((n : ℝ) + 1) / θ₀ + 2 := by
        have : 0 ≤ 2 * ((n : ℝ) + 1) / θ₀ := by positivity
        linarith
      nlinarith
    have hb : (v * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) / 2) + γ * ((n + 2 : ℕ) : ℝ)) * U
        ≤ (1 - A) * M := by
      rw [hA, hM, hJ]
      have hvθ : v * (((n : ℝ) + 2) * ((n : ℝ) + 2 - 1) / 2) ≤ γ * ((n : ℝ) + 2) * ((n : ℝ) + 1) / θ₀ := by
        rw [le_div_iff₀ hθ]
        have e : v * (((n : ℝ) + 2) * ((n : ℝ) + 2 - 1) / 2) * θ₀
            = (θ₀ * v) * (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2) := by ring
        rw [e]
        have : 0 ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 := by positivity
        calc (θ₀ * v) * (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2)
            ≤ (2 * γ) * (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2) := mul_le_mul_of_nonneg_right hvγ this
          _ = γ * ((n : ℝ) + 2) * ((n : ℝ) + 1) := by ring
      have e : (1 - (1 - γ * ((n : ℝ) + 2) / 2)) * ((2 * ((n : ℝ) + 1) / θ₀ + 2) * U)
          = (γ * ((n : ℝ) + 2) * ((n : ℝ) + 1) / θ₀ + γ * ((n : ℝ) + 2)) * U := by
        field_simp; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    exact rec_stat hA0 h0 hb hrec

/-! ## Lemma 8 with one constant sequence, and threshold forms -/

/-- **Lemma 8** (and the chain inequality) with one sequence of constants `C_k ≥ 0`. -/
theorem apriori : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      2 ≤ d → NF B K ε η → ε + η ≤ 1 / 6 →
      -- chain inequality
      (∀ k t : ℕ, 2 ≤ k →
        Emt (kraus B K) k (t + 1)
          ≤ (1 - gRate (kraus B K) * k + C k * Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η)
              * Emt (kraus B K) k t
            + (vRate (kraus B K) * (k * (k - 1) / 2) + gRate (kraus B K) * k) * Emt (kraus B K) (k - 1) t) ∧
      -- (a)
      (∀ T : ℝ, 0 ≤ T →
        Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η ≤ vRate (kraus B K) + gRate (kraus B K) →
        ∀ k t : ℕ, 1 ≤ k → (vRate (kraus B K) + gRate (kraus B K)) * t ≤ T →
          Emt (kraus B K) k t ≤ boundA C T k) ∧
      -- (b)
      (∀ θ₀ : ℝ, 0 < θ₀ → θ₀ * vRate (kraus B K) ≤ 2 * gRate (kraus B K) →
        ∀ k : ℕ, 1 ≤ k → gRate (kraus B K) * k ≤ 2 →
        (∀ j : ℕ, 2 ≤ j → j ≤ k →
          2 * C j * Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η ≤ gRate (kraus B K) * j) →
        ∀ t : ℕ, Emt (kraus B K) k t ≤ boundB θ₀ k) := by
  have hex : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (2 ≤ k → StepLe.{u} k C) := by
    intro k
    by_cases hk : 2 ≤ k
    · obtain ⟨C, hC0, hC⟩ := oneStep_le.{u} k hk
      exact ⟨C, hC0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose C hC0 hC using hex
  refine ⟨C, hC0, ?_⟩
  intro d ι _ B K ε η hd h hs
  exact ⟨fun k t hk => Emt_succ_le hk (hC k hk) B K hd h hs t,
    fun T hT hΔ k t hk ht => apriori_a_of hC0 hC B K hd h hs hT hΔ k hk t ht,
    fun θ₀ hθ hvγ k hk hγk hΔ t => apriori_b_of hC B K hd h hs hθ hvγ k hk hγk hΔ t⟩

/-- **Lemma 8(a), threshold form**: for `k ≥ 1`, `T ≥ 0` there is `M` with `u_k(t) ≤ M` whenever `Δ ≤ v + γ`
and `(v + γ) t ≤ T`. -/
theorem apriori_a' (k : ℕ) (hk : 1 ≤ k) (T : ℝ) (hT : 0 ≤ T) : ∃ M : ℝ,
    ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      2 ≤ d → NF B K ε η → ε + η ≤ 1 / 6 →
      Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η ≤ vRate (kraus B K) + gRate (kraus B K) →
      ∀ t : ℕ, (vRate (kraus B K) + gRate (kraus B K)) * t ≤ T → Emt (kraus B K) k t ≤ M := by
  obtain ⟨C, -, hC⟩ := apriori.{u}
  refine ⟨boundA C T k, ?_⟩
  intro d ι _ B K ε η hd h hs hΔ t ht
  exact (hC B K hd h hs).2.1 T hT hΔ k t hk ht

/-- **Lemma 8(b), threshold form**: for `k ≥ 1`, `θ₀ > 0` there is `c > 0` such that `u_k(t) ≤ boundB θ₀ k` for
all `t` whenever `θ₀ v ≤ 2γ`, `η ≤ c` and `Δ ≤ c γ`. -/
theorem apriori_b' (k : ℕ) (hk : 1 ≤ k) (θ₀ : ℝ) (hθ : 0 < θ₀) : ∃ c : ℝ, 0 < c ∧
    ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      2 ≤ d → NF B K ε η → ε + η ≤ 1 / 6 → θ₀ * vRate (kraus B K) ≤ 2 * gRate (kraus B K) → η ≤ c →
      Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η ≤ c * gRate (kraus B K) →
      ∀ t : ℕ, Emt (kraus B K) k t ≤ boundB θ₀ k := by
  obtain ⟨C, hC0, hC⟩ := apriori.{u}
  set S := ∑ j ∈ range (k + 1), C j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => hC0 j
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨1 / ((S + 1) * k), by positivity, ?_⟩
  intro d ι _ B K ε η hd h hs hvγ hη hΔ t
  have hd0 : 0 < d := by omega
  have hγ : 0 ≤ gRate (kraus B K) := Rates.gRate_nonneg h hd
  have hγη : gRate (kraus B K) ≤ η := (Rates.gRate_le_eta1 h hd0).trans (Rates.eta1_le h hd0)
  have hc1 : 1 / ((S + 1) * k) ≤ 1 / k := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hc2 : 1 / ((S + 1) * k) ≤ 1 / (S + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  refine (hC B K hd h hs).2.2 θ₀ hθ hvγ k hk ?_ ?_ t
  · have : gRate (kraus B K) ≤ 1 / k := (hγη.trans hη).trans hc1
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  · intro j hj hjk
    have hCj : C j ≤ S := Finset.single_le_sum (fun i _ => hC0 i) (mem_range.2 (by omega))
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have h1 : 2 * C j * Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η
        ≤ 2 * C j * (1 / (S + 1) * gRate (kraus B K)) :=
      mul_le_mul_of_nonneg_left (hΔ.trans (mul_le_mul_of_nonneg_right hc2 hγ)) (by linarith [hC0 j])
    have h2 : 2 * C j * (1 / (S + 1)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      linarith
    calc 2 * C j * Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η
        ≤ 2 * C j * (1 / (S + 1)) * gRate (kraus B K) := by linarith
      _ ≤ 2 * gRate (kraus B K) := mul_le_mul_of_nonneg_right h2 hγ
      _ ≤ gRate (kraus B K) * j := by nlinarith

end NoisyA.Apriori

end

#print axioms NoisyA.Apriori.hA_mt_le
#print axioms NoisyA.Apriori.oneStep_le
#print axioms NoisyA.Apriori.Emt_succ_le
#print axioms NoisyA.Apriori.chain_step
#print axioms NoisyA.Apriori.apriori_a_of
#print axioms NoisyA.Apriori.apriori_b_of
#print axioms NoisyA.Apriori.apriori
#print axioms NoisyA.Apriori.apriori_a'
#print axioms NoisyA.Apriori.apriori_b'

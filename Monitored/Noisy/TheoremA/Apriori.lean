import Noisy.TheoremA.OneStep
import Noisy.TheoremA.ChainMarkov
import RqcLean.Analysis.Moments
import RqcLean.Analysis.Gronwall

/-!
# Noisy/TheoremA/Apriori: Lemma 8 of `moment_theorem.tex` (a priori moment bounds)

Effect-chain convention of `Noisy/TheoremA/Statement.lean`; `v = vRate`,
`γ = gRate` of `kraus B K`, `Δ = ε³ + εη + η² + (v + γ)/d` (`Rates.Delta`), `u_k(t) = E m̃_k(X_t)` for the chain started
at `X_0 = 1` (`Emt`).

**Main results.**
* `hA_mt_le`: `𝖠_k(m̃) ≤ k(k−1)/2 · m̃_{k−1}` (anchored log-convexity `m̃_a m̃_b ≤ m̃_{a+b−1}`, tex Lemma 3(ii)).
* `oneStep_le` (pointwise one-step inequality; `StepLe k C`): for `k ≥ 2` there is `C_k ≥ 0` such that for `d ≥ 2`,
  `NF B K ε η`, `ε + η ≤ 1/6`, `X ⪰ 0`, `tr X > 0`:
  `E_u m̃_k(Φ*(u†Xu)) ≤ (1 − γk + C_k Δ) m̃_k(X) + (v k(k−1)/2 + γk) m̃_{k−1}(X)`
  (Lemma 5 = `OneStep.oneStep`, `hA_mt_le`, `𝖡_k = −k(m̃_k − m̃_{k−1})`).
* `Emt_succ_le`: `u_k(t+1) ≤ (1 − γk + C_k Δ) u_k(t) + (v k(k−1)/2 + γk) u_{k−1}(t)`.
* `SmallErr c B K ε η`: the hypotheses on one system (`d ≥ 2`, `NF`, `ε + η ≤ 1/6`, `v + γ > 0`) with
  `errScale = (Δ + Δ₂)/(v + γ) + (v + γ) ≤ c`. In Theorem A it holds eventually for every `c > 0`.
* `Emt_le_of_budget` (**Lemma 8**, both cases): for `k ≥ 1` and `H ≥ 0` there are `M` and `c > 0` such that `u_k(t) ≤ M` for
  every system with `SmallErr c` and every `t` with `(v + γ) ∑_{s<t} (1 − γ)^s ≤ H` (`Rqc.rec_budget`, induction on `k`).
-/

open Matrix MeasureTheory Rqc Finset
open scoped ComplexOrder

noncomputable section

namespace NoisyA.Apriori

open ExactEntropyStatement (pathMeasure)
open NoisyStatement (chain effStep chain_posSemidef)
open NoisyA.Rates (Delta errScale)

universe u

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-! ## Log-convexity bound on `𝖠_k` -/

/-- `𝖠_k(m̃) ≤ k(k−1)/2 · m̃_{k−1}` (anchored log-convexity, tex Lemma 3(ii)) -/
theorem hA_mt_le {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) {k : ℕ} (hk : 2 ≤ k) :
    hA (fun j => mt j X) k ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * mt (k - 1) X := by
  have key : ∀ i ∈ range (k - 1), mt (i + 1) X * mt (k - 1 - i) X ≤ mt (k - 1) X := by
    intro i hi
    rw [mem_range] at hi
    have h := mt_mul_le hX hT (by omega : 1 ≤ i + 1) (by omega : 1 ≤ k - 1 - i)
    rwa [show i + 1 + (k - 1 - i) - 1 = k - 1 by omega] at h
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

/-! ## Systems with small errors -/

/-- the hypotheses on one system used in the proof of Theorem A: `d ≥ 2`, the normal form, `ε + η ≤ 1/6`, `v + γ > 0`, and
`errScale = (Δ + Δ₂)/(v + γ) + (v + γ) ≤ c` -/
structure SmallErr (c : ℝ) (B : Mat d) (K : ι → Mat d) (ε η : ℝ) : Prop where
  two_le : 2 ≤ d
  nf : NF B K ε η
  sum_le : ε + η ≤ 1 / 6
  pos : 0 < vRate (kraus B K) + gRate (kraus B K)
  scale_le : errScale d (vRate (kraus B K)) (gRate (kraus B K)) ε η ≤ c

namespace SmallErr

variable {c : ℝ} {B : Mat d} {K : ι → Mat d} {ε η : ℝ}

theorem mono (h : SmallErr c B K ε η) {c' : ℝ} (hc : c ≤ c') : SmallErr c' B K ε η :=
  ⟨h.two_le, h.nf, h.sum_le, h.pos, h.scale_le.trans hc⟩

theorem v_nonneg (h : SmallErr c B K ε η) : 0 ≤ vRate (kraus B K) := Rates.vRate_nonneg _ h.two_le

theorem g_nonneg (h : SmallErr c B K ε η) : 0 ≤ gRate (kraus B K) := Rates.gRate_nonneg h.nf h.two_le

theorem eps_nonneg (h : SmallErr c B K ε η) : 0 ≤ ε :=
  Rates.eps_nonneg h.nf (lt_of_lt_of_le two_pos h.two_le)

theorem eta_nonneg (h : SmallErr c B K ε η) : 0 ≤ η :=
  Rates.eta_nonneg h.nf (lt_of_lt_of_le two_pos h.two_le)

theorem rate_le (h : SmallErr c B K ε η) : vRate (kraus B K) + gRate (kraus B K) ≤ c :=
  (Rates.vg_le_errScale h.v_nonneg h.g_nonneg h.eps_nonneg h.eta_nonneg).trans h.scale_le

theorem Delta_nonneg (h : SmallErr c B K ε η) :
    0 ≤ Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η :=
  Rates.Delta_nonneg h.v_nonneg h.g_nonneg h.eps_nonneg h.eta_nonneg

theorem Delta_add_le (h : SmallErr c B K ε η) :
    Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η + Rates.Delta2 d (vRate (kraus B K)) ε η
      ≤ c * (vRate (kraus B K) + gRate (kraus B K)) :=
  (Rates.Delta_le_errScale h.v_nonneg h.eps_nonneg h.eta_nonneg h.pos).trans
    (mul_le_mul_of_nonneg_right h.scale_le h.pos.le)

theorem Delta_le (h : SmallErr c B K ε η) :
    Delta d (vRate (kraus B K)) (gRate (kraus B K)) ε η ≤ c * (vRate (kraus B K) + gRate (kraus B K)) := by
  have h1 := h.Delta_add_le
  have h2 := Rates.Delta2_nonneg (d := d) h.v_nonneg h.eps_nonneg h.eta_nonneg
  linarith

theorem Delta2_le (h : SmallErr c B K ε η) :
    Rates.Delta2 d (vRate (kraus B K)) ε η ≤ c * (vRate (kraus B K) + gRate (kraus B K)) := by
  have h1 := h.Delta_add_le
  have h2 := h.Delta_nonneg
  linarith

/-- `γ k ≤ 1` when `c ≤ 1/k` -/
theorem g_mul_le (h : SmallErr c B K ε η) {k : ℕ} (hk : 1 ≤ k) (hc : c ≤ 1 / k) :
    gRate (kraus B K) * k ≤ 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : gRate (kraus B K) ≤ 1 / k := by linarith [h.rate_le, h.v_nonneg]
  rwa [le_div_iff₀ hk0] at h1

end SmallErr

/-! ## Lemma 8: a priori bounds under a budget -/

/-- **Lemma 8.** For `k ≥ 1` and `H ≥ 0` there are `M ≥ 1` and `c > 0` such that `u_k(t) ≤ M` for every system with
`SmallErr c` and every `t` with `(v + γ) S_t ≤ H`, `S_t = ∑_{s<t} (1 − γ)^s`. -/
theorem Emt_le_of_budget {H : ℝ} (hH : 0 ≤ H) (k : ℕ) (hk : 1 ≤ k) : ∃ M c : ℝ, 1 ≤ M ∧ 0 < c ∧
    ∀ {d : ℕ} {ι : Type u} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ}, SmallErr c B K ε η →
      ∀ t : ℕ, (vRate (kraus B K) + gRate (kraus B K)) * geoSum (gRate (kraus B K)) t ≤ H →
        Emt (kraus B K) k t ≤ M := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨1, 1, le_rfl, one_pos, ?_⟩
    intro d ι _ B K ε η _ t _
    exact Emt_one_le (kraus B K) t
  | succ k hk ih =>
    obtain ⟨M, c, hM, hc, hbd⟩ := ih
    obtain ⟨C, hC0, hC⟩ := oneStep_le.{u} (k + 1) (by omega)
    have hk0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have hCH : 0 ≤ C * H := mul_nonneg hC0 hH
    refine ⟨2 + 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * M) * H,
      min c (min (1 / ((k + 1 : ℕ) : ℝ)) (1 / (2 * (C * H + 1)))), ?_,
      lt_min hc (lt_min (one_div_pos.2 hk0) (by positivity)), ?_⟩
    · have : 0 ≤ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * M) * H := by positivity
      linarith
    intro d ι _ B K ε η hs t ht
    have hs1 := hs.mono (min_le_left _ _)
    have hs2 := hs.mono ((min_le_right _ _).trans (min_le_left _ _))
    have hs3 := hs.mono ((min_le_right _ _).trans (min_le_right _ _))
    have hv := hs.v_nonneg
    have hγ := hs.g_nonneg
    have hγ1 : gRate (kraus B K) ≤ 1 := Rates.gRate_le_one _
    have hgk := hs2.g_mul_le (by omega : 1 ≤ k + 1) le_rfl
    have hΔ0 := hs.Delta_nonneg
    have hΔ := hs3.Delta_le
    have ha := hs.pos
    have hd0 : 0 < d := lt_of_lt_of_le two_pos hs.two_le
    have hstep := fun s => Emt_succ_le (by omega : 2 ≤ k + 1) hC B K hs.two_le hs.nf hs.sum_le s
    set v := vRate (kraus B K)
    set γ := gRate (kraus B K)
    set Δ := Delta d v γ ε η
    set κ : ℝ := ((k + 1 : ℕ) : ℝ) with hκ
    have hαH : C * Δ * H ≤ (v + γ) / 2 := by
      have h1 : C * H * (1 / (2 * (C * H + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      calc C * Δ * H = C * H * Δ := by ring
        _ ≤ C * H * (1 / (2 * (C * H + 1)) * (v + γ)) := mul_le_mul_of_nonneg_left hΔ hCH
        _ = C * H * (1 / (2 * (C * H + 1))) * (v + γ) := by ring
        _ ≤ 1 / 2 * (v + γ) := mul_le_mul_of_nonneg_right h1 ha.le
        _ = (v + γ) / 2 := by ring
    -- the coefficient of `u_{k}` is at most `(k+1)² (v + γ)`
    have hcoef0 : 0 ≤ v * (κ * (κ - 1) / 2) + γ * κ := by
      have : 0 ≤ κ * (κ - 1) / 2 := div_nonneg (mul_nonneg hk0.le (by linarith)) zero_le_two
      exact add_nonneg (mul_nonneg hv this) (mul_nonneg hγ hk0.le)
    have hcoef : v * (κ * (κ - 1) / 2) + γ * κ ≤ κ ^ 2 * (v + γ) := by
      have e1 : κ * (κ - 1) / 2 ≤ κ ^ 2 := by linarith only [sq_nonneg κ, hk0]
      have e2 : κ ≤ κ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hk0.le hk1
      have h1 := mul_le_mul_of_nonneg_left e1 hv
      have h2 := mul_le_mul_of_nonneg_left e2 hγ
      linarith
    have h := rec_budget (u := fun s => Emt (kraus B K) (k + 1) s) (g := γ) (c := γ * κ) (α := C * Δ)
      (b := κ ^ 2 * (v + γ) * M) (r := v + γ) (H := H) hγ (le_mul_of_one_le_right hγ hk1) hgk
      (mul_nonneg hC0 hΔ0) (by positivity) ha (fun s => Emt_nonneg _ _ s) ht hαH
      (fun s hst => by
        show Emt (kraus B K) (k + 1) (s + 1)
          ≤ (1 - γ * κ + C * Δ) * Emt (kraus B K) (k + 1) s + κ ^ 2 * (v + γ) * M
        have hU : Emt (kraus B K) k s ≤ M :=
          hbd B K hs1 s ((mul_le_mul_of_nonneg_left (geoSum_mono hγ1 hst.le) ha.le).trans ht)
        have h1 := hstep s
        rw [Nat.add_sub_cancel] at h1
        have h2 := mul_le_mul_of_nonneg_left hU hcoef0
        have h3 := mul_le_mul_of_nonneg_right hcoef hM0
        linarith only [h1, h2, h3]) t le_rfl
    refine h.trans (le_of_eq ?_)
    have e0 : Emt (kraus B K) (k + 1) 0 = 1 := Emt_zero hd0 _ (by omega)
    have e1 : 2 * (κ ^ 2 * (v + γ) * M) * H / (v + γ) = 2 * (κ ^ 2 * M) * H := by
      rw [div_eq_iff ha.ne']; ring
    simp only [e0, e1, mul_one]

end NoisyA.Apriori

end

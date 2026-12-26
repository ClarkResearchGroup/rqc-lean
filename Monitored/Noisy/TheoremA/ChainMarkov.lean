import Noisy.ChainNonzeroProof
import Noisy.TheoremA.Statement
import RqcLean.Analysis.Moments
import RqcLean.Matrix.Positive.Loewner
import RqcLean.Matrix.Eigenvalues.TracePower

/-!
# Noisy/TheoremA/ChainMarkov: path-space plumbing for the effect chain

All statements are for a
general finite Kraus family `K : ι → Mat d` (apply with `K := kraus B K'`, `ι := Option ι'`); `Mat d` is
`Matrix (Fin d) (Fin d) ℂ`, `chain K t X V` is `X_t` on the path `V : Fin t → U(d)` (`V 0` is the first step) and
`pathMeasure t` the i.i.d. Haar law of the path.

## Markov step, last step innermost
* `chain_succ_last`: `X_{t+1}(V) = effStep K (V (last t)) (X_t (init V))` (the definition of `chain` peels the first
  step instead; `Rqc.Chain.chain_succ_last`).
* `Pstep K f Y = ∫ f(effStep K u Y) dhaar(u)`: the Markov kernel of the chain (the last step integrated innermost).
* `integral_chain_succ` (**Markov step**): for `f` measurable and bounded on positive semidefinite matrices and a
  positive semidefinite start `X`,
  `∫ f(X_{t+1}) dP_{t+1} = ∫ (Pstep K f)(X_t) dP_t`
  (`Rqc.Chain.integral_chain_succ`, i.e. `Pstep = Rqc.Chain.markovOp haarU (effStep K)`).
* `measurable_Pstep`, `Pstep_abs_le`, `Pstep_nonneg`, `Pstep_le`: `Pstep K f` is measurable and inherits the bounds
  of `f` on the positive semidefinite cone; `integrable_chain_of_bdd`, `integrable_Pstep_chain`: integrability of
  `f(X_t)` and `(Pstep K f)(X_t)`.

## Positivity
* `chain_trace_re_pos_ae`: `tr X_t > 0` almost surely for the chain started at `1` (`tr L = d`); `chain_trace_re_pos_ae_start`
  for a general nonzero positive semidefinite start (`Φ(1) ≠ 0`); `chain_trace_pos_ae_NF` for `kraus B K`.

## Normalised moments `mt k X = m̃_k(X / tr X)`
* `measurable_mt`; `mt_nonneg`, `mt_le_pow` (`0 ≤ mt k X ≤ d^{k-1}` for every `X ⪰ 0`, `k ≥ 1`; if `tr X = 0` then
  `mt k X = 0`, as `x / 0 = 0`), `one_le_mt` (`1 ≤ mt k X` when `tr X > 0`);
* `mt_eq_logConvex`: for `X ⪰ 0`, `tr X > 0`, `k ≥ 1`, `mt k X = Rqc.LogConvex.momentMean x k` with `x_i = d λ_i(X)/tr X`
  (`x ≥ 0`, `∑ x = d`), so all of `Rqc.LogConvex` applies;
* `mt_mono`, `mt_mul_le`, `mt_pow_le`: `m̃_i ≤ m̃_j` (`1 ≤ i ≤ j`), `m̃_a m̃_b ≤ m̃_{a+b-1}` (anchored log-convexity),
  `m̃_k^p ≤ m̃_{pk}`;
* `integrable_mt_chain`, `integrable_step_of_bdd`: integrability along the chain and over one step.

## Tower property
* `tower_mt`: `E[m̃_k(X_{t+1})] = E[(Pstep K m̃_k)(X_t)]`.
-/

open Matrix MeasureTheory Rqc
open scoped ComplexOrder

noncomputable section

namespace NoisyA

open ExactEntropyStatement (pathMeasure)
open NoisyStatement (chain effStep Lst Lfw chain_eq_chain chain_posSemidef effStep_posSemidef
  continuous_effStep_pair continuous_effStep_comp continuous_effStep continuous_chain_start
  measure_chain_eq_zero_aux)

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-! ## The chain on the last coordinate -/

/-- `X_{t+1}(V) = Φ*(U_{t+1}† X_t(V|_{≤ t}) U_{t+1})`: peeling the **last** step. -/
theorem chain_succ_last (K : ι → Mat d) (t : ℕ) (X : Mat d) (V : Fin (t + 1) → UG d) :
    chain K (t + 1) X V = effStep K (V (Fin.last t)) (chain K t X (Fin.init V)) := by
  simp only [chain_eq_chain]
  exact Chain.chain_succ_last (effStep K) t X V

/-- the Markov kernel of the effect chain: `(P f)(Y) = ∫ f(effStep K u Y) dhaar(u)` -/
def Pstep (K : ι → Mat d) (f : Mat d → ℝ) (Y : Mat d) : ℝ := ∫ u, f (effStep K u Y) ∂haarU

/-- `Pstep` is the Markov operator `Rqc.Chain.markovOp` of the effect step -/
theorem Pstep_eq_markovOp (K : ι → Mat d) : Pstep K = Chain.markovOp haarU (effStep K) := rfl

theorem measurable_effStep_pair (K : ι → Mat d) :
    Measurable fun p : Mat d × UG d => effStep K p.2 p.1 :=
  (continuous_effStep_comp K continuous_snd continuous_fst).measurable

theorem measurable_Pstep (K : ι → Mat d) {f : Mat d → ℝ} (hf : Measurable f) :
    Measurable (Pstep K f) := by
  have h : Measurable fun p : Mat d × UG d => f (effStep K p.2 p.1) :=
    hf.comp (measurable_effStep_pair K)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := haarU)).measurable

theorem Pstep_abs_le (K : ι → Mat d) {f : Mat d → ℝ} {C : ℝ}
    (hC : ∀ Y : Mat d, Y.PosSemidef → |f Y| ≤ C) {Y : Mat d} (hY : Y.PosSemidef) :
    |Pstep K f Y| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := (haarU : Measure (UG d)))
    (f := fun u => f (effStep K u Y)) (C := C)
    (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs]
      exact hC _ (effStep_posSemidef K u hY))
  simpa [Pstep, Real.norm_eq_abs] using h

theorem Pstep_nonneg (K : ι → Mat d) {f : Mat d → ℝ} (hf : ∀ Y : Mat d, Y.PosSemidef → 0 ≤ f Y)
    {Y : Mat d} (hY : Y.PosSemidef) : 0 ≤ Pstep K f Y :=
  integral_nonneg fun u => hf _ (effStep_posSemidef K u hY)

theorem Pstep_le (K : ι → Mat d) {f : Mat d → ℝ} {C : ℝ} (hf : ∀ Y : Mat d, Y.PosSemidef → f Y ≤ C)
    (hint : ∀ Y : Mat d, Y.PosSemidef → Integrable (fun u => f (effStep K u Y)) haarU)
    {Y : Mat d} (hY : Y.PosSemidef) : Pstep K f Y ≤ C := by
  have h := integral_mono (hint Y hY) (integrable_const C) (fun u => hf _ (effStep_posSemidef K u hY))
  simpa [Pstep] using h

/-- a measurable function, bounded on the positive semidefinite cone, is integrable along the chain -/
theorem integrable_chain_of_bdd (K : ι → Mat d) {f : Mat d → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ Y : Mat d, Y.PosSemidef → |f Y| ≤ C) {X : Mat d} (hX : X.PosSemidef) (t : ℕ) :
    Integrable (fun V => f (chain K t X V)) (pathMeasure t) := by
  simp only [chain_eq_chain]
  exact Chain.ChainIntegrable.of_bounded (μ := haarU) (continuous_effStep_pair K).measurable
    (A := {Y : Mat d | Y.PosSemidef}) (fun g _ hy => effStep_posSemidef K g hy) hX
    hf.stronglyMeasurable (C := C) (fun y hy => by simpa only [Real.norm_eq_abs] using hC y hy) t

theorem integrable_Pstep_chain (K : ι → Mat d) {f : Mat d → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ Y : Mat d, Y.PosSemidef → |f Y| ≤ C) {X : Mat d} (hX : X.PosSemidef) (t : ℕ) :
    Integrable (fun V => Pstep K f (chain K t X V)) (pathMeasure t) :=
  integrable_chain_of_bdd K (measurable_Pstep K hf) (fun _ hY => Pstep_abs_le K hC hY) hX t

/-- **Markov step on path space** (last step integrated innermost):
`∫ f(X_{t+1}) dP_{t+1} = ∫ (Pf)(X_t) dP_t` for `f` measurable and bounded on the positive semidefinite cone and a
positive semidefinite start. -/
theorem integral_chain_succ (K : ι → Mat d) {f : Mat d → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ Y : Mat d, Y.PosSemidef → |f Y| ≤ C) {X : Mat d} (hX : X.PosSemidef) (t : ℕ) :
    ∫ V, f (chain K (t + 1) X V) ∂(pathMeasure (t + 1))
      = ∫ W, Pstep K f (chain K t X W) ∂(pathMeasure t) := by
  have hi := integrable_chain_of_bdd K hf hC hX (t + 1)
  simp only [chain_eq_chain] at hi ⊢
  exact Chain.integral_chain_succ (μ := haarU) hi

/-! ## Positivity of the trace along the chain -/

/-- `tr X_t > 0` almost surely, for a nonzero positive semidefinite start and `Φ(1) = ∑ K_i K_i† ≠ 0` -/
theorem chain_trace_re_pos_ae_start (hd : 0 < d) (K : ι → Mat d) (hK : Lfw K ≠ 0) {X : Mat d}
    (hX : X.PosSemidef) (hX0 : X ≠ 0) (t : ℕ) :
    ∀ᵐ V ∂(pathMeasure t), 0 < (chain K t X V).trace.re := by
  have hz := measure_chain_eq_zero_aux hd K hK t X hX hX0
  have h : ∀ᵐ V ∂(pathMeasure t), chain K t X V ≠ 0 := measure_eq_zero_iff_ae_notMem.mp hz
  filter_upwards [h] with V hV
  exact NoisyStatement.trace_re_pos_of_ne_zero (chain_posSemidef K t X V hX) hV

/-- `tr X_t > 0` almost surely for the chain started at `1` (normalisation `tr L = d`). -/
theorem chain_trace_re_pos_ae (hd : 2 ≤ d) (K : ι → Mat d) (hL : (Lst K).trace.re = d) (t : ℕ) :
    ∀ᵐ V ∂(pathMeasure t), 0 < (chain K t 1 V).trace.re := by
  have : NeZero d := ⟨by omega⟩
  exact chain_trace_re_pos_ae_start (by omega) K (NoisyStatement.Lfw_ne_zero K (by omega) hL)
    Matrix.PosSemidef.one one_ne_zero t

/-- the same for the normal-form family `kraus B K` -/
theorem chain_trace_pos_ae_NF {B : Mat d} {K : ι → Mat d} {ε η : ℝ} (h : NF B K ε η) (hd : 2 ≤ d) (t : ℕ) :
    ∀ᵐ V ∂(pathMeasure t), 0 < (chain (kraus B K) t 1 V).trace.re :=
  chain_trace_re_pos_ae hd (kraus B K) h.norm t

/-! ## The normalised moments `mt k X` -/

theorem measurable_mt (k : ℕ) : Measurable (mt k : Mat d → ℝ) := by
  unfold mt
  have h1 : Continuous fun X : Mat d => (X ^ k).trace.re :=
    Complex.continuous_re.comp (continuous_id.pow k).matrix_trace
  have h2 : Continuous fun X : Mat d => X.trace.re :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact (measurable_const.mul h1.measurable).div (h2.measurable.pow_const k)

/-- the eigenvalues `x_i = d λ_i / tr X` of `d X / tr X` -/
def eigNorm (X : Mat d) (hX : X.IsHermitian) : Fin d → ℝ := fun i => d * hX.eigenvalues i / X.trace.re

theorem eigNorm_nonneg {X : Mat d} (hX : X.PosSemidef) (i : Fin d) : 0 ≤ eigNorm X hX.1 i :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg d) (hX.eigenvalues_nonneg i)) (Rqc.re_trace_nonneg hX)

theorem eigNorm_sum {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) :
    ∑ i, eigNorm X hX.1 i = d := by
  have h1 := (Rqc.trace_pow_eq_sum hX.1 1).symm
  simp only [pow_one] at h1
  unfold eigNorm
  rw [← Finset.sum_div, ← Finset.mul_sum, h1]
  field_simp

/-- `mt k X = m̃_k` of the eigenvalue vector `x = d λ(X)/tr X` (for `k ≥ 1`) -/
theorem mt_eq_logConvex {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) {k : ℕ} (hk : 1 ≤ k) :
    mt k X = Rqc.LogConvex.momentMean (eigNorm X hX.1) k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hd : (d : ℝ) ≠ 0 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      exfalso
      simp at hT
    · exact Nat.cast_ne_zero.mpr h.ne'
  unfold mt Rqc.LogConvex.momentMean eigNorm
  rw [Rqc.trace_pow_eq_sum hX.1 (j + 1)]
  simp_rw [div_pow, mul_pow]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

/-- `0 ≤ mt k X` for `X ⪰ 0` -/
theorem mt_nonneg {X : Mat d} (hX : X.PosSemidef) (k : ℕ) : 0 ≤ mt k X :=
  div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _) (Rqc.trace_pow_nonneg hX k))
    (pow_nonneg (Rqc.re_trace_nonneg hX) k)

/-- `mt k X = 0` when `tr X = 0` and `k ≥ 1` (`x / 0 = 0`) -/
theorem mt_of_trace_zero {X : Mat d} (h : X.trace.re = 0) {k : ℕ} (hk : 1 ≤ k) : mt k X = 0 := by
  unfold mt
  rw [h, zero_pow (by omega), div_zero]

/-- `mt k X ≤ d^{k-1}` for `X ⪰ 0`, `k ≥ 1` -/
theorem mt_le_pow {X : Mat d} (hX : X.PosSemidef) {k : ℕ} (hk : 1 ≤ k) : mt k X ≤ (d : ℝ) ^ (k - 1) := by
  rcases (Rqc.re_trace_nonneg hX).eq_or_lt with h | hT
  · rw [mt_of_trace_zero h.symm hk]
    exact pow_nonneg (Nat.cast_nonneg d) _
  · have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp at hT
      · exact h
    rw [mt_eq_logConvex hX hT hk]
    exact Rqc.LogConvex.momentMean_le_pow hd (eigNorm_nonneg hX) (eigNorm_sum hX hT) hk

/-- `1 ≤ mt k X` for `X ⪰ 0` with `tr X > 0`, `k ≥ 1` -/
theorem one_le_mt {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ mt k X := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hT
    · exact h
  rw [mt_eq_logConvex hX hT hk]
  exact Rqc.LogConvex.one_le_momentMean hd (eigNorm_nonneg hX) (eigNorm_sum hX hT) k

/-- `|mt k X| ≤ d^{k-1}` on the positive semidefinite cone -/
theorem abs_mt_le {X : Mat d} (hX : X.PosSemidef) {k : ℕ} (hk : 1 ≤ k) : |mt k X| ≤ (d : ℝ) ^ (k - 1) := by
  rw [abs_of_nonneg (mt_nonneg hX k)]
  exact mt_le_pow hX hk

theorem dim_pos_of_trace {X : Mat d} (hT : 0 < X.trace.re) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp at hT
  · exact h

/-- `k ↦ m̃_k(X)` is nondecreasing on `k ≥ 1` (for `X ⪰ 0`, `tr X > 0`) -/
theorem mt_mono {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    mt i X ≤ mt j X := by
  rw [mt_eq_logConvex hX hT hi, mt_eq_logConvex hX hT (hi.trans hij)]
  exact Rqc.LogConvex.momentMean_monotone (dim_pos_of_trace hT) (eigNorm_nonneg hX) (eigNorm_sum hX hT) hij

/-- anchored log-convexity (`Rqc.LogConvex.momentMean_mul_le`): `m̃_a m̃_b ≤ m̃_{a+b-1}` for `a, b ≥ 1` -/
theorem mt_mul_le {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    mt a X * mt b X ≤ mt (a + b - 1) X := by
  rw [mt_eq_logConvex hX hT ha, mt_eq_logConvex hX hT hb, mt_eq_logConvex hX hT (by omega : 1 ≤ a + b - 1)]
  exact Rqc.LogConvex.momentMean_mul_le (dim_pos_of_trace hT) (eigNorm_nonneg hX) (eigNorm_sum hX hT) ha hb

/-- `m̃_k^{p+1} ≤ m̃_{(p+1)k}` for `k ≥ 1` -/
theorem mt_pow_le {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    mt k X ^ (p + 1) ≤ mt ((p + 1) * k) X := by
  induction p with
  | zero => exact le_of_eq (by rw [zero_add, pow_one, one_mul])
  | succ p ih =>
    have h1 : 1 ≤ (p + 1) * k := Nat.mul_pos (Nat.succ_pos p) hk
    have e : (p + 1 + 1) * k = (p + 1) * k + k := by ring
    rw [pow_succ, e]
    generalize (p + 1) * k = N at ih h1 ⊢
    calc mt k X ^ (p + 1) * mt k X ≤ mt N X * mt k X := mul_le_mul_of_nonneg_right ih (mt_nonneg hX k)
      _ ≤ mt (N + k - 1) X := mt_mul_le hX hT h1 hk
      _ ≤ mt (N + k) X := mt_mono hX hT (by omega) (Nat.sub_le _ _)

/-! ### Along the chain -/

theorem integrable_mt_chain (K : ι → Mat d) {X : Mat d} (hX : X.PosSemidef) {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    Integrable (fun V => mt k (chain K t X V)) (pathMeasure t) :=
  integrable_chain_of_bdd K (measurable_mt k) (fun _ hY => abs_mt_le hY hk) hX t

/-- a measurable function, bounded on the positive semidefinite cone, is integrable over one step -/
theorem integrable_step_of_bdd (K : ι → Mat d) {f : Mat d → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ Y : Mat d, Y.PosSemidef → |f Y| ≤ C) {X : Mat d} (hX : X.PosSemidef) :
    Integrable (fun u => f (effStep K u X)) (haarU (d := d)) := by
  have hm : Measurable fun u : UG d => effStep K u X :=
    (continuous_effStep_comp K continuous_id continuous_const).measurable
  exact Integrable.of_bound (hf.comp hm).aestronglyMeasurable C
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hC _ (effStep_posSemidef K u hX))

/-- almost surely along the chain started at `1`: `1 ≤ m̃_k(X_t)` -/
theorem ae_one_le_mt_chain (hd : 2 ≤ d) (K : ι → Mat d) (hL : (Lst K).trace.re = d) {k : ℕ} (hk : 1 ≤ k)
    (t : ℕ) : ∀ᵐ V ∂(pathMeasure t), 1 ≤ mt k (chain K t 1 V) := by
  filter_upwards [chain_trace_re_pos_ae hd K hL t] with V hV
  exact one_le_mt (chain_posSemidef K t 1 V Matrix.PosSemidef.one) hV hk

/-! ## Tower property -/

/-- tower property for a single normalised moment -/
theorem tower_mt (K : ι → Mat d) {X : Mat d} (hX : X.PosSemidef) {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    ∫ V, mt k (chain K (t + 1) X V) ∂(pathMeasure (t + 1))
      = ∫ W, Pstep K (mt k) (chain K t X W) ∂(pathMeasure t) :=
  integral_chain_succ K (measurable_mt k) (fun _ hY => abs_mt_le hY hk) hX t

end NoisyA

end

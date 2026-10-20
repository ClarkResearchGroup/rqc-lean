import ExactEntropy.Noisy.ProofNzero
import ExactEntropy.NoisyA.Statement
import RqcLean.Analysis.Moments
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import RqcLean.Matrix.SpecSum

/-!
# NoisyA/ChainMarkov: path-space plumbing for the effect chain

Module `ChainMarkov` of the Theorem A plan (`writeups/noisy/thmA_formal_plan.md`, §4). All statements are for a
general finite Kraus family `K : ι → Mat d` (apply with `K := kraus B K'`, `ι := Option ι'`); `Mat d` is
`Matrix (Fin d) (Fin d) ℂ`, `chain K t X V` is `X_t` on the path `V : Fin t → U(d)` (`V 0` is the first step) and
`pathMeasure t` the i.i.d. Haar law of the path.

## Markov step, last step innermost
* `chain_succ_last`: `X_{t+1}(V) = effStep K (V (last t)) (X_t (init V))` (the existing `chain_succ` peels the first
  step instead).
* `Pstep K f Y = ∫ f(effStep K u Y) dhaar(u)`: the Markov kernel of the chain (the last step integrated innermost).
* `integral_chain_succ` (**Markov step**): for `f` measurable and bounded on positive semidefinite matrices and a
  positive semidefinite start `X`,
  `∫ f(X_{t+1}) dP_{t+1} = ∫ (Pstep K f)(X_t) dP_t`
  (`piFinSuccAbove` at `Fin.last t` + `integral_prod_symm`).
* `measurable_Pstep`, `Pstep_abs_le`, `Pstep_nonneg`, `Pstep_le`: `Pstep K f` is measurable and inherits the bounds
  of `f` on the positive semidefinite cone; `integrable_chain_of_bdd`, `integrable_Pstep_chain`: integrability of
  `f(X_t)` and `(Pstep K f)(X_t)`.

## Positivity
* `trace_re_pos_of_ne_zero`: `X ⪰ 0`, `X ≠ 0` ⇒ `tr X > 0`.
* `chain_trace_re_pos_ae`: `tr X_t > 0` almost surely for the chain started at `1` (`tr L = d`); `chain_trace_re_pos_ae_start`
  for a general nonzero positive semidefinite start (`Φ(1) ≠ 0`); `chain_trace_pos_ae_NF` for `kraus B K`.

## Normalised moments `mt k X = m̃_k(X / tr X)`
* `measurable_mt`; `mt_nonneg`, `mt_le_pow` (`0 ≤ mt k X ≤ d^{k-1}` for every `X ⪰ 0`, `k ≥ 1`; if `tr X = 0` then
  `mt k X = 0`, as `x / 0 = 0`), `one_le_mt` (`1 ≤ mt k X` when `tr X > 0`);
* `mt_eq_logConvex`: for `X ⪰ 0`, `tr X > 0`, `k ≥ 1`, `mt k X = Rqc.LogConvex.mt x k` with `x_i = d λ_i(X)/tr X`
  (`x ≥ 0`, `∑ x = d`), so all of `NoisyA.LogConvex` applies;
* `mtProd κ X = ∏_{k ∈ κ} mt k X` (multiset of indices): `measurable_mtProd`, `mtProd_nonneg`,
  `mtProd_le` (`≤ d^{∑ (k−1)}`), `one_le_mtProd`, `mtProd_le_mt` (anchored log-convexity `≤ mt (1 + ∑ (k−1)) X`);
* along the chain: `integrable_mt_chain`, `integrable_mtProd_chain`, `ae_one_le_mt_chain`.

## Tower property
* `tower_mt`, `tower_mtProd`: `E[mtProd κ (X_{t+1})] = E[(Pstep K (mtProd κ))(X_t)]`, with `integrable_Pstep_mtProd_chain`
  and the bounds `0 ≤ Pstep K (mtProd κ) Y ≤ d^{∑ (k−1)}` (`Pstep_mtProd_nonneg`, `Pstep_mtProd_le`) for `Y ⪰ 0`.
-/

open Matrix MeasureTheory HaarTwirl
open scoped ComplexOrder

noncomputable section

namespace NoisyA

open ExactEntropyStatement (pathMeasure)
open NoisyStatement (chain effStep Lst Lfw chain_succ chain_posSemidef effStep_posSemidef continuous_chain
  continuous_effStep_comp continuous_effStep continuous_chain_start measure_chain_eq_zero_aux)

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-! ## The chain on the last coordinate -/

/-- `X_{t+1}(V) = Φ*(U_{t+1}† X_t(V|_{≤ t}) U_{t+1})`: peeling the **last** step. -/
theorem chain_succ_last (K : ι → Mat d) (t : ℕ) (X : Mat d) (V : Fin (t + 1) → UG d) :
    chain K (t + 1) X V = effStep K (V (Fin.last t)) (chain K t X (Fin.init V)) := by
  rw [NoisyStatement.chain_split K 1 t X V]
  have h0 : Fin.natAdd t (0 : Fin 1) = Fin.last t := by ext; simp
  show effStep K (V (Fin.natAdd t 0)) (chain K t X fun i => V (Fin.castAdd 1 i)) = _
  rw [h0]
  rfl

/-- the Markov kernel of the effect chain: `(P f)(Y) = ∫ f(effStep K u Y) dhaar(u)` -/
def Pstep (K : ι → Mat d) (f : Mat d → ℝ) (Y : Mat d) : ℝ := ∫ u, f (effStep K u Y) ∂haarU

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
    Integrable (fun V => f (chain K t X V)) (pathMeasure t) :=
  Integrable.of_bound (hf.comp (continuous_chain_start K t X).measurable).aestronglyMeasurable C
    (ae_of_all _ fun V => by
      rw [Real.norm_eq_abs]
      exact hC _ (chain_posSemidef K t X V hX))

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
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => UG d) (Fin.last t)
  have hmp : MeasurePreserving e (pathMeasure (d := d) (t + 1)) (haarU.prod (pathMeasure t)) :=
    measurePreserving_piFinSuccAbove (fun _ => haarU) (Fin.last t)
  let F : UG d × (Fin t → UG d) → ℝ := fun p => f (effStep K p.1 (chain K t X p.2))
  have hF : ∀ V, f (chain K (t + 1) X V) = F (e V) := by
    intro V
    have h1 : (e V).1 = V (Fin.last t) := rfl
    have h2 : (e V).2 = Fin.init V := by
      funext j
      show V ((Fin.last t).succAbove j) = V (Fin.castSucc j)
      rw [Fin.succAbove_last]
    show f (chain K (t + 1) X V) = f (effStep K (e V).1 (chain K t X (e V).2))
    rw [h1, h2, chain_succ_last]
  have hG : Continuous fun p : UG d × (Fin t → UG d) => effStep K p.1 (chain K t X p.2) :=
    continuous_effStep_comp K continuous_fst ((continuous_chain_start K t X).comp continuous_snd)
  have hFm : Measurable F := hf.comp hG.measurable
  have hFi : Integrable F (haarU.prod (pathMeasure t)) :=
    Integrable.of_bound hFm.aestronglyMeasurable C
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]
        exact hC _ (effStep_posSemidef K p.1 (chain_posSemidef K t X p.2 hX)))
  calc ∫ V, f (chain K (t + 1) X V) ∂(pathMeasure (t + 1))
      = ∫ V, F (e V) ∂(pathMeasure (t + 1)) := by simp_rw [hF]
    _ = ∫ p, F p ∂(haarU.prod (pathMeasure t)) := hmp.integral_comp e.measurableEmbedding F
    _ = ∫ W, ∫ u, F (u, W) ∂haarU ∂(pathMeasure t) := integral_prod_symm F hFi
    _ = ∫ W, Pstep K f (chain K t X W) ∂(pathMeasure t) := rfl

/-! ## Positivity of the trace along the chain -/

/-- a nonzero positive semidefinite matrix has positive trace -/
theorem trace_re_pos_of_ne_zero {X : Mat d} (hX : X.PosSemidef) (h : X ≠ 0) : 0 < X.trace.re := by
  have h0 : 0 ≤ X.trace.re := (Complex.nonneg_iff.mp hX.trace_nonneg).1
  rcases h0.eq_or_lt with h' | h'
  · exfalso
    apply h
    apply hX.trace_eq_zero_iff.mp
    apply Complex.ext
    · simpa using h'.symm
    · simpa using ((Complex.nonneg_iff.mp hX.trace_nonneg).2).symm
  · exact h'

/-- `tr X_t > 0` almost surely, for a nonzero positive semidefinite start and `Φ(1) = ∑ K_i K_i† ≠ 0` -/
theorem chain_trace_re_pos_ae_start (hd : 0 < d) (K : ι → Mat d) (hK : Lfw K ≠ 0) {X : Mat d}
    (hX : X.PosSemidef) (hX0 : X ≠ 0) (t : ℕ) :
    ∀ᵐ V ∂(pathMeasure t), 0 < (chain K t X V).trace.re := by
  have hz := measure_chain_eq_zero_aux hd K hK t X hX hX0
  have h : ∀ᵐ V ∂(pathMeasure t), chain K t X V ≠ 0 := measure_eq_zero_iff_ae_notMem.mp hz
  filter_upwards [h] with V hV
  exact trace_re_pos_of_ne_zero (chain_posSemidef K t X V hX) hV

/-- `tr X_t > 0` almost surely for the chain started at `1` (normalisation `tr L = d`). -/
theorem chain_trace_re_pos_ae (hd : 2 ≤ d) (K : ι → Mat d) (hL : (Lst K).trace.re = d) (t : ℕ) :
    ∀ᵐ V ∂(pathMeasure t), 0 < (chain K t 1 V).trace.re := by
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨by omega⟩
  have hK : Lfw K ≠ 0 := by
    intro h
    have := congrArg (fun A => (Matrix.trace A).re) h
    simp only [NoisyStatement.trace_Lfw, hL, Matrix.trace_zero, Complex.zero_re] at this
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
    linarith
  exact chain_trace_re_pos_ae_start hd0 K hK Matrix.PosSemidef.one one_ne_zero t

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

/-- `Re tr Xᵏ = ∑ λᵢᵏ` -/
theorem eig_sum_pow {X : Mat d} (hX : X.IsHermitian) (k : ℕ) :
    ∑ i, hX.eigenvalues i ^ k = (X ^ k).trace.re := by
  have := Rqc.specSum_pow hX k
  rwa [Rqc.specSum_of_isHermitian hX] at this

theorem trace_re_nonneg {X : Mat d} (hX : X.PosSemidef) : 0 ≤ X.trace.re :=
  (Complex.nonneg_iff.mp hX.trace_nonneg).1

theorem trace_pow_re_nonneg {X : Mat d} (hX : X.PosSemidef) (k : ℕ) : 0 ≤ (X ^ k).trace.re := by
  rw [← eig_sum_pow hX.1 k]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (hX.eigenvalues_nonneg i) k

/-- the eigenvalues `x_i = d λ_i / tr X` of `d X / tr X` -/
def eigNorm (X : Mat d) (hX : X.IsHermitian) : Fin d → ℝ := fun i => d * hX.eigenvalues i / X.trace.re

theorem eigNorm_nonneg {X : Mat d} (hX : X.PosSemidef) (i : Fin d) : 0 ≤ eigNorm X hX.1 i :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg d) (hX.eigenvalues_nonneg i)) (trace_re_nonneg hX)

theorem eigNorm_sum {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) :
    ∑ i, eigNorm X hX.1 i = d := by
  have h1 := eig_sum_pow hX.1 1
  simp only [pow_one] at h1
  unfold eigNorm
  rw [← Finset.sum_div, ← Finset.mul_sum, h1]
  field_simp

/-- `mt k X = m̃_k` of the eigenvalue vector `x = d λ(X)/tr X` (for `k ≥ 1`) -/
theorem mt_eq_logConvex {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) {k : ℕ} (hk : 1 ≤ k) :
    mt k X = Rqc.LogConvex.mt (eigNorm X hX.1) k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hd : (d : ℝ) ≠ 0 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      exfalso
      have := hX.trace_nonneg
      simp at hT
    · exact Nat.cast_ne_zero.mpr h.ne'
  unfold mt Rqc.LogConvex.mt eigNorm
  rw [← eig_sum_pow hX.1 (j + 1)]
  simp_rw [div_pow, mul_pow]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

/-- `0 ≤ mt k X` for `X ⪰ 0` -/
theorem mt_nonneg {X : Mat d} (hX : X.PosSemidef) (k : ℕ) : 0 ≤ mt k X :=
  div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _) (trace_pow_re_nonneg hX k))
    (pow_nonneg (trace_re_nonneg hX) k)

/-- `mt k X = 0` when `tr X = 0` and `k ≥ 1` (`x / 0 = 0`) -/
theorem mt_of_trace_zero {X : Mat d} (h : X.trace.re = 0) {k : ℕ} (hk : 1 ≤ k) : mt k X = 0 := by
  unfold mt
  rw [h, zero_pow (by omega), div_zero]

/-- `mt k X ≤ d^{k-1}` for `X ⪰ 0`, `k ≥ 1` -/
theorem mt_le_pow {X : Mat d} (hX : X.PosSemidef) {k : ℕ} (hk : 1 ≤ k) : mt k X ≤ (d : ℝ) ^ (k - 1) := by
  rcases (trace_re_nonneg hX).eq_or_lt with h | hT
  · rw [mt_of_trace_zero h.symm hk]
    exact pow_nonneg (Nat.cast_nonneg d) _
  · have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp at hT
      · exact h
    rw [mt_eq_logConvex hX hT hk]
    exact Rqc.LogConvex.mt_le_pow hd (eigNorm_nonneg hX) (eigNorm_sum hX hT) hk

/-- `1 ≤ mt k X` for `X ⪰ 0` with `tr X > 0`, `k ≥ 1` -/
theorem one_le_mt {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ mt k X := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hT
    · exact h
  rw [mt_eq_logConvex hX hT hk]
  exact Rqc.LogConvex.one_le_mt hd (eigNorm_nonneg hX) (eigNorm_sum hX hT) k

/-- `|mt k X| ≤ d^{k-1}` on the positive semidefinite cone -/
theorem abs_mt_le {X : Mat d} (hX : X.PosSemidef) {k : ℕ} (hk : 1 ≤ k) : |mt k X| ≤ (d : ℝ) ^ (k - 1) := by
  rw [abs_of_nonneg (mt_nonneg hX k)]
  exact mt_le_pow hX hk

/-! ### Products of moments -/

/-- `∏_{k ∈ κ} m̃_k(X/tr X)` for a multiset `κ` of indices -/
def mtProd (κ : Multiset ℕ) (X : Mat d) : ℝ := (κ.map fun k => mt k X).prod

theorem measurable_mtProd (κ : Multiset ℕ) : Measurable (mtProd κ : Mat d → ℝ) := by
  induction κ using Multiset.induction_on with
  | empty =>
    have : (mtProd 0 : Mat d → ℝ) = fun _ => 1 := by funext X; simp [mtProd]
    rw [this]
    exact measurable_const
  | cons a κ ih =>
    have : (mtProd (a ::ₘ κ) : Mat d → ℝ) = fun X => mt a X * mtProd κ X := by
      funext X; simp [mtProd]
    rw [this]
    exact (measurable_mt a).mul ih

theorem mtProd_nonneg {X : Mat d} (hX : X.PosSemidef) (κ : Multiset ℕ) : 0 ≤ mtProd κ X :=
  Multiset.prod_nonneg fun a ha => by
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp ha
    exact mt_nonneg hX k

/-- `∏ m̃_{k_i} ≤ d^{∑ (k_i − 1)}` on the positive semidefinite cone (all `k_i ≥ 1`) -/
theorem mtProd_le {X : Mat d} (hX : X.PosSemidef) (κ : Multiset ℕ) (hκ : ∀ k ∈ κ, 1 ≤ k) :
    mtProd κ X ≤ (d : ℝ) ^ (κ.map (· - 1)).sum := by
  induction κ using Multiset.induction_on with
  | empty => simp [mtProd]
  | cons a κ ih =>
    have ih' := ih fun k hk => hκ k (Multiset.mem_cons_of_mem hk)
    have ha := hκ a (Multiset.mem_cons_self a κ)
    have e : mtProd (a ::ₘ κ) X = mt a X * mtProd κ X := by simp [mtProd]
    rw [e, Multiset.map_cons, Multiset.sum_cons, pow_add]
    exact mul_le_mul (mt_le_pow hX ha) ih' (mtProd_nonneg hX κ) (pow_nonneg (Nat.cast_nonneg d) _)

theorem abs_mtProd_le {X : Mat d} (hX : X.PosSemidef) (κ : Multiset ℕ) (hκ : ∀ k ∈ κ, 1 ≤ k) :
    |mtProd κ X| ≤ (d : ℝ) ^ (κ.map (· - 1)).sum := by
  rw [abs_of_nonneg (mtProd_nonneg hX κ)]
  exact mtProd_le hX κ hκ

/-- `1 ≤ ∏ m̃_{k_i}` when `tr X > 0` -/
theorem one_le_mtProd {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) (κ : Multiset ℕ)
    (hκ : ∀ k ∈ κ, 1 ≤ k) : 1 ≤ mtProd κ X := by
  induction κ using Multiset.induction_on with
  | empty => simp [mtProd]
  | cons a κ ih =>
    have ih' := ih fun k hk => hκ k (Multiset.mem_cons_of_mem hk)
    have ha := one_le_mt hX hT (hκ a (Multiset.mem_cons_self a κ))
    have e : mtProd (a ::ₘ κ) X = mt a X * mtProd κ X := by simp [mtProd]
    rw [e]
    nlinarith

/-- anchored log-convexity (`Rqc.LogConvex.multiset_prod_mt_le`) for matrices:
`∏ m̃_{k_i}(X) ≤ m̃_{1 + ∑ (k_i − 1)}(X)` for `X ⪰ 0` with `tr X > 0` -/
theorem mtProd_le_mt {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) (κ : Multiset ℕ)
    (hκ : ∀ k ∈ κ, 1 ≤ k) : mtProd κ X ≤ mt (1 + (κ.map (· - 1)).sum) X := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hT
    · exact h
  have h := Rqc.LogConvex.multiset_prod_mt_le hd (eigNorm_nonneg hX) (eigNorm_sum hX hT) κ hκ
  have e : κ.map (Rqc.LogConvex.mt (eigNorm X hX.1)) = κ.map fun k => mt k X :=
    Multiset.map_congr rfl fun k hk => (mt_eq_logConvex hX hT (hκ k hk)).symm
  rw [e] at h
  rw [mt_eq_logConvex hX hT (by omega : 1 ≤ 1 + (κ.map (· - 1)).sum)]
  exact h

/-! ### Along the chain -/

theorem integrable_mt_chain (K : ι → Mat d) {X : Mat d} (hX : X.PosSemidef) {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    Integrable (fun V => mt k (chain K t X V)) (pathMeasure t) :=
  integrable_chain_of_bdd K (measurable_mt k) (fun _ hY => abs_mt_le hY hk) hX t

theorem integrable_mtProd_chain (K : ι → Mat d) {X : Mat d} (hX : X.PosSemidef) (κ : Multiset ℕ)
    (hκ : ∀ k ∈ κ, 1 ≤ k) (t : ℕ) :
    Integrable (fun V => mtProd κ (chain K t X V)) (pathMeasure t) :=
  integrable_chain_of_bdd K (measurable_mtProd κ) (fun _ hY => abs_mtProd_le hY κ hκ) hX t

/-- almost surely along the chain started at `1`: `1 ≤ m̃_k(X_t)` -/
theorem ae_one_le_mt_chain (hd : 2 ≤ d) (K : ι → Mat d) (hL : (Lst K).trace.re = d) {k : ℕ} (hk : 1 ≤ k)
    (t : ℕ) : ∀ᵐ V ∂(pathMeasure t), 1 ≤ mt k (chain K t 1 V) := by
  filter_upwards [chain_trace_re_pos_ae hd K hL t] with V hV
  exact one_le_mt (chain_posSemidef K t 1 V Matrix.PosSemidef.one) hV hk

theorem ae_one_le_mtProd_chain (hd : 2 ≤ d) (K : ι → Mat d) (hL : (Lst K).trace.re = d) (κ : Multiset ℕ)
    (hκ : ∀ k ∈ κ, 1 ≤ k) (t : ℕ) : ∀ᵐ V ∂(pathMeasure t), 1 ≤ mtProd κ (chain K t 1 V) := by
  filter_upwards [chain_trace_re_pos_ae hd K hL t] with V hV
  exact one_le_mtProd (chain_posSemidef K t 1 V Matrix.PosSemidef.one) hV κ hκ

/-! ## Tower property -/

theorem Pstep_mtProd_nonneg (K : ι → Mat d) (κ : Multiset ℕ) {Y : Mat d} (hY : Y.PosSemidef) :
    0 ≤ Pstep K (mtProd κ) Y :=
  Pstep_nonneg K (fun _ hZ => mtProd_nonneg hZ κ) hY

theorem Pstep_mtProd_le (K : ι → Mat d) (κ : Multiset ℕ) (hκ : ∀ k ∈ κ, 1 ≤ k) {Y : Mat d}
    (hY : Y.PosSemidef) : Pstep K (mtProd κ) Y ≤ (d : ℝ) ^ (κ.map (· - 1)).sum := by
  refine le_trans (le_abs_self _) (Pstep_abs_le K (fun _ hZ => abs_mtProd_le hZ κ hκ) hY)

theorem integrable_Pstep_mtProd_chain (K : ι → Mat d) {X : Mat d} (hX : X.PosSemidef) (κ : Multiset ℕ)
    (hκ : ∀ k ∈ κ, 1 ≤ k) (t : ℕ) :
    Integrable (fun V => Pstep K (mtProd κ) (chain K t X V)) (pathMeasure t) :=
  integrable_Pstep_chain K (measurable_mtProd κ) (fun _ hY => abs_mtProd_le hY κ hκ) hX t

/-- **Tower property** for products of normalised moments:
`E[∏_{k∈κ} m̃_k(X_{t+1})] = E[(P ∏ m̃_k)(X_t)]`. -/
theorem tower_mtProd (K : ι → Mat d) {X : Mat d} (hX : X.PosSemidef) (κ : Multiset ℕ)
    (hκ : ∀ k ∈ κ, 1 ≤ k) (t : ℕ) :
    ∫ V, mtProd κ (chain K (t + 1) X V) ∂(pathMeasure (t + 1))
      = ∫ W, Pstep K (mtProd κ) (chain K t X W) ∂(pathMeasure t) :=
  integral_chain_succ K (measurable_mtProd κ) (fun _ hY => abs_mtProd_le hY κ hκ) hX t

/-- tower property for a single normalised moment -/
theorem tower_mt (K : ι → Mat d) {X : Mat d} (hX : X.PosSemidef) {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    ∫ V, mt k (chain K (t + 1) X V) ∂(pathMeasure (t + 1))
      = ∫ W, Pstep K (mt k) (chain K t X W) ∂(pathMeasure t) :=
  integral_chain_succ K (measurable_mt k) (fun _ hY => abs_mt_le hY hk) hX t

end NoisyA

end

#print axioms NoisyA.chain_succ_last
#print axioms NoisyA.integral_chain_succ
#print axioms NoisyA.measurable_Pstep
#print axioms NoisyA.chain_trace_re_pos_ae
#print axioms NoisyA.chain_trace_re_pos_ae_start
#print axioms NoisyA.measurable_mt
#print axioms NoisyA.mt_eq_logConvex
#print axioms NoisyA.mt_le_pow
#print axioms NoisyA.one_le_mt
#print axioms NoisyA.mtProd_le
#print axioms NoisyA.mtProd_le_mt
#print axioms NoisyA.integrable_mtProd_chain
#print axioms NoisyA.tower_mtProd
#print axioms NoisyA.tower_mt

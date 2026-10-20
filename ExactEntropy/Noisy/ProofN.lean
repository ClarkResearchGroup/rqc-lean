import ExactEntropy.Noisy.ProofIneq
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import RqcLean.Matrix.SpecSum

/-!
# Theorem N(1): the noise-floor bound for the effect chain started at `1`

Proof of `NoisyStatement.TheoremN1` and `NoisyStatement.TheoremN1explicit`:

* path space: joint continuity of `chain` (`continuous_chain`), positivity (`chain_posSemidef`), and the bridge
  `integral_chain : ∫ f(X_t) dP_t = Ek K t f X` for continuous `f` (Fubini on `Measure.pi`, peeling the first
  coordinate, as in `Rate.integral_cons`);
* `Wy_eq`: `E (tr X_t)² = d² W_t`, `E[d tr X_t² − (tr X_t)²] = d² ŷ_t` (from `SN_succ`);
* `log_d_sub_vNE_le`: `log d − S(X/tr X) ≤ log(d tr X²/(tr X)²)` for `X ⪰ 0`, `tr X > 0` (`S ≥ S₂`, Jensen via
  `log x ≤ x − 1`; zero eigenvalues allowed);
* Markov for `N(X_t)` and for `(Z_t − 1)²` (Chebyshev), and the inclusion of events.
-/

open Matrix MeasureTheory HaarTwirl
open scoped ComplexOrder

noncomputable section

namespace NoisyStatement

open ExactEntropyStatement (U haar pathMeasure)

variable {d : ℕ} {ι : Type*} [Fintype ι]

instance noisyMatrixSecondCountable : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))

instance noisyUGSecondCountable : SecondCountableTopology (UG d) :=
  TopologicalSpace.Subtype.secondCountableTopology _

theorem pathMeasure_eq' (t : ℕ) : pathMeasure (d := d) t = Measure.pi fun _ => haarU := rfl

instance (t : ℕ) : IsProbabilityMeasure (pathMeasure (d := d) t) := by
  rw [pathMeasure_eq']; infer_instance

/-! ## The chain on path space -/

theorem continuous_effStep_comp (K : ι → Matrix (Fin d) (Fin d) ℂ) {Y : Type*} [TopologicalSpace Y]
    {g : Y → UG d} {h : Y → Matrix (Fin d) (Fin d) ℂ} (hg : Continuous g) (hh : Continuous h) :
    Continuous fun y => effStep K (g y) (h y) := by
  unfold effStep
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_const.matrix_mul ((((continuous_coe.comp hg).matrix_conjTranspose).matrix_mul
    hh).matrix_mul (continuous_coe.comp hg))).matrix_mul continuous_const

theorem chain_cons (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) (u : UG d)
    (V : Fin t → UG d) : chain K (t + 1) X (Fin.cons u V) = chain K t (effStep K u X) V := by
  simp only [chain, Fin.cons_zero, Fin.tail_cons]

theorem chain_succ (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ)
    (V : Fin (t + 1) → UG d) : chain K (t + 1) X V = chain K t (effStep K (V 0) X) (Fin.tail V) := by
  simp only [chain]

theorem continuous_chain (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) :
    Continuous fun p : Matrix (Fin d) (Fin d) ℂ × (Fin t → UG d) => chain K t p.1 p.2 := by
  induction t with
  | zero => exact continuous_fst
  | succ t h =>
    have hs : Continuous fun p : Matrix (Fin d) (Fin d) ℂ × (Fin (t + 1) → UG d) => p.2 0 :=
      (continuous_apply (0 : Fin (t + 1))).comp continuous_snd
    have ht : Continuous fun p : Matrix (Fin d) (Fin d) ℂ × (Fin (t + 1) → UG d) => Fin.tail p.2 :=
      continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
    have hE : Continuous fun p : Matrix (Fin d) (Fin d) ℂ × (Fin (t + 1) → UG d) => effStep K (p.2 0) p.1 :=
      continuous_effStep_comp K hs continuous_fst
    have h1 : Continuous fun p : Matrix (Fin d) (Fin d) ℂ × (Fin (t + 1) → UG d) =>
        (effStep K (p.2 0) p.1, Fin.tail p.2) := hE.prodMk ht
    have e : (fun p : Matrix (Fin d) (Fin d) ℂ × (Fin (t + 1) → UG d) => chain K (t + 1) p.1 p.2)
        = (fun q : Matrix (Fin d) (Fin d) ℂ × (Fin t → UG d) => chain K t q.1 q.2)
          ∘ (fun p : Matrix (Fin d) (Fin d) ℂ × (Fin (t + 1) → UG d) => (effStep K (p.2 0) p.1, Fin.tail p.2)) := by
      funext p; exact chain_succ K t p.1 p.2
    rw [e]
    exact h.comp h1

theorem effStep_posSemidef (K : ι → Matrix (Fin d) (Fin d) ℂ) (u : UG d) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosSemidef) : (effStep K u X).PosSemidef := by
  unfold effStep
  exact posSemidef_sum _ fun i _ =>
    (hX.conjTranspose_mul_mul_same (u : Matrix (Fin d) (Fin d) ℂ)).conjTranspose_mul_mul_same (K i)

theorem chain_posSemidef (K : ι → Matrix (Fin d) (Fin d) ℂ) :
    ∀ (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) (V : Fin t → UG d), X.PosSemidef → (chain K t X V).PosSemidef
  | 0, _, _, hX => hX
  | t + 1, _, _, hX => chain_posSemidef K t _ _ (effStep_posSemidef K _ hX)

/-- **Bridge.** `∫ f(X_t) dP_t = E f(X_t)` (Markov form) for continuous `f`. -/
theorem integral_chain (K : ι → Matrix (Fin d) (Fin d) ℂ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ)
    (hf : Continuous f) (t : ℕ) :
    ∀ X : Matrix (Fin d) (Fin d) ℂ, ∫ V, f (chain K t X V) ∂(pathMeasure t) = Ek K t f X := by
  induction t with
  | zero =>
    intro X
    show ∫ V, f X ∂(pathMeasure 0) = f X
    simp
  | succ t ih =>
    intro X
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => UG d) 0
    have hmp : MeasurePreserving e (pathMeasure (d := d) (t + 1)) (haarU.prod (pathMeasure t)) :=
      measurePreserving_piFinSuccAbove (fun _ => haarU) 0
    let F : UG d × (Fin t → UG d) → ℂ := fun p => f (chain K t (effStep K p.1 X) p.2)
    have hF : ∀ V, f (chain K (t + 1) X V) = F (e V) := by
      intro V
      have hV : V = e.symm (e V) := (e.symm_apply_apply V).symm
      conv_lhs => rw [hV]
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp only [F, Fin.insertNthEquiv, Equiv.coe_fn_mk]
      rw [Fin.insertNth_zero', chain_cons]
    have hE : Continuous fun p : UG d × (Fin t → UG d) => effStep K p.1 X :=
      continuous_effStep_comp K continuous_fst continuous_const
    have hFc : Continuous F := hf.comp ((continuous_chain K t).comp (hE.prodMk continuous_snd))
    calc ∫ V, f (chain K (t + 1) X V) ∂(pathMeasure (t + 1)) = ∫ V, F (e V) ∂(pathMeasure (t + 1)) := by
          simp_rw [hF]
      _ = ∫ p, F p ∂(haarU.prod (pathMeasure t)) := hmp.integral_comp e.measurableEmbedding F
      _ = ∫ u, ∫ V, F (u, V) ∂(pathMeasure t) ∂haarU :=
          integral_prod F (hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      _ = Ek K (t + 1) f X := by
          rw [Ek_succ]
          congr 1
          funext u
          show ∫ V, f (chain K t (effStep K u X) V) ∂(pathMeasure t) = _
          exact ih _

/-- real-valued version of the bridge -/
theorem integral_chain_real (K : ι → Matrix (Fin d) (Fin d) ℂ) (g : Matrix (Fin d) (Fin d) ℂ → ℝ)
    (f : Matrix (Fin d) (Fin d) ℂ → ℂ) (hf : Continuous f) (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ)
    (hfg : ∀ V, ((g (chain K t X V) : ℝ) : ℂ) = f (chain K t X V)) :
    ∫ V, g (chain K t X V) ∂(pathMeasure t) = (Ek K t f X).re := by
  rw [← integral_chain K f hf t X]
  simp_rw [← hfg]
  rw [integral_complex_ofReal, Complex.ofReal_re]

theorem continuous_chain_one (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) :
    Continuous fun V : Fin t → UG d => chain K t 1 V :=
  (continuous_chain K t).comp (continuous_const.prodMk continuous_id)

/-! ## Moments of the chain started at `1` -/

theorem Ek_const_mul (K : ι → Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ) :
    ∀ (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ), Ek K t (fun Y => c * f Y) X = c * Ek K t f X
  | 0, _ => rfl
  | t + 1, X => by
    rw [Ek_succ, Ek_succ]
    simp_rw [Ek_const_mul K c f t]
    exact integral_const_mul c _

/-- `E (tr X_t)² = d² W_t` and `E[d tr X_t² − (tr X_t)²] = d² ŷ_t` -/
theorem Wy_eq (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d) :
    ∀ t : ℕ, Ek K t (fun Y => Y.trace ^ 2) 1 = (((d : ℝ) ^ 2 * (Wy K t).1 : ℝ) : ℂ)
      ∧ (d : ℂ) * Ek K t (fun Y => (Y * Y).trace) 1 - Ek K t (fun Y => Y.trace ^ 2) 1
          = (((d : ℝ) ^ 2 * (Wy K t).2 : ℝ) : ℂ)
  | 0 => by
    simp only [Ek_zero, Wy, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
    push_cast
    constructor <;> ring
  | t + 1 => by
    obtain ⟨e1, e2⟩ := SN_succ K hd hL t 1
    obtain ⟨i1, i2⟩ := Wy_eq K hd hL t
    rw [e2, e1, i2, i1]
    simp only [Wy]
    push_cast
    constructor <;> ring

/-! ## Entropy versus purity -/

/-- `∑ μ log μ ≤ log ∑ μ²` for a probability vector `μ ≥ 0` (Jensen; zero entries allowed) -/
theorem sum_mul_log_le_log_sum_sq (μ : Fin d → ℝ) (h0 : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) :
    ∑ i, μ i * Real.log (μ i) ≤ Real.log (∑ i, μ i ^ 2) := by
  set m := ∑ i, μ i ^ 2 with hm
  have hm0 : 0 < m := by
    rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (μ i)).eq_or_lt with h | h
    · exfalso
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (μ i)).mp h.symm
      have : ∑ i, μ i = 0 := Finset.sum_eq_zero fun i hi => pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (hz i hi)
      linarith
    · exact h
  have hterm : ∀ i, μ i * Real.log (μ i) - μ i * Real.log m ≤ μ i ^ 2 / m - μ i := by
    intro i
    rcases (h0 i).eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.log_le_sub_one_of_pos (div_pos h hm0)
      rw [Real.log_div h.ne' hm0.ne'] at this
      have e : μ i ^ 2 / m - μ i = μ i * (μ i / m - 1) := by field_simp
      rw [e, ← mul_sub]
      exact mul_le_mul_of_nonneg_left this h.le
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, ← Finset.sum_div, ← hm,
    div_self hm0.ne'] at hs
  linarith

/-- `log d − S(X/tr X) ≤ log(d tr X² / (tr X)²)` for `X ⪰ 0` with `tr X > 0` -/
theorem log_d_sub_vNE_le {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.PosSemidef) (hT : 0 < Y.trace.re)
    (hd : 0 < d) :
    Real.log d - vNE Y ≤ Real.log (d * (Y * Y).trace.re / Y.trace.re ^ 2) := by
  have h1 := Rqc.specSum_pow hY.1 1
  have h2 := Rqc.specSum_pow hY.1 2
  rw [Rqc.specSum_of_isHermitian hY.1] at h1 h2
  simp only [pow_one] at h1
  rw [sq Y] at h2
  set T := Y.trace.re with hTdef
  set lam := hY.1.eigenvalues with hlam
  have hl0 : ∀ i, 0 ≤ lam i := hY.eigenvalues_nonneg
  unfold vNE
  rw [dite_eq_left_of_eq_true (eq_true hY.1)]
  rw [← hlam, h1]
  set μ : Fin d → ℝ := fun i => lam i / T with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => div_nonneg (hl0 i) hT.le
  have hμ1 : ∑ i, μ i = 1 := by
    simp only [hμ]; rw [← Finset.sum_div, h1, div_self hT.ne']
  have hmsq : ∑ i, μ i ^ 2 = (Y * Y).trace.re / T ^ 2 := by
    simp only [hμ, div_pow]; rw [← Finset.sum_div, h2]
  have hJ := sum_mul_log_le_log_sum_sq μ hμ0 hμ1
  rw [hmsq] at hJ
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hq : 0 < (Y * Y).trace.re / T ^ 2 := by
    rw [← hmsq]
    rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (μ i)).eq_or_lt with h | h
    · exfalso
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (μ i)).mp h.symm
      have : ∑ i, μ i = 0 := Finset.sum_eq_zero fun i hi => pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (hz i hi)
      linarith
    · exact h
  rw [show (d : ℝ) * (Y * Y).trace.re / T ^ 2 = d * ((Y * Y).trace.re / T ^ 2) by ring,
    Real.log_mul hd'.ne' hq.ne']
  have : -∑ i, lam i / T * Real.log (lam i / T) = -∑ i, μ i * Real.log (μ i) := rfl
  linarith

/-! ## Theorem N(1) -/

theorem trace_re_sq_ofReal {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.IsHermitian) :
    ((Y.trace.re ^ 2 : ℝ) : ℂ) = Y.trace ^ 2 := by
  rw [Complex.ofReal_pow, trace_ofReal_re hY]

theorem theoremN1 : TheoremN1 := by
  intro d hd ι _ K hL t
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hdC := natCast_ne_zero' hd
  set P := pathMeasure (d := d) t with hP
  set X : (Fin t → UG d) → Matrix (Fin d) (Fin d) ℂ := fun V => chain K t 1 V with hX
  have hpsd : ∀ V, (X V).PosSemidef := fun V => chain_posSemidef K t 1 V Matrix.PosSemidef.one
  have hherm : ∀ V, (X V).IsHermitian := fun V => (hpsd V).1
  have hXc : Continuous X := continuous_chain_one K t
  have hcont_tr : Continuous fun V => (X V).trace.re :=
    Complex.continuous_re.comp hXc.matrix_trace
  have hcont_q : Continuous fun V => (X V * X V).trace.re :=
    Complex.continuous_re.comp (hXc.matrix_mul hXc).matrix_trace
  have hint : ∀ g : (Fin t → UG d) → ℝ, Continuous g → Integrable g P := fun g hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hW, hyh⟩ := Wy_eq K hd hL t
  -- E Z² = W
  have hZ2 : ∫ V, ((X V).trace.re / d) ^ 2 ∂P = (Wy K t).1 := by
    have := integral_chain_real K (fun Y => (Y.trace.re / d) ^ 2)
      (fun Y => (1 / (d : ℂ) ^ 2) * Y.trace ^ 2) (continuous_const.mul (continuous_id.matrix_trace.pow 2))
      t 1 (fun V => by
        rw [div_pow, Complex.ofReal_div, trace_re_sq_ofReal (hherm V)]
        push_cast; ring)
    rw [this, Ek_const_mul, hW]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have : (1 / (d : ℂ) ^ 2).re = 1 / (d : ℝ) ^ 2 := by
      rw [show (1 / (d : ℂ) ^ 2) = ((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [this]
    field_simp
  -- E N/d² = ŷ
  have hN : ∫ V, (d * (X V * X V).trace.re - (X V).trace.re ^ 2) / (d : ℝ) ^ 2 ∂P = (Wy K t).2 := by
    have := integral_chain_real K (fun Y => (d * (Y * Y).trace.re - Y.trace.re ^ 2) / (d : ℝ) ^ 2)
      (fun Y => (1 / (d : ℂ) ^ 2) * ((d : ℂ) * (Y * Y).trace - Y.trace ^ 2))
      (continuous_const.mul ((continuous_const.mul (continuous_id.matrix_mul continuous_id).matrix_trace).sub
        (continuous_id.matrix_trace.pow 2))) t 1 (fun V => by
        rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, trace_re_sq_ofReal (hherm V),
          trace_ofReal_re (mul_self_isHermitian (hherm V))]
        push_cast; ring)
    rw [this, Ek_const_mul]
    have e : (fun Y : Matrix (Fin d) (Fin d) ℂ => (d : ℂ) * (Y * Y).trace - Y.trace ^ 2)
        = fun Y => (-1 : ℂ) * Y.trace ^ 2 + (d : ℂ) * (Y * Y).trace := by funext Y; ring
    rw [e, Ek_lin2 K hd, show (-1 : ℂ) * Ek K t (fun Y => Y.trace ^ 2) 1
        + (d : ℂ) * Ek K t (fun Y => (Y * Y).trace) 1
        = (d : ℂ) * Ek K t (fun Y => (Y * Y).trace) 1 - Ek K t (fun Y => Y.trace ^ 2) 1 by ring, hyh]
    rw [show (1 / (d : ℂ) ^ 2) * (((d : ℝ) ^ 2 * (Wy K t).2 : ℝ) : ℂ) = (((Wy K t).2 : ℝ) : ℂ) by
      push_cast; field_simp, Complex.ofReal_re]
  -- E Z = 1
  have hZ1 : ∫ V, (X V).trace.re / d ∂P = 1 := by
    have := integral_chain_real K (fun Y => Y.trace.re / d) (fun Y => (1 / (d : ℂ)) * Y.trace)
      (continuous_const.mul continuous_id.matrix_trace) t 1 (fun V => by
        rw [Complex.ofReal_div, trace_ofReal_re (hherm V)]
        push_cast; ring)
    rw [this, Ek_const_mul, Ek_trace K hd, trace_Lst_eq K hL, div_self hdC, one_pow, one_mul,
      Matrix.trace_one, Fintype.card_fin, one_div, inv_mul_cancel₀ hdC, Complex.one_re]
  refine ⟨hZ2, hN, ?_⟩
  intro s u hs0 hs1 hu
  -- the two Markov bounds
  set Z : (Fin t → UG d) → ℝ := fun V => (X V).trace.re / d with hZdef
  set Nf : (Fin t → UG d) → ℝ := fun V => d * (X V * X V).trace.re - (X V).trace.re ^ 2 with hNfdef
  have hNf0 : ∀ V, 0 ≤ Nf V := fun V => by
    have := N_nonneg_re (hherm V); simp only [hNfdef]; linarith
  have hNfc : Continuous Nf := (continuous_const.mul hcont_q).sub (hcont_tr.pow 2)
  have hZc : Continuous Z := hcont_tr.div_const _
  have hENf : ∫ V, Nf V ∂P = (d : ℝ) ^ 2 * (Wy K t).2 := by
    rw [← hN, ← integral_const_mul]
    congr 1; funext V; simp only [hNfdef]; field_simp
  have hEZ1 : ∫ V, (Z V - 1) ^ 2 ∂P = (Wy K t).1 - 1 := by
    have e : (fun V => (Z V - 1) ^ 2) = fun V => (Z V ^ 2 - 2 * Z V) + 1 := by funext V; ring
    have hi2 : Integrable (fun V => Z V ^ 2) P := hint _ (hZc.pow 2)
    have hi1 : Integrable (fun V => 2 * Z V) P := (hint _ hZc).const_mul 2
    have hi3 : Integrable (fun V => Z V ^ 2 - 2 * Z V) P := hi2.sub hi1
    rw [e, integral_add hi3 (integrable_const _), integral_sub hi2 hi1, integral_const_mul]
    simp only [hZdef]
    rw [hZ2, hZ1]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  set c := u * (1 - s) ^ 2 * (d : ℝ) ^ 2 with hc
  have h1s : 0 < 1 - s := by linarith
  have hcpos : 0 < c := by positivity
  have hM1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hNf0) (hint _ hNfc) c
  have hM2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun V => sq_nonneg (Z V - 1))
    (hint _ ((hZc.sub continuous_const).pow 2)) (s ^ 2)
  rw [hENf] at hM1
  rw [hEZ1] at hM2
  -- inclusion of events
  have hsub : {V | Real.log (1 + u) ≤ Real.log d - vNE (chain K t 1 V)}
      ⊆ {V | c ≤ Nf V} ∪ {V | s ^ 2 ≤ (Z V - 1) ^ 2} := by
    intro V hV
    by_cases hB : s ^ 2 ≤ (Z V - 1) ^ 2
    · exact Or.inr hB
    · left
      replace hB := not_le.mp hB
      have habs : |Z V - 1| < s := by
        have := abs_lt_of_sq_lt_sq' hB hs0.le
        exact abs_lt.mpr this
      have hZpos : 1 - s < Z V := by linarith [(abs_lt.mp habs).1]
      have hT : 0 < (X V).trace.re := by
        have : 0 < Z V := by linarith
        simp only [hZdef] at this
        exact (div_pos_iff_of_pos_right hdR).mp this
      have hent := log_d_sub_vNE_le (hpsd V) hT hd0
      have hle : Real.log (1 + u) ≤ Real.log (d * (X V * X V).trace.re / (X V).trace.re ^ 2) :=
        le_trans hV hent
      have hq : 0 < d * (X V * X V).trace.re / (X V).trace.re ^ 2 := by
        have h1 := N_nonneg_re (hherm V)
        have : 0 < (X V).trace.re ^ 2 := by positivity
        apply div_pos _ this
        linarith
      have h1u : 1 + u ≤ d * (X V * X V).trace.re / (X V).trace.re ^ 2 :=
        (Real.log_le_log_iff (by linarith) hq).mp hle
      rw [le_div_iff₀ (by positivity)] at h1u
      have hTZ : (X V).trace.re = d * Z V := by simp only [hZdef]; field_simp
      have hZ2' : (1 - s) ^ 2 ≤ Z V ^ 2 := by
        have : 0 ≤ 1 - s := by linarith
        exact pow_le_pow_left₀ this hZpos.le 2
      show c ≤ Nf V
      simp only [hc, hNfdef]
      rw [hTZ] at h1u ⊢
      nlinarith [mul_le_mul_of_nonneg_left hZ2' (by positivity : (0 : ℝ) ≤ u * (d : ℝ) ^ 2)]
  calc (P {V | Real.log (1 + u) ≤ Real.log d - vNE (chain K t 1 V)}).toReal
      ≤ P.real ({V | c ≤ Nf V} ∪ {V | s ^ 2 ≤ (Z V - 1) ^ 2}) := measureReal_mono hsub
    _ ≤ P.real {V | c ≤ Nf V} + P.real {V | s ^ 2 ≤ (Z V - 1) ^ 2} := measureReal_union_le _ _
    _ ≤ (Wy K t).2 / ((1 - s) ^ 2 * u) + ((Wy K t).1 - 1) / s ^ 2 := by
        gcongr
        · rw [le_div_iff₀ (by positivity)]
          have e : c * P.real {V | c ≤ Nf V}
              = (P.real {V | c ≤ Nf V} * ((1 - s) ^ 2 * u)) * (d : ℝ) ^ 2 := by
            rw [hc]; ring
          rw [e, mul_comm ((d : ℝ) ^ 2) _] at hM1
          exact le_of_mul_le_mul_right hM1 (by positivity)
        · rw [le_div_iff₀ (by positivity)]
          linarith

/-! ## Theorem N(1), explicit form -/

theorem theoremN1explicit : TheoremN1explicit := by
  intro d hd ι _ K hL hp1 t s u hs0 hs1 hu
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hp0 := purity_nonneg K
  have heps := epsK_nonneg K hd
  have hv := vS_nonneg K
  set p := purity K with hpdef
  set ybar := vS K / (1 - p) with hybar
  have hyb0 : 0 ≤ ybar := div_nonneg hv (by linarith)
  -- ŷ_t ≥ 0 (it is an expectation of a nonnegative variable)
  have hyhat0 : ∀ t, 0 ≤ (Wy K t).2 := by
    intro t
    rw [← ((theoremN1 d hd ι K hL t).2.1)]
    refine integral_nonneg fun V => div_nonneg ?_ (by positivity)
    have := N_nonneg_re (chain_posSemidef K t 1 V Matrix.PosSemidef.one).1
    linarith
  have hW1 : ∀ t, 1 ≤ (Wy K t).1 := by
    intro t
    induction t with
    | zero => simp [Wy]
    | succ t ih =>
      show 1 ≤ (Wy K t).1 + epsK K * (Wy K t).2
      nlinarith [hyhat0 t]
  -- y_t = ŷ_t / W_t ≤ ȳ (1 − p^t)
  have hyR : ∀ t, yR K t 1 = (Wy K t).2 / (Wy K t).1 := by
    intro t
    obtain ⟨e1, e2⟩ := Wy_eq K hd hL t
    have hq : (Ek K t (fun Y => (Y * Y).trace) 1).re = ((d : ℝ) ^ 2 * (Wy K t).2 + (d : ℝ) ^ 2 * (Wy K t).1) / d := by
      have : (d : ℂ) * Ek K t (fun Y => (Y * Y).trace) 1
          = (((d : ℝ) ^ 2 * (Wy K t).2 + (d : ℝ) ^ 2 * (Wy K t).1 : ℝ) : ℂ) := by
        have e1' := e1
        have e2' := e2
        push_cast at e1' e2' ⊢
        linear_combination e2' + e1'
      have h2 := congrArg Complex.re this
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
        Complex.ofReal_re] at h2
      rw [eq_div_iff hdR.ne']
      linarith
    unfold yR
    rw [hq, e1, Complex.ofReal_re]
    have := (lt_of_lt_of_le one_pos (hW1 t)).ne'
    field_simp
    ring
  have hP' := (theoremPineq d hd ι K hL).2 1 isHermitian_one (by
    rw [Matrix.trace_one]; simp [Fintype.card_fin]; omega)
  have hy0 : yR K 0 1 = 0 := by
    rw [hyR]; simp [Wy]
  have hgeom : ∀ t, ∑ j ∈ Finset.range t, p ^ j = (1 - p ^ t) / (1 - p) := by
    intro t
    have h1 : p - 1 ≠ 0 := by linarith
    have h2 : 1 - p ≠ 0 := by linarith
    rw [geom_sum_eq hp1.ne, div_eq_div_iff h1 h2]
    ring
  have hy : ∀ t, (Wy K t).2 / (Wy K t).1 ≤ ybar * (1 - p ^ t) := by
    intro t
    have h := (hP' t).2.2.2
    rw [hy0, mul_zero, add_zero, hgeom, hyR] at h
    rw [hybar]
    calc _ ≤ vS K * ((1 - p ^ t) / (1 - p)) := h
      _ = _ := by ring
  have hyle : ∀ t, (Wy K t).2 / (Wy K t).1 ≤ ybar := by
    intro t
    have : 0 ≤ p ^ t := pow_nonneg hp0 t
    nlinarith [hy t]
  -- W_t ≤ exp(t ε ȳ)
  have hWexp : ∀ t, (Wy K t).1 ≤ Real.exp (t * epsK K * ybar) := by
    intro t
    induction t with
    | zero => simp [Wy]
    | succ t ih =>
      have hWpos : 0 < (Wy K t).1 := lt_of_lt_of_le one_pos (hW1 t)
      have hyt : (Wy K t).2 ≤ ybar * (Wy K t).1 := by
        have := hyle t
        rwa [div_le_iff₀ hWpos] at this
      show (Wy K t).1 + epsK K * (Wy K t).2 ≤ Real.exp ((t + 1 : ℕ) * epsK K * ybar)
      calc (Wy K t).1 + epsK K * (Wy K t).2 ≤ (Wy K t).1 * (1 + epsK K * ybar) := by nlinarith
        _ ≤ Real.exp (t * epsK K * ybar) * Real.exp (epsK K * ybar) := by
            apply mul_le_mul ih _ (by positivity) (Real.exp_pos _).le
            linarith [Real.add_one_le_exp (epsK K * ybar)]
        _ = Real.exp ((t + 1 : ℕ) * epsK K * ybar) := by
            rw [← Real.exp_add]; push_cast; ring_nf
  have hyhat : (Wy K t).2 ≤ ybar * (1 - p ^ t) * Real.exp (t * epsK K * ybar) := by
    have hWpos : 0 < (Wy K t).1 := lt_of_lt_of_le one_pos (hW1 t)
    have h1 : (Wy K t).2 ≤ ybar * (1 - p ^ t) * (Wy K t).1 := by
      have := hy t
      rwa [div_le_iff₀ hWpos] at this
    have h2 : 0 ≤ ybar * (1 - p ^ t) := by
      have : p ^ t ≤ 1 := pow_le_one₀ hp0 hp1.le
      nlinarith
    calc _ ≤ ybar * (1 - p ^ t) * (Wy K t).1 := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left (hWexp t) h2
  have hmain := (theoremN1 d hd ι K hL t).2.2 s u hs0 hs1 hu
  have h1s : 0 < 1 - s := by linarith
  refine hmain.trans ?_
  gcongr
  · exact hWexp t

end NoisyStatement

#print axioms NoisyStatement.theoremN1
#print axioms NoisyStatement.theoremN1explicit

import ExactEntropy.Noisy.ProofP
import RqcLean.Matrix.SpecSum

/-!
# Theorem P′: the excess-purity ratio of the effect chain

Proof of `NoisyStatement.TheoremPineq`: positivity (`Ek_nonneg`: `E f(X_t) ≥ 0` in the complex order whenever
`f ≥ 0` on Hermitian matrices), linearity of `Ek` on `span{(tr Y)², tr Y²}` (`Ek_lin2`), the exact recursion in
the basis `(σ, N) = ((tr X)², d tr X² − (tr X)²)` (`SN_succ`), `p ≤ 1` (`purity_le_one`, Cauchy–Schwarz for the
Gram matrix `tr Kᵢ†Kⱼ`), and the real algebra of the one-sided bound.
-/

open Matrix MeasureTheory Rqc
open scoped ComplexOrder

noncomputable section

namespace NoisyStatement

open ExactEntropyStatement (U haar pathMeasure)

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-! ## Hermitian matrices: realness and positivity -/

theorem effStep_isHermitian (K : ι → Matrix (Fin d) (Fin d) ℂ) (u : UG d) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) : (effStep K u X).IsHermitian := by
  unfold effStep IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (isHermitian_conjTranspose_mul_mul (K i)
    (isHermitian_conjTranspose_mul_mul (u : Matrix (Fin d) (Fin d) ℂ) hX)).eq

theorem trace_ofReal_re {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    ((A.trace.re : ℝ) : ℂ) = A.trace := by
  have h : star A.trace = A.trace := by
    rw [← Matrix.trace_conjTranspose, hA.eq]
  exact Complex.conj_eq_iff_re.mp h

theorem mul_self_isHermitian {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) : (A * A).IsHermitian := by
  unfold IsHermitian
  rw [Matrix.conjTranspose_mul, hA.eq]

theorem sigma_nonneg {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) : 0 ≤ A.trace ^ 2 := by
  rw [← trace_ofReal_re hA, ← Complex.ofReal_pow]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- Cauchy–Schwarz: `(tr A)² ≤ d tr A²` for Hermitian `A` -/
theorem N_nonneg_re {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A.trace.re ^ 2 ≤ d * (A * A).trace.re := by
  have h1 := Rqc.specSum_pow hA 1
  have h2 := Rqc.specSum_pow hA 2
  rw [Rqc.specSum_of_isHermitian hA] at h1 h2
  simp only [pow_one] at h1
  rw [sq A] at h2
  rw [← h1, ← h2]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => hA.eigenvalues i)
  simpa using this

theorem N_nonneg {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    0 ≤ (d : ℂ) * (A * A).trace - A.trace ^ 2 := by
  rw [← trace_ofReal_re hA, ← trace_ofReal_re (mul_self_isHermitian hA)]
  have : (d : ℂ) * (((A * A).trace.re : ℝ) : ℂ) - ((A.trace.re : ℝ) : ℂ) ^ 2
      = (((d : ℝ) * (A * A).trace.re - A.trace.re ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  exact Complex.zero_le_real.mpr (by linarith [N_nonneg_re hA])

theorem q_nonneg {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) : 0 ≤ (A * A).trace := by
  have h := (posSemidef_conjTranspose_mul_self A).trace_nonneg
  rwa [hA.eq] at h

theorem integral_nonneg_cplx (g : UG d → ℂ) (hg : ∀ u, 0 ≤ g u) : 0 ≤ ∫ u, g u ∂haarU := by
  have h : g = fun u => (((g u).re : ℝ) : ℂ) := by
    funext u
    apply Complex.ext
    · simp
    · simp [(Complex.nonneg_iff.mp (hg u)).2.symm]
  rw [h, integral_complex_ofReal]
  exact Complex.zero_le_real.mpr (integral_nonneg fun u => (Complex.nonneg_iff.mp (hg u)).1)

/-- positivity of `E f(X_t)` for `f ≥ 0` on Hermitian matrices and a Hermitian start -/
theorem Ek_nonneg (K : ι → Matrix (Fin d) (Fin d) ℂ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ)
    (hf : ∀ Y : Matrix (Fin d) (Fin d) ℂ, Y.IsHermitian → 0 ≤ f Y) :
    ∀ (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ), X.IsHermitian → 0 ≤ Ek K t f X
  | 0, X, hX => hf X hX
  | t + 1, _, hX => integral_nonneg_cplx _ fun u => Ek_nonneg K f hf t _ (effStep_isHermitian K u hX)

/-! ## Linearity on `span{σ, q}` -/

theorem integrable_sq_combo (K : ι → Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) (a b : ℂ) :
    Integrable (fun u : UG d => a * (effStep K u X).trace ^ 2 + b * (effStep K u X * effStep K u X).trace)
      haarU :=
  integrable_haarU_of_continuous _ ((continuous_const.mul ((continuous_effStep K X).matrix_trace.pow 2)).add
    (continuous_const.mul ((continuous_effStep K X).matrix_mul (continuous_effStep K X)).matrix_trace))

theorem Ek_lin2 (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (c1 c2 : ℂ) :
    ∀ (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ),
      Ek K t (fun Y => c1 * Y.trace ^ 2 + c2 * (Y * Y).trace) X
        = c1 * Ek K t (fun Y => Y.trace ^ 2) X + c2 * Ek K t (fun Y => (Y * Y).trace) X := by
  intro t
  induction t with
  | zero => intro X; rfl
  | succ t ih =>
    intro X
    rw [Ek_succ, Ek_succ, Ek_succ]
    simp_rw [ih, (Ek_moments K hd t _).1, (Ek_moments K hd t _).2]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
    · exact (integrable_sq_combo K X _ _).const_mul _
    · exact (integrable_sq_combo K X _ _).const_mul _

/-! ## Scalars under `tr L = d` -/

theorem Lst_isHermitian (K : ι → Matrix (Fin d) (Fin d) ℂ) : (Lst K).IsHermitian := by
  unfold Lst IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (isHermitian_conjTranspose_mul_self (K i)).eq

theorem Lfw_isHermitian (K : ι → Matrix (Fin d) (Fin d) ℂ) : (Lfw K).IsHermitian := by
  unfold Lfw IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (isHermitian_mul_conjTranspose_self (K i)).eq

theorem trace_Lst_eq (K : ι → Matrix (Fin d) (Fin d) ℂ) (hL : (Lst K).trace.re = d) :
    (Lst K).trace = d := by
  rw [← trace_ofReal_re (Lst_isHermitian K), hL]
  simp

theorem trace_sq_sub_one {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hAd : A.trace = d) :
    (A * A).trace = d + (((A - 1) * (A - 1)).trace.re : ℂ) := by
  rw [trace_ofReal_re (mul_self_isHermitian (hA.sub isHermitian_one))]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_one, Fintype.card_fin, hAd]
  ring

theorem trace_sq_sub_one_nonneg (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    0 ≤ ((A - 1) * (A - 1)).trace.re := by
  have h := (posSemidef_conjTranspose_mul_self (A - 1)).trace_nonneg
  rw [(hA.sub isHermitian_one).eq] at h
  exact (Complex.nonneg_iff.mp h).1

theorem vS_nonneg (K : ι → Matrix (Fin d) (Fin d) ℂ) : 0 ≤ vS K :=
  div_nonneg (trace_sq_sub_one_nonneg _ (Lst_isHermitian K)) (Nat.cast_nonneg _)

theorem vF_nonneg (K : ι → Matrix (Fin d) (Fin d) ℂ) : 0 ≤ vF K :=
  div_nonneg (trace_sq_sub_one_nonneg _ (Lfw_isHermitian K)) (Nat.cast_nonneg _)

theorem real_sq_sub_one_pos (hd : 2 ≤ d) : 0 < (d : ℝ) ^ 2 - 1 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

theorem epsK_nonneg (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) : 0 ≤ epsK K :=
  div_nonneg (vF_nonneg K) (real_sq_sub_one_pos hd).le

theorem purity_nonneg (K : ι → Matrix (Fin d) (Fin d) ℂ) : 0 ≤ purity K :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- Cauchy–Schwarz for the Frobenius inner product -/
theorem norm_trace_mul_sq_le (A B : Matrix (Fin d) (Fin d) ℂ) :
    ‖(Aᴴ * B).trace‖ ^ 2 ≤ (Aᴴ * A).trace.re * (Bᴴ * B).trace.re := by
  have hAB : (Aᴴ * B).trace = ∑ p : Fin d × Fin d, star (A p.2 p.1) * B p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
  have hAA : ∀ M : Matrix (Fin d) (Fin d) ℂ, (Mᴴ * M).trace.re = ∑ p : Fin d × Fin d, ‖M p.2 p.1‖ ^ 2 := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [hAB, hAA A, hAA B]
  have h1 : ‖∑ p : Fin d × Fin d, star (A p.2 p.1) * B p.2 p.1‖
      ≤ ∑ p : Fin d × Fin d, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin d × Fin d => ‖A p.2 p.1‖)
    (fun p => ‖B p.2 p.1‖)
  calc _ ≤ (∑ p : Fin d × Fin d, ‖A p.2 p.1‖ * ‖B p.2 p.1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

theorem purity_le_one (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d) :
    purity K ≤ 1 := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hs : (Lst K).trace.re = ∑ i, ((K i)ᴴ * K i).trace.re := by
    unfold Lst; rw [Matrix.trace_sum, Complex.re_sum]
  unfold purity
  rw [div_le_one (by positivity)]
  calc ∑ i, ∑ j, ‖((K i)ᴴ * K j).trace‖ ^ 2
      ≤ ∑ i, ∑ j, ((K i)ᴴ * K i).trace.re * ((K j)ᴴ * K j).trace.re :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_trace_mul_sq_le _ _
    _ = (Lst K).trace.re ^ 2 := by rw [hs, sq, Finset.sum_mul_sum]
    _ = (d : ℝ) ^ 2 := by rw [hL]

theorem uK_eq (K : ι → Matrix (Fin d) (Fin d) ℂ) (hL : (Lst K).trace.re = d) : uK K = (d : ℂ) ^ 2 := by
  unfold uK; rw [trace_Lst_eq K hL]

theorem wK_eq (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d) :
    wK K = d + d * (vS K : ℂ) := by
  unfold wK vS
  rw [trace_sq_sub_one (Lst_isHermitian K) (trace_Lst_eq K hL)]
  push_cast
  field_simp [natCast_ne_zero_of_two_le hd]

theorem w'K_eq (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d) :
    w'K K = d + d * (vF K : ℂ) := by
  unfold w'K vF
  rw [trace_sq_sub_one (Lfw_isHermitian K) (by rw [trace_Lfw]; exact trace_Lst_eq K hL)]
  push_cast
  field_simp [natCast_ne_zero_of_two_le hd]

theorem rK_eq (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) : rK K = (d : ℂ) ^ 2 * (purity K : ℂ) := by
  unfold rK purity
  push_cast
  field_simp [natCast_ne_zero_of_two_le hd]

/-! ## The recursion in the basis `(σ, N)` -/

/-- `S_{t+1} = S_t + ε N_t`, `N_{t+1} = v* S_t + p̂ N_t` (complex form), `N = d tr X² − (tr X)²` -/
theorem SN_succ (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d) (t : ℕ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    Ek K (t + 1) (fun Y => Y.trace ^ 2) X
        = Ek K t (fun Y => Y.trace ^ 2) X
          + (epsK K : ℂ) * (d * Ek K t (fun Y => (Y * Y).trace) X - Ek K t (fun Y => Y.trace ^ 2) X)
      ∧ d * Ek K (t + 1) (fun Y => (Y * Y).trace) X - Ek K (t + 1) (fun Y => Y.trace ^ 2) X
        = (vS K : ℂ) * Ek K t (fun Y => Y.trace ^ 2) X
          + (phat K : ℂ) * (d * Ek K t (fun Y => (Y * Y).trace) X - Ek K t (fun Y => Y.trace ^ 2) X) := by
  obtain ⟨a1, a2⟩ := Ek_moments K hd (t + 1) X
  obtain ⟨b1, b2⟩ := Ek_moments K hd t X
  obtain ⟨h00, h01, h10, h11⟩ := transferM_apply K
  rw [pow_succ'] at a1 a2
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at a1 a2
  rw [a1, a2, b1, b2, h00, h01, h10, h11, uK_eq K hL, wK_eq K hd hL, w'K_eq K hd hL, rK_eq K hd]
  have hd0 := natCast_ne_zero_of_two_le hd
  have hd1 := natCast_sq_sub_one_ne_zero hd
  unfold epsK phat
  push_cast
  constructor <;> (field_simp; ring)

/-! ## Theorem P′ -/

theorem theoremPineq : TheoremPineq := by
  intro d hd ι _ K hL
  refine ⟨purity_le_one K hd hL, ?_⟩
  intro X hX htr
  -- real moments
  set S : ℕ → ℝ := fun t => (Ek K t (fun Y => Y.trace ^ 2) X).re with hSdef
  set Q : ℕ → ℝ := fun t => (Ek K t (fun Y => (Y * Y).trace) X).re with hQdef
  have hSc : ∀ t, Ek K t (fun Y => Y.trace ^ 2) X = (S t : ℂ) := by
    intro t
    have h := Ek_nonneg K _ (fun Y hY => sigma_nonneg hY) t X hX
    apply Complex.ext
    · simp [hSdef]
    · simp [(Complex.nonneg_iff.mp h).2.symm]
  have hQc : ∀ t, Ek K t (fun Y => (Y * Y).trace) X = (Q t : ℂ) := by
    intro t
    have h := Ek_nonneg K _ (fun Y hY => q_nonneg hY) t X hX
    apply Complex.ext
    · simp [hQdef]
    · simp [(Complex.nonneg_iff.mp h).2.symm]
  set Nn : ℕ → ℝ := fun t => d * Q t - S t with hNdef
  have hNn : ∀ t, 0 ≤ Nn t := by
    intro t
    have h := Ek_nonneg K _ (fun Y hY => N_nonneg hY) t X hX
    have e : (fun Y : Matrix (Fin d) (Fin d) ℂ => (d : ℂ) * (Y * Y).trace - Y.trace ^ 2)
        = fun Y => (-1 : ℂ) * Y.trace ^ 2 + (d : ℂ) * (Y * Y).trace := by funext Y; ring
    rw [e, Ek_lin2 K hd, hSc, hQc] at h
    have : (-1 : ℂ) * (S t : ℂ) + (d : ℂ) * (Q t : ℂ) = ((Nn t : ℝ) : ℂ) := by
      simp only [hNdef]; push_cast; ring
    rw [this] at h
    exact Complex.zero_le_real.mp h
  have hrec : ∀ t, S (t + 1) = S t + epsK K * Nn t ∧ Nn (t + 1) = vS K * S t + phat K * Nn t := by
    intro t
    obtain ⟨e1, e2⟩ := SN_succ K hd hL t X
    simp only [hSc, hQc] at e1 e2
    constructor
    · have : ((S (t + 1) : ℝ) : ℂ) = ((S t + epsK K * Nn t : ℝ) : ℂ) := by
        rw [e1]; simp only [hNdef]; push_cast; ring
      exact_mod_cast this
    · have : ((Nn (t + 1) : ℝ) : ℂ) = ((vS K * S t + phat K * Nn t : ℝ) : ℂ) := by
        simp only [hNdef]; push_cast; linear_combination e2
      exact_mod_cast this
  have heps := epsK_nonneg K hd
  have hS0 : 0 < S 0 := by
    have him : X.trace.im = 0 := by rw [← trace_ofReal_re hX]; simp
    have h0 : S 0 = X.trace.re ^ 2 := by
      simp [hSdef, Ek_zero, sq, Complex.mul_re, him]
    rw [h0]
    have : X.trace.re ≠ 0 := by
      intro h; apply htr; rw [← trace_ofReal_re hX, h]; simp
    positivity
  have hSpos : ∀ t, 0 < S t := by
    intro t
    induction t with
    | zero => exact hS0
    | succ t ih => rw [(hrec t).1]; nlinarith [hNn t]
  have hy : ∀ t, yR K t X = Nn t / S t := by
    intro t
    show (d : ℝ) * Q t / S t - 1 = Nn t / S t
    have := (hSpos t).ne'
    simp only [hNdef]
    field_simp
  -- p̂ ≤ p
  have hp1 := purity_le_one K hd hL
  have hp0 := purity_nonneg K
  have hph : phat K ≤ purity K := by
    unfold phat
    rw [div_le_iff₀ (real_sq_sub_one_pos hd)]
    nlinarith [vS_nonneg K, vF_nonneg K]
  -- one step
  have hstep : ∀ t, yR K (t + 1) X ≤ vS K + purity K * yR K t X := by
    intro t
    rw [hy, hy]
    have hSt := hSpos t
    have hSt1 := hSpos (t + 1)
    have hle : S t ≤ S (t + 1) := by rw [(hrec t).1]; nlinarith [hNn t]
    calc Nn (t + 1) / S (t + 1) ≤ Nn (t + 1) / S t :=
          div_le_div_of_nonneg_left (hNn (t + 1)) hSt hle
      _ = vS K + phat K * (Nn t / S t) := by rw [(hrec t).2]; field_simp
      _ ≤ vS K + purity K * (Nn t / S t) := by
          have : 0 ≤ Nn t / S t := div_nonneg (hNn t) hSt.le
          nlinarith
  intro t
  refine ⟨?_, ?_, hstep t, ?_⟩
  · rw [hy]; exact div_nonneg (hNn t) (hSpos t).le
  · rw [hy, hy, (hrec t).1, (hrec t).2]
    have := (hSpos t).ne'
    have h1 : 0 < 1 + epsK K * (Nn t / S t) := by
      have : 0 ≤ Nn t / S t := div_nonneg (hNn t) (hSpos t).le
      nlinarith
    have h2 : S t + epsK K * Nn t ≠ 0 := by nlinarith [hNn t, hSpos t]
    field_simp
  · induction t with
    | zero => simp
    | succ t ih =>
      calc yR K (t + 1) X ≤ vS K + purity K * yR K t X := hstep t
        _ ≤ vS K + purity K * (vS K * ∑ j ∈ Finset.range t, purity K ^ j + purity K ^ t * yR K 0 X) :=
            by nlinarith
        _ = vS K * ∑ j ∈ Finset.range (t + 1), purity K ^ j + purity K ^ (t + 1) * yR K 0 X := by
            have hs : ∑ j ∈ Finset.range (t + 1), purity K ^ j
                = purity K * ∑ j ∈ Finset.range t, purity K ^ j + 1 := by
              rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
              simp only [pow_succ']
            rw [hs, pow_succ']
            ring

end NoisyStatement

#print axioms NoisyStatement.theoremPineq

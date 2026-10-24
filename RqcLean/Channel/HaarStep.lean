import RqcLean.Haar.Twirl2
import RqcLean.Circuit.Chain
import RqcLean.Channel.Kraus

/-!
# The Haar-twirled step `X ↦ B† U† X U B` and its trace moments

The effect chain of a single Kraus operator `B` (the special case `K = fun _ : Unit => B` of
`RqcLean/Channel/Kraus`, `step_eq_krausAdj`) under independent Haar unitaries `U`; the Haar-measure content is in
`RqcLean/Haar/*`. The namespace is `Rqc.HaarStep`: `step`, `Ex`, `zetaP`, `zetaM`, …

`Ex B t f X` is `E f(X_t)` for the chain started at `X_0 = X`, with `t` independent Haar
unitaries.  It is the `t`-fold Markov operator `Rqc.Chain.markovOpPow haarU (step B) t` of the one-step
map `step B` (the chain has `G = UG d`, `μ = haarU`, `φ = step B`); the moment
recursion below follows from the one-step twirl identities by plain induction (`Ex_succ`), with no
product-measure or independence machinery.

## Results
* `step_eq_krausAdj`: `step B U X = Φ*(U† X U)` for the Kraus family `fun _ : Unit => B`;
* `Ex_zero`, `Ex_succ`, `Ex_const_mul`: the recursion `E f(X_{t+1}) = ∫ E f(X_t) at step B U X dU`;
* `trace_step`, `trace_step_sq`: `tr (step B U X) = tr (A U† X U)` and `tr (step B U X)² = tr (A V A V)`,
  `A = B B†`, `V = U† X U`;
* `Ex_trace` (`2 ≤ d`): `E tr X_t = (tr A / d)^t tr X_0`;
* `Ex_trace_sq` (`2 ≤ d`): the pair `(E (tr X_t)², E tr X_t²)` is `½[(s+q) ζ₊^t ± (s−q) ζ₋^t]` with
  `ζ± = zetaP A, zetaM A` (`s = (tr X)²`, `q = tr X²`);
* `var_Z`: `Var Z_t` for `Z_t = tr X_t / d`, `X_0 = 1`, `tr A = d`.

`step` is the step of the Haar-twirled walk with a fixed effect operator `B`; `Ex_trace_sq` is the target of
a consistency check from the exact moment formulas for a general Kraus family with one operator.
-/

open MeasureTheory Matrix

noncomputable section

namespace Rqc.HaarStep

variable {d : ℕ}

/-- one step `X ↦ B† (U† X U) B` -/
def step (B : Matrix (Fin d) (Fin d) ℂ) (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  star B * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ)) * B

/-- the step is the effect step `X ↦ Φ*(U† X U)` of the one-operator Kraus family `fun _ : Unit => B`
(`Rqc.krausAdj`) -/
theorem step_eq_krausAdj (B : Matrix (Fin d) (Fin d) ℂ) (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    step B U X = krausAdj (fun _ : Unit => B)
      ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * X * (U : Matrix (Fin d) (Fin d) ℂ)) := by
  unfold krausAdj
  refine Eq.trans ?_ (Fintype.sum_unique (ι := Unit) (M := Matrix (Fin d) (Fin d) ℂ) _).symm
  rfl

/-- `E f(X_t)`, `X_0 = X`: the `t`-fold Markov operator of `step B` under Haar measure -/
noncomputable def Ex (B : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  Chain.markovOpPow haarU (step B) t f X

theorem Ex_zero (B : Matrix (Fin d) (Fin d) ℂ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ) (X) :
    Ex B 0 f X = f X := rfl

theorem Ex_succ (B : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ) (X) :
    Ex B (t + 1) f X = ∫ U : UG d, Ex B t f (step B U X) ∂haarU := by
  unfold Ex
  rw [Chain.markovOpPow_succ']
  rfl

theorem Ex_const_mul (B : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ)
    (t : ℕ) (X) : Ex B t (fun Y => c * f Y) X = c * Ex B t f X := by
  unfold Ex
  have := congrFun (Chain.markovOpPow_smul (μ := haarU) (φ := step B) c t f) X
  simpa only [smul_eq_mul] using this

/-- `tr (step B U X) = tr (A U† X U)`, `A = B B†` -/
theorem trace_step (B : Matrix (Fin d) (Fin d) ℂ) (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    (step B U X).trace
      = (B * star B * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace := by
  unfold step
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `tr (step B U X)² = tr (A V A V)`, `V = U† X U` -/
theorem trace_step_sq (B : Matrix (Fin d) (Fin d) ℂ) (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    (step B U X * step B U X).trace
      = (B * star B * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
          * (B * star B) * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace := by
  unfold step
  set V : Matrix (Fin d) (Fin d) ℂ := star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ)
    with hV
  rw [show star B * V * B * (star B * V * B) = star B * (V * B * (star B * (V * B))) by
        simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm,
    show V * B * (star B * (V * B)) * star B = V * (B * star B * (V * (B * star B))) by
        simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- the two eigenvalues of the one-step moment map -/
noncomputable def zetaP (A : Matrix (Fin d) (Fin d) ℂ) : ℂ := (A.trace ^ 2 + (A * A).trace) / (d * (d + 1))
noncomputable def zetaM (A : Matrix (Fin d) (Fin d) ℂ) : ℂ := (A.trace ^ 2 - (A * A).trace) / (d * (d - 1))

/-- **Degree-one moment.** `E tr X_t = (tr A / d)^t tr X_0`. -/
theorem Ex_trace (B : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∀ (t : ℕ) (X), Ex B t (fun Y => Y.trace) X = ((B * star B).trace / d) ^ t * X.trace := by
  intro t
  induction t with
  | zero => intro X; simp [Ex_zero]
  | succ t ih =>
    intro X
    rw [Ex_succ]
    simp_rw [ih, trace_step]
    rw [integral_const_mul, integral_trace_conj _ _ (by omega), pow_succ]
    ring

/-- **Degree-two moments.** With `s = (tr X)²`, `q = tr X²`, the pair `(E s_t, E q_t)` is
`½[(s+q) ζ₊^t ± (s−q) ζ₋^t]`. -/
theorem Ex_trace_sq (B : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∀ (t : ℕ) (X),
      Ex B t (fun Y => Y.trace ^ 2) X
          = (zetaP (B * star B) ^ t + zetaM (B * star B) ^ t) / 2 * X.trace ^ 2
            + (zetaP (B * star B) ^ t - zetaM (B * star B) ^ t) / 2 * (X * X).trace
      ∧ Ex B t (fun Y => (Y * Y).trace) X
          = (zetaP (B * star B) ^ t - zetaM (B * star B) ^ t) / 2 * X.trace ^ 2
            + (zetaP (B * star B) ^ t + zetaM (B * star B) ^ t) / 2 * (X * X).trace := by
  set A := B * star B with hA
  -- the one-step coefficients and their relation to ζ±
  have hd1 : (d : ℂ) + 1 ≠ 0 := by
    intro h; have : ((d : ℝ) + 1 : ℝ) = 0 := by exact_mod_cast h
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd2 : (d : ℂ) - 1 ≠ 0 := by
    intro h; have : ((d : ℝ) - 1 : ℝ) = 0 := by exact_mod_cast h
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd21 : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (d : ℂ) ^ 2 - 1 = (d + 1) * (d - 1) := by ring
    rw [this]; exact mul_ne_zero hd1 hd2
  have hx : (d * A.trace ^ 2 - (A * A).trace) / (d * (d ^ 2 - 1)) = (zetaP A + zetaM A) / 2 := by
    unfold zetaP zetaM; field_simp; ring
  have hy : (d * (A * A).trace - A.trace ^ 2) / (d * (d ^ 2 - 1)) = (zetaP A - zetaM A) / 2 := by
    unfold zetaP zetaM; field_simp; ring
  intro t
  induction t with
  | zero => intro X; constructor <;> simp [Ex_zero]
  | succ t ih =>
    intro X
    have ih1 : ∀ Y, Ex B t (fun Y => Y.trace ^ 2) Y = _ := fun Y => (ih Y).1
    have ih2 : ∀ Y, Ex B t (fun Y => (Y * Y).trace) Y = _ := fun Y => (ih Y).2
    have hint1 : Integrable (fun U : UG d =>
        (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ^ 2) haarU :=
      integrable_haarU_of_continuous _ ((continuous_const.matrix_mul (continuous_V X)).matrix_trace.pow 2)
    have hint2 : Integrable (fun U : UG d =>
        (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ)) * A
          * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace) haarU :=
      integrable_haarU_of_continuous _
        (((continuous_const.matrix_mul (continuous_V X)).matrix_mul continuous_const).matrix_mul
          (continuous_V X)).matrix_trace
    have h1 := integral_trace_conj_sq A X hd
    have h2 := integral_trace_conj_AVAV A X hd
    rw [hx, hy] at h1 h2
    constructor
    · rw [Ex_succ]
      simp_rw [ih1, trace_step, trace_step_sq, ← hA]
      rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
        h1, h2]
      simp only [pow_succ]; ring
    · rw [Ex_succ]
      simp_rw [ih2, trace_step, trace_step_sq, ← hA]
      rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
        h1, h2]
      simp only [pow_succ]; ring

/-- **Var Z_t closed form.**  For `Z_t = tr X_t / d`, `X_0 = 1`, `tr A = d`, `tr A² = d + p₂`:
`Var Z_t = (d+1)/(2d) · (1 + p₂/(d(d+1)))^t + (d−1)/(2d) · (1 − p₂/(d(d−1)))^t − 1`. -/
theorem var_Z (B : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (p2 : ℂ)
    (hA1 : (B * star B).trace = d) (hA2 : (B * star B * (B * star B)).trace = d + p2) (t : ℕ) :
    Ex B t (fun Y => (Y.trace / d) ^ 2) 1 - (Ex B t (fun Y => Y.trace / d) 1) ^ 2
      = (d + 1) / (2 * d) * (1 + p2 / (d * (d + 1))) ^ t
        + (d - 1) / (2 * d) * (1 - p2 / (d * (d - 1))) ^ t - 1 := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd2 : (d : ℂ) - 1 ≠ 0 := by
    intro h; have : ((d : ℝ) - 1 : ℝ) = 0 := by exact_mod_cast h
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have e1 : (fun Y : Matrix (Fin d) (Fin d) ℂ => (Y.trace / d) ^ 2)
      = fun Y => (1 / (d : ℂ) ^ 2) * Y.trace ^ 2 := by funext Y; ring
  have e2 : (fun Y : Matrix (Fin d) (Fin d) ℂ => Y.trace / d)
      = fun Y => (1 / (d : ℂ)) * Y.trace := by funext Y; ring
  rw [e1, e2, Ex_const_mul, Ex_const_mul, Ex_trace B hd, (Ex_trace_sq B hd t 1).1]
  have hzP : zetaP (B * star B) = 1 + p2 / (d * (d + 1)) := by
    unfold zetaP; rw [hA1, hA2]; field_simp; ring
  have hzM : zetaM (B * star B) = 1 - p2 / (d * (d - 1)) := by
    unfold zetaM; rw [hA1, hA2]; field_simp; ring
  rw [hzP, hzM, hA1, Matrix.trace_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
  field_simp
  ring

end Rqc.HaarStep

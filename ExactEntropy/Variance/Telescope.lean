import ExactEntropy.Rate.ZStep

/-!
# Variance telescoping (law of total variance) over the walk

`Rate.X_cons : X (t+1) (cons u V) = step B u (X t V)`, so `u = U 0` is the newest step of the
forward chain and conditioning on `V` is the Doob filtration.  With `K u Y = step B u Y
= Bᴴ uᴴ Y u B`:
* `P1 f Y = ∫ f (K u Y) du`, `Pk f k = P^k f` (`Pk f (k+1) = Pk (P1 f) k`);
* `tower : E f(X_{j+s}) = E Pk f s (X_j)`;
* `var_succ : pvar (t+1) (f∘X_{t+1}) = E cvar f (X_t) + pvar t (P1 f ∘ X_t)`;
* `var_telescope : pvar t (f∘X_t) = Σ_{j<t} E cvar (P^{t-1-j} f) (X_j)`.
Sanity check of indices (t = 2): `Var f(X_2) = E cvar f (X_1) + Var (P1 f)(X_1)`
`= E cvar f (X_1) + E cvar (P1 f) (X_0) + Var (P²f)(X_0)` and the last term is `0`; the terms are
`j = 1` (power `t-1-j = 0`) and `j = 0` (power `1`), matching the formula.
-/

open MeasureTheory Matrix HaarTwirl

noncomputable section

namespace Variance

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `P f (Y) = ∫ f (Bᴴ uᴴ Y u B) du` -/
def P1 (f : Matrix (Fin d) (Fin d) ℂ → ℝ) (Y : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∫ u, f (HaarTwirl.step B u Y) ∂haarU

/-- `P^k f` -/
def Pk (f : Matrix (Fin d) (Fin d) ℂ → ℝ) : ℕ → Matrix (Fin d) (Fin d) ℂ → ℝ
  | 0 => f
  | k + 1 => Pk (P1 B f) k

/-- conditional variance of one step from `Y` -/
def cvar (f : Matrix (Fin d) (Fin d) ℂ → ℝ) (Y : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∫ u, f (HaarTwirl.step B u Y) ^ 2 ∂haarU - (P1 B f Y) ^ 2

omit B in
/-- variance of `h` under the path measure -/
def pvar (t : ℕ) (h : (Fin t → UG d) → ℝ) : ℝ :=
  ∫ V, h V ^ 2 ∂Walk.P t - (∫ V, h V ∂Walk.P t) ^ 2

variable {B}

theorem Pk_zero (f : Matrix (Fin d) (Fin d) ℂ → ℝ) : Pk B f 0 = f := rfl
theorem Pk_succ (f : Matrix (Fin d) (Fin d) ℂ → ℝ) (k : ℕ) : Pk B f (k + 1) = Pk B (P1 B f) k := rfl

theorem continuous_step : Continuous fun p : UG d × Matrix (Fin d) (Fin d) ℂ =>
    HaarTwirl.step B p.1 p.2 := by
  have hu : Continuous fun p : UG d × Matrix (Fin d) (Fin d) ℂ =>
      (p.1 : Matrix (Fin d) (Fin d) ℂ) := HaarTwirl.continuous_coe.comp continuous_fst
  have hY : Continuous fun p : UG d × Matrix (Fin d) (Fin d) ℂ => p.2 := continuous_snd
  have h1 : Continuous fun p : UG d × Matrix (Fin d) (Fin d) ℂ =>
      star (p.1 : Matrix (Fin d) (Fin d) ℂ) * p.2 * (p.1 : Matrix (Fin d) (Fin d) ℂ) :=
    (hu.star.matrix_mul hY).matrix_mul hu
  have h2 : Continuous fun p : UG d × Matrix (Fin d) (Fin d) ℂ =>
      star B * (star (p.1 : Matrix (Fin d) (Fin d) ℂ) * p.2 * (p.1 : Matrix (Fin d) (Fin d) ℂ)) :=
    continuous_const.matrix_mul h1
  exact h2.matrix_mul continuous_const

instance : LocallyCompactSpace (Matrix (Fin d) (Fin d) ℂ) :=
  inferInstanceAs (LocallyCompactSpace (Fin d → Fin d → ℂ))

theorem continuous_int_step {g : Matrix (Fin d) (Fin d) ℂ → ℝ} (hg : Continuous g) :
    Continuous fun Y => ∫ u, g (HaarTwirl.step B u Y) ∂haarU := by
  have hc : Continuous (Function.uncurry fun (Y : Matrix (Fin d) (Fin d) ℂ) (u : UG d) =>
      g (HaarTwirl.step B u Y)) := by
    have hs : Continuous fun p : Matrix (Fin d) (Fin d) ℂ × UG d => (p.2, p.1) :=
      continuous_snd.prodMk continuous_fst
    have h1 := hg.comp ((continuous_step (B := B)).comp hs)
    exact h1
  have h := continuous_parametric_integral_of_continuous (μ := haarU (d := d))
    (X := Matrix (Fin d) (Fin d) ℂ) (Y := UG d) hc isCompact_univ
  simpa only [Measure.restrict_univ] using h

theorem continuous_P1 {f : Matrix (Fin d) (Fin d) ℂ → ℝ} (hf : Continuous f) :
    Continuous (P1 B f) := continuous_int_step hf

theorem continuous_Pk {f : Matrix (Fin d) (Fin d) ℂ → ℝ} (hf : Continuous f) (k : ℕ) :
    Continuous (Pk B f k) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (continuous_P1 hf)

/-- one peeling step for an observable of `X_{t+1}` -/
theorem integral_X_succ {g : Matrix (Fin d) (Fin d) ℂ → ℝ} (hg : Continuous g) (t : ℕ) :
    ∫ V, g (Walk.X B (t + 1) V) ∂Walk.P (t + 1)
      = ∫ V, ∫ u, g (HaarTwirl.step B u (Walk.X B t V)) ∂haarU ∂Walk.P t := by
  have := Rate.integral_cons (d := d) t (fun V => g (Walk.X B (t + 1) V))
    (hg.comp (Walk.continuous_X B (t + 1)))
  rw [this]
  simp_rw [Rate.X_cons]

theorem tower {f : Matrix (Fin d) (Fin d) ℂ → ℝ} (hf : Continuous f) (s j : ℕ) :
    ∫ V, f (Walk.X B (j + s) V) ∂Walk.P (j + s) = ∫ V, Pk B f s (Walk.X B j V) ∂Walk.P j := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih =>
    rw [← add_assoc, integral_X_succ hf, Pk_succ, ← ih (continuous_P1 hf)]
    rfl

theorem integrable_comp {t : ℕ} {g : Matrix (Fin d) (Fin d) ℂ → ℝ} (hg : Continuous g) :
    Integrable (fun V => g (Walk.X B t V)) (Walk.P t) :=
  Walk.gs_integrable_of_continuous _ (hg.comp (Walk.continuous_X B t))

/-- `E g² − (E g)² = E (g − E g)²` on a probability space -/
theorem sq_integral_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (h1 : Integrable g μ) (h2 : Integrable (fun x => g x ^ 2) μ) :
    ∫ x, (g x - ∫ y, g y ∂μ) ^ 2 ∂μ = ∫ x, g x ^ 2 ∂μ - (∫ x, g x ∂μ) ^ 2 := by
  set m := ∫ y, g y ∂μ
  have : ∀ x, (g x - m) ^ 2 = g x ^ 2 - (2 * m) * g x + m ^ 2 := fun x => by ring
  simp_rw [this]
  have h3 : Integrable (fun x => g x ^ 2 - (2 * m) * g x) μ := h2.sub (h1.const_mul _)
  rw [integral_add h3 (integrable_const _), integral_sub h2 (h1.const_mul _),
    integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- `pvar` is the variance `∫ (h − ∫h)²` -/
theorem pvar_eq {t : ℕ} {h : (Fin t → UG d) → ℝ} (hh : Continuous h) :
    pvar t h = ∫ V, (h V - ∫ W, h W ∂Walk.P t) ^ 2 ∂Walk.P t := by
  unfold pvar
  rw [sq_integral_sub _ (Walk.gs_integrable_of_continuous _ hh)
    (Walk.gs_integrable_of_continuous _ (hh.pow 2))]

theorem cvar_nonneg {f : Matrix (Fin d) (Fin d) ℂ → ℝ} (hf : Continuous f)
    (Y : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ cvar B f Y := by
  have hc : Continuous fun u : UG d => f (HaarTwirl.step B u Y) := by
    have h1 := hf.comp ((continuous_step (B := B)).comp
      (continuous_id.prodMk (continuous_const (y := Y))))
    exact h1
  unfold cvar P1
  rw [← sq_integral_sub _ (Walk.gs_integrable_of_continuous _ hc)
    (Walk.gs_integrable_of_continuous _ (hc.pow 2))]
  exact integral_nonneg fun _ => sq_nonneg _

theorem pvar_nonneg {t : ℕ} {h : (Fin t → UG d) → ℝ} (hh : Continuous h) : 0 ≤ pvar t h := by
  rw [pvar_eq hh]; exact integral_nonneg fun _ => sq_nonneg _

theorem continuous_cvar {f : Matrix (Fin d) (Fin d) ℂ → ℝ} (hf : Continuous f) :
    Continuous (cvar B f) := by
  unfold cvar
  refine Continuous.sub ?_ ((continuous_P1 hf).pow 2)
  exact continuous_int_step (hf.pow 2)

theorem var_succ {f : Matrix (Fin d) (Fin d) ℂ → ℝ} (hf : Continuous f) (t : ℕ) :
    pvar (t + 1) (f ∘ Walk.X B (t + 1))
      = ∫ V, cvar B f (Walk.X B t V) ∂Walk.P t + pvar t (P1 B f ∘ Walk.X B t) := by
  have hf2 : Continuous fun Y => f Y ^ 2 := hf.pow 2
  have hP := continuous_P1 (B := B) hf
  unfold pvar
  simp only [Function.comp]
  rw [integral_X_succ hf2, integral_X_succ hf]
  have hin : Integrable (fun V => ∫ u, f (HaarTwirl.step B u (Walk.X B t V)) ^ 2 ∂haarU)
      (Walk.P t) := integrable_comp (t := t) (g := fun Y => ∫ u, f (HaarTwirl.step B u Y) ^ 2 ∂haarU)
    (continuous_int_step (hf.pow 2))
  have hP2 : Integrable (fun V => P1 B f (Walk.X B t V) ^ 2) (Walk.P t) :=
    integrable_comp (hP.pow 2)
  have hc : ∫ V, cvar B f (Walk.X B t V) ∂Walk.P t
      = ∫ V, ∫ u, f (HaarTwirl.step B u (Walk.X B t V)) ^ 2 ∂haarU ∂Walk.P t
        - ∫ V, P1 B f (Walk.X B t V) ^ 2 ∂Walk.P t := by
    unfold cvar
    exact integral_sub hin hP2
  rw [hc]
  simp only [P1]
  ring

theorem pvar_zero (h : (Fin 0 → UG d) → ℝ) : pvar 0 h = 0 := by
  unfold pvar
  have h0 : ∀ V : Fin 0 → UG d, h V = h default := fun V => congrArg h (Subsingleton.elim _ _)
  simp_rw [h0]
  simp only [integral_const, probReal_univ, one_smul]
  ring

theorem var_telescope {f : Matrix (Fin d) (Fin d) ℂ → ℝ} (hf : Continuous f) (t : ℕ) :
    pvar t (f ∘ Walk.X B t)
      = ∑ j ∈ Finset.range t, ∫ V, cvar B (Pk B f (t - 1 - j)) (Walk.X B j V) ∂Walk.P j := by
  induction t generalizing f with
  | zero => simp [pvar_zero]
  | succ t ih =>
    rw [var_succ hf, ih (continuous_P1 hf), Finset.sum_range_succ, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < t := Finset.mem_range.mp hj
      have : t + 1 - 1 - j = (t - 1 - j) + 1 := by omega
      rw [this, Pk_succ]
    · have : t + 1 - 1 - t = 0 := by omega
      rw [this, Pk_zero]

#print axioms tower
#print axioms var_succ
#print axioms var_telescope
#print axioms cvar_nonneg
#print axioms pvar_eq

end Variance

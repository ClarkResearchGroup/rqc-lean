import ExactEntropy.Walk.Chain
import RqcLean.Probability.Integrable

/-!
# Markov operator and variance telescope of the walk

The walk `X_t` is an `Rqc.Chain` (`Walk/Chain.lean`): `G = U(d)`, `μ = haarU`, `φ = step B`.  With
`step B u Y = Bᴴ uᴴ Y u B` this file names its Markov operator in the notation of the variance tower:
* `P1 B f Y = ∫ f (step B u Y) du` (`= Chain.kernel haarU (step B) f Y`, `P1_eq_kernel`);
* `Pk B f k = P^k f` (`= Chain.kernelPow haarU (step B) k f`; `Pk_succ`: first step innermost,
  `Pk_succ'`: last step outermost);
* `cvar B f Y`, the variance of one step from `Y` (`= Chain.cvar`, `cvar_eq`);
* `pvar t h`, the variance of `h` under the path measure `Walk.P t`.

The generic results of `Rqc.Chain`, in the orientation of `Walk.X` (newest gate in slot `0`), for an
observable `f` with `V ↦ f (X B t V)` continuous for every `t` (`hf` below; for a continuous `f` this is
`hf.comp (Walk.continuous_X B t)`, for window-regular observables see `WinReg.continuous_X`,
`WinCont.comp_X`):
* `integral_X_succ`: `E g(X_{t+1}) = E (P1 g)(X_t)`;
* `tower : E f(X_{j+s}) = E (P^s f)(X_j)`;
* `var_telescope : pvar t (f∘X_t) = Σ_{j<t} E cvar (P^{t-1-j} f) (X_j)`.
Index check (`t = 2`): `Var f(X_2) = E cvar f (X_1) + Var (P1 f)(X_1)
= E cvar f (X_1) + E cvar (P1 f) (X_0) + Var (P²f)(X_0)` and the last term is `0`; the terms are
`j = 1` (power `t-1-j = 0`) and `j = 0` (power `1`).
-/

open MeasureTheory Matrix Rqc

noncomputable section

namespace Variance

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `P f (Y) = ∫ f (Bᴴ uᴴ Y u B) du` -/
def P1 (f : Matrix (Fin d) (Fin d) ℂ → ℝ) (Y : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∫ u, f (HaarTwirl.step B u Y) ∂haarU

/-- `P^k f` -/
def Pk (f : Matrix (Fin d) (Fin d) ℂ → ℝ) (k : ℕ) : Matrix (Fin d) (Fin d) ℂ → ℝ :=
  Chain.kernelPow haarU (HaarTwirl.step B) k f

/-- conditional variance of one step from `Y` -/
def cvar (f : Matrix (Fin d) (Fin d) ℂ → ℝ) (Y : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∫ u, f (HaarTwirl.step B u Y) ^ 2 ∂haarU - (P1 B f Y) ^ 2

omit B in
/-- variance of `h` under the path measure -/
def pvar (t : ℕ) (h : (Fin t → UG d) → ℝ) : ℝ :=
  ∫ V, h V ^ 2 ∂Walk.P t - (∫ V, h V ∂Walk.P t) ^ 2

theorem P1_eq_kernel (f : Matrix (Fin d) (Fin d) ℂ → ℝ) :
    P1 B f = Chain.kernel haarU (HaarTwirl.step B) f := rfl

theorem cvar_eq (f : Matrix (Fin d) (Fin d) ℂ → ℝ) :
    cvar B f = Chain.cvar haarU (HaarTwirl.step B) f := rfl

variable {B}

theorem Pk_zero (f : Matrix (Fin d) (Fin d) ℂ → ℝ) : Pk B f 0 = f := rfl
theorem Pk_succ (f : Matrix (Fin d) (Fin d) ℂ → ℝ) (k : ℕ) : Pk B f (k + 1) = Pk B (P1 B f) k := rfl

theorem Pk_succ' (f : Matrix (Fin d) (Fin d) ℂ → ℝ) (k : ℕ) : Pk B f (k + 1) = P1 B (Pk B f k) :=
  Chain.kernelPow_succ' _ _ _ _

/-- `pvar` is the variance `∫ (h − ∫h)²` -/
theorem pvar_eq {t : ℕ} {h : (Fin t → UG d) → ℝ} (hh : Continuous h) :
    pvar t h = ∫ V, (h V - ∫ W, h W ∂Walk.P t) ^ 2 ∂Walk.P t := by
  unfold pvar
  rw [Rqc.sq_integral_sub _ (Rqc.integrable_of_continuous _ hh)
    (Rqc.integrable_of_continuous _ (hh.pow 2))]

/-! ## The generic Markov results along the walk -/

/-- one peeling step for an observable of `X_{t+1}` -/
theorem integral_X_succ {g : Matrix (Fin d) (Fin d) ℂ → ℝ}
    (hg : ∀ t, Continuous fun V => g (Walk.X B t V)) (t : ℕ) :
    ∫ V, g (Walk.X B (t + 1) V) ∂Walk.P (t + 1)
      = ∫ V, ∫ u, g (HaarTwirl.step B u (Walk.X B t V)) ∂haarU ∂Walk.P t := by
  rw [Walk.integral_X_eq_chain B g (t + 1),
    Chain.integral_chain_succ (Walk.chainIntegrable_of_continuous_X B hg (t + 1))]
  exact (Walk.integral_X_eq_chain B (P1 B g) t).symm

/-- **Tower property**: `E f(X_{j+s}) = E (P^s f)(X_j)` -/
theorem tower {f : Matrix (Fin d) (Fin d) ℂ → ℝ} (hf : ∀ t, Continuous fun V => f (Walk.X B t V))
    (s j : ℕ) :
    ∫ V, f (Walk.X B (j + s) V) ∂Walk.P (j + s) = ∫ V, Pk B f s (Walk.X B j V) ∂Walk.P j := by
  rw [Walk.integral_X_eq_chain B f (j + s), Walk.integral_X_eq_chain B (Pk B f s) j]
  exact Chain.tower (Walk.chainIntegrable_of_continuous_X B hf) j s

/-- **Exact variance telescope** (Doob decomposition of `f(X_t)`):
`pvar t (f ∘ X_t) = ∑_{j<t} E cvar (P^{t-1-j} f) (X_j)`.  This is `Rqc.Chain.var_telescope_sub`. -/
theorem var_telescope {f : Matrix (Fin d) (Fin d) ℂ → ℝ}
    (hf : ∀ t, Continuous fun V => f (Walk.X B t V)) (t : ℕ) :
    pvar t (f ∘ Walk.X B t)
      = ∑ j ∈ Finset.range t, ∫ V, cvar B (Pk B f (t - 1 - j)) (Walk.X B j V) ∂Walk.P j := by
  have h2 : ∀ t, Continuous fun V => (fun y => f y ^ 2) (Walk.X B t V) := fun t => (hf t).pow 2
  have h := Chain.var_telescope_sub (Walk.chainIntegrable_of_continuous_X B hf)
    (Walk.chainIntegrable_of_continuous_X B h2) t
  have e1 := Walk.integral_X_eq_chain B (fun y => f y ^ 2) t
  have e2 := Walk.integral_X_eq_chain B f t
  have e3 : ∀ j, ∫ V, cvar B (Pk B f (t - 1 - j)) (Walk.X B j V) ∂Walk.P j
      = ∫ g, Chain.cvar haarU (HaarTwirl.step B) (Chain.kernelPow haarU (HaarTwirl.step B) (t - 1 - j) f)
          (Chain.chain (HaarTwirl.step B) 1 j g) ∂(Measure.pi fun _ : Fin j => haarU) :=
    fun j => Walk.integral_X_eq_chain B (cvar B (Pk B f (t - 1 - j))) j
  simp_rw [e3]
  rw [← h]
  unfold pvar
  simp only [Function.comp, e1, e2]

end Variance

#print axioms Variance.var_telescope
#print axioms Variance.tower
#print axioms Variance.pvar_eq

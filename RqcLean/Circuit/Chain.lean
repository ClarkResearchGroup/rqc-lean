import RqcLean.Probability.Path
import RqcLean.Probability.Integrable
import Mathlib.Probability.Moments.Variance

/-!
# Markov chains driven by i.i.d. random gates

The common abstraction behind the Haar walk `X_{t+1} = B† U† X_t U B` and the noisy effect chain
`X_s = Φ*(U_s† X_{s-1} U_s)`.  The setting is a probability measure `μ` on a space `G` of gates and a
one-step map `φ : G → S → S`; all declarations live in the namespace `Rqc.Chain`.

## Definitions
* `chain φ x t g`: the state after applying the gates `g 0, g 1, …, g (t-1)` in this order, started
  at `x`.  Peeling the first gate is `chain_succ` (definitional), peeling the last gate is
  `chain_succ_last` / `chain_snoc`.
* `kernel μ φ f x = ∫ f (φ g x) dμ(g)`: the Markov operator, and `kernelPow μ φ t f`: its `t`-fold
  iterate (`kernelPow_succ`: first step outermost; `kernelPow_succ'`: last step outermost).
* `cvar μ φ h y = kernel (h²) y - (kernel h y)²`: the variance of one step started at `y`
  (`cvar_eq_integral`, `cvar_nonneg`, and Jensen `kernel_sq_le : (kernel h y)² ≤ kernel (h²) y`).
* `ChainIntegrable μ φ x f`: `f(X_s)` is integrable on the path space `μ^{⊗s}` for every `s`.

## Results (abstract, for a fixed start `x` and `f` with `ChainIntegrable μ φ x f`)
* `integral_chain_succ`: `∫ f(X_{t+1}) dμ^{t+1} = ∫ (kernel f)(X_t) dμ^t` (Fubini, last gate innermost);
* `integral_chain`: `∫ f(X_t) dμ^t = kernelPow μ φ t f x`;
* `tower`: `∫ f(X_{j+s}) dμ^{j+s} = ∫ (kernelPow s f)(X_j) dμ^j`;
* `var_succ`, `var_telescope_sub`, `var_telescope`: the exact Doob variance telescope
  `Var f(X_t) = ∑_{j<t} E[cvar (kernelPow (t-1-j) f) (X_j)]`, also as `variance_telescope` for
  Mathlib's `ProbabilityTheory.variance` and as `var_telescope_explicit` with the one-step variances
  written out.
No continuity or measurability is used in these; the closure of the hypotheses under `kernel`
(`ChainIntegrable.kernel`, `ChainIntegrable.kernel_sq`) is derived from Fubini and Jensen.

## Concrete hypotheses
* `ChainIntegrable.of_continuous_comp`, `ChainIntegrable.of_continuous`: `G` compact second countable,
  `φ` jointly continuous, `f` continuous (no compactness of `S` needed: `G = UG d`,
  `S = Matrix (Fin d) (Fin d) ℂ`); with the corollaries `integral_chain_of_continuous`,
  `tower_of_continuous`, `var_telescope_of_continuous`.
* `ChainIntegrable.of_bounded`: `φ` jointly measurable, `f` strongly measurable and bounded on a
  `φ`-invariant set `A` containing the start (e.g. the positive semidefinite cone).

## Linearity
`kernel_smul`, `kernelPow_smul`: scalar multiples pass through the Markov operator and its iterates.

## Reversed labelling
`chain_comp_rev_cons`, `integral_comp_rev`: `X_{t+1}(cons u V) = φ u (X_t V)` (newest gate first, the
orientation of `Walk.X`) is `chain` composed with `Fin.rev`, and the path measure is invariant under
`Fin.rev`, so all statements above transfer to that orientation.  `eq_chain_comp_rev` recognises such a
newest-first process as a chain, `integral_eq_chain` is the resulting identity of path integrals, and
`ChainIntegrable.of_continuous_process` the integrability criterion.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Rqc

namespace Chain

variable {G S : Type*}

/-! ## The chain -/

/-- `chain φ x t g`: the state after the gates `g 0, g 1, …, g (t-1)` have been applied in this
order to the start state `x`, i.e. `chain φ x (t+1) g = chain φ (φ (g 0) x) t (Fin.tail g)`. -/
def chain (φ : G → S → S) : S → (t : ℕ) → (Fin t → G) → S
  | x, 0, _ => x
  | x, t + 1, g => chain φ (φ (g 0) x) t (Fin.tail g)

/-- the empty chain is the start state -/
@[simp] theorem chain_zero (φ : G → S → S) (x : S) (g : Fin 0 → G) : chain φ x 0 g = x := rfl

/-- peeling the **first** gate -/
theorem chain_succ (φ : G → S → S) (x : S) (t : ℕ) (g : Fin (t + 1) → G) :
    chain φ x (t + 1) g = chain φ (φ (g 0) x) t (Fin.tail g) := rfl

/-- peeling the first gate of `Fin.cons u V` -/
@[simp] theorem chain_cons (φ : G → S → S) (x : S) {t : ℕ} (u : G) (V : Fin t → G) :
    chain φ x (t + 1) (Fin.cons u V : Fin (t + 1) → G) = chain φ (φ u x) t V := by
  rw [chain_succ]; simp

/-- peeling the **last** gate -/
theorem chain_succ_last (φ : G → S → S) :
    ∀ (t : ℕ) (x : S) (g : Fin (t + 1) → G),
      chain φ x (t + 1) g = φ (g (Fin.last t)) (chain φ x t (Fin.init g))
  | 0, x, g => rfl
  | t + 1, x, g => by
    rw [chain_succ, chain_succ_last φ t, chain_succ φ x t (Fin.init g)]
    rfl

/-- peeling the last gate of `Fin.snoc V u` -/
@[simp] theorem chain_snoc (φ : G → S → S) (x : S) {t : ℕ} (V : Fin t → G) (u : G) :
    chain φ x (t + 1) (Fin.snoc V u : Fin (t + 1) → G) = φ u (chain φ x t V) := by
  rw [chain_succ_last]; simp

/-! ## The Markov operator -/

section Kernel

variable [MeasurableSpace G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- the Markov operator of one step: `kernel μ φ f x = ∫ f (φ g x) dμ(g)` -/
def kernel (μ : Measure G) (φ : G → S → S) (f : S → E) (x : S) : E := ∫ g, f (φ g x) ∂μ

/-- the `t`-fold iterate of `kernel`; the first application is the innermost one
(`kernelPow μ φ (t+1) f = kernelPow μ φ t (kernel μ φ f)`, see also `kernelPow_succ'`) -/
def kernelPow (μ : Measure G) (φ : G → S → S) : ℕ → (S → E) → S → E
  | 0, f => f
  | t + 1, f => kernelPow μ φ t (kernel μ φ f)

variable (μ : Measure G) (φ : G → S → S)

@[simp] theorem kernelPow_zero (f : S → E) : kernelPow μ φ 0 f = f := rfl

/-- `P^{t+1} f = P^t (P f)`: the first step is the innermost one -/
theorem kernelPow_succ (t : ℕ) (f : S → E) :
    kernelPow μ φ (t + 1) f = kernelPow μ φ t (kernel μ φ f) := rfl

/-- `P^{t+1} f = P (P^t f)` -/
theorem kernelPow_succ' (t : ℕ) (f : S → E) :
    kernelPow μ φ (t + 1) f = kernel μ φ (kernelPow μ φ t f) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih => rw [kernelPow_succ, ih]; rfl

/-- scalar multiples pass through the Markov operator -/
theorem kernel_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜)
    (f : S → E) : kernel μ φ (fun y => c • f y) = fun y => c • kernel μ φ f y :=
  funext fun _ => integral_smul c _

/-- scalar multiples pass through the iterates of the Markov operator -/
theorem kernelPow_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜)
    (t : ℕ) (f : S → E) : kernelPow μ φ t (fun y => c • f y) = fun y => c • kernelPow μ φ t f y := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih => rw [kernelPow_succ, kernel_smul, ih, kernelPow_succ]

end Kernel

/-- the conditional variance of one step started at `y`:
`cvar μ φ h y = kernel (h²) y - (kernel h y)²`, which is `∫ (h (φ g y) - kernel h y)² dμ(g)`
(`cvar_eq_integral`). -/
def cvar [MeasurableSpace G] (μ : Measure G) (φ : G → S → S) (h : S → ℝ) (y : S) : ℝ :=
  kernel μ φ (fun z => h z ^ 2) y - kernel μ φ h y ^ 2

section Cvar

variable [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] (φ : G → S → S)

/-- the conditional variance is the variance of `h (φ g y)` under `g ∼ μ`, when `h ∘ φ(·) y` and its
square are integrable -/
theorem cvar_eq_integral {h : S → ℝ} {y : S} (h1 : Integrable (fun g => h (φ g y)) μ)
    (h2 : Integrable (fun g => h (φ g y) ^ 2) μ) :
    cvar μ φ h y = ∫ g, (h (φ g y) - kernel μ φ h y) ^ 2 ∂μ := by
  have := sq_integral_sub μ h1 h2
  simpa only [cvar, kernel] using this.symm

/-- the conditional variance is nonnegative (under the integrability of `h (φ g y)` and its square) -/
theorem cvar_nonneg {h : S → ℝ} {y : S} (h1 : Integrable (fun g => h (φ g y)) μ)
    (h2 : Integrable (fun g => h (φ g y) ^ 2) μ) : 0 ≤ cvar μ φ h y := by
  rw [cvar_eq_integral μ φ h1 h2]
  exact integral_nonneg fun _ => sq_nonneg _

/-- **Jensen for the Markov operator**: `(P h)² ≤ P (h²)` pointwise (under the integrability of
`h (φ g y)` and its square) -/
theorem kernel_sq_le {h : S → ℝ} {y : S} (h1 : Integrable (fun g => h (φ g y)) μ)
    (h2 : Integrable (fun g => h (φ g y) ^ 2) μ) :
    kernel μ φ h y ^ 2 ≤ kernel μ φ (fun z => h z ^ 2) y :=
  sub_nonneg.mp (cvar_nonneg μ φ h1 h2)

end Cvar

/-! ## Path space: Fubini with the last gate innermost -/

section Path

variable [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] (φ : G → S → S)
  {E : Type*} [NormedAddCommGroup E]

/-- `f` is **integrable along the chain** started at `x`: `f (X_s)` is integrable on the path space
`μ^{⊗s}` for every `s`. -/
def ChainIntegrable (x : S) (f : S → E) : Prop :=
  ∀ s : ℕ, Integrable (fun g : Fin s → G => f (chain φ x s g)) (Measure.pi fun _ : Fin s => μ)

variable {μ φ}

/-- an integrable function on `μ^{⊗(t+1)}`, written with the last coordinate split off, is integrable
on `μ ⊗ μ^{⊗t}` (the measurable equivalence `Fin (t+1) → G ≃ G × (Fin t → G)` preserves measure) -/
theorem integrable_snoc_prod {t : ℕ} {h : (Fin (t + 1) → G) → E}
    (hh : Integrable h (Measure.pi fun _ : Fin (t + 1) => μ)) :
    Integrable (fun p : G × (Fin t → G) => h (Fin.snoc p.2 p.1))
      (μ.prod (Measure.pi fun _ : Fin t => μ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => G) (Fin.last t)
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (t + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin t => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last t)
  let F : G × (Fin t → G) → E := fun p => h (Fin.snoc p.2 p.1)
  have hF : ∀ U, h U = F (e U) := by
    intro U
    have h1 : (e U).1 = U (Fin.last t) := rfl
    have h2 : (e U).2 = Fin.init U := by
      funext j
      show U ((Fin.last t).succAbove j) = U (Fin.castSucc j)
      rw [Fin.succAbove_last]
    show h U = h (Fin.snoc (e U).2 (e U).1)
    rw [h1, h2, Fin.snoc_init_self]
  have hcomp : Integrable (F ∘ e) (Measure.pi fun _ : Fin (t + 1) => μ) := by
    have : (F ∘ e) = h := funext fun U => (hF U).symm
    rw [this]; exact hh
  exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hcomp

/-- the integrand of the last step, as a function on `G × (Fin t → G)` -/
theorem integrable_step_prod {x : S} {f : S → E} (hf : ChainIntegrable μ φ x f) (t : ℕ) :
    Integrable (fun p : G × (Fin t → G) => f (φ p.1 (chain φ x t p.2)))
      (μ.prod (Measure.pi fun _ : Fin t => μ)) := by
  have := integrable_snoc_prod (hf (t + 1))
  simpa only [chain_snoc] using this

variable [NormedSpace ℝ E]

/-- `kernel f` is again integrable along the chain (Fubini). -/
theorem ChainIntegrable.kernel {x : S} {f : S → E} (hf : ChainIntegrable μ φ x f) :
    ChainIntegrable μ φ x (Chain.kernel μ φ f) := fun s =>
  (integrable_step_prod hf s).integral_prod_right

/-- the iterates `kernelPow t f` are integrable along the chain -/
theorem ChainIntegrable.kernelPow {x : S} {f : S → E} (hf : ChainIntegrable μ φ x f) (k : ℕ) :
    ChainIntegrable μ φ x (Chain.kernelPow μ φ k f) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih hf.kernel

variable [CompleteSpace E]

/-- **Markov step on path space** (last gate innermost):
`∫ f(X_{t+1}) dμ^{t+1} = ∫ (kernel f)(X_t) dμ^t`. -/
theorem integral_chain_succ {x : S} {f : S → E} {t : ℕ}
    (hf : Integrable (fun g : Fin (t + 1) → G => f (chain φ x (t + 1) g))
      (Measure.pi fun _ : Fin (t + 1) => μ)) :
    ∫ g, f (chain φ x (t + 1) g) ∂(Measure.pi fun _ : Fin (t + 1) => μ)
      = ∫ V, kernel μ φ f (chain φ x t V) ∂(Measure.pi fun _ : Fin t => μ) := by
  rw [integral_pi_snoc μ t hf]
  simp only [chain_snoc]
  rfl

/-- **Bridge from path space to the Markov operator**:
`∫ f(X_t) dμ^t = (P^t f)(x)`. -/
theorem integral_chain {x : S} {f : S → E} (hf : ChainIntegrable μ φ x f) (t : ℕ) :
    ∫ g, f (chain φ x t g) ∂(Measure.pi fun _ : Fin t => μ) = kernelPow μ φ t f x := by
  induction t generalizing f with
  | zero => simp
  | succ t ih => rw [integral_chain_succ (hf (t + 1)), ih hf.kernel]; rfl

/-- **Tower property**: stopping the chain at time `j`,
`∫ f(X_{j+s}) dμ^{j+s} = ∫ (P^s f)(X_j) dμ^j`. -/
theorem tower {x : S} {f : S → E} (hf : ChainIntegrable μ φ x f) (j s : ℕ) :
    ∫ g, f (chain φ x (j + s) g) ∂(Measure.pi fun _ : Fin (j + s) => μ)
      = ∫ g, kernelPow μ φ s f (chain φ x j g) ∂(Measure.pi fun _ : Fin j => μ) := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih => exact (integral_chain_succ (hf (j + s + 1))).trans (ih hf.kernel)

end Path

/-! ## The exact variance telescope (Doob decomposition) -/

section Variance

variable [MeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ] {φ : G → S → S}

/-- **Jensen along the chain**: if `f` and `f²` are integrable along the chain, so is `(kernel f)²`
(the pointwise bound is `(kernel f)² ≤ kernel (f²)`, i.e. `0 ≤ cvar f`). -/
theorem ChainIntegrable.kernel_sq {x : S} {f : S → ℝ} (hf : ChainIntegrable μ φ x f)
    (hf2 : ChainIntegrable μ φ x fun y => f y ^ 2) :
    ChainIntegrable μ φ x fun y => Chain.kernel μ φ f y ^ 2 := by
  intro s
  have a1 := (integrable_step_prod hf s).prod_left_ae
  have a2 := (integrable_step_prod hf2 s).prod_left_ae
  refine (hf2.kernel s).mono' ((hf.kernel s).aestronglyMeasurable.pow 2) ?_
  filter_upwards [a1, a2] with V h1 h2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact kernel_sq_le μ φ h1 h2

/-- **One step of the variance decomposition** (law of total variance for the last gate):
`Var f(X_{t+1}) = E cvar f (X_t) + Var (kernel f)(X_t)`, with `Var F = ∫ F² - (∫ F)²`. -/
theorem var_succ {x : S} {f : S → ℝ} (hf : ChainIntegrable μ φ x f)
    (hf2 : ChainIntegrable μ φ x fun y => f y ^ 2) (t : ℕ) :
    (∫ g, f (chain φ x (t + 1) g) ^ 2 ∂(Measure.pi fun _ : Fin (t + 1) => μ))
        - (∫ g, f (chain φ x (t + 1) g) ∂(Measure.pi fun _ : Fin (t + 1) => μ)) ^ 2
      = ∫ V, cvar μ φ f (chain φ x t V) ∂(Measure.pi fun _ : Fin t => μ)
        + ((∫ V, kernel μ φ f (chain φ x t V) ^ 2 ∂(Measure.pi fun _ : Fin t => μ))
          - (∫ V, kernel μ φ f (chain φ x t V) ∂(Measure.pi fun _ : Fin t => μ)) ^ 2) := by
  have e1 : ∫ g, f (chain φ x (t + 1) g) ∂(Measure.pi fun _ : Fin (t + 1) => μ)
      = ∫ V, kernel μ φ f (chain φ x t V) ∂(Measure.pi fun _ : Fin t => μ) :=
    integral_chain_succ (hf (t + 1))
  have e2 : ∫ g, f (chain φ x (t + 1) g) ^ 2 ∂(Measure.pi fun _ : Fin (t + 1) => μ)
      = ∫ V, kernel μ φ (fun y => f y ^ 2) (chain φ x t V) ∂(Measure.pi fun _ : Fin t => μ) :=
    integral_chain_succ (f := fun y => f y ^ 2) (hf2 (t + 1))
  have hc : ∫ V, cvar μ φ f (chain φ x t V) ∂(Measure.pi fun _ : Fin t => μ)
      = ∫ V, kernel μ φ (fun y => f y ^ 2) (chain φ x t V) ∂(Measure.pi fun _ : Fin t => μ)
        - ∫ V, kernel μ φ f (chain φ x t V) ^ 2 ∂(Measure.pi fun _ : Fin t => μ) :=
    integral_sub (hf2.kernel t) (hf.kernel_sq hf2 t)
  rw [e1, e2, hc]
  ring

/-- **Exact variance telescope**, in the form `Var F = ∫ F² - (∫ F)²`:
`Var f(X_t) = ∑_{j<t} E cvar (P^{t-1-j} f) (X_j)`. -/
theorem var_telescope_sub {x : S} {f : S → ℝ} (hf : ChainIntegrable μ φ x f)
    (hf2 : ChainIntegrable μ φ x fun y => f y ^ 2) (t : ℕ) :
    (∫ g, f (chain φ x t g) ^ 2 ∂(Measure.pi fun _ : Fin t => μ))
        - (∫ g, f (chain φ x t g) ∂(Measure.pi fun _ : Fin t => μ)) ^ 2
      = ∑ j ∈ Finset.range t, ∫ g, cvar μ φ (kernelPow μ φ (t - 1 - j) f) (chain φ x j g)
          ∂(Measure.pi fun _ : Fin j => μ) := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [var_succ hf hf2, ih hf.kernel (hf.kernel_sq hf2), Finset.sum_range_succ, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < t := Finset.mem_range.mp hj
      have : t + 1 - 1 - j = (t - 1 - j) + 1 := by omega
      rw [this, kernelPow_succ]
    · have : t + 1 - 1 - t = 0 := by omega
      rw [this, kernelPow_zero]

/-- **Exact variance telescope** (Doob martingale decomposition of `f(X_t)`), with the variance
written as `∫ (F - ∫ F)²`:
`Var f(X_t) = ∑_{j<t} E cvar (P^{t-1-j} f) (X_j)`, where `cvar h y = P(h²)(y) - (P h (y))²` is the
variance of one step from `y`.  Hypotheses: `f` and `f²` integrable along the chain. -/
theorem var_telescope {x : S} {f : S → ℝ} (hf : ChainIntegrable μ φ x f)
    (hf2 : ChainIntegrable μ φ x fun y => f y ^ 2) (t : ℕ) :
    ∫ g, (f (chain φ x t g) - ∫ g', f (chain φ x t g') ∂(Measure.pi fun _ : Fin t => μ)) ^ 2
        ∂(Measure.pi fun _ : Fin t => μ)
      = ∑ j ∈ Finset.range t, ∫ g, cvar μ φ (kernelPow μ φ (t - 1 - j) f) (chain φ x j g)
          ∂(Measure.pi fun _ : Fin j => μ) :=
  (sq_integral_sub _ (hf t) (hf2 t)).trans (var_telescope_sub hf hf2 t)

/-- `var_telescope` for Mathlib's `ProbabilityTheory.variance` -/
theorem variance_telescope {x : S} {f : S → ℝ} (hf : ChainIntegrable μ φ x f)
    (hf2 : ChainIntegrable μ φ x fun y => f y ^ 2) (t : ℕ) :
    variance (fun g : Fin t → G => f (chain φ x t g)) (Measure.pi fun _ : Fin t => μ)
      = ∑ j ∈ Finset.range t, ∫ g, cvar μ φ (kernelPow μ φ (t - 1 - j) f) (chain φ x j g)
          ∂(Measure.pi fun _ : Fin j => μ) := by
  rw [variance_eq_integral (hf t).aestronglyMeasurable.aemeasurable]
  exact var_telescope hf hf2 t

/-- `var_telescope` with the one-step variances written out:
`Var f(X_t) = ∑_{j<t} E[ P((P^{t-1-j} f)²)(X_j) - (P^{t-j} f (X_j))² ]`. -/
theorem var_telescope_explicit {x : S} {f : S → ℝ} (hf : ChainIntegrable μ φ x f)
    (hf2 : ChainIntegrable μ φ x fun y => f y ^ 2) (t : ℕ) :
    ∫ g, (f (chain φ x t g) - ∫ g', f (chain φ x t g') ∂(Measure.pi fun _ : Fin t => μ)) ^ 2
        ∂(Measure.pi fun _ : Fin t => μ)
      = ∑ j ∈ Finset.range t, ∫ g,
          (kernel μ φ (fun y => kernelPow μ φ (t - 1 - j) f y ^ 2) (chain φ x j g)
            - kernelPow μ φ (t - j) f (chain φ x j g) ^ 2) ∂(Measure.pi fun _ : Fin j => μ) := by
  rw [var_telescope hf hf2 t]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < t := Finset.mem_range.mp hj
  have : t - j = (t - 1 - j) + 1 := by omega
  rw [this, kernelPow_succ']
  rfl

end Variance

/-! ## Concrete hypotheses: continuity on a compact gate space -/

section Topology

variable [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
  [OpensMeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ] {φ : G → S → S}
  [TopologicalSpace S] {E : Type*} [NormedAddCommGroup E]

omit [MeasurableSpace G] [CompactSpace G] [SecondCountableTopology G] [OpensMeasurableSpace G]
  [IsProbabilityMeasure μ] in
/-- the chain is jointly continuous in the start state and the path -/
theorem continuous_chain (hφ : Continuous fun p : G × S => φ p.1 p.2) (t : ℕ) :
    Continuous fun p : S × (Fin t → G) => chain φ p.1 t p.2 := by
  induction t with
  | zero => exact continuous_fst
  | succ t ih =>
    have : (fun p : S × (Fin (t + 1) → G) => chain φ p.1 (t + 1) p.2)
        = fun p => φ (p.2 (Fin.last t)) (chain φ p.1 t (Fin.init p.2)) :=
      funext fun p => chain_succ_last φ t p.1 p.2
    rw [this]
    refine hφ.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_apply _).comp continuous_snd
    · refine ih.comp (continuous_fst.prodMk ?_)
      exact continuous_pi fun i => (continuous_apply _).comp continuous_snd

omit [MeasurableSpace G] [CompactSpace G] [SecondCountableTopology G] [OpensMeasurableSpace G]
  [IsProbabilityMeasure μ] in
/-- the chain from a fixed start is continuous in the path -/
theorem continuous_chain_start (hφ : Continuous fun p : G × S => φ p.1 p.2) (x : S) (t : ℕ) :
    Continuous fun g : Fin t → G => chain φ x t g :=
  (continuous_chain hφ t).comp (continuous_const.prodMk continuous_id)

omit [TopologicalSpace S] in
/-- If `f ∘ X_s` is continuous on the (compact) path space for every `s`, then `f` is integrable
along the chain.  (This is how window-regular observables enter: only the continuity of
`V ↦ f (X_s V)` is needed, not that of `f` on all of `S`.) -/
theorem ChainIntegrable.of_continuous_comp {x : S} {f : S → E}
    (hf : ∀ s, Continuous fun g : Fin s → G => f (chain φ x s g)) : ChainIntegrable μ φ x f :=
  fun s => (hf s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A continuous `f` is integrable along the chain of a jointly continuous `φ` on a compact gate
space (`S` need not be compact: `G = UG d`, `S = Matrix (Fin d) (Fin d) ℂ`). -/
theorem ChainIntegrable.of_continuous (hφ : Continuous fun p : G × S => φ p.1 p.2) {f : S → E}
    (hf : Continuous f) (x : S) : ChainIntegrable μ φ x f :=
  .of_continuous_comp fun s => hf.comp (continuous_chain_start hφ x s)

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- `integral_chain` for continuous `φ`, `f` on a compact gate space -/
theorem integral_chain_of_continuous (hφ : Continuous fun p : G × S => φ p.1 p.2) {f : S → E}
    (hf : Continuous f) (x : S) (t : ℕ) :
    ∫ g, f (chain φ x t g) ∂(Measure.pi fun _ : Fin t => μ) = kernelPow μ φ t f x :=
  integral_chain (.of_continuous hφ hf x) t

/-- `tower` for continuous `φ`, `f` on a compact gate space -/
theorem tower_of_continuous (hφ : Continuous fun p : G × S => φ p.1 p.2) {f : S → E}
    (hf : Continuous f) (x : S) (j s : ℕ) :
    ∫ g, f (chain φ x (j + s) g) ∂(Measure.pi fun _ : Fin (j + s) => μ)
      = ∫ g, kernelPow μ φ s f (chain φ x j g) ∂(Measure.pi fun _ : Fin j => μ) :=
  tower (.of_continuous hφ hf x) j s

/-- `var_telescope` for continuous `φ`, `f` on a compact gate space -/
theorem var_telescope_of_continuous (hφ : Continuous fun p : G × S => φ p.1 p.2) {f : S → ℝ}
    (hf : Continuous f) (x : S) (t : ℕ) :
    ∫ g, (f (chain φ x t g) - ∫ g', f (chain φ x t g') ∂(Measure.pi fun _ : Fin t => μ)) ^ 2
        ∂(Measure.pi fun _ : Fin t => μ)
      = ∑ j ∈ Finset.range t, ∫ g, cvar μ φ (kernelPow μ φ (t - 1 - j) f) (chain φ x j g)
          ∂(Measure.pi fun _ : Fin j => μ) :=
  var_telescope (.of_continuous hφ hf x) (.of_continuous hφ (hf.pow 2) x) t

end Topology

/-! ## Concrete hypotheses: measurable and bounded on an invariant set -/

section Bounded

variable [MeasurableSpace G] [MeasurableSpace S] {μ : Measure G} [IsProbabilityMeasure μ]
  {φ : G → S → S} {E : Type*} [NormedAddCommGroup E]

omit [IsProbabilityMeasure μ] in
/-- the chain is measurable in the path when `φ` is jointly measurable -/
theorem measurable_chain (hφ : Measurable fun p : G × S => φ p.1 p.2) (x : S) (t : ℕ) :
    Measurable fun g : Fin t → G => chain φ x t g := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have : (fun g : Fin (t + 1) → G => chain φ x (t + 1) g)
        = fun g => φ (g (Fin.last t)) (chain φ x t (Fin.init g)) :=
      funext fun g => chain_succ_last φ t x g
    rw [this]
    refine hφ.comp (Measurable.prodMk (measurable_pi_apply _) (ih.comp ?_))
    exact measurable_pi_iff.mpr fun i => measurable_pi_apply _

omit [MeasurableSpace G] [MeasurableSpace S] [IsProbabilityMeasure μ] in
/-- the chain stays in a set `A` that every gate maps into itself -/
theorem chain_mem {A : Set S} (hA : ∀ g y, y ∈ A → φ g y ∈ A) {x : S} (hx : x ∈ A) :
    ∀ (t : ℕ) (g : Fin t → G), chain φ x t g ∈ A
  | 0, _ => hx
  | t + 1, g => by
    rw [chain_succ_last]
    exact hA _ _ (chain_mem hA hx t _)

/-- A strongly measurable `f` that is bounded on a `φ`-invariant set `A ∋ x` is integrable along the
chain from `x` (e.g. `A` the positive semidefinite cone, `f` a bounded measurable observable). -/
theorem ChainIntegrable.of_bounded (hφ : Measurable fun p : G × S => φ p.1 p.2) {A : Set S}
    (hA : ∀ g y, y ∈ A → φ g y ∈ A) {x : S} (hx : x ∈ A) {f : S → E}
    (hf : MeasureTheory.StronglyMeasurable f) {C : ℝ} (hC : ∀ y ∈ A, ‖f y‖ ≤ C) :
    ChainIntegrable μ φ x f := fun s =>
  Integrable.of_bound (hf.comp_measurable (measurable_chain hφ x s)).aestronglyMeasurable C
    (ae_of_all _ fun g => hC _ (chain_mem hA hx s g))

end Bounded

/-! ## Reversed labelling (newest gate first) -/

section Reverse

variable [MeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ] (φ : G → S → S)

omit [MeasurableSpace G] [IsProbabilityMeasure μ] in
/-- The orientation of `Walk.X`: with the newest gate in slot `0`,
`X_{t+1}(cons u V) = φ u (X_t V)`.  It is `chain` composed with `Fin.rev`. -/
theorem chain_comp_rev_cons (x : S) {t : ℕ} (u : G) (V : Fin t → G) :
    chain φ x (t + 1) ((Fin.cons u V : Fin (t + 1) → G) ∘ Fin.rev)
      = φ u (chain φ x t (V ∘ Fin.rev)) := by
  rw [chain_succ_last]
  have h1 : ((Fin.cons u V : Fin (t + 1) → G) ∘ Fin.rev) (Fin.last t) = u := by simp
  have h2 : Fin.init ((Fin.cons u V : Fin (t + 1) → G) ∘ Fin.rev) = V ∘ Fin.rev := by
    funext i; simp [Fin.init, Fin.rev_castSucc]
  rw [h1, h2]

omit [IsProbabilityMeasure μ] in
/-- `piCongrLeft` along `Fin.revPerm` is precomposition with `Fin.rev` -/
theorem piCongrLeft_revPerm_apply (t : ℕ) (g : Fin t → G) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin t => G) Fin.revPerm) g = g ∘ Fin.rev := by
  funext i
  simp only [MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk, Equiv.piCongrLeft_apply,
    Function.comp]
  exact eq_rec_constant _ _

/-- the path measure is invariant under reversing the order of the gates -/
theorem measurePreserving_rev (t : ℕ) :
    MeasurePreserving (fun g : Fin t → G => g ∘ Fin.rev) (Measure.pi fun _ : Fin t => μ)
      (Measure.pi fun _ : Fin t => μ) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin t => G) (fun _ => μ) Fin.revPerm
  have e : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin t => G) Fin.revPerm))
      = fun g : Fin t → G => g ∘ Fin.rev := funext (piCongrLeft_revPerm_apply t)
  rw [e] at h
  exact h

/-- `∫ F (g ∘ Fin.rev) dμ^t = ∫ F dμ^t` -/
theorem integral_comp_rev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℕ)
    (F : (Fin t → G) → E) :
    ∫ g, F (g ∘ Fin.rev) ∂(Measure.pi fun _ : Fin t => μ)
      = ∫ g, F g ∂(Measure.pi fun _ : Fin t => μ) := by
  have h := (measurePreserving_piCongrLeft (α := fun _ : Fin t => G) (fun _ => μ)
    Fin.revPerm).integral_comp' F
  simp only [piCongrLeft_revPerm_apply] at h
  exact h

end Reverse

/-! ## Newest-first processes -/

section Process

variable [MeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ] {φ : G → S → S}
  {X : (t : ℕ) → (Fin t → G) → S} {x : S}

omit [MeasurableSpace G] [IsProbabilityMeasure μ] in
/-- **A newest-first process is a chain.**  If `X t V` starts at `x` and satisfies
`X (t+1) (cons u V) = φ u (X t V)`, then `X t V = chain φ x t (V ∘ Fin.rev)`. -/
theorem eq_chain_comp_rev (h0 : ∀ V, X 0 V = x)
    (hs : ∀ (t : ℕ) (u : G) (V : Fin t → G), X (t + 1) (Fin.cons u V) = φ u (X t V)) :
    ∀ (t : ℕ) (V : Fin t → G), X t V = chain φ x t (V ∘ Fin.rev)
  | 0, V => h0 V
  | t + 1, V => by
    rw [← Fin.cons_self_tail V, hs, chain_comp_rev_cons, eq_chain_comp_rev h0 hs t]

/-- the path integral of a function of a newest-first process is that of the chain:
`∫ F (X t V) dμ^t = ∫ F (chain φ x t g) dμ^t`. -/
theorem integral_eq_chain (h0 : ∀ V, X 0 V = x)
    (hs : ∀ (t : ℕ) (u : G) (V : Fin t → G), X (t + 1) (Fin.cons u V) = φ u (X t V))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : S → E) (t : ℕ) :
    ∫ V, F (X t V) ∂(Measure.pi fun _ : Fin t => μ)
      = ∫ g, F (chain φ x t g) ∂(Measure.pi fun _ : Fin t => μ) := by
  simp_rw [eq_chain_comp_rev h0 hs t]
  exact integral_comp_rev t fun g => F (chain φ x t g)

end Process

section ProcessTopology

variable [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
  [OpensMeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ] {φ : G → S → S}
  {X : (t : ℕ) → (Fin t → G) → S} {x : S} {E : Type*} [NormedAddCommGroup E]

/-- **Integrability for a newest-first process**: if `V ↦ f (X t V)` is continuous on the (compact) path
space for every `t`, then `f` is integrable along the chain. -/
theorem ChainIntegrable.of_continuous_process (h0 : ∀ V, X 0 V = x)
    (hs : ∀ (t : ℕ) (u : G) (V : Fin t → G), X (t + 1) (Fin.cons u V) = φ u (X t V))
    {f : S → E} (hf : ∀ t, Continuous fun V : Fin t → G => f (X t V)) : ChainIntegrable μ φ x f :=
  .of_continuous_comp fun s => by
    have h := (hf s).comp (continuous_pi fun i => continuous_apply (Fin.rev i)
      : Continuous fun g : Fin s → G => g ∘ Fin.rev)
    refine h.congr fun g => ?_
    simp only [Function.comp_apply, eq_chain_comp_rev h0 hs s (g ∘ Fin.rev), Function.comp_assoc]
    congr 3
    funext i
    simp [Fin.rev_rev]

end ProcessTopology


end Chain

end Rqc

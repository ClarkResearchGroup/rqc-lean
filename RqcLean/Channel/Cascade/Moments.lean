import Mathlib.Topology.Instances.Matrix
import RqcLean.Channel.Cascade.Defs

/-!
# Two-factor cascades: moments, invariant finite laws and phase averages

Interface for the last steps of the two-block lift. All the quantities of a query experiment are averages of
*moment functions* `g ↦ conj(τ g a b) · τ g c d`. A finite law can stand in for any law once it has the same moments,
and the stand-in for Haar must keep the left invariance on the moments (`LeftInv`).

## Main definitions

* `moment τ p g = conj(τ g a b) · τ g c d` for `p = ((a, b), (c, d))`; `moments τ` is their span.
* `LeftInv τ ν`: `ν.avg (f (h ·)) = ν.avg f` for every `f ∈ moments τ` and every `h`.
* `FinLaw.twirl μ z`: the law of `z j · g`, with `g ∼ μ` and `j` uniform on `Fin m`.

## Main results

* `avg_twirl`: `(μ.twirl z).avg f = (1/m) ∑ j, μ.avg (f (z j · ·))`; `avg_twirl_of_inv`: the twirl does not change the
  average of a function that is invariant under the twirling elements.
* `star_mem_moments`, `re_mem_moments`: `moments τ` is closed under complex conjugation and taking real parts.
* `continuous_of_mem_moments`: moment functions of a continuous `τ` are continuous.
* `FinLaw.avg_add_complex`, `FinLaw.avg_smul_complex`, `FinLaw.avg_im`: the average of complex functions is
  `ℂ`-linear and commutes with the imaginary part.
-/

open Matrix

noncomputable section

namespace Rqc.Cascade

variable {G Y I J : Type}

section Moments

variable [Group G] [Fintype Y] [DecidableEq Y] (τ : G →* unitaryGroup Y ℂ)

/-- The moment function `g ↦ conj(τ g a b) · τ g c d` for `p = ((a, b), (c, d))`. -/
def moment (p : (Y × Y) × (Y × Y)) (g : G) : ℂ :=
  star ((τ g : Matrix Y Y ℂ) p.1.1 p.1.2) * (τ g : Matrix Y Y ℂ) p.2.1 p.2.2

/-- The span of the moment functions of `τ`. -/
def moments : Submodule ℂ (G → ℂ) := Submodule.span ℂ (Set.range (moment τ))

theorem moment_mem_moments (p : (Y × Y) × (Y × Y)) : moment τ p ∈ moments τ :=
  Submodule.subset_span ⟨p, rfl⟩

variable {τ}

theorem star_mem_moments {f : G → ℂ} (hf : f ∈ moments τ) : (fun g => star (f g)) ∈ moments τ := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ := hf
    convert moment_mem_moments τ (p.2, p.1) using 1
    funext g
    simp only [moment, star_mul', star_star]
    ring
  | zero =>
    convert (moments τ).zero_mem using 1
    funext g
    simp
  | add f f' _ _ hf hf' =>
    convert (moments τ).add_mem hf hf' using 1
    funext g
    simp
  | smul a f _ hf =>
    convert (moments τ).smul_mem (star a) hf using 1
    funext g
    simp [star_mul']

theorem re_mem_moments {f : G → ℂ} (hf : f ∈ moments τ) : (fun g => ((f g).re : ℂ)) ∈ moments τ := by
  have e : (fun g => ((f g).re : ℂ)) = (1 / 2 : ℂ) • (f + fun g => star (f g)) := by
    funext g
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.re_eq_add_conj, Complex.star_def]
    ring
  rw [e]
  exact (moments τ).smul_mem _ ((moments τ).add_mem hf (star_mem_moments hf))

theorem continuous_of_mem_moments [TopologicalSpace G] (hτ : Continuous fun g => (τ g : Matrix Y Y ℂ)) {f : G → ℂ}
    (hf : f ∈ moments τ) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ := hf
    exact (continuous_star.comp (hτ.matrix_elem _ _)).mul (hτ.matrix_elem _ _)
  | zero => exact continuous_const
  | add f f' _ _ hf hf' => exact hf.add hf'
  | smul a f _ hf => exact hf.const_smul a

variable (τ)

/-- `ν` is invariant under left translation on the moments of `τ`. -/
def LeftInv [Fintype J] (ν : FinLaw G J) : Prop :=
  ∀ h : G, ∀ f ∈ moments τ, (ν.avg fun g => f (h * g)) = ν.avg f

end Moments

namespace FinLaw

variable [Fintype I]

theorem avg_add_complex (μ : FinLaw G I) (f f' : G → ℂ) : μ.avg (f + f') = μ.avg f + μ.avg f' := by
  simp only [avg, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem avg_smul_complex (μ : FinLaw G I) (a : ℂ) (f : G → ℂ) : μ.avg (a • f) = a * μ.avg f := by
  simp only [avg, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem avg_im (μ : FinLaw G I) (f : G → ℂ) : (μ.avg f).im = μ.avg fun g => (f g).im := by
  simp only [avg, Complex.im_sum, Complex.smul_im]

/-- The law of `z j * g` with `g ∼ μ` and `j` uniform on `Fin m`. -/
def twirl [Mul G] (μ : FinLaw G I) {m : ℕ} [NeZero m] (z : Fin m → G) : FinLaw G (Fin m × I) where
  wt p := μ.wt p.2 / m
  pt p := z p.1 * μ.pt p.2
  wt_nonneg p := div_nonneg (μ.wt_nonneg p.2) (Nat.cast_nonneg m)
  sum_wt := by
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
    rw [Fintype.sum_prod_type]
    have e : ∀ _ : Fin m, ∑ i, μ.wt i / (m : ℝ) = 1 / m := fun _ => by rw [← Finset.sum_div, μ.sum_wt]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem avg_twirl [Mul G] (μ : FinLaw G I) {m : ℕ} [NeZero m] (z : Fin m → G) {E : Type} [AddCommGroup E]
    [Module ℝ E] (f : G → E) :
    (μ.twirl z).avg f = (1 / (m : ℝ)) • ∑ j, μ.avg fun g => f (z j * g) := by
  simp only [avg, twirl, Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv, one_div, mul_comm]

/-- The twirl does not change the average of a function that is invariant under the twirling elements. -/
theorem avg_twirl_of_inv [Mul G] (μ : FinLaw G I) {m : ℕ} [NeZero m] (z : Fin m → G) (f : G → ℝ)
    (hf : ∀ j g, f (z j * g) = f g) : (μ.twirl z).avg f = μ.avg f := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  rw [avg_twirl]
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  field_simp

end FinLaw

end Rqc.Cascade

end

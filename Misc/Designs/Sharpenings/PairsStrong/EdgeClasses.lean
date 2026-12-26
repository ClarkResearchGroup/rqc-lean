import Designs.LowerBounds.SharpTwoDesign.Pairs
import Misc.Designs.Sharpenings.MatchingsHoles.Positions

/-!
# Sums over all ordered pairs of sites

## Main results

* `sum_edge_class`: a sum over the pairs that depends only on the classes of the two sites, in terms of the sizes of the
  classes.
* `sum_relabelEdge`: a relabelling of the sites permutes the pairs.
-/

open Finset

noncomputable section

namespace StrongDesign

open StrongKDesign SharpLower

variable {n : ℕ}

/-- A sum over the ordered pairs of sites, sorted by the classes of the two sites. -/
theorem sum_edge_class {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Fin n → ι) (f : ι → ι → ℝ) :
    ∑ e : Edge n, f (c e.1.1) (c e.1.2) =
      ∑ a, ∑ b, ((univ.filter fun i => c i = a).card : ℝ) * (univ.filter fun i => c i = b).card * f a b -
        ∑ a, ((univ.filter fun i => c i = a).card : ℝ) * f a a := by
  have h : ∀ F : ι → ℝ, ∑ i, F (c i) = ∑ a, ((univ.filter fun i => c i = a).card : ℝ) * F a := fun F => by
    rw [← sum_fiberwise univ c]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2] :
      ∀ i ∈ univ.filter (fun i => c i = a), F (c i) = F a), sum_const, nsmul_eq_mul]
  rw [sum_edge fun i j => f (c i) (c j), h fun a => f a a]
  simp only [fun a => h (f a)]
  rw [h fun a => ∑ b, ((univ.filter fun i => c i = b).card : ℝ) * f a b]
  simp only [mul_sum, mul_assoc]

/-- A relabelling of the sites permutes the pairs. -/
theorem sum_relabelEdge (τ : Equiv.Perm (Fin n)) (f : Edge n → ℝ) : ∑ e, f (relabelEdge τ e) = ∑ e, f e :=
  Equiv.sum_comp (⟨relabelEdge τ, relabelEdge τ⁻¹, fun e => by simp [relabelEdge], fun e => by simp [relabelEdge]⟩ :
    Edge n ≃ Edge n) f

end StrongDesign

end

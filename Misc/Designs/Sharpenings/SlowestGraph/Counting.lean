import Misc.Designs.Sharpenings.SlowestGraph.Boundary

/-!
# Counting the times at which the boundary is small

Nothing here is random: `A 0, A 1, …, A T` is any sequence of sets of sites.

* `exists_scale`: for one of `R` scales `B ^ j`, the times at which the boundary has more than `B ^ j` edges are few.
* `small_count`: if the number of active sites grows at the rate of the boundary and no large set is lost quickly, the
  number of times at which the boundary is small is controlled by the number of sites of low degree.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraph

open StrongKDesign.SetChain (bd nbr deg)

theorem exists_scale (b : ℕ → ℕ) (I : Finset ℕ) {B R : ℕ} (hB : 1 ≤ B) (hR : 1 ≤ R) :
    ∃ j ∈ Icc 1 R, (B : ℝ) ^ j * ((I.filter fun i => B ^ j < b i).card : ℝ) ≤
      (1 / (R : ℝ) + 1 / (B : ℝ)) * ∑ i ∈ I, (b i : ℝ) := by
  sorry

/-- Let every site of `H` have degree at least `d`. Suppose that between any two times the number of sites in `A` grows
by at least `u` times the accumulated boundary, up to `X` (`hgrow`), and that no set with at least `Y` sites and at most
`2 K` boundary edges is lost within `τ` steps (`hloss`), where `τ` exceeds the number of times with more than `K`
boundary edges. Then the number `N` of times with at most `K` boundary edges satisfies
`u N ≤ |Hᶜ| + (n / γ + 1) (X + Y + 1)`. Between two such times the part of `A` in `H` either is the same, and the growth
comes from sites outside `H`, or `A` gains at least `γ` sites net. -/
theorem small_count {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    (A : ℕ → Finset (Fin n)) {T K τ : ℕ} {u X Y d γ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hγ : 0 < γ) (hd : γ + X + Y + 2 * K ≤ d) (hH : ∀ x ∈ H, d ≤ deg G x)
    (hb : ∀ i ≤ T, 1 ≤ (bd G (A i)).card)
    (hgrow : ∀ a b : ℕ, a ≤ b → b ≤ T →
      u * ∑ i ∈ Ico a b, ((bd G (A i)).card : ℝ) ≤ (A b).card - (A a).card + X)
    (hloss : ∀ D : Finset (Fin n), Y ≤ D.card → (bd G D).card ≤ 2 * K → ∀ a b : ℕ, a ≤ b → b ≤ T → b ≤ a + τ →
      D ⊆ A a → ¬ Disjoint D (A b))
    (hlarge : ((range (T + 1)).filter fun i => K < (bd G (A i)).card).card + 1 ≤ τ) :
    u * (((range (T + 1)).filter fun i => (bd G (A i)).card ≤ K).card : ℝ) ≤
      (Hᶜ.card : ℝ) + (n / γ + 1) * (X + Y + 1) := by
  sorry

end StrongDesign.SlowestGraph

end

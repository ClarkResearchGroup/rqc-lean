import Designs.Weak.Relative.SecondMoments.Converse
import Misc.Designs.Sharpenings.SlowestGraphWeak.EdgeMean

/-!
# Characters under the process on signed partitions

A signed partition `X` describes a density `X.g` with respect to the product measure `piWeight q`; its integral is
`X.h q`. `charMean q S X` is the integral of the character of the set `S` against this density. It is a product over
the blocks. One gate of the process on `X` acts on it as the gate acts on functions of the set `S` (`gateAct`). So the
mean of `charMean q S` after `T` gates from `X` is computed from the numbers `charMean q B X` by the chain on sets.

## Main results

* `charMean_empty`, `charMean_univ`.
* `sum_piWeight_charF_mul_g`: `charMean` is the integral of a character.
* `gateMean_charMean`: the duality for one gate; `edgeMean_iterate_charMean`: for `T` random gates.
* `siteSum q X`: the sum of `charMean q {x} X` over the sites, and `edgeMean_iterate_siteSum`.

In the docstrings "upper note" and "bridge note" are `weak_lean_upper.md` and `weak_lean_bridge.md` in
`Notes/wip/lollipop/` (not in git).
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration StrongKDesign
open WeakRelativeLower (gateAct)

variable {n : ℕ} {q : ℝ}

/-- The integral of the character of `S` against the density of the signed partition `X`: the product over the labels
`k`, with fibre `F` and sign `s`, of `q^(-|S ∩ F|) + s q^(-|F \ S|)`. -/
def charMean (q : ℝ) (S : Finset (Fin n)) (X : SLab n) : ℝ :=
  ∏ k, (q⁻¹ ^ (S ∩ X.fib k).card + spin (X.t k) * q⁻¹ ^ (X.fib k \ S).card)

/-- The sum of `charMean` over the single sites. -/
def siteSum (q : ℝ) (X : SLab n) : ℝ := ∑ x, charMean q {x} X

/-- `simp [charMean, SLab.h]`. -/
theorem charMean_empty (q : ℝ) (X : SLab n) : charMean q ∅ X = X.h q := by
  sorry

/-- Factor `spin (X.t k)` out of each factor, with `spin (X.t k) ^ 2 = 1` (`spin_cases`). -/
theorem charMean_univ (q : ℝ) (X : SLab n) : charMean q univ X = X.sgn * X.h q := by
  sorry

/-- `charMean` as an integral. Bridge note, Section 6, proof of `sum_pi_charF_g`: split the character of `S` over the
fibres (`prod_fiberwise`), use `χ_{S ∩ F} χ_F = χ_{F \ S}`, expand the product over the labels with
`Fintype.prod_sum` over `Bool`, and use the private `sum_pi_charF` (`Designs/Weak/Relative/SecondMoments/Converse.lean`,
`open private`) for the union of the disjoint sets. -/
theorem sum_piWeight_charF_mul_g (hq : 1 < q) (S : Finset (Fin n)) (X : SLab n) :
    ∑ x, piWeight q x * (charF S x * X.g x) = charMean q S X := by
  sorry

/-- **Duality for one gate.** Upper note, Lemma 1; bridge note, Section 6, `gateMean_psiH`. Proof with
`sum_piWeight_charF_mul_g`: `X.g x` is moved by the gate kernel (`SLab.gate_same`, `SLab.gate_split` at `toGate e`), the
kernel is symmetric for `piWeight` (`StrongDesign.sched_balance [toGate e]`,
`Designs/TwoCopies/Criteria/SameKernel.lean`), and it acts on the character by `gate_char hq (toGate e) S`, which is
`gateAct`. The other proof splits the factors of the two labels and checks four identities with `linear_combination`. -/
theorem gateMean_charMean (hq : 1 < q) (S : Finset (Fin n)) (e : Edge n) (X : SLab n) :
    gateMean q (charMean q S) e X = gateAct q e (fun B => charMean q B X) S := by
  sorry

/-- `sum_congr` with `gateMean_charMean`. -/
theorem edgeMean_charMean (hq : 1 < q) (w : Edge n → ℝ) (S : Finset (Fin n)) (X : SLab n) :
    edgeMean q w (charMean q S) X = setMean q w (fun B => charMean q B X) S := by
  sorry

/-- **Duality for `T` gates.** Upper note, Lemma 7, first step. Induction on `T`, for all `S`. Use
`Function.iterate_succ_apply'` for both sides. The induction hypothesis says that `(edgeMean q w)^[T] (charMean q S)` is
`X ↦ (setMean q w)^[T] (fun B => charMean q B X) S`, which is a finite linear combination `∑ B, c B * charMean q B X`
with coefficients `c` that depend on `S`, `T` only (`(setMean q w)^[T] f S` is linear in `f`: write
`f = ∑ B, f B * (indicator of B)` and use `setMean_sum`). Then `edgeMean_sum` and `edgeMean_charMean`. -/
theorem edgeMean_iterate_charMean (hq : 1 < q) (w : Edge n → ℝ) (T : ℕ) (S : Finset (Fin n)) (X : SLab n) :
    (edgeMean q w)^[T] (charMean q S) X = (setMean q w)^[T] (fun B => charMean q B X) S := by
  sorry

/-- Sum of `edgeMean_iterate_charMean` over the single sites; iterates of `edgeMean` are additive (induction on `T` with
`edgeMean_sum`). -/
theorem edgeMean_iterate_siteSum (hq : 1 < q) (w : Edge n → ℝ) (T : ℕ) (X : SLab n) :
    (edgeMean q w)^[T] (siteSum q) X = ∑ y, (setMean q w)^[T] (fun B => charMean q B X) {y} := by
  sorry

/-- A gate `e` changes `siteSum` only through its two ends. Sum of `gateMean_charMean` over the sites: for `x` not an
end of `e` the gate does not cross `{x}`; for an end, the two sets of `gateAct` are `∅` and the pair of ends. Upper
note, proof of Lemma 2. -/
theorem siteSum_sub_gateMean (hq : 1 < q) (e : Edge n) (X : SLab n) :
    siteSum q X - gateMean q (siteSum q) e X =
      charMean q {e.1.1} X + charMean q {e.1.2} X - eta q * (X.h q + charMean q {e.1.1, e.1.2} X) := by
  sorry

end StrongDesign.SlowestGraphWeak

end

import Designs.Weak.Relative.SecondMoments.CriterionStatement

/-!
# Merging the parts of a partition along a list of gates

A partition of the sites is given by a labelling `l : Fin n → Fin n`; its parts are the nonempty fibres.

## Main definitions

* `numLabels l`: the number of parts.
* `mergeList S l`: the labelling after joining, gate by gate, the parts of the two endpoints of each gate of `S`.
* `merges l S`: by how much the number of parts drops.
* `pairPotential γ a m d = (1 + a)^m (1 - γ a/(1+a))^d - 1 - a m + a γ d`, the expectation of `(1+a)^K - 1 - a K`
  when each of `d` possible merges of `m` parts happens independently with probability `γ`.
-/

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- The number of parts of a labelling. -/
def numLabels (l : Fin n → Fin n) : ℕ := (Finset.univ.image l).card

/-- Join the parts of the endpoints of each gate of the list. -/
def mergeList : List (Edge n) → (Fin n → Fin n) → Fin n → Fin n
  | [], l => l
  | e :: S, l => mergeList S fun i => if l i = l e.1.1 then l e.1.2 else l i

/-- The number of merges caused by the gates of `S`. -/
def merges (l : Fin n → Fin n) (S : List (Edge n)) : ℕ := numLabels l - numLabels (mergeList S l)

/-- `(1 + a)^m (1 - γ a/(1+a))^d - 1 - a m + a γ d`. -/
def pairPotential (γ a : ℝ) (m d : ℕ) : ℝ := (1 + a) ^ m * (1 - γ * a / (1 + a)) ^ d - 1 - a * m + a * γ * d

end StrongDesign

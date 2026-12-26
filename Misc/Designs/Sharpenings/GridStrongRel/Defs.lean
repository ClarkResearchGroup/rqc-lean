import Misc.Designs.Sharpenings.GridWeak.Conflicts

/-!
# The least number of conflicts on the way through a circuit

`MinConf G T m`: a set of sites that stays neither empty nor full through the layers `G 0, …, G (T − 1)` meets at least
`m` gates with exactly one end in it. Two theorems use this definition:

* `card_conf_ge` (`Count.lean`): brickwork on a grid has `m = T − 3 D`, for every order of the layers;
* `hsN_le_of_minConf` (`Norm.lean`): if `m` is such a number for the circuit and for its reverse, the twirl of the circuit
  differs from the global twirl by at most `(2 q / (q² + 1)) ^ m` in Hilbert–Schmidt operator norm, for at most two copies.
-/

open Finset

namespace StrongDesign.GridStrongRel

open GridWeak (conf Succ)

variable {n : ℕ}

/-- Every sequence of sets `A 0, …, A T`, neither empty nor full, in which `A (t + 1)` is a possible set after the layer
`G t` acts on `A t`, has at least `m` conflicts in total. -/
def MinConf (G : ℕ → List (Edge n)) (T m : ℕ) : Prop :=
  ∀ A : ℕ → Finset (Fin n), (∀ t ≤ T, (A t).Nonempty ∧ A t ≠ univ) → (∀ t < T, Succ (G t) (A t) (A (t + 1))) →
    m ≤ ∑ t ∈ range T, conf (G t) (A t)

end StrongDesign.GridStrongRel

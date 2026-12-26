import Designs.Model.TwoQueries.WindowStatement

/-!
# The perfect-matching layer of a permutation

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

* `matchLayer π`: the gates `(π(2i), π(2i + 1))` for `i < n/2`. For odd `n` one site is idle.
-/

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- The perfect-matching layer of a permutation `π`: the gates `(π(2i), π(2i + 1))`, `i < n/2`. -/
def matchLayer (perm : Equiv.Perm (Fin n)) : List (Edge n) :=
  (List.finRange (n / 2)).map fun i =>
    ⟨(perm ⟨2 * i.val, by omega⟩, perm ⟨2 * i.val + 1, by omega⟩), fun h => by
      have := congrArg Fin.val (perm.injective h)
      simp at this⟩

end StrongDesign

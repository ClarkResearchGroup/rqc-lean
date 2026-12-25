import Designs.Model.TwoQueries.RandomEdgeStatement
import Designs.Model.TwoQueries.DesignStatement

/-!
# The wall cost of a block

This file imports only Mathlib (through the other Statement files of `StrongDesign`) and is an audit surface.

The wall cost of a block at a set `A` is the least number of conflicts along any path of the voter model through the
block started at `A`, in either orientation of the block (`wallCost`). The older depth bounds in terms of the wall
profile of an architecture are in `Misc/Designs/Sharpenings/WallStatement.lean`.

## Main definitions

* `minConf`, `wallCost`.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- The least number of conflicts along any path of the voter model through the gate list `B`, started at `V`
(at a conflict the path may go either way: both endpoints join, or both leave). -/
def minConf : List (Edge n) → Finset (Fin n) → ℕ
  | [], _ => 0
  | e :: B, V =>
    if IsConflict V e then
      1 + min (minConf B (insert e.1.1 (insert e.1.2 V))) (minConf B ((V.erase e.1.1).erase e.1.2))
    else minConf B V

/-- Wall cost of a block at `A`, in either orientation of the block. -/
def wallCost (B : List (Edge n)) (A : Finset (Fin n)) : ℕ := min (minConf B A) (minConf B.reverse A)

end StrongDesign

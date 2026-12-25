import Designs.Model.AllToAllStatement
import Misc.Designs.StrongDesign.RandomEdge.StrongStatement

/-!
# All-to-all random circuits, annealed constants: gate counts

This file imports only Mathlib, through `Misc/Designs/StrongKDesign/AllToAllStatement.lean` (`unifW`, `iidLaw`) and the
Statement files it imports (`Designs/Constants/AnyGraphStatement.lean`: `arbEll`, `arbKblk`, `arbLam`, `etaArb`;
`Misc/Designs/StrongKDesign/LadderStatement.lean`: `kTheta`; `Misc/Designs/StrongDesign/RandomStrongStatement.lean`:
`randMixedTime`, `randSameTime`; `Designs/Model/PathGapStatement.lean`: `pathGap`), and is part of the audit surface. It
defines the gate counts of the annealed all-to-all theorem. The headline itself (`annDepth`, `AllToAllKDesignAnnealed`)
is stated in `Misc/Designs/Architectures/AllToAll/AllToAllAnnealedStatement.lean`; the general middle machinery
(`StrongKDesign/Annealed/*`, `StrongKDesign/Witness/*`) and other Statement files use the definitions below.

With `Kblk = arbKblk`, `ℓ = arbEll`, `Λ = arbLam` (the brickwork constants at `L = n`, `D = 1`), a middle block
has `N = Nann n q k Δ θ = ⌈(1 + 4 Kblk (n − 1)) Λ⌉₊ + ⌊k/2⌋ ⌈(1 + Kblk (2ℓ − 1)) Λ⌉₊` gates, and
`annT2 n q η = ⌈max(½((3q²+1)/(q²−1))² (n−1)(3 log n + log(1/η)), ((q+1)/(q−1))² n log(35n/η))⌉₊` i.i.d.
uniformly random gates form a strong 2-design with error `η`.

## Main definitions

* `annA`, `annA0`: the per-gate rates `4 Kblk (n − 1)` and `Kblk (2ℓ − 1)`;
* `annNord`, `annNq`, `Nann`: gate counts of the middle blocks;
* `annT2`: gates for a strong 2-design with error `η`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Per-gate rate of the ordinary and `Q` sectors: `4 Kblk (n − 1)`. -/
def annA (n q k : ℕ) (Δ θ : ℝ) : ℝ := 4 * arbKblk n q k Δ θ * ((n : ℝ) - 1)

/-- Per-gate rate of one pair-removal level (region of `2ℓ` sites averaged over orders): `Kblk (2ℓ − 1)`. -/
def annA0 (n q k : ℕ) (Δ θ : ℝ) : ℝ := arbKblk n q k Δ θ * (2 * (arbEll n q k θ : ℝ) - 1)

/-- Gates for the ordinary and `Q` sectors: `⌈(1 + annA) Λ⌉₊`. -/
def annNord (n q k : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + annA n q k Δ θ) * arbLam n q k θ⌉₊

/-- Gates per pair-removal level: `⌈(1 + annA0) Λ⌉₊`. -/
def annNq (n q k : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + annA0 n q k Δ θ) * arbLam n q k θ⌉₊

/-- The number of gates of a middle block: `annNord + ⌊k/2⌋ annNq`. -/
def Nann (n q k : ℕ) (Δ θ : ℝ) : ℕ := annNord n q k Δ θ + midJ k * annNq n q k Δ θ

/-- Gates after which `T` i.i.d. uniformly random gates are a strong 2-design with error `η` (also in the
`(1,1)` sector): `⌈max(randMixedTime, randSameTime)⌉₊` at the sparsest-cut constant `ĉ = 2/(n(n − 1))`. -/
def annT2 (n q : ℕ) (η : ℝ) : ℕ :=
  ⌈max (randMixedTime n q (2 / ((n : ℝ) * (n - 1))) η) (randSameTime n q (2 / ((n : ℝ) * (n - 1))) η)⌉₊

end StrongKDesign

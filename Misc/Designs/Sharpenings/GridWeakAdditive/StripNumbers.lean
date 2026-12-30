import Mathlib

/-!
# Numbers for one period on the strip: definitions

`oneStep`, `twoStep` are the maps that one layer induces on the weight of a single site and of two sites in one gate
across the strip. `siteSeq c x`, `twinSeq c x y` are these weights after `n` blocks. The start is `x = 2 c`, `y = 1` for
the total weight and `x = c`, `y = 0` for the weight of the empty set.

The structures `BaseNum`, `StepNum`, `PeriodNum` list the inequalities between these numbers that the proof uses: for
the first block, for each further block, and for the last block together with the layer across the strip.
-/

noncomputable section

namespace StrongDesign.GridAdditive.Strip

/-- The weight of one site in conflict: with weight `c` each, nothing is left or a gate with both ends. -/
def oneStep (c a : ℝ) : ℝ := c * (1 + a ^ 2)

/-- The weight of two sites in conflict, one in each column. -/
def twoStep (c a b : ℝ) : ℝ := c ^ 2 * (1 + 2 * a ^ 2 + b ^ 2)

/-- The weight of a single site after `n` blocks. -/
def siteSeq (c x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => oneStep c (oneStep c (siteSeq c x n))

/-- The weight of the two ends of a gate across the strip after `n` blocks. -/
def twinSeq (c x y : ℝ) : ℕ → ℝ
  | 0 => y
  | n + 1 => twoStep c (oneStep c (siteSeq c x n)) (twoStep c (siteSeq c x n) (twinSeq c x y n))

/-- The inequalities for the first block. `t = oneStep c (2 c)` and `t' = oneStep c c` are the weights of one site in
conflict in its second layer. -/
structure BaseNum (c δ : ℝ) : Prop where
  c_pos : 0 < c
  c_le : c ≤ 2 / 5
  /-- one pair of the first layer -/
  pair : oneStep c (2 * c) ^ 4 - oneStep c c ^ 4 ≤ δ
  /-- one site -/
  site : siteSeq c (2 * c) 1 ^ 2 - siteSeq c c 1 ^ 2 ≤ δ
  /-- a longer set on one line -/
  line : (oneStep c (2 * c) ^ 3) ^ 2 ≤ δ
  /-- sets that meet at least two lines -/
  lines : ((2 * c) ^ 4 * ((1 + (2 * c) ^ 2) / 2)) ^ 2 ≤ δ
  /-- sets with a pair and a conflict in the first layer -/
  open_pair : (2 * c * oneStep c (2 * c) ^ 2) ^ 2 ≤ δ
  /-- sets without a pair and with at least two conflicts in the first layer -/
  open_none : (c ^ 2 * (1 + 3 * oneStep c (2 * c) ^ 2)) ^ 2 ≤ δ

/-- The inequalities for a further block. `a`, `z` are the total weight and the empty weight of a site before the block,
`δ`, `δ'` the bounds on the difference of the squares before and after it, and `ω` is the bound on the weight of the
nonempty sets from a set that is closed under the first layer of the block. -/
structure StepNum (c a z δ δ' ω : ℝ) : Prop where
  c_pos : 0 < c
  c_le : c ≤ 2 / 5
  z_nonneg : 0 ≤ z
  z_le : z ≤ a
  a_le : 2 * a ^ 2 ≤ 1
  sq_le : a ^ 2 ≤ oneStep c a
  tot_le : (1 - c) * oneStep c a ^ 2 ≤ c
  δ_nonneg : 0 ≤ δ
  /-- `ω` for one pair, for a longer set on one line, and for at least two lines -/
  gap_pair : oneStep c a ^ 2 - oneStep c z ^ 2 ≤ ω
  gap_line : (oneStep c a ^ 2 - oneStep c z ^ 2) * oneStep c a + oneStep c z ^ 2 * (a ^ 2 - z ^ 2) ≤ ω
  gap_lines : (2 * c) ^ 4 * δ ≤ ω
  /-- `δ'` for one site and for one pair -/
  site : oneStep c (oneStep c a) ^ 2 - oneStep c (oneStep c z) ^ 2 ≤ δ'
  pair : oneStep c a ^ 4 - oneStep c z ^ 4 ≤ δ'
  /-- `δ'` for a longer set on one line, and for at least two lines -/
  line : 2 * oneStep c a ^ 3 * ω ≤ δ'
  lines : 2 * (c ^ 4 * (1 + 15 * a ^ 2)) * ω ≤ δ'
  /-- `δ'` for sets with conflicts in the first layer: with a pair, and without one -/
  open_pair : 2 * (2 * c) ^ 2 * oneStep c a ^ 2 * ω ≤ δ'
  open_none : 3 * c ^ 4 * (2 + 6 * oneStep c a ^ 2) * ω ≤ δ'

/-- The inequalities for the last block, from a set that is closed under the layer across the strip. `A`, `B` are the
total weight and the empty weight of a gate across the strip before the block, `η` is the bound for the period, and `γ`
the bound for sets on one pair of lines that are closed under the first layer of the block. -/
structure PeriodNum (c a z A B δ ω η γ : ℝ) : Prop where
  B_nonneg : 0 ≤ B
  B_le : B ≤ A
  γ_le : γ ≤ η
  /-- one pair in both columns -/
  pair : twoStep c a A ^ 2 - twoStep c z B ^ 2 ≤ γ
  /-- a longer set on one line in both columns -/
  line : (twoStep c a A ^ 2 - twoStep c z B ^ 2) * max (a ^ 2) (c ^ 2 * (1 + 3 * a ^ 2)) + twoStep c z B ^ 2 * δ ≤ γ
  /-- at least four lines -/
  lines : (2 * c) ^ 8 * δ ≤ η
  /-- at least four conflicts in the first layer -/
  open_four : (2 * c) ^ 4 * ω ≤ η
  /-- two sites in one gate across the strip -/
  open_two : c ^ 2 * (2 * (oneStep c a ^ 2 - oneStep c z ^ 2) + (twoStep c a A ^ 2 - twoStep c z B ^ 2)) ≤ η
  /-- two conflicts in the first layer, one pair of lines -/
  open_line : c ^ 2 * (2 * γ + 2 * ((2 * c) ^ 4 * δ)) ≤ η
  /-- two conflicts in the first layer, at least four lines -/
  open_lines : c ^ 2 * (2 * η + 2 * ((2 * c) ^ 6 * δ)) ≤ η

/-- All inequalities for the hopping weight `c` and the rate `u`, with the bounds `δ = d u ^ (2 j)`,
`ω = w u ^ (2 j + 2)`, `γ = g u ^ (2 j + 2)` after `j` blocks. -/
structure Numbers (c u d w g : ℝ) : Prop where
  base : BaseNum c (d * u ^ 2)
  step : ∀ j : ℕ, 1 ≤ j → StepNum c (siteSeq c (2 * c) j) (siteSeq c c j) (d * u ^ (2 * j)) (d * u ^ (2 * (j + 1)))
    (w * u ^ (2 * (j + 1)))
  period : ∀ j : ℕ, 1 ≤ j → PeriodNum c (siteSeq c (2 * c) j) (siteSeq c c j) (twinSeq c (2 * c) 1 j)
    (twinSeq c c 0 j) (d * u ^ (2 * j)) (w * u ^ (2 * (j + 1))) (u ^ (2 * (j + 1))) (g * u ^ (2 * (j + 1)))

end StrongDesign.GridAdditive.Strip

end

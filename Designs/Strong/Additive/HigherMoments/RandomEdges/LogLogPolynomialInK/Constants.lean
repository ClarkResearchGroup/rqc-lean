import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.Data
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.SiteWeights

/-!
# The constants of the recursion over cut levels, with explicit formulas

`Scales/` proves its estimates with constants that exist for every record `d : DC`. Here each constant is a definition,
as a function of the record `d` and of two numbers `b₁ < β` with `d.b₀ < b₁` and `λ (β + 1/β) < 2`. The initial
prefactor `d.C₀` depends on the error, so the place of `d.C₀` in the formulas matters: the constants that multiply the
number of gates (`burnC`, `stepRate`) do not contain it.

All estimates refer to weighted families of blocks with load `famLoad d = d.mult + 16`.

## Main definitions

* `Room d β b₁`: the conditions on `β` and `b₁`.
* `gapG`, `gapMu`: gain of the weights per boundary edge, and the factor `mu` in `ω = 1 + mu κ/E`.
* `geomC`, `sizeC`: the constants `C₁`, `C₂` of `WeightHyp`. `burnC`, `cutC0`: waiting time and size cut-off.
* `exitC`, `exitLoadC`, `stopClassC`, `stopSizeC`, `errC`: total mass of exits and stops.
* `stepTau`, `stepRate`, `stepC6`: weight of the operator sum in the potential, rate, and error of one gate.
* `changeC`, `crudeC`: cost of a change of the cut level, and the crude bound at the first level.
* `levLc`, `cutC`: logarithm of the ratio of two errors, and the coefficient of the size cut-off.
* `engineCount`: the number of gates.

## Main results

* `Room.one_lt_b₁`, `Room.gapG_pos`, `Room.gapMu_pos`: signs. `add_two_le_cutC`: the size cut-off exceeds a block.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

/-- The conditions on the two rates `b₁ < β`: they exceed the initial rate `d.b₀`, and `λ (β + 1/β) < 2`. -/
structure Room (d : DC) (β b₁ : ℝ) : Prop where
  b₀_lt : d.b₀ < b₁
  lt : b₁ < β
  room : d.lam * (β + 1 / β) < 2

/-- The load of the families of blocks used in the recursion. -/
abbrev famLoad (d : DC) : ℝ := (d.mult : ℝ) + 16

/-- The load of all starts on one site. -/
def wSiteC (d : DC) : ℝ := famLoad d * d.a * (4 / (1 - d.lam) + 4 / (1 - √d.lam) ^ 3)

/-- The factor of the edge entropies in the total source. -/
def wSrcC (d : DC) : ℝ := SetChain.countConst d.lam * famLoad d * d.a * (d.cS * d.cD)

/-- The gain `g` per boundary edge, half of `1 - (λ/2)(β + 1/β)`. -/
def gapG (d : DC) (β : ℝ) : ℝ := (1 - d.lam / 2 * (β + 1 / β)) / 2

/-- The factor `mu` in `ω = 1 + mu κ/E`. -/
def gapMu (d : DC) (β : ℝ) : ℝ := min (gapG d β / 2) ((1 - √d.lam) / 2)

/-- The constant `C₁` in `H ≤ C₁ b₁^|A|`. -/
def geomC (d : DC) (b₁ : ℝ) : ℝ := d.cH * (d.C₀ * (1 - d.b₀ / b₁)⁻¹ + 1)

/-- The constant `C₂` in `H ≤ C₂ Rw`. -/
def sizeC (d : DC) (β b₁ : ℝ) : ℝ := d.cH * (d.C₀ * (1 + (β + 1 / β) / (β - b₁)) + 1) + 2 * Fb β + β

/-- The factor of the waiting time after which the Bell defects obey the weights `Rw`. -/
def burnC (d : DC) (β : ℝ) : ℝ :=
  (8 + Real.log ((1 + 1 / (2 * gapG d β / (d.lam * Fb β))) ^ 2 + 2)) / gapG d β + 1

/-- The coefficient of `1 + log n` in the size cut-off for the weights. -/
def cutC0 (d : DC) (β b₁ : ℝ) : ℝ := 2 + 2 / Real.log (b₁ / d.b₀) + 2 / Real.log (β / b₁)

/-- The exits from one active set are at most `exitC` times `Rw` times the share of edges that leave the class. -/
def exitC (d : DC) (β b₁ : ℝ) : ℝ := d.lam / 2 * (sizeC d β b₁ + sizeC d β b₁ * β) + 4 * d.cS * d.cI

/-- The total load of the exits, weighted with `Rw`. -/
def exitLoadC (d : DC) (β b₁ : ℝ) : ℝ :=
  4 * (2 * wSiteC d) + 2 / gapG d β * (β ^ d.a * famLoad d + 2 * wSiteC d) * sizeC d β b₁

/-- The total load of the stops that fill a class. -/
def stopClassC (d : DC) (β b₁ : ℝ) : ℝ := 4 / (1 - b₁ / β) ^ 2 * β ^ d.a * famLoad d

/-- The total load of the stops at the size cut-off. -/
def stopSizeC (d : DC) (β : ℝ) : ℝ := β ^ d.a * famLoad d

/-- The constant of all exits and stops. -/
def errC (d : DC) (β b₁ : ℝ) : ℝ :=
  exitC d β b₁ * exitLoadC d β b₁ + geomC d b₁ * (stopClassC d β b₁ + stopSizeC d β)

/-- The weight of the operator sum in the potential. -/
def stepTau (d : DC) : ℝ := 1 / (2 * max 1 (wSrcC d) * d.mult * d.a')

/-- The rate: one gate at cut level `κ` multiplies the potential by `1 - stepRate κ/E`. -/
def stepRate (d : DC) (β : ℝ) : ℝ := min (gapMu d β / 2) (1 / (32 * d.a'))

/-- The error of one gate, relative to the rate. -/
def stepC6 (d : DC) (β b₁ : ℝ) : ℝ :=
  stepTau d * (errC d β b₁ + max 1 (wSrcC d) * (d.jmax * (d.mult + d.a ^ 2))) / stepRate d β +
    2 * d.cI * d.a * (16 + 8 * d.a ^ 2) + 1

/-- The operator sum from one start, relative to `E/κ` and to either of the two bounds of `WeightHyp`. -/
def levC (d : DC) (β b₁ : ℝ) : ℝ := max (2 * geomC d b₁ / gapG d β) (2 * sizeC d β b₁ / gapG d β)

/-- The cost of a change of the cut level by a factor two. -/
def changeC (d : DC) (β b₁ : ℝ) : ℝ :=
  2 * (1 + β) * levC d β b₁ * (2 * exitLoadC d β b₁) + 2 * levC d β b₁ * stopClassC d β b₁ +
    famLoad d * (1 + d.a ^ 2) * 2 * (levC d β b₁ * (4 * β ^ d.a)) + 1

/-- The operator sum is at most `crudeC n²` at every level. -/
def crudeC (d : DC) (β b₁ : ℝ) : ℝ := 2 * geomC d b₁ / gapG d β * b₁ ^ d.a * famLoad d + 1

/-- The exponent that each level must gain in addition to the logarithms of the numbers of classes. -/
def levLc (d : DC) (β b₁ : ℝ) : ℝ :=
  Real.log (2 * (4 * stepC6 d β b₁ + stepTau d * changeC d β b₁ + 1) + (d.cI + stepTau d * crudeC d β b₁) + 1)

/-- The coefficient of `1 + log n + log (1/v)` in the size cut-off `K`. -/
def cutC (d : DC) (β b₁ : ℝ) : ℝ :=
  cutC0 d β b₁ + (2 + |Real.log (2 * stepC6 d β b₁)|) / Real.log (β / b₁) + (d.a + 2)

/-- The number of gates after which the global relative entropy is at most `v`. Here `e = E/c`, `K` is the size cut-off
and `X` bounds `(E/κ) log |classes G κ|` at every cut level `κ`. Only `X` is multiplied by `log (1 + log n)`. -/
def engineCount (d : DC) (β b₁ : ℝ) (K n : ℕ) (e X v : ℝ) : ℝ :=
  burnC d β * (X + e * (1 + Real.log K)) + 2 * (1 + Real.log K) +
    1 / stepRate d β * (e * (2 * levLc d β b₁ + 3 + Real.log (1 / v)) +
      5 * X * (1 + Real.log (1 + Real.log n)))

/-! ## Signs -/

variable {d : DC} {β b₁ : ℝ}

theorem Room.one_lt_b₁ (h : Room d β b₁) (hd : d.Valid) : 1 < b₁ := lt_of_le_of_lt hd.b₀_ge h.b₀_lt

theorem Room.gapG_pos (h : Room d β b₁) : 0 < gapG d β := by
  have h1 := h.room
  unfold gapG
  linarith

theorem Room.gapMu_pos (h : Room d β b₁) (hd : d.Valid) : 0 < gapMu d β := by
  have h1 := h.gapG_pos
  have h2 := Real.sqrt_lt_sqrt hd.lam_pos.le hd.lam_lt
  rw [Real.sqrt_one] at h2
  exact lt_min (by linarith) (by linarith)

/-- The size cut-off exceeds the size of a block by at least two. -/
theorem add_two_le_cutC (h : Room d β b₁) (hd : d.Valid) : (d.a : ℝ) + 2 ≤ cutC d β b₁ := by
  have hb0 : 0 < d.b₀ := one_pos.trans_le hd.b₀_ge
  have hb1 : 0 < b₁ := one_pos.trans (h.one_lt_b₁ hd)
  have h1 : 0 < Real.log (b₁ / d.b₀) := Real.log_pos ((one_lt_div hb0).2 h.b₀_lt)
  have h2 : 0 < Real.log (β / b₁) := Real.log_pos ((one_lt_div hb1).2 h.lt)
  have h3 : 0 ≤ 2 / Real.log (b₁ / d.b₀) := by positivity
  have h4 : 0 ≤ 2 / Real.log (β / b₁) := by positivity
  have h5 : 0 ≤ (2 + |Real.log (2 * stepC6 d β b₁)|) / Real.log (β / b₁) := by positivity
  unfold cutC cutC0
  linarith

end StrongKDesign.ScaleChain

end

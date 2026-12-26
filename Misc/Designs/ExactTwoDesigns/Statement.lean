import Designs.Model.PathGapStatement
import Results.Definitions.DesignVariants

/-!
# Exact strong 2-designs from one-dimensional circuits

One-dimensional brickwork on `n` sites of dimension `q`: `T` layers of nearest-neighbour two-site gates, where layer `t`
acts on the pairs of sites `(i, i + 1)` with `i % 2 = (s + t) % 2` (`chainCircuit`).

* `ExactBrickwork`: if there is a perfect tensor on two sites, then `n` layers of independent gates, whose laws depend
  on the position, are an exact strong 2-design: error `0`, additive and relative, for two queries to any of
  `U, Uᵀ, U†, Ū`.
* `PerfectTensorOdd`, `PerfectTensorFour`: perfect tensors exist for all odd `q` and for `q = 4`.
* `ExactBrickworkLower`: `n - 2` layers are never enough. For every joint law of the gates, correlated or not, the
  error is then at least `1 - 1/q`. So the leading term `n` of the depth is optimal if there is a perfect tensor, also
  among correlated gate laws. Whether `n - 1` layers can be enough is not decided here.
* `ExactQubitChain`: for qubits, `2 n + 1` layers with correlated gates are enough if `n ≥ 4` is even. (There is no
  perfect tensor for `q = 2`, which is not proved here, so `ExactBrickwork` says nothing about qubits.)

The gate of `ExactBrickwork` at layer `t` on the sites `(i, i + 1)` is `(u₁ ⊗ u₂) g (v₁ ⊗ v₂)` (`dressedGate`). The
one-site gates `u₁, u₂, v₁, v₂` are Haar random, and `g` is the identity with probability `1 - q² b`, the swap with
probability `b`, and the perfect tensor with probability `(q² - 1) b`. Here `b = (q^(2 u) - 1)/(q^(2 u + 2) - 1)`
(`swapWeight`), and `u ≥ 1` is the integer `crossGap n t i`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign IsStrongRelativeDesign)

/-! ## Brickwork with arbitrary gates -/

/-- One gate `g t i` for each layer `t < T` and each pair of neighbouring sites `(i, i + 1)`. -/
abbrev GateArray (n q T : ℕ) := Fin T → Fin (n - 1) → UG (Fin q × Fin q)

/-- One layer: the gates `h i` on the pairs of sites `(i, i + 1)` with `i % 2 = r`. These pairs are disjoint. -/
def chainGates {n q : ℕ} (r : ℕ) (h : Fin (n - 1) → UG (Fin q × Fin q)) : Matrix (Reg n q) (Reg n q) ℂ :=
  (List.ofFn fun i : Fin (n - 1) => if i.1 % 2 = r then
    embedGate (pathEdge n i) (h i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) else 1).prod

/-- Brickwork of `T` layers with the gates `g`. Layer `0` acts first; layer `t` has the pairs `(i, i + 1)` with
`i % 2 = (s + t) % 2`. The entries of `g` at the other pairs are not used. -/
def chainCircuit {n q T : ℕ} (s : ℕ) (g : GateArray n q T) : Matrix (Reg n q) (Reg n q) ℂ :=
  (List.ofFn fun t : Fin T => chainGates ((s + t.1) % 2) (g t)).reverse.prod

/-- The law of the brickwork circuit if the gates have the joint law `P`. -/
def chainLaw {n q T : ℕ} (s : ℕ) (P : Measure (GateArray n q T)) : Measure (UG (Reg n q)) :=
  (P.map (chainCircuit s)).comap Subtype.val

/-! ## The gates -/

/-- The gate `u ⊗ v`. -/
def localGate {q : ℕ} (x : UG (Fin q) × UG (Fin q)) : UG (Fin q × Fin q) :=
  ⟨(x.1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (x.2 : Matrix (Fin q) (Fin q) ℂ), kronecker_mem_unitary x.1.2 x.2.2⟩

/-- The gate that exchanges the two sites. -/
def swapTwo (q : ℕ) : UG (Fin q × Fin q) :=
  ⟨Matrix.of fun a b => if a = b.swap then 1 else 0, by
    rw [mem_unitaryGroup_iff]
    ext a b
    have h : ∀ x y : Fin q × Fin q, x = y.swap ↔ x.swap = y := fun x y => by
      constructor <;> rintro rfl <;> simp
    simp [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, h, apply_ite]⟩

/-- `W` is a perfect tensor: the four-leg tensor `W_{ab,cd}` is unitary for each of the three ways to split its legs
into two pairs. The split `ab | cd` is the unitarity of `W` itself. -/
def IsPerfectTensor {q : ℕ} (W : UG (Fin q × Fin q)) : Prop :=
  (Matrix.of fun x y : Fin q × Fin q => (W : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x.1, y.1) (y.2, x.2)) ∈
      unitaryGroup (Fin q × Fin q) ℂ ∧
    (Matrix.of fun x y : Fin q × Fin q => (W : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (y.1, x.1) (y.2, x.2)) ∈
      unitaryGroup (Fin q × Fin q) ℂ

/-- The probability `b = (q^(2 u) - 1)/(q^(2 u + 2) - 1)` of the swap. For `q ≥ 2` it lies between `0` and
`1/q²`. -/
def swapWeight (q u : ℕ) : ℝ := ((q : ℝ) ^ (2 * u) - 1) / ((q : ℝ) ^ (2 * u + 2) - 1)

/-- The identity with probability `1 - q² b`, the swap with probability `b`, `W` with probability `(q² - 1) b`. These
are probabilities if `0 ≤ b ≤ 1/q²`. -/
def gateMix {q : ℕ} (W : UG (Fin q × Fin q)) (b : ℝ) : Measure (UG (Fin q × Fin q)) :=
  ENNReal.ofReal (1 - (q : ℝ) ^ 2 * b) • Measure.dirac 1 + ENNReal.ofReal b • Measure.dirac (swapTwo q) +
    ENNReal.ofReal (((q : ℝ) ^ 2 - 1) * b) • Measure.dirac W

/-- The law of `(u₁ ⊗ u₂) g (v₁ ⊗ v₂)` with independent `g` from `gateMix W b` and Haar random `u₁, u₂, v₁, v₂`. -/
def dressedGate {q : ℕ} (W : UG (Fin q × Fin q)) (b : ℝ) : Measure (UG (Fin q × Fin q)) :=
  (((haar (Fin q)).prod (haar (Fin q))).prod ((gateMix W b).prod ((haar (Fin q)).prod (haar (Fin q))))).map
    fun x => localGate x.1 * x.2.1 * localGate x.2.2

/-- The parameter `u` of the gate at layer `t` on the sites `(i, i + 1)`, all counted from `0`. For `t < n` and
`i + 1 < n` it is the smallest of the numbers `2 t + 1`, `2 i + 2`, `2 n - 2 - 2 i`, `2 n - 1 - 2 t`. So it is at least
`1`, and equal to `1` in the first and in the last layer. -/
def crossGap (n t i : ℕ) : ℕ := min (i + t + 2) (2 * n - 1 - i - t) - max (i + 1 - t) (t - i)

/-- The joint law of independent gates for `n` layers: the gate at layer `t` on `(i, i + 1)` has the law
`dressedGate W b` with `b = swapWeight q (crossGap n t i)`. -/
def exactGates (n : ℕ) {q : ℕ} (W : UG (Fin q × Fin q)) : Measure (GateArray n q n) :=
  Measure.pi fun t => Measure.pi fun i => dressedGate W (swapWeight q (crossGap n t.1 i.1))

/-! ## The statements -/

/-- **An exact strong 2-design in `n` layers.** If `W` is a perfect tensor, `n` layers of brickwork with the independent
gates `exactGates n W` have the same outcome probabilities as Haar measure in every experiment with two queries. The
first layer may have the even or the odd pairs of sites. -/
def ExactBrickwork : Prop :=
  ∀ (n q s : ℕ) (W : UG (Fin q × Fin q)), 2 ≤ n → 2 ≤ q → IsPerfectTensor W →
    IsStrongDesign (chainLaw s (exactGates n W)) 2 0 ∧ IsStrongRelativeDesign (chainLaw s (exactGates n W)) 2 0

/-- Perfect tensors exist for all odd `q`. -/
def PerfectTensorOdd : Prop := ∀ q : ℕ, Odd q → ∃ W : UG (Fin q × Fin q), IsPerfectTensor W

/-- A perfect tensor exists for `q = 4`. -/
def PerfectTensorFour : Prop := ∃ W : UG (Fin 4 × Fin 4), IsPerfectTensor W

/-- **`n - 2` layers are not enough.** Brickwork with `T ≤ n - 2` layers and any joint law `P` of the gates has strong
2-design error at least `1 - 1/q`, because one end of the chain cannot influence the other end. -/
def ExactBrickworkLower : Prop :=
  ∀ (n q s T : ℕ) (P : Measure (GateArray n q T)) (ε : ℝ), 2 ≤ q → T + 2 ≤ n → IsProbabilityMeasure P →
    IsStrongDesign (chainLaw s P) 2 ε → 1 - 1 / (q : ℝ) ≤ ε

/-- **Qubits: an exact strong 2-design in `2 n + 1` layers**, for even `n ≥ 4`. The joint law `P` of the gates may
be any probability law, also a correlated one. In the proof, the gates of one block of four sites and three layers are
chosen together. -/
def ExactQubitChain : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ P : Measure (GateArray n 2 (2 * n + 1)), IsProbabilityMeasure P ∧
    IsStrongDesign (chainLaw 0 P) 2 0 ∧ IsStrongRelativeDesign (chainLaw 0 P) 2 0

end StrongKDesign

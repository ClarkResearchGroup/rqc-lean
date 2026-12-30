import Designs.Model.MatchingStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeStatement
import Results.Definitions.Designs
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw

/-!
# The hub circuit: a strong 2-design with the smallest number of gates (statement)

This file imports only Mathlib (through the Statement files of `Designs` and `Results`).

There are `n = 2^D` sites, the numbers `x < 2^D`; direction `i` of the hypercube pairs `x` with `x + 2^i`. Let `2^h` be the
smallest power of two that is at least `log₂ n = D`. The *hub* is the set of the sites `x < 2^(D - h)`, the sites whose last
`h` bits are `0`. It has between `n / (2 log₂ n)` and `n / log₂ n` sites.

The circuit has three parts.

* The outer part `outerPart`: `3 c h` hypercube layers of all sites in each of the last `3 h` directions; then `c D` perfect
  matchings of the hub; then both once more, with the same matchings. So all but `O((log log n)²)` of its layers act on the
  hub only.
* The middle: one hypercube layer of all sites in each of the first `T` directions,
  `T = ⌈(1 + η/2) log n / (2 log ((q² + 1)/2))⌉`.
* The outer part in the reverse order.

* `HubCircuitDesign`: for every error `ε` there is a constant `c` such that for all large `D` the circuit has at most
  `(1 + η) n log n / (4 log ((q² + 1)/2))` gates, and it is a strong 2-design with additive error `ε` for all but a fraction
  `ε` of the choices of the matchings of the hub, and also if these matchings are random. For qubits this is `0.27 n log n`
  gates. By `GateCountLower` (`Results/LowerBounds/GateCount`) even a weak additive design needs as many, to leading order.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuitSmall

open StrongKDesign (matchSched)
open ApproxDesign (IsStrongDesign circuitLaw scheduleLaw)

/-! ## The circuit -/

/-- One hypercube layer of all `2^D` sites for each direction in the list. -/
def cubeLayers (D : ℕ) (ds : List ℕ) : List (Edge (2 ^ D)) := ds.flatMap (hcLayer D)

/-- The number `h` of bits that are `0` in the hub: `2^h` is the smallest power of two with `D ≤ 2^h`. -/
def hubBits (D : ℕ) : ℕ := Nat.clog 2 D

/-- The hub consists of the first `2^(D - h)` sites. -/
def hubIncl (D h : ℕ) (x : Fin (2 ^ (D - h))) : Fin (2 ^ D) :=
  Fin.castLE (Nat.pow_le_pow_right two_pos (Nat.sub_le D h)) x

/-- Gates on the hub, as gates on all sites. -/
def onHub (D h : ℕ) (L : List (Edge (2 ^ (D - h)))) : List (Edge (2 ^ D)) :=
  L.map fun e => ⟨(hubIncl D h e.1.1, hubIncl D h e.1.2), fun h' =>
    e.2 (Fin.castLE_injective (Nat.pow_le_pow_right two_pos (Nat.sub_le D h)) h')⟩

/-- `r` hypercube layers of all sites in each of the directions `D - 3 h, …, D - 1`, one direction after the other. -/
def cellLayers (D h r : ℕ) : List (Edge (2 ^ D)) :=
  cubeLayers D (List.replicate r ((List.range (3 * h)).map fun i => D - 3 * h + i)).flatten

/-- The outer part of the circuit; `σ` gives the perfect matchings of the hub. -/
def outerPart (D h r : ℕ) {R : ℕ} (σ : Fin R → Equiv.Perm (Fin (2 ^ (D - h)))) : List (Edge (2 ^ D)) :=
  cellLayers D h r ++ onHub D h (matchSched σ) ++ cellLayers D h r ++ onHub D h (matchSched σ)

/-- The circuit with `T` layers in the middle. -/
def hubGates (D h T r : ℕ) {R : ℕ} (σ : Fin R → Equiv.Perm (Fin (2 ^ (D - h)))) : List (Edge (2 ^ D)) :=
  outerPart D h r σ ++ cubeLayers D (List.range T) ++ (outerPart D h r σ).reverse

/-- The number of layers in the middle, for `n = 2^D`. -/
def midLayers (q : ℕ) (η : ℝ) (D : ℕ) : ℕ :=
  ⌈(1 + η / 2) * Real.log ((2 : ℝ) ^ D) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2))⌉₊

/-- `R` perfect matchings of the hub. -/
abbrev Matchings (c D : ℕ) : Type := Fin (c * D) → Equiv.Perm (Fin (2 ^ (D - hubBits D)))

/-- **The hub circuit** on `2^D` sites. -/
def hubCircuit (q : ℕ) (η : ℝ) (c D : ℕ) (σ : Matchings c D) : List (Edge (2 ^ D)) :=
  hubGates D (hubBits D) (midLayers q η D) (c * (3 * hubBits D)) σ

/-- The hub circuit with independent, uniformly random perfect matchings of the hub. -/
def hubSchedule (q : ℕ) (η : ℝ) (c D : ℕ) : RandomSchedule (2 ^ D) where
  Ω := Matchings c D
  prob _ := (Fintype.card (Matchings c D) : ℝ)⁻¹
  prob_nonneg _ := by positivity
  sum_prob := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  sched σ := hubCircuit q η c D σ

/-! ## The statement -/

/-- **The hub circuit is a strong 2-design with as few gates as a weak one.** Let `0 < η ≤ 1` and `ε > 0`. There is a
constant `c` such that for all large `D`, on `n = 2^D` sites: the hub has between `n / (2 log₂ n)` and `n / log₂ n` sites; the
hub circuit has at most `(1 + η) n log n / (4 log ((q² + 1)/2))` gates; for all but a fraction `ε` of the choices of the
matchings of the hub this fixed circuit is a strong 2-design with additive error `ε`; and so is the circuit with random
matchings. -/
def HubCircuitDesign : Prop :=
  ∀ (q : ℕ) (η ε : ℝ), 2 ≤ q → 0 < η → η ≤ 1 → 0 < ε → ∃ c D₀ : ℕ, 1 ≤ c ∧ ∀ D : ℕ, D₀ ≤ D →
    ((2 : ℝ) ^ D / (2 * D) ≤ (2 : ℝ) ^ (D - hubBits D) ∧ (2 : ℝ) ^ (D - hubBits D) ≤ (2 : ℝ) ^ D / D) ∧
    (∀ σ : Matchings c D, ((hubCircuit q η c D σ).length : ℝ) ≤
      (1 + η) * ((2 : ℝ) ^ D * Real.log ((2 : ℝ) ^ D) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)))) ∧
    (∃ B : Finset (Matchings c D), (B.card : ℝ) ≤ ε * Fintype.card (Matchings c D) ∧
      ∀ σ, σ ∉ B → IsStrongDesign (circuitLaw q (hubCircuit q η c D σ).get) 2 ε) ∧
    IsStrongDesign (scheduleLaw q (hubSchedule q η c D)) 2 ε

end HubCircuitSmall

end StrongDesign

end

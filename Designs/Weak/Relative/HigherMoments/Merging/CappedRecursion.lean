import Designs.Weak.Relative.HigherMoments.Merging.CappedCopies
import Designs.Weak.Relative.HigherMoments.Merging.CopyChannels

/-!
# The recursion in the number of copies, for any sequence of channels with a gain

Let `Ψ 0, Ψ 1, …` be channels that act in the same way on every number of copies (`j` random gates, `j` random
matchings, `j` windows of a fixed circuit). Suppose that every step lowers an exponential bound on the squared norms
after the twirls of the blocks of a partition `P` by the factor `exp (-g · restCap m B P)`, where `B` is a largest
block. This file proves that `O((k + log n) / g)` steps bring the squared norms to at most `exp (C k + ψ P)` times the
squared norm after the global twirl, where `ψ` is the potential in the exponential bounds. The factor `log (2k)` of the
general theorem `hsN_partCE_singlesP_le` does not occur.

## Main results

* `DropChan Ψ`: the channel is positive, is absorbed by the global twirl, and commutes with `dropCopies`.
* `CapGain m g ψ Ψ Ψ'`: the gain of the step from `Ψ` to `Ψ'`.
* `profH`: the excess `H(s)` in the exponent that is allowed when `s` steps remain.
* **`exists_start_of_gain`**: the bound `exp (C k + ψ P)` after `C (k + log n) / g` steps.
* **`hsN_partCE_singlesP_le_of_start`**: from the bound `exp (B + potPhi P / 200000)` to the factor `1 + ε` at the
  partition into single sites, in `1100000 (B + 1 + log n + log (1/ε)) / r` steps with the rate `r`.

**Proof idea.** Strong induction on the number `d` of copies, then induction on the number of steps. Let `τ = 2^e` be
the threshold for the remaining number of steps. If `τ ≤ restCap m B P`, then the last step lowers the exponent by `g
τ`, and `H` decreases by the same amount. Otherwise `h = min(d, k/τ + 1)` copies are removed at once. This costs `C τ h`
in the exponent (`exists_removal_const`). The bound for `d - h` copies is ahead by `J h` steps, and this pays for the
cost, because the threshold stays at least `τ / 2` during these steps. The thresholds `2^e` last `J (k / 2^e + 1)` steps
each, so the total number of steps is of order `(k + log n) / g`.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The maps `Ψ` are positive, are absorbed by the global Haar twirl and commute with the removal of any number of
copies. -/
structure DropChan (Ψ : CopyMaps n q) : Prop where
  pos : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    Y.PosSemidef → (Ψ t α Y).PosSemidef
  haar : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    haarCE t 0 α (Ψ t α Y) = haarCE t 0 α Y
  drop : ∀ (h t : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ),
    dropCopies h t α (Ψ (h + t) α Y) = Ψ t ((Fin h → Reg n q) × α) (dropCopies h t α Y)

/-- The step from `Ψ` to `Ψ'` has the gain `g`: every bound `exp (b + ψ P) N` on the squared norms after the twirls of
the blocks of all partitions `P` improves by the factor `exp (-g · restCap m B P)`, where `B` is a largest block of `P`.
-/
def CapGain (m : ℕ) (g : ℝ) (ψ : List (Finset (Fin n)) → ℝ) (Ψ Ψ' : CopyMaps n q) : Prop :=
  ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    Y.PosSemidef → ∀ b N : ℝ, 0 < N → (∀ P, ValidP P → hsN (partCE t α P (Ψ t α Y)) ≤ Real.exp (b + ψ P) * N) →
    ∀ P, ValidP P → ∀ B ∈ P, (∀ A ∈ P, A.card ≤ B.card) →
      hsN (partCE t α P (Ψ' t α Y)) ≤ Real.exp (b + ψ P - g * restCap m B P) * N

/-- **The recursion in the number of copies.** There is a constant `C > 0`, which depends on `q` only, such that for
`k⁸ ≤ qⁿ` and `2 k² ≤ q^m`, any `N ≥ C (k + log n) / g` steps with the gain `g ≤ 1` bring the squared norm after the
twirls of the blocks of any partition `P` to at most `exp (C k + ψ P)` times the squared norm after the global twirl,
for every number `t ≤ k` of copies. -/
theorem exists_start_of_gain (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ (n k m N : ℕ) (g : ℝ)
    (ψ : List (Finset (Fin n)) → ℝ) (Ψ : ℕ → CopyMaps n q),
    4 ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n → 2 * k ^ 2 ≤ q ^ m → 0 < g → g ≤ 1 → (∀ P, ValidP P → 0 ≤ ψ P) →
    (∀ j, DropChan (Ψ j)) → (∀ j < N, CapGain m g ψ (Ψ j) (Ψ (j + 1))) → C * ((k + Real.log n) / g) ≤ N →
    ∀ t ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      Y.PosSemidef → ∀ P, ValidP P →
      hsN (partCE t α P (Ψ N t α Y)) ≤ Real.exp (C * k + ψ P) * hsN (haarCE t 0 α Y) := by
  sorry

/-- **From the bound at the start to the partition into single sites.** Let `X 0, …, X N` be positive semidefinite
matrices with the same global twirl as `Y`. If the squared norms of `X 0` after the twirls of the blocks of `P` are at
most `exp (B + potPhi P / 200000)` times that of the global twirl, and every step improves exponential bounds at the
rate `r`, then `N ≥ 1100000 (B + 1 + log n + log (1/ε)) / r` steps give the factor `1 + ε` at the partition into single
sites. -/
theorem hsN_partCE_singlesP_le_of_start {t N : ℕ} {α : Type} [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hn : 1 ≤ n)
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    {X : ℕ → Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hX : ∀ j, (X j).PosSemidef)
    (hhaar : ∀ j, haarCE t 0 α (X j) = haarCE t 0 α Y) {B r ε : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : ∀ P, ValidP P →
      hsN (partCE t α P (X 0)) ≤ Real.exp (B + 1 / 200000 * potPhi P) * hsN (haarCE t 0 α Y))
    (hstep : ∀ j < N, StepGain r 2 (fun P => hsN (partCE t α P (X j))) fun P => hsN (partCE t α P (X (j + 1))))
    (hN : 1100000 * ((B + 1 + Real.log n + Real.log (1 / ε)) / r) ≤ N) :
    hsN (partCE t α (singlesP n) (X N)) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  sorry

end StrongKDesign

end

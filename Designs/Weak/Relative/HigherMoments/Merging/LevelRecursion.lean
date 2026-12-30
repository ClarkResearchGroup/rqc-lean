import Designs.Weak.Relative.HigherMoments.Merging.CappedRecursion

/-!
# The recursion in the number of copies, for gains that depend on the partition

Let `Ψ 0, Ψ 1, …` be channels that act in the same way on every number of copies. Suppose that a step lowers an
exponential bound on the squared norms after the twirls of the blocks of a partition `P` by the factor
`exp (-g e · 2^e)`, whenever `2^e ≤ restCap m B P` for a largest block `B`. The gains `g 0 ≤ g 1 ≤ …` may grow with
`e`. This file bounds the number of steps after which the squared norms are at most `exp (100 log(q) k + ψ P)` times
the squared norm after the global twirl.

## Main definitions

* `LevelGain m g ψ ψ' Ψ Ψ'`: the gain of the step from `Ψ`, with the potential `ψ`, to `Ψ'`, with the potential `ψ'`.

## Main results

* `hsN_partCE_le_dropCopies`: removing `h` copies costs at most the factor `exp (100 log(q) τ h)`.
* **`start_of_levelGain`**: `500 log(q) (k / g 0 + S)` steps are enough, where `S` bounds the sum of `1 / g e` over the
  `e` with `2^e` below `n / 4`.
* **`start_of_capGain`**: for a single gain `g`, `1000 log(q) (k + log n) / g` steps are enough.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The step from `Ψ` to `Ψ'` has the gains `g e` for the potentials `ψ` and `ψ'`: if the squared norms after `Ψ` and
the twirls of the blocks are at most `exp (b + ψ P) N` for all partitions `P`, then after `Ψ'` they are at most
`exp (b + ψ' P - g e · 2^e) N` for every `e` with `2^e ≤ restCap m B P`, where `B` is a largest block of `P`. -/
def LevelGain (m : ℕ) (g : ℕ → ℝ) (ψ ψ' : List (Finset (Fin n)) → ℝ) (Ψ Ψ' : CopyMaps n q) : Prop :=
  ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    Y.PosSemidef → ∀ b N : ℝ, 0 < N → (∀ P, ValidP P → hsN (partCE t α P (Ψ t α Y)) ≤ Real.exp (b + ψ P) * N) →
    ∀ P, ValidP P → ∀ B ∈ P, (∀ A ∈ P, A.card ≤ B.card) → ∀ e : ℕ, 2 ^ e ≤ restCap m B P →
      hsN (partCE t α P (Ψ' t α Y)) ≤ Real.exp (b + ψ' P - g e * 2 ^ e) * N

/-- A gain `g` for all partitions is the gain `g` for every `e`. -/
theorem CapGain.levelGain {m : ℕ} {g : ℝ} (hg : 0 ≤ g) {ψ ψ' : List (Finset (Fin n)) → ℝ} {Ψ Ψ' : CopyMaps n q}
    (h : CapGain m g ψ ψ' Ψ Ψ') : LevelGain m (fun _ => g) ψ ψ' Ψ Ψ' := by
  intro t α _ _ Y hY b N hN hb P hP B hB hmax e he
  refine (h t α Y hY b N hN hb P hP B hB hmax).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN.le)
  have h1 : (2 : ℝ) ^ e ≤ restCap m B P := by exact_mod_cast he
  linarith only [mul_le_mul_of_nonneg_left h1 hg]

/-- **Removing `h` of `h + t ≤ k` copies, several large blocks.** For every partition `P` with a block `B`,
`2 k² ≤ q^|B|`, and for every `m` with `2 k² ≤ q^m`, the squared norm after the twirls of the blocks is at most
`exp (100 log(q) τ h)` times the same quantity for `dropCopies Z` on `t` copies, if `h + t ≤ τ h` and
`restCap m B P ≤ τ`. -/
theorem hsN_partCE_le_dropCopies (hq : 2 ≤ q) {k m h t : ℕ} {τ : ℝ} (α : Type) [Fintype α] [DecidableEq α]
    {P : List (Finset (Fin n))} {B : Finset (Fin n)} {Z : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ}
    (hk : h + t ≤ k) (hh : 1 ≤ h) (hm : 2 * k ^ 2 ≤ q ^ m) (hτ : 1 ≤ τ) (hhτ : ((h + t : ℕ) : ℝ) ≤ τ * h)
    (hP : ValidP P) (hB : B ∈ P) (hBq : 2 * k ^ 2 ≤ q ^ B.card) (hcap : (restCap m B P : ℝ) ≤ τ) (hZ : Z.PosSemidef) :
    hsN (partCE (h + t) α P Z) ≤ Real.exp (100 * Real.log q * τ * h) *
      hsN (partCE t ((Fin h → Reg n q) × α) P (dropCopies h t α Z)) := by
  sorry

/-- **The recursion in the number of copies, with gains `g 0 ≤ g 1 ≤ …`.** Let `k⁸ ≤ qⁿ` and `2 k² ≤ q^m`, and let `S`
bound the sums of `1 / g e` over `e < E` for all `E` with `4 · 2^E ≤ n`. Then `N ≥ 500 log(q) (k / g 0 + S)` steps
bring the squared norm after the twirls of the blocks of any partition `P` to at most `exp (100 log(q) k + ψ N P)` times
the squared norm after the global twirl, for every number `t ≤ k` of copies. -/
theorem start_of_levelGain (hq : 2 ≤ q) {k m N : ℕ} {g : ℕ → ℝ} {S : ℝ} {ψ : ℕ → List (Finset (Fin n)) → ℝ}
    {Ψ : ℕ → CopyMaps n q} (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k ^ 8 ≤ q ^ n) (hm : 2 * k ^ 2 ≤ q ^ m) (hg0 : 0 < g 0)
    (hg : Monotone g) (hg1 : ∀ e, g e ≤ 1) (hS0 : 0 ≤ S)
    (hS : ∀ E : ℕ, 4 * 2 ^ E ≤ n → ∑ e ∈ range E, 1 / g e ≤ S) (hψ : ∀ j P, ValidP P → 0 ≤ ψ j P)
    (hΨ : ∀ j, DropChan (Ψ j)) (hgain : ∀ j < N, LevelGain m g (ψ j) (ψ (j + 1)) (Ψ j) (Ψ (j + 1)))
    (hN : 500 * Real.log q * (k / g 0 + S) ≤ N) {t : ℕ} (ht : t ≤ k) (α : Type) [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) {P : List (Finset (Fin n))}
    (hP : ValidP P) :
    hsN (partCE t α P (Ψ N t α Y)) ≤ Real.exp (100 * Real.log q * k + ψ N P) * hsN (haarCE t 0 α Y) := by
  sorry

/-- **The recursion in the number of copies, with a single gain `g`.** For `k⁸ ≤ qⁿ` and `2 k² ≤ q^m`,
`N ≥ 1000 log(q) (k + log n) / g` steps bring the squared norm after the twirls of the blocks of any partition `P` to at
most `exp (100 log(q) k + ψ N P)` times the squared norm after the global twirl, for every number `t ≤ k` of copies. -/
theorem start_of_capGain (hq : 2 ≤ q) {k m N : ℕ} {g : ℝ} {ψ : ℕ → List (Finset (Fin n)) → ℝ} {Ψ : ℕ → CopyMaps n q}
    (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k ^ 8 ≤ q ^ n) (hm : 2 * k ^ 2 ≤ q ^ m) (hg : 0 < g) (hg1 : g ≤ 1)
    (hψ : ∀ j P, ValidP P → 0 ≤ ψ j P) (hΨ : ∀ j, DropChan (Ψ j))
    (hgain : ∀ j < N, CapGain m g (ψ j) (ψ (j + 1)) (Ψ j) (Ψ (j + 1)))
    (hN : 1000 * Real.log q * ((k + Real.log n) / g) ≤ N) {t : ℕ} (ht : t ≤ k) (α : Type) [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) {P : List (Finset (Fin n))}
    (hP : ValidP P) :
    hsN (partCE t α P (Ψ N t α Y)) ≤ Real.exp (100 * Real.log q * k + ψ N P) * hsN (haarCE t 0 α Y) := by
  sorry

end StrongKDesign

end

import Designs.Weak.Relative.HigherMoments.Merging.Count
import Designs.Weak.Relative.HigherMoments.Merging.CopyRecursion
import Designs.Weak.Relative.HigherMoments.Merging.LowerCopy

/-!
# The norm bound for sequences of channels that act in the same way on every number of copies

Fixed circuits, random gates and random matchings give channels `Ψ j` (the first `j` steps) for every number `t` of copies
and every reference. This file proves one norm bound for all of them.

## Main results

* `CopyChan Ψ`: the channel `Ψ` is positive, is absorbed by the global Haar twirl, and commutes with the removal of one
  copy (`dropCopy`).
* `copyChan_id`, `CopyChan.gate`, `copyChan_chanList`, `CopyChan.sum`: the identity, further gates, gate lists and mixtures.
* **`hsN_partCE_singlesP_le`**: if every step improves exponential bounds at the rates of a system of scales, then
  `10¹⁰ (log q · k min(L, n) / r 0 + L (J + 1) X + log (1/ε) / r 0)` steps, `L = log (2 k)`, bring the squared norm of every
  positive semidefinite matrix, after the twirls of all single sites, within the factor `1 + ε` of its value after the
  global Haar twirl, for every number `t ≤ k` of copies.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- A linear map on the matrices of `t` copies with reference `α`, for all `t` and `α`. -/
abbrev CopyMaps (n q : ℕ) := ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α],
  Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-- The maps `Ψ` are positive, are absorbed by the global Haar twirl and commute with the removal of one copy. -/
structure CopyChan {n q : ℕ} (Ψ : CopyMaps n q) : Prop where
  pos : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    Y.PosSemidef → (Ψ t α Y).PosSemidef
  haar : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    haarCE t 0 α (Ψ t α Y) = haarCE t 0 α Y
  drop : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ),
    dropCopy t α (Ψ (t + 1) α Y) = Ψ t (Reg n q × α) (dropCopy t α Y)

variable {n q : ℕ}

theorem copyChan_id : CopyChan (n := n) (q := q) fun _ _ _ _ => LinearMap.id := by
  sorry

/-- One more gate. -/
theorem CopyChan.gate {Ψ : CopyMaps n q} (h : CopyChan Ψ) (e : Edge n) :
    CopyChan fun t α _ _ => gateCE t 0 α e ∘ₗ Ψ t α := by
  sorry

/-- The composition of two such channels. -/
theorem CopyChan.comp {Ψ Ψ' : CopyMaps n q} (h : CopyChan Ψ) (h' : CopyChan Ψ') :
    CopyChan fun t α _ _ => Ψ t α ∘ₗ Ψ' t α := by
  sorry

theorem copyChan_chanList (l : List (Edge n)) : CopyChan (n := n) (q := q) fun t α _ _ => chanList t 0 α l := by
  sorry

/-- A mixture with weights `w`. -/
theorem CopyChan.sum {σ : Type*} [Fintype σ] {Ψ : σ → CopyMaps n q} (h : ∀ i, CopyChan (Ψ i)) {w : σ → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    CopyChan fun t α _ _ => ∑ i, ((w i : ℝ) : ℂ) • Ψ i t α := by
  sorry

/-- **The norm bound for all architectures.** Let `Ψ 0, Ψ 1, …` be channels that act in the same way on every number of
copies, such that each of the first `N` steps improves exponential bounds at the rate `r l` for partitions with at least
`2 R l` blocks, for all scales `l ≤ J`. If
`N ≥ 10¹⁰ (log q · k min(L, n) / r 0 + L (J + 1) X + log (1/ε) / r 0)` with `L = log (2 k)`, then for every `t ≤ k` and
every positive semidefinite `Y` the squared norm of `Ψ N Y` after the twirls of all single sites is at most `1 + ε` times
the squared norm of `Y` after the global Haar twirl. -/
theorem hsN_partCE_singlesP_le {k J N : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hR : RateScales n J R r X) {Ψ : ℕ → CopyMaps n q} (hΨ : ∀ j, CopyChan (Ψ j))
    (hstep : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      ∀ j < N, ∀ l ≤ J, StepGain (r l) (2 * R l) (fun P => hsN (partCE t α P (Ψ j t α Y)))
        fun P => hsN (partCE t α P (Ψ (j + 1) t α Y)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 10 ^ 10 * (Real.log q * (k * min (Real.log (2 * k)) n) / r 0 + Real.log (2 * k) * ((J + 1) * X) +
      Real.log (1 / ε) / r 0) ≤ N)
    {t : ℕ} (ht : t ≤ k) (α : Type) [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) :
    hsN (partCE t α (singlesP n) (Ψ N t α Y)) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  sorry

end StrongKDesign

end

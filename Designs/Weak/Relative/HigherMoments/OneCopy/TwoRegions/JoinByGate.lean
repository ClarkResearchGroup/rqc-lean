import Designs.Weak.Relative.HigherMoments.OneCopy.OneGate
import Designs.Weak.Relative.HigherMoments.OneCopy.TwoRegions.Overlap

/-!
# One gate between two regions of low degree

Part D of the plan, Lemma M. This is the only fact about gates between different groups that the proofs for the star
and for windows of bounded depth use. After the average over a gate between two disjoint regions, low degree on each
region gives low degree on the union.

## Main results

* **`exists_norm_gate_between_le`**: if the Casimir operators of `R` and `S` are at most `τ` and `v`, then the part on
  which that of `R ∪ S` is larger than `w` has norm at most a power of `(1 + τ) (1 + v)^C₃ / (1 + w)` after the
  average over the gate. The gate may have either orientation, so the roles of `R` and `S` can be exchanged.
* **`exists_norm_gate_block_le`**: the case in which `S` is an averaged block. Here the power of `1 + τ` is one and
  there is no loss from `S`. This is the case for the star (Lemma A), and also when a gate of a window with bounded
  depth meets an averaged block.

**Proof idea.** Let `y ∈ S` be an end of the gate, and `R' = R ∪ {y}`. By `exists_norm_gate_leaving_le` the Casimir
operator of `R'` is small after the gate. The regions `R'` and `S` have the common site `y`, so
`exists_norm_overlap_le` applies.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsCLM)

/-- **One gate between two regions.** The exponents `C₃` and `c` are absolute, `C` depends on `q` only. -/
theorem exists_norm_gate_between_le : ∃ C₃ c : ℝ, 0 ≤ C₃ ∧ 0 < c ∧ ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 1 ≤ C ∧ ∀ {n t : ℕ}
    (α : Type) [Fintype α] [DecidableEq α] {R S : Finset (Fin n)} {e : Edge n}, Disjoint R S →
      (e.1.1 ∈ R ∧ e.1.2 ∈ S ∨ e.1.2 ∈ R ∧ e.1.1 ∈ S) → ∀ τ v w : ℝ, 0 ≤ τ → 0 ≤ v → 0 ≤ w →
        ‖hsCLM (gateCE t 0 α e) * regionVLow q t α R τ * regionVLow q t α S v *
            (1 - regionVLow q t α (R ∪ S) w)‖ ^ 2 ≤ C * ((1 + τ) * (1 + v) ^ C₃ / (1 + w)) ^ c := by
  sorry

/-- **One gate between a region and an averaged block.** -/
theorem exists_norm_gate_block_le : ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 1 ≤ C ∧ ∀ {n t : ℕ} (α : Type)
    [Fintype α] [DecidableEq α] {R S : Finset (Fin n)} {e : Edge n}, Disjoint R S →
      (e.1.1 ∈ R ∧ e.1.2 ∈ S ∨ e.1.2 ∈ R ∧ e.1.1 ∈ S) → ∀ τ w : ℝ, 0 ≤ τ → 0 ≤ w →
        ‖hsCLM (gateCE t 0 α e) * regionVLow q t α R τ * hsCLM (regionCE t 0 α S) *
            (1 - regionVLow q t α (R ∪ S) w)‖ ^ 2 ≤ C * ((1 + τ) / (1 + w)) ^ c := by
  obtain ⟨C₃, c, -, hc, h⟩ := exists_norm_gate_between_le
  refine ⟨c, hc, fun q hq => ?_⟩
  obtain ⟨C, hC, h⟩ := h q hq
  refine ⟨C, hC, fun {n t} α _ _ {R S e} hRS he τ w hτ hw => ?_⟩
  have h1 := h (t := t) α hRS he τ 0 w hτ le_rfl hw
  rwa [regionVLow_zero (q := q) (by omega) S, add_zero, Real.one_rpow, mul_one] at h1

end StrongKDesign

end

import Designs.Strong.Relative.DegreeDecay.ShortChain
import Designs.Weak.Relative.HigherMoments.OneCopy.RegionCasimir
import RqcLean.Haar.Weingarten.SiteMomentBound

/-!
# One gate that leaves a region

Part C of the plan, first piece; also used in part D. Let `S` be a set of sites and `e` a gate with exactly one end in
`S`. After the average over the gate, a small Casimir operator of `S` implies a small one of `S` together with the
other end of the gate, up to a factor and a power.

## Main results

* **`exists_gate_shiftRpow_le`**: the inequality for the powers `(L + regionV)^(-r)`, for all small `r`.
* **`exists_norm_gate_leaving_le`**: the same with the spectral projections. This is (3.2) of the paper proof.

**Proof idea.** `LieAction.exists_integral_conj_le_site` (`RqcLean/Haar/Weingarten/GateAverage.lean`) is this
inequality for the register `α × (Fin q × Fin q)`. Its hypothesis on the moments is `siteMoments_of_three_le` for
`q ≥ 3` and `siteMoments_halfPauli` for `q = 2`. A region `S` and a gate in any position give such a splitting of the
register, as in `exists_gateSplitting` for intervals of a chain. Smaller exponents follow because `x ↦ x^θ` is
operator concave for `0 ≤ θ ≤ 1`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsCLM shiftRpow)

/-- **One gate at a region, for powers.** The constants depend on `q` only. The set `S ∪ {e.1.1, e.1.2}` is `S` and the
other end of the gate. -/
theorem exists_gate_shiftRpow_le {q : ℕ} (hq : 2 ≤ q) : ∃ L C r₀ : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
    ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α] {S : Finset (Fin n)} {e : Edge n}, IsConflict S e →
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        hsCLM (gateCE t 0 α e) * shiftRpow L (regionV q t α S) (-r) * hsCLM (gateCE t 0 α e) ≤
          C • (shiftRpow L (regionV q t α (S ∪ {e.1.1, e.1.2})) (-r) * hsCLM (gateCE t 0 α e)) := by
  sorry

/-- **One gate at a region, for spectral projections.** On operators with `regionV ≤ τ` on `S` and `regionV > w` on
`S` and the other end of the gate, the average over the gate has norm at most a power of `(1 + τ) / (1 + w)`. -/
theorem exists_norm_gate_leaving_le {q : ℕ} (hq : 2 ≤ q) : ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ {n t : ℕ} (α : Type)
    [Fintype α] [DecidableEq α] {S : Finset (Fin n)} {e : Edge n}, IsConflict S e → ∀ τ w : ℝ, 0 ≤ τ → 0 ≤ w →
      ‖hsCLM (gateCE t 0 α e) * regionVLow q t α S τ * (1 - regionVLow q t α (S ∪ {e.1.1, e.1.2}) w)‖ ^ 2 ≤
        C * ((1 + τ) / (1 + w)) ^ c := by
  sorry

end StrongKDesign

end

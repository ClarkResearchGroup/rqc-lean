import Designs.Weak.Relative.HigherMoments.EveryCircuit.OneSite
import Designs.Weak.Relative.HigherMoments.EveryCircuit.TransportOperator
import Designs.Weak.Relative.HigherMoments.Merging.Merge
import Designs.Weak.Relative.HigherMoments.OneCopy.OneGate

/-!
# A comparison is carried through a gate

Let `M`, `D` and `R` be disjoint averaged blocks and `{x, y}` a gate with `x ∈ M` and `y ∈ D`. A factor
`(L + V_(M ∪ R))^s` compares `M` with `R`. After the gate the blocks `M` and `D` are merged, and the factor compares
`M ∪ D` with `R`, or they are split, and the factor compares `T` with `R`; here `T` is either the rest `M \ x` of the
block or the gate `{x, y}`, as we like. The exponent does not change, and the weights are those of a gate without such
a factor, up to `C |s|`. Since the merging lowers the mean of `exp (a potPhi)` by the factor `exp (- a / 29)`, a gate of
this kind costs nothing if `|s|` is small compared with `a`.

## Main results

* `norm_sq_blockAvg_gate_le`: the gap of the gate, for the operators on the range of the average over `R`.
* **`exists_transport_le`** (Lemma 3).

**Proof.** `Rqc.transport_of_bounds` for the exponent `σ = ± s₀`. The hypotheses `hpos`, `hneg` and `hmerged` are
`exists_site_shiftRpow_le` for the block `M ∪ D` and its parts `M` and `T`; `htarget` is `exists_forget_le` for the part
`T` of `M ∪ D`; `hsplit` is `exists_forget_le` for the part `T` of `M` if `T = M \ x`. If `T` is the gate, it is
`exists_forget_le` for the part `{x}` of `M`, followed for `σ > 0` by `regionV_le_of_subset` and for `σ < 0` by the
inequality for one gate (`region_shiftRpow_mul_le`). The gap is `pairGapAt_mergeP`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsCLM shiftRpow)

/-- The gap of one gate between two averaged blocks. On operators that are fixed by the averages over `M`, `D` and `R`
and vanish under that over `M ∪ D`, the average over the gate lowers the squared norm by the factor `1 - mergeP`. -/
theorem norm_sq_blockAvg_gate_le {q : ℕ} (hq : 2 ≤ q) {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    {M D R : Finset (Fin n)} {x y : Fin n} (hMD : Disjoint M D) (hMR : Disjoint M R) (hDR : Disjoint D R) (hx : x ∈ M)
    (hy : y ∈ D) :
    ‖blockAvg q t α M * blockAvg q t α D * blockAvg q t α R * blockAvg q t α {x, y} *
        (1 - blockAvg q t α (M ∪ D) * blockAvg q t α R)‖ ^ 2 ≤ 1 - mergeP M.card D.card := by
  sorry

/-- **Lemma 3: transport through a gate**, for both signs of the exponent `s` and both choices of the part `T` that
stays in the comparison. The constants depend on `q` and `L` only. -/
theorem exists_transport_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) :
    ∃ C s₀ : ℝ, 1 ≤ C ∧ 0 < s₀ ∧ s₀ ≤ 1 ∧ ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
      {M D R T : Finset (Fin n)} {x y : Fin n}, Disjoint M D → Disjoint M R → Disjoint D R → x ∈ M → y ∈ D →
      (T = M.erase x ∧ T.Nonempty ∨ T = {x, y}) → ∀ s : ℝ, |s| ≤ s₀ →
        blockAvg q t α {x, y} * (blockAvg q t α M * blockAvg q t α D * blockAvg q t α R *
            shiftRpow L (regionV q t α (M ∪ R)) s) * blockAvg q t α {x, y} ≤
          (mergeP M.card D.card + C * |s|) •
              (shiftRpow L (regionV q t α (M ∪ D ∪ R)) s * (blockAvg q t α (M ∪ D) * blockAvg q t α R)) +
            (1 - mergeP M.card D.card + C * |s|) •
              (shiftRpow L (regionV q t α (T ∪ R)) s * (blockAvg q t α (M.erase x) * blockAvg q t α {x, y} *
                blockAvg q t α (D.erase y) * blockAvg q t α R)) := by
  sorry

end StrongKDesign

end

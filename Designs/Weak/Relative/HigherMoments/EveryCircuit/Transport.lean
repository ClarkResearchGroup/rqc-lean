import Designs.Weak.Relative.HigherMoments.EveryCircuit.OneSite
import Designs.Weak.Relative.HigherMoments.EveryCircuit.TransportBlocks
import Designs.Weak.Relative.HigherMoments.Merging.BlockGap
import Designs.Weak.Relative.HigherMoments.Merging.Potential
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

**Proof.** `JoinedBlocks.transport_le`, which is `Rqc.transport_of_bounds` for the exponents `σ = ± 1/1024`. Its
hypotheses `hpos` and `hneg` are `exists_site_shiftRpow_le` for the block `M ∪ D` and its part `M`; `htarget` is
`exists_forget_le` for the part `T` of `M ∪ D`; `hsplit` is `exists_forget_le` for the part `T` of `M` if
`T = M \ x`. If `T` is the gate, it is `exists_forget_le` for the part `{x}` of `M`, followed by
`exists_site_shiftRpow_le` for the averaged pair `{x, y}` and its part `{x}`. So both signs are treated alike. The gap
is `pairGapAt_mergeP`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsCLM shiftRpow)

/-- The averages over blocks and the Casimir operators have the properties that the transport uses. -/
theorem isBlockSystem_blockAvg {n : ℕ} (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    IsBlockSystem (n := n) (blockAvg q t α) (regionV q t α) where
  proj := isStarProjection_regionCE
  comm h := by
    have h1 := congrArg hsCLM (regionCE_comm_of_disjoint (q := q) t 0 α h)
    rwa [Rqc.hsCLM_comp, Rqc.hsCLM_comp] at h1
  absorb := regionCE_mul_regionCE'
  nonneg := regionV_nonneg
  commV h := commute_regionV (Or.inr (Or.inl h))
  commAv h := commute_regionV_regionCE (h.imp_right Or.inr)

/-- The gap of one gate between two averaged blocks. On operators that are fixed by the averages over `M`, `D` and `R`
and vanish under that over `M ∪ D`, the average over the gate lowers the squared norm by the factor `1 - mergeP`. -/
theorem norm_sq_blockAvg_gate_le {q : ℕ} (hq : 2 ≤ q) {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    {M D R : Finset (Fin n)} {x y : Fin n} (hMD : Disjoint M D) (hMR : Disjoint M R) (hDR : Disjoint D R) (hx : x ∈ M)
    (hy : y ∈ D) :
    ‖blockAvg q t α M * blockAvg q t α D * blockAvg q t α R * blockAvg q t α {x, y} *
        (1 - blockAvg q t α (M ∪ D) * blockAvg q t α R)‖ ^ 2 ≤ 1 - mergeP M.card D.card := by
  have hxy : x ≠ y := fun h => Finset.disjoint_left.1 hMD hx (h ▸ hy)
  have hc : 0 ≤ 1 - mergeP M.card D.card := sub_nonneg.2 (mergeP_mem _ _).2
  refine (isBlockSystem_blockAvg q t α).norm_sq_gate_le hMD hMR hDR hx hy hc fun w h1 h2 h3 => ?_
  obtain ⟨Y, rfl⟩ := (Rqc.vecE (ι := PReg n q t 0 × α)).surjective w
  rw [Rqc.hsCLM_vecE] at h1 h2 h3 ⊢
  have h4 := pairGapAt_mergeP (t := t) α hq hMD (e := ⟨(x, y), hxy⟩) hx hy Y (Rqc.vecE.injective h1)
    (Rqc.vecE.injective h2) (Rqc.vecE.injective (h3.trans (map_zero _).symm))
  rwa [gateCE_eq_regionCE_pair, ← norm_vecE_sq, ← norm_vecE_sq] at h4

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
  obtain ⟨C₁, hC₁, hsite⟩ := exists_site_shiftRpow_le hq hL hb
  obtain ⟨C₂, hC₂, hforget⟩ := exists_forget_le hq hL hb
  have hK4 : 1 ≤ (C₁ * C₂) ^ 4 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC₁ hC₂)
  refine ⟨40960 * (C₁ * C₂) ^ 4, 1 / 1024, by linarith only [hK4], by norm_num, by norm_num, ?_⟩
  intro n t α _ _ M D R T x y hMD hMR hDR hx hy hT s hs
  exact JoinedBlocks.transport_le ⟨hMD, hMR, hDR, hx, hy, hT⟩ (isBlockSystem_blockAvg q t α) (one_pos.trans_le hL) hC₁
    hC₂ (mergeP_mem _ _).1 (mergeP_mem _ _).2 (norm_sq_blockAvg_gate_le hq α hMD hMR hDR hx hy) (hsite α) (hforget α)
    hs

end StrongKDesign

end

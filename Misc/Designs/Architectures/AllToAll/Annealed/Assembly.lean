import Misc.Designs.Architectures.AllToAll.AllToAllAnnealedStatement
import Misc.Designs.Architectures.AllToAll.Annealed.IidK2
import Misc.Designs.Architectures.AllToAll.Annealed.MiddleFree
import Misc.Designs.Architectures.AllToAll.Annealed.MixSandwich
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.IidInterval
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Const
import Misc.Designs.StrongKDesign.LadderLemmas

/-!
# Strong `k`-designs from all-to-all random circuits, annealed constants: the headline

Proof of `AllToAllKDesignAnnealed` (`Misc/Designs/Architectures/AllToAll/AllToAllAnnealedStatement.lean`). With `θ = kTheta 136 ε k`,
`η = etaArb n q k θ` and `Δ = pathGap q k`, the circuit of `T` i.i.d. gates is cut into `k − 1` blocks of
`TL = annT2 n q η` gates (strong 2-designs with error `η`, `k2_iidLaw`) and `k − 2` blocks of `TM = Nann n q k Δ θ`
gates (the middle theorem `middleAnn_explicit`, whose `(1,1)` prefix condition is the second half of `k2_iidLaw`),
and `sErrLe_iidLaw_of_blocks` with the sandwich step `iidLevel` combines them. At `κ = 136` the 2-design target
`kEpsTwo 136 ε k` is at least `η` (`kEpsL_136_arb`).

## Main results

* **`allToAllKDesignAnnealed`**: `AllToAllKDesignAnnealed`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Strong `k`-designs from all-to-all random circuits, annealed constants** (`AllToAllKDesignAnnealed`,
`Misc/Designs/Architectures/AllToAll/AllToAllAnnealedStatement.lean`). -/
theorem allToAllKDesignAnnealed : AllToAllKDesignAnnealed := by
  intro n q k T ε hn hq hk hε0 hε1 hT
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  have hk1 : 1 ≤ k := by omega
  have hθ0 : 0 < kTheta 136 ε k := kTheta_pos (by norm_num) hε0 k
  have hθ2 : kTheta 136 ε k ≤ 1 / 2 := kTheta_136_le_half hk hε0 hε1
  have hη0 : 0 < etaArb n q k (kTheta 136 ε k) := etaArb_pos hq hk1 hn hθ0
  have hη1 : etaArb n q k (kTheta 136 ε k) ≤ 1 := etaArb_le_one hq hk1 hn hθ0 hθ2
  have hηε : etaArb n q k (kTheta 136 ε k) ≤ kEpsTwo 136 ε k :=
    calc etaArb n q k (kTheta 136 ε k) = kEpsL 136 ε k (etaArb n q k) := (kEpsL_136_arb hq hn hk hε0 hε1).symm
      _ ≤ kEpsTwo 136 ε k := min_le_left _ _
  have hW := (k2_iidLaw hq hn hη0 hη1 (le_refl (annT2 n q (etaArb n q k (kTheta 136 ε k))))).2
  refine sErrLe_iidLaw_of_blocks (iidLevel n q) hn hk (κ := 136) le_rfl hε0 hε1
    (TL := annT2 n q (etaArb n q k (kTheta 136 ε k))) (TM := Nann n q k (pathGap q k) (kTheta 136 ε k)) ?_ ?_ ?_
  · intro m hm
    exact sErrLe_mono (k2_iidLaw hq hn hη0 hη1 hm).1 hηε
  · intro m hm
    have h := middleAnn_explicit hgap (pathGapGe_pathGap q k) hq hk1 hn hθ0 hθ2 hW
      (b := m - annT2 n q (etaArb n q k (kTheta 136 ε k))) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at h
  · exact hT

end StrongKDesign

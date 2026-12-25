import Misc.Designs.Architectures.AllToAll.Witness.Assembly
import Misc.Designs.Architectures.RandomEdges.RandomEdgeExp.AnyGraph
import Misc.Designs.Architectures.Star.Compare
import Misc.Designs.StrongKDesign.RandomEdge.Witness.DomSectors
import Misc.Designs.StrongKDesign.RandomEdge.Witness.QSectorW
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.RandomEdge.Exp.IidK2W
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Const
import Misc.Designs.StrongKDesign.RandomEdge.Exp.SandwichW
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.RandomEdge.Exp.IntervalW

/-!
# Strong `k`-designs from random gates on a star, single logarithm in `n`: the headline

Proof of `StarKDesignWitness` (`Misc/Designs/Architectures/Star/StarStatement.lean`).

The middle theorem for a dominated gate law. If the entropy produced by a uniformly random pair is at most `C`
times the entropy produced by a gate drawn from `w` (`GDomLe n q k w C`,
`Misc/Designs/StrongKDesign/RandomEdge/Witness/Dom.lean`), every static inequality of the all-to-all single-log proof
holds for `w` with its rate multiplied by `C`: the ordinary sectors
(`secLeW_ordinary_dom`), the `Q` sectors (`qsecLeW_witDom`) and the level steps of the pair-removal levels
(`lvlStepW_dom`). The level assembly `aFwdLe_iidLawW_of_levels` combines them into the forward middle bound after
`⌈(1 + C witA) Λ⌉₊ + ⌊k/2⌋ lvlN (C annA0) k θ` gates.

The star. A gate on a leaf pair is compared with the two-edge path through the centre, which gives
`GDomLe n q k (reW (starGraph c)) (starC q k Δ)` (`gDomLe_star`, `Star/Compare.lean`); the cut constant of the
star is `1/(n − 1)²` (`starGraph_cut`), so the `k = 2` blocks come from `k2_iidLawW`. `sErrLe_iidLawW_of_blocks`
combines `k − 1` blocks of `starT2` gates with `k − 2` middle blocks of `Nstar` gates.

## Main results

* **`middleWitDom`**: the middle theorem for a gate law `w` with `GDomLe n q k w C`.
* **`starKDesignWitness`**: `StarKDesignWitness`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-- **The single-log middle theorem for a dominated gate law.** If `0 < Δ ≤ pathGap`, the system is large
(`witLarge n q k θ`), `GDomLe n q k w C` with `0 ≤ C`, the first `a` gates drawn from `w` have `(1,1)` error at
most `etaWit θ`, and `b ≥ ⌈(1 + C witA) Λ⌉₊ + ⌊k/2⌋ lvlN (C annA0) k θ`, then `a + b` gates drawn from `w` have
forward error at most `θ` in every sector `p + p' ≤ k`. -/
theorem middleWitDom (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n)
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hlarge : witLarge n q k θ) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {C : ℝ} (hC : 0 ≤ C) (hdom : GDomLe n q k w C) {a b : ℕ}
    (hW : ParErrLe (iidLawW n q w a) 1 1 (etaWit n q k θ))
    (hb : ⌈(1 + C * witA n q k Δ θ) * arbLam n q k θ⌉₊ + midJ k * lvlN (C * annA0 n q k Δ θ) k θ ≤ b) :
    AFwdLe (iidLawW n q w (a + b)) k θ := by
  have hW' : ParErrLe (iidLawW n q w a) 1 1 (etaArb n q k θ) := parErrLe_mono hW etaWit_le_etaArb
  refine aFwdLe_iidLawW_of_levels hw0 hw1
    (mul_nonneg hC (annA0_nonneg hq hk hn2 hθ hθ2 hΔ)) hθ hθ2
    (T₀ := a) (N₀ := ⌈(1 + C * witA n q k Δ θ) * arbLam n q k θ⌉₊) ?_ ?_ ?_ hb
  · intro p p' hs0 hpk s hs
    exact secLeW_ordinary_dom hq hk hn2 hθ hθ2 hΔ hgap hw0 hw1 hC hdom hs0 hpk a hs
  · intro r r' hrk s hs
    exact qsecLeW_witDom hq hk hn2 hθ hθ2 hΔ hgap hlarge.2 hw0 hw1 hC hdom hrk hW hs
  · intro r r' hrk s _
    exact lvlStepW_dom hq hk hn2 hθ hθ2 hΔ hgap hlarge.1 hw0 hw1 hdom hrk hW' s

/-- **Strong `k`-designs from random gates on a star, single logarithm in `n`** (`StarKDesignWitness`,
`Misc/Designs/Architectures/Star/StarStatement.lean`), given the large-system hypothesis `witLarge`. -/
theorem starKDesignWitness : StarKDesignWitness := by
  intro n q k T ε c hn hq hk hε0 hε1 hlarge hT
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  have hk1 : 1 ≤ k := by omega
  have hΔ := hgap
  have hgapGe := pathGapGe_pathGap q k
  have hθ0 : 0 < kTheta 136 ε k := kTheta_pos (by norm_num) hε0 k
  have hθ2 : kTheta 136 ε k ≤ 1 / 2 := kTheta_136_le_half hk hε0 hε1
  have hconn := starGraph_connected c
  have hw0 := reW_nonneg (starGraph c)
  have hw1 := sum_reW (reE_pos hn hconn)
  have hη0 : 0 < etaWit n q k (kTheta 136 ε k) := etaWit_pos hq hk1 hn hθ0
  have hη1 : etaWit n q k (kTheta 136 ε k) ≤ 1 := etaWit_le_one hq hk1 hn hθ0 hθ2
  have hηε : etaWit n q k (kTheta 136 ε k) ≤ kEpsTwo 136 ε k :=
    calc etaWit n q k (kTheta 136 ε k) ≤ etaArb n q k (kTheta 136 ε k) := etaWit_le_etaArb
      _ = kEpsL 136 ε k (etaArb n q k) := (kEpsL_136_arb hq hn hk hε0 hε1).symm
      _ ≤ kEpsTwo 136 ε k := min_le_left _ _
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hc : (0 : ℝ) < 1 / ((n : ℝ) - 1) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  have hs : ∀ m, starT2 n q (etaWit n q k (kTheta 136 ε k)) ≤ m →
      SErrLe (iidLawW n q (reW (starGraph c)) m) 2 (etaWit n q k (kTheta 136 ε k)) ∧
        ParErrLe (iidLawW n q (reW (starGraph c)) m) 1 1 (etaWit n q k (kTheta 136 ε k)) :=
    fun m hm => k2_iidLawW hq hn hw0 hw1 hc (starGraph_cut hn c) hη0 hη1 hm
  have hC : 0 ≤ starC q k (pathGap q k) := by
    unfold starC
    have := arbK4_ge_four (q := q) (k := k) (by omega) hΔ
    linarith
  have hdom := gDomLe_star (by omega) hΔ hgapGe hn c
  refine sErrLe_iidLawW_of_blocks (iidLevelW hw0 hw1) hk (κ := 136) le_rfl hε0 hε1
    (TL := starT2 n q (etaWit n q k (kTheta 136 ε k))) (TM := Nstar n q k (pathGap q k) (kTheta 136 ε k))
    ?_ ?_ hT
  · intro m hm
    exact sErrLe_mono (hs m hm).1 hηε
  · intro m hm
    have h := middleWitDom hΔ hgapGe hq hk1 hn hθ0 hθ2 hlarge hw0 hw1 hC hdom (hs _ le_rfl).2
      (b := m - starT2 n q (etaWit n q k (kTheta 136 ε k))) (by unfold Nstar starNord at hm; omega)
    rwa [Nat.add_sub_cancel' (by omega)] at h

end StrongKDesign

end

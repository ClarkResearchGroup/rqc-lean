import Misc.Designs.Architectures.AllToAll.AllToAllWitnessStatement
import Misc.Designs.Architectures.AllToAll.Annealed.Assembly
import Misc.Designs.StrongKDesign.Witness.QSector
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Const
import Misc.Designs.StrongKDesign.LadderLemmas

/-!
# Strong `k`-designs from all-to-all random circuits, single logarithm in `n`: the headline

Proof of `AllToAllKDesignWitness` (`Misc/Designs/Architectures/AllToAll/AllToAllWitnessStatement.lean`).

The middle theorem. On a large system (`witLarge n q k θ`), if the first `a` i.i.d. gates form a `(1,1)` test
design with error `etaWit θ` and `b ≥ Nwit = witNord + ⌊k/2⌋ annNq` further gates follow, the circuit of `a + b`
gates has forward error at most `θ` in every sector `p + p' ≤ k`. The ordinary sectors (`secLeI_ordinary_pf`) and
the `Q` sectors (`qsecLeI_wit`, `Misc/Designs/StrongKDesign/Witness/QSector.lean`) are within `midTmin` after `witNord`
gates; the pair-removal levels are those of the annealed route (`entropyLeI_mixed_ann_of` with `N₀ = witNord`, the
coherence bound `cohLeRI_arb` and the region bound `regionStat_ann`, which need the prefix error `etaArb θ ≥ etaWit θ`),
and `aFwdLe_iidLaw_of_entropyLeI` reduces the forward error to the entropy bounds of the sectors.

The headline. With `θ = kTheta 136 ε k`, `η = etaWit n q k θ` and `Δ = pathGap q k`, the circuit of `T` i.i.d.
gates is cut into `k − 1` blocks of `TL = annT2 n q η` gates (strong 2-designs with error `η`, `k2_iidLaw`) and
`k − 2` blocks of `TM = Nwit n q k Δ θ` gates (the middle theorem, whose `(1,1)` prefix condition is the second
half of `k2_iidLaw`), and `sErrLe_iidLaw_of_blocks` with the sandwich step `iidLevel` combines them. At `κ = 136`
the 2-design target `kEpsTwo 136 ε k` is at least `etaArb θ ≥ η` (`kEpsL_136_arb`, `etaWit_le_etaArb`).

## Main results

* **`middleWit_explicit`**: `AFwdLe (iidLaw n q (a + b)) k θ` for `Nwit n q k Δ θ ≤ b`, given `witLarge n q k θ`,
  `ParErrLe (iidLaw n q a) 1 1 (etaWit n q k θ)` and `PathGapGe q k Δ`, `0 < Δ`.
* **`allToAllKDesignWitness`**: `AllToAllKDesignWitness`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-- **The middle theorem for i.i.d. random gates with the single-log count.** If `0 < Δ ≤ pathGap` (as
`PathGapGe q k Δ`), the system is large (`witLarge n q k θ`), the first `a` gates have `(1,1)` test error at most
`etaWit θ`, and `b ≥ Nwit n q k Δ θ`, then the law of `a + b` i.i.d. uniformly random gates has forward error at
most `θ` in every sector `p + p' ≤ k`. -/
theorem middleWit_explicit (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n)
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hlarge : witLarge n q k θ) {a b : ℕ}
    (hW : ParErrLe (iidLaw n q a) 1 1 (etaWit n q k θ)) (hb : Nwit n q k Δ θ ≤ b) :
    AFwdLe (iidLaw n q (a + b)) k θ := by
  have heng : AnnEngine n q k θ := annEngine hq hk hn2 hθ hθ2
  have hn : 2 * arbEll n q k θ ≤ n := hlarge.1
  have hW' : ParErrLe (iidLaw n q a) 1 1 (etaArb n q k θ) := parErrLe_mono hW etaWit_le_etaArb
  have hord : ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, witNord n q k Δ θ ≤ s →
      SecLeI n q p p' (a + s) (midTmin k θ) :=
    fun _ _ hs0 hpk _ hs => secLeI_ordinary_pf hq hk hn2 hθ hθ2 hΔ hgap hs0 hpk a hs
  refine middleAnn_of_parts_of (Δ := Δ) (N₀ := witNord n q k Δ θ) hθ
    (fun hsm => absurd hn (not_le.mpr hsm)) (fun _ => hord) ?_
    (fun _ h => aFwdLe_iidLaw_of_entropyLeI hn2 hθ.le h) hb
  intro _ p p' hp hp' hpk s hs
  exact entropyLeI_mixed_ann_of hq hk hn2 hθ hθ2 hΔ hn heng hord
    (fun _ _ hrk _ hs' => qsecLeI_wit hq hk hn2 hθ hθ2 hΔ hgap hlarge.2 hrk hW hs')
    (fun _ _ hrk s' _ hB => cohLeRI_arb hq hk hn2 hθ hθ2 hB hW' s' hrk)
    (fun _ _ hpk' α _ _ _ hρ htr => regionStat_ann hq hk hn2 hθ hθ2 hΔ hgap hn hpk' α hρ htr)
    hp hp' hpk hs

/-- **Strong `k`-designs from all-to-all random circuits, single logarithm in `n`** (`AllToAllKDesignWitness`,
`Misc/Designs/Architectures/AllToAll/AllToAllWitnessStatement.lean`), given the large-system hypothesis
`witLarge`. -/
theorem allToAllKDesignWitness : AllToAllKDesignWitness := by
  intro n q k T ε hn hq hk hε0 hε1 hlarge hT
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  have hk1 : 1 ≤ k := by omega
  have hθ0 : 0 < kTheta 136 ε k := kTheta_pos (by norm_num) hε0 k
  have hθ2 : kTheta 136 ε k ≤ 1 / 2 := kTheta_136_le_half hk hε0 hε1
  have hη0 : 0 < etaWit n q k (kTheta 136 ε k) := etaWit_pos hq hk1 hn hθ0
  have hη1 : etaWit n q k (kTheta 136 ε k) ≤ 1 := etaWit_le_one hq hk1 hn hθ0 hθ2
  have hηε : etaWit n q k (kTheta 136 ε k) ≤ kEpsTwo 136 ε k :=
    calc etaWit n q k (kTheta 136 ε k) ≤ etaArb n q k (kTheta 136 ε k) := etaWit_le_etaArb
      _ = kEpsL 136 ε k (etaArb n q k) := (kEpsL_136_arb hq hn hk hε0 hε1).symm
      _ ≤ kEpsTwo 136 ε k := min_le_left _ _
  have hW := (k2_iidLaw hq hn hη0 hη1 (le_refl (annT2 n q (etaWit n q k (kTheta 136 ε k))))).2
  refine sErrLe_iidLaw_of_blocks (iidLevel n q) hn hk (κ := 136) le_rfl hε0 hε1
    (TL := annT2 n q (etaWit n q k (kTheta 136 ε k))) (TM := Nwit n q k (pathGap q k) (kTheta 136 ε k)) ?_ ?_ ?_
  · intro m hm
    exact sErrLe_mono (k2_iidLaw hq hn hη0 hη1 hm).1 hηε
  · intro m hm
    have h := middleWit_explicit hgap (pathGapGe_pathGap q k) hq hk1 hn hθ0 hθ2 hlarge hW
      (b := m - annT2 n q (etaWit n q k (kTheta 136 ε k))) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at h
  · exact hT

end StrongKDesign

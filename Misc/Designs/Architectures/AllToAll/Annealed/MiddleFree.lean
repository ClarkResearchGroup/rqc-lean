import Misc.Designs.Architectures.AllToAll.Annealed.Sectors
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Ordinary
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.QSector
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Weight

/-!
# The middle theorem for i.i.d. random gates, given a path gap

Assembles the sector bounds of the annealed route into the middle theorem: if the first `a` i.i.d. gates already
form a `(1,1)` test design with error `etaArb θ` and `b ≥ Nann` further gates follow, the circuit of `a + b` gates
has forward error at most `θ` in every sector `p + p' ≤ k`.

The pieces: `secLeI_small` and `secLeI_ordinary` (`Misc/Designs/StrongKDesign/RandomEdge/Annealed/Ordinary.lean`),
`qsecLeI_ann` (`Misc/Designs/StrongKDesign/RandomEdge/Annealed/QSector.lean`) with the gluing
`Drel_latIndepCE_le_sum_blocksV` and the pair weights `pairWeightLeI_arb`, the coherence bound
`cohLeRI_arb` and the reduction `aFwdLe_iidLaw_of_entropyLeI`
(`Misc/Designs/StrongKDesign/RandomEdge/Annealed/Weight.lean`), the engine `annEngine` and
the order average `vAvg` (`Misc/Designs/StrongKDesign/RandomEdge/Annealed/Engine.lean`), and the induction
`entropyLeI_mixed_ann`, `middleAnn_of_parts`
(`Annealed/Sectors.lean`).

## Main results

* **`middleAnn_explicit`**: `AFwdLe (iidLaw n q (a + b)) k θ` for `Nann n q k Δ θ ≤ b`, given
  `ParErrLe (iidLaw n q a) 1 1 (etaArb n q k θ)` and `PathGapGe q k Δ`, `0 < Δ`.
-/

open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-- **The middle theorem for i.i.d. random gates.** If `0 < Δ ≤ pathGap` (as `PathGapGe q k Δ`), the first `a` gates
have `(1,1)` test error at most `etaArb θ`, and `b ≥ Nann n q k Δ θ`, then the law of `a + b` i.i.d. uniformly
random gates has forward error at most `θ` in every sector `p + p' ≤ k`. -/
theorem middleAnn_explicit (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n)
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {a b : ℕ} (hW : ParErrLe (iidLaw n q a) 1 1 (etaArb n q k θ))
    (hb : Nann n q k Δ θ ≤ b) : AFwdLe (iidLaw n q (a + b)) k θ := by
  have heng : AnnEngine n q k θ := annEngine hq hk hn2 hθ hθ2
  have hη0 : 0 ≤ etaArb n q k θ := (etaArb_pos hq hk hn2 hθ).le
  have hord : 2 * arbEll n q k θ ≤ n → ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, annNord n q k Δ θ ≤ s →
      SecLeI n q p p' (a + s) (midTmin k θ) :=
    fun hn _ _ hs0 hpk _ hs => secLeI_ordinary hq hk hn2 hθ hθ2 hΔ hgap hn hs0 hpk a hs
  refine middleAnn_of_parts hq hk hn2 hθ hθ2 hΔ
    (fun hn _ _ hpk _ hs => secLeI_small hq hk hn2 hθ hθ2 hΔ hgap hn hpk a hs) hord ?_
    (fun _ h => aFwdLe_iidLaw_of_entropyLeI hn2 hθ.le h) hb
  intro hn p p' hp hp' hpk s hs
  exact entropyLeI_mixed_ann hq hk hn2 hθ hθ2 hΔ hn heng (hord hn)
    (fun r r' hrk _ hs' => qsecLeI_ann hq hk hn2 hθ hθ2 hΔ hgap hn hrk heng (vAvg hn2)
      (fun v _ _ _ _ hρ htr =>
        Drel_latIndepCE_le_sum_blocksV v hq hk hn2 hθ hθ2 hn (by omega : r + 1 + (r' + 1) ≤ k) hρ htr)
      (fun s' _ hB => pairWeightLeI_arb hq hk hn2 hθ hθ2 (by omega) hη0 hW s' hB) hs')
    (fun _ _ hrk s' _ hB => cohLeRI_arb hq hk hn2 hθ hθ2 hB hW s' hrk)
    (fun _ _ hpk' α _ _ _ hρ htr => regionStat_ann hq hk hn2 hθ hθ2 hΔ hgap hn hpk' α hρ htr)
    hp hp' hpk hs

end StrongKDesign

import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.PotentialStep
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Data

/-!
# Loads of the exits, stops and sources for a weighted family of blocks

The statements of `LogLog/Scales/{StepLoads, PotentialStep}.lean` for the starts at the blocks of a weighted family of
load `famLoad d`, with the constants of `Constants.lean`.

## Main results

* `WBlocks.weight_in_le`, `WBlocks.total_le`, `WBlocks.inactive_weight_le`: total weight of the blocks inside a set, of
  all blocks, and of the blocks that are not active.
* `exitLoad_le`, `exitTotal_le`: exits.
* `stopClassLoad_le`, `stopTotal_le`: stops.
* `srcTotal_le`: the entropy source.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

/-! ## Weights -/

section Weights

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : ℕ} {ℓ : ℝ}

/-- The blocks inside a set of `s` sites have total weight at most `ℓ s²`. -/
theorem WBlocks.weight_in_le (W : WBlocks G a ℓ) (S : Finset (Fin n)) :
    ∑ i ∈ univ.filter (fun i => W.A i ⊆ S), W.w i ≤ ℓ * (S.card : ℝ) ^ 2 := by
  sorry

/-- All blocks together have weight at most `ℓ E`. -/
theorem WBlocks.total_le (W : WBlocks G a ℓ) : ∑ i, W.w i ≤ ℓ * G.edgeFinset.card := by
  sorry

open Classical in
/-- The blocks that are not active have weight at most `ℓ (1 + a²) κ` times the number of classes. -/
theorem WBlocks.inactive_weight_le [Nonempty (Fin n)] (W : WBlocks G a ℓ) (hℓ : 0 ≤ ℓ) {κ K : ℕ} (hκ : 1 ≤ κ)
    (haK : a < K) :
    ∑ i ∈ univ.filter (fun i => ¬ Act G κ K (W.A i)), W.w i ≤ ℓ * (1 + (a : ℝ) ^ 2) * (κ * (classes G κ).card) := by
  sorry

end Weights

/-! ## Loads -/

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {β b₁ : ℝ} {Y : DecayData d G}
  {c K J TB : ℕ} {eps : ℕ → ℝ} {epsK : ℝ} {b : ℕ → Fin n → ℝ}

/-- **Exits, weighted with `Rw`**, summed over all starts. -/
theorem exitLoad_le (hd : d.Valid) (hr : Room d β b₁)
    (hW : WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b) (hg : Geo d G c K) {κ : ℕ}
    (hκ : c ≤ κ) (hκE : κ ≤ G.edgeFinset.card) (W : WBlocks G d.a (famLoad d)) (m : ℕ) :
    WLS d W κ K (gapMu d β) (fun s => Rw J eps epsK b s.1 * (xc G κ s.1 / G.edgeFinset.card)) m ≤
      exitLoadC d β b₁ * (κ * (classes G κ).card) := by
  sorry

/-- **The exits in (E1)**, summed over all starts, for all times `t ≥ TB`. -/
theorem exitTotal_le (hd : d.Valid) (hr : Room d β b₁)
    (hW : WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b) (hg : Geo d G c K) {κ : ℕ}
    (hκ : c ≤ κ) (hκE : κ ≤ G.edgeFinset.card) (W : WBlocks G d.a (famLoad d)) {t : ℕ} (ht : TB ≤ t) (m : ℕ) :
    WLS d W κ K (gapMu d β) (exitS Y κ t) m ≤ exitC d β b₁ * exitLoadC d β b₁ * (κ * phi0 G c κ) := by
  sorry

/-- **Stops that fill a class of at most `K` sites**, summed over all starts. -/
theorem stopClassLoad_le (hd : d.Valid) (hr : Room d β b₁)
    (hW : WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b) (hg : Geo d G c K) {κ : ℕ}
    (hκ : c ≤ κ) (W : WBlocks G d.a (famLoad d)) (m : ℕ) :
    WLS d W κ K (gapMu d β) (stopClass d G κ K b₁) m ≤ stopClassC d β b₁ * (classes G κ).card := by
  sorry

/-- **The stops in (E1)**, summed over all starts. -/
theorem stopTotal_le (hd : d.Valid) (hr : Room d β b₁)
    (hW : WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b) (hg : Geo d G c K)
    (hEK : (G.edgeFinset.card : ℝ) * (b₁ / β) ^ K ≤ 1) {κ : ℕ} (hκ : c ≤ κ) (W : WBlocks G d.a (famLoad d)) (t m : ℕ) :
    WLS d W κ K (gapMu d β) (stopS Y κ K t) m ≤
      geomC d b₁ * (stopClassC d β b₁ + stopSizeC d β) * (κ * phi G c κ K (b₁ / β)) := by
  sorry

/-- **The entropy source**, summed over all starts. -/
theorem srcTotal_le (hd : d.Valid) (hr : Room d β b₁) (hg : Geo d G c K) {κ : ℕ} (hκ : c ≤ κ)
    (hκE : κ ≤ G.edgeFinset.card) (W : WBlocks G d.a (famLoad d)) (t m : ℕ) :
    WLS d W κ K (gapMu d β) (srcS Y t) m ≤ wSrcC d * ∑ z ∈ G.edgeFinset, Y.jj t z := by
  sorry

end StrongKDesign.ScaleChain

end

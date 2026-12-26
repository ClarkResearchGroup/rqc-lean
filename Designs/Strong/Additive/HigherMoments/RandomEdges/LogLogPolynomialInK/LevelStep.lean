import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.ChangeOfScale
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.LevelBlocks
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Loads

/-!
# One gate, and one change of the cut level, for the potential with blocks of trees

The potential of level `l` is `y + stepTau · WDD`, where `WDD` runs over the family `levFam Y.B Wl l`: the blocks of all
edges and the blocks cut out of trees at the levels up to `l`.

## Main results

* `level_arith`: the inequality for real numbers behind one gate.
* `level_step`: one gate multiplies the potential by `1 - stepRate κ/E`, up to an error proportional to the number of
  classes. The rate is of order `1/(k log 2k)`.
* `level_change`: passing from level `l` at cut level `κ` to level `l + 1` at `2 κ` costs a factor two and `changeC`
  times the number of classes.
* `level_crude`: `WDD ≤ crudeC n²`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

/-- **The inequality for real numbers behind one gate.** `L`, `L'` are the operator sums before and after the gate, `Z₁`
and `Z₂` the Bell defects of the blocks of the edges and of the trees, `X` the gate entropies, `I` the edge entropies.
-/
theorem level_arith {S m₀ a' h mu Ce Ca C₃ : ℝ} (hS : 1 ≤ S) (hm₀ : 1 ≤ m₀) (ha' : 1 ≤ a') (hh : 0 ≤ h)
    (hSh : S * m₀ * h ≤ 1 / 4) (hSh1 : S * h ≤ 1 / 4) (hmu : 0 < mu) (hmu1 : mu ≤ 1) (hCe : 0 ≤ Ce) (hCa : 0 ≤ Ca)
    (hC₃ : 0 ≤ C₃) {tau c₃ C₆ : ℝ} (htau : tau = 1 / (2 * S * m₀ * a')) (hc₃ : c₃ = min (mu / 2) (1 / (32 * a')))
    (hC₆ : C₆ = tau * (Ce + S * Ca) / c₃ + C₃ + 1) {E κ L L' Z Z₁ Z₂ Q X I y y' φ : ℝ} (hE : 0 < E) (hκ : 0 ≤ κ)
    (hκE : κ ≤ E) (hL : 0 ≤ L) (hZ₁ : 0 ≤ Z₁) (hZ₂ : 0 ≤ Z₂) (hZ : Z₁ + Z₂ ≤ Z) (hX : 0 ≤ X) (hφ : 0 ≤ φ)
    (hLQ : L = Z + (1 + mu * κ / E) * Q) (hL' : L' ≤ Q + Ce * (κ * φ) + S * I)
    (hI : I ≤ m₀ * a' * X + h * Z₁ + Ca * (κ * φ)) (hy' : y' ≤ y - X / E)
    (hy : κ * y ≤ 16 * a' * X + 2 * h * Z₂ + C₃ * (κ * φ)) :
    y' + tau * (L' / E) ≤ (1 - c₃ * κ / E) * (y + tau * (L / E)) + c₃ * C₆ * (κ / E) * φ := by
  sorry

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {β b₁ : ℝ} {M c K J TB : ℕ}
  {Y : TreeData d M G} {eps : ℕ → ℝ} {epsK : ℝ} {b : ℕ → Fin n → ℝ}

/-- **One gate decreases the potential.** -/
theorem level_step (hd : TreeValid d M) (hr : Room d β b₁)
    (hW : WeightHyp Y.toDecayData c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b) (hg : Geo d G c K)
    (hEK : (G.edgeFinset.card : ℝ) * (b₁ / β) ^ K ≤ 1) {κ : ℕ} (hκ : c ≤ κ) (hκE : κ ≤ G.edgeFinset.card)
    (Wl : ℕ → WBlocks G d.a 8) (l : ℕ) (hWl : IsLevelFamily c κ K M (Wl l)) {t : ℕ} (ht : TB ≤ t) (m : ℕ) :
    Y.y (t + 1) + stepTau d * WDD Y.toDecayData (levFam Y.B Wl l) κ K (gapMu d β) (t + 1) m ≤
      (1 - stepRate d β * κ / G.edgeFinset.card) *
          (Y.y t + stepTau d * WDD Y.toDecayData (levFam Y.B Wl l) κ K (gapMu d β) t (m + 1)) +
        stepRate d β * stepC6 d β b₁ * (κ / G.edgeFinset.card) * phi G c κ K (b₁ / β) := by
  sorry

/-- **Change of the cut level** from `κ` to `2 κ`, together with the change of the family. -/
theorem level_change (hd : TreeValid d M) (hr : Room d β b₁)
    (hW : WeightHyp Y.toDecayData c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b) (hg : Geo d G c K)
    {κ : ℕ} (hκ : c ≤ κ) (hκE : 2 * κ ≤ G.edgeFinset.card) (Wl : ℕ → WBlocks G d.a 8) (l : ℕ) {t : ℕ} (ht : TB ≤ t)
    (m : ℕ) :
    WDD Y.toDecayData (levFam Y.B Wl l) κ K (gapMu d β) t m ≤
      2 * WDD Y.toDecayData (levFam Y.B Wl (l + 1)) (2 * κ) K (gapMu d β) t m +
        changeC d β b₁ * (classes G (2 * κ)).card := by
  sorry

/-- **A crude bound** of the operator sum. It starts the induction over the levels. -/
theorem level_crude (hd : TreeValid d M) (hr : Room d β b₁)
    (hW : WeightHyp Y.toDecayData c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b) (hg : Geo d G c K)
    {κ : ℕ} (hκ : c ≤ κ) (W : WBlocks G d.a (famLoad d)) (t m : ℕ) :
    WDD Y.toDecayData W κ K (gapMu d β) t m ≤ crudeC d β b₁ * (n : ℝ) ^ 2 := by
  sorry

end StrongKDesign.ScaleChain

end

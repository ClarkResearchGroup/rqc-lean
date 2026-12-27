import Designs.Model.Sanity
import Designs.Operational.Strong
import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Misc.Designs.Sharpenings.PairsRelative.Proof
import Misc.Designs.Sharpenings.SlowestGraphWeak.EdgeMean
import Misc.Designs.Sharpenings.SlowestGraphWeak.Statement

/-!
# The mean collision probability and the process on signed partitions

For random edges with law `w`, the mean collision probability after `T` gates is at most the value of Haar times the
mean of `(16 λ²)^(N - 1)` for the process on signed partitions from single sites with signs `+`, where `N` is the
number of blocks and `λ = twirlConst q = q² (q² + 1)/2`. The circuit has no one-site gates; a site that no gate
touches costs a factor `λ`, and it is a block of its own.

The Lean text of most proofs is written out (not compiled) in Sections 2 to 4 of the "bridge note",
`Notes/wip/lollipop/weak_lean_bridge.md` (not in git).

## Main results

* `circuit_collision_le`: a fixed schedule, in terms of the entry `(+, +)` of the sign kernel.
* `circuit_collision_le_tilt`: a fixed schedule, in terms of the process.
* `meanCollision_randomEdgeLaw_le`, `meanCollision_reW_le`: random edges.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration StrongKDesign
open WeakRelativeLower (plus)
open ApproxDesign (randomEdgeLaw)

open private tilt tilt_const_mul mean_mul_const den_pos kernel_eq from
  Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks
open private allTwirl_comp_schedMoment tilt_mono_untouched final_le from Misc.Designs.Sharpenings.PairsRelative.Proof

variable {n q : ℕ}

/-! ## One schedule and the sign kernel -/

/-- The diagonal entry of `Qop τ` at `(z, z)` is `1` if all signs are `+` and `0` otherwise. Bridge note, Section 2. -/
theorem Qop_diag (τ : Config n) (z : Reg n q) :
    Qop (q := q) τ (dblEquiv (z, z)) (dblEquiv (z, z)) = if τ = plus n then 1 else 0 := by
  sorry

/-- `|C y x|⁴` as an entry of the two copies. Bridge note, Section 2. -/
theorem twoCopyConj_pure_diag (C : Matrix (Reg n q) (Reg n q) ℂ) (x y : Reg n q) :
    StrongDesign.twoCopyConj C (StrongKDesign.pure ((x, x), ()) : TwoCopyOp n q Unit) ((y, y), ()) ((y, y), ()) =
      ((‖C y x‖ ^ 4 : ℝ) : ℂ) := by
  sorry

/-- The measure-and-prepare map on the state of the basis input `(x, x)`, at the outcome `(y, y)`. Bridge note,
Section 2. -/
theorem ancillaExt_mpMap_diag (v : Config n → Config n → ℝ) (x y : Reg n q) :
    ancillaExt (mpMap v) (StrongKDesign.pure ((x, x), ()) : TwoCopyOp n q Unit) ((y, y), ()) ((y, y), ()) =
      ((v (plus n) (plus n) / ((q : ℝ) ^ (2 * n) * piWeight (q : ℝ) (plus n)) : ℝ) : ℂ) := by
  sorry

/-- **One schedule.** Each untouched site costs a factor `twirlConst q`. Bridge note, Section 2: the diagonal entries of
the completely positive inequality `isCPMap_twirl_sub` with `allTwirl_comp_schedMoment`, summed over the outcomes. -/
theorem circuit_collision_le (hq : 2 ≤ q) (S : List (Edge n)) (x : Reg n q) :
    ∫ g, ∑ y, ‖StrongDesign.circuit S.get g y x‖ ^ 4 ∂StrongDesign.gateMeasure q S.length ≤
      twirlConst q ^ (untouched S).card * schedKernel q (gateList S) (plus n) (plus n) /
        ((q : ℝ) ^ n * piWeight (q : ℝ) (plus n)) := by
  sorry

/-! ## One schedule and the process -/

theorem parity_plus (n : ℕ) : parity (plus n) = 1 := by
  sorry

theorem one_le_twirlConst (hq : 2 ≤ q) : 1 ≤ twirlConst q := by
  sorry

/-- The diagonal entries of the sign kernel, with the factor for the untouched sites, from the process. Bridge note,
Section 3; the block `h2` in the second half of the proof of `relativeDesignPairsSharp`
(`PairsRelative/Proof.lean`) at `σ = τ`. -/
theorem kernel_le_tilt (hn : 2 ≤ n) (hq : 2 ≤ q) (S : List (Edge n)) (τ : Config n) :
    twirlConst q ^ (untouched S).card * schedKernel q (gateList S) τ τ *
        ((sectorWeight q τ)⁻¹ * (2 ^ n * piWeight q τ)) ≤
      tilt q (powParts q (16 * twirlConst q ^ 2 - 1)) S (SLab.init τ) := by
  sorry

/-- **One schedule: the collision probability from the process.** `circuit_collision_le` and `kernel_le_tilt` at
`τ = plus n`; the weight of the sector of `+` is `(q ^ n + 1) / (2 q ^ n)` (`SLab.sectorMass_eq`). Bridge note,
Section 3. -/
theorem circuit_collision_le_tilt (hn : 2 ≤ n) (hq : 2 ≤ q) (S : List (Edge n)) (x : Reg n q) :
    ∫ g, ∑ y, ‖StrongDesign.circuit S.get g y x‖ ^ 4 ∂StrongDesign.gateMeasure q S.length ≤
      tilt q (powParts q (16 * twirlConst q ^ 2 - 1)) S (SLab.init (plus n)) *
        (2 / ((q : ℝ) ^ n + 1) / (SLab.init (plus n)).h q) := by
  sorry

/-! ## Random edges -/

/-- The mean of the process over `T` random edges is `T` steps of `edgeMean`. Copy of `mean_randomEdges_tilt`
(`PairsRelative/Proof.lean`) with `w` for `unifW n`. -/
theorem mean_randomEdges_tilt_eq (Q : ℝ) (G : SLab n → ℝ) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (T : ℕ) (X : SLab n) :
    (randomEdges w h0 h1 T).mean (fun S => tilt Q G S X) = (edgeMean Q w)^[T] G X := by
  sorry

/-- **The mean collision probability of random edges** is at most the value of Haar times the mean of `(16 λ²)^(N - 1)`
for the process from single sites with signs `+`. Bridge note, Section 4: `ApproxDesign.integral_randomEdgeLaw`,
`circuit_collision_le_tilt` for each schedule (`lawAvg_get_ofFn` for the passage to lists), and
`Boundary.mean_concat_edgeBlock` with `mean_randomEdges_tilt_eq`. -/
theorem meanCollision_randomEdgeLaw_le (hn : 2 ≤ n) (hq : 2 ≤ q) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (T : ℕ) (x : Reg n q) :
    meanCollision (randomEdgeLaw q w T) x ≤
      (edgeMean q w)^[T] (powParts q (16 * twirlConst q ^ 2 - 1)) (SLab.init (plus n)) *
        (2 / ((q : ℝ) ^ n + 1) / (SLab.init (plus n)).h q) := by
  sorry

/-- **The form for a connected graph.** From `meanCollision_randomEdgeLaw_le` with `reW_nonneg`,
`StrongKDesign.sum_reW (reE_pos hn hG)`; `(SLab.init (plus n)).h q > 0` by `SLab.init_h` and `den_pos`. -/
theorem meanCollision_reW_le (hn : 2 ≤ n) (hq : 2 ≤ q) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) {T : ℕ} {M : ℝ}
    (h : (edgeMean q (reW G))^[T] (powParts q (16 * twirlConst q ^ 2 - 1)) (SLab.init (plus n)) ≤
      (1 + M) * (SLab.init (plus n)).h q) (x : Reg n q) :
    meanCollision (randomEdgeLaw q (reW G) T) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1)) := by
  sorry

end StrongDesign.SlowestGraphWeak

end

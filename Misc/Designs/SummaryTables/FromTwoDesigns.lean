import Designs.ApproxDesign.Equivalence
import Designs.Graphs.Brickwork
import Designs.Graphs.EdgeWeight
import Designs.Graphs.IntervalBlocks
import Designs.Graphs.MinCuts
import Designs.Graphs.TiledSweeps
import Designs.KCopies.TwoHalves.Lift
import Designs.Model.Compose
import Designs.Operational.Coherent.Basic
import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.Design
import Designs.Strong.Additive.HigherMoments.Sweeps.BrickworkPeriods
import Designs.Strong.Additive.HigherMoments.Sweeps.RepeatedSweep
import Designs.Strong.Additive.SecondMoments.RandomEdges.HittingBound
import Designs.Strong.Relative.FromTwoDesigns.StrongProof
import Designs.TwoCopies.WeightFunction.WindowDesigns
import Designs.Weak.Relative.HigherMoments.Steps.Laws
import Misc.Designs.Sharpenings.GridStrongAdd.Proof
import Misc.Designs.Sharpenings.SlowestGraph.Proof
import Results.LowerBounds.RelativeError

/-!
# Strong `k`-designs in terms of the size for a strong 2-design

`T₂` is a size at which the circuit is a strong 2-design. The theorems give a multiple of `T₂`, or twice `T₂` plus a
smaller term, at which the same architecture is a strong `k`-design.

## Relative error

* `StrongRelPeriodicOfTwoDesign`, **`strongRelPeriodicOfTwoDesign`**: a periodic circuit, counted in periods. If `T₂`
  periods are a strong 2-design with relative error `1/2`, then `m T₂` periods are a strong `k`-design with relative error
  `ε`, for every integer `m ≥ 4.8 (1 + log_q n / n) (k + log_q (1/ε) / (2n))`.
* `StrongRelRandomGatesOfTwoDesign`, **`strongRelRandomGatesOfTwoDesign`**: the same for independent gates on random pairs
  of sites with any distribution, counted in gates.
* `StrongRelRandomEdgesOfTwoDesign`, **`strongRelRandomEdgesOfTwoDesign`**: the special case of uniformly random edges of
  a connected graph.

## Additive error

* `StrongAddRepeatedBlock`, **`strongAddRepeatedBlock`**: one connected block of gates, with at most `d` gates at every
  site, is repeated. `2 T₂ + 10¹⁵ (1 + log q)³ d² (1 + log d)² k log(2k) log(2nk/ε)` blocks form a `k`-design with error
  `ε`, where `T₂` blocks are a strong 2-design with error `ε/(10000 k⁴)`.
* `GridKDesignTwice`, **`gridKDesignTwice`**: brickwork on the `D`-dimensional grid of side `L`. Twice the sharp depth of
  strong 2-designs, up to lower-order terms, is enough for every fixed `k` and `ε`.
* `SlowestGraphKDesign`, **`slowestGraphKDesign`**: `(2 + δ) (2/27) n³ (q² + 1)/(q² - 1)` uniformly random edges form a
  `k`-design on every connected graph with `n` sites, for fixed `k` and `ε` and large `n`.

The `k`-designs with additive error are coherent (`IsCoherentDesign`): the type of every query may be chosen in
superposition. In particular they are strong designs (`IsCoherentDesign.isStrongDesign`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsCoherentDesign IsStrongDesign IsStrongRelativeDesign circuitLaw randomEdgeLaw scheduleLaw)

/-! ## Statements: relative error -/

/-- **Periodic circuits: about `4.8 k` times the size for a strong 2-design.** The period `B₀` is any list of gates on `n ≥ 2`
sites. If `T₂` periods, with independent Haar gates, are a strong 2-design with relative error `1/2`, then `m T₂` periods
are a strong `k`-design with relative error `ε ≤ 1`, for every integer `m ≥ 4.8 (1 + log_q n / n) (k + log_q (1/ε) / (2n))`. -/
def StrongRelPeriodicOfTwoDesign : Prop :=
  ∀ (q n k T₂ m : ℕ) (B₀ : List (Edge n)) (ε : ℝ), 2 ≤ q → 2 ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
    IsStrongRelativeDesign (circuitLaw q (List.replicate T₂ B₀).flatten.get) 2 (1 / 2) →
    4.8 * (1 + Real.logb q n / n) * (k + Real.logb q (1 / ε) / (2 * n)) ≤ m →
    IsStrongRelativeDesign (circuitLaw q (List.replicate (m * T₂) B₀).flatten.get) k ε

/-- **Random gates: about `4.8 k` times the size for a strong 2-design.** Every gate acts on an independent random pair of sites,
drawn with the probabilities `w`. If `T₂` gates are a strong 2-design with relative error `1/2`, then `m T₂` gates are a
strong `k`-design with relative error `ε ≤ 1`, for every integer `m ≥ 4.8 (1 + log_q n / n) (k + log_q (1/ε) / (2n))`. -/
def StrongRelRandomGatesOfTwoDesign : Prop :=
  ∀ (q n k T₂ m : ℕ) (w : Edge n → ℝ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 1 ≤ k → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    0 < ε → ε ≤ 1 → IsStrongRelativeDesign (randomEdgeLaw q w T₂) 2 (1 / 2) →
    4.8 * (1 + Real.logb q n / n) * (k + Real.logb q (1 / ε) / (2 * n)) ≤ m →
    IsStrongRelativeDesign (randomEdgeLaw q w (m * T₂)) k ε

/-- **Random edges of a connected graph: about `4.8 k` times the size for a strong 2-design.** The case of
`StrongRelRandomGatesOfTwoDesign` in which every gate acts on a uniformly random edge of `G`. -/
def StrongRelRandomEdgesOfTwoDesign : Prop :=
  ∀ (q n k T₂ m : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ), 2 ≤ q → 2 ≤ n → 1 ≤ k → G.Connected →
    0 < ε → ε ≤ 1 → IsStrongRelativeDesign (randomEdgeLaw q (reW G) T₂) 2 (1 / 2) →
    4.8 * (1 + Real.logb q n / n) * (k + Real.logb q (1 / ε) / (2 * n)) ≤ m →
    IsStrongRelativeDesign (randomEdgeLaw q (reW G) (m * T₂)) k ε

/-! ## Statements: additive error -/

/-- **One block repeated.** The gates of the block `B₀` connect all sites, and at most `d` of them act on each site; a pair
of sites may have several gates. If `T₂` repetitions form a strong 2-design with error `ε/(10000 k⁴)`, then every number
`R ≥ 2 T₂ + 10¹⁵ (1 + log q)³ d² (1 + log d)² k log(2k) log(2nk/ε)` of repetitions gives a coherent `ε`-approximate
`k`-design. -/
def StrongAddRepeatedBlock : Prop :=
  ∀ (q d k n T₂ R : ℕ) (B₀ : List (Edge n)) (ε : ℝ), 2 ≤ q → 1 ≤ d → 2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    IsWindow B₀ → (∀ v, siteGates v B₀ ≤ d) →
    IsStrongDesign (circuitLaw q (List.replicate T₂ B₀).flatten.get) 2 (ε / (10000 * (k : ℝ) ^ 4)) →
    2 * (T₂ : ℝ) + 10 ^ 15 * (1 + Real.log q) ^ 3 * (d * (1 + Real.log d)) ^ 2 *
      (k * Real.log (2 * k) * Real.log (2 * n * k / ε)) ≤ R →
    IsCoherentDesign (circuitLaw q (List.replicate R B₀).flatten.get) k ε

/-- **Brickwork on a `D`-dimensional grid: twice the depth for a strong 2-design.** Side `L`, any `D ≥ 1`, any periodic
order `σ` of the `2 D` layers. `v` and `w` are the speeds of `GridStrongAddSharp`: by that theorem the sharp depth of
strong 2-designs is `L / min v w`, to leading order in `L`. For all fixed `k ≥ 2`, `ε` and `η > 0`, once `L` is large,
every depth `T ≥ (2 / min v w + η) L` gives a coherent `ε`-approximate `k`-design. How large `L` must be is not explicit,
and the values of `v` and `w` are not computed. -/
def GridKDesignTwice : Prop :=
  ∀ (q D : ℕ) (σ : ℕ → Fin D × Fin 2), 2 ≤ q → 1 ≤ D → IsBrickOrder D σ →
    ∃ v w : ℝ, IsFrontSpeed q D (fun n => brickwork (2 * n + 1) D n σ) v ∧
      IsFrontSpeed q D (fun n => (brickwork (2 * n + 1) D n σ).reverse) w ∧
      wallSpeed q / D ≤ min v w ∧ max v w ≤ 1 / D ∧
      ∀ (k : ℕ) (ε η : ℝ), 2 ≤ k → 0 < ε → ε ≤ 1 → 0 < η → ∃ L₀ : ℕ, ∀ L T : ℕ, L₀ ≤ L →
        (2 / min v w + η) * L ≤ T → IsCoherentDesign (circuitLaw q (brickwork L D T σ).get) k ε

/-- **Random edges of any connected graph: order `n³` gates.** For fixed `q`, `k`, `ε` and `δ > 0`, once `n` is large,
`(2 + δ) (2/27) n³ / wallSpeed q` gates on uniformly random edges give a coherent `ε`-approximate `k`-design on every
connected graph with `n` sites, where `wallSpeed q = (q² - 1)/(q² + 1)`. This is twice the size in `SlowestGraph` for strong
2-designs. How large `n` must be is not explicit. -/
def SlowestGraphKDesign : Prop :=
  ∀ (q k : ℕ) (ε δ : ℝ), 2 ≤ q → 2 ≤ k → 0 < ε → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ T : ℕ,
      (2 + δ) * (2 / 27) * (n : ℝ) ^ 3 / wallSpeed q ≤ T → IsCoherentDesign (randomEdgeLaw q (reW G) T) k ε

variable {n q : ℕ}

/-! ## The law of equal blocks, run one after the other -/

private theorem mean_blocks_fixed (B : List (Edge n)) (m : ℕ) (f : List (Edge n) → ℝ) :
    (RandomSchedule.concat (List.replicate m (RandomSchedule.fixed B))).mean f = f (List.replicate m B).flatten := by
  induction m generalizing f with
  | zero => exact RandomSchedule.mean_concat_nil f
  | succ m ih =>
    rw [List.replicate_succ, RandomSchedule.mean_concat_cons, RandomSchedule.mean_fixed, ih, List.replicate_succ,
      List.flatten_cons]

private theorem flatten_replicate_mul (B₀ : List (Edge n)) (m T : ℕ) :
    (List.replicate m (List.replicate T B₀).flatten).flatten = (List.replicate (m * T) B₀).flatten := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (m + 1) * T = T + m * T := by ring
    rw [List.replicate_succ, List.flatten_cons, ih, h, List.replicate_add, List.flatten_append]

/-- `m` blocks of `T` periods each are `m T` periods. -/
private theorem scheduleLaw_blocks_fixed (B₀ : List (Edge n)) (m T : ℕ) :
    scheduleLaw q (RandomSchedule.concat (List.replicate m (RandomSchedule.fixed (List.replicate T B₀).flatten))) =
      circuitLaw q (List.replicate (m * T) B₀).flatten.get := by
  rw [← ApproxDesign.scheduleLaw_fixed_list]
  refine scheduleLaw_congr fun f => ?_
  rw [mean_blocks_fixed, RandomSchedule.mean_fixed, flatten_replicate_mul]

private theorem mean_replicate_congr {X Y : RandomSchedule n} (h : ∀ f, X.mean f = Y.mean f) (m : ℕ)
    (f : List (Edge n) → ℝ) :
    (RandomSchedule.concat (List.replicate m X)).mean f = (RandomSchedule.concat (List.replicate m Y)).mean f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.replicate_succ, RandomSchedule.mean_concat_cons, RandomSchedule.mean_concat_cons, h]
    simp only [ih]

private theorem mean_iid_blocks {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ)
    (f : List (Edge n) → ℝ) :
    (iidSchedule w h0 h1 T).mean f = (RandomSchedule.concat (List.replicate T (edgeBlock w h0 h1))).mean f :=
  (Boundary.mean_concat_edgeBlock w h0 h1 T f).symm

/-- `m` blocks of `T` random gates each are `m T` random gates. -/
private theorem scheduleLaw_blocks_iid {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (m T : ℕ) :
    scheduleLaw q (RandomSchedule.concat (List.replicate m (iidSchedule w h0 h1 T))) = randomEdgeLaw q w (m * T) := by
  rw [← ApproxDesign.scheduleLaw_iidSchedule w h0 h1]
  refine scheduleLaw_congr fun f => ?_
  exact (mean_replicate_congr (mean_iid_blocks h0 h1 T) m f).trans
    ((mean_concat_replicate_blocks (edgeBlock w h0 h1) T m f).trans (mean_iid_blocks h0 h1 (m * T) f).symm)

/-! ## Relative error -/

/-- **`StrongRelPeriodicOfTwoDesign` holds.** -/
theorem strongRelPeriodicOfTwoDesign : StrongRelPeriodicOfTwoDesign := by
  intro q n k T₂ m B₀ ε hq hn hk hε hε1 h hm
  rw [← scheduleLaw_blocks_fixed]
  refine strongRelOfStrongTwoDesigns q n k _ ε hq hn hk hε hε1 (fun B hB => ?_) ?_
  · rw [List.eq_of_mem_replicate hB, ApproxDesign.scheduleLaw_fixed_list]
    exact h
  · rw [List.length_replicate]
    exact hm

/-- **`StrongRelRandomGatesOfTwoDesign` holds.** -/
theorem strongRelRandomGatesOfTwoDesign : StrongRelRandomGatesOfTwoDesign := by
  intro q n k T₂ m w ε hq hn hk hw hw1 hε hε1 h hm
  rw [← scheduleLaw_blocks_iid hw hw1]
  refine strongRelOfStrongTwoDesigns q n k _ ε hq hn hk hε hε1 (fun B hB => ?_) ?_
  · rw [List.eq_of_mem_replicate hB, ApproxDesign.scheduleLaw_iidSchedule]
    exact h
  · rw [List.length_replicate]
    exact hm

/-- **`StrongRelRandomEdgesOfTwoDesign` holds.** -/
theorem strongRelRandomEdgesOfTwoDesign : StrongRelRandomEdgesOfTwoDesign := by
  intro q n k T₂ m G _ ε hq hn hk hconn hε hε1 h hm
  exact strongRelRandomGatesOfTwoDesign q n k T₂ m (reW G) ε hq hn hk (reW_nonneg G) (sum_reW (reE_pos hn hconn)) hε hε1
    h hm

/-! ## One block repeated, additive error -/

/-- Gates after a strong design do not increase the error. -/
private theorem isStrongDesign_of_prefix {l l' : List (Edge n)} {M : ℕ} {S : Fin M → Edge n} {k : ℕ} {ε : ℝ}
    (hS : List.ofFn S = l ++ l') (h : IsStrongDesign (circuitLaw q l.get) k ε) : IsStrongDesign (circuitLaw q S) k ε := by
  have h1 := sErrLe_cat_right l.get l'.get ((ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe _ k ε).1 h)
  have h2 := (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe _ k ε).2 h1
  have e : List.ofFn (cat l.get l'.get) = List.ofFn S := by
    rw [List.ofFn_fin_append, List.ofFn_get, List.ofFn_get, hS]
  rwa [circuitLaw_congr e] at h2

/-- Some number of connected blocks is a strong 2-design, for every error. -/
private theorem k2Windows_isWindow (hn : 2 ≤ n) (hq : 2 ≤ q) :
    K2Windows n q IsWindow fun ε => (16 * ((n / 2 : ℕ) : ℝ) + 18 * Real.log (2 * n / ε)) / Real.log 2 := by
  have : NeZero q := ⟨by omega⟩
  intro ε h0 h1 R M S hS hR
  have l0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR' : 16 * ((n / 2 : ℕ) : ℝ) + 18 * Real.log (2 * n / ε) ≤ Real.log 2 * R :=
    ((div_le_iff₀ l0).1 hR).trans_eq (mul_comm _ _)
  refine (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe _ 2 ε).2 ?_
  refine sErrLe_lawAvg_two_iff.2 fun Q₁ Q₂ α _ _ x => ?_
  exact strongDesignUniversal n q _ R S ε hn hq h0 h1 hS hR' Q₁ Q₂ α x

/-- A count `A` for one error `ε₀`, inserted into a count for all errors. -/
private theorem k2Tiled_insert {Pw : List (Edge n) → Prop} {R₂ : ℝ → ℝ} (h : K2Tiled n q Pw R₂) {ε₀ A : ℝ}
    (h₀ : ∀ (R M : ℕ) (S : Fin M → Edge n), Tiled R Pw (List.ofFn S) → A ≤ R → IsStrongDesign (circuitLaw q S) 2 ε₀) :
    K2Tiled n q Pw (fun ε' => if ε₀ ≤ ε' then A else R₂ ε') := by
  intro ε' h0 h1 R M S hS hR
  have hR' : (if ε₀ ≤ ε' then A else R₂ ε') ≤ (R : ℝ) := hR
  by_cases hε : ε₀ ≤ ε'
  · rw [ite_eq_left hε] at hR'
    exact ApproxDesign.IsStrongDesign.mono (h₀ R M S hS hR') hε
  · rw [ite_eq_right hε] at hR'
    exact h ε' h0 h1 R M S hS hR'

/-- **`SweepSharpDesign` for one repeated block**, with the 2-design count `A` only for the error `ε/(10000 k⁴)`, which is
the one that the theorem uses. -/
theorem isCoherentDesign_of_repeated_block (hq : 2 ≤ q) {g k : ℕ} (hg : 1 ≤ g) (hk : 2 ≤ k) (hn : 2 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {B₀ : List (Edge n)} (hB : IsGSweep g B₀) {A : ℝ}
    (h₀ : ∀ (R M : ℕ) (S : Fin M → Edge n), List.ofFn S = (List.replicate R B₀).flatten → A ≤ R →
      IsStrongDesign (circuitLaw q S) 2 (ε / (10000 * (k : ℝ) ^ 4)))
    {R M : ℕ} {S : Fin M → Edge n} (hS : HasWindows S 1 (Tiled R fun B => B = B₀))
    (hR : 2 * (⌈A⌉₊ : ℝ) + sweepC q g * rowA k n ε ≤ R) : IsCoherentDesign (circuitLaw q S) k ε := by
  have hK' : K2Tiled n q (fun B => B = B₀) _ :=
    K2Tiled.anti (K2Windows.tiled (k2Windows_isWindow hn hq)) (fun B h => by rw [h]; exact hB.1)
  have hK := k2Tiled_insert hK' (ε₀ := ε / (10000 * (k : ℝ) ^ 4)) (A := A)
    (fun R M S hS hR => h₀ R M S (tiled_const_iff.1 hS) hR)
  refine sweepSharpDesign q g hq hg k n ε (gateGraph B₀) (fun B => B = B₀) _ R M S hk hn hε hε1 hB.1
    (fun B h => by rw [h]; exact graphSweep_gateGraph hB) hK hS ?_
  simp only [le_refl, ↓reduceIte]
  exact hR

private theorem sweep_arith {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h : x ≤ 17 / 5 * y) :
    8 * 10 ^ 13 * a * x ^ 2 ≤ 10 ^ 15 * a * y ^ 2 := by
  have h1 : x ^ 2 ≤ (17 / 5 * y) ^ 2 := pow_le_pow_left₀ hx h 2
  have h2 := mul_le_mul_of_nonneg_left h1 ha
  have h3 : 0 ≤ a * y ^ 2 := mul_nonneg ha (sq_nonneg y)
  rw [mul_pow] at h2
  linarith only [h2, h3]

/-- The constant of `SweepSharpDesign` for a block with at most `d` gates at every site. -/
theorem sweepC_two_mul_le (hq : 1 ≤ q) {d : ℕ} (hd : 1 ≤ d) :
    sweepC q (2 * d) ≤ 10 ^ 15 * (1 + Real.log q) ^ 3 * (d * (1 + Real.log d)) ^ 2 := by
  have hq' : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans_le hd1
  have hl : 0 ≤ Real.log d := Real.log_nonneg hd1
  have e : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
  have h2 : Real.log (2 * (d : ℝ)) ≤ 7 / 10 + Real.log d := by
    rw [Real.log_mul two_ne_zero hd0.ne']
    linarith only [Real.log_two_lt_d9]
  have h3 : 0 ≤ Real.log (2 * (d : ℝ)) := Real.log_nonneg (by linarith only [hd1])
  have h4 : 2 * (d : ℝ) * (1 + Real.log (2 * (d : ℝ))) ≤ 17 / 5 * (d * (1 + Real.log d)) := by
    have h5 := mul_le_mul_of_nonneg_left h2 hd0.le
    have h6 : 0 ≤ (d : ℝ) * Real.log d := mul_nonneg hd0.le hl
    linarith only [h5, h6]
  unfold sweepC
  rw [e]
  exact sweep_arith (pow_nonneg (by linarith only [hq']) 3)
    (mul_nonneg (by linarith only [hd0]) (by linarith only [h3])) h4

/-- **`StrongAddRepeatedBlock` holds.** -/
theorem strongAddRepeatedBlock : StrongAddRepeatedBlock := by
  intro q d k n T₂ R B₀ ε hq hd hk hn hε hε1 hW hdeg hdes hR
  have hc : ∀ y, B₀.countP (OnSite y) ≤ d := fun y => hdeg y
  have hB : IsGSweep (2 * d) B₀ := by
    refine ⟨hW, fun i => ⟨?_, ?_⟩⟩
    · have := card_filter_touches_le hc i (fun j => i < j) (fun j h => (ne_of_lt h).symm)
      omega
    · have := card_filter_touches_le hc i (fun j => j < i) (fun j h => ne_of_lt h)
      omega
  refine isCoherentDesign_of_repeated_block hq (g := 2 * d) (by omega) hk hn hε hε1 hB (A := (T₂ : ℝ)) (R := R) ?_
    ((hasWindows_get_iff _ 1 _).2 (hasWindowsL_one_tiled.2
      ⟨[], (List.replicate R B₀).flatten, [], tiled_const_iff.2 rfl, by rw [List.nil_append, List.append_nil]⟩)) ?_
  · intro R' M S hS hR'
    have h1 : T₂ ≤ R' := Nat.cast_le.1 hR'
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [List.replicate_add, List.flatten_append] at hS
    exact isStrongDesign_of_prefix hS hdes
  · have hA := log_le_rowA hk hn hε hε1
    have hA0 : 0 ≤ rowA k n ε := by linarith only [hA.1, hA.2.1]
    have h1 := mul_le_mul_of_nonneg_right (sweepC_two_mul_le (q := q) (by omega) hd) hA0
    have h2 : (⌈(T₂ : ℝ)⌉₊ : ℝ) ≤ T₂ := Nat.cast_le.2 (Nat.ceil_le.2 le_rfl)
    have h3 : 2 * (T₂ : ℝ) + 10 ^ 15 * (1 + Real.log q) ^ 3 * (d * (1 + Real.log d)) ^ 2 * rowA k n ε ≤ R := hR
    exact (add_le_add (mul_le_mul_of_nonneg_left h2 zero_le_two) h1).trans h3

/-! ## Lower-order terms -/

/-- A constant plus a multiple of the logarithm is at most any given positive multiple of `L`, for large `L`. -/
private theorem exists_log_le (a : ℝ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → a + b * Real.log L ≤ c * L := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * b / c + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    positivity
  have hcK : c * K = 2 * b + c := by
    have e : 2 * b / c * c = 2 * b := div_mul_cancel₀ _ hc.ne'
    rw [hK]
    linear_combination e
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (a + b * Real.log K) / c)
  refine ⟨N + 1, fun L hL => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hNL : (N : ℝ) ≤ L := by exact_mod_cast (by omega : N ≤ L)
  have hLN := hN.trans hNL
  rw [div_le_iff₀ hc] at hLN
  have h1 : Real.log L ≤ L / K + Real.log K := by
    have h2 := Real.log_le_sub_one_of_pos (div_pos hL0 hK0)
    rw [Real.log_div hL0.ne' hK0.ne'] at h2
    linarith only [h2]
  have h3 := mul_le_mul_of_nonneg_left h1 hb
  have h4 : b * (L / K) ≤ c / 2 * L := by
    rw [← mul_div_assoc, div_le_iff₀ hK0]
    have h5 : 0 ≤ c * (L : ℝ) := mul_nonneg hc.le hL0.le
    linear_combination (1 / 2 : ℝ) * h5 - ((L : ℝ) / 2) * hcK
  linarith only [h3, h4, hLN]

private theorem exists_exp_le (D : ℕ) {E : ℝ} (hE : 0 < E) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → Real.exp (-(L : ℝ) ^ (1 / ((D : ℝ) + 2))) ≤ E := by
  have h0 : (0 : ℝ) < 1 / ((D : ℝ) + 2) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop h0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (-Real.log E))
  refine ⟨N, fun L hL => ?_⟩
  have h1 : -Real.log E ≤ (L : ℝ) ^ (1 / ((D : ℝ) + 2)) := hN L hL
  rw [← Real.le_log_iff_exp_le hE]
  linarith only [h1]

/-- `rowA`, with the part that depends on `n` separated. -/
private theorem rowA_eq {k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    rowA k n ε = k * Real.log (2 * k) * (Real.log (2 * k / ε) + Real.log n) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : 2 * (n : ℝ) * k / ε = 2 * k / ε * n := by ring
  rw [rowA, e, Real.log_mul (div_pos (mul_pos two_pos hk0) hε).ne' hn0.ne']

/-! ## Brickwork on the grid -/

/-- Brickwork of depth `T` starts with `T / (2 D)` copies of its first period. -/
private theorem hasWindows_brickwork_periods {L D : ℕ} (T : ℕ) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) :
    HasWindows (brickwork L D T σ).get 1 (Tiled (T / (2 * D)) fun B => B = GridDBrick.period L D σ 0) := by
  have h1 : 2 * D * (T / (2 * D)) ≤ T := Nat.mul_div_le T (2 * D)
  obtain ⟨s, hs⟩ : ∃ s, s = T / (2 * D) := ⟨_, rfl⟩
  rw [← hs] at h1 ⊢
  refine (hasWindows_get_iff _ 1 _).2 (hasWindowsL_one_tiled.2 ⟨[], brickwork L D (2 * D * s) σ,
    (List.range' (2 * D * s) (T - 2 * D * s)).flatMap fun t => brickLayer L D (σ t).1 (σ t).2,
    tiled_const_iff.2 (brickwork_eq_replicate hσ s), ?_⟩)
  rw [List.nil_append, brickwork, brickwork, ← List.flatMap_append, List.range_eq_range', List.range_eq_range']
  conv_lhs => rw [show T = 2 * D * s + (T - 2 * D * s) by omega, ← List.range'_append]
  simp

/-- **`GridKDesignTwice` holds.** The 2-design depth of `gridStrongAddSharp` is used twice, at the error `ε/(10000 k⁴)`;
the other term of `SweepSharpDesign` is of order `log L` for fixed `k` and `ε`. -/
theorem gridKDesignTwice : GridKDesignTwice := by
  intro q D σ hq hD hσ
  obtain ⟨v, w, hv, hw, hlow, hup, H⟩ := StrongDesign.GridFront.gridStrongAddSharp q D σ hq hD hσ
  refine ⟨v, w, hv, hw, hlow, hup, fun k ε η hk hε hε1 hη => ?_⟩
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hv0 : 0 < wallSpeed q :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 5) (StrongDesign.GridSpeed.three_fifths_le_wallSpeed hq)
  have hμ : 0 < min v w := (div_pos hv0 hD0).trans_le hlow
  generalize min v w = μ at hμ H ⊢
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = sweepC q (4 * D - 2) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact (sweepC_pos (by omega) (by omega)).le
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = k * Real.log (2 * k) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact mul_nonneg (by linarith only [hk2]) (Real.log_nonneg (by linarith only [hk2]))
  have hk0 : (0 : ℝ) < k := by linarith only [hk2]
  have hE0 : 0 < ε / (10000 * (k : ℝ) ^ 4) := by positivity
  obtain ⟨L₁, hL₁⟩ := H (η / 4) (1 / 2) (by linarith only [hη]) one_half_pos
  obtain ⟨L₂, hL₂⟩ := exists_exp_le D hE0
  obtain ⟨L₃, hL₃⟩ := exists_log_le (2 * D * (3 + C * (P * Real.log (2 * k / ε)))) (b := 2 * D * (C * (P * D)))
    (c := η / 2) (by positivity) (by linarith only [hη])
  refine ⟨L₁ + L₂ + L₃ + 2, fun L T hL hT => ?_⟩
  have hLN : 2 ≤ L := by omega
  have hn : 2 ≤ L ^ D := GridD.two_le_pow hD hLN
  have h3 := hL₃ L (by omega)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 / μ + η / 4) * L / (2 * D) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  have hA1 : A * (2 * D) = (1 / μ + η / 4) * L := by
    rw [hA]
    exact div_mul_cancel₀ _ (mul_pos two_pos hD0).ne'
  have hW := hasWindows_brickwork_periods (L := L) T hσ
  have hTs : T < 2 * D * (T / (2 * D) + 1) := Nat.lt_mul_div_succ T (by omega)
  generalize T / (2 * D) = s at hW hTs
  have hTs' : (T : ℝ) ≤ 2 * D * (s + 1) := by
    have h : (T : ℝ) < ((2 * D * (s + 1) : ℕ) : ℝ) := Nat.cast_lt.2 hTs
    push_cast at h
    exact h.le
  refine isCoherentDesign_of_repeated_block hq (g := 4 * D - 2) (by omega) hk hn hε hε1 (period_isGSweep hLN hσ 0)
    (A := A) ?_ hW ?_
  · intro R M S hS hR
    have e : circuitLaw q S = circuitLaw q (brickwork L D (2 * D * R) σ).get :=
      circuitLaw_congr (by rw [hS, List.ofFn_get, brickwork_eq_replicate hσ])
    rw [e]
    refine ApproxDesign.IsStrongDesign.mono ((hL₁ L (2 * D * R) (by omega)).1 ?_) (hL₂ L (by omega))
    have h := mul_le_mul_of_nonneg_right hR (mul_pos two_pos hD0).le
    rw [hA1] at h
    push_cast
    linarith only [h]
  · have hlog : Real.log ((L ^ D : ℕ) : ℝ) = D * Real.log L := by rw [Nat.cast_pow, Real.log_pow]
    rw [rowA_eq hk (by omega) hε, hlog, ← hC, ← hP]
    have hceil := (Nat.ceil_lt_add_one hA0).le
    have h5 := mul_le_mul_of_nonneg_left hceil (show (0 : ℝ) ≤ 4 * D by linarith only [hD0])
    have hT' : (2 * (1 / μ) + η) * L ≤ T := by
      refine le_trans (le_of_eq ?_) hT
      ring
    refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hD0)
    linarith only [h5, hA1, hT', hTs', h3]

/-! ## Random edges of any connected graph -/

private theorem wallSpeed_bounds (hq : 2 ≤ q) : 0 < wallSpeed q ∧ wallSpeed q ≤ 1 := by
  refine ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 5) (StrongDesign.GridSpeed.three_fifths_le_wallSpeed hq), ?_⟩
  unfold wallSpeed
  rw [div_le_one (by positivity)]
  linarith

/-- **`SlowestGraphKDesign` holds.** The 2-design size of `slowestGraph` is used twice, at the error `θ⁴/(160000 k⁶)` with
`θ = min ε (1/4)`; the other term of `RandomEdgeSharpDesign` is of order `n² log n` for fixed `k` and `ε`. -/
theorem slowestGraphKDesign : SlowestGraphKDesign := by
  intro q k ε δ hq hk hε hδ
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min ε (1 / 4) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact lt_min hε (by norm_num)
  have hθ4 : θ ≤ 1 / 4 := by
    rw [hθ]
    exact min_le_right _ _
  have hθε : θ ≤ ε := by
    rw [hθ]
    exact min_le_left _ _
  obtain ⟨hv0, hv1⟩ := wallSpeed_bounds hq
  have hk0 : (0 : ℝ) < k := by linarith only [hk2]
  have hE0 : 0 < θ ^ 4 / (160000 * (k : ℝ) ^ 6) := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = randomEdgePolyC q := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact (randomEdgePolyC_pos hq).le
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = k * Real.log (2 * k) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact mul_nonneg (by linarith only [hk2]) (Real.log_nonneg (by linarith only [hk2]))
  obtain ⟨n₁, h₁⟩ := StrongDesign.SlowestGraph.slowestGraph q (θ ^ 4 / (160000 * (k : ℝ) ^ 6)) (δ / 8) hq hE0
    (by linarith only [hδ])
  obtain ⟨n₂, h₂⟩ := exists_log_le (2 + K * (P * Real.log (2 * k / θ))) (b := K * P) (c := δ / 18)
    (mul_nonneg hK0 hP0) (by linarith only [hδ])
  refine ⟨n₁ + n₂ + 2, fun n hn' G _ hconn T hT => ?_⟩
  have hn : 2 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 2 / 27 * (n : ℝ) ^ 3 / wallSpeed q := ⟨_, rfl⟩
  have hY1 : 2 / 27 * (n : ℝ) ^ 3 ≤ Y := by
    rw [hY, le_div_iff₀ hv0]
    exact mul_le_of_le_one_right (by positivity) hv1
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY1
  have hT' : (2 + δ) * Y ≤ T := by
    refine le_trans (le_of_eq ?_) hT
    rw [hY]
    ring
  have hdes := (h₁ n (by omega)).1 G hconn ⌈(1 + δ / 8) * Y⌉₊ (by
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    rw [hY]
    ring)
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ (1 + δ / 8) * Y by positivity)).le
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (hc.bounds hconn).1
  have hEn : (reE G : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h := add_card_edgeFinset_le_sq G
    rw [← reE_eq_card_edgeFinset G] at h
    exact_mod_cast (by omega : reE G ≤ n ^ 2)
  have hdiv : (reE G : ℝ) / c ≤ (n : ℝ) ^ 2 := (div_le_self (Nat.cast_nonneg _) hc1).trans hEn
  have hrow : rowA k n θ = P * (Real.log (2 * k / θ) + Real.log n) := by rw [hP, rowA_eq hk (by omega) hθ0]
  have hrow0 : 0 ≤ rowA k n θ := by
    have h := log_le_rowA hk hn hθ0 (hθ4.trans (by norm_num))
    linarith only [h.1, h.2.1]
  have h5 : K * ((reE G : ℝ) / c * rowA k n θ) ≤ K * ((n : ℝ) ^ 2 * (P * (Real.log (2 * k / θ) + Real.log n))) := by
    rw [← hrow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv hrow0) hK0
  have h7 := mul_le_mul_of_nonneg_left (h₂ n (by omega)) (sq_nonneg (n : ℝ))
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have h8 := mul_le_mul_of_nonneg_left hY1 hδ.le
  refine ApproxDesign.IsCoherentDesign.mono (randomEdgeSharpDesign q k hq hk n c θ G _ T hn hθ0 hθ4 hconn hc hdes ?_) hθε
  rw [← hK]
  linarith only [hceil, h5, h7, hn2, h8, hT']

end StrongKDesign

end

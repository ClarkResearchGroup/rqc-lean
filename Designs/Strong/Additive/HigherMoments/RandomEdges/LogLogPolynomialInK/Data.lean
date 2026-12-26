import Designs.Graphs.IntervalBlocks
import Designs.Graphs.WeightedBlocks
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.StepSums
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Constants

/-!
# Input of the recursion, and operator sums over weighted blocks

`DecayData` (`LogLog/Scales/Data.lean`) bounds the global entropy `y` by the edge entropies along a spanning tree, which
costs a factor of order `k²`. `TreeData` adds a sharper bound: a tree is cut into blocks of about `M` consecutive sites,
`y` is at most twice the sum of the entropies `DB` of the blocks, and each of these is bounded by the gate entropies on
the block and its Bell defect.

The recursion over the cut levels then runs over weighted families of blocks. `WLS` is the operator sum over the
starts at such a family, and `WDD` that of the Bell defects.

## Main definitions

* `TreeData d M G`, `TreeValid d M`: the input and the conditions on the constants.
* `IsLevelFamily c κ K M W`: `W` consists of active blocks, cut out of trees, and the average of `y` over the trees is
  bounded by the entropies of the blocks of `W`.
* `wstart`, `WLS`, `WDD`: starts at the blocks of a weighted family, and the sums over these starts.

## Main results

* `WLS_add`, `WLS_const_mul`, `WLS_mono`, `WLS_nonneg`, `WLS_shift`: rules for `WLS`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

variable {n : ℕ}

/-- `DecayData` together with a bound of `y` by the entropies of the blocks of a tree. -/
structure TreeData (d : DC) (M : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] extends DecayData d G where
  /-- The relative entropy to the average over a block that is used to bound `y`. It differs from `D`, which is `0` in
  the sectors with one kind of copy. -/
  DB : ℕ → Finset (Fin n) → ℝ
  DB_nonneg : ∀ t A, 0 ≤ DB t A
  /-- Index bound for `DB`. -/
  DB_index : ∀ t A, DB t A ≤ d.cI * A.card
  /-- The block inequality for every connected set of edges with between `2 M` and `d.a` sites. -/
  DB_block : ∀ t (Γ : Finset (Sym2 (Fin n))) (A : Finset (Fin n)), (↑Γ : Set (Sym2 (Fin n))) ⊆ G.edgeSet →
    ConnOn Γ A → Γ.Nonempty → 2 * M ≤ A.card → A.card ≤ d.a →
      DB t A ≤ d.a' * ∑ e ∈ Γ, dd t e + d.h * H t A
  /-- The global entropy is at most twice the sum over the interval blocks of the order of the sites that a connected
  list of edges gives. -/
  y_blocks : ∀ t (L : List (Edge n)), IsWindow L → L.Nodup → (∀ e ∈ L, G.Adj e.1.1 e.1.2) → ∀ VP : VPath L,
    y t ≤ 2 * ∑ s ∈ range (ivN n M), DB t (ivVerts VP (ivLo M s) (ivHi n M s))

/-- The conditions on the constants for the recursion with blocks of trees of scale `M`. -/
structure TreeValid (d : DC) (M : ℕ) : Prop where
  valid : d.Valid
  M_ge : 1 ≤ M
  a_eq : d.a = 9 * M + 1
  mult_eq : d.mult = 33 * M ^ 2
  /-- The choice of the block scale: the source of the Bell defects returns at most a quarter of them. -/
  small' : max 1 (wSrcC d) * famLoad d * d.h ≤ 1 / 4

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : ℕ} {ℓ : ℝ}

/-- `W` is a family of active blocks cut out of trees of `G`. `average` is the bound of `κ y`, averaged over the trees;
its second term is the contribution of the blocks that are not active. -/
structure IsLevelFamily (c κ K M : ℕ) (W : WBlocks G a 8) : Prop where
  act : ∀ i, W.w i ≠ 0 → Act G κ K (W.A i)
  size : ∀ i, 2 * M ≤ (W.A i).card
  average : ∀ (D : Finset (Fin n) → ℝ) (y Dmax : ℝ), (∀ A, 0 ≤ D A) → (∀ A, A.card ≤ a → D A ≤ Dmax) →
    (∀ L : List (Edge n), IsWindow L → L.Nodup → (∀ e ∈ L, G.Adj e.1.1 e.1.2) → ∀ VP : VPath L,
      y ≤ 2 * ∑ s ∈ range (ivN n M), D (ivVerts VP (ivLo M s) (ivHi n M s))) →
    κ * y ≤ 2 * ∑ i, W.w i * D (W.A i) + 2 * Dmax * ((16 + 8 * (a : ℝ) ^ 2) * (κ * phi0 G c κ))

/-- The start at a block of a weighted family. -/
def wstart (W : WBlocks G a ℓ) (i : W.ι) : State (Fin n) := (W.A i, W.Γ i, (W.A i).card)

open Classical in
/-- The weighted sum of `gLev` over the starts with an active block. -/
def WLS (d : DC) (W : WBlocks G a ℓ) (κ K : ℕ) (mu : ℝ) (σ : State (Fin n) → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i)),
    W.w i * gLev G κ K d.lam G.edgeFinset.card mu σ m (wstart W i)

/-- The operator sum of the Bell defects over the active blocks of a weighted family, divided by the number of edges. -/
def WDD {d : DC} (Y : DecayData d G) (W : WBlocks G a ℓ) (κ K : ℕ) (mu : ℝ) (t m : ℕ) : ℝ :=
  WLS d W κ K mu (fun s => Y.H t s.1) m / G.edgeFinset.card

/-! ## Rules for `WLS` -/

variable {d : DC}

/-- `WLS` is additive in the source. -/
theorem WLS_add (W : WBlocks G a ℓ) (κ K : ℕ) (mu : ℝ) (σ τ : State (Fin n) → ℝ) (m : ℕ) :
    WLS d W κ K mu (fun s => σ s + τ s) m = WLS d W κ K mu σ m + WLS d W κ K mu τ m := by
  simp only [WLS, gLev, gsum_add, mul_add, sum_add_distrib]

/-- `WLS` is homogeneous in the source. -/
theorem WLS_const_mul (W : WBlocks G a ℓ) (κ K : ℕ) (mu x : ℝ) (σ : State (Fin n) → ℝ) (m : ℕ) :
    WLS d W κ K mu (fun s => x * σ s) m = x * WLS d W κ K mu σ m := by
  simp only [WLS, gLev, gsum_const_mul]
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- `WLS` is monotone in the source; only values at active sets matter. -/
theorem WLS_mono (hd : d.Valid) (hE : (0 : ℝ) < G.edgeFinset.card) (W : WBlocks G a ℓ) {κ K : ℕ} {mu : ℝ}
    (hmu : 0 ≤ mu) {σ τ : State (Fin n) → ℝ} (h : ∀ s, Act G κ K s.1 → σ s ≤ τ s) (m : ℕ) :
    WLS d W κ K mu σ m ≤ WLS d W κ K mu τ m := by
  classical
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (W.w_nonneg i)
  exact gsum_mono hd.lam_pos.le hE (by positivity) bd_le_E (stepInv_act κ K) h m (mem_filter.1 hi).2

/-- `WLS` of a source that is nonnegative at active sets is nonnegative. -/
theorem WLS_nonneg (hd : d.Valid) (hE : (0 : ℝ) < G.edgeFinset.card) (W : WBlocks G a ℓ) {κ K : ℕ} {mu : ℝ}
    (hmu : 0 ≤ mu) {σ : State (Fin n) → ℝ} (h : ∀ s, Act G κ K s.1 → 0 ≤ σ s) (m : ℕ) :
    0 ≤ WLS d W κ K mu σ m := by
  classical
  refine sum_nonneg fun i hi => mul_nonneg (W.w_nonneg i) ?_
  exact gsum_nonneg hd.lam_pos.le hE (by positivity) bd_le_E (stepInv_act κ K) h m (mem_filter.1 hi).2

open Classical in
/-- Splitting off the first gate. -/
theorem WLS_shift (W : WBlocks G a ℓ) (κ K : ℕ) (mu : ℝ) (σ : State (Fin n) → ℝ) (m : ℕ) :
    WLS d W κ K mu σ (m + 1) = ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i)), W.w i * σ (wstart W i) +
      (1 + mu * κ / G.edgeFinset.card) * WLS d W κ K mu (QK d G κ K σ) m := by
  rw [WLS, WLS, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : gLev G κ K d.lam G.edgeFinset.card mu σ (m + 1) (wstart W i) = σ (wstart W i) +
      (1 + mu * κ / G.edgeFinset.card) * gLev G κ K d.lam G.edgeFinset.card mu (QK d G κ K σ) m (wstart W i) :=
    (gsum_shift _ _ _ _ _ _).symm
  rw [h]
  ring

/-- `WDD` is nonnegative. -/
theorem WDD_nonneg (hd : d.Valid) (hE : (0 : ℝ) < G.edgeFinset.card) (Y : DecayData d G) (W : WBlocks G a ℓ)
    {κ K : ℕ} {mu : ℝ} (hmu : 0 ≤ mu) (t m : ℕ) : 0 ≤ WDD Y W κ K mu t m :=
  div_nonneg (WLS_nonneg hd hE W hmu (fun s _ => Y.H_nonneg t s.1) m) hE.le

end StrongKDesign.ScaleChain

end

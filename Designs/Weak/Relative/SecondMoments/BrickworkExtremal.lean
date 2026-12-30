import Designs.Strong.Relative.BrickworkDesign
import Designs.Weak.Relative.SecondMoments.WindowGap

/-!
# One-dimensional brickwork is extremal for two copies: proof

Proofs of `BrickworkTwoCopyNorm` and `BrickworkExtremalTwoCopies` (`Results/SpectralGap.lean`). Let `M` be the two-copy
average of one period of brickwork on an open chain of `n` sites, `E` the global twirl and
`μ = 2q/(q² + 1) · cos(π/n)`.

* *Upper bound.* One period is a window, so `‖M X - E X‖ ≤ μ ‖X‖` by `twoCopyWindowGap`.
* *Lower bound.* Let `‖M X - E X‖ ≤ c ‖X‖` for every `X`. Both orders of the two layers have the same norm, because the
  two averages are adjoint to each other. So let the odd layer act first. The bound `c` for the two layers gives the gap
  `1 - c` for the sum of the projections `1 - E_i` over the edges of the chain (`pathGapAt_of_brickworkBound`), and
  this gap is at most `1 - μ` (`sharpTheorem`). Hence `μ ≤ c`.
* *Comparison.* Every other window has the constant `μ` as well, by `twoCopyWindowGap`, and `μ ≤ c`.

## Main results

* `brickworkBound_of_chainLayers`: a bound for the two layers of the chain on the register is the bound `BrickworkBound`
  of the folder `HigherMoment/PathGap`.
* **`twoCopyRate_le_of_chainBrickwork`**: the lower bound `μ ≤ c`, for every number `k ≥ 2` of copies.
* **`brickworkTwoCopyNorm : BrickworkTwoCopyNorm`**,
  **`brickworkExtremalTwoCopies : BrickworkExtremalTwoCopies`**.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (moment circuitLaw fwdEquiv)

variable {n q k : ℕ}

/-! ## The lower bound -/

/-- A bound for the odd layer followed by the even layer on the register of `t` copies, for the reference with one
state, is a bound for the same two layers in the form of `HigherMoment/PathGap`. -/
theorem brickworkBound_of_chainLayers {t : ℕ} (hq : 1 ≤ q) {c : ℝ}
    (h : ∀ Y : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ,
      hsN (chanList t 0 Unit (chainLayer n 0) (chanList t 0 Unit (chainLayer n 1) Y) - haarCE t 0 Unit Y) ≤
        c ^ 2 * hsN Y) : PathGap.BrickworkBound q (t + 0) n c := by
  intro Z
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin n ↪ Fin n, s = (1 : Equiv.Perm (Fin n)).toEmbedding := ⟨_, rfl⟩
  have hsum : ∀ V : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ,
      hsN V = ∑ w, hsN (sliceMap (sliceEquiv s t 0 Unit q) w V) := fun V => by
    show (Vᴴ * V).trace.re = ∑ w, ((sliceMap (sliceEquiv s t 0 Unit q) w V)ᴴ *
      sliceMap (sliceEquiv s t 0 Unit q) w V).trace.re
    rw [← sum_trace_sliceMap (sliceEquiv s t 0 Unit q) V V, Complex.re_sum]
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ,
      ∀ w, sliceMap (sliceEquiv s t 0 Unit q) w Y = Z :=
    ⟨Matrix.of fun a b => Z ((sliceEquiv s t 0 Unit q).symm (a, b)).2.1 ((sliceEquiv s t 0 Unit q).symm (a, b)).2.2,
      fun w => by
        ext k l
        rw [sliceMap_apply, Matrix.of_apply, Prod.mk.eta, Equiv.symm_apply_apply]⟩
  have hout : ∀ w, sliceMap (sliceEquiv s t 0 Unit q) w
      (chanList t 0 Unit (chainLayer n 0) (chanList t 0 Unit (chainLayer n 1) Y) - haarCE t 0 Unit Y) =
      PathGap.layerTwirl q (t + 0) n 0 (PathGap.layerTwirl q (t + 0) n 1 Z) - PathGap.globalTwirl q (t + 0) n Z := by
    intro w
    have e : ∀ r, (chainLayer n r).reverse = (parityIdx n r).reverse.map (blockEdge s) := fun r => by
      rw [hs, List.map_reverse]
      rfl
    rw [← chanList_reverse_apply (pairwise_chainLayer n 1), ← chanList_reverse_apply (pairwise_chainLayer n 0), e, e,
      ← blockTwirl_perm_eq_haarCE 1, ← hs, map_sub, sliceMap_parityLayer, sliceMap_parityLayer, sliceMap_blockTwirl, hY]
    rfl
  have h1 := h Y
  rw [hsum, hsum Y] at h1
  simp only [hout, hY] at h1
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm] at h1
  exact le_of_mul_le_mul_left h1 (by exact_mod_cast Finset.card_pos.2 Finset.univ_nonempty)

/-- If the odd layer followed by the even layer contracts by `c` for `k ≥ 2` copies, then
`2q/(q² + 1) · cos(π/n) ≤ c`. -/
theorem twoCopyRate_le_of_chainLayers (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : 2 ≤ k) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ Y : Matrix (PReg n q k 0 × Unit) (PReg n q k 0 × Unit) ℂ, haarCE k 0 Unit Y = 0 →
      hsN (chanList k 0 Unit (chainLayer n 0) (chanList k 0 Unit (chainLayer n 1) Y)) ≤ c ^ 2 * hsN Y) :
    twoCopyRate q n ≤ c := by
  have hE := isCondExp_haarCE (n := n) (q := q) k 0 Unit
  have hB : PathGap.BrickworkBound q k n c := brickworkBound_of_chainLayers (t := k) (by omega) fun Y => by
    have hZ : haarCE k 0 Unit (Y - haarCE k 0 Unit Y) = 0 := by rw [map_sub, hE.idem, sub_self]
    have e : chanList k 0 Unit (chainLayer n 0) (chanList k 0 Unit (chainLayer n 1) Y) - haarCE k 0 Unit Y =
        chanList k 0 Unit (chainLayer n 0) (chanList k 0 Unit (chainLayer n 1) (Y - haarCE k 0 Unit Y)) := by
      rw [map_sub, map_sub, chanList_haarCE, chanList_haarCE]
    rw [e]
    exact (h _ hZ).trans (mul_le_mul_of_nonneg_left (hsN_sub_map_le hE Y) (sq_nonneg c))
  have h1 := PathGap.sharpTheorem q k n hq hk hn _ (PathGap.pathGapAt_of_brickworkBound hc hB)
  have e : twoCopyRate q n = 2 * PathGap.overlap q * Real.cos (Real.pi / n) := by
    unfold twoCopyRate PathGap.overlap
    rw [mul_div_assoc]
  rw [e]
  linarith only [h1]

/-- **The lower bound.** If `‖M Y - E Y‖ ≤ c ‖Y‖` for one period of brickwork on `k ≥ 2` copies, then
`2q/(q² + 1) · cos(π/n) ≤ c`. -/
theorem twoCopyRate_le_of_chainBrickwork (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : 2 ≤ k) (s : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ Y : Matrix (PReg n q k 0 × Unit) (PReg n q k 0 × Unit) ℂ,
      hsN (chanList k 0 Unit (chainBrickwork n s 2) Y - haarCE k 0 Unit Y) ≤ c ^ 2 * hsN Y) :
    twoCopyRate q n ≤ c := by
  have h0 : ∀ Y : Matrix (PReg n q k 0 × Unit) (PReg n q k 0 × Unit) ℂ, haarCE k 0 Unit Y = 0 →
      hsN (chanList k 0 Unit (chainLayer n ((s + 1) % 2)) (chanList k 0 Unit (chainLayer n (s % 2)) Y)) ≤
        c ^ 2 * hsN Y := fun Y hY => by
    have h1 := h Y
    rw [hY, sub_zero, chainBrickwork_succ n s 1, chanList_append, chainBrickwork_succ n s 0, chanList_append] at h1
    exact h1
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs
  · rw [hs, show (s + 1) % 2 = 1 by omega] at h0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc' : 0 < c + ε := add_pos_of_nonneg_of_pos hc hε
    refine twoCopyRate_le_of_chainLayers hq hn hk hc'.le fun Y hY =>
      hsN_two_lists_swap_le (pairwise_chainLayer n 1) (pairwise_chainLayer n 0) hc' (fun Z hZ => (h0 Z hZ).trans ?_) hY
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc (le_add_of_nonneg_right hε.le) 2) (hsN_nonneg Z)
  · rw [hs, show (s + 1) % 2 = 0 by omega] at h0
    exact twoCopyRate_le_of_chainLayers hq hn hk hc h0

/-- The lower bound in the form of the statement. -/
theorem twoCopyRate_le_of_sqNorm (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : 2 ≤ k) (s : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ X : Matrix ((Fin k → Reg n q) × Unit) ((Fin k → Reg n q) × Unit) ℂ,
      sqNorm (moment (circuitLaw q (chainBrickwork n s 2).get) k X - moment (haar (Reg n q)) k X) ≤
        c ^ 2 * sqNorm X) : twoCopyRate q n ≤ c := by
  refine twoCopyRate_le_of_chainBrickwork hq hn hk s hc fun Y => ?_
  have h1 := h (Y.submatrix (fwdEquiv n q k Unit) (fwdEquiv n q k Unit))
  rw [sqNorm_moment_sub_eq, List.ofFn_get] at h1
  exact h1.trans_eq (congrArg (c ^ 2 * ·) (hsN_submatrix_relabel _ _))

/-! ## The theorems -/

/-- **The norm for one period of brickwork on two copies**: the proof of `BrickworkTwoCopyNorm`. -/
theorem brickworkTwoCopyNorm : BrickworkTwoCopyNorm := fun q n s hq hn =>
  ⟨⟨twoCopyRate_nonneg hn, fun X => twoCopyWindowProductGap q n _ 1 _ hq hn
    ((hasWindows_get_iff _ _ _).2 (hasWindowsL_chainBrickwork hn 1 s)) Unit X⟩,
    fun _ hc => twoCopyRate_le_of_sqNorm hq hn le_rfl s hc.1 hc.2⟩

/-- **One-dimensional brickwork is extremal for two copies**: the proof of `BrickworkExtremalTwoCopies`. -/
theorem brickworkExtremalTwoCopies : BrickworkExtremalTwoCopies := fun q n s _ hq hn hc h L S hS R _ _ X =>
  (twoCopyWindowGap q n L S hq hn hS R X).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (twoCopyRate_nonneg hn) (twoCopyRate_le_of_sqNorm hq hn le_rfl s hc h) 2) (hsN_nonneg X))

end StrongKDesign

end

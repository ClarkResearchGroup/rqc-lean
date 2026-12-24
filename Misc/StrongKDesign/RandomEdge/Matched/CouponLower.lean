import StrongKDesign.RandomEdge.Matched.CouponLower
import StrongKDesign.RandomEdge.Exp.Graph
import StrongKDesign.Sanity
import StrongKDesign.WeakLower.Test

/-!
# Coupon-collector lower bound for random edges at constant error: superseded part

Declarations moved from `Designs/Lift/StrongKDesign/RandomEdge/Matched/CouponLower.lean`; what the main line still uses is there.

## Main declarations

* `couponLower_all`: `T ≥ (n / 32) (log n − 7)` on every graph with an edge.
* `sum_outS`
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.Coupon

open StrongDesign StrongKDesign.WeakLower

variable {n q : ℕ}

/-! ## The test -/

section Quantum

variable [NeZero q]

/-! ## Correlations of the centred indicators -/

theorem sum_outS {L : ℕ} (S : Fin L → Edge n) : ∑ x, outS (q := q) S x = 1 := by
  have h := sum_phi_outS (q := q) (∅ : Finset (Fin n)) L S
  simpa [phi, Miss] using h

end Quantum

/-! ## The lower bound -/

section Lower

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- On every graph with an edge, `T ≥ (n / 32) (log n − 7)`. -/
theorem couponLower_all (hq : 2 ≤ q) {T : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : ParErrLe (iidLawW n q (reW G) T) 1 0 ε) (hEn : 0 < reE G) :
    (n : ℝ) / 32 * (Real.log n - 7) ≤ T := by
  have hE : (0 : ℝ) < reE G := Nat.cast_pos.2 hEn
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hw := reW_nonneg G
  have hw1 := sum_reW hEn
  set dg : Fin n → ℝ := fun v => ((Finset.univ.filter fun u => G.Adj v u).card : ℝ) with hdg
  set d : ℝ := 4 * reE G / n with hd
  have hdpos : 0 < d := by positivity
  set F := Finset.univ.filter fun v => dg v ≤ d with hF
  have hsum : ∑ v, dg v = 2 * reE G := by
    have h1 : ∑ v, (Finset.univ.filter fun u => G.Adj v u).card = 2 * reE G := by
      rw [← reCard_filter_adj, ← Finset.card_sigma]
      refine Finset.card_bij' (fun x hx => ⟨(x.1, x.2), ?_⟩) (fun e _ => ⟨e.1.1, e.1.2⟩) ?_ ?_ ?_ ?_
      · exact (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).2.ne
      · intro x hx
        simpa using hx
      · intro e he
        simpa using he
      · intro x hx; rfl
      · intro e he; rfl
    simp only [hdg]
    exact_mod_cast h1
  have hFc : (n : ℝ) / 2 ≤ F.card := by
    have h1 : ((Finset.univ.filter fun v => ¬ dg v ≤ d).card : ℝ) * d ≤ 2 * reE G := by
      rw [← hsum, ← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum _ dg _ fun v hv => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => Nat.cast_nonneg _)
      exact (not_le.1 (Finset.mem_filter.1 hv).2).le
    have h2 : (F.card : ℝ) + ((Finset.univ.filter fun v => ¬ dg v ≤ d).card : ℝ) = n := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) fun v => dg v ≤ d
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have h3 : ((Finset.univ.filter fun v => ¬ dg v ≤ d).card : ℝ) ≤ n / 2 := by
      have h4 : 2 * (reE G : ℝ) = n / 2 * d := by rw [hd]; field_simp; norm_num
      rw [h4] at h1
      exact le_of_mul_le_mul_right h1 hdpos
    linarith
  have hmain := couponLower hq hε h hdpos.le F fun v hv => (Finset.mem_filter.1 hv).2
  have hcoef : (reE G : ℝ) / (8 * d) = n / 32 := by rw [hd]; field_simp; norm_num
  rw [hcoef] at hmain
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hmain
  have h5 : Real.log ((n : ℝ) / 2) ≤ Real.log F.card := Real.log_le_log (by positivity) hFc
  rw [Real.log_div hn'.ne' two_ne_zero] at h5
  linarith [Real.log_two_lt_d9]

end Lower

end StrongKDesign.Coupon

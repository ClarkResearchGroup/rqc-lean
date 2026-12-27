import Designs.Operational.TwoQuery
import Designs.Strong.Additive.SecondMoments.Architectures
import Misc.Designs.Sharpenings.SlowestGraph.Fill

/-!
# Strong 2-designs on every connected graph

* `strongAddLowDegree`: the theorem `StrongAddLowDegree`, from `notAbs_le_exp` and the influence and connectivity
  criteria.
* `isStrongDesign_of_cube_le`: `(1 + δ) (2/27) n³ / wallSpeed q` gates suffice on every connected graph.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraph

open StrongKDesign (reE reW)
open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-- For large `x`, a time `δ x` exceeds `18 log (x / ε)`. -/
private theorem same_direction_count {δ ε x : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hx : 648 / (δ ^ 2 * ε) ≤ x) :
    18 * Real.log (x / ε) ≤ δ * x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy : 0 ≤ δ * x / 18 := by positivity
  have h1 : 648 ≤ x * (δ ^ 2 * ε) := (div_le_iff₀ (by positivity)).1 hx
  have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have h2 := Real.pow_div_factorial_le_exp (δ * x / 18) hy 2
  rw [hf] at h2
  have h3 : x * 648 ≤ x * (x * (δ ^ 2 * ε)) := mul_le_mul_of_nonneg_left h1 hx0.le
  have h4 : x / ε ≤ (δ * x / 18) ^ 2 / 2 := by
    rw [div_le_iff₀ hε]
    have e : (δ * x / 18) ^ 2 / 2 * ε = x * (x * (δ ^ 2 * ε)) / 648 := by ring
    rw [e]
    linarith only [h3]
  have h5 : Real.log (x / ε) ≤ δ * x / 18 := (Real.log_le_iff_le_exp (div_pos hx0 hε)).2 (h4.trans h2)
  linarith only [h5]

/-- For large `x`, the bound for opposite directions is at most `ε`. -/
private theorem opposite_direction_bound {c ε x : ℝ} (hc : 0 < c) (hε : 0 < ε) (hx : 10 / (ε * c ^ 3) ≤ x) :
    5 / 3 * ((x - 1) * (x * Real.exp (-(c * x)))) ≤ ε := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 : 10 ≤ x * (ε * c ^ 3) := (div_le_iff₀ (by positivity)).1 hx
  have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  have h2 := Real.pow_div_factorial_le_exp (c * x) (by positivity) 3
  rw [hf] at h2
  have h3 : 5 / 3 * x ^ 2 ≤ ε * Real.exp (c * x) := by
    have a : ε * ((c * x) ^ 3 / 6) ≤ ε * Real.exp (c * x) := mul_le_mul_of_nonneg_left h2 hε.le
    have b : x ^ 2 * 10 ≤ x ^ 2 * (x * (ε * c ^ 3)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg x)
    have e : ε * ((c * x) ^ 3 / 6) = x ^ 2 * (x * (ε * c ^ 3)) / 6 := by ring
    rw [e] at a
    linarith only [a, b]
  have h4 : Real.exp (c * x) * Real.exp (-(c * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he : 0 ≤ Real.exp (-(c * x)) := (Real.exp_pos _).le
  have hp : 0 ≤ x * Real.exp (-(c * x)) := mul_nonneg hx0.le he
  calc 5 / 3 * ((x - 1) * (x * Real.exp (-(c * x))))
      = 5 / 3 * x ^ 2 * Real.exp (-(c * x)) - 5 / 3 * (x * Real.exp (-(c * x))) := by ring
    _ ≤ 5 / 3 * x ^ 2 * Real.exp (-(c * x)) := by linarith only [hp]
    _ ≤ ε * Real.exp (c * x) * Real.exp (-(c * x)) := mul_le_mul_of_nonneg_right h3 he
    _ = ε := by rw [mul_assoc, h4, mul_one]

private theorem wallSpeed_pos_le_one {q : ℕ} (hq : 2 ≤ q) : 0 < wallSpeed q ∧ wallSpeed q ≤ 1 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  have h1 : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by nlinarith only [hq']
  unfold wallSpeed
  exact ⟨div_pos h1 h0, (div_le_one h0).2 (by linarith only)⟩

theorem strongAddLowDegree : StrongAddLowDegree := by
  intro q ε δ hq hε hδ
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hv0, -⟩ := wallSpeed_pos_le_one hq
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = min ε 1 := ⟨_, rfl⟩
  have hε0 : 0 < ε' := by
    rw [hε']
    exact lt_min hε one_pos
  have hεε : ε' ≤ ε := by
    rw [hε']
    exact min_le_left _ _
  have hε1 : ε' ≤ 1 := by
    rw [hε']
    exact min_le_right _ _
  obtain ⟨c, hc, n₀, hfill⟩ := notAbs_le_exp hq hδ
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (648 / (δ ^ 2 * ε'))
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (10 / (ε' * c ^ 3))
  refine ⟨max (max n₀ 2) (max n₁ n₂), fun n hnn G _ hG T hT => ?_⟩
  have hnn₀ : n₀ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hnn
  have hn : 2 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hnn
  have hnn₁ : n₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hnn
  have hnn₂ : n₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hnn
  have hx₁ : 648 / (δ ^ 2 * ε') ≤ (n : ℝ) := hn₁.trans (by exact_mod_cast hnn₁)
  have hx₂ : 10 / (ε' * c ^ 3) ≤ (n : ℝ) := hn₂.trans (by exact_mod_cast hnn₂)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hconn : G.IsEdgeConnected 1 := SimpleGraph.isEdgeConnected_one.2 hG.preconnected
  obtain ⟨hE, hcut⟩ := TwoDesign.edgeConnected_cutW hn le_rfl hconn
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have h0 := StrongKDesign.reW_nonneg G
  have h1 := StrongKDesign.sum_reW hE
  refine (ApproxDesign.isStrongDesign_randomEdgeLaw_iff h0 h1 T 2 ε).2 ?_
  refine (StrongKDesign.sErrLe_iidLawW_two_iff (q := q) h0 h1).2 fun Q₁ Q₂ α _ _ x => ?_
  refine le_trans ?_ hεε
  by_cases hQ : Q₁.forward = Q₂.forward
  · -- two queries in the same direction: the connectivity criterion
    have hc1 : (0 : ℝ) < 1 / (reE G : ℝ) := div_pos one_pos hEr
    refine Boundary.same_le hq hn (reW G) h0 h1 hc1 (fun A hA => ?_) hε0 hε1 T ?_ Q₁ Q₂ hQ x
    · have h := hcut A hA
      rwa [Nat.cast_one] at h
    · have e : (18 : ℝ) / (1 / (reE G : ℝ)) = 18 * (reE G : ℝ) := by rw [one_div, div_inv_eq_mul]
      have ha : 0 ≤ ((lowDegree G (δ * n)).card : ℝ) / wallSpeed q * (reE G : ℝ) :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) hv0.le) hEr.le
      have hb : δ * n * (reE G : ℝ) ≤ T := by
        rw [add_mul] at hT
        linarith only [hT, ha]
      rw [e]
      calc 18 * (reE G : ℝ) * Real.log (n / ε') = 18 * Real.log (n / ε') * (reE G : ℝ) := by ring
        _ ≤ δ * n * (reE G : ℝ) := mul_le_mul_of_nonneg_right (same_direction_count hδ hε0 hx₁) hEr.le
        _ ≤ T := hb
  · -- opposite directions: the influence criterion
    rw [Boundary.annAdvantage_eq_concat (reW G) h0 h1]
    refine (RandomSchedule.advantage_mixed_le_voter hq hn _ Q₁ Q₂ hQ x).trans ?_
    refine le_trans ?_ (opposite_direction_bound hc hε0 hx₂)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith only [hn'])) (by norm_num)
    refine (Finset.sum_le_sum (g := fun _ => Real.exp (-(c * n))) fun y _ => ?_).trans_eq ?_
    · rw [Boundary.mean_ex_edgeBlock h0 h1]
      exact hfill n hnn₀ G hG {y} T hT
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The number of gates of `StrongAddLowDegree` is at most `(1 + δ) (2/27) N³ / v`, with `L` for the number of sites of
low degree, `E` for the number of edges and `N` for the number of sites. -/
private theorem cube_bound {L E N v δ : ℝ} (hL0 : 0 ≤ L) (hLN : L ≤ N) (hE0 : 0 ≤ E) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hδ : 0 < δ) (h1 : 2 * E ≤ (N - L) ^ 2 + 2 * L * (δ / 27 * N)) (h2 : 2 * E ≤ N ^ 2) :
    (L / v + δ / 27 * N) * E ≤ (1 + δ) * (2 / 27) * N ^ 3 / v := by
  have hN0 : 0 ≤ N := hL0.trans hLN
  obtain ⟨m, hm⟩ : ∃ m, m = L / v := ⟨_, rfl⟩
  have hz : m * v = L := by rw [hm, div_mul_cancel₀ _ hv0.ne']
  have e : (m + δ / 27 * N) * E * v = m * v * E + v * (δ / 27 * (N * E)) := by ring
  rw [← hm, le_div_iff₀ hv0, e, hz]
  have a : 2 * E * L ≤ ((N - L) ^ 2 + 2 * L * (δ / 27 * N)) * L := mul_le_mul_of_nonneg_right h1 hL0
  have b : (N - L) ^ 2 * L ≤ 4 / 27 * N ^ 3 := sq_mul_le hL0 hLN
  have c : δ * (L ^ 2 * N) ≤ δ * (N ^ 2 * N) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0 hLN 2) hN0) hδ.le
  have d : δ * N * (2 * E) ≤ δ * N * N ^ 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hδ.le hN0)
  have f : v * (δ / 27 * (N * E)) ≤ δ / 27 * (N * E) := mul_le_of_le_one_left (by positivity) hv1
  have g : 0 ≤ δ * N ^ 3 := by positivity
  have a' : 2 * E * L ≤ (N - L) ^ 2 * L + 2 / 27 * (δ * (L ^ 2 * N)) := a.trans_eq (by ring)
  have c' : δ * (L ^ 2 * N) ≤ δ * N ^ 3 := c.trans_eq (by ring)
  have d' : 2 * (δ * (N * E)) ≤ δ * N ^ 3 := by
    have e1 : δ * N * (2 * E) = 2 * (δ * (N * E)) := by ring
    have e2 : δ * N * N ^ 2 = δ * N ^ 3 := by ring
    rwa [e1, e2] at d
  have r : (1 + δ) * (2 / 27) * N ^ 3 = 2 / 27 * N ^ 3 + 2 / 27 * (δ * N ^ 3) := by ring
  have f' : v * (δ / 27 * (N * E)) ≤ 1 / 27 * (δ * (N * E)) := f.trans_eq (by ring)
  rw [r]
  linarith only [a', b, c', d', f', g]

theorem isStrongDesign_of_cube_le {q : ℕ} (hq : 2 ≤ q) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ T : ℕ,
      (1 + δ) * (2 / 27) * (n : ℝ) ^ 3 / wallSpeed q ≤ T → IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε := by
  have hδ' : 0 < δ / 27 := div_pos hδ (by norm_num)
  obtain ⟨hv0, hv1⟩ := wallSpeed_pos_le_one hq
  obtain ⟨n₀, h₀⟩ := strongAddLowDegree q ε (δ / 27) hq hε hδ'
  refine ⟨n₀, fun n hn G _ hG T hT => h₀ n hn G hG T (le_trans ?_ hT)⟩
  have hd : 0 ≤ δ / 27 * (n : ℝ) := mul_nonneg hδ'.le (Nat.cast_nonneg n)
  have hcard : (lowDegree G (δ / 27 * n)).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  exact cube_bound (Nat.cast_nonneg _) (by exact_mod_cast hcard) (Nat.cast_nonneg _) hv0 hv1 hδ
    (two_mul_reE_le G hd) (two_mul_reE_le_sq G)

end StrongDesign.SlowestGraph

end

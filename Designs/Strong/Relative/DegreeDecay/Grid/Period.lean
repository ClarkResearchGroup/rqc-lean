import Designs.Strong.Relative.DegreeDecay.Grid.Axis
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Two layers in every direction of the grid

`axisSeq E q t c X m` is the operator `X` after two layers in each of the directions `0, …, m - 1`. For traceless `X` the
operator after all `D` directions is small.

## Proof

Let `x m` be the operator after `m` directions, `Λ m` the product of the projections of the lines in direction `m` and
`F m` that of the `m`-flats, for one row copy `r`. By `sum_hsRe_sub_linesP_le` one can choose `r` such that
`∑ m, ‖x (m+1) - Λ m x (m+1)‖² ≤ (K / t) ‖X‖²`. The averages in direction `m` commute with `Λ m` and with `F (m+1)`, and
`Λ m (F m) ≈ F (m+1)`. So `x (m+1)` is close to its image under `F (m+1)`, by induction on `m`. For `m + 1 = D` this image
is `0`.

## Main results

* `norm_sub_le_of_axes`: the induction, in a normed space;
* `norm_axisSeq_le`: the resulting bound;
* **`exists_axisSeq_bound`**: it is at most `C' (1 + t)^(-c')` if the side `L` is at least a multiple of `1 + log k`, `t ≤ k`.
-/

open Matrix

noncomputable section

namespace StrongKDesign.GridDecay

open StrongDesign hiding Experiment embedGate
open Rqc hiding Reg UG embedGate
open Rqc.Weingarten
open PathGap (Op overlap)

/-! ## The induction over the directions -/

theorem norm_sub_le_of_axes {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {D : ℕ} (hD : 0 < D)
    {A Λ : Fin D → V →L[ℂ] V} {F : ℕ → V →L[ℂ] V} {x : ℕ → V} {δ : ℕ → ℝ} {η : ℝ}
    (hx : ∀ m : Fin D, x (m.1 + 1) = A m (x m.1)) (hA : ∀ m, ‖A m‖ ≤ 1) (hΛ : ∀ m, ‖Λ m‖ ≤ 1) (h1 : F 1 = Λ ⟨0, hD⟩)
    (hcΛ : ∀ m, Commute (A m) (Λ m)) (hcF : ∀ m : Fin D, Commute (A m) (F (m.1 + 1)))
    (hF : ∀ m : Fin D, 1 ≤ m.1 → ‖Λ m * F m.1 - F (m.1 + 1)‖ ≤ η)
    (hδ : ∀ m : Fin D, ‖x (m.1 + 1) - Λ m (x (m.1 + 1))‖ ≤ δ m.1) (hx0 : ∀ m, m ≤ D → ‖x m‖ ≤ ‖x 0‖) (M : ℕ) (hM : M < D) :
    ‖x (M + 1) - F (M + 1) (x (M + 1))‖ ≤ ∑ m ∈ Finset.range (M + 1), δ m + M * (η * ‖x 0‖) := by
  induction M with
  | zero =>
    rw [Finset.sum_range_one, Nat.cast_zero, zero_mul, add_zero, Nat.zero_add, h1]
    exact hδ ⟨0, hD⟩
  | succ M ih =>
    have ih := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m : Fin D, m = ⟨M + 1, hM⟩ := ⟨_, rfl⟩
    have hmv : m.1 = M + 1 := by rw [hm]
    have h2 := hx m
    have h3 := hδ m
    have h4 := hF m (by omega)
    have h5 := hcF m
    rw [hmv] at h2 h3 h4 h5
    have e1 : Λ m (x (M + 1 + 1)) - F (M + 1 + 1) (x (M + 1 + 1)) =
        A m (Λ m (x (M + 1)) - F (M + 1 + 1) (x (M + 1))) := by
      have e2 : Λ m (A m (x (M + 1))) = A m (Λ m (x (M + 1))) :=
        (congrArg (fun T : V →L[ℂ] V => T (x (M + 1))) (hcΛ m).eq).symm
      have e3 : F (M + 1 + 1) (A m (x (M + 1))) = A m (F (M + 1 + 1) (x (M + 1))) :=
        (congrArg (fun T : V →L[ℂ] V => T (x (M + 1))) h5.eq).symm
      rw [h2, e2, e3, map_sub]
    have e4 : Λ m (x (M + 1)) - F (M + 1 + 1) (x (M + 1)) =
        Λ m (x (M + 1) - F (M + 1) (x (M + 1))) + (Λ m * F (M + 1) - F (M + 1 + 1)) (x (M + 1)) := by
      have e5 : (Λ m * F (M + 1) - F (M + 1 + 1)) (x (M + 1)) =
          Λ m (F (M + 1) (x (M + 1))) - F (M + 1 + 1) (x (M + 1)) := rfl
      rw [e5, map_sub]
      abel
    have hη : 0 ≤ η := (norm_nonneg _).trans h4
    have h6 : ‖Λ m (x (M + 1 + 1)) - F (M + 1 + 1) (x (M + 1 + 1))‖ ≤
        ‖x (M + 1) - F (M + 1) (x (M + 1))‖ + η * ‖x 0‖ := by
      rw [e1]
      refine ((A m).le_of_opNorm_le (hA m) _).trans ?_
      rw [one_mul, e4]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((Λ m).le_of_opNorm_le (hΛ m) _).trans_eq (one_mul _)
      · exact (ContinuousLinearMap.le_of_opNorm_le _ h4 _).trans (mul_le_mul_of_nonneg_left (hx0 _ (by omega)) hη)
    have e6 : x (M + 1 + 1) - F (M + 1 + 1) (x (M + 1 + 1)) = (x (M + 1 + 1) - Λ m (x (M + 1 + 1))) +
        (Λ m (x (M + 1 + 1)) - F (M + 1 + 1) (x (M + 1 + 1))) := by abel
    have h7 := norm_add_le (x (M + 1 + 1) - Λ m (x (M + 1 + 1)))
      (Λ m (x (M + 1 + 1)) - F (M + 1 + 1) (x (M + 1 + 1)))
    rw [← e6] at h7
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith only [ih, h3, h6, h7]

/-! ## The sequence of the averages -/

section Seq

variable {n D L : ℕ} (E : Fin n ≃ (Fin D → Fin L)) (q t : ℕ)

/-- The operator `X` after two layers in each of the directions `0, …, m - 1`. In direction `i` the layer of parity `c i`
comes first. -/
def axisSeq (c : ℕ → ℕ) (X : Op n q t) : ℕ → Op n q t
  | 0 => X
  | m + 1 => if h : m < D then axisA E q t ⟨m, h⟩ (c m) (axisSeq c X m) else axisSeq c X m

variable {E q t}

theorem axisSeq_succ (c : ℕ → ℕ) (X : Op n q t) (m : Fin D) :
    axisSeq E q t c X (m.1 + 1) = axisA E q t m (c m.1) (axisSeq E q t c X m.1) := by
  rw [axisSeq, dite_eq_left m.2]

theorem norm_axisA_le (m : Fin D) (c : ℕ) : ‖hsCLM (axisA E q t m c)‖ ≤ 1 :=
  norm_hsCLM_le zero_le_one fun X => by
    rw [one_pow, one_mul]
    exact hsRe_axisA_le m c X

theorem norm_vecE_axisSeq_le (c : ℕ → ℕ) (X : Op n q t) (m : ℕ) (hm : m ≤ D) :
    ‖vecE (axisSeq E q t c X m)‖ ≤ ‖vecE X‖ := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [axisSeq_succ c X ⟨m, hm⟩, ← hsCLM_vecE]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (norm_axisA_le _ _) _).trans ((one_mul _).trans_le (ih (by omega)))

/-- **Two layers in every direction**, on traceless operators on `t ≥ 1` copies. -/
theorem norm_axisSeq_le {C c₀ : ℝ} (hq : 2 ≤ q) (hC : 0 ≤ C) (h : BrickworkDegreeDecay q C c₀) (hc : 2 * c₀ ≤ 1)
    (hD : 0 < D) (hL : 2 ≤ L) (ht1 : 1 ≤ t) (ht : t ^ 2 ≤ q ^ L) (ht5 : 5 * (t : ℝ) ≤ (6 / 5) ^ L)
    (hsmall : (L : ℝ) * (t * (9 / 10) ^ L) ≤ 1) (c : ℕ → ℕ) {X : Op n q t} (hX : IsTraceless X) :
    ‖vecE (axisSeq E q t c X D)‖ ≤
      (Real.sqrt (D * lineConst q C c₀ t / t) + D * (n * (5 * (L * t ^ 2 * (9 / 10) ^ L)))) * ‖vecE X‖ := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have hK := lineConst_nonneg hq C c₀ t
  have : Nonempty (Fin t) := ⟨⟨0, ht1⟩⟩
  have : Nonempty (Fin n) := ⟨E.symm fun _ => ⟨0, by omega⟩⟩
  let x : ℕ → EuclideanSpace ℂ ((Fin t → Reg n q) × (Fin t → Reg n q)) := fun m => vecE (axisSeq E q t c X m)
  let δ : Fin t → ℕ → ℝ := fun r m => if h : m < D then ‖x (m + 1) - linesP E q r ⟨m, h⟩ (x (m + 1))‖ else 0
  have hδ : ∀ r (m : Fin D), δ r m.1 = ‖x (m.1 + 1) - linesP E q r m (x (m.1 + 1))‖ := fun r m => dite_eq_left m.2
  -- the sum over the row copies and the directions
  have h1 : ∑ r, ∑ m ∈ Finset.range D, δ r m ^ 2 ≤ lineConst q C c₀ t * ‖x 0‖ ^ 2 := by
    rw [Finset.sum_comm]
    have h2 : ∀ m ∈ Finset.range D, ∑ r, δ r m ^ 2 ≤
        lineConst q C c₀ t * (‖x m‖ ^ 2 - ‖x (m + 1)‖ ^ 2) := fun m hm => by
      have h3 := sum_hsRe_sub_linesP_le hq hC h hc hL ht (E := E) ⟨m, Finset.mem_range.1 hm⟩ (c m)
        (axisSeq E q t c X m)
      rw [← axisSeq_succ c X ⟨m, Finset.mem_range.1 hm⟩] at h3
      refine le_trans (Finset.sum_le_sum fun r _ => ?_) h3
      exact (congrArg (· ^ 2) (hδ r ⟨m, Finset.mem_range.1 hm⟩)).le
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun m => ‖x m‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hK
  obtain ⟨r, -, hr⟩ : ∃ r ∈ (Finset.univ : Finset (Fin t)), ∑ m ∈ Finset.range D, δ r m ^ 2 ≤
      lineConst q C c₀ t * ‖x 0‖ ^ 2 / t := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty (h1.trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- the sum over the directions for this row copy
  have h4 : ∑ m ∈ Finset.range D, δ r m ≤ Real.sqrt (D * lineConst q C c₀ t / t) * ‖x 0‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h5 := sq_sum_le_card_mul_sum_sq (s := Finset.range D) (f := δ r)
    rw [Finset.card_range] at h5
    refine h5.trans ((mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg D)).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg D) hK) ht0.le)]
    ring
  have hη : (0 : ℝ) ≤ n * (5 * (L * t ^ 2 * (9 / 10) ^ L)) := by positivity
  have hflat : ∀ m : Fin D, Commute (hsCLM (axisA E q t m (c m.1))) (flatsP E q r (m.1 + 1)) := fun m =>
    commute_list_map_prod fun B hB => commute_rowP_axisA (fun k l h => flat_edge hB h) _ r
  have hline : ∀ m : Fin D, Commute (hsCLM (axisA E q t m (c m.1))) (linesP E q r m) := fun m =>
    commute_list_map_prod fun B hB => commute_rowP_axisA (fun k l h => line_edge hB h) _ r
  have h6 := norm_sub_le_of_axes hD (A := fun m => hsCLM (axisA E q t m (c m.1))) (Λ := linesP E q r) (F := flatsP E q r)
    (x := x) (δ := δ r) (η := n * (5 * (L * t ^ 2 * (9 / 10) ^ L)))
    (fun m => by
      change vecE (axisSeq E q t c X (m.1 + 1)) = hsCLM (axisA E q t m (c m.1)) (vecE (axisSeq E q t c X m.1))
      rw [hsCLM_vecE, axisSeq_succ])
    (fun m => norm_axisA_le m _) (fun m => norm_prod_map_rowP_le q r _) (flatsP_one E q r hD) hline hflat
    (fun m hm => norm_linesP_mul_flatsP_sub_le E q r hq (by omega) ht5 hsmall hm) (fun m => (hδ r m).ge)
    (fun m hm => norm_vecE_axisSeq_le c X m hm) (D - 1) (by omega)
  have hD1 : D - 1 + 1 = D := by omega
  have hXD : IsTraceless (axisSeq E q t c X D) := by
    have h7 : ∀ m, IsTraceless (axisSeq E q t c X m) := fun m => by
      induction m with
      | zero => exact hX
      | succ m ih =>
        by_cases hm : m < D
        · rw [axisSeq_succ c X ⟨m, hm⟩]
          exact isTraceless_axisA ih
        · rw [axisSeq, dite_eq_right hm]
          exact ih
    exact h7 D
  rw [hD1] at h6
  have h8 : flatsP E q r D (x D) = 0 := flatsP_top_of_isTraceless E q r hXD
  rw [h8, sub_zero] at h6
  have h9 : ((D - 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.sub_le D 1
  have h10 := mul_le_mul_of_nonneg_right h9 (mul_nonneg hη (norm_nonneg (x 0)))
  change ‖x D‖ ≤ (_ + _) * ‖x 0‖
  rw [add_mul, mul_assoc (D : ℝ)]
  linarith only [h4, h6, h10]

end Seq

/-! ## The size of the bound -/

/-- `5 k³ ≤ (19/18)^L` if `L ≥ K (1 + log k)` and `K log (19/18) ≥ 3`. -/
theorem five_mul_cube_le {k L : ℕ} {K : ℝ} (hk : 1 ≤ k) (hK : 3 ≤ K * Real.log (19 / 18))
    (hL : K * (1 + Real.log k) ≤ L) : 5 * (k : ℝ) ^ 3 ≤ (19 / 18) ^ L := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have hlog' : 0 ≤ Real.log (19 / 18) := Real.log_nonneg (by norm_num)
  have h5 : (5 : ℝ) ≤ Real.exp 3 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [this]
  have h1 : 3 * (1 + Real.log k) ≤ L * Real.log (19 / 18) := by
    have h2 := mul_le_mul_of_nonneg_right hK (by linarith only [hlog] : 0 ≤ 1 + Real.log k)
    have h3 := mul_le_mul_of_nonneg_right hL hlog'
    linarith only [h2, h3]
  have h4 : Real.exp (3 * (1 + Real.log k)) = Real.exp 3 * (k : ℝ) ^ 3 := by
    rw [mul_add, mul_one, Real.exp_add]
    congr 1
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hk0]
  calc 5 * (k : ℝ) ^ 3 ≤ Real.exp 3 * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = Real.exp (3 * (1 + Real.log k)) := h4.symm
    _ ≤ Real.exp (L * Real.log (19 / 18)) := Real.exp_le_exp.2 h1
    _ = (19 / 18) ^ L := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- `K / t ≤ B (1 + t)^(-2 c)` for `K = lineConst q C c t` and `t ≥ 1`. -/
theorem lineConst_div_le {q t : ℕ} {C c : ℝ} (hq : 2 ≤ q) (hc : 2 * c ≤ 1) (ht1 : 1 ≤ t) :
    lineConst q C c t / t ≤ (4 * C ^ 2 + 4) / (1 - (2 * overlap q) ^ 2) * ((1 + (t : ℝ)) ^ (-c)) ^ 2 := by
  have hg : 0 < 1 - (2 * overlap q) ^ 2 := sub_pos.2 (sq_two_overlap_lt_one hq)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have ht0 : (0 : ℝ) < t := by linarith only [ht']
  have h1t : (0 : ℝ) < 1 + t := by linarith only [ht0]
  obtain ⟨y, hy⟩ : ∃ y, y = (1 + (t : ℝ)) ^ (1 - 2 * c) := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := hy ▸ Real.one_le_rpow (by linarith only [ht0]) (by linarith only [hc])
  have e1 : ((1 + (t : ℝ)) ^ (-c)) ^ 2 = y / (1 + t) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul h1t.le, Real.rpow_sub h1t, Real.rpow_one, div_div_cancel_left' h1t.ne',
      ← Real.rpow_neg h1t.le]
    congr 1
    push_cast
    ring
  have h2 : casConst C c t / 2 + 2 ≤ (2 * C ^ 2 + 2) * y := by
    rw [casConst, ← hy]
    nlinarith only [hy1]
  have h3 : 1 / (t : ℝ) ≤ 2 / (1 + t) := by
    rw [div_le_div_iff₀ ht0 h1t]
    linarith only [ht']
  rw [e1, lineConst]
  calc (casConst C c t / 2 + 2) / (1 - (2 * overlap q) ^ 2) / t
      = (casConst C c t / 2 + 2) / (1 - (2 * overlap q) ^ 2) * (1 / t) := by rw [mul_one_div]
    _ ≤ (2 * C ^ 2 + 2) * y / (1 - (2 * overlap q) ^ 2) * (2 / (1 + t)) := by
        refine mul_le_mul (div_le_div_of_nonneg_right h2 hg.le) h3 (by positivity) ?_
        exact div_nonneg (mul_nonneg (by positivity) (by linarith only [hy1])) hg.le
    _ = _ := by ring

/-- **Two layers in every direction of a grid have norm at most `C' (1 + t)^(-c')` on traceless operators** on
`1 ≤ t ≤ k` copies, if the side of the grid is at least a multiple of `1 + log k`. -/
theorem exists_axisSeq_bound {q : ℕ} {C c₀ : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hdec : BrickworkDegreeDecay q C c₀)
    {D : ℕ} (hD : 0 < D) :
    ∃ K C' c' : ℝ, 0 < K ∧ 1 ≤ C' ∧ 0 < c' ∧ ∀ (L k t : ℕ), 2 ≤ L → 1 ≤ t → t ≤ k → K * (1 + Real.log k) ≤ L →
      ∀ (E : Fin (L ^ D) ≃ (Fin D → Fin L)) (c : ℕ → ℕ) (X : Op (L ^ D) q t), IsTraceless X →
        ‖vecE (axisSeq E q t c X D)‖ ≤ C' * (1 + (t : ℝ)) ^ (-c') * ‖vecE X‖ := by
  have hc' : 0 < min c₀ (1 / 2) := lt_min hc₀ (by norm_num)
  have hc2 : 2 * min c₀ (1 / 2) ≤ 1 := by linarith only [min_le_right c₀ (1 / 2)]
  generalize hcdef : min c₀ (1 / 2) = c₁ at hc' hc2
  have hdec' : BrickworkDegreeDecay q C c₁ := by
    intro n j hn hj X hX
    refine (hdec n j hn hj X hX).trans (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg X))
    have h1 : (1 + (j : ℝ)) ^ (-c₀) ≤ (1 + (j : ℝ)) ^ (-c₁) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
        (neg_le_neg (hcdef ▸ min_le_left c₀ (1 / 2)))
    exact pow_le_pow_left₀ (mul_nonneg (by linarith only [hC]) (Real.rpow_nonneg (by positivity) _))
      (mul_le_mul_of_nonneg_left h1 (by linarith only [hC])) 2
  have habs : |(19 / 20 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 habs).eventually_le_const zero_lt_one)
  obtain ⟨M, hM⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (D + 1) habs).bddAbove_range
  have hM' : ∀ L : ℕ, (L : ℝ) ^ (D + 1) * (19 / 20) ^ L ≤ M := fun L => hM ⟨L, rfl⟩
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) ^ (D + 1) * (19 / 20) ^ 1).trans (hM' 1)
  have hlog : 0 < Real.log (19 / 18) := Real.log_pos (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B, B = D * ((4 * C ^ 2 + 4) / (1 - (2 * overlap q) ^ 2)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ mul_nonneg (Nat.cast_nonneg D)
    (div_nonneg (by positivity) (sub_pos.2 (sq_two_overlap_lt_one hq)).le)
  refine ⟨N + 3 / Real.log (19 / 18), 1 + Real.sqrt B + 10 * D * M, c₁,
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) (div_pos three_pos hlog), ?_, hc', ?_⟩
  · have h1 : 0 ≤ 10 * D * M := by positivity
    linarith only [h1, Real.sqrt_nonneg B]
  intro L k t hL ht1 htk hLk E c X hX
  have hk : 1 ≤ k := ht1.trans htk
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have hNL : N ≤ L := by
    have h1 : (N : ℝ) ≤ (N + 3 / Real.log (19 / 18)) * (1 + Real.log k) := by
      have h2 : 0 ≤ 3 / Real.log (19 / 18) := (div_pos three_pos hlog).le
      have h3 : 0 ≤ (N + 3 / Real.log (19 / 18)) * Real.log k :=
        mul_nonneg (add_nonneg (Nat.cast_nonneg N) h2) hlogk
      linarith only [h2, h3]
    exact_mod_cast h1.trans hLk
  have hz : 5 * (k : ℝ) ^ 3 ≤ (19 / 18) ^ L := by
    refine five_mul_cube_le hk ?_ hLk
    rw [add_mul, div_mul_cancel₀ _ hlog.ne']
    have : 0 ≤ N * Real.log (19 / 18) := mul_nonneg (Nat.cast_nonneg N) hlog.le
    linarith only [this]
  -- the copies compared with `(19/18)^L`
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have htk' : (t : ℝ) ≤ k := by exact_mod_cast htk
  have h3 : (t : ℝ) ^ 3 ≤ k ^ 3 := pow_le_pow_left₀ (by linarith only [ht']) htk' 3
  have h13 : (t : ℝ) ≤ t ^ 3 := le_self_pow₀ ht' (by norm_num)
  have h23 : (t : ℝ) ^ 2 ≤ t ^ 3 := pow_le_pow_right₀ ht' (by norm_num)
  have ht30 : (0 : ℝ) ≤ t ^ 3 := by positivity
  have hz1 : 5 * (t : ℝ) ≤ (19 / 18) ^ L := by linarith only [hz, h3, h13]
  have hz3 : (t : ℝ) ^ 3 ≤ (19 / 18) ^ L := by linarith only [hz, h3, ht30]
  have hprod : (19 / 18 : ℝ) ^ L * (9 / 10) ^ L = (19 / 20) ^ L := by
    rw [← mul_pow]
    norm_num
  have hp : (0 : ℝ) ≤ (9 / 10) ^ L := by positivity
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : t ^ 2 ≤ q ^ L := by
    have h2 : (t : ℝ) ^ 2 ≤ (q : ℝ) ^ L := (h23.trans hz3).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [hq']) L)
    exact_mod_cast h2
  have h2 : 5 * (t : ℝ) ≤ (6 / 5) ^ L := hz1.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) L)
  have h4 : (L : ℝ) * (t * (9 / 10) ^ L) ≤ 1 := by
    have h5 := hN L hNL
    rw [pow_one, ← hprod] at h5
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hp) (Nat.cast_nonneg L)) h5
    linarith only [hz1, ht']
  refine (norm_axisSeq_le (E := E) hq (by linarith only [hC]) hdec' hc2 hD hL ht1 h1 h2 h4 c hX).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h1t : (0 : ℝ) < 1 + t := by linarith only [ht']
  obtain ⟨w, hw⟩ : ∃ w, w = (1 + (t : ℝ)) ^ (-c₁) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ Real.rpow_nonneg h1t.le _
  -- the first term
  have h5 : Real.sqrt (D * lineConst q C c₁ t / t) ≤ Real.sqrt B * w := by
    have h6 := mul_le_mul_of_nonneg_left (lineConst_div_le (C := C) hq hc2 ht1) (Nat.cast_nonneg (α := ℝ) D)
    rw [← hw, ← mul_div_assoc, ← mul_assoc, ← hB] at h6
    refine (Real.sqrt_le_sqrt h6).trans_eq ?_
    rw [Real.sqrt_mul hB0, Real.sqrt_sq hw0]
  -- the second term
  have h7 : (L : ℝ) ^ (D + 1) * (t ^ 2 * (9 / 10) ^ L) ≤ 2 * M * w := by
    have h8 : t * ((L : ℝ) ^ (D + 1) * (t ^ 2 * (9 / 10) ^ L)) ≤ M := by
      refine le_trans ?_ (hM' L)
      rw [← hprod]
      calc t * ((L : ℝ) ^ (D + 1) * (t ^ 2 * (9 / 10) ^ L)) = (L : ℝ) ^ (D + 1) * (t ^ 3 * (9 / 10) ^ L) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz3 hp) (by positivity)
    have h9 : (1 + (t : ℝ))⁻¹ ≤ w := by
      rw [hw, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [ht']) (by linarith only [hc2])
    have h10 : (L : ℝ) ^ (D + 1) * (t ^ 2 * (9 / 10) ^ L) ≤ 2 * M * (1 + (t : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ h1t]
      have h11 : 0 ≤ (L : ℝ) ^ (D + 1) * (t ^ 2 * (9 / 10) ^ L) := by positivity
      nlinarith only [h8, mul_nonneg h11 (by linarith only [ht'] : (0 : ℝ) ≤ t - 1)]
    exact h10.trans (mul_le_mul_of_nonneg_left h9 (by positivity))
  have h12 : (D : ℝ) * (((L ^ D : ℕ) : ℝ) * (5 * (L * t ^ 2 * (9 / 10) ^ L))) ≤ 10 * D * M * w := by
    have h13 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 5 * D)
    rw [Nat.cast_pow]
    calc (D : ℝ) * ((L : ℝ) ^ D * (5 * (L * t ^ 2 * (9 / 10) ^ L)))
        = 5 * D * ((L : ℝ) ^ (D + 1) * (t ^ 2 * (9 / 10) ^ L)) := by ring
      _ ≤ _ := h13.trans_eq (by ring)
  rw [← hw]
  linarith only [h5, h12, hw0]

end StrongKDesign.GridDecay

end

import Designs.Strong.Additive.SecondMoments.Matchings.TwoQuery
import Misc.Designs.Sharpenings.LabelChain.TotalVariation
import Misc.Designs.Sharpenings.MatchingsHoles.EdgeStep
import Misc.Designs.Sharpenings.MatchingsHoles.Layer
import Misc.Designs.Sharpenings.MatchingsHoles.SameLayer

/-!
# Random perfect matchings: two queries in the same direction, sharper rate

By `advantage_same_le_labelKernel` the advantage is at most the total variation distance between the rows of the
averaged label chain and the sector projection. Two label strings of equal parity are joined by at most `n/2` steps
that each change two labels. One such step is followed through the layers with the potential `1 + (S/N)⁴`, `S` the sum
of the labels at the other `N = n - 2` sites. After a layer `S/N` is close to `μ = η (1 + (S/N)²)/2` for almost every
matching, so the fourth power is bounded by a parabola around `μ` and two moments suffice. For large `n` a layer
reduces the potential by the factor `1/m`, `m = 2 - u`, `u = 2/(q² + 1)`.

## Main results

* `labelKernel_matchingSchedule`: the label chain of `T` layers is the `T`-th power of that of one layer.
* `everyTouched_matchSched`: a perfect matching touches every site.
* `quartic_le`: the inequality in the limit of large `n`, with a margin `u/48`.
* `layer_typeP_quartic`, `layerMean_typeP_quartic`: one matching, and the mean over the matchings.
* `matchingSameDirection_sharp`: the advantage is at most `(q² + 1) n / m^T`.
-/

open Matrix

noncomputable section

namespace StrongDesign

open BlockEquilibration StrongKDesign

variable {n q : ℕ}

/-! ## The label chain of the random matchings -/

theorem labelKernel_matchingBlock (g : Config n → ℝ) :
    labelKernel q (matchingBlock n) *ᵥ g = layerMean (q : ℝ) g := by
  funext x
  simp only [Matrix.mulVec, dotProduct, labelKernel_apply, layerMean, RandomSchedule.mean, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun y _ => ?_
  change 1 / (n.factorial : ℝ) * schedKernel (q : ℝ) ((matchLayer σ).map toGate) x y * g y = _
  ring

/-- The gates of a layer are disjoint, so their order does not matter. -/
theorem labelKernel_matchingBlock_rev (hq : 2 ≤ q) :
    labelKernel q (matchingBlock n).rev = labelKernel q (matchingBlock n) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have key : ∀ σ : Equiv.Perm (Fin n), schedKernel (q : ℝ) ((matchLayer σ).reverse.map toGate) =
      schedKernel (q : ℝ) ((matchLayer σ).map toGate) := fun σ => by
    have h := pairwise_gateAt σ _ (List.nodup_finRange (n / 2))
    rw [← layer_toGate] at h
    exact (schedKernel_perm hq' ((List.reverse_perm (matchLayer σ)).symm.map toGate) h).symm
  ext x y
  rw [labelKernel_apply, labelKernel_apply, RandomSchedule.mean_rev]
  exact Finset.sum_congr rfl fun σ _ => congrArg (_ * · x y) (key σ)

theorem labelKernel_matchingSchedule (T : ℕ) :
    labelKernel q (matchingSchedule n T) = labelKernel q (matchingBlock n) ^ T := by
  rw [← labelKernel_concat_replicate]
  ext x y
  exact (mean_concat_matchingBlock T fun S => schedKernel (q : ℝ) (S.map toGate) x y).symm

theorem labelKernel_matchingSchedule_rev (hq : 2 ≤ q) (T : ℕ) :
    labelKernel q (matchingSchedule n T).rev = labelKernel q (matchingBlock n) ^ T := by
  rw [← labelKernel_matchingBlock_rev hq, ← labelKernel_concat_replicate]
  ext x y
  rw [labelKernel_apply, labelKernel_apply, RandomSchedule.mean_rev]
  have h := RandomSchedule.mean_rev_concat (List.replicate T (matchingBlock n))
    fun S => schedKernel (q : ℝ) (S.map toGate) x y
  rw [List.map_replicate, List.reverse_replicate] at h
  rw [← h, RandomSchedule.mean_rev]
  exact (mean_concat_matchingBlock T fun S => schedKernel (q : ℝ) (S.reverse.map toGate) x y).symm

/-- A perfect matching touches every site. -/
theorem everyTouched_matchSched (hn : Even n) {T : ℕ} (hT : 1 ≤ T) (σ : Fin T → Equiv.Perm (Fin n)) :
    EveryTouched (matchSched σ).get := by
  intro k
  set j := (σ ⟨0, hT⟩).symm k with hj
  have hk : σ ⟨0, hT⟩ j = k := by simp [hj]
  have hmem : ∃ e ∈ matchLayer (σ ⟨0, hT⟩), e.1.1 = k ∨ e.1.2 = k := by
    refine ⟨_, List.mem_map.2 ⟨pairOf hn j, List.mem_finRange _, rfl⟩, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one j.val with h | h
    · left
      rw [← hk]
      exact congrArg _ (Fin.ext (by simp [pairOf]; omega))
    · right
      rw [← hk]
      exact congrArg _ (Fin.ext (by simp [pairOf]; omega))
  obtain ⟨e, he, h⟩ := hmem
  have he' : e ∈ matchSched σ :=
    List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨⟨0, hT⟩, rfl⟩, he⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he'
  exact ⟨i, h⟩

/-! ## The inequality for large `n` -/

/-- The discriminant of the quadratic polynomial in `z` in `quartic_le`. -/
theorem quartic_disc {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) :
    ((2 - u) * ((u * (2 - u)) + (u * (2 - u)) ^ 2 / 4 + (u * (2 - u)) ^ 3 / 16)) ^ 2 ≤
      4 * (2 - (2 - u) * (1 + (u * (2 - u)) ^ 2 / 16) - u / 12) *
        (2 - (2 - u) * (11 * (u * (2 - u)) ^ 2 / 16 + 15 * (u * (2 - u)) ^ 3 / 16)) := by
  obtain ⟨v, rfl⟩ : ∃ v, u = 2 / 5 - v := ⟨2 / 5 - u, by ring⟩
  have hv : 0 ≤ v := by linarith only [h1]
  have h3 : v ^ 3 ≤ 2 / 5 * v ^ 2 := by nlinarith only [mul_nonneg (sq_nonneg v) h0]
  have h4 : v ^ 4 ≤ 2 / 5 * v ^ 3 := by nlinarith only [mul_nonneg (pow_nonneg hv 3) h0]
  have key : 0 ≤ (98972698 / 1220703125 + 10068688784 / 732421875 * v + 2617354738 / 146484375 * v ^ 2 -
      1716968797 / 117187500 * v ^ 3 - 57649117 / 4687500 * v ^ 4) + (134039411 / 18750000 * v ^ 5 +
      3159013 / 312500 * v ^ 6 + 1605947 / 125000 * v ^ 7 + 1388177 / 100000 * v ^ 8 + 63257 / 8000 * v ^ 9 +
      4727 / 2000 * v ^ 10 + 623 / 1600 * v ^ 11 + 27 / 640 * v ^ 12 + 1 / 256 * v ^ 13) :=
    add_nonneg (by linarith only [hv, h3, h4, sq_nonneg v]) (by positivity)
  rw [← sub_nonneg]
  exact (mul_nonneg h0 key).trans_eq (by ring)

/-- **The limit of one layer.** `R = u (2 - u) = η²`, `z = (S/N)²`. -/
theorem quartic_le {u z : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (1 + u * (2 - u) * z) / 2 * (1 + (u * (2 - u)) ^ 2 * (1 + z) ^ 4 / 16) + u / 48 ≤ 1 / (2 - u) * (1 + z ^ 2) := by
  have hdisc := quartic_disc h0 h1
  have hm : 0 < 2 - u := by linarith only [h1]
  have hR0 : 0 ≤ u * (2 - u) := mul_nonneg h0 hm.le
  have hR1 : u * (2 - u) ≤ 16 / 25 := by nlinarith only [h1, h0]
  have hz2 : z ^ 2 ≤ z := by nlinarith only [hz0, hz1]
  have hz3 : z ^ 3 ≤ z ^ 2 := by nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.2 hz1)]
  have hz4 : z ^ 4 ≤ z ^ 2 := by nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.2 hz2), hz3]
  -- a quadratic polynomial in `z`
  have hquad : (1 + u * (2 - u) * z) * (1 + (u * (2 - u)) ^ 2 * (1 + z) ^ 4 / 16) ≤
      (1 + (u * (2 - u)) ^ 2 / 16) + ((u * (2 - u)) + (u * (2 - u)) ^ 2 / 4 + (u * (2 - u)) ^ 3 / 16) * z +
        (11 * (u * (2 - u)) ^ 2 / 16 + 15 * (u * (2 - u)) ^ 3 / 16) * z ^ 2 := by
    generalize u * (2 - u) = R at hR0
    have e1 : (1 + z) ^ 4 ≤ 1 + 4 * z + 11 * z ^ 2 := by linarith only [hz3, hz4]
    have e2 : z * (1 + z) ^ 4 ≤ z + 15 * z ^ 2 := by
      have := mul_le_mul_of_nonneg_left e1 hz0
      linarith only [this, hz3]
    have e3 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ R ^ 2 / 16 by positivity)
    have e4 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ R ^ 3 / 16 by positivity)
    linarith only [e3, e4]
  have hc2 : 0 < 2 - (2 - u) * (11 * (u * (2 - u)) ^ 2 / 16 + 15 * (u * (2 - u)) ^ 3 / 16) := by
    generalize u * (2 - u) = R at hR0 hR1
    have e1 : R ^ 2 ≤ (16 / 25) ^ 2 := pow_le_pow_left₀ hR0 hR1 2
    have e2 : R ^ 3 ≤ (16 / 25) ^ 3 := pow_le_pow_left₀ hR0 hR1 3
    have e3 : 11 * R ^ 2 / 16 + 15 * R ^ 3 / 16 ≤ 3 / 5 := by linarith only [e1, e2]
    have e4 : 0 ≤ 11 * R ^ 2 / 16 + 15 * R ^ 3 / 16 := by positivity
    nlinarith only [e3, e4, h0, hm]
  have hm1 := mul_le_mul_of_nonneg_left hquad hm.le
  rw [one_div_mul_eq_div, le_div_iff₀ hm]
  set c₀ := 2 - (2 - u) * (1 + (u * (2 - u)) ^ 2 / 16) - u / 12 with hc₀
  set c₁ := (2 - u) * ((u * (2 - u)) + (u * (2 - u)) ^ 2 / 4 + (u * (2 - u)) ^ 3 / 16) with hc₁
  set c₂ := 2 - (2 - u) * (11 * (u * (2 - u)) ^ 2 / 16 + 15 * (u * (2 - u)) ^ 3 / 16) with hc₂
  have hpos : 0 ≤ c₀ - c₁ * z + c₂ * z ^ 2 := by
    have e1 : 4 * c₂ * (c₀ - c₁ * z + c₂ * z ^ 2) = (2 * c₂ * z - c₁) ^ 2 + (4 * c₀ * c₂ - c₁ ^ 2) := by ring
    refine nonneg_of_mul_nonneg_right (a := 4 * c₂) ?_ (by linarith only [hc2])
    rw [e1]
    exact add_nonneg (sq_nonneg _) (sub_nonneg.2 hdisc)
  have hlast : u / 48 * (2 - u) ≤ u / 24 := by nlinarith only [sq_nonneg u]
  have e5 : (1 + u * (2 - u) * z) / 2 * (1 + (u * (2 - u)) ^ 2 * (1 + z) ^ 4 / 16) * (2 - u) =
      (2 - u) * ((1 + u * (2 - u) * z) * (1 + (u * (2 - u)) ^ 2 * (1 + z) ^ 4 / 16)) / 2 := by ring
  rw [add_mul, e5]
  linarith only [hm1, hpos, hlast, hc₀, hc₁, hc₂, congrArg (· * z) hc₁, congrArg (· * z ^ 2) hc₂]

/-! ## Fluctuations over the matching -/

/-- The fourth power is at most a parabola around `μ`. -/
theorem pow_four_le {a μ θ : ℝ} (ha : a ^ 2 ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hθ : 0 < θ) :
    a ^ 4 ≤ μ ^ 4 + θ + (4 / θ + 6) * (a - μ) ^ 2 := by
  have h1 : 4 * μ ^ 3 * (a - μ) ≤ θ + 4 / θ * (a - μ) ^ 2 := by
    have h2 : μ ^ 3 * (a - μ) ≤ |a - μ| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hμ0 3)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hμ0 hμ1)
    have h3 : θ + 4 / θ * (a - μ) ^ 2 - 4 * |a - μ| = (θ - 2 * |a - μ|) ^ 2 / θ := by
      rw [← sq_abs (a - μ)]
      field_simp
      ring
    have h4 : 0 ≤ (θ - 2 * |a - μ|) ^ 2 / θ := by positivity
    linarith only [h2, h3, h4]
  have h5 : a ^ 2 + 2 * a * μ + 3 * μ ^ 2 ≤ 6 := by nlinarith only [ha, sq_nonneg (a - μ), hμ0, hμ1]
  have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (a - μ))
  linarith only [h1, h6]

/-- The mean of `(X/N - (1 + z)/2)²`, `X` twice the number of the other gates with equal labels, is at most `1/N`. -/
theorem eqOn_variance_le {N Y : ℝ} (hN : 8 ≤ N) (hY0 : 0 ≤ Y) (hY1 : Y ≤ N ^ 2) :
    (1 + Y / N ^ 2) ^ 2 / 4 + (-((1 + Y / N ^ 2) / N) * ((N - 2) / 2 * (1 + labM2 N Y)) +
      1 / N ^ 2 * (2 * ((N - 2) / 2) * (1 + labM2 N Y) +
        (N - 2) / 2 * ((N - 2) / 2 - 1) * (1 + 2 * labM2 N Y + labM4 N Y))) ≤ 1 / N := by
  have h0 : N ≠ 0 := by linarith only [hN]
  have h1 : N - 1 ≠ 0 := by intro h; linarith only [hN, h]
  have h2 : N - 2 ≠ 0 := by intro h; linarith only [hN, h]
  have h3 : N - 3 ≠ 0 := by intro h; linarith only [hN, h]
  rw [← sub_nonneg]
  have e : 1 / N - ((1 + Y / N ^ 2) ^ 2 / 4 + (-((1 + Y / N ^ 2) / N) * ((N - 2) / 2 * (1 + labM2 N Y)) +
      1 / N ^ 2 * (2 * ((N - 2) / 2) * (1 + labM2 N Y) +
        (N - 2) / 2 * ((N - 2) / 2 - 1) * (1 + 2 * labM2 N Y + labM4 N Y)))) =
      (2 * N ^ 5 - 15 * N ^ 4 + 4 * N ^ 3 * Y + 44 * N ^ 3 - 26 * N ^ 2 * Y - 48 * N ^ 2 - 2 * N * Y ^ 2 + 32 * N * Y +
        9 * Y ^ 2) / (4 * N ^ 4 * (N - 3) * (N - 1)) := by
    simp only [labM2, labM4]
    field_simp
    ring
  rw [e]
  have h4 : 0 ≤ N - 3 := by linarith only [hN]
  have h5 : 0 ≤ N - 1 := by linarith only [hN]
  refine div_nonneg ?_ (by positivity)
  have k1 := mul_nonneg (mul_nonneg hY0 (sub_nonneg.2 hY1)) (show (0 : ℝ) ≤ 2 * N - 9 by linarith only [hN])
  have k2 : 0 ≤ Y * (N * (2 * N ^ 2 - 17 * N + 32)) :=
    mul_nonneg hY0 (mul_nonneg (by linarith only [hN]) (by nlinarith only [hN]))
  have k3 : 0 ≤ N ^ 2 * (N ^ 2 * (2 * N - 15) + (44 * N - 48)) :=
    mul_nonneg (sq_nonneg N) (add_nonneg (mul_nonneg (sq_nonneg N) (by linarith only [hN])) (by linarith only [hN]))
  linarith only [k1, k2, k3]

/-- The mean of the parabola after the other gates of the layer. -/
theorem parabola_mean_le {N η z X o : ℝ} (hN : 8 ≤ N) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hz1 : z ≤ 1)
    (ho : |o| ≤ 2) :
    ((o - η * (1 + z) / 2 * N + η * X) ^ 2 + 2 * (1 - η ^ 2) * X) / N ^ 2 ≤
      3 * (X / N - (1 + z) / 2) ^ 2 + 4 / N := by
  have hN0 : 0 < N := by linarith only [hN]
  obtain ⟨d, rfl⟩ : ∃ d, X = N * (d + (1 + z) / 2) := ⟨X / N - (1 + z) / 2, by field_simp; ring⟩
  have e1 : N * (d + (1 + z) / 2) / N - (1 + z) / 2 = d := by field_simp; ring
  have e2 : (3 * d ^ 2 + 4 / N) * N ^ 2 = 3 * (N ^ 2 * d ^ 2) + 4 * N := by field_simp
  have e3 : o - η * (1 + z) / 2 * N + η * (N * (d + (1 + z) / 2)) = o + η * (N * d) := by ring
  rw [e1, div_le_iff₀ (by positivity), e2, e3]
  have ho2 : o ^ 2 ≤ 4 := by
    rw [← sq_abs]
    nlinarith only [ho, abs_nonneg o]
  have hη : η ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have a1 := mul_le_mul_of_nonneg_right hη (sq_nonneg (N * d))
  have a2 : d + (1 + z) / 2 ≤ d ^ 2 + 5 / 4 := by nlinarith only [sq_nonneg (d - 1 / 2), hz1]
  have a3 : (1 - η ^ 2) * (N * (d + (1 + z) / 2)) ≤ N * (d ^ 2 + 5 / 4) := by
    have b1 := mul_le_mul_of_nonneg_left a2 hN0.le
    have b2 := mul_le_mul_of_nonneg_left b1 (sub_nonneg.2 hη)
    have b3 : 0 ≤ N * (d ^ 2 + 5 / 4) := by positivity
    have b4 := mul_nonneg (sq_nonneg η) b3
    linarith only [b2, b4]
  have a4 : 0 ≤ N * d ^ 2 * (N - 2) := mul_nonneg (by positivity) (by linarith only [hN])
  linarith only [a1, a3, a4, ho2, sq_nonneg (o - η * (N * d)), hN]

/-! ## One layer -/

/-- The bound for two strings that differ at the sites `i` and `j`, with the fourth power. -/
def quarticBound (p s N : ℝ) (z : Config n) (i j : Fin n) : ℝ :=
  if z i = z j then p * (1 + ((spinSum z - spin (z i) - spin (z j)) / N) ^ 4) else s

/-- The factor of one layer, `1/m` with `m = 2 - 2/(q² + 1)`. -/
def sameRate (q : ℕ) : ℝ := 1 / (2 - oneSiteProb q)

/-- The mean over the matching of `(X/N - (1 + z)/2)²`, `z = (S/N)²`, in terms of the label moments `M₂`, `M₄`. -/
def eqOnVar (N z M₂ M₄ : ℝ) : ℝ :=
  (1 + z) ^ 2 / 4 + (-((1 + z) / N) * ((N - 2) / 2 * (1 + M₂)) +
    1 / N ^ 2 * (2 * ((N - 2) / 2) * (1 + M₂) + (N - 2) / 2 * ((N - 2) / 2 - 1) * (1 + 2 * M₂ + M₄)))

/-- The bound for one matching or for the mean over the matchings: `v` is the product of the labels of the two partners
and `D = (X/N - (1 + z)/2)²`, or `v` and `D` are the means of these. -/
def quarticStep (η N θ z v D : ℝ) : ℝ :=
  (1 + η ^ 2 * v) / 2 * (1 + (η * (1 + z) / 2) ^ 4) + θ + (4 / θ + 6) * (3 * D + 4 / N)

/-- The mean over the matchings is at most `(1 + z²)/m`. -/
theorem quarticStep_le {η N Y u : ℝ} (hη2 : η ^ 2 = u * (2 - u)) (hu0 : 0 < u) (hu1 : u ≤ 2 / 5) (hN : 8 ≤ N)
    (hnq : 300000 ≤ u ^ 2 * N) (hY0 : 0 ≤ Y) (hY1 : Y ≤ N ^ 2) :
    quarticStep η N (u / 100) (Y / N ^ 2) (labM2 N Y) (eqOnVar N (Y / N ^ 2) (labM2 N Y) (labM4 N Y)) ≤
      1 / (2 - u) * (1 + (Y / N ^ 2) ^ 2) := by
  have hN0 : 0 < N := by linarith only [hN]
  have hM2z : labM2 N Y ≤ Y / N ^ 2 := by
    rw [labM2, div_le_div_iff₀ (mul_pos hN0 (by linarith only [hN])) (by positivity)]
    have := mul_le_mul_of_nonneg_left hY1 hN0.le
    linarith only [this]
  have hDN : eqOnVar N (Y / N ^ 2) (labM2 N Y) (labM4 N Y) ≤ 1 / N := eqOn_variance_le hN hY0 hY1
  generalize eqOnVar N (Y / N ^ 2) (labM2 N Y) (labM4 N Y) = D at hDN ⊢
  generalize labM2 N Y = M at hM2z ⊢
  have hz0 : 0 ≤ Y / N ^ 2 := by positivity
  have hz1 : Y / N ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hY1
  generalize Y / N ^ 2 = z at hz0 hz1 hM2z ⊢
  have h1 := quartic_le hu0.le hu1 hz0 hz1
  have h2 : (η * (1 + z) / 2) ^ 4 = (u * (2 - u)) ^ 2 * (1 + z) ^ 4 / 16 := by
    rw [← hη2]
    ring
  rw [← h2, ← hη2] at h1
  have h3 := mul_le_mul_of_nonneg_right
    (show (1 + η ^ 2 * M) / 2 ≤ (1 + η ^ 2 * z) / 2 by linarith only [mul_le_mul_of_nonneg_left hM2z (sq_nonneg η)])
    (show 0 ≤ 1 + (η * (1 + z) / 2) ^ 4 by positivity)
  have h4 : (4 / (u / 100) + 6) * (3 * D + 4 / N) ≤ (4 / (u / 100) + 6) * (7 / N) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 3 * (1 / N) + 4 / N = 7 / N := by ring
    linarith only [hDN, this]
  have h5 : (4 / (u / 100) + 6) * (7 / N) ≤ u / 100 := by
    have h6 : (4 / (u / 100) + 6) * (7 / N) = (2800 + 42 * u) / (u * N) := by
      field_simp
      ring
    rw [h6, div_le_iff₀ (mul_pos hu0 hN0)]
    linarith only [hnq, hu1]
  unfold quarticStep
  linarith only [h1, h3, h4, h5, hu0]

variable {p s : ℝ} {g : Config n → ℝ}

/-- One matching, a difference of type P. -/
theorem layer_typeP_quartic {r : ℝ} (hr : 1 < r) (hN : 8 ≤ (n : ℝ) - 2) (hp : 0 ≤ p)
    (hg : ∀ (e : Gate n) (z : Config n), |g z - g (e.flip z)| ≤ quarticBound p s ((n : ℝ) - 2) z e.fst e.snd)
    {a c b d : Fin n} {R : List (Gate n)} (h : Four a c b d) (hR : RestOf R a c b d) (x : Config n) (hx : x a = x b)
    {z θ : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hθ : 0 < θ) :
    |(schedKernel r (⟨a, c, h.ac⟩ :: ⟨b, d, h.bd⟩ :: R) *ᵥ g) x -
        (schedKernel r (⟨a, c, h.ac⟩ :: ⟨b, d, h.bd⟩ :: R) *ᵥ g) (Gate.flip ⟨a, b, h.ab⟩ x)| ≤
      p * quarticStep (eta r) ((n : ℝ) - 2) θ z (spin (x c) * spin (x d))
          ((eqOn R x / ((n : ℝ) - 2) - (1 + z) / 2) ^ 2) +
        s * ((1 - eta r ^ 2 * (spin (x c) * spin (x d))) / 2) := by
  obtain ⟨hη0, hη1⟩ := eta_mem hr
  have hYN : ∀ (e : Gate n) (y : Config n),
      (spinSum y - spin (y e.fst) - spin (y e.snd)) ^ 2 ≤ ((n : ℝ) - 2) ^ 2 := fun e y => abs_spinSum_sub_le y e.ne
  generalize (n : ℝ) - 2 = N at hN hg hYN ⊢
  have hN0 : 0 < N := by linarith only [hN]
  unfold quarticStep
  have hμ0 : 0 ≤ eta r * (1 + z) / 2 := by positivity
  have hμ1 : eta r * (1 + z) / 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hη1.le (show 0 ≤ 1 + z by linarith only [hz0])
    linarith only [this, hz1]
  have hmean := fun o ho => parabola_mean_le (X := eqOn R x) (o := o) hN hη0.le hη1.le hz1 ho
  generalize eta r * (1 + z) / 2 = μ at hμ0 hμ1 hmean ⊢
  have hΛ0 : 0 < 4 / θ + 6 := by positivity
  have hpow := fun (t : ℝ) (ht : (t / N) ^ 2 ≤ 1) => pow_four_le ht hμ0 hμ1 hθ
  generalize 4 / θ + 6 = Λ at hΛ0 hpow ⊢
  refine (layer_typeP_of_le hr (V := fun t => p * (1 + μ ^ 4 + θ) + p * Λ / N ^ 2 * (t - μ * N) ^ 2) (s := s)
    (c := p * (1 + μ ^ 4 + θ + Λ * (3 * (eqOn R x / N - (1 + z) / 2) ^ 2 + 4 / N)))
    (fun e y => (hg e y).trans ?_) h hR x hx fun o y ho hy => ?_).trans ?_
  · -- the bound on `g` by a parabola around `μ N`
    unfold quarticBound
    split_ifs
    · have h1 := hYN e y
      generalize spinSum y - spin (y e.fst) - spin (y e.snd) = t at h1 ⊢
      have h3 := mul_le_mul_of_nonneg_left (hpow t (by rw [div_pow]; exact (div_le_one (by positivity)).2 h1)) hp
      have h4 : p * Λ / N ^ 2 * (t - μ * N) ^ 2 = p * (Λ * (t / N - μ) ^ 2) := by field_simp
      rw [h4]
      linarith only [h3]
    · exact le_rfl
  · have e1 : (fun w => p * (1 + μ ^ 4 + θ) + p * Λ / N ^ 2 * (o + spinOn R w - μ * N) ^ 2) =
        (fun _ => p * (1 + μ ^ 4 + θ)) + (p * Λ / N ^ 2) • fun w => (o - μ * N + spinOn R w) ^ 2 := by
      funext w
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e1, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply, sched_mulVec_const hr,
      sched_mulVec_sq hr _ hR.disj, hy, smul_eq_mul]
    have e2 := mul_le_mul_of_nonneg_left (hmean o ho) (mul_nonneg hp hΛ0.le)
    rw [mul_div_assoc'] at e2
    rw [div_mul_eq_mul_div]
    linarith only [e2]
  · have hv : spin (x c) * spin (x d) ≤ 1 := by
      cases x c <;> cases x d <;> norm_num [spin]
    generalize spin (x c) * spin (x d) = v at hv
    have hw : (1 + eta r ^ 2 * v) / 2 ≤ 1 := by
      have e1 := mul_le_mul_of_nonneg_left hv (sq_nonneg (eta r))
      have e2 : eta r ^ 2 ≤ 1 := pow_le_one₀ hη0.le hη1.le
      linarith only [e1, e2]
    have herr : 0 ≤ p * (θ + Λ * (3 * (eqOn R x / N - (1 + z) / 2) ^ 2 + 4 / N)) := by positivity
    linarith only [mul_le_mul_of_nonneg_left hw herr]

/-- The mean of `quarticStep` over the matchings. -/
theorem fibSum_quarticStep {k k' a b : Fin n} (hn : Even n) (h : ¬ SamePair k k') (x : Config n) {S : ℝ}
    (hS : spinSum x - spin (x a) - spin (x b) = S) (η θ z : ℝ) :
    fibSum k k' a b (fun σ => p * quarticStep η ((n : ℝ) - 2) θ z (spin (x (σ (mate hn k))) * spin (x (σ (mate hn k'))))
          ((eqOn (restGates σ k k') x / ((n : ℝ) - 2) - (1 + z) / 2) ^ 2) +
        s * ((1 - η ^ 2 * (spin (x (σ (mate hn k))) * spin (x (σ (mate hn k'))))) / 2)) =
      fib k k' a b * (p * quarticStep η ((n : ℝ) - 2) θ z (labelMoment ((n : ℝ) - 2) S 2)
          (eqOnVar ((n : ℝ) - 2) z (labelMoment ((n : ℝ) - 2) S 2) (labelMoment ((n : ℝ) - 2) S 4)) +
        s * ((1 - η ^ 2 * labelMoment ((n : ℝ) - 2) S 2) / 2)) := by
  have hk : k ≠ k' := fun e => h (by rw [e]; rfl)
  have a1 := fibSum_mates hn h x hS
  have a2 := fibSum_labProd_mul_eqOn hk x hS hn h (mateSet_empty k k')
  have a3 := fibSum_labProd_mul_eqOn_sq hk x hS hn h (mateSet_empty k k')
  have a0 : fibSum k k' a b (fun _ => (1 : ℝ)) = fib k k' a b := fibSum_one
  simp only [Finset.card_empty, Nat.zero_add, labelMoment.eq_1, labProd, Finset.prod_empty, one_mul] at a2 a3
  unfold quarticStep eqOnVar
  generalize 4 / θ + 6 = Λ
  generalize (η * (1 + z) / 2) ^ 4 = m
  set N : ℝ := (n : ℝ) - 2
  clear_value N
  have e : (fun σ : Equiv.Perm (Fin n) => p * ((1 + η ^ 2 * (spin (x (σ (mate hn k))) * spin (x (σ (mate hn k'))))) / 2 *
        (1 + m) + θ + Λ * (3 * (eqOn (restGates σ k k') x / N - (1 + z) / 2) ^ 2 + 4 / N)) +
        s * ((1 - η ^ 2 * (spin (x (σ (mate hn k))) * spin (x (σ (mate hn k'))))) / 2)) = fun σ =>
      (p * ((1 + m) / 2 + θ + Λ * (3 * (1 + z) ^ 2 / 4 + 4 / N)) + s / 2) * 1 +
        (((p * (1 + m) - s) * η ^ 2 / 2) * (spin (x (σ (mate hn k))) * spin (x (σ (mate hn k')))) +
        ((p * Λ * 3 * -((1 + z) / N)) * eqOn (restGates σ k k') x +
          (p * Λ * 3 / N ^ 2) * eqOn (restGates σ k k') x ^ 2)) := by
    funext σ
    ring
  rw [e]
  simp only [fibSum_add, fibSum_const_mul]
  rw [a0, a1, a2, a3]
  ring

/-- One layer, a difference of type P. -/
theorem layerMean_typeP_quartic (hq : 2 ≤ q) (hn : Even n) (hnq : 300000 ≤ oneSiteProb q ^ 2 * ((n : ℝ) - 2))
    (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hg : ∀ (e : Gate n) (z : Config n), |g z - g (e.flip z)| ≤ quarticBound p s ((n : ℝ) - 2) z e.fst e.snd)
    (e : Gate n) (x : Config n) (hx : x e.fst = x e.snd) :
    |layerMean (q : ℝ) g x - layerMean (q : ℝ) g (e.flip x)| ≤ (sameRate q * p + s / 2) *
      (1 + ((spinSum x - spin (x e.fst) - spin (x e.snd)) / ((n : ℝ) - 2)) ^ 4) := by
  have hr1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hη2 : eta (q : ℝ) ^ 2 = oneSiteProb q * (2 - oneSiteProb q) := by
    rw [eta_sq]
    unfold oneSiteProb
    ring
  have hu0 := oneSiteProb_pos q
  have hu1 := oneSiteProb_le hq
  have hN5 : 300000 ≤ (n : ℝ) - 2 := by
    have h1 : oneSiteProb q ^ 2 ≤ 1 := pow_le_one₀ hu0.le (by linarith only [hu1])
    have h2 : 0 < (n : ℝ) - 2 := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (oneSiteProb q)) (not_lt.1 h)
      linarith only [this, hnq]
    have := mul_le_mul_of_nonneg_right h1 h2.le
    linarith only [this, hnq]
  have hN8 : 8 ≤ (n : ℝ) - 2 := by linarith only [hN5]
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith only [hN5]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := e
  simp only at hx ⊢
  have hYN := abs_spinSum_sub_le x hab
  obtain ⟨S, hS⟩ : ∃ S, spinSum x - spin (x a) - spin (x b) = S := ⟨_, rfl⟩
  have hfrac : ((n : ℝ) - 2) / (n - 1) = ((n : ℝ) - 2) / ((n : ℝ) - 2 + 1) := by
    congr 1
    ring
  have hz0 : 0 ≤ S ^ 2 / ((n : ℝ) - 2) ^ 2 := by positivity
  have hz1 : S ^ 2 / ((n : ℝ) - 2) ^ 2 ≤ 1 := by
    rw [hS] at hYN
    exact div_le_one_of_le₀ hYN (sq_nonneg _)
  have key : (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      |(schedKernel (q : ℝ) ((matchLayer σ).map toGate) *ᵥ g) x -
        (schedKernel (q : ℝ) ((matchLayer σ).map toGate) *ᵥ g) (Gate.flip ⟨a, b, hab⟩ x)| ≤ _ :=
    sum_perm_le hn hn2 hab _ (fun σ k k' ha hb h => by
      have hk : k ≠ k' := fun e => hab (by rw [← ha, ← hb, e])
      subst ha hb
      rw [layer_matched hr1 hn σ h hk, sched_cons_mulVec, gate_mulVec_flip hr1, sub_self, abs_zero]) fun k k' h =>
      (fibSum_mono fun σ ha hb => by
        subst ha hb
        rw [layer_split hr1 hn σ h]
        exact layer_typeP_quartic hr1 hN8 hp hg (four_sites hn σ h) (restOf_restGates hn σ h) x hx hz0 hz1
          (show 0 < oneSiteProb q / 100 by linarith only [hu0])).trans
        (fibSum_quarticStep hn h x hS _ _ _).le
  rw [layerMean_sub, hS]
  refine (abs_inv_factorial_mul_sum_le _).trans (key.trans ?_)
  rw [hS] at hYN
  rw [hfrac, labelMoment_two hN8, labelMoment_four hN8, div_pow S, show ((n : ℝ) - 2) ^ 4 = (((n : ℝ) - 2) ^ 2) ^ 2 by ring,
    show S ^ 4 = (S ^ 2) ^ 2 by ring, ← div_pow (S ^ 2)]
  have hW := quarticStep_le hη2 hu0 hu1 hN8 hnq (sq_nonneg S) hYN
  have h2 := flipProb_le hN8 hu0.le hu1 (sq_nonneg S)
  rw [show 2 * oneSiteProb q - oneSiteProb q ^ 2 = eta (q : ℝ) ^ 2 by rw [hη2]; ring] at h2
  unfold sameRate
  generalize S ^ 2 / ((n : ℝ) - 2) ^ 2 = z at hz0 hW ⊢
  generalize quarticStep _ _ _ _ _ _ = W at hW ⊢
  generalize labM2 _ _ = M at h2 ⊢
  generalize (n : ℝ) - 2 = N at hN5 h2 ⊢
  have hf0 : 0 ≤ N / (N + 1) := div_nonneg (by linarith only [hN5]) (by linarith only [hN5])
  have hf1 : N / (N + 1) ≤ 1 := (div_le_one (by linarith only [hN5])).2 (by linarith only)
  have hm : 0 < 2 - oneSiteProb q := by linarith only [hu1]
  have h3 : 0 ≤ p * (1 / (2 - oneSiteProb q) * (1 + z ^ 2)) := by positivity
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hp) hf0
  have h5 := mul_le_mul_of_nonneg_right hf1 h3
  have h6 := mul_le_mul_of_nonneg_left h2 (div_nonneg hs zero_le_two)
  have h7 := mul_nonneg (div_nonneg hs zero_le_two) (sq_nonneg z)
  linarith only [h4, h5, h6, h7]

/-! ## `T` layers -/

theorem sameRate_eq (hq : 2 ≤ q) : (q : ℝ) ^ 2 * (sameRate q - 1 / 2) = 1 / 2 := by
  have h : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h1 : 2 - oneSiteProb q = 2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) := by
    unfold oneSiteProb
    field_simp
    ring
  rw [sameRate, h1]
  field_simp
  ring

theorem sameRate_ge (hq : 2 ≤ q) : 1 / 2 ≤ sameRate q := by
  have h : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h1 : 0 < sameRate q - 1 / 2 :=
    pos_of_mul_pos_right (show 0 < (q : ℝ) ^ 2 * (sameRate q - 1 / 2) by rw [sameRate_eq hq]; norm_num) (sq_nonneg _)
  linarith only [h1]

/-- **One step after `T` layers.** -/
theorem edge_after_layers_sharp (hq : 2 ≤ q) (hn : Even n) (hnq : 300000 ≤ oneSiteProb q ^ 2 * ((n : ℝ) - 2))
    (hn2 : 2 ≤ n) {f : Config n → ℝ} (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (T : ℕ) (e : Gate n) (z : Config n) :
    |((labelKernel q (matchingBlock n) ^ T) *ᵥ f) z - ((labelKernel q (matchingBlock n) ^ T) *ᵥ f) (e.flip z)| ≤
      quarticBound (((q : ℝ) ^ 2 + 1) * sameRate q ^ T - (q : ℝ) ^ 2 * (1 / 2) ^ T) ((1 / 2) ^ T) ((n : ℝ) - 2) z
        e.fst e.snd := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hρ := sameRate_ge hq
  induction T generalizing e z with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, pow_zero, pow_zero]
    obtain ⟨h1, h2⟩ := hf z
    obtain ⟨h3, h4⟩ := hf (e.flip z)
    have h5 : |f z - f (e.flip z)| ≤ 1 := abs_le.2 ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩
    unfold quarticBound
    split_ifs
    · have : 0 ≤ ((spinSum z - spin (z e.fst) - spin (z e.snd)) / ((n : ℝ) - 2)) ^ 4 := by positivity
      linarith only [h5, this]
    · exact h5
  | succ T ih =>
    have hsT : (0 : ℝ) ≤ (1 / 2) ^ T := by positivity
    have hle : (1 / 2 : ℝ) ^ T ≤ sameRate q ^ T := pow_le_pow_left₀ (by norm_num) hρ T
    have hp : 0 ≤ ((q : ℝ) ^ 2 + 1) * sameRate q ^ T - (q : ℝ) ^ 2 * (1 / 2) ^ T := by
      have := mul_le_mul_of_nonneg_left hle (sq_nonneg (q : ℝ))
      linarith only [this, hsT, hle]
    rw [pow_succ', ← Matrix.mulVec_mulVec, labelKernel_matchingBlock]
    unfold quarticBound
    split_ifs with hx
    · refine (layerMean_typeP_quartic hq hn hnq hp hsT ih e z hx).trans
        (mul_le_mul_of_nonneg_right (le_of_eq ?_) (by positivity))
      rw [pow_succ, pow_succ]
      linear_combination (-(1 / 2) ^ T) * sameRate_eq hq
    · have hS : ∀ (e : Gate n) (y : Config n), |(labelKernel q (matchingBlock n) ^ T *ᵥ f) y -
          (labelKernel q (matchingBlock n) ^ T *ᵥ f) (e.flip y)| ≤
          edgeBound (2 * (((q : ℝ) ^ 2 + 1) * sameRate q ^ T - (q : ℝ) ^ 2 * (1 / 2) ^ T)) ((1 / 2) ^ T) ((n : ℝ) - 2) y
            e.fst e.snd := by
        intro e y
        refine (ih e y).trans ?_
        unfold quarticBound edgeBound
        split_ifs
        · have h1 : ((spinSum y - spin (y e.fst) - spin (y e.snd)) / ((n : ℝ) - 2)) ^ 4 ≤ 1 := by
            have h2 := div_le_one_of_le₀ (abs_spinSum_sub_le y e.ne) (sq_nonneg _)
            rw [← div_pow] at h2
            have h3 := pow_le_one₀ (n := 2) (sq_nonneg _) h2
            rwa [← pow_mul] at h3
          have h4 : 0 ≤ (spinSum y - spin (y e.fst) - spin (y e.snd)) ^ 2 / ((n : ℝ) - 2) ^ 2 := by positivity
          have h5 := mul_le_mul_of_nonneg_left h1 hp
          have h6 := mul_nonneg hp h4
          linarith only [h5, h6]
        · exact le_rfl
      refine (layerMean_typeS hq' hn hn2 hsT hS e z hx).trans ?_
      rw [pow_succ]
      have h1 : ((n : ℝ) - 2) / (n - 1) ≤ 1 := (div_le_one (by linarith only [hn'])).2 (by linarith only)
      have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg hsT zero_le_two)
      linarith only [h2]

/-- The distance of the rows of the averaged label chain from the sector projection. -/
theorem sum_pos_sector_sub_matching_le_sharp (hq : 2 ≤ q) (hn : Even n)
    (hnq : 300000 ≤ oneSiteProb q ^ 2 * ((n : ℝ) - 2)) (hn2 : 2 ≤ n) (T : ℕ) (σ : Config n) :
    ∑ τ, max (sectorKernel (q : ℝ) σ τ - (labelKernel q (matchingBlock n) ^ T) σ τ) 0 ≤
      ((q : ℝ) ^ 2 + 1) * n * sameRate q ^ T := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hρ := sameRate_ge hq
  have hρT : 0 ≤ sameRate q ^ T := pow_nonneg (by linarith only [hρ]) T
  refine sum_pos_sector_sub_le_of_osc hq1 _ ?_ ?_ (fun f hf x y hxy => ?_) σ
  · rw [← labelKernel_matchingSchedule]
    exact labelKernel_stationary hq _
  · rw [← labelKernel_matchingSchedule]
    exact fun _ _ => labelKernel_parity hq _
  have hedge : ∀ (e : Gate n) (z : Config n), |((labelKernel q (matchingBlock n) ^ T) *ᵥ f) z -
      ((labelKernel q (matchingBlock n) ^ T) *ᵥ f) (e.flip z)| ≤ 2 * (((q : ℝ) ^ 2 + 1) * sameRate q ^ T) := by
    intro e z
    refine (edge_after_layers_sharp hq hn hnq hn2 hf T e z).trans ?_
    have hsT : (0 : ℝ) ≤ (1 / 2) ^ T := by positivity
    have hle : (1 / 2 : ℝ) ^ T ≤ sameRate q ^ T := pow_le_pow_left₀ (by norm_num) hρ T
    have h0 := mul_le_mul_of_nonneg_left hle (sq_nonneg (q : ℝ))
    have h00 := mul_nonneg (sq_nonneg (q : ℝ)) hsT
    unfold quarticBound
    split_ifs
    · have h1 : ((spinSum z - spin (z e.fst) - spin (z e.snd)) / ((n : ℝ) - 2)) ^ 4 ≤ 1 := by
        have h2 := div_le_one_of_le₀ (abs_spinSum_sub_le z e.ne) (sq_nonneg _)
        rw [← div_pow] at h2
        have h3 := pow_le_one₀ (n := 2) (sq_nonneg _) h2
        rwa [← pow_mul] at h3
      have h3 := mul_le_mul_of_nonneg_left h1
        (show 0 ≤ ((q : ℝ) ^ 2 + 1) * sameRate q ^ T - (q : ℝ) ^ 2 * (1 / 2) ^ T by linarith only [hsT, hle, h0])
      linarith only [h3, h00]
    · linarith only [hle, hρT, h0, h00]
  have h := abs_sub_le_of_parity (by positivity) hedge y x hxy.symm
  refine (le_abs_self _).trans (h.trans_eq ?_)
  ring

/-- **Two queries in the same direction.** -/
theorem matchingSameDirection_sharp [NeZero q] (hq : 2 ≤ q) (hn : Even n)
    (hnq : 300000 ≤ oneSiteProb q ^ 2 * ((n : ℝ) - 2)) (hn2 : 2 ≤ n) {T : ℕ} (hT : 1 ≤ T)
    {Q₁ Q₂ : Query} (hQ : Q₁.forward = Q₂.forward) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    (matchingSchedule n T).advantage Q₁ Q₂ x ≤ ((q : ℝ) ^ 2 + 1) * n * sameRate q ^ T := by
  classical
  have h := advantage_same_le_labelKernel hq (by omega) (matchingSchedule n T) Q₁ Q₂ hQ x
    (δ := ((q : ℝ) ^ 2 + 1) * n * sameRate q ^ T)
    (by rw [labelKernel_matchingSchedule]; exact sum_pos_sector_sub_matching_le_sharp hq hn hnq hn2 T)
    (by rw [labelKernel_matchingSchedule_rev hq]; exact sum_pos_sector_sub_matching_le_sharp hq hn hnq hn2 T)
  refine h.trans (le_of_eq ?_)
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun σ _ => ?_
  exact mul_eq_zero_of_right _ (ite_eq_left (everyTouched_matchSched hn hT σ))

end StrongDesign

end

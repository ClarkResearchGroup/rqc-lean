import StrongKDesign.BrickworkProof

/-!
# Strong `k`-designs from `D`-dimensional brickwork: explicit depth

Proofs of `BrickworkKSweeps` and `BrickworkKDepth` (`StrongKDesign/BrickworkStatement.lean`) with the hypothesis
`OneSidedSandwich`, from `brickwork_kDesign_blocks` (`StrongKDesign/BrickworkProof.lean`); `StrongKDesign/NoOS.lean`
discharges it and proves the Statement Props. The ladder has the closed form
`ladder κ ε j = κ (ε/κ)^(2^j)` (`ladder_eq`), so `kEpsTwo κ ε k = ladder κ ε (k − 2)` and
`kTheta κ ε k = ladder κ ε (k − 3) / 2`. The block sizes are `s_L = ⌈78 D² L + 97 log(L^(2D)/ε_L) + 511⌉₊` and
`s_M = N θ`.

## Main results

* `ladder_eq`: the closed form of the ladder.
* `brickworkKSweeps_ofOS`: `s ≥ (k − 1) (78 D² L + 97 log(L^(2D)/ε_L) + 512) + (k − 2) N θ` sweeps.
* `brickworkKDepth_ofOS`: depth
  `T ≥ (k − 1) (156 D³ L + 194 D log(L^(2D)/ε_L) + 1024 D) + 2D (k − 2) N θ`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The closed form of the accuracy ladder: `ladder κ ε j = κ (ε/κ)^(2^j)`. -/
theorem ladder_eq {κ : ℝ} (hκ : κ ≠ 0) (ε : ℝ) (j : ℕ) : ladder κ ε j = κ * (ε / κ) ^ 2 ^ j := by
  induction j with
  | zero => simp only [ladder_zero, pow_zero, pow_one]; field_simp
  | succ j ih =>
    rw [ladder_succ, ih, pow_succ 2 j, pow_mul]
    field_simp

theorem kEpsTwo_eq {κ : ℝ} (hκ : κ ≠ 0) (ε : ℝ) (k : ℕ) : kEpsTwo κ ε k = ladder κ ε (k - 2) :=
  (ladder_eq hκ ε _).symm

theorem kTheta_eq {κ : ℝ} (hκ : κ ≠ 0) (ε : ℝ) (k : ℕ) : kTheta κ ε k = ladder κ ε (k - 3) / 2 := by
  rw [kTheta, ladder_eq hκ]

/-- The block count: with `s_L = ⌈x + 511⌉₊` (`x ≥ 0`) and `k ≥ 3`,
`(k − 1) s_L + (k − 2) s_M ≤ (k − 1)(x + 512) + (k − 2) s_M`. -/
theorem blocks_count_le {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (hx : 0 ≤ x) (sM : ℕ) :
    (((k - 1) * ⌈x + 511⌉₊ + (k - 2) * sM : ℕ) : ℝ) ≤ ((k : ℝ) - 1) * (x + 512) + ((k : ℝ) - 2) * sM := by
  have hc : (⌈x + 511⌉₊ : ℝ) < x + 511 + 1 := Nat.ceil_lt_add_one (by linarith)
  have h1 : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h2 : (((k - 2 : ℕ) : ℝ)) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by rw [← h1]; positivity
  push_cast [h1, h2]
  nlinarith only [hc, hk1]

/-- `log(L^(2D)/ε') ≥ 0` for `0 < ε' ≤ 1`. -/
theorem log_grid_nonneg {L D : ℕ} (hL : 2 ≤ L) {ε' : ℝ} (hε : 0 < ε') (hε1 : ε' ≤ 1) :
    0 ≤ Real.log ((L : ℝ) ^ (2 * D) / ε') := by
  apply Real.log_nonneg
  rw [le_div_iff₀ hε, one_mul]
  exact hε1.trans (one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega)))

/-- The common core of the two headlines: with the block sizes `s_L = ⌈78 D² L + 97 log(L^(2D)/ε_L) + 511⌉₊` and
`s_M = N θ`, depth `T ≥ 2D ((k − 1) s_L + (k − 2) s_M)` suffices. -/
theorem brickwork_kDesign_ceil {L D q k T M : ℕ} (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D))
    {κ ε : ℝ} {N : ℝ → ℕ} {η : ℝ → ℝ}
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hOS : ∀ j, 3 ≤ j → j ≤ k → OneSidedSandwich (L ^ D) q j) (hMid : MiddleBrickwork L D q k N η)
    (hη : 0 < η (kTheta κ ε k)) (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D T σ)
    (hT : 2 * D * ((k - 1) * ⌈78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k η) + 511⌉₊ +
      (k - 2) * N (kTheta κ ε k)) ≤ T) :
    SErrLe (lawAvg (q := q) S) k ε := by
  have hκ0 : κ ≠ 0 := by intro h; rw [h] at hκ; norm_num at hκ
  have hE : kEpsL κ ε k η = min (ladder κ ε (k - 2)) (η (ladder κ ε (k - 3) / 2)) := by
    rw [kEpsL, kEpsTwo_eq hκ0, kTheta_eq hκ0]
  rw [kTheta_eq hκ0] at hη hT
  rw [hE] at hT
  exact brickwork_kDesign_blocks hD hL hq hk hκ hε0 hε1 hOS hMid hη hσ hS (Nat.le_ceil _) le_rfl hT

/-- `ε_L ∈ (0, 1]`. -/
theorem kEpsL_mem {κ ε : ℝ} {k : ℕ} {η : ℝ → ℝ} (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 < η (kTheta κ ε k)) : 0 < kEpsL κ ε k η ∧ kEpsL κ ε k η ≤ 1 := by
  have hκ0 : κ ≠ 0 := by intro h; rw [h] at hκ; norm_num at hκ
  refine ⟨lt_min ?_ hη, (min_le_left _ _).trans ?_⟩ <;> rw [kEpsTwo_eq hκ0]
  · exact ladder_pos (by linarith) hε0 _
  · exact ladder_le_one (by linarith) hε0.le hε1 _

/-- Strong `k`-designs from `D`-dimensional brickwork, counted in sweeps, with the hypothesis `OneSidedSandwich`
(discharged in `brickworkKSweeps`, `StrongKDesign/NoOS.lean`). -/
theorem brickworkKSweeps_ofOS (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (κ ε : ℝ)
    (N : ℝ → ℕ) (η : ℝ → ℝ)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hOS : ∀ j, 3 ≤ j → j ≤ k → OneSidedSandwich (L ^ D) q j) (hMid : MiddleBrickwork L D q k N η)
    (hη : 0 < η (kTheta κ ε k)) (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D (2 * D * s) σ)
    (hs : ((k : ℝ) - 1) * (78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k η) + 512) +
        ((k : ℝ) - 2) * N (kTheta κ ε k) ≤ s) :
    SErrLe (lawAvg (q := q) S) k ε := by
  refine brickwork_kDesign_ceil σ S hD hL hq hk hκ hε0 hε1 hOS hMid hη hσ hS (Nat.mul_le_mul_left _ ?_)
  obtain ⟨hE0, hE1⟩ := kEpsL_mem hκ hε0 hε1 hη
  have hx : 0 ≤ 78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k η) := by
    have := log_grid_nonneg (D := D) hL hE0 hE1; positivity
  have := blocks_count_le hk hx (N (kTheta κ ε k))
  exact_mod_cast this.trans hs

/-- Strong `k`-designs from `D`-dimensional brickwork, counted in layers, with the hypothesis `OneSidedSandwich`
(discharged in `brickworkKDepth`, `StrongKDesign/NoOS.lean`). -/
theorem brickworkKDepth_ofOS (L D q k T M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (κ ε : ℝ)
    (N : ℝ → ℕ) (η : ℝ → ℝ)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hOS : ∀ j, 3 ≤ j → j ≤ k → OneSidedSandwich (L ^ D) q j) (hMid : MiddleBrickwork L D q k N η)
    (hη : 0 < η (kTheta κ ε k)) (hσ : IsBrickOrder D σ) (hS : List.ofFn S = brickwork L D T σ)
    (hT : ((k : ℝ) - 1) * (156 * (D : ℝ) ^ 3 * L + 194 * D * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k η) +
        1024 * D) + 2 * D * ((k : ℝ) - 2) * N (kTheta κ ε k) ≤ T) :
    SErrLe (lawAvg (q := q) S) k ε := by
  refine brickwork_kDesign_ceil σ S hD hL hq hk hκ hε0 hε1 hOS hMid hη hσ hS ?_
  obtain ⟨hE0, hE1⟩ := kEpsL_mem hκ hε0 hε1 hη
  set x := 78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k η) with hxdef
  have hx : 0 ≤ x := by
    have := log_grid_nonneg (D := D) hL hE0 hE1; positivity
  have hc := blocks_count_le hk hx (N (kTheta κ ε k))
  have hD0 : (0 : ℝ) ≤ 2 * D := by positivity
  have h2 := mul_le_mul_of_nonneg_left hc hD0
  have hrhs : 2 * (D : ℝ) * (((k : ℝ) - 1) * (x + 512) + ((k : ℝ) - 2) * N (kTheta κ ε k)) =
      ((k : ℝ) - 1) * (156 * (D : ℝ) ^ 3 * L + 194 * D * Real.log ((L : ℝ) ^ (2 * D) / kEpsL κ ε k η) +
        1024 * D) + 2 * D * ((k : ℝ) - 2) * N (kTheta κ ε k) := by
    rw [hxdef]; ring
  have : ((2 * D * ((k - 1) * ⌈x + 511⌉₊ + (k - 2) * N (kTheta κ ε k)) : ℕ) : ℝ) ≤ T := by
    push_cast at h2 ⊢
    linarith
  exact_mod_cast this

end StrongKDesign

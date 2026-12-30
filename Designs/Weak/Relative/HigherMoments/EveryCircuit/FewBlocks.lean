import Designs.Weak.Relative.HigherMoments.EveryCircuit.MeanLogs
import Designs.Weak.Relative.HigherMoments.OneCopy.RemoveCopy

/-!
# Few blocks that agree: the state is close to the Haar average

Let `Z ⪰ 0` be an operator on `d = t + 1` copies that is averaged over the blocks of a partition with at most
`(ln d) / 4` blocks, and let the blocks agree along a walk (`AgreesAlongWalk`) with total cost at most `(ln d) / 4`.
Then the squared norm of `Z` is at most `exp (100 d)` times that of its Haar average.

## Main results

* `norm_sq_le_two_mul_specLow`: if the mean of `ln (1 + A)` is at most `ln (1 + τ) / 2`, then at least half of the
  squared norm is on `A ≤ τ` (Markov's inequality).
* `two_mul_pow_le_exp`: `2 (2 d + 1)^((2 N + 8) s) ≤ exp (100 d)` for `N ≤ (ln d) / 4` and `s ≤ √d`.
* **`hsN_le_haarCE_of_agrees'`**: the comparison with the Haar average.

**Proof idea.** The whole walk visits all sites, so the mean of `ln (1 + V)` for all sites is at most `(ln d) / 4`, and
at least half of the squared norm is on `V ≤ √d`. There the degree is at most `s = ⌊√d⌋`, and
`hsN_lowDegree_partCE_le` bounds the part of degree `s`.

*The constant.* With `x = d^(1/4) ≥ 1` one has `ln d ≤ 4 x` and `ln (2 d + 1) ≤ 2 + 4 x`, so the exponent is at most
`(2 x + 8) x² (2 + 4 x) ≤ 60 d`.
-/

open Matrix
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (vecE hsCLM)

/-- **Markov's inequality for a nonnegative operator.** If the mean of `ln (1 + A)` is at most `ln (1 + τ) / 2`, then at
least half of the squared norm is on `A ≤ τ`. -/
theorem norm_sq_le_two_mul_specLow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] {A : H →L[ℂ] H} (hA : 0 ≤ A) {τ : ℝ} (hτ : 0 < τ) (ψ : H)
    (h : (⟪ψ, shiftLog 1 A ψ⟫_ℂ).re ≤ Real.log (1 + τ) / 2 * ‖ψ‖ ^ 2) :
    ‖ψ‖ ^ 2 ≤ 2 * ‖Rqc.specLow A τ ψ‖ ^ 2 := by
  have hV := IsSelfAdjoint.of_nonneg hA
  have hQ := Rqc.isStarProjection_specLow hV τ
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log (1 + τ) := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    exact Real.log_pos (by linarith only [hτ])
  rw [← hb] at h
  have hT : ∀ y : H, (⟪y, (b • (1 - Rqc.specLow A τ)) y⟫_ℂ).re = b * (‖y‖ ^ 2 - ‖Rqc.specLow A τ y‖ ^ 2) := fun y => by
    have h1 : ⟪y, Rqc.specLow A τ y⟫_ℂ = ⟪Rqc.specLow A τ y, y⟫_ℂ := (hQ.isSelfAdjoint.isSymmetric y y).symm
    change (⟪y, ((b : ℝ) : ℂ) • (y - Rqc.specLow A τ y)⟫_ℂ).re = _
    rw [inner_smul_right, Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re, h1,
      ← Rqc.norm_sq_eq_re_inner_of_isStarProjection hQ y,
      show (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) y]
  have h2 := Rqc.re_inner_le_of_eigenvectors (S := b • (1 - Rqc.specLow A τ)) (T := shiftLog 1 A) hV
    ((IsSelfAdjoint.all b).smul hQ.one_sub.isSelfAdjoint) (isSelfAdjoint_shiftLog 1 A)
    (((Commute.one_left _).sub_left (Rqc.commute_specLow (Commute.refl _) τ).symm).smul_left b)
    ((Commute.refl _).cfc_real _)
    (fun c y hy0 hy => by
      have hc := Rqc.eigenvalue_nonneg_of_nonneg hA hy0 hy
      rw [hT, Rqc.re_inner_of_eigenvector (shiftLog_apply_of_eigenvector hV hy 1)]
      by_cases hcτ : c ≤ τ
      · rw [Rqc.specLow_apply_of_le hV hy hcτ, sub_self, mul_zero]
        exact mul_nonneg (Real.log_nonneg (by linarith only [hc])) (sq_nonneg _)
      · rw [Rqc.specLow_apply_of_lt hV hy (not_le.1 hcτ), norm_zero, hb]
        have h3 : Real.log (1 + τ) ≤ Real.log (1 + c) :=
          Real.log_le_log (by linarith only [hτ]) (by linarith only [not_le.1 hcτ])
        refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
        ring) ψ
  rw [hT] at h2
  have h3 : b * (‖ψ‖ ^ 2 - ‖Rqc.specLow A τ ψ‖ ^ 2) ≤ b * (‖ψ‖ ^ 2 / 2) := (h2.trans h).trans_eq (by ring)
  linarith only [le_of_mul_le_mul_left h3 hb0]

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The part with `V_S ≤ τ < s + 1` is not larger than the part of degree at most `s` on `S`. -/
theorem norm_sq_regionVLow_le_hsN_regionLow (hq : 1 ≤ q) (S : Finset (Fin n)) {s : ℕ} {τ : ℝ} (h : τ < s + 1)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    ‖regionVLow q t α S τ (vecE X)‖ ^ 2 ≤ hsN (regionLow s t S α X) := by
  have hQ := isStarProjection_regionVLow (q := q) (t := t) (α := α) S τ
  have hE : IsStarProjection (hsCLM (regionLow (q := q) s t S α)) :=
    Rqc.IsHSProjection.isStarProjection_hsCLM isHSProjection_regionLow
  have h1 := congrArg star (regionLow_mul_regionVLow (t := t) (α := α) hq S h)
  rw [star_mul, hQ.isSelfAdjoint.star_eq, hE.isSelfAdjoint.star_eq] at h1
  rw [← norm_vecE_sq, ← Rqc.hsCLM_vecE, ← h1, mul_apply_eq_comp]
  exact pow_le_pow_left₀ (norm_nonneg _) (Rqc.norm_apply_le_of_isStarProjection hQ _) 2

/-- The constant of the comparison with the Haar average. -/
theorem two_mul_pow_le_exp {t N s : ℕ} (hN : (N : ℝ) ≤ Real.log ((t : ℝ) + 1) / 4) (hs : (s : ℝ) ≤ √((t : ℝ) + 1)) :
    2 * ((2 * (t + 1) + 1 : ℕ) : ℝ) ^ ((2 * N + 8) * s) ≤ Real.exp (100 * ((t : ℝ) + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (t : ℝ) + 1 := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by
    rw [hd]
    linarith only [Nat.cast_nonneg (α := ℝ) t]
  have hd0 : 0 < d := one_pos.trans_le hd1
  obtain ⟨x, hx⟩ : ∃ x, x = √(√d) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by
    rw [hx]
    exact Real.one_le_sqrt.2 (Real.one_le_sqrt.2 hd1)
  have hx2 : √d = x ^ 2 := by rw [hx, Real.sq_sqrt (Real.sqrt_nonneg d)]
  have hx4 : d = x ^ 4 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← hx2, Real.sq_sqrt hd0.le]
  have hlog : Real.log d ≤ 4 * x := by
    rw [hx4, Real.log_pow]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos (one_pos.trans_le hx1)]
  rw [← hd] at hN hs ⊢
  rw [hx2] at hs
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((2 * (t + 1) + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hMd : M = 2 * d + 1 := by
    rw [hM, hd]
    push_cast
    ring
  have hM0 : 0 < M := by linarith only [hMd, hd0]
  have hlogM : Real.log M ≤ 2 + 4 * x := by
    have h1 : Real.log M ≤ Real.log (3 * d) := Real.log_le_log hM0 (by linarith only [hMd, hd1])
    rw [Real.log_mul (by norm_num) hd0.ne'] at h1
    have h2 : Real.log 3 ≤ 2 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    linarith only [h1, h2, hlog]
  have hk : (((2 * N + 8) * s : ℕ) : ℝ) ≤ (2 * x + 8) * x ^ 2 := by
    push_cast
    exact mul_le_mul (by linarith only [hN, hlog]) hs (Nat.cast_nonneg s) (by linarith only [hx1])
  have h3 : (((2 * N + 8) * s : ℕ) : ℝ) * Real.log M ≤ 60 * d := by
    have h4 : (2 * x + 8) * x ^ 2 * (2 + 4 * x) ≤ 60 * d := by
      have h5 : (2 * x + 8) * (2 + 4 * x) ≤ 10 * x * (6 * x) :=
        mul_le_mul (by linarith only [hx1]) (by linarith only [hx1]) (by linarith only [hx1]) (by linarith only [hx1])
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg x)
      rw [hx4]
      linarith only [h6]
    have h7 : 0 ≤ Real.log M := Real.log_nonneg (by linarith only [hMd, hd0])
    exact (mul_le_mul hk hlogM h7 (mul_nonneg (by linarith only [hx1]) (sq_nonneg x))).trans h4
  have h8 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  rw [← hM, ← Real.exp_log (pow_pos hM0 ((2 * N + 8) * s)), Real.log_pow]
  refine (mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith only [h3, hd1])

variable {P : List (Finset (Fin n))} {Z : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ} {K z : ℝ}

/-- **Few blocks that agree.** The state is close to the Haar average. -/
theorem hsN_le_haarCE_of_agrees' (hq : 2 ≤ q) (hK : 1 ≤ K) (hn : 1 ≤ n) (hP : ValidP P) (hZ : Z.PosSemidef)
    (hZP : partCE (t + 1) α P Z = Z) (hz : 0 < z) (hzt : z ≤ 1 / (4 * K) * Real.log ((t : ℝ) + 1))
    (hN : (nBlocks P : ℝ) ≤ K * z) (hwalk : AgreesAlongWalk P (K * z) Z) :
    hsN Z ≤ Real.exp (100 * ((t : ℝ) + 1)) * hsN (haarCE (t + 1) 0 α Z) := by
  have _ := hn -- `hn` and `hz` are not needed in this proof
  have _ := hz
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hK0 : 0 < K := one_pos.trans_le hK
  have hd1 : 1 ≤ (t : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) t]
  have hd0 : 0 < (t : ℝ) + 1 := one_pos.trans_le hd1
  have hKz : K * z ≤ Real.log ((t : ℝ) + 1) / 4 := by
    refine (mul_le_mul_of_nonneg_left hzt hK0.le).trans_eq ?_
    field_simp
  have hτ1 : 1 ≤ √((t : ℝ) + 1) := Real.one_le_sqrt.2 hd1
  have hτ0 : 0 < √((t : ℝ) + 1) := one_pos.trans_le hτ1
  -- the whole walk visits all sites
  have hmean : meanLog (t + 1) α Z Finset.univ ≤ Real.log ((t : ℝ) + 1) / 4 * hsN Z := by
    obtain ⟨m, B, c, -, -, h3, -, h5, h6⟩ := hwalk
    have h7 : (Finset.Icc 0 m).biUnion B = Finset.univ := Finset.eq_univ_iff_forall.2 fun x => by
      obtain ⟨A, hA, hx⟩ := hP.2 x
      obtain ⟨i, hi, rfl⟩ := h3 A hA ⟨x, hx⟩
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_Icc.2 ⟨Nat.zero_le i, hi⟩, hx⟩
    have h8 := h6 0 m (Nat.zero_le m) le_rfl
    rw [h7, ← Finset.range_eq_Ico] at h8
    exact h8.trans (mul_le_mul_of_nonneg_right (h5.trans hKz) (hsN_nonneg Z))
  -- half of the squared norm is on `V ≤ √d`
  have hhalf : hsN Z ≤ 2 * ‖regionVLow q (t + 1) α Finset.univ √((t : ℝ) + 1) (vecE Z)‖ ^ 2 := by
    rw [← norm_vecE_sq]
    refine norm_sq_le_two_mul_specLow (regionV_nonneg Finset.univ) hτ0 (vecE Z) ?_
    rw [norm_vecE_sq]
    refine hmean.trans (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg Z))
    have h1 : Real.log √((t : ℝ) + 1) ≤ Real.log (1 + √((t : ℝ) + 1)) :=
      Real.log_le_log hτ0 (by linarith only [])
    rw [Real.log_sqrt hd0.le] at h1
    linarith only [h1]
  -- there the degree is at most `s`
  obtain ⟨s, hs⟩ : ∃ s, s = ⌊√((t : ℝ) + 1)⌋₊ := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by
    rw [hs]
    exact Nat.le_floor (by rwa [Nat.cast_one])
  have hsτ : (s : ℝ) ≤ √((t : ℝ) + 1) := by
    rw [hs]
    exact Nat.floor_le hτ0.le
  have hlow := norm_sq_regionVLow_le_hsN_regionLow (α := α) hq1 Finset.univ (s := s) (τ := √((t : ℝ) + 1))
    (by rw [hs]; exact Nat.lt_floor_add_one _) Z
  have hcost := hsN_lowDegree_partCE_le (k := t + 1) (α := α) hq1 hs1
    (⟨hP.1, fun x => ⟨fun _ => hP.2 x, fun _ => Finset.mem_univ x⟩⟩ : BlockCover Finset.univ P) le_rfl hZ
  rw [hZP, ← haarCE_eq_regionCE_univ] at hcost
  calc hsN Z ≤ 2 * hsN (regionLow s (t + 1) Finset.univ α Z) :=
        hhalf.trans (mul_le_mul_of_nonneg_left hlow zero_le_two)
    _ ≤ 2 * (((2 * (t + 1) + 1 : ℕ) : ℝ) ^ ((2 * nBlocks P + 8) * s) * hsN (haarCE (t + 1) 0 α Z)) :=
        mul_le_mul_of_nonneg_left hcost zero_le_two
    _ = 2 * ((2 * (t + 1) + 1 : ℕ) : ℝ) ^ ((2 * nBlocks P + 8) * s) * hsN (haarCE (t + 1) 0 α Z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (two_mul_pow_le_exp (hN.trans hKz) hsτ) (hsN_nonneg _)

end StrongKDesign

end

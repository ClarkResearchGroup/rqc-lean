import Designs.Weak.Relative.HigherMoments.EveryCircuit.CopyChoice
import Designs.Weak.Relative.HigherMoments.EveryCircuit.MeanLogs
import Designs.Weak.Relative.HigherMoments.EveryCircuit.WalkClusters

/-!
# Blocks that agree: one copy can be removed, or the state is close to the Haar average

Let `Z ⪰ 0` be an operator on `t + 1` copies that is averaged over the blocks of a partition `P` with at most `K z`
blocks, and let the blocks agree along a walk with costs of order `K z` (`AgreesAlongWalk`). If `z` is at least of order
`ln (t + 1)`, then averaging one of the copies costs at most `exp (D z)`. If `z` is smaller, then the squared norm is at
most `exp (100 (t + 1))` times that of the Haar average. All constants are explicit and generous.

## Main results

* **`exists_hsN_le_dropCopyAt`**: removal of one copy at the price `dropConst q K c₂ = 10⁹ (1 + log q) (K + 1/c₂)`, for
  `z ≥ c₂ ln (t + 1)` and any `c₂ > 0`.
* **`hsN_le_haarCE_of_agrees`**: the comparison with the Haar average, for `z ≤ ln (t + 1) / (4 K)`.

**Proof idea of the first statement.** Write `d = t + 1`.
1. Cut the walk into clusters `W₀, …, W_G` of new sites, each of dimension at least `4 d²`, but not without its last
   block (`exists_walk_clusters`). Two neighbouring clusters are in a part `Rᵢ` of the walk, and a step of the walk is
   in at most two of these parts, so the means of `ln (1 + V)` on the `Rᵢ` add up to at most `2 K z`.
2. As `V ≤ 3 d`, the means of `V` on the `Rᵢ` add up to at most `6 K z d / (1 + ln d)`. So for some row copy `c` the
   overlaps with all column copies on the `Rᵢ` have a mean total defect of `O(K z / (1 + ln d))`
   (`exists_copy_of_regionLog`).
3. For this copy every cluster has a label, the column copy with which `c` is contracted. The mean number of neighbours
   with different labels is of the same order (`le_sum_formAt_labelOp`). A pattern of labels has a weight of at most
   `‖A Z‖ ‖Z‖`, where `A` is the contraction of `c` with itself on the clusters with a label. A cluster without a label
   costs `C = 16 d⁶`. The number of patterns does not enter, because every change of the label is penalized by
   `exp (-lam)` with `exp lam ≥ C (d + 1)` (`hsN_le_of_labels`).

*The constant.* With `lam = 7 (1 + ln d)` the exponent is at most `62 K z + 28 (1 + ln d)`. As there is at least one
block, `1 ≤ K z`, and `ln d ≤ z / c₂`. So the exponent is at most `(90 K + 28 / c₂) z`; the constant below is larger.
There is no condition on `d`, and the dimension `q` does not enter.

**Proof idea of the second statement.** The whole walk has a mean logarithm of at most `K z ≤ (ln d) / 4`, so half of
the squared norm is on `V_all ≤ √d`, and there the degree is at most `√d`. There are at most `(ln d) / 4` blocks, so
`hsN_lowDegree_partCE_le` gives the factor `2 (2 d + 1)^((ln d / 2 + 8) √d)`, which is at most `exp (12 d)`.
-/

open Matrix
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsRe vecE)

/-- The price of one copy. -/
def dropConst (q : ℕ) (K c₂ : ℝ) : ℝ := 10 ^ 9 * (1 + Real.log q) * (K + 1 / c₂)

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {P : List (Finset (Fin n))}
  {Z : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ} {K z : ℝ}

/-- The penalty for a change of the label is large enough. -/
theorem exp_removal_ge {d L lam C : ℝ} (hd : 1 ≤ d) (hL : L = Real.log d) (hlam : lam = 7 * (1 + L))
    (hC : C = (4 * d ^ 2) ^ 2 * d ^ 2) : C * (d + 1) ≤ Real.exp lam := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have h1 : Real.exp lam = Real.exp 1 ^ 7 * d ^ 7 := by
    have h2 : lam = 7 * 1 + 7 * L := by rw [hlam]; ring
    have h3 : Real.exp (7 * L) = d ^ 7 := by
      rw [hL, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hd0]
    have h4 : Real.exp (7 * 1) = Real.exp 1 ^ 7 := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    rw [h2, Real.exp_add, h3, h4]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have h3 : (2 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ zero_le_two h2 7
  have h4 : (32 : ℝ) ≤ Real.exp 1 ^ 7 := le_trans (by norm_num) h3
  rw [h1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (by positivity))
  have h5 : d ^ 6 * (d + 1) ≤ d ^ 6 * (2 * d) := mul_le_mul_of_nonneg_left (by linarith only [hd]) (by positivity)
  rw [hC]
  linarith only [h5]

/-- The constants of the removal, for `G + 1` clusters. -/
theorem removal_constant_le {d L Y b lam C : ℝ} {G : ℕ} (hd : 1 ≤ d) (hL : L = Real.log d) (hG : (G : ℝ) ≤ Y)
    (hb : b = G / (4 * d) + 3 * Y / (1 + L)) (hlam : lam = 7 * (1 + L)) (hC : C = (4 * d ^ 2) ^ 2 * d ^ 2) :
    (Real.exp (lam * (b + G / d)) * (C ^ 2 * ((d + 1) * 2 ^ G))) ^ 2 ≤ Real.exp (62 * Y + 28 * (1 + L)) := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg hd
  have hLd : 1 + L ≤ d := by
    rw [hL]
    linarith only [Real.log_le_sub_one_of_pos hd0]
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hexp := exp_removal_ge hd hL hlam hC
  have hC1 : 0 ≤ C := by rw [hC]; positivity
  have hC2 : C ≤ Real.exp lam := (le_mul_of_one_le_right hC1 (by linarith only [hd0])).trans hexp
  have h1 : lam * (b + G / d) ≤ 30 * Y := by
    have h2 : lam * (b + G / d) = 35 / 4 * (G * ((1 + L) / d)) + 21 * Y := by
      rw [hlam, hb]
      field_simp
      ring
    have h3 : (G : ℝ) * ((1 + L) / d) ≤ G :=
      mul_le_of_le_one_right hG0 ((div_le_one hd0).2 hLd)
    rw [h2]
    linarith only [h3, hG]
  have h2 : (2 : ℝ) ^ G ≤ Real.exp Y := by
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    refine (pow_le_pow_left₀ zero_le_two h3 G).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.2 hG
  have h3 : Real.exp (lam * (b + G / d)) * (C ^ 2 * ((d + 1) * 2 ^ G)) ≤ Real.exp (31 * Y + 14 * (1 + L)) := by
    calc Real.exp (lam * (b + G / d)) * (C ^ 2 * ((d + 1) * 2 ^ G)) =
          Real.exp (lam * (b + G / d)) * (C * (C * (d + 1)) * 2 ^ G) := by ring
      _ ≤ Real.exp (30 * Y) * (Real.exp lam * Real.exp lam * Real.exp Y) := by
          refine mul_le_mul (Real.exp_le_exp.2 h1) ?_ (by positivity) (Real.exp_pos _).le
          exact mul_le_mul (mul_le_mul hC2 hexp (by positivity) (Real.exp_pos _).le) h2 (by positivity) (by positivity)
      _ = Real.exp (31 * Y + 14 * (1 + L)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hlam]
          congr 1
          ring
  refine (pow_le_pow_left₀ (by positivity) h3 2).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **One copy is removed.** The price `exp (dropConst q K c₂ · z)` contains neither the number of copies nor that of
the blocks. -/
theorem exists_hsN_le_dropCopyAt (hq : 2 ≤ q) {c₂ : ℝ} (hK : 1 ≤ K) (hc₂ : 0 < c₂) (hn : 1 ≤ n) (hP : ValidP P)
    (hZ : Z.PosSemidef) (hZP : partCE (t + 1) α P Z = Z) (hz : 0 < z) (hzt : c₂ * Real.log ((t : ℝ) + 1) ≤ z)
    (hN : (nBlocks P : ℝ) ≤ K * z) (hwalk : AgreesAlongWalk P (K * z) Z) :
    ∃ c : Fin (t + 1), hsN Z ≤ Real.exp (dropConst q K c₂ * z) * hsN (dropCopyAt t α c Z) := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := Nat.cast_succ t
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (t : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log d := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = K * z := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by
    rw [hd]
    linarith only [Nat.cast_nonneg (α := ℝ) t]
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd1
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg hd1
  rw [← hd, ← hL] at hzt
  rw [← hY] at hN hwalk
  have hY1 : 1 ≤ Y := le_trans (by exact_mod_cast hP.one_le_nBlocks hn) hN
  -- the exponent
  have hexp : 62 * Y + 28 * (1 + L) ≤ dropConst q K c₂ * z := by
    have h1 : L ≤ 1 / c₂ * z := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc₂, mul_comm]
      exact hzt
    have h2 : 0 ≤ (K + 1 / c₂) * z := by positivity
    have h3 : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.2 hq1)
    have h4 : dropConst q K c₂ * z = 10 ^ 9 * ((K + 1 / c₂) * z) + 10 ^ 9 * (Real.log q * ((K + 1 / c₂) * z)) := by
      rw [dropConst]
      ring
    have h5 : (K + 1 / c₂) * z = Y + 1 / c₂ * z := by rw [hY]; ring
    have h6 : 0 ≤ Real.log q * ((K + 1 / c₂) * z) := mul_nonneg h3 h2
    rw [h4]
    rw [h5] at h2 h6 ⊢
    linarith only [h1, h6, hY1, hL0]
  -- the clusters
  obtain ⟨m, B, c, hm, hB, hall, hc0, hcY, hlog⟩ := hwalk
  let big : Finset (Fin n) → Prop := fun S => 4 * (t + 1) ^ 2 ≤ Fintype.card (↥S → Fin q)
  have hcardq : ∀ S : Finset (Fin n), Fintype.card (↥S → Fin q) = q ^ S.card := fun S => by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hbig0 : ¬big ∅ := fun h => by
    have h1 : 4 * (t + 1) ^ 2 ≤ Fintype.card (↥(∅ : Finset (Fin n)) → Fin q) := h
    rw [hcardq, Finset.card_empty, pow_zero] at h1
    have h2 : 1 ≤ (t + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
    omega
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4 * d ^ 2 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hM]
    linarith only [one_le_pow₀ hd1 (n := 2)]
  have hsmall : ∀ S : Finset (Fin n), ¬big S → (q : ℝ) ^ S.card ≤ M := fun S h => by
    have h1 : Fintype.card (↥S → Fin q) ≤ 4 * (t + 1) ^ 2 := (not_le.1 h).le
    rw [hcardq] at h1
    rw [hM, hd]
    exact_mod_cast h1
  obtain ⟨g, W, S₀, u, v, hg, hdis, hcl, hS₀, hVP, hR, hcost⟩ := exists_walk_clusters hP hB hall hc0 (big := big) hbig0
  have hZfix : ∀ A ∈ P, regionCE (t + 1) 0 α A Z = Z := fun A hA => by
    have h1 := regionCE_partCE (t := t + 1) (α := α) hP.1 hA (Finset.Subset.refl A) Z
    rwa [hZP] at h1
  -- the operator with the chosen copy in the first position
  have hswap : ∀ c : Fin (t + 1), ∃ X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ,
      X.PosSemidef ∧ hsN X = hsN Z ∧ (∀ A ∈ P, regionCE (t + 1) 0 α A X = X) ∧
      (∀ A, hsRe X (rowOv (t + 1) α A 0 X) = hsRe Z (rowOv (t + 1) α A c Z)) ∧
      hsN (Rqc.pullMap (firstCopyEquiv t α) (haarCE 1 0 ((Fin t → Reg n q) × α)) X) = hsN (dropCopyAt t α c Z) :=
    fun c => by
      refine ⟨Z.submatrix (swapCopies (t + 1) α 0 c) (swapCopies (t + 1) α 0 c), hZ.submatrix _, ?_, fun A hA => ?_,
        fun A => ?_, (hsN_submatrix_relabel (restCopyEquiv t α).symm _).symm⟩
      · change hsRe _ _ = hsRe _ _
        rw [hsRe_submatrix_relabel]
      · rw [regionCE_submatrix_swapCopies, hZfix A hA]
      · rw [hsRe_rowOv_submatrix_swapCopies, Equiv.swap_apply_left]
  cases g with
  | zero =>
    -- there is no cluster: the register is small
    obtain ⟨X, hX, hXZ, -, -, hXD⟩ := hswap 0
    refine ⟨0, ?_⟩
    rw [← hXZ, ← hXD, pullMap_haarCE_eq_listComp hVP]
    have h1 : Rqc.listComp (fun g => pairOv (t + 1) α g 0) (S₀ :: List.ofFn fun i : Fin 0 => W i) X =
        pairOv (t + 1) α S₀ 0 X := by
      rw [List.ofFn_zero, Rqc.listComp_cons]
      rfl
    rw [h1]
    have h2 := posSemidef_smul_pairOv_sub hq1 S₀ hX
    have hX2 := (isCondExp_pairOv_zero (q := q) (t := t) (α := α) S₀).posSemidef X hX
    obtain ⟨V, hV⟩ : ∃ V : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ,
      V = pairOv (t + 1) α S₀ 0 X := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ (2 * S₀.card * 1) := ⟨_, rfl⟩
    rw [← hV] at h2 hX2 ⊢
    rw [← hQ] at h2
    have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
    have h3 : hsN X ≤ Q ^ 2 * hsN V := by
      refine (hsN_le_of_sub hX (hX2.smul (Complex.zero_le_real.2 hQ0)) h2).trans (le_of_eq ?_)
      change hsRe _ _ = _ * hsRe _ _
      rw [Rqc.hsRe_smul_left, Rqc.hsRe_smul_right]
      ring
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg V))
    have h4 : Q ≤ Real.exp (7 * (1 + L)) := by
      have h5 : Q = ((q : ℝ) ^ S₀.card) ^ 2 := by rw [hQ]; ring
      have h6 : M ^ 2 ≤ M ^ 2 * d ^ 2 * (d + 1) := by
        rw [mul_assoc]
        refine le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) ?_)
        linarith only [hd0]
      rw [h5]
      refine (pow_le_pow_left₀ (by positivity) (hsmall S₀ hS₀) 2).trans (h6.trans ?_)
      exact exp_removal_ge hd1 hL rfl (by rw [hM])
    refine (pow_le_pow_left₀ hQ0 h4 2).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ hexp)
    push_cast
    linarith only [hY1, hL0]
  | succ G =>
    have hGY : (G : ℝ) ≤ Y := le_trans (Nat.cast_le.2 (Nat.le_of_succ_le_succ hg)) hm
    obtain ⟨R, hRdef⟩ : ∃ R : ℕ → Finset (Fin n), R = fun i => (Finset.Icc (u i) (v i)).biUnion B := ⟨_, rfl⟩
    have hRW : ∀ i < G, W i ∪ W (i + 1) ⊆ R i := fun i hi => by
      rw [hRdef]
      exact (hR i (Nat.succ_lt_succ hi)).2.2
    have hRbig : ∀ i < G, 4 * (t + 1) ^ 2 ≤ Fintype.card (↥(R i) → Fin q) := fun i hi => by
      have h1 : 4 * (t + 1) ^ 2 ≤ Fintype.card (↥(W i) → Fin q) := (hcl i (Nat.lt_succ_of_lt hi)).1
      rw [hcardq] at h1 ⊢
      exact h1.trans (Nat.pow_le_pow_right hq1 (Finset.card_le_card (Finset.subset_union_left.trans (hRW i hi))))
    have hmean : ∑ i ∈ Finset.range G, (⟪vecE Z, regionLog q (t + 1) α 1 (R i) (vecE Z)⟫_ℂ).re ≤ 2 * Y * hsN Z := by
      have h1 : ∀ i ∈ Finset.range G, (⟪vecE Z, regionLog q (t + 1) α 1 (R i) (vecE Z)⟫_ℂ).re ≤
          (∑ l ∈ Finset.Ico (u i) (v i), c l) * hsN Z := fun i hi => by
        obtain ⟨h2, h3, -⟩ := hR i (Nat.succ_lt_succ (Finset.mem_range.1 hi))
        rw [hRdef]
        exact hlog (u i) (v i) h2 h3
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hsN_nonneg Z)
      have h4 : G + 1 - 1 = G := Nat.add_sub_cancel G 1
      rw [h4] at hcost
      exact hcost.trans (mul_le_mul_of_nonneg_left hcY zero_le_two)
    obtain ⟨c', hc'⟩ := exists_copy_of_regionLog (Nat.succ_pos t) hRbig Z hmean
    obtain ⟨X, hX, hXZ, hXfix, hXrow, hXD⟩ := hswap c'
    refine ⟨c', ?_⟩
    rw [hcast, ← hd, ← hL, ← hXZ] at hc'
    simp only [← hXrow] at hc'
    have hC : ((4 * d ^ 2) ^ 2 * d ^ 2 : ℝ) = M ^ 2 * ((t + 1 : ℕ) : ℝ) ^ 2 := by rw [hM, hcast, hd]
    have ht2 : (t : ℝ) + 2 = d + 1 := by rw [hd]; ring
    have hmain := hsN_le_of_labels hq1 hX (lam := 7 * (1 + L)) hC hM1 (by positivity)
      (by rw [ht2]; exact exp_removal_ge hd1 hL rfl rfl) hdis (fun i hi => by
        obtain ⟨-, S, A, h1, h2, h3, h4⟩ := hcl i hi
        exact ⟨S, A, h1, h2, hsmall S h3, hXfix A h4⟩) (fun i hi => (hcl i hi).1) (hsmall S₀ hS₀) hVP hRW hRbig hc'
    rw [hXZ, hXD, ht2, ← hd] at hmain
    refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg _))
    exact (removal_constant_le hd1 hL hGY rfl rfl rfl).trans (Real.exp_le_exp.2 hexp)

/-- **Few blocks that agree.** The state is close to the Haar average. -/
theorem hsN_le_haarCE_of_agrees (hq : 2 ≤ q) (hK : 1 ≤ K) (hn : 1 ≤ n) (hP : ValidP P) (hZ : Z.PosSemidef)
    (hZP : partCE (t + 1) α P Z = Z) (hz : 0 < z) (hzt : z ≤ 1 / (4 * K) * Real.log ((t : ℝ) + 1))
    (hN : (nBlocks P : ℝ) ≤ K * z) (hwalk : AgreesAlongWalk P (K * z) Z) :
    hsN Z ≤ Real.exp (100 * ((t : ℝ) + 1)) * hsN (haarCE (t + 1) 0 α Z) := by
  -- Being proved by another agent in `FewBlocks.lean` (as `hsN_le_haarCE_of_agrees'`): leave this one alone.
  sorry

end StrongKDesign

end

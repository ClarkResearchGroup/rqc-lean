import Designs.Weak.Relative.HigherMoments.OneCopy.AverageOneCopy

/-!
# One copy can be removed at a price that does not contain the degree

Part B of the plan. Consider a partition into blocks and groups and an operator `Y ⪰ 0` on `t + 1` copies. Either the
projection to degree at most `s` on the groups makes the squared norm smaller by a factor `exp (-Λ)`, or there is one
copy such that averaging this copy costs a factor `(2(t+1))^(20 · groups)` and a constant for each block. The number
of groups occurs with a logarithm and the number of blocks without. In `hsN_partCE_succ_le` the price is
`(t+1)^(2 · blocks)`.

## Main definitions and results

* `dropCopyAt t α c Y`: average the copy `c` of `t + 1` copies and count it as part of the reference. This is
  `dropCopy` after the copies `0` and `c` are exchanged.
* **`hsN_groupCE_le_or_exists_dropCopyAt`**: the alternative above (Lemma R).

**Proof.** For a group `g` of dimension `N` and a copy `c` let `R c`, with `0 ≤ R c ≤ 1 + t / N`, be the sum of the
contractions of the row index of the copy `c` on `g` with the column indices of all copies (`rowOv`). The Casimir
operator of `g` divided by `N` is `2 (t + 1) - 2 ∑ R c` up to a small error, and it is of order `s` on operators of
degree at most `s`. Suppose that the first alternative fails.

1. Smoothing with the resolvent of the Casimir operators gives an operator `X ⪰ 0` with almost the same projection, for
   which the sum over the groups of the Casimir operators, weighted by the numbers of blocks, has mean at most of order
   `s Λ` (`exists_smoothed_operator`). So the defects `1 - R c` of one copy `c` add up to at most of order
   `s Λ / (t + 1)` (`exists_copy_small_defect`).
2. Jensen's inequality for the exponential function shows that the product over the groups of `R c`, plus small
   constants, keeps the fraction `exp (-O(s Λ log (t+1) / (t+1)))` of `X`. By the Cauchy–Schwarz inequality for a
   positive block matrix this also holds for the average of the copy `c` over the groups, up to a power of `t + 1` for
   each group (`hsN_le_hsN_listComp_pairOv`).
3. The constants cost a power of `t + 1` for each group, because `X` is fixed by the averages over the blocks
   (`hsN_listComp_largeGroups_le`). Groups of dimension less than `4 (t+1)²` are averaged at the same price.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsRe)

variable {n q : ℕ}

section

variable (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- Average the copy `c` of `t + 1` copies, and count it as part of the reference. -/
def dropCopyAt (c : Fin (t + 1)) (Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    Matrix (PReg n q t 0 × (Reg n q × α)) (PReg n q t 0 × (Reg n q × α)) ℂ :=
  dropCopy t α (Y.submatrix (swapCopies (t + 1) α 0 c) (swapCopies (t + 1) α 0 c))

variable {t α} {Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ}

theorem posSemidef_dropCopyAt (c : Fin (t + 1)) (hY : Y.PosSemidef) : (dropCopyAt t α c Y).PosSemidef :=
  posSemidef_dropCopy t α (hY.submatrix _)

/-- The average over a region acts on all copies in the same way, so it commutes with exchanging copies. -/
theorem regionCE_submatrix_swapCopies (t : ℕ) (c c' : Fin t) (A : Finset (Fin n))
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    regionCE t 0 α A (X.submatrix (swapCopies t α c c') (swapCopies t α c c')) =
      (regionCE t 0 α A X).submatrix (swapCopies t α c c') (swapCopies t α c c') := by
  obtain ⟨P, hP⟩ : ∃ P : PReg n q t 0 × α ≃ PReg n q t 0 × α, P = swapCopies t α c c' := ⟨_, rfl⟩
  have hu : ∀ u : UG (↥A → Fin q),
      ((parRepA t 0 α).comp (regionRep A) u : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ).submatrix P P =
        ((parRepA t 0 α).comp (regionRep A) u : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) := fun u => by
    ext x y
    rw [hP]
    refine (parRepA_zero_apply t (regionRep A u) (swapCopies t α c c' x) (swapCopies t α c c' y)).trans
      (Eq.trans ?_ (parRepA_zero_apply t (regionRep A u) x y).symm)
    exact congrArg (· * (1 : Matrix α α ℂ) x.2 y.2) (Equiv.prod_comp (Equiv.swap c c').symm fun m =>
      (regionRep A u : Matrix (Reg n q) (Reg n q) ℂ) (x.1.1 m) (y.1.1 m))
  let T : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
    { toFun := fun X => X.submatrix P P
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← hP]
  refine (Rqc.map_groupTwirl (haar (↥A → Fin q)) (π := (parRepA t 0 α).comp (regionRep A))
    (σ := (parRepA t 0 α).comp (regionRep A)) T (fun u Y => ?_) X).symm
  change (_ * Y * _).submatrix P P = _ * Y.submatrix P P * _
  rw [← Matrix.submatrix_mul_equiv _ _ P P P, ← Matrix.submatrix_mul_equiv _ _ P P P, ← Matrix.conjTranspose_submatrix,
    hu]

theorem dropCopyAt_regionCE (c : Fin (t + 1)) (A : Finset (Fin n)) :
    dropCopyAt t α c (regionCE (t + 1) 0 α A Y) = regionCE t 0 (Reg n q × α) A (dropCopyAt t α c Y) := by
  unfold dropCopyAt
  rw [← regionCE_submatrix_swapCopies, dropCopy_regionCE]

theorem dropCopyAt_partCE (c : Fin (t + 1)) (P : List (Finset (Fin n))) :
    dropCopyAt t α c (partCE (t + 1) α P Y) = partCE t (Reg n q × α) P (dropCopyAt t α c Y) := by
  induction P generalizing Y with
  | nil => rfl
  | cons A P ih => rw [siteTw_partCE_cons (t + 1) α, ih, dropCopyAt_regionCE, siteTw_partCE_cons t (Reg n q × α)]

theorem dropCopyAt_chanList (c : Fin (t + 1)) (l : List (Edge n)) :
    dropCopyAt t α c (chanList (t + 1) 0 α l Y) = chanList t 0 (Reg n q × α) l (dropCopyAt t α c Y) := by
  induction l generalizing Y with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, gateCE_eq_regionCE_pair, gateCE_eq_regionCE_pair,
      dropCopyAt_regionCE]

/-- The squared norm of the Haar average does not increase when a copy is averaged. -/
theorem hsN_haarCE_dropCopyAt_le (c : Fin (t + 1)) :
    hsN (haarCE t 0 (Reg n q × α) (dropCopyAt t α c Y)) ≤ hsN (haarCE (t + 1) 0 α Y) := by
  refine (hsN_haarCE_dropCopy_le t α _).trans (le_of_eq ?_)
  rw [haarCE_eq_regionCE_univ, regionCE_submatrix_swapCopies]
  exact hsN_submatrix_relabel _ _

end

theorem SiteInvariant.map_dropCopyAt {t : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ} (h : SiteInvariant (t + 1) α Y)
    (c : Fin (t + 1)) : SiteInvariant t (Reg n q × α) (dropCopyAt t α c Y) := fun x => by
  rw [← dropCopyAt_regionCE, h x]

/-- The constants in Lemma R. -/
theorem removeCopy_constant_le {d N sΛ : ℝ} (hd : 1 ≤ d) (hN : 0 ≤ N) (hNs : N ≤ sΛ) {m G : ℕ} (hmG : m ≤ G) :
    Real.exp (4 * (m * Real.log 4 + 8 / 3 * Real.log d * ((N + 13 / 5 * sΛ) / (2 * d)))) *
        (((d ^ 2 + 1) ^ 2) ^ m * (((2 * d) ^ 4) ^ G) ^ 2) ≤
      Real.exp (20 * G * Real.log (2 * d) + (24 * sΛ + N) * Real.log d / d) := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have h2d : 1 ≤ 2 * d := by linarith only [hd]
  have hLd : 0 ≤ Real.log d / d := div_nonneg (Real.log_nonneg hd) hd0.le
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log d / d := ⟨_, rfl⟩
  -- the exponent
  have h1 : 4 * (m * Real.log 4 + 8 / 3 * Real.log d * ((N + 13 / 5 * sΛ) / (2 * d))) =
      m * (4 * Real.log 4) + 16 / 3 * (N + 13 / 5 * sΛ) * y := by
    rw [hy]
    ring
  have h2 : 16 / 3 * (N + 13 / 5 * sΛ) * y ≤ (24 * sΛ + N) * Real.log d / d := by
    rw [mul_div_assoc, ← hy]
    refine mul_le_mul_of_nonneg_right ?_ (by rw [hy]; exact hLd)
    linarith only [hN, hNs]
  have h3 : Real.exp (m * (4 * Real.log 4)) = 256 ^ m := by
    have h4 : 4 * Real.log 4 = ((4 : ℕ) : ℝ) * Real.log 4 := by rw [Nat.cast_ofNat]
    rw [Real.exp_nat_mul, h4, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  -- the powers
  have h4 : 256 * (d ^ 2 + 1) ^ 2 ≤ (2 * d) ^ 12 := by
    have h5 : d ^ 2 + 1 ≤ 2 * d ^ 2 := by linarith only [one_le_pow₀ (n := 2) hd]
    have h6 : (d ^ 2 + 1) ^ 2 ≤ (2 * d ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
    have h7 : d ^ 4 ≤ d ^ 12 := pow_le_pow_right₀ hd (by norm_num)
    have h8 : 0 ≤ d ^ 12 := by positivity
    calc 256 * (d ^ 2 + 1) ^ 2 ≤ 256 * (2 * d ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h6 (by norm_num)
      _ = 1024 * d ^ 4 := by ring
      _ ≤ 4096 * d ^ 12 := by linarith only [h7, h8]
      _ = (2 * d) ^ 12 := by ring
  have h5 : 256 ^ m * (((d ^ 2 + 1) ^ 2) ^ m * (((2 * d) ^ 4) ^ G) ^ 2) ≤ Real.exp (20 * G * Real.log (2 * d)) := by
    have h6 : (256 * (d ^ 2 + 1) ^ 2) ^ m ≤ ((2 * d) ^ 12) ^ G :=
      (pow_le_pow_left₀ (by positivity) h4 m).trans (pow_le_pow_right₀ (one_le_pow₀ h2d) hmG)
    have h7 : 20 * (G : ℝ) * Real.log (2 * d) = ((20 * G : ℕ) : ℝ) * Real.log (2 * d) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [h7, Real.exp_nat_mul, Real.exp_log (by positivity)]
    calc 256 ^ m * (((d ^ 2 + 1) ^ 2) ^ m * (((2 * d) ^ 4) ^ G) ^ 2) =
          (256 * (d ^ 2 + 1) ^ 2) ^ m * (((2 * d) ^ 4) ^ G) ^ 2 := by
          rw [mul_pow (256 : ℝ) ((d ^ 2 + 1) ^ 2) m, mul_assoc]
      _ ≤ ((2 * d) ^ 12) ^ G * (((2 * d) ^ 4) ^ G) ^ 2 := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = (2 * d) ^ (20 * G) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
  rw [h1, Real.exp_add, Real.exp_add, h3]
  calc 256 ^ m * Real.exp (16 / 3 * (N + 13 / 5 * sΛ) * y) * (((d ^ 2 + 1) ^ 2) ^ m * (((2 * d) ^ 4) ^ G) ^ 2) =
        256 ^ m * (((d ^ 2 + 1) ^ 2) ^ m * (((2 * d) ^ 4) ^ G) ^ 2) *
          Real.exp (16 / 3 * (N + 13 / 5 * sΛ) * y) := by ring
    _ ≤ Real.exp (20 * G * Real.log (2 * d)) * Real.exp ((24 * sΛ + N) * Real.log d / d) :=
      mul_le_mul h5 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le

/-- The number of large groups is at most the number of nonempty groups. -/
theorem length_largeGroups_le {t : ℕ} (S : GroupState n) : (largeGroups q (t + 1) S).length ≤ nBlocks S.groups := by
  rw [largeGroups, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun g _ h => decide_eq_true ?_
  rintro rfl
  have h1 : 4 * (t + 1) ^ 2 ≤ Fintype.card (↥(∅ : Finset (Fin n)) → Fin q) := of_decide_eq_true h
  have h2 : Fintype.card (↥(∅ : Finset (Fin n)) → Fin q) = 1 := by simp
  have h3 : 1 ≤ (t + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  rw [h2] at h1
  linarith only [h1, h3]

/-- **Lemma R: remove one copy.** Let `Y ⪰ 0` be an operator on `t + 1` copies, `S` a state with `N` blocks and `G`
groups, `1 ≤ s ≤ t + 1` a degree and `Λ ≥ 0`. Then the squared norm of the projection of `Y` to the state `S` is at most
`exp (N - Λ)` times that of the averages over the blocks, or there is a copy `c` such that it is at most
`exp (N + 20 G log (2 (t+1)) + (24 s Λ + N) log (t+1) / (t+1))` times the squared norm of the averages over the blocks
after the copy `c` has been averaged. There is no condition on the sizes of the groups. -/
theorem hsN_groupCE_le_or_exists_dropCopyAt (hq : 2 ≤ q) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t + 1) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (S : GroupState n) {α : Type} [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ} (hY : Y.PosSemidef) :
    hsN (groupCE s (t + 1) α S Y) ≤
        Real.exp (nBlocks S.blocks - Λ) * hsN (partCE (t + 1) α S.blocks Y) ∨
      ∃ c : Fin (t + 1), hsN (groupCE s (t + 1) α S Y) ≤
        Real.exp (nBlocks S.blocks + 20 * nBlocks S.groups * Real.log (2 * ((t : ℝ) + 1)) +
            (24 * s * Λ + nBlocks S.blocks) * Real.log ((t : ℝ) + 1) / ((t : ℝ) + 1)) *
          hsN (partCE t (Reg n q × α) S.blocks (dropCopyAt t α c Y)) := by
  have hN0 : (0 : ℝ) ≤ nBlocks S.blocks := Nat.cast_nonneg _
  rcases le_or_gt Λ (nBlocks S.blocks) with hΛN | hΛN
  · left
    exact (hsN_groupCE_le s S Y).trans
      (le_mul_of_one_le_left (hsN_nonneg _) (Real.one_le_exp (sub_nonneg.2 hΛN)))
  rcases le_or_gt (hsN (groupCE s (t + 1) α S Y))
    (Real.exp (nBlocks S.blocks - Λ) * hsN (partCE (t + 1) α S.blocks Y)) with hle | hlt
  · exact Or.inl hle
  right
  -- the smoother operator and the choice of the copy
  obtain ⟨X, hX, hXfix, hX1, hX2, hX3⟩ := exists_smoothed_operator hs hst S hΛN hY hlt
  obtain ⟨c, hc⟩ := exists_copy_small_defect (t := t + 1) (Nat.le_add_left 1 t)
    (w := fun g => (blockCount S g : ℝ)) (fun g => Nat.cast_nonneg _) (l := largeGroups q (t + 1) S)
    (fun g hg => (mem_largeGroups hg).2) (sum_blockCount_largeGroups_le (t + 1) S) X
  refine ⟨c, ?_⟩
  obtain ⟨X', hX'⟩ : ∃ X' : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ,
      X' = X.submatrix (swapCopies (t + 1) α 0 c) (swapCopies (t + 1) α 0 c) := ⟨_, rfl⟩
  have hxx : hsRe X' X' = hsRe X X := by rw [hX', hsRe_submatrix_relabel]
  have hNX : hsN X' = hsN X := hxx
  have hX'psd : X'.PosSemidef := by
    rw [hX']
    exact hX.submatrix _
  have hX'fix : ∀ A ∈ S.blocks, regionCE (t + 1) 0 α A X' = X' := fun A hA => by
    rw [hX', regionCE_submatrix_swapCopies, hXfix A hA]
  have hrow : ∀ g, hsRe X (rowOv (t + 1) α g c X) = hsRe X' (rowOv (t + 1) α g 0 X') := fun g => by
    rw [hX', hsRe_rowOv_submatrix_swapCopies, Equiv.swap_apply_left]
  have hd1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.succ_pos t)
  have hd0 : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hd1
  simp only [hrow, ← hxx] at hc
  rw [← hNX] at hX1 hX2
  -- the average of the copy `c` over the groups
  have hdef : ((largeGroups q (t + 1) S).map fun g => (blockCount S g : ℝ) *
      ((1 + (((t + 1 : ℕ) : ℝ) - 1) / Fintype.card (↥g → Fin q)) * hsRe X' X' -
        hsRe X' (rowOv (t + 1) α g 0 X'))).sum ≤
      (nBlocks S.blocks + 13 / 5 * (s * Λ)) / (2 * ((t + 1 : ℕ) : ℝ)) * hsRe X' X' := by
    refine hc.trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : hsN X' = hsRe X' X' := rfl
    rw [h1] at hX2
    linarith only [hX2]
  have hA := hsN_le_hsN_listComp_pairOv (l := largeGroups q (t + 1) S) hX'psd 0
    (S.validP_groups.1.sublist (List.filter_sublist : (largeGroups q (t + 1) S).Sublist S.groups))
    (fun g hg => lt_of_lt_of_le (by positivity) (mem_largeGroups hg).2) (b := fun g => (blockCount S g : ℝ))
    (fun g => Nat.cast_nonneg _) hdef
  have hB := hsN_listComp_largeGroups_le (one_le_two.trans hq) S hX'psd hX'fix
  -- the average of the copy `c` over the register commutes with the smoothing
  have hD : hsN (Rqc.pullMap (firstCopyEquiv t α) (haarCE 1 0 ((Fin t → Reg n q) × α)) X') ≤
      hsN (partCE t (Reg n q × α) S.blocks (dropCopyAt t α c Y)) := by
    let T : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ →ₗ[ℂ]
        Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ :=
      { toFun := fun X => X.submatrix (swapCopies (t + 1) α 0 c) (swapCopies (t + 1) α 0 c)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 := hX3 (Rqc.pullMap (firstCopyEquiv t α) (haarCE 1 0 ((Fin t → Reg n q) × α)) ∘ₗ T) fun g hg Z => by
      have h2 : T (refCas (t + 1) α g Z) = refCas (t + 1) α g (T Z) := (refCas_submatrix_swapCopies 0 c Z).symm
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h2, pullMap_haarCE_eq_listComp S.validP_groups,
        pullMap_haarCE_eq_listComp S.validP_groups]
      exact (Rqc.comm_listComp (F := refCas (t + 1) α g) (fun g' hg' Z' =>
        (refCas_pairOv_comm (eq_or_disjoint_of_mem S.validP_groups.1 hg' hg) 0 Z').symm) (T Z)).symm
    have h3 : (Rqc.pullMap (firstCopyEquiv t α) (haarCE 1 0 ((Fin t → Reg n q) × α)) ∘ₗ T) X =
        Rqc.pullMap (firstCopyEquiv t α) (haarCE 1 0 ((Fin t → Reg n q) × α)) X' := by
      rw [hX']
      rfl
    rw [h3] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← dropCopyAt_partCE]
    exact (hsN_submatrix_relabel (restCopyEquiv t α).symm _).symm
  -- the constants
  have hsΛ : (nBlocks S.blocks : ℝ) ≤ s * Λ :=
    hΛN.le.trans (le_mul_of_one_le_left hΛ (Nat.one_le_cast.2 hs))
  have hconst := removeCopy_constant_le hd1 hN0 hsΛ (length_largeGroups_le (q := q) (t := t) S)
  have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := Nat.cast_succ t
  obtain ⟨D, hDdef⟩ : ∃ D, D = hsN (partCE t (Reg n q × α) S.blocks (dropCopyAt t α c Y)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; exact hsN_nonneg _
  rw [← hDdef] at hD ⊢
  have hchain : hsN X' ≤ Real.exp (20 * nBlocks S.groups * Real.log (2 * ((t + 1 : ℕ) : ℝ)) +
      (24 * (s * Λ) + nBlocks S.blocks) * Real.log ((t + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) * D := by
    refine (hA.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hB.trans (mul_le_mul_of_nonneg_left hD (by positivity))) (by positivity)) (Real.exp_pos _).le)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hconst hD0)
    ring
  refine (hX1.trans (mul_le_mul_of_nonneg_left hchain (Real.exp_pos _).le)).trans (le_of_eq ?_)
  rw [← mul_assoc, ← Real.exp_add, hcast]
  congr 2
  ring

end StrongKDesign

end

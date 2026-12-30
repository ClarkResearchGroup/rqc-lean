import Designs.Weak.Relative.HigherMoments.OneCopy.ReferenceLift
import RqcLean.Analysis.ExpLog

/-!
# A state in which one copy overlaps with the others on all groups at once

Let `S` be a partition into blocks and groups, `Y ⪰ 0` an operator on `t` copies and `Y'` its average over the blocks.
Suppose that the projection of `Y'` to degree at most `s` on the groups keeps more than the fraction `exp (N - Λ)` of
the squared norm, where `N` is the number of blocks. This file replaces `Y'` by a smoother operator `X ⪰ 0` with
nearly the same projection, in which the Casimir operators of the groups are small in the mean. Then there is one copy
whose overlap with all copies (`rowOv`) is close to one on all groups at once, in the mean.

## Main definitions and results

* `blockCount S g`: the number of nonempty blocks inside the group `g`; `largeGroups q t S`: the groups of dimension
  at least `4 t²`; `casSum t α w l`: the sum of `w g • refCas t α g` over a list of regions;
* `sum_blockCount_le`: the numbers `blockCount S g` add up to at most the number of blocks;
* **`exists_smoothed_operator`**: the operator `X`, with
  `⟨X, ∑_g blockCount S g • refCas g X⟩ ≤ (13/5) s Λ ‖X‖²` over the large groups;
* **`exists_copy_small_defect`**: a copy `c` for which the sum over the groups of the defects
  `blockCount S g ((1 + (t - 1) / N_g) ‖X‖² - ⟨X, rowOv g c X⟩)` is at most `1 / (2 t)` times the sum of the above mean
  and `N ‖X‖²`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsRe)

variable {n q : ℕ}

/-! ## Lists -/

/-- Two members of a list of pairwise disjoint sets are equal or disjoint. -/
theorem eq_or_disjoint_of_mem {l : List (Finset (Fin n))} (hl : l.Pairwise Disjoint) {A B : Finset (Fin n)}
    (hA : A ∈ l) (hB : B ∈ l) : A = B ∨ Disjoint A B := by
  induction l with
  | nil => exact absurd hA List.not_mem_nil
  | cons C l ih =>
    obtain ⟨hC, hl⟩ := List.pairwise_cons.1 hl
    rcases List.mem_cons.1 hA with rfl | hA
    · rcases List.mem_cons.1 hB with rfl | hB
      · exact Or.inl rfl
      · exact Or.inr (hC B hB)
    · rcases List.mem_cons.1 hB with rfl | hB
      · exact Or.inr (hC A (by assumption)).symm
      · exact ih hl hA hB

/-- At most one of several disjoint sets contains a given nonempty set. -/
theorem sum_subset_indicator_le {l : List (Finset (Fin n))} (hl : l.Pairwise Disjoint) {A : Finset (Fin n)}
    (hA : A ≠ ∅) : (l.map fun g => if A ⊆ g then 1 else 0).sum ≤ 1 := by
  induction l with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    exact Nat.zero_le 1
  | cons g l ih =>
    obtain ⟨hg, hl⟩ := List.pairwise_cons.1 hl
    rw [List.map_cons, List.sum_cons]
    by_cases h : A ⊆ g
    · have h0 : (l.map fun g => if A ⊆ g then 1 else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hx
        refine ite_eq_right fun h' => hA ?_
        have h1 : A ≤ ⊥ := (le_inf h h').trans (hg g' hg').le_bot
        exact le_bot_iff.1 h1
      rw [h0, ite_eq_left h]
    · rw [ite_eq_right h, zero_add]
      exact ih hl

/-- The number of nonempty blocks of `S` inside `g`. -/
def blockCount (S : GroupState n) (g : Finset (Fin n)) : ℕ := nBlocks (S.blocks.filter fun A => decide (A ⊆ g))

/-- **Every block is counted in at most one of several disjoint regions.** -/
theorem sum_blockCount_le (S : GroupState n) {l : List (Finset (Fin n))} (hl : l.Pairwise Disjoint) :
    (l.map (blockCount S)).sum ≤ nBlocks S.blocks := by
  have key : ∀ P : List (Finset (Fin n)),
      (l.map fun g => nBlocks (P.filter fun A => decide (A ⊆ g))).sum ≤ nBlocks P := by
    intro P
    induction P with
    | nil =>
      refine le_of_eq_of_le (List.sum_eq_zero fun x hx => ?_) (Nat.zero_le _)
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
      rfl
    | cons A P ih =>
      have h1 : ∀ g : Finset (Fin n), nBlocks ((A :: P).filter fun B => decide (B ⊆ g)) =
          nBlocks (P.filter fun B => decide (B ⊆ g)) + if A = ∅ then 0 else if A ⊆ g then 1 else 0 := fun g => by
        by_cases h : A ⊆ g
        · have hf : (A :: P).filter (fun B => decide (B ⊆ g)) = A :: P.filter fun B => decide (B ⊆ g) :=
            List.filter_cons_of_pos (decide_eq_true h)
          rw [hf, nBlocks_cons, ite_eq_left h]
        · have h0 : A ≠ ∅ := fun h0 => h (h0 ▸ Finset.empty_subset g)
          have hf : (A :: P).filter (fun B => decide (B ⊆ g)) = P.filter fun B => decide (B ⊆ g) :=
            List.filter_cons_of_neg fun h' => h (of_decide_eq_true h')
          rw [hf, ite_eq_right h0, ite_eq_right h, add_zero]
      simp only [h1]
      rw [List.sum_map_add, nBlocks_cons]
      refine Nat.add_le_add ih ?_
      by_cases h0 : A = ∅
      · simp [h0]
      · simp only [h0, ite_false]
        exact sum_subset_indicator_le hl h0
  exact key S.blocks

variable (q) in
/-- The groups of `S` of dimension at least `4 t²`. -/
def largeGroups (t : ℕ) (S : GroupState n) : List (Finset (Fin n)) :=
  S.groups.filter fun g => decide (4 * t ^ 2 ≤ Fintype.card (↥g → Fin q))

theorem mem_largeGroups {t : ℕ} {S : GroupState n} {g : Finset (Fin n)} (hg : g ∈ largeGroups q t S) :
    g ∈ S.groups ∧ 4 * t ^ 2 ≤ Fintype.card (↥g → Fin q) := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hg
  exact ⟨h1, of_decide_eq_true h2⟩

theorem sum_blockCount_largeGroups_le (t : ℕ) (S : GroupState n) :
    ((largeGroups q t S).map fun g => (blockCount S g : ℝ)).sum ≤ nBlocks S.blocks := by
  have h1 := sum_blockCount_le S (S.validP_groups.1.sublist
    (List.filter_sublist (p := fun g : Finset (Fin n) => decide (4 * t ^ 2 ≤ Fintype.card (↥g → Fin q)))))
  have h2 : ∀ l : List (Finset (Fin n)),
      (l.map fun g => (blockCount S g : ℝ)).sum = (((l.map (blockCount S)).sum : ℕ) : ℝ) := by
    intro l
    induction l with
    | nil => rw [List.map_nil, List.map_nil, List.sum_nil, List.sum_nil, Nat.cast_zero]
    | cons g l ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, ih]
  rw [h2]
  exact Nat.cast_le.2 h1

/-- A block inside one group is inside or disjoint from every other group. -/
theorem GroupState.subset_or_disjoint (S : GroupState n) {A g : Finset (Fin n)} (hA : A ∈ S.blocks)
    (hg : g ∈ S.groups) :
    A ⊆ g ∨ Disjoint A g := by
  obtain ⟨g', hg', hAg⟩ := S.subset_group A hA
  rcases eq_or_disjoint_of_mem S.validP_groups.1 hg' hg with h | h
  · exact Or.inl (h ▸ hAg)
  · exact Or.inr (Finset.disjoint_of_subset_left hAg h)

/-! ## Weighted sums of Casimir operators -/

section CasSum

variable (t : ℕ) (α : Type*)

/-- The sum of the Casimir operators of the regions in `l`, with weights `w`. -/
def casSum (w : Finset (Fin n) → ℝ) (l : List (Finset (Fin n))) :
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  (l.map fun g => (w g : ℂ) • refCas t α g).sum

variable {t α} {w : Finset (Fin n) → ℝ} {l : List (Finset (Fin n))}

theorem casSum_cons (g : Finset (Fin n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    casSum t α w (g :: l) X = (w g : ℂ) • refCas t α g X + casSum t α w l X := by
  rw [casSum, List.map_cons, List.sum_cons]
  rfl

theorem casSum_comm {Ψ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (h : ∀ g ∈ l, ∀ X, Ψ (refCas t α g X) = refCas t α g (Ψ X))
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : Ψ (casSum t α w l X) = casSum t α w l (Ψ X) := by
  induction l with
  | nil => exact map_zero Ψ
  | cons g l ih =>
    rw [casSum_cons, casSum_cons, map_add, map_smul, h g List.mem_cons_self,
      ih fun g' hg' => h g' (List.mem_cons_of_mem g hg')]

theorem hsRe_casSum [Fintype α] (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsRe X (casSum t α w l X) = (l.map fun g => w g * hsRe X (refCas t α g X)).sum := by
  induction l with
  | nil =>
    change (Xᴴ * 0).trace.re = 0
    rw [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  | cons g l ih => rw [casSum_cons, Rqc.hsRe_add_right, Rqc.hsRe_smul_right, ih, List.map_cons, List.sum_cons]

theorem isPosGenerator_casSum [Fintype α] [DecidableEq α] (hw : ∀ g, 0 ≤ w g) :
    Rqc.IsPosGenerator (casSum (q := q) t α w l) := by
  induction l with
  | nil => exact Rqc.IsPosGenerator.zero
  | cons g l ih =>
    have h : casSum (q := q) t α w (g :: l) = (w g : ℂ) • refCas t α g + casSum t α w l :=
      LinearMap.ext fun X => casSum_cons g X
    rw [h]
    exact ((isPosGenerator_refCas g).smul (hw g)).add ih

end CasSum

/-! ## The smoother operator -/

section Smooth

variable {s t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The projections to low degree on the groups commute. -/
theorem regionLow_groups_comm (S : GroupState n) : ∀ g ∈ S.groups, ∀ g' ∈ S.groups,
    ∀ X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
      regionLow s t g α (regionLow s t g' α X) = regionLow s t g' α (regionLow s t g α X) := fun _ hg _ hg' X =>
  regionLow_regionLow_comm ((eq_or_disjoint_of_mem S.validP_groups.1 hg' hg).imp (fun h => h.le) id) X

/-- **A smoother operator with nearly the same projection.** Let the projection to low degree of the averages over the
blocks keep more than the fraction `exp (N - Λ)` of the squared norm, where `N < Λ` is the number of blocks. Then there
is an operator `X ⪰ 0`, fixed by the averages over the blocks, with squared norm at least `exp (-N)` times that of the
projection, for which the sum of the Casimir operators of the large groups `g`, with weights `blockCount S g`, has mean
at most `(13/5) s Λ`. The norm of `Ψ X` is at most that of the averages under `Ψ`, for every `Ψ` that commutes with
the Casimir operators of the groups. -/
theorem exists_smoothed_operator (hs : 1 ≤ s) (hst : s ≤ t) {Λ : ℝ} (S : GroupState n)
    (hΛ : (nBlocks S.blocks : ℝ) < Λ) {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef)
    (hlt : Real.exp (nBlocks S.blocks - Λ) * hsN (partCE t α S.blocks Y) < hsN (groupCE s t α S Y)) :
    ∃ X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, X.PosSemidef ∧
      (∀ A ∈ S.blocks, regionCE t 0 α A X = X) ∧
      hsN (groupCE s t α S Y) ≤ Real.exp (nBlocks S.blocks) * hsN X ∧
      hsRe X (casSum t α (fun g => (blockCount S g : ℝ)) (largeGroups q t S) X) ≤ 13 / 5 * s * Λ * hsN X ∧
      ∀ Ψ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
        (∀ g ∈ S.groups, ∀ Z, Ψ (refCas t α g Z) = refCas t α g (Ψ Z)) →
          hsN (Ψ X) ≤ hsN (Ψ (partCE t α S.blocks Y)) := by
  have hsum := sum_blockCount_largeGroups_le (q := q) t S
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = nBlocks S.blocks := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  rw [← hN] at hΛ hlt hsum ⊢
  have hΛ0 : 0 < Λ := lt_of_le_of_lt hN0 hΛ
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one hs1
  have ht : 1 ≤ t := hs.trans hst
  obtain ⟨W, hW⟩ : ∃ W, W = casSum (q := q) t α (fun g => (blockCount S g : ℝ)) (largeGroups q t S) := ⟨_, rfl⟩
  rw [← hW]
  have hWgen : Rqc.IsPosGenerator W := by
    rw [hW]
    exact isPosGenerator_casSum fun g => Nat.cast_nonneg _
  have hWcomm : ∀ Ψ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ]
      Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
      (∀ g ∈ S.groups, ∀ Z, Ψ (refCas t α g Z) = refCas t α g (Ψ Z)) → ∀ Z, Ψ (W Z) = W (Ψ Z) := fun Ψ hΨ Z => by
    rw [hW]
    exact casSum_comm (fun g hg => hΨ g (mem_largeGroups hg).1) Z
  -- the projection to low degree on the groups
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = Rqc.listComp (fun g => regionLow (q := q) s t g α) S.groups := ⟨_, rfl⟩
  have hlow := regionLow_groups_comm (q := q) (s := s) (t := t) (α := α) S
  have hQ : Rqc.IsHSProjection Q := by
    rw [hQdef]
    exact Rqc.isHSProjection_listComp (fun _ _ => isHSProjection_regionLow) hlow
  have hQW : ∀ X, Q (W X) = W (Q X) := fun X => by
    rw [hQdef]
    refine (Rqc.comm_listComp (F := W) (fun g hg Z => ?_) X).symm
    refine (hWcomm (regionLow s t g α) (fun g' hg' Z => ?_) Z).symm
    exact (refCas_regionLow_comm ((eq_or_disjoint_of_mem S.validP_groups.1 hg hg').imp (fun h => h.le) id) s Z).symm
  have hQM : ∀ X, hsRe (Q X) (W (Q X)) ≤ 5 / 2 * s * N * hsRe (Q X) (Q X) := fun X => by
    obtain ⟨U, hU⟩ : ∃ U, U = Q X := ⟨_, rfl⟩
    have hUl : ∀ g ∈ S.groups, regionLow s t g α U = U :=
      (Rqc.listComp_eq_self_iff (fun _ _ => isHSProjection_regionLow) hlow U).1 (by
        rw [← hQdef, hU]
        exact hQ.idem X)
    have hu : 0 ≤ 5 / 2 * s * hsRe U U := mul_nonneg (by positivity) (Rqc.hsRe_self_nonneg U)
    rw [← hU, hW, hsRe_casSum]
    have h1 : ((largeGroups q t S).map fun g => (blockCount S g : ℝ) * hsRe U (refCas t α g U)).sum ≤
        ((largeGroups q t S).map fun g => (blockCount S g : ℝ) * (5 / 2 * s * hsRe U U)).sum :=
      List.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left
        (hsRe_refCas_le hst ht (mem_largeGroups hg).2 (hUl g (mem_largeGroups hg).1)) (Nat.cast_nonneg _)
    rw [List.sum_map_mul_right] at h1
    refine (h1.trans (mul_le_mul_of_nonneg_right hsum hu)).trans (le_of_eq ?_)
    ring
  -- the step size and the number of steps
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈100 * Λ⌉₊ + 1 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact Nat.succ_pos _
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmΛ : 100 * Λ ≤ m := by
    rw [hm, Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (5 * (s : ℝ) * m)⁻¹ := ⟨_, rfl⟩
  have h5 : (0 : ℝ) < 5 * s * m := by positivity
  have hb0 : 0 ≤ b := by rw [hb]; exact inv_nonneg.2 h5.le
  have hb1 : b * (5 * s * m) = 1 := by rw [hb]; exact inv_mul_cancel₀ h5.ne'
  have hpow : (1 + b * (5 / 2 * s * N)) ^ (2 * m) ≤ Real.exp N := by
    have h1 : 0 ≤ b * (5 / 2 * s * N) := mul_nonneg hb0 (by positivity)
    refine (Rqc.one_add_pow_le_exp_nat_mul (by linarith only [h1]) (2 * m)).trans (le_of_eq ?_)
    congr 1
    calc ((2 * m : ℕ) : ℝ) * (b * (5 / 2 * s * N)) = b * (5 * s * m) * N := by push_cast; ring
      _ = N := by rw [hb1, one_mul]
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = partCE t α S.blocks Y := ⟨_, rfl⟩
  have hQY : groupCE s t α S Y = Q Y' := by rw [hQdef, hY']; rfl
  have hYpsd : Y'.PosSemidef := by
    rw [hY']
    exact (isCondExp_partCE t α S.validP_blocks.1).posSemidef Y hY
  rw [← hY', hQY] at hlt
  rw [← hY', hQY]
  have hlt' : (1 + b * (5 / 2 * s * N)) ^ (2 * m) * (Real.exp (-Λ) * hsRe Y' Y') < hsRe (Q Y') (Q Y') := by
    have h1 : 0 ≤ Real.exp (-Λ) * hsRe Y' Y' := mul_nonneg (Real.exp_pos _).le (Rqc.hsRe_self_nonneg Y')
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow h1) (lt_of_eq_of_lt ?_ hlt)
    rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
    rfl
  obtain ⟨Z, hZ, hZ1, hZ2, hZ3⟩ :=
    hWgen.exists_smoothing hQ hQW hb0 (by positivity : 0 ≤ 5 / 2 * s * N) hQM hm0 hYpsd hlt'
  have hz : 0 ≤ hsRe Z Z := Rqc.hsRe_self_nonneg Z
  refine ⟨Z, hZ, fun A hA => ?_, hZ1.trans (mul_le_mul_of_nonneg_right hpow hz), ?_,
    fun Ψ hΨ => (hZ3 Ψ (hWcomm Ψ hΨ)).1⟩
  · refine (hZ3 (regionCE t 0 α A) (hWcomm _ fun g hg Z =>
      (refCas_regionCE_comm (S.subset_or_disjoint hA hg) Z).symm)).2 ?_
    rw [hY']
    exact regionCE_partCE t α S.validP_blocks.1 hA (Finset.Subset.refl A) Y
  · -- the mean of the Casimir operators
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Λ / m := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hxm : x * m = Λ := by rw [hx]; exact div_mul_cancel₀ Λ hmR.ne'
    have hx1 : x ≤ 1 / 100 := by
      rw [hx, div_le_iff₀ hmR]
      linarith only [hmΛ]
    have he : Real.exp x - 1 ≤ 101 / 100 * x := by
      have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := x) (by
        rw [abs_of_nonneg hx0]
        linarith only [hx1]))).2
      have h2 := mul_le_mul_of_nonneg_left hx1 hx0
      rw [← sq] at h2
      linarith only [h1, h2]
    obtain ⟨E, hE⟩ : ∃ E, E = hsRe Z (W Z) := ⟨_, rfl⟩
    obtain ⟨z, hzdef⟩ : ∃ z, z = hsRe Z Z := ⟨_, rfl⟩
    have hNz : hsN Z = z := by rw [hzdef]; rfl
    rw [← hx, ← hE, ← hzdef] at hZ2
    rw [← hE, hNz]
    rw [← hzdef] at hz
    have h1 := hZ2.trans (mul_le_mul_of_nonneg_right he hz)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 5 * s * m / 2)
    have h3 : 5 * s * m / 2 * (2 * b * E) = E := by
      calc 5 * s * m / 2 * (2 * b * E) = b * (5 * s * m) * E := by ring
        _ = E := by rw [hb1, one_mul]
    have h4 : 5 * s * m / 2 * (101 / 100 * x * z) = 101 / 40 * (s * Λ * z) := by
      rw [← hxm]
      ring
    have h6 : 0 ≤ s * Λ * z := by positivity
    rw [h3, h4] at h2
    linarith only [h2, h6]

end Smooth

/-! ## The choice of the copy -/

/-- A sum over a finite type and a sum over a list can be exchanged. -/
theorem sum_list_sum_comm {ι κ : Type*} [Fintype ι] (l : List κ) (f : ι → κ → ℝ) :
    ∑ i, (l.map (f i)).sum = (l.map fun k => ∑ i, f i k).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero]
  | cons k l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- **One copy has a small defect on all groups at once.** -/
theorem exists_copy_small_defect {t : ℕ} (ht : 1 ≤ t) {α : Type*} [Fintype α] {w : Finset (Fin n) → ℝ}
    (hw : ∀ g, 0 ≤ w g) {l : List (Finset (Fin n))} (hl : ∀ g ∈ l, 4 * t ^ 2 ≤ Fintype.card (↥g → Fin q)) {N : ℝ}
    (hN : (l.map w).sum ≤ N) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    ∃ c : Fin t, (l.map fun g => w g * ((1 + ((t : ℝ) - 1) / Fintype.card (↥g → Fin q)) * hsRe X X -
        hsRe X (rowOv t α g c X))).sum ≤ (N * hsRe X X + hsRe X (casSum t α w l X)) / (2 * t) := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht1
  have htn : 0 < t := ht
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = hsRe X X := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact Rqc.hsRe_self_nonneg X
  rw [← hx]
  -- the sum over all copies for one group
  have h1 : ∀ g ∈ l, ∑ c, w g * ((1 + ((t : ℝ) - 1) / Fintype.card (↥g → Fin q)) * x - hsRe X (rowOv t α g c X)) ≤
      w g * (1 / 2 * x + 1 / 2 * hsRe X (refCas t α g X)) := fun g hg => by
    have hcard : (4 * (t : ℝ) ^ 2) ≤ Fintype.card (↥g → Fin q) := by exact_mod_cast hl g hg
    have hpos : 0 < Fintype.card (↥g → Fin q) := lt_of_lt_of_le (by positivity) (hl g hg)
    have h2 := sum_hsRe_rowOv_ge (t := t) hpos X
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Fintype.card (↥g → Fin q) := ⟨_, rfl⟩
    rw [← hM, ← hx] at h2
    rw [← hM] at hcard ⊢
    have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hcard
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw g)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (t : ℝ) * (t - 1) / M ≤ 1 / 4 := by
      rw [div_le_iff₀ hM0]
      linarith only [hcard, ht0, sq (t : ℝ), mul_sub (t : ℝ) t 1, mul_one (t : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 hx0
    have h5 : (t : ℝ) * ((1 + ((t : ℝ) - 1) / M) * x) = t * x + t * (t - 1) / M * x := by ring
    rw [h5]
    linarith only [h2, h4]
  have h2 : ∑ c, (l.map fun g => w g * ((1 + ((t : ℝ) - 1) / Fintype.card (↥g → Fin q)) * x -
      hsRe X (rowOv t α g c X))).sum ≤ ∑ _c : Fin t, (N * x + hsRe X (casSum t α w l X)) / (2 * t) := by
    rw [sum_list_sum_comm l fun (c : Fin t) g => w g * ((1 + ((t : ℝ) - 1) / Fintype.card (↥g → Fin q)) * x -
      hsRe X (rowOv t α g c X))]
    refine (List.sum_le_sum h1).trans ?_
    have h3 : (l.map fun g => w g * (1 / 2 * x + 1 / 2 * hsRe X (refCas t α g X))).sum =
        1 / 2 * ((l.map w).sum * x) + 1 / 2 * (l.map fun g => w g * hsRe X (refCas t α g X)).sum := by
      clear h1 hN hl
      induction l with
      | nil => simp only [List.map_nil, List.sum_nil, zero_mul, mul_zero, add_zero]
      | cons g l ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    rw [h3, hsRe_casSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 := mul_le_mul_of_nonneg_right hN hx0
    have h5 : ∀ y : ℝ, (t : ℝ) * (y / (2 * t)) = 1 / 2 * y := fun y => by
      calc (t : ℝ) * (y / (2 * t)) = t / t * (1 / 2 * y) := by ring
        _ = 1 / 2 * y := by rw [div_self ht0.ne', one_mul]
    rw [h5]
    linarith only [h4]
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h2
  exact ⟨c, hc⟩

end StrongKDesign

end

import Designs.KCopies.Averages.RandomEdge
import Designs.Strong.Relative.RandomGateGap
import Designs.Weak.Relative.SecondMoments.WindowGap
import Misc.Designs.Sharpenings.SlowestGraphWeak.Statement

/-!
# The spectral gap of one gate on a random edge, for two copies

One gate acts on a random edge with law `w`, and every cut has weight at least `c`. On two copies the average over the
gate contracts every matrix without a Haar invariant part by the factor `1 - c weakGap q` in the Hilbert–Schmidt norm.
For a connected graph with `E` edges `c = 1/E`.

## Main results

* `wallPair_avgGate_le`: the bound `|a_S| ≤ b sin (π |S| / n)` on the pairings improves by the factor `1 - c weakGap q`.
* `hsN_untouched_le`: the part of a matrix that is not invariant at a site decays by the factor `1 - c`.
* **`hsN_avgGateCEw_two_le`**: the spectral gap.

## Proof of the gap

Let `Φ` be the average over one gate, `Y = Φ^m X`, and let `Z` be the image of `Y` under the twirls of all single sites.
The pairings of `Z` with the swaps are those of `Y`, so they are at most of order `(1 - c weakGap q)^m`, and they bound the
norm of `Z` (`exists_hsN_le_wallPair`). The norm of `Y - Z` is at most the sum over the sites of the norms of the parts that
are not invariant there, which is of order `(1 - c)^m`. So `‖Φ^m X‖² ≤ K (1 - c weakGap q)^(2m)`, where `K` does not depend
on `m`. As `Φ` is self-adjoint, the constant disappears (`le_mul_of_sq_le_mul_succ`).
-/

open Finset Matrix

noncomputable section

namespace StrongKDesign.SlowestGraphConstants

open StrongDesign

variable {n q : ℕ}

/-! ## Constants -/

private theorem one_sub_weakGap_eq (q : ℕ) : 1 - weakGap q = 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by
  have h : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  unfold weakGap
  rw [eq_div_iff h, sub_mul, one_mul, div_mul_cancel₀ _ h]
  ring

private theorem weakGap_nonneg' (q : ℕ) : 0 ≤ weakGap q := by
  unfold weakGap
  positivity

private theorem weakGap_lt_one' (hq : 2 ≤ q) : weakGap q < 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h : 0 < 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by positivity
  rw [← one_sub_weakGap_eq] at h
  linarith only [h]

/-- The factor of one random gate is positive. -/
theorem one_sub_mul_weakGap_pos (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c) :
    0 < 1 - c * weakGap q := by
  have h1 := weakGap_lt_one' hq
  have h2 := mul_le_mul_of_nonneg_right (IsCutBoundE.le_one hn hw) (weakGap_nonneg' q)
  linarith only [h1, h2]

/-- The rate of the reference problem on the cycle is at most `1 - weakGap q`. -/
theorem twoCopyRate_le (hq : 2 ≤ q) (hn : 2 ≤ n) : twoCopyRate q n ≤ 1 - weakGap q := by
  have _ := hq
  have _ := hn
  have h : (0 : ℝ) ≤ 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by positivity
  rw [one_sub_weakGap_eq]
  unfold twoCopyRate
  exact mul_le_of_le_one_right h (Real.cos_le_one _)

/-! ## The pairings -/

private theorem not_isConflict_of_iff {S : Finset (Fin n)} {e : Edge n} (he : e.1.1 ∈ S ↔ e.1.2 ∈ S) :
    ¬ IsConflict S e := by
  rintro (⟨h, h'⟩ | ⟨h, h'⟩)
  · exact h' (he.1 h)
  · exact h (he.2 h')

private theorem isConflict_of_not_iff {S : Finset (Fin n)} {e : Edge n} (he : ¬ (e.1.1 ∈ S ↔ e.1.2 ∈ S)) :
    IsConflict S e := by
  by_cases h : e.1.1 ∈ S
  · exact Or.inl ⟨h, fun h' => he (iff_of_true h h')⟩
  · exact Or.inr ⟨h, by_contra fun h' => he (iff_of_false h h')⟩

/-- The pairing with a swap is linear in the matrix. -/
theorem wallPair_avgGateCEw (w : Edge n → ℝ) (X : TwoMat n q) (S : Finset (Fin n)) :
    wallPair (avgGateCEw 2 0 Unit w X) S = ∑ e : Edge n, ((w e : ℝ) : ℂ) * wallPair (gateCE 2 0 Unit e X) S := by
  unfold wallPair
  rw [avgGateCEw_apply, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- One random gate improves the bound on the pairings. -/
theorem wallPair_avgGate_le (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} {c b : ℝ} (hw : IsCutBoundE w c) (hb : 0 ≤ b)
    {X : TwoMat n q} (hX : haarCE 2 0 Unit X = 0) (h : SineBound b X) :
    SineBound ((1 - c * weakGap q) * b) (avgGateCEw 2 0 Unit w X) := by
  intro S
  have hbs : 0 ≤ b * setSine S := mul_nonneg hb (setSine_nonneg S)
  by_cases hS : Absorbed S
  · rw [wallPair_eq_zero_of_absorbed ((haarCE_avgGateCEw 2 0 Unit w hw.2.1 X).trans hX) hS, norm_zero, mul_assoc]
    exact mul_nonneg (one_sub_mul_weakGap_pos hq hn hw).le hbs
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h' => hS (Or.inl h')
    have hu : S ≠ Finset.univ := fun h' => hS (Or.inr h')
    have h1 : ∀ e : Edge n, ‖((w e : ℝ) : ℂ) * wallPair (gateCE 2 0 Unit e X) S‖ ≤
        w e * (b * setSine S) - weakGap q * (b * setSine S) * (if (e.1.1 ∈ S ↔ e.1.2 ∈ S) then 0 else w e) := by
      intro e
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw.1 e)]
      split_ifs with he
      · rw [mul_zero, sub_zero, wallPair_gateCE_of_not_isConflict (not_isConflict_of_iff he)]
        exact mul_le_mul_of_nonneg_left (h S) (hw.1 e)
      · have h2 := h.norm_gateCE_le hq (isConflict_of_not_iff he)
        have h3 : twoCopyRate q n * b * setSine S ≤ (1 - weakGap q) * (b * setSine S) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (twoCopyRate_le hq hn) hbs
        have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (hw.1 e)
        linarith only [h4]
    have h5 := mul_le_mul_of_nonneg_left (hw.2.2.2 S hne hu) (mul_nonneg (weakGap_nonneg' q) hbs)
    rw [wallPair_avgGateCEw]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun e _ => h1 e).trans ?_)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2.1, ← Finset.mul_sum]
    linarith only [h5]

/-! ## The Hilbert–Schmidt norm of a weighted sum -/

section Norm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem hsNorm_zero' : hsNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [hsNorm, hsN]

private theorem hsNorm_smul' {c : ℝ} (hc : 0 ≤ c) (X : Matrix ι ι ℂ) : hsNorm ((c : ℂ) • X) = c * hsNorm X := by
  have h : hsN ((c : ℂ) • X) = c ^ 2 * hsN X := by
    change Rqc.hsRe ((c : ℂ) • X) ((c : ℂ) • X) = c ^ 2 * Rqc.hsRe X X
    rw [Rqc.hsRe_smul_left, Rqc.hsRe_smul_right]
    ring
  rw [hsNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, hsNorm]

/-- The triangle inequality for a sum with nonnegative weights. -/
private theorem hsNorm_sum_smul_le {v : κ → ℝ} (hv : ∀ i, 0 ≤ v i) (Z : κ → Matrix ι ι ℂ) :
    hsNorm (∑ i, ((v i : ℝ) : ℂ) • Z i) ≤ ∑ i, v i * hsNorm (Z i) := by
  classical
  have h : ∀ s : Finset κ, hsNorm (∑ i ∈ s, ((v i : ℝ) : ℂ) • Z i) ≤ ∑ i ∈ s, v i * hsNorm (Z i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hsNorm_zero']
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (hsNorm_add_le _ _).trans (add_le_add (hsNorm_smul' (hv i) (Z i)).le ih)
  exact h Finset.univ

end Norm

/-! ## The part that is not invariant at a site -/

/-- A gate away from the site `x` does not increase the part that is not invariant at `x`. -/
private theorem hsNorm_sub_gateCE_le {x : Fin n} {e : Edge n} (h1 : x ≠ e.1.1) (h2 : x ≠ e.1.2) (X : TwoMat n q) :
    hsNorm (gateCE 2 0 Unit e X - regionCE 2 0 Unit {x} (gateCE 2 0 Unit e X)) ≤
      hsNorm (X - regionCE 2 0 Unit {x} X) := by
  have hd : Disjoint ({x} : Finset (Fin n)) {e.1.1, e.1.2} := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact h1 h
    · exact h2 h
  have hc := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) 2 0 Unit hd) X
  simp only [LinearMap.comp_apply] at hc
  rw [gateCE_eq_regionCE_pair, hc, ← map_sub]
  exact hsNorm_le_of_hsN_le (hsN_map_le (isCondExp_regionCE 2 0 Unit _) _)

/-- After a gate at the site `x` the matrix is invariant at `x`. -/
private theorem hsNorm_sub_gateCE_eq_zero {x : Fin n} {e : Edge n} (h : x = e.1.1 ∨ x = e.1.2) (X : TwoMat n q) :
    hsNorm (gateCE 2 0 Unit e X - regionCE 2 0 Unit {x} (gateCE 2 0 Unit e X)) = 0 := by
  have hx : ({x} : Finset (Fin n)) ⊆ {e.1.1, e.1.2} := by
    rw [Finset.singleton_subset_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact h
  rw [gateCE_eq_regionCE_pair, siteTw_regionCE_subset_fix Unit 2 0 hx, sub_self, hsNorm_zero']

private theorem hsNorm_untouched_le (hn : 2 ≤ n) {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c) (x : Fin n)
    (X : TwoMat n q) :
    hsNorm (avgGateCEw 2 0 Unit w X - regionCE 2 0 Unit {x} (avgGateCEw 2 0 Unit w X)) ≤
      (1 - c) * hsNorm (X - regionCE 2 0 Unit {x} X) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨N, hN⟩ : ∃ N, N = hsNorm (X - regionCE 2 0 Unit {x} X) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact hsNorm_nonneg _
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), S = {x} := ⟨_, rfl⟩
  have hsum : avgGateCEw 2 0 Unit w X - regionCE 2 0 Unit {x} (avgGateCEw 2 0 Unit w X) =
      ∑ e : Edge n, ((w e : ℝ) : ℂ) •
        (gateCE 2 0 Unit e X - regionCE 2 0 Unit {x} (gateCE 2 0 Unit e X)) := by
    rw [avgGateCEw_apply, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [LinearMap.map_smul, smul_sub]
  have h1 : ∀ e : Edge n,
      w e * hsNorm (gateCE 2 0 Unit e X - regionCE 2 0 Unit {x} (gateCE 2 0 Unit e X)) ≤
        w e * N - N * (if (e.1.1 ∈ S ↔ e.1.2 ∈ S) then 0 else w e) := by
    intro e
    split_ifs with he
    · simp only [hS, Finset.mem_singleton] at he
      have h2 : x ≠ e.1.1 := fun h => e.2 (h.symm.trans (he.1 h.symm).symm)
      have h3 : x ≠ e.1.2 := fun h => e.2 ((he.2 h.symm).trans h)
      rw [mul_zero, sub_zero, hN]
      exact mul_le_mul_of_nonneg_left (hsNorm_sub_gateCE_le h2 h3 X) (hw.1 e)
    · simp only [hS, Finset.mem_singleton] at he
      have h2 : x = e.1.1 ∨ x = e.1.2 := by
        by_contra h
        exact he ⟨fun h' => absurd (Or.inl h'.symm) h, fun h' => absurd (Or.inr h'.symm) h⟩
      rw [hsNorm_sub_gateCE_eq_zero h2 X, mul_zero, mul_comm N, sub_self]
  have hS1 : S.Nonempty := by
    rw [hS]
    exact Finset.singleton_nonempty x
  have hS2 : S ≠ Finset.univ := by
    rw [hS]
    exact Finset.singleton_ne_univ x
  have h4 := mul_le_mul_of_nonneg_left (hw.2.2.2 S hS1 hS2) hN0
  rw [hsum, ← hN]
  refine (hsNorm_sum_smul_le hw.1 _).trans ((Finset.sum_le_sum fun e _ => h1 e).trans ?_)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2.1, ← Finset.mul_sum]
  linarith only [h4]

/-- The part of the matrix that is not invariant at the site `x` decays by the factor `1 - c` with every gate. -/
theorem hsN_untouched_le (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c) (x : Fin n)
    (X : TwoMat n q) :
    hsN (avgGateCEw 2 0 Unit w X - regionCE 2 0 Unit {x} (avgGateCEw 2 0 Unit w X)) ≤
      (1 - c) ^ 2 * hsN (X - regionCE 2 0 Unit {x} X) := by
  have _ := hq
  have h := pow_le_pow_left₀ (hsNorm_nonneg _) (hsNorm_untouched_le hn hw x X) 2
  rw [mul_pow, hsNorm_sq, hsNorm_sq] at h
  exact h

/-! ## Many gates -/

/-- The bound on the pairings after `m` random gates. -/
private theorem sineBound_annChanW (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} {c b : ℝ} (hw : IsCutBoundE w c)
    (hb : 0 ≤ b) {X : TwoMat n q} (hX : haarCE 2 0 Unit X = 0) (h : SineBound b X) (m : ℕ) :
    SineBound ((1 - c * weakGap q) ^ m * b) (annChanW 2 0 Unit w m X) := by
  induction m with
  | zero =>
    rw [annChanW_zero, pow_zero, one_mul]
    exact h
  | succ m ih =>
    rw [annChanW_succ, pow_succ', mul_assoc]
    exact wallPair_avgGate_le hq hn hw (mul_nonneg (pow_nonneg (one_sub_mul_weakGap_pos hq hn hw).le m) hb)
      ((haarCE_annChanW 2 0 Unit w hw.2.1 m X).trans hX) ih

/-- The part that is not invariant at the site `x` after `m` random gates. -/
private theorem hsNorm_untouched_annChanW_le (hn : 2 ≤ n) {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c) (x : Fin n)
    (X : TwoMat n q) (m : ℕ) :
    hsNorm (annChanW 2 0 Unit w m X - regionCE 2 0 Unit {x} (annChanW 2 0 Unit w m X)) ≤ (1 - c) ^ m * hsNorm X := by
  induction m with
  | zero =>
    rw [annChanW_zero, pow_zero, one_mul]
    exact hsNorm_le_of_hsN_le (hsN_sub_map_le (isCondExp_regionCE 2 0 Unit {x}) X)
  | succ m ih =>
    rw [annChanW_succ, pow_succ', mul_assoc]
    exact (hsNorm_untouched_le hn hw x _).trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (IsCutBoundE.le_one hn hw)))

/-- The product of the twirls of disjoint blocks changes a matrix by at most the sum of the changes by the blocks. -/
private theorem hsNorm_sub_partCE_le {δ : ℝ} (Y : TwoMat n q) {P : List (Finset (Fin n))} (hP : P.Pairwise Disjoint)
    (h : ∀ S ∈ P, hsNorm (Y - regionCE 2 0 Unit S Y) ≤ δ) :
    hsNorm (Y - partCE 2 Unit P Y) ≤ P.length * δ := by
  induction P with
  | nil =>
    have e : partCE 2 Unit [] Y = Y := rfl
    rw [e, sub_self, hsNorm_zero']
    simp
  | cons S P ih =>
    obtain ⟨-, hP'⟩ := List.pairwise_cons.1 hP
    have h1 := h S (List.mem_cons_self ..)
    have h2 := ih hP' fun T hT => h T (List.mem_cons_of_mem _ hT)
    have e : Y - partCE 2 Unit (S :: P) Y =
        partCE 2 Unit P (Y - regionCE 2 0 Unit S Y) + (Y - partCE 2 Unit P Y) := by
      rw [siteTw_partCE_cons, map_sub]
      abel
    have h3 : hsNorm (partCE 2 Unit P (Y - regionCE 2 0 Unit S Y)) ≤ hsNorm (Y - regionCE 2 0 Unit S Y) :=
      hsNorm_le_of_hsN_le (hsN_map_le (isCondExp_partCE 2 Unit hP') _)
    have h4 := hsNorm_add_le (partCE 2 Unit P (Y - regionCE 2 0 Unit S Y)) (Y - partCE 2 Unit P Y)
    rw [e, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [h1, h2, h3, h4]

/-- The twirls of single sites keep the pairings with the swaps. -/
private theorem wallPair_partCE {P : List (Finset (Fin n))} (hP : ∀ T ∈ P, ∃ x : Fin n, T = {x}) (Y : TwoMat n q)
    (S : Finset (Fin n)) : wallPair (partCE 2 Unit P Y) S = wallPair Y S := by
  induction P generalizing Y with
  | nil => rfl
  | cons T P ih =>
    obtain ⟨x, rfl⟩ := hP T (List.mem_cons_self ..)
    rw [siteTw_partCE_cons, ih fun T' hT' => hP T' (List.mem_cons_of_mem _ hT')]
    have h := (isCondExp_regionCE (n := n) (q := q) 2 0 Unit {x}).trace_mul (wallOp S) Y
    rw [regionCE_wallOp] at h
    exact h.symm

/-- The norm after `m` random gates, with a constant that does not depend on `m`. -/
private theorem exists_hsN_annChanW_le (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c)
    {X : TwoMat n q} (hX : haarCE 2 0 Unit X = 0) :
    ∃ K : ℝ, ∀ m : ℕ, hsN (annChanW 2 0 Unit w m X) ≤ K * ((1 - c * weakGap q) ^ 2) ^ m := by
  obtain ⟨C, hC⟩ := exists_hsN_le_wallPair n hq
  obtain ⟨b, hb, hbX⟩ := exists_sineBound hX
  have hl := one_sub_mul_weakGap_pos hq hn hw
  have hc1 := IsCutBoundE.le_one hn hw
  have hcg : 1 - c ≤ 1 - c * weakGap q :=
    sub_le_sub_left (mul_le_of_le_one_right hw.2.2.1 (weakGap_lt_one' hq).le) 1
  refine ⟨((singlesP n).length * hsNorm X + Real.sqrt |C| * b) ^ 2, fun m => ?_⟩
  have h1 := sineBound_annChanW hq hn hw hb hX hbX m
  have h2 : ∀ x : Fin n, hsNorm (annChanW 2 0 Unit w m X - regionCE 2 0 Unit {x} (annChanW 2 0 Unit w m X)) ≤
      (1 - c * weakGap q) ^ m * hsNorm X := fun x =>
    (hsNorm_untouched_annChanW_le hn hw x X m).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.2 hc1) hcg m) (hsNorm_nonneg X))
  have hP0 : 0 ≤ (1 - c * weakGap q) ^ m := pow_nonneg hl.le m
  rw [← pow_mul, mul_comm 2 m, pow_mul _ m 2]
  obtain ⟨p, hp⟩ : ∃ p, p = (1 - c * weakGap q) ^ m := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = annChanW 2 0 Unit w m X := ⟨_, rfl⟩
  simp only [← hp, ← hY] at h1 h2 hP0 ⊢
  have hmem : ∀ T ∈ singlesP n, ∃ x : Fin n, T = {x} := by
    intro T hT
    unfold singlesP at hT
    obtain ⟨x, -, hx⟩ := List.mem_map.1 hT
    exact ⟨x, hx.symm⟩
  have hmem' : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ singlesP n := fun x =>
    List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩
  have hdis := (validP_singlesP n).1
  have h3 : hsNorm (Y - partCE 2 Unit (singlesP n) Y) ≤ (singlesP n).length * (p * hsNorm X) := by
    refine hsNorm_sub_partCE_le Y hdis fun T hT => ?_
    obtain ⟨x, rfl⟩ := hmem T hT
    exact h2 x
  have h4 : hsN (partCE 2 Unit (singlesP n) Y) ≤ C * (p * b) ^ 2 := by
    refine hC _ (p * b) (fun x => regionCE_partCE 2 Unit hdis (hmem' x) (Finset.Subset.refl _) Y) fun S => ?_
    rw [wallPair_partCE hmem]
    exact (h1 S).trans (mul_le_of_le_one_right (mul_nonneg hP0 hb) (Real.sin_le_one _))
  have h5 : hsNorm (partCE 2 Unit (singlesP n) Y) ≤ Real.sqrt |C| * (p * b) := by
    rw [hsNorm]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hP0 hb), h4.trans ?_⟩
    rw [mul_pow (Real.sqrt |C|), Real.sq_sqrt (abs_nonneg C)]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
  have h6 := hsNorm_add_le (Y - partCE 2 Unit (singlesP n) Y) (partCE 2 Unit (singlesP n) Y)
  rw [sub_add_cancel] at h6
  have h7 : hsNorm Y ≤ ((singlesP n).length * hsNorm X + Real.sqrt |C| * b) * p :=
    (h6.trans (add_le_add h3 h5)).trans (le_of_eq (by ring))
  rw [← hsNorm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (hsNorm_nonneg Y) h7 2

/-! ## The gap -/

/-- **The spectral gap of one random gate for two copies.** -/
theorem hsN_avgGateCEw_two_le (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c)
    {X : TwoMat n q} (hX : haarCE 2 0 Unit X = 0) :
    hsN (avgGateCEw 2 0 Unit w X) ≤ (1 - c * weakGap q) ^ 2 * hsN X := by
  have hl := one_sub_mul_weakGap_pos hq hn hw
  rcases (hsN_nonneg X).eq_or_lt with hx | hx
  · have h1 : hsN (avgGateCEw 2 0 Unit w X) ≤ hsN X := by
      rw [avgGateCEw_apply]
      refine (hsN_sum_smul_le hw.1 hw.2.1 _).trans ((Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
        (hsN_map_le (isCondExp_gateCE 2 0 Unit e) X) (hw.1 e)).trans_eq ?_)
      rw [← Finset.sum_mul, hw.2.1, one_mul]
    exact h1.trans (hx.symm.le.trans (mul_nonneg (sq_nonneg _) (hsN_nonneg X)))
  · obtain ⟨K, hK⟩ := exists_hsN_annChanW_le hq hn hw hX
    have key := le_mul_of_sq_le_mul_succ (y := fun r => hsN (annChanW 2 0 Unit w (2 ^ r) X))
      (C := K / hsN X) (pow_pos hl 2) hx (fun r => hsN_nonneg _) (fun r => ?_) fun r => ?_
    · have e : annChanW 2 0 Unit w (2 ^ 0) X = avgGateCEw 2 0 Unit w X := by
        rw [pow_zero, ← zero_add 1, annChanW_succ, annChanW_zero]
      rwa [e] at key
    · have e : hsN (annChanW 2 0 Unit w (2 ^ r) X) = Rqc.hsRe X (annChanW 2 0 Unit w (2 ^ (r + 1)) X) := by
        rw [pow_succ, mul_two, annChanW_add, hsRe_annChanW]
        rfl
      rw [e]
      exact Rqc.sq_hsRe_le_mul X _
    · refine (hK (2 ^ r)).trans (le_of_eq ?_)
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hx.ne']

end StrongKDesign.SlowestGraphConstants

end

import Designs.Model.StepScheduleStatement
import Designs.Weak.Relative.HigherMoments.Merging.CappedRecursion
import Designs.Weak.Relative.HigherMoments.RandomEdges.UntouchedSites

/-!
# The averaged channel of a circuit with independent steps

In step `i` there is a gate on the pair `e` of sites with probability `w i e`, and no gate with the remaining
probability.

## Main definitions

* `siteLoad w x`: the probability that a step with the distribution `w` has a gate at the site `x`.
* `stepAvg t α w`: the average over one step of the twirls of its gate, on `t` copies with the reference `α`.
* `stepChan t α w s`: the composition of the steps `w 0, …, w (s - 1)`, the step `w 0` first.

## Main results

* `dropChan_stepChan`: these channels are positive, are absorbed by the global twirl, and commute with the removal of
  copies.
* `hsN_partCE_stepAvg_le`: the squared norm after one step is at most the average of the squared norms.
* `hsN_stepChan_le_singles`: the cost of leaving out the twirls of the single sites at the end of the circuit.
* `annChanW_eq_stepChan`: the averaged channel `annChanW` of random gates with one distribution is a special case.
* `stepChan_add`, `hsRe_stepChan`: the channel of two parts of the circuit, and the adjoint, which is the channel of the
  same steps in reversed order.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The probability that a step with the distribution `w` has a gate at the site `x`. -/
def siteLoad (w : Edge n → ℝ) (x : Fin n) : ℝ := ∑ e with e.1.1 = x ∨ e.1.2 = x, w e

section Defs

variable (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The average over one step: the twirl of the gate `e` with probability `w e`, and the identity otherwise. -/
def stepAvg (w : Edge n → ℝ) : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  ((1 - ∑ e, w e : ℝ) : ℂ) • LinearMap.id + ∑ e, ((w e : ℝ) : ℂ) • gateCE t 0 α e

/-- The averaged channel of the first `s` steps `w 0, …, w (s - 1)`, the step `w 0` first. -/
def stepChan (w : ℕ → Edge n → ℝ) : ℕ → Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ
  | 0 => LinearMap.id
  | s + 1 => stepAvg t α (w s) ∘ₗ stepChan w s

theorem stepAvg_apply (w : Edge n → ℝ) (V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    stepAvg t α w V = ((1 - ∑ e, w e : ℝ) : ℂ) • V + ∑ e, ((w e : ℝ) : ℂ) • gateCE t 0 α e V := by
  simp [stepAvg, LinearMap.sum_apply]

theorem stepChan_zero (w : ℕ → Edge n → ℝ) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    stepChan t α w 0 Y = Y := rfl

theorem stepChan_succ (w : ℕ → Edge n → ℝ) (s : ℕ) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    stepChan t α w (s + 1) Y = stepAvg t α (w s) (stepChan t α w s Y) := rfl

end Defs

/-! ## One step -/

section Step

variable (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] {w : Edge n → ℝ}

theorem posSemidef_stepAvg (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e ≤ 1)
    {V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hV : V.PosSemidef) : (stepAvg t α w V).PosSemidef := by
  rw [stepAvg_apply]
  refine (hV.smul (Complex.zero_le_real.mpr (sub_nonneg.2 h1))).add ?_
  refine Finset.sum_induction _ (fun M : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb) PosSemidef.zero fun e _ => ?_
  exact ((isCondExp_gateCE t 0 α e).posSemidef _ hV).smul (Complex.zero_le_real.mpr (h0 e))

/-- The weights of the step add to one. -/
theorem stepAvg_eq_of_const {β : Type*} [AddCommGroup β] [Module ℂ β] (w : Edge n → ℝ) (v : β) :
    ((1 - ∑ e, w e : ℝ) : ℂ) • v + ∑ e, ((w e : ℝ) : ℂ) • v = v := by
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, ← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one,
    one_smul]

theorem haarCE_stepAvg (w : Edge n → ℝ) (V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    haarCE t 0 α (stepAvg t α w V) = haarCE t 0 α V := by
  rw [stepAvg_apply, map_add, map_sum]
  simp only [LinearMap.map_smul, haarCE_gateCE]
  exact stepAvg_eq_of_const w _

theorem stepAvg_haarCE (w : Edge n → ℝ) (V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    stepAvg t α w (haarCE t 0 α V) = haarCE t 0 α V := by
  rw [stepAvg_apply]
  simp only [gateCE_haarCE]
  exact stepAvg_eq_of_const w _

theorem dropCopies_stepAvg (h t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ)
    (V : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ) :
    dropCopies h t α (stepAvg (h + t) α w V) = stepAvg t ((Fin h → Reg n q) × α) w (dropCopies h t α V) := by
  rw [stepAvg_apply, stepAvg_apply, map_add, map_sum, LinearMap.map_smul]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [LinearMap.map_smul, dropCopies_gateCE]

end Step

/-- **The channels of the steps** are positive, are absorbed by the global twirl, and commute with the removal of
copies. -/
theorem dropChan_stepChan {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e) (h1 : ∀ i, ∑ e, w i e ≤ 1) (s : ℕ) :
    DropChan (n := n) (q := q) fun t α _ _ => stepChan t α w s where
  pos t α _ _ Y hY := by
    induction s with
    | zero => exact hY
    | succ s ih => exact posSemidef_stepAvg t α (h0 s) (h1 s) ih
  haar t α _ _ Y := by
    induction s with
    | zero => rfl
    | succ s ih => rw [stepChan_succ, haarCE_stepAvg, ih]
  drop h t α _ _ Y := by
    induction s with
    | zero => rfl
    | succ s ih => rw [stepChan_succ, stepChan_succ, dropCopies_stepAvg, ih]

/-- **One step**: the squared norm after the twirls of the blocks of `P` is at most the average over the gate of the
step. -/
theorem hsN_partCE_stepAvg_le (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e ≤ 1) (P : List (Finset (Fin n))) (V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN (partCE t α P (stepAvg t α w V)) ≤ (1 - ∑ e, w e) * hsN (partCE t α P V) +
      ∑ e, w e * hsN (partCE t α P (gateCE t 0 α e V)) := by
  have h := hsN_sum_smul_le (κ := Option (Edge n)) (w := fun o => o.elim (1 - ∑ e, w e) w)
    (fun o => by
      cases o
      exacts [sub_nonneg.2 h1, h0 _])
    (by rw [Fintype.sum_option]; exact sub_add_cancel _ _)
    fun o => partCE t α P (o.elim V fun e => gateCE t 0 α e V)
  rw [Fintype.sum_option, Fintype.sum_option] at h
  rw [stepAvg_apply, map_add, map_sum, LinearMap.map_smul]
  simp only [LinearMap.map_smul]
  exact h

/-! ## The twirls of the single sites -/

theorem siteLoad_eq_sum (w : Edge n → ℝ) (x : Fin n) :
    siteLoad w x = ∑ e : Edge n, w e * ((if e.1.1 = x then 1 else 0) + if e.1.2 = x then 1 else 0) := by
  unfold siteLoad
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : e.1.1 = x <;> by_cases h2 : e.1.2 = x
  · exact absurd (h1.trans h2.symm) e.2
  all_goals simp [h1, h2]

theorem siteLoad_nonneg {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (x : Fin n) : 0 ≤ siteLoad w x :=
  Finset.sum_nonneg fun e _ => h0 e

theorem siteLoad_le_one {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e ≤ 1) (x : Fin n) : siteLoad w x ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ => h0 e).trans h1

/-- **Leaving out the twirls of the single sites.** The last `s` of `b + s` steps replace these twirls, at the cost of
the factor `∏ x, (1 + q^(2k) ∏ i, (1 - d i x / 2))` in the squared norm, where `d i x` is the probability that the
step `b + i` has a gate at the site `x`. -/
theorem hsN_stepChan_le_singles {k t : ℕ} (α : Type) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (ht : t ≤ k)
    {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e) (h1 : ∀ i, ∑ e, w i e ≤ 1)
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) (b s : ℕ) :
    hsN (stepChan t α w (b + s) Y) ≤
      (∏ x, (1 + (q : ℝ) ^ (2 * k) * ∏ i ∈ Finset.range s, (1 - siteLoad (w (b + i)) x / 2))) *
        hsN (partCE t α (singlesP n) (stepChan t α w b Y)) := by
  have hM := hsN_nonneg (partCE t α (singlesP n) (stepChan t α w b Y))
  have hR : (0 : ℝ) ≤ (q : ℝ) ^ (2 * k) := by positivity
  suffices h : ∀ F : Finset (Fin n), hsN (partCE t α (offP F) (stepChan t α w (b + s) Y)) ≤
      (∏ x ∈ F, (1 + (q : ℝ) ^ (2 * k) * ∏ i ∈ Finset.range s, (1 - siteLoad (w (b + i)) x / 2))) *
        hsN (partCE t α (singlesP n) (stepChan t α w b Y)) by
    have h := h Finset.univ
    rwa [offP_univ] at h
  induction s with
  | zero =>
    intro F
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, Finset.prod_const, add_zero]
    refine (hsN_partCE_offP_le t α (by omega) ht ((dropChan_stepChan h0 h1 b).pos t α Y hY) F).trans
      (mul_le_mul_of_nonneg_right ?_ hM)
    exact pow_le_pow_left₀ hR (by linarith only) _
  | succ s ih =>
    intro F
    have hy : ∀ x, 0 ≤ (q : ℝ) ^ (2 * k) * ∏ i ∈ Finset.range s, (1 - siteLoad (w (b + i)) x / 2) := fun x =>
      mul_nonneg hR (Finset.prod_nonneg fun i _ => by linarith only [siteLoad_le_one (h0 (b + i)) (h1 (b + i)) x])
    rw [← add_assoc, stepChan_succ]
    refine (hsN_partCE_stepAvg_le t α (h0 _) (h1 _) _ _).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih F) (sub_nonneg.2 (h1 (b + s))))
      (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
        ((hsN_partCE_offP_gateCE_le t α F e _).trans (ih _)) (h0 (b + s) e))).trans ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, ← add_mul]
    simp only [Finset.prod_range_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (step_mul_prod_erase_le (h0 (b + s)) (h1 (b + s)) (siteLoad_nonneg (h0 (b + s)))
      (siteLoad_le_one (h0 (b + s)) (h1 (b + s))) (fun z => (siteLoad_eq_sum (w (b + s)) z).le) hy F) hM

/-! ## Steps with the same distribution -/

/-- `s` random gates with the distribution `w` are `s` steps with this distribution, if its weights add to one. -/
theorem annChanW_eq_stepChan (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] {w : Edge n → ℝ} (hw : ∑ e, w e = 1)
    (s : ℕ) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    annChanW t 0 α w s Y = stepChan t α (fun _ => w) s Y := by
  induction s with
  | zero => rw [annChanW_zero, stepChan_zero]
  | succ s ih =>
    rw [annChanW_succ, stepChan_succ, ih, avgGateCEw_apply, stepAvg_apply, hw, sub_self, Complex.ofReal_zero, zero_smul,
      zero_add]

/-! ## Two parts of the circuit, and the adjoint -/

section Parts

variable (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The channel of `s` steps depends only on these steps. -/
theorem stepChan_congr {w w' : ℕ → Edge n → ℝ} {s : ℕ} (h : ∀ i < s, w i = w' i)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : stepChan t α w s Y = stepChan t α w' s Y := by
  induction s with
  | zero => rfl
  | succ s ih => rw [stepChan_succ, stepChan_succ, h s s.lt_succ_self, ih fun i hi => h i (hi.trans s.lt_succ_self)]

/-- The first `a` steps, and then `b` more steps. -/
theorem stepChan_add (w : ℕ → Edge n → ℝ) (a b : ℕ) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    stepChan t α w (a + b) Y = stepChan t α (fun i => w (a + i)) b (stepChan t α w a Y) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← add_assoc, stepChan_succ, ih, stepChan_succ]

/-- The first step separated. -/
theorem stepChan_succ' (w : ℕ → Edge n → ℝ) (s : ℕ) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    stepChan t α w (s + 1) Y = stepChan t α (fun i => w (i + 1)) s (stepAvg t α (w 0) Y) := by
  rw [add_comm, stepChan_add]
  exact stepChan_congr t α (fun i _ => by rw [add_comm]) _

theorem stepChan_haarCE (w : ℕ → Edge n → ℝ) (s : ℕ) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    stepChan t α w s (haarCE t 0 α Y) = haarCE t 0 α Y := by
  induction s with
  | zero => rfl
  | succ s ih => rw [stepChan_succ, ih, stepAvg_haarCE]

/-- One step is self-adjoint in the Hilbert-Schmidt product. -/
theorem hsRe_stepAvg (w : Edge n → ℝ) (X Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    Rqc.hsRe X (stepAvg t α w Y) = Rqc.hsRe (stepAvg t α w X) Y := by
  rw [stepAvg_apply, stepAvg_apply, Rqc.hsRe_add_right, Rqc.hsRe_add_left, Rqc.hsRe_smul_right, Rqc.hsRe_smul_left]
  refine congrArg _ ?_
  simp only [Rqc.hsRe, Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := Rqc.hsRe_condExp (isCondExp_gateCE (q := q) t 0 α e) X Y
  exact (Rqc.hsRe_smul_right (w e) X _).trans ((congrArg _ h.symm).trans (Rqc.hsRe_smul_left (w e) _ Y).symm)

/-- The adjoint of the channel of `s` steps is the channel of the same steps in reversed order. -/
theorem hsRe_stepChan (w : ℕ → Edge n → ℝ) (s : ℕ) (X Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    Rqc.hsRe X (stepChan t α w s Y) = Rqc.hsRe (stepChan t α (fun i => w (s - 1 - i)) s X) Y := by
  induction s generalizing X with
  | zero => rfl
  | succ s ih =>
    rw [stepChan_succ, hsRe_stepAvg, ih, stepChan_succ']
    refine congrArg (fun Z => Rqc.hsRe Z Y) (stepChan_congr t α (fun i _ => ?_) _)
    exact congrArg w (by omega)

/-- The channel of the steps is bimodular over the matrices fixed by the global twirl. -/
theorem stepChan_mul_mul_of_fixed (w : ℕ → Edge n → ℝ) (s : ℕ)
    {A B : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hA : haarCE t 0 α A = A) (hB : haarCE t 0 α B = B)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    stepChan t α w s (A * X * B) = A * stepChan t α w s X * B := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [stepChan_succ, stepChan_succ, ih, stepAvg_apply, stepAvg_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
    rw [((isCondExp_gateCE (q := q) t 0 α e).isBimodSA (gateCE_haarCE t 0 α e)).bimod A B _ hA hB,
      Matrix.mul_smul, Matrix.smul_mul]

end Parts

end StrongKDesign

end

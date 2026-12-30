import Designs.CutBounds.SiteTest
import Designs.LowerBounds.GateCount.Sign
import Designs.LowerBounds.WeakRelative.Characters
import Designs.TwoCopies.Criteria.RandomEdgeReduction
import Misc.Designs.Sharpenings.SlowestGraphWeak.Walls

/-!
# Means over independent random edges as powers of a matrix

For `T` gates on independent random edges with law `w`, the mean of the action of the gates on a function of a set of
sites is the `T`-th power of the matrix `avgCharMat` of one gate. `annPull` is this mean for the constant function `1`:
it is the mean of the product of the signs over a set in the site swap test, averaged also over the edges.

## Main results

* `mean_iid_schedAct`: the mean of `schedAct` as a power of `avgCharMat`.
* `mean_iid_pull`: the mean of `pull` over the reversed list is `annPull`.
* `annPull_empty`, `annPull_nonneg`, `annPull_le_one`, `annPull_succ_le`: elementary properties.
-/

open Finset

noncomputable section

namespace StrongKDesign.SlowestGraphConstants

open StrongDesign StrongDesign.SlowestGraphWeak
open StrongDesign.WeakRelativeLower (schedAct)
open GateCount

variable {n : ℕ}

/-- The mean of the product of the signs over `B` after `T` gates on independent edges with law `w`. A gate with one end
in `B` acts with weight `a` on each of the two sets. -/
def annPull (a : ℝ) (w : Edge n → ℝ) : ℕ → Finset (Fin n) → ℝ
  | 0 => fun _ => 1
  | T + 1 => fun B => ∑ e, w e * gateOp a e (annPull a w T) B

theorem annPull_succ (a : ℝ) (w : Edge n → ℝ) (T : ℕ) (B : Finset (Fin n)) :
    annPull a w (T + 1) B = ∑ e, w e * gateOp a e (annPull a w T) B := rfl

/-! ## One gate -/

/-- The action of one gate is linear, so it commutes with a mean. -/
private theorem mean_gateOp (X : RandomSchedule n) (a : ℝ) (e : Edge n) (G : List (Edge n) → Finset (Fin n) → ℝ)
    (B : Finset (Fin n)) :
    (X.mean fun S => gateOp a e (G S) B) = gateOp a e (fun D => X.mean fun S => G S D) B := by
  by_cases h : IsConflict B e
  · have h1 : ∀ f : Finset (Fin n) → ℝ,
        gateOp a e f B = a * (f (B \ {e.1.1, e.1.2}) + f (B ∪ {e.1.1, e.1.2})) := fun f => by
      rw [gateOp, ite_eq_left h]
    simp only [h1, StrongDesign.RandomSchedule.mean]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  · have h1 : ∀ f : Finset (Fin n) → ℝ, gateOp a e f B = f B := fun f => by
      rw [gateOp, ite_eq_right h]
    simp only [h1]

private theorem sum_ite_eq_mul (f : Finset (Fin n) → ℝ) (C : Finset (Fin n)) :
    ∑ U, (if U = C then (1 : ℝ) else 0) * f U = f C := by
  calc ∑ U, (if U = C then (1 : ℝ) else 0) * f U = (if C = C then (1 : ℝ) else 0) * f C :=
        Finset.sum_eq_single C (fun U _ h => by rw [ite_eq_right h, zero_mul])
          (fun h => absurd (Finset.mem_univ C) h)
    _ = f C := by rw [ite_eq_left rfl, one_mul]

/-- The action of one gate in terms of its matrix. -/
private theorem gateOp_eq_sum_charMat (q : ℝ) (e : Edge n) (f : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    gateOp (q / (q ^ 2 + 1)) e f A = ∑ U, BlockEquilibration.charMat q (toGate e) U A * f U := by
  by_cases h : IsConflict A e
  · have hc : BlockEquilibration.IsCross A (toGate e) := by
      have h4 : ¬ ((toGate e).fst ∈ A ↔ (toGate e).snd ∈ A) := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact fun h3 => h2 (h3.1 h1)
        · exact fun h3 => h1 (h3.2 h2)
      exact h4
    have h1 : ∀ U, BlockEquilibration.charMat q (toGate e) U A * f U =
        q / (q ^ 2 + 1) * ((if U = A \ {e.1.1, e.1.2} then (1 : ℝ) else 0) * f U) +
          q / (q ^ 2 + 1) * ((if U = A ∪ {e.1.1, e.1.2} then (1 : ℝ) else 0) * f U) := fun U => by
      have h2 : BlockEquilibration.charMat q (toGate e) U A =
          q / (q ^ 2 + 1) * ((if U = A \ {e.1.1, e.1.2} then (1 : ℝ) else 0) +
            (if U = A ∪ {e.1.1, e.1.2} then (1 : ℝ) else 0)) := by
        unfold BlockEquilibration.charMat
        exact ite_eq_left hc
      rw [h2]
      ring
    rw [gateOp, ite_eq_left h, Finset.sum_congr rfl fun U _ => h1 U, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_ite_eq_mul, sum_ite_eq_mul]
    ring
  · have hc : ¬ BlockEquilibration.IsCross A (toGate e) := fun h3 => h (BlockEquilibration.wc_isCross_cases h3)
    have h1 : ∀ U, BlockEquilibration.charMat q (toGate e) U A * f U = (if U = A then (1 : ℝ) else 0) * f U :=
      fun U => by
        unfold BlockEquilibration.charMat
        rw [ite_eq_right hc]
    rw [gateOp, ite_eq_right h, Finset.sum_congr rfl fun U _ => h1 U, sum_ite_eq_mul]

private theorem gateOp_nonneg_of {a : ℝ} (ha : 0 ≤ a) (e : Edge n) {f : Finset (Fin n) → ℝ} (hf : ∀ B, 0 ≤ f B)
    (B : Finset (Fin n)) : 0 ≤ gateOp a e f B := by
  unfold gateOp
  split_ifs
  · exact mul_nonneg ha (add_nonneg (hf _) (hf _))
  · exact hf B

private theorem gateOp_le_of_le {a : ℝ} (ha : 0 ≤ a) (e : Edge n) {f g : Finset (Fin n) → ℝ} (h : ∀ B, f B ≤ g B)
    (B : Finset (Fin n)) : gateOp a e f B ≤ gateOp a e g B := by
  unfold gateOp
  split_ifs
  · exact mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) ha
  · exact h B

private theorem gateOp_le_one_of {a : ℝ} (ha : 0 ≤ a) (ha1 : 2 * a ≤ 1) (e : Edge n) {f : Finset (Fin n) → ℝ}
    (hf : ∀ B, f B ≤ 1) (B : Finset (Fin n)) : gateOp a e f B ≤ 1 := by
  unfold gateOp
  split_ifs
  · have h1 := mul_le_mul_of_nonneg_left
      (add_le_add (hf (B \ {e.1.1, e.1.2})) (hf (B ∪ {e.1.1, e.1.2}))) ha
    linarith only [h1, ha1]
  · exact hf B

/-! ## Means over independent edges -/

private theorem mean_iid_zero {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (f : List (Edge n) → ℝ) :
    (iidSchedule w h0 h1 0).mean f = f [] := by
  change ∑ S : Fin 0 → Edge n, schedWeight w S * f (List.ofFn S) = f []
  simp [schedWeight]

/-- The mean over `T` independent edges, one gate split off at the start of the list. -/
theorem mean_iid_succ {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) (f : List (Edge n) → ℝ) :
    (iidSchedule w h0 h1 (T + 1)).mean f = ∑ e, w e * (iidSchedule w h0 h1 T).mean fun S => f (e :: S) := by
  change ∑ S : Fin (T + 1) → Edge n, schedWeight w S * f (List.ofFn S) =
    ∑ e, w e * ∑ S : Fin T → Edge n, schedWeight w S * f (e :: List.ofFn S)
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (T + 1) => Edge n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [schedWeight, Fin.consEquiv, Fin.prod_univ_succ, List.ofFn_succ, mul_assoc]

private theorem sum_schedWeight_rev (w : Edge n → ℝ) (T : ℕ) (f : List (Edge n) → ℝ) :
    ∑ S : Fin T → Edge n, schedWeight w S * f (List.ofFn S).reverse =
      ∑ S : Fin T → Edge n, schedWeight w S * f (List.ofFn S) := by
  have hrev : ∀ S : Fin T → Edge n, (List.ofFn S).reverse = List.ofFn fun i => S i.rev := by
    intro S
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  refine Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Edge n))) _ _ fun S => ?_
  have e : (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Edge n))) S = fun i => S i.rev := by
    funext i
    simp [Equiv.arrowCongr]
  rw [e, hrev]
  congr 1
  unfold schedWeight
  exact (Equiv.prod_comp Fin.revPerm fun i => w (S i)).symm.trans (by simp [Fin.revPerm_apply])

/-- The law of independent edges does not change if the list is reversed. -/
theorem mean_iid_reverse {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) (f : List (Edge n) → ℝ) :
    ((iidSchedule w h0 h1 T).mean fun S => f S.reverse) = (iidSchedule w h0 h1 T).mean f :=
  sum_schedWeight_rev w T f

/-- The mean of the action of the gates on `F` is the `T`-th power of the matrix of one gate. -/
theorem mean_iid_schedAct (q : ℝ) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ)
    (F : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    ((iidSchedule w h0 h1 T).mean fun S => schedAct q S F A) = ∑ U, (avgCharMat q w ^ T) U A * F U := by
  induction T generalizing A with
  | zero =>
    refine (mean_iid_zero h0 h1 fun S => schedAct q S F A).trans ?_
    change F A = ∑ U, (avgCharMat q w ^ 0) U A * F U
    have h : ∀ U, (avgCharMat q w ^ 0) U A * F U = (if U = A then (1 : ℝ) else 0) * F U := fun U => by
      rw [pow_zero, Matrix.one_apply]
    rw [Finset.sum_congr rfl fun U _ => h U, sum_ite_eq_mul]
  | succ T ih =>
    have h : ∀ e, ((iidSchedule w h0 h1 T).mean fun S => schedAct q (e :: S) F A) =
        ∑ U, BlockEquilibration.charMat q (toGate e) U A * ∑ V, (avgCharMat q w ^ T) V U * F V := fun e => by
      have e1 : (fun S => schedAct q (e :: S) F A) = fun S => gateOp (q / (q ^ 2 + 1)) e (schedAct q S F) A :=
        funext fun S => (gateOp_eq_gateAct q e (schedAct q S F) A).symm
      have e2 : (fun D => (iidSchedule w h0 h1 T).mean fun S => schedAct q S F D) =
          fun D => ∑ V, (avgCharMat q w ^ T) V D * F V := funext fun D => ih D
      refine (congrArg (iidSchedule w h0 h1 T).mean e1).trans ?_
      refine (mean_gateOp (iidSchedule w h0 h1 T) (q / (q ^ 2 + 1)) e (fun S => schedAct q S F) A).trans ?_
      refine (congrArg (fun f => gateOp (q / (q ^ 2 + 1)) e f A) e2).trans ?_
      exact gateOp_eq_sum_charMat q e (fun D => ∑ V, (avgCharMat q w ^ T) V D * F V) A
    refine (mean_iid_succ h0 h1 T fun S => schedAct q S F A).trans ?_
    calc ∑ e, w e * ((iidSchedule w h0 h1 T).mean fun S => schedAct q (e :: S) F A) =
          ∑ e, ∑ U, w e * (BlockEquilibration.charMat q (toGate e) U A * ∑ V, (avgCharMat q w ^ T) V U * F V) :=
          Finset.sum_congr rfl fun e _ => by rw [h e, Finset.mul_sum]
      _ = ∑ U, ∑ e, w e * (BlockEquilibration.charMat q (toGate e) U A * ∑ V, (avgCharMat q w ^ T) V U * F V) :=
          Finset.sum_comm
      _ = ∑ U, avgCharMat q w U A * ∑ V, (avgCharMat q w ^ T) V U * F V :=
          Finset.sum_congr rfl fun U _ => by
            rw [avgCharMat_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun e _ => (mul_assoc _ _ _).symm
      _ = ∑ U, ∑ V, avgCharMat q w U A * ((avgCharMat q w ^ T) V U * F V) :=
          Finset.sum_congr rfl fun U _ => Finset.mul_sum _ _ _
      _ = ∑ V, ∑ U, avgCharMat q w U A * ((avgCharMat q w ^ T) V U * F V) := Finset.sum_comm
      _ = ∑ V, (avgCharMat q w ^ (T + 1)) V A * F V :=
          Finset.sum_congr rfl fun V _ => by
            rw [pow_succ (avgCharMat q w) T, Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun U _ => by ring

/-- The mean without the reversal of the list. -/
private theorem mean_iid_pull_aux (a : ℝ) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ)
    (B : Finset (Fin n)) : ((iidSchedule w h0 h1 T).mean fun S => pull a S B) = annPull a w T B := by
  induction T generalizing B with
  | zero => exact (mean_iid_zero h0 h1 fun S => pull a S B).trans rfl
  | succ T ih =>
    have h : ∀ e, ((iidSchedule w h0 h1 T).mean fun S => pull a (e :: S) B) = gateOp a e (annPull a w T) B :=
      fun e => by
        have e2 : (fun D => (iidSchedule w h0 h1 T).mean fun S => pull a S D) = annPull a w T :=
          funext fun D => ih D
        refine (mean_gateOp (iidSchedule w h0 h1 T) a e (fun S => pull a S) B).trans ?_
        exact congrArg (fun f => gateOp a e f B) e2
    refine (mean_iid_succ h0 h1 T fun S => pull a S B).trans ?_
    rw [annPull_succ]
    exact Finset.sum_congr rfl fun e _ => congrArg (fun z => w e * z) (h e)

/-- The mean of the products of signs of the site swap test. -/
theorem mean_iid_pull (a : ℝ) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) (B : Finset (Fin n)) :
    ((iidSchedule w h0 h1 T).mean fun S => pull a S.reverse B) = annPull a w T B :=
  (mean_iid_reverse h0 h1 T fun S => pull a S B).trans (mean_iid_pull_aux a h0 h1 T B)

/-! ## Elementary properties -/

theorem annPull_empty (a : ℝ) {w : Edge n → ℝ} (h1 : ∑ e, w e = 1) (T : ℕ) : annPull a w T ∅ = 1 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have h : ∀ e, w e * gateOp a e (annPull a w T) ∅ = w e := fun e => by
      have hc : ¬ IsConflict (∅ : Finset (Fin n)) e := by simp [IsConflict]
      rw [gateOp, ite_eq_right hc, ih, mul_one]
    rw [annPull_succ, Finset.sum_congr rfl fun e _ => h e, h1]

theorem annPull_nonneg {a : ℝ} (ha : 0 ≤ a) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (T : ℕ) (B : Finset (Fin n)) :
    0 ≤ annPull a w T B := by
  induction T generalizing B with
  | zero => exact (zero_le_one : (0 : ℝ) ≤ 1)
  | succ T ih =>
    rw [annPull_succ]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (h0 e) (gateOp_nonneg_of ha e ih B)

theorem annPull_le_one {a : ℝ} (ha : 0 ≤ a) (ha1 : 2 * a ≤ 1) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (T : ℕ) (B : Finset (Fin n)) : annPull a w T B ≤ 1 := by
  induction T generalizing B with
  | zero => exact le_refl (1 : ℝ)
  | succ T ih =>
    rw [annPull_succ]
    calc ∑ e, w e * gateOp a e (annPull a w T) B ≤ ∑ e, w e * 1 :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (gateOp_le_one_of ha ha1 e ih B) (h0 e)
      _ = 1 := by rw [← Finset.sum_mul, h1, one_mul]

/-- More gates decrease the means. -/
theorem annPull_succ_le {a : ℝ} (ha : 0 ≤ a) (ha1 : 2 * a ≤ 1) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (T : ℕ) (B : Finset (Fin n)) : annPull a w (T + 1) B ≤ annPull a w T B := by
  induction T generalizing B with
  | zero => exact annPull_le_one ha ha1 h0 h1 (0 + 1) B
  | succ T ih =>
    rw [annPull_succ a w (T + 1) B, annPull_succ a w T B]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (gateOp_le_of_le ha e ih B) (h0 e)

end StrongKDesign.SlowestGraphConstants

end

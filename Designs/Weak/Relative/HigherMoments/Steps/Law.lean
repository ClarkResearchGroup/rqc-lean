import Designs.Operational.Relative
import Designs.Strong.Relative.Contraction
import Designs.Weak.Relative.HigherMoments.Steps.Channel
import Designs.Weak.Relative.HigherMoments.Steps.Laws
import Results.Definitions.DesignVariants
import Results.Definitions.ScheduleLaw
import RqcLean.Channel.HSToRelativeError

/-!
# From norm bounds for two halves of the circuit to a weak design with relative error

## Main results

* **`isRelativeDesign_stepSchedule_of`**: if the first `a` steps, and the last `b` steps in reversed order, bring the
  squared norm of every positive semidefinite matrix within the factor `1 + ε` of its value after the global twirl,
  then the circuit with the `a + b` independent steps is a weak `k`-design with relative error `ε`.
* `stepExt w`: the distributions of finitely many steps, continued to all natural numbers by steps without a gate.
* `secChoi_stepSchedule`: the Choi matrix of the circuit is the image of the entangled state under the averaged channel
  of its steps.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign scheduleLaw)

variable {n q : ℕ}

/-! ## The steps as an infinite sequence -/

/-- The distributions of `T` steps, continued by steps without a gate. -/
def stepExt {T : ℕ} (w : Fin T → Edge n → ℝ) (i : ℕ) : Edge n → ℝ := if hi : i < T then w ⟨i, hi⟩ else 0

theorem stepExt_val {T : ℕ} (w : Fin T → Edge n → ℝ) (i : Fin T) : stepExt w i = w i := dite_eq_left i.2

theorem stepExt_nonneg {T : ℕ} {w : Fin T → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e) (i : ℕ) (e : Edge n) :
    0 ≤ stepExt w i e := by
  unfold stepExt
  split_ifs
  exacts [h0 _ e, le_rfl]

theorem sum_stepExt_le {T : ℕ} {w : Fin T → Edge n → ℝ} (h1 : ∀ i, ∑ e, w i e ≤ 1) (i : ℕ) :
    ∑ e, stepExt w i e ≤ 1 := by
  unfold stepExt
  split_ifs
  · exact h1 _
  · simp

/-! ## The Choi matrix of the circuit -/

/-- The average of a real linear functional of the output of the circuit is its value at the output of the averaged
channel. -/
theorem mean_chanList_stepSchedule (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (φ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℝ] ℝ) {T : ℕ} {w : Fin T → Edge n → ℝ}
    (h0 : ∀ i e, 0 ≤ w i e) (h1 : ∀ i, ∑ e, w i e ≤ 1) {W : ℕ → Edge n → ℝ} (hW : ∀ i : Fin T, W i = w i)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    (stepSchedule w h0 h1).mean (fun S => φ (chanList t 0 α S Y)) = φ (stepChan t α W T Y) := by
  induction T generalizing W Y with
  | zero => rw [mean_stepSchedule_zero, chanList_nil, stepChan_zero]
  | succ T ih =>
    have h := fun Y => ih (w := fun i => w i.succ) (fun i => h0 i.succ) (fun i => h1 i.succ)
      (W := fun i => W (i + 1)) (fun i => hW i.succ) Y
    have hs : ∀ (c : ℝ) (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), φ ((c : ℂ) • Z) = c * φ Z :=
      fun c Z => (congrArg φ (Complex.coe_smul c Z)).trans (φ.map_smul c Z)
    have hW0 : W 0 = w 0 := hW 0
    rw [mean_stepSchedule_succ, stepChan_succ', stepAvg_apply, map_add, map_sum, map_add, map_sum, hW0]
    simp only [chanList_cons, h, LinearMap.map_smul, hs]

/-- **The Choi matrix of the circuit** is the image of the entangled state under the averaged channel of its steps. -/
theorem secChoi_stepSchedule (t : ℕ) {T : ℕ} {w : Fin T → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e)
    (h1 : ∀ i, ∑ e, w i e ≤ 1) {W : ℕ → Edge n → ℝ} (hW : ∀ i : Fin T, W i = w i) :
    secChoi t 0 (cAvg (randLaw q (stepSchedule w h0 h1))) =
      stepChan t (PReg n q t 0) W T (bellOmega (PReg n q t 0)) := by
  have hsum : ∀ s s', secChoi t 0 (cAvg (randLaw q (stepSchedule w h0 h1))) s s' =
      ∑ ω, ((stepSchedule w h0 h1).prob ω : ℂ) *
        chanList t 0 (PReg n q t 0) ((stepSchedule w h0 h1).sched ω) (bellOmega (PReg n q t 0)) s s' := by
    intro s s'
    refine (cAvg_randLaw_eq_sum _ _).trans (Finset.sum_congr rfl fun ω _ => congrArg _ ?_)
    have h := congrFun (congrFun (secChoi_lawAvg (q := q) t 0 ((stepSchedule w h0 h1).sched ω).get) s) s'
    exact h.trans (congrFun (congrFun (secChoi_circuitAvgC q t 0 ((stepSchedule w h0 h1).sched ω)) s) s')
  ext s s'
  rw [hsum]
  apply Complex.ext
  · rw [Complex.re_sum]
    simp only [Complex.re_ofReal_mul]
    exact mean_chanList_stepSchedule t (PReg n q t 0)
      (Complex.reLm ∘ₗ Matrix.entryLinearMap ℝ ℂ s s') h0 h1 hW (bellOmega (PReg n q t 0))
  · rw [Complex.im_sum]
    simp only [Complex.im_ofReal_mul]
    exact mean_chanList_stepSchedule t (PReg n q t 0)
      (Complex.imLm ∘ₗ Matrix.entryLinearMap ℝ ℂ s s') h0 h1 hW (bellOmega (PReg n q t 0))

/-- The two PSD inequalities for `a + b` steps, if the first `a` steps, and the last `b` steps in reversed order, each
bring the squared norm of every PSD matrix to at most `1 + ε` times its squared norm after the global twirl. -/
theorem stepChan_sandwich_of_hsN {t a b : ℕ} {α : Type} [Fintype α] [DecidableEq α] {W : ℕ → Edge n → ℝ}
    (h0 : ∀ i e, 0 ≤ W i e) (h1 : ∀ i, ∑ e, W i e ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, Y.PosSemidef →
      hsN (stepChan t α W a Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y))
    (hb : ∀ Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, Y.PosSemidef →
      hsN (stepChan t α (fun i => W (a + b - 1 - i)) b Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y))
    {Ω : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hΩ : Ω.PosSemidef) :
    (stepChan t α W (a + b) Ω - ((1 - ε : ℝ) : ℂ) • haarCE t 0 α Ω).PosSemidef ∧
      (((1 + ε : ℝ) : ℂ) • haarCE t 0 α Ω - stepChan t α W (a + b) Ω).PosSemidef := by
  refine relSandwich_of_hsN (M := stepChan t α W (a + b)) (M₁ := stepChan t α W a)
    (M₂ := stepChan t α (fun i => W (a + i)) b) (N₂ := stepChan t α (fun i => W (a + b - 1 - i)) b)
    (isCondExp_haarCE t 0 α) (stepChan_add t α W a b) (fun X Y => ?_)
    (fun X hX => (dropChan_stepChan h0 h1 (a + b)).pos t α X hX) (stepChan_haarCE t α W (a + b))
    (fun X => (dropChan_stepChan h0 h1 a).haar t α X)
    (fun X => (dropChan_stepChan (fun i => h0 (a + b - 1 - i)) (fun i => h1 (a + b - 1 - i)) b).haar t α X)
    (fun A B X hA hB => stepChan_mul_mul_of_fixed t α W (a + b) hA hB X) hε ha hb hΩ
  rw [hsRe_stepChan]
  refine congrArg (fun Z => Rqc.hsRe Z Y) (stepChan_congr t α (fun i hi => ?_) X)
  exact congrArg W (by omega)

/-- **Two halves of a circuit with independent steps.** `W` is any sequence that begins with the distributions `w` of
the `T = a + b` steps. If the first `a` steps, and the last `b` steps in reversed order, bring the squared norm of
every positive semidefinite matrix on `t ≤ k` copies within the factor `1 + ε` of its value after the global twirl,
then the circuit is a weak `k`-design with relative error `ε`. -/
theorem isRelativeDesign_stepSchedule_of (hq : 1 ≤ q) {T a b k : ℕ} (hT : T = a + b) {w : Fin T → Edge n → ℝ}
    (h0 : ∀ i e, 0 ≤ w i e) (h1 : ∀ i, ∑ e, w i e ≤ 1) {W : ℕ → Edge n → ℝ} (hW : ∀ i : Fin T, W i = w i) {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : ∀ t ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      Y.PosSemidef → hsN (stepChan t α W a Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y))
    (h' : ∀ t ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      Y.PosSemidef → hsN (stepChan t α (fun i => W (T - 1 - i)) b Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y)) :
    IsRelativeDesign (scheduleLaw q (stepSchedule w h0 h1)) k ε := by
  subst hT
  obtain ⟨W', hW'⟩ : ∃ W', W' = stepExt w := ⟨_, rfl⟩
  have hw : ∀ i : Fin (a + b), W' i = w i := fun i => by rw [hW', stepExt_val]
  have hWW : ∀ i < a + b, W i = W' i := fun i hi => (hW ⟨i, hi⟩).trans (hw ⟨i, hi⟩).symm
  have h0' : ∀ i e, 0 ≤ W' i e := fun i e => by rw [hW']; exact stepExt_nonneg h0 i e
  have h1' : ∀ i, ∑ e, W' i e ≤ 1 := fun i => by rw [hW']; exact sum_stepExt_le h1 i
  refine (isRelativeDesign_scheduleLaw_iff hq _ k ε).2 fun t ht => ?_
  have hH : secChoi t 0 (cAvg (haarLaw : Avg n q)) = haarCE t 0 (PReg n q t 0) (bellOmega (PReg n q t 0)) :=
    (secChoi_haarLaw t 0).trans (secChoi_haarAvgC n q t 0)
  unfold SecRelLower SecRelUpper
  rw [secChoi_stepSchedule t h0 h1 hw, hH]
  refine stepChan_sandwich_of_hsN h0' h1' hε (fun Y hY => ?_) (fun Y hY => ?_) (posSemidef_bellOmega (PReg n q t 0))
  · rw [← stepChan_congr t (PReg n q t 0) (fun i hi => hWW i (by omega)) Y]
    exact h t ht (PReg n q t 0) Y hY
  · rw [← stepChan_congr t (PReg n q t 0) (w := fun i => W (a + b - 1 - i)) (fun i hi => hWW _ (by omega)) Y]
    exact h' t ht (PReg n q t 0) Y hY

end StrongKDesign

end

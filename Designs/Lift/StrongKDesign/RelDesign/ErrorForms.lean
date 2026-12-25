import RqcLean.Matrix.Adjoint
import RqcLean.Probability.Integrable
import StrongDesign.BridgeBE
import StrongDesign.Core.RelativeChannel
import StrongDesign.MixedUnitary
import StrongKDesign.IntervalProj.Statement
import StrongKDesign.LargeQAdaptive
import StrongKDesign.RandomSchedule.Law
import StrongKDesign.RelDesignRandomStatement
import StrongKDesign.RelDesignStatement
import StrongKDesign.RelErrorStatement

/-!
# The forms of relative error agree

`StrongKDesign/RelErrorStatement.lean` defines relative error for any ensemble `μ : Avg n q`: `SecRelUpper` and
`SecRelLower` for one sector, `WeakRelLe` for the sectors `(t, 0)` with `t ≤ k`, and `StrongRelLe` for all sectors with
`p + p' ≤ k`. This file proves that the other forms in `K2` and `Lift` are the same condition.

| Form | Ensemble | Sector and constants | Theorem |
|---|---|---|---|
| `RelDesignLe q t S ε` | `lawAvg S` | `(t, 0)`, `1 ∓ ε` | `relDesignLe_iff_sector` |
| `IntervalProj.WeakRelLe q t S ε` | `lawAvg S` | `(t, 0)`, `1 ∓ ε` | `intervalProj_weakRelLe_iff_sector` |
| `RelIidDesignLe q t w T ε` | `iidLawW n q w T` | `(t, 0)`, `1 ∓ ε` | `relIidDesignLe_iff_sector` |
| `X.MomentLe q b` | `randLaw q X` | `(2, 0)`, upper bound `b` | `momentLe_iff_secRelUpper` |
| `X.MomentGe q a` | `randLaw q X` | `(2, 0)`, lower bound `a` | `momentGe_iff_secRelLower` |
| `MomentBetween (toGateList S) a b` | `lawAvg S` | `(2, 0)`, `a` and `b` | `momentBetween_iff_sector` |
| `RelErr S ε` | `lawAvg S` | `(2, 0)`, `1 ∓ ε` | `relErr_iff_sector` |

These hold without conditions. The bounds in the sector `(t + 1, 0)` give those in the sector `(t, 0)` with the same
constants if `q ≥ 1` (`SecRelUpper.of_succ`, `SecRelLower.of_succ`), so `WeakRelLe μ k ε` is the condition in the sector
`(k, 0)` alone (`weakRelLe_randLaw_iff`), and each form with constants `1 ∓ ε` is `WeakRelLe` of its order:
`relDesignLe_iff_weakRelLe`, `intervalProj_weakRelLe_iff_weakRelLe`, `relIidDesignLe_iff_weakRelLe` (for a probability
vector `w`), `moment_iff_weakRelLe`, `momentBetween_iff_weakRelLe`, `relErr_iff_weakRelLe`. For `q = 0` and `n ≥ 1` the
register is empty, and the sector `(0, 0)` is the only one with a condition.

The forms that are defined in `Architectures` and `LowerBounds` are treated in `Architectures/RelativeTwoDesign.lean`
(`IsRelativeTwoDesign`) and `LowerBounds/RelErrorForms.lean` (`IidChoiLe`, `MixedRelLe`).

## Proofs

* **Laws.** `cAvg μ F` is the integral of `F`, or a finite mixture of integrals, for continuous `F` (`cAvg_lawAvg`,
  `cAvg_haarLaw`, `cAvg_randLaw`, `cAvg_iidLawW`). The Choi matrices then differ by the names of the indices only.
* **Two-copy channels.** The channel `ρ ↦ E (U ⊗ U ⊗ 1) ρ (U ⊗ U ⊗ 1)†` is the image of its Choi matrix under a linear
  map that preserves positivity (`moment_eq_Phi`, with `Phi` of `StrongDesign/SameTypes.lean`). This gives the order on
  all positive inputs. Conversely the Choi matrix is the value of the channel at the unnormalized maximally entangled
  state `Xchoi` (`moment_Xchoi`).
* **Fewer copies.** Fix the input of the last copy and sum over its output: `∑ₓ |U_{xy}|² = 1` removes the copy
  (`sum_choiOf_snocIdx`), and sums of principal submatrices of a PSD matrix are PSD.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The complex average of a law -/

/-- For a fixed circuit the average of a continuous function is the integral over the gates. -/
theorem cAvg_lawAvg {L : ℕ} (S : Fin L → Edge n) {F : Matrix (Reg n q) (Reg n q) ℂ → ℂ} (hF : Continuous F) :
    cAvg (lawAvg (q := q) S) F = ∫ g, F (circuit S g) ∂gateMeasure q L := by
  have hi : Integrable (fun g => F (circuit S g)) (gateMeasure q L) :=
    integrable_gate_of_continuous (hF.comp (continuous_circuit S))
  show (⟨∫ g, (F (circuit S g)).re ∂gateMeasure q L, ∫ g, (F (circuit S g)).im ∂gateMeasure q L⟩ : ℂ) = _
  exact Complex.ext (integral_re hi) (integral_im hi)

/-- For Haar the average of a continuous function is the Haar integral. -/
theorem cAvg_haarLaw {F : Matrix (Reg n q) (Reg n q) ℂ → ℂ} (hF : Continuous F) :
    cAvg (haarLaw : Avg n q) F = ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) := by
  have hi : Integrable (fun U : UG (Reg n q) => F (U : Matrix (Reg n q) (Reg n q) ℂ)) (haar (Reg n q)) :=
    integrable_haar_of_continuous (hF.comp continuous_subtype_val)
  show (⟨∫ U, (F (U : Matrix (Reg n q) (Reg n q) ℂ)).re ∂haar (Reg n q),
    ∫ U, (F (U : Matrix (Reg n q) (Reg n q) ℂ)).im ∂haar (Reg n q)⟩ : ℂ) = _
  exact Complex.ext (integral_re hi) (integral_im hi)

/-- The average for a random schedule is the mixture of the averages for its schedules. -/
theorem cAvg_randLaw_eq_sum (X : RandomSchedule n) (F : Matrix (Reg n q) (Reg n q) ℂ → ℂ) :
    cAvg (randLaw q X) F = ∑ ω, (X.prob ω : ℂ) * cAvg (lawAvg (q := q) (X.sched ω).get) F := by
  change (⟨∑ ω, X.prob ω * lawAvg (q := q) (X.sched ω).get (fun U => (F U).re),
    ∑ ω, X.prob ω * lawAvg (q := q) (X.sched ω).get (fun U => (F U).im)⟩ : ℂ) = _
  apply Complex.ext
  · simp [cAvg, Complex.re_sum]
  · simp [cAvg, Complex.im_sum]

/-- The average of a continuous function for a random schedule. -/
theorem cAvg_randLaw (X : RandomSchedule n) {F : Matrix (Reg n q) (Reg n q) ℂ → ℂ} (hF : Continuous F) :
    cAvg (randLaw q X) F =
      ∑ ω, (X.prob ω : ℂ) * ∫ g, F (circuit (X.sched ω).get g) ∂gateMeasure q (X.sched ω).length := by
  rw [cAvg_randLaw_eq_sum]
  exact Finset.sum_congr rfl fun ω _ => by rw [cAvg_lawAvg _ hF]

/-- The average for random edges is the sum of the averages for the schedules with the weights `schedWeight w S`. -/
theorem cAvg_iidLawW (w : Edge n → ℝ) (T : ℕ) (F : Matrix (Reg n q) (Reg n q) ℂ → ℂ) :
    cAvg (iidLawW n q w T) F = ∑ S : Fin T → Edge n, (schedWeight w S : ℂ) * cAvg (lawAvg (q := q) S) F := by
  change (⟨∑ S : Fin T → Edge n, schedWeight w S * lawAvg (q := q) S (fun U => (F U).re),
    ∑ S : Fin T → Edge n, schedWeight w S * lawAvg (q := q) S (fun U => (F U).im)⟩ : ℂ) = _
  apply Complex.ext
  · simp [cAvg, Complex.re_sum]
  · simp [cAvg, Complex.im_sum]

/-! ## The Choi matrix of a sector as an integral -/

theorem continuous_parRep_apply (p p' : ℕ) (x y : PReg n q p p') {G : Type*} [TopologicalSpace G]
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) : Continuous fun g => parRep p p' (Ψ g) x y := by
  unfold parRep
  simp only [Matrix.of_apply]
  exact (continuous_finsetProd _ fun i _ => hΨ.matrix_elem _ _).mul
    (continuous_finsetProd _ fun j _ => (hΨ.matrix_elem _ _).star)

/-- The function whose average is an entry of the Choi matrix of a sector is continuous. -/
theorem continuous_secChoi_entry (p p' : ℕ) (s s' : PReg n q p p' × PReg n q p p') :
    Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ =>
      parRep p p' U s.1 s.2 * star (parRep p p' U s'.1 s'.2) :=
  (continuous_parRep_apply p p' s.1 s.2 continuous_id).mul
    (continuous_parRep_apply p p' s'.1 s'.2 continuous_id).star

theorem secChoi_lawAvg (p p' : ℕ) {L : ℕ} (S : Fin L → Edge n) :
    secChoi p p' (cAvg (lawAvg (q := q) S)) =
      secChoi (n := n) (q := q) p p' fun F => ∫ g, F (circuit S g) ∂gateMeasure q L := by
  ext s s'
  exact cAvg_lawAvg S (continuous_secChoi_entry p p' s s')

theorem secChoi_haarLaw (p p' : ℕ) :
    secChoi p p' (cAvg (haarLaw : Avg n q)) =
      secChoi (n := n) (q := q) p p' fun F => ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) := by
  ext s s'
  exact cAvg_haarLaw (continuous_secChoi_entry p p' s s')

theorem secChoi_randLaw (p p' : ℕ) (X : RandomSchedule n) :
    secChoi p p' (cAvg (randLaw q X)) =
      secChoi (n := n) (q := q) p p' fun F =>
        ∑ ω, (X.prob ω : ℂ) * ∫ g, F (circuit (X.sched ω).get g) ∂gateMeasure q (X.sched ω).length := by
  ext s s'
  exact cAvg_randLaw X (continuous_secChoi_entry p p' s s')

/-- Strong relative error of a fixed circuit, with the Choi matrices written as integrals. -/
theorem strongRelLe_lawAvg_iff {L : ℕ} (S : Fin L → Edge n) (k : ℕ) (ε : ℝ) :
    StrongRelLe (lawAvg (q := q) S) k ε ↔ ∀ p p' : ℕ, p + p' ≤ k →
      ((secChoi (n := n) (q := q) p p' fun F => ∫ g, F (circuit S g) ∂gateMeasure q L) - ((1 - ε : ℝ) : ℂ) •
          secChoi (n := n) (q := q) p p' fun F =>
            ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q)).PosSemidef ∧
        ((((1 + ε : ℝ) : ℂ) • secChoi (n := n) (q := q) p p' fun F =>
            ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q)) -
          secChoi (n := n) (q := q) p p' fun F => ∫ g, F (circuit S g) ∂gateMeasure q L).PosSemidef := by
  refine forall_congr' fun p => forall_congr' fun p' => forall_congr' fun _ => ?_
  rw [← secChoi_lawAvg p p' S, ← secChoi_haarLaw p p']
  exact Iff.rfl

/-- Strong relative error implies weak relative error. -/
theorem StrongRelLe.weakRelLe {μ : Avg n q} {k : ℕ} {ε : ℝ} (h : StrongRelLe μ k ε) : WeakRelLe μ k ε :=
  fun t ht => h t 0 ht

/-! ## The sectors `(t, 0)`: the `t`-fold Choi matrices -/

/-- A pair (row, column) of `U^{⊗t} ⊗ Ū^{⊗0}` is a pair (rows, columns) of `U^{⊗t}`. -/
def secIdx (t : ℕ) : PReg n q t 0 × PReg n q t 0 ≃ TIdx n q t where
  toFun s := (s.1.1, s.2.1)
  invFun s := ((s.1, Fin.elim0), (s.2, Fin.elim0))
  left_inv _ := Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) (Prod.ext rfl (Subsingleton.elim _ _))
  right_inv _ := rfl

theorem parRep_zero_right (t : ℕ) (U : Matrix (Reg n q) (Reg n q) ℂ) (s : PReg n q t 0 × PReg n q t 0) :
    parRep t 0 U s.1 s.2 = vecT t U (secIdx t s) := by
  simp [parRep, vecT, secIdx]

theorem secChoi_zero_right (t : ℕ) (avg : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ) :
    secChoi t 0 avg = (choiT t avg).submatrix (secIdx t) (secIdx t) := by
  ext s s'
  simp only [secChoi, choiT, Matrix.of_apply, Matrix.submatrix_apply, parRep_zero_right]

theorem continuous_choiT_entry (t : ℕ) (s s' : TIdx n q t) :
    Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => vecT t U s * star (vecT t U s') :=
  (continuous_vecT t s continuous_id).mul (continuous_vecT t s' continuous_id).star

theorem choiT_lawAvg (t : ℕ) {L : ℕ} (S : Fin L → Edge n) : choiT t (cAvg (lawAvg (q := q) S)) = lawChoi t S := by
  ext s s'
  exact cAvg_lawAvg S (continuous_choiT_entry t s s')

theorem choiT_haarLaw (t : ℕ) : choiT t (cAvg (haarLaw : Avg n q)) = haarChoi t := by
  ext s s'
  exact cAvg_haarLaw (continuous_choiT_entry t s s')

theorem choiT_randLaw (t : ℕ) (X : RandomSchedule n) :
    choiT t (cAvg (randLaw q X)) = ∑ ω, (X.prob ω : ℂ) • lawChoi t (X.sched ω).get := by
  ext s s'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact cAvg_randLaw X (continuous_choiT_entry t s s')

theorem choiT_iidLawW (t : ℕ) (w : Edge n → ℝ) (T : ℕ) :
    choiT t (cAvg (iidLawW n q w T)) = iidChoi t w T := by
  ext s s'
  simp only [iidChoi, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← choiT_lawAvg]
  exact cAvg_iidLawW w T fun U => vecT t U s * star (vecT t U s')

/-- The upper bound in the sector `(t, 0)`, with the `t`-fold Choi matrices. -/
theorem secRelUpper_zero_iff (μ : Avg n q) (t : ℕ) (C : ℝ) :
    SecRelUpper μ t 0 C ↔ ((C : ℂ) • haarChoi (n := n) (q := q) t - choiT t (cAvg μ)).PosSemidef := by
  unfold SecRelUpper
  rw [secChoi_zero_right, secChoi_zero_right, choiT_haarLaw]
  exact Matrix.posSemidef_submatrix_equiv (M := (C : ℂ) • haarChoi (n := n) (q := q) t - choiT t (cAvg μ)) (secIdx t)

/-- The lower bound in the sector `(t, 0)`, with the `t`-fold Choi matrices. -/
theorem secRelLower_zero_iff (μ : Avg n q) (t : ℕ) (c : ℝ) :
    SecRelLower μ t 0 c ↔ (choiT t (cAvg μ) - (c : ℂ) • haarChoi (n := n) (q := q) t).PosSemidef := by
  unfold SecRelLower
  rw [secChoi_zero_right, secChoi_zero_right, choiT_haarLaw]
  exact Matrix.posSemidef_submatrix_equiv (M := choiT t (cAvg μ) - (c : ℂ) • haarChoi (n := n) (q := q) t) (secIdx t)

/-! ## One copy less -/

/-- Append the output `x` and the input `y` of one more copy. -/
def snocIdx {t : ℕ} (y x : Reg n q) (s : TIdx n q t) : TIdx n q (t + 1) :=
  ((Fin.snoc s.1 x : Fin (t + 1) → Reg n q), (Fin.snoc s.2 y : Fin (t + 1) → Reg n q))

theorem vecT_snocIdx {t : ℕ} (U : Matrix (Reg n q) (Reg n q) ℂ) (y x : Reg n q) (s : TIdx n q t) :
    vecT (t + 1) U (snocIdx y x s) = vecT t U s * U x y :=
  vecT_snoc t U s x y

/-- For an ensemble of unitaries, the partial trace over the output of the last copy, at a fixed input `y`, gives the
Choi matrix with one copy less. -/
theorem sum_choiOf_snocIdx {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ] {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ}
    (hΨ : Continuous Ψ) (hU : ∀ g, Ψ g ∈ Matrix.unitaryGroup (Reg n q) ℂ) (t : ℕ) (y : Reg n q) (s s' : TIdx n q t) :
    ∑ x, choiOf (t + 1) μ Ψ (snocIdx y x s) (snocIdx y x s') = choiOf t μ Ψ s s' := by
  have h1 : ∀ g, ∑ x, Ψ g x y * star (Ψ g x y) = 1 := fun g => by
    have h := congrFun (congrFun (Rqc.conjTranspose_mul_self_of_mem_unitaryGroup (hU g)) y) y
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    calc ∑ x, Ψ g x y * star (Ψ g x y) = ∑ x, (Ψ g)ᴴ y x * Ψ g x y :=
          Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ = 1 := h
  have h2 : ∀ g, ∑ x, vecT (t + 1) (Ψ g) (snocIdx y x s) * star (vecT (t + 1) (Ψ g) (snocIdx y x s')) =
      vecT t (Ψ g) s * star (vecT t (Ψ g) s') := fun g => by
    calc ∑ x, vecT (t + 1) (Ψ g) (snocIdx y x s) * star (vecT (t + 1) (Ψ g) (snocIdx y x s'))
        = ∑ x, vecT t (Ψ g) s * star (vecT t (Ψ g) s') * (Ψ g x y * star (Ψ g x y)) :=
          Finset.sum_congr rfl fun x _ => by
            simp only [vecT_snocIdx, star_mul']
            ring
      _ = vecT t (Ψ g) s * star (vecT t (Ψ g) s') := by rw [← Finset.mul_sum, h1, mul_one]
  have hint : ∀ x, Integrable
      (fun g => vecT (t + 1) (Ψ g) (snocIdx y x s) * star (vecT (t + 1) (Ψ g) (snocIdx y x s'))) μ := fun x =>
    Rqc.integrable_of_continuous μ ((continuous_vecT (t + 1) (snocIdx y x s) hΨ).mul
      (continuous_vecT (t + 1) (snocIdx y x s') hΨ).star)
  calc ∑ x, choiOf (t + 1) μ Ψ (snocIdx y x s) (snocIdx y x s')
      = ∫ g, ∑ x, vecT (t + 1) (Ψ g) (snocIdx y x s) * star (vecT (t + 1) (Ψ g) (snocIdx y x s')) ∂μ :=
        (integral_finsetSum _ fun x _ => hint x).symm
    _ = ∫ g, vecT t (Ψ g) s * star (vecT t (Ψ g) s') ∂μ := integral_congr_ae (Filter.Eventually.of_forall h2)
    _ = choiOf t μ Ψ s s' := rfl

theorem sum_haarChoi_snocIdx (t : ℕ) (y : Reg n q) (s s' : TIdx n q t) :
    ∑ x, haarChoi (t + 1) (snocIdx y x s) (snocIdx y x s') = haarChoi t s s' :=
  sum_choiOf_snocIdx (haar (Reg n q)) (Ψ := fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ))
    continuous_subtype_val (fun U => U.2) t y s s'

theorem sum_choiT_randLaw_snocIdx (X : RandomSchedule n) (t : ℕ) (y : Reg n q) (s s' : TIdx n q t) :
    ∑ x, choiT (t + 1) (cAvg (randLaw q X)) (snocIdx y x s) (snocIdx y x s') =
      choiT t (cAvg (randLaw q X)) s s' := by
  simp only [choiT_randLaw, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact sum_choiOf_snocIdx (gateMeasure q (X.sched ω).length) (continuous_circuit (X.sched ω).get)
    (circuit_mem_unitary (X.sched ω).get) t y s s'

/-- If the partial trace of `A` over the last copy, at a fixed input `y`, is `B`, and `A` is PSD, then `B` is PSD. -/
theorem posSemidef_of_sum_snocIdx {t : ℕ} {A : Matrix (TIdx n q (t + 1)) (TIdx n q (t + 1)) ℂ}
    {B : Matrix (TIdx n q t) (TIdx n q t) ℂ} (y : Reg n q)
    (h : ∀ s s', ∑ x, A (snocIdx y x s) (snocIdx y x s') = B s s') (hA : A.PosSemidef) : B.PosSemidef := by
  have e : B = ∑ x, A.submatrix (snocIdx y x) (snocIdx y x) := by
    ext s s'
    rw [Matrix.sum_apply]
    exact (h s s').symm
  rw [e]
  exact Matrix.posSemidef_sum _ fun x _ => hA.submatrix (snocIdx y x)

/-- The upper bound with `t + 1` copies gives the upper bound with `t` copies. -/
theorem SecRelUpper.of_succ (hq : 1 ≤ q) {X : RandomSchedule n} {t : ℕ} {C : ℝ}
    (h : SecRelUpper (randLaw q X) (t + 1) 0 C) : SecRelUpper (randLaw q X) t 0 C := by
  rw [secRelUpper_zero_iff] at h ⊢
  refine posSemidef_of_sum_snocIdx (fun _ => ⟨0, hq⟩) (fun s s' => ?_) h
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_haarChoi_snocIdx, sum_choiT_randLaw_snocIdx]

/-- The lower bound with `t + 1` copies gives the lower bound with `t` copies. -/
theorem SecRelLower.of_succ (hq : 1 ≤ q) {X : RandomSchedule n} {t : ℕ} {c : ℝ}
    (h : SecRelLower (randLaw q X) (t + 1) 0 c) : SecRelLower (randLaw q X) t 0 c := by
  rw [secRelLower_zero_iff] at h ⊢
  refine posSemidef_of_sum_snocIdx (fun _ => ⟨0, hq⟩) (fun s s' => ?_) h
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_haarChoi_snocIdx, sum_choiT_randLaw_snocIdx]

/-- **Weak relative error is a condition on the sector `(k, 0)` alone**, for every random schedule. -/
theorem weakRelLe_randLaw_iff (hq : 1 ≤ q) (X : RandomSchedule n) (k : ℕ) (ε : ℝ) :
    WeakRelLe (randLaw q X) k ε ↔
      SecRelLower (randLaw q X) k 0 (1 - ε) ∧ SecRelUpper (randLaw q X) k 0 (1 + ε) := by
  constructor
  · intro h
    exact h k le_rfl
  · rintro ⟨h1, h2⟩ t ht
    induction ht using Nat.decreasingInduction with
    | self => exact ⟨h1, h2⟩
    | of_succ m _ ih => exact ⟨SecRelLower.of_succ hq ih.1, SecRelUpper.of_succ hq ih.2⟩

/-- The same for a fixed circuit. -/
theorem weakRelLe_lawAvg_iff (hq : 1 ≤ q) {L : ℕ} (S : Fin L → Edge n) (k : ℕ) (ε : ℝ) :
    WeakRelLe (lawAvg (q := q) S) k ε ↔
      SecRelLower (lawAvg (q := q) S) k 0 (1 - ε) ∧ SecRelUpper (lawAvg (q := q) S) k 0 (1 + ε) := by
  rw [← randLaw_fixed S]
  exact weakRelLe_randLaw_iff hq _ k ε

/-- The same for random edges drawn from a probability vector. -/
theorem weakRelLe_iidLawW_iff (hq : 1 ≤ q) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T k : ℕ)
    (ε : ℝ) : WeakRelLe (iidLawW n q w T) k ε ↔
      SecRelLower (iidLawW n q w T) k 0 (1 - ε) ∧ SecRelUpper (iidLawW n q w T) k 0 (1 + ε) := by
  rw [← randLaw_iidSchedule w h0 h1 T]
  exact weakRelLe_randLaw_iff hq _ k ε

/-! ## `RelDesignLe`, `IntervalProj.WeakRelLe` and `RelIidDesignLe` -/

/-- `RelDesignLe` is the two-sided bound in the sector `(t, 0)` for the law of the circuit. -/
theorem relDesignLe_iff_sector (t : ℕ) {L : ℕ} (S : Fin L → Edge n) (ε : ℝ) :
    RelDesignLe q t S ε ↔
      SecRelLower (lawAvg (q := q) S) t 0 (1 - ε) ∧ SecRelUpper (lawAvg (q := q) S) t 0 (1 + ε) := by
  rw [secRelLower_zero_iff, secRelUpper_zero_iff, choiT_lawAvg]
  exact Iff.rfl

/-- The bounds of `RelDesignLe` for all `t ≤ k`, as in the conclusion of `RelKDesign`, are `WeakRelLe`. -/
theorem forall_relDesignLe_iff_weakRelLe {L : ℕ} (S : Fin L → Edge n) (k : ℕ) (ε : ℝ) :
    (∀ t ≤ k, RelDesignLe q t S ε) ↔ WeakRelLe (lawAvg (q := q) S) k ε :=
  forall_congr' fun t => forall_congr' fun _ => relDesignLe_iff_sector t S ε

/-- **`RelDesignLe q k` is weak relative error of order `k`.** -/
theorem relDesignLe_iff_weakRelLe (hq : 1 ≤ q) (k : ℕ) {L : ℕ} (S : Fin L → Edge n) (ε : ℝ) :
    RelDesignLe q k S ε ↔ WeakRelLe (lawAvg (q := q) S) k ε :=
  (relDesignLe_iff_sector k S ε).trans (weakRelLe_lawAvg_iff hq S k ε).symm

/-- `IntervalProj.WeakRelLe` is the two-sided bound in the sector `(t, 0)` for the law of the circuit. -/
theorem intervalProj_weakRelLe_iff_sector (t : ℕ) {L : ℕ} (S : Fin L → Edge n) (ε : ℝ) :
    IntervalProj.WeakRelLe q t S ε ↔
      SecRelLower (lawAvg (q := q) S) t 0 (1 - ε) ∧ SecRelUpper (lawAvg (q := q) S) t 0 (1 + ε) :=
  relDesignLe_iff_sector t S ε

/-- **`IntervalProj.WeakRelLe q k` is weak relative error of order `k`.** -/
theorem intervalProj_weakRelLe_iff_weakRelLe (hq : 1 ≤ q) (k : ℕ) {L : ℕ} (S : Fin L → Edge n) (ε : ℝ) :
    IntervalProj.WeakRelLe q k S ε ↔ WeakRelLe (lawAvg (q := q) S) k ε :=
  relDesignLe_iff_weakRelLe hq k S ε

/-- `RelIidDesignLe` is the two-sided bound in the sector `(t, 0)` for the law of the random circuit. -/
theorem relIidDesignLe_iff_sector (t : ℕ) (w : Edge n → ℝ) (T : ℕ) (ε : ℝ) :
    RelIidDesignLe q t w T ε ↔
      SecRelLower (iidLawW n q w T) t 0 (1 - ε) ∧ SecRelUpper (iidLawW n q w T) t 0 (1 + ε) := by
  rw [secRelLower_zero_iff, secRelUpper_zero_iff, choiT_iidLawW]
  exact Iff.rfl

/-- The bounds of `RelIidDesignLe` for all `t ≤ k`, as in the conclusion of `RelRandomEdge`, are `WeakRelLe`. -/
theorem forall_relIidDesignLe_iff_weakRelLe (w : Edge n → ℝ) (T k : ℕ) (ε : ℝ) :
    (∀ t ≤ k, RelIidDesignLe q t w T ε) ↔ WeakRelLe (iidLawW n q w T) k ε :=
  forall_congr' fun t => forall_congr' fun _ => relIidDesignLe_iff_sector t w T ε

/-- **`RelIidDesignLe q k` is weak relative error of order `k`**, for a probability vector `w`. -/
theorem relIidDesignLe_iff_weakRelLe (hq : 1 ≤ q) (k : ℕ) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (T : ℕ) (ε : ℝ) : RelIidDesignLe q k w T ε ↔ WeakRelLe (iidLawW n q w T) k ε :=
  (relIidDesignLe_iff_sector k w T ε).trans (weakRelLe_iidLawW_iff hq h0 h1 T k ε).symm

/-! ## Two copies: the Choi matrix `choi2` -/

/-- The indices of `U^{⊗2}` as pairs. -/
def twoIdx : TIdx n q 2 ≃ (Reg n q × Reg n q) × (Reg n q × Reg n q) :=
  (finTwoArrowEquiv (Reg n q)).prodCongr (finTwoArrowEquiv (Reg n q))

theorem vecT_two (U : Matrix (Reg n q) (Reg n q) ℂ) (s : TIdx n q 2) :
    vecT 2 U s = (U ⊗ₖ U) (twoIdx s).1 (twoIdx s).2 := by
  rw [vecT, Fin.prod_univ_two]
  rfl

theorem choiT_two (avg : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ) :
    choiT 2 avg = (choi2 avg).submatrix twoIdx twoIdx := by
  ext s s'
  simp only [choiT, choi2, Matrix.of_apply, Matrix.submatrix_apply, vecT_two]

theorem continuous_choi2_entry (k l : (Reg n q × Reg n q) × (Reg n q × Reg n q)) :
    Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => (U ⊗ₖ U) k.1 k.2 * star ((U ⊗ₖ U) l.1 l.2) := by
  have h : ∀ x y : Reg n q × Reg n q, Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => (U ⊗ₖ U) x y := by
    intro x y
    simp only [Matrix.kroneckerMap_apply]
    exact (continuous_id.matrix_elem x.1 y.1).mul (continuous_id.matrix_elem x.2 y.2)
  exact (h k.1 k.2).mul (h l.1 l.2).star

theorem choi2_lawAvg {L : ℕ} (S : Fin L → Edge n) :
    choi2 (cAvg (lawAvg (q := q) S)) =
      choi2 (n := n) (q := q) fun F => ∫ g, F (circuit S g) ∂gateMeasure q L := by
  ext k l
  exact cAvg_lawAvg S (continuous_choi2_entry k l)

theorem choi2_haarLaw :
    choi2 (cAvg (haarLaw : Avg n q)) =
      choi2 (n := n) (q := q) fun F => ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) := by
  ext k l
  exact cAvg_haarLaw (continuous_choi2_entry k l)

theorem choi2_randLaw (X : RandomSchedule n) :
    choi2 (cAvg (randLaw q X)) = ∑ ω, (X.prob ω : ℂ) •
      choi2 (n := n) (q := q) fun F => ∫ g, F (circuit (X.sched ω).get g) ∂gateMeasure q (X.sched ω).length := by
  ext k l
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact cAvg_randLaw X (continuous_choi2_entry k l)

/-- The upper bound in the sector `(2, 0)`, with the Choi matrices `choi2`. -/
theorem secRelUpper_two_iff (μ : Avg n q) (C : ℝ) :
    SecRelUpper μ 2 0 C ↔ ((C : ℂ) • choi2 (cAvg (haarLaw : Avg n q)) - choi2 (cAvg μ)).PosSemidef := by
  rw [secRelUpper_zero_iff, ← choiT_haarLaw, choiT_two, choiT_two]
  exact Matrix.posSemidef_submatrix_equiv
    (M := (C : ℂ) • choi2 (cAvg (haarLaw : Avg n q)) - choi2 (cAvg μ)) twoIdx

/-- The lower bound in the sector `(2, 0)`, with the Choi matrices `choi2`. -/
theorem secRelLower_two_iff (μ : Avg n q) (c : ℝ) :
    SecRelLower μ 2 0 c ↔ (choi2 (cAvg μ) - (c : ℂ) • choi2 (cAvg (haarLaw : Avg n q))).PosSemidef := by
  rw [secRelLower_zero_iff, ← choiT_haarLaw, choiT_two, choiT_two]
  exact Matrix.posSemidef_submatrix_equiv
    (M := choi2 (cAvg μ) - (c : ℂ) • choi2 (cAvg (haarLaw : Avg n q))) twoIdx

/-! ## The two-copy channel as a linear image of its Choi matrix -/

/-- `|a⟩⟨b| ⊗ 1` for `t = (a, b)`. -/
def unitKron {M R : Type*} [DecidableEq M] [DecidableEq R] (t : M × M) : Matrix (M × R) (M × R) ℂ :=
  Matrix.single t.1 t.2 (1 : ℂ) ⊗ₖ (1 : Matrix R R ℂ)

theorem kron_one_eq_sum_unitKron {M R : Type*} [Fintype M] [DecidableEq M] [DecidableEq R] (A : Matrix M M ℂ) :
    A ⊗ₖ (1 : Matrix R R ℂ) = ∑ t : M × M, A t.1 t.2 • unitKron t := by
  rw [Fintype.sum_prod_type]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [unitKron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]

theorem Phi_sum {B T ι : Type*} [Fintype B] [Fintype T] (N : T → Matrix B B ℂ) (ρ : Matrix B B ℂ) (s : Finset ι)
    (P : ι → Matrix T T ℂ) : Phi N ρ (∑ i ∈ s, P i) = ∑ i ∈ s, Phi N ρ (P i) := by
  simp only [Phi, Matrix.sum_apply, Finset.sum_smul]
  calc ∑ t, ∑ t', ∑ i ∈ s, P i t t' • (N t * ρ * (N t')ᴴ)
      = ∑ t, ∑ i ∈ s, ∑ t', P i t t' • (N t * ρ * (N t')ᴴ) := Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ i ∈ s, ∑ t, ∑ t', P i t t' • (N t * ρ * (N t')ᴴ) := Finset.sum_comm

section Channel

variable {R : Type} [Fintype R] [DecidableEq R]

theorem twoCopyConj_eq_Phi (C : Matrix (Reg n q) (Reg n q) ℂ) (ρ : TwoCopyOp n q R) :
    twoCopyConj C ρ = Phi unitKron ρ (Matrix.of fun t t' : (Reg n q × Reg n q) × (Reg n q × Reg n q) =>
      (C ⊗ₖ C) t.1 t.2 * star ((C ⊗ₖ C) t'.1 t'.2)) := by
  unfold twoCopyConj
  rw [kron_one_eq_sum_unitKron (C ⊗ₖ C)]
  exact expand_sandwich (fun t : (Reg n q × Reg n q) × (Reg n q × Reg n q) => (C ⊗ₖ C) t.1 t.2) unitKron ρ

/-- The average of `(U ⊗ U ⊗ 1) ρ (U ⊗ U ⊗ 1)†` is the image of the Choi matrix under `Phi`. -/
theorem of_integral_twoCopyConj {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ] {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ}
    (hΨ : Continuous Ψ) (ρ : TwoCopyOp n q R) :
    (Matrix.of fun a b => ∫ g, twoCopyConj (Ψ g) ρ a b ∂μ) =
      Phi unitKron ρ (choi2 (n := n) (q := q) fun F => ∫ g, F (Ψ g) ∂μ) := by
  have hint : ∀ t t' : (Reg n q × Reg n q) × (Reg n q × Reg n q),
      Integrable (fun g => (Ψ g ⊗ₖ Ψ g) t.1 t.2 * star ((Ψ g ⊗ₖ Ψ g) t'.1 t'.2)) μ := fun t t' =>
    Rqc.integrable_of_continuous μ ((continuous_choi2_entry t t').comp hΨ)
  ext a b
  simp only [twoCopyConj_eq_Phi, Matrix.of_apply, Phi, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ => (hint t t').mul_const _]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ fun t' _ => (hint t t').mul_const _]
  refine Finset.sum_congr rfl fun t' _ => ?_
  exact integral_mul_const _ _

theorem haarMoment_eq_Phi (ρ : TwoCopyOp n q R) :
    haarMoment ρ = Phi unitKron ρ (choi2 (cAvg (haarLaw : Avg n q))) := by
  rw [choi2_haarLaw]
  exact of_integral_twoCopyConj (haar (Reg n q))
    (Ψ := fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val ρ

theorem moment_eq_Phi (X : RandomSchedule n) (ρ : TwoCopyOp n q R) :
    X.moment ρ = Phi unitKron ρ (choi2 (cAvg (randLaw q X))) := by
  rw [choi2_randLaw, Phi_sum]
  ext a b
  simp only [StrongDesign.RandomSchedule.moment, Matrix.of_apply, Matrix.sum_apply, Phi_smul, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  exact congrFun (congrFun (of_integral_twoCopyConj (gateMeasure q (X.sched ω).length)
    (continuous_circuit (X.sched ω).get) ρ) a) b

/-- The channel of `BlockEquilibration` for the gate list of `S`. -/
theorem circuitMoment_eq_Phi {L : ℕ} (S : Fin L → Edge n) (ρ : TwoCopyOp n q R) :
    BlockEquilibration.circuitMoment (q := q) (toGateList S) ρ =
      Phi unitKron ρ (choi2 (cAvg (lawAvg (q := q) S))) := by
  rw [choi2_lawAvg]
  ext a b
  exact (integral_circuit_toGateList S fun C => StrongDesign.twoCopyConj C ρ a b).trans
    (congrFun (congrFun (of_integral_twoCopyConj (gateMeasure q L) (continuous_circuit S) ρ) a) b)

end Channel

/-! ## The Choi matrix as a value of the two-copy channel -/

/-- `twoCopyConj_Xchoi` of `StrongDesign/BridgeBE.lean` for `StrongDesign.twoCopyConj`, which has the same body. -/
theorem twoCopyConj_Xchoi_apply (C : Matrix (Reg n q) (Reg n q) ℂ)
    (a b : (Reg n q × Reg n q) × (Reg n q × Reg n q)) :
    StrongDesign.twoCopyConj C Xchoi a b = (C ⊗ₖ C) a.1 a.2 * star ((C ⊗ₖ C) b.1 b.2) :=
  StrongDesign.twoCopyConj_Xchoi C a b

theorem moment_Xchoi (X : RandomSchedule n) :
    X.moment (Xchoi (n := n) (q := q)) = choi2 (cAvg (randLaw q X)) := by
  rw [choi2_randLaw]
  ext a b
  simp only [StrongDesign.RandomSchedule.moment, choi2, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, twoCopyConj_Xchoi_apply]

theorem haarMoment_Xchoi_eq_choi2 :
    StrongDesign.haarMoment (Xchoi (n := n) (q := q)) = choi2 (cAvg (haarLaw : Avg n q)) := by
  rw [choi2_haarLaw]
  ext a b
  simp only [StrongDesign.haarMoment, choi2, Matrix.of_apply, twoCopyConj_Xchoi_apply]

/-! ## `MomentLe`, `MomentGe`, `RelErr` and `MomentBetween` -/

/-- **Upper bounds on two copies.** The channel order on all positive inputs with a reference system is the PSD order of
the Choi matrices in the sector `(2, 0)`. -/
theorem momentLe_iff_secRelUpper (X : RandomSchedule n) (b : ℝ) :
    X.MomentLe q b ↔ SecRelUpper (randLaw q X) 2 0 b := by
  rw [secRelUpper_two_iff]
  constructor
  · intro h
    have h1 := h (Reg n q × Reg n q) Xchoi Xchoi_posSemidef
    rwa [haarMoment_Xchoi_eq_choi2, moment_Xchoi] at h1
  · intro h R _ _ ρ hρ
    rw [haarMoment_eq_Phi, moment_eq_Phi, ← Phi_smul, ← Phi_sub]
    exact Phi_posSemidef _ hρ h

/-- **Lower bounds on two copies.** -/
theorem momentGe_iff_secRelLower (X : RandomSchedule n) (a : ℝ) :
    X.MomentGe q a ↔ SecRelLower (randLaw q X) 2 0 a := by
  rw [secRelLower_two_iff]
  constructor
  · intro h
    have h1 := h (Reg n q × Reg n q) Xchoi Xchoi_posSemidef
    rwa [haarMoment_Xchoi_eq_choi2, moment_Xchoi] at h1
  · intro h R _ _ ρ hρ
    rw [haarMoment_eq_Phi, moment_eq_Phi, ← Phi_smul, ← Phi_sub]
    exact Phi_posSemidef _ hρ h

/-- **`MomentGe q (1 − ε)` and `MomentLe q (1 + ε)` together are weak relative error of order `2`.** -/
theorem moment_iff_weakRelLe (hq : 1 ≤ q) (X : RandomSchedule n) (ε : ℝ) :
    (X.MomentGe q (1 - ε) ∧ X.MomentLe q (1 + ε)) ↔ WeakRelLe (randLaw q X) 2 ε :=
  (and_congr (momentGe_iff_secRelLower X (1 - ε)) (momentLe_iff_secRelUpper X (1 + ε))).trans
    (weakRelLe_randLaw_iff hq X 2 ε).symm

/-- `RelErr` is the two-sided bound in the sector `(2, 0)` for the law of the circuit. -/
theorem relErr_iff_sector {L : ℕ} (S : Fin L → Edge n) (ε : ℝ) :
    RelErr (q := q) S ε ↔
      SecRelLower (lawAvg (q := q) S) 2 0 (1 - ε) ∧ SecRelUpper (lawAvg (q := q) S) 2 0 (1 + ε) := by
  rw [secRelLower_two_iff, secRelUpper_two_iff, choi2_lawAvg, choi2_haarLaw]
  exact Iff.rfl

/-- **`RelErr` is weak relative error of order `2`.** -/
theorem relErr_iff_weakRelLe (hq : 1 ≤ q) {L : ℕ} (S : Fin L → Edge n) (ε : ℝ) :
    RelErr (q := q) S ε ↔ WeakRelLe (lawAvg (q := q) S) 2 ε :=
  (relErr_iff_sector S ε).trans (weakRelLe_lawAvg_iff hq S 2 ε).symm

/-- `MomentBetween` of `BlockEquilibration`, for the gate list of `S`, is a lower and an upper bound in the sector
`(2, 0)`. -/
theorem momentBetween_iff_sector {L : ℕ} (S : Fin L → Edge n) (a b : ℝ) :
    BlockEquilibration.MomentBetween (q := q) (toGateList S) a b ↔
      SecRelLower (lawAvg (q := q) S) 2 0 a ∧ SecRelUpper (lawAvg (q := q) S) 2 0 b := by
  rw [secRelLower_two_iff, secRelUpper_two_iff]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h (Reg n q × Reg n q) Xchoi Xchoi_posSemidef
    rw [circuitMoment_Xchoi, StrongDesign.haarMoment_Xchoi, ← choi2_lawAvg S, ← choi2_haarLaw] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ R _ _ ρ hρ
    have e1 := circuitMoment_eq_Phi (q := q) S ρ
    have e2 : BlockEquilibration.haarMoment ρ = Phi unitKron ρ (choi2 (cAvg (haarLaw : Avg n q))) :=
      (haarMoment_eq_haarMoment ρ).symm.trans (haarMoment_eq_Phi ρ)
    rw [e1, e2, ← Phi_smul, ← Phi_smul, ← Phi_sub, ← Phi_sub]
    exact ⟨Phi_posSemidef _ hρ h1, Phi_posSemidef _ hρ h2⟩

/-- **`MomentBetween (1 − ε) (1 + ε)` is weak relative error of order `2`.** -/
theorem momentBetween_iff_weakRelLe (hq : 1 ≤ q) {L : ℕ} (S : Fin L → Edge n) (ε : ℝ) :
    BlockEquilibration.MomentBetween (q := q) (toGateList S) (1 - ε) (1 + ε) ↔
      WeakRelLe (lawAvg (q := q) S) 2 ε :=
  (momentBetween_iff_sector S (1 - ε) (1 + ε)).trans (weakRelLe_lawAvg_iff hq S 2 ε).symm

end StrongKDesign

end

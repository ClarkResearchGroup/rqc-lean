import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.TwoCopies.Criteria.RandomEdgeSameTypes
import Designs.TwoCopies.FlipRatio.CircuitBound
import Misc.Designs.Sharpenings.GridStrongRel.KernelBounds
import Misc.Designs.Sharpenings.GridStrongRel.MixedSector

/-!
# From the row sums of the character chain to strong relative-error 2-designs

For every circuit that touches all sites: if the chain on sets of sites `schedAct q S` keeps at most the weight `w` on
the sets other than `∅` and the set of all sites, from every start (`RowLe q S w`), then the circuit is a strong
2-design with relative error `2 q^(2n) w`.

The error has to be bounded in the sectors `(p, p')` with `p + p' ≤ 2`. The sectors `(t, 0)` follow from the pointwise
bound on the sign kernel, the sector `(1, 1)` from the pointwise bound on the support chain (`MixedSector.lean`), and
the sectors `(0, t)` from `(t, 0)` by complex conjugation.

## Main results

* `formAvg_swap`: the quadratic form in the sector `(0, t)` is one in the sector `(t, 0)`.
* `isStrongRelativeDesign_of_rowLe`: the design property.
-/

open MeasureTheory

noncomputable section

namespace StrongDesign.GridSharp

open BlockEquilibration
open StrongKDesign (PReg parRep secForm formAvg SecRelLower SecRelUpper WeakRelLe lawAvg isLawOf_circuitLaw
  isStrongRelativeDesign_circuitLaw_iff momentBetween_iff_weakRelLe)

variable {n q : ℕ}

/-! ## Queries to the conjugate only -/

/-- `t` copies of `Ū` are the complex conjugate of `t` copies of `U`. -/
private theorem parRep_swap {t : ℕ} (U : Matrix (Reg n q) (Reg n q) ℂ) (x y : PReg n q 0 t) :
    parRep t 0 U (x.2, x.1) (y.2, y.1) = star (parRep 0 t U x y) := by
  simp only [parRep, Matrix.of_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one, one_mul, star_prod, star_star]

/-- The quadratic form in the sector `(0, t)` at `z` is the one in the sector `(t, 0)` at the complex conjugate of
`z`. -/
theorem formAvg_swap {t : ℕ} (μ : Measure (UG (Reg n q))) (z : PReg n q 0 t × PReg n q 0 t → ℂ) :
    formAvg μ z =
      formAvg μ (fun s : PReg n q t 0 × PReg n q t 0 => star (z ((s.1.2, s.1.1), (s.2.2, s.2.1)))) := by
  have h : ∀ U : Matrix (Reg n q) (Reg n q) ℂ,
      secForm (fun s : PReg n q t 0 × PReg n q t 0 => star (z ((s.1.2, s.1.1), (s.2.2, s.2.1)))) U =
        star (secForm z U) := by
    intro U
    unfold secForm
    rw [star_sum]
    refine Eq.symm (Fintype.sum_equiv (Equiv.prodCongr (Equiv.prodComm (Fin 0 → Reg n q) (Fin t → Reg n q))
      (Equiv.prodComm (Fin 0 → Reg n q) (Fin t → Reg n q))) _ _ fun s => ?_)
    show star (star (z s) * parRep 0 t U s.1 s.2) =
      star (star (z s)) * parRep t 0 U (s.1.2, s.1.1) (s.2.2, s.2.1)
    rw [parRep_swap U s.1 s.2, star_mul']
  unfold formAvg
  refine integral_congr_ae (.of_forall fun U => ?_)
  show Complex.normSq (secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)) = Complex.normSq (secForm _ _)
  rw [h, Complex.star_def, Complex.normSq_conj]

/-- Bounds with `t` queries to `U` give the same bounds with `t` queries to `Ū`. -/
private theorem secRel_zero_left {S : List (Edge n)} {t : ℕ} {a b : ℝ}
    (h : SecRelLower (lawAvg (q := q) S.get) t 0 a ∧ SecRelUpper (lawAvg (q := q) S.get) t 0 b) :
    SecRelLower (lawAvg (q := q) S.get) 0 t a ∧ SecRelUpper (lawAvg (q := q) S.get) 0 t b := by
  have hlaw := isLawOf_circuitLaw (q := q) S.get
  constructor
  · refine (hlaw.secRelLower_iff 0 t a).2 fun z => ?_
    rw [formAvg_swap (haar (Reg n q)) z, formAvg_swap (ApproxDesign.circuitLaw q S.get) z]
    exact (hlaw.secRelLower_iff t 0 a).1 h.1 _
  · refine (hlaw.secRelUpper_iff 0 t b).2 fun z => ?_
    rw [formAvg_swap (haar (Reg n q)) z, formAvg_swap (ApproxDesign.circuitLaw q S.get) z]
    exact (hlaw.secRelUpper_iff t 0 b).1 h.2 _

/-! ## All sectors -/

/-- Queries to `U` only. -/
private theorem weakRelLe_of_rowLe (hq : 2 ≤ q) (hn : 1 ≤ n) {S : List (Edge n)} (hS : EveryTouched S.get) {w ε : ℝ}
    (hw : RowLe (q : ℝ) S w) (hε : 2 * (q : ℝ) ^ (2 * n) * w ≤ ε) : WeakRelLe (lawAvg (q := q) S.get) 2 ε := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  refine (momentBetween_iff_weakRelLe (q := q) (by omega) S.get ε).1
    (momentBetween_of_kernel_ratio hn hq (cover_toGateList hS) fun ς τ hςτ => ?_)
  have hp := sectorWeight_pos hq1 τ
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_schedKernel_sub_le hq hw hςτ)
  have h3 : 2 * (q : ℝ) ^ (2 * n) * w * sectorWeight (q : ℝ) τ ≤ ε * sectorWeight (q : ℝ) τ :=
    mul_le_mul_of_nonneg_right hε hp.le
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · linarith only [h1, h3]
  · linarith only [h2, h3]

/-- **From row sums to strong relative-error 2-designs**, for every circuit that touches all sites. If from every set of
sites the chain `schedAct q S` ends with weight at most `w` on the sets other than `∅` and the set of all sites, then
the circuit is a strong 2-design with relative error `2 q^(2n) w`. -/
theorem isStrongRelativeDesign_of_rowLe (hq : 2 ≤ q) (hn : 1 ≤ n) {S : List (Edge n)}
    (hS : EveryTouched S.get) {w ε : ℝ} (hw : RowLe (q : ℝ) S w) (hε : 2 * (q : ℝ) ^ (2 * n) * w ≤ ε) :
    ApproxDesign.IsStrongRelativeDesign (ApproxDesign.circuitLaw q S.get) 2 ε := by
  have : NeZero q := ⟨by omega⟩
  have hw0 : 0 ≤ w := by
    have h := hw ∅
    rw [schedAct_empty] at h
    simpa [nontriv] using h
  have hQ : 0 ≤ (q : ℝ) ^ (2 * n) * w := mul_nonneg (by positivity) hw0
  have hε1 : (q : ℝ) ^ (2 * n) * w ≤ ε := by linarith only [hQ, hε]
  have h20 := weakRelLe_of_rowLe hq hn hS hw hε
  have h11 := secRel_one_one hq hn hS (hQ.trans hε1) fun A B hA hB =>
    (abs_suppKernel_sub_le hq hn hw hA hB).trans
      (mul_le_mul_of_nonneg_right hε1 (Graphical.pihat_nonneg hq hn B))
  refine (isStrongRelativeDesign_circuitLaw_iff (q := q) (by omega) S.get 2 ε).2 fun p p' hp => ?_
  rcases Nat.eq_zero_or_pos p' with rfl | h0'
  · exact h20 p (by omega)
  rcases Nat.eq_zero_or_pos p with rfl | h0
  · exact secRel_zero_left (h20 p' (by omega))
  obtain rfl : p = 1 := by omega
  obtain rfl : p' = 1 := by omega
  exact h11

end StrongDesign.GridSharp

end

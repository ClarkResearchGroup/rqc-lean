import Misc.Designs.StrongDesign.Core.SiteWeight
import Misc.Designs.StrongKDesign.StrongRelLowerArith
import Misc.Designs.StrongKDesign.StrongRelLowerStatement
import Misc.Designs.StrongKDesign.StrongRelTest

/-!
# Strong relative error needs linear depth

A random circuit of `T` layers of disjoint two-site Haar gates that is a strong `k`-design with relative error `ε`,
`k ≥ 2`, satisfies `(2 / (q² + 1))^T ≤ (1 + ε) n (q² − 1) / (q^(2n) − 1)`. For `ε ≤ 1` and `n ≥ 2` this gives
`T ≥ n / 2`. The geometry is arbitrary, and the layers may be correlated.

## Proof

Let `A` be a traceless operator on one site, and let `siteWeight` be the squared norm of the part of an operator that
acts on single sites (`Misc/Designs/StrongDesign/Core/SiteWeight.lean`).

* Each entry of `avgOn {j}ᶜ (C† A C)` is a linear combination of the numbers `conj(C a b) · C d e`, so strong relative
  error bounds the average of its square by `1 + ε` times the Haar average (`mean_sq_avgOn_le_of_strongRelLe`). The sum
  over the sites `j` and the entries gives the same bound for the site weight (`mean_siteWeight_le_of_strongRelLe`).
* The circuit average of the site weight of `C† A C` is at least `(2 / (q² + 1))^T ‖A‖²` (`siteWeight_circuit_ge`), and
  the Haar average is `n (q² − 1) / (q^(2n) − 1) ‖A‖²` (`integral_siteWeight_haar`).
* `half_le_of_layer_bound` turns the inequality into `T ≥ n / 2`.

## Main results

* **`strongRelDepthLower : StrongRelDepthLower`**: the inequality between `T`, `n`, `q` and `ε`.
* **`strongRelDepthHalf : StrongRelDepthHalf`**: relative error `ε ≤ 1` at order `k ≥ 2` needs depth `T ≥ n / 2`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The site weight as a sum over entries -/

private theorem continuous_avgOn_entry {G : Type*} [TopologicalSpace G] (D : Finset (Fin n)) (x y : Reg n q)
    {F : G → Matrix (Reg n q) (Reg n q) ℂ} (hF : Continuous F) : Continuous fun g => ‖avgOn D (F g) x y‖ ^ 2 := by
  have h : Continuous fun g => avgOn D (F g) x y := by
    simp only [avgOn, Matrix.of_apply]
    split_ifs
    · exact (continuous_finsetSum _ fun z _ => hF.matrix_elem _ _).div_const _
    · exact continuous_const
  exact h.norm.pow 2

private theorem integral_siteWeight_eq_sum {G : Type*} [MeasurableSpace G] (μ : Measure G)
    (F : G → Matrix (Reg n q) (Reg n q) ℂ)
    (hF : ∀ (D : Finset (Fin n)) (x y : Reg n q), Integrable (fun g => ‖avgOn D (F g) x y‖ ^ 2) μ) :
    ∫ g, siteWeight (F g) ∂μ = ∑ j : Fin n, ∑ x, ∑ y, ∫ g, ‖avgOn {j}ᶜ (F g) x y‖ ^ 2 ∂μ := by
  unfold siteWeight hsSq
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hF _ x y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hF _ x y]
  exact Finset.sum_congr rfl fun x _ => integral_finsetSum _ fun y _ => hF _ x y

private theorem mean_sum_schedule (X : RandomSchedule n) {ι : Type*} [Fintype ι] (f : ι → List (Edge n) → ℝ) :
    X.mean (fun S => ∑ i, f i S) = ∑ i, X.mean (f i) := by
  simp only [RandomSchedule.mean, Finset.mul_sum]
  exact Finset.sum_comm

/-! ## The bound on the site weight -/

/-- Under strong relative error `ε` at order `k ≥ 2`, the average of the squared modulus of every entry of
`avgOn D (C† A C)` over the circuit unitary `C` is at most `1 + ε` times its Haar average. -/
theorem mean_sq_avgOn_le_of_strongRelLe {X : RandomSchedule n} {k : ℕ} {ε : ℝ}
    (h : StrongRelLe (randLaw q X) k ε) (hk : 2 ≤ k) (D : Finset (Fin n)) (A : Matrix (Reg n q) (Reg n q) ℂ)
    (x y : Reg n q) :
    X.mean (fun S => ∫ g, ‖avgOn D ((circuit S.get g)ᴴ * A * circuit S.get g) x y‖ ^ 2 ∂gateMeasure q S.length) ≤
      (1 + ε) * ∫ U : UG (Reg n q), ‖avgOn D ((U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * A *
        (U : Matrix (Reg n q) (Reg n q) ℂ)) x y‖ ^ 2 ∂haar (Reg n q) := by
  simp only [avgOn_conj_apply]
  exact mean_sq_le_of_strongRelLe_one_one h hk (avgCoeff D A x y)

/-- Under strong relative error `ε` at order `k ≥ 2`, the average of the site weight of `C† A C` over the circuit
unitary `C` is at most `1 + ε` times its Haar average. -/
theorem mean_siteWeight_le_of_strongRelLe {X : RandomSchedule n} {k : ℕ} {ε : ℝ}
    (h : StrongRelLe (randLaw q X) k ε) (hk : 2 ≤ k) (A : Matrix (Reg n q) (Reg n q) ℂ) :
    X.mean (fun S => ∫ g, siteWeight ((circuit S.get g)ᴴ * A * circuit S.get g) ∂gateMeasure q S.length) ≤
      (1 + ε) * ∫ U : UG (Reg n q), siteWeight ((U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * A *
        (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) := by
  have hcirc : ∀ S : List (Edge n),
      ∫ g, siteWeight ((circuit S.get g)ᴴ * A * circuit S.get g) ∂gateMeasure q S.length =
        ∑ j : Fin n, ∑ x, ∑ y,
          ∫ g, ‖avgOn {j}ᶜ ((circuit S.get g)ᴴ * A * circuit S.get g) x y‖ ^ 2 ∂gateMeasure q S.length :=
    fun S => integral_siteWeight_eq_sum _ (fun g => (circuit S.get g)ᴴ * A * circuit S.get g) fun D x y =>
      integrable_gate_of_continuous (continuous_avgOn_entry D x y
        (((continuous_circuit S.get).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
          (continuous_circuit S.get)))
  have hhaar := integral_siteWeight_eq_sum (haar (Reg n q))
    (fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * A * (U : Matrix (Reg n q) (Reg n q) ℂ))
    fun D x y => integrable_haar_of_continuous (continuous_avgOn_entry D x y
      ((continuous_subtype_val.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_subtype_val))
  simp only [hcirc]
  rw [hhaar, mean_sum_schedule, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mean_sum_schedule, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mean_sum_schedule, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => mean_sq_avgOn_le_of_strongRelLe h hk {j}ᶜ A x y

/-! ## The depth bounds -/

/-- **Depth lower bound for strong relative error**: a random circuit of `T` layers of disjoint two-site Haar gates with
strong relative error `ε` at order `k ≥ 2` satisfies `(2 / (q² + 1))^T ≤ (1 + ε) n (q² − 1) / (q^(2n) − 1)`. -/
theorem strongRelDepthLower : StrongRelDepthLower := by
  intro n q k T ε X hn hq hk hlay h
  obtain ⟨A, hA, hpos, hw⟩ := exists_siteWeight_eq_hsSq (n := n) hq hn
  have hlow : (2 / ((q : ℝ) ^ 2 + 1)) ^ T * hsSq A ≤
      X.mean (fun S => ∫ g, siteWeight ((circuit S.get g)ᴴ * A * circuit S.get g) ∂gateMeasure q S.length) := by
    calc (2 / ((q : ℝ) ^ 2 + 1)) ^ T * hsSq A
        = ∑ ω, X.prob ω * ((2 / ((q : ℝ) ^ 2 + 1)) ^ T * hsSq A) := by rw [← Finset.sum_mul, X.sum_prob, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (by rw [← hw]; exact siteWeight_circuit_ge hq (X.sched ω) (hlay ω) hA) (X.prob_nonneg ω)
  have hup := mean_siteWeight_le_of_strongRelLe h hk A
  rw [integral_siteWeight_haar hq hn hA, ← mul_assoc (1 + ε)] at hup
  exact le_of_mul_le_mul_right (hlow.trans hup) hpos

/-- **Linear depth**: strong relative error `ε ≤ 1` at order `k ≥ 2` needs at least `n / 2` layers of disjoint two-site
gates, for every geometry. -/
theorem strongRelDepthHalf : StrongRelDepthHalf := fun n q k T ε X hn hq hk hε hlay h =>
  half_le_of_layer_bound hn hq hε (strongRelDepthLower n q k T ε X (by omega) hq hk hlay h)

end StrongKDesign

end

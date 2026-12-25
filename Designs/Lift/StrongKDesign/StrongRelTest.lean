import StrongKDesign.Matching.Edge
import StrongKDesign.Matching.RelStatement
import StrongKDesign.Mono
import StrongKDesign.StrongRelLowerStatement

/-!
# Strong relative error bounds averages of squares of linear functions of the representation

Let `R(U) = U^{⊗p} ⊗ Ū^{⊗p'}` (`parRep p p' U`). The quadratic form of the Choi matrix `secChoi p p' avg` at a vector
`v` is the average of `|∑ₛ conj(vₛ) R(U)ₛ|²`. The upper half of `StrongRelLe` therefore bounds the average of
`|∑ₛ cₛ R(U)ₛ|²` over a random circuit by `1 + ε` times its Haar average, for all coefficients `c`.

## Main results

* `secChoi_scheduleAvgC_form`, `secChoi_haarAvgC_form`: the quadratic forms of the two Choi matrices.
* `mean_sq_le_of_strongRelLe`: the bound in a sector `p + p' ≤ k`.
* `mean_sq_le_of_strongRelLe_one_one`: the case `p = p' = 1`, for the functions `∑ c a b d e · conj(C a b) · C d e` of
  the unitary `C`.
* `scheduleAvgC_matching`, `isLayered_matchSchedule`: independent random matchings are the random schedule
  `matchSchedule n T`, and each of its gate lists consists of `T` layers of disjoint gates.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Quadratic forms -/

/-- The quadratic form of the matrix `∫ fₛ conj fₛ'` at `v` is `∫ |∑ₛ conj(vₛ) fₛ|²`. -/
theorem star_dotProduct_integral_mulVec {G σ : Type*} [MeasurableSpace G] [Fintype σ] (μ : Measure G)
    (f : σ → G → ℂ) (hf : ∀ s s', Integrable (fun g => f s g * star (f s' g)) μ) (v : σ → ℂ) :
    star v ⬝ᵥ ((Matrix.of fun s s' => ∫ g, f s g * star (f s' g) ∂μ) *ᵥ v) =
      ((∫ g, ‖∑ s, star (v s) * f s g‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hpt : ∀ g, ((‖∑ s, star (v s) * f s g‖ ^ 2 : ℝ) : ℂ) =
      ∑ s, ∑ s', star (v s) * (f s g * star (f s' g) * v s') := fun g => by
    rw [hsq, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [star_mul', star_star]
    ring
  have hint : ∀ s s', Integrable (fun g => star (v s) * (f s g * star (f s' g) * v s')) μ :=
    fun s s' => ((hf s s').mul_const _).const_mul _
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun s' _ => hint s s']
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun s' _ => hint s s']
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [integral_const_mul, integral_mul_const]

/-- The quadratic form of the Choi matrix of a random circuit at `v` is the average of `|∑ₛ conj(vₛ) R(U)ₛ|²` over the
schedule and the gates. -/
theorem secChoi_scheduleAvgC_form (p p' : ℕ) (X : RandomSchedule n) (v : PReg n q p p' × PReg n q p p' → ℂ) :
    star v ⬝ᵥ (secChoi p p' (scheduleAvgC q X) *ᵥ v) =
      ((X.mean fun S => ∫ g, ‖∑ s, star (v s) * parRep p p' (circuit S.get g) s.1 s.2‖ ^ 2
        ∂gateMeasure q S.length : ℝ) : ℂ) := by
  have hM : secChoi p p' (scheduleAvgC q X) = ∑ ω, (X.prob ω : ℂ) •
      Matrix.of fun s s' : PReg n q p p' × PReg n q p p' =>
        ∫ g, parRep p p' (circuit (X.sched ω).get g) s.1 s.2 *
          star (parRep p p' (circuit (X.sched ω).get g) s'.1 s'.2) ∂gateMeasure q (X.sched ω).length := by
    ext s s'
    rw [Matrix.sum_apply]
    rfl
  rw [hM, Matrix.sum_mulVec, dotProduct_sum, RandomSchedule.mean, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hR := continuous_parRep p p' (continuous_circuit (q := q) (X.sched ω).get)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul,
    star_dotProduct_integral_mulVec (gateMeasure q (X.sched ω).length)
      (fun (s : PReg n q p p' × PReg n q p p') g => parRep p p' (circuit (X.sched ω).get g) s.1 s.2)
      (fun s s' => integrable_gate_of_continuous
        ((hR.matrix_elem s.1 s.2).mul (hR.matrix_elem s'.1 s'.2).star)) v]

/-- The quadratic form of the Choi matrix of Haar at `v` is the Haar average of `|∑ₛ conj(vₛ) R(U)ₛ|²`. -/
theorem secChoi_haarAvgC_form (p p' : ℕ) (v : PReg n q p p' × PReg n q p p' → ℂ) :
    star v ⬝ᵥ (secChoi p p' (haarAvgC n q) *ᵥ v) =
      ((∫ U, ‖∑ s, star (v s) * parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2‖ ^ 2
        ∂haar (Reg n q) : ℝ) : ℂ) := by
  have hR : Continuous fun U : UG (Reg n q) => parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) :=
    continuous_parRep p p' continuous_subtype_val
  exact star_dotProduct_integral_mulVec (haar (Reg n q))
    (fun (s : PReg n q p p' × PReg n q p p') U => parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2)
    (fun s s' => integrable_haar_of_continuous
      ((hR.matrix_elem s.1 s.2).mul (hR.matrix_elem s'.1 s'.2).star)) v

/-! ## The bound -/

/-- **Averages of squares under strong relative error.** If a random circuit has strong relative error `ε` at order `k`,
the average of `|∑ₛ cₛ R(U)ₛ|²` is at most `1 + ε` times its Haar average, in every sector `p + p' ≤ k`. -/
theorem mean_sq_le_of_strongRelLe {X : RandomSchedule n} {k : ℕ} {ε : ℝ} (h : StrongRelLe (scheduleAvgC q X) k ε)
    {p p' : ℕ} (hp : p + p' ≤ k) (c : PReg n q p p' × PReg n q p p' → ℂ) :
    X.mean (fun S => ∫ g, ‖∑ s, c s * parRep p p' (circuit S.get g) s.1 s.2‖ ^ 2 ∂gateMeasure q S.length) ≤
      (1 + ε) * ∫ U, ‖∑ s, c s * parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2‖ ^ 2 ∂haar (Reg n q) := by
  have h2 := (h p p' hp).2.dotProduct_mulVec_nonneg fun s => star (c s)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, secChoi_scheduleAvgC_form,
    secChoi_haarAvgC_form, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real,
    sub_nonneg] at h2
  simpa only [star_star] using h2

/-! ## The sector `p = p' = 1` -/

/-- The index quadruples `(a, b, d, e)` of `conj(C a b) · C d e` as index pairs of `C ⊗ C̄`. -/
def sectorOneEquiv (n q : ℕ) : Reg n q × Reg n q × Reg n q × Reg n q ≃ PReg n q 1 1 × PReg n q 1 1 where
  toFun t := ((fun _ => t.2.2.1, fun _ => t.1), (fun _ => t.2.2.2, fun _ => t.2.1))
  invFun s := (s.1.2 0, s.2.2 0, s.1.1 0, s.2.1 0)
  left_inv _ := rfl
  right_inv s := Prod.ext
    (Prod.ext (funext fun _ => congrArg s.1.1 (Subsingleton.elim _ _))
      (funext fun _ => congrArg s.1.2 (Subsingleton.elim _ _)))
    (Prod.ext (funext fun _ => congrArg s.2.1 (Subsingleton.elim _ _))
      (funext fun _ => congrArg s.2.2 (Subsingleton.elim _ _)))

/-- A linear function of `C ⊗ C̄` as a sum over the entries of `C`. -/
theorem sum_mul_parRep_one_one (c : Reg n q → Reg n q → Reg n q → Reg n q → ℂ) (C : Matrix (Reg n q) (Reg n q) ℂ) :
    ∑ s : PReg n q 1 1 × PReg n q 1 1, c (s.1.2 0) (s.2.2 0) (s.1.1 0) (s.2.1 0) * parRep 1 1 C s.1 s.2 =
      ∑ a, ∑ b, ∑ d, ∑ e, c a b d e * (star (C a b) * C d e) := by
  rw [← Equiv.sum_comp (sectorOneEquiv n q), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  show c a b d e * ((∏ _i : Fin 1, C d e) * ∏ _j : Fin 1, star (C a b)) = _
  rw [Fin.prod_const, Fin.prod_const, pow_one, pow_one, mul_comm (C d e)]

/-- **The sector `p = p' = 1`.** Under strong relative error `ε` at order `k ≥ 2`, the average of
`|∑ c a b d e · conj(C a b) · C d e|²` over the circuit unitary `C` is at most `1 + ε` times its Haar average. -/
theorem mean_sq_le_of_strongRelLe_one_one {X : RandomSchedule n} {k : ℕ} {ε : ℝ}
    (h : StrongRelLe (scheduleAvgC q X) k ε) (hk : 2 ≤ k) (c : Reg n q → Reg n q → Reg n q → Reg n q → ℂ) :
    X.mean (fun S => ∫ g, ‖∑ a, ∑ b, ∑ d, ∑ e, c a b d e * (star (circuit S.get g a b) * circuit S.get g d e)‖ ^ 2
        ∂gateMeasure q S.length) ≤
      (1 + ε) * ∫ U, ‖∑ a, ∑ b, ∑ d, ∑ e, c a b d e * (star ((U : Matrix (Reg n q) (Reg n q) ℂ) a b) *
        (U : Matrix (Reg n q) (Reg n q) ℂ) d e)‖ ^ 2 ∂haar (Reg n q) := by
  have h2 := mean_sq_le_of_strongRelLe h (p := 1) (p' := 1) hk
    fun s => c (s.1.2 0) (s.2.2 0) (s.1.1 0) (s.2.1 0)
  simpa only [sum_mul_parRep_one_one c] using h2

/-! ## Random matchings as a random schedule -/

/-- `T` independent uniformly random maximum matchings of the complete graph, as a random schedule. -/
def matchSchedule (n T : ℕ) : RandomSchedule n where
  Ω := Fin T → Equiv.Perm (Fin n)
  prob _ := (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹
  prob_nonneg _ := inv_nonneg.2 (Nat.cast_nonneg _)
  sum_prob := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  sched σ := matchSched σ

/-- The ensemble `matchAvgC` of random matchings is the ensemble of the random schedule `matchSchedule`. -/
theorem scheduleAvgC_matching (n q T : ℕ) : matchAvgC n q T = scheduleAvgC q (matchSchedule n T) := by
  funext F
  show ∑ σ : Fin T → Equiv.Perm (Fin n), (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℂ)⁻¹ *
      ∫ g, F (circuit (matchSched σ).get g) ∂gateMeasure q (matchSched σ).length =
    ∑ σ : Fin T → Equiv.Perm (Fin n), (((Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ g, F (circuit (matchSched σ).get g) ∂gateMeasure q (matchSched σ).length
  rw [Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Every gate list of `matchSchedule n T` consists of `T` layers of disjoint gates. -/
theorem isLayered_matchSchedule (n T : ℕ) (ω : (matchSchedule n T).Ω) :
    IsLayered ((matchSchedule n T).sched ω).get T := by
  let σ : Fin T → Equiv.Perm (Fin n) := ω
  refine ⟨List.ofFn fun t => matchLayer (σ t), List.length_ofFn, fun M hM => ?_, List.ofFn_get _⟩
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hM
  exact (pairwise_matchLayer (σ t)).imp fun h =>
    ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)), fun e => h (Or.inr (Or.inr (Or.inl e))),
      fun e => h (Or.inr (Or.inr (Or.inr e)))⟩

end StrongKDesign

end

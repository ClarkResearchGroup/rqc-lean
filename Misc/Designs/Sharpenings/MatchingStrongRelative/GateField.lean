import Misc.Designs.Sharpenings.MatchingStrongRelative.Adjoint
import Misc.Designs.Sharpenings.MatchingStrongRelative.GaussianRows

/-!
# The averaged one-qubit corner as a function of a `3 × 6` matrix

For a finite set `κ` of copies let `cornerMean κ` be the average of `(adj3 g)^{⊗κ}` over a Haar random gate `g`, an
operator on `(ℂ³)^{⊗κ}`. It gives the action of an averaged gate on operators that are traceless in each copy of `κ` and
act on one of the two qubits only.

`gateField κ x M` is the average of `(wedge (M R(g) E))^{⊗κ} x`, where `R(g)` is the orthogonal matrix of `g`
(`exists_rotation`) and `E` the embedding of `ℝ³` into `ℝ⁶`. It is a polynomial in the `3 × 6` matrix `M`.

## Main results

* `gateField_mul_left`: `gateField κ x (L M)` is `(wedge L)^{⊗κ} (gateField κ x M)`.
* **`gateField_mul_right`**: `gateField κ x` does not change under rotations of the columns, from `exists_gate`.
* `gateField_topRows`: at the first three rows of a rotation it is `cornerMean κ x`.
* **`integral_gateField`**: the average over a Gaussian matrix.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

open Rqc (UGι haarι firstQubit)

variable (κ : Type*) [Fintype κ] [DecidableEq κ]

/-! ## The action of a matrix on every factor -/

/-- The action of a real `3 × 3` matrix on each factor of `(ℂ³)^{⊗κ}`. -/
def tensAct (A : Matrix (Fin 3) (Fin 3) ℝ) (x : (κ → Fin 3) → ℂ) (w : κ → Fin 3) : ℂ :=
  ∑ w', ((∏ c, A (w c) (w' c) : ℝ) : ℂ) * x w'

/-- The average of `(adj3 g)^{⊗κ}` over a Haar random gate. -/
def cornerMean (x : (κ → Fin 3) → ℂ) (w : κ → Fin 3) : ℂ := ∫ g, tensAct κ (adj3 g) x w ∂haarι Two

/-- `x` is invariant under gates on one qubit. -/
def QubitInvariant (x : (κ → Fin 3) → ℂ) : Prop := ∀ V : Rqc.UG 2, tensAct κ (adj3 (firstQubit V)) x = x

theorem prod_mul_apply (A B : Matrix (Fin 3) (Fin 3) ℝ) (w w' : κ → Fin 3) :
    ∏ c, (A * B) (w c) (w' c) = ∑ u : κ → Fin 3, (∏ c, A (w c) (u c)) * ∏ c, B (u c) (w' c) := by
  calc ∏ c, (A * B) (w c) (w' c) = ∏ c, ∑ e, A (w c) e * B e (w' c) :=
        Finset.prod_congr rfl fun c _ => Matrix.mul_apply
    _ = ∑ u : κ → Fin 3, ∏ c, A (w c) (u c) * B (u c) (w' c) :=
        Fintype.prod_sum fun c e => A (w c) e * B e (w' c)
    _ = ∑ u : κ → Fin 3, (∏ c, A (w c) (u c)) * ∏ c, B (u c) (w' c) :=
        Finset.sum_congr rfl fun u _ => Finset.prod_mul_distrib

theorem tensAct_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) (x : (κ → Fin 3) → ℂ) :
    tensAct κ (A * B) x = tensAct κ A (tensAct κ B x) := by
  funext w
  have h1 : ∀ w' : κ → Fin 3, ((∏ c, (A * B) (w c) (w' c) : ℝ) : ℂ) * x w' =
      ∑ u : κ → Fin 3, ((∏ c, A (w c) (u c) : ℝ) : ℂ) * (((∏ c, B (u c) (w' c) : ℝ) : ℂ) * x w') := by
    intro w'
    rw [prod_mul_apply κ A B w w', Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Complex.ofReal_mul, mul_assoc]
  calc tensAct κ (A * B) x w
      = ∑ w' : κ → Fin 3, ∑ u : κ → Fin 3,
          ((∏ c, A (w c) (u c) : ℝ) : ℂ) * (((∏ c, B (u c) (w' c) : ℝ) : ℂ) * x w') :=
        Finset.sum_congr rfl fun w' _ => h1 w'
    _ = ∑ u : κ → Fin 3, ∑ w' : κ → Fin 3,
          ((∏ c, A (w c) (u c) : ℝ) : ℂ) * (((∏ c, B (u c) (w' c) : ℝ) : ℂ) * x w') := Finset.sum_comm
    _ = tensAct κ A (tensAct κ B x) w := Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm

/-- The action commutes with averages. -/
theorem tensAct_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} (A : Matrix (Fin 3) (Fin 3) ℝ)
    {f : X → (κ → Fin 3) → ℂ} (hf : ∀ w, Integrable (fun p => f p w) μ) (w : κ → Fin 3) :
    tensAct κ A (fun w' => ∫ p, f p w' ∂μ) w = ∫ p, tensAct κ A (f p) w ∂μ := by
  have h : ∫ p, ∑ w' : κ → Fin 3, ((∏ c, A (w c) (w' c) : ℝ) : ℂ) * f p w' ∂μ =
      ∑ w' : κ → Fin 3, ∫ p, ((∏ c, A (w c) (w' c) : ℝ) : ℂ) * f p w' ∂μ :=
    integral_finsetSum _ fun w' _ => (hf w').const_mul _
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun w' _ => (integral_const_mul _ _).symm

theorem continuous_tensAct {X : Type*} [TopologicalSpace X] {A : X → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ a b, Continuous fun p => A p a b) (x : (κ → Fin 3) → ℂ) (w : κ → Fin 3) :
    Continuous fun p => tensAct κ (A p) x w :=
  continuous_finsetSum _ fun w' _ =>
    (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun c _ => hA (w c) (w' c))).mul continuous_const

theorem continuous_tensAct_adj3 (x : (κ → Fin 3) → ℂ) (w : κ → Fin 3) :
    Continuous fun g : UGι Two => tensAct κ (adj3 g) x w :=
  continuous_tensAct κ (fun a b => continuous_adj3 a b) x w

theorem integrable_tensAct_adj3 (x : (κ → Fin 3) → ℂ) (w : κ → Fin 3) :
    Integrable (fun g : UGι Two => tensAct κ (adj3 g) x w) (haarι Two) :=
  Rqc.integrable_of_continuous _ (continuous_tensAct_adj3 κ x w)

/-- The output is invariant under gates on one qubit. -/
theorem qubitInvariant_cornerMean (x : (κ → Fin 3) → ℂ) : QubitInvariant κ (cornerMean κ x) := by
  intro V
  funext w
  have h1 : tensAct κ (adj3 (firstQubit V)) (cornerMean κ x) w =
      ∫ g, tensAct κ (adj3 (firstQubit V)) (tensAct κ (adj3 g) x) w ∂haarι Two :=
    tensAct_integral κ (adj3 (firstQubit V)) (fun w' => integrable_tensAct_adj3 κ x w') w
  have h2 : ∀ g : UGι Two, tensAct κ (adj3 (firstQubit V)) (tensAct κ (adj3 g) x) w =
      tensAct κ (adj3 (firstQubit V * g)) x w := by
    intro g
    rw [adj3_firstQubit_mul, tensAct_mul]
  have h3 : ∫ g, tensAct κ (adj3 (firstQubit V)) (tensAct κ (adj3 g) x) w ∂haarι Two =
      ∫ g, tensAct κ (adj3 (firstQubit V * g)) x w ∂haarι Two := integral_congr_ae (Filter.Eventually.of_forall h2)
  rw [h1, h3]
  exact integral_mul_left_eq_self (fun g : UGι Two => tensAct κ (adj3 g) x w) (firstQubit V)

/-! ## The minors of the rotation of a gate -/

/-- The entry `(bivec c d)` of `g (bivec c' d') gᴴ`, a continuous function of `g`; it equals the antisymmetrized
product `R c c' R d d' - R d c' R c d'` for the rotation `R` of `g`. -/
def gateMinor (g : UGι Two) (c d c' d' : Fin 6) : ℝ :=
  ((bivec c d)ᴴ * (g : Matrix Two Two ℂ) * bivec c' d' * (g : Matrix Two Two ℂ)ᴴ).trace.re / 4

theorem continuous_gateMinor (c d c' d' : Fin 6) : Continuous fun g : UGι Two => gateMinor g c d c' d' :=
  (Rqc.continuous_re_trace_gate (bivec c d)ᴴ (bivec c' d')).div_const 4

theorem field_bivec_conjTranspose (a b : Fin 6) : (bivec a b)ᴴ = bivec b a := by
  rw [bivec, bivec, conjTranspose_mul, conjTranspose_conjTranspose]

theorem field_re_trace_bivec {c d : Fin 6} (hcd : c ≠ d) (e f : Fin 6) :
    ((bivec c d)ᴴ * bivec e f).trace.re =
      4 * ((if c = e ∧ d = f then (1 : ℝ) else 0) - (if c = f ∧ d = e then (1 : ℝ) else 0)) := by
  by_cases hef : e = f
  · subst hef
    have h1 : (bivec c d)ᴴ * bivec e e = bivec d c := by
      rw [bivec_self, Matrix.mul_one, field_bivec_conjTranspose]
    have h2 : (bivec c d).trace + (bivec d c).trace = 0 := by
      rw [← Matrix.trace_add, bivec_add_swap, ite_eq_right hcd, Matrix.trace_zero]
    have h3 : (bivec c d).trace.re = (bivec d c).trace.re := by
      rw [← field_bivec_conjTranspose d c, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    have h4 := congrArg Complex.re h2
    rw [Complex.add_re, h3, Complex.zero_re] at h4
    rw [h1, sub_self, mul_zero]
    linarith
  · rw [trace_bivec_mul c d e f hcd hef]
    split_ifs <;> norm_num

theorem sum_pair_ite (F : Fin 6 → Fin 6 → ℝ) (c d : Fin 6) :
    ∑ e, ∑ f, F e f * (if c = e ∧ d = f then (1 : ℝ) else 0) = F c d := by
  have h1 : ∀ e, ∑ f, F e f * (if c = e ∧ d = f then (1 : ℝ) else 0) = if c = e then F e d else 0 := by
    intro e
    by_cases he : c = e
    · have h2 : ∀ f, F e f * (if c = e ∧ d = f then (1 : ℝ) else 0) = if d = f then F e f else 0 := by
        intro f
        by_cases hf : d = f
        · rw [ite_eq_left hf, ite_eq_left (And.intro he hf), mul_one]
        · rw [ite_eq_right hf, ite_eq_right (not_and_of_not_right _ hf), mul_zero]
      rw [ite_eq_left he, Finset.sum_congr rfl fun f _ => h2 f, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ d)]
    · rw [ite_eq_right he]
      exact Finset.sum_eq_zero fun f _ => by rw [ite_eq_right (not_and_of_not_left _ he), mul_zero]
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_ite_eq]
  simp

theorem gateMinor_eq {g : UGι Two} {R : Matrix (Fin 6) (Fin 6) ℝ}
    (h : ∀ a b, (g : Matrix Two Two ℂ) * bivec a b * (g : Matrix Two Two ℂ)ᴴ =
      ∑ c, ∑ d, ((R c a * R d b : ℝ) : ℂ) • bivec c d) {c d c' d' : Fin 6} (hcd : c ≠ d) (_hcd' : c' ≠ d') :
    gateMinor g c d c' d' = R c c' * R d d' - R d c' * R c d' := by
  have h1 : (bivec c d)ᴴ * (g : Matrix Two Two ℂ) * bivec c' d' * (g : Matrix Two Two ℂ)ᴴ =
      (bivec c d)ᴴ * ∑ e, ∑ f, ((R e c' * R f d' : ℝ) : ℂ) • bivec e f := by
    rw [← h c' d']
    simp only [Matrix.mul_assoc]
  have h2 : ((bivec c d)ᴴ * (g : Matrix Two Two ℂ) * bivec c' d' * (g : Matrix Two Two ℂ)ᴴ).trace.re =
      ∑ e, ∑ f, (R e c' * R f d') *
        (4 * ((if c = e ∧ d = f then (1 : ℝ) else 0) - (if c = f ∧ d = e then (1 : ℝ) else 0))) := by
    rw [h1]
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, smul_eq_mul,
      Complex.re_ofReal_mul, field_re_trace_bivec hcd]
  have hA : ∑ e, ∑ f, (R e c' * R f d') * (if c = e ∧ d = f then (1 : ℝ) else 0) = R c c' * R d d' :=
    sum_pair_ite (fun e f => R e c' * R f d') c d
  have hB : ∑ e, ∑ f, (R e c' * R f d') * (if c = f ∧ d = e then (1 : ℝ) else 0) = R d c' * R c d' :=
    Finset.sum_comm.trans (sum_pair_ite (fun f e => R e c' * R f d') c d)
  have h3 : ∑ e, ∑ f, (R e c' * R f d') *
        (4 * ((if c = e ∧ d = f then (1 : ℝ) else 0) - (if c = f ∧ d = e then (1 : ℝ) else 0))) =
      4 * (∑ e, ∑ f, (R e c' * R f d') * (if c = e ∧ d = f then (1 : ℝ) else 0)) -
        4 * ∑ e, ∑ f, (R e c' * R f d') * (if c = f ∧ d = e then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [gateMinor, h2, h3, hA, hB]
  ring

/-- The matrix `wedge (M R(g) E)`, written with the minors of `R(g)` so that it is continuous in `g`. -/
def fieldMat (g : UGι Two) (M : Matrix (Fin 3) (Fin 6) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => ∑ c, ∑ d, M (a + 1) c * M (a + 2) d *
    if c = d then 0 else gateMinor g c d (low (b + 1)) (low (b + 2))

theorem low_add_ne (b : Fin 3) : low (b + 1) ≠ low (b + 2) := by
  have key : ∀ b : Fin 3, b + 1 ≠ b + 2 := by decide
  intro h
  exact key b (Fin.castLE_injective (by norm_num : 3 ≤ 6) h)

theorem fieldMat_eq {g : UGι Two} {R : Matrix (Fin 6) (Fin 6) ℝ}
    (h : ∀ a b, (g : Matrix Two Two ℂ) * bivec a b * (g : Matrix Two Two ℂ)ᴴ =
      ∑ c, ∑ d, ((R c a * R d b : ℝ) : ℂ) • bivec c d) (M : Matrix (Fin 3) (Fin 6) ℝ) :
    fieldMat g M = wedge ((M * R).submatrix id low) := by
  ext a b
  change ∑ c, ∑ d, M (a + 1) c * M (a + 2) d * (if c = d then 0 else gateMinor g c d (low (b + 1)) (low (b + 2))) =
    (M * R) (a + 1) (low (b + 1)) * (M * R) (a + 2) (low (b + 2)) -
      (M * R) (a + 1) (low (b + 2)) * (M * R) (a + 2) (low (b + 1))
  have e : ∀ j j', (M * R) (a + 1) j * (M * R) (a + 2) j' =
      ∑ c, ∑ d, (M (a + 1) c * R c j) * (M (a + 2) d * R d j') := by
    intro j j'
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
  rw [e, e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hcd : c = d
  · subst hcd
    rw [ite_eq_left rfl]
    ring
  · rw [ite_eq_right hcd, gateMinor_eq h hcd (low_add_ne b)]
    ring

/-- `fieldMat` is continuous in both arguments. -/
theorem continuous_fieldMat (a b : Fin 3) :
    Continuous fun p : (Fin 3 → Fin 6 → ℝ) × UGι Two => fieldMat p.2 (Matrix.of p.1) a b := by
  change Continuous fun p : (Fin 3 → Fin 6 → ℝ) × UGι Two => ∑ c, ∑ d, p.1 (a + 1) c * p.1 (a + 2) d *
    (if c = d then 0 else gateMinor p.2 c d (low (b + 1)) (low (b + 2)))
  have hM : ∀ i j, Continuous fun p : (Fin 3 → Fin 6 → ℝ) × UGι Two => p.1 i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  refine continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ => ((hM _ _).mul (hM _ _)).mul ?_
  by_cases hcd : c = d
  · simp only [hcd, ite_true]
    exact continuous_const
  · simp only [hcd, ite_false]
    exact (continuous_gateMinor c d (low (b + 1)) (low (b + 2))).comp continuous_snd

theorem continuous_fieldMat_right (M : Matrix (Fin 3) (Fin 6) ℝ) (a b : Fin 3) :
    Continuous fun g : UGι Two => fieldMat g M a b :=
  (continuous_fieldMat a b).comp (f := fun g : UGι Two => ((M : Fin 3 → Fin 6 → ℝ), g))
    (continuous_const.prodMk continuous_id)

/-! ## The averaged field -/

/-- The average of `(wedge (M R(g) E))^{⊗κ} x` over the gate `g`. -/
def gateField (x : (κ → Fin 3) → ℂ) (M : Matrix (Fin 3) (Fin 6) ℝ) (w : κ → Fin 3) : ℂ :=
  ∫ g, tensAct κ (fieldMat g M) x w ∂haarι Two

theorem integrable_tensAct_fieldMat (x : (κ → Fin 3) → ℂ) (M : Matrix (Fin 3) (Fin 6) ℝ) (w : κ → Fin 3) :
    Integrable (fun g : UGι Two => tensAct κ (fieldMat g M) x w) (haarι Two) :=
  Rqc.integrable_of_continuous _ (continuous_tensAct κ (fun a b => continuous_fieldMat_right M a b) x w)

theorem fieldMat_mul_left (g : UGι Two) (L : Matrix (Fin 3) (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 6) ℝ) :
    fieldMat g (L * M) = wedge L * fieldMat g M := by
  obtain ⟨R, -, h⟩ := exists_rotation g
  have h1 : (L * M * R).submatrix id low = L * (M * R).submatrix id low := by
    rw [Matrix.mul_assoc]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [fieldMat_eq h, fieldMat_eq h, h1, wedge_mul]

theorem gateField_mul_left (x : (κ → Fin 3) → ℂ) (L : Matrix (Fin 3) (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 6) ℝ) :
    gateField κ x (L * M) = tensAct κ (wedge L) (gateField κ x M) := by
  funext w
  have h1 : tensAct κ (wedge L) (gateField κ x M) w =
      ∫ g, tensAct κ (wedge L) (tensAct κ (fieldMat g M) x) w ∂haarι Two :=
    tensAct_integral κ (wedge L) (fun w' => integrable_tensAct_fieldMat κ x M w') w
  rw [h1, gateField]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change tensAct κ (fieldMat g (L * M)) x w = tensAct κ (wedge L) (tensAct κ (fieldMat g M) x) w
  rw [fieldMat_mul_left, tensAct_mul]

theorem sum_swap_pairs {β : Type*} [AddCommMonoid β] (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → β) :
    ∑ c, ∑ d, ∑ e, ∑ f, T c d e f = ∑ e, ∑ f, ∑ c, ∑ d, T c d e f := by
  have h1 : ∀ c, ∑ d, ∑ e, ∑ f, T c d e f = ∑ e, ∑ f, ∑ d, T c d e f := fun c =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ => Finset.sum_comm)
  exact (Finset.sum_congr rfl fun c _ => h1 c).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ => Finset.sum_comm))

/-- The rotation of a product of gates is the product of the rotations. -/
theorem rotation_mul {g₀ g : UGι Two} {R S : Matrix (Fin 6) (Fin 6) ℝ}
    (h₀ : ∀ a b, (g₀ : Matrix Two Two ℂ) * bivec a b * (g₀ : Matrix Two Two ℂ)ᴴ =
      ∑ c, ∑ d, ((R c a * R d b : ℝ) : ℂ) • bivec c d)
    (h : ∀ a b, (g : Matrix Two Two ℂ) * bivec a b * (g : Matrix Two Two ℂ)ᴴ =
      ∑ c, ∑ d, ((S c a * S d b : ℝ) : ℂ) • bivec c d) (a b : Fin 6) :
    ((g₀ * g : UGι Two) : Matrix Two Two ℂ) * bivec a b * ((g₀ * g : UGι Two) : Matrix Two Two ℂ)ᴴ =
      ∑ c, ∑ d, (((R * S) c a * (R * S) d b : ℝ) : ℂ) • bivec c d := by
  have h1 : ((g₀ * g : UGι Two) : Matrix Two Two ℂ) * bivec a b * ((g₀ * g : UGι Two) : Matrix Two Two ℂ)ᴴ =
      (g₀ : Matrix Two Two ℂ) * ((g : Matrix Two Two ℂ) * bivec a b * (g : Matrix Two Two ℂ)ᴴ) *
        (g₀ : Matrix Two Two ℂ)ᴴ := by
    rw [UnitaryGroup.mul_val, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h2 : (g₀ : Matrix Two Two ℂ) * (∑ c, ∑ d, ((S c a * S d b : ℝ) : ℂ) • bivec c d) * (g₀ : Matrix Two Two ℂ)ᴴ =
      ∑ c, ∑ d, ∑ e, ∑ f, (((S c a * S d b : ℝ) : ℂ) * ((R e c * R f d : ℝ) : ℂ)) • bivec e f := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h₀, Finset.smul_sum, smul_smul]
  rw [h1, h a b, h2,
    sum_swap_pairs fun c d e f => (((S c a * S d b : ℝ) : ℂ) * ((R e c * R f d : ℝ) : ℂ)) • bivec e f]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  have h3 : (R * S) e a * (R * S) f b = ∑ c, ∑ d, (S c a * S d b) * (R e c * R f d) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have h4 : (((R * S) e a * (R * S) f b : ℝ) : ℂ) =
      ∑ c, ∑ d, ((S c a * S d b : ℝ) : ℂ) * ((R e c * R f d : ℝ) : ℂ) := by
    rw [h3, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun d _ => Complex.ofReal_mul _ _
  rw [h4, Finset.sum_smul]
  exact Finset.sum_congr rfl fun c _ => (Finset.sum_smul).symm

/-- **Rotations of the columns do not change the average.** -/
theorem gateField_mul_right (x : (κ → Fin 3) → ℂ) (M : Matrix (Fin 3) (Fin 6) ℝ) {R : Matrix (Fin 6) (Fin 6) ℝ}
    (hR : R * Rᵀ = 1) (hdet : R.det = 1) : gateField κ x (M * R) = gateField κ x M := by
  obtain ⟨g₀, h₀⟩ := exists_gate hR hdet
  have h1 : ∀ g, fieldMat g (M * R) = fieldMat (g₀ * g) M := by
    intro g
    obtain ⟨S, -, hS⟩ := exists_rotation g
    rw [fieldMat_eq hS, fieldMat_eq (rotation_mul h₀ hS), Matrix.mul_assoc]
  funext w
  have h2 : gateField κ x (M * R) w = ∫ g, tensAct κ (fieldMat (g₀ * g) M) x w ∂haarι Two := by
    rw [gateField]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change tensAct κ (fieldMat g (M * R)) x w = tensAct κ (fieldMat (g₀ * g) M) x w
    rw [h1 g]
  rw [h2]
  exact integral_mul_left_eq_self (fun g : UGι Two => tensAct κ (fieldMat g M) x w) g₀

theorem topRows_one_mul (R : Matrix (Fin 6) (Fin 6) ℝ) :
    topRows (by norm_num : 3 ≤ 6) (1 : Matrix (Fin 6) (Fin 6) ℝ) * R = topRows (by norm_num : 3 ≤ 6) R := by
  ext i j
  change ((1 : Matrix (Fin 6) (Fin 6) ℝ) * R) (Fin.castLE (by norm_num : 3 ≤ 6) i) j = R (Fin.castLE (by norm_num : 3 ≤ 6) i) j
  rw [Matrix.one_mul]

theorem gateField_topRows (x : (κ → Fin 3) → ℂ) {R : Matrix (Fin 6) (Fin 6) ℝ} (hR : R * Rᵀ = 1) (hdet : R.det = 1) :
    gateField κ x (topRows (by norm_num) R) = cornerMean κ x := by
  have h1 : gateField κ x (topRows (by norm_num : 3 ≤ 6) R) =
      gateField κ x (topRows (by norm_num : 3 ≤ 6) (1 : Matrix (Fin 6) (Fin 6) ℝ)) := by
    rw [← topRows_one_mul R, gateField_mul_right κ x _ hR hdet]
  refine h1.trans ?_
  funext w
  rw [gateField, cornerMean]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change tensAct κ (fieldMat g (topRows (by norm_num : 3 ≤ 6) (1 : Matrix (Fin 6) (Fin 6) ℝ))) x w =
    tensAct κ (adj3 g) x w
  obtain ⟨S, -, hS⟩ := exists_rotation g
  rw [fieldMat_eq hS, topRows_one_mul, adj3_eq_wedge hS]
  rfl

/-! ## The average over a Gaussian matrix -/

theorem abs_entry_le_one {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R * Rᵀ = 1) (i j : Fin N) : |R i j| ≤ 1 := by
  have h1 : R i j * R i j ≤ ∑ k, R i k * R i k :=
    Finset.single_le_sum (f := fun k => R i k * R i k) (fun k _ => mul_self_nonneg (R i k)) (Finset.mem_univ j)
  have h2 : ∑ k, R i k * R i k = 1 := row_dot_self hR i
  rw [h2] at h1
  exact abs_le.2 ⟨by nlinarith only [h1], by nlinarith only [h1]⟩

/-- The size of a matrix. -/
def matSize (M : Fin 3 → Fin 6 → ℝ) : ℝ := 1 + ∑ a, ∑ b, |M a b|

theorem matSize_nonneg (M : Fin 3 → Fin 6 → ℝ) : 0 ≤ matSize M :=
  add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem abs_mul_rotation_le {R : Matrix (Fin 6) (Fin 6) ℝ} (hR : R * Rᵀ = 1) (M : Fin 3 → Fin 6 → ℝ) (i : Fin 3)
    (j : Fin 6) : |((Matrix.of M : Matrix (Fin 3) (Fin 6) ℝ) * R) i j| ≤ matSize M := by
  have h1 : ((Matrix.of M : Matrix (Fin 3) (Fin 6) ℝ) * R) i j = ∑ k, M i k * R k j := Matrix.mul_apply
  have h2 : ∑ k, |M i k| ≤ ∑ a, ∑ k, |M a k| :=
    Finset.single_le_sum (f := fun a => ∑ k, |M a k|) (fun a _ => Finset.sum_nonneg fun k _ => abs_nonneg _)
      (Finset.mem_univ i)
  calc |((Matrix.of M : Matrix (Fin 3) (Fin 6) ℝ) * R) i j| = |∑ k, M i k * R k j| := by rw [h1]
    _ ≤ ∑ k, |M i k * R k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |M i k| := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_entry_le_one hR k j)
    _ ≤ matSize M := by
        unfold matSize
        linarith only [h2]

theorem abs_fieldMat_le (g : UGι Two) (M : Fin 3 → Fin 6 → ℝ) (a b : Fin 3) :
    |fieldMat g (Matrix.of M) a b| ≤ 2 * matSize M ^ 2 := by
  obtain ⟨R, hR, h⟩ := exists_rotation g
  have h0 := matSize_nonneg M
  have hm : ∀ i i' j j', |((Matrix.of M : Matrix (Fin 3) (Fin 6) ℝ) * R) i j *
      ((Matrix.of M : Matrix (Fin 3) (Fin 6) ℝ) * R) i' j'| ≤ matSize M ^ 2 := by
    intro i i' j j'
    rw [abs_mul, pow_two]
    exact mul_le_mul (abs_mul_rotation_le hR M i j) (abs_mul_rotation_le hR M i' j') (abs_nonneg _) h0
  rw [fieldMat_eq h]
  change |((Matrix.of M : Matrix (Fin 3) (Fin 6) ℝ) * R) (a + 1) (low (b + 1)) *
      ((Matrix.of M : Matrix (Fin 3) (Fin 6) ℝ) * R) (a + 2) (low (b + 2)) -
    ((Matrix.of M : Matrix (Fin 3) (Fin 6) ℝ) * R) (a + 1) (low (b + 2)) *
      ((Matrix.of M : Matrix (Fin 3) (Fin 6) ℝ) * R) (a + 2) (low (b + 1))| ≤ _
  have h1 := abs_le.1 (hm (a + 1) (a + 2) (low (b + 1)) (low (b + 2)))
  have h2 := abs_le.1 (hm (a + 1) (a + 2) (low (b + 2)) (low (b + 1)))
  exact abs_le.2 ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩

theorem norm_tensAct_fieldMat_le (x : (κ → Fin 3) → ℂ) (w : κ → Fin 3) (g : UGι Two) (M : Fin 3 → Fin 6 → ℝ) :
    ‖tensAct κ (fieldMat g (Matrix.of M)) x w‖ ≤
      ((∑ w', ‖x w'‖) * 2 ^ Fintype.card κ) * matSize M ^ (2 * Fintype.card κ) := by
  have h1 : ∀ w' : κ → Fin 3, ‖((∏ c, fieldMat g (Matrix.of M) (w c) (w' c) : ℝ) : ℂ) * x w'‖ ≤
      (2 * matSize M ^ 2) ^ Fintype.card κ * ‖x w'‖ := by
    intro w'
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ∏ c, |fieldMat g (Matrix.of M) (w c) (w' c)| ≤ ∏ _c : κ, (2 * matSize M ^ 2) :=
          Finset.prod_le_prod₀ (fun c _ => abs_nonneg _) fun c _ => abs_fieldMat_le g M (w c) (w' c)
      _ = (2 * matSize M ^ 2) ^ Fintype.card κ := by rw [Finset.prod_const, Finset.card_univ]
  calc ‖tensAct κ (fieldMat g (Matrix.of M)) x w‖
      ≤ ∑ w', ‖((∏ c, fieldMat g (Matrix.of M) (w c) (w' c) : ℝ) : ℂ) * x w'‖ := norm_sum_le _ _
    _ ≤ ∑ w', (2 * matSize M ^ 2) ^ Fintype.card κ * ‖x w'‖ := Finset.sum_le_sum fun w' _ => h1 w'
    _ = ((∑ w', ‖x w'‖) * 2 ^ Fintype.card κ) * matSize M ^ (2 * Fintype.card κ) := by
        rw [← Finset.mul_sum, mul_pow, ← pow_mul]
        ring

theorem continuous_wedge_of {X : Type*} [TopologicalSpace X] {A : X → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ a b, Continuous fun p => A p a b) (a b : Fin 3) : Continuous fun p => wedge (A p) a b :=
  ((hA _ _).mul (hA _ _)).sub ((hA _ _).mul (hA _ _))

/-- For a fixed gate the average over the Gaussian matrix does not depend on the gate. -/
theorem integral_tensAct_fieldMat (x : (κ → Fin 3) → ℂ) (w : κ → Fin 3) (g : UGι Two) :
    ∫ M, tensAct κ (fieldMat g (Matrix.of M)) x w ∂gaussMat 6 =
      ∫ M, tensAct κ (wedge (Matrix.of M)) x w ∂gaussMat 3 := by
  obtain ⟨R, hR, h⟩ := exists_rotation g
  -- the function of a `3 × 6` matrix that uses the first three columns
  have hcont3 : Continuous fun K : Fin 3 → Fin 3 → ℝ => tensAct κ (wedge (Matrix.of K)) x w :=
    continuous_tensAct κ (fun a b => continuous_wedge_of (A := fun K : Fin 3 → Fin 3 → ℝ => Matrix.of K)
      (fun i j => (continuous_apply j).comp (continuous_apply i)) a b) x w
  have hcont6 : Continuous fun N : Fin 3 → Fin 6 → ℝ =>
      tensAct κ (wedge (Matrix.of fun a (b : Fin 3) => N a (Fin.castLE (by norm_num : 3 ≤ 6) b))) x w :=
    continuous_tensAct κ (fun a b => continuous_wedge_of
      (A := fun N : Fin 3 → Fin 6 → ℝ => Matrix.of fun a (b : Fin 3) => N a (Fin.castLE (by norm_num : 3 ≤ 6) b))
      (fun i j => (continuous_apply (Fin.castLE (by norm_num : 3 ≤ 6) j)).comp (continuous_apply i)) a b) x w
  have hmeas6 : Measurable fun M : Fin 3 → Fin 6 → ℝ => fun a b => ((Matrix.of M : Matrix (Fin 3) (Fin 6) ℝ) * R) a b :=
    measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b =>
      ((continuous_matrixOf.matrix_mul continuous_const).matrix_elem a b).measurable
  have hmeas3 : Measurable fun M : Fin 3 → Fin 6 → ℝ => fun a (b : Fin 3) => M a (Fin.castLE (by norm_num : 3 ≤ 6) b) :=
    measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b =>
      (measurable_pi_apply (Fin.castLE (by norm_num : 3 ≤ 6) b)).comp (measurable_pi_apply a)
  have h1 : ∫ M, tensAct κ (fieldMat g (Matrix.of M)) x w ∂gaussMat 6 =
      ∫ M : Fin 3 → Fin 6 → ℝ, tensAct κ (wedge (Matrix.of fun a (b : Fin 3) =>
        ((Matrix.of M : Matrix (Fin 3) (Fin 6) ℝ) * R) a (Fin.castLE (by norm_num : 3 ≤ 6) b))) x w ∂gaussMat 6 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun M => ?_)
    change tensAct κ (fieldMat g (Matrix.of M)) x w = _
    rw [fieldMat_eq h]
    rfl
  have h2 := integral_map (μ := gaussMat 6) hmeas6.aemeasurable hcont6.aestronglyMeasurable
  have h3 := integral_map (μ := gaussMat 6) hmeas3.aemeasurable hcont3.aestronglyMeasurable
  rw [gaussMat_map_mul hR] at h2
  rw [gaussMat_map_firstCols] at h3
  exact h1.trans (h2.symm.trans h3.symm)

/-- The average over a Gaussian matrix, from its invariance under the rotations `R(g)`. -/
theorem integral_gateField (x : (κ → Fin 3) → ℂ) (w : κ → Fin 3) :
    ∫ M, gateField κ x (Matrix.of M) w ∂gaussMat 6 =
      ∫ M, tensAct κ (wedge (Matrix.of M)) x w ∂gaussMat 3 := by
  have hcont : Continuous (Function.uncurry fun (M : Fin 3 → Fin 6 → ℝ) (g : UGι Two) =>
      tensAct κ (fieldMat g (Matrix.of M)) x w) :=
    continuous_tensAct κ (A := fun p : (Fin 3 → Fin 6 → ℝ) × UGι Two => fieldMat p.2 (Matrix.of p.1))
      (fun a b => continuous_fieldMat a b) x w
  have hdom : Integrable (fun p : (Fin 3 → Fin 6 → ℝ) × UGι Two =>
      ((∑ w', ‖x w'‖) * 2 ^ Fintype.card κ) * matSize p.1 ^ (2 * Fintype.card κ)) ((gaussMat 6).prod (haarι Two)) :=
    ((integrable_size_pow (N := 6) (2 * Fintype.card κ)).const_mul
      ((∑ w', ‖x w'‖) * 2 ^ Fintype.card κ)).comp_fst (haarι Two)
  have hint : Integrable (Function.uncurry fun (M : Fin 3 → Fin 6 → ℝ) (g : UGι Two) =>
      tensAct κ (fieldMat g (Matrix.of M)) x w) ((gaussMat 6).prod (haarι Two)) :=
    hdom.mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => norm_tensAct_fieldMat_le κ x w p.2 p.1)
  have hswap := integral_integral_swap hint
  have h1 : ∫ g, ∫ M, tensAct κ (fieldMat g (Matrix.of M)) x w ∂gaussMat 6 ∂haarι Two =
      ∫ _g : UGι Two, ∫ M, tensAct κ (wedge (Matrix.of M)) x w ∂gaussMat 3 ∂haarι Two :=
    integral_congr_ae (Filter.Eventually.of_forall fun g => integral_tensAct_fieldMat κ x w g)
  refine (hswap.trans h1).trans ?_
  rw [integral_const, probReal_univ, one_smul]

end StrongKDesign.MatchingStrongRelative

end

import Designs.Strong.Relative.BurnIn
import Misc.Designs.Sharpenings.MatchingStrongRelative.Contractions
import RqcLean.Haar.DegreeFiltration
import RqcLean.Haar.Poincare.Coupling
import RqcLean.Haar.Weingarten.Formula
import RqcLean.Haar.Weingarten.FormulaIndex

/-!
# The fourth moment of a polynomial of bounded degree in the entries of a Haar unitary

For a linear form `ℓ` in the products of `p` entries and `p'` conjugated entries of `U ∈ U(D)`, `p + p' ≤ k`,
`E |ℓ|⁴ ≤ C (E |ℓ|²)²` with a constant `C` that depends only on `k`, for `D ≥ D₀(k)`.

## Main results

* `exists_exact_part`: a form is the sum of a form of lower degree and one with traceless coefficients (`RowTraceless`,
  `ColTraceless`) whose size is controlled by the given form.
* `norm_integral_prod_tensorForm_le`: the mean of a product of forms with traceless coefficients, by the Weingarten formula.
* `exists_integral_norm_pow_four_le_of_traceless`: the fourth moment for traceless coefficients.
* **`exists_fourthMoment_le`**: the result above.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

open StrongDesign hiding Experiment

/-! ## Forms with traceless coefficients -/

section Forms

variable {n q p p' : ℕ}

/-- Every contraction of a row index of `U` with a row index of `Ū` vanishes. -/
def RowTraceless (z : PReg n q p p' × PReg n q p p' → ℂ) : Prop :=
  ∀ (r : Fin p) (s : Fin p') (I : Fin p → Reg n q) (I' : Fin p' → Reg n q) (y : PReg n q p p'),
    ∑ c, z ((Function.update I r c, Function.update I' s c), y) = 0

/-- Every contraction of a column index of `U` with a column index of `Ū` vanishes. -/
def ColTraceless (z : PReg n q p p' × PReg n q p p' → ℂ) : Prop :=
  ∀ (r : Fin p) (s : Fin p') (x : PReg n q p p') (I : Fin p → Reg n q) (I' : Fin p' → Reg n q),
    ∑ c, z (x, (Function.update I r c, Function.update I' s c)) = 0

/-- The squared norm of the coefficients, divided by the dimension `q ^ (n (p + p'))` of the sector. -/
def coefSize (z : PReg n q p p' × PReg n q p p' → ℂ) : ℝ := (∑ s, ‖z s‖ ^ 2) / (q : ℝ) ^ (n * (p + p'))

/-- Every form agrees on unitaries with one whose coefficients lie in the span of the matrices `R(U)`, and `coefSize` of
these coefficients is at most the mean square of the form (`exists_add_mem_mem_orthogonal` for `sectorSpan`, as in
`exists_span_form`, and `hsN_le_card_mul_formAvg`). -/
theorem exists_span_coef (hq : 1 ≤ q) (z : PReg n q p p' × PReg n q p p' → ℂ) :
    ∃ A : PReg n q p p' × PReg n q p p' → ℂ,
    (∀ U : UG (Reg n q), secForm z (U : Matrix (Reg n q) (Reg n q) ℂ) =
      secForm A (U : Matrix (Reg n q) (Reg n q) ℂ)) ∧ coefSize A ≤ formAvg (haar (Reg n q)) z := by
  obtain ⟨a, ha, b, hb, hz⟩ := (sectorSpan n q p p').exists_add_mem_mem_orthogonal (WithLp.toLp 2 z)
  have hz' : ∀ s, z s = a s + b s := fun s => congrArg (fun v : EuclideanSpace ℂ _ => v s) hz
  have h1 : ∀ U : UG (Reg n q), secForm z (U : Matrix (Reg n q) (Reg n q) ℂ) =
      secForm (fun s => a s) (U : Matrix (Reg n q) (Reg n q) ℂ) := fun U => by
    have e : secForm z (U : Matrix (Reg n q) (Reg n q) ℂ) = secForm (fun s => a s) (U : Matrix (Reg n q) (Reg n q) ℂ) +
        secForm (fun s => b s) (U : Matrix (Reg n q) (Reg n q) ℂ) := by
      simp only [secForm, hz', star_add, add_mul, Finset.sum_add_distrib]
    rw [e, secForm_of_mem_orthogonal hb, add_zero]
  refine ⟨fun s => a s, h1, ?_⟩
  have h2 := hsN_le_card_mul_formAvg (commHaar_of_mem_sectorSpan ha)
  have h3 : formAvg (haar (Reg n q)) (fun s => (Matrix.of fun x y => a (x, y)) s.1 s.2) = formAvg (haar (Reg n q)) z :=
    integral_congr_ae (.of_forall fun U => congrArg Complex.normSq (h1 U).symm)
  have h4 : hsN (Matrix.of fun x y => a (x, y)) = ∑ s, ‖a s‖ ^ 2 := Rqc.hsN_eq_sum_prod _
  have h5 : (Fintype.card (PReg n q p p') : ℝ) = (q : ℝ) ^ (n * (p + p')) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [h3, h4, h5] at h2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [coefSize, div_le_iff₀ (pow_pos hq0 _)]
  exact h2.trans_eq (mul_comm _ _)

/-! ### Forms of lower degree -/

/-- The entries of `U^{⊗(t+1)}` after changing the row index of the factor `r`. -/
theorem tpowι_update_row {ι : Type*} {t : ℕ} (V : Matrix ι ι ℂ) (r : Fin (t + 1)) (I K : Fin (t + 1) → ι)
    (c : ι) : Rqc.tpowι (t + 1) V (Function.update K r c) I = V c (I r) * Rqc.tpowι t V (r.removeNth K) (r.removeNth I) := by
  rw [Rqc.tpowι_apply, Fin.prod_univ_succAbove _ r, Function.update_self]
  simp [Rqc.tpowι_apply, Fin.removeNth]

theorem parRep_eq_mul (U : Matrix (Reg n q) (Reg n q) ℂ) (x y : PReg n q p p') :
    parRep p p' U x y = Rqc.tpowι p U x.1 y.1 * star (Rqc.tpowι p' U x.2 y.2) := by
  simp only [parRep, Matrix.of_apply, Rqc.tpowι_apply, star_prod]

/-- Contracting a row index of `U` with a row index of `Ū` lowers the degree. -/
theorem sum_parRep_update_row (U : UG (Reg n q)) (r : Fin (p + 1)) (s : Fin (p' + 1)) (I : Fin (p + 1) → Reg n q)
    (I' : Fin (p' + 1) → Reg n q) (y : PReg n q (p + 1) (p' + 1)) :
    ∑ c, parRep (p + 1) (p' + 1) (U : Matrix (Reg n q) (Reg n q) ℂ) (Function.update I r c, Function.update I' s c) y =
      (1 : Matrix (Reg n q) (Reg n q) ℂ) (y.2 s) (y.1 r) * parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ)
        (r.removeNth I, s.removeNth I') (r.removeNth y.1, s.removeNth y.2) := by
  have h := congrFun (congrFun (Rqc.conjTranspose_mul_self_of_mem_unitaryGroup U.2) (y.2 s)) (y.1 r)
  rw [Matrix.mul_apply] at h
  simp only [parRep_eq_mul, tpowι_update_row, star_mul']
  rw [← h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.conjTranspose_apply]
  ring

/-- Contracting a column index of `U` with a column index of `Ū` lowers the degree. -/
theorem sum_parRep_update_col (U : UG (Reg n q)) (r : Fin (p + 1)) (s : Fin (p' + 1)) (x : PReg n q (p + 1) (p' + 1))
    (I : Fin (p + 1) → Reg n q) (I' : Fin (p' + 1) → Reg n q) :
    ∑ c, parRep (p + 1) (p' + 1) (U : Matrix (Reg n q) (Reg n q) ℂ) x (Function.update I r c, Function.update I' s c) =
      (1 : Matrix (Reg n q) (Reg n q) ℂ) (x.1 r) (x.2 s) * parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ)
        (r.removeNth x.1, s.removeNth x.2) (r.removeNth I, s.removeNth I') := by
  have h := congrFun (congrFun (Rqc.mul_conjTranspose_self_of_mem_unitaryGroup U.2) (x.1 r)) (x.2 s)
  rw [Matrix.mul_apply] at h
  simp only [parRep_eq_mul, Rqc.tpowι_update, star_mul']
  rw [← h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.conjTranspose_apply]
  ring

/-- The sum of the basis vectors at the points `f c`. -/
def indic {S C : Type*} [DecidableEq S] [Fintype C] (f : C → S) (x : S) : ℂ := ∑ c, if x = f c then 1 else 0

theorem sum_indic_mul {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] (f : C → S) (g : S → ℂ) :
    ∑ x, star (indic f x) * g x = ∑ c, g (f c) := by
  have h : ∀ x, star (indic f x) * g x = ∑ c, if x = f c then g x else 0 := fun x => by
    rw [indic, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hx : x = f c
    · rw [ite_eq_left hx, ite_eq_left hx, star_one, one_mul]
    · rw [ite_eq_right hx, ite_eq_right hx, star_zero, zero_mul]
  refine (Finset.sum_congr rfl fun x _ => h x).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => ?_))
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- A vector orthogonal to `indic f` has sum zero over the points `f c`. -/
theorem sum_eq_zero_of_inner_indic {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] (f : C → S)
    (a : EuclideanSpace ℂ S) (h : inner ℂ (WithLp.toLp 2 (indic f) : EuclideanSpace ℂ S) a = 0) : ∑ c, a (f c) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  refine (sum_indic_mul f fun x => a x).symm.trans (Eq.trans ?_ h)
  change _ = ∑ x, a x * star (indic f x)
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- The points of one contraction of two row indices, or of two column indices. -/
def IsContr (f : Reg n q → PReg n q (p + 1) (p' + 1) × PReg n q (p + 1) (p' + 1)) : Prop :=
  (∃ (r : Fin (p + 1)) (s : Fin (p' + 1)) (I : Fin (p + 1) → Reg n q) (I' : Fin (p' + 1) → Reg n q)
    (y : PReg n q (p + 1) (p' + 1)), f = fun c => ((Function.update I r c, Function.update I' s c), y)) ∨
  ∃ (r : Fin (p + 1)) (s : Fin (p' + 1)) (x : PReg n q (p + 1) (p' + 1)) (I : Fin (p + 1) → Reg n q)
    (I' : Fin (p' + 1) → Reg n q), f = fun c => (x, (Function.update I r c, Function.update I' s c))

variable (n q p p') in
/-- The span of the contractions; the vectors orthogonal to it are the traceless ones. -/
def contrSpan : Submodule ℂ (EuclideanSpace ℂ (PReg n q (p + 1) (p' + 1) × PReg n q (p + 1) (p' + 1))) :=
  Submodule.span ℂ {v | ∃ f : Reg n q → PReg n q (p + 1) (p' + 1) × PReg n q (p + 1) (p' + 1),
    IsContr f ∧ v = WithLp.toLp 2 (indic f)}

/-- The form with one coefficient. -/
theorem secForm_ite (t₀ : PReg n q p p' × PReg n q p p') (w : ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    secForm (fun t => if t = t₀ then star w else 0) U = w * parRep p p' U t₀.1 t₀.2 := by
  change ∑ t : PReg n q p p' × PReg n q p p', star (if t = t₀ then star w else 0) * parRep p p' U t.1 t.2 = _
  refine (Finset.sum_eq_single_of_mem t₀ (Finset.mem_univ t₀) fun t _ ht => ?_).trans ?_
  · rw [ite_eq_right ht, star_zero, zero_mul]
  · rw [ite_eq_left rfl, star_star]

theorem secForm_add_form (z w : PReg n q p p' × PReg n q p p' → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    secForm (z + w) U = secForm z U + secForm w U := by
  simp only [secForm, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

theorem secForm_smul_form (c : ℂ) (z : PReg n q p p' × PReg n q p p' → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    secForm (c • z) U = star c * secForm z U := by
  simp only [secForm, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum, mul_assoc]

theorem exists_low_of_isContr {f : Reg n q → PReg n q (p + 1) (p' + 1) × PReg n q (p + 1) (p' + 1)} (hf : IsContr f) :
    ∃ z₀ : PReg n q p p' × PReg n q p p' → ℂ, ∀ U : UG (Reg n q),
      secForm (indic f) (U : Matrix (Reg n q) (Reg n q) ℂ) = secForm z₀ (U : Matrix (Reg n q) (Reg n q) ℂ) := by
  rcases hf with ⟨r, s, I, I', y, rfl⟩ | ⟨r, s, x, I, I', rfl⟩
  · refine ⟨_, fun U => Eq.trans ?_ (secForm_ite ((r.removeNth I, s.removeNth I'), (r.removeNth y.1, s.removeNth y.2))
      ((1 : Matrix (Reg n q) (Reg n q) ℂ) (y.2 s) (y.1 r)) _).symm⟩
    exact (sum_indic_mul (fun c : Reg n q => ((Function.update I r c, Function.update I' s c), y))
      fun t => parRep (p + 1) (p' + 1) (U : Matrix (Reg n q) (Reg n q) ℂ) t.1 t.2).trans
      (sum_parRep_update_row U r s I I' y)
  · refine ⟨_, fun U => Eq.trans ?_ (secForm_ite ((r.removeNth x.1, s.removeNth x.2), (r.removeNth I, s.removeNth I'))
      ((1 : Matrix (Reg n q) (Reg n q) ℂ) (x.1 r) (x.2 s)) _).symm⟩
    exact (sum_indic_mul (fun c : Reg n q => (x, (Function.update I r c, Function.update I' s c)))
      fun t => parRep (p + 1) (p' + 1) (U : Matrix (Reg n q) (Reg n q) ℂ) t.1 t.2).trans
      (sum_parRep_update_col U r s x I I')

/-- The form of a vector in the span of the contractions is a form of the sector `(p, p')`. -/
theorem exists_low_of_mem_contrSpan {v : EuclideanSpace ℂ (PReg n q (p + 1) (p' + 1) × PReg n q (p + 1) (p' + 1))}
    (hv : v ∈ contrSpan n q p p') : ∃ z₀ : PReg n q p p' × PReg n q p p' → ℂ, ∀ U : UG (Reg n q),
      secForm (fun s => v s) (U : Matrix (Reg n q) (Reg n q) ℂ) = secForm z₀ (U : Matrix (Reg n q) (Reg n q) ℂ) := by
  rw [contrSpan] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨f, hf, rfl⟩ := hv
    exact exists_low_of_isContr hf
  | zero =>
    refine ⟨0, fun U => ?_⟩
    have h1 : secForm (fun s => (0 : EuclideanSpace ℂ (PReg n q (p + 1) (p' + 1) × PReg n q (p + 1) (p' + 1))) s)
        (U : Matrix (Reg n q) (Reg n q) ℂ) = 0 := by simp [secForm]
    have h2 : secForm (0 : PReg n q p p' × PReg n q p p' → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) = 0 := by simp [secForm]
    exact h1.trans h2.symm
  | add v w _ _ hv hw =>
    obtain ⟨a, ha⟩ := hv
    obtain ⟨b, hb⟩ := hw
    refine ⟨a + b, fun U => ?_⟩
    rw [secForm_add_form, ← ha U, ← hb U]
    exact secForm_add_form (fun s => v s) (fun s => w s) _
  | smul c v _ hv =>
    obtain ⟨a, ha⟩ := hv
    refine ⟨c • a, fun U => ?_⟩
    rw [secForm_smul_form, ← ha U]
    exact secForm_smul_form c (fun s => v s) _

/-- **The part with traceless coefficients.** Every form of the sector `(p + 1, p' + 1)` is on unitaries the sum of a form of
the sector `(p, p')` and a form with traceless coefficients of `coefSize` at most the mean square of the given form.

Take the coefficients of `exists_span_coef` and project them to the complement of `contrSpan`, the traceless vectors. This
does not increase `coefSize`. The other part is a sum of vectors `δ(x.1 r, x.2 s) w(the other indices)`, in the row or in
the column index, and `∑_c U_ca star (U_cb) = δ_ab` turns their forms into forms of the
sector `(p, p')`. -/
theorem exists_exact_part (hq : 1 ≤ q) (z : PReg n q (p + 1) (p' + 1) × PReg n q (p + 1) (p' + 1) → ℂ) :
    ∃ (z₀ : PReg n q p p' × PReg n q p p' → ℂ)
      (A : PReg n q (p + 1) (p' + 1) × PReg n q (p + 1) (p' + 1) → ℂ),
      RowTraceless A ∧ ColTraceless A ∧
      (∀ U : UG (Reg n q), secForm z (U : Matrix (Reg n q) (Reg n q) ℂ) =
        secForm z₀ (U : Matrix (Reg n q) (Reg n q) ℂ) + secForm A (U : Matrix (Reg n q) (Reg n q) ℂ)) ∧
      coefSize A ≤ formAvg (haar (Reg n q)) z := by
  obtain ⟨B, hB, hBz⟩ := exists_span_coef hq z
  obtain ⟨d, hd, a, ha, hda⟩ := (contrSpan n q p p').exists_add_mem_mem_orthogonal (WithLp.toLp 2 B)
  obtain ⟨z₀, hz₀⟩ := exists_low_of_mem_contrSpan hd
  have horth : ∀ f : Reg n q → PReg n q (p + 1) (p' + 1) × PReg n q (p + 1) (p' + 1), IsContr f → ∑ c, a (f c) = 0 :=
    fun f hf => sum_eq_zero_of_inner_indic f a ((Submodule.mem_orthogonal _ _).1 ha _ (Submodule.subset_span ⟨f, hf, rfl⟩))
  refine ⟨z₀, fun s => a s, ?_, ?_, fun U => ?_, ?_⟩
  · intro r s I I' y
    exact horth (fun c => ((Function.update I r c, Function.update I' s c), y)) (Or.inl ⟨r, s, I, I', y, rfl⟩)
  · intro r s x I I'
    exact horth (fun c => (x, (Function.update I r c, Function.update I' s c))) (Or.inr ⟨r, s, x, I, I', rfl⟩)
  · have h1 : B = (fun s => d s) + fun s => a s :=
      funext fun s => congrArg (fun v : EuclideanSpace ℂ _ => v s) hda
    rw [hB U, h1, secForm_add_form, hz₀ U]
  · refine le_trans ?_ hBz
    have h1 := norm_add_sq (𝕜 := ℂ) d a
    rw [(Submodule.mem_orthogonal _ _).1 ha d hd, map_zero, mul_zero, add_zero, ← hda, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq a] at h1
    have h2 : ∑ s, ‖a s‖ ^ 2 ≤ ∑ s, ‖B s‖ ^ 2 := by
      refine (le_add_of_nonneg_left (sq_nonneg ‖d‖)).trans_eq ?_
      exact h1.symm
    unfold coefSize
    exact div_le_div_of_nonneg_right h2 (pow_nonneg (Nat.cast_nonneg q) _)

theorem coefSize_nonneg (z : PReg n q p p' × PReg n q p p' → ℂ) : 0 ≤ coefSize z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg (Nat.cast_nonneg q) _)

end Forms

/-! ## The Weingarten formula for a product of forms -/

section Weingarten

open Rqc (UGι haarι tpowι tpowRepι groupTwirl entryProd avgEntry)
open Rqc.Weingarten (Wg permOpι permOpι_apply)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Weingarten formula** for the mean of `t` entries and `t` conjugated entries. -/
theorem integral_prod_mul_prod_star {d t : ℕ} (e : ι ≃ Fin d) (ht : t ≤ d) (i j i' j' : Fin t → ι) :
    ∫ U : UGι ι, (∏ m, (U : Matrix ι ι ℂ) (i m) (j m)) * ∏ m, star ((U : Matrix ι ι ℂ) (i' m) (j' m)) ∂haarι ι =
      ∑ π : Equiv.Perm (Fin t), ∑ σ : Equiv.Perm (Fin t), Wg d t π σ *
        ((if i' = i ∘ π then 1 else 0) * (if j' = j ∘ σ then 1 else 0)) := by
  have h1 : groupTwirl (haarι ι) (tpowRepι t ι) (Matrix.single j j' (1 : ℂ)) i i' =
      ∫ U : UGι ι, (∏ m, (U : Matrix ι ι ℂ) (i m) (j m)) * ∏ m, star ((U : Matrix ι ι ℂ) (i' m) (j' m)) ∂haarι ι := by
    refine (Rqc.groupTwirl_tpowRepι_apply (haarι ι) (Matrix.single j j' (1 : ℂ)) (i, i')).trans ?_
    rw [Finset.sum_eq_single (j, j')]
    · change avgEntry (haarι ι) (i, i') (j, j') * Matrix.single j j' (1 : ℂ) j j' = _
      rw [Matrix.single_apply_same, mul_one]
      refine integral_congr_ae (.of_forall fun U => ?_)
      change (∏ m, (U : Matrix ι ι ℂ) (i m) (j m)) * star (∏ m, (U : Matrix ι ι ℂ) (i' m) (j' m)) = _
      rw [star_prod]
    · intro r _ hr
      rw [Matrix.single_apply, ite_eq_right (fun h : j = r.1 ∧ j' = r.2 => hr (Prod.ext h.1.symm h.2.symm)), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : ∀ σ : Equiv.Perm (Fin t), ((permOpι ι σ)ᴴ * Matrix.single j j' (1 : ℂ)).trace = if j' = j ∘ σ then 1 else 0 :=
    fun σ => by
      rw [Matrix.trace_mul_single]
      simp [Matrix.conjTranspose_apply, permOpι_apply]
  rw [← h1, Rqc.Weingarten.groupTwirl_tpowRepι_eq_sum e ht, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, permOpι_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [h2 σ, mul_assoc, mul_comm (if j' = j ∘ σ then (1 : ℂ) else 0)]

section Slots

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- A permutation of `Fin t` as a matching of two sets with `t` elements. -/
def slotPerm {t : ℕ} (f : α ≃ Fin t) (g : β ≃ Fin t) (π : Equiv.Perm (Fin t)) : β ≃ α := (g.trans π).trans f.symm

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] in
theorem comp_symm_eq_iff {t : ℕ} (f : α ≃ Fin t) (g : β ≃ Fin t) (π : Equiv.Perm (Fin t)) (i : α → ι) (i' : β → ι) :
    i' ∘ g.symm = (i ∘ f.symm) ∘ π ↔ i' = i ∘ slotPerm f g π := by
  constructor
  · intro h
    funext b
    have h1 := congrFun h (g b)
    simpa [slotPerm] using h1
  · intro h
    funext m
    have h1 := congrFun h (g.symm m)
    simpa [slotPerm] using h1

omit [DecidableEq α] [DecidableEq β] in
/-- The Weingarten formula with the entries numbered by any two sets with `t` elements. -/
theorem integral_prod_mul_prod_star_slots {d t : ℕ} (e : ι ≃ Fin d) (ht : t ≤ d) (f : α ≃ Fin t) (g : β ≃ Fin t)
    (i j : α → ι) (i' j' : β → ι) :
    ∫ U : UGι ι, (∏ a, (U : Matrix ι ι ℂ) (i a) (j a)) * ∏ b, star ((U : Matrix ι ι ℂ) (i' b) (j' b)) ∂haarι ι =
      ∑ π : Equiv.Perm (Fin t), ∑ σ : Equiv.Perm (Fin t), Wg d t π σ *
        ((if i' = i ∘ slotPerm f g π then 1 else 0) * (if j' = j ∘ slotPerm f g σ then 1 else 0)) := by
  have hite : ∀ (π : Equiv.Perm (Fin t)) (i : α → ι) (i' : β → ι),
      (if i' ∘ g.symm = (i ∘ f.symm) ∘ π then (1 : ℂ) else 0) = if i' = i ∘ slotPerm f g π then 1 else 0 := by
    intro π i i'
    by_cases h : i' ∘ g.symm = (i ∘ f.symm) ∘ π
    · rw [ite_eq_left h, ite_eq_left ((comp_symm_eq_iff f g π i i').1 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((comp_symm_eq_iff f g π i i').2 h')]
  have h1 : ∫ U : UGι ι, (∏ a, (U : Matrix ι ι ℂ) (i a) (j a)) *
        ∏ b, star ((U : Matrix ι ι ℂ) (i' b) (j' b)) ∂haarι ι =
      ∫ U : UGι ι, (∏ m, (U : Matrix ι ι ℂ) ((i ∘ f.symm) m) ((j ∘ f.symm) m)) *
        ∏ m, star ((U : Matrix ι ι ℂ) ((i' ∘ g.symm) m) ((j' ∘ g.symm) m)) ∂haarι ι :=
    integral_congr_ae (.of_forall fun U => congrArg₂ (· * ·)
      (Equiv.prod_comp f.symm fun a => (U : Matrix ι ι ℂ) (i a) (j a)).symm
      (Equiv.prod_comp g.symm fun b => star ((U : Matrix ι ι ℂ) (i' b) (j' b))).symm)
  rw [h1, integral_prod_mul_prod_star e ht]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [hite π i i', hite σ j j']

end Slots

/-- A sum in which two of the four indices are fixed by the others. -/
theorem sum_mul_ite_mul_ite {X X' Y Y' : Type*} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y'] [DecidableEq X']
    [DecidableEq Y'] (F : (X × X') × (Y × Y') → ℂ) (φ : X → X') (ψ : Y → Y') :
    ∑ w : (X × X') × (Y × Y'), F w * ((if w.1.2 = φ w.1.1 then 1 else 0) * (if w.2.2 = ψ w.2.1 then 1 else 0)) =
      ∑ i, ∑ j, F ((i, φ i), (j, ψ j)) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (φ x)]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (ψ y)]
    · simp
    · intro y' _ hy
      rw [ite_eq_right hy, mul_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro x' _ hx
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => ?_
    rw [ite_eq_right hx, zero_mul, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The form with the coefficients `B` in the products of `a` entries and `b` conjugated entries. -/
def tensorForm {a b : ℕ} (B : ((Fin a → ι) × (Fin b → ι)) × ((Fin a → ι) × (Fin b → ι)) → ℂ) (U : Matrix ι ι ℂ) : ℂ :=
  ∑ s, B s * ((∏ m, U (s.1.1 m) (s.2.1 m)) * ∏ m, star (U (s.1.2 m) (s.2.2 m)))

variable {V : Type*} [Fintype V] [DecidableEq V] {P P' : V → ℕ}

variable (ι P P') in
/-- The indices of a family of tensors, sorted by tensor. -/
def slotEquiv : (((Σ v, Fin (P v)) → ι) × ((Σ v, Fin (P' v)) → ι)) × (((Σ v, Fin (P v)) → ι) × ((Σ v, Fin (P' v)) → ι)) ≃
    ∀ v, ((Fin (P v) → ι) × (Fin (P' v) → ι)) × ((Fin (P v) → ι) × (Fin (P' v) → ι)) where
  toFun w v := ((fun m => w.1.1 ⟨v, m⟩, fun m => w.1.2 ⟨v, m⟩), (fun m => w.2.1 ⟨v, m⟩, fun m => w.2.2 ⟨v, m⟩))
  invFun s := ((fun a => (s a.1).1.1 a.2, fun a => (s a.1).1.2 a.2), (fun a => (s a.1).2.1 a.2, fun a => (s a.1).2.2 a.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq ι] in
/-- The product of the forms, expanded. -/
theorem prod_tensorForm_eq (B : ∀ v, ((Fin (P v) → ι) × (Fin (P' v) → ι)) × ((Fin (P v) → ι) × (Fin (P' v) → ι)) → ℂ)
    (U : Matrix ι ι ℂ) : ∏ v, tensorForm (B v) U = ∑ w, (∏ v, B v (slotEquiv ι P P' w v)) *
      ((∏ a, U (w.1.1 a) (w.2.1 a)) * ∏ b, star (U (w.1.2 b) (w.2.2 b))) := by
  simp only [tensorForm]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← (slotEquiv ι P P').sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  change ∏ v, (B v (slotEquiv ι P P' w v) * ((∏ m, U (w.1.1 ⟨v, m⟩) (w.2.1 ⟨v, m⟩)) *
    ∏ m, star (U (w.1.2 ⟨v, m⟩) (w.2.2 ⟨v, m⟩)))) = _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·) rfl (congrArg₂ (· * ·)
    (Fintype.prod_sigma (fun a : Σ v, Fin (P v) => U (w.1.1 a) (w.2.1 a))).symm
    (Fintype.prod_sigma (fun b : Σ v, Fin (P' v) => star (U (w.1.2 b) (w.2.2 b)))).symm)

/-- **The mean of a product of forms with traceless coefficients.** Every term of the Weingarten formula is a contraction of
the coefficients (`norm_contraction_le`). -/
theorem norm_integral_prod_tensorForm_le {d t : ℕ} (e : ι ≃ Fin d) (ht : t ≤ d) (f : (Σ v, Fin (P v)) ≃ Fin t)
    (g : (Σ v, Fin (P' v)) ≃ Fin t)
    (B : ∀ v, ((Fin (P v) → ι) × (Fin (P' v) → ι)) × ((Fin (P v) → ι) × (Fin (P' v) → ι)) → ℂ)
    (hrow : ∀ (v : V) (r : Fin (P v)) (s : Fin (P' v)) (I : Fin (P v) → ι) (I' : Fin (P' v) → ι)
      (y : (Fin (P v) → ι) × (Fin (P' v) → ι)), ∑ c : ι, B v ((Function.update I r c, Function.update I' s c), y) = 0)
    (hcol : ∀ (v : V) (r : Fin (P v)) (s : Fin (P' v)) (x : (Fin (P v) → ι) × (Fin (P' v) → ι)) (I : Fin (P v) → ι)
      (I' : Fin (P' v) → ι), ∑ c : ι, B v (x, (Function.update I r c, Function.update I' s c)) = 0) :
    ‖∫ U : UGι ι, ∏ v, tensorForm (B v) (U : Matrix ι ι ℂ) ∂haarι ι‖ ≤
      (∑ π : Equiv.Perm (Fin t), ∑ σ : Equiv.Perm (Fin t), ‖Wg d t π σ‖) * ∏ v, √(∑ s, ‖B v s‖ ^ 2) := by
  have hcont : ∀ w : (((Σ v, Fin (P v)) → ι) × ((Σ v, Fin (P' v)) → ι)) × (((Σ v, Fin (P v)) → ι) × ((Σ v, Fin (P' v)) → ι)),
      Continuous fun U : UGι ι => (∏ v, B v (slotEquiv ι P P' w v)) * ((∏ a, (U : Matrix ι ι ℂ) (w.1.1 a) (w.2.1 a)) *
        ∏ b, star ((U : Matrix ι ι ℂ) (w.1.2 b) (w.2.2 b))) := fun w =>
    continuous_const.mul ((continuous_finsetProd _ fun a _ => continuous_subtype_val.matrix_elem _ _).mul
      (continuous_finsetProd _ fun b _ => (continuous_subtype_val.matrix_elem _ _).star))
  have h1 : ∫ U : UGι ι, ∏ v, tensorForm (B v) (U : Matrix ι ι ℂ) ∂haarι ι =
      ∑ π : Equiv.Perm (Fin t), ∑ σ : Equiv.Perm (Fin t), Wg d t π σ *
        ∑ i : (Σ v, Fin (P v)) → ι, ∑ j : (Σ v, Fin (P v)) → ι, ∏ v, B v ((fun m => i ⟨v, m⟩,
          fun m => i (slotPerm f g π ⟨v, m⟩)), (fun m => j ⟨v, m⟩, fun m => j (slotPerm f g σ ⟨v, m⟩))) := by
    simp only [prod_tensorForm_eq]
    rw [integral_finsetSum _ fun w _ => Rqc.integrable_of_continuous _ (hcont w)]
    have h2 : ∀ w : (((Σ v, Fin (P v)) → ι) × ((Σ v, Fin (P' v)) → ι)) × (((Σ v, Fin (P v)) → ι) × ((Σ v, Fin (P' v)) → ι)),
        ∫ U : UGι ι, (∏ v, B v (slotEquiv ι P P' w v)) * ((∏ a, (U : Matrix ι ι ℂ) (w.1.1 a) (w.2.1 a)) *
          ∏ b, star ((U : Matrix ι ι ℂ) (w.1.2 b) (w.2.2 b))) ∂haarι ι =
        ∑ π : Equiv.Perm (Fin t), ∑ σ : Equiv.Perm (Fin t), Wg d t π σ * ((∏ v, B v (slotEquiv ι P P' w v)) *
          ((if w.1.2 = w.1.1 ∘ slotPerm f g π then 1 else 0) * (if w.2.2 = w.2.1 ∘ slotPerm f g σ then 1 else 0))) := by
      intro w
      rw [integral_const_mul, integral_prod_mul_prod_star_slots e ht f g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => mul_left_comm _ _ _
    refine (Finset.sum_congr rfl fun w _ => h2 w).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum]
    exact congrArg (Wg d t π σ * ·) (sum_mul_ite_mul_ite (fun w => ∏ v, B v (slotEquiv ι P P' w v))
      (fun i => i ∘ slotPerm f g π) (fun j => j ∘ slotPerm f g σ))
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_contraction_le B hrow hcol (slotPerm f g π) (slotPerm f g σ)) (norm_nonneg _)

end Weingarten

/-! ## The fourth moment -/

section Four

variable {n q p p' : ℕ}

/-- The numbers of entries of the four factors of `|ℓ|⁴`. -/
def arity (p p' : ℕ) (v : Bool × Bool) : ℕ := cond v.2 p' p

theorem card_arity (p p' : ℕ) : Fintype.card (Σ v, Fin (arity p p' v)) = 2 * (p + p') := by
  simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_prod_type, Fintype.sum_bool]
  change p' + p + (p' + p) = _
  ring

/-- The coefficients of the four factors of `|ℓ|⁴ = ℓ ℓ̄ ℓ ℓ̄`. -/
def fourTensor (A : PReg n q p p' × PReg n q p p' → ℂ) : ∀ v : Bool × Bool,
    ((Fin (arity p p' v) → Reg n q) × (Fin (arity p' p v) → Reg n q)) ×
      ((Fin (arity p p' v) → Reg n q) × (Fin (arity p' p v) → Reg n q)) → ℂ
  | (_, false) => fun s => star (A s)
  | (_, true) => fun s => A ((s.1.2, s.1.1), (s.2.2, s.2.1))

/-- Exchange of the entries and the conjugated entries. -/
def swapEquiv (n q p p' : ℕ) : PReg n q p' p × PReg n q p' p ≃ PReg n q p p' × PReg n q p p' :=
  Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem tensorForm_star (A : PReg n q p p' × PReg n q p p' → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    tensorForm (a := p) (b := p') (fun s => star (A s)) U = secForm A U := rfl

theorem tensorForm_swap (A : PReg n q p p' × PReg n q p p' → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    tensorForm (a := p') (b := p) (fun s => A ((s.1.2, s.1.1), (s.2.2, s.2.1))) U = star (secForm A U) := by
  rw [secForm, star_sum, ← (swapEquiv n q p p').sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  change A ((s.1.2, s.1.1), (s.2.2, s.2.1)) * ((∏ m, U (s.1.1 m) (s.2.1 m)) * ∏ m, star (U (s.1.2 m) (s.2.2 m))) =
    star (star (A ((s.1.2, s.1.1), (s.2.2, s.2.1))) *
      ((∏ m, U (s.1.2 m) (s.2.2 m)) * ∏ m, star (U (s.1.1 m) (s.2.1 m))))
  rw [star_mul', star_star, star_mul', star_prod, star_prod]
  simp only [star_star]
  rw [mul_comm (∏ m, U (s.1.1 m) (s.2.1 m))]

theorem prod_fourTensor (A : PReg n q p p' × PReg n q p p' → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    ∏ v, tensorForm (fourTensor A v) U = ((‖secForm A U‖ ^ 4 : ℝ) : ℂ) := by
  have hF : ∀ b, tensorForm (fourTensor A (b, false)) U = secForm A U := fun _ => tensorForm_star A U
  have hT : ∀ b, tensorForm (fourTensor A (b, true)) U = star (secForm A U) := fun _ => tensorForm_swap A U
  have h : star (secForm A U) * secForm A U = ((‖secForm A U‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, hF, hT]
  rw [h, ← Complex.ofReal_mul]
  congr 1
  ring

theorem prod_sqrt_fourTensor (A : PReg n q p p' × PReg n q p p' → ℂ) :
    ∏ v, √(∑ s, ‖fourTensor A v s‖ ^ 2) = (∑ s, ‖A s‖ ^ 2) ^ 2 := by
  have hF : ∀ b, ∑ s, ‖fourTensor A (b, false) s‖ ^ 2 = ∑ s, ‖A s‖ ^ 2 := fun _ =>
    Finset.sum_congr rfl fun s _ => congrArg (· ^ 2) (norm_star (A s))
  have hT : ∀ b, ∑ s, ‖fourTensor A (b, true) s‖ ^ 2 = ∑ s, ‖A s‖ ^ 2 := fun _ =>
    (swapEquiv n q p p').sum_comp fun s => ‖A s‖ ^ 2
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, hF, hT]
  rw [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), sq]

theorem fourTensor_row {A : PReg n q p p' × PReg n q p p' → ℂ} (hA : RowTraceless A) :
    ∀ (v : Bool × Bool) (r : Fin (arity p p' v)) (s : Fin (arity p' p v)) (I : Fin (arity p p' v) → Reg n q)
      (I' : Fin (arity p' p v) → Reg n q) (y : (Fin (arity p p' v) → Reg n q) × (Fin (arity p' p v) → Reg n q)),
      ∑ c : Reg n q, fourTensor A v ((Function.update I r c, Function.update I' s c), y) = 0 := by
  rintro ⟨b, _ | _⟩ r s I I' y
  · have h := congrArg star (hA r s I I' y)
    rw [star_sum, star_zero] at h
    exact h
  · exact hA s r I' I (y.2, y.1)

theorem fourTensor_col {A : PReg n q p p' × PReg n q p p' → ℂ} (hA : ColTraceless A) :
    ∀ (v : Bool × Bool) (r : Fin (arity p p' v)) (s : Fin (arity p' p v))
      (x : (Fin (arity p p' v) → Reg n q) × (Fin (arity p' p v) → Reg n q)) (I : Fin (arity p p' v) → Reg n q)
      (I' : Fin (arity p' p v) → Reg n q),
      ∑ c : Reg n q, fourTensor A v (x, (Function.update I r c, Function.update I' s c)) = 0 := by
  rintro ⟨b, _ | _⟩ r s x I I'
  · have h := congrArg star (hA r s x I I')
    rw [star_sum, star_zero] at h
    exact h
  · exact hA s r (x.2, x.1) I' I

end Four

/-- **The fourth moment for traceless coefficients.** By the Weingarten formula for `2 (p + p')` entries and as many
conjugated entries. The contractions of `A ⊗ A ⊗ Ā ⊗ Ā` that join a tensor to itself vanish, and the others are at most
`‖A‖⁴`. -/
theorem exists_integral_norm_pow_four_le_of_traceless (p p' : ℕ) : ∃ (C : ℝ) (d₀ : ℕ), 0 ≤ C ∧ ∀ n q : ℕ,
    1 ≤ q → d₀ ≤ q ^ n → ∀ A : PReg n q p p' × PReg n q p p' → ℂ, RowTraceless A → ColTraceless A →
      ∫ U : UG (Reg n q), ‖secForm A (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) ≤ C * coefSize A ^ 2 := by
  obtain ⟨C, d₀, hC, hW⟩ := exists_sum_norm_Wg_le (2 * (p + p'))
  refine ⟨((2 * (p + p')).factorial : ℝ) * C, max d₀ (2 * (p + p')), mul_nonneg (Nat.cast_nonneg _) hC,
    fun n q hq hd A hrow hcol => ?_⟩
  have hd0 : d₀ ≤ q ^ n := (le_max_left _ _).trans hd
  have ht : 2 * (p + p') ≤ q ^ n := (le_max_right _ _).trans hd
  have hcard : Fintype.card (Reg n q) = q ^ n := by simp
  have hcard' : Fintype.card (Σ v, Fin (arity p' p v)) = 2 * (p + p') := by rw [card_arity, Nat.add_comm p' p]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∑ s, ‖A s‖ ^ 2 := ⟨_, rfl⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hD : (0 : ℝ) < (q : ℝ) ^ (n * (p + p')) := pow_pos hq0 _
  have h1 := norm_integral_prod_tensorForm_le (Fintype.equivFinOfCardEq hcard) ht
    (Fintype.equivFinOfCardEq (card_arity p p')) (Fintype.equivFinOfCardEq hcard') (fourTensor A) (fourTensor_row hrow)
    (fourTensor_col hcol)
  rw [prod_sqrt_fourTensor, ← hX] at h1
  -- the sum of the Weingarten function
  have h2 : ∑ π : Equiv.Perm (Fin (2 * (p + p'))), ∑ σ, ‖Rqc.Weingarten.Wg (q ^ n) (2 * (p + p')) π σ‖ ≤
      ((2 * (p + p')).factorial : ℝ) * (C / ((q : ℝ) ^ (n * (p + p'))) ^ 2) := by
    have h3 : (((q ^ n : ℕ) : ℝ)) ^ (2 * (p + p')) = ((q : ℝ) ^ (n * (p + p'))) ^ 2 := by
      push_cast
      ring
    calc ∑ π : Equiv.Perm (Fin (2 * (p + p'))), ∑ σ, ‖Rqc.Weingarten.Wg (q ^ n) (2 * (p + p')) π σ‖
        ≤ ∑ _π : Equiv.Perm (Fin (2 * (p + p'))), C / ((q : ℝ) ^ (n * (p + p'))) ^ 2 :=
          Finset.sum_le_sum fun π _ => (hW (q ^ n) hd0 π).trans_eq (by rw [h3])
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  -- the mean of `|ℓ|⁴` as the mean of the product
  have h4 : ∫ U : UG (Reg n q), ‖secForm A (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) ≤
      ‖∫ U : Rqc.UGι (Reg n q), ∏ v, tensorForm (fourTensor A v) (U : Matrix (Reg n q) (Reg n q) ℂ)
        ∂(Rqc.haarι (Reg n q))‖ := by
    simp only [prod_fourTensor]
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  have h5 : ((2 * (p + p')).factorial : ℝ) * (C / ((q : ℝ) ^ (n * (p + p'))) ^ 2) * X ^ 2 =
      ((2 * (p + p')).factorial : ℝ) * C * coefSize A ^ 2 := by
    rw [coefSize, ← hX, div_pow]
    generalize (q : ℝ) ^ (n * (p + p')) = D
    ring
  exact (h4.trans h1).trans ((mul_le_mul_of_nonneg_right h2 (sq_nonneg X)).trans_eq h5)

/-! ## The induction on the degree -/

section Induction

variable {n q p p' : ℕ}

theorem continuous_secForm (z : PReg n q p p' × PReg n q p p' → ℂ) :
    Continuous fun U : UG (Reg n q) => secForm z (U : Matrix (Reg n q) (Reg n q) ℂ) :=
  continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_parRep_apply p p' s.1 s.2 continuous_subtype_val)

theorem integrable_norm_secForm_pow (z : PReg n q p p' × PReg n q p p' → ℂ) (m : ℕ) :
    Integrable (fun U : UG (Reg n q) => ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ m) (haar (Reg n q)) :=
  Rqc.integrable_of_continuous _ ((continuous_secForm z).norm.pow m)

theorem formAvg_eq_norm_sq (ν : Measure (UG (Reg n q))) (z : PReg n q p p' × PReg n q p p' → ℂ) :
    formAvg ν z = ∫ U : UG (Reg n q), ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 2 ∂ν :=
  integral_congr_ae (.of_forall fun _ => Complex.normSq_eq_norm_sq _)

/-- The square of the mean of `|ℓ|²` is at most the mean of `|ℓ|⁴`. -/
theorem sq_formAvg_le (z : PReg n q p p' × PReg n q p p' → ℂ) : formAvg (haar (Reg n q)) z ^ 2 ≤
    ∫ U : UG (Reg n q), ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) := by
  have h1 : ∀ U : UG (Reg n q), (‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 2) ^ 2 =
      ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 := fun U => by ring
  have h2 := Rqc.Poincare.sq_integral_le (integrable_norm_secForm_pow z 2)
    ((integrable_norm_secForm_pow z 4).congr (.of_forall fun U => (h1 U).symm))
  have h3 : formAvg (haar (Reg n q)) z ^ 2 =
      (∫ U : UG (Reg n q), ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 2 ∂haar (Reg n q)) ^ 2 := by
    rw [formAvg_eq_norm_sq]
  exact h3.le.trans (h2.trans_eq (integral_congr_ae (.of_forall h1)))

theorem add_pow_four_le (x y : ℝ) : (x + y) ^ 4 ≤ 8 * x ^ 4 + 8 * y ^ 4 := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith only [sq_nonneg (x - y)]
  have h2 : ((x + y) ^ 2) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith only [h2, sq_nonneg (x ^ 2 - y ^ 2)]

/-- The fourth moment if there is nothing to contract. -/
theorem exists_fourthMoment_of_traceless (p p' : ℕ)
    (h : ∀ (n q : ℕ) (A : PReg n q p p' × PReg n q p p' → ℂ), RowTraceless A ∧ ColTraceless A) :
    ∃ (C : ℝ) (d₀ : ℕ), 0 ≤ C ∧ ∀ n q : ℕ, 1 ≤ q → d₀ ≤ q ^ n → ∀ z : PReg n q p p' × PReg n q p p' → ℂ,
      ∫ U : UG (Reg n q), ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) ≤
        C * formAvg (haar (Reg n q)) z ^ 2 := by
  obtain ⟨C, d₀, hC, h1⟩ := exists_integral_norm_pow_four_le_of_traceless p p'
  refine ⟨C, d₀, hC, fun n q hq hd z => ?_⟩
  obtain ⟨A, hA, hAz⟩ := exists_span_coef hq z
  simp only [hA]
  exact (h1 n q hq hd A (h n q A).1 (h n q A).2).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coefSize_nonneg A) hAz 2) hC)

/-- The step of the induction. -/
theorem exists_fourthMoment_succ (p p' : ℕ)
    (h : ∃ (C : ℝ) (d₀ : ℕ), 0 ≤ C ∧ ∀ n q : ℕ, 1 ≤ q → d₀ ≤ q ^ n → ∀ z : PReg n q p p' × PReg n q p p' → ℂ,
      ∫ U : UG (Reg n q), ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) ≤
        C * formAvg (haar (Reg n q)) z ^ 2) :
    ∃ (C : ℝ) (d₀ : ℕ), 0 ≤ C ∧ ∀ n q : ℕ, 1 ≤ q → d₀ ≤ q ^ n →
      ∀ z : PReg n q (p + 1) (p' + 1) × PReg n q (p + 1) (p' + 1) → ℂ,
        ∫ U : UG (Reg n q), ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) ≤
          C * formAvg (haar (Reg n q)) z ^ 2 := by
  obtain ⟨C₀, d₀, hC₀, h0⟩ := h
  obtain ⟨C₁, d₁, hC₁, h1⟩ := exists_integral_norm_pow_four_le_of_traceless (p + 1) (p' + 1)
  refine ⟨8 * (C₀ * (4 + 2 * C₁) ^ 2) + 8 * C₁, max d₀ d₁, by positivity, fun n q hq hd z => ?_⟩
  obtain ⟨z₀, A, hrow, hcol, hz, hA⟩ := exists_exact_part hq z
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = formAvg (haar (Reg n q)) z := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by
    rw [hm]
    exact integral_nonneg fun U => Complex.normSq_nonneg _
  rw [← hm] at hA ⊢
  have h4A : ∫ U : UG (Reg n q), ‖secForm A (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) ≤ C₁ * m ^ 2 :=
    (h1 n q hq ((le_max_right _ _).trans hd) A hrow hcol).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coefSize_nonneg A) hA 2) hC₁)
  have h2A : formAvg (haar (Reg n q)) A ≤ (1 + C₁) * m := by
    refine le_of_sq_le_sq (((sq_formAvg_le A).trans h4A).trans ?_) (mul_nonneg (add_nonneg zero_le_one hC₁) hm0)
    nlinarith only [mul_nonneg hC₁ (sq_nonneg m), sq_nonneg m, mul_nonneg (mul_nonneg hC₁ hC₁) (sq_nonneg m)]
  have h2z : formAvg (haar (Reg n q)) z₀ ≤ (4 + 2 * C₁) * m := by
    have h3 : formAvg (haar (Reg n q)) z₀ ≤ 2 * formAvg (haar (Reg n q)) z + 2 * formAvg (haar (Reg n q)) A := by
      rw [formAvg_eq_norm_sq, formAvg_eq_norm_sq, formAvg_eq_norm_sq, ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((integrable_norm_secForm_pow z 2).const_mul 2) ((integrable_norm_secForm_pow A 2).const_mul 2)]
      refine integral_mono (integrable_norm_secForm_pow z₀ 2)
        (((integrable_norm_secForm_pow z 2).const_mul 2).add ((integrable_norm_secForm_pow A 2).const_mul 2)) fun U => ?_
      have h5 : secForm z₀ (U : Matrix (Reg n q) (Reg n q) ℂ) =
          secForm z (U : Matrix (Reg n q) (Reg n q) ℂ) - secForm A (U : Matrix (Reg n q) (Reg n q) ℂ) :=
        eq_sub_of_add_eq (hz U).symm
      have h6 := norm_sub_le (secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)) (secForm A (U : Matrix (Reg n q) (Reg n q) ℂ))
      rw [← h5] at h6
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
      change ‖secForm z₀ (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 2 ≤
        2 * ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 2 + 2 * ‖secForm A (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 2
      nlinarith only [h7, sq_nonneg (‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ -
        ‖secForm A (U : Matrix (Reg n q) (Reg n q) ℂ)‖)]
    rw [← hm] at h3
    linarith only [h3, h2A]
  have h4z : ∫ U : UG (Reg n q), ‖secForm z₀ (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) ≤
      C₀ * ((4 + 2 * C₁) * m) ^ 2 := by
    refine (h0 n q hq ((le_max_left _ _).trans hd) z₀).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ h2z 2) hC₀)
    exact integral_nonneg fun U => Complex.normSq_nonneg _
  have h5 : ∫ U : UG (Reg n q), ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) ≤
      8 * ∫ U : UG (Reg n q), ‖secForm z₀ (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) +
      8 * ∫ U : UG (Reg n q), ‖secForm A (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_norm_secForm_pow z₀ 4).const_mul 8) ((integrable_norm_secForm_pow A 4).const_mul 8)]
    refine integral_mono (integrable_norm_secForm_pow z 4)
      (((integrable_norm_secForm_pow z₀ 4).const_mul 8).add ((integrable_norm_secForm_pow A 4).const_mul 8)) fun U => ?_
    change ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ≤
      8 * ‖secForm z₀ (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 + 8 * ‖secForm A (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4
    rw [hz U]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans (add_pow_four_le _ _)
  linarith only [h5, h4z, h4A]

theorem exists_fourthMoment_sector (p : ℕ) : ∀ p' : ℕ, ∃ (C : ℝ) (d₀ : ℕ), 0 ≤ C ∧ ∀ n q : ℕ, 1 ≤ q → d₀ ≤ q ^ n →
    ∀ z : PReg n q p p' × PReg n q p p' → ℂ,
      ∫ U : UG (Reg n q), ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) ≤
        C * formAvg (haar (Reg n q)) z ^ 2 := by
  induction p with
  | zero => exact fun p' => exists_fourthMoment_of_traceless 0 p' fun n q A => ⟨fun r => r.elim0, fun r => r.elim0⟩
  | succ p ih =>
    intro p'
    cases p' with
    | zero =>
      exact exists_fourthMoment_of_traceless (p + 1) 0 fun n q A => ⟨fun _ s => s.elim0, fun _ s => s.elim0⟩
    | succ p' => exact exists_fourthMoment_succ p p' (ih p')

end Induction

/-- **The fourth moment of a form of bounded degree.** Induction on `min p p'`. If `p = 0` or `p' = 0`, all coefficients are
traceless, and `exists_span_coef` is enough. Otherwise use `exists_exact_part`, `(x + y)⁴ ≤ 8 x⁴ + 8 y⁴`, and
`E |ℓ₀|² ≤ 2 E |ℓ|² + 2 E |ℓ_A|²` with `E |ℓ_A|² ≤ (E |ℓ_A|⁴)^(1/2) ≤ √C coefSize A ≤ √C E |ℓ|²`. -/
theorem exists_fourthMoment_le (k : ℕ) : ∃ (C : ℝ) (d₀ : ℕ), 0 ≤ C ∧ ∀ n q p p' : ℕ, 1 ≤ q → d₀ ≤ q ^ n →
    p + p' ≤ k → ∀ z : PReg n q p p' × PReg n q p p' → ℂ,
      ∫ U : UG (Reg n q), ‖secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ 4 ∂haar (Reg n q) ≤
        C * formAvg (haar (Reg n q)) z ^ 2 := by
  choose C d₀ hC h using exists_fourthMoment_sector
  refine ⟨∑ x ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1), C x.1 x.2,
    ∑ x ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1), d₀ x.1 x.2, Finset.sum_nonneg fun x _ => hC x.1 x.2,
    fun n q p p' hq hd hp z => ?_⟩
  have hmem : (p, p') ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1) :=
    Finset.mem_product.2 ⟨Finset.mem_range.2 (by change p < k + 1; omega), Finset.mem_range.2 (by change p' < k + 1; omega)⟩
  have h1 : C p p' ≤ ∑ x ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1), C x.1 x.2 :=
    Finset.single_le_sum (f := fun x : ℕ × ℕ => C x.1 x.2) (fun x _ => hC x.1 x.2) hmem
  have h2 : d₀ p p' ≤ ∑ x ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1), d₀ x.1 x.2 :=
    Finset.single_le_sum (f := fun x : ℕ × ℕ => d₀ x.1 x.2) (fun x _ => Nat.zero_le _) hmem
  exact (h p p' n q hq (h2.trans hd) z).trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))

end StrongKDesign.MatchingStrongRelative

end

import Designs.Strong.Relative.BurnIn
import Designs.Weak.Relative.SecondMoments.WindowGap

/-!
# Swaps on two copies, seen by one query to `U` and one to `Ū`

Let `F_A` be the swap of the two copies of the sites outside `A` (`wallOp A`), and let `Φ` be the average of
`X ↦ (U ⊗ U) X (U ⊗ U)†` over a random `U`. The pairing `tr (F_A Φ(F_B))` is the mean of

`f(U) = tr (F_A (U ⊗ U) F_B (U ⊗ U)†)`.

* `f(U)` is a sum of squares `∑ |h_i(U)|²` of linear forms `h_i` in the entries of `U ⊗ Ū` (`trace_wallOp_conj`): expand the two
  swaps in matrix units outside `A` and outside `B`.
* For a unitary `U` the constant `q^|A| q^|B|` is a part of `f`, and what is left is again a sum of squares
  (`sum_normSq_partialForm_sub`). It is the part of the traceless operators.
* So an ensemble with a strong relative error `ε` for two queries has
  **`|tr (F_A Φ(F_B)) - tr (F_A E(F_B))| ≤ ε (tr (F_A E(F_B)) - q^|A| q^|B|)`**, where `E` is the average over Haar
  (`abs_wallPair_sub_le_of_strongRel`). Without the subtraction of the constant the right side would be larger by a factor
  that is exponential in `n`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongRelativeDesign)

/-! ## A sum of squares -/

section Squares

variable {I J X X' Y Y' : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y']

/-- For `I = X × X'` and `J = Y × Y'`: the sum of `V(x c, y a) conj V(x d, y b)` over `x` and `y`. -/
def partialForm (V : Matrix I J ℂ) (e : X × X' ≃ I) (f : Y × Y' ≃ J) (i : (X' × X') × (Y' × Y')) : ℂ :=
  ∑ r : X × Y, V (e (r.1, i.1.1)) (f (r.2, i.2.1)) * star (V (e (r.1, i.1.2)) (f (r.2, i.2.2)))

/-- The coordinates in `X` from the first argument, those in `X'` from the second one. -/
def glue (e : X × X' ≃ I) (p : I × I) : I := e ((e.symm p.1).1, (e.symm p.2).2)

/-- The indices of the four factors, ordered in two ways. -/
def squareEquiv (e : X × X' ≃ I) (f : Y × Y' ≃ J) :
    ((X' × X') × (Y' × Y')) × ((X × Y) × (X × Y)) ≃ (I × I) × (J × J) where
  toFun t := ((e (t.2.1.1, t.1.1.2), e (t.2.2.1, t.1.1.1)), (f (t.2.1.2, t.1.2.2), f (t.2.2.2, t.1.2.1)))
  invFun p := ((((e.symm p.1.2).2, (e.symm p.1.1).2), ((f.symm p.2.2).2, (f.symm p.2.1).2)),
    (((e.symm p.1.1).1, (f.symm p.2.1).1), ((e.symm p.1.2).1, (f.symm p.2.2).1)))
  left_inv t := by simp only [Equiv.symm_apply_apply]
  right_inv p := by simp only [Prod.mk.eta, Equiv.apply_symm_apply]

theorem sum_normSq_partialForm (V : Matrix I J ℂ) (e : X × X' ≃ I) (f : Y × Y' ≃ J) :
    ∑ i, (Complex.normSq (partialForm V e f i) : ℂ) = ∑ p : I × I, ∑ r : J × J,
      V (glue e p) (glue f r) * V (glue e p.swap) (glue f r.swap) * star (V p.1 r.1 * V p.2 r.2) := by
  have h1 : ∀ i : (X' × X') × (Y' × Y'), (Complex.normSq (partialForm V e f i) : ℂ) = ∑ s : (X × Y) × (X × Y),
      V (e (s.1.1, i.1.1)) (f (s.1.2, i.2.1)) * star (V (e (s.1.1, i.1.2)) (f (s.1.2, i.2.2))) *
        star (V (e (s.2.1, i.1.1)) (f (s.2.2, i.2.1)) * star (V (e (s.2.1, i.1.2)) (f (s.2.2, i.2.2)))) := fun i => by
    rw [← Complex.mul_conj, ← Complex.star_def, partialForm, star_sum, Finset.sum_mul_sum,
      Fintype.sum_prod_type (α₁ := X × Y) (α₂ := X × Y)]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (squareEquiv e f) _ _ fun t => ?_
  simp only [squareEquiv, Equiv.coe_fn_mk, glue, Prod.swap, Equiv.symm_apply_apply, star_mul', star_star]
  ring

variable [DecidableEq X'] [DecidableEq Y']

/-- The diagonal indices. -/
def IsDiag (i : (X' × X') × (Y' × Y')) : Prop := i.1.1 = i.1.2 ∧ i.2.1 = i.2.2

instance (i : (X' × X') × (Y' × Y')) : Decidable (IsDiag i) := inferInstanceAs (Decidable (_ ∧ _))

theorem sum_isDiag (g : (X' × X') × (Y' × Y') → ℝ) :
    ∑ i, (if IsDiag i then g i else 0) = ∑ p : X' × Y', g ((p.1, p.1), (p.2, p.2)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c (fun d _ hd => Finset.sum_eq_zero fun r _ => ite_eq_right fun h => hd h.1.symm)
    (fun h => absurd (Finset.mem_univ c) h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => ite_eq_right fun h => hb h.2.symm) (fun h => absurd (Finset.mem_univ a) h)]
  exact ite_eq_left ⟨rfl, rfl⟩

/-- The indices of `∑ |V(x, y)|²`, ordered in two ways. -/
def diagEquiv (e : X × X' ≃ I) (f : Y × Y' ≃ J) : (X' × Y') × (X × Y) ≃ I × J where
  toFun t := (e (t.2.1, t.1.1), f (t.2.2, t.1.2))
  invFun p := (((e.symm p.1).2, (f.symm p.2).2), ((e.symm p.1).1, (f.symm p.2).1))
  left_inv t := by simp only [Equiv.symm_apply_apply]
  right_inv p := by simp only [Prod.mk.eta, Equiv.apply_symm_apply]

omit [DecidableEq X'] [DecidableEq Y'] in
theorem sum_re_partialForm_diag (V : Matrix I J ℂ) (e : X × X' ≃ I) (f : Y × Y' ≃ J) :
    ∑ p : X' × Y', (partialForm V e f ((p.1, p.1), (p.2, p.2))).re = ∑ p : I × J, Complex.normSq (V p.1 p.2) := by
  have h1 : ∀ p : X' × Y', (partialForm V e f ((p.1, p.1), (p.2, p.2))).re =
      ∑ r : X × Y, Complex.normSq (V (e (r.1, p.1)) (f (r.2, p.2))) := fun p => by
    rw [partialForm, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [Finset.sum_congr rfl fun p _ => h1 p, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (diagEquiv e f) _ _ fun t => rfl

/-- Subtract the constant `κ` from the forms with a diagonal index. -/
theorem sum_normSq_partialForm_sub (V : Matrix I J ℂ) (e : X × X' ≃ I) (f : Y × Y' ≃ J) (κ : ℝ) :
    ∑ i, Complex.normSq (partialForm V e f i - ((if IsDiag i then κ else 0 : ℝ) : ℂ)) =
      ∑ i, Complex.normSq (partialForm V e f i) - 2 * κ * ∑ p : I × J, Complex.normSq (V p.1 p.2) +
        κ ^ 2 * (Fintype.card X' * Fintype.card Y') := by
  have h1 : ∀ i, Complex.normSq (partialForm V e f i - ((if IsDiag i then κ else 0 : ℝ) : ℂ)) =
      Complex.normSq (partialForm V e f i) + if IsDiag i then κ ^ 2 - 2 * κ * (partialForm V e f i).re else 0 := fun i => by
    split_ifs
    · rw [Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · rw [Complex.ofReal_zero, sub_zero, add_zero]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, sum_isDiag, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_re_partialForm_diag, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
  push_cast
  ring

end Squares

/-! ## The swaps -/

variable {n q : ℕ}

/-- The values on `A` and those outside `A`. -/
def splitE (q : ℕ) (A : Finset (Fin n)) : ({i // i ∈ A} → Fin q) × ({i // ¬ i ∈ A} → Fin q) ≃ Reg n q :=
  (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => Fin q).symm

theorem glue_splitE (A : Finset (Fin n)) (p : Reg n q × Reg n q) :
    glue (splitE q A) p = fun k => if k ∈ A then p.1 k else p.2 k := by
  funext k
  by_cases h : k ∈ A <;> simp [glue, splitE, Equiv.piEquivPiSubtypeProd, h]

theorem card_inside (q : ℕ) (A : Finset (Fin n)) : Fintype.card ({i // i ∈ A} → Fin q) = q ^ A.card := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

theorem card_split (q : ℕ) (A : Finset (Fin n)) :
    q ^ A.card * Fintype.card ({i // ¬ i ∈ A} → Fin q) = Fintype.card (Reg n q) := by
  rw [← card_inside q A, ← Fintype.card_prod]
  exact Fintype.card_congr (splitE q A)

/-- **The pairing of two swaps through `U ⊗ U` is a sum of squares.** -/
theorem trace_wallOp_conj (A B : Finset (Fin n)) (U : UG (Reg n q)) :
    (wallOp A * ((parRepA 2 0 Unit U : TwoMat n q) * wallOp B * (parRepA 2 0 Unit U : TwoMat n q)ᴴ)).trace =
      ∑ i, (Complex.normSq (partialForm (U : Matrix (Reg n q) (Reg n q) ℂ) (splitE q A) (splitE q B) i) : ℂ) := by
  have h1 : ∀ x : Two n q, (wallOp A * ((parRepA 2 0 Unit U : TwoMat n q) * wallOp B *
      (parRepA 2 0 Unit U : TwoMat n q)ᴴ) : TwoMat n q) x x = ∑ y : Two n q, (parRepA 2 0 Unit U : TwoMat n q) (wallPerm A x)
        (wallPerm B y) * star ((parRepA 2 0 Unit U : TwoMat n q) x y) := fun x => by
    rw [wallOp_mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun y _ => by rw [mul_wallOp_apply, conjTranspose_apply]
  have h2 : ∀ (S : Finset (Fin n)) (p : Reg n q × Reg n q),
      (wallPerm S (pairE n q p)).1.1 0 = glue (splitE q S) p ∧
        (wallPerm S (pairE n q p)).1.1 1 = glue (splitE q S) p.swap := fun S p => by
    rw [glue_splitE, glue_splitE]
    exact ⟨rfl, rfl⟩
  rw [sum_normSq_partialForm, Matrix.trace, ← (pairE n q).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag_apply, h1, ← (pairE n q).sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [parRepA_two_apply, parRepA_two_apply, (h2 A p).1, (h2 A p).2, (h2 B r).1, (h2 B r).2, pairE_zero, pairE_one,
    pairE_zero, pairE_one]

/-! ## The forms as outcomes of a test with `U` and `Ū` -/

/-- The index of the entry `U(i, k) conj U(j, l)` of `U ⊗ Ū`. -/
def entryIdx (i j k l : Reg n q) : PReg n q 1 1 × PReg n q 1 1 := ((fun _ => i, fun _ => j), (fun _ => k, fun _ => l))

/-- The linear form that adds up the entries with the indices `p r`. -/
def pickForm {ι : Type*} [Fintype ι] (p : ι → PReg n q 1 1 × PReg n q 1 1) : PReg n q 1 1 × PReg n q 1 1 → ℂ :=
  fun s => ∑ r, if p r = s then 1 else 0

theorem secForm_pickForm {ι : Type*} [Fintype ι] (p : ι → PReg n q 1 1 × PReg n q 1 1)
    (U : Matrix (Reg n q) (Reg n q) ℂ) : secForm (pickForm p) U = ∑ r, parRep 1 1 U (p r).1 (p r).2 := by
  simp only [secForm, pickForm, star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (p r) (fun s _ hs => by rw [ite_eq_right hs.symm, star_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, star_one, one_mul]

theorem parRep_entryIdx (U : Matrix (Reg n q) (Reg n q) ℂ) (i j k l : Reg n q) :
    parRep 1 1 U (entryIdx i j k l).1 (entryIdx i j k l).2 = U i k * star (U j l) := by
  simp [parRep, entryIdx]

/-- The coefficients of the form with index `i`, without the part of the trace. -/
def tracelessForm (A B : Finset (Fin n))
    (i : (({i // ¬ i ∈ A} → Fin q) × ({i // ¬ i ∈ A} → Fin q)) × (({i // ¬ i ∈ B} → Fin q) × ({i // ¬ i ∈ B} → Fin q))) :
    PReg n q 1 1 × PReg n q 1 1 → ℂ :=
  pickForm (fun r : ({i // i ∈ A} → Fin q) × ({i // i ∈ B} → Fin q) => entryIdx (splitE q A (r.1, i.1.1))
      (splitE q A (r.1, i.1.2)) (splitE q B (r.2, i.2.1)) (splitE q B (r.2, i.2.2))) -
    ((if IsDiag i then ((Fintype.card ({i // ¬ i ∈ A} → Fin q) : ℝ) * Fintype.card ({i // ¬ i ∈ B} → Fin q))⁻¹
      else 0 : ℝ) : ℂ) • pickForm fun r : Reg n q × Reg n q => entryIdx r.1 r.1 r.2 r.2

theorem sum_normSq_entries (U : UG (Reg n q)) :
    ∑ p : Reg n q × Reg n q, Complex.normSq ((U : Matrix (Reg n q) (Reg n q) ℂ) p.1 p.2) = Fintype.card (Reg n q) := by
  have h : ((U : Matrix (Reg n q) (Reg n q) ℂ) * (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ).trace.re = Fintype.card (Reg n q) := by
    have h1 : (U : Matrix (Reg n q) (Reg n q) ℂ) * (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.1 U.2
    rw [h1, trace_one, Complex.natCast_re]
  rw [← h, Fintype.sum_prod_type, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem secForm_tracelessForm (A B : Finset (Fin n)) (U : UG (Reg n q))
    (i : (({i // ¬ i ∈ A} → Fin q) × ({i // ¬ i ∈ A} → Fin q)) × (({i // ¬ i ∈ B} → Fin q) × ({i // ¬ i ∈ B} → Fin q))) :
    secForm (tracelessForm A B i) (U : Matrix (Reg n q) (Reg n q) ℂ) =
      partialForm (U : Matrix (Reg n q) (Reg n q) ℂ) (splitE q A) (splitE q B) i -
        ((if IsDiag i then (Fintype.card (Reg n q) : ℝ) / ((Fintype.card ({i // ¬ i ∈ A} → Fin q) : ℝ) *
          Fintype.card ({i // ¬ i ∈ B} → Fin q)) else 0 : ℝ) : ℂ) := by
  have hlin : ∀ (z w : PReg n q 1 1 × PReg n q 1 1 → ℂ) (c : ℝ) (V : Matrix (Reg n q) (Reg n q) ℂ),
      secForm (z - (c : ℂ) • w) V = secForm z V - (c : ℂ) * secForm w V := fun z w c V => by
    simp only [secForm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul', sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc, Complex.star_def, Complex.conj_ofReal]
  have h2 : secForm (pickForm fun r : Reg n q × Reg n q => entryIdx r.1 r.1 r.2 r.2) (U : Matrix (Reg n q) (Reg n q) ℂ) =
      ((Fintype.card (Reg n q) : ℝ) : ℂ) := by
    rw [secForm_pickForm, ← sum_normSq_entries U, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [parRep_entryIdx, Complex.star_def, Complex.mul_conj]
  rw [tracelessForm, hlin, h2, secForm_pickForm, partialForm, ← Complex.ofReal_mul]
  congr 1
  · exact Finset.sum_congr rfl fun r _ => parRep_entryIdx _ _ _ _ _
  · congr 1
    split_ifs
    · rw [div_eq_mul_inv, mul_comm]
    · rw [zero_mul]

/-- For a unitary, the squares of the forms without the trace add up to `f(U) - q^|A| q^|B|`. -/
theorem sum_normSq_tracelessForm (hq : 1 ≤ q) (A B : Finset (Fin n)) (U : UG (Reg n q)) :
    ∑ i, Complex.normSq (secForm (tracelessForm A B i) (U : Matrix (Reg n q) (Reg n q) ℂ)) =
      (wallOp A * ((parRepA 2 0 Unit U : TwoMat n q) * wallOp B * (parRepA 2 0 Unit U : TwoMat n q)ᴴ)).trace.re -
        (q : ℝ) ^ A.card * (q : ℝ) ^ B.card := by
  have hA : (q : ℝ) ^ A.card * Fintype.card ({i // ¬ i ∈ A} → Fin q) = Fintype.card (Reg n q) := by
    exact_mod_cast card_split q A
  have hB : (q : ℝ) ^ B.card * Fintype.card ({i // ¬ i ∈ B} → Fin q) = Fintype.card (Reg n q) := by
    exact_mod_cast card_split q B
  have hN : (0 : ℝ) < Fintype.card (Reg n q) := by
    have := nonempty_reg (n := n) hq
    exact_mod_cast Fintype.card_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Finset.sum_congr rfl fun i _ => congrArg Complex.normSq (secForm_tracelessForm A B U i), sum_normSq_partialForm_sub,
    sum_normSq_entries, trace_wallOp_conj, ← Complex.ofReal_sum, Complex.ofReal_re]
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = Fintype.card (Reg n q) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Fintype.card ({i // ¬ i ∈ A} → Fin q) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Fintype.card ({i // ¬ i ∈ B} → Fin q) := ⟨_, rfl⟩
  rw [← hNdef, ← ha] at hA
  rw [← hNdef, ← hb] at hB
  rw [← hNdef] at hN
  rw [← hNdef, ← ha, ← hb]
  have ha0 : a ≠ 0 := fun h => by
    rw [h, mul_zero] at hA
    exact hN.ne hA
  have hb0 : b ≠ 0 := fun h => by
    rw [h, mul_zero] at hB
    exact hN.ne hB
  have h3 : N / (a * b) * N = (q : ℝ) ^ A.card * (q : ℝ) ^ B.card := by
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero ha0 hb0)]
    nth_rewrite 1 [← hA]
    rw [← hB]
    ring
  have h4 : (N / (a * b)) ^ 2 * (a * b) = N / (a * b) * N := by
    field_simp
  rw [h4, ← h3]
  ring

/-! ## The averages -/

theorem continuous_secForm_normSq {p p' : ℕ} (z : PReg n q p p' × PReg n q p p' → ℂ) :
    Continuous fun U : UG (Reg n q) => Complex.normSq (secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)) :=
  Complex.continuous_normSq.comp (continuous_finsetSum _ fun s _ =>
    continuous_const.mul (continuous_parRep_apply p p' s.1 s.2 continuous_subtype_val))

/-- The means of the squares add up to the pairing of the swaps through `Φ`, minus `q^|A| q^|B|`. -/
theorem sum_formAvg_tracelessForm (hq : 1 ≤ q) (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν]
    (A B : Finset (Fin n)) : ∑ i, formAvg ν (tracelessForm A B i) =
      (wallPair (Rqc.groupTwirl ν (parRepA 2 0 Unit) (wallOp B)) A).re - (q : ℝ) ^ A.card * (q : ℝ) ^ B.card := by
  have hc : Continuous fun U : UG (Reg n q) => (parRepA 2 0 Unit U : TwoMat n q) * wallOp B *
      (parRepA 2 0 Unit U : TwoMat n q)ᴴ := Rqc.continuous_conj_rep (parRepA 2 0 Unit) (wallOp B)
  have hc1 : Continuous fun U : UG (Reg n q) => wallOp A * ((parRepA 2 0 Unit U : TwoMat n q) * wallOp B *
      (parRepA 2 0 Unit U : TwoMat n q)ᴴ) := continuous_const.matrix_mul hc
  have h1 : (wallPair (Rqc.groupTwirl ν (parRepA 2 0 Unit) (wallOp B)) A).re = ∫ U : UG (Reg n q),
      (wallOp A * ((parRepA 2 0 Unit U : TwoMat n q) * wallOp B * (parRepA 2 0 Unit U : TwoMat n q)ᴴ)).trace.re ∂ν := by
    rw [wallPair, Rqc.groupTwirl_apply, Rqc.mint_mul_left _ hc, Rqc.trace_mint hc1]
    exact (integral_re (Rqc.integrable_of_cont hc1.matrix_trace)).symm
  have h3 : Integrable (fun U : UG (Reg n q) => (wallOp A * ((parRepA 2 0 Unit U : TwoMat n q) * wallOp B *
      (parRepA 2 0 Unit U : TwoMat n q)ᴴ)).trace.re) ν :=
    Rqc.integrable_of_continuous ν (Complex.continuous_re.comp hc1.matrix_trace)
  have h2 : ∑ i, formAvg ν (tracelessForm A B i) = ∫ U : UG (Reg n q),
      ∑ i, Complex.normSq (secForm (tracelessForm A B i) (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν :=
    (integral_finsetSum _ fun i _ => Rqc.integrable_of_continuous ν (continuous_secForm_normSq _)).symm
  rw [h2, h1, integral_congr_ae (.of_forall fun U => sum_normSq_tracelessForm hq A B U),
    integral_sub h3 (integrable_const _), integral_const, probReal_univ, one_smul]

/-- **An ensemble with a strong relative error for two queries moves the pairings of the swaps little**, compared with
the part of the Haar value that belongs to traceless operators. -/
theorem abs_wallPair_sub_le_of_strongRel (hq : 1 ≤ q) {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν] {ε : ℝ}
    (h : IsStrongRelativeDesign ν 2 ε) (A B : Finset (Fin n)) :
    |(wallPair (Rqc.groupTwirl ν (parRepA 2 0 Unit) (wallOp B)) A).re -
        (wallPair (haarCE 2 0 Unit (wallOp (q := q) B)) A).re| ≤
      ε * ((wallPair (haarCE 2 0 Unit (wallOp (q := q) B)) A).re - (q : ℝ) ^ A.card * (q : ℝ) ^ B.card) := by
  have := nonempty_reg (n := n) hq
  have h1 := sum_formAvg_tracelessForm hq ν A B
  have h2 := sum_formAvg_tracelessForm hq (haar (Reg n q)) A B
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    (formAvg_bounds_of_isStrongRelativeDesign h (p := 1) (p' := 1) le_rfl (tracelessForm A B i)).1
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    (formAvg_bounds_of_isStrongRelativeDesign h (p := 1) (p' := 1) le_rfl (tracelessForm A B i)).2
  rw [← Finset.mul_sum, h1, h2] at h3 h4
  change _ * ((wallPair (haarCE 2 0 Unit (wallOp (q := q) B)) A).re - _) ≤ _ at h3
  change _ ≤ _ * ((wallPair (haarCE 2 0 Unit (wallOp (q := q) B)) A).re - _) at h4
  exact abs_le.2 ⟨by linarith only [h3], by linarith only [h4]⟩

end StrongKDesign

end

import Designs.Model.TwoQueries.CircuitTwirl
import Designs.Model.TwoQueries.GateTwirl
import Designs.Operational.Relative
import Designs.TwoCopies.Criteria.MixedLower
import Designs.TwoCopies.SupportCoupling.Coupling
import Designs.TwoCopies.VoterReduction.MixedCov

/-!
# Relative error with one query to `U` and one to its conjugate, from the support chain

A linear form in the entries of `U ⊗ Ū` is a linear form in the entries of the matrices `Uᴴ P_s U`, `P_s` the Pauli
strings, because a product `U_ac conj(U_bd)` is the entry `(d, c)` of `Uᴴ E_ba U` with the matrix unit `E_ba`. The
second moments of these entries are diagonal in the Pauli strings, for the circuit and for Haar. So the average of the
squared modulus of the form is a sum of squares weighted by the kernel `K_S` of the Pauli strings, respectively by the
Haar kernel, with the same squares. Relative error in this sector is therefore a comparison of the two kernels entry by
entry, and by `supportLumping` a comparison of the support chain with its stationary law.

## Main results

* `formAvg_circuit_eq`: the two averages as sums of squares, with the same coefficients.
* `secRel_one_one`: if the support chain is within a factor `1 ± ε` of its stationary law, for all pairs of nonempty
  sets, then the circuit has relative error `ε` in the sector `(1, 1)`.
-/

open MeasureTheory Matrix

noncomputable section

namespace StrongDesign.GridSharp

open StrongDesign.MixedLower (pc sum_pc_smul)
open StrongKDesign (PReg parRep secForm formAvg SecRelLower SecRelUpper lawAvg isLawOf_circuitLaw
  continuous_parRep_apply)

variable {n q : ℕ}

/-! ## A linear form with diagonal second moments -/

private theorem unit_sandwich (A : Matrix Unit Unit ℂ) :
    (A * (1 : Matrix Unit Unit ℂ) * Aᴴ : Matrix Unit Unit ℂ) () () = ((Complex.normSq (A () ()) : ℝ) : ℂ) := by
  rw [Matrix.mul_one, Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply, Complex.star_def]
  exact Complex.mul_conj _

/-- The mean squared modulus of a linear form in the entries of random matrices `M_s` whose second moments are those of
a Pauli mixture with the kernel `K`. -/
private theorem integral_normSq_of_cov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : PString n q → Ω → Matrix (Reg n q) (Reg n q) ℂ) (K : Matrix (PString n q) (PString n q) ℝ)
    (hcov : Cov μ M K) (hint : ∀ s t i k j l, Integrable (fun ω => M s ω i k * star (M t ω j l)) μ)
    (b : PString n q → Reg n q → Reg n q → ℂ) (f : Ω → ℂ)
    (hf : ∀ ω, f ω = ∑ s, ∑ i, ∑ k, M s ω i k * b s i k) :
    ∫ ω, Complex.normSq (f ω) ∂μ = ∑ s, ∑ a, K s a * ‖∑ i, ∑ k, pauli a i k * b s i k‖ ^ 2 := by
  have hY : ∀ ω, (Matrix.of fun _ _ => f ω : Matrix Unit Unit ℂ) =
      ∑ s, ∑ i, ∑ k, M s ω i k • (Matrix.of fun _ _ => b s i k : Matrix Unit Unit ℂ) := by
    intro ω
    refine Matrix.ext fun _ _ => ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hf ω]
  have h := congrFun (congrFun (mavg_sandwich μ M K hcov hint
    (fun s i k => (Matrix.of fun _ _ => b s i k : Matrix Unit Unit ℂ)) (1 : Matrix Unit Unit ℂ)
    (fun ω => (Matrix.of fun _ _ => f ω : Matrix Unit Unit ℂ)) hY) ()) ()
  simp only [mavg, Lg, unit_sandwich, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [integral_complex_ofReal] at h
  simp only [← Complex.normSq_eq_norm_sq]
  exact_mod_cast h

/-! ## The entries of `U ⊗ Ū` in terms of conjugated Pauli strings -/

/-- The coefficient of the Pauli string `s` in the matrix unit that belongs to the entry `r` of `U ⊗ Ū`. -/
private def entryCoeff (r : PReg n q 1 1 × PReg n q 1 1) (s : PString n q) : ℂ :=
  pc (Matrix.single (r.1.2 0) (r.1.1 0) (1 : ℂ)) s

private theorem parRep_eq [NeZero q] (U : Matrix (Reg n q) (Reg n q) ℂ) (r : PReg n q 1 1 × PReg n q 1 1) :
    parRep 1 1 U r.1 r.2 = ∑ s, entryCoeff r s * tw1 s U (r.2.2 0) (r.2.1 0) := by
  have hrep : parRep 1 1 U r.1 r.2 = U (r.1.1 0) (r.2.1 0) * star (U (r.1.2 0) (r.2.2 0)) := by
    simp [parRep]
  have h1 : Uᴴ * Matrix.single (r.1.2 0) (r.1.1 0) (1 : ℂ) * U = ∑ s, entryCoeff r s • tw1 s U := by
    conv_lhs => rw [← sum_pc_smul (Matrix.single (r.1.2 0) (r.1.1 0) (1 : ℂ))]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have h2 := congrFun (congrFun h1 (r.2.2 0)) (r.2.1 0)
  have h3 := sandwich_single Uᴴ Uᴴ (r.2.2 0) (r.2.1 0) (r.1.2 0) (r.1.1 0)
  rw [Matrix.conjTranspose_conjTranspose, h2] at h3
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, star_star] at h3
  exact hrep.trans ((mul_comm _ _).trans h3.symm)

private theorem sum_collect {R ι : Type*} [Fintype R] [Fintype ι] [DecidableEq ι] (I J : R → ι) (w : R → ℂ)
    (F : ι → ι → ℂ) :
    ∑ i, ∑ k, F i k * ∑ r, (if i = I r then if k = J r then w r else 0 else 0) = ∑ r, w r * F (I r) (J r) := by
  simp only [Finset.mul_sum]
  calc ∑ i, ∑ k, ∑ r, F i k * (if i = I r then if k = J r then w r else 0 else 0)
      = ∑ i, ∑ r, ∑ k, F i k * (if i = I r then if k = J r then w r else 0 else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ k, F i k * (if i = I r then if k = J r then w r else 0 else 0) := Finset.sum_comm
    _ = ∑ r, w r * F (I r) (J r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single (I r)]
        · rw [Finset.sum_eq_single (J r)]
          · simp only [↓reduceIte]
            exact mul_comm _ _
          · intro k _ hk
            simp [hk]
          · intro h
            exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          exact Finset.sum_eq_zero fun k _ => by simp [hi]
        · intro h
          exact absurd (Finset.mem_univ _) h

/-- The coefficients of the form `secForm z` in the entries of the matrices `Uᴴ P_s U`. -/
private def sectorCoeff (z : PReg n q 1 1 × PReg n q 1 1 → ℂ) (s : PString n q) (i k : Reg n q) : ℂ :=
  ∑ r : PReg n q 1 1 × PReg n q 1 1,
    if i = r.2.2 0 then if k = r.2.1 0 then star (z r) * entryCoeff r s else 0 else 0

private theorem secForm_eq [NeZero q] (z : PReg n q 1 1 × PReg n q 1 1 → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    secForm z U = ∑ s, ∑ i, ∑ k, tw1 s U i k * sectorCoeff z s i k := by
  calc secForm z U = ∑ r, star (z r) * ∑ s, entryCoeff r s * tw1 s U (r.2.2 0) (r.2.1 0) :=
        Finset.sum_congr rfl fun r _ => congrArg (fun x : ℂ => star (z r) * x) (parRep_eq U r)
    _ = ∑ r, ∑ s, star (z r) * entryCoeff r s * tw1 s U (r.2.2 0) (r.2.1 0) := by
        simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ s, ∑ r, star (z r) * entryCoeff r s * tw1 s U (r.2.2 0) (r.2.1 0) := Finset.sum_comm
    _ = ∑ s, ∑ i, ∑ k, tw1 s U i k * sectorCoeff z s i k :=
        Finset.sum_congr rfl fun s _ =>
          (sum_collect (fun r : PReg n q 1 1 × PReg n q 1 1 => r.2.2 0)
            (fun r : PReg n q 1 1 × PReg n q 1 1 => r.2.1 0) (fun r => star (z r) * entryCoeff r s)
            (fun i k => tw1 s U i k)).symm

private theorem continuous_normSq_secForm (z : PReg n q 1 1 × PReg n q 1 1 → ℂ) :
    Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => Complex.normSq (secForm z U) := by
  have hs : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => secForm z U := by
    unfold secForm
    exact continuous_finsetSum _ fun r _ => continuous_const.mul
      (continuous_parRep_apply 1 1 r.1 r.2 continuous_id)
  simp only [Complex.normSq_eq_norm_sq]
  exact hs.norm.pow 2

/-! ## The sector `(1, 1)` -/

/-- **The quadratic form in the sector `(1, 1)`.** For the circuit and for Haar the average of `|secForm z U|²` is a sum
of squares weighted by the kernel of the Pauli strings, with the same coefficients `c`. -/
theorem formAvg_circuit_eq [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) {S : List (Edge n)} (hS : EveryTouched S.get)
    (z : PReg n q 1 1 × PReg n q 1 1 → ℂ) : ∃ c : PString n q → PString n q → ℂ,
    formAvg (ApproxDesign.circuitLaw q S.get) z = ∑ s, ∑ a, circuitKernel S.get s a * ‖c s a‖ ^ 2 ∧
    formAvg (haar (Reg n q)) z = ∑ s, ∑ a, haarKernel s a * ‖c s a‖ ^ 2 := by
  refine ⟨fun s a => ∑ i, ∑ k, pauli a i k * sectorCoeff z s i k, ?_, ?_⟩
  · have h1 := ApproxDesign.integral_circuitLaw (q := q) S.get (continuous_normSq_secForm z)
    have h2 := integral_normSq_of_cov (gateMeasure q S.length) (fun s g => tw1 s (circuit S.get g))
      (circuitKernel S.get) (covCirc1 circuitPauliTwirl hq S.get hS)
      (fun s t i k j l => integrable_cov_entry _ _ _ ((continuous_tw1 s).comp (continuous_circuit S.get))
        ((continuous_tw1 t).comp (continuous_circuit S.get)) i k j l)
      (sectorCoeff z) (fun g => secForm z (circuit S.get g)) (fun g => secForm_eq z _)
    exact h1.trans h2
  · exact integral_normSq_of_cov (haar (Reg n q))
      (fun s (U : UG (Reg n q)) => tw1 s (U : Matrix (Reg n q) (Reg n q) ℂ)) haarKernel
      (covHaar1 haarPauliTwirl hq hn)
      (fun s t i k j l => integrable_cov_entry (haar (Reg n q)) _ _ ((continuous_tw1 s).comp continuous_subtype_val)
        ((continuous_tw1 t).comp continuous_subtype_val) i k j l)
      (sectorCoeff z) (fun U : UG (Reg n q) => secForm z (U : Matrix (Reg n q) (Reg n q) ℂ))
      (fun U => secForm_eq z _)

/-- The support chain started from a nonempty set never reaches the empty set. -/
private theorem suppKernel_to_empty (q : ℕ) {L : ℕ} (S : Fin L → Edge n) {A : Finset (Fin n)} (hA : A.Nonempty) :
    suppKernel q S A ∅ = 0 := by
  have h := Graphical.suppKernel_sum q S A fun T => if T = ∅ then 1 else 0
  have h1 : ∀ m, (if Graphical.suppMap S m A = ∅ then (1 : ℝ) else 0) = 0 := fun m =>
    ite_eq_right (suppMap_nonempty S m hA).ne_empty
  simp only [h1, Graphical.markEx_const, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at h
  exact h

/-- Bounds on the support chain give the same bounds on the kernel of the Pauli strings. -/
private theorem circuitKernel_between [NeZero q] (hq : 2 ≤ q) {L : ℕ} {S : Fin L → Edge n} (hS : EveryTouched S)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ A B : Finset (Fin n), A.Nonempty → B.Nonempty →
      |suppKernel q S A B - pihat q n B| ≤ ε * pihat q n B) (s a : PString n q) :
    (1 - ε) * haarKernel s a ≤ circuitKernel S s a ∧ circuitKernel S s a ≤ (1 + ε) * haarKernel s a := by
  by_cases hs : s = 0
  · subst hs
    have hH : haarKernel (0 : PString n q) a = if a = 0 then 1 else 0 := by simp [haarKernel]
    rw [circuitKernel_row_zero, hH]
    split_ifs <;> constructor <;> linarith
  · have hD : 0 < ((q : ℝ) ^ 2 - 1) ^ (supp a).card := pow_pos (sq_sub_one_pos hq) _
    have hA : (supp s).Nonempty := Finset.nonempty_iff_ne_empty.2 fun h0 => hs ((supp_eq_empty_iff s).1 h0)
    rw [supportLumping n q hq _ _ hS s a, haarKernel_eq hq s a hs, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hD, div_le_div_iff_of_pos_right hD]
    rcases (supp a).eq_empty_or_nonempty with hB | hB
    · have hpi : pihat q n (∅ : Finset (Fin n)) = 0 := by simp [pihat]
      rw [hB, suppKernel_to_empty q S hA, hpi, mul_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨h1, h2⟩ := abs_le.1 (h _ _ hA hB)
      constructor
      · linarith only [h1]
      · linarith only [h2]

/-- **One query to `U` and one to `Ū`.** If the support chain is within a factor `1 ± ε` of its stationary law for all
pairs of nonempty sets, then the circuit has relative error at most `ε` in the sector `(1, 1)`. -/
theorem secRel_one_one [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) {S : List (Edge n)} (hS : EveryTouched S.get)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ A B : Finset (Fin n), A.Nonempty → B.Nonempty →
      |suppKernel q S.get A B - pihat q n B| ≤ ε * pihat q n B) :
    SecRelLower (lawAvg (q := q) S.get) 1 1 (1 - ε) ∧ SecRelUpper (lawAvg (q := q) S.get) 1 1 (1 + ε) := by
  have hlaw := isLawOf_circuitLaw (q := q) S.get
  constructor
  · refine (hlaw.secRelLower_iff 1 1 (1 - ε)).2 fun z => ?_
    obtain ⟨c, h1, h2⟩ := formAvg_circuit_eq hq hn hS z
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (circuitKernel_between hq hS hε h s a).1 (sq_nonneg _)
  · refine (hlaw.secRelUpper_iff 1 1 (1 + ε)).2 fun z => ?_
    obtain ⟨c, h1, h2⟩ := formAvg_circuit_eq hq hn hS z
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (circuitKernel_between hq hS hε h s a).2 (sq_nonneg _)

end StrongDesign.GridSharp

end

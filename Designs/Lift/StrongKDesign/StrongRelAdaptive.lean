import StrongKDesign.LargeQAdaptive
import StrongKDesign.RelDesign.ErrorForms
import StrongKDesign.StrongRelStatement

/-!
# Strong relative error controls adaptive experiments

If the Choi matrices of an ensemble satisfy `(1 − ε) J₀ ≤ J ≤ (1 + ε) J₀` in every sector `p + p' ≤ k`
(`StrongRelLe`), then in every adaptive experiment with at most `k` queries, each one of `U, Uᵀ, U†, Ū`, every outcome
has a probability within a factor `1 ± ε` of its Haar value (`StrongRelProbLe`). The ensemble is the image of a
probability measure under a continuous map into matrices; the matrices need not be unitary.

## Proof

* `strongRelLe_iff_of_secChoi`, `secChoi_integral`: `StrongRelLe` is stated with the real expectation functional of the
  ensemble. The proofs compute with complex averages (`circuitAvgC`, `haarAvgC`, or the integral over the probability
  space), which give the same Choi matrices.
* `foldl_parRep`, `kOutput_parRep`: along Kraus paths the output state is `∑_i A_i(U) ρ A_i(U)†` with
  `A_i(U) = ∑_t c_t(U) N_{i,t}`, where the matrices `N_{i,t}` are fixed and `c_t(U)` is an entry of
  `R_{p,p'}(U) = U^{⊗p} ⊗ Ū^{⊗p'}`. Here `p` is the number of forward letters (`U`, `Uᵀ`) of the word and `p'` the
  number of backward ones (`U†`, `Ū`). The induction on the length of the word adds the new query to one of the two
  groups.
* `avg_parRep`: the average output state is `∑_i Phi (N_i) ρ J_e`, where `J_e` is the Choi matrix of the ensemble in the
  sector `(p, p')`, pulled back along the index map `e` (`Phi` is the one of `StrongDesign/SameTypes.lean`).
* `integral_kProb_eq`: so the average probability of an outcome is `choiProb E ρ N e J`, a function of the Choi matrix
  `J` that is linear and nonnegative on PSD matrices. Applied to `J − (1 − ε) J₀` and `(1 + ε) J₀ − J`, it gives the two
  bounds.

## Main results

* `abs_integral_kProb_sub_le`: the bound for one word, one experiment and one outcome.
* `strongRelProbLe_of_strongRelLe`: `StrongRelLe` implies `StrongRelProbLe`, with the same `k` and `ε`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Complex averages -/

/-- The complex expectation of the circuit with gate list `l` and independent Haar gates. `lawAvg l.get` is the real
one. -/
def circuitAvgC (q : ℕ) (l : List (Edge n)) : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ :=
  fun F => ∫ g, F (circuit l.get g) ∂gateMeasure q l.length

/-- The complex expectation of the Haar ensemble on `U(q^n)`. `haarLaw` is the real one. -/
def haarAvgC (n q : ℕ) : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ :=
  fun F => ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q)

/-- Strong relative error in terms of a complex average `avg` that gives the same Choi matrices as `μ`. -/
theorem strongRelLe_iff_of_secChoi {μ : Avg n q} {avg : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ}
    (h : ∀ p p' : ℕ, secChoi p p' (cAvg μ) = secChoi p p' avg) (k : ℕ) (ε : ℝ) :
    StrongRelLe μ k ε ↔ ∀ p p' : ℕ, p + p' ≤ k →
      (secChoi p p' avg - ((1 - ε : ℝ) : ℂ) • secChoi p p' (haarAvgC n q)).PosSemidef ∧
        (((1 + ε : ℝ) : ℂ) • secChoi p p' (haarAvgC n q) - secChoi p p' avg).PosSemidef := by
  have hH : ∀ p p' : ℕ, secChoi p p' (cAvg (haarLaw : Avg n q)) = secChoi p p' (haarAvgC n q) :=
    fun p p' => secChoi_haarLaw p p'
  refine forall_congr' fun p => forall_congr' fun p' => forall_congr' fun _ => ?_
  rw [← h p p', ← hH p p']
  exact Iff.rfl

section ComplexAverage

variable {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G]

/-- For the image of a measure under a continuous map the average of a continuous function is the integral. -/
theorem cAvg_integral (μ : Measure G) [IsFiniteMeasure μ] {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ)
    {F : Matrix (Reg n q) (Reg n q) ℂ → ℂ} (hF : Continuous F) :
    cAvg (n := n) (q := q) (fun f => ∫ g, f (Ψ g) ∂μ) F = ∫ g, F (Ψ g) ∂μ := by
  have hi : Integrable (fun g => F (Ψ g)) μ := Rqc.integrable_of_continuous μ (hF.comp hΨ)
  show (⟨∫ g, (F (Ψ g)).re ∂μ, ∫ g, (F (Ψ g)).im ∂μ⟩ : ℂ) = _
  exact Complex.ext (integral_re hi) (integral_im hi)

/-- The Choi matrix of the image of a measure under a continuous map, as an integral. -/
theorem secChoi_integral (p p' : ℕ) (μ : Measure G) [IsFiniteMeasure μ] {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ}
    (hΨ : Continuous Ψ) :
    secChoi p p' (cAvg (n := n) (q := q) fun f => ∫ g, f (Ψ g) ∂μ) =
      secChoi (n := n) (q := q) p p' fun F => ∫ g, F (Ψ g) ∂μ := by
  ext s s'
  exact cAvg_integral μ hΨ (continuous_secChoi_entry p p' s s')

end ComplexAverage

/-! ## Coefficients -/

/-- The entry of `R_{p,p'}(U) = U^{⊗p} ⊗ Ū^{⊗p'}` at the index pair `s = (row, column)`. -/
def parVec (p p' : ℕ) (U : Matrix (Reg n q) (Reg n q) ℂ) (s : PReg n q p p' × PReg n q p p') : ℂ :=
  parRep p p' U s.1 s.2

/-- With no copies the entry is `1`. -/
theorem parVec_zero (U : Matrix (Reg n q) (Reg n q) ℂ) (s : PReg n q 0 0 × PReg n q 0 0) : parVec 0 0 U s = 1 := by
  simp [parVec, parRep]

/-- One more copy of `U` multiplies the entry by an entry of `U`. -/
theorem parVec_snoc_left (p p' : ℕ) (U : Matrix (Reg n q) (Reg n q) ℂ) (s : PReg n q p p' × PReg n q p p')
    (a b : Reg n q) :
    parVec (p + 1) p' U (((Fin.snoc s.1.1 a : Fin (p + 1) → Reg n q), s.1.2),
      ((Fin.snoc s.2.1 b : Fin (p + 1) → Reg n q), s.2.2)) = U a b * parVec p p' U s := by
  simp only [parVec, parRep, Matrix.of_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- One more copy of `Ū` multiplies the entry by the conjugate of an entry of `U`. -/
theorem parVec_snoc_right (p p' : ℕ) (U : Matrix (Reg n q) (Reg n q) ℂ) (s : PReg n q p p' × PReg n q p p')
    (a b : Reg n q) :
    parVec p (p' + 1) U ((s.1.1, (Fin.snoc s.1.2 a : Fin (p' + 1) → Reg n q)),
      (s.2.1, (Fin.snoc s.2.2 b : Fin (p' + 1) → Reg n q))) = star (U a b) * parVec p p' U s := by
  simp only [parVec, parRep, Matrix.of_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- A forward query contributes the entry itself. -/
theorem cf_true (z : ℂ) : cf true z = z := by
  simp [cf]

/-- A backward query contributes the conjugate of the entry. -/
theorem cf_false (z : ℂ) : cf false z = star z := by
  simp [cf]

/-- The coefficient depends continuously on the matrix. -/
theorem continuous_parVec (p p' : ℕ) (s : PReg n q p p' × PReg n q p p') {G : Type*} [TopologicalSpace G]
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) : Continuous fun g => parVec p p' (Ψ g) s :=
  (continuous_parRep p p' hΨ).matrix_elem s.1 s.2

/-! ## Expansion along Kraus paths -/

/-- The `r` rounds of any fixed word, as a sum over Kraus paths `i` of `A_i ρ A_i†`, with `A_i = ∑_t c_t(U) N_{i,t}` and
`c_t(U)` the entry `e t` of `U^{⊗p} ⊗ Ū^{⊗p'}`, `p + p' = r`. -/
theorem foldl_parRep {α : Type} [Fintype α] [DecidableEq α] {κ : Type} [Fintype κ]
    (ρ : Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    ∀ (r : ℕ) (w : Word r) (K : Fin r → κ → Matrix (Reg n q × α) (Reg n q × α) ℂ),
      ∃ (p p' : ℕ) (I T : Type) (_ : Fintype I) (_ : Fintype T) (N : I → T → Matrix (Reg n q × α) (Reg n q × α) ℂ)
        (e : T → PReg n q p p' × PReg n q p p'), p + p' = r ∧ ∀ U : Matrix (Reg n q) (Reg n q) ℂ,
        Fin.foldl r (fun X j => queryStep (w j) U (K j) X) ρ =
          ∑ i, (∑ t, parVec p p' U (e t) • N i t) * ρ * (∑ t, parVec p p' U (e t) • N i t)ᴴ
  | 0, _, _ => ⟨0, 0, Unit, Unit, inferInstance, inferInstance, fun _ _ => 1,
      fun _ => ((Fin.elim0, Fin.elim0), (Fin.elim0, Fin.elim0)), rfl, fun U => by simp [parVec_zero]⟩
  | r + 1, w, K => by
    obtain ⟨p, p', I, T, _, _, N, e, hp, h⟩ :=
      foldl_parRep ρ r (fun j => w j.castSucc) (fun j => K j.castSucc)
    -- one more round, with the new letter forward (`fw = true`) or backward (`fw = false`)
    have hstep : ∀ fw : Bool, (w (Fin.last r)).forward = fw → ∀ U : Matrix (Reg n q) (Reg n q) ℂ,
        Fin.foldl (r + 1) (fun X j => queryStep (w j) U (K j) X) ρ =
          ∑ i : I × κ,
            (∑ x : (Reg n q × Reg n q) × T,
              (cf fw (U ((w (Fin.last r)).idx x.1).1 ((w (Fin.last r)).idx x.1).2) * parVec p p' U (e x.2)) •
                (Dm α x.1.1 x.1.2 * K (Fin.last r) i.2 * N i.1 x.2)) * ρ *
            (∑ x : (Reg n q × Reg n q) × T,
              (cf fw (U ((w (Fin.last r)).idx x.1).1 ((w (Fin.last r)).idx x.1).2) * parVec p p' U (e x.2)) •
                (Dm α x.1.1 x.1.2 * K (Fin.last r) i.2 * N i.1 x.2))ᴴ := by
      intro fw hfw U
      have hA : ∀ i : I × κ,
          ((w (Fin.last r)).apply U ⊗ₖ (1 : Matrix α α ℂ)) * K (Fin.last r) i.2 *
              (∑ t, parVec p p' U (e t) • N i.1 t) =
            ∑ x : (Reg n q × Reg n q) × T,
              (cf fw (U ((w (Fin.last r)).idx x.1).1 ((w (Fin.last r)).idx x.1).2) * parVec p p' U (e x.2)) •
                (Dm α x.1.1 x.1.2 * K (Fin.last r) i.2 * N i.1 x.2) := fun i =>
        kron_mul_sum hfw U (K (Fin.last r) i.2) (fun t => parVec p p' U (e t)) (N i.1)
      rw [Fin.foldl_succ_last]
      erw [h U]
      rw [queryStep_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := congrArg (fun A : Matrix (Reg n q × α) (Reg n q × α) ℂ => A * ρ * Aᴴ) (hA i)
      exact hi
    cases hfw : (w (Fin.last r)).forward
    · refine ⟨p, p' + 1, I × κ, (Reg n q × Reg n q) × T, inferInstance, inferInstance,
        fun i x => Dm α x.1.1 x.1.2 * K (Fin.last r) i.2 * N i.1 x.2,
        fun x => (((e x.2).1.1, (Fin.snoc (e x.2).1.2 ((w (Fin.last r)).idx x.1).1 : Fin (p' + 1) → Reg n q)),
          ((e x.2).2.1, (Fin.snoc (e x.2).2.2 ((w (Fin.last r)).idx x.1).2 : Fin (p' + 1) → Reg n q))),
        by omega, fun U => ?_⟩
      refine (hstep false hfw U).trans (Finset.sum_congr rfl fun i _ => ?_)
      have hc : ∀ x : (Reg n q × Reg n q) × T,
          cf false (U ((w (Fin.last r)).idx x.1).1 ((w (Fin.last r)).idx x.1).2) * parVec p p' U (e x.2) =
            parVec p (p' + 1) U
              (((e x.2).1.1, (Fin.snoc (e x.2).1.2 ((w (Fin.last r)).idx x.1).1 : Fin (p' + 1) → Reg n q)),
                ((e x.2).2.1, (Fin.snoc (e x.2).2.2 ((w (Fin.last r)).idx x.1).2 : Fin (p' + 1) → Reg n q))) :=
        fun x => by rw [parVec_snoc_right, cf_false]
      have hs := fun x : (Reg n q × Reg n q) × T =>
        congrArg (fun z : ℂ => z • (Dm α x.1.1 x.1.2 * K (Fin.last r) i.2 * N i.1 x.2)) (hc x)
      have hi := congrArg (fun A : Matrix (Reg n q × α) (Reg n q × α) ℂ => A * ρ * Aᴴ)
        (Finset.sum_congr rfl fun (x : (Reg n q × Reg n q) × T) (_ : x ∈ Finset.univ) => hs x)
      exact hi
    · refine ⟨p + 1, p', I × κ, (Reg n q × Reg n q) × T, inferInstance, inferInstance,
        fun i x => Dm α x.1.1 x.1.2 * K (Fin.last r) i.2 * N i.1 x.2,
        fun x => (((Fin.snoc (e x.2).1.1 ((w (Fin.last r)).idx x.1).1 : Fin (p + 1) → Reg n q), (e x.2).1.2),
          ((Fin.snoc (e x.2).2.1 ((w (Fin.last r)).idx x.1).2 : Fin (p + 1) → Reg n q), (e x.2).2.2)),
        by omega, fun U => ?_⟩
      refine (hstep true hfw U).trans (Finset.sum_congr rfl fun i _ => ?_)
      have hc : ∀ x : (Reg n q × Reg n q) × T,
          cf true (U ((w (Fin.last r)).idx x.1).1 ((w (Fin.last r)).idx x.1).2) * parVec p p' U (e x.2) =
            parVec (p + 1) p' U
              (((Fin.snoc (e x.2).1.1 ((w (Fin.last r)).idx x.1).1 : Fin (p + 1) → Reg n q), (e x.2).1.2),
                ((Fin.snoc (e x.2).2.1 ((w (Fin.last r)).idx x.1).2 : Fin (p + 1) → Reg n q), (e x.2).2.2)) :=
        fun x => by rw [parVec_snoc_left, cf_true]
      have hs := fun x : (Reg n q × Reg n q) × T =>
        congrArg (fun z : ℂ => z • (Dm α x.1.1 x.1.2 * K (Fin.last r) i.2 * N i.1 x.2)) (hc x)
      have hi := congrArg (fun A : Matrix (Reg n q × α) (Reg n q × α) ℂ => A * ρ * Aᴴ)
        (Finset.sum_congr rfl fun (x : (Reg n q × Reg n q) × T) (_ : x ∈ Finset.univ) => hs x)
      exact hi

/-- The output state of an experiment on any word of length `r`: `∑_i A_i ρ A_i†` with `A_i = ∑_t c_t(U) N_{i,t}` and
`c_t(U)` the entry `e t` of `U^{⊗p} ⊗ Ū^{⊗p'}`, `p + p' = r`. -/
theorem kOutput_parRep {α : Type} [Fintype α] [DecidableEq α] {κ : Type} [Fintype κ] {Ω : Type*} [Fintype Ω]
    {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) :
    ∃ (p p' : ℕ) (I T : Type) (_ : Fintype I) (_ : Fintype T) (N : I → T → Matrix (Reg n q × α) (Reg n q × α) ℂ)
      (e : T → PReg n q p p' × PReg n q p p'), p + p' = r ∧ ∀ U : Matrix (Reg n q) (Reg n q) ℂ,
      kOutput w c U = ∑ i, (∑ t, parVec p p' U (e t) • N i t) * c.ρ * (∑ t, parVec p p' U (e t) • N i t)ᴴ :=
  foldl_parRep c.ρ r w c.K

/-! ## The outcome probability as a function of the Choi matrix -/

section ChoiProb

variable {B I T K : Type*} [Fintype B] [Fintype I] [Fintype T]

/-- `Re tr (E ∑_i Phi (N_i) ρ J_e)`, where `J_e[t, t'] = J[e t, e t']`. -/
def choiProb (E ρ : Matrix B B ℂ) (N : I → T → Matrix B B ℂ) (e : T → K) (J : Matrix K K ℂ) : ℝ :=
  (E * ∑ i, Phi (N i) ρ (J.submatrix e e)).trace.re

/-- `choiProb` respects differences of Choi matrices. -/
theorem choiProb_sub (E ρ : Matrix B B ℂ) (N : I → T → Matrix B B ℂ) (e : T → K) (J J' : Matrix K K ℂ) :
    choiProb E ρ N e (J - J') = choiProb E ρ N e J - choiProb E ρ N e J' := by
  have h : (J - J').submatrix e e = J.submatrix e e - J'.submatrix e e := rfl
  unfold choiProb
  rw [h]
  simp only [Phi_sub]
  rw [Finset.sum_sub_distrib, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

/-- `choiProb` respects real multiples of the Choi matrix. -/
theorem choiProb_smul (E ρ : Matrix B B ℂ) (N : I → T → Matrix B B ℂ) (e : T → K) (a : ℝ) (J : Matrix K K ℂ) :
    choiProb E ρ N e ((a : ℂ) • J) = a * choiProb E ρ N e J := by
  have h : ((a : ℂ) • J).submatrix e e = (a : ℂ) • J.submatrix e e := rfl
  unfold choiProb
  rw [h]
  simp only [Phi_smul]
  rw [← Finset.smul_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- `choiProb` is nonnegative on PSD Choi matrices, for PSD `E` and `ρ`. -/
theorem choiProb_nonneg [DecidableEq B] [Fintype K] {E ρ : Matrix B B ℂ} (hE : E.PosSemidef) (hρ : ρ.PosSemidef)
    (N : I → T → Matrix B B ℂ) (e : T → K) {J : Matrix K K ℂ} (hJ : J.PosSemidef) : 0 ≤ choiProb E ρ N e J :=
  re_trace_mul_nonneg hE (posSemidef_sum _ fun i _ => Phi_posSemidef (N i) hρ (hJ.submatrix e))

end ChoiProb

/-! ## Averages -/

section Average

variable {G : Type*} [MeasurableSpace G] [TopologicalSpace G]
variable {α : Type} [Fintype α] {I T : Type} [Fintype I] [Fintype T] {p p' : ℕ}

omit [MeasurableSpace G] in
/-- The expansion of the output state along Kraus paths is continuous in the parameter. -/
theorem continuous_rep_parRep (N : I → T → Matrix (Reg n q × α) (Reg n q × α) ℂ)
    (e : T → PReg n q p p' × PReg n q p p') (ρ : Matrix (Reg n q × α) (Reg n q × α) ℂ)
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) :
    Continuous fun g => ∑ i, (∑ t, parVec p p' (Ψ g) (e t) • N i t) * ρ *
      (∑ t, parVec p p' (Ψ g) (e t) • N i t)ᴴ := by
  have hA : ∀ i, Continuous fun g => ∑ t, parVec p p' (Ψ g) (e t) • N i t := fun i =>
    continuous_finsetSum _ fun t _ => (continuous_parVec p p' (e t) hΨ).smul continuous_const
  exact continuous_finsetSum _ fun i _ =>
    ((hA i).matrix_mul continuous_const).matrix_mul (hA i).matrix_conjTranspose

omit [TopologicalSpace G] [Fintype T] in
/-- The average of a product of two coefficients is an entry of the pulled-back Choi matrix. -/
theorem integral_parVec (μ : Measure G) (e : T → PReg n q p p' × PReg n q p p')
    (Ψ : G → Matrix (Reg n q) (Reg n q) ℂ) (t t' : T) :
    ∫ g, parVec p p' (Ψ g) (e t) * star (parVec p p' (Ψ g) (e t')) ∂μ =
      (secChoi (n := n) (q := q) p p' fun F => ∫ g, F (Ψ g) ∂μ).submatrix e e t t' := rfl

variable [CompactSpace G] [OpensMeasurableSpace G]

/-- The average output state over `Ψ_* μ` is `∑_i Phi (N_i) ρ J_e`, with `J_e` the Choi matrix of the ensemble in the
sector `(p, p')`, pulled back along `e`. -/
theorem avg_parRep (μ : Measure G) [IsProbabilityMeasure μ] (N : I → T → Matrix (Reg n q × α) (Reg n q × α) ℂ)
    (e : T → PReg n q p p' × PReg n q p p') (ρ : Matrix (Reg n q × α) (Reg n q × α) ℂ)
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) :
    (Matrix.of fun x y => ∫ g, (∑ i, (∑ t, parVec p p' (Ψ g) (e t) • N i t) * ρ *
      (∑ t, parVec p p' (Ψ g) (e t) • N i t)ᴴ) x y ∂μ) =
      ∑ i, Phi (N i) ρ ((secChoi (n := n) (q := q) p p' fun F => ∫ g, F (Ψ g) ∂μ).submatrix e e) := by
  have hc : ∀ t t', Continuous fun g => parVec p p' (Ψ g) (e t) * star (parVec p p' (Ψ g) (e t')) :=
    fun t t' => (continuous_parVec p p' (e t) hΨ).mul (continuous_star.comp (continuous_parVec p p' (e t') hΨ))
  have hint : ∀ t t' (z : ℂ), Integrable
      (fun g => parVec p p' (Ψ g) (e t) * star (parVec p p' (Ψ g) (e t')) * z) μ :=
    fun t t' z => Rqc.integrable_of_continuous μ ((hc t t').mul continuous_const)
  ext x y
  simp only [expand_sandwich, Matrix.of_apply, Phi, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ =>
    hint t t' _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ => hint t t' _]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ fun t' _ => hint t t' _]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [integral_mul_const, integral_parVec μ e Ψ t t']

/-- The average probability of an outcome is `choiProb` of the Choi matrix of the ensemble, for an experiment whose
output state has the expansion `hrep` of `kOutput_parRep`. -/
theorem integral_kProb_eq [DecidableEq α] {κ : Type} [Fintype κ] {Ω : Type*} [Fintype Ω] (μ : Measure G)
    [IsProbabilityMeasure μ] {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω)
    (N : I → T → Matrix (Reg n q × α) (Reg n q × α) ℂ) (e : T → PReg n q p p' × PReg n q p p')
    (hrep : ∀ U : Matrix (Reg n q) (Reg n q) ℂ,
      kOutput w c U = ∑ i, (∑ t, parVec p p' U (e t) • N i t) * c.ρ * (∑ t, parVec p p' U (e t) • N i t)ᴴ)
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) (o : Ω) :
    ∫ g, kProb w c (Ψ g) o ∂μ =
      choiProb (c.M o) c.ρ N e (secChoi (n := n) (q := q) p p' fun F => ∫ g, F (Ψ g) ∂μ) := by
  have hcont : Continuous fun g => kOutput w c (Ψ g) := by
    simp_rw [hrep]; exact continuous_rep_parRep N e c.ρ hΨ
  have h1 : ∫ g, kProb w c (Ψ g) o ∂μ =
      (c.M o * Matrix.of fun x y => ∫ g, kOutput w c (Ψ g) x y ∂μ).trace.re :=
    integral_re_trace_mul μ (c.M o) (fun g => kOutput w c (Ψ g)) fun x y =>
      Rqc.integrable_of_continuous μ (hcont.matrix_elem x y)
  have h2 : (Matrix.of fun x y => ∫ g, kOutput w c (Ψ g) x y ∂μ) =
      ∑ i, Phi (N i) c.ρ ((secChoi (n := n) (q := q) p p' fun F => ∫ g, F (Ψ g) ∂μ).submatrix e e) := by
    simp_rw [hrep]; exact avg_parRep μ N e c.ρ hΨ
  rw [h1, h2, choiProb]

end Average

/-! ## Adaptive experiments -/

section Adaptive

variable {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G]

/-- Strong relative error `ε` at order `k` bounds every outcome probability of every experiment on a word of length
`r ≤ k`, of any letters `U, Uᵀ, U†, Ū`: it differs from its Haar value by at most `ε` times the Haar value. -/
theorem abs_integral_kProb_sub_le {α : Type} [Fintype α] [DecidableEq α] {κ : Type} [Fintype κ] {Ω : Type*}
    [Fintype Ω] (μ : Measure G) [IsProbabilityMeasure μ] {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ}
    (hΨ : Continuous Ψ) {k : ℕ} {ε : ℝ} (h : StrongRelLe (n := n) (q := q) (fun f => ∫ g, f (Ψ g) ∂μ) k ε)
    {r : ℕ} (hr : r ≤ k) (w : Word r) (c : KComb n q r α κ Ω) (o : Ω) :
    |(∫ g, kProb w c (Ψ g) o ∂μ) -
        (∫ U : UG (Reg n q), kProb w c (U : Matrix (Reg n q) (Reg n q) ℂ) o ∂haar (Reg n q))| ≤
      ε * (∫ U : UG (Reg n q), kProb w c (U : Matrix (Reg n q) (Reg n q) ℂ) o ∂haar (Reg n q)) := by
  obtain ⟨p, p', I, T, _, _, N, e, hp, hrep⟩ := kOutput_parRep w c
  have h1 := integral_kProb_eq μ w c N e hrep hΨ o
  have h2 : ∫ U : UG (Reg n q), kProb w c (U : Matrix (Reg n q) (Reg n q) ℂ) o ∂haar (Reg n q) =
      choiProb (c.M o) c.ρ N e (secChoi p p' (haarAvgC n q)) :=
    integral_kProb_eq (haar (Reg n q)) w c N e hrep
      (Ψ := fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val o
  obtain ⟨hl, hu⟩ :=
    (strongRelLe_iff_of_secChoi (fun p p' => secChoi_integral p p' μ hΨ) k ε).1 h p p' (hp.trans_le hr)
  have tl := choiProb_nonneg (c.M_psd o) c.ρ_psd N e hl
  have tu := choiProb_nonneg (c.M_psd o) c.ρ_psd N e hu
  rw [choiProb_sub, choiProb_smul] at tl tu
  rw [h1, h2, abs_le]
  constructor <;> linarith

/-- **Strong relative error controls adaptive experiments.** If the Choi matrices of the ensemble `Ψ_* μ` satisfy
`(1 − ε) J₀ ≤ J ≤ (1 + ε) J₀` in every sector `p + p' ≤ k`, then every outcome of every adaptive experiment with at most
`k` queries `U, Uᵀ, U†, Ū` has a probability within a factor `1 ± ε` of its Haar value. -/
theorem strongRelProbLe_of_strongRelLe (μ : Measure G) [IsProbabilityMeasure μ]
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) {k : ℕ} {ε : ℝ}
    (h : StrongRelLe (n := n) (q := q) (fun f => ∫ g, f (Ψ g) ∂μ) k ε) :
    StrongRelProbLe (n := n) (q := q) (fun f => ∫ g, f (Ψ g) ∂μ) k ε := by
  intro r hr w α κ Ω _ _ _ _ _ c o
  exact abs_integral_kProb_sub_le μ hΨ h hr w c o

end Adaptive

end StrongKDesign

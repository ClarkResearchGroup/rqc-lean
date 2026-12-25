import Designs.TwoCopies.VoterReduction.MixedCov
import Designs.TwoCopies.VoterReduction.MixedBound
import Designs.TwoCopies.VoterReduction.MixedBell

/-!
# Strong designs, mixed types: the reduction for one base case

A `MixedCase Q₁ Q₂ Mf` packages what has to be computed for one pair of queries `(Q₁, Q₂)` and one twirl type
`Mf ∈ {tw1, tw2}`: unitaries `W_{s'}` and operators `R_s` (depending only on `V`) such that for every ensemble whose
`Mf_s` have Pauli covariance `K`, the averaged output is `∑_{s,s'} K(s,s') L ρ L†` with `L = W_{s'} R_s`, and
the explicit experiments attaining the bound exist.

`mixed_of_case` then proves: every experiment has advantage at most `sup_{s ≠ 0} tv(K_S(s,·), K_H(s,·))` and some
experiment on the ancilla `Reg n q` attains it.
-/

open MeasureTheory Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ} [NeZero q]

/-- The data of one base case of Theorem 1 (mixed types). -/
structure MixedCase (n q : ℕ) [NeZero q] (Q₁ Q₂ : Query)
    (Mf : PString n q → Matrix (Reg n q) (Reg n q) ℂ → Matrix (Reg n q) (Reg n q) ℂ) where
  W : ∀ (α : Type) [Fintype α] [DecidableEq α], PString n q → Matrix (Reg n q × α) (Reg n q × α) ℂ
  R : ∀ (α : Type) [Fintype α] [DecidableEq α], Matrix (Reg n q × α) (Reg n q × α) ℂ → PString n q →
    Matrix (Reg n q × α) (Reg n q × α) ℂ
  W_unitary : ∀ (α : Type) [Fintype α] [DecidableEq α] (s' : PString n q),
    W α s' ∈ unitary (Matrix (Reg n q × α) (Reg n q × α) ℂ)
  avg : ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α) {Ω : Type} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Ψ : Ω → Matrix (Reg n q) (Reg n q) ℂ), Continuous Ψ → ∀ K : Matrix (PString n q) (PString n q) ℝ,
    Cov μ (fun s ω => Mf s (Ψ ω)) K →
    mavg μ (fun ω => output Q₁ Q₂ x (Ψ ω)) =
      ∑ s, ∑ s', (K s s' : ℂ) • ((W α s' * R α x.V s) * x.ρ * (W α s' * R α x.V s)ᴴ)
  exists_exp : ∀ s₀ : PString n q, ∃ x₀ : Experiment n q (Reg n q), ∃ e : PString n q → Reg n q × Reg n q → ℂ,
    Orth e ∧ ∀ s s', (W (Reg n q) s' * R (Reg n q) x₀.V s) * x₀.ρ * (W (Reg n q) s' * R (Reg n q) x₀.V s)ᴴ =
      if s = s₀ then proj (e s') else 0

section Generic

variable {Q₁ Q₂ : Query} {Mf : PString n q → Matrix (Reg n q) (Reg n q) ℂ → Matrix (Reg n q) (Reg n q) ℂ}

omit [NeZero q] in
theorem re_trace_mul_sum_smul {B : Type*} [Fintype B] [DecidableEq B] (E : Matrix B B ℂ)
    (K : Matrix (PString n q) (PString n q) ℝ) (X : PString n q → PString n q → Matrix B B ℂ) :
    (E * ∑ s, ∑ s', (K s s' : ℂ) • X s s').trace.re = ∑ s, ∑ s', K s s' * (E * X s s').trace.re := by
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, Complex.re_sum,
    smul_eq_mul, Complex.re_ofReal_mul]

/-- The averaged value of `Re tr(E σ)`. -/
theorem integral_re_trace_output (C : MixedCase n q Q₁ Q₂ Mf) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) (E : Matrix (Reg n q × α) (Reg n q × α) ℂ) {Ω : Type} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Ψ : Ω → Matrix (Reg n q) (Reg n q) ℂ) (hΨ : Continuous Ψ) (K : Matrix (PString n q) (PString n q) ℝ)
    (hK : Cov μ (fun s ω => Mf s (Ψ ω)) K) :
    ∫ ω, (E * output Q₁ Q₂ x (Ψ ω)).trace.re ∂μ =
      ∑ s, ∑ s', K s s' *
        (E * ((C.W α s' * C.R α x.V s) * x.ρ * (C.W α s' * C.R α x.V s)ᴴ)).trace.re := by
  have h := integral_re_trace_mul μ E (fun ω => output Q₁ Q₂ x (Ψ ω))
    (fun i j => Rqc.integrable_of_continuous _ (continuous_output_entry Q₁ Q₂ x hΨ i j))
  rw [h]
  change (E * mavg μ (fun ω => output Q₁ Q₂ x (Ψ ω))).trace.re = _
  rw [C.avg α x μ Ψ hΨ K hK, re_trace_mul_sum_smul]

theorem trace_unitary_conj {B : Type*} [Fintype B] [DecidableEq B] {W : Matrix B B ℂ}
    (hW : W ∈ unitary (Matrix B B ℂ)) (Z : Matrix B B ℂ) : (W * Z * Wᴴ).trace = Z.trace := by
  have h := (Unitary.mem_iff.mp hW).1
  rw [Matrix.star_eq_conjTranspose] at h
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

theorem trace_term_eq (C : MixedCase n q Q₁ Q₂ Mf) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) (s s' : PString n q) :
    ((C.W α s' * C.R α x.V s) * x.ρ * (C.W α s' * C.R α x.V s)ᴴ).trace =
      (C.R α x.V s * x.ρ * (C.R α x.V s)ᴴ).trace := by
  rw [Matrix.conjTranspose_mul]
  have := trace_unitary_conj (C.W_unitary α s') (C.R α x.V s * x.ρ * (C.R α x.V s)ᴴ)
  simp only [Matrix.mul_assoc] at this ⊢
  exact this

/-- Bounds `0 ≤ a ≤ p` for the acceptance probabilities of the individual terms. -/
theorem accept_term_bounds (C : MixedCase n q Q₁ Q₂ Mf) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) (s s' : PString n q) :
    0 ≤ (x.E * ((C.W α s' * C.R α x.V s) * x.ρ * (C.W α s' * C.R α x.V s)ᴴ)).trace.re ∧
    (x.E * ((C.W α s' * C.R α x.V s) * x.ρ * (C.W α s' * C.R α x.V s)ᴴ)).trace.re ≤
      (C.R α x.V s * x.ρ * (C.R α x.V s)ᴴ).trace.re := by
  have hpsd : ((C.W α s' * C.R α x.V s) * x.ρ * (C.W α s' * C.R α x.V s)ᴴ).PosSemidef :=
    x.ρ_psd.mul_mul_conjTranspose_same _
  have htr := trace_term_eq C x s s'
  refine ⟨re_trace_mul_nonneg x.E_psd hpsd, ?_⟩
  have h := re_trace_mul_nonneg x.E_le_one hpsd
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr] at h
  simp only [Complex.sub_re] at h
  linarith

/-- The weights `p_s = tr(R_s ρ R_s†)` of the Haar ensemble sum to `1`. -/
theorem sum_weights_eq_one (C : MixedCase n q Q₁ Q₂ Mf)
    (covH : Cov (haar (Reg n q)) (fun s (U : UG (Reg n q)) => Mf s (U : Matrix (Reg n q) (Reg n q) ℂ)) haarKernel)
    (hrowH : ∀ s : PString n q, ∑ s', haarKernel s s' = (1 : ℝ))
    {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    ∑ s, (C.R α x.V s * x.ρ * (C.R α x.V s)ᴴ).trace.re = 1 := by
  have h := integral_re_trace_output C x 1 (haar (Reg n q)) (fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ))
    continuous_subtype_val haarKernel covH
  have hl : ∫ U : UG (Reg n q), ((1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) *
      output Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ)).trace.re ∂haar (Reg n q) = 1 := by
    have : ∀ U : UG (Reg n q), ((1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) *
        output Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ)).trace.re = 1 := by
      intro U
      rw [Matrix.one_mul, output_trace Q₁ Q₂ x U.2]
      simp
    rw [integral_congr_ae (Filter.Eventually.of_forall this)]
    simp
  rw [hl] at h
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : ∀ s' : PString n q, haarKernel s s' * ((1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) *
      ((C.W α s' * C.R α x.V s) * x.ρ * (C.W α s' * C.R α x.V s)ᴴ)).trace.re =
      haarKernel s s' * (C.R α x.V s * x.ρ * (C.R α x.V s)ᴴ).trace.re := by
    intro s'
    rw [Matrix.one_mul, trace_term_eq C x s s']
  simp_rw [this]
  rw [← Finset.sum_mul, hrowH s, one_mul]

/-- The advantage as a combination of the two kernels. -/
theorem advantage_eq (C : MixedCase n q Q₁ Q₂ Mf) {L : ℕ} (S : Fin L → Edge n)
    (KS : Matrix (PString n q) (PString n q) ℝ)
    (covS : Cov (gateMeasure q L) (fun s g => Mf s (circuit S g)) KS)
    (covH : Cov (haar (Reg n q)) (fun s (U : UG (Reg n q)) => Mf s (U : Matrix (Reg n q) (Reg n q) ℂ)) haarKernel)
    {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    advantage S Q₁ Q₂ x = |∑ s, ∑ s', (KS s s' - haarKernel s s') *
      (x.E * ((C.W α s' * C.R α x.V s) * x.ρ * (C.W α s' * C.R α x.V s)ᴴ)).trace.re| := by
  have h1 := integral_re_trace_output C x x.E (gateMeasure q L) (fun g => circuit S g) (continuous_circuit S) KS covS
  have h2 := integral_re_trace_output C x x.E (haar (Reg n q)) (fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ))
    continuous_subtype_val haarKernel covH
  unfold advantage
  change |(∫ g, (x.E * output Q₁ Q₂ x (circuit S g)).trace.re ∂gateMeasure q L) -
    ∫ U : UG (Reg n q), (x.E * output Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ)).trace.re ∂haar (Reg n q)| = _
  rw [h1, h2, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- The reduction for one base case: the advantage of every experiment is at most
`sup_{s ≠ 0} tv(K_S(s,·), K_H(s,·))`, and some experiment on the ancilla `Reg n q` attains it. -/
theorem mixed_of_case (C : MixedCase n q Q₁ Q₂ Mf) (hMc : ∀ s, Continuous (Mf s))
    (hMu : ∀ s U, U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ) → Mf s U * (Mf s U)ᴴ = 1)
    (hq : 2 ≤ q) (hn : 1 ≤ n) {L : ℕ} (S : Fin L → Edge n)
    (KS : Matrix (PString n q) (PString n q) ℝ) (hKS0 : ∀ s', KS 0 s' = if s' = 0 then 1 else 0)
    (covS : Cov (gateMeasure q L) (fun s g => Mf s (circuit S g)) KS)
    (covH : Cov (haar (Reg n q)) (fun s (U : UG (Reg n q)) => Mf s (U : Matrix (Reg n q) (Reg n q) ℂ)) haarKernel) :
    (∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        advantage S Q₁ Q₂ x ≤ ⨆ s : {s : PString n q // s ≠ 0}, tv (KS s.1) (haarKernel s.1)) ∧
    ∃ x : Experiment n q (Reg n q),
        advantage S Q₁ Q₂ x = ⨆ s : {s : PString n q // s ≠ 0}, tv (KS s.1) (haarKernel s.1) := by
  have hrowS : ∀ s : PString n q, ∑ s', KS s s' = 1 := fun s =>
    covS.row_sum (fun s t i k j l => integrable_cov_entry _ _ _ ((hMc s).comp (continuous_circuit S))
      ((hMc t).comp (continuous_circuit S)) i k j l) (fun s g => hMu s _ (circuit_mem_unitary S g)) s
  have hrowH : ∀ s : PString n q, ∑ s', haarKernel s s' = 1 := fun s =>
    covH.row_sum (fun s t i k j l => integrable_cov_entry (haar (Reg n q)) _ _
      ((hMc s).comp continuous_subtype_val) ((hMc t).comp continuous_subtype_val) i k j l)
      (fun s U => hMu s _ U.2) s
  have hKH0 : ∀ s' : PString n q, haarKernel (0 : PString n q) s' = if s' = 0 then 1 else 0 := by
    intro s'; simp [haarKernel]
  have hT0 : 0 ≤ ⨆ s : {s : PString n q // s ≠ 0}, tv (KS s.1) (haarKernel s.1) :=
    Real.iSup_nonneg fun s => tv_nonneg _ _
  have hTle : ∀ s : PString n q, s ≠ 0 → tv (KS s) (haarKernel s) ≤
      ⨆ s : {s : PString n q // s ≠ 0}, tv (KS s.1) (haarKernel s.1) := fun s hs =>
    le_ciSup (f := fun s : {s : PString n q // s ≠ 0} => tv (KS s.1) (haarKernel s.1))
      (Set.finite_range _).bddAbove ⟨s, hs⟩
  refine ⟨?_, ?_⟩
  · intro α _ _ x
    rw [advantage_eq C S KS covS covH x]
    exact bound_core (0 : PString n q) (fun s s' => KS s s') (fun s s' => haarKernel s s')
      (fun s s' => (x.E * ((C.W α s' * C.R α x.V s) * x.ρ * (C.W α s' * C.R α x.V s)ᴴ)).trace.re)
      (fun s => (C.R α x.V s * x.ρ * (C.R α x.V s)ᴴ).trace.re)
      (fun s' => by rw [hKS0, hKH0]) hrowS hrowH (fun s s' => (accept_term_bounds C x s s').1)
      (fun s s' => (accept_term_bounds C x s s').2) (sum_weights_eq_one C covH hrowH x).le _ hT0 hTle
  · have hne : Nonempty {s : PString n q // s ≠ 0} := by
      refine ⟨⟨fun _ => ((⟨1, hq⟩ : Fin q), (0 : Fin q)), ?_⟩⟩
      intro h
      have := congrFun h ⟨0, hn⟩
      simp [Prod.ext_iff, Fin.ext_iff] at this
    obtain ⟨⟨s₀, hs₀⟩, hsmax⟩ := exists_eq_ciSup_of_finite
      (f := fun s : {s : PString n q // s ≠ 0} => tv (KS s.1) (haarKernel s.1))
    obtain ⟨x₀, e, he, hLe⟩ := C.exists_exp s₀
    set A : Finset (PString n q) := Finset.univ.filter (fun s' => haarKernel s₀ s' < KS s₀ s') with hA
    let x : Experiment n q (Reg n q) :=
      { x₀ with E := effect e A, E_psd := effect_posSemidef e A, E_le_one := one_sub_effect_posSemidef he A }
    refine ⟨x, ?_⟩
    rw [advantage_eq C S KS covS covH x]
    have ha : ∀ s s' : PString n q,
        (x.E * ((C.W (Reg n q) s' * C.R (Reg n q) x.V s) * x.ρ *
          (C.W (Reg n q) s' * C.R (Reg n q) x.V s)ᴴ)).trace.re =
        if s = s₀ then (if s' ∈ A then 1 else 0) else 0 := by
      intro s s'
      change (effect e A * ((C.W (Reg n q) s' * C.R (Reg n q) x₀.V s) * x₀.ρ *
          (C.W (Reg n q) s' * C.R (Reg n q) x₀.V s)ᴴ)).trace.re = _
      rw [hLe s s']
      by_cases h : s = s₀
      · simp only [h, ↓reduceIte]
        exact re_trace_effect_proj he A s'
      · simp only [h, ↓reduceIte]
        simp
    simp_rw [ha]
    have hsum : ∑ s : PString n q, ∑ s' : PString n q, (KS s s' - haarKernel s s') *
        (if s = s₀ then (if s' ∈ A then (1 : ℝ) else 0) else 0) = tv (KS s₀) (haarKernel s₀) := by
      rw [Finset.sum_eq_single s₀]
      · simp only [ite_true, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_mem, Finset.univ_inter,
          ← sum_pos_eq_tv (KS s₀) (haarKernel s₀) (by rw [hrowS, hrowH])]
      · intro s _ hs
        simp [hs]
      · simp
    rw [hsum, abs_of_nonneg (tv_nonneg _ _)]
    exact hsmax

end Generic

end StrongDesign

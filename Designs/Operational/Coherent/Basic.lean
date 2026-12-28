import Designs.Operational.Strong
import Results.Definitions.CoherentDesigns

/-!
# Coherent queries: basic facts

* `ctl f G`: the block-diagonal matrix with the block `G (f a)` in the memory state `a`; `oracle` is a special case.
* `CoherentExperiment.sum_prob`, `CoherentExperiment.integrable_prob`: the outcome probabilities form a distribution.
* `CoherentExperiment.successProb_eq`: Bob's success probability in terms of the gains of the outcomes.
* `isCoherentDesign_iff_tv`: a coherent design is a bound on the total variation distance of the outcome distributions.
* `isCoherentDesign_of_gain_le`: it is enough to bound the gain of every set of outcomes.
* `IsCoherentDesign.isStrongDesign`: a coherent design is a strong design with the same error.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-! ## Block-diagonal matrices -/

section Ctl

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The matrix that acts as `G (f a)` on the system when the memory is in the state `a`. -/
def ctl (f : N → Option Query) (G : Option Query → Matrix ι ι ℂ) : Matrix (ι × N) (ι × N) ℂ :=
  Matrix.of fun a b => if a.2 = b.2 then G (f a.2) a.1 b.1 else 0

/-- The matrix that a query of type `o` applies. -/
def optApply (o : Option Query) (U : Matrix ι ι ℂ) : Matrix ι ι ℂ := o.elim 1 fun Q => Q.apply U

omit [Fintype ι] [Fintype N] in
theorem oracle_eq_ctl (f : N → Option Query) (U : Matrix ι ι ℂ) : oracle f U = ctl f fun o => optApply o U := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype N] in
theorem ctl_apply (f : N → Option Query) (G : Option Query → Matrix ι ι ℂ) (i j : ι) (a b : N) :
    ctl f G (i, a) (j, b) = if a = b then G (f a) i j else 0 := rfl

omit [DecidableEq ι] in
theorem ctl_mul (f : N → Option Query) (G H : Option Query → Matrix ι ι ℂ) :
    ctl f G * ctl f H = ctl f fun o => G o * H o := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ctl_apply]
  by_cases h : a = b
  · have hs : ∀ k : ι, ∑ c : N, (if a = c then G (f a) i k else 0) * (if c = b then H (f c) k j else 0) =
        G (f a) i k * H (f a) k j := by
      intro k
      rw [Finset.sum_eq_single a]
      · rw [ite_eq_left (rfl : a = a), ite_eq_left h]
      · intro c _ hc
        rw [ite_eq_right (Ne.symm hc), zero_mul]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rw [ite_eq_left h, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => hs k
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : a = c
    · rw [ite_eq_right (fun h' : c = b => h (hc.trans h')), mul_zero]
    · rw [ite_eq_right hc, zero_mul]

omit [Fintype ι] [Fintype N] in
theorem ctl_one (f : N → Option Query) : ctl f (fun _ => (1 : Matrix ι ι ℂ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [ctl_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : a = b <;> by_cases h' : i = j <;> simp [h, h']

omit [Fintype ι] [DecidableEq ι] [Fintype N] in
theorem ctl_conjTranspose (f : N → Option Query) (G : Option Query → Matrix ι ι ℂ) :
    (ctl f G)ᴴ = ctl f fun o => (G o)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.conjTranspose_apply, ctl_apply, ctl_apply]
  by_cases h : a = b
  · rw [ite_eq_left h.symm, ite_eq_left h, Matrix.conjTranspose_apply, h]
  · rw [ite_eq_right (fun h' : b = a => h h'.symm), ite_eq_right h, star_zero]

theorem ctl_isometry (f : N → Option Query) {G : Option Query → Matrix ι ι ℂ} (hG : ∀ o, (G o)ᴴ * G o = 1) :
    (ctl f G)ᴴ * ctl f G = 1 := by
  have h : (fun o : Option Query => (G o)ᴴ * G o) = fun _ => (1 : Matrix ι ι ℂ) := funext hG
  calc (ctl f G)ᴴ * ctl f G = ctl f fun o => (G o)ᴴ * G o := by rw [ctl_conjTranspose, ctl_mul]
    _ = ctl f fun _ => (1 : Matrix ι ι ℂ) := congrArg (ctl f) h
    _ = 1 := ctl_one f

omit [Fintype ι] [DecidableEq ι] [Fintype N] in
theorem ctl_const (f : N → Option Query) (A : Matrix ι ι ℂ) : ctl f (fun _ => A) = A ⊗ₖ (1 : Matrix N N ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [ctl_apply, kroneckerMap_apply, Matrix.one_apply]
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

omit [Fintype ι] [Fintype N] in
/-- A fixed query type is an uncontrolled query. -/
theorem oracle_some (Q : Query) (U : Matrix ι ι ℂ) :
    oracle (fun _ : N => some Q) U = Q.apply U ⊗ₖ (1 : Matrix N N ℂ) := by
  have h : oracle (fun _ : N => some Q) U = ctl (fun _ : N => some Q) fun _ => Q.apply U := rfl
  rw [h, ctl_const]

theorem optApply_isometry (o : Option Query) (U : UG ι) :
    (optApply o (U : Matrix ι ι ℂ))ᴴ * optApply o (U : Matrix ι ι ℂ) = 1 := by
  cases o with
  | none =>
    show (1 : Matrix ι ι ℂ)ᴴ * (1 : Matrix ι ι ℂ) = 1
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  | some Q =>
    show (Q.apply (U : Matrix ι ι ℂ))ᴴ * Q.apply (U : Matrix ι ι ℂ) = 1
    exact (Unitary.mem_iff.mp (Q.apply_mem_unitary U.2)).1

theorem continuous_optApply (o : Option Query) : Continuous fun U : Matrix ι ι ℂ => optApply o U := by
  cases o with
  | none =>
    show Continuous fun _ : Matrix ι ι ℂ => (1 : Matrix ι ι ℂ)
    exact continuous_const
  | some Q =>
    show Continuous fun U : Matrix ι ι ℂ => Q.apply U
    exact Q.continuous_apply

theorem oracle_isometry (f : N → Option Query) (U : UG ι) :
    (oracle f (U : Matrix ι ι ℂ))ᴴ * oracle f (U : Matrix ι ι ℂ) = 1 := by
  rw [oracle_eq_ctl]
  exact ctl_isometry f fun o => optApply_isometry o U

omit [Fintype N] in
theorem continuous_oracle (f : N → Option Query) : Continuous fun U : Matrix ι ι ℂ => oracle f U := by
  refine continuous_matrix fun p p' => ?_
  show Continuous fun U : Matrix ι ι ℂ => if p.2 = p'.2 then optApply (f p.2) U p.1 p'.1 else 0
  exact Continuous.if_const _ ((continuous_optApply (f p.2)).matrix_elem _ _) continuous_const

end Ctl

/-! ## The outcome distribution -/

namespace CoherentExperiment

theorem run_posSemidef (x : CoherentExperiment ι t) (U : Matrix ι ι ℂ) : (x.run U).PosSemidef :=
  foldl_induction (P := Matrix.PosSemidef)
    (fun _ _ hσ => (posSemidef_sum _ fun _ _ => hσ.mul_mul_conjTranspose_same _).mul_mul_conjTranspose_same _) x.ρ_psd

theorem run_trace (x : CoherentExperiment ι t) (U : UG ι) : (x.run (U : Matrix ι ι ℂ)).trace = 1 := by
  refine foldl_induction (P := fun σ : Matrix (ι × x.Memory) (ι × x.Memory) ℂ => σ.trace = 1) (fun σ k hσ => ?_)
    x.ρ_trace
  have hσ' : σ.trace = 1 := hσ
  show (oracle (x.query k) (U : Matrix ι ι ℂ) * (∑ j, x.K k j * σ * (x.K k j)ᴴ) *
    (oracle (x.query k) (U : Matrix ι ι ℂ))ᴴ).trace = 1
  rw [Matrix.trace_mul_cycle, oracle_isometry, Matrix.one_mul, trace_sum_kraus (x.K_sum k), hσ']

theorem continuous_run (x : CoherentExperiment ι t) : Continuous fun U : Matrix ι ι ℂ => x.run U := by
  refine continuous_foldl (fun k => ?_) continuous_const
  have hA : Continuous fun p : Matrix ι ι ℂ × Matrix (ι × x.Memory) (ι × x.Memory) ℂ => oracle (x.query k) p.1 :=
    (continuous_oracle (x.query k)).comp continuous_fst
  have hK : Continuous fun p : Matrix ι ι ℂ × Matrix (ι × x.Memory) (ι × x.Memory) ℂ =>
      ∑ j, x.K k j * p.2 * (x.K k j)ᴴ :=
    continuous_finsetSum _ fun _ _ => (continuous_const.matrix_mul continuous_snd).matrix_mul continuous_const
  exact (hA.matrix_mul hK).matrix_mul hA.matrix_conjTranspose

/-- The probability of `o` for a fixed black box depends continuously on the black box. -/
theorem continuous_outcome (x : CoherentExperiment ι t) (o : x.Outcome) :
    Continuous fun U : Matrix ι ι ℂ => (x.M o * x.run U).trace.re :=
  Complex.continuous_re.comp (continuous_const.matrix_mul x.continuous_run).matrix_trace

theorem integrable_prob (x : CoherentExperiment ι t) (ν : Measure (UG ι)) [IsFiniteMeasure ν] (o : x.Outcome) :
    Integrable (fun U : UG ι => (x.M o * x.run (U : Matrix ι ι ℂ)).trace.re) ν := by
  have h : Continuous fun U : UG ι => (x.M o * x.run (U : Matrix ι ι ℂ)).trace.re :=
    (x.continuous_outcome o).comp continuous_subtype_val
  exact Rqc.integrable_of_continuous ν h

theorem sum_prob (x : CoherentExperiment ι t) (ν : Measure (UG ι)) [IsProbabilityMeasure ν] :
    ∑ o, x.prob ν o = 1 := by
  have h (U : UG ι) : ∑ o, (x.M o * x.run (U : Matrix ι ι ℂ)).trace.re = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, x.M_sum, Matrix.one_mul, x.run_trace, Complex.one_re]
  simp only [prob]
  rw [← integral_finsetSum _ fun o _ => x.integrable_prob ν o]
  simp [h]

theorem sum_prob_sub (x : CoherentExperiment ι t) (ν : Measure (UG ι)) [IsProbabilityMeasure ν] :
    ∑ o, (x.prob ν o - x.prob (haar ι) o) = 0 := by
  rw [Finset.sum_sub_distrib, sum_prob, sum_prob, sub_self]

/-- Bob is right with probability `1/2` plus half of what the outcomes on which he says "`ν`" gain under `ν`. -/
theorem successProb_eq (x : CoherentExperiment ι t) (ν : Measure (UG ι)) (guess : x.Outcome → Bool) :
    x.successProb ν guess =
      1 / 2 + 1 / 2 * ∑ o, if guess o then x.prob ν o - x.prob (haar ι) o else 0 := by
  have h : ∑ o, (if guess o then x.prob ν o else x.prob (haar ι) o) =
      ∑ o, (x.prob (haar ι) o + if guess o then x.prob ν o - x.prob (haar ι) o else 0) :=
    Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
  rw [successProb, h, Finset.sum_add_distrib, sum_prob, mul_add, mul_one]

/-- No guess beats `1/2 + TV/2`. -/
theorem successProb_le_tv (x : CoherentExperiment ι t) (ν : Measure (UG ι)) [IsProbabilityMeasure ν]
    (guess : x.Outcome → Bool) : x.successProb ν guess ≤ 1 / 2 + tv (x.prob ν) (x.prob (haar ι)) / 2 := by
  have h := sum_ite_le_half_abs _ (x.sum_prob_sub ν) guess
  rw [successProb_eq, tv]
  linarith

/-- The best guess is right with probability exactly `1/2 + TV/2`. -/
theorem exists_successProb_eq_tv (x : CoherentExperiment ι t) (ν : Measure (UG ι)) [IsProbabilityMeasure ν] :
    ∃ guess, x.successProb ν guess = 1 / 2 + tv (x.prob ν) (x.prob (haar ι)) / 2 := by
  refine ⟨fun o => decide (0 ≤ x.prob ν o - x.prob (haar ι) o), ?_⟩
  rw [successProb_eq, sum_ite_nonneg_eq_half_abs _ (x.sum_prob_sub ν), tv]
  ring

end CoherentExperiment

/-! ## Coherent designs -/

variable {ν : Measure (UG ι)} {ε : ℝ}

theorem isCoherentDesign_iff_tv (ν : Measure (UG ι)) [IsProbabilityMeasure ν] (t : ℕ) (ε : ℝ) :
    IsCoherentDesign ν t ε ↔ ∀ x : CoherentExperiment ι t, tv (x.prob ν) (x.prob (haar ι)) ≤ ε := by
  refine ⟨fun h x => ?_, fun h => ⟨inferInstance, fun x guess => ?_⟩⟩
  · obtain ⟨guess, hg⟩ := x.exists_successProb_eq_tv ν
    linarith [h.2 x guess]
  · linarith [x.successProb_le_tv ν guess, h x]

theorem isCoherentDesign_of_gain_le [IsProbabilityMeasure ν]
    (h : ∀ (x : CoherentExperiment ι t) (guess : x.Outcome → Bool),
      ∑ o, (if guess o then x.prob ν o - x.prob (haar ι) o else 0) ≤ ε) : IsCoherentDesign ν t ε := by
  refine ⟨inferInstance, fun x guess => ?_⟩
  have hg := h x guess
  rw [x.successProb_eq]
  linarith

/-- A coherent design with error `ε` is one with every larger error. -/
theorem IsCoherentDesign.mono {ε' : ℝ} (h : IsCoherentDesign ν t ε) (hε : ε ≤ ε') : IsCoherentDesign ν t ε' :=
  ⟨h.1, fun x guess => (h.2 x guess).trans (by linarith only [hε])⟩

theorem CoherentExperiment.prob_nonneg (x : CoherentExperiment ι t) (ν : Measure (UG ι)) (o : x.Outcome) :
    0 ≤ x.prob ν o :=
  integral_nonneg fun U => StrongDesign.re_trace_mul_nonneg (x.M_psd o) (x.run_posSemidef (U : Matrix ι ι ℂ))

/-- Every ensemble is a coherent design with error `1`. -/
theorem isCoherentDesign_of_one_le [IsProbabilityMeasure ν] (hε : 1 ≤ ε) : IsCoherentDesign ν t ε := by
  refine (isCoherentDesign_iff_tv ν t ε).2 fun x => ?_
  have h : ∑ o, |x.prob ν o - x.prob (haar ι) o| ≤ ∑ o, (x.prob ν o + x.prob (haar ι) o) :=
    Finset.sum_le_sum fun o _ => abs_le.2
      ⟨by linarith only [x.prob_nonneg ν o, x.prob_nonneg (haar ι) o],
        by linarith only [x.prob_nonneg ν o, x.prob_nonneg (haar ι) o]⟩
  rw [Finset.sum_add_distrib, x.sum_prob ν, x.sum_prob (haar ι)] at h
  rw [tv]
  linarith only [h, hε]

/-- An ensemble with the averages of the Haar measure is a coherent design with error `0`. -/
theorem isCoherentDesign_of_integral_eq [IsProbabilityMeasure ν]
    (h : ∀ f : Matrix ι ι ℂ → ℝ, Continuous f → ∫ U, f (U : Matrix ι ι ℂ) ∂ν = ∫ U, f (U : Matrix ι ι ℂ) ∂haar ι)
    (hε : 0 ≤ ε) : IsCoherentDesign ν t ε := by
  refine (isCoherentDesign_iff_tv ν t ε).2 fun x => ?_
  have e : x.prob ν = x.prob (haar ι) := funext fun o =>
    h (fun U => (x.M o * x.run U).trace.re) (x.continuous_outcome o)
  have h0 : tv (x.prob (haar ι)) (x.prob (haar ι)) = 0 := by simp [tv]
  rw [e, h0]
  exact hε

/-- An experiment with prescribed query types, as a coherent one. -/
abbrev Experiment.toCoherent (x : ApproxDesign.Experiment ι t) : CoherentExperiment ι t where
  Memory := x.Memory
  Kraus := x.Kraus
  Outcome := x.Outcome
  query k _ := some (x.query k)
  ρ := x.ρ
  ρ_psd := x.ρ_psd
  ρ_trace := x.ρ_trace
  K := x.K
  K_sum := x.K_sum
  M := x.M
  M_psd := x.M_psd
  M_sum := x.M_sum

theorem Experiment.toCoherent_run (x : ApproxDesign.Experiment ι t) (U : Matrix ι ι ℂ) :
    x.toCoherent.run U = x.run U := by
  have h : (fun (σ : Matrix (ι × x.Memory) (ι × x.Memory) ℂ) (k : Fin t) =>
      oracle (fun _ : x.Memory => some (x.query k)) U * (∑ j, x.K k j * σ * (x.K k j)ᴴ) *
        (oracle (fun _ : x.Memory => some (x.query k)) U)ᴴ) =
      fun (σ : Matrix (ι × x.Memory) (ι × x.Memory) ℂ) (k : Fin t) =>
        ((x.query k).apply U ⊗ₖ (1 : Matrix x.Memory x.Memory ℂ)) * (∑ j, x.K k j * σ * (x.K k j)ᴴ) *
          ((x.query k).apply U ⊗ₖ (1 : Matrix x.Memory x.Memory ℂ))ᴴ := by
    funext σ k
    rw [oracle_some]
  exact congrArg (fun F : Matrix (ι × x.Memory) (ι × x.Memory) ℂ → Fin t → Matrix (ι × x.Memory) (ι × x.Memory) ℂ =>
    Fin.foldl t F x.ρ) h

theorem Experiment.toCoherent_prob (x : ApproxDesign.Experiment ι t) (μ : Measure (UG ι)) (o : x.Outcome) :
    x.toCoherent.prob μ o = x.prob μ o := by
  have h : (fun U : UG ι => (x.toCoherent.M o * x.toCoherent.run (U : Matrix ι ι ℂ)).trace.re) =
      fun U : UG ι => (x.M o * x.run (U : Matrix ι ι ℂ)).trace.re :=
    funext fun U => congrArg (fun σ : Matrix (ι × x.Memory) (ι × x.Memory) ℂ => (x.M o * σ).trace.re)
      (x.toCoherent_run (U : Matrix ι ι ℂ))
  exact congrArg (fun F : UG ι → ℝ => ∫ U, F U ∂μ) h

theorem Experiment.toCoherent_successProb (x : ApproxDesign.Experiment ι t) (μ : Measure (UG ι))
    (guess : x.Outcome → Bool) : x.toCoherent.successProb μ guess = x.successProb μ guess := by
  have h : (fun o : x.Outcome => if guess o then x.toCoherent.prob μ o else x.toCoherent.prob (haar ι) o) =
      fun o : x.Outcome => if guess o then x.prob μ o else x.prob (haar ι) o := by
    funext o
    rw [x.toCoherent_prob μ o, x.toCoherent_prob (haar ι) o]
  exact congrArg (fun F : x.Outcome → ℝ => 1 / 2 * ∑ o, F o) h

/-- **A coherent design is a strong design**, with the same error and the same number of queries. -/
theorem IsCoherentDesign.isStrongDesign (h : IsCoherentDesign ν t ε) : IsStrongDesign ν t ε := by
  refine ⟨h.1, fun x guess => ?_⟩
  calc x.successProb ν guess = x.toCoherent.successProb ν guess := (x.toCoherent_successProb ν guess).symm
    _ ≤ 1 / 2 + ε / 2 := h.2 x.toCoherent guess

end ApproxDesign

import Designs.KCopies.Averages.OverlapError
import Designs.KCopies.TwoHalves.Proof
import Designs.Model.RandomEdgeErrors
import Designs.Operational.Coherent.Hybrid
import Designs.Operational.Coherent.LocalInvariance
import Designs.Operational.Coherent.SecondOrder

/-!
# Coherent and strong designs agree up to a factor 2 in the depth

* `coherent_tv_le_of_measure`: the two-block lift for coherent queries and arbitrary laws. If `A` and the inverse of `B` have
  parallel errors at most `η₁` and `η₂`, and the law of `A` is invariant under a global phase, then `B A` has coherent error
  at most `(2t + 1)(√(2η₁) + √(2η₂))`. The proof is that of `StrongKDesign.sErrLe_of_measure`, with
  `coherent_hybrid_tv_le` for `hybrid_tv_le`; the phase is removed from the averages by the invariance of the law of `A`.
* `isCoherentDesign_of_measure`: the same as a statement about the ensemble `B A`.
* `coherent_tv_sq_le_of_measure`, `isCoherentDesign_of_measure_sq`: if the overlap errors (`AOvlLe`) of `A` and of the inverse
  of `B` are at most `η₁` and `η₂` up to the order `2t`, the coherent error is at most three times the square of that bound. A
  parallel error `η` gives overlap error `η`, but the overlap error can be of the order of the square of the parallel error.
* `coherent_tv_le_of_finLaw`: the passage from arbitrary laws to finite ones, common to both.
* `lawAvg_phase`: the law of a circuit with at least one gate is invariant under a global phase.
* `aFwdLe_conjTranspose_of_isStrongDesign`: the inverse of a strong design has small parallel errors.
* `isCoherentDesign_append`: two independent strong designs, one after the other, are a coherent design.
* `coherentDoubling`: the statement `CoherentDoubling`.
-/

open Matrix MeasureTheory Rqc.Cascade
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment
open StrongKDesign

variable {n q t : ℕ}

private theorem integral_congr_fun {X : Type*} [MeasurableSpace X] (m : Measure X) {f g : X → ℝ} (h : ∀ x, f x = g x) :
    ∫ x, f x ∂m = ∫ x, g x ∂m := by
  have e : f = g := funext h
  rw [e]

/-! ## The two-block lift

`P U` is the probability of one outcome when the black box is `U`. It depends on the global phase of `U`. The averages over
the finite laws of the hybrid argument are therefore turned into averages over the true laws one root of unity at a time, and
the invariance of the law of `A` removes the phase.
-/

section Averages

variable {T : Type} [Fintype T] [DecidableEq T] {τ : UG (Reg n q) →* unitaryGroup T ℂ}

private theorem avg_twirl_eq_of_forall {I : Type} [Fintype I] (μ : FinLaw (UG (Reg n q)) I) {m : ℕ} [NeZero m]
    (z : Fin m → UG (Reg n q)) {f : UG (Reg n q) → ℝ} {C : ℝ}
    (h : ∀ j, (μ.avg fun g : UG (Reg n q) => f (z j * g)) = C) : (μ.twirl z).avg f = C := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  rw [FinLaw.avg_twirl]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  field_simp

/-- The average over the second factor, as a function of the first, is a moment function. -/
private theorem avg_mem_moments_left {P : Matrix (Reg n q) (Reg n q) ℂ → ℝ}
    (hL : ∀ C : Matrix (Reg n q) (Reg n q) ℂ,
      (fun g : UG (Reg n q) => (P ((g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * C) : ℂ)) ∈ moments τ)
    {I : Type} [Fintype I] (μ : FinLaw (UG (Reg n q)) I) :
    (fun g₁ : UG (Reg n q) => ((μ.avg fun g₂ : UG (Reg n q) =>
      P ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) : ℝ) : ℂ)) ∈ moments τ := by
  have e : (fun g₁ : UG (Reg n q) => ((μ.avg fun g₂ : UG (Reg n q) =>
      P ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) : ℝ) : ℂ)) =
      ∑ i, (μ.wt i : ℂ) • fun g₁ : UG (Reg n q) =>
        (P ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * (μ.pt i : Matrix (Reg n q) (Reg n q) ℂ)) : ℂ) := by
    funext g₁
    simp [FinLaw.avg, Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hL _)

private theorem conjTranspose_rootU_mul (m : ℕ) [NeZero m] (j₁ j₂ : Fin m) (V W : UG (Reg n q)) :
    ((rootU m j₁ * star V : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)ᴴ *
        ((rootU m j₂ * W : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) =
      (V : Matrix (Reg n q) (Reg n q) ℂ) *
        ((star (rootPhase m j₁) * rootPhase m j₂) • (W : Matrix (Reg n q) (Reg n q) ℂ)) := by
  have hV : ((star V : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)ᴴ = (V : Matrix (Reg n q) (Reg n q) ℂ) :=
    conjTranspose_conjTranspose (V : Matrix (Reg n q) (Reg n q) ℂ)
  calc ((rootU m j₁ * star V : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)ᴴ *
        ((rootU m j₂ * W : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)
      = (star (rootPhase m j₁) • (V : Matrix (Reg n q) (Reg n q) ℂ)) *
          (rootPhase m j₂ • (W : Matrix (Reg n q) (Reg n q) ℂ)) := by
        rw [coe_rootU_mul, coe_rootU_mul, conjTranspose_smul, hV]
    _ = star (rootPhase m j₁) • rootPhase m j₂ •
          ((V : Matrix (Reg n q) (Reg n q) ℂ) * (W : Matrix (Reg n q) (Reg n q) ℂ)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul]
    _ = (star (rootPhase m j₁) * rootPhase m j₂) •
          ((V : Matrix (Reg n q) (Reg n q) ℂ) * (W : Matrix (Reg n q) (Reg n q) ℂ)) := smul_smul _ _ _
    _ = _ := (Matrix.mul_smul _ _ _).symm

private theorem star_mul_self_of_phases {a b : ℂ} (ha : star a * a = 1) (hb : star b * b = 1) :
    star (star a * b) * (star a * b) = 1 := by
  calc star (star a * b) * (star a * b) = (star a * a) * (star b * b) := by
        rw [star_mul', star_star]
        ring
    _ = 1 := by rw [ha, hb, one_mul]

/-- **The real side.** The average over the twirled finite laws of `B†` and `A` is the average over the laws of `B` and
`A`. -/
private theorem avg_avg_twirl_eq_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m₁ : Measure X)
    (m₂ : Measure Y) [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] {A : X → UG (Reg n q)} {B : Y → UG (Reg n q)}
    (hA : Measurable A) (hB : Measurable B)
    (hphase : ∀ ζ : ℂ, star ζ * ζ = 1 → ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f →
      ∫ x, f (ζ • (A x : Matrix (Reg n q) (Reg n q) ℂ)) ∂m₁ = ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁)
    {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂] {μ₁ : FinLaw (UG (Reg n q)) I₁} {μ₂ : FinLaw (UG (Reg n q)) I₂}
    (hμ₁ : ∀ f ∈ moments τ, μ₁.avg f = ∫ y, f (star (B y)) ∂m₂) (hμ₂ : ∀ f ∈ moments τ, μ₂.avg f = ∫ x, f (A x) ∂m₁)
    {P : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hP : Continuous P)
    (hL : ∀ C : Matrix (Reg n q) (Reg n q) ℂ,
      (fun g : UG (Reg n q) => (P ((g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * C) : ℂ)) ∈ moments τ)
    (hR : ∀ C : Matrix (Reg n q) (Reg n q) ℂ,
      (fun g : UG (Reg n q) => (P (C * (g : Matrix (Reg n q) (Reg n q) ℂ)) : ℂ)) ∈ moments τ)
    (m : ℕ) [NeZero m] :
    ((μ₁.twirl (rootU m)).avg fun g₁ : UG (Reg n q) => (μ₂.twirl (rootU m)).avg fun g₂ : UG (Reg n q) =>
        P ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)) =
      ∫ p, P ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (A p.1 : Matrix (Reg n q) (Reg n q) ℂ)) ∂m₁.prod m₂ := by
  -- `P` is continuous on the compact space of pairs of unitaries, hence bounded
  have hk : Continuous fun g : UG (Reg n q) × UG (Reg n q) =>
      P ((g.2 : Matrix (Reg n q) (Reg n q) ℂ) * (g.1 : Matrix (Reg n q) (Reg n q) ℂ)) :=
    hP.comp ((continuous_subtype_val.comp continuous_snd).matrix_mul (continuous_subtype_val.comp continuous_fst))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  have hint : Integrable (fun p : X × Y =>
      P ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (A p.1 : Matrix (Reg n q) (Reg n q) ℂ))) (m₁.prod m₂) :=
    Integrable.of_bound (hk.measurable.comp (hA.prodMap hB)).aestronglyMeasurable C
      (.of_forall fun p => hC (A p.1, B p.2) trivial)
  -- the inner average, for a fixed value of the first factor
  have hin (j₁ : Fin m) (y : Y) : ((μ₂.twirl (rootU m)).avg fun g₂ : UG (Reg n q) =>
      P (((rootU m j₁ * star (B y) : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)) =
      ∫ x, P ((B y : Matrix (Reg n q) (Reg n q) ℂ) * (A x : Matrix (Reg n q) (Reg n q) ℂ)) ∂m₁ := by
    refine avg_twirl_eq_of_forall μ₂ (rootU m) fun j₂ => ?_
    have hmem := comp_mul_left_mem_moments (rootU m j₂)
      (hR ((rootU m j₁ * star (B y) : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)ᴴ)
    have h1 := avg_real_eq hμ₂ (f := fun g : UG (Reg n q) =>
      P (((rootU m j₁ * star (B y) : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)ᴴ *
        ((rootU m j₂ * g : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ))) hmem
    have h2 : ∫ x, P (((rootU m j₁ * star (B y) : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)ᴴ *
        ((rootU m j₂ * A x : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)) ∂m₁ =
        ∫ x, P ((B y : Matrix (Reg n q) (Reg n q) ℂ) *
          ((star (rootPhase m j₁) * rootPhase m j₂) • (A x : Matrix (Reg n q) (Reg n q) ℂ))) ∂m₁ :=
      integral_congr_fun m₁ fun x => congrArg P (conjTranspose_rootU_mul m j₁ j₂ (B y) (A x))
    have hc : Continuous fun M : Matrix (Reg n q) (Reg n q) ℂ => P ((B y : Matrix (Reg n q) (Reg n q) ℂ) * M) :=
      hP.comp (continuous_const.matrix_mul continuous_id)
    have h3 := hphase (star (rootPhase m j₁) * rootPhase m j₂)
      (star_mul_self_of_phases (star_rootPhase_mul_self m j₁) (star_rootPhase_mul_self m j₂))
      (fun M : Matrix (Reg n q) (Reg n q) ℂ => P ((B y : Matrix (Reg n q) (Reg n q) ℂ) * M)) hc
    exact h1.trans (h2.trans h3)
  rw [integral_prod_symm _ hint]
  refine avg_twirl_eq_of_forall μ₁ (rootU m) fun j₁ => ?_
  have hmem := comp_mul_left_mem_moments (rootU m j₁) (avg_mem_moments_left hL (μ₂.twirl (rootU m)))
  have h1 := avg_real_eq hμ₁ (f := fun g₁ : UG (Reg n q) => (μ₂.twirl (rootU m)).avg fun g₂ : UG (Reg n q) =>
    P (((rootU m j₁ * g₁ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)) hmem
  exact h1.trans (integral_congr_fun m₂ fun y => hin j₁ y)

/-- **The ideal side.** The average over the twirled finite laws of Haar is the Haar average. -/
private theorem avg_avg_twirl_haar {J : Type} [Fintype J] {ν : FinLaw (UG (Reg n q)) J}
    (hν : ∀ f ∈ moments τ, ν.avg f = ∫ U : UG (Reg n q), f U ∂haar (Reg n q)) {P : Matrix (Reg n q) (Reg n q) ℂ → ℝ}
    (hR : ∀ C : Matrix (Reg n q) (Reg n q) ℂ,
      (fun g : UG (Reg n q) => (P (C * (g : Matrix (Reg n q) (Reg n q) ℂ)) : ℂ)) ∈ moments τ)
    (m : ℕ) [NeZero m] :
    ((ν.twirl (rootU m)).avg fun g₁ : UG (Reg n q) => (ν.twirl (rootU m)).avg fun g₂ : UG (Reg n q) =>
        P ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)) =
      ∫ U : UG (Reg n q), P (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) := by
  have hin (g₁ : UG (Reg n q)) : ((ν.twirl (rootU m)).avg fun g₂ : UG (Reg n q) =>
      P ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)) =
      ∫ U : UG (Reg n q), P (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) := by
    refine avg_twirl_eq_of_forall ν (rootU m) fun j => ?_
    have hmem := comp_mul_left_mem_moments (rootU m j) (hR (g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ)
    have h1 := avg_real_eq (c := fun U : UG (Reg n q) => U) hν (f := fun g : UG (Reg n q) =>
      P ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ *
        ((rootU m j * g : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ))) hmem
    have e (U : UG (Reg n q)) : (g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ *
        ((rootU m j * U : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) =
        ((star g₁ * rootU m j : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) * (U : Matrix (Reg n q) (Reg n q) ℂ) *
          ((1 : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) := by
      have hs : ((star g₁ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) = (g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ := rfl
      rw [OneMemClass.coe_one, Matrix.mul_one, coe_mul_UG, coe_mul_UG, hs, Matrix.mul_assoc]
    have h2 : ∫ U : UG (Reg n q), P (((star g₁ * rootU m j : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) *
        (U : Matrix (Reg n q) (Reg n q) ℂ) * ((1 : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) =
        ∫ U : UG (Reg n q), P (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) :=
      haarLaw_mul (n := n) (q := q) P (star g₁ * rootU m j) 1
    exact h1.trans ((integral_congr_fun (haar (Reg n q)) fun U => congrArg P (e U)).trans h2)
  simp only [hin, FinLaw.avg_const]

end Averages

section Sectors

variable {T : Type} [Fintype T] [DecidableEq T] {τ : UG (Reg n q) →* unitaryGroup T ℂ} {k p p' : ℕ} {W : Type} [Fintype W]
  [DecidableEq W]

/-- A finite law with the moments of the ensemble `a` has the same averaged output state on a pure input. -/
private theorem isAvgState_sectorState (hτ : CarriesDeg τ k) (hpp : p + p' ≤ k) {a : Avg n q} {I : Type} [Fintype I]
    {μ : FinLaw (UG (Reg n q)) I}
    (hμ : ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ,
      (fun g : UG (Reg n q) => (f (g : Matrix (Reg n q) (Reg n q) ℂ) : ℂ)) ∈ moments τ →
        (μ.avg fun g : UG (Reg n q) => f (g : Matrix (Reg n q) (Reg n q) ℂ)) = a f)
    (v : PReg n q p p' × W → ℂ) : IsAvgState a p p' (vecMulVec v (star v)) (sectorState μ v) := by
  refine ⟨posSemidef_sectorState μ v, fun M _ => ?_⟩
  rw [trace_mul_sectorState]
  exact hμ (fun U : Matrix (Reg n q) (Reg n q) ℂ => (M * ((parRep p p' U ⊗ₖ (1 : Matrix W W ℂ)) * vecMulVec v (star v) *
    (parRep p p' U ⊗ₖ (1 : Matrix W W ℂ))ᴴ)).trace.re) (re_trace_mem_moments hτ hpp M (vecMulVec v (star v)))

/-- The overlap error of an ensemble bounds that of a finite law with the same moments, on every unit vector. -/
private theorem ovlClose_sectorState {a : Avg n q} {η : ℝ} (h : ParOvlLe a p p' η) (hτ : CarriesDeg τ k)
    (hpp : p + p' ≤ k) {I J : Type} [Fintype I] [Fintype J] {μ : FinLaw (UG (Reg n q)) I} {ν : FinLaw (UG (Reg n q)) J}
    (hμ : ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ,
      (fun g : UG (Reg n q) => (f (g : Matrix (Reg n q) (Reg n q) ℂ) : ℂ)) ∈ moments τ →
        (μ.avg fun g : UG (Reg n q) => f (g : Matrix (Reg n q) (Reg n q) ℂ)) = a f)
    (hν : ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ,
      (fun g : UG (Reg n q) => (f (g : Matrix (Reg n q) (Reg n q) ℂ) : ℂ)) ∈ moments τ →
        (ν.avg fun g : UG (Reg n q) => f (g : Matrix (Reg n q) (Reg n q) ℂ)) = haarLaw (n := n) (q := q) f)
    (v : PReg n q p p' × W → ℂ) (hv : vecNormSq v = 1) : OvlClose (sectorState μ v) (sectorState ν v) η := by
  have htr : (vecMulVec v (star v)).trace = 1 := by
    rw [trace_vecMulVec, dotProduct_comm, star_dotProduct_self, hv, Complex.ofReal_one]
  obtain ⟨X, Y, hX, hY, hXY⟩ := h W (vecMulVec v (star v)) (posSemidef_vecMulVec_self_star v) htr
  rw [isAvgState_unique hX (isAvgState_sectorState hτ hpp hμ v),
    isAvgState_unique hY (isAvgState_sectorState hτ hpp hν v)] at hXY
  exact hXY

end Sectors

/-- **From laws to finite laws.** Let `B` and `A` have overlap errors at most `η₂` (inverse of `B`) and `η₁` up to the order
`k ≥ t`. A bound `C` for the experiment `x` that holds for all finite laws on the unitary group with the corresponding overlap
bounds holds for the laws of `B` and `A`. Only here is the invariance under a global phase used: an experiment with
prescribed types never sees a phase. -/
theorem coherent_tv_le_of_finLaw {k : ℕ} (ht : t ≤ k) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m₁ : Measure X) (m₂ : Measure Y) [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] (A : X → UG (Reg n q))
    (B : Y → UG (Reg n q)) (hA : Measurable A) (hB : Measurable B)
    (hphase : ∀ ζ : ℂ, star ζ * ζ = 1 → ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f →
      ∫ x, f (ζ • (A x : Matrix (Reg n q) (Reg n q) ℂ)) ∂m₁ = ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁)
    {η₁ η₂ : ℝ} (h₁ : AOvlLe (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁) k η₁)
    (h₂ : AOvlLe (fun f => ∫ y, f (B y : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂m₂) k η₂)
    (x : CoherentExperiment (Reg n q) t) {C : ℝ}
    (H : ∀ {T : Type} [Fintype T] [DecidableEq T] {τ : UG (Reg n q) →* unitaryGroup T ℂ}, CarriesDeg τ k →
      ∀ {I₁ I₂ J : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J] [DecidableEq J]
        {μ₁ : FinLaw (UG (Reg n q)) I₁} {μ₂ : FinLaw (UG (Reg n q)) I₂} {ν : FinLaw (UG (Reg n q)) J}, LeftInv τ ν →
        OverlapBound τ μ₁ ν η₂ → OverlapBound τ μ₂ ν η₁ →
        tv (fun o => μ₁.avg fun g₁ : UG (Reg n q) => μ₂.avg fun g₂ : UG (Reg n q) =>
              (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re)
          (fun o => ν.avg fun g₁ : UG (Reg n q) => ν.avg fun g₂ : UG (Reg n q) =>
              (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re) ≤ C) :
    tv (fun o => ∫ p, (x.M o * x.run ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) *
          (A p.1 : Matrix (Reg n q) (Reg n q) ℂ))).trace.re ∂m₁.prod m₂) (x.prob (haar (Reg n q))) ≤ C := by
  rcases isEmpty_or_nonempty (Reg n q) with hE | hNE
  · -- an empty register has no input state of trace one
    exfalso
    have : IsEmpty (Reg n q × x.Memory) := ⟨fun p => hE.false p.1⟩
    have h := x.ρ_trace
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at h
    exact zero_ne_one h
  classical
  let τ := chargeRep (n := n) (q := q) k
  have hτ : CarriesDeg τ k := carriesDeg_chargeRep_of_nonempty k
  have hτc : Continuous fun g => (τ g : Matrix (ChargeReg n q k) (ChargeReg n q k) ℂ) := continuous_chargeRep k
  -- finite laws: `μ₂` for `A`, `μ₁` for the inverse of `B`, `ν` for Haar
  obtain ⟨I₂, _, μ₂, hμ₂⟩ := exists_finLaw_moments hτc m₁ A hA.aemeasurable
  have hcB : Measurable fun y : Y => star (B y) := continuous_star.measurable.comp hB
  obtain ⟨I₁, _, μ₁, hμ₁⟩ := exists_finLaw_moments hτc m₂ (fun y : Y => star (B y)) hcB.aemeasurable
  obtain ⟨J, _, ν, hν⟩ := exists_finLaw_moments hτc (haar (Reg n q)) id aemeasurable_id
  -- Haar invariance on the moments
  have hνinv : LeftInv τ ν := fun h f hf => by
    rw [hν _ (comp_mul_left_mem_moments h hf), hν f hf]
    exact integral_mul_left_eq_self (fun x => f x) h
  have hνinv' : LeftInv τ (ν.twirl (rootU (2 * k + 1))) := fun h f hf => by
    rw [FinLaw.avg_twirl, FinLaw.avg_twirl]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 := hνinv (h * rootU (2 * k + 1) j) f hf
    have e2 := hνinv (rootU (2 * k + 1) j) f hf
    simp only [mul_assoc] at e1
    rw [e1, e2]
  have hsum : ∀ a' b' : ℕ, a' ≠ b' → a' ≤ 2 * k → b' ≤ 2 * k →
      ∑ j, rootPhase (2 * k + 1) j ^ a' * star (rootPhase (2 * k + 1) j) ^ b' = 0 :=
    fun a' b' hab ha hb => rootPhase_sum_eq_zero hab (by omega) (by omega)
  -- overlap bounds of the twirled finite laws
  have hT₂ : OverlapBound τ (μ₂.twirl (rootU (2 * k + 1))) (ν.twirl (rootU (2 * k + 1))) η₁ :=
    overlapBound_twirl μ₂ ν (fun p p' hpp W _ _ v hv => ovlClose_sectorState (h₁ p p' hpp) hτ hpp
      (fun _ hf => avg_real_eq hμ₂ hf) (fun _ hf => avg_real_eq hν hf) v hv) _ _ (coe_rootU _) hsum
  have hT₁ : OverlapBound τ (μ₁.twirl (rootU (2 * k + 1))) (ν.twirl (rootU (2 * k + 1))) η₂ :=
    overlapBound_twirl μ₁ ν (fun p p' hpp W _ _ v hv => ovlClose_sectorState (h₂ p p' hpp) hτ hpp
      (fun _ hf => avg_real_eq hμ₁ hf) (fun _ hf => avg_real_eq hν hf) v hv) _ _ (coe_rootU _) hsum
  have hh := H hτ hνinv' hT₁ hT₂
  have hreal (o : x.Outcome) :
      ((μ₁.twirl (rootU (2 * k + 1))).avg fun g₁ : UG (Reg n q) =>
        (μ₂.twirl (rootU (2 * k + 1))).avg fun g₂ : UG (Reg n q) =>
          (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re) =
      ∫ p, (x.M o * x.run ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) *
        (A p.1 : Matrix (Reg n q) (Reg n q) ℂ))).trace.re ∂m₁.prod m₂ :=
    avg_avg_twirl_eq_integral (τ := τ) m₁ m₂ hA hB hphase hμ₁ hμ₂
      (P := fun U : Matrix (Reg n q) (Reg n q) ℂ => (x.M o * x.run U).trace.re) (x.continuous_outcome o)
      (fun C => outcome_mem_moments_left hτ ht x o C) (fun C => outcome_mem_moments_right hτ ht x o C) (2 * k + 1)
  have hideal (o : x.Outcome) :
      ((ν.twirl (rootU (2 * k + 1))).avg fun g₁ : UG (Reg n q) =>
        (ν.twirl (rootU (2 * k + 1))).avg fun g₂ : UG (Reg n q) =>
          (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re) = x.prob (haar (Reg n q)) o :=
    avg_avg_twirl_haar (τ := τ) hν
      (P := fun U : Matrix (Reg n q) (Reg n q) ℂ => (x.M o * x.run U).trace.re)
      (fun C => outcome_mem_moments_right hτ ht x o C) (2 * k + 1)
  have e1 : (fun o => ∫ p, (x.M o * x.run ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) *
        (A p.1 : Matrix (Reg n q) (Reg n q) ℂ))).trace.re ∂m₁.prod m₂) =
      fun o => (μ₁.twirl (rootU (2 * k + 1))).avg fun g₁ : UG (Reg n q) =>
        (μ₂.twirl (rootU (2 * k + 1))).avg fun g₂ : UG (Reg n q) =>
          (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re :=
    funext fun o => (hreal o).symm
  have e2 : x.prob (haar (Reg n q)) =
      fun o => (ν.twirl (rootU (2 * k + 1))).avg fun g₁ : UG (Reg n q) =>
        (ν.twirl (rootU (2 * k + 1))).avg fun g₂ : UG (Reg n q) =>
          (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re :=
    funext fun o => (hideal o).symm
  rw [e1, e2]
  exact hh

/-- **The two-block lift for coherent queries.** `StrongKDesign.sErrLe_of_measure` with coherent queries. -/
theorem coherent_tv_le_of_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m₁ : Measure X) (m₂ : Measure Y)
    [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] (A : X → UG (Reg n q)) (B : Y → UG (Reg n q))
    (hA : Measurable A) (hB : Measurable B)
    (hphase : ∀ ζ : ℂ, star ζ * ζ = 1 → ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f →
      ∫ x, f (ζ • (A x : Matrix (Reg n q) (Reg n q) ℂ)) ∂m₁ = ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁)
    {η₁ η₂ : ℝ} (h₁ : AFwdLe (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁) t η₁)
    (h₂ : AFwdLe (fun f => ∫ y, f (B y : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂m₂) t η₂)
    (x : CoherentExperiment (Reg n q) t) :
    tv (fun o => ∫ p, (x.M o * x.run ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) *
          (A p.1 : Matrix (Reg n q) (Reg n q) ℂ))).trace.re ∂m₁.prod m₂) (x.prob (haar (Reg n q))) ≤
      (2 * t + 1) * (√(2 * η₁) + √(2 * η₂)) := by
  have h₁' : AOvlLe (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁) t η₁ :=
    fun p p' hpp => parOvlLe_of_parErrLe m₁ A hA (h₁ p p' hpp)
  have h₂' : AOvlLe (fun f => ∫ y, f (B y : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂m₂) t η₂ :=
    fun p p' hpp => parOvlLe_of_parErrLe m₂ (fun y => star (B y)) (continuous_star.measurable.comp hB) (h₂ p p' hpp)
  refine coherent_tv_le_of_finLaw le_rfl m₁ m₂ A B hA hB hphase h₁' h₂' x fun hτ => fun hν hT₁ hT₂ => ?_
  rw [add_comm (√(2 * η₁))]
  exact coherent_hybrid_tv_le hτ hν hT₁ hT₂ le_rfl x

/-- **The two-block lift with an error of second order.** With overlap errors at the order `2t` instead of parallel errors at the
order `t`, the bound of `coherent_tv_le_of_measure` is replaced by three times its square. -/
theorem coherent_tv_sq_le_of_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m₁ : Measure X) (m₂ : Measure Y)
    [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] (A : X → UG (Reg n q)) (B : Y → UG (Reg n q))
    (hA : Measurable A) (hB : Measurable B)
    (hphase : ∀ ζ : ℂ, star ζ * ζ = 1 → ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f →
      ∫ x, f (ζ • (A x : Matrix (Reg n q) (Reg n q) ℂ)) ∂m₁ = ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁)
    {η₁ η₂ : ℝ} (h₁ : AOvlLe (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁) (2 * t) η₁)
    (h₂ : AOvlLe (fun f => ∫ y, f (B y : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂m₂) (2 * t) η₂)
    (x : CoherentExperiment (Reg n q) t) :
    tv (fun o => ∫ p, (x.M o * x.run ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) *
          (A p.1 : Matrix (Reg n q) (Reg n q) ℂ))).trace.re ∂m₁.prod m₂) (x.prob (haar (Reg n q))) ≤
      3 * ((2 * t + 1) * (√(2 * η₁) + √(2 * η₂))) ^ 2 := by
  refine coherent_tv_le_of_finLaw (by omega : t ≤ 2 * t) m₁ m₂ A B hA hB hphase h₁ h₂ x fun hτ => fun hν hT₁ hT₂ => ?_
  rw [add_comm (√(2 * η₁))]
  exact coherent_hybrid_tv_sq_le hτ hν hT₁ hT₂ le_rfl x

/-! ## The inverse of a strong design -/

/-- The letter exchange `U ↔ U†`, `Uᵀ ↔ Ū`: `(flipQ Q)(U†) = Q(U)`. -/
private def flipQ : Query → Query
  | .fwd => .adj
  | .trans => .conj
  | .adj => .fwd
  | .conj => .trans

private theorem flipQ_flipQ (Q : Query) : flipQ (flipQ Q) = Q := by
  cases Q <;> rfl

private theorem flipQ_apply {ι : Type*} (Q : Query) (U : Matrix ι ι ℂ) : (flipQ Q).apply Uᴴ = Q.apply U := by
  cases Q <;> ext i j <;> simp [flipQ, Query.apply]

/-- The word with every letter exchanged. -/
private def flipW {r : ℕ} (w : Word r) : Word r := fun j => flipQ (w j)

private theorem flipW_apply {r : ℕ} (w : Word r) (j : Fin r) : flipW w j = flipQ (w j) := rfl

private theorem flipW_flipW {r : ℕ} (w : Word r) : flipW (flipW w) = w :=
  funext fun j => flipQ_flipQ (w j)

private theorem kProb_flipW {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω] {r : ℕ} (w : Word r)
    (c : KComb n q r α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) :
    kProb (flipW w) c Uᴴ o = kProb w c U o := by
  have h : kOutput (flipW w) c Uᴴ = kOutput w c U := by
    simp only [kOutput, queryStep, flipW_apply, flipQ_apply]
  simp only [kProb, h]

/-- The Haar law is invariant under `U ↦ U†`. -/
private theorem haarLaw_conjTranspose (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    haarLaw (fun U => f Uᴴ) = haarLaw f := by
  unfold haarLaw
  exact integral_inv_eq_self (fun U : UG (Reg n q) => f (U : Matrix (Reg n q) (Reg n q) ℂ)) (haar (Reg n q))

/-- If every experiment on `w` has error at most `ε` for `μ`, then every experiment on `flipW w` has error at most `ε` for
the law of `U†`, `U ∼ μ`. -/
private theorem wordErrLe_flip {μ : Avg n q} {r : ℕ} {w : Word r} {ε : ℝ} (h : WordErrLe μ w ε) :
    WordErrLe (fun f => μ fun U => f Uᴴ) (flipW w) ε := by
  intro α κ Ω _ _ _ _ _ c
  have h1 : ∀ o, (fun U => kProb (flipW w) c Uᴴ o) = fun U => kProb w c U o :=
    fun o => funext fun U => kProb_flipW w c U o
  have h2 : ∀ o, haarLaw (n := n) (q := q) (fun U => kProb (flipW w) c U o) = haarLaw (fun U => kProb w c U o) :=
    fun o => (haarLaw_conjTranspose (fun U => kProb (flipW w) c U o)).symm.trans (congrArg haarLaw (h1 o))
  show tv (fun o => μ fun U => kProb (flipW w) c Uᴴ o) (fun o => haarLaw fun U => kProb (flipW w) c U o) ≤ ε
  simp only [h1, h2]
  exact h α κ Ω c

/-- **The two-block lift as a statement about an ensemble.** `ν` is the law of `B y · A x` with independent `x ∼ m₁`,
`y ∼ m₂`. -/
theorem isCoherentDesign_of_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m₁ : Measure X} {m₂ : Measure Y}
    [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] {A : X → UG (Reg n q)} {B : Y → UG (Reg n q)}
    (hA : Measurable A) (hB : Measurable B)
    (hphase : ∀ ζ : ℂ, star ζ * ζ = 1 → ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f →
      ∫ x, f (ζ • (A x : Matrix (Reg n q) (Reg n q) ℂ)) ∂m₁ = ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁)
    {η₁ η₂ : ℝ} (h₁ : AFwdLe (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁) t η₁)
    (h₂ : AFwdLe (fun f => ∫ y, f (B y : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂m₂) t η₂)
    {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν]
    (hν : ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f → ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν =
      ∫ p, f ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (A p.1 : Matrix (Reg n q) (Reg n q) ℂ)) ∂m₁.prod m₂) :
    IsCoherentDesign ν t ((2 * t + 1) * (√(2 * η₁) + √(2 * η₂))) := by
  refine (isCoherentDesign_iff_tv ν t _).2 fun x => ?_
  have e : x.prob ν = fun o => ∫ p, (x.M o * x.run ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) *
      (A p.1 : Matrix (Reg n q) (Reg n q) ℂ))).trace.re ∂m₁.prod m₂ :=
    funext fun o => hν (fun U => (x.M o * x.run U).trace.re) (x.continuous_outcome o)
  rw [e]
  exact coherent_tv_le_of_measure m₁ m₂ A B hA hB hphase h₁ h₂ x

/-- **The two-block lift with an error of second order**, as a statement about an ensemble. `ν` is the law of `B y · A x` with
independent `x ∼ m₁`, `y ∼ m₂`. -/
theorem isCoherentDesign_of_measure_sq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m₁ : Measure X} {m₂ : Measure Y}
    [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] {A : X → UG (Reg n q)} {B : Y → UG (Reg n q)}
    (hA : Measurable A) (hB : Measurable B)
    (hphase : ∀ ζ : ℂ, star ζ * ζ = 1 → ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f →
      ∫ x, f (ζ • (A x : Matrix (Reg n q) (Reg n q) ℂ)) ∂m₁ = ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁)
    {η₁ η₂ : ℝ} (h₁ : AOvlLe (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁) (2 * t) η₁)
    (h₂ : AOvlLe (fun f => ∫ y, f (B y : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂m₂) (2 * t) η₂)
    {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν]
    (hν : ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f → ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν =
      ∫ p, f ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (A p.1 : Matrix (Reg n q) (Reg n q) ℂ)) ∂m₁.prod m₂) :
    IsCoherentDesign ν t (3 * ((2 * t + 1) * (√(2 * η₁) + √(2 * η₂))) ^ 2) := by
  refine (isCoherentDesign_iff_tv ν t _).2 fun x => ?_
  have e : x.prob ν = fun o => ∫ p, (x.M o * x.run ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) *
      (A p.1 : Matrix (Reg n q) (Reg n q) ℂ))).trace.re ∂m₁.prod m₂ :=
    funext fun o => hν (fun U => (x.M o * x.run U).trace.re) (x.continuous_outcome o)
  rw [e]
  exact coherent_tv_sq_le_of_measure m₁ m₂ A B hA hB hphase h₁ h₂ x

/-- The inverse of a strong design has parallel errors at most `ε`. -/
theorem aFwdLe_conjTranspose_of_isStrongDesign [Nonempty (Reg n q)] {ν : Measure (UG (Reg n q))} {ε : ℝ}
    (h : IsStrongDesign ν t ε) : AFwdLe (fun f => ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂ν) t ε := by
  have := h.1
  have hs : SErrLe (measureLaw ν) t ε := (isStrongDesign_iff_sErrLe ν t ε).1 h
  have hs' : SErrLe (fun f => ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂ν) t ε := by
    intro r hr w
    have hw : WordErrLe (fun f => measureLaw ν fun U => f Uᴴ) (flipW (flipW w)) ε := wordErrLe_flip (hs r hr (flipW w))
    rw [flipW_flipW] at hw
    exact hw
  exact aFwdLe_of_sErrLe hs'

/-! ## Global phases of a circuit -/

private theorem embedGate_smul (e : Edge n) (ζ : ℂ) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    (embedGate e (ζ • u) : Matrix (Reg n q) (Reg n q) ℂ) = ζ • embedGate e u := by
  ext x y
  have h1 : embedGate e (ζ • u) x y =
      if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k then ζ * u (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) else 0 := rfl
  have h2 : (ζ • (embedGate e u : Matrix (Reg n q) (Reg n q) ℂ)) x y =
      ζ * (if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k then u (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) else 0) := rfl
  rw [h1, h2]
  by_cases H : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k
  · rw [ite_eq_left H, ite_eq_left H]
  · rw [ite_eq_right H, ite_eq_right H, mul_zero]

/-- A phase on the first gate is a phase on the circuit. -/
private theorem circuit_phase_mul {L : ℕ} (S : Fin (L + 1) → Edge n) {ζ : ℂ} (hζ : star ζ * ζ = 1)
    (g : Fin (L + 1) → UG (Fin q × Fin q)) :
    circuit S ((Fin.cons (phaseU (Fin q × Fin q) ζ hζ) (1 : Fin L → UG (Fin q × Fin q)) :
      Fin (L + 1) → UG (Fin q × Fin q)) * g) = ζ • circuit S g := by
  have h0 : ((Fin.cons (phaseU (Fin q × Fin q) ζ hζ) (1 : Fin L → UG (Fin q × Fin q)) :
      Fin (L + 1) → UG (Fin q × Fin q)) * g) 0 = phaseU (Fin q × Fin q) ζ hζ * g 0 := by
    simp only [Pi.mul_apply, Fin.cons_zero]
  have h1 : (fun i : Fin L => ((Fin.cons (phaseU (Fin q × Fin q) ζ hζ) (1 : Fin L → UG (Fin q × Fin q)) :
      Fin (L + 1) → UG (Fin q × Fin q)) * g) i.succ) = fun i : Fin L => g i.succ := by
    funext i
    simp only [Pi.mul_apply, Fin.cons_succ, Pi.one_apply, one_mul]
  have h2 : ((phaseU (Fin q × Fin q) ζ hζ * g 0 : UG (Fin q × Fin q)) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) =
      ζ • (g 0 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) := by
    have h3 : ((phaseU (Fin q × Fin q) ζ hζ * g 0 : UG (Fin q × Fin q)) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) =
        (ζ • (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) * (g 0 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) := rfl
    rw [h3, Matrix.smul_mul, Matrix.one_mul]
  refine (circuit_succ_first S _).trans ?_
  rw [h0, h1, h2, embedGate_smul, Matrix.mul_smul, ← circuit_succ_first S g]

private theorem integral_circuit_phase_succ {L : ℕ} (S : Fin (L + 1) → Edge n) {ζ : ℂ} (hζ : star ζ * ζ = 1)
    (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    ∫ g, f (ζ • circuit S g) ∂gateMeasure q (L + 1) = ∫ g, f (circuit S g) ∂gateMeasure q (L + 1) := by
  have h := integral_mul_left_eq_self (μ := gateMeasure q (L + 1))
    (fun g : Fin (L + 1) → UG (Fin q × Fin q) => f (circuit S g))
    (Fin.cons (phaseU (Fin q × Fin q) ζ hζ) (1 : Fin L → UG (Fin q × Fin q)) : Fin (L + 1) → UG (Fin q × Fin q))
  exact (integral_congr_fun (gateMeasure q (L + 1)) fun g => congrArg f (circuit_phase_mul S hζ g).symm).trans h

/-- The law of a circuit with at least one gate is invariant under a global phase. -/
theorem lawAvg_phase {L : ℕ} (hL : 0 < L) (S : Fin L → Edge n) {ζ : ℂ} (hζ : star ζ * ζ = 1)
    (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) : lawAvg (q := q) S (fun U => f (ζ • U)) = lawAvg (q := q) S f := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  exact integral_circuit_phase_succ S hζ f

/-- `lawAvg_phase` for a list of gates. -/
theorem integral_circuit_phase (l : List (Edge n)) (hl : l ≠ []) {ζ : ℂ} (hζ : star ζ * ζ = 1)
    (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    ∫ g, f (ζ • circuit l.get g) ∂gateMeasure q l.length = ∫ g, f (circuit l.get g) ∂gateMeasure q l.length := by
  cases l with
  | nil => exact absurd rfl hl
  | cons e l' => exact integral_circuit_phase_succ (L := l'.length) (e :: l').get hζ f

theorem integral_scheduleLaw_phase (X : RandomSchedule n) (hX : ∀ ω, X.prob ω ≠ 0 → X.sched ω ≠ []) {ζ : ℂ}
    (hζ : star ζ * ζ = 1) {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    ∫ U, f (ζ • (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂scheduleLaw q X =
      ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂scheduleLaw q X := by
  have hc : Continuous fun M : Matrix (Reg n q) (Reg n q) ℂ => f (ζ • M) := hf.comp (continuous_id.const_smul ζ)
  have h1 := integral_scheduleLaw (q := q) X hc
  have h2 := integral_scheduleLaw (q := q) X hf
  refine h1.trans (Eq.trans (Finset.sum_congr rfl fun ω _ => ?_) h2.symm)
  by_cases h0 : X.prob ω = 0
  · rw [h0, zero_mul, zero_mul]
  · exact congrArg (fun r : ℝ => X.prob ω * r) (integral_circuit_phase (X.sched ω) (hX ω h0) hζ f)

/-! ## Two circuits in a row -/

/-- `integral_scheduleLaw` for a continuous function on the unitary group. -/
private theorem integral_scheduleLaw_unitary (X : RandomSchedule n) {G : UG (Reg n q) → ℝ} (hG : Continuous G) :
    ∫ U, G U ∂scheduleLaw q X =
      ∑ ω, X.prob ω * ∫ g, G (circuitUnitary (X.sched ω).get g) ∂gateMeasure q (X.sched ω).length := by
  have hint : ∀ ω, Integrable G (circuitLaw q (X.sched ω).get) := fun ω => Rqc.integrable_of_continuous _ hG
  rw [scheduleLaw, integral_finsetSum_measure fun ω _ => (hint ω).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (X.prob_nonneg ω), smul_eq_mul, circuitLaw_eq_map,
    integral_map (continuous_circuitUnitary (q := q) (X.sched ω).get).measurable.aemeasurable hG.aestronglyMeasurable]

/-- The circuit of `l₁ ++ l₂` is the circuit of `l₂` after an independent circuit of `l₁`. -/
private theorem lawAvg_get_append (l₁ l₂ : List (Edge n)) (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    lawAvg (q := q) (l₁ ++ l₂).get f = ∫ p, f (circuit l₂.get p.2 * circuit l₁.get p.1)
      ∂(gateMeasure q l₁.length).prod (gateMeasure q l₂.length) := by
  have h : List.ofFn (cat l₁.get l₂.get) = l₁ ++ l₂ := by
    rw [List.ofFn_fin_append, List.ofFn_get, List.ofFn_get]
  rw [← h, lawAvg_get_ofFn, lawAvg_cat]

/-- For fixed first circuit `l`, the average over `Y` and the gates of `l`. -/
private theorem integral_integral_scheduleLaw (l : List (Edge n)) (Y : RandomSchedule n)
    {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    ∫ g, ∫ V, f ((V : Matrix (Reg n q) (Reg n q) ℂ) * circuit l.get g) ∂scheduleLaw q Y ∂gateMeasure q l.length =
      ∑ ω, Y.prob ω * ∫ p, f (circuit (Y.sched ω).get p.2 * circuit l.get p.1)
        ∂(gateMeasure q l.length).prod (gateMeasure q (Y.sched ω).length) := by
  have inner : ∀ g : Fin l.length → UG (Fin q × Fin q),
      ∫ V, f ((V : Matrix (Reg n q) (Reg n q) ℂ) * circuit l.get g) ∂scheduleLaw q Y =
        ∑ ω, Y.prob ω * ∫ h, f (circuit (Y.sched ω).get h * circuit l.get g) ∂gateMeasure q (Y.sched ω).length := by
    intro g
    have hc : Continuous fun M : Matrix (Reg n q) (Reg n q) ℂ => f (M * circuit l.get g) :=
      hf.comp (continuous_id.matrix_mul continuous_const)
    exact integral_scheduleLaw (q := q) Y hc
  have hG : ∀ ω, Integrable (fun p : (Fin l.length → UG (Fin q × Fin q)) ×
      (Fin (Y.sched ω).length → UG (Fin q × Fin q)) => f (circuit (Y.sched ω).get p.2 * circuit l.get p.1))
      ((gateMeasure q l.length).prod (gateMeasure q (Y.sched ω).length)) := fun ω =>
    Rqc.integrable_of_continuous _ (hf.comp (((continuous_circuit (Y.sched ω).get).comp continuous_snd).matrix_mul
      ((continuous_circuit l.get).comp continuous_fst)))
  calc ∫ g, ∫ V, f ((V : Matrix (Reg n q) (Reg n q) ℂ) * circuit l.get g) ∂scheduleLaw q Y ∂gateMeasure q l.length
      = ∫ g, (∑ ω, Y.prob ω * ∫ h, f (circuit (Y.sched ω).get h * circuit l.get g) ∂gateMeasure q (Y.sched ω).length)
          ∂gateMeasure q l.length := integral_congr_fun (gateMeasure q l.length) inner
    _ = ∑ ω, ∫ g, (Y.prob ω * ∫ h, f (circuit (Y.sched ω).get h * circuit l.get g) ∂gateMeasure q (Y.sched ω).length)
          ∂gateMeasure q l.length := integral_finsetSum _ fun ω _ => (hG ω).integral_prod_left.const_mul _
    _ = ∑ ω, Y.prob ω * ∫ p, f (circuit (Y.sched ω).get p.2 * circuit l.get p.1)
          ∂(gateMeasure q l.length).prod (gateMeasure q (Y.sched ω).length) :=
        Finset.sum_congr rfl fun ω _ => by
          rw [integral_const_mul]
          exact congrArg (fun r : ℝ => Y.prob ω * r) (integral_prod _ (hG ω)).symm

/-- `X` followed by an independent `Y` is the product of the two circuits. -/
theorem integral_scheduleLaw_append (X Y : RandomSchedule n) {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂scheduleLaw q (X.append Y) =
      ∫ p : UG (Reg n q) × UG (Reg n q), f ((p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (p.1 : Matrix (Reg n q) (Reg n q) ℂ))
        ∂(scheduleLaw q X).prod (scheduleLaw q Y) := by
  have hF : Continuous fun p : UG (Reg n q) × UG (Reg n q) =>
      f ((p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (p.1 : Matrix (Reg n q) (Reg n q) ℂ)) :=
    hf.comp ((continuous_subtype_val.comp continuous_snd).matrix_mul (continuous_subtype_val.comp continuous_fst))
  have hH : Continuous fun U : UG (Reg n q) =>
      ∫ V : UG (Reg n q), f ((V : Matrix (Reg n q) (Reg n q) ℂ) * (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂scheduleLaw q Y := by
    have h := continuous_parametric_integral_of_continuous (μ := scheduleLaw q Y)
      (f := fun U V : UG (Reg n q) => f ((V : Matrix (Reg n q) (Reg n q) ℂ) * (U : Matrix (Reg n q) (Reg n q) ℂ)))
      (by exact hF) isCompact_univ
    simp only [Measure.restrict_univ] at h
    exact h
  have h1 : ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂scheduleLaw q (X.append Y) =
      ∑ ω : X.Ω × Y.Ω, X.prob ω.1 * Y.prob ω.2 * lawAvg (q := q) (X.sched ω.1 ++ Y.sched ω.2).get f :=
    integral_scheduleLaw (q := q) (X.append Y) hf
  have h2 : ∑ ω : X.Ω × Y.Ω, X.prob ω.1 * Y.prob ω.2 * lawAvg (q := q) (X.sched ω.1 ++ Y.sched ω.2).get f =
      ∑ ω₁, ∑ ω₂, X.prob ω₁ * Y.prob ω₂ * lawAvg (q := q) (X.sched ω₁ ++ Y.sched ω₂).get f :=
    Fintype.sum_prod_type _
  have h3 : ∀ ω₁, X.prob ω₁ * ∫ g, ∫ V, f ((V : Matrix (Reg n q) (Reg n q) ℂ) * circuit (X.sched ω₁).get g)
        ∂scheduleLaw q Y ∂gateMeasure q (X.sched ω₁).length =
      ∑ ω₂, X.prob ω₁ * Y.prob ω₂ * lawAvg (q := q) (X.sched ω₁ ++ Y.sched ω₂).get f := by
    intro ω₁
    rw [integral_integral_scheduleLaw (X.sched ω₁) Y hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    rw [lawAvg_get_append, mul_assoc]
  have h4 : ∫ p : UG (Reg n q) × UG (Reg n q),
        f ((p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (p.1 : Matrix (Reg n q) (Reg n q) ℂ))
        ∂(scheduleLaw q X).prod (scheduleLaw q Y) =
      ∫ U : UG (Reg n q), ∫ V : UG (Reg n q),
        f ((V : Matrix (Reg n q) (Reg n q) ℂ) * (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂scheduleLaw q Y ∂scheduleLaw q X :=
    integral_prod _ (Rqc.integrable_of_continuous _ hF)
  have h5 : ∫ U : UG (Reg n q), ∫ V : UG (Reg n q),
        f ((V : Matrix (Reg n q) (Reg n q) ℂ) * (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂scheduleLaw q Y ∂scheduleLaw q X =
      ∑ ω₁, X.prob ω₁ * ∫ g, ∫ V, f ((V : Matrix (Reg n q) (Reg n q) ℂ) * circuit (X.sched ω₁).get g)
        ∂scheduleLaw q Y ∂gateMeasure q (X.sched ω₁).length :=
    integral_scheduleLaw_unitary X hH
  exact h1.trans (h2.trans ((Finset.sum_congr rfl fun ω₁ _ => (h3 ω₁).symm).trans (h4.trans h5).symm))

/-- **Two strong designs in a row are a coherent design**, for the same number of queries. -/
theorem isCoherentDesign_append (X Y : RandomSchedule n) (hX : ∀ ω, X.prob ω ≠ 0 → X.sched ω ≠ []) {ε₁ ε₂ : ℝ}
    (h₁ : IsStrongDesign (scheduleLaw q X) t ε₁) (h₂ : IsStrongDesign (scheduleLaw q Y) t ε₂) :
    IsCoherentDesign (scheduleLaw q (X.append Y)) t ((2 * t + 1) * (√(2 * ε₁) + √(2 * ε₂))) := by
  refine (isCoherentDesign_iff_tv (scheduleLaw q (X.append Y)) t _).2 fun x => ?_
  rcases isEmpty_or_nonempty (Reg n q) with hE | hNE
  · -- an empty register has no input state of trace one
    exfalso
    have : IsEmpty (Reg n q × x.Memory) := ⟨fun p => hE.false p.1⟩
    have h := x.ρ_trace
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at h
    exact zero_ne_one h
  have hs₁ : SErrLe (measureLaw (scheduleLaw q X)) t ε₁ := (isStrongDesign_iff_sErrLe (scheduleLaw q X) t ε₁).1 h₁
  have ha₁ : AFwdLe (fun f => ∫ U : UG (Reg n q), f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂scheduleLaw q X) t ε₁ :=
    aFwdLe_of_sErrLe hs₁
  have ha₂ : AFwdLe (fun f => ∫ U : UG (Reg n q), f (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂scheduleLaw q Y) t ε₂ :=
    aFwdLe_conjTranspose_of_isStrongDesign h₂
  have h := coherent_tv_le_of_measure (scheduleLaw q X) (scheduleLaw q Y) (fun U : UG (Reg n q) => U)
    (fun U : UG (Reg n q) => U) measurable_id measurable_id
    (fun ζ hζ f hf => integral_scheduleLaw_phase X hX hζ hf) ha₁ ha₂ x
  have e : x.prob (scheduleLaw q (X.append Y)) = fun o => ∫ p : UG (Reg n q) × UG (Reg n q),
      (x.M o * x.run ((p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (p.1 : Matrix (Reg n q) (Reg n q) ℂ))).trace.re
        ∂(scheduleLaw q X).prod (scheduleLaw q Y) :=
    funext fun o => integral_scheduleLaw_append X Y (x.continuous_outcome o)
  rw [e]
  exact h

private theorem sqrt_error {d ε : ℝ} (hd : 0 < d) (hε : 0 ≤ ε) : √(2 * (ε ^ 2 / (8 * d ^ 2))) = ε / (2 * d) := by
  have h : 2 * (ε ^ 2 / (8 * d ^ 2)) = (ε / (2 * d)) ^ 2 := by
    ring
  rw [h]
  exact Real.sqrt_sq (by positivity)

private theorem mul_half_add_half {d ε : ℝ} (hd : 0 < d) : d * (ε / (2 * d) + ε / (2 * d)) = ε := by
  have hd' : d ≠ 0 := hd.ne'
  calc d * (ε / (2 * d) + ε / (2 * d)) = ε * (d * d⁻¹) := by
        ring
    _ = ε := by rw [mul_inv_cancel₀ hd', mul_one]

/-- **Coherent and strong designs agree up to a factor 2 in the depth.** -/
theorem coherentDoubling : CoherentDoubling := by
  intro n q t X ε hε hX
  refine ⟨fun h => h.isStrongDesign, fun h => ?_⟩
  have hc := isCoherentDesign_append X X hX h h
  have ht : (0 : ℝ) < 2 * t + 1 := by positivity
  rw [sqrt_error ht hε, mul_half_add_half ht] at hc
  exact hc

end ApproxDesign

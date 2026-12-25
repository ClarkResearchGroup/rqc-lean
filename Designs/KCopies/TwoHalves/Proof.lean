import Designs.KCopies.TwoHalves.ChargeSectors
import Designs.KCopies.TwoHalves.Hybrid
import Designs.Model.ErrorStatement
import Designs.Model.Segments
import Results.Strong.Additive.HigherMoments.Criteria
import RqcLean.Channel.Cascade.FiniteLaw
import RqcLean.Channel.Cascade.Phases

/-!
# The two-block lift: proof

`sErrLe_of_measure`: the two-block lift for any two laws. `A x` with `x ∼ m₁` fires first, then `B y` with `y ∼ m₂`;
the product is `B y · A x = g₁ᴴ g₂` with the two factors `g₁ = (B y)†` and `g₂ = A x`. The proof replaces the laws
of `g₁`, `g₂` and Haar by finite laws with the same moments of `τ = chargeRep k` (`Rqc.Cascade.exists_finLaw_moments`),
twirls the three finite laws by the `(2k + 1)`-th roots of unity (`rootU`), and applies `hybrid_tv_le`. A fixed-word
experiment does not see a global phase (`kProb_smul`), so the twirl changes neither side, and the finite averages of
`kProb` equal the true ones because `kProb` is a moment function in each factor. `A` and `B` need only be measurable:
`kProb` is continuous on the compact group, hence bounded and integrable for every law.

`cascadeLift` is the case `A = circU S`, `B = circU T` with i.i.d. Haar gates (`lawAvg_cat`); the inverse law of `T`
is `lawInvAvg T`.

Sources: `two-factor-cascade-strong-designs.pdf` (22 Dec 2026), Theorem 4.4; Anthropic note 000117, "Two weak make
one strong, against quantum queries" (github.com/anthropics/crypto-notes, MIT / CC0), Theorem 4.2, whose use of a
finite cubature for both factors and for Haar (`TwoWeak/Background/Cubature.lean`) is adapted.

## Main results

* `sErrLe_of_measure`: if the law of `A` and the inverse law of `B` have parallel errors at most `η₁` and `η₂` in
  every sector `p + p' ≤ k`, then `B y · A x` has strong `k`-error at most `(2k + 1)(√(2η₁) + √(2η₂))`.
* `cascadeLift`: the statement `CascadeLift` of `Results/Strong/Additive/HigherMoments/Criteria.lean`.
* `kProb_smul`: `kProb w c (ζ • U) = kProb w c U` for `|ζ| = 1`.
-/

open Matrix MeasureTheory Rqc.Cascade
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Phases on the register -/

/-- The phase `exp(2πi j/m)` as a unitary on the register. -/
def rootU (m : ℕ) [NeZero m] (j : Fin m) : UG (Reg n q) :=
  ⟨rootPhase m j • 1, by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, mul_comm, star_rootPhase_mul_self, one_smul]⟩

theorem coe_rootU (m : ℕ) [NeZero m] (j : Fin m) :
    (rootU (n := n) (q := q) m j : Matrix (Reg n q) (Reg n q) ℂ) = rootPhase m j • 1 := rfl

theorem coe_rootU_mul (m : ℕ) [NeZero m] (j : Fin m) (g : UG (Reg n q)) :
    ((rootU m j * g : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) = rootPhase m j • (g : Matrix (Reg n q) (Reg n q) ℂ) := by
  rw [coe_mul_UG, coe_rootU, Matrix.smul_mul, Matrix.one_mul]

/-! ## A global phase is invisible -/

section Phase

variable {α κ Ω : Type} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]

theorem Query.apply_smul_phase {ι : Type} (Q : Query) {ζ : ℂ} (hζ : star ζ * ζ = 1) (U : Matrix ι ι ℂ) :
    ∃ d : ℂ, star d * d = 1 ∧ Q.apply (ζ • U) = d • Q.apply U := by
  have hζ' : star (star ζ) * star ζ = 1 := by rw [star_star, mul_comm, hζ]
  cases Q
  · exact ⟨ζ, hζ, rfl⟩
  · exact ⟨ζ, hζ, transpose_smul _ _⟩
  · exact ⟨star ζ, hζ', conjTranspose_smul _ _⟩
  · refine ⟨star ζ, hζ', ?_⟩
    ext i j
    simp [Query.apply]

theorem queryStep_smul (Q : Query) {ζ : ℂ} (hζ : star ζ * ζ = 1) (U : Matrix (Reg n q) (Reg n q) ℂ)
    (K : κ → Matrix (Reg n q × α) (Reg n q × α) ℂ) (X : Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    queryStep Q (ζ • U) K X = queryStep Q U K X := by
  obtain ⟨d, hd, e⟩ := Query.apply_smul_phase Q hζ U
  unfold queryStep
  rw [e]
  simp only [smul_kronecker, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hd, one_smul]

/-- **A global phase is invisible** to a fixed-word experiment. -/
theorem kProb_smul {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) {ζ : ℂ} (hζ : star ζ * ζ = 1)
    (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) : kProb w c (ζ • U) o = kProb w c U o := by
  unfold kProb kOutput
  simp only [queryStep_smul _ hζ]

/-- The rootPhase twirl of both factors does not change the outcome distribution. -/
theorem avg_twirl_kProb {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂] (μ₁ : FinLaw (UG (Reg n q)) I₁)
    (μ₂ : FinLaw (UG (Reg n q)) I₂) (m : ℕ) [NeZero m] {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) (o : Ω) :
    ((μ₁.twirl (rootU m)).avg fun g₁ : UG (Reg n q) => (μ₂.twirl (rootU m)).avg fun g₂ : UG (Reg n q) =>
        kProb w c ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o) =
      μ₁.avg fun g₁ : UG (Reg n q) => μ₂.avg fun g₂ : UG (Reg n q) =>
        kProb w c ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o := by
  have hin (g₁ : UG (Reg n q)) : ((μ₂.twirl (rootU m)).avg fun g₂ : UG (Reg n q) =>
      kProb w c ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o) =
      μ₂.avg fun g₂ : UG (Reg n q) => kProb w c ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o :=
    FinLaw.avg_twirl_of_inv μ₂ _ _ fun j g₂ => by
      rw [coe_rootU_mul, Matrix.mul_smul, kProb_smul w c (star_rootPhase_mul_self m j)]
  simp only [hin]
  refine FinLaw.avg_twirl_of_inv μ₁ _ _ fun j g₁ => ?_
  have hj : star (star (rootPhase m j)) * star (rootPhase m j) = 1 := by
    rw [star_star, mul_comm, star_rootPhase_mul_self]
  simp only [coe_rootU_mul, conjTranspose_smul, Matrix.smul_mul, kProb_smul w c hj]

end Phase

/-! ## Moment functions of the experiments -/

section MomentsExp

variable {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k : ℕ}

theorem trace_mul_conjTranspose_eq {X : Type} [Fintype X] (P B : Matrix X X ℂ) :
    (P * Bᴴ).trace = ∑ x, ∑ y, star (B x y) * P x y := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Outcome probabilities of a parallel test of a sector `p + p' ≤ k` are moment functions. -/
theorem parProb_mem_moments (hτ : CarriesDeg τ k) {p p' : ℕ} (hpp : p + p' ≤ k) {α Ω : Type} [Fintype α]
    [DecidableEq α] [Fintype Ω] (t : ParTest n q p p' α Ω) (o : Ω) :
    (fun g : UG (Reg n q) => (parProb t (g : Matrix (Reg n q) (Reg n q) ℂ) o : ℂ)) ∈ moments τ := by
  let A : UG (Reg n q) → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
    fun g => parRep p p' (g : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ)
  have hA : LinFam (degSpan n q p p') A :=
    LinFam.kronecker_one (P := fun g : UG (Reg n q) => parRep p p' (g : Matrix (Reg n q) (Reg n q) ℂ))
      fun x y => Submodule.subset_span ⟨(x, y), rfl⟩
  have hP : LinFam (degSpan n q p p') fun g => t.M o * A g * t.ρ := (hA.mul_left _).mul_right _
  have e : (fun g : UG (Reg n q) => (t.M o * (A g * t.ρ * (A g)ᴴ)).trace) =
      ∑ x, ∑ y, fun g : UG (Reg n q) => star (A g x y) * (t.M o * A g * t.ρ) x y := by
    funext g
    rw [show t.M o * (A g * t.ρ * (A g)ᴴ) = t.M o * A g * t.ρ * (A g)ᴴ by simp only [Matrix.mul_assoc],
      trace_mul_conjTranspose_eq]
    simp only [Finset.sum_apply]
  have hmem : (fun g : UG (Reg n q) => (t.M o * (A g * t.ρ * (A g)ᴴ)).trace) ∈ moments τ := by
    rw [e]
    exact Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
      star_mul_mem_moments (hτ _ _ hpp (hA x y)) (hτ _ _ hpp (hP x y))
  exact re_mem_moments hmem

/-- The average over the second factor, as a function of the first, is a moment function. -/
theorem avg_kProb_mem_moments_left (hτ : CarriesDeg τ k) {r : ℕ} (hr : r ≤ k) (w : Word r) {α κ Ω : Type}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω] (c : KComb n q r α κ Ω) (o : Ω) {I : Type} [Fintype I]
    (μ : FinLaw (UG (Reg n q)) I) :
    (fun g₁ : UG (Reg n q) => ((μ.avg fun g₂ : UG (Reg n q) =>
      kProb w c ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o : ℝ) : ℂ)) ∈ moments τ := by
  have e : (fun g₁ : UG (Reg n q) => ((μ.avg fun g₂ : UG (Reg n q) =>
      kProb w c ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o : ℝ) : ℂ)) =
      ∑ i, (μ.wt i : ℂ) • fun g₁ : UG (Reg n q) =>
        (kProb w c ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * (μ.pt i : Matrix (Reg n q) (Reg n q) ℂ)) o : ℂ) := by
    funext g₁
    simp [FinLaw.avg, Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (kProb_mem_moments_left hτ hr w c o _)

end MomentsExp

/-! ## The proof -/

/-- **The two-block lift for arbitrary laws.** `A x` with `x ∼ m₁` fires first, then `B y` with `y ∼ m₂`. If the law
of `A` and the inverse law of `B` have parallel errors at most `η₁` and `η₂` in every sector `p + p' ≤ k`, then the
product `B y · A x` has strong `k`-error at most `(2k + 1)(√(2η₁) + √(2η₂))`. -/
theorem sErrLe_of_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m₁ : Measure X) (m₂ : Measure Y)
    [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] (A : X → UG (Reg n q)) (B : Y → UG (Reg n q))
    (hA : Measurable A) (hB : Measurable B) {k : ℕ} {η₁ η₂ : ℝ}
    (h₁ : AFwdLe (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m₁) k η₁)
    (h₂ : AFwdLe (fun f => ∫ y, f (B y : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂m₂) k η₂) :
    SErrLe (fun f => ∫ p, f ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (A p.1 : Matrix (Reg n q) (Reg n q) ℂ))
        ∂m₁.prod m₂) k
      ((2 * k + 1) * (√(2 * η₁) + √(2 * η₂))) := by
  intro r hr w α κ Ω _ _ _ _ _ c
  rcases isEmpty_or_nonempty (Reg n q) with hE | hNE
  · -- an empty register has no input state of trace one
    exfalso
    have : IsEmpty (Reg n q × α) := ⟨fun p => hE.false p.1⟩
    have h := c.ρ_trace
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at h
    exact zero_ne_one h
  classical
  let τ := chargeRep (n := n) (q := q) k
  have hτ : CarriesDeg τ k := carriesDeg_chargeRep_of_nonempty k
  have hτc : Continuous fun g => (τ g : Matrix (ChargeReg n q k) (ChargeReg n q k) ℂ) := continuous_chargeRep k
  -- finite laws: `μ₂` for `A`, `μ₁` for the inverse of `B`, `ν` for Haar
  obtain ⟨I₂, _, μ₂, hμ₂⟩ := exists_finLaw_moments hτc m₁ A hA.aemeasurable
  let cB : Y → UG (Reg n q) := fun y => star (B y)
  have hcB : Measurable cB := continuous_star.measurable.comp hB
  obtain ⟨I₁, _, μ₁, hμ₁⟩ := exists_finLaw_moments hτc m₂ cB hcB.aemeasurable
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
  -- test bounds of the twirled finite laws
  have hT₂ : TestBound τ (μ₂.twirl (rootU (2 * k + 1))) (ν.twirl (rootU (2 * k + 1))) η₁ := by
    refine testBound_twirl μ₂ ν (fun p p' hpp α' Ω' _ _ _ t => ?_) _ _ (coe_rootU _) hsum
    have e1 : (fun o => μ₂.avg fun U : UG (Reg n q) => parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) o) =
        fun o => ∫ x, parProb t (A x : Matrix (Reg n q) (Reg n q) ℂ) o ∂m₁ :=
      funext fun o => avg_real_eq hμ₂ (parProb_mem_moments hτ hpp t o)
    have e2 : (fun o => ν.avg fun U : UG (Reg n q) => parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) o) =
        fun o => haarLaw (n := n) (q := q) fun U => parProb t U o :=
      funext fun o => avg_real_eq hν (parProb_mem_moments hτ hpp t o)
    rw [e1, e2]
    exact h₁ p p' hpp α' Ω' t
  have hT₁ : TestBound τ (μ₁.twirl (rootU (2 * k + 1))) (ν.twirl (rootU (2 * k + 1))) η₂ := by
    refine testBound_twirl μ₁ ν (fun p p' hpp α' Ω' _ _ _ t => ?_) _ _ (coe_rootU _) hsum
    have e1 : (fun o => μ₁.avg fun U : UG (Reg n q) => parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) o) =
        fun o => ∫ y, parProb t (B y : Matrix (Reg n q) (Reg n q) ℂ)ᴴ o ∂m₂ :=
      funext fun o => avg_real_eq hμ₁ (parProb_mem_moments hτ hpp t o)
    have e2 : (fun o => ν.avg fun U : UG (Reg n q) => parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) o) =
        fun o => haarLaw (n := n) (q := q) fun U => parProb t U o :=
      funext fun o => avg_real_eq hν (parProb_mem_moments hτ hpp t o)
    rw [e1, e2]
    exact h₂ p p' hpp α' Ω' t
  have hh := hybrid_tv_le hτ hνinv' hT₁ hT₂ hr w c
  -- the real side
  have hreal (o : Ω) :
      ∫ p, kProb w c ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (A p.1 : Matrix (Reg n q) (Reg n q) ℂ)) o ∂m₁.prod m₂ =
      ((μ₁.twirl (rootU (2 * k + 1))).avg fun g₁ : UG (Reg n q) =>
        (μ₂.twirl (rootU (2 * k + 1))).avg fun g₂ : UG (Reg n q) =>
          kProb w c ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o) := by
    -- `kProb` is continuous on the compact space of pairs of unitaries, hence bounded
    have hk : Continuous fun g : UG (Reg n q) × UG (Reg n q) =>
        kProb w c ((g.2 : Matrix (Reg n q) (Reg n q) ℂ) * g.1) o :=
      continuous_kProb w c ((continuous_subtype_val.comp continuous_snd).matrix_mul
        (continuous_subtype_val.comp continuous_fst)) o
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
    have hint : Integrable (fun p : X × Y =>
        kProb w c ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (A p.1 : Matrix (Reg n q) (Reg n q) ℂ)) o) (m₁.prod m₂) :=
      Integrable.of_bound (hk.measurable.comp (hA.prodMap hB)).aestronglyMeasurable C
        (.of_forall fun p => hC (A p.1, B p.2) trivial)
    rw [avg_twirl_kProb, avg_real_eq hμ₁ (avg_kProb_mem_moments_left hτ hr w c o μ₂), integral_prod_symm _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [avg_real_eq hμ₂ (kProb_mem_moments_right hτ hr w c o _)]
    have hy : ((cB y : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)ᴴ = B y :=
      conjTranspose_conjTranspose (B y : Matrix (Reg n q) (Reg n q) ℂ)
    simp only [hy]
  -- the ideal side
  have hideal (o : Ω) : haarLaw (n := n) (q := q) (fun U => kProb w c U o) =
      ((ν.twirl (rootU (2 * k + 1))).avg fun g₁ : UG (Reg n q) =>
        (ν.twirl (rootU (2 * k + 1))).avg fun g₂ : UG (Reg n q) =>
          kProb w c ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o) := by
    rw [avg_twirl_kProb]
    have hin (g₁ : UG (Reg n q)) : (ν.avg fun g₂ : UG (Reg n q) =>
        kProb w c ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o) = haarLaw (fun U => kProb w c U o) := by
      rw [avg_real_eq hν (kProb_mem_moments_right hτ hr w c o _)]
      have h := haarLaw_mul (n := n) (q := q) (fun U => kProb w c U o) (star g₁) 1
      simp only [OneMemClass.coe_one, Matrix.mul_one] at h
      exact h
    simp only [hin, FinLaw.avg_const]
  show tv (fun o => ∫ p, kProb w c ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (A p.1 : Matrix (Reg n q) (Reg n q) ℂ)) o
      ∂m₁.prod m₂)
    (fun o => haarLaw (n := n) (q := q) fun U => kProb w c U o) ≤ _
  rw [show (fun o => ∫ p, kProb w c ((B p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (A p.1 : Matrix (Reg n q) (Reg n q) ℂ)) o
      ∂m₁.prod m₂) = _ from funext hreal,
    show (fun o => haarLaw (n := n) (q := q) fun U => kProb w c U o) = _ from funext hideal]
  refine hh.trans ?_
  rw [add_comm (√(2 * η₂))]
  have hrk : (r : ℝ) ≤ k := by exact_mod_cast hr
  exact mul_le_mul_of_nonneg_right (by linarith only [hrk]) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **The two-block lift** (`CascadeLift`): `sErrLe_of_measure` for the gate measures of `S` and `T`. -/
theorem cascadeLift : CascadeLift := by
  intro n q k a b S T η₁ η₂ h₁ h₂ r hr w α κ Ω _ _ _ _ _ c
  have h := sErrLe_of_measure (gateMeasure q a) (gateMeasure q b) (circU (q := q) S) (circU (q := q) T)
    (continuous_circU S).measurable (continuous_circU T).measurable h₁ h₂ r hr w α κ Ω c
  have e : (fun o => lawAvg (q := q) (cat S T) fun U => kProb w c U o) =
      fun o => ∫ p, kProb w c
        ((circU (q := q) T p.2 : Matrix (Reg n q) (Reg n q) ℂ) * (circU (q := q) S p.1 : Matrix (Reg n q) (Reg n q) ℂ)) o
        ∂(gateMeasure q a).prod (gateMeasure q b) :=
    funext fun o => lawAvg_cat S T _
  unfold wordErr at h ⊢
  rw [e]
  exact h

end StrongKDesign

end

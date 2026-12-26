import Designs.LowerBounds.RelativeMixed.Statement
import Designs.Model.RandomSchedule
import Designs.Model.TwoQueries.CircuitTwirl
import Designs.TwoCopies.Criteria.MixedLower

/-!
# Relative error with one forward and one conjugate query forces order `n` gates across every cut: proofs

The statements are in `Statement.lean`.

The test: for a Pauli string `s` supported in `A`, the weight of `Uᴴ P_s U` on the nonidentity strings supported in `A`
is a sum of squared moduli of linear functions of `U ⊗ Ū`. The hypothesis `SecRelUpper μ 1 1 C` therefore bounds its
average by `C` times the Haar average. The Haar average is `(Q^|A| − 1)/(Q^n − 1)`. For a fixed list of gates the average
weight is at least `(Q+1)^(−t_A)`: the string evolves by the chain `gateKernel`, and a gate across `A` keeps the string in the
set with probability at least `1/(Q+1)`.

## Main results

* `mixedCutBound`, `mixedFixedBound`, `mixedRandomBound`, `mixedIidBound`: the four statements.
-/

open Matrix MeasureTheory Finset
open scoped ComplexOrder

noncomputable section

open StrongDesign StrongDesign.MixedLower

namespace StrongKDesign

/-! ## The Choi matrix in the sector `(1, 1)` -/

/-- Row or column index of the Choi matrix: an output and an input basis label of `U ⊗ Ū`. -/
abbrev MixedIdx (n q : ℕ) := PReg n q 1 1 × PReg n q 1 1

/-- The Choi matrix of `Y ↦ 𝔼_μ R(U) Y R(U)ᴴ` with `R(U) = U ⊗ Ū`: the entry at `(k, l)` is
`𝔼_μ [R(U)_k · conj (R(U)_l)]`. It is `secChoi 1 1 (cAvg μ)` by definition. -/
def mixedChoi {n q : ℕ} (μ : Avg n q) : Matrix (MixedIdx n q) (MixedIdx n q) ℂ :=
  Matrix.of fun k l => cAvg μ fun U => parRep 1 1 U k.1 k.2 * star (parRep 1 1 U l.1 l.2)

end StrongKDesign

namespace StrongKDesign.RelativeMixed

variable {n q : ℕ}

/-! ## The linear functional -/

/-- A sum over the labels of `U ⊗ Ū` is a sum over the label of `U` and the label of `Ū`. -/
theorem sum_preg (g : Reg n q → Reg n q → ℂ) : ∑ x : PReg n q 1 1, g (x.1 0) (x.2 0) = ∑ a, ∑ b, g a b := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Reg n q)) _ _ fun a => ?_
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Reg n q)) _ _ fun b => rfl

/-- The coefficients of the linear functional `U ↦ tr(Mᴴ Uᴴ P U)` of `U ⊗ Ū`. -/
def coeff (M P : Matrix (Reg n q) (Reg n q) ℂ) (k : MixedIdx n q) : ℂ :=
  star (M (k.2.2 0) (k.2.1 0)) * P (k.1.2 0) (k.1.1 0)

theorem sum_coeff (M P U : Matrix (Reg n q) (Reg n q) ℂ) :
    ∑ k : MixedIdx n q, coeff M P k * parRep 1 1 U k.1 k.2 = (Mᴴ * (Uᴴ * P * U)).trace := by
  have hrep : ∀ x y : PReg n q 1 1, parRep 1 1 U x y = U (x.1 0) (y.1 0) * star (U (x.2 0) (y.2 0)) := by
    intro x y
    simp [parRep]
  rw [Fintype.sum_prod_type]
  simp only [coeff, hrep]
  have h1 : ∀ x : PReg n q 1 1,
      ∑ y : PReg n q 1 1, star (M (y.2 0) (y.1 0)) * P (x.2 0) (x.1 0) *
          (U (x.1 0) (y.1 0) * star (U (x.2 0) (y.2 0))) =
        ∑ k, ∑ i, star (M i k) * P (x.2 0) (x.1 0) * (U (x.1 0) k * star (U (x.2 0) i)) := fun x =>
    sum_preg fun k i => star (M i k) * P (x.2 0) (x.1 0) * (U (x.1 0) k * star (U (x.2 0) i))
  simp only [h1]
  rw [sum_preg fun l j => ∑ k, ∑ i, star (M i k) * P j l * (U l k * star (U j i))]
  have h2 : (Mᴴ * (Uᴴ * P * U)).trace = ∑ k, ∑ i, ∑ l, ∑ j, star (M i k) * P j l * (U l k * star (U j i)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2]
  calc ∑ l, ∑ j, ∑ k, ∑ i, star (M i k) * P j l * (U l k * star (U j i))
      = ∑ p : Reg n q × Reg n q, ∑ r : Reg n q × Reg n q,
          star (M r.2 r.1) * P p.2 p.1 * (U p.1 r.1 * star (U p.2 r.2)) := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ r : Reg n q × Reg n q, ∑ p : Reg n q × Reg n q,
          star (M r.2 r.1) * P p.2 p.1 * (U p.1 r.1 * star (U p.2 r.2)) := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- The coefficient of the Pauli string `a` in `Uᴴ P U`, as a linear function of `U ⊗ Ū`. -/
def pcCoeff [NeZero q] (P : Matrix (Reg n q) (Reg n q) ℂ) (a : PString n q) (k : MixedIdx n q) : ℂ :=
  ((q : ℂ) ^ n)⁻¹ * coeff (pauli a) P k

theorem sum_pcCoeff [NeZero q] (P U : Matrix (Reg n q) (Reg n q) ℂ) (a : PString n q) :
    ∑ k, pcCoeff P a k * parRep 1 1 U k.1 k.2 = pc (Uᴴ * P * U) a := by
  simp only [pcCoeff, mul_assoc, ← Finset.mul_sum, sum_coeff, pc]

/-! ## The quadratic form of the Choi matrix -/

theorem continuous_entry (k : MixedIdx n q) {G : Type*} [TopologicalSpace G]
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) :
    Continuous fun g => parRep 1 1 (Ψ g) k.1 k.2 := by
  unfold parRep
  simp only [Matrix.of_apply]
  refine (continuous_finsetProd _ fun i _ => hΨ.matrix_elem _ _).mul
    (continuous_finsetProd _ fun j _ => (hΨ.matrix_elem _ _).star)

/-- The function whose average is the entry `(k, l)` of the Choi matrix. -/
def entryFun (k l : MixedIdx n q) (U : Matrix (Reg n q) (Reg n q) ℂ) : ℂ :=
  parRep 1 1 U k.1 k.2 * star (parRep 1 1 U l.1 l.2)

theorem continuous_entryFun (k l : MixedIdx n q) {G : Type*} [TopologicalSpace G]
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) : Continuous fun g => entryFun k l (Ψ g) :=
  (continuous_entry k hΨ).mul (continuous_entry l hΨ).star

/-- For a finite measure and a continuous function of the gates, `⟨∫ re, ∫ im⟩` is the integral. -/
theorem mk_integral {G : Type*} [MeasurableSpace G] {μ : Measure G} {f : G → ℂ} (hf : Integrable f μ) :
    (⟨∫ g, (f g).re ∂μ, ∫ g, (f g).im ∂μ⟩ : ℂ) = ∫ g, f g ∂μ :=
  Complex.ext (integral_re hf) (integral_im hf)

theorem quad_eq (J : Matrix (MixedIdx n q) (MixedIdx n q) ℂ) (w : MixedIdx n q → ℂ) :
    star (star w) ⬝ᵥ (J *ᵥ star w) = ∑ k, ∑ l, w k * star (w l) * J k l := by
  simp only [star_star, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The quadratic form of a Choi matrix given by integrals is the integral of `|∑ w_k R_k|²`. -/
theorem quad_integral {G : Type*} [MeasurableSpace G] (μ : Measure G)
    (Ψ : G → Matrix (Reg n q) (Reg n q) ℂ) (hint : ∀ k l, Integrable (fun g => entryFun k l (Ψ g)) μ)
    (w : MixedIdx n q → ℂ) :
    ∑ k, ∑ l, w k * star (w l) * ∫ g, entryFun k l (Ψ g) ∂μ =
      ((∫ g, ‖∑ k, w k * parRep 1 1 (Ψ g) k.1 k.2‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have h : ∀ g, ((‖∑ k, w k * parRep 1 1 (Ψ g) k.1 k.2‖ ^ 2 : ℝ) : ℂ) =
      ∑ k, ∑ l, w k * star (w l) * entryFun k l (Ψ g) := by
    intro g
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [star_mul', entryFun]
    ring
  rw [← integral_complex_ofReal]
  simp_rw [h]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hint k l).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (hint k l).const_mul _]
  exact Finset.sum_congr rfl fun l _ => (integral_const_mul _ _).symm

theorem mixedChoi_haar (k l : MixedIdx n q) :
    mixedChoi (haarLaw : Avg n q) k l = ∫ U, entryFun k l (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) :=
  mk_integral (f := fun U : UG (Reg n q) => entryFun k l (U : Matrix (Reg n q) (Reg n q) ℂ))
    (Rqc.integrable_of_continuous _ (continuous_entryFun k l continuous_subtype_val))

theorem quad_haar (w : MixedIdx n q → ℂ) :
    ∑ k, ∑ l, w k * star (w l) * mixedChoi (haarLaw : Avg n q) k l =
      ((∫ U, ‖∑ k, w k * parRep 1 1 (U : Matrix (Reg n q) (Reg n q) ℂ) k.1 k.2‖ ^ 2 ∂haar (Reg n q) : ℝ) : ℂ) := by
  simp_rw [mixedChoi_haar]
  exact quad_integral _ _ (fun k l => Rqc.integrable_of_continuous _ (continuous_entryFun k l continuous_subtype_val)) w

theorem integrable_entry {L : ℕ} (S : Fin L → Edge n) (k l : MixedIdx n q) :
    Integrable (fun g => entryFun k l (circuit S g)) (gateMeasure q L) :=
  integrable_gate_of_continuous (continuous_entryFun k l (continuous_circuit S))

theorem mixedChoi_rand (X : RandomSchedule n) (k l : MixedIdx n q) :
    mixedChoi (randLaw q X) k l =
      ∑ ω, (X.prob ω : ℂ) * ∫ g, entryFun k l (circuit (X.sched ω).get g) ∂gateMeasure q (X.sched ω).length := by
  have h : ∀ ω, (∫ g, entryFun k l (circuit (X.sched ω).get g) ∂gateMeasure q (X.sched ω).length) =
      ⟨lawAvg (q := q) (X.sched ω).get (fun U => (entryFun k l U).re),
        lawAvg (q := q) (X.sched ω).get (fun U => (entryFun k l U).im)⟩ := fun ω =>
    (mk_integral (integrable_entry _ k l)).symm
  simp only [h]
  change (⟨∑ ω, X.prob ω * lawAvg (q := q) (X.sched ω).get (fun U => (entryFun k l U).re),
    ∑ ω, X.prob ω * lawAvg (q := q) (X.sched ω).get (fun U => (entryFun k l U).im)⟩ : ℂ) = _
  apply Complex.ext
  · simp [Complex.re_sum]
  · simp [Complex.im_sum]

theorem quad_rand (X : RandomSchedule n) (w : MixedIdx n q → ℂ) :
    ∑ k, ∑ l, w k * star (w l) * mixedChoi (randLaw q X) k l =
      ((X.mean fun S => ∫ g, ‖∑ k, w k * parRep 1 1 (circuit S.get g) k.1 k.2‖ ^ 2 ∂gateMeasure q S.length : ℝ) : ℂ) := by
  have h : ∑ k, ∑ l, w k * star (w l) * mixedChoi (randLaw q X) k l =
      ∑ ω, (X.prob ω : ℂ) * ∑ k, ∑ l, w k * star (w l) *
        ∫ g, entryFun k l (circuit (X.sched ω).get g) ∂gateMeasure q (X.sched ω).length := by
    simp only [mixedChoi_rand, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [h, StrongDesign.RandomSchedule.mean, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [quad_integral _ _ (integrable_entry _) w, Complex.ofReal_mul]

/-- The hypothesis bounds the average of `|f|²`, for every linear function `f` of `U ⊗ Ū`. -/
theorem mean_le_haar {X : RandomSchedule n} {C : ℝ} (h : SecRelUpper (randLaw q X) 1 1 C) (w : MixedIdx n q → ℂ) :
    (X.mean fun S => ∫ g, ‖∑ k, w k * parRep 1 1 (circuit S.get g) k.1 k.2‖ ^ 2 ∂gateMeasure q S.length) ≤
      C * ∫ U, ‖∑ k, w k * parRep 1 1 (U : Matrix (Reg n q) (Reg n q) ℂ) k.1 k.2‖ ^ 2 ∂haar (Reg n q) := by
  have h' : ((C : ℂ) • mixedChoi (haarLaw : Avg n q) - mixedChoi (randLaw q X)).PosSemidef := h
  have h0 := Matrix.PosSemidef.dotProduct_mulVec_nonneg h' (star w)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, quad_eq, quad_eq, quad_haar,
    quad_rand, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real] at h0
  exact sub_nonneg.mp h0

/-! ## The Pauli chain on a set of sites -/

section Chain

variable [NeZero q]

/-- The nonidentity Pauli strings supported in `A`. -/
def inside (q : ℕ) [NeZero q] (A : Finset (Fin n)) : Finset (PString n q) := (trivialOn q Aᶜ).erase 0

theorem mem_inside {A : Finset (Fin n)} {s : PString n q} : s ∈ inside q A ↔ s ≠ 0 ∧ ∀ i, i ∉ A → s i = 0 := by
  simp [inside, trivialOn]

theorem card_inside (A : Finset (Fin n)) : ((inside q A).card : ℝ) = ((q : ℝ) ^ 2) ^ A.card - 1 := by
  have h0 : (0 : PString n q) ∈ trivialOn q Aᶜ := by simp [trivialOn]
  have hA : n - Aᶜ.card = A.card := by
    have h1 := A.card_le_univ
    rw [Finset.card_compl]
    simp only [Fintype.card_fin] at h1 ⊢
    omega
  have h1 : 1 ≤ (q * q) ^ A.card := Nat.one_le_pow _ _ (Nat.mul_pos (NeZero.pos q) (NeZero.pos q))
  rw [inside, Finset.card_erase_of_mem h0, card_trivialOn, hA, Nat.cast_sub h1]
  push_cast
  ring

theorem gateKernel_nonneg (hq : 2 ≤ q) (e : Edge n) (s r : PString n q) : 0 ≤ gateKernel (q := q) e s r := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 : (0 : ℝ) < (q : ℝ) ^ 4 - 1 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hq' 4]
  unfold gateKernel
  split_ifs
  all_goals first | exact (one_div_pos.mpr h4).le | norm_num

theorem gateKernel_off {e : Edge n} {s : PString n q} (h : s e.1.1 = 0 ∧ s e.1.2 = 0) (r : PString n q) :
    gateKernel (q := q) e s r = if r = s then 1 else 0 := by
  unfold gateKernel
  rw [ite_eq_left h]

theorem gateKernel_on {e : Edge n} {s r : PString n q} (hs : ¬(s e.1.1 = 0 ∧ s e.1.2 = 0))
    (hr1 : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → r k = s k) (hr2 : ¬(r e.1.1 = 0 ∧ r e.1.2 = 0)) :
    gateKernel (q := q) e s r = 1 / ((q : ℝ) ^ 4 - 1) := by
  unfold gateKernel
  rw [ite_eq_right hs, ite_eq_left ⟨hr1, hr2⟩]

/-- If every choice of new labels in `T` gives a string of `inside q A`, the gate puts at least `|T|/(q⁴ − 1)` on
`inside q A`. -/
theorem card_le_sum_gate (hq : 2 ≤ q) (A : Finset (Fin n)) (e : Edge n) {s : PString n q} (hs : s ∈ inside q A)
    (hon : ¬(s e.1.1 = 0 ∧ s e.1.2 = 0)) (T : Finset ((Fin q × Fin q) × (Fin q × Fin q)))
    (hT : ∀ p ∈ T, p ≠ 0 ∧ (e.1.1 ∉ A → p.1 = 0) ∧ (e.1.2 ∉ A → p.2 = 0)) :
    (T.card : ℝ) * (1 / ((q : ℝ) ^ 4 - 1)) ≤ ∑ r ∈ inside q A, gateKernel e s r := by
  obtain ⟨-, hsA⟩ := mem_inside.mp hs
  set F := (inside q A).filter fun r =>
    (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → r k = s k) ∧ ¬(r e.1.1 = 0 ∧ r e.1.2 = 0) with hF
  have hTF : T.card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun p => Function.update (Function.update s e.1.1 p.1) e.1.2 p.2)
      (fun p hp => ?_) fun p _ p' _ hpp => ?_
    · beta_reduce
      obtain ⟨hp0, hp1, hp2⟩ := hT p hp
      have hat : ¬(Function.update (Function.update s e.1.1 p.1) e.1.2 p.2 e.1.1 = 0 ∧
          Function.update (Function.update s e.1.1 p.1) e.1.2 p.2 e.1.2 = 0) := by
        rw [Function.update_of_ne e.2, Function.update_self, Function.update_self]
        exact fun h => hp0 (Prod.ext h.1 h.2)
      refine Finset.mem_filter.mpr ⟨mem_inside.mpr ⟨fun h => hat ?_, fun i hi => ?_⟩, fun k h1 h2 => ?_, hat⟩
      · rw [h]
        exact ⟨rfl, rfl⟩
      · by_cases h2 : i = e.1.2
        · subst h2
          rw [Function.update_self]
          exact hp2 hi
        rw [Function.update_of_ne h2]
        by_cases h1 : i = e.1.1
        · subst h1
          rw [Function.update_self]
          exact hp1 hi
        rw [Function.update_of_ne h1]
        exact hsA i hi
      · rw [Function.update_of_ne h2, Function.update_of_ne h1]
    · have h1 := congrFun hpp e.1.1
      have h2 := congrFun hpp e.1.2
      simp only [Function.update_of_ne e.2, Function.update_self] at h1 h2
      exact Prod.ext h1 h2
  have hval : ∑ r ∈ F, gateKernel e s r = (F.card : ℝ) * (1 / ((q : ℝ) ^ 4 - 1)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun r hr => ?_
    have h := (Finset.mem_filter.mp hr).2
    exact gateKernel_on hon h.1 h.2
  have h4 : (0 : ℝ) ≤ 1 / ((q : ℝ) ^ 4 - 1) := by
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h16 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hq' 4
    exact one_div_nonneg.mpr (by linarith only [h16])
  calc (T.card : ℝ) * (1 / ((q : ℝ) ^ 4 - 1)) ≤ (F.card : ℝ) * (1 / ((q : ℝ) ^ 4 - 1)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hTF) h4
    _ = ∑ r ∈ F, gateKernel e s r := hval.symm
    _ ≤ ∑ r ∈ inside q A, gateKernel e s r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun r _ _ => gateKernel_nonneg hq e s r

/-- A gate keeps a string of `inside q A` in this set with probability at least `1`, or `1/(q²+1)` if it acts across
`A`. -/
theorem sum_gate_inside (hq : 2 ≤ q) (A : Finset (Fin n)) (e : Edge n) {s : PString n q} (hs : s ∈ inside q A) :
    (if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 1 else ((q : ℝ) ^ 2 + 1)⁻¹) ≤ ∑ r ∈ inside q A, gateKernel e s r := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h16 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hq' 4
  have h4 : (q : ℝ) ^ 4 - 1 ≠ 0 := by
    intro h
    linarith only [h, h16]
  have hsA := (mem_inside.mp hs).2
  have hfrac : ((q : ℝ) ^ 2 + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [hq'])
  by_cases hoff : s e.1.1 = 0 ∧ s e.1.2 = 0
  · simp only [gateKernel_off hoff, Finset.sum_ite_eq', hs, ↓reduceIte]
    split_ifs
    exacts [le_rfl, hfrac]
  have hq1 : 1 ≤ q * q := Nat.mul_pos (NeZero.pos q) (NeZero.pos q)
  -- a gate with exactly one end in `A`: only the label at that end can be nontrivial
  have hcross : (((Finset.univ.erase (0 : Fin q × Fin q)).card : ℕ) : ℝ) * (1 / ((q : ℝ) ^ 4 - 1)) =
      ((q : ℝ) ^ 2 + 1)⁻¹ := by
    have h2 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_sub hq1]
    push_cast
    field_simp
    ring
  split_ifs with hAA
  · have hin : e.1.1 ∈ A ∧ e.1.2 ∈ A := by
      by_cases h1 : e.1.1 ∈ A
      · exact ⟨h1, hAA.mp h1⟩
      · exact absurd ⟨hsA _ h1, hsA _ fun h2 => h1 (hAA.mpr h2)⟩ hoff
    have h := card_le_sum_gate hq A e hs hoff (Finset.univ.erase 0)
      fun p hp => ⟨Finset.ne_of_mem_erase hp, fun h => absurd hin.1 h, fun h => absurd hin.2 h⟩
    refine le_trans (le_of_eq ?_) h
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    push_cast
    rw [show (q : ℝ) * q * (q * q) - 1 = (q : ℝ) ^ 4 - 1 by ring, mul_one_div_cancel h4]
  · by_cases h1 : e.1.1 ∈ A
    · have h2 : e.1.2 ∉ A := fun h2 => hAA ⟨fun _ => h2, fun _ => h1⟩
      have h := card_le_sum_gate hq A e hs hoff
        ((Finset.univ.erase (0 : Fin q × Fin q)).image fun x => (x, 0)) fun p hp => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
          exact ⟨fun h => Finset.ne_of_mem_erase hx (congrArg Prod.fst h), fun h => absurd h1 h, fun _ => rfl⟩
      rw [Finset.card_image_of_injective _ fun x y h => congrArg Prod.fst h, hcross] at h
      exact h
    · have h2 : e.1.2 ∈ A := by
        by_contra h2
        exact hAA ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      have h := card_le_sum_gate hq A e hs hoff
        ((Finset.univ.erase (0 : Fin q × Fin q)).image fun x => (0, x)) fun p hp => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
          exact ⟨fun h => Finset.ne_of_mem_erase hx (congrArg Prod.snd h), fun _ => rfl, fun h => absurd h2 h⟩
      rw [Finset.card_image_of_injective _ fun x y h => congrArg Prod.snd h, hcross] at h
      exact h

/-- The mass on `inside q A` of the chain along the list `c` (head processed first). -/
def imass (A : Finset (Fin n)) (c : List (Edge n)) (s : PString n q) : ℝ :=
  ∑ a ∈ inside q A, (c.map fun e => gateKernel (q := q) e).prod s a

theorem imass_nonneg (hq : 2 ≤ q) (A : Finset (Fin n)) (c : List (Edge n)) (s : PString n q) : 0 ≤ imass A c s := by
  have h : ∀ (c : List (Edge n)) (s a : PString n q), 0 ≤ (c.map fun e => gateKernel (q := q) e).prod s a := by
    intro c
    induction c with
    | nil =>
      intro s a
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
      split_ifs <;> norm_num
    | cons e c ih =>
      intro s a
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
      exact Finset.sum_nonneg fun r _ => mul_nonneg (gateKernel_nonneg hq e s r) (ih r a)
  exact Finset.sum_nonneg fun a _ => h c s a

theorem le_imass (hq : 2 ≤ q) (A : Finset (Fin n)) : ∀ (c : List (Edge n)) (s : PString n q), s ∈ inside q A →
    (((q : ℝ) ^ 2 + 1) ^ cutGates A c)⁻¹ ≤ imass A c s
  | [], s, hs => by
    simp [imass, cutGates, Matrix.one_apply, hs]
  | e :: c, s, hs => by
    set Q1 : ℝ := (q : ℝ) ^ 2 + 1 with hQ1
    have hQ0 : 0 < Q1 := by positivity
    have hrec : imass A (e :: c) s = ∑ r, gateKernel e s r * imass A c r := by
      unfold imass
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hstep : (∑ r ∈ inside q A, gateKernel e s r) * (Q1 ^ cutGates A c)⁻¹ ≤ imass A (e :: c) s := by
      rw [hrec, Finset.sum_mul]
      refine le_trans (Finset.sum_le_sum fun r hr => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun r _ _ => mul_nonneg (gateKernel_nonneg hq e s r)
          (imass_nonneg hq A c r))
      exact mul_le_mul_of_nonneg_left (le_imass hq A c r hr) (gateKernel_nonneg hq e s r)
    refine le_trans ?_ hstep
    have hg := sum_gate_inside hq A e hs
    have hcount : (Q1 ^ cutGates A (e :: c))⁻¹ =
        (if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 1 else Q1⁻¹) * (Q1 ^ cutGates A c)⁻¹ := by
      unfold cutGates
      rw [List.countP_cons]
      by_cases h : (e.1.1 ∈ A ↔ e.1.2 ∈ A)
      · simp [h]
      · simp only [h, not_false_eq_true, decide_true, ↓reduceIte, pow_succ, mul_inv]
        ring
    rw [hcount]
    exact mul_le_mul_of_nonneg_right hg (by positivity)

/-! ## The two averages of the weight -/

/-- The second moments of the entries of `Uᴴ P_s U` over the gates, for every list of gates. -/
theorem integral_entry_mul (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) (s : PString n q) (i k j l : Reg n q) :
    ∫ g, ((circuit S g)ᴴ * pauli s * circuit S g) i k * star (((circuit S g)ᴴ * pauli s * circuit S g) j l)
        ∂gateMeasure q L =
      ∑ b, (circuitKernel S s b : ℂ) * (pauli b i k * star (pauli b j l)) := by
  have h := circ_twirl_conj hq L S s s (Matrix.single k l (1 : ℂ))
  rw [sum_diag (G := circuitKernel S) s
    (fun p => by rw [circuitKernel_eq]; exact pairKernelL_diag _ s p)] at h
  have h' := congrFun (congrFun h i) j
  simp only [circAvgMat, Matrix.of_apply, sandwich_single, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h'
  exact h'

omit [NeZero q] in
/-- `pc M a` as a sum over the entries of `M`. -/
theorem pc_eq_sum (M : Matrix (Reg n q) (Reg n q) ℂ) (a : PString n q) :
    pc M a = ((q : ℂ) ^ n)⁻¹ * ∑ x : Reg n q × Reg n q, star (pauli a x.1 x.2) * M x.1 x.2 := by
  rw [pc, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The average over the gates of the weight of `Uᴴ P_s U` on the string `a`. -/
theorem integral_pc_sq (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) (s a : PString n q) :
    ∫ g, ‖pc ((circuit S g)ᴴ * pauli s * circuit S g) a‖ ^ 2 ∂gateMeasure q L = circuitKernel S s a := by
  set M := fun g : Fin L → UG (Fin q × Fin q) => (circuit S g)ᴴ * pauli s * circuit S g with hM
  have hcont : Continuous M :=
    ((continuous_circuit S).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul (continuous_circuit S)
  have hint : ∀ x y : Reg n q × Reg n q,
      Integrable (fun g => M g x.1 x.2 * star (M g y.1 y.2)) (gateMeasure q L) := fun x y =>
    integrable_gate_of_continuous ((hcont.matrix_elem _ _).mul (hcont.matrix_elem _ _).star)
  set c : ℂ := ((q : ℂ) ^ n)⁻¹ with hc
  set α : Reg n q × Reg n q → ℂ := fun x => c * star (pauli a x.1 x.2) with hα
  have hsq : ∀ g, ((‖pc (M g) a‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ y, α x * star (α y) * (M g x.1 x.2 * star (M g y.1 y.2)) := by
    intro g
    have h : pc (M g) a = ∑ x : Reg n q × Reg n q, α x * M g x.1 x.2 := by
      rw [pc_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hα, hc]; ring
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, h, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul']
    ring
  have hpc : ∀ b : PString n q, ∑ x : Reg n q × Reg n q, α x * pauli b x.1 x.2 = if a = b then 1 else 0 := by
    intro b
    have h : ∑ x : Reg n q × Reg n q, α x * pauli b x.1 x.2 = pc (pauli b) a := by
      rw [pc_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hα, hc]; ring
    have horth : ((pauli a)ᴴ * pauli b).trace = if a = b then (q : ℂ) ^ n else 0 :=
      Rqc.trace_conjTranspose_pauliStr_mul a b
    rw [h, pc, horth]
    split_ifs
    · exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    · rw [mul_zero]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  change ∫ g, ((‖pc (M g) a‖ ^ 2 : ℝ) : ℂ) ∂gateMeasure q L = _
  simp_rw [hsq]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hint x y).const_mul _]
  simp_rw [integral_finsetSum _ fun y _ => (hint _ y).const_mul _, integral_const_mul, hM,
    integral_entry_mul hq S s]
  have h : ∀ x y : Reg n q × Reg n q,
      α x * star (α y) * (∑ b, (circuitKernel S s b : ℂ) * (pauli b x.1 x.2 * star (pauli b y.1 y.2))) =
        ∑ b, (circuitKernel S s b : ℂ) * ((α x * pauli b x.1 x.2) * star (α y * pauli b y.1 y.2)) := by
    intro x y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul' (α y)]
    ring
  simp only [h]
  have h2 : ∀ b : PString n q, ∑ x : Reg n q × Reg n q, ∑ y : Reg n q × Reg n q,
      (circuitKernel S s b : ℂ) * ((α x * pauli b x.1 x.2) * star (α y * pauli b y.1 y.2)) =
        if a = b then (circuitKernel S s b : ℂ) else 0 := by
    intro b
    simp only [← Finset.mul_sum, ← Finset.sum_mul, ← star_sum, hpc]
    split_ifs <;> simp
  have h3 : ∀ F : Reg n q × Reg n q → Reg n q × Reg n q → PString n q → ℂ,
      ∑ x, ∑ y, ∑ b, F x y b = ∑ b, ∑ x, ∑ y, F x y b := by
    intro F
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  rw [h3]
  simp only [h2, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The average over the gates of the weight on `inside q A` is at least `(q²+1)^(−t_A)`. -/
theorem le_sum_integral (hq : 2 ≤ q) (A : Finset (Fin n)) (S : List (Edge n)) {s : PString n q}
    (hs : s ∈ inside q A) :
    (((q : ℝ) ^ 2 + 1) ^ cutGates A S)⁻¹ ≤ ∑ a ∈ inside q A,
      ∫ g, ‖pc ((circuit S.get g)ᴴ * pauli s * circuit S.get g) a‖ ^ 2 ∂gateMeasure q S.length := by
  simp only [integral_pc_sq hq]
  have h : ∑ a ∈ inside q A, circuitKernel S.get s a = imass A S.reverse s := by
    unfold imass
    rw [circuitKernel_eq, List.ofFn_get]
  have ht : cutGates A S.reverse = cutGates A S := List.countP_reverse
  rw [h, ← ht]
  exact le_imass hq A _ s hs

/-- The Haar average of the weight on `inside q A` is `(Q^|A| − 1)/(Q^n − 1)` with `Q = q²`. -/
theorem sum_haar (hq : 2 ≤ q) (hn : 1 ≤ n) (A : Finset (Fin n)) {s : PString n q} (hs : s ≠ 0) :
    ∑ a ∈ inside q A,
        ∫ U, ‖pc ((U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * pauli s * (U : Matrix (Reg n q) (Reg n q) ℂ)) a‖ ^ 2
          ∂haar (Reg n q) =
      (((q : ℝ) ^ 2) ^ A.card - 1) / (((q : ℝ) ^ 2) ^ n - 1) := by
  obtain ⟨x, h1, h2⟩ := hasExp_of_mixed hq hn s (inside q A) Query.fwd Query.adj (by decide)
  simp only [reduceCtorEq, or_false, ↓reduceIte] at h1
  have hint : ∀ a : PString n q, Integrable (fun U : UG (Reg n q) =>
      ‖pc (tw1 s (U : Matrix (Reg n q) (Reg n q) ℂ)) a‖ ^ 2) (haar (Reg n q)) := by
    intro a
    refine Rqc.integrable_of_continuous _ (Continuous.pow (Continuous.norm ?_) 2)
    have h : Continuous fun U : UG (Reg n q) => tw1 s (U : Matrix (Reg n q) (Reg n q) ℂ) :=
      (continuous_tw1 s).comp continuous_subtype_val
    unfold pc
    exact continuous_const.mul (continuous_const.matrix_mul h).matrix_trace
  change ∑ a ∈ inside q A, ∫ U : UG (Reg n q), ‖pc (tw1 s (U : Matrix (Reg n q) (Reg n q) ℂ)) a‖ ^ 2
    ∂haar (Reg n q) = _
  rw [← integral_finsetSum _ fun a _ => hint a]
  have h3 : ∫ U : UG (Reg n q), ∑ a ∈ inside q A, ‖pc (tw1 s (U : Matrix (Reg n q) (Reg n q) ℂ)) a‖ ^ 2
      ∂haar (Reg n q) = ∑ a ∈ inside q A, haarKernel s a := by
    rw [← h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => (h1 _ U.2).symm)
  have h4 : ∀ a ∈ inside q A, haarKernel s a = 1 / (((q : ℝ) ^ 2) ^ n - 1) := by
    intro a ha
    unfold haarKernel
    rw [ite_eq_right hs, ite_eq_right (mem_inside.mp ha).1, pow_mul]
  rw [h3, Finset.sum_congr rfl h4, Finset.sum_const, nsmul_eq_mul, card_inside, mul_one_div]

end Chain

/-! ## The four bounds -/

end RelativeMixed

open RelativeMixed

/-- **Every cut is crossed** (`MixedCutBound`). -/
theorem mixedCutBound : MixedCutBound := by
  intro n q hq X C hrel A hA _
  have : NeZero q := ⟨by omega⟩
  obtain ⟨u, hu⟩ := hA
  have hn : 1 ≤ n := by
    have := u.2
    omega
  obtain ⟨s, hs⟩ : (inside q A).Nonempty := by
    refine ⟨Function.update 0 u (⟨1, hq⟩, 0), mem_inside.mpr ⟨fun h => ?_, fun i hi => ?_⟩⟩
    · have h1 := congrFun h u
      rw [Function.update_self] at h1
      have h2 := congrArg (fun p : Fin q × Fin q => (p.1 : ℕ)) h1
      simp at h2
    · rw [Function.update_of_ne (fun h : i = u => hi (h ▸ hu)), Pi.zero_apply]
  have hsum := Finset.sum_le_sum (s := inside q A) fun a _ => mean_le_haar hrel (pcCoeff (pauli s) a)
  simp only [sum_pcCoeff] at hsum
  rw [← Finset.mul_sum, sum_haar hq hn A (mem_inside.mp hs).1, ← X.mean_sum] at hsum
  exact le_trans (X.mean_mono fun S => le_sum_integral hq A S hs) hsum

namespace RelativeMixed

/-- A gate acts across the set `{v}` if and only if it acts on `v`. -/
theorem cutGates_singleton (v : Fin n) (S : List (Edge n)) : cutGates {v} S = siteGates v S := by
  unfold cutGates siteGates
  refine List.countP_congr fun e _ => ?_
  simp only [Finset.mem_singleton, decide_eq_true_eq]
  constructor
  · intro h
    by_contra h'
    rw [not_or] at h'
    exact h (iff_of_false h'.1 h'.2)
  · rintro (h | h) hi
    · exact e.2 (h.trans (hi.mp h).symm)
    · exact e.2 ((hi.mpr h).trans h.symm)

/-- Every gate acts on two sites. -/
theorem sum_siteGates (S : List (Edge n)) : ∑ v, siteGates v S = 2 * S.length := by
  induction S with
  | nil => simp [siteGates]
  | cons e S ih =>
    have h : ∑ v : Fin n, (if decide (e.1.1 = v ∨ e.1.2 = v) = true then 1 else 0) = 2 := by
      simp only [decide_eq_true_eq]
      rw [← Finset.card_filter]
      have h' : (Finset.univ.filter fun v => e.1.1 = v ∨ e.1.2 = v) = {e.1.1, e.1.2} := by
        ext v
        simp [eq_comm]
      rw [h', Finset.card_pair e.2]
    have h2 : ∀ v, siteGates v (e :: S) = siteGates v S + if decide (e.1.1 = v ∨ e.1.2 = v) = true then 1 else 0 :=
      fun v => List.countP_cons
    simp only [h2, Finset.sum_add_distrib, ih, h, List.length_cons]
    ring

/-- The expected number of gates at the site `v`. -/
theorem mixedGateBound_le_mean (hq : 2 ≤ q) (hn : 2 ≤ n) (X : RandomSchedule n) (C : ℝ)
    (hrel : SecRelUpper (randLaw q X) 1 1 C) (v : Fin n) :
    mixedGateBound n q C ≤ X.mean fun S => (siteGates v S : ℝ) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hv : ({v} : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
    omega
  have h := mixedCutBound n q hq X C hrel {v} (Finset.singleton_nonempty v) hv
  rw [Finset.card_singleton, pow_one] at h
  simp only [cutGates_singleton] at h
  set Q : ℝ := (q : ℝ) ^ 2 with hQ
  have hQ4 : 4 ≤ Q := by
    rw [hQ]
    nlinarith only [hq']
  have hQ0 : 0 < Q := by linarith only [hQ4]
  have hl : 0 < Real.log (Q + 1) := Real.log_pos (by linarith only [hQ4])
  set t : ℝ := X.mean fun S => (siteGates v S : ℝ) with ht
  have hJ : Real.exp (-(t * Real.log (Q + 1))) ≤ X.mean fun S => ((Q + 1) ^ siteGates v S)⁻¹ :=
    StrongKDesign.RandomSchedule.exp_neg_mean_mul_log_le X (siteGates v) (by linarith only [hQ4])
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hfrac : (Q - 1) / (Q ^ n - 1) ≤ (Q ^ m)⁻¹ := by
    have h1 : 1 < Q ^ n := one_lt_pow₀ (by linarith only [hQ4]) (by omega)
    have h2 : 1 ≤ Q ^ m := one_le_pow₀ (by linarith only [hQ4])
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith only [h1]) (by linarith only [h2]), hm, pow_succ]
    nlinarith only [h2]
  have h0 : 0 ≤ (Q - 1) / (Q ^ n - 1) := by
    have h1 : 1 < Q ^ n := one_lt_pow₀ (by linarith only [hQ4]) (by omega)
    exact div_nonneg (by linarith only [hQ4]) (by linarith only [h1])
  have hchain := hJ.trans h
  have hC : 0 < C := by
    by_contra hC
    exact absurd ((Real.exp_pos _).trans_le hchain) (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hC) h0))
  have hlog := Real.log_le_log (Real.exp_pos _) (hchain.trans (mul_le_mul_of_nonneg_left hfrac hC.le))
  rw [Real.log_exp, Real.log_mul hC.ne' (inv_ne_zero (pow_ne_zero _ hQ0.ne')), Real.log_inv, Real.log_pow] at hlog
  have hm' : (n : ℝ) - 1 = m := by
    rw [hm]
    push_cast
    ring
  unfold mixedGateBound
  rw [← hQ, hm', div_le_iff₀ hl]
  linarith only [hlog]

end RelativeMixed

/-- **Random circuits** (`MixedRandomBound`). -/
theorem mixedRandomBound : MixedRandomBound := by
  intro n q hq hn X C hrel
  have hsite := mixedGateBound_le_mean hq hn X C hrel
  refine ⟨hsite, ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun v _ => hsite v
  have h2 : (fun S : List (Edge n) => ∑ v, (siteGates v S : ℝ)) = fun S => 2 * (S.length : ℝ) := by
    funext S
    exact_mod_cast sum_siteGates S
  rw [← X.mean_sum, h2, X.mean_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [h]

/-- **Fixed circuits** (`MixedFixedBound`). -/
theorem mixedFixedBound : MixedFixedBound := by
  intro n q L hq hn S C hrel
  rw [← randLaw_fixed] at hrel
  have h := mixedRandomBound n q hq hn _ C hrel
  have hmean : ∀ f : List (Edge n) → ℝ, (RandomSchedule.fixed (List.ofFn S)).mean f = f (List.ofFn S) :=
    fun f => RandomSchedule.mean_eq_const _ fun _ _ => rfl
  simpa only [hmean, List.length_ofFn] using h

namespace RelativeMixed

/-- `(q²+1)^(−t_A)` of a list of `T` gates is a product over the gates. -/
theorem inv_pow_cutGates (x : ℝ) (A : Finset (Fin n)) : ∀ (T : ℕ) (S : Fin T → Edge n),
    (x ^ cutGates A (List.ofFn S))⁻¹ = ∏ i, if ((S i).1.1 ∈ A ↔ (S i).1.2 ∈ A) then 1 else x⁻¹
  | 0, S => by simp [cutGates]
  | T + 1, S => by
    rw [Fin.prod_univ_succ, ← inv_pow_cutGates x A T fun i => S i.succ, List.ofFn_succ]
    unfold cutGates
    rw [List.countP_cons]
    by_cases h : ((S 0).1.1 ∈ A ↔ (S 0).1.2 ∈ A)
    · simp [h]
    · simp only [h, not_false_eq_true, decide_true, ↓reduceIte, pow_succ, mul_inv]
      ring

theorem edgeCutWeight_compl (w : Edge n → ℝ) (A : Finset (Fin n)) : edgeCutWeight w Aᶜ = edgeCutWeight w A := by
  unfold edgeCutWeight
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finset.mem_compl, not_iff_not]

/-- The cut weights of the single sites add up to `2`. -/
theorem sum_edgeCutWeight_singleton (w : Edge n → ℝ) (h1 : ∑ e, w e = 1) : ∑ v, edgeCutWeight w {v} = 2 := by
  unfold edgeCutWeight
  rw [Finset.sum_comm]
  have h : ∀ e : Edge n, (∑ v : Fin n, if (e.1.1 ∈ ({v} : Finset (Fin n)) ↔ e.1.2 ∈ ({v} : Finset (Fin n)))
      then 0 else w e) = 2 * w e := by
    intro e
    have h' : ∀ v : Fin n, (if (e.1.1 ∈ ({v} : Finset (Fin n)) ↔ e.1.2 ∈ ({v} : Finset (Fin n))) then 0 else w e) =
        (if e.1.1 = v then w e else 0) + if e.1.2 = v then w e else 0 := by
      intro v
      simp only [Finset.mem_singleton]
      by_cases ha : e.1.1 = v
      · have hb : e.1.2 ≠ v := fun hb => e.2 (ha.trans hb.symm)
        simp [ha, hb]
      · by_cases hb : e.1.2 = v <;> simp [ha, hb]
    simp only [h', Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, two_mul]
  simp only [h, ← Finset.mul_sum, h1, mul_one]

end RelativeMixed

/-- **Independent random edges** (`MixedIidBound`). -/
theorem mixedIidBound : MixedIidBound := by
  intro n q T hq hn w h0 h1 C hrel A hA hAu hmin
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set c := edgeCutWeight w A with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    unfold edgeCutWeight
    refine Finset.sum_nonneg fun e _ => ?_
    split_ifs
    exacts [le_rfl, h0 e]
  -- the least cut weight is at most `2/3`
  have hc23 : c ≤ 2 / 3 := by
    have h : ∑ _v : Fin n, c ≤ ∑ v, edgeCutWeight w {v} := by
      refine Finset.sum_le_sum fun v _ => hmin {v} (Finset.singleton_nonempty v) fun h => ?_
      have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [sum_edgeCutWeight_singleton w h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h4 := mul_le_mul_of_nonneg_right h3 hc0
    linarith only [h, h4]
  -- take the smaller side of the cut
  obtain ⟨B, hB, hBu, hBc, hBn⟩ : ∃ B : Finset (Fin n), B.Nonempty ∧ B ≠ Finset.univ ∧ edgeCutWeight w B = c ∧
      2 * B.card ≤ n := by
    by_cases h : 2 * A.card ≤ n
    · exact ⟨A, hA, hAu, rfl, h⟩
    refine ⟨Aᶜ, ?_, ?_, edgeCutWeight_compl w A, ?_⟩
    · rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
      exact hAu
    · rw [Ne, Finset.compl_eq_univ_iff]
      exact hA.ne_empty
    · have := A.card_le_univ
      rw [Finset.card_compl]
      simp only [Fintype.card_fin] at this ⊢
      omega
  set Q : ℝ := (q : ℝ) ^ 2 with hQ
  have hQ4 : 4 ≤ Q := by
    rw [hQ]
    nlinarith only [hq']
  have hQ0 : 0 < Q := by linarith only [hQ4]
  rw [← randLaw_iidSchedule w h0 h1] at hrel
  have h := mixedCutBound n q hq (iidSchedule w h0 h1 T) C hrel B hB hBu
  rw [← hQ] at h
  set x : ℝ := c * (Q / (Q + 1)) with hx
  have hx0 : 0 ≤ x := mul_nonneg hc0 (div_nonneg hQ0.le (by linarith only [hQ0]))
  have hxc : x ≤ c := by
    have h1 : Q / (Q + 1) ≤ 1 := (div_le_one (by linarith only [hQ0])).mpr (by linarith only)
    exact mul_le_of_le_one_right hc0 h1
  have h1x : 0 < 1 - x := by linarith only [hxc, hc23]
  have hmean : (iidSchedule w h0 h1 T).mean (fun S => ((Q + 1) ^ cutGates B S)⁻¹) = (1 - x) ^ T := by
    have hone : ∑ e : Edge n, w e * (if (e.1.1 ∈ B ↔ e.1.2 ∈ B) then 1 else (Q + 1)⁻¹) = 1 - x := by
      have h2 : ∀ e : Edge n, w e * (if (e.1.1 ∈ B ↔ e.1.2 ∈ B) then 1 else (Q + 1)⁻¹) =
          w e - (if (e.1.1 ∈ B ↔ e.1.2 ∈ B) then 0 else w e) * (Q / (Q + 1)) := by
        intro e
        have h3 : Q + 1 ≠ 0 := by positivity
        split_ifs
        · ring
        · field_simp
          ring
      simp only [h2, Finset.sum_sub_distrib, ← Finset.sum_mul, h1]
      rw [hx, ← hBc, edgeCutWeight]
    change ∑ S : Fin T → Edge n, schedWeight w S * ((Q + 1) ^ cutGates B (List.ofFn S))⁻¹ = _
    simp only [inv_pow_cutGates, schedWeight, ← Finset.prod_mul_distrib]
    rw [← hone, ← Fin.prod_const, Fintype.prod_sum]
  rw [hmean] at h
  obtain ⟨m, hm⟩ : ∃ m, n = B.card + m := Nat.exists_eq_add_of_le (by omega)
  have h1n : 1 < Q ^ n := one_lt_pow₀ (by linarith only [hQ4]) (by omega)
  have h1b : 1 ≤ Q ^ B.card := one_le_pow₀ (by linarith only [hQ4])
  have hfrac : (Q ^ B.card - 1) / (Q ^ n - 1) ≤ (Q ^ m)⁻¹ := by
    have h1m : 1 ≤ Q ^ m := one_le_pow₀ (by linarith only [hQ4])
    have h2 : Q ^ n = Q ^ B.card * Q ^ m := by rw [← pow_add, ← hm]
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith only [h1n]) (by linarith only [h1m]), h2]
    nlinarith only [h1m]
  have hf0 : 0 ≤ (Q ^ B.card - 1) / (Q ^ n - 1) := div_nonneg (by linarith only [h1b]) (by linarith only [h1n])
  have hC : 0 < C := by
    by_contra hC
    exact absurd ((pow_pos h1x T).trans_le h) (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hC) hf0))
  have hlog := Real.log_le_log (pow_pos h1x T) (h.trans (mul_le_mul_of_nonneg_left hfrac hC.le))
  rw [Real.log_pow, Real.log_mul hC.ne' (inv_ne_zero (pow_ne_zero _ hQ0.ne')), Real.log_inv, Real.log_pow] at hlog
  have hlx : -(3 * c) ≤ Real.log (1 - x) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1x)
    have h2 : (1 - x)⁻¹ ≤ 1 + 3 * c := by
      rw [inv_le_iff_one_le_mul₀ h1x]
      nlinarith only [hx0, hxc, hc23, hc0]
    linarith only [h2]
  have hT := mul_le_mul_of_nonneg_left hlx (Nat.cast_nonneg (α := ℝ) T)
  have hlQ : Real.log Q = 2 * Real.log q := by
    rw [hQ, Real.log_pow]
    norm_num
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by linarith only [hq'])
  have hnm : (n : ℝ) ≤ 2 * m := by exact_mod_cast (show n ≤ 2 * m by omega)
  have hfin := mul_le_mul_of_nonneg_right hnm hlq
  rw [hlQ] at hlog
  linarith only [hlog, hT, hfin]

end StrongKDesign

end

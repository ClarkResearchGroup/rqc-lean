import ApproxDesign.TwoQuery
import StrongDesign.GridDBrickworkProof

/-!
# Lower bounds for strong designs: proofs

Proofs of `strongLightconeLower`, `strongLogDepthLower` and `strongGridBrickworkLower` (`CircuitStatement.lean`).

* `not_isStrongDesign_of_tau`: if every site is touched by a gate, the circuit is not a strong 2-design for `ε < τ(S)`.
* `not_isStrongDesign_of_untouched`: a circuit that leaves a site `z` untouched is not a strong 2-design. Bob applies
  `U`, then a Pauli operator `P` on `z`, then `U†`. The circuit commutes with `P`, so he has applied `P`; for a Haar
  unitary he has applied `U† P U`. A Bell measurement finds `P` with probability `1` in the first case and
  `1/(q^{2n} - 1)` in the second (`exists_accept_of_untouched`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment

variable {n q L : ℕ}

/-- A circuit is not a strong 2-design for any `ε < τ(S)`: some experiment `U`, unitary, `U†` attains `τ(S)`. -/
theorem not_isStrongDesign_of_tau [NeZero q] (hq : 2 ≤ q) {S : Fin L → Edge n} (hS : EveryTouched S)
    {ε : ℝ} (hε : ε < tau (q := q) S) : ¬ IsStrongDesign (circuitLaw q S) 2 ε := by
  intro h
  obtain ⟨-, x, hx⟩ := theorem1Mixed n q hq L S hS .fwd .adj (by simp [Query.forward])
  have h' := (isStrongDesign_circuitLaw_iff S ε).1 h .fwd .adj _ _ _ x.toComb
  rw [measErr_toComb, hx] at h'
  exact absurd h' (not_le.2 hε)

/-- A Pauli string that is the identity on all sites with a gate commutes with the circuit. -/
theorem pauli_comm_circuit [NeZero q] (S : Fin L → Edge n) {s : PString n q}
    (hs : ∀ k, s (S k).1.1 = 0 ∧ s (S k).1.2 = 0) (g : Fin L → UG (Fin q × Fin q)) :
    Commute (pauli s) (circuit S g) := by
  refine Commute.list_prod_right _ _ fun A hA => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hA)
  exact pauli_comm_embedGate (hs k) _

/-- The experiment `U`, Pauli operator, `U†`, Bell measurement. -/
theorem exists_accept_of_untouched [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) (S : Fin L → Edge n) {s : PString n q}
    (hs0 : s ≠ 0) (hs : ∀ k, s (S k).1.1 = 0 ∧ s (S k).1.2 = 0) :
    ∃ x : StrongDesign.Experiment n q (Reg n q), (∀ g, accept .fwd .adj x (circuit S g) = 1) ∧
      ∫ U, accept .fwd .adj x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) = 1 / ((q : ℝ) ^ (2 * n) - 1) := by
  let φ : Reg n q × Reg n q → ℂ := fun z => omega0 n q z / cc n q
  let V : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ := pauli s ⊗ₖ 1
  have hV : V ∈ unitary (Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) :=
    kron_one_mem_unitary (Rqc.pauliStr_mem_unitary s)
  let x : StrongDesign.Experiment n q (Reg n q) :=
    { mkExp φ sum_omega0 V hV with
      E := effect bellA {s}
      E_psd := effect_posSemidef bellA {s}
      E_le_one := one_sub_effect_posSemidef orth_bellA {s} }
  have hbell : ∀ s' : PString n q, (pauli s' ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ φ = bellA s' := by
    intro s'
    ext ⟨a, i⟩
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, φ, omega0,
      bellA, mul_ite, div_eq_mul_inv]
  refine ⟨x, fun g => ?_, ?_⟩
  · have hU := (Rqc.mem_unitary_iff_conjTranspose.mp (circuit_mem_unitary S g)).1
    have hY : ((circuit S g)ᴴ ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) * V *
        (circuit S g ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) = V := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, (pauli_comm_circuit S hs g).eq,
        ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul]
    have hφ : ∀ Y, Y = V → Y * proj φ * Yᴴ = proj (bellA s) := fun Y hY => by rw [hY, conj_proj, hbell]
    have ho : output .fwd .adj x (circuit S g) = proj (bellA s) := hφ _ hY
    rw [accept, ho]
    simpa using re_trace_effect_proj orth_bellA {s} s
  · have h := integral_re_trace_output caseA x x.E (haar (Reg n q))
      (fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val haarKernel
      (covHaar1 haarPauliTwirl hq hn)
    have hL : ∀ t s' : PString n q, (caseA.W (Reg n q) s' * caseA.R (Reg n q) x.V t) * x.ρ *
        (caseA.W (Reg n q) s' * caseA.R (Reg n q) x.V t)ᴴ = if t = s then proj (bellA s') else 0 := fun t s' =>
      cond_of_vectors (fun s' => pauli s' ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ))
        (fun t => (1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ Vs V t) φ φ s bellA
        (fun t => by rw [Vs_pauli_kron]; split_ifs <;> simp) hbell t s'
    refine h.trans ?_
    simp_rw [hL]
    rw [Finset.sum_eq_single s (fun t _ ht => by simp [ht]) (by simp),
      Finset.sum_eq_single s (fun s' _ hs' => ?_) (by simp)]
    · rw [ite_eq_left rfl, show x.E = effect bellA {s} from rfl, re_trace_effect_proj orth_bellA]
      simp [haarKernel, hs0]
    · rw [ite_eq_left rfl, show x.E = effect bellA {s} from rfl, re_trace_effect_proj orth_bellA]
      simp [hs']

/-- A circuit on `n ≥ 2` sites that leaves some site untouched is not a strong 2-design for `ε < 1 - 1/q²`. -/
theorem not_isStrongDesign_of_untouched (hq : 2 ≤ q) (hn : 2 ≤ n) {S : Fin L → Edge n} (hS : ¬ EveryTouched S)
    {ε : ℝ} (hε : ε < 1 - 1 / (q : ℝ) ^ 2) : ¬ IsStrongDesign (circuitLaw q S) 2 ε := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨z, hz⟩ := not_forall.1 hS
  let s : PString n q := Pi.single z (⟨1, by omega⟩, 0)
  have hs0 : s ≠ 0 := by simp [s, Prod.ext_iff, Fin.ext_iff]
  have hs : ∀ k, s (S k).1.1 = 0 ∧ s (S k).1.2 = 0 := fun k =>
    ⟨Pi.single_eq_of_ne (fun h => hz ⟨k, Or.inl h⟩) _, Pi.single_eq_of_ne (fun h => hz ⟨k, Or.inr h⟩) _⟩
  obtain ⟨x, h1, h2⟩ := exists_accept_of_untouched hq (by omega) S hs0 hs
  intro h
  have h' := (isStrongDesign_circuitLaw_iff S ε).1 h .fwd .adj _ _ _ x.toComb
  rw [measErr_toComb, advantage, h2] at h'
  simp only [h1, integral_const, probReal_univ, smul_eq_mul, mul_one] at h'
  have hq2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hpow : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (2 * n) - 1 := by
    have h4 : (q : ℝ) ^ (2 * 2) ≤ (q : ℝ) ^ (2 * n) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) (by omega)
    have h5 : (q : ℝ) ^ (2 * 2) = (q : ℝ) ^ 2 * (q : ℝ) ^ 2 := by ring
    nlinarith
  have := one_div_le_one_div_of_le (by linarith) hpow
  linarith [le_abs_self (1 - 1 / ((q : ℝ) ^ (2 * n) - 1))]

/-- The lower bound from `τ(S)`, whether or not every site is touched. -/
theorem not_isStrongDesign_of_le_tau [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {S : Fin L → Edge n} {ε : ℝ}
    (hτ : 1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) S) (hε : ε < 1 - 1 / (q : ℝ) ^ 2) :
    ¬ IsStrongDesign (circuitLaw q S) 2 ε := by
  by_cases hS : EveryTouched S
  · exact not_isStrongDesign_of_tau hq hS (hε.trans_le hτ)
  · exact not_isStrongDesign_of_untouched hq hn hS hε

theorem subset_lightcone (S : Fin L → Edge n) (T : Finset (Fin n)) : T ⊆ lightcone S T := by
  unfold lightcone
  induction List.ofFn S with
  | nil => exact subset_rfl
  | cons e l ih => exact fun x hx => mem_lcStep.2 (Or.inl (ih hx))

theorem strongLightconeLower : StrongLightconeLower := by
  intro n q L S y ε hq hy hε
  have : NeZero q := ⟨by omega⟩
  have hn : 2 ≤ n := by
    by_contra hn
    refine hy (Finset.eq_univ_iff_forall.2 fun z => ?_)
    rw [show z = y from Fin.ext (by omega)]
    exact subset_lightcone S _ (Finset.mem_singleton_self y)
  exact not_isStrongDesign_of_le_tau hq hn (lightconeLowerBound n q hq L S y hy) hε

theorem strongLogDepthLower : StrongLogDepthLower := by
  intro n q L R S ε hq hR hn hε
  have : NeZero q := ⟨by omega⟩
  have : 1 ≤ 2 ^ R := Nat.one_le_two_pow
  exact not_isStrongDesign_of_le_tau hq (by omega) (lightconeLogDepth n q L R S hq hR hn).1 hε

theorem strongGridBrickworkLower : StrongGridBrickworkLower := by
  intro ℓ D q T L σ S ε hq hS hT hε
  have : NeZero q := ⟨by omega⟩
  have hD : D ≠ 0 := by rintro rfl; simp at hT
  have hℓ : 2 ≤ ℓ := by
    by_contra h
    rw [show ℓ - 1 = 0 by omega, Nat.mul_zero] at hT
    exact Nat.not_lt_zero _ hT
  exact not_isStrongDesign_of_le_tau hq (hℓ.trans (Nat.le_self_pow hD ℓ))
    (gridDBrickworkDepthLower ℓ D q T L σ S hq hS hT).1 hε

end ApproxDesign

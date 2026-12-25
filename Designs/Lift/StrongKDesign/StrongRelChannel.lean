import StrongKDesign.BlockMiddle.HsSweep
import StrongKDesign.BlockMiddle.LocalTv
import StrongKDesign.Middle.LawCE
import StrongKDesign.RelDesign.RelSandwich
import StrongKDesign.StrongRelAdaptive

/-!
# Strong relative error of a fixed circuit from a Hilbert–Schmidt contraction

Let `l` be a list of edges, each carrying an independent Haar gate, and let `Φ = chanList p p' α l` be the averaged
channel of the circuit on the register `PReg n q p p'` and a reference `α`. Let `E = haarCE p p' α` be the global twirl.
If `‖Φ X − E X‖ ≤ δ ‖X‖` in Hilbert–Schmidt norm in every sector `p + p' ≤ k`, then the circuit is a strong `k`-design
with relative error `δ q^(2nk)`.

## Proof

Let `ω` be the unnormalized maximally entangled state between the register and a second copy of it (`bellOmega`). In the
sector `(p, p')` the Choi matrix of the circuit is `Φ ω` and the one of Haar is `E ω`. The channel `Φ` is positive,
fixes the range of `E` and is bimodular over it, so `relSandwich_of_contraction` bounds the relative error by `δ N`.
Here `N ≤ q^(2nk)` is the dimension of register and copy.

## Main results

* `secChoi_circuitAvgC`, `secChoi_haarAvgC`: the Choi matrices are the images of `ω` under `Φ` and `E`.
* `strongRelLe_lawAvg_iff_circuitAvgC`: strong relative error of a fixed circuit in terms of these Choi matrices.
* `chanList_sandwich`: `(1 − δ N) E Ω ≤ Φ Ω ≤ (1 + δ N) E Ω` for every positive semidefinite `Ω` and every reference.
* **`strongRelLe_of_chanList_contraction`**: the criterion for strong relative error stated above.
* **`strongRelProbLe_of_circuitAvgC`**: strong relative error `ε` at order `k` of a fixed circuit bounds every outcome
  probability of every adaptive experiment with at most `k` queries `U, Uᵀ, U†, Ū` within a factor `1 ± ε` of its Haar
  value.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The maximally entangled state -/

/-- The unnormalized maximally entangled vector `∑ₓ eₓ ⊗ eₓ`. -/
def bellVec (X : Type*) [DecidableEq X] (x : X × X) : ℂ := if x.1 = x.2 then 1 else 0

/-- The unnormalized maximally entangled state `|v⟩⟨v|`, `v = bellVec X`. -/
def bellOmega (X : Type*) [DecidableEq X] : Matrix (X × X) (X × X) ℂ :=
  Matrix.vecMulVec (bellVec X) (star (bellVec X))

/-- The entangled state is positive semidefinite. -/
theorem posSemidef_bellOmega (X : Type*) [Fintype X] [DecidableEq X] : (bellOmega X).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

/-- `M ⊗ 1` maps the entangled vector to the vector of the entries of `M`. -/
theorem kron_one_mulVec_bellVec {X : Type*} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) (s : X × X) :
    ((M ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ bellVec X) s = M s.1 s.2 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, bellVec, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  simp

/-- Conjugation of the entangled state by `M ⊗ 1` has the entries `M_s conj M_{s'}`. -/
theorem bellOmega_conj_apply {X : Type*} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) (s s' : X × X) :
    ((M ⊗ₖ (1 : Matrix X X ℂ)) * bellOmega X * (M ⊗ₖ (1 : Matrix X X ℂ))ᴴ : Matrix (X × X) (X × X) ℂ) s s' =
      M s.1 s.2 * star (M s'.1 s'.2) := by
  rw [bellOmega, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.vecMulVec_apply,
    Pi.star_apply, kron_one_mulVec_bellVec, kron_one_mulVec_bellVec]

/-! ## The Choi matrices as values of the channels -/

/-- The Choi matrix of the circuit with gate list `l` is the image of the entangled state under its averaged channel. -/
theorem secChoi_circuitAvgC {n : ℕ} (q p p' : ℕ) (l : List (Edge n)) :
    secChoi p p' (circuitAvgC q l) = chanList p p' (PReg n q p p') l (bellOmega (PReg n q p p')) := by
  ext s s'
  have h := circChan_eq_chanList p p' (PReg n q p p') l.get (bellOmega (PReg n q p p'))
  rw [List.ofFn_get] at h
  rw [← h]
  simp only [secChoi, circuitAvgC, circChan, Matrix.of_apply, bellOmega_conj_apply]

/-- The Choi matrix of Haar is the image of the entangled state under the global twirl. -/
theorem secChoi_haarAvgC (n q p p' : ℕ) :
    secChoi p p' (haarAvgC n q) = haarCE p p' (PReg n q p p') (bellOmega (PReg n q p p')) := by
  ext s s'
  rw [haarCE, Rqc.groupTwirl_apply]
  simp only [secChoi, haarAvgC, Rqc.mint, Matrix.of_apply, coe_parRepA, bellOmega_conj_apply]

/-- Strong relative error of the circuit with gate list `l`, with the complex averages `circuitAvgC` and `haarAvgC`. -/
theorem strongRelLe_lawAvg_iff_circuitAvgC {n : ℕ} (q : ℕ) (l : List (Edge n)) (k : ℕ) (ε : ℝ) :
    StrongRelLe (lawAvg (q := q) l.get) k ε ↔ ∀ p p' : ℕ, p + p' ≤ k →
      (secChoi p p' (circuitAvgC q l) - ((1 - ε : ℝ) : ℂ) • secChoi p p' (haarAvgC n q)).PosSemidef ∧
        (((1 + ε : ℝ) : ℂ) • secChoi p p' (haarAvgC n q) - secChoi p p' (circuitAvgC q l)).PosSemidef :=
  strongRelLe_iff_of_secChoi (avg := circuitAvgC q l) (fun p p' => secChoi_lawAvg p p' l.get) k ε

/-! ## The averaged channel -/

section Channel

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- A list of gate twirls is bimodular over the matrices fixed by the global twirl, in every sector `(p, p')`. -/
theorem chanList_mul_mul_of_haarCE_fixed (l : List (Edge n))
    {A B : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hA : haarCE p p' α A = A) (hB : haarCE p p' α B = B)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α l (A * X * B) = A * chanList p p' α l X * B := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    have hA' : gateCE p p' α e A = A := by rw [← hA, gateCE_haarCE]
    have hB' : gateCE p p' α e B = B := by rw [← hB, gateCE_haarCE]
    rw [chanList_cons, chanList_cons, (isCondExp_gateCE p p' α e).map_mul_mul_of_fixed hA' hB', ih]

/-- The global twirl is positive. -/
theorem posSemidef_haarCE {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : X.PosSemidef) :
    (haarCE p p' α X).PosSemidef :=
  (isCondExp_haarCE p p' α).posSemidef X hX

/-- If the averaged channel of a gate list is within `δ` of the global twirl in Hilbert–Schmidt norm, it is within a
factor `1 ± δ N` of it on every positive semidefinite matrix, where `N` is the dimension of register and reference. -/
theorem chanList_sandwich (l : List (Edge n)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      hsN (chanList p p' α l X - haarCE p p' α X) ≤ δ ^ 2 * hsN X)
    {Ω : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hΩ : Ω.PosSemidef) :
    (chanList p p' α l Ω - ((1 - δ * Fintype.card (PReg n q p p' × α) : ℝ) : ℂ) • haarCE p p' α Ω).PosSemidef ∧
      (((1 + δ * Fintype.card (PReg n q p p' × α) : ℝ) : ℂ) • haarCE p p' α Ω - chanList p p' α l Ω).PosSemidef :=
  relSandwich_of_contraction (M := chanList p p' α l) (isCondExp_haarCE p p' α)
    (fun _ hX => posSemidef_chanList p p' α l hX) (chanList_haarCE p p' α l)
    (fun _ _ X hA hB => chanList_mul_mul_of_haarCE_fixed p p' α l hA hB X) hδ h hΩ

end Channel

/-! ## Relative error of the Choi matrices -/

/-- A two-sided relative bound with error `a` implies the one with every error `b ≥ a`. -/
theorem relBound_mono {ι : Type*} [Fintype ι] {J J₀ : Matrix ι ι ℂ} (hJ₀ : J₀.PosSemidef) {a b : ℝ} (hab : a ≤ b)
    (h : (J - ((1 - a : ℝ) : ℂ) • J₀).PosSemidef ∧ (((1 + a : ℝ) : ℂ) • J₀ - J).PosSemidef) :
    (J - ((1 - b : ℝ) : ℂ) • J₀).PosSemidef ∧ (((1 + b : ℝ) : ℂ) • J₀ - J).PosSemidef := by
  have hd : (((b - a : ℝ) : ℂ) • J₀).PosSemidef := hJ₀.smul (Complex.zero_le_real.2 (sub_nonneg.2 hab))
  have e1 : ((1 - b : ℝ) : ℂ) = ((1 - a : ℝ) : ℂ) - ((b - a : ℝ) : ℂ) := by
    push_cast
    ring
  have e2 : ((1 + b : ℝ) : ℂ) = ((1 + a : ℝ) : ℂ) + ((b - a : ℝ) : ℂ) := by
    push_cast
    ring
  constructor
  · rw [e1, sub_smul, ← sub_add]
    exact h.1.add hd
  · rw [e2, add_smul, add_sub_right_comm]
    exact h.2.add hd

/-- **Strong relative error from a Hilbert–Schmidt contraction.** If the averaged channel of the gate list `l`
satisfies `‖Φ X − E X‖ ≤ δ ‖X‖` in every sector `p + p' ≤ k`, with a copy of the register as reference, then the
circuit has strong relative error `ε` at order `k` for every `ε ≥ δ q^(2nk)`. -/
theorem strongRelLe_of_chanList_contraction {n q k : ℕ} {ε δ : ℝ} (hq : 1 ≤ q) (hδ : 0 ≤ δ) (l : List (Edge n))
    (h : ∀ p p' : ℕ, p + p' ≤ k →
      ∀ X : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ,
        hsN (chanList p p' (PReg n q p p') l X - haarCE p p' (PReg n q p p') X) ≤ δ ^ 2 * hsN X)
    (hε : δ * ((q : ℝ) ^ (k * n) * (q : ℝ) ^ (k * n)) ≤ ε) :
    StrongRelLe (lawAvg (q := q) l.get) k ε := by
  refine (strongRelLe_lawAvg_iff_circuitAvgC q l k ε).2 fun p p' hpk => ?_
  have hΩ := posSemidef_bellOmega (PReg n q p p')
  have hs := chanList_sandwich p p' (PReg n q p p') l hδ (h p p' hpk) hΩ
  have hN : (Fintype.card (PReg n q p p') : ℝ) ≤ (q : ℝ) ^ (k * n) := card_preg_le hq hpk
  have hc0 : (0 : ℝ) ≤ Fintype.card (PReg n q p p') := Nat.cast_nonneg _
  have hcard : (Fintype.card (PReg n q p p' × PReg n q p p') : ℝ) =
      Fintype.card (PReg n q p p') * Fintype.card (PReg n q p p') := by
    rw [Fintype.card_prod (PReg n q p p') (PReg n q p p'), Nat.cast_mul]
  have hle : δ * (Fintype.card (PReg n q p p' × PReg n q p p') : ℝ) ≤ ε := by
    rw [hcard]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hN hN hc0 (hc0.trans hN)) hδ).trans hε
  rw [secChoi_circuitAvgC, secChoi_haarAvgC]
  exact relBound_mono (posSemidef_haarCE p p' (PReg n q p p') hΩ) hle hs

/-! ## Adaptive experiments -/

/-- **Adaptive experiments.** If the circuit with gate list `l` has strong relative error `ε` at order `k`, then every
outcome of every adaptive experiment with at most `k` queries `U, Uᵀ, U†, Ū` has a probability within a factor `1 ± ε`
of its Haar value. -/
theorem strongRelProbLe_of_circuitAvgC {n q k : ℕ} {ε : ℝ} {l : List (Edge n)}
    (h : StrongRelLe (lawAvg (q := q) l.get) k ε) : StrongRelProbLe (lawAvg (q := q) l.get) k ε :=
  strongRelProbLe_of_strongRelLe (gateMeasure q l.length) (Ψ := circuit l.get) (continuous_circuit l.get) h

end StrongKDesign

end

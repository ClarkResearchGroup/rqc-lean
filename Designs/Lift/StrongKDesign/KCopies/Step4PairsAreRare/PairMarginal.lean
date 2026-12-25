import StrongKDesign.KCopies.Pairs.PairOperators

/-!
# The two-copy marginal of a Haar state without pairs

`tauPair n q` is the maximally mixed state of the complement of the maximally entangled state of two copies of the
register. It is the marginal, on a forward and a conjugate copy, of a Haar-averaged state without pairs.

## Main definitions

* `tauPair n q`; `PairMarg ρ η`: every marginal of `ρ` on a forward and a conjugate copy is within `η` of `tauPair`
  for all effects.

## Main results

* `re_trace_regionEpr_tauPair_le`: the weight of the pair projection of a region `F` in `tauPair`.
* `posSemidef_tauPair`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

namespace SweepColour

variable {n q r r' : ℕ}

/-- The marginal on two copies of a harmonic Haar-invariant state: `(1 - Ω) / (D² - 1)`, `D = q^n`. -/
def tauPair (n q : ℕ) : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ :=
  ((Fintype.card (Reg n q) : ℂ) ^ 2 - 1)⁻¹ •
    (1 - (Fintype.card (Reg n q) : ℂ)⁻¹ • Rqc.eprOp (Reg n q))

/-- Every pair `(forward i, conjugate j)` of `ρ` has marginal within half trace norm `z` of `tauPair`. -/
def PairMarg {α : Type} [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) (z : ℝ) : Prop :=
  ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)) (M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ), M.PosSemidef →
    (1 - M).PosSemidef → (pairLift α i j M * ρ).trace.re ≤ (M * tauPair n q).trace.re + z

theorem two_le_card_reg (hq : 2 ≤ q) (hn : 1 ≤ n) : 2 ≤ Fintype.card (Reg n q) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  calc 2 ≤ q := hq
    _ ≤ q ^ n := Nat.le_self_pow (by omega) q

theorem re_trace_regionEpr_tauPair_le (hq : 2 ≤ q) (hn : 1 ≤ n) (F : Finset (Fin n)) :
    (regionEpr (q := q) F * tauPair n q).trace.re ≤ (((q : ℝ) ^ 2)⁻¹) ^ F.card := by
  have hq1 : 1 ≤ q := by omega
  have hD := two_le_card_reg hq hn
  have hcard : Fintype.card (Reg n q) = q ^ n := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hF : F.card ≤ n := by simpa using Finset.card_le_univ F
  rw [tauPair, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, trace_smul, trace_sub, trace_regionEpr hq1,
    trace_regionEpr_mul_eprOp hq1, hcard]
  set a : ℝ := ((q : ℝ) ^ (n - F.card)) ^ 2 with ha
  set b : ℝ := ((q : ℝ) ^ n) ^ 2 with hb
  have e : ((((q ^ n : ℕ) : ℂ) ^ 2 - 1)⁻¹ • ((((q : ℂ) ^ (n - F.card)) ^ 2) - 1)) =
      (((b - 1)⁻¹ * (a - 1) : ℝ) : ℂ) := by
    rw [ha, hb, smul_eq_mul]
    push_cast
    rfl
  rw [e, Complex.ofReal_re]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqn : (2 : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast (hcard ▸ hD)
  have hb1 : 1 < b := by rw [hb]; nlinarith only [hqn]
  have hab : a = b * (((q : ℝ) ^ 2)⁻¹) ^ F.card := by
    have h1 : (q : ℝ) ^ n = (q : ℝ) ^ (n - F.card) * (q : ℝ) ^ F.card := by
      rw [← pow_add, Nat.sub_add_cancel hF]
    rw [ha, hb, h1, inv_pow, ← pow_mul (q : ℝ) 2, mul_comm 2, pow_mul (q : ℝ) F.card, mul_pow]
    field_simp
  have hu1 : (((q : ℝ) ^ 2)⁻¹) ^ F.card ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hq1)))
  rw [inv_mul_le_iff₀ (by linarith), hab]
  nlinarith only [hu1]

theorem posSemidef_tauPair (hq : 2 ≤ q) (hn : 1 ≤ n) : (tauPair n q).PosSemidef := by
  have hD := two_le_card_reg hq hn
  have hΩ : IsProj (regionEpr (q := q) (Finset.univ : Finset (Fin n))) :=
    ⟨conjTranspose_regionEpr _, regionEpr_mul_self (by omega) _⟩
  rw [tauPair, ← regionEpr_univ]
  refine hΩ.one_sub.posSemidef.smul ?_
  have h2 : (2 : ℝ) ≤ Fintype.card (Reg n q) := by exact_mod_cast hD
  have h4 : (0 : ℝ) ≤ ((Fintype.card (Reg n q) : ℝ) ^ 2 - 1)⁻¹ := inv_nonneg.2 (by nlinarith only [h2])
  have h5 := Complex.zero_le_real.2 h4
  push_cast at h5
  exact h5

end SweepColour

end StrongKDesign

end

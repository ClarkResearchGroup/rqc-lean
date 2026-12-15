import StrongKDesign.Tools.BellDefect.CrossTransfer
import StrongKDesign.RandomEdge.Exp.WeightW
import StrongKDesign.Middle.MixedDischarge

/-!
# The Bell weight after the seed

Sector `(r + 1, r' + 1)`, `Φ^T = annChanW (r + 1) (r' + 1) α w T` for a probability weight `w` on edges.
Averaging `latPair_annChanW_cap` over the `(r + 1)(r' + 1)` pairs gives the bound for `K_A = bellK α A`.

## Main results

* `re_trace_bellK_annChanW_le`: `ParErrLe (iidLawW n q w a) 1 1 η`, `ρ` a state with `(1 - pairProj) ρ = ρ`
  `⟹ re tr(K_A Φ^{a+t} ρ) ≤ u_A + η`;
* `re_trace_bellK_annChanW_mixId_le`: the same for the input `mixId δ ρ`, with right side `u_A + η + δ`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The average of the pair bounds is a bound for `K_A`. -/
theorem re_trace_bellK_mul_le_of_pair (A : Finset (Fin n))
    {Y : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} {c : ℝ}
    (h : ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)), (latPair α A i j * Y).trace.re ≤ c) :
    (bellK α A * Y).trace.re ≤ c := by
  have hP : (0 : ℝ) < (((r + 1) * (r' + 1) : ℕ) : ℝ) := by positivity
  have hc : ((((r + 1) * (r' + 1) : ℕ) : ℂ))⁻¹ = (((((r + 1) * (r' + 1) : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  have hsum : (∑ i, ∑ j, (latPair α A i j * Y).trace.re) ≤ ∑ _i : Fin (r + 1), ∑ _j : Fin (r' + 1), c :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  have hcard : (∑ _i : Fin (r + 1), ∑ _j : Fin (r' + 1), c) = (((r + 1) * (r' + 1) : ℕ) : ℝ) * c := by
    simp [Finset.sum_const, Finset.card_univ]
    ring
  have e : (bellK α A * Y).trace.re =
      ((((r + 1) * (r' + 1) : ℕ) : ℝ)⁻¹) * ∑ i, ∑ j, (latPair α A i j * Y).trace.re := by
    rw [bellK, Matrix.smul_mul, trace_smul, hc, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1
    simp [Matrix.sum_mul, trace_sum, Complex.re_sum]
  rw [e]
  calc _ ≤ ((((r + 1) * (r' + 1) : ℕ) : ℝ)⁻¹) * ((((r + 1) * (r' + 1) : ℕ) : ℝ) * c) := by
        apply mul_le_mul_of_nonneg_left (hsum.trans hcard.le) (inv_nonneg.2 hP.le)
    _ = c := by field_simp

/-- `re tr(K_A Y) ≤ re tr Y` for positive semidefinite `Y`. -/
theorem re_trace_bellK_mul_le_trace (hq : 1 ≤ q) (A : Finset (Fin n))
    {Y : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hY : Y.PosSemidef) :
    (bellK α A * Y).trace.re ≤ Y.trace.re := by
  refine re_trace_bellK_mul_le_of_pair A fun i j => ?_
  have h0 := Rqc.re_trace_mul_nonneg (posSemidef_one_sub_latPair α hq A i j) hY
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at h0
  linarith

/-- The weight of the Bell defect `K_A` after `a + t` gates. -/
theorem re_trace_bellK_annChanW_le (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {a : ℕ} {η : ℝ} (hW : ParErrLe (iidLawW n q w a) 1 1 η) (t : ℕ)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) (A : Finset (Fin n)) :
    (bellK α A * annChanW (r + 1) (r' + 1) α w (a + t) ρ).trace.re ≤ bellU q A + η := by
  refine re_trace_bellK_mul_le_of_pair A fun i j => ?_
  have h := latPair_annChanW_cap hq hw1 (parErrLe11_iidLawW_add hw0 hw1 hW (b := t)) hρ hQ A i j
  rw [bellU, ← one_div]
  exact h

/-- The same for the input `mixId δ ρ`. -/
theorem re_trace_bellK_annChanW_mixId_le (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {a : ℕ} {η : ℝ} (hW : ParErrLe (iidLawW n q w a) 1 1 η) (t : ℕ)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (A : Finset (Fin n)) :
    (bellK α A * annChanW (r + 1) (r' + 1) α w (a + t) (Rqc.mixId δ ρ)).trace.re ≤
      bellU q A + η + δ := by
  have : Nonempty α := nonempty_of_trace_re_eq_one hρ.2
  have : NeZero q := ⟨by omega⟩
  have hN : (0 : ℝ) < Fintype.card (PReg n q (r + 1) (r' + 1) × α) := by
    exact_mod_cast Fintype.card_pos
  set Ψ := annChanW (n := n) (q := q) (r + 1) (r' + 1) α w (a + t) with hΨ
  have hsplit : Ψ (Rqc.mixId δ ρ) = (1 - δ) • Ψ ρ +
      (δ / Fintype.card (PReg n q (r + 1) (r' + 1) × α)) • Ψ 1 := by
    rw [Rqc.mixId, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  have hA := re_trace_bellK_annChanW_le hq hw0 hw1 hW t hρ hQ A
  have hA0 : 0 ≤ (bellK α A * Ψ ρ).trace.re :=
    Rqc.re_trace_mul_nonneg (posSemidef_bellK (α := α) (by omega) A)
      (posSemidef_annChanW _ _ α _ hw0 _ hρ.1)
  have hB : (bellK α A * Ψ 1).trace.re ≤ (Fintype.card (PReg n q (r + 1) (r' + 1) × α) : ℝ) := by
    refine (re_trace_bellK_mul_le_trace (by omega) A
      (posSemidef_annChanW _ _ α _ hw0 _ Matrix.PosSemidef.one)).trans ?_
    rw [trace_annChanW _ _ α _ hw1, trace_one, Complex.natCast_re]
  rw [hsplit, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
    Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  have h1 : (1 - δ) * (bellK α A * Ψ ρ).trace.re ≤ (1 - δ) * (bellU q A + η) :=
    mul_le_mul_of_nonneg_left hA (by linarith)
  have h2 : δ / Fintype.card (PReg n q (r + 1) (r' + 1) × α) * (bellK α A * Ψ 1).trace.re ≤ δ := by
    calc _ ≤ δ / Fintype.card (PReg n q (r + 1) (r' + 1) × α) *
          Fintype.card (PReg n q (r + 1) (r' + 1) × α) :=
          mul_le_mul_of_nonneg_left hB (div_nonneg hδ0 hN.le)
      _ = δ := div_mul_cancel₀ _ hN.ne'
  nlinarith [mul_nonneg hδ0 (hA0.trans hA)]

end StrongKDesign

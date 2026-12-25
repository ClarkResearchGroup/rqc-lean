import StrongKDesign.Tools.BellDefect.Defect
import RqcLean.Entropy.Weighted.Hellinger
import RqcLean.Matrix.Factorization
import RqcLean.Entropy.Weighted.Twirl

/-!
# Transfer of the Bell-weighted divergence across one crossing gate

For a group twirl `T`, twirling only the first argument of `re tr(W f(x, y))` or `U_W(x, y)` moves the twirl onto the
weight (`wdiv_groupTwirl_left_le`, `whell_groupTwirl_left_le` in `RqcLean/Entropy/Weighted/Twirl.lean`; `f = drelDens`,
`U_W = whell`). Here this is applied to the gate twirl `E_e` and the Bell weights, in the sector `(r + 1, r' + 1)`.

For an edge `e = (x, y)` with `x ∈ A`, `y ∉ A`,
`c₋ = 1/(q² + 1)`, `c₊ = q²/(q² + 1)` and `τ ∈ bellAdm α (A ∪ {y})`:

* **`bellV_gateCE_cross_le`**: `V_A(E_e ρ, τ) ≤ c₋ V_{A∖{x}}(ρ, τ) + c₊ V_{A∪{y}}(ρ, τ)`;
* **`bellH_gateCE_cross_le`**: `h_A(E_e ρ) ≤` the same right-hand side;
* **`whell_bellK_gateCE_cross_le`**: `U_{K_A}(E_e ρ, τ) ≤ c₋ U_{K_{A∖{x}}}(ρ, τ) + c₊ U_{K_{A∪{y}}}(ρ, τ)`;

and the primed versions for the other orientation of the edge. On the way: `bellAdm_mono` (`bellAdm α L ⊆
bellAdm α B` for `B ⊆ L`), `gateCE_of_mem_bellAdm` (an element of `bellAdm α L` is fixed by `E_e` for an edge
inside `L`), `posSemidef_bellK`.
-/

noncomputable section

/-! ## The Bell transfer at a crossing -/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q : ℕ}

section Bell

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- **Monotonicity of the admissible sets**: `bellAdm α L ⊆ bellAdm α B` for `B ⊆ L`. -/
theorem bellAdm_mono (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L) :
    bellAdm (q := q) (r := r) (r' := r') α L ⊆ bellAdm α B := fun τ hτ =>
  ⟨hτ.1, by
    have e := latIndepCE_latIndepCE_of_subset (q := q) (r + 1) (r' + 1) α hq h τ
    rwa [hτ.2] at e⟩

/-- An element of `bellAdm α L` is fixed by `E_e` for an edge with both endpoints in `L`. -/
theorem gateCE_of_mem_bellAdm (e : Edge n) {L : Finset (Fin n)} (h₁ : e.1.1 ∈ L) (h₂ : e.1.2 ∈ L) {τ : LatM}
    (hτ : τ ∈ bellAdm α L) : gateCE (r + 1) (r' + 1) α e τ = τ := by
  rw [← regionCE_of_mem_bellAdm hτ]
  exact gateCE_regionCE _ _ α e h₁ h₂ τ

/-- An element of `bellAdm α L` commutes with the gate unitaries of an edge inside `L`. -/
theorem commute_gateRep_of_mem_bellAdm (e : Edge n) {L : Finset (Fin n)} (h₁ : e.1.1 ∈ L) (h₂ : e.1.2 ∈ L)
    {τ : LatM} (hτ : τ ∈ bellAdm α L) (g : UG (Fin q × Fin q)) :
    Commute (((parRepA (r + 1) (r' + 1) α).comp (gateRep e) g : LatM)) τ := by
  have h := inRepCommutant_groupTwirl (haar (Fin q × Fin q)) ((parRepA (r + 1) (r' + 1) α).comp (gateRep e)) τ g
  have hf : gateCE (r + 1) (r' + 1) α e τ = τ := gateCE_of_mem_bellAdm e h₁ h₂ hτ
  rw [gateCE] at hf
  rw [hf] at h
  exact h

theorem posSemidef_bellK (hq : 1 ≤ q) (A : Finset (Fin n)) :
    (bellK (q := q) (r := r) (r' := r') α A).PosSemidef := by
  have h := posSemidef_bellW (q := q) (r := r) (r' := r') (α := α) hq (le_refl (0 : ℝ)) A
  simpa [bellW] using h

omit [DecidableEq α] in
theorem re_trace_smul_add_smul_mul (X Y M : LatM) (a b : ℝ) :
    (((a : ℂ) • X + (b : ℂ) • Y) * M).trace.re = a * (X * M).trace.re + b * (Y * M).trace.re := by
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul, trace_smul, Complex.add_re,
    smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

theorem cross_coeffs (q : ℕ) :
    ((q : ℂ) ^ 2 + 1)⁻¹ = ((((q : ℝ) ^ 2 + 1)⁻¹ : ℝ) : ℂ) ∧
      (q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1) = ((((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1)) : ℝ) : ℂ) := by
  constructor <;> push_cast <;> rfl

/-- `E_e(Y)` as a group twirl, `Y` arbitrary, and the gate twirl preserves positive definiteness. -/
theorem posDef_gateCE (e : Edge n) {ρ : LatM} (hρ : ρ.PosDef) : (gateCE (r + 1) (r' + 1) α e ρ).PosDef :=
  (isCondExp_gateCE _ _ α e).posDef hρ

/-- **(Th) Transfer of `V` at a crossing**: for `e = (x, y)` with `x ∈ A`, `y ∉ A` and `τ ∈ bellAdm α (A ∪ {y})`,
`V_A(E_e ρ, τ) ≤ c₋ V_{A∖{x}}(ρ, τ) + c₊ V_{A∪{y}}(ρ, τ)`. -/
theorem bellV_gateCE_cross_le (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) (e : Edge n) {A : Finset (Fin n)}
    (hx : e.1.1 ∈ A) (hy : e.1.2 ∉ A) {ρ τ : LatM} (hρ : ρ.PosDef) (hτ : τ ∈ bellAdm α (insert e.1.2 A)) :
    bellV α R A (gateCE (r + 1) (r' + 1) α e ρ) τ ≤
      ((q : ℝ) ^ 2 + 1)⁻¹ * bellV α R (A.erase e.1.1) ρ τ +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellV α R (insert e.1.2 A) ρ τ := by
  have hq1 : 1 ≤ q := by omega
  have hτA : τ ∈ bellAdm α A := bellAdm_mono hq1 (Finset.subset_insert _ _) hτ
  have h := Rqc.wdiv_groupTwirl_left_le (haar (Fin q × Fin q)) ((parRepA (r + 1) (r' + 1) α).comp (gateRep e))
    (posSemidef_bellW hq1 hR A) hρ hτ.1 (commute_bellW_of_mem_bellAdm hq1 R hτA)
    (commute_gateRep_of_mem_bellAdm e (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self _ _) hτ)
  have hW := gateCE_bellW_cross (r := r) (r' := r') α hq e hx hy R
  rw [gateCE, (cross_coeffs q).1, (cross_coeffs q).2] at hW
  unfold bellV
  rw [← re_trace_smul_add_smul_mul, ← hW]
  exact h

/-- **(Th) for `h_A`**: `h_A(E_e ρ) ≤ c₋ V_{A∖{x}}(ρ, τ) + c₊ V_{A∪{y}}(ρ, τ)`. -/
theorem bellH_gateCE_cross_le (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) (e : Edge n) {A : Finset (Fin n)}
    (hx : e.1.1 ∈ A) (hy : e.1.2 ∉ A) {ρ τ : LatM} (hρ : ρ.PosDef) (hτ : τ ∈ bellAdm α (insert e.1.2 A)) :
    bellH α R A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      ((q : ℝ) ^ 2 + 1)⁻¹ * bellV α R (A.erase e.1.1) ρ τ +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellV α R (insert e.1.2 A) ρ τ :=
  (bellH_le (by omega) hR (posDef_gateCE e hρ) (bellAdm_mono (by omega) (Finset.subset_insert _ _) hτ)).trans
    (bellV_gateCE_cross_le hq hR e hx hy hρ hτ)

/-- **(Tg) Transfer of the weighted Hellinger distance at a crossing**:
`U_{K_A}(E_e ρ, τ) ≤ c₋ U_{K_{A∖{x}}}(ρ, τ) + c₊ U_{K_{A∪{y}}}(ρ, τ)`. -/
theorem whell_bellK_gateCE_cross_le (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)}
    (hx : e.1.1 ∈ A) (hy : e.1.2 ∉ A) {ρ τ : LatM} (hρ : ρ.PosDef) (hτ : τ ∈ bellAdm α (insert e.1.2 A)) :
    whell (bellK α A) (gateCE (r + 1) (r' + 1) α e ρ) τ ≤
      ((q : ℝ) ^ 2 + 1)⁻¹ * whell (bellK α (A.erase e.1.1)) ρ τ +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * whell (bellK α (insert e.1.2 A)) ρ τ := by
  have hq1 : 1 ≤ q := by omega
  have hτA : τ ∈ bellAdm α A := bellAdm_mono hq1 (Finset.subset_insert _ _) hτ
  have h := Rqc.whell_groupTwirl_left_le (haar (Fin q × Fin q)) ((parRepA (r + 1) (r' + 1) α).comp (gateRep e))
    (posSemidef_bellK hq1 A) hρ hτ.1 (commute_bellK_of_latIndepCE α hq1 hτA.2)
    (commute_gateRep_of_mem_bellAdm e (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self _ _) hτ)
  have hK := gateCE_bellK_cross (r := r) (r' := r') α hq e hx hy
  rw [gateCE, (cross_coeffs q).1, (cross_coeffs q).2] at hK
  unfold whell
  rw [← re_trace_smul_add_smul_mul, ← hK]
  exact h

/-- `bellV_gateCE_cross_le` for the other orientation of the edge (`e.1.2 ∈ A`, `e.1.1 ∉ A`). -/
theorem bellV_gateCE_cross_le' (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) (e : Edge n) {A : Finset (Fin n)}
    (hy : e.1.2 ∈ A) (hx : e.1.1 ∉ A) {ρ τ : LatM} (hρ : ρ.PosDef) (hτ : τ ∈ bellAdm α (insert e.1.1 A)) :
    bellV α R A (gateCE (r + 1) (r' + 1) α e ρ) τ ≤
      ((q : ℝ) ^ 2 + 1)⁻¹ * bellV α R (A.erase e.1.2) ρ τ +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellV α R (insert e.1.1 A) ρ τ := by
  rw [← gateCE_revEdge]
  exact bellV_gateCE_cross_le hq hR (revEdge e) hy hx hρ hτ

/-- `bellH_gateCE_cross_le` for the other orientation of the edge. -/
theorem bellH_gateCE_cross_le' (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) (e : Edge n) {A : Finset (Fin n)}
    (hy : e.1.2 ∈ A) (hx : e.1.1 ∉ A) {ρ τ : LatM} (hρ : ρ.PosDef) (hτ : τ ∈ bellAdm α (insert e.1.1 A)) :
    bellH α R A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      ((q : ℝ) ^ 2 + 1)⁻¹ * bellV α R (A.erase e.1.2) ρ τ +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellV α R (insert e.1.1 A) ρ τ := by
  rw [← gateCE_revEdge]
  exact bellH_gateCE_cross_le hq hR (revEdge e) hy hx hρ hτ

/-- `whell_bellK_gateCE_cross_le` for the other orientation of the edge. -/
theorem whell_bellK_gateCE_cross_le' (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)}
    (hy : e.1.2 ∈ A) (hx : e.1.1 ∉ A) {ρ τ : LatM} (hρ : ρ.PosDef) (hτ : τ ∈ bellAdm α (insert e.1.1 A)) :
    whell (bellK α A) (gateCE (r + 1) (r' + 1) α e ρ) τ ≤
      ((q : ℝ) ^ 2 + 1)⁻¹ * whell (bellK α (A.erase e.1.2)) ρ τ +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * whell (bellK α (insert e.1.1 A)) ρ τ := by
  rw [← gateCE_revEdge]
  exact whell_bellK_gateCE_cross_le hq (revEdge e) hy hx hρ hτ

end Bell

end StrongKDesign

end

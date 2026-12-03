import RqcLean.Entropy.BlockFactor

/-!
# Block factorisation from a spectral gap

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), Lemma 4.3, abstract part; roadmap
`Notes/plans/ROADMAP_no_hypotheses.md`, milestone P4. The block factorisation `Drel_condExp_le_avg_blockK`
(`RqcLean/Entropy/BlockFactor.lean`) needs the Hilbert–Schmidt contraction `‖(Φ − F) X‖ ≤ λ ‖X‖` of the averaged
map `Φ = M⁻¹ Σᵢ Eᵢ`. This file derives it from a **gap** of the conditional expectations,

  `Δ ⟨X, (id − F) X⟩ ≤ Σᵢ ⟨X, (id − Eᵢ) X⟩` for all `X`  (`⟨X, Y⟩ = re tr(X† Y)`),

with `λ = max(1 − Δ/M, 0)` (`hsRe_avgMap_sub_le`), and evaluates the coefficient of the block factorisation with
`λ ≤ exp(−Δ/M)`: `4 max(1, ⌈ln(4C)/(2 ln(1/λ))⌉)/M ≤ 2 ln(4C)/Δ + 4/M`.

## Main results

* `hsRe` (the real Hilbert–Schmidt pairing), `hsRe_condExp` (conditional expectations are self-adjoint for it),
  `sq_hsRe_le` (Cauchy–Schwarz for a positive self-adjoint map).
* `hsRe_avgMap_sub_le`: gap `Δ` ⟹ `‖(Φ − F) X‖²_HS ≤ max(1 − Δ/M, 0)² ‖X‖²_HS`, for conditional expectations
  `Eᵢ, F` with `Eᵢ ∘ F = F`.
* `Drel_condExp_le_of_gap`, `Drel_groupTwirl_le_of_gap`: for `0 < Δ`, `C ≥ 1` (`ρ ≤ C F ρ`, resp.
  `C ≥ twirlDim π`) and a density matrix `ρ ≻ 0`:
  `D(ρ‖F ρ) ≤ (2 ln(4C)/Δ + 4/M) Σᵢ D(ρ‖Eᵢ ρ)`.
* `trace_conjTranspose_mul_eq_sum`: `tr(X† Y) = Σ_{(a, b)} conj(X_{ab}) Y_{ab}`.
-/

noncomputable section

namespace Rqc

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker

/-! ## The Hilbert–Schmidt pairing as a sum over entries -/

section Entries

variable {ι : Type*} [Fintype ι]

/-- `tr(X† Y) = Σ_{(a, b)} conj(X_{ab}) Y_{ab}`. -/
theorem trace_conjTranspose_mul_eq_sum (X Y : Matrix ι ι ℂ) :
    (Xᴴ * Y).trace = ∑ p : ι × ι, star (X p.1 p.2) * Y p.1 p.2 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

end Entries

/-! ## The real Hilbert–Schmidt pairing -/

section HS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- The real Hilbert–Schmidt pairing `⟨X, Y⟩ = re tr(X† Y)`. -/
def hsRe (X Y : Mat) : ℝ := (Xᴴ * Y).trace.re

omit [DecidableEq ι] in
theorem hsRe_symm (X Y : Mat) : hsRe X Y = hsRe Y X := by
  unfold hsRe
  have h : (Yᴴ * X).trace = star ((Xᴴ * Y).trace) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

omit [DecidableEq ι] in
theorem hsRe_self_nonneg (X : Mat) : 0 ≤ hsRe X X :=
  (Complex.nonneg_iff.1 (posSemidef_conjTranspose_mul_self X).trace_nonneg).1

omit [DecidableEq ι] in
theorem hsRe_add_left (X Y Z : Mat) : hsRe (X + Y) Z = hsRe X Z + hsRe Y Z := by
  simp [hsRe, conjTranspose_add, Matrix.add_mul, trace_add]

omit [DecidableEq ι] in
theorem hsRe_add_right (X Y Z : Mat) : hsRe X (Y + Z) = hsRe X Y + hsRe X Z := by
  simp [hsRe, Matrix.mul_add, trace_add]

omit [DecidableEq ι] in
theorem hsRe_sub_right (X Y Z : Mat) : hsRe X (Y - Z) = hsRe X Y - hsRe X Z := by
  simp [hsRe, Matrix.mul_sub, trace_sub]

omit [DecidableEq ι] in
theorem hsRe_sub_left (X Y Z : Mat) : hsRe (X - Y) Z = hsRe X Z - hsRe Y Z := by
  simp [hsRe, conjTranspose_sub, Matrix.sub_mul, trace_sub]

omit [DecidableEq ι] in
theorem hsRe_smul_left (c : ℝ) (X Y : Mat) : hsRe ((c : ℂ) • X) Y = c * hsRe X Y := by
  simp [hsRe, conjTranspose_smul, Matrix.smul_mul, trace_smul]

omit [DecidableEq ι] in
theorem hsRe_smul_right (c : ℝ) (X Y : Mat) : hsRe X ((c : ℂ) • Y) = c * hsRe X Y := by
  simp [hsRe, Matrix.mul_smul, trace_smul]

/-- A conditional expectation is self-adjoint for the Hilbert–Schmidt pairing. -/
theorem hsRe_condExp {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (X Y : Mat) : hsRe (E X) Y = hsRe X (E Y) := by
  unfold hsRe
  rw [← hE.map_conjTranspose, hE.trace_mul]

/-- `⟨X, E X⟩ = ‖E X‖² ≥ 0` for a conditional expectation. -/
theorem hsRe_condExp_nonneg {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (X : Mat) : 0 ≤ hsRe X (E X) := by
  rw [← hE.idem X, ← hsRe_condExp hE]
  exact hsRe_self_nonneg _

omit [DecidableEq ι] in
/-- **Cauchy–Schwarz** for a self-adjoint positive map `A`: `⟨Y, A Z⟩² ≤ ⟨Y, A Y⟩ ⟨Z, A Z⟩`. -/
theorem sq_hsRe_le {A : Mat →ₗ[ℂ] Mat} (hSA : ∀ Y Z, hsRe (A Y) Z = hsRe Y (A Z))
    (hpos : ∀ Y, 0 ≤ hsRe Y (A Y)) (Y Z : Mat) : hsRe Y (A Z) ^ 2 ≤ hsRe Y (A Y) * hsRe Z (A Z) := by
  have hsym : hsRe Z (A Y) = hsRe Y (A Z) := by rw [← hSA, hsRe_symm]
  have hq : ∀ x : ℝ, 0 ≤ hsRe Z (A Z) * (x * x) + 2 * hsRe Y (A Z) * x + hsRe Y (A Y) := by
    intro x
    have h := hpos (Y + (x : ℂ) • Z)
    rw [map_add, map_smul, hsRe_add_left, hsRe_add_right, hsRe_add_right, hsRe_smul_left, hsRe_smul_left,
      hsRe_smul_right, hsRe_smul_right, hsym] at h
    nlinarith [h]
  have h := discrim_le_zero hq
  unfold discrim at h
  nlinarith [h]

end HS

/-! ## From a gap to a contraction -/

section Gap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
local notation "Mat" => Matrix ι ι ℂ

/-- **Gap ⟹ contraction.** Let `Eᵢ` (`i < M`) and `F` be conditional expectations with `Eᵢ ∘ F = F`, and suppose
`Δ ⟨X, X − F X⟩ ≤ Σᵢ ⟨X, X − Eᵢ X⟩` for every `X`. Then `Φ = M⁻¹ Σᵢ Eᵢ` satisfies
`‖(Φ − F) X‖²_HS ≤ max(1 − Δ/M, 0)² ‖X‖²_HS`. -/
theorem hsRe_avgMap_sub_le (hM : 0 < M) {E : Fin M → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i))
    {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) (hEF : ∀ i X, E i (F X) = F X) {Δ : ℝ}
    (hgap : ∀ X : Mat, Δ * (Xᴴ * (X - F X)).trace.re ≤ ∑ i, (Xᴴ * (X - E i X)).trace.re) (X : Mat) :
    (((avgMap E - F) X)ᴴ * (avgMap E - F) X).trace.re ≤ max (1 - Δ / M) 0 ^ 2 * (Xᴴ * X).trace.re := by
  set A : Mat →ₗ[ℂ] Mat := avgMap E - F with hAdef
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hA : IsBimodSA F A := (isBimodSA_avgMap hE hEF).sub (hF.isBimodSA hF.idem)
  have hSA : ∀ Y Z, hsRe (A Y) Z = hsRe Y (A Z) := fun Y Z => by
    unfold hsRe
    rw [← hA.map_conjTranspose, hA.trace_mul]
  have hAF : ∀ Y, A (F Y) = 0 := fun Y => by
    rw [hAdef, LinearMap.sub_apply, avgMap_apply_of_fixed hM (fun i => hEF i Y), hF.idem, sub_self]
  have hPhi : ∀ Y Z, hsRe Y (avgMap E Z) = (M : ℝ)⁻¹ * ∑ i, hsRe Y (E i Z) := fun Y Z => by
    unfold hsRe
    rw [avgMap_apply, Matrix.mul_sum, trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
  have hAapp : ∀ Y Z, hsRe Y (A Z) = hsRe Y (avgMap E Z) - hsRe Y (F Z) := fun Y Z => by
    rw [hAdef, LinearMap.sub_apply, hsRe_sub_right]
  -- `F (Y − F Y) = 0`
  have hFP : ∀ Y, F (Y - F Y) = 0 := fun Y => by rw [map_sub, hF.idem, sub_self]
  -- positivity of `A`
  have hpos : ∀ Y, 0 ≤ hsRe Y (A Y) := fun Y => by
    have hAP : A (Y - F Y) = A Y := by rw [map_sub, hAF, sub_zero]
    have h1 : hsRe Y (A Y) = hsRe (Y - F Y) (A (Y - F Y)) :=
      calc hsRe Y (A Y) = hsRe Y (A (Y - F Y)) := by rw [hAP]
        _ = hsRe (A Y) (Y - F Y) := (hSA Y (Y - F Y)).symm
        _ = hsRe (A (Y - F Y)) (Y - F Y) := by rw [hAP]
        _ = hsRe (Y - F Y) (A (Y - F Y)) := hSA _ _
    rw [h1, hAapp, hFP, hPhi]
    have h0 : hsRe (Y - F Y) (0 : Mat) = 0 := by simp [hsRe]
    rw [h0, sub_zero]
    exact mul_nonneg (inv_nonneg.2 hMpos.le)
      (Finset.sum_nonneg fun i _ => hsRe_condExp_nonneg (hE i) (Y - F Y))
  -- the quantities `g = ⟨Y, Y − F Y⟩ ∈ [0, ‖Y‖²]`
  have hg0 : ∀ Y, 0 ≤ hsRe Y (Y - F Y) := fun Y => by
    have h : hsRe Y (Y - F Y) = hsRe (Y - F Y) (Y - F Y) := by
      rw [hsRe_sub_left _ _ (Y - F Y), hsRe_condExp hF, hFP]
      simp [hsRe]
    rw [h]
    exact hsRe_self_nonneg _
  have hgN : ∀ Y, hsRe Y (Y - F Y) ≤ hsRe Y Y := fun Y => by
    rw [hsRe_sub_right]
    linarith [hsRe_condExp_nonneg hF Y]
  -- the gap bound `⟨Y, A Y⟩ ≤ (1 − Δ/M) ⟨Y, Y − F Y⟩`
  have hup : ∀ Y, hsRe Y (A Y) ≤ (1 - Δ / M) * hsRe Y (Y - F Y) := fun Y => by
    have hg := hgap Y
    have hsum : ∑ i, (Yᴴ * (Y - E i Y)).trace.re = M * hsRe Y Y - ∑ i, hsRe Y (E i Y) := by
      have : ∀ i, (Yᴴ * (Y - E i Y)).trace.re = hsRe Y Y - hsRe Y (E i Y) := fun i => hsRe_sub_right _ _ _
      simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum] at hg
    change Δ * hsRe Y (Y - F Y) ≤ _ at hg
    rw [hsRe_sub_right] at hg
    rw [hAapp, hPhi, hsRe_sub_right]
    have hMi : (M : ℝ)⁻¹ * M = 1 := inv_mul_cancel₀ hMpos.ne'
    have key : (1 - Δ / M) * (hsRe Y Y - hsRe Y (F Y)) - ((M : ℝ)⁻¹ * (∑ i, hsRe Y (E i Y)) - hsRe Y (F Y))
        = (M : ℝ)⁻¹ * (M * hsRe Y Y - (∑ i, hsRe Y (E i Y)) - Δ * (hsRe Y Y - hsRe Y (F Y))) := by
      rw [div_eq_mul_inv]
      linear_combination (-(hsRe Y Y)) * hMi
    have : 0 ≤ (M : ℝ)⁻¹ * (M * hsRe Y Y - (∑ i, hsRe Y (E i Y)) - Δ * (hsRe Y Y - hsRe Y (F Y))) :=
      mul_nonneg (inv_nonneg.2 hMpos.le) (by linarith)
    linarith
  set μ := max (1 - Δ / M) 0
  have hμ0 : 0 ≤ μ := le_max_right _ _
  have hle : ∀ Y, hsRe Y (A Y) ≤ μ * hsRe Y Y := fun Y => by
    refine (hup Y).trans ?_
    rcases le_total 0 (1 - Δ / M) with h | h
    · exact (mul_le_mul_of_nonneg_left (hgN Y) h).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hsRe_self_nonneg Y))
    · exact (mul_nonpos_of_nonpos_of_nonneg h (hg0 Y)).trans (mul_nonneg hμ0 (hsRe_self_nonneg Y))
  -- Cauchy–Schwarz with `Y = A X`, `Z = X`
  change hsRe (A X) (A X) ≤ μ ^ 2 * hsRe X X
  set t := hsRe (A X) (A X)
  have ht0 : 0 ≤ t := hsRe_self_nonneg _
  have hcs := sq_hsRe_le hSA hpos (A X) X
  have h1 := hle (A X)
  have h2 := hle X
  have hprod : t ^ 2 ≤ (μ * t) * (μ * hsRe X X) :=
    hcs.trans (mul_le_mul h1 h2 (hpos X) (mul_nonneg hμ0 ht0))
  rcases eq_or_lt_of_le ht0 with h | h
  · rw [← h]
    exact mul_nonneg (sq_nonneg _) (hsRe_self_nonneg X)
  · refine le_of_mul_le_mul_left ?_ h
    nlinarith [hprod]

/-- **Block factorisation from a gap.** Let `Eᵢ` (`i < M`) and `F` be conditional expectations with
`Eᵢ ∘ F = F`, and `Δ ⟨X, X − F X⟩ ≤ Σᵢ ⟨X, X − Eᵢ X⟩` for every `X`, with `Δ > 0`. For a density matrix `ρ ≻ 0`
with `ρ ≤ C F ρ`, `C ≥ 1`: `D(ρ‖F ρ) ≤ (2 ln(4C)/Δ + 4/M) Σᵢ D(ρ‖Eᵢ ρ)`. -/
theorem Drel_condExp_le_of_gap (hM : 0 < M) {E : Fin M → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i))
    {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) (hEF : ∀ i X, E i (F X) = F X) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ X : Mat, Δ * (Xᴴ * (X - F X)).trace.re ≤ ∑ i, (Xᴴ * (X - E i X)).trace.re)
    {C : ℝ} (hC : 1 ≤ C) {ρ : Mat} (hρ : ρ.PosDef) (hρ1 : ρ.trace.re = 1) (hρC : (C • F ρ - ρ).PosSemidef) :
    Drel ρ (F ρ) ≤ (2 * Real.log (4 * C) / Δ + 4 / M) * ∑ i, Drel ρ (E i ρ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hx : 0 < Δ / M := div_pos hΔ hMpos
  set lam := Real.exp (-(Δ / M))
  have hlam0 : 0 ≤ lam := (Real.exp_pos _).le
  have hlam1 : lam < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have hμ : max (1 - Δ / M) 0 ≤ lam := max_le (by linarith [Real.add_one_le_exp (-(Δ / M))]) hlam0
  have hS : ∀ X : Mat, (((avgMap E - F) X)ᴴ * (avgMap E - F) X).trace.re ≤ lam ^ 2 * (Xᴴ * X).trace.re :=
    fun X => (hsRe_avgMap_sub_le hM hE hF hEF hgap X).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) hμ 2) (hsRe_self_nonneg X))
  have h := Drel_condExp_le_avg_blockK hM hE hF hEF hlam0 hlam1 hS hC hρ hρC
  have hsum : 0 ≤ ∑ i, Drel ρ (E i ρ) := Finset.sum_nonneg fun i _ =>
    Drel_nonneg hρ.posSemidef ((hE i).posDef hρ) hρ1 (by rw [(hE i).trace]; exact hρ1)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hsum)
  -- the coefficient
  have hlog : Real.log (1 / lam) = Δ / M := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hL0 : 0 ≤ Real.log (4 * C) := Real.log_nonneg (by linarith)
  set x := Real.log (4 * C) / (2 * (Δ / M)) with hxdef
  have hx0 : 0 ≤ x := div_nonneg hL0 (by positivity)
  have hK : (blockK C lam : ℝ) ≤ x + 1 := by
    unfold blockK
    rw [hlog, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hx0).le
  calc 4 * (blockK C lam : ℝ) / M ≤ 4 * (x + 1) / M := by gcongr
    _ = 2 * Real.log (4 * C) / Δ + 4 / M := by
      rw [hxdef]
      field_simp
      ring

end Gap

/-! ## Group twirls -/

section GroupTwirl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [MeasurableMul G] [μ.IsMulLeftInvariant]
  {M : ℕ}
local notation "Mat" => Matrix ι ι ℂ

/-- **Block factorisation onto a group twirl from a gap.** `F` is the twirl of a continuous unitary representation
`π`, `Eᵢ` (`i < M`) are conditional expectations fixing the range of `F`, and
`Δ ⟨X, X − F X⟩ ≤ Σᵢ ⟨X, X − Eᵢ X⟩` with `Δ > 0`. For `C ≥ max(1, twirlDim π)` and a density matrix `ρ ≻ 0`:
`D(ρ‖F ρ) ≤ (2 ln(4C)/Δ + 4/M) Σᵢ D(ρ‖Eᵢ ρ)`. -/
theorem Drel_groupTwirl_le_of_gap (π : G →ₜ* Matrix.unitaryGroup ι ℂ) (hM : 0 < M)
    {E : Fin M → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i))
    (hEF : ∀ i X, E i (groupTwirl μ π X) = groupTwirl μ π X) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ X : Mat, Δ * (Xᴴ * (X - groupTwirl μ π X)).trace.re ≤ ∑ i, (Xᴴ * (X - E i X)).trace.re)
    {C : ℝ} (hC : 1 ≤ C) (hCD : (twirlDim π : ℝ) ≤ C) {ρ : Mat} (hρ : ρ.PosDef) (hρ1 : ρ.trace.re = 1) :
    Drel ρ (groupTwirl μ π ρ) ≤ (2 * Real.log (4 * C) / Δ + 4 / M) * ∑ i, Drel ρ (E i ρ) :=
  Drel_condExp_le_of_gap hM hE (isCondExp_groupTwirl μ π) hEF hΔ hgap hC hρ hρ1
    (posSemidef_smul_groupTwirl_sub_of_le μ π hCD hρ.posSemidef)

end GroupTwirl

end Rqc

end

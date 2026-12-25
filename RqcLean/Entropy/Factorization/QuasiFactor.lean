import RqcLean.Entropy.BkmPath
import RqcLean.Entropy.DPI
import RqcLean.Channel.Choi

/-!
# Multiplicative quasi-factorization of the relative entropy

Gao–Junge–LaRacuente–Li (arXiv 2209.11684, Lemma 2.3 and its positive-map form, Section 6): let `E` be a
conditional expectation and `Ψ` a trace-preserving linear map with `Ψ ∘ E = E` and the two-sided order sandwich
`(1 − δ) E ≤ Ψ ≤ (1 + δ) E` on positive semidefinite inputs, `0 ≤ δ < 1`. Then for every `ρ ≻ 0`

  `κ(δ) · D(ρ‖Eρ) ≤ D(ρ‖Ψρ)`,   `κ(δ) = (1 − δ)/(1 + δ) − 4δ/(1 − δ)`.

GJLL have `δ/((1 − δ) k(2))`, `1/k(2) = 1/(2 ln 2 − 1) ≈ 2.59`, in place of `4δ/(1 − δ)`; the `4` comes from the
weaker χ²-bound `bkm_sub_le_Drel` (`‖ω − σ‖²_σ ≤ 2C · D(ω‖σ)` for `ω ≤ Cσ`, here `C = 2`). Neither complete
positivity, nor self-adjointness of `Ψ`, nor `E ∘ Ψ = E` is used (only `tr Ψ X = tr X`, which `E ∘ Ψ = E`
implies). Since `1 − 7δ ≤ κ(δ) ≤ 1` for `0 ≤ δ ≤ 1/5`, `κ(δ) → 1` as `δ → 0`.

Proof (GJLL). With `σ = Eρ`, write `Ψρ = (1 − ε)σ + εω` for `δ < ε < 1`, where `ω = Ψ₀ρ` and
`Ψ₀ = ε⁻¹(Ψ − (1 − ε)E)` is positive, trace preserving and fixes `σ`; `ω ≻ 0` and `ω ≤ 2σ`. In the BKM path
formula `D(ρ‖Ψρ) = ∫₀¹ (1 − t) ‖ρ − Ψρ‖²_{ρ̃_t} dt` (`Drel_eq_integral_bkm`), expand
`ρ − Ψρ = (ρ − σ) − ε(ω − σ)`; compare the weight `ρ̃_t = tρ + (1 − t)Ψρ` with `(1 + ε)ρ_t`,
`ρ_t = tρ + (1 − t)σ`, and with `(1 − t)(1 − ε)σ`; and bound `‖ω − σ‖²_σ ≤ 4 D(ω‖σ) ≤ 4 D(ρ‖σ)` by
`bkm_sub_le_Drel` and data processing for the positive map `Ψ₀` (`Drel_map_le`). The perturbation `ε > δ` makes
`ω` positive definite; `ε ↓ δ` gives the stated constant.

## Main results

* `qfConst δ = (1 − δ)/(1 + δ) − 4δ/(1 − δ)`; `qfConst_zero`, `one_sub_seven_mul_le_qfConst`,
  `qfConst_le_one`, `qfConst_pos`;
* `bkm_sub_smul_ge`: `(1 − s)‖X‖² − s‖Y‖² ≤ ‖X − sY‖²` in any BKM norm, `s ≥ 0`;
* `IsCondExp.qfConst_mul_Drel_le`: **quasi-factorization**, `κ(δ) D(ρ‖Eρ) ≤ D(ρ‖Ψρ)`;
* `IsCondExp.qfConst_mul_Drel_le_add`: for conditional expectations `E₁, E₂, E` with `E₁ E = E₂ E = E` and the
  sandwich for `E₂ E₁`, `κ(δ) D(ρ‖Eρ) ≤ D(ρ‖E₁ρ) + D(ρ‖E₂ρ)`; `IsCondExp.Drel_le_inv_qfConst_mul_add` divides by
  `κ(δ) > 0`;
* `IsCondExp.qfConst_mul_Drel_le_add_of_cpLe`, `IsCondExp.Drel_le_inv_qfConst_mul_add_of_cpLe`: the same with
  the sandwich in the CP order, `(1 − δ) E ≤_CP E₂ E₁ ≤_CP (1 + δ) E`.
-/

noncomputable section

namespace Rqc

open Matrix MeasureTheory Set Filter Topology
open scoped ComplexOrder

/-! ## The constant -/

/-- the quasi-factorization constant `κ(δ) = (1 − δ)/(1 + δ) − 4δ/(1 − δ)` -/
def qfConst (δ : ℝ) : ℝ := (1 - δ) / (1 + δ) - 4 * δ / (1 - δ)

theorem qfConst_zero : qfConst 0 = 1 := by norm_num [qfConst]

/-- `1 − 7δ ≤ κ(δ)` for `0 ≤ δ ≤ 1/5` -/
theorem one_sub_seven_mul_le_qfConst {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) : 1 - 7 * δ ≤ qfConst δ := by
  unfold qfConst
  have ha : 1 - 2 * δ ≤ (1 - δ) / (1 + δ) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hb : 4 * δ / (1 - δ) ≤ 5 * δ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- `κ(δ) ≤ 1` for `0 ≤ δ < 1` -/
theorem qfConst_le_one {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) : qfConst δ ≤ 1 := by
  unfold qfConst
  have ha : (1 - δ) / (1 + δ) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hb : 0 ≤ 4 * δ / (1 - δ) := div_nonneg (by linarith) (by linarith)
  linarith

/-- `κ(δ) > 0` for `0 ≤ δ < 1/7` -/
theorem qfConst_pos {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 7) : 0 < qfConst δ := by
  have := one_sub_seven_mul_le_qfConst h0 (by linarith)
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## A reverse triangle inequality for the BKM norm -/

/-- `(1 − s)‖X‖²_ω − s‖Y‖²_ω ≤ ‖X − sY‖²_ω` for `s ≥ 0` (from `2⟨X, Y⟩_ω ≤ ‖X‖²_ω + ‖Y‖²_ω`). -/
theorem bkm_sub_smul_ge {ω : Mat} (hω : ω.PosDef) (X Y : Mat) {s : ℝ} (hs : 0 ≤ s) :
    (1 - s) * bkm ω X - s * bkm ω Y ≤ bkm ω (X - s • Y) := by
  have h1 := bkm_add_smul hω X Y (-s)
  have h2 := bkm_add_smul hω X Y (-1)
  have h3 := bkm_nonneg hω (X + (-1 : ℝ) • Y)
  have hY := bkm_nonneg hω Y
  rw [show X - s • Y = X + (-s) • Y by module, h1]
  rw [h2] at h3
  nlinarith [mul_nonneg hs h3, mul_nonneg (sq_nonneg s) hY]

/-! ## Quasi-factorization -/

section QuasiFactor

variable {E Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
/-- `ε⁻¹(A − (1 − ε)B) = ε⁻¹((A − (1 − δ)B) + (ε − δ)B)` -/
theorem smul_sub_smul_eq_aux (A B : Mat) (δ ε : ℝ) :
    ε⁻¹ • (A - (1 - ε) • B) = ε⁻¹ • ((A - (1 - δ) • B) + (ε - δ) • B) := by
  congr 1; module

/-- `ε⁻¹(t − (1 − ε)t) = t` for `ε ≠ 0` -/
theorem inv_smul_sub_smul_self {M : Type*} [AddCommGroup M] [Module ℝ M] {ε : ℝ} (hε : ε ≠ 0) (x : M) :
    ε⁻¹ • (x - (1 - ε) • x) = x := by
  rw [show x - (1 - ε) • x = ε • x by module, smul_smul, inv_mul_cancel₀ hε, one_smul]

/-- **Quasi-factorization at a perturbed parameter** `ε ∈ (δ, 1)`: `κ(ε) D(ρ‖Eρ) ≤ D(ρ‖Ψρ)`. -/
theorem IsCondExp.qfConst_mul_Drel_le_of_lt (hE : IsCondExp E) (htp : ∀ X, (Ψ X).trace = X.trace)
    (hΨE : ∀ X, Ψ (E X) = E X) {δ ε : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε) (hε1 : ε < 1)
    (hup : ∀ X : Mat, X.PosSemidef → ((1 + δ) • E X - Ψ X).PosSemidef)
    (hlo : ∀ X : Mat, X.PosSemidef → (Ψ X - (1 - δ) • E X).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosDef) : qfConst ε * Drel ρ (E ρ) ≤ Drel ρ (Ψ ρ) := by
  have hε0 : 0 < ε := lt_of_le_of_lt hδ hδε
  have hεδ : 0 ≤ ε - δ := by linarith
  set σ := E ρ with hσdef
  set σ' := Ψ ρ with hσ'def
  have hσ : σ.PosDef := hE.posDef hρ
  -- the positive map `Ψ₀ = ε⁻¹(Ψ − (1 − ε)E)`
  set Ψ₀ : Mat →ₗ[ℂ] Mat := ((ε⁻¹ : ℝ) : ℂ) • (Ψ - ((1 - ε : ℝ) : ℂ) • E) with hΨ₀def
  have hΨ₀ : ∀ X, Ψ₀ X = ε⁻¹ • (Ψ X - (1 - ε) • E X) := fun X => by
    simp only [Ψ₀, LinearMap.smul_apply, LinearMap.sub_apply, Complex.coe_smul]
  have hΨ₀pos : ∀ X : Mat, X.PosSemidef → (Ψ₀ X).PosSemidef := fun X hX => by
    rw [hΨ₀, smul_sub_smul_eq_aux _ _ δ]
    exact ((hlo X hX).add ((hE.posSemidef X hX).smul hεδ)).smul (inv_nonneg.2 hε0.le)
  have hΨ₀tp : ∀ X : Mat, (Ψ₀ X).trace = X.trace := fun X => by
    rw [hΨ₀, trace_smul, trace_sub, trace_smul, htp, hE.trace]
    exact inv_smul_sub_smul_self hε0.ne' _
  have hΨ₀σ : Ψ₀ σ = σ := by
    rw [hΨ₀, hσdef, hΨE, hE.idem]
    exact inv_smul_sub_smul_self hε0.ne' _
  set ω := Ψ₀ ρ with hωdef
  have hω : ω.PosDef := by
    rw [hωdef, hΨ₀, smul_sub_smul_eq_aux _ _ δ]
    exact (PosDef.posSemidef_add (hlo ρ hρ.posSemidef) (hσ.smul (sub_pos.2 hδε))).smul (inv_pos.2 hε0)
  have hω2 : ((2:ℝ) • σ - ω).PosSemidef := by
    have e : (2:ℝ) • σ - ω = ε⁻¹ • (((1 + δ) • σ - σ') + (ε - δ) • σ) := by
      rw [hωdef, hΨ₀, show (2:ℝ) • σ = ε⁻¹ • ((2 * ε) • σ) by
        rw [smul_smul, mul_left_comm, inv_mul_cancel₀ hε0.ne', mul_one], ← smul_sub]
      congr 1; module
    rw [e]
    exact ((hup ρ hρ.posSemidef).add (hσ.posSemidef.smul hεδ)).smul (inv_nonneg.2 hε0.le)
  have htrσ : ρ.trace = σ.trace := (hE.trace ρ).symm
  have htrσ' : ρ.trace = σ'.trace := (htp ρ).symm
  have htrω : ω.trace.re = σ.trace.re := by rw [hωdef, hΨ₀tp, htrσ]
  -- `‖ω − σ‖²_σ ≤ 4 D(ρ‖σ)`
  have hS : bkm σ (ω - σ) ≤ 4 * Drel ρ σ := by
    have h1 := bkm_sub_le_Drel hω hσ htrω (by norm_num : (1:ℝ) ≤ 2) hω2
    have h2 := Drel_map_le Ψ₀ hΨ₀pos hΨ₀tp hρ hσ hω (by rw [hΨ₀σ]; exact hσ)
    rw [hΨ₀σ] at h2
    linarith
  -- `Ψρ = σ + ε(ω − σ)`
  have hεω : ε • ω = σ' - (1 - ε) • σ := by
    rw [hωdef, hΨ₀, smul_smul, mul_inv_cancel₀ hε0.ne', one_smul]
  have hσ'eq : ρ - σ' = (ρ - σ) - ε • (ω - σ) := by
    rw [smul_sub, hεω]; module
  have hσ' : σ'.PosDef := by
    have e : σ' = (σ' - (1 - δ) • σ) + (1 - δ) • σ := by module
    rw [e]
    exact PosDef.posSemidef_add (hlo ρ hρ.posSemidef) (hσ.smul (by linarith))
  -- the two path formulas
  obtain ⟨hf, hDf⟩ := Drel_eq_integral_bkm hρ hσ' htrσ'
  obtain ⟨hg, hDg⟩ := Drel_eq_integral_bkm hρ hσ htrσ
  set S := bkm σ (ω - σ)
  have hpt : ∀ t ∈ Icc (0:ℝ) 1,
      (1 - ε) / (1 + ε) * ((1 - t) * bkm (σ + t • (ρ - σ)) (ρ - σ)) - ε / (1 - ε) * S
        ≤ (1 - t) * bkm (σ' + t • (ρ - σ')) (ρ - σ') := by
    intro t ht
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have hPt := posDef_path hρ hσ ht
    have hPt' := posDef_path hρ hσ' ht
    set A := bkm (σ' + t • (ρ - σ')) (ρ - σ)
    set B := bkm (σ' + t • (ρ - σ')) (ω - σ)
    set G := bkm (σ + t • (ρ - σ)) (ρ - σ)
    set F := bkm (σ' + t • (ρ - σ')) (ρ - σ')
    have ha : (1 - ε) * A - ε * B ≤ F := by
      have := bkm_sub_smul_ge hPt' (ρ - σ) (ω - σ) hε0.le
      rwa [← hσ'eq] at this
    have hb : G ≤ (1 + ε) * A := by
      refine bkm_le_mul_of_le hPt' hPt (by linarith) ?_ (ρ - σ)
      have e : (1 + ε) • (σ + t • (ρ - σ)) - (σ' + t • (ρ - σ'))
          = (1 - t) • (((1 + δ) • σ - σ') + (ε - δ) • σ) + (ε * t) • ρ := by module
      rw [e]
      exact (((hup ρ hρ.posSemidef).add (hσ.posSemidef.smul hεδ)).smul h1t).add
        (hρ.posSemidef.smul (mul_nonneg hε0.le ht.1))
    have hc : (1 - t) * (1 - ε) * B ≤ S := by
      rcases h1t.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]; exact bkm_nonneg hσ _
      · have hpos : 0 < (1 - t) * (1 - ε) := mul_pos h0 (by linarith)
        have hle : (σ' + t • (ρ - σ') - ((1 - t) * (1 - ε)) • σ).PosSemidef := by
          have e : σ' + t • (ρ - σ') - ((1 - t) * (1 - ε)) • σ
              = t • ρ + (1 - t) • ((σ' - (1 - δ) • σ) + (ε - δ) • σ) := by module
          rw [e]
          exact (hρ.posSemidef.smul ht.1).add (((hlo ρ hρ.posSemidef).add
            (hσ.posSemidef.smul hεδ)).smul h1t)
        have h := bkm_le_of_le (hσ.smul hpos) hle (ω - σ)
        rw [bkm_smul_left hσ hpos] at h
        exact (le_inv_mul_iff₀ hpos).mp h
    have h1 : (1 - ε) / (1 + ε) * ((1 - t) * G) ≤ (1 - t) * (1 - ε) * A := by
      have hG : G / (1 + ε) ≤ A := by rw [div_le_iff₀ (by linarith)]; linarith
      calc (1 - ε) / (1 + ε) * ((1 - t) * G) = (1 - t) * (1 - ε) * (G / (1 + ε)) := by ring
        _ ≤ (1 - t) * (1 - ε) * A :=
          mul_le_mul_of_nonneg_left hG (mul_nonneg h1t (by linarith))
    have h2 : (1 - t) * ε * B ≤ ε / (1 - ε) * S := by
      have hB : (1 - t) * B ≤ S / (1 - ε) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      calc (1 - t) * ε * B = ε * ((1 - t) * B) := by ring
        _ ≤ ε * (S / (1 - ε)) := mul_le_mul_of_nonneg_left hB hε0.le
        _ = ε / (1 - ε) * S := by ring
    have h3 := mul_le_mul_of_nonneg_left ha h1t
    linear_combination h1 + h2 + h3
  have hInt := intervalIntegral.integral_mono_on zero_le_one
    ((hg.const_mul ((1 - ε) / (1 + ε))).sub intervalIntegrable_const) hf hpt
  rw [intervalIntegral.integral_sub (hg.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hDf, ← hDg] at hInt
  simp only [sub_zero, one_smul] at hInt
  have hS' : ε / (1 - ε) * S ≤ ε / (1 - ε) * (4 * Drel ρ σ) :=
    mul_le_mul_of_nonneg_left hS (div_nonneg hε0.le (by linarith))
  unfold qfConst
  linear_combination hInt + hS'

/-- **Multiplicative quasi-factorization** (Gao–Junge–LaRacuente–Li, Lemma 2.3, positive-map form). Let `E` be a
conditional expectation and `Ψ` a trace-preserving linear map with `Ψ ∘ E = E` and
`(1 − δ) E ≤ Ψ ≤ (1 + δ) E` on positive semidefinite inputs, `0 ≤ δ < 1`. Then for every `ρ ≻ 0`,
`κ(δ) D(ρ‖Eρ) ≤ D(ρ‖Ψρ)` with `κ(δ) = (1 − δ)/(1 + δ) − 4δ/(1 − δ)`. -/
theorem IsCondExp.qfConst_mul_Drel_le (hE : IsCondExp E) (htp : ∀ X, (Ψ X).trace = X.trace)
    (hΨE : ∀ X, Ψ (E X) = E X) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hup : ∀ X : Mat, X.PosSemidef → ((1 + δ) • E X - Ψ X).PosSemidef)
    (hlo : ∀ X : Mat, X.PosSemidef → (Ψ X - (1 - δ) • E X).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosDef) : qfConst δ * Drel ρ (E ρ) ≤ Drel ρ (Ψ ρ) := by
  have h1 : 1 + δ ≠ 0 := by linarith
  have h2 : 1 - δ ≠ 0 := by linarith
  have hcont : ContinuousAt (fun ε => qfConst ε * Drel ρ (E ρ)) δ := by
    unfold qfConst
    exact ((((continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id) h1).sub
      ((continuousAt_const.mul continuousAt_id).div (continuousAt_const.sub continuousAt_id) h2))).mul
      continuousAt_const
  refine le_of_tendsto (x := 𝓝[>] δ) (hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ1] with ε hε
  exact hE.qfConst_mul_Drel_le_of_lt htp hΨE hδ hε.1 hε.2 hup hlo hρ

end QuasiFactor

/-! ## Two conditional expectations -/

section TwoCE

variable {E E₁ E₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}

/-- **Quasi-factorization for two conditional expectations.** If `E₁ E = E₂ E = E` and
`(1 − δ) E ≤ E₂ E₁ ≤ (1 + δ) E` on positive semidefinite inputs, `0 ≤ δ < 1`, then for `ρ ≻ 0`
`κ(δ) D(ρ‖Eρ) ≤ D(ρ‖E₁ρ) + D(ρ‖E₂ρ)`. -/
theorem IsCondExp.qfConst_mul_Drel_le_add (hE : IsCondExp E) (hE₁ : IsCondExp E₁) (hE₂ : IsCondExp E₂)
    (h₁ : ∀ X, E₁ (E X) = E X) (h₂ : ∀ X, E₂ (E X) = E X) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hup : ∀ X : Mat, X.PosSemidef → ((1 + δ) • E X - E₂ (E₁ X)).PosSemidef)
    (hlo : ∀ X : Mat, X.PosSemidef → (E₂ (E₁ X) - (1 - δ) • E X).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosDef) : qfConst δ * Drel ρ (E ρ) ≤ Drel ρ (E₁ ρ) + Drel ρ (E₂ ρ) := by
  have h := hE.qfConst_mul_Drel_le (Ψ := E₂ ∘ₗ E₁) (fun X => by simp [hE₂.trace, hE₁.trace])
    (fun X => by simp [h₁, h₂]) hδ hδ1 hup hlo hρ
  have h' := hE₂.Drel_map_le_add hρ (hE₁.posDef hρ)
  simp only [LinearMap.comp_apply] at h
  linarith

/-- `D(ρ‖Eρ) ≤ κ(δ)⁻¹ (D(ρ‖E₁ρ) + D(ρ‖E₂ρ))` under the hypotheses of `IsCondExp.qfConst_mul_Drel_le_add` and
`κ(δ) > 0` (e.g. `δ < 1/7`, `qfConst_pos`). -/
theorem IsCondExp.Drel_le_inv_qfConst_mul_add (hE : IsCondExp E) (hE₁ : IsCondExp E₁) (hE₂ : IsCondExp E₂)
    (h₁ : ∀ X, E₁ (E X) = E X) (h₂ : ∀ X, E₂ (E X) = E X) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hκ : 0 < qfConst δ)
    (hup : ∀ X : Mat, X.PosSemidef → ((1 + δ) • E X - E₂ (E₁ X)).PosSemidef)
    (hlo : ∀ X : Mat, X.PosSemidef → (E₂ (E₁ X) - (1 - δ) • E X).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosDef) : Drel ρ (E ρ) ≤ (qfConst δ)⁻¹ * (Drel ρ (E₁ ρ) + Drel ρ (E₂ ρ)) :=
  (le_inv_mul_iff₀ hκ).mpr (hE.qfConst_mul_Drel_le_add hE₁ hE₂ h₁ h₂ hδ hδ1 hup hlo hρ)

/-- **Quasi-factorization for two conditional expectations, CP-order form**: as
`IsCondExp.qfConst_mul_Drel_le_add`, with `(1 − δ) E ≤_CP E₂ ∘ E₁ ≤_CP (1 + δ) E`. -/
theorem IsCondExp.qfConst_mul_Drel_le_add_of_cpLe (hE : IsCondExp E) (hE₁ : IsCondExp E₁)
    (hE₂ : IsCondExp E₂) (h₁ : ∀ X, E₁ (E X) = E X) (h₂ : ∀ X, E₂ (E X) = E X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ < 1) (hup : CPLe (E₂ ∘ₗ E₁) (((1 + δ : ℝ) : ℂ) • E))
    (hlo : CPLe (((1 - δ : ℝ) : ℂ) • E) (E₂ ∘ₗ E₁)) {ρ : Mat} (hρ : ρ.PosDef) :
    qfConst δ * Drel ρ (E ρ) ≤ Drel ρ (E₁ ρ) + Drel ρ (E₂ ρ) := by
  refine hE.qfConst_mul_Drel_le_add hE₁ hE₂ h₁ h₂ hδ hδ1 (fun X hX => ?_) (fun X hX => ?_) hρ
  · have h := hup.posSemidef_sub_apply hX
    rwa [LinearMap.smul_apply, Complex.coe_smul, LinearMap.comp_apply] at h
  · have h := hlo.posSemidef_sub_apply hX
    rwa [LinearMap.smul_apply, Complex.coe_smul, LinearMap.comp_apply] at h

/-- `D(ρ‖Eρ) ≤ κ(δ)⁻¹ (D(ρ‖E₁ρ) + D(ρ‖E₂ρ))` with the sandwich in the CP order and `κ(δ) > 0`. -/
theorem IsCondExp.Drel_le_inv_qfConst_mul_add_of_cpLe (hE : IsCondExp E) (hE₁ : IsCondExp E₁)
    (hE₂ : IsCondExp E₂) (h₁ : ∀ X, E₁ (E X) = E X) (h₂ : ∀ X, E₂ (E X) = E X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ < 1) (hκ : 0 < qfConst δ) (hup : CPLe (E₂ ∘ₗ E₁) (((1 + δ : ℝ) : ℂ) • E))
    (hlo : CPLe (((1 - δ : ℝ) : ℂ) • E) (E₂ ∘ₗ E₁)) {ρ : Mat} (hρ : ρ.PosDef) :
    Drel ρ (E ρ) ≤ (qfConst δ)⁻¹ * (Drel ρ (E₁ ρ) + Drel ρ (E₂ ρ)) :=
  (le_inv_mul_iff₀ hκ).mpr (hE.qfConst_mul_Drel_le_add_of_cpLe hE₁ hE₂ h₁ h₂ hδ hδ1 hup hlo hρ)

end TwoCE

end Rqc

end

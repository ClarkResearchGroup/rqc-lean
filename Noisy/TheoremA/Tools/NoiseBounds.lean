import RqcLean.Matrix.TracePower
import RqcLean.Matrix.Basic

/-!
# Trace-power bounds for a Kraus noise term

The bounds on `tr (·)ⁿ` of `𝒩(σ) = ∑ᵢ Kᵢ σ Kᵢ†` and of the monitored sum `B σ B† + s 𝒩(σ)` that feed the pathwise expansion of
`Noisy/TheoremA/Pathwise.lean`.  Hypotheses are `∑ KᵢKᵢ† ⪯ η`, `∑ Kᵢ†Kᵢ ⪯ η`, `B B† ⪯ β`, `B† B ⪯ β`; all of them are
consequences of the Peierls–Jensen, Minkowski and Hölder inequalities for positive semidefinite matrices in
`RqcLean.Matrix.TracePower`.

* `NoisyA.NoiseBounds.quad_le_of_le`, `trace_mul_le_of_le`: `⟨v, M v⟩ ≤ η ⟨v, v⟩` and `tr(P M) ≤ η tr P` for `M ⪯ η`;
* `noise_pow_le`: `tr 𝒩(σ)ⁿ ≤ ηⁿ tr σⁿ`; `conj_pow_le`: the single-operator case `tr (BσB†)ⁿ ≤ βⁿ tr σⁿ`;
* `noise_cross_le`: `0 ≤ tr((BσB†)ⁿ⁻¹ 𝒩(σ)) ≤ βⁿ⁻¹ η tr σⁿ`;
* `noise_add_le`: `tr(BσB† + s 𝒩(σ))ⁿ ≤ (β + s η)ⁿ tr σⁿ` for `s ≥ 0`.
-/

open Matrix Rqc

namespace NoisyA.NoiseBounds

section
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- `tr(P M) ≤ η tr P` for `P ⪰ 0` and `M ⪯ η` -/
theorem trace_mul_le_of_le {P M : Mat} (hP : P.PosSemidef) {η : ℝ}
    (hM : (η • (1 : Mat) - M).PosSemidef) : (P * M).trace.re ≤ η * P.trace.re := by
  have h := trace_pow_mul_nonneg hP hM 1
  rw [pow_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul,
    Complex.sub_re, Complex.smul_re, smul_eq_mul] at h
  linarith

/-- `⟨v, M v⟩ ≤ η ⟨v, v⟩` for `M ⪯ η` -/
theorem quad_le_of_le {M : Mat} {η : ℝ} (hM : (η • (1 : Mat) - M).PosSemidef) (v : Fin d → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).re ≤ η * (star v ⬝ᵥ v).re := by
  have h := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
    Complex.smul_re, smul_eq_mul] at h
  linarith

/-! ## Noise bound -/

/-- `⟨v, K M K† v⟩ = ⟨K†v, M K†v⟩` -/
theorem quad_kraus (K M : Mat) (v : Fin d → ℂ) :
    star v ⬝ᵥ ((K * M * Kᴴ) *ᵥ v) = star (Kᴴ *ᵥ v) ⬝ᵥ (M *ᵥ (Kᴴ *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

theorem quad_kraus_sum {ι : Type*} [Fintype ι] (K : ι → Mat) (M : Mat) (v : Fin d → ℂ) :
    (star v ⬝ᵥ ((∑ i, K i * M * (K i)ᴴ) *ᵥ v)).re
      = ∑ i, (star ((K i)ᴴ *ᵥ v) ⬝ᵥ (M *ᵥ ((K i)ᴴ *ᵥ v))).re := by
  rw [sum_mulVec, dotProduct_sum, Complex.re_sum]
  simp only [quad_kraus]

/-- **Noise bound.** For `𝒩(σ) = ∑ᵢ Kᵢ σ Kᵢ†` with `𝒩(1) = ∑ KᵢKᵢ† ⪯ η` (`h₁`) and `𝒩*(1) = ∑ Kᵢ†Kᵢ ⪯ η` (`h₂`):
`tr 𝒩(σ)ⁿ ≤ ηⁿ tr σⁿ` for `σ ⪰ 0`, `n ≥ 1`. -/
theorem noise_pow_le {ι : Type*} [Fintype ι] (K : ι → Mat) {σ : Mat} (hσ : σ.PosSemidef) {η : ℝ}
    (hη : 0 ≤ η) (h₁ : (η • (1 : Mat) - ∑ i, K i * (K i)ᴴ).PosSemidef)
    (h₂ : (η • (1 : Mat) - ∑ i, (K i)ᴴ * K i).PosSemidef) {n : ℕ} (hn : 1 ≤ n) :
    ((∑ i, K i * σ * (K i)ᴴ) ^ n).trace.re ≤ η ^ n * (σ ^ n).trace.re := by
  set N := ∑ i, K i * σ * (K i)ᴴ with hNdef
  have hN : N.PosSemidef := posSemidef_sum _ fun i _ => hσ.mul_mul_conjTranspose_same (K i)
  set V : Mat := (hN.1.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := (hN.1.eigenvectorUnitary).2
  set μ := hN.1.eigenvalues
  set Nn := ∑ i, K i * σ ^ n * (K i)ᴴ
  have hstep : ∀ j, μ j ^ n ≤ η ^ (n - 1) * ((star V * Nn * V) j j).re := by
    intro j
    set v : Fin d → ℂ := fun k => V k j
    have hvv : (star v ⬝ᵥ v).re = 1 := by
      have := diag_conj_eq_quad V 1 j
      rw [Matrix.mul_one, mem_unitaryGroup_iff'.mp hV, Matrix.one_mulVec] at this
      rw [← this]; simp
    set u : ι → Fin d → ℂ := fun i => (K i)ᴴ *ᵥ v
    have hμ : μ j = ∑ i, (star (u i) ⬝ᵥ (σ *ᵥ u i)).re := by
      have e := congrFun (congrFun (conj_eigen_pow hN.1 1) j) j
      rw [pow_one, diagonal_apply_eq, diag_conj_eq_quad] at e
      rw [← quad_kraus_sum, ← hNdef, e, pow_one, Complex.ofReal_re]
    have hc : ∑ i, (star (u i) ⬝ᵥ u i).re ≤ η := by
      have := quad_le_of_le h₁ v
      rw [hvv, mul_one] at this
      have e := quad_kraus_sum K 1 v
      simp only [Matrix.mul_one, Matrix.one_mulVec] at e
      rw [e] at this
      exact this
    have hb : ∑ i, (star (u i) ⬝ᵥ ((σ ^ n) *ᵥ u i)).re = ((star V * Nn * V) j j).re := by
      rw [diag_conj_eq_quad, quad_kraus_sum]
    have hquad : ∀ (Y : Mat), Y.PosSemidef → ∀ i, 0 ≤ (star (u i) ⬝ᵥ (Y *ᵥ u i)).re :=
      fun Y hY i => (Complex.nonneg_iff.mp (hY.dotProduct_mulVec_nonneg (u i))).1
    have hc0 : ∀ i, 0 ≤ (star (u i) ⬝ᵥ u i).re := fun i => by
      simpa using hquad 1 PosSemidef.one i
    rw [hμ, ← hb]
    calc (∑ i, (star (u i) ⬝ᵥ (σ *ᵥ u i)).re) ^ n
        ≤ (∑ i, (star (u i) ⬝ᵥ u i).re) ^ (n - 1) * ∑ i, (star (u i) ⬝ᵥ ((σ ^ n) *ᵥ u i)).re :=
          pow_sum_le_of_pow_le _ _ _ (hquad σ hσ) hc0 (hquad _ (hσ.pow n)) hn
            fun i => peierls hσ (u i) hn
      _ ≤ η ^ (n - 1) * ∑ i, (star (u i) ⬝ᵥ ((σ ^ n) *ᵥ u i)).re :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hc0 i) hc _)
            (Finset.sum_nonneg fun i _ => hquad _ (hσ.pow n) i)
  have htrNn : Nn.trace.re ≤ η * (σ ^ n).trace.re := by
    have e : Nn.trace = (σ ^ n * ∑ i, (K i)ᴴ * K i).trace := by
      rw [Matrix.mul_sum, trace_sum, trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [trace_mul_cycle, trace_mul_comm]
    rw [e]
    exact trace_mul_le_of_le (hσ.pow n) h₂
  calc (N ^ n).trace.re = ∑ j, μ j ^ n := trace_pow_eq_sum hN.1 n
    _ ≤ ∑ j, η ^ (n - 1) * ((star V * Nn * V) j j).re := Finset.sum_le_sum fun j _ => hstep j
    _ = η ^ (n - 1) * Nn.trace.re := by rw [← Finset.mul_sum, ← trace_re_eq_sum_diag hV]
    _ ≤ η ^ (n - 1) * (η * (σ ^ n).trace.re) := mul_le_mul_of_nonneg_left htrNn (pow_nonneg hη _)
    _ = η ^ n * (σ ^ n).trace.re := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]

/-! ## Corollaries for the one-step expansion -/

/-- `tr (BσB†)ⁿ ≤ βⁿ tr σⁿ` when `BB† ⪯ β` and `B†B ⪯ β` (single-Kraus case of `noise_pow_le`). -/
theorem conj_pow_le (B : Mat) {σ : Mat} (hσ : σ.PosSemidef) {β : ℝ} (hβ : 0 ≤ β)
    (hB₁ : (β • (1 : Mat) - B * Bᴴ).PosSemidef) (hB₂ : (β • (1 : Mat) - Bᴴ * B).PosSemidef)
    {n : ℕ} (hn : 1 ≤ n) : ((B * σ * Bᴴ) ^ n).trace.re ≤ β ^ n * (σ ^ n).trace.re := by
  simpa using noise_pow_le (fun _ : Unit => B) hσ hβ (by simpa using hB₁) (by simpa using hB₂) hn

/-- **Cross term**: `0 ≤ tr((BσB†)ⁿ⁻¹ 𝒩(σ)) ≤ βⁿ⁻¹ η tr σⁿ`. -/
theorem noise_cross_le {ι : Type*} [Fintype ι] (K : ι → Mat) (B : Mat) {σ : Mat} (hσ : σ.PosSemidef)
    {η β : ℝ} (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (h₁ : (η • (1 : Mat) - ∑ i, K i * (K i)ᴴ).PosSemidef)
    (h₂ : (η • (1 : Mat) - ∑ i, (K i)ᴴ * K i).PosSemidef)
    (hB₁ : (β • (1 : Mat) - B * Bᴴ).PosSemidef) (hB₂ : (β • (1 : Mat) - Bᴴ * B).PosSemidef)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ ((B * σ * Bᴴ) ^ (n - 1) * ∑ i, K i * σ * (K i)ᴴ).trace.re ∧
      ((B * σ * Bᴴ) ^ (n - 1) * ∑ i, K i * σ * (K i)ᴴ).trace.re ≤ β ^ (n - 1) * η * (σ ^ n).trace.re := by
  have hZ := hσ.mul_mul_conjTranspose_same B
  have hN : (∑ i, K i * σ * (K i)ᴴ).PosSemidef :=
    posSemidef_sum _ fun i _ => hσ.mul_mul_conjTranspose_same (K i)
  exact ⟨trace_pow_mul_nonneg hZ hN _,
    psd_holder_le hZ hN hn hβ hη (trace_pow_nonneg hσ n) (conj_pow_le B hσ hβ hB₁ hB₂ hn)
      (noise_pow_le K hσ hη h₁ h₂ hn)⟩

/-- **Monitoring + noise**: `tr(BσB† + s𝒩(σ))ⁿ ≤ (β + sη)ⁿ tr σⁿ` for `s ≥ 0`. -/
theorem noise_add_le {ι : Type*} [Fintype ι] (K : ι → Mat) (B : Mat) {σ : Mat} (hσ : σ.PosSemidef)
    {η β : ℝ} (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (h₁ : (η • (1 : Mat) - ∑ i, K i * (K i)ᴴ).PosSemidef)
    (h₂ : (η • (1 : Mat) - ∑ i, (K i)ᴴ * K i).PosSemidef)
    (hB₁ : (β • (1 : Mat) - B * Bᴴ).PosSemidef) (hB₂ : (β • (1 : Mat) - Bᴴ * B).PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 1 ≤ n) :
    ((B * σ * Bᴴ + s • ∑ i, K i * σ * (K i)ᴴ) ^ n).trace.re ≤ (β + s * η) ^ n * (σ ^ n).trace.re := by
  have hN : (∑ i, K i * σ * (K i)ᴴ).PosSemidef :=
    posSemidef_sum _ fun i _ => hσ.mul_mul_conjTranspose_same (K i)
  refine psd_minkowski_le (hσ.mul_mul_conjTranspose_same B) (hN.smul hs) hn hβ (mul_nonneg hs hη)
    (trace_pow_nonneg hσ n) (conj_pow_le B hσ hβ hB₁ hB₂ hn) ?_
  rw [smul_pow, trace_smul, Complex.smul_re, smul_eq_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (noise_pow_le K hσ hη h₁ h₂ hn) (pow_nonneg hs n)

end

end NoisyA.NoiseBounds

#print axioms NoisyA.NoiseBounds.noise_pow_le
#print axioms NoisyA.NoiseBounds.noise_cross_le
#print axioms NoisyA.NoiseBounds.noise_add_le

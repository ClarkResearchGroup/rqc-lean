import ExactEntropy.NoisyA.Frame
import ExactEntropy.NoisyA.Statement
import Mathlib.Tactic.Module
import RqcLean.Matrix.Basic
import RqcLean.Matrix.Frame
import RqcLean.Matrix.Poly
import RqcLean.Matrix.TracePower

/-!
# NoisyA/Pathwise: pathwise expansion of `tr Yⁿ` (Lemma 5 Step 1, Lemma 6 pathwise part)

Plan `thmA_formal_plan.md`, §0 Decision 4, §3, §4 row `Pathwise`; tex `moment_theorem.tex`, Lemma 5 Steps 1/3,
Lemma 6.

**Setting (effect-chain convention of `NoisyA/Statement.lean`).** One step of the chain is
`effStep (kraus B K) u X = B† σ B + 𝒩(σ)` with `σ = u† X u` and `𝒩(σ) = noiseMap K σ = ∑ᵢ Kᵢ† σ Kᵢ`
(`effStep_kraus`, `effStep_kraus_herm`). All statements below are for an *arbitrary* `σ ⪰ 0`; `OneStep`
instantiates `σ = u† X u` (PSD by `PosSemidef.conjTranspose_mul_mul_same`, and `tr σⁿ = tr Xⁿ` by
`trace_pow_unitary_conj`). Hypotheses on `(B, K, ε, η)` are bundled in `PWh` (the fields of `NF` that are used;
`NF.toPW`). Smallness: `0 ≤ ε ≤ 1/3`, `0 ≤ η ≤ 1`.

**Monitoring letters in `C_B` form** (`C_B = B·B − 1`, Decision 4):
`monC1 n σ C = n tr(σⁿ C)`, `monC2 n σ C = (n/2) ∑_{a<n−1} tr(σ^{a+1} C σ^{n−1−a} C)`
(i.e. `(n/2)∑_{a+b=n−2} tr(σ^{a+1}Cσ^{b+1}C)`), the first two coefficients of `s ↦ tr(Γ + sM)ⁿ` with the frame
`Γ = F†F`, `M = F† C_B F`, `FF† = σ` (`NoisyA/Frame.lean`). Each is a single degree-2 twirl after `σ = U†ρU`.
`noiseL n K σ = n tr(σⁿ⁻¹ 𝒩(σ))` (the tex's `L_N` without `d^{n−1}`).

**Main results** (constants existential, depending on `n` only; `T₀ = d^{n−1} tr σⁿ`, `T = d^{n−1} tr Yⁿ`,
`Y = BσB + 𝒩(σ)`, `n ≥ 1`):
* `pathwise_step1` (eq:step1 in `C_B` form): `|T − d^{n−1}(tr σⁿ + c₁ + c₂ + noiseL)| ≤ C(ε³ + εη + η²) T₀`;
* `pathwise_zeroth` (eq:T2/eq:Tbd): `|T − T₀| ≤ C(ε + η) T₀`;
* `pathwise_first`: `|T − d^{n−1}(tr σⁿ + c₁)| ≤ C(ε² + η) T₀` (used in Step 3b, multiplied by `|ξ|`);
* `pathwise_first_full`: `|T − d^{n−1}(tr σⁿ + c₁ + noiseL)| ≤ C(ε² + εη + η²) T₀` (Lemma 6, `R'`);
* `pathwise_monC1`, `pathwise_monC2`: `d^{n−1}|c₁| ≤ C ε T₀`, `d^{n−1}|c₂| ≤ C ε² T₀`;
* `noiseL_bounds` (Lemma 6 `L_N`, no smallness needed): `0 ≤ d^{n−1} noiseL ≤ n η T₀`.

Proof: three applications of `coeff_bound` (via `PolyMat` tails) to `s ↦ tr(Γ + sM)ⁿ` (`fam1_tail`, bound `2ⁿ tr σⁿ`
on `[0, 1/(3ε)]` by `trace_pow_mono`), `s ↦ tr(BσB + s𝒩(σ))ⁿ` (`fam2_tail`, bound `5ⁿ tr σⁿ` on `[0, 1/η]` by
`noise_add_le`) and `s ↦ tr((B_sσB_s)ⁿ⁻¹𝒩(σ))`, `B_s = 1 + s(B − 1)` (`fam3`, bound `4ⁿ⁻¹η tr σⁿ` on `[0, 1/ε]` by
`noise_cross_le`). The degenerate cases `ε = 0`, `η = 0` are handled by `scale_bound` (all `R ≥ 1` allowed).
-/

open Rqc
open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace NoisyA

open NoisyStatement (effStep)

variable {d : ℕ} {ι : Type*} [Fintype ι]

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Definitions -/

/-- the noise part `𝒩(σ) = ∑ᵢ Kᵢ† σ Kᵢ` of one effect-chain step -/
def noiseMap (K : ι → 𝕄) (σ : 𝕄) : 𝕄 := ∑ i, (K i)ᴴ * σ * K i

/-- first monitoring coefficient `c₁ = n tr(σⁿ C)` -/
def monC1 (n : ℕ) (σ C : 𝕄) : ℝ := n * (σ ^ n * C).trace.re

/-- second monitoring coefficient `c₂ = (n/2) ∑_{a+b=n−2} tr(σ^{a+1} C σ^{b+1} C)` -/
def monC2 (n : ℕ) (σ C : 𝕄) : ℝ :=
  (n : ℝ) / 2 * ∑ a ∈ range (n - 1), (σ ^ (a + 1) * C * σ ^ (n - 1 - a) * C).trace.re

/-- first-order noise term `n tr(σⁿ⁻¹ 𝒩(σ))` (the tex's `L_N` is `d^{n−1}` times this) -/
def noiseL (n : ℕ) (K : ι → 𝕄) (σ : 𝕄) : ℝ := n * (σ ^ (n - 1) * noiseMap K σ).trace.re

/-- hypotheses of the pathwise bounds: `B` Hermitian, `‖B − 1‖ ≤ ε`, `‖∑Kᵢ†Kᵢ‖, ‖∑KᵢKᵢ†‖ ≤ η` (Loewner form) -/
structure PWh (B : 𝕄) (K : ι → 𝕄) (ε η : ℝ) : Prop where
  herm : B.IsHermitian
  eps_lo : (B - 1 + ε • (1 : 𝕄)).PosSemidef
  eps_hi : (ε • (1 : 𝕄) - (B - 1)).PosSemidef
  eta₁ : (η • (1 : 𝕄) - ∑ i, (K i)ᴴ * K i).PosSemidef
  eta₂ : (η • (1 : 𝕄) - ∑ i, K i * (K i)ᴴ).PosSemidef

theorem NF.toPW {B : Mat d} {K : ι → Mat d} {ε η : ℝ} (h : NF B K ε η) : PWh B K ε η :=
  ⟨h.herm, h.eps_lo, h.eps_hi, h.eta₁, h.eta₂⟩

/-- one step of the effect chain for `kraus B K` -/
theorem effStep_kraus (B : 𝕄) (K : ι → 𝕄) (u : ExactEntropyStatement.U d) (X : 𝕄) :
    effStep (kraus B K) u X = Bᴴ * ((u : 𝕄)ᴴ * X * u) * B + noiseMap K ((u : 𝕄)ᴴ * X * u) := by
  simp only [effStep, Fintype.sum_option, noiseMap]
  rfl

theorem effStep_kraus_herm {B : 𝕄} (hB : B.IsHermitian) (K : ι → 𝕄) (u : ExactEntropyStatement.U d)
    (X : 𝕄) :
    effStep (kraus B K) u X = B * ((u : 𝕄)ᴴ * X * u) * B + noiseMap K ((u : 𝕄)ᴴ * X * u) := by
  rw [effStep_kraus, hB.eq]

/-- `tr (u† X u)ⁿ = tr Xⁿ` for unitary `u` -/
theorem trace_pow_unitary_conj (u : ExactEntropyStatement.U d) (X : 𝕄) (n : ℕ) :
    (((u : 𝕄)ᴴ * X * u) ^ n).trace = (X ^ n).trace := by
  have h : (u : 𝕄) * (u : 𝕄)ᴴ = 1 := mem_unitaryGroup_iff.mp u.2
  rw [Matrix.mul_assoc, Rqc.trace_pow_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]

/-! ## Scalar helpers -/

/-- If `|x| ≤ A/Rʲ` for every `R ≥ 1` with `eR ≤ 1` (`0 ≤ e ≤ 1`, `j ≥ 1`), then `|x| ≤ A eʲ`. -/
theorem scale_bound {x A e : ℝ} {j : ℕ} (hj : 1 ≤ j) (hA : 0 ≤ A) (he : 0 ≤ e) (he1 : e ≤ 1)
    (h : ∀ R : ℝ, 1 ≤ R → e * R ≤ 1 → |x| ≤ A / R ^ j) : |x| ≤ A * e ^ j := by
  rcases he.eq_or_lt with rfl | hpos
  · rw [zero_pow (by omega), mul_zero]
    by_contra hx
    push Not at hx
    set R := A / |x| + 1 with hRdef
    have hR1 : 1 ≤ R := by have : 0 ≤ A / |x| := div_nonneg hA hx.le; linarith
    have h1 := h R hR1 (by simp)
    have hRj : R ≤ R ^ j := by
      calc R = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ j := pow_le_pow_right₀ hR1 hj
    have h2 : A / R ^ j ≤ A / R := div_le_div_of_nonneg_left hA (by linarith) hRj
    have h3 : A / R < |x| := by
      rw [div_lt_iff₀ (by linarith)]
      have : |x| * R = A + |x| := by
        rw [hRdef, mul_add, mul_one, mul_div_cancel₀ A hx.ne']
      linarith
    linarith
  · have hR : 1 ≤ 1 / e := by rw [le_div_iff₀ hpos]; linarith
    have := h (1 / e) hR (by field_simp; rfl)
    rwa [one_div, inv_pow, div_inv_eq_mul] at this

private theorem le_mul_sum3 {K T x y z : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    K * T * x ≤ K * (x + y + z) * T := by
  nlinarith [mul_nonneg (mul_nonneg hK hT) (add_nonneg hy hz)]

private theorem scale_d {a b c t D : ℝ} (hD : 0 ≤ D) (h : |a - b| ≤ c * t) :
    |D * a - D * b| ≤ c * (D * t) := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hD]
  calc D * |a - b| ≤ D * (c * t) := mul_le_mul_of_nonneg_left h hD
    _ = c * (D * t) := by ring

/-! ## Matrix helpers -/

private theorem psd_comb {P Q : 𝕄} (hP : P.PosSemidef) (hQ : Q.PosSemidef) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : (a • P + b • Q).PosSemidef := (hP.smul ha).add (hQ.smul hb)

private theorem coe_smul_eq (s : ℝ) (M : 𝕄) : (s : ℂ) • M = s • M := by
  ext i j; simp [Complex.real_smul]

/-- `B_s = 1 + s(B − 1)` with `0 ≤ s`, `sε ≤ 1` is Hermitian and satisfies `B_s² ⪯ 4` -/
theorem Bs_bounds {B : 𝕄} (hB : B.IsHermitian) {ε s : ℝ} (hs : 0 ≤ s) (hsε : s * ε ≤ 1)
    (hlo : (B - 1 + ε • (1 : 𝕄)).PosSemidef) (hhi : (ε • (1 : 𝕄) - (B - 1)).PosSemidef) :
    (1 + s • (B - 1)).IsHermitian ∧
      ((4 : ℝ) • (1 : 𝕄) - (1 + s • (B - 1)) * (1 + s • (B - 1))).PosSemidef := by
  have hH : (1 + s • (B - 1)).IsHermitian :=
    isHermitian_one.add ((hB.sub isHermitian_one).smul (IsSelfAdjoint.all s))
  refine ⟨hH, sq_le_four hH ?_ ?_⟩
  · have := psd_comb hlo PosSemidef.one hs (by linarith : (0 : ℝ) ≤ 3 - s * ε)
    convert this using 1; module
  · have := psd_comb hhi PosSemidef.one hs (by linarith : (0 : ℝ) ≤ 1 - s * ε)
    convert this using 1; module

/-- the noise map in the `K σ K†` form of `PeierlsExt` -/
private theorem noiseMap_eq (K : ι → 𝕄) (σ : 𝕄) :
    noiseMap K σ = ∑ i, (fun i => (K i)ᴴ) i * σ * ((fun i => (K i)ᴴ) i)ᴴ := by
  simp only [noiseMap, conjTranspose_conjTranspose]

private theorem eta_swap₁ {K : ι → 𝕄} {η : ℝ} (h : (η • (1 : 𝕄) - ∑ i, (K i)ᴴ * K i).PosSemidef) :
    (η • (1 : 𝕄) - ∑ i, (fun i => (K i)ᴴ) i * ((fun i => (K i)ᴴ) i)ᴴ).PosSemidef := by
  simpa only [conjTranspose_conjTranspose] using h

private theorem eta_swap₂ {K : ι → 𝕄} {η : ℝ} (h : (η • (1 : 𝕄) - ∑ i, K i * (K i)ᴴ).PosSemidef) :
    (η • (1 : 𝕄) - ∑ i, ((fun i => (K i)ᴴ) i)ᴴ * (fun i => (K i)ᴴ) i).PosSemidef := by
  simpa only [conjTranspose_conjTranspose] using h

theorem noiseMap_posSemidef (K : ι → 𝕄) {σ : 𝕄} (hσ : σ.PosSemidef) : (noiseMap K σ).PosSemidef :=
  posSemidef_sum _ fun i _ => hσ.conjTranspose_mul_mul_same (K i)

/-! ## Identification of the coefficients -/

private theorem re_natCast_mul (n : ℕ) (z : ℂ) : ((n : ℂ) * z).re = n * z.re := by
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]

theorem trace_coef_zero_re (X M : 𝕄) (n : ℕ) : (trace (Rqc.addSmulPowCoeff X M n 0)).re = (X ^ n).trace.re := by
  rw [coef_zero_right]

theorem trace_coef_one_re (X M : 𝕄) (n : ℕ) :
    (trace (Rqc.addSmulPowCoeff X M n 1)).re = n * (X ^ (n - 1) * M).trace.re := by
  rw [trace_coef_one, re_natCast_mul]

theorem frame_coef_zero {F σ : 𝕄} (hF : F * Fᴴ = σ) (C : 𝕄) (n : ℕ) :
    (trace (Rqc.addSmulPowCoeff (Fᴴ * F) (Fᴴ * C * F) n 0)).re = (σ ^ n).trace.re := by
  rw [trace_coef_zero_re, trace_gram_pow hF]

theorem frame_coef_one {F σ : 𝕄} (hF : F * Fᴴ = σ) (C : 𝕄) {n : ℕ} (hn : 1 ≤ n) :
    (trace (Rqc.addSmulPowCoeff (Fᴴ * F) (Fᴴ * C * F) n 1)).re = monC1 n σ C := by
  rw [trace_coef_one_re, trace_gram_mul hF, Nat.sub_add_cancel hn, monC1]

theorem frame_coef_two {F σ : 𝕄} (hF : F * Fᴴ = σ) (C : 𝕄) (n : ℕ) :
    (trace (Rqc.addSmulPowCoeff (Fᴴ * F) (Fᴴ * C * F) n 2)).re = monC2 n σ C := by
  have h := congrArg Complex.re (trace_coef_two (Fᴴ * F) (Fᴴ * C * F) n)
  have hw : ∀ a ∈ range (n - 1), trace ((Fᴴ * F) ^ a * (Fᴴ * C * F) * (Fᴴ * F) ^ (n - 2 - a) *
      (Fᴴ * C * F)) = (σ ^ (a + 1) * C * σ ^ (n - 1 - a) * C).trace := by
    intro a ha
    have ha := mem_range.mp ha
    rw [trace_gram_word hF, show n - 2 - a + 1 = n - 1 - a by omega]
  rw [sum_congr rfl hw, re_natCast_mul, Complex.re_sum] at h
  have h2 : ((2 : ℂ) * trace (Rqc.addSmulPowCoeff (Fᴴ * F) (Fᴴ * C * F) n 2)).re =
      2 * (trace (Rqc.addSmulPowCoeff (Fᴴ * F) (Fᴴ * C * F) n 2)).re := by
    simp
  rw [h2] at h
  rw [monC2]
  linarith

/-! ## Family 1: monitoring, frame form -/

/-- **Family 1.** `|tr (BσB)ⁿ − ∑_{k<j} tr coef(Γ, M, n, k)| ≤ K_n 2ⁿ (3ε)ʲ tr σⁿ`. -/
theorem fam1_tail {F σ B : 𝕄} (hF : F * Fᴴ = σ) (hσ : σ.PosSemidef) (hB : B.IsHermitian) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3) (hlo : (B - 1 + ε • (1 : 𝕄)).PosSemidef)
    (hhi : (ε • (1 : 𝕄) - (B - 1)).PosSemidef) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    |((B * σ * B) ^ n).trace.re - ∑ k ∈ range j, (trace (Rqc.addSmulPowCoeff (Fᴴ * F) (Fᴴ * (B * B - 1) * F) n k)).re|
      ≤ polyTailConst n * (2 ^ n * (σ ^ n).trace.re) * (3 * ε) ^ j := by
  set Γ := Fᴴ * F with hΓdef
  set M := Fᴴ * (B * B - 1) * F with hMdef
  have hC := monC_bounds hB hε0 (by linarith) hlo hhi
  obtain ⟨hM1, hM2⟩ := frame_monitor_bounds F hC.1 hC.2
  have hΓ : Γ.PosSemidef := posSemidef_conjTranspose_mul_self F
  have hT0 : 0 ≤ (σ ^ n).trace.re := trace_pow_nonneg hσ n
  refine scale_bound hj (by have := polyTailConst_nonneg n; positivity) (by linarith) (by linarith)
    fun R hR hεR => ?_
  rw [trace_conj_pow_eq_gram hF hB]
  refine trace_re_add_smul_pow_tail_le Γ M n hR (fun s hs hsR => ?_) j
  have h3s : 0 ≤ 1 - 3 * ε * s := by nlinarith
  rw [coe_smul_eq]
  have hP : (Γ + s • M).PosSemidef := by
    have := psd_comb hM1 hΓ hs h3s
    convert this using 1; module
  have hP2 : ((2 : ℝ) • Γ - (Γ + s • M)).PosSemidef := by
    have := psd_comb hM2 hΓ hs h3s
    convert this using 1; module
  rw [abs_of_nonneg (trace_pow_nonneg hP n)]
  calc ((Γ + s • M) ^ n).trace.re ≤ (((2 : ℝ) • Γ) ^ n).trace.re := trace_pow_mono hP hP2 n
    _ = 2 ^ n * (σ ^ n).trace.re := by
        rw [smul_pow, trace_smul, Complex.smul_re, smul_eq_mul, hΓdef, trace_gram_pow hF]

/-! ## Family 2: noise -/

/-- `B² ⪯ 4` in the two forms used by `PeierlsExt` -/
private theorem B_sq_le {B : 𝕄} (hB : B.IsHermitian) {ε : ℝ} (hε1 : ε ≤ 1)
    (hlo : (B - 1 + ε • (1 : 𝕄)).PosSemidef) (hhi : (ε • (1 : 𝕄) - (B - 1)).PosSemidef) :
    ((4 : ℝ) • (1 : 𝕄) - B * Bᴴ).PosSemidef := by
  have h := (Bs_bounds hB (s := 1) zero_le_one (by linarith) hlo hhi).2
  rw [hB.eq]; simpa only [one_smul, add_sub_cancel] using h

/-- **Family 2.** `|tr (BσB + 𝒩(σ))ⁿ − ∑_{k<j} tr coef(BσB, 𝒩(σ), n, k)| ≤ K_n 5ⁿ ηʲ tr σⁿ`. -/
theorem fam2_tail {σ B : 𝕄} {K : ι → 𝕄} (hσ : σ.PosSemidef) (hB : B.IsHermitian) {ε η : ℝ}
    (hε1 : ε ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hlo : (B - 1 + ε • (1 : 𝕄)).PosSemidef)
    (hhi : (ε • (1 : 𝕄) - (B - 1)).PosSemidef) (h₁ : (η • (1 : 𝕄) - ∑ i, (K i)ᴴ * K i).PosSemidef)
    (h₂ : (η • (1 : 𝕄) - ∑ i, K i * (K i)ᴴ).PosSemidef) {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : 1 ≤ j) :
    |((B * σ * B + noiseMap K σ) ^ n).trace.re -
        ∑ k ∈ range j, (trace (Rqc.addSmulPowCoeff (B * σ * B) (noiseMap K σ) n k)).re|
      ≤ polyTailConst n * (5 ^ n * (σ ^ n).trace.re) * η ^ j := by
  have hT0 : 0 ≤ (σ ^ n).trace.re := trace_pow_nonneg hσ n
  have hB4 := B_sq_le hB hε1 hlo hhi
  have hB4' : ((4 : ℝ) • (1 : 𝕄) - Bᴴ * B).PosSemidef := by rw [hB.eq]; rw [hB.eq] at hB4; exact hB4
  refine scale_bound hj (by have := polyTailConst_nonneg n; positivity) hη0 hη1 fun R hR hηR => ?_
  refine trace_re_add_smul_pow_tail_le (B * σ * B) (noiseMap K σ) n hR (fun s hs hsR => ?_) j
  rw [coe_smul_eq]
  have hP : (B * σ * B + s • noiseMap K σ).PosSemidef := by
    have := (hσ.mul_mul_conjTranspose_same B).add ((noiseMap_posSemidef K hσ).smul hs)
    rwa [hB.eq] at this
  rw [abs_of_nonneg (trace_pow_nonneg hP n)]
  have h := noise_add_le (fun i => (K i)ᴴ) B hσ hη0 (by norm_num : (0 : ℝ) ≤ 4) (eta_swap₁ h₁)
    (eta_swap₂ h₂) hB4 hB4' hs hn
  rw [← noiseMap_eq, hB.eq] at h
  have hsη : s * η ≤ 1 := by nlinarith
  calc _ ≤ (4 + s * η) ^ n * (σ ^ n).trace.re := h
    _ ≤ 5 ^ n * (σ ^ n).trace.re := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) n) hT0

/-! ## Family 3: cross term -/

/-- **Family 3.** `|tr((BσB)ⁿ⁻¹𝒩(σ)) − tr(σⁿ⁻¹𝒩(σ))| ≤ K_{2(n−1)} 4ⁿ⁻¹ η ε tr σⁿ`. -/
theorem fam3 {σ B : 𝕄} {K : ι → 𝕄} (hσ : σ.PosSemidef) (hB : B.IsHermitian) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 ≤ η) (hlo : (B - 1 + ε • (1 : 𝕄)).PosSemidef)
    (hhi : (ε • (1 : 𝕄) - (B - 1)).PosSemidef) (h₁ : (η • (1 : 𝕄) - ∑ i, (K i)ᴴ * K i).PosSemidef)
    (h₂ : (η • (1 : 𝕄) - ∑ i, K i * (K i)ᴴ).PosSemidef) {n : ℕ} (hn : 1 ≤ n) :
    |((B * σ * B) ^ (n - 1) * noiseMap K σ).trace.re - (σ ^ (n - 1) * noiseMap K σ).trace.re|
      ≤ polyTailConst ((n - 1) * (1 + 1)) * (4 ^ (n - 1) * η * (σ ^ n).trace.re) * ε := by
  have hT0 : 0 ≤ (σ ^ n).trace.re := trace_pow_nonneg hσ n
  set f : ℝ → 𝕄 := fun s => ((1 + s • (B - 1)) * σ * (1 + s • (B - 1))) ^ (n - 1) * noiseMap K σ
    with hfdef
  have hBs : IsPolyMat 1 (fun s : ℝ => (1 : 𝕄) + s • (B - 1)) :=
    (Rqc.IsPolyMat.const 1 (1 : 𝕄)).add (Rqc.IsPolyMat.smul_id_real (B - 1))
  have hpoly : IsPolyMat ((n - 1) * (1 + 1)) f :=
    ((hBs.mul_const σ).mul hBs |>.pow (n - 1)).mul_const (noiseMap K σ)
  have hf1 : f 1 = (B * σ * B) ^ (n - 1) * noiseMap K σ := by
    simp only [hfdef, one_smul, add_sub_cancel]
  have hf0 : f 0 = σ ^ (n - 1) * noiseMap K σ := by
    simp only [hfdef, zero_smul, add_zero, Matrix.one_mul, Matrix.mul_one]
  rw [← hf1, ← hf0]
  have pos : 0 ≤ polyTailConst ((n - 1) * (1 + 1)) * (4 ^ (n - 1) * η * (σ ^ n).trace.re) := by
    have := polyTailConst_nonneg ((n - 1) * (1 + 1)); positivity
  have := scale_bound (j := 1) le_rfl pos hε0 hε1 fun R hR hεR => by
    rw [pow_one]
    refine hpoly.trace_re_sub_le hR fun s hs hsR => ?_
    have hsε : s * ε ≤ 1 := by nlinarith
    obtain ⟨hH, h4⟩ := Bs_bounds hB hs hsε hlo hhi
    have h4' : ((4 : ℝ) • (1 : 𝕄) - (1 + s • (B - 1)) * (1 + s • (B - 1))ᴴ).PosSemidef := by
      rwa [hH.eq]
    have h4'' : ((4 : ℝ) • (1 : 𝕄) - (1 + s • (B - 1))ᴴ * (1 + s • (B - 1))).PosSemidef := by
      rwa [hH.eq]
    have h := noise_cross_le (fun i => (K i)ᴴ) (1 + s • (B - 1)) hσ hη0
      (by norm_num : (0 : ℝ) ≤ 4) (eta_swap₁ h₁) (eta_swap₂ h₂) h4' h4'' hn
    rw [← noiseMap_eq, hH.eq] at h
    simp only [hfdef]
    rw [abs_of_nonneg h.1]
    exact h.2
  simpa only [pow_one] using this

/-! ## Assembly (without the factor `d^{n−1}`) -/

/-- (eq:step1) core form -/
theorem step1_core {σ B : 𝕄} {K : ι → 𝕄} {ε η : ℝ} (hP : PWh B K ε η) (hσ : σ.PosSemidef)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    |((B * σ * B + noiseMap K σ) ^ n).trace.re -
        ((σ ^ n).trace.re + monC1 n σ (B * B - 1) + monC2 n σ (B * B - 1) + noiseL n K σ)|
      ≤ (polyTailConst n * 5 ^ n + polyTailConst n * 2 ^ n * 27 +
          n * (polyTailConst ((n - 1) * (1 + 1)) * 4 ^ (n - 1))) *
        (ε ^ 3 + ε * η + η ^ 2) * (σ ^ n).trace.re := by
  have hT0 : 0 ≤ (σ ^ n).trace.re := trace_pow_nonneg hσ n
  set F := frame hσ
  have hF : F * Fᴴ = σ := frame_mul_conjTranspose hσ
  have e1 := fam2_tail hσ hP.herm (by linarith) hη0 hη1 hP.eps_lo hP.eps_hi hP.eta₁ hP.eta₂ hn
    (j := 2) (by norm_num)
  have e2 := fam1_tail hF hσ hP.herm hε0 hε hP.eps_lo hP.eps_hi n (j := 3) (by norm_num)
  have e3 := fam3 hσ hP.herm hε0 (by linarith) hη0 hP.eps_lo hP.eps_hi hP.eta₁ hP.eta₂ hn
  simp only [sum_range_succ, sum_range_zero, zero_add, trace_coef_zero_re, trace_coef_one_re]
    at e1
  simp only [sum_range_succ, sum_range_zero, zero_add, frame_coef_zero hF, frame_coef_one hF _ hn,
    frame_coef_two hF] at e2
  set Ka := polyTailConst n * 5 ^ n
  set Kb := polyTailConst n * 2 ^ n * 27
  set Kc := polyTailConst ((n - 1) * (1 + 1)) * 4 ^ (n - 1)
  have hKa : 0 ≤ Ka := by have := polyTailConst_nonneg n; positivity
  have hKb : 0 ≤ Kb := by have := polyTailConst_nonneg n; positivity
  have hKc : 0 ≤ Kc := by have := polyTailConst_nonneg ((n - 1) * (1 + 1)); positivity
  have key : ((B * σ * B + noiseMap K σ) ^ n).trace.re -
        ((σ ^ n).trace.re + monC1 n σ (B * B - 1) + monC2 n σ (B * B - 1) + noiseL n K σ) =
      (((B * σ * B + noiseMap K σ) ^ n).trace.re - (((B * σ * B) ^ n).trace.re +
        n * ((B * σ * B) ^ (n - 1) * noiseMap K σ).trace.re)) +
      (((B * σ * B) ^ n).trace.re - ((σ ^ n).trace.re + monC1 n σ (B * B - 1) +
        monC2 n σ (B * B - 1))) +
      n * (((B * σ * B) ^ (n - 1) * noiseMap K σ).trace.re -
        (σ ^ (n - 1) * noiseMap K σ).trace.re) := by
    unfold noiseL; ring
  rw [key]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc _ ≤ _ := abs_add_three _ _ _
    _ ≤ Ka * (σ ^ n).trace.re * η ^ 2 + Kb * (σ ^ n).trace.re * ε ^ 3 +
          n * Kc * (σ ^ n).trace.re * (ε * η) := by
        rw [abs_mul, abs_of_nonneg hn0]
        refine add_le_add (add_le_add ?_ ?_) ?_
        · calc _ ≤ _ := e1
            _ = _ := by ring
        · calc _ ≤ _ := e2
            _ = _ := by ring
        · calc _ ≤ (n : ℝ) * (polyTailConst ((n - 1) * (1 + 1)) * (4 ^ (n - 1) * η *
                (σ ^ n).trace.re) * ε) := mul_le_mul_of_nonneg_left e3 hn0
            _ = _ := by ring
    _ ≤ Ka * (ε ^ 3 + ε * η + η ^ 2) * (σ ^ n).trace.re +
          Kb * (ε ^ 3 + ε * η + η ^ 2) * (σ ^ n).trace.re +
          n * Kc * (ε ^ 3 + ε * η + η ^ 2) * (σ ^ n).trace.re := by
        have hεη : 0 ≤ ε * η := mul_nonneg hε0 hη0
        refine add_le_add (add_le_add ?_ ?_) ?_
        · have := le_mul_sum3 (x := η ^ 2) hKa hT0 (pow_nonneg hε0 3) hεη
          linarith
        · exact le_mul_sum3 hKb hT0 hεη (pow_nonneg hη0 2)
        · have := le_mul_sum3 (x := ε * η) (mul_nonneg hn0 hKc) hT0 (pow_nonneg hη0 2)
            (pow_nonneg hε0 3)
          linarith
    _ = _ := by ring

/-- zeroth-order core form: `|tr Yⁿ − tr σⁿ| ≤ C(ε + η) tr σⁿ` -/
theorem zeroth_core {σ B : 𝕄} {K : ι → 𝕄} {ε η : ℝ} (hP : PWh B K ε η) (hσ : σ.PosSemidef)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    |((B * σ * B + noiseMap K σ) ^ n).trace.re - (σ ^ n).trace.re|
      ≤ (polyTailConst n * 5 ^ n + polyTailConst n * 2 ^ n * 3) * (ε + η) * (σ ^ n).trace.re := by
  have hT0 : 0 ≤ (σ ^ n).trace.re := trace_pow_nonneg hσ n
  set F := frame hσ
  have hF : F * Fᴴ = σ := frame_mul_conjTranspose hσ
  have e1 := fam2_tail hσ hP.herm (by linarith) hη0 hη1 hP.eps_lo hP.eps_hi hP.eta₁ hP.eta₂ hn
    (j := 1) le_rfl
  have e2 := fam1_tail hF hσ hP.herm hε0 hε hP.eps_lo hP.eps_hi n (j := 1) le_rfl
  simp only [sum_range_one, trace_coef_zero_re, pow_one] at e1
  simp only [sum_range_one, frame_coef_zero hF, pow_one] at e2
  have hK : 0 ≤ polyTailConst n := polyTailConst_nonneg n
  have hA := abs_sub_le ((B * σ * B + noiseMap K σ) ^ n).trace.re ((B * σ * B) ^ n).trace.re
    (σ ^ n).trace.re
  have : polyTailConst n * (5 ^ n * (σ ^ n).trace.re) * η + polyTailConst n *
      (2 ^ n * (σ ^ n).trace.re) * (3 * ε) ≤
      (polyTailConst n * 5 ^ n + polyTailConst n * 2 ^ n * 3) * (ε + η) * (σ ^ n).trace.re := by
    have h5 : 0 ≤ polyTailConst n * 5 ^ n * (σ ^ n).trace.re * ε := by positivity
    have h2 : 0 ≤ polyTailConst n * 2 ^ n * 3 * (σ ^ n).trace.re * η := by positivity
    nlinarith
  linarith

/-- first-order core form: `|tr Yⁿ − tr σⁿ − c₁| ≤ C(ε² + η) tr σⁿ` -/
theorem first_core {σ B : 𝕄} {K : ι → 𝕄} {ε η : ℝ} (hP : PWh B K ε η) (hσ : σ.PosSemidef)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    |((B * σ * B + noiseMap K σ) ^ n).trace.re - ((σ ^ n).trace.re + monC1 n σ (B * B - 1))|
      ≤ (polyTailConst n * 5 ^ n + polyTailConst n * 2 ^ n * 9) * (ε ^ 2 + η) * (σ ^ n).trace.re := by
  have hT0 : 0 ≤ (σ ^ n).trace.re := trace_pow_nonneg hσ n
  set F := frame hσ
  have hF : F * Fᴴ = σ := frame_mul_conjTranspose hσ
  have e1 := fam2_tail hσ hP.herm (by linarith) hη0 hη1 hP.eps_lo hP.eps_hi hP.eta₁ hP.eta₂ hn
    (j := 1) le_rfl
  have e2 := fam1_tail hF hσ hP.herm hε0 hε hP.eps_lo hP.eps_hi n (j := 2) (by norm_num)
  simp only [sum_range_one, trace_coef_zero_re, pow_one] at e1
  simp only [sum_range_succ, sum_range_zero, zero_add, frame_coef_zero hF, frame_coef_one hF _ hn]
    at e2
  have hK : 0 ≤ polyTailConst n := polyTailConst_nonneg n
  have hA := abs_sub_le ((B * σ * B + noiseMap K σ) ^ n).trace.re ((B * σ * B) ^ n).trace.re
    ((σ ^ n).trace.re + monC1 n σ (B * B - 1))
  have : polyTailConst n * (5 ^ n * (σ ^ n).trace.re) * η + polyTailConst n *
      (2 ^ n * (σ ^ n).trace.re) * (3 * ε) ^ 2 ≤
      (polyTailConst n * 5 ^ n + polyTailConst n * 2 ^ n * 9) * (ε ^ 2 + η) * (σ ^ n).trace.re := by
    have h5 : 0 ≤ polyTailConst n * 5 ^ n * (σ ^ n).trace.re * ε ^ 2 := by positivity
    have h2 : 0 ≤ polyTailConst n * 2 ^ n * 9 * (σ ^ n).trace.re * η := by positivity
    nlinarith
  linarith

/-- coefficient bounds (core form): `|c₁| ≤ C ε tr σⁿ`, `|c₂| ≤ C ε² tr σⁿ` -/
theorem monC_core {σ B : 𝕄} {ε : ℝ} (hσ : σ.PosSemidef) (hB : B.IsHermitian) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 3) (hlo : (B - 1 + ε • (1 : 𝕄)).PosSemidef)
    (hhi : (ε • (1 : 𝕄) - (B - 1)).PosSemidef) {n : ℕ} (hn : 1 ≤ n) :
    |monC1 n σ (B * B - 1)| ≤ polyTailConst n * 2 ^ n * 6 * ε * (σ ^ n).trace.re ∧
      |monC2 n σ (B * B - 1)| ≤ polyTailConst n * 2 ^ n * 18 * ε ^ 2 * (σ ^ n).trace.re := by
  have hT0 : 0 ≤ (σ ^ n).trace.re := trace_pow_nonneg hσ n
  set F := frame hσ
  have hF : F * Fᴴ = σ := frame_mul_conjTranspose hσ
  have e1 := fam1_tail hF hσ hB hε0 hε hlo hhi n (j := 1) le_rfl
  have e2 := fam1_tail hF hσ hB hε0 hε hlo hhi n (j := 2) (by norm_num)
  have e3 := fam1_tail hF hσ hB hε0 hε hlo hhi n (j := 3) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, zero_add, frame_coef_zero hF, frame_coef_one hF _ hn,
    frame_coef_two hF] at e1 e2 e3
  have hK : 0 ≤ polyTailConst n := polyTailConst_nonneg n
  set K := polyTailConst n * (2 ^ n * (σ ^ n).trace.re)
  have hK0 : 0 ≤ K := by positivity
  have h3ε : 3 * ε ≤ 1 := by linarith
  have hε2 : (3 * ε) ^ 2 ≤ 3 * ε := by nlinarith
  have hε3 : (3 * ε) ^ 3 ≤ (3 * ε) ^ 2 := by nlinarith [pow_nonneg hε0 2]
  constructor
  · have := abs_sub_le (monC1 n σ (B * B - 1)) 0 0
    have hc := abs_sub (((B * σ * B) ^ n).trace.re - (σ ^ n).trace.re)
      (((B * σ * B) ^ n).trace.re - ((σ ^ n).trace.re + monC1 n σ (B * B - 1)))
    have e : ((B * σ * B) ^ n).trace.re - (σ ^ n).trace.re -
        (((B * σ * B) ^ n).trace.re - ((σ ^ n).trace.re + monC1 n σ (B * B - 1))) =
        monC1 n σ (B * B - 1) := by ring
    rw [e] at hc
    have : K * (3 * ε) ^ 2 ≤ K * (3 * ε) := mul_le_mul_of_nonneg_left hε2 hK0
    calc _ ≤ _ := hc
      _ ≤ K * (3 * ε) ^ 1 + K * (3 * ε) ^ 2 := add_le_add e1 e2
      _ ≤ _ := by simp only [K] at this ⊢; nlinarith
  · have hc := abs_sub (((B * σ * B) ^ n).trace.re - ((σ ^ n).trace.re + monC1 n σ (B * B - 1)))
      (((B * σ * B) ^ n).trace.re - ((σ ^ n).trace.re + monC1 n σ (B * B - 1) + monC2 n σ (B * B - 1)))
    have e : ((B * σ * B) ^ n).trace.re - ((σ ^ n).trace.re + monC1 n σ (B * B - 1)) -
        (((B * σ * B) ^ n).trace.re - ((σ ^ n).trace.re + monC1 n σ (B * B - 1) +
          monC2 n σ (B * B - 1))) = monC2 n σ (B * B - 1) := by ring
    rw [e] at hc
    have : K * (3 * ε) ^ 3 ≤ K * (3 * ε) ^ 2 := mul_le_mul_of_nonneg_left hε3 hK0
    calc _ ≤ _ := hc
      _ ≤ K * (3 * ε) ^ 2 + K * (3 * ε) ^ 3 := add_le_add e2 e3
      _ ≤ _ := by simp only [K] at this ⊢; nlinarith

/-- `0 ≤ tr(σⁿ⁻¹𝒩(σ)) ≤ η tr σⁿ` (no smallness) -/
theorem noise_first_core {σ : 𝕄} {K : ι → 𝕄} {η : ℝ} (hσ : σ.PosSemidef) (hη0 : 0 ≤ η)
    (h₁ : (η • (1 : 𝕄) - ∑ i, (K i)ᴴ * K i).PosSemidef)
    (h₂ : (η • (1 : 𝕄) - ∑ i, K i * (K i)ᴴ).PosSemidef) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (σ ^ (n - 1) * noiseMap K σ).trace.re ∧
      (σ ^ (n - 1) * noiseMap K σ).trace.re ≤ η * (σ ^ n).trace.re := by
  have h1 : ((1 : ℝ) • (1 : 𝕄) - 1 * (1 : 𝕄)ᴴ).PosSemidef := by
    rw [conjTranspose_one, Matrix.mul_one, one_smul, sub_self]; exact PosSemidef.zero
  have h1' : ((1 : ℝ) • (1 : 𝕄) - (1 : 𝕄)ᴴ * 1).PosSemidef := by
    rw [conjTranspose_one, Matrix.mul_one, one_smul, sub_self]; exact PosSemidef.zero
  have h := noise_cross_le (fun i => (K i)ᴴ) 1 hσ hη0 zero_le_one (eta_swap₁ h₁) (eta_swap₂ h₂)
    h1 h1' hn
  rw [← noiseMap_eq] at h
  simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one, one_pow] at h
  exact ⟨h.1, by linarith [h.2]⟩

/-! ## Main statements (with the factor `d^{n−1}`) -/

/-- **(eq:step1), `C_B` form.** `T = d^{n−1}[tr σⁿ + c₁ + c₂ + n tr(σⁿ⁻¹𝒩(σ))] + R`,
`|R| ≤ C_n(ε³ + εη + η²) d^{n−1} tr σⁿ`, for every `σ ⪰ 0`. -/
theorem pathwise_step1 (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] (B : Mat d) (K : ι → Mat d) (σ : Mat d) {ε η : ℝ},
      PWh B K ε η → σ.PosSemidef → 0 ≤ ε → ε ≤ 1 / 3 → 0 ≤ η → η ≤ 1 →
      |(d : ℝ) ^ (n - 1) * ((B * σ * B + noiseMap K σ) ^ n).trace.re -
          (d : ℝ) ^ (n - 1) * ((σ ^ n).trace.re + monC1 n σ (B * B - 1) + monC2 n σ (B * B - 1) +
            noiseL n K σ)|
        ≤ C * (ε ^ 3 + ε * η + η ^ 2) * ((d : ℝ) ^ (n - 1) * (σ ^ n).trace.re) := by
  refine ⟨polyTailConst n * 5 ^ n + polyTailConst n * 2 ^ n * 27 +
    n * (polyTailConst ((n - 1) * (1 + 1)) * 4 ^ (n - 1)), ?_, ?_⟩
  · have := polyTailConst_nonneg n; have := polyTailConst_nonneg ((n - 1) * (1 + 1)); positivity
  · intro d ι _ B K σ ε η hP hσ hε0 hε hη0 hη1
    have h := scale_d (D := (d : ℝ) ^ (n - 1)) (by positivity) (step1_core hP hσ hε0 hε hη0 hη1 hn)
    simpa only [mul_assoc] using h

/-- **(eq:T2)/(eq:Tbd), pathwise.** `|T − d^{n−1} tr σⁿ| ≤ C_n(ε + η) d^{n−1} tr σⁿ`. -/
theorem pathwise_zeroth (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] (B : Mat d) (K : ι → Mat d) (σ : Mat d) {ε η : ℝ},
      PWh B K ε η → σ.PosSemidef → 0 ≤ ε → ε ≤ 1 / 3 → 0 ≤ η → η ≤ 1 →
      |(d : ℝ) ^ (n - 1) * ((B * σ * B + noiseMap K σ) ^ n).trace.re -
          (d : ℝ) ^ (n - 1) * (σ ^ n).trace.re|
        ≤ C * (ε + η) * ((d : ℝ) ^ (n - 1) * (σ ^ n).trace.re) := by
  refine ⟨polyTailConst n * 5 ^ n + polyTailConst n * 2 ^ n * 3, ?_, ?_⟩
  · have := polyTailConst_nonneg n; positivity
  · intro d ι _ B K σ ε η hP hσ hε0 hε hη0 hη1
    have h := scale_d (D := (d : ℝ) ^ (n - 1)) (by positivity) (zeroth_core hP hσ hε0 hε hη0 hη1 hn)
    simpa only [mul_assoc] using h

/-- **First order, pathwise** (Step 3b). `|T − d^{n−1}(tr σⁿ + c₁)| ≤ C_n(ε² + η) d^{n−1} tr σⁿ`. -/
theorem pathwise_first (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] (B : Mat d) (K : ι → Mat d) (σ : Mat d) {ε η : ℝ},
      PWh B K ε η → σ.PosSemidef → 0 ≤ ε → ε ≤ 1 / 3 → 0 ≤ η → η ≤ 1 →
      |(d : ℝ) ^ (n - 1) * ((B * σ * B + noiseMap K σ) ^ n).trace.re -
          (d : ℝ) ^ (n - 1) * ((σ ^ n).trace.re + monC1 n σ (B * B - 1))|
        ≤ C * (ε ^ 2 + η) * ((d : ℝ) ^ (n - 1) * (σ ^ n).trace.re) := by
  refine ⟨polyTailConst n * 5 ^ n + polyTailConst n * 2 ^ n * 9, ?_, ?_⟩
  · have := polyTailConst_nonneg n; positivity
  · intro d ι _ B K σ ε η hP hσ hε0 hε hη0 hη1
    have h := scale_d (D := (d : ℝ) ^ (n - 1)) (by positivity) (first_core hP hσ hε0 hε hη0 hη1 hn)
    simpa only [mul_assoc] using h

/-- **Monitoring coefficients, pathwise.** `d^{n−1}|c₁| ≤ C_n ε T₀`, `d^{n−1}|c₂| ≤ C_n ε² T₀`. -/
theorem pathwise_monC (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] (B : Mat d) (K : ι → Mat d) (σ : Mat d) {ε η : ℝ},
      PWh B K ε η → σ.PosSemidef → 0 ≤ ε → ε ≤ 1 / 3 →
      (d : ℝ) ^ (n - 1) * |monC1 n σ (B * B - 1)| ≤ C * ε * ((d : ℝ) ^ (n - 1) * (σ ^ n).trace.re) ∧
      (d : ℝ) ^ (n - 1) * |monC2 n σ (B * B - 1)| ≤
        C * ε ^ 2 * ((d : ℝ) ^ (n - 1) * (σ ^ n).trace.re) := by
  refine ⟨polyTailConst n * 2 ^ n * 18, by have := polyTailConst_nonneg n; positivity, ?_⟩
  intro d ι _ B K σ ε η hP hσ hε0 hε
  obtain ⟨h1, h2⟩ := monC_core hσ hP.herm hε0 hε hP.eps_lo hP.eps_hi hn
  have hD : (0 : ℝ) ≤ (d : ℝ) ^ (n - 1) := by positivity
  have hT0 : 0 ≤ (σ ^ n).trace.re := trace_pow_nonneg hσ n
  have hK : 0 ≤ polyTailConst n := polyTailConst_nonneg n
  constructor
  · have : polyTailConst n * 2 ^ n * 6 * ε * (σ ^ n).trace.re ≤
        polyTailConst n * 2 ^ n * 18 * ε * (σ ^ n).trace.re := by
      have : 0 ≤ polyTailConst n * 2 ^ n * ε * (σ ^ n).trace.re := by positivity
      nlinarith
    calc _ ≤ (d : ℝ) ^ (n - 1) * (polyTailConst n * 2 ^ n * 18 * ε * (σ ^ n).trace.re) :=
          mul_le_mul_of_nonneg_left (h1.trans this) hD
      _ = _ := by ring
  · calc _ ≤ (d : ℝ) ^ (n - 1) * (polyTailConst n * 2 ^ n * 18 * ε ^ 2 * (σ ^ n).trace.re) :=
          mul_le_mul_of_nonneg_left h2 hD
      _ = _ := by ring

/-- **First order with noise, pathwise** (Lemma 6, `R'`).
`|T − d^{n−1}(tr σⁿ + c₁ + n tr(σⁿ⁻¹𝒩(σ)))| ≤ C_n(ε² + εη + η²) d^{n−1} tr σⁿ`. -/
theorem pathwise_first_full (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] (B : Mat d) (K : ι → Mat d) (σ : Mat d) {ε η : ℝ},
      PWh B K ε η → σ.PosSemidef → 0 ≤ ε → ε ≤ 1 / 3 → 0 ≤ η → η ≤ 1 →
      |(d : ℝ) ^ (n - 1) * ((B * σ * B + noiseMap K σ) ^ n).trace.re -
          (d : ℝ) ^ (n - 1) * ((σ ^ n).trace.re + monC1 n σ (B * B - 1) + noiseL n K σ)|
        ≤ C * (ε ^ 2 + ε * η + η ^ 2) * ((d : ℝ) ^ (n - 1) * (σ ^ n).trace.re) := by
  obtain ⟨C₁, hC₁, h₁⟩ := pathwise_step1 n hn
  obtain ⟨C₂, hC₂, h₂⟩ := pathwise_monC n hn
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro d ι _ B K σ ε η hP hσ hε0 hε hη0 hη1
  have a := h₁ B K σ hP hσ hε0 hε hη0 hη1
  have b := (h₂ B K σ hP hσ hε0 hε).2
  set D := (d : ℝ) ^ (n - 1)
  set T₀ := D * (σ ^ n).trace.re
  have hT0 : 0 ≤ T₀ := mul_nonneg (by positivity) (trace_pow_nonneg hσ n)
  have hD : 0 ≤ D := by positivity
  have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [pow_nonneg hε0 2]
  have e : D * ((B * σ * B + noiseMap K σ) ^ n).trace.re -
      D * ((σ ^ n).trace.re + monC1 n σ (B * B - 1) + noiseL n K σ) =
      (D * ((B * σ * B + noiseMap K σ) ^ n).trace.re -
        D * ((σ ^ n).trace.re + monC1 n σ (B * B - 1) + monC2 n σ (B * B - 1) + noiseL n K σ)) +
      D * monC2 n σ (B * B - 1) := by ring
  rw [e]
  have hb : |D * monC2 n σ (B * B - 1)| ≤ C₂ * ε ^ 2 * T₀ := by
    rw [abs_mul, abs_of_nonneg hD]; exact b
  have h1 : C₁ * (ε ^ 3 + ε * η + η ^ 2) * T₀ ≤ C₁ * (ε ^ 2 + ε * η + η ^ 2) * T₀ := by
    apply mul_le_mul_of_nonneg_right _ hT0
    exact mul_le_mul_of_nonneg_left (by linarith) hC₁
  have h2 : C₂ * ε ^ 2 * T₀ ≤ C₂ * (ε ^ 2 + ε * η + η ^ 2) * T₀ := by
    apply mul_le_mul_of_nonneg_right _ hT0
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hε0 hη0]) hC₂
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ C₁ * (ε ^ 3 + ε * η + η ^ 2) * T₀ + C₂ * ε ^ 2 * T₀ := add_le_add a hb
    _ ≤ _ := by nlinarith

/-- **`L_N`, pathwise** (Lemma 6). `0 ≤ d^{n−1} noiseL ≤ n η d^{n−1} tr σⁿ`, hence `|L_N| ≤ nη m̃_n`. -/
theorem noiseL_bounds {B : Mat d} {K : ι → Mat d} {ε η : ℝ} (hP : PWh B K ε η) {σ : Mat d}
    (hσ : σ.PosSemidef) (hη0 : 0 ≤ η) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (d : ℝ) ^ (n - 1) * noiseL n K σ ∧
      (d : ℝ) ^ (n - 1) * noiseL n K σ ≤ n * η * ((d : ℝ) ^ (n - 1) * (σ ^ n).trace.re) := by
  obtain ⟨h1, h2⟩ := noise_first_core hσ hη0 hP.eta₁ hP.eta₂ hn
  have hD : (0 : ℝ) ≤ (d : ℝ) ^ (n - 1) := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold noiseL
  constructor
  · positivity
  · calc (d : ℝ) ^ (n - 1) * (n * (σ ^ (n - 1) * noiseMap K σ).trace.re)
        ≤ (d : ℝ) ^ (n - 1) * (n * (η * (σ ^ n).trace.re)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hn0) hD
      _ = _ := by ring

end NoisyA

#print axioms NoisyA.effStep_kraus_herm
#print axioms NoisyA.trace_pow_unitary_conj
#print axioms NoisyA.pathwise_step1
#print axioms NoisyA.pathwise_zeroth
#print axioms NoisyA.pathwise_first
#print axioms NoisyA.pathwise_monC
#print axioms NoisyA.pathwise_first_full
#print axioms NoisyA.noiseL_bounds

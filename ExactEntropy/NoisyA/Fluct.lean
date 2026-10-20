import ExactEntropy.NoisyA.Pathwise
import ExactEntropy.NoisyA.Normalise
import ExactEntropy.NoisyA.Rates

/-!
# NoisyA/Fluct: Lemma 6 of `moment_theorem.tex` (one-step fluctuations)

Plan `thmA_formal_plan.md`, §4 row `Fluct`; tex `moment_theorem.tex`, Lemma 6.

**Setting (effect-chain convention of `NoisyA/Statement.lean`).** `X ⪰ 0` with `tr X > 0`,
`X' = effStep (kraus B K) u X = B σ B + 𝒩(σ)`, `σ = u† X u`, `NF B K ε η`, `d ≥ 2`, `ε + η ≤ 1/6`
(the smallness constant `c_n = 1/6` does not depend on `n`). `v = vRate (kraus B K)` and
`Δ₂ = ε⁴ + η² + (v + εη + η²)/d²` (`Delta2`).

**Main results** (`n ≥ 1`, constants existential, depending on `n` only):
* `fluct_pathwise`: `|m̃_n(X') − m̃_n(X)| ≤ C_n (ε + η) m̃_n(X)` for every `u`;
* `fluct_sq`: `∫ (m̃_n(X') − m̃_n(X))² du ≤ C_n Δ₂ m̃_{2n}(X)` (Haar `du`);
* `fluct_sq'`: the tex's form with `m̃_{2n+1}` (from `m̃_{2n} ≤ m̃_{2n+1}`).

**Proof** (tex Lemma 6, monitoring part in `C_B` form, `C_B = B² − 1`). After normalising `tr X = 1`
(`mt_smul`, `effStep_smul`) write `ρ = X`, `σ = U†ρU`, `T = d^{n−1} tr Yⁿ`, `T₀ = m̃_n(ρ)`, `ξ = tr(C_* σ)`,
`C_* = Lfw − 1` (so `tr Y = 1 + ξ`, `m̃_n(Y) = T (1 + ξ)^{−n}`), and
`L_mon = n d^{n−1} tr(σⁿ C_B)` (`Lmf`), `L_N = n d^{n−1} tr(σⁿ⁻¹ 𝒩(σ))` (`LNf`). Then
`m̃_n(Y) − T₀ = L_mon + L_N − n T₀ ξ + R'` with `|R'| ≤ K_n (ε + η)² T₀` pathwise (`real_remainder`, from
`pathwise_zeroth`, `pathwise_first_full` and `(1 + ξ)^{−n} = 1 − nξ + R₂`). Then
* `E L_mon² ≤ n² (T₀² (tr C_B)²/(d² − 1) + m̃_{2n} v_B/d²)` (`integral_xi_sq_le_gen`, the second twirl formula with
  `P = ρⁿ`, `X = Y = C_B`), with `tr C_B = −d η₁`, so `(tr C_B)²/(d² − 1) ≤ (4/3) η²`;
* `L_N² ≤ n² η² T₀²` pathwise (`noiseL_bounds`);
* `E (n T₀ ξ)² ≤ n² T₀² m̃_2 v_*/d² ≤ n² m̃_{2n} v_*/d²` (`integral_xi_sq_mt`, anchored `m̃_n² m̃_2 ≤ m̃_{2n}`);
* `R'² ≤ K_n² (ε + η)⁴ T₀²`;
and `(a + b + c + r)² ≤ 4(a² + b² + c² + r²)`, `T₀² ≤ m̃_{2n}`, `v_B, v_* ≤ v + 16 εη + 4η²`
(`Rates.abs_vRate_sub_vB_le`, `Rates.abs_vStar_sub_vB_le`), `(ε + η)⁴ ≤ 8(ε⁴ + η²)` (`assemble`).
The noise term `L_N` is bounded pathwise (as in the tex), so `η²` (not `η γ/d²`) appears in `Δ₂`.
-/

open Matrix MeasureTheory HaarTwirl
open scoped ComplexOrder

noncomputable section

namespace NoisyA

namespace Fluct

open NoisyStatement (effStep Lst Lfw)
open Normalise (R2 CR)

/-- `Δ₂ = ε⁴ + η² + (v + εη + η²)/d²` (tex (eq:Delta2)) -/
def Delta2 (d : ℕ) (v ε η : ℝ) : ℝ := ε ^ 4 + η ^ 2 + (v + ε * η + η ^ 2) / (d : ℝ) ^ 2

/-! ## Real-variable lemmas -/

section Real

theorem CR_nonneg (n : ℕ) : 0 ≤ CR n := by unfold Normalise.CR; positivity

theorem inv_pow_le_two_pow {ξ : ℝ} (hξ : |ξ| ≤ 1 / 2) (n : ℕ) : ((1 + ξ) ^ n)⁻¹ ≤ 2 ^ n := by
  have h1 : 1 / 2 ≤ 1 + ξ := by linarith [(abs_le.1 hξ).1]
  have h2 : ((1 : ℝ) / 2) ^ n ≤ (1 + ξ) ^ n := pow_le_pow_left₀ (by norm_num) h1 n
  calc ((1 + ξ) ^ n)⁻¹ ≤ (((1 : ℝ) / 2) ^ n)⁻¹ := inv_anti₀ (by positivity) h2
    _ = 2 ^ n := by rw [← inv_pow]; norm_num

theorem sq_le_of_abs_le' {x M : ℝ} (h : |x| ≤ M) : x ^ 2 ≤ M ^ 2 := by
  have := pow_le_pow_left₀ (abs_nonneg x) h 2
  rwa [sq_abs] at this

theorem sq_add4_le (a b c r : ℝ) : (a + b + c + r) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + r ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - r), sq_nonneg (b - c),
    sq_nonneg (b - r), sq_nonneg (c - r)]

/-- **pathwise bound, real form**: `|T(1+ξ)^{-n} − T₀| ≤ (2ⁿ a + 3n + 2C_n) e T₀` -/
theorem real_zeroth {n : ℕ} {T T₀ ξ e a : ℝ} (hT₀ : 0 ≤ T₀) (he : 0 ≤ e) (he6 : e ≤ 1 / 6)
    (hξ : |ξ| ≤ 3 * e) (ha : 0 ≤ a) (hTa : |T - T₀| ≤ a * e * T₀) :
    |T * ((1 + ξ) ^ n)⁻¹ - T₀| ≤ (2 ^ n * a + 3 * n + 2 * CR n) * e * T₀ := by
  have hξ2 : |ξ| ≤ 1 / 2 := by linarith
  have hpos : 0 < 1 + ξ := by linarith [(abs_le.1 hξ2).1]
  have hR0 := Normalise.R2_nonneg hpos n
  have hR1 := Normalise.R2_le hξ2 n
  have hI := inv_pow_le_two_pow hξ2 n
  have hI0 : 0 ≤ ((1 + ξ) ^ n)⁻¹ := by positivity
  have hCR := CR_nonneg n
  have e1 : T * ((1 + ξ) ^ n)⁻¹ - T₀
      = (T - T₀) * ((1 + ξ) ^ n)⁻¹ + T₀ * (-((n : ℝ) * ξ) + R2 n ξ) := by
    unfold Normalise.R2; ring
  rw [e1]
  have hxi2 : ξ ^ 2 ≤ (3 * e) ^ 2 := sq_le_of_abs_le' hξ
  have b1 : |(T - T₀) * ((1 + ξ) ^ n)⁻¹| ≤ a * e * T₀ * 2 ^ n := by
    rw [abs_mul, abs_of_nonneg hI0]
    exact mul_le_mul hTa hI hI0 (mul_nonneg (mul_nonneg ha he) hT₀)
  have b2 : |-((n : ℝ) * ξ) + R2 n ξ| ≤ 3 * n * e + 2 * CR n * e := by
    have h1 : |-((n : ℝ) * ξ)| ≤ n * (3 * e) := by
      rw [abs_neg, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg n)
    have h2 : R2 n ξ ≤ 2 * CR n * e := by
      have h3 : CR n * e * e ≤ CR n * e * (1 / 6) :=
        mul_le_mul_of_nonneg_left he6 (mul_nonneg hCR he)
      nlinarith [mul_le_mul_of_nonneg_left hxi2 hCR, mul_nonneg hCR he]
    calc _ ≤ |-((n : ℝ) * ξ)| + |R2 n ξ| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg hR0]; linarith
  calc _ ≤ |(T - T₀) * ((1 + ξ) ^ n)⁻¹| + |T₀ * (-((n : ℝ) * ξ) + R2 n ξ)| := abs_add_le _ _
    _ ≤ a * e * T₀ * 2 ^ n + T₀ * (3 * n * e + 2 * CR n * e) := by
      rw [abs_mul T₀, abs_of_nonneg hT₀]
      exact add_le_add b1 (mul_le_mul_of_nonneg_left b2 hT₀)
    _ = _ := by ring

/-- the constant of the remainder bound -/
def KR (n : ℕ) (a b : ℝ) : ℝ := b + 3 * n * a + 9 * CR n * (1 + a)

theorem KR_nonneg (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ KR n a b := by
  have := CR_nonneg n
  unfold KR
  have : 0 ≤ 3 * (n : ℝ) * a := by positivity
  have : 0 ≤ 9 * CR n * (1 + a) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- **remainder bound, real form**: `|T(1+ξ)^{-n} − T₀ − L_m − L_N + nT₀ξ| ≤ K e² T₀` -/
theorem real_remainder {n : ℕ} {T T₀ Lm LN ξ e a b : ℝ} (hT₀ : 0 ≤ T₀) (he : 0 ≤ e)
    (he6 : e ≤ 1 / 6) (hξ : |ξ| ≤ 3 * e) (ha : 0 ≤ a) (hTa : |T - T₀| ≤ a * e * T₀)
    (hTb : |T - T₀ - Lm - LN| ≤ b * e ^ 2 * T₀) :
    |T * ((1 + ξ) ^ n)⁻¹ - T₀ - Lm - LN + n * T₀ * ξ| ≤ KR n a b * e ^ 2 * T₀ := by
  have hξ2 : |ξ| ≤ 1 / 2 := by linarith
  have hpos : 0 < 1 + ξ := by linarith [(abs_le.1 hξ2).1]
  have hR0 := Normalise.R2_nonneg hpos n
  have hR1 := Normalise.R2_le hξ2 n
  have hCR := CR_nonneg n
  have e1 : T * ((1 + ξ) ^ n)⁻¹ - T₀ - Lm - LN + n * T₀ * ξ
      = (T - T₀ - Lm - LN) + (-((n : ℝ) * ξ * (T - T₀))) + R2 n ξ * T := by
    unfold Normalise.R2; ring
  rw [e1]
  have hT : |T| ≤ (1 + a) * T₀ := by
    have h1 : |T| ≤ |T - T₀| + |T₀| := by
      calc |T| = |(T - T₀) + T₀| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
    have h2 : a * e * T₀ ≤ a * T₀ := by
      have : e ≤ 1 := by linarith
      nlinarith [mul_nonneg ha hT₀]
    rw [abs_of_nonneg hT₀] at h1; linarith
  have hxi2 : ξ ^ 2 ≤ (3 * e) ^ 2 := sq_le_of_abs_le' hξ
  have b1 : |-((n : ℝ) * ξ * (T - T₀))| ≤ n * (3 * e) * (a * e * T₀) := by
    rw [abs_neg, abs_mul, abs_mul, Nat.abs_cast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg n)) hTa (abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg n) (by linarith))
  have b2 : |R2 n ξ * T| ≤ CR n * (3 * e) ^ 2 * ((1 + a) * T₀) := by
    rw [abs_mul, abs_of_nonneg hR0]
    exact mul_le_mul (hR1.trans (mul_le_mul_of_nonneg_left hxi2 hCR)) hT (abs_nonneg _)
      (mul_nonneg hCR (sq_nonneg _))
  calc _ ≤ |T - T₀ - Lm - LN + -((n : ℝ) * ξ * (T - T₀))| + |R2 n ξ * T| := abs_add_le _ _
    _ ≤ |T - T₀ - Lm - LN| + |-((n : ℝ) * ξ * (T - T₀))| + |R2 n ξ * T| := by
      gcongr; exact abs_add_le _ _
    _ ≤ b * e ^ 2 * T₀ + n * (3 * e) * (a * e * T₀) + CR n * (3 * e) ^ 2 * ((1 + a) * T₀) :=
      add_le_add (add_le_add hTb b1) b2
    _ = _ := by unfold KR; ring

/-- `(ε + η)⁴ ≤ 8(ε⁴ + η²)` for `0 ≤ η ≤ 1` -/
theorem pow4_le {ε η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    (ε + η) ^ 4 ≤ 8 * (ε ^ 4 + η ^ 2) := by
  have h1 : (ε + η) ^ 2 ≤ 2 * (ε ^ 2 + η ^ 2) := by nlinarith [sq_nonneg (ε - η)]
  have h2 : (ε ^ 2 + η ^ 2) ^ 2 ≤ 2 * (ε ^ 4 + η ^ 4) := by nlinarith [sq_nonneg (ε ^ 2 - η ^ 2)]
  have h3 : η ^ 4 ≤ η ^ 2 := by
    have : η ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg η]
  have h4 : (ε + η) ^ 4 ≤ (2 * (ε ^ 2 + η ^ 2)) ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg (ε + η)) h1 2
    calc (ε + η) ^ 4 = ((ε + η) ^ 2) ^ 2 := by ring
      _ ≤ _ := this
  nlinarith

/-- the final bookkeeping: `x = 1/d²`, `T₀ = m̃_n`, `m2 = m̃_2`, `m2n = m̃_{2n}` -/
theorem assemble {n KR ε η v vB vS T₀ m2 m2n x I : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (hvB : vB ≤ v + 8 * (ε * η) + 2 * η ^ 2) (hvS : vS ≤ v + 16 * (ε * η) + 4 * η ^ 2)
    (hvS0 : 0 ≤ vS) (h1 : T₀ ^ 2 ≤ m2n) (h2 : T₀ ^ 2 * m2 ≤ m2n)
    (hI : I ≤ 4 * (n ^ 2 * (T₀ ^ 2 * (4 / 3 * η ^ 2) + m2n * vB * x))
        + 4 * (n * T₀) ^ 2 * (vS * m2 * x)
        + 4 * ((n * η * T₀) ^ 2 + (KR * (ε + η) ^ 2 * T₀) ^ 2)) :
    I ≤ (96 * n ^ 2 + 32 * KR ^ 2) * (ε ^ 4 + η ^ 2 + (v + ε * η + η ^ 2) * x) * m2n := by
  have hm2n : 0 ≤ m2n := (sq_nonneg T₀).trans h1
  have hn2 : 0 ≤ n ^ 2 := sq_nonneg n
  have e4 := pow4_le (ε := ε) hη hη1
  have A1 : n ^ 2 * (T₀ ^ 2 * (4 / 3 * η ^ 2)) ≤ n ^ 2 * (m2n * (4 / 3 * η ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) hn2
  have A2 : n ^ 2 * (m2n * vB * x) ≤ n ^ 2 * (m2n * (v + 8 * (ε * η) + 2 * η ^ 2) * x) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvB hm2n) hx) hn2
  have A3 : (n * T₀) ^ 2 * (vS * m2 * x) ≤ n ^ 2 * (m2n * (v + 16 * (ε * η) + 4 * η ^ 2) * x) := by
    have : (n * T₀) ^ 2 * (vS * m2 * x) = n ^ 2 * ((T₀ ^ 2 * m2) * vS * x) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hx) hn2
    exact (mul_le_mul_of_nonneg_right h2 hvS0).trans (mul_le_mul_of_nonneg_left hvS hm2n)
  have A4 : (n * η * T₀) ^ 2 ≤ n ^ 2 * η ^ 2 * m2n := by
    have : (n * η * T₀) ^ 2 = n ^ 2 * η ^ 2 * T₀ ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have A5 : (KR * (ε + η) ^ 2 * T₀) ^ 2 ≤ KR ^ 2 * (8 * (ε ^ 4 + η ^ 2)) * m2n := by
    have : (KR * (ε + η) ^ 2 * T₀) ^ 2 = KR ^ 2 * (ε + η) ^ 4 * T₀ ^ 2 := by ring
    rw [this]
    exact mul_le_mul (mul_le_mul_of_nonneg_left e4 (sq_nonneg KR)) h1 (sq_nonneg _)
      (mul_nonneg (sq_nonneg KR) (by positivity))
  have p1 : 0 ≤ n ^ 2 * ε ^ 4 * m2n := by positivity
  have p2 : 0 ≤ n ^ 2 * η ^ 2 * m2n := by positivity
  have p3 : 0 ≤ n ^ 2 * m2n * x * v := by positivity
  have p4 : 0 ≤ n ^ 2 * m2n * x * η ^ 2 := by positivity
  have p5 : 0 ≤ KR ^ 2 * (v + ε * η + η ^ 2) * x * m2n := by positivity
  have p6 : 0 ≤ n ^ 2 * m2n * x * (ε * η) := by positivity
  nlinarith

end Real

/-! ## The one-step objects -/

section Matrix

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- `σ_U = U† ρ U` -/
def sig (ρ : Mat d) (U : UG d) : Mat d :=
  star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)

theorem continuous_sig (ρ : Mat d) : Continuous (sig ρ) := continuous_V ρ

theorem sig_pow (ρ : Mat d) (U : UG d) (n : ℕ) : sig ρ U ^ n = sig (ρ ^ n) U := conjV_pow U ρ n

theorem sig_psd {ρ : Mat d} (hρ : ρ.PosSemidef) (U : UG d) : (sig ρ U).PosSemidef :=
  hρ.conjTranspose_mul_mul_same (U : Mat d)

theorem trace_sig (ρ : Mat d) (U : UG d) : (sig ρ U).trace = ρ.trace := by
  have hUU : (U : Matrix (Fin d) (Fin d) ℂ) * star (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  unfold sig
  rw [Matrix.trace_mul_comm (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ), ← Matrix.mul_assoc, hUU,
    Matrix.one_mul]

theorem trace_eq_ofReal {P : Mat d} (hP : P.IsHermitian) : P.trace = ((P.trace.re : ℝ) : ℂ) := by
  simpa using trace_mul_eq_ofReal hP Matrix.isHermitian_one

/-- `Y_U = B σ_U B + 𝒩(σ_U)`, one effect-chain step from `ρ` -/
def Yf (B : Mat d) (K : ι → Mat d) (ρ : Mat d) (U : UG d) : Mat d :=
  B * sig ρ U * B + noiseMap K (sig ρ U)

theorem effStep_eq_Yf {B : Mat d} (hB : B.IsHermitian) (K : ι → Mat d) (ρ : Mat d) (U : UG d) :
    effStep (kraus B K) U ρ = Yf B K ρ U :=
  effStep_kraus_herm hB K U ρ

theorem trace_Yf {B : Mat d} (hB : B.IsHermitian) (K : ι → Mat d) (ρ : Mat d) (U : UG d) :
    (Yf B K ρ U).trace = (Lfw (kraus B K) * sig ρ U).trace := by
  unfold Yf
  rw [Rates.Lfw_kraus hB, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add]
  congr 1
  · rw [Matrix.trace_mul_comm (B * sig ρ U) B, ← Matrix.mul_assoc]
  · simp only [noiseMap, Lfw, Matrix.trace_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_mul_comm ((K i)ᴴ * sig ρ U) (K i), ← Matrix.mul_assoc]

/-- `re tr Y_U = 1 + ξ(U)`, `ξ = re tr(C_* σ_U)`, `C_* = Lfw − 1` -/
theorem trace_Yf_re {B : Mat d} (hB : B.IsHermitian) (K : ι → Mat d) {ρ : Mat d}
    (htr : ρ.trace = 1) (U : UG d) :
    (Yf B K ρ U).trace.re = 1 + xi ρ (Lfw (kraus B K) - 1) U := by
  have h1 : xi ρ (Lfw (kraus B K) - 1) U = (Lfw (kraus B K) * sig ρ U).trace.re - 1 := by
    show ((Lfw (kraus B K) - 1) * sig ρ U).trace.re = _
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, trace_sig, htr]
    simp
  rw [h1, trace_Yf hB]; ring

theorem mt_Yf {B : Mat d} (hB : B.IsHermitian) (K : ι → Mat d) {ρ : Mat d} (htr : ρ.trace = 1)
    (n : ℕ) (U : UG d) :
    mt n (Yf B K ρ U) = (d : ℝ) ^ (n - 1) * ((Yf B K ρ U) ^ n).trace.re
      * ((1 + xi ρ (Lfw (kraus B K) - 1) U) ^ n)⁻¹ := by
  unfold mt; rw [trace_Yf_re hB K htr, div_eq_mul_inv]

theorem mt_of_trace_one {ρ : Mat d} (htr : ρ.trace = 1) (k : ℕ) :
    mt k ρ = (d : ℝ) ^ (k - 1) * (ρ ^ k).trace.re := by
  have h1 : ρ.trace.re = 1 := by rw [htr]; simp
  simp [mt, h1]

theorem T0_eq {ρ : Mat d} (htr : ρ.trace = 1) (n : ℕ) (U : UG d) :
    (d : ℝ) ^ (n - 1) * ((sig ρ U) ^ n).trace.re = mt n ρ := by
  rw [mt_of_trace_one htr, sig_pow, trace_sig]

/-- `T(U) = d^{n−1} re tr Y_Uⁿ` -/
def Tf (n : ℕ) (B : Mat d) (K : ι → Mat d) (ρ : Mat d) (U : UG d) : ℝ :=
  (d : ℝ) ^ (n - 1) * ((Yf B K ρ U) ^ n).trace.re

/-- `L_mon(U) = n d^{n−1} re tr(σⁿ C_B)`, `C_B = B² − 1` -/
def Lmf (n : ℕ) (B ρ : Mat d) (U : UG d) : ℝ := (d : ℝ) ^ (n - 1) * monC1 n (sig ρ U) (B * B - 1)

/-- `L_N(U) = n d^{n−1} re tr(σⁿ⁻¹ 𝒩(σ))` -/
def LNf (n : ℕ) (K : ι → Mat d) (ρ : Mat d) (U : UG d) : ℝ :=
  (d : ℝ) ^ (n - 1) * noiseL n K (sig ρ U)

/-- `m̃_n(Y_U) − m̃_n(ρ) = T(U)(1 + ξ(U))^{−n} − m̃_n(ρ)` -/
def Df (n : ℕ) (B : Mat d) (K : ι → Mat d) (ρ : Mat d) (U : UG d) : ℝ :=
  Tf n B K ρ U * ((1 + xi ρ (Lfw (kraus B K) - 1) U) ^ n)⁻¹ - mt n ρ

/-- the remainder `R' = (m̃_n(Y) − m̃_n) − L_mon − L_N + n m̃_n ξ` -/
def Rf (n : ℕ) (B : Mat d) (K : ι → Mat d) (ρ : Mat d) (U : UG d) : ℝ :=
  Df n B K ρ U - Lmf n B ρ U - LNf n K ρ U + n * mt n ρ * xi ρ (Lfw (kraus B K) - 1) U

theorem monC1_sig (n : ℕ) (ρ C : Mat d) (U : UG d) :
    monC1 n (sig ρ U) C = n * xi (ρ ^ n) C U := by
  show (n : ℝ) * ((sig ρ U) ^ n * C).trace.re = n * (C * sig (ρ ^ n) U).trace.re
  rw [sig_pow, Matrix.trace_mul_comm]

theorem Lmf_eq (n : ℕ) (B ρ : Mat d) (U : UG d) :
    Lmf n B ρ U = (n : ℝ) * (d : ℝ) ^ (n - 1) * xi (ρ ^ n) (B * B - 1) U := by
  unfold Lmf; rw [monC1_sig]; ring

/-! ### Continuity -/

theorem continuous_re_trace {F : UG d → Mat d} (hF : Continuous F) :
    Continuous fun U => (F U).trace.re :=
  Complex.continuous_re.comp hF.matrix_trace

theorem continuous_noiseMap_sig (K : ι → Mat d) (ρ : Mat d) :
    Continuous fun U : UG d => noiseMap K (sig ρ U) := by
  show Continuous fun U : UG d => ∑ i, (K i)ᴴ * sig ρ U * K i
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.matrix_mul (continuous_sig ρ)).matrix_mul continuous_const

theorem continuous_Yf (B : Mat d) (K : ι → Mat d) (ρ : Mat d) : Continuous (Yf B K ρ) :=
  ((continuous_const.matrix_mul (continuous_sig ρ)).matrix_mul continuous_const).add
    (continuous_noiseMap_sig K ρ)

theorem continuous_Tf (n : ℕ) (B : Mat d) (K : ι → Mat d) (ρ : Mat d) : Continuous (Tf n B K ρ) :=
  continuous_const.mul (continuous_re_trace ((continuous_Yf B K ρ).pow n))

theorem continuous_Lmf (n : ℕ) (B ρ : Mat d) : Continuous (Lmf n B ρ) := by
  have : Lmf n B ρ = fun U => (n : ℝ) * (d : ℝ) ^ (n - 1) * xi (ρ ^ n) (B * B - 1) U :=
    funext (Lmf_eq n B ρ)
  rw [this]
  exact continuous_const.mul (continuous_xi _ _)

theorem continuous_LNf (n : ℕ) (K : ι → Mat d) (ρ : Mat d) : Continuous (LNf n K ρ) := by
  show Continuous fun U : UG d =>
    (d : ℝ) ^ (n - 1) * ((n : ℝ) * ((sig ρ U) ^ (n - 1) * noiseMap K (sig ρ U)).trace.re)
  exact continuous_const.mul (continuous_const.mul (continuous_re_trace
    (((continuous_sig ρ).pow (n - 1)).matrix_mul (continuous_noiseMap_sig K ρ))))

theorem intc {f : UG d → ℝ} (hf : Continuous f) : Integrable f (haarU (d := d)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### A general degree-two twirl: `E ξ²` for `tr P ≠ 1`, `tr C ≠ 0` -/

theorem integral_xi_sq_gen (hd : 2 ≤ d) {P C : Mat d} (hP : P.IsHermitian) (hC : C.IsHermitian) :
    ∫ U, xi P C U ^ 2 ∂haarU
      = (((d : ℝ) * P.trace.re ^ 2 - (P * P).trace.re) * C.trace.re ^ 2
          + ((d : ℝ) * (P * P).trace.re - P.trace.re ^ 2) * (C * C).trace.re)
        / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
  have h := integral_trace_mul_trace C C P P hd
  have hc : Continuous fun U : UG d =>
      (C * (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        * (C * (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ))).trace :=
    (Continuous.matrix_trace (continuous_const.matrix_mul (continuous_V P))).mul
      (Continuous.matrix_trace (continuous_const.matrix_mul (continuous_V P)))
  have h2 := integral_re_complex hc
  rw [h] at h2
  have hpt : ∀ U : UG d, xi P C U ^ 2 =
      ((C * (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        * (C * (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ))).trace).re := by
    intro U
    rw [trace_xi hP hC U, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  simp_rw [hpt]
  rw [h2]
  obtain ⟨p, hp⟩ : ∃ p : ℝ, P.trace = (p : ℂ) := ⟨_, trace_eq_ofReal hP⟩
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, C.trace = (c : ℂ) := ⟨_, trace_eq_ofReal hC⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, (P * P).trace = (q : ℂ) := ⟨_, trace_mul_eq_ofReal hP hP⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (C * C).trace = (s : ℂ) := ⟨_, trace_mul_eq_ofReal hC hC⟩
  rw [hp, hc', hq, hs]
  simp only [Complex.ofReal_re]
  rw [← Complex.ofReal_re ((((d : ℝ) * p ^ 2 - q) * c ^ 2 + ((d : ℝ) * q - p ^ 2) * s)
    / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)))]
  congr 1
  push_cast
  ring

theorem integral_xi_sq_le_gen (hd : 2 ≤ d) {P C : Mat d} (hP : P.IsHermitian) (hC : C.IsHermitian) :
    ∫ U, xi P C U ^ 2 ∂haarU
      ≤ (P.trace.re ^ 2 * C.trace.re ^ 2 + (P * P).trace.re * (C * C).trace.re)
        / ((d : ℝ) ^ 2 - 1) := by
  rw [integral_xi_sq_gen hd hP hC]
  have hq := trace_sq_nonneg hP
  have hs := trace_sq_nonneg hC
  have hden := den_pos hd
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  rw [div_le_div_iff₀ hden hd2]
  have key : ((d : ℝ) * P.trace.re ^ 2 - (P * P).trace.re) * C.trace.re ^ 2
      + ((d : ℝ) * (P * P).trace.re - P.trace.re ^ 2) * (C * C).trace.re
      ≤ (d : ℝ) * (P.trace.re ^ 2 * C.trace.re ^ 2 + (P * P).trace.re * (C * C).trace.re) := by
    nlinarith [mul_nonneg hq (sq_nonneg C.trace.re), mul_nonneg (sq_nonneg P.trace.re) hs]
  calc _ ≤ (d : ℝ) * (P.trace.re ^ 2 * C.trace.re ^ 2 + (P * P).trace.re * (C * C).trace.re)
        * ((d : ℝ) ^ 2 - 1) := mul_le_mul_of_nonneg_right key hd2.le
    _ = _ := by ring

/-! ### Anchored log-convexity for `tr ρ = 1` -/

theorem mt_mul_le' {ρ : Mat d} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hd : 0 < d) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) : mt a ρ * mt b ρ ≤ mt (a + b - 1) ρ := by
  rw [mt_eq_lc hρ.1 htr hd ha, mt_eq_lc hρ.1 htr hd hb, mt_eq_lc hρ.1 htr hd (by omega)]
  exact LogConvex.mt_mul_le hd (lc_nonneg hρ) (lc_sum hρ htr) ha hb

theorem mt_sq_le {ρ : Mat d} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hd : 0 < d) {n : ℕ}
    (hn : 1 ≤ n) : mt n ρ ^ 2 ≤ mt (2 * n) ρ := by
  have h1 := mt_mul_le' hρ htr hd hn hn
  have h2 := mt_le_succ hρ htr hd (by omega : 1 ≤ n + n - 1)
  have e : n + n - 1 + 1 = 2 * n := by omega
  rw [e] at h2
  rw [sq]; linarith

theorem mt_sq_mul_le {ρ : Mat d} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hd : 0 < d) {n : ℕ}
    (hn : 1 ≤ n) : mt n ρ ^ 2 * mt 2 ρ ≤ mt (2 * n) ρ := by
  have h1 := mt_mul_le' hρ htr hd hn hn
  have h2 := mt_mul_le' hρ htr hd (by omega : 1 ≤ n + n - 1) (by norm_num : 1 ≤ 2)
  have e : n + n - 1 + 2 - 1 = 2 * n := by omega
  rw [e] at h2
  have hm2 := mt_nonneg' hρ htr hd (by norm_num : 1 ≤ 2)
  calc mt n ρ ^ 2 * mt 2 ρ = (mt n ρ * mt n ρ) * mt 2 ρ := by ring
    _ ≤ mt (n + n - 1) ρ * mt 2 ρ := mul_le_mul_of_nonneg_right h1 hm2
    _ ≤ _ := h2

/-! ### Normalisation `tr X = 1` -/

theorem effStep_smul (K : ι → Mat d) (u : UG d) (c : ℝ) (X : Mat d) :
    effStep K u (c • X) = c • effStep K u X := by
  simp only [effStep, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]

theorem mt_smul {c : ℝ} (hc : 0 < c) (k : ℕ) (X : Mat d) : mt k (c • X) = mt k X := by
  unfold mt
  rw [smul_pow, Matrix.trace_smul, Matrix.trace_smul, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul, mul_pow, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero k hc.ne')]

theorem normalise_facts {X : Mat d} (hX : X.PosSemidef) (hT : 0 < X.trace.re) :
    ((X.trace.re)⁻¹ • X).PosSemidef ∧ ((X.trace.re)⁻¹ • X).trace = 1 := by
  refine ⟨hX.smul (inv_nonneg.2 hT.le), ?_⟩
  have hXr : X.trace = ((X.trace.re : ℝ) : ℂ) := trace_eq_ofReal hX.1
  set r := X.trace.re with hr
  rw [Matrix.trace_smul, hXr, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hT.ne',
    Complex.ofReal_one]

end Matrix

/-! ## Pointwise facts -/

/-- the per-`U` inputs (tr ρ = 1): `|T − T₀| ≤ a e T₀`, `|T − T₀ − L_mon − L_N| ≤ b e² T₀`, `|ξ| ≤ 3e`,
`0 ≤ L_N ≤ nη T₀` (`e = ε + η`, `T₀ = m̃_n(ρ)`) -/
theorem pointwise (n : ℕ) (hn : 1 ≤ n) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      NF B K ε η → 2 ≤ d → ε + η ≤ 1 / 6 → ∀ ρ : Mat d, ρ.PosSemidef → ρ.trace = 1 →
      ∀ U : UG d,
      |Tf n B K ρ U - mt n ρ| ≤ a * (ε + η) * mt n ρ ∧
      |Tf n B K ρ U - mt n ρ - Lmf n B ρ U - LNf n K ρ U| ≤ b * (ε + η) ^ 2 * mt n ρ ∧
      |xi ρ (Lfw (kraus B K) - 1) U| ≤ 3 * (ε + η) ∧
      0 ≤ LNf n K ρ U ∧ LNf n K ρ U ≤ n * η * mt n ρ := by
  obtain ⟨C₀, hC₀, h₀⟩ := pathwise_zeroth n hn
  obtain ⟨C₁, hC₁, h₁⟩ := pathwise_first_full n hn
  refine ⟨C₀, C₁, hC₀, hC₁, ?_⟩
  intro d ι _ B K ε η h hd hεη ρ hρ htr U
  have hd0 : 0 < d := by omega
  have hε0 := Rates.eps_nonneg h hd0
  have hη0 := Rates.eta_nonneg h hd0
  have hε3 : ε ≤ 1 / 3 := by linarith
  have hη1 : η ≤ 1 := by linarith
  have hσ := sig_psd hρ U
  have hP := h.toPW
  have hT0 := T0_eq htr n U
  have hm := mt_nonneg' hρ htr hd0 hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := h₀ B K (sig ρ U) hP hσ hε0 hε3 hη0 hη1
    rw [hT0] at this
    exact this
  · have := h₁ B K (sig ρ U) hP hσ hε0 hε3 hη0 hη1
    rw [mul_add, mul_add, hT0] at this
    have e : Tf n B K ρ U - mt n ρ - Lmf n B ρ U - LNf n K ρ U
        = Tf n B K ρ U - (mt n ρ + Lmf n B ρ U + LNf n K ρ U) := by ring
    rw [e]
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_right _ hm
    apply mul_le_mul_of_nonneg_left _ hC₁
    nlinarith [mul_nonneg hε0 hη0]
  · obtain ⟨hlo, hhi⟩ := Rates.Cstar_bounds h hd0 (by linarith)
    have h1 := Rates.abs_re_trace_mul_le hlo hhi hσ
    have h2 : (sig ρ U).trace.re = 1 := by rw [trace_sig, htr]; simp
    rw [h2, mul_one] at h1
    calc |xi ρ (Lfw (kraus B K) - 1) U| = |((Lfw (kraus B K) - 1) * sig ρ U).trace.re| := rfl
      _ ≤ 3 * ε + η := h1
      _ ≤ 3 * (ε + η) := by linarith
  · exact (noiseL_bounds hP hσ hη0 hn).1
  · have := (noiseL_bounds hP hσ hη0 hn).2
    rw [hT0] at this
    exact this

/-! ## Main results for `tr ρ = 1` -/

theorem core_pathwise (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      NF B K ε η → 2 ≤ d → ε + η ≤ 1 / 6 → ∀ ρ : Mat d, ρ.PosSemidef → ρ.trace = 1 →
      ∀ U : UG d, |mt n (effStep (kraus B K) U ρ) - mt n ρ| ≤ C * (ε + η) * mt n ρ := by
  obtain ⟨a, b, ha, hb, hpt⟩ := pointwise n hn
  refine ⟨2 ^ n * a + 3 * n + 2 * CR n, ?_, ?_⟩
  · have := CR_nonneg n
    have : 0 ≤ (2 : ℝ) ^ n * a := mul_nonneg (by positivity) ha
    positivity
  intro d ι _ B K ε η h hd hεη ρ hρ htr U
  obtain ⟨h1, -, h3, -, -⟩ := hpt B K h hd hεη ρ hρ htr U
  have hd0 : 0 < d := by omega
  rw [effStep_eq_Yf h.herm, mt_Yf h.herm K htr]
  exact real_zeroth (mt_nonneg' hρ htr hd0 hn)
    (by linarith [Rates.eps_nonneg h hd0, Rates.eta_nonneg h hd0]) hεη h3 ha h1

theorem core_sq (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      NF B K ε η → 2 ≤ d → ε + η ≤ 1 / 6 → ∀ ρ : Mat d, ρ.PosSemidef → ρ.trace = 1 →
      ∫ U, (mt n (effStep (kraus B K) U ρ) - mt n ρ) ^ 2 ∂haarU
        ≤ C * Delta2 d (vRate (kraus B K)) ε η * mt (2 * n) ρ := by
  obtain ⟨a, b, ha, hb, hpt⟩ := pointwise n hn
  refine ⟨96 * n ^ 2 + 32 * KR n a b ^ 2, by positivity, ?_⟩
  intro d ι _ B K ε η h hd hεη ρ hρ htr
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hdd : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have hε0 := Rates.eps_nonneg h hd0
  have hη0 := Rates.eta_nonneg h hd0
  have hε1 : ε ≤ 1 := by linarith
  have hη1 : η ≤ 1 := by linarith
  have he0 : 0 ≤ ε + η := by linarith
  have hT₀ : 0 ≤ mt n ρ := mt_nonneg' hρ htr hd0 hn
  have hCsH : (Lfw (kraus B K) - 1).IsHermitian :=
    (Rates.Lfw_psd (kraus B K)).1.sub Matrix.isHermitian_one
  have hCst : (Lfw (kraus B K) - 1).trace = 0 := by
    have h1 : (Lfw (kraus B K)).trace = (d : ℂ) := by
      rw [← Rates.trace_Lst_eq_Lfw, trace_eq_ofReal (Rates.Lst_psd _).1, h.norm]
      simp
    rw [Matrix.trace_sub, h1, Matrix.trace_one, Fintype.card_fin, sub_self]
  have P := fun U => hpt B K h hd hεη ρ hρ htr U
  have hξ : ∀ U, |xi ρ (Lfw (kraus B K) - 1) U| ≤ 3 * (ε + η) := fun U => (P U).2.2.1
  have hpos : ∀ U, 0 < 1 + xi ρ (Lfw (kraus B K) - 1) U := fun U => by
    have := hξ U; linarith [(abs_le.1 this).1]
  -- rewrite the integrand
  have hD : ∀ U, mt n (effStep (kraus B K) U ρ) - mt n ρ = Df n B K ρ U := fun U => by
    rw [effStep_eq_Yf h.herm, mt_Yf h.herm K htr]; rfl
  simp_rw [hD]
  -- continuity
  have cX : Continuous (xi ρ (Lfw (kraus B K) - 1)) := continuous_xi _ _
  have cD : Continuous (Df n B K ρ) := by
    have : Continuous fun U => ((1 + xi ρ (Lfw (kraus B K) - 1) U) ^ n)⁻¹ :=
      ((continuous_const.add cX).pow n).inv₀ fun U => (pow_pos (hpos U) n).ne'
    show Continuous fun U => Tf n B K ρ U * ((1 + xi ρ (Lfw (kraus B K) - 1) U) ^ n)⁻¹ - mt n ρ
    exact ((continuous_Tf n B K ρ).mul this).sub continuous_const
  have cLm := continuous_Lmf n B ρ
  have cLN := continuous_LNf n K ρ
  have cR : Continuous (Rf n B K ρ) := by
    show Continuous fun U => Df n B K ρ U - Lmf n B ρ U - LNf n K ρ U
      + n * mt n ρ * xi ρ (Lfw (kraus B K) - 1) U
    exact ((cD.sub cLm).sub cLN).add (continuous_const.mul cX)
  -- pointwise remainder and the square bound
  have hR : ∀ U, |Rf n B K ρ U| ≤ KR n a b * (ε + η) ^ 2 * mt n ρ := fun U => by
    obtain ⟨h1, h2, h3, -, -⟩ := P U
    exact real_remainder hT₀ he0 hεη h3 ha h1 h2
  have hsq : ∀ U, Df n B K ρ U ^ 2 ≤
      (4 * Lmf n B ρ U ^ 2 + 4 * ((n : ℝ) * mt n ρ) ^ 2 * xi ρ (Lfw (kraus B K) - 1) U ^ 2)
        + 4 * (LNf n K ρ U ^ 2 + Rf n B K ρ U ^ 2) := fun U => by
    have e1 : Df n B K ρ U = Lmf n B ρ U + LNf n K ρ U
        + (-((n : ℝ) * mt n ρ * xi ρ (Lfw (kraus B K) - 1) U)) + Rf n B K ρ U := by
      unfold Rf; ring
    rw [e1]
    have h4 := sq_add4_le (Lmf n B ρ U) (LNf n K ρ U)
      (-((n : ℝ) * mt n ρ * xi ρ (Lfw (kraus B K) - 1) U)) (Rf n B K ρ U)
    have e2 : (-((n : ℝ) * mt n ρ * xi ρ (Lfw (kraus B K) - 1) U)) ^ 2
        = ((n : ℝ) * mt n ρ) ^ 2 * xi ρ (Lfw (kraus B K) - 1) U ^ 2 := by ring
    rw [e2] at h4
    linarith
  -- integrals
  have iD : Integrable (fun U => Df n B K ρ U ^ 2) haarU := intc (cD.pow 2)
  have i1 : Integrable (fun U => Lmf n B ρ U ^ 2) haarU := intc (cLm.pow 2)
  have i2 : Integrable (fun U => xi ρ (Lfw (kraus B K) - 1) U ^ 2) haarU := intc (cX.pow 2)
  have i3 : Integrable (fun U => LNf n K ρ U ^ 2 + Rf n B K ρ U ^ 2) haarU :=
    intc ((cLN.pow 2).add (cR.pow 2))
  have i12 : Integrable (fun U => 4 * Lmf n B ρ U ^ 2
      + 4 * ((n : ℝ) * mt n ρ) ^ 2 * xi ρ (Lfw (kraus B K) - 1) U ^ 2) haarU :=
    (i1.const_mul 4).add (i2.const_mul (4 * ((n : ℝ) * mt n ρ) ^ 2))
  have i123 : Integrable (fun U => (4 * Lmf n B ρ U ^ 2
      + 4 * ((n : ℝ) * mt n ρ) ^ 2 * xi ρ (Lfw (kraus B K) - 1) U ^ 2)
      + 4 * (LNf n K ρ U ^ 2 + Rf n B K ρ U ^ 2)) haarU := i12.add (i3.const_mul 4)
  have step1 : ∫ U, Df n B K ρ U ^ 2 ∂haarU ≤ ∫ U, ((4 * Lmf n B ρ U ^ 2
      + 4 * ((n : ℝ) * mt n ρ) ^ 2 * xi ρ (Lfw (kraus B K) - 1) U ^ 2)
      + 4 * (LNf n K ρ U ^ 2 + Rf n B K ρ U ^ 2)) ∂haarU := integral_mono iD i123 hsq
  rw [integral_add i12 (i3.const_mul 4), integral_add (i1.const_mul 4)
    (i2.const_mul (4 * ((n : ℝ) * mt n ρ) ^ 2)), integral_const_mul, integral_const_mul,
    integral_const_mul] at step1
  -- (L) the monitoring term
  have hρn : (ρ ^ n).IsHermitian := hρ.1.pow n
  have hBB : (B * B).IsHermitian := by
    simpa [h.herm.eq] using Matrix.isHermitian_mul_conjTranspose_self B
  have hCB : (B * B - 1).IsHermitian := hBB.sub Matrix.isHermitian_one
  have hLm_eq : ∀ U, Lmf n B ρ U ^ 2
      = ((n : ℝ) * (d : ℝ) ^ (n - 1)) ^ 2 * xi (ρ ^ n) (B * B - 1) U ^ 2 := fun U => by
    rw [Lmf_eq]; ring
  have bL0 : ∫ U, Lmf n B ρ U ^ 2 ∂haarU
      = ((n : ℝ) * (d : ℝ) ^ (n - 1)) ^ 2 * ∫ U, xi (ρ ^ n) (B * B - 1) U ^ 2 ∂haarU := by
    simp_rw [hLm_eq]; exact integral_const_mul _ _
  have bL1 := integral_xi_sq_le_gen hd hρn hCB
  -- `tr C_B = −d η₁`
  have hc : (B * B - 1).trace.re = -(Lst K).trace.re := by
    rw [Matrix.trace_sub, Complex.sub_re, Rates.trace_BB h, Matrix.trace_one, Fintype.card_fin]
    simp
  have hc2 : (B * B - 1).trace.re ^ 2 / ((d : ℝ) ^ 2 - 1) ≤ 4 / 3 * η ^ 2 := by
    rw [div_le_iff₀ hd2, hc, neg_sq, Rates.eta1_mul K hd0]
    have h1 := Rates.eta1_nonneg K
    have h2 := Rates.eta1_le h hd0
    have h3 : Rates.eta1 K ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ h1 h2 2
    have h4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hdd.le, mul_le_mul_of_nonneg_left h4 (sq_nonneg η)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hT₀eq : mt (m + 1) ρ = (d : ℝ) ^ m * (ρ ^ (m + 1)).trace.re := by
    rw [mt_of_trace_one htr]; simp
  have hm2neq : mt (2 * (m + 1)) ρ = (d : ℝ) ^ (2 * m + 1) * (ρ ^ (m + 1) * ρ ^ (m + 1)).trace.re := by
    rw [mt_of_trace_one htr, ← pow_add]
    have e : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have e2 : 2 * (m + 1) = m + 1 + (m + 1) := by ring
    rw [e, e2]
  have bL : ∫ U, Lmf (m + 1) B ρ U ^ 2 ∂haarU
      ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * (mt (m + 1) ρ ^ 2 * (4 / 3 * η ^ 2)
          + mt (2 * (m + 1)) ρ * Rates.vB B * (1 / (d : ℝ) ^ 2)) := by
    rw [bL0]
    have hdm : (d : ℝ) ≠ 0 := by positivity
    calc _ ≤ (((m + 1 : ℕ) : ℝ) * (d : ℝ) ^ (m + 1 - 1)) ^ 2
          * (((ρ ^ (m + 1)).trace.re ^ 2 * (B * B - 1).trace.re ^ 2
            + (ρ ^ (m + 1) * ρ ^ (m + 1)).trace.re * ((B * B - 1) * (B * B - 1)).trace.re)
            / ((d : ℝ) ^ 2 - 1)) := mul_le_mul_of_nonneg_left bL1 (sq_nonneg _)
      _ = ((m + 1 : ℕ) : ℝ) ^ 2 * (mt (m + 1) ρ ^ 2 * ((B * B - 1).trace.re ^ 2 / ((d : ℝ) ^ 2 - 1))
          + mt (2 * (m + 1)) ρ * Rates.vB B * (1 / (d : ℝ) ^ 2)) := by
        rw [hT₀eq, hm2neq]
        unfold Rates.vB
        simp only [Nat.add_sub_cancel]
        field_simp
        ring
      _ ≤ _ := by
        gcongr
  -- (X) the normalisation term
  have bX : ∫ U, xi ρ (Lfw (kraus B K) - 1) U ^ 2 ∂haarU
      ≤ Rates.vStar (kraus B K) * mt 2 ρ * (1 / (d : ℝ) ^ 2) := by
    rw [integral_xi_sq_mt hd hρ.1 htr hCsH hCst]
    have ht := trace_sq_nonneg hCsH
    have e : Rates.vStar (kraus B K) * mt 2 ρ * (1 / (d : ℝ) ^ 2)
        = ((Lfw (kraus B K) - 1) * (Lfw (kraus B K) - 1)).trace.re * mt 2 ρ
          / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
      unfold Rates.vStar
      have hdm : (d : ℝ) ≠ 0 := by positivity
      have hd2m : (d : ℝ) ^ 2 - 1 ≠ 0 := hd2.ne'
      field_simp
    rw [e, div_le_div_iff_of_pos_right (den_pos hd)]
    nlinarith
  -- (N) the pathwise terms
  have bN : ∫ U, (LNf (m + 1) K ρ U ^ 2 + Rf (m + 1) B K ρ U ^ 2) ∂haarU
      ≤ (((m + 1 : ℕ) : ℝ) * η * mt (m + 1) ρ) ^ 2
        + (KR (m + 1) a b * (ε + η) ^ 2 * mt (m + 1) ρ) ^ 2 := by
    refine (le_abs_self _).trans (abs_integral_le_of_abs_le fun U => ?_)
    obtain ⟨-, -, -, h4, h5⟩ := P U
    have r1 : LNf (m + 1) K ρ U ^ 2 ≤ (((m + 1 : ℕ) : ℝ) * η * mt (m + 1) ρ) ^ 2 :=
      pow_le_pow_left₀ h4 h5 2
    have r2 := sq_le_of_abs_le' (hR U)
    rw [abs_of_nonneg (by positivity)]
    linarith
  -- rates
  have hv := Rates.vRate_nonneg (kraus B K) hd
  have hη₁ := Rates.eta1_le h hd0
  have hη₁0 := Rates.eta1_nonneg K
  have hvB : Rates.vB B ≤ vRate (kraus B K) + 8 * (ε * η) + 2 * η ^ 2 := by
    have := (abs_le.1 (Rates.abs_vRate_sub_vB_le h hd hε1)).1
    linarith [mul_le_mul_of_nonneg_left hη₁ (by linarith : (0 : ℝ) ≤ 6 * ε + η), sq_nonneg η]
  have hvS : Rates.vStar (kraus B K) ≤ vRate (kraus B K) + 16 * (ε * η) + 4 * η ^ 2 := by
    have := (abs_le.1 (Rates.abs_vStar_sub_vB_le h hd hε1)).2
    linarith [mul_le_mul_of_nonneg_left hη₁ (by linarith : (0 : ℝ) ≤ 6 * ε + η), sq_nonneg η]
  have hvS0 : 0 ≤ Rates.vStar (kraus B K) := by
    unfold Rates.vStar
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) (trace_sq_nonneg hCsH)) hd2.le
  have hm2 : 0 ≤ mt 2 ρ := mt_nonneg' hρ htr hd0 (by norm_num)
  have h1 := mt_sq_le hρ htr hd0 hn
  have h2 := mt_sq_mul_le hρ htr hd0 hn
  have hI : ∫ U, Df (m + 1) B K ρ U ^ 2 ∂haarU
      ≤ 4 * (((m + 1 : ℕ) : ℝ) ^ 2 * (mt (m + 1) ρ ^ 2 * (4 / 3 * η ^ 2)
          + mt (2 * (m + 1)) ρ * Rates.vB B * (1 / (d : ℝ) ^ 2)))
        + 4 * (((m + 1 : ℕ) : ℝ) * mt (m + 1) ρ) ^ 2
          * (Rates.vStar (kraus B K) * mt 2 ρ * (1 / (d : ℝ) ^ 2))
        + 4 * ((((m + 1 : ℕ) : ℝ) * η * mt (m + 1) ρ) ^ 2
          + (KR (m + 1) a b * (ε + η) ^ 2 * mt (m + 1) ρ) ^ 2) := by
    refine step1.trans ?_
    have := mul_le_mul_of_nonneg_left bX
      (by positivity : (0 : ℝ) ≤ 4 * (((m + 1 : ℕ) : ℝ) * mt (m + 1) ρ) ^ 2)
    linarith
  have fin := assemble (n := ((m + 1 : ℕ) : ℝ)) hε0 hη0 hη1 hv
    (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ) ^ 2) hvB hvS hvS0 h1 h2 hI
  unfold Delta2
  rw [div_eq_mul_one_div (vRate (kraus B K) + ε * η + η ^ 2)]
  exact fin

/-! ## Main results -/

/-- **Lemma 6, pathwise part.** `|m̃_n(X') − m̃_n(X)| ≤ C_n (ε + η) m̃_n(X)`,
`X' = effStep (kraus B K) u X`, for `NF B K ε η`, `d ≥ 2`, `ε + η ≤ 1/6`, `X ⪰ 0`, `tr X > 0`. -/
theorem fluct_pathwise (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      NF B K ε η → 2 ≤ d → ε + η ≤ 1 / 6 → ∀ X : Mat d, X.PosSemidef → 0 < X.trace.re →
      ∀ u : UG d, |mt n (effStep (kraus B K) u X) - mt n X| ≤ C * (ε + η) * mt n X := by
  obtain ⟨C, hC, hcore⟩ := core_pathwise n hn
  refine ⟨C, hC, ?_⟩
  intro d ι _ B K ε η h hd hεη X hX hT u
  have hc : 0 < (X.trace.re)⁻¹ := inv_pos.2 hT
  obtain ⟨hρ, htr⟩ := normalise_facts hX hT
  have := hcore B K h hd hεη _ hρ htr u
  simpa only [effStep_smul, mt_smul hc] using this

/-- **Lemma 6, second moment.** `∫ (m̃_n(X') − m̃_n(X))² du ≤ C_n Δ₂ m̃_{2n}(X)`,
`Δ₂ = ε⁴ + η² + (v + εη + η²)/d²`, `v = vRate (kraus B K)`. -/
theorem fluct_sq (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      NF B K ε η → 2 ≤ d → ε + η ≤ 1 / 6 → ∀ X : Mat d, X.PosSemidef → 0 < X.trace.re →
      ∫ u, (mt n (effStep (kraus B K) u X) - mt n X) ^ 2 ∂haarU
        ≤ C * Delta2 d (vRate (kraus B K)) ε η * mt (2 * n) X := by
  obtain ⟨C, hC, hcore⟩ := core_sq n hn
  refine ⟨C, hC, ?_⟩
  intro d ι _ B K ε η h hd hεη X hX hT
  have hc : 0 < (X.trace.re)⁻¹ := inv_pos.2 hT
  obtain ⟨hρ, htr⟩ := normalise_facts hX hT
  have := hcore B K h hd hεη _ hρ htr
  simpa only [effStep_smul, mt_smul hc] using this

theorem Delta2_nonneg {d : ℕ} {v ε η : ℝ} (hv : 0 ≤ v) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    0 ≤ Delta2 d v ε η := by
  unfold Delta2; positivity

/-- **Lemma 6, second moment, tex form** (`m̃_{2n} ≤ m̃_{2n+1}`). -/
theorem fluct_sq' (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ},
      NF B K ε η → 2 ≤ d → ε + η ≤ 1 / 6 → ∀ X : Mat d, X.PosSemidef → 0 < X.trace.re →
      ∫ u, (mt n (effStep (kraus B K) u X) - mt n X) ^ 2 ∂haarU
        ≤ C * Delta2 d (vRate (kraus B K)) ε η * mt (2 * n + 1) X := by
  obtain ⟨C, hC, hsq⟩ := fluct_sq n hn
  refine ⟨C, hC, ?_⟩
  intro d ι _ B K ε η h hd hεη X hX hT
  have hd0 : 0 < d := by omega
  refine (hsq B K h hd hεη X hX hT).trans ?_
  have hc : 0 < (X.trace.re)⁻¹ := inv_pos.2 hT
  obtain ⟨hρ, htr⟩ := normalise_facts hX hT
  have hmono := mt_le_succ hρ htr hd0 (by omega : 1 ≤ 2 * n)
  rw [mt_smul hc, mt_smul hc] at hmono
  have hΔ := Delta2_nonneg (d := d) (Rates.vRate_nonneg (kraus B K) hd) (Rates.eps_nonneg h hd0)
    (Rates.eta_nonneg h hd0)
  exact mul_le_mul_of_nonneg_left hmono (mul_nonneg hC hΔ)

end Fluct

end NoisyA

#print axioms NoisyA.Fluct.fluct_pathwise
#print axioms NoisyA.Fluct.fluct_sq
#print axioms NoisyA.Fluct.fluct_sq'

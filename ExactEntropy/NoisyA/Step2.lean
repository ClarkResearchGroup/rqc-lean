import RqcLean.Haar.Twirl2
import ExactEntropy.NoisyA.Rates
import RqcLean.Analysis.Moments
import RqcLean.Matrix.Loewner
import RqcLean.Matrix.TracePower

/-!
# NoisyA/Step2: exact Haar expectations of Lemma 5, Step 2, in `C_B` form

Plan: `thmA_formal_plan.md`, §0 Decision 4, §4 row `Step2`. Source: `moment_theorem.tex`, Lemma 5 Step 2, with the
monitoring letters in `C_B = B² − 1` form instead of the tex's `A = B − 1` form.

Convention (that of `Twirl2` and of the effect chain `NoisyStatement.effStep`): `σ = sg U ρ = U†ρU`, `U` Haar,
`𝒩(σ) = ∑ᵢ Kᵢ† σ Kᵢ`, and the one-step matrix is `Y = BσB + 𝒩(σ)`. For a density-type `ρ` put
`m̃_k = mtr ρ k = (1/d) tr (dρ)ᵏ = d^{k−1} tr ρᵏ`. The three first/second-order terms of `d^{n−1} tr Yⁿ` are
* `c1 n σ C = n tr(σⁿ C)` (first monitoring coefficient, `C = C_B`),
* `c2 n σ C = (n/2) ∑_{a=0}^{n−2} tr(σ^{a+1} C σ^{n−1−a} C)` (second monitoring coefficient; this is the frame
  coefficient `(n/2) ∑_{a+b=n−2} tr(Γᵃ M Γᵇ M)` of `PolyMat.trace_coef_two` after `F Γᵃ F† = ρ^{a+1}`),
* `cN n σ K = n tr(σ^{n−1} 𝒩(σ))` (first-order noise term).

**Main results** (`2 ≤ d`, `ρ` Hermitian with `tr ρ = 1`, `C` Hermitian, `n ≥ 2`):
* `integral_c1`: `E d^{n−1} c1 = n m̃_n tr C / d`; for `C = C_B` under the normalisation `tr L = d`:
  `E d^{n−1} c1 = −n η₁ m̃_n` (`integral_c1_CB`).
* `integral_c2`: `E d^{n−1} c2 = v_C 𝖠_n(m̃) − v_C n(n−1)/(2d²) m̃_n + (tr C)²/(d²−1) (n(n−1)/2 m̃_n − 𝖠_n(m̃))`,
  `v_C = d tr C²/(d²−1)` (so `v_C = v_B` for `C = C_B`).
* `integral_cN`: `E d^{n−1} cN = n [d² s_K/(d²−1) (m̃_n − m̃_{n−1}) + d² η₁/(d²−1) (m̃_{n−1} − m̃_n/d²)]`,
  `s_K = ∑ᵢ |tr Kᵢ/d|²` (`Rates.sK`), `η₁ = tr ∑ Kᵢ†Kᵢ / d` (`Rates.eta1`). No orthogonality (NF2) is needed.
* **`integral_step2`** (the exact identity replacing the tex's (eq:exact-id)), with `B` Hermitian and `tr L = d`:
  `E d^{n−1}(c1 + c2 + cN)(C_B) = v_B 𝖠_n(m̃) + γ_eff 𝖡_n(m̃) + rem`,
  `rem = −v_B n(n−1)/(2d²) m̃_n + d²η₁²/(d²−1) (n(n−1)/2 m̃_n − 𝖠_n(m̃))` (`rem d n (vB B) (eta1 K) m̃`); here
  `(tr C_B)² = d²η₁²` exactly. Real-part version `integral_re_step2`.
* **`abs_integral_re_step2_sub_le`**: for `ρ ⪰ 0`, `tr ρ = 1` (log-convexity, `Rqc.LogConvex.mt_mul_le`)
  `|E Re d^{n−1}(c1 + c2 + cN) − v_B 𝖠_n − γ_eff 𝖡_n| ≤ n(n−1)/2 (v_B/d² + (4/3) η₁²) m̃_n`; NF form
  `abs_integral_re_step2_sub_le_NF`.
* **`integral_step2_pathwise`**, **`abs_integral_step2_pathwise_sub_le`**: the same two statements with the real
  integrand `d^{n−1}(monC1 n σ C_B + monC2 n σ C_B + noiseL n K σ)` of `Pathwise.pathwise_step1`, written unfolded
  (`Pathwise` is not imported; `simp only [monC1, monC2, noiseL, noiseMap]` matches it syntactically).
* Bridge to `Statement.mt`: `mt_eq_mtr` (`mt k X = m̃_k(X / tr X)` for `k ≥ 1`).

Note: `E[c1 + c2] = −nη₁ m̃_n + v_B 𝖠_n + O(…)` (plan Decision 4), and `E cN = nη₁ m̃_n + γ_eff 𝖡_n` exactly, so the
`−nη₁ m̃_n` cancels in the sum. All identities were checked exactly over Clifford 2-designs (`d = 2, …, 5`,
`n ≤ 6`, with and without NF2) before formalisation.
-/

open Matrix MeasureTheory Rqc Finset
open scoped ComplexOrder

noncomputable section

namespace NoisyA.Step2

open NoisyStatement (Lst)
open NoisyA.Rates (eta1 vB sK gEff)

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-! ## Conjugation `σ = U†ρU` -/

/-- `σ = U† ρ U` -/
def sg (U : UG d) (ρ : Mat d) : Mat d := star (U : Mat d) * ρ * (U : Mat d)

theorem sg_mul (U : UG d) (ρ ρ' : Mat d) : sg U ρ * sg U ρ' = sg U (ρ * ρ') := by
  unfold sg
  have h : (U : Mat d) * star (U : Mat d) = 1 := Unitary.coe_mul_star_self U
  calc star (U : Mat d) * ρ * (U : Mat d) * (star (U : Mat d) * ρ' * (U : Mat d))
      = star (U : Mat d) * ρ * ((U : Mat d) * star (U : Mat d)) * ρ' * (U : Mat d) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem sg_one (U : UG d) : sg U 1 = 1 := by
  unfold sg; rw [Matrix.mul_one]; exact Unitary.coe_star_mul_self U

theorem sg_pow (U : UG d) (ρ : Mat d) (k : ℕ) : sg U ρ ^ k = sg U (ρ ^ k) := by
  induction k with
  | zero => simp [sg_one]
  | succ k ih => rw [pow_succ, ih, sg_mul, ← pow_succ]

theorem continuous_sg (ρ : Mat d) : Continuous fun U : UG d => sg U ρ := continuous_V ρ

/-! ## The three trace words -/

/-- **first monitoring word**: `E tr(σⁿ C) = tr ρⁿ tr C / d` -/
theorem integral_trace_sg_pow_mul (ρ C : Mat d) (n : ℕ) (hd : 0 < d) :
    ∫ U, (sg U ρ ^ n * C).trace ∂haarU = (ρ ^ n).trace * C.trace / d := by
  simp_rw [sg_pow, Matrix.trace_mul_comm _ C]
  unfold sg
  rw [integral_trace_conj C (ρ ^ n) hd]; ring

/-- **second monitoring word family**: `E tr(σᵖ C σ^q C)` -/
theorem integral_trace_word (ρ C : Mat d) (p q : ℕ) (hd : 2 ≤ d) :
    ∫ U, (sg U ρ ^ p * C * sg U ρ ^ q * C).trace ∂haarU
      = (C.trace * C.trace * (ρ ^ (p + q)).trace + (C * C).trace * ((ρ ^ p).trace * (ρ ^ q).trace))
          / ((d : ℂ) ^ 2 - 1)
        - ((C * C).trace * (ρ ^ (p + q)).trace + C.trace * C.trace * ((ρ ^ p).trace * (ρ ^ q).trace))
          / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) := by
  have e : ∀ U : UG d, (sg U ρ ^ p * C * sg U ρ ^ q * C).trace
      = (C * (star (U : Mat d) * ρ ^ p * (U : Mat d)) * C
          * (star (U : Mat d) * ρ ^ q * (U : Mat d))).trace := by
    intro U
    rw [sg_pow, sg_pow, Matrix.trace_mul_comm]
    simp only [sg, Matrix.mul_assoc]
  simp_rw [e]
  rw [integral_trace_XPYQ C C (ρ ^ p) (ρ ^ q) hd, ← pow_add]

theorem trace_noise_word (U : UG d) (ρ : Mat d) (K : ι → Mat d) (k : ℕ) :
    (sg U ρ ^ k * ∑ i, (K i)ᴴ * sg U ρ * K i).trace
      = ∑ i, (K i * (star (U : Mat d) * ρ ^ k * (U : Mat d)) * (K i)ᴴ
          * (star (U : Mat d) * ρ * (U : Mat d))).trace := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sg_pow, show sg U (ρ ^ k) * ((K i)ᴴ * sg U ρ * K i) = (sg U (ρ ^ k) * (K i)ᴴ * sg U ρ) * K i by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [sg, Matrix.mul_assoc]

theorem integrable_trace_XPYQ (X Y P Q : Mat d) :
    Integrable (fun U : UG d => (X * (star (U : Mat d) * P * (U : Mat d)) * Y
      * (star (U : Mat d) * Q * (U : Mat d))).trace) haarU :=
  integrable_haarU_of_continuous _
    ((((continuous_const.matrix_mul (continuous_V P)).matrix_mul continuous_const).matrix_mul
      (continuous_V Q)).matrix_trace)

/-- **noise word**: `E tr(σᵏ 𝒩(σ))`, `𝒩(σ) = ∑ Kᵢ† σ Kᵢ` -/
theorem integral_trace_noise (ρ : Mat d) (K : ι → Mat d) (k : ℕ) (hd : 2 ≤ d) :
    ∫ U, (sg U ρ ^ k * ∑ i, (K i)ᴴ * sg U ρ * K i).trace ∂haarU
      = ((∑ i, (K i).trace * (K i)ᴴ.trace) * (ρ ^ (k + 1)).trace
          + (∑ i, (K i * (K i)ᴴ).trace) * ((ρ ^ k).trace * ρ.trace)) / ((d : ℂ) ^ 2 - 1)
        - ((∑ i, (K i * (K i)ᴴ).trace) * (ρ ^ (k + 1)).trace
          + (∑ i, (K i).trace * (K i)ᴴ.trace) * ((ρ ^ k).trace * ρ.trace))
          / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) := by
  simp_rw [trace_noise_word]
  rw [integral_finsetSum _ (fun i _ => integrable_trace_XPYQ _ _ _ _)]
  simp_rw [integral_trace_XPYQ _ _ _ _ hd, ← pow_succ]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  simp only [Finset.sum_add_distrib, Finset.sum_mul]

/-! ## Normalised moments -/

/-- `m̃_k(ρ) = (1/d) tr (dρ)ᵏ = d^{k−1} tr ρᵏ` (real part of the trace; `m̃_0 = 1` for `d > 0`) -/
def mtr (ρ : Mat d) (k : ℕ) : ℝ := (d : ℝ) ^ k * (ρ ^ k).trace.re / d

theorem coe_re_trace {A : Mat d} (hA : A.IsHermitian) : ((A.trace.re : ℝ) : ℂ) = A.trace := by
  have h : star A.trace = A.trace := by rw [← trace_conjTranspose, hA.eq]
  exact Complex.conj_eq_iff_re.mp h

variable {ρ : Mat d}

/-- `d^{j−1} tr ρʲ = m̃_j` for `j ≥ 1` -/
theorem scale (hρ : ρ.IsHermitian) (hd : 0 < d) {j : ℕ} (hj : 1 ≤ j) :
    (d : ℂ) ^ (j - 1) * (ρ ^ j).trace = (mtr ρ j : ℂ) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold mtr
  push_cast
  rw [coe_re_trace (hρ.pow _), pow_succ (d : ℂ) i]
  field_simp

/-- `d^{n−1} tr ρ^{a+1} tr ρ^{n−1−a} = d m̃_{a+1} m̃_{n−1−a}` for `a < n − 1` -/
theorem scale_mul (hρ : ρ.IsHermitian) (hd : 0 < d) {n a : ℕ} (ha : a < n - 1) :
    (d : ℂ) ^ (n - 1) * ((ρ ^ (a + 1)).trace * (ρ ^ (n - 1 - a)).trace)
      = d * ((mtr ρ (a + 1) * mtr ρ (n - 1 - a) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, ← scale hρ hd (by omega : 1 ≤ a + 1), ← scale hρ hd (by omega : 1 ≤ n - 1 - a)]
  have e : (d : ℂ) ^ (n - 1) = d * ((d : ℂ) ^ (a + 1 - 1) * (d : ℂ) ^ (n - 1 - a - 1)) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  rw [e]; ring

/-- `d^{n−1} tr ρ^{n−1} = d m̃_{n−1}` for `n ≥ 2` -/
theorem scale_pred (hρ : ρ.IsHermitian) (hd : 0 < d) {n : ℕ} (hn : 2 ≤ n) :
    (d : ℂ) ^ (n - 1) * (ρ ^ (n - 1)).trace = d * (mtr ρ (n - 1) : ℂ) := by
  rw [← scale hρ hd (by omega : 1 ≤ n - 1)]
  have e : (d : ℂ) ^ (n - 1) = d * (d : ℂ) ^ (n - 1 - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e]; ring

/-! ## The coefficients and their exact expectations -/

/-- first monitoring coefficient `c₁ = n tr(σⁿ C)` -/
def c1 (n : ℕ) (σ C : Mat d) : ℂ := n * (σ ^ n * C).trace

/-- second monitoring coefficient `c₂ = (n/2) ∑_{a=0}^{n−2} tr(σ^{a+1} C σ^{n−1−a} C)` -/
def c2 (n : ℕ) (σ C : Mat d) : ℂ :=
  (n : ℂ) / 2 * ∑ a ∈ range (n - 1), (σ ^ (a + 1) * C * σ ^ (n - 1 - a) * C).trace

/-- first-order noise term `n tr(σ^{n−1} 𝒩(σ))`, `𝒩(σ) = ∑ Kᵢ† σ Kᵢ` -/
def cN (n : ℕ) (σ : Mat d) (K : ι → Mat d) : ℂ := n * (σ ^ (n - 1) * ∑ i, (K i)ᴴ * σ * K i).trace

theorem continuous_c1 (ρ C : Mat d) (n : ℕ) : Continuous fun U : UG d => c1 n (sg U ρ) C :=
  continuous_const.mul ((((continuous_sg ρ).pow n).matrix_mul continuous_const).matrix_trace)

theorem continuous_word (ρ C : Mat d) (p q : ℕ) :
    Continuous fun U : UG d => (sg U ρ ^ p * C * sg U ρ ^ q * C).trace :=
  (((((continuous_sg ρ).pow p).matrix_mul continuous_const).matrix_mul
    ((continuous_sg ρ).pow q)).matrix_mul continuous_const).matrix_trace

theorem continuous_c2 (ρ C : Mat d) (n : ℕ) : Continuous fun U : UG d => c2 n (sg U ρ) C :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_word ρ C _ _)

theorem continuous_cN (ρ : Mat d) (K : ι → Mat d) (n : ℕ) :
    Continuous fun U : UG d => cN n (sg U ρ) K :=
  continuous_const.mul ((((continuous_sg ρ).pow _).matrix_mul (continuous_finsetSum _ fun _ _ =>
    (continuous_const.matrix_mul (continuous_sg ρ)).matrix_mul continuous_const)).matrix_trace)

/-- **(i′)** `E d^{n−1} c₁ = n m̃_n tr C / d` -/
theorem integral_c1 (C : Mat d) (hρ : ρ.IsHermitian) (hC : C.IsHermitian) (hd : 0 < d) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ U, (d : ℂ) ^ (n - 1) * c1 n (sg U ρ) C ∂haarU = ((n * mtr ρ n * C.trace.re / d : ℝ) : ℂ) := by
  set c := C.trace.re
  have hc : C.trace = (c : ℂ) := (coe_re_trace hC).symm
  unfold c1
  rw [integral_const_mul, integral_const_mul, integral_trace_sg_pow_mul ρ C n hd, hc]
  calc (d : ℂ) ^ (n - 1) * (n * ((ρ ^ n).trace * c / d))
      = n * ((d : ℂ) ^ (n - 1) * (ρ ^ n).trace) * c / d := by ring
    _ = _ := by rw [scale hρ hd hn]; push_cast; ring

/-- **(iv′)** `E d^{n−1} c₂ = v_C 𝖠_n − v_C n(n−1)/(2d²) m̃_n + (tr C)²/(d²−1) (n(n−1)/2 m̃_n − 𝖠_n)`,
`v_C = d tr C²/(d²−1)` -/
theorem integral_c2 (C : Mat d) (hρ : ρ.IsHermitian) (hC : C.IsHermitian) (hd : 2 ≤ d) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ U, (d : ℂ) ^ (n - 1) * c2 n (sg U ρ) C ∂haarU
      = ((d * (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * hA (mtr ρ) n
          - d * (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * ((n : ℝ) * ((n : ℝ) - 1) / 2) * mtr ρ n
            / (d : ℝ) ^ 2
          + C.trace.re ^ 2 / ((d : ℝ) ^ 2 - 1)
            * ((n : ℝ) * ((n : ℝ) - 1) / 2 * mtr ρ n - hA (mtr ρ) n) : ℝ) : ℂ) := by
  have hd0 : 0 < d := by omega
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hd2 : (d : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  set c := C.trace.re
  set c' := (C * C).trace.re
  have hc : C.trace = (c : ℂ) := (coe_re_trace hC).symm
  have hCC : (C * C).IsHermitian := by rw [← sq]; exact hC.pow 2
  have hc' : (C * C).trace = (c' : ℂ) := (coe_re_trace hCC).symm
  unfold c2
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun a _ => integrable_haarU_of_continuous _ (continuous_word ρ C _ _))]
  set P : ℕ → ℝ := fun a => mtr ρ (a + 1) * mtr ρ (n - 1 - a)
  have hterm : ∀ a ∈ range (n - 1), (d : ℂ) ^ (n - 1) *
      ∫ U, (sg U ρ ^ (a + 1) * C * sg U ρ ^ (n - 1 - a) * C).trace ∂haarU
      = (((c ^ 2 * mtr ρ n + c' * d * P a) / ((d : ℝ) ^ 2 - 1)
          - (c' * mtr ρ n + c ^ 2 * d * P a) / (d * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
    intro a ha
    have ha := mem_range.mp ha
    rw [integral_trace_word ρ C _ _ hd, show a + 1 + (n - 1 - a) = n by omega, hc, hc']
    calc (d : ℂ) ^ (n - 1) * (((c : ℂ) * c * (ρ ^ n).trace
            + c' * ((ρ ^ (a + 1)).trace * (ρ ^ (n - 1 - a)).trace)) / ((d : ℂ) ^ 2 - 1)
          - (c' * (ρ ^ n).trace + c * c * ((ρ ^ (a + 1)).trace * (ρ ^ (n - 1 - a)).trace))
            / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)))
        = ((c : ℂ) * c * ((d : ℂ) ^ (n - 1) * (ρ ^ n).trace)
            + c' * ((d : ℂ) ^ (n - 1) * ((ρ ^ (a + 1)).trace * (ρ ^ (n - 1 - a)).trace)))
            / ((d : ℂ) ^ 2 - 1)
          - (c' * ((d : ℂ) ^ (n - 1) * (ρ ^ n).trace)
            + c * c * ((d : ℂ) ^ (n - 1) * ((ρ ^ (a + 1)).trace * (ρ ^ (n - 1 - a)).trace)))
            / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) := by ring
      _ = _ := by rw [scale hρ hd0 hn, scale_mul hρ hd0 ha]; simp only [P]; push_cast; ring
  rw [← mul_assoc, mul_comm ((d : ℂ) ^ (n - 1)), mul_assoc, Finset.mul_sum, Finset.sum_congr rfl hterm,
    ← Complex.ofReal_sum, show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_mul]
  congr 1
  have hsum : ∑ a ∈ range (n - 1), ((c ^ 2 * mtr ρ n + c' * d * P a) / ((d : ℝ) ^ 2 - 1)
      - (c' * mtr ρ n + c ^ 2 * d * P a) / (d * ((d : ℝ) ^ 2 - 1)))
      = ((n : ℝ) - 1) * ((c ^ 2 * mtr ρ n) / ((d : ℝ) ^ 2 - 1) - c' * mtr ρ n / (d * ((d : ℝ) ^ 2 - 1)))
        + (c' * d / ((d : ℝ) ^ 2 - 1) - c ^ 2 / ((d : ℝ) ^ 2 - 1)) * ∑ a ∈ range (n - 1), P a := by
    rw [Finset.mul_sum]
    have e : ∀ a ∈ range (n - 1), (c ^ 2 * mtr ρ n + c' * d * P a) / ((d : ℝ) ^ 2 - 1)
        - (c' * mtr ρ n + c ^ 2 * d * P a) / (d * ((d : ℝ) ^ 2 - 1))
        = ((c ^ 2 * mtr ρ n) / ((d : ℝ) ^ 2 - 1) - c' * mtr ρ n / (d * ((d : ℝ) ^ 2 - 1)))
          + (c' * d / ((d : ℝ) ^ 2 - 1) - c ^ 2 / ((d : ℝ) ^ 2 - 1)) * P a := by
      intro a _; field_simp; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul,
      Nat.cast_sub hn, Nat.cast_one]
  rw [hsum]
  unfold hA
  field_simp
  ring

/-- **(iii)** `E d^{n−1} c_N = n [d² s_K/(d²−1) (m̃_n − m̃_{n−1}) + d² η₁/(d²−1) (m̃_{n−1} − m̃_n/d²)]` -/
theorem integral_cN (K : ι → Mat d) (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) (hd : 2 ≤ d) {n : ℕ}
    (hn : 2 ≤ n) :
    ∫ U, (d : ℂ) ^ (n - 1) * cN n (sg U ρ) K ∂haarU
      = (((n : ℝ) * ((d : ℝ) ^ 2 * sK K / ((d : ℝ) ^ 2 - 1) * (mtr ρ n - mtr ρ (n - 1))
          + (d : ℝ) ^ 2 * eta1 K / ((d : ℝ) ^ 2 - 1) * (mtr ρ (n - 1) - mtr ρ n / (d : ℝ) ^ 2)) : ℝ) : ℂ) := by
  have hd0 : 0 < d := by omega
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hd2 : (d : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hκ : ∑ i, (K i).trace * (K i)ᴴ.trace = (((d : ℝ) ^ 2 * sK K : ℝ) : ℂ) := by
    unfold sK
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdR
    rw [trace_conjTranspose, show star (K i).trace = (starRingEnd ℂ) (K i).trace from rfl,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, Complex.norm_natCast]
    push_cast
    field_simp
  have hν : ∑ i, (K i * (K i)ᴴ).trace = (((d : ℝ) * eta1 K : ℝ) : ℂ) := by
    have e1 : ∑ i, (K i * (K i)ᴴ).trace = (Lst K).trace := by
      unfold Lst; rw [Matrix.trace_sum]
      exact Finset.sum_congr rfl fun i _ => Matrix.trace_mul_comm _ _
    rw [e1, ← coe_re_trace (NoisyA.Rates.Lst_psd K).1, NoisyA.Rates.eta1_mul K hd0]
    push_cast; ring
  unfold cN
  rw [integral_const_mul, integral_const_mul, integral_trace_noise ρ K (n - 1) hd,
    Nat.sub_add_cancel (by omega : 1 ≤ n), hκ, hν, htr, mul_one]
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdR
  have hd2C : (d : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hd2
  have hdp : (d : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hdC
  have e1 : (ρ ^ n).trace = (mtr ρ n : ℂ) / (d : ℂ) ^ (n - 1) := by
    rw [← scale hρ hd0 (by omega : 1 ≤ n)]; field_simp
  have e2 : (ρ ^ (n - 1)).trace = d * (mtr ρ (n - 1) : ℂ) / (d : ℂ) ^ (n - 1) := by
    rw [← scale_pred hρ hd0 hn]; field_simp
  rw [e1, e2]
  push_cast
  field_simp
  ring

/-! ## The combined exact identity in `C_B` form -/

/-- the remainder of the exact identity:
`rem = −v_B n(n−1)/(2d²) m̃_n + d²η₁²/(d²−1) (n(n−1)/2 m̃_n − 𝖠_n(m̃))` -/
def rem (d n : ℕ) (vb e1 : ℝ) (m : ℕ → ℝ) : ℝ :=
  -(vb * ((n : ℝ) * ((n : ℝ) - 1) / 2) * m n / (d : ℝ) ^ 2)
    + (d : ℝ) ^ 2 * e1 ^ 2 / ((d : ℝ) ^ 2 - 1) * ((n : ℝ) * ((n : ℝ) - 1) / 2 * m n - hA m n)

theorem isHermitian_CB {B : Mat d} (hBh : B.IsHermitian) : (B * B - 1).IsHermitian := by
  have h : (B * B).IsHermitian := by rw [← sq]; exact hBh.pow 2
  exact h.sub Matrix.isHermitian_one

/-- `tr C_B = −d η₁` under the normalisation `tr L = d` -/
theorem trace_CB {B : Mat d} {K : ι → Mat d} (hBh : B.IsHermitian) (hnorm : (Lst (kraus B K)).trace.re = d)
    (hd : 0 < d) : (B * B - 1).trace.re = -(d * eta1 K) := by
  rw [NoisyA.Rates.Lst_kraus hBh K, Matrix.trace_add, Complex.add_re] at hnorm
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Complex.sub_re, Complex.natCast_re]
  have := NoisyA.Rates.eta1_mul K hd
  linarith

/-- (i′) for `C = C_B`: `E d^{n−1} c₁ = −n η₁ m̃_n` -/
theorem integral_c1_CB {B : Mat d} {K : ι → Mat d} (hBh : B.IsHermitian)
    (hnorm : (Lst (kraus B K)).trace.re = d) (hρ : ρ.IsHermitian) (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    ∫ U, (d : ℂ) ^ (n - 1) * c1 n (sg U ρ) (B * B - 1) ∂haarU = ((-(n * eta1 K * mtr ρ n) : ℝ) : ℂ) := by
  rw [integral_c1 _ hρ (isHermitian_CB hBh) hd hn, trace_CB hBh hnorm hd]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  congr 1; field_simp

/-- **Exact identity (C_B form)**: for `B` Hermitian, `tr L = d`, `ρ` Hermitian with `tr ρ = 1`, `n ≥ 2`,
`E d^{n−1}(c₁ + c₂ + c_N) = v_B 𝖠_n(m̃) + γ_eff 𝖡_n(m̃) + rem`. -/
theorem integral_step2 {B : Mat d} {K : ι → Mat d} (hBh : B.IsHermitian)
    (hnorm : (Lst (kraus B K)).trace.re = d) (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) (hd : 2 ≤ d)
    {n : ℕ} (hn : 2 ≤ n) :
    ∫ U, (d : ℂ) ^ (n - 1) * (c1 n (sg U ρ) (B * B - 1) + c2 n (sg U ρ) (B * B - 1) + cN n (sg U ρ) K)
        ∂haarU
      = ((vB B * hA (mtr ρ) n + gEff K * hB (mtr ρ) n + rem d n (vB B) (eta1 K) (mtr ρ) : ℝ) : ℂ) := by
  have hd0 : 0 < d := by omega
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hd2 : (d : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have i1 := integrable_haarU_of_continuous _ (continuous_c1 ρ (B * B - 1) n)
  have i2 := integrable_haarU_of_continuous _ (continuous_c2 ρ (B * B - 1) n)
  have i3 := integrable_haarU_of_continuous _ (continuous_cN ρ K n)
  have j12 : Integrable (fun U => (d : ℂ) ^ (n - 1) * c1 n (sg U ρ) (B * B - 1)
      + (d : ℂ) ^ (n - 1) * c2 n (sg U ρ) (B * B - 1)) haarU := (i1.const_mul _).add (i2.const_mul _)
  simp_rw [mul_add]
  rw [integral_add j12 (i3.const_mul _), integral_add (i1.const_mul _) (i2.const_mul _), integral_c1_CB hBh hnorm hρ hd0 (by omega),
    integral_c2 _ hρ (isHermitian_CB hBh) hd (by omega), integral_cN K hρ htr hd hn,
    trace_CB hBh hnorm hd0]
  simp only [← Complex.ofReal_add]
  congr 1
  unfold vB gEff hB rem
  field_simp
  ring

theorem integrable_step2 (B ρ : Mat d) (K : ι → Mat d) (n : ℕ) :
    Integrable (fun U : UG d => (d : ℂ) ^ (n - 1)
      * (c1 n (sg U ρ) (B * B - 1) + c2 n (sg U ρ) (B * B - 1) + cN n (sg U ρ) K)) haarU :=
  integrable_haarU_of_continuous _ (continuous_const.mul
    (((continuous_c1 ρ _ n).add (continuous_c2 ρ _ n)).add (continuous_cN ρ K n)))

/-- real-part form of `integral_step2` -/
theorem integral_re_step2 {B : Mat d} {K : ι → Mat d} (hBh : B.IsHermitian)
    (hnorm : (Lst (kraus B K)).trace.re = d) (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) (hd : 2 ≤ d)
    {n : ℕ} (hn : 2 ≤ n) :
    ∫ U, ((d : ℂ) ^ (n - 1)
        * (c1 n (sg U ρ) (B * B - 1) + c2 n (sg U ρ) (B * B - 1) + cN n (sg U ρ) K)).re ∂haarU
      = vB B * hA (mtr ρ) n + gEff K * hB (mtr ρ) n + rem d n (vB B) (eta1 K) (mtr ρ) := by
  have h := integral_re (𝕜 := ℂ) (integrable_step2 B ρ K n)
  simp only [RCLike.re_to_complex] at h
  rw [h, integral_step2 hBh hnorm hρ htr hd hn, Complex.ofReal_re]

/-! ## Bounding the remainder -/

theorem hA_le_of {m : ℕ → ℝ} {n : ℕ} (hm : ∀ j, 1 ≤ j → j < n → m j * m (n - j) ≤ m n) :
    hA m n ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * m n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hA]
  unfold hA
  have hs : ∑ i ∈ range (n - 1), m (i + 1) * m (n - 1 - i) ≤ ∑ _i ∈ range (n - 1), m n := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := mem_range.mp hi
    rw [show n - 1 - i = n - (i + 1) by omega]
    exact hm (i + 1) (by omega) (by omega)
  rw [Finset.sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one] at hs
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) / 2 * ∑ i ∈ range (n - 1), m (i + 1) * m (n - 1 - i)
      ≤ (n : ℝ) / 2 * (((n : ℝ) - 1) * m n) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- `|rem| ≤ n(n−1)/2 (v_B/d² + (4/3) η₁²) m̃_n` given `0 ≤ m`, `m_j m_{n−j} ≤ m_n` -/
theorem abs_rem_le (hd : 2 ≤ d) {vb e1 : ℝ} {m : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hvb : 0 ≤ vb)
    (hm0 : ∀ j, 0 ≤ m j) (hm : ∀ j, 1 ≤ j → j < n → m j * m (n - j) ≤ m n) :
    |rem d n vb e1 m| ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * (vb / (d : ℝ) ^ 2 + 4 / 3 * e1 ^ 2) * m n := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hN : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : 0 ≤ (n : ℝ) - 1 := by linarith
    positivity
  have hA0 : 0 ≤ hA m n := hA_nonneg fun j _ _ => hm0 j
  have hAle := hA_le_of hm
  set N := (n : ℝ) * ((n : ℝ) - 1) / 2
  set X := N * m n - hA m n
  have hX0 : 0 ≤ X := by simp only [X]; linarith
  have hXle : X ≤ N * m n := by simp only [X]; linarith
  set b := (d : ℝ) ^ 2 * e1 ^ 2 / ((d : ℝ) ^ 2 - 1)
  have hb0 : 0 ≤ b := by positivity
  have hble : b ≤ 4 / 3 * e1 ^ 2 := by
    simp only [b]
    rw [div_le_iff₀ hd2]
    have hd4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg e1) (sub_nonneg.2 hd4)]
  set a := vb * N * m n / (d : ℝ) ^ 2
  have ha0 : 0 ≤ a := by have := hm0 n; positivity
  have hrem : rem d n vb e1 m = -a + b * X := by simp only [rem, a, b, X, N]
  have hR : N * (vb / (d : ℝ) ^ 2 + 4 / 3 * e1 ^ 2) * m n = a + 4 / 3 * e1 ^ 2 * (N * m n) := by
    simp only [a]; ring
  have h1 : b * X ≤ 4 / 3 * e1 ^ 2 * (N * m n) := mul_le_mul hble hXle hX0 (by positivity)
  have h2 : 0 ≤ b * X := mul_nonneg hb0 hX0
  rw [hrem, hR, abs_le]
  constructor <;> nlinarith [sq_nonneg e1]

/-! ## Log-convexity input for matrices -/

/-- `m̃_k(ρ) = (1/d) ∑ᵢ (d λᵢ)ᵏ` (the moments of the eigenvalues of `dρ`) -/
theorem mtr_eq_mt (hρ : ρ.IsHermitian) (k : ℕ) :
    mtr ρ k = Rqc.LogConvex.mt (fun i => (d : ℝ) * hρ.eigenvalues i) k := by
  unfold mtr Rqc.LogConvex.mt
  rw [trace_pow_eq_sum hρ k, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (mul_pow _ _ _).symm

/-- for `ρ ⪰ 0` with `tr ρ = 1`: `m̃ ≥ 0` and `m̃_j m̃_{n−j} ≤ m̃_{n−1} ≤ m̃_n` -/
theorem mtr_props (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hd : 0 < d) :
    (∀ j, 0 ≤ mtr ρ j) ∧ ∀ n j, 1 ≤ j → j < n → mtr ρ j * mtr ρ (n - j) ≤ mtr ρ n := by
  set x : Fin d → ℝ := fun i => (d : ℝ) * hρ.1.eigenvalues i
  have hx : ∀ i, 0 ≤ x i := fun i => mul_nonneg (Nat.cast_nonneg d) (hρ.eigenvalues_nonneg i)
  have hs : ∑ i, x i = d := by
    have h1 := trace_pow_eq_sum hρ.1 1
    simp only [pow_one, htr, Complex.one_re] at h1
    simp only [x, ← Finset.mul_sum, ← h1, mul_one]
  have he : ∀ k, mtr ρ k = Rqc.LogConvex.mt x k := mtr_eq_mt hρ.1
  refine ⟨fun j => (he j).symm ▸ Rqc.LogConvex.mt_nonneg hx j, fun n j hj hjn => ?_⟩
  rw [he, he, he]
  calc Rqc.LogConvex.mt x j * Rqc.LogConvex.mt x (n - j) ≤ Rqc.LogConvex.mt x (j + (n - j) - 1) :=
        Rqc.LogConvex.mt_mul_le hd hx hs hj (by omega)
    _ ≤ Rqc.LogConvex.mt x n := Rqc.LogConvex.mt_monotone hd hx hs (by omega)

theorem vB_nonneg {B : Mat d} (hBh : B.IsHermitian) (hd : 2 ≤ d) : 0 ≤ vB B := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hP : ((B * B - 1)ᴴ * (B * B - 1)).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  rw [(isHermitian_CB hBh).eq] at hP
  unfold vB
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) (Rqc.re_trace_nonneg hP)) hd2.le

/-- **Step 2, bounded form**: for `ρ ⪰ 0`, `tr ρ = 1`, `B` Hermitian, `tr L = d`, `n ≥ 2`,
`|E Re d^{n−1}(c₁ + c₂ + c_N) − v_B 𝖠_n(m̃) − γ_eff 𝖡_n(m̃)| ≤ n(n−1)/2 (v_B/d² + (4/3) η₁²) m̃_n`. -/
theorem abs_integral_re_step2_sub_le {B : Mat d} {K : ι → Mat d} (hBh : B.IsHermitian)
    (hnorm : (Lst (kraus B K)).trace.re = d) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hd : 2 ≤ d)
    {n : ℕ} (hn : 2 ≤ n) :
    |∫ U, ((d : ℂ) ^ (n - 1)
        * (c1 n (sg U ρ) (B * B - 1) + c2 n (sg U ρ) (B * B - 1) + cN n (sg U ρ) K)).re ∂haarU
      - vB B * hA (mtr ρ) n - gEff K * hB (mtr ρ) n|
      ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * (vB B / (d : ℝ) ^ 2 + 4 / 3 * eta1 K ^ 2) * mtr ρ n := by
  rw [integral_re_step2 hBh hnorm hρ.1 htr hd hn,
    show ∀ x y z : ℝ, x + y + z - x - y = z from fun x y z => by ring]
  obtain ⟨h0, hm⟩ := mtr_props hρ htr (by omega)
  exact abs_rem_le hd (by omega) (vB_nonneg hBh hd) h0 (hm n)

/-- NF form of `abs_integral_re_step2_sub_le` -/
theorem abs_integral_re_step2_sub_le_NF {B : Mat d} {K : ι → Mat d} {ε η : ℝ} (h : NF B K ε η)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hd : 2 ≤ d) {n : ℕ} (hn : 2 ≤ n) :
    |∫ U, ((d : ℂ) ^ (n - 1)
        * (c1 n (sg U ρ) (B * B - 1) + c2 n (sg U ρ) (B * B - 1) + cN n (sg U ρ) K)).re ∂haarU
      - vB B * hA (mtr ρ) n - gEff K * hB (mtr ρ) n|
      ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * (vB B / (d : ℝ) ^ 2 + 4 / 3 * eta1 K ^ 2) * mtr ρ n :=
  abs_integral_re_step2_sub_le h.herm h.norm hρ htr hd hn

/-! ## Real form matching `Pathwise.monC1/monC2/noiseL` -/

/-- the integrand of `Pathwise` (`monC1 n σ C_B + monC2 n σ C_B + noiseL n K σ`, unfolded) is the real part of
`c₁ + c₂ + c_N` -/
theorem re_coeffs (n : ℕ) (σ B : Mat d) (K : ι → Mat d) :
    (d : ℝ) ^ (n - 1) * ((n : ℝ) * (σ ^ n * (B * B - 1)).trace.re
        + (n : ℝ) / 2 * ∑ a ∈ range (n - 1), (σ ^ (a + 1) * (B * B - 1) * σ ^ (n - 1 - a) * (B * B - 1)).trace.re
        + (n : ℝ) * (σ ^ (n - 1) * ∑ i, (K i)ᴴ * σ * K i).trace.re)
      = ((d : ℂ) ^ (n - 1) * (c1 n σ (B * B - 1) + c2 n σ (B * B - 1) + cN n σ K)).re := by
  have e1 : (d : ℂ) ^ (n - 1) = (((d : ℝ) ^ (n - 1) : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (n : ℂ) = ((n : ℝ) : ℂ) := rfl
  have e3 : (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  unfold c1 c2 cN
  rw [e1, e3, e2, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]

/-- **Exact identity in the real form of `Pathwise`**: with `σ = U†ρU`,
`E d^{n−1}(monC1 n σ C_B + monC2 n σ C_B + noiseL n K σ) = v_B 𝖠_n(m̃) + γ_eff 𝖡_n(m̃) + rem`. -/
theorem integral_step2_pathwise {B : Mat d} {K : ι → Mat d} (hBh : B.IsHermitian)
    (hnorm : (Lst (kraus B K)).trace.re = d) (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) (hd : 2 ≤ d)
    {n : ℕ} (hn : 2 ≤ n) :
    ∫ U, (d : ℝ) ^ (n - 1) * ((n : ℝ) * (sg U ρ ^ n * (B * B - 1)).trace.re
        + (n : ℝ) / 2 * ∑ a ∈ range (n - 1),
            (sg U ρ ^ (a + 1) * (B * B - 1) * sg U ρ ^ (n - 1 - a) * (B * B - 1)).trace.re
        + (n : ℝ) * (sg U ρ ^ (n - 1) * ∑ i, (K i)ᴴ * sg U ρ * K i).trace.re) ∂haarU
      = vB B * hA (mtr ρ) n + gEff K * hB (mtr ρ) n + rem d n (vB B) (eta1 K) (mtr ρ) := by
  simp_rw [re_coeffs]
  exact integral_re_step2 hBh hnorm hρ htr hd hn

/-- bounded form of `integral_step2_pathwise` (`ρ ⪰ 0`, `tr ρ = 1`) -/
theorem abs_integral_step2_pathwise_sub_le {B : Mat d} {K : ι → Mat d} (hBh : B.IsHermitian)
    (hnorm : (Lst (kraus B K)).trace.re = d) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hd : 2 ≤ d)
    {n : ℕ} (hn : 2 ≤ n) :
    |∫ U, (d : ℝ) ^ (n - 1) * ((n : ℝ) * (sg U ρ ^ n * (B * B - 1)).trace.re
        + (n : ℝ) / 2 * ∑ a ∈ range (n - 1),
            (sg U ρ ^ (a + 1) * (B * B - 1) * sg U ρ ^ (n - 1 - a) * (B * B - 1)).trace.re
        + (n : ℝ) * (sg U ρ ^ (n - 1) * ∑ i, (K i)ᴴ * sg U ρ * K i).trace.re) ∂haarU
      - vB B * hA (mtr ρ) n - gEff K * hB (mtr ρ) n|
      ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * (vB B / (d : ℝ) ^ 2 + 4 / 3 * eta1 K ^ 2) * mtr ρ n := by
  simp_rw [re_coeffs]
  exact abs_integral_re_step2_sub_le hBh hnorm hρ htr hd hn

/-! ## Bridge to `Statement.mt` -/

/-- `mt k X = m̃_k(X / tr X)` for `k ≥ 1` -/
theorem mt_eq_mtr (X : Mat d) {k : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    mt k X = mtr ((X.trace.re)⁻¹ • X) k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold mt mtr
  rw [smul_pow, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, Nat.add_sub_cancel, inv_pow,
    pow_succ (d : ℝ) j]
  field_simp

end NoisyA.Step2

#print axioms NoisyA.Step2.integral_trace_word
#print axioms NoisyA.Step2.integral_trace_noise
#print axioms NoisyA.Step2.integral_c1_CB
#print axioms NoisyA.Step2.integral_c2
#print axioms NoisyA.Step2.integral_cN
#print axioms NoisyA.Step2.integral_step2
#print axioms NoisyA.Step2.integral_re_step2
#print axioms NoisyA.Step2.abs_integral_re_step2_sub_le
#print axioms NoisyA.Step2.abs_integral_re_step2_sub_le_NF
#print axioms NoisyA.Step2.mt_eq_mtr
#print axioms NoisyA.Step2.integral_step2_pathwise
#print axioms NoisyA.Step2.abs_integral_step2_pathwise_sub_le

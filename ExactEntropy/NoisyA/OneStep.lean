import ExactEntropy.NoisyA.Pathwise
import ExactEntropy.NoisyA.Step2
import ExactEntropy.NoisyA.Normalise
import ExactEntropy.Noisy.ProofN
import ExactEntropy.Noisy.ProofP
import RqcLean.Matrix.Loewner
import RqcLean.Matrix.TracePower

/-!
# NoisyA/OneStep: Lemma 5 of `moment_theorem.tex` (one-step mean expansion), effect-chain form

Plan `thmA_formal_plan.md`, §0, §4 row `OneStep`. Convention of `NoisyA/Statement.lean`: one step of the chain is
`X ↦ effStep (kraus B K) u X = B σ B + 𝒩(σ)`, `σ = u† X u`, `𝒩(σ) = ∑ᵢ Kᵢ† σ Kᵢ`.

**Main result** (`oneStep`, existential constant depending only on `n`): for `n ≥ 2` there is `C_n` such that for every
`d ≥ 2`, every NF family `(B, K)` with parameters `ε, η` and `ε + η ≤ 1/6`, and every `X ⪰ 0` with `tr X > 0`,
`|E_u m̃_n(Φ*(u†Xu)) − m̃_n − v 𝖠_n(m̃) − γ 𝖡_n(m̃)| ≤ C_n Δ m̃_n`,
`Δ = ε³ + εη + η² + (v + γ)/d`, `v = vRate`, `γ = gRate`, `m̃_k = mt k X`.
`lemma5` is the same with the threshold `c_n` existential.

**Assembly** (for `ρ = X / tr X`, `oneStep_rho`; `mt` is scale invariant, `mt_smul`, `effStep_smul`):
* `tr Φ*(σ) = 1 + ξ`, `ξ = tr(C_* σ)`, `C_* = Lfw (kraus B K) − 1` (the tex's `Φ*(1) − 1` in the forward convention,
  here `Φ_eff(1)`); so `m̃_n(ρ') = T (1 + ξ)^{-n}`, `T = d^{n−1} tr Φ*(σ)ⁿ` (`mt_effStep_eq`);
* Step 3 (`NoisyA.step3_bound`) with `C = C_*`, `A = C_B / 2` (so `L_mon = d^{n−1} monC1`), `δ = 3ε + η`,
  `K = 1 + C_zeroth`, `B = C_first (ε² + η) m̃_n` (pathwise bounds of `Pathwise`); `|tr(C_* C_B)|` by AM–GM;
* Steps 1–2: `pathwise_step1` integrated, then `Step2.abs_integral_step2_pathwise_sub_le`;
* Step 4: `v_B → v` (`abs_vRate_sub_vB_le`), `γ_eff → γ` (`abs_gEff_sub_gRate_le'`), `v_* ≤ v + 50(ε³+εη+η²)`.
-/

open Matrix MeasureTheory Rqc Finset
open scoped ComplexOrder

noncomputable section

namespace NoisyA.OneStep

open NoisyStatement (effStep Lst Lfw)
open ExactEntropyStatement (U haar)
open NoisyA.Rates (eta1 vB vStar gEff)
open NoisyA.Step2 (sg mtr)

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-! ## Scaling -/

/-- `mt` is invariant under nonzero real rescaling -/
theorem mt_smul (k : ℕ) {c : ℝ} (hc : c ≠ 0) (Y : Mat d) : mt k (c • Y) = mt k Y := by
  unfold mt
  rw [smul_pow, Matrix.trace_smul, Matrix.trace_smul, Complex.smul_re, Complex.smul_re, smul_eq_mul,
    smul_eq_mul, mul_pow, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero k hc)]

theorem effStep_smul (K : ι → Mat d) (u : U d) (c : ℝ) (X : Mat d) :
    effStep K u (c • X) = c • effStep K u X := by
  unfold effStep
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-! ## One step for a density matrix -/

/-- `tr Φ*(u†ρu) = 1 + ξ` for `tr ρ = 1`, `ξ = tr(C_* u†ρu)`, `C_* = Lfw − 1` -/
theorem trace_effStep_re (B : Mat d) (K : ι → Mat d) {ρ : Mat d} (htr : ρ.trace = 1) (u : U d) :
    (effStep (kraus B K) u ρ).trace.re = 1 + xi ρ (Lfw (kraus B K) - 1) u := by
  rw [NoisyStatement.trace_effStep]
  have hσ : ((u : Mat d)ᴴ * ρ * (u : Mat d)).trace = 1 := by
    simpa [htr] using trace_pow_unitary_conj u ρ 1
  have hσ' : (star (u : Mat d) * ρ * (u : Mat d)).trace = 1 := hσ
  have e : Lfw (kraus B K) = (Lfw (kraus B K) - 1) + 1 := by abel
  rw [e, Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, Complex.add_re, hσ', Complex.one_re, xi,
    add_sub_cancel_right]
  ring

theorem mt_effStep_eq (B : Mat d) (K : ι → Mat d) {ρ : Mat d} (htr : ρ.trace = 1) (n : ℕ) (u : U d) :
    mt n (effStep (kraus B K) u ρ) = (d : ℝ) ^ (n - 1) * ((effStep (kraus B K) u ρ) ^ n).trace.re
      * ((1 + xi ρ (Lfw (kraus B K) - 1) u) ^ n)⁻¹ := by
  rw [mt, trace_effStep_re B K htr, div_eq_mul_inv]

/-! ## Small algebraic facts -/

/-- AM–GM for the Hilbert–Schmidt product of Hermitian matrices -/
theorem two_abs_re_trace_mul_le {P Q : Mat d} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    2 * |(P * Q).trace.re| ≤ (P * P).trace.re + (Q * Q).trace.re := by
  have h1 := trace_sq_nonneg (hP.add hQ)
  have h2 := trace_sq_nonneg (hP.sub hQ)
  have e : (Q * P).trace = (P * Q).trace := Matrix.trace_mul_comm Q P
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_add,
    Matrix.trace_sub, Complex.add_re, Complex.sub_re, e] at h1 h2
  rcases abs_cases (P * Q).trace.re with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem hA_congr {m m' : ℕ → ℝ} (h : ∀ k, 1 ≤ k → m k = m' k) (n : ℕ) : hA m n = hA m' n := by
  unfold hA
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [h (i + 1) (by omega), h (n - 1 - i) (by omega)]

theorem hB_congr {m m' : ℕ → ℝ} (h : ∀ k, 1 ≤ k → m k = m' k) {n : ℕ} (hn : 2 ≤ n) :
    hB m n = hB m' n := by
  unfold hB
  rw [h n (by omega), h (n - 1) (by omega)]

/-- `mtr ρ k = mt k ρ` for `tr ρ = 1`, `k ≥ 1` -/
theorem mtr_eq_mt {ρ : Mat d} (htr : ρ.trace = 1) (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) :
    mtr ρ k = mt k ρ := by
  rw [Step2.mt_eq_mtr ρ hk hd, htr, Complex.one_re, inv_one, one_smul]

/-- the final bookkeeping step -/
theorem comb_le {a b c x y z C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : a ≤ C) (hb : b ≤ C)
    (hc : c ≤ C) : a * x + b * y + c * z ≤ C * (x + y + z) := by
  nlinarith [mul_le_mul_of_nonneg_right ha hx, mul_le_mul_of_nonneg_right hb hy,
    mul_le_mul_of_nonneg_right hc hz]


/-! ## The scalar bookkeeping of Lemma 5 -/

/-- All error terms of Lemma 5 collected into `C_n Δ m̃_n`. Variables: `J = E[T(1+ξ)^{-n}]`, `ET = E T`,
`EP = E d^{n−1}(c₁ + c₂ + c_N)`, `a = 𝖠_n`, `b = 𝖡_n`, `u = |tr(C_* A)|`, `trS = tr C_*²`, `trB = tr C_B²`,
`vS = v_*`, `vb = v_B`, `gE = γ_eff`, `e1 = η₁`, `N2 = n(n−1)/2`, `E = ε³ + εη + η²`. -/
theorem scalar_core {n N2 Cz Cf C1 CRn D ε η E V G vS vb gE e1 m J ET EP a b u trS trB : ℝ}
    (hn : 1 ≤ n) (hN2 : 0 ≤ N2) (hCz : 0 ≤ Cz) (hCf : 0 ≤ Cf) (hC1 : 0 ≤ C1) (hCR : 0 ≤ CRn)
    (hD : 2 ≤ D) (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η) (hE0 : 0 ≤ E) (hEa : ε * η + η ^ 2 ≤ E)
    (hEb : (3 * ε + η) * (ε ^ 2 + η) ≤ 4 * E) (hV0 : 0 ≤ V) (hG0 : 0 ≤ G) (hm0 : 0 ≤ m)
    (h3 : |J - ET| ≤ n * (2 * n * u * m / (D ^ 2 - 1) + (3 * ε + η) * (Cf * (ε ^ 2 + η) * m))
        + (1 + Cz) * CRn * m * (trS / (D ^ 2 - 1)))
    (hE1 : |ET - m - EP| ≤ C1 * E * m)
    (hE2 : |EP - vb * a - gE * b| ≤ N2 * (vb / D ^ 2 + 4 / 3 * e1 ^ 2) * m)
    (hu : 4 * u ≤ trS + trB) (hs : trS / (D ^ 2 - 1) = vS / D) (ht : trB / (D ^ 2 - 1) = vb / D)
    (hvS : |vS - V| ≤ 50 * E) (hvB : |V - vb| ≤ 4 / 3 * ((6 * ε + η) * e1))
    (hgE : |gE - G| ≤ 2 * (η ^ 2 + ε * η) + 2 * G / D ^ 2)
    (he1 : e1 ≤ η) (he10 : 0 ≤ e1) (ha0 : 0 ≤ a) (hale : a ≤ N2 * m) (hb : |b| ≤ n * m) :
    |J - m - V * a - G * b|
      ≤ (C1 + 4 * n * Cf + 26 * (1 + Cz) * CRn + 16 * n ^ 2 + 12 * N2 + 2 * n) * (E + (V + G) / D) * m := by
  have hD0 : 0 < D := by linarith
  have hD4 : 4 ≤ D ^ 2 := by nlinarith only [hD]
  have hD2 : 0 < D ^ 2 - 1 := by linarith
  have hDD : D ≤ D ^ 2 := by nlinarith only [hD]
  have hn0 : 0 ≤ n := by linarith
  -- rates
  have h6 : (6 * ε + η) * e1 ≤ 6 * E := by
    linarith [mul_le_mul_of_nonneg_left he1 (by linarith : 0 ≤ 6 * ε + η), sq_nonneg η]
  have hvS' : vS ≤ V + 50 * E := by linarith [(abs_le.1 hvS).2]
  have hvb' : vb ≤ V + 8 * E := by linarith [(abs_le.1 hvB).1]
  have hvbV : |vb - V| ≤ 8 * E := by rw [abs_sub_comm]; linarith
  have hGD : 2 * G / D ^ 2 ≤ 2 * (G / D) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hG0 hD0 hDD) (by norm_num)
  have hgE' : |gE - G| ≤ 2 * E + 2 * (G / D) := by linarith
  have hvSD : vS / D ≤ V / D + 25 * E := by
    rw [div_add' _ _ _ hD0.ne', div_le_div_iff_of_pos_right hD0]
    linarith [mul_le_mul_of_nonneg_left hD hE0]
  have hvbD : vb / D ≤ V / D + 4 * E := by
    rw [div_add' _ _ _ hD0.ne', div_le_div_iff_of_pos_right hD0]
    linarith [mul_le_mul_of_nonneg_left hD hE0]
  have hvbD2 : vb / D ^ 2 ≤ V / D + 2 * E := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < D ^ 2)]
    have e : (V / D + 2 * E) * D ^ 2 = V * D + 2 * E * D ^ 2 := by field_simp
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ D) hV0
    have h2 := mul_le_mul_of_nonneg_left hD4 hE0
    linarith
  -- (A) Step 3
  have hw : 4 * (u / (D ^ 2 - 1)) ≤ vS / D + vb / D := by
    calc 4 * (u / (D ^ 2 - 1)) = (4 * u) / (D ^ 2 - 1) := by ring
      _ ≤ (trS + trB) / (D ^ 2 - 1) := div_le_div_of_nonneg_right hu hD2.le
      _ = trS / (D ^ 2 - 1) + trB / (D ^ 2 - 1) := add_div _ _ _
      _ = vS / D + vb / D := by rw [hs, ht]
  have h2w : 2 * (u / (D ^ 2 - 1)) ≤ V / D + 15 * E := by linarith
  have q1 : 2 * n * u * m / (D ^ 2 - 1) ≤ n * m * (V / D) + 15 * n * m * E := by
    rw [show 2 * n * u * m / (D ^ 2 - 1) = (n * m) * (2 * (u / (D ^ 2 - 1))) by ring]
    calc _ ≤ (n * m) * (V / D + 15 * E) := mul_le_mul_of_nonneg_left h2w (by positivity)
      _ = _ := by ring
  have q2 : (3 * ε + η) * (Cf * (ε ^ 2 + η) * m) ≤ 4 * E * (Cf * m) := by
    rw [show (3 * ε + η) * (Cf * (ε ^ 2 + η) * m) = ((3 * ε + η) * (ε ^ 2 + η)) * (Cf * m) by ring]
    exact mul_le_mul_of_nonneg_right hEb (by positivity)
  have q3 : trS / (D ^ 2 - 1) ≤ V / D + 25 * E := by rw [hs]; exact hvSD
  have hA' : |J - ET| ≤ n * ((n * m * (V / D) + 15 * n * m * E) + 4 * E * (Cf * m))
      + (1 + Cz) * CRn * m * (V / D + 25 * E) :=
    h3.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add q1 q2) hn0)
      (mul_le_mul_of_nonneg_left q3 (by positivity)))
  -- (C) Step 2 remainder
  have hq : vb / D ^ 2 + 4 / 3 * e1 ^ 2 ≤ V / D + 4 * E := by
    have h1 : e1 ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ he10 he1 2
    have h2 := mul_nonneg hε0 hη0
    linarith
  have hC' : |EP - vb * a - gE * b| ≤ N2 * (V / D + 4 * E) * m :=
    hE2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hN2) hm0)
  -- (D), (E) Step 4
  have hD' : |(vb - V) * a| ≤ 8 * E * (N2 * m) := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact mul_le_mul hvbV hale ha0 (by positivity)
  have hE' : |(gE - G) * b| ≤ (2 * E + 2 * (G / D)) * (n * m) := by
    rw [abs_mul]
    exact mul_le_mul hgE' hb (abs_nonneg _) (by positivity)
  -- triangle inequality
  have key : J - m - V * a - G * b = (J - ET) + (ET - m - EP) + (EP - vb * a - gE * b) + (vb - V) * a
      + (gE - G) * b := by ring
  have htri : |J - m - V * a - G * b| ≤ |J - ET| + |ET - m - EP| + |EP - vb * a - gE * b|
      + |(vb - V) * a| + |(gE - G) * b| := by
    rw [key]
    have t1 := abs_add_le (J - ET + (ET - m - EP) + (EP - vb * a - gE * b) + (vb - V) * a) ((gE - G) * b)
    have t2 := abs_add_le (J - ET + (ET - m - EP) + (EP - vb * a - gE * b)) ((vb - V) * a)
    have t3 := abs_add_le (J - ET + (ET - m - EP)) (EP - vb * a - gE * b)
    have t4 := abs_add_le (J - ET) (ET - m - EP)
    linarith
  -- final combination
  have hx : 0 ≤ E * m := mul_nonneg hE0 hm0
  have hy : 0 ≤ V / D * m := by positivity
  have hz : 0 ≤ G / D * m := by positivity
  have hK : 0 ≤ (1 + Cz) * CRn := by positivity
  have hc := comb_le hx hy hz
    (a := 15 * n ^ 2 + 4 * n * Cf + 25 * ((1 + Cz) * CRn) + C1 + 12 * N2 + 2 * n)
    (b := n ^ 2 + (1 + Cz) * CRn + N2) (c := 2 * n)
    (C := C1 + 4 * n * Cf + 26 * (1 + Cz) * CRn + 16 * n ^ 2 + 12 * N2 + 2 * n)
    (by linarith [sq_nonneg n]) (by linarith [sq_nonneg n, mul_nonneg hn0 hCf])
    (by linarith [sq_nonneg n, mul_nonneg hn0 hCf])
  rw [add_div]
  linarith

/-! ## Lemma 5 for a density matrix -/

/-- **Lemma 5, normalised form** (`tr ρ = 1`). -/
theorem oneStep_rho (n : ℕ) (hn : 2 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ} (ρ : Mat d),
      2 ≤ d → NF B K ε η → ε + η ≤ 1 / 6 → ρ.PosSemidef → ρ.trace = 1 →
      |∫ u, mt n (effStep (kraus B K) u ρ) ∂haar - mt n ρ
          - vRate (kraus B K) * hA (fun k => mt k ρ) n - gRate (kraus B K) * hB (fun k => mt k ρ) n|
        ≤ C * (ε ^ 3 + ε * η + η ^ 2 + (vRate (kraus B K) + gRate (kraus B K)) / d) * mt n ρ := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨C1, hC1, h1⟩ := pathwise_step1 n hn1
  obtain ⟨Cz, hCz, hz⟩ := pathwise_zeroth n hn1
  obtain ⟨Cf, hCf, hf⟩ := pathwise_first n hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hN2 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have : 0 ≤ (n : ℝ) - 1 := by linarith
    positivity
  have hCR : 0 ≤ Normalise.CR n := by unfold Normalise.CR; positivity
  refine ⟨C1 + 4 * n * Cf + 26 * (1 + Cz) * Normalise.CR n + 16 * (n : ℝ) ^ 2
    + 12 * ((n : ℝ) * ((n : ℝ) - 1) / 2) + 2 * n, by positivity, ?_⟩
  intro d ι _ B K ε η ρ hd h hsmall hρ htr
  -- scalar facts
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hε0 := Rates.eps_nonneg h hd0
  have hη0 := Rates.eta_nonneg h hd0
  have hε1 : ε ≤ 1 / 3 := by linarith
  have hε1' : ε ≤ 1 := by linarith
  have hη1 : η ≤ 1 := by linarith
  have hδ : 3 * ε + η ≤ 1 / 2 := by linarith
  have hP := h.toPW
  have htr' : ρ.trace.re = 1 := by rw [htr, Complex.one_re]
  have hm0 : 0 ≤ mt n ρ := mt_nonneg' hρ htr hd0 hn1
  -- the conjugated state `σ = U†ρU`
  have hσ : ∀ U : UG d, (sg U ρ).PosSemidef := fun U => hρ.conjTranspose_mul_mul_same (U : Mat d)
  have hT0eq : ∀ U : UG d, (d : ℝ) ^ (n - 1) * ((sg U ρ) ^ n).trace.re = mt n ρ := by
    intro U
    have e : ((sg U ρ) ^ n).trace = (ρ ^ n).trace := trace_pow_unitary_conj U ρ n
    rw [e, mt, htr', one_pow, div_one]
  have hY : ∀ U : UG d, effStep (kraus B K) U ρ = B * sg U ρ * B + noiseMap K (sg U ρ) :=
    fun U => effStep_kraus_herm h.herm K U ρ
  -- `T = d^{n−1} tr Φ*(σ)ⁿ`
  obtain ⟨T, hT⟩ : ∃ T : UG d → ℝ,
      ∀ U, T U = (d : ℝ) ^ (n - 1) * ((effStep (kraus B K) U ρ) ^ n).trace.re := ⟨_, fun U => rfl⟩
  have hTc : Continuous T := by
    rw [show T = fun U => (d : ℝ) ^ (n - 1) * ((effStep (kraus B K) U ρ) ^ n).trace.re from funext hT]
    exact continuous_const.mul (Complex.continuous_re.comp
      ((NoisyStatement.continuous_effStep (kraus B K) ρ).pow n).matrix_trace)
  have hTi : Integrable T haarU := hTc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hTnn : ∀ U, 0 ≤ T U := fun U => by
    rw [hT U]
    exact mul_nonneg (by positivity)
      (trace_pow_nonneg (NoisyStatement.effStep_posSemidef (kraus B K) U hρ) n)
  have hTK : ∀ U, T U ≤ (1 + Cz) * mt n ρ := by
    intro U
    have a := hz B K (sg U ρ) hP (hσ U) hε0 hε1 hη0 hη1
    rw [← hY U, ← hT U, hT0eq U] at a
    have b : Cz * (ε + η) * mt n ρ ≤ Cz * mt n ρ :=
      mul_le_mul_of_nonneg_right (by nlinarith) hm0
    linarith [(abs_le.1 a).2]
  -- `C_* = Lfw − 1`
  have hCsh : (Lfw (kraus B K) - 1).IsHermitian := (Rates.Lfw_psd (kraus B K)).1.sub isHermitian_one
  have hCst : (Lfw (kraus B K) - 1).trace = 0 := by
    have hL : (Lst (kraus B K)).trace = d := by
      rw [← Step2.coe_re_trace (Rates.Lst_psd (kraus B K)).1, h.norm]
      simp
    rw [Matrix.trace_sub, ← Rates.trace_Lst_eq_Lfw, hL, Matrix.trace_one, Fintype.card_fin, sub_self]
  have hξ : ∀ U : UG d, |xi ρ (Lfw (kraus B K) - 1) U| ≤ 3 * ε + η := by
    intro U
    obtain ⟨hlo, hhi⟩ := Rates.Cstar_bounds h hd0 hε1'
    have a := Rqc.abs_re_trace_mul_le_of_bounds hlo hhi (hσ U)
    have e : (sg U ρ).trace.re = 1 := by
      have e1 : (sg U ρ).trace = ρ.trace := by
        have := trace_pow_unitary_conj U ρ 1
        simp only [pow_one] at this
        exact this
      rw [e1, htr']
    rw [e, mul_one] at a
    exact a
  -- `A = C_B / 2`, `L_mon = d^{n−1} monC1`
  have hCBh : (B * B - 1).IsHermitian := Step2.isHermitian_CB h.herm
  have hAh : ((2⁻¹ : ℝ) • (B * B - 1)).IsHermitian := hCBh.smul (IsSelfAdjoint.all _)
  have hlmon : ∀ U : UG d, lmon n ρ ((2⁻¹ : ℝ) • (B * B - 1)) U
      = (d : ℝ) ^ (n - 1) * monC1 n (sg U ρ) (B * B - 1) := by
    intro U
    unfold lmon monC1 Step2.sg
    rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
      Matrix.trace_mul_comm (B * B - 1)]
    ring
  have hTL : ∀ U, |T U - mt n ρ - lmon n ρ ((2⁻¹ : ℝ) • (B * B - 1)) U| ≤ Cf * (ε ^ 2 + η) * mt n ρ := by
    intro U
    have a := hf B K (sg U ρ) hP (hσ U) hε0 hε1 hη0 hη1
    have e : (d : ℝ) ^ (n - 1) * ((sg U ρ ^ n).trace.re + monC1 n (sg U ρ) (B * B - 1))
        = mt n ρ + (d : ℝ) ^ (n - 1) * monC1 n (sg U ρ) (B * B - 1) := by
      rw [← hT0eq U]; ring
    rw [← hY U, ← hT U, e, hT0eq U] at a
    rw [hlmon U, sub_sub]
    exact a
  -- Step 3
  have h3 := step3_bound hd hn1 hρ htr hCsh hCst hAh hTc.aestronglyMeasurable hTnn hTK hξ hδ hTL
  have hI : ∫ u, mt n (effStep (kraus B K) u ρ) ∂haar
      = ∫ U, T U * ((1 + xi ρ (Lfw (kraus B K) - 1) U) ^ n)⁻¹ ∂haarU := by
    show ∫ u, mt n (effStep (kraus B K) u ρ) ∂haarU = _
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only
    rw [mt_effStep_eq B K htr n U, hT U]
  -- Steps 1–2
  obtain ⟨P, hPdef⟩ : ∃ P : UG d → ℝ, ∀ U, P U = (d : ℝ) ^ (n - 1) * ((n : ℝ) * (sg U ρ ^ n * (B * B - 1)).trace.re
        + (n : ℝ) / 2 * ∑ a ∈ range (n - 1),
            (sg U ρ ^ (a + 1) * (B * B - 1) * sg U ρ ^ (n - 1 - a) * (B * B - 1)).trace.re
        + (n : ℝ) * (sg U ρ ^ (n - 1) * ∑ i, (K i)ᴴ * sg U ρ * K i).trace.re) := ⟨_, fun U => rfl⟩
  have hPi : Integrable P haarU := by
    refine (Step2.integrable_step2 B ρ K n).re.congr (ae_of_all _ fun U => ?_)
    simp only [RCLike.re_to_complex]
    rw [hPdef U, Step2.re_coeffs]
  have hpw1 : ∀ U, |T U - mt n ρ - P U| ≤ C1 * (ε ^ 3 + ε * η + η ^ 2) * mt n ρ := by
    intro U
    have a := h1 B K (sg U ρ) hP (hσ U) hε0 hε1 hη0 hη1
    have e : (d : ℝ) ^ (n - 1) * ((sg U ρ ^ n).trace.re + monC1 n (sg U ρ) (B * B - 1)
        + monC2 n (sg U ρ) (B * B - 1) + noiseL n K (sg U ρ)) = mt n ρ + P U := by
      rw [← hT0eq U, hPdef U]
      simp only [monC1, monC2, noiseL, noiseMap]
      ring
    rw [← hY U, ← hT U, e, hT0eq U] at a
    rw [sub_sub]
    exact a
  have hE1 : |∫ U, T U ∂haarU - mt n ρ - ∫ U, P U ∂haarU| ≤ C1 * (ε ^ 3 + ε * η + η ^ 2) * mt n ρ := by
    have e : ∫ U, T U ∂haarU - mt n ρ - ∫ U, P U ∂haarU = ∫ U, (T U - mt n ρ - P U) ∂haarU := by
      have hTm : Integrable (fun U => T U - mt n ρ) haarU := hTi.sub (integrable_const _)
      rw [integral_sub hTm hPi, integral_sub hTi (integrable_const _), integral_const]
      simp
    rw [e]
    exact abs_integral_le_of_abs_le hpw1
  have hE2 := Step2.abs_integral_step2_pathwise_sub_le h.herm h.norm hρ htr hd hn
  simp only [← hPdef] at hE2
  -- `mtr ↔ mt`, bounds on `𝖠_n`, `𝖡_n`
  have hmm : ∀ k, 1 ≤ k → mtr ρ k = mt k ρ := fun k hk => mtr_eq_mt htr hd0 hk
  obtain ⟨hM0, hMmul⟩ := Step2.mtr_props hρ htr hd0
  have hAle : hA (mtr ρ) n ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * mtr ρ n := Step2.hA_le_of (hMmul n)
  have hAnn : 0 ≤ hA (mtr ρ) n := hA_nonneg fun j _ _ => hM0 j
  rw [hA_congr hmm n, hmm n hn1] at hAle
  rw [hA_congr hmm n] at hAnn
  rw [hA_congr hmm n, hB_congr hmm hn, hmm n hn1] at hE2
  have hBabs : |hB (fun k => mt k ρ) n| ≤ n * mt n ρ := by
    have h0 : 0 ≤ mt (n - 1) ρ := mt_nonneg' hρ htr hd0 (by omega)
    have h1' : mt (n - 1) ρ ≤ mt n ρ := by
      have := mt_le_succ hρ htr hd0 (k := n - 1) (by omega)
      rwa [Nat.sub_add_cancel hn1] at this
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [hB]
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h0 hn0]
    · nlinarith [mul_le_mul_of_nonneg_left h1' hn0]
  -- AM–GM input and the rates `v_*`, `v_B`
  have hu : 4 * |((Lfw (kraus B K) - 1) * ((2⁻¹ : ℝ) • (B * B - 1))).trace.re|
      ≤ ((Lfw (kraus B K) - 1) * (Lfw (kraus B K) - 1)).trace.re
        + ((B * B - 1) * (B * B - 1)).trace.re := by
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    have := two_abs_re_trace_mul_le hCsh hCBh
    linarith
  have hdne : (d : ℝ) ≠ 0 := by positivity
  have hd2ne : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hs : ((Lfw (kraus B K) - 1) * (Lfw (kraus B K) - 1)).trace.re / ((d : ℝ) ^ 2 - 1)
      = vStar (kraus B K) / d := by
    unfold Rates.vStar; field_simp
  have ht : ((B * B - 1) * (B * B - 1)).trace.re / ((d : ℝ) ^ 2 - 1) = vB B / d := by
    unfold Rates.vB; field_simp
  have hEa : ε * η + η ^ 2 ≤ ε ^ 3 + ε * η + η ^ 2 := by linarith [pow_nonneg hε0 3]
  have hEb : (3 * ε + η) * (ε ^ 2 + η) ≤ 4 * (ε ^ 3 + ε * η + η ^ 2) := by
    linarith [mul_le_mul_of_nonneg_right hε1' (mul_nonneg hε0 hη0), pow_nonneg hε0 3, sq_nonneg η]
  rw [hI]
  exact scalar_core hnR hN2 hCz hCf hC1 hCR hdR hε0 hη0 (by positivity) hEa hEb
    (Rates.vRate_nonneg _ hd) (Rates.gRate_nonneg h hd) hm0 h3 hE1 hE2 hu hs ht
    (Rates.abs_vStar_sub_vRate_le h hd hε1') (Rates.abs_vRate_sub_vB_le h hd hε1')
    (Rates.abs_gEff_sub_gRate_le' h hd hε1') (Rates.eta1_le h hd0) (Rates.eta1_nonneg K) hAnn hAle hBabs

/-! ## Lemma 5 -/

/-- **Lemma 5 (one-step mean expansion), effect-chain form.** For `n ≥ 2` there is `C_n` such that for every
`d ≥ 2`, every NF family `(B, K)` with parameters `ε, η`, `ε + η ≤ 1/6`, and every `X ⪰ 0` with `tr X > 0`:
`|E_u m̃_n(Φ*(u†Xu)) − m̃_n − v 𝖠_n(m̃) − γ 𝖡_n(m̃)| ≤ C_n (ε³ + εη + η² + (v + γ)/d) m̃_n`,
`m̃_k = mt k X`, `v = vRate`, `γ = gRate`. -/
theorem oneStep (n : ℕ) (hn : 2 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ} (X : Mat d),
      2 ≤ d → NF B K ε η → ε + η ≤ 1 / 6 → X.PosSemidef → 0 < X.trace.re →
      |∫ u, mt n (effStep (kraus B K) u X) ∂haar - mt n X
          - vRate (kraus B K) * hA (fun k => mt k X) n - gRate (kraus B K) * hB (fun k => mt k X) n|
        ≤ C * (ε ^ 3 + ε * η + η ^ 2 + (vRate (kraus B K) + gRate (kraus B K)) / d) * mt n X := by
  obtain ⟨C, hC, hmain⟩ := oneStep_rho n hn
  refine ⟨C, hC, ?_⟩
  intro d ι _ B K ε η X hd h hsmall hX hX0
  have hc : X.trace.re ≠ 0 := hX0.ne'
  have hci : (X.trace.re)⁻¹ ≠ 0 := inv_ne_zero hc
  have hρ : ((X.trace.re)⁻¹ • X).PosSemidef := hX.smul (inv_nonneg.2 hX0.le)
  have htr : ((X.trace.re)⁻¹ • X).trace = 1 := by
    have hne : X.trace ≠ 0 := fun h0 => hc (by rw [h0, Complex.zero_re])
    rw [Matrix.trace_smul, Complex.real_smul, Complex.ofReal_inv, Step2.coe_re_trace hX.1,
      inv_mul_cancel₀ hne]
  have hmt : ∀ k, mt k X = mt k ((X.trace.re)⁻¹ • X) := fun k => (mt_smul k hci X).symm
  have hint : ∀ u : U d, mt n (effStep (kraus B K) u X)
      = mt n (effStep (kraus B K) u ((X.trace.re)⁻¹ • X)) := fun u => by
    rw [effStep_smul, mt_smul n hci]
  simp_rw [hint, hmt]
  exact hmain B K ((X.trace.re)⁻¹ • X) hd h hsmall hρ htr

/-- **Lemma 5** with the smallness threshold `c_n` existential (as in the tex). -/
theorem lemma5 (n : ℕ) (hn : 2 ≤ n) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ {d : ℕ} {ι : Type*} [Fintype ι] (B : Mat d) (K : ι → Mat d) {ε η : ℝ} (X : Mat d),
      2 ≤ d → NF B K ε η → ε + η ≤ c → X.PosSemidef → 0 < X.trace.re →
      |∫ u, mt n (effStep (kraus B K) u X) ∂haar - mt n X
          - vRate (kraus B K) * hA (fun k => mt k X) n - gRate (kraus B K) * hB (fun k => mt k X) n|
        ≤ C * (ε ^ 3 + ε * η + η ^ 2 + (vRate (kraus B K) + gRate (kraus B K)) / d) * mt n X := by
  obtain ⟨C, hC, h⟩ := oneStep n hn
  exact ⟨1 / 6, C, by norm_num, hC, h⟩

end NoisyA.OneStep

#print axioms NoisyA.OneStep.mt_smul
#print axioms NoisyA.OneStep.trace_effStep_re
#print axioms NoisyA.OneStep.scalar_core
#print axioms NoisyA.OneStep.oneStep_rho
#print axioms NoisyA.OneStep.oneStep
#print axioms NoisyA.OneStep.lemma5

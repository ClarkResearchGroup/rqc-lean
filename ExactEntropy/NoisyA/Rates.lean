import ExactEntropy.NoisyA.Statement
import ExactEntropy.Noisy.ProofIneq
import Mathlib.Analysis.Matrix.Order

/-!
# NoisyA/Rates: Lemma 0(a), comparison of rates (`moment_theorem.tex` §1.2, (eq:Cnorm), (eq:facts))

All statements are in the Lean convention of `NoisyA/Statement.lean`: `K : ι → M_d` are the noise operators, the full
Kraus family is `kraus B K`, `L = Lst (kraus B K) = B² + ∑ Kᵢ†Kᵢ` (the tex's `Φ(1)`, so `C = L − 1`) and
`Lfw (kraus B K) = B² + ∑ KᵢKᵢ†` (the tex's `Φ*(1)`, `C_* = Lfw − 1`). Hypotheses: `h : NF B K ε η`, `2 ≤ d`,
and `ε ≤ 1` (resp. `ε ≤ 2/5`, `η ≤ 1` where stated). All constants are explicit; `η₁ = eta1 K = tr(∑ Kᵢ†Kᵢ)/d`.

* Definitions: `eta1` (`η₁`), `vB` (`d tr C_B²/(d²−1)`, `C_B = B² − 1`), `vEff` (`4 d tr A²/(d²−1)`, `A = B − 1`),
  `vStar` (`d tr C_*²/(d²−1)`), `vMix` (`d tr CC_*/(d²−1)`), `sGram` (`S = d⁻² ∑_{i,j≥1} |tr Kᵢ†Kⱼ|²`),
  `sK` (`∑ᵢ |tr Kᵢ/d|²`), `gEff` (`d²/(d²−1)(η₁ − sK)`), `gPrime` (`d²/(d²−1) γ`).
* Normal-form bookkeeping: `Lst_kraus`, `Lfw_kraus` (`L = B² + 𝒩(1)`), `trace_BB` (`tr B² = d − tr 𝒩(1)`),
  `eta1_le` (`η₁ ≤ η`), `CB_bounds`, `C_bounds`, `Cstar_bounds` (`‖C_B‖ ≤ 3ε`, `‖C‖, ‖C_*‖ ≤ 3ε + η`, Loewner form).
* Rates `v`: `abs_vRate_sub_vB_le`, `abs_vStar_sub_vB_le`, `abs_vMix_sub_vB_le`
  (`|v' − v_B| ≤ (4/3)(6ε + η) η₁`, the `C_B` form used by the one-step expansion), `abs_vB_sub_vEff_le`
  (`|v_B − v_eff| ≤ (5/4) ε v_eff`), `abs_vRate_sub_vEff_le` (`|v − v_eff| ≤ 8εη₁ + (4/3)ηη₁ + (5/4)ε v_eff`),
  and the consequences `abs_vEff_sub_vRate_le`, `abs_vStar_sub_vRate_le`, `abs_vMix_sub_vRate_le`
  (`|v' − v| ≤ 50(ε³ + εη + η²)`).
* Rates `γ`: `purity_kraus` (`p = (tr B²/d)² + S`), `gRate_eq` (`γ = η₁ − η₁²/2 − S/2`), `gRate_le`, `le_gRate`
  (`η₁ − η₁² ≤ γ ≤ η₁ − η₁²/2`), `sK_le` (`∑ᵢ |tr Kᵢ/d|² ≤ ε² η₁`), `abs_gEff_sub_gRate_le`
  (`|g_eff − γ| ≤ η₁² + ε²η₁ + (4/3)η₁/d²`) and the consequences `abs_gEff_sub_gRate_le'`,
  `abs_eta1_sub_gRate_le` (`|η₁ − γ| ≤ η²`), `abs_gPrime_sub_gRate_le` (`|γ' − γ| ≤ (4/3)γ/d²`).
* (eq:facts): `vRate_le` (`v ≤ (4/3)(3ε + η)²`), `gRate_le_eta1` (`γ ≤ η₁`) with `eta1_le` (`η₁ ≤ η`), `vEff_le`
  (`v_eff ≤ 2v + 16εη₁ + (8/3)ηη₁`), `trace_Cstar_sq_div_le` (`tr C_*²/d ≤ v + 50(ε³ + εη + η²)`),
  `eps_eta_mul_le` (`(ε + η)(v + γ) ≤ 25(ε³ + εη + η²)`).

Method: PSD trace inequalities only (`re_trace_mul_nonneg`, `abs_re_trace_mul_le`, `sq_le_of_bounds` via
`Commute.mul_nonneg`), no eigenvalues; Cauchy–Schwarz for the Frobenius product from `NoisyStatement.norm_trace_mul_sq_le`.
Not formalised: Lemma 0(b) (only sketched in the tex).
-/

open Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

namespace NoisyA.Rates

open NoisyStatement (Lst Lfw purity)

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-! ## Trace inequalities for positive semidefinite matrices -/

/-- `re tr(P Q) ≥ 0` for `P, Q ⪰ 0` -/
theorem re_trace_mul_nonneg {P Q : Mat d} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.2 hQ)
  have h := (hP.mul_mul_conjTranspose_same y).trace_nonneg
  have e : (P * (star y * y)).trace = (y * P * yᴴ).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose, Matrix.trace_mul_comm]
  rw [e]
  exact (Complex.nonneg_iff.mp h).1

/-- `-c ⪯ H ⪯ c` implies `H² ⪯ c²` -/
theorem sq_le_of_bounds {H : Mat d} {c : ℝ} (hlo : (H + c • (1 : Mat d)).PosSemidef)
    (hhi : (c • (1 : Mat d) - H).PosSemidef) : ((c ^ 2) • (1 : Mat d) - H * H).PosSemidef := by
  have e : (c • (1 : Mat d) - H) * (H + c • (1 : Mat d)) = (c ^ 2) • (1 : Mat d) - H * H := by
    simp only [Matrix.mul_add, Matrix.sub_mul, smul_mul_assoc, mul_smul_comm,
      Matrix.mul_one, Matrix.one_mul]
    module
  have hc1 : Commute (c • (1 : Mat d)) H := (Commute.one_left H).smul_left c
  have hc : Commute (c • (1 : Mat d) - H) (H + c • (1 : Mat d)) :=
    (hc1.sub_left (Commute.refl H)).add_right
      (Commute.sub_left (Commute.refl (c • (1 : Mat d))) hc1.symm)
  have h := Commute.mul_nonneg (Matrix.nonneg_iff_posSemidef.2 hhi)
    (Matrix.nonneg_iff_posSemidef.2 hlo) hc
  rw [e] at h
  exact Matrix.nonneg_iff_posSemidef.1 h

theorem re_trace_nonneg {P : Mat d} (hP : P.PosSemidef) : 0 ≤ P.trace.re :=
  (Complex.nonneg_iff.mp hP.trace_nonneg).1

theorem re_trace_smul_one (c : ℝ) : (c • (1 : Mat d)).trace.re = c * d := by
  simp [Matrix.trace_smul]

/-- `-c ⪯ H ⪯ c`, `Q ⪰ 0` imply `|re tr(HQ)| ≤ c · re tr Q` -/
theorem abs_re_trace_mul_le {H Q : Mat d} {c : ℝ} (hlo : (H + c • (1 : Mat d)).PosSemidef)
    (hhi : (c • (1 : Mat d) - H).PosSemidef) (hQ : Q.PosSemidef) :
    |(H * Q).trace.re| ≤ c * Q.trace.re := by
  have h1 := re_trace_mul_nonneg hhi hQ
  have h2 := re_trace_mul_nonneg hlo hQ
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add, smul_mul_assoc,
    Matrix.one_mul, Matrix.trace_smul, Complex.sub_re, Complex.add_re, Complex.smul_re,
    smul_eq_mul] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- `-c ⪯ H ⪯ c` implies `tr H² ≤ d c²` -/
theorem re_trace_sq_le {H : Mat d} {c : ℝ} (hlo : (H + c • (1 : Mat d)).PosSemidef)
    (hhi : (c • (1 : Mat d) - H).PosSemidef) : (H * H).trace.re ≤ d * c ^ 2 := by
  have h := re_trace_nonneg (sq_le_of_bounds hlo hhi)
  rw [Matrix.trace_sub, Complex.sub_re, re_trace_smul_one] at h
  linarith

/-- `|tr H³| ≤ c tr H²` for Hermitian `H` with `-c ⪯ H ⪯ c` -/
theorem abs_re_trace_cube_le {H : Mat d} {c : ℝ} (hH : H.IsHermitian)
    (hlo : (H + c • (1 : Mat d)).PosSemidef) (hhi : (c • (1 : Mat d) - H).PosSemidef) :
    |(H * H * H).trace.re| ≤ c * (H * H).trace.re := by
  have h1 := re_trace_nonneg (hhi.conjTranspose_mul_mul_same H)
  have h2 := re_trace_nonneg (hlo.conjTranspose_mul_mul_same H)
  rw [hH.eq] at h1 h2
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, Complex.sub_re, Complex.add_re, Complex.smul_re, smul_eq_mul] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- `0 ≤ tr H⁴ ≤ c² tr H²` for Hermitian `H` with `-c ⪯ H ⪯ c` -/
theorem re_trace_fourth_le {H : Mat d} {c : ℝ} (hH : H.IsHermitian)
    (hlo : (H + c • (1 : Mat d)).PosSemidef) (hhi : (c • (1 : Mat d) - H).PosSemidef) :
    0 ≤ (H * H * (H * H)).trace.re ∧ (H * H * (H * H)).trace.re ≤ c ^ 2 * (H * H).trace.re := by
  constructor
  · have h := re_trace_nonneg (Matrix.posSemidef_conjTranspose_mul_self (H * H))
    rwa [Matrix.conjTranspose_mul, hH.eq] at h
  · have h := re_trace_nonneg ((sq_le_of_bounds hlo hhi).conjTranspose_mul_mul_same H)
    rw [hH.eq] at h
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re,
      smul_eq_mul, Matrix.mul_assoc] at h
    rw [Matrix.mul_assoc]
    linarith

/-- `(C + N₁)(C + N₂)` versus `C²` for `‖C‖ ≤ 3ε`, `0 ⪯ Nⱼ ⪯ η`, `tr N₁ = tr N₂` -/
theorem abs_trace_mul_sub_le {CB N1 N2 : Mat d} {ε η : ℝ}
    (hlo : (CB + (3 * ε) • (1 : Mat d)).PosSemidef) (hhi : ((3 * ε) • (1 : Mat d) - CB).PosSemidef)
    (hN1 : N1.PosSemidef) (hN2 : N2.PosSemidef)
    (h2 : (η • (1 : Mat d) - N2).PosSemidef) (hT : N1.trace.re = N2.trace.re) :
    |((CB + N1) * (CB + N2)).trace.re - (CB * CB).trace.re| ≤ (6 * ε + η) * N1.trace.re := by
  have a1 := abs_re_trace_mul_le hlo hhi hN2
  have a2 := abs_re_trace_mul_le hlo hhi hN1
  have b := re_trace_mul_nonneg h2 hN1
  have b0 := re_trace_mul_nonneg hN1 hN2
  have e : ((CB + N1) * (CB + N2)).trace.re
      = (CB * CB).trace.re + (CB * N2).trace.re + (CB * N1).trace.re + (N1 * N2).trace.re := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    rw [Matrix.trace_mul_comm N1 CB]; ring
  simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_smul, smul_mul_assoc, Matrix.one_mul,
    Complex.sub_re, Complex.smul_re, smul_eq_mul] at b
  rw [Matrix.trace_mul_comm N2 N1] at b
  rw [e, ← hT] at *
  rw [abs_le] at a1 a2 ⊢
  constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]

section NFlemmas

variable {B : Mat d} {K : ι → Mat d} {ε η : ℝ}

theorem Lst_psd (K : ι → Mat d) : (Lst K).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_conjTranspose_mul_self (K i)

theorem Lfw_psd (K : ι → Mat d) : (Lfw K).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_self_mul_conjTranspose (K i)

theorem trace_Lst_eq_Lfw (K : ι → Mat d) : (Lst K).trace = (Lfw K).trace := by
  unfold Lst Lfw
  rw [Matrix.trace_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i _ => Matrix.trace_mul_comm _ _

theorem Lst_kraus (hB : B.IsHermitian) (K : ι → Mat d) : Lst (kraus B K) = B * B + Lst K := by
  simp [Lst, kraus, Fintype.sum_option, hB.eq]

theorem Lfw_kraus (hB : B.IsHermitian) (K : ι → Mat d) : Lfw (kraus B K) = B * B + Lfw K := by
  simp [Lfw, kraus, Fintype.sum_option, hB.eq]

theorem A_herm (h : NF B K ε η) : (B - 1).IsHermitian := h.herm.sub Matrix.isHermitian_one

theorem eps_nonneg (h : NF B K ε η) (hd : 0 < d) : 0 ≤ ε := by
  have h0 := re_trace_nonneg (h.eps_lo.add h.eps_hi)
  have e : (B - 1 + ε • (1 : Mat d)) + (ε • (1 : Mat d) - (B - 1)) = (2 * ε) • (1 : Mat d) := by
    module
  rw [e, re_trace_smul_one] at h0
  have : (0 : ℝ) < d := by exact_mod_cast hd
  nlinarith

/-- `tr B² = d − tr 𝒩(1)` (the normalisation `tr L = d`) -/
theorem trace_BB (h : NF B K ε η) : (B * B).trace.re = d - (Lst K).trace.re := by
  have h0 := h.norm
  rw [Lst_kraus h.herm, Matrix.trace_add, Complex.add_re] at h0
  linarith

/-- `η₁ = tr 𝒩(1)/d = (1/d) ∑ᵢ tr Kᵢ†Kᵢ` -/
def eta1 (K : ι → Mat d) : ℝ := (Lst K).trace.re / d

theorem eta1_nonneg (K : ι → Mat d) : 0 ≤ eta1 K :=
  div_nonneg (re_trace_nonneg (Lst_psd K)) (Nat.cast_nonneg _)

/-- `η₁ ≤ η` -/
theorem eta1_le (h : NF B K ε η) (hd : 0 < d) : eta1 K ≤ η := by
  have h1 : (η • (1 : Mat d) - Lst K).PosSemidef := h.eta₁
  have h0 := re_trace_nonneg h1
  rw [Matrix.trace_sub, Complex.sub_re, re_trace_smul_one] at h0
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold eta1
  rw [div_le_iff₀ this]
  linarith

theorem eta_nonneg (h : NF B K ε η) (hd : 0 < d) : 0 ≤ η := (eta1_nonneg K).trans (eta1_le h hd)

/-- `‖B² − 1‖ ≤ 3ε` in Loewner form (`ε ≤ 1`) -/
theorem CB_bounds (h : NF B K ε η) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (B * B - 1 + (3 * ε) • (1 : Mat d)).PosSemidef ∧
      ((3 * ε) • (1 : Mat d) - (B * B - 1)).PosSemidef := by
  have hA2 := sq_le_of_bounds h.eps_lo h.eps_hi
  have hAA := Matrix.posSemidef_conjTranspose_mul_self (B - 1)
  rw [(A_herm h).eq] at hAA
  have hone : ∀ c : ℝ, 0 ≤ c → (c • (1 : Mat d)).PosSemidef :=
    fun c hc => Matrix.PosSemidef.one.smul hc
  constructor
  · have e : B * B - 1 + (3 * ε) • (1 : Mat d)
        = (2 : ℝ) • (B - 1 + ε • (1 : Mat d)) + (B - 1) * (B - 1) + ε • (1 : Mat d) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
      module
    rw [e]
    exact ((h.eps_lo.smul (by norm_num)).add hAA).add (hone ε hε0)
  · have e : (3 * ε) • (1 : Mat d) - (B * B - 1)
        = (2 : ℝ) • (ε • (1 : Mat d) - (B - 1)) + ((ε ^ 2) • (1 : Mat d) - (B - 1) * (B - 1))
          + (ε - ε ^ 2) • (1 : Mat d) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
      module
    rw [e]
    exact ((h.eps_hi.smul (by norm_num)).add hA2).add (hone _ (by nlinarith))

/-! ## Monitoring rates -/

/-- `v_B = d tr(B² − 1)²/(d² − 1)`: the monitoring rate computed from `C_B = B² − 1` alone -/
def vB (B : Mat d) : ℝ := d * ((B * B - 1) * (B * B - 1)).trace.re / ((d : ℝ) ^ 2 - 1)

/-- `v_eff = 4 d tr A²/(d² − 1)`, `A = B − 1` -/
def vEff (B : Mat d) : ℝ := 4 * d * ((B - 1) * (B - 1)).trace.re / ((d : ℝ) ^ 2 - 1)

/-- `v_* = d tr C_*²/(d² − 1)`, `C_* = Φ(1) − 1` (here `Lfw K = ∑ Kᵢ Kᵢ†`; apply to `kraus B K`) -/
def vStar (K : ι → Mat d) : ℝ := d * ((Lfw K - 1) * (Lfw K - 1)).trace.re / ((d : ℝ) ^ 2 - 1)

/-- `d tr(C C_*)/(d² − 1)` (apply to `kraus B K`) -/
def vMix (K : ι → Mat d) : ℝ := d * ((Lst K - 1) * (Lfw K - 1)).trace.re / ((d : ℝ) ^ 2 - 1)

theorem rate_diff_le (hd : 2 ≤ d) {X Y M : ℝ} (hM : 0 ≤ M) (h : |X - Y| ≤ M * d) :
    |(d : ℝ) * X / ((d : ℝ) ^ 2 - 1) - d * Y / ((d : ℝ) ^ 2 - 1)| ≤ 4 / 3 * M := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hden, abs_of_pos (by linarith : (0 : ℝ) < d),
    div_le_iff₀ hden]
  calc (d : ℝ) * |X - Y| ≤ d * (M * d) := by gcongr
    _ ≤ 4 / 3 * M * ((d : ℝ) ^ 2 - 1) := by
      nlinarith [mul_nonneg hM (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 4)]

theorem eta1_mul (K : ι → Mat d) (hd : 0 < d) : (Lst K).trace.re = eta1 K * d := by
  have : (d : ℝ) ≠ 0 := by positivity
  unfold eta1; field_simp

/-- `|v − v_B| ≤ (4/3)(6ε + η) η₁` (Lemma 0(a), first display; `ε ≤ 1`, `d ≥ 2`) -/
theorem abs_vRate_sub_vB_le (h : NF B K ε η) (hd : 2 ≤ d) (hε1 : ε ≤ 1) :
    |vRate (kraus B K) - vB B| ≤ 4 / 3 * ((6 * ε + η) * eta1 K) := by
  have hd0 : 0 < d := by omega
  obtain ⟨hlo, hhi⟩ := CB_bounds h (eps_nonneg h hd0) hε1
  have key := abs_trace_mul_sub_le hlo hhi (Lst_psd K) (Lst_psd K)
    (h.eta₁ : (η • (1 : Mat d) - Lst K).PosSemidef) rfl
  have eC : Lst (kraus B K) - 1 = (B * B - 1) + Lst K := by rw [Lst_kraus h.herm]; abel
  unfold vRate vB
  rw [eC]
  refine rate_diff_le hd (mul_nonneg (by linarith [eta_nonneg h hd0, eps_nonneg h hd0]) (eta1_nonneg K)) ?_
  rw [eta1_mul K hd0] at key
  linarith

/-- `|v_* − v_B| ≤ (4/3)(6ε + η) η₁` (`v_* = d tr C_*²/(d²−1)`) -/
theorem abs_vStar_sub_vB_le (h : NF B K ε η) (hd : 2 ≤ d) (hε1 : ε ≤ 1) :
    |vStar (kraus B K) - vB B| ≤ 4 / 3 * ((6 * ε + η) * eta1 K) := by
  have hd0 : 0 < d := by omega
  obtain ⟨hlo, hhi⟩ := CB_bounds h (eps_nonneg h hd0) hε1
  have key := abs_trace_mul_sub_le hlo hhi (Lfw_psd K) (Lfw_psd K)
    (h.eta₂ : (η • (1 : Mat d) - Lfw K).PosSemidef) rfl
  have eC : Lfw (kraus B K) - 1 = (B * B - 1) + Lfw K := by rw [Lfw_kraus h.herm]; abel
  unfold vStar vB
  rw [eC]
  refine rate_diff_le hd (mul_nonneg (by linarith [eta_nonneg h hd0, eps_nonneg h hd0]) (eta1_nonneg K)) ?_
  rw [← trace_Lst_eq_Lfw K |> congrArg Complex.re, eta1_mul K hd0] at key
  linarith

/-- `|d tr(C C_*)/(d²−1) − v_B| ≤ (4/3)(6ε + η) η₁` -/
theorem abs_vMix_sub_vB_le (h : NF B K ε η) (hd : 2 ≤ d) (hε1 : ε ≤ 1) :
    |vMix (kraus B K) - vB B| ≤ 4 / 3 * ((6 * ε + η) * eta1 K) := by
  have hd0 : 0 < d := by omega
  obtain ⟨hlo, hhi⟩ := CB_bounds h (eps_nonneg h hd0) hε1
  have key := abs_trace_mul_sub_le (N1 := Lst K) (N2 := Lfw K) hlo hhi (Lst_psd K) (Lfw_psd K)
    (h.eta₂ : (η • (1 : Mat d) - Lfw K).PosSemidef) (congrArg Complex.re (trace_Lst_eq_Lfw K))
  have eC : Lst (kraus B K) - 1 = (B * B - 1) + Lst K := by rw [Lst_kraus h.herm]; abel
  have eC' : Lfw (kraus B K) - 1 = (B * B - 1) + Lfw K := by rw [Lfw_kraus h.herm]; abel
  unfold vMix vB
  rw [eC, eC']
  refine rate_diff_le hd (mul_nonneg (by linarith [eta_nonneg h hd0, eps_nonneg h hd0]) (eta1_nonneg K)) ?_
  rw [eta1_mul K hd0] at key
  linarith

theorem trace_AA_nonneg (h : NF B K ε η) : 0 ≤ ((B - 1) * (B - 1)).trace.re := by
  have h0 := re_trace_nonneg (Matrix.posSemidef_conjTranspose_mul_self (B - 1))
  rwa [(A_herm h).eq] at h0

theorem vEff_nonneg (h : NF B K ε η) (hd : 2 ≤ d) : 0 ≤ vEff B := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  unfold vEff
  have := trace_AA_nonneg h
  positivity

/-- `|v_B − v_eff| ≤ (5/4) ε v_eff` (`|tr C_B² − 4 tr A²| ≤ 5ε tr A²`) -/
theorem abs_vB_sub_vEff_le (h : NF B K ε η) (hd : 2 ≤ d) (hε1 : ε ≤ 1) :
    |vB B - vEff B| ≤ 5 / 4 * ε * vEff B := by
  have hd0 : 0 < d := by omega
  have hε0 := eps_nonneg h hd0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have ha := trace_AA_nonneg h
  have c3 := abs_re_trace_cube_le (A_herm h) h.eps_lo h.eps_hi
  obtain ⟨c4a, c4b⟩ := re_trace_fourth_le (A_herm h) h.eps_lo h.eps_hi
  simp only [Matrix.mul_assoc] at c3 c4a c4b
  have eCB : B * B - 1 = (B - 1) + (B - 1) + (B - 1) * (B - 1) := by noncomm_ring
  have hX : ((B * B - 1) * (B * B - 1)).trace.re
      = 4 * ((B - 1) * (B - 1)).trace.re + 4 * ((B - 1) * ((B - 1) * (B - 1))).trace.re
        + ((B - 1) * ((B - 1) * ((B - 1) * (B - 1)))).trace.re := by
    rw [eCB]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_assoc]
    ring
  set a := ((B - 1) * (B - 1)).trace.re with ha_def
  rw [abs_le] at c3
  have hXa : |((B * B - 1) * (B * B - 1)).trace.re - 4 * a| ≤ 5 * ε * a := by
    rw [abs_le]
    constructor <;> nlinarith [c3.1, c3.2, mul_nonneg hε0 ha, mul_nonneg (mul_nonneg hε0 hε0) ha,
      mul_nonneg (sub_nonneg.2 hε1) (mul_nonneg hε0 ha)]
  unfold vB vEff
  rw [show (d : ℝ) * ((B * B - 1) * (B * B - 1)).trace.re / ((d : ℝ) ^ 2 - 1)
      - 4 * d * a / ((d : ℝ) ^ 2 - 1)
      = d * (((B * B - 1) * (B * B - 1)).trace.re - 4 * a) / ((d : ℝ) ^ 2 - 1) by ring,
    abs_div, abs_of_pos hden,
    show 5 / 4 * ε * (4 * d * a / ((d : ℝ) ^ 2 - 1)) = 5 * ε * a * d / ((d : ℝ) ^ 2 - 1) by ring]
  gcongr
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < d), mul_comm]
  gcongr

/-- `|v − v_eff| ≤ 8 ε η₁ + (4/3) η η₁ + (5/4) ε v_eff` (Lemma 0(a), first display) -/
theorem abs_vRate_sub_vEff_le (h : NF B K ε η) (hd : 2 ≤ d) (hε1 : ε ≤ 1) :
    |vRate (kraus B K) - vEff B| ≤ 8 * ε * eta1 K + 4 / 3 * η * eta1 K + 5 / 4 * ε * vEff B := by
  have h1 := abs_vRate_sub_vB_le h hd hε1
  have h2 := abs_vB_sub_vEff_le h hd hε1
  calc |vRate (kraus B K) - vEff B| = |(vRate (kraus B K) - vB B) + (vB B - vEff B)| := by ring_nf
    _ ≤ |vRate (kraus B K) - vB B| + |vB B - vEff B| := abs_add_le _ _
    _ ≤ _ := by nlinarith [h1, h2]

/-! ## Noise rate and the Choi purity -/

/-- the noise part of the Choi purity, `S = d⁻² ∑_{i,j ≥ 1} |tr Kᵢ†Kⱼ|²` -/
def sGram (K : ι → Mat d) : ℝ := (∑ i, ∑ j, ‖((K i)ᴴ * K j).trace‖ ^ 2) / (d : ℝ) ^ 2

theorem sGram_nonneg (K : ι → Mat d) : 0 ≤ sGram K :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- `p = (tr B²/d)² + S` (the Hilbert–Schmidt orthogonality (NF2) kills the cross terms) -/
theorem purity_kraus (h : NF B K ε η) :
    purity (kraus B K) = ((B * B).trace.re / d) ^ 2 + sGram K := by
  have hB := h.herm
  have hBB : (((B * B).trace.re : ℝ) : ℂ) = (B * B).trace :=
    NoisyStatement.trace_ofReal_re (NoisyStatement.mul_self_isHermitian hB)
  have h1 : ∀ i, (Bᴴ * K i).trace = 0 := fun i => by rw [hB.eq]; exact h.orth i
  have h2 : ∀ i, ((K i)ᴴ * B).trace = 0 := fun i => by
    have : (K i)ᴴ * B = (Bᴴ * K i)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [this, Matrix.trace_conjTranspose, h1 i, star_zero]
  have e : ∑ i : Option ι, ∑ j : Option ι, ‖((kraus B K i)ᴴ * kraus B K j).trace‖ ^ 2
      = ((B * B).trace.re) ^ 2 + ∑ i, ∑ j, ‖((K i)ᴴ * K j).trace‖ ^ 2 := by
    simp only [Fintype.sum_option, kraus, Option.elim, h2, h.orth, hB.eq, norm_zero]
    rw [← hBB]
    simp [Complex.norm_real]
  unfold purity sGram
  rw [e, add_div, div_pow]

theorem sGram_le (hd : 0 < d) (K : ι → Mat d) : sGram K ≤ eta1 K ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : (Lst K).trace.re = ∑ i, ((K i)ᴴ * K i).trace.re := by
    unfold Lst; rw [Matrix.trace_sum, Complex.re_sum]
  unfold sGram
  rw [div_le_iff₀ (by positivity)]
  calc ∑ i, ∑ j, ‖((K i)ᴴ * K j).trace‖ ^ 2
      ≤ ∑ i, ∑ j, ((K i)ᴴ * K i).trace.re * ((K j)ᴴ * K j).trace.re :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          NoisyStatement.norm_trace_mul_sq_le _ _
    _ = (Lst K).trace.re ^ 2 := by rw [hs, sq, Finset.sum_mul_sum]
    _ = eta1 K ^ 2 * (d : ℝ) ^ 2 := by rw [eta1_mul K hd]; ring

/-- `γ = η₁ − η₁²/2 − S/2` -/
theorem gRate_eq (h : NF B K ε η) (hd : 0 < d) :
    gRate (kraus B K) = eta1 K - eta1 K ^ 2 / 2 - sGram K / 2 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hBB : (B * B).trace.re / d = 1 - eta1 K := by
    rw [trace_BB h, eta1_mul K hd]; field_simp
  unfold gRate
  rw [purity_kraus h, hBB]
  ring

/-- `γ ≤ η₁ − η₁²/2` (Lemma 0(a)) -/
theorem gRate_le (h : NF B K ε η) (hd : 0 < d) : gRate (kraus B K) ≤ eta1 K - eta1 K ^ 2 / 2 := by
  have := gRate_eq h hd
  have := sGram_nonneg K
  linarith

/-- `η₁ − η₁² ≤ γ` (Lemma 0(a)) -/
theorem le_gRate (h : NF B K ε η) (hd : 0 < d) : eta1 K - eta1 K ^ 2 ≤ gRate (kraus B K) := by
  have := gRate_eq h hd
  have := sGram_le hd K
  linarith

theorem gRate_nonneg (h : NF B K ε η) (hd : 2 ≤ d) : 0 ≤ gRate (kraus B K) := by
  have := NoisyStatement.purity_le_one (kraus B K) hd h.norm
  unfold gRate; linarith

/-- `∑ᵢ |tr Kᵢ/d|²` (the part of the noise along the identity) -/
def sK (K : ι → Mat d) : ℝ := ∑ i, ‖(K i).trace / d‖ ^ 2

/-- `∑ᵢ |tr Kᵢ/d|² ≤ ε² η₁` (Lemma 0(a); uses (NF2) and `|tr(A Kᵢ)|² ≤ tr A² tr Kᵢ†Kᵢ`) -/
theorem sK_le (h : NF B K ε η) (hd : 0 < d) : sK K ≤ ε ^ 2 * eta1 K := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : (Lst K).trace.re = ∑ i, ((K i)ᴴ * K i).trace.re := by
    unfold Lst; rw [Matrix.trace_sum, Complex.re_sum]
  have ha := re_trace_sq_le h.eps_lo h.eps_hi
  have ha0 := trace_AA_nonneg h
  have hk : ∀ i, ‖(K i).trace‖ ^ 2 ≤ ((B - 1) * (B - 1)).trace.re * ((K i)ᴴ * K i).trace.re := by
    intro i
    have h1 := NoisyStatement.norm_trace_mul_sq_le (B - 1) (K i)
    rw [(A_herm h).eq] at h1
    have e : ((B - 1) * K i).trace = - (K i).trace := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, h.orth i]; ring
    rwa [e, norm_neg] at h1
  have hsum : ∑ i, ‖(K i).trace‖ ^ 2 ≤ (d * ε ^ 2) * ((eta1 K * d)) := by
    calc ∑ i, ‖(K i).trace‖ ^ 2
        ≤ ∑ i, ((B - 1) * (B - 1)).trace.re * ((K i)ᴴ * K i).trace.re :=
          Finset.sum_le_sum fun i _ => hk i
      _ = ((B - 1) * (B - 1)).trace.re * (Lst K).trace.re := by rw [hs, Finset.mul_sum]
      _ ≤ (d * ε ^ 2) * (eta1 K * d) := by
          rw [eta1_mul K hd]
          exact mul_le_mul ha le_rfl (by rw [← eta1_mul K hd]; exact re_trace_nonneg (Lst_psd K))
            (by positivity)
  unfold sK
  simp only [norm_div, div_pow, Complex.norm_natCast]
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  nlinarith

/-! ## Comparison of noise rates -/

/-- `g_eff = d²/(d²−1) (η₁ − ∑ᵢ |tr Kᵢ/d|²)` -/
def gEff (K : ι → Mat d) : ℝ := (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) * (eta1 K - sK K)

/-- `γ' = d²/(d²−1) γ` (apply to `kraus B K`) -/
def gPrime (K : ι → Mat d) : ℝ := (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) * gRate K

theorem sK_nonneg (K : ι → Mat d) : 0 ≤ sK K := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `|g_eff − γ| ≤ η₁² + ε² η₁ + (4/3) η₁/d²` (Lemma 0(a)) -/
theorem abs_gEff_sub_gRate_le (h : NF B K ε η) (hd : 2 ≤ d) (hε1 : ε ≤ 1) :
    |gEff K - gRate (kraus B K)| ≤ eta1 K ^ 2 + ε ^ 2 * eta1 K + 4 / 3 * eta1 K / (d : ℝ) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hε0 := eps_nonneg h hd0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hd2' : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have he := eta1_nonneg K
  have hs0 := sK_nonneg K
  have hs1 := sK_le h hd0
  have hS0 := sGram_nonneg K
  have hS1 := sGram_le hd0 K
  have hg := gRate_eq h hd0
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hs2 : sK K ≤ eta1 K := by nlinarith
  have hgE : gEff K = (eta1 K - sK K) + (eta1 K - sK K) / ((d : ℝ) ^ 2 - 1) := by
    unfold gEff; field_simp; ring
  have ht0 : 0 ≤ (eta1 K - sK K) / ((d : ℝ) ^ 2 - 1) := div_nonneg (by linarith) hD.le
  have ht1 : (eta1 K - sK K) / ((d : ℝ) ^ 2 - 1) ≤ 4 / 3 * eta1 K / (d : ℝ) ^ 2 := by
    calc (eta1 K - sK K) / ((d : ℝ) ^ 2 - 1) ≤ eta1 K / ((d : ℝ) ^ 2 - 1) :=
          div_le_div_of_nonneg_right (by linarith) hD.le
      _ ≤ 4 / 3 * eta1 K / (d : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ hD hd2']
          nlinarith [mul_nonneg he (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 4)]
  rw [abs_le]
  rw [hgE, hg]
  constructor <;> nlinarith

theorem abs_eta1_sub_gRate_le (h : NF B K ε η) (hd : 0 < d) :
    |eta1 K - gRate (kraus B K)| ≤ η ^ 2 := by
  have h1 := gRate_le h hd
  have h2 := le_gRate h hd
  have h3 := eta1_le h hd
  have h4 := eta1_nonneg K
  rw [abs_le]
  constructor <;> nlinarith

theorem abs_gPrime_sub_gRate_le (h : NF B K ε η) (hd : 2 ≤ d) :
    |gPrime (kraus B K) - gRate (kraus B K)| ≤ 4 / 3 * gRate (kraus B K) / (d : ℝ) ^ 2 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hd2' : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have hg := gRate_nonneg h hd
  have e : gPrime (kraus B K) - gRate (kraus B K) = gRate (kraus B K) / ((d : ℝ) ^ 2 - 1) := by
    unfold gPrime; field_simp; ring
  rw [e, abs_of_nonneg (div_nonneg hg hD.le), div_le_div_iff₀ hD hd2']
  nlinarith [mul_nonneg hg (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 4)]

/-- the tex's consequence of Lemma 0(a): `|γ'' − γ| ≤ 2(η² + εη) + 2γ/d²` for `γ'' = g_eff` -/
theorem abs_gEff_sub_gRate_le' (h : NF B K ε η) (hd : 2 ≤ d) (hε1 : ε ≤ 1) :
    |gEff K - gRate (kraus B K)| ≤ 2 * (η ^ 2 + ε * η) + 2 * gRate (kraus B K) / (d : ℝ) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hε0 := eps_nonneg h hd0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2' : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have h1 := abs_gEff_sub_gRate_le h hd hε1
  have he := eta1_nonneg K
  have hη1 := eta1_le h hd0
  have hl := le_gRate h hd0
  have hg := gRate_nonneg h hd
  have hη := eta_nonneg h hd0
  have a1 : eta1 K ^ 2 ≤ η ^ 2 := by nlinarith
  have a2 : ε ^ 2 * eta1 K ≤ ε * η := by nlinarith [mul_nonneg hε0 he, mul_nonneg hε0 (sub_nonneg.2 hε1)]
  have a3 : 4 / 3 * eta1 K / (d : ℝ) ^ 2 ≤ 2 * gRate (kraus B K) / (d : ℝ) ^ 2 + η ^ 2 := by
    rw [div_add' _ _ _ hd2'.ne', div_le_div_iff_of_pos_right hd2']
    nlinarith [mul_nonneg (sq_nonneg η) (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 4), hl, a1]
  nlinarith [mul_nonneg hε0 hη]

/-- `|η₁ − γ| ≤ η²` and `0 ≤ γ ≤ η₁ ≤ η` (tex (eq:facts)) -/
theorem gRate_le_eta1 (h : NF B K ε η) (hd : 0 < d) : gRate (kraus B K) ≤ eta1 K := by
  have := gRate_le h hd; nlinarith [sq_nonneg (eta1 K)]

/-! ## Consequences for the monitoring rates -/

theorem vRate_nonneg (K : ι → Mat d) (hd : 2 ≤ d) : 0 ≤ vRate K := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have := NoisyStatement.trace_sq_sub_one_nonneg (Lst K) (NoisyStatement.Lst_isHermitian K)
  unfold vRate
  positivity

/-- `‖C‖ ≤ 3ε + η` in Loewner form, `C = Φ(1) − 1 = Lst − 1` (tex (eq:Cnorm); `ε ≤ 1`) -/
theorem C_bounds (h : NF B K ε η) (hd : 0 < d) (hε1 : ε ≤ 1) :
    (Lst (kraus B K) - 1 + (3 * ε + η) • (1 : Mat d)).PosSemidef ∧
      ((3 * ε + η) • (1 : Mat d) - (Lst (kraus B K) - 1)).PosSemidef := by
  obtain ⟨hlo, hhi⟩ := CB_bounds h (eps_nonneg h hd) hε1
  have hη := eta_nonneg h hd
  have eC : Lst (kraus B K) - 1 = (B * B - 1) + Lst K := by rw [Lst_kraus h.herm]; abel
  have hone : (η • (1 : Mat d)).PosSemidef := Matrix.PosSemidef.one.smul hη
  constructor
  · have e : Lst (kraus B K) - 1 + (3 * ε + η) • (1 : Mat d)
        = (B * B - 1 + (3 * ε) • (1 : Mat d)) + Lst K + η • (1 : Mat d) := by
      rw [eC]; module
    rw [e]; exact (hlo.add (Lst_psd K)).add hone
  · have e : (3 * ε + η) • (1 : Mat d) - (Lst (kraus B K) - 1)
        = ((3 * ε) • (1 : Mat d) - (B * B - 1)) + (η • (1 : Mat d) - Lst K) := by
      rw [eC]; module
    rw [e]; exact hhi.add (h.eta₁ : (η • (1 : Mat d) - Lst K).PosSemidef)

/-- same for `C_* = Φ*(1) − 1 = Lfw − 1` -/
theorem Cstar_bounds (h : NF B K ε η) (hd : 0 < d) (hε1 : ε ≤ 1) :
    (Lfw (kraus B K) - 1 + (3 * ε + η) • (1 : Mat d)).PosSemidef ∧
      ((3 * ε + η) • (1 : Mat d) - (Lfw (kraus B K) - 1)).PosSemidef := by
  obtain ⟨hlo, hhi⟩ := CB_bounds h (eps_nonneg h hd) hε1
  have hη := eta_nonneg h hd
  have eC : Lfw (kraus B K) - 1 = (B * B - 1) + Lfw K := by rw [Lfw_kraus h.herm]; abel
  have hone : (η • (1 : Mat d)).PosSemidef := Matrix.PosSemidef.one.smul hη
  constructor
  · have e : Lfw (kraus B K) - 1 + (3 * ε + η) • (1 : Mat d)
        = (B * B - 1 + (3 * ε) • (1 : Mat d)) + Lfw K + η • (1 : Mat d) := by
      rw [eC]; module
    rw [e]; exact (hlo.add (Lfw_psd K)).add hone
  · have e : (3 * ε + η) • (1 : Mat d) - (Lfw (kraus B K) - 1)
        = ((3 * ε) • (1 : Mat d) - (B * B - 1)) + (η • (1 : Mat d) - Lfw K) := by
      rw [eC]; module
    rw [e]; exact hhi.add (h.eta₂ : (η • (1 : Mat d) - Lfw K).PosSemidef)

theorem rate_le (hd : 2 ≤ d) {X M : ℝ} (hM : 0 ≤ M) (h : X ≤ d * M) :
    (d : ℝ) * X / ((d : ℝ) ^ 2 - 1) ≤ 4 / 3 * M := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  rw [div_le_iff₀ hden]
  nlinarith [mul_nonneg hM (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 4), mul_le_mul_of_nonneg_left h
    (by linarith : (0 : ℝ) ≤ d)]

/-- `v ≤ (4/3)(3ε + η)²` (tex (eq:facts)) -/
theorem vRate_le (h : NF B K ε η) (hd : 2 ≤ d) (hε1 : ε ≤ 1) :
    vRate (kraus B K) ≤ 4 / 3 * (3 * ε + η) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := C_bounds h (by omega) hε1
  have h0 := re_trace_sq_le hlo hhi
  unfold vRate
  exact rate_le hd (sq_nonneg _) (by linarith)

/-- `v_* ≤ (4/3)(3ε + η)²` -/
theorem vStar_le (h : NF B K ε η) (hd : 2 ≤ d) (hε1 : ε ≤ 1) :
    vStar (kraus B K) ≤ 4 / 3 * (3 * ε + η) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := Cstar_bounds h (by omega) hε1
  have h0 := re_trace_sq_le hlo hhi
  unfold vStar
  exact rate_le hd (sq_nonneg _) (by linarith)

/-- `v_eff ≤ 2v + 16 ε η₁ + (8/3) η η₁` for `ε ≤ 2/5` (tex (eq:facts)) -/
theorem vEff_le (h : NF B K ε η) (hd : 2 ≤ d) (hε : ε ≤ 2 / 5) :
    vEff B ≤ 2 * vRate (kraus B K) + 16 * ε * eta1 K + 8 / 3 * η * eta1 K := by
  have h1 := abs_vRate_sub_vEff_le h hd (by linarith)
  rw [abs_le] at h1
  have h2 := vEff_nonneg h hd
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 / 5 - ε) h2]

/-- **Lemma 0(a), consequence**: `|v_eff − v| ≤ 50 (ε³ + εη + η²)` for `ε ≤ 2/5` -/
theorem abs_vEff_sub_vRate_le (h : NF B K ε η) (hd : 2 ≤ d) (hε : ε ≤ 2 / 5) :
    |vEff B - vRate (kraus B K)| ≤ 50 * (ε ^ 3 + ε * η + η ^ 2) := by
  have hd0 : 0 < d := by omega
  have hε0 := eps_nonneg h hd0
  have hε1 : ε ≤ 1 := by linarith
  have hη := eta_nonneg h hd0
  have he := eta1_nonneg K
  have hη1 := eta1_le h hd0
  have h1 := abs_vRate_sub_vEff_le h hd hε1
  have h2 := vEff_le h hd hε
  have h3 := vRate_le h hd hε1
  have h4 := vEff_nonneg h hd
  rw [abs_sub_comm]
  refine h1.trans ?_
  have p1 : ε * eta1 K ≤ ε * η := mul_le_mul_of_nonneg_left hη1 hε0
  have p2 : η * eta1 K ≤ η * η := mul_le_mul_of_nonneg_left hη1 hη
  have p3 : ε * (ε * eta1 K) ≤ ε * η := by nlinarith [mul_nonneg hε0 he]
  have p4 : ε * (η * eta1 K) ≤ η * η := by nlinarith [mul_nonneg hε0 (mul_nonneg hη he)]
  have p5 : ε * (3 * ε + η) ^ 2 ≤ 9 * ε ^ 3 + 6 * (ε * η) + η ^ 2 := by
    nlinarith [mul_nonneg hε0 hη, mul_nonneg (mul_nonneg hε0 hη) hη, mul_nonneg hε0 hε0,
      mul_nonneg (mul_nonneg hε0 hε0) hη, mul_nonneg hε0 (mul_nonneg hη (sub_nonneg.2 hε1)),
      mul_nonneg (mul_nonneg hη hη) (sub_nonneg.2 hε1)]
  have p6 : ε * vEff B ≤ ε * (2 * vRate (kraus B K) + 16 * ε * eta1 K + 8 / 3 * η * eta1 K) :=
    mul_le_mul_of_nonneg_left h2 hε0
  have p7 : ε * vRate (kraus B K) ≤ ε * (4 / 3 * (3 * ε + η) ^ 2) :=
    mul_le_mul_of_nonneg_left h3 hε0
  nlinarith [p1, p2, p3, p4, p5, p6, p7, mul_nonneg hε0 hη, pow_nonneg hε0 3, sq_nonneg η]

/-- `|v_* − v| ≤ 50 (ε³ + εη + η²)` (tex Remark "effect chain") -/
theorem abs_vStar_sub_vRate_le (h : NF B K ε η) (hd : 2 ≤ d) (hε1 : ε ≤ 1) :
    |vStar (kraus B K) - vRate (kraus B K)| ≤ 50 * (ε ^ 3 + ε * η + η ^ 2) := by
  have hd0 : 0 < d := by omega
  have hε0 := eps_nonneg h hd0
  have hη := eta_nonneg h hd0
  have he := eta1_nonneg K
  have hη1 := eta1_le h hd0
  have h1 := abs_vStar_sub_vB_le h hd hε1
  have h2 := abs_vRate_sub_vB_le h hd hε1
  have : |vStar (kraus B K) - vRate (kraus B K)|
      ≤ |vStar (kraus B K) - vB B| + |vRate (kraus B K) - vB B| := by
    calc _ = |(vStar (kraus B K) - vB B) - (vRate (kraus B K) - vB B)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have p1 : ε * eta1 K ≤ ε * η := mul_le_mul_of_nonneg_left hη1 hε0
  have p2 : η * eta1 K ≤ η * η := mul_le_mul_of_nonneg_left hη1 hη
  nlinarith [mul_nonneg hε0 hη, pow_nonneg hε0 3, sq_nonneg η]

/-- `|d tr(C C_*)/(d²−1) − v| ≤ 50 (ε³ + εη + η²)` -/
theorem abs_vMix_sub_vRate_le (h : NF B K ε η) (hd : 2 ≤ d) (hε1 : ε ≤ 1) :
    |vMix (kraus B K) - vRate (kraus B K)| ≤ 50 * (ε ^ 3 + ε * η + η ^ 2) := by
  have hd0 : 0 < d := by omega
  have hε0 := eps_nonneg h hd0
  have hη := eta_nonneg h hd0
  have he := eta1_nonneg K
  have hη1 := eta1_le h hd0
  have h1 := abs_vMix_sub_vB_le h hd hε1
  have h2 := abs_vRate_sub_vB_le h hd hε1
  have : |vMix (kraus B K) - vRate (kraus B K)|
      ≤ |vMix (kraus B K) - vB B| + |vRate (kraus B K) - vB B| := by
    calc _ = |(vMix (kraus B K) - vB B) - (vRate (kraus B K) - vB B)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have p1 : ε * eta1 K ≤ ε * η := mul_le_mul_of_nonneg_left hη1 hε0
  have p2 : η * eta1 K ≤ η * η := mul_le_mul_of_nonneg_left hη1 hη
  nlinarith [mul_nonneg hε0 hη, pow_nonneg hε0 3, sq_nonneg η]

/-- `(1/d) tr C_*² ≤ v + 50 (ε³ + εη + η²)` (tex (eq:facts), fourth item) -/
theorem trace_Cstar_sq_div_le (h : NF B K ε η) (hd : 2 ≤ d) (hε1 : ε ≤ 1) :
    ((Lfw (kraus B K) - 1) * (Lfw (kraus B K) - 1)).trace.re / d
      ≤ vRate (kraus B K) + 50 * (ε ^ 3 + ε * η + η ^ 2) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hX := NoisyStatement.trace_sq_sub_one_nonneg (Lfw (kraus B K))
    (NoisyStatement.Lfw_isHermitian _)
  have h1 := abs_vStar_sub_vRate_le h hd hε1
  rw [abs_le] at h1
  have e : vStar (kraus B K)
      = (d : ℝ) * ((Lfw (kraus B K) - 1) * (Lfw (kraus B K) - 1)).trace.re / ((d : ℝ) ^ 2 - 1) := rfl
  have : ((Lfw (kraus B K) - 1) * (Lfw (kraus B K) - 1)).trace.re / d ≤ vStar (kraus B K) := by
    rw [e, div_le_div_iff₀ (by linarith) hden]
    nlinarith [mul_nonneg hX (by linarith : (0 : ℝ) ≤ 1)]
  linarith [h1.2]

/-- `(ε + η)(v + γ) ≤ 25 (ε³ + εη + η²)` for `ε, η ≤ 1` (tex (eq:facts), fifth item) -/
theorem eps_eta_mul_le (h : NF B K ε η) (hd : 2 ≤ d) (hε1 : ε ≤ 1) (hη1 : η ≤ 1) :
    (ε + η) * (vRate (kraus B K) + gRate (kraus B K)) ≤ 25 * (ε ^ 3 + ε * η + η ^ 2) := by
  have hd0 : 0 < d := by omega
  have hε0 := eps_nonneg h hd0
  have hη := eta_nonneg h hd0
  have hv := vRate_le h hd hε1
  have hg := gRate_le_eta1 h hd0
  have hg0 := gRate_nonneg h hd
  have hη1' := eta1_le h hd0
  have hv0 := vRate_nonneg (kraus B K) hd
  have hε0η := mul_nonneg hε0 hη
  have hS : vRate (kraus B K) + gRate (kraus B K) ≤ 4 / 3 * (3 * ε + η) ^ 2 + η := by linarith
  calc (ε + η) * (vRate (kraus B K) + gRate (kraus B K))
      ≤ (ε + η) * (4 / 3 * (3 * ε + η) ^ 2 + η) := mul_le_mul_of_nonneg_left hS (by linarith)
    _ ≤ 25 * (ε ^ 3 + ε * η + η ^ 2) := by
      nlinarith [mul_nonneg hε0 hη, mul_nonneg (mul_nonneg hε0 hε0) hη,
        mul_nonneg (mul_nonneg hε0 hη) hη, mul_nonneg (mul_nonneg hη hη) hη,
        mul_nonneg hε0η (sub_nonneg.2 hε1), mul_nonneg (mul_nonneg hη hη) (sub_nonneg.2 hε1),
        mul_nonneg (mul_nonneg hη hη) (sub_nonneg.2 hη1), pow_nonneg hε0 3,
        mul_nonneg (mul_nonneg hε0 hη) (sub_nonneg.2 hη1)]

end NFlemmas

end NoisyA.Rates

#print axioms NoisyA.Rates.abs_vRate_sub_vB_le
#print axioms NoisyA.Rates.abs_vStar_sub_vB_le
#print axioms NoisyA.Rates.abs_vMix_sub_vB_le
#print axioms NoisyA.Rates.abs_vB_sub_vEff_le
#print axioms NoisyA.Rates.abs_vEff_sub_vRate_le
#print axioms NoisyA.Rates.abs_vStar_sub_vRate_le
#print axioms NoisyA.Rates.abs_vMix_sub_vRate_le
#print axioms NoisyA.Rates.sK_le
#print axioms NoisyA.Rates.gRate_le
#print axioms NoisyA.Rates.le_gRate
#print axioms NoisyA.Rates.abs_gEff_sub_gRate_le'
#print axioms NoisyA.Rates.abs_gPrime_sub_gRate_le
#print axioms NoisyA.Rates.abs_eta1_sub_gRate_le
#print axioms NoisyA.Rates.vRate_le
#print axioms NoisyA.Rates.vEff_le
#print axioms NoisyA.Rates.trace_Cstar_sq_div_le
#print axioms NoisyA.Rates.eps_eta_mul_le

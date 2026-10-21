import ExactEntropy.Rate3.Regroup
import ExactEntropy.Tools.PowerSumBounds
import ExactEntropy.Rate2.OneStep3
import RqcLean.Analysis.LogTaylor
import RqcLean.Spectral.PowerSums
import RqcLean.Haar.DiagMoments

/-!
# Rate note 3, eq. (6.1): the ratio lemmas with the sharp constants of the table (l. 252–266)

`t log θ_ν = tλ_ν + ε_ν`, `|ε_ν| ≤ x_mν_ν + (τ/d²)(A_ν q + B_ν)`, `Θ_ν = e^{tλ_ν}`:

| ν | `ν_ν` | `A_ν` | `B_ν` | Lean |
|---|---|---|---|---|
| (2) | `3.163ε²` | `2.137` | `2.021κ` | `theta2_sharp` (new) |
| (11) | `3.175ε²` | `2.173` | `2.86κ` | `theta11_sharp` (new) |
| (1) | `1.037ε²` | `1.002` | `0.008ε²` | `Rate.P3_theta` (proved) |

**Deviation (paper slip, harmless):** the note's table (and `assemble3.py`) has `3.162`, `2.136`, `2.02κ`, `2.172`;
the evaluated expressions of rate_note2 Lemma 5.2 at `d = 16`, `ε = 1/33` are `3.16206`, `2.13605`, `2.02007κ`,
`2.17208` (slightly larger). The Lean constants are rounded up; `formal_checks/assemble3_lean.py` recomputes all of §6–§9
with them (the only visible changes: `β` ε²-part `8.4257 → 8.426`, `ΔE[D̂ζ²]` ε²-part `9.946 → 9.947`; `b′ = 15.391`).

These are sharper than `Rate2.bulk2_theta`/`bulk11_theta` (`3.18ε²`, `(2.2q + 2.9κ)`), which are **not needed** for
`Main.main_eps2`. Proof: as `Rate2.bulk2_theta` from `Rate2.bulk2`/`bulk11` (l. rate_note2 503–507), keeping the
unrounded `ν_μ`, `A_μ/ζ_*`, `2Λ̄²κ(1+A_μq/(Λ̄d))²/ζ_*²`.
In the Lean proof (`th_core`) `A_μ = 2` (both `2|g₃|+|k₃|` and `2|g₃|+|k₁₁₁|+|l₃|` are `≤ 2qκ/d²` for `d ≥ 6`),
`Λ̄₂ = 1`, `Λ̄₁₁ = 19/16`, `1/ζ_m ≤ 1.001`: `ν ≤ 3.1622ε², 3.1744ε²`, `A ≤ 2.002`, `B ≤ 2.0192κ, 2.8440κ`.
-/

open Real

noncomputable section

namespace Rate3

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- scalar core of the sharp ratio lemmas: `θ = (ζ + λ + z)/ζ` with `|λ| ≤ Lκ/D`, `|z| ≤ 2qa + 3ε'N`
(`ε' ≤ 33ε²/32`), `a = κ/D²`, `N = κ(m−1)/d`; `log θ − λ = [log θ − (θ−1)] + λ(1−ζ)/ζ + z/ζ` -/
private theorem th_core {a N κ e q D L ζ lam z C1 C2 C3 : ℝ}
    (he0 : 0 ≤ e) (he : e ≤ 1 / 33) (hq0 : 0 ≤ q) (hqe : q ≤ e) (hD : 16 ≤ D)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1.004 * e ^ 2) (ha : a = κ / D ^ 2) (hN0 : 0 ≤ N) (hN : N ≤ κ)
    (hL0 : 0 ≤ L) (hL : L ≤ 2) (hlam : |lam| ≤ L * κ / D)
    (hζ4 : 0.99904 ≤ ζ) (hζ2 : ζ ≤ 1) (hζN : 1 - ζ ≤ 1.04 * N)
    (hz : |z| ≤ 2 * q * a + 3 * (33 / 32 * e ^ 2) * N)
    (hC1 : 1.001 * (3 * (33 / 32)) + L * 1.004 * 1.04 * 1.001 / 16
        + 1.002001 * 2 * (9 * (33 / 32) ^ 2 * (1 / 1089) * (1.004 / 1089)) ≤ C1)
    (hC2 : 2 * 1.001 ≤ C2) (hC3 : 1.002001 * 2 * (L + 1 / 264) ^ 2 ≤ C3) :
    0 < ζ + lam + z ∧
      |Real.log ((ζ + lam + z) / ζ) - lam| ≤ N * (C1 * e ^ 2) + a * (C2 * q + C3 * κ) := by
  have hζ0 : 0 < ζ := by linarith
  have hD0 : 0 < D := by linarith
  have he2 : e ^ 2 ≤ 1 / 1089 := by nlinarith
  have he20 : 0 ≤ e ^ 2 := sq_nonneg e
  have hκs : κ ≤ 1.004 / 1089 := by linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  -- κ/D and a
  obtain ⟨w, hw⟩ : ∃ w, w = κ / D := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hw16 : w ≤ κ / 16 := by rw [hw]; exact div_le_div_of_nonneg_left hκ0 (by norm_num) hD
  have haw : a = w * (1 / D) := by rw [ha, hw]; field_simp
  have hiD : 1 / D ≤ 1 / 16 := by rw [div_le_div_iff₀ hD0 (by norm_num)]; linarith
  have hiD0 : 0 ≤ 1 / D := by positivity
  have hq33 : q ≤ 1 / 33 := hqe.trans he
  have hqD : 2 * q * (1 / D) ≤ 1 / 264 := by
    have := mul_le_mul hq33 hiD hiD0 (by norm_num)
    linarith
  have hqD0 : 0 ≤ 2 * q * (1 / D) := by positivity
  -- the two pieces of the error: X = |λ| + 2qa, R = 3ε'N
  obtain ⟨X, hX⟩ : ∃ X, X = w * (L + 2 * q * (1 / D)) := ⟨_, rfl⟩
  have hlX : |lam| + 2 * q * a ≤ X := by
    rw [hX, haw]
    have : |lam| ≤ L * w := by rw [hw, mul_div_assoc']; exact hlam
    linarith
  obtain ⟨R, hR⟩ : ∃ R, R = 3 * (33 / 32 * e ^ 2) * N := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hXs : X ≤ 0.001 := by
    rw [hX]
    have := mul_le_mul hw16 (by linarith : L + 2 * q * (1 / D) ≤ 3) (by positivity) (by positivity)
    linarith
  have hRs : R ≤ 0.001 := by
    rw [hR]
    have := mul_le_mul he2 (hN.trans hκs) hN0 (by norm_num)
    linarith
  -- `1/ζ`
  obtain ⟨iz, hiz⟩ : ∃ iz, iz = 1 / ζ := ⟨_, rfl⟩
  have hizζ : ζ * iz = 1 := by rw [hiz]; field_simp
  have hiz1 : 1 ≤ iz := by rw [hiz, le_div_iff₀ hζ0]; linarith
  have hiz2 : iz ≤ 1.001 := by rw [hiz, div_le_iff₀ hζ0]; linarith
  have hlz : |lam + z| ≤ X + R := by
    refine (abs_add_le _ _).trans ?_
    have : |z| ≤ 2 * q * a + R := by rw [hR]; exact hz
    linarith
  obtain ⟨y, hy⟩ : ∃ y, y = (lam + z) * iz := ⟨_, rfl⟩
  have hys : |y| ≤ 1 / 2 := by
    rw [hy, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < iz)]
    have := mul_le_mul hlz hiz2 (by linarith) (by positivity)
    linarith
  have hpos : 0 < ζ + lam + z := by
    have h1 := (abs_le.1 hlz).1
    linarith
  refine ⟨hpos, ?_⟩
  have hθ : (ζ + lam + z) / ζ = 1 + y := by rw [hy, hiz]; field_simp; ring
  rw [hθ]
  have hsplit : Real.log (1 + y) - lam
      = (Real.log (1 + y) - y) + lam * (1 - ζ) * iz + z * iz := by
    rw [hy]; linear_combination lam * hizζ
  rw [hsplit]
  -- quadratic part
  have hr := Rqc.abs_log_one_add_sub_le_sq y (by linarith [(abs_le.1 hys).1])
  have hy2 : y ^ 2 ≤ 1.002001 * (X + R) ^ 2 := by
    rw [hy, mul_pow]
    have h1 : (lam + z) ^ 2 ≤ (X + R) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlz 2
    have h2 : iz ^ 2 ≤ 1.001 ^ 2 := pow_le_pow_left₀ (by linarith) hiz2 2
    have h3 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    have e1 : (1.001 : ℝ) ^ 2 = 1.002001 := by norm_num
    rw [e1] at h3
    linarith
  have hXR : (X + R) ^ 2 ≤ 2 * X ^ 2 + 2 * R ^ 2 := by
    have e : 2 * X ^ 2 + 2 * R ^ 2 - (X + R) ^ 2 = (X - R) ^ 2 := by ring
    linarith [sq_nonneg (X - R)]
  have hX2 : X ^ 2 ≤ a * κ * (L + 1 / 264) ^ 2 := by
    have e1 : X ^ 2 = a * κ * (L + 2 * q * (1 / D)) ^ 2 := by
      rw [hX, ha, hw]; field_simp
    rw [e1]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha0 hκ0)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hR2 : R ^ 2 ≤ N * e ^ 2 * (9 * (33 / 32) ^ 2 * (1 / 1089) * (1.004 / 1089)) := by
    have e1 : R ^ 2 = N * e ^ 2 * (9 * (33 / 32) ^ 2 * (e ^ 2 * N)) := by rw [hR]; ring
    rw [e1]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hN0 he20)
    have := mul_le_mul he2 (hN.trans hκs) hN0 (by norm_num)
    linarith
  -- linear parts
  have hl1 : |lam * (1 - ζ) * iz| ≤ N * e ^ 2 * (L * 1.004 * 1.04 * 1.001 / 16) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ζ),
      abs_of_pos (by linarith : (0 : ℝ) < iz)]
    have h1 : |lam| ≤ L * (1.004 * e ^ 2 / 16) := by
      refine hlam.trans ?_
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hL0
      rw [← hw]; linarith
    have h2 := mul_le_mul h1 hζN (by linarith) (by positivity)
    have h3 := mul_le_mul h2 hiz2 (by linarith) (by positivity)
    linarith
  have hl2 : |z * iz| ≤ 1.001 * (2 * q * a) + N * e ^ 2 * (1.001 * (3 * (33 / 32))) := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < iz)]
    have := mul_le_mul hz hiz2 (by linarith) (by positivity)
    linarith
  -- assemble
  have hNe : 0 ≤ N * e ^ 2 := mul_nonneg hN0 he20
  have k1 : N * e ^ 2 * (1.001 * (3 * (33 / 32)) + L * 1.004 * 1.04 * 1.001 / 16
        + 1.002001 * 2 * (9 * (33 / 32) ^ 2 * (1 / 1089) * (1.004 / 1089))) ≤ N * (C1 * e ^ 2) := by
    have := mul_le_mul_of_nonneg_left hC1 hNe
    linarith
  have k2 : a * (2 * 1.001 * q + 1.002001 * 2 * (L + 1 / 264) ^ 2 * κ) ≤ a * (C2 * q + C3 * κ) := by
    apply mul_le_mul_of_nonneg_left _ ha0
    have := mul_le_mul_of_nonneg_right hC2 hq0
    have := mul_le_mul_of_nonneg_right hC3 hκ0
    linarith
  have t1 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hr hl1)) hl2)
  refine t1.trans ?_
  linarith [hy2, hXR, hX2, hR2, k1, k2]

theorem theta2_sharp (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (t : ℕ) (m : ℕ) (hm : 3 ≤ m) (hmd : m ≤ d) :
    let κ := Rqc.PowerSums.κ d (Setting.stepC B)
    let τ := κ * t
    let ε := Rqc.PowerSums.ε (Setting.stepC B)
    let q := Rate2.qq (Setting.stepC B)
    0 < Rate2.Psi2 B m ∧ 0 < OneStep.zeta B m ∧
      |t * Real.log (Rate2.Psi2 B m / OneStep.zeta B m) - τ * ((d : ℝ) - 3) / (d : ℝ) ^ 2|
        ≤ xm d τ m * (3.163 * ε ^ 2) + τ / (d : ℝ) ^ 2 * (2.137 * q + 2.021 * κ) := by
  intro κ τ ε q
  clear hB
  set c := Setting.stepC B with hc
  have hε0 : 0 ≤ ε := norm_nonneg c
  have hε1 : ε < 1 := by linarith
  have hq0 : 0 ≤ q := div_nonneg (abs_nonneg _) hp2.le
  have hqe : q ≤ ε := by
    show |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2 ≤ ε
    rw [div_le_iff₀ hp2]; exact Rqc.PowerSums.abs_p3_le c
  have hκ0 : 0 ≤ κ := (Rqc.PowerSums.κ_pos (by omega) c hp2).le
  have hκ : κ ≤ 1.004 * ε ^ 2 := PowerSums.κ_le_eps hd c
  have he2 : ε ^ 2 ≤ 1 / 1089 := by nlinarith
  have hD : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  have hmd' : (m : ℝ) ≤ d := by exact_mod_cast hmd
  obtain ⟨hz1, hz2, hz3⟩ := Rate.zeta_bounds B htr (by omega) hε hp2 m (by omega) hmd
  have hN0 : 0 ≤ κ * ((m : ℝ) - 1) / d := by
    have : 0 ≤ (m : ℝ) - 1 := by linarith
    positivity
  have hN : κ * ((m : ℝ) - 1) / d ≤ κ := by
    rw [div_le_iff₀ hD0]; exact mul_le_mul_of_nonneg_left (by linarith) hκ0
  have hR : 3 * Rate2.epsP c * Rqc.DiagMoments.omg d c * ((m : ℝ) - 1)
      ≤ 3 * (33 / 32 * ε ^ 2) * (κ * ((m : ℝ) - 1) / d) := by
    have h1 : Rate2.epsP c ≤ 33 / 32 * ε ^ 2 := by
      show ε ^ 2 / (1 - ε) ≤ _
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have e1 : Rqc.DiagMoments.omg d c * ((m : ℝ) - 1) = κ * ((m : ℝ) - 1) / d := by
      show κ / d * _ = _; ring
    have := mul_le_mul_of_nonneg_right h1 hN0
    have e2 : 3 * Rate2.epsP c * Rqc.DiagMoments.omg d c * ((m : ℝ) - 1)
        = 3 * (Rate2.epsP c * (Rqc.DiagMoments.omg d c * ((m : ℝ) - 1))) := by ring
    rw [e2, e1]; linarith
  obtain ⟨hg, -, hk, hl, hk111⟩ := Rate2.abs_deg3_le (c := c) (by omega) hp2
  have hqκ : 0 ≤ q * κ := mul_nonneg hq0 hκ0
  have hb := Rate2.bulk2 B htr (by omega) hε hp2 m hm hmd
  set PP := Rate2.Psi2 B m
  set lam : ℝ := κ * ((d : ℝ) - 3) / (d : ℝ) ^ 2 with hlam_def
  have hlam : |lam| ≤ 1 * κ / d := by
    have hd3 : (0 : ℝ) ≤ (d : ℝ) - 3 := by linarith
    have hl0 : 0 ≤ lam := by rw [hlam_def]; positivity
    rw [abs_of_nonneg hl0]
    rw [hlam_def, div_le_div_iff₀ (by positivity) hD0]
    have : κ * ((d : ℝ) - 3) * d ≤ κ * d * d := by
      apply mul_le_mul_of_nonneg_right _ hD0.le
      exact mul_le_mul_of_nonneg_left (by linarith) hκ0
    nlinarith
  have hzb : |PP - OneStep.zeta B m - lam| ≤ 2 * q * (κ / (d : ℝ) ^ 2)
      + 3 * (33 / 32 * ε ^ 2) * (κ * ((m : ℝ) - 1) / d) := by
    refine hb.trans ?_
    have hA : 2 * |Rqc.DiagMoments.g3 d c| + |Rqc.DiagMoments.k3 d c| ≤ 2 * q * (κ / (d : ℝ) ^ 2) := by
      have e : 2 * (q * κ / ((d : ℝ) * ((d : ℝ) + 2))) + 2 * q * κ / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))
          = 2 * q * (κ / (d : ℝ) ^ 2) * (((d : ℝ) + 1) / ((d : ℝ) + 2)) := by
        field_simp
      have hf : ((d : ℝ) + 1) / ((d : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h2 : 0 ≤ 2 * q * (κ / (d : ℝ) ^ 2) := by positivity
      have := mul_le_mul_of_nonneg_left hf h2
      linarith
    linarith
  have e1 : (t : ℝ) * Real.log (PP / OneStep.zeta B m) - τ * ((d : ℝ) - 3) / (d : ℝ) ^ 2
      = t * (Real.log (PP / OneStep.zeta B m) - lam) := by
    rw [hlam_def]; show _ - κ * t * _ / _ = _; ring
  obtain ⟨h0, hcore⟩ := th_core (a := κ / (d : ℝ) ^ 2) (N := κ * ((m : ℝ) - 1) / d)
    (D := d) (L := 1) (ζ := OneStep.zeta B m) (lam := lam) (z := PP - OneStep.zeta B m - lam)
    (C1 := 3.163) (C2 := 2.137) (C3 := 2.021) hε0 hε hq0 hqe hD hκ0 hκ rfl hN0 hN (by norm_num) (by norm_num)
    hlam (by linarith) hz2
    (by linarith [show 1.04 * κ * ((m : ℝ) - 1) / d = 1.04 * (κ * ((m : ℝ) - 1) / d) by ring])
    hzb (by norm_num) (by norm_num) (by norm_num)
  have e0 : OneStep.zeta B m + lam + (PP - OneStep.zeta B m - lam) = PP := by ring
  rw [e0] at h0 hcore
  refine ⟨h0, by linarith, ?_⟩
  have hτ : τ = κ * t := rfl
  have e2 : xm d τ m * (3.163 * ε ^ 2) + τ / (d : ℝ) ^ 2 * (2.137 * q + 2.021 * κ)
      = t * (κ * ((m : ℝ) - 1) / d * (3.163 * ε ^ 2) + κ / (d : ℝ) ^ 2 * (2.137 * q + 2.021 * κ)) := by
    rw [xm, hτ]; ring
  rw [e1, e2, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg t)

theorem theta11_sharp (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (t : ℕ) (m : ℕ) (hm : 4 ≤ m) (hmd : m ≤ d) :
    let κ := Rqc.PowerSums.κ d (Setting.stepC B)
    let τ := κ * t
    let ε := Rqc.PowerSums.ε (Setting.stepC B)
    let q := Rate2.qq (Setting.stepC B)
    0 < Rate2.Psi11 B m ∧ 0 < OneStep.zeta B m ∧
      |t * Real.log (Rate2.Psi11 B m / OneStep.zeta B m) + τ * ((d : ℝ) + 3) / (d : ℝ) ^ 2|
        ≤ xm d τ m * (3.175 * ε ^ 2) + τ / (d : ℝ) ^ 2 * (2.173 * q + 2.86 * κ) := by
  intro κ τ ε q
  clear hB
  set c := Setting.stepC B with hc
  have hε0 : 0 ≤ ε := norm_nonneg c
  have hε1 : ε < 1 := by linarith
  have hq0 : 0 ≤ q := div_nonneg (abs_nonneg _) hp2.le
  have hqe : q ≤ ε := by
    show |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2 ≤ ε
    rw [div_le_iff₀ hp2]; exact Rqc.PowerSums.abs_p3_le c
  have hκ0 : 0 ≤ κ := (Rqc.PowerSums.κ_pos (by omega) c hp2).le
  have hκ : κ ≤ 1.004 * ε ^ 2 := PowerSums.κ_le_eps hd c
  have he2 : ε ^ 2 ≤ 1 / 1089 := by nlinarith
  have hD : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  have hmd' : (m : ℝ) ≤ d := by exact_mod_cast hmd
  obtain ⟨hz1, hz2, hz3⟩ := Rate.zeta_bounds B htr (by omega) hε hp2 m (by omega) hmd
  have hN0 : 0 ≤ κ * ((m : ℝ) - 1) / d := by
    have : 0 ≤ (m : ℝ) - 1 := by linarith
    positivity
  have hN : κ * ((m : ℝ) - 1) / d ≤ κ := by
    rw [div_le_iff₀ hD0]; exact mul_le_mul_of_nonneg_left (by linarith) hκ0
  have hR : 3 * Rate2.epsP c * Rqc.DiagMoments.omg d c * ((m : ℝ) - 1)
      ≤ 3 * (33 / 32 * ε ^ 2) * (κ * ((m : ℝ) - 1) / d) := by
    have h1 : Rate2.epsP c ≤ 33 / 32 * ε ^ 2 := by
      show ε ^ 2 / (1 - ε) ≤ _
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have e1 : Rqc.DiagMoments.omg d c * ((m : ℝ) - 1) = κ * ((m : ℝ) - 1) / d := by
      show κ / d * _ = _; ring
    have := mul_le_mul_of_nonneg_right h1 hN0
    have e2 : 3 * Rate2.epsP c * Rqc.DiagMoments.omg d c * ((m : ℝ) - 1)
        = 3 * (Rate2.epsP c * (Rqc.DiagMoments.omg d c * ((m : ℝ) - 1))) := by ring
    rw [e2, e1]; linarith
  obtain ⟨hg, -, hk, hl, hk111⟩ := Rate2.abs_deg3_le (c := c) (by omega) hp2
  have hqκ : 0 ≤ q * κ := mul_nonneg hq0 hκ0
  have hb := Rate2.bulk11 B htr (by omega) hε hp2 m hm hmd
  set PP := Rate2.Psi11 B m
  set lam : ℝ := -(κ * ((d : ℝ) + 3) / (d : ℝ) ^ 2) with hlam_def
  have hlam : |lam| ≤ 19 / 16 * κ / d := by
    rw [hlam_def, abs_neg, abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity) hD0]
    have : κ * ((d : ℝ) + 3) * d ≤ 19 / 16 * κ * d * d := by
      have : κ * ((d : ℝ) + 3) ≤ 19 / 16 * κ * d := by nlinarith
      exact mul_le_mul_of_nonneg_right this hD0.le
    nlinarith
  have hzb : |PP - OneStep.zeta B m - lam| ≤ 2 * q * (κ / (d : ℝ) ^ 2)
      + 3 * (33 / 32 * ε ^ 2) * (κ * ((m : ℝ) - 1) / d) := by
    have hb' : |PP - OneStep.zeta B m - lam| ≤ 2 * |Rqc.DiagMoments.g3 d c| + |Rqc.DiagMoments.k111 d c| + |Rqc.DiagMoments.l3 d c|
        + 3 * Rate2.epsP c * Rqc.DiagMoments.omg d c * ((m : ℝ) - 1) := by
      rw [hlam_def, sub_neg_eq_add]; exact hb
    refine hb'.trans ?_
    have hA : 2 * |Rqc.DiagMoments.g3 d c| + |Rqc.DiagMoments.k111 d c| + |Rqc.DiagMoments.l3 d c| ≤ 2 * q * (κ / (d : ℝ) ^ 2) := by
      have h2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
      have e : 2 * (q * κ / ((d : ℝ) * ((d : ℝ) + 2)))
            + 4 * q * κ / ((d : ℝ) ^ 2 * ((d : ℝ) + 2) * ((d : ℝ) - 2))
            + 2 * q * κ / ((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) - 2))
          = 2 * q * (κ / (d : ℝ) ^ 2)
            * ((2 * (d : ℝ) ^ 2 - 2 * d + 4) / (2 * (((d : ℝ) + 2) * ((d : ℝ) - 2)))) := by
        field_simp; ring
      have hf : (2 * (d : ℝ) ^ 2 - 2 * d + 4) / (2 * (((d : ℝ) + 2) * ((d : ℝ) - 2))) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have h2' : 0 ≤ 2 * q * (κ / (d : ℝ) ^ 2) := by positivity
      have := mul_le_mul_of_nonneg_left hf h2'
      linarith
    linarith
  have e1 : (t : ℝ) * Real.log (PP / OneStep.zeta B m) + τ * ((d : ℝ) + 3) / (d : ℝ) ^ 2
      = t * (Real.log (PP / OneStep.zeta B m) - lam) := by
    rw [hlam_def]; show _ + κ * t * _ / _ = _; ring
  obtain ⟨h0, hcore⟩ := th_core (a := κ / (d : ℝ) ^ 2) (N := κ * ((m : ℝ) - 1) / d)
    (D := d) (L := 19 / 16) (ζ := OneStep.zeta B m) (lam := lam) (z := PP - OneStep.zeta B m - lam)
    (C1 := 3.175) (C2 := 2.173) (C3 := 2.86) hε0 hε hq0 hqe hD hκ0 hκ rfl hN0 hN (by norm_num) (by norm_num)
    hlam (by linarith) hz2
    (by linarith [show 1.04 * κ * ((m : ℝ) - 1) / d = 1.04 * (κ * ((m : ℝ) - 1) / d) by ring])
    hzb (by norm_num) (by norm_num) (by norm_num)
  have e0 : OneStep.zeta B m + lam + (PP - OneStep.zeta B m - lam) = PP := by ring
  rw [e0] at h0 hcore
  refine ⟨h0, by linarith, ?_⟩
  have hτ : τ = κ * t := rfl
  have e2 : xm d τ m * (3.175 * ε ^ 2) + τ / (d : ℝ) ^ 2 * (2.173 * q + 2.86 * κ)
      = t * (κ * ((m : ℝ) - 1) / d * (3.175 * ε ^ 2) + κ / (d : ℝ) ^ 2 * (2.173 * q + 2.86 * κ)) := by
    rw [xm, hτ]; ring
  rw [e1, e2, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg t)

end Rate3

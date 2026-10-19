import ExactEntropy.Fluct.Process

/-!
# Rate note §2: the log-ratio bound (`lem:LA2`)

`G = D̂/Z`, `Λ₀ = −(t/d) log det A`, `𝒜 = {Z < 1/2}`.

* `abs_log_eig_le`, `abs_G_le`, `abs_G_le_of_small` (`lem:LA2`): `|log λ_i(X_t)| ≤ 2dZ + dΛ₀` surely,
  hence `|G| ≤ 2dZ + dΛ₀` and `|G| ≤ d(1 + Λ₀)` on `𝒜` (`Fluct.sum_log_eig`, `(log λ)₊ ≤ λ`).
-/

open MeasureTheory ProbabilityTheory Matrix Real

noncomputable section

namespace Rate

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-! ## Lemma LA2 -/

/-- **Lemma LA2**: `|log λ_i(X_t)| ≤ 2dZ + dΛ₀` surely (`Σ log λ = −dΛ₀`, `(log λ)₊ ≤ λ`) -/
theorem abs_log_eig_le (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → HaarTwirl.UG d)
    (i : Fin d) :
    |Real.log (Fluct.eig B t U i)|
      ≤ 2 * d * Walk.Z B t U + d * -((t : ℝ) / d * Real.log (Setting.stepMat B).det.re) := by
  have hpos := fun j => Fluct.eig_pos B hB t U j
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hlog_le : ∀ j, Real.log (Fluct.eig B t U j) ≤ Fluct.eig B t U j := fun j => by
    have h1 := Real.log_le_sub_one_of_pos (hpos j)
    linarith
  have hterm_nonneg : ∀ j, 0 ≤ 2 * Fluct.eig B t U j - Real.log (Fluct.eig B t U j) := fun j => by
    have h1 := hlog_le j
    have h2 := (hpos j).le
    linarith
  have hterm_bound : ∀ j, |Real.log (Fluct.eig B t U j)|
      ≤ 2 * Fluct.eig B t U j - Real.log (Fluct.eig B t U j) := fun j => by
    rw [abs_le]
    exact ⟨by linarith [(hpos j).le], by linarith [hlog_le j]⟩
  have hsum_le : |Real.log (Fluct.eig B t U i)|
      ≤ ∑ j, (2 * Fluct.eig B t U j - Real.log (Fluct.eig B t U j)) :=
    (hterm_bound i).trans (Finset.single_le_sum (fun j _ => hterm_nonneg j) (Finset.mem_univ i))
  have hZsum : (∑ j, Fluct.eig B t U j) = (d : ℝ) * Walk.Z B t U := by
    rw [Fluct.Z_eq]; field_simp
  have hsum_eq : ∑ j, (2 * Fluct.eig B t U j - Real.log (Fluct.eig B t U j))
      = 2 * d * Walk.Z B t U + d * -((t : ℝ) / d * Real.log (Setting.stepMat B).det.re) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hZsum, Fluct.sum_log_eig B hB t U]
    have hcast : (d : ℝ) * -((t : ℝ) / d * Real.log (Setting.stepMat B).det.re)
        = -((t : ℝ) * Real.log (Setting.stepMat B).det.re) := by
      field_simp
    linarith [hcast]
  rw [← hsum_eq]
  exact hsum_le

/-- `|G| = |D̂/Z| ≤ 2dZ + dΛ₀` (`G` is a `ρ_t`-weighted mean of the `log λ_i`) -/
theorem abs_G_le (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → HaarTwirl.UG d) :
    |Walk.Dhat B t U / Walk.Z B t U|
      ≤ 2 * d * Walk.Z B t U + d * -((t : ℝ) / d * Real.log (Setting.stepMat B).det.re) := by
  set M : ℝ := 2 * d * Walk.Z B t U + d * -((t : ℝ) / d * Real.log (Setting.stepMat B).det.re)
    with hMdef
  have hpos := fun j => Fluct.eig_pos B hB t U j
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsum_pos : 0 < ∑ j, Fluct.eig B t U j := Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
  have hsum_ne : (∑ j, Fluct.eig B t U j) ≠ 0 := hsum_pos.ne'
  have hDG : Walk.Dhat B t U / Walk.Z B t U
      = (∑ j, Fluct.eig B t U j * Real.log (Fluct.eig B t U j)) / (∑ j, Fluct.eig B t U j) := by
    rw [Fluct.Dhat_eq, Fluct.Z_eq]
    field_simp
  have habs_sum_le : |∑ j, Fluct.eig B t U j * Real.log (Fluct.eig B t U j)|
      ≤ ∑ j, Fluct.eig B t U j * M := by
    calc |∑ j, Fluct.eig B t U j * Real.log (Fluct.eig B t U j)|
        ≤ ∑ j, |Fluct.eig B t U j * Real.log (Fluct.eig B t U j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, Fluct.eig B t U j * |Real.log (Fluct.eig B t U j)| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_pos (hpos j)]
      _ ≤ ∑ j, Fluct.eig B t U j * M :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (abs_log_eig_le B hd hB t U j) (hpos j).le
  rw [hDG, abs_div, abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
  calc |∑ j, Fluct.eig B t U j * Real.log (Fluct.eig B t U j)|
      ≤ ∑ j, Fluct.eig B t U j * M := habs_sum_le
    _ = M * ∑ j, Fluct.eig B t U j := by rw [← Finset.sum_mul, mul_comm]

/-- **Lemma LA2**: on `𝒜 = {Z < 1/2}`, `|G| ≤ d(1 + Λ₀)` -/
theorem abs_G_le_of_small (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → HaarTwirl.UG d)
    (hZ : Walk.Z B t U < 1 / 2) :
    |Walk.Dhat B t U / Walk.Z B t U|
      ≤ d * (1 + -((t : ℝ) / d * Real.log (Setting.stepMat B).det.re)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := abs_G_le B hd hB t U
  nlinarith [h, mul_lt_mul_of_pos_left hZ hd0]

end Rate

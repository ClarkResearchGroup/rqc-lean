import ExactEntropy.Fluct.Process
import ExactEntropy.MeanVsD.Process
import ExactEntropy.CleanFromExplicit
import ExactEntropy.CChannel.Zeta4Proof
import RqcLean.Spectral.HarishChandra.Assembly
import RqcLean.Spectral.Labels
import RqcLean.Spectral.PowerSums
import RqcLean.Spectral.Psi

/-!
# §7 Theorems 1 and 2 (blueprint `thm:explicit`, `thm:clean`)

The monitored process: `U₁,…,U_t` i.i.d. Haar on `U(d)` (`Walk.P t`), `W_t = U_t B ⋯ U₁ B`, `X_t = W_tᴴ W_t`
(`Walk.X`), `S_t` the von Neumann entropy of `X_t / tr X_t` (`Fluct.S`). One-step matrix `A = Bᴴ B`
(`Setting.stepMat`, same spectrum as `B Bᴴ`) with `tr A = d`; `c` = eigenvalues of `A − I` (`Setting.stepC`),
`ε = ‖c‖∞`, `p_j = Σ c_i^j`, `κ = d p₂/(d²−1)`, `τ = κ t`, `q = |p₃|/p₂`.

No classical inputs are assumed: Harish-Chandra's formula is `Rqc.HC.harishChandra` (ExactEntropy/HC/, proved by the
Gelfand–Tsetlin/Dixon–Anderson induction) and AX5 is `CChannel.zeta4Facts` (CChannel/Zeta4Proof.lean).

`D` is `EulerMaclaurin.D τ = −∫₀¹ (e^{−τu} − 1)/u du − 1 + (1 − e^{−τ})/τ` (equal to the paper's
`γ + log τ + E₁(τ) − 1 + (1 − e^{−τ})/τ` for τ > 0: `DClosedForm.D_eq`).
-/

open MeasureTheory Real Setting

namespace Main

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `η/(1−η) ≤ η + 1.1 η²` for `η ≤ 1/11` (copy of `MainTheorem.MainTheorem_frac_le`). -/
theorem Main_frac_le (η : ℝ) (h : η ≤ 1 / 11) : η / (1 - η) ≤ η + 1.1 * η ^ 2 := by
  have h1 : 0 < 1 - η := by linarith
  rw [div_le_iff₀ h1]
  nlinarith [mul_nonneg (sq_nonneg η) (by linarith : (0:ℝ) ≤ 0.1 - 1.1 * η)]

theorem Main_δD (τ : ℝ) : EulerMaclaurin.δD τ = CleanFromExplicit.deltaD τ := by
  unfold EulerMaclaurin.δD CleanFromExplicit.deltaD; rfl

theorem Main_K (τ : ℝ) : EulerMaclaurin.K τ = CleanFromExplicit.Kem τ := by
  unfold EulerMaclaurin.K CleanFromExplicit.Kem; ring

/-- **Theorem 2** (explicit form). -/
theorem main_explicit
    (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2)
    (t : ℕ) (ht : 1 ≤ t) (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let κ := Rqc.PowerSums.κ d (stepC B)
    let τ := κ * t
    let q := |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2
    let cc := CleanFromExplicit.cPivot ε κ (ε + ε ^ 2 / (1 - ε))
    |∫ U, Fluct.S B t U ∂(Walk.P t) - (log d - EulerMaclaurin.D τ)|
      ≤ CleanFromExplicit.RHSp d τ ε q cc := by
  dsimp only
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hε0 : 0 ≤ Rqc.PowerSums.ε (stepC B) := Rqc.PowerSums.eps_nonneg _
  have hκ0 : 0 ≤ Rqc.PowerSums.κ d (stepC B) := (Rqc.PowerSums.κ_pos (by omega) _ hp2).le
  have hτ0 : 0 ≤ Rqc.PowerSums.κ d (stepC B) * (t : ℝ) := mul_nonneg hκ0 (Nat.cast_nonneg t)
  have h1 := Fluct.core_simple B (Rqc.HC.harishChandra d) (CChannel.zeta4Facts d) hd hB htr hε t hτd
  have h2 := MeanVsD.mean_vs_D B (Rqc.HC.harishChandra d) hB htr hd hε hp2 t ht
  simp only at h1 h2
  rw [Main_δD, Main_K] at h2
  set ε := Rqc.PowerSums.ε (stepC B) with hεdef
  set κ := Rqc.PowerSums.κ d (stepC B) with hκdef
  set τ := κ * (t : ℝ) with hτdef
  set q := |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2 with hqdef
  set cc := CleanFromExplicit.cPivot ε κ (ε + ε ^ 2 / (1 - ε)) with hccdef
  have hq : q ≤ ε := (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le _)
  have hρ0 : 0 ≤ ε + ε ^ 2 / (1 - ε) := add_nonneg hε0 (div_nonneg (sq_nonneg _) (by linarith))
  have hcc : cc ≤ 2.1 * ε ^ 2 :=
    CleanFromExplicit.cPivot_le _ _ _ hε0 hε hκ0 (Rqc.PowerSums.κ_le_eps hd _) hρ0 le_rfl
  have he2 : ε ^ 2 ≤ (1 / 33) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have hsmall : q + cc ≤ 1 / 11 := by nlinarith
  have h3 := Main_frac_le _ hsmall
  have h4 := CChannel.ρ₁P_term (d := d) (by omega) (stepC B) hε hp2 hτ0
  rw [← hεdef] at h4
  unfold CleanFromExplicit.RHSp CleanFromExplicit.RHS
  set ES := ∫ U, Fluct.S B t U ∂(Walk.P t) with hES
  set ED := ∫ U, Walk.Dhat B t U ∂(Walk.P t) with hED
  have htri := abs_sub (ES - (log d - ED)) (ED - EulerMaclaurin.D τ)
  have heq : ES - (log d - EulerMaclaurin.D τ) = (ES - (log d - ED)) - (ED - EulerMaclaurin.D τ) := by
    ring
  rw [heq]
  linarith

/-- **Theorem 2**, unconditional explicit form (eq:main). -/
theorem main_explicit_full (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t) :
    let c := stepC B
    let τ := Rqc.PowerSums.κ d c * t
    let ηbar := ⨆ m : Finset.Icc 2 d, CChannel.ρmP d m c + Rqc.PowerSums.κ d c * (1 + CChannel.ρmP d m c) ^ 2
    let Λ0 := -((t : ℝ) / d * Real.log (stepMat B).det.re)
    |∫ U, Fluct.S B t U ∂(Walk.P t) - (log d - EulerMaclaurin.D τ)|
      ≤ |EulerMaclaurin.δD τ| / (d : ℝ) ^ 2 + EulerMaclaurin.K τ / (d : ℝ) ^ 4 + ηbar / (1 - ηbar)
        + τ * ((d : ℝ) - 1) * CChannel.ρ₁P d c / (2 * (d : ℝ) ^ 2)
        + 2 * √(FluctSimple.Vb d τ) * (√(FluctSimple.Mb d τ (Rqc.PowerSums.ε c)) + Real.exp (-1))
        + (5 + 4 * Λ0 + 4 * FluctSimple.LA d Λ0) * FluctSimple.Vb d τ := by
  dsimp only
  have hd2 : 2 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hε0 : 0 ≤ Rqc.PowerSums.ε (stepC B) := Rqc.PowerSums.eps_nonneg _
  have hκ0 : 0 ≤ Rqc.PowerSums.κ d (stepC B) := (Rqc.PowerSums.κ_pos (by omega) _ hp2).le
  have hτ0 : 0 ≤ Rqc.PowerSums.κ d (stepC B) * (t : ℝ) := mul_nonneg hκ0 (Nat.cast_nonneg t)
  -- `η̄` : per-`m` bound and its consequence `η̄ ≤ q + cPivot(...) ≤ 1/11 < 1`
  have hq : |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2 ≤ Rqc.PowerSums.ε (stepC B) :=
    (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le _)
  have hρ0 : 0 ≤ Rqc.PowerSums.ε (stepC B) + Rqc.PowerSums.ε (stepC B) ^ 2 / (1 - Rqc.PowerSums.ε (stepC B)) :=
    add_nonneg hε0 (div_nonneg (sq_nonneg _) (by linarith))
  have hcc : CleanFromExplicit.cPivot (Rqc.PowerSums.ε (stepC B)) (Rqc.PowerSums.κ d (stepC B))
      (Rqc.PowerSums.ε (stepC B) + Rqc.PowerSums.ε (stepC B) ^ 2 / (1 - Rqc.PowerSums.ε (stepC B)))
      ≤ 2.1 * Rqc.PowerSums.ε (stepC B) ^ 2 :=
    CleanFromExplicit.cPivot_le _ _ _ hε0 hε hκ0 (Rqc.PowerSums.κ_le_eps hd _) hρ0 le_rfl
  have he2 : Rqc.PowerSums.ε (stepC B) ^ 2 ≤ (1 / 33) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have hsmall : |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2
      + CleanFromExplicit.cPivot (Rqc.PowerSums.ε (stepC B)) (Rqc.PowerSums.κ d (stepC B))
          (Rqc.PowerSums.ε (stepC B) + Rqc.PowerSums.ε (stepC B) ^ 2 / (1 - Rqc.PowerSums.ε (stepC B)))
      ≤ 1 / 11 := by nlinarith
  have hηb_sup : ∀ m : ℕ, 2 ≤ m → m ≤ d →
      CChannel.ρmP d m (stepC B) + Rqc.PowerSums.κ d (stepC B) * (1 + CChannel.ρmP d m (stepC B)) ^ 2
        ≤ ⨆ m : Finset.Icc 2 d, CChannel.ρmP d m (stepC B)
            + Rqc.PowerSums.κ d (stepC B) * (1 + CChannel.ρmP d m (stepC B)) ^ 2 := by
    intro m hm2 hmd
    exact le_ciSup (Finite.bddAbove_range
        (fun m : Finset.Icc 2 d => CChannel.ρmP d (m : ℕ) (stepC B)
          + Rqc.PowerSums.κ d (stepC B) * (1 + CChannel.ρmP d (m : ℕ) (stepC B)) ^ 2))
      (⟨m, Finset.mem_Icc.mpr ⟨hm2, hmd⟩⟩ : Finset.Icc 2 d)
  have hne : Nonempty (Finset.Icc 2 d : Finset ℕ) :=
    ⟨⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, hd2⟩⟩⟩
  have hηbar_le : (⨆ m : Finset.Icc 2 d, CChannel.ρmP d m (stepC B)
        + Rqc.PowerSums.κ d (stepC B) * (1 + CChannel.ρmP d m (stepC B)) ^ 2)
      ≤ |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2
        + CleanFromExplicit.cPivot (Rqc.PowerSums.ε (stepC B)) (Rqc.PowerSums.κ d (stepC B))
            (Rqc.PowerSums.ε (stepC B) + Rqc.PowerSums.ε (stepC B) ^ 2 / (1 - Rqc.PowerSums.ε (stepC B))) :=
    ciSup_le fun m => MeanVsD.ηb_le hd3 (stepC B) hε hp2 (m : ℕ)
      (Finset.mem_Icc.mp m.2).1 (Finset.mem_Icc.mp m.2).2
  have hηbar1 : (⨆ m : Finset.Icc 2 d, CChannel.ρmP d m (stepC B)
        + Rqc.PowerSums.κ d (stepC B) * (1 + CChannel.ρmP d m (stepC B)) ^ 2) < 1 := by linarith
  -- mean-vs-`D` part (Proposition 4, general `η̄`)
  have h2 := MeanVsD.mean_vs_D_gen B (Rqc.HC.harishChandra d) hB htr hd3 hε hp2 t ht
    (⨆ m : Finset.Icc 2 d, CChannel.ρmP d m (stepC B)
        + Rqc.PowerSums.κ d (stepC B) * (1 + CChannel.ρmP d m (stepC B)) ^ 2) hηb_sup hηbar1
  -- fluctuation part (Proposition fluct, general `V`, `ℳ`, monotonized to `Vb`, `Mb`, `LA`)
  have hcore := Fluct.core B (Rqc.HC.harishChandra d) hd2 hB htr t _
    (Fluct.Em2sq_le_process B (Rqc.HC.harishChandra d) (CChannel.zeta4Facts d) (by omega) hB htr hε t)
  simp only at hcore
  set V : ℝ := ((d : ℝ) + 1) / (2 * d) * Rqc.Spectral.psi (Rqc.partLabel d [2]) (stepMat B) ^ t
      + ((d : ℝ) - 1) / (2 * d) * Rqc.Spectral.psi (Rqc.partLabel d [1, 1]) (stepMat B) ^ t - 1
    with hVdef
  set Λ0 : ℝ := -((t : ℝ) / d * Real.log (stepMat B).det.re) with hΛ0def
  set L : ℝ := (d : ℝ) * Λ0 + ((d : ℝ) - 1) * Real.log ((d : ℝ) / 2) with hLdef
  have hΛ0nn : 0 ≤ Λ0 := by rw [hΛ0def]; exact Fluct.Λ0_nonneg B (by omega) hB htr t
  have hlogd2 : 0 ≤ Real.log ((d : ℝ) / 2) := Real.log_nonneg (by linarith)
  have hL0 : 0 ≤ L := by
    rw [hLdef]
    have h1 : 0 ≤ (d : ℝ) * Λ0 := mul_nonneg hd0.le hΛ0nn
    have h2' : 0 ≤ ((d : ℝ) - 1) * Real.log ((d : ℝ) / 2) := mul_nonneg (by linarith) hlogd2
    linarith
  have hcoef0 : 0 ≤ 5 + 4 * Λ0 + 4 * L := by linarith
  have hLeq : L = FluctSimple.LA d Λ0 := by rw [hLdef]; rfl
  have hV : V ≤ FluctSimple.Vb d (Rqc.PowerSums.κ d (stepC B) * t) := by
    rw [hVdef]
    exact Fluct.varZ_le B (Rqc.HC.harishChandra d) hd2 hB htr (hε.trans (by norm_num)) t
  have hsV : √V ≤ √(FluctSimple.Vb d (Rqc.PowerSums.κ d (stepC B) * t)) := Real.sqrt_le_sqrt hV
  have hsqM0 : 0 ≤ √(FluctSimple.Mb d (Rqc.PowerSums.κ d (stepC B) * t) (Rqc.PowerSums.ε (stepC B)))
      + Real.exp (-1) := add_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have htermA : 2 * √V * (√(FluctSimple.Mb d (Rqc.PowerSums.κ d (stepC B) * t) (Rqc.PowerSums.ε (stepC B)))
        + Real.exp (-1))
      ≤ 2 * √(FluctSimple.Vb d (Rqc.PowerSums.κ d (stepC B) * t))
          * (√(FluctSimple.Mb d (Rqc.PowerSums.κ d (stepC B) * t) (Rqc.PowerSums.ε (stepC B)))
              + Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsV (by norm_num)) hsqM0
  have htermB : (5 + 4 * Λ0 + 4 * L) * V
      ≤ (5 + 4 * Λ0 + 4 * FluctSimple.LA d Λ0) * FluctSimple.Vb d (Rqc.PowerSums.κ d (stepC B) * t) := by
    rw [hLeq] at hcoef0
    exact mul_le_mul_of_nonneg_left hV hcoef0
  have hfluct := hcore.trans (add_le_add htermA htermB)
  -- combine
  set ES := ∫ U, Fluct.S B t U ∂(Walk.P t) with hES
  set ED := ∫ U, Walk.Dhat B t U ∂(Walk.P t) with hED
  have htri := abs_sub (ES - (log d - ED)) (ED - EulerMaclaurin.D (Rqc.PowerSums.κ d (stepC B) * t))
  have heq : ES - (log d - EulerMaclaurin.D (Rqc.PowerSums.κ d (stepC B) * t))
      = (ES - (log d - ED)) - (ED - EulerMaclaurin.D (Rqc.PowerSums.κ d (stepC B) * t)) := by ring
  rw [heq]
  linarith [hfluct, h2, htri]

/-- **Theorem 1**. -/
theorem main_clean
    (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2)
    (t : ℕ) (ht : 1 ≤ t) (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    |∫ U, Fluct.S B t U ∂(Walk.P t) - (log d - EulerMaclaurin.D τ)|
      ≤ |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2 + 3.4 * ε ^ 2 + (1 + τ) ^ 3 * log d / d := by
  intro ε τ
  set c := stepC B with hcdef
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hε0 : 0 ≤ ε := Rqc.PowerSums.eps_nonneg c
  have hκ0 : 0 ≤ Rqc.PowerSums.κ d c := (Rqc.PowerSums.κ_pos (by omega) c hp2).le
  have hτ0 : 0 ≤ τ := mul_nonneg hκ0 (Nat.cast_nonneg t)
  have hq0 : 0 ≤ |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2 := div_nonneg (abs_nonneg _) hp2.le
  have hq : |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2 ≤ ε :=
    (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le c)
  have hρ0 : 0 ≤ ε + ε ^ 2 / (1 - ε) := add_nonneg hε0 (div_nonneg (sq_nonneg _) (by linarith))
  have hcc := CleanFromExplicit.cPivot_le _ _ _ hε0 hε hκ0 (Rqc.PowerSums.κ_le_eps hd c) hρ0 le_rfl
  have hcc0 : 0 ≤ CleanFromExplicit.cPivot ε (Rqc.PowerSums.κ d c) (ε + ε ^ 2 / (1 - ε)) := by
    unfold CleanFromExplicit.cPivot
    have : 0 < 1 - ε := by linarith
    positivity
  have hE := main_explicit B hB htr hd hε hp2 t ht hτd
  exact CleanFromExplicit.clean_pivot _ _ ε _ _ _ hdR hτ0 hτd hε0 hε hq0 hq hcc0 hcc hE

end Main

#print axioms Main.main_explicit
#print axioms Main.main_explicit_full
#print axioms Main.main_clean

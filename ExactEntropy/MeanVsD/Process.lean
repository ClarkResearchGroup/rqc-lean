import ExactEntropy.OneStep.Rel
import ExactEntropy.Brownian.Model
import ExactEntropy.MeanChannel
import ExactEntropy.CleanFromExplicit
import ExactEntropy.Walk.Process
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.PowerSums
import RqcLean.Spectral.Psi

/-!
# §5 Mean channel = distance to the Brownian model; Proposition 4 on the process

`prop:mean-vs-D` and `cor:meansimple` for the monitored process `Walk.X B t` itself (no `Model`, no
`PivotFacts`; only Harish-Chandra's formula `Rqc.Spectral.HarishChandra d`, which enters through
`Walk.E_Dhat`, i.e. `cor:ED`).

Structure (blueprint §5): with `τ = κ t`,

  `E D̂_t − D(τ) = (E D̂_t − E_{ν_{τ,d}} D̂) + (EDEM(τ,d) − D(τ))`,

using `E_{ν_{τ,d}} D̂ = EDEM(τ,d)` (`Brownian.ED_brownian`, `thm:ED-brownian`).
* `MeanVsD.gap` — the display of §5: `E D̂_t − E_ν D̂ = t[g₁ − κ(d−1)/(2d²)]
  − (1/d) Σ_{j=1}^{d−1} ((d−j)/j)[ζ_{j+1}^t − e^{−τj/d}]` (`Walk.E_Dhat` against `Brownian.ED_brownian`);
* `MeanVsD.comparison` — the first bracket: `lem:m1` (`OneStep.m1`), `prop:rel` (`OneStep.rel_log`),
  `lem:mean` (`MeanChannel.mean_channel`);
* `MeanVsD.mean_vs_D_gen` — `prop:mean-vs-D` (second bracket: `EulerMaclaurin.EDbound`);
* `MeanVsD.mean_vs_D` — with `η̄ := q + cPivot(ε, κ, ε + ε²/(1−ε))` (`cor:meansimple`).
-/

open Matrix MeasureTheory Finset
open Rqc.Spherical (staircase shift)

noncomputable section

namespace MeanVsD

theorem Process_reindex (k : ℕ) (F : ℕ → ℝ) :
    ∑ i : Fin k, F ((i : ℕ) + 1) = ∑ j ∈ Icc 1 k, F j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1)), Finset.range_eq_Ico,
    Finset.sum_Ico_add' F 0 k 1]
  congr 1

section process

variable {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)

/-- **The mean channel is the distance to the Brownian model** (display of blueprint §5):
`E D̂_t − E_{ν_{τ,d}} D̂ = t[g₁ − κ(d−1)/(2d²)] − (1/d) Σ_{j=1}^{d−1} ((d−j)/j)[ζ_{j+1}^t − e^{−τj/d}]`,
`τ = κ t`, `d = k + 1`. -/
theorem gap (H : Rqc.Spectral.HarishChandra (k + 1)) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = (k + 1 : ℕ)) (t : ℕ) {g₁ : ℝ}
    (hg : HasDerivAt (fun n => Rqc.Spectral.psi (shift (staircase (k + 1)) n 0) (Setting.stepMat B))
      g₁ 1) :
    ∫ U, Walk.Dhat B t U ∂(Walk.P t)
        - Brownian.EDhatB (k + 1) (Rqc.PowerSums.κ (k + 1) (Setting.stepC B) * t)
      = t * (g₁ - Rqc.PowerSums.κ (k + 1) (Setting.stepC B) * (((k + 1 : ℕ) : ℝ) - 1)
            / (2 * ((k + 1 : ℕ) : ℝ) ^ 2))
        - 1 / ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Icc 1 (k + 1 - 1), (((k + 1 : ℕ) : ℝ) - j) / j
            * (OneStep.zeta B (j + 1) ^ t
              - Real.exp (-(Rqc.PowerSums.κ (k + 1) (Setting.stepC B) * t * j / ((k + 1 : ℕ) : ℝ)))) := by
  have hE := Walk.E_Dhat B H hB htr t hg
  rw [Brownian.ED_brownian (by omega), hE]
  unfold EulerMaclaurin.EDEM
  simp only [OneStep.psi_shift_one_eq_zeta, Fin.val_succ]
  set κ0 := Rqc.PowerSums.κ (k + 1) (Setting.stepC B)
  have hre := Process_reindex k
    (fun j : ℕ => (((k : ℝ) + 1) - j) / j * OneStep.zeta B (j + 1) ^ t)
  have hl : ∑ i : Fin k, ((k : ℝ) - i) / ((i : ℝ) + 1) * OneStep.zeta B ((i : ℕ) + 1 + 1) ^ t
      = ∑ i : Fin k, (fun j : ℕ => (((k : ℝ) + 1) - j) / j * OneStep.zeta B (j + 1) ^ t)
          ((i : ℕ) + 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only
    congr 1
    push_cast
    ring_nf
  rw [hl, hre]
  have hS : ∑ j ∈ Icc 1 k, (((k : ℝ) + 1) - j) / j
        * (OneStep.zeta B (j + 1) ^ t - Real.exp (-(κ0 * t * j / ((k : ℝ) + 1))))
      = ∑ j ∈ Icc 1 k, (((k : ℝ) + 1) - j) / j * OneStep.zeta B (j + 1) ^ t
        - ∑ j ∈ Icc 1 k, (((k : ℝ) + 1) - j) / j * Real.exp (-(κ0 * t * j / ((k : ℝ) + 1))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [hS]
  simp only [neg_mul, neg_div]
  ring

/-- **Comparison with the Brownian model** (first bracket of `prop:mean-vs-D`):
`|E D̂_t − E_{ν_{τ,d}} D̂| ≤ η̄/(1−η̄) + τ(d−1)ρ₁/(2d²)`. -/
theorem comparison (H : Rqc.Spectral.HarishChandra (k + 1)) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = (k + 1 : ℕ)) (hd : 3 ≤ k + 1)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (t : ℕ) (ht : 1 ≤ t) (ηb : ℝ)
    (hηb : ∀ m, 2 ≤ m → m ≤ k + 1 →
      CChannel.ρmP (k + 1) m (Setting.stepC B)
        + Rqc.PowerSums.κ (k + 1) (Setting.stepC B) * (1 + CChannel.ρmP (k + 1) m (Setting.stepC B)) ^ 2
        ≤ ηb)
    (hηb1 : ηb < 1) :
    |∫ U, Walk.Dhat B t U ∂(Walk.P t)
        - Brownian.EDhatB (k + 1) (Rqc.PowerSums.κ (k + 1) (Setting.stepC B) * t)|
      ≤ ηb / (1 - ηb)
        + Rqc.PowerSums.κ (k + 1) (Setting.stepC B) * t * (((k + 1 : ℕ) : ℝ) - 1)
            * CChannel.ρ₁P (k + 1) (Setting.stepC B) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  set c := Setting.stepC B with hc
  set κ0 := Rqc.PowerSums.κ (k + 1) c with hκ0
  set τ := κ0 * t with hτ
  set d : ℝ := ((k + 1 : ℕ) : ℝ) with hd_def
  have hκpos : 0 < κ0 := Rqc.PowerSums.κ_pos (by omega) c hp2
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hτpos : 0 < τ := by positivity
  have hdpos : 0 < d := by positivity
  -- `lem:m1`
  obtain ⟨g₁, η₁, hder, hg, hη₁⟩ := OneStep.m1 B hB htr hd hε hp2
  rw [gap B H hB htr t hder]
  -- `prop:rel`, log form: `ζ_{j+1}^t = exp(−τ j (1+η_j)/d)`
  have hrel : ∀ j : ℕ, ∃ η : ℝ, 1 ≤ j → j ≤ k →
      |η| ≤ ηb ∧ OneStep.zeta B (j + 1) ^ t = Real.exp (-(τ * j * (1 + η) / d)) := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ k
    · have hm2 : 2 ≤ j + 1 := by omega
      have hmd : j + 1 ≤ k + 1 := by omega
      obtain ⟨hZpos, η, hη, hlog⟩ := OneStep.rel_log B htr hd (j + 1) hm2 hmd hε hp2
      refine ⟨η, fun _ _ => ⟨hη.trans (hηb _ hm2 hmd), ?_⟩⟩
      rw [← Real.exp_log hZpos, ← Real.exp_nat_mul, hlog, hτ, hκ0, hd_def, hc]
      congr 1
      push_cast
      ring
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose η hη using hrel
  have hηb0 : 0 ≤ ηb := (abs_nonneg _).trans (hη 1 le_rfl (by omega)).1
  have hsum : ∑ j ∈ Icc 1 (k + 1 - 1), (d - j) / j
        * (OneStep.zeta B (j + 1) ^ t - Real.exp (-(κ0 * t * j / d)))
      = ∑ j ∈ Icc 1 (k + 1 - 1), (d - j) / j
        * (Real.exp (-(τ * j * (1 + η j) / d)) - Real.exp (-(τ * j / d))) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [(hη j hj.1 (by omega)).2]
  rw [hsum]
  -- `lem:mean`
  have hMC := MeanChannel.mean_channel (k + 1) (by omega) τ hτpos ηb hηb0 hηb1 η
    (fun j hj => (hη j (Finset.mem_Icc.1 hj).1 (by have := (Finset.mem_Icc.1 hj).2; omega)).1)
  -- the `m = 1` term
  have hc1 : |(t : ℝ) * (g₁ - κ0 * (d - 1) / (2 * d ^ 2))|
      ≤ τ * (d - 1) * CChannel.ρ₁P (k + 1) c / (2 * d ^ 2) := by
    have e : (t : ℝ) * (g₁ - κ0 * (d - 1) / (2 * d ^ 2)) = τ * (d - 1) / (2 * d ^ 2) * η₁ := by
      rw [hg, hτ]; ring
    have hd1 : (1 : ℝ) ≤ d := by rw [hd_def]; push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have h0 : 0 ≤ τ * (d - 1) / (2 * d ^ 2) := div_nonneg (mul_nonneg hτpos.le (by linarith))
      (by positivity)
    rw [e, abs_mul, abs_of_nonneg h0]
    calc τ * (d - 1) / (2 * d ^ 2) * |η₁| ≤ τ * (d - 1) / (2 * d ^ 2) * CChannel.ρ₁P (k + 1) c :=
          mul_le_mul_of_nonneg_left hη₁ h0
      _ = _ := by ring
  refine (abs_sub _ _).trans ?_
  linarith

end process

/-- the mean-channel hypothesis with `η̄ = q + cPivot(ε, κ, ρ̄)`, `ρ̄ = ε + ε²/(1−ε)`:
`ρ_m + κ(1+ρ_m)² ≤ η̄` for `2 ≤ m ≤ d` (`cor:meansimple`) -/
theorem ηb_le {d : ℕ} (hd : 3 ≤ d) (c : Fin d → ℝ) (hε : Rqc.PowerSums.ε c ≤ 1 / 33)
    (hp2 : 0 < Rqc.PowerSums.p c 2) (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    CChannel.ρmP d m c + Rqc.PowerSums.κ d c * (1 + CChannel.ρmP d m c) ^ 2
      ≤ |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2
        + CleanFromExplicit.cPivot (Rqc.PowerSums.ε c) (Rqc.PowerSums.κ d c)
            (Rqc.PowerSums.ε c + Rqc.PowerSums.ε c ^ 2 / (1 - Rqc.PowerSums.ε c)) := by
  obtain ⟨hσ0, hσ1⟩ := CChannel.pivR_sigma_mem hd m hm hmd
  have hε0 := Rqc.PowerSums.eps_nonneg c
  have hq0 : 0 ≤ |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2 := div_nonneg (abs_nonneg _) hp2.le
  have hκ0 := (Rqc.PowerSums.κ_pos (by omega) c hp2).le
  have hρ0 : 0 ≤ CChannel.ρmP d m c := by
    unfold CChannel.ρmP
    have := mul_nonneg hq0 hσ0
    have : 0 ≤ Rqc.PowerSums.ε c ^ 2 / (1 - Rqc.PowerSums.ε c) := div_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hρ1 : CChannel.ρmP d m c
      ≤ |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2 + Rqc.PowerSums.ε c ^ 2 / (1 - Rqc.PowerSums.ε c) := by
    unfold CChannel.ρmP
    have := mul_le_of_le_one_right hq0 hσ1
    linarith
  have hρ2 := CChannel.ρmP_le hd m hm hmd c
  have hsq : (1 + CChannel.ρmP d m c) ^ 2
      ≤ (1 + (Rqc.PowerSums.ε c + Rqc.PowerSums.ε c ^ 2 / (1 - Rqc.PowerSums.ε c))) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have := mul_le_mul_of_nonneg_left hsq hκ0
  unfold CleanFromExplicit.cPivot
  linarith

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- **Proposition 4** (`prop:mean-vs-D`) on the process, general `η̄`:
`|E D̂_t − D(τ)| ≤ |δD(τ)|/d² + K(τ)/d⁴ + η̄/(1−η̄) + τ(d−1)ρ₁/(2d²)`, `τ = κ t`.
Proof: `E D̂_t − D = (E D̂_t − E_ν D̂) + (EDEM − D)` (`comparison`, `Brownian.ED_brownian`,
`EulerMaclaurin.EDbound`). -/
theorem mean_vs_D_gen (H : Rqc.Spectral.HarishChandra d) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = d) (hd : 3 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (t : ℕ) (ht : 1 ≤ t) (ηb : ℝ)
    (hηb : ∀ m, 2 ≤ m → m ≤ d →
      CChannel.ρmP d m (Setting.stepC B)
        + Rqc.PowerSums.κ d (Setting.stepC B) * (1 + CChannel.ρmP d m (Setting.stepC B)) ^ 2 ≤ ηb)
    (hηb1 : ηb < 1) :
    |∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.D (Rqc.PowerSums.κ d (Setting.stepC B) * t)|
      ≤ |EulerMaclaurin.δD (Rqc.PowerSums.κ d (Setting.stepC B) * t)| / (d : ℝ) ^ 2
        + EulerMaclaurin.K (Rqc.PowerSums.κ d (Setting.stepC B) * t) / (d : ℝ) ^ 4
        + ηb / (1 - ηb)
        + Rqc.PowerSums.κ d (Setting.stepC B) * t * ((d : ℝ) - 1) * CChannel.ρ₁P d (Setting.stepC B)
            / (2 * (d : ℝ) ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  set τ := Rqc.PowerSums.κ (k + 1) (Setting.stepC B) * t with hτ
  have hκpos : 0 < Rqc.PowerSums.κ (k + 1) (Setting.stepC B) :=
    Rqc.PowerSums.κ_pos (by omega) _ hp2
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hτpos : 0 < τ := by positivity
  -- first bracket: comparison with the Brownian model, `E_ν D̂ = EDEM`
  have h1 := comparison B H hB htr hd hε hp2 t ht ηb hηb hηb1
  rw [Brownian.ED_brownian (by omega)] at h1
  -- second bracket: Euler–Maclaurin
  have h2 := EulerMaclaurin.EDbound τ hτpos (k + 1) (by omega)
  have hdpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h3 : |EulerMaclaurin.δD τ / ((k + 1 : ℕ) : ℝ) ^ 2|
      = |EulerMaclaurin.δD τ| / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2)]
  have htri : |∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.D τ|
      ≤ |∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.EDEM τ (k + 1)|
        + |EulerMaclaurin.EDEM τ (k + 1) - EulerMaclaurin.D τ
            - EulerMaclaurin.δD τ / ((k + 1 : ℕ) : ℝ) ^ 2|
        + |EulerMaclaurin.δD τ / ((k + 1 : ℕ) : ℝ) ^ 2| := by
    have e : ∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.D τ
        = (∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.EDEM τ (k + 1))
          + (EulerMaclaurin.EDEM τ (k + 1) - EulerMaclaurin.D τ
            - EulerMaclaurin.δD τ / ((k + 1 : ℕ) : ℝ) ^ 2)
          + EulerMaclaurin.δD τ / ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
  rw [h3] at htri
  linarith

/-- **Proposition 4 on the process, explicit form** (`prop:mean-vs-D` + `cor:meansimple`):
`η̄ := q + cPivot(ε, κ, ε + ε²/(1−ε))`, `q = |p₃|/p₂`, `τ = κ t`, `d ≥ 16`. -/
theorem mean_vs_D (H : Rqc.Spectral.HarishChandra d) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = d)
    (hd : 16 ≤ d) (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33)
    (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2) (t : ℕ) (ht : 1 ≤ t) :
    let τ := Rqc.PowerSums.κ d (Setting.stepC B) * t
    let ηb := |Rqc.PowerSums.p (Setting.stepC B) 3| / Rqc.PowerSums.p (Setting.stepC B) 2
      + CleanFromExplicit.cPivot (Rqc.PowerSums.ε (Setting.stepC B)) (Rqc.PowerSums.κ d (Setting.stepC B))
          (Rqc.PowerSums.ε (Setting.stepC B)
            + Rqc.PowerSums.ε (Setting.stepC B) ^ 2 / (1 - Rqc.PowerSums.ε (Setting.stepC B)))
    |∫ U, Walk.Dhat B t U ∂(Walk.P t) - EulerMaclaurin.D τ|
      ≤ |EulerMaclaurin.δD τ| / (d : ℝ) ^ 2 + EulerMaclaurin.K τ / (d : ℝ) ^ 4 + ηb / (1 - ηb)
        + τ * ((d : ℝ) - 1) * CChannel.ρ₁P d (Setting.stepC B) / (2 * (d : ℝ) ^ 2) := by
  intro τ ηb
  set c := Setting.stepC B with hc
  have hε0 := Rqc.PowerSums.eps_nonneg c
  have hq : |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2 ≤ Rqc.PowerSums.ε c :=
    (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le c)
  have hκ0 := (Rqc.PowerSums.κ_pos (by omega) c hp2).le
  have hρ0 : 0 ≤ Rqc.PowerSums.ε c + Rqc.PowerSums.ε c ^ 2 / (1 - Rqc.PowerSums.ε c) :=
    add_nonneg hε0 (div_nonneg (sq_nonneg _) (by linarith))
  have hcc := CleanFromExplicit.cPivot_le _ _ _ hε0 hε hκ0 (Rqc.PowerSums.κ_le_eps hd c) hρ0 le_rfl
  have he2 : Rqc.PowerSums.ε c ^ 2 ≤ (1 / 33) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have hηb1 : ηb < 1 := by
    change |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2
      + CleanFromExplicit.cPivot (Rqc.PowerSums.ε c) (Rqc.PowerSums.κ d c)
          (Rqc.PowerSums.ε c + Rqc.PowerSums.ε c ^ 2 / (1 - Rqc.PowerSums.ε c)) < 1
    nlinarith
  exact mean_vs_D_gen B H hB htr (by omega) hε hp2 t ht ηb
    (fun m hm hmd => ηb_le (by omega) c hε hp2 m hm hmd) hηb1

end MeanVsD

end

#print axioms MeanVsD.gap
#print axioms MeanVsD.comparison
#print axioms MeanVsD.mean_vs_D_gen
#print axioms MeanVsD.mean_vs_D

import PcgLean.RingLemma41
import PcgLean.RingLocalAvg
import PcgLean.RingRotate

/-!
# Prop 4.2 on the ring, and Thm 1.1's operator bound for `ℓ = 2k ≥ 4` (positive `g`)

Final statements (trust base). Proofs may live in other files imported here.
-/

open Real

noncomputable section

namespace PCG

/-- The ring satisfies the standing assumptions of `Duality.lean`. -/
theorem ring_setup {q : ℝ} (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) :
    WallSetup (piRing q k) (rhoW q k) wallW wallW' :=
  ring_setup' hq hk

/-- Prop 4.2, first inequality: `D_{W'} ≤ L_β + η D_W + C_b H_W`. -/
theorem jsdpi_W' {q η₀ C₀ κ₀ C₁ : ℝ} (hq : 2 ≤ q) {k : ℕ} (hk : 2 ≤ k)
    (hη₀ : 0 ≤ η₀) (hC₀ : 0 ≤ C₀) (hκ₀ : 0 ≤ κ₀) (hκC : κ₀ ≤ C₁)
    (hJ1 : J1 q η₀ C₀) (hJ2 : J2 q κ₀ C₁) (μ : Cfg k → ℝ) (hμ : IsLaw μ) :
    KL (push wallW' μ) (rhoW q k)
      ≤ Lbeta q + (η₀ + C₀ * κ₀) * KL (push wallW μ) (rhoW q k)
        + (η₀ + C₀ * C₁) * (KL μ (piRing q k) - KL (push wallW μ) (rhoW q k)) := by
  -- notation
  set Sev := ∑ i ∈ Finset.range k, cc q μ (2 * i) with hSev
  set Sb := ∑ i ∈ Finset.range k, bb q μ i with hSb
  set Sodd := ∑ i ∈ Finset.range (k - 1), cc q μ (2 * i + 1) with hSodd
  have hc := fun j => cc_nonneg hq hμ (k := k) j
  have hb := fun i => bb_nonneg hq hμ (k := k) i
  -- Lemma 4.1
  have hD : KL μ (piRing q k) = Sev + Sb := by
    rw [lemma41_i hq hμ, Finset.sum_add_distrib]
  have hDW : KL (push wallW μ) (rhoW q k) ≤ Sev := by
    rw [lemma41_ii_eq hq hμ]
    exact Finset.sum_le_sum fun i hi => lemma41_ii_le hq hμ (Finset.mem_range.mp hi)
  have hDW' := lemma41_iii hq hk hμ
  -- summed local lemma
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : m + 1 - 1 = m := by omega
  rw [hm] at hSodd
  have hloc : Sodd ≤ ∑ i ∈ Finset.range m, (η₀ * cc q μ (2 * i) + C₀ * κ₀ * cc q μ (2 * (i + 1))
      + η₀ * bb q μ i + C₀ * C₁ * bb q μ (i + 1)) := by
    rw [hSodd]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := local_avg hq hη₀ hC₀ hJ1 hJ2 hμ (i := i) (by have := Finset.mem_range.mp hi; omega)
    have e : 2 * (i + 1) = 2 * i + 2 := by ring
    rw [e]; exact h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hloc
  have hEv1 : ∑ i ∈ Finset.range m, cc q μ (2 * i) ≤ Sev := by
    rw [hSev, Finset.sum_range_succ]; linarith [hc (2 * m)]
  have hEv2 : ∑ i ∈ Finset.range m, cc q μ (2 * (i + 1)) ≤ Sev := by
    rw [hSev, Finset.sum_range_succ']; linarith [hc (2 * 0)]
  have hB1 : ∑ i ∈ Finset.range m, bb q μ i ≤ Sb := by
    rw [hSb, Finset.sum_range_succ]; linarith [hb m]
  have hB2 : ∑ i ∈ Finset.range m, bb q μ (i + 1) ≤ Sb := by
    rw [hSb, Finset.sum_range_succ']; linarith [hb 0]
  have hCκ : 0 ≤ C₀ * κ₀ := mul_nonneg hC₀ hκ₀
  have hCC : 0 ≤ C₀ * C₁ := mul_nonneg hC₀ (le_trans hκ₀ hκC)
  have hgap : 0 ≤ (η₀ + C₀ * C₁) - (η₀ + C₀ * κ₀) := by nlinarith
  have hSbH : Sb ≤ KL μ (piRing q (m + 1)) - KL (push wallW μ) (rhoW q (m + 1)) := by linarith
  have h1 : Sodd ≤ (η₀ + C₀ * κ₀) * Sev + (η₀ + C₀ * C₁) * Sb := by
    nlinarith [mul_le_mul_of_nonneg_left hEv1 hη₀, mul_le_mul_of_nonneg_left hEv2 hCκ,
      mul_le_mul_of_nonneg_left hB1 hη₀, mul_le_mul_of_nonneg_left hB2 hCC]
  have h2 := mul_le_mul_of_nonneg_left hSbH hgap
  have hSev' : Sev = KL μ (piRing q (m + 1)) - Sb := by linarith
  rw [hSev'] at h1
  nlinarith

/-- Prop 4.2, second inequality: `D_W ≤ L_β + η D_{W'} + C_b H_{W'}`. -/
theorem jsdpi_W {q η₀ C₀ κ₀ C₁ : ℝ} (hq : 2 ≤ q) {k : ℕ} (hk : 2 ≤ k)
    (hη₀ : 0 ≤ η₀) (hC₀ : 0 ≤ C₀) (hκ₀ : 0 ≤ κ₀) (hκC : κ₀ ≤ C₁)
    (hJ1 : J1 q η₀ C₀) (hJ2 : J2 q κ₀ C₁) (μ : Cfg k → ℝ) (hμ : IsLaw μ) :
    KL (push wallW μ) (rhoW q k)
      ≤ Lbeta q + (η₀ + C₀ * κ₀) * KL (push wallW' μ) (rhoW q k)
        + (η₀ + C₀ * C₁) * (KL μ (piRing q k) - KL (push wallW' μ) (rhoW q k)) :=
  jsdpi_W_of_W' hq (by omega)
    (fun ν hν => jsdpi_W' hq hk hη₀ hC₀ hκ₀ hκC hJ1 hJ2 ν hν) μ hμ

/-- Thm 1.1 for `ℓ = 2k ≥ 4`, in the form `‖T g‖_{L²(ρ)} ≤ e^Δ ‖g‖_{L^p(ρ)}` for `g > 0`, where
`(T g)(w) = E_π[g(W') | W = w]`, with `η = η₀ + C₀κ₀ < 1`, `C_b = η₀ + C₀C₁`,
`C = 1 + C_b/(1-η)`, `p = 2 - 1/C`, `Δ = (2L_β/(1-η))/(2C-1)`. -/
theorem conjA_ring {q η₀ C₀ κ₀ C₁ : ℝ} (hq : 2 ≤ q) {k : ℕ} (hk : 2 ≤ k)
    (hη₀ : 0 ≤ η₀) (hC₀ : 0 ≤ C₀) (hκ₀ : 0 ≤ κ₀) (hκC : κ₀ ≤ C₁)
    (hη : η₀ + C₀ * κ₀ < 1) (hCb : 0 < η₀ + C₀ * C₁)
    (hJ1 : J1 q η₀ C₀) (hJ2 : J2 q κ₀ C₁)
    (g : (Fin k → Bool) → ℝ) (hg : ∀ w, 0 < g w) :
    let η := η₀ + C₀ * κ₀
    let C := 1 + (η₀ + C₀ * C₁) / (1 - η)
    let Δ := (2 * Lbeta q / (1 - η)) / (2 * C - 1)
    lpNorm (rhoW q k) 2 (Top (piRing q k) (rhoW q k) wallW wallW' g)
      ≤ exp Δ * lpNorm (rhoW q k) (2 - 1 / C) g := by
  have hL : 0 ≤ Lbeta q := by
    unfold Lbeta
    have h0 : 0 < min (beta q) (1 - beta q) :=
      lt_min (beta_pos hq) (by linarith [beta_lt_one hq])
    have h1 : min (beta q) (1 - beta q) ≤ 1 := le_trans (min_le_left _ _) (beta_lt_one hq).le
    exact Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  exact conjA_abstract (ring_setup hq (by omega)) hη hCb hL
    (fun ν hν => jsdpi_W' hq hk hη₀ hC₀ hκ₀ hκC hJ1 hJ2 ν hν)
    (fun ν hν => jsdpi_W hq hk hη₀ hC₀ hκ₀ hκC hJ1 hJ2 ν hν) g hg

end PCG

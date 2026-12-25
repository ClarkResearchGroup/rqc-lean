import Misc.Designs.StrongDesign.Theorem4Ign

/-!
# Theorem 4: the constants

The constants of `Designs/TwoCopies/note/depth_proofs.md`, Section 5, with all rational algebra in `q²` and `Δ`:
`lam4 = (Δ - 1 + q²)/2`, `mu`, `gam`, `kap`, `rho`, `ddf j = Δ mu^j / (lam - Δ + 1)` (written as `(1 - mu)⁻¹ (Δ/lam) mu^j`),
the ignition probability `piN`, the contraction rate `cc`, and the sequence `theta` with `π θ_{r+1} = c + θ_r`
and `θ_r ≤ 1/2` for `r ≤ j₁`.

## Main results (namespace `StrongDesign.Thm4`)

* `lam4_facts`: `5/2 ≤ lam`, `Δ - 1 < lam < q²`.
* `rho_pos`, `rho_lt_one`; `exists_j1`: some `j₁ ≥ 1` has `ddf j₁ ≤ 1/2`.
* `piN_pos`, `piN_le_one`; `cc_pos`, `cc_lt_one`, `cc_le_rho`.
* `theta_nonneg`, `theta_succ`, `theta_le_half`.
-/

open Finset

noncomputable section

namespace StrongDesign.Thm4

open StrongDesign.Coins

theorem lam4_unfold (q Δ : ℕ) : lam4 q Δ = ((Δ : ℝ) - 1 + (q : ℝ) ^ 2) / 2 := rfl

theorem lam4_facts {q Δ : ℕ} (hq : 2 ≤ q) (hΔ : 2 ≤ Δ) (hlt : (Δ : ℝ) - 1 < (q : ℝ) ^ 2) :
    (5 / 2 : ℝ) ≤ lam4 q Δ ∧ (Δ : ℝ) - 1 < lam4 q Δ ∧ lam4 q Δ < (q : ℝ) ^ 2 := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h3 : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  rw [lam4_unfold]
  refine ⟨by nlinarith, by linarith, by linarith⟩

section
variable {q Δ : ℕ} (hq : 2 ≤ q) (hΔ : 2 ≤ Δ) (hlt : (Δ : ℝ) - 1 < (q : ℝ) ^ 2)
include hq hΔ hlt

theorem mu_pos' : 0 < mu Δ (lam4 q Δ) := by
  obtain ⟨h1, h2, h3⟩ := lam4_facts hq hΔ hlt
  have h3 : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  unfold mu
  exact div_pos (by linarith) (by linarith)

theorem mu_lt_one' : mu Δ (lam4 q Δ) < 1 := by
  obtain ⟨h1, h2, h3⟩ := lam4_facts hq hΔ hlt
  exact mu_lt_one h2 (by linarith)

theorem gam_pos : 0 < gam q (lam4 q Δ) := by
  obtain ⟨h1, h2, h3⟩ := lam4_facts hq hΔ hlt
  unfold gam
  exact div_pos (by linarith) (by positivity)

theorem gam_lt_one : gam q (lam4 q Δ) < 1 := by
  obtain ⟨h1, h2, h3⟩ := lam4_facts hq hΔ hlt
  unfold gam
  rw [div_lt_one (by positivity)]
  linarith

theorem kap_pos : 0 < kap Δ (lam4 q Δ) := by
  have := mu_lt_one' hq hΔ hlt
  have h3 : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  unfold kap
  exact div_pos (by linarith) (by linarith)

theorem kap_lt_one : kap Δ (lam4 q Δ) < 1 := by
  have := mu_pos' hq hΔ hlt
  have h3 : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  unfold kap
  rw [div_lt_one (by linarith)]
  linarith

theorem rho_pos : 0 < rho q Δ (lam4 q Δ) := by
  obtain ⟨h1, h2, h3⟩ := lam4_facts hq hΔ hlt
  unfold rho
  exact div_pos (mul_pos (gam_pos hq hΔ hlt) (kap_pos hq hΔ hlt)) (by linarith)

theorem rho_lt_one : rho q Δ (lam4 q Δ) < 1 := by
  obtain ⟨h1, h2, h3⟩ := lam4_facts hq hΔ hlt
  have a := gam_pos hq hΔ hlt
  have b := gam_lt_one hq hΔ hlt
  have c := kap_pos hq hΔ hlt
  have d := kap_lt_one hq hΔ hlt
  unfold rho
  rw [div_lt_one (by linarith)]
  nlinarith

end

/-- `d(j) = Δ mu^j / (lam - Δ + 1)`. -/
def ddf (q Δ j : ℕ) : ℝ :=
  (1 - mu Δ (lam4 q Δ))⁻¹ * ((Δ : ℝ) / lam4 q Δ * mu Δ (lam4 q Δ) ^ j)

theorem ddf_pos {q Δ : ℕ} (hq : 2 ≤ q) (hΔ : 2 ≤ Δ) (hlt : (Δ : ℝ) - 1 < (q : ℝ) ^ 2) (j : ℕ) :
    0 < ddf q Δ j := by
  obtain ⟨h1, h2, h3⟩ := lam4_facts hq hΔ hlt
  have h4 := mu_lt_one' hq hΔ hlt
  have h5 := mu_pos' hq hΔ hlt
  have h6 : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  unfold ddf
  have : 0 < 1 - mu Δ (lam4 q Δ) := by linarith
  positivity

theorem exists_j1 {q Δ : ℕ} (hq : 2 ≤ q) (hΔ : 2 ≤ Δ) (hlt : (Δ : ℝ) - 1 < (q : ℝ) ^ 2) :
    ∃ j : ℕ, 1 ≤ j ∧ ddf q Δ j ≤ 1 / 2 := by
  obtain ⟨h1, h2, h3⟩ := lam4_facts hq hΔ hlt
  have h4 := mu_lt_one' hq hΔ hlt
  have h5 := mu_pos' hq hΔ hlt
  have h6 : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hK : 0 < (1 - mu Δ (lam4 q Δ))⁻¹ * ((Δ : ℝ) / lam4 q Δ) := by
    have : 0 < 1 - mu Δ (lam4 q Δ) := by linarith
    positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (2 * ((1 - mu Δ (lam4 q Δ))⁻¹ * ((Δ : ℝ) / lam4 q Δ))) by
    positivity) h4
  refine ⟨m + 1, by omega, ?_⟩
  unfold ddf
  rw [lt_div_iff₀ (by positivity)] at hm
  have hle : mu Δ (lam4 q Δ) ^ (m + 1) ≤ mu Δ (lam4 q Δ) ^ m :=
    pow_le_pow_of_le_one h5.le h4.le (by omega)
  calc (1 - mu Δ (lam4 q Δ))⁻¹ * ((Δ : ℝ) / lam4 q Δ * mu Δ (lam4 q Δ) ^ (m + 1))
      = ((1 - mu Δ (lam4 q Δ))⁻¹ * ((Δ : ℝ) / lam4 q Δ)) * mu Δ (lam4 q Δ) ^ (m + 1) := by ring
    _ ≤ ((1 - mu Δ (lam4 q Δ))⁻¹ * ((Δ : ℝ) / lam4 q Δ)) * mu Δ (lam4 q Δ) ^ m :=
        mul_le_mul_of_nonneg_left hle hK.le
    _ ≤ 1 / 2 := by nlinarith

/-! ## Ignition probability and the rate `c` -/

/-- `π = p^{N₁}`, with `N₁ = mult Δ (Δ + 1)^{j₁}` bounding the gates that touch a ball of radius `j₁`. -/
def piN (q Δ mult j₁ : ℕ) : ℝ := coefP q ^ (mult * (Δ * (Δ + 1) ^ j₁))

theorem coefP_pos {q : ℕ} (hq : 2 ≤ q) : 0 < coefP q := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold coefP; positivity

theorem coefP_lt_one {q : ℕ} : coefP q < 1 := by
  unfold coefP
  rw [div_lt_one (by positivity)]; linarith

theorem piN_pos {q : ℕ} (hq : 2 ≤ q) (Δ mult j₁ : ℕ) : 0 < piN q Δ mult j₁ :=
  pow_pos (coefP_pos hq) _

theorem piN_le_one {q : ℕ} (Δ mult j₁ : ℕ) : piN q Δ mult j₁ ≤ 1 :=
  pow_le_one₀ (coefP_nonneg q) (coefP_le_one q)

/-- `c = min(ρ, π^{j₁}/(2 j₁))`. -/
def cc (q Δ mult j₁ : ℕ) : ℝ :=
  min (rho q Δ (lam4 q Δ)) (piN q Δ mult j₁ ^ j₁ / (2 * j₁))

section
variable {q Δ mult j₁ : ℕ} (hq : 2 ≤ q) (hΔ : 2 ≤ Δ) (hlt : (Δ : ℝ) - 1 < (q : ℝ) ^ 2) (hj : 1 ≤ j₁)
include hq hΔ hlt hj

theorem cc_pos : 0 < cc q Δ mult j₁ := by
  have hj' : (1 : ℝ) ≤ j₁ := by exact_mod_cast hj
  have := piN_pos hq Δ mult j₁
  unfold cc
  exact lt_min (rho_pos hq hΔ hlt) (by positivity)

omit hj in
theorem cc_lt_one : cc q Δ mult j₁ < 1 :=
  (min_le_left _ _).trans_lt (rho_lt_one hq hΔ hlt)

end

theorem cc_le_rho (q Δ mult j₁ : ℕ) : cc q Δ mult j₁ ≤ rho q Δ (lam4 q Δ) := min_le_left _ _

theorem cc_le_pi (q Δ mult j₁ : ℕ) : cc q Δ mult j₁ ≤ piN q Δ mult j₁ ^ j₁ / (2 * j₁) := min_le_right _ _

/-! ## The sequence `theta` -/

/-- `θ_0 = 0`, `θ_{r+1} = (c + θ_r)/π`. -/
def theta (c π : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => (c + theta c π r) / π

theorem theta_succ_eq (c π : ℝ) (r : ℕ) : theta c π (r + 1) = (c + theta c π r) / π := rfl

theorem theta_nonneg {c π : ℝ} (hc : 0 ≤ c) (hπ : 0 < π) : ∀ r, 0 ≤ theta c π r := by
  intro r
  induction r with
  | zero => simp [theta]
  | succ r ih => rw [theta_succ_eq]; positivity

theorem theta_succ {c π : ℝ} (hπ : 0 < π) (r : ℕ) : π * theta c π (r + 1) = c + theta c π r := by
  rw [theta_succ_eq]; field_simp

theorem theta_le {c π : ℝ} (hc : 0 ≤ c) (hπ : 0 < π) (hπ1 : π ≤ 1) :
    ∀ r : ℕ, theta c π r ≤ c * r * (π⁻¹) ^ r := by
  intro r
  induction r with
  | zero => simp [theta]
  | succ r ih =>
    have hu : 1 ≤ π⁻¹ := one_le_inv_iff₀.2 ⟨hπ, hπ1⟩
    have hpos : 0 ≤ π⁻¹ := by positivity
    have h1 : π⁻¹ ≤ (π⁻¹) ^ (r + 1) := le_self_pow₀ hu (by omega)
    have h2 : theta c π (r + 1) = (c + theta c π r) * π⁻¹ := by rw [theta_succ_eq, div_eq_mul_inv]
    rw [h2]
    have h3 : (c + theta c π r) * π⁻¹ ≤ (c + c * r * (π⁻¹) ^ r) * π⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) hpos
    have h4 : (c + c * r * (π⁻¹) ^ r) * π⁻¹ = c * π⁻¹ + c * r * (π⁻¹) ^ (r + 1) := by ring
    have h5 : c * π⁻¹ ≤ c * (π⁻¹) ^ (r + 1) := mul_le_mul_of_nonneg_left h1 hc
    push_cast
    nlinarith [h3, h4, h5]

theorem theta_le_half {c π : ℝ} (hc : 0 ≤ c) (hπ : 0 < π) (hπ1 : π ≤ 1) {j : ℕ} (hj : 1 ≤ j)
    (hcj : c ≤ π ^ j / (2 * j)) {r : ℕ} (hr : r ≤ j) : theta c π r ≤ 1 / 2 := by
  have h1 := theta_le hc hπ hπ1 r
  have hu : 1 ≤ π⁻¹ := one_le_inv_iff₀.2 ⟨hπ, hπ1⟩
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hr' : (r : ℝ) ≤ j := by exact_mod_cast hr
  have h2 : (π⁻¹) ^ r ≤ (π⁻¹) ^ j := pow_le_pow_right₀ hu hr
  have h3 : c * r * (π⁻¹) ^ r ≤ c * j * (π⁻¹) ^ j :=
    mul_le_mul (mul_le_mul_of_nonneg_left hr' hc) h2 (by positivity) (by positivity)
  have h4 : c * j ≤ π ^ j / 2 := by
    rw [le_div_iff₀ (by positivity)] at hcj
    nlinarith
  have h5 : c * j * (π⁻¹) ^ j ≤ π ^ j / 2 * (π⁻¹) ^ j := mul_le_mul_of_nonneg_right h4 (by positivity)
  have h6 : π ^ j / 2 * (π⁻¹) ^ j = 1 / 2 := by
    rw [inv_pow]; field_simp
  linarith

end StrongDesign.Thm4

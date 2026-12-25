import Designs.Strong.Relative.MatchingNorm
import Designs.KCopies.HilbertSchmidt.BlockSweeps
import RqcLean.Channel.HSToTotalVariation
import Designs.Strong.Additive.HigherMoments.Criteria.Ordinary

/-!
# Random matchings on a small system: Hilbert–Schmidt contraction

One uniform matching layer contracts the averaged Hilbert–Schmidt distance to the global twirl by the factor
`(q + 1)² / (2 (q² + 1)) ≤ 9/10` (`matchLayer_norm`, `Designs/Strong/Relative/MatchingNorm.lean`). Converting to total
variation costs `q^{3kn/2}`, so `C (k n + log(1/θ))` layers suffice in every sector `p + p' ≤ k`. This is the part of
the middle theorem used when `n` is small.

## Main results

* `hsN_matchOut_sub_haarCE_le`: `T` layers contract by `(9/10)^T`;
* **`aFwdLe_matchLaw_small`**: `AFwdLe (matchLaw n q T) k θ` for all `T ≥ N₀`, `N₀ ≤ C (k n + log(1/θ))`. Since the
  layers are independent, this covers any number of further layers before or after.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k p p' : ℕ}

/-- `(q + 1)² / (2 (q² + 1)) ≤ 9/10` for `q ≥ 2`. -/
theorem matchRate_le (hq : 2 ≤ q) : ((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) ≤ 9 / 10 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hq']

/-- **Contraction of `T` matching layers**: `‖(Φ_T − E) X‖ ≤ (9/10)^T ‖X‖`. -/
theorem hsN_matchOut_sub_haarCE_le (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hn : 2 ≤ n)
    (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (matchOut p p' α n T X - haarCE p p' α X) ≤ ((9 / 10 : ℝ) ^ T) ^ 2 * hsN X :=
  (hsN_matchOut_sub_haarCE_le_rate p p' α hq hn T X).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (matchRate_le hq) T) 2) (hsN_nonneg X))

theorem matchOut_natural (T : ℕ) {β δ : Type*} [Fintype β] [DecidableEq β] [Fintype δ] [DecidableEq δ]
    (V : Matrix β δ ℂ) (Z : Matrix (PReg n q p p' × δ) (PReg n q p p' × δ) ℂ) :
    matchOut p p' β n T (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V) * Z *
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V)ᴴ) =
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V) * matchOut p p' δ n T Z *
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V)ᴴ := by
  simp only [matchOut_apply, chanList_natural, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- **Total variation after `T` matching layers**, any reference: at most `q^{3kn/2} (9/10)^T`. -/
theorem tv_matchOut_le (hq : 2 ≤ q) (hpk : p + p' ≤ k) (hn : 2 ≤ n) (T : ℕ) (α Ω : Type) [Fintype α] [DecidableEq α] [Fintype Ω]
    (M : Ω → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (hM : ∀ o, (M o).PosSemidef) (hsum : ∑ o, M o = 1)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    (1 / 2 : ℝ) * ∑ o, |(M o * matchOut p p' α n T ρ).trace.re - (M o * haarCE p p' α ρ).trace.re| ≤
      Real.sqrt ((q : ℝ) ^ (k * n)) * (q : ℝ) ^ (k * n) * (9 / 10) ^ T := by
  have hκ0 : (0 : ℝ) ≤ 9 / 10 := by norm_num
  set D₁ := matchOut (q := q) p p' α n T - haarCE p p' α with hD₁
  set D₂ := matchOut (q := q) p p' (PReg n q p p') n T - haarCE p p' (PReg n q p p') with hD₂
  have hnat : ∀ (V : Matrix α (PReg n q p p') ℂ)
      (Z : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ),
      D₁ (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V) * Z *
          ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V)ᴴ) =
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V) * D₂ Z *
          ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ V)ᴴ := by
    intro V Z
    simp only [hD₁, hD₂, LinearMap.sub_apply, matchOut_natural, haarCE_natural, Matrix.mul_sub, Matrix.sub_mul]
  have hhs : ∀ Z, hsN (D₂ Z) ≤ ((9 / 10 : ℝ) ^ T) ^ 2 * hsN Z := fun Z =>
    hsN_matchOut_sub_haarCE_le p p' _ hq hn T Z
  have htr : ∀ Z, (D₁ Z).trace = 0 := by
    intro Z
    simp only [hD₁, LinearMap.sub_apply, trace_sub, trace_matchOut, (isCondExp_haarCE p p' α).trace, sub_self]
  have hmain := tv_le_of_natural D₁ D₂ (pow_nonneg hκ0 T) hnat hhs htr hρ Ω M hM hsum
  have hconv : ∀ o, |(M o * matchOut p p' α n T ρ).trace.re - (M o * haarCE p p' α ρ).trace.re| =
      |(M o * D₁ ρ).trace.re| := by
    intro o
    simp only [hD₁, LinearMap.sub_apply, Matrix.mul_sub, trace_sub, Complex.sub_re]
  simp only [hconv]
  refine hmain.trans ?_
  have hN := card_preg_le (b := n) (by omega : 1 ≤ q) hpk
  have hc0 : (0 : ℝ) ≤ Fintype.card (PReg n q p p') := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt hN) hN hc0 (Real.sqrt_nonneg _))
    (pow_nonneg hκ0 T)

/-- **The forward errors of random matchings on a small system.** For all `q ≥ 2` there is `C > 0` such that
for all `k ≥ 2`, `n ≥ 2`, `0 < θ ≤ 1` there is `N₀ ≤ C (k n + log(1/θ))` with `AFwdLe (matchLaw n q T) k θ` for all
`T ≥ N₀`. -/
theorem aFwdLe_matchLaw_small (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (θ : ℝ), 2 ≤ k → 2 ≤ n → 0 < θ → θ ≤ 1 →
      ∃ N₀ : ℕ, (N₀ : ℝ) ≤ C * (k * n + Real.log (1 / θ)) ∧ ∀ T, N₀ ≤ T → AFwdLe (matchLaw n q T) k θ := by
  have hq1 : 1 ≤ q := by omega
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  set r : ℝ := Real.log (10 / 9) with hr
  have hr0 : 0 < r := Real.log_pos (by norm_num)
  set D : ℝ := (3 * Real.log q + 2) / r + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D, hD0, fun k n θ hk hn hθ hθ1 => ?_⟩
  set Λ := Real.log (1 / θ) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ hθ]; linarith)
  have hkn : (1 : ℝ) ≤ k * n := by
    have h1 : 1 ≤ k * n := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast h1
  set Y : ℝ := (3 / 2 * (k * n) * Real.log q + Λ) / r with hY
  have hY0 : 0 ≤ Y := by positivity
  refine ⟨⌈Y⌉₊, ?_, fun T hT => ?_⟩
  · have h1 := (Nat.ceil_lt_add_one hY0).le
    have h2 : Y ≤ (3 * Real.log q + 2) / r * (k * n + Λ) := by
      rw [hY, div_mul_eq_mul_div (3 * Real.log q + 2)]
      refine div_le_div_of_nonneg_right ?_ hr0.le
      nlinarith [mul_nonneg hlq.le hΛ0, mul_nonneg hlq.le (show (0 : ℝ) ≤ k * n by positivity)]
    have e : D * (k * n + Λ) = (3 * Real.log q + 2) / r * (k * n + Λ) + (k * n + Λ) := by
      rw [hD]; ring
    linarith
  · have herr : Real.sqrt ((q : ℝ) ^ (k * n)) * (q : ℝ) ^ (k * n) * (9 / 10) ^ T ≤ θ := by
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have hN : (0 : ℝ) < (q : ℝ) ^ (k * n) := by positivity
      have hlκ : Real.log (9 / 10) = -r := by
        rw [hr, ← Real.log_inv]
        norm_num
      have hpos : 0 < Real.sqrt ((q : ℝ) ^ (k * n)) * (q : ℝ) ^ (k * n) * (9 / 10) ^ T := by
        have := Real.sqrt_pos.2 hN
        positivity
      rw [← Real.log_le_log_iff hpos hθ, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (Real.sqrt_pos.2 hN).ne' hN.ne', Real.log_sqrt hN.le, Real.log_pow, Real.log_pow, hlκ]
      have hT' : Y ≤ T := (Nat.le_ceil Y).trans (by exact_mod_cast hT)
      rw [hY, div_le_iff₀ hr0] at hT'
      have hl1 : Λ = -Real.log θ := by rw [hΛ, one_div, Real.log_inv]
      rw [hl1] at hT'
      push_cast
      linarith
    intro p p' hpk
    rcases Nat.eq_zero_or_pos (p + p') with h0 | hr1
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ p' = 0 := by omega
      refine parErrLe_matchLaw_of_Drel 0 0 hθ.le fun α _ _ ρ hρ hpd => ?_
      refine (matchAvg_mono (G := fun _ => 2 * θ ^ 2) fun σ => ?_).trans (le_of_eq (matchAvg_const _))
      have h := secLe_zero_zero (n := n) (q := q) hq1 (matchSched σ) (t := 2 * θ ^ 2) (by positivity) α ρ hρ hpd
      rwa [haarCE_chanList] at h
    · refine parErrLe_matchLaw_of_matchOut p p' fun α Ω _ _ _ M hM hsum ρ hρ => ?_
      exact (tv_matchOut_le hq hpk hn T α Ω M hM hsum hρ).trans herr

end StrongKDesign

end

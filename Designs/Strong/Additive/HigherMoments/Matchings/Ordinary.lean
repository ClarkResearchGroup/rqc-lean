import Designs.Strong.Additive.HigherMoments.Matchings.OneState

/-!
# Random matchings: the ordinary sectors at rate `k log k`

In the sectors `p = 0` or `p' = 0`, `1 ≤ p + p' ≤ k`, for `n ≥ C log(2k)`, after `C k log(2k) log(2nk/t)` uniform
matching layers the relative entropy to the Haar average is at most `t`, on average over the layers, for every state
with any reference. No seed is needed.

## Main results

* **`matchAvg_Drel_ordinary`**: the average over the layers of `D(ρ_l‖Eρ)` is at most `t`;
* `Drel_matchOut_ordinary`: hence so is `D(Φ_T ρ‖Eρ)` for the averaged output `Φ_T ρ`;
* **`parErrLe_matchLaw_ordinary`**: `matchLaw n q T` has parallel error at most `θ` in these sectors for
  `T ≥ N₀`, `N₀ ≤ C k log(2k) log(2nk/θ)`.

Since the layers are independent, the bounds for all `T ≥ N₀` cover any number of further layers before or after.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Ordinary sectors of random matchings.** For all `q ≥ 2` and `γ > 0` there is `C > 0` such that for `k ≥ 2`,
`n ≥ max 2 (C log(2k))`, `0 < t ≤ 1` and `PathGapGe q k γ`: there is `N₀ ≤ C k log(2k) log(2nk/t)` such that for
every `T ≥ N₀`, every ordinary sector and every positive definite state, the average over `T` matching layers of the
relative entropy to the Haar average is at most `t`. -/
theorem matchAvg_Drel_ordinary (q : ℕ) (γ : ℝ) (hq : 2 ≤ q) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (t : ℝ), 2 ≤ k → 2 ≤ n → 0 < t → t ≤ 1 → PathGapGe q k γ →
      C * Real.log (2 * k) ≤ n →
      ∃ N₀ : ℕ, (N₀ : ℝ) ≤ C * k * Real.log (2 * k) * Real.log (2 * n * k / t) ∧
        ∀ T, N₀ ≤ T → ∀ p p', (p = 0 ∨ p' = 0) → 1 ≤ p + p' → p + p' ≤ k →
          ∀ (α : Type) [Fintype α] [DecidableEq α]
            (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ ∈ Rqc.stateSet (PReg n q p p' × α) →
              ρ.PosDef →
              matchAvg n T (fun l => Rqc.Drel (chanList p p' α l ρ) (haarCE p p' α ρ)) ≤ t := by
  have hq1 : 1 ≤ q := by omega
  set c₀ : ℝ := 24 * staticC q γ with hc₀
  have hc₀0 : 0 ≤ c₀ := mul_nonneg (by norm_num) (staticC_nonneg hq1 γ)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  set D : ℝ := (1 + c₀) * (1 + Real.log q) + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨max 36 D, lt_of_lt_of_le hD0 (le_max_right _ _), ?_⟩
  intro k n t hk hn2 ht ht1 hgap hnC
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set L := Real.log (2 * k) with hLdef
  set Λ := Real.log (2 * n * k / t) with hΛdef
  have hl2 := Real.log_two_gt_d9
  have hL1 : 1 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ 2 * k)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
    push_cast at h
    linarith
  have h8 : (8 : ℝ) ≤ 2 * n * k / t := by
    rw [le_div_iff₀ ht]
    nlinarith
  have hΛ1 : 1 ≤ Λ := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 8) h8
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h
    push_cast at h
    linarith
  set B := pfW q k with hBdef
  have hM := pfW_le_twelve_log hq hk
  rw [← hBdef, ← hLdef] at hM
  have hB1 : 1 ≤ B := le_trans (by norm_num) (le_max_left 5 _)
  have hn : 3 * B ≤ n := by
    have h1 : 36 * L ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hnC
    have h2 : (3 : ℝ) * B ≤ n := by linarith
    exact_mod_cast h2
  set c : ℝ := 2 * (staticC q γ * k * B) with hcdef
  have hs0 := staticC_nonneg hq1 γ
  have hc0 : 0 ≤ c := by positivity
  have hkL : 1 ≤ (k : ℝ) * L := by nlinarith
  have hcle : 1 + c ≤ (1 + c₀) * (k * L) := by
    have h1 : c ≤ c₀ * (k * L) := by
      have h2 : 0 ≤ 2 * staticC q γ * k := by positivity
      have h3 := mul_le_mul_of_nonneg_left hM h2
      have e1 : c = 2 * staticC q γ * k * B := by rw [hcdef]; ring
      have e2 : c₀ * (k * L) = 2 * staticC q γ * k * (12 * L) := by rw [hc₀]; ring
      rw [e1, e2]
      exact h3
    nlinarith
  set X : ℝ := 2 * (k : ℝ) * (n : ℝ) * Real.log q with hXdef
  have hX : 0 < X := by positivity
  have hXt : Real.log (X / t) ≤ (1 + Real.log q) * Λ := by
    have e : X / t = 2 * n * k / t * Real.log q := by rw [hXdef]; ring
    rw [e, Real.log_mul (by positivity) hlq.ne', ← hΛdef]
    have h1 := Real.log_le_self hlq.le
    nlinarith
  set N₀ := ⌈(1 + c) * ((1 + Real.log q) * Λ)⌉₊ with hN₀
  refine ⟨N₀, ?_, ?_⟩
  · have h0 : 0 ≤ (1 + c) * ((1 + Real.log q) * Λ) := by positivity
    have h1 := (Nat.ceil_lt_add_one h0).le
    have h2 : (1 + c) * ((1 + Real.log q) * Λ) ≤ (1 + c₀) * (k * L) * ((1 + Real.log q) * Λ) :=
      mul_le_mul_of_nonneg_right hcle (by positivity)
    have h3 : 1 ≤ (k : ℝ) * L * Λ := by nlinarith
    have h4 : (N₀ : ℝ) ≤ D * (k * L * Λ) := by
      refine h1.trans ?_
      have e : D * (k * L * Λ) = (1 + c₀) * (k * L) * ((1 + Real.log q) * Λ) + k * L * Λ := by
        rw [hD]; ring
      rw [e]
      exact add_le_add h2 h3
    refine h4.trans ?_
    have e : max 36 D * (k : ℝ) * L * Λ = max 36 D * (k * L * Λ) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  · intro T hT p p' hs hr hpk α _ _ ρ hρ hpd
    set x : ℕ → ℝ := fun s => matchAvg n s fun l => Rqc.Drel (chanList p p' α l ρ) (haarCE p p' α ρ) with hxdef
    have htr : ρ.trace.re = 1 := hρ.2
    have hx0' : x 0 = Rqc.Drel ρ (haarCE p p' α ρ) := by
      simp only [hxdef, matchAvg_zero]
      rfl
    have hE := isCondExp_haarCE (n := n) (q := q) p p' α
    have hx0 : 0 ≤ x 0 := by
      rw [hx0']
      exact Rqc.Drel_nonneg hpd.posSemidef (hE.posDef hpd) htr (by rw [hE.trace]; exact htr)
    have hxX : x 0 ≤ X := by
      rw [hx0']
      refine (Drel_haarCE_le_index_n p p' α hq1 hpd htr).trans ?_
      have hpk' : ((n * (p + p') : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
        rw [mul_comm (k : ℝ)]
        exact_mod_cast Nat.mul_le_mul_left n hpk
      rw [hXdef]
      nlinarith [mul_le_mul_of_nonneg_right hpk' hlq.le]
    have hstep : ∀ s < T, x (s + 1) ≤ c * (x s - x (s + 1)) + 0 := by
      intro s _
      have h1 : x (s + 1) ≤ 2 * matchAvg n (s + 1) (fun l => staticYH p p' α B (chanList p p' α l ρ)) := by
        rw [← matchAvg_const_mul]
        refine matchAvg_mono fun σ => ?_
        have h := Drel_haarCE_le_two_mul_staticYH (B := B) hq hs hpk le_rfl hn
          (posDef_chanList p p' α (matchSched σ) hpd) (by rw [trace_chanList]; exact htr)
        rwa [haarCE_chanList] at h
      have h2 := matchAvg_staticYH_succ_le (B := B) hq1 hγ hgap hr hpk hB1 hn hpd htr s
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (le_of_eq ?_))
      simp only [hcdef, hxdef]
      ring
    have hNbig : (1 + c) * Real.log (X / t) ≤ T := by
      refine (mul_le_mul_of_nonneg_left hXt (by linarith)).trans ?_
      exact (Nat.le_ceil _).trans (by exact_mod_cast hT)
    have h := Rqc.relax_rec_le_target hc0 le_rfl hX ht hx0 hxX hNbig hstep
    rwa [add_zero] at h

/-- The same for the averaged output `Φ_T ρ`. -/
theorem Drel_matchOut_ordinary (q : ℕ) (γ : ℝ) (hq : 2 ≤ q) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (t : ℝ), 2 ≤ k → 2 ≤ n → 0 < t → t ≤ 1 → PathGapGe q k γ →
      C * Real.log (2 * k) ≤ n →
      ∃ N₀ : ℕ, (N₀ : ℝ) ≤ C * k * Real.log (2 * k) * Real.log (2 * n * k / t) ∧
        ∀ T, N₀ ≤ T → ∀ p p', (p = 0 ∨ p' = 0) → 1 ≤ p + p' → p + p' ≤ k →
          ∀ (α : Type) [Fintype α] [DecidableEq α]
            (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ ∈ Rqc.stateSet (PReg n q p p' × α) →
              ρ.PosDef → Rqc.Drel (matchOut p p' α n T ρ) (haarCE p p' α ρ) ≤ t := by
  obtain ⟨C, hC, h⟩ := matchAvg_Drel_ordinary q γ hq hγ
  refine ⟨C, hC, fun k n t hk hn2 ht ht1 hgap hnC => ?_⟩
  obtain ⟨N₀, hN₀, hb⟩ := h k n t hk hn2 ht ht1 hgap hnC
  exact ⟨N₀, hN₀, fun T hT p p' hs hr hpk α _ _ ρ hρ hpd =>
    (Drel_matchOut_le p p' α T hpd).trans (hb T hT p p' hs hr hpk α ρ hρ hpd)⟩

/-- **The forward errors of random matchings in the ordinary sectors.** For all `q ≥ 2` and `γ > 0` there is `C > 0`
such that for `k ≥ 2`, `n ≥ max 2 (C log(2k))`, `0 < θ ≤ 1` and `PathGapGe q k γ`: there is
`N₀ ≤ C k log(2k) log(2nk/θ)` with `ParErrLe (matchLaw n q T) p p' θ` for all `T ≥ N₀` and all ordinary sectors. -/
theorem parErrLe_matchLaw_ordinary (q : ℕ) (γ : ℝ) (hq : 2 ≤ q) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (θ : ℝ), 2 ≤ k → 2 ≤ n → 0 < θ → θ ≤ 1 → PathGapGe q k γ →
      C * Real.log (2 * k) ≤ n →
      ∃ N₀ : ℕ, (N₀ : ℝ) ≤ C * k * Real.log (2 * k) * Real.log (2 * n * k / θ) ∧
        ∀ T, N₀ ≤ T → ∀ p p', (p = 0 ∨ p' = 0) → 1 ≤ p + p' → p + p' ≤ k →
          ParErrLe (matchLaw n q T) p p' θ := by
  obtain ⟨C, hC, h⟩ := matchAvg_Drel_ordinary q γ hq hγ
  refine ⟨2 * C, by positivity, fun k n θ hk hn2 hθ hθ1 hgap hnC => ?_⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlk : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  have hθ2 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1
  obtain ⟨N₀, hN₀, hb⟩ := h k n (θ ^ 2) hk hn2 (by positivity) hθ2 hgap
    (le_trans (mul_le_mul_of_nonneg_right (by linarith) hlk) hnC)
  refine ⟨N₀, hN₀.trans ?_, fun T hT p p' hs hr hpk => ?_⟩
  · have h4 : (1 : ℝ) ≤ 2 * n * k := by nlinarith
    have hlog : Real.log (2 * n * k / θ ^ 2) ≤ 2 * Real.log (2 * n * k / θ) := by
      have h0 : 0 ≤ Real.log (2 * n * k) := Real.log_nonneg h4
      rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) hθ.ne', Real.log_pow]
      push_cast
      linarith
    refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans (le_of_eq ?_)
    ring
  · refine parErrLe_matchLaw_of_Drel p p' hθ.le fun α _ _ ρ hρ hpd => ?_
    refine (hb T hT p p' hs hr hpk α ρ hρ hpd).trans ?_
    have := sq_nonneg θ
    linarith

end StrongKDesign

end

import Misc.Designs.Sharpenings.GridWeak.Final
import Misc.Designs.Sharpenings.TorusWeakRel.Asymptotics
import Misc.Designs.Sharpenings.TorusWeakRel.TorusGeom

/-!
# Brickwork on the periodic grid, weak relative error: the upper bound

`torus_upper`: depth `(1 + η) log (n/ε) / log (1/b)` is enough for a weak 2-design with relative error `ε`, if the side
is large. Here `b = decayRate q σ`.

The proof applies `isRelativeDesign_of_shells` to the periodic grid. A set in a small box keeps at most the weight
`C β ^ s` over the last `s` layers, where `β` is slightly above `b`. `exists_params` chooses the depths of the phases as
multiples of `log (n/ε)`.
-/

open Finset

noncomputable section

namespace StrongDesign.TorusWeak

open BlockEquilibration (pPrime pPrime_le_one)
open GridWeak (rad wt)
open StrongKDesign (torusBrickwork)

private theorem exists_nat_near {a : ℝ} (ha : 0 ≤ a) : ∃ k : ℕ, a ≤ k ∧ (k : ℝ) ≤ a + 1 :=
  ⟨⌈a⌉₊, Nat.le_ceil a, (Nat.ceil_lt_add_one ha).le⟩

/-- The parameters, for `Λ = log (n/ε)` and the weight `C exp (-γ ℓ s)` after `s` layers. -/
private theorem exists_params {D : ℕ} (hD : 1 ≤ D) {ℓ η γ : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (hγ0 : 0 < γ)
    (hγ : γ * (1 + η / 2) = 1 + η / 4) (C : ℝ) : ∃ x₀ K : ℝ, ∀ Λ ≥ x₀, 0 ≤ Λ ∧ ∃ w s m T₀ : ℕ,
      T₀ = 2 * D * (w + w) + s ∧ (T₀ : ℝ) ≤ (1 + η) * (Λ / ℓ) ∧ 2 * (rad m T₀ : ℝ) + 3 ≤ K * Λ ^ 2 ∧
      3 * (K * Λ ^ 2) ^ D * Real.exp (-(1 / 18)) ^ w ≤ 1 ∧ Real.exp Λ * (1 / 3) ^ m ≤ 1 / 8 ∧
      Real.exp Λ * (72 * C * Real.exp (-(γ * ℓ)) ^ s) ≤ 1 := by
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.2 hD
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ℓ⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    exact inv_pos.2 hℓ
  have hℓu : ℓ * u = 1 := by rw [hu, mul_inv_cancel₀ hℓ.ne']
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 + η) * u := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 41 + 38 * a := ⟨_, rfl⟩
  -- the first two phases have `w = c Λ` periods each
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = η / 16 * u / D := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact div_pos (mul_pos (by linarith only [hη]) hu0) hD0
  have hcD : D * c = η / 16 * u := by
    rw [hc]
    exact mul_div_cancel₀ _ hD0.ne'
  obtain ⟨x₁, h₁⟩ := poly_le_exp (by positivity : 0 < c / 18) (3 * K ^ D) (2 * D)
  obtain ⟨x₂, h₂⟩ := poly_le_exp (by positivity : 0 < η / 4) (72 * C) 0
  refine ⟨max (max x₁ x₂) (max 1 ((4 * D + 2) * 4 * ℓ / η)), K, fun Λ hΛ => ?_⟩
  have hΛx₁ : x₁ ≤ Λ := (le_max_left _ _).trans ((le_max_left _ _).trans hΛ)
  have hΛx₂ : x₂ ≤ Λ := (le_max_right _ _).trans ((le_max_left _ _).trans hΛ)
  have hΛ1 : 1 ≤ Λ := (le_max_left _ _).trans ((le_max_right _ _).trans hΛ)
  have hΛ2 : (4 * D + 2) * 4 * ℓ / η ≤ Λ := (le_max_right _ _).trans ((le_max_right _ _).trans hΛ)
  have hΛ0 : 0 < Λ := by linarith only [hΛ1]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Λ * u := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    positivity
  have hxℓ : x * ℓ = Λ := by rw [hx, mul_assoc, mul_comm u ℓ, hℓu, mul_one]
  have hxD : (4 * D + 2) * 4 ≤ η * x := by
    rw [div_le_iff₀ hη] at hΛ2
    have h := mul_le_mul_of_nonneg_right hΛ2 hu0.le
    rw [mul_assoc _ ℓ u, hℓu, mul_one] at h
    rw [hx]
    linarith only [h]
  obtain ⟨w, hw1, hw2⟩ := exists_nat_near (mul_pos hc0 hΛ0).le
  obtain ⟨s, hs1, hs2⟩ := exists_nat_near (by positivity : 0 ≤ (1 + η / 2) * x)
  obtain ⟨m, hm1, hm2⟩ := exists_nat_near (by linarith only [hΛ0] : 0 ≤ Λ + 7)
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℕ, T₀ = 2 * D * (w + w) + s := ⟨_, rfl⟩
  have hT : (T₀ : ℝ) ≤ (1 + η) * x := by
    have h1 := mul_le_mul_of_nonneg_left hw2 hD0.le
    have h2 : D * (c * Λ) = η / 16 * x := by
      rw [← mul_assoc, hcD, hx]
      ring
    have h3 : (T₀ : ℝ) = 2 * D * (w + w) + s := by exact_mod_cast hT₀
    rw [mul_add, h2] at h1
    rw [h3]
    linarith only [h1, hs2, hxD]
  refine ⟨hΛ0.le, w, s, m, T₀, hT₀, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [div_eq_mul_inv, ← hu, ← hx]
  · have hTa : (T₀ : ℝ) ≤ a * Λ := by
      refine hT.trans (le_of_eq ?_)
      rw [ha, hx]
      ring
    have h1 : (m : ℝ) ≤ 9 * Λ := by linarith only [hm2, hΛ1]
    have h2 : 2 * (T₀ : ℝ) + 2 ≤ 2 * (a * Λ) + 2 := by linarith only [hTa]
    have hT0 : (0 : ℝ) ≤ T₀ := Nat.cast_nonneg _
    have h3 := mul_le_mul h1 h2 (by linarith only [hT0]) (by linarith only [hΛ0] : 0 ≤ 9 * Λ)
    have h4 : Λ ≤ Λ ^ 2 := by nlinarith only [hΛ1]
    have h5 := mul_le_mul_of_nonneg_left h4 ha0.le
    have h6 : (rad m T₀ : ℝ) = 1 + m * (2 * T₀ + 2) + T₀ := by
      exact_mod_cast (rfl : rad m T₀ = 1 + m * (2 * T₀ + 2) + T₀)
    rw [h6, hK]
    linarith only [h3, hTa, h4, h5, hΛ1]
  · have h1 := h₁ Λ hΛx₁
    have h2 : 3 * (K * Λ ^ 2) ^ D = 3 * K ^ D * Λ ^ (2 * D) := by rw [mul_pow, ← pow_mul, ← mul_assoc]
    rw [h2, ← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith only [hw1])
  · have h1 : (1 / 3 : ℝ) ^ m ≤ Real.exp (m * -1) := by
      rw [Real.exp_nat_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ m
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (by linarith only [Real.exp_one_lt_d9])
    have h2 : Real.exp (-7) ≤ 1 / 8 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp (7 : ℝ)])
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_trans ?_ h2)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hm1])
  · have h1 := h₂ Λ hΛx₂
    rw [pow_zero, mul_one] at h1
    have h2 := mul_le_mul_of_nonneg_right hs1 (mul_pos hγ0 hℓ).le
    have h3 : (1 + η / 2) * x * (γ * ℓ) = (1 + η / 4) * Λ := by
      rw [← hγ, ← hxℓ]
      ring
    rw [h3] at h2
    rw [← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith only [h2])

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-- **Upper bound**: depth `(1 + η) log (n/ε) / log (1/b)` is enough, `b = decayRate q σ`, `n = L ^ D`. -/
theorem torus_upper (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → Even L → 0 < ε → ε ≤ 1 → Real.log (1 / ε) ^ 3 ≤ L →
      (1 + η) * (Real.log ((L : ℝ) ^ D / ε) / Real.log (1 / decayRate q σ)) ≤ T →
      ApproxDesign.IsRelativeDesign (ApproxDesign.circuitLaw q (torusBrickwork L D T σ).get) 2 ε := by
  have hb0 := decayRate_pos hq hD hσ
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (1 / decayRate q σ) := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    exact Real.log_pos ((one_lt_div hb0).2 (decayRate_lt_one hq hD hσ))
  have hbℓ : decayRate q σ = Real.exp (-ℓ) := by rw [hℓ, one_div, Real.log_inv, neg_neg, Real.exp_log hb0]
  -- the rate `β = exp (-γ ℓ)`, slightly above the decay rate
  have hη2 : 0 < 1 + η / 2 := by linarith only [hη]
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (1 + η / 4) / (1 + η / 2) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by
    rw [hγ]
    exact div_pos (by linarith only [hη]) hη2
  have hγ1 : γ < 1 := by
    rw [hγ, div_lt_one hη2]
    linarith only [hη]
  have hγη : γ * (1 + η / 2) = 1 + η / 4 := by
    rw [hγ]
    exact div_mul_cancel₀ _ hη2.ne'
  have hβ : decayRate q σ < Real.exp (-(γ * ℓ)) := by
    rw [hbℓ]
    refine Real.exp_lt_exp.2 ?_
    have h := mul_lt_mul_of_pos_right hγ1 hℓ0
    linarith only [h]
  obtain ⟨C, hC, hsup⟩ := exists_sup_le hq hD hσ hβ
  obtain ⟨x₀, K, hpar⟩ := exists_params (by omega : 1 ≤ D) hℓ0 hη hγ0 hγη C
  obtain ⟨L₀, hL₀⟩ := exists_side (by omega : 1 ≤ D) K x₀
  refine ⟨max L₀ 2, fun L T ε hL he hε hε1 hlog hT => ?_⟩
  obtain ⟨hΛ, hKL⟩ := hL₀ L ((le_max_left _ _).trans hL) ε hε hε1 hlog
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  haveI : NeZero L := ⟨by omega⟩
  rw [← hℓ] at hT
  obtain ⟨Λ, hΛe⟩ : ∃ Λ, Λ = Real.log ((L : ℝ) ^ D / ε) := ⟨_, rfl⟩
  rw [← hΛe] at hT hΛ hKL
  have hn : (L : ℝ) ^ D = ε * Real.exp Λ := by
    rw [hΛe, Real.exp_log (div_pos (pow_pos hL0 D) hε)]
    exact (mul_div_cancel₀ _ hε.ne').symm
  obtain ⟨hΛ0, w, s, m, T₀, hT₀, hT₀le, hB, hw, hm, hs⟩ := hpar Λ hΛ
  obtain ⟨B, hBe⟩ : ∃ B, B = K * Λ ^ 2 := ⟨_, rfl⟩
  rw [← hBe] at hB hw hKL
  have hB0 : 0 ≤ B := by
    have h : (0 : ℝ) ≤ rad m T₀ := Nat.cast_nonneg _
    linarith only [h, hB]
  have hrL : 2 * rad m T₀ + 3 ≤ L := by exact_mod_cast hB.trans hKL
  -- the first two phases
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp1 : pPrime q ≤ 1 := pPrime_le_one (by linarith only [hq2])
  have hp9 : 1 / 9 ≤ pPrime q := by
    have h1 : 1 / 3 ≤ ((q : ℝ) - 1) / (q + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [hq2])]
      linarith only [hq2]
    unfold pPrime
    nlinarith only [h1]
  have hw₂ : 3 * B ^ D * (1 - pPrime q / 2) ^ w ≤ 1 := by
    have h1 : (1 - pPrime q / 2) ^ w ≤ Real.exp (-(1 / 18)) ^ w :=
      pow_le_pow_left₀ (by linarith only [hp1]) (by linarith only [hp9, Real.add_one_le_exp (-(1 / 18) : ℝ)]) w
    exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (pow_nonneg hB0 D))).trans hw
  have hw₁ : (1 - pPrime q) ^ w * B ^ D ≤ 1 / 3 := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hp1] : 0 ≤ 1 - pPrime q)
      (by linarith only [hp9] : 1 - pPrime q ≤ 1 - pPrime q / 2) w) (pow_nonneg hB0 D)
    linarith only [h, hw₂]
  -- the last `s` layers
  obtain ⟨θ, hθe⟩ : ∃ θ, θ = C * Real.exp (-(γ * ℓ)) ^ s := ⟨_, rfl⟩
  have hs' : Real.exp Λ * (72 * θ) ≤ 1 := by rwa [hθe, ← mul_assoc 72 C]
  have hθ0 : 0 ≤ θ := by
    rw [hθe]
    positivity
  have hθ1 : θ ≤ 1 / 6 := by
    have h := mul_le_mul_of_nonneg_right (Real.one_le_exp hΛ0) (by linarith only [hθ0] : 0 ≤ 72 * θ)
    linarith only [h, hs', hθ0]
  have hsr : s ≤ rad m T₀ := by
    have h1 : s ≤ T₀ := by
      rw [hT₀]
      exact Nat.le_add_left _ _
    refine h1.trans ?_
    unfold rad
    exact Nat.le_add_left _ _
  have hbox : 2 * (rad m T₀ - s + s) + 1 ≤ L := by omega
  have hwt : ∀ x, ∀ A : Finset (Fin (L ^ D)), A.Nonempty → A ⊆ (torusGeom he hD hσ).box x (rad m T₀ - s) →
      wt q ((List.range' (2 * D * (w + w)) s).flatMap (torusGeom he hD hσ).lay) A ≤ θ := by
    intro x A _ hA
    rw [torusGeom_box] at hA
    rw [torusGeom_lay, hθe]
    exact (wt_tslab_le hq he hσ (w + w) s hbox hA).trans (hsup s)
  have hsum : ∑ _x : Fin (L ^ D), (9 * θ + (1 / 3) ^ m) ≤ ε / 4 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, hn]
    have h1 := mul_le_mul_of_nonneg_left hm hε.le
    have h2 := mul_le_mul_of_nonneg_left hs' hε.le
    linarith only [h1, h2]
  have hTT : T₀ ≤ T := by exact_mod_cast hT₀le.trans hT
  have h := GridWeak.isRelativeDesign_of_shells (torusGeom he hD hσ) hq (GridD.two_le_pow (by omega) hL2) (by omega)
    (by omega) hT₀ hTT hB hKL hw₁ hw₂ (fun _ => θ) hwt (fun _ => hθ1) hε hε1 hsum
  rw [torusGeom_lay] at h
  exact h

end StrongDesign.TorusWeak

end

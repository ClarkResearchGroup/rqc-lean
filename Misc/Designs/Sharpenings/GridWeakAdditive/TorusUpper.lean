import Misc.Designs.Sharpenings.GridWeakAdditive.Fold
import Misc.Designs.Sharpenings.GridWeakAdditive.Reverse
import Misc.Designs.Sharpenings.TorusWeakRel.Upper

/-!
# Brickwork on the periodic grid, weak additive error: the upper bound

`torusAdditive_upper`: depth `(1 + η) log (n/ε²) / (2 log (1/b))` is enough for a weak 2-design with additive error
`ε`, if the side is large. Here `b = decayRate q σ`, which is the same for the reversed order of the layers.

The proof applies `isWeakDesign_of_shells` to the periodic grid, and `isWeakDesign_append` to the layers that are left.
A set in a small box keeps at most the weight `C β ^ s` over `s` layers, forwards or backwards, where `β` is slightly
above `b`. `exists_params` chooses the depths of the phases as multiples of `log (n/ε²)`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open TorusWeak (Paired decayRate supWeight tslab torusGeom torusGeom_lay torusGeom_box wt_tslab_le exists_sup_le
  decayRate_pos decayRate_lt_one exists_side poly_le_exp)
open BlockEquilibration (pPrime pPrime_le_one)
open GridWeak (rad wt flatMap_range'_add)
open StrongKDesign (torusBrickwork)
open ApproxDesign (IsWeakDesign circuitLaw)

private theorem exists_nat_near {a : ℝ} (ha : 0 ≤ a) : ∃ k : ℕ, a ≤ k ∧ (k : ℝ) ≤ a + 1 :=
  ⟨⌈a⌉₊, Nat.le_ceil a, (Nat.ceil_lt_add_one ha).le⟩

/-- The parameters, for `Λ = log (n/ε²)` and the weight `C exp (-γ ℓ s)` after `s` layers. -/
private theorem exists_params {D : ℕ} (hD : 1 ≤ D) {ℓ η γ : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (hγ0 : 0 < γ)
    (hγ : γ * (1 + η / 2) = 1 + η / 4) (C : ℝ) : ∃ x₀ K : ℝ, 0 ≤ K ∧ ∀ Λ ≥ x₀, 0 ≤ Λ ∧ ∃ w P m M : ℕ,
      M = w + w + P ∧ ((2 * D * M : ℕ) : ℝ) ≤ (1 + η) * (Λ / (2 * ℓ)) ∧
      2 * (rad m (2 * (2 * D * M)) : ℝ) + 3 ≤ K * Λ ^ 2 ∧
      3 * (K * Λ ^ 2) ^ D * Real.exp (-(1 / 18)) ^ w ≤ 1 ∧ Real.exp Λ * (1 / 3) ^ m ≤ 1 / 8 ∧
      Real.exp Λ * (72 * (C * Real.exp (-(γ * ℓ)) ^ (2 * D * P) * (C * Real.exp (-(γ * ℓ)) ^ (2 * D * M)))) ≤ 1 := by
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
  have hK0 : 0 ≤ K := by
    rw [hK]
    linarith only [ha0]
  -- the first two phases have `w = c Λ` periods each
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = η / 32 * u / D := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact div_pos (mul_pos (by linarith only [hη]) hu0) hD0
  have hcD : D * c = η / 32 * u := by
    rw [hc]
    exact mul_div_cancel₀ _ hD0.ne'
  obtain ⟨x₁, h₁⟩ := poly_le_exp (by positivity : 0 < c / 18) (3 * K ^ D) (2 * D)
  obtain ⟨x₂, h₂⟩ := poly_le_exp (by positivity : 0 < η / 4) (72 * C ^ 2) 0
  refine ⟨max (max x₁ x₂) (max 1 (48 * D * ℓ / η)), K, hK0, fun Λ hΛ => ?_⟩
  have hΛx₁ : x₁ ≤ Λ := (le_max_left _ _).trans ((le_max_left _ _).trans hΛ)
  have hΛx₂ : x₂ ≤ Λ := (le_max_right _ _).trans ((le_max_left _ _).trans hΛ)
  have hΛ1 : 1 ≤ Λ := (le_max_left _ _).trans ((le_max_right _ _).trans hΛ)
  have hΛ2 : 48 * D * ℓ / η ≤ Λ := (le_max_right _ _).trans ((le_max_right _ _).trans hΛ)
  have hΛ0 : 0 < Λ := by linarith only [hΛ1]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Λ * u := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    positivity
  have hxℓ : x * ℓ = Λ := by rw [hx, mul_assoc, mul_comm u ℓ, hℓu, mul_one]
  have hx2 : Λ / (2 * ℓ) = x / 2 := by
    rw [hx, hu]
    ring
  have hxD : 48 * D ≤ η * x := by
    rw [div_le_iff₀ hη] at hΛ2
    have h := mul_le_mul_of_nonneg_right hΛ2 hu0.le
    rw [mul_assoc _ ℓ u, hℓu, mul_one] at h
    rw [hx]
    linarith only [h]
  obtain ⟨w, hw1, hw2⟩ := exists_nat_near (mul_pos hc0 hΛ0).le
  obtain ⟨P, hP1, hP2⟩ := exists_nat_near (by positivity : 0 ≤ (1 + η / 2) * x / (4 * D))
  obtain ⟨m, hm1, hm2⟩ := exists_nat_near (by linarith only [hΛ0] : 0 ≤ Λ + 7)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = w + w + P := ⟨_, rfl⟩
  have h4D : (4 * D : ℝ) * ((1 + η / 2) * x / (4 * D)) = (1 + η / 2) * x :=
    mul_div_cancel₀ _ (by positivity)
  have hNP1 : (1 + η / 2) * x / 2 ≤ ((2 * D * P : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 4 * D)
    rw [h4D] at h
    push_cast
    linarith only [h]
  have hNP2 : ((2 * D * P : ℕ) : ℝ) ≤ (1 + η / 2) * x / 2 + 2 * D := by
    have h := mul_le_mul_of_nonneg_left hP2 (by positivity : (0 : ℝ) ≤ 2 * D)
    have e : (2 * D : ℝ) * ((1 + η / 2) * x / (4 * D) + 1) = (4 * D) * ((1 + η / 2) * x / (4 * D)) / 2 + 2 * D := by
      ring
    rw [e, h4D] at h
    push_cast
    exact h
  have hNPM : ((2 * D * P : ℕ) : ℝ) ≤ ((2 * D * M : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.mul_le_mul_left _ (by omega))
  have hNM : ((2 * D * M : ℕ) : ℝ) ≤ (1 + η) * x / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hw2 (by positivity : (0 : ℝ) ≤ 4 * D)
    have h2 : (4 * D : ℝ) * (c * Λ + 1) = η / 8 * x + 4 * D := by
      rw [mul_add, ← mul_assoc, mul_assoc 4 (D : ℝ), hcD, hx]
      ring
    have h3 : ((2 * D * M : ℕ) : ℝ) = 4 * D * w + ((2 * D * P : ℕ) : ℝ) := by
      rw [hM]
      push_cast
      ring
    rw [h2] at h1
    rw [h3]
    linarith only [h1, hNP2, hxD]
  refine ⟨hΛ0.le, w, P, m, M, hM, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx2]
    exact hNM.trans (le_of_eq (by ring))
  · obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℕ, T₀ = 2 * (2 * D * M) := ⟨_, rfl⟩
    rw [← hT₀]
    have hTa : (T₀ : ℝ) ≤ a * Λ := by
      have e : (T₀ : ℝ) = 2 * ((2 * D * M : ℕ) : ℝ) := by rw [hT₀, Nat.cast_mul 2, Nat.cast_ofNat]
      have e' : a * Λ = (1 + η) * x := by
        rw [ha, hx]
        ring
      rw [e, e']
      linarith only [hNM]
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
    have hsum : (1 + η / 2) * x ≤ ((2 * D * P + 2 * D * M : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      linarith only [hNP1, hNPM]
    have h2 := mul_le_mul_of_nonneg_right hsum (mul_pos hγ0 hℓ).le
    have h3 : (1 + η / 2) * x * (γ * ℓ) = (1 + η / 4) * Λ := by
      rw [← hγ, ← hxℓ]
      ring
    rw [h3] at h2
    have e : C * Real.exp (-(γ * ℓ)) ^ (2 * D * P) * (C * Real.exp (-(γ * ℓ)) ^ (2 * D * M)) =
        C ^ 2 * Real.exp (-(γ * ℓ)) ^ (2 * D * P + 2 * D * M) := by
      rw [pow_add]
      ring
    rw [e, ← mul_assoc 72, ← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith only [h2])

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

theorem torusAdditive_upper (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → Even L → 0 < ε → ε ≤ 1 → Real.log (1 / ε) ^ 3 ≤ L →
      (1 + η) * (Real.log ((L : ℝ) ^ D / ε ^ 2) / (2 * Real.log (1 / decayRate q σ))) ≤ T →
      IsWeakDesign (circuitLaw q (torusBrickwork L D T σ).get) 2 ε := by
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
  obtain ⟨x₀, K, hK0, hpar⟩ := exists_params (by omega : 1 ≤ D) hℓ0 hη hγ0 hγη C
  obtain ⟨L₀, hL₀⟩ := exists_side (by omega : 1 ≤ D) (4 * K) x₀
  refine ⟨max L₀ 2, fun L T ε hL he hε hε1 hlog hT => ?_⟩
  obtain ⟨hΛ', hKL'⟩ := hL₀ L ((le_max_left _ _).trans hL) ε hε hε1 hlog
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have : NeZero L := ⟨by omega⟩
  rw [← hℓ] at hT
  -- `Λ = log (n/ε²)` lies between `log (n/ε)` and twice this number
  obtain ⟨Λ, hΛe⟩ : ∃ Λ, Λ = Real.log ((L : ℝ) ^ D / ε ^ 2) := ⟨_, rfl⟩
  rw [← hΛe] at hT
  have hLD : (0 : ℝ) < (L : ℝ) ^ D := pow_pos hL0 D
  have hε2 : (0 : ℝ) < ε ^ 2 := pow_pos hε 2
  have e1 : Real.log ((L : ℝ) ^ D / ε) = Real.log ((L : ℝ) ^ D) - Real.log ε := Real.log_div hLD.ne' hε.ne'
  have e2 : Λ = Real.log ((L : ℝ) ^ D) - 2 * Real.log ε := by
    rw [hΛe, Real.log_div hLD.ne' hε2.ne', Real.log_pow ε 2, Nat.cast_ofNat]
  have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  have hlogL : 0 ≤ Real.log ((L : ℝ) ^ D) :=
    Real.log_nonneg (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L)))
  have hle1 : Real.log ((L : ℝ) ^ D / ε) ≤ Λ := by linarith only [e1, e2, hlogε]
  have hle2 : Λ ≤ 2 * Real.log ((L : ℝ) ^ D / ε) := by linarith only [e1, e2, hlogL]
  have hn : (L : ℝ) ^ D = ε ^ 2 * Real.exp Λ := by
    rw [hΛe, Real.exp_log (div_pos hLD hε2)]
    exact (mul_div_cancel₀ _ hε2.ne').symm
  obtain ⟨hΛ0, w, P, m, M, hM, hMT, hB, hw, hm, hs⟩ := hpar Λ (hΛ'.trans hle1)
  obtain ⟨B, hBe⟩ : ∃ B, B = K * Λ ^ 2 := ⟨_, rfl⟩
  rw [← hBe] at hB hw
  have hKL : B ≤ (L : ℝ) := by
    have h := pow_le_pow_left₀ hΛ0 hle2 2
    have h' := mul_le_mul_of_nonneg_left h hK0
    rw [hBe]
    linarith only [h', hKL']
  have hB0 : 0 ≤ B := by
    have h : (0 : ℝ) ≤ rad m (2 * (2 * D * M)) := Nat.cast_nonneg _
    linarith only [h, hB]
  have hrL : 2 * rad m (2 * (2 * D * M)) + 3 ≤ L := by exact_mod_cast hB.trans hKL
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
  -- the weights over `P` periods and over `M` periods
  obtain ⟨θ₁, hθ₁⟩ : ∃ θ, θ = C * Real.exp (-(γ * ℓ)) ^ (2 * D * P) := ⟨_, rfl⟩
  obtain ⟨θ₂, hθ₂⟩ : ∃ θ, θ = C * Real.exp (-(γ * ℓ)) ^ (2 * D * M) := ⟨_, rfl⟩
  rw [← hθ₁, ← hθ₂] at hs
  have hθ0 : 0 ≤ θ₁ * θ₂ := by
    rw [hθ₁, hθ₂]
    positivity
  have hθ6 : θ₁ * θ₂ ≤ 1 / 6 := by
    have h := mul_le_mul_of_nonneg_right (Real.one_le_exp hΛ0) (by linarith only [hθ0] : 0 ≤ 72 * (θ₁ * θ₂))
    linarith only [h, hs, hθ0]
  have hNPM : 2 * D * P ≤ 2 * D * M := Nat.mul_le_mul_left _ (by omega)
  have hNMr : 2 * D * M ≤ rad m (2 * (2 * D * M)) := by
    unfold rad
    omega
  have hbox : ∀ s ≤ 2 * D * M, 2 * (rad m (2 * (2 * D * M)) - s + s) + 1 ≤ L := fun s hs => by omega
  -- forwards
  have hfw : ∀ (k Q : ℕ), 2 * D * Q ≤ 2 * D * M → ∀ x, ∀ A : Finset (Fin (L ^ D)),
      A ⊆ (torusGeom he hD hσ).box x (rad m (2 * (2 * D * M)) - 2 * D * Q) →
      wt q ((List.range' (2 * D * k) (2 * D * Q)).flatMap (torusGeom he hD hσ).lay) A ≤
        C * Real.exp (-(γ * ℓ)) ^ (2 * D * Q) := by
    intro k Q hQ x A hA
    rw [torusGeom_box] at hA
    rw [torusGeom_lay]
    exact (wt_tslab_le hq he hσ k _ (hbox _ hQ) hA).trans (hsup _)
  -- backwards
  have hbw : ∀ Q : ℕ, 2 * D * Q ≤ 2 * D * M → ∀ x, ∀ A : Finset (Fin (L ^ D)),
      A ⊆ (torusGeom he hD hσ).box x (rad m (2 * (2 * D * M)) - 2 * D * Q) →
      wt q ((List.range (2 * D * Q)).flatMap (torusGeom he hD hσ).lay).reverse A ≤
        C * Real.exp (-(γ * ℓ)) ^ (2 * D * Q) := by
    intro Q hQ x A hA
    rw [torusGeom_box] at hA
    rw [torusGeom_lay, List.range_eq_range']
    have hτ := paired_revOrder hσ
    have e : wt q (tslab L D σ 0 (2 * D * Q)).reverse A = wt q (tslab L D (revOrder σ) 0 (2 * D * Q)) A :=
      schedAct_tslab_reverse he hσ Q _ A
    refine e.le.trans ?_
    have h := wt_tslab_le hq he hτ 0 _ (hbox _ hQ) hA
    rw [Nat.mul_zero] at h
    rw [supWeight_eq_of_paired hτ hσ] at h
    exact h.trans (hsup _)
  have hsum : ∑ _x : Fin (L ^ D), (9 * (θ₁ * θ₂) + (1 / 3) ^ m) ≤ ε ^ 2 / 4 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, hn]
    have h1 := mul_le_mul_of_nonneg_left hm hε2.le
    have h2 := mul_le_mul_of_nonneg_left hs hε2.le
    linarith only [h1, h2]
  have h := isWeakDesign_of_shells (torusGeom he hD hσ) hq (GridD.two_le_pow (by omega) hL2) (by omega) (by omega)
    (w₁ := w) (w₂ := w) (P := P) (M := M) (m := m) (B := B) (ε := ε) hM hB hKL hw₁ hw₂ (fun _ => θ₁) (fun _ => θ₂)
    (fun x A _ hA => hθ₁ ▸ hfw (w + w) P hNPM x A hA)
    (fun x A _ hA => hθ₁ ▸ hbw P hNPM x A hA)
    (fun x A _ hA => by
      have h := hfw 0 M le_rfl x A hA
      rwa [Nat.mul_zero, ← List.range_eq_range', ← hθ₂] at h)
    (fun x A _ hA => hθ₂ ▸ hbw M le_rfl x A hA)
    (fun _ => hθ6) hε hε1 hsum
  -- the remaining layers
  have hTT : 2 * D * M ≤ T := by exact_mod_cast hMT.trans hT
  have h' := isWeakDesign_append (by omega : 1 ≤ q) _
    ((List.range' (2 * D * M) (T - 2 * D * M)).flatMap (torusGeom he hD hσ).lay) h
  have hsplit : (List.range (2 * D * M)).flatMap (torusGeom he hD hσ).lay ++
      (List.range' (2 * D * M) (T - 2 * D * M)).flatMap (torusGeom he hD hσ).lay =
      (List.range T).flatMap (torusGeom he hD hσ).lay := by
    have h := flatMap_range'_add (torusGeom he hD hσ).lay 0 (2 * D * M) (T - 2 * D * M)
    rw [Nat.zero_add, Nat.add_sub_cancel' hTT] at h
    rw [List.range_eq_range', List.range_eq_range']
    exact h.symm
  rw [hsplit, torusGeom_lay] at h'
  exact h'

end StrongDesign.GridAdditive

end

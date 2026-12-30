import Misc.Designs.Sharpenings.GridStrongAdd.Lower
import Misc.Designs.Sharpenings.GridStrongBounds.Front
import Misc.Designs.Sharpenings.GridStrongBounds.Statement

/-!
# Strong additive error on the grid: the lower bound on the depth

In a strong design the support chain from a corner meets every set of `J` targets with probability close to
`1 - q^(-2 J)` (`GridFront.sum_hit_ge_of_isStrongDesign`). For targets next to the opposite corner and depth `c D L` this
probability is exponentially small in `L` (`corner_hit_le`).
-/

noncomputable section

namespace StrongDesign.GridBounds

open Real
open StrongDesign (brickwork IsBrickOrder)
open ApproxDesign (IsStrongDesign circuitLaw)
open GridSpeed (dig)

private theorem mul_exp_neg_le {C δ N y : ℝ} (hδ : 0 < δ) (hN : 0 < N) (h : N * C ≤ δ * y) :
    C * Real.exp (-y) ≤ δ / N := by
  have h0 := (Real.exp_pos (-y)).le
  have e1 : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e2 : y ≤ Real.exp y := by linarith only [Real.add_one_le_exp y]
  have e3 := mul_le_mul_of_nonneg_right h h0
  have e4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 h0) hδ.le
  rw [e1] at e4
  rw [le_div_iff₀ hN]
  linarith only [e3, e4]

theorem not_isStrongDesign_of_front {q D : ℕ} {σ : ℕ → Fin D × Fin 2} {s c δ : ℝ} (hq : 2 ≤ q) (hD : 1 ≤ D)
    (hσ : IsBrickOrder D σ) (hs : 0 < s) (_hc : 0 ≤ c) (hcs : c * log (hitRate q s) < s) (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ L T k : ℕ, L₀ ≤ L → 2 ≤ k → (T : ℝ) ≤ c * D * L →
      ¬ IsStrongDesign (circuitLaw q (brickwork L D T σ).get) k (1 - δ) := by
  -- `J` targets, so many that a Haar random unitary rarely misses all of them
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by linarith only [hδ])
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hJ' : 1 / (q : ℝ) ^ (2 * J) < δ / 4 := by
    refine lt_of_le_of_lt ?_ hJ
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : (2 : ℝ) ^ J ≤ (q : ℝ) ^ (2 * J) :=
      (pow_le_pow_left₀ (by norm_num) hq' J).trans
        (pow_le_pow_right₀ (by linarith only [hq']) (by omega))
    rw [_root_.one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) h1
  have h4J : 0 < 4 * ((J : ℝ) + 1) := by positivity
  have hr1 := one_le_hitRate hq s
  have hr0 : 0 < hitRate q s := zero_lt_one.trans_le hr1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (hitRate q s) := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]
    exact Real.log_nonneg hr1
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = s - c * ℓ := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg, hℓ]
    linarith only [hcs]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (2 * Real.exp (s * (J + 2))) ^ D := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact pow_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) D
  obtain ⟨L₁, hL₁⟩ := exists_nat_ge (4 * ((J : ℝ) + 1) * C / (δ * g))
  refine ⟨max L₁ (J + 2), fun L T k hL hk hT hdes => ?_⟩
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL2 : J + 2 ≤ L := (le_max_right _ _).trans hL
  have hn : 2 ≤ L ^ D := (by omega : 2 ≤ L).trans (Nat.le_self_pow (by omega) L)
  obtain ⟨i₀⟩ : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin (L ^ D), ∀ i, dig u i = 0 := by
    refine ⟨finFunctionFinEquiv fun _ : Fin D => (⟨0, by omega⟩ : Fin L), fun i => ?_⟩
    exact GridWeak.dg_equiv (fun _ : Fin D => (⟨0, by omega⟩ : Fin L)) i
  -- the targets, on the diagonal next to the opposite corner
  obtain ⟨p, hp⟩ : ∃ p : Fin J → Fin (L ^ D), ∀ j i, dig (p j) i = L - 1 - j.1 := by
    refine ⟨fun j => finFunctionFinEquiv fun _ : Fin D => (⟨L - 1 - j.1, by omega⟩ : Fin L), fun j i => ?_⟩
    exact GridWeak.dg_equiv (fun _ : Fin D => (⟨L - 1 - j.1, by omega⟩ : Fin L)) i
  have hinj : Function.Injective p := fun j j' h => by
    have h1 := hp j i₀
    have h2 := hp j' i₀
    have h3 := j.2
    have h4 := j'.2
    rw [h, h2] at h1
    exact Fin.ext (by omega)
  have hcard : (Finset.univ.image p).card = J := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  -- each target is rarely reached
  have hhit : ∀ v : Fin (L ^ D), (∀ i, L ≤ dig v i + J + 1) →
      hitProb q (brickwork L D T σ) {u} v ≤ δ / (4 * ((J : ℝ) + 1)) := fun v hv => by
    refine (corner_hit_le hq hσ hs.le T J hu hv).trans ?_
    have r1 : hitRate q s ^ T = Real.exp (T * ℓ) := by
      rw [Real.exp_nat_mul, hℓ, Real.exp_log hr0]
    have r2 : (T : ℝ) * ℓ ≤ c * D * L * ℓ := mul_le_mul_of_nonneg_right hT hℓ0
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have r3 : g * L ≤ g * L * D := le_mul_of_one_le_right (mul_nonneg hg0.le (Nat.cast_nonneg L)) hD1
    have r4 : g * L * D = s * D * L - c * D * L * ℓ := by
      rw [hg]
      ring
    have r5 : (T : ℝ) * ℓ + -(s * D * L) ≤ -(g * L) := by linarith only [r2, r3, r4]
    have r6 : 4 * ((J : ℝ) + 1) * C ≤ δ * (g * L) := by
      have h1 : 4 * ((J : ℝ) + 1) * C / (δ * g) ≤ L := hL₁.trans (by exact_mod_cast hL1)
      rw [div_le_iff₀ (mul_pos hδ hg0)] at h1
      linarith only [h1]
    calc hitRate q s ^ T * (2 * Real.exp (s * (J + 2))) ^ D * Real.exp (-(s * D * L))
        = C * Real.exp (T * ℓ + -(s * D * L)) := by
          rw [r1, ← hC, Real.exp_add]
          ring
      _ ≤ C * Real.exp (-(g * L)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 r5) hC0
      _ ≤ δ / (4 * ((J : ℝ) + 1)) := mul_exp_neg_le hδ h4J r6
  have h1 := GridFront.sum_hit_ge_of_isStrongDesign hq hn hk hdes u (Finset.univ.image p) (Or.inl rfl)
  have h2 : ∀ v ∈ Finset.univ.image p,
      suppEx q (brickwork L D T σ) (fun φ => if v ∈ φ {u} then (1 : ℝ) else 0) ≤ δ / (4 * ((J : ℝ) + 1)) := by
    intro v hv
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hv
    refine hhit v fun i => ?_
    have h3 := hp j i
    have h4 := j.2
    rw [hj] at h3
    omega
  have h3 := h1.trans (Finset.sum_le_card_nsmul _ _ _ h2)
  rw [hcard, nsmul_eq_mul] at h3
  have h4 : (J : ℝ) * (δ / (4 * ((J : ℝ) + 1))) ≤ δ / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ h4J (by norm_num)]
    linarith only [hδ]
  linarith only [h3, h4, hJ', hδ]

theorem hitRate_eq (q : ℕ) (s : ℝ) : hitRate q s = 2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * cosh s := by
  unfold hitRate coefP
  ring

/-- At `q = 2`, `s = log 4` the factor of one layer is `17/5`. -/
theorem qubit_rate : (1.13 : ℝ) * log (hitRate 2 (log 4)) < log 4 := by
  have h1 : hitRate 2 (Real.log 4) = 17 / 5 := by
    unfold hitRate coefP
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have h2 : ((17 : ℝ) / 5) ^ 113 < 4 ^ 100 := by norm_num
  have h3 := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h3
  rw [h1, show (1.13 : ℝ) = 113 / 100 by norm_num]
  linarith only [h3]

/-- **Proof of `GridStrongAddFrontLower`.** -/
theorem gridStrongAddFrontLower : StrongKDesign.GridStrongAddFrontLower :=
  ⟨fun q _ _ s _ _ hq hD hσ hs hc hcs hδ =>
      not_isStrongDesign_of_front hq hD hσ hs hc (by rw [hitRate_eq q s]; exact hcs) hδ,
    fun _ _ _ hD hσ hδ =>
      not_isStrongDesign_of_front le_rfl hD hσ (log_pos (by norm_num)) (by norm_num) qubit_rate hδ⟩

end StrongDesign.GridBounds

end

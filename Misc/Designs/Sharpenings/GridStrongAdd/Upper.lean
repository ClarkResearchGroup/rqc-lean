import Misc.Designs.Sharpenings.GridStrongAdd.Hit

/-!
# Strong 2-designs from grid brickwork at the depth `L / speed`

The grid is cut into boxes of side of order `x`, where `x = L^(1/(D+2))`. By `miss_target_le` the support chain from one
site has a site in any given box after `(1 / speed + η / 2) L` layers, up to a probability of order `exp (-2 x)`. A
number of further periods proportional to `L = x^(D+2)` removes the rest (`GridSpeed.siteLag_le_of_tiles`), since
`L / x^D = x²` is large compared to `x`.

## Main results

* `siteLag_small`: the support coupling is at most `exp (-x) / 2` after `(1 / speed + η) L` layers.
* `isStrongDesign_of_depth`: depth `(1 / min v w + η) L` gives a strong 2-design with error `exp (-x)`, where `v` and
  `w` are the speeds of the two directions of time.
-/

open Finset

noncomputable section

namespace StrongDesign.GridFront

open GridSpeed (dig cnt miss siteLag_le_of_tiles)
open GridWeak (slab box)

variable {n q L D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-- The scale `x = L^(1/(D+2))`: it is large, and `L^D exp (-x)` is small. -/
private theorem exists_scale (D : ℕ) (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ x : ℝ,
    (L : ℝ) ^ (1 / ((D : ℝ) + 2)) = x ∧ 1 ≤ x ∧ K ≤ x ∧ x ^ (D + 2) = L ∧ x * x ≤ L ∧
      (L : ℝ) ^ D * Real.exp (-x) ≤ ε := by
  have hy : (0 : ℝ) < 1 / ((D : ℝ) + 2) := by positivity
  have h1 : Filter.Tendsto (fun L : ℕ => (L : ℝ) ^ (1 / ((D : ℝ) + 2))) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero ((D + 2) * D)).comp h1).eventually_lt_const hε
  have h3 := h2.and ((h1.eventually (Filter.eventually_ge_atTop 1)).and
    (h1.eventually (Filter.eventually_ge_atTop K)))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 h3
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨h4, h5, h6⟩ := hL₀ L hL
  have h7 : ((L : ℝ) ^ (1 / ((D : ℝ) + 2))) ^ (D + 2) = L := by
    have h8 := Real.rpow_inv_natCast_pow (x := (L : ℝ)) (n := D + 2) (Nat.cast_nonneg L) (by omega)
    have h9 : (1 : ℝ) / ((D : ℝ) + 2) = ((D + 2 : ℕ) : ℝ)⁻¹ := by rw [one_div, Nat.cast_add, Nat.cast_ofNat]
    rw [h9]
    exact h8
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (L : ℝ) ^ (1 / ((D : ℝ) + 2)) := ⟨_, rfl⟩
  have h4' : x ^ ((D + 2) * D) * Real.exp (-x) < ε := by
    rw [hx]
    exact h4
  have h5' : 1 ≤ x := by
    rw [hx]
    exact h5
  have h6' : K ≤ x := by
    rw [hx]
    exact h6
  rw [← hx] at h7
  rw [pow_mul, h7] at h4'
  refine ⟨x, hx.symm, h5', h6', h7, ?_, h4'.le⟩
  calc x * x = x ^ 2 := (sq x).symm
    _ ≤ x ^ (D + 2) := pow_le_pow_right₀ h5' (by omega)
    _ = L := h7

/-- The support coupling of the layers `a, …, a + T - 1` from the probability `δ` to miss a box of side `2 h + 2` and
`R` periods, as in `GridSpeed.siteLag_brick_le`. -/
private theorem siteLag_slab_le (hq : 2 ≤ q) (hσ : IsBrickOrder D σ) {a T R h : ℕ} (hT : 2 * D * R ≤ T) {δ : ℝ}
    (hδ : 0 ≤ δ) (u : Fin (L ^ D))
    (hH : ∀ j ≤ R, ∀ b : Fin D → ℕ, (∀ i, b i + 1 < L) → ∀ Q : Finset (Fin (L ^ D)),
      (∀ x, (∀ i, b i ≤ dig x i + h ∧ dig x i ≤ b i + h + 1) → x ∈ Q) →
        miss q (slab L D σ (a + 2 * D * j) (T - 2 * D * j)) {u} Q ≤ δ) :
    siteLag q (slab L D σ a T) u ≤ ((L ^ D : ℕ) : ℝ) * (δ + ((L ^ D : ℕ) : ℝ) *
      Real.exp (-(1 / (16 * (((2 * (2 * h + 2)) ^ D : ℕ) : ℝ)))) ^ R) := by
  have hw : 0 < 2 * h + 2 := by omega
  have h0 : slab L D σ a T = slab L D σ (a + 2 * D * 0) (T - 2 * D * 0) := by
    rw [mul_zero, add_zero, Nat.sub_zero]
  rw [h0]
  refine siteLag_le_of_tiles hq (τ := GridSpeed.tile (2 * h + 2)) (GridSpeed.card_tile_le hw)
    (B := fun j => slab L D σ (a + 2 * D * j) (2 * D))
    (F := fun j => slab L D σ (a + 2 * D * j) (T - 2 * D * j)) (fun j hj => ?_) (fun j _ => ?_) hδ
    (fun j hj x hx => ?_)
  · have h1 := Nat.mul_le_mul_left (2 * D) (show j + 1 ≤ R from hj)
    have h2 : 2 * D * (j + 1) = 2 * D * j + 2 * D := by ring
    rw [h2] at h1
    have h3 : T - 2 * D * j = 2 * D + (T - (2 * D * j + 2 * D)) := by omega
    change slab L D σ (a + 2 * D * j) (T - 2 * D * j) =
      slab L D σ (a + 2 * D * j) (2 * D) ++ slab L D σ (a + 2 * D * (j + 1)) (T - 2 * D * (j + 1))
    rw [h2, h3, slab_add L σ (a + 2 * D * j) (2 * D) (T - (2 * D * j + 2 * D)), ← add_assoc a (2 * D * j) (2 * D)]
  · -- the layers from `s` on are the first period of the shifted order
    obtain ⟨s, hs⟩ : ∃ s, s = a + 2 * D * j := ⟨_, rfl⟩
    have hσ' : IsBrickOrder D fun t => σ (s + t) := by
      refine ⟨fun t => ?_, fun b => GridSpeed.exists_layer hσ s b⟩
      change σ (s + (t + 2 * D)) = σ (s + t)
      rw [← add_assoc]
      exact hσ.1 (s + t)
    have h1 := GridSpeed.isGridDWindow_layers (L := L) hσ'
      (G := fun t => brickLayer L D (σ (s + t)).1 (σ (s + t)).2)
      (fun t => ⟨GridDBrick.brickLayer_pairwise _ _, fun _ => Iff.rfl⟩) 0
    rw [mul_zero] at h1
    have h2 : slab L D σ s (2 * D) = slab L D (fun t => σ (s + t)) 0 (2 * D) :=
      slab_congr L fun k _ => congrArg (fun r => σ (s + r)) (zero_add k).symm
    have h3 : IsGridDWindow L D (slab L D σ s (2 * D)) := by
      rw [h2]
      exact h1
    change GridSpeed.Connects (GridSpeed.tile (2 * h + 2)) (slab L D σ (a + 2 * D * j) (2 * D))
    rw [← hs]
    exact GridSpeed.connects_tile h3 _
  · have hL : 2 * h + 2 ≤ L := by
      by_contra hc
      obtain ⟨y, hy⟩ := hx
      refine hy (funext fun i => ?_)
      simp [GridSpeed.tile, GridSpeed.tl, Nat.div_eq_of_lt (show L < 2 * h + 2 by omega)]
    obtain ⟨t, ht⟩ : ∃ t, t = GridSpeed.tile (2 * h + 2) x := ⟨_, rfl⟩
    have hbox : ∀ i, (t i + 1) * (2 * h + 2) ≤ L := fun i => by
      rw [ht]
      exact GridSpeed.tl_add_one_mul_le hw hL _
    have hc : ∀ i, t i * (2 * h + 2) + h + 1 < L := fun i => by
      have := hbox i
      rw [add_mul, one_mul] at this
      omega
    refine hH j hj (fun i => t i * (2 * h + 2) + h) hc _ fun y hy => ?_
    refine mem_filter.2 ⟨mem_univ y, ?_⟩
    rw [← ht]
    refine funext fun i => ?_
    have hy' : t i * (2 * h + 2) + h ≤ dig y i + h ∧ dig y i ≤ t i * (2 * h + 2) + h + h + 1 := hy i
    obtain ⟨y1, y2⟩ := hy'
    exact GridSpeed.tl_eq hw (hbox i) (by omega) (by omega)

theorem siteLag_small (hq : 2 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) (hv : 0 < speed q D σ) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ a T : ℕ, (1 / speed q D σ + η) * L ≤ T → ∀ u : Fin (L ^ D),
      siteLag q (slab L D σ a T) u ≤ Real.exp (-(L : ℝ) ^ (1 / ((D : ℝ) + 2))) / 2 := by
  obtain ⟨c, hc, L₁, hmiss⟩ := miss_target_le hq hD hσ hv (half_pos hη)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith only [hD1]
  have h4D : (0 : ℝ) < 4 * D := by positivity
  obtain ⟨c₁, hc₁0, hc₁⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ 4 * D * c₁ = η :=
    ⟨η / (4 * D), div_pos hη h4D, by rw [mul_div_assoc', mul_div_cancel_left₀ _ h4D.ne']⟩
  obtain ⟨L₂, hL₂⟩ := exists_scale D (max (2 / c) (96 * 40 ^ D / c₁)) (ε := 1 / (42 * (D : ℝ))) (by positivity)
  refine ⟨max L₁ L₂, fun L hL a T hT u => ?_⟩
  obtain ⟨x, hx, hx1, hxK, hxL, hsq, hρ⟩ := hL₂ L ((le_max_right _ _).trans hL)
  have hmiss' := hmiss L ((le_max_left _ _).trans hL)
  rw [hx]
  have hx0 : 0 < x := by linarith only [hx1]
  have hxc : 2 / c ≤ x := (le_max_left _ _).trans hxK
  have hxc₁ : 96 * 40 ^ D / c₁ ≤ x := (le_max_right _ _).trans hxK
  -- the number of periods
  obtain ⟨R, hR⟩ : ∃ R, R = ⌊c₁ * L⌋₊ := ⟨_, rfl⟩
  have hR1 : (R : ℝ) ≤ c₁ * L := by
    rw [hR]
    exact Nat.floor_le (by positivity)
  have hR2 : c₁ * L - 1 < (R : ℝ) := by
    rw [hR]
    exact Nat.sub_one_lt_floor _
  have h2D : 0 ≤ 2 * (D : ℝ) := by positivity
  have hDR : 2 * (D : ℝ) * R ≤ η / 2 * L := by
    have h1 := mul_le_mul_of_nonneg_left hR1 h2D
    have h2 : 2 * (D : ℝ) * (c₁ * L) = 4 * D * c₁ * L / 2 := by ring
    rw [hc₁] at h2
    linarith only [h1, h2]
  have hT1 : 1 / speed q D σ * L + η * L ≤ T := by
    rw [← add_mul]
    exact hT
  have hv1 : 0 ≤ 1 / speed q D σ * L := mul_nonneg (one_div_pos.2 hv).le (Nat.cast_nonneg L)
  have hηL : 0 ≤ η * L := mul_nonneg hη.le (Nat.cast_nonneg L)
  have hRT : 2 * D * R ≤ T := by
    have h1 : ((2 * D * R : ℕ) : ℝ) ≤ T := by
      push_cast
      linarith only [hDR, hT1, hv1, hηL]
    exact_mod_cast h1
  -- the boxes
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈x⌉₊ := ⟨_, rfl⟩
  have hm1 : x ≤ m := by
    rw [hm]
    exact Nat.le_ceil x
  have hm2 : (m : ℝ) ≤ 2 * x := by
    have h1 := (Nat.ceil_lt_add_one hx0.le).le
    rw [← hm] at h1
    linarith only [h1, hx1]
  obtain ⟨h, hh⟩ : ∃ h, h = 4 * m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-x) := ⟨_, rfl⟩
  have he0 : 0 < e := by
    rw [he]
    exact Real.exp_pos _
  have hee : Real.exp (-(2 * x)) = e * e := by
    rw [he, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have heee : Real.exp (-(3 * x)) = e * e * e := by
    rw [he, ← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have hbox : (7 : ℝ) / 2 ^ (h + 1) ≤ 7 * (e * e) := by
    have h16 : Real.exp 2 ≤ 16 := by
      have h1 := Real.exp_one_lt_three
      have h2 := Real.exp_pos 1
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith only [h1, h2, mul_pos h2 (sub_pos.2 h1)]
    have e1 : Real.exp (2 * x) ≤ 2 ^ (h + 1) := by
      calc Real.exp (2 * x) ≤ Real.exp (m * 2) := Real.exp_le_exp.2 (by linarith only [hm1])
        _ = Real.exp 2 ^ m := by rw [Real.exp_nat_mul]
        _ ≤ 16 ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h16 m
        _ = 2 ^ (4 * m) := by
          rw [pow_mul]
          norm_num
        _ ≤ 2 ^ (h + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (7 : ℝ) / 2 ^ (h + 1) ≤ 7 / Real.exp (2 * x) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) e1
      _ = 7 * (e * e) := by rw [← hee, Real.exp_neg, div_eq_mul_inv]
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = (2 * (2 * h + 2)) ^ D := ⟨_, rfl⟩
  have hb0 : (0 : ℝ) < b := by
    rw [hb]
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 40 ^ D := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by
    rw [hE]
    exact one_le_pow₀ (by norm_num)
  have hb1 : (b : ℝ) ≤ E * x ^ D := by
    rw [hb, hh, hE]
    push_cast
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ D
    linarith only [hm2, hx1]
  have hRb : 48 * (b * x) ≤ (R : ℝ) := by
    obtain ⟨y, hy⟩ : ∃ y, y = E * (x ^ D * x) := ⟨_, rfl⟩
    have hy1 : 1 ≤ y := by
      rw [hy]
      exact one_le_mul_of_one_le_of_one_le hE1 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx1) hx1)
    have h1 : (b : ℝ) * x ≤ y := by
      calc (b : ℝ) * x ≤ E * x ^ D * x := mul_le_mul_of_nonneg_right hb1 hx0.le
        _ = y := by
          rw [hy]
          ring
    have h3 : 96 * E ≤ x * c₁ := by
      rw [hE]
      exact (div_le_iff₀ hc₁0).1 hxc₁
    have h2 : 96 * y ≤ c₁ * L := by
      calc 96 * y = 96 * E * (x ^ D * x) := by
            rw [hy]
            ring
        _ ≤ x * c₁ * (x ^ D * x) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = c₁ * x ^ (D + 2) := by ring
        _ = c₁ * L := by rw [hxL]
    linarith only [h1, h2, hR2, hy1]
  -- the three terms
  have hpow : Real.exp (-(1 / (16 * (b : ℝ)))) ^ R ≤ e * e * e := by
    rw [← heee, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [mul_neg, neg_le_neg_iff, mul_one_div, le_div_iff₀ (by positivity)]
    linarith only [hRb]
  have hcL : Real.exp (-(c * L)) ≤ e * e := by
    rw [← hee]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc 2 * x ≤ x * c * x := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 hxc) hx0.le
      _ = c * (x * x) := by ring
      _ ≤ c * L := mul_le_mul_of_nonneg_left hsq hc.le
  have key := siteLag_slab_le (a := a) (h := h) hq hσ hRT
    (δ := D * (7 / 2 ^ (h + 1)) + Real.exp (-(c * L))) (by positivity) u fun j hj p hp Q hQ => by
      have h1 : (j : ℝ) ≤ R := by exact_mod_cast hj
      have h2 := mul_le_mul_of_nonneg_left h1 h2D
      have h3 : 2 * D * j ≤ T := (Nat.mul_le_mul_left _ hj).trans hRT
      refine hmiss' (a + 2 * D * j) (T - 2 * D * j) h ?_ u p hp Q hQ
      rw [add_mul, Nat.cast_sub h3]
      push_cast
      linarith only [h2, hDR, hT1]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (L : ℝ) ^ D := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    positivity
  rw [← hb, Nat.cast_pow, ← hP] at key
  have hsum : P * (D * (7 / 2 ^ (h + 1)) + Real.exp (-(c * L)) + P * Real.exp (-(1 / (16 * (b : ℝ)))) ^ R) ≤
      P * (D * (7 * (e * e)) + e * e + P * (e * e * e)) :=
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hbox hD0.le) hcL)
      (mul_le_mul_of_nonneg_left hpow hP0)) hP0
  obtain ⟨t, ht⟩ : ∃ t, t = P * e := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact mul_nonneg hP0 he0.le
  rw [← hP, ← he, ← ht, le_div_iff₀ (by positivity)] at hρ
  have ht1 : t ≤ D * t := le_mul_of_one_le_left ht0 hD1
  have ht2 : t * t ≤ t := mul_le_of_le_one_left ht0 (by linarith only [hρ, ht1])
  refine (key.trans hsum).trans ?_
  rw [← he]
  calc P * (D * (7 * (e * e)) + e * e + P * (e * e * e)) = (7 * (D * t) + t + t * t) * e := by
        rw [ht]
        ring
    _ ≤ 1 / 2 * e := mul_le_mul_of_nonneg_right (by linarith only [hρ, ht1, ht2]) he0.le
    _ = e / 2 := by ring

private theorem lastSched_cases {N : ℕ} (Q : Query) (S : List (Edge N)) :
    lastSched Q S = S.reverse ∨ lastSched Q S = S := by
  cases Q
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem isStrongDesign_of_depth (hq : 2 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ)
    (hv : 0 < min (speed q D σ) (speed q D (backOrder D σ))) {η : ℝ} (hη : 0 < η) : ∃ L₀ : ℕ, ∀ L T : ℕ, L₀ ≤ L →
    (1 / min (speed q D σ) (speed q D (backOrder D σ)) + η) * L ≤ T →
      ApproxDesign.IsStrongDesign (ApproxDesign.circuitLaw q (brickwork L D T σ).get) 2
        (Real.exp (-(L : ℝ) ^ (1 / ((D : ℝ) + 2)))) := by
  obtain ⟨L₁, h₁⟩ := siteLag_small hq hD hσ (lt_of_lt_of_le hv (min_le_left _ _)) hη
  obtain ⟨L₂, h₂⟩ := siteLag_small hq hD (isBrickOrder_back hσ) (lt_of_lt_of_le hv (min_le_right _ _)) hη
  obtain ⟨L₃, h₃⟩ := exists_scale D (38 * D / η) (ε := 1) one_pos
  refine ⟨max (max L₁ L₂) (max L₃ 2), fun L T hL hT => ?_⟩
  have hL1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL2 : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL3 : L₃ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL4 : 2 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hTa : ∀ v : ℝ, min (speed q D σ) (speed q D (backOrder D σ)) ≤ v → (1 / v + η) * L ≤ T := fun v hle =>
    (mul_le_mul_of_nonneg_right (add_le_add (one_div_le_one_div_of_le hv hle) (le_refl η))
      (Nat.cast_nonneg L)).trans hT
  have h₁' := h₁ L hL1 0 T (hTa _ (min_le_left _ _))
  have h₂' := h₂ L hL2 ((2 * D - 1) * (T - 1)) T (hTa _ (min_le_right _ _))
  obtain ⟨x, hx, hx1, hxK, -, hsq, hρ⟩ := h₃ L hL3
  rw [hx] at h₁' h₂' ⊢
  have hx0 : 0 < x := by linarith only [hx1]
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hn : 2 ≤ L ^ D := GridD.two_le_pow hD hL4
  have hNZ : NeZero q := ⟨by omega⟩
  -- both directions of time
  have hlag : ∀ (Q : Query) (u : Fin (L ^ D)),
      siteLag q (lastSched Q (brickwork L D T σ)) u ≤ Real.exp (-x) / 2 := by
    intro Q u
    rcases lastSched_cases Q (brickwork L D T σ) with h | h
    · have h4 : siteLag q (brickwork L D T σ).reverse u =
          siteLag q (slab L D (backOrder D σ) ((2 * D - 1) * (T - 1)) T) u := suppEx_reverse q L hD hσ T _
      rw [h, h4]
      exact h₂' u
    · rw [h, brickwork_eq_slab]
      exact h₁' u
  -- the number of windows
  obtain ⟨N, hN⟩ : ∃ N, N = T / (2 * D) := ⟨_, rfl⟩
  have hW : HasWindows (brickwork L D T σ).get N IsWindow := by
    rw [hN]
    exact hasWindows_mono (fun B hB => GridD.isWindow_of_gridD (by omega) hB)
      (GridDBrick.hasWindows_brickwork hσ (List.ofFn_get _))
  have hNx : 18 * x ≤ N := by
    have h1 : T < 2 * D * (N + 1) := by
      rw [hN]
      exact Nat.lt_mul_div_succ T (by omega)
    have h2 : (T : ℝ) < ((2 * D * (N + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    have h3 : η * L ≤ T := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg L)) hT
      linarith only [(one_div_pos.2 hv).le]
    have h4 : 38 * (D : ℝ) * x ≤ T := by
      calc 38 * (D : ℝ) * x ≤ x * η * x := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).1 hxK) hx0.le
        _ = η * (x * x) := by ring
        _ ≤ η * L := mul_le_mul_of_nonneg_left hsq hη.le
        _ ≤ T := h3
    have h5 : (D : ℝ) * (38 * x) < D * (2 * (N + 1)) := by linarith only [h2, h4]
    have h6 := lt_of_mul_lt_mul_left h5 hD0.le
    linarith only [h6, hx1]
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ N := by linarith only [hNx, hx1]
    exact_mod_cast h1
  refine (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe _ 2 _).2 ?_
  refine StrongKDesign.sErrLe_lawAvg_two_iff.2 fun Q₁ Q₂ α _ _ y => ?_
  by_cases hQ : Q₁.forward = Q₂.forward
  · refine (FixedSchedule.advantage_same_le_of_windows hq hn _ hW Q₁ Q₂ hQ y).trans ?_
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hth : 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2 ≤ Real.exp (-(1 / 9)) := by
      refine le_trans ?_ (show (8 : ℝ) / 9 ≤ _ by linarith only [Real.add_one_le_exp (-(1 / 9 : ℝ))])
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hq']
    have h1 := pow_le_pow_left₀ (by positivity) hth N
    have h2 : Real.exp (-(1 / 9)) ^ N ≤ Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith only [hNx, hx0])
    rw [Nat.cast_pow]
    calc ((L : ℝ) ^ D - 1) * (4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2) ^ N ≤
          (L : ℝ) ^ D * (Real.exp (-x) * Real.exp (-x)) :=
          mul_le_mul (by linarith only) (h1.trans h2) (by positivity) (by positivity)
      _ = (L : ℝ) ^ D * Real.exp (-x) * Real.exp (-x) := by ring
      _ ≤ 1 * Real.exp (-x) := mul_le_mul_of_nonneg_right hρ (Real.exp_pos _).le
      _ = Real.exp (-x) := one_mul _
  · have hT1 : EveryTouched (brickwork L D T σ).get := Grid.everyTouched_of hn _ hN1 hW
    exact (advantage_opposite_le_of_touched (S := brickwork L D T σ) hq (by omega) hT1 hQ (hlag Q₂) y).trans_eq
      (by ring)

end StrongDesign.GridFront

end

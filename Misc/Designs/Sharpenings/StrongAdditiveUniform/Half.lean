import Designs.Weak.Relative.HigherMoments.Brickwork.ProjectionCost
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Good
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Reassembly

/-!
# One half of the circuit

For a circuit with the properties `Circuit.Good` and `n ≥ exp (A (k + log(1/θ)))` sites, `t₁ + t₂ + A u k log(2k) (k + log(1/θ))`
steps have a small error in every sector with at most `k` copies. The leading terms `t₁` and `t₂` do not depend on `k`.

## Main results

* `Circuit.Good.sector_err`: the error of all sectors, in the trace norm;
* `Circuit.Good.aFwdLe`: the parallel error of all sectors.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.RoundsAux

/-- Without copies the Haar average is the identity. -/
theorem haarCE_zero_copies {n q : ℕ} {α : Type} [Fintype α] [DecidableEq α] (X : SecOp n q 0 0 α) : haarCE 0 0 α X = X := by
  rw [haarCE_eq_regionCE_univ, regionCE_zero_copies]

/-- Without copies a circuit does nothing. -/
theorem Circuit.run_zero_copies {n q : ℕ} {𝒞 : Circuit n} {α : Type} [Fintype α] [DecidableEq α] (T : ℕ)
    (X : SecOp n q 0 0 α) : 𝒞.run q 0 0 α T X = X := by
  have h : ∀ l : List (Edge n), chanList 0 0 α l X = X := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih => rw [chanList_cons, gateCE_eq_regionCE_pair, regionCE_zero_copies, ih]
  show (𝒞.many T).ch q 0 0 α X = X
  rw [SiteLaw.ch_apply]
  have hw := (𝒞.many T).wt_sum
  simp only [h]
  rw [← Finset.sum_smul, hw, one_smul]

/-- **The error of all sectors** is at most `16 exp (-L)`. -/
theorem Circuit.Good.sector_err {q : ℕ} (hq : 2 ≤ q) {C : ℝ} (hC : 1 ≤ C) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (n : ℕ) (𝒞 : Circuit n) (u t₁ t₂ β z a : ℝ), 𝒞.Good q u t₁ t₂ C β z a → ∀ (k : ℕ) (L : ℝ), 2 ≤ k → (k : ℝ) ≤ L →
      Real.exp (A * L) ≤ n → ∃ T : ℕ, (T : ℝ) ≤ t₁ + t₂ + A * u * (k * Real.log (2 * k) * L) ∧
        (∀ (r r' : ℕ), (r + 1) + (r' + 1) ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : SecOp n q (r + 1) (r' + 1) α),
          ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → harmProj n q (r + 1) (r' + 1) α * ρ = ρ →
            ∃ t ≤ T, ApproxDesign.traceNorm (𝒞.err t ρ) ≤ 16 * Real.exp (-L)) ∧
        ∀ p : ℕ, 1 ≤ p → p ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : SecOp n q p 0 α),
          ρ ∈ Rqc.stateSet (PReg n q p 0 × α) → ∃ t ≤ T, ApproxDesign.traceNorm (𝒞.err t ρ) ≤ 16 * Real.exp (-L) := by
  obtain ⟨A₀, h, hA₀, hh, hmix⟩ := Circuit.Good.smoothMixes hq hC
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 2 * C * (C * (h + 6)) := ⟨_, rfl⟩
  have hC0 : 0 < C := by linarith only [hC]
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact mul_nonneg (by linarith only [hC]) (mul_nonneg hC0.le (by linarith only [hh]))
  have hCw : 0 ≤ C * (w + 2) := mul_nonneg hC0.le (by linarith only [hw0])
  have hCh : 0 ≤ C * (h + 6) := mul_nonneg hC0.le (by linarith only [hh])
  refine ⟨A₀ + 28 + (h + 5) + 5 * (C * (w + 2)) + 2 * (C * (h + 6)) + 8 * C + 2, by linarith only [hA₀, hh, hCw, hCh, hC], ?_⟩
  intro n 𝒞 u t₁ t₂ β z a G k L hk hkL hn
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 2 ≤ L := hk2.trans hkL
  have hL0 : 0 < L := by linarith only [hL]
  have hu0 : 0 < u := by linarith only [G.one_le_u]
  have hCu0 : 0 < C * u := mul_pos hC0 hu0
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by linarith only [hq2])
  have hlz : 0 ≤ Real.log (1 / z) := le_trans (by positivity) G.le_log_z
  have hlqC : Real.log q ≤ C := by linarith only [G.a_ge, G.a_le, hlq, hlz]
  have big : ∀ c : ℝ, c ≤ A₀ + 28 + (h + 5) + 5 * (C * (w + 2)) + 2 * (C * (h + 6)) + 8 * C + 2 → Real.exp (c * L) ≤ n :=
    fun c hc => (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc hL0.le)).trans hn
  have hnA := big A₀ (by linarith only [hh, hCw, hCh, hC])
  have hn14 := big 14 (by linarith only [hA₀, hh, hCw, hCh, hC])
  have hn28 := big 28 (by linarith only [hA₀, hh, hCw, hCh, hC])
  have hnh := big (h + 5) (by linarith only [hA₀, hCw, hCh, hC])
  have hnw := (le_exp_self _).trans (big (4 * (C * (w + 2))) (by linarith only [hA₀, hh, hCw, hCh, hC]))
  have hnC := (le_exp_self _).trans (big (C * (h + 6)) (by linarith only [hA₀, hh, hCw, hCh, hC]))
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn14
  have e3 : Real.exp (-(3 * L)) ≤ 1 / 100 := by
    have e6 : (100 : ℝ) ≤ Real.exp 6 := by
      have h1 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
        (show (2.7 : ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 6)
    refine (Real.exp_le_exp.2 (show -(3 * L) ≤ -6 by linarith only [hL])).trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith only [e6]
  have e2 : Real.exp (-(2 * L)) ≤ 1 / 5 := by
    refine (Real.exp_le_exp.2 (show -(2 * L) ≤ -4 by linarith only [hL])).trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith only [Real.add_one_le_exp (4 : ℝ)]
  have e1 : Real.exp (-L) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith only [Real.add_one_le_exp L, hL]
  have hkk : (k : ℝ) * k ≤ Real.exp (2 * L) := by
    have h1 := hkL.trans (le_exp_self L)
    refine (mul_le_mul h1 h1 (Nat.cast_nonneg k) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  have hn2k : 16 * ((k : ℝ) * k) ≤ n := by
    have h1 : Real.exp (2 * L) ≤ Real.exp (-(3 * L)) * n := by
      refine le_trans (le_trans (Real.exp_le_exp.2 ?_) (Real.exp_add (-(3 * L)) (14 * L)).le)
        (mul_le_mul_of_nonneg_left hn14 (Real.exp_pos _).le)
      linarith only [hL0]
    have h2 := mul_le_mul_of_nonneg_right e3 hn0.le
    linarith only [h1, h2, hkk, hn0]
  have hn2k' : 2 * k ^ 2 ≤ n := by
    have h1 : 2 * (k : ℝ) ^ 2 ≤ n := by
      rw [pow_two]
      linarith only [hn2k, mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg k) (α := ℝ)]
    exact_mod_cast h1
  obtain ⟨R, hR⟩ : ∃ R, R = k * Real.log (2 * k) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    have h1 : Real.log 4 ≤ Real.log (2 * k) := Real.log_le_log (by norm_num) (by linarith only [hk2])
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h3 : 1 ≤ Real.log (2 * k) := by linarith only [h1, h2, Real.log_two_gt_d9]
    rw [hR]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hk2]) h3
  have hR2 : R ≤ 2 * Real.exp (2 * L) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * k by linarith only [hk2])
    have h2 := mul_le_mul_of_nonneg_left (show Real.log (2 * k) ≤ 2 * k by linarith only [h1]) (Nat.cast_nonneg k (α := ℝ))
    rw [hR]
    linarith only [h2, hkk]
  -- the parameters
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-((h + 5) * L)) := ⟨_, rfl⟩
  have hle : Real.log (1 / e) = (h + 5) * L := by rw [he, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hkl : (k : ℝ) + Real.log (1 / e) ≤ (h + 6) * L := by rw [hle]; linarith only [hkL]
  have he0 : 0 < e := by rw [he]; exact Real.exp_pos _
  have he1 : e ≤ 1 := by
    rw [he, Real.exp_le_one_iff]
    exact neg_nonpos.2 (mul_nonneg (by linarith only [hh]) hL0.le)
  obtain ⟨ℓ, T₀, hℓ, hT₀, hent, hfwd⟩ := G.ent k e hk he0 he1 (by
    have := mul_le_mul_of_nonneg_left hkl hC0.le
    linarith only [this, hnC])
  obtain ⟨Tm, hTm, hsm⟩ := hmix n 𝒞 u t₁ t₂ β z a G k L hk hkL hnA
  obtain ⟨c₀, hc₀, hc₁, hc₀C, hsym⟩ := G.sym
  have hβ0 : 0 < 1 - β := lt_of_lt_of_le (by positivity) G.β_le
  have hbc : 0 < (1 - β) * c₀ := mul_pos hβ0 hc₀
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈(w + 2) * L * (5 / ((1 - β) * c₀))⌉₊ := ⟨_, rfl⟩
  have hwL : 0 ≤ (w + 2) * L := mul_nonneg (by linarith only [hw0]) hL0.le
  have hml : (w + 2) * L * (5 / ((1 - β) * c₀)) ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hmu : (m : ℝ) ≤ (w + 2) * L * (C * u) + 1 := by
    rw [hm]
    exact (Nat.ceil_lt_add_one (mul_nonneg hwL (by positivity))).le.trans
      (add_le_add (mul_le_mul_of_nonneg_left hc₀C hwL) le_rfl)
  obtain ⟨T₁, hT₁, hgrow⟩ := G.grows (Real.exp (-(7 * L))) (Real.exp_pos _) (by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(7 * L) = -(14 * L) by push_cast; ring, one_div, Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos _) (Real.le_sqrt_of_sq_le ?_)
      rw [← Real.exp_nat_mul]
      refine le_trans (Real.exp_le_exp.2 (le_of_eq ?_)) hn28
      push_cast
      ring) (Real.exp_le_one_iff.2 (by linarith only [hL0]))
  have hlogg : Real.log (2 / Real.exp (-(7 * L))) ≤ 8 * L := by
    rw [Real.log_div two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    linarith only [Real.log_two_lt_d9, hL]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.exp (-((w + 2) * L)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact Real.exp_pos _
  have hδL : δ ≤ Real.exp (-L) := by
    rw [hδ]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact le_mul_of_one_le_left hL0.le (by linarith only [hw0])
  have hδ1 : δ ≤ 1 := by linarith only [hδL, e1]
  have hη : 0 < Real.exp (-(2 * L)) := Real.exp_pos _
  have hη1 : Real.exp (-(2 * L)) ≤ 1 := by linarith only [e2]
  have hsη : √(Real.exp (-(2 * L))) = Real.exp (-L) := by
    rw [show Real.exp (-(2 * L)) = Real.exp (-L) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    exact Real.sqrt_sq (Real.exp_pos _).le
  -- the constant of the smoothing
  obtain ⟨y, hy⟩ : ∃ y, y = Real.exp (-(h * L)) * n := ⟨_, rfl⟩
  have hy5 : 100 * Real.exp (2 * L) ≤ y := by
    have h1 : Real.exp (5 * L) ≤ y := by
      rw [hy]
      refine le_trans (le_trans (Real.exp_le_exp.2 (le_of_eq ?_)) (Real.exp_add (-(h * L)) ((h + 5) * L)).le)
        (mul_le_mul_of_nonneg_left hnh (Real.exp_pos _).le)
      ring
    have h2 : Real.exp (2 * L) = Real.exp (-(3 * L)) * Real.exp (5 * L) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_right e3 (Real.exp_pos (5 * L)).le
    linarith only [h1, h2, h3]
  have hE1 : 1 ≤ Real.exp (2 * L) := Real.one_le_exp (by linarith only [hL0])
  have hfac : ∀ K : ℕ, K ≤ k → 16 * (K.factorial : ℝ) ≤ Real.exp (4 + 2 * Real.exp (2 * L)) := by
    intro K hK
    have h1 := factorial_le_exp (show 1 ≤ k by omega) hK
    rw [← hR] at h1
    have h2 : (16 : ℝ) ≤ Real.exp 4 := by
      have h3 : Real.exp 4 = Real.exp 2 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h5 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h5]
        exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
          (show (2.7 : ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 2)
      rw [h3]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h4 2)
    rw [Real.exp_add]
    exact mul_le_mul h2 (h1.trans (Real.exp_le_exp.2 hR2)) (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hΛ' : ∀ K : ℕ, K ≤ k → 16 * (K.factorial : ℝ) < Real.exp y := fun K hK =>
    (hfac K hK).trans_lt (Real.exp_lt_exp.2 (by linarith only [hy5, hE1]))
  have hΛ : ∀ K : ℕ, K ≤ k → 2 * (e * n + Real.log 2) / Real.exp (-(2 * L)) ≤ Real.log (Real.exp y / (16 * K.factorial)) := by
    intro K hK
    have hf0 : (0 : ℝ) < 16 * K.factorial := by
      have := Nat.cast_pos (α := ℝ).2 (Nat.factorial_pos K)
      linarith only [this]
    rw [Real.log_div (Real.exp_pos _).ne' hf0.ne', Real.log_exp]
    have h1 : Real.log (16 * K.factorial) ≤ 4 + 2 * Real.exp (2 * L) := (Real.log_le_iff_le_exp hf0).2 (hfac K hK)
    have h2 : 2 * (e * n + Real.log 2) / Real.exp (-(2 * L)) =
        2 * (Real.exp (-(3 * L)) * y) + 2 * Real.log 2 * Real.exp (2 * L) := by
      have h3 : e * Real.exp (2 * L) = Real.exp (-(3 * L)) * Real.exp (-(h * L)) := by
        rw [he, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [Real.exp_neg, div_inv_eq_mul, hy]
      linear_combination 2 * n * h3
    have h4 := mul_le_mul_of_nonneg_right e3 (show 0 ≤ y by linarith only [hy5, hE1])
    have h5 := mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9])
      (Real.exp_pos (2 * L)).le
    rw [h2]
    linarith only [h1, h4, h5, hy5, hE1]
  rw [← hy] at hsm
  -- the start value of the Bell pairs
  have hcap : (1 - (1 - β) / 5 * c₀) ^ m + β ^ (n / 2) + δ ≤ (1 / (q : ℝ) ^ 2) ^ ℓ := by
    have h1 : (1 - (1 - β) / 5 * c₀) ^ m ≤ δ := by
      have h2 : 0 ≤ 1 - (1 - β) / 5 * c₀ := by
        have := mul_le_mul (show (1 - β) / 5 ≤ 1 by linarith only [G.β_ge]) hc₁ hc₀.le zero_le_one
        linarith only [this]
      have h3 : 1 - (1 - β) / 5 * c₀ ≤ Real.exp (-((1 - β) * c₀ / 5)) := by
        have := Real.add_one_le_exp (-((1 - β) * c₀ / 5))
        linarith only [this]
      refine (pow_le_pow_left₀ h2 h3 m).trans ?_
      rw [← Real.exp_nat_mul, hδ]
      refine Real.exp_le_exp.2 ?_
      have h4 := mul_le_mul_of_nonneg_right hml (show 0 ≤ (1 - β) * c₀ / 5 by positivity)
      have h5 : (w + 2) * L * (5 / ((1 - β) * c₀)) * ((1 - β) * c₀ / 5) = (w + 2) * L := by
        field_simp
      linarith only [h4, h5]
    have h2 : β ^ (n / 2) ≤ δ := by
      have hβ : 0 ≤ β := by linarith only [G.β_ge]
      have h3 : β ≤ Real.exp (-(1 - β)) := by
        have := Real.add_one_le_exp (-(1 - β))
        linarith only [this]
      refine (pow_le_pow_left₀ hβ h3 _).trans ?_
      rw [← Real.exp_nat_mul, hδ]
      refine Real.exp_le_exp.2 ?_
      have hn4 : 2 ≤ n := le_trans (by nlinarith only [hk]) hn2k'
      have h4 : (n : ℝ) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
        have : n ≤ 4 * (n / 2) := by omega
        have h5 : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith only [h5]
      have h5 := mul_le_mul h4 G.β_le (by positivity) (Nat.cast_nonneg _)
      have h6 : (w + 2) * L ≤ n / 4 * (1 / C) := by
        rw [mul_one_div, le_div_iff₀ hC0]
        linarith only [hnw]
      linarith only [h5, h6]
    have h3 : Real.exp (-(w * L)) ≤ (1 / (q : ℝ) ^ 2) ^ ℓ := by
      have h4 : (1 / (q : ℝ) ^ 2) ^ ℓ = Real.exp (-(2 * ℓ * Real.log q)) := by
        rw [one_div, inv_pow, ← pow_mul, Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hq0]
        congr 2
        push_cast
        ring
      rw [h4]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h5 : (ℓ : ℝ) ≤ C * ((h + 6) * L) := hℓ.trans (mul_le_mul_of_nonneg_left hkl hC0.le)
      have h6 := mul_le_mul h5 hlqC hlq (mul_nonneg hC0.le (mul_nonneg (by linarith only [hh]) hL0.le))
      rw [hw]
      linarith only [h6]
    have h4 : δ = Real.exp (-(2 * L)) * Real.exp (-(w * L)) := by
      rw [hδ, ← Real.exp_add]
      congr 1
      ring
    have h5 := mul_le_mul_of_nonneg_right e2 (Real.exp_pos (-(w * L))).le
    linarith only [h1, h2, h3, h4, h5, Real.exp_pos (-(w * L))]
  -- the time
  have hRL : L ≤ R * L := le_mul_of_one_le_left hL0.le hR1
  have h1L : 1 ≤ R * L := by linarith only [hRL, hL]
  have hu1 : R * L ≤ u * (R * L) := le_mul_of_one_le_left (by linarith only [h1L]) G.one_le_u
  have hT0' : (T₀ : ℝ) ≤ C * u * R * ((h + 6) * L) := by
    refine hT₀.trans ?_
    rw [← hR]
    exact mul_le_mul_of_nonneg_left hkl (mul_nonneg hCu0.le (by linarith only [hR1]))
  refine ⟨T₁ + (m + T₀ + Tm), ?_, fun r r' hrk α _ _ ρ hρ hharm => ⟨_, le_rfl, ?_⟩, fun p hp1 hpk α _ _ ρ hρ =>
    ⟨T₀ + Tm, by omega, ?_⟩⟩
  · have h1 := mul_le_mul_of_nonneg_left hlogg hCu0.le
    have h2 := mul_le_mul_of_nonneg_left hRL (show 0 ≤ C * u * 8 by linarith only [hCu0])
    have h3 := mul_le_mul_of_nonneg_left hRL (show 0 ≤ C * u * (w + 2) from mul_nonneg hCu0.le (by linarith only [hw0]))
    have hU : 0 ≤ u * (R * L) := by linarith only [hu1, h1L]
    have h4 : 0 ≤ (14 + (h + 5) + 4 * (C * (w + 2)) + C * (h + 6)) * (u * (R * L)) :=
      mul_nonneg (by linarith only [hh, hCw, hCh]) hU
    rw [← hR] at hTm ⊢
    push_cast
    linarith only [hT₁, h1, h2, h3, h4, hmu, hT0', hTm, hu1, h1L]
  · have hrr : ((r : ℝ) + 1) * ((r' : ℝ) + 1) ≤ k * k := by
      have h1 : (r + 1) * (r' + 1) ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast h1
    obtain ⟨P, hP⟩ := exists_isTrunc_of_le hq (r := r) (r' := r') (n := n) hβ0 G.β_ge (by
      have h1 : ((r : ℝ) + 1) * ((r' : ℝ) + 1) * 4 ≤ n := by
        linarith only [hrr, hn2k, mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg k) (α := ℝ)]
      exact_mod_cast h1)
    have hκ : 2 * √(2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * Real.exp (-(7 * L))) ≤ Real.exp (-L) := by
      have h1 : √(2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * Real.exp (-(7 * L))) ≤ Real.exp (-L) / 2 := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have h2 := mul_le_mul_of_nonneg_right (hrr.trans hkk) (Real.exp_pos (-(7 * L))).le
        have h3 : Real.exp (2 * L) * Real.exp (-(7 * L)) = Real.exp (-(3 * L)) * Real.exp (-(2 * L)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        have h4 : Real.exp (-L) ^ 2 = Real.exp (-(2 * L)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        have h5 := mul_le_mul_of_nonneg_right e3 hη.le
        rw [div_pow, h4]
        linarith only [h2, h3, h5, hη]
      linarith only [h1]
    have h1 := Circuit.traceNorm_err_mixed (𝒞 := 𝒞) hq G.disj (by linarith only [hβ0]) hsym hrk hn2k' hP (Real.exp_pos _).le hgrow hκ e1
      hδ0 hδ1 hcap hent (Real.exp_pos (-L)).le hη hη1 (hΛ _ hrk) (hΛ' _ hrk) (hsm _ _ hrk) hρ hharm
    rw [hsη] at h1
    linarith only [h1, hδL, Real.exp_pos (-L)]
  · have h1 := Circuit.traceNorm_err_fwd (𝒞 := 𝒞) hq hp1 hpk hn2k' hδ0 hδ1 hfwd (Real.exp_pos (-L)).le hη hη1 (hΛ (p + 0) hpk)
      (hΛ' (p + 0) hpk) (hsm p 0 hpk) hρ
    rw [hsη] at h1
    linarith only [h1, hδL, Real.exp_pos (-L)]

/-- **One half of the circuit**: a small parallel error in all sectors with at most `k` copies. -/
theorem Circuit.Good.aFwdLe {q : ℕ} (hq : 2 ≤ q) {C : ℝ} (hC : 1 ≤ C) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (n : ℕ) (𝒞 : Circuit n) (u t₁ t₂ β z a : ℝ), 𝒞.Good q u t₁ t₂ C β z a → ∀ (k : ℕ) (θ : ℝ), 2 ≤ k → 0 < θ → θ ≤ 1 →
      Real.exp (A * (k + Real.log (1 / θ))) ≤ n → ∀ T : ℕ,
        t₁ + t₂ + A * u * (k * Real.log (2 * k) * (k + Real.log (1 / θ))) ≤ T → AFwdLe (𝒞.law q T) k θ := by
  obtain ⟨A, hA, hsec⟩ := Circuit.Good.sector_err hq hC
  refine ⟨8 * A + 14 * C + 1, by linarith only [hA, hC], ?_⟩
  intro n 𝒞 u t₁ t₂ β z a G k θ hk hθ hθ1 hn T hT p p' hpk
  have hC0 : 0 < C := by linarith only [hC]
  have hu0 : 0 < u := by linarith only [G.one_le_u]
  have hCu0 : 0 < C * u := mul_pos hC0 hu0
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlθ : 0 ≤ Real.log (1 / θ) := Real.log_nonneg ((one_le_div hθ).2 hθ1)
  obtain ⟨L, hL⟩ : ∃ L, L = k + Real.log (1 / θ) := ⟨_, rfl⟩
  rw [← hL] at hn hT
  have hL2 : 2 ≤ L := by linarith only [hL, hk2, hlθ]
  have hL0 : 0 < L := by linarith only [hL2]
  obtain ⟨R, hR⟩ : ∃ R, R = k * Real.log (2 * k) := ⟨_, rfl⟩
  have hlk : 1 ≤ Real.log (2 * k) := by
    have h1 : Real.log 4 ≤ Real.log (2 * k) := Real.log_le_log (by norm_num) (by linarith only [hk2])
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith only [h1, h2, Real.log_two_gt_d9]
  have hR1 : 1 ≤ R := by
    rw [hR]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hk2]) hlk
  have hRL : L ≤ R * L := le_mul_of_one_le_left hL0.le hR1
  have hU : 1 ≤ u * (R * L) := one_le_mul_of_one_le_of_one_le G.one_le_u (by linarith only [hRL, hL2])
  have hLu : L ≤ u * (R * L) := hRL.trans (le_mul_of_one_le_left (by linarith only [hRL, hL2]) G.one_le_u)
  obtain ⟨T₀, hT₀, hmix, hfwd⟩ := hsec n 𝒞 u t₁ t₂ β z a G k (8 * L) hk (by linarith only [hL, hlθ, hL0]) (le_trans
    (Real.exp_le_exp.2 (by
      have : 0 ≤ (14 * C + 1) * L := mul_nonneg (by linarith only [hC]) hL0.le
      linarith only [this])) hn)
  rw [← hR] at hT₀ hT
  -- the last steps for the reassembly
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : ℕ, T₂ = ⌈C * u * (3 * L)⌉₊ := ⟨_, rfl⟩
  have hT₂l : C * u * (3 * L) ≤ T₂ := by rw [hT₂]; exact Nat.le_ceil _
  have hT₂u : (T₂ : ℝ) ≤ C * u * (3 * L) + 1 := by
    rw [hT₂]
    exact (Nat.ceil_lt_add_one (mul_nonneg hCu0.le (by linarith only [hL0]))).le
  have hCuL : C * u * L ≤ C * (u * (R * L)) := by
    have := mul_le_mul_of_nonneg_left hRL hCu0.le
    linarith only [this]
  have hT₂T : (T₂ : ℝ) + (t₁ + t₂ + A * u * (R * (8 * L)) + 11 * (C * u * L)) ≤ T := by
    linarith only [hT, hT₂u, hCuL, hU]
  have hpos : 0 ≤ t₁ + t₂ + A * u * (R * (8 * L)) + 11 * (C * u * L) := by
    have h1 : 0 ≤ A * (8 * (u * (R * L))) := mul_nonneg (by linarith only [hA]) (by linarith only [hU])
    have h2 : 0 ≤ C * u * L := (mul_pos hCu0 hL0).le
    linarith only [h1, h2, G.t₁_nonneg, G.t₂_nonneg]
  have hTT : T₂ ≤ T := by exact_mod_cast (show (T₂ : ℝ) ≤ T by linarith only [hT₂T, hpos])
  obtain ⟨S, rfl⟩ : ∃ S, T = S + T₂ := ⟨T - T₂, by omega⟩
  push_cast at hT₂T
  have hCuL0 : 0 ≤ C * u * L := (mul_pos hCu0 hL0).le
  have hS₀ : T₀ ≤ S := by exact_mod_cast (show (T₀ : ℝ) ≤ S by linarith only [hT₂T, hT₀, hCuL0])
  have hθL : Real.exp (-L) ≤ θ * Real.exp (-2) := by
    rw [hL, neg_add, Real.exp_add, one_div, Real.log_inv, neg_neg, Real.exp_log hθ, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hk2])) hθ.le
  have e2 : Real.exp (-2) ≤ 1 / 7 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h5 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
      (show (2.7 : ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 2)
  have hθL' : Real.exp (-L) ≤ θ / 7 := by
    have := mul_le_mul_of_nonneg_left e2 hθ.le
    linarith only [this, hθL]
  have herr : 16 * Real.exp (-(8 * L)) ≤ θ ^ 2 / 8 := by
    have h1 : Real.exp (-(8 * L)) = Real.exp (-L) ^ 2 * Real.exp (-L) ^ 6 := by
      rw [← pow_add, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h2 : Real.exp (-L) ^ 2 ≤ (θ / 7) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hθL' 2
    have h3 : Real.exp (-L) ^ 6 ≤ (1 / 7) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [hθL', hθ1]) 6
    have h4 := mul_le_mul h2 h3 (by positivity) (by positivity)
    have h5 : 0 ≤ θ ^ 2 := sq_nonneg θ
    rw [h1]
    linarith only [h4, h5]
  have hcov : 𝒞.Covers q S (θ ^ 2 / 8) := by
    refine G.cover _ (by positivity) ?_ S ?_
    · have := pow_le_one₀ (n := 2) hθ.le hθ1
      linarith only [this]
    · have h1 : Real.log (2 / (θ ^ 2 / 8)) ≤ 11 * L := by
        have h2 : 2 / (θ ^ 2 / 8) = 2 ^ 4 * (1 / θ) ^ 2 := by
          field_simp
          norm_num
        rw [h2, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
        push_cast
        linarith only [Real.log_two_lt_d9, hL, hk2, hlθ]
      have h3 := mul_le_mul_of_nonneg_left h1 hCu0.le
      have h4 : 0 ≤ A * u * (R * (8 * L)) := by
        have := mul_nonneg (show 0 ≤ A by linarith only [hA]) (show 0 ≤ u * (R * L) by linarith only [hU])
        linarith only [this]
      linarith only [h3, h4, hT₂T]
  have hCu : 1 ≤ C * u := one_le_mul_of_one_le_of_one_le hC G.one_le_u
  have hgg : 0 ≤ 1 - 1 / (C * u) := by
    have : 1 / (C * u) ≤ 1 := (div_le_one hCu0).2 hCu
    linarith only [this]
  have hc : (1 - 1 / (C * u)) ^ T₂ * k ≤ θ ^ 2 := by
    have h3 : 1 - 1 / (C * u) ≤ Real.exp (-(1 / (C * u))) := by linarith only [Real.add_one_le_exp (-(1 / (C * u)))]
    have h4 : (1 - 1 / (C * u)) ^ T₂ ≤ Real.exp (-(3 * L)) := by
      refine (pow_le_pow_left₀ hgg h3 T₂).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h5 := (le_div_iff₀' hCu0).2 hT₂l
      have h6 : (T₂ : ℝ) * -(1 / (C * u)) = -(T₂ / (C * u)) := by ring
      rw [h6]
      exact neg_le_neg h5
    have h5 : (k : ℝ) ≤ Real.exp L := (show (k : ℝ) ≤ L by linarith only [hL, hlθ]).trans (le_exp_self L)
    have h6 := mul_le_mul h4 h5 (Nat.cast_nonneg k) (Real.exp_pos _).le
    have h7 : Real.exp (-(3 * L)) * Real.exp L = Real.exp (-L) ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h8 : Real.exp (-L) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [hθL', hθ]) 2
    linarith only [h6, h7, h8]
  have hn2 : 2 ≤ n := by
    have h1 : (2 : ℝ) ≤ n := by
      refine le_trans ?_ ((le_exp_self _).trans hn)
      have := mul_le_mul (show (1 : ℝ) ≤ 8 * A + 14 * C + 1 by linarith only [hA, hC]) hL2 (by norm_num)
        (by linarith only [hA, hC])
      linarith only [this]
    exact_mod_cast h1
  have hone : ∀ (p : ℕ), 1 ≤ p → p ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : SecOp n q p 0 α),
      ρ ∈ Rqc.stateSet (PReg n q p 0 × α) →
        ApproxDesign.traceNorm (𝒞.run q p 0 α S ρ - haarCE p 0 α ρ) ≤ θ ^ 2 / 4 := by
    intro p hp1 hpk α _ _ ρ hρ
    obtain ⟨t, ht, h1⟩ := hfwd p hp1 hpk α ρ hρ
    have h2 := Circuit.traceNorm_run_le_of_err hcov (ht.trans hS₀) hρ (h1.trans herr)
    linarith only [h2]
  refine Circuit.parErrLe_of_traceNorm hq hn2 hθ hpk hgg (G.gap k) hc fun j x y hx hy α _ _ ρ hρ hharm => ?_
  rcases x with _ | r
  · rcases y with _ | r'
    · rw [Circuit.run_zero_copies, haarCE_zero_copies, sub_self]
      exact traceNorm_zero_le.trans (by positivity)
    · exact 𝒞.traceNorm_conj_of_fwd α (fun ρ' hρ' => hone (r' + 1) (by omega) (by omega) α ρ' hρ') hρ
  · rcases y with _ | r'
    · exact hone (r + 1) (by omega) (by omega) α ρ hρ
    · obtain ⟨t, ht, h1⟩ := hmix r r' (by omega) α ρ hρ hharm
      have h2 := Circuit.traceNorm_run_le_of_err hcov (ht.trans hS₀) hρ (h1.trans herr)
      linarith only [h2]

end StrongKDesign.UnifAdd

end

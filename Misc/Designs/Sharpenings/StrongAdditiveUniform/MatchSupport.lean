import Misc.Designs.Sharpenings.MatchingStrongAdditive.Growth
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Circuit

/-!
# Growth and persistence of the support for random perfect matchings

The support chain of the circuit of random perfect matchings is `layerOp`. So the support grows to a constant fraction of the
sites in `log n / log (2 - 2/(q² + 1))` layers, and a large support stays large.

## Main results

* `suppStep_matchCircuit`: one step of the support chain is `layerOp`;
* **`stays_matchCircuit`**: a support with more than `2 δ₀ n` sites has more than `δ₀ n` sites after up to `T` layers, except
  with probability `T exp (-(δ₀²/40) n)`;
* **`exists_grows_matchCircuit`**: a nonempty support has more than `c δ n` sites after `T` layers, except with probability
  `δ + exp (-c n)`;
* **`exists_growsConst_matchCircuit`**: it has more than `n/64` sites after `log n / log (2 - 2/(q² + 1)) + C log (2/δ)`
  layers, except with probability `δ`.
-/

open Finset

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd

variable {n q : ℕ}

theorem suppStep_matchCircuit : (matchCircuit n).suppStep q = StrongDesign.layerOp q := by
  funext F V
  obtain ⟨f, hf⟩ : ∃ f : Equiv.Perm (Fin n) → ℝ, f = fun σ => suppEx q (matchLayer σ) fun φ => F (φ V) := ⟨_, rfl⟩
  have h1 : StrongDesign.layerOp q F V = (n.factorial : ℝ)⁻¹ * ∑ σ, f σ := by
    rw [hf]
    rfl
  have h2 : (matchCircuit n).suppStep q F V =
      ∑ σ : Fin 1 → Equiv.Perm (Fin n), (Fintype.card (Fin 1 → Equiv.Perm (Fin n)) : ℝ)⁻¹ * f (σ 0) := by
    refine Finset.sum_congr rfl fun (σ : Fin 1 → Equiv.Perm (Fin n)) _ => ?_
    have e : (matchCircuit n).one.gates σ = matchLayer (σ 0) := by
      show (List.ofFn fun i => matchLayer (σ i)).flatten = _
      simp
    rw [e, hf]
    rfl
  have h3 : Fintype.card (Fin 1 → Equiv.Perm (Fin n)) = n.factorial := by
    rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, pow_one]
  rw [h1, h2, h3, ← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Equiv.Perm (Fin n))) _ f fun _ => rfl

/-- **A large support stays large.** -/
theorem stays_matchCircuit (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {δ₀ : ℝ} (h : 0 < δ₀) (h' : δ₀ ≤ 1 / 4) (T : ℕ) :
    (matchCircuit n).Stays q T (2 * (δ₀ * n)) (δ₀ * n) (T * Real.exp (-(δ₀ ^ 2 / 40) * n)) := by
  intro s hs V hV
  rw [suppStep_matchCircuit]
  have h1 := iterate_smallInd_le (le_trans one_le_two hq) (Real.exp_nonneg _)
    (fun W hW => layerOp_smallInd_le hq hn h2 h h' W hW) s V
  have h3 : smallInd (δ₀ * n) V = 0 := by
    unfold smallInd
    have : 0 ≤ δ₀ * n := mul_nonneg h.le (Nat.cast_nonneg n)
    exact ite_eq_right (not_le.2 (by linarith only [this, hV]))
  rw [h3, zero_add] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (Real.exp_nonneg _))

/-- The mean of `ψ` after `T` layers from all sites. -/
theorem iterate_psi_univ_le (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) (T : ℕ) :
    (StrongDesign.layerOp q)^[T] (fun W : Finset (Fin n) => LayerGates.psi W.card) univ ≤
      3 * (T * Real.exp (-(1 / 640) * n)) + 12 / n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hM := (SharpLower.isMarkov_layerOp (n := n) (le_trans one_le_two hq)).iterate T
  have hune : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hx : (0 : ℝ) < 1 / 4 * n := by positivity
  have h9 := hM.mono (fun W => LayerGates.psi W.card) (fun W => 3 * smallInd (1 / 4 * n) W + 3 / (1 / 4 * n))
    (fun W hW => psi_le_add_smallInd hx hW) univ hune
  rw [hM.affine 3 (3 / (1 / 4 * n)) (smallInd (1 / 4 * n)) univ] at h9
  have h10 := iterate_smallInd_le (le_trans one_le_two hq) (Real.exp_nonneg _)
    (fun W hW => layerOp_smallInd_le hq hn h2 (δ := 1 / 4) (by norm_num) le_rfl W hW) T univ
  have h11 : smallInd (1 / 4 * n) (univ : Finset (Fin n)) = 0 := by
    unfold smallInd
    refine ite_eq_right (not_le.2 ?_)
    rw [card_univ, Fintype.card_fin]
    linarith only [hn0]
  have e1 : (-((1 / 4 : ℝ) ^ 2 / 40)) = -(1 / 640) := by norm_num
  have e2 : 3 / (1 / 4 * (n : ℝ)) = 12 / n := by ring
  rw [h11, zero_add, e1] at h10
  rw [e2] at h9
  linarith only [h9, h10]

/-- A polynomial factor is absorbed in the exponential. -/
theorem eventually_sq_exp_le : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 * (n : ℝ) ^ 2 * Real.exp (-(1 / 1280) * n) ≤ 1 := by
  have h1 : Filter.Tendsto (fun n : ℕ => 3 * 1280 ^ 2 * ((1 / 1280 * (n : ℝ)) ^ 2 * Real.exp (-(1 / 1280 * n))))
      Filter.atTop (nhds (3 * 1280 ^ 2 * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 1 / 1280 by norm_num))).const_mul _
  rw [mul_zero] at h1
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (h1.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨n₀, fun n hn => le_of_eq_of_le ?_ (hn₀ n hn)⟩
  rw [← neg_mul]
  ring

/-- **Growth of the support** with explicit persistence: the constants `c` and `n₀` do not depend on `δ`. -/
theorem exists_grows_matchCircuit (hq : 2 ≤ q) : ∃ c : ℝ, ∃ n₀ : ℕ, 0 < c ∧ c ≤ 1 / 4 ∧ ∀ n, n₀ ≤ n → Even n → ∀ T : ℕ,
    Real.log n / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) ≤ T → T ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (matchCircuit n).Grows q T (c * δ * n) (δ + Real.exp (-c * n)) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 12 + 3 * Real.exp 32 := ⟨_, rfl⟩
  have hK1 : 1280 ≤ K := by
    have h1 : (2 : ℝ) ^ 32 ≤ Real.exp 32 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have h3 := pow_le_pow_left₀ two_pos.le h2 32
      rwa [← Real.exp_nat_mul, show ((32 : ℕ) : ℝ) * 1 = 32 by norm_num] at h3
    have h4 : (1280 : ℝ) ≤ 2 ^ 32 := by norm_num
    linarith only [h1, h4, hK, Real.exp_nonneg (32 : ℝ)]
  have hK0 : 0 < K := by linarith only [hK1]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / K := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact one_div_pos.2 hK0
  have hc1 : c ≤ 1 / 1280 := by
    rw [hc]
    exact one_div_le_one_div_of_le (by norm_num) hK1
  have hcK : c * K = 1 := by rw [hc]; exact one_div_mul_cancel hK0.ne'
  obtain ⟨n₁, H⟩ := eventually_sq_exp_le
  refine ⟨c, max n₁ 2, hc0, by linarith only [hc1], fun n hn hev T hT hTn δ hδ hδ1 V hV => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hTn' : (T : ℝ) ≤ n := by exact_mod_cast hTn
  rw [suppStep_matchCircuit]
  have hM := (SharpLower.isMarkov_layerOp (n := n) (le_trans one_le_two hq)).iterate T
  have hx : 0 ≤ c * δ * n := mul_nonneg (mul_nonneg hc0.le hδ.le) hn0.le
  -- comparison with `ψ`
  have h5 : (StrongDesign.layerOp q)^[T] (smallInd (c * δ * n)) V ≤
      c * δ * n * (StrongDesign.layerOp q)^[T] (fun W : Finset (Fin n) => LayerGates.psi W.card) V := by
    have h6 := hM.mono (smallInd (c * δ * n)) (fun W => c * δ * n * LayerGates.psi W.card + 0)
      (fun W hW => (smallInd_le_mul_psi hx hW).trans_eq (add_zero _).symm) V hV
    rw [hM.affine (c * δ * n) 0 (fun W => LayerGates.psi W.card) V, add_zero] at h6
    exact h6
  have h7 := iterate_psi_card_le hq hev hn2 T hV
  have h8 := iterate_psi_univ_le hq hev hn2 T
  have h11 : (n : ℝ) * StrongDesign.layerRate n q ^ T ≤ Real.exp 32 := by
    have h := mul_layerRate_pow_le (q := q) (η := 0) hq hn2 (by rwa [add_zero, one_mul]) hTn
    rwa [zero_mul, neg_zero, Real.exp_zero, mul_one] at h
  have h12 := mul_le_mul_of_nonneg_left (h7.trans (add_le_add h8 le_rfl)) hx
  -- the two terms
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (-(1 / 640) * n) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = StrongDesign.layerRate n q ^ T := ⟨_, rfl⟩
  rw [← he, ← hw] at h12
  rw [← hw] at h11
  have he0 : 0 ≤ e := by rw [he]; exact Real.exp_nonneg _
  have e1 : c * δ * n * (3 * (T * e) + 12 / n + 3 * w) = c * δ * (12 + 3 * (n * w)) + c * δ * (3 * (n * (T * e))) := by
    have e2 : (n : ℝ) * (12 / n) = 12 := mul_div_cancel₀ _ hn0.ne'
    linear_combination (c * δ) * e2
  have t1 : c * δ * (12 + 3 * (n * w)) ≤ δ := by
    have h13 : 12 + 3 * (n * w) ≤ K := by linarith only [h11, hK]
    refine (mul_le_mul_of_nonneg_left h13 (mul_nonneg hc0.le hδ.le)).trans_eq ?_
    rw [mul_right_comm, hcK, one_mul]
  have t2 : c * δ * (3 * (n * (T * e))) ≤ Real.exp (-c * n) := by
    have h14 : c * δ ≤ 1 := by
      have h15 := mul_le_mul (show c ≤ 1 by linarith only [hc1]) hδ1 hδ.le zero_le_one
      rwa [one_mul] at h15
    have h16 : 3 * (n * (T * e)) ≤ 3 * (n : ℝ) ^ 2 * e := by
      have h17 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTn' he0) hn0.le
      linarith only [h17]
    have h18 : 3 * (n : ℝ) ^ 2 * e ≤ Real.exp (-(1 / 1280) * n) := by
      have e3 : e = Real.exp (-(1 / 1280) * n) * Real.exp (-(1 / 1280) * n) := by
        rw [he, ← Real.exp_add]
        congr 1
        ring
      rw [e3, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (H n ((le_max_left _ _).trans hn)) (Real.exp_nonneg _)).trans_eq (one_mul _)
    have h19 : Real.exp (-(1 / 1280) * n) ≤ Real.exp (-c * n) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hc1) hn0.le)
    have h20 : 0 ≤ 3 * ((n : ℝ) * (T * e)) := by positivity
    exact ((mul_le_mul_of_nonneg_right h14 h20).trans_eq (one_mul _)).trans (h16.trans (h18.trans h19))
  linarith only [h5, h12, e1, t1, t2]

/-! ## Growth up to a constant fraction -/

section Layer

open Graphical LayerGates PairCount SharpLower

/-- The exponent per site for `layerOp_smallInd_le_card`. -/
theorem grow_exponent {u y ξ : ℝ} (hu : u ≤ 2 / 5) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (h1 : ξ ≤ 6 / 5 * y) (h2 : ξ ≤ 1 / 64) :
    (1 / 10 - (1 / 10) ^ 2 / 2) * (-(2 * y - ξ)) + u * (1 / 10) * y +
      ((2 - u) * (1 / 10) + (1 / 10) ^ 2) * (y ^ 2 / 2) ≤ -(y / 100) := by
  have hm : 0 ≤ y - y ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_left hy1 hy0
    linarith only [h, hy0, sq y]
  have h3 : ξ + 3 / 10 * y ≤ 8 / 5 * (y - y ^ 2 / 2) := by
    by_cases hy : y ≤ 1 / 8
    · have h4 := mul_le_mul_of_nonneg_left hy hy0
      linarith only [h1, h4, sq y, hy0]
    · have h4 := mul_le_mul_of_nonneg_left hy1 hy0
      linarith only [h2, h4, sq y, not_le.1 hy]
  have h5 : 8 / 5 * (y - y ^ 2 / 2) ≤ (2 - u) * (y - y ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right (by linarith only [hu]) hm
  have h6 : y ^ 2 ≤ y := by
    have h := mul_le_mul_of_nonneg_left hy1 hy0
    linarith only [h, sq y]
  by_cases hξ : 0 ≤ ξ
  · linarith only [h3, h5, h6, hξ, hy0]
  · linarith only [h3, h5, h6, not_le.1 hξ, hy0]

/-- **One layer multiplies a small support by `6/5`**, except with probability `exp (-|V|/100)`. -/
theorem layerOp_smallInd_le_card (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {x : ℝ} (V : Finset (Fin n))
    (h1 : x ≤ 6 / 5 * V.card) (h64 : x ≤ n / 64) :
    StrongDesign.layerOp q (smallInd x) V ≤ Real.exp (-((V.card : ℝ) / 100)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hu0 := oneSiteProb_pos q
  have hu1 := oneSiteProb_le_one hq
  have hu2 : oneSiteProb q ≤ 2 / 5 := SharpLower.oneSiteProb_le hq
  obtain ⟨μ, hμd⟩ : ∃ μ : ℝ, μ = 1 / 10 := ⟨_, rfl⟩
  have hμ : 0 ≤ μ := by rw [hμd]; norm_num
  have hm : 0 < 1 + μ := by linarith only [hμ]
  have ha : 0 < 1 + oneSiteProb q * μ := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 + μ) ^ 2 / (1 + oneSiteProb q * μ) := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by
    rw [ht, one_le_div ha]
    nlinarith only [hμ, mul_le_mul_of_nonneg_right hu1 hμ, sq_nonneg μ]
  have hty : yy (oneSiteProb q) (1 / (1 + μ)) * t = 1 := by
    rw [yy_inv hμ, ht]
    field_simp
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = yy (oneSiteProb q) (1 / (1 + μ)) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; exact yy_nonneg hu0 hu1 (by positivity)
  have hpt : ∀ σ : Equiv.Perm (Fin n), suppEx q (matchLayer σ) (fun φ => smallInd x (φ V)) ≤
      Real.exp (Real.log (1 + μ) * x) * β ^ V.card * t ^ insideCount V σ := by
    intro σ
    refine (suppEx_mono_nested (by omega) _ fun φ _ _ => smallInd_le_exp (x := x) hμ (φ V)).trans (le_of_eq ?_)
    rw [suppEx_const_mul, SharpLower.suppEx_size hn σ V fun w => (1 / (1 + μ)) ^ w * 1, sizeEx_pow, mul_one, mul_assoc]
    congr 1
    change yy (oneSiteProb q) (1 / (1 + μ)) ^ meetCount V (matchLayer σ) = _
    have h4 := meetCount_add_insideCount hn V σ
    rw [← h4, pow_add, mul_assoc, ← mul_pow, hβ, hty, one_pow, mul_one]
  have h3 : StrongDesign.layerOp q (smallInd x) V ≤
      Real.exp (Real.log (1 + μ) * x) * β ^ V.card * permAvg n (fun σ => t ^ insideCount V σ) := by
    rw [← permAvg_const_mul]
    exact permAvg_mono hpt
  refine h3.trans ?_
  have h7 := permAvg_pow_insideCount_le hn h2 V ht1
  have h8 : β ≤ Real.exp (oneSiteProb q * μ - 2 * Real.log (1 + μ)) := by
    have e2 : Real.exp (2 * Real.log (1 + μ)) = (1 + μ) ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log hm, sq]
    rw [hβ, yy_inv hμ, Real.exp_sub, e2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith only [Real.add_one_le_exp (oneSiteProb q * μ)]
  have h9 : β ^ V.card ≤ Real.exp (V.card * (oneSiteProb q * μ - 2 * Real.log (1 + μ))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hβ0 h8 _
  have h10 : Real.exp (Real.log (1 + μ) * x) * β ^ V.card ≤ Real.exp (Real.log (1 + μ) * x) *
      Real.exp (V.card * (oneSiteProb q * μ - 2 * Real.log (1 + μ))) :=
    mul_le_mul_of_nonneg_left h9 (Real.exp_nonneg _)
  have h11 : 0 ≤ Real.exp (Real.log (1 + μ) * x) * β ^ V.card :=
    mul_nonneg (Real.exp_nonneg _) (pow_nonneg hβ0 _)
  refine (mul_le_mul_of_nonneg_left h7 h11).trans ((mul_le_mul_of_nonneg_right h10 (Real.exp_nonneg _)).trans ?_)
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = V.card / n := ⟨_, rfl⟩
  have hyn : (V.card : ℝ) = y * n := by rw [hy]; field_simp
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = x / n := ⟨_, rfl⟩
  have hξn : x = ξ * n := by rw [hξ, div_mul_cancel₀ _ hn0.ne']
  have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg (Nat.cast_nonneg _) hn0.le
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one hn0]
    exact_mod_cast (card_le_univ V).trans_eq (Fintype.card_fin n)
  have hξ1 : ξ ≤ 6 / 5 * y := by
    rw [hξ, div_le_iff₀ hn0, mul_assoc, ← hyn]
    exact h1
  have hξ2 : ξ ≤ 1 / 64 := by
    rw [hξ, div_le_iff₀ hn0]
    linarith only [h64]
  have h12 : μ - μ ^ 2 / 2 ≤ Real.log (1 + μ) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hμ)
    rw [le_div_iff₀ (by linarith only [hμ])]
    nlinarith only [pow_nonneg hμ 3]
  have h13 : (t - 1) * ((V.card : ℝ) ^ 2 / (2 * n)) ≤ ((2 - oneSiteProb q) * μ + μ ^ 2) * (y ^ 2 / 2) * n := by
    have e3 : (V.card : ℝ) ^ 2 / (2 * n) = y ^ 2 / 2 * n := by
      rw [hyn, div_eq_iff (by positivity)]
      ring
    rw [e3, ht, mul_assoc]
    exact mul_le_mul_of_nonneg_right (inv_yy_sub_one_le hu0.le hu1 hμ) (by positivity)
  have h14 : (μ - μ ^ 2 / 2) * ((2 * y - ξ) * n) ≤ Real.log (1 + μ) * ((2 * y - ξ) * n) :=
    mul_le_mul_of_nonneg_right h12 (mul_nonneg (by linarith only [hξ1, hy0]) hn0.le)
  have h15 := mul_le_mul_of_nonneg_right (grow_exponent hu2 hy0 hy1 hξ1 hξ2) hn0.le
  rw [← hμd] at h15
  rw [hyn] at h13 ⊢
  rw [hξn]
  linarith only [h13, h14, h15]

theorem iterate_smallInd_le_one (hq : 1 ≤ q) (x : ℝ) (s : ℕ) (W : Finset (Fin n)) :
    (StrongDesign.layerOp q)^[s] (smallInd x) W ≤ 1 := by
  induction s generalizing W with
  | zero => exact (smallInd_mem_unit x W).2
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact (permAvg_mono fun σ =>
      (suppEx_mono_nested hq (matchLayer σ) fun φ _ _ => ih (φ W)).trans_eq (suppEx_const _ _ _)).trans_eq (permAvg_const 1)

/-- `s` layers multiply the size by `(6/5)^s`, up to `n/64`. -/
theorem iterate_smallInd_grow (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) (s : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ n / 64)
    (V : Finset (Fin n)) (hV : a < V.card) :
    (StrongDesign.layerOp q)^[s] (smallInd (min ((6 / 5) ^ s * a) (n / 64))) V ≤ s * Real.exp (-(a / 100)) := by
  have hq1 : 1 ≤ q := le_trans one_le_two hq
  induction s generalizing a V with
  | zero =>
    rw [pow_zero, one_mul, min_eq_left ha, Function.iterate_zero_apply, Nat.cast_zero, zero_mul]
    exact le_of_eq (ite_eq_right (not_le.2 hV))
  | succ s ih =>
    obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = min (6 / 5 * a) (n / 64) := ⟨_, rfl⟩
    have haa' : a ≤ a' := by rw [ha']; exact le_min (by linarith only [ha0]) ha
    have ha'0 : 0 ≤ a' := ha0.trans haa'
    have ha'64 : a' ≤ n / 64 := by rw [ha']; exact min_le_right _ _
    have hp : (1 : ℝ) ≤ (6 / 5) ^ s := one_le_pow₀ (by norm_num)
    have eb : min ((6 / 5 : ℝ) ^ (s + 1) * a) (n / 64) = min ((6 / 5) ^ s * a') (n / 64) := by
      have h64 : (n : ℝ) / 64 ≤ (6 / 5) ^ s * (n / 64) := le_mul_of_one_le_left (by positivity) hp
      rw [ha', mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (6 / 5) ^ s), min_assoc, min_eq_right h64,
        pow_succ, mul_assoc]
    rw [eb, Function.iterate_succ_apply']
    have he : Real.exp (-(a' / 100)) ≤ Real.exp (-(a / 100)) := Real.exp_le_exp.2 (by linarith only [haa'])
    have hin : ∀ W : Finset (Fin n),
        (StrongDesign.layerOp q)^[s] (smallInd (min ((6 / 5) ^ s * a') (n / 64))) W ≤
          1 * smallInd a' W + s * Real.exp (-(a / 100)) := by
      intro W
      rw [one_mul]
      by_cases hW : (W.card : ℝ) ≤ a'
      · have h1 : smallInd a' W = 1 := ite_eq_left hW
        have h5 : 0 ≤ s * Real.exp (-(a / 100)) := by positivity
        linarith only [iterate_smallInd_le_one hq1 (min ((6 / 5) ^ s * a') (n / 64)) s W, h1, h5]
      · have h1 : smallInd a' W = 0 := ite_eq_right hW
        rw [h1, zero_add]
        exact (ih ha'0 ha'64 W (not_le.1 hW)).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    refine (show StrongDesign.layerOp q _ V ≤
        StrongDesign.layerOp q (fun W => 1 * smallInd a' W + s * Real.exp (-(a / 100))) V from
      permAvg_mono fun σ => suppEx_mono_nested hq1 (matchLayer σ) fun φ _ _ => hin (φ V)).trans ?_
    rw [(SharpLower.isMarkov_layerOp hq1).affine 1 _ (smallInd a') V, one_mul]
    have h6 := layerOp_smallInd_le_card hq hn h2 (x := a') V
      (by
        have : a' ≤ 6 / 5 * a := by rw [ha']; exact min_le_left _ _
        linarith only [this, hV]) ha'64
    have h7 : Real.exp (-((V.card : ℝ) / 100)) ≤ Real.exp (-(a / 100)) := Real.exp_le_exp.2 (by linarith only [hV])
    push_cast
    linarith only [h6, h7]

end Layer

/-- A polynomial factor in `√n` is absorbed in `exp (-κ √n)`. -/
theorem eventually_sqrt_exp_le (K : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K * √n ^ 2 * Real.exp (-(κ * √n)) ≤ 1 := by
  have h1 : Filter.Tendsto (fun n : ℕ => K / κ ^ 2 * ((κ * √n) ^ 2 * Real.exp (-(κ * √n))))
      Filter.atTop (nhds (K / κ ^ 2 * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hκ)).const_mul _
  rw [mul_zero] at h1
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (h1.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨n₀, fun n hn => le_of_eq_of_le ?_ (hn₀ n hn)⟩
  field_simp

/-- **Growth to a constant fraction.** A nonempty support has more than `x₀ n` sites after
`log n / log (2 - 2/(q² + 1)) + C log (2/δ)` or more layers, except with probability `δ`, for `δ ≥ 1/√n`. -/
theorem exists_growsConst_matchCircuit (hq : 2 ≤ q) : ∃ (x₀ C : ℝ) (n₀ : ℕ), 0 < x₀ ∧ x₀ ≤ 1 / 64 ∧ 0 < C ∧
    ∀ n, n₀ ≤ n → Even n → ∀ δ : ℝ, 1 / √n ≤ δ → δ ≤ 1 → ∀ T : ℕ,
      Real.log n / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) + C * Real.log (2 / δ) ≤ T →
        (matchCircuit n).Grows q T (x₀ * n) δ := by
  have hq1 : 1 ≤ q := le_trans one_le_two hq
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨c, n₁, hc0, hc1, H⟩ := exists_grows_matchCircuit hq
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    have h1 : 2 / ((q : ℝ) ^ 2 + 1) ≤ 2 / 5 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith only [hq'])
    rw [hg]
    exact Real.log_pos (by linarith only [h1])
  have hr : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have h2log : (1 : ℝ) / 2 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlc : 0 ≤ Real.log (1 / c) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hc0]
    linarith only [hc1]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (Real.log (1 / c) / Real.log 2 + 1) / Real.log (6 / 5) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact div_nonneg (add_nonneg (div_nonneg hlc (by linarith only [h2log])) zero_le_one) hr.le
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = c / 3200 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨n₂, H2⟩ := eventually_sqrt_exp_le (4 * (2 * A + 4)) hκ0
  obtain ⟨n₃, H3⟩ : ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → 2 / g + 1 ≤ √n :=
    Filter.eventually_atTop.1 ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _)
  refine ⟨1 / 64, A + 4, max (max n₁ n₂) (max n₃ 2), by norm_num, le_rfl, by linarith only [hA0], ?_⟩
  intro n hn hev δ hδn hδ1 T hT
  have hnn₁ : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnn₂ : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnn₃ : n₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : 2 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = √n := ⟨_, rfl⟩
  have htt : t ^ 2 = n := by rw [ht]; exact Real.sq_sqrt hn0.le
  have ht1 : 1 ≤ t := by rw [ht]; exact Real.one_le_sqrt.2 (by linarith only [hn'])
  have ht0 : 0 < t := by linarith only [ht1]
  rw [← ht] at hδn
  have hδ0 : 0 < δ := lt_of_lt_of_le (one_div_pos.2 ht0) hδn
  have hδt : 1 ≤ δ * t := (div_le_iff₀ ht0).1 hδn
  rw [← hg] at hT
  have hx : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  -- the logarithm of `2/δ`
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (2 / δ) := ⟨_, rfl⟩
  rw [← hL] at hT
  have hL2 : Real.log 2 ≤ L := by
    rw [hL]
    exact Real.log_le_log two_pos (by rw [le_div_iff₀ hδ0]; linarith only [hδ1])
  have hL0 : 0 ≤ L := by linarith only [hL2, h2log]
  have hLt : L ≤ 2 * t := by
    have h1 : 2 / δ ≤ 2 * t := by
      rw [div_le_iff₀ hδ0]
      linarith only [hδt]
    have h3 := Real.log_le_sub_one_of_pos (div_pos two_pos hδ0)
    rw [hL]
    linarith only [h1, h3]
  -- the two numbers of layers
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℕ, T₁ = ⌈Real.log (n : ℝ) / g⌉₊ := ⟨_, rfl⟩
  have hT₁a : Real.log (n : ℝ) / g ≤ T₁ := by rw [hT₁]; exact Nat.le_ceil _
  have hT₁b : (T₁ : ℝ) ≤ Real.log (n : ℝ) / g + 1 := by
    rw [hT₁]; exact (Nat.ceil_lt_add_one (div_nonneg hx hg0.le)).le
  have hT₁n : T₁ ≤ n := by
    have h1 : Real.log (n : ℝ) ≤ 2 * t := by
      have h3 := Real.log_le_sub_one_of_pos ht0
      rw [ht, Real.log_sqrt hn0.le] at h3
      rw [ht]
      linarith only [h3]
    have h4 : 2 / g + 1 ≤ t := by rw [ht]; exact H3 n hnn₃
    have h5 : Real.log (n : ℝ) / g ≤ 2 / g * t :=
      (div_le_div_of_nonneg_right h1 hg0.le).trans_eq (by ring)
    have h6 := mul_le_mul_of_nonneg_right h4 ht0.le
    have h7 : (T₁ : ℝ) ≤ n := by linarith only [hT₁b, h5, h6, ht1, htt, sq t]
    exact_mod_cast h7
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈Real.log (1 / (c * δ)) / Real.log (6 / 5)⌉₊ := ⟨_, rfl⟩
  have hcδ : 0 < c * δ := mul_pos hc0 hδ0
  have hcδ1 : c * δ ≤ 1 / 4 := by
    have h := mul_le_mul hc1 hδ1 hδ0.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [mul_one] at h
  have hl0 : 0 ≤ Real.log (1 / (c * δ)) :=
    Real.log_nonneg (by rw [one_le_div hcδ]; linarith only [hcδ1])
  have hsb : (s : ℝ) ≤ A * L + 1 := by
    have h1 : Real.log (1 / (c * δ)) ≤ (Real.log (1 / c) / Real.log 2 + 1) * L := by
      have e : Real.log (1 / (c * δ)) = Real.log (1 / c) + Real.log (1 / δ) := by
        rw [← Real.log_mul (one_div_ne_zero hc0.ne') (one_div_ne_zero hδ0.ne'), one_div_mul_one_div]
      have h3 : Real.log (1 / δ) ≤ L := by
        rw [hL]
        exact Real.log_le_log (one_div_pos.2 hδ0) (div_le_div_of_nonneg_right one_le_two hδ0.le)
      have h4 : Real.log (1 / c) ≤ Real.log (1 / c) / Real.log 2 * L := by
        have h5 : 0 < Real.log 2 := by linarith only [h2log]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hL2 (div_nonneg hlc h5.le))
        rw [div_mul_cancel₀ _ h5.ne']
      rw [e, add_mul, one_mul]
      exact add_le_add h4 h3
    have h6 : Real.log (1 / (c * δ)) / Real.log (6 / 5) ≤ A * L :=
      (div_le_div_of_nonneg_right h1 hr.le).trans_eq (by rw [hA]; ring)
    rw [hs]
    exact (Nat.ceil_lt_add_one (div_nonneg hl0 hr.le)).le.trans (add_le_add h6 le_rfl)
  have hpow : 1 / (c * δ) ≤ (6 / 5 : ℝ) ^ s := by
    have h1 : Real.log (1 / (c * δ)) / Real.log (6 / 5) ≤ s := by rw [hs]; exact Nat.le_ceil _
    rw [div_le_iff₀ hr, ← Real.log_pow] at h1
    exact (Real.log_le_log_iff (one_div_pos.2 hcδ) (pow_pos (by norm_num) s)).1 h1
  have hTs : T₁ + s ≤ T := by
    have h1 : (T₁ : ℝ) + s ≤ T := by
      have h3 : 2 ≤ 4 * L := by linarith only [hL2, h2log]
      linarith only [hT₁b, hsb, hT, h3]
    exact_mod_cast h1
  -- the start `a` of the second stage
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min (c * (δ / 2) * n) (n / 64) := ⟨_, rfl⟩
  have haA : c * δ * n / 32 ≤ a := by
    rw [ha]
    refine le_min ?_ ?_
    · have : 0 ≤ c * δ * n := mul_nonneg hcδ.le hn0.le
      linarith only [this]
    · have h := mul_le_mul_of_nonneg_right hcδ1 hn0.le
      linarith only [h, hn0]
  have ha0 : 0 ≤ a := le_trans (div_nonneg (mul_nonneg hcδ.le hn0.le) (by norm_num)) haA
  have ha64 : a ≤ n / 64 := by rw [ha]; exact min_le_right _ _
  have hXs : min ((6 / 5 : ℝ) ^ s * a) (n / 64) = 1 / 64 * n := by
    have h1 : (n : ℝ) / 32 ≤ (6 / 5) ^ s * a := by
      refine le_trans (le_of_eq ?_) (mul_le_mul hpow haA (div_nonneg (mul_nonneg hcδ.le hn0.le) (by norm_num))
        (pow_nonneg (by norm_num) s))
      rw [mul_div_assoc', one_div, inv_mul_cancel_left₀ hcδ.ne']
    rw [min_eq_right (by linarith only [h1, hn0])]
    ring
  -- the second stage
  have hgrow : ∀ W : Finset (Fin n), (StrongDesign.layerOp q)^[s] (smallInd (1 / 64 * n)) W ≤
      1 * smallInd a W + s * Real.exp (-(a / 100)) := by
    intro W
    rw [one_mul]
    by_cases hW : (W.card : ℝ) ≤ a
    · have h1 : smallInd a W = 1 := ite_eq_left hW
      have h4 := iterate_smallInd_le_one hq1 (1 / 64 * n) s W
      have h6 : 0 ≤ s * Real.exp (-(a / 100)) := by positivity
      linarith only [h4, h1, h6]
    · have h1 : smallInd a W = 0 := ite_eq_right hW
      rw [h1, zero_add, ← hXs]
      exact iterate_smallInd_grow hq hev hn2 s ha0 ha64 W (not_le.1 hW)
  -- the first stage, then the second
  have h50 : ∀ V : Finset (Fin n), V.Nonempty →
      (StrongDesign.layerOp q)^[T₁ + s] (smallInd (1 / 64 * n)) V ≤ δ := by
    intro V hV
    have hfirst := H n hnn₁ hev T₁ (by rw [← hg]; exact hT₁a) hT₁n (δ / 2) (half_pos hδ0) (by linarith only [hδ1]) V hV
    rw [suppStep_matchCircuit] at hfirst
    have hM := (SharpLower.isMarkov_layerOp (n := n) hq1).iterate T₁
    have h20 : (StrongDesign.layerOp q)^[T₁ + s] (smallInd (1 / 64 * n)) V ≤
        δ / 2 + Real.exp (-c * n) + s * Real.exp (-(a / 100)) := by
      rw [Function.iterate_add_apply]
      have h21 := hM.mono _ (fun W => 1 * smallInd a W + s * Real.exp (-(a / 100))) (fun W _ => hgrow W) V hV
      rw [hM.affine 1 _ (smallInd a) V, one_mul] at h21
      have h22 := hM.mono (smallInd a) (fun W => 1 * smallInd (c * (δ / 2) * n) W + 0) (fun W _ => by
        rw [one_mul, add_zero]
        unfold smallInd
        split_ifs with h1 h3
        · exact le_rfl
        · exact absurd (h1.trans (ha.le.trans (min_le_left _ _))) h3
        · exact zero_le_one
        · exact le_rfl) V hV
      rw [hM.affine 1 0 (smallInd (c * (δ / 2) * n)) V, one_mul, add_zero] at h22
      linarith only [h21, h22, hfirst]
    -- the two error terms
    have hK := H2 n hnn₂
    rw [← ht] at hK
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(κ * t)) := ⟨_, rfl⟩
    rw [← hE] at hK
    have hE0 : 0 ≤ E := by rw [hE]; exact Real.exp_nonneg _
    have hκc : κ ≤ c := by rw [hκ]; linarith only [hc0]
    have t1 : Real.exp (-c * n) ≤ E := by
      rw [hE]
      refine Real.exp_le_exp.2 ?_
      have h1 : κ * t ≤ c * n := by
        refine mul_le_mul hκc ?_ ht0.le hc0.le
        rw [← htt, sq]
        exact le_mul_of_one_le_left ht0.le ht1
      linarith only [h1]
    have t2 : Real.exp (-(a / 100)) ≤ E := by
      rw [hE]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h1 : c * t ≤ c * δ * n := by
        have h3 := mul_le_mul_of_nonneg_left hδt (mul_nonneg hc0.le ht0.le)
        rw [← htt]
        linarith only [h3]
      rw [hκ]
      linarith only [h1, haA]
    have hst : (s : ℝ) ≤ (2 * A + 1) * t := by
      have h1 := mul_le_mul_of_nonneg_left hLt hA0
      linarith only [hsb, h1, ht1]
    have h30 : Real.exp (-c * n) + s * Real.exp (-(a / 100)) ≤ δ / 2 := by
      have h1 := mul_le_mul hst t2 (Real.exp_nonneg _) (mul_nonneg (by linarith only [hA0]) ht0.le)
      have h3 : E ≤ t * E := le_mul_of_one_le_left hE0 ht1
      have h4 : Real.exp (-c * n) + s * Real.exp (-(a / 100)) ≤ (2 * A + 4) * t * E := by
        have h5 : 0 ≤ t * E := mul_nonneg ht0.le hE0
        linarith only [t1, h1, h3, h5]
      have h6 : (2 * A + 4) * t * E * (2 * t) ≤ 1 / 2 := by linarith only [hK]
      refine h4.trans ?_
      have h7 : (2 * A + 4) * t * E * (2 * t) ≤ δ / 2 * (2 * t) := by
        have h8 : δ / 2 * (2 * t) = δ * t := by ring
        linarith only [h6, h8, hδt]
      exact le_of_mul_le_mul_right h7 (by linarith only [ht0])
    linarith only [h20, h30]
  -- further layers
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hTs
  have hMm := (SharpLower.isMarkov_layerOp (n := n) hq1).iterate m
  intro V hV
  rw [suppStep_matchCircuit, hm, Function.iterate_add_apply]
  have h51 := hMm.mono ((StrongDesign.layerOp q)^[T₁ + s] (smallInd (1 / 64 * n))) (fun W => 0 * smallInd 0 W + δ)
    (fun W hW => (h50 W hW).trans_eq (by rw [zero_mul, zero_add])) V hV
  rw [hMm.affine 0 δ (smallInd 0) V, zero_mul, zero_add] at h51
  exact h51

end StrongKDesign.UnifAdd

end

import Misc.Designs.Sharpenings.MatchingStrongAdditive.Persist

/-!
# The support grows to a constant fraction of the sites

After `(1 + η) log n/log (2 - u)` random perfect matchings, `u = 2/(q² + 1)`, a nonempty support has more than `δ n` sites,
except with probability `κ`. Here `κ > 0` is arbitrary, and `δ` is small compared with `κ`. The proof compares the potential
`ψ(w) = 1/(w - 2/3)` for the support `V` and for all sites.
-/

open Finset

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak

/-- `ψ` of the size is contracted towards its value for the start from all sites. -/
theorem iterate_psi_card_le {n q : ℕ} (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) (T : ℕ) {V : Finset (Fin n)}
    (hV : V.Nonempty) :
    (StrongDesign.layerOp q)^[T] (fun W : Finset (Fin n) => LayerGates.psi W.card) V ≤
      (StrongDesign.layerOp q)^[T] (fun W : Finset (Fin n) => LayerGates.psi W.card) univ +
        3 * StrongDesign.layerRate n q ^ T := by
  have h0 : PsiLip 1 (fun W : Finset (Fin n) => LayerGates.psi W.card) := by
    intro A B hA hAB
    have h3 := StrongDesign.psi_anti (card_pos.2 hA) (card_le_card hAB)
    change |LayerGates.psi A.card - LayerGates.psi B.card| ≤ _
    rw [abs_of_nonneg (sub_nonneg.2 h3), one_mul]
  have h4 := PsiLip.iterate hq hn h2 zero_le_one h0 T V univ hV (subset_univ V)
  have h5 := (abs_le.1 h4).2
  have hr := pow_nonneg (StrongDesign.layerRate_pos (n := n) hq).le T
  have hc : 1 ≤ V.card := card_pos.2 hV
  have hc' : (1 : ℝ) ≤ V.card := by exact_mod_cast hc
  have h6 : LayerGates.psi V.card - LayerGates.psi (univ : Finset (Fin n)).card ≤ 3 := by
    have h7 := StrongDesign.psi_le hc
    have h8 : 3 / (V.card : ℝ) ≤ 3 := div_le_self (by norm_num) hc'
    have h9 := StrongDesign.psi_pos (hc.trans (card_le_univ V))
    rw [card_univ]
    linarith only [h7, h8, h9]
  have h10 := mul_le_mul_of_nonneg_left h6 hr
  rw [mul_one] at h5
  linarith only [h5, h10]

/-- The factor of `T` layers, for `T ≥ (1 + η) log n/log (2 - u)`. -/
theorem mul_layerRate_pow_le {n q T : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) {η : ℝ}
    (hT : (1 + η) * (Real.log n / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1))) ≤ T) (hTn : T ≤ n) :
    (n : ℝ) * StrongDesign.layerRate n q ^ T ≤ Real.exp 32 * Real.exp (-(η * Real.log n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 2 - oneSiteProb q := ⟨_, rfl⟩
  have hm1 : 1 < m := by
    have := StrongDesign.oneSiteProb_le hq
    linarith only [this, hm]
  have hm0 : 0 < m := by linarith only [hm1]
  have hlog : 0 < Real.log m := Real.log_pos hm1
  have e1 : 2 - 2 / ((q : ℝ) ^ 2 + 1) = m := by rw [hm, oneSiteProb]
  rw [e1] at hT
  have h1 : (1 + η) * Real.log n ≤ T * Real.log m := by
    have h2 := mul_le_mul_of_nonneg_right hT hlog.le
    have h3 : (1 + η) * (Real.log n / Real.log m) * Real.log m = (1 + η) * Real.log n := by
      rw [mul_assoc, div_mul_cancel₀ _ hlog.ne']
    rwa [h3] at h2
  have h4 : StrongDesign.layerRate n q ≤ Real.exp (32 / n - Real.log m) := by
    unfold StrongDesign.layerRate
    rw [← hm, Real.exp_sub, Real.exp_log hm0]
    exact div_le_div_of_nonneg_right ((add_comm 1 _).trans_le (Real.add_one_le_exp _)) hm0.le
  have h5 : StrongDesign.layerRate n q ^ T ≤ Real.exp (T * (32 / n - Real.log m)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (StrongDesign.layerRate_pos hq).le h4 T
  have h6 : (T : ℝ) * (32 / n) ≤ 32 := by
    have h7 : (T : ℝ) ≤ n := by exact_mod_cast hTn
    have h8 := mul_le_mul_of_nonneg_right h7 (show (0 : ℝ) ≤ 32 / n by positivity)
    have h9 : (n : ℝ) * (32 / n) = 32 := by field_simp
    linarith only [h8, h9]
  calc (n : ℝ) * StrongDesign.layerRate n q ^ T ≤ n * Real.exp (T * (32 / n - Real.log m)) :=
        mul_le_mul_of_nonneg_left h5 hn0.le
    _ = Real.exp (Real.log n + T * (32 / n - Real.log m)) := by rw [Real.exp_add, Real.exp_log hn0]
    _ ≤ Real.exp (32 + -(η * Real.log n)) := by
        refine Real.exp_le_exp.2 ?_
        linarith only [h1, h6]
    _ = _ := Real.exp_add _ _

/-- The indicator of the small sets is at most `x ψ`. -/
theorem smallInd_le_mul_psi {n : ℕ} {x : ℝ} (hx : 0 ≤ x) {W : Finset (Fin n)} (hW : W.Nonempty) :
    smallInd x W ≤ x * LayerGates.psi W.card := by
  have hc : 1 ≤ W.card := card_pos.2 hW
  have hc' : (1 : ℝ) ≤ W.card := by exact_mod_cast hc
  have hp := StrongDesign.psi_pos hc
  unfold smallInd
  split_ifs with h
  · have h1 := mul_le_mul_of_nonneg_left (StrongDesign.inv_le_psi hc) hx
    have h2 : 1 ≤ x * (1 / (W.card : ℝ)) := by
      rw [mul_one_div, one_le_div (by linarith only [hc'])]
      exact h
    exact h2.trans h1
  · exact mul_nonneg hx hp.le

theorem psi_le_add_smallInd {n : ℕ} {x : ℝ} (hx : 0 < x) {W : Finset (Fin n)} (hW : W.Nonempty) :
    LayerGates.psi W.card ≤ 3 * smallInd x W + 3 / x := by
  have hc : 1 ≤ W.card := card_pos.2 hW
  have hc' : (1 : ℝ) ≤ W.card := by exact_mod_cast hc
  have hp := StrongDesign.psi_le hc
  have h0 : 0 ≤ 3 / x := by positivity
  unfold smallInd
  split_ifs with h
  · have h8 : 3 / (W.card : ℝ) ≤ 3 := div_le_self (by norm_num) hc'
    linarith only [hp, h8, h0]
  · have h8 : 3 / (W.card : ℝ) ≤ 3 / x := div_le_div_of_nonneg_left (by norm_num) hx (not_le.1 h).le
    linarith only [hp, h8]

/-- The conditions on the number of sites. -/
theorem eventually_growth {c κ η : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 * ((n : ℝ) ^ 2 * Real.exp (-c * n)) ≤ κ / 4 ∧
      3 * (Real.exp 32 * Real.exp (-(η * Real.log n))) ≤ κ / 4 := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have e2 : ∀ᶠ n : ℕ in Filter.atTop, 3 * Real.exp 32 * Real.exp (-(η * Real.log (n : ℝ))) ≤ κ / 4 := by
    have h1 : Filter.Tendsto (fun n : ℕ => 3 * Real.exp 32 * Real.exp (-(η * Real.log (n : ℝ)))) Filter.atTop
        (nhds (3 * Real.exp 32 * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hlog.const_mul_atTop hη)).const_mul _
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds (by positivity))
  have e3 : ∀ᶠ n : ℕ in Filter.atTop, 3 / c ^ 2 * ((c * n) ^ 2 * Real.exp (-(c * n))) ≤ κ / 4 := by
    have h1 : Filter.Tendsto (fun n : ℕ => 3 / c ^ 2 * ((c * n) ^ 2 * Real.exp (-(c * n)))) Filter.atTop
        (nhds (3 / c ^ 2 * 0)) :=
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul _
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds (by positivity))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (e2.and e3)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ n hn
  constructor
  · have h3 : 3 / c ^ 2 * ((c * n) ^ 2 * Real.exp (-(c * n))) = 3 * ((n : ℝ) ^ 2 * Real.exp (-c * n)) := by
      rw [← neg_mul]
      field_simp
    rwa [h3] at h2
  · rwa [mul_assoc] at h1

/-- **Growth of the support.** -/
theorem exists_growth {q : ℕ} (hq : 2 ≤ q) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ∃ n₀ : ℕ, ∀ n T : ℕ, n₀ ≤ n → Even n →
      (1 + η) * (Real.log n / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1))) ≤ T → T ≤ n →
        ∀ V : Finset (Fin n), V.Nonempty → (StrongDesign.layerOp q)^[T] (smallInd (δ * n)) V ≤ κ := by
  obtain ⟨δ₀, hδ₀, H⟩ := exists_iterate_smallInd_le hq
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = min δ₀ (1 / 2) := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by rw [hδ']; exact lt_min hδ₀ (by norm_num)
  have hδ'1 : δ' ≤ 1 / 2 := by rw [hδ']; exact min_le_right _ _
  obtain ⟨c, n₁, hc, H1⟩ := H δ' hδ'0 (by rw [hδ']; exact min_le_left _ _)
  obtain ⟨n₂, H2⟩ := eventually_growth hc hκ hη
  refine ⟨min δ' (κ * δ' / 6), lt_min hδ'0 (by positivity), fun δ hδ hδ1 => ⟨max (max n₁ n₂) 2, ?_⟩⟩
  intro n T hn hev hT hTn V hV
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hnn₁ : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnn₂ : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hδa : δ ≤ δ' := hδ1.trans (min_le_left _ _)
  have hδb : δ ≤ κ * δ' / 6 := hδ1.trans (min_le_right _ _)
  have hδone : δ ≤ 1 := by linarith only [hδa, hδ'1]
  have hM := (SharpLower.isMarkov_layerOp (n := n) (le_trans one_le_two hq)).iterate T
  obtain ⟨h3, h4⟩ := H2 n hnn₂
  have hx : 0 ≤ δ * n := by positivity
  have hx' : 0 < δ' * n := by positivity
  -- comparison with `ψ`
  have h5 : (StrongDesign.layerOp q)^[T] (smallInd (δ * n)) V ≤
      δ * n * (StrongDesign.layerOp q)^[T] (fun W : Finset (Fin n) => LayerGates.psi W.card) V := by
    have h6 := hM.mono (smallInd (δ * n)) (fun W => δ * n * LayerGates.psi W.card + 0)
      (fun W hW => (smallInd_le_mul_psi hx hW).trans_eq (add_zero _).symm) V hV
    rw [hM.affine (δ * n) 0 (fun W => LayerGates.psi W.card) V, add_zero] at h6
    exact h6
  have h7 := iterate_psi_card_le hq hev hn2 T hV
  -- the start from all sites
  have hune : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have h8 : (StrongDesign.layerOp q)^[T] (fun W : Finset (Fin n) => LayerGates.psi W.card) (univ : Finset (Fin n)) ≤
      3 * (T * Real.exp (-c * n)) + 3 / (δ' * n) := by
    have h9 := hM.mono (fun W => LayerGates.psi W.card) (fun W => 3 * smallInd (δ' * n) W + 3 / (δ' * n))
      (fun W hW => psi_le_add_smallInd hx' hW) univ hune
    rw [hM.affine 3 (3 / (δ' * n)) (smallInd (δ' * n)) univ] at h9
    have h10 := H1 n T hnn₁ hev univ (by
      rw [card_univ, Fintype.card_fin]
      have := mul_le_mul_of_nonneg_right hδ'1 hn0.le
      linarith only [this, hn0])
    linarith only [h9, h10]
  have h11 := mul_layerRate_pow_le hq hn2 hT hTn
  have hr := pow_nonneg (StrongDesign.layerRate_pos (n := n) hq).le T
  have h12 := mul_le_mul_of_nonneg_left (h7.trans (add_le_add h8 le_rfl)) hx
  -- the three terms
  have t1 : δ * n * (3 / (δ' * n)) ≤ κ / 2 := by
    have e : δ * n * (3 / (δ' * n)) = 3 * δ / δ' := by field_simp
    rw [e, div_le_iff₀ hδ'0]
    linarith only [hδb]
  have t2 : δ * n * (3 * (T * Real.exp (-c * n))) ≤ κ / 4 := by
    have hTn' : (T : ℝ) ≤ n := by exact_mod_cast hTn
    have h13 : δ * (3 * (n * (T * Real.exp (-c * n)))) ≤ 1 * (3 * (n * (n * Real.exp (-c * n)))) := by
      refine mul_le_mul hδone ?_ (by positivity) zero_le_one
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hn0.le) (by norm_num)
      exact mul_le_mul_of_nonneg_right hTn' (Real.exp_nonneg _)
    linarith only [h3, h13]
  have t3 : δ * n * (3 * StrongDesign.layerRate n q ^ T) ≤ κ / 4 := by
    have h14 : δ * (3 * (n * StrongDesign.layerRate n q ^ T)) ≤ 1 * (3 * (n * StrongDesign.layerRate n q ^ T)) :=
      mul_le_mul_of_nonneg_right hδone (mul_nonneg (by norm_num) (mul_nonneg hn0.le hr))
    linarith only [h4, h11, h14]
  linarith only [h5, h12, t1, t2, t3]

end StrongKDesign.MatchAdd

end

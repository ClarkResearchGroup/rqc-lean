import Designs.Weak.Relative.HigherMoments.EveryCircuit.Recursion
import Designs.Weak.Relative.HigherMoments.EveryCircuit.RemoveCopy

/-!
# A bounded number of windows is a step

From the bound for one window it follows that a fixed number of consecutive windows gains or removes a copy
(`StepPays`). In all windows but the last one the weights are halved, and the bound for one window is applied to the
last.

## Main result

* **`stepPays_of_oneWindowBound`**: 200 windows are a step with the weight `v = a / 4` and the price
  `stepPrice q L a τ C m = 10¹⁰ (1 + log q) agreeConst q L a τ C m`.

**Proof idea.** Let `P` have `N` blocks, and let `w` be the state after all windows and the averages over the blocks.
1. If `N = 1`, then `w` is the Haar average.
2. If `v (N - 1) ≥ 2 z`, then halving the weight gains `z`.
3. Otherwise `N` is of order `z`. If the squared norm of `w` is at most `exp (b - z)`, this is the gain.
4. Otherwise the blocks agree along a walk with costs of order `z`
   (`agreesAlongWalk_of_oneWindowBound`). For `z ≥ c₂ ln (t + 1)`, `c₂ = 1 / (4 K)`, a copy `c` is removed. Averaging a
   copy commutes with the gates and with the averages over the blocks, so what remains is the state after all windows
   that belongs to `dropCopyAt c Y`. For smaller `z` the state is compared with the Haar average.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The constant for the number of blocks and for the costs of the walk, in units of `z`. -/
def agreeConst (q : ℕ) (L a τ C : ℝ) (m : ℕ) : ℝ := walkConst q L τ C m * (1 + 16 / a)

/-- The price of one copy in a step. -/
def stepPrice (q : ℕ) (L a τ C : ℝ) (m : ℕ) : ℝ := 10 ^ 10 * (1 + Real.log q) * agreeConst q L a τ C m

theorem one_le_agreeConst {q : ℕ} (hq : 2 ≤ q) {L a τ C : ℝ} (m : ℕ) (hL : 1 ≤ L) (ha : 0 < a) (hτ : 0 < τ)
    (hC : 0 ≤ C) : 1 ≤ agreeConst q L a τ C m :=
  one_le_mul_of_one_le_of_one_le (one_le_walkConst hq m hL hτ hC)
    (le_add_of_nonneg_right (div_nonneg (by norm_num) ha.le))

/-- The price of a step covers the comparison with the Haar average and the removal of a copy. -/
theorem add_dropConst_le_stepPrice {q : ℕ} (hq : 2 ≤ q) {L a τ C : ℝ} (m : ℕ) (hL : 1 ≤ L) (ha : 0 < a) (hτ : 0 < τ)
    (hC : 0 ≤ C) : 100 + dropConst q (agreeConst q L a τ C m) (1 / (4 * agreeConst q L a τ C m)) ≤
      stepPrice q L a τ C m := by
  have h1 := one_le_agreeConst hq m hL ha hτ hC
  have h2 := half_le_log_q hq
  unfold dropConst stepPrice
  generalize agreeConst q L a τ C m = K at h1
  have h3 := one_le_mul_of_one_le_of_one_le (show 1 ≤ 1 + Real.log q by linarith only [h2]) h1
  rw [one_div_one_div]
  linarith only [h3]

/-- The price of a step is at least one. -/
theorem one_le_stepPrice {q : ℕ} (hq : 2 ≤ q) {L a τ C : ℝ} (m : ℕ) (hL : 1 ≤ L) (ha : 0 < a) (hτ : 0 < τ)
    (hC : 0 ≤ C) : 1 ≤ stepPrice q L a τ C m := by
  have h1 := one_le_mul_of_one_le_of_one_le (show 1 ≤ 1 + Real.log q by linarith only [half_le_log_q hq])
    (one_le_agreeConst hq m hL ha hτ hC)
  unfold stepPrice
  linarith only [h1]

/-- **From one window to a step.** Any 200 consecutive windows are a step, with the weight `a / 4` and the price
`stepPrice`. -/
theorem stepPays_of_oneWindowBound {q : ℕ} (hq : 2 ≤ q) {L a τ C : ℝ} {m : ℕ} (hL : 1 ≤ L)
    (hgate : GateAverageBound q (1 / 10) L 0 1) (ha : 0 < a) (ha1 : a ≤ 1) (hτ : 0 < τ) (hC : 0 ≤ C)
    (h : OneWindowBound q L a τ C m) {n : ℕ} {Ws : List (List (Edge n))} (hn : 2 ≤ n) (hWs : ∀ B ∈ Ws, IsWindow B)
    (hlen : Ws.length = 200) : StepPays q (a / 4) (stepPrice q L a τ C m) Ws.flatten := by
  -- the weight
  obtain ⟨v, hv⟩ : ∃ v, v = a / 4 := ⟨_, rfl⟩
  have hv0 : 0 < v := by linarith only [hv, ha]
  have hva₀ : v ≤ 1 / 4 := by linarith only [hv, ha1]
  have hva : v ≤ a / 4 := hv.le
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 4 / a := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    exact div_pos (by norm_num) ha
  have hvu : v * u = 1 := by
    rw [hv, hu]
    field_simp
  -- the constants of the last window
  obtain ⟨K₁, hK₁d⟩ : ∃ K₁, K₁ = walkConst q L τ C m := ⟨_, rfl⟩
  have hK₁ : 1 ≤ K₁ := by
    rw [hK₁d]
    exact one_le_walkConst hq m hL hτ hC
  have hD := add_dropConst_le_stepPrice hq m hL ha hτ hC
  obtain ⟨K, hKd⟩ : ∃ K, K = agreeConst q L a τ C m := ⟨_, rfl⟩
  have hK : K = K₁ * (1 + 4 * u) := by
    rw [hKd, hK₁d, hu, agreeConst]
    ring
  have hK4 : 1 + 4 * u ≤ K := by
    rw [hK]
    exact le_mul_of_one_le_left (by linarith only [hu0]) hK₁
  have hK1 : 1 ≤ K := by linarith only [hK4, hu0]
  rw [← hKd] at hD
  obtain ⟨c₂, hc₂d⟩ : ∃ c₂, c₂ = 1 / (4 * K) := ⟨_, rfl⟩
  have hc₂ : 0 < c₂ := by
    rw [hc₂d]
    exact one_div_pos.2 (by linarith only [hK1])
  rw [← hc₂d] at hD
  obtain ⟨D₂, hD₂d⟩ : ∃ D₂, D₂ = dropConst q K c₂ := ⟨_, rfl⟩
  have hD₂ : 0 ≤ D₂ := by
    rw [hD₂d, dropConst]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith only [half_le_log_q hq]))
      (add_nonneg (by linarith only [hK1]) (one_div_pos.2 hc₂).le)
  rw [← hD₂d] at hD
  obtain ⟨D, hDd⟩ : ∃ D, D = stepPrice q L a τ C m := ⟨_, rfl⟩
  rw [← hv, ← hDd]
  rw [← hDd] at hD
  -- the number of windows
  have hs1 : (8 : ℝ) * (57 / 58) ^ 199 ≤ 1 / 2 := by norm_num
  have hs2 : (8 : ℝ) * (57 / 58) ^ 200 ≤ 1 / 2 := by norm_num
  have hn1 : 1 ≤ n := by omega
  have hf := isSize_extraBlocks hn1
  -- weights are halved
  have hhalve : ∀ Vs : List (List (Edge n)), (∀ B ∈ Vs, IsWindow B) → (8 : ℝ) * (57 / 58) ^ Vs.length ≤ 1 / 2 →
      ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (b w : ℝ),
        0 ≤ w → w ≤ v → FineBound extraBlocks t w b Y →
          FineBound extraBlocks t (w / 2) b (chanList t 0 α Vs.flatten Y) := by
    intro Vs hVs hl t α _ _ Y b w hw hwv hY
    refine (fineDecay_of_isWindow hq hn1 hVs t α Y b w hw (hwv.trans hva₀) hY).mono_weight hf ?_
    have h1 := mul_le_mul_of_nonneg_right hl hw
    linarith only [h1]
  have hall := hhalve Ws hWs (by rw [hlen]; exact hs2)
  refine ⟨fun x => ?_, hall, fun t α _ _ Y hY hsY b b' b'' B z hz hb hb' hb'' h1 h2 h3 P hP => ?_⟩
  · obtain ⟨W, Vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain ⟨e, he, hx⟩ := exists_gate_at_of_isWindow hn (hWs W List.mem_cons_self) x
    exact ⟨e, by rw [List.flatten_cons]; exact List.mem_append_left _ he, hx⟩
  have hfP := hf.nonneg P hP
  have hvf := mul_nonneg hv0.le hfP
  have ht0 : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
  have hD₂t : 0 ≤ D₂ * ((t : ℝ) + 1) := mul_nonneg hD₂ ht0
  replace h2 : b' + (100 + D₂) * z ≤ B := by linarith only [h2, mul_le_mul_of_nonneg_right hD hz.le]
  replace h3 : b'' + (100 + D₂) * ((t : ℝ) + 1) ≤ B := by linarith only [h3, mul_le_mul_of_nonneg_right hD ht0]
  -- one block
  rcases lt_or_ge (extraBlocks P) 1 with hf1 | hf1
  · refine (hsN_partCE_le_of_lt_one hq hf hP hf1 (posSemidef_chanList (t + 1) 0 α _ hY)).trans ?_
    rw [haarCE_chanList]
    refine hb''.trans (Real.exp_le_exp.2 ?_)
    linarith only [h3, hvf, ht0, hD₂t]
  -- many blocks
  rcases le_or_gt (2 * z) (v * extraBlocks P) with hz1 | hz1
  · refine (hall (t + 1) α Y b v hv0.le le_rfl hb P hP).trans (Real.exp_le_exp.2 ?_)
    linarith only [h1, hz1]
  have hN : (nBlocks P : ℝ) ≤ 4 * u * z := by
    have h4 := mul_le_mul_of_nonneg_left hz1.le hu0.le
    have h5 : u * (v * extraBlocks P) = extraBlocks P := by rw [← mul_assoc, mul_comm u v, hvu, one_mul]
    have h6 := hf.nBlocks_le P hP
    linarith only [h4, h5, h6, hf1]
  -- the last window
  obtain ⟨Vs, W, rfl⟩ : ∃ Vs W, Ws = Vs ++ [W] := by
    rcases List.eq_nil_or_concat Ws with h4 | ⟨Vs, W, h4⟩
    · rw [h4] at hlen
      exact absurd hlen (by simp)
    · exact ⟨Vs, W, h4.trans List.concat_eq_append⟩
  have hVl : Vs.length = 199 := by
    rw [List.length_append, List.length_singleton] at hlen
    omega
  have hW : IsWindow W := hWs W (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = chanList (t + 1) 0 α Vs.flatten Y := ⟨_, rfl⟩
  have hY'b : FineBound potPhi (t + 1) a b Y' := by
    intro Q hQ
    have h4 := hhalve Vs (fun B hB => hWs B (List.mem_append_left _ hB)) (by rw [hVl]; exact hs1) (t + 1) α Y b v hv0.le
      le_rfl hb Q hQ
    rw [← hY'] at h4
    refine h4.trans (Real.exp_le_exp.2 (add_le_add le_rfl ?_))
    have h5 : extraBlocks Q ≤ 4 * potPhi Q := by
      unfold extraBlocks
      linarith only [nBlocks_le_potPhi Q]
    have h6 := mul_le_mul_of_nonneg_left h5 (half_pos hv0).le
    have h7 := mul_le_mul_of_nonneg_right hva (potPhi_nonneg Q)
    linarith only [h6, h7, mul_nonneg ha.le (potPhi_nonneg Q)]
  obtain ⟨w, hw⟩ : ∃ w, w = partCE (t + 1) α P (chanList (t + 1) 0 α W Y') := ⟨_, rfl⟩
  have hflat : chanList (t + 1) 0 α (Vs ++ [W]).flatten Y = chanList (t + 1) 0 α W Y' := by
    rw [hY', ← chanList_append]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hE := isCondExp_partCE (q := q) (t + 1) α hP.1
  have hw0 : w.PosSemidef := by
    rw [hw, ← hflat]
    exact hE.posSemidef _ (posSemidef_chanList (t + 1) 0 α _ hY)
  have hwP : partCE (t + 1) α P w = w := by
    rw [hw]
    exact hE.idem _
  rw [hflat, ← hw]
  -- the norm has decreased
  rcases le_or_gt (hsN w) (Real.exp (b - z)) with h4 | h4
  · refine h4.trans (Real.exp_le_exp.2 ?_)
    linarith only [h1, hvf]
  -- the blocks agree
  have hNz : (nBlocks P : ℝ) ≤ K * z := by
    have h5 := mul_le_mul_of_nonneg_right hK4 hz.le
    linarith only [h5, hN, hz]
  have hagree : AgreesAlongWalk P (K * z) w := by
    have h5 := agreesAlongWalk_of_oneWindowBound hq hL hgate hτ hC h Y' hn1 hW hP hY'b hz.le (by rw [← hw]; exact h4.le)
    rw [← hw, ← hK₁d] at h5
    refine h5.mono ?_
    rw [hK, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hK₁])
    linarith only [hN]
  rcases le_total z (c₂ * Real.log ((t : ℝ) + 1)) with h5 | h5
  · -- the Haar average
    have h6 := hsN_le_haarCE_of_agrees hq hK1 hn1 hP hw0 hwP hz (by rw [← hc₂d]; exact h5) hNz hagree
    have h7 : haarCE (t + 1) 0 α w = haarCE (t + 1) 0 α Y := by
      rw [hw, haarCE_partCE, ← hflat, haarCE_chanList]
    rw [h7] at h6
    refine le_exp_of_le_mul h6 hb'' ?_
    linarith only [h3, hvf, hD₂t]
  · -- a copy is removed
    obtain ⟨c, h6⟩ := exists_hsN_le_dropCopyAt hq hK1 hc₂ hn1 hP hw0 hwP hz h5 hNz hagree
    have h7 := hall t _ (dropCopyAt t α c Y) b' v hv0.le le_rfl (hb' c) P hP
    rw [← hD₂d] at h6
    rw [← dropCopyAt_chanList, ← dropCopyAt_partCE, hflat, ← hw] at h7
    refine le_exp_of_le_mul h6 h7 ?_
    linarith only [h2, hvf, hz]

end StrongKDesign

end

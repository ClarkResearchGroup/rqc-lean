import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.BurnIn
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Circuit
import Misc.Designs.Sharpenings.StrongAdditiveUniform.PairOneGate

/-!
# The recursion for the components, with constants that do not depend on `J/n`

Both kinds of random circuits have the property `Circuit.CompDecays`: if the components on `w ≤ J` sites are at most `z^w`
at all times, with `J ≤ c n`, then after enough steps the squares of the components on `w ≤ J'` sites have a bounded sum.
The constants `z`, `c`, `D`, `C` do not depend on `J`, `J'`, `n` or the number of copies. The number `J'` of sites is limited
by `J' log (3 n / J') ≤ J log (1/z)`.

## Main results

* **`exists_compDecays_pairCircuit`**: gates on random pairs, after `n log n / (4 (1 - u))` gates, `u = 2/(q² + 1)`;
* **`exists_compDecays_matchCircuit`**: random perfect matchings, after `log n / (2 log (1/u))` layers.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd

/-! ## The sum over the small sets -/

/-- The number of nonempty sets of at most `J'` sites is at most `(3 n / J')^J'`. -/
theorem sum_choose_small_le {n J' : ℕ} (hn : 1 ≤ n) (hJ : 1 ≤ J') (hJn : J' ≤ n) :
    ∑ w ∈ Icc 1 J', (n.choose w : ℝ) ≤ (3 * (n : ℝ) / J') ^ J' := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hJ0 : (0 : ℝ) < J' := by exact_mod_cast hJ
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (J' : ℝ) / n := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hn0]; exact_mod_cast hJn
  have h1 : (∑ w ∈ Icc 1 J', (n.choose w : ℝ)) * x ^ J' ≤ (x + 1) ^ n := by
    rw [sum_mul, add_pow]
    have hsub : Icc 1 J' ⊆ range (n + 1) := by
      intro w hw
      rw [mem_Icc] at hw
      exact mem_range.2 (by omega)
    refine (sum_le_sum fun w hw => ?_).trans (sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => by positivity)
    rw [one_pow, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0.le hx1 (mem_Icc.1 hw).2) (Nat.cast_nonneg _)
  have h2 : (x + 1) ^ n ≤ 3 ^ J' := by
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n).trans ?_
    rw [← Real.exp_nat_mul]
    have e : (n : ℝ) * x = (J' : ℝ) * 1 := by rw [hx]; field_simp
    rw [e, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) J'
  have e : (3 * (n : ℝ) / J') ^ J' = 3 ^ J' / x ^ J' := by
    rw [← div_pow, hx]
    congr 1
    field_simp
  rw [e, le_div_iff₀ (pow_pos hx0 _)]
  exact h1.trans h2

/-- The condition on `J'` says that the number of small sets is at most `z^(-J)`. -/
theorem pow_mul_count_le {n J J' : ℕ} (hn : 1 ≤ n) (hJ : 1 ≤ J') (hJn : J' ≤ n) {z : ℝ} (hz : 0 < z)
    (hlog : J' * Real.log (3 * n / J') ≤ J * Real.log (1 / z)) :
    z ^ J * ∑ w ∈ Icc 1 J', (n.choose w : ℝ) ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hJ0 : (0 : ℝ) < J' := by exact_mod_cast hJ
  have h1 : (3 * (n : ℝ) / J') ^ J' ≤ (1 / z) ^ J := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact hlog
  have h2 := mul_le_mul_of_nonneg_left ((sum_choose_small_le hn hJ hJn).trans h1) (pow_nonneg hz.le J)
  rwa [← mul_pow, mul_one_div, div_self hz.ne', one_pow] at h2

/-- A sum over the sets of `1` to `J'` sites of a function of the number of sites. -/
theorem sum_small_sets (n J' : ℕ) (hJn : J' ≤ n) (g : ℕ → ℝ) :
    ∑ B : Finset (Fin n), (if 1 ≤ B.card ∧ B.card ≤ J' then g B.card else 0) =
      ∑ w ∈ Icc 1 J', (n.choose w : ℝ) * g w := by
  have h := sum_powerset_card (univ : Finset (Fin n)) fun w => if 1 ≤ w ∧ w ≤ J' then g w else 0
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  rw [h]
  have hsub : Icc 1 J' ⊆ range (n + 1) := by
    intro w hw
    rw [mem_Icc] at hw
    exact mem_range.2 (by omega)
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun w hw => ?_
    rw [ite_eq_left (mem_Icc.1 hw)]
  · intro w _ hw
    rw [ite_eq_right fun h => hw (mem_Icc.2 h), mul_zero]

/-- **The sum of the squares over the small sets**, from a bound `g |B| + ρ` with `ρ² ≤ z^J`. -/
theorem sum_small_sq_le {n J J' : ℕ} (hn : 1 ≤ n) (hJn : J' ≤ n) {z ρ S : ℝ} (hz : 0 < z)
    (hlog : J' * Real.log (3 * n / J') ≤ J * Real.log (1 / z)) (hρ : ρ ^ 2 ≤ z ^ J) {f : Finset (Fin n) → ℝ}
    (hf0 : ∀ B, 0 ≤ f B) {g : ℕ → ℝ} (hf : ∀ B : Finset (Fin n), 1 ≤ B.card → B.card ≤ J' → f B ≤ g B.card + ρ)
    (hS : ∑ w ∈ Icc 1 J', (n.choose w : ℝ) * g w ^ 2 ≤ S) :
    ∑ B : Finset (Fin n), (if 1 ≤ B.card ∧ B.card ≤ J' then f B ^ 2 else 0) ≤ 2 * S + 2 := by
  have hcount : ρ ^ 2 * ∑ w ∈ Icc 1 J', (n.choose w : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos J' with h | h
    · subst h
      simp
    exact (mul_le_mul_of_nonneg_right hρ (sum_nonneg fun _ _ => Nat.cast_nonneg _)).trans
      (pow_mul_count_le hn h hJn hz hlog)
  have h1 : ∑ B : Finset (Fin n), (if 1 ≤ B.card ∧ B.card ≤ J' then f B ^ 2 else 0) ≤
      ∑ B : Finset (Fin n), (if 1 ≤ B.card ∧ B.card ≤ J' then 2 * g B.card ^ 2 + 2 * ρ ^ 2 else 0) := by
    refine sum_le_sum fun B _ => ?_
    split_ifs with h
    · exact (pow_le_pow_left₀ (hf0 B) (hf B h.1 h.2) 2).trans (add_sq_le_two _ _)
    · exact le_rfl
  have e : ∑ w ∈ Icc 1 J', (n.choose w : ℝ) * (2 * g w ^ 2 + 2 * ρ ^ 2) =
      2 * ∑ w ∈ Icc 1 J', (n.choose w : ℝ) * g w ^ 2 + 2 * (ρ ^ 2 * ∑ w ∈ Icc 1 J', (n.choose w : ℝ)) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by ring
  refine h1.trans ?_
  rw [sum_small_sets n J' hJn fun w => 2 * g w ^ 2 + 2 * ρ ^ 2, e]
  linarith only [hS, hcount]

/-! ## Random pairs -/

/-- **The components under random pairs.** The sum of the squares is bounded after `n log n / (4 (1 - u))` gates. -/
theorem exists_compDecays_pairCircuit {q : ℕ} (hq : 2 ≤ q) : ∃ (z c D C : ℝ), 0 < z ∧ z < 1 ∧ 0 < c ∧ 0 ≤ D ∧
    ∀ (n : ℕ) (hn : 2 ≤ n) (J J' : ℕ), 5 ≤ n → 1 ≤ J → J' ≤ J → (J : ℝ) ≤ c * n →
      J' * Real.log (3 * n / J') ≤ J * Real.log (1 / z) →
      ∀ T : ℕ, n * Real.log n / (4 * (1 - rateU q)) + C * n ≤ T → ∀ t : ℕ, (pairCircuit hn).CompDecays q t J J' z D T := by
  refine ⟨1 / 60, 1 / 300, 10, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro n hn J J' hn5 _ hJ' hJc hlog T hT t α _ _ Z π N hN h
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn5' : (5 : ℝ) ≤ n := by exact_mod_cast hn5
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hJn : 2 * J ≤ n := by
    have : ((2 * J : ℕ) : ℝ) ≤ n := by push_cast; linarith only [hJc, hn0]
    exact_mod_cast this
  have hu0 := rateU_pos q
  have hu1 := rateU_le hq
  have ha0 := rateA_pos q
  have ha1 := rateA_le hq
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 - rateU q := ⟨_, rfl⟩
  have hr0 : 0 < r := by linarith only [hr, hu1]
  have hr35 : 3 / 5 ≤ r := by linarith only [hr, hu1]
  have hr1 : r ≤ 1 := by linarith only [hr, hu0]
  have hra : rateA q ≤ r := by linarith only [hr35, ha1]
  have hJa : 2 * rateA q * J ≤ (r - rateA q) * n := by
    have h1 : 2 * rateA q * J ≤ 9 / 10 * (1 / 300 * n) :=
      mul_le_mul (by linarith only [ha1]) hJc hJ0 (by norm_num)
    have h2 : 3 / 20 * (n : ℝ) ≤ (r - rateA q) * n := mul_le_mul_of_nonneg_right (by linarith only [hr35, ha1]) hn0.le
    linarith only [h1, h2, hn0]
  have hzJ : (1 / 60 : ℝ) ^ 2 + 1 / 12 * ((J : ℝ) / n) ≤ 1 / 1600 := by
    have : (J : ℝ) / n ≤ 1 / 300 := by rw [div_le_iff₀ hn0]; exact hJc
    linarith only [this]
  have hsq : √((1 / 60 : ℝ) ^ 2 + 1 / 12 * ((J : ℝ) / n)) ≤ 1 / 40 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, hzJ.trans (by norm_num)⟩
  have hsq0 := Real.sqrt_nonneg ((1 / 60 : ℝ) ^ 2 + 1 / 12 * ((J : ℝ) / n))
  have hcT : ∀ s w, 1 ≤ w → w ≤ J → supComp π N (annChanW t 0 α (unifW n) s Z) w ≤ (1 / 60) ^ w := by
    intro s w hw hwJ
    refine supComp_le hN (by positivity) fun B hB => ?_
    have := h s B (hB.symm ▸ hw) (hB.symm ▸ hwJ)
    rwa [run_pairCircuit, hB] at this
  have hrec := pairRec_supComp (J := J) hq hn (by omega) hN Z π
  rw [← hr] at hrec
  have hz1 : 30 * rateA q * √((1 / 60 : ℝ) ^ 2 + 1 / 12 * ((J : ℝ) / n)) ≤ r := by
    have := mul_le_mul (show 30 * rateA q ≤ 27 / 2 by linarith only [ha1]) hsq hsq0 (by norm_num)
    linarith only [this, hr35]
  have hz3 : 4 * rateA q * √((1 / 60 : ℝ) ^ 2 + 1 / 12 * ((J : ℝ) / n)) ≤ r * (1 / 12) := by
    have := mul_le_mul (show 4 * rateA q ≤ 9 / 5 by linarith only [ha1]) hsq hsq0 (by norm_num)
    linarith only [this, hr35]
  have hmain := pairRec_le (y := 1 / 12) (z := 1 / 60) hn5 hJn hr0 hr1 ha0 hra hJa (by norm_num) (by norm_num) hcT hrec hz1
    (by linarith only [hzJ]) hz3 (by linarith only [hr1]) T
  -- the main term after `T` gates
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = pairX r (rateA q) n (1 / 60) T := ⟨_, rfl⟩
  have hz9 : 9 * rateA q * (1 / 60) ≤ r := by linarith only [ha1, hr35]
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact (pairX_nonneg_le hn5' hr0 hr1 ha0 (by norm_num) hz9 T).1
  have hXn : X ≤ Real.exp 4 * (1 / 60) ^ 2 * (1 / n) := by
    rw [hX]
    refine (pairX_le hn5' hr0 hr1 ha0 (by norm_num) hz9 T).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : Real.log n ≤ 4 * r / n * T := by
      rw [zero_mul, add_zero, ← hr, div_le_iff₀ (by positivity)] at hT
      rw [div_mul_eq_mul_div, le_div_iff₀ hn0]
      linarith only [hT]
    refine (Real.exp_le_exp.2 (show -(4 * r / n) * T ≤ -Real.log n by linarith only [h1])).trans (le_of_eq ?_)
    rw [Real.exp_neg, Real.exp_log hn0, one_div]
  have hnX : 2 * n * X ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hXn (show (0 : ℝ) ≤ 2 * n by positivity)
    have e : 2 * (n : ℝ) * (Real.exp 4 * (1 / 60) ^ 2 * (1 / n)) = Real.exp 4 / 1800 := by field_simp; ring
    have h4 : Real.exp 4 ≤ 81 := by
      have e4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e4]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1 ≤ 3 by
        linarith only [Real.exp_one_lt_d9]) 4).trans (by norm_num)
    rw [e] at h1
    linarith only [h1, h4]
  have hS : ∑ w ∈ Icc 1 J', (n.choose w : ℝ) * pairG (1 / 12) n X w ^ 2 ≤ 4 := by
    refine (sum_choose_mul_sq_le hn1 hX0 (by norm_num) (by linarith only [Real.exp_one_lt_d9])).trans ?_
    have h1 : Real.exp (2 * n * X) ≤ Real.exp 1 := Real.exp_le_exp.2 hnX
    linarith only [h1, Real.exp_one_lt_d9]
  have hρ : ((1 / 60 : ℝ) ^ J) ^ 2 ≤ (1 / 60) ^ J := by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have key := sum_small_sq_le (n := n) (J := J) (J' := J') hn1 (by omega) (z := 1 / 60) (by norm_num) hlog hρ
    (f := fun B => compNorm π B ((pairCircuit hn).run q t 0 α T Z) / N)
    (fun B => div_nonneg (burnIn_compNorm_nonneg π B _) hN.le) (g := pairG (1 / 12) n X) (fun B hB1 hBJ => by
      rw [div_le_iff₀ hN, run_pairCircuit, hX]
      refine (compNorm_le_supComp π hN _ B).trans (mul_le_mul_of_nonneg_right ?_ hN.le)
      exact hmain B.card hB1 (hBJ.trans hJ')) hS
  have e : ∑ B : Finset (Fin n), (if 1 ≤ B.card ∧ B.card ≤ J' then
        compNorm π B ((pairCircuit hn).run q t 0 α T Z) ^ 2 else 0) =
      (∑ B : Finset (Fin n), (if 1 ≤ B.card ∧ B.card ≤ J' then
        (compNorm π B ((pairCircuit hn).run q t 0 α T Z) / N) ^ 2 else 0)) * N ^ 2 := by
    rw [sum_mul]
    refine sum_congr rfl fun B _ => ?_
    split_ifs
    · rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')]
    · rw [zero_mul]
  rw [e]
  exact mul_le_mul_of_nonneg_right (key.trans (by norm_num)) (sq_nonneg N)

/-! ## Random matchings -/

variable {n q t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- Gates do not change an operator in which all sites are depolarized. -/
theorem chanList_depol_univ (hq : 1 ≤ q) (l : List (Edge n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    chanList t 0 α l (depol univ X) = depol univ X := by
  induction l with
  | nil => rw [chanList_nil]
  | cons e l ih => rw [chanList_cons, gateCE_depol_of_mem hq (mem_univ _) (mem_univ _), ih]

/-- **One matching**, with a bound that is only needed for nonempty sets. -/
theorem compNorm_matchLayer_le_of_nonempty (hq : 2 ≤ q) (hn : Even n) (π : Equiv.Perm (Fin t)) (σ : Equiv.Perm (Fin n))
    {B : Finset (Fin n)} (hB : 1 ≤ B.card) {y ρ θ : ℝ} (hy : 0 ≤ y) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (h : ∀ B' : Finset (Fin n), 1 ≤ B'.card → B'.card ≤ 2 * B.card → compNorm π B' Z ≤ (y ^ B'.card + ρ) * θ) :
    compNorm π B (chanList t 0 α (matchLayer σ) Z) ≤
      (oneW q y ^ (B.card - 2 * insideCount B σ) * twoW q y ^ insideCount B σ +
        ρ * ((rateU q + rateA q) ^ (B.card - 2 * insideCount B σ) * (1 + 2 * rateA q) ^ insideCount B σ)) * θ := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨W, hW⟩ : ∃ W, W = permR n q α π * Z := ⟨_, rfl⟩
  have hD : depol univ W = siteComp ∅ W := by
    rw [siteComp_apply, powerset_empty, sum_singleton, card_empty, pow_zero, one_smul, union_empty, compl_empty]
  have hsub : ∀ B' : Finset (Fin n), siteComp B' (W - depol univ W) =
      if B' = ∅ then 0 else siteComp B' W := by
    intro B'
    rw [map_sub, hD, siteComp_siteComp hq1]
    split_ifs with h0
    · rw [h0, sub_self]
    · rw [sub_zero]
  have h' : ∀ B' : Finset (Fin n), B'.card ≤ 2 * B.card →
      hsNorm (siteComp B' (W - depol univ W)) ≤ (y ^ B'.card + ρ) * θ := by
    intro B' hB'
    rw [hsub]
    split_ifs with h0
    · have e : hsNorm (0 : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) = 0 := by
        simp [hsNorm, hsN]
      rw [e]
      exact mul_nonneg (add_nonneg (pow_nonneg hy _) hρ) hθ
    · rw [hW]
      exact h B' (card_pos.2 (nonempty_iff_ne_empty.2 h0)) hB'
  have hc := oneCount_add_insideCount hn B σ
  have hc1 : oneCount B (matchLayer σ) = B.card - 2 * insideCount B σ := by omega
  have k := hsNorm_siteComp_chanList_le hq (W - depol univ W) (y := y) (ρ := ρ) (θ := θ) (matchLayer σ)
    (pairwise_matchLayer σ) B 0 (by rw [twoCount_matchLayer]; omega) (fun B' hB' => h' B' (by omega))
  have e : siteComp B (chanList t 0 α (matchLayer σ) (W - depol univ W)) =
      siteComp B (chanList t 0 α (matchLayer σ) W) := by
    have hB0 : B ≠ ∅ := nonempty_iff_ne_empty.1 (card_pos.1 hB)
    rw [map_sub, chanList_depol_univ hq1, map_sub, hD, siteComp_siteComp hq1, ite_eq_right hB0, sub_zero]
  rw [e, twoCount_matchLayer, hc1, pow_zero, mul_one, hW, chanList_permR_mul] at k
  exact k

/-- **The averaged layer**, with a bound that is only needed for nonempty sets. -/
theorem compNorm_layerAvg_le_of_nonempty (hq : 2 ≤ q) (hn : Even n) (π : Equiv.Perm (Fin t)) {B : Finset (Fin n)}
    (hB : 1 ≤ B.card) {y ρ θ : ℝ} (hy : 0 ≤ y) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (h : ∀ B' : Finset (Fin n), 1 ≤ B'.card → B'.card ≤ 2 * B.card → compNorm π B' Z ≤ (y ^ B'.card + ρ) * θ) :
    compNorm π B (layerAvg t 0 α Z) ≤
      StrongKDesign.permAvg n (fun σ => oneW q y ^ (B.card - 2 * insideCount B σ) * twoW q y ^ insideCount B σ +
        ρ * ((rateU q + rateA q) ^ (B.card - 2 * insideCount B σ) * (1 + 2 * rateA q) ^ insideCount B σ)) * θ := by
  have hf : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have e0 : ((n.factorial : ℂ))⁻¹ = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  have e1 : siteComp B (permR n q α π * layerAvg t 0 α Z) = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ σ : Equiv.Perm (Fin n), siteComp B (permR n q α π * chanList t 0 α (matchLayer σ) Z) := by
    unfold layerAvg
    rw [e0, Matrix.mul_smul, Matrix.mul_sum, map_smul, map_sum]
  have e2 : compNorm π B (layerAvg t 0 α Z) = (n.factorial : ℝ)⁻¹ *
      hsNorm (∑ σ : Equiv.Perm (Fin n), siteComp B (permR n q α π * chanList t 0 α (matchLayer σ) Z)) :=
    (congrArg hsNorm e1).trans (oneGate_hsNorm_smul hf _)
  rw [e2]
  unfold StrongKDesign.permAvg
  rw [mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left ((oneGate_hsNorm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)) hf
  exact compNorm_matchLayer_le_of_nonempty hq hn π σ hB hy hρ hθ h

/-- **One layer, with the exact rate.** The bound `z` per site becomes `z (u + 8 z)`. The gap in `rate_step` is `8 z + 10 d/u²`
with `d² = 2 |B|/n`; the second part goes into the term `√(|B|/n)/5`. -/
theorem scalar_step_exact (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {B : Finset (Fin n)} (hB : 1 ≤ B.card) {z ρ : ℝ}
    (hz0 : 0 ≤ z) (hz : z ≤ rateU q ^ 2 / 1000) (hρ0 : 0 ≤ ρ)
    (hη : 2 * ((B.card : ℝ) / n) ≤ (rateU q ^ 2 / 100) ^ 2) :
    StrongKDesign.permAvg n (fun σ =>
        oneW q (z + Real.sqrt (2 * ((B.card : ℝ) / n)) / 5) ^ (B.card - 2 * insideCount B σ) *
            twoW q (z + Real.sqrt (2 * ((B.card : ℝ) / n)) / 5) ^ insideCount B σ +
          ρ * ((rateU q + rateA q) ^ (B.card - 2 * insideCount B σ) * (1 + 2 * rateA q) ^ insideCount B σ)) ≤
      (z * (rateU q + 8 * z) + 1 / 5 * Real.sqrt ((B.card : ℝ) / n)) ^ B.card + ρ := by
  have hu0 := rateU_pos q
  have hu1 := rateU_le hq
  have ha0 := rateA_pos q
  have ha1 : rateA q ≤ 1 / 2 := (rateA_le hq).trans (by norm_num)
  have hua := rateU_add_rateA_le hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hw : (0 : ℝ) < B.card := by exact_mod_cast hB
  have hu2 : 0 < rateU q ^ 2 := pow_pos hu0 2
  have hu2' : rateU q ^ 2 ≤ 1 := pow_le_one₀ hu0.le (by linarith only [hu1])
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (B.card : ℝ) / n := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    positivity
  rw [← hx] at hη ⊢
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Real.sqrt (2 * x) := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact Real.sqrt_pos.2 (by positivity)
  have hdsq : d ^ 2 = 2 * x := by
    rw [hd]
    exact Real.sq_sqrt (by positivity)
  have hdle : d ≤ rateU q ^ 2 / 100 := by
    rw [hd]
    exact Real.sqrt_le_iff.2 ⟨by positivity, hη⟩
  rw [← hd]
  -- the gap
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 10 * d / rateU q ^ 2 := ⟨_, rfl⟩
  have hpu : p * rateU q ^ 2 = 10 * d := by rw [hp, div_mul_cancel₀ _ hu2.ne']
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p ≤ 1 / 10 := by
    rw [hp, div_le_iff₀ hu2]
    linarith only [hdle]
  have hz' : z ≤ 1 / 1000 := by linarith only [hz, hu2']
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 8 * z + p := ⟨_, rfl⟩
  have hg0 : 0 < g := by linarith only [hg, hz0, hp0]
  have hg1 : rateU q + g ≤ 3 / 5 := by linarith only [hg, hu1, hp1, hz']
  have hzg : z ≤ g / 8 := by linarith only [hg, hp0]
  have hdg : d ≤ g * rateU q ^ 2 / 10 := by
    have := mul_nonneg hz0 hu2.le
    rw [hg]
    linarith only [this, hpu]
  have hy0 : 0 < z + d / 5 := by positivity
  have hA : 0 < oneW q (z + d / 5) := by
    unfold oneW
    positivity
  have hD : 0 ≤ twoW q (z + d / 5) := by
    unfold twoW
    positivity
  rw [permAvg_add, permAvg_const_mul]
  refine add_le_add ?_ ?_
  · refine (permAvg_weight_le hn h2 B hA hD).trans ?_
    rw [← hx]
    refine pow_le_pow_left₀ (mul_pos hA (Real.exp_pos _)).le ?_ _
    have k1 : oneW q (z + d / 5) * Real.exp (max 1 (twoW q (z + d / 5) / oneW q (z + d / 5) ^ 2) * (x / 2)) ≤
        (rateU q + g) * (z + d / 5) :=
      rate_step hu0 hu1 ha0 ha1 hg0 (hg1.trans (by norm_num)) hz0 hzg hd0 hdg hdsq
    have k2 : 13 / 20 * d ≤ Real.sqrt x := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, hdsq]
      linarith only [hx0]
    have k3 : p * z ≤ d / 100 := by
      have := mul_le_mul_of_nonneg_left hz hp0.le
      linarith only [this, hpu]
    have k4 := mul_le_mul_of_nonneg_right hg1 (show 0 ≤ d / 5 by positivity)
    have e : (rateU q + g) * (z + d / 5) = z * (rateU q + 8 * z) + p * z + (rateU q + g) * (d / 5) := by
      rw [hg]
      ring
    rw [e] at k1
    linarith only [k1, k2, k3, k4]
  · refine mul_le_of_le_one_right hρ0 ?_
    refine (permAvg_weight_le hn h2 B (by positivity) (by positivity)).trans ?_
    rw [← hx]
    exact pow_le_one₀ (by positivity)
      (rest_step hu0 hu1 ha0 ha1 hua hg0 (by linarith only [hg1, hu0]) hd0 hdg hdsq)

/-- The recursion `z ↦ z (u + 8 z)` loses only a factor `2` against `z u^T`. -/
theorem exact_rate_step {u z s : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 2 / 5) (hz0 : 0 ≤ z) (hz : z ≤ u ^ 2 / 1000) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : z * (s * (2 - s)) * (u + 8 * (z * (s * (2 - s)))) ≤ z * (s * u * (2 - s * u)) := by
  have h1 : 0 ≤ 2 - s := by linarith only [hs1]
  have h2 : (2 - s) * (2 - s) ≤ 2 * 2 := mul_le_mul (by linarith only [hs0]) (by linarith only [hs0]) h1 two_pos.le
  have h3 : 32 * z ≤ u * (1 - u) := by nlinarith only [hz, hu0, hu1]
  have h4 : 8 * z * ((2 - s) * (2 - s)) ≤ u * (1 - u) :=
    (mul_le_mul_of_nonneg_left h2 (by linarith only [hz0])).trans (by linarith only [h3])
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ z * (s * s) from mul_nonneg hz0 (mul_nonneg hs0 hs0))
  linarith only [h5]

/-- **The bound after `T` layers.** `c T B` is the component on `B` in units of `N`. The rate per layer is exactly `u`. -/
theorem match_induct (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {c : ℕ → Finset (Fin n) → ℝ} {z ρ : ℝ} {J : ℕ}
    (hrec : ∀ (T : ℕ) (B : Finset (Fin n)) (y ρ : ℝ), 1 ≤ B.card → 0 ≤ y → 0 ≤ ρ →
      (∀ B' : Finset (Fin n), 1 ≤ B'.card → B'.card ≤ 2 * B.card → c T B' ≤ y ^ B'.card + ρ) →
        c (T + 1) B ≤ StrongKDesign.permAvg n fun σ =>
          oneW q y ^ (B.card - 2 * insideCount B σ) * twoW q y ^ insideCount B σ +
            ρ * ((rateU q + rateA q) ^ (B.card - 2 * insideCount B σ) * (1 + 2 * rateA q) ^ insideCount B σ))
    (hJ : (J : ℝ) / n ≤ (rateU q ^ 2 / 100) ^ 2) (hz0 : 0 ≤ z) (hz : z ≤ rateU q ^ 2 / 2000) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ w : ℕ, J < 2 * w → z ^ w ≤ ρ) (hstart : ∀ T B, 1 ≤ B.card → B.card ≤ J → c T B ≤ z ^ B.card) :
    ∀ (T : ℕ) (B : Finset (Fin n)), 1 ≤ B.card → B.card ≤ J →
      c T B ≤ (z * (rateU q ^ T * (2 - rateU q ^ T)) + 1 / 5 * Real.sqrt ((B.card : ℝ) / n)) ^ B.card + ρ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu0 := rateU_pos q
  have hu1 := rateU_le hq
  intro T
  have hs0 : 0 ≤ rateU q ^ T := pow_nonneg hu0.le T
  have hs1 : rateU q ^ T ≤ 1 := pow_le_one₀ hu0.le (by linarith only [hu1])
  have hzT0 : 0 ≤ z * (rateU q ^ T * (2 - rateU q ^ T)) :=
    mul_nonneg hz0 (mul_nonneg hs0 (by linarith only [hs1]))
  induction T with
  | zero =>
    intro B hB1 hB
    refine (hstart 0 B hB1 hB).trans (le_add_of_le_of_nonneg (pow_le_pow_left₀ hz0 ?_ _) hρ0)
    rw [pow_zero]
    have : 0 ≤ 1 / 5 * Real.sqrt ((B.card : ℝ) / n) := by positivity
    linarith only [this]
  | succ T ih =>
    intro B hB1 hB
    have hs0' : 0 ≤ rateU q ^ T := pow_nonneg hu0.le T
    have hs1' : rateU q ^ T ≤ 1 := pow_le_one₀ hu0.le (by linarith only [hu1])
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = z * (rateU q ^ T * (2 - rateU q ^ T)) := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by
      rw [hy]
      exact mul_nonneg hz0 (mul_nonneg hs0' (by linarith only [hs1']))
    have ih' := ih hs0' hs1' (hy ▸ hy0)
    rw [← hy] at ih'
    rcases lt_or_ge J (2 * B.card) with h | h
    · refine (hstart (T + 1) B hB1 hB).trans ((hρ _ h).trans (le_add_of_nonneg_left (pow_nonneg ?_ _)))
      exact add_nonneg hzT0 (by positivity)
    have hyz : y ≤ rateU q ^ 2 / 1000 := by
      have a : rateU q ^ T * (2 - rateU q ^ T) ≤ 1 * 2 :=
        mul_le_mul hs1' (by linarith only [hs0']) (by linarith only [hs1']) zero_le_one
      have b := mul_le_mul_of_nonneg_left a hz0
      rw [hy]
      linarith only [b, hz]
    have hx : 2 * ((B.card : ℝ) / n) ≤ (rateU q ^ 2 / 100) ^ 2 := by
      refine le_trans ?_ hJ
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hn0.le
      exact_mod_cast h
    have h1 := hrec T B (y + Real.sqrt (2 * ((B.card : ℝ) / n)) / 5) ρ hB1 (by positivity) hρ0
      fun B' hB'1 hB' => by
        have m1 : (B'.card : ℝ) ≤ 2 * B.card := by exact_mod_cast hB'
        refine (ih' B' hB'1 (hB'.trans h)).trans (add_le_add (pow_le_pow_left₀ (by positivity) ?_ _) le_rfl)
        have m2 : Real.sqrt ((B'.card : ℝ) / n) ≤ Real.sqrt (2 * ((B.card : ℝ) / n)) := by
          refine Real.sqrt_le_sqrt ?_
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right m1 hn0.le
        linarith only [m2]
    refine h1.trans ((scalar_step_exact hq hn h2 hB1 hy0 hyz hρ0 hx).trans ?_)
    refine add_le_add (pow_le_pow_left₀ (by positivity) (add_le_add ?_ le_rfl) _) le_rfl
    rw [hy, pow_succ]
    refine exact_rate_step hu0 hu1 hz0 (hz.trans ?_) hs0' hs1'
    have := sq_nonneg (rateU q)
    linarith only [this]

/-- **The components under random matchings.** The sum of the squares is bounded after `log n / (2 log (1/u))` layers. -/
theorem exists_compDecays_matchCircuit {q : ℕ} (hq : 2 ≤ q) :
    ∃ (z c D C : ℝ), 0 < z ∧ z < 1 ∧ 0 < c ∧ 0 ≤ D ∧
    ∀ (n : ℕ) (J J' : ℕ), 2 ≤ n → Even n → 1 ≤ J → J' ≤ J → (J : ℝ) ≤ c * n →
      J' * Real.log (3 * n / J') ≤ J * Real.log (1 / z) →
      ∀ T : ℕ, Real.log n / (2 * Real.log (1 / rateU q)) + C ≤ T → ∀ t : ℕ,
        (matchCircuit n).CompDecays q t J J' z D T := by
  have hu0 := rateU_pos q
  have hu1 := rateU_le hq
  have hu11 : rateU q < 1 := by linarith only [hu1]
  have hu2 : 0 < rateU q ^ 2 := pow_pos hu0 2
  have hu2' : rateU q ^ 2 ≤ 1 := pow_le_one₀ hu0.le hu11.le
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = rateU q ^ 2 / 2000 := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1' : z ≤ 1 / 2000 := by linarith only [hz, hu2']
  have hc1 : (rateU q ^ 2 / 100) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith only [hu2'])
  refine ⟨z, (rateU q ^ 2 / 100) ^ 2, 6, 0, hz0, by linarith only [hz1'], by positivity, by norm_num, ?_⟩
  intro n J J' h2 heven _ hJ' hJc hlog T hT t α _ _ Z π N hN h
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hJn : J ≤ n := by
    have : (J : ℝ) ≤ n := hJc.trans (mul_le_of_le_one_left hn0.le hc1)
    exact_mod_cast this
  have hJ'n : J' ≤ n := hJ'.trans hJn
  have hz1 : z ≤ 1 := by linarith only [hz1']
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = √z ^ J := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ2 : ρ ^ 2 ≤ z ^ J := by
    rw [hρ, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hz0.le]
  have hρz : ∀ w : ℕ, J < 2 * w → z ^ w ≤ ρ := by
    intro w hw
    have e : z ^ w = √z ^ (2 * w) := by rw [pow_mul, Real.sq_sqrt hz0.le]
    rw [e, hρ]
    exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hz1) hw.le
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Finset (Fin n) → ℝ,
      f = fun s B => compNorm π B ((matchCircuit n).run q t 0 α s Z) / N := ⟨_, rfl⟩
  have hf0 : ∀ s B, 0 ≤ f s B := fun s B => by
    rw [hf]
    exact div_nonneg (burnIn_compNorm_nonneg π B _) hN.le
  have hrec : ∀ (s : ℕ) (B : Finset (Fin n)) (y ρ : ℝ), 1 ≤ B.card → 0 ≤ y → 0 ≤ ρ →
      (∀ B' : Finset (Fin n), 1 ≤ B'.card → B'.card ≤ 2 * B.card → f s B' ≤ y ^ B'.card + ρ) →
        f (s + 1) B ≤ StrongKDesign.permAvg n fun σ =>
          oneW q y ^ (B.card - 2 * insideCount B σ) * twoW q y ^ insideCount B σ +
            ρ * ((rateU q + rateA q) ^ (B.card - 2 * insideCount B σ) * (1 + 2 * rateA q) ^ insideCount B σ) := by
    intro s B y ρ' hB hy hρ' h'
    rw [hf] at h' ⊢
    have h1 := compNorm_layerAvg_le_of_nonempty hq heven π hB hy hρ' hN.le
      (Z := (matchCircuit n).run q t 0 α s Z) fun B' hB'1 hB' => (div_le_iff₀ hN).1 (h' B' hB'1 hB')
    show compNorm π B ((matchCircuit n).run q t 0 α (s + 1) Z) / N ≤ _
    rw [div_le_iff₀ hN, run_matchCircuit, matchOut_succ, ← run_matchCircuit]
    exact h1
  have hmain := match_induct hq heven h2 (J := J) (z := z) (ρ := ρ) hrec
    (by rw [div_le_iff₀ hn0]; exact hJc) hz0.le hz.le hρ0 hρz (fun s B hB1 hBJ => by
      rw [hf]
      exact (div_le_iff₀ hN).2 (h s B hB1 hBJ))
  have hT1 : (n : ℝ) * rateU q ^ (2 * T) ≤ 1 := mul_pow_le_one_of_log_le hu0 hu11 hn1 (by linarith only [hT])
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = z * (rateU q ^ T * (2 - rateU q ^ T)) := ⟨_, rfl⟩
  have hmainT := hmain T
  rw [← hy] at hmainT
  have hzr : (n : ℝ) * y ^ 2 ≤ 1 / 100 := by
    have hs0 : 0 ≤ rateU q ^ T := pow_nonneg hu0.le T
    have hs1 : rateU q ^ T ≤ 1 := pow_le_one₀ hu0.le hu11.le
    have e : (n : ℝ) * y ^ 2 = z ^ 2 * (2 - rateU q ^ T) ^ 2 * ((n : ℝ) * rateU q ^ (2 * T)) := by
      rw [hy, mul_comm 2 T, pow_mul]
      ring
    rw [e]
    have m1 : z ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hz0.le (by linarith only [hz1']) 2
    have m2 : (2 - rateU q ^ T) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by linarith only [hs1]) (by linarith only [hs0]) 2
    have m3 := mul_le_mul m1 m2 (sq_nonneg _) (by norm_num)
    exact (mul_le_of_le_one_right (by positivity) hT1).trans (m3.trans (by norm_num))
  have hS : ∑ w ∈ Icc 1 J', (n.choose w : ℝ) *
      ((y + 1 / 5 * Real.sqrt ((w : ℝ) / n)) ^ w) ^ 2 ≤ 2 := by
    refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (sq_bound_le (w := w) hn1 hzr)
      (Nat.cast_nonneg _)).trans ?_
    refine (sum_le_sum fun w _ => choose_mul_pow_le hn1 le_rfl w).trans ?_
    have hsub : Icc 1 J' ⊆ range (J' + 1) := by
      intro w hw
      rw [mem_Icc] at hw
      exact mem_range.2 (by omega)
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (sum_geometric_two_le _)
  have key := sum_small_sq_le (n := n) (J := J) (J' := J') hn1 hJ'n hz0 hlog hρ2 (f := f T) (hf0 T)
    (g := fun w => (y + 1 / 5 * Real.sqrt ((w : ℝ) / n)) ^ w)
    (fun B hB1 hBJ => hmainT B hB1 (hBJ.trans hJ')) hS
  have e : ∑ B : Finset (Fin n), (if 1 ≤ B.card ∧ B.card ≤ J' then
        compNorm π B ((matchCircuit n).run q t 0 α T Z) ^ 2 else 0) =
      (∑ B : Finset (Fin n), (if 1 ≤ B.card ∧ B.card ≤ J' then f T B ^ 2 else 0)) * N ^ 2 := by
    rw [sum_mul]
    refine sum_congr rfl fun B _ => ?_
    split_ifs
    · rw [hf, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')]
    · rw [zero_mul]
  rw [e]
  exact mul_le_mul_of_nonneg_right (key.trans (by norm_num)) (sq_nonneg N)

end StrongKDesign.UnifAdd

end

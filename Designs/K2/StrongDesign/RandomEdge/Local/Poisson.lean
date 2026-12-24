import StrongDesign.RandomEdge.Hit
import StrongDesign.RandomEdge.Local.Semigroup

/-!
# Strong 2-designs from a hitting time in continuous time

`semi q w univ Λ` is the average of `annVoter q w ^ N` over a Poisson number `N` of gates with mean `Λ`. If from
every site every other site is active at time `Λ` with probability at least `c`, then the contraction of
`RandomEdge/Hit.lean` holds for this average, and absorption is monotone in the number of gates.
-/

open Finset

noncomputable section

namespace StrongDesign.Local

variable {n q : ℕ} {w : Edge n → ℝ}

/-! ## The Poisson series -/

/-- The mean of one voter gate on a random edge, as an operator on functions of the active set. -/
def stepOp (q : ℕ) (w : Edge n → ℝ) : Fn n →L[ℝ] Fn n :=
  LinearMap.toContinuousLinearMap (∑ e, w e • gateOp q e)

theorem stepOp_apply (f : Fn n) (V : Finset (Fin n)) : stepOp q w f V = ∑ D, annVoter q w V D * f D := by
  rw [annVoter_apply_sum]
  simp only [stepOp, LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  change coefP q * f (Coins.step V e true) + (1 - coefP q) * f (Coins.step V e false) = _
  unfold Coins.step
  simp only [↓reduceIte, Bool.false_eq_true]
  split_ifs <;> ring

theorem stepOp_pow_apply (k : ℕ) (f : Fn n) (V : Finset (Fin n)) :
    (stepOp q w ^ k) f V = ∑ D, (annVoter q w ^ k) V D * f D := by
  induction k generalizing f V with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [annVoter_pow_add_apply_sum q w k 1 V f, pow_succ]
    change (stepOp q w ^ k) (stepOp q w f) V = _
    rw [ih]
    refine Finset.sum_congr rfl fun D' _ => ?_
    rw [stepOp_apply, pow_one]

theorem gen_univ_eq (hw1 : ∑ e, w e = 1) : gen q w univ = stepOp q w - 1 := by
  refine ContinuousLinearMap.ext fun f => funext fun V => ?_
  rw [gen_apply]
  change _ = stepOp q w f V - f V
  have h : stepOp q w f V = ∑ e, w e * gateOp q e f V := by
    simp only [stepOp, LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, Finset.sum_apply,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : f V = ∑ e, w e * f V := by rw [← Finset.sum_mul, hw1, one_mul]
  rw [h]
  conv_rhs => arg 2; rw [h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [edgeGen, mem_univ, and_self, ↓reduceIte, LinearMap.sub_apply, Pi.sub_apply, LinearMap.id_apply]
  ring

/-- The probability that a Poisson variable with mean `Λ` equals `k`. -/
def pois (Λ : ℝ) (k : ℕ) : ℝ := Real.exp (-Λ) * Λ ^ k / k.factorial

theorem pois_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (k : ℕ) : 0 ≤ pois Λ k := by
  unfold pois
  positivity

theorem hasSum_pois (Λ : ℝ) : HasSum (pois Λ) 1 := by
  have h : HasSum (fun k : ℕ => Λ ^ k / k.factorial) (Real.exp Λ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp Λ
  have h2 := h.mul_left (Real.exp (-Λ))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have e : pois Λ = fun k : ℕ => Real.exp (-Λ) * (Λ ^ k / k.factorial) := by
    funext k
    unfold pois
    ring
  rw [e]
  exact h2

/-- The mean of a Poisson variable. -/
theorem hasSum_pois_mul (Λ : ℝ) : HasSum (fun k : ℕ => pois Λ k * k) Λ := by
  have h := (hasSum_pois Λ).mul_left Λ
  rw [mul_one] at h
  have e : (fun k : ℕ => pois Λ (k + 1) * ((k + 1 : ℕ) : ℝ)) = fun k => Λ * pois Λ k := by
    funext k
    have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    unfold pois
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  rw [← e] at h
  have h3 := (hasSum_nat_add_iff (f := fun k : ℕ => pois Λ k * k) 1).1 h
  simpa using h3

/-- Markov's inequality: at most `2Λ ≤ T` gates happen with probability at least `1/2`. -/
theorem half_le_sum_pois {Λ : ℝ} (hΛ : 0 ≤ Λ) {T : ℕ} (hT : 2 * Λ ≤ T) :
    1 / 2 ≤ ∑ k ∈ Finset.range (T + 1), pois Λ k := by
  have hT1 : (0 : ℝ) < T + 1 := by positivity
  have h1 := (hasSum_nat_add_iff' (f := pois Λ) (T + 1)).2 (hasSum_pois Λ)
  have h2 := (hasSum_nat_add_iff' (f := fun k : ℕ => pois Λ k * k) (T + 1)).2 (hasSum_pois_mul Λ)
  have h3 : ((T : ℝ) + 1) * (1 - ∑ k ∈ Finset.range (T + 1), pois Λ k) ≤
      Λ - ∑ k ∈ Finset.range (T + 1), pois Λ k * k := by
    refine hasSum_le (fun k => ?_) (h1.mul_left ((T : ℝ) + 1)) h2
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pois_nonneg hΛ _)
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h4 : 0 ≤ ∑ k ∈ Finset.range (T + 1), pois Λ k * k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (pois_nonneg hΛ _) (Nat.cast_nonneg _)
  by_contra hcon
  have h5 := mul_lt_mul_of_pos_left (show (1 : ℝ) / 2 < 1 - ∑ k ∈ Finset.range (T + 1), pois Λ k by
    linarith) hT1
  linarith

/-- The continuous-time chain is the Poisson mixture of the discrete one. -/
theorem hasSum_semi_univ (hw1 : ∑ e, w e = 1) (Λ : ℝ) (f : Fn n) (V : Finset (Fin n)) :
    HasSum (fun k : ℕ => Real.exp (-Λ) * Λ ^ k / k.factorial * ∑ D, (annVoter q w ^ k) V D * f D)
      (semi q w univ Λ f V) := by
  let : NormedAlgebra ℚ (Fn n →L[ℝ] Fn n) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hsemi : semi q w univ Λ = Real.exp (-Λ) • NormedSpace.exp (Λ • stepOp q w) := by
    have h1 : Λ • gen q w univ = algebraMap ℝ (Fn n →L[ℝ] Fn n) (-Λ) + Λ • stepOp q w := by
      rw [gen_univ_eq hw1, Algebra.algebraMap_eq_smul_one, smul_sub, neg_smul]
      abel
    rw [semi, h1, NormedSpace.exp_add_of_commute (Algebra.commutes _ _), ← NormedSpace.algebraMap_exp_comm,
      ← Real.exp_eq_exp_ℝ, ← Algebra.smul_def]
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Λ • stepOp q w)
  have h2 := (h.mapL (ContinuousLinearMap.apply ℝ (Fn n) f)).mapL
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) V)
  have h3 := h2.mul_left (Real.exp (-Λ))
  rw [hsemi]
  refine (h3.congr_fun fun k => ?_)
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply, smul_pow,
    _root_.smul_apply, Pi.smul_apply, smul_eq_mul, stepOp_pow_apply]
  ring

theorem hasSum_semi_pois (hw1 : ∑ e, w e = 1) (Λ : ℝ) (f : Fn n) (V : Finset (Fin n)) :
    HasSum (fun k : ℕ => pois Λ k * ∑ D, (annVoter q w ^ k) V D * f D) (semi q w univ Λ f V) :=
  hasSum_semi_univ hw1 Λ f V

/-! ## Contraction over one window -/

/-- Contraction of the expected number of inactive sites over a window with a Poisson number of gates. -/
theorem semi_inactive_le (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {c Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hhit : ∀ x y : Fin n, x ≠ y → c ≤ semi q w univ Λ (ind x) {y}) :
    semi q w univ Λ inactive ≤ (1 - c * ((2 * coefP q - 1) / coefP q)) • (inactive : Fn n) := by
  have hp0 : 0 < coefP q := by linarith [coefP_ge_half hq]
  have hp1 : 0 ≤ 2 * coefP q - 1 := by linarith [coefP_ge_half hq]
  intro V
  rw [Pi.smul_apply, smul_eq_mul]
  rcases Finset.eq_empty_or_nonempty V with rfl | ⟨y, hy⟩
  · have h0 : (inactive (∅ : Finset (Fin n))) = 0 := by simp [inactive]
    have h := hasSum_semi_pois (q := q) hw1 Λ (inactive : Fn n) ∅
    simp only [annVoter_pow_absorbed hw1 (Or.inl rfl : Absorbed (∅ : Finset (Fin n))), h0, mul_zero] at h
    rw [h.unique hasSum_zero, h0, mul_zero]
  have hV : V ≠ ∅ := Finset.ne_empty_of_mem hy
  have hin : inactive V = (n : ℝ) - V.card := by simp [inactive, hV]
  set cnt : Fn n := fun D => (D.card : ℝ) with hcnt
  set new : Fn n := fun D => ((D \ V).card : ℝ) with hnew
  have hhit' : c * ((n : ℝ) - V.card) ≤ semi q w univ Λ new V := by
    have h1 : ∑ _x ∈ Vᶜ, c ≤ ∑ x ∈ Vᶜ, semi q w univ Λ (ind x) V := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hxy : x ≠ y := fun h => Finset.mem_compl.1 hx (h ▸ hy)
      exact (hhit x y hxy).trans
        (semi_monotone hw hΛ (ind_monotone x) (Finset.singleton_subset_iff.2 hy))
    have h2 : ∑ _x ∈ Vᶜ, c = c * ((n : ℝ) - V.card) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin,
        Nat.cast_sub ((Finset.card_le_univ V).trans (by simp))]
      ring
    have h3 : ∑ x ∈ Vᶜ, ind x = new := by
      funext D
      rw [Finset.sum_apply]
      simp only [ind, hnew]
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext x
      simp [and_comm]
    rw [h2, ← Finset.sum_apply, ← map_sum, h3] at h1
    exact h1
  have hgrow : (2 * coefP q - 1) * semi q w univ Λ new V ≤
      coefP q * (semi q w univ Λ cnt V - V.card) := by
    have hl := (hasSum_semi_pois (q := q) hw1 Λ new V).mul_left (2 * coefP q - 1)
    have hr := ((hasSum_semi_pois (q := q) hw1 Λ cnt V).sub ((hasSum_pois Λ).mul_right (V.card : ℝ))).mul_left
      (coefP q)
    rw [one_mul] at hr
    refine hasSum_le (fun k => ?_) hl hr
    have h := mul_le_mul_of_nonneg_left (sum_card_sdiff_le (q := q) hw hw1 hq k V) (pois_nonneg hΛ k)
    simp only [hnew, hcnt]
    linarith only [h]
  have hle : semi q w univ Λ inactive V ≤ (n : ℝ) - semi q w univ Λ cnt V := by
    have h1 : (inactive : Fn n) ≤ (fun _ => (n : ℝ)) - cnt := fun D => inactive_le D
    have h2 := semi_le_semi (q := q) (A := univ) hw hΛ h1 V
    rwa [map_sub, semi_const, Pi.sub_apply] at h2
  have hkey : (2 * coefP q - 1) / coefP q * (c * ((n : ℝ) - V.card)) ≤ semi q w univ Λ cnt V - V.card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp0]
    have := mul_le_mul_of_nonneg_left hhit' hp1
    linarith only [this, hgrow]
  rw [hin]
  linarith only [hle, hkey]

/-- Iterated contraction. -/
theorem semi_inactive_iterate (hw : ∀ e, 0 ≤ w e) {Λ r : ℝ} (hΛ : 0 ≤ Λ) (hr : 0 ≤ r)
    (h : semi q w univ Λ inactive ≤ r • (inactive : Fn n)) (k : ℕ) :
    semi q w univ (k * Λ) inactive ≤ r ^ k • (inactive : Fn n) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, semi_zero, pow_zero, one_smul]
    exact le_of_eq rfl
  | succ k ih =>
    have e : ((k + 1 : ℕ) : ℝ) * Λ = k * Λ + Λ := by push_cast; ring
    rw [e, semi_add_apply]
    have h1 := semi_le_semi (q := q) (A := univ) hw (mul_nonneg (Nat.cast_nonneg k) hΛ) h
    rw [map_smul] at h1
    refine h1.trans ?_
    rw [pow_succ', mul_smul]
    exact smul_le_smul_of_nonneg_left ih hr

/-! ## Absorption and cuts -/

/-- Absorption after `T` gates, from the continuous-time count of inactive sites at a time `μ ≤ T/2`. -/
theorem abarFrom_le_two_mul_semi (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {μ : ℝ} (hμ : 0 ≤ μ) {T : ℕ}
    (hT : 2 * μ ≤ T) (V : Finset (Fin n)) : abarFrom q w T V ≤ 2 * semi q w univ μ inactive V := by
  have h0 : 0 ≤ abarFrom q w T V :=
    Finset.sum_nonneg fun D _ => annVoter_pow_nonneg hw T V D
  have h := hasSum_semi_pois (q := q) hw1 μ (inactive : Fn n) V
  have hnn : ∀ k, 0 ≤ pois μ k * ∑ D, (annVoter q w ^ k) V D * inactive D := fun k =>
    mul_nonneg (pois_nonneg hμ k)
      (Finset.sum_nonneg fun D _ => mul_nonneg (annVoter_pow_nonneg hw k V D) (inactive_nonneg D))
  have h1 : (∑ k ∈ Finset.range (T + 1), pois μ k) * abarFrom q w T V ≤ semi q w univ μ inactive V := by
    refine le_trans ?_ (sum_le_hasSum (Finset.range (T + 1)) (fun k _ => hnn k) h)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (pois_nonneg hμ k)
    have hk' : k ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk'
    refine (abarFrom_add_le hw hw1 _ _ _).trans ?_
    rw [abarFrom_eq_sum]
    exact Finset.sum_le_sum fun D _ =>
      mul_le_mul_of_nonneg_left (notAbs_le_inactive D) (annVoter_pow_nonneg hw _ _ D)
  have h2 := mul_le_mul_of_nonneg_right (half_le_sum_pois hμ hT) h0
  linarith only [h1, h2]

/-- Every cut has weight at least `c/Λ`. -/
theorem le_mul_cutW_of_poisson_hit (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {c Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hhit : ∀ x y : Fin n, x ≠ y → c ≤ semi q w univ Λ (ind x) {y}) {V : Finset (Fin n)} (hV : ¬ Absorbed V) :
    c ≤ Λ * cutW w V := by
  unfold Absorbed at hV
  push Not at hV
  obtain ⟨y, hy⟩ := hV.1
  obtain ⟨x, hx⟩ : ∃ x, x ∉ V := by
    by_contra hcon
    push Not at hcon
    exact hV.2 (Finset.eq_univ_iff_forall.2 hcon)
  have hxy : x ≠ y := fun h => hx (h ▸ hy)
  set out : Fn n := fun D => if D ⊆ V then 0 else 1 with hout
  have h1 : ind x ≤ out := by
    intro D
    simp only [ind, hout]
    by_cases hxD : x ∈ D
    · have : ¬ D ⊆ V := fun hs => hx (hs hxD)
      simp [hxD, this]
    · simp only [hxD, ↓reduceIte]
      split_ifs <;> norm_num
  have h2 : c ≤ semi q w univ Λ out V :=
    ((hhit x y hxy).trans (semi_monotone hw hΛ (ind_monotone x) (Finset.singleton_subset_iff.2 hy))).trans
      (semi_le_semi hw hΛ h1 V)
  refine h2.trans (hasSum_le (fun k => ?_) (hasSum_semi_pois (q := q) hw1 Λ out V)
    ((hasSum_pois_mul Λ).mul_right (cutW w V)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_not_subset_le (q := q) hw hw1 k (Finset.Subset.refl V))
    (pois_nonneg hΛ k)

/-- **Hitting implies filling**, in continuous time. -/
theorem abarFrom_le_of_poisson_hit (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {c Λ : ℝ}
    (hc1 : c ≤ 1) (hΛ : 0 ≤ Λ)
    (hhit : ∀ x y : Fin n, x ≠ y → c ≤ semi q w univ Λ (ind x) {y}) {k T : ℕ} (hk : 2 * (k * Λ) ≤ T)
    (y : Fin n) : abarFrom q w T {y} ≤ 2 * (n * Real.exp (-(c * (1 - 1 / (q : ℝ) ^ 2) * k))) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs1 : 1 - 1 / (q : ℝ) ^ 2 ≤ 1 := by
    have : 0 ≤ 1 / (q : ℝ) ^ 2 := by positivity
    linarith
  have hs0 : 0 ≤ 1 - 1 / (q : ℝ) ^ 2 := by
    have : 1 / (q : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have hr : 0 ≤ 1 - c * (1 - 1 / (q : ℝ) ^ 2) := by
    have := mul_le_mul hc1 hs1 hs0 zero_le_one
    linarith only [this]
  have h1 := semi_inactive_le hq hw hw1 hΛ hhit
  rw [coefP_ratio hq] at h1
  have h2 := semi_inactive_iterate hw hΛ hr h1 k {y}
  rw [Pi.smul_apply, smul_eq_mul] at h2
  have hin : inactive ({y} : Finset (Fin n)) ≤ n := by
    refine (inactive_le _).trans ?_
    simp
  refine (abarFrom_le_two_mul_semi hw hw1 (mul_nonneg (Nat.cast_nonneg k) hΛ) hk {y}).trans
    (mul_le_mul_of_nonneg_left (h2.trans ?_) zero_le_two)
  calc (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ k * inactive ({y} : Finset (Fin n))
      ≤ Real.exp (-(c * (1 - 1 / (q : ℝ) ^ 2))) ^ k * n := by
        refine mul_le_mul ?_ hin (inactive_nonneg _) (by positivity)
        exact pow_le_pow_left₀ hr (by linarith [Real.add_one_le_exp (-(c * (1 - 1 / (q : ℝ) ^ 2)))]) k
    _ = n * Real.exp (-(c * (1 - 1 / (q : ℝ) ^ 2) * k)) := by
        rw [← Real.exp_nat_mul, mul_comm]
        congr 2
        ring

/-! ## The strong 2-design -/

/-- The numerical step: `T ≥ 2 randSameTimeCut n q (c/Λ) ε` leaves enough windows of mean length `Λ`. -/
theorem poisson_windows (hq : 2 ≤ q) (hn : 2 ≤ n) {T : ℕ} {c ε Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 0 < Λ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hT : 2 * randSameTimeCut n q (c / Λ) ε ≤ T) :
    ∃ k : ℕ, 2 * (k * Λ) ≤ T ∧ 2 * Real.log n - Real.log ε + Real.log 2 ≤ c * (1 - 1 / (q : ℝ) ^ 2) * k ∧
      randSameTimeCut n q (c / Λ) ε ≤ T := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set s : ℝ := 1 - 1 / (q : ℝ) ^ 2 with hs
  set R : ℝ := (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 with hR
  set L : ℝ := Real.log (35 * n / ε) with hL
  have hs1 : s ≤ 1 := by
    have : 0 ≤ 1 / (q : ℝ) ^ 2 := by positivity
    linarith
  have hs0 : 0 < s := by
    have : 1 / (q : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith
  have hsR : 1 ≤ s * R := by
    have hqm : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hq0 : (0 : ℝ) < q := by linarith
    have e : s * R = ((q : ℝ) + 1) ^ 3 / ((q : ℝ) ^ 2 * ((q : ℝ) - 1)) := by
      rw [hs, hR]
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (q : ℝ)]
  have hLn : L = Real.log 35 + Real.log n - Real.log ε := by
    rw [hL, Real.log_div (by positivity) hε.ne', Real.log_mul (by norm_num) hn0.ne']
  have h35 : 1 ≤ Real.log 35 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  have hL0 : 0 ≤ L := by rw [hLn]; linarith
  have hcut : randSameTimeCut n q (c / Λ) ε = 2 * R * L * Λ / c := by
    unfold randSameTimeCut
    rw [← hR, ← hL]
    field_simp
  have hcut0 : 0 ≤ randSameTimeCut n q (c / Λ) ε := by
    have hR0 : 0 ≤ R := by positivity
    rw [hcut]
    positivity
  refine ⟨⌊(T : ℝ) / (2 * Λ)⌋₊, ?_, ?_, by linarith⟩
  · have h := Nat.floor_le (show 0 ≤ (T : ℝ) / (2 * Λ) by positivity)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  · set k := ⌊(T : ℝ) / (2 * Λ)⌋₊
    have hlt : (T : ℝ) / (2 * Λ) < k + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (by positivity)] at hlt
    rw [hcut, mul_div_assoc', div_le_iff₀ hc] at hT
    have h4 : 2 * R * L * Λ < c * (k + 1) * Λ := by
      have := mul_lt_mul_of_pos_left hlt hc
      nlinarith only [this, hT]
    have h3 : 2 * R * L < c * (k + 1) := lt_of_mul_lt_mul_right h4 hΛ.le
    have h5 : 2 * L ≤ s * (2 * R * L) := by nlinarith only [hsR, hL0]
    have h6 : s * (2 * R * L) ≤ s * (c * (k + 1)) := mul_le_mul_of_nonneg_left h3.le hs0.le
    have h7 : s * c ≤ 1 := by
      have := mul_le_mul hs1 hc1 hc.le zero_le_one
      linarith only [this]
    linarith only [h5, h6, h7, h35, h2, hLn, hlogn, hlogε]

/-- **Strong 2-design from a hitting time in continuous time** (`Λ` = mean number of gates). -/
theorem annAdvantage_le_of_poisson_hit [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (hw : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {c ε Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ)
    (hhit : ∀ x y : Fin n, x ≠ y → c ≤ semi q w univ Λ (ind x) {y}) (hε : 0 < ε) (hε1 : ε ≤ 1) {T : ℕ}
    (hT : 2 * randSameTimeCut n q (c / Λ) ε ≤ T) (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α]
    (x : Experiment n q α) : annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε := by
  have hq1 : 1 ≤ q := by omega
  have hc1 : c ≤ 1 := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have h1 : ind (⟨0, by omega⟩ : Fin n) ≤ fun _ => (1 : ℝ) := by
      intro D
      unfold ind
      split_ifs <;> norm_num
    have h2 := semi_le_semi (q := q) (A := univ) hw hΛ.le h1 {⟨1, by omega⟩}
    rw [semi_const] at h2
    exact (hhit _ _ h01).trans h2
  obtain ⟨k, hk, hwin, hTs⟩ := poisson_windows hq hn hc hc1 hΛ hε hε1 hT
  by_cases hQ : Q₁.forward = Q₂.forward
  · refine annAdvantage_le_of_cut hq hn hw hw1 (div_pos hc hΛ) (fun A hA => ?_) hε hε1 hTs hQ α x
    rw [div_le_iff₀ hΛ, mul_comm]
    exact le_mul_cutW_of_poisson_hit hw hw1 hΛ.le hhit hA
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    refine (annAdvantage_le_sum_abar hq hn w hw hw1 T Q₁ Q₂ hQ α x).trans ?_
    calc ∑ y, abarFrom q w T {y}
        ≤ ∑ _y : Fin n, 2 * ((n : ℝ) * Real.exp (-(c * (1 - 1 / (q : ℝ) ^ 2) * k))) :=
          Finset.sum_le_sum fun y _ => abarFrom_le_of_poisson_hit hq1 hw hw1 hc1 hΛ.le hhit hk y
      _ = (n : ℝ) * (2 * (n * Real.exp (-(c * (1 - 1 / (q : ℝ) ^ 2) * k)))) := by simp
      _ ≤ (n : ℝ) * (2 * (n * Real.exp (-(2 * Real.log n - Real.log ε + Real.log 2)))) := by
          gcongr
      _ = ε := by
          rw [show -(2 * Real.log n - Real.log ε + Real.log 2) =
              Real.log ε - Real.log n - Real.log n - Real.log 2 by ring, Real.exp_sub, Real.exp_sub, Real.exp_sub,
            Real.exp_log hε, Real.exp_log hn0, Real.exp_log two_pos]
          field_simp

end StrongDesign.Local

end

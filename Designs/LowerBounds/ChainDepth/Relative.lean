import Designs.LowerBounds.ChainDepth.DomainWall
import Designs.LowerBounds.RelativeMixed.Proof
import Designs.Operational.Relative
import Designs.Operational.Strong
import Results.LowerBounds.ChainDepth

/-!
# Strong relative designs on the open chain: depth at least `(1 - o(1)) 2 n log q / log ((q² + 1)/(2q))`

The statements are in `Results/LowerBounds/ChainDepth.lean`.

Apply `RelativeMixed.mean_avoid_le` (`Designs/LowerBounds/RelativeMixed/Proof.lean`) with both sets equal to the last
site. The hypothesis then bounds by `C (q² − 1)/(q^(2n) − 1)` the probability that the voter model started from all
sites except the last does not contain the last site at the end, that is, that the domain wall has not reached the end
of the chain. The weight `q^j sin (j π / N)` at distance `j ≤ N` from the end is multiplied by exactly
`2q/(q² + 1) cos (π/N)` when the wall moves, which bounds this probability from below (`le_ex_notLast`). For large `n` a
fixed `N` that depends on `q` and `δ` is enough.

## Main results

* **`chainRelLower : ChainRelLower`**, **`chainRelDepthLower : ChainRelDepthLower`**,
  **`brickworkRelDepthLower : BrickworkRelDepthLower`**.
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign

namespace ChainWall

variable {n q : ℕ}

/-! ## The last site -/

/-- The complement of the last site is the set of the first `n - 1` sites. -/
theorem compl_singleton_last {last : Fin n} (hlast : last.1 + 1 = n) :
    ({last} : Finset (Fin n))ᶜ = leftSites n (n - 1) := by
  ext x
  have hx : x.1 < n := x.2
  rw [Finset.mem_compl, Finset.mem_singleton, mem_leftSites, Fin.ext_iff]
  omega

theorem avoid_singleton (v : Fin n) :
    RelativeMixed.avoid ({v} : Finset (Fin n)) = fun D => if v ∈ D then (0 : ℝ) else 1 := by
  funext D
  unfold RelativeMixed.avoid
  by_cases h : v ∈ D
  · have h' : ¬ Disjoint ({v} : Finset (Fin n)) D := fun h' => Finset.disjoint_singleton_left.1 h' h
    rw [ite_eq_left h, ite_eq_right h']
  · rw [ite_eq_right h, ite_eq_left (Finset.disjoint_singleton_left.2 h)]

/-! ## The sine weight -/

/-- The weight `q^j sin (j π / N)` of the wall at distance `j ≤ N` from the end of the chain, and `0` for `j > N`. -/
def sineWeight (q N j : ℕ) : ℝ := if j ≤ N then (q : ℝ) ^ j * Real.sin ((j : ℝ) * (Real.pi / N)) else 0

/-- The factor of one layer for the sine weight. -/
def sineFactor (q N : ℕ) : ℝ := 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * Real.cos (Real.pi / N)

theorem sineWeight_of_le {N j : ℕ} (h : j ≤ N) :
    sineWeight q N j = (q : ℝ) ^ j * Real.sin ((j : ℝ) * (Real.pi / N)) := ite_eq_left h

theorem sineWeight_zero (q N : ℕ) : sineWeight q N 0 = 0 := by
  rw [sineWeight_of_le (Nat.zero_le N), Nat.cast_zero, zero_mul, Real.sin_zero, mul_zero]

theorem sineWeight_eq_zero {N j : ℕ} (hN : 1 ≤ N) (h : N ≤ j) : sineWeight q N j = 0 := by
  rcases Nat.eq_or_lt_of_le h with h1 | h1
  · rw [← h1]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : (N : ℝ) * (Real.pi / N) = Real.pi := mul_div_cancel₀ _ hN0
    rw [sineWeight_of_le le_rfl, h2, Real.sin_pi, mul_zero]
  · unfold sineWeight
    exact ite_eq_right (by omega)

theorem sineWeight_nonneg {N : ℕ} (hN : 1 ≤ N) (j : ℕ) : 0 ≤ sineWeight q N j := by
  by_cases h : j ≤ N
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hθ : 0 ≤ Real.pi / N := (div_pos Real.pi_pos hN0).le
    have h1 : (j : ℝ) * (Real.pi / N) ≤ Real.pi := by
      have h2 : (N : ℝ) * (Real.pi / N) = Real.pi := mul_div_cancel₀ _ hN0.ne'
      have h3 : (j : ℝ) ≤ N := by exact_mod_cast h
      have h4 := mul_le_mul_of_nonneg_right h3 hθ
      linarith only [h2, h4]
    rw [sineWeight_of_le h]
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg q) j)
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg j) hθ) h1)
  · exact (sineWeight_eq_zero hN (by omega)).ge

theorem sineWeight_le (hq : 1 ≤ q) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) : sineWeight q N j ≤ (q : ℝ) ^ (N - 1) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := by linarith only [hq']
  by_cases h : j < N
  · rw [sineWeight_of_le h.le]
    calc (q : ℝ) ^ j * Real.sin ((j : ℝ) * (Real.pi / N)) ≤ (q : ℝ) ^ j * 1 :=
          mul_le_mul_of_nonneg_left (Real.sin_le_one _) (pow_nonneg hq0 j)
      _ = (q : ℝ) ^ j := mul_one _
      _ ≤ (q : ℝ) ^ (N - 1) := pow_le_pow_right₀ hq' (by omega)
  · rw [sineWeight_eq_zero hN (by omega)]
    exact pow_nonneg hq0 _

/-- `2q ≤ q² + 1`. -/
theorem two_mul_div_le_one (q : ℕ) : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  nlinarith only [sq_nonneg ((q : ℝ) - 1)]

theorem cos_pi_div_nonneg {N : ℕ} (hN : 2 ≤ N) : 0 ≤ Real.cos (Real.pi / N) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith only [hN']
  have h1 : 0 < Real.pi / N := div_pos Real.pi_pos hN0
  have h2 : Real.pi / N ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hN0 two_pos]
    exact mul_le_mul_of_nonneg_left hN' Real.pi_pos.le
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [h1, Real.pi_pos]) h2

theorem sineFactor_nonneg (q : ℕ) {N : ℕ} (hN : 2 ≤ N) : 0 ≤ sineFactor q N :=
  mul_nonneg (by positivity) (cos_pi_div_nonneg hN)

theorem sineFactor_le_one (q : ℕ) (N : ℕ) : sineFactor q N ≤ 1 := by
  have h0 : 0 ≤ 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by positivity
  exact (mul_le_of_le_one_right h0 (Real.cos_le_one _)).trans (two_mul_div_le_one q)

/-- When the wall moves, the mean of the sine weight is at least `sineFactor q N` times the weight, with equality for
distances below `N`. -/
theorem sineWeight_step {N : ℕ} (hN : 2 ≤ N) (i : ℕ) :
    sineFactor q N * sineWeight q N (i + 1) ≤
      coefP q * sineWeight q N i + (1 - coefP q) * sineWeight q N (i + 2) := by
  by_cases h : i + 2 ≤ N
  · refine le_of_eq ?_
    rw [sineWeight_of_le (show i + 1 ≤ N by omega), sineWeight_of_le (show i ≤ N by omega), sineWeight_of_le h]
    unfold sineFactor
    generalize Real.pi / (N : ℝ) = θ
    have ha : ((i + 1 : ℕ) : ℝ) * θ = (i : ℝ) * θ + θ := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    have hb : ((i + 2 : ℕ) : ℝ) * θ = ((i : ℝ) * θ + θ) + θ := by
      rw [Nat.cast_add, Nat.cast_ofNat]
      ring
    have hc : (i : ℝ) * θ = ((i : ℝ) * θ + θ) - θ := by ring
    -- `sin (x - θ) + sin (x + θ) = 2 cos θ sin x`
    have hs : Real.sin ((i : ℝ) * θ) + Real.sin (((i : ℝ) * θ + θ) + θ) =
        2 * Real.cos θ * Real.sin ((i : ℝ) * θ + θ) := by
      have h1 : Real.sin ((i : ℝ) * θ) = Real.sin ((i : ℝ) * θ + θ) * Real.cos θ -
          Real.cos ((i : ℝ) * θ + θ) * Real.sin θ := (congrArg Real.sin hc).trans (Real.sin_sub _ _)
      rw [h1, Real.sin_add ((i : ℝ) * θ + θ) θ]
      ring
    rw [ha, hb]
    generalize Real.sin ((i : ℝ) * θ) = A at hs ⊢
    generalize Real.sin (((i : ℝ) * θ + θ) + θ) = B at hs ⊢
    generalize Real.sin ((i : ℝ) * θ + θ) = Y at hs ⊢
    have hD : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    have hp : coefP q * ((q : ℝ) ^ 2 + 1) = (q : ℝ) ^ 2 := by
      unfold coefP
      exact div_mul_cancel₀ _ hD
    have hr : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * ((q : ℝ) ^ 2 + 1) = 2 * (q : ℝ) := div_mul_cancel₀ _ hD
    generalize 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) = r at hr ⊢
    refine mul_right_cancel₀ hD ?_
    linear_combination (Real.cos θ * (q : ℝ) ^ (i + 1) * Y) * hr +
      ((q : ℝ) ^ (i + 2) * B - (q : ℝ) ^ i * A) * hp - (q : ℝ) ^ (i + 2) * hs
  · rw [sineWeight_eq_zero (by omega) (show N ≤ i + 1 by omega), mul_zero]
    exact add_nonneg (mul_nonneg (Coins.coefP_nonneg q) (sineWeight_nonneg (by omega) i))
      (mul_nonneg (Coins.one_sub_coefP_nonneg q) (sineWeight_nonneg (by omega) (i + 2)))

/-- **Survival of the wall.** The probability that the wall started at the last bond has not reached the end of the
chain after `T` layers, times `q^(N-1)`, is at least `sineFactor q N ^ T * (q sin (π/N))`. -/
theorem le_ex_notLast (hq : 1 ≤ q) {N : ℕ} (hN : 2 ≤ N) {S : List (Edge n)} {T : ℕ} (hS : IsLayered S.get T)
    (hch : OnChain S) {last : Fin n} (hlast : last.1 + 1 = n) :
    sineFactor q N ^ T * ((q : ℝ) * Real.sin (Real.pi / N)) ≤
      (q : ℝ) ^ (N - 1) * Coins.ex q S (leftSites n (n - 1)) fun D => if last ∈ D then (0 : ℝ) else 1 := by
  have hN1 : 1 ≤ N := by omega
  have h0 : ∀ m, m ≤ n → -sineWeight q N (n - m) ≤ sineFactor q N * -sineWeight q N (n - m) := by
    intro m _
    rw [mul_neg]
    exact neg_le_neg (mul_le_of_le_one_left (sineWeight_nonneg hN1 _) (sineFactor_le_one q N))
  have h1 : ∀ m, 1 ≤ m → m < n → coefP q * -sineWeight q N (n - (m + 1)) +
      (1 - coefP q) * -sineWeight q N (n - (m - 1)) ≤ sineFactor q N * -sineWeight q N (n - m) := by
    intro m hm1 hmn
    obtain ⟨i, hi⟩ : ∃ i, n - m = i + 1 := ⟨n - m - 1, by omega⟩
    have e1 : n - (m + 1) = i := by omega
    have e2 : n - (m - 1) = i + 2 := by omega
    have h := sineWeight_step (q := q) hN i
    rw [e1, e2, hi]
    linarith only [h]
  have hF : ∀ m, m ≤ n → -((q : ℝ) ^ (N - 1)) * (if last ∈ leftSites n m then (0 : ℝ) else 1) ≤
      -sineWeight q N (n - m) := by
    intro m hm
    by_cases h : last ∈ leftSites n m
    · rw [ite_eq_left h]
      rw [mem_leftSites] at h
      have e : n - m = 0 := by omega
      exact le_of_eq (by rw [e, sineWeight_zero, mul_zero, neg_zero])
    · rw [ite_eq_right h, mul_one]
      exact neg_le_neg (sineWeight_le hq hN1 _)
  have h2 : Coins.ex q S (leftSites n (n - 1))
      (fun D => -((q : ℝ) ^ (N - 1)) * (if last ∈ D then (0 : ℝ) else 1)) ≤
        sineFactor q N ^ T * -sineWeight q N (n - (n - 1)) :=
    ex_le_of_isLayered q (sineFactor_nonneg q hN) (φ := fun m => -sineWeight q N (n - m))
      (F := fun D => -((q : ℝ) ^ (N - 1)) * (if last ∈ D then (0 : ℝ) else 1)) h0 h1 hF hS hch (Nat.sub_le n 1)
  have h3 : Coins.ex q S (leftSites n (n - 1))
      (fun D => -((q : ℝ) ^ (N - 1)) * (if last ∈ D then (0 : ℝ) else 1)) =
        -((q : ℝ) ^ (N - 1)) * Coins.ex q S (leftSites n (n - 1)) (fun D => if last ∈ D then (0 : ℝ) else 1) :=
    Coins.ex_smul q S (leftSites n (n - 1)) (-((q : ℝ) ^ (N - 1))) fun D => if last ∈ D then (0 : ℝ) else 1
  have e : n - (n - 1) = 1 := by omega
  rw [h3, e, sineWeight_of_le hN1, Nat.cast_one, one_mul, pow_one, neg_mul, mul_neg, neg_le_neg_iff] at h2
  exact h2

/-! ## Arithmetic -/

/-- From the bounds on the survival probability `P` of the wall to the statement. -/
theorem finite_form_arith {x : ℝ} (hx : 1 < x) {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) {a P C : ℝ} (hC : 0 ≤ C)
    (h1 : a * x ≤ x ^ (N - 1) * P) (h2 : P ≤ C * ((x ^ 2 - 1) / ((x ^ 2) ^ n - 1))) :
    x ^ (2 * n) * a ≤ C * x ^ N := by
  have hx0 : 0 < x := by linarith only [hx]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel] at h1
  have hQ1 : 1 < x ^ 2 := one_lt_pow₀ hx two_ne_zero
  have hR1 : 1 < (x ^ 2) ^ n := one_lt_pow₀ hQ1 (by omega)
  have hQR : x ^ 2 ≤ (x ^ 2) ^ n := by
    have h := pow_le_pow_right₀ hQ1.le hn
    rwa [pow_one] at h
  have hR : x ^ (2 * n) = (x ^ 2) ^ n := pow_mul x 2 n
  have hxM : 0 ≤ x ^ M := (pow_pos hx0 M).le
  have hN' : x ^ (M + 1) = x ^ M * x := pow_succ x M
  rw [hR, hN']
  generalize (x ^ 2) ^ n = R at h2 hR1 hQR ⊢
  generalize x ^ M = y at h1 hxM ⊢
  have hR0 : 0 < R := by linarith only [hR1]
  -- `(Q - 1)/(R - 1) ≤ Q/R`
  have h3 : (x ^ 2 - 1) / (R - 1) * R ≤ x ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hR1])]
    linarith only [hQR]
  have h4 : P * R ≤ C * x ^ 2 := by
    calc P * R ≤ C * ((x ^ 2 - 1) / (R - 1)) * R := mul_le_mul_of_nonneg_right h2 hR0.le
      _ = C * ((x ^ 2 - 1) / (R - 1) * R) := mul_assoc _ _ _
      _ ≤ C * x ^ 2 := mul_le_mul_of_nonneg_left h3 hC
  have h5 : a * x * R ≤ y * (C * x ^ 2) := by
    calc a * x * R ≤ y * P * R := mul_le_mul_of_nonneg_right h1 hR0.le
      _ = y * (P * R) := mul_assoc _ _ _
      _ ≤ y * (C * x ^ 2) := mul_le_mul_of_nonneg_left h4 hxM
  refine le_of_mul_le_mul_right ?_ hx0
  calc R * a * x = a * x * R := by ring
    _ ≤ y * (C * x ^ 2) := h5
    _ = C * (y * x) * x := by ring

/-- For every `c > 0` some `N` has `cos (π/N) ≥ 1 - c`. -/
theorem exists_cos_ge {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, 2 ≤ N ∧ 0 < Real.sin (Real.pi / N) ∧ 1 - c ≤ Real.cos (Real.pi / N) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max (4 : ℝ) (4 / c))
  have hN4 : (4 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hNc : 4 / c ≤ (N : ℝ) := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by linarith only [hN4]
  have hpi : Real.pi ≤ 4 := by linarith only [Real.pi_lt_d2]
  have hx0 : 0 < Real.pi / N := div_pos Real.pi_pos hN0
  have hx1 : Real.pi / N ≤ 1 := by
    rw [div_le_one hN0]
    exact hpi.trans hN4
  have hxc : Real.pi / N ≤ c := by
    rw [div_le_iff₀ hc] at hNc
    rw [div_le_iff₀ hN0]
    linarith only [hNc, hpi]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.pi / N)
  have hsin : 0 < Real.sin (Real.pi / N) :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith only [hx1, Real.pi_gt_three])
  refine ⟨N, by exact_mod_cast (by linarith only [hN4] : (2 : ℝ) ≤ N), hsin, ?_⟩
  generalize Real.pi / (N : ℝ) = x at hx0 hx1 hxc hcos ⊢
  have hsq : x ^ 2 ≤ x := by
    have h := mul_le_mul_of_nonneg_left hx1 hx0.le
    rw [mul_one] at h
    rw [sq]
    exact h
  linarith only [hsq, hxc, hcos, hx0]

end ChainWall

open ChainWall

/-! ## The bounds -/

/-- **Relative error on the open chain, finite form** (`ChainRelLower`). -/
theorem chainRelLower : ChainRelLower := by
  intro n q T N X C hn hq hN hC hX hrel
  have : NeZero q := ⟨by omega⟩
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨last, hlast⟩ : ∃ x : Fin n, x.1 + 1 = n := ⟨⟨n - 1, by omega⟩, Nat.sub_add_cancel hn⟩
  -- the probability that the wall has not reached the end, from above and from below
  have hup : (X.mean fun S => Coins.ex q S (leftSites n (n - 1)) fun D => if last ∈ D then (0 : ℝ) else 1) ≤
      C * (((q : ℝ) ^ 2 - 1) / (((q : ℝ) ^ 2) ^ n - 1)) := by
    have h := RelativeMixed.mean_avoid_le hq hrel (Finset.singleton_nonempty last)
      (Finset.Subset.refl ({last} : Finset (Fin n)))
    rw [Finset.card_singleton, pow_one, compl_singleton_last hlast, avoid_singleton] at h
    exact h
  have hlow : sineFactor q N ^ T * ((q : ℝ) * Real.sin (Real.pi / N)) ≤
      (q : ℝ) ^ (N - 1) *
        X.mean fun S => Coins.ex q S (leftSites n (n - 1)) fun D => if last ∈ D then (0 : ℝ) else 1 := by
    rw [← X.mean_const_mul]
    exact ChainWall.le_mean_of_forall X
      (f := fun S => (q : ℝ) ^ (N - 1) *
        Coins.ex q S (leftSites n (n - 1)) fun D => if last ∈ D then (0 : ℝ) else 1)
      fun ω => le_ex_notLast (show 1 ≤ q by omega) hN (hX ω).1 (hX ω).2 hlast
  have hlow' : Real.sin (Real.pi / N) * sineFactor q N ^ T * (q : ℝ) ≤
      (q : ℝ) ^ (N - 1) *
        X.mean fun S => Coins.ex q S (leftSites n (n - 1)) fun D => if last ∈ D then (0 : ℝ) else 1 :=
    le_trans (le_of_eq (by ring)) hlow
  have h := finite_form_arith hq' hn (show 1 ≤ N by omega) hC hlow' hup
  rw [← mul_assoc] at h
  exact h

/-- **Relative error on the open chain, main term** (`ChainRelDepthLower`). -/
theorem chainRelDepthLower : ChainRelDepthLower := by
  intro q δ hq hδ
  obtain ⟨η, rfl⟩ : ∃ η : ℝ, δ = 2 * η := ⟨δ / 2, by ring⟩
  have hη : 0 < η := by linarith only [hδ]
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq']
  have hlq : 0 < Real.log q := Real.log_pos (by linarith only [hq'])
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    refine Real.log_pos ?_
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [hq']
  have hr : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) = Real.exp (-ℓ) := by
    rw [hℓ, ← Real.log_inv, inv_div, Real.exp_log (by positivity)]
  -- an angle whose cosine is at least `exp (-η ℓ)`
  have hc : 0 < 1 - Real.exp (-(η * ℓ)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hη hℓ0)))
  obtain ⟨N, hN, hsin, hcos⟩ := exists_cos_ge hc
  rw [sub_sub_cancel] at hcos
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge
    ((N * Real.log q + Real.log 2 - Real.log (Real.sin (Real.pi / N))) / (η * (2 * Real.log q)))
  refine ⟨n₁ + 1, fun n k T X ε hn hk hε0 hε1 hX hdes => ?_⟩
  rw [← hℓ]
  have hrel : SecRelUpper (randLaw q X) 1 1 (1 + ε) :=
    ((isStrongRelativeDesign_scheduleLaw_iff (by omega) X k ε).1 hdes 1 1 (by omega)).2
  have h := chainRelLower n q T N X (1 + ε) (by omega) hq hN (by linarith only [hε0]) hX hrel
  -- replace the factor of one layer by `exp (-(1 + η) ℓ)`
  have hfac : Real.exp (-((1 + η) * ℓ)) ≤ 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * Real.cos (Real.pi / N) := by
    have e1 : Real.exp (-((1 + η) * ℓ)) = Real.exp (-ℓ) * Real.exp (-(η * ℓ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hr, e1]
    exact mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
  have hpre : 0 < (q : ℝ) ^ (2 * n) * Real.sin (Real.pi / N) := mul_pos (pow_pos hq0 _) hsin
  have hqN : (0 : ℝ) < (q : ℝ) ^ N := pow_pos hq0 N
  have h' : (q : ℝ) ^ (2 * n) * Real.sin (Real.pi / N) * Real.exp (-((1 + η) * ℓ)) ^ T ≤ 2 * (q : ℝ) ^ N :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hfac T) hpre.le).trans
      (h.trans (mul_le_mul_of_nonneg_right (by linarith only [hε1]) hqN.le))
  -- take logarithms
  have hpT : 0 < Real.exp (-((1 + η) * ℓ)) ^ T := pow_pos (Real.exp_pos _) T
  have hlog := Real.log_le_log (mul_pos hpre hpT) h'
  rw [Real.log_mul hpre.ne' hpT.ne', Real.log_mul (pow_pos hq0 _).ne' hsin.ne', Real.log_pow, Real.log_pow,
    Real.log_exp, Real.log_mul two_ne_zero hqN.ne', Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  -- the constant is at most `η` times the main term
  have hn' : (n₁ : ℝ) ≤ n := by exact_mod_cast (by omega : n₁ ≤ n)
  have hK : N * Real.log q + Real.log 2 - Real.log (Real.sin (Real.pi / N)) ≤ n * (η * (2 * Real.log q)) := by
    have h1 := hn₁.trans hn'
    rwa [div_le_iff₀ (mul_pos hη (mul_pos two_pos hlq))] at h1
  have hM : 0 ≤ 2 * (n : ℝ) * Real.log q := mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg n)) hlq.le
  have h1 : (1 - η) * (2 * (n : ℝ) * Real.log q) ≤ T * ℓ * (1 + η) := by linarith only [hlog, hK]
  generalize 2 * (n : ℝ) * Real.log q = M at hM h1 ⊢
  have h2 : 0 ≤ η ^ 2 * M := mul_nonneg (sq_nonneg η) hM
  rw [← mul_div_assoc, div_le_iff₀ hℓ0]
  refine le_of_mul_le_mul_right ?_ (show 0 < 1 + η by linarith only [hη])
  refine le_trans ?_ h1
  linarith only [h2]

/-- **Relative error, one-dimensional brickwork** (`BrickworkRelDepthLower`). -/
theorem brickworkRelDepthLower : BrickworkRelDepthLower := by
  intro q δ hq hδ
  obtain ⟨n₀, h⟩ := chainRelDepthLower q δ hq hδ
  refine ⟨n₀, fun n k s T ε hn hk hε0 hε1 hdes => ?_⟩
  have hlaw : ApproxDesign.IsStrongRelativeDesign
      (ApproxDesign.scheduleLaw q (RandomSchedule.fixed (chainBrickwork n s T))) k ε := by
    rw [ApproxDesign.scheduleLaw_fixed_list]
    exact hdes
  exact h n k T (RandomSchedule.fixed (chainBrickwork n s T)) ε hn hk hε0 hε1
    (fun _ => ⟨isLayered_chainBrickwork n s T, onChain_chainBrickwork n s T⟩) hlaw

end StrongKDesign

end

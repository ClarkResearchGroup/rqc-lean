import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.ProductStep
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.SiteFamily
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.WeightDefs
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Constants

/-!
# The weights of the Bell defects, with explicit constants

For numerical data `Y : DecayData d G` on a connected graph with minimum cut at least `c` this file
produces the site weights, the coefficients and the waiting time that the one-gate inequality and
the change of scale use. The rates `β` and `b₁` are given (`Room d β b₁`), and the constants are
those of `Constants.lean`.

## Main results

* `invF_ratio_le`: the ratio of the lower to the upper weight is at most `1/(1 + x)`, where
  `x = (β - b₁)/(β + 1/β)`.
* `exists_weightHyp_explicit`: `WeightHyp` holds after a wait of at most
  `burnC d β (X + (E / c) (1 + log K))` gates, where `X` bounds `(E / κ) log |classes G κ|` for all
  `c ≤ κ ≤ E`.

## Outline

The weights of scale `j` are `upW β (u j)` and `loW β b₁ (u j)`, where `u j` is the minimal function
`scaleU` at slope `c₁ c / K`. Both satisfy the edge inequality `bd_weight_ge`, so `profile_le`
bounds the Bell weights by a combination of products of `loW` with coefficients
`(1 - g 2 ^ j c / E) ^ t`. `invF_ratio_le` replaces `loW` by `upW` and absorbs the factor `|A| + 1`.
After the wait the coefficient of scale `j` times the volume of scale `j + 1` is at most
`c / 2 ^ j`: for `j + 1 < J` by the bound `X` on the number of classes, and for `j + 1 = J` because
`2 ^ J ≥ K` and `K` is a large multiple of `1 + log n`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

/-! ### The ratio of the two weights -/

/-- A lower bound on `Fb t - Fb s` gives a lower bound on the ratio `t / s`. -/
private theorem ratio_of_Fb_sub {s t y z : ℝ} (hs : 0 < s) (ht : 1 ≤ t) (hy : 0 < y) (hz : 0 < z)
    (h1 : t + 1 / t ≤ z) (h2 : y ≤ Fb t - Fb s) : (1 + y / z) * s ≤ t := by
  have ht0 : 0 < t := one_pos.trans_le ht
  have hst : s < t := by
    by_contra h
    have h3 := Fb_strictMonoOn.monotoneOn (Set.mem_Ioi.2 ht0) (Set.mem_Ioi.2 hs) (not_lt.1 h)
    linarith
  have hs' : s * (1 / s) = 1 := mul_one_div_cancel hs.ne'
  have ht' : t * (1 / t) = 1 := mul_one_div_cancel ht0.ne'
  have e : s * (Fb t - Fb s) = (t - s) * (s + 1 / t) := by
    simp only [Fb]
    linear_combination hs' - ht'
  have h4 : s * y ≤ (t - s) * z :=
    calc s * y ≤ s * (Fb t - Fb s) := mul_le_mul_of_nonneg_left h2 hs.le
      _ = (t - s) * (s + 1 / t) := e
      _ ≤ (t - s) * z := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : s * y / z ≤ t - s := (div_le_iff₀ hz).2 h4
  have h6 : (1 + y / z) * s = s + s * y / z := by ring
  rw [h6]
  linarith

/-- The ratio of the two weights, with an explicit bound. -/
theorem invF_ratio_le {β b₁ : ℝ} (hb₁ : 1 < b₁) (hβ : b₁ < β) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + (β - b₁) / (β + 1 / β)) * invF (Fb (1 / β) + (Fb b₁ - Fb (1 / β)) * u) ≤
      invF (Fb β * u) := by
  have h1β : 1 < β := hb₁.trans hβ
  have hb0 : 0 < b₁ := one_pos.trans hb₁
  have hβ0 : 0 < β := one_pos.trans h1β
  have ht : 1 ≤ invF (Fb β * u) ∧ invF (Fb β * u) ≤ β :=
    upW_mem (u := u) h1β.le ⟨hu0, hu1⟩
  have h1 : 1 / β ≤ invF (Fb β * u) := ((div_le_one hβ0).2 h1β.le).trans ht.1
  have h2 : Fb b₁ * u ≤ Fb b₁ := mul_le_of_le_one_right (Fb_nonneg hb₁.le) hu1
  have h3 : β - b₁ ≤ Fb β - Fb b₁ := by
    have h4 := one_div_le_one_div_of_le hb0 hβ.le
    simp only [Fb]
    linarith
  have h5 : Fb β * u - (Fb (1 / β) + (Fb b₁ - Fb (1 / β)) * u) = Fb β - Fb b₁ * u := by
    rw [Fb_one_div]
    ring
  refine ratio_of_Fb_sub (invF_pos _) ht.1 (sub_pos.2 hβ) (by positivity)
    (add_inv_le hβ0 h1 ht.2) ?_
  rw [Fb_invF, Fb_invF, h5]
  linarith

/-- The geometric sum with ratio `1 / (1 + y / z)`. -/
private theorem inv_one_sub_inv {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    (1 - (1 + y / z)⁻¹)⁻¹ = 1 + z / y := by
  have h1 : 1 + y / z = (z + y) / z := by rw [add_div, div_self hz.ne']
  have h2 : 1 + z / y = (z + y) / y := by rw [add_div, div_self hy.ne', add_comm]
  have h0 : z + y ≠ 0 := (add_pos hz hy).ne'
  have h3 : 1 - z / (z + y) = y / (z + y) := by
    rw [one_sub_div h0, add_sub_cancel_left]
  rw [h1, h2, inv_div, h3, inv_div]

/-! ### Real-number lemmas -/

/-- `(m + 1) r ^ m` is bounded. -/
private theorem succ_mul_pow_le {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (m : ℕ) :
    ((m : ℝ) + 1) * r ^ m ≤ (1 - r)⁻¹ := by
  have h2 : ((m : ℝ) + 1) * r ^ m ≤ ∑ i ∈ range (m + 1), r ^ i := by
    have : ((m : ℝ) + 1) * r ^ m = ∑ _i ∈ range (m + 1), r ^ m := by simp
    rw [this]
    exact sum_le_sum fun i hi => pow_le_pow_of_le_one h0.le h1.le
      (Nat.lt_succ_iff.1 (mem_range.1 hi))
  refine h2.trans ?_
  rw [← tsum_geometric_of_lt_one h0.le h1]
  exact (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _ fun i _ => pow_nonneg h0.le i

/-- A power with exponent of order `log n` beats `n ^ 2`. -/
private theorem sq_mul_pow_le {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {n K : ℕ} (hn : 1 ≤ n)
    (hK : 2 / Real.log (1 / r) * (1 + Real.log n) ≤ K) : (n : ℝ) ^ 2 * r ^ K ≤ 1 := by
  have hl : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div h0).2 h1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : 2 * (1 + Real.log n) ≤ K * Real.log (1 / r) := by
    have := mul_le_mul_of_nonneg_right hK hl.le
    rwa [mul_right_comm, div_mul_cancel₀ _ hl.ne'] at this
  rw [one_div, Real.log_inv] at h2
  rw [← Real.log_nonpos_iff (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  push_cast
  linarith

/-- The decay during the wait. -/
private theorem max_pow_le_exp (x : ℝ) (T : ℕ) : (max 0 (1 - x)) ^ T ≤ Real.exp (-(x * T)) := by
  have h : max 0 (1 - x) ≤ Real.exp (-x) :=
    max_le (Real.exp_pos _).le (by linarith [Real.add_one_le_exp (-x)])
  refine (pow_le_pow_left₀ (le_max_left _ _) h T).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- The exponent of scale `j` after the wait. -/
private theorem wait_exponent_ge {g E c X L A T : ℝ} (hg : 0 < g) (hE : 0 < E) (hc : 0 < c)
    (hT : A / g * (X + E / c * (1 + L)) ≤ T) (j : ℕ) :
    A * (2 ^ j * c / E * X) + A * (2 ^ j * (1 + L)) ≤ g * (2 ^ j * c) / E * T := by
  have h := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ g * (2 ^ j * c) / E)
  refine le_trans (le_of_eq ?_) h
  field_simp

/-- Scales below the last one: the decay beats the volume. -/
private theorem mid_scale_le {D K r E c X x : ℝ} (hD : 1 ≤ D) (hK : 1 ≤ K) (hr : 1 ≤ r) (hE : 0 < E)
    (hc : 0 < c) (j : ℕ) (hX : E / (2 ^ (j + 1) * c) * Real.log r ≤ X)
    (hx : (8 + Real.log D) * (2 ^ j * c / E * X) + (8 + Real.log D) * (2 ^ j * (1 + Real.log K)) ≤
      x) :
    Real.exp (-x) * (D * (K * r * 2 ^ (j + 1)) ^ 2) ≤ (1 / 2) ^ j := by
  have hd := Real.log_nonneg hD
  have hk := Real.log_nonneg hK
  have hl := Real.log_nonneg hr
  have h1 : Real.log r / 2 ≤ 2 ^ j * c / E * X := by
    have := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 2 ^ j * c / E)
    refine le_trans (le_of_eq ?_) this
    rw [pow_succ]
    field_simp
  have h2 : (j : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h3 : (j : ℝ) + 1 + Real.log K ≤ 2 ^ j * (1 + Real.log K) := by
    have := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 1 + Real.log K)
    nlinarith only [this, mul_nonneg hj hk]
  have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 8 + Real.log D)
  have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 8 + Real.log D)
  have h6 : 4 * Real.log r + (Real.log D + 8 * (j + 1 + Real.log K)) ≤ x := by
    nlinarith only [h4, h5, hx, mul_nonneg hd hl, mul_nonneg hd hj, mul_nonneg hd hk]
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hD0 : 0 < D := by linarith
  have hK0 : 0 < K := by linarith
  have hr0 : 0 < r := by linarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp, Real.log_mul hD0.ne' (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul hK0.ne' hr0.ne', Real.log_pow, Real.log_pow, one_div, Real.log_inv]
  push_cast
  nlinarith only [h6, hl2, hl0, hk, hl, hj, mul_le_mul_of_nonneg_left hl2 hj]

/-- The last scale: the decay beats `n ^ 2`. -/
private theorem last_scale_le {c E X x : ℝ} {D : ℝ} {n K j : ℕ} (hn : 3 ≤ n) (hD : 1 ≤ D)
    (hK : 1 + Real.log n ≤ K) (hKn : K ≤ n) (hj : 2 ^ j < K) (hKj : K ≤ 2 * 2 ^ j)
    (hX : 0 ≤ 2 ^ j * c / E * X)
    (hx : (8 + Real.log D) * (2 ^ j * c / E * X) + (8 + Real.log D) * (2 ^ j * (1 + Real.log K)) ≤
      x) :
    Real.exp (-x) * (n : ℝ) ^ 2 ≤ (1 / 2) ^ j := by
  have hd := Real.log_nonneg hD
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (Nat.one_le_two_pow (n := j)).trans hj.le
  have hk := Real.log_nonneg hK1
  have h1 : (K : ℝ) ≤ 2 * 2 ^ j := by exact_mod_cast hKj
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have h3 : 8 * (2 : ℝ) ^ j ≤ x := by
    nlinarith only [hx, mul_nonneg hd hX, hX, mul_nonneg h2.le hk, mul_nonneg hd h2.le,
      mul_nonneg hd (mul_nonneg h2.le hk)]
  have h4 : 3 * Real.log n ≤ x := by
    linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)]
  have h5 : (2 : ℝ) ^ j ≤ n := by exact_mod_cast hj.le.trans hKn
  have h6 := Real.log_le_log h2 h5
  rw [Real.log_pow] at h6
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp, Real.log_pow, Real.log_pow, one_div, Real.log_inv]
  push_cast
  linarith

private theorem sum_half_pow_le (J : ℕ) : ∑ j ∈ range J, ((1 : ℝ) / 2) ^ j ≤ 2 := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).sum_le_tsum
    (range J) fun i _ => by positivity
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  linarith

/-! ### The Bell weights after a wait -/

section Graph

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Edge inequality for site weights with values in `[1 / β, β]`. -/
private theorem edge_weight_ge {β g₁ : ℝ} {c K : ℕ} (hd : d.Valid) (hβ : 1 < β)
    (hg₁ : g₁ = 1 - d.lam / 2 * (β + 1 / β)) (hg₁0 : 0 < g₁) (hK : 1 ≤ K) (hKn : K < n)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) {b : Fin n → ℝ}
    (hb : ∀ x, 1 / β ≤ b x ∧ b x ≤ β)
    (hlap : ∀ x, lap G (fun z => Fb (b z)) x ≤ 2 * Fb β * (g₁ / (d.lam * Fb β) * c / K))
    {A : Finset (Fin n)} (hA : A.Nonempty) (hAK : A.card ≤ K) :
    g₁ / 2 * (bd G A).card ≤ ∑ p ∈ bd G A, (1 - d.lam / 2 * (b p.2 + 1 / b p.1)) := by
  have hF : 0 < Fb β := by
    rw [← Fb_one]
    exact Fb_strictMonoOn (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (by linarith)) hβ
  have hl := hd.lam_pos
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hne : A ≠ univ := fun h => by
    rw [h, card_univ, Fintype.card_fin] at hAK
    omega
  refine bd_weight_ge G hl.le (by positivity) hg₁0.le hb (fun s h1 h2 => ?_) hlap (le_of_eq ?_) hAK
    (by exact_mod_cast hcut A hA hne : (c : ℝ) ≤ _)
  · have := mul_le_mul_of_nonneg_left (add_inv_le (by linarith) h1 h2) (by linarith : 0 ≤ d.lam / 2)
    linarith
  · field_simp

/-- The initial geometric bound on the Bell weights holds at all times. -/
private theorem bell_geom (hd : d.Valid) (hE : (0 : ℝ) < G.edgeFinset.card) (Y : DecayData d G)
    (t : ℕ) (A : Finset (Fin n)) : Y.P t A ≤ d.C₀ * d.b₀ ^ A.card := by
  obtain ⟨β, hβ, hr⟩ := hd.room
  have hb := hd.b₀_ge
  have hC := hd.nonneg.2.2.2.2.2.2.2
  have hβ0 : 0 < β := by linarith
  have h1 : 1 / β ≤ d.b₀ := ((div_le_one hβ0).2 (by linarith)).trans hb
  have h2 := mul_le_mul_of_nonneg_left (add_inv_le hβ0 h1 hβ.le) hd.lam_pos.le
  exact geom_bound G hd.lam_pos.le hE (fun A => by exact_mod_cast card_bd_le G A) hb (by linarith)
    Y.P_zero (by linarith) (fun s => (Y.P_empty s).trans hC) Y.P_step t A

/-- Bound on the Bell defects from a bound on the Bell weights: the entropy term is at most `1`. -/
private theorem defect_le (hd : d.Valid) (Y : DecayData d G) (t : ℕ) {A : Finset (Fin n)}
    (hA : A.Nonempty) :
    Y.H t A ≤ d.cH * (((A.card : ℝ) + 1) * Y.P t A + 1) := by
  have hcH : 0 ≤ d.cH := hd.nonneg.2.2.2.1
  refine (Y.H_le t A hA).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hcH
  have h1 : d.qi ^ A.card ≤ (1 / 2) ^ A.card := pow_le_pow_left₀ hd.qi_pos.le hd.qi_le _
  have h2 : ((A.card : ℝ) + 1) ≤ 2 ^ A.card := by exact_mod_cast Nat.lt_two_pow_self (n := A.card)
  have h3 : ((A.card : ℝ) + 1) * d.qi ^ A.card ≤ 2 ^ A.card * (1 / 2) ^ A.card :=
    mul_le_mul h2 h1 (pow_nonneg hd.qi_pos.le _) (by positivity)
  rw [← mul_pow, mul_one_div_cancel two_ne_zero, one_pow] at h3
  linarith

/-- The profile bound for the Bell weights with the smaller site weights. -/
private theorem bell_profile {β b₁ g₁ : ℝ} {c K J : ℕ} (hd : d.Valid) (hb₁ : d.b₀ < b₁)
    (hβ : b₁ < β) (hg₁ : g₁ = 1 - d.lam / 2 * (β + 1 / β)) (hg₁0 : 0 < g₁) (hg₁1 : g₁ < 1)
    (hK : 1 ≤ K) (hKn : K < n)
    (hE : (0 : ℝ) < G.edgeFinset.card) (hJE : 2 ^ J * c ≤ G.edgeFinset.card)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) (Y : DecayData d G)
    {u : ℕ → Fin n → ℝ} (hu : u = scaleU G c K J (g₁ / (d.lam * Fb β) * c / K)) (s : ℕ)
    (A : Finset (Fin n)) :
    Y.P s A ≤ d.C₀ * (prodW (fun x => loW β b₁ (u 0 x)) A +
      ∑ j ∈ range J, (1 - g₁ / 2 * (2 ^ j * c) / G.edgeFinset.card) ^ s *
        (prodW (fun x => loW β b₁ (u (j + 1) x)) A - prodW (fun x => loW β b₁ (u j x)) A) +
      (d.b₀ / b₁) ^ K * prodW (fun x => loW β b₁ (u J x)) A) := by
  have hb0 := hd.b₀_ge
  have hC : 1 ≤ d.C₀ := hd.nonneg.2.2.2.2.2.2.2
  have h1 : 1 ≤ b₁ := by linarith
  have h1β : 1 ≤ β := by linarith
  have hη : 0 ≤ g₁ / (d.lam * Fb β) * c / K := by
    have := Fb_nonneg h1β
    have := hd.lam_pos
    positivity
  have hum : ∀ j x, 0 ≤ u j x ∧ u j x ≤ 1 := fun j x => hu ▸ scaleU_mem G hη c K J j x
  have hlo : ∀ j x, 1 / β ≤ loW β b₁ (u j x) ∧ loW β b₁ (u j x) ≤ b₁ := fun j x =>
      loW_mem h1β h1 (hum j x)
  have hpos : ∀ j x, 0 < loW β b₁ (u j x) := fun j x => invF_pos _
  have htop : ∀ A : Finset (Fin n), prodW (fun x => loW β b₁ (u J x)) A = b₁ ^ A.card := fun A =>
    prodW_eq_pow (fun x => by rw [hu, scaleU_top G hη, loW_one (by linarith)]) A
  have hr0 : 0 ≤ d.b₀ / b₁ := by positivity
  have hr1 : d.b₀ / b₁ ≤ 1 := (div_le_one (by linarith)).2 hb₁.le
  refine profile_le G (κ := fun j => 2 ^ j * c) (w := fun j => prodW fun x => loW β b₁ (u j x))
    (K := K) hd.lam_pos.le hE (fun A => by exact_mod_cast card_bd_le G A) (by linarith)
    (by linarith) (pow_nonneg hr0 K) (fun j => by positivity) (fun i j h => ?_) (fun j hj => ?_)
    (fun j A => (prodW_pos (hpos j) A).le)
    (fun j _ A => prodW_le_prodW (fun x => (hpos j x).le) (fun x => loW_mono h1β h1 ?_) A)
    (fun j _ A hA hAK => ?_) (fun j hj A _ hAK hne => ?_) (fun A => ?_) (fun s A hA => ?_)
    (fun s => ?_) Y.P_step s A
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (Nat.cast_nonneg _)
  · have h2 : (2 : ℝ) ^ j * c ≤ G.edgeFinset.card := by
      exact_mod_cast (Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by norm_num) hj.le)).trans hJE
    have h3 : (0 : ℝ) ≤ 2 ^ j * c := by positivity
    nlinarith only [h2, h3, hg₁1, hg₁0]
  · rw [hu]
    exact scaleU_mono G hη c K J (Nat.le_succ j) x
  · refine Qe_prodW_le G hE (hpos j) (edge_weight_ge hd (by linarith) hg₁ hg₁0 hK hKn hcut
      (fun x => ⟨(hlo j x).1, (hlo j x).2.trans hβ.le⟩) (fun x => ?_) hA hAK.le)
    exact lap_loW_le G h1 hβ.le hη (fun z => hu ▸ lap_scaleU_le G hη c K J j z) x
  · have : ∃ x ∈ A, u j x ≠ u (j + 1) x := by
      by_contra h
      push Not at h
      exact hne (prod_congr rfl fun x hx => congrArg (loW β b₁) (h x hx))
    obtain ⟨x, hx, hxne⟩ := this
    rw [hu] at hxne
    exact_mod_cast le_card_bd_of_scaleU_ne G hη hj hAK hx hxne
  · simp only [htop]
    exact (Y.P_zero A).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hb₁.le _) (by linarith))
  · simp only [htop]
    refine (bell_geom hd hE Y s A).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have h2 : d.b₀ ^ A.card = (d.b₀ / b₁) ^ A.card * b₁ ^ A.card := by
      rw [← mul_pow, div_mul_cancel₀ _ (by linarith)]
    rw [h2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1 hA) (by positivity)
  · simpa [prodW] using (Y.P_empty s).trans hC

/-- The Bell defects after the wait `TB`, with the larger site weights. -/
private theorem defect_le_Rw {β b₁ g₁ r : ℝ} {c K J TB : ℕ} (hd : d.Valid) (hb₁ : d.b₀ < b₁)
    (hβ : b₁ < β) (hg₁ : g₁ = 1 - d.lam / 2 * (β + 1 / β)) (hg₁0 : 0 < g₁) (hg₁1 : g₁ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hr : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → loW β b₁ u ≤ r * upW β u) (hK : 1 ≤ K) (hKn : K < n)
    (hJ : 0 < J) (hE : (0 : ℝ) < G.edgeFinset.card) (hJE : 2 ^ J * c ≤ G.edgeFinset.card)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) (Y : DecayData d G)
    {u : ℕ → Fin n → ℝ} (hu : u = scaleU G c K J (g₁ / (d.lam * Fb β) * c / K)) {t : ℕ}
    (ht : TB ≤ t) {A : Finset (Fin n)} (hA : A.Nonempty) :
    Y.H t A ≤ d.cH * (d.C₀ * (1 - r)⁻¹ + 1) *
      Rw J (fun j => (max 0 (1 - g₁ / 2 * (2 ^ j * c) / G.edgeFinset.card)) ^ TB) ((d.b₀ / b₁) ^ K)
        (fun j x => upW β (u j x)) A := by
  have hb0 := hd.b₀_ge
  have hC : 1 ≤ d.C₀ := hd.nonneg.2.2.2.2.2.2.2
  have hcH : 0 ≤ d.cH := hd.nonneg.2.2.2.1
  have h1 : 1 ≤ b₁ := by linarith
  have h1β : 1 ≤ β := by linarith
  have hη : 0 ≤ g₁ / (d.lam * Fb β) * c / K := by
    have := Fb_nonneg h1β
    have := hd.lam_pos
    positivity
  have hum : ∀ j x, 0 ≤ u j x ∧ u j x ≤ 1 := fun j x => hu ▸ scaleU_mem G hη c K J j x
  have hpos : ∀ j x, 0 < loW β b₁ (u j x) := fun j x => invF_pos _
  have hup : ∀ j x, 0 < upW β (u j x) := fun j x => invF_pos _
  have hq0 : 0 ≤ (d.b₀ / b₁) ^ K := pow_nonneg (by positivity) K
  set e : ℕ → ℝ := fun j => (max 0 (1 - g₁ / 2 * (2 ^ j * c) / G.edgeFinset.card)) ^ TB with he
  have he0 : ∀ j, 0 ≤ e j := fun j => pow_nonneg (le_max_left _ _) _
  have hlow : ∀ j, prodW (fun x => loW β b₁ (u j x)) A ≤
      r ^ A.card * prodW (fun x => upW β (u j x)) A := fun j =>
    prodW_le_pow_mul (fun x => (hpos j x).le) (fun x => hr _ (hum j x).1 (hum j x).2) A
  have hcard : A.card ≤ n := (card_le_univ A).trans_eq (Fintype.card_fin n)
  have hzero : prodW (fun x => upW β (u 0 x)) A = 1 := by
    rw [prodW_eq_pow (β := 1) (fun x => ?_) A, one_pow]
    rw [hu, scaleU_zero G hη hJ (by rwa [Fintype.card_fin]) hcut, upW_zero]
  set R := Rw J e ((d.b₀ / b₁) ^ K) (fun j x => upW β (u j x)) A with hR
  have hR1 : 1 ≤ R := by
    have h2 : 0 ≤ ∑ j ∈ range J, e j * prodW (fun x => upW β (u (j + 1) x)) A :=
      sum_nonneg fun j _ => mul_nonneg (he0 j) (prodW_pos (hup _) A).le
    have h3 := mul_nonneg hq0 (prodW_pos (hup J) A).le
    rw [hR, Rw]
    linarith
  have hP : Y.P t A ≤ d.C₀ * (r ^ A.card * R) := by
    refine (bell_profile hd hb₁ hβ hg₁ hg₁0 hg₁1 hK hKn hE hJE hcut Y hu t A).trans
      (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [hR, Rw, mul_add, mul_add, mul_sum]
    refine add_le_add (add_le_add ((hlow 0).trans_eq (by rw [hzero])) (sum_le_sum fun j hj => ?_))
        ?_
    · have hjJ := mem_range.1 hj
      have h2 : (2 : ℝ) ^ j * c ≤ G.edgeFinset.card := by
        exact_mod_cast (Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by norm_num) hjJ.le)).trans
            hJE
      have h3 : (0 : ℝ) ≤ 2 ^ j * c := by positivity
      have h4 : 0 ≤ 1 - g₁ / 2 * (2 ^ j * c) / G.edgeFinset.card :=
        sub_nonneg.2 ((div_le_one hE).2 (by nlinarith only [h2, h3, hg₁1, hg₁0]))
      have h5 : 1 - g₁ / 2 * (2 ^ j * c) / G.edgeFinset.card ≤ 1 := by
        have : 0 ≤ g₁ / 2 * (2 ^ j * c) / G.edgeFinset.card := by positivity
        linarith
      have h6 : (1 - g₁ / 2 * (2 ^ j * c) / G.edgeFinset.card) ^ t ≤ e j := by
        rw [he]
        simp only
        rw [max_eq_right h4]
        exact pow_le_pow_of_le_one h4 h5 ht
      have h7 := (prodW_pos (hpos (j + 1)) A).le
      have h8 := (prodW_pos (hpos j) A).le
      calc _ ≤ (1 - g₁ / 2 * (2 ^ j * c) / G.edgeFinset.card) ^ t *
              prodW (fun x => loW β b₁ (u (j + 1) x)) A :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg h4 t)
        _ ≤ e j * (r ^ A.card * prodW (fun x => upW β (u (j + 1) x)) A) :=
            mul_le_mul h6 (hlow (j + 1)) h7 (he0 j)
        _ = _ := by ring
    · exact (mul_le_mul_of_nonneg_left (hlow J) hq0).trans_eq (by ring)
  refine (defect_le hd Y t hA).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hcH
  have h2 := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ (A.card : ℝ) + 1)
  have h3 := mul_le_mul_of_nonneg_left (succ_mul_pow_le hr0 hr1 A.card)
    (by positivity : 0 ≤ d.C₀ * R)
  linarith

/-- Coefficient times volume, scale by scale, after the wait. -/
private theorem coeff_vol_le {β g₁ c₁ X : ℝ} {c K J TB : ℕ} (hβ : 1 < β) (hg₁0 : 0 < g₁)
    (hc₁ : 0 < c₁) (hn : 3 ≤ n) (hc : 1 ≤ c) (hE : (0 : ℝ) < G.edgeFinset.card)
    (hK : 1 + Real.log n ≤ K) (hKn : K ≤ n) (hKJ : K ≤ 2 ^ J) (hJK : 2 ^ J < 2 * K)
    (hJE : 2 ^ J * c ≤ G.edgeFinset.card) (hX0 : 0 ≤ X)
    (hX : ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
      (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X)
    (hTB : (8 + Real.log ((1 + 1 / c₁) ^ 2 + 2)) / (g₁ / 2) *
      (X + (G.edgeFinset.card : ℝ) / c * (1 + Real.log K)) ≤ TB) {j : ℕ} (hj : j < J) :
    (max 0 (1 - g₁ / 2 * (2 ^ j * c) / G.edgeFinset.card)) ^ TB ≤ (1 / 2) ^ j ∧
    (max 0 (1 - g₁ / 2 * (2 ^ j * c) / G.edgeFinset.card)) ^ TB *
      ∑ x, (deg G x : ℝ) * (upW β (scaleU G c K J (c₁ * c / K) (j + 1) x) - 1) ≤
          (1 / 2) ^ j * (Fb β * c) := by
  have hc0 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hK1' : 1 ≤ K := by exact_mod_cast hK1
  have hF := Fb_nonneg hβ.le
  have hη : 0 ≤ c₁ * c / K := by positivity
  have hD : (1 : ℝ) ≤ (1 + 1 / c₁) ^ 2 + 2 := by linarith [sq_nonneg (1 + 1 / c₁)]
  have hx := wait_exponent_ge (by linarith : 0 < g₁ / 2) hE (by linarith : (0 : ℝ) < c) hTB j
  have hexp := max_pow_le_exp (g₁ / 2 * (2 ^ j * c) / G.edgeFinset.card) TB
  set e := (max 0 (1 - g₁ / 2 * (2 ^ j * c) / G.edgeFinset.card)) ^ TB
  have he0 : 0 ≤ e := pow_nonneg (le_max_left _ _) _
  set x₀ := g₁ / 2 * (2 ^ j * c) / G.edgeFinset.card * TB
  set v := ∑ x, (deg G x : ℝ) * scaleU G c K J (c₁ * c / K) (j + 1) x with hv
  have hvol : ∑ x, (deg G x : ℝ) * (upW β (scaleU G c K J (c₁ * c / K) (j + 1) x) - 1) ≤
      Fb β * v := by
    rw [hv, mul_sum]
    refine sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_left (upW_sub_one_le hβ.le (scaleU_mem G hη c K J (j + 1) x))
      (Nat.cast_nonneg (α := ℝ) (deg G x))
    linarith
  -- one bound `V` on the volume that the decay beats
  obtain ⟨V, hV1, hvV, hVe⟩ : ∃ V : ℝ, 1 ≤ V ∧ v ≤ c * V ∧ Real.exp (-x₀) * V ≤ (1 / 2) ^ j := by
    rcases Nat.lt_or_ge (j + 1) J with hj1 | hj1
    · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      set ρ := (classes G (2 ^ (j + 1) * c)).card with hρ
      have hr : (1 : ℝ) ≤ ρ := by
        exact_mod_cast card_pos.2 ⟨_, cls_mem_classes (2 ^ (j + 1) * c)
            (Classical.arbitrary (Fin n))⟩
      have h2 : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
      refine ⟨((1 + 1 / c₁) ^ 2 + 2) * (K * ρ * 2 ^ (j + 1)) ^ 2, ?_, ?_, ?_⟩
      · exact one_le_mul_of_one_le_of_one_le hD
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK1 hr) h2))
      · have := vol_smallSites_le G hc hK1' hc₁ (j + 1)
        simpa only [hv, scaleU, smallUnion, ite_eq_left hj1] using this
      · refine mid_scale_le hD hK1 hr hE (by linarith) j ?_ hx
        have := hX (2 ^ (j + 1) * c) (Nat.le_mul_of_pos_left c (by positivity))
          ((Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by norm_num) hj1.le)).trans hJE)
        push_cast at this
        exact this
    · have hJ : J = j + 1 := by omega
      have h9 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith only [this]
      refine ⟨(n : ℝ) ^ 2, by linarith, ?_, ?_⟩
      · have h1 : v ≤ ∑ x, (deg G x : ℝ) := sum_le_sum fun x _ =>
          mul_le_of_le_one_right (Nat.cast_nonneg _) (scaleU_mem G hη c K J (j + 1) x).2
        have h2 : ∑ x, (deg G x : ℝ) ≤ (n : ℝ) ^ 2 := by
          have h3 : ∀ x ∈ (univ : Finset (Fin n)), (deg G x : ℝ) ≤ n := fun x _ => by
            exact_mod_cast (card_le_univ (nbr G x)).trans_eq (Fintype.card_fin n)
          refine (sum_le_sum h3).trans_eq ?_
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
        exact (h1.trans h2).trans (le_mul_of_one_le_left (by positivity) hc0)
      · rw [hJ, pow_succ] at hKJ hJK
        exact last_scale_le hn hD hK hKn (by omega) (by omega) (by positivity) hx
  have h1 : e * V ≤ (1 / 2) ^ j := (mul_le_mul_of_nonneg_right hexp (by linarith)).trans hVe
  refine ⟨(le_mul_of_one_le_right he0 hV1).trans h1, ?_⟩
  calc _ ≤ e * (Fb β * (c * V)) :=
        mul_le_mul_of_nonneg_left (hvol.trans (mul_le_mul_of_nonneg_left hvV hF)) he0
    _ = e * V * (Fb β * c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

end Graph

/-! ### The theorem -/

/-- The weights after a wait `TB` that is paid by `X`, for a given bound `r` on the ratio of the two
weights. -/
private theorem weightHyp_of_ratio {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {β b₁ g₁ r : ℝ} (hd : d.Valid) (hb₁ : d.b₀ < b₁) (hb₁β : b₁ < β)
    (hg₁ : g₁ = 1 - d.lam / 2 * (β + 1 / β)) (hg₁0 : 0 < g₁) (hr0 : 0 < r) (hr1 : r < 1)
    (hr : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → loW β b₁ u ≤ r * upW β u) (Y : DecayData d G)
    {c K J : ℕ} {X : ℝ} (hn : 3 ≤ n) (hconn : G.Connected) (hc : 1 ≤ c)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card)
    (hcn : c * n ≤ 2 * G.edgeFinset.card)
    (hK : (2 + 2 / Real.log (1 / (d.b₀ / b₁)) + 2 / Real.log (1 / (b₁ / β))) *
      (1 + Real.log n) ≤ K)
    (hKn : 4 * K ≤ n) (hKJ : K ≤ 2 ^ J) (hJK : 2 ^ J < 2 * K)
    (hX : ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
      (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X) :
    ∃ (TB : ℕ) (eps : ℕ → ℝ) (epsK : ℝ) (b : ℕ → Fin n → ℝ),
      (TB : ℝ) ≤ ((8 + Real.log ((1 + 1 / (g₁ / (d.lam * Fb β))) ^ 2 + 2)) / (g₁ / 2) + 1) *
        (X + (G.edgeFinset.card : ℝ) / c * (1 + Real.log K)) ∧
      (G.edgeFinset.card : ℝ) * (b₁ / β) ^ K ≤ 1 ∧
      WeightHyp Y c K J TB (g₁ / 2) β b₁ (d.cH * (d.C₀ * (1 - d.b₀ / b₁)⁻¹ + 1))
        (d.cH * (d.C₀ * (1 - r)⁻¹ + 1) + 2 * Fb β + β) eps epsK b := by
  have hb0 := hd.b₀_ge
  have hl := hd.lam_pos
  have hC : 1 ≤ d.C₀ := hd.nonneg.2.2.2.2.2.2.2
  have hcH : 0 ≤ d.cH := hd.nonneg.2.2.2.1
  have h1 : 1 < b₁ := by linarith
  have h1β : 1 < β := by linarith
  have hb₀0 : 0 < d.b₀ := by linarith
  have hb₁0 : 0 < b₁ := by linarith
  have hβ0 : 0 < β := by linarith
  have hF : 0 < Fb β := by
    rw [← Fb_one]
    exact Fb_strictMonoOn (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 hβ0) h1β
  have hg₁1 : g₁ < 1 := by
    have : 0 < d.lam / 2 * (β + 1 / β) := by positivity
    linarith
  have hc₁ : 0 < g₁ / (d.lam * Fb β) := by positivity
  set c₁ := g₁ / (d.lam * Fb β) with hc₁d
  set A₀ := (8 + Real.log ((1 + 1 / c₁) ^ 2 + 2)) / (g₁ / 2) with hA₀
  have hA₀0 : 0 < A₀ := by
    have : 0 ≤ Real.log ((1 + 1 / c₁) ^ 2 + 2) :=
      Real.log_nonneg (by linarith [sq_nonneg (1 + 1 / c₁)])
    positivity
  have hs0 : 0 < d.b₀ / b₁ := by positivity
  have hs1 : d.b₀ / b₁ < 1 := (div_lt_one hb₁0).2 hb₁
  have hs0' : 0 < b₁ / β := by positivity
  have hs1' : b₁ / β < 1 := (div_lt_one hβ0).2 hb₁β
  have hL := Real.log_pos ((one_lt_div hs0).2 hs1)
  have hL' := Real.log_pos ((one_lt_div hs0').2 hs1')
  set C₁ := d.cH * (d.C₀ * (1 - d.b₀ / b₁)⁻¹ + 1) with hC₁
  have hi : 0 < (1 - d.b₀ / b₁)⁻¹ := inv_pos.2 (by linarith)
  have hi' : 0 < (1 - r)⁻¹ := inv_pos.2 (by linarith)
  have hC₁0 : 0 ≤ C₁ := by positivity
  set C₂ := d.cH * (d.C₀ * (1 - r)⁻¹ + 1) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hq1 : 0 ≤ 2 / Real.log (1 / (d.b₀ / b₁)) * (1 + Real.log n) := by positivity
  have hq2 : 0 ≤ 2 / Real.log (1 / (b₁ / β)) * (1 + Real.log n) := by positivity
  rw [add_mul, add_mul] at hK
  have hK2 : (2 : ℝ) ≤ K := by linarith
  have hK2' : 2 ≤ K := by exact_mod_cast hK2
  have hJ : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h, pow_zero] at hKJ
      omega
    · exact h
  have hc0 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hJE : 2 ^ J * c ≤ G.edgeFinset.card := by
    have h2 : 2 ^ J * c ≤ 2 * K * c := Nat.mul_le_mul_right c hJK.le
    have h3 : c * (4 * K) ≤ c * n := Nat.mul_le_mul_left c hKn
    have h4 : c * (4 * K) = 2 * (2 * K * c) := by ring
    omega
  have hcE : c ≤ G.edgeFinset.card := (Nat.le_mul_of_pos_left c (by positivity)).trans hJE
  have hE : (0 : ℝ) < G.edgeFinset.card := by
    exact_mod_cast (by omega : 0 < G.edgeFinset.card)
  have hEc : 1 ≤ (G.edgeFinset.card : ℝ) / c :=
    (one_le_div (by linarith)).2 (by exact_mod_cast hcE)
  have hEn : 2 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h2 := G.card_edgeFinset_le_card_choose_two
    rw [Fintype.card_fin, Nat.choose_two_right] at h2
    have h3 : 2 * G.edgeFinset.card ≤ n * (n - 1) := by omega
    have h4 : n * (n - 1) ≤ n ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    exact_mod_cast h3.trans h4
  have hne : Nonempty (Fin n) := hconn.nonempty
  have hX0 : 0 ≤ X := by
    refine le_trans ?_ (hX c le_rfl hcE)
    exact mul_nonneg (by linarith) (Real.log_natCast_nonneg _)
  have hlK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  set S := X + (G.edgeFinset.card : ℝ) / c * (1 + Real.log K) with hS
  have hS1 : 1 ≤ S := by
    nlinarith only [hS, hX0, hEc, hlK,
      mul_nonneg (by linarith : 0 ≤ (G.edgeFinset.card : ℝ) / c) hlK]
  have hTB : A₀ * S ≤ (⌈A₀ * S⌉₊ : ℝ) := Nat.le_ceil _
  have hTB' := Nat.ceil_lt_add_one (by positivity : 0 ≤ A₀ * S)
  have hη : 0 ≤ c₁ * c / K := by positivity
  have hum := scaleU_mem G hη c K J
  have hcoeff := fun j (hj : j ∈ range J) => coeff_vol_le (G := G) h1β hg₁0 hc₁ hn hc hE
    (by linarith) (by omega) hKJ hJK hJE hX0 hX hTB (mem_range.1 hj)
  have hKq := sq_mul_pow_le hs0 hs1 (n := n) (K := K) (by omega) (by linarith)
  have hKq' := sq_mul_pow_le hs0' hs1' (n := n) (K := K) (by omega) (by linarith)
  have hq0 : 0 ≤ (d.b₀ / b₁) ^ K := by positivity
  have hq0' : 0 ≤ (b₁ / β) ^ K := by positivity
  have htop : ∀ x, upW β (scaleU G c K J (c₁ * c / K) J x) = β := fun x => by
    rw [scaleU_top G hη, upW_one hβ0]
  refine ⟨⌈A₀ * S⌉₊,
    fun j => (max 0 (1 - g₁ / 2 * (2 ^ j * c) / G.edgeFinset.card)) ^ ⌈A₀ * S⌉₊,
    (d.b₀ / b₁) ^ K, fun j x => upW β (scaleU G c K J (c₁ * c / K) j x), by linarith, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hq0') hKq'
    linarith
  refine
    { b_mem := fun j x => upW_mem h1β.le (hum j x)
      b_top := htop
      weight := fun j _ A hA hAK => ?_
      weight_const := fun A => ?_
      eps_nonneg := ⟨fun j => pow_nonneg (le_max_left _ _) _, hq0⟩
      eps_sum := ⟨(sum_le_sum fun j hj => (hcoeff j hj).1).trans (sum_half_pow_le J),
        pow_le_one₀ hs0.le hs1.le⟩
      vol_sum := ?_
      H_geom := fun t A => ?_
      H_le_R := fun t ht A hA _ => ?_ }
  · refine edge_weight_ge hd h1β hg₁ hg₁0 (by omega) (by omega) hcut (fun x => ?_)
      (fun x => lap_upW_le G h1β.le hη (lap_scaleU_le G hη c K J j) x) hA hAK
    exact ⟨((div_le_one hβ0).2 h1β.le).trans (upW_mem h1β.le (hum j x)).1,
      (upW_mem h1β.le (hum j x)).2⟩
  · rw [sum_const, nsmul_eq_mul, ← hg₁, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · have h2 : ∑ x, (deg G x : ℝ) * (upW β (scaleU G c K J (c₁ * c / K) J x) - 1) ≤
        (n : ℝ) ^ 2 * β := by
      have h3 : ∀ x ∈ (univ : Finset (Fin n)),
          (deg G x : ℝ) * (upW β (scaleU G c K J (c₁ * c / K) J x) - 1) ≤ n * β := fun x _ => by
        rw [htop x]
        exact mul_le_mul (by exact_mod_cast (card_le_univ (nbr G x)).trans_eq (Fintype.card_fin n))
          (by linarith) (by linarith) (Nat.cast_nonneg _)
      refine (sum_le_sum h3).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h4 := sum_le_sum fun j hj => (hcoeff j hj).2
    rw [← sum_mul] at h4
    have h5 := mul_le_mul_of_nonneg_right (sum_half_pow_le J) (by positivity : 0 ≤ Fb β * c)
    have h6 := mul_le_mul_of_nonneg_left h2 hq0
    have h7 := mul_le_mul_of_nonneg_right hKq hβ0.le
    have h8 : β ≤ β * c := le_mul_of_one_le_right hβ0.le hc0
    have h9 : 0 ≤ C₂ * c := by positivity
    linarith
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · rw [Y.H_empty]
      positivity
    refine (defect_le hd Y t hA).trans ?_
    rw [hC₁, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcH
    have h2 := mul_le_mul_of_nonneg_left (bell_geom hd hE Y t A)
      (by positivity : 0 ≤ (A.card : ℝ) + 1)
    have h3 : d.b₀ ^ A.card = (d.b₀ / b₁) ^ A.card * b₁ ^ A.card := by
      rw [← mul_pow, div_mul_cancel₀ _ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_left (succ_mul_pow_le hs0 hs1 A.card)
      (by positivity : 0 ≤ d.C₀ * b₁ ^ A.card)
    have h5 : 1 ≤ b₁ ^ A.card := one_le_pow₀ h1.le
    rw [h3] at h2
    linarith
  · refine (defect_le_Rw hd hb₁ hb₁β hg₁ hg₁0 hg₁1 hr0 hr1 hr (by omega) (by omega) hJ hE hJE hcut Y
      rfl ht hA).trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    refine add_nonneg (add_nonneg zero_le_one (sum_nonneg fun j _ => ?_)) ?_
    · exact mul_nonneg (pow_nonneg (le_max_left _ _) _) (prodW_pos (fun x => invF_pos _) A).le
    · exact mul_nonneg hq0 (prodW_pos (fun x => invF_pos _) A).le

/-- **The weights of the Bell defects.** After a waiting time of `burnC (X + (E/c)(1 + log K))`
gates the Bell defects obey the weights `Rw`. The waiting time and the size cut-off do not depend on
the initial prefactor `d.C₀`. -/
theorem exists_weightHyp_explicit {d : DC} (hd : d.Valid) {β b₁ : ℝ} (hr : Room d β b₁) {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (Y : DecayData d G) {c K J : ℕ} {X : ℝ}
    (hn : 3 ≤ n) (hconn : G.Connected) (hc : 1 ≤ c)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card)
    (hcn : c * n ≤ 2 * G.edgeFinset.card) (hK : cutC0 d β b₁ * (1 + Real.log n) ≤ K)
    (hKn : 4 * K ≤ n) (hJ1 : K ≤ 2 ^ J) (hJ2 : 2 ^ J < 2 * K)
    (hX : ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
      (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X) :
    ∃ (TB : ℕ) (eps : ℕ → ℝ) (epsK : ℝ) (b : ℕ → Fin n → ℝ),
      (TB : ℝ) ≤ burnC d β * (X + (G.edgeFinset.card : ℝ) / c * (1 + Real.log K)) ∧
      (G.edgeFinset.card : ℝ) * (b₁ / β) ^ K ≤ 1 ∧
      WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b := by
  have h1 : 1 < b₁ := hr.one_lt_b₁ hd
  have hβ0 : 0 < β := one_pos.trans (h1.trans hr.lt)
  have hy : 0 < β - b₁ := sub_pos.2 hr.lt
  have hz : 0 < β + 1 / β := by positivity
  have hx : 1 < 1 + (β - b₁) / (β + 1 / β) := by linarith [div_pos hy hz]
  have hx0 : 0 < 1 + (β - b₁) / (β + 1 / β) := one_pos.trans hx
  have hratio : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      loW β b₁ u ≤ (1 + (β - b₁) / (β + 1 / β))⁻¹ * upW β u := fun u hu0 hu1 => by
    rw [le_inv_mul_iff₀ hx0, loW, upW]
    exact invF_ratio_le h1 hr.lt hu0 hu1
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = 1 - d.lam / 2 * (β + 1 / β) := ⟨_, rfl⟩
  have hg₁0 : 0 < g₁ := by
    have h2 := hr.room
    rw [hg₁]
    linarith
  have e1 : gapG d β = g₁ / 2 := by rw [gapG, hg₁]
  have e2 : 2 * (g₁ / 2) = g₁ := by ring
  have e3 : burnC d β =
      (8 + Real.log ((1 + 1 / (g₁ / (d.lam * Fb β))) ^ 2 + 2)) / (g₁ / 2) + 1 := by
    rw [burnC, e1, e2]
  have e4 : cutC0 d β b₁ =
      2 + 2 / Real.log (1 / (d.b₀ / b₁)) + 2 / Real.log (1 / (b₁ / β)) := by
    rw [cutC0, one_div_div, one_div_div]
  have e5 : sizeC d β b₁ =
      d.cH * (d.C₀ * (1 - (1 + (β - b₁) / (β + 1 / β))⁻¹)⁻¹ + 1) + 2 * Fb β + β := by
    rw [sizeC, inv_one_sub_inv hy hz]
  rw [e4] at hK
  rw [e3, e1, e5, geomC]
  exact weightHyp_of_ratio hd hr.b₀_lt hr.lt hg₁ hg₁0 (inv_pos.2 hx0) (inv_lt_one_of_one_lt₀ hx)
    hratio Y hn hconn hc hcut hcn hK hKn hJ1 hJ2 hX

end StrongKDesign.ScaleChain

end

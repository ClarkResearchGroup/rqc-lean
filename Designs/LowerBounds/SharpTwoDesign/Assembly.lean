import Designs.LowerBounds.SharpTwoDesign.Chain
import Designs.LowerBounds.SharpTwoDesign.Experiment

/-!
# From the chain of set sizes to a lower bound on the number of steps

`depth_lower_of_chain`: suppose that the support chain of a random circuit makes one step of an averaging operator `K`
per layer, that the size of the support stays at `1` with probability at least `κ`, grows in the mean at most by `μ`,
and approaches `meanSize n q` in the mean at most by the factor `ρ`, with variance at most `(1 - ρ²) B n` per layer. If
`T` layers are a strong `k`-design with additive error `ε`, `k ≥ 2`, then

`T ≥ (log (1/ε) - log 8) / (-log κ) + (log n - log 6) / log μ + (log n / 2 - log log (2/ε) / 2 - C) / (-log ρ) - 3`,

where `C = log (6 √(8 + 4 B))`.
-/

open Finset

noncomputable section

namespace StrongDesign.SharpLower

variable {n q : ℕ}

/-- A number of steps below the sum of three bounds splits into three parts, one below each bound. -/
theorem exists_split {T : ℕ} {G S R : ℝ} (hG : 0 ≤ G) (hS : 0 ≤ S) (hR : 0 ≤ R) (h : (T : ℝ) < G + S + R - 3) :
    ∃ g s r : ℕ, g + s + r = T ∧ (g : ℝ) ≤ G ∧ (s : ℝ) ≤ S ∧ (r : ℝ) ≤ R := by
  have h1 : (T : ℝ) < ((⌊G⌋₊ + ⌊S⌋₊ + ⌊R⌋₊ : ℕ) : ℝ) := by
    push_cast
    linarith only [h, Nat.lt_floor_add_one G, Nat.lt_floor_add_one S, Nat.lt_floor_add_one R]
  have h2 : T < ⌊G⌋₊ + ⌊S⌋₊ + ⌊R⌋₊ := by exact_mod_cast h1
  obtain ⟨g, s, r, h3, hg, hs, hr⟩ : ∃ g s r : ℕ, g + s + r = T ∧ g ≤ ⌊G⌋₊ ∧ s ≤ ⌊S⌋₊ ∧ r ≤ ⌊R⌋₊ := by
    by_cases h4 : T ≤ ⌊G⌋₊
    · exact ⟨T, 0, 0, by omega, h4, by omega, by omega⟩
    · by_cases h5 : T ≤ ⌊G⌋₊ + ⌊S⌋₊
      · exact ⟨⌊G⌋₊, T - ⌊G⌋₊, 0, by omega, le_rfl, by omega, by omega⟩
      · exact ⟨⌊G⌋₊, ⌊S⌋₊, T - ⌊G⌋₊ - ⌊S⌋₊, by omega, le_rfl, le_rfl, by omega⟩
  exact ⟨g, s, r, h3, (Nat.cast_le.2 hg).trans (Nat.floor_le hG), (Nat.cast_le.2 hs).trans (Nat.floor_le hS),
    (Nat.cast_le.2 hr).trans (Nat.floor_le hR)⟩

theorem le_pow_of_le_div {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy : 0 < y) {g : ℕ}
    (h : (g : ℝ) ≤ -Real.log y / -Real.log x) : y ≤ x ^ g := by
  rw [← Real.log_le_log_iff hy (pow_pos hx0 g), Real.log_pow]
  have h1 := (le_div_iff₀ (neg_pos.2 (Real.log_neg hx0 hx1))).1 h
  linarith only [h1]

theorem pow_le_of_le_div {x y : ℝ} (hx : 1 < x) (hy : 0 < y) {g : ℕ} (h : (g : ℝ) ≤ Real.log y / Real.log x) :
    x ^ g ≤ y := by
  rw [← Real.log_le_log_iff (pow_pos (zero_lt_one.trans hx) g) hy, Real.log_pow]
  exact (le_div_iff₀ (Real.log_pos hx)).1 h

theorem meanSize_ge (hq : 2 ≤ q) (hn : 1 ≤ n) : 3 / 4 * (n : ℝ) ≤ meanSize n q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hq'])
  have h2 : 3 / 4 * ((n : ℝ) - 1) ≤ (1 - 1 / (q : ℝ) ^ 2) * ((n : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right (by linarith only [h1]) (by linarith only [hn'])
  rw [meanSize]
  linarith only [h2]

/-- The size of a nonempty set is `1` or at least `2`. -/
theorem card_eq_one_or (V : Finset (Fin n)) (hV : V.Nonempty) : (V.card : ℝ) = 1 ∨ 2 ≤ (V.card : ℝ) := by
  have h1 : 1 ≤ V.card := hV.card_pos
  rcases h1.eq_or_lt with h2 | h2
  · left
    rw [← h2, Nat.cast_one]
  · right
    exact_mod_cast h2

/-- **A lower bound on the number of steps from the parameters of the chain of set sizes.** -/
theorem depth_lower_of_chain [NeZero q] (hq : 2 ≤ q) {k T : ℕ} (hk : 2 ≤ k) (hn : 8 ≤ n) {ε κ μ ρ v B : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hκ : 0 < κ) (hκ1 : κ < 1) (hμ : 1 < μ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B)
    {K : (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ} (hK : IsMarkov Finset.Nonempty K)
    (hdrift : ∀ V : Finset (Fin n), V.Nonempty →
      ρ * (meanSize n q - V.card) ≤ meanSize n q - K (fun W => (W.card : ℝ)) V)
    (hvar : ∀ V : Finset (Fin n), V.Nonempty →
      K (fun W => ((W.card : ℝ) - K (fun W => (W.card : ℝ)) V) ^ 2) V ≤ v)
    (hgrow : ∀ V : Finset (Fin n), V.Nonempty → K (fun W => (W.card : ℝ)) V ≤ μ * V.card)
    (hstay : ∀ V : Finset (Fin n), V.Nonempty → (V.card : ℝ) = 1 → K (fun W => (W.card : ℝ)) V ≤ 2 - κ)
    (hv : v ≤ (1 - ρ ^ 2) * (B * n)) (X : RandomSchedule n) (u : Fin n)
    (hX : ∀ F : Finset (Fin n) → ℝ, X.mean (fun S => suppEx q S fun f => F (f {u})) = K^[T] F {u})
    (h : ApproxDesign.IsStrongDesign (ApproxDesign.scheduleLaw q X) k ε)
    (hlog : 36 * (8 + 4 * B) * Real.log (2 / ε) ≤ n) :
    (Real.log (1 / ε) - Real.log 8) / -Real.log κ + (Real.log n - Real.log 6) / Real.log μ +
      (Real.log n / 2 - Real.log (Real.log (2 / ε)) / 2 - Real.log (6 * √(8 + 4 * B))) / -Real.log ρ - 3 ≤ T := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn8]
  -- the three square roots
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (2 / ε) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (div_pos two_pos hε), le_div_iff₀ hε]
    have h1 := mul_le_mul_of_nonneg_left hε8 (Real.exp_pos 1).le
    linarith only [Real.exp_one_lt_d9, h1]
  have hL0 : 0 < L := by linarith only [hL1]
  obtain ⟨A, hA⟩ : ∃ A, A = √(8 + 4 * B) := ⟨_, rfl⟩
  have hB' : 0 ≤ 8 + 4 * B := by linarith only [hB]
  have hA2 : A ^ 2 = 8 + 4 * B := by rw [hA, Real.sq_sqrt hB']
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact Real.one_le_sqrt.2 (by linarith only [hB])
  have hA0 : 0 < A := by linarith only [hA1]
  obtain ⟨a, ha⟩ : ∃ a, a = √(n : ℝ) := ⟨_, rfl⟩
  have ha2 : a ^ 2 = n := by rw [ha, Real.sq_sqrt hn0.le]
  have ha1 : 1 ≤ a := by
    rw [ha]
    exact Real.one_le_sqrt.2 (by linarith only [hn8])
  have ha0 : 0 < a := by linarith only [ha1]
  obtain ⟨l, hl⟩ : ∃ l, l = √L := ⟨_, rfl⟩
  have hl2 : l ^ 2 = L := by rw [hl, Real.sq_sqrt hL0.le]
  have hl1 : 1 ≤ l := by
    rw [hl]
    exact Real.one_le_sqrt.2 hL1
  have hl0 : 0 < l := by linarith only [hl1]
  rw [← hL] at hlog ⊢
  rw [← hA]
  -- the three thresholds
  have hG : (Real.log (1 / ε) - Real.log 8) / -Real.log κ = -Real.log (8 * ε) / -Real.log κ := by
    rw [Real.log_div one_ne_zero hε.ne', Real.log_one, Real.log_mul (by norm_num) hε.ne']
    congr 1
    ring
  have hS : (Real.log n - Real.log 6) / Real.log μ = Real.log (n / 6) / Real.log μ := by
    rw [Real.log_div hn0.ne' (by norm_num)]
  have h6 : 0 < 6 * A := mul_pos (by norm_num) hA0
  have hy0 : 0 < 6 * A * l / a := div_pos (mul_pos h6 hl0) ha0
  have hR : (Real.log n / 2 - Real.log L / 2 - Real.log (6 * A)) / -Real.log ρ =
      -Real.log (6 * A * l / a) / -Real.log ρ := by
    have e1 : Real.log a = Real.log n / 2 := by rw [ha, Real.log_sqrt hn0.le]
    have e2 : Real.log l = Real.log L / 2 := by rw [hl, Real.log_sqrt hL0.le]
    rw [Real.log_div (mul_pos h6 hl0).ne' ha0.ne', Real.log_mul h6.ne' hl0.ne', e1, e2]
    congr 1
    ring
  have hG0 : 0 ≤ -Real.log (8 * ε) / -Real.log κ :=
    div_nonneg (neg_nonneg.2 (Real.log_nonpos (by linarith only [hε]) (by linarith only [hε8])))
      (neg_pos.2 (Real.log_neg hκ hκ1)).le
  have hS0 : 0 ≤ Real.log (n / 6) / Real.log μ :=
    div_nonneg (Real.log_nonneg (by linarith only [hn8])) (Real.log_pos hμ).le
  have hy1 : 6 * A * l / a ≤ 1 := by
    rw [div_le_one ha0, ha, Real.le_sqrt' (mul_pos h6 hl0)]
    have e : (6 * A * l) ^ 2 = 36 * A ^ 2 * l ^ 2 := by ring
    rw [e, hA2, hl2]
    exact hlog
  have hR0 : 0 ≤ -Real.log (6 * A * l / a) / -Real.log ρ :=
    div_nonneg (neg_nonneg.2 (Real.log_nonpos hy0.le hy1)) (neg_pos.2 (Real.log_neg hρ hρ1)).le
  rw [hG, hS, hR]
  by_contra hT
  obtain ⟨g, s, r, hgsr, hg, hs, hr⟩ := exists_split hG0 hS0 hR0 (not_le.1 hT)
  have hg' : 8 * ε ≤ κ ^ g := le_pow_of_le_div hκ hκ1 (by linarith only [hε]) hg
  have hs' : μ ^ s ≤ n / 6 := pow_le_of_le_div hμ (by linarith only [hn0]) hs
  have hr' : 6 * A * l / a ≤ ρ ^ r := le_pow_of_le_div hρ hρ1 hy0 hr
  -- the chain lemma
  have hws := meanSize_ge hq (by omega : 1 ≤ n)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = A * a * l := ⟨_, rfl⟩
  have hθ1 : 1 ≤ θ := by
    rw [hθ]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA1 ha1) hl1
  have hθ2 : θ ^ 2 = (8 + 4 * B) * n * L := by rw [hθ, mul_pow, mul_pow, hA2, ha2, hl2]
  have hBn : 0 ≤ B * n := mul_nonneg hB hn0.le
  have h8n : (8 + 4 * B) * n ≤ (8 + 4 * B) * n * L := le_mul_of_one_le_right (mul_nonneg hB' hn0.le) hL1
  have hVθ : 4 * (B * n) ≤ θ ^ 2 := by
    rw [hθ2]
    linarith only [h8n, hn0]
  have hrθ : 2 * θ ≤ ρ ^ r * (meanSize n q / 2) := by
    have h1 : 6 * A * l / a * (3 / 8 * a ^ 2) = 9 / 4 * θ := by
      rw [hθ, div_mul_eq_mul_div, div_eq_iff ha0.ne']
      ring
    have h2 : 6 * A * l / a * (3 / 8 * a ^ 2) ≤ ρ ^ r * (meanSize n q / 2) := by
      refine mul_le_mul hr' ?_ (mul_nonneg (by norm_num) (sq_nonneg a)) (pow_pos hρ r).le
      rw [ha2]
      linarith only [hws]
    linarith only [h1, h2, hθ1]
  have htail := chain_tail hK (w := fun W : Finset (Fin n) => (W.card : ℝ)) (ws := meanSize n q)
    (y0 := meanSize n q / 2) (θ := θ) (g := g) (s := s) (r := r) (x := ({u} : Finset (Fin n))) card_eq_one_or hρ.le
    (zero_lt_one.trans hμ).le hκ.le hBn (by linarith only [hθ1]) (by linarith only [hws, hn0]) hdrift hvar hgrow hstay
    hv hVθ (by linarith only [hs', hws, hn0]) hrθ (singleton_nonempty u)
    (by simp only [card_singleton, Nat.cast_one])
  have htail' : 3 / 8 * κ ^ g ≤
      X.mean fun S => suppEx q S fun f => if ((f {u}).card : ℝ) ≤ meanSize n q - θ then 1 else 0 :=
    htail.trans_eq (by
      rw [hgsr]
      exact (hX _).symm)
  -- the test
  have hhaar := card_small_supp_le (n := n) hq (by omega) hθ1
  have htest : (X.mean fun S => suppEx q S fun f => if ((f {u}).card : ℝ) ≤ meanSize n q - θ then 1 else 0) ≤
      ε + 2 * Real.exp (-(θ ^ 2 / (8 * n))) :=
    (mean_support_le hq hk X h u fun W => (W.card : ℝ) ≤ meanSize n q - θ).trans (add_le_add le_rfl hhaar)
  have hexp : Real.exp (-(θ ^ 2 / (8 * n))) ≤ ε / 2 := by
    have h1 : L ≤ θ ^ 2 / (8 * n) := by
      rw [hθ2, le_div_iff₀ (by linarith only [hn0])]
      have h2 := mul_nonneg hBn hL0.le
      linarith only [h2]
    refine (Real.exp_le_exp.2 (neg_le_neg h1)).trans_eq ?_
    rw [Real.exp_neg, hL, Real.exp_log (div_pos two_pos hε), inv_div]
  linarith only [htail', htest, hexp, hg', hε]

end StrongDesign.SharpLower

end

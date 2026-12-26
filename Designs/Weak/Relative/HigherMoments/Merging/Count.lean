import Designs.Weak.Relative.HigherMoments.Merging.InitialCost

/-!
# Relative-error `k`-designs: the constants of the iteration

The iteration (`Merging/Iterate.lean`) needs start bounds of the form `κ ^ (blocks − 1)` and `κ ^ (2 N₁)` and takes
about `(1 + log κ) (1 + log N₁) + log n` windows. This file chooses `κ` and `N₁` such that this number is at most
`173 log(q) k L log (1 + n / L)` with `L = log (2 k)`.

* `StartConst`: the conditions on `κ` and `N₁`; `StartConst.hsN_partCE_le` and `StartConst.hsN_partCE_le_total` are the
  start bounds that follow.
* `startConst_relKappa`: the choice `κ = relKappa q k`, `N₁ = n`.
* **`exists_startConst`**: the choice with the number of windows above.
* `one_add_log_le`: `1 + log n ≤ 3 L log (1 + n / L)`.

**Proof idea.** Two bounds on the squared norm are available, `relKappa q k ^ (blocks − 1)` and `q ^ (2 n k)`. Let
`n ≥ L`. Then `κ = exp (c k L − 1)`, where `c` depends on `q` only, and `N₁` is of the order `n / L`, because
`κ ^ (2 N₁) ≥ q ^ (2 n k)` is enough. For `n < L` the choice `κ = q ^ (2 n k)`, `N₁ = 1` suffices, and
`log κ` is of the order `n k`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The numbers `κ` and `N₁` are large enough for the start bounds `κ ^ (blocks − 1)` and `κ ^ (2 N₁)` of the iteration
on `n` sites. -/
structure StartConst (q k n : ℕ) (κ : ℝ) (N₁ : ℕ) : Prop where
  one_le : 1 ≤ κ
  step : relKappa q k ≤ κ ∨ (q : ℝ) ^ (2 * n * k) ≤ κ
  total : n ≤ 2 * N₁ ∨ (q : ℝ) ^ (2 * n * k) ≤ κ ^ (2 * N₁)

/-- The index `κ = relKappa q k` with `N₁ = n`. -/
theorem startConst_relKappa {q : ℕ} (hq : 1 ≤ q) (k n : ℕ) : StartConst q k n (relKappa q k) n where
  one_le := one_le_relKappa hq
  step := Or.inl le_rfl
  total := Or.inl (by omega)

section Bounds

variable {n q k t : ℕ} {κ : ℝ} {N₁ : ℕ} (α : Type*) [Fintype α] [DecidableEq α]

/-- The start bound `κ ^ (blocks − 1)`. -/
theorem StartConst.hsN_partCE_le (h : StartConst q k n κ N₁) (hq : 2 ≤ q) (ht : t ≤ k) {P : List (Finset (Fin n))}
    (hP : ValidP P) {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hZ : Z.PosSemidef) :
    hsN (partCE t α P Z) ≤ κ ^ (nBlocks P - 1) * hsN (haarCE t 0 α Z) := by
  have h0 := hsN_nonneg (haarCE t 0 α Z)
  have h1 := StrongKDesign.hsN_partCE_le α hq ht hP hZ
  rcases h.step with hκ | hκ
  · exact h1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans (one_le_relKappa (by omega))) hκ _) h0)
  · by_cases hb : nBlocks P - 1 = 0
    · rw [hb, pow_zero] at h1 ⊢
      exact h1
    · exact (hsN_partCE_le_pow α (by omega) ht hP hZ).trans
        (mul_le_mul_of_nonneg_right (hκ.trans (le_self_pow₀ h.one_le hb)) h0)

/-- The start bound `κ ^ (2 N₁)`. -/
theorem StartConst.hsN_partCE_le_total (h : StartConst q k n κ N₁) (hq : 2 ≤ q) (ht : t ≤ k)
    {P : List (Finset (Fin n))} (hP : ValidP P) {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hZ : Z.PosSemidef) : hsN (partCE t α P Z) ≤ κ ^ (2 * N₁) * hsN (haarCE t 0 α Z) := by
  have h0 := hsN_nonneg (haarCE t 0 α Z)
  rcases h.total with hn | hκ
  · refine (h.hsN_partCE_le α hq ht hP hZ).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le ?_) h0)
    have := hP.nBlocks_le
    omega
  · exact (hsN_partCE_le_pow α (by omega) ht hP hZ).trans (mul_le_mul_of_nonneg_right hκ h0)

end Bounds

/-! ## The number of windows -/

/-- For `k ≥ 1` the number `L = log (2 k)` is at least `log 2`. -/
theorem log_two_le_log_two_mul {k : ℕ} (hk : 1 ≤ k) : Real.log 2 ≤ Real.log (2 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.log_le_log two_pos (by linarith only [hk1])

/-- `n ≤ 2 L log (1 + n / L)` for `n ≤ L`. -/
theorem le_two_mul_log {L x : ℝ} (hL : 0 < L) (hx : 0 ≤ x) (hxL : x ≤ L) : x ≤ 2 * (L * Real.log (1 + x / L)) := by
  have h0 : 0 ≤ x / L := div_nonneg hx hL.le
  have h1 : x / L ≤ 1 := (div_le_one hL).2 hxL
  have h2 := Real.one_sub_inv_le_log_of_pos (by linarith only [h0] : 0 < 1 + x / L)
  have h3 : x / L / 2 ≤ 1 - (1 + x / L)⁻¹ := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ (by linarith only [h0])]
    nlinarith only [h0, h1, mul_nonneg h0 (sub_nonneg.2 h1)]
  have h4 := mul_le_mul_of_nonneg_left (h3.trans h2) hL.le
  have h5 : L * (x / L / 2) = x / 2 := by field_simp
  linarith only [h4, h5]

/-- `1 + log n ≤ 3 L log (1 + n / L)` for `n ≥ 1` and `L = log (2 k)`. -/
theorem one_add_log_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    1 + Real.log n ≤ 3 * (Real.log (2 * k) * Real.log (1 + n / Real.log (2 * k))) := by
  have hL2 := log_two_le_log_two_mul hk
  have hlog2 := Real.log_two_gt_d9
  generalize Real.log (2 * k) = L at *
  have hL : 0 < L := by linarith only [hL2, hlog2]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Real.log_le_sub_one_of_pos hn0
  rcases le_total (n : ℝ) L with h | h
  · have h2 := le_two_mul_log hL hn0.le h
    linarith only [h1, h2, hn0]
  · have h2 : 1 ≤ n / L := (one_le_div hL).2 h
    have h3 : Real.log 2 ≤ Real.log (1 + n / L) := Real.log_le_log two_pos (by linarith only [h2])
    have h4 : Real.log (n / L) ≤ Real.log (1 + n / L) :=
      Real.log_le_log (by linarith only [h2]) (by linarith only [])
    rw [Real.log_div hn0.ne' hL.ne'] at h4
    have h5 := Real.log_le_sub_one_of_pos hL
    generalize Real.log (1 + n / L) = M at *
    nlinarith only [h3, h4, h5, hL2, hlog2, mul_nonneg (sub_nonneg.2 hL2) (sub_nonneg.2 h3)]

/-- **The constants of the iteration.** For all `k ≥ 1` and `n ≥ 2` there are `κ` and `N₁` with the start bounds and
`(1 + log κ) (1 + log N₁) + log n ≤ 173 log(q) k L log (1 + n / L)`, where `L = log (2 k)`. -/
theorem exists_startConst {q k n : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    ∃ (κ : ℝ) (N₁ : ℕ), 1 ≤ N₁ ∧ StartConst q k n κ N₁ ∧ (1 + Real.log κ) * (1 + Real.log N₁) + Real.log n ≤
      173 * Real.log q * (k * Real.log (2 * k) * Real.log (1 + n / Real.log (2 * k))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  obtain ⟨c, hc⟩ : ∃ c, c = 34 + 4 * (Real.log q / Real.log 2) := ⟨_, rfl⟩
  have hcq : 4 * Real.log q ≤ c := by
    have h : Real.log q ≤ Real.log q / Real.log 2 := by
      rw [le_div_iff₀ (by linarith only [hlog2])]
      exact mul_le_of_le_one_right hlq.le (by linarith only [hlog2'])
    linarith only [hc, h]
  have hc34 : 34 ≤ c := by
    have : 0 ≤ Real.log q / Real.log 2 := div_nonneg hlq.le (by linarith only [hlog2])
    linarith only [hc, this]
  have hcD : 3 * c + 3 + 4 * Real.log q ≤ 173 * Real.log q := by
    have h1 : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast hq)
    have h2 : Real.log q / Real.log 2 ≤ 1.4427 * Real.log q := by
      rw [div_le_iff₀ (by linarith only [hlog2])]
      nlinarith only [hlq, hlog2]
    linarith only [hc, h1, h2, hlog2]
  have hL2 := log_two_le_log_two_mul hk
  have hκ := relKappa_log_le hq hk
  rw [← hc] at hκ
  have hκ1 : 1 ≤ relKappa q k := one_le_relKappa (by omega)
  have hlogn := one_add_log_le hk (by omega : 1 ≤ n)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  generalize Real.log (2 * k) = L at *
  have hL : 0 < L := by linarith only [hL2, hlog2]
  have hM : 0 < Real.log (1 + n / L) := Real.log_pos (by
    have : 0 < (n : ℝ) / L := by positivity
    linarith only [this])
  have hpow : (q : ℝ) ^ (2 * n * k) = Real.exp (2 * n * k * Real.log q) := by
    rw [← Real.exp_log (pow_pos hq0 _), Real.log_pow]
    push_cast
    rfl
  -- `log n` is small enough in both cases
  have hD : 0 ≤ (k - 1) * (L * Real.log (1 + n / L)) := by
    have : 0 ≤ (k : ℝ) - 1 := sub_nonneg.2 hk1
    positivity
  have hZ := mul_le_mul_of_nonneg_right hcD (by positivity : 0 ≤ k * L * Real.log (1 + n / L))
  rcases le_total L (n : ℝ) with h | h
  · -- `n ≥ L`
    obtain ⟨U, hU⟩ : ∃ U, U = c * (k * L) := ⟨_, rfl⟩
    rw [← hU] at hκ
    have hU2 : 2 ≤ U := by
      have h1 : 1 / 2 ≤ k * L := by nlinarith only [hk1, hL2, hlog2]
      nlinarith only [hU, h1, hc34]
    obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = ⌈2 * n * k * Real.log q / (2 * (U - 1))⌉₊ := ⟨_, rfl⟩
    have hU1 : 0 < 2 * (U - 1) := by linarith only [hU2]
    have hpos : 0 < 2 * n * k * Real.log q / (2 * (U - 1)) := by positivity
    have hN1 : 1 ≤ N₁ := by rw [hN₁]; exact Nat.ceil_pos.2 hpos
    have hNl : 2 * n * k * Real.log q ≤ N₁ * (2 * (U - 1)) := by
      rw [← div_le_iff₀ hU1, hN₁]
      exact Nat.le_ceil _
    have hNu : (N₁ : ℝ) ≤ 1 + n / L := by
      have h1 : (N₁ : ℝ) ≤ 2 * n * k * Real.log q / (2 * (U - 1)) + 1 := by
        rw [hN₁]; exact (Nat.ceil_lt_add_one hpos.le).le
      have h2 : 2 * n * k * Real.log q / (2 * (U - 1)) ≤ n / L := by
        rw [div_le_div_iff₀ hU1 hL]
        have h3 := mul_le_mul_of_nonneg_left hcq (by positivity : 0 ≤ (n : ℝ) * (k * L))
        have h4 := mul_le_mul_of_nonneg_left hU2 (by positivity : (0 : ℝ) ≤ n)
        rw [hU] at h4 ⊢
        linarith only [h3, h4]
      linarith only [h1, h2]
    refine ⟨Real.exp (U - 1), N₁, hN1, ⟨Real.one_le_exp (by linarith only [hU2]), Or.inl ?_, Or.inr ?_⟩, ?_⟩
    · rw [← Real.exp_log (one_pos.trans_le hκ1)]
      exact Real.exp_le_exp.2 (by linarith only [hκ])
    · rw [hpow, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 (hNl.trans_eq ?_)
      push_cast
      ring
    · rw [Real.log_exp, add_sub_cancel]
      have h1 : Real.log N₁ ≤ Real.log (1 + n / L) := Real.log_le_log (by exact_mod_cast hN1) hNu
      have h2 : Real.log 2 ≤ Real.log (1 + n / L) := by
        have : 1 ≤ n / L := (one_le_div hL).2 h
        exact Real.log_le_log two_pos (by linarith only [this])
      generalize Real.log (1 + n / L) = M at *
      have h3 : 1 + Real.log N₁ ≤ 3 * M := by linarith only [h1, h2, hlog2]
      have h4 := mul_le_mul_of_nonneg_left h3 (by linarith only [hU2] : 0 ≤ U)
      have h5 : U * (3 * M) = 3 * c * (k * L * M) := by rw [hU]; ring
      have h6 : 0 ≤ 4 * Real.log q * (k * L * M) := by positivity
      linarith only [h4, h5, h6, hlogn, hD, hZ]
  · -- `n < L`
    refine ⟨(q : ℝ) ^ (2 * n * k), 1, le_rfl, ⟨one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q)), Or.inr le_rfl,
      Or.inr (le_self_pow₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))) (by norm_num))⟩, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (le_two_mul_log hL (by linarith only [hn2]) h)
      (by positivity : 0 ≤ 2 * k * Real.log q)
    rw [hpow, Real.log_exp, Nat.cast_one, Real.log_one, add_zero, mul_one]
    generalize Real.log (1 + n / L) = M at *
    have h2 : 0 ≤ 3 * c * (k * L * M) := by positivity
    linarith only [h1, h2, hlogn, hD, hZ]

end StrongKDesign

end

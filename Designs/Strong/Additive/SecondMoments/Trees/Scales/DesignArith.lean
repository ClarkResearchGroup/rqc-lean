import Designs.Strong.Additive.SecondMoments.Trees.Scales.Big
import Designs.Strong.Additive.SecondMoments.Trees.Recursion.BudgetDefs

/-!
# Arithmetic for the tree design headline

Real-number lemmas used in `Designs/Strong/Additive/SecondMoments/Trees/Design.lean` to check the parameter conditions
of `IsDaryTree.fillChain_annVoter_two_fifths` and to bound the total number of steps by `treeTau`.

## Main results (namespace `StrongDesign`)

* `treeDesign_le_treeV`: `a D ≤ V_k` for `k ≥ 2` (from the recursion of `treeV`).
* `treeDesign_log_ge`: `13 ≤ log (100 n)` for `n ≥ 9001`.
* The clock and the unit: `treeDesign_one_le_clock`, `treeDesign_clock_le`, `treeDesign_one_le_clock_delta`
  (`1 ≤ (1 - 1/(100 H)) treeClock H`), `treeDesign_unit_nonneg`, `treeDesign_unit_le_unit`,
  `treeDesign_unit_le` (`treeUnit q d H H ≤ 51/50 V_H`), `treeDesign_le_unit` (`V_H ≤ treeUnit q d H H`).
* `treeDesign_seed_arith`: the budget conditions `ℓ ≤ M` and `ℓ ≤ (1 - δ) (E_c / E) M` from `ℓ ≤ u s + 1`.
* `treeDesign_M_le` (`M ≤ 53/25 V m`), `treeDesign_W_le`, `treeDesign_N_le`, `treeDesign_N_le_one`
  (`N (H + 1) ≤ 2 log(100 n) V`).
* `treeDesign_window_term`: `2 p L / (E 2^(k+1)) ≤ (L / E) / 2^k` for `p ≤ 1`.
* `treeDesign_sum_le`: the total step count is at most `100 n H log(100 n) V`.
-/

open Finset

noncomputable section

namespace StrongDesign

/-- `a D ≤ V_k` for `k ≥ 2`. -/
theorem treeDesign_le_treeV {D b a : ℝ} (hD : 1 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ} (hk : 2 ≤ k) :
    a * D ≤ treeV D b a k := by
  obtain ⟨m, hm1, -, he⟩ := treeV_eq_of_m D b a hk
  rw [he]
  have h1 := le_treeV (by linarith : 0 ≤ D) ha hb (k - 1)
  have h2 := le_treeV (by linarith : 0 ≤ D) ha hb (k - m)
  have h3 : D ≤ D ^ m := le_self_pow₀ hD (by omega)
  have h4 := mul_le_mul_of_nonneg_left h3 ha
  linarith

/-- `13 ≤ log (100 n)` for `n ≥ 9001`. -/
theorem treeDesign_log_ge {n : ℕ} (hn : 9001 ≤ n) : 13 ≤ Real.log (100 * n) := by
  have hn' : (9001 : ℝ) ≤ n := by exact_mod_cast hn
  have h := treeBig_le_log (x := 100 * (n : ℝ)) 0 13 (by norm_num; linarith)
  norm_num at h
  linarith

/-! ## The clock and the unit -/

theorem treeDesign_one_le_clock {H : ℕ} (hH : 1 ≤ H) : 1 ≤ treeClock H := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  unfold treeClock
  have : 0 ≤ 1 / (99 * (H : ℝ)) := by positivity
  linarith

theorem treeDesign_clock_le {H : ℕ} (hH : 1 ≤ H) : treeClock H ≤ 100 / 99 := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  unfold treeClock
  have : 1 / (99 * (H : ℝ)) ≤ 1 / 99 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

theorem treeDesign_one_le_clock_delta {H : ℕ} (hH : 1 ≤ H) : 1 ≤ (1 - 1 / (100 * (H : ℝ))) * treeClock H := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hδ : 1 / (100 * (H : ℝ)) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpos : 0 < 1 - 1 / (100 * (H : ℝ)) := by linarith
  have h := treeBig_clock_ge hH
  rw [div_le_iff₀ hpos] at h
  unfold treeClock
  linarith

variable {q d H : ℕ}

theorem treeDesign_V_nonneg (hS : TreeBigSize q d H) (k : ℕ) :
    10 * (d : ℝ) ≤ treeV (treeD q d) (10 * d) (106 * (H + 2)) k :=
  le_treeV (by linarith [hS.treeBig_two_le_treeD]) (by positivity) (by positivity) k

theorem treeDesign_unit_nonneg (hS : TreeBigSize q d H) (k : ℕ) : 0 ≤ treeUnit q d H k := by
  unfold treeUnit
  have h1 := treeDesign_one_le_clock hS.hH
  have h2 := treeDesign_V_nonneg hS k
  exact mul_nonneg (pow_nonneg (by linarith) k) (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])

theorem treeDesign_unit_le_unit (hS : TreeBigSize q d H) {k : ℕ} (hk : k ≤ H) :
    treeUnit q d H k ≤ treeUnit q d H H := by
  unfold treeUnit
  have h1 := treeDesign_one_le_clock hS.hH
  have h2 := treeDesign_V_nonneg hS k
  exact mul_le_mul (pow_le_pow_right₀ h1 hk) (hS.treeBig_V_mono hk)
    (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (pow_nonneg (by linarith) H)

theorem treeDesign_unit_le (hS : TreeBigSize q d H) :
    treeUnit q d H H ≤ 51 / 50 * treeV (treeD q d) (10 * d) (106 * (H + 2)) H := by
  unfold treeUnit treeClock
  have h2 := treeDesign_V_nonneg hS H
  exact mul_le_mul_of_nonneg_right (treeBig_clock_pow hS.hH le_rfl)
    (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])

theorem treeDesign_le_unit (hS : TreeBigSize q d H) :
    treeV (treeD q d) (10 * d) (106 * (H + 2)) H ≤ treeUnit q d H H := by
  unfold treeUnit
  have h1 := treeDesign_one_le_clock hS.hH
  have h2 := treeDesign_V_nonneg hS H
  exact le_mul_of_one_le_left (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (one_le_pow₀ h1)

/-! ## Abstract inequalities -/

/-- The budget conditions of a seed: from `ℓ ≤ u s + 1`, `s ≤ 2 n`, `s E ≤ E_c (2 n)` and
`c (u + 1) (2 n) ≤ M`, `(1 - δ) c ≥ 1`: `ℓ ≤ M` and `ℓ ≤ (1 - δ) (E_c / E) M`. -/
theorem treeDesign_seed_arith {ℓ u s Ec E n c δ M : ℝ} (hℓ : ℓ ≤ u * s + 1) (hu0 : 0 ≤ u) (hs1 : 1 ≤ s)
    (hsn : s ≤ 2 * n) (hsE : s * E ≤ Ec * (2 * n)) (hE : 0 < E) (hEc : 0 ≤ Ec) (hδ : 0 ≤ 1 - δ)
    (hδc : 1 ≤ (1 - δ) * c) (hc1 : 1 ≤ c) (hM : c * (u + 1) * (2 * n) ≤ M) :
    ℓ ≤ M ∧ ℓ ≤ (1 - δ) * (Ec / E) * M := by
  have hℓ' : ℓ ≤ (u + 1) * s := by nlinarith
  have hn0 : 0 ≤ 2 * n := by linarith
  have hu1 : 0 ≤ u + 1 := by linarith
  have hw0 : 0 ≤ (u + 1) * (2 * n) := mul_nonneg hu1 hn0
  constructor
  · calc ℓ ≤ (u + 1) * s := hℓ'
      _ ≤ (u + 1) * (2 * n) := mul_le_mul_of_nonneg_left hsn hu1
      _ ≤ c * ((u + 1) * (2 * n)) := le_mul_of_one_le_left hw0 hc1
      _ = c * (u + 1) * (2 * n) := by ring
      _ ≤ M := hM
  · have hsE' : s ≤ Ec * (2 * n) / E := by rw [le_div_iff₀ hE]; exact hsE
    have hr0 : 0 ≤ Ec / E := div_nonneg hEc hE.le
    calc ℓ ≤ (u + 1) * s := hℓ'
      _ ≤ (u + 1) * (Ec * (2 * n) / E) := mul_le_mul_of_nonneg_left hsE' hu1
      _ = Ec / E * (1 * ((u + 1) * (2 * n))) := by ring
      _ ≤ Ec / E * (((1 - δ) * c) * ((u + 1) * (2 * n))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδc hw0) hr0
      _ = (1 - δ) * (Ec / E) * (c * (u + 1) * (2 * n)) := by ring
      _ ≤ (1 - δ) * (Ec / E) * M := mul_le_mul_of_nonneg_left hM (mul_nonneg hδ hr0)

/-- `M ≤ 53/25 V m` for `M ≤ c (u + 1) (2 n) + 1`, `c ≤ 100/99`, `u ≤ 51/50 V`, `n ≤ m + 1`. -/
theorem treeDesign_M_le {c u V m n M : ℝ} (hc : c ≤ 100 / 99) (hu0 : 0 ≤ u)
    (hu : u ≤ 51 / 50 * V) (hV : 90000 ≤ V) (hm : 9000 ≤ m) (hn0 : 0 ≤ n) (hnm : n ≤ m + 1)
    (hM : M ≤ c * (u + 1) * (2 * n) + 1) : M ≤ 53 / 25 * V * m := by
  have h1 : c * (u + 1) ≤ 100 / 99 * (51 / 50 * V + 1) :=
    mul_le_mul hc (by linarith) (by linarith) (by norm_num)
  have h2 : c * (u + 1) * (2 * n) ≤ 100 / 99 * (51 / 50 * V + 1) * (2 * (m + 1)) :=
    mul_le_mul h1 (by linarith) (by linarith) (by linarith)
  have h3 : V * 9000 ≤ V * m := mul_le_mul_of_nonneg_left hm (by linarith)
  have h4 : 90000 * m ≤ V * m := mul_le_mul_of_nonneg_right hV (by linarith)
  linarith

/-- `(H + 2) (2 m) + M ≤ 213/100 V m` for `600 H ≤ V` and `M ≤ 53/25 V m`. -/
theorem treeDesign_W_le {H V m M : ℝ} (hH : 1 ≤ H) (hVH : 600 * H ≤ V) (hm0 : 0 ≤ m)
    (hM : M ≤ 53 / 25 * V * m) : (H + 2) * (2 * m) + M ≤ 213 / 100 * V * m := by
  have h1 : (H + 2) * 2 ≤ V / 100 := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hm0
  linarith

/-- `N (H + 1) ≤ 2 L V` for `H ≥ 1`, `N ≤ 12 D (9 + log H) + 1`, `106 (H + 2) D ≤ V`, `log H ≤ L`, `13 ≤ L`. -/
theorem treeDesign_N_le {D V Lg lH Hr N : ℝ} (hD1 : 1 ≤ D) (hH1 : 1 ≤ Hr) (hLg : 13 ≤ Lg)
    (hlH : lH ≤ Lg) (hN : N ≤ 12 * D * (9 + lH) + 1) (hV : 106 * (Hr + 2) * D ≤ V) :
    N * (Hr + 1) ≤ 2 * Lg * V := by
  have hV0 : 0 ≤ V := by nlinarith
  have h1 : N * (Hr + 1) ≤ (12 * D * (9 + lH) + 1) * (Hr + 1) := mul_le_mul_of_nonneg_right hN (by linarith)
  have hDl := mul_le_mul_of_nonneg_left hlH (by linarith : (0 : ℝ) ≤ D)
  have h2 : 12 * D * (9 + lH) + 1 ≤ D * (109 + 12 * Lg) := by linarith
  have h3 : (12 * D * (9 + lH) + 1) * (Hr + 1) ≤ D * (109 + 12 * Lg) * (Hr + 2) :=
    mul_le_mul h2 (by linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
  have h4 := mul_le_mul_of_nonneg_right hV (by linarith : (0 : ℝ) ≤ 109 + 12 * Lg)
  have h5 := mul_le_mul_of_nonneg_right (by linarith : (109 : ℝ) ≤ 200 * Lg) hV0
  linarith

/-- `N (1 + 1) ≤ 2 L V` for `H = 1`: `N ≤ 12 D (9 + 0) + 1`, `D ≤ d`, `10 d ≤ V`, `13 ≤ L`. -/
theorem treeDesign_N_le_one {D d V Lg N : ℝ} (hDd : D ≤ d) (hd : 1 ≤ d) (hLg : 13 ≤ Lg)
    (hN : N ≤ 12 * D * (9 + 0) + 1) (hV : 10 * d ≤ V) : N * (1 + 1) ≤ 2 * Lg * V := by
  have h := mul_le_mul_of_nonneg_right hLg (by linarith : (0 : ℝ) ≤ V)
  linarith

/-- The persistence term: `2 p L / (E 2^(k+1)) ≤ (L / E) / 2^k` for `p ≤ 1`. -/
theorem treeDesign_window_term {p Lr Er : ℝ} (k : ℕ) (hE : 0 < Er) (hp1 : p ≤ 1) (hL : 0 ≤ Lr) :
    2 * p * Lr / (Er * 2 ^ (k + 1)) ≤ Lr / Er / 2 ^ k := by
  have e : 2 * p * Lr / (Er * 2 ^ (k + 1)) = p * (Lr / Er / 2 ^ k) := by
    rw [pow_succ]; field_simp
  rw [e]
  exact mul_le_of_le_one_left (div_nonneg (div_nonneg hL hE.le) (by positivity)) hp1

/-- The total number of steps: with `m = n - 1`, `t ≤ 5 m`, `M ≤ 53/25 V m`, `N (H + 1) ≤ 2 L V`,
`R ≤ 201/10 L`, `W ≤ 213/100 V m`, `A ≤ 10/3 m L + 1`:
`t + M + H (N ((H + 1) (2 m)) + M) + H R W + A ≤ 100 n H L V`. -/
theorem treeDesign_sum_le {H Lg V m n t M N R W A : ℝ} (hH : 1 ≤ H) (hLg : 13 ≤ Lg) (hV : 90000 ≤ V)
    (hm : 9000 ≤ m) (hmn : m ≤ n) (ht : t ≤ 5 * m) (hM : M ≤ 53 / 25 * V * m)
    (hN : N * (H + 1) ≤ 2 * Lg * V) (hR : R ≤ 201 / 10 * Lg) (hW0 : 0 ≤ W)
    (hW : W ≤ 213 / 100 * V * m) (hA : A ≤ 10 / 3 * m * Lg + 1) :
    t + M + H * (N * ((H + 1) * (2 * m)) + M) + H * R * W + A ≤ 100 * n * H * Lg * V := by
  have hH0 : 0 ≤ H := by linarith
  have hV0 : 0 ≤ V := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hL0 : 0 ≤ Lg := by linarith
  have hRW : R * W ≤ 201 / 10 * Lg * (213 / 100 * V * m) := mul_le_mul hR hW hW0 (by linarith)
  have h1 : H * R * W ≤ H * (201 / 10 * Lg * (213 / 100 * V * m)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRW hH0
  have hNE : N * ((H + 1) * (2 * m)) ≤ 2 * Lg * V * (2 * m) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hN (by linarith)
  have h2 : H * (N * ((H + 1) * (2 * m)) + M) ≤ H * (2 * Lg * V * (2 * m) + 53 / 25 * V * m) :=
    mul_le_mul_of_nonneg_left (by linarith) hH0
  have hVm : 0 ≤ V * m := mul_nonneg hV0 hm0
  have hHL : 13 ≤ H * Lg := by nlinarith
  have hHV : 90000 ≤ H * V := by nlinarith
  have e1 : 13 * (V * m) ≤ H * Lg * (V * m) := mul_le_mul_of_nonneg_right hHL hVm
  have e2 : 13 * (H * (V * m)) ≤ Lg * (H * (V * m)) := mul_le_mul_of_nonneg_right hLg (mul_nonneg hH0 hVm)
  have e3 : 90000 * (m * Lg) ≤ H * V * (m * Lg) := mul_le_mul_of_nonneg_right hHV (mul_nonneg hm0 hL0)
  have e4 : 0 ≤ H * Lg * V * (n - m) :=
    mul_nonneg (mul_nonneg (mul_nonneg hH0 hL0) hV0) (by linarith)
  have e5 : 90000 * m ≤ V * m := mul_le_mul_of_nonneg_right hV hm0
  linarith

end StrongDesign

import Architectures.RandomEdges.TreeBudgetDefs
import Architectures.RandomEdges.TreeBig

/-!
# Arithmetic of the gate budgets of the tree fill-time bound

Inequalities between the budgets of `Architectures/RandomEdges/TreeBudgetDefs.lean`, used by the induction over
heights in `Architectures/RandomEdges/TreeBudget.lean`. Throughout `c = treeClock H`, `δ = 1/(100 H)`,
`U_j = treeUnit q d H j`, `B_j = treeBudget q d H j` and `E_j = budgetE d j = 2 (1 + d + ... + d^j)`.

## Main definitions (namespace `StrongDesign`)

* `budgetE d j = 2 ∑_{i ≤ j} d^i`, the number of own ordered edges of a site of height `j` other than the root.
* `budgetGrow H b E E' = ⌈b E' / ((1 - δ) E)⌉`: the window that a child budget `b` needs in the chain of the parent.
* `budgetDesc q d H j₀ i`: the descent budgets, `b_0 = B_{j₀}` and `b_{i+1} = E_{j₀+i+1} + budgetGrow H b_i E_{j₀+i}
  E_{j₀+i+1}`.

## Main results

* `budgetE_succ` (`E_{j+1} = d E_j + 2`), `IsDaryTree.budget_card_ownEdges_le` (`#(ownEdges z) ≤ E_{ht z}`),
  `IsDaryTree.budget_card_ownEdges_eq`, `IsDaryTree.budget_card_ownEdges_pos`.
* `budget_treeBudget_le`, `budget_le_treeBudget` (`U_j E_j ≤ B_j ≤ U_j E_j + 1`), `budget_treeBudget_ge`
  (`20 d (d + 1) ≤ B_j` for `j ≥ 1`).
* `budget_grow_le`, `budget_grow_ratio`, `budget_grow_sq`: the window `budgetGrow` is at most `c (b/E) E' + 1`, fits
  the hypothesis of the descent, and is at least `d² (d + 1)` when `b ≥ d (d + 1)`.
* `budget_desc_ge` (`20 d (d + 1) ≤ b_i`), `budget_desc_le` (`b_i ≤ c^i (U_{j₀} + 1 + 2 i) E_{j₀+i}`).
* `budget_fit`: the length `s₁ + N K + M` of one step of the recursion is at most `U_k E_k`.
* `TreeBigSize.budget_pow_le` (`U_k E_k ≤ d^(20 H)`), `TreeBigSize.budget_act_le` (`(H + 1) E_k ≤ d^(100 H)`).
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H q : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Edge counts -/

/-- `2 (1 + d + ... + d^j)`, the number of own ordered edges of a site of height `j` other than the root. -/
def budgetE (d j : ℕ) : ℕ := 2 * ∑ i ∈ range (j + 1), d ^ i

theorem budgetE_cast (d j : ℕ) : (budgetE d j : ℝ) = 2 * ∑ i ∈ range (j + 1), (d : ℝ) ^ i := by
  simp [budgetE]

theorem budgetE_pos (d j : ℕ) : 0 < budgetE d j := by
  unfold budgetE
  have := treeBig_one_le_sum d j
  omega

theorem budgetE_succ (d j : ℕ) : budgetE d (j + 1) = d * budgetE d j + 2 := by
  unfold budgetE
  rw [treeBig_sum_succ]
  ring

theorem budgetE_mul_le (d j : ℕ) : d * budgetE d j ≤ budgetE d (j + 1) := by
  rw [budgetE_succ]
  omega

theorem budgetE_le_succ (hd : 1 ≤ d) (j : ℕ) : budgetE d j ≤ budgetE d (j + 1) := by
  rw [budgetE_succ]
  nlinarith [budgetE_pos d j]

theorem budgetE_le_pow (hd : 2 ≤ d) (j : ℕ) : budgetE d j ≤ 4 * d ^ j := by
  unfold budgetE
  have := treeBig_sum_le_two_mul d hd j
  omega

theorem budgetE_ge (d : ℕ) {j : ℕ} (hj : 1 ≤ j) : 2 * (d + 1) ≤ budgetE d j := by
  unfold budgetE
  have h : ∑ i ∈ range 2, d ^ i ≤ ∑ i ∈ range (j + 1), d ^ i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, sum_range_succ, sum_range_succ, sum_range_zero, pow_zero,
    pow_one] at h
  omega

theorem IsDaryTree.budget_card_ownEdges_eq (T : IsDaryTree d H root par ht) {c : Fin n} (hc : c ≠ root) :
    #(ownEdges root par c) = budgetE d (ht c) :=
  T.treeBig_card_ownEdges hc

theorem IsDaryTree.budget_card_ownEdges_le (T : IsDaryTree d H root par ht) (z : Fin n) :
    #(ownEdges root par z) ≤ budgetE d (ht z) := by
  by_cases hz : z = root
  · rw [hz, T.treeBig_card_ownEdges_root, T.ht_root, budgetE, ← T.card_eq]
    omega
  · exact (T.treeBig_card_ownEdges hz).le

theorem IsDaryTree.budget_card_ownEdges_pos (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (z : Fin n) :
    0 < #(ownEdges root par z) := by
  by_cases hz : z = root
  · rw [hz, T.treeBig_card_ownEdges_root]
    omega
  · have := T.treeBig_two_le_card_ownEdges hz
    omega

/-! ## Clock and units -/

theorem budget_clock_ge_one (H : ℕ) : 1 ≤ treeClock H := by
  unfold treeClock
  have : 0 ≤ 1 / (99 * (H : ℝ)) := by positivity
  linarith

theorem budget_delta_le (hH : 1 ≤ H) : 1 / (100 * (H : ℝ)) ≤ 1 / 100 := by
  have : (1 : ℝ) ≤ H := by exact_mod_cast hH
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem budget_delta_pos (hH : 1 ≤ H) : 0 < 1 - 1 / (100 * (H : ℝ)) := by
  have := budget_delta_le hH
  linarith

theorem budget_delta_le_one (H : ℕ) : 1 - 1 / (100 * (H : ℝ)) ≤ 1 := by
  have : 0 ≤ 1 / (100 * (H : ℝ)) := by positivity
  linarith

theorem budget_eps_le (hH : 1 ≤ H) : 1 / (1000 * (H : ℝ)) ≤ 1 / 1000 := by
  have : (1 : ℝ) ≤ H := by exact_mod_cast hH
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem budget_treeD_nonneg (q d : ℕ) : 0 ≤ treeD q d := by
  unfold treeD
  positivity

theorem budget_unit_ge (q d H j : ℕ) : 10 * (d : ℝ) ≤ treeUnit q d H j := by
  unfold treeUnit
  have h1 : 1 ≤ treeClock H ^ j := one_le_pow₀ (budget_clock_ge_one H)
  have h2 : 10 * (d : ℝ) ≤ treeV (treeD q d) (10 * d) (106 * (H + 2)) j :=
    le_treeV (budget_treeD_nonneg q d) (by positivity) (by positivity) j
  have h3 : (0 : ℝ) ≤ 10 * d := by positivity
  calc 10 * (d : ℝ) = 1 * (10 * d) := by ring
    _ ≤ _ := mul_le_mul h1 h2 h3 (by linarith)

theorem budget_unit_nonneg (q d H j : ℕ) : 0 ≤ treeUnit q d H j :=
  le_trans (by positivity) (budget_unit_ge q d H j)

theorem budget_treeBudget_le (q d H j : ℕ) :
    (treeBudget q d H j : ℝ) ≤ treeUnit q d H j * budgetE d j + 1 := by
  have hx : 0 ≤ treeUnit q d H j * (budgetE d j : ℝ) :=
    mul_nonneg (budget_unit_nonneg q d H j) (Nat.cast_nonneg _)
  rw [budgetE_cast] at hx ⊢
  exact (Nat.ceil_lt_add_one hx).le

theorem budget_le_treeBudget (q d H j : ℕ) :
    treeUnit q d H j * budgetE d j ≤ (treeBudget q d H j : ℝ) := by
  rw [budgetE_cast]
  exact Nat.le_ceil _

theorem budget_treeBudget_le_mul (q d H j : ℕ) :
    (treeBudget q d H j : ℝ) ≤ (treeUnit q d H j + 1) * budgetE d j := by
  have h1 := budget_treeBudget_le q d H j
  have h2 : (1 : ℝ) ≤ budgetE d j := by exact_mod_cast budgetE_pos d j
  linarith

theorem budget_treeBudget_div_le (q d H j : ℕ) :
    (treeBudget q d H j : ℝ) / budgetE d j ≤ treeUnit q d H j + 1 := by
  have h2 : (0 : ℝ) < budgetE d j := by exact_mod_cast budgetE_pos d j
  rw [div_le_iff₀ h2]
  exact budget_treeBudget_le_mul q d H j

theorem budget_treeBudget_ge (q d H : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (20 * d * (d + 1) : ℝ) ≤ treeBudget q d H j := by
  have hU := budget_unit_ge q d H j
  have hE : (2 * ((d : ℝ) + 1)) ≤ budgetE d j := by exact_mod_cast budgetE_ge d hj
  have h0 : (0 : ℝ) ≤ 2 * ((d : ℝ) + 1) := by positivity
  calc (20 * d * (d + 1) : ℝ) = 10 * d * (2 * ((d : ℝ) + 1)) := by ring
    _ ≤ treeUnit q d H j * budgetE d j := mul_le_mul hU hE h0 (budget_unit_nonneg q d H j)
    _ ≤ _ := budget_le_treeBudget q d H j

/-! ## The window of a child budget in the chain of its parent -/

/-- `⌈b E' / ((1 - 1/(100 H)) E)⌉`: the window that a child budget `b` needs in the chain of the parent. -/
def budgetGrow (H b E E' : ℕ) : ℕ := ⌈(b : ℝ) * E' / ((1 - 1 / (100 * (H : ℝ))) * E)⌉₊

theorem budget_div_eq (b E E' t : ℝ) : b * E' / (t * E) = 1 / t * (b / E) * E' := by ring

theorem budget_cancel (b E E' t : ℝ) (htz : t ≠ 0) (hE : E ≠ 0) (hE' : E' ≠ 0) :
    b = t * (E / E') * (b * E' / (t * E)) := by
  field_simp

theorem budget_grow_le (hH : 1 ≤ H) (b : ℕ) {E : ℕ} (E' : ℕ) (hE : 0 < E) :
    (budgetGrow H b E E' : ℝ) ≤ treeClock H * ((b : ℝ) / E) * E' + 1 := by
  have hδ := budget_delta_pos hH
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hE
  have hx : 0 ≤ (b : ℝ) * E' / ((1 - 1 / (100 * (H : ℝ))) * E) :=
    div_nonneg (by positivity) (mul_pos hδ hE0).le
  have h1 := (Nat.ceil_lt_add_one hx).le
  rw [budget_div_eq] at h1
  have h3 : 1 / (1 - 1 / (100 * (H : ℝ))) * ((b : ℝ) / E) * E' ≤ treeClock H * ((b : ℝ) / E) * E' :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (treeBig_clock_ge hH) (by positivity))
      (by positivity)
  unfold budgetGrow
  rw [budget_div_eq]
  linarith

theorem budget_grow_ratio (hH : 1 ≤ H) {b E E' : ℕ} {Ec Ex : ℝ} (hE : 0 < E) (hEc : Ec = E)
    (hEx0 : 0 < Ex) (hEx : Ex ≤ E') :
    (b : ℝ) ≤ (1 - 1 / (100 * (H : ℝ))) * (Ec / Ex) * budgetGrow H b E E' := by
  have hδ := budget_delta_pos hH
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hE
  have hE'0 : (0 : ℝ) < E' := hEx0.trans_le hEx
  have hg : (b : ℝ) * E' / ((1 - 1 / (100 * (H : ℝ))) * E) ≤ budgetGrow H b E E' := Nat.le_ceil _
  have hg0 : (0 : ℝ) ≤ budgetGrow H b E E' := Nat.cast_nonneg _
  have hdiv : (E : ℝ) / E' ≤ Ec / Ex := by
    rw [hEc]
    exact div_le_div_of_nonneg_left hE0.le hEx0 hEx
  calc (b : ℝ) = (1 - 1 / (100 * (H : ℝ))) * ((E : ℝ) / E') *
        ((b : ℝ) * E' / ((1 - 1 / (100 * (H : ℝ))) * E)) := budget_cancel _ _ _ _ hδ.ne' hE0.ne' hE'0.ne'
    _ ≤ (1 - 1 / (100 * (H : ℝ))) * ((E : ℝ) / E') * budgetGrow H b E E' :=
        mul_le_mul_of_nonneg_left hg (mul_nonneg hδ.le (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hδ.le) hg0

theorem budget_grow_sq (hH : 1 ≤ H) {b E E' : ℕ} (hE : 0 < E) (hEE : d * E ≤ E')
    (hb : (d : ℝ) * (d + 1) ≤ b) : (d : ℝ) ^ 2 ≤ 1 / ((d : ℝ) + 1) * budgetGrow H b E E' := by
  have hδ := budget_delta_pos hH
  have hδ1 := budget_delta_le_one H
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hE
  have hEE' : (d : ℝ) * E ≤ E' := by exact_mod_cast hEE
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hg : (b : ℝ) * E' / ((1 - 1 / (100 * (H : ℝ))) * E) ≤ budgetGrow H b E E' := Nat.le_ceil _
  have h1 : (b : ℝ) * E' / E ≤ (b : ℝ) * E' / ((1 - 1 / (100 * (H : ℝ))) * E) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hδ hE0) (mul_le_of_le_one_left hE0.le hδ1)
  have h2 : (b : ℝ) * d ≤ (b : ℝ) * E' / E := by
    rw [le_div_iff₀ hE0]
    nlinarith [mul_le_mul_of_nonneg_left hEE' hb0]
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hb hd0]

/-! ## The descent budgets -/

/-- The descent budgets: `b_0 = B_{j₀}`, `b_{i+1} = E_{j₀+i+1} + budgetGrow H b_i E_{j₀+i} E_{j₀+i+1}`. -/
def budgetDesc (q d H j₀ : ℕ) : ℕ → ℕ
  | 0 => treeBudget q d H j₀
  | i + 1 => budgetE d (j₀ + i + 1) +
      budgetGrow H (budgetDesc q d H j₀ i) (budgetE d (j₀ + i)) (budgetE d (j₀ + i + 1))

theorem budget_desc_succ (q d H j₀ i : ℕ) : budgetDesc q d H j₀ (i + 1) = budgetE d (j₀ + i + 1) +
    budgetGrow H (budgetDesc q d H j₀ i) (budgetE d (j₀ + i)) (budgetE d (j₀ + i + 1)) := rfl

theorem budget_desc_ge (hH : 1 ≤ H) (hd : 1 ≤ d) {j₀ : ℕ} (hj : 1 ≤ j₀) :
    ∀ i, (20 * d * (d + 1) : ℝ) ≤ budgetDesc q d H j₀ i
  | 0 => budget_treeBudget_ge q d H hj
  | i + 1 => by
    have ih := budget_desc_ge hH hd hj i
    have hδ := budget_delta_pos hH
    have hδ1 := budget_delta_le_one H
    have hE0 : (0 : ℝ) < budgetE d (j₀ + i) := by exact_mod_cast budgetE_pos d _
    have hEE : (budgetE d (j₀ + i) : ℝ) ≤ budgetE d (j₀ + i + 1) := by exact_mod_cast budgetE_le_succ hd _
    have hb0 : (0 : ℝ) ≤ budgetDesc q d H j₀ i := Nat.cast_nonneg _
    have hg : (budgetDesc q d H j₀ i : ℝ) * budgetE d (j₀ + i + 1) /
        ((1 - 1 / (100 * (H : ℝ))) * budgetE d (j₀ + i)) ≤
        budgetGrow H (budgetDesc q d H j₀ i) (budgetE d (j₀ + i)) (budgetE d (j₀ + i + 1)) := Nat.le_ceil _
    have h1 : (budgetDesc q d H j₀ i : ℝ) ≤ (budgetDesc q d H j₀ i : ℝ) * budgetE d (j₀ + i + 1) /
        ((1 - 1 / (100 * (H : ℝ))) * budgetE d (j₀ + i)) := by
      rw [le_div_iff₀ (mul_pos hδ hE0)]
      have : (1 - 1 / (100 * (H : ℝ))) * budgetE d (j₀ + i) ≤ budgetE d (j₀ + i + 1) :=
        (mul_le_of_le_one_left hE0.le hδ1).trans hEE
      exact mul_le_mul_of_nonneg_left this hb0
    rw [budget_desc_succ]
    push_cast
    have : (0 : ℝ) ≤ budgetE d (j₀ + i + 1) := Nat.cast_nonneg _
    linarith

theorem budget_desc_le (hH : 1 ≤ H) (hd : 1 ≤ d) (j₀ : ℕ) : ∀ i : ℕ,
    (budgetDesc q d H j₀ i : ℝ) ≤
      treeClock H ^ i * (treeUnit q d H j₀ + 1 + 2 * i) * budgetE d (j₀ + i)
  | 0 => by simpa [budgetDesc] using budget_treeBudget_le_mul q d H j₀
  | i + 1 => by
    have ih := budget_desc_le hH hd j₀ i
    have hE : (0 : ℝ) < budgetE d (j₀ + i) := by exact_mod_cast budgetE_pos d _
    have hE' : (1 : ℝ) ≤ budgetE d (j₀ + i + 1) := by exact_mod_cast budgetE_pos d _
    have hg := budget_grow_le hH (budgetDesc q d H j₀ i) (budgetE d (j₀ + i + 1)) (budgetE_pos d (j₀ + i))
    have hc1 := budget_clock_ge_one H
    have hU := budget_unit_nonneg q d H j₀
    have hdiv : (budgetDesc q d H j₀ i : ℝ) / budgetE d (j₀ + i) ≤
        treeClock H ^ i * (treeUnit q d H j₀ + 1 + 2 * i) := by
      rw [div_le_iff₀ hE]
      exact ih
    have hst : treeClock H * ((budgetDesc q d H j₀ i : ℝ) / budgetE d (j₀ + i)) * budgetE d (j₀ + i + 1) ≤
        treeClock H * (treeClock H ^ i * (treeUnit q d H j₀ + 1 + 2 * i)) * budgetE d (j₀ + i + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by linarith)) (by linarith)
    have hY : 1 ≤ treeClock H * treeClock H ^ i := by
      rw [← pow_succ']
      exact one_le_pow₀ hc1
    have hYE := mul_le_mul_of_nonneg_right hY (by linarith : (0 : ℝ) ≤ budgetE d (j₀ + i + 1))
    show ((budgetDesc q d H j₀ (i + 1) : ℕ) : ℝ) ≤
      treeClock H ^ (i + 1) * (treeUnit q d H j₀ + 1 + 2 * ((i + 1 : ℕ) : ℝ)) * budgetE d (j₀ + i + 1)
    rw [budget_desc_succ, pow_succ']
    push_cast
    nlinarith

/-! ## One step of the recursion fits in the budget -/

/-- **The budget fits.** With `k = j₀ + m`, `V_k = V_{k-1} + V_{j₀} + a D^m` (`a = 106 (H + 2)`), the length
`s₁ + N K + M` of one step is at most `U_k E_k` when `s₁ ≤ c^m (U_{j₀} + 1 + 2 m) E`, `N ≤ 103 D^m + 1`,
`K ≤ (H + 1) E` and `M ≤ c (U_{k-1} + 1) E + 1`. -/
theorem budget_fit (hH : 1 ≤ H) {k m j₀ : ℕ} (hm1 : 1 ≤ m) (hk1 : 1 ≤ k) (hkH : k ≤ H) (hkj : k = j₀ + m)
    (hD2 : 2 ≤ treeD q d)
    (hV : treeV (treeD q d) (10 * d) (106 * (H + 2)) k = treeV (treeD q d) (10 * d) (106 * (H + 2)) (k - 1) +
      treeV (treeD q d) (10 * d) (106 * (H + 2)) j₀ + 106 * (H + 2) * treeD q d ^ m)
    {s₁ N K M : ℕ} {E : ℝ} (hE : 1 ≤ E)
    (hs₁ : (s₁ : ℝ) ≤ treeClock H ^ m * (treeUnit q d H j₀ + 1 + 2 * m) * E)
    (hN : (N : ℝ) ≤ 103 * treeD q d ^ m + 1)
    (hK : (K : ℝ) ≤ (H + 1) * E)
    (hM : (M : ℝ) ≤ treeClock H * (treeUnit q d H (k - 1) + 1) * E + 1) :
    ((s₁ + N * K + M : ℕ) : ℝ) ≤ treeUnit q d H k * E := by
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hmH : (m : ℝ) ≤ H := by exact_mod_cast (by omega : m ≤ H)
  have hc1 := budget_clock_ge_one H
  have hcm : treeClock H ^ m ≤ 51 / 50 := treeBig_clock_pow hH (by omega)
  have hc : treeClock H ≤ 51 / 50 := by
    have := treeBig_clock_pow (k := 1) hH (by omega)
    rw [pow_one] at this
    exact this
  have hck : 1 ≤ treeClock H ^ k := one_le_pow₀ hc1
  have hX2 : 2 ≤ treeD q d ^ m := hD2.trans (le_self_pow₀ (by linarith) (by omega))
  have hEq1 : treeClock H ^ m * treeUnit q d H j₀ =
      treeClock H ^ k * treeV (treeD q d) (10 * d) (106 * (H + 2)) j₀ := by
    unfold treeUnit
    rw [← mul_assoc, ← pow_add, hkj, add_comm]
  have hEq2 : treeClock H * treeUnit q d H (k - 1) =
      treeClock H ^ k * treeV (treeD q d) (10 * d) (106 * (H + 2)) (k - 1) := by
    unfold treeUnit
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]
  have hUk : treeUnit q d H k = treeClock H ^ k * (treeV (treeD q d) (10 * d) (106 * (H + 2)) (k - 1) +
      treeV (treeD q d) (10 * d) (106 * (H + 2)) j₀ + 106 * (H + 2) * treeD q d ^ m) := by
    unfold treeUnit
    rw [hV]
  have hE0 : (0 : ℝ) ≤ E := by linarith
  have h1 : (s₁ : ℝ) ≤ treeClock H ^ k * treeV (treeD q d) (10 * d) (106 * (H + 2)) j₀ * E +
      treeClock H ^ m * (1 + 2 * m) * E := by
    have e : treeClock H ^ m * (treeUnit q d H j₀ + 1 + 2 * m) * E =
        (treeClock H ^ m * treeUnit q d H j₀) * E + treeClock H ^ m * (1 + 2 * m) * E := by ring
    rw [e, hEq1] at hs₁
    exact hs₁
  have h3 : (M : ℝ) ≤ treeClock H ^ k * treeV (treeD q d) (10 * d) (106 * (H + 2)) (k - 1) * E +
      treeClock H * E + 1 := by
    have e : treeClock H * (treeUnit q d H (k - 1) + 1) * E + 1 =
        (treeClock H * treeUnit q d H (k - 1)) * E + treeClock H * E + 1 := by ring
    rw [e, hEq2] at hM
    exact hM
  have h2 : (N : ℝ) * K ≤ (103 * treeD q d ^ m + 1) * ((H + 1) * E) :=
    mul_le_mul hN hK (Nat.cast_nonneg _) (by positivity)
  have hA : treeClock H ^ m * (1 + 2 * m) ≤ 51 / 50 * (1 + 2 * H) :=
    mul_le_mul hcm (by linarith) (by positivity) (by norm_num)
  have hX0 : (0 : ℝ) ≤ 106 * (H + 2) * treeD q d ^ m := by positivity
  have hB : 106 * (H + 2) * treeD q d ^ m ≤ treeClock H ^ k * (106 * (H + 2) * treeD q d ^ m) := by
    have := mul_le_mul_of_nonneg_right hck hX0
    linarith
  have hC : (0 : ℝ) ≤ (treeD q d ^ m - 2) * (3 * H + 109) := mul_nonneg (by linarith) (by positivity)
  have hcost : treeClock H ^ m * (1 + 2 * m) + treeClock H + 1 + (103 * treeD q d ^ m + 1) * (H + 1) ≤
      treeClock H ^ k * (106 * (H + 2) * treeD q d ^ m) := by
    nlinarith
  have hcostE := mul_le_mul_of_nonneg_right hcost hE0
  push_cast
  rw [hUk]
  nlinarith

/-! ## Crude size bounds -/

theorem TreeBigSize.budget_pow_le (h : TreeBigSize q d H) {k : ℕ} (hk : k ≤ H) :
    treeUnit q d H k * budgetE d k ≤ (d : ℝ) ^ (20 * H) := by
  have hd1n : 1 ≤ d := by have := h.hd; omega
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1n
  have hc : treeClock H ^ k ≤ 51 / 50 := treeBig_clock_pow h.hH hk
  have hV := (h.treeBig_V_mono hk).trans h.treeBig_V_le_pow8
  have hV0 : 0 ≤ treeV (treeD q d) (10 * d) (106 * (H + 2)) k :=
    le_trans (by positivity) (le_treeV (budget_treeD_nonneg q d) (by positivity) (by positivity) k)
  have hU : treeUnit q d H k ≤ 51 / 50 * (d : ℝ) ^ (8 * H) := mul_le_mul hc hV hV0 (by norm_num)
  have hE : (budgetE d k : ℝ) ≤ 4 * (d : ℝ) ^ H := by
    have h1 : budgetE d k ≤ 4 * d ^ k := budgetE_le_pow h.hd k
    have h2 : (d : ℝ) ^ k ≤ (d : ℝ) ^ H := pow_le_pow_right₀ hd1 hk
    have h3 : (budgetE d k : ℝ) ≤ 4 * (d : ℝ) ^ k := by exact_mod_cast h1
    linarith
  have hd5 : (5 : ℝ) ≤ (d : ℝ) ^ (11 * H) := by
    have h1 : (d : ℝ) ≤ (d : ℝ) ^ (11 * H) := le_self_pow₀ hd1 (by have := h.hH; omega)
    have h2 : (5 : ℝ) ≤ d := by have := h.nine_thousand_le; exact_mod_cast (by omega : 5 ≤ d)
    linarith
  have hsplit : (d : ℝ) ^ (20 * H) = (d : ℝ) ^ (11 * H) * ((d : ℝ) ^ (8 * H) * (d : ℝ) ^ H) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hp0 : (0 : ℝ) ≤ (d : ℝ) ^ (8 * H) * (d : ℝ) ^ H := by positivity
  calc treeUnit q d H k * budgetE d k ≤ 51 / 50 * (d : ℝ) ^ (8 * H) * (4 * (d : ℝ) ^ H) :=
        mul_le_mul hU hE (Nat.cast_nonneg _) (by positivity)
    _ ≤ 5 * ((d : ℝ) ^ (8 * H) * (d : ℝ) ^ H) := by nlinarith
    _ ≤ (d : ℝ) ^ (11 * H) * ((d : ℝ) ^ (8 * H) * (d : ℝ) ^ H) := mul_le_mul_of_nonneg_right hd5 hp0
    _ = _ := hsplit.symm

theorem TreeBigSize.budget_act_le (h : TreeBigSize q d H) {k : ℕ} (hk : k ≤ H) :
    ((H : ℝ) + 1) * budgetE d k ≤ (d : ℝ) ^ (100 * H) := by
  have hd1n : 1 ≤ d := by have := h.hd; omega
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1n
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast h.hH
  have hE : (budgetE d k : ℝ) ≤ 4 * (d : ℝ) ^ H := by
    have h1 : budgetE d k ≤ 4 * d ^ k := budgetE_le_pow h.hd k
    have h2 : (d : ℝ) ^ k ≤ (d : ℝ) ^ H := pow_le_pow_right₀ hd1 hk
    have h3 : (budgetE d k : ℝ) ≤ 4 * (d : ℝ) ^ k := by exact_mod_cast h1
    linarith
  have h8 : (8 : ℝ) * H ≤ d := by have := h.nine_thousand_mul_le; linarith
  have hdp : (d : ℝ) ≤ (d : ℝ) ^ (99 * H) := le_self_pow₀ hd1 (by have := h.hH; omega)
  have hsplit : (d : ℝ) ^ (100 * H) = (d : ℝ) ^ (99 * H) * (d : ℝ) ^ H := by
    rw [← pow_add]
    congr 1
    omega
  have hpH : (0 : ℝ) ≤ (d : ℝ) ^ H := by positivity
  calc ((H : ℝ) + 1) * budgetE d k ≤ ((H : ℝ) + 1) * (4 * (d : ℝ) ^ H) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ (8 * H) * (d : ℝ) ^ H := by nlinarith [mul_nonneg hpH (by linarith : (0 : ℝ) ≤ H - 1)]
    _ ≤ (d : ℝ) ^ (99 * H) * (d : ℝ) ^ H := mul_le_mul_of_nonneg_right (h8.trans hdp) hpH
    _ = _ := hsplit.symm

end StrongDesign

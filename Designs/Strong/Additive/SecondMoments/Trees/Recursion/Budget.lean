import Designs.Strong.Additive.SecondMoments.Trees.Recursion.BudgetArith
import Designs.Strong.Additive.SecondMoments.Trees.Star.Basic
import Designs.Strong.Additive.SecondMoments.Trees.FirstLife.Descent
import Designs.Strong.Additive.SecondMoments.Trees.Recursion.OneStep

/-!
# A seed establishes its site within its budget

Setting: `T : IsDaryTree d H root par ht` and the size condition `TreeBigSize q d H`. The chain of a site `z` runs
along an i.i.d. word of own gates of `z` (law `ownW q root par z`) from `{z}`; the budgets `treeBudget q d H k` are
those of `BudgetDefs.lean`.

## Main results (namespace `StrongDesign`)

* `IsDaryTree.budget_seed_est` (**induction over heights**): every site `z` of height `k ≥ 1` is established
  (`estBy … k z`) by step `treeBudget q d H k` of its own chain with probability at least `3/5`.
* `IsDaryTree.budget_base` (height `1`, from `IsDaryTree.star_fills`), `IsDaryTree.budget_step` (height `k ≥ 2`
  from heights `< k`, by the descent `IsDaryTree.descent` and one step `IsDaryTree.oneStep_three_fifths_extend`),
  `IsDaryTree.budget_hstep` (the budget hypothesis of the descent for the budgets `budgetDesc`),
  `IsDaryTree.budget_persist` (the persistence bound of one step).

Proof of the step at height `k`: `treeV_eq_of_m` gives `m` with `V_k = V_{k-1} + V_{k-m} + a D^m`; the descent from
height `j₀ = k - m` with the budgets `budgetDesc q d H j₀` establishes some descendant of `z` at height `j₀` by step
`s₁ = budgetDesc q d H j₀ m`, and one step with `N = ⌈103 D^m⌉`, `M = budgetGrow H B_{k-1} E_{k-1} E_k`,
`δ = 1/(100 H)`, `ρ = 1/(d + 1)` establishes `z`. The total length fits in `treeBudget q d H k` by `budget_fit`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-- **Height `1`.** A star is established from its centre within `treeBudget q d H 1` own gates with probability
at least `3/5`. -/
theorem IsDaryTree.budget_base (T : IsDaryTree d H root par ht) {q : ℕ} (h : TreeBigSize q d H) {z : Fin n}
    (hz : ht z = 1) :
    (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par z) (treeBudget q d H 1)
      {γ | estBy root par d 1 z (pathOf root par z γ {z}) (treeBudget q d H 1)} := by
  have hd1 : 1 ≤ d := by have := h.hd; omega
  have hn : 2 ≤ n := T.treeBig_two_le_card h.hH hd1
  have hd100 : 100 ≤ d := by have := h.nine_thousand_le; omega
  have hF := T.star_fills hn h.hq hz hd100
  have hsub : {γ : Fin (20 * d * (d + 1)) → OwnGate root par z | ∃ (k : ℕ) (hk : k ≤ 20 * d * (d + 1)),
        11 * d ≤ 20 * starAct root par z (localRun root par z (wordTake γ k hk) {z})} ⊆
      {γ | estBy root par d 1 z (pathOf root par z γ {z}) (20 * d * (d + 1))} := by
    rintro γ ⟨k, hk, hact⟩
    simp only [Set.mem_ofPred_eq, estBy]
    refine ⟨k, hk, ?_⟩
    rw [pathOf_eq γ {z} hk]
    have h1 := starAct_add_starInact (root := root) (par := par) z
      (localRun root par z (wordTake γ k hk) {z})
    rw [T.card_daryChildren (by omega)] at h1
    omega
  have hle : 20 * d * (d + 1) ≤ treeBudget q d H 1 := by
    have := budget_treeBudget_ge q d H (le_refl 1)
    exact_mod_cast this
  calc (3 / 5 : ℝ) ≤ 18 / 25 := by norm_num
    _ ≤ _ := hF
    _ ≤ _ := wordProb_mono_set (ownW_nonneg q root par z) hsub
    _ ≤ _ := T.oneStep_extend hn q z {z} 1 z hle

/-- **The budget hypothesis of the descent** for the budgets `budgetDesc q d H j₀`, with
`M' = budgetGrow H b_i E_{j₀+i} E_{j₀+i+1}`, `δ = 1/(100 H)`, `ρ = 1/(d + 1)`, `ε = 1/(1000 H)`. -/
theorem IsDaryTree.budget_hstep (T : IsDaryTree d H root par ht) {q : ℕ} (h : TreeBigSize q d H) {j₀ : ℕ}
    (hj : 1 ≤ j₀) (i : ℕ) (x : Fin n) (hx : ht x = j₀ + i + 1) :
    ∃ (M' : ℕ) (δ ρ : ℝ), 0 ≤ δ ∧ δ ≤ 1 ∧
      (∀ c ∈ daryChildren root par x, ρ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par x) ∧
        (budgetDesc q d H j₀ i : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par x)) * M') ∧
      d * Real.exp (-(δ ^ 2 * ρ * M' / 2)) ≤ 1 / (1000 * (H : ℝ)) ∧
      #(ownEdges root par x) + M' ≤ budgetDesc q d H j₀ (i + 1) := by
  have hH := h.hH
  have hd1 : 1 ≤ d := by have := h.hd; omega
  have hn : 2 ≤ n := T.treeBig_two_le_card hH hd1
  have hEx := T.budget_card_ownEdges_le x
  rw [hx] at hEx
  refine ⟨budgetGrow H (budgetDesc q d H j₀ i) (budgetE d (j₀ + i)) (budgetE d (j₀ + i + 1)),
    1 / (100 * (H : ℝ)), 1 / ((d : ℝ) + 1), by positivity, (budget_delta_le hH).trans (by norm_num),
    fun c hc => ⟨(T.treeBig_card_ownEdges_div hd1 hc).1, ?_⟩, ?_, ?_⟩
  · have hcr : c ≠ root := (mem_daryChildren.1 hc).1
    have hcht : ht c = j₀ + i := by have := T.ht_child hc; omega
    have hEc : (#(ownEdges root par c) : ℝ) = (budgetE d (j₀ + i) : ℝ) := by
      rw [T.budget_card_ownEdges_eq hcr, hcht]
    exact budget_grow_ratio hH (budgetE_pos d _) hEc (by exact_mod_cast T.budget_card_ownEdges_pos hn x)
      (by exact_mod_cast hEx)
  · have hb := budget_desc_ge (q := q) hH hd1 hj i
    have hdd : (0 : ℝ) ≤ d * (d + 1) := by positivity
    have hsq := budget_grow_sq (b := budgetDesc q d H j₀ i) hH (budgetE_pos d (j₀ + i))
      (budgetE_mul_le d (j₀ + i)) (by linarith)
    have h3 := h.treeBig_mul_exp_delta hsq
    have e : (1 / (100 * (H : ℝ))) ^ 2 * (1 / ((d : ℝ) + 1)) *
        ((budgetGrow H (budgetDesc q d H j₀ i) (budgetE d (j₀ + i)) (budgetE d (j₀ + i + 1)) : ℕ) : ℝ) / 2 =
        (1 / (100 * (H : ℝ))) ^ 2 * (1 / ((d : ℝ) + 1) *
        ((budgetGrow H (budgetDesc q d H j₀ i) (budgetE d (j₀ + i)) (budgetE d (j₀ + i + 1)) : ℕ) : ℝ)) / 2 := by
      ring
    rw [e]
    exact h3
  · rw [budget_desc_succ]
    omega

/-- **Persistence bound of one step**: `#(starsOf z) (1/2^(d/20) + 2 (1 - p) L / (E_z 2^(d/2+1))) ≤ 1/200` for
`L ≤ d^(20 H)`. -/
theorem IsDaryTree.budget_persist (T : IsDaryTree d H root par ht) {q : ℕ} (h : TreeBigSize q d H)
    {z : Fin n} {L : ℕ} (hEz : 0 < #(ownEdges root par z)) (hL : (L : ℝ) ≤ (d : ℝ) ^ (20 * H)) :
    (#(starsOf par ht z) : ℝ) * (1 / 2 ^ (d / 20) +
      2 * (1 - coefP q) * (L : ℝ) / (#(ownEdges root par z) * 2 ^ (d / 2 + 1))) ≤ 1 / 200 := by
  have hE1 : (1 : ℝ) ≤ #(ownEdges root par z) := by exact_mod_cast hEz
  have hE0 : (0 : ℝ) < #(ownEdges root par z) := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hu0 : 0 ≤ (L : ℝ) / #(ownEdges root par z) := div_nonneg hL0 hE0.le
  have hu : (L : ℝ) / #(ownEdges root par z) ≤ (d : ℝ) ^ (20 * H) := (div_le_self hL0 hE1).trans hL
  have hw := T.treeBig_window h hu0 hu
  have hp : 1 - coefP q = 1 / ((q : ℝ) ^ 2 + 1) := treeBig_one_sub_coefP q
  have hp1 : 1 - coefP q ≤ 1 := by
    rw [hp, div_le_one (by positivity)]
    nlinarith [sq_nonneg (q : ℝ)]
  have h2 : (0 : ℝ) < 2 ^ (d / 2) := by positivity
  have heq : 2 * (1 - coefP q) * (L : ℝ) / (#(ownEdges root par z) * 2 ^ (d / 2 + 1)) =
      (1 - coefP q) * ((L : ℝ) / #(ownEdges root par z)) / 2 ^ (d / 2) := by
    rw [pow_succ]
    field_simp
  have hterm : 2 * (1 - coefP q) * (L : ℝ) / (#(ownEdges root par z) * 2 ^ (d / 2 + 1)) ≤
      (L : ℝ) / #(ownEdges root par z) / 2 ^ (d / 2) := by
    rw [heq]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hu0 hp1) h2.le
  have hcard : (#(starsOf par ht z) : ℝ) ≤ n := by
    have := Finset.card_le_univ (starsOf par ht z)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hS0 : (0 : ℝ) ≤ 1 / 2 ^ (d / 20) + (L : ℝ) / #(ownEdges root par z) / 2 ^ (d / 2) := by positivity
  calc _ ≤ (#(starsOf par ht z) : ℝ) * (1 / 2 ^ (d / 20) + (L : ℝ) / #(ownEdges root par z) / 2 ^ (d / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm) (Nat.cast_nonneg _)
    _ ≤ n * (1 / 2 ^ (d / 20) + (L : ℝ) / #(ownEdges root par z) / 2 ^ (d / 2)) :=
        mul_le_mul_of_nonneg_right hcard hS0
    _ ≤ 1 / 1000 := hw
    _ ≤ 1 / 200 := by norm_num

/-- **Height `k ≥ 2`** from the heights `< k`. -/
theorem IsDaryTree.budget_step (T : IsDaryTree d H root par ht) {q : ℕ} (h : TreeBigSize q d H) {k : ℕ}
    (hk2 : 2 ≤ k) {z : Fin n} (hz : ht z = k)
    (ih : ∀ j < k, ∀ w, ht w = j → 1 ≤ j → (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par w)
      (treeBudget q d H j) {γ | estBy root par d j w (pathOf root par w γ {w}) (treeBudget q d H j)}) :
    (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par z) (treeBudget q d H k)
      {γ | estBy root par d k z (pathOf root par z γ {z}) (treeBudget q d H k)} := by
  have hH := h.hH
  have hq := h.hq
  have hd1 : 1 ≤ d := by have := h.hd; omega
  have hn : 2 ≤ n := T.treeBig_two_le_card hH hd1
  have hd1000 : 1000 ≤ d := by have := h.nine_thousand_le; omega
  have hkH : k ≤ H := hz ▸ T.ht_le z
  have hε := budget_eps_le hH
  obtain ⟨m, hm1, hmk, hV⟩ := treeV_eq_of_m (treeD q d) (10 * (d : ℝ)) (106 * ((H : ℝ) + 2)) hk2
  obtain ⟨j₀, hkj⟩ : ∃ j₀, k = j₀ + m := ⟨k - m, by omega⟩
  have hj : 1 ≤ j₀ := by omega
  have hkm : k - m = j₀ := by omega
  rw [hkm] at hV
  -- the descent from height `j₀`
  have hdesc := T.descent hn hq hd1000 (h := j₀) (m := m) (b := budgetDesc q d H j₀)
    (ε := 1 / (1000 * (H : ℝ))) (fun w hw => ih j₀ (by omega) w hw hj)
    (fun i _ x hx => T.budget_hstep h hj i x hx) (by linarith) m le_rfl z (by omega)
  split_ifs at hdesc with hm0
  · omega
  -- the edge counts
  have hEz0 := T.budget_card_ownEdges_pos hn z
  have hEzk : #(ownEdges root par z) ≤ budgetE d k := by
    have := T.budget_card_ownEdges_le z
    rwa [hz] at this
  have hEk1 : (1 : ℝ) ≤ budgetE d k := by exact_mod_cast budgetE_pos d k
  -- the parameters of one step
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈103 * treeD q d ^ m⌉₊ := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = budgetGrow H (treeBudget q d H (k - 1)) (budgetE d (k - 1)) (budgetE d k) :=
    ⟨_, rfl⟩
  have hN1 : 103 * treeD q d ^ m ≤ (N : ℝ) := by rw [hNdef]; exact Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 103 * treeD q d ^ m + 1 := by
    rw [hNdef]
    exact (Nat.ceil_lt_add_one (by have := budget_treeD_nonneg q d; positivity)).le
  have hD2 := h.treeBig_two_le_treeD
  -- the length of one step fits in the budget
  have hs₁ : (budgetDesc q d H j₀ m : ℝ) ≤ treeClock H ^ m * (treeUnit q d H j₀ + 1 + 2 * m) * budgetE d k := by
    have := budget_desc_le (q := q) hH hd1 j₀ m
    rwa [← hkj] at this
  have hK : (((j₀ + 2) * #(ownEdges root par z) : ℕ) : ℝ) ≤ (H + 1) * budgetE d k := by
    push_cast
    exact mul_le_mul (by exact_mod_cast (by omega : j₀ + 2 ≤ H + 1)) (by exact_mod_cast hEzk)
      (Nat.cast_nonneg _) (by positivity)
  have hMr : (M : ℝ) ≤ treeClock H * (treeUnit q d H (k - 1) + 1) * budgetE d k + 1 := by
    have hg := budget_grow_le hH (treeBudget q d H (k - 1)) (budgetE d k) (budgetE_pos d (k - 1))
    have hdiv := budget_treeBudget_div_le q d H (k - 1)
    have hc0 : (0 : ℝ) ≤ treeClock H := le_trans zero_le_one (budget_clock_ge_one H)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hc0)
      (by linarith : (0 : ℝ) ≤ budgetE d k)
    rw [hMdef]
    linarith
  have hfit := budget_fit hH hm1 (by omega) hkH hkj hD2 hV hEk1 hs₁ hN2 hK hMr
  have hL' : budgetDesc q d H j₀ m + N * ((j₀ + 2) * #(ownEdges root par z)) + M ≤ treeBudget q d H k := by
    exact_mod_cast hfit.trans (budget_le_treeBudget q d H k)
  -- side conditions of one step
  have hB : ActBig n d ((j₀ + 2) * #(ownEdges root par z)) :=
    T.treeBig_actBig h (hK.trans (h.budget_act_le hkH))
  have hseed := h.treeBig_mul_exp_le hm1 (by omega : m ≤ H)
  have hP := T.budget_persist h hEz0 (hfit.trans (h.budget_pow_le hkH))
  have hρ : ∀ c ∈ daryChildren root par z,
      1 / ((d : ℝ) + 1) ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par z) :=
    fun c hc => (T.treeBig_card_ownEdges_div hd1 hc).1
  have hE : ∀ c ∈ daryChildren root par z, (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par c)
      (treeBudget q d H (k - 1))
      {γ' | estBy root par d (k - 1) c (pathOf root par c γ' {c}) (treeBudget q d H (k - 1))} :=
    fun c hc => ih (k - 1) (by omega) c (by have := T.ht_child hc; omega) (by omega)
  have hM : ∀ c ∈ daryChildren root par z, (treeBudget q d H (k - 1) : ℝ) ≤
      (1 - 1 / (100 * (H : ℝ))) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par z)) * M := by
    intro c hc
    have hcr : c ≠ root := (mem_daryChildren.1 hc).1
    have hcht : ht c = k - 1 := by have := T.ht_child hc; omega
    have hEc : (#(ownEdges root par c) : ℝ) = (budgetE d (k - 1) : ℝ) := by
      rw [T.budget_card_ownEdges_eq hcr, hcht]
    rw [hMdef]
    exact budget_grow_ratio hH (budgetE_pos d _) hEc (by exact_mod_cast hEz0) (by exact_mod_cast hEzk)
  have hbr : 50 * (1 - 9 / 100 * seedSigma q d ^ m) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * (d : ℝ))) +
      d * Real.exp (-((1 / (100 * (H : ℝ))) ^ 2 * (1 / ((d : ℝ) + 1)) * M / 2)) ≤ 1 / 100 := by
    have h1 := treeBig_seed_pow q d hq hN1
    have h2 := h.treeBig_exp_hoeff
    have hb := budget_treeBudget_ge q d H (by omega : 1 ≤ k - 1)
    have hdd : (0 : ℝ) ≤ d * (d + 1) := by positivity
    have hkk : k - 1 + 1 = k := by omega
    have hmul : d * budgetE d (k - 1) ≤ budgetE d k := by
      have := budgetE_mul_le d (k - 1)
      rwa [hkk] at this
    have hsq := budget_grow_sq (b := treeBudget q d H (k - 1)) hH (budgetE_pos d (k - 1)) hmul (by linarith)
    rw [← hMdef] at hsq
    have h3 := h.treeBig_mul_exp_delta hsq
    have e : (1 / (100 * (H : ℝ))) ^ 2 * (1 / ((d : ℝ) + 1)) * (M : ℝ) / 2 =
        (1 / (100 * (H : ℝ))) ^ 2 * (1 / ((d : ℝ) + 1) * (M : ℝ)) / 2 := by ring
    rw [e]
    linarith
  exact T.oneStep_three_fifths_extend hn hq hm1 hj (by omega) hkj hB hseed (by positivity)
    ((budget_delta_le hH).trans (by norm_num)) hρ hE hM _ hdesc (by linarith) hP hbr hL'

/-- **A seed establishes its site within its budget.** Every site `z` of height `≥ 1` is established
(`estBy … (ht z) z`) by step `treeBudget q d H (ht z)` of its own chain from `{z}` with probability at least
`3/5`. -/
theorem IsDaryTree.budget_seed_est (T : IsDaryTree d H root par ht) {q : ℕ} (h : TreeBigSize q d H) :
    ∀ z, 1 ≤ ht z → (3/5 : ℝ) ≤ Rqc.wordProb (ownW q root par z) (treeBudget q d H (ht z))
      {γ | estBy root par d (ht z) z (pathOf root par z γ {z}) (treeBudget q d H (ht z))} := by
  have key : ∀ k, ∀ z, ht z = k → 1 ≤ k → (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par z)
      (treeBudget q d H k) {γ | estBy root par d k z (pathOf root par z γ {z}) (treeBudget q d H k)} := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro z hz hk
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · obtain rfl : k = 1 := by omega
        exact T.budget_base h hz
      · exact T.budget_step h hk2 hz ih
  exact fun z hz => key _ z rfl hz

end StrongDesign

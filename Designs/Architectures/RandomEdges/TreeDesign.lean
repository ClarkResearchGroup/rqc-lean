import Architectures.RandomEdges.TreeDesignArith
import Architectures.RandomEdges.TreeFillChain
import Architectures.RandomEdges.TreeDesignStatement
import StrongDesign.RandomEdge.Restart

/-!
# Strong 2-designs from random edges of the complete `d`-ary tree, modulo the seed bound

Setting: `T : IsDaryTree d H root par ht`, `2 ≤ q`, `1 ≤ H`, `2 ≤ d`, `200 (q² + 1) H log d ≤ d`. The seed bound
(`TreeDesignSeed`, proved elsewhere) says: a seed at a site `z` of height `k ≥ 1` establishes `z` in its own chain
within `treeBudget q d H k` own gates with probability at least `3/5`. Under it, this file applies
`IsDaryTree.fillChain_annVoter_two_fifths` with explicit parameters and the restart theorem
`strongDesignRandomEdgeFill`.

Parameters (with `E = 2 (n - 1)`, `V = treeV (treeD q d) (10 d) (106 (H + 2))`, `L = log (100 n)`):
`ℓ = treeBudget q d H`, `δ = 1/(100 H)`, `ρ₀ = d/(n - 1)`, `M = ⌈treeClock H (treeUnit q d H H + 1) (2 n)⌉`,
`t = 5 (n - 1)`, `N = ⌈12 D (9 + log H)⌉`, `R = ⌈20 L⌉`, `A = ⌈10/3 (n - 1) L⌉`, `W = (H + 2) E + M`.

## Main results (namespace `StrongDesign`)

* `annVoter_pow_univ_treeDesign_mono`: `P^a(V, univ) ≤ P^b(V, univ)` for `a ≤ b` (`univ` is absorbing).
* `IsDaryTree.treeDesign_steps_le`: the number of steps of the fill chain is at most `treeTau q n d H`.
* `IsDaryTree.treeDesign_fill` (**F1**): under the seed bound, `2/5 ≤ (annVoter q (treeW root par) ^ τ) {x} univ`
  for every `τ ≥ treeTau q n d H`.
* `IsDaryTree.treeDesign_strong` (**F2**): under the seed bound, `(treeTau + 1) (5/2 log(n/ε) + 1) ≤ T` gates give
  advantage `≤ ε`.
* `IsDaryTree.treeDesign_tau_le` (**F3**): `treeTau q n d H ≤ 100 n H log(100 n) · 106 (H + 2) d
  exp (13 √(log D · H · log (2 + H / log D)))`.
* `TreeDesignSeed`, `treeVoterFill_of_treeDesignSeed : TreeDesignSeed → TreeVoterFill`,
  `strongDesignTree_of_treeDesignSeed : TreeDesignSeed → StrongDesignTree`.
-/

open Finset

noncomputable section

namespace StrongDesign

/-! ## Monotonicity in time -/

/-- `univ` is absorbing: `∑_D P^b(univ, D) F(D) = F(univ)`. -/
theorem annVoter_pow_univ_treeDesign_sum {n q : ℕ} {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) (b : ℕ)
    (F : Finset (Fin n) → ℝ) : ∑ D, (annVoter q w ^ b) Finset.univ D * F D = F Finset.univ := by
  induction b generalizing F with
  | zero => simp [Matrix.one_apply]
  | succ b ih =>
    rw [show b + 1 = 1 + b by omega, annVoter_pow_add_apply_sum, pow_one, annVoter_apply_sum_step]
    have hs : ∀ (e : Edge n) (β : Bool), Coins.step (Finset.univ : Finset (Fin n)) e β = Finset.univ :=
      fun e β => Coins.step_of_not_conflict (by simp [IsConflict]) β
    simp only [hs, ih]
    calc ∑ e, w e * (coefP q * F Finset.univ + (1 - coefP q) * F Finset.univ)
        = ∑ e, w e * F Finset.univ := Finset.sum_congr rfl fun e _ => by ring
      _ = F Finset.univ := by rw [← Finset.sum_mul, hw1, one_mul]

/-- The probability of `univ` is nondecreasing in time. -/
theorem annVoter_pow_univ_treeDesign_mono {n q : ℕ} {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {a b : ℕ} (hab : a ≤ b) (V : Finset (Fin n)) :
    (annVoter q w ^ a) V Finset.univ ≤ (annVoter q w ^ b) V Finset.univ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hab
  have key := annVoter_pow_add_apply_sum q w a s V (fun D => if D = Finset.univ then (1 : ℝ) else 0)
  have h1 := annVoter_pow_univ_treeDesign_sum (q := q) hw1 s (fun D => if D = Finset.univ then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at key h1
  rw [key]
  calc (annVoter q w ^ a) V Finset.univ
      = (annVoter q w ^ a) V Finset.univ * (annVoter q w ^ s) Finset.univ Finset.univ := by rw [h1, mul_one]
    _ ≤ ∑ D', (annVoter q w ^ a) V D' * (annVoter q w ^ s) D' Finset.univ :=
        Finset.single_le_sum (f := fun D' => (annVoter q w ^ a) V D' * (annVoter q w ^ s) D' Finset.univ)
          (fun D' _ => mul_nonneg (annVoter_pow_nonneg hw a V D') (annVoter_pow_nonneg hw s D' _))
          (Finset.mem_univ _)

/-! ## Parameters -/

/-- The step count `M = ⌈treeClock H (treeUnit q d H H + 1) (2 n)⌉`. -/
def treeDesignM (q n d H : ℕ) : ℕ := ⌈treeClock H * (treeUnit q d H H + 1) * (2 * (n : ℝ))⌉₊

/-- The seed window `N = ⌈12 D (9 + log H)⌉`. -/
def treeDesignN (q d H : ℕ) : ℕ := ⌈12 * treeD q d * (9 + Real.log H)⌉₊

/-- The number of completion rounds `R = ⌈20 log (100 n)⌉`. -/
def treeDesignR (n : ℕ) : ℕ := ⌈20 * Real.log (100 * n)⌉₊

/-- The absorption time `A = ⌈10/3 (n - 1) log (100 n)⌉`. -/
def treeDesignA (n : ℕ) : ℕ := ⌈10 / 3 * ((n : ℝ) - 1) * Real.log (100 * n)⌉₊

theorem treeDesignM_ge (q n d H : ℕ) :
    treeClock H * (treeUnit q d H H + 1) * (2 * (n : ℝ)) ≤ treeDesignM q n d H := by
  unfold treeDesignM; exact Nat.le_ceil _

theorem treeDesignM_le {q d H : ℕ} (hS : TreeBigSize q d H) (n : ℕ) :
    (treeDesignM q n d H : ℝ) ≤ treeClock H * (treeUnit q d H H + 1) * (2 * (n : ℝ)) + 1 := by
  have h1 := treeDesign_one_le_clock hS.hH
  have h2 := treeDesign_unit_nonneg hS H
  unfold treeDesignM
  exact (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))).le

theorem treeDesignN_ge (q d H : ℕ) : 12 * treeD q d * (9 + Real.log H) ≤ treeDesignN q d H := by
  unfold treeDesignN; exact Nat.le_ceil _

theorem treeDesignN_le (q d : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    (treeDesignN q d H : ℝ) ≤ 12 * treeD q d * (9 + Real.log H) + 1 := by
  have hD : 0 ≤ treeD q d := by unfold treeD; positivity
  have hl : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hH)
  unfold treeDesignN
  exact (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) hD) (by linarith))).le

theorem treeDesignR_ge (n : ℕ) : 20 * Real.log (100 * n) ≤ treeDesignR n := by
  unfold treeDesignR; exact Nat.le_ceil _

theorem treeDesignR_le {n : ℕ} (hL : 0 ≤ Real.log (100 * n)) :
    (treeDesignR n : ℝ) ≤ 20 * Real.log (100 * n) + 1 := by
  unfold treeDesignR
  exact (Nat.ceil_lt_add_one (by linarith)).le

theorem treeDesignA_ge (n : ℕ) : 10 / 3 * ((n : ℝ) - 1) * Real.log (100 * n) ≤ treeDesignA n := by
  unfold treeDesignA; exact Nat.le_ceil _

theorem treeDesignA_le {n : ℕ} (hn : 1 ≤ n) (hL : 0 ≤ Real.log (100 * n)) :
    (treeDesignA n : ℝ) ≤ 10 / 3 * ((n : ℝ) - 1) * Real.log (100 * n) + 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold treeDesignA
  exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith) hL)).le

/-- The seed bound at budget `treeBudget`, for every tree satisfying the size condition. -/
def TreeDesignSeed : Prop :=
  ∀ (n q d H : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ),
    IsDaryTree d H root par ht → 2 ≤ q → 1 ≤ H → 2 ≤ d →
    200 * ((q : ℝ) ^ 2 + 1) * H * Real.log d ≤ d →
    ∀ z, 1 ≤ ht z → (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par z) (treeBudget q d H (ht z))
      {γ | estBy root par d (ht z) z (pathOf root par z γ {z}) (treeBudget q d H (ht z))}

variable {n q d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

namespace IsDaryTree

theorem treeDesign_n_ge (T : IsDaryTree d H root par ht) (hS : TreeBigSize q d H) : 9001 ≤ n := by
  have h1 := T.treeBig_pow_lt_card hS.hH
  have h2 : d ≤ d ^ H := Nat.le_self_pow (by have := hS.hH; omega) d
  have h3 := hS.nine_thousand_le
  omega

theorem treeDesign_card_root_real (T : IsDaryTree d H root par ht) (hn : 1 ≤ n) :
    ((#(ownEdges root par root) : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
  rw [T.treeBig_card_ownEdges_root]
  push_cast [Nat.cast_sub hn]; ring

/-- The conditions of one seed: `ℓ ≤ M`, `ℓ ≤ (1 - δ) (E_c / E) M` and `ρ₀ ≤ E_c / E`. -/
theorem treeDesign_seed_cond (T : IsDaryTree d H root par ht) (hS : TreeBigSize q d H) {c : Fin n}
    (hc : 1 ≤ ht c) :
    treeBudget q d H (ht c) ≤ treeDesignM q n d H ∧
    (treeBudget q d H (ht c) : ℝ) ≤
      (1 - 1 / (100 * (H : ℝ))) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) *
        treeDesignM q n d H ∧
    (d : ℝ) / ((n : ℝ) - 1) ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par root) := by
  have hn9 := T.treeDesign_n_ge hS
  have hn' : (9001 : ℝ) ≤ n := by exact_mod_cast hn9
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hS.hH
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hE := T.treeDesign_card_root_real (by omega : 1 ≤ n)
  have hnsum : (n : ℝ) = ∑ i ∈ range (H + 1), (d : ℝ) ^ i := by exact_mod_cast T.card_eq
  have hcH := T.ht_le c
  have hsn : ∑ i ∈ range (ht c + 1), (d : ℝ) ^ i ≤ n := by
    rw [hnsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by intro i hi; simp only [Finset.mem_range] at hi ⊢; omega)
      (fun _ _ _ => by positivity)
  have hs1 : (d : ℝ) ^ 0 ≤ ∑ i ∈ range (ht c + 1), (d : ℝ) ^ i :=
    Finset.single_le_sum (f := fun i => (d : ℝ) ^ i) (fun i _ => by positivity)
      (Finset.mem_range.2 (by omega))
  have hsd : (d : ℝ) ^ 1 ≤ ∑ i ∈ range (ht c + 1), (d : ℝ) ^ i :=
    Finset.single_le_sum (f := fun i => (d : ℝ) ^ i) (fun i _ => by positivity)
      (Finset.mem_range.2 (by omega))
  rw [pow_zero] at hs1
  rw [pow_one] at hsd
  -- the two facts that depend on whether `c` is the root
  have hcases : (2 * ∑ i ∈ range (ht c + 1), (d : ℝ) ^ i) * (#(ownEdges root par root) : ℝ) ≤
      (#(ownEdges root par c) : ℝ) * (2 * n) ∧ 2 * (d : ℝ) ≤ #(ownEdges root par c) := by
    by_cases hcr : c = root
    · subst hcr
      rw [T.ht_root, ← hnsum, hE]
      refine ⟨le_of_eq (by ring), ?_⟩
      have h1 := T.treeBig_pow_le_card_sub hS.hH
      have h2 : d ≤ d ^ H := Nat.le_self_pow (by have := hS.hH; omega) d
      have h3 : (d : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2.trans h1
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at h3
      push_cast at h3
      linarith
    · have hEc : ((#(ownEdges root par c) : ℕ) : ℝ) = 2 * ∑ i ∈ range (ht c + 1), (d : ℝ) ^ i := by
        rw [T.treeBig_card_ownEdges hcr]; push_cast; ring
      rw [hEc, hE]
      constructor
      · have h0 : 0 ≤ 2 * ∑ i ∈ range (ht c + 1), (d : ℝ) ^ i := by linarith
        have := mul_le_mul_of_nonneg_left (by linarith : 2 * ((n : ℝ) - 1) ≤ 2 * n) h0
        linarith
      · linarith
  obtain ⟨hsE, hEc2⟩ := hcases
  have hu0 := treeDesign_unit_nonneg hS H
  have hℓ : (treeBudget q d H (ht c) : ℝ) ≤
      treeUnit q d H H * (2 * ∑ i ∈ range (ht c + 1), (d : ℝ) ^ i) + 1 := by
    have h1 := (Nat.ceil_lt_add_one (mul_nonneg (treeDesign_unit_nonneg hS (ht c))
      (by linarith : (0 : ℝ) ≤ 2 * ∑ i ∈ range (ht c + 1), (d : ℝ) ^ i))).le
    have h2 := mul_le_mul_of_nonneg_right (treeDesign_unit_le_unit hS hcH)
      (by linarith : (0 : ℝ) ≤ 2 * ∑ i ∈ range (ht c + 1), (d : ℝ) ^ i)
    unfold treeBudget
    linarith
  have hEpos : (0 : ℝ) < #(ownEdges root par root) := by rw [hE]; linarith
  have hδ : 1 / (100 * (H : ℝ)) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨h1, h2⟩ := treeDesign_seed_arith (ℓ := (treeBudget q d H (ht c) : ℝ)) (n := (n : ℝ))
    (M := (treeDesignM q n d H : ℝ)) hℓ hu0 (by linarith) (by linarith) hsE hEpos (Nat.cast_nonneg _)
    (by linarith) (treeDesign_one_le_clock_delta hS.hH) (treeDesign_one_le_clock hS.hH) (treeDesignM_ge q n d H)
  refine ⟨by exact_mod_cast h1, h2, ?_⟩
  rw [hE, div_le_div_iff₀ (by linarith) (by linarith)]
  have := mul_le_mul_of_nonneg_right hEc2 (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)
  linarith

/-- `d² ≤ ρ₀ M`, hence `d exp (-(δ² ρ₀ M / 2)) ≤ 1/(1000 H)`. -/
theorem treeDesign_exp_rho (T : IsDaryTree d H root par ht) (hS : TreeBigSize q d H) :
    (d : ℝ) * Real.exp (-((1 / (100 * (H : ℝ))) ^ 2 * ((d : ℝ) / ((n : ℝ) - 1)) * treeDesignM q n d H / 2)) ≤
      1 / (1000 * H) := by
  have hn9 := T.treeDesign_n_ge hS
  have hn' : (9001 : ℝ) ≤ n := by exact_mod_cast hn9
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hV := treeDesign_V_nonneg hS H
  have hVu := treeDesign_le_unit hS
  have hc1 := treeDesign_one_le_clock hS.hH
  have hM := treeDesignM_ge q n d H
  have h1 : treeV (treeD q d) (10 * d) (106 * (H + 2)) H * (2 * ((n : ℝ) - 1)) ≤
      treeClock H * (treeUnit q d H H + 1) * (2 * n) := by
    calc treeV (treeD q d) (10 * d) (106 * (H + 2)) H * (2 * ((n : ℝ) - 1))
        ≤ (treeUnit q d H H + 1) * (2 * n) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      _ ≤ treeClock H * ((treeUnit q d H H + 1) * (2 * n)) :=
          le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) hc1
      _ = treeClock H * (treeUnit q d H H + 1) * (2 * n) := by ring
  have hρ0 : 0 ≤ (d : ℝ) / ((n : ℝ) - 1) := div_nonneg hd0 (by linarith)
  have h2 : (d : ℝ) / ((n : ℝ) - 1) * (treeV (treeD q d) (10 * d) (106 * (H + 2)) H * (2 * ((n : ℝ) - 1))) =
      2 * d * treeV (treeD q d) (10 * d) (106 * (H + 2)) H := by
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    rw [div_mul_eq_mul_div, div_eq_iff hn1]; ring
  have hx : (d : ℝ) ^ 2 ≤ (d : ℝ) / ((n : ℝ) - 1) * treeDesignM q n d H := by
    have h3 := mul_le_mul_of_nonneg_left (h1.trans hM) hρ0
    rw [h2] at h3
    nlinarith [mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ 2 * treeV (treeD q d) (10 * d) (106 * (H + 2)) H by
      linarith) hd0]
  have := hS.treeBig_mul_exp_delta hx
  rwa [← mul_assoc] at this

/-- The exponential condition of one seed. -/
theorem treeDesign_exp_cond (T : IsDaryTree d H root par ht) (hS : TreeBigSize q d H) {r : ℝ}
    (hr : (d : ℝ) / ((n : ℝ) - 1) ≤ r) :
    Real.exp (-((1 / (100 * (H : ℝ))) ^ 2 * r * treeDesignM q n d H / 2)) ≤ 1 / 100 := by
  have h := T.treeDesign_exp_rho hS
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hS.hH
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by have := hS.hd; omega : 1 ≤ d)
  have hle : Real.exp (-((1 / (100 * (H : ℝ))) ^ 2 * r * treeDesignM q n d H / 2)) ≤
      Real.exp (-((1 / (100 * (H : ℝ))) ^ 2 * ((d : ℝ) / ((n : ℝ) - 1)) * treeDesignM q n d H / 2)) := by
    apply Real.exp_le_exp.2
    have h0 : 0 ≤ (1 / (100 * (H : ℝ))) ^ 2 * (treeDesignM q n d H : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hr h0
    linarith
  have hpos := Real.exp_pos (-((1 / (100 * (H : ℝ))) ^ 2 * ((d : ℝ) / ((n : ℝ) - 1)) * treeDesignM q n d H / 2))
  have h3 : 1 / (1000 * (H : ℝ)) ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hd1 hpos.le]

/-- **Step count.** The number of steps of the fill chain is at most `treeTau q n d H`. -/
theorem treeDesign_steps_le (T : IsDaryTree d H root par ht) (hS : TreeBigSize q d H) :
    (((5 * (n - 1) + treeDesignM q n d H +
        H * (treeDesignN q d H * ((H + 1) * #(ownEdges root par root)) + treeDesignM q n d H) +
        H * treeDesignR n * ((H + 2) * #(ownEdges root par root) + treeDesignM q n d H) +
        treeDesignA n : ℕ)) : ℝ) ≤ treeTau q n d H := by
  have hH := hS.hH
  have hn9 := T.treeDesign_n_ge hS
  have hn' : (9001 : ℝ) ≤ n := by exact_mod_cast hn9
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hLg := treeDesign_log_ge hn9
  have hV10 := treeDesign_V_nonneg hS H
  have hdH : 9000 * (H : ℝ) ≤ d := hS.nine_thousand_mul_le
  have hd9 : (9000 : ℝ) ≤ d := by exact_mod_cast hS.nine_thousand_le
  have hD2 := hS.treeBig_two_le_treeD
  have hDd := hS.treeBig_treeD_le
  -- M
  have hM : (treeDesignM q n d H : ℝ) ≤ 53 / 25 * treeV (treeD q d) (10 * d) (106 * (H + 2)) H * ((n : ℝ) - 1) :=
    treeDesign_M_le (treeDesign_clock_le hH)
      (treeDesign_unit_nonneg hS H) (treeDesign_unit_le hS) (by linarith) (by linarith) (by linarith)
      (by linarith) (treeDesignM_le hS n)
  -- N
  have hlH : Real.log H ≤ Real.log (100 * n) := Real.log_le_log (by linarith) (by
    have : (H : ℝ) ≤ d := by exact_mod_cast hS.H_le
    have : (d : ℝ) ≤ n := by
      have h1 := T.treeBig_pow_lt_card hH
      have h2 : d ≤ d ^ H := Nat.le_self_pow (by omega) d
      exact_mod_cast (by omega : d ≤ n)
    linarith)
  have hNc := treeDesignN_le q d hH
  have hN : (treeDesignN q d H : ℝ) * (H + 1) ≤
      2 * Real.log (100 * n) * treeV (treeD q d) (10 * d) (106 * (H + 2)) H := by
    rcases Nat.lt_or_ge H 2 with hH2 | hH2
    · have hH1 : H = 1 := by omega
      subst hH1
      simp only [Nat.cast_one, Real.log_one] at hNc hV10 ⊢
      exact treeDesign_N_le_one hDd (by linarith) hLg hNc hV10
    · have hVa := treeDesign_le_treeV (D := treeD q d) (b := 10 * d) (a := 106 * (H + 2)) (by linarith)
        (by positivity) (by positivity) hH2
      exact treeDesign_N_le (by linarith) hHr hLg hlH hNc hVa
  -- R, A
  have hR : (treeDesignR n : ℝ) ≤ 201 / 10 * Real.log (100 * n) := by
    have := treeDesignR_le (n := n) (by linarith); linarith
  have hA := treeDesignA_le (by omega : 1 ≤ n) (by linarith)
  have hW := treeDesign_W_le hHr (by linarith) (by linarith) hM
  rw [T.treeBig_card_ownEdges_root]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
  unfold treeTau
  exact treeDesign_sum_le (t := 5 * ((n : ℝ) - 1)) (m := (n : ℝ) - 1)
    (W := ((H : ℝ) + 2) * (2 * ((n : ℝ) - 1)) + treeDesignM q n d H) hHr hLg (by linarith) (by linarith)
    (by linarith) le_rfl hM hN hR (add_nonneg (mul_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg _))
    hW hA

/-- `L / E ≤ d^(20 H)` for `L ≤ treeTau q n d H`. -/
theorem treeDesign_ratio_le (T : IsDaryTree d H root par ht) (hS : TreeBigSize q d H) {L : ℝ}
    (hL : L ≤ treeTau q n d H) : L / #(ownEdges root par root) ≤ (d : ℝ) ^ (20 * H) := by
  have hH := hS.hH
  have hn9 := T.treeDesign_n_ge hS
  have hn' : (9001 : ℝ) ≤ n := by exact_mod_cast hn9
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hE := T.treeDesign_card_root_real (by omega : 1 ≤ n)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by have := hS.hd; omega : 1 ≤ d)
  have hLg := treeDesign_log_ge hn9
  have hLgd : Real.log (100 * n) ≤ d := by
    have h1 := T.treeBig_log_le hS
    have h2 := hS.thousand
    have h3 : 0 ≤ (H : ℝ) * Real.log d := mul_nonneg (by linarith) hS.log_nonneg
    nlinarith
  have hVd := hS.treeBig_V_le_pow8
  have hV10 := treeDesign_V_nonneg hS H
  have h100 : 100 * (H : ℝ) ≤ d := by linarith [hS.nine_thousand_mul_le]
  have hprod : 100 * (H : ℝ) * Real.log (100 * n) * treeV (treeD q d) (10 * d) (106 * (H + 2)) H ≤
      (d : ℝ) ^ (20 * H) := by
    calc 100 * (H : ℝ) * Real.log (100 * n) * treeV (treeD q d) (10 * d) (106 * (H + 2)) H
        ≤ (d : ℝ) * d * (d : ℝ) ^ (8 * H) :=
          mul_le_mul (mul_le_mul h100 hLgd (by linarith) (by linarith)) hVd (by linarith) (by positivity)
      _ = (d : ℝ) ^ (8 * H + 2) := by ring
      _ ≤ (d : ℝ) ^ (20 * H) := pow_le_pow_right₀ hd1 (by omega)
  have hEpos : (0 : ℝ) < #(ownEdges root par root) := by rw [hE]; linarith
  rw [div_le_iff₀ hEpos, hE]
  unfold treeTau at hL
  have h1 : 100 * (n : ℝ) * H * Real.log (100 * n) * treeV (treeD q d) (10 * d) (106 * (H + 2)) H =
      n * (100 * (H : ℝ) * Real.log (100 * n) * treeV (treeD q d) (10 * d) (106 * (H + 2)) H) := by ring
  have h2 := mul_le_mul_of_nonneg_left hprod (by linarith : (0 : ℝ) ≤ n)
  have h3 : (0 : ℝ) ≤ (d : ℝ) ^ (20 * H) := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ 2 * ((n : ℝ) - 1) by linarith) h3
  nlinarith

/-- **F1 (fill).** Under the seed bound at budget `treeBudget`, the annealed voter chain from any single site has
reached `univ` after `τ ≥ treeTau q n d H` gates with probability at least `2/5`. -/
theorem treeDesign_fill (T : IsDaryTree d H root par ht) (hq : 2 ≤ q) (hH : 1 ≤ H) (hd : 2 ≤ d)
    (hbig : 200 * ((q : ℝ) ^ 2 + 1) * H * Real.log d ≤ d)
    (hSeed : ∀ z, 1 ≤ ht z → (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par z) (treeBudget q d H (ht z))
      {γ | estBy root par d (ht z) z (pathOf root par z γ {z}) (treeBudget q d H (ht z))})
    (τ : ℕ) (hτ : treeTau q n d H ≤ τ) (x : Fin n) :
    (2 / 5 : ℝ) ≤ (annVoter q (treeW root par) ^ τ) {x} Finset.univ := by
  have hS : TreeBigSize q d H := ⟨hq, hH, hd, hbig⟩
  have hn9 := T.treeDesign_n_ge hS
  have hn2 : 2 ≤ n := by omega
  have hn' : (9001 : ℝ) ≤ n := by exact_mod_cast hn9
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hE := T.treeDesign_card_root_real (by omega : 1 ≤ n)
  have hEpos : (0 : ℝ) < #(ownEdges root par root) := by rw [hE]; linarith
  have hL := T.treeDesign_steps_le hS
  -- the activity condition
  have hK : ((H : ℝ) + 2) * (2 * ((n : ℝ) - 1)) ≤ (d : ℝ) ^ (100 * H) := by
    have hn := T.treeBig_card_le_real hd
    have h12 : 12 * (H : ℝ) ≤ d := by linarith [hS.nine_thousand_mul_le]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have hdp : (0 : ℝ) ≤ (d : ℝ) ^ H := by positivity
    calc ((H : ℝ) + 2) * (2 * ((n : ℝ) - 1)) ≤ (3 * H) * (2 * (2 * (d : ℝ) ^ H)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      _ = 12 * (H : ℝ) * (d : ℝ) ^ H := by ring
      _ ≤ d * (d : ℝ) ^ H := mul_le_mul_of_nonneg_right h12 hdp
      _ = (d : ℝ) ^ (H + 1) := by ring
      _ ≤ (d : ℝ) ^ (100 * H) := pow_le_pow_right₀ hd1 (by omega)
  have hB : ActBig n d ((H + 2) * #(ownEdges root par root)) := by
    apply T.treeBig_actBig hS
    rw [T.treeBig_card_ownEdges_root]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    linarith
  -- the seeds
  have hseed : ∀ c, 1 ≤ ht c →
      3 / 5 ≤ Rqc.wordProb (ownW q root par c) (treeBudget q d H (ht c))
          {γ' | estBy root par d (ht c) c (pathOf root par c γ' {c}) (treeBudget q d H (ht c))} ∧
        treeBudget q d H (ht c) ≤ treeDesignM q n d H ∧
        (treeBudget q d H (ht c) : ℝ) ≤ (1 - 1 / (100 * (H : ℝ))) *
          ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) * treeDesignM q n d H ∧
        (d : ℝ) / ((n : ℝ) - 1) ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par root) ∧
        Real.exp (-((1 / (100 * (H : ℝ))) ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) *
          treeDesignM q n d H / 2)) ≤ 1 / 100 := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ := T.treeDesign_seed_cond hS hc
    exact ⟨hSeed c hc, h1, h2, h3, T.treeDesign_exp_cond hS h3⟩
  -- the error terms
  have hη : (H : ℝ) * (50 * (1 - 9 / 100 * seedSigma q d) ^ treeDesignN q d H +
      Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
      d * Real.exp (-((1 / (100 * (H : ℝ))) ^ 2 * ((d : ℝ) / ((n : ℝ) - 1)) * treeDesignM q n d H / 2))) ≤
      3 / 100 := by
    have h1 := treeBig_seed_pow_log q d hq hH (treeDesignN_ge q d H)
    have h2 := hS.treeBig_exp_hoeff
    have h3 := T.treeDesign_exp_rho hS
    have hH0 : (H : ℝ) ≠ 0 := by linarith
    calc (H : ℝ) * (50 * (1 - 9 / 100 * seedSigma q d) ^ treeDesignN q d H +
          Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
          d * Real.exp (-((1 / (100 * (H : ℝ))) ^ 2 * ((d : ℝ) / ((n : ℝ) - 1)) * treeDesignM q n d H / 2)))
        ≤ (H : ℝ) * (1 / (100 * H) + 1 / (1000 * H) + 1 / (1000 * H)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 3 / 250 := by field_simp; ring
      _ ≤ 3 / 100 := by norm_num
  -- persistence: the number of steps divided by `E` is at most `d^(20 H)`
  generalize hLdef : (5 * (n - 1) + treeDesignM q n d H +
        H * (treeDesignN q d H * ((H + 1) * #(ownEdges root par root)) + treeDesignM q n d H) +
        H * treeDesignR n * ((H + 2) * #(ownEdges root par root) + treeDesignM q n d H) +
        treeDesignA n : ℕ) = L at hL
  have hP : (#(starsOf par ht root) : ℝ) *
      (1 / 2 ^ (d / 20) + 2 * (1 - coefP q) * (L : ℝ) / (#(ownEdges root par root) * 2 ^ (d / 2 + 1))) ≤
      1 / 200 := by
    have hu0 : (0 : ℝ) ≤ (L : ℝ) / #(ownEdges root par root) := by positivity
    have hw := T.treeBig_window hS hu0 (T.treeDesign_ratio_le hS hL)
    have hst : (#(starsOf par ht root) : ℝ) ≤ n := by
      have := Finset.card_le_univ (starsOf par ht root)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hp0 := Coins.one_sub_coefP_nonneg q
    have hp1 : 1 - coefP q ≤ 1 := by linarith [Coins.coefP_nonneg q]
    have hterm := treeDesign_window_term (d / 2) hEpos hp1 (Nat.cast_nonneg L)
    have hpos : (0 : ℝ) ≤ 1 / 2 ^ (d / 20) +
        2 * (1 - coefP q) * (L : ℝ) / (#(ownEdges root par root) * 2 ^ (d / 2 + 1)) :=
      add_nonneg (by positivity)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp0) (Nat.cast_nonneg L)) (by positivity))
    calc _ ≤ (n : ℝ) * (1 / 2 ^ (d / 20) + (L : ℝ) / #(ownEdges root par root) / 2 ^ (d / 2)) :=
          mul_le_mul hst (by linarith) hpos (by linarith)
      _ ≤ 1 / 1000 := hw
      _ ≤ 1 / 200 := by norm_num
  have hR : (n : ℝ) * (19 / 20 : ℝ) ^ treeDesignR n ≤ 1 / 100 :=
    treeBig_geom_pow (by omega) (treeDesignR_ge n)
  have hA : (n : ℝ) * absorbRho q n ^ treeDesignA n ≤ 1 / 100 :=
    treeBig_absorb_pow q hq hn2 (treeDesignA_ge n)
  have htt : (1 - 1 / ((n : ℝ) - 1)) ^ (5 * (n - 1)) ≤ 1 / 100 :=
    treeBig_compl_pow hn2 (by push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; linarith)
  have hfill := T.fillChain_annVoter_two_fifths hn2 hq hH (ℓ := treeBudget q d H) (t := 5 * (n - 1))
    (M := treeDesignM q n d H) (N := treeDesignN q d H) (R := treeDesignR n)
    (W := (H + 2) * #(ownEdges root par root) + treeDesignM q n d H) (A := treeDesignA n)
    (δ := 1 / (100 * (H : ℝ))) (ρ₀ := (d : ℝ) / ((n : ℝ) - 1)) hB hS.treeBig_exp_le (by positivity)
    (by rw [div_le_one (by linarith)]; linarith) hseed htt le_rfl rfl hLdef.symm hη hP hR hA x
  have hLτ : L ≤ τ := Nat.cast_le.mp (hL.trans hτ)
  exact hfill.trans (annVoter_pow_univ_treeDesign_mono treeW_nonneg (T.sum_treeW hn2) hLτ {x})

/-- `612 n ≤ treeTau q n d H`. -/
theorem treeDesign_tau_ge (T : IsDaryTree d H root par ht) (hS : TreeBigSize q d H) :
    612 * (n : ℝ) ≤ treeTau q n d H := by
  have hn9 := T.treeDesign_n_ge hS
  have hn' : (9001 : ℝ) ≤ n := by exact_mod_cast hn9
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hS.hH
  have hLg := treeDesign_log_ge hn9
  have hV10 := treeDesign_V_nonneg hS H
  have hd9 : (9000 : ℝ) ≤ d := by exact_mod_cast hS.nine_thousand_le
  unfold treeTau
  have h1 : 13 ≤ (H : ℝ) * Real.log (100 * n) := by nlinarith
  have h2 : 13 * 90000 ≤ (H : ℝ) * Real.log (100 * n) * treeV (treeD q d) (10 * d) (106 * (H + 2)) H :=
    mul_le_mul h1 (by linarith) (by norm_num) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 100 * n)
  nlinarith

/-- **F2 (design).** Under the seed bound, `(treeTau q n d H + 1) (5/2 log(n/ε) + 1) ≤ T` gates give advantage at
most `ε` for every two-query experiment. -/
theorem treeDesign_strong [NeZero q] (T : IsDaryTree d H root par ht) (hq : 2 ≤ q) (hH : 1 ≤ H) (hd : 2 ≤ d)
    (hbig : 200 * ((q : ℝ) ^ 2 + 1) * H * Real.log d ≤ d)
    (hSeed : ∀ z, 1 ≤ ht z → (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par z) (treeBudget q d H (ht z))
      {γ | estBy root par d (ht z) z (pathOf root par z γ {z}) (treeBudget q d H (ht z))})
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {T' : ℕ}
    (hT' : (treeTau q n d H + 1) * (5 / 2 * Real.log (n / ε) + 1) ≤ T')
    (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    annAdvantage (q := q) (treeW root par) T' Q₁ Q₂ x ≤ ε := by
  have hS : TreeBigSize q d H := ⟨hq, hH, hd, hbig⟩
  have hn9 := T.treeDesign_n_ge hS
  have hn2 : 2 ≤ n := by omega
  have hn' : (9001 : ℝ) ≤ n := by exact_mod_cast hn9
  have hτ0 := T.treeDesign_tau_ge hS
  have hτpos : 0 < treeTau q n d H := by linarith
  have hℓ0 : 0 ≤ Real.log (n / ε) :=
    Real.log_nonneg ((one_le_div hε).2 (by linarith))
  have hτc : (⌈treeTau q n d H⌉₊ : ℝ) ≤ treeTau q n d H + 1 := (Nat.ceil_lt_add_one hτpos.le).le
  refine strongDesignRandomEdgeFill n q (treeW root par) (1 / ((n : ℝ) - 1)) (2 / 5) ε ⌈treeTau q n d H⌉₊
    hq hn2 treeW_nonneg (T.sum_treeW hn2) (by apply div_pos one_pos; linarith)
    (fun A hA => T.le_cutW_treeW hA) (by norm_num) (by norm_num) (Nat.ceil_pos.2 hτpos)
    (fun y => T.treeDesign_fill hq hH hd hbig hSeed _ (Nat.le_ceil _) y) hε hε1 T' ?_ ?_ Q₁ Q₂ α x
  · have e : Real.log (n / ε) / (2 / 5) + 1 = 5 / 2 * Real.log (n / ε) + 1 := by ring
    rw [e]
    exact (mul_le_mul_of_nonneg_right hτc (by linarith)).trans hT'
  · unfold randSameTimeCut
    rw [div_div_eq_mul_div, div_one]
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hX0 : 0 ≤ ((q : ℝ) + 1) / ((q : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    have hX3 : ((q : ℝ) + 1) / ((q : ℝ) - 1) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hX9 : (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 ≤ 9 := by nlinarith
    have hlog : Real.log (35 * n / ε) = Real.log 35 + Real.log (n / ε) := by
      rw [mul_div_assoc, Real.log_mul (by norm_num) (div_pos (by linarith) hε).ne']
    have h35 : Real.log 35 ≤ 34 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 35); linarith
    have h35' : 0 ≤ Real.log 35 := Real.log_nonneg (by norm_num)
    rw [hlog]
    have hY0 : 0 ≤ (Real.log 35 + Real.log (n / ε)) * ((n : ℝ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have h1 : 2 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 * (Real.log 35 + Real.log (n / ε)) * ((n : ℝ) - 1) ≤
        18 * ((34 + Real.log (n / ε)) * ((n : ℝ) - 1)) := by
      have h2 : (Real.log 35 + Real.log (n / ε)) * ((n : ℝ) - 1) ≤ (34 + Real.log (n / ε)) * ((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h3 := mul_le_mul_of_nonneg_right hX9 hY0
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right hτ0 (by linarith : (0 : ℝ) ≤ 5 / 2 * Real.log (n / ε) + 1)
    have h5 : 0 ≤ (n : ℝ) * Real.log (n / ε) := mul_nonneg (by linarith) hℓ0
    have h6 : treeTau q n d H * (5 / 2 * Real.log (n / ε) + 1) ≤
        (treeTau q n d H + 1) * (5 / 2 * Real.log (n / ε) + 1) := by nlinarith
    nlinarith

end IsDaryTree

/-- **F3 (closed form).** `treeTau q n d H ≤ 100 n H log(100 n) · 106 (H + 2) d exp (13 √(log D · H ·
log (2 + H / log D)))`. -/
theorem treeDesign_tau_le (hS : TreeBigSize q d H) :
    treeTau q n d H ≤ 100 * n * H * Real.log (100 * n) * (106 * (H + 2) * d *
      Real.exp (13 * Real.sqrt (Real.log (treeD q d) * H * Real.log (2 + H / Real.log (treeD q d))))) := by
  unfold treeTau
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log (100 * n) := Real.log_nonneg (by linarith)
  exact mul_le_mul_of_nonneg_left hS.treeBig_V_le_exp13 (by positivity)

/-- **F1, final form.** The seed bound implies `TreeVoterFill`. -/
theorem treeVoterFill_of_treeDesignSeed (h : TreeDesignSeed) : TreeVoterFill := by
  intro n q d H root par ht T hq hH hd hbig τ hτ x
  exact T.treeDesign_fill hq hH hd hbig (h n q d H root par ht T hq hH hd hbig) τ hτ x

/-- **F2, final form.** The seed bound implies `StrongDesignTree`. -/
theorem strongDesignTree_of_treeDesignSeed (h : TreeDesignSeed) : StrongDesignTree := by
  intro n q d H _ root par ht T hq hH hd hbig ε hε hε1 T' hT' Q₁ Q₂ α _ _ x
  exact T.treeDesign_strong hq hH hd hbig (h n q d H root par ht T hq hH hd hbig) hε hε1 hT' Q₁ Q₂ α x

end StrongDesign

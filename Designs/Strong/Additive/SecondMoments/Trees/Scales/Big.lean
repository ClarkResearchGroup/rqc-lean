import Designs.Strong.Additive.SecondMoments.Trees.Fill.Absorb
import Designs.Strong.Additive.SecondMoments.Trees.Pulse.Path
import Designs.Strong.Additive.SecondMoments.Trees.Scales.TimeV

/-!
# Numerical consequences of the size condition of the tree headline

The headline `StrongDesignTree` (`Designs/Strong/Additive/SecondMoments/Trees/DesignStatement.lean`) assumes
`2 ≤ q`, `1 ≤ H`, `2 ≤ d` and `200 (q² + 1) H log d ≤ d` (bundled here as `TreeBigSize q d H`). This file derives,
once, the numerical side conditions that the probabilistic lemmas of the tree proof need. Throughout `L = log d`.

## Main results (namespace `StrongDesign`)

* Size of `d`: `TreeBigSize.thousand` (`1000 H L ≤ d`), `TreeBigSize.nine_le_log` (`9 ≤ L`),
  `TreeBigSize.nine_thousand_le` (`9000 ≤ d`), `TreeBigSize.H_le` (`H ≤ d`), `TreeBigSize.H_le_div`.
* Size of the tree: `IsDaryTree.treeBig_pow_lt_card` (`d^H + 1 ≤ n`), `IsDaryTree.treeBig_pow_le_card_sub`,
  `IsDaryTree.treeBig_card_le` (`n ≤ 2 d^H`), `IsDaryTree.treeBig_two_le_card`, `IsDaryTree.treeBig_log_le`
  (`log (100 n) ≤ 2 H L`).
* Own edges: `IsDaryTree.treeBig_card_ownEdges_root`, `IsDaryTree.treeBig_card_ownEdges`,
  `IsDaryTree.treeBig_card_ownEdges_child` (`E_z = d E_c + 2`), `IsDaryTree.treeBig_card_ownEdges_root_child`
  (`E_root = d E_c`), `IsDaryTree.treeBig_card_ownEdges_div` (`1/(d+1) ≤ E_c / E_z ≤ 1/d`).
* `IsDaryTree.treeBig_card_mul_exp` (`n exp (-d/400) ≤ 1/1000`), `TreeBigSize.treeBig_le_two_pow`,
  `IsDaryTree.treeBig_actBig` (`ActBig n d K` for `K ≤ d^(100 H)`).
* `TreeBigSize.treeBig_mul_exp_le` (`m exp (-(1 - p) d / m) ≤ 1/20` for `1 ≤ m ≤ H`), `TreeBigSize.treeBig_exp_le`.
* `TreeBigSize.treeBig_two_le_treeD`, `TreeBigSize.treeBig_treeD_le`, `treeBig_seedSigma_eq` (`σ = 1/D`),
  `treeBig_seed_pow`, `treeBig_seed_pow_log`.
* `TreeBigSize.treeBig_exp_hoeff`, `TreeBigSize.treeBig_mul_exp_sq`, `TreeBigSize.treeBig_mul_exp_delta`.
* The clock factor: `treeBig_clock_pow` (`(1 + 1/(99 H))^k ≤ 51/50` for `k ≤ H`), `treeBig_clock_ge`.
* The time scale `V = treeV D (10 d) (106 (H + 2))`: `TreeBigSize.treeBig_V_mono`, `TreeBigSize.treeBig_V_le_exp13`,
  `TreeBigSize.treeBig_V_le_pow` (`V_H ≤ d^(6H + 2)`), `TreeBigSize.treeBig_V_le_pow8` (`V_H ≤ d^(8H)`).
* `IsDaryTree.treeBig_window` (`n (1/2^(d/20) + u/2^(d/2)) ≤ 1/1000` for `0 ≤ u ≤ d^(20 H)`).
* Absorption and completion: `treeBig_geom_pow`, `treeBig_absorb_pow`, `treeBig_compl_pow`.
-/

open Finset

namespace StrongDesign

/-! ## Numerical constants -/

theorem treeBig_le_log {x : ℝ} (a k : ℕ) (h : (2 : ℝ) ^ a * 2.7182818286 ^ k ≤ x) :
    (a : ℝ) * 0.6931471803 + k ≤ Real.log x := by
  have he := Real.exp_one_lt_d9
  have hl := Real.log_two_gt_d9
  have h1 : (2 : ℝ) ^ a * Real.exp 1 ^ k ≤ x :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos 1).le he.le k) (by positivity)) h
  have hpos : (0 : ℝ) < 2 ^ a * Real.exp 1 ^ k := by positivity
  have h2 := Real.log_le_log hpos h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp] at h2
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  nlinarith [mul_le_mul_of_nonneg_left hl.le ha]

theorem treeBig_exp_nat_ge (k : ℕ) : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k

theorem treeBig_exp_neg_le {c : ℝ} (k : ℕ) (hc : 0 < c) (h : c ≤ 2.7182818283 ^ k) :
    Real.exp (-(k : ℝ)) ≤ 1 / c := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hc (h.trans (treeBig_exp_nat_ge k))

theorem treeBig_exp_neg_log_le {H : ℕ} (hH : 1 ≤ H) {c y : ℝ} (k : ℕ) (hc : 0 < c)
    (h : c ≤ 2.7182818283 ^ k) (hy : Real.log H + k ≤ y) : Real.exp (-y) ≤ 1 / (c * H) := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  calc Real.exp (-y) ≤ Real.exp (-(Real.log H + k)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-(k : ℝ)) * (1 / H) := by
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log H), Real.exp_log hH']; ring
    _ ≤ 1 / c * (1 / H) := mul_le_mul_of_nonneg_right (treeBig_exp_neg_le k hc h) (by positivity)
    _ = 1 / (c * H) := by rw [one_div_mul_one_div]

theorem treeBig_two_exp_le {x : ℝ} (hx : x ≤ -9) : 2 * Real.exp x ≤ 1 / 2000 := by
  have h9 := treeBig_exp_nat_ge 9
  norm_num at h9
  have h1 : Real.exp x * Real.exp 9 ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp x * 8000 ≤ Real.exp x * Real.exp 9 :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
  linarith

theorem treeBig_one_sub_pow_le {x : ℝ} (hx : x ≤ 1) (N : ℕ) : (1 - x) ^ N ≤ Real.exp (-(N * x)) := by
  calc (1 - x) ^ N ≤ Real.exp (-x) ^ N := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) N
    _ = Real.exp (-(N * x)) := by rw [← Real.exp_nat_mul, mul_neg]

theorem treeBig_pow_eq_exp {d : ℕ} (hd : 1 ≤ d) (k : ℕ) : (d : ℝ) ^ k = Real.exp (k * Real.log d) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 (by omega))]

/-- `2 ^ (d / k) ≥ exp ((d - k) / k · 0.6931471803)` (natural division in the exponent). -/
theorem treeBig_exp_le_two_pow (d k : ℕ) (hk : 0 < k) :
    Real.exp (((d : ℝ) - k) / k * 0.6931471803) ≤ (2 : ℝ) ^ (d / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hdm : (d : ℝ) - k ≤ k * ((d / k : ℕ) : ℝ) := by
    have h1 := Nat.div_add_mod d k
    have h2 := Nat.mod_lt d hk
    have h3 : (d : ℝ) = k * ((d / k : ℕ) : ℝ) + ((d % k : ℕ) : ℝ) := by exact_mod_cast h1.symm
    have h4 : ((d % k : ℕ) : ℝ) < k := by exact_mod_cast h2
    linarith
  have hm : ((d : ℝ) - k) / k ≤ ((d / k : ℕ) : ℝ) := by rw [div_le_iff₀ hk']; linarith
  have hl := Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ ((d / k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (2 : ℝ) ^ (d / k) = Real.exp (((d / k : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2]
  apply Real.exp_le_exp.2
  nlinarith [mul_le_mul_of_nonneg_left hl.le hm0]

theorem treeBig_nine_le_log {x : ℝ} (hx : 2 ≤ x) (h : 1000 * Real.log x ≤ x) :
    9 ≤ Real.log x ∧ 9000 ≤ x := by
  have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hl := Real.log_two_gt_d9
  have hx1 : 693 ≤ x := by linarith
  have hx2 : 6 ≤ Real.log x := by
    have := treeBig_le_log (x := x) 0 6 (by norm_num; linarith)
    norm_num at this; linarith
  have hx3 : 6000 ≤ x := by linarith
  have hx4 : 8 + 0.6931471803 ≤ Real.log x := by
    have := treeBig_le_log (x := x) 1 8 (by norm_num; linarith)
    norm_num at this; linarith
  have hx5 : 8693 ≤ x := by linarith
  have hx6 : 9 ≤ Real.log x := by
    have := treeBig_le_log (x := x) 0 9 (by norm_num; linarith)
    norm_num at this; linarith
  exact ⟨hx6, by linarith⟩

/-! ## The size condition -/

/-- The size condition of the tree headline: `2 ≤ q`, `1 ≤ H`, `2 ≤ d`, `200 (q² + 1) H log d ≤ d`. -/
structure TreeBigSize (q d H : ℕ) : Prop where
  hq : 2 ≤ q
  hH : 1 ≤ H
  hd : 2 ≤ d
  hbig : 200 * ((q : ℝ) ^ 2 + 1) * H * Real.log d ≤ d

variable {q d H : ℕ}

theorem TreeBigSize.log_nonneg (h : TreeBigSize q d H) : 0 ≤ Real.log d :=
  Real.log_nonneg (Nat.one_le_cast.2 (by have := h.hd; omega))

theorem TreeBigSize.H_pos (h : TreeBigSize q d H) : (0 : ℝ) < H :=
  Nat.cast_pos.2 (by have := h.hH; omega)

theorem TreeBigSize.d_pos (h : TreeBigSize q d H) : (0 : ℝ) < d :=
  Nat.cast_pos.2 (by have := h.hd; omega)

/-- `1000 H log d ≤ d`. -/
theorem TreeBigSize.thousand (h : TreeBigSize q d H) : 1000 * (H : ℝ) * Real.log d ≤ d := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast h.hq
  have hHL : 0 ≤ (H : ℝ) * Real.log d := mul_nonneg (Nat.cast_nonneg H) h.log_nonneg
  have h5 : (1000 : ℝ) ≤ 200 * ((q : ℝ) ^ 2 + 1) := by nlinarith
  calc 1000 * (H : ℝ) * Real.log d = 1000 * ((H : ℝ) * Real.log d) := by ring
    _ ≤ 200 * ((q : ℝ) ^ 2 + 1) * ((H : ℝ) * Real.log d) := mul_le_mul_of_nonneg_right h5 hHL
    _ = 200 * ((q : ℝ) ^ 2 + 1) * H * Real.log d := by ring
    _ ≤ d := h.hbig

theorem TreeBigSize.thousand_log (h : TreeBigSize q d H) : 1000 * Real.log d ≤ d := by
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast h.hH
  have := h.thousand
  nlinarith [h.log_nonneg]

/-- `9 ≤ log d`. -/
theorem TreeBigSize.nine_le_log (h : TreeBigSize q d H) : 9 ≤ Real.log d :=
  (treeBig_nine_le_log (by exact_mod_cast h.hd) h.thousand_log).1

/-- `9000 ≤ d`. -/
theorem TreeBigSize.nine_thousand_le (h : TreeBigSize q d H) : 9000 ≤ d := by
  have := (treeBig_nine_le_log (by exact_mod_cast h.hd) h.thousand_log).2
  exact_mod_cast this

theorem TreeBigSize.nine_thousand_mul_le (h : TreeBigSize q d H) : 9000 * (H : ℝ) ≤ d := by
  have h1 := h.thousand
  have := mul_le_mul_of_nonneg_left h.nine_le_log (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
  nlinarith

/-- `H ≤ d`. -/
theorem TreeBigSize.H_le (h : TreeBigSize q d H) : H ≤ d := by
  have := h.nine_thousand_mul_le
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have : (H : ℝ) ≤ d := by linarith
  exact_mod_cast this

/-- `H ≤ d / (1000 log d)`. -/
theorem TreeBigSize.H_le_div (h : TreeBigSize q d H) : (H : ℝ) ≤ d / (1000 * Real.log d) := by
  have hL : 0 < Real.log d := by linarith [h.nine_le_log]
  rw [le_div_iff₀ (by positivity)]
  linarith [h.thousand]

theorem TreeBigSize.treeBig_log_H_le (h : TreeBigSize q d H) : Real.log H ≤ Real.log d :=
  Real.log_le_log h.H_pos (by exact_mod_cast h.H_le)

/-! ## Size of the tree -/

theorem treeBig_sum_le_two_mul (d : ℕ) (hd : 2 ≤ d) : ∀ H : ℕ, ∑ i ∈ range (H + 1), d ^ i ≤ 2 * d ^ H
  | 0 => by simp
  | H + 1 => by
    rw [sum_range_succ, pow_succ]
    have ih := treeBig_sum_le_two_mul d hd H
    have : 2 * d ^ H ≤ d ^ H * d := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hd
    linarith

theorem treeBig_one_le_sum (d k : ℕ) : 1 ≤ ∑ i ∈ range (k + 1), d ^ i := by
  rw [sum_range_succ', pow_zero]; exact Nat.le_add_left 1 _

theorem treeBig_sum_succ (d k : ℕ) :
    ∑ i ∈ range (k + 1 + 1), d ^ i = d * ∑ i ∈ range (k + 1), d ^ i + 1 := by
  rw [sum_range_succ' _ (k + 1), mul_sum, pow_zero]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem treeBig_pow_add_one_le_sum (d : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    d ^ H + 1 ≤ ∑ i ∈ range (H + 1), d ^ i := by
  obtain ⟨k, rfl⟩ : ∃ k, H = k + 1 := ⟨H - 1, by omega⟩
  rw [sum_range_succ]
  have := treeBig_one_le_sum d k
  omega

variable {n : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-- `d ^ H + 1 ≤ n`. -/
theorem IsDaryTree.treeBig_pow_lt_card (T : IsDaryTree d H root par ht) (hH : 1 ≤ H) : d ^ H + 1 ≤ n :=
  le_of_le_of_eq (treeBig_pow_add_one_le_sum d hH) T.card_eq.symm

/-- `d ^ H ≤ n - 1`. -/
theorem IsDaryTree.treeBig_pow_le_card_sub (T : IsDaryTree d H root par ht) (hH : 1 ≤ H) : d ^ H ≤ n - 1 := by
  have := T.treeBig_pow_lt_card hH; omega

/-- `2 ≤ n`. -/
theorem IsDaryTree.treeBig_two_le_card (T : IsDaryTree d H root par ht) (hH : 1 ≤ H) (hd : 1 ≤ d) : 2 ≤ n := by
  have := T.treeBig_pow_lt_card hH
  have : 1 ≤ d ^ H := Nat.one_le_pow _ _ (by omega)
  omega

/-- `n ≤ 2 d ^ H`. -/
theorem IsDaryTree.treeBig_card_le (T : IsDaryTree d H root par ht) (hd : 2 ≤ d) : n ≤ 2 * d ^ H :=
  T.card_eq.le.trans (treeBig_sum_le_two_mul d hd H)

theorem IsDaryTree.treeBig_card_le_real (T : IsDaryTree d H root par ht) (hd : 2 ≤ d) :
    (n : ℝ) ≤ 2 * (d : ℝ) ^ H := by
  exact_mod_cast T.treeBig_card_le hd

/-- `log (100 n) ≤ 2 H log d`. -/
theorem IsDaryTree.treeBig_log_le (T : IsDaryTree d H root par ht) (h : TreeBigSize q d H) :
    Real.log (100 * n) ≤ 2 * H * Real.log d := by
  have hn := T.treeBig_card_le_real h.hd
  have hd200 : (200 : ℝ) ≤ d := by have := h.nine_thousand_le; exact_mod_cast (by omega : 200 ≤ d)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast T.treeBig_two_le_card h.hH (by have := h.hd; omega)
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ H := by
    simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ d) h.hH
  have h1 : (100 : ℝ) * n ≤ (d : ℝ) ^ (2 * H) := by
    have e : (d : ℝ) ^ (2 * H) = (d : ℝ) ^ H * (d : ℝ) ^ H := by rw [two_mul, pow_add]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (hd200.trans hdd) (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ H)]
  calc Real.log (100 * n) ≤ Real.log ((d : ℝ) ^ (2 * H)) := Real.log_le_log (by linarith) h1
    _ = 2 * H * Real.log d := by rw [Real.log_pow]; push_cast; ring

/-! ## Own edges -/

/-- `E_root = 2 (n - 1)`. -/
theorem IsDaryTree.treeBig_card_ownEdges_root (T : IsDaryTree d H root par ht) :
    #(ownEdges root par root) = 2 * (n - 1) :=
  T.card_treeEdgesIn_root

/-- `E_z = 2 ∑_{i ≤ ht z} d ^ i` for `z ≠ root`. -/
theorem IsDaryTree.treeBig_card_ownEdges (T : IsDaryTree d H root par ht) {z : Fin n} (hz : z ≠ root) :
    #(ownEdges root par z) = 2 * ∑ i ∈ range (ht z + 1), d ^ i := by
  show #(treeEdgesIn root par (darySub par z)) = _
  rw [T.card_treeEdgesIn_darySub hz, T.card_darySub z]

/-- `E_z = d E_c + 2` for a child `c` of `z ≠ root`. -/
theorem IsDaryTree.treeBig_card_ownEdges_child (T : IsDaryTree d H root par ht) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) (hz : z ≠ root) :
    #(ownEdges root par z) = d * #(ownEdges root par c) + 2 := by
  have hcr : c ≠ root := (mem_daryChildren.1 hc).1
  rw [T.treeBig_card_ownEdges hz, T.treeBig_card_ownEdges hcr, T.ht_child hc, treeBig_sum_succ]
  ring

/-- `E_root = d E_c` for a child `c` of the root. -/
theorem IsDaryTree.treeBig_card_ownEdges_root_child (T : IsDaryTree d H root par ht) {c : Fin n}
    (hc : c ∈ daryChildren root par root) :
    #(ownEdges root par root) = d * #(ownEdges root par c) := by
  have hcr : c ≠ root := (mem_daryChildren.1 hc).1
  have hH : H = ht c + 1 := by rw [← T.ht_root, T.ht_child hc]
  have hn : n = d * ∑ i ∈ range (ht c + 1), d ^ i + 1 := by
    rw [T.card_eq, hH, treeBig_sum_succ]
  have h2 := Nat.eq_sub_of_add_eq hn.symm
  rw [T.treeBig_card_ownEdges_root, T.treeBig_card_ownEdges hcr, ← h2]
  ring

theorem IsDaryTree.treeBig_two_le_card_ownEdges (T : IsDaryTree d H root par ht) {c : Fin n} (hc : c ≠ root) :
    2 ≤ #(ownEdges root par c) := by
  rw [T.treeBig_card_ownEdges hc]
  have := treeBig_one_le_sum d (ht c)
  omega

/-- `d E_c ≤ E_z ≤ (d + 1) E_c` for a child `c` of `z`. -/
theorem IsDaryTree.treeBig_card_ownEdges_child_le (T : IsDaryTree d H root par ht) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) :
    d * #(ownEdges root par c) ≤ #(ownEdges root par z) ∧
      #(ownEdges root par z) ≤ (d + 1) * #(ownEdges root par c) := by
  have hcr : c ≠ root := (mem_daryChildren.1 hc).1
  have h2 := T.treeBig_two_le_card_ownEdges hcr
  by_cases hz : z = root
  · subst hz
    rw [T.treeBig_card_ownEdges_root_child hc]
    exact ⟨le_rfl, by nlinarith⟩
  · rw [T.treeBig_card_ownEdges_child hc hz]
    constructor <;> nlinarith

/-- `1/(d + 1) ≤ E_c / E_z ≤ 1/d` for a child `c` of `z`. -/
theorem IsDaryTree.treeBig_card_ownEdges_div (T : IsDaryTree d H root par ht) (hd : 1 ≤ d) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) :
    1 / ((d : ℝ) + 1) ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par z) ∧
      (#(ownEdges root par c) : ℝ) / #(ownEdges root par z) ≤ 1 / d := by
  obtain ⟨h1, h2⟩ := T.treeBig_card_ownEdges_child_le hc
  have hc2 := T.treeBig_two_le_card_ownEdges (mem_daryChildren.1 hc).1
  have h1' : (d : ℝ) * #(ownEdges root par c) ≤ #(ownEdges root par z) := by exact_mod_cast h1
  have h2' : (#(ownEdges root par z) : ℝ) ≤ ((d : ℝ) + 1) * #(ownEdges root par c) := by exact_mod_cast h2
  have hc' : (2 : ℝ) ≤ #(ownEdges root par c) := by exact_mod_cast hc2
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hz' : (0 : ℝ) < #(ownEdges root par z) := by nlinarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) hz']; linarith
  · rw [div_le_div_iff₀ hz' (by linarith)]; linarith

/-! ## Activity side conditions -/

/-- `n exp (-d / 400) ≤ 1 / 1000`. -/
theorem IsDaryTree.treeBig_card_mul_exp (T : IsDaryTree d H root par ht) (h : TreeBigSize q d H) :
    (n : ℝ) * Real.exp (-((d : ℝ) / 400)) ≤ 1 / 1000 := by
  have hn := T.treeBig_card_le_real h.hd
  have hd9 : (9000 : ℝ) ≤ d := by exact_mod_cast h.nine_thousand_le
  have hpow : (d : ℝ) ^ H ≤ Real.exp ((d : ℝ) / 1000) := by
    rw [treeBig_pow_eq_exp (by have := h.hd; omega)]
    exact Real.exp_le_exp.2 (by linarith [h.thousand])
  have key := treeBig_two_exp_le (x := (d : ℝ) / 1000 - d / 400) (by linarith)
  calc (n : ℝ) * Real.exp (-((d : ℝ) / 400))
        ≤ 2 * Real.exp ((d : ℝ) / 1000) * Real.exp (-((d : ℝ) / 400)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 2 * Real.exp ((d : ℝ) / 1000 - d / 400) := by rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ 1 / 2000 := key
    _ ≤ 1 / 1000 := by norm_num

/-- `K ≤ d ^ (100 H)` implies `K ≤ 2 ^ (d / 2)`. -/
theorem TreeBigSize.treeBig_le_two_pow (h : TreeBigSize q d H) {K : ℕ} (hK : (K : ℝ) ≤ (d : ℝ) ^ (100 * H)) :
    K ≤ 2 ^ (d / 2) := by
  have hd9 : (9000 : ℝ) ≤ d := by exact_mod_cast h.nine_thousand_le
  have h2 := treeBig_exp_le_two_pow d 2 (by norm_num)
  have h1 : (d : ℝ) ^ (100 * H) ≤ Real.exp (((d : ℝ) - (2 : ℕ)) / (2 : ℕ) * 0.6931471803) := by
    rw [treeBig_pow_eq_exp (by have := h.hd; omega)]
    apply Real.exp_le_exp.2
    push_cast
    linarith [h.thousand]
  have : (K : ℝ) ≤ ((2 ^ (d / 2) : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- `ActBig n d K` for every `K ≤ d ^ (100 H)`. -/
theorem IsDaryTree.treeBig_actBig (T : IsDaryTree d H root par ht) (h : TreeBigSize q d H) {K : ℕ}
    (hK : (K : ℝ) ≤ (d : ℝ) ^ (100 * H)) : ActBig n d K :=
  ⟨by have := h.nine_thousand_le; omega, T.treeBig_card_mul_exp h, h.treeBig_le_two_pow hK⟩

/-! ## The off-rate exponent -/

theorem treeBig_one_sub_coefP (q : ℕ) : 1 - coefP q = 1 / ((q : ℝ) ^ 2 + 1) := by
  have hs : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  unfold coefP
  field_simp
  ring

/-- `m exp (-(1 - p) d / m) ≤ 1/20` for `1 ≤ m ≤ H`. -/
theorem TreeBigSize.treeBig_mul_exp_le (h : TreeBigSize q d H) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ H) :
    (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ 1 / 20 := by
  have hL9 := h.nine_le_log
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmH : (m : ℝ) ≤ H := by exact_mod_cast hm
  have hmd : (m : ℝ) ≤ d := by exact_mod_cast hm.trans h.H_le
  have hs : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  have hd0 := h.d_pos
  have hx : Real.log d + 4 ≤ (1 - coefP q) * d / m := by
    rw [treeBig_one_sub_coefP, le_div_iff₀ (by linarith),
      show 1 / ((q : ℝ) ^ 2 + 1) * d = d / ((q : ℝ) ^ 2 + 1) by ring, le_div_iff₀ hs]
    have hb := h.hbig
    have h3 : (Real.log d + 4) * m ≤ 200 * H * Real.log d := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ Real.log d - 4) (by linarith : (0 : ℝ) ≤ m),
        mul_le_mul_of_nonneg_left hmH (by linarith : 0 ≤ Real.log d),
        mul_nonneg (by linarith : (0 : ℝ) ≤ H) (by linarith : 0 ≤ Real.log d)]
    calc (Real.log d + 4) * m * ((q : ℝ) ^ 2 + 1) ≤ (200 * H * Real.log d) * ((q : ℝ) ^ 2 + 1) :=
          mul_le_mul_of_nonneg_right h3 hs.le
      _ = 200 * ((q : ℝ) ^ 2 + 1) * H * Real.log d := by ring
      _ ≤ d := hb
  calc (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ d * Real.exp (-(Real.log d + 4)) :=
        mul_le_mul hmd (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le hd0.le
    _ = Real.exp (-((4 : ℕ) : ℝ)) := by
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log d), Real.exp_log hd0, ← mul_assoc,
          mul_inv_cancel₀ hd0.ne', one_mul]
        norm_num
    _ ≤ 1 / 20 := treeBig_exp_neg_le 4 (by norm_num) (by norm_num)

/-- `exp (-(1 - p) d) ≤ 1/20`. -/
theorem TreeBigSize.treeBig_exp_le (h : TreeBigSize q d H) : Real.exp (-((1 - coefP q) * d)) ≤ 1 / 20 := by
  have := h.treeBig_mul_exp_le (m := 1) le_rfl h.hH
  simpa using this

/-! ## `D = treeD q d` and the seed windows -/

theorem TreeBigSize.treeBig_sq_le (h : TreeBigSize q d H) : q ^ 2 ≤ d + 1 := by
  have hb := h.hbig
  have hL := h.nine_le_log
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast h.hH
  have hs : (0 : ℝ) ≤ (q : ℝ) ^ 2 + 1 := by positivity
  have h1 : (1 : ℝ) ≤ 200 * H * Real.log d := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hs
  have : ((q : ℝ) ^ 2) ≤ d + 1 := by nlinarith
  exact_mod_cast this

/-- `2 ≤ D`. -/
theorem TreeBigSize.treeBig_two_le_treeD (h : TreeBigSize q d H) : 2 ≤ treeD q d :=
  treeV_two_le_treeD h.hq h.treeBig_sq_le

/-- `D ≤ d`. -/
theorem TreeBigSize.treeBig_treeD_le (h : TreeBigSize q d H) : treeD q d ≤ d := by
  unfold treeD
  have hq : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast h.hq
    nlinarith
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast h.hd
  have : ((d : ℝ) + 1) / (q : ℝ) ^ 2 ≤ ((d : ℝ) + 1) / 4 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hq
  linarith

/-- `σ = 1 / D`. -/
theorem treeBig_seedSigma_eq (q d : ℕ) (hq : 1 ≤ q) : seedSigma q d = 1 / treeD q d := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have hq2 : (q : ℝ) ^ 2 ≠ 0 := by positivity
  have hA : (q : ℝ) ^ 2 + ((d : ℝ) + 1) ≠ 0 := by positivity
  have e1 : coefP q + (1 - coefP q) * ((d : ℝ) + 1) = ((q : ℝ) ^ 2 + ((d : ℝ) + 1)) / ((q : ℝ) ^ 2 + 1) := by
    rw [treeBig_one_sub_coefP]; unfold coefP; field_simp
  have e2 : treeD q d = ((q : ℝ) ^ 2 + ((d : ℝ) + 1)) / (q : ℝ) ^ 2 := by
    unfold treeD; field_simp
  unfold seedSigma
  rw [e1, e2]
  unfold coefP
  field_simp

theorem treeBig_kappa_le_one (q d m : ℕ) (hq : 1 ≤ q) : 9 / 100 * seedSigma q d ^ m ≤ 1 := by
  have hD : 1 ≤ treeD q d := by
    unfold treeD
    have : 0 ≤ ((d : ℝ) + 1) / (q : ℝ) ^ 2 := by positivity
    linarith
  have h0 : 0 ≤ seedSigma q d := by rw [treeBig_seedSigma_eq q d hq]; positivity
  have h1 : seedSigma q d ≤ 1 := by
    rw [treeBig_seedSigma_eq q d hq, div_le_one (by linarith)]; exact hD
  have := pow_le_one₀ h0 h1 (n := m)
  linarith

/-- `50 (1 - (9/100) σ^m)^N ≤ 1/200` for `N ≥ 103 D^m`. -/
theorem treeBig_seed_pow (q d : ℕ) (hq : 2 ≤ q) {m N : ℕ} (hN : 103 * treeD q d ^ m ≤ N) :
    50 * (1 - 9 / 100 * seedSigma q d ^ m) ^ N ≤ 1 / 200 := by
  have hD : 0 < treeD q d := by unfold treeD; positivity
  have hDm : 0 < treeD q d ^ m := pow_pos hD m
  have hx1 : 9 / 100 * seedSigma q d ^ m ≤ 1 := treeBig_kappa_le_one q d m (by omega)
  have hxN : 927 / 100 ≤ N * (9 / 100 * seedSigma q d ^ m) := by
    rw [treeBig_seedSigma_eq q d (by omega), one_div_pow,
      show (N : ℝ) * (9 / 100 * (1 / treeD q d ^ m)) = 9 / 100 * N / treeD q d ^ m by ring,
      le_div_iff₀ hDm]
    linarith
  have h9 := treeBig_exp_nat_ge 9
  norm_num at h9
  have h27 := Real.add_one_le_exp (27 / 100)
  have hE : 10000 ≤ Real.exp (927 / 100) := by
    rw [show (927 / 100 : ℝ) = 9 + 27 / 100 by norm_num, Real.exp_add]
    nlinarith [mul_le_mul h9 h27 (by norm_num) (Real.exp_pos 9).le]
  have h1 := treeBig_one_sub_pow_le hx1 N
  have h2 : Real.exp (-(N * (9 / 100 * seedSigma q d ^ m))) ≤ Real.exp (-(927 / 100)) :=
    Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-(927 / 100 : ℝ)) ≤ 1 / 10000 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hE
  linarith

/-- `50 (1 - (9/100) σ)^N ≤ 1/(100 H)` for `N ≥ 12 D (9 + log H)`. -/
theorem treeBig_seed_pow_log (q d : ℕ) (hq : 2 ≤ q) {H : ℕ} (hH : 1 ≤ H) {N : ℕ}
    (hN : 12 * treeD q d * (9 + Real.log H) ≤ N) :
    50 * (1 - 9 / 100 * seedSigma q d) ^ N ≤ 1 / (100 * H) := by
  have hD : 0 < treeD q d := by unfold treeD; positivity
  have hlH : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hH)
  have hx1 : 9 / 100 * seedSigma q d ≤ 1 := by simpa using treeBig_kappa_le_one q d 1 (by omega)
  have hxN : Real.log H + ((9 : ℕ) : ℝ) ≤ N * (9 / 100 * seedSigma q d) := by
    rw [treeBig_seedSigma_eq q d (by omega),
      show (N : ℝ) * (9 / 100 * (1 / treeD q d)) = 9 / 100 * N / treeD q d by ring, le_div_iff₀ hD]
    push_cast
    nlinarith [mul_nonneg hD.le (by linarith : 0 ≤ 9 + Real.log H)]
  have h1 := treeBig_one_sub_pow_le hx1 N
  have h2 := treeBig_exp_neg_log_le hH (c := 5000) 9 (by norm_num) (by norm_num) hxN
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  calc 50 * (1 - 9 / 100 * seedSigma q d) ^ N ≤ 50 * (1 / (5000 * H)) := by linarith
    _ = 1 / (100 * H) := by field_simp; ring

/-! ## Hoeffding and Chernoff exponents -/

/-- `exp (-2 (3/100)² d) ≤ 1 / (1000 H)`. -/
theorem TreeBigSize.treeBig_exp_hoeff (h : TreeBigSize q d H) :
    Real.exp (-(2 * (3 / 100) ^ 2 * (d : ℝ))) ≤ 1 / (1000 * H) := by
  have hL := h.nine_le_log
  have h1 := h.thousand
  have hlH := h.treeBig_log_H_le
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast h.hH
  apply treeBig_exp_neg_log_le h.hH (c := 1000) 7 (by norm_num) (by norm_num)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hH (by linarith : 0 ≤ Real.log d)]

/-- `d exp (-d² / (20000 H²)) ≤ 1 / (1000 H)`. -/
theorem TreeBigSize.treeBig_mul_exp_sq (h : TreeBigSize q d H) :
    (d : ℝ) * Real.exp (-((d : ℝ) ^ 2 / (20000 * (H : ℝ) ^ 2))) ≤ 1 / (1000 * H) := by
  have hL := h.nine_le_log
  have h1 := h.thousand
  have hlH := h.treeBig_log_H_le
  have hHp := h.H_pos
  have hd0 := h.d_pos
  have hy : Real.log d + (Real.log H + 7) ≤ (d : ℝ) ^ 2 / (20000 * (H : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (1000 * H * Real.log d) ^ 2 ≤ (d : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) h.log_nonneg) h1 2
    have hA : Real.log d + (Real.log H + 7) ≤ 50 * Real.log d ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 20000 * (H : ℝ) ^ 2)]
  calc (d : ℝ) * Real.exp (-((d : ℝ) ^ 2 / (20000 * (H : ℝ) ^ 2)))
        ≤ d * Real.exp (-(Real.log d + (Real.log H + 7))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hd0.le
    _ = Real.exp (-(Real.log H + ((7 : ℕ) : ℝ))) := by
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log d), Real.exp_log hd0, ← mul_assoc,
          mul_inv_cancel₀ hd0.ne', one_mul]
        norm_num
    _ ≤ 1 / (1000 * H) := treeBig_exp_neg_log_le h.hH 7 (by norm_num) (by norm_num) le_rfl

/-- With `δ = 1/(100 H)` and `x ≥ d²`: `d exp (-δ² x / 2) ≤ 1 / (1000 H)`. -/
theorem TreeBigSize.treeBig_mul_exp_delta (h : TreeBigSize q d H) {x : ℝ} (hx : (d : ℝ) ^ 2 ≤ x) :
    (d : ℝ) * Real.exp (-((1 / (100 * (H : ℝ))) ^ 2 * x / 2)) ≤ 1 / (1000 * H) := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg d))
    h.treeBig_mul_exp_sq
  have hHp := h.H_pos
  rw [neg_le_neg_iff,
    show (1 / (100 * (H : ℝ))) ^ 2 * x / 2 = x / (20000 * (H : ℝ) ^ 2) by field_simp; ring]
  gcongr

/-! ## The clock factor -/

/-- `(1 + 1/(99 H))^k ≤ 51/50` for `k ≤ H`. -/
theorem treeBig_clock_pow {H k : ℕ} (hH : 1 ≤ H) (hk : k ≤ H) : (1 + 1 / (99 * (H : ℝ))) ^ k ≤ 51 / 50 := by
  have hHp : (0 : ℝ) < H := by exact_mod_cast hH
  have hc0 : 0 ≤ 1 / (99 * (H : ℝ)) := by positivity
  have hc1 : 1 ≤ 1 + 1 / (99 * (H : ℝ)) := by linarith
  have hb := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 99) (by norm_num) (by norm_num)
  norm_num at hb
  calc (1 + 1 / (99 * (H : ℝ))) ^ k ≤ (1 + 1 / (99 * (H : ℝ))) ^ H := pow_le_pow_right₀ hc1 hk
    _ ≤ Real.exp (1 / (99 * (H : ℝ))) ^ H :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (1 / (99 * (H : ℝ)))]) H
    _ = Real.exp (1 / 99) := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ 51 / 50 := by norm_num; linarith

/-- `1 / (1 - 1/(100 H)) ≤ 1 + 1/(99 H)`. -/
theorem treeBig_clock_ge {H : ℕ} (hH : 1 ≤ H) : 1 / (1 - 1 / (100 * (H : ℝ))) ≤ 1 + 1 / (99 * (H : ℝ)) := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (H : ℝ) ≠ 0 := by positivity
  have hpos : 0 < 1 - 1 / (100 * (H : ℝ)) := by
    have : 1 / (100 * (H : ℝ)) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  rw [div_le_iff₀ hpos]
  have e : (1 + 1 / (99 * (H : ℝ))) * (1 - 1 / (100 * (H : ℝ))) - 1 = ((H : ℝ) - 1) / (9900 * (H : ℝ) ^ 2) := by
    field_simp; ring
  have : 0 ≤ ((H : ℝ) - 1) / (9900 * (H : ℝ) ^ 2) := div_nonneg (by linarith) (by positivity)
  linarith

/-! ## The time scale `V` -/

/-- `V_k ≤ V_H` for `k ≤ H`. -/
theorem TreeBigSize.treeBig_V_mono (h : TreeBigSize q d H) {k : ℕ} (hk : k ≤ H) :
    treeV (treeD q d) (10 * d) (106 * (H + 2)) k ≤ treeV (treeD q d) (10 * d) (106 * (H + 2)) H :=
  treeV_mono (by linarith [h.treeBig_two_le_treeD]) (by positivity) (by positivity) hk

/-- `V_H ≤ 106 (H + 2) d exp (13 √(log D · H · log (2 + H / log D)))`. -/
theorem TreeBigSize.treeBig_V_le_exp13 (h : TreeBigSize q d H) :
    treeV (treeD q d) (10 * d) (106 * (H + 2)) H ≤ 106 * (H + 2) * d *
      Real.exp (13 * Real.sqrt (Real.log (treeD q d) * H * Real.log (2 + H / Real.log (treeD q d)))) := by
  have hD2 := h.treeBig_two_le_treeD
  have hDd := h.treeBig_treeD_le
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  refine (treeV_le_exp13 hD2 (by positivity) (by positivity) h.hH).trans
    (mul_le_mul_of_nonneg_right (max_le ?_ ?_) (Real.exp_pos _).le)
  · nlinarith
  · exact mul_le_mul_of_nonneg_left hDd (by positivity)

/-- `V_H ≤ d ^ (6 H + 2)`. -/
theorem TreeBigSize.treeBig_V_le_pow (h : TreeBigSize q d H) :
    treeV (treeD q d) (10 * d) (106 * (H + 2)) H ≤ (d : ℝ) ^ (6 * H + 2) := by
  have hD2 := h.treeBig_two_le_treeD
  have hDd := h.treeBig_treeD_le
  have hL9 := h.nine_le_log
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast h.hH
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hd0 := h.d_pos
  have hlD : 0 < Real.log (treeD q d) := Real.log_pos (by linarith)
  have hlDL : Real.log (treeD q d) ≤ Real.log d := Real.log_le_log (by linarith) hDd
  have hX1 : Real.log (treeD q d) * H * Real.log (2 + H / Real.log (treeD q d)) ≤
      Real.log d * H + (H : ℝ) ^ 2 := by
    have hq0 : 0 ≤ (H : ℝ) / Real.log (treeD q d) := div_nonneg hH0 hlD.le
    have hlog : Real.log (2 + H / Real.log (treeD q d)) ≤ 1 + H / Real.log (treeD q d) := by
      have := Real.log_le_sub_one_of_pos (x := 2 + H / Real.log (treeD q d)) (by linarith)
      linarith
    calc Real.log (treeD q d) * H * Real.log (2 + H / Real.log (treeD q d))
          ≤ Real.log (treeD q d) * H * (1 + H / Real.log (treeD q d)) :=
            mul_le_mul_of_nonneg_left hlog (mul_nonneg hlD.le hH0)
      _ = Real.log (treeD q d) * H + (H : ℝ) ^ 2 := by field_simp
      _ ≤ Real.log d * H + (H : ℝ) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hlDL hH0]
  have hHL : 9 ≤ (H : ℝ) * Real.log d := by nlinarith
  have hA : 9 * ((H : ℝ) * Real.log d) ≤ ((H : ℝ) * Real.log d) * ((H : ℝ) * Real.log d) :=
    mul_le_mul_of_nonneg_right hHL (by linarith)
  have h9H : 9 * (H : ℝ) ≤ (H : ℝ) * Real.log d := by nlinarith
  have hB : (9 * (H : ℝ)) * (9 * (H : ℝ)) ≤ ((H : ℝ) * Real.log d) * ((H : ℝ) * Real.log d) :=
    mul_self_le_mul_self (by linarith) h9H
  have hsq : Real.sqrt (Real.log (treeD q d) * H * Real.log (2 + H / Real.log (treeD q d))) ≤
      6 * H * Real.log d / 13 := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg (mul_nonneg (by positivity) h.log_nonneg) (by norm_num), ?_⟩
    nlinarith
  have hpow : 106 * ((H : ℝ) + 2) * d ≤ (d : ℝ) ^ 2 := by
    have h9 := h.nine_thousand_mul_le
    have : 106 * ((H : ℝ) + 2) ≤ d := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this hd0.le]
  calc treeV (treeD q d) (10 * d) (106 * (H + 2)) H
        ≤ 106 * (H + 2) * d *
          Real.exp (13 * Real.sqrt (Real.log (treeD q d) * H * Real.log (2 + H / Real.log (treeD q d)))) :=
          h.treeBig_V_le_exp13
    _ ≤ (d : ℝ) ^ 2 * Real.exp (((6 * H : ℕ) : ℝ) * Real.log d) := by
        apply mul_le_mul hpow (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
        push_cast
        linarith
    _ = (d : ℝ) ^ (6 * H + 2) := by
        rw [← treeBig_pow_eq_exp (by have := h.hd; omega)]; ring

/-- `V_H ≤ d ^ (8 H)`. -/
theorem TreeBigSize.treeBig_V_le_pow8 (h : TreeBigSize q d H) :
    treeV (treeD q d) (10 * d) (106 * (H + 2)) H ≤ (d : ℝ) ^ (8 * H) :=
  h.treeBig_V_le_pow.trans (pow_le_pow_right₀ (by exact_mod_cast (by have := h.hd; omega : 1 ≤ d))
    (by have := h.hH; omega))

/-! ## Windows of persistence -/

/-- `n (1 / 2^(d/20) + u / 2^(d/2)) ≤ 1/1000` for `0 ≤ u ≤ d^(20 H)`. -/
theorem IsDaryTree.treeBig_window (T : IsDaryTree d H root par ht) (h : TreeBigSize q d H) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ (d : ℝ) ^ (20 * H)) :
    (n : ℝ) * (1 / 2 ^ (d / 20) + u / 2 ^ (d / 2)) ≤ 1 / 1000 := by
  have hd9 : (9000 : ℝ) ≤ d := by exact_mod_cast h.nine_thousand_le
  have h1 := h.thousand
  have hd1 : 1 ≤ d := by have := h.hd; omega
  have hn : (n : ℝ) ≤ 2 * Real.exp ((d : ℝ) / 1000) := by
    have := T.treeBig_card_le_real h.hd
    have : (d : ℝ) ^ H ≤ Real.exp ((d : ℝ) / 1000) := by
      rw [treeBig_pow_eq_exp hd1]; exact Real.exp_le_exp.2 (by linarith)
    linarith
  have hu' : u ≤ Real.exp ((d : ℝ) / 50) := hu.trans (by
    rw [treeBig_pow_eq_exp hd1]; apply Real.exp_le_exp.2; push_cast; linarith)
  have hA := treeBig_exp_le_two_pow d 20 (by norm_num)
  have hB := treeBig_exp_le_two_pow d 2 (by norm_num)
  push_cast at hA hB
  have hA' : 1 / (2 : ℝ) ^ (d / 20) ≤ Real.exp (-(((d : ℝ) - 20) / 20 * 0.6931471803)) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) hA
  have hB' : u / (2 : ℝ) ^ (d / 2) ≤
      Real.exp ((d : ℝ) / 50) * Real.exp (-(((d : ℝ) - 2) / 2 * 0.6931471803)) := by
    rw [Real.exp_neg, div_eq_mul_inv]
    exact mul_le_mul hu' (inv_anti₀ (Real.exp_pos _) hB) (by positivity) (Real.exp_pos _).le
  have hS : 0 ≤ 1 / (2 : ℝ) ^ (d / 20) + u / 2 ^ (d / 2) :=
    add_nonneg (by positivity) (div_nonneg hu0 (by positivity))
  calc (n : ℝ) * (1 / 2 ^ (d / 20) + u / 2 ^ (d / 2))
        ≤ 2 * Real.exp ((d : ℝ) / 1000) * (Real.exp (-(((d : ℝ) - 20) / 20 * 0.6931471803)) +
          Real.exp ((d : ℝ) / 50) * Real.exp (-(((d : ℝ) - 2) / 2 * 0.6931471803))) :=
          mul_le_mul hn (add_le_add hA' hB') hS (by positivity)
    _ = 2 * Real.exp ((d : ℝ) / 1000 + -(((d : ℝ) - 20) / 20 * 0.6931471803)) +
          2 * Real.exp ((d : ℝ) / 1000 + (d : ℝ) / 50 + -(((d : ℝ) - 2) / 2 * 0.6931471803)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    _ ≤ 1 / 2000 + 1 / 2000 := add_le_add (treeBig_two_exp_le (by linarith)) (treeBig_two_exp_le (by linarith))
    _ = 1 / 1000 := by norm_num

/-! ## Absorption and completion -/

theorem treeBig_card_mul_exp_neg_le {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : Real.log (100 * n) ≤ y) :
    (n : ℝ) * Real.exp (-y) ≤ 1 / 100 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc (n : ℝ) * Real.exp (-y) ≤ n * Real.exp (-Real.log (100 * n)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hn'.le
    _ = 1 / 100 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

/-- `n (19/20)^R ≤ 1/100` for `R ≥ 20 log (100 n)`. -/
theorem treeBig_geom_pow {n R : ℕ} (hn : 1 ≤ n) (hR : 20 * Real.log (100 * n) ≤ R) :
    (n : ℝ) * (19 / 20) ^ R ≤ 1 / 100 := by
  have h1 := treeBig_one_sub_pow_le (x := 1 / 20) (by norm_num) R
  have h2 := treeBig_card_mul_exp_neg_le hn (y := R * (1 / 20)) (by linarith)
  calc (n : ℝ) * (19 / 20) ^ R = n * (1 - 1 / 20) ^ R := by norm_num
    _ ≤ n * Real.exp (-(R * (1 / 20))) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    _ ≤ 1 / 100 := h2

/-- `n ρ^A ≤ 1/100` for `A ≥ (10/3) (n - 1) log (100 n)`, `ρ = absorbRho q n`. -/
theorem treeBig_absorb_pow (q : ℕ) (hq : 2 ≤ q) {n A : ℕ} (hn : 2 ≤ n)
    (hA : 10 / 3 * ((n : ℝ) - 1) * Real.log (100 * n) ≤ A) : (n : ℝ) * absorbRho q n ^ A ≤ 1 / 100 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by intro h0; linarith
  have hp : 4 / 5 ≤ coefP q := by
    unfold coefP
    have : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
    rw [le_div_iff₀ (by positivity)]; linarith
  have hrho : absorbRho q n = 1 - (2 * coefP q - 1) / (2 * ((n : ℝ) - 1)) := rfl
  have hx1 : (2 * coefP q - 1) / (2 * ((n : ℝ) - 1)) ≤ 1 := by
    have := absorbRho_nonneg hn q; rw [hrho] at this; linarith
  have hxl : 3 / 10 / ((n : ℝ) - 1) ≤ (2 * coefP q - 1) / (2 * ((n : ℝ) - 1)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hAx : Real.log (100 * n) ≤ A * ((2 * coefP q - 1) / (2 * ((n : ℝ) - 1))) := by
    calc Real.log (100 * n) = 10 / 3 * ((n : ℝ) - 1) * Real.log (100 * n) * (3 / 10 / ((n : ℝ) - 1)) := by
          field_simp
      _ ≤ A * ((2 * coefP q - 1) / (2 * ((n : ℝ) - 1))) :=
          mul_le_mul hA hxl (div_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg A)
  rw [hrho]
  calc (n : ℝ) * (1 - (2 * coefP q - 1) / (2 * ((n : ℝ) - 1))) ^ A
        ≤ n * Real.exp (-(A * ((2 * coefP q - 1) / (2 * ((n : ℝ) - 1))))) :=
          mul_le_mul_of_nonneg_left (treeBig_one_sub_pow_le hx1 A) (Nat.cast_nonneg n)
    _ ≤ 1 / 100 := treeBig_card_mul_exp_neg_le (by omega) hAx

/-- `(1 - 1/(n - 1))^t ≤ 1/100` for `t ≥ 5 (n - 1)`. -/
theorem treeBig_compl_pow {n t : ℕ} (hn : 2 ≤ n) (ht : 5 * ((n : ℝ) - 1) ≤ t) :
    (1 - 1 / ((n : ℝ) - 1)) ^ t ≤ 1 / 100 := by
  have hn' : (1 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hx1 : 1 / ((n : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
  have htx : ((5 : ℕ) : ℝ) ≤ t * (1 / ((n : ℝ) - 1)) := by
    rw [mul_one_div, le_div_iff₀ (by linarith)]; push_cast; linarith
  calc (1 - 1 / ((n : ℝ) - 1)) ^ t ≤ Real.exp (-(t * (1 / ((n : ℝ) - 1)))) := treeBig_one_sub_pow_le hx1 t
    _ ≤ Real.exp (-((5 : ℕ) : ℝ)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 1 / 100 := treeBig_exp_neg_le 5 (by norm_num) (by norm_num)

end StrongDesign

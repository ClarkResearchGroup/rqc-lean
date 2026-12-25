import Designs.Strong.Additive.SecondMoments.Trees.Active.ActChild

/-!
# Weakly good sites are active

Setting of `Designs/Strong/Additive/SecondMoments/Trees/Star/Est.lean`: `T : IsDaryTree d H root par ht`, `2 ≤ n`,
`2 ≤ q`, `p = coefP q ≥ 4/5`. The chain of a site `z` runs along i.i.d. own-gate words of `z` (law `ownW q root par z`);
`E_z = #(ownEdges root par z)` is twice the number of edges owned in the subtree of `z`, so `j E_z` own gates are
`2 j` units of time of the chain of `z`. This is Lemma 7 of `Notes/13_12_tree_upper_bound_proof.tex` in the local
clocks of its Section 10.

## Main definitions (namespace `StrongDesign`)

* `ActBig n d L`: `1000 ≤ d`, `n exp (-d / 400) ≤ 1 / 1000` and `L ≤ 2 ^ (d / 2)`.

## Main results

* `wkAt_congr`, `wkAt_inter`: `wkAt j x D` depends only on `D ∩ darySub x`.
* `IsDaryTree.act_star` (height `1`), `IsDaryTree.act_step` (height `k + 2` from height `k + 1`).
* `IsDaryTree.act_off_le` (**activity**): under `ActBig n d L`, for `1 ≤ j`, `ht z = j`,
  `wkAt root par d 1 2 j z D₀` and `j E_z ≤ m ≤ L`, the probability over own-gate words of `z` of length `L` that `z`
  is inactive after the first `m` gates, started from `D₀`, is at most `13 / 25`.

The proof for height `k + 2`: let `G₀` be the weakly good children (at least `(11/20) d`) and `K = ⌊473 d / 2000⌋`.
Over the last `E_z / 2` gates before `m`, as long as at least `K` children are active, `z` is switched on at rate at
least `2 p K / E_z` and off at rate at most `2 (1 - p) (d + 1) / E_z` (`IsDaryTree.off_window_le`), which leaves
`z` inactive with probability at most `129/250 + exp (-d / 400)` (`off_rate_le`). At each step `t` of the window,
`2 t ≥ (2 k + 3) E_z`, so every child of `G₀` has had at least `(k + 1) E_c` own gates except with probability
`exp (-d / 6)` (Chernoff), and then by induction it is active with probability at least `12/25`, independently
given the class pattern; by Hoeffding fewer than `K ≤ (12/25 - 1/20) #G₀` of them are active with probability at
most `exp (-d / 400)` (`IsDaryTree.wordProb_low_le`). The union over the at most `n` steps of the window costs
`(7/6) n exp (-d / 400) ≤ 7/6000`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Locality of `wkAt` -/

open Classical in
/-- `wkAt j x D` depends only on `D ∩ darySub x`. -/
theorem wkAt_congr (root : Fin n) (par : Fin n → Fin n) (d a b : ℕ) :
    ∀ (j : ℕ) (x : Fin n) {D D' : Finset (Fin n)}, (∀ y ∈ darySub par x, y ∈ D ↔ y ∈ D') →
      (wkAt root par d a b j x D ↔ wkAt root par d a b j x D')
  | 0, _, _, _, _ => Iff.rfl
  | 1, x, D, D', h => by
    simp only [wkAt]
    rw [starInact_congr fun c hc => h c (child_mem_darySub (mem_darySub_self x) hc)]
  | j + 2, x, D, D', h => by
    simp only [wkAt]
    have h' : ∀ c ∈ daryChildren root par x,
        (wkAt root par d a b (j + 1) c D ↔ wkAt root par d a b (j + 1) c D') := fun c hc =>
      wkAt_congr root par d a b (j + 1) c fun y hy => h y (darySub_subset_of_child hc hy)
    constructor
    · intro h1
      exact h1.trans (Nat.mul_le_mul_left 20 (card_filter_le_of_imp fun c hc hc' => (h' c hc).1 hc'))
    · intro h1
      exact h1.trans (Nat.mul_le_mul_left 20 (card_filter_le_of_imp fun c hc hc' => (h' c hc).2 hc'))

theorem wkAt_inter (root : Fin n) (par : Fin n → Fin n) (d a b j : ℕ) (x : Fin n) {D : Finset (Fin n)}
    (h : wkAt root par d a b j x D) : wkAt root par d a b j x (D ∩ darySub par x) :=
  (wkAt_congr root par d a b j x fun y hy => by rw [mem_inter]; tauto).1 h

/-! ## Side conditions and numerics -/

/-- Side conditions of the activity lemma: `1000 ≤ d`, `n exp (-d / 400) ≤ 1 / 1000` and `L ≤ 2 ^ (d / 2)`. -/
def ActBig (n d L : ℕ) : Prop :=
  1000 ≤ d ∧ (n : ℝ) * Real.exp (-((d : ℝ) / 400)) ≤ 1 / 1000 ∧ L ≤ 2 ^ (d / 2)

theorem mul_exp_neg_sixth_le {d : ℝ} (hd : 1000 ≤ d) : d * Real.exp (-(d / 6)) ≤ Real.exp (-(d / 400)) / 6 := by
  have hy0 : 0 ≤ 197 * d / 2400 := by positivity
  have hey : 197 * d / 2400 ≤ Real.exp (197 * d / 2400) := by linarith [Real.add_one_le_exp (197 * d / 2400)]
  have he4 : 0 < Real.exp (d / 400) := Real.exp_pos _
  have hexp : Real.exp (d / 400) * (6 * d) ≤ Real.exp (d / 6) := by
    have hsplit : d / 6 = d / 400 + 197 * d / 2400 + 197 * d / 2400 := by ring
    rw [hsplit, Real.exp_add, Real.exp_add]
    have h1 : 6 * d ≤ (197 * d / 2400) * (197 * d / 2400) := by nlinarith
    calc Real.exp (d / 400) * (6 * d) ≤ Real.exp (d / 400) * ((197 * d / 2400) * (197 * d / 2400)) :=
          mul_le_mul_of_nonneg_left h1 he4.le
      _ ≤ Real.exp (d / 400) * (Real.exp (197 * d / 2400) * Real.exp (197 * d / 2400)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hey hey hy0 (Real.exp_pos _).le) he4.le
      _ = _ := by ring
  have e1 : Real.exp (-(d / 6)) * Real.exp (d / 6) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (-(d / 400)) * Real.exp (d / 400) = 1 := by rw [← Real.exp_add]; simp
  have ha0 : 0 < Real.exp (-(d / 6)) := Real.exp_pos _
  have hb0 : 0 < Real.exp (-(d / 400)) := Real.exp_pos _
  have h := mul_nonneg (mul_nonneg (sub_nonneg.2 hexp) ha0.le) hb0.le
  have hexpand : (Real.exp (d / 6) - Real.exp (d / 400) * (6 * d)) * Real.exp (-(d / 6)) * Real.exp (-(d / 400)) =
      (Real.exp (-(d / 6)) * Real.exp (d / 6)) * Real.exp (-(d / 400)) -
        6 * d * Real.exp (-(d / 6)) * (Real.exp (-(d / 400)) * Real.exp (d / 400)) := by ring
  rw [hexpand, e1, e2] at h
  linarith

/-- **The rates.** With `E = 2 W ≥ 2 (d + 1)`, `K ≤ d`, `473 d ≤ 2000 K + 1999` and `1000 ≤ d`, the switching chain
leaves `z` inactive with probability at most `exp (-d / 400) + 129/250`. -/
theorem off_rate_le {q d K W : ℕ} (hq : 2 ≤ q) (hd : 1000 ≤ d) (hK : 473 * d ≤ 2000 * K + 1999) (hKd : K ≤ d)
    {E : ℝ} (hE : E = 2 * W) (hEd : 2 * ((d : ℝ) + 1) ≤ E) :
    (1 - offA q d E - offB q K E) ^ W + offA q d E * ∑ i ∈ range W, (1 - offA q d E - offB q K E) ^ i ≤
      Real.exp (-((d : ℝ) / 400)) + 129 / 250 := by
  have hp := coefP_ge q hq
  have hp1 := Coins.coefP_le_one q
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hKR : 473 * (d : ℝ) ≤ 2000 * K + 1999 := by exact_mod_cast hK
  have hKdR : (K : ℝ) ≤ d := by exact_mod_cast hKd
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hE0 : 0 < E := by linarith
  have hW0 : (0 : ℝ) < W := by linarith
  have ha0 : 0 ≤ offA q d E := div_nonneg (by nlinarith) hE0.le
  have hb0 : 0 ≤ offB q K E := div_nonneg (by nlinarith) hE0.le
  have hab : offA q d E + offB q K E ≤ 1 := by
    unfold offA offB
    rw [← add_div, div_le_one hE0]
    nlinarith [mul_le_mul_of_nonneg_left (show (K : ℝ) ≤ d + 1 by linarith) (show (0 : ℝ) ≤ coefP q by linarith)]
  have hbW : offB q K E * W = coefP q * K := by
    unfold offB
    rw [hE]
    field_simp
  have hab' : 121 * offA q d E ≤ 129 * offB q K E := by
    unfold offA offB
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hE0]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 5 * coefP q - 4 by linarith) (show (0 : ℝ) ≤ d + 1 by linarith),
      mul_nonneg (show (0 : ℝ) ≤ coefP q by linarith)
        (show (0 : ℝ) ≤ 129 * K - 121 / 4 * (d + 1) by linarith)]
  generalize offA q d E = a at *
  generalize offB q K E = b at *
  have hr0 : 0 ≤ 1 - a - b := by linarith
  -- the first term
  have h1 : (1 - a - b) ^ W ≤ Real.exp (-((d : ℝ) / 400)) := by
    have hr1 : 1 - a - b ≤ Real.exp (-b) := by linarith [Real.add_one_le_exp (-b)]
    calc (1 - a - b) ^ W ≤ Real.exp (-b) ^ W := pow_le_pow_left₀ hr0 hr1 W
      _ = Real.exp (-(b * W)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := by
        rw [Real.exp_le_exp, hbW]
        nlinarith [mul_le_mul_of_nonneg_right hp hK0]
  -- the second term
  have hS0 : 0 ≤ ∑ i ∈ range W, (1 - a - b) ^ i := sum_nonneg fun i _ => pow_nonneg hr0 i
  have hgs := geom_sum_mul (1 - a - b) W
  have hSab : (∑ i ∈ range W, (1 - a - b) ^ i) * (a + b) = 1 - (1 - a - b) ^ W := by
    linear_combination -hgs
  have hrW : 0 ≤ (1 - a - b) ^ W := pow_nonneg hr0 W
  have h2 : a * ∑ i ∈ range W, (1 - a - b) ^ i ≤ 129 / 250 := by
    have hx := mul_nonneg (sub_nonneg.2 hab') hS0
    have hid : a * ∑ i ∈ range W, (1 - a - b) ^ i =
        129 / 250 * ((∑ i ∈ range W, (1 - a - b) ^ i) * (a + b)) -
          (129 * b - 121 * a) * (∑ i ∈ range W, (1 - a - b) ^ i) / 250 := by ring
    rw [hid, hSab]
    linarith
  linarith

/-! ## Children of height `k + 1` -/

theorem sum_pow_ge (d : ℕ) (hd : 1 ≤ d) : ∀ k : ℕ, 1 + (k + 1) * d ≤ ∑ i ∈ range (k + 1 + 1), d ^ i
  | 0 => by simp [sum_range_succ]
  | k + 1 => by
    rw [sum_range_succ]
    have ih := sum_pow_ge d hd k
    have h : d ≤ d ^ (k + 1 + 1) := Nat.le_self_pow (by omega) d
    nlinarith

/-- A child `c` of height `k + 1` has `3 E_c ≥ 2 (2 k + 3) d`. -/
theorem IsDaryTree.card_ownEdges_child_ge (T : IsDaryTree d H root par ht) (hd : 1 ≤ d) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) {k : ℕ} (hc1 : ht c = k + 1) :
    2 * (2 * k + 3) * d ≤ 3 * #(ownEdges root par c) := by
  have hcr : c ≠ root := (mem_daryChildren.1 hc).1
  show _ ≤ 3 * #(treeEdgesIn root par (darySub par c))
  rw [T.card_treeEdgesIn_darySub hcr, T.card_darySub c, hc1]
  have := sum_pow_ge d hd k
  nlinarith

/-- The clock arithmetic: with `(2 k + 3) E_z ≤ 2 t` and `2 (2 k + 3) d ≤ 3 E_c`, the Chernoff bound with
`δ = 1 / (2 k + 3)` covers `(k + 1) E_c` gates of the child and has exponent at least `d / 6`. -/
theorem clock_arith {k Ec Ez t d : ℝ} (hk : 0 ≤ k) (hEc : 0 ≤ Ec) (hEz : 0 < Ez) (ht : (2 * k + 3) * Ez ≤ 2 * t)
    (hd : 2 * (2 * k + 3) * d ≤ 3 * Ec) :
    (k + 1) * Ec ≤ (1 - 1 / (2 * k + 3)) * (Ec / Ez) * t ∧
      d / 6 ≤ (1 / (2 * k + 3)) ^ 2 * (Ec / Ez) * t / 2 := by
  have hJ : 0 < 2 * k + 3 := by linarith
  have hx : (2 * k + 3) * Ec / 2 ≤ Ec / Ez * t := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hEz]
    nlinarith [mul_le_mul_of_nonneg_left ht hEc]
  constructor
  · have h1 : (1 - 1 / (2 * k + 3)) * (Ec / Ez) * t = (2 * k + 2) / (2 * k + 3) * (Ec / Ez * t) := by
      field_simp
      ring
    have h2 : (k + 1) * Ec = (2 * k + 2) / (2 * k + 3) * ((2 * k + 3) * Ec / 2) := by
      field_simp
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  · have h1 : (1 / (2 * k + 3)) ^ 2 * (Ec / Ez) * t / 2 = (Ec / Ez * t) / (2 * (2 * k + 3) ^ 2) := by
      field_simp
    have h2 : d / 6 ≤ ((2 * k + 3) * Ec / 2) / (2 * (2 * k + 3) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hd hJ.le]
    rw [h1]
    exact h2.trans (div_le_div_of_nonneg_right hx (by positivity))

/-! ## Height one -/

/-- **Activity of a star.** -/
theorem IsDaryTree.act_star (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) {L : ℕ}
    (hB : ActBig n d L) {y : Fin n} (hy : ht y = 1) (D₀ : Finset (Fin n)) (hwk : wkAt root par d 1 2 1 y D₀)
    {m : ℕ} (hm : m ≤ L) (hmE : 1 * #(ownEdges root par y) ≤ m) :
    Rqc.wordProb (ownW q root par y) L {γ | y ∉ localRun root par y (wordTake γ m hm) D₀} ≤ 13 / 25 := by
  obtain ⟨hd, -, hL⟩ := hB
  refine (T.star_off_take_le hn hq hy (by omega) hm D₀).trans ?_
  have hwk' : 2 * starInact root par y D₀ ≤ 1 * d := hwk
  have hm10 : 10 ≤ m := by have := T.two_mul_le_card_ownEdges hy; omega
  have h1 : (3 / 5 : ℝ) ^ m ≤ (3 / 5) ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm10
  have h2 : (2 : ℝ) ^ (starInact root par y D₀ + 1) / 2 ^ (3 * d / 5 + 1) ≤ 1 / 2 ^ 10 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hE : (1 : ℝ) ≤ #(ownEdges root par y) := by exact_mod_cast (T.ownEdges_nonempty hn y).card_pos
  have hp := coefP_ge q hq
  have hp1 := Coins.coefP_le_one q
  have h3 : 2 * (1 - coefP q) * L / (#(ownEdges root par y) * 2 ^ (3 * d / 5 + 1)) ≤ 1 / 2 ^ 10 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hL' : (L : ℝ) ≤ 2 ^ (d / 2) := by exact_mod_cast hL
    have hpow : (2 : ℝ) ^ (d / 2) * 2 ^ 10 ≤ 2 ^ (3 * d / 5 + 1) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc 2 * (1 - coefP q) * L * 2 ^ 10 ≤ 1 * L * 2 ^ 10 := by gcongr; linarith
      _ ≤ 2 ^ (d / 2) * 2 ^ 10 := by rw [one_mul]; gcongr
      _ ≤ 2 ^ (3 * d / 5 + 1) := hpow
      _ ≤ #(ownEdges root par y) * 2 ^ (3 * d / 5 + 1) := le_mul_of_one_le_left (by positivity) hE
  have h4 : (3 / 5 : ℝ) ^ 10 ≤ 1 / 100 := by norm_num
  have h5 : (1 : ℝ) / 2 ^ 10 ≤ 1 / 1000 := by norm_num
  linarith

/-! ## Height `k + 2` -/

/-- **Few active children at one step of the window.** -/
theorem IsDaryTree.act_low_step (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} {L : ℕ} (hd : 1 ≤ d)
    {k : ℕ}
    (ih : ∀ c : Fin n, ht c = k + 1 → ∀ D₀ : Finset (Fin n), wkAt root par d 1 2 (k + 1) c D₀ →
      ∀ (m : ℕ) (hm : m ≤ L), (k + 1) * #(ownEdges root par c) ≤ m →
        Rqc.wordProb (ownW q root par c) L {γ | c ∉ localRun root par c (wordTake γ m hm) D₀} ≤ 13 / 25)
    {z : Fin n} (hz : ht z = k + 2) (D₀ : Finset (Fin n)) {G₀ : Finset (Fin n)}
    (hGsub : G₀ ⊆ daryChildren root par z) (hGwk : ∀ c ∈ G₀, wkAt root par d 1 2 (k + 1) c D₀)
    (hG₀ : 11 * d ≤ 20 * #G₀) {K : ℕ} (hK : 2000 * K ≤ 473 * d) {t : ℕ} (htL : t ≤ L)
    (ht2 : (2 * k + 3) * #(ownEdges root par z) ≤ 2 * t) :
    Rqc.wordProb (ownW q root par z) L {γ | starAct root par z (pathOf root par z γ D₀ t) < K} ≤
      #G₀ * Real.exp (-((d : ℝ) / 6)) + Real.exp (-(2 * (1 / 20 : ℝ) ^ 2 * #G₀)) := by
  have hset : {γ : Fin L → OwnGate root par z | starAct root par z (pathOf root par z γ D₀ t) < K} =
      {γ | starAct root par z (localRun root par z (wordTake γ t htL) D₀) < K} := by
    ext γ
    simp only [Set.mem_ofPred_eq, pathOf_eq γ D₀ htL]
  rw [hset]
  have hKR : (K : ℝ) ≤ (1 - 13 / 25 - 1 / 20) * #G₀ := by
    have h1 : (2000 : ℝ) * K ≤ 473 * d := by exact_mod_cast hK
    have h2 : (11 : ℝ) * d ≤ 20 * #G₀ := by exact_mod_cast hG₀
    linarith
  refine T.wordProb_low_le hn q hGsub D₀ htL (fun c => (k + 1) * #(ownEdges root par c)) (θ := 13 / 25)
    (δ := 1 / 20) (ε := Real.exp (-((d : ℝ) / 6))) (by norm_num) (by norm_num) (by norm_num) hKR ?_ ?_
  · intro c m' hm' hN
    have hc := hGsub c.2
    have hc1 : ht c.1 = k + 1 := by have := T.ht_child hc; omega
    exact ih c.1 hc1 (D₀ ∩ darySub par c.1) (wkAt_inter root par d 1 2 (k + 1) c.1 (hGwk c.1 c.2)) m' hm' hN
  · intro c hc _
    have hc1 : ht c = k + 1 := by have := T.ht_child hc; omega
    have hEc := T.card_ownEdges_child_ge hd hc hc1
    have hEz : (0 : ℝ) < #(ownEdges root par z) := by exact_mod_cast (T.ownEdges_nonempty hn z).card_pos
    obtain ⟨ha, hb⟩ := clock_arith (k := (k : ℝ)) (Ec := (#(ownEdges root par c) : ℝ))
      (Ez := (#(ownEdges root par z) : ℝ)) (t := (t : ℝ)) (d := (d : ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hEz (by exact_mod_cast ht2) (by exact_mod_cast hEc)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine (T.wordProb_prefCount_lt_le hn hc htL (N := (k + 1) * #(ownEdges root par c))
      (δ := 1 / (2 * (k : ℝ) + 3)) (by positivity) ?_ (by push_cast; exact ha)).trans ?_
    · rw [div_le_one (by positivity)]
      linarith
    · exact Real.exp_le_exp.2 (by linarith)

/-- **Activity at height `k + 2`**, from activity at height `k + 1`. -/
theorem IsDaryTree.act_step (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) {L : ℕ}
    (hB : ActBig n d L) {k : ℕ}
    (ih : ∀ c : Fin n, ht c = k + 1 → ∀ D₀ : Finset (Fin n), wkAt root par d 1 2 (k + 1) c D₀ →
      ∀ (m : ℕ) (hm : m ≤ L), (k + 1) * #(ownEdges root par c) ≤ m →
        Rqc.wordProb (ownW q root par c) L {γ | c ∉ localRun root par c (wordTake γ m hm) D₀} ≤ 13 / 25)
    {z : Fin n} (hz : ht z = k + 2) (D₀ : Finset (Fin n)) (hwk : wkAt root par d 1 2 (k + 2) z D₀)
    {m : ℕ} (hm : m ≤ L) (hmE : (k + 2) * #(ownEdges root par z) ≤ m) :
    Rqc.wordProb (ownW q root par z) L {γ | z ∉ localRun root par z (wordTake γ m hm) D₀} ≤ 13 / 25 := by
  classical
  obtain ⟨hd, hnexp, -⟩ := hB
  have hwk' := hwk
  simp only [wkAt] at hwk'
  obtain ⟨G₀, hGsub, hGwk, hG₀⟩ : ∃ G₀ : Finset (Fin n), G₀ ⊆ daryChildren root par z ∧
      (∀ c ∈ G₀, wkAt root par d 1 2 (k + 1) c D₀) ∧ 11 * d ≤ 20 * #G₀ :=
    ⟨_, filter_subset _ _, fun c hc => (mem_filter.1 hc).2, hwk'⟩
  have hG₀d : #G₀ ≤ d := (card_le_card hGsub).trans (T.card_daryChildren (by omega)).le
  have hW1 : #((darySub par z).erase root) + 1 ≤ n := by
    have h1 := card_le_card (erase_subset_erase root (subset_univ (darySub par z)))
    rw [card_erase_of_mem (mem_univ root), card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨W, hEW, hWn⟩ : ∃ W, #(ownEdges root par z) = 2 * W ∧ W + 1 ≤ n :=
    ⟨_, T.card_treeEdgesIn _, hW1⟩
  rw [hEW] at hmE
  have hWm : W ≤ m := by
    have : 2 * W ≤ (k + 2) * (2 * W) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨m₀, rfl⟩ : ∃ m₀, m = m₀ + W := ⟨m - W, by omega⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = 473 * d / 2000 := ⟨_, rfl⟩
  have hK1 : 473 * d ≤ 2000 * K + 1999 := by omega
  have hK2 : 2000 * K ≤ 473 * d := by omega
  have hKd : K ≤ d := by omega
  have hwin := T.off_window_le hn hq (by omega : 2 ≤ ht z) (by omega : 1 ≤ d) hKd D₀ hm
  have hrate := off_rate_le (W := W) hq hd hK1 hKd (E := ((#(ownEdges root par z) : ℕ) : ℝ))
    (by rw [hEW]; push_cast; ring) (by exact_mod_cast T.card_ownEdges_ge (by omega) (by omega))
  have hstep : ∀ s ∈ range (W + 1), Rqc.wordProb (ownW q root par z) L
      {γ | starAct root par z (pathOf root par z γ D₀ (m₀ + s)) < K} ≤
        #G₀ * Real.exp (-((d : ℝ) / 6)) + Real.exp (-(2 * (1 / 20 : ℝ) ^ 2 * #G₀)) := by
    intro s hs
    have hsW : s ≤ W := Nat.lt_succ_iff.mp (mem_range.1 hs)
    have hid : (2 * k + 3) * (2 * W) + 2 * W = 2 * ((k + 2) * (2 * W)) := by ring
    exact T.act_low_step hn (q := q) (by omega) ih hz D₀ hGsub hGwk hG₀ hK2 (by omega)
      (by rw [hEW]; omega)
  have hsum := sum_le_card_nsmul _ _ _ hstep
  rw [card_range, nsmul_eq_mul] at hsum
  -- numerics
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he4p := Real.exp_pos (-((d : ℝ) / 400))
  have he4 : Real.exp (-((d : ℝ) / 400)) ≤ 1 / 2000 := by nlinarith
  have hG₀dR : (#G₀ : ℝ) ≤ d := by exact_mod_cast hG₀d
  have hG₀R : (11 : ℝ) * d ≤ 20 * #G₀ := by exact_mod_cast hG₀
  have h6 : (#G₀ : ℝ) * Real.exp (-((d : ℝ) / 6)) ≤ Real.exp (-((d : ℝ) / 400)) / 6 :=
    (mul_le_mul_of_nonneg_right hG₀dR (Real.exp_pos _).le).trans (mul_exp_neg_sixth_le hdR)
  have hg : Real.exp (-(2 * (1 / 20 : ℝ) ^ 2 * #G₀)) ≤ Real.exp (-((d : ℝ) / 400)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hWnR : ((W + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hWn
  have hbr : ((W + 1 : ℕ) : ℝ) * (#G₀ * Real.exp (-((d : ℝ) / 6)) + Real.exp (-(2 * (1 / 20 : ℝ) ^ 2 * #G₀))) ≤
      n * (7 / 6 * Real.exp (-((d : ℝ) / 400))) :=
    mul_le_mul hWnR (by linarith) (by positivity) (by positivity)
  linarith

/-! ## The activity lemma -/

/-- Activity at height `k + 1`, by induction on `k`. -/
theorem IsDaryTree.act_off_succ (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) {L : ℕ}
    (hB : ActBig n d L) (k : ℕ) :
    ∀ z : Fin n, ht z = k + 1 → ∀ D₀ : Finset (Fin n), wkAt root par d 1 2 (k + 1) z D₀ →
      ∀ (m : ℕ) (hm : m ≤ L), (k + 1) * #(ownEdges root par z) ≤ m →
        Rqc.wordProb (ownW q root par z) L {γ | z ∉ localRun root par z (wordTake γ m hm) D₀} ≤ 13 / 25 := by
  induction k with
  | zero =>
    intro z hz D₀ hwk m hm hmE
    exact T.act_star hn hq hB hz D₀ hwk hm hmE
  | succ k ih =>
    intro z hz D₀ hwk m hm hmE
    exact T.act_step hn hq hB ih hz D₀ hwk hm hmE

/-- **Weakly good sites are active.** Under `ActBig n d L` (`1000 ≤ d`, `n exp (-d / 400) ≤ 1 / 1000`,
`L ≤ 2 ^ (d / 2)`): for `1 ≤ j`, a site `z` of height `j`, a configuration `D₀` at which `z` is weakly good
(`wkAt root par d 1 2 j z D₀`), and `j E_z ≤ m ≤ L` with `E_z = #(ownEdges root par z)`, the probability over
own-gate words of `z` of length `L` that `z` is inactive after the first `m` gates, started from `D₀`, is at most
`13 / 25`. -/
theorem IsDaryTree.act_off_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) {L : ℕ}
    (hB : ActBig n d L) {j : ℕ} (hj : 1 ≤ j) {z : Fin n} (hz : ht z = j) (D₀ : Finset (Fin n))
    (hwk : wkAt root par d 1 2 j z D₀) {m : ℕ} (hm : m ≤ L) (hmE : j * #(ownEdges root par z) ≤ m) :
    Rqc.wordProb (ownW q root par z) L {γ | z ∉ localRun root par z (wordTake γ m hm) D₀} ≤ 13 / 25 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact T.act_off_succ hn hq hB k z hz D₀ hwk m hm hmE

end StrongDesign

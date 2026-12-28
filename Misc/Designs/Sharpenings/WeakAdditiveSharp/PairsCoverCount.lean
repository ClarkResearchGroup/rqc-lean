import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsDefs
import RqcLean.Analysis.Harmonic

/-!
# Random pairs without one-site gates: covering probabilities

`covP k U` is the probability that `k` independent uniformly random pairs of the `n` sites touch every site of `U`. A list of
pairs is good if before each of its pairs, with `j` pairs still to come (that pair included), at most `ε j` sites are still to
be touched. Along a good list the law of the next pair, conditioned on the event that all sites are touched, is close to the
uniform law (`covP_ratio`). This file shows that almost all covering lists are good.

`good ε U S` is the indicator of the event that `S` touches every site of `U` and is good.

## Main results

* `mean_rest`: the mean of a function of the untouched part of `U` is given by the recursion `hits`.
* `covP_ratio`: `(k + 1 - |U|) covP (k + 1) U ≤ (k + 1) covP k U`.
* `misses_le`: the cost of not touching one given site.
* `covP_two_le`: leaving out two sites changes the covering probability by a factor of at most two.
* `late_mean_le`: a covering list rarely touches a site for the first time in its second half.
* `exists_good_mass`: almost all covering lists are good, at the gate count `pairCount q η n`.
-/

open Finset

noncomputable section

namespace StrongDesign.WeakPairs.Cover

open StrongKDesign

variable {n : ℕ}

/-! ## The mean over a random pair -/

/-- The mean over a uniformly random pair of sites. -/
def pairAvg (F : Edge n → ℝ) : ℝ := ∑ e, unifW n e * F e

theorem pairAvg_mono {F G : Edge n → ℝ} (h : ∀ e, F e ≤ G e) : pairAvg F ≤ pairAvg G :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (unifW_nonneg' e)

theorem pairAvg_nonneg {F : Edge n → ℝ} (h : ∀ e, 0 ≤ F e) : 0 ≤ pairAvg F :=
  sum_nonneg fun e _ => mul_nonneg (unifW_nonneg' e) (h e)

theorem pairAvg_add (F G : Edge n → ℝ) : pairAvg (fun e => F e + G e) = pairAvg F + pairAvg G := by
  unfold pairAvg
  rw [← sum_add_distrib]
  exact sum_congr rfl fun e _ => mul_add _ _ _

theorem pairAvg_sub (F G : Edge n → ℝ) : pairAvg (fun e => F e - G e) = pairAvg F - pairAvg G := by
  unfold pairAvg
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun e _ => mul_sub _ _ _

theorem pairAvg_const_mul (c : ℝ) (F : Edge n → ℝ) : pairAvg (fun e => c * F e) = c * pairAvg F := by
  unfold pairAvg
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by ring

theorem pairAvg_const (hn : 2 ≤ n) (c : ℝ) : pairAvg (fun _ : Edge n => c) = c := by
  unfold pairAvg
  rw [← sum_mul, sum_unifW hn, one_mul]

theorem pairAvg_zero : pairAvg (fun _ : Edge n => (0 : ℝ)) = 0 :=
  sum_eq_zero fun _ _ => mul_zero _

theorem pairAvg_comm (F : Edge n → Edge n → ℝ) :
    pairAvg (fun e => pairAvg fun e' => F e e') = pairAvg fun e' => pairAvg fun e => F e e' := by
  unfold pairAvg
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_congr rfl fun e' _ => by ring

/-! ## Lists of random pairs -/

section Mean

variable (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1)

theorem mean_pairs_zero (f : List (Edge n) → ℝ) : (randomEdges (unifW n) h0 h1 0).mean f = f [] :=
  RandomSchedule.mean_concat_nil f

/-- The first pair of a list of random pairs. -/
theorem mean_pairs_succ (k : ℕ) (f : List (Edge n) → ℝ) : (randomEdges (unifW n) h0 h1 (k + 1)).mean f =
    pairAvg fun e => (randomEdges (unifW n) h0 h1 k).mean fun S => f (e :: S) :=
  RandomSchedule.mean_concat_cons (edgeBlock (unifW n) h0 h1) (List.replicate k (edgeBlock (unifW n) h0 h1)) f

/-- Only lists with `k` elements matter. -/
theorem mean_pairs_mono (k : ℕ) : ∀ {f g : List (Edge n) → ℝ}, (∀ S, S.length = k → f S ≤ g S) →
    (randomEdges (unifW n) h0 h1 k).mean f ≤ (randomEdges (unifW n) h0 h1 k).mean g := by
  induction k with
  | zero =>
    intro f g h
    rw [mean_pairs_zero, mean_pairs_zero]
    exact h [] rfl
  | succ k ih =>
    intro f g h
    rw [mean_pairs_succ, mean_pairs_succ]
    exact pairAvg_mono fun e => ih fun S hS => h (e :: S) (by rw [List.length_cons, hS])

end Mean

/-! ## Removing the two sites of a pair -/

/-- `v` is one of the two sites of `e`. -/
abbrev Ends (v : Fin n) (e : Edge n) : Prop := e.1.1 = v ∨ e.1.2 = v

/-- The set `U` without the two sites of `e`. -/
def del (U : Finset (Fin n)) (e : Edge n) : Finset (Fin n) := (U.erase e.1.1).erase e.1.2

theorem mem_del {U : Finset (Fin n)} {e : Edge n} {k : Fin n} : k ∈ del U e ↔ k ∈ U ∧ ¬ Ends k e := by
  unfold del
  rw [mem_erase, mem_erase]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h3, fun h => h.elim (fun h => h2 h.symm) fun h => h1 h.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h2 (Or.inr h.symm), fun h => h2 (Or.inl h.symm), h1⟩

theorem del_subset (U : Finset (Fin n)) (e : Edge n) : del U e ⊆ U := fun _ hk => (mem_del.1 hk).1

theorem del_mono {U U' : Finset (Fin n)} (h : U ⊆ U') (e : Edge n) : del U e ⊆ del U' e := fun _ hk =>
  mem_del.2 ⟨h (mem_del.1 hk).1, (mem_del.1 hk).2⟩

theorem del_comm (U : Finset (Fin n)) (e e' : Edge n) : del (del U e) e' = del (del U e') e := by
  ext k
  rw [mem_del, mem_del, mem_del, mem_del]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, h2⟩

theorem del_insert_of_ends {u : Fin n} {e : Edge n} (h : Ends u e) (W : Finset (Fin n)) :
    del (insert u W) e = del W e := by
  ext k
  rw [mem_del, mem_del, mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.resolve_left fun h3 => h2 ?_, h2⟩
    rw [h3]
    exact h
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inr h1, h2⟩

theorem del_insert_of_not {u : Fin n} {e : Edge n} (h : ¬ Ends u e) (W : Finset (Fin n)) :
    del (insert u W) e = insert u (del W e) := by
  ext k
  rw [mem_del, mem_insert, mem_insert, mem_del]
  constructor
  · rintro ⟨h1, h2⟩
    exact h1.elim Or.inl fun h3 => Or.inr ⟨h3, h2⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · refine ⟨Or.inl h1, ?_⟩
      rw [h1]
      exact h
    · exact ⟨Or.inr h1, h2⟩

/-! ## A pair touches a given site -/

/-- The probability `1 - 2/n` that a random pair does not contain a given site. -/
def bet (n : ℕ) : ℝ := 1 - 2 / n

theorem bet_nonneg (hn : 2 ≤ n) : 0 ≤ bet n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold bet
  rw [sub_nonneg, div_le_one (by linarith only [hn'])]
  exact hn'

theorem bet_pos (hn : 3 ≤ n) : 0 < bet n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold bet
  rw [sub_pos, div_lt_one (by linarith only [hn'])]
  linarith only [hn']

theorem bet_le_one (n : ℕ) : bet n ≤ 1 := by
  have h : (0 : ℝ) ≤ 2 / n := by positivity
  unfold bet
  linarith only [h]

theorem bet_pow_le (hn : 2 ≤ n) (m : ℕ) : bet n ^ m ≤ Real.exp (-(2 * m / n)) :=
  calc bet n ^ m ≤ Real.exp (-(2 / n)) ^ m :=
        pow_le_pow_left₀ (bet_nonneg hn) (Real.one_sub_le_exp_neg _) m
    _ = Real.exp (-(2 * m / n)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

/-- The indicator of `v ∈ e`. -/
def touchInd (v : Fin n) (e : Edge n) : ℝ := if Ends v e then 1 else 0

private theorem sum_touch (v : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else if i = v ∨ j = v then 1 else 0) = 2 * (n - 1) := by
  have h : ∀ i j : Fin n, (if i = j then (0 : ℝ) else if i = v ∨ j = v then 1 else 0) =
      (if i = v then 1 else 0) + (if j = v then 1 else 0) - (if i = j then (if i = v then 2 else 0) else 0) := by
    intro i j
    by_cases h1 : i = j
    · rw [← h1, ite_eq_left (rfl : i = i), ite_eq_left (rfl : i = i)]
      by_cases h2 : i = v
      · rw [ite_eq_left h2, ite_eq_left h2]
        norm_num
      · rw [ite_eq_right h2, ite_eq_right h2]
        norm_num
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : i = v
      · have h3 : ¬ j = v := fun h => h1 (h2.trans h.symm)
        rw [ite_eq_left (Or.inl h2 : i = v ∨ j = v), ite_eq_left h2, ite_eq_right h3]
        norm_num
      · by_cases h3 : j = v
        · rw [ite_eq_left (Or.inr h3 : i = v ∨ j = v), ite_eq_right h2, ite_eq_left h3]
          norm_num
        · rw [ite_eq_right (fun h => h.elim h2 h3 : ¬ (i = v ∨ j = v)), ite_eq_right h2, ite_eq_right h3]
          norm_num
  have a0 : ∀ c : ℝ, (∑ i : Fin n, if i = v then c else 0) = c := fun c => by
    rw [sum_ite_eq' univ v, ite_eq_left (mem_univ v)]
  have a2 : (∑ _i : Fin n, ∑ j : Fin n, if j = v then (1 : ℝ) else 0) = n := by
    rw [a0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have a1 : (∑ i : Fin n, ∑ _j : Fin n, if i = v then (1 : ℝ) else 0) = n := sum_comm.trans a2
  have a3 : (∑ i : Fin n, ∑ j : Fin n, if i = j then (if i = v then (2 : ℝ) else 0) else 0) = 2 := by
    refine (sum_congr rfl fun i _ => ?_).trans (a0 2)
    rw [sum_ite_eq univ i, ite_eq_left (mem_univ i)]
  calc (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else if i = v ∨ j = v then 1 else 0)
      = ∑ i : Fin n, ∑ j : Fin n, ((if i = v then (1 : ℝ) else 0) + (if j = v then 1 else 0) -
          (if i = j then (if i = v then 2 else 0) else 0)) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j
    _ = (∑ i : Fin n, ∑ _j : Fin n, if i = v then (1 : ℝ) else 0) +
          (∑ _i : Fin n, ∑ j : Fin n, if j = v then (1 : ℝ) else 0) -
          ∑ i : Fin n, ∑ j : Fin n, if i = j then (if i = v then (2 : ℝ) else 0) else 0 := by
        simp only [sum_add_distrib, sum_sub_distrib]
    _ = 2 * (n - 1) := by
        rw [a1, a2, a3]
        ring

/-- A random pair contains the site `v` with probability `2/n`. -/
theorem pairAvg_touch (hn : 2 ≤ n) (v : Fin n) : pairAvg (fun e => touchInd v e) = 2 / n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by linarith only [hn']
    exact this.ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn']
    exact this.ne'
  have h1 : ∑ e : Edge n, touchInd v e = 2 * ((n : ℝ) - 1) := by
    have h2 := sum_edge (n := n) (fun i j => if i = j then (0 : ℝ) else if i = v ∨ j = v then 1 else 0)
      (fun i => ite_eq_left rfl)
    have h3 : ∀ e : Edge n, touchInd v e =
        if e.1.1 = e.1.2 then (0 : ℝ) else if e.1.1 = v ∨ e.1.2 = v then 1 else 0 := fun e =>
      (ite_eq_right e.2).symm
    exact (sum_congr rfl fun e _ => h3 e).trans (h2.trans (sum_touch v))
  have h4 : pairAvg (fun e => touchInd v e) = 1 / ((n : ℝ) * (n - 1)) * ∑ e : Edge n, touchInd v e :=
    (mul_sum univ (fun e : Edge n => touchInd v e) (1 / ((n : ℝ) * (n - 1)))).symm
  rw [h4, h1, one_div, ← div_eq_inv_mul, div_eq_div_iff (mul_ne_zero hn0 hn1) hn0]
  ring

/-! ## The recursions -/

/-- The mean of `f` at the part of `U` that `k` random pairs leave untouched. -/
def hits (f : Finset (Fin n) → ℝ) : ℕ → Finset (Fin n) → ℝ
  | 0, U => f U
  | k + 1, U => pairAvg fun e => hits f k (del U e)

/-- The same mean, on the event that none of the pairs contains `v`. -/
def misses (v : Fin n) (f : Finset (Fin n) → ℝ) : ℕ → Finset (Fin n) → ℝ
  | 0, U => f U
  | k + 1, U => pairAvg fun e => if Ends v e then 0 else misses v f k (del U e)

/-- The mean of `f` after one pair, on the event that the pair contains `u`. -/
def touch (u : Fin n) (f : Finset (Fin n) → ℝ) (U : Finset (Fin n)) : ℝ :=
  pairAvg fun e => if Ends u e then f (del U e) else 0

/-- The indicator of the empty set. -/
def covInd (U : Finset (Fin n)) : ℝ := if U = ∅ then 1 else 0

/-- The probability that `k` random pairs touch every site of `U`. -/
def covP (k : ℕ) (U : Finset (Fin n)) : ℝ := hits covInd k U

theorem hits_succ (f : Finset (Fin n) → ℝ) (k : ℕ) (U : Finset (Fin n)) :
    hits f (k + 1) U = pairAvg fun e => hits f k (del U e) := rfl

theorem misses_succ (v : Fin n) (f : Finset (Fin n) → ℝ) (k : ℕ) (U : Finset (Fin n)) :
    misses v f (k + 1) U = pairAvg fun e => if Ends v e then 0 else misses v f k (del U e) := rfl

theorem covP_succ (k : ℕ) (U : Finset (Fin n)) : covP (k + 1) U = pairAvg fun e => covP k (del U e) := rfl

theorem covInd_nonneg (U : Finset (Fin n)) : 0 ≤ covInd U := by
  unfold covInd
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem covInd_le_one (U : Finset (Fin n)) : covInd U ≤ 1 := by
  unfold covInd
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem covInd_antitone : Antitone (covInd : Finset (Fin n) → ℝ) := by
  intro U U' h
  by_cases h' : U' = ∅
  · have h1 : U ⊆ ∅ := fun k hk => by
      have h2 : k ∈ U' := (show U ⊆ U' from h) hk
      rw [h'] at h2
      exact h2
    have h3 : U = ∅ := subset_empty.1 h1
    exact le_of_eq (by rw [h', h3])
  · exact (ite_eq_right h' : covInd U' = 0).le.trans (covInd_nonneg U)

section Recursion

variable {f : Finset (Fin n) → ℝ}

theorem hits_nonneg (h0 : ∀ U, 0 ≤ f U) (k : ℕ) : ∀ U, 0 ≤ hits f k U := by
  induction k with
  | zero => exact h0
  | succ k ih => exact fun U => pairAvg_nonneg fun e => ih (del U e)

theorem hits_antitone (hf : Antitone f) (k : ℕ) : Antitone (hits f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact fun U U' h => pairAvg_mono fun e => ih (del_mono h e)

theorem hits_le_succ (hn : 2 ≤ n) (hf : Antitone f) (k : ℕ) (U : Finset (Fin n)) :
    hits f k U ≤ hits f (k + 1) U := by
  have h : pairAvg (fun _ : Edge n => hits f k U) ≤ pairAvg fun e => hits f k (del U e) :=
    pairAvg_mono fun e => hits_antitone hf k (del_subset U e)
  rw [pairAvg_const hn] at h
  exact h

theorem hits_le_one (hn : 2 ≤ n) (h1 : ∀ U, f U ≤ 1) (k : ℕ) : ∀ U, hits f k U ≤ 1 := by
  induction k with
  | zero => exact h1
  | succ k ih => exact fun U => (pairAvg_mono fun e => ih (del U e)).trans_eq (pairAvg_const hn 1)

theorem misses_nonneg (h0 : ∀ U, 0 ≤ f U) (v : Fin n) (k : ℕ) : ∀ U, 0 ≤ misses v f k U := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    refine fun U => pairAvg_nonneg fun e => ?_
    split_ifs
    · exact le_rfl
    · exact ih (del U e)

theorem touch_nonneg (h0 : ∀ U, 0 ≤ f U) (u : Fin n) (U : Finset (Fin n)) : 0 ≤ touch u f U := by
  refine pairAvg_nonneg fun e => ?_
  split_ifs
  · exact h0 (del U e)
  · exact le_rfl

theorem touch_antitone (hf : Antitone f) (u : Fin n) : Antitone (touch u f) := by
  intro U U' h
  refine pairAvg_mono fun e => ?_
  split_ifs
  · exact hf (del_mono h e)
  · exact le_rfl

/-- Pairs are independent, and removing their sites commutes. -/
theorem pairAvg_touch_del (u : Fin n) (f : Finset (Fin n) → ℝ) (W : Finset (Fin n)) :
    pairAvg (fun e => touch u f (del W e)) = touch u (fun W' => pairAvg fun e => f (del W' e)) W := by
  refine (pairAvg_comm fun e e' => if Ends u e' then f (del (del W e) e') else 0).trans ?_
  refine congrArg pairAvg (funext fun e' => ?_)
  by_cases h : Ends u e'
  · have h3 : (fun e : Edge n => if Ends u e' then f (del (del W e) e') else 0) =
        fun e => f (del (del W e') e) := funext fun e => by rw [ite_eq_left h, del_comm]
    have h4 : (if Ends u e' then pairAvg (fun e => f (del (del W e') e)) else 0) =
        pairAvg fun e => f (del (del W e') e) := ite_eq_left h
    exact (congrArg pairAvg h3).trans h4.symm
  · have h3 : (fun e : Edge n => if Ends u e' then f (del (del W e) e') else 0) = fun _ => (0 : ℝ) :=
      funext fun e => ite_eq_right h
    have h4 : (if Ends u e' then pairAvg (fun e => f (del (del W e') e)) else 0) = 0 := ite_eq_right h
    exact (congrArg pairAvg h3).trans (pairAvg_zero.trans h4.symm)

/-- **One pair that misses `v`.** The factor `bet n` is gained although the pair may remove sites of `W`. -/
theorem step_le (hn : 2 ≤ n) (h0 : ∀ U, 0 ≤ f U) (hf : Antitone f) (v : Fin n) (W : Finset (Fin n)) :
    pairAvg (fun e => if Ends v e then 0 else bet n ^ (W.card - (del W e).card) * f (del W e)) ≤
      bet n * pairAvg fun e => f (del W e) := by
  have hb0 := bet_nonneg hn
  have hb1 := bet_le_one n
  have h2 := h0 W
  have key : ∀ e : Edge n, (if Ends v e then 0 else bet n ^ (W.card - (del W e).card) * f (del W e)) +
      bet n * f W * touchInd v e ≤ bet n * f (del W e) + (1 - bet n) * f W * (1 - touchInd v e) := by
    intro e
    have h1 : f W ≤ f (del W e) := hf (del_subset W e)
    by_cases he : Ends v e
    · have ht : touchInd v e = 1 := ite_eq_left he
      rw [ht, ite_eq_left he]
      have h3 := mul_le_mul_of_nonneg_left h1 hb0
      linarith only [h3]
    · have ht : touchInd v e = 0 := ite_eq_right he
      rw [ht, ite_eq_right he]
      by_cases hW : del W e = W
      · rw [hW, Nat.sub_self, pow_zero]
        exact le_of_eq (by ring)
      · have h3 : (del W e).card < W.card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨del_subset W e, hW⟩)
        have h4 : bet n ^ (W.card - (del W e).card) ≤ bet n :=
          (pow_le_pow_of_le_one hb0 hb1 (by omega : 1 ≤ W.card - (del W e).card)).trans_eq (pow_one _)
        have h5 := mul_le_mul_of_nonneg_right h4 (h0 (del W e))
        have h6 := mul_nonneg (sub_nonneg.2 hb1) h2
        linarith only [h5, h6]
  have e1 : pairAvg (fun e => (if Ends v e then 0 else bet n ^ (W.card - (del W e).card) * f (del W e)) +
      bet n * f W * touchInd v e) =
        pairAvg (fun e => if Ends v e then 0 else bet n ^ (W.card - (del W e).card) * f (del W e)) +
          bet n * f W * (2 / n) := by
    rw [pairAvg_add, pairAvg_const_mul, pairAvg_touch hn]
  have e2 : pairAvg (fun e => bet n * f (del W e) + (1 - bet n) * f W * (1 - touchInd v e)) =
      bet n * pairAvg (fun e => f (del W e)) + (1 - bet n) * f W * (1 - 2 / n) := by
    rw [pairAvg_add, pairAvg_const_mul, pairAvg_const_mul, pairAvg_sub, pairAvg_const hn, pairAvg_touch hn]
  have h := e1.symm.trans_le ((pairAvg_mono key).trans_eq e2)
  have hk : (2 : ℝ) / n = 1 - bet n := by
    unfold bet
    ring
  rw [hk] at h
  linarith only [h]

/-- `step_le`, with a bound for the later pairs. -/
theorem avoid_le (hn : 2 ≤ n) (h0 : ∀ U, 0 ≤ f U) (hf : Antitone f) {m : Finset (Fin n) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ W, bet n ^ W.card * m W ≤ c * f W) (v : Fin n) (W : Finset (Fin n)) :
    bet n ^ W.card * pairAvg (fun e => if Ends v e then 0 else m (del W e)) ≤
      c * (bet n * pairAvg fun e => f (del W e)) := by
  have hb0 := bet_nonneg hn
  have h1 : ∀ e : Edge n, bet n ^ W.card * (if Ends v e then 0 else m (del W e)) ≤
      c * (if Ends v e then 0 else bet n ^ (W.card - (del W e).card) * f (del W e)) := by
    intro e
    by_cases he : Ends v e
    · rw [ite_eq_left he, ite_eq_left he]
      exact le_of_eq (by rw [mul_zero, mul_zero])
    · rw [ite_eq_right he, ite_eq_right he]
      have h2 : W.card - (del W e).card + (del W e).card = W.card :=
        Nat.sub_add_cancel (card_le_card (del_subset W e))
      have h3 : bet n ^ W.card = bet n ^ (W.card - (del W e).card) * bet n ^ (del W e).card := by
        rw [← pow_add, h2]
      have h4 := mul_le_mul_of_nonneg_left (h (del W e)) (pow_nonneg hb0 (W.card - (del W e).card))
      rw [h3]
      linarith only [h4]
  calc bet n ^ W.card * pairAvg (fun e => if Ends v e then 0 else m (del W e))
      = pairAvg fun e => bet n ^ W.card * (if Ends v e then 0 else m (del W e)) := (pairAvg_const_mul _ _).symm
    _ ≤ pairAvg fun e => c * (if Ends v e then 0 else bet n ^ (W.card - (del W e).card) * f (del W e)) :=
        pairAvg_mono h1
    _ = c * pairAvg (fun e => if Ends v e then 0 else bet n ^ (W.card - (del W e).card) * f (del W e)) :=
        pairAvg_const_mul _ _
    _ ≤ c * (bet n * pairAvg fun e => f (del W e)) := mul_le_mul_of_nonneg_left (step_le hn h0 hf v W) hc

/-- **The cost of missing one site** in `k` pairs. -/
theorem misses_le (hn : 2 ≤ n) (h0 : ∀ U, 0 ≤ f U) (hf : Antitone f) (v : Fin n) (k : ℕ) :
    ∀ W, bet n ^ W.card * misses v f k W ≤ bet n ^ k * hits f k W := by
  have hb0 := bet_nonneg hn
  induction k with
  | zero =>
    intro W
    rw [pow_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_one₀ hb0 (bet_le_one n)) (h0 W)
  | succ k ih =>
    intro W
    have h1 := avoid_le hn (hits_nonneg h0 k) (hits_antitone hf k) (pow_nonneg hb0 k) ih v W
    rw [misses_succ, hits_succ, pow_succ, mul_assoc]
    exact h1

end Recursion

/-! ## The covering probability -/

theorem covP_nonneg (k : ℕ) (U : Finset (Fin n)) : 0 ≤ covP k U := hits_nonneg covInd_nonneg k U

theorem covP_le_one (hn : 2 ≤ n) (k : ℕ) (U : Finset (Fin n)) : covP k U ≤ 1 := hits_le_one hn covInd_le_one k U

theorem covP_antitone (k : ℕ) : Antitone (covP k : Finset (Fin n) → ℝ) := hits_antitone covInd_antitone k

theorem covP_le_succ (hn : 2 ≤ n) (k : ℕ) (U : Finset (Fin n)) : covP k U ≤ covP (k + 1) U :=
  hits_le_succ hn covInd_antitone k U

/-- **One more pair** raises the covering probability by a factor of at most `(k + 1)/(k + 1 - |U|)`. -/
theorem covP_ratio (hn : 2 ≤ n) (k : ℕ) : ∀ U : Finset (Fin n),
    ((k : ℝ) + 1 - U.card) * covP (k + 1) U ≤ (k + 1) * covP k U := by
  induction k with
  | zero =>
    intro U
    have h1 := covP_le_one hn (0 + 1) U
    have h2 := covP_nonneg (0 + 1) U
    have h3 := covP_nonneg 0 U
    rw [Nat.cast_zero]
    by_cases hU : U = ∅
    · have h4 : covP 0 U = 1 := ite_eq_left hU
      have h5 : ((U.card : ℕ) : ℝ) = 0 := by rw [hU, card_empty, Nat.cast_zero]
      rw [h4, h5]
      linarith only [h1]
    · have h4 : 1 ≤ U.card := card_pos.2 (nonempty_iff_ne_empty.2 hU)
      have h5 : (1 : ℝ) ≤ U.card := by exact_mod_cast h4
      have h6 := mul_nonneg (sub_nonneg.2 h5) h2
      linarith only [h3, h6]
  | succ k ih =>
    intro U
    have key : ∀ e : Edge n, ((k : ℝ) + 2 - U.card) * covP (k + 1) (del U e) ≤
        ((k : ℝ) + 1) * covP k (del U e) + covP (k + 1) U := by
      intro e
      have h1 := ih (del U e)
      by_cases h : del U e = U
      · rw [h] at h1 ⊢
        linarith only [h1]
      · have h2 : (del U e).card + 1 ≤ U.card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨del_subset U e, h⟩)
        have h2' : ((del U e).card : ℝ) + 1 ≤ U.card := by exact_mod_cast h2
        have h3 := mul_nonneg (sub_nonneg.2 h2') (covP_nonneg (k + 1) (del U e))
        have h4 := covP_nonneg (k + 1) U
        linarith only [h1, h3, h4]
    have e1 : pairAvg (fun e => ((k : ℝ) + 2 - U.card) * covP (k + 1) (del U e)) =
        ((k : ℝ) + 2 - U.card) * covP (k + 1 + 1) U := pairAvg_const_mul _ _
    have e2 : pairAvg (fun e => ((k : ℝ) + 1) * covP k (del U e) + covP (k + 1) U) =
        ((k : ℝ) + 1) * covP (k + 1) U + covP (k + 1) U := by
      rw [pairAvg_add, pairAvg_const_mul, pairAvg_const hn, ← covP_succ]
    have h5 := e1.symm.trans_le ((pairAvg_mono key).trans_eq e2)
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [h5]

/-- If `|U| ≤ ε (k + 1)`, one more pair changes the covering probability by a factor of at most `1/(1 - ε)`. -/
theorem covP_ratio' (hn : 2 ≤ n) {k : ℕ} {U : Finset (Fin n)} {ε : ℝ} (h : (U.card : ℝ) ≤ ε * (k + 1)) :
    (1 - ε) * covP (k + 1) U ≤ covP k U := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 := covP_ratio hn k U
  have h2 := mul_nonneg (sub_nonneg.2 h) (covP_nonneg (k + 1) U)
  refine le_of_mul_le_mul_left ?_ hk
  linarith only [h1, h2]

/-! ## Leaving out two sites -/

/-- One more site to touch: either it is touched, or all pairs miss it. -/
theorem hits_insert_le (u : Fin n) (k : ℕ) : ∀ W : Finset (Fin n),
    covP k W ≤ covP k (insert u W) + misses u covInd k W := by
  induction k with
  | zero => exact fun W => le_add_of_nonneg_left (covInd_nonneg (insert u W))
  | succ k ih =>
    intro W
    have key : ∀ e : Edge n, covP k (del W e) ≤
        covP k (del (insert u W) e) + (if Ends u e then 0 else misses u covInd k (del W e)) := by
      intro e
      by_cases he : Ends u e
      · exact le_of_eq (by rw [ite_eq_left he, add_zero, del_insert_of_ends he])
      · rw [ite_eq_right he, del_insert_of_not he]
        exact ih (del W e)
    rw [covP_succ, covP_succ, misses_succ]
    exact (pairAvg_mono key).trans_eq (pairAvg_add _ _)

private theorem misses_covInd_le (hn : 3 ≤ n) {k : ℕ} (hk : n ≤ k) (v : Fin n) (W : Finset (Fin n)) :
    misses v covInd k W ≤ bet n ^ (k - n) * covP k W := by
  have hb := bet_pos hn
  have h1 : bet n ^ W.card * misses v covInd k W ≤ bet n ^ k * covP k W :=
    misses_le (by omega) covInd_nonneg covInd_antitone v k W
  have h2 : bet n ^ n ≤ bet n ^ W.card := pow_le_pow_of_le_one hb.le (bet_le_one n) (card_finset_fin_le W)
  have h3 := mul_le_mul_of_nonneg_right h2 (misses_nonneg covInd_nonneg v k W)
  have h4 : bet n ^ k = bet n ^ n * bet n ^ (k - n) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  refine le_of_mul_le_mul_left ?_ (pow_pos hb n)
  rw [h4] at h1
  linarith only [h1, h3]

/-- **Leaving out the two sites of one pair** costs a factor of at most two. -/
theorem covP_two_le (hn : 3 ≤ n) {k : ℕ} (hk : n ≤ k) (hb : 2 * bet n ^ (k - n) ≤ 1 / 2) (e : Edge n) :
    covP k (del univ e) ≤ 2 * covP (n := n) (k + 1) univ := by
  have hu : insert e.1.1 (insert e.1.2 (del univ e)) = (univ : Finset (Fin n)) := by
    refine eq_univ_of_forall fun i => ?_
    rw [mem_insert, mem_insert, mem_del]
    by_cases h : Ends i e
    · exact h.elim (fun h => Or.inl h.symm) fun h => Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨mem_univ i, h⟩)
  have h1 := hits_insert_le e.1.2 k (del univ e)
  have h2 := hits_insert_le e.1.1 k (insert e.1.2 (del univ e))
  rw [hu] at h2
  have h3 := misses_covInd_le hn hk e.1.2 (del univ e)
  have h4 := misses_covInd_le hn hk e.1.1 (insert e.1.2 (del univ e))
  have h5 : covP k (insert e.1.2 (del univ e)) ≤ covP k (del univ e) := covP_antitone k (subset_insert _ _)
  have h6 := mul_le_mul_of_nonneg_left h5 (pow_nonneg (bet_pos hn).le (k - n))
  have h7 := mul_le_mul_of_nonneg_right hb (covP_nonneg k (del univ e))
  have h8 := covP_le_succ (by omega : 2 ≤ n) k (univ : Finset (Fin n))
  linarith only [h1, h2, h3, h4, h6, h7, h8]

/-! ## The untouched part of a set -/

theorem mem_unt {S : List (Edge n)} {k : Fin n} : k ∈ untouched S ↔ ∀ e ∈ S, e.1.1 ≠ k ∧ e.1.2 ≠ k := by
  simp [untouched]

/-- The part of `U` that the list leaves untouched. -/
def rest : Finset (Fin n) → List (Edge n) → Finset (Fin n)
  | U, [] => U
  | U, e :: S => rest (del U e) S

theorem mem_rest {k : Fin n} (S : List (Edge n)) : ∀ {U : Finset (Fin n)}, k ∈ rest U S ↔ k ∈ U ∧ k ∈ untouched S := by
  induction S with
  | nil =>
    intro U
    have h : k ∈ untouched ([] : List (Edge n)) := mem_unt.2 fun e he => absurd he (by simp)
    exact ⟨fun h1 => ⟨h1, h⟩, fun h1 => h1.1⟩
  | cons e S ih =>
    intro U
    have h : k ∈ rest U (e :: S) ↔ k ∈ del U e ∧ k ∈ untouched S := ih
    rw [h, mem_del]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, mem_unt.2 (List.forall_mem_cons.2
        ⟨⟨fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩, mem_unt.1 h3⟩)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := List.forall_mem_cons.1 (mem_unt.1 h2)
      exact ⟨⟨h1, fun h => h.elim h3.1 h3.2⟩, mem_unt.2 h4⟩

theorem rest_univ (S : List (Edge n)) : rest univ S = untouched S := by
  ext k
  rw [mem_rest]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ k, h⟩⟩

theorem rest_mono {U U' : Finset (Fin n)} (h : U ⊆ U') (S : List (Edge n)) : rest U S ⊆ rest U' S := fun _ hk =>
  (mem_rest S).2 ⟨h ((mem_rest S).1 hk).1, ((mem_rest S).1 hk).2⟩

/-- The mean of a function of the untouched part of `U`. -/
theorem mean_rest (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1) (f : Finset (Fin n) → ℝ) (k : ℕ) :
    ∀ U : Finset (Fin n), (randomEdges (unifW n) h0 h1 k).mean (fun S => f (rest U S)) = hits f k U := by
  induction k with
  | zero => exact fun U => mean_pairs_zero h0 h1 _
  | succ k ih =>
    intro U
    rw [mean_pairs_succ, hits_succ]
    exact congrArg pairAvg (funext fun e => ih (del U e))

/-- `coverMass` of random pairs. -/
theorem coverMass_eq (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1) (T : ℕ) :
    coverMass (randomEdges (unifW n) h0 h1 T) = covP (n := n) T univ := by
  refine Eq.trans ?_ (mean_rest h0 h1 covInd T univ)
  exact congrArg (randomEdges (unifW n) h0 h1 T).mean (funext fun S => (congrArg covInd (rest_univ S)).symm)

/-! ## Good lists -/

/-- The indicator of the lists that touch every site of `U` and are good: before each pair, at most `ε` times the number of
the pairs to come (this one included) are still to be touched. -/
def good (ε : ℝ) : Finset (Fin n) → List (Edge n) → ℝ
  | U, [] => covInd U
  | U, e :: S => if (U.card : ℝ) ≤ ε * (S.length + 1) then good ε (del U e) S else 0

theorem good_cons (ε : ℝ) (U : Finset (Fin n)) (e : Edge n) (S : List (Edge n)) :
    good ε U (e :: S) = if (U.card : ℝ) ≤ ε * (S.length + 1) then good ε (del U e) S else 0 := rfl

theorem good_nonneg (ε : ℝ) (S : List (Edge n)) : ∀ U, 0 ≤ good ε U S := by
  induction S with
  | nil => exact covInd_nonneg
  | cons e S ih =>
    intro U
    rw [good_cons]
    split_ifs
    · exact ih (del U e)
    · exact le_rfl

theorem good_le (ε : ℝ) (S : List (Edge n)) : ∀ U, good ε U S ≤ covInd (rest U S) := by
  induction S with
  | nil => exact fun U => le_rfl
  | cons e S ih =>
    intro U
    rw [good_cons]
    split_ifs
    · exact ih (del U e)
    · exact covInd_nonneg _

/-- `1/j` for `j ≤ J`, `0` for larger `j`. -/
def rate (J j : ℕ) : ℝ := if j ≤ J then 1 / (j : ℝ) else 0

theorem rate_nonneg (J j : ℕ) : 0 ≤ rate J j := by
  unfold rate
  split_ifs
  · positivity
  · exact le_rfl

theorem rate_le (J j : ℕ) : rate J j ≤ 1 / (j : ℝ) := by
  unfold rate
  split_ifs
  · exact le_rfl
  · positivity

/-- `1/j` if the site `u` is touched for the first time with `j ≤ J` pairs to come (that pair included), else `0`. -/
def lateOne (J : ℕ) (u : Fin n) : List (Edge n) → ℝ
  | [] => 0
  | e :: S => if Ends u e then rate J (S.length + 1) else lateOne J u S

theorem lateOne_cons (J : ℕ) (u : Fin n) (e : Edge n) (S : List (Edge n)) :
    lateOne J u (e :: S) = if Ends u e then rate J (S.length + 1) else lateOne J u S := rfl

theorem lateOne_nonneg (J : ℕ) (u : Fin n) (S : List (Edge n)) : 0 ≤ lateOne J u S := by
  induction S with
  | nil => exact le_rfl
  | cons e S ih =>
    rw [lateOne_cons]
    split_ifs
    · exact rate_nonneg _ _
    · exact ih

/-- A list with at most `J` pairs that touches `u`. -/
theorem one_le_lateOne {J : ℕ} {u : Fin n} (S : List (Edge n)) : u ∉ untouched S → S.length ≤ J →
    1 ≤ (S.length : ℝ) * lateOne J u S := by
  induction S with
  | nil => exact fun h _ => (h (mem_unt.2 fun e he => absurd he (by simp))).elim
  | cons e S ih =>
    intro h hJ
    have hJ' : S.length + 1 ≤ J := hJ
    rw [lateOne_cons, List.length_cons]
    by_cases he : Ends u e
    · have h1 : rate J (S.length + 1) = 1 / ((S.length + 1 : ℕ) : ℝ) := ite_eq_left hJ'
      have h2 : ((S.length + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      rw [ite_eq_left he, h1]
      exact (mul_one_div_cancel h2).ge
    · have h1 : u ∉ untouched S := fun hm => h (mem_unt.2 (List.forall_mem_cons.2
        ⟨⟨fun h => he (Or.inl h), fun h => he (Or.inr h)⟩, mem_unt.1 hm⟩))
      have h2 := ih h1 (by omega)
      have h3 := lateOne_nonneg J u S
      rw [ite_eq_right he, Nat.cast_add, Nat.cast_one]
      linarith only [h2, h3]

/-- **A covering list with few late sites is good.** -/
theorem good_eq_one {J : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hN : (n : ℝ) ≤ ε * (J + 1)) (S : List (Edge n)) :
    ∀ U : Finset (Fin n), rest U S = ∅ → ∑ u ∈ U, lateOne J u S ≤ ε → good ε U S = 1 := by
  induction S with
  | nil =>
    intro U h _
    have h1 : U = ∅ := h
    exact (ite_eq_left h1 : covInd U = 1)
  | cons e S ih =>
    intro U h hl
    have h1 : (U.card : ℝ) ≤ ε * (S.length + 1) := by
      rcases Nat.lt_or_ge J (S.length + 1) with hJ | hJ
      · have h2 : (U.card : ℝ) ≤ n := by exact_mod_cast card_finset_fin_le U
        have h3' : J + 1 ≤ S.length + 1 := hJ
        have h3 : (J : ℝ) + 1 ≤ (S.length : ℝ) + 1 := by exact_mod_cast h3'
        exact h2.trans (hN.trans (mul_le_mul_of_nonneg_left h3 hε))
      · have h2 : ∀ u ∈ U, (1 : ℝ) ≤ ((S.length : ℝ) + 1) * lateOne J u (e :: S) := by
          intro u hu
          have h3 : u ∉ untouched (e :: S) := fun hm => by
            have h4 : u ∈ rest U (e :: S) := (mem_rest (e :: S)).2 ⟨hu, hm⟩
            rw [h] at h4
            simp at h4
          have h5 := one_le_lateOne (J := J) (e :: S) h3 hJ
          rw [List.length_cons, Nat.cast_add, Nat.cast_one] at h5
          exact h5
        have h6 := sum_le_sum h2
        rw [sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at h6
        have h7 : (0 : ℝ) ≤ (S.length : ℝ) + 1 := by positivity
        have h8 := mul_le_mul_of_nonneg_left hl h7
        linarith only [h6, h8]
    have h7 : ∑ u ∈ del U e, lateOne J u S ≤ ε := by
      refine le_trans ?_ hl
      calc ∑ u ∈ del U e, lateOne J u S = ∑ u ∈ del U e, lateOne J u (e :: S) :=
            sum_congr rfl fun u hu => by rw [lateOne_cons, ite_eq_right (mem_del.1 hu).2]
        _ ≤ ∑ u ∈ U, lateOne J u (e :: S) :=
            sum_le_sum_of_subset_of_nonneg (del_subset U e) fun u _ _ => lateOne_nonneg J u (e :: S)
    rw [good_cons, ite_eq_left h1]
    exact ih (del U e) h h7

/-- Markov's inequality for the lists that are not good. -/
theorem covInd_le_good {J : ℕ} {ε : ℝ} (hε : 0 < ε) (hN : (n : ℝ) ≤ ε * (J + 1)) (U : Finset (Fin n))
    (S : List (Edge n)) : covInd (rest U S) ≤
      good ε U S + ε⁻¹ * (covInd (rest U S) * ∑ u ∈ U, lateOne J u S) := by
  have hg := good_nonneg ε S U
  have hs : 0 ≤ ∑ u ∈ U, lateOne J u S := sum_nonneg fun u _ => lateOne_nonneg J u S
  by_cases h : rest U S = ∅
  · have h1 : covInd (rest U S) = 1 := ite_eq_left h
    rw [h1, one_mul]
    rcases le_or_gt (∑ u ∈ U, lateOne J u S) ε with hl | hl
    · rw [good_eq_one hε.le hN S U h hl]
      have := mul_nonneg (inv_pos.2 hε).le hs
      linarith only [this]
    · have h2 := mul_le_mul_of_nonneg_left hl.le (inv_pos.2 hε).le
      rw [inv_mul_cancel₀ hε.ne'] at h2
      linarith only [h2, hg]
  · have h1 : covInd (rest U S) = 0 := ite_eq_right h
    rw [h1, zero_mul, mul_zero, add_zero]
    exact hg

/-! ## The mean number of late sites -/

/-- The mean of `lateOne J u` on the event that every site of `W` is touched. -/
def lateMean (J : ℕ) (u : Fin n) : ℕ → Finset (Fin n) → ℝ
  | 0, _ => 0
  | k + 1, W => pairAvg fun e => if Ends u e then rate J (k + 1) * covP k (del W e) else lateMean J u k (del W e)

theorem lateMean_nonneg (J : ℕ) (u : Fin n) (k : ℕ) : ∀ W, 0 ≤ lateMean J u k W := by
  induction k with
  | zero => exact fun _ => le_rfl
  | succ k ih =>
    refine fun W => pairAvg_nonneg fun e => ?_
    split_ifs
    · exact mul_nonneg (rate_nonneg _ _) (covP_nonneg _ _)
    · exact ih (del W e)

theorem mean_lateOne_le (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1) (J : ℕ) (u : Fin n) (k : ℕ) :
    ∀ W : Finset (Fin n), (randomEdges (unifW n) h0 h1 k).mean (fun S => covInd (rest W S) * lateOne J u S) ≤
      lateMean J u k W := by
  induction k with
  | zero =>
    intro W
    rw [mean_pairs_zero]
    exact le_of_eq (mul_zero _)
  | succ k ih =>
    intro W
    rw [mean_pairs_succ]
    refine pairAvg_mono fun e => ?_
    by_cases he : Ends u e
    · rw [ite_eq_left he]
      have h2 : (randomEdges (unifW n) h0 h1 k).mean (fun S => covInd (rest W (e :: S)) * lateOne J u (e :: S)) ≤
          (randomEdges (unifW n) h0 h1 k).mean fun S => rate J (k + 1) * covInd (rest (del W e) S) := by
        refine mean_pairs_mono h0 h1 k fun S hS => ?_
        rw [lateOne_cons, ite_eq_left he, hS]
        exact le_of_eq (mul_comm _ _)
      refine h2.trans (le_of_eq ?_)
      rw [RandomSchedule.mean_const_mul]
      exact congrArg (fun x => rate J (k + 1) * x) (mean_rest h0 h1 covInd k (del W e))
    · rw [ite_eq_right he]
      have h2 : (randomEdges (unifW n) h0 h1 k).mean (fun S => covInd (rest W (e :: S)) * lateOne J u (e :: S)) =
          (randomEdges (unifW n) h0 h1 k).mean fun S => covInd (rest (del W e) S) * lateOne J u S := by
        refine congrArg (randomEdges (unifW n) h0 h1 k).mean (funext fun S => ?_)
        have h3 : lateOne J u (e :: S) = lateOne J u S := by rw [lateOne_cons, ite_eq_right he]
        exact congrArg (fun x => covInd (rest W (e :: S)) * x) h3
      exact h2.trans_le (ih (del W e))

/-- `∑_{j ≤ min k J} bet^(k - j)/j`. -/
def harm (n J : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => rate J (k + 1) + bet n * harm n J k

theorem harm_succ (n J k : ℕ) : harm n J (k + 1) = rate J (k + 1) + bet n * harm n J k := rfl

theorem harm_nonneg (hn : 2 ≤ n) (J k : ℕ) : 0 ≤ harm n J k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact add_nonneg (rate_nonneg _ _) (mul_nonneg (bet_nonneg hn) ih)

theorem harm_le_sum (hn : 2 ≤ n) (J k : ℕ) : harm n J k ≤ ∑ j ∈ Icc 1 k, 1 / (j : ℝ) := by
  induction k with
  | zero => exact sum_nonneg fun j _ => by positivity
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), harm_succ]
    have h1 := rate_le J (k + 1)
    have h2 := mul_le_of_le_one_left (harm_nonneg hn J k) (bet_le_one n)
    linarith only [h1, h2, ih]

theorem harm_add (n J i : ℕ) : harm n J (J + i) = bet n ^ i * harm n J J := by
  induction i with
  | zero => rw [Nat.add_zero, pow_zero, one_mul]
  | succ i ih =>
    have h : rate J (J + i + 1) = 0 := ite_eq_right (by omega)
    have h2 : harm n J (J + (i + 1)) = rate J (J + i + 1) + bet n * harm n J (J + i) := rfl
    rw [h2, h, ih, pow_succ]
    ring

/-- The first pair of `lateMean`. -/
theorem lateMean_succ (J : ℕ) (u : Fin n) (k : ℕ) (W : Finset (Fin n)) : lateMean J u (k + 1) W =
    rate J (k + 1) * touch u (covP k) W + pairAvg fun e => if Ends u e then 0 else lateMean J u k (del W e) := by
  have h : ∀ e : Edge n,
      (if Ends u e then rate J (k + 1) * covP k (del W e) else lateMean J u k (del W e)) =
        rate J (k + 1) * (if Ends u e then covP k (del W e) else 0) +
          (if Ends u e then 0 else lateMean J u k (del W e)) := by
    intro e
    by_cases he : Ends u e
    · rw [ite_eq_left he, ite_eq_left he, ite_eq_left he, add_zero]
    · rw [ite_eq_right he, ite_eq_right he, ite_eq_right he, mul_zero, zero_add]
  have h2 : lateMean J u (k + 1) W = pairAvg fun e =>
      (if Ends u e then rate J (k + 1) * covP k (del W e) else lateMean J u k (del W e)) := rfl
  have h3 : touch u (covP k) W = pairAvg fun e => if Ends u e then covP k (del W e) else 0 := rfl
  rw [h2, funext h, pairAvg_add, pairAvg_const_mul, h3]

/-- **The mean of `lateOne`**, compared with the event that the first pair touches `u`. -/
theorem lateMean_le (hn : 2 ≤ n) (J : ℕ) (u : Fin n) (k : ℕ) : ∀ W : Finset (Fin n),
    bet n ^ W.card * lateMean J u (k + 1) W ≤ harm n J (k + 1) * touch u (covP k) W := by
  have hb0 := bet_nonneg hn
  have hb1 := bet_le_one n
  -- the term of the first pair
  have hfirst : ∀ (k : ℕ) (W : Finset (Fin n)),
      bet n ^ W.card * (rate J (k + 1) * touch u (covP k) W) ≤ rate J (k + 1) * touch u (covP k) W := fun k W =>
    mul_le_of_le_one_left (mul_nonneg (rate_nonneg _ _) (touch_nonneg (covP_nonneg k) u W)) (pow_le_one₀ hb0 hb1)
  induction k with
  | zero =>
    intro W
    have h1 : pairAvg (fun e => if Ends u e then 0 else lateMean J u 0 (del W e)) = 0 := by
      refine (congrArg pairAvg (funext fun e => ?_)).trans pairAvg_zero
      split_ifs
      · rfl
      · rfl
    have h2 : harm n J 0 = 0 := rfl
    rw [lateMean_succ, h1, add_zero, harm_succ, h2, mul_zero, add_zero]
    exact hfirst 0 W
  | succ k ih =>
    intro W
    have h1 := avoid_le hn (touch_nonneg (covP_nonneg k) u) (touch_antitone (covP_antitone k) u)
      (harm_nonneg hn J (k + 1)) ih u W
    have h2 : pairAvg (fun e => touch u (covP k) (del W e)) = touch u (covP (k + 1)) W :=
      pairAvg_touch_del u (covP k) W
    rw [h2] at h1
    have h3 := hfirst (k + 1) W
    rw [lateMean_succ, harm_succ n J (k + 1)]
    linarith only [h1, h3]

theorem touch_erase_le (hn : 3 ≤ n) {k : ℕ} (hk : n ≤ k) (hb : 2 * bet n ^ (k - n) ≤ 1 / 2) (u : Fin n) :
    touch u (covP k) (univ.erase u) ≤ 2 * covP (n := n) (k + 1) univ * (2 / n) := by
  rw [← pairAvg_touch (by omega : 2 ≤ n) u, ← pairAvg_const_mul]
  refine pairAvg_mono fun e => ?_
  by_cases he : Ends u e
  · have h1 : del (univ.erase u) e = del univ e := by
      rw [← del_insert_of_ends he (univ.erase u), insert_erase (mem_univ u)]
    have h2 : touchInd u e = 1 := ite_eq_left he
    rw [ite_eq_left he, h1, h2, mul_one]
    exact covP_two_le hn hk hb e
  · have h2 : touchInd u e = 0 := ite_eq_right he
    exact le_of_eq (by rw [ite_eq_right he, h2, mul_zero])

/-- One site is late with small probability. -/
theorem lateMean_erase_le (hn : 3 ≤ n) {k : ℕ} (hk : 2 * n ≤ k + 1) (hk' : n ≤ k) (hb : 2 * bet n ^ (k - n) ≤ 1 / 2)
    (u : Fin n) : lateMean ((k + 1) / 2) u (k + 1) (univ.erase u) ≤
      Real.exp (2 - ((k + 1 : ℕ) : ℝ) / n) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) * (2 * covP (n := n) (k + 1) univ * (2 / n)) := by
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb0 := bet_pos hn
  obtain ⟨J, hJ⟩ : ∃ J, (k + 1) / 2 = J := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, k + 1 = J + (n + i) := ⟨k + 1 - J - n, by omega⟩
  have hJ1 : 1 ≤ J := by omega
  have hJ2 : 2 * J ≤ k + 1 := by omega
  rw [hJ]
  have hc : 0 ≤ 2 * covP (k + 1) (univ : Finset (Fin n)) * (2 / n) :=
    mul_nonneg (mul_nonneg zero_le_two (covP_nonneg _ _)) (by positivity)
  -- the harmonic sum
  have h1 : harm n J J ≤ 1 + Real.log ((k + 1 : ℕ) : ℝ) := by
    refine (harm_le_sum hn2 J J).trans ((Rqc.sum_Icc_inv_le_one_add_log J).trans ?_)
    have h2 : Real.log (J : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < J)) (by exact_mod_cast (by omega : J ≤ k + 1))
    linarith only [h2]
  have h2 : harm n J (k + 1) = bet n ^ n * (bet n ^ i * harm n J J) := by
    rw [hi, harm_add, pow_add, mul_assoc]
  have h3 : bet n ^ i ≤ Real.exp (2 - ((k + 1 : ℕ) : ℝ) / n) := by
    refine (bet_pow_le hn2 i).trans (Real.exp_le_exp.2 ?_)
    have h4 : ((k + 1 : ℕ) : ℝ) = J + (n + i) := by rw [hi, Nat.cast_add, Nat.cast_add]
    have h5 : 2 * (J : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hJ2
    have h6 : ((k + 1 : ℕ) : ℝ) / n ≤ 2 + 2 * i / n := by
      rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']
      linarith only [h4, h5]
    linarith only [h6]
  -- all together
  have h4 := lateMean_le hn2 J u k (univ.erase u)
  have h5 := mul_le_mul_of_nonneg_left (touch_erase_le hn hk' hb u) (harm_nonneg hn2 J (k + 1))
  have h6 : bet n ^ n ≤ bet n ^ (univ.erase u).card :=
    pow_le_pow_of_le_one hb0.le (bet_le_one n) (card_finset_fin_le _)
  have h7 := mul_le_mul_of_nonneg_right h6 (lateMean_nonneg J u (k + 1) (univ.erase u))
  have h8 : lateMean J u (k + 1) (univ.erase u) ≤
      bet n ^ i * harm n J J * (2 * covP (n := n) (k + 1) univ * (2 / n)) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hb0 n)
    rw [h2] at h4 h5
    linarith only [h4, h5, h7]
  refine h8.trans (mul_le_mul_of_nonneg_right ?_ hc)
  exact mul_le_mul h3 h1 (harm_nonneg hn2 J J) (Real.exp_pos _).le

/-- **The mean number of late sites** of a covering list. -/
theorem late_mean_le (hn : 3 ≤ n) {k : ℕ} (hk : 2 * n ≤ k + 1) (hk' : n ≤ k) (hb : 2 * bet n ^ (k - n) ≤ 1 / 2)
    (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1) :
    (randomEdges (unifW n) h0 h1 (k + 1)).mean
        (fun S => covInd (rest univ S) * ∑ u, lateOne ((k + 1) / 2) u S) ≤
      4 * Real.exp (2 - ((k + 1 : ℕ) : ℝ) / n) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) * covP (n := n) (k + 1) univ := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h2 : ∀ u : Fin n, (randomEdges (unifW n) h0 h1 (k + 1)).mean
      (fun S => covInd (rest univ S) * lateOne ((k + 1) / 2) u S) ≤
        Real.exp (2 - ((k + 1 : ℕ) : ℝ) / n) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) *
          (2 * covP (n := n) (k + 1) univ * (2 / n)) := by
    intro u
    refine le_trans ?_ ((mean_lateOne_le h0 h1 _ u (k + 1) (univ.erase u)).trans (lateMean_erase_le hn hk hk' hb u))
    refine RandomSchedule.mean_mono _ fun S => mul_le_mul_of_nonneg_right ?_ (lateOne_nonneg _ u S)
    exact covInd_antitone (rest_mono (erase_subset u univ) S)
  have h3 : (randomEdges (unifW n) h0 h1 (k + 1)).mean
      (fun S => covInd (rest univ S) * ∑ u, lateOne ((k + 1) / 2) u S) =
        ∑ u : Fin n, (randomEdges (unifW n) h0 h1 (k + 1)).mean
          fun S => covInd (rest univ S) * lateOne ((k + 1) / 2) u S :=
    (congrArg (randomEdges (unifW n) h0 h1 (k + 1)).mean (funext fun S => mul_sum _ _ _)).trans
      (RandomSchedule.mean_sum _ univ fun u S => covInd (rest univ S) * lateOne ((k + 1) / 2) u S)
  rw [h3]
  refine (sum_le_sum fun u _ => h2 u).trans (le_of_eq ?_)
  have h4 : (n : ℝ) * (2 / n) = 2 := (mul_comm _ _).trans (div_mul_cancel₀ _ hn0)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination
    2 * Real.exp (2 - ((k + 1 : ℕ) : ℝ) / n) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) * covP (n := n) (k + 1) univ * h4

/-- **Almost all covering lists are good**, for one number of gates. -/
theorem good_mass_le (hn : 3 ≤ n) {T : ℕ} {ε ξ : ℝ} (hε : 0 < ε) (hT : 2 * n ≤ T)
    (hb : 2 * bet n ^ (T - 1 - n) ≤ 1 / 2) (hN : 2 * (n : ℝ) ≤ ε * T)
    (hξ : 4 * Real.exp (2 - (T : ℝ) / n) * (1 + Real.log T) ≤ ε * ξ) (h0 : ∀ e, 0 ≤ unifW n e)
    (h1 : ∑ e, unifW n e = 1) :
    (1 - ξ) * covP (n := n) T univ ≤ (randomEdges (unifW n) h0 h1 T).mean (good ε univ) := by
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hb
  have hJ : (n : ℝ) ≤ ε * (((k + 1) / 2 : ℕ) + 1) := by
    have h2 : k + 1 ≤ 2 * ((k + 1) / 2 + 1) := by omega
    have h3 : ((k + 1 : ℕ) : ℝ) ≤ 2 * ((((k + 1) / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_left h3 hε.le
    linarith only [hN, h4]
  have h2 := RandomSchedule.mean_mono (randomEdges (unifW n) h0 h1 (k + 1))
    fun S => covInd_le_good hε hJ (univ : Finset (Fin n)) S
  rw [RandomSchedule.mean_add, RandomSchedule.mean_const_mul, mean_rest h0 h1 covInd (k + 1) univ] at h2
  have h3 := late_mean_le hn hT (by omega) hb h0 h1
  have h4 := h3.trans (mul_le_mul_of_nonneg_right hξ (covP_nonneg (k + 1) univ))
  have h5 := mul_le_mul_of_nonneg_left h4 (inv_pos.2 hε).le
  have h6 : ε⁻¹ * (ε * ξ * covP (k + 1) (univ : Finset (Fin n))) = ξ * covP (n := n) (k + 1) univ := by
    rw [mul_assoc, inv_mul_cancel_left₀ hε.ne']
  rw [h6] at h5
  have h7 : covP (n := n) (k + 1) univ ≤ (randomEdges (unifW n) h0 h1 (k + 1)).mean (good ε univ) +
      ε⁻¹ * (randomEdges (unifW n) h0 h1 (k + 1)).mean
        (fun S => covInd (rest univ S) * ∑ u, lateOne ((k + 1) / 2) u S) := h2
  linarith only [h5, h7]

/-! ## The number of gates -/

/-- **Almost all covering lists are good**, at the gate count of the theorem. -/
theorem exists_good_mass {q η ε ξ : ℝ} (hq : 2 ≤ q) (hη : 0 < η) (hε : 0 < ε) (hξ : 0 < ξ) :
    ∃ N₀ : ℕ, ∀ (n T : ℕ) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1), N₀ ≤ n → pairCount q η n ≤ T →
      2 ≤ n ∧ (1 - ξ) * covP (n := n) T univ ≤ (randomEdges (unifW n) h0 h1 T).mean (good ε univ) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 40 * Real.exp 2 / (ε * ξ) := ⟨_, rfl⟩
  have hεξ : 0 < ε * ξ := mul_pos hε hξ
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 2).le) hεξ.le
  have hε8 : 0 < 8 / ε := by positivity
  refine ⟨max 3 ⌈Real.exp (16 + 8 / ε + 8 * K)⌉₊, fun n T h0 h1 hn hT => ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  refine ⟨by omega, ?_⟩
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hlog : 16 + 8 / ε + 8 * K ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  -- the number of gates per site
  have hT1 : Real.log n / 4 * n ≤ T := by
    refine le_trans ?_ hT
    have hq2 : 0 < q ^ 2 - 1 := by nlinarith only [hq]
    have hr : 1 / 4 ≤ (q ^ 2 + 1) / (4 * (q ^ 2 - 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [hq2])]
      linarith only
    have hX : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg hn0.le (by linarith only [hlog, hε8, hK0])
    unfold pairCount
    generalize (q ^ 2 + 1) / (4 * (q ^ 2 - 1)) = r at hr ⊢
    have h2 := mul_le_mul_of_nonneg_right hr hX
    have h3 := mul_nonneg hη.le (mul_nonneg (by linarith only [hr] : 0 ≤ r) hX)
    linarith only [h2, h3]
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, (T : ℝ) / n = τ := ⟨_, rfl⟩
  have hTτ : (T : ℝ) = n * τ := ((div_eq_iff hn0.ne').1 hτ).trans (mul_comm _ _)
  have hτ1 : Real.log n / 4 ≤ τ := by
    rw [← hτ, le_div_iff₀ hn0]
    exact hT1
  have hτ4 : 4 ≤ τ := by linarith only [hτ1, hlog, hε8, hK0]
  have hτ0 : 0 < τ := by linarith only [hτ4]
  have hT4 : 4 * (n : ℝ) ≤ T := by
    have h2 := mul_le_mul_of_nonneg_left hτ4 hn0.le
    linarith only [h2, hTτ]
  have hT4' : 4 * n ≤ T := by exact_mod_cast hT4
  refine good_mass_le hn3 hε (by omega) ?_ ?_ ?_ h0 h1
  · -- missing one site
    have h2 : 2 * n ≤ T - 1 - n := by omega
    have h3 : bet n ^ (T - 1 - n) ≤ Real.exp (-4) := by
      refine (bet_pow_le (by omega) _).trans (Real.exp_le_exp.2 ?_)
      have h4 : 2 * (n : ℝ) ≤ ((T - 1 - n : ℕ) : ℝ) := by exact_mod_cast h2
      have h5 : 4 ≤ 2 * ((T - 1 - n : ℕ) : ℝ) / n := by
        rw [le_div_iff₀ hn0]
        linarith only [h4]
      linarith only [h5]
    have h4 : Real.exp (-4) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have h5 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
      have h6 := Real.add_one_le_exp (4 : ℝ)
      rw [h5]
      linarith only [h6]
    linarith only [h3, h4]
  · -- the first half of the list
    have h2 : 2 / ε ≤ τ := by
      have h3 : 8 / ε = 4 * (2 / ε) := by ring
      linarith only [hτ1, hlog, h3, hK0]
    rw [div_le_iff₀ hε] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hn0.le
    rw [hTτ]
    linarith only [h3]
  · -- the late sites
    rw [hτ]
    have h2 : Real.log T ≤ 5 * τ := by
      rw [hTτ, Real.log_mul hn0.ne' hτ0.ne']
      have := Real.log_le_sub_one_of_pos hτ0
      linarith only [this, hτ1]
    have h3 : 1 + Real.log T ≤ 10 * Real.exp (τ / 2) := by
      have := Real.add_one_le_exp (τ / 2)
      linarith only [this, h2]
    have h4 : Real.exp (2 - τ) = Real.exp 2 * (Real.exp (-(τ / 2)) * Real.exp (-(τ / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h5 : Real.exp (-(τ / 2)) * Real.exp (τ / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h6 : K * Real.exp (-(τ / 2)) ≤ 1 := by
      have h7 : K ≤ Real.exp (τ / 2) := by
        have := Real.add_one_le_exp (τ / 2)
        linarith only [this, hτ1, hlog, hε8]
      have h8 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-(τ / 2))).le
      linarith only [h8, h5]
    have h7 : 40 * Real.exp 2 = K * (ε * ξ) := by
      rw [hK, div_mul_cancel₀ _ hεξ.ne']
    have h8 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.exp_pos (2 - τ)).le)
    have h9 : 4 * Real.exp (2 - τ) * (10 * Real.exp (τ / 2)) = 40 * Real.exp 2 * Real.exp (-(τ / 2)) := by
      rw [h4]
      linear_combination 40 * Real.exp 2 * Real.exp (-(τ / 2)) * h5
    have h10 := mul_le_mul_of_nonneg_left h6 hεξ.le
    rw [h9, h7] at h8
    linarith only [h8, h10]

end StrongDesign.WeakPairs.Cover

end

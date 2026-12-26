import Designs.CutBounds.ManyCuts
import Designs.LowerBounds.ChainDepth.DomainWall
import Designs.LowerBounds.ErrorDependence.SwapMean
import Designs.TwoCopies.VoterReduction.LightConeProof

/-!
# The products of signs at the cuts of the open chain

Two copies of `|0…0⟩`, a list of Haar averaged gates between neighbouring sites of the open chain, then the swap of the
two copies of every site is measured. For the cut `k` let `f_k` be the product of the signs of the first `k` sites.
A gate at the cut `k` maps the mean of `f_k` to `a` times the sum of the means of `f_(k-1)` and `f_(k+1)`,
`a = q/(q²+1)`, and other gates do not change it. This file has the first two moments of the `f_k`, for the circuit and
for Haar.

## Main results

* `pow_le_pull_cut`: after `T` layers the mean of `f_k` is at least `(2q/(q²+1))^T`.
* `pull_cov_le`: the covariance of `f_k` and `f_l` is at most `2^(-|k-l|)`, for every list of gates on the chain. Proof
  by induction on the gates: the difference of the two sides obeys the same linear rule and is `≤ 0` for `k = l`.
* `haar_cov_le`, `sum_haar_cut_le`: under Haar the covariances obey the same bound, and the means add up to at most `2`.
* `sum_half_dist_le`: `∑_{i, j < N} 2^(-|i-j|) ≤ 3 N`.
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign
open GateCount ChainWall

namespace WeakChainLower

variable {n q : ℕ}

/-- The sites between the cuts `k` and `l`, in either order. -/
def between (n k l : ℕ) : Finset (Fin n) := symmDiff (leftSites n k) (leftSites n l)

theorem mem_between {k l : ℕ} {x : Fin n} : x ∈ between n k l ↔ (x.1 < k ∧ l ≤ x.1) ∨ (x.1 < l ∧ k ≤ x.1) := by
  rw [between, Finset.mem_symmDiff, mem_leftSites, mem_leftSites, not_lt, not_lt]

theorem between_comm (n k l : ℕ) : between n k l = between n l k := symmDiff_comm _ _

theorem between_self (n k : ℕ) : between n k k = ∅ := symmDiff_self _

theorem between_zero (n k : ℕ) : between n k 0 = leftSites n k := by
  ext x
  rw [mem_between, mem_leftSites]
  omega

theorem card_between {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n) : (between n k l).card = l - k := by
  have h : between n k l = leftSites n l \ leftSites n k := by
    ext x
    rw [mem_between, Finset.mem_sdiff, mem_leftSites, mem_leftSites]
    omega
  have hs : leftSites n k ⊆ leftSites n l := fun x hx => by
    rw [mem_leftSites] at hx ⊢
    omega
  rw [h, Finset.card_sdiff_of_subset hs, leftSites, leftSites, Fin.card_filter_val_lt, Fin.card_filter_val_lt]
  omega

/-- A gate at the cut `k ≠ l`. -/
theorem gateOp_between_atWall (a : ℝ) (f : Finset (Fin n) → ℝ) {k l : ℕ} {e : Edge n} (h : AtWall k e)
    (hkl : k ≠ l) :
    gateOp a e f (between n k l) = a * (f (between n (k - 1) l) + f (between n (k + 1) l)) := by
  have hc : IsConflict (between n k l) e := by
    unfold IsConflict
    simp only [mem_between]
    unfold AtWall at h
    omega
  unfold AtWall at h
  rw [gateOp, ite_eq_left hc]
  rcases Nat.lt_or_gt_of_ne hkl with hlt | hgt
  · have h1 : between n k l \ {e.1.1, e.1.2} = between n (k + 1) l := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem_between, Fin.ext_iff]
      omega
    have h2 : between n k l ∪ {e.1.1, e.1.2} = between n (k - 1) l := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_between, Fin.ext_iff]
      omega
    rw [h1, h2, add_comm]
  · have h1 : between n k l \ {e.1.1, e.1.2} = between n (k - 1) l := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem_between, Fin.ext_iff]
      omega
    have h2 : between n k l ∪ {e.1.1, e.1.2} = between n (k + 1) l := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_between, Fin.ext_iff]
      omega
    rw [h1, h2]

/-- A gate at neither cut. -/
theorem gateOp_between_idle (a : ℝ) (f : Finset (Fin n) → ℝ) {k l : ℕ} {e : Edge n}
    (he : e.1.1.val + 1 = e.1.2.val ∨ e.1.2.val + 1 = e.1.1.val) (hk : ¬ AtWall k e) (hl : ¬ AtWall l e) :
    gateOp a e f (between n k l) = f (between n k l) := by
  have hc : ¬ IsConflict (between n k l) e := by
    unfold IsConflict
    simp only [mem_between]
    unfold AtWall at hk hl
    omega
  rw [gateOp, ite_eq_right hc]

/-- The empty product has mean `1`. -/
theorem pull_empty (a : ℝ) (r : List (Edge n)) : pull a r ∅ = 1 := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    have hc : ¬ IsConflict (∅ : Finset (Fin n)) e := by simp [IsConflict]
    rw [pull, gateOp, ite_eq_right hc, ih]

/-- `2^(-d)` decreases on average when `d ≥ 1` moves by one step in either direction with weight `a ≤ 2/5` each. -/
theorem half_step {a : ℝ} (ha : a ≤ 2 / 5) {i j d : ℕ}
    (h : (i + 1 = d ∧ j = d + 1) ∨ (i = d + 1 ∧ j + 1 = d)) :
    a * ((1 / 2 : ℝ) ^ i + (1 / 2) ^ j) ≤ (1 / 2) ^ d := by
  have key : ∀ m : ℕ, a * ((1 / 2 : ℝ) ^ m + (1 / 2) ^ (m + 2)) ≤ (1 / 2) ^ (m + 1) := by
    intro m
    have hm : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    have h1 := mul_le_mul_of_nonneg_right ha hm
    rw [pow_add, pow_add]
    linarith only [h1]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2
    exact key i
  · subst h2; subst h1
    rw [add_comm]
    exact key j

/-- **Covariance of two cuts**, for every list of gates on the chain. -/
theorem pull_cov_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2 / 5) {r : List (Edge n)} (hr : OnChain r) (k l : ℕ) :
    pull a r (between n k l) - pull a r (leftSites n k) * pull a r (leftSites n l) ≤
      (1 / 2 : ℝ) ^ ((k - l) + (l - k)) := by
  induction r generalizing k l with
  | nil =>
    change (1 : ℝ) - 1 * 1 ≤ _
    rw [mul_one, sub_self]
    positivity
  | cons e r ih =>
    have he := hr e List.mem_cons_self
    have ih' := ih fun f hf => hr f (List.mem_cons_of_mem e hf)
    -- a gate at the first cut
    have key : ∀ k l : ℕ, AtWall k e → k ≠ l →
        pull a (e :: r) (between n k l) - pull a (e :: r) (leftSites n k) * pull a (e :: r) (leftSites n l) ≤
          (1 / 2 : ℝ) ^ ((k - l) + (l - k)) := by
      intro k l hk hkl
      have hk0 : k ≠ 0 := by
        unfold AtWall at hk
        omega
      have hl : ¬ AtWall l e := by
        unfold AtWall at hk ⊢
        omega
      have h0 : ¬ AtWall 0 e := by
        unfold AtWall
        omega
      rw [← between_zero n k, ← between_zero n l]
      simp only [pull]
      rw [gateOp_between_atWall a _ hk hkl, gateOp_between_atWall a _ hk hk0, gateOp_between_idle a _ he hl h0,
        between_zero, between_zero, between_zero]
      have h1 := mul_le_mul_of_nonneg_left (add_le_add (ih' (k - 1) l) (ih' (k + 1) l)) ha0
      have h2 := half_step ha (i := (k - 1 - l) + (l - (k - 1))) (j := (k + 1 - l) + (l - (k + 1)))
        (d := (k - l) + (l - k)) (by omega)
      linarith only [h1, h2]
    by_cases hkl : k = l
    · subst hkl
      have h : pull a (e :: r) (between n k k) = 1 := by
        rw [between_self, pull_empty]
      rw [h, Nat.sub_self, add_zero, pow_zero]
      linarith only [mul_self_nonneg (pull a (e :: r) (leftSites n k))]
    by_cases hk : AtWall k e
    · exact key k l hk hkl
    by_cases hl : AtWall l e
    · have h := key l k hl (Ne.symm hkl)
      rwa [between_comm, mul_comm, add_comm] at h
    have h0 : ¬ AtWall 0 e := by
      unfold AtWall
      omega
    have h := ih' k l
    rw [← between_zero n k, ← between_zero n l] at h ⊢
    simp only [pull]
    rwa [gateOp_between_idle a _ he hk hl, gateOp_between_idle a _ he hk h0, gateOp_between_idle a _ he hl h0]

/-! ## The mean of one cut -/

/-- The means of the products of signs are expectations of the voter model with the weight `q^(-|D|)`. -/
theorem pull_eq_ex (hq : 1 ≤ q) (r : List (Edge n)) (B : Finset (Fin n)) :
    pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r B =
      (q : ℝ) ^ B.card * Coins.ex q r B fun D => ((q : ℝ) ^ D.card)⁻¹ := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hD : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  induction r generalizing B with
  | nil => exact (mul_inv_cancel₀ (pow_ne_zero _ hq0)).symm
  | cons e r ih =>
    rw [pull, gateOp, Coins.ex_cons]
    by_cases hc : IsConflict B e
    · have h1 : insert e.1.1 (insert e.1.2 B) = B ∪ {e.1.1, e.1.2} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        tauto
      have h2 : (B.erase e.1.1).erase e.1.2 = B \ {e.1.1, e.1.2} := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hcard : ∃ c, (B \ {e.1.1, e.1.2}).card = c ∧ B.card = c + 1 ∧ (B ∪ {e.1.1, e.1.2}).card = c + 2 := by
        have h3 := Finset.card_sdiff_add_card_inter B {e.1.1, e.1.2}
        have h4 := Finset.card_union_add_card_inter B {e.1.1, e.1.2}
        have h5 : (B ∩ {e.1.1, e.1.2}).card = 1 := by
          rw [Finset.card_eq_one]
          rcases hc with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact ⟨e.1.1, by ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]; grind⟩
          · exact ⟨e.1.2, by ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]; grind⟩
        rw [Finset.card_pair e.2] at h4
        exact ⟨_, rfl, by omega, by omega⟩
      obtain ⟨c, c1, c2, c3⟩ := hcard
      rw [ite_eq_left hc, Coins.step_true hc, Coins.step_false hc, h1, h2, ih, ih, c1, c2, c3, coefP]
      field_simp
      ring
    · rw [ite_eq_right hc, Coins.step_of_not_conflict hc, Coins.step_of_not_conflict hc, ih]
      ring

/-- **The mean of one cut** after `T` layers is at least `(2q/(q²+1))^T`. -/
theorem pow_le_pull_cut (hq : 2 ≤ q) {l : List (Edge n)} {T : ℕ} (hl : IsLayered l.get T) (hch : OnChain l) {k : ℕ}
    (hk : k ≤ n) :
    (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ T ≤ pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse (leftSites n k) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hqr]
  have hD : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have hcard : ∀ m, m ≤ n → (leftSites n m).card = m := fun m hm => by
    rw [leftSites, Fin.card_filter_val_lt, min_eq_right hm]
  obtain ⟨ls, hlen, hdis, hfl⟩ := isLayered_rev hl
  rw [ofFn_rev, List.ofFn_get] at hfl
  have hlam0 : 0 ≤ 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by positivity
  have hlam1 : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [sq_nonneg ((q : ℝ) - 1)]
  have h := ex_layers_le (n := n) q hlam0 (φ := fun m => -((q : ℝ) ^ m)⁻¹) (F := fun D => -1 * ((q : ℝ) ^ D.card)⁻¹)
    (fun m _ => by
      have h1 : 0 ≤ ((q : ℝ) ^ m)⁻¹ := by positivity
      have h2 := mul_le_mul_of_nonneg_right hlam1 h1
      linarith only [h2])
    (fun m hm _ => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hm
      refine le_of_eq ?_
      rw [Nat.add_sub_cancel, coefP]
      field_simp
      ring)
    (fun m hm => by rw [hcard m hm, neg_one_mul]) ls hdis
    (fun M hM e he => hch e (List.mem_reverse.1 (by rw [hfl]; exact List.mem_flatten.2 ⟨M, hM, he⟩))) k hk
  rw [← hfl, hlen, Coins.ex_smul] at h
  rw [pull_eq_ex (by omega), hcard k hk]
  have hp : 0 < (q : ℝ) ^ k := by positivity
  have h3 : (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ T * ((q : ℝ) ^ k)⁻¹ ≤
      Coins.ex q l.reverse (leftSites n k) fun D => ((q : ℝ) ^ D.card)⁻¹ := by linarith only [h]
  rw [← div_eq_mul_inv, div_le_iff₀ hp] at h3
  exact h3.trans_eq (mul_comm _ _)

/-! ## Haar -/

/-- Covariance of two cuts under Haar. -/
theorem haar_cov_le (hq : 2 ≤ q) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    haarSwap n q (between n k l).card - haarSwap n q (leftSites n k).card * haarSwap n q (leftSites n l).card ≤
      (1 / 2 : ℝ) ^ ((k - l) + (l - k)) := by
  have key : ∀ k l : ℕ, k ≤ l → l ≤ n →
      haarSwap n q (between n k l).card - haarSwap n q (leftSites n k).card * haarSwap n q (leftSites n l).card ≤
        (1 / 2 : ℝ) ^ ((k - l) + (l - k)) := by
    intro k l hkl hl
    have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < q := by linarith only [hqr]
    rw [card_between hkl hl, ← between_zero n k, ← between_zero n l, between_comm n k, between_comm n l,
      card_between (Nat.zero_le k) (hkl.trans hl), card_between (Nat.zero_le l) hl, Nat.sub_zero, Nat.sub_zero]
    have h := haarSwap_cov_le (n := n) hq k (n - l)
    have e1 : haarSwap n q (k + (n - l)) = haarSwap n q (l - k) := by
      rw [← haarSwap_sub (by omega) (show l - k ≤ n by omega)]
      congr 1
      omega
    rw [e1, haarSwap_sub (by omega) hl] at h
    refine h.trans ?_
    have e2 : (q : ℝ) ^ n = (q : ℝ) ^ (k + (n - l)) * (q : ℝ) ^ (l - k) := by
      rw [← pow_add]
      congr 1
      omega
    rw [Nat.sub_eq_zero_of_le hkl, zero_add, e2, div_mul_cancel_left₀ (pow_pos hq0 _).ne', one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hqr _)
  rcases Nat.le_total k l with h | h
  · exact key k l h hl
  · have h1 := key l k h hk
    rwa [between_comm, mul_comm, add_comm] at h1

/-- `∑_{i < N} 2^(-(N-i)) ≤ 1`. -/
theorem sum_half_reflect_le (N : ℕ) : ∑ i ∈ range N, (1 / 2 : ℝ) ^ (N - i) ≤ 1 := by
  have h : ∑ i ∈ range N, (1 / 2 : ℝ) ^ (N - i) = 1 - (1 / 2) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      rw [ih, pow_succ]
      ring
  rw [h]
  linarith only [show (0 : ℝ) ≤ (1 / 2) ^ N by positivity]

/-- The Haar means of all cuts add up to at most `2`. -/
theorem sum_haar_cut_le (hq : 2 ≤ q) :
    ∑ i : Fin (n - 1), haarSwap n q (leftSites n (i.1 + 1)).card ≤ 2 := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hqr]
  have hhalf : ∀ m, ((q : ℝ) ^ m)⁻¹ ≤ (1 / 2) ^ m := fun m => by
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hqr _)
  have hterm : ∀ i : Fin (n - 1), haarSwap n q (leftSites n (i.1 + 1)).card ≤
      (1 / 2 : ℝ) ^ (i.1 + 1) + (1 / 2) ^ (n - 1 - i.1) := by
    intro i
    have hi := i.2
    rw [leftSites, Fin.card_filter_val_lt, min_eq_right (by omega), haarSwap_eq (by omega) (by omega)]
    have e1 : n - (i.1 + 1) = n - 1 - i.1 := by omega
    have e2 : (q : ℝ) ^ n = (q : ℝ) ^ (i.1 + 1) * (q : ℝ) ^ (n - 1 - i.1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e1, e2]
    refine le_trans ?_ (add_le_add (hhalf (i.1 + 1)) (hhalf (n - 1 - i.1)))
    have hu : 0 < (q : ℝ) ^ (i.1 + 1) := by positivity
    have hv : 0 < (q : ℝ) ^ (n - 1 - i.1) := by positivity
    generalize (q : ℝ) ^ (i.1 + 1) = u at hu ⊢
    generalize (q : ℝ) ^ (n - 1 - i.1) = v at hv ⊢
    have e3 : u⁻¹ + v⁻¹ = (u + v) / (u * v) := by
      field_simp
      ring
    rw [e3]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only)
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (i + 1)) (n - 1),
    Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (n - 1 - i)) (n - 1)]
  have h1 := sum_half_reflect_le (n - 1)
  have h2 : ∑ i ∈ range (n - 1), (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := by
    rw [← Finset.sum_range_reflect]
    refine le_trans (Finset.sum_le_sum fun i hi => le_of_eq ?_) h1
    rw [Finset.mem_range] at hi
    congr 1
    omega
  linarith only [h1, h2]

/-- `∑_{i, j < N} 2^(-|i - j|) ≤ 3 N`. -/
theorem sum_half_dist_le (N : ℕ) :
    ∑ i ∈ range N, ∑ j ∈ range N, (1 / 2 : ℝ) ^ ((i - j) + (j - i)) ≤ 3 * N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ∀ i ∈ range N, (1 / 2 : ℝ) ^ ((i - N) + (N - i)) = (1 / 2) ^ (N - i) := fun i hi => by
      rw [Nat.sub_eq_zero_of_le (Finset.mem_range.1 hi).le, zero_add]
    have h2 : ∀ i ∈ range N, (1 / 2 : ℝ) ^ ((N - i) + (i - N)) = (1 / 2) ^ (N - i) := fun i hi => by
      rw [Nat.sub_eq_zero_of_le (Finset.mem_range.1 hi).le, add_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => (1 / 2 : ℝ) ^ ((N - j) + (j - N)))]
    simp only [Finset.sum_range_succ (fun j => (1 / 2 : ℝ) ^ ((_ - j) + (j - _)))]
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Nat.sub_self, add_zero, pow_zero]
    have h3 := sum_half_reflect_le N
    push_cast
    linarith only [ih, h3]

end WeakChainLower

end StrongKDesign

end

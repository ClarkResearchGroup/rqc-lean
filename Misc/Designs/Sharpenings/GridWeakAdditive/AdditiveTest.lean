import Designs.CutBounds.ManyCuts
import Designs.LowerBounds.WeakAdditiveBrickwork.Proof
import Designs.LowerBounds.WeakRelative.Characters

/-!
# A test for weak additive error with many independent sets

`additive_test`: let `A i` be `m` disjoint sets of `a` sites, and suppose that the total weight of a union of `j`
of them, over the gates in reversed order, is `t ^ j`. Then the sum of the products of signs over the `A i` in the site
swap test has mean `m t` and variance at most `m` under the circuit, and mean about `m q ^ (-a)` and variance at most
`4 m` under Haar. By Chebyshev's inequality an error `ε < 1` against two parallel queries forces
`(1 - ε) m (t - q ^ (-a))² = O(1)`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open StrongDesign.WeakRelativeLower (schedAct)
open StrongKDesign StrongKDesign.ScaleChain StrongKDesign.GateCount
open StrongKDesign.WeakChainLower (one_sub_le_tv)

/-- One gate on the means of the products of signs is one gate of `schedAct`. -/
private theorem gateOp_eq_gateAct {n : ℕ} (q : ℝ) (e : Edge n) (F : Finset (Fin n) → ℝ) (B : Finset (Fin n)) :
    StrongKDesign.GateCount.gateOp (q / (q ^ 2 + 1)) e F B = StrongDesign.WeakRelativeLower.gateAct q e F B := by
  have hm : ∀ (u v i : Fin n), i ∈ BlockEquilibration.pullback B u v ↔ (if i = u then v ∈ B else i ∈ B) := by
    intro u v i
    simp only [BlockEquilibration.pullback, mem_filter, mem_univ, true_and, BlockEquilibration.relabel,
      Function.update_apply, id]
    split_ifs <;> rfl
  -- a split set: the two pullbacks are the set without the edge and the set with the edge
  have hsplit : ∀ u v : Fin n, u ∈ B → v ∉ B →
      BlockEquilibration.pullback B u v = B \ {u, v} ∧ BlockEquilibration.pullback B v u = B ∪ {u, v} := by
    intro u v hu hv
    constructor
    · ext i
      rw [hm, mem_sdiff, mem_insert, mem_singleton]
      split_ifs with h1
      · subst h1
        simp [hv]
      · by_cases h2 : i = v
        · subst h2
          simp [hv]
        · simp [h1, h2]
    · ext i
      rw [hm, mem_union, mem_insert, mem_singleton]
      split_ifs with h1
      · subst h1
        simp [hu]
      · by_cases h2 : i = u
        · subst h2
          simp [hu]
        · simp [h1, h2]
  have hkeep : ∀ u v : Fin n, (u ∈ B ↔ v ∈ B) → BlockEquilibration.pullback B u v = B := by
    intro u v huv
    ext i
    rw [hm]
    split_ifs with h1
    · subst h1
      exact huv.symm
    · rfl
  unfold StrongKDesign.GateCount.gateOp StrongDesign.WeakRelativeLower.gateAct
  have hc : BlockEquilibration.Crosses B (e.1.1, e.1.2) ↔ IsConflict B e := by
    unfold BlockEquilibration.Crosses IsConflict
    tauto
  by_cases h : IsConflict B e
  · rw [ite_eq_left h, ite_eq_left (hc.2 h), BlockEquilibration.eta]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(hsplit _ _ h1 h2).1, (hsplit _ _ h1 h2).2]
      ring
    · rw [(hsplit _ _ h2 h1).1, (hsplit _ _ h2 h1).2, pair_comm e.1.2 e.1.1]
      ring
  · have huv : e.1.1 ∈ B ↔ e.1.2 ∈ B := by
      have h' := mt hc.1 h
      unfold BlockEquilibration.Crosses at h'
      exact not_not.1 h'
    rw [ite_eq_right h, ite_eq_right (mt hc.1 h), hkeep _ _ huv, hkeep _ _ huv.symm]
    ring

/-- The means in the site swap test are the total weights. -/
theorem pull_eq_schedAct {n : ℕ} (q : ℝ) (l : List (Edge n)) (B : Finset (Fin n)) :
    StrongKDesign.GateCount.pull (q / (q ^ 2 + 1)) l B = schedAct q l (fun _ => 1) B := by
  induction l generalizing B with
  | nil => rfl
  | cons e l ih =>
    have h : StrongKDesign.GateCount.pull (q / (q ^ 2 + 1)) l = schedAct q l (fun _ => 1) := funext ih
    rw [StrongDesign.WeakRelativeLower.schedAct_cons, ← h]
    exact gateOp_eq_gateAct q e _ B

/-- The mean of a sum of products of signs over the sets `A i`. -/
private theorem sum_mean {n : ℕ} {ι : Type} [Fintype ι] (A : ι → Finset (Fin n)) (P : (Fin n → Bool) → ℝ)
    {x : ℝ} (hm : ∀ i, ∑ s, chiB (A i) (patSet s) * P s = x) :
    ∑ s, (∑ i, chiB (A i) (patSet s)) * P s = Fintype.card ι * x := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, sum_congr rfl fun i _ => hm i, sum_const, card_univ, nsmul_eq_mul]

/-- The second moment of this sum for disjoint sets with equal means of the pairs. -/
private theorem sum_second {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Finset (Fin n))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (P : (Fin n → Bool) → ℝ) (hP : ∑ s, P s = 1) {y : ℝ}
    (hm : ∀ i j, i ≠ j → ∑ s, chiB (A i ∪ A j) (patSet s) * P s = y) :
    ∑ s, (∑ i, chiB (A i) (patSet s)) ^ 2 * P s =
      Fintype.card ι + Fintype.card ι * (Fintype.card ι - 1) * y := by
  have h1 : ∀ p : ι × ι, ∑ s, chiB (symmDiff (A p.1) (A p.2)) (patSet s) * P s =
      y + if p.1 = p.2 then 1 - y else 0 := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      simp [chiB, hP]
    · simp only [ite_eq_right hij, add_zero]
      rw [(hd hij).symmDiff_eq_sup, sup_eq_union]
      exact hm i j hij
  simp only [sq_sum_chiB, Finset.sum_mul]
  rw [Finset.sum_comm, sum_congr rfl fun p _ => h1 p, sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, sum_ite_eq, mem_univ, ite_true, nsmul_eq_mul]
  ring

/-- The Haar mean of the swap on `a` sites is at most `q ^ (-a) + q ^ a q ^ (-n)`. -/
private theorem haarSwap_le_add {n q a : ℕ} (hq : 2 ≤ q) :
    haarSwap n q a ≤ (q : ℝ)⁻¹ ^ a + (q : ℝ) ^ a * (q : ℝ)⁻¹ ^ n := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hN : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hq0 n
  have hu : (0 : ℝ) < (q : ℝ) ^ a := pow_pos hq0 a
  have h : (q : ℝ)⁻¹ ^ a + (q : ℝ) ^ a * (q : ℝ)⁻¹ ^ n = ((q : ℝ) ^ a + (q : ℝ) ^ n / (q : ℝ) ^ a) / (q : ℝ) ^ n := by
    rw [inv_pow, inv_pow]
    field_simp
    ring
  rw [h, haarSwap]
  exact div_le_div_of_nonneg_left (by positivity) hN (by linarith only [])

theorem additive_test {n q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {l : List (Edge n)} {ε : ℝ}
    (h : WeakErrLe (lawAvg (q := q) l.get) k ε) {ι : Type} [Fintype ι] (A : ι → Finset (Fin n)) {a : ℕ} {t δ : ℝ}
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (ha : ∀ i, (A i).card = a) (ha1 : 1 ≤ a) (han : 4 * a ≤ n)
    (ht : ∀ I : Finset ι, schedAct (q : ℝ) l.reverse (fun _ => 1) (I.biUnion A) = t ^ I.card)
    (hδ : (q : ℝ) ^ a * (q : ℝ)⁻¹ ^ n < δ) (hδt : (q : ℝ)⁻¹ ^ a + δ ≤ t) :
    (1 - ε) * Fintype.card ι * (δ - (q : ℝ) ^ a * (q : ℝ)⁻¹ ^ n) ^ 2 ≤ 32 := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hn : 1 ≤ n := by omega
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hm0 | hm0
  · simp [hm0]
  have herr : ParErrLe (randLaw q (RandomSchedule.fixed l)) 2 0 ε := by
    have h1 := randLaw_fixed (q := q) l.get
    rw [List.ofFn_get] at h1
    rw [h1]
    exact h 2 hk
  -- the means and second moments under the circuit and under Haar
  have hmP : ∀ I : Finset ι, ∑ s, chiB (I.biUnion A) (patSet s) * signLaw (listState q l) s = t ^ I.card := by
    intro I
    have h1 := trace_wallOp_listState hq l.reverse (I.biUnion A)
    rw [List.reverse_reverse] at h1
    rw [sum_chiB_signLaw, ← ht, ← pull_eq_schedAct]
    exact h1
  have hmQ : ∀ B : Finset (Fin n), ∑ s, chiB B (patSet s) * signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s =
      haarSwap n q B.card := haar_mean hq hn
  have hP1 : ∑ s, signLaw (listState q l) s = 1 := sum_signLaw (trace_listState _)
  have hQ0 := signLaw_nonneg ((isCondExp_haarCE 2 0 Unit).posSemidef _ (posSemidef_pure (zeroTwo n q)))
  have hQ1 : ∑ s, signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s = 1 :=
    sum_signLaw (by rw [(isCondExp_haarCE 2 0 Unit).trace, trace_pure])
  have hP1m := sum_mean A (signLaw (listState q l)) (x := t) fun i => by
    have h1 := hmP {i}
    rwa [singleton_biUnion, card_singleton, pow_one] at h1
  have hP2m := sum_second A hd (signLaw (listState q l)) hP1 (y := t ^ 2) fun i j hij => by
    have h1 := hmP {i, j}
    rwa [biUnion_insert, singleton_biUnion, card_pair hij] at h1
  have hQ1m := sum_mean A (signLaw (haarCE 2 0 Unit (pure (zeroTwo n q)))) (x := haarSwap n q a) fun i => by
    rw [hmQ, ha]
  have hQ2m := sum_second A hd (signLaw (haarCE 2 0 Unit (pure (zeroTwo n q)))) hQ1 (y := haarSwap n q (a + a))
    fun i j hij => by rw [hmQ, card_union_of_disjoint (hd hij), ha, ha]
  -- the number of sets
  have hmn : Fintype.card ι ≤ n := by
    have h1 : ∑ i, (A i).card ≤ n := by
      rw [← card_biUnion fun i _ j _ hij => hd hij]
      simpa using card_le_univ (univ.biUnion A)
    simp only [ha, sum_const, card_univ, smul_eq_mul] at h1
    exact (Nat.le_mul_of_pos_right _ (show 0 < a by omega)).trans h1
  have hz : (Fintype.card ι : ℝ) * ((q : ℝ) ^ (a + a) / (q : ℝ) ^ n) ≤ 3 := by
    obtain ⟨r, hr⟩ : ∃ r, n = a + a + r := ⟨n - (a + a), by omega⟩
    have h1 : Fintype.card ι ≤ 3 * q ^ r := by
      have h2 : r < 2 ^ r := Nat.lt_two_pow_self
      have h3 : 2 ^ r ≤ q ^ r := Nat.pow_le_pow_left hq r
      omega
    have h4 : (Fintype.card ι : ℝ) ≤ 3 * (q : ℝ) ^ r := by exact_mod_cast h1
    have h5 : (q : ℝ) ^ n = (q : ℝ) ^ (a + a) * (q : ℝ) ^ r := by rw [hr, pow_add]
    rw [mul_div_assoc', div_le_iff₀ (pow_pos hq0 n), h5]
    refine (mul_le_mul_of_nonneg_right h4 (pow_pos hq0 _).le).trans (le_of_eq ?_)
    ring
  have hcov := haarSwap_cov_le (n := n) hq a a
  have hh := haarSwap_le_add (n := n) (a := a) hq
  have hm1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm0
  have hVP : ∑ s, (∑ i, chiB (A i) (patSet s)) ^ 2 * signLaw (listState q l) s -
      (∑ s, (∑ i, chiB (A i) (patSet s)) * signLaw (listState q l) s) ^ 2 ≤ 4 * Fintype.card ι := by
    rw [hP1m, hP2m]
    have h1 := mul_nonneg (show (0 : ℝ) ≤ Fintype.card ι by positivity) (sq_nonneg t)
    nlinarith only [h1, hm1]
  have hVQ : ∑ s, (∑ i, chiB (A i) (patSet s)) ^ 2 * signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s -
      (∑ s, (∑ i, chiB (A i) (patSet s)) * signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s) ^ 2 ≤
      4 * Fintype.card ι := by
    rw [hQ1m, hQ2m]
    have hz0 : (0 : ℝ) ≤ (q : ℝ) ^ (a + a) / (q : ℝ) ^ n := by positivity
    generalize (q : ℝ) ^ (a + a) / (q : ℝ) ^ n = z at hz hcov hz0
    generalize haarSwap n q (a + a) = H at hcov ⊢
    generalize haarSwap n q a = g at hcov ⊢
    generalize (Fintype.card ι : ℝ) = m at hm1 hz ⊢
    have hm2 : 0 ≤ m * (m - 1) := mul_nonneg (by linarith only [hm1]) (by linarith only [hm1])
    have h1 := mul_le_mul_of_nonneg_left (show H - g * g ≤ z by linarith only [hcov]) hm2
    have h2 := mul_le_mul_of_nonneg_left hz (show 0 ≤ m by linarith only [hm1])
    have h3 := mul_nonneg (show 0 ≤ m by linarith only [hm1]) (sq_nonneg g)
    have h4 := mul_nonneg (show 0 ≤ m by linarith only [hm1]) hz0
    nlinarith only [h1, h2, h3, h4, hm1]
  have hgap : ∑ s, (∑ i, chiB (A i) (patSet s)) * signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s +
      Fintype.card ι * (δ - (q : ℝ) ^ a * (q : ℝ)⁻¹ ^ n) ≤
      ∑ s, (∑ i, chiB (A i) (patSet s)) * signLaw (listState q l) s := by
    rw [hP1m, hQ1m, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh, hδt]) (by positivity)
  have hD : 0 < Fintype.card ι * (δ - (q : ℝ) ^ a * (q : ℝ)⁻¹ ^ n) :=
    mul_pos (by linarith only [hm1]) (sub_pos.2 hδ)
  -- Chebyshev's inequality
  have h1 := (one_sub_le_tv (RandomSchedule.fixed l) (fun l => signLaw (listState q l))
    (fun _ => signLaw_nonneg (posSemidef_listState _)) (fun _ => sum_signLaw (trace_listState _)) hQ0 hQ1
    (fun s => ∑ i, chiB (A i) (patSet s)) hD (fun _ => hVP) hVQ (fun _ => hgap)).trans (tv_siteTest_le _ herr)
  have h2 : 1 - ε ≤ 8 * (4 * Fintype.card ι) / (Fintype.card ι * (δ - (q : ℝ) ^ a * (q : ℝ)⁻¹ ^ n)) ^ 2 := by
    linarith only [h1]
  rw [le_div_iff₀ (pow_pos hD 2)] at h2
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < Fintype.card ι by linarith only [hm1])
  linarith only [h2]

end StrongDesign.GridAdditive

end

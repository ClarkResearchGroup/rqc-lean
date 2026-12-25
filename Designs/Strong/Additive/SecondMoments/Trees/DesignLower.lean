import Designs.Graphs.CompleteTree
import Designs.Graphs.CompleteTreeStatement
import Designs.Strong.Additive.SecondMoments.Trees.Lower
import Designs.TwoCopies.Criteria.CriteriaProof
import Designs.TwoCopies.Criteria.RandomEdgeReduction
import Results.Strong.Additive.SecondMoments.Trees

/-!
# Design lower bound for random edges of the complete `d`-ary tree

## Main results

* `treeDesignLower : TreeDesignLower` (`Results/Strong/Additive/SecondMoments/Trees.lean`): on the complete `d`-ary tree
  of height `H` with `d ≥ 8 q⁴`, after `T ≤ 2^ℓ ⌊(n - 1)/(2 p q²)⌋` gates on uniformly random edges, with
  `ℓ(ℓ+1)/2 + m ≤ H` and `1 ≤ m`, each mixed pair of query types has a two-query experiment with advantage at
  least `1 - 2 q^(-2m)`.

The proof applies `influenceLowerSet` with source the root and targets `m` vertices at depth `m`, and bounds each
influence with `treeVoterLower`. The law of `T` i.i.d. edges is written as a `RandomSchedule`; it is invariant under
reversal, so the influences of a pair of sites are symmetric.
-/

open Finset MeasureTheory

noncomputable section

namespace StrongDesign

variable {n q d H T : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-- `T` independent edges with law `w`, as a random schedule. -/
private def iidSchedule (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) : RandomSchedule n where
  Ω := Fin T → Edge n
  prob := schedWeight w
  prob_nonneg := schedWeight_nonneg w h0
  sum_prob := by
    unfold schedWeight
    rw [← Fintype.sum_pow, h1, one_pow]
  sched := List.ofFn

private theorem integral_congr_length [NeZero q] (S : Fin T → Edge n) (F : Matrix (Reg n q) (Reg n q) ℂ → ℝ)
    (L : ℕ) (h : L = T) (S' : Fin L → Edge n) (hS : ∀ i, S' i = S (i.cast h)) :
    ∫ g, F (circuit S' g) ∂ gateMeasure q L = ∫ g, F (circuit S g) ∂ gateMeasure q T := by
  subst h
  obtain rfl : S' = S := funext hS
  rfl

private theorem iidSchedule_advantage [NeZero q] (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    {α : Type*} [Fintype α] [DecidableEq α] (Q₁ Q₂ : Query) (x : Experiment n q α) :
    (iidSchedule w h0 h1 T).advantage Q₁ Q₂ x = annAdvantage (q := q) w T Q₁ Q₂ x := by
  unfold RandomSchedule.advantage annAdvantage RandomSchedule.mean
  congr 2
  refine sum_congr rfl fun S _ => ?_
  show schedWeight w S * _ = _
  congr 1
  exact integral_congr_length S (accept Q₁ Q₂ x) _ List.length_ofFn (List.ofFn S).get fun i => List.get_ofFn S i

private theorem iidSchedule_voterInfluence (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (x y : Fin n) :
    (iidSchedule w h0 h1 T).voterInfluence q x y =
      ∑ D ∈ univ.filter (fun D : Finset (Fin n) => x ∈ D), (annVoter q w ^ T) {y} D := by
  rw [← sum_schedWeight_voterKernel q w T, sum_filter]
  change ∑ S : Fin T → Edge n, schedWeight w S * Coins.ex q (List.ofFn S) {y} (fun D => if x ∈ D then 1 else 0) = _
  simp only [Coins.ex_ofFn_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  by_cases hx : x ∈ D
  · simp [hx, Matrix.sum_apply]
  · simp [hx]

private theorem reverse_ofFn (S : Fin T → Edge n) : (List.ofFn S).reverse = List.ofFn (rev S) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, rev, Function.comp_apply]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

private theorem iidSchedule_voterInfluence_comm (hq : 2 ≤ q) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (x y : Fin n) :
    (iidSchedule w h0 h1 T).voterInfluence q x y = (iidSchedule w h0 h1 T).voterInfluence q y x := by
  rw [← voterInfluence_rev hq _ y x]
  unfold RandomSchedule.voterInfluence
  rw [RandomSchedule.mean_rev]
  refine Fintype.sum_equiv (revEquiv T) _ _ fun S => ?_
  change schedWeight w S * Coins.ex q (List.ofFn S).reverse _ _ =
    schedWeight w (rev S) * Coins.ex q (List.ofFn (rev S)) _ _
  rw [schedWeight_rev, reverse_ofFn]

/-- There are at least `d ^ k` vertices at depth `k ≤ H`. -/
private theorem pow_le_card_depth (hT : IsDaryTree d H root par ht) (k : ℕ) (hk : k ≤ H) :
    d ^ k ≤ (univ.filter fun x => ht x + k = H).card := by
  induction k with
  | zero =>
    exact card_pos.2 ⟨root, by simp [hT.ht_root]⟩
  | succ k ih =>
    have hsub : (univ.filter fun x => ht x + k = H).biUnion (daryChildren root par) ⊆
        univ.filter fun x => ht x + (k + 1) = H := by
      intro c hc
      obtain ⟨z, hz, hc⟩ := mem_biUnion.1 hc
      have h := hT.ht_child hc
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      omega
    have hdisj : ((univ.filter fun x => ht x + k = H : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (daryChildren root par) := by
      intro z _ z' _ hzz'
      refine disjoint_left.2 fun c hc hc' => hzz' ?_
      rw [← (mem_daryChildren.1 hc).2, (mem_daryChildren.1 hc').2]
    have hcard : ∀ z ∈ univ.filter (fun x => ht x + k = H), (daryChildren root par z).card = d := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      exact hT.card_daryChildren (by omega)
    refine le_trans ?_ (card_le_card hsub)
    rw [card_biUnion hdisj, sum_congr rfl hcard, sum_const, smul_eq_mul, pow_succ]
    exact Nat.mul_le_mul_right _ (ih (by omega))

private theorem sum_bound {Q D : ℝ} (hQ : 0 < Q) (hD : 8 * Q ^ 2 ≤ D) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (2 * Q / D * (2 * Q / (D + 2)) ^ (m - 1)) ≤ 1 / Q ^ m := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have h1 : 2 * Q / (D + 2) ≤ 2 * Q / D := div_le_div_of_nonneg_left (by positivity) hD0 (by linarith only)
  have h2 : 2 * Q / D ≤ 1 / (4 * Q) := by
    rw [div_le_div_iff₀ hD0 (by positivity)]
    linarith only [hD]
  have h3 : 2 * Q / D * (2 * Q / (D + 2)) ^ (m - 1) ≤ (1 / (4 * Q)) ^ m := by
    calc 2 * Q / D * (2 * Q / (D + 2)) ^ (m - 1) ≤ 2 * Q / D * (2 * Q / D) ^ (m - 1) := by gcongr
      _ = (2 * Q / D) ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
      _ ≤ (1 / (4 * Q)) ^ m := by gcongr
  have h4 : (m : ℝ) ≤ 4 ^ m := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  calc (m : ℝ) * (2 * Q / D * (2 * Q / (D + 2)) ^ (m - 1)) ≤ 4 ^ m * (1 / (4 * Q)) ^ m :=
        mul_le_mul h4 h3 (by positivity) (by positivity)
    _ = 1 / Q ^ m := by
        rw [← mul_pow, ← one_div_pow]
        congr 1
        field_simp

/-- Proof of `TreeDesignLower`. -/
theorem treeDesignLower : TreeDesignLower := by
  intro n q d H _ root par ht hT hq hd ℓ m hm hH T hTle Q₁ Q₂ hQ
  have hq4 : 2 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
  have hd2 : 2 ≤ d := by omega
  have hmH : m ≤ H := by omega
  have hdn : d ≤ n := by
    have h := hT.card_daryChildren (z := root) (by rw [hT.ht_root]; omega)
    exact h ▸ (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hn : 2 ≤ n := hd2.trans hdn
  have h0 : ∀ e : Edge n, 0 ≤ treeW root par e := treeW_nonneg
  have h1 := hT.sum_treeW hn
  obtain ⟨V, hVsub, hVcard⟩ := exists_subset_card_eq
    (((Nat.lt_pow_self (by omega : 1 < d)).le).trans (pow_le_card_depth hT m hmH))
  set X := iidSchedule (treeW root par) h0 h1 T with hX
  have ha : NotScalar (Matrix.single (⟨0, by omega⟩ : Fin q) ⟨0, by omega⟩ (1 : ℂ)) := by
    intro c hc
    have e0 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
    have e1 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
    simp [Fin.ext_iff] at e0 e1
    exact one_ne_zero (e0.trans e1.symm)
  obtain ⟨x, hx⟩ := influenceLowerSet n q hq hn X _ ha Q₁ Q₂ hQ root V
  refine ⟨x, ?_⟩
  rw [hX, iidSchedule_advantage, ← hX] at hx
  refine le_trans ?_ hx
  have hbound : ∀ v ∈ V, X.influenceFor Q₂ (Matrix.single (⟨0, by omega⟩ : Fin q) ⟨0, by omega⟩ (1 : ℂ)) root v ≤
      2 * (q : ℝ) ^ 2 / d * (2 * (q : ℝ) ^ 2 / (d + 2)) ^ (m - 1) := by
    intro v hv
    have hdepth : ht v + m = H := (mem_filter.1 (hVsub hv)).2
    have hvi : X.voterInfluence q v root ≤ 2 * (q : ℝ) ^ 2 / d * (2 * (q : ℝ) ^ 2 / (d + 2)) ^ (m - 1) := by
      rw [hX, iidSchedule_voterInfluence]
      exact treeVoterLower n q d H root par ht hT hq hd ℓ m v hm hH hdepth T hTle
    have hsym : X.voterInfluence q root v = X.voterInfluence q v root :=
      iidSchedule_voterInfluence_comm hq _ h0 h1 _ _
    cases Q₂ <;> simp only [RandomSchedule.influenceFor, X.influence_eq_voterInfluence hq ha, hsym] <;> exact hvi
  have hQpos : (0 : ℝ) < (q : ℝ) ^ 2 := by
    have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    positivity
  have hdR : 8 * ((q : ℝ) ^ 2) ^ 2 ≤ d := by
    rw [← pow_mul]
    exact_mod_cast hd
  have hsum := (sum_le_sum hbound).trans_eq (sum_const _)
  rw [hVcard, nsmul_eq_mul] at hsum
  have h2 := hsum.trans (sum_bound hQpos hdR hm)
  rw [hVcard, pow_mul]
  rw [show 2 / ((q : ℝ) ^ 2) ^ m = 1 / ((q : ℝ) ^ 2) ^ m + 1 / ((q : ℝ) ^ 2) ^ m by ring]
  linarith only [h2]

end StrongDesign

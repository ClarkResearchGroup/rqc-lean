import Designs.LowerBounds.RelativeDepth.MeanGates
import Designs.LowerBounds.RelativeDepth.Proof
import Designs.LowerBounds.RelativeInK.CutProof
import Designs.LowerBounds.RelativeInK.CutStatement
import Designs.LowerBounds.RelativeInK.Proof
import Designs.LowerBounds.RelativeMixed.Proof
import Designs.Model.RandomSchedule
import Designs.Operational.Relative
import Designs.Strong.Relative.Matchings.PairLayer
import Results.LowerBounds.RelativeError

/-!
# Weak relative error: gates at every site, for fixed and random schedules

Statements in `CutStatement.lean` and `Results/LowerBounds/RelativeError.lean`.

## Proof

`relCutBound` holds for every set `A` of sites. For a nonempty proper `A` both `q^|A|` and `q^(n−|A|)` are at least `2`,
so the Haar value `cutAccept` of the test is at most `(15/16)^(k−1)` for `1 ≤ k ≤ q^n` (`cutAccept_le`). Jensen's
inequality then gives order `k / log k` gates across `A` on average. The case `A = {v}` is the bound for one site. A
circuit of `T` layers of disjoint gates has at most `T` gates at a site.

For random matchings on `n ≥ 3` sites take `A = {u, v}` with two sites `u ≠ v`. A layer contains the gate `(u, v)` with
probability at least `1/n²`, and then no gate of this layer crosses `A`. So with probability at least `n^(−2T)` no gate
of the circuit crosses `A`, and `n^(−2T) ≤ (1 + ε) (15/16)^(k−1)`.

## Main results

* `relCutGeomMean : RelCutGeomMean`.
* `relSiteOrderLower : RelSiteOrderLower`.
* `relSiteOrder_of_isLayered`: the consequence for every random schedule of `T` layers of disjoint gates.
* `inv_sq_pow_le_mean_matching`: the probability that `T` random matchings do not cross `{u, v}`.
* `relMatchingOrderLower : RelMatchingOrderLower`.
-/

noncomputable section

namespace StrongKDesign.RelativeOrder

open StrongDesign

variable {n q k : ℕ}

/-- For a nonempty proper set `A` and `1 ≤ k ≤ q^n` the Haar value of the test is at most `(15/16)^(k−1)`. -/
theorem cutAccept_le_of_proper (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k ≤ q ^ n) {A : Finset (Fin n)} (hA : A.Nonempty)
    (hAu : A ≠ Finset.univ) : cutAccept k (q ^ A.card) (q ^ (n - A.card)) ≤ (15 / 16 : ℝ) ^ (k - 1) := by
  have hAn : A.card < n := by
    have := (Finset.card_lt_iff_ne_univ A).mpr hAu
    simpa using this
  have ha : 2 ≤ q ^ A.card := hq.trans (Nat.le_self_pow (Finset.card_pos.mpr hA).ne' q)
  have hb : 2 ≤ q ^ (n - A.card) := hq.trans (Nat.le_self_pow (by omega) q)
  have hab : q ^ A.card * q ^ (n - A.card) = q ^ n := by rw [← pow_add, Nat.add_sub_cancel' hAn.le]
  exact cutAccept_le ha hb hk (hkn.trans_eq hab.symm)

/-- **Small sides of the cut** (`RelCutGeomMean`). -/
theorem relCutGeomMean : RelCutGeomMean := by
  intro n q k X A C hq hk hkn hA hAu hC
  have hq1 : 1 ≤ q := by omega
  have hR : (0 : ℝ) < (orderRank q k : ℝ) := by exact_mod_cast orderRank_pos hq1 k
  have hC0 : 0 < C := pos_of_secRelUpper hq1 X hC
  have hP : (0 : ℝ) < (15 / 16 : ℝ) ^ (k - 1) := by positivity
  have h := (RandomSchedule.exp_neg_mean_mul_log_le X (cutGates A) hR).trans
    ((relCutBound n q k X A C hq1 hC).trans
      (mul_le_mul_of_nonneg_left (cutAccept_le_of_proper hq hk hkn hA hAu) hC0.le))
  have hlog := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, Real.log_mul hC0.ne' hP.ne', Real.log_pow, Nat.cast_sub hk, Nat.cast_one] at hlog
  have hinv : Real.log (15 / 16 : ℝ) = -Real.log (16 / 15) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv] at hlog
  have hm : 0 ≤ X.mean fun S => (cutGates A S : ℝ) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (X.prob_nonneg ω) (Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left (log_orderRank_le hq1 k) hm
  linarith only [hlog, h2]

/-- **Gates at every site** (`RelSiteOrderLower`). -/
theorem relSiteOrderLower : RelSiteOrderLower := by
  intro n q k X ε hq hn hk hkn hD v
  have hC : SecRelUpper (randLaw q X) k 0 (1 + ε) :=
    ((isRelativeDesign_scheduleLaw_iff (by omega) X k ε).1 hD k le_rfl).2
  have hv : ({v} : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have h1 := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
    omega
  have h := relCutGeomMean n q k X {v} (1 + ε) hq hk hkn (Finset.singleton_nonempty v) hv hC
  simp only [RelativeMixed.cutGates_singleton] at h
  exact h

/-- **Layered schedules.** If every schedule that `X` takes with nonzero probability consists of `T` layers of disjoint
gates and the circuit is a weak `k`-design, `1 ≤ k ≤ q^n`, with relative error `ε`, then
`(k − 1) log(16/15) − log(1 + ε) ≤ (q⁴ − 1) log(k + 1) T`. -/
theorem relSiteOrder_of_isLayered (n q k T : ℕ) (X : RandomSchedule n) (ε : ℝ) (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ q ^ n) (hX : ∀ ω, X.prob ω ≠ 0 → IsLayered (X.sched ω).get T)
    (hD : ApproxDesign.IsRelativeDesign (ApproxDesign.scheduleLaw q X) k ε) :
    ((k : ℝ) - 1) * Real.log (16 / 15) - Real.log (1 + ε) ≤ ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) * T := by
  have h := relSiteOrderLower n q k X ε hq hn hk hkn hD ⟨0, by omega⟩
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4 : 0 ≤ (q : ℝ) ^ 4 - 1 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 4
    linarith only [this]
  have hl : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  exact h.trans (mul_le_mul_of_nonneg_left (mean_siteGates_le_of_isLayered X hX _) (mul_nonneg hq4 hl))

/-! ## Random matchings -/

/-- The matching of the order `σ` contains the pair `{σ 0, σ 1}`, so none of its gates crosses this pair. -/
theorem cutGates_matchLayer_pair (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    cutGates {σ ⟨0, by omega⟩, σ ⟨1, by omega⟩} (matchLayer σ) = 0 := by
  unfold cutGates matchLayer
  rw [List.countP_eq_zero]
  intro e he
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  simp only [Finset.mem_insert, Finset.mem_singleton, σ.injective.eq_iff, Fin.mk.injEq, decide_eq_true_eq, not_not]
  omega

/-- If no layer has a gate across `A`, then the circuit has none. -/
theorem cutGates_matchSched_eq_zero {T : ℕ} {σ : Fin T → Equiv.Perm (Fin n)} {A : Finset (Fin n)}
    (h : ∀ t, cutGates A (matchLayer (σ t)) = 0) : cutGates A (matchSched σ) = 0 := by
  unfold cutGates matchSched
  rw [List.countP_eq_zero]
  intro e he
  obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 he
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hl
  exact List.countP_eq_zero.1 (h t) e hel

/-- A uniformly random order of the sites starts with `u, v` with probability `1/(n(n−1)) ≥ 1/n²`. -/
theorem inv_sq_le_perm_pair (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    ((n : ℝ) ^ 2)⁻¹ ≤ (n.factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), if σ ⟨0, by omega⟩ = u ∧ σ ⟨1, by omega⟩ = v then 1 else 0 := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => zero_ne_one (congrArg Fin.val h)
  have h := sum_perm_pair (fun a b : Fin n => if a = u ∧ b = v then (1 : ℝ) else 0) h01
  have h1 : (∑ a : Fin n, ∑ b : Fin n, if a = b then 0 else if a = u ∧ b = v then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single u (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha])
      (fun hu => absurd (Finset.mem_univ u) hu), Finset.sum_eq_single v (fun b _ hb => by simp [hb])
      (fun hv => absurd (Finset.mem_univ v) hv), ite_eq_right huv, ite_eq_left ⟨rfl, rfl⟩]
  rw [h1, mul_one] at h
  set s : ℝ := ∑ σ : Equiv.Perm (Fin n), if σ ⟨0, by omega⟩ = u ∧ σ ⟨1, by omega⟩ = v then 1 else 0 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun σ _ => by split_ifs <;> norm_num
  have hF : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [inv_mul_eq_div, le_div_iff₀ hF, inv_mul_le_iff₀ (by positivity)]
  linear_combination mul_nonneg hn0.le hs0 - h

/-- With probability at least `n^(−2T)` no gate of `T` random matchings crosses the pair `{u, v}`. -/
theorem inv_sq_pow_le_mean_matching (hn : 2 ≤ n) (T : ℕ) {u v : Fin n} (huv : u ≠ v) {x : ℝ} (hx : 0 < x) :
    ((n : ℝ) ^ 2)⁻¹ ^ T ≤ (matchingSchedule n T).mean fun S => (x ^ cutGates {u, v} S)⁻¹ := by
  refine (pow_le_pow_left₀ (by positivity) (inv_sq_le_perm_pair hn huv) T).trans ?_
  rw [mul_pow, Fintype.sum_pow, Finset.mul_sum, RandomSchedule.mean]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hc : (matchingSchedule n T).prob σ = (n.factorial : ℝ)⁻¹ ^ T := by
    change (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ = _
    rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, inv_pow]
  rw [hc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases h : ∀ t, σ t ⟨0, by omega⟩ = u ∧ σ t ⟨1, by omega⟩ = v
  · have h0 : cutGates {u, v} (matchSched σ) = 0 := cutGates_matchSched_eq_zero fun t => by
      have := cutGates_matchLayer_pair hn (σ t)
      rwa [(h t).1, (h t).2] at this
    change _ ≤ (x ^ cutGates {u, v} (matchSched σ))⁻¹
    rw [h0, pow_zero, inv_one, Finset.prod_eq_one fun t _ => ite_eq_left (h t)]
  · obtain ⟨t, ht⟩ := not_forall.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)]
    positivity

/-- **Random matchings** (`RelMatchingOrderLower`). -/
theorem relMatchingOrderLower : RelMatchingOrderLower := by
  intro n q k T ε hq hn hk hkn hD
  refine ⟨relSiteOrder_of_isLayered n q k T (matchingSchedule n T) ε hq hn hk hkn
    (fun σ _ => isLayered_matchSched σ) hD, fun hn3 => ?_⟩
  have hq1 : 1 ≤ q := by omega
  have hC : SecRelUpper (randLaw q (matchingSchedule n T)) k 0 (1 + ε) :=
    ((isRelativeDesign_scheduleLaw_iff hq1 _ k ε).1 hD k le_rfl).2
  have hC0 : 0 < 1 + ε := pos_of_secRelUpper hq1 _ hC
  have hR : (0 : ℝ) < (orderRank q k : ℝ) := by exact_mod_cast orderRank_pos hq1 k
  have huv : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => zero_ne_one (congrArg Fin.val h)
  have hAu : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have h1 := congrArg Finset.card h
    rw [Finset.card_pair huv, Finset.card_univ, Fintype.card_fin] at h1
    omega
  have h := (inv_sq_pow_le_mean_matching hn T huv hR).trans
    ((relCutBound n q k (matchingSchedule n T) _ (1 + ε) hq1 hC).trans
      (mul_le_mul_of_nonneg_left (cutAccept_le_of_proper hq hk hkn (Finset.insert_nonempty _ _) hAu) hC0.le))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_mul hC0.ne' (by positivity), Real.log_pow, Real.log_pow, Real.log_inv, Real.log_pow, Nat.cast_sub hk,
    Nat.cast_one, Nat.cast_ofNat, ← inv_div (16 : ℝ) 15, Real.log_inv] at hlog
  linarith only [hlog]

end StrongKDesign.RelativeOrder

end

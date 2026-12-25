import Designs.Model.RandomEdgeUniform
import Designs.Weak.Relative.SecondMoments.SignChain.GateSplit
import Misc.Designs.Sharpenings.PairsRelative.Potential

/-!
# One gate on a random pair

For the process on signed partitions (`SLab`), `pairMean q G X` is the mean of `G` after one gate on a uniformly random
pair of sites, multiplied by the weight `h` of the state. The potential is `partProd (h + θ ψ) X / (1 + θ)`, a product over
the parts. If there are at most `η n` parts, one gate lowers `θ` to `θ (1 - κ/n)`: a part of size `a` is hit by a gate from
a large part with probability about `2 a/n`, and gates between two small parts are rare. One large part does not contribute;
it pays for the denominator `1 + θ`.

## Main results

* `gateMean_partProd`: the mean of a product over the parts after one gate.
* `sum_charge_le`: the sum over the pairs of parts, an estimate for finite sums.
* `pairMean_potential_le`: one gate lowers `θ` to `θ (1 - κ/n)`.
-/

noncomputable section

namespace StrongDesign

open BlockEquilibration StrongKDesign Finset

variable {n : ℕ}

/-! ## A gate on a product over the parts -/

/-- The mean of `G` after the gate `e`, times the weight `h` of the state. -/
def gateMean (q : ℝ) (G : SLab n → ℝ) (e : Edge n) (X : SLab n) : ℝ :=
  if X.l e.1.1 = X.l e.1.2 then G X
  else (1 - eta q) / 2 * G (X.merge (X.l e.1.1) (X.l e.1.2)) + eta q / 2 * G (X.move e.1.1 (X.l e.1.2)) +
    eta q / 2 * G (X.move e.1.2 (X.l e.1.1))

/-- The mean of `gateMean` over the ordered pairs of sites. -/
def pairMean (q : ℝ) (G : SLab n → ℝ) (X : SLab n) : ℝ := ∑ e, unifW n e * gateMean q G e X

/-- The product of `Φ (size) (sign)` over the labels. -/
def partProd (Φ : ℕ → Bool → ℝ) (X : SLab n) : ℝ := ∏ k, Φ (X.fib k).card (X.t k)

theorem partProd_partH (q : ℝ) (X : SLab n) : partProd (partH q) X = X.h q := rfl

/-- The factors of two labels and the rest. -/
private theorem partProd_split (Φ : ℕ → Bool → ℝ) (X : SLab n) {a b : Fin n} (hab : a ≠ b) :
    partProd Φ X = Φ (X.fib a).card (X.t a) * Φ (X.fib b).card (X.t b) *
      ∏ k ∈ (univ.erase a).erase b, Φ (X.fib k).card (X.t k) := by
  unfold partProd
  rw [← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase (univ.erase a) _ (mem_erase.2 ⟨hab.symm, mem_univ b⟩),
    mul_assoc]

private theorem partProd_move (Φ : ℕ → Bool → ℝ) (X : SLab n) {i b : Fin n} (hb : X.l i ≠ b) :
    partProd Φ (X.move i b) = Φ ((X.fib (X.l i)).card - 1) (X.t (X.l i)) * Φ ((X.fib b).card + 1) (X.t b) *
      ∏ k ∈ (univ.erase (X.l i)).erase b, Φ (X.fib k).card (X.t k) := by
  have hi : i ∈ X.fib (X.l i) := SLab.mem_fib.2 rfl
  have hib : i ∉ X.fib b := fun h => hb (SLab.mem_fib.1 h)
  rw [partProd_split Φ _ hb, SLab.move_fib_old X hb.symm, SLab.move_fib_new X hb.symm, card_erase_of_mem hi,
    card_insert_of_notMem hib]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  obtain ⟨h1, h2⟩ := mem_erase.1 hk
  rw [SLab.move_fib_other X (mem_erase.1 h2).1 h1]
  rfl

private theorem partProd_merge (Φ : ℕ → Bool → ℝ) (X : SLab n) {a b : Fin n} (hab : a ≠ b) :
    partProd Φ (X.merge a b) = Φ 0 true * Φ ((X.fib a).card + (X.fib b).card) (X.t a == X.t b) *
      ∏ k ∈ (univ.erase a).erase b, Φ (X.fib k).card (X.t k) := by
  have hdisj : Disjoint (X.fib a) (X.fib b) :=
    disjoint_left.2 fun s h1 h2 => hab ((SLab.mem_fib.1 h1).symm.trans (SLab.mem_fib.1 h2))
  rw [partProd_split Φ _ hab, SLab.merge_fib_a X hab, SLab.merge_fib_b X hab, SLab.merge_t_a, SLab.merge_t_b X hab,
    card_empty, card_union_of_disjoint hdisj]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  obtain ⟨h1, h2⟩ := mem_erase.1 hk
  rw [SLab.merge_fib_other X (mem_erase.1 h2).1 h1, SLab.merge_t_other X (mem_erase.1 h2).1 h1]

/-- The relative change of the factors of the parts `k`, `l` when a gate joins them. -/
def gainRatio (q : ℝ) (Φ : ℕ → Bool → ℝ) (X : SLab n) (k l : Fin n) : ℝ :=
  pairGain q Φ (X.fib k).card (X.t k) (X.fib l).card (X.t l) /
    (Φ (X.fib k).card (X.t k) * Φ (X.fib l).card (X.t l))

/-- **One gate between different parts** multiplies the mean of a product over the parts by `1 + gainRatio`. -/
theorem gateMean_partProd (q : ℝ) {Φ : ℕ → Bool → ℝ} (h0 : Φ 0 true = 2) (hΦ : ∀ a t, 1 ≤ a → 0 < Φ a t) (X : SLab n)
    (e : Edge n) : gateMean q (partProd Φ) e X =
      partProd Φ X * (1 + if X.l e.1.1 = X.l e.1.2 then 0 else gainRatio q Φ X (X.l e.1.1) (X.l e.1.2)) := by
  unfold gateMean
  split_ifs with hab
  · rw [add_zero, mul_one]
  have ha := hΦ (X.fib (X.l e.1.1)).card (X.t (X.l e.1.1)) (card_pos.2 ⟨_, SLab.mem_fib.2 rfl⟩)
  have hb := hΦ (X.fib (X.l e.1.2)).card (X.t (X.l e.1.2)) (card_pos.2 ⟨_, SLab.mem_fib.2 rfl⟩)
  rw [partProd_merge Φ X hab, partProd_move Φ X hab, partProd_move Φ X (Ne.symm hab), partProd_split Φ X hab,
    erase_right_comm (a := X.l e.1.2), h0, gainRatio, pairGain]
  field_simp
  ring

/-- A sum over the edges is a sum over the ordered pairs of sites. -/
theorem sum_edge (f : Fin n → Fin n → ℝ) (h : ∀ i, f i i = 0) :
    ∑ e : Edge n, f e.1.1 e.1.2 = ∑ i, ∑ j, f i j := by
  rw [← Fintype.sum_prod_type', ← sum_subtype (univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2) (by simp)
    (fun e : Fin n × Fin n => f e.1 e.2), sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e.1 = e.2
  · simp [he, h]
  · simp [he]

/-- **A gate on a random pair**: the mean of a product over the parts. -/
theorem pairMean_partProd (hn : 2 ≤ n) (q : ℝ) {Φ : ℕ → Bool → ℝ} (h0 : Φ 0 true = 2)
    (hΦ : ∀ a t, 1 ≤ a → 0 < Φ a t) (X : SLab n) : pairMean q (partProd Φ) X =
      partProd Φ X * (1 + 1 / ((n : ℝ) * (n - 1)) * ∑ k, ∑ l, if k = l then 0 else
        ((X.fib k).card : ℝ) * (X.fib l).card * gainRatio q Φ X k l) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : (0 : ℝ) < n * (n - 1) := mul_pos (by linarith only [hn']) (by linarith only [hn'])
  have hedge := sum_edge (n := n) (fun i j => if X.l i = X.l j then 0 else gainRatio q Φ X (X.l i) (X.l j)) (by simp)
  -- a sum over the sites is a sum over the labels
  have hfib : ∀ f : Fin n → ℝ, ∑ i, f (X.l i) = ∑ k, ((X.fib k).card : ℝ) * f k := fun f => by
    rw [← sum_fiberwise' univ X.l f]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_const, nsmul_eq_mul]
    rfl
  have hcard : ∑ _e : Edge n, (1 : ℝ) = n * (n - 1) := by
    have h := sum_unifW hn
    simp only [unifW, sum_const, nsmul_eq_mul] at h ⊢
    rw [mul_one_div, div_eq_one_iff_eq hD.ne'] at h
    rw [mul_one, h]
  have hsum : (∑ i, ∑ j, if X.l i = X.l j then 0 else gainRatio q Φ X (X.l i) (X.l j)) =
      ∑ k, ∑ l, if k = l then 0 else ((X.fib k).card : ℝ) * (X.fib l).card * gainRatio q Φ X k l := by
    rw [hfib fun k => ∑ j, if k = X.l j then 0 else gainRatio q Φ X k (X.l j)]
    refine sum_congr rfl fun k _ => ?_
    rw [hfib fun l => if k = l then 0 else gainRatio q Φ X k l, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  simp only [pairMean, gateMean_partProd q h0 hΦ, unifW]
  rw [← mul_sum, ← mul_sum, sum_add_distrib, hcard, hedge, hsum]
  have h1 : 1 / ((n : ℝ) * (n - 1)) * (n * (n - 1)) = 1 := one_div_mul_cancel hD.ne'
  linear_combination partProd Φ X * h1

/-! ## The sum over the pairs of parts -/

/-- **Summing over the pairs of parts.** `a k` are the sizes of the parts, with sum `N` and at most `M` parts. A part of
size at least `b` contributes `-(κ'/2) x k/a k - θ δ` against every part `k`, and two small parts contribute at most `θ C`.
Every part but the largest, `g`, gets its share `-κ N x k`. -/
theorem sum_charge_le {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} {x : ι → ℝ} {ρ : ι → ι → ℝ}
    {κ κ' δ C c N M θ B : ℝ} {b : ℕ} {g : ι} (hN : ∑ k, (a k : ℝ) = N) (hM : (#{k | 1 ≤ a k} : ℝ) ≤ M)
    (hκ' : 0 ≤ κ') (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hx0 : ∀ k, 0 ≤ x k) (hxz : ∀ k, a k = 0 → x k = 0)
    (hxl : ∀ k, 1 ≤ a k → θ ≤ c * x k) (hxu : ∀ k, x k ≤ θ * B) (hs : ∀ k l, ρ k l = ρ l k)
    (h1 : ∀ k l, 1 ≤ a k → b ≤ a l → ρ k l ≤ -(κ' / 2 * (x k / a k) + θ * δ))
    (h2 : ∀ k l, 1 ≤ a k → 1 ≤ a l → ρ k l ≤ θ * C) (hg : ∀ k, a k ≤ a g) (hgb : b ≤ a g)
    (c1 : κ' * (b + b * M) + C * b * (b * M) * c ≤ (κ' - κ) * N) (c2 : κ * N * B ≤ δ * b * (N / 2 - b * M))
    (c3 : 0 ≤ N / 2 - b * M) :
    ∑ k, ∑ l, (if k = l then 0 else (a k : ℝ) * a l * ρ k l) ≤ -(κ * N * ∑ k ∈ univ.erase g, x k) := by
  -- the share of `k` in the contribution of the pair `(k, l)`
  let v : ι → ι → ℝ := fun k l => if k = l then 0 else if b ≤ a l then
    (if b ≤ a k then -(θ * δ * a k * a l) else -(κ' * x k * a l)) else if b ≤ a k then 0 else θ * C * a k * a l
  have ha0 : ∀ k, (0 : ℝ) ≤ a k := fun k => Nat.cast_nonneg _
  have hv : ∀ k l, (if k = l then 0 else (a k : ℝ) * a l * ρ k l) ≤ 1 / 2 * (v k l + v l k) := by
    -- it is enough to consider `a k ≤ a l`
    have hmain : ∀ k l, k ≠ l → a k ≤ a l → (a k : ℝ) * a l * ρ k l ≤ 1 / 2 * (v k l + v l k) := by
      intro k l hkl hle
      simp only [v, hkl, hkl.symm, ite_false]
      have hp : (0 : ℝ) ≤ a k * a l := mul_nonneg (ha0 k) (ha0 l)
      rcases Nat.eq_zero_or_pos (a k) with hk | hk
      · simp [hk, hxz k hk]
      have hk' : (0 : ℝ) < a k := by exact_mod_cast hk
      by_cases hl : b ≤ a l
      · have h := mul_le_mul_of_nonneg_left (h1 k l hk hl) hp
        have e : (a k : ℝ) * a l * -(κ' / 2 * (x k / a k) + θ * δ) =
            -(κ' / 2 * x k * a l) - θ * δ * a k * a l := by
          field_simp
          ring
        rw [e] at h
        have p1 : 0 ≤ κ' / 2 * x k * a l := mul_nonneg (mul_nonneg (div_nonneg hκ' zero_le_two) (hx0 k)) (ha0 l)
        have p2 : 0 ≤ θ * δ * a k * a l := mul_nonneg (mul_nonneg (mul_nonneg hθ hδ) (ha0 k)) (ha0 l)
        by_cases hkb : b ≤ a k
        · simp only [hl, hkb, ite_true]
          linarith only [h, p1]
        · simp only [hl, hkb, ite_true, ite_false]
          linarith only [h, p2]
      · have hkb : ¬ b ≤ a k := by omega
        simp only [hl, hkb, ite_false]
        have h := mul_le_mul_of_nonneg_left (h2 k l hk (hk.trans_le hle)) hp
        linarith only [h]
    intro k l
    by_cases hkl : k = l
    · simp [hkl, v]
    rw [ite_eq_right hkl]
    rcases le_total (a k) (a l) with h | h
    · exact hmain k l hkl h
    · have := hmain l k (Ne.symm hkl) h
      rw [hs k l]
      linarith only [this]
  have hsum : ∑ k, ∑ l, (if k = l then 0 else (a k : ℝ) * a l * ρ k l) ≤ ∑ k, ∑ l, v k l := by
    refine (sum_le_sum fun k _ => sum_le_sum fun l _ => hv k l).trans (le_of_eq ?_)
    simp only [← mul_sum, sum_add_distrib]
    rw [sum_comm (f := fun k l => v l k)]
    ring
  refine hsum.trans ?_
  -- the other sites in large and in small parts
  have hsmall : ∀ k, ∑ l, (if k = l then 0 else if b ≤ a l then (0 : ℝ) else a l) ≤ b * M := by
    intro k
    calc ∑ l, (if k = l then 0 else if b ≤ a l then (0 : ℝ) else a l) ≤ ∑ l, if 1 ≤ a l then (b : ℝ) else 0 := by
          refine sum_le_sum fun l _ => ?_
          have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
          by_cases h1 : 1 ≤ a l
          · simp only [h1, ite_true]
            split_ifs with h3 h4
            · exact hb0
            · exact hb0
            · exact_mod_cast (not_le.1 h4).le
          · have : a l = 0 := by omega
            simp [this]
      _ = b * (#{k | 1 ≤ a k} : ℝ) := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ b * M := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
  have hlarge : ∀ k, N - a k - b * M ≤ ∑ l, if k = l then 0 else if b ≤ a l then (a l : ℝ) else 0 := by
    intro k
    have h : (∑ l, if k = l then 0 else if b ≤ a l then (a l : ℝ) else 0) +
        (∑ l, (if k = l then 0 else if b ≤ a l then (0 : ℝ) else a l)) + ∑ l, (if k = l then (a l : ℝ) else 0) = N := by
      rw [← hN, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [sum_ite_eq univ k, ite_eq_left (mem_univ k)] at h
    linarith only [h, hsmall k]
  have hrow : ∀ k, ∑ l, v k l ≤ -(κ * N * if k = g then 0 else x k) := by
    intro k
    by_cases hkb : b ≤ a k
    · have e : ∑ l, v k l = -(θ * δ * a k * ∑ l, if k = l then 0 else if b ≤ a l then (a l : ℝ) else 0) := by
        rw [mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun l _ => ?_
        simp only [v, hkb, ite_true]
        split_ifs <;> ring
      have p : 0 ≤ θ * δ * a k := mul_nonneg (mul_nonneg hθ hδ) (ha0 k)
      rw [e]
      by_cases hkg : k = g
      · rw [ite_eq_left hkg, mul_zero, neg_zero]
        refine neg_nonpos.2 (mul_nonneg p (sum_nonneg fun l _ => ?_))
        split_ifs <;> simp
      rw [ite_eq_right hkg]
      have hhalf : (a k : ℝ) ≤ N / 2 := by
        have h3 : (a k : ℝ) + a g ≤ N := by
          rw [← hN, ← sum_pair hkg (f := fun k => (a k : ℝ))]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => ha0 l
        have h4 : (a k : ℝ) ≤ a g := by exact_mod_cast hg k
        linarith only [h3, h4]
      have h3 : N / 2 - b * M ≤ ∑ l, if k = l then 0 else if b ≤ a l then (a l : ℝ) else 0 := by
        linarith only [hlarge k, hhalf]
      have h4 : (b : ℝ) ≤ a k := by exact_mod_cast hkb
      have h5 : κ * N * x k ≤ κ * N * (θ * B) := by
        have hN0 : 0 ≤ N := hN ▸ sum_nonneg fun k _ => ha0 k
        exact mul_le_mul_of_nonneg_left (hxu k) (mul_nonneg hκ hN0)
      have h6 := mul_le_mul_of_nonneg_left c2 hθ
      have h7 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg hθ hδ) c3)
      have h8 := mul_le_mul_of_nonneg_left h3 p
      linarith only [h5, h6, h7, h8]
    · have hkg : k ≠ g := fun h => hkb (h ▸ hgb)
      have e : ∑ l, v k l = -(κ' * x k * ∑ l, if k = l then 0 else if b ≤ a l then (a l : ℝ) else 0) +
          θ * C * a k * ∑ l, (if k = l then 0 else if b ≤ a l then (0 : ℝ) else a l) := by
        rw [mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        simp only [v, hkb, ite_false]
        split_ifs <;> ring
      rw [e, ite_eq_right hkg]
      rcases Nat.eq_zero_or_pos (a k) with hk | hk
      · simp [hk, hxz k hk]
      have h3 : (a k : ℝ) ≤ b := by exact_mod_cast (not_le.1 hkb).le
      have h4 := mul_le_mul_of_nonneg_left (hlarge k) (mul_nonneg hκ' (hx0 k))
      have h5 := mul_le_mul_of_nonneg_left (hsmall k) (mul_nonneg (mul_nonneg hθ hC) (ha0 k))
      have hbM : 0 ≤ (b : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hM)
      have h6 : θ * C * a k * (b * M) ≤ c * x k * C * b * (b * M) := by
        refine mul_le_mul_of_nonneg_right ?_ hbM
        refine mul_le_mul (mul_le_mul_of_nonneg_right (hxl k hk) hC) h3 (ha0 k) ?_
        exact mul_nonneg (hθ.trans (hxl k hk)) hC
      have h7 := mul_le_mul_of_nonneg_left c1 (hx0 k)
      have h8 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hκ' (hx0 k))
      linarith only [h4, h5, h6, h7, h8]
  refine (sum_le_sum fun k _ => hrow k).trans (le_of_eq ?_)
  rw [sum_neg_distrib, ← mul_sum, ← sum_erase_add _ _ (mem_univ g), ite_eq_left rfl, add_zero]
  congr 2
  exact sum_congr rfl fun k hk => ite_eq_right (ne_of_mem_erase hk)

end StrongDesign

end

import Misc.Designs.StrongDesign.Theorem3bBands
import Misc.Designs.StrongDesign.DepthStatement

/-!
# Weighted band counting for the block-free depth bound

Variant of `windows_le` (`Theorem3bBands`) in which each stretch `k` carries a weight `g (min (s k) (n − s k))` with `g`
nonnegative and nonincreasing on `[1, n/2]`, and every stretch uses at least one conflict.

## Main results (namespace `StrongDesign.Thm3b`)

* `sum_U_mul_g_le`: `∑_h U_h g(U_h) ≤ 2 ∑_{u=1}^{⌊n/2⌋} g(u)` for the dyadic points `U_h = 2^{h−1} b`.
* `windows_weighted_le`: `∑_{k<R} g(min(s_k, n − s_k)) ≤ g(1) (2 + 4b/θ + 2 H(b)) + (8/θ) ∑_u g(u)`.
-/

open Finset

noncomputable section

namespace StrongDesign.Thm3b

theorem sum_union_le_of_nonneg {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (s t : Finset ℕ) :
    ∑ k ∈ s ∪ t, w k ≤ ∑ k ∈ s, w k + ∑ k ∈ t, w k := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := w)
  have h0 : 0 ≤ ∑ k ∈ s ∩ t, w k := Finset.sum_nonneg fun k _ => hw k
  linarith

theorem sum_biUnion_le_of_nonneg {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (H : Finset ℕ) (B : ℕ → Finset ℕ) :
    ∑ k ∈ H.biUnion B, w k ≤ ∑ h ∈ H, ∑ k ∈ B h, w k := by
  induction H using Finset.induction_on with
  | empty => simp
  | insert a H ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_of_nonneg hw _ _) (by linarith)

/-- `∑_h U_h g(U_h) ≤ 2 ∑_{u=1}^{⌊n/2⌋} g(u)`. -/
theorem sum_U_mul_g_le {n b : ℕ} {g : ℕ → ℝ} (hg0 : ∀ s, 0 ≤ g s)
    (hgm : ∀ s t, 1 ≤ s → s ≤ t → t ≤ n / 2 → g t ≤ g s) (hb : 1 ≤ b) :
    ∑ h ∈ hset n b, ((2 ^ (h - 1) * b : ℕ) : ℝ) * g (2 ^ (h - 1) * b) ≤ 2 * ∑ u ∈ Icc 1 (n / 2), g u := by
  set U : ℕ → ℕ := fun h => 2 ^ (h - 1) * b with hU
  have hU1 : ∀ h, 1 ≤ U h := fun h => Nat.one_le_iff_ne_zero.2 (by positivity)
  have hmemH : ∀ h ∈ hset n b, U h ≤ n / 2 := fun h hh => (Finset.mem_filter.1 hh).2
  have hterm : ∀ h ∈ hset n b, (U h : ℝ) * g (U h) ≤ 2 * ∑ s ∈ Ioc (U h / 2) (U h), g s := by
    intro h hh
    have hle : ∀ s ∈ Ioc (U h / 2) (U h), g (U h) ≤ g s := by
      intro s hs
      rw [Finset.mem_Ioc] at hs
      exact hgm s (U h) (by omega) hs.2 (hmemH h hh)
    have hc := Finset.card_nsmul_le_sum _ _ _ hle
    rw [nsmul_eq_mul, Nat.card_Ioc] at hc
    have hcard : (U h : ℝ) ≤ 2 * ((U h - U h / 2 : ℕ) : ℝ) := by
      have : U h ≤ 2 * (U h - U h / 2) := by omega
      exact_mod_cast this
    calc (U h : ℝ) * g (U h) ≤ 2 * ((U h - U h / 2 : ℕ) : ℝ) * g (U h) :=
          mul_le_mul_of_nonneg_right hcard (hg0 _)
      _ ≤ 2 * ∑ s ∈ Ioc (U h / 2) (U h), g s := by rw [mul_assoc]; linarith
  have hdisj : (↑(hset n b) : Set ℕ).PairwiseDisjoint fun h => Ioc (U h / 2) (U h) := by
    intro h hh h' hh' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs hs'
    rw [Finset.mem_Ioc] at hs hs'
    have h1 : 1 ≤ h := (Finset.mem_Icc.1 (Finset.mem_filter.1 hh).1).1
    have h1' : 1 ≤ h' := (Finset.mem_Icc.1 (Finset.mem_filter.1 hh').1).1
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.mul_le_mul_right b (two_pow_le_of_lt h1 hlt)
      simp only [hU] at hs hs'
      have : 2 * (2 ^ (h - 1) * b) ≤ 2 ^ (h' - 1) * b := by linarith
      omega
    · have := Nat.mul_le_mul_right b (two_pow_le_of_lt h1' hlt)
      simp only [hU] at hs hs'
      have : 2 * (2 ^ (h' - 1) * b) ≤ 2 ^ (h - 1) * b := by linarith
      omega
  have hsubset : (hset n b).biUnion (fun h => Ioc (U h / 2) (U h)) ⊆ Icc 1 (n / 2) := by
    intro s hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨h, hh, hs⟩ := hs
    rw [Finset.mem_Ioc] at hs
    rw [Finset.mem_Icc]
    exact ⟨by omega, le_trans hs.2 (hmemH h hh)⟩
  calc ∑ h ∈ hset n b, ((2 ^ (h - 1) * b : ℕ) : ℝ) * g (2 ^ (h - 1) * b)
      = ∑ h ∈ hset n b, (U h : ℝ) * g (U h) := rfl
    _ ≤ ∑ h ∈ hset n b, 2 * ∑ s ∈ Ioc (U h / 2) (U h), g s := Finset.sum_le_sum hterm
    _ = 2 * ∑ s ∈ (hset n b).biUnion (fun h => Ioc (U h / 2) (U h)), g s := by
        rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    _ ≤ 2 * ∑ u ∈ Icc 1 (n / 2), g u :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsubset fun s _ _ => hg0 s) (by norm_num)

/-- Weighted Step 4: every stretch uses at least one conflict, and stretch `k` has weight `g(min(s_k, n − s_k))`. -/
theorem windows_weighted_le {n R b : ℕ} {g : ℕ → ℝ} (hg0 : ∀ s, 0 ≤ g s)
    (hgm : ∀ s t, 1 ≤ s → s ≤ t → t ≤ n / 2 → g t ≤ g s) {s C : ℕ → ℕ} {θ : ℝ} (hθ : 0 < θ)
    (hb : 1 ≤ b)
    (halive : ∀ k < R, 1 ≤ s k ∧ s k + 1 ≤ n)
    (hmono : ∀ k < R, C k ≤ C (k + 1))
    (hgap1 : ∀ k < R, (1 : ℝ) ≤ (C (k + 1) : ℝ) - C k)
    (hS : ∀ k l, k ≤ l → l ≤ R → θ * ((C l : ℝ) - C k) - b ≤ (s l : ℝ) - s k) :
    ∑ k ∈ range R, g (min (s k) (n - s k)) ≤
      g 1 * (2 + 4 * b / θ + 2 * bandCount n b) + 8 / θ * ∑ u ∈ Icc 1 (n / 2), g u := by
  set U : ℕ → ℕ := fun h => 2 ^ (h - 1) * b with hU
  set w : ℕ → ℝ := fun k => g (min (s k) (n - s k)) with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => hg0 _
  set A := (range R).filter fun k => s k < b
  set A' := (range R).filter fun k => n < s k + b
  set Bd : ℕ → Finset ℕ := fun h => (range R).filter fun k => U h ≤ s k ∧ s k < 2 * U h ∧ s k ≤ n / 2
  set Bm : ℕ → Finset ℕ := fun h =>
    (range R).filter fun k => U h ≤ n - s k ∧ n - s k < 2 * U h ∧ n - s k ≤ n / 2
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hcover : range R ⊆ A ∪ A' ∪ (hset n b).biUnion fun h => Bd h ∪ Bm h := by
    intro k hk
    have hkR := Finset.mem_range.1 hk
    obtain ⟨hs1, hs2⟩ := halive k hkR
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, A, A', Bd, Bm]
    by_cases h1 : s k < b
    · exact Or.inl (Or.inl ⟨hk, h1⟩)
    by_cases h2 : n < s k + b
    · exact Or.inl (Or.inr ⟨hk, h2⟩)
    right
    by_cases h3 : s k ≤ n / 2
    · obtain ⟨h, hh1, hh2, hh3⟩ := exists_band hb (show b ≤ s k by omega)
      have hlt := @Nat.lt_two_pow_self (h - 1)
      have hp : 2 ^ (h - 1) ≤ 2 ^ (h - 1) * b := Nat.le_mul_of_pos_right _ (by omega)
      refine ⟨h, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hh1, by omega⟩, by omega⟩, Or.inl ⟨hk, hh2, hh3, h3⟩⟩
    · obtain ⟨h, hh1, hh2, hh3⟩ := exists_band hb (show b ≤ n - s k by omega)
      have hlt := @Nat.lt_two_pow_self (h - 1)
      have hp : 2 ^ (h - 1) ≤ 2 ^ (h - 1) * b := Nat.le_mul_of_pos_right _ (by omega)
      refine ⟨h, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hh1, by omega⟩, by omega⟩,
        Or.inr ⟨hk, hh2, hh3, by omega⟩⟩
  have hcardW : ∑ k ∈ range R, w k ≤ ∑ k ∈ A, w k + ∑ k ∈ A', w k +
      ∑ h ∈ hset n b, (∑ k ∈ Bd h, w k + ∑ k ∈ Bm h, w k) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcover (f := w) fun k _ _ => hw0 k
    have h2 := sum_union_le_of_nonneg hw0 (A ∪ A') ((hset n b).biUnion fun h => Bd h ∪ Bm h)
    have h3 := sum_union_le_of_nonneg hw0 A A'
    have h4 := sum_biUnion_le_of_nonneg hw0 (hset n b) (fun h => Bd h ∪ Bm h)
    have h5 : ∑ h ∈ hset n b, ∑ k ∈ Bd h ∪ Bm h, w k ≤ ∑ h ∈ hset n b, (∑ k ∈ Bd h, w k + ∑ k ∈ Bm h, w k) :=
      Finset.sum_le_sum fun h _ => sum_union_le_of_nonneg hw0 _ _
    linarith
  -- the weight of a stretch is at most `g 1`
  have hwg1 : ∀ k < R, w k ≤ g 1 := by
    intro k hk
    obtain ⟨hs1, hs2⟩ := halive k hk
    exact hgm 1 _ le_rfl (by omega) (by omega)
  -- first kind
  have hA : (A.card : ℝ) ≤ 1 + 2 * b / θ := by
    have := band_card_le hθ hmono hS A (Finset.filter_subset _ _) (lo := 1) (hi := b - 1) one_pos
      (fun k hk => by
        rw [Finset.mem_filter, Finset.mem_range] at hk
        have h1 := (halive k hk.1).1
        have h2 : s k + 1 ≤ b := hk.2
        constructor
        · exact_mod_cast h1
        · have : ((s k + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast h2
          push_cast at this; linarith)
      (fun k hk => by rw [Finset.mem_filter, Finset.mem_range] at hk; exact hgap1 k hk.1)
      (by linarith)
    have h2 : (b - 1 - 1 + b : ℝ) / (θ * 1) ≤ 2 * b / θ := by
      rw [mul_one]; exact div_le_div_of_nonneg_right (by linarith) hθ.le
    linarith
  have hA' : (A'.card : ℝ) ≤ 1 + 2 * b / θ := by
    have := band_card_le hθ hmono hS A' (Finset.filter_subset _ _) (lo := n - b + 1) (hi := n - 1) one_pos
      (fun k hk => by
        rw [Finset.mem_filter, Finset.mem_range] at hk
        have h1 := (halive k hk.1).2
        have h2 : n + 1 ≤ s k + b := hk.2
        constructor
        · have : ((n + 1 : ℕ) : ℝ) ≤ ((s k + b : ℕ) : ℝ) := by exact_mod_cast h2
          push_cast at this; linarith
        · have : ((s k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
          push_cast at this; linarith)
      (fun k hk => by rw [Finset.mem_filter, Finset.mem_range] at hk; exact hgap1 k hk.1)
      (by linarith)
    have h2 : ((n : ℝ) - 1 - (n - b + 1) + b) / (θ * 1) ≤ 2 * b / θ := by
      rw [mul_one]; exact div_le_div_of_nonneg_right (by linarith) hθ.le
    linarith
  have hWA : ∑ k ∈ A, w k ≤ g 1 * (1 + 2 * b / θ) := by
    calc ∑ k ∈ A, w k ≤ ∑ _k ∈ A, g 1 :=
          Finset.sum_le_sum fun k hk => hwg1 k (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)
      _ = A.card * g 1 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 + 2 * b / θ) * g 1 := mul_le_mul_of_nonneg_right hA (hg0 _)
      _ = _ := by ring
  have hWA' : ∑ k ∈ A', w k ≤ g 1 * (1 + 2 * b / θ) := by
    calc ∑ k ∈ A', w k ≤ ∑ _k ∈ A', g 1 :=
          Finset.sum_le_sum fun k hk => hwg1 k (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)
      _ = A'.card * g 1 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 + 2 * b / θ) * g 1 := mul_le_mul_of_nonneg_right hA' (hg0 _)
      _ = _ := by ring
  -- second kind
  have hUb : ∀ h, b ≤ U h := fun h => Nat.le_mul_of_pos_left _ (by positivity)
  have hsecond : ∀ h ∈ hset n b, ∑ k ∈ Bd h, w k ≤ g (U h) * (1 + 2 * (U h : ℝ) / θ) ∧
      ∑ k ∈ Bm h, w k ≤ g (U h) * (1 + 2 * (U h : ℝ) / θ) := by
    intro h hh
    have hUn : U h ≤ n / 2 := (Finset.mem_filter.1 hh).2
    have hU1 : 1 ≤ U h := le_trans hb (hUb h)
    have hUbR : (b : ℝ) ≤ U h := by exact_mod_cast hUb h
    have hfin : ((2 * U h - 1 : ℝ) - U h + b) / (θ * 1) ≤ 2 * (U h : ℝ) / θ := by
      rw [mul_one]; exact div_le_div_of_nonneg_right (by linarith) hθ.le
    constructor
    · have hcard := band_card_le hθ hmono hS (Bd h) (Finset.filter_subset _ _) (lo := U h) (hi := 2 * U h - 1)
        one_pos
        (fun k hk => by
          rw [Finset.mem_filter] at hk
          obtain ⟨-, h1, h2, -⟩ := hk
          constructor
          · exact_mod_cast h1
          · have : ((s k + 1 : ℕ) : ℝ) ≤ ((2 * U h : ℕ) : ℝ) := by exact_mod_cast h2
            push_cast at this; linarith)
        (fun k hk => by rw [Finset.mem_filter, Finset.mem_range] at hk; exact hgap1 k hk.1)
        (by linarith)
      calc ∑ k ∈ Bd h, w k ≤ ∑ _k ∈ Bd h, g (U h) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_filter, Finset.mem_range] at hk
            obtain ⟨hkR, h1, -, h3⟩ := hk
            have hmin : min (s k) (n - s k) = s k := min_eq_left (by omega)
            simp only [hw, hmin]
            exact hgm (U h) (s k) hU1 h1 h3
        _ = (Bd h).card * g (U h) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 + 2 * (U h : ℝ) / θ) * g (U h) :=
            mul_le_mul_of_nonneg_right (by linarith) (hg0 _)
        _ = _ := by ring
    · have hcard := band_card_le hθ hmono hS (Bm h) (Finset.filter_subset _ _) (lo := n - (2 * U h - 1))
        (hi := n - U h) one_pos
        (fun k hk => by
          rw [Finset.mem_filter, Finset.mem_range] at hk
          obtain ⟨hkR, h1, h2, -⟩ := hk
          have hsn := (halive k hkR).2
          have hc : ((n - s k : ℕ) : ℝ) = n - s k := by rw [Nat.cast_sub (by omega)]
          have h1' : ((U h : ℕ) : ℝ) ≤ ((n - s k : ℕ) : ℝ) := by exact_mod_cast h1
          have h2' : ((n - s k + 1 : ℕ) : ℝ) ≤ ((2 * U h : ℕ) : ℝ) := by exact_mod_cast h2
          push_cast at h2'
          rw [hc] at h1' h2'
          constructor <;> linarith)
        (fun k hk => by rw [Finset.mem_filter, Finset.mem_range] at hk; exact hgap1 k hk.1)
        (by linarith)
      have he : (n : ℝ) - U h - (n - (2 * U h - 1)) + b = 2 * U h - 1 - U h + b := by ring
      rw [he] at hcard
      calc ∑ k ∈ Bm h, w k ≤ ∑ _k ∈ Bm h, g (U h) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_filter, Finset.mem_range] at hk
            obtain ⟨hkR, h1, -, h3⟩ := hk
            have hmin : min (s k) (n - s k) = n - s k := min_eq_right (by omega)
            simp only [hw, hmin]
            exact hgm (U h) (n - s k) hU1 h1 h3
        _ = (Bm h).card * g (U h) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 + 2 * (U h : ℝ) / θ) * g (U h) :=
            mul_le_mul_of_nonneg_right (by linarith) (hg0 _)
        _ = _ := by ring
  have hsum := sum_U_mul_g_le hg0 hgm hb
  have hgU : ∀ h ∈ hset n b, g (U h) ≤ g 1 := by
    intro h hh
    have hU1 : 1 ≤ U h := le_trans hb (hUb h)
    exact hgm 1 (U h) le_rfl hU1 (Finset.mem_filter.1 hh).2
  have hsumB : ∑ h ∈ hset n b, (∑ k ∈ Bd h, w k + ∑ k ∈ Bm h, w k) ≤
      ∑ h ∈ hset n b, (2 * g 1 + 4 / θ * ((U h : ℝ) * g (U h))) := by
    refine Finset.sum_le_sum fun h hh => ?_
    obtain ⟨h1, h2⟩ := hsecond h hh
    have h3 := hgU h hh
    have : 2 * (g (U h) * (1 + 2 * (U h : ℝ) / θ)) = 2 * g (U h) + 4 / θ * ((U h : ℝ) * g (U h)) := by ring
    linarith
  have heq : ∑ h ∈ hset n b, (2 * g 1 + 4 / θ * ((U h : ℝ) * g (U h))) =
      2 * bandCount n b * g 1 + 4 / θ * ∑ h ∈ hset n b, ((U h : ℝ) * g (U h)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, card_hset, nsmul_eq_mul]; ring
  rw [heq] at hsumB
  have hfin : 4 / θ * ∑ h ∈ hset n b, ((U h : ℝ) * g (U h)) ≤ 8 / θ * ∑ u ∈ Icc 1 (n / 2), g u := by
    have : 4 / θ * ∑ h ∈ hset n b, ((U h : ℝ) * g (U h)) ≤ 4 / θ * (2 * ∑ u ∈ Icc 1 (n / 2), g u) :=
      mul_le_mul_of_nonneg_left (by simpa [hU] using hsum) (by positivity)
    have h8 : 4 / θ * (2 * ∑ u ∈ Icc 1 (n / 2), g u) = 8 / θ * ∑ u ∈ Icc 1 (n / 2), g u := by ring
    linarith
  have hfinal : g 1 * (1 + 2 * b / θ) + g 1 * (1 + 2 * b / θ) = g 1 * (2 + 4 * b / θ) := by ring
  show ∑ k ∈ range R, w k ≤ _
  nlinarith [hcardW, hWA, hWA', hsumB, hfin, hfinal]

end StrongDesign.Thm3b

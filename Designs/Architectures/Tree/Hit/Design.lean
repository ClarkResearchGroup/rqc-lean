import Architectures.Tree.Hit.Cert
import Architectures.Tree.Hit.Hitting
import Architectures.Tree.ModerateStatement
import Architectures.Tree.Scales.Big
import StrongDesign.Core.RandomEdgeHit
import StrongDesign.RandomEdge.Local.PoissonFixed

/-!
# Strong 2-designs from random edges of complete trees of moderate degree

* `IsDaryTree.siteRate_treeW_le`: the edges at a site have total weight at most `(d + 1)/(n - 1)`.
* `tree_hitting_gates`: the hitting bound `tree_hitting` at a fixed number of gates (`hit_fixed_of_poisson`).
* `strongDesignTreeModerate : StrongDesignTreeModerate`, from the certificates of `Hit/Cert.lean` and
  `tree_hitting_gates` through the influence and connectivity criteria (`annAdvantage_le_of_hit`).
-/

open Finset

noncomputable section

namespace StrongDesign

open Local

theorem IsDaryTree.two_le_card {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}
    (T : IsDaryTree d H root par ht) (hd : 2 ≤ d) (hH : 1 ≤ H) : 2 ≤ n := by
  have h1 := T.card_children root (by rw [T.ht_root]; exact hH)
  have h2 := Finset.card_le_univ (univ.filter fun x => x ≠ root ∧ par x = root)
  rw [h1, Fintype.card_fin] at h2
  exact hd.trans h2

/-- The edges at a site have total weight at most `(d + 1)/(n - 1)`. -/
theorem IsDaryTree.siteRate_treeW_le {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}
    (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (v : Fin n) :
    ((n : ℝ) - 1) * siteRate (treeW root par) v ≤ d + 1 := by
  refine le_trans (le_of_eq ?_) (siteRate_tree_le T v)
  unfold siteRate
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [T.graphRate_treeGraph hn e, mul_ite, mul_zero]

/-- `tree_hitting` at a fixed number of gates. -/
theorem tree_hitting_gates {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) (hcert : HasCert q d) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ a : ℕ,
      ∀ (n H : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree d H root par ht → 1 ≤ H →
        ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ C * n * H * Real.log (H + 2) ^ a ∧
          ∀ x y : Fin n, c ≤ ∑ D, (annVoter q (treeW root par) ^ N) {y} D * if x ∈ D then 1 else 0 := by
  obtain ⟨c, hc, C, hC, a, hhit⟩ := tree_hitting hq hd hcert
  obtain ⟨h₀, hpoly⟩ := TreeHit.exists_polylog_le 1 (a + 1)
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = 2 * (C * (h₀ + 4)) / c :=
    ⟨Real.sqrt (2 * (C * (h₀ + 4)) / c), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  refine ⟨c / 2 * Real.exp (-((2 * σ + 1) * (d + 1))), by positivity, C + σ + 1, by positivity, a, ?_⟩
  intro n H root par ht T hH
  have hn : 2 ≤ n := T.two_le_card hd hH
  obtain ⟨τ, hτ, hτle, hτhit⟩ := hhit n H root par ht T hH
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) - 1 := by linarith only [hn2]
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hlog1 : 1 ≤ Real.log (H + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith only [hHr])]
    linarith only [Real.exp_one_lt_d9, hHr]
  have hlogle : Real.log (H + 2) ≤ H + 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith only [hHr] : (0 : ℝ) < H + 2)
    linarith only [this]
  -- the time is at most a constant times the number of edges
  have hτn : τ ≤ C * (h₀ + 4) * ((n : ℝ) - 1) := by
    have h1 : 2 ^ (H + 1) ≤ 2 * n + 3 := by
      have h2 := Nat.pow_le_pow_left hd H
      have h3 : d ^ H + 1 ≤ n := T.treeBig_pow_lt_card hH
      rw [pow_succ]
      omega
    have h2 : ((H : ℝ) + 1) ^ (a + 1) ≤ h₀ + 2 * n := by
      have h := hpoly (H + 1) (2 * n) h1
      rw [one_mul] at h
      exact_mod_cast h
    have h3 : (H : ℝ) * Real.log (H + 2) ^ a ≤ ((H : ℝ) + 1) ^ (a + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by linarith only) (pow_le_pow_left₀ (by linarith only [hlog1]) hlogle a) (by positivity)
        (by positivity)
    have h4 : (h₀ : ℝ) + 2 * n ≤ (h₀ + 4) * ((n : ℝ) - 1) := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) h₀) (sub_nonneg.2 hn1), hn2]
    have h5 := mul_le_mul_of_nonneg_left (h3.trans (h2.trans h4)) hC.le
    calc τ ≤ C * H * Real.log (H + 2) ^ a := hτle
      _ = C * (H * Real.log (H + 2) ^ a) := by ring
      _ ≤ C * ((h₀ + 4) * ((n : ℝ) - 1)) := h5
      _ = _ := by ring
  have hw := fun e => treeW_nonneg (root := root) (par := par) e
  have hw1 := T.sum_treeW hn
  have hrate : graphRate (treeGraph root par) = fun e => ((n : ℝ) - 1) * treeW root par e :=
    funext fun e => T.graphRate_treeGraph hn e
  set Λ : ℝ := ((n : ℝ) - 1) * τ with hΛdef
  set s : ℝ := σ * ((n : ℝ) - 1) with hs
  have hΛ : 0 < Λ := mul_pos (by linarith only [hn1]) hτ
  have hs0 : 0 < s := mul_pos hσ (by linarith only [hn1])
  have hsΛ : 2 * Λ ≤ c * s ^ 2 := by
    have e : c * s ^ 2 = 2 * (((n : ℝ) - 1) * (C * (h₀ + 4) * ((n : ℝ) - 1))) := by
      rw [hs, mul_pow, hσ2]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτn (by linarith only [hn1])) two_pos.le
  refine ⟨⌈Λ + s⌉₊, Nat.ceil_pos.2 (by linarith only [hΛ, hs0]), ?_, fun x y => ?_⟩
  · have h1 := (Nat.ceil_lt_add_one (by linarith only [hΛ, hs0] : 0 ≤ Λ + s)).le
    set X : ℝ := H * Real.log (H + 2) ^ a with hX
    have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hHr (one_le_pow₀ hlog1)
    have h2 : τ + σ + 1 ≤ (C + σ + 1) * X := by
      have h3 : C * H * Real.log (H + 2) ^ a = C * X := by rw [hX]; ring
      rw [h3] at hτle
      nlinarith only [hτle, mul_le_mul_of_nonneg_left hX1 hσ.le, hX1]
    have h4 : Λ + s + 1 ≤ n * (τ + σ + 1) := by
      rw [hΛdef, hs]
      nlinarith only [hτ, hσ, hn2]
    calc (⌈Λ + s⌉₊ : ℝ) ≤ n * (τ + σ + 1) := h1.trans h4
      _ ≤ n * ((C + σ + 1) * X) := mul_le_mul_of_nonneg_left h2 (by linarith only [hn2])
      _ = _ := by rw [hX]; ring
  · have hhitW : c ≤ semi q (treeW root par) univ Λ (ind x) {y} := by
      have h := hτhit x y
      rwa [hrate, semi_smul_rate] at h
    have hW1 : siteRate (treeW root par) x ≤ 1 := by
      rw [← hw1]
      unfold siteRate
      refine sum_le_sum fun e _ => ?_
      split_ifs
      · exact le_rfl
      · exact hw e
    refine le_trans ?_ (hit_fixed_of_poisson hq hw hw1 hs0 hsΛ le_rfl hW1 hΛ.le hhitW (Nat.le_ceil _)
      (Nat.ceil_lt_add_one (by linarith only [hΛ, hs0])).le)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    have h1 := T.siteRate_treeW_le hn x
    have h0 : 0 ≤ siteRate (treeW root par) x := by
      unfold siteRate
      exact sum_nonneg fun e _ => by split_ifs <;> [exact hw e; exact le_rfl]
    have h2 : 2 * s + 1 ≤ (2 * σ + 1) * ((n : ℝ) - 1) := by
      rw [hs]
      linarith only [hn1]
    calc (2 * s + 1) * siteRate (treeW root par) x
        ≤ (2 * σ + 1) * ((n : ℝ) - 1) * siteRate (treeW root par) x := mul_le_mul_of_nonneg_right h2 h0
      _ = (2 * σ + 1) * (((n : ℝ) - 1) * siteRate (treeW root par) x) := by ring
      _ ≤ (2 * σ + 1) * (d + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem strongDesignTreeModerate : StrongDesignTreeModerate := by
  intro q d hq hd hcase
  have hcert : HasCert q d := by
    rcases hcase with ⟨rfl, h22⟩ | h
    · exact hasCert_two hd h22
    · exact hasCert_of_lt hq h
  obtain ⟨c, hc, C, hC, a, hhit⟩ := tree_hitting_gates hq hd hcert
  refine ⟨C * (4 / c + 2) + 18, by positivity, a, ?_⟩
  intro n H _ root par ht T hH ε hε hε1 T' hT' Q₁ Q₂ α _ _ x
  have hn : 2 ≤ n := T.two_le_card hd hH
  obtain ⟨N, hN, hNle, hNhit⟩ := hhit n H root par ht T hH
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith only [hn2]
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hlog1 : 1 ≤ Real.log (H + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith only [hHr])]
    linarith only [Real.exp_one_lt_d9, hHr]
  have hnε : (2 : ℝ) ≤ n / ε := by
    rw [le_div_iff₀ hε]
    linarith only [hn2, hε1]
  set L := Real.log (n / ε) with hL
  have h2L : Real.log 2 ≤ L := Real.log_le_log two_pos hnε
  have hL2 : 1 / 2 ≤ L := by
    have h1 := Real.log_two_gt_d9
    norm_num at h1
    linarith only [h1, h2L]
  have hn0 : (n : ℝ) ≠ 0 := by linarith only [hn2]
  have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  have hLsq : Real.log (2 * (n : ℝ) ^ 2 / ε) ≤ 3 * L := by
    have e : Real.log (2 * (n : ℝ) ^ 2 / ε) = Real.log 2 + 2 * L + Real.log ε := by
      rw [hL, Real.log_div (by positivity) hε.ne', Real.log_mul two_ne_zero (pow_ne_zero 2 hn0),
        Real.log_div hn0 hε.ne', Real.log_pow]
      push_cast
      ring
    linarith only [e, h2L, hlogε]
  set X : ℝ := H * Real.log (H + 2) ^ a with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hHr (one_le_pow₀ hlog1)
  have hXn : 0 ≤ n * X * L := by positivity
  have hTe : (C * (4 / c + 2) + 18) * n * H * Real.log (H + 2) ^ a * L =
      C * (4 / c + 2) * (n * X * L) + 18 * (n * X * L) := by
    rw [hX]
    ring
  rw [hTe] at hT'
  have hCc : 0 ≤ C * (4 / c + 2) * (n * X * L) := mul_nonneg (by positivity) hXn
  refine annAdvantage_le_of_hit hq hn (fun e => treeW_nonneg e) (T.sum_treeW hn) hN hc (fun x y _ => hNhit x y)
    (one_div_pos.2 hn1) (fun A hA => T.le_cutW_treeW hA) hε hε1 (le_trans ?_ hT') (le_trans ?_ hT') Q₁ Q₂ α x
  · have h1 : 4 / (3 * c) * Real.log (2 * (n : ℝ) ^ 2 / ε) + 1 ≤ (4 / c + 2) * L := by
      have h2 := mul_le_mul_of_nonneg_left hLsq (by positivity : 0 ≤ 4 / (3 * c))
      have h3 : 4 / (3 * c) * (3 * L) = 4 / c * L := by field_simp
      linarith only [h2, h3, hL2]
    have hN' : (N : ℝ) ≤ C * (n * X) := by
      refine hNle.trans_eq ?_
      rw [hX]
      ring
    calc (N : ℝ) * (4 / (3 * c) * Real.log (2 * (n : ℝ) ^ 2 / ε) + 1) ≤ N * ((4 / c + 2) * L) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
      _ ≤ C * (n * X) * ((4 / c + 2) * L) := mul_le_mul_of_nonneg_right hN' (by positivity)
      _ = C * (4 / c + 2) * (n * X * L) := by ring
      _ ≤ _ := by linarith only [hXn]
  · rw [div_div_eq_mul_div, div_one]
    have h1 : (n : ℝ) - 1 ≤ n * X := by nlinarith only [hX1, hn2]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [hL2] : 0 ≤ L)
    linarith only [h2, hCc]

end StrongDesign

end

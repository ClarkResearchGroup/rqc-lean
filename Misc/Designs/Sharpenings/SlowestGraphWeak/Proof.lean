import Misc.Designs.Sharpenings.SlowestGraphWeak.Count
import Misc.Designs.Sharpenings.SlowestGraphWeak.Design
import Misc.Designs.Sharpenings.SlowestGraphWeak.Walls
import Misc.Designs.Sharpenings.TorusWeakRel.Asymptotics

/-!
# The slowest graph for weak 2-designs with relative error

* `weakRelConnected : WeakRelConnected`: on every connected graph with `E` edges, `(1 + δ) E log (n/ε) / weakGap q`
  gates on random edges give a weak 2-design with relative error `ε`.
* `lollipopWeakLower : LollipopWeakLower`: the lower bound on a lollipop.
* `slowestGraphWeak : SlowestGraphWeak`: both bounds together, with at most `n²/2` edges.
-/

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration
open StrongKDesign (reE reW)

/-! ## Constants -/

/-- `weakGap q` is one minus the factor `eta q` of a gate with one end in a set. -/
theorem one_sub_eta (q : ℕ) : 1 - eta (q : ℝ) = weakGap q := by
  have h : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  unfold eta weakGap
  rw [eq_div_iff h, sub_mul, one_mul, div_mul_cancel₀ _ h]
  ring

theorem weakGap_pos {q : ℕ} (hq : 2 ≤ q) : 0 < weakGap q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hq']
  unfold weakGap
  exact div_pos (pow_pos h1 2) (by positivity)

/-- The logarithm of a large number of sites is large. -/
theorem exists_log_ge (K : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K ≤ Real.log n := by
  obtain ⟨n₀, h⟩ := exists_nat_ge (Real.exp K)
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 : Real.exp K ≤ n := h.trans (Nat.cast_le.2 hn)
  exact (Real.le_log_iff_exp_le ((Real.exp_pos K).trans_le h1)).2 h1

/-- A fixed `ε` does not change the leading term. -/
theorem exists_log_div_le {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (1 + δ / 2) * Real.log ((n : ℝ) / ε) ≤ (1 + δ) * Real.log n := by
  obtain ⟨n₀, h⟩ := exists_log_ge ((1 + δ / 2) * -Real.log ε / (δ / 2))
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 ((le_max_right _ _).trans hn))
  have h1 := h n ((le_max_left _ _).trans hn)
  rw [div_le_iff₀ (half_pos hδ)] at h1
  rw [Real.log_div hn0 hε.ne']
  linarith only [h1]

/-! ## The upper bound -/

/-- **Weak 2-designs with relative error on every connected graph.** The mean of an exponential of the number of blocks
is at most `1 + ε` after `(1 + δ) E log (n/ε) / weakGap q` gates, from every state, and this bounds both sides of the
relative error. -/
theorem weakRelConnected : WeakRelConnected := by
  intro q δ hq hδ
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨n₁, h₁⟩ := exists_iterate_powParts_le_one_add hq' hδ (one_le_blockCoeff hq)
  refine ⟨max n₁ 2, fun n hn G _ hG ε hε hε1 T hT => ?_⟩
  obtain ⟨hn₁, hn2⟩ : n₁ ≤ n ∧ 2 ≤ n := max_le_iff.1 hn
  have hw : IsEdgeLaw (reW G) (reE G : ℝ) := isEdgeLaw_reW hn2 hG
  have h3 : (1 + δ) * ((reE G : ℝ) * Real.log ((n : ℝ) / ε) / (1 - eta (q : ℝ))) ≤ T := by
    rw [one_sub_eta]
    exact hT
  exact isRelativeDesign_of_edgeMean hn2 hq hw.nonneg hw.sum_eq_one
    (h₁ n hn₁ (reW G) (reE G : ℝ) hw ε hε hε1 T h3)

/-! ## The lower bound -/

/-- **On a lollipop fewer than `(1 - δ) n² log n / (2 weakGap q)` gates are not enough.** The proof fixes a
small `a` and then a constant `m`, for which the rate `κ` of `lollipop_trace_lower` is at most `(1 + a) weakGap q`. That
bound gives `n (1 - κ/E)^T ≤ 64 m ε log n`, but for so few gates the left side is at least `n^(8 a)`. -/
theorem lollipopWeakLower : LollipopWeakLower := by
  intro q ε δ hq hε hδ
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hg := weakGap_pos hq
  -- the parameters `a` and `m`
  obtain ⟨a, ha⟩ : ∃ a, a = min δ 1 / 16 := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact div_pos (lt_min hδ one_pos) (by norm_num)
  have ha1 : a ≤ 1 / 16 := by
    rw [ha]
    linarith only [min_le_right δ 1]
  have haδ : 16 * a ≤ δ := by
    rw [ha]
    linarith only [min_le_left δ 1]
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / (a * weakGap q))
  obtain ⟨m, hm⟩ : ∃ m, m = N + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hNm : (N : ℝ) ≤ m := Nat.cast_le.2 (by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 - cWall (2 * m) (q : ℝ) := ⟨_, rfl⟩
  have hκ1 : κ ≤ (1 + a) * weakGap q := by
    have h1 := one_sub_cWall_le hq hm1
    have h2 : 2 / (m : ℝ) ≤ a * weakGap q := by
      have h3 := hN.trans hNm
      rw [div_le_iff₀ (mul_pos ha0 hg)] at h3
      rw [div_le_iff₀ hm0]
      linarith only [h3]
    rw [hκ]
    linarith only [h1, h2]
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact sub_nonneg.2 (cWall_le_one hq' _)
  have hκ2 : κ ≤ 1 := by
    rw [hκ]
    exact sub_le_self _ (cWall_nonneg hq' (by omega))
  -- the number of sites
  obtain ⟨x₁, hx₁⟩ := TorusWeak.poly_le_exp one_pos (16 * m) 1
  obtain ⟨x₂, hx₂⟩ := TorusWeak.poly_le_exp (mul_pos (by norm_num : (0 : ℝ) < 8) ha0) (64 * m * ε + 1) 1
  obtain ⟨n₁, h₁⟩ := path_length ha0
  obtain ⟨n₂, h₂⟩ := exists_nat_ge (2 / a)
  obtain ⟨n₃, h₃⟩ := exists_log_ge (max 1 (max x₁ x₂))
  refine ⟨max (max n₁ n₂) (max n₃ 4), fun n hn => ?_⟩
  obtain ⟨hn₁, hn₂⟩ : n₁ ≤ n ∧ n₂ ≤ n := max_le_iff.1 ((le_max_left _ _).trans hn)
  obtain ⟨hn₃, hn4⟩ : n₃ ≤ n ∧ 4 ≤ n := max_le_iff.1 ((le_max_right _ _).trans hn)
  refine ⟨SlowestGraph.lollipop_connected (by omega), fun T hT k hk h => ?_⟩
  have h' := h.of_le hk
  obtain ⟨hL, hLa, hnL⟩ := h₁ n hn₁
  obtain ⟨L, hLe⟩ : ∃ L, L = n / Nat.log 2 n := ⟨_, rfl⟩
  rw [← hLe] at h' hL hLa hnL
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith only [hn4']
  have hxm := h₃ n hn₃
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log n := ⟨_, rfl⟩
  rw [← hx] at hxm hnL hT
  have hexp : Real.exp x = n := by rw [hx, Real.exp_log hn0]
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hxm
  have hx0 : 0 < x := by linarith only [hx1]
  have hb1 : 16 * m * x ≤ n := by
    have h4 := hx₁ x ((le_max_left _ _).trans ((le_max_right _ _).trans hxm))
    rwa [pow_one, one_mul, hexp] at h4
  have hb2 : (64 * m * ε + 1) * x ≤ Real.exp (8 * a * x) := by
    have h4 := hx₂ x ((le_max_right _ _).trans ((le_max_right _ _).trans hxm))
    rwa [pow_one] at h4
  have han : 2 ≤ a * n := by
    have h4 : 2 / a ≤ (n : ℝ) := h₂.trans (Nat.cast_le.2 hn₂)
    rw [div_le_iff₀ ha0] at h4
    linarith only [h4]
  -- the number of gates
  have hT2 : (T : ℝ) * (2 * weakGap q) ≤ (1 - 16 * a) * ((n : ℝ) ^ 2 * x) := by
    have h4 := mul_le_mul_of_nonneg_right hT (mul_pos two_pos hg).le
    rw [mul_assoc (1 - δ), div_mul_cancel₀ _ (mul_pos two_pos hg).ne'] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right (by linarith only [haδ]) (mul_nonneg (sq_nonneg _) hx0.le))
  have hE := SlowestGraph.le_two_mul_reE_lollipop hL.le
  obtain ⟨g1, g2⟩ := gates_arith ha0 ha1 hκ1 hx0.le (by linarith only [hn4']) han hLa hE (Nat.cast_nonneg T) hT2
  have hE2 : (2 : ℝ) ≤ (reE (lollipop n L) : ℝ) := by
    have h4 : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn4']
    have h5 : (11 / 16 : ℝ) * 16 ≤ (1 - 5 * a) * (n : ℝ) ^ 2 :=
      mul_le_mul (by linarith only [ha1]) h4 (by norm_num) (by linarith only [ha1])
    linarith only [g1, h5]
  have p1 := exp_neg_le_pow hκ0 hκ2 hE2 g2
  have p2 := lollipop_trace_lower hq hL hm1 (by exact_mod_cast hE2) hε.le h'
  rw [← hκ] at p2
  obtain ⟨P, hP⟩ : ∃ P, P = (1 - κ / (reE (lollipop n L) : ℝ)) ^ T := ⟨_, rfl⟩
  rw [← hP] at p1 p2
  have hP0 : 0 ≤ P := (Real.exp_pos _).le.trans p1
  -- the path is long compared with `m`
  have hL4 : 4 * (m : ℝ) ≤ L := by
    have h4 : 4 * (m : ℝ) * (4 * x) ≤ L * (4 * x) := by linarith only [hb1, hnL]
    exact le_of_mul_le_mul_right h4 (by linarith only [hx0])
  have hL4' : 2 * m ≤ L := by
    have h4 : 4 * m ≤ L := by exact_mod_cast hL4
    omega
  rw [Nat.cast_sub hL4', Nat.cast_mul, Nat.cast_ofNat] at p2
  have p3 : (L : ℝ) * P ≤ 16 * m * ε := by
    have h4 := mul_le_mul_of_nonneg_right (by linarith only [hL4] : (L : ℝ) ≤ 2 * ((L : ℝ) - 2 * m)) hP0
    linarith only [h4, p2]
  have p4 : (n : ℝ) * P ≤ 64 * m * ε * x := by
    have h4 := mul_le_mul_of_nonneg_right hnL hP0
    have h5 := mul_le_mul_of_nonneg_left p3 (by linarith only [hx0] : 0 ≤ 4 * x)
    linarith only [h4, h5]
  have p5 : Real.exp (8 * a * x) ≤ n * P := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left p1 hn0.le)
    rw [← hexp, ← Real.exp_add]
    congr 1
    ring
  linarith only [hb2, p4, p5, hx1]

/-! ## Both bounds -/

/-- A graph has at most `n²/2` edges, and a fixed `ε` does not change the leading term. -/
private theorem edges_count_le {q n : ℕ} (hq : 2 ≤ q) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {δ ε : ℝ}
    (hδ : 0 < δ) (h : (1 + δ / 2) * Real.log ((n : ℝ) / ε) ≤ (1 + δ) * Real.log n) :
    (1 + δ / 2) * ((reE G : ℝ) * Real.log ((n : ℝ) / ε) / weakGap q) ≤
      (1 + δ) * ((n : ℝ) ^ 2 * Real.log n / (2 * weakGap q)) := by
  have hg := weakGap_pos hq
  have hE0 : (0 : ℝ) ≤ (reE G : ℝ) := Nat.cast_nonneg _
  have h1 : (reE G : ℝ) * Real.log n / weakGap q ≤ (n : ℝ) ^ 2 * Real.log n / (2 * weakGap q) := by
    rw [div_le_div_iff₀ hg (mul_pos two_pos hg)]
    have h2 := mul_le_mul_of_nonneg_right (SlowestGraph.two_mul_reE_le_sq G)
      (mul_nonneg (Real.log_natCast_nonneg n) hg.le)
    linarith only [h2]
  calc (1 + δ / 2) * ((reE G : ℝ) * Real.log ((n : ℝ) / ε) / weakGap q)
      = (reE G : ℝ) / weakGap q * ((1 + δ / 2) * Real.log ((n : ℝ) / ε)) := by ring
    _ ≤ (reE G : ℝ) / weakGap q * ((1 + δ) * Real.log n) := mul_le_mul_of_nonneg_left h (div_nonneg hE0 hg.le)
    _ = (1 + δ) * ((reE G : ℝ) * Real.log n / weakGap q) := by ring
    _ ≤ (1 + δ) * ((n : ℝ) ^ 2 * Real.log n / (2 * weakGap q)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith only [hδ])

/-- **The lollipop is the slowest graph for weak relative error**, to leading order. -/
theorem slowestGraphWeak : SlowestGraphWeak := by
  intro q ε δ hq hε hε1 hδ
  obtain ⟨n₁, h₁⟩ := weakRelConnected q (δ / 2) hq (half_pos hδ)
  obtain ⟨n₂, h₂⟩ := lollipopWeakLower q ε δ hq hε hδ
  obtain ⟨n₃, h₃⟩ := exists_log_div_le hδ hε
  refine ⟨max (max n₁ n₂) n₃, fun n hn => ?_⟩
  obtain ⟨hn₁, hn₂⟩ : n₁ ≤ n ∧ n₂ ≤ n := max_le_iff.1 ((le_max_left _ _).trans hn)
  have hn₃ : n₃ ≤ n := (le_max_right _ _).trans hn
  refine ⟨fun G _ hG T hT => ?_, h₂ n hn₂⟩
  exact h₁ n hn₁ G hG ε hε hε1 T ((edges_count_le hq G hδ (h₃ n hn₃)).trans hT)

end StrongDesign.SlowestGraphWeak

end

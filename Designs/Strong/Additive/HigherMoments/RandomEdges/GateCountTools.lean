import Designs.Constants.PolynomialBounds
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.BoundedDegree
import Results.Constants
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.MinCutLaw
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.MixtureInvariance

/-!
# Arithmetic and graph lemmas for the gate counts of random edges

These lemmas are used in `GateCount.lean`, which proves the gate counts. `G` has `E`
edges, edge connectivity `c` and edge expansion at least `h`. The theorems with counts from `k − 1` strong 2-designs are
in `Misc/Designs/Architectures/RandomEdges/Depth.lean`.

## Main results

* `one_le_exSeedC`, `ex_reT2_le`: the strong 2-design count at accuracy `η` is at most
  `exSeedC q · (E/h) (log n + 1 + log (1/η))`.
* `ex_cut_bounds`: every cut has at least `h` edges, so `h ≤ c`, `h ≤ E` and `E/c ≤ E/h`.
* `ex_log_min_le`, `ex_rowA_min_le`: `log (1/θ)` and `rowA k n θ` at accuracy `θ = min ε (1/4)`.
* `ex_two_mul_reT2_le`, `ex_count_le`: the count from a 2-design with error `θ⁴/(160000 k⁶)`, for edge expansion.
* `ex_diam_seed_le`, `ex_diam_log_le`: the same in terms of the diameter.
* `two_mul_reE_le`: `2 E ≤ n d` for maximum degree at most `d`.
* `starGraph_adj`, `starGraph_connected`, `reE_starGraph`, `starGraph_expansion`: the star is connected and has `n − 1`
  edges and edge expansion at least `1`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k d : ℕ} {h : ℝ}

/-! ## Counting -/

theorem one_le_exSeedC (q : ℕ) : 1 ≤ exSeedC q := by
  unfold exSeedC
  norm_num

/-- The strong 2-design count at accuracy `η` is at most `exSeedC (E/h) (log n + 1 + log (1/η))`. -/
theorem ex_reT2_le (hn : 2 ≤ n) {E : ℕ} (hE : 0 < E) (hh : 0 < h) (hhE : h ≤ E) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    (reT2 n q E h η : ℝ) ≤ exSeedC q * ((E : ℝ) / h * (Real.log n + 1 + Real.log (1 / η))) := by
  have hΛ := ma_log_n_nonneg n
  have hS : 0 < Real.log n + 1 := by linarith
  have hX : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rwa [le_div_iff₀ hη, one_mul])
  have h1 := me_reT2_le (q := q) hn hE hh hhE (C := Real.log (1 / η) / (2 * (Real.log n + 1))) hη (by positivity)
    (le_of_eq (by field_simp))
  refine h1.trans (le_of_eq ?_)
  unfold exSeedC
  field_simp

/-- Every cut of a graph with edge expansion at least `h` has at least `h` edges, so `h ≤ c ≤ E`. -/
theorem ex_cut_bounds {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hn : 2 ≤ n) (hh : 0 < h)
    (hexp : EdgeExpansionGe G h) {c : ℕ} (hc : IsMinCut G c) :
    h ≤ c ∧ h ≤ reE G ∧ (reE G : ℝ) / c ≤ reE G / h := by
  obtain ⟨-, hcE, -⟩ := hc.bounds (me_connected hn hh hexp)
  have hhc : h ≤ c := by
    obtain ⟨-, S, hS, hS', hcard⟩ := hc
    rw [← hcard]
    exact me_le_cut hh.le hexp hS hS'
  exact ⟨hhc, hhc.trans (by exact_mod_cast hcE), div_le_div_of_nonneg_left (Nat.cast_nonneg _) hh hhc⟩

/-- `log (1/θ) ≤ log (1/ε) + log 4` for `θ = min ε (1/4)`. -/
theorem ex_log_min_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (1 / min ε (1 / 4)) ≤ Real.log (1 / ε) + Real.log 4 := by
  have hε0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [le_div_iff₀ hε, one_mul])
  rcases le_total ε (1 / 4) with h | h
  · rw [min_eq_left h]
    linarith [ma_log_four.1]
  · rw [min_eq_right h, me_log_quarter]
    linarith

/-! ## The seed error `θ⁴/(160000 k⁶)`

`isCoherentDesign_of_seed_polyK` (`PolynomialInK/Design.lean`) needs a 2-design with this error. The lemmas compare the count of
such a 2-design with `rowA k n θ = k log(2k) log(2nk/θ)`. -/

section SeedCount

variable {θ : ℝ}

theorem ex_seedErr_pos (hθ : 0 < θ) (hk : 2 ≤ k) : 0 < θ ^ 4 / (160000 * (k : ℝ) ^ 6) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  positivity

theorem ex_seedErr_le_one (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hk : 2 ≤ k) : θ ^ 4 / (160000 * (k : ℝ) ^ 6) ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h4 : θ ^ 4 ≤ 1 := pow_le_one₀ hθ.le (by linarith)
  have h6 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hk1
  have hk6 : 0 < 160000 * (k : ℝ) ^ 6 := by linarith
  rw [div_le_one hk6]
  linarith

/-- `log (1/η) ≤ 4 log (1/θ) + 6 log k + 25/2` for `η = θ⁴/(160000 k⁶)`. -/
theorem ex_log_inv_seedErr_le (hθ : 0 < θ) (hk : 2 ≤ k) :
    Real.log (1 / (θ ^ 4 / (160000 * (k : ℝ) ^ 6))) ≤ 4 * Real.log (1 / θ) + 6 * Real.log k + 25 / 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : Real.log 160000 ≤ 25 / 2 := by
    have h2 : Real.log 160000 ≤ Real.log (2 ^ 18) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h2
    push_cast at h2
    have h3 := Real.log_two_lt_d9
    linarith
  have hk6 : (k : ℝ) ^ 6 ≠ 0 := (pow_pos hk0 6).ne'
  have hθ4 : θ ^ 4 ≠ 0 := (pow_pos hθ 4).ne'
  have e1 : Real.log (1 / (θ ^ 4 / (160000 * (k : ℝ) ^ 6))) =
      Real.log (160000 * (k : ℝ) ^ 6) - Real.log (θ ^ 4) := by
    rw [one_div_div, Real.log_div (mul_ne_zero (by norm_num) hk6) hθ4]
  have e2 : Real.log (160000 * (k : ℝ) ^ 6) = Real.log 160000 + Real.log ((k : ℝ) ^ 6) :=
    Real.log_mul (by norm_num) hk6
  have e3 : Real.log ((k : ℝ) ^ 6) = 6 * Real.log k := by
    rw [Real.log_pow]
    norm_num
  have e4 : Real.log (θ ^ 4) = 4 * Real.log θ := by
    rw [Real.log_pow]
    norm_num
  have e5 : Real.log (1 / θ) = -Real.log θ := by rw [one_div, Real.log_inv]
  linarith only [h1, e1, e2, e3, e4, e5]

/-- `log (2nk/ε) = log 2 + log n + log k + log (1/ε)`. -/
theorem ex_log_two_mul_div {ε : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) :
    Real.log (2 * n * k / ε) = Real.log 2 + Real.log n + Real.log k + Real.log (1 / ε) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h2n : 2 * (n : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hn0
  rw [show 2 * (n : ℝ) * k / ε = 2 * n * k * (1 / ε) by ring,
    Real.log_mul (mul_ne_zero h2n hk0) (one_div_pos.2 hε).ne', Real.log_mul h2n hk0, Real.log_mul two_ne_zero hn0]

theorem ex_log_two_le_log {m : ℕ} (hm : 2 ≤ m) : Real.log 2 ≤ Real.log m :=
  Real.log_le_log two_pos (by exact_mod_cast hm)

theorem ex_mul_log_nonneg (hk : 2 ≤ k) : 0 ≤ (k : ℝ) * Real.log (2 * k) :=
  mul_nonneg (Nat.cast_nonneg k) (zero_le_one.trans (one_le_log_two_mul hk))

theorem ex_rowA_nonneg {ε : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) : 0 ≤ rowA k n ε := by
  have h1 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [le_div_iff₀ hε, one_mul])
  have h2 : 0 ≤ Real.log (2 * n * k / ε) := by
    rw [ex_log_two_mul_div hk hn hε]
    linarith [Real.log_two_gt_d9, ma_log_n_nonneg n, ma_log_n_nonneg k]
  unfold rowA
  exact mul_nonneg (ex_mul_log_nonneg hk) h2

/-- Twice the count of a 2-design with error `θ⁴/(160000 k⁶)` is at most `476 (E/h) k log(2k) log(2nk/θ)`. -/
theorem ex_two_mul_reT2_le (hk : 2 ≤ k) (hn : 2 ≤ n) {E : ℕ} (hE : 0 < E) (hh : 0 < h) (hhE : h ≤ E) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) :
    2 * (reT2 n q E h (θ ^ 4 / (160000 * (k : ℝ) ^ 6)) : ℝ) ≤ 476 * ((E : ℝ) / h * rowA k n θ) := by
  have hW : 0 ≤ (E : ℝ) / h := by positivity
  have h1 := ex_reT2_le (q := q) hn hE hh hhE (ex_seedErr_pos hθ hk) (ex_seedErr_le_one hθ hθ4 hk)
  have h2 := ex_log_inv_seedErr_le hθ hk
  have h3 := ex_log_two_mul_div hk hn hθ
  have hl : (69 : ℝ) / 100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hn2 := ex_log_two_le_log hn
  have hk2 := ex_log_two_le_log hk
  have h4 : 2 * Real.log 2 ≤ Real.log (1 / θ) := by
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [← e]
    exact ma_log_four_le hθ hθ4
  have h5 : Real.log n + 1 + Real.log (1 / (θ ^ 4 / (160000 * (k : ℝ) ^ 6))) ≤ 7 * Real.log (2 * n * k / θ) := by
    linarith only [h2, h3, hl, hn2, hk2, h4]
  have h6 : Real.log (2 * n * k / θ) ≤ rowA k n θ := by
    unfold rowA
    exact le_mul_of_one_le_left (by linarith only [h3, hl, hn2, hk2, h4])
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ k)) (one_le_log_two_mul hk))
  have h7 : (E : ℝ) / h * (Real.log n + 1 + Real.log (1 / (θ ^ 4 / (160000 * (k : ℝ) ^ 6)))) ≤
      (E : ℝ) / h * (7 * rowA k n θ) :=
    mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h6 (by norm_num))) hW
  have h34 : exSeedC q = 34 := rfl
  rw [h34] at h1
  linarith only [h1, h7]

/-- `rowA` at accuracy `min ε (1/4)` is at most `5/3` of `rowA` at accuracy `ε`. -/
theorem ex_rowA_min_le {ε : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    rowA k n (min ε (1 / 4)) ≤ 5 / 3 * rowA k n ε := by
  have h1 := ex_log_min_le hε hε1
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hX : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [le_div_iff₀ hε, one_mul])
  have hθ0 : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have hn2 := ex_log_two_le_log hn
  have hk2 := ex_log_two_le_log hk
  have h2 : Real.log (2 * n * k / min ε (1 / 4)) ≤ 5 / 3 * Real.log (2 * n * k / ε) := by
    rw [ex_log_two_mul_div hk hn hθ0, ex_log_two_mul_div hk hn hε]
    linarith only [h1, e, hX, hn2, hk2]
  have h3 := mul_le_mul_of_nonneg_left h2 (ex_mul_log_nonneg hk)
  unfold rowA
  linarith only [h3]

/-- The sum of the counts for edge expansion: `476 X + P a ≤ 2 P Y` if `a ≤ X ≤ (5/3) Y` and `P ≥ 2380`. -/
theorem ex_count_le {P t a X Y : ℝ} (hP : 2380 ≤ P) (hY : 0 ≤ Y) (h1 : t ≤ 476 * X) (h2 : a ≤ X)
    (h3 : X ≤ 5 / 3 * Y) : t + P * a ≤ 2 * P * Y := by
  have hP0 : 0 ≤ P := le_trans (by norm_num) hP
  have c1 : P * a ≤ P * (5 / 3 * Y) := mul_le_mul_of_nonneg_left (h2.trans h3) hP0
  have c2 : 2380 / 3 * Y ≤ 1 / 3 * P * Y := mul_le_mul_of_nonneg_right (by linarith) hY
  linarith only [h1, h3, c1, c2]

/-- The exponent of the 2-design count from the diameter `D`, with `Q = q²`, `a = k log(2k)`, `N = log n`, `K = log k`,
`X = log (1/ε)`, `L = log (1/θ)` and `l = log 2`. -/
theorem ex_diam_seed_le {Q a D N K X L l : ℝ} (hQ : 4 ≤ Q) (ha : 11 / 4 ≤ a) (hD : 1 ≤ D) (hN : N ≤ Q * D)
    (hl : 69 / 100 ≤ l) (hK : l ≤ K) (hX : 0 ≤ X) (hL : L ≤ X + 2 * l) :
    D + (N + (4 * L + 6 * K + 25 / 2)) ≤ (1 + Q) * a * (D + (l + K + X)) := by
  have hQ1 : (5 : ℝ) ≤ 1 + Q := by linarith
  have h1 : 5 * 1 ≤ (1 + Q) * D := mul_le_mul hQ1 hD zero_le_one (by linarith)
  have h2 : 11 / 4 * ((1 + Q) * D) ≤ a * ((1 + Q) * D) := mul_le_mul_of_nonneg_right ha (by linarith)
  have h3 : 5 * (11 / 4) ≤ (1 + Q) * a := mul_le_mul hQ1 ha (by norm_num) (by linarith)
  have h4 : 5 * (11 / 4) * (l + K + X) ≤ (1 + Q) * a * (l + K + X) := mul_le_mul_of_nonneg_right h3 (by linarith)
  linarith only [h1, h2, h4, hN, hl, hK, hX, hL]

/-- The logarithm `log (2nk/θ)` in terms of the diameter, in the notation of `ex_diam_seed_le`. -/
theorem ex_diam_log_le {Q D N K X L l : ℝ} (hQ : 4 ≤ Q) (hD : 1 ≤ D) (hN : N ≤ Q * D) (hl : 69 / 100 ≤ l) (hK : l ≤ K)
    (hX : 0 ≤ X) (hL : L ≤ X + 2 * l) : l + N + K + L ≤ 2 * (1 + Q) * (D + (l + K + X)) := by
  have h1 : 0 ≤ Q * D := mul_nonneg (by linarith) (by linarith)
  have h2 : 5 * (l + K + X) ≤ (1 + Q) * (l + K + X) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith only [h1, h2, hD, hN, hl, hK, hX, hL]

end SeedCount

/-! ## Corollaries -/

/-- A graph of maximum degree at most `d` has at most `d n / 2` edges. -/
theorem two_mul_reE_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hdeg : MaxDegLe G d) : 2 * reE G ≤ n * d := by
  rw [reE_eq_card_edgeFinset, ← G.sum_degrees_eq_twice_card_edges]
  refine (Finset.sum_le_card_nsmul Finset.univ _ d fun v _ => ?_).trans (by simp)
  refine le_trans (le_of_eq ?_) (hdeg v)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

/-! ## The star -/

theorem starGraph_adj (c i j : Fin n) : (starGraph c).Adj i j ↔ i ≠ j ∧ (i = c ∨ j = c) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The star is connected. -/
theorem starGraph_connected (c : Fin n) : (starGraph c).Connected := by
  have h : ∀ u, (starGraph c).Reachable u c := fun u => by
    by_cases hu : u = c
    · subst hu; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ((starGraph_adj c u c).2 ⟨hu, Or.inr rfl⟩)
  exact (SimpleGraph.connected_iff _).2 ⟨fun u v => (h u).trans (h v).symm, ⟨c⟩⟩

/-- There are `n − 1` ordered edges ending at a given site. -/
theorem card_edge_snd (i : Fin n) : (Finset.univ.filter fun e : Edge n => e.1.2 = i).card = n - 1 := by
  have ht : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [← ht]
  refine Finset.card_bij (fun e _ => e.1.1) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact Finset.mem_erase.2 ⟨fun h => e.2 (h.trans he.symm), Finset.mem_univ _⟩
  · intro e₁ he₁ e₂ he₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact Subtype.ext (Prod.ext h (he₁.trans he₂.symm))
  · intro j hj
    exact ⟨⟨(j, i), (Finset.mem_erase.1 hj).1⟩, by simp, rfl⟩

theorem sum_ite_snd (i : Fin n) : ∑ e : Edge n, (if e.1.2 = i then (1 : ℝ) else 0) = ((n - 1 : ℕ) : ℝ) := by
  rw [← card_edge_snd i, Finset.natCast_card_filter]

theorem sum_ite_fst (i : Fin n) : ∑ e : Edge n, (if e.1.1 = i then (1 : ℝ) else 0) = ((n - 1 : ℕ) : ℝ) := by
  rw [← sum_ite_snd i]
  exact Fintype.sum_equiv edgeSwapEquiv _ _ fun _ => rfl

/-- An ordered edge of the star starts or ends at the centre, not both. -/
theorem star_ite (c : Fin n) (f : Edge n → ℝ) (e : Edge n) :
    (if (starGraph c).Adj e.1.1 e.1.2 then f e else 0) =
      (if e.1.1 = c then f e else 0) + (if e.1.2 = c then f e else 0) := by
  have hne := e.2
  by_cases h1 : e.1.1 = c <;> by_cases h2 : e.1.2 = c
  · exact absurd (h1.trans h2.symm) hne
  · rw [ite_eq_left ((starGraph_adj c _ _).2 ⟨hne, Or.inl h1⟩), ite_eq_left h1, ite_eq_right h2, add_zero]
  · rw [ite_eq_left ((starGraph_adj c _ _).2 ⟨hne, Or.inr h2⟩), ite_eq_right h1, ite_eq_left h2, zero_add]
  · rw [ite_eq_right (fun h => ((starGraph_adj c _ _).1 h).2.elim h1 h2), ite_eq_right h1, ite_eq_right h2, add_zero]

/-- The star has `n − 1` edges. -/
theorem reE_starGraph (c : Fin n) : reE (starGraph c) = n - 1 := by
  have h := reCard_filter_adj (starGraph c)
  have h2 : ((Finset.univ.filter fun e : Edge n => (starGraph c).Adj e.1.1 e.1.2).card : ℝ) =
      2 * ((n - 1 : ℕ) : ℝ) := by
    rw [Finset.natCast_card_filter]
    calc ∑ e : Edge n, (if (starGraph c).Adj e.1.1 e.1.2 then (1 : ℝ) else 0)
        = ∑ e : Edge n, ((if e.1.1 = c then (1 : ℝ) else 0) + (if e.1.2 = c then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl fun e _ => star_ite c (fun _ => 1) e
      _ = 2 * ((n - 1 : ℕ) : ℝ) := by rw [Finset.sum_add_distrib, sum_ite_fst, sum_ite_snd]; ring
  rw [h] at h2
  have h3 : 2 * reE (starGraph c) = 2 * (n - 1) := by exact_mod_cast h2
  omega

/-- The star has edge expansion at least `1`. -/
theorem starGraph_expansion (c : Fin n) : EdgeExpansionGe (starGraph c) 1 := by
  intro A _ hA
  rw [one_mul]
  refine Nat.cast_le.2 ?_
  by_cases hc : c ∈ A
  · have h1 : A.card ≤ (Aᶜ).card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    refine h1.trans (Finset.card_le_card_of_injOn (fun j => (c, j)) ?_ ?_)
    · intro j hj
      have hj' : j ∉ A := Finset.mem_compl.1 (Finset.mem_coe.1 hj)
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc, Finset.mem_compl.2 hj'⟩, ?_⟩)
      exact (starGraph_adj c _ _).2 ⟨fun h => hj' (by rw [← show c = j from h]; exact hc), Or.inl rfl⟩
    · intro x _ y _ h
      exact (Prod.mk.inj h).2
  · refine Finset.card_le_card_of_injOn (fun i => (i, c)) ?_ ?_
    · intro i hi
      have hi' : i ∈ A := Finset.mem_coe.1 hi
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi', Finset.mem_compl.2 hc⟩, ?_⟩)
      exact (starGraph_adj c _ _).2 ⟨fun h => hc (by rw [← show i = c from h]; exact hi'), Or.inr rfl⟩
    · intro x _ y _ h
      exact (Prod.mk.inj h).1

end StrongKDesign

end

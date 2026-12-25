import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.NoGlobalPair
import Designs.Strong.Additive.HigherMoments.RandomEdges.BoundedDegree

/-!
# Arithmetic and graph lemmas for the gate counts of random edges

These lemmas are used in `GateCount.lean`, which proves the gate counts. `G` has `E`
edges, edge connectivity `c` and edge expansion at least `h`. The theorems with counts from `k − 1` strong 2-designs are
in `Misc/Designs/Architectures/RandomEdges/Depth.lean`.

## Main results

* `one_le_exSeedC`, `ex_reT2_le`: the strong 2-design count at accuracy `η` is at most
  `exSeedC q · (E/h) (log n + 1 + log (1/η))`.
* `ex_cut_bounds`: every cut has at least `h` edges, so `h ≤ c`, `h ≤ E` and `E/c ≤ E/h`.
* `ex_log_min_le`, `ex_log_le`: bounds on the logarithms at accuracy `min ε (1/4)`.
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

/-- `log n + 1 + log (1/θ) ≤ 5 log (n/ε)` for `θ = min ε (1/4)`. -/
theorem ex_log_le (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log n + 1 + Real.log (1 / min ε (1 / 4)) ≤ 5 * Real.log (n / ε) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hl := Real.log_two_gt_d9
  norm_num at hl
  have hε0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [le_div_iff₀ hε, one_mul])
  have e1 : Real.log (n / ε) = Real.log n + Real.log (1 / ε) := by
    rw [div_eq_mul_one_div, Real.log_mul hn0.ne' (by positivity)]
  have h4 := ex_log_min_le hε hε1
  rw [e1]
  linarith [ma_log_four.2]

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

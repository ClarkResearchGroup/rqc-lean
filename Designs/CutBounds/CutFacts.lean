import Designs.Constants.PolynomialBounds
import Designs.Graphs.MinCuts
import Designs.CutBounds.ManyCuts
import Designs.CutBounds.OneCut

/-!
# Edge cuts and the gate count of a 2-design

`G` is a connected graph with `E` edges and smallest cut `c` (`IsMinCut`), and gates are Haar on uniformly random
edges of `G`.

## Main results

* `X_of_design`: if `T₂` gates have `(2, 0)`-error at most `1/4`, then `E/c` and all `(E/κ) log r_κ`, `r_κ` the number
  of classes at scale `κ ≥ c`, are at most `256 T₂`.
* `cut_facts`: `1 ≤ c`, every cut has at least `c` edges, and `c n ≤ 2 E`.
-/

open Finset Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SetChain ScaleChain

variable {n q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- **What the 2-design pays for.** If `T₂` gates have `(2, 0)`-error at most `1/4`, then `E/c` and all `(E/κ) log r_κ`,
`r_κ` the number of classes at scale `κ ≥ c`, are at most `256 T₂`. -/
theorem X_of_design (hq : 2 ≤ q) (hn : 3 ≤ n) (hconn : G.Connected) {c T₂ : ℕ} (hc : IsMinCut G c) (hc1 : 1 ≤ c)
    (h : ParErrLe (iidLawW n q (reW G) T₂) 2 0 (1 / 4)) :
    (G.edgeFinset.card : ℝ) / c ≤ 256 * (T₂ : ℝ) ∧ ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
      (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ 256 * (T₂ : ℝ) := by
  have hE := reE_pos (by omega) hconn
  obtain ⟨-, A, hA, hA', hcard⟩ := hc
  have h1 := graph_log_lower_of_parErrLe hq hn hA hA' hcard le_rfl h
  have hl : 1 ≤ Real.log (1 / (1 / 4 : ℝ)) := by
    rw [one_div_one_div]; linarith [ma_log_four.1]
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have h0 : 0 ≤ (reE G : ℝ) / c := by positivity
  have h2 : (reE G : ℝ) / c ≤ 24 * T₂ := by nlinarith
  rw [← reE_eq_card_edgeFinset]
  refine ⟨h2.trans (by linarith [Nat.cast_nonneg (α := ℝ) T₂]), fun κ hκ _ => ?_⟩
  have h3 := classes_log_le hq (by omega) hE (hc1.trans hκ) h
  have h4 : (reE G : ℝ) / κ ≤ (reE G : ℝ) / c :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hc0 (by exact_mod_cast hκ)
  linarith

/-- The facts on the minimum cut `c` that the entropy theorem uses. -/
theorem cut_facts (hn : 2 ≤ n) (hconn : G.Connected) {c : ℕ} (hc : IsMinCut G c) :
    1 ≤ c ∧ (∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) ∧ c * n ≤ 2 * G.edgeFinset.card := by
  have hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card :=
    fun A h h' => card_bd_ge_of_isEdgeConnected hc.1 h h'
  refine ⟨(hc.bounds hconn).1, hcut, ?_⟩
  have h1 : ∀ x : Fin n, c ≤ G.degree x := by
    intro x
    have h2 := hcut {x} (singleton_nonempty x) (fun h => by
      have := congrArg Finset.card h
      simp at this
      omega)
    refine h2.trans ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    · obtain ⟨a, -, b⟩ := mem_bd.1 hp
      rw [mem_singleton] at a
      simpa [a] using b
    · have a := (mem_bd.1 hp).1
      have b := (mem_bd.1 hp').1
      rw [mem_singleton] at a b
      exact Prod.ext (a.trans b.symm) h
  have h3 := sum_le_sum fun x (_ : x ∈ univ) => h1 x
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
  linarith [Nat.mul_comm c n]

end StrongKDesign

end

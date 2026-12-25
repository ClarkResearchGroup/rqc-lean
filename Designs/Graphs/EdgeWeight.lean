import Designs.Graphs.EdgeColouring
import Designs.Graphs.ExpansionStatement
import Designs.Model.GraphWeightStatement
import Designs.Graphs.TreePacking
import RqcLean.Graph.EdgeBoundary
import Designs.Model.RandomEdgeUniform

/-!
# The uniform ordered-edge weight of a graph

`reW G` puts weight `1/(2E)` on each of the `2E` ordered adjacent pairs of a graph `G` with `E = reE G` edges
(`Designs/Model/GraphWeightStatement.lean`). This file relates it to the edge list `gEdges G`
(`EdgeColouring.lean`) and to the cut weight `cutW` of the strong 2-design seeds. Blueprint:
section 5.GR of `Notes/wip/witness/random_edge_blueprint.md`, section 2 M1, M2.

## Main results

* `reEdges_eq_gEdges`, `reE_eq`: the Statement-file edge set is `gEdges G` (`rfl`).
* `reE_pos`: a connected graph on `n ≥ 2` sites has an edge; `reW_nonneg`.
* `reCard_filter_adj`: there are `2E` ordered adjacent pairs.
* `sum_reW_mul` (**Lemma A**): for `f` invariant under `edgeSwap`, `E · Σ_e reW G e · f e = Σ_{e ∈ gEdges G} f e`;
  `sum_reW`: `reW G` is a probability vector once `E > 0`.
* `reE_eq_card_edgeFinset`: `E = |G.edgeFinset|`; `sum_edge_cross`, `sum_edge_cross'`, `sum_adj_const`,
  `sum_edge_bound`: sums over ordered edges, split by whether the edge crosses the boundary of a set.
* `cutW_reW`: `cutW (reW G) A = |∂A| / E` with `∂A` the adjacent pairs of `A × Aᶜ`; `card_boundary_compl`:
  `|∂Aᶜ| = |∂A|`.
* `reChat_cut_le` (**Lemma B(2)**): under `EdgeExpansionGe G h`, every non-absorbed `A` has
  `reChat n E h · |A| (n − |A|) ≤ cutW (reW G) A`.
* `me_reW_top`: on the complete graph `reW` is the uniform weight `unifW n` on ordered pairs.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- The Statement-file edge set is `gEdges G`. -/
theorem reEdges_eq_gEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : reEdges G = gEdges G := rfl

theorem reE_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : reE G = (gEdges G).card := rfl

theorem reW_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Edge n) : 0 ≤ reW G e := by
  unfold reW
  split_ifs
  · positivity
  · exact le_rfl

/-- Sum over the ordered adjacent pairs of a swap-invariant function: every edge of `gEdges G` counts twice. -/
theorem sum_adj_ite (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (g : Edge n → ℝ)
    (hg : ∀ e, g (edgeSwap e) = g e) :
    ∑ e, (if G.Adj e.1.1 e.1.2 then g e else 0) = 2 * ∑ e ∈ gEdges G, g e := by
  have hsplit : ∀ e : Edge n, (if G.Adj e.1.1 e.1.2 then g e else 0) =
      (if e.1.1 < e.1.2 ∧ G.Adj e.1.1 e.1.2 then g e else 0) +
        (if e.1.2 < e.1.1 ∧ G.Adj e.1.1 e.1.2 then g e else 0) := by
    intro e
    rcases lt_or_gt_of_ne e.2 with h | h
    · simp [h, lt_asymm h]
    · simp [h, lt_asymm h]
  have h1 : ∑ e ∈ gEdges G, g e = ∑ e, (if e.1.1 < e.1.2 ∧ G.Adj e.1.1 e.1.2 then g e else 0) :=
    Finset.sum_filter _ _
  have h2 : ∑ e : Edge n, (if e.1.2 < e.1.1 ∧ G.Adj e.1.1 e.1.2 then g e else 0) =
      ∑ e : Edge n, (if e.1.1 < e.1.2 ∧ G.Adj e.1.1 e.1.2 then g e else 0) :=
    Fintype.sum_equiv edgeSwapEquiv _ _ fun e => by
      show _ = (if e.1.2 < e.1.1 ∧ G.Adj e.1.2 e.1.1 then g (edgeSwap e) else 0)
      simp only [hg, G.adj_comm e.1.2 e.1.1]
  calc ∑ e, (if G.Adj e.1.1 e.1.2 then g e else 0)
      = ∑ e, ((if e.1.1 < e.1.2 ∧ G.Adj e.1.1 e.1.2 then g e else 0) +
          (if e.1.2 < e.1.1 ∧ G.Adj e.1.1 e.1.2 then g e else 0)) :=
        Finset.sum_congr rfl fun e _ => hsplit e
    _ = 2 * ∑ e ∈ gEdges G, g e := by rw [Finset.sum_add_distrib, h2, h1]; ring

/-- There are `2E` ordered adjacent pairs. -/
theorem reCard_filter_adj (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Finset.univ.filter fun e : Edge n => G.Adj e.1.1 e.1.2).card = 2 * reE G := by
  have h := sum_adj_ite G (fun _ => (1 : ℝ)) (fun _ => rfl)
  simp only [Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [reE_eq]
  exact_mod_cast h

/-- **Lemma A.** For `f` invariant under `edgeSwap`, `E · Σ_e reW G e · f e = Σ_{e ∈ gEdges G} f e`. -/
theorem sum_reW_mul (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Edge n → ℝ)
    (hf : ∀ e, f (edgeSwap e) = f e) : (reE G : ℝ) * ∑ e, reW G e * f e = ∑ e ∈ gEdges G, f e := by
  have h := sum_adj_ite G (fun e => 1 / (2 * (reE G : ℝ)) * f e) (fun e => by simp only [hf])
  have h' : ∑ e, reW G e * f e =
      ∑ e, (if G.Adj e.1.1 e.1.2 then 1 / (2 * (reE G : ℝ)) * f e else 0) :=
    Finset.sum_congr rfl fun e _ => by simp only [reW, ite_mul, zero_mul]
  rw [h', h, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos (reE G) with h0 | h0
  · have hG : gEdges G = ∅ := Finset.card_eq_zero.1 h0
    simp [hG]
  · have hE : (reE G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
    rw [show (reE G : ℝ) * (2 * (1 / (2 * (reE G : ℝ)) * ∑ e ∈ gEdges G, f e)) =
        ((reE G : ℝ) * (reE G : ℝ)⁻¹) * ∑ e ∈ gEdges G, f e by ring, mul_inv_cancel₀ hE, one_mul]

/-- `cutW (reW G) A = |∂A| / E`, `∂A` the adjacent pairs of `A × Aᶜ`. -/
theorem cutW_reW (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) :
    cutW (reW G) A = (((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card : ℝ) / (reE G : ℝ) := by
  have hsplit : ∀ e : Edge n, (if IsConflict A e then reW G e else 0) =
      (if e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2 then 1 / (2 * (reE G : ℝ)) else 0) +
        (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.2 e.1.1 then 1 / (2 * (reE G : ℝ)) else 0) := by
    intro e
    have h3' : G.Adj e.1.2 e.1.1 ↔ G.Adj e.1.1 e.1.2 := G.adj_comm _ _
    by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A <;> by_cases h3 : G.Adj e.1.1 e.1.2 <;>
      simp [IsConflict, reW, h1, h2, h3, h3']
  have hY : ∑ e : Edge n, (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.2 e.1.1 then 1 / (2 * (reE G : ℝ)) else 0) =
      ∑ e : Edge n, (if e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2 then 1 / (2 * (reE G : ℝ)) else 0) :=
    Fintype.sum_equiv edgeSwapEquiv _ _ fun _ => rfl
  have hcard : (Finset.univ.filter fun e : Edge n => e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2).card =
      ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
      exact ⟨⟨he.1, he.2.1⟩, he.2.2⟩
    · intro e₁ _ e₂ _ h
      exact Subtype.ext h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hx
      have hne : x.1 ≠ x.2 := fun h => hx.1.2 (by rw [← h]; exact hx.1.1)
      refine ⟨⟨x, hne⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx.1.1, hx.1.2, hx.2⟩
  unfold cutW
  rw [Finset.sum_filter, Finset.sum_congr rfl fun e _ => hsplit e, Finset.sum_add_distrib, hY, ← two_mul,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
  ring

/-- The boundary of `Aᶜ` has as many adjacent pairs as the boundary of `A`. -/
theorem card_boundary_compl (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) :
    ((Aᶜ ×ˢ Aᶜᶜ).filter fun x => G.Adj x.1 x.2).card =
      ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card := by
  refine Finset.card_bij (fun x _ => x.swap) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, not_not, Prod.fst_swap,
      Prod.snd_swap] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.symm⟩
  · intro a _ b _ h
    exact Prod.swap_injective h
  · intro x hx
    refine ⟨x.swap, ?_, Prod.swap_swap x⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, not_not, Prod.fst_swap,
      Prod.snd_swap] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.symm⟩

/-- Arithmetic of Lemma B(2): an expansion bound on the smaller side gives `h a (n − a) ≤ n X`. -/
private theorem cut_arith {h a m X : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) (hX : 0 ≤ X)
    (hcase : h * a ≤ X ∨ h * (m - a) ≤ X) : h * a * (m - a) ≤ m * X := by
  rcases hcase with h1 | h1
  · calc h * a * (m - a) ≤ X * (m - a) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ m * X := by nlinarith [mul_nonneg ha hX]
  · calc h * a * (m - a) = a * (h * (m - a)) := by ring
      _ ≤ a * X := mul_le_mul_of_nonneg_left h1 ha
      _ ≤ m * X := mul_le_mul_of_nonneg_right ham hX

section
variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- A connected graph on at least two sites has an edge. -/
theorem reE_pos (hn : 2 ≤ n) (hconn : G.Connected) : 0 < reE G := by
  have key : ∀ {u v : Fin n}, G.Walk u v → u ≠ v → ∃ w, G.Adj u w := by
    intro u v p huv
    cases p with
    | nil => exact absurd rfl huv
    | cons h _ => exact ⟨_, h⟩
  obtain ⟨p⟩ := hconn.preconnected (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
  obtain ⟨w, hw⟩ := key p (by intro h; simpa using congrArg Fin.val h)
  obtain ⟨e, he, -⟩ := exists_gEdge_of_adj hw
  exact Finset.card_pos.2 ⟨e, he⟩

/-- `reW G` is a probability vector once `G` has an edge. -/
theorem sum_reW (hE : 0 < reE G) : ∑ e, reW G e = 1 := by
  have h := sum_reW_mul G (fun _ => (1 : ℝ)) (fun _ => rfl)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  rw [← reE_eq] at h
  have hE' : (reE G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hE.ne'
  exact (mul_right_inj' hE').1 (h.trans (mul_one _).symm)

/-- **Lemma B(2).** Under `EdgeExpansionGe G h`, every non-absorbed `A` has
`h / (n E) · |A| (n − |A|) ≤ cutW (reW G) A`. -/
theorem reChat_cut_le {h : ℝ} (hexp : EdgeExpansionGe G h) (A : Finset (Fin n)) (hA : ¬ Absorbed A) :
    reChat n (reE G) h * (A.card * (n - A.card : ℝ)) ≤ cutW (reW G) A := by
  have hA' : A ≠ ∅ ∧ A ≠ Finset.univ := by
    unfold Absorbed at hA
    exact ⟨fun h => hA (Or.inl h), fun h => hA (Or.inr h)⟩
  have ha0 : 0 < A.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA'.1)
  have han : A.card < n := by simpa using (Finset.card_lt_iff_ne_univ A).2 hA'.2
  have hcc : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hb : h * (A.card : ℝ) * ((n : ℝ) - A.card) ≤
      (n : ℝ) * (((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card : ℝ) := by
    refine cut_arith (Nat.cast_nonneg _) (by exact_mod_cast han.le) (Nat.cast_nonneg _) ?_
    rcases le_or_gt (2 * A.card) n with h2 | h2
    · exact Or.inl (hexp A ha0 h2)
    · right
      have h1 := hexp Aᶜ (by rw [hcc]; omega) (by rw [hcc]; omega)
      rwa [card_boundary_compl, hcc, Nat.cast_sub han.le] at h1
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [cutW_reW, reChat]
  calc h / ((n : ℝ) * (reE G : ℝ)) * ((A.card : ℝ) * ((n : ℝ) - A.card))
      = h * (A.card : ℝ) * ((n : ℝ) - A.card) / n / (reE G : ℝ) := by ring
    _ ≤ (((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card : ℝ) / (reE G : ℝ) :=
      div_le_div_of_nonneg_right ((div_le_iff₀ hn).2 (by linarith [hb])) (Nat.cast_nonneg _)

end

/-- `reW G` samples the edges of a connected `G`. -/
theorem reW_isSampling (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) :
    IsSampling G (reW G) := by
  refine ⟨reW_nonneg G, sum_reW (reE_pos hn hconn), fun e he => ?_⟩
  by_contra h
  exact he (by simp [reW, h])

/-- Both orientations of an edge of `G` together carry weight `1/E` under `reW G`. -/
theorem reW_add_swap {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {e : Edge n} (he : G.Adj e.1.1 e.1.2) :
    1 / (reE G : ℝ) ≤ reW G e + reW G (edgeSwap e) := by
  have he' : G.Adj (edgeSwap e).1.1 (edgeSwap e).1.2 := by simpa [edgeSwap] using he.symm
  simp only [reW, he, he', ↓reduceIte]
  apply le_of_eq
  ring

/-! ## Sums over the edges that cross the boundary of a set -/

section CrossingSums

/-- Ordered edges `e` with `e.1.1 ∈ A`, `e.1.2 ∉ A`, adjacent in `G`, are the crossing pairs `bd G A`. -/
theorem sum_edge_cross (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))
    (F : Fin n × Fin n → ℝ) :
    ∑ e : Edge n, (if e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2 then F e.1 else 0) =
      ∑ p ∈ SetChain.bd G A, F p := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact SetChain.mem_bd.2 he
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro p hp
    have hp' := SetChain.mem_bd.1 hp
    have hne : p.1 ≠ p.2 := fun h => hp'.2.1 (h ▸ hp'.1)
    refine ⟨⟨p, hne⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp'
  · intro e _
    rfl

/-- The other orientation: ordered edges with `e.1.2 ∈ A`, `e.1.1 ∉ A` are the reversed crossing pairs. -/
theorem sum_edge_cross' (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))
    (F : Fin n × Fin n → ℝ) :
    ∑ e : Edge n, (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.1 e.1.2 then F (e.1.2, e.1.1) else 0) =
      ∑ p ∈ SetChain.bd G A, F p := by
  rw [← sum_edge_cross G A F]
  refine Fintype.sum_equiv edgeSwapEquiv _ _ fun e => ?_
  show _ = (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.2 e.1.1 then F (e.1.2, e.1.1) else 0)
  simp only [G.adj_comm e.1.2 e.1.1]

theorem sum_adj_const (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : ℝ) :
    ∑ e : Edge n, (if G.Adj e.1.1 e.1.2 then X else 0) = 2 * (reE G : ℝ) * X := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, reCard_filter_adj]
  push_cast
  ring

/-- The sum over ordered edges of the per-edge bounds. -/
theorem sum_edge_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) (X : ℝ)
    (F : Fin n × Fin n → ℝ) :
    ∑ e : Edge n, 1 / (2 * (reE G : ℝ)) * ((if G.Adj e.1.1 e.1.2 then X else 0) +
      (if e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2 then F e.1 - X else 0) +
      (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.1 e.1.2 then F (e.1.2, e.1.1) - X else 0)) =
    1 / (2 * (reE G : ℝ)) * (2 * (reE G : ℝ) * X + 2 * ∑ p ∈ SetChain.bd G A, (F p - X)) := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_adj_const,
    sum_edge_cross G A (fun p => F p - X), sum_edge_cross' G A (fun p => F p - X)]
  ring

/-- `E = reE G` is the number of edges of `G`. -/
theorem reE_eq_card_edgeFinset (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    reE G = G.edgeFinset.card := by
  rw [reE_eq]
  refine Finset.card_bij (fun e _ => s(e.1.1, e.1.2)) ?_ ?_ ?_
  · intro e he
    rw [mem_gEdges] at he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact he.2
  · intro e₁ h₁ e₂ h₂ h
    rw [mem_gEdges] at h₁ h₂
    rcases Sym2.eq_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Subtype.ext (Prod.ext ha hb)
    · exfalso
      have h3 : e₂.1.2 < e₂.1.1 := by rw [← ha, ← hb]; exact h₁.1
      exact lt_asymm h₂.1 h3
  · intro z hz
    induction z using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hz
      rcases lt_or_gt_of_ne (G.ne_of_adj hz) with h | h
      · exact ⟨⟨(u, v), G.ne_of_adj hz⟩, mem_gEdges.2 ⟨h, hz⟩, rfl⟩
      · exact ⟨⟨(v, u), (G.ne_of_adj hz).symm⟩, mem_gEdges.2 ⟨h, hz.symm⟩, Sym2.eq_swap⟩

/-- The uniform weight on the ordered edges of the complete graph is `unifW`. -/
theorem me_reW_top (hn : 2 ≤ n) : reW (⊤ : SimpleGraph (Fin n)) = unifW n := by
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact SimpleGraph.connected_top
  have h1 := sum_reW (reE_pos hn hconn)
  have h2 := sum_unifW hn
  have e1 : ∀ e : Edge n, reW (⊤ : SimpleGraph (Fin n)) e = 1 / (2 * (reE (⊤ : SimpleGraph (Fin n)) : ℝ)) := fun e => by
    unfold reW
    exact ite_eq_left e.2
  simp only [e1, unifW, Finset.sum_const, nsmul_eq_mul] at h1 h2
  funext e
  rw [e1 e]
  unfold unifW
  have h3 : ((Finset.univ : Finset (Edge n)).card : ℝ) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ h3 (h1.trans h2.symm)

end CrossingSums

end StrongKDesign

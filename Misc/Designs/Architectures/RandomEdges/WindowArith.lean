import Misc.Designs.Architectures.RandomEdges.WindowStatement
import Misc.Designs.StrongKDesign.RandomEdge.Window.TwoPart
import Misc.Designs.StrongKDesign.RandomEdge.Window.Defs
import Misc.Designs.Architectures.RandomEdges.Depth
import Misc.Designs.StrongKDesign.RandomEdge.Matched.Convert
import Misc.Designs.StrongKDesign.Recursion
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.ConstStatement
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.Counts
import Misc.Designs.Architectures.RandomEdges.MatchedExpander
import Misc.Designs.Architectures.RandomEdges.MatchedExpanderLower

/-!
# Two cliques joined by few edges: from the two-part theorem to the matched reduction

The two-part theorem (`WinTwoPart q k`, `Misc/Designs/StrongKDesign/RandomEdge/Window/TwoPart.lean`) is a
hypothesis in this file. It is applied to `w = reW G`, where `G` consists of two cliques of `m` sites and `β ≥ 1`
edges between them, `E = reE G`.

* **Graph facts** (`win_reE`, `win_reW_inner`, `win_cutW`): `E = m (m − 1) + β`; the crossing weight is
  `b = β/E ≤ 2/3`; inside the cliques `reW G` is `(1 − b)` times the average of the images of `reW ⊤` on `m` sites.
* **Large `m`** (`win_fwd_of_twoPart`): `exists_forward_quarter` on the complete graph gives `τ ≤ K m (log m + 1)`
  gates for one clique.
  With `M = 2τ`, `b M ≤ 6 K β log m / m` and `M + 1/b = (1 + b M) E/β`.
* **Small `m`** (`win_fwd_small`): `exists_forward_quarter` on `G` with edge expansion `1/m`.
* **Headline** (`windowMatchedEx_of_fwd`): the forward bound has no `k = 2` input. The cut bound
  `(E/β) log (1/θ) ≤ 24 T₂` pays for the count at every accuracy `θ ≤ 1/4`.

## Main results

* `windowMatchedEx_of_twoPart`: `WinTwoPart q k` for all `q ≥ 2`, `k ≥ 3` implies
  `WindowMatchedEx`.
* `windowMatchedSparseEx_of_matched`: `WindowMatchedEx` implies `WindowMatchedSparseEx`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

/-! ## Images of weights -/

theorem win_mapEdge_injective {a : ℕ} (s : Fin a ↪ Fin n) : Function.Injective (mapEdge s) := by
  intro e e' h
  have h1 := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext (s.injective (congrArg Prod.fst h1)) (s.injective (congrArg Prod.snd h1)))

theorem win_pushW_mapEdge {a : ℕ} (s : Fin a ↪ Fin n) (w' : Edge a → ℝ) (e' : Edge a) :
    pushW s w' (mapEdge s e') = w' e' := by
  unfold pushW
  rw [Finset.sum_eq_single e']
  · simp
  · intro e _ he
    exact ite_eq_right fun h => he (win_mapEdge_injective s h)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem win_pushW_of_not_range {a : ℕ} (s : Fin a ↪ Fin n) (w' : Edge a → ℝ) {e : Edge n}
    (h : ∀ j, s j ≠ e.1.1) : pushW s w' e = 0 := by
  refine Finset.sum_eq_zero fun e' _ => ite_eq_right ?_
  rintro rfl
  exact h _ rfl

theorem win_mem_orderEmb {m : ℕ} {B : Finset (Fin n)} (hB : B.card = m) (x : Fin n) :
    x ∈ B ↔ ∃ j, (B.orderEmbOfFin hB).toEmbedding j = x := by
  rw [← Finset.mem_coe, ← B.range_orderEmbOfFin hB]
  exact Iff.rfl

/-- The image of the uniform weight of the complete graph, on an edge inside the range. -/
theorem win_pushW_top {a : ℕ} (ha : 2 ≤ a) (s : Fin a ↪ Fin n) {e : Edge n} (h1 : ∃ j, s j = e.1.1)
    (h2 : ∃ j, s j = e.1.2) : pushW s (reW (⊤ : SimpleGraph (Fin a))) e = 1 / ((a : ℝ) * (a - 1)) := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hij : i ≠ j := fun h => e.2 (by rw [← hi, ← hj, h])
  have he : e = mapEdge s ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext hi.symm hj.symm)
  rw [he, win_pushW_mapEdge, me_reW_top ha, unifW]

/-! ## Two cliques -/

section Graph

/-- Sum of the degrees over a clique `B`. -/
theorem win_sum_degree {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : Finset (Fin n)}
    (h : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) :
    ∑ x ∈ B, G.degree x = B.card * (B.card - 1) + (SetChain.bd G B).card := by
  have h1 : ∀ x ∈ B, G.degree x = (B.card - 1) + (Bᶜ.filter fun y => G.Adj x y).card := by
    intro x hx
    have e1 : G.neighborFinset x = B.erase x ∪ Bᶜ.filter fun y => G.Adj x y := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_compl]
      constructor
      · intro hy
        by_cases hB : y ∈ B
        · exact Or.inl ⟨hy.ne', hB⟩
        · exact Or.inr ⟨hB, hy⟩
      · rintro (⟨h2, h3⟩ | ⟨-, h2⟩)
        · exact h x hx y h3 (Ne.symm h2)
        · exact h2
    have hd : Disjoint (B.erase x) (Bᶜ.filter fun y => G.Adj x y) := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      exact Finset.mem_compl.1 (Finset.mem_filter.1 hy').1 (Finset.mem_of_mem_erase hy)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, e1, Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hx]
  have h2 : (SetChain.bd G B).card = ∑ x ∈ B, (Bᶜ.filter fun y => G.Adj x y).card := by
    have : (SetChain.bd G B).card = ((B ×ˢ Bᶜ).filter fun p => G.Adj p.1 p.2).card := rfl
    rw [this, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, h2]

variable {m β : ℕ} {G : SimpleGraph (Fin (2 * m))} [DecidableRel G.Adj] {A : Finset (Fin (2 * m))}

theorem win_card_compl (hA : A.card = m) : Aᶜ.card = m := by
  rw [Finset.card_compl, Fintype.card_fin, hA]
  omega

/-- R1: number of edges -/
theorem win_reE (hA : A.card = m) (h1 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (h2 : ∀ x ∉ A, ∀ y ∉ A, x ≠ y → G.Adj x y) (hβ : ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = β) :
    reE G = m * (m - 1) + β := by
  have hβ' : (SetChain.bd G A).card = β := hβ
  have e1 := win_sum_degree h1
  have e2 := win_sum_degree (G := G) (B := Aᶜ) fun x hx y hy => h2 x (Finset.mem_compl.1 hx) y (Finset.mem_compl.1 hy)
  rw [hA, hβ'] at e1
  rw [win_card_compl hA, me_card_bd_compl, hβ'] at e2
  have e3 := G.sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_add_sum_compl A, e1, e2] at e3
  rw [reE_eq_card_edgeFinset]
  omega

theorem win_reE_real (hm : 1 ≤ m) (hA : A.card = m) (h1 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (h2 : ∀ x ∉ A, ∀ y ∉ A, x ≠ y → G.Adj x y) (hβ : ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = β) :
    (reE G : ℝ) = m * (m - 1) + β := by
  rw [win_reE hA h1 h2 hβ]
  push_cast [Nat.cast_sub hm]
  ring

/-- R1: the weight inside the cliques -/
theorem win_reW_inner (hm : 2 ≤ m) (hA : A.card = m) (h1 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (h2 : ∀ x ∉ A, ∀ y ∉ A, x ≠ y → G.Adj x y) (hβ : ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = β)
    (hA' : Aᶜ.card = m) (e : Edge (2 * m)) (he : ¬ IsConflict A e) :
    reW G e = (1 - (β : ℝ) / reE G) *
      (1 / 2 * pushW (A.orderEmbOfFin hA).toEmbedding (reW (⊤ : SimpleGraph (Fin m))) e +
        1 / 2 * pushW (Aᶜ.orderEmbOfFin hA').toEmbedding (reW (⊤ : SimpleGraph (Fin m))) e) := by
  have hE := win_reE_real (by omega) hA h1 h2 hβ
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hβ0 : (0 : ℝ) ≤ β := Nat.cast_nonneg _
  have hmm : (0 : ℝ) < m * (m - 1) := mul_pos (by linarith) (by linarith)
  have hE0 : (0 : ℝ) < reE G := by rw [hE]; linarith
  have r1 : ∀ x, (∃ j, (A.orderEmbOfFin hA).toEmbedding j = x) ↔ x ∈ A := fun x =>
    (win_mem_orderEmb hA x).symm
  have r2 : ∀ x, (∃ j, (Aᶜ.orderEmbOfFin hA').toEmbedding j = x) ↔ x ∉ A := fun x =>
    (win_mem_orderEmb hA' x).symm.trans Finset.mem_compl
  have hfin : 1 / (2 * (reE G : ℝ)) = (1 - (β : ℝ) / reE G) * (1 / 2 * (1 / ((m : ℝ) * (m - 1)))) := by
    have : 1 - (β : ℝ) / reE G = m * (m - 1) / reE G := by
      rw [eq_div_iff hE0.ne', sub_mul, div_mul_cancel₀ _ hE0.ne', hE]
      ring
    rw [this]
    have h3 : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  unfold IsConflict at he
  by_cases hx : e.1.1 ∈ A
  · have hy : e.1.2 ∈ A := by tauto
    rw [win_pushW_top hm _ ((r1 _).2 hx) ((r1 _).2 hy),
      win_pushW_of_not_range (Aᶜ.orderEmbOfFin hA').toEmbedding _ fun j hj => (r2 _).1 ⟨j, hj⟩ hx,
      reW, ite_eq_left (h1 _ hx _ hy e.2), hfin]
    ring
  · have hy : e.1.2 ∉ A := by tauto
    rw [win_pushW_top hm _ ((r2 _).2 hx) ((r2 _).2 hy),
      win_pushW_of_not_range (A.orderEmbOfFin hA).toEmbedding _ fun j hj => hx ((r1 _).1 ⟨j, hj⟩),
      reW, ite_eq_left (h2 _ hx _ hy e.2), hfin]
    ring

/-- At most `m²` edges join the cliques. -/
theorem win_beta_le (hA : A.card = m) (hβ : ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = β) :
    (β : ℝ) ≤ m * m := by
  have h := Finset.card_filter_le (A ×ˢ Aᶜ) fun p => G.Adj p.1 p.2
  rw [hβ, Finset.card_product, win_card_compl hA, hA] at h
  exact_mod_cast h

/-- R1: `cutW = β/E ≤ 2/3` -/
theorem win_cutW (hm : 2 ≤ m) (hA : A.card = m) (h1 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (h2 : ∀ x ∉ A, ∀ y ∉ A, x ≠ y → G.Adj x y) (hβ : ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = β) :
    cutW (reW G) A = (β : ℝ) / reE G ∧ (β : ℝ) / reE G ≤ 2 / 3 := by
  have hβ' : (SetChain.bd G A).card = β := hβ
  refine ⟨by rw [cutW_reW_eq_bd, hβ'], ?_⟩
  have hE := win_reE_real (by omega) hA h1 h2 hβ
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hb := win_beta_le hA hβ
  have hmm : (0 : ℝ) < m * (m - 1) := mul_pos (by linarith) (by linarith)
  have hβ0 : (0 : ℝ) ≤ β := Nat.cast_nonneg _
  rw [div_le_iff₀ (by rw [hE]; linarith), hE]
  nlinarith

/-- Two cliques with an edge between them form a connected graph. -/
theorem win_connected (h1 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) (h2 : ∀ x ∉ A, ∀ y ∉ A, x ≠ y → G.Adj x y)
    (hβ : ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = β) (hβ1 : 1 ≤ β) : G.Connected := by
  obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.1 (by omega : 0 < ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card)
  obtain ⟨huv1, huv⟩ := Finset.mem_filter.1 huv
  obtain ⟨hu, hv⟩ := Finset.mem_product.1 huv1
  have hv := Finset.mem_compl.1 hv
  simp only at hu hv huv
  have hreach : ∀ z, G.Reachable u z := by
    intro z
    by_cases hz : z ∈ A
    · by_cases e : u = z
      · rw [e]
      · exact (h1 u hu z hz e).reachable
    · by_cases e : v = z
      · rw [← e]; exact huv.reachable
      · exact huv.reachable.trans (h2 v hv z hz e).reachable
  have : Nonempty (Fin (2 * m)) := ⟨u⟩
  exact ⟨fun y z => (hreach y).symm.trans (hreach z)⟩

/-- A connected graph on `2m` sites has edge expansion at least `1/m`. -/
theorem win_expansion (hm : 1 ≤ m) (hconn : G.Connected) : EdgeExpansionGe G (1 / (m : ℝ)) := by
  intro S hS hS'
  have hne : S ≠ Finset.univ := by
    rintro rfl
    rw [Finset.card_univ, Fintype.card_fin] at hS'
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hS
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra h
    push Not at h
    exact hne (Finset.eq_univ_iff_forall.2 h)
  obtain ⟨p⟩ := hconn.preconnected u v
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (S : Set (Fin (2 * m))) hu hv
  have h3 : 1 ≤ ((S ×ˢ Sᶜ).filter fun x => G.Adj x.1 x.2).card :=
    Finset.card_pos.2 ⟨(d.fst, d.snd), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hd1, Finset.mem_compl.2 hd2⟩, d.adj⟩⟩
  have h4 : (1 : ℝ) ≤ ((S ×ˢ Sᶜ).filter fun x => G.Adj x.1 x.2).card := by
    exact_mod_cast h3
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h5 : (S.card : ℝ) ≤ m := by exact_mod_cast (by omega : S.card ≤ m)
  refine le_trans ?_ h4
  rw [one_div, inv_mul_eq_div, div_le_one hm0]
  exact h5

end Graph

/-! ## The forward bound -/

/-- Forward bound for two cliques, `m ≥ 2`; no `k = 2` input. -/
def WinFwd (q k : ℕ) : Prop := ∃ C : ℝ, 1 ≤ C ∧
  ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj] (A : Finset (Fin (2 * m))) (β : ℕ),
    2 ≤ m → A.card = m → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) → (∀ x ∉ A, ∀ y ∉ A, x ≠ y → G.Adj x y) →
    ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = β → 1 ≤ β →
    ∃ T₁ : ℕ, (T₁ : ℝ) ≤ C * Real.exp (C * (β * Real.log m / m)) * ((reE G : ℝ) / β) ∧
      AFwdLe (iidLawW (2 * m) q (reW G) T₁) k (1 / 4)

/-- R2, small sizes -/
theorem win_fwd_small (hq : 2 ≤ q) (hk : 2 ≤ k) (m₀ : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
  ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj] (A : Finset (Fin (2 * m))) (β : ℕ),
    2 ≤ m → m ≤ m₀ → A.card = m → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) →
    (∀ x ∉ A, ∀ y ∉ A, x ≠ y → G.Adj x y) → ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = β → 1 ≤ β →
    ∃ T₁ : ℕ, (T₁ : ℝ) ≤ C * ((reE G : ℝ) / β) ∧ AFwdLe (iidLawW (2 * m) q (reW G) T₁) k (1 / 4) := by
  obtain ⟨K, hK, hmid⟩ := exists_forward_quarter (q := q) (k := k) hq hk
  have hz : (1 : ℝ) ≤ 2 * ((m₀ : ℝ) + 1) ^ 4 := by
    have : (1 : ℝ) ≤ ((m₀ : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith [(Nat.cast_nonneg m₀ : (0 : ℝ) ≤ m₀)])
    linarith
  refine ⟨K * (2 * ((m₀ : ℝ) + 1) ^ 4), one_le_mul_of_one_le_of_one_le hK hz, ?_⟩
  intro m G _ A β hm hm₀ hA h1 h2 hβ hβ1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hconn := win_connected h1 h2 hβ hβ1
  obtain ⟨T₁, hT, hF⟩ := hmid (2 * m) (1 / (m : ℝ)) G (by omega) (by positivity)
    (win_expansion (by omega) hconn)
  refine ⟨T₁, hT.trans ?_, hF⟩
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast hβ1
  have hb := win_beta_le hA hβ
  have hmm : (m : ℝ) ≤ m₀ + 1 := by
    have : (m : ℝ) ≤ m₀ := by exact_mod_cast hm₀
    linarith
  have hl : Real.log ((2 * m : ℕ) : ℝ) + 1 ≤ 2 * m := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((2 * m : ℕ) : ℝ) by positivity)
    push_cast at this ⊢
    linarith
  have hE : (0 : ℝ) ≤ reE G := Nat.cast_nonneg _
  have e1 : (reE G : ℝ) / (1 / (m : ℝ)) = reE G * m := by rw [div_div_eq_mul_div, div_one]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [e1, ← mul_div_assoc, le_div_iff₀ hβ0]
  calc (reE G : ℝ) * m * (Real.log ((2 * m : ℕ) : ℝ) + 1) * β ≤ (reE G : ℝ) * m * (2 * m) * (m * m) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) hb hβ0.le (by positivity)
    _ = 2 * (m : ℝ) ^ 4 * reE G := by ring
    _ ≤ 2 * ((m₀ : ℝ) + 1) ^ 4 * reE G := by gcongr

/-- The gate count in terms of `x = β log m / m`. -/
theorem win_fwd_arith {C₀ K M b x R : ℝ} (hC₀ : 1 ≤ C₀) (hR : 0 < R) (hbR : b * R = 1) (hx : b * M ≤ 6 * K * x) :
    C₀ * Real.exp (C₀ * (b * M)) * (M + 1 / b) ≤
      C₀ * Real.exp ((C₀ + 1) * (6 * K) * x) * R := by
  have hb : 1 / b = R := by
    have hb0 : b ≠ 0 := by rintro rfl; simp at hbR
    rw [div_eq_iff hb0, mul_comm]
    exact hbR.symm
  have e1 : M + 1 / b = (b * M + 1) * R := by
    rw [hb, add_mul, one_mul, mul_right_comm, hbR, one_mul]
  have e2 : b * M + 1 ≤ Real.exp (b * M) := Real.add_one_le_exp _
  rw [e1, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hR.le
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  calc Real.exp (C₀ * (b * M)) * (b * M + 1) ≤ Real.exp (C₀ * (b * M)) * Real.exp (b * M) :=
        mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le
    _ = Real.exp ((C₀ + 1) * (b * M)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hx (by linarith)

/-- R2, from the two-part theorem -/
theorem win_fwd_of_twoPart (hq : 2 ≤ q) (hk : 2 ≤ k) (H : WinTwoPart q k) : WinFwd q k := by
  obtain ⟨C₀, hC₀, m₀, H⟩ := H
  obtain ⟨C₁, hC₁, hsmall⟩ := win_fwd_small hq hk m₀
  obtain ⟨K, hK, hmid⟩ := exists_forward_quarter (q := q) (k := k) hq hk
  have hC₂ : C₀ ≤ (C₀ + 1) * (6 * K) := by nlinarith
  refine ⟨max C₁ ((C₀ + 1) * (6 * K)), le_max_of_le_left hC₁, ?_⟩
  intro m G _ A β hm hA h1 h2 hβ hβ1
  set C := max C₁ ((C₀ + 1) * (6 * K)) with hC
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast hβ1
  have hE := win_reE_real (by omega) hA h1 h2 hβ
  have hmm : (0 : ℝ) < m * (m - 1) := mul_pos hm0 (by linarith)
  have hE0 : (0 : ℝ) < reE G := by rw [hE]; linarith
  have hlog : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hx : 0 ≤ (β : ℝ) * Real.log m / m := by positivity
  have hC0 : 0 ≤ C := le_trans (by linarith) (le_max_left _ _)
  rcases Nat.lt_or_ge m m₀ with hlt | hge
  · obtain ⟨T₁, hT, hF⟩ := hsmall m G A β hm hlt.le hA h1 h2 hβ hβ1
    refine ⟨T₁, hT.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)), hF⟩
    exact (le_max_left _ _).trans (le_mul_of_one_le_right hC0 (Real.one_le_exp (mul_nonneg hC0 hx)))
  -- one clique
  have htop : (⊤ : SimpleGraph (Fin m)).Connected := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    exact SimpleGraph.connected_top
  have hEt := reE_pos hm htop
  have hEt2 : (reE (⊤ : SimpleGraph (Fin m)) : ℝ) = m * (m - 1) / 2 := by
    have h3 := congrFun (me_reW_top hm) ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    have hEt' : (0 : ℝ) < reE (⊤ : SimpleGraph (Fin m)) := by exact_mod_cast hEt
    rw [reW, ite_eq_left (by simp), unifW, div_eq_div_iff (by positivity) hmm.ne'] at h3
    linarith
  obtain ⟨t, ht, hFt⟩ := hmid m ((m : ℝ) / 2) ⊤ hm (by positivity) (me_expansion_top m)
  have hw0 := reW_nonneg (⊤ : SimpleGraph (Fin m))
  have hw1 := sum_reW hEt
  set τ := max 1 t with hτ
  have hFτ : AFwdLe (iidLawW m q (reW (⊤ : SimpleGraph (Fin m))) τ) k (1 / 4) :=
    aFwdLe_iidLawW_of_le hw0 hw1 hFt (le_max_right _ _)
  have hτb : (τ : ℝ) ≤ K * ((m - 1) * (Real.log m + 1)) := by
    have e1 : (reE (⊤ : SimpleGraph (Fin m)) : ℝ) / ((m : ℝ) / 2) = m - 1 := by
      rw [hEt2]; field_simp
    rw [e1] at ht
    rw [hτ, Nat.cast_max, Nat.cast_one]
    refine max_le ?_ ht
    refine one_le_mul_of_one_le_of_one_le hK (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  obtain ⟨hcut, hb23⟩ := win_cutW hm hA h1 h2 hβ
  have hA' := win_card_compl hA
  have hconn := win_connected h1 h2 hβ hβ1
  have r1 : ∀ x, x ∈ A ↔ ∃ j, (A.orderEmbOfFin hA).toEmbedding j = x := win_mem_orderEmb hA
  have r2 : ∀ x, x ∈ Aᶜ ↔ ∃ j, (Aᶜ.orderEmbOfFin hA').toEmbedding j = x := win_mem_orderEmb hA'
  have hb0 : 0 < (β : ℝ) / reE G := by positivity
  obtain ⟨T₁, hT, hF⟩ := H (2 * m) (reW G) A m m (A.orderEmbOfFin hA).toEmbedding (Aᶜ.orderEmbOfFin hA').toEmbedding
    (reW ⊤) (reW ⊤) ((β : ℝ) / reE G) (1 / 2) (1 / 2) (2 * τ) τ τ hge hge r1 r2
    ⟨reW_nonneg G, sum_reW (reE_pos (by omega) hconn)⟩ ⟨hw0, hw1⟩ ⟨hw0, hw1⟩ (by norm_num) (by norm_num) (by norm_num)
    hcut hb0 hb23 (win_reW_inner hm hA h1 h2 hβ hA') (le_max_left _ _) (le_max_left _ _) (le_of_eq (by ring))
    (le_of_eq (by ring)) hFτ hFτ
  refine ⟨T₁, hT.trans ?_, hF⟩
  have hbM : (β : ℝ) / reE G * (2 * τ) ≤ 6 * K * ((β : ℝ) * Real.log m / m) := by
    have hl2 : 1 ≤ 2 * Real.log m := by
      have h3 := Real.log_two_gt_d9
      have h4 : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) hm'
      linarith
    have s1 : (β : ℝ) / reE G ≤ β / (m * (m - 1)) :=
      div_le_div_of_nonneg_left hβ0.le hmm (by rw [hE]; linarith)
    have s2 : 2 * (τ : ℝ) ≤ 2 * (K * ((m - 1) * (3 * Real.log m))) := by
      refine mul_le_mul_of_nonneg_left (hτb.trans ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)
    refine (mul_le_mul s1 s2 (by positivity) (by positivity)).trans (le_of_eq ?_)
    have h3 : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hR : 0 < (reE G : ℝ) / β := by positivity
  have hfin := win_fwd_arith (K := K) hC₀ hR (by field_simp) hbM
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ hR.le)
  exact mul_le_mul (hC₂.trans (le_max_right _ _))
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)) (Real.exp_pos _).le hC0

/-! ## The headline -/

/-- Cut bound: `(E/β) log (1/θ) ≤ 24 T₂`, `m ≥ 2`. -/
theorem win_cut_lower (hq : 2 ≤ q) {m β T₂ : ℕ} (hm : 2 ≤ m) {G : SimpleGraph (Fin (2 * m))} [DecidableRel G.Adj]
    {A : Finset (Fin (2 * m))} (hA : A.card = m) (hβ : ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = β) {θ : ℝ}
    (hθ : θ ≤ 1 / 4) (h : AFwdLe (iidLawW (2 * m) q (reW G) T₂) 2 θ) :
    (reE G : ℝ) / β * Real.log (1 / θ) ≤ 24 * T₂ := by
  have h1 : 1 / 24 * ((reE G : ℝ) / β) * Real.log (1 / θ) ≤ T₂ := by
    refine graph_log_lower_of_parErrLe hq (by omega) (S := A) (Finset.card_pos.1 (by omega)) ?_ hβ hθ (h 2 0 le_rfl)
    intro hu
    rw [hu, Finset.card_univ, Fintype.card_fin] at hA
    omega
  linarith

/-- R2, headline -/
theorem windowMatchedEx_of_fwd (H : ∀ q k : ℕ, 2 ≤ q → 3 ≤ k → WinFwd q k) :
    WindowMatchedEx := by
  intro q k hq hk
  obtain ⟨C, hC, H⟩ := H q k hq hk
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hK := maK_ge_one k
  set c : ℝ := ((k : ℝ) - 1) * (15 * 2 ^ k) + ((k : ℝ) - 2) * (3 * maK k * 1) with hc
  have hc1 : 1 ≤ c := by
    have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h3 : 1 ≤ ((k : ℝ) - 1) * (15 * 2 ^ k) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have h4 : 0 ≤ ((k : ℝ) - 2) * (3 * maK k * 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hCC : C ≤ 24 * c * C := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨24 * c * C, hC.trans hCC, ?_⟩
  intro m G _ A β θ T₂ T hm hA h1 h2 hβ hβ1 hθ hθ4 hS hT
  have hx : 0 ≤ (β : ℝ) * Real.log m / m := by
    have : 0 ≤ Real.log m := Real.log_natCast_nonneg m
    positivity
  set x := (β : ℝ) * Real.log m / m
  have hconn := win_connected h1 h2 hβ hβ1
  have hE := reE_pos (by omega) hconn
  have hw0 := reW_nonneg G
  have hw1 := sum_reW hE
  have hA2 := aFwdLe_iidLawW_of_sErrLe (by omega : 1 ≤ q) hS
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · obtain rfl : m = 1 := by omega
    have hT1 := mc_one_le_T₂ hq (by omega) hconn (fun w => by
      have := G.degree_lt_card_verts w
      rw [Fintype.card_fin] at this
      nlinarith) hθ4 hA2
    refine ApproxDesign.sErrLe_iidLawW_of_isStrongDesign hw0 (mc_two_sites hw0 hw1 hθ.le ?_).isStrongDesign
    have he : 1 ≤ Real.exp (24 * c * C * x) := Real.one_le_exp (mul_nonneg (by linarith) hx)
    have h3 : (1 : ℝ) ≤ T₂ := by exact_mod_cast hT1
    have : (1 : ℝ) ≤ T := (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hC.trans hCC) he) h3).trans
      hT
    exact_mod_cast this
  · obtain ⟨T₁, hT₁, hF⟩ := H m G A β hm2 hA h1 h2 hβ hβ1
    have hcut := win_cut_lower hq hm2 hA hβ hθ4 hA2
    refine me_assemble hw0 hw1 hk hθ hθ4 hF (aFwdLe_mono_k hF (by omega)) (M := 1) (by rw [one_mul]) (le_trans ?_ hT)
    rw [← hc]
    have hL : 0 ≤ Real.log (1 / θ) := by
      have := ma_log_four_le hθ hθ4
      linarith [ma_log_four.1]
    have hT0 : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
    have hc0 : 0 ≤ c := by linarith
    have hC0 : 0 ≤ C := by linarith
    calc c * Real.log (1 / θ) * T₁
        ≤ c * Real.log (1 / θ) * (C * Real.exp (C * x) * ((reE G : ℝ) / β)) :=
          mul_le_mul_of_nonneg_left hT₁ (mul_nonneg hc0 hL)
      _ = c * C * Real.exp (C * x) * ((reE G : ℝ) / β * Real.log (1 / θ)) := by ring
      _ ≤ c * C * Real.exp (C * x) * (24 * T₂) := mul_le_mul_of_nonneg_left hcut (by positivity)
      _ = 24 * c * C * Real.exp (C * x) * T₂ := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hT0
          exact mul_le_mul_of_nonneg_right hCC hx

/-- **The two-part theorem implies the matched reduction for two cliques.** -/
theorem windowMatchedEx_of_twoPart (H : ∀ q k : ℕ, 2 ≤ q → 3 ≤ k → WinTwoPart q k) :
    WindowMatchedEx :=
  windowMatchedEx_of_fwd fun q k hq hk => win_fwd_of_twoPart hq (by omega) (H q k hq hk)

/-- **The sparse case follows from the general one, with the same constant.** -/
theorem windowMatchedSparseEx_of_matched (H : WindowMatchedEx) : WindowMatchedSparseEx := by
  intro q k hq hk
  obtain ⟨C, hC, H⟩ := H q k hq hk
  refine ⟨C, hC, ?_⟩
  intro a m G _ A β θ T₂ T hm hA h1 h2 hβ hβ1 ha hθ hθ4 hS hT
  refine H m G A β θ T₂ T hm hA h1 h2 hβ hβ1 hθ hθ4 hS (le_trans ?_ hT)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : (β : ℝ) * Real.log m / m ≤ a := by rwa [div_le_iff₀ hm0]
  have hC0 : 0 ≤ C := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hC0))
    hC0) (Nat.cast_nonneg _)

end StrongKDesign

end

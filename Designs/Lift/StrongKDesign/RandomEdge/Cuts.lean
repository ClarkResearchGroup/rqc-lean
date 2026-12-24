import StrongKDesign.RandomEdge.Annealed.Chan
import StrongKDesign.RandomEdge.Exp.IidK2W
import StrongKDesign.RandomEdge.MatchedLog.Counts

/-!
# Cuts, edge expansion and the 2-design count of a graph

`G` is a graph on `n` sites with `E` edges.

## Main results

* `me_exists_minCut`: every graph on at least two sites has a smallest cut `c` (`IsMinCut`).
* `me_le_cut`, `me_connected`: with edge expansion at least `h > 0`, every cut has at least `h` edges and `G` is connected.
* `me_cutW_min`: with edge expansion at least `h`, `(h/E) min(|A|, n − |A|) ≤ cutW (reW G) A`.
* `k2_iidLawW_reW`, `me_reT2_le`: random edges of a graph with edge expansion at least `h` are a strong 2-design at
  accuracy `η` after `reT2 n q E h η` gates, which is `O((E/h) (log n + 1))` for `log (1/η) = O(log n + 1)`.
* `me_maxDeg_top`, `me_expansion_top`: degree and edge expansion of the complete graph.
* `iidLawW_reW_top`: random edges of the complete graph are the all-to-all model `iidLaw`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k d : ℕ} {Δ θ h A : ℝ}

/-! ## Cuts and edge connectivity -/

section Cuts

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- If every cut has at least `c` edges, then `G` is `c`-edge-connected. -/
theorem me_isEdgeConnected {c : ℕ}
    (hc : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → c ≤ (SetChain.bd G S).card) :
    G.IsEdgeConnected c := by
  classical
  intro u v s hs
  by_contra hr
  set S : Finset (Fin n) := Finset.univ.filter fun x => (G.deleteEdges s).Reachable u x with hS
  have hu : u ∈ S := by simp [hS]
  have hv : v ∉ S := by simpa [hS] using hr
  have h1 := hc S ⟨u, hu⟩ fun h => hv (h ▸ Finset.mem_univ v)
  have hinj : Set.InjOn (fun p : Fin n × Fin n => s(p.1, p.2)) (SetChain.bd G S) := by
    intro p hp p' hp' hpp
    obtain ⟨a1, -, -⟩ := SetChain.mem_bd.1 (Finset.mem_coe.1 hp)
    obtain ⟨-, b2, -⟩ := SetChain.mem_bd.1 (Finset.mem_coe.1 hp')
    rcases Sym2.eq_iff.1 hpp with ⟨e1, e2⟩ | ⟨e1, -⟩
    · exact Prod.ext e1 e2
    · exact absurd (e1 ▸ a1) b2
  have hsub : (((SetChain.bd G S).image fun p => s(p.1, p.2) : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆ s := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    obtain ⟨a1, a2, a3⟩ := SetChain.mem_bd.1 hp
    by_contra hne
    have hadj : (G.deleteEdges s).Adj p.1 p.2 := SimpleGraph.deleteEdges_adj.2 ⟨a3, hne⟩
    have a1' : (G.deleteEdges s).Reachable u p.1 := (Finset.mem_filter.1 a1).2
    exact a2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, a1'.trans hadj.reachable⟩)
  have h2 := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at h2
  have h3 : ((SetChain.bd G S).card : ℕ∞) < c := h2.trans_lt hs
  exact absurd (by exact_mod_cast h3 : (SetChain.bd G S).card < c) (by omega)

/-- Every graph on at least two sites has a smallest cut. -/
theorem me_exists_minCut (hn : 2 ≤ n) : ∃ c, IsMinCut G c := by
  classical
  let F : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S.Nonempty ∧ S ≠ Finset.univ
  have hF : F.Nonempty := by
    refine ⟨{⟨0, by omega⟩}, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.singleton_nonempty _, fun h => ?_⟩⟩
    have := congrArg Finset.card h
    simp at this
    omega
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image F (fun S => (SetChain.bd G S).card) hF
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hS
  exact ⟨(SetChain.bd G S).card, me_isEdgeConnected fun S' h1' h2' =>
    hmin S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1', h2'⟩), S, h1, h2, rfl⟩

/-- A cut and its complement have the same number of edges. -/
theorem me_card_bd_compl (S : Finset (Fin n)) : (SetChain.bd G Sᶜ).card = (SetChain.bd G S).card := by
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨a1, a2, a3⟩ := SetChain.mem_bd.1 hp
    exact SetChain.mem_bd.2 ⟨by simpa using a2, by simpa using a1, a3.symm⟩
  · intro p _ p' _ hpp
    simp only [Prod.mk.injEq] at hpp
    exact Prod.ext hpp.2 hpp.1
  · intro p hp
    obtain ⟨a1, a2, a3⟩ := SetChain.mem_bd.1 hp
    exact ⟨(p.2, p.1), SetChain.mem_bd.2 ⟨by simpa using a2, by simpa using a1, a3.symm⟩, rfl⟩

/-- With edge expansion at least `h ≥ 0`, every cut has at least `h` edges. -/
theorem me_le_cut (hh : 0 ≤ h) (hexp : EdgeExpansionGe G h) {S : Finset (Fin n)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) : h ≤ (SetChain.bd G S).card := by
  have key : ∀ B : Finset (Fin n), B.Nonempty → 2 * B.card ≤ n → h ≤ (SetChain.bd G B).card := by
    intro B hB hBn
    have h1 : (1 : ℝ) ≤ B.card := by exact_mod_cast hB.card_pos
    exact (le_mul_of_one_le_right hh h1).trans (hexp B hB.card_pos hBn)
  by_cases h2 : 2 * S.card ≤ n
  · exact key S hS h2
  · rw [← me_card_bd_compl]
    refine key Sᶜ ?_ ?_
    · rwa [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    · rw [Finset.card_compl, Fintype.card_fin]
      omega

/-- Positive edge expansion implies connectedness. -/
theorem me_connected (hn : 2 ≤ n) (hh : 0 < h) (hexp : EdgeExpansionGe G h) : G.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.IsEdgeConnected.connected one_ne_zero (me_isEdgeConnected fun S hS hS' => ?_)
  exact_mod_cast hh.trans_le (me_le_cut hh.le hexp hS hS')

end Cuts

/-! ## The seed -/

theorem me_log_35 : Real.log 35 ≤ 5 := by
  have h1 : Real.log 35 ≤ Real.log (2 ^ 6) := Real.log_le_log (by norm_num) (by norm_num)
  have h2 := Real.log_two_lt_d9
  rw [Real.log_pow] at h1
  norm_num at h1 h2
  linarith

/-- With edge expansion at least `h`, every non-absorbed `A` has `(h/E) min(|A|, n − |A|) ≤ cutW (reW G) A`. -/
theorem me_cutW_min {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hexp : EdgeExpansionGe G h)
    (A : Finset (Fin n)) (hA : ¬ Absorbed A) :
    h / reE G * (min A.card (n - A.card) : ℕ) ≤ cutW (reW G) A := by
  obtain ⟨a1, a2⟩ := not_absorbed_card hA
  rw [cutW_reW, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  by_cases h2 : 2 * A.card ≤ n
  · rw [min_eq_left (by omega)]
    exact hexp A (by omega) h2
  · have hc : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
    have := hexp Aᶜ (by omega) (by omega)
    rw [card_boundary_compl, hc] at this
    rw [min_eq_right (by omega)]
    exact this

/-- The seed at an accuracy `η` with `log (1/η) ≤ 2 C (log n + 1)`, in units of `(E/h) (log n + 1)`. -/
theorem me_reT2_le (hn : 2 ≤ n) {E : ℕ} (_hE : 0 < E) (hh : 0 < h) (hhE : h ≤ E) {η C : ℝ} (hη : 0 < η)
    (hC : 0 ≤ C) (hl : Real.log (1 / η) ≤ 2 * C * (Real.log n + 1)) :
    (reT2 n q E h η : ℝ) ≤ 34 * (1 + 2 * C) * ((E : ℝ) / h * (Real.log n + 1)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hΛ := ma_log_n_nonneg n
  have hW : 1 ≤ (E : ℝ) / h := by rwa [one_le_div hh]
  set W : ℝ := (E : ℝ) / h with hWd
  have hW0 : 0 ≤ W := by linarith
  have hCS : 0 ≤ C * (Real.log n + 1) := mul_nonneg hC (by linarith)
  have l2 := Real.log_two_lt_d9
  have l2' := Real.log_two_gt_d9
  norm_num at l2 l2'
  have e : Real.log (2 * n / η) = Real.log 2 + Real.log n + Real.log (1 / η) := by
    rw [show 2 * (n : ℝ) / η = 2 * n * (1 / η) by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hn0.ne']
  set y : ℝ := 34 * W * (Real.log 2 + Real.log n + 2 * C * (Real.log n + 1)) with hy
  have hy0 : 0 ≤ y := mul_nonneg (by linarith) (by linarith)
  have hxy : 34 * W * Real.log (2 * n / η) ≤ y :=
    mul_le_mul_of_nonneg_left (by rw [e]; linarith) (by linarith)
  unfold reT2
  rw [← hWd]
  refine (ma_ceil_le hxy hy0).trans ?_
  have hslack : 1 ≤ 34 * W * (1 - Real.log 2) := by
    have := mul_le_mul (by linarith : (34 : ℝ) ≤ 34 * W) (by linarith : (3 : ℝ) / 10 ≤ 1 - Real.log 2)
      (by norm_num) (by linarith)
    linarith
  rw [hy]
  linarith

theorem me_log_quarter : Real.log (1 / (1 / 4 : ℝ)) = Real.log 4 := by norm_num

/-! ## The complete graph -/

theorem me_maxDeg_top (n : ℕ) : MaxDegLe (⊤ : SimpleGraph (Fin n)) (n - 1) := by
  intro v
  have h : (Finset.univ.filter fun w => (⊤ : SimpleGraph (Fin n)).Adj v w) = Finset.univ.erase v := by
    ext w
    simp [eq_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- The complete graph has edge expansion at least `n/2`. -/
theorem me_expansion_top (n : ℕ) : EdgeExpansionGe (⊤ : SimpleGraph (Fin n)) ((n : ℝ) / 2) := by
  intro S _ hS
  have h : ((S ×ˢ Sᶜ).filter fun x => (⊤ : SimpleGraph (Fin n)).Adj x.1 x.2) = S ×ˢ Sᶜ := by
    refine Finset.filter_true_of_mem fun x hx => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    exact fun e => Finset.mem_compl.1 h2 (e ▸ h1)
  rw [h, Finset.card_product, Finset.card_compl, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub (by omega), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have : (2 : ℝ) * S.card ≤ n := by exact_mod_cast hS
  linarith

theorem me_top_ratio (hn : 2 ≤ n) : ((n - 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / 2) := by
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith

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

/-- **Random edges of the complete graph are the all-to-all model** `iidLaw`. -/
theorem iidLawW_reW_top (hn : 2 ≤ n) (T : ℕ) : iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T = iidLaw n q T := by
  rw [me_reW_top hn]
  rfl

/-- **Strong 2-designs from random edges of an expander.** After `T ≥ reT2 n q (reE G) h η` gates on uniformly
random edges of a connected graph with edge expansion `≥ h`, the strong 2-error and the `(1,1)` parallel error
are at most `η`. -/
theorem k2_iidLawW_reW (hq : 2 ≤ q) (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected) (hexp : EdgeExpansionGe G h) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1)
    {T : ℕ} (hT : reT2 n q (reE G) h η ≤ T) :
    SErrLe (iidLawW n q (reW G) T) 2 η ∧ ParErrLe (iidLawW n q (reW G) T) 1 1 η :=
  have hE := reE_pos hn hconn
  k2_iidLawW_min hq hn (reW_nonneg G) (sum_reW hE) (div_pos hh (by exact_mod_cast hE))
    (me_cutW_min hexp) h0 h1 (le_of_reT2_le hT)

end StrongKDesign

end

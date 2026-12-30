import Designs.Graphs.GraphPacking
import Designs.Graphs.GridDBrick
import Designs.Operational.Graph
import Designs.Strong.Additive.SecondMoments.Architectures
import Designs.Strong.Additive.SecondMoments.Sweeps.Grid.Isoperimetry
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.Weak.Relative.HigherMoments.Criteria.Boundary
import Designs.Weak.Relative.HigherMoments.RandomEdges.Boundary

/-!
# Random pairs and grids: the boundaries of small sets

The proofs of `RelRandomPairsLinear`, `RelGridRandomEdge` and `RelGridBrickwork`
(`Results/Weak/Relative/HigherMomentsBoundary.lean`) from the general theorems `relRandomEdgeBoundary` and
`relWindowsBoundary`.

## Main results

* `min_card_le_unifW`: a uniformly random pair crosses `A` with probability at least `min(|A|, |Aᶜ|) / n`.
* `cutCap_le_grid`: on the grid in `D` dimensions at least `(1 - 2^(-1/D)) (log 2k)^(-1/D) · cutCap k A` edges lead out
  of `A`.
* `gridD_degree_le`, `gridD_reE_le`, `gridD_connected`: the grid has degrees at most `2 D`, at most `D L^D` edges, and
  is connected.
* **`relRandomPairsLinear`**, **`relGridRandomEdge`**, **`relGridBrickwork`**.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign Finset

variable {n k : ℕ}

/-! ## Uniformly random pairs -/

/-- `IsCutBoundE` from a lower bound on `cutW`. -/
theorem isCutBoundE_of_cutW {w : Edge n → ℝ} {c : ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hc : 0 ≤ c)
    (h : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ cutW w A) : IsCutBoundE w c := by
  classical
  refine ⟨h0, h1, hc, fun A hA hA' => (h A hA hA').trans (le_of_eq ?_)⟩
  unfold cutW
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases a : e.1.1 ∈ A <;> by_cases b : e.1.2 ∈ A <;> simp [IsConflict, a, b]

/-- A uniformly random pair crosses `A` with probability at least `min(|A|, |Aᶜ|) / n`. -/
theorem min_card_le_unifW (hn : 2 ≤ n) (A : Finset (Fin n)) :
    1 / (n : ℝ) * min (A.card : ℝ) (Aᶜ.card : ℝ) ≤ cutW (unifW n) A := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : A.card ≤ n := by simpa using card_le_univ A
  have hc : (Aᶜ.card : ℝ) = (n : ℝ) - A.card := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub hle]
  have h0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ (n : ℝ) - A.card := by rw [← hc]; exact Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn']
  rw [TwoDesign.cutW_unifW hn, hc, one_div, inv_mul_eq_div, div_le_div_iff₀ hn0 (mul_pos hn0 hn1)]
  set a : ℝ := (A.card : ℝ)
  suffices h : min a (n - a) * ((n : ℝ) - 1) ≤ 2 * a * (n - a) by
    have := mul_le_mul_of_nonneg_right h hn0.le
    linarith only [this]
  rcases le_total a (n - a) with h | h
  · rw [min_eq_left h]
    have := mul_le_mul_of_nonneg_left (show (n : ℝ) - 1 ≤ 2 * (n - a) by linarith only [h]) h0
    linarith only [this]
  · rw [min_eq_right h]
    have := mul_le_mul_of_nonneg_left (show (n : ℝ) - 1 ≤ 2 * a by linarith only [h]) h0'
    linarith only [this]

/-- The smaller side of a cut has at least one site. -/
theorem one_le_min_card {A : Finset (Fin n)} (hA : A.Nonempty) (hA' : A ≠ univ) :
    1 ≤ min A.card Aᶜ.card :=
  le_min (card_pos.2 hA) (card_pos.2 (nonempty_iff_ne_empty.2 fun h => hA' (compl_eq_empty_iff A |>.1 h)))

/-- **Uniformly random pairs of sites**: the proof of `RelRandomPairsLinear`. -/
theorem relRandomPairsLinear : RelRandomPairsLinear := by
  intro q hq
  obtain ⟨C, hC, H⟩ := relRandomEdgeBoundary q hq
  refine ⟨C, hC, fun n k T ε hn hk hkn hε hε1 hT => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (0 : ℝ) < 1 / n := one_div_pos.2 hn0
  refine H n k T (unifW n) (1 / n) (1 / n) ε hn hk hkn hε hε1 hc ?_ hc (fun A _ _ => ?_) (le_trans (le_of_eq ?_) hT)
  · refine isCutBoundE_of_cutW (ApproxDesign.unifW_nonneg hn) (sum_unifW hn) hc.le fun A hA hA' => ?_
    refine le_trans ?_ (min_card_le_unifW hn A)
    refine le_mul_of_one_le_right hc.le ?_
    exact_mod_cast one_le_min_card hA hA'
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le).trans (min_card_le_unifW hn A)
  · rw [div_div_eq_mul_div, div_div_eq_mul_div]
    ring

/-! ## The grid: degrees, edges, connectedness -/

section Grid

variable {L D : ℕ} {G : SimpleGraph (Fin (L ^ D))} [DecidableRel G.Adj]

/-- The degrees of the `D`-dimensional grid are at most `2 D`. -/
theorem gridD_degree_le (hG : ∀ x y, G.Adj x y ↔ gridDAdj L D x y) (x : Fin (L ^ D)) : G.degree x ≤ 2 * D := by
  classical
  set f := finFunctionFinEquiv.symm x with hf
  let φ : Fin D × Bool → Fin (L ^ D) := fun p => finFunctionFinEquiv (Function.update f p.1
    (if p.2 then ⟨((f p.1).1 + 1) % L, Nat.mod_lt _ (f p.1).pos⟩
      else ⟨(f p.1).1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) (f p.1).2⟩))
  have hsub : G.neighborFinset x ⊆ (univ : Finset (Fin D × Bool)).image φ := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset, hG, GridD.gridDAdj_iff] at hy
    obtain ⟨i, hi, h⟩ := hy
    have key : ∀ v : Fin L, v = finFunctionFinEquiv.symm y i →
        finFunctionFinEquiv (Function.update f i v) = y := by
      intro v hv
      rw [← Equiv.eq_symm_apply]
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, hv]
      · rw [Function.update_of_ne hj, hf, hi j hj]
    have hlt := (finFunctionFinEquiv.symm y i).2
    rcases h with h | h
    · refine mem_image.2 ⟨(i, true), mem_univ _, key _ (Fin.ext ?_)⟩
      simp only [ite_true]
      rw [hf, h, Nat.mod_eq_of_lt hlt]
    · refine mem_image.2 ⟨(i, false), mem_univ _, key _ (Fin.ext ?_)⟩
      simp only [Bool.false_eq_true, ite_false]
      rw [hf]
      omega
  calc G.degree x = (G.neighborFinset x).card := (SimpleGraph.card_neighborFinset_eq_degree G x).symm
    _ ≤ (univ : Finset (Fin D × Bool)).card := (card_le_card hsub).trans card_image_le
    _ = 2 * D := by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- The `D`-dimensional grid on `L^D` sites has at most `D L^D` edges. -/
theorem gridD_reE_le (hG : ∀ x y, G.Adj x y ↔ gridDAdj L D x y) : reE G ≤ D * L ^ D := by
  have h := G.sum_degrees_eq_twice_card_edges
  have h' : ∑ v, G.degree v ≤ ∑ _v : Fin (L ^ D), 2 * D := sum_le_sum fun v _ => gridD_degree_le hG v
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h'
  rw [reE_eq_card_edgeFinset]
  have e : L ^ D * (2 * D) = 2 * (D * L ^ D) := by ring
  omega

omit [DecidableRel G.Adj] in
/-- The `D`-dimensional grid is connected. -/
theorem gridD_connected (hL : 0 < L) (hG : ∀ x y, G.Adj x y ↔ gridDAdj L D x y) : G.Connected := by
  classical
  set B : List (Edge (L ^ D)) := (univ.filter fun e : Edge (L ^ D) => gridDAdj L D e.1.1 e.1.2).toList with hB
  have hmem : ∀ e, e ∈ B ↔ gridDAdj L D e.1.1 e.1.2 := fun e => by simp [hB]
  have hW : IsGridDWindow L D B :=
    ⟨fun e he => (hmem e).1 he, fun x y hxy => ⟨⟨(x, y), GridD.gridDAdj_ne hxy⟩, (hmem _).2 hxy, rfl⟩⟩
  refine SimpleGraph.Connected.mono ?_ (GridD.isWindow_of_gridD hL hW)
  intro x y hxy
  unfold gateGraph at hxy
  rw [SimpleGraph.fromEdgeSet_adj] at hxy
  obtain ⟨⟨e, he, hs⟩, -⟩ := hxy
  have hadj := (hG _ _).2 ((hmem e).1 he)
  rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact hadj
  · rw [h1, h2]
    exact hadj.symm

/-! ## The grid: the boundaries of small sets -/

/-- If `s ≤ m` and `s ≤ l`, then `s ≤ l^(1/D) m^((D-1)/D)`. -/
theorem le_rpow_mul_pow (hD : 1 ≤ D) {s m l : ℝ} (hs : 0 ≤ s) (hm : s ≤ m) (hl : s ≤ l) :
    s ≤ l ^ ((D : ℝ)⁻¹) * (m ^ ((D : ℝ)⁻¹)) ^ (D - 1) := by
  have hD' : (0 : ℝ) ≤ (D : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg D)
  have h0 := Real.rpow_nonneg hs ((D : ℝ)⁻¹)
  calc s = (s ^ ((D : ℝ)⁻¹)) ^ D := (Real.rpow_inv_natCast_pow hs (by omega)).symm
    _ = s ^ ((D : ℝ)⁻¹) * (s ^ ((D : ℝ)⁻¹)) ^ (D - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hs hl hD') (pow_le_pow_left₀ h0 (Real.rpow_le_rpow hs hm hD') _)
      (pow_nonneg h0 _) (Real.rpow_nonneg (hs.trans hl) _)

/-- **The boundaries of small sets of the grid**: at least `(1 - 2^(-1/D)) (log 2k)^(-1/D) · cutCap k A` edges lead out
of a nonempty proper set `A`. -/
theorem cutCap_le_grid (hD : 1 ≤ D) (hL : 1 ≤ L) (hk : 1 ≤ k) (hG : ∀ x y, G.Adj x y ↔ gridDAdj L D x y)
    {A : Finset (Fin (L ^ D))} (hA : A.Nonempty) (hA' : A ≠ univ) :
    (1 - (GridD.rD D)⁻¹) / Real.log (2 * k) ^ ((D : ℝ)⁻¹) * cutCap k A ≤ cutEdges G A := by
  have hm := one_le_min_card hA hA'
  have hcc : Aᶜ.card = L ^ D - A.card := by rw [card_compl, Fintype.card_fin]
  rw [hcc] at hm
  obtain ⟨M, hM, -, hMc⟩ := GridD.iso_match_gridD hD hL A hm
  have hsub : M ⊆ (A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2 := by
    intro p hp
    have h := hM hp
    simp only [GridD.bdGD, mem_filter, mem_univ, true_and] at h
    exact mem_filter.2 ⟨mem_product.2 ⟨h.1, mem_compl.2 h.2.1⟩, (hG _ _).2 h.2.2⟩
  have hc : (M.card : ℝ) ≤ cutEdges G A := by
    unfold cutEdges
    exact_mod_cast card_le_card hsub
  have hr := GridD.one_sub_rD_inv_pos hD
  have hl := log_two_mul_pos hk
  have hl' := Real.rpow_pos_of_pos hl ((D : ℝ)⁻¹)
  have hs : 0 ≤ cutCap k A := le_min (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hl.le
  have h1 : cutCap k A ≤ ((min A.card (L ^ D - A.card) : ℕ) : ℝ) := by
    rw [← hcc, Nat.cast_min]
    exact min_le_left _ _
  have h2 := le_rpow_mul_pow hD hs h1 (min_le_right _ _ : cutCap k A ≤ Real.log (2 * k))
  refine le_trans ?_ (hMc.trans hc)
  rw [div_mul_eq_mul_div, div_le_iff₀ hl']
  calc (1 - (GridD.rD D)⁻¹) * cutCap k A ≤ (1 - (GridD.rD D)⁻¹) * _ := mul_le_mul_of_nonneg_left h2 hr.le
    _ = _ := by ring

end Grid

theorem rD_inv_nonneg (D : ℕ) : 0 ≤ (GridD.rD D)⁻¹ := by
  unfold GridD.rD
  positivity

/-- The counts of the grid theorems: `C (N X l / c + Y N) ≤ C N / c · (X l + Y)` for `c ≤ 1`. -/
theorem grid_count_le {C N c X l Y : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1) (hY : 0 ≤ Y) (hN : 0 ≤ N) :
    C * (N * X / (c / l) + Y * N) ≤ C * N / c * (X * l + Y) := by
  have h : Y * N ≤ Y * N / c := le_div_self (mul_nonneg hY hN) hc hc1
  calc C * (N * X / (c / l) + Y * N) ≤ C * (N * X / (c / l) + Y * N / c) :=
        mul_le_mul_of_nonneg_left (by linarith only [h]) hC
    _ = _ := by rw [div_div_eq_mul_div]; ring

/-- **Random edges of a grid**: the proof of `RelGridRandomEdge`. -/
theorem relGridRandomEdge : RelGridRandomEdge := by
  intro q D hq hD
  obtain ⟨C, hC, H⟩ := relRandomEdgeBoundary q hq
  have hr := GridD.one_sub_rD_inv_pos hD
  have hr1 : 1 - (GridD.rD D)⁻¹ ≤ 1 := by linarith only [rD_inv_nonneg D]
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨C * D / (1 - (GridD.rD D)⁻¹), div_pos (mul_pos hC hD0) hr, ?_⟩
  intro L k T G _ ε hL hk hkn hG hε hε1 hT
  have hn := GridD.two_le_pow hD hL
  have hconn := gridD_connected (by omega) hG
  have hE := reE_pos hn hconn
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hEn : (reE G : ℝ) ≤ D * ((L ^ D : ℕ) : ℝ) := by exact_mod_cast gridD_reE_le hG
  have hl := Real.rpow_pos_of_pos (log_two_mul_pos hk) ((D : ℝ)⁻¹)
  have hcut := isCutBoundE_reW hn hconn (SimpleGraph.isEdgeConnected_one.2 hconn.preconnected)
  rw [Nat.cast_one] at hcut
  have hX : 0 ≤ (k : ℝ) + Real.log ((L ^ D : ℕ) : ℝ) := add_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg _)
  have hY : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [le_div_iff₀ hε, one_mul])
  refine H (L ^ D) k T (reW G) (1 / reE G) ((1 - (GridD.rD D)⁻¹) / Real.log (2 * k) ^ ((D : ℝ)⁻¹) / reE G) ε hn hk hkn
    hε hε1 (one_div_pos.2 hEr) hcut (div_pos (div_pos hr hl) hEr) (fun A hA hA' => ?_) (le_trans ?_ hT)
  · have h := div_le_div_of_nonneg_right (cutCap_le_grid hD (by omega) hk hG hA hA') hEr.le
    rw [cutW_reW]
    rw [mul_div_right_comm] at h
    exact h
  · have h1 := grid_count_le (l := Real.log (2 * k) ^ ((D : ℝ)⁻¹)) (X := (k : ℝ) + Real.log ((L ^ D : ℕ) : ℝ))
      hC.le hr hr1 hY hEr.le
    have e : ((k : ℝ) + Real.log ((L ^ D : ℕ) : ℝ)) /
        ((1 - (GridD.rD D)⁻¹) / Real.log (2 * k) ^ ((D : ℝ)⁻¹) / reE G) + Real.log (1 / ε) / (1 / (reE G : ℝ)) =
        reE G * ((k : ℝ) + Real.log ((L ^ D : ℕ) : ℝ)) / ((1 - (GridD.rD D)⁻¹) / Real.log (2 * k) ^ ((D : ℝ)⁻¹)) +
          Real.log (1 / ε) * reE G := by
      rw [div_div_eq_mul_div _ _ (reE G : ℝ), div_div_eq_mul_div _ _ (reE G : ℝ), div_one,
        mul_comm ((k : ℝ) + _) (reE G : ℝ)]
    rw [e]
    refine h1.trans ?_
    have h2 : 0 ≤ C / (1 - (GridD.rD D)⁻¹) * (((k : ℝ) + Real.log ((L ^ D : ℕ) : ℝ)) *
        Real.log (2 * k) ^ ((D : ℝ)⁻¹) + Real.log (1 / ε)) :=
      mul_nonneg (div_nonneg hC.le hr.le) (add_nonneg (mul_nonneg hX hl.le) hY)
    have h3 := mul_le_mul_of_nonneg_left hEn h2
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_)) <;> ring

/-- The graph of the `D`-dimensional grid. -/
def gridDGraph (L D : ℕ) : SimpleGraph (Fin (L ^ D)) where
  Adj := gridDAdj L D
  symm := ⟨fun _ _ h => GridD.gridDAdj_symm h⟩
  loopless := ⟨fun _ h => GridD.gridDAdj_ne h rfl⟩

/-- **Brickwork on a grid**: the proof of `RelGridBrickwork`. -/
theorem relGridBrickwork : RelGridBrickwork := by
  classical
  intro q D hq hD
  obtain ⟨C, hC, H⟩ := relWindowsBoundary q hq
  have hr := GridD.one_sub_rD_inv_pos hD
  have hr1 : 1 - (GridD.rD D)⁻¹ ≤ 1 := by linarith only [rD_inv_nonneg D]
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD2 : (1 : ℝ) ≤ ((2 * D : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * D by omega)
  refine ⟨C * ((2 * D : ℕ) : ℝ) / (1 - (GridD.rD D)⁻¹), div_pos (mul_pos hC (by linarith only [hD2])) hr, ?_⟩
  intro L k s ε σ hL hk hkn hε hε1 hσ hs
  have hG : ∀ x y, (gridDGraph L D).Adj x y ↔ gridDAdj L D x y := fun _ _ => Iff.rfl
  have hl := Real.rpow_pos_of_pos (log_two_mul_pos hk) ((D : ℝ)⁻¹)
  have hY : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [le_div_iff₀ hε, one_mul])
  have hwin := GridDBrick.hasWindows_brickwork (T := 2 * D * s) hσ (List.ofFn_get (brickwork L D (2 * D * s) σ))
  rw [Nat.mul_div_cancel_left s (by omega)] at hwin
  refine H (L ^ D) k (2 * D) _ s (gridDGraph L D) _
    ((1 - (GridD.rD D)⁻¹) / Real.log (2 * k) ^ ((D : ℝ)⁻¹)) ε (GridD.two_le_pow hD hL) hk hkn hε hε1
    (gridD_connected (by omega) hG) (gridD_degree_le hG) (div_pos hr hl)
    (fun A hA hA' => cutCap_le_grid hD (by omega) hk hG hA hA')
    (StrongDesign.hasWindows_mono (fun B hB x y hxy => hB.2 x y hxy) hwin) (le_trans ?_ hs)
  have h1 := grid_count_le (l := Real.log (2 * k) ^ ((D : ℝ)⁻¹)) (X := (k : ℝ) + Real.log ((L ^ D : ℕ) : ℝ))
    hC.le hr hr1 hY (zero_le_one.trans hD2)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) h1
  have := le_mul_of_one_le_right hY hD2
  linarith only [this]

end StrongKDesign

end

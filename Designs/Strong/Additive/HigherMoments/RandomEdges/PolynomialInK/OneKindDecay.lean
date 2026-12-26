import Designs.Graphs.PackingFamily
import Designs.KCopies.Step3RegionsToAll.Chain
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step3RegionsToAll.OneState
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.Mixed
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.BlockCost
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.CountDefs
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.MixedChannel
import Designs.Strong.Additive.HigherMoments.Matchings.Constants

/-!
# Entropy decay in the sectors with one kind of copy

In the sectors `p = 0` or `p' = 0` no Bell weights occur. The Haar average on all sites is compared with interval blocks
along the virtual paths of a packing of spanning trees (`Drel_regionCE_univ_le_two_mul_blocks`), and the blocks with the
gates by `sum_regionCE_blocks_le`: `D(σ‖E σ) ≤ 2 a (E/rcSigma c) · gAvgW σ` with `a = pkA q k Δ`. One gate lowers the
relative entropy by at least `gAvgW`.

## Main results

* `Drel_haarCE_le_packing_blocks`: the Haar average on all sites against the blocks of a packing of trees;
* `Drel_haarCE_le_pkA_mul_gAvgW`: the static bound `D(σ‖E σ) ≤ 2 a (E/rcSigma c) · gAvgW σ`;
* `oneKind_count_le`: `pkDecay` gates are enough for the resulting recursion;
* **`Drel_oneKind_le`**: `pkDecay` random edges bring every state of such a sector within relative entropy `t` of Haar.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ : ℝ}

/-! ## The static bound -/

/-- A number `x` that is at most `2 ∑_s f i s` for every `i` is at most twice the average over `i`. -/
theorem oneKind_le_two_mul_avg {m N : ℕ} {π : Fin m → ℝ} (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∑ i, π i = 1) {x : ℝ}
    {f : Fin m → Fin N → ℝ} (h : ∀ i, x ≤ 2 * ∑ s, f i s) : x ≤ 2 * ∑ i, ∑ s, π i * f i s := by
  calc x = ∑ i, π i * x := by rw [← Finset.sum_mul, hπ1, one_mul]
    _ ≤ ∑ i, π i * (2 * ∑ s, f i s) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hπ0 i)
    _ = 2 * ∑ i, ∑ s, π i * f i s := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring

/-- **The Haar average on all sites against the blocks of a packing of trees**, sectors with one kind of copy: twice
the weighted sum of the relative entropies to the Haar averages on the blocks. The blocks of single edges only add
nonnegative terms. -/
theorem Drel_haarCE_le_packing_blocks (hq : 2 ≤ q) {p p' : ℕ} (h0 : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {m M : ℕ} {T : Fin m → List (Edge n)} (VP : ∀ i, VPath (T i))
    (VP0 : VPath (gEdges G).toList) {π : Fin m → ℝ} (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∑ i, π i = 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (hM1 : 1 ≤ M) (hM : pfW q k ≤ M) (hn : 2 * M ≤ n) {α : Type} [Fintype α] [DecidableEq α]
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE p p' α σ) ≤
      2 * ∑ i : PackIdx G m n M, pW π τ i * Rqc.Drel σ (regionCE p p' α (pA VP VP0 i) σ) := by
  have hq1 : 1 ≤ q := by omega
  have hnn : ∀ S : Finset (Fin n), 0 ≤ Rqc.Drel σ (regionCE p p' α S σ) := fun S => by
    have hE := isCondExp_regionCE (n := n) (q := q) p p' α S
    exact Rqc.Drel_nonneg hσ.posSemidef (hE.posDef hσ) htr (by rw [hE.trace]; exact htr)
  have htree : ∀ i : Fin m, Rqc.Drel σ (haarCE p p' α σ) ≤ 2 * ∑ s : Fin (ivN n M),
      Rqc.Drel σ (regionCE p p' α (pA (G := G) VP VP0 (M := M) (Sum.inl (i, s))) σ) := fun i => by
    have h := Drel_regionCE_univ_le_two_mul_blocks p p' α hq h0 hpk (VP i).v hM hn hσ htr
    have e : ∑ s ∈ Finset.range (ivN n M),
          Rqc.Drel σ (regionCE p p' α (pathSitesV (VP i).v (ivLo M s) (ivHi n M s)) σ) =
        ∑ s : Fin (ivN n M), Rqc.Drel σ (regionCE p p' α (pathSitesV (VP i).v (ivLo M s) (ivHi n M s)) σ) :=
      (Fin.sum_univ_eq_sum_range
        (fun s => Rqc.Drel σ (regionCE p p' α (pathSitesV (VP i).v (ivLo M s) (ivHi n M s)) σ)) (ivN n M)).symm
    rw [e] at h
    rw [haarCE_eq_regionCE_univ p p' α]
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) zero_le_two)
    exact Drel_regionCE_mono_sharp hq1 (pathSitesV_subset_pA hM1 hn i s) hσ htr
  have hsplit : ∑ i : PackIdx G m n M, pW π τ i * Rqc.Drel σ (regionCE p p' α (pA VP VP0 i) σ) =
      ∑ i : Fin m, ∑ s : Fin (ivN n M),
          π i * Rqc.Drel σ (regionCE p p' α (pA (G := G) VP VP0 (M := M) (Sum.inl (i, s))) σ) +
        ∑ z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset}, pW (G := G) (m := m) (M := M) π τ (Sum.inr z) *
          Rqc.Drel σ (regionCE p p' α (pA (G := G) VP VP0 (M := M) (Sum.inr z)) σ) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  refine (oneKind_le_two_mul_avg hπ0 hπ1 htree).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [hsplit]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun z _ => mul_nonneg (pW_nonneg hπ0 hτ (Sum.inr z)) (hnn _))

/-- **Static bound in the sectors with one kind of copy**: `D(σ‖E σ) ≤ 2 a (E/rcSigma c) · gAvgW σ`, `a = pkA q k Δ`,
for every positive definite state. -/
theorem Drel_haarCE_le_pkA_mul_gAvgW (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c) (hn : 2 * rsM q k Δ ≤ n)
    {p p' : ℕ} (h0 : p = 0 ∨ p' = 0) (hr : 1 ≤ p + p') (hpk : p + p' ≤ k) {α : Type} [Fintype α] [DecidableEq α]
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE p p' α σ) ≤
      2 * pkA q k Δ * ((reE G : ℝ) / rcSigma c) * gAvgW p p' α (reW G) σ := by
  have hM16 := sixteen_le_rsM q k Δ
  have hMw := rsM_ge q k Δ
  have hn2 : 2 ≤ n := by omega
  have hM1 : 1 ≤ rsM q k Δ := by omega
  have hMpf : pfW q k ≤ rsM q k Δ := by omega
  have hσ1 := one_le_rcSigma c
  have hσ0 := rcSigma_pos c
  obtain ⟨m, π, Tr, hπ0, hπ1, hTr, hTG, hcount⟩ := graphPacking_rcSigma hn2 hconn hc
  have VP : (i : Fin m) → VPath (Tr i) := fun i => Classical.choice (vPath_exists hn2 (hTr i).1)
  obtain ⟨VP0⟩ := vPath_exists hn2 (isWindow_gEdges hconn)
  have h1 := Drel_haarCE_le_packing_blocks (G := G) hq h0 hpk VP VP0 hπ0 hπ1 hσ0.le hM1 hMpf hn hσ htr
  have h2 := sum_regionCE_blocks_le
    (pW (G := G) (M := rsM q k Δ) π (rcSigma c)) (pA VP VP0 (M := rsM q k Δ)) (pE VP VP0 (M := rsM q k Δ)) G
    (by omega : 1 ≤ q) hΔ hgap hr hpk (pW_nonneg hπ0 hσ0.le) (connOn_pblk hM1 hn)
    (fun i => nonempty_of_connOn (connOn_pblk hM1 hn i)
      (Finset.card_pos.mp (by have := two_mul_le_card_pA (VP := VP) (VP0 := VP0) hM1 hn i; omega)))
    (pE_subset hTG) (amax := 9 * rsM q k Δ + 1) (card_pA_le hM1 hn) (ell0 := 6 / rcSigma c)
    (pblk_mult_le hM1 hn hπ0 (fun i => (hTr i).2) hσ1 hcount) hσ htr
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 zero_le_two).trans_eq ?_)
  unfold pkA
  ring

/-! ## The number of gates -/

/-- The coefficient `a = pkA q k Δ` is at least `5`. -/
theorem oneKind_five_le_pkA (hq : 1 ≤ q) (hk : 1 ≤ k) (Δ : ℝ) : 5 ≤ pkA q k Δ := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)
  have h8 : (8 : ℝ) ≤ locC q Δ := by
    have h : 0 ≤ 64 * (7 / 10 + 2 * Real.log q) / Δ ^ 2 := by positivity
    unfold locC
    linarith only [h]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : (1 : ℝ) ≤ ((9 * rsM q k Δ + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.le_add_left 1 _)
  have h1 : (24 : ℝ) ≤ 3 * locC q Δ := by linarith only [h8]
  have h2 : (24 : ℝ) ≤ 3 * locC q Δ * k := h1.trans (le_mul_of_one_le_right (by linarith only [h1]) hk1)
  have h3 : (24 : ℝ) ≤ 3 * locC q Δ * k * ((9 * rsM q k Δ + 1 : ℕ) : ℝ) :=
    h2.trans (le_mul_of_one_le_right (by linarith only [h2]) hb)
  unfold pkA
  linarith only [h3]

/-- The largest possible relative entropy `2 n k log q` at the start is at most `2 pkZ`. -/
theorem oneKind_start_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) (Δ : ℝ) :
    2 * (n : ℝ) * k * Real.log q ≤ 2 * pkZ n q k Δ := by
  have ha := oneKind_five_le_pkA (q := q) (k := k) (by omega) hk Δ
  have hlq := rs_log_q_nonneg hq
  have hC : 0 ≤ rsC7k q k (rsM q k Δ) := by unfold rsC7k; positivity
  have hB := (rsBk_pos hq k).le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ hn1 (by norm_num)
  have hkl : 0 ≤ (k : ℝ) * Real.log q := mul_nonneg (Nat.cast_nonneg k) hlq
  have h1 : (k : ℝ) * Real.log q ≤
      2 * pkA q k Δ * k * Real.log q + 14 * rsC7k q k (rsM q k Δ) * rsBk q k := by
    have h2 : 1 * ((k : ℝ) * Real.log q) ≤ 2 * pkA q k Δ * ((k : ℝ) * Real.log q) :=
      mul_le_mul_of_nonneg_right (by linarith only [ha]) hkl
    have h3 : 0 ≤ 14 * rsC7k q k (rsM q k Δ) * rsBk q k := mul_nonneg (mul_nonneg (by norm_num) hC) hB
    calc (k : ℝ) * Real.log q = 1 * ((k : ℝ) * Real.log q) := (one_mul _).symm
      _ ≤ 2 * pkA q k Δ * ((k : ℝ) * Real.log q) := h2
      _ = 2 * pkA q k Δ * k * Real.log q := by ring
      _ ≤ _ := le_add_of_nonneg_right h3
  have h4 := mul_le_mul hn4 h1 hkl (by positivity)
  have h5 := (mul_nonneg (zero_le_one.trans hn1) hkl).trans h4
  unfold pkZ
  calc 2 * (n : ℝ) * k * Real.log q = 2 * ((n : ℝ) * ((k : ℝ) * Real.log q)) := by ring
    _ ≤ 8 * ((n : ℝ) ^ 4 *
        (2 * pkA q k Δ * k * Real.log q + 14 * rsC7k q k (rsM q k Δ) * rsBk q k)) := by
        linarith only [h4, h5]
    _ = _ := by ring

/-- `pkDecay` gates are enough for the recursion `x_{s+1} ≤ 2 a Es (x_s − x_{s+1})` from `2 n k log q` down to `t`. -/
theorem oneKind_count_le {E c s : ℕ} {t : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) (ht : 0 < t)
    (hEs : 1 ≤ (E : ℝ) / rcSigma c) (hs : pkDecay n q k E c Δ t ≤ s) :
    (1 + 2 * pkA q k Δ * ((E : ℝ) / rcSigma c)) * Real.log (2 * n * k * Real.log q / t) ≤ s := by
  have ha := oneKind_five_le_pkA (q := q) (k := k) (by omega) hk Δ
  have hlq := rs_log_q_pos hq
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hX : 0 < 2 * (n : ℝ) * k * Real.log q := mul_pos (mul_pos (mul_pos two_pos hnR) hkR) hlq
  have hlog : Real.log (2 * n * k * Real.log q / t) ≤ Real.log (2 * pkZ n q k Δ / t) :=
    Real.log_le_log (div_pos hX ht) (div_le_div_of_nonneg_right (oneKind_start_le hq hk hn Δ) ht.le)
  have haE : 5 * 1 ≤ pkA q k Δ * ((E : ℝ) / rcSigma c) :=
    mul_le_mul ha hEs zero_le_one (by linarith only [ha])
  have h1 : 16 * pkA q k Δ * ((E : ℝ) / rcSigma c) * Real.log (2 * pkZ n q k Δ / t) ≤ s := by
    have hs' : ((pkDecay n q k E c Δ t : ℕ) : ℝ) ≤ s := by exact_mod_cast hs
    unfold pkDecay at hs'
    exact (Nat.le_ceil _).trans hs'
  rcases le_total (Real.log (2 * n * k * Real.log q / t)) 0 with h | h
  · have hc0 : 0 ≤ 1 + 2 * pkA q k Δ * ((E : ℝ) / rcSigma c) := by linarith only [haE]
    exact (mul_nonpos_of_nonneg_of_nonpos hc0 h).trans (Nat.cast_nonneg s)
  · have h2 : 1 + 2 * pkA q k Δ * ((E : ℝ) / rcSigma c) ≤ 16 * pkA q k Δ * ((E : ℝ) / rcSigma c) := by
      linarith only [haE]
    have h3 : 0 ≤ 16 * pkA q k Δ * ((E : ℝ) / rcSigma c) := by linarith only [haE]
    exact (mul_le_mul_of_nonneg_right h2 h).trans ((mul_le_mul_of_nonneg_left hlog h3).trans h1)

/-! ## The decay -/

/-- **Entropy decay for positive definite states** in the sectors `(p, 0)` and `(0, p')` with at least one copy. -/
theorem Drel_oneKind_le_of_posDef (hq : 2 ≤ q) (hk : 1 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c) {t : ℝ}
    (ht : 0 < t) (hn : 2 * rsM q k Δ ≤ n) {p p' : ℕ} (h0 : p = 0 ∨ p' = 0) (hr : 1 ≤ p + p') (hpk : p + p' ≤ k)
    {α : Type} [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hpd : ρ.PosDef)
    (htr : ρ.trace.re = 1) {s : ℕ} (hs : pkDecay n q k (reE G) c Δ t ≤ s) :
    Rqc.Drel (annChanW p p' α (reW G) s ρ) (haarCE p p' α (annChanW p p' α (reW G) s ρ)) ≤ t := by
  have hq1 : 1 ≤ q := by omega
  have hM16 := sixteen_le_rsM q k Δ
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hlq := rs_log_q_pos hq
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn2 hconn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hEs : 1 ≤ (reE G : ℝ) / rcSigma c := one_le_reE_div_rcSigma hn2 hconn hc
  have ha := oneKind_five_le_pkA (q := q) (k := k) hq1 hk Δ
  have hA : 0 ≤ 2 * pkA q k Δ * ((reE G : ℝ) / rcSigma c) :=
    mul_nonneg (by linarith only [ha]) (zero_le_one.trans hEs)
  have hX : 0 < 2 * (n : ℝ) * k * Real.log q := mul_pos (mul_pos (mul_pos two_pos hnR) hkR) hlq
  set σ : ℕ → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ := fun u => annChanW p p' α (reW G) u ρ with hσ
  have hpds : ∀ u, (σ u).PosDef := fun u => posDef_annChanW p p' α _ (reW_nonneg G) hw1 u hpd
  have htrs : ∀ u, (σ u).trace.re = 1 := fun u => by
    simp only [hσ]
    rw [trace_annChanW p p' α _ hw1]
    exact htr
  have hsucc : ∀ u, σ (u + 1) = avgGateCEw p p' α (reW G) (σ u) := fun u => annChanW_succ p p' α _ u ρ
  set x : ℕ → ℝ := fun u => Rqc.Drel (σ u) (haarCE p p' α (σ u)) with hxdef
  have hx0 : 0 ≤ x 0 := (isCondExp_haarCE (n := n) (q := q) p p' α).Drel_nonneg_of_posDef (hpds 0)
  have hxX : x 0 ≤ 2 * n * k * Real.log q := by
    refine (Drel_haarCE_le_index_n p p' α hq1 (hpds 0) (htrs 0)).trans ?_
    have hpk' : ((n * (p + p') : ℕ) : ℝ) ≤ (n : ℝ) * k := by exact_mod_cast Nat.mul_le_mul_left n hpk
    linarith only [mul_le_mul_of_nonneg_right hpk' hlq.le]
  have hstep : ∀ u < s, x (u + 1) ≤ 2 * pkA q k Δ * ((reE G : ℝ) / rcSigma c) * (x u - x (u + 1)) + 0 := by
    intro u _
    have h1 : x (u + 1) ≤ x u - gAvgW p p' α (reW G) (σ u) := by
      have h := Drel_haarCE_avgGateCEw_le p p' α (reW G) (reW_nonneg G) hw1 (hpds u) (htrs u)
      rw [← hsucc] at h
      exact h
    have h2 : 0 ≤ gAvgW p p' α (reW G) (σ u) := gAvgW_nonneg p p' α (reW G) (reW_nonneg G) (hpds u) (htrs u)
    have h3 : x u ≤ 2 * pkA q k Δ * ((reE G : ℝ) / rcSigma c) * gAvgW p p' α (reW G) (σ u) :=
      Drel_haarCE_le_pkA_mul_gAvgW hq hΔ hgap hconn hc hn h0 hr hpk (hpds u) (htrs u)
    have h4 : gAvgW p p' α (reW G) (σ u) ≤ x u - x (u + 1) := by linarith only [h1]
    have h5 : x (u + 1) ≤ x u := by linarith only [h1, h2]
    exact (h5.trans (h3.trans (mul_le_mul_of_nonneg_left h4 hA))).trans_eq (add_zero _).symm
  have h := Rqc.relax_rec_le_target hA le_rfl hX ht hx0 hxX (oneKind_count_le hq hk hn1 ht hEs hs) hstep
  rwa [add_zero] at h

/-- **Entropy decay in the sectors `(p, 0)` and `(0, p')`**, for every state; `p = p' = 0` is included. -/
theorem Drel_oneKind_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c) {t : ℝ}
    (ht : 0 < t) (hL : pkL n q k Δ t ≤ n) {p p' : ℕ} (h0 : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {α : Type}
    [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) {s : ℕ} (hs : pkDecay n q k (reE G) c Δ t ≤ s) :
    Rqc.Drel (annChanW p p' α (reW G) s ρ) (haarCE p p' α (annChanW p p' α (reW G) s ρ)) ≤ t := by
  have hM16 := sixteen_le_rsM q k Δ
  have hLM := ten_mul_rsM_le_pkL n q k Δ t
  have hnM : 2 * rsM q k Δ ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn2 hconn)
  refine Drel_annChanW_le_of_mixId (reW_nonneg G) hw1 s one_pos hρ fun δ hδ hδ1 _ => ?_
  have hpd := Rqc.posDef_mixId hρ.1 hρ.2 hδ hδ1
  have htr := Rqc.re_trace_mixId hρ.2 δ
  rcases Nat.eq_zero_or_pos (p + p') with h00 | hr
  · have h := Drel_haarCE_le_index_n p p' α (by omega : 1 ≤ q)
      (posDef_annChanW p p' α _ (reW_nonneg G) hw1 s hpd) (by rw [trace_annChanW p p' α _ hw1]; exact htr)
    have e : 2 * ((n * (p + p') : ℕ) : ℝ) * Real.log q = 0 := by
      rw [h00, Nat.mul_zero, Nat.cast_zero, mul_zero, zero_mul]
    exact (h.trans_eq e).trans ht.le
  · exact Drel_oneKind_le_of_posDef hq (by omega) hΔ hgap hconn hc ht hnM h0 hr hpk hpd htr hs

end StrongKDesign

end

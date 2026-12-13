import Architectures.Expander.RandomEdgeExp.Assembly
import Architectures.RandomEdges.RandomEdgeGraphStatement

/-!
# Strong `k`-designs from random edges of any connected graph: assembly

Gates are Haar on `U(q²)` on an ordered edge of a connected graph `G` drawn uniformly (`reW G`), all independent.
The middle theorem on every system size (`middleRE_arb`) needs only `G.Connected`, so the interval layout of
`sErrLe_iidLawW_of_blocks` turns any `k = 2` seed (strong 2-error and `(1,1)` parallel error at most `rgEta`) into
strong `k`-error `ε`. The seed is filled in from the sparsest cut (`k2_iidLawW`) or from a degree bound
(`k2_iidLawW_deg`).

## Main results

* `rgEta_mem`: the seed accuracy lies in `(0, 1]`.
* `reW_isSampling`, `reW_add_swap`: `reW G` samples the edges of `G`, with weight `1/E` on both orientations of an
  edge together.
* **`randomEdgeGraphK_lift`**: `T ≥ rgDepthLift … T₂ Δ ε` gates give strong `k`-error `≤ ε` from a seed of `T₂`.
* **`randomEdgeGraphK_cut`**: `T ≥ rgDepthCut` gates, given a cut constant `ĉ`.
* **`randomEdgeGraphK_deg`**: `T ≥ rgDepthDeg` gates, given maximum degree `d < q² + 1`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ ε : ℝ}

/-- The seed accuracy `rgEta` lies in `(0, 1]`. -/
theorem rgEta_mem (hq : 2 ≤ q) (hk : 3 ≤ k) (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < rgEta n q k ε ∧ rgEta n q k ε ≤ 1 := by
  have hK := kEpsTwo_mem (k := k) (κ := 136) le_rfl hε0 hε1
  have hθ := kTheta_pos (κ := 136) (by norm_num) hε0 k
  have hA := etaArbP_pos (n := n) hq (by omega : 2 ≤ k) hn hθ
  unfold rgEta
  exact ⟨lt_min hK.1 hA, (min_le_left _ _).trans hK.2⟩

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

/-- **Lifting a `k = 2` seed on any connected graph**, given a lower bound `Δ` on the path gap. -/
theorem randomEdgeGraphK_lift (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 3 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {T₂ T : ℕ}
    (hL : ∀ m, T₂ ≤ m → SErrLe (iidLawW n q (reW G) m) 2 (rgEta n q k ε))
    (hP : ParErrLe (iidLawW n q (reW G) T₂) 1 1 (rgEta n q k ε))
    (hT : rgDepthLift n q k (reE G) T₂ Δ ε ≤ T) : SErrLe (iidLawW n q (reW G) T) k ε := by
  have hθ0 : 0 < kTheta 136 ε k := kTheta_pos (by norm_num) hε0 k
  have hθ2 : kTheta 136 ε k ≤ 1 / 2 := kTheta_136_le_half hk hε0 hε1
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (reE_pos hn hconn)
  have hηL : rgEta n q k ε ≤ kEpsTwo 136 ε k := by unfold rgEta; exact min_le_left _ _
  have hηM : rgEta n q k ε ≤ etaArbP n q k (kTheta 136 ε k) := by unfold rgEta; exact min_le_right _ _
  refine sErrLe_iidLawW_of_blocks (iidLevelW hw0 hw1) hk (κ := 136) le_rfl hε0 hε1
    (TL := T₂) (TM := reNarb n q k (reE G) Δ (kTheta 136 ε k)) ?_ ?_ hT
  · intro m hm
    exact sErrLe_mono (hL m hm) hηL
  · intro m hm
    have hM := middleRE_arb hq (by omega) hn hΔ hgap hθ0 hθ2 hconn (parErrLe_mono hP hηM)
      (b := m - T₂) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at hM

/-- **Strong `k`-designs from random edges of any connected graph, sparsest-cut form**, given a lower bound `Δ`
on the path gap. -/
theorem randomEdgeGraphK_cut (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 3 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    {chat : ℝ} (hc : 0 < chat)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW (reW G) A) {T : ℕ}
    (hT : rgDepthCut n q k (reE G) chat Δ ε ≤ T) : SErrLe (iidLawW n q (reW G) T) k ε := by
  have hη := rgEta_mem (n := n) hq hk hn hε0 hε1
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (reE_pos hn hconn)
  have hs : ∀ m, rgT2Cut n q chat (rgEta n q k ε) ≤ m →
      SErrLe (iidLawW n q (reW G) m) 2 (rgEta n q k ε) ∧
        ParErrLe (iidLawW n q (reW G) m) 1 1 (rgEta n q k ε) :=
    fun m hm => k2_iidLawW hq hn hw0 hw1 hc hcut hη.1 hη.2 hm
  exact randomEdgeGraphK_lift hn hq hk hε0 hε1 hΔ hgap hconn (fun m hm => (hs m hm).1) (hs _ le_rfl).2 hT

/-- **Strong `k`-designs from random edges of any connected graph of bounded degree**, given a lower bound `Δ` on
the path gap. -/
theorem randomEdgeGraphK_deg (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 3 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) {lam : ℝ} (hl1 : 1 ≤ lam) (hl2 : (d : ℝ) - 1 < lam)
    (hl3 : lam < (q : ℝ) ^ 2) {T : ℕ} (hT : rgDepthDeg n q k d (reE G) G.diam lam Δ ε ≤ T) :
    SErrLe (iidLawW n q (reW G) T) k ε := by
  have hη := rgEta_mem (n := n) hq hk hn hε0 hε1
  have hE : (0 : ℝ) < 1 / (reE G : ℝ) := by
    have := reE_pos hn hconn
    positivity
  have hs : ∀ m, rgT2Deg n q d (reE G) G.diam lam (rgEta n q k ε) ≤ m →
      SErrLe (iidLawW n q (reW G) m) 2 (rgEta n q k ε) ∧
        ParErrLe (iidLawW n q (reW G) m) 1 1 (rgEta n q k ε) :=
    fun m hm => k2_iidLawW_deg hq hn hconn (reW_isSampling hn hconn) hdeg hl1 hl2 hl3 hE
      (fun _ he => reW_add_swap he) hη.1 hη.2 hm
  exact randomEdgeGraphK_lift hn hq hk hε0 hε1 hΔ hgap hconn (fun m hm => (hs m hm).1) (hs _ le_rfl).2 hT

end StrongKDesign

end

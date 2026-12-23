import Architectures.RandomEdges.RandomEdgeExp.SingleQSectorW
import StrongKDesign.Tools.BellDefect.PackFamily
import StrongKDesign.RandomEdge.GraphPacking
import StrongKDesign.RandomEdge.CutStatement

/-!
# The `Q` sectors on a `c`-edge-connected graph

Gates are Haar on `U(q²)` on an ordered edge of a connected graph `G`, drawn uniformly (`reW G`), and `G` is
`c`-edge-connected. With `σ = rcSigma c = max 1 (c/2)` and `E = reE G`, the abstract decay theorem
`qsec_decay_of_family_cap` (`Tools/BellDefect/SingleDecay.lean`) is applied on the time scale `Es = E/σ` to the
block family of a fractional packing of spanning trees (`Tools/BellDefect/PackFamily.lean`): the interval blocks of a
virtual path of each tree, with the tree's probability as weight, and one block per edge of `G` with weight
`1/(σ · 25 M²)`, `M = rsM q k Δ`. Every edge lies in blocks of total weight at most `6/σ`
(`graphPacking_rcSigma`, `pblk_mult_le`), and every set of sites with `1 ≤ |A| < n` has at least `σ` crossing edges
(`rcSigma_le_card_bd`). The constants are those of `qsecLeW_single` with `E` replaced by `Es`. Write-up:
`Notes/14_12_tree_packing_lift.tex`, Sections 2–4.

## Main results

* `one_le_reE_div_rcSigma`: `1 ≤ E/σ`.
* `term1_rc`: the first remainder term after `rcNQ` gates.
* **`qsec_cut_of_cap`**: if `rsL ≤ n` and a positive definite state `σ₀` of trace one satisfies
  `re tr(K_S Φ^t σ₀) ≤ 3 u_S` for all `t` and `1 ≤ |S| ≤ rsL`, then `D(Φ^s σ₀‖Eσ₀) ≤ midTmin k θ` for `s ≥ rcNQ`.
* **`qsecLeW_cut`**: if `rsL ≤ n` and the first `a` gates have `(1,1)` error at most `rsEta`, then every
  `Q`-supported state of the sector `(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) satisfies
  `D(Φ^{a+s}ρ‖EΦ^{a+s}ρ) ≤ midTmin k θ` for `s ≥ rcNQ`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-- `σ ≤ E` on a connected `c`-edge-connected graph: a single site has at least `σ` crossing edges. -/
theorem rcSigma_le_reE {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hn : 2 ≤ n) (hconn : G.Connected)
    {c : ℕ} (hc : G.IsEdgeConnected c) : rcSigma c ≤ (reE G : ℝ) := by
  obtain ⟨x0⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h1 := rcSigma_le_card_bd hconn hc ({x0} : Finset (Fin n)) (by simp) (by simp; omega)
  have h2 : ((SetChain.bd G {x0}).card : ℝ) ≤ (reE G : ℝ) := by
    rw [reE_eq_card_edgeFinset]
    exact_mod_cast SetChain.card_bd_le G {x0}
  linarith

/-- `1 ≤ E/σ`. -/
theorem one_le_reE_div_rcSigma {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hn : 2 ≤ n)
    (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c) : 1 ≤ (reE G : ℝ) / rcSigma c := by
  rw [le_div_iff₀ (rcSigma_pos c), one_mul]
  exact rcSigma_le_reE hn hconn hc

/-- The first remainder term after `rcNQ` gates, on the time scale `Es = E/σ`. -/
theorem term1_rc {E c T : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hθ : 0 < θ)
    (hEs : 1 ≤ (E : ℝ) / rcSigma c) (hT : rcNQ n q k E c Δ θ ≤ T) :
    rsZ0 n q k Δ / (1 + 1 / rsMuInv q k Δ / ((E : ℝ) / rcSigma c)) ^ T ≤ midTmin k θ / 2 := by
  have hmu := rsMuInv_pos hq k hΔ
  have h40 := forty_le_rsMuInv hq k hΔ
  have hZ := rsZ0_pos hn hq hk hΔ
  have hTm := midTmin_pos (k := k) hθ
  set Es : ℝ := (E : ℝ) / rcSigma c with hEsdef
  have hE0 : (0 : ℝ) < Es := by linarith
  set u : ℝ := 1 / rsMuInv q k Δ / Es with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one hE0]
    have : 1 / rsMuInv q k Δ ≤ 1 := by
      rw [div_le_one hmu]; linarith
    linarith
  have hX : 0 < 2 * rsZ0 n q k Δ / midTmin k θ := by positivity
  have hT' : 2 / u * Real.log (2 * rsZ0 n q k Δ / midTmin k θ) ≤ T := by
    have e : 2 / u = 2 * Es * rsMuInv q k Δ := by
      rw [hu]; field_simp
    rw [e]
    have h2 : ((rcNQ n q k E c Δ θ : ℕ) : ℝ) ≤ T := by exact_mod_cast hT
    have h1 := Nat.le_ceil (2 * ((E : ℝ) / rcSigma c) * rsMuInv q k Δ *
      Real.log (2 * rsZ0 n q k Δ / midTmin k θ))
    unfold rcNQ at h2
    rw [← hEsdef] at h1 h2
    linarith
  have hmain := le_one_add_pow hu0 hu1 hX hT'
  have hpow : 0 < (1 + u) ^ T := by positivity
  rw [div_le_iff₀ hpow]
  have := (div_le_iff₀ hTm).mp hmain
  linarith

/-- **Entropy decay from a cap on the Bell weights.** Let `rsL ≤ n`, and let `σ₀` be a positive definite state of
trace one of the sector `(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) with `re tr(K_S Φ^t σ₀) ≤ 3 u_S` for all `t` and
`1 ≤ |S| ≤ rsL`. On a connected `c`-edge-connected graph, `D(Φ^s σ₀‖E σ₀) ≤ midTmin k θ` for `s ≥ rcNQ`. No seed and no
support condition is needed. -/
theorem qsec_cut_of_cap (hq : 2 ≤ q) (hk : 2 ≤ k) (hθ : 0 < θ) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    {c : ℕ} (hc : G.IsEdgeConnected c)
    (hL : rsL n q k Δ θ ≤ n) {r r' : ℕ} (hrk : r + r' + 2 ≤ k) {α : Type} [Fintype α] [DecidableEq α]
    {σ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hσ₀ : σ₀.PosDef) (htr₀ : σ₀.trace.re = 1)
    (hcap : ∀ t (S : Finset (Fin n)), 1 ≤ S.card → S.card ≤ rsL n q k Δ θ →
      (bellK α S * annChanW (r + 1) (r' + 1) α (reW G) t σ₀).trace.re ≤ 3 * bellU q S)
    {s : ℕ} (hs : rcNQ n q k (reE G) c Δ θ ≤ s) :
    Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) s σ₀) (haarCE (r + 1) (r' + 1) α σ₀) ≤ midTmin k θ := by
  have hM16 := sixteen_le_rsM q k Δ
  have hLM := amax_lt_rsL n q k Δ θ
  have hnM : 2 * rsM q k Δ ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hM1 : 1 ≤ rsM q k Δ := by omega
  have hpk : (r + 1) + (r' + 1) ≤ k := by omega
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn2 hconn)
  -- the packing and its virtual paths
  set σ := rcSigma c with hσdef
  have hσ1 : 1 ≤ σ := one_le_rcSigma c
  have hσ0 : 0 < σ := rcSigma_pos c
  obtain ⟨m, π, Tr, hπ0, hπ1, hTr, hTG, hcount⟩ := graphPacking_rcSigma hn2 hconn hc
  have VP : (i : Fin m) → VPath (Tr i) := fun i => Classical.choice (vPath_exists hn2 (hTr i).1)
  obtain ⟨VP0⟩ := vPath_exists hn2 (isWindow_gEdges hconn)
  set Es : ℝ := (reE G : ℝ) / σ with hEsdef
  have hEs1 : 1 ≤ Es := one_le_reE_div_rcSigma hn2 hconn hc
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn2 hconn
  have hcut : ∀ A : Finset (Fin n), 1 ≤ A.card → A.card < rsL n q k Δ θ →
      (reE G : ℝ) ≤ Es * (SetChain.bd G A).card := by
    intro A hA1 hAL
    have h := rcSigma_le_card_bd hconn hc A hA1 (by omega)
    rw [hEsdef, div_mul_eq_mul_div, le_div_iff₀ hσ0]
    exact mul_le_mul_of_nonneg_left h hE0.le
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hlog := log_nonneg_of_two_le hq
  -- side conditions of the decay theorem
  have hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (2 * rsM q k Δ) := by
    have h1 := le_pow_pfW hq k
    have h2 : q ^ pfW q k ≤ q ^ (2 * rsM q k Δ) :=
      Nat.pow_le_pow_right (by omega) (by have := rsM_ge q k Δ; omega)
    have h3 : 2 * ((r + 1) + (r' + 1)) ≤ 896 * k ^ 2 := by nlinarith
    exact h3.trans (h1.trans h2)
  obtain ⟨hmu0, hmu, hsmall2⟩ := rs_mu hq k hΔ
  have hsmall1 := small1_rs hq hk hΔ hpk
  have hMr : (0 : ℝ) < (rsM q k Δ : ℝ) := rsM_pos q k Δ
  have hsmall1' : lem7C q r r' (9 * rsM q k Δ + 1) * (1 / (q : ℝ) ^ (2 * rsM q k Δ) *
      (sdCS q k r r' * lcF q k Δ * (SetChain.countConst (stepLam q (1 / 8)) * (6 / σ) *
        ((9 * rsM q k Δ + 1 : ℕ) : ℝ))) * (1 / (1 / (σ * (25 * ((rsM q k Δ : ℕ) : ℝ) ^ 2))))) ≤ 1 / 4 := by
    have e : (6 / σ) * (1 / (1 / (σ * (25 * ((rsM q k Δ : ℕ) : ℝ) ^ 2)))) =
        6 * (1 / (1 / (25 * ((rsM q k Δ : ℕ) : ℝ) ^ 2))) := by
      field_simp
    calc _ = lem7C q r r' (9 * rsM q k Δ + 1) * (1 / (q : ℝ) ^ (2 * rsM q k Δ) *
          (sdCS q k r r' * lcF q k Δ * (SetChain.countConst (stepLam q (1 / 8)) * 6 *
            ((9 * rsM q k Δ + 1 : ℕ) : ℝ))) * (1 / (1 / (25 * ((rsM q k Δ : ℕ) : ℝ) ^ 2)))) := by
          linear_combination (lem7C q r r' (9 * rsM q k Δ + 1) * (1 / (q : ℝ) ^ (2 * rsM q k Δ)) *
            (sdCS q k r r' * lcF q k Δ * SetChain.countConst (stepLam q (1 / 8)) *
              ((9 * rsM q k Δ + 1 : ℕ) : ℝ))) * e
      _ ≤ 1 / 4 := hsmall1
  have haS0 : 0 ≤ rsAS q k Δ := rsAS_nonneg hq k hΔ
  have haS : rsAS q k Δ * Es = 6 / σ * lcE q k Δ (9 * rsM q k Δ + 1) * (reE G : ℝ) := by
    rw [hEsdef]; unfold rsAS; field_simp
  have key := qsec_decay_of_family_cap hq hΔ hgap hconn hn2 hpk
    (pW (G := G) (M := rsM q k Δ) π σ) (pA VP VP0 (M := rsM q k Δ)) (pE VP VP0 (M := rsM q k Δ))
    (pW_nonneg hπ0 hσ0.le)
    (connOn_pblk hM1 hnM)
    (fun i => nonempty_of_connOn (connOn_pblk hM1 hnM i)
      (Finset.card_pos.mp (by have := two_mul_le_card_pA (VP := VP) (VP0 := VP0) hM1 hnM i; omega)))
    (pE_subset hTG) (amin := 2 * rsM q k Δ) (amax := 9 * rsM q k Δ + 1) (two_mul_le_card_pA hM1 hnM)
    (card_pA_le hM1 hnM) (by omega) hd (ell0 := 6 / σ) (by positivity)
    (pblk_mult_le hM1 hnM hπ0 (fun i => (hTr i).2) hσ1 hcount)
    Sum.inr Sum.inr_injective (ω := 1 / (σ * (25 * ((rsM q k Δ : ℕ) : ℝ) ^ 2))) (by positivity)
    (fun z => rfl) (fun z x hx => mem_pA_of_mem_edge z hx)
    (P := Fin m) π hπ0 hπ1 (fun i => (VP i).v) (rsM_ge q k Δ) hnM
    Sum.inl Sum.inl_injective (fun i s => rfl) (fun i s => pathSitesV_subset_pA hM1 hnM i s)
    hLM hL Es hEs1 hcut haS0 haS hσ₀ htr₀ hcap hmu0 hmu hsmall2 hsmall1' s
  -- the quantities in the bound
  have hE1 : 1 ≤ reE G := reE_pos hn2 hconn
  have hEnat := add_card_edgeFinset_le_sq G
  rw [← reE_eq_card_edgeFinset G] at hEnat
  have hEn : (reE G : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (by omega : reE G ≤ n ^ 2)
  have hEsE : Es ≤ (reE G : ℝ) := div_le_self hE0.le hσ1
  have hEsn : Es ≤ (n : ℝ) ^ 2 := hEsE.trans hEn
  have hWn : ∑ i, pW (G := G) (M := rsM q k Δ) π σ i ≤ (n : ℝ) ^ 2 := by
    refine (sum_pW_le hM1 hπ1 hσ1).trans ?_
    rw [← reE_eq_card_edgeFinset G]
    exact_mod_cast hEnat
  have hW0 : 0 ≤ ∑ i, pW (G := G) (M := rsM q k Δ) π σ i :=
    Finset.sum_nonneg fun i _ => pW_nonneg hπ0 hσ0.le i
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hqf0 : (0 : ℝ) ≤ 1 / (q : ℝ) ^ (2 * rsM q k Δ) := by positivity
  have hqf1 : 1 / (q : ℝ) ^ (2 * rsM q k Δ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hq1
  have hlam0 := stepLam_eighth_pos hq
  have hlam9 := stepLam_eighth_le hq
  have hD : 0 < 1 - stepLam q (1 / 8) - 1 / rsMuInv q k Δ := by linarith
  have hD14 : 1 / (1 - stepLam q (1 / 8) - 1 / rsMuInv q k Δ) ≤ 14 := by
    rw [div_le_iff₀ hD]; linarith
  have hc7 := lem7C_le_rsC7k hq hpk (rsM q k Δ)
  have hc70 := lem7C_nonneg (by omega : 1 ≤ q) r r' (9 * rsM q k Δ + 1)
  have hb : sdB q k r r' ≤ rsBk q k := seed_le_rsBk hq hpk
  have hb0 := sdB_nonneg hq k r r'
  have hσ0' : (annChanW (r + 1) (r' + 1) α (reW G) 0 σ₀).PosDef :=
    posDef_annChanW _ _ α _ hw0 hw1 _ hσ₀
  have htr0 : (annChanW (r + 1) (r' + 1) α (reW G) 0 σ₀).trace.re = 1 := by
    rw [trace_annChanW _ _ α _ hw1]
    exact htr₀
  have hx := Drel_haarCE_le_index_n (r + 1) (r' + 1) α (by omega : 1 ≤ q) hσ0' htr0
  have hx' : Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) 0 σ₀)
      (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) 0 σ₀)) ≤
      2 * (n : ℝ) * (k : ℝ) * Real.log q := by
    have h1 : ((n * ((r + 1) + (r' + 1)) : ℕ) : ℝ) ≤ (n : ℝ) * k := by
      exact_mod_cast Nat.mul_le_mul_left n hpk
    calc _ ≤ _ := hx
      _ ≤ 2 * ((n : ℝ) * k) * Real.log q :=
        mul_le_mul_of_nonneg_right (by linarith) hlog
      _ = _ := by ring
  -- the first term
  have hT1 := rs_first_le (rsC0_pos q k Δ).le haS0 (by linarith) hEsn hn1
    (Nat.cast_nonneg k) hlog hx' hc70 hc7 hqf0 hqf1 hW0 hWn hb0 hb hD hD14
  have hmuI := rsMuInv_pos hq k hΔ
  have hpow : 0 < (1 + 1 / rsMuInv q k Δ / Es) ^ s := by positivity
  have hT1' := div_le_div_of_nonneg_right hT1 hpow.le
  have hZ : rsZ0 n q k Δ / (1 + 1 / rsMuInv q k Δ / Es) ^ s ≤ midTmin k θ / 2 :=
    term1_rc (E := reE G) (c := c) hn2 hq hk hΔ hθ hEs1 hs
  -- the second term
  have hbL0 : 0 ≤ sdB q k r r' * ((rsL n q k Δ θ : ℝ) + 1) / (q : ℝ) ^ rsL n q k Δ θ := by positivity
  have hbL : sdB q k r r' * ((rsL n q k Δ θ : ℝ) + 1) / (q : ℝ) ^ rsL n q k Δ θ ≤
      rsBk q k * ((rsL n q k Δ θ : ℝ) + 1) / (q : ℝ) ^ rsL n q k Δ θ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)
  have hT2 := rs_second_le (rsC0_pos q k Δ).le hc70 hc7 hqf0 hqf1 hW0 hWn hlam0 hlam9 hbL0 hbL hEs1 hEsn
    (by linarith [forty_le_rsMuInv hq k hΔ] : (1 : ℝ) ≤ rsMuInv q k Δ)
  have hY := term2_rs hn2 hq hk hΔ hθ
  rw [haarCE_annChanW _ _ α _ hw1 s] at key
  simp only [rsZ0, rsC0] at hZ hT1' hT2 hY
  linarith

/-- **The `Q` sectors on a `c`-edge-connected graph.** If `rsL ≤ n` and the first `a` i.i.d. random edges of a
connected `c`-edge-connected graph `G` have `(1,1)` error at most `rsEta`, every state of the sector
`(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) supported on `Q = 1 − pairProj` satisfies `D(Φ^{a+s}ρ‖EΦ^{a+s}ρ) ≤ midTmin k θ`
for `s ≥ rcNQ`. -/
theorem qsecLeW_cut (hq : 2 ≤ q) (hk : 2 ≤ k) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    {c : ℕ} (hc : G.IsEdgeConnected c)
    (hL : rsL n q k Δ θ ≤ n) {r r' : ℕ} (hrk : r + r' + 2 ≤ k) {a : ℕ}
    (hW : ParErrLe (iidLawW n q (reW G) a) 1 1 (rsEta n q k Δ θ)) {s : ℕ}
    (hs : rcNQ n q k (reE G) c Δ θ ≤ s) : QSecLeW n q (reW G) r r' (a + s) (midTmin k θ) := by
  intro α _ _ ρ₀ hρ₀ hQ
  have hn2 : 2 ≤ n := by
    have := sixteen_le_rsM q k Δ
    have := amax_lt_rsL n q k Δ θ
    omega
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn2 hconn)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set δ₀ := min (1 / 2) (1 / (q : ℝ) ^ (2 * rsL n q k Δ θ)) with hδ₀def
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  refine le_of_tendsto
    ((annW_continuousWithinAt hw0 hw1 (a + s) α hρ₀).tendsto.comp (Rqc.tendsto_mixId hρ₀)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ1 : δ ≤ 1 / 2 := hδ.2.le.trans (min_le_left _ _)
  have hδL : δ ≤ 1 / (q : ℝ) ^ (2 * rsL n q k Δ θ) := hδ.2.le.trans (min_le_right _ _)
  have htr₀ : (annChanW (r + 1) (r' + 1) α (reW G) a (Rqc.mixId δ ρ₀)).trace.re = 1 := by
    rw [trace_annChanW _ _ α _ hw1]
    exact Rqc.re_trace_mixId hρ₀.2 δ
  have h := qsec_cut_of_cap hq hk hθ hΔ hgap hconn hc hL hrk
    (posDef_annChanW _ _ α _ hw0 hw1 a (Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ.1 (by linarith))) htr₀
    (fun t S _ hS => by
      rw [← annChanW_add]
      exact re_trace_bellK_seed_le hq hw0 hw1 hW t hρ₀ hQ hδ.1 hδ1 le_rfl hδL S hS) hs
  show Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + s) (Rqc.mixId δ ρ₀))
    (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a + s) (Rqc.mixId δ ρ₀))) ≤ _
  rw [annChanW_add, haarCE_annChanW _ _ α _ hw1 s]
  exact h

end StrongKDesign

end

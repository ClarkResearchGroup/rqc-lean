import StrongKDesign.Tools.BellDefect.SingleDecay
import StrongKDesign.Tools.BellDefect.SingleConst
import StrongKDesign.Tools.BellDefect.BlockFamily
import StrongKDesign.Middle.VPathExists
import StrongKDesign.Middle.ArbBase
import StrongKDesign.Graph.Cells.GraphWindow
import StrongKDesign.Witness.IndepPath
import StrongKDesign.RandomEdge.Exp.Base

/-!
# The `Q` sectors with a single logarithm, random edges of any connected graph

Gates are Haar on `U(q²)` on an ordered edge of a connected graph `G`, drawn uniformly (`reW G`). The abstract decay
theorem `qsec_decay_of_family` (`Tools/BellDefect/SingleDecay.lean`) is applied to the block family of
`Tools/BellDefect/BlockFamily.lean` (interval blocks of a virtual path of `G` with weight `1`, one block for each
edge of `G` with weight `1/(25 M²)`, `M = rsM q k Δ`), with the explicit constants of
`Tools/BellDefect/SingleConst.lean`. The input is first mixed with the maximally mixed state (`Rqc.mixId δ ρ₀`),
and `δ → 0` at the end (`annW_continuousWithinAt`).

## Main results

* `add_card_edgeFinset_le_sq`: `n + |E(G)| ≤ n²`.
* `rs_first_le`, `rs_second_le`: the two terms of `qsec_decay_of_family`, bounded by closed-form constants.
* **`qsecLeW_single`**: if `rsL ≤ n` and the first `a` gates have `(1,1)` error at most `rsEta`, then every
  `Q`-supported state of the sector `(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) satisfies
  `D(Φ^{a+s}ρ‖EΦ^{a+s}ρ) ≤ midTmin k θ` for `s ≥ rsNQ`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-- `n + |E(G)| ≤ n²`. -/
theorem add_card_edgeFinset_le_sq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    n + G.edgeFinset.card ≤ n ^ 2 := by
  have h1 := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin, Nat.choose_two_right] at h1
  rcases n with _ | m
  · simp only [zero_mul, Nat.zero_div, nonpos_iff_eq_zero] at h1
    simp [h1]
  · have h2 : (m + 1) * (m + 1 - 1) / 2 ≤ (m + 1) * (m + 1 - 1) := Nat.div_le_self _ _
    have e : (m + 1) * (m + 1 - 1) + (m + 1) = (m + 1) ^ 2 := by
      rw [Nat.add_sub_cancel]; ring
    omega

/-- A connected edge set on a nonempty vertex set is nonempty. -/
theorem nonempty_of_connOn {V : Type*} {Γ : Finset (Sym2 V)} {U : Finset V} (h : ConnOn Γ U)
    (hU : U.Nonempty) : Γ.Nonempty := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨z, hz, _⟩ := (h.2.1 x).1 hx
  exact ⟨z, hz⟩

/-- The first term of `qsec_decay_of_family`, before the division by `(1 + μ/E)^T`. -/
theorem rs_first_le {C0 aS E x0 c7 c7k qf W b bk D nn kk lq : ℝ} (hC0 : 0 ≤ C0) (haS : 0 ≤ aS) (hE0 : 0 ≤ E)
    (hEn : E ≤ nn ^ 2) (hn1 : 1 ≤ nn) (hk0 : 0 ≤ kk) (hl0 : 0 ≤ lq) (hx : x0 ≤ 2 * nn * kk * lq)
    (hc70 : 0 ≤ c7) (hc7 : c7 ≤ c7k) (hq0 : 0 ≤ qf) (hq1 : qf ≤ 1) (hW0 : 0 ≤ W) (hW : W ≤ nn ^ 2)
    (hb0 : 0 ≤ b) (hb : b ≤ bk) (hD : 0 < D) (hD14 : 1 / D ≤ 14) :
    2 * C0 * (aS * E * x0 + c7 * (qf * (W * (b * E / D)))) ≤
      2 * C0 * nn ^ 4 * (2 * aS * kk * lq + 14 * c7k * bk) := by
  have hn0 : 0 ≤ nn := by linarith
  have hX0 : 0 ≤ 2 * nn * kk * lq := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn0) hk0) hl0
  have hn2 : 0 ≤ nn ^ 2 := by positivity
  have h1 : aS * E * x0 ≤ aS * nn ^ 2 * (2 * nn * kk * lq) :=
    (mul_le_mul_of_nonneg_left hx (mul_nonneg haS hE0)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEn haS) hX0)
  have h3 : nn ^ 3 ≤ nn ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have h1' : aS * nn ^ 2 * (2 * nn * kk * lq) ≤ nn ^ 4 * (2 * aS * kk * lq) := by
    have e : aS * nn ^ 2 * (2 * nn * kk * lq) = nn ^ 3 * (2 * aS * kk * lq) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) haS) hk0) hl0)
  have hbE0 : 0 ≤ b * E / D := div_nonneg (mul_nonneg hb0 hE0) hD.le
  have hbE : b * E / D ≤ bk * nn ^ 2 * 14 := by
    rw [div_eq_mul_one_div]
    calc b * E * (1 / D) ≤ b * E * 14 := mul_le_mul_of_nonneg_left hD14 (mul_nonneg hb0 hE0)
      _ ≤ bk * nn ^ 2 * 14 := mul_le_mul_of_nonneg_right (mul_le_mul hb hEn hE0 (hb0.trans hb)) (by norm_num)
  have hbk0 : 0 ≤ bk * nn ^ 2 * 14 := hbE0.trans hbE
  have h2 : c7 * (qf * (W * (b * E / D))) ≤ c7k * (1 * (nn ^ 2 * (bk * nn ^ 2 * 14))) := by
    refine mul_le_mul hc7 ?_ (mul_nonneg hq0 (mul_nonneg hW0 hbE0)) (hc70.trans hc7)
    refine mul_le_mul hq1 ?_ (mul_nonneg hW0 hbE0) (by norm_num)
    exact mul_le_mul hW hbE hbE0 hn2
  have hsum := add_le_add (h1.trans h1') h2
  calc 2 * C0 * (aS * E * x0 + c7 * (qf * (W * (b * E / D))))
      ≤ 2 * C0 * (nn ^ 4 * (2 * aS * kk * lq) + c7k * (1 * (nn ^ 2 * (bk * nn ^ 2 * 14)))) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hC0)
    _ = 2 * C0 * nn ^ 4 * (2 * aS * kk * lq + 14 * c7k * bk) := by ring

/-- The second term of `qsec_decay_of_family`, with `μ = 1/μ⁻¹`. -/
theorem rs_second_le {C0 c7 c7k qf W lam bL bLk E muI nn : ℝ} (hC0 : 0 ≤ C0) (hc70 : 0 ≤ c7) (hc7 : c7 ≤ c7k)
    (hq0 : 0 ≤ qf) (hq1 : qf ≤ 1) (hW0 : 0 ≤ W) (hW : W ≤ nn ^ 2) (hlam0 : 0 < lam) (hlam : lam ≤ 9 / 10)
    (hbL0 : 0 ≤ bL) (hbL : bL ≤ bLk) (hE1 : 1 ≤ E) (hEn : E ≤ nn ^ 2) (hmuI : 1 ≤ muI) :
    2 * C0 * c7 * (qf * (W * (lam * bL / (2 * (1 - lam))))) * (1 + 1 / muI / E) * E / (1 / muI) ≤
      20 * C0 * c7k * nn ^ 4 * muI * bLk := by
  have hE0 : 0 < E := by linarith
  have hmu0 : 0 < muI := by linarith
  have hn2 : 0 ≤ nn ^ 2 := by positivity
  have hd : 0 < 2 * (1 - lam) := by linarith
  have hX0 : 0 ≤ lam * bL / (2 * (1 - lam)) := div_nonneg (mul_nonneg hlam0.le hbL0) hd.le
  have hX : lam * bL / (2 * (1 - lam)) ≤ 5 * bLk := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg hbL0 (show 0 ≤ 10 * (1 - lam) - lam by linarith),
      mul_le_mul_of_nonneg_right hbL (show 0 ≤ 1 - lam by linarith)]
  have hA0 : 0 ≤ qf * (W * (lam * bL / (2 * (1 - lam)))) := mul_nonneg hq0 (mul_nonneg hW0 hX0)
  have hA : qf * (W * (lam * bL / (2 * (1 - lam)))) ≤ nn ^ 2 * (5 * bLk) := by
    calc qf * (W * (lam * bL / (2 * (1 - lam)))) ≤ 1 * (W * (lam * bL / (2 * (1 - lam)))) :=
          mul_le_mul_of_nonneg_right hq1 (mul_nonneg hW0 hX0)
      _ = W * (lam * bL / (2 * (1 - lam))) := one_mul _
      _ ≤ nn ^ 2 * (5 * bLk) := mul_le_mul hW hX hX0 hn2
  have hm0 : 0 ≤ 1 / muI / E := by positivity
  have hm : 1 + 1 / muI / E ≤ 2 := by
    have : 1 / muI / E ≤ 1 := by
      rw [div_le_one hE0]
      have : 1 / muI ≤ 1 := by rw [div_le_one hmu0]; exact hmuI
      linarith
    linarith
  have hEm : E / (1 / muI) ≤ nn ^ 2 * muI := by
    rw [one_div, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right hEn hmu0.le
  have hc0 : 0 ≤ 2 * C0 * c7 := mul_nonneg (mul_nonneg (by norm_num) hC0) hc70
  have hck0 : 0 ≤ 2 * C0 * c7k := mul_nonneg (mul_nonneg (by norm_num) hC0) (hc70.trans hc7)
  calc 2 * C0 * c7 * (qf * (W * (lam * bL / (2 * (1 - lam))))) * (1 + 1 / muI / E) * E / (1 / muI)
      = 2 * C0 * c7 * (qf * (W * (lam * bL / (2 * (1 - lam))))) * (1 + 1 / muI / E) * (E / (1 / muI)) := by
        ring
    _ ≤ 2 * C0 * c7k * (nn ^ 2 * (5 * bLk)) * 2 * (nn ^ 2 * muI) := by
        refine mul_le_mul ?_ hEm (div_nonneg hE0.le (by positivity)) ?_
        · refine mul_le_mul ?_ hm (by linarith) ?_
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hc7 (mul_nonneg (by norm_num) hC0)) hA hA0 hck0
          · exact mul_nonneg hck0 (hA0.trans hA)
        · exact mul_nonneg (mul_nonneg hck0 (hA0.trans hA)) (by norm_num)
    _ = 20 * C0 * c7k * nn ^ 4 * muI * bLk := by ring

/-- **The `Q` sectors with a single logarithm, random edges of any connected graph.** If `rsL ≤ n` and the first
`a` i.i.d. random edges of a connected graph `G` have `(1,1)` error at most `rsEta`, every state of the sector
`(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) supported on `Q = 1 − pairProj` satisfies `D(Φ^{a+s}ρ‖EΦ^{a+s}ρ) ≤ midTmin k θ`
for `s ≥ rsNQ`. -/
theorem qsecLeW_single (hq : 2 ≤ q) (hk : 2 ≤ k) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    (hL : rsL n q k Δ θ ≤ n) {r r' : ℕ} (hrk : r + r' + 2 ≤ k) {a : ℕ}
    (hW : ParErrLe (iidLawW n q (reW G) a) 1 1 (rsEta n q k Δ θ)) {s : ℕ}
    (hs : rsNQ n q k (reE G) Δ θ ≤ s) : QSecLeW n q (reW G) r r' (a + s) (midTmin k θ) := by
  intro α _ _ ρ₀ hρ₀ hQ
  have hM16 := sixteen_le_rsM q k Δ
  have hLM := amax_lt_rsL n q k Δ θ
  have hnM : 2 * rsM q k Δ ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hM1 : 1 ≤ rsM q k Δ := by omega
  have hpk : (r + 1) + (r' + 1) ≤ k := by omega
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn2 hconn)
  obtain ⟨VP⟩ := vPath_exists hn2 (isWindow_gEdges hconn)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hlog := log_nonneg_of_two_le hq
  set δ₀ := min (1 / 2) (1 / (q : ℝ) ^ (2 * rsL n q k Δ θ)) with hδ₀def
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  refine le_of_tendsto
    ((annW_continuousWithinAt hw0 hw1 (a + s) α hρ₀).tendsto.comp (Rqc.tendsto_mixId hρ₀)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ1 : δ ≤ 1 / 2 := hδ.2.le.trans (min_le_left _ _)
  have hδL : δ ≤ 1 / (q : ℝ) ^ (2 * rsL n q k Δ θ) := hδ.2.le.trans (min_le_right _ _)
  -- side conditions of the decay theorem
  have hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (2 * rsM q k Δ) := by
    have h1 := le_pow_pfW hq k
    have h2 : q ^ pfW q k ≤ q ^ (2 * rsM q k Δ) :=
      Nat.pow_le_pow_right (by omega) (by have := rsM_ge q k Δ; omega)
    have h3 : 2 * ((r + 1) + (r' + 1)) ≤ 896 * k ^ 2 := by nlinarith
    exact h3.trans (h1.trans h2)
  obtain ⟨hmu0, hmu, hsmall2⟩ := rs_mu hq k hΔ
  have hsmall1 := small1_rs hq hk hΔ hpk
  have key := qsec_decay_of_family hq hΔ hgap hconn hn2 hpk
    (blkW (G := G) (M := rsM q k Δ)) (blkA VP (M := rsM q k Δ)) (blkE VP (M := rsM q k Δ)) blkW_nonneg
    (connOn_blk hM1 hnM)
    (fun i => nonempty_of_connOn (connOn_blk hM1 hnM i)
      (Finset.card_pos.mp (by have := two_mul_le_card_blkA (VP := VP) hM1 hnM i; omega)))
    blkE_subset (amin := 2 * rsM q k Δ) (amax := 9 * rsM q k Δ + 1) (two_mul_le_card_blkA hM1 hnM)
    (card_blkA_le hM1 hnM) (by omega) hd (ell0 := 6) (by norm_num) (blk_mult_le hM1 hnM)
    Sum.inr Sum.inr_injective (ω := 1 / (25 * ((rsM q k Δ : ℕ) : ℝ) ^ 2))
    (div_pos one_pos (mul_pos (by norm_num) (pow_pos (rsM_pos q k Δ) 2)))
    (fun z => blkW_inr z) (fun z x hx => mem_blkA_of_mem_edge z hx) VP.v (rsM_ge q k Δ) hnM
    Sum.inl Sum.inl_injective (fun s => blkW_inl s) (pathSitesV_subset_blkA hM1 hnM) hLM hL hW le_rfl hρ₀ hQ
    hδ.1 hδ1 hδL hmu0 hmu hsmall2 hsmall1 s
  -- the quantities in the bound
  have hE1 : 1 ≤ reE G := reE_pos hn2 hconn
  have hEnat := add_card_edgeFinset_le_sq G
  rw [← reE_eq_card_edgeFinset G] at hEnat
  have hEn : (reE G : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (by omega : reE G ≤ n ^ 2)
  have hE1r : (1 : ℝ) ≤ reE G := by exact_mod_cast hE1
  have hWn : ∑ i, blkW (G := G) (M := rsM q k Δ) i ≤ (n : ℝ) ^ 2 := by
    refine (sum_blkW_le hM1).trans ?_
    rw [← reE_eq_card_edgeFinset G]
    exact_mod_cast hEnat
  have hW0 : 0 ≤ ∑ i, blkW (G := G) (M := rsM q k Δ) i := Finset.sum_nonneg fun i _ => blkW_nonneg i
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
  have hσ0 : (annChanW (r + 1) (r' + 1) α (reW G) (a + 0) (Rqc.mixId δ ρ₀)).PosDef :=
    posDef_annChanW _ _ α _ hw0 hw1 _ (Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ.1 (by linarith))
  have htr0 : (annChanW (r + 1) (r' + 1) α (reW G) (a + 0) (Rqc.mixId δ ρ₀)).trace.re = 1 := by
    rw [trace_annChanW _ _ α _ hw1]
    exact Rqc.re_trace_mixId hρ₀.2 δ
  have hx := Drel_haarCE_le_index_n (r + 1) (r' + 1) α (by omega : 1 ≤ q) hσ0 htr0
  have hx' : Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + 0) (Rqc.mixId δ ρ₀))
      (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a + 0) (Rqc.mixId δ ρ₀))) ≤
      2 * (n : ℝ) * (k : ℝ) * Real.log q := by
    have h1 : ((n * ((r + 1) + (r' + 1)) : ℕ) : ℝ) ≤ (n : ℝ) * k := by
      exact_mod_cast Nat.mul_le_mul_left n hpk
    calc _ ≤ _ := hx
      _ ≤ 2 * ((n : ℝ) * k) * Real.log q :=
        mul_le_mul_of_nonneg_right (by linarith) hlog
      _ = _ := by ring
  -- the first term
  have hT1 := rs_first_le (rsC0_pos q k Δ).le (rsAS_nonneg hq k hΔ) (by linarith) hEn hn1
    (Nat.cast_nonneg k) hlog hx' hc70 hc7 hqf0 hqf1 hW0 hWn hb0 hb hD hD14
  have hmuI := rsMuInv_pos hq k hΔ
  have hpow : 0 < (1 + 1 / rsMuInv q k Δ / (reE G : ℝ)) ^ s := by positivity
  have hT1' := div_le_div_of_nonneg_right hT1 hpow.le
  have hZ := term1_rs hn2 hq hk hΔ hθ hE1 hs
  -- the second term
  have hbL0 : 0 ≤ sdB q k r r' * ((rsL n q k Δ θ : ℝ) + 1) / (q : ℝ) ^ rsL n q k Δ θ := by positivity
  have hbL : sdB q k r r' * ((rsL n q k Δ θ : ℝ) + 1) / (q : ℝ) ^ rsL n q k Δ θ ≤
      rsBk q k * ((rsL n q k Δ θ : ℝ) + 1) / (q : ℝ) ^ rsL n q k Δ θ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)
  have hT2 := rs_second_le (rsC0_pos q k Δ).le hc70 hc7 hqf0 hqf1 hW0 hWn hlam0 hlam9 hbL0 hbL hE1r hEn
    (by linarith [forty_le_rsMuInv hq k hΔ] : (1 : ℝ) ≤ rsMuInv q k Δ)
  have hY := term2_rs hn2 hq hk hΔ hθ
  show Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + s) (Rqc.mixId δ ρ₀))
    (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a + s) (Rqc.mixId δ ρ₀))) ≤ _
  simp only [rsZ0, rsC0, rsAS] at hZ hT1' hT2 hY
  linarith

end StrongKDesign

end

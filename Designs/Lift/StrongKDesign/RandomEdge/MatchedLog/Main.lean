import StrongKDesign.RandomEdge.Exp.IntervalW
import StrongKDesign.RandomEdge.MatchedLog.Arith
import StrongKDesign.RandomEdge.MatchedLog.CutOrdinary
import StrongKDesign.RandomEdge.MatchedLog.CutQSector
import StrongKDesign.RandomEdge.MatchedLog.Degree
import StrongKDesign.RandomEdge.MatchedLog.Filter
import StrongKDesign.RandomEdge.MatchedLog.SectorStep
import StrongKDesign.RandomEdge.MatchedLog.SmallN
import StrongKDesign.RandomEdge.MatchedLog.TwoSites
import StrongKDesign.Middle.PathGapPos

/-!
# Matched reduction with an additive `log n` for random edges of any connected graph: proofs

Proofs of the propositions of `StrongKDesign/RandomEdge/MatchedLog/Statement.lean`. No path-gap
hypothesis is needed (`pathGap_pos`).

## Main results

* `ml_qblk`: on inputs without global pairs, a seed of accuracy `η`, the growth step and the entropy decay give error
  `3 δ` on states and effects.
* `matchedLog_middle`: `T ≥ mlMidC q k Δ · (T₂ + (E/c) (log n + log (1/θ)))` gates have parallel error at most
  `kTheta 136 θ k` in every sector `p + p' ≤ k`, if `T₂` gates have `(1, 1)`-error at most `θ ≤ 1/4`.
* **`randomEdgeMatchedLog : RandomEdgeMatchedLog`**: `T ≥ C (T₂ + (E/c) log n)` gates have strong `k`-error at most
  `θ` if `T₂` gates have strong 2-error at most `θ ≤ 1/4`, with `C` depending on `q` and `k` only.
* **`randomEdgeMatchedDegAny : RandomEdgeMatchedDegAny`**: `T ≥ C T₂` gates suffice at maximum degree at most `D`, with
  `C` depending on `q`, `k` and `D` only.
* **`randomEdgeMatchedLogConst`, `randomEdgeMatchedDegAnyConst`**: the same with the explicit constants `matchedLogC q k`
  and `matchedDegC q k D`. The two theorems above are deduced from them.

## Proof

The seed makes the law of the Bell pattern of every label close to a product law (`patClose_annChanW`). The filter
(`flat_state`) replaces the seeded state by a close state whose Bell weights decay geometrically in the size of
the region. For this state the growth step (`bellK_annChanW_cap_of_weight`) and the entropy decay (`qsec_cut_of_cap`)
apply. `aFwdLe_of_blocks` combines the sectors. Systems with `n = O(log (1/θ))` are covered by the spectral gap
(`aFwdLe_smallN_of_le`). The term `(E/c) log (1/θ)` is at most `24 T₂` by the cut bound.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ : ℝ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ}

/-- `√(midTmin k δ / 2) ≤ δ`. -/
theorem ml_sqrt_midTmin_le {δ : ℝ} (hδ : 0 < δ) : √(midTmin k δ / 2) ≤ δ := by
  refine Real.sqrt_le_iff.mpr ⟨hδ.le, ?_⟩
  have h := midTmin_le_midT (k := k) hδ
  unfold midT at h
  linarith

/-- **Inputs without global pairs.** Let `T₁` gates have `(1, 1)`-error at most `η`, where `η` is an accuracy at which
the filter gives a `δ`-close state with Bell weights at most `C₀ κ^|A|`. After `T₀ + s` more gates, `T₀` for the growth
step and `s ≥ rcNQ` for the entropy decay, the error on states and effects is at most `3 δ`. -/
theorem ml_qblk (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n) (hconn : G.Connected)
    (hc : G.IsEdgeConnected c) {δ η κ C₀ : ℝ} (hδ : 0 < δ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hC : 1 ≤ C₀)
    {r r' : ℕ} (hrk : r + r' + 2 ≤ k) {α : Type} [Fintype α] [DecidableEq α]
    (hflat : ∀ σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
      σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → PatClose q η σ →
      ∃ σ' : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
        σ'.PosDef ∧ σ'.trace.re = 1 ∧ EffClose δ σ σ' ∧
        ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
          (latPair α A i j * σ').trace.re ≤ C₀ * κ ^ A.card)
    {T₁ T₀ s K : ℕ} (hS : ParErrLe (iidLawW n q (reW G) T₁) 1 1 η) (hL : rsL n q k Δ δ ≤ n) (hK : K ≤ n)
    (hKℓ : C₀ * κ ^ K ≤ 1 / (q : ℝ) ^ (2 * rsL n q k Δ δ))
    (hT₀ : (reE G : ℝ) / rcSigma c * ((K + 2 * rsL n q k Δ δ : ℕ) : ℝ) * Real.log q /
      (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ≤ T₀) (hs : rcNQ n q k (reE G) c Δ δ ≤ s)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ)
    {M : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    |(M * annChanW (r + 1) (r' + 1) α (reW G) (T₁ + (T₀ + s)) ρ).trace.re -
      (M * haarCE (r + 1) (r' + 1) α ρ).trace.re| ≤ 3 * δ := by
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α
  set σ := annChanW (r + 1) (r' + 1) α (reW G) T₁ ρ with hσdef
  have hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) :=
    ⟨posSemidef_annChanW _ _ α _ hw0 T₁ hρ.1, by rw [hσdef, trace_annChanW _ _ α _ hw1]; exact hρ.2⟩
  obtain ⟨σ', hpd, htr, hclose, hwt⟩ := hflat σ hσ (patClose_annChanW hq hw1 hS hρ hQ)
  -- the entropy decay for the flat state
  have hD := qsec_cut_of_cap hq hk hδ hΔ hgap hconn hc hL hrk
    (posDef_annChanW _ _ α _ hw0 hw1 T₀ hpd) (by rw [trace_annChanW _ _ α _ hw1]; exact htr)
    (bellK_annChanW_cap_of_weight hq hn hconn hc (by linarith) hκ0.le hκ1.le ⟨hpd.posSemidef, htr⟩ hwt hK hKℓ hT₀) hs
  rw [← annChanW_add, haarCE_annChanW _ _ α _ hw1] at hD
  have hst : annChanW (r + 1) (r' + 1) α (reW G) (T₀ + s) σ' ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) :=
    ⟨posSemidef_annChanW _ _ α _ hw0 _ hpd.posSemidef, by rw [trace_annChanW _ _ α _ hw1]; exact htr⟩
  have h2 : |(M * annChanW (r + 1) (r' + 1) α (reW G) (T₀ + s) σ').trace.re -
      (M * haarCE (r + 1) (r' + 1) α σ').trace.re| ≤ δ :=
    ((Rqc.abs_re_trace_mul_sub_le_sqrt_Drel hst (hE.posDef hpd) (by rw [hE.trace]; exact htr) hM hM1).trans
      (Real.sqrt_le_sqrt (by linarith))).trans (ml_sqrt_midTmin_le (k := k) hδ)
  -- the distance of the two states does not grow
  have h1 := hclose (annChanW (r + 1) (r' + 1) α (reW G) (T₀ + s) M) (posSemidef_annChanW _ _ α _ hw0 _ hM) (by
    have h := posSemidef_annChanW (r + 1) (r' + 1) α (reW G) hw0 (T₀ + s) hM1
    rwa [map_sub, annChanW_one _ _ α _ hw1] at h)
  rw [trace_annChanW_mul, trace_annChanW_mul] at h1
  have h3 := hclose (haarCE (r + 1) (r' + 1) α M) (hE.posSemidef _ hM) (by
    have h := hE.posSemidef _ hM1
    rwa [map_sub, hE.map_one] at h)
  rw [hE.trace_mul, hE.trace_mul] at h3
  rw [annChanW_add, ← haarCE_annChanW (r + 1) (r' + 1) α (reW G) hw1 T₁ ρ, ← hσdef]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **The middle at the accuracy of the ladder.** `T ≥ mlMidC q k Δ · (T₂ + (E/c) (log n + log (1/θ)))` gates have
parallel error at most `kTheta 136 θ k` in every sector `p + p' ≤ k`, if `T₂` gates have `(1, 1)`-error at most
`θ ≤ 1/4`. The constant is positive. -/
theorem matchedLog_middle (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) :
    0 < mlMidC q k Δ ∧ ∀ (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → G.IsEdgeConnected c → 1 ≤ c → c ≤ reE G →
      ParErrLe (iidLawW n q (reW G) T₂) 1 1 θ →
      mlMidC q k Δ * ((T₂ : ℝ) + (reE G : ℝ) / c * (Real.log n + Real.log (1 / θ))) ≤ T →
      AFwdLe (iidLawW n q (reW G) T) k (kTheta 136 θ k) := by
  obtain ⟨hκ0, hκ1, hflat⟩ := flat_state q k hq hk
  have hC₀ : (1 : ℝ) ≤ 9 := by norm_num
  obtain ⟨hA, hcount⟩ := ml_count hq hk hΔ hκ0 hκ1 hC₀
  set κ := mlKap q k with hκ
  set A := mlA q k Δ κ 9 with hAdef
  set m := mlExp k with hm
  have hm0 : m ≠ 0 := pow_ne_zero _ two_ne_zero
  have hM1 := mlM_ge_one k
  have hKa := maK_ge_one k
  -- the seed accuracy `c₁ δ^m`
  set c₁ : ℝ := (1 / 64) ^ m with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hc₁1 : c₁ ≤ 1 / 2 := (pow_le_of_le_one (by norm_num) (by norm_num) hm0).trans (by norm_num)
  have hc₁l : Real.log (1 / c₁) = m * Real.log 64 := by
    rw [hc₁, _root_.one_div_pow, one_div_one_div, Real.log_pow]
  clear_value c₁
  have hlc : 0 ≤ Real.log (1 / c₁) := Real.log_nonneg (by rw [le_div_iff₀ hc₁0]; linarith)
  set M := mlM k
  set M₂ : ℝ := Real.log (1 / c₁) + m * M with hM₂
  have hM₂0 : 0 ≤ M₂ := by positivity
  have hAM : 1 ≤ A * M := one_le_mul_of_one_le_of_one_le hA hM1
  set B : ℝ := 2 * (A * M) * (2 + Real.log (2 * (A * M))) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.log (2 * (A * M)) := Real.log_nonneg (by linarith)
    positivity
  have hsm := mlSmallC_pos q k hΔ
  set C1 : ℝ := 2 * M₂ + 1 with hC1
  set C2 : ℝ := A * M with hC2
  set C3 : ℝ := midJ k * (4 / Δ ^ 2 * M + 1) with hC3
  set C4 : ℝ := mlSmallC q k Δ * (B + 1) * maK k with hC4
  have hC10 : 0 < C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hC30 : 0 ≤ C3 := by positivity
  have hC40 : 0 ≤ C4 := by positivity
  have hC : mlMidC q k Δ = C1 + C2 + C3 + C4 := by
    have e : M₂ = m * (Real.log 64 + M) := by rw [hM₂, hc₁l]; ring
    rw [hC1, e]
    rfl
  rw [hC]
  refine ⟨by positivity, ?_⟩
  intro n c θ G _ T₂ T hn hθ hθ4 hconn hc hc1 hcE hS hT
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hW : 1 ≤ (reE G : ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]
    exact_mod_cast hcE
  have hX : 1 ≤ Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have hΛ := ma_log_n_nonneg n
  have hT₂0 : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
  have hτ0 := kTheta_pos (κ := 136) (by norm_num) hθ k
  have hτθ := kTheta_le_self hθ hθ4 k
  have hτK := log_kTheta_le hθ hθ4 k
  have hδ0 := mlDel_pos hθ k
  have hδ12 := mlDel_le hθ hθ4 k
  have hδ1 := one_le_log_mlDel hθ hθ4 k
  have hδM := log_mlDel_le hθ hθ4 k
  have hδs := mlDel_spec hθ k
  set δ := mlDel θ k
  set X := Real.log (1 / θ) with hXdef
  set W : ℝ := (reE G : ℝ) / c with hWdef
  have hW0 : 0 ≤ W := by linarith
  have hWX : 1 ≤ W * X := one_le_mul_of_one_le_of_one_le hW hX
  have hWΛ : 0 ≤ W * Real.log n := mul_nonneg hW0 hΛ
  set S : ℝ := W * (Real.log n + X) with hSdef
  have hS1 : 1 ≤ S := by rw [hSdef, mul_add]; linarith
  have hWXS : W * X ≤ S := by rw [hSdef, mul_add]; linarith
  have hUM : Real.log n + Real.log (1 / δ) ≤ M * (Real.log n + X) := by
    have := mul_le_mul_of_nonneg_right hM1 hΛ
    linarith
  obtain ⟨hcL, hcK, hcT⟩ := hcount n (reE G) c δ hn hc1 hcE hδ0 hδ1
  have hT' : (C1 + C2 + C3) * (T₂ + S) + C4 * (T₂ + S) ≤ T := by linarith
  have hTS : 0 ≤ (T₂ : ℝ) + S := by linarith
  by_cases hbig : rsL n q k Δ δ ≤ n ∧ mlK q κ 9 (rsL n q k Δ δ) ≤ n
  · obtain ⟨hL, hK⟩ := hbig
    -- the seed
    have hδp : 0 < δ ^ m := pow_pos hδ0 m
    have hη0 : 0 < c₁ * δ ^ m := mul_pos hc₁0 hδp
    have hη1 : c₁ * δ ^ m < 1 := by
      have h := mul_le_mul hc₁1 (pow_le_one₀ hδ0.le (by linarith) : δ ^ m ≤ 1) hδp.le (by norm_num)
      linarith
    have hηl : Real.log (1 / (c₁ * δ ^ m)) ≤ M₂ * X := by
      have e : Real.log (1 / (c₁ * δ ^ m)) = Real.log (1 / c₁) + m * Real.log (1 / δ) := by
        rw [one_div, Real.log_inv, Real.log_mul hc₁0.ne' hδp.ne', Real.log_pow, one_div, Real.log_inv, one_div,
          Real.log_inv]
        ring
      have h1 := mul_le_mul_of_nonneg_left hδM (Nat.cast_nonneg (α := ℝ) m)
      have h2 : Real.log (1 / c₁) ≤ Real.log (1 / c₁) * X := le_mul_of_one_le_right hlc hX
      rw [e, hM₂]
      linarith
    set R := maReps θ (c₁ * δ ^ m)
    have hR : (R : ℝ) ≤ C1 := by
      have h := maReps_le hθ hθ4 (by positivity) hηl
      have e : 2 * (M₂ * X) / X = 2 * M₂ := by field_simp
      rw [← hXdef, e] at h
      exact h
    have hseed : ParErrLe (iidLawW n q (reW G) (R * T₂)) 1 1 (c₁ * δ ^ m) :=
      parErrLe_mono (parErrLe_iidLawW_iterate hw0 hw1 hS (one_le_maReps hθ hθ4 hη0 hη1) le_rfl)
        (maReps_spec hθ hθ4 hη0 le_rfl)
    set T₀ := mlT0 q (reE G) c (mlK q κ 9 (rsL n q k Δ δ)) (rsL n q k Δ δ)
    set N₀ := rcN0 n q k (reE G) c Δ δ
    set s := mlS Δ (reE G) c δ
    have hs : (s : ℝ) ≤ 4 / Δ ^ 2 * (W * (M * X)) + 1 := ml_gap_steps_le hΔ hc1 hcE (by positivity) hδM
    have hg0 := mlGap_pos hΔ (reE_pos hn hconn) c
    have hg1 := mlGap_le_one hq (by omega : 1 ≤ k) hΔ hgap hn hconn hc
    have hcnt : R * T₂ + (T₀ + N₀) + midJ k * s ≤ T := by
      have e1 : (R : ℝ) * T₂ ≤ C1 * T₂ := mul_le_mul_of_nonneg_right hR hT₂0
      have e2 : (T₀ : ℝ) + N₀ ≤ C2 * S := by
        refine hcT.trans ?_
        have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUM hW0) (by linarith : 0 ≤ A)
        calc A * (W * (Real.log n + Real.log (1 / δ))) ≤ A * (W * (M * (Real.log n + X))) := h
          _ = C2 * S := by rw [hC2, hSdef]; ring
      have e3 : (midJ k : ℝ) * s ≤ C3 * S := by
        have h1 : 4 / Δ ^ 2 * (W * (M * X)) + 1 ≤ (4 / Δ ^ 2 * M + 1) * S := by
          have h := mul_le_mul_of_nonneg_left hWXS (by positivity : 0 ≤ 4 / Δ ^ 2 * M)
          linarith
        have h := mul_le_mul_of_nonneg_left (hs.trans h1) (Nat.cast_nonneg (α := ℝ) (midJ k))
        rw [hC3]
        linarith
      have p1 : 0 ≤ C1 * S := by positivity
      have p2 : 0 ≤ C2 * T₂ := by positivity
      have p3 : 0 ≤ C3 * T₂ := by positivity
      have p4 : 0 ≤ C4 * (T₂ + S) := by positivity
      have h : ((R * T₂ + (T₀ + N₀) + midJ k * s : ℕ) : ℝ) ≤ T := by
        push_cast
        linarith
      exact_mod_cast h
    rw [← hδs]
    refine aFwdLe_of_blocks hq hΔ hgap hn hconn hc (by linarith) (by linarith) ?_ ?_
      ((ml_gap_steps hg0 hg1 hδ0).trans (by linarith)) hcnt
    · intro p p' h0 hpk α _ _
      have hsec : SecLeW n q (reW G) p p' (R * T₂ + T₀ + N₀) (midTmin k δ) :=
        secLeW_ordinary_cut hq (by omega) hn hδ0 (by linarith) hΔ hgap hconn hc h0 hpk le_rfl (R * T₂ + T₀)
          ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _))
      rw [← add_assoc]
      exact (mapErr_of_secLeW (isProbW_reW hn hconn) hsec α).mono
        ((ml_sqrt_midTmin_le (k := k) hδ0).trans (by linarith))
    · intro r r' hrk α _ _ ρ hρ hQ M' hM' hM1'
      refine ml_qblk hq hk hΔ hgap hn hconn hc hδ0 hκ0 hκ1 hC₀ (by omega) (fun σ hσ hp => ?_) hseed hL hK
        (mlK_spec hq hκ0 hκ1 hC₀ _) (Nat.le_ceil _) (le_max_left _ _) hρ hQ hM' hM1'
      exact hflat (by omega) hδ0 (by linarith) hσ hp
  · -- few sites
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsmall : (n : ℝ) ≤ A * (Real.log n + Real.log (1 / δ)) := by
      by_contra hcon
      push Not at hcon
      exact hbig ⟨by exact_mod_cast (hcL.trans hcon.le), by exact_mod_cast (hcK.trans hcon.le)⟩
    have hnB : (n : ℝ) ≤ B * X := by
      refine ml_le_log_of_le hn0 hAM hX (hsmall.trans ?_)
      calc A * (Real.log n + Real.log (1 / δ)) ≤ A * (M * (Real.log n + X)) :=
            mul_le_mul_of_nonneg_left hUM (by linarith)
        _ = A * M * (Real.log n + X) := by ring
        _ ≤ A * M * (1 + Real.log n + X) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hXτ : X ≤ Real.log (1 / kTheta 136 θ k) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hτ0 hτθ)
    refine aFwdLe_smallN_of_le hq (by omega) hΔ hgap hn hconn hc hc1 hτ0 (by linarith)
      (hnB.trans (mul_le_mul_of_nonneg_left hXτ hB0)) (le_trans ?_ hT')
    have h1 : W * Real.log (1 / kTheta 136 θ k) ≤ maK k * (T₂ + S) := by
      have h2 := mul_le_mul_of_nonneg_left hτK hW0
      have h3 := mul_le_mul_of_nonneg_left (by linarith : W * X ≤ T₂ + S) (by linarith : 0 ≤ maK k)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ mlSmallC q k Δ * (B + 1))
    have h3 : 0 ≤ (C1 + C2 + C3) * (T₂ + S) := by positivity
    rw [hC4]
    linarith

theorem matchedLogC_pos (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < pathGap q k) : 0 < matchedLogC q k := by
  have h := (matchedLog_middle hq hk hΔ (pathGapGe_pathGap q k)).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold matchedLogC
  positivity

/-- **Matched reduction with an additive `log n`, random edges of any connected graph, explicit constant.** -/
theorem randomEdgeMatchedLogConst : RandomEdgeMatchedLogConst := by
  intro q k hq hk n c θ G _ T₂ T hn hθ hθ4 hconn hc hS hT
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  obtain ⟨hC, hmid⟩ := matchedLog_middle hq (by omega : 2 ≤ k) hΔ (pathGapGe_pathGap q k)
  unfold matchedLogC at hT
  set C := mlMidC q k (pathGap q k)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hc1, hcE, -⟩ := hc.bounds hconn
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hA2 : AFwdLe (iidLawW n q (reW G) T₂) 2 θ := aFwdLe_iidLawW_of_sErrLe (by omega) hS
  have hX : 1 ≤ Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hW : 1 ≤ (reE G : ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]
    exact_mod_cast hcE
  have hWΛ : 0 ≤ (reE G : ℝ) / c * Real.log n := mul_nonneg (by linarith) (ma_log_n_nonneg n)
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  rcases hn.eq_or_lt with h2 | h3
  · -- two sites: one gate is Haar
    subst h2
    have hT2 : (1 : ℝ) ≤ T₂ := by
      exact_mod_cast one_le_of_parErrLe hq le_rfl hw0 hw1 (by linarith) (hA2 2 0 (by omega))
    have h5 : (((k - 1) * 2 + (k - 2) * 0 : ℕ) : ℝ) ≤ T := by
      refine le_trans ?_ hT
      have h6 : (2 : ℝ) ≤ (11 * 2 ^ k + 25 * (C + 1)) * ((T₂ : ℝ) + (reE G : ℝ) / c * Real.log ((2 : ℕ) : ℝ)) := by
        nlinarith
      have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ k)
      rw [Nat.mul_zero, Nat.add_zero, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast at h7 ⊢
      linarith
    refine sErrLe_iidLawW_of_blocks (iidLevelW hw0 hw1) hk (κ := 136) le_rfl hθ (by linarith)
      (fun m hm => ?_) (fun m hm p p' hp => ?_) (by exact_mod_cast h5)
    · refine sErrLe_mono (sErrLe_two_iidLawW_of_aFwdLe_at hw0 hw1 (aFwdLe_two hw1 1) (aFwdLe_two hw1 2) hm) ?_
      simpa using (kEpsTwo_mem (k := k) (κ := 136) le_rfl hθ (by linarith)).1.le
    · exact parErrLe_mono (aFwdLe_iidLawW_of_le hw0 hw1 (aFwdLe_two hw1 k) (by omega) p p' hp)
        (kTheta_pos (by norm_num) hθ k).le
  · have hlow : 1 / 24 * ((reE G : ℝ) / c) * Real.log (1 / θ) ≤ T₂ := by
      obtain ⟨-, A, hA, hA', hcard⟩ := hc
      exact graph_log_lower_of_parErrLe hq h3 hA hA' hcard hθ4 (hA2 2 0 (by omega))
    have he0 := maEps1_pos hθ hθ4 k
    have he1 : maEps1 θ k < 1 := maEps1_lt_one hθ hθ4 k
    have hL : ∀ m, maTL k T₂ θ ≤ m → SErrLe (iidLawW n q (reW G) m) 2 (kEpsTwo 136 θ k) := by
      intro m hm
      have h2 : AFwdLe (iidLawW n q (reW G) (maReps θ (maEps1 θ k) * T₂)) 2 (maEps1 θ k) := fun p p' hp =>
        parErrLe_mono (parErrLe_iidLawW_iterate hw0 hw1 (hA2 p p' hp) (one_le_maReps hθ hθ4 he0 he1) le_rfl)
          (maReps_spec hθ hθ4 he0 le_rfl)
      exact sErrLe_mono (sErrLe_two_iidLawW_of_aFwdLe_at hw0 hw1 (aFwdLe_mono_k h2 (by omega)) h2
        (by unfold maTL at hm; omega)) (maEps1_level hθ hθ4 k)
    have hTL := maTL_le hk hθ hθ4 T₂
    set W : ℝ := (reE G : ℝ) / c with hWdef
    set S : ℝ := (T₂ : ℝ) + W * (Real.log n + Real.log (1 / θ)) with hSdef
    have hWX : 1 ≤ W * Real.log (1 / θ) := one_le_mul_of_one_le_of_one_le hW hX
    have hT₂0 : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
    have hSe : S = T₂ + W * Real.log n + W * Real.log (1 / θ) := by rw [hSdef]; ring
    have hS1 : 1 ≤ S := by linarith
    have hS25 : S ≤ 25 * (T₂ + W * Real.log n) := by linarith
    have hTM : (⌈C * S⌉₊ : ℝ) ≤ (C + 1) * (25 * (T₂ + W * Real.log n)) := by
      have h1 := ma_ceil_le (le_refl (C * S)) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hS25 (by linarith : 0 ≤ C + 1)
      linarith
    refine sErrLe_iidLawW_of_blocks (iidLevelW hw0 hw1) hk (κ := 136) le_rfl hθ (by linarith) hL
      (TM := ⌈C * S⌉₊) (fun m hm => ?_) ?_
    · refine hmid n c θ G T₂ m hn hθ hθ4 hconn hc.1 hc1 hcE (hA2 1 1 (by omega)) ((Nat.le_ceil _).trans ?_)
      exact_mod_cast (by omega : ⌈C * S⌉₊ ≤ m)
    · have h : (((k - 1) * maTL k T₂ θ + (k - 2) * ⌈C * S⌉₊ : ℕ) : ℝ) ≤ T := by
        refine le_trans ?_ hT
        have e1 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
        have e2 : ((k - 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 2
        have h1 := mul_le_mul e1 hTL (Nat.cast_nonneg _) (by linarith : (0 : ℝ) ≤ k)
        have h2 := mul_le_mul e2 hTM (Nat.cast_nonneg _) (by linarith : (0 : ℝ) ≤ k)
        have h3 : 0 ≤ (k : ℝ) * (11 * 2 ^ k * (W * Real.log n)) := by positivity
        push_cast
        linarith
      exact_mod_cast h

/-- **Matched reduction with an additive `log n`, random edges of any connected graph.** -/
theorem randomEdgeMatchedLog : RandomEdgeMatchedLog := fun q k hq hk =>
  ⟨matchedLogC q k, matchedLogC_pos hq (by omega) (pathGap_pos hq (by omega)), randomEdgeMatchedLogConst q k hq hk⟩

/-- **Matched reduction at any bounded degree, explicit constant.** -/
theorem randomEdgeMatchedDegAnyConst : RandomEdgeMatchedDegAnyConst := by
  intro q k D hq hk n θ G _ T₂ T hn hθ hθ4 hconn hD hS hT
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  refine randomEdgeMatchedLogConst q k hq hk n c θ G T₂ T hn hθ hθ4 hconn hc hS (le_trans ?_ hT)
  rw [matchedDegC, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (matchedLogC_pos hq (by omega) hΔ).le
  linarith [ml_div_mul_log_le hq hn hconn hc hD hθ hθ4 hS]

/-- **Matched reduction at any bounded degree.** -/
theorem randomEdgeMatchedDegAny : RandomEdgeMatchedDegAny := fun q k D hq hk =>
  ⟨matchedDegC q k D, mul_pos (matchedLogC_pos hq (by omega) (pathGap_pos hq (by omega))) (by positivity),
    randomEdgeMatchedDegAnyConst q k D hq hk⟩

end StrongKDesign

end

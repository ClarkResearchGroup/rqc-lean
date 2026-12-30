import Misc.Designs.Sharpenings.StrongAdditiveUniform.Circuit
import Misc.Designs.Sharpenings.StrongAdditiveUniform.BellWalk
import Misc.Designs.Sharpenings.PairsLargeK.Decay
import Misc.Designs.Sharpenings.PairsLargeK.Ordinary
import Misc.Designs.Sharpenings.PairsLargeK.PathBlock
import Misc.Designs.Sharpenings.PairsLargeK.Constants
import Misc.Designs.Sharpenings.PairsLargeK.Proof

/-!
# Random pairs: entropy decay to `e n`, with no `log n` in the time scale

The hypotheses `EntropyDecays` and `EntropyDecaysFwd` of the shared argument for gates on uniformly random pairs. The target
is the relative entropy `e n`, so the cap on the Bell weights is needed only on `ℓ = O(k + log (1/e))` sites and
`T₀ = O(n k log (2k) (k + log (1/e)))` gates suffice.

## Main results

* `pairEnt_qsec`: the mixed sectors, from a cap on the Bell weights;
* **`exists_entropyDecays_pairCircuit`**: both properties of `pairCircuit`, with a constant that depends on `q` only.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd Rqc.Weingarten
open Rqc hiding Reg UG embedGate

section

variable {n q r r' k : ℕ} {γ t : ℝ} {α : Type} [Fintype α] [DecidableEq α]

local notation "Kn" => (⊤ : SimpleGraph (Fin n))

/-- The numerical part of the decay: the bound of `close_mono` is at most `t ≤ n` after `(11/5) c n log(n rsBk / t)`
gates. -/
theorem pairEnt_final_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 15 ≤ n) (ht : 0 < t) (htn : t ≤ n) {c x₀ β b w : ℝ}
    (hc : 20 ≤ c) (hxX : x₀ ≤ 2 * ((n : ℝ) * k) * Real.log q) (hβ : β ≤ 1 / 6000) (hb0 : 0 ≤ b)
    (hb : b ≤ rsBk q k) {T : ℕ} (hT : 11 / 5 * c * n * Real.log (n * rsBk q k / t) ≤ T)
    (h : w * (∑ s ∈ range (T + 1), (1 + 47 / (100 * c) / n) ^ s) ≤
      20 * 2 * (c * n * x₀ + β * ((n : ℝ) / mqB q k γ * (10 * n * b)) +
        β * ((n : ℝ) / mqB q k γ * (b * ((mqL n q k γ t : ℝ) + 1) / (q : ℝ) ^ mqL n q k γ t)) *
          ∑ s ∈ range (T + 1), (1 + 47 / (100 * c) / n) ^ s)) : w ≤ t := by
  have hnR : (15 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlq := rs_log_q_nonneg hq
  have hbk := two_le_rsBk hq k
  set R := rsBk q k with hR
  have hkR' : 1000 * (k * Real.log q) ≤ R := by
    rw [hR]
    unfold rsBk rsB0 rsR
    have : 0 ≤ (k : ℝ) * Real.log q := by positivity
    linarith
  have hB1 : (1 : ℝ) ≤ mqB q k γ := by
    exact_mod_cast (show 1 ≤ mqB q k γ from le_trans (by norm_num) (five_le_mqB q k γ))
  have hnB : (n : ℝ) / mqB q k γ ≤ n := div_le_self hn0.le hB1
  have hnB0 : 0 ≤ (n : ℝ) / mqB q k γ := by positivity
  set v : ℝ := 47 / (100 * c) / n with hvdef
  have hv0 : 0 < v := by positivity
  have hcv : c * n * v = 47 / 100 := by rw [hvdef]; field_simp
  have hv1 : v ≤ 1 / 600 := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hc hnR (by norm_num) (by linarith)) hv0.le
    linarith
  set G := ∑ s ∈ range (T + 1), (1 + v) ^ s with hG
  have hG1 : 1 ≤ G := by
    have h1 := single_le_sum (f := fun s => (1 + v) ^ s) (fun s _ => by positivity) (mem_range.2 (Nat.succ_pos T))
    simpa using h1
  -- the part that does not decay
  have h1 : β * ((n : ℝ) / mqB q k γ * (b * ((mqL n q k γ t : ℝ) + 1) / (q : ℝ) ^ mqL n q k γ t)) ≤ t / 6000 := by
    have h5 := mq_term2 (k := k) (γ := γ) (n := n) (by omega) hq ht
    have h40 := forty_le_mqM (k := k) (γ := γ) (by omega : 1 ≤ q)
    set S := ((mqL n q k γ t : ℝ) + 1) / (q : ℝ) ^ mqL n q k γ t with hS
    have hS0 : 0 ≤ S := by positivity
    have h6 : (n : ℝ) / mqB q k γ * (b * ((mqL n q k γ t : ℝ) + 1) / (q : ℝ) ^ mqL n q k γ t) ≤ n * (R * S) := by
      rw [mul_div_assoc, ← hS]
      exact mul_le_mul hnB (mul_le_mul_of_nonneg_right hb hS0) (mul_nonneg hb0 hS0) hn0.le
    have h7 : (n : ℝ) * (R * S) ≤ t := by
      have h0 : 0 ≤ (n : ℝ) * (R * S) := mul_nonneg hn0.le (mul_nonneg (by linarith) hS0)
      have h8 := mul_nonneg h0 (show 0 ≤ mqM q k γ by linarith)
      linarith
    calc _ ≤ 1 / 6000 * t := mul_le_mul hβ (h6.trans h7) (mul_nonneg hnB0 (by rw [mul_div_assoc]; positivity))
            (by norm_num)
      _ = t / 6000 := by ring
  -- the part that decays
  have hX : n * R / t ≤ (1 + v) ^ T := by
    have hX0 : 0 < n * R / t := div_pos (mul_pos hn0 (by linarith)) ht
    rw [← Real.log_le_log_iff hX0 (by positivity), Real.log_pow]
    have h2 : v * (599 / 600) ≤ Real.log (1 + v) := by
      have h := Real.one_sub_inv_le_log_of_pos (x := 1 + v) (by linarith)
      have e : 1 - (1 + v)⁻¹ = v / (1 + v) := by field_simp; ring
      rw [e] at h
      refine le_trans ?_ h
      rw [le_div_iff₀ (by linarith)]
      have h9 := mul_nonneg hv0.le (sub_nonneg.2 hv1)
      linarith
    have hl0 : 0 ≤ Real.log (n * R / t) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ ht, one_mul]
      exact htn.trans (le_mul_of_one_le_right hn0.le (by linarith only [hbk]))
    have h3 := mul_le_mul_of_nonneg_right hT (show 0 ≤ v * (599 / 600) by positivity)
    have e : 11 / 5 * c * n * Real.log (n * R / t) * (v * (599 / 600)) =
        11 / 5 * (599 / 600) * (c * n * v) * Real.log (n * R / t) := by ring
    rw [e, hcv] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) T)
    linarith
  have hGv : G * v = (1 + v) ^ (T + 1) - 1 := by
    have h := geom_sum_mul (1 + v) (T + 1)
    rw [add_sub_cancel_left] at h
    exact h
  have hGX : n * R / t - 1 ≤ G * v := by
    have h2 : (1 + v) ^ T ≤ (1 + v) ^ (T + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ T)
    linarith
  have hGt : n * R - t ≤ t * (G * v) := by
    have h2 := mul_le_mul_of_nonneg_left hGX ht.le
    rwa [mul_sub, mul_div_cancel₀ _ ht.ne', mul_one] at h2
  have h2 : (c * n * x₀ + β * ((n : ℝ) / mqB q k γ * (10 * n * b))) * v ≤ n * R / 500 := by
    have h3 := mul_le_mul_of_nonneg_left hxX (show 0 ≤ c * n * v by positivity)
    have h4 : β * ((n : ℝ) / mqB q k γ * (10 * n * b)) ≤ 1 / 6000 * (n * (10 * n * R)) := by
      refine mul_le_mul hβ (mul_le_mul hnB ?_ (by positivity) hn0.le) (by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    have h5 : (n : ℝ) * v ≤ 1 / 40 := by
      have h6 := mul_le_mul_of_nonneg_right hc (show 0 ≤ (n : ℝ) * v by positivity)
      linarith
    have h6 := mul_le_mul_of_nonneg_right h4 hv0.le
    have h7 : 0 ≤ (n : ℝ) * R := mul_nonneg hn0.le (by linarith)
    have h8 := mul_le_mul_of_nonneg_left h5 h7
    have h9 := mul_le_mul_of_nonneg_left hkR' hn0.le
    rw [hcv] at h3
    have e1 : c * n * x₀ * v = c * n * v * x₀ := by ring
    rw [add_mul, e1, hcv]
    linarith
  have hnR2 : 690 * t ≤ n * R := by
    have hlq2 : (69 : ℝ) / 100 ≤ Real.log q := by
      have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ q by exact_mod_cast hq)
      linarith only [h, Real.log_two_gt_d9]
    have h1 : 69 / 100 ≤ (k : ℝ) * Real.log q := by
      have h := mul_le_mul hkR hlq2 (by norm_num) (by positivity)
      linarith only [h]
    have h2 : (690 : ℝ) ≤ R := by linarith only [h1, hkR']
    have h3 := mul_le_mul htn h2 (by norm_num) hn0.le
    linarith only [h3]
  have h3 := mul_le_mul_of_nonneg_right h hv0.le
  have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ G * v by positivity)
  have hGv0 : 0 < G * v := by positivity
  refine le_of_mul_le_mul_right ?_ hGv0
  linarith

/-- **Decay of the mixed-sector entropy along uniformly random pairs, from a cap on the Bell weights.** If the weights of
the Bell pairs on at most `mqL` sites stay at most three times the uniform ones after `a` gates, then after
`(11/5) c n log(n rsBk / t)` further gates the relative entropy to the Haar average is at most `t ≤ n`. -/
theorem pairEnt_qsec (hq : 2 ≤ q) (hk : 2 ≤ k) (hγ : 0 < γ) (hgap : PathGapGe q k γ)
    (hrk : (r + 1) + (r' + 1) ≤ k) (ht : 0 < t) (htn : t ≤ n) (hB3 : 3 * mqB q k γ ≤ n) (hLn : mqL n q k γ t ≤ n)
    {c : ℝ} (hc : 20 ≤ c) (hstat : StaticLe n q k (mqB q k γ) c) {a : ℕ}
    {ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcap0 : ∀ (s : ℕ) (S : Finset (Fin n)), S.card ≤ mqL n q k γ t →
      (bellK α S * annChanW (r + 1) (r' + 1) α (reW Kn) s
        (annChanW (r + 1) (r' + 1) α (reW Kn) a (Rqc.mixId δ ρ₀))).trace.re ≤ 3 * bellU q S)
    {T : ℕ} (hT : 11 / 5 * c * n * Real.log (n * rsBk q k / t) ≤ T) :
    Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW Kn) (a + T) (Rqc.mixId δ ρ₀))
      (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW Kn) (a + T) (Rqc.mixId δ ρ₀))) ≤ t := by
  have hq1 : 1 ≤ q := by omega
  set B := mqB q k γ with hBdef
  set L := mqL n q k γ t with hLdef
  have h5 : 5 ≤ B := five_le_mqB q k γ
  have hB1 : 1 ≤ B := by omega
  have hBL : 3 * B < L := three_mqB_lt_mqL n q k γ t
  have hn2 : 2 ≤ n := by omega
  have hn : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB1
  have hlq := rs_log_q_nonneg hq
  have hw0 := reW_nonneg Kn
  have hw1 : ∑ e, reW Kn e = 1 := sum_reW (reE_top_pos hn2)
  -- the averaged states
  set σ₀ := annChanW (r + 1) (r' + 1) α (reW Kn) a (Rqc.mixId δ ρ₀) with hσ₀
  have hpd₀ : σ₀.PosDef := posDef_annChanW _ _ α _ hw0 hw1 a (Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ0 hδ1)
  have htr₀ : σ₀.trace.re = 1 := by
    rw [hσ₀, trace_annChanW _ _ α _ hw1]
    exact Rqc.re_trace_mixId hρ₀.2 δ
  set σ : ℕ → Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ := fun s =>
    annChanW (r + 1) (r' + 1) α (reW Kn) s σ₀ with hσ
  have hpd : ∀ s, (σ s).PosDef := fun s => posDef_annChanW _ _ α _ hw0 hw1 s hpd₀
  have htr : ∀ s, (σ s).trace.re = 1 := fun s => by
    simp only [hσ]
    rw [trace_annChanW _ _ α _ hw1]
    exact htr₀
  have hsucc : ∀ s, σ (s + 1) = avgGateCEw (r + 1) (r' + 1) α (reW Kn) (σ s) := fun s =>
    annChanW_succ _ _ α _ s σ₀
  have hcap : ∀ (s : ℕ) (S : Finset (Fin n)), S.card ≤ L → (bellK α S * σ s).trace.re ≤ 3 * bellU q S := hcap0
  have hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (3 * B) := by
    have h1 := le_pow_pfW hq k
    have h2 : q ^ pfW q k ≤ q ^ (3 * B) :=
      Nat.pow_le_pow_right (by omega) (by have := pfW_le_mqB q k γ; omega)
    have h3 : 2 * ((r + 1) + (r' + 1)) ≤ 896 * k ^ 2 := by nlinarith
    exact h3.trans (h1.trans h2)
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 3 * B)
    (by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨E, -, hE⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 2)
    (by rw [card_univ, Fintype.card_fin]; omega)
  -- the sequences
  set x : ℕ → ℝ := fun s => Rqc.Drel (σ s) (haarCE (r + 1) (r' + 1) α (σ s)) with hxdef
  set y : ℕ → ℝ := fun s => staticY (r + 1) (r' + 1) α B (σ s) with hydef
  set X : ℕ → ℝ := fun s => symAvg E fun S => Rqc.Drel (σ s) (latIndepCE (r + 1) (r' + 1) α S (σ s)) with hXdef
  set b := sdB q k r r' with hbdef
  set bL := b * ((L : ℝ) + 1) / (q : ℝ) ^ L with hbLdef
  set M : ℕ → ℝ := pairCount n q k γ b X with hMdef
  set Z : ℕ → ℝ := fun s => (n : ℝ) / B * (bL + M s) with hZdef
  set β := lem7C q r r' (3 * B) / (q : ℝ) ^ (3 * B) with hβdef
  set C := matchCountC q γ * (k : ℝ) ^ 2 with hCdef
  have hb0 : 0 ≤ b := sdB_nonneg hq k r r'
  have hbL0 : 0 ≤ bL := by rw [hbLdef]; positivity
  have hC0 : 0 ≤ C := mul_nonneg (matchCountC_nonneg hq γ) (by positivity)
  have hβ0 : 0 ≤ β := div_nonneg (lem7C_nonneg hq1 _ _ _) (by positivity)
  have hc0 : 0 ≤ c := by linarith
  have hsmall := mq_small (γ := γ) (r := r) (r' := r') hq hk hrk
  rw [← hBdef, ← hβdef, ← hCdef] at hsmall
  have hβC : 0 ≤ β * C := mul_nonneg hβ0 hC0
  have hβle : β ≤ 1 / 6000 := by nlinarith only [hsmall, hβC]
  have hβA : β * C ≤ 1 / 6000 := by nlinarith only [hsmall, hβ0]
  -- the rate
  set mu := 47 / (100 * c) with hmudef
  have hmu0 : 0 < mu := by positivity
  have hcmu : c * mu = 47 / 100 := by rw [hmudef]; field_simp
  have hmu40 : mu ≤ 1 / 40 := by
    have h := mul_le_mul_of_nonneg_right hc hmu0.le
    linarith
  set ω := 1 + mu / n with hωdef
  have hmun : mu / n ≤ 1 / 40 := (div_le_self hmu0.le hnR).trans hmu40
  have hmun0 : 0 ≤ mu / n := by positivity
  have hω0 : 0 ≤ ω := by linarith
  -- the hypotheses of the closing recursion
  have hanti : ∀ s, x (s + 1) ≤ x s := fun s => by
    have h := Drel_haarCE_avgGateCEw_le (r + 1) (r' + 1) α (reW Kn) hw0 hw1 (hpd s) (htr s)
    rw [← hsucc] at h
    exact h.trans (sub_le_self _ (gAvgW_nonneg _ _ α _ hw0 (hpd s) (htr s)))
  have hx0' : ∀ s, 0 ≤ x s := fun s =>
    (isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α).Drel_nonneg_of_posDef (hpd s)
  have hy0' : ∀ s, 0 ≤ y s := fun s =>
    mul_nonneg (by positivity) (setAvg_nonneg fun S _ => Drel_latIndepCE_nonneg' (hpd s) (htr s) S)
  have hX0 : ∀ s, 0 ≤ X s := fun s => relabAvg_nonneg fun π => Drel_latIndepCE_nonneg' (hpd s) (htr s) _
  have hM0 : ∀ s, 0 ≤ M s := pairCount_nonneg hq hn2 hb0 hX0
  have hXy : ∀ s, X s ≤ (B : ℝ) / n * y s := by
    intro s
    have h := setAvg_two_le_staticY (p := r + 1) (p' := r' + 1) (α := α) hq1 hB1 hB3 (hpd s) (htr s)
    rw [← hE, setAvg_eq_symAvg] at h
    exact h
  have hxy : ∀ s, x s ≤ 2 * y s := fun s =>
    Drel_haarCE_le_two_mul_staticY (B := B) hq hrk (pfW_le_mqB q k γ) hB3 (hpd s) (htr s)
  have hZs : ∀ s, staticZ (r + 1) (r' + 1) α B (σ s) ≤ β * Z s := by
    intro s
    refine (staticZ_le_symAvg hq k hd (hpd s) (htr s) hA).trans (mul_le_mul_of_nonneg_left ?_ hβ0)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pairCount_bound hq hγ hgap hrk hn2 hpd₀ htr₀ hLn hcap hE s A (by omega)
  have hstatic : ∀ s, y s ≤ c * n * (x s - x (s + 1)) + β * Z s := by
    intro s
    have h1 := hstat.staticY_le_drop hc0 (by omega) hrk hn2 (hpd s) (htr s)
    rw [← hsucc] at h1
    exact h1.trans (add_le_add le_rfl (hZs s))
  have hlam0 := stepLam_eighth_pos hq
  have hlam9 := stepLam_eighth_le hq
  have hcount : ∀ T, ∑ t ∈ range (T + 1), (1 + mu / n) ^ t * Z t ≤
      (n : ℝ) / B * (10 * n * b) + (n : ℝ) / B * bL * ∑ t ∈ range (T + 1), (1 + mu / n) ^ t +
        10 * ω * C * ∑ t ∈ range T, (1 + mu / n) ^ t * y t := by
    intro T
    rw [← hωdef]
    set g : ℝ := 1 - 2 * (1 - stepLam q (1 / 8)) / n with hg
    have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hg0 : 0 ≤ g := by
      rw [hg, sub_nonneg, div_le_one hn0]
      linarith
    have hωg : ω * g ≤ 1 - 1 / (10 * n) := by
      have h1 : 2 / 10 / (n : ℝ) ≤ 2 * (1 - stepLam q (1 / 8)) / n :=
        div_le_div_of_nonneg_right (by linarith) hn0.le
      have h2 : g ≤ 1 - 2 / 10 / n := by linarith
      have h3 : mu / n ≤ 1 / 40 / n := div_le_div_of_nonneg_right hmu40 hn0.le
      have h4 : ω * g ≤ (1 + 1 / 40 / n) * (1 - 2 / 10 / n) :=
        mul_le_mul (by linarith) h2 hg0 (by positivity)
      refine h4.trans ?_
      have h5 : 0 ≤ 1 / (n : ℝ) := by positivity
      have e1 : (1 : ℝ) / 40 / n = 1 / 40 * (1 / n) := by ring
      have e2 : (2 : ℝ) / 10 / n = 2 / 10 * (1 / n) := by ring
      have e3 : 1 / (10 * (n : ℝ)) = 1 / 10 * (1 / n) := by field_simp
      rw [e1, e2, e3]
      nlinarith only [h5]
    have h := sum_pow_rec_le (M := M) (X := X) (g := g) (c := C / n) (b := b) (ω := ω) (d := 1 / (10 * n)) hM0 le_rfl
      (fun s => le_rfl) hω0 hg0 (by positivity) hωg T
    have hsX : ∑ t ∈ range T, ω ^ t * X t ≤ (B : ℝ) / n * ∑ t ∈ range T, ω ^ t * y t := by
      rw [mul_sum]
      refine sum_le_sum fun t _ => ?_
      exact (mul_le_mul_of_nonneg_left (hXy t) (pow_nonneg hω0 t)).trans (le_of_eq (by ring))
    have h2 : ∑ t ∈ range (T + 1), ω ^ t * M t ≤
        10 * n * b + 10 * ω * C * ((B : ℝ) / n * ∑ t ∈ range T, ω ^ t * y t) := by
      refine h.trans ?_
      have h3 := mul_le_mul_of_nonneg_left hsX (show 0 ≤ 10 * ω * C by positivity)
      refine le_trans (le_of_eq ?_) (add_le_add le_rfl h3)
      field_simp
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (n : ℝ) / B by positivity)
    have e1 : ∑ t ∈ range (T + 1), ω ^ t * Z t =
        (n : ℝ) / B * bL * ∑ t ∈ range (T + 1), ω ^ t + (n : ℝ) / B * ∑ t ∈ range (T + 1), ω ^ t * M t := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      simp only [hZdef]
      ring
    have e2 : (n : ℝ) / B * (10 * n * b + 10 * ω * C * ((B : ℝ) / n * ∑ t ∈ range T, ω ^ t * y t)) =
        (n : ℝ) / B * (10 * n * b) + 10 * ω * C * ∑ t ∈ range T, ω ^ t * y t := by
      field_simp
    rw [e2] at h4
    rw [e1]
    linarith
  have key := close_mono (x := x) (y := y) (Z := Z) (a := c * n) (β := β) (C0 := 2) (K := 10 * ω * C)
    (F0 := (n : ℝ) / B * (10 * n * b)) (F1 := (n : ℝ) / B * bL) (v := mu / n) (by positivity) hβ0 zero_le_two
    (by positivity) (by positivity) hy0' hanti hxy hstatic T (hx0' _) (hcount T) (by
      have h1 := mul_le_mul_of_nonneg_left (show ω ≤ 2 by linarith) hβC
      have e : β * (10 * ω * C) + c * n * 2 * (mu / n) = 10 * (β * C * ω) + 2 * (c * mu) := by field_simp
      rw [e, hcmu]
      linarith)
  have hxX : x 0 ≤ 2 * ((n : ℝ) * k) * Real.log q := by
    have h := Drel_haarCE_le_index_n (r + 1) (r' + 1) α hq1 (hpd 0) (htr 0)
    have h1 : ((n * ((r + 1) + (r' + 1)) : ℕ) : ℝ) ≤ (n : ℝ) * k := by exact_mod_cast Nat.mul_le_mul_left n hrk
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hlq)
  rw [annChanW_add]
  exact pairEnt_final_le (γ := γ) hq (by omega) (by omega) ht htn hc hxX hβle hb0 (seed_le_rsBk hq hrk) hT key

end

/-! ## The constants -/

variable {n q k : ℕ}

/-- The static constant of the blocks of size `3 mqB` at the path gap `1/5` is at most `3085 k log (2k)`. -/
theorem pairEnt_static_le (hq : 2 ≤ q) (hk : 2 ≤ k) :
    3 * (22 / 7 * ((k : ℝ) * (3 * mqB q k (1 / 5))) + 27) ≤ 3085 * ((k : ℝ) * Real.log (2 * k)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by linarith only [hk']
  have hL : 1.386 ≤ Real.log (2 * k) := by
    have h := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ 2 * k by linarith only [hk'])
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith only [h, e, Real.log_two_gt_d9]
  have hP : 2.77 ≤ (k : ℝ) * Real.log (2 * k) := by
    have h := mul_le_mul hk' hL (by norm_num) hk0
    linarith only [h]
  have h := mul_le_mul_of_nonneg_left (mqB_fifth_le hq hk) hk0
  linarith only [h, hP]

/-- The block length and the cutoff are linear in `k + log (1/e)`. -/
theorem pairEnt_block_cut_le {e : ℝ} (hq : 2 ≤ q) (hk : 2 ≤ k) (he : 0 < e) (he1 : e ≤ 1) (hn : 1 ≤ n) :
    ((3 * mqB q k (1 / 5) : ℕ) : ℝ) ≤ 1500 * (k + Real.log (1 / e)) ∧
      (mqL n q k (1 / 5) (e * n) : ℝ) ≤ 1500 * (k + Real.log (1 / e)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith only [hk']
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hy : 0 ≤ Real.log (1 / e) := Real.log_nonneg (one_le_one_div he he1)
  have hlk0 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hlk : Real.log k ≤ k := Real.log_le_self hk0.le
  have hl2k : Real.log (2 * k) ≤ 2 * k := Real.log_le_self (by positivity)
  have hx : 2 / 3 ≤ Real.log q := by
    have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ q by exact_mod_cast hq)
    linarith only [h, Real.log_two_gt_d9]
  have hx0 : 0 < Real.log q := by linarith only [hx]
  have hB := mqB_fifth_le hq hk
  refine ⟨by push_cast; linarith only [hB, hl2k, hy, hk'], ?_⟩
  set W := 97 + 3 * Real.log k + 3 * Real.log q + Real.log (1 / e) with hW
  have hW0 : 0 ≤ W := by linarith only [hW, hlk0, hx0, hy]
  have hV := mqV_pos (k := k) (γ := 1 / 5) hq
  have hWle : Real.log (2 * n * mqV q k (1 / 5) / (e * n)) ≤ W := by
    have e1 : 2 * (n : ℝ) * mqV q k (1 / 5) / (e * n) = 2 * mqV q k (1 / 5) * (1 / e) := by field_simp
    rw [e1, Real.log_mul (by positivity) (by positivity), Real.log_mul two_ne_zero hV.ne']
    linarith only [hW, log_mqV_fifth hq hk, Real.log_two_lt_d9]
  have h := mqL_le_of_log hq hW0 hWle
  have h1 : W / Real.log q ≤ 3 / 2 * (97 + 3 * Real.log k + Real.log (1 / e)) + 3 := by
    rw [div_le_iff₀ hx0]
    have h2 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 3 / 2 * (97 + 3 * Real.log k + Real.log (1 / e)) by
      linarith only [hlk0, hy])
    linarith only [h2, hW]
  linarith only [h, h1, hB, hl2k, hlk, hy, hk']

/-- The two gate counts, for the mixed sectors and for copies of one kind, are at most `250000 (1 + log q) n k log (2k)
(k + log (1/e))`. -/
theorem pairEnt_time_le {e c : ℝ} (hq : 2 ≤ q) (hk : 2 ≤ k) (he : 0 < e) (he1 : e ≤ 1) (hn : 2 ≤ n) (hc : 0 ≤ c)
    (hcP : c ≤ 3085 * ((k : ℝ) * Real.log (2 * k))) :
    11 / 5 * c * n * Real.log (n * rsBk q k / (e * n)) ≤
        250000 * (1 + Real.log q) * n * ((k : ℝ) * Real.log (2 * k)) * (k + Real.log (1 / e)) ∧
      (1 + 2 * c * n) * Real.log (2 * n * k * Real.log q / (e * n)) ≤
        250000 * (1 + Real.log q) * n * ((k : ℝ) * Real.log (2 * k)) * (k + Real.log (1 / e)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith only [hk']
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hy : 0 ≤ Real.log (1 / e) := Real.log_nonneg (one_le_one_div he he1)
  have hlk : Real.log k ≤ k := Real.log_le_self hk0.le
  have hx0 : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hlx : Real.log (Real.log q) ≤ Real.log q := Real.log_le_self hx0.le
  have hL : 1 ≤ Real.log (2 * k) := by
    have h := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ 2 * k by linarith only [hk'])
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith only [h, e, Real.log_two_gt_d9]
  set x := Real.log q with hxd
  set y := Real.log (1 / e) with hyd
  set P := (k : ℝ) * Real.log (2 * k) with hPd
  have hP : 2 ≤ P := by
    have h := mul_le_mul hk' hL (by norm_num) hk0.le
    linarith only [h, hPd]
  set D := (k : ℝ) + y with hD
  have hD2 : 2 ≤ D := by linarith only [hD, hk', hy]
  have hxD := mul_le_mul_of_nonneg_left hD2 hx0.le
  have hnP : 0 ≤ (n : ℝ) * P := mul_nonneg hn0.le (by linarith only [hP])
  have hnP4 : 4 ≤ (n : ℝ) * P := by
    have h := mul_le_mul hn' hP (by norm_num) hn0.le
    linarith only [h]
  have hD0 : 0 ≤ D := by linarith only [hD2]
  have h1D : 0 ≤ (1 + x) * D := mul_nonneg (by linarith only [hx0]) hD0
  constructor
  · have hbk0 := two_le_rsBk hq k
    have hbk : Real.log (rsBk q k) ≤ 69 + k + x := by
      have h1 : rsBk q k ≤ 2 ^ 99 * (k * q) := (rsBk_le hq hk).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (one_add_log_cast_le hq) hk0.le) (by positivity))
      have h := Real.log_le_log (by linarith only [hbk0]) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hk0.ne' hq0.ne', Real.log_pow, ← hxd] at h
      push_cast at h
      linarith only [h, hlk, Real.log_two_lt_d9]
    have e1 : (n : ℝ) * rsBk q k / (e * n) = rsBk q k * (1 / e) := by field_simp
    have hlog : Real.log (n * rsBk q k / (e * n)) ≤ (36 + x) * D := by
      rw [e1, Real.log_mul (by linarith only [hbk0]) (by positivity), ← hyd]
      linarith only [hbk, hxD, hD, hD2, hy, hk', hx0]
    have h1 : 11 / 5 * c * n * Real.log (n * rsBk q k / (e * n)) ≤ 11 / 5 * (3085 * P) * n * ((36 + x) * D) := by
      refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcP (by norm_num)) hn0.le) (mul_nonneg (by linarith only [hx0]) hD0)
    have h2 : (36 + x) * D ≤ 36 * ((1 + x) * D) := by
      have h := mul_nonneg hx0.le hD0
      linarith only [h]
    have h3 := mul_le_mul_of_nonneg_left h2 hnP
    have h4 := mul_nonneg hnP h1D
    linarith only [h1, h3, h4]
  · have e1 : 2 * (n : ℝ) * k * x / (e * n) = 2 * k * x * (1 / e) := by field_simp
    have hlog : Real.log (2 * n * k * x / (e * n)) ≤ (2 + x) * D := by
      rw [e1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hx0.ne',
        Real.log_mul two_ne_zero hk0.ne', ← hyd]
      have h := mul_nonneg hx0.le hD0
      linarith only [hlk, hlx, hxD, hD, hy, hk', Real.log_two_lt_d9, h]
    have hcn : 1 + 2 * c * n ≤ 6171 * (n * P) := by
      have h := mul_le_mul_of_nonneg_right hcP hn0.le
      linarith only [h, hnP4]
    have h1 : (1 + 2 * c * n) * Real.log (2 * n * k * x / (e * n)) ≤ 6171 * (n * P) * ((2 + x) * D) := by
      refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right hcn (mul_nonneg (by linarith only [hx0]) hD0)
    have h2 : (2 + x) * D ≤ 2 * ((1 + x) * D) := by
      have h := mul_nonneg hx0.le hD0
      linarith only [h]
    have h3 := mul_le_mul_of_nonneg_left h2 hnP
    have h4 := mul_nonneg hnP h1D
    linarith only [h1, h3, h4]

/-! ## The two properties -/

/-- **Entropy decay of random pairs to `e n`.** With a constant `C` that depends on `q` only: the cap on the Bell weights is
needed on at most `ℓ ≤ C (k + log (1/e))` sites, and `T₀ ≤ C n k log (2k) (k + log (1/e))` gates suffice. -/
theorem exists_entropyDecays_pairCircuit {q : ℕ} (hq : 2 ≤ q) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) (e : ℝ), 2 ≤ k → 0 < e → e ≤ 1 →
    ∀ (n : ℕ) (hn : 2 ≤ n), C * (k + Real.log (1 / e)) ≤ n → ∃ ℓ T₀ : ℕ, (ℓ : ℝ) ≤ C * (k + Real.log (1 / e)) ∧
      (T₀ : ℝ) ≤ C * n * (k * Real.log (2 * k)) * (k + Real.log (1 / e)) ∧
      (pairCircuit hn).EntropyDecays q k ℓ T₀ (e * n) ∧ (pairCircuit hn).EntropyDecaysFwd q k T₀ (e * n) := by
  have hx0 : 0 ≤ Real.log q := log_nonneg_of_two_le hq
  refine ⟨1000000 * (1 + Real.log q), by linarith only [hx0], fun k e hk he he1 n hn hnC => ?_⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hy : 0 ≤ Real.log (1 / e) := Real.log_nonneg (one_le_one_div he he1)
  have hD0 : 0 ≤ (k : ℝ) + Real.log (1 / e) := by linarith only [hk', hy]
  have hCD : 1500 * ((k : ℝ) + Real.log (1 / e)) ≤ 1000000 * (1 + Real.log q) * (k + Real.log (1 / e)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hx0]) hD0
  obtain ⟨hB, hL⟩ := pairEnt_block_cut_le (q := q) (n := n) hq hk he he1 (by omega)
  have hB3 : 3 * mqB q k (1 / 5) ≤ n := by exact_mod_cast hB.trans (hCD.trans hnC)
  have hLn : mqL n q k (1 / 5) (e * n) ≤ n := by exact_mod_cast hL.trans (hCD.trans hnC)
  set c := 3 * (22 / 7 * ((k : ℝ) * (3 * mqB q k (1 / 5))) + 27) with hc
  have hc20 : 20 ≤ c := by
    have : 0 ≤ (k : ℝ) * (3 * mqB q k (1 / 5)) := by positivity
    linarith only [this, hc]
  have hcP : c ≤ 3085 * ((k : ℝ) * Real.log (2 * k)) := pairEnt_static_le hq hk
  have hstat : StaticLe n q k (mqB q k (1 / 5)) c := staticLe_layers hq (by linarith only [five_le_mqB q k (1 / 5)]) hB3
  obtain ⟨ht1, ht2⟩ := pairEnt_time_le hq hk he he1 hn (by linarith only [hc20]) hcP
  set A := 250000 * (1 + Real.log q) * n * ((k : ℝ) * Real.log (2 * k)) * (k + Real.log (1 / e)) with hA
  have hL1 : 1 ≤ Real.log (2 * k) := by
    have h := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ 2 * k by linarith only [hk'])
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith only [h, e, Real.log_two_gt_d9]
  have hA1 : 1 ≤ A := by
    have h1 : 1 ≤ 250000 * (1 + Real.log q) := by linarith only [hx0]
    have h2 : (1 : ℝ) ≤ (k : ℝ) * Real.log (2 * k) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hk']) hL1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h1 (by linarith only [hn'])) h2) (by linarith only [hk', hy])
  have hTA : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
  have hgap : PathGapGe q k (1 / 5) := (pathGapGe_value hq k).mono (one_fifth_le_pathGapGe_value hq)
  have htn : e * n ≤ n := mul_le_of_le_one_left hn0.le he1
  have ht : 0 < e * n := mul_pos he hn0
  have hw : unifW n = reW (⊤ : SimpleGraph (Fin n)) := (me_reW_top hn).symm
  refine ⟨mqL n q k (1 / 5) (e * n), ⌈A⌉₊, hL.trans hCD, ?_, ?_, ?_⟩
  · have h1 := (Nat.ceil_lt_add_one (show 0 ≤ A by linarith only [hA1])).le
    have e1 : 1000000 * (1 + Real.log q) * n * ((k : ℝ) * Real.log (2 * k)) * (k + Real.log (1 / e)) = 4 * A := by
      rw [hA]; ring
    rw [e1]
    linarith only [h1, hA1]
  · intro r r' hrk α _ _ ρ₀ hρ₀ _ δ hδ0 hδ1 a hcap T hT
    have hcap0 : ∀ (s : ℕ) (S : Finset (Fin n)), S.card ≤ mqL n q k (1 / 5) (e * n) →
        (bellK α S * annChanW (r + 1) (r' + 1) α (reW (⊤ : SimpleGraph (Fin n))) s
          (annChanW (r + 1) (r' + 1) α (reW (⊤ : SimpleGraph (Fin n))) a (Rqc.mixId δ ρ₀))).trace.re ≤
            3 * bellU q S := by
      intro s S hS
      rw [← hw, ← ch_pairSL (q := q) (p := r + 1) (p' := r' + 1) (α := α) (T := s) hn, SiteLaw.re_trace_mul_ch]
      refine (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ ((pairSL hn s).wt_nonneg ω)).trans
        (by rw [← Finset.sum_mul, (pairSL hn s).wt_sum, one_mul])
      rw [← run_pairCircuit hn]
      exact hcap _ S hS
    have hT' : 11 / 5 * c * n * Real.log (n * rsBk q k / (e * n)) ≤ T :=
      ht1.trans (hTA.trans (by exact_mod_cast hT))
    have h := pairEnt_qsec (a := a) hq hk (by norm_num) hgap hrk ht htn hB3 hLn hc20 hstat hρ₀ hδ0 hδ1 hcap0 hT'
    rw [haarCE_annChanW _ _ α _ (sum_reW (reE_top_pos hn)), ← hw] at h
    rw [run_pairCircuit]
    exact h
  · intro p hp hpk α _ _ ρ₀ hρ₀ δ hδ0 hδ1 T hT
    have hpd := Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ0 hδ1
    have htr : (Rqc.mixId δ ρ₀).trace.re = 1 := Rqc.re_trace_mixId hρ₀.2 δ
    have hT' : (1 + 2 * c * n) * Real.log (2 * n * k * Real.log q / (e * n)) ≤ T :=
      ht2.trans (hTA.trans (by exact_mod_cast hT))
    have h := allToAll_Drel_ordinary (p := p) (p' := 0) (T := T) hq (by omega) (pfW_le_mqB q k (1 / 5)) hB3
      (by linarith only [hc20]) hstat ht hT' (Or.inr rfl) (by omega) (by omega) α htr hpd
    rw [haarCE_annChanW _ _ α _ (sum_reW (reE_top_pos hn)), ← hw] at h
    rw [run_pairCircuit]
    exact h

end StrongKDesign.UnifAdd

end

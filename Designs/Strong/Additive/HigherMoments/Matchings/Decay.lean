import Designs.Strong.Additive.HigherMoments.Matchings.Constants
import Designs.KCopies.Step7CloseRecursion.Close

/-!
# Random matchings: decay of the `Q`-sector entropy

The closing recursion for independent random matching layers. With `x_s = E D(ρ_{a+s}‖Eρ)` and
`y_s = E y(ρ_{a+s})`, `y = staticY`: `x_s ≤ 2 y_s` (`Drel_haarCE_le_two_mul_staticY`),
`y_{s+1} ≤ c k B (x_s − x_{s+1}) + E z(ρ_{a+s+1})` (`matchAvg_staticY_succ_le`), and `E z` is a convolution of earlier
`y` (`match_count_seed`). `sweep_close` gives the decay.

## Main results

* **`matchAvg_qsec`**: after a seed of `a` layers with `(1,1)` error `q^{−2 mqL}` and `T ≥ mqN` further layers, the
  average relative entropy of a regularised state of the `Q` sector to its Haar average is at most `t`.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q r r' k : ℕ} {γ t : ℝ} {α : Type} [Fintype α] [DecidableEq α]

/-- **Decay of the `Q`-sector entropy along random matching layers.** -/
theorem matchAvg_qsec (hq : 2 ≤ q) (hk : 2 ≤ k) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hrk : (r + 1) + (r' + 1) ≤ k)
    (ht : 0 < t) (hB3 : 3 * mqB q k γ ≤ n) (hLn : mqL n q k γ t ≤ n) {a : ℕ}
    (hW : ParErrLe (matchLaw n q a) 1 1 (1 / (q : ℝ) ^ (2 * mqL n q k γ t)))
    {ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : δ ≤ 1 / (q : ℝ) ^ (2 * mqL n q k γ t)) {T : ℕ} (hT : mqN n q k γ t ≤ T) :
    matchAvg n (a + T) (fun W => Rqc.Drel (chanList (r + 1) (r' + 1) α W (Rqc.mixId δ ρ₀))
      (haarCE (r + 1) (r' + 1) α (Rqc.mixId δ ρ₀))) ≤ t := by
  have hq1 : 1 ≤ q := by omega
  set B := mqB q k γ with hBdef
  set L := mqL n q k γ t with hLdef
  set σ := Rqc.mixId δ ρ₀ with hσ
  have hpd : σ.PosDef := Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ0 hδ1
  have htr : σ.trace.re = 1 := Rqc.re_trace_mixId hρ₀.2 δ
  have h5 : 5 ≤ B := five_le_mqB q k γ
  have hB1 : 1 ≤ B := by omega
  have hBL : 3 * B < L := three_mqB_lt_mqL n q k γ t
  have hn : 1 ≤ n := by omega
  have hlq := rs_log_q_nonneg hq
  have hpdl : ∀ l : List (Edge n), (chanList (r + 1) (r' + 1) α l σ).PosDef := fun l => posDef_chanList _ _ α l hpd
  have htrl : ∀ l : List (Edge n), (chanList (r + 1) (r' + 1) α l σ).trace.re = 1 := fun l => by
    rw [trace_chanList]; exact htr
  have hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (3 * B) := by
    have h1 := le_pow_pfW hq k
    have h2 : q ^ pfW q k ≤ q ^ (3 * B) :=
      Nat.pow_le_pow_right (by omega) (by have := pfW_le_mqB q k γ; omega)
    have h3 : 2 * ((r + 1) + (r' + 1)) ≤ 896 * k ^ 2 := by nlinarith
    exact h3.trans (h1.trans h2)
  set x : ℕ → ℝ := fun s => matchAvg n (a + s) fun W =>
    Rqc.Drel (chanList (r + 1) (r' + 1) α W σ) (haarCE (r + 1) (r' + 1) α σ) with hxdef
  set y : ℕ → ℝ := fun s => matchAvg n (a + s) fun W =>
    staticY (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α W σ) with hydef
  set b := sdB q k r r' with hbdef
  set bL := sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L with hbLdef
  set C := matchCountC q γ with hCdef
  set β := lem7C q r r' (3 * B) / (q : ℝ) ^ (3 * B) with hβdef
  set lam := matchDecay q with hlamdef
  set Z : ℕ → ℝ := fun s => (n : ℝ) / B * (bL + lam ^ s * b) +
    C * (k : ℝ) ^ 2 * ∑ j ∈ range s, lam ^ j * y (s - 1 - j) with hZdef
  set c := staticC q γ * k * B with hcdef
  have hb0 : 0 ≤ b := sdB_nonneg hq k r r'
  have hbL0 : 0 ≤ bL := by rw [hbLdef, ← hbdef]; positivity
  have hC0 : 0 ≤ C := matchCountC_nonneg hq γ
  have hβ0 : 0 ≤ β := div_nonneg (lem7C_nonneg hq1 _ _ _) (by positivity)
  have hlam0 : 0 < lam := matchDecay_pos hq
  have hlam1 : lam ≤ 19 / 20 := matchDecay_le hq
  have hc0 : 0 ≤ c := by
    have := staticC_nonneg hq1 γ
    positivity
  have hsmall := mq_small (γ := γ) (r := r) (r' := r') hq hk hrk
  rw [← hBdef, ← hβdef, ← hCdef] at hsmall
  have hβC : 0 ≤ β * (C * (k : ℝ) ^ 2) := mul_nonneg hβ0 (by positivity)
  have hβle : β ≤ 1 / 6000 := by nlinarith only [hsmall, hβC]
  have hβA : β * (C * (k : ℝ) ^ 2) ≤ 1 / 6000 := by nlinarith only [hsmall, hβ0]
  -- the rate
  have h40 := forty_le_mqM (k := k) (γ := γ) hq1
  have hMc : mqM q k γ = 10 * c + 40 := by rw [hcdef, hBdef]; rfl
  have hMpos : 0 < mqM q k γ := by linarith
  set mu := 1 / mqM q k γ with hmudef
  have hmu0 : 0 < mu := one_div_pos.2 hMpos
  have hmu40 : mu ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) h40
  have hcmu : c * mu ≤ 1 / 10 := by
    rw [hmudef, mul_one_div, div_le_iff₀ hMpos, hMc]
    linarith
  have hmulam : (1 + mu) * lam ≤ 41 / 40 * (19 / 20) :=
    mul_le_mul (by linarith) hlam1 hlam0.le (by norm_num)
  have hlo : (1 + mu) * lam < 1 := by linarith
  set D := 1 - (1 + mu) * lam with hDdef
  have hD : 21 / 800 ≤ D := by rw [hDdef]; linarith
  have hD0 : 0 < D := by linarith
  have hfac : (1 + mu) / D ^ 2 ≤ 1500 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (21 / 800 : ℝ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by norm_num) hD 2
    nlinarith only [h1, hmu40]
  have hfac0 : 0 ≤ (1 + mu) / D ^ 2 := by positivity
  -- the hypotheses of the closing recursion
  have hx0' : ∀ s, 0 ≤ x s := fun s => matchAvg_nonneg fun l => by
    have h := (isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α).Drel_nonneg_of_posDef (hpdl l)
    rwa [haarCE_chanList] at h
  have hyl : ∀ l : List (Edge n), 0 ≤ staticY (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α l σ) := fun l =>
    mul_nonneg (by positivity) (setAvg_nonneg fun A _ => Drel_latIndepCE_nonneg' (hpdl l) (htrl l) A)
  have hy0' : ∀ s, 0 ≤ y s := fun s => matchAvg_nonneg hyl
  have hanti : ∀ s, x (s + 1) ≤ x s := by
    intro s
    simp only [hxdef]
    rw [show a + (s + 1) = (a + s) + 1 by ring, matchAvg_succ_right]
    refine matchAvg_mono fun ω => ?_
    set l := matchSched ω
    refine (permAvg_mono fun π => ?_).trans (le_of_eq (permAvg_const _))
    have h := Drel_haarCE_chanList_le (p := r + 1) (p' := r' + 1) (α := α) (matchLayer π) (hpdl l).posSemidef (htrl l)
    rw [haarCE_chanList, haarCE_chanList] at h
    rw [chanList_append]
    exact h
  have hxy : ∀ s, x s ≤ 2 * y s := by
    intro s
    simp only [hxdef, hydef]
    rw [← matchAvg_const_mul]
    refine matchAvg_mono fun ω => ?_
    have h := Drel_haarCE_le_two_mul_staticY (B := B) hq hrk (pfW_le_mqB q k γ) hB3 (hpdl (matchSched ω))
      (htrl (matchSched ω))
    rwa [haarCE_chanList] at h
  have hstatic : ∀ s, y (s + 1) ≤ c * (x s - x (s + 1)) + β * Z (s + 1) := by
    intro s
    have h1 := matchAvg_staticY_succ_le (p := r + 1) (p' := r' + 1) (α := α) (B := B) hq1 hγ hgap (by omega) hrk hB1
      hB3 hpd htr (a + s)
    have h2 := match_count_seed (α := α) (B := B) hq hγ hgap hrk (L := L) (a := a) hLn hW hρ₀ hQ hδ0 hδ1 hδ hB1
      hBL hd (s + 1)
    rw [← hσ, show a + (s + 1) = (a + s) + 1 by ring] at h2
    refine h1.trans (add_le_add le_rfl ?_)
    exact h2
  have hZ : ∀ s, Z (s + 1) ≤ (n : ℝ) / B * b * lam ^ (s + 1) + (n : ℝ) / B * bL +
      ∑ j ∈ range (s + 1), ((j : ℝ) + 1) * lam ^ j *
        (C * (k : ℝ) ^ 2 * y (s - j) + 0 * (x (s - j) - x (s - j + 1))) := by
    intro s
    have h1 : C * (k : ℝ) ^ 2 * ∑ j ∈ range (s + 1), lam ^ j * y (s + 1 - 1 - j) ≤
        ∑ j ∈ range (s + 1), ((j : ℝ) + 1) * lam ^ j *
          (C * (k : ℝ) ^ 2 * y (s - j) + 0 * (x (s - j) - x (s - j + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Nat.add_sub_cancel, zero_mul, add_zero]
      have h0 : 0 ≤ C * (k : ℝ) ^ 2 * (lam ^ j * y (s - j)) :=
        mul_nonneg (by positivity) (mul_nonneg (by positivity) (hy0' _))
      have h2 := le_mul_of_one_le_left h0 (show (1 : ℝ) ≤ (j : ℝ) + 1 by
        have := Nat.cast_nonneg (α := ℝ) j
        linarith)
      exact h2.trans (le_of_eq (by ring))
    have e : (n : ℝ) / B * (bL + lam ^ (s + 1) * b) =
        (n : ℝ) / B * b * lam ^ (s + 1) + (n : ℝ) / B * bL := by ring
    simp only [hZdef]
    rw [e]
    exact add_le_add le_rfl h1
  have hT1 : 1 ≤ T := (one_le_mqN n q k γ t).trans hT
  have key := sweep_close (x := x) (y := y) (Z := Z) (a := c) (β := β) (C0 := 2) (A1 := C * (k : ℝ) ^ 2) (A2 := 0)
    (F0 := (n : ℝ) / B * b) (F1 := (n : ℝ) / B * bL) (lam := lam) (mu := mu)
    hc0 hβ0 zero_le_two (by positivity) le_rfl (by positivity) (mul_nonneg (by positivity) hbL0) hlam0.le hmu0 hlo
    hx0' hy0' hanti hxy hstatic hZ
    (by
      have h := mul_le_mul_of_nonneg_left hfac hβC
      rw [← hDdef]
      have e : β * ((1 + mu) / D ^ 2) * (C * (k : ℝ) ^ 2) = β * (C * (k : ℝ) ^ 2) * ((1 + mu) / D ^ 2) := by ring
      rw [e]
      linarith)
    (by
      rw [mul_zero, add_zero]
      have h1 := mul_le_mul_of_nonneg_left hmu40 (mul_nonneg hc0 hmu0.le)
      have e : c * (1 + mu) * 2 * mu = 2 * (c * mu) + 2 * (c * mu * mu) := by ring
      rw [e]
      linarith)
    hT1
  rw [← hDdef, mul_zero, add_zero] at key
  -- the initial values
  have hnB : (n : ℝ) / B ≤ n := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hB1)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxX : x 0 ≤ 2 * ((n : ℝ) * k) * Real.log q := by
    simp only [hxdef, add_zero]
    refine (matchAvg_mono (G := fun _ => 2 * ((n : ℝ) * k) * Real.log q) fun ω => ?_).trans
      (le_of_eq (matchAvg_const _))
    set l := matchSched ω
    have h := Drel_haarCE_le_index_n (r + 1) (r' + 1) α hq1 (hpdl l) (htrl l)
    rw [haarCE_chanList] at h
    have h1 : ((n * ((r + 1) + (r' + 1)) : ℕ) : ℝ) ≤ (n : ℝ) * k := by exact_mod_cast Nat.mul_le_mul_left n hrk
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hlq)
  have hyY : y 0 ≤ 6 * n * k * Real.log q := by
    simp only [hydef, add_zero]
    refine (matchAvg_mono (G := fun _ => 6 * n * k * Real.log q) fun ω => ?_).trans (le_of_eq (matchAvg_const _))
    exact staticY_le hq1 hrk hB1 hB3 (hpdl (matchSched ω)) (htrl (matchSched ω))
  have hb : b ≤ rsBk q k := seed_le_rsBk hq hrk
  have hbk := two_le_rsBk hq k
  have hF0 : (n : ℝ) / B * b ≤ n * rsBk q k := mul_le_mul hnB hb hb0 (by positivity)
  have hfirst : 2 * 2 * (c * (1 + mu) * x 0 + β * ((n : ℝ) / B * b / D) + y 0 / 4) ≤ n * mqW q k γ := by
    have h1 : c * (1 + mu) * x 0 ≤ 3 * c * k * n * Real.log q := by
      have h2 := mul_le_mul_of_nonneg_left hxX (show 0 ≤ c * (1 + mu) by
        exact mul_nonneg hc0 (by linarith))
      have h3 : 0 ≤ c * ((n : ℝ) * k * Real.log q) := mul_nonneg hc0 (by positivity)
      have h4 := mul_le_mul_of_nonneg_left hmu40 h3
      nlinarith only [h2, h3, h4]
    have h5 : β * ((n : ℝ) / B * b / D) ≤ n * rsBk q k := by
      have h6 : (n : ℝ) / B * b / D ≤ n * rsBk q k * 40 := by
        rw [div_le_iff₀ hD0]
        have h0 : 0 ≤ (n : ℝ) * rsBk q k := mul_nonneg (by positivity) (by linarith)
        have h7 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 40 * D by linarith) h0
        linarith
      have h8 := mul_le_mul hβle h6 (div_nonneg (mul_nonneg (by positivity) hb0) hD0.le) (by norm_num)
      have h0 : 0 ≤ (n : ℝ) * rsBk q k := mul_nonneg (by positivity) (by linarith)
      linarith
    have h9 : 0 ≤ (n : ℝ) * k * Real.log q := by positivity
    have e : (n : ℝ) * mqW q k γ =
        4 * (3 * c * k * n * Real.log q + n * rsBk q k + 2 * (n * k * Real.log q)) := by
      rw [hcdef, hBdef]; unfold mqW; ring
    rw [e]
    linarith
  have h1 := div_le_div_of_nonneg_right hfirst (show 0 ≤ (1 + mu) ^ T by positivity)
  have h2 := mq_term1 (k := k) (γ := γ) hn hq ht hT
  rw [← hmudef] at h2
  have h3 : 2 * 2 * β * ((n : ℝ) / B * bL) * (1 + mu) / mu ≤ t / 2 := by
    have e1 : 2 * 2 * β * ((n : ℝ) / B * bL) * (1 + mu) / mu =
        4 * β * ((n : ℝ) / B * bL) * (mqM q k γ + 1) := by
      rw [hmudef]
      field_simp
      ring
    have h4 : (n : ℝ) / B * bL ≤ n * (rsBk q k * (((L : ℝ) + 1) / (q : ℝ) ^ L)) := by
      refine mul_le_mul hnB ?_ hbL0 (by positivity)
      rw [hbLdef, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    have h5 := mq_term2 (k := k) (γ := γ) hn hq ht
    rw [← hLdef] at h5
    set P := n * (rsBk q k * (((L : ℝ) + 1) / (q : ℝ) ^ L)) with hP
    have hP0 : 0 ≤ P := le_trans (mul_nonneg (by positivity) hbL0) h4
    have h6 : 4 * β * ((n : ℝ) / B * bL) * (mqM q k γ + 1) ≤ 4 * (1 / 6000) * P * (mqM q k γ + 1) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      exact mul_le_mul (by linarith) h4 (mul_nonneg (by positivity) hbL0) (by norm_num)
    have e2 : 4 * n * rsBk q k * (((L : ℝ) + 1) / (q : ℝ) ^ L) * (mqM q k γ + 1) = 4 * P * (mqM q k γ + 1) := by
      rw [hP]; ring
    have h7 : 0 ≤ P * (mqM q k γ + 1) := mul_nonneg hP0 (by linarith)
    rw [e1]
    linarith
  show x T ≤ t
  linarith

end StrongKDesign

end

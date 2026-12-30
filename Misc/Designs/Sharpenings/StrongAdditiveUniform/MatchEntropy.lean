import Misc.Designs.Sharpenings.MatchingStrongAdditive.EntropyDecay
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Circuit

/-!
# Entropy decay under random perfect matchings, with no `log n`

For layers of gates on random perfect matchings the relative entropy to the Haar average falls to `e n` after
`O(k log(2k) (k + log(1/e)))` layers. In the sectors with copies of both kinds this needs a bound on the Bell weights of at
most `O(k + log(1/e))` sites; with copies of one kind only, no condition is needed. Neither number depends on `n`.

## Main results

* **`exists_entropyDecays_matchCircuit`**: `matchCircuit n` satisfies `EntropyDecays` and `EntropyDecaysFwd` at the entropy
  `e n` with `ℓ ≤ C (k + log(1/e))` and `T₀ ≤ C k log(2k) (k + log(1/e))`, where `C` depends on `q` only.
-/

open Finset Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd

section Decay

open Rqc.Weingarten
open Rqc hiding Reg UG embedGate

/-- **Entropy decay from a cap on the Bell weights**, for any weight `0 < s ≤ 1` of the identity. This is
`MatchAdd.matchAvg_qsec_of_cap` without its two unused hypotheses. -/
theorem matchAvg_qsec_of_cap_mix {n q r r' k : ℕ} {γ t : ℝ} {α : Type} [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hrk : (r + 1) + (r' + 1) ≤ k) (ht : 0 < t) (hB3 : 3 * mqB q k γ ≤ n)
    (hLn : mqL n q k γ t ≤ n) {a : ℕ} {ρ₀ : SecOp n q (r + 1) (r' + 1) α}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hcap : ∀ (l : List (Edge n)) (S : Finset (Fin n)), S.card ≤ mqL n q k γ t →
      matchAvg n a (fun W => (bellK α S * chanList (r + 1) (r' + 1) α (W ++ l) (Rqc.mixId s ρ₀)).trace.re) ≤ 3 * bellU q S)
    {T : ℕ} (hT : mqN n q k γ t ≤ T) :
    matchAvg n (a + T) (fun W => Rqc.Drel (chanList (r + 1) (r' + 1) α W (Rqc.mixId s ρ₀))
      (haarCE (r + 1) (r' + 1) α (Rqc.mixId s ρ₀))) ≤ t := by
  have hq1 : 1 ≤ q := by omega
  set B := mqB q k γ with hBdef
  set L := mqL n q k γ t with hLdef
  set σ := Rqc.mixId s ρ₀ with hσ
  have hpd : σ.PosDef := Rqc.posDef_mixId hρ₀.1 hρ₀.2 hs0 hs1
  have htr : σ.trace.re = 1 := Rqc.re_trace_mixId hρ₀.2 s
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
    have h2 := match_count_of_cap (α := α) (B := B) hq hγ hgap hrk (L := L) (a := a) hLn hpd htr hcap hB1 hBL hd (s + 1)
    rw [show a + (s + 1) = (a + s) + 1 by ring] at h2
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

end Decay

/-- The cap on the averaged output is the average of the cap over the layers. -/
theorem trace_mul_chanList_matchOut {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (a : ℕ) (l : List (Edge n))
    (M σ : SecOp n q p p' α) :
    (M * chanList p p' α l (matchOut p p' α n a σ)).trace.re =
      matchAvg n a (fun W => (M * chanList p p' α (W ++ l) σ).trace.re) := by
  rw [matchOut_apply, map_sum, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  unfold matchAvg
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [LinearMap.map_smul_of_tower, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  simp only [chanList_append]

/-- **Copies of one kind.** After `N ≥ (1 + c) L` matching layers the entropy is at most `e n`, where
`c = 2 (staticC q γ) k B` and `L ≥ log(2 k log q / e)`. -/
theorem Drel_matchOut_fwd_le {n q k p N : ℕ} {γ e : ℝ} {α : Type} [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hγ : 0 < γ)
    (hgap : PathGapGe q k γ) (hp : 1 ≤ p) (hpk : p ≤ k) (hn1 : 1 ≤ n) (hn : 3 * pfW q k ≤ n) (he : 0 < e)
    (hN : (1 + 2 * (staticC q γ * k * pfW q k)) * Real.log (2 * k * Real.log q / e) ≤ N)
    {ρ : SecOp n q p 0 α} (hρ : ρ ∈ Rqc.stateSet (PReg n q p 0 × α)) (hpd : ρ.PosDef) :
    Rqc.Drel (matchOut p 0 α n N ρ) (haarCE p 0 α ρ) ≤ e * n := by
  have hq1 : 1 ≤ q := by omega
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set B := pfW q k with hBdef
  have hB1 : 1 ≤ B := le_trans (by norm_num) (le_max_left 5 _)
  set c : ℝ := 2 * (staticC q γ * k * B) with hcdef
  have hs0 := staticC_nonneg hq1 γ
  have hc0 : 0 ≤ c := by positivity
  set X : ℝ := 2 * (k : ℝ) * (n : ℝ) * Real.log q with hXdef
  have hX : 0 < X := by positivity
  have hXt : X / (e * n) = 2 * k * Real.log q / e := by
    rw [hXdef]
    field_simp
  refine (Drel_matchOut_le p 0 α N hpd).trans ?_
  set x : ℕ → ℝ := fun s => matchAvg n s fun l => Rqc.Drel (chanList p 0 α l ρ) (haarCE p 0 α ρ) with hxdef
  have htr : ρ.trace.re = 1 := hρ.2
  have hx0' : x 0 = Rqc.Drel ρ (haarCE p 0 α ρ) := by
    simp only [hxdef, matchAvg_zero]
    rfl
  have hE := isCondExp_haarCE (n := n) (q := q) p 0 α
  have hx0 : 0 ≤ x 0 := by
    rw [hx0']
    exact Rqc.Drel_nonneg hpd.posSemidef (hE.posDef hpd) htr (by rw [hE.trace]; exact htr)
  have hxX : x 0 ≤ X := by
    rw [hx0']
    refine (Drel_haarCE_le_index_n p 0 α hq1 hpd htr).trans ?_
    have hpk' : ((n * (p + 0) : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
      rw [mul_comm (k : ℝ)]
      exact_mod_cast Nat.mul_le_mul_left n hpk
    have h := mul_le_mul_of_nonneg_right hpk' hlq.le
    rw [hXdef]
    linarith only [h]
  have hstep : ∀ s < N, x (s + 1) ≤ c * (x s - x (s + 1)) + 0 := by
    intro s _
    have h1 : x (s + 1) ≤ 2 * matchAvg n (s + 1) (fun l => staticYH p 0 α B (chanList p 0 α l ρ)) := by
      rw [← matchAvg_const_mul]
      refine matchAvg_mono fun σ => ?_
      have h := Drel_haarCE_le_two_mul_staticYH (p := p) (p' := 0) (B := B) hq (Or.inr rfl) hpk le_rfl hn
        (posDef_chanList p 0 α (matchSched σ) hpd) (by rw [trace_chanList]; exact htr)
      rwa [haarCE_chanList] at h
    have h2 := matchAvg_staticYH_succ_le (p := p) (p' := 0) (B := B) hq1 hγ hgap (by omega) hpk hB1 hn hpd htr s
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (le_of_eq ?_))
    simp only [hcdef, hxdef]
    ring
  have h := Rqc.relax_rec_le_target (τ := e * n) hc0 le_rfl hX (mul_pos he hn0) hx0 hxX (by rwa [hXt]) hstep
  rwa [add_zero] at h

/-- **Entropy decay under random matchings.** The entropy `e n` is reached after `O(k log(2k) (k + log(1/e)))` layers, from
Bell weights on `O(k + log(1/e))` sites. -/
theorem exists_entropyDecays_matchCircuit {q : ℕ} (hq : 2 ≤ q) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) (e : ℝ), 2 ≤ k → 0 < e →
    e ≤ 1 → ∀ n : ℕ, 2 ≤ n → Even n → C * (k + Real.log (1 / e)) ≤ n → ∃ ℓ T₀ : ℕ,
      (ℓ : ℝ) ≤ C * (k + Real.log (1 / e)) ∧ (T₀ : ℝ) ≤ C * (k * Real.log (2 * k)) * (k + Real.log (1 / e)) ∧
      (matchCircuit n).EntropyDecays q k ℓ T₀ (e * n) ∧ (matchCircuit n).EntropyDecaysFwd q k T₀ (e * n) := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨γ, hγ, hgap⟩ := exists_pathGapGe hq
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  set c₀ : ℝ := 24 * staticC q γ with hc₀
  have hc₀0 : 0 ≤ c₀ := mul_nonneg (by norm_num) (staticC_nonneg hq1 γ)
  set D : ℝ := (1 + c₀) * (2 + Real.log q) + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  have hCL := mqCL_pos hq γ
  have hCN := mqCN_pos hq γ
  set C : ℝ := max 1 (max (2 * mqCL q γ) (max (2 * mqCN q γ) D)) with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCL' : 2 * mqCL q γ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCN' : 2 * mqCN q γ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCD : D ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC1, fun k e hk he he1 n hn2 _ hnC => ?_⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith only [hk']
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set Le := Real.log (1 / e) with hLe
  have hLe0 : 0 ≤ Le := Real.log_nonneg (by rw [le_div_iff₀ he]; linarith only [he1])
  set S := (k : ℝ) + Le with hS
  have hS0 : 0 ≤ S := by positivity
  have hl2k : 1 ≤ Real.log (2 * k) := one_le_log_two_mul hk
  have hl2ku : Real.log (2 * k) ≤ 2 * k := Real.log_le_self (by positivity)
  have hlog : Real.log (2 * (1 : ℕ) * k / e) = Real.log (2 * k) + Le := by
    rw [Nat.cast_one, mul_one, hLe, div_eq_mul_one_div, Real.log_mul (by positivity) (one_div_pos.2 he).ne']
  have hlog2 : Real.log (2 * (1 : ℕ) * k / e) ≤ 2 * S := by
    rw [hlog, hS]
    linarith only [hl2ku, hLe0]
  obtain ⟨-, hL, hN⟩ := mq_bounds (n := 1) (t := e) γ hq hk le_rfl he he1
  -- at the entropy `e n` the two numbers do not depend on `n`
  have hcancel : ∀ V : ℝ, 2 * (n : ℝ) * V / (e * n) = 2 * ((1 : ℕ) : ℝ) * V / e := by
    intro V
    rw [Nat.cast_one]
    field_simp
  have hLn : mqL n q k γ (e * n) = mqL 1 q k γ e := by
    unfold mqL
    rw [hcancel]
  have hNn : mqN n q k γ (e * n) = mqN 1 q k γ e := by
    unfold mqN
    rw [hcancel]
  set ℓ := mqL 1 q k γ e with hℓ
  have hℓS : (ℓ : ℝ) ≤ C * S := by
    refine hL.trans ((mul_le_mul_of_nonneg_left hlog2 hCL.le).trans ?_)
    have h := mul_le_mul_of_nonneg_right hCL' hS0
    linarith only [h]
  have hℓn : ℓ ≤ n := by exact_mod_cast hℓS.trans hnC
  have h3B : 3 * mqB q k γ ≤ n := (three_mqB_lt_mqL 1 q k γ e).le.trans hℓn
  have h3W : 3 * pfW q k ≤ n := (Nat.mul_le_mul_left 3 (pfW_le_mqB q k γ)).trans h3B
  -- the number of layers for copies of one kind
  set c : ℝ := 2 * (staticC q γ * k * pfW q k) with hcdef
  have hs0 := staticC_nonneg hq1 γ
  have hc0 : 0 ≤ c := by positivity
  set NF := ⌈(1 + c) * ((2 + Real.log q) * S)⌉₊ with hNF
  set K := (k : ℝ) * Real.log (2 * k) with hK
  have hK1 : 1 ≤ K := by
    have h := mul_le_mul hk' hl2k zero_le_one hk0.le
    linarith only [h, hK]
  have hK0 : 0 ≤ K := by linarith only [hK1]
  have hcle : 1 + c ≤ (1 + c₀) * K := by
    have h1 : c ≤ c₀ * K := by
      have h2 : 0 ≤ 2 * staticC q γ * k := by positivity
      have h3 := mul_le_mul_of_nonneg_left (pfW_le_twelve_log hq hk) h2
      have e1 : c = 2 * staticC q γ * k * pfW q k := by rw [hcdef]; ring
      have e2 : c₀ * K = 2 * staticC q γ * k * (12 * Real.log (2 * k)) := by rw [hc₀, hK]; ring
      rw [e1, e2]
      exact h3
    linarith only [h1, hK1]
  have hXt : Real.log (2 * k * Real.log q / e) ≤ (2 + Real.log q) * S := by
    have e1 : 2 * k * Real.log q / e = 2 * k * Real.log q * (1 / e) := by ring
    rw [e1, Real.log_mul (by positivity) (one_div_pos.2 he).ne', Real.log_mul (by positivity) hlq.ne', ← hLe]
    have h1 := Real.log_le_self hlq.le
    have h2 : Real.log q ≤ Real.log q * S := le_mul_of_one_le_right hlq.le (by linarith only [hk', hLe0, hS])
    linarith only [hl2ku, h1, h2, hLe0, hS]
  have hNFle : (NF : ℝ) ≤ C * K * S := by
    have h0 : 0 ≤ (1 + c) * ((2 + Real.log q) * S) := by positivity
    have h1 := (Nat.ceil_lt_add_one h0).le
    have h2 : (1 + c) * ((2 + Real.log q) * S) ≤ (1 + c₀) * K * ((2 + Real.log q) * S) :=
      mul_le_mul_of_nonneg_right hcle (by positivity)
    have h3 : 1 ≤ K * S := by
      have h := mul_le_mul hK1 (show 1 ≤ S by linarith only [hk', hLe0, hS]) zero_le_one hK0
      linarith only [h]
    have h4 : (NF : ℝ) ≤ D * (K * S) := by
      refine h1.trans ?_
      have e1 : D * (K * S) = (1 + c₀) * K * ((2 + Real.log q) * S) + K * S := by rw [hD]; ring
      rw [e1]
      exact add_le_add h2 h3
    refine h4.trans ((mul_le_mul_of_nonneg_right hCD (mul_nonneg hK0 hS0)).trans (le_of_eq (by ring)))
  have hNle : (mqN 1 q k γ e : ℝ) ≤ C * K * S := by
    have h0 : 0 ≤ mqCN q γ * K := mul_nonneg hCN.le hK0
    have h1 := mul_le_mul_of_nonneg_left hlog2 h0
    have h2 := mul_le_mul_of_nonneg_right hCN' (mul_nonneg hK0 hS0)
    refine hN.trans ?_
    have e1 : mqCN q γ * k * Real.log (2 * k) = mqCN q γ * K := by rw [hK]; ring
    rw [e1]
    linarith only [h1, h2]
  refine ⟨ℓ, max (mqN 1 q k γ e) NF, hℓS, ?_, ?_, ?_⟩
  · rw [Nat.cast_max]
    exact max_le hNle hNFle
  · intro r r' hrk α _ _ ρ₀ hρ₀ _ δ hδ hδ1 a hcap T hT
    have hpd : (Rqc.mixId δ ρ₀).PosDef := Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ hδ1
    rw [run_matchCircuit]
    refine (Drel_matchOut_le (r + 1) (r' + 1) α (a + T) hpd).trans ?_
    refine matchAvg_qsec_of_cap_mix (k := k) (γ := γ) hq hk hγ (hgap k) hrk (mul_pos he hn0) h3B
      (by rw [hLn]; exact hℓn) hρ₀ hδ hδ1 (fun l S' hS' => ?_) (by rw [hNn]; exact (le_max_left _ _).trans hT)
    rw [hLn] at hS'
    have h := hcap l S' hS'
    rwa [run_matchCircuit, trace_mul_chanList_matchOut] at h
  · intro p hp hpk α _ _ ρ₀ hρ₀ δ hδ hδ1 T hT
    have hpd : (Rqc.mixId δ ρ₀).PosDef := Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ hδ1
    have hst : Rqc.mixId δ ρ₀ ∈ Rqc.stateSet (PReg n q p 0 × α) :=
      ⟨hpd.posSemidef, Rqc.re_trace_mixId hρ₀.2 δ⟩
    rw [run_matchCircuit]
    refine Drel_matchOut_fwd_le (k := k) hq hγ (hgap k) hp hpk hn1 h3W he ?_ hst hpd
    have h1 := mul_le_mul_of_nonneg_left hXt (show 0 ≤ 1 + c by linarith only [hc0])
    exact h1.trans ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hT))

end StrongKDesign.UnifAdd

end

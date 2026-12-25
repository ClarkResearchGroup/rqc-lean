import Designs.Strong.Additive.HigherMoments.Matchings.Constants
import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.OneState
import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.Count
import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.PairWeight

/-!
# Uniformly random pairs: decay of the `Q`-sector entropy

The closing recursion for independent uniformly random pairs. With the averaged states `ρ_s` after a seed of `a` gates
and `s` further gates, `x_s = D(ρ_s‖Eρ_s)`, `y_s = staticY(ρ_s)`:
`x_s ≤ 2 y_s` (`Drel_haarCE_le_two_mul_staticY`), `y_s ≤ c n (x_s − x_{s+1}) + staticZ(ρ_s)` (`StaticLe.staticY_le_drop`),
and `staticZ(ρ_s)` is bounded by the count `pairCount_bound`, whose weighted sums are at most
`O(n b) + O(C k²) Σ (1 + μ/n)^t (B/n) y_t`. As `x_s` does not increase, `close_mono` with rate `μ/n`, `μ` slightly below
`1/(2c)`, gives the decay.

The block length `mqB` and the cutoff `mqL` are those of the matchings (`Matchings/Constants.lean`).

## Main results

* `close_mono`: the closing recursion for a nonincreasing `x_s`, with a rate close to the best one;
* **`allToAll_qsec`**: after a seed of `a` gates with `(1,1)` error `q^{−2 mqL}` and `T ≥ (11/5) c n log(n rsBk / t)`
  further gates, the relative entropy of a regularised state of the `Q` sector to its Haar average is at most `t`.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q r r' k : ℕ} {γ t : ℝ} {α : Type} [Fintype α] [DecidableEq α]

local notation "Kn" => (⊤ : SimpleGraph (Fin n))

/-- **Closing recursion for a nonincreasing `x`.** The weights are `ω^t`, `ω = 1 + v`, and `1/20` is the slack in the
smallness condition; the rate `v` may be close to `1 / (a C0)`. -/
theorem close_mono {x y Z : ℕ → ℝ} {a β C0 K F0 F1 v : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hC0 : 0 ≤ C0) (hK : 0 ≤ K)
    (hv : 0 < v) (hy : ∀ t, 0 ≤ y t) (hanti : ∀ t, x (t + 1) ≤ x t) (hxy : ∀ t, x t ≤ C0 * y t)
    (hstatic : ∀ t, y t ≤ a * (x t - x (t + 1)) + β * Z t) (T : ℕ) (hxT : 0 ≤ x (T + 1))
    (hcount : ∑ t ∈ range (T + 1), (1 + v) ^ t * Z t ≤
      F0 + F1 * ∑ t ∈ range (T + 1), (1 + v) ^ t + K * ∑ t ∈ range T, (1 + v) ^ t * y t)
    (hsmall : β * K + a * C0 * v ≤ 19 / 20) :
    x T * (∑ t ∈ range (T + 1), (1 + v) ^ t) ≤
      20 * C0 * (a * x 0 + β * F0 + β * F1 * ∑ t ∈ range (T + 1), (1 + v) ^ t) := by
  set ω := 1 + v with hω
  have hω0 : 0 < ω := by linarith
  set S := ∑ t ∈ range (T + 1), ω ^ t * y t with hS
  set G := ∑ t ∈ range (T + 1), ω ^ t with hG
  have hparts : ∀ N, ∑ t ∈ range N, ω ^ t * (x t - x (t + 1)) + ω ^ N * x N ≤
      x 0 + v * ∑ t ∈ range N, ω ^ t * x t := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, pow_succ]
      have h := mul_le_mul_of_nonneg_left (hanti N) (show 0 ≤ v * ω ^ N by positivity)
      have e : ω ^ N * ω * x (N + 1) = ω ^ N * x (N + 1) + v * ω ^ N * x (N + 1) := by rw [hω]; ring
      rw [e]
      linarith
  have hx : ∑ t ∈ range (T + 1), ω ^ t * x t ≤ C0 * S := by
    rw [hS, mul_sum]
    exact sum_le_sum fun t _ =>
      (mul_le_mul_of_nonneg_left (hxy t) (pow_nonneg hω0.le t)).trans (le_of_eq (by ring))
  have hS' : ∑ t ∈ range T, ω ^ t * y t ≤ S := by
    rw [hS, sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hω0.le T) (hy T))
  have hS0 : 0 ≤ S := sum_nonneg fun t _ => mul_nonneg (pow_nonneg hω0.le t) (hy t)
  have h1 : S ≤ a * ∑ t ∈ range (T + 1), ω ^ t * (x t - x (t + 1)) + β * ∑ t ∈ range (T + 1), ω ^ t * Z t := by
    rw [hS, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun t _ =>
      (mul_le_mul_of_nonneg_left (hstatic t) (pow_nonneg hω0.le t)).trans (le_of_eq (by ring))
  have h2 : ∑ t ∈ range (T + 1), ω ^ t * (x t - x (t + 1)) ≤ x 0 + v * (C0 * S) := by
    have h := hparts (T + 1)
    have h' := mul_nonneg (pow_nonneg hω0.le (T + 1)) hxT
    have h'' := mul_le_mul_of_nonneg_left hx hv.le
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 ha
  have h4 := mul_le_mul_of_nonneg_left (hcount.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hS' hK))) hβ
  have h5 := mul_le_mul_of_nonneg_right hsmall hS0
  have h6 : S ≤ 20 * (a * x 0 + β * F0 + β * F1 * G) := by linarith
  have h7 : x T * G ≤ ∑ t ∈ range (T + 1), ω ^ t * x t := by
    rw [hG, mul_sum]
    refine sum_le_sum fun t ht => ?_
    have := antitone_nat_of_succ_le hanti (Nat.lt_succ_iff.1 (mem_range.1 ht))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left this (pow_nonneg hω0.le t)
  have h8 := mul_le_mul_of_nonneg_left h6 hC0
  linarith

/-- The numerical part of `allToAll_qsec`: the bound of `close_mono` is at most `t` after `(11/5) c n log(n rsBk / t)`
gates. -/
theorem allToAll_final_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 15 ≤ n) (ht : 0 < t) (ht1 : t ≤ 1) {c x₀ β b w : ℝ}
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
      rw [le_div_iff₀ ht]
      linarith [mul_le_mul hnR hbk (by norm_num) hn0.le]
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
  have hnR2 : 30 ≤ n * R := by linarith [mul_le_mul hnR hbk (by norm_num) hn0.le]
  have h3 := mul_le_mul_of_nonneg_right h hv0.le
  have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ G * v by positivity)
  have hGv0 : 0 < G * v := by positivity
  refine le_of_mul_le_mul_right ?_ hGv0
  linarith

/-- **Decay of the `Q`-sector entropy along uniformly random pairs.** -/
theorem allToAll_qsec (hq : 2 ≤ q) (hk : 2 ≤ k) (hγ : 0 < γ) (hgap : PathGapGe q k γ)
    (hrk : (r + 1) + (r' + 1) ≤ k) (ht : 0 < t) (ht1 : t ≤ 1) (hB3 : 3 * mqB q k γ ≤ n) (hLn : mqL n q k γ t ≤ n)
    {c : ℝ} (hc : 20 ≤ c) (hstat : StaticLe n q k (mqB q k γ) c) {a : ℕ}
    (hW : ParErrLe (iidLawW n q (reW Kn) a) 1 1 (1 / (q : ℝ) ^ (2 * mqL n q k γ t)))
    {ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : δ ≤ 1 / (2 * (q : ℝ) ^ (2 * mqL n q k γ t))) {T : ℕ} (hT : 11 / 5 * c * n * Real.log (n * rsBk q k / t) ≤ T) :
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
  have hcap : ∀ (s : ℕ) (S : Finset (Fin n)), S.card ≤ L → (bellK α S * σ s).trace.re ≤ 3 * bellU q S := by
    intro s S hS
    have h := bellK_cap_annChanW hq hn hw0 hw1 hW s hρ₀ hQ hδ0 hδ1 hδ S hS
    rwa [annChanW_add] at h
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
  exact allToAll_final_le (γ := γ) hq (by omega) (by omega) ht ht1 hc hxX hβle hb0 (seed_le_rsBk hq hrk) hT key

end StrongKDesign

end

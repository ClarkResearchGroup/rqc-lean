import Designs.Strong.Additive.HigherMoments.Matchings.Constants
import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.OneState
import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.Count
import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.PairWeight
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.Close

/-!
# Uniformly random pairs: decay of the `Q`-sector entropy

The closing recursion for independent uniformly random pairs. With the averaged states `ρ_s` after a seed of `a` gates and
`s` further gates, `x_s = D(ρ_s‖Eρ_s)`, `y_s = staticY(ρ_s)`:
`x_s ≤ 2 y_s` (`Drel_haarCE_le_two_mul_staticY`), `y_s ≤ c k B n (x_s − x_{s+1}) + staticZ(ρ_s)` (`staticY_le_drop`), and
`staticZ(ρ_s)` is bounded by the count `pairCount_bound`, whose weighted sums are at most
`O(n b) + O(C k²) Σ (1 + μ/n)^t (B/n) y_t`. `close_rec` with rate `μ/n`, `μ = 1/mqM`, gives the decay.

The constants are those of the matchings (`Matchings/Constants.lean`), at accuracy `t/n`; one matching layer corresponds
to `n` gates.

## Main results

* **`allToAll_qsec`**: after a seed of `a` gates with `(1,1)` error `q^{−2 mqL}` and `T ≥ n · mqN` further gates, the
  relative entropy of a regularised state of the `Q` sector to its Haar average is at most `t`.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q r r' k : ℕ} {γ t : ℝ} {α : Type} [Fintype α] [DecidableEq α]

local notation "Kn" => (⊤ : SimpleGraph (Fin n))

/-- The numerical part of `allToAll_qsec`: the bound of `close_rec` is at most `t` after `n · mqN` gates. -/
theorem allToAll_final_le (hq : 2 ≤ q) (hn : 1 ≤ n) (ht : 0 < t) {x₀ β b : ℝ} (hx₀ : 0 ≤ x₀)
    (hxX : x₀ ≤ 2 * ((n : ℝ) * k) * Real.log q) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 6000) (hb0 : 0 ≤ b) (hb : b ≤ rsBk q k)
    {T : ℕ} (hT : n * mqN n q k γ (t / n) ≤ T) :
    2 * 2 * (staticC q γ * k * mqB q k γ * n * x₀ + β * ((n : ℝ) / mqB q k γ * (10 * n * b))) /
        (1 + 1 / mqM q k γ / n) ^ T +
      2 * 2 * β * ((n : ℝ) / mqB q k γ *
        (b * ((mqL n q k γ (t / n) : ℝ) + 1) / (q : ℝ) ^ mqL n q k γ (t / n))) *
        (1 + 1 / mqM q k γ / n) * n / (1 / mqM q k γ) ≤ t := by
  have hq1 : 1 ≤ q := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have htn : 0 < t / n := div_pos ht hn0
  have hlq := rs_log_q_nonneg hq
  set B := mqB q k γ with hBdef
  set L := mqL n q k γ (t / n) with hLdef
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B from le_trans (by norm_num) (five_le_mqB q k γ))
  set c := staticC q γ * k * B with hcdef
  have hc0 : 0 ≤ c := by
    have := staticC_nonneg hq1 γ
    positivity
  have h40 := forty_le_mqM (k := k) (γ := γ) hq1
  set M := mqM q k γ with hMdef
  have hM0 : 0 < M := by linarith
  have hbk := two_le_rsBk hq k
  have hnB : (n : ℝ) / B ≤ n := div_le_self hn0.le hB1
  have hnB0 : 0 ≤ (n : ℝ) / B := by positivity
  set ω := 1 + 1 / M / n with hω
  have hω1 : 1 ≤ ω := by
    have : 0 ≤ 1 / M / n := by positivity
    linarith
  -- the first term
  have hpow : (1 + 1 / M) ^ mqN n q k γ (t / n) ≤ ω ^ T := by
    have h1 : 1 + 1 / M ≤ ω ^ n := by
      have h := one_add_mul_le_pow (a := 1 / M / n) (by
        have : 0 ≤ 1 / M / n := by positivity
        linarith) n
      have e : (n : ℝ) * (1 / M / n) = 1 / M := by field_simp
      rwa [e] at h
    calc (1 + 1 / M) ^ mqN n q k γ (t / n) ≤ (ω ^ n) ^ mqN n q k γ (t / n) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = ω ^ (n * mqN n q k γ (t / n)) := (pow_mul _ _ _).symm
      _ ≤ ω ^ T := pow_le_pow_right₀ hω1 hT
  have hnum : 2 * 2 * (c * n * x₀ + β * ((n : ℝ) / B * (10 * n * b))) ≤ n * (n * mqW q k γ) := by
    have h1 := mul_le_mul_of_nonneg_left hxX (show 0 ≤ c * n by positivity)
    have h2 : β * ((n : ℝ) / B * (10 * n * b)) ≤ 1 / 6000 * (n * (10 * n * rsBk q k)) := by
      refine mul_le_mul hβ (mul_le_mul hnB ?_ (by positivity) hn0.le) (by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    have e : (n : ℝ) * (n * mqW q k γ) =
        4 * (3 * (c * n * (n * k * Real.log q)) + n * n * rsBk q k + 2 * (n * n * k * Real.log q)) := by
      rw [hcdef, hBdef]; unfold mqW; ring
    have h3 : 0 ≤ c * n * (n * k * Real.log q) := by positivity
    have h4 : 0 ≤ (n : ℝ) * n * k * Real.log q := by positivity
    have h5 : 0 ≤ (n : ℝ) * n * rsBk q k := mul_nonneg (by positivity) (by linarith)
    rw [e]
    linarith
  have hfirst : 2 * 2 * (c * n * x₀ + β * ((n : ℝ) / B * (10 * n * b))) / ω ^ T ≤ t / 2 := by
    have h1 := mq_term1 (k := k) (γ := γ) hn hq htn (le_refl (mqN n q k γ (t / n)))
    rw [← hMdef] at h1
    have hW : 0 ≤ n * mqW q k γ := mul_nonneg hn0.le (by linarith [mqW_ge (k := k) (γ := γ) hq])
    calc 2 * 2 * (c * n * x₀ + β * ((n : ℝ) / B * (10 * n * b))) / ω ^ T
        ≤ n * (n * mqW q k γ) / (1 + 1 / M) ^ mqN n q k γ (t / n) :=
          div_le_div₀ (mul_nonneg hn0.le hW) hnum (by positivity) hpow
      _ = n * (n * mqW q k γ / (1 + 1 / M) ^ mqN n q k γ (t / n)) := mul_div_assoc _ _ _
      _ ≤ n * (t / n / 2) := mul_le_mul_of_nonneg_left h1 hn0.le
      _ = t / 2 := by field_simp
  -- the second term
  have hsecond : 2 * 2 * β * ((n : ℝ) / B * (b * ((L : ℝ) + 1) / (q : ℝ) ^ L)) * ω * n / (1 / M) ≤ t / 2 := by
    have h5 := mq_term2 (k := k) (γ := γ) hn hq htn
    rw [← hLdef, ← hMdef] at h5
    set S := ((L : ℝ) + 1) / (q : ℝ) ^ L with hS
    have hS0 : 0 ≤ S := by positivity
    have h1 : (n : ℝ) / B * (b * ((L : ℝ) + 1) / (q : ℝ) ^ L) ≤ n * (rsBk q k * S) := by
      rw [mul_div_assoc, ← hS]
      exact mul_le_mul hnB (mul_le_mul_of_nonneg_right hb hS0) (mul_nonneg hb0 hS0) hn0.le
    have h2 : ω * n * M ≤ n * (M + 1) := by
      have e : ω * n * M = n * M + 1 := by rw [hω]; field_simp
      rw [e]
      linarith
    have e1 : 2 * 2 * β * ((n : ℝ) / B * (b * ((L : ℝ) + 1) / (q : ℝ) ^ L)) * ω * n / (1 / M) =
        4 * β * ((n : ℝ) / B * (b * ((L : ℝ) + 1) / (q : ℝ) ^ L)) * (ω * n * M) := by
      rw [div_div_eq_mul_div, div_one]
      ring
    have hP0 : 0 ≤ (n : ℝ) * (rsBk q k * S) := mul_nonneg hn0.le (mul_nonneg (by linarith) hS0)
    rw [e1]
    calc 4 * β * ((n : ℝ) / B * (b * ((L : ℝ) + 1) / (q : ℝ) ^ L)) * (ω * n * M)
        ≤ 4 * (1 / 6000) * (n * (rsBk q k * S)) * (n * (M + 1)) := by
          refine mul_le_mul (mul_le_mul (by linarith) h1 (by positivity) (by norm_num)) h2 (by positivity) ?_
          exact mul_nonneg (by norm_num) hP0
      _ = 1 / 6000 * (n * (4 * n * rsBk q k * S * (M + 1))) := by ring
      _ ≤ 1 / 6000 * (n * (t / n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hn0.le) (by norm_num)
      _ ≤ t / 2 := by
          rw [mul_div_cancel₀ _ hn0.ne']
          linarith
  linarith

/-- **Decay of the `Q`-sector entropy along uniformly random pairs.** -/
theorem allToAll_qsec (hq : 2 ≤ q) (hk : 2 ≤ k) (hγ : 0 < γ) (hgap : PathGapGe q k γ)
    (hrk : (r + 1) + (r' + 1) ≤ k) (ht : 0 < t) (hB3 : 3 * mqB q k γ ≤ n) (hLn : mqL n q k γ (t / n) ≤ n) {a : ℕ}
    (hW : ParErrLe (iidLawW n q (reW Kn) a) 1 1 (1 / (q : ℝ) ^ (2 * mqL n q k γ (t / n))))
    {ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : δ ≤ 1 / (2 * (q : ℝ) ^ (2 * mqL n q k γ (t / n)))) {T : ℕ} (hT : n * mqN n q k γ (t / n) ≤ T) :
    Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW Kn) (a + T) (Rqc.mixId δ ρ₀))
      (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW Kn) (a + T) (Rqc.mixId δ ρ₀))) ≤ t := by
  have hq1 : 1 ≤ q := by omega
  set B := mqB q k γ with hBdef
  set L := mqL n q k γ (t / n) with hLdef
  have h5 : 5 ≤ B := five_le_mqB q k γ
  have hB1 : 1 ≤ B := by omega
  have hBL : 3 * B < L := three_mqB_lt_mqL n q k γ (t / n)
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
  set c := staticC q γ * k * B with hcdef
  have hb0 : 0 ≤ b := sdB_nonneg hq k r r'
  have hbL0 : 0 ≤ bL := by rw [hbLdef]; positivity
  have hC0 : 0 ≤ C := mul_nonneg (matchCountC_nonneg hq γ) (by positivity)
  have hβ0 : 0 ≤ β := div_nonneg (lem7C_nonneg hq1 _ _ _) (by positivity)
  have hc0 : 0 ≤ c := by
    have := staticC_nonneg hq1 γ
    positivity
  have hsmall := mq_small (γ := γ) (r := r) (r' := r') hq hk hrk
  rw [← hBdef, ← hβdef, ← hCdef] at hsmall
  have hβC : 0 ≤ β * C := mul_nonneg hβ0 hC0
  have hβle : β ≤ 1 / 6000 := by nlinarith only [hsmall, hβC]
  have hβA : β * C ≤ 1 / 6000 := by nlinarith only [hsmall, hβ0]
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
  set ω := 1 + mu / n with hωdef
  have hmun : mu / n ≤ 1 / 40 := (div_le_self hmu0.le hnR).trans hmu40
  have hmun0 : 0 ≤ mu / n := by positivity
  have hω0 : 0 ≤ ω := by linarith
  -- the hypotheses of the closing recursion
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
    have h1 := staticY_le_drop (p := r + 1) (p' := r' + 1) (α := α) (B := B) hq1 hγ hgap (by omega) hrk hB1 hB3
      (hpd s) (htr s)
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
  have key := close_rec (x := x) (y := y) (P := fun s => x s - x (s + 1)) (Z := Z) (E := n) (a := c) (β := β) (C0 := 2)
    (K := 10 * ω * C) (F0 := (n : ℝ) / B * (10 * n * b)) (F1 := (n : ℝ) / B * bL) (mu := mu)
    hn0 hc0 hβ0 zero_le_two (by positivity) (mul_nonneg (by positivity) hbL0) hmu0 hx0' hy0' (fun _ => rfl) hxy
    hstatic hcount
    (by
      have h1 := mul_le_mul_of_nonneg_left (show ω ≤ 2 by linarith) hβC
      have e : β * (10 * ω * C) = 10 * (β * C * ω) := by ring
      rw [e]
      linarith)
    (by linarith) T
  have hxX : x 0 ≤ 2 * ((n : ℝ) * k) * Real.log q := by
    have h := Drel_haarCE_le_index_n (r + 1) (r' + 1) α hq1 (hpd 0) (htr 0)
    have h1 : ((n * ((r + 1) + (r' + 1)) : ℕ) : ℝ) ≤ (n : ℝ) * k := by exact_mod_cast Nat.mul_le_mul_left n hrk
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hlq)
  have hfin := allToAll_final_le (n := n) (q := q) (k := k) (γ := γ) (t := t) hq hn ht (hx0' 0) hxX hβ0 hβle hb0
    (seed_le_rsBk hq hrk) hT
  rw [annChanW_add]
  exact key.trans hfin

end StrongKDesign

end

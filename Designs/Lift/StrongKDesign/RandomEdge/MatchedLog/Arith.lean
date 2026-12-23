import StrongKDesign.RandomEdge.MatchedLog.Counts
import StrongKDesign.RandomEdge.MatchedLog.Growth
import StrongKDesign.RandomEdge.MatchedLog.HsGap

/-!
# Matched reduction with an additive `log n`: arithmetic

Counts for `StrongKDesign/RandomEdge/MatchedLog/Main.lean`. `E` is the number of edges, `c` the edge connectivity, `δ`
the accuracy of a block and `U = log n + log (1/δ)`.

## Main results

* `mlK`, `mlK_spec`: the pattern size `K` with `C₀ κ^K ≤ q^{−2ℓ}`.
* `mlT0`: the number of gates of the growth step.
* `ml_count_exists`: `rsL`, `mlK` are at most `A U`, and `mlT0 + rcN0` is at most `A (E/c) U`, with one constant `A`
  that depends on `q, k, Δ, κ, C₀` only.
* `mlDel`, `mlDel_spec`, `log_mlDel_le`: the accuracy `δ` of the blocks with `36 (3 δ)^(1/2^(k/2)) = kTheta 136 θ k`, and
  `log (1/δ) ≤ mlM k · log (1/θ)`.
* `ml_gap_steps`, `ml_gap_steps_le`: the number of gates after which `(1 − mlGap)^s ≤ δ`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-! ## The growth step -/

/-- The size `K = ⌈(log C₀ + 2 ℓ log q) / log (1/κ)⌉₊` above which the Bell weight `C₀ κ^K` is at most `q^{−2ℓ}`. -/
def mlK (q : ℕ) (κ C₀ : ℝ) (ℓ : ℕ) : ℕ := ⌈(Real.log C₀ + 2 * ℓ * Real.log q) / Real.log (1 / κ)⌉₊

theorem mlK_spec (hq : 2 ≤ q) {κ C₀ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hC : 1 ≤ C₀) (ℓ : ℕ) :
    C₀ * κ ^ mlK q κ C₀ ℓ ≤ 1 / (q : ℝ) ^ (2 * ℓ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hC0 : 0 < C₀ := by linarith
  have hl : 0 < Real.log (1 / κ) := Real.log_pos (by rw [lt_div_iff₀ hκ0]; linarith)
  have h1 : (Real.log C₀ + 2 * ℓ * Real.log q) / Real.log (1 / κ) ≤ mlK q κ C₀ ℓ := Nat.le_ceil _
  rw [div_le_iff₀ hl, one_div, Real.log_inv] at h1
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul hC0.ne' (by positivity), Real.log_pow,
    one_div, Real.log_inv, Real.log_pow]
  push_cast
  linarith

/-- Gates of the growth step. -/
def mlT0 (q E c K ℓ : ℕ) : ℕ :=
  ⌈(E : ℝ) / rcSigma c * ((K + 2 * ℓ : ℕ) : ℝ) * Real.log q / (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1))⌉₊

/-- **The counts of one block**: one constant for the cutoffs and for the gates after the seed. -/
theorem ml_count_exists (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) {κ C₀ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hC : 1 ≤ C₀) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (n E c : ℕ) (δ : ℝ), 2 ≤ n → 1 ≤ c → c ≤ E → 0 < δ → 1 ≤ Real.log (1 / δ) →
      (rsL n q k Δ δ : ℝ) ≤ A * (Real.log n + Real.log (1 / δ)) ∧
      (mlK q κ C₀ (rsL n q k Δ δ) : ℝ) ≤ A * (Real.log n + Real.log (1 / δ)) ∧
      (mlT0 q E c (mlK q κ C₀ (rsL n q k Δ δ)) (rsL n q k Δ δ) : ℝ) + rcN0 n q k E c Δ δ ≤
        A * ((E : ℝ) / c * (Real.log n + Real.log (1 / δ))) := by
  have hl : 0 < Real.log (1 / κ) := Real.log_pos (by rw [lt_div_iff₀ hκ0]; linarith)
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hlC : 0 ≤ Real.log C₀ := Real.log_nonneg hC
  have hg := growth_gap_pos hq
  have hY := maCY_ge (q := q) (k := k) (Δ := Δ)
  have hmu := (rsMuInv_pos hq k hΔ).le
  have hrT := (randTreeC_pos (k := k) hq hΔ).le
  have hCQ := maCQ_nonneg (q := q) (k := k) (Δ := Δ)
  have hCL := maCL_nonneg (q := q) (k := k)
  set Y := maCY q k Δ
  set g : ℝ := 1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) with hgdef
  set aK : ℝ := (Real.log C₀ + 2 * Y * Real.log q) / Real.log (1 / κ) + 1 with haK
  have hY0 : 0 ≤ Y := by linarith
  have haK0 : 0 ≤ aK := by positivity
  set aT : ℝ := 2 * (aK + 2 * Y) * Real.log q / g + 1 with haT
  have haT0 : 0 ≤ aT := by positivity
  set aN : ℝ := 4 * rsMuInv q k Δ * maCQ q k Δ + (1 + 2 * randTreeC q k Δ) * maCL q k + 2 with haN
  have haN0 : 0 ≤ aN := by positivity
  refine ⟨Y + aK + aT + aN, by linarith, ?_⟩
  intro n E c δ hn hc1 hcE hδ hx
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hW : 1 ≤ (E : ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]
    exact_mod_cast hcE
  have h1 := rsL_le_maCY hq hk hn hΔ hδ hx
  have h4 := rcN0_le hq hk hn hΔ hc1 hcE hδ hx
  have hU : 1 ≤ Real.log n + Real.log (1 / δ) := by linarith [ma_log_n_nonneg n]
  set U := Real.log n + Real.log (1 / δ)
  set W : ℝ := (E : ℝ) / c with hWdef
  have hU0 : 0 ≤ U := by linarith
  have hWU : 1 ≤ W * U := one_le_mul_of_one_le_of_one_le hW hU
  have h2 : (mlK q κ C₀ (rsL n q k Δ δ) : ℝ) ≤ aK * U := by
    have h := ma_ceil_le (a := (Real.log C₀ + 2 * (rsL n q k Δ δ : ℝ) * Real.log q) / Real.log (1 / κ))
      (b := (Real.log C₀ + 2 * Y * Real.log q) / Real.log (1 / κ) * U) ?_ (by positivity)
    · unfold mlK
      rw [haK]
      linarith
    · rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hl.le
      have e1 : Real.log C₀ ≤ Real.log C₀ * U := le_mul_of_one_le_right hlC hU
      have e2 := mul_le_mul_of_nonneg_right h1 hlq
      linarith
  have h3 : (mlT0 q E c (mlK q κ C₀ (rsL n q k Δ δ)) (rsL n q k Δ δ) : ℝ) ≤ aT * (W * U) := by
    have hσ := ma_div_rcSigma_le (E := E) hc1
    have hσ0 : 0 ≤ (E : ℝ) / rcSigma c := div_nonneg (Nat.cast_nonneg _) (rcSigma_pos c).le
    have h := ma_ceil_le (a := (E : ℝ) / rcSigma c * ((mlK q κ C₀ (rsL n q k Δ δ) + 2 * rsL n q k Δ δ : ℕ) : ℝ) *
      Real.log q / g) (b := 2 * (aK + 2 * Y) * Real.log q / g * (W * U)) ?_ (by positivity)
    · unfold mlT0
      rw [haT]
      linarith
    · have e1 : ((mlK q κ C₀ (rsL n q k Δ δ) + 2 * rsL n q k Δ δ : ℕ) : ℝ) ≤ (aK + 2 * Y) * U := by
        push_cast
        linarith
      calc (E : ℝ) / rcSigma c * ((mlK q κ C₀ (rsL n q k Δ δ) + 2 * rsL n q k Δ δ : ℕ) : ℝ) * Real.log q / g
          ≤ (2 * W) * ((aK + 2 * Y) * U) * Real.log q / g := by gcongr
        _ = _ := by ring
  have m1 : 0 ≤ Y * U := by positivity
  have m2 : 0 ≤ aK * U := by positivity
  have m3 : 0 ≤ aT * U := by positivity
  have m4 : 0 ≤ aN * U := by positivity
  have p1 : 0 ≤ Y * (W * U) := by positivity
  have p2 : 0 ≤ aK * (W * U) := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## The accuracy of the blocks -/

/-- The accuracy of the blocks: `36 (3 δ)^(1/2^(k/2)) = kTheta 136 θ k`. -/
def mlDel (θ : ℝ) (k : ℕ) : ℝ := (kTheta 136 θ k / 36) ^ 2 ^ midJ k / 3

/-- `log (1/mlDel) ≤ mlM k · log (1/θ)`. -/
def mlM (k : ℕ) : ℝ := 1 + 2 ^ midJ k * (4 + maK k)

theorem mlM_ge_one (k : ℕ) : 1 ≤ mlM k := by
  have := maK_ge_one k
  have h : 0 ≤ (2 : ℝ) ^ midJ k * (4 + maK k) := by positivity
  unfold mlM
  linarith

theorem mlDel_pos (hθ : 0 < θ) (k : ℕ) : 0 < mlDel θ k := by
  have := kTheta_pos (κ := 136) (by norm_num) hθ k
  unfold mlDel
  positivity

theorem three_mlDel (θ : ℝ) (k : ℕ) : 3 * mlDel θ k = (kTheta 136 θ k / 36) ^ 2 ^ midJ k := by
  unfold mlDel
  ring

theorem mlDel_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) : mlDel θ k ≤ 1 / 12 := by
  have h0 := kTheta_pos (κ := 136) (by norm_num) hθ k
  have h1 := kTheta_le_self hθ hθ4 k
  have h2 : (kTheta 136 θ k / 36) ^ 2 ^ midJ k ≤ kTheta 136 θ k / 36 :=
    pow_le_of_le_one (by positivity) (by linarith) (by positivity)
  unfold mlDel
  linarith

theorem mlDel_spec (hθ : 0 < θ) (k : ℕ) :
    36 * (3 * mlDel θ k) ^ ((1 / 2 : ℝ) ^ midJ k) = kTheta 136 θ k := by
  have h0 := kTheta_pos (κ := 136) (by norm_num) hθ k
  have h1 : 0 ≤ kTheta 136 θ k / 36 := by positivity
  have e : ((2 ^ midJ k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ midJ k = 1 := by
    push_cast
    rw [← mul_pow]
    norm_num
  rw [three_mlDel, ← Real.rpow_natCast, ← Real.rpow_mul h1, e, Real.rpow_one]
  ring

theorem one_le_log_mlDel (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) : 1 ≤ Real.log (1 / mlDel θ k) := by
  have h := ma_log_four_le (mlDel_pos hθ k) ((mlDel_le hθ hθ4 k).trans (by norm_num))
  linarith [ma_log_four.1]

theorem log_mlDel_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) :
    Real.log (1 / mlDel θ k) ≤ mlM k * Real.log (1 / θ) := by
  have h0 := kTheta_pos (κ := 136) (by norm_num) hθ k
  have h1 := log_kTheta_le hθ hθ4 k
  have h2 := ma_log_136_le hθ hθ4
  have h3 := ma_log_four_le hθ hθ4
  have h4 : Real.log 36 ≤ Real.log 136 := Real.log_le_log (by norm_num) (by norm_num)
  have h5 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have e : Real.log (1 / mlDel θ k) = 2 ^ midJ k * (Real.log 36 + Real.log (1 / kTheta 136 θ k)) + Real.log 3 := by
    unfold mlDel
    rw [one_div, Real.log_inv, Real.log_div (by positivity) (by norm_num), Real.log_pow,
      Real.log_div h0.ne' (by norm_num), one_div, Real.log_inv]
    push_cast
    ring
  have h6 : Real.log 36 + Real.log (1 / kTheta 136 θ k) ≤ (4 + maK k) * Real.log (1 / θ) := by
    linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 ^ midJ k)
  rw [e]
  unfold mlM
  linarith

/-! ## The spectral gap -/

/-- Gates after which `(1 − mlGap)^s ≤ δ`. -/
def mlS (Δ : ℝ) (E c : ℕ) (δ : ℝ) : ℕ := ⌈Real.log (1 / δ) / mlGap Δ E c⌉₊

theorem ml_gap_steps {E c : ℕ} {δ : ℝ} (hg0 : 0 < mlGap Δ E c) (hg1 : mlGap Δ E c ≤ 1) (hδ : 0 < δ) :
    (1 - mlGap Δ E c) ^ mlS Δ E c δ ≤ δ := by
  have h1 : Real.log (1 / δ) / mlGap Δ E c ≤ mlS Δ E c δ := Nat.le_ceil _
  rw [div_le_iff₀ hg0, one_div, Real.log_inv] at h1
  calc (1 - mlGap Δ E c) ^ mlS Δ E c δ ≤ Real.exp (-mlGap Δ E c) ^ mlS Δ E c δ :=
        pow_le_pow_left₀ (sub_nonneg.2 hg1) (Real.one_sub_le_exp_neg _) _
    _ = Real.exp (mlS Δ E c δ * -mlGap Δ E c) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.2 (by linarith)
    _ = δ := Real.exp_log hδ

theorem ml_gap_steps_le (hΔ : 0 < Δ) {E c : ℕ} (hc1 : 1 ≤ c) (hcE : c ≤ E) {δ x : ℝ} (hx : 0 ≤ x)
    (hδx : Real.log (1 / δ) ≤ x) : (mlS Δ E c δ : ℝ) ≤ 4 / Δ ^ 2 * ((E : ℝ) / c * x) + 1 := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hE0 : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have hs := rcSigma_pos c
  refine ma_ceil_le ?_ (by positivity)
  have e : Real.log (1 / δ) / mlGap Δ E c = 2 / Δ ^ 2 * ((E : ℝ) / rcSigma c) * Real.log (1 / δ) := by
    unfold mlGap
    field_simp
  rw [e]
  have h1 := ma_div_rcSigma_le (E := E) hc1
  calc 2 / Δ ^ 2 * ((E : ℝ) / rcSigma c) * Real.log (1 / δ) ≤ 2 / Δ ^ 2 * ((E : ℝ) / rcSigma c) * x := by gcongr
    _ ≤ 2 / Δ ^ 2 * (2 * ((E : ℝ) / c)) * x := by gcongr
    _ = _ := by ring

end StrongKDesign

end

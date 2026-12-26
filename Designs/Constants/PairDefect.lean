import Designs.KCopies.Step6DefectShrinks.StartValue

/-!
# Explicit constants for the decay of the relative entropy in one mixed sector

The real-arithmetic inequalities that show that the closed-form constants of `Results/ConstantsInternal.lean` dominate
the quantities of the argument. `Δ > 0` is a lower bound on the path gap (`PathGapGe q k Δ`,
`Designs/Model/PathGapStatement.lean`). The constants:

* Local comparison on a connected edge set (`Designs/KCopies/Step2GatesToRegion/RelativeEntropyForm.lean`):
  `lcC q k Δ M = (2 log 4 + 4 M k log q)/Δ + 4`, `lcE q k Δ b = 2 arbK4 · lcC q k Δ b` (shared twirl on `b` sites),
  `lcF q k Δ = 2 e^{33/32} · lcE q k Δ (32 pfW q k)` (independent twirl, any number of sites).
* One-gate inequality and boundary values: `rsR = 2^97 − 1`, `rsB0 = 128 k log q`, `rsCSk`, `rsBk`.
* Block scale: `rsM q k Δ = max (32 pfW q k) ⌈log₂ rsP1⌉`, of order `log k + log (1/Δ)`; blocks have between
  `2 rsM` and `9 rsM + 1` sites. `rsC7k q k M` bounds the coefficient of the static bound on such blocks.

## Main results

* `stepCS_le_rsCSk`, `stepCS_rs_nonneg`: the step constant `cS` is at most `rsCSk`;
* `lem7C_le_rsC7k`: the Lemma 7 coefficient is at most `rsC7k`;
* `seed_le_rsBk`, `rsBk_pos`: the boundary constants are at most `rsBk`;
* `rsM_ge`, `sixteen_le_rsM`, `rsP1_le_two_pow`, positivity of the constants;
* `small1_rs`: the smallness condition on the first correction term;
* `term2_arith`: the arithmetic of the second remainder term.
-/

noncomputable section

namespace StrongKDesign

/-! ## Basic facts -/

theorem rs_log_q_nonneg {q : ℕ} (hq : 2 ≤ q) : 0 ≤ Real.log q :=
  Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))

theorem rs_log_q_pos {q : ℕ} (hq : 2 ≤ q) : 0 < Real.log q :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < q))

theorem rs_log_q_ge {q : ℕ} (hq : 2 ≤ q) : (69 : ℝ) / 100 ≤ Real.log q := by
  have h1 := Real.log_two_gt_d9
  have h2 : Real.log 2 ≤ Real.log q :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  norm_num at h1
  linarith

theorem rsR_nonneg : 0 ≤ rsR := by
  unfold rsR
  have : (1 : ℝ) ≤ 2 ^ 97 := one_le_pow₀ (by norm_num)
  linarith

theorem one_add_rsR : 1 + rsR = 2 ^ 97 := by
  unfold rsR; ring

theorem rsB0_nonneg {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : 0 ≤ rsB0 q k := by
  unfold rsB0
  have := rs_log_q_nonneg hq
  positivity

theorem bellK0_le_k {r r' k : ℕ} (hrk : (r + 1) + (r' + 1) ≤ k) : bellK0 r r' ≤ k := by
  unfold bellK0
  have : (((r + 1) + (r' + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast hrk
  push_cast at this
  linarith

theorem lcC_ge_four {q : ℕ} (hq : 1 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) : 4 ≤ lcC q k Δ M := by
  unfold lcC
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have : 0 ≤ 2 * Real.log 4 + 4 * (M : ℝ) * (k : ℝ) * Real.log q :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hlog)
  have := div_nonneg this hΔ.le
  linarith

theorem lcE_pos' {q : ℕ} (hq : 2 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (b : ℕ) : 0 < lcE q k Δ b := by
  unfold lcE
  have h1 := arbK4_ge_four (k := k) (show 1 ≤ q by omega) hΔ
  have h2 := lcC_ge_four (show 1 ≤ q by omega) k hΔ b
  have : 0 < arbK4 q k Δ := by linarith
  have : 0 < lcC q k Δ b := by linarith
  positivity

theorem pfGamma_pos' : 0 < pfGamma := by
  unfold pfGamma; exact Real.exp_pos _

theorem lcF_pos' {q : ℕ} (hq : 2 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) : 0 < lcF q k Δ := by
  unfold lcF
  have := lcE_pos' hq k hΔ (32 * pfW q k)
  have := pfGamma_pos'
  positivity

theorem five_le_pfW (q k : ℕ) : 5 ≤ pfW q k := le_max_left _ _

/-! ## C1 to C3: domination of the step, Lemma 7 and seed constants -/

theorem stepCS_le_rsCSk {q k r r' : ℕ} (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) :
    stepCS q r r' rsR (rsB0 q k) 36 (1 / 65) ≤ rsCSk q k := by
  unfold stepCS rsCSk
  have hK := bellK0_le_k hrk
  have hlog := rs_log_q_nonneg hq
  have h1 : (1 + rsR) * (3 + 8 * bellK0 r r' * Real.log q) ≤ 2 ^ 97 * (3 + 8 * k * Real.log q) := by
    rw [one_add_rsR]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hK hlog]
  have h2 : rsB0 q k * 36 * (1 + 1 / (1 / 65 : ℝ)) * (2 + 1 / 65) = rsB0 q k * 36 * 66 * (131 / 65) := by
    ring
  linarith

theorem stepCS_rs_nonneg {q k r r' : ℕ} (hq : 2 ≤ q) :
    0 ≤ stepCS q r r' rsR (rsB0 q k) 36 (1 / 65) := by
  unfold stepCS
  have hlog := rs_log_q_nonneg hq
  have hB := rsB0_nonneg hq k
  have hK := bellK0_pos r r'
  have hR := rsR_nonneg
  have h1 : 0 ≤ (1 + rsR) * (3 + 8 * bellK0 r r' * Real.log q) := by positivity
  have h2 : 0 ≤ rsB0 q k * 36 * (1 + 1 / (1 / 65 : ℝ)) * (2 + 1 / 65) := by positivity
  linarith

theorem lem7C_le_rsC7k {q k r r' : ℕ} (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) (M : ℕ) :
    lem7C q r r' (9 * M + 1) ≤ rsC7k q k M := by
  unfold lem7C rsC7k
  have hK := bellK0_le_k hrk
  have hlog := rs_log_q_nonneg hq
  set N : ℝ := ((9 * M + 1 : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hx : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  have hy : (0 : ℝ) ≤ (r' : ℝ) + 1 := by positivity
  have hK' : (r : ℝ) + 1 + ((r' : ℝ) + 1) ≤ k := by unfold bellK0 at hK; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hxy : ((r : ℝ) + 1) * ((r' : ℝ) + 1) ≤ (k : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((r : ℝ) - r'), mul_le_mul hK' hK' (by positivity) hk0]
  have hI : 10 + 52 / 5 * (2 * bellK0 r r' * N * Real.log q) ≤ 10 + 104 / 5 * k * N * Real.log q := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hN0) hlog
    nlinarith [this]
  have hI0 : 0 ≤ 10 + 52 / 5 * (2 * bellK0 r r' * N * Real.log q) := by
    have := bellK0_pos r r'
    positivity
  have h24 : 24 * ((r : ℝ) + 1) * ((r' : ℝ) + 1) ≤ 6 * (k : ℝ) ^ 2 := by nlinarith
  have h24' : (0 : ℝ) ≤ 6 * (k : ℝ) ^ 2 := by positivity
  calc 24 * ((r : ℝ) + 1) * ((r' : ℝ) + 1) * (10 + 52 / 5 * (2 * bellK0 r r' * N * Real.log q))
      ≤ 6 * (k : ℝ) ^ 2 * (10 + 52 / 5 * (2 * bellK0 r r' * N * Real.log q)) :=
        mul_le_mul_of_nonneg_right h24 hI0
    _ ≤ 6 * (k : ℝ) ^ 2 * (10 + 104 / 5 * k * N * Real.log q) :=
        mul_le_mul_of_nonneg_left hI h24'

theorem seed_le_rsBk {q k r r' : ℕ} (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) :
    seedC1 q r r' rsR (rsB0 q k) + seedC2 (rsB0 q k) 36 ≤ rsBk q k := by
  unfold seedC1 seedC2 rsBk
  have hK := bellK0_le_k hrk
  have hlog := rs_log_q_nonneg hq
  have hR := rsR_nonneg
  have h1 := mul_le_mul_of_nonneg_right hK hlog
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hR) hlog
  nlinarith [h1, h2]

theorem rsBk_pos {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : 0 < rsBk q k := by
  unfold rsBk
  have hlog := rs_log_q_nonneg hq
  have hB := rsB0_nonneg hq k
  have hR := rsR_nonneg
  have : 0 ≤ (6 * (k : ℝ) + 6 + 2 * rsR * k) * Real.log q := by positivity
  linarith

/-! ## C4: positivity and size -/

theorem rsCSk_pos {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : 0 < rsCSk q k := by
  unfold rsCSk
  have hlog := rs_log_q_nonneg hq
  have hB := rsB0_nonneg hq k
  have h1 : 0 < (2 : ℝ) ^ 97 * (3 + 8 * k * Real.log q) := by positivity
  have h2 : 0 ≤ rsB0 q k * 36 * 66 * (131 / 65) := by positivity
  linarith

theorem rsC7k_pos {q : ℕ} (hq : 2 ≤ q) {k : ℕ} (hk : 2 ≤ k) (M : ℕ) : 0 < rsC7k q k M := by
  unfold rsC7k
  have hlog := rs_log_q_nonneg hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  positivity

theorem rsP1_pos {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) : 0 < rsP1 q k Δ := by
  unfold rsP1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog := rs_log_q_pos hq
  have hC := rsCSk_pos hq k
  have hF := lcF_pos' hq k hΔ
  positivity

theorem rsM_ge (q k : ℕ) (Δ : ℝ) : 32 * pfW q k ≤ rsM q k Δ := le_max_left _ _

theorem sixteen_le_rsM (q k : ℕ) (Δ : ℝ) : 16 ≤ rsM q k Δ := by
  have := rsM_ge q k Δ
  have := five_le_pfW q k
  omega

theorem rsP1_le_two_pow {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) :
    rsP1 q k Δ ≤ 2 ^ rsM q k Δ :=
  two_pow_ge_of_logb (rsP1_pos hq hk hΔ) (le_max_right _ _)

theorem rsM_pos (q k : ℕ) (Δ : ℝ) : (0 : ℝ) < rsM q k Δ := by
  have := sixteen_le_rsM q k Δ
  exact_mod_cast (by omega : 0 < rsM q k Δ)

/-! ## C5: smallness of the first correction -/

theorem rsC7k_mul_le {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {M : ℕ} (hM : 16 ≤ M) :
    rsC7k q k M * ((9 * M + 1 : ℕ) : ℝ) * (M : ℝ) ^ 2 ≤
      13200 * (k : ℝ) ^ 3 * Real.log q * (M : ℝ) ^ 4 := by
  unfold rsC7k
  have hL := rs_log_q_ge hq
  have hL0 := rs_log_q_nonneg hq
  have hkk : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (16 : ℝ) ≤ M := by exact_mod_cast hM
  have hNe : ((9 * M + 1 : ℕ) : ℝ) = 9 * (M : ℝ) + 1 := by push_cast; ring
  rw [hNe]
  generalize Real.log q = L at *
  generalize (k : ℝ) = kk at *
  generalize (M : ℝ) = m at *
  have h1 : 32 ≤ kk * m := by nlinarith
  have h2 : 22 ≤ kk * m * L := by
    have := mul_le_mul h1 hL (by norm_num) (by linarith)
    linarith
  have hkL : 0 ≤ kk * L := by positivity
  have hN : 9 * m + 1 ≤ 10 * m := by linarith
  have h3 := mul_le_mul_of_nonneg_left hN hkL
  have hA : 10 + 104 / 5 * kk * (9 * m + 1) * L ≤ 220 * kk * m * L := by nlinarith [h3, h2]
  have hB : 6 * kk ^ 2 * (10 + 104 / 5 * kk * (9 * m + 1) * L) ≤ 1320 * kk ^ 3 * m * L := by
    calc 6 * kk ^ 2 * (10 + 104 / 5 * kk * (9 * m + 1) * L) ≤ 6 * kk ^ 2 * (220 * kk * m * L) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = 1320 * kk ^ 3 * m * L := by ring
  have hC : (9 * m + 1) * m ^ 2 ≤ 10 * m ^ 3 := by nlinarith [sq_nonneg m]
  calc 6 * kk ^ 2 * (10 + 104 / 5 * kk * (9 * m + 1) * L) * (9 * m + 1) * m ^ 2
      = (6 * kk ^ 2 * (10 + 104 / 5 * kk * (9 * m + 1) * L)) * ((9 * m + 1) * m ^ 2) := by ring
    _ ≤ (1320 * kk ^ 3 * m * L) * (10 * m ^ 3) :=
        mul_le_mul hB hC (by positivity) (by positivity)
    _ = 13200 * kk ^ 3 * L * m ^ 4 := by ring

theorem small1_rs_aux {q k r r' : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ)
    (hrk : (r + 1) + (r' + 1) ≤ k) {M : ℕ} (hM : 16 ≤ M) (hP : rsP1 q k Δ ≤ 2 ^ M) :
    lem7C q r r' (9 * M + 1) * (1 / (q : ℝ) ^ (2 * M) *
      (stepCS q r r' rsR (rsB0 q k) 36 (1 / 65) * lcF q k Δ *
        (SetChain.countConst (stepLam q (1 / 8)) * 6 * ((9 * M + 1 : ℕ) : ℝ))) *
      (1 / (1 / (25 * (M : ℝ) ^ 2)))) ≤ 1 / 4 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hQ : (0 : ℝ) < (q : ℝ) ^ (2 * M) := by positivity
  have hlam0 := stepLam_eighth_pos hq
  have hlam1 := stepLam_eighth_le hq
  have hcc1 := countConst_le hlam0 hlam1
  have hcc0 := countConst_nonneg hlam0 (by linarith)
  have hF := (lcF_pos' hq k hΔ).le
  have hS0 := stepCS_rs_nonneg (k := k) (r := r) (r' := r') hq
  have hS1 := stepCS_le_rsCSk hq hrk
  have hC0 := (rsCSk_pos hq k).le
  have hA := lem7C_le_rsC7k hq hrk M
  have hW := rsC7k_mul_le hq hk hM
  have hlog := rs_log_q_nonneg hq
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN0 : (0 : ℝ) ≤ ((9 * M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm4 : (M : ℝ) ^ 4 ≤ 2 ^ M := by exact_mod_cast pow_four_le_two_pow hM
  have h2 : rsP1 q k Δ * (M : ℝ) ^ 4 ≤ (q : ℝ) ^ (2 * M) := by
    calc rsP1 q k Δ * (M : ℝ) ^ 4 ≤ 2 ^ M * 2 ^ M :=
          mul_le_mul hP hm4 (by positivity) (by positivity)
      _ ≤ (q : ℝ) ^ (2 * M) := two_pow_mul_two_pow_le hq M
  rw [one_div_one_div]
  generalize hSd : stepCS q r r' rsR (rsB0 q k) 36 (1 / 65) = S at *
  generalize hcd : SetChain.countConst (stepLam q (1 / 8)) = cc at *
  generalize hFd : lcF q k Δ = F at *
  generalize hNd : ((9 * M + 1 : ℕ) : ℝ) = N at *
  generalize hAd : lem7C q r r' (9 * M + 1) = A at *
  generalize hQd : (q : ℝ) ^ (2 * M) = Q at *
  have hX : A * N * (M : ℝ) ^ 2 ≤ 13200 * (k : ℝ) ^ 3 * Real.log q * (M : ℝ) ^ 4 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hN0) (sq_nonneg _)) hW
  have hSF : S * F ≤ rsCSk q k * F := mul_le_mul_of_nonneg_right hS1 hF
  have hY : S * F * cc ≤ rsCSk q k * F * 2700000 :=
    mul_le_mul hSF hcc1 hcc0 (mul_nonneg hC0 hF)
  have hY0 : 0 ≤ S * F * cc := mul_nonneg (mul_nonneg hS0 hF) hcc0
  have hW0 : 0 ≤ 13200 * (k : ℝ) ^ 3 * Real.log q * (M : ℝ) ^ 4 := by positivity
  have hprod := mul_le_mul hX hY hY0 hW0
  have key : A * (1 / Q * (S * F * (cc * 6 * N)) * (25 * (M : ℝ) ^ 2)) =
      (A * N * (M : ℝ) ^ 2) * (S * F * cc) * 150 / Q := by ring
  have e : 13200 * (k : ℝ) ^ 3 * Real.log q * (M : ℝ) ^ 4 * (rsCSk q k * F * 2700000) * 150 =
      rsP1 q k Δ * (M : ℝ) ^ 4 / 4 := by
    unfold rsP1
    rw [← hFd]
    ring
  rw [key, div_le_iff₀ hQ]
  have := mul_le_mul_of_nonneg_right hprod (show (0 : ℝ) ≤ 150 by norm_num)
  linarith

theorem small1_rs {q k r r' : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ)
    (hrk : (r + 1) + (r' + 1) ≤ k) :
    lem7C q r r' (9 * rsM q k Δ + 1) * (1 / (q : ℝ) ^ (2 * rsM q k Δ) *
      (stepCS q r r' rsR (rsB0 q k) 36 (1 / 65) * lcF q k Δ *
        (SetChain.countConst (stepLam q (1 / 8)) * 6 * ((9 * rsM q k Δ + 1 : ℕ) : ℝ))) *
      (1 / (1 / (25 * ((rsM q k Δ : ℕ) : ℝ) ^ 2)))) ≤ 1 / 4 :=
  small1_rs_aux hq hk hΔ hrk (sixteen_le_rsM q k Δ) (rsP1_le_two_pow hq hk hΔ)

/-! ## C8, C9: the two remainder terms -/

theorem term2_arith {c0 c7 nn mu bk t : ℝ} (h0 : 0 < c0) (h7 : 0 < c7) (hn : 0 < nn) (hm : 0 < mu)
    (hb : 0 < bk) (ht : 0 < t) :
    20 * c0 * c7 * nn * mu * (bk * (2 / (80 * c0 * c7 * nn * mu * bk / t))) = t / 2 := by
  field_simp
  ring

end StrongKDesign

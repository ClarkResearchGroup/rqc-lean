import StrongKDesign.MiddleArbConst
import StrongKDesign.RandomEdge.SingleStatement
import StrongKDesign.Tools.BellDefect.DefectStepArith

/-!
# Numbers in the bounds for the pair defect

The constants that several files of the entropy bound for the pair defect share, and their signs. No operators appear
in this file. The constants `lcC`, `lcE`, `lcF` are defined in the Statement file
`StrongKDesign/RandomEdge/SingleStatement.lean`, `bellK0` and `stepCS` in
`StrongKDesign/Tools/BellDefect/DefectStepArith.lean`.

## Main definitions

* `lem7C q r r' b = 24 (r+1)(r'+1) (10 + 52/5 · 2 K₀ b log q)`: the coefficient of the source estimate (Lemma 7) on at
  most `b` sites.
* `seedC1`, `seedC2`: slope and intercept of the bound on the defect of a state with small pair weights.
* `sdR`, `sdB0`, `sdCS`, `sdB`: the fixed numbers `R = 2^97 - 1`, `B0 = 128 k log q`, the step constant `cS` and the
  boundary constant `b0`.

## Main results

* `lcC_nonneg`, `lcE_nonneg`, `lcE_mono`, `lcF_nonneg`, `lem7C_nonneg`, `lem7C_mono`, `seedC1_nonneg`,
  `seedC2_nonneg`, `one_le_sdR`, `sdB0_nonneg`, `sdCS_nonneg`, `sdB_nonneg`: signs and monotonicity.
* `blockCoef_le_lcC`: the coefficient of Lemma 4.3 on at most `M` sites is at most `lcC q k Δ M`.
-/

noncomputable section

namespace StrongKDesign

/-! ## The local comparison -/

section LocalComparison

theorem lcC_nonneg {q : ℕ} (hq : 1 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) : 0 ≤ lcC q k Δ M := by
  unfold lcC
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have : 0 ≤ 2 * Real.log 4 + 4 * (M : ℝ) * (k : ℝ) * Real.log q :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hlog)
  have := div_nonneg this hΔ.le
  linarith

theorem lcE_nonneg {q : ℕ} (hq : 1 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (b : ℕ) : 0 ≤ lcE q k Δ b :=
  mul_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) (arbK4_ge_four hq hΔ))) (lcC_nonneg hq k hΔ b)

/-- The coefficient of Lemma 4.3 on `2 ≤ m ≤ M` sites in a sector with `p + p' ≤ k` is at most `lcC q k Δ M`. -/
theorem blockCoef_le_lcC {q k : ℕ} {Δ : ℝ} (p p' : ℕ) (hq : 1 ≤ q) (hΔ : 0 < Δ) (hpk : p + p' ≤ k) {m M : ℕ}
    (hm : 2 ≤ m) (hmM : m ≤ M) :
    (2 * Real.log 4 + 4 * ((m * (p + p') : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ) ≤ lcC q k Δ M := by
  unfold lcC
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hm' : ((m * (p + p') : ℕ) : ℝ) ≤ (M : ℝ) * (k : ℝ) := by
    have : m * (p + p') ≤ M * k := Nat.mul_le_mul hmM hpk
    exact_mod_cast this
  have hnum : 2 * Real.log 4 + 4 * ((m * (p + p') : ℕ) : ℝ) * Real.log q ≤
      2 * Real.log 4 + 4 * (M : ℝ) * (k : ℝ) * Real.log q := by
    have := mul_le_mul_of_nonneg_right hm' hlogq
    nlinarith
  have hb1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
  exact add_le_add (div_le_div_of_nonneg_right hnum hΔ.le) (div_le_self (by norm_num) hb1)

end LocalComparison

/-! ## Sums over blocks -/

section BlockSums

/-- The coefficient of Lemma 7 for blocks of at most `b` sites. -/
def lem7C (q r r' b : ℕ) : ℝ :=
  24 * ((r : ℝ) + 1) * ((r' : ℝ) + 1) * (10 + 52 / 5 * (2 * bellK0 r r' * b * Real.log q))

theorem bellK0_nonneg (r r' : ℕ) : 0 ≤ bellK0 r r' := by
  unfold bellK0
  positivity

theorem lem7C_mono {q : ℕ} (hq : 1 ≤ q) (r r' : ℕ) {a b : ℕ} (hab : a ≤ b) :
    lem7C q r r' a ≤ lem7C q r r' b := by
  unfold lem7C
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h2K : 0 ≤ 2 * bellK0 r r' := mul_nonneg (by norm_num) (bellK0_nonneg r r')
  have h1 : 2 * bellK0 r r' * a * Real.log q ≤ 2 * bellK0 r r' * b * Real.log q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab' h2K) hlog
  have h0 : (0 : ℝ) ≤ 24 * ((r : ℝ) + 1) * ((r' : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem lem7C_nonneg {q : ℕ} (hq : 1 ≤ q) (r r' b : ℕ) : 0 ≤ lem7C q r r' b := by
  refine le_trans ?_ (lem7C_mono hq r r' (Nat.zero_le b))
  unfold lem7C
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  positivity

theorem lcE_mono {q : ℕ} (hq : 1 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) {a b : ℕ} (hab : a ≤ b) :
    lcE q k Δ a ≤ lcE q k Δ b := by
  unfold lcE
  have hK : 0 ≤ 2 * arbK4 q k Δ := by linarith [arbK4_ge_four (k := k) hq hΔ]
  refine mul_le_mul_of_nonneg_left ?_ hK
  unfold lcC
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h1 : 4 * (a : ℝ) * k * Real.log q ≤ 4 * (b : ℝ) * k * Real.log q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)) hlog
  have h2 : 2 * Real.log 4 + 4 * (a : ℝ) * k * Real.log q ≤ 2 * Real.log 4 + 4 * (b : ℝ) * k * Real.log q := by
    linarith
  have := div_le_div_of_nonneg_right h2 hΔ.le
  linarith

theorem lcF_nonneg {q : ℕ} (hq : 1 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) : 0 ≤ lcF q k Δ :=
  mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (lcE_nonneg hq k hΔ _)

end BlockSums

/-! ## The value after the seed -/

section StartValue

variable {q r r' : ℕ}

/-- The slope constant of the boundary bound. -/
def seedC1 (q r r' : ℕ) (R B0 : ℝ) : ℝ :=
  3 * (2 * bellK0 r r' + 2) * Real.log q + 2 * R * bellK0 r r' * Real.log q + 8 * B0

/-- The intercept constant of the boundary bound. -/
def seedC2 (B0 N : ℝ) : ℝ := 2 + 8 * B0 * N

theorem seedC1_nonneg (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) {B0 : ℝ} (hB0 : 0 ≤ B0) :
    0 ≤ seedC1 q r r' R B0 := by
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hK := bellK0_pos r r'
  unfold seedC1
  have h1 : 0 ≤ 3 * (2 * bellK0 r r' + 2) * Real.log q := by positivity
  have h2 : 0 ≤ 2 * R * bellK0 r r' * Real.log q := by positivity
  linarith

theorem seedC2_nonneg {B0 : ℝ} (hB0 : 0 ≤ B0) {N : ℝ} (hN : 0 ≤ N) : 0 ≤ seedC2 B0 N := by
  unfold seedC2
  have : 0 ≤ 8 * B0 * N := by positivity
  linarith

end StartValue

/-! ## The decay theorem -/

section Decay

/-- `R = 2^97 - 1`. -/
def sdR : ℝ := 2 ^ 97 - 1

/-- `B0 = 128 k log q`. -/
def sdB0 (q k : ℕ) : ℝ := 128 * k * Real.log q

/-- The step constant `cS`. -/
def sdCS (q k r r' : ℕ) : ℝ := stepCS q r r' sdR (sdB0 q k) 36 (1 / 65)

/-- The boundary constant `b0`. -/
def sdB (q k r r' : ℕ) : ℝ := seedC1 q r r' sdR (sdB0 q k) + seedC2 (sdB0 q k) 36

theorem one_le_sdR : (1 : ℝ) ≤ sdR := by unfold sdR; norm_num

theorem sdB0_nonneg {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : 0 ≤ sdB0 q k := by
  unfold sdB0
  have := log_nonneg_of_two_le hq
  positivity

theorem sdCS_nonneg {q : ℕ} (hq : 2 ≤ q) (k r r' : ℕ) : 0 ≤ sdCS q k r r' := by
  unfold sdCS stepCS
  have := log_nonneg_of_two_le hq
  have := bellK0_pos r r'
  have := sdB0_nonneg hq k
  have := one_le_sdR
  have h1 : 0 ≤ (1 + sdR) * (3 + 8 * bellK0 r r' * Real.log q) := by
    apply mul_nonneg <;> positivity
  have h2 : 0 ≤ sdB0 q k * 36 * (1 + 1 / (1 / 65 : ℝ)) * (2 + 1 / 65) := by positivity
  linarith

theorem sdB_nonneg {q : ℕ} (hq : 2 ≤ q) (k r r' : ℕ) : 0 ≤ sdB q k r r' := by
  unfold sdB
  have h1 := seedC1_nonneg (r := r) (r' := r') (by omega : 1 ≤ q) (by linarith [one_le_sdR]) (sdB0_nonneg hq k)
  have h2 := seedC2_nonneg (sdB0_nonneg hq k) (by norm_num : (0 : ℝ) ≤ 36)
  linarith

end Decay

end StrongKDesign

end

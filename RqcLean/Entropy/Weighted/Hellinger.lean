import RqcLean.Entropy.Weighted.Divergence
import RqcLean.Matrix.Positive.Factorization
import RqcLean.Matrix.Functions.SquareRoot

/-!
# A weighted squared Hellinger distance with a weight commuting with the second argument

For `W ⪰ 0` and matrices `x, y` put `U_W(x, y) = re tr(W (√x − √y)²)` (`whell`), where `√X = msqrt X`
(`RqcLean/Matrix/Functions/SquareRoot.lean`). This is the square-root analogue of the weighted divergence of
`RqcLean/Entropy/Weighted/Divergence.lean`.

Write `W = K K` with `K = √W` (Hermitian, commuting with `y`), diagonalize `x = Σ a_i |i⟩⟨i|`,
`y = Σ b_j |j'⟩⟨j'|` and put `k_ij = ⟨i|K|j'⟩`. Then `U_W(x, y) = Σ_{ij} (√a_i − √b_j)² |k_ij|²`
(`re_trace_whell_eq_sum`). The scalar identity
`∫₀^{π/2} sin²θ cos²θ (a − b)² / (sin²θ a + cos²θ b) dθ = (π/4)(√a − √b)²` (`integral_hellKer`) writes
`U_W(x, y) = (4/π) ∫₀^{π/2} sin²θ cos²θ q_{sin²θ}(x, y) dθ` with the quadratic forms `q_s = wdQuad` of
`Weighted/Divergence.lean`, whose Lagrangian characterization gives joint convexity and contraction under twirls.

## Main results

* (a) `whell_nonneg`: `0 ≤ U_W(x, y)` for `W ⪰ 0` and any `x, y`;
* (b) `whell_convex_comb`, `convexOn_whell`, `whell_sum_smul_le`: joint convexity on positive definite pairs
  with `Commute W y`;
* (c) `whell_conj_unitary`: `U_W(U x Uᴴ, U y Uᴴ) = U_W(x, y)` for a unitary `U` commuting with `W`;
* (d) `whell_groupTwirl_le`: `U_W(T x, T y) ≤ U_W(x, y)` for a group twirl `T = groupTwirl μ π` whose unitaries
  commute with `W`, and `x, y ≻ 0` with `Commute W y`;
* (e) `whell_mono`: `U_W(x, y) ≤ U_{W'}(x, y)` for `W ⪯ W'`;
* (f) `whell_triangle`: `U_W(x, z) ≤ (1 + t) U_W(x, y) + (1 + 1/t) U_W(y, z)` for `W ⪰ 0` and `t > 0`;
  `StrongKDesign.whell_swap`: symmetry;
* (g) `whell_le_wdiv`: `U_W(x, y) ≤ re tr(W f(x, y))` for `W ⪰ 0`, `x, y ≻ 0` and `Commute W y` (termwise in the double
  eigenbasis, from `hellFn_le_relEntFn`); in particular `whell_one_le_drelU`: `U_1(x, y) ≤ D̃(x‖y)`.

On the way: `re_trace_whell_eq_sum` (the double eigenbasis expansion), `integral_hellKer`,
`re_trace_whell_eq_integral`.
-/

noncomputable section

namespace Rqc

open Matrix MeasureTheory
open scoped ComplexOrder

/-! ## Scalar facts -/

/-- `(√a − √b)²`. -/
def hellFn (a b : ℝ) : ℝ := (Real.sqrt a - Real.sqrt b) ^ 2

/-- The kernel `sin²θ (1 − sin²θ)(a − b)² / (sin²θ a + (1 − sin²θ) b)`. -/
def hellKer (a b θ : ℝ) : ℝ :=
  Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) * (a - b) ^ 2 / (Real.sin θ ^ 2 * a + (1 - Real.sin θ ^ 2) * b)

theorem sin_sq_mem_Icc (θ : ℝ) : Real.sin θ ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one θ⟩

theorem continuous_hellKer {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Continuous (hellKer a b) := by
  show Continuous fun θ => Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) * (a - b) ^ 2 /
    (Real.sin θ ^ 2 * a + (1 - Real.sin θ ^ 2) * b)
  exact Continuous.div (by fun_prop) (by fun_prop) fun θ => (relEnt_den_pos ha hb (sin_sq_mem_Icc θ)).ne'

/-- An antiderivative of `hellKer (p²) (q²)`. -/
def hellPrim (p q θ : ℝ) : ℝ :=
  (p ^ 2 + q ^ 2) * θ - (p ^ 2 * (θ - Real.sin θ * Real.cos θ) / 2 + q ^ 2 * (θ + Real.sin θ * Real.cos θ) / 2) -
    p * q * (θ + Real.arctan ((p - q) * (Real.sin θ * Real.cos θ) /
      (q * Real.cos θ ^ 2 + p * Real.sin θ ^ 2)))

theorem hellPrim_den_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (θ : ℝ) :
    0 < q * Real.cos θ ^ 2 + p * Real.sin θ ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  rcases le_total p q with hpq | hpq
  · nlinarith [mul_nonneg (sub_nonneg.2 hpq) (sq_nonneg (Real.cos θ))]
  · nlinarith [mul_nonneg (sub_nonneg.2 hpq) (sq_nonneg (Real.sin θ))]

theorem arctan_deriv_alg {N M N' M' P D : ℝ} (hM : M ≠ 0) (hMN : M ^ 2 + N ^ 2 = D)
    (hX : N' * M - N * M' = P - D) :
    1 / (1 + (N / M) ^ 2) * ((N' * M - N * M') / M ^ 2) = (P - D) / D := by
  have hD : D ≠ 0 := by rw [← hMN]; positivity
  rw [← hX, ← hMN]
  rw [← hMN] at hD
  field_simp

theorem hasDerivAt_hellPrim {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (θ : ℝ) :
    HasDerivAt (hellPrim p q) (hellKer (p ^ 2) (q ^ 2) θ) θ := by
  unfold hellKer
  have h1 := Real.sin_sq_add_cos_sq θ
  have hM := hellPrim_den_pos hp hq θ
  have hs := Real.hasDerivAt_sin θ
  have hc := Real.hasDerivAt_cos θ
  have hsc : HasDerivAt (fun x => Real.sin x * Real.cos x) (Real.cos θ ^ 2 - Real.sin θ ^ 2) θ :=
    (hs.mul hc).congr_deriv (by ring)
  have hMd : HasDerivAt (fun x => q * Real.cos x ^ 2 + p * Real.sin x ^ 2)
      (2 * (p - q) * (Real.sin θ * Real.cos θ)) θ :=
    (((hc.pow 2).const_mul q).add ((hs.pow 2).const_mul p)).congr_deriv (by push_cast; ring)
  have hNd : HasDerivAt (fun x => (p - q) * (Real.sin x * Real.cos x))
      ((p - q) * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ := hsc.const_mul (p - q)
  set s := Real.sin θ
  set c := Real.cos θ
  set D := p ^ 2 * s ^ 2 + q ^ 2 * c ^ 2 with hDdef
  have hMN : (q * c ^ 2 + p * s ^ 2) ^ 2 + ((p - q) * (s * c)) ^ 2 = D := by
    linear_combination (c ^ 2 * q ^ 2 + p ^ 2 * s ^ 2) * h1
  have hX : (p - q) * (c ^ 2 - s ^ 2) * (q * c ^ 2 + p * s ^ 2) -
      (p - q) * (s * c) * (2 * (p - q) * (s * c)) = p * q - D := by
    linear_combination (c ^ 2 * p * q - c ^ 2 * q ^ 2 - p ^ 2 * s ^ 2 + p * q * s ^ 2 + p * q) * h1
  have hA : HasDerivAt (fun x => Real.arctan ((p - q) * (Real.sin x * Real.cos x) /
      (q * Real.cos x ^ 2 + p * Real.sin x ^ 2))) ((p * q - D) / D) θ :=
    (hNd.div hMd hM.ne').arctan.congr_deriv (arctan_deriv_alg hM.ne' hMN hX)
  have hfull := (((hasDerivAt_id' θ).const_mul (p ^ 2 + q ^ 2)).sub
    (((((hasDerivAt_id' θ).sub hsc).const_mul (p ^ 2)).div_const 2).add
      ((((hasDerivAt_id' θ).add hsc).const_mul (q ^ 2)).div_const 2))).sub
        (((hasDerivAt_id' θ).add hA).const_mul (p * q))
  convert hfull using 1
  · funext x
    rfl
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have hD' : D = s ^ 2 * p ^ 2 + (1 - s ^ 2) * q ^ 2 := by rw [hDdef, hc2]; ring
  have hD : 0 < s ^ 2 * p ^ 2 + (1 - s ^ 2) * q ^ 2 := by
    rw [← hD', ← hMN]
    positivity
  rw [hD', hc2]
  field_simp
  ring

/-- **Integral representation**, square form: `∫₀^{π/2} hellKer (p²) (q²) = (π/4)(p − q)²`. -/
theorem integral_hellKer_sq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), hellKer (p ^ 2) (q ^ 2) θ = Real.pi / 4 * (p - q) ^ 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_hellPrim hp hq θ)
    ((continuous_hellKer (by positivity) (by positivity)).intervalIntegrable _ _)]
  simp only [hellPrim, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]
  simp
  ring

/-- **Integral representation**: `∫₀^{π/2} sin²θ cos²θ (a − b)² / (sin²θ a + cos²θ b) dθ = (π/4)(√a − √b)²`. -/
theorem integral_hellKer {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), hellKer a b θ = Real.pi / 4 * hellFn a b := by
  have h := integral_hellKer_sq (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)
  rwa [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at h

/-! ## The double eigenbasis expansion -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

theorem conjDiag_mul_conjDiag_real {x : Mat} (hx : x.IsHermitian) (α β : ι → ℝ) :
    (hx.eigenvectorUnitary : Mat) * diagonal (fun i => ((α i : ℝ) : ℂ)) * (hx.eigenvectorUnitary : Mat)ᴴ *
        ((hx.eigenvectorUnitary : Mat) * diagonal (fun i => ((β i : ℝ) : ℂ)) * (hx.eigenvectorUnitary : Mat)ᴴ) =
      (hx.eigenvectorUnitary : Mat) * diagonal (fun i => ((α i * β i : ℝ) : ℂ)) *
        (hx.eigenvectorUnitary : Mat)ᴴ := by
  calc _ = (hx.eigenvectorUnitary : Mat) * (diagonal (fun i => ((α i : ℝ) : ℂ)) *
        ((hx.eigenvectorUnitary : Mat)ᴴ * (hx.eigenvectorUnitary : Mat)) *
          diagonal (fun i => ((β i : ℝ) : ℂ))) * (hx.eigenvectorUnitary : Mat)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [eig_unitary hx, Matrix.mul_one, diagonal_mul_diagonal]
        congr 3
        funext i
        push_cast
        rfl

theorem one_eq_conjDiag_real {x : Mat} (hx : x.IsHermitian) :
    (1 : Mat) = (hx.eigenvectorUnitary : Mat) * diagonal (fun _ => ((1 : ℝ) : ℂ)) *
      (hx.eigenvectorUnitary : Mat)ᴴ := by
  rw [Complex.ofReal_one]
  exact one_eq_conjDiag hx

/-- `re tr(Kᴴ (U diag α Uᴴ) K (V diag β Vᴴ)) = Σᵢⱼ α_i β_j |k_ij|²`. -/
theorem re_trace_sandwich_eq_sum {x y : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian) (K : Mat)
    (α β : ι → ℝ) :
    (Kᴴ * ((hx.eigenvectorUnitary : Mat) * diagonal (fun i => (α i : ℂ)) * (hx.eigenvectorUnitary : Mat)ᴴ) * K *
      ((hy.eigenvectorUnitary : Mat) * diagonal (fun j => (β j : ℂ)) * (hy.eigenvectorUnitary : Mat)ᴴ)).trace.re =
        ∑ i, ∑ j, α i * β j * Complex.normSq (ovl hx hy K i j) := by
  rw [trace_sandwich_conjDiag, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : star (((hx.eigenvectorUnitary : Mat)ᴴ * K * (hy.eigenvectorUnitary : Mat)) i j) * (α i : ℂ) *
      (((hx.eigenvectorUnitary : Mat)ᴴ * K * (hy.eigenvectorUnitary : Mat)) i j) * (β j : ℂ) =
      ((α i * β j * Complex.normSq (ovl hx hy K i j) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.ofReal_mul]
    unfold ovl
    ring
  rw [e, Complex.ofReal_re]

/-- The trace identity behind the double eigenbasis expansion, for `K = Kᴴ` commuting with `B`. -/
theorem trace_mul_sub_sq {K A B : Mat} (hK : Kᴴ = K) (hKB : Commute K B) :
    (K * K * (A - B) ^ 2).trace = (Kᴴ * (A * A) * K * 1).trace - (Kᴴ * A * K * B).trace -
      (Kᴴ * A * K * B).trace + (Kᴴ * 1 * K * (B * B)).trace := by
  rw [hK, sq]
  simp only [Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub, trace_sub]
  have t1 : (K * K * (A * A)).trace = (K * (A * A) * K).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm K]
  have t2 : (K * K * (A * B)).trace = (K * A * K * B).trace := by
    calc (K * K * (A * B)).trace = (K * (K * A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = (K * A * B * K).trace := trace_mul_comm _ _
      _ = (K * A * K * B).trace := by rw [Matrix.mul_assoc (K * A) B K, ← hKB.eq, ← Matrix.mul_assoc]
  have t3 : (K * K * (B * A)).trace = (K * A * K * B).trace := by
    calc (K * K * (B * A)).trace = ((K * K * B) * A).trace := by simp only [Matrix.mul_assoc]
      _ = (A * (K * K * B)).trace := trace_mul_comm _ _
      _ = ((A * K * B) * K).trace := by
          rw [Matrix.mul_assoc K K B, hKB.eq]
          simp only [Matrix.mul_assoc]
      _ = (K * (A * K * B)).trace := trace_mul_comm _ _
      _ = (K * A * K * B).trace := by simp only [Matrix.mul_assoc]
  rw [t1, t2, t3]
  ring

/-- **Double eigenbasis expansion.** For Hermitian `x, y` and `K = Kᴴ` commuting with `y`,
`re tr(K K (√x − √y)²) = Σᵢⱼ (√a_i − √b_j)² |k_ij|²`, `k = Uₓᴴ K U_y`. -/
theorem re_trace_whell_eq_sum {K x y : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian) (hK : Kᴴ = K)
    (hKy : Commute K y) :
    (K * K * (msqrt x - msqrt y) ^ 2).trace.re =
      ∑ i, ∑ j, hellFn (hx.eigenvalues i) (hy.eigenvalues j) * Complex.normSq (ovl hx hy K i j) := by
  have hKB : Commute K (msqrt y) := (hKy.symm.cfc_real Real.sqrt).symm
  rw [trace_mul_sub_sq hK hKB, Complex.add_re, Complex.sub_re, Complex.sub_re]
  set a := hx.eigenvalues
  set b := hy.eigenvalues
  have e1 : (Kᴴ * (msqrt x * msqrt x) * K * 1).trace.re =
      ∑ i, ∑ j, (Real.sqrt (a i) * Real.sqrt (a i)) * 1 * Complex.normSq (ovl hx hy K i j) := by
    rw [msqrt_eq_eig hx, conjDiag_mul_conjDiag_real hx, one_eq_conjDiag_real hy]
    exact re_trace_sandwich_eq_sum hx hy K _ _
  have e2 : (Kᴴ * msqrt x * K * msqrt y).trace.re =
      ∑ i, ∑ j, Real.sqrt (a i) * Real.sqrt (b j) * Complex.normSq (ovl hx hy K i j) := by
    rw [msqrt_eq_eig hx, msqrt_eq_eig hy]
    exact re_trace_sandwich_eq_sum hx hy K _ _
  have e3 : (Kᴴ * 1 * K * (msqrt y * msqrt y)).trace.re =
      ∑ i, ∑ j, 1 * (Real.sqrt (b j) * Real.sqrt (b j)) * Complex.normSq (ovl hx hy K i j) := by
    rw [msqrt_eq_eig hy, conjDiag_mul_conjDiag_real hy, one_eq_conjDiag_real hx]
    exact re_trace_sandwich_eq_sum hx hy K _ _
  rw [e1, e2, e3]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold hellFn
  ring

/-! ## The integral representation -/

theorem sin_sq_mul_wdQuad {x y : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian) (K : Mat) (θ : ℝ) :
    Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) * wdQuad hx hy K (Real.sin θ ^ 2) =
      ∑ i, ∑ j, hellKer (hx.eigenvalues i) (hy.eigenvalues j) θ * Complex.normSq (ovl hx hy K i j) := by
  unfold wdQuad hellKer
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  ring

theorem continuous_hellQuad {x y : Mat} (hx : x.PosDef) (hy : y.PosDef) (K : Mat) :
    Continuous (fun θ => Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) *
      wdQuad hx.isHermitian hy.isHermitian K (Real.sin θ ^ 2)) := by
  rw [show (fun θ => Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) *
      wdQuad hx.isHermitian hy.isHermitian K (Real.sin θ ^ 2)) = fun θ => ∑ i, ∑ j,
        hellKer (hx.isHermitian.eigenvalues i) (hy.isHermitian.eigenvalues j) θ *
          Complex.normSq (ovl hx.isHermitian hy.isHermitian K i j) from
    funext (sin_sq_mul_wdQuad hx.isHermitian hy.isHermitian K)]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_hellKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)).mul continuous_const

/-- **Integral representation**: `re tr(K K (√x − √y)²) = (4/π) ∫₀^{π/2} sin²θ cos²θ q_{sin²θ}(x, y) dθ` for
`K = Kᴴ` commuting with `y`. -/
theorem re_trace_whell_eq_integral {K x y : Mat} (hx : x.PosDef) (hy : y.PosDef) (hK : Kᴴ = K)
    (hKy : Commute K y) :
    (K * K * (msqrt x - msqrt y) ^ 2).trace.re = 4 / Real.pi * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) * wdQuad hx.isHermitian hy.isHermitian K (Real.sin θ ^ 2) := by
  rw [re_trace_whell_eq_sum hx.isHermitian hy.isHermitian hK hKy]
  simp_rw [sin_sq_mul_wdQuad hx.isHermitian hy.isHermitian K]
  have hint : ∀ i j, IntervalIntegrable (fun θ => hellKer (hx.isHermitian.eigenvalues i)
      (hy.isHermitian.eigenvalues j) θ * Complex.normSq (ovl hx.isHermitian hy.isHermitian K i j)) volume 0
        (Real.pi / 2) :=
    fun i j => ((continuous_hellKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun i _ => ?_]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_mul_const, integral_hellKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)]
    field_simp
  · exact (continuous_finsetSum _ fun j _ =>
      (continuous_hellKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)).mul
        continuous_const).intervalIntegrable _ _

end Spectral

/-! ## The main results -/

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- The weighted squared Hellinger distance `U_W(x, y) = re tr(W (√x − √y)²)`. -/
def whell (W x y : Mat) : ℝ := (W * (msqrt x - msqrt y) ^ 2).trace.re

/-- **(a) Positivity**: `0 ≤ re tr(W (√x − √y)²)` for `W ⪰ 0` and any `x, y`. -/
theorem whell_nonneg {W : Mat} (hW : W.PosSemidef) (x y : Mat) : 0 ≤ whell W x y := by
  obtain ⟨K, hK, hKK, -⟩ := exists_hermitian_sqrt hW
  set D := msqrt x - msqrt y
  have hD : Dᴴ = D := by rw [conjTranspose_sub, msqrt_conjTranspose, msqrt_conjTranspose]
  have e : (W * D ^ 2).trace = ((D * K)ᴴ * (D * K)).trace := by
    rw [← hKK, conjTranspose_mul, hD, hK, sq, Matrix.mul_assoc, trace_mul_comm K]
    simp only [Matrix.mul_assoc]
  unfold whell
  rw [e]
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (D * K)).trace_nonneg).1

/-- **(e) Monotonicity in the weight**: `U_W(x, y) ≤ U_{W'}(x, y)` for `W ⪯ W'`. -/
theorem whell_mono {W W' : Mat} (hle : (W' - W).PosSemidef) (x y : Mat) : whell W x y ≤ whell W' x y := by
  have h := whell_nonneg hle x y
  unfold whell at h ⊢
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at h
  linarith

/-- `√(U X Uᴴ) = U √X Uᴴ` for a unitary `U` and Hermitian `X`. -/
theorem msqrt_conj_unitary {U X : Mat} (hU : U ∈ unitaryGroup ι ℂ) (hX : X.IsHermitian) :
    msqrt (U * X * Uᴴ) = U * msqrt X * Uᴴ :=
  cfc_conj_of_supp hX (by rw [conjTranspose_mul_self_of_mem_unitaryGroup hU, Matrix.one_mul]) Real.sqrt
    Real.sqrt_zero

/-- **(c) Unitary covariance**: `U_W(U x Uᴴ, U y Uᴴ) = U_W(x, y)` for a unitary `U` commuting with `W`. -/
theorem whell_conj_unitary {W U x y : Mat} (hU : U ∈ unitaryGroup ι ℂ) (hWU : Commute W U)
    (hx : x.IsHermitian) (hy : y.IsHermitian) : whell W (U * x * Uᴴ) (U * y * Uᴴ) = whell W x y := by
  have hUU : Uᴴ * U = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hU
  have h1 : ∀ Z : Mat, Uᴴ * (U * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  unfold whell
  rw [msqrt_conj_unitary hU hx, msqrt_conj_unitary hU hy, ← Matrix.sub_mul, ← Matrix.mul_sub]
  set D := msqrt x - msqrt y
  have e : (U * D * Uᴴ) ^ 2 = U * D ^ 2 * Uᴴ := by
    rw [sq, sq]
    simp only [Matrix.mul_assoc, h1]
  rw [e]
  congr 1
  calc (W * (U * D ^ 2 * Uᴴ)).trace = (Uᴴ * (W * U * D ^ 2)).trace := by
        rw [trace_mul_comm Uᴴ]
        simp only [Matrix.mul_assoc]
    _ = (W * D ^ 2).trace := by
        rw [hWU.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]

theorem four_div_pi_nonneg : 0 ≤ 4 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le

/-- **(b) Joint convexity**, two-point form. -/
theorem whell_convex_comb {W x₁ x₂ y₁ y₂ : Mat} (hW : W.PosSemidef) (hx₁ : x₁.PosDef) (hx₂ : x₂.PosDef)
    (hy₁ : y₁.PosDef) (hy₂ : y₂.PosDef) (hWy₁ : Commute W y₁) (hWy₂ : Commute W y₂) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    whell W (a • x₁ + b • x₂) (a • y₁ + b • y₂) ≤ a * whell W x₁ y₁ + b * whell W x₂ y₂ := by
  obtain ⟨K, hK, hKK, hKc⟩ := exists_hermitian_sqrt hW
  have hx := posDef_convex_comb hx₁ hx₂ ha hb hab
  have hy := posDef_convex_comb hy₁ hy₂ ha hb hab
  have hWy : Commute W (a • y₁ + b • y₂) := (hWy₁.smul_right a).add_right (hWy₂.smul_right b)
  have hi₁ := (continuous_hellQuad hx₁ hy₁ K).intervalIntegrable (μ := volume) 0 (Real.pi / 2)
  have hi₂ := (continuous_hellQuad hx₂ hy₂ K).intervalIntegrable (μ := volume) 0 (Real.pi / 2)
  unfold whell
  rw [← hKK, re_trace_whell_eq_integral hx hy hK (hKc _ hWy),
    re_trace_whell_eq_integral hx₁ hy₁ hK (hKc _ hWy₁),
    re_trace_whell_eq_integral hx₂ hy₂ hK (hKc _ hWy₂), mul_left_comm a, mul_left_comm b, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ four_div_pi_nonneg
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi₁.const_mul a) (hi₂.const_mul b)]
  refine intervalIntegral.integral_mono_on (by positivity)
    ((continuous_hellQuad hx hy K).intervalIntegrable _ _) ((hi₁.const_mul a).add (hi₂.const_mul b))
      fun θ _ => ?_
  have hs := sin_sq_mem_Icc θ
  obtain ⟨w, hw⟩ := exists_wdLag_eq_wdQuad hx.isHermitian hy.isHermitian K (Real.sin θ ^ 2)
  have hq : wdQuad hx.isHermitian hy.isHermitian K (Real.sin θ ^ 2) ≤
      a * wdQuad hx₁.isHermitian hy₁.isHermitian K (Real.sin θ ^ 2) +
        b * wdQuad hx₂.isHermitian hy₂.isHermitian K (Real.sin θ ^ 2) := by
    rw [← hw, wdLag_add_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (wdLag_le_wdQuad hx₁ hy₁ hs K w) ha)
      (mul_le_mul_of_nonneg_left (wdLag_le_wdQuad hx₂ hy₂ hs K w) hb)
  have hc : 0 ≤ Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) := mul_nonneg hs.1 (by linarith [hs.2])
  calc Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) * wdQuad hx.isHermitian hy.isHermitian K (Real.sin θ ^ 2)
      ≤ Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) * (a * wdQuad hx₁.isHermitian hy₁.isHermitian K (Real.sin θ ^ 2) +
          b * wdQuad hx₂.isHermitian hy₂.isHermitian K (Real.sin θ ^ 2)) := mul_le_mul_of_nonneg_left hq hc
    _ = _ := by ring

/-- **(b) Joint convexity** of `(x, y) ↦ U_W(x, y)` on pairs of positive definite matrices with `y` commuting
with `W ⪰ 0`. -/
theorem convexOn_whell {W : Mat} (hW : W.PosSemidef) :
    ConvexOn ℝ {p : Mat × Mat | p.1.PosDef ∧ p.2.PosDef ∧ Commute W p.2} (fun p => whell W p.1 p.2) := by
  refine ⟨fun p hp q hq a b ha hb hab => ⟨posDef_convex_comb hp.1 hq.1 ha hb hab,
    posDef_convex_comb hp.2.1 hq.2.1 ha hb hab, (hp.2.2.smul_right a).add_right (hq.2.2.smul_right b)⟩,
    fun p hp q hq a b ha hb hab => ?_⟩
  simpa only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] using
    whell_convex_comb hW hp.1 hq.1 hp.2.1 hq.2.1 hp.2.2 hq.2.2 ha hb hab

/-- **(b) Joint convexity**, finite form: `U_W(Σ c_k x_k, Σ c_k y_k) ≤ Σ c_k U_W(x_k, y_k)` for `W ⪰ 0`,
`x_k, y_k ≻ 0` with `Commute W y_k`, and probability weights `c`. -/
theorem whell_sum_smul_le {κ : Type*} (t : Finset κ) (c : κ → ℝ) (xs ys : κ → Mat) {W : Mat}
    (hW : W.PosSemidef) (hc : ∀ k ∈ t, 0 ≤ c k) (hc1 : ∑ k ∈ t, c k = 1) (hx : ∀ k ∈ t, (xs k).PosDef)
    (hy : ∀ k ∈ t, (ys k).PosDef) (hWy : ∀ k ∈ t, Commute W (ys k)) :
    whell W (∑ k ∈ t, c k • xs k) (∑ k ∈ t, c k • ys k) ≤ ∑ k ∈ t, c k * whell W (xs k) (ys k) := by
  have h := (convexOn_whell hW).map_sum_le (t := t) (w := c) (p := fun k => (xs k, ys k)) hc hc1
    fun k hk => ⟨hx k hk, hy k hk, hWy k hk⟩
  have e1 : (∑ k ∈ t, c k • (xs k, ys k)).1 = ∑ k ∈ t, c k • xs k := by rw [Prod.fst_sum]; rfl
  have e2 : (∑ k ∈ t, c k • (xs k, ys k)).2 = ∑ k ∈ t, c k • ys k := by rw [Prod.snd_sum]; rfl
  simp only [e1, e2, smul_eq_mul] at h
  exact h

/-! ## Contraction under a group twirl -/

section Twirl

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

/-- **(d) Contraction under a group twirl**: `U_W(T x, T y) ≤ U_W(x, y)` for the twirl `T = groupTwirl μ π` of a
representation whose unitaries commute with `W ⪰ 0`, and `x, y ≻ 0` with `Commute W y`. -/
theorem whell_groupTwirl_le (π : G →ₜ* unitaryGroup ι ℂ) {W x y : Mat} (hW : W.PosSemidef)
    (hWπ : ∀ g, Commute W (π g : Mat)) (hx : x.PosDef) (hy : y.PosDef) (hWy : Commute W y) :
    whell W (groupTwirl μ π x) (groupTwirl μ π y) ≤ whell W x y := by
  obtain ⟨K, hK, hKK, hKc⟩ := exists_hermitian_sqrt hW
  have hpos : ∀ X : Mat, X.PosDef → (groupTwirl μ π X).PosDef := fun X hX =>
    posDef_map_of_unital (groupTwirl μ π) (fun Y hY => posSemidef_groupTwirl μ π hY) (groupTwirl_one μ π) hX
  have hTx := hpos x hx
  have hTy := hpos y hy
  have hWπ' : ∀ g, Commute W (π g : Mat)ᴴ := fun g => by
    have h := congrArg conjTranspose (hWπ g).eq
    rw [conjTranspose_mul, conjTranspose_mul, hW.isHermitian.eq] at h
    exact h.symm
  have hWTy : Commute W (groupTwirl μ π y) := by
    show W * groupTwirl μ π y = groupTwirl μ π y * W
    rw [groupTwirl_apply, mint_mul_left W (continuous_conj_rep π y), mint_mul_right W (continuous_conj_rep π y)]
    congr 1
    funext g
    exact (((hWπ g).mul_right hWy).mul_right (hWπ' g)).eq
  unfold whell
  rw [← hKK, re_trace_whell_eq_integral hTx hTy hK (hKc _ hWTy),
    re_trace_whell_eq_integral hx hy hK (hKc _ hWy)]
  refine mul_le_mul_of_nonneg_left ?_ four_div_pi_nonneg
  refine intervalIntegral.integral_mono_on (by positivity) ((continuous_hellQuad hTx hTy K).intervalIntegrable _ _)
    ((continuous_hellQuad hx hy K).intervalIntegrable _ _) fun θ _ => ?_
  have hs := sin_sq_mem_Icc θ
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hs.1 (by linarith [hs.2]))
  obtain ⟨w, hw⟩ := exists_wdLag_eq_wdQuad hTx.isHermitian hTy.isHermitian K (Real.sin θ ^ 2)
  rw [← hw, groupTwirl_apply, groupTwirl_apply,
    wdLag_mint μ K w _ (continuous_conj_rep π x) (continuous_conj_rep π y)]
  have hle : ∀ g, wdLag K w (Real.sin θ ^ 2) ((π g : Mat) * x * (π g : Mat)ᴴ) ((π g : Mat) * y * (π g : Mat)ᴴ) ≤
      wdQuad hx.isHermitian hy.isHermitian K (Real.sin θ ^ 2) := fun g =>
    (wdLag_conj K w _ (π g).2 (hKc _ (hWπ g)) x y).trans_le (wdLag_le_wdQuad hx hy hs K _)
  calc ∫ g, wdLag K w (Real.sin θ ^ 2) ((π g : Mat) * x * (π g : Mat)ᴴ) ((π g : Mat) * y * (π g : Mat)ᴴ) ∂μ
      ≤ ∫ _g, wdQuad hx.isHermitian hy.isHermitian K (Real.sin θ ^ 2) ∂μ :=
        integral_mono (integrable_of_cont_re (continuous_wdLag K w _ (continuous_conj_rep π x)
          (continuous_conj_rep π y))) (integrable_const _) hle
    _ = wdQuad hx.isHermitian hy.isHermitian K (Real.sin θ ^ 2) := by simp

end Twirl

end Main

/-! ## Triangle inequality and comparison with the weighted divergence -/

/-- `(√a − √b)² ≤ a log a − a log b − a + b` for `a, b > 0`. -/
theorem hellFn_le_relEntFn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : hellFn a b ≤ relEntFn a b := by
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 hb
  have haa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have h := Real.log_le_sub_one_of_pos (div_pos sb sa)
  rw [Real.log_div sb.ne' sa.ne', Real.log_sqrt hb.le, Real.log_sqrt ha.le] at h
  have h2 := mul_le_mul_of_nonneg_left h ha.le
  have e : a * (Real.sqrt b / Real.sqrt a - 1) = Real.sqrt a * Real.sqrt b - a := by
    calc a * (Real.sqrt b / Real.sqrt a - 1) = Real.sqrt a * Real.sqrt a * (Real.sqrt b / Real.sqrt a) - a := by
          rw [haa]; ring
      _ = Real.sqrt a * Real.sqrt b - a := by field_simp
  rw [e] at h2
  have hh : hellFn a b = a + b - 2 * (Real.sqrt a * Real.sqrt b) := by
    unfold hellFn
    rw [sub_sq, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    ring
  rw [hh]
  unfold relEntFn
  linarith

section Compare

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- `0 ≤ re tr(W M²)` for `W ⪰ 0` and Hermitian `M`. -/
theorem re_trace_mul_sq_nonneg {W M : Mat} (hW : W.PosSemidef) (hM : Mᴴ = M) : 0 ≤ (W * M ^ 2).trace.re := by
  obtain ⟨K, hK, hKK, -⟩ := exists_hermitian_sqrt hW
  have e : (W * M ^ 2).trace = ((M * K)ᴴ * (M * K)).trace := by
    rw [← hKK, conjTranspose_mul, hM, hK, sq, Matrix.mul_assoc, trace_mul_comm K]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (M * K)).trace_nonneg).1

/-- **Weighted squared triangle inequality**: `U_W(x, z) ≤ (1 + t) U_W(x, y) + (1 + 1/t) U_W(y, z)` for `W ⪰ 0`
and `t > 0`. -/
theorem whell_triangle {W : Mat} (hW : W.PosSemidef) (x y z : Mat) {t : ℝ} (ht : 0 < t) :
    whell W x z ≤ (1 + t) * whell W x y + (1 + 1 / t) * whell W y z := by
  set P := msqrt x - msqrt y with hPdef
  set Q := msqrt y - msqrt z with hQdef
  have hPQ : msqrt x - msqrt z = P + Q := by rw [hPdef, hQdef]; abel
  have hPh : Pᴴ = P := by rw [hPdef, conjTranspose_sub, msqrt_conjTranspose, msqrt_conjTranspose]
  have hQh : Qᴴ = Q := by rw [hQdef, conjTranspose_sub, msqrt_conjTranspose, msqrt_conjTranspose]
  have hM : ((t : ℂ) • P - Q)ᴴ = (t : ℂ) • P - Q := by
    rw [conjTranspose_sub, conjTranspose_smul, hPh, hQh, Complex.star_def, Complex.conj_ofReal]
  have h0 := re_trace_mul_sq_nonneg hW hM
  have e1 : (W * (P + Q) ^ 2).trace =
      (W * (P * P)).trace + (W * (P * Q)).trace + (W * (Q * P)).trace + (W * (Q * Q)).trace := by
    simp only [sq, Matrix.add_mul, Matrix.mul_add, trace_add]
    ring
  have e2 : (W * ((t : ℂ) • P - Q) ^ 2).trace = ((t ^ 2 : ℝ) : ℂ) * (W * (P * P)).trace -
      (t : ℂ) * (W * (P * Q)).trace - (t : ℂ) * (W * (Q * P)).trace + (W * (Q * Q)).trace := by
    simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
      smul_eq_mul]
    push_cast
    ring
  rw [e2] at h0
  unfold whell
  rw [hPQ, e1, sq P, sq Q]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at h0 ⊢
  set A := (W * (P * P)).trace.re
  set B := (W * (P * Q)).trace.re
  set C := (W * (Q * P)).trace.re
  set D := (W * (Q * Q)).trace.re
  have h1 := div_nonneg h0 ht.le
  have e3 : (t ^ 2 * A - t * B - t * C + D) / t = t * A - B - C + D / t := by
    field_simp
  have e4 : (1 + t) * A + (1 + 1 / t) * D - (A + B + C + D) = t * A - B - C + D / t := by ring
  linarith

/-- **`H² ≤ D`**: `U_W(x, y) ≤ re tr(W f(x, y))` for `W ⪰ 0`, `x, y ≻ 0` and `Commute W y`. -/
theorem whell_le_wdiv {W x y : Mat} (hW : W.PosSemidef) (hx : x.PosDef) (hy : y.PosDef) (hWy : Commute W y) :
    whell W x y ≤ (W * drelDens x y).trace.re := by
  obtain ⟨K, hK, hKK, hKc⟩ := exists_hermitian_sqrt hW
  unfold whell
  rw [← hKK, re_trace_whell_eq_sum hx.isHermitian hy.isHermitian hK (hKc _ hWy),
    re_trace_mul_drelDens_eq_sum hx.isHermitian hy.isHermitian hK (hKc _ hWy)]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hellFn_le_relEntFn (hx.eigenvalues_pos i) (hy.eigenvalues_pos j))
      (Complex.normSq_nonneg _)

/-- `U_1(x, y) ≤ D̃(x‖y)` for `x, y ≻ 0`. -/
theorem whell_one_le_drelU {x y : Mat} (hx : x.PosDef) (hy : y.PosDef) : whell 1 x y ≤ drelU x y := by
  refine (whell_le_wdiv PosSemidef.one hx hy (Commute.one_left y)).trans_eq ?_
  rw [re_trace_mul_drelDens]
  unfold drelU Drel
  simp only [Matrix.one_mul]

end Compare

end Rqc

namespace StrongKDesign

open Rqc

/-- `U_W(x, y) = U_W(y, x)`. -/
theorem whell_swap {ι : Type*} [Fintype ι] [DecidableEq ι] (W x y : Matrix ι ι ℂ) :
    whell W x y = whell W y x := by
  unfold whell
  rw [← neg_sub (msqrt x) (msqrt y), neg_sq]

end StrongKDesign

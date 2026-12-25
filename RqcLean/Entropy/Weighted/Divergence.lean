import RqcLean.Entropy.Weighted.Klein
import RqcLean.Entropy.DPI
import RqcLean.Channel.CondExp
import RqcLean.Channel.PolarIsometry
import RqcLean.Matrix.Positive.Factorization

/-!
# A weighted divergence with a weight commuting with the second argument

For `W ⪰ 0` and positive definite `x, y` put `V_W(x, y) = re tr(W f(x, y))`, `f(x, y) = x (log x − log y) − x + y`
(`drelDens`). The results of `RqcLean/Entropy/Weighted/Klein.lean` need `W` to commute with both `x` and `y`; here
`W` only commutes with `y`.

Write `W = K K` with `K = √W` (Hermitian, commuting with `y`), diagonalize `x = Σ a_i |i⟩⟨i|`, `y = Σ b_j |j'⟩⟨j'|`
and put `k_ij = ⟨i|K|j'⟩`. Then `V_W(x, y) = Σ_{ij} φ(a_i, b_j) |k_ij|²` with `φ(a, b) = a log a − a log b − a + b ≥ 0`
(`re_trace_mul_drelDens_eq_sum`). With `φ(a, b) = ∫₀¹ (1 − s)(a − b)² / (s a + (1 − s) b) ds` this is
`V_W(x, y) = ∫₀¹ (1 − s) q_s(x, y) ds`, and `q_s(x, y) = max_w L_s(w; x, y)` for the Lagrangian
`L_s(w; x, y) = 2 re tr(wᴴ(x K − K y)) − s re tr(wᴴ x w) − (1 − s) re tr(wᴴ w y)`, which is linear in `(x, y)` for
fixed `w` (`wdLag_le_wdQuad`, `exists_wdLag_eq_wdQuad`). Joint convexity and contraction under twirls follow.

## Main results

All for `W ⪰ 0` and positive definite `x, y` with `Commute W y`:

* (a) `wdiv_nonneg`: `0 ≤ re tr(W f(x, y))`;
* (b) `wdiv_convex_comb`, `convexOn_wdiv`, `wdiv_sum_smul_le`: joint convexity,
  `V_W(Σ c_k x_k, Σ c_k y_k) ≤ Σ c_k V_W(x_k, y_k)`;
* (c) `wdiv_conj_unitary`: `V_W(U x Uᴴ, U y Uᴴ) = V_W(x, y)` for a unitary `U` commuting with `W`;
* (d) `wdiv_groupTwirl_le`: `V_W(T x, T y) ≤ V_W(x, y)` for a group twirl `T = groupTwirl μ π` whose unitaries
  commute with `W`;
* (e) `wdiv_mono`: `V_W(x, y) ≤ V_{W'}(x, y)` for `W ⪯ W'`, both commuting with `y`.

On the way: `re_trace_mul_drelDens_eq_sum` (the double eigenbasis expansion), `integral_relEntKer` (the scalar
integral representation of `φ`), `re_trace_mul_drelDens_eq_integral`.
-/

noncomputable section

namespace Rqc

open Matrix MeasureTheory
open scoped ComplexOrder

/-! ## Scalar facts -/

/-- `φ(a, b) = a log a − a log b − a + b`. -/
def relEntFn (a b : ℝ) : ℝ := a * Real.log a - a * Real.log b - a + b

/-- The kernel `(1 − s)(a − b)² / (s a + (1 − s) b)` of the integral representation of `φ`. -/
def relEntKer (a b s : ℝ) : ℝ := (1 - s) * (a - b) ^ 2 / (s * a + (1 - s) * b)

theorem relEntFn_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ relEntFn a b := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have h2 : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h ha.le
  have e : a * (b / a - 1) = b - a := by field_simp
  rw [e, mul_sub] at h2
  unfold relEntFn
  linarith

theorem relEnt_den_pos {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < s * a + (1 - s) * b := by
  obtain ⟨h0, h1⟩ := hs
  rcases le_total a b with hab | hab
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hab)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 hab)]

theorem relEnt_den_pos' {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
    0 < s * a + (1 - s) * b :=
  relEnt_den_pos ha hb (by rwa [Set.uIcc_of_le zero_le_one] at hs)

theorem continuousOn_relEntKer {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (relEntKer a b) (Set.uIcc 0 1) := by
  show ContinuousOn (fun s => (1 - s) * (a - b) ^ 2 / (s * a + (1 - s) * b)) _
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => (relEnt_den_pos' ha hb hs).ne'

/-- **Integral representation**: `∫₀¹ (1 − s)(a − b)² / (s a + (1 − s) b) ds = a log a − a log b − a + b`. -/
theorem integral_relEntKer {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s in (0 : ℝ)..1, relEntKer a b s = relEntFn a b := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => a * Real.log (s * a + (1 - s) * b) - s * (a - b)) (relEntKer a b s) s := by
    intro s hs
    have hu := relEnt_den_pos' ha hb hs
    have h1 : HasDerivAt (fun s : ℝ => s * a + (1 - s) * b) (a - b) s := by
      have := ((hasDerivAt_id' s).mul_const a).add (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).mul_const b)
      convert this using 1
      ring
    have h2 := ((h1.log hu.ne').const_mul a).sub ((hasDerivAt_id' s).mul_const (a - b))
    convert h2 using 1
    unfold relEntKer
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuousOn_relEntKer ha hb).intervalIntegrable]
  unfold relEntFn
  norm_num
  ring

/-- `2 (a − b) re(w̄ k) − (s a + (1 − s) b) |w|² ≤ |(a − b) k|² / (s a + (1 − s) b)`. -/
theorem lagEntry_le {a b s : ℝ} (hc : 0 < s * a + (1 - s) * b) (w k : ℂ) :
    2 * (a - b) * (star w * k).re - (s * a + (1 - s) * b) * Complex.normSq w ≤
      Complex.normSq (((a - b : ℝ) : ℂ) * k) / (s * a + (1 - s) * b) := by
  rw [le_div_iff₀ hc]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [sq_nonneg ((a - b) * k.re - (s * a + (1 - s) * b) * w.re),
    sq_nonneg ((a - b) * k.im - (s * a + (1 - s) * b) * w.im)]

/-- Equality in `lagEntry_le` at `w = (a − b) k / (s a + (1 − s) b)`. -/
theorem lagEntry_opt (a b s : ℝ) (k : ℂ) :
    2 * (a - b) * (star (((s * a + (1 - s) * b)⁻¹ * (a - b) : ℝ) * k) * k).re -
        (s * a + (1 - s) * b) * Complex.normSq ((((s * a + (1 - s) * b)⁻¹ * (a - b) : ℝ) : ℂ) * k) =
      Complex.normSq (((a - b : ℝ) : ℂ) * k) / (s * a + (1 - s) * b) := by
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.normSq_ofReal]
  have e : (starRingEnd ℂ) k * k = (Complex.normSq k : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  rw [mul_assoc _ ((starRingEnd ℂ) k), e, ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp
  ring

/-! ## The double eigenbasis expansion -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- `tr(Aᴴ (U diag α Uᴴ) B (V diag β Vᴴ)) = Σᵢⱼ conj(Ã_ij) α_i B̃_ij β_j`, `Ã = Uᴴ A V`, `B̃ = Uᴴ B V`. -/
theorem trace_sandwich_conjDiag (A B U V : Mat) (α β : ι → ℂ) :
    (Aᴴ * (U * diagonal α * Uᴴ) * B * (V * diagonal β * Vᴴ)).trace =
      ∑ i, ∑ j, star ((Uᴴ * A * V) i j) * α i * (Uᴴ * B * V) i j * β j := by
  have e : (Aᴴ * (U * diagonal α * Uᴴ) * B * (V * diagonal β * Vᴴ)).trace =
      ((Uᴴ * A * V)ᴴ * diagonal α * (Uᴴ * B * V) * diagonal β).trace := by
    calc (Aᴴ * (U * diagonal α * Uᴴ) * B * (V * diagonal β * Vᴴ)).trace
          = ((Aᴴ * U * diagonal α * Uᴴ * B * V * diagonal β) * Vᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Vᴴ * (Aᴴ * U * diagonal α * Uᴴ * B * V * diagonal β)).trace := trace_mul_comm _ _
      _ = _ := by
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
  have h : ∀ j, ((Uᴴ * A * V)ᴴ * diagonal α * (Uᴴ * B * V) * diagonal β) j j =
      ∑ i, star ((Uᴴ * A * V) i j) * α i * (Uᴴ * B * V) i j * β j := by
    intro j
    rw [mul_diagonal, mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_diagonal, conjTranspose_apply]
  rw [e]
  simp only [Matrix.trace, Matrix.diag, h]
  exact Finset.sum_comm

/-- The overlap `Uₓᴴ M U_y` of `M` between the eigenbases of the Hermitian `x` and `y`. -/
def ovl {x y : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian) (M : Mat) : Mat :=
  (hx.eigenvectorUnitary : Mat)ᴴ * M * (hy.eigenvectorUnitary : Mat)

theorem one_eq_conjDiag {x : Mat} (hx : x.IsHermitian) :
    (1 : Mat) = (hx.eigenvectorUnitary : Mat) * diagonal (fun _ => (1 : ℂ)) * (hx.eigenvectorUnitary : Mat)ᴴ := by
  rw [diagonal_one, Matrix.mul_one, eig_unitary' hx]

theorem self_mul_mlog_eq_conjDiag {x : Mat} (hx : x.IsHermitian) :
    x * mlog x = (hx.eigenvectorUnitary : Mat) *
      diagonal (fun i => ((hx.eigenvalues i * Real.log (hx.eigenvalues i) : ℝ) : ℂ)) *
        (hx.eigenvectorUnitary : Mat)ᴴ := by
  set U : Mat := ↑hx.eigenvectorUnitary
  calc x * mlog x = (U * diagonal (fun i => ((hx.eigenvalues i : ℝ) : ℂ)) * Uᴴ) *
        (U * diagonal (fun i => ((Real.log (hx.eigenvalues i) : ℝ) : ℂ)) * Uᴴ) := by
        rw [mlog_eq_eig hx]
        congr 1
        exact spec_eq hx
    _ = U * (diagonal (fun i => ((hx.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * U) *
        diagonal (fun i => ((Real.log (hx.eigenvalues i) : ℝ) : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [eig_unitary hx, Matrix.mul_one, diagonal_mul_diagonal]
        congr 2
        funext i
        push_cast
        ring

/-- **Double eigenbasis expansion.** For Hermitian `x, y` and `K = Kᴴ` commuting with `y`,
`re tr(K K f(x, y)) = Σᵢⱼ φ(a_i, b_j) |k_ij|²`, `k = Uₓᴴ K U_y`. -/
theorem re_trace_mul_drelDens_eq_sum {K x y : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian) (hK : Kᴴ = K)
    (hKy : Commute K y) :
    (K * K * drelDens x y).trace.re =
      ∑ i, ∑ j, relEntFn (hx.eigenvalues i) (hy.eigenvalues j) * Complex.normSq (ovl hx hy K i j) := by
  have hKl : Commute K (mlog y) := by
    rw [mlog_eq_cfc_log]
    exact (hKy.symm.cfc_real Real.log).symm
  set U : Mat := ↑hx.eigenvectorUnitary
  set V : Mat := ↑hy.eigenvectorUnitary
  set a := hx.eigenvalues
  set b := hy.eigenvalues
  have hterm : ∀ (α β : ι → ℝ), (Kᴴ * (U * diagonal (fun i => (α i : ℂ)) * Uᴴ) * K *
      (V * diagonal (fun j => (β j : ℂ)) * Vᴴ)).trace.re =
        ∑ i, ∑ j, α i * β j * Complex.normSq (ovl hx hy K i j) := by
    intro α β
    rw [trace_sandwich_conjDiag, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : star ((Uᴴ * K * V) i j) * (α i : ℂ) * (Uᴴ * K * V) i j * (β j : ℂ) =
        ((α i * β j * Complex.normSq (ovl hx hy K i j) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.ofReal_mul]
      unfold ovl
      ring
    rw [e, Complex.ofReal_re]
  have hone : diagonal (fun _ : ι => (1 : ℂ)) = diagonal (fun _ : ι => ((1 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_one]
  have e1 : (K * K * x * mlog x).trace.re = ∑ i, ∑ j, a i * Real.log (a i) * 1 * Complex.normSq (ovl hx hy K i j) := by
    have : (K * K * x * mlog x).trace = (Kᴴ * (x * mlog x) * K * 1).trace := by
      rw [hK, Matrix.mul_one, trace_mul_comm (K * (x * mlog x)) K]
      simp only [Matrix.mul_assoc]
    rw [this, self_mul_mlog_eq_conjDiag hx, one_eq_conjDiag hy, hone]
    exact hterm (fun i => a i * Real.log (a i)) (fun _ => 1)
  have e2 : (K * K * x * mlog y).trace.re = ∑ i, ∑ j, a i * Real.log (b j) * Complex.normSq (ovl hx hy K i j) := by
    have : (K * K * x * mlog y).trace = (Kᴴ * x * K * mlog y).trace := by
      rw [hK]
      calc (K * K * x * mlog y).trace = (K * (K * x * mlog y)).trace := by simp only [Matrix.mul_assoc]
        _ = (K * x * mlog y * K).trace := trace_mul_comm _ _
        _ = (K * x * K * mlog y).trace := by
            rw [Matrix.mul_assoc (K * x) (mlog y) K, ← hKl.eq, ← Matrix.mul_assoc]
    rw [this, mlog_eq_eig hy]
    conv_lhs => rw [spec_eq hx]
    exact hterm a (fun j => Real.log (b j))
  have e3 : (K * K * x).trace.re = ∑ i, ∑ j, a i * 1 * Complex.normSq (ovl hx hy K i j) := by
    have : (K * K * x).trace = (Kᴴ * x * K * 1).trace := by
      rw [hK, Matrix.mul_one, Matrix.mul_assoc, trace_mul_comm K (K * x)]
    rw [this, one_eq_conjDiag hy, hone]
    conv_lhs => rw [spec_eq hx]
    exact hterm a (fun _ => 1)
  have e4 : (K * K * y).trace.re = ∑ i, ∑ j, 1 * b j * Complex.normSq (ovl hx hy K i j) := by
    have : (K * K * y).trace = (Kᴴ * 1 * K * y).trace := by rw [hK, Matrix.mul_one]
    rw [this, one_eq_conjDiag hx, hone]
    conv_lhs => rw [spec_eq hy]
    exact hterm (fun _ => 1) b
  rw [re_trace_mul_drelDens, Matrix.mul_sub, trace_sub, Complex.sub_re, e1, e2, e3, e4]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold relEntFn
  ring

/-! ## The Lagrangian and the quadratic form `q_s` -/

/-- `q_s(x, y) = Σᵢⱼ |(a_i − b_j) k_ij|² / (s a_i + (1 − s) b_j)`, `k = Uₓᴴ K U_y`. -/
def wdQuad {x y : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian) (K : Mat) (s : ℝ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (((hx.eigenvalues i - hy.eigenvalues j : ℝ) : ℂ) * ovl hx hy K i j) /
    (s * hx.eigenvalues i + (1 - s) * hy.eigenvalues j)

/-- The Lagrangian `L_s(w; X, Y) = 2 re tr(wᴴ(X K − K Y)) − s re tr(wᴴ X w) − (1 − s) re tr(wᴴ w Y)`, written so
that it is visibly linear in `(X, Y)`. -/
def wdLag (K w : Mat) (s : ℝ) (X Y : Mat) : ℝ :=
  2 * (K * wᴴ * X).trace.re - s * (w * wᴴ * X).trace.re - 2 * (wᴴ * K * Y).trace.re -
    (1 - s) * (wᴴ * w * Y).trace.re

/-- The Lagrangian in the double eigenbasis. -/
theorem wdLag_eq_sum {x y : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian) (K w : Mat) (s : ℝ) :
    wdLag K w s x y = ∑ i, ∑ j, (2 * (hx.eigenvalues i - hy.eigenvalues j) *
      (star (ovl hx hy w i j) * ovl hx hy K i j).re -
        (s * hx.eigenvalues i + (1 - s) * hy.eigenvalues j) * Complex.normSq (ovl hx hy w i j)) := by
  have p1 : (K * wᴴ * x).trace = ∑ i, ∑ j, star (ovl hx hy w i j) * (hx.eigenvalues i : ℂ) *
      ovl hx hy K i j * 1 := by
    rw [show (K * wᴴ * x).trace = (wᴴ * x * K * 1).trace by
      rw [Matrix.mul_one, Matrix.mul_assoc, trace_mul_comm K]]
    conv_lhs => rw [one_eq_conjDiag hy, spec_eq hx]
    exact trace_sandwich_conjDiag _ _ _ _ _ _
  have p2 : (wᴴ * K * y).trace = ∑ i, ∑ j, star (ovl hx hy w i j) * 1 * ovl hx hy K i j *
      (hy.eigenvalues j : ℂ) := by
    rw [show (wᴴ * K * y).trace = (wᴴ * 1 * K * y).trace by rw [Matrix.mul_one]]
    conv_lhs => rw [one_eq_conjDiag hx, spec_eq hy]
    exact trace_sandwich_conjDiag _ _ _ _ _ _
  have p3 : (w * wᴴ * x).trace = ∑ i, ∑ j, star (ovl hx hy w i j) * (hx.eigenvalues i : ℂ) *
      ovl hx hy w i j * 1 := by
    rw [show (w * wᴴ * x).trace = (wᴴ * x * w * 1).trace by
      rw [Matrix.mul_one, Matrix.mul_assoc, trace_mul_comm w]]
    conv_lhs => rw [one_eq_conjDiag hy, spec_eq hx]
    exact trace_sandwich_conjDiag _ _ _ _ _ _
  have p4 : (wᴴ * w * y).trace = ∑ i, ∑ j, star (ovl hx hy w i j) * 1 * ovl hx hy w i j *
      (hy.eigenvalues j : ℂ) := by
    rw [show (wᴴ * w * y).trace = (wᴴ * 1 * w * y).trace by rw [Matrix.mul_one]]
    conv_lhs => rw [one_eq_conjDiag hx, spec_eq hy]
    exact trace_sandwich_conjDiag _ _ _ _ _ _
  unfold wdLag
  rw [p1, p2, p3, p4]
  simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
  ring

/-- **The variational bound**: `L_s(w; x, y) ≤ q_s(x, y)` for every `w`, `s ∈ [0, 1]`. -/
theorem wdLag_le_wdQuad {x y : Mat} (hx : x.PosDef) (hy : y.PosDef) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (K w : Mat) : wdLag K w s x y ≤ wdQuad hx.isHermitian hy.isHermitian K s := by
  rw [wdLag_eq_sum hx.isHermitian hy.isHermitian]
  unfold wdQuad
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact lagEntry_le (relEnt_den_pos (hx.eigenvalues_pos i) (hy.eigenvalues_pos j) hs) _ _

/-- The variational bound is attained. -/
theorem exists_wdLag_eq_wdQuad {x y : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian) (K : Mat) (s : ℝ) :
    ∃ w : Mat, wdLag K w s x y = wdQuad hx hy K s := by
  set M : Mat := Matrix.of fun i j => ((((s * hx.eigenvalues i + (1 - s) * hy.eigenvalues j)⁻¹ *
    (hx.eigenvalues i - hy.eigenvalues j) : ℝ) : ℂ) * ovl hx hy K i j)
  have hov : ovl hx hy ((hx.eigenvectorUnitary : Mat) * M * (hy.eigenvectorUnitary : Mat)ᴴ) = M := by
    unfold ovl
    simp only [← Matrix.mul_assoc]
    rw [eig_unitary hx, Matrix.one_mul, Matrix.mul_assoc, eig_unitary hy, Matrix.mul_one]
  refine ⟨(hx.eigenvectorUnitary : Mat) * M * (hy.eigenvectorUnitary : Mat)ᴴ, ?_⟩
  rw [wdLag_eq_sum hx hy, hov]
  unfold wdQuad
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact lagEntry_opt _ _ _ _

/-! ## The integral representation -/

theorem one_sub_mul_wdQuad {x y : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian) (K : Mat) (s : ℝ) :
    (1 - s) * wdQuad hx hy K s =
      ∑ i, ∑ j, relEntKer (hx.eigenvalues i) (hy.eigenvalues j) s * Complex.normSq (ovl hx hy K i j) := by
  unfold wdQuad relEntKer
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  ring

theorem continuousOn_wdQuad {x y : Mat} (hx : x.PosDef) (hy : y.PosDef) (K : Mat) :
    ContinuousOn (fun s => (1 - s) * wdQuad hx.isHermitian hy.isHermitian K s) (Set.uIcc 0 1) := by
  rw [show (fun s => (1 - s) * wdQuad hx.isHermitian hy.isHermitian K s) = fun s => ∑ i, ∑ j,
      relEntKer (hx.isHermitian.eigenvalues i) (hy.isHermitian.eigenvalues j) s *
        Complex.normSq (ovl hx.isHermitian hy.isHermitian K i j) from
    funext (one_sub_mul_wdQuad hx.isHermitian hy.isHermitian K)]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (continuousOn_relEntKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)).mul continuousOn_const

/-- **Integral representation**: `re tr(K K f(x, y)) = ∫₀¹ (1 − s) q_s(x, y) ds` for `K = Kᴴ` commuting with `y`. -/
theorem re_trace_mul_drelDens_eq_integral {K x y : Mat} (hx : x.PosDef) (hy : y.PosDef) (hK : Kᴴ = K)
    (hKy : Commute K y) :
    (K * K * drelDens x y).trace.re =
      ∫ s in (0 : ℝ)..1, (1 - s) * wdQuad hx.isHermitian hy.isHermitian K s := by
  rw [re_trace_mul_drelDens_eq_sum hx.isHermitian hy.isHermitian hK hKy]
  simp_rw [one_sub_mul_wdQuad hx.isHermitian hy.isHermitian K]
  have hint : ∀ i j, IntervalIntegrable (fun s => relEntKer (hx.isHermitian.eigenvalues i)
      (hy.isHermitian.eigenvalues j) s * Complex.normSq (ovl hx.isHermitian hy.isHermitian K i j)) volume 0 1 :=
    fun i j => ((continuousOn_relEntKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)).mul
      continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_finsetSum fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => hint i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_mul_const, integral_relEntKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)]
  · exact (continuousOn_finsetSum _ fun j _ =>
      (continuousOn_relEntKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)).mul continuousOn_const).intervalIntegrable

end Spectral

/-! ## The main results -/

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- **(a) Positivity**: `0 ≤ re tr(W f(x, y))` for `W ⪰ 0` commuting with `y` and `x, y ≻ 0`. -/
theorem wdiv_nonneg {W x y : Mat} (hW : W.PosSemidef) (hx : x.PosDef) (hy : y.PosDef) (hWy : Commute W y) :
    0 ≤ (W * drelDens x y).trace.re := by
  obtain ⟨K, hK, hKK, hKc⟩ := exists_hermitian_sqrt hW
  rw [← hKK, re_trace_mul_drelDens_eq_sum hx.isHermitian hy.isHermitian hK (hKc y hWy)]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (relEntFn_nonneg (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)) (Complex.normSq_nonneg _)

omit [DecidableEq ι] in
theorem re_trace_mul_add_smul (M X₁ X₂ : Mat) (a b : ℝ) :
    (M * (a • X₁ + b • X₂)).trace.re = a * (M * X₁).trace.re + b * (M * X₂).trace.re := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul, Complex.add_re,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

omit [DecidableEq ι] in
/-- The Lagrangian is linear in `(X, Y)`. -/
theorem wdLag_add_smul (K w : Mat) (s : ℝ) (x₁ x₂ y₁ y₂ : Mat) (a b : ℝ) :
    wdLag K w s (a • x₁ + b • x₂) (a • y₁ + b • y₂) = a * wdLag K w s x₁ y₁ + b * wdLag K w s x₂ y₂ := by
  unfold wdLag
  simp only [re_trace_mul_add_smul]
  ring

/-- **(b) Joint convexity**, two-point form. -/
theorem wdiv_convex_comb {W x₁ x₂ y₁ y₂ : Mat} (hW : W.PosSemidef) (hx₁ : x₁.PosDef) (hx₂ : x₂.PosDef)
    (hy₁ : y₁.PosDef) (hy₂ : y₂.PosDef) (hWy₁ : Commute W y₁) (hWy₂ : Commute W y₂) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    (W * drelDens (a • x₁ + b • x₂) (a • y₁ + b • y₂)).trace.re ≤
      a * (W * drelDens x₁ y₁).trace.re + b * (W * drelDens x₂ y₂).trace.re := by
  obtain ⟨K, hK, hKK, hKc⟩ := exists_hermitian_sqrt hW
  have hx := posDef_convex_comb hx₁ hx₂ ha hb hab
  have hy := posDef_convex_comb hy₁ hy₂ ha hb hab
  have hWy : Commute W (a • y₁ + b • y₂) := (hWy₁.smul_right a).add_right (hWy₂.smul_right b)
  have hi₁ := (continuousOn_wdQuad hx₁ hy₁ K).intervalIntegrable (μ := volume)
  have hi₂ := (continuousOn_wdQuad hx₂ hy₂ K).intervalIntegrable (μ := volume)
  rw [← hKK, re_trace_mul_drelDens_eq_integral hx hy hK (hKc _ hWy),
    re_trace_mul_drelDens_eq_integral hx₁ hy₁ hK (hKc _ hWy₁),
    re_trace_mul_drelDens_eq_integral hx₂ hy₂ hK (hKc _ hWy₂),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi₁.const_mul a) (hi₂.const_mul b)]
  refine intervalIntegral.integral_mono_on zero_le_one (continuousOn_wdQuad hx hy K).intervalIntegrable
    ((hi₁.const_mul a).add (hi₂.const_mul b)) fun s hs => ?_
  obtain ⟨w, hw⟩ := exists_wdLag_eq_wdQuad hx.isHermitian hy.isHermitian K s
  have hq : wdQuad hx.isHermitian hy.isHermitian K s ≤ a * wdQuad hx₁.isHermitian hy₁.isHermitian K s +
      b * wdQuad hx₂.isHermitian hy₂.isHermitian K s := by
    rw [← hw, wdLag_add_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (wdLag_le_wdQuad hx₁ hy₁ hs K w) ha)
      (mul_le_mul_of_nonneg_left (wdLag_le_wdQuad hx₂ hy₂ hs K w) hb)
  have h1s : 0 ≤ 1 - s := by linarith [hs.2]
  calc (1 - s) * wdQuad hx.isHermitian hy.isHermitian K s
      ≤ (1 - s) * (a * wdQuad hx₁.isHermitian hy₁.isHermitian K s +
          b * wdQuad hx₂.isHermitian hy₂.isHermitian K s) := mul_le_mul_of_nonneg_left hq h1s
    _ = _ := by ring

/-- **(b) Joint convexity** of `(x, y) ↦ re tr(W f(x, y))` on pairs of positive definite matrices with `y`
commuting with `W ⪰ 0`. -/
theorem convexOn_wdiv {W : Mat} (hW : W.PosSemidef) :
    ConvexOn ℝ {p : Mat × Mat | p.1.PosDef ∧ p.2.PosDef ∧ Commute W p.2}
      (fun p => (W * drelDens p.1 p.2).trace.re) := by
  refine ⟨fun p hp q hq a b ha hb hab => ⟨posDef_convex_comb hp.1 hq.1 ha hb hab,
    posDef_convex_comb hp.2.1 hq.2.1 ha hb hab, (hp.2.2.smul_right a).add_right (hq.2.2.smul_right b)⟩,
    fun p hp q hq a b ha hb hab => ?_⟩
  simpa only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] using
    wdiv_convex_comb hW hp.1 hq.1 hp.2.1 hq.2.1 hp.2.2 hq.2.2 ha hb hab

/-- **(b) Joint convexity**, finite form: `V_W(Σ c_k x_k, Σ c_k y_k) ≤ Σ c_k V_W(x_k, y_k)` for `W ⪰ 0`,
`x_k, y_k ≻ 0` with `Commute W y_k`, and probability weights `c`. -/
theorem wdiv_sum_smul_le {κ : Type*} (t : Finset κ) (c : κ → ℝ) (xs ys : κ → Mat) {W : Mat}
    (hW : W.PosSemidef) (hc : ∀ k ∈ t, 0 ≤ c k) (hc1 : ∑ k ∈ t, c k = 1) (hx : ∀ k ∈ t, (xs k).PosDef)
    (hy : ∀ k ∈ t, (ys k).PosDef) (hWy : ∀ k ∈ t, Commute W (ys k)) :
    (W * drelDens (∑ k ∈ t, c k • xs k) (∑ k ∈ t, c k • ys k)).trace.re ≤
      ∑ k ∈ t, c k * (W * drelDens (xs k) (ys k)).trace.re := by
  have h := (convexOn_wdiv hW).map_sum_le (t := t) (w := c) (p := fun k => (xs k, ys k)) hc hc1
    fun k hk => ⟨hx k hk, hy k hk, hWy k hk⟩
  have e1 : (∑ k ∈ t, c k • (xs k, ys k)).1 = ∑ k ∈ t, c k • xs k := by rw [Prod.fst_sum]; rfl
  have e2 : (∑ k ∈ t, c k • (xs k, ys k)).2 = ∑ k ∈ t, c k • ys k := by rw [Prod.snd_sum]; rfl
  simp only [e1, e2, smul_eq_mul] at h
  exact h

/-- `f(U x Uᴴ, U y Uᴴ) = U f(x, y) Uᴴ` for a unitary `U` and Hermitian `x, y`. -/
theorem drelDens_conj_unitary {U x y : Mat} (hU : U ∈ unitaryGroup ι ℂ) (hx : x.IsHermitian)
    (hy : y.IsHermitian) : drelDens (U * x * Uᴴ) (U * y * Uᴴ) = U * drelDens x y * Uᴴ := by
  have hUU : Uᴴ * U = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hU
  have h1 : ∀ Z : Mat, Uᴴ * (U * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  unfold drelDens
  rw [mlog_conj_of_supp hx (by rw [hUU, Matrix.one_mul]), mlog_conj_of_supp hy (by rw [hUU, Matrix.one_mul])]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, h1]

/-- **(c) Unitary covariance**: `V_W(U x Uᴴ, U y Uᴴ) = V_W(x, y)` for a unitary `U` commuting with `W`. -/
theorem wdiv_conj_unitary {W U x y : Mat} (hU : U ∈ unitaryGroup ι ℂ) (hWU : Commute W U)
    (hx : x.IsHermitian) (hy : y.IsHermitian) :
    (W * drelDens (U * x * Uᴴ) (U * y * Uᴴ)).trace.re = (W * drelDens x y).trace.re := by
  rw [drelDens_conj_unitary hU hx hy]
  congr 1
  calc (W * (U * drelDens x y * Uᴴ)).trace = (Uᴴ * (W * U * drelDens x y)).trace := by
        rw [trace_mul_comm Uᴴ]
        simp only [Matrix.mul_assoc]
    _ = (W * drelDens x y).trace := by
        rw [hWU.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, conjTranspose_mul_self_of_mem_unitaryGroup hU,
          Matrix.one_mul]

/-- **(e) Monotonicity in the weight**: `V_W(x, y) ≤ V_{W'}(x, y)` for `W ⪯ W'`, both commuting with `y`. -/
theorem wdiv_mono {W W' x y : Mat} (hle : (W' - W).PosSemidef) (hx : x.PosDef) (hy : y.PosDef)
    (hWy : Commute W y) (hW'y : Commute W' y) :
    (W * drelDens x y).trace.re ≤ (W' * drelDens x y).trace.re := by
  have h := wdiv_nonneg hle hx hy (hW'y.sub_left hWy)
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at h
  linarith

/-! ## Contraction under a group twirl -/

/-- The Lagrangian of conjugated arguments: `L_s(w; U X Uᴴ, U Y Uᴴ) = L_s(Uᴴ w U; X, Y)` for a unitary `U`
commuting with `K`. -/
theorem wdLag_conj (K w : Mat) (s : ℝ) {U : Mat} (hU : U ∈ unitaryGroup ι ℂ) (hKU : Commute K U) (X Y : Mat) :
    wdLag K w s (U * X * Uᴴ) (U * Y * Uᴴ) = wdLag K (Uᴴ * w * U) s X Y := by
  have hUU : Uᴴ * U = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hU
  have hUU' : U * Uᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hU
  have h2 : ∀ Z : Mat, U * (Uᴴ * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hKU' : K * Uᴴ = Uᴴ * K := by
    calc K * Uᴴ = Uᴴ * U * K * Uᴴ := by rw [hUU, Matrix.one_mul]
      _ = Uᴴ * (K * U) * Uᴴ := by rw [hKU.eq]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * K := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hUU', Matrix.mul_one]
  have hc : ∀ M Z : Mat, (M * (U * Z * Uᴴ)).trace = (Uᴴ * M * U * Z).trace := fun M Z => by
    calc (M * (U * Z * Uᴴ)).trace = ((M * U * Z) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (M * U * Z)).trace := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have m1 : Uᴴ * (K * wᴴ) * U = K * (Uᴴ * w * U)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc K, hKU']
    simp only [Matrix.mul_assoc]
  have m2 : Uᴴ * (w * wᴴ) * U = Uᴴ * w * U * (Uᴴ * w * U)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, h2]
  have m3 : Uᴴ * (wᴴ * K) * U = (Uᴴ * w * U)ᴴ * K := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [hKU.eq]
  have m4 : Uᴴ * (wᴴ * w) * U = (Uᴴ * w * U)ᴴ * (Uᴴ * w * U) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, h2]
  unfold wdLag
  rw [hc, hc, hc, hc, m1, m2, m3, m4]

section Twirl

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

omit [Group G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [DecidableEq ι] in
theorem continuous_re_trace_mul (M : Mat) {F : G → Mat} (hF : Continuous F) :
    Continuous fun g => (M * F g).trace.re :=
  Complex.continuous_re.comp (continuous_const.matrix_mul hF).matrix_trace

omit [Group G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [DecidableEq ι] in
theorem continuous_wdLag (K w : Mat) (s : ℝ) {F H : G → Mat} (hF : Continuous F) (hH : Continuous H) :
    Continuous fun g => wdLag K w s (F g) (H g) :=
  (((continuous_const.mul (continuous_re_trace_mul _ hF)).sub
    (continuous_const.mul (continuous_re_trace_mul _ hF))).sub
      (continuous_const.mul (continuous_re_trace_mul _ hH))).sub
        (continuous_const.mul (continuous_re_trace_mul _ hH))

omit [Group G] [DecidableEq ι] in
theorem re_trace_mul_mint (M : Mat) {F : G → Mat} (hF : Continuous F) :
    (M * mint μ F).trace.re = ∫ g, (M * F g).trace.re ∂μ := by
  rw [mint_mul_left M hF, trace_mint (continuous_const.matrix_mul hF)]
  exact (integral_re (integrable_of_cont ((continuous_const.matrix_mul hF).matrix_trace))).symm

omit [Group G] [DecidableEq ι] in
/-- The Lagrangian of entrywise integrals is the integral of the Lagrangian. -/
theorem wdLag_mint (K w : Mat) (s : ℝ) {F H : G → Mat} (hF : Continuous F) (hH : Continuous H) :
    wdLag K w s (mint μ F) (mint μ H) = ∫ g, wdLag K w s (F g) (H g) ∂μ := by
  have cA := continuous_const.mul (continuous_re_trace_mul (K * wᴴ) hF) (f := fun _ : G => (2 : ℝ))
  have cB := continuous_const.mul (continuous_re_trace_mul (w * wᴴ) hF) (f := fun _ : G => s)
  have cC := continuous_const.mul (continuous_re_trace_mul (wᴴ * K) hH) (f := fun _ : G => (2 : ℝ))
  have cD := continuous_const.mul (continuous_re_trace_mul (wᴴ * w) hH) (f := fun _ : G => 1 - s)
  unfold wdLag
  rw [integral_sub, integral_sub, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, re_trace_mul_mint μ _ hF, re_trace_mul_mint μ _ hF, re_trace_mul_mint μ _ hH,
    re_trace_mul_mint μ _ hH]
  all_goals first
    | exact integrable_of_cont_re ((cA.sub cB).sub cC)
    | exact integrable_of_cont_re (cA.sub cB)
    | exact integrable_of_cont_re cA
    | exact integrable_of_cont_re cB
    | exact integrable_of_cont_re cC
    | exact integrable_of_cont_re cD

/-- **(d) Contraction under a group twirl**: `V_W(T x, T y) ≤ V_W(x, y)` for the twirl `T = groupTwirl μ π` of a
representation whose unitaries commute with `W ⪰ 0`, and `x, y ≻ 0` with `Commute W y`. -/
theorem wdiv_groupTwirl_le (π : G →ₜ* unitaryGroup ι ℂ) {W x y : Mat} (hW : W.PosSemidef)
    (hWπ : ∀ g, Commute W (π g : Mat)) (hx : x.PosDef) (hy : y.PosDef) (hWy : Commute W y) :
    (W * drelDens (groupTwirl μ π x) (groupTwirl μ π y)).trace.re ≤ (W * drelDens x y).trace.re := by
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
  rw [← hKK, re_trace_mul_drelDens_eq_integral hTx hTy hK (hKc _ hWTy),
    re_trace_mul_drelDens_eq_integral hx hy hK (hKc _ hWy)]
  refine intervalIntegral.integral_mono_on zero_le_one (continuousOn_wdQuad hTx hTy K).intervalIntegrable
    (continuousOn_wdQuad hx hy K).intervalIntegrable fun s hs => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [hs.2])
  obtain ⟨w, hw⟩ := exists_wdLag_eq_wdQuad hTx.isHermitian hTy.isHermitian K s
  rw [← hw, groupTwirl_apply, groupTwirl_apply,
    wdLag_mint μ K w s (continuous_conj_rep π x) (continuous_conj_rep π y)]
  have hle : ∀ g, wdLag K w s ((π g : Mat) * x * (π g : Mat)ᴴ) ((π g : Mat) * y * (π g : Mat)ᴴ) ≤
      wdQuad hx.isHermitian hy.isHermitian K s := fun g =>
    (wdLag_conj K w s (π g).2 (hKc _ (hWπ g)) x y).trans_le (wdLag_le_wdQuad hx hy hs K _)
  calc ∫ g, wdLag K w s ((π g : Mat) * x * (π g : Mat)ᴴ) ((π g : Mat) * y * (π g : Mat)ᴴ) ∂μ
      ≤ ∫ _g, wdQuad hx.isHermitian hy.isHermitian K s ∂μ :=
        integral_mono (integrable_of_cont_re (continuous_wdLag K w s (continuous_conj_rep π x)
          (continuous_conj_rep π y))) (integrable_const _) hle
    _ = wdQuad hx.isHermitian hy.isHermitian K s := by simp

end Twirl

end Main

end Rqc

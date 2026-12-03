import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Basic
import RqcLean.Matrix.Penrose
import RqcLean.Channel.Strategy

/-!
# A uniform positive perturbation of a dominated effect

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), Lemma 3.2. Let `H, E ⪰ 0` and `0 ⪯ T ⪯ H + E`. There is
one operator `T₀` with `0 ⪯ T₀ ⪯ H` such that for every `J ⪰ 0`

  `|Tr((T − T₀) J)| ≤ Tr(E J) + 2 √(Tr(H J) Tr(E J))`.

`T₀` depends only on `T`, `H`, `E`, not on `J`. With `Tr(H J) ≤ 1` and `Tr(E J) ≤ δ/2` the bound is
`δ/2 + √(2δ)` (`exists_uniform_perturb_of_le`).

## Proof

Let `S = H + E` and let `W = Wᴴ` be the Moore–Penrose pseudo-inverse of `S` (`exists_hermitian_penrose_of_isHermitian`).
Since `0 ⪯ T ⪯ S`, `T` vanishes on the kernel of `S` (`mul_eq_zero_of_posSemidef_sub`), so `T = S W T W S`.
Expanding `S = H + E` gives `T = T₀ + F + X + Xᴴ` with `T₀ = H W T W H`, `F = E W T W E`, `X = H W T W E`.
The notes take a contraction `C = A⁺ √T`; here no square root is needed: `T₀ ⪯ H` follows from the identity
`H − H W T W H = K Kᴴ + (H W)(S − H)(H W)ᴴ + (H W)(S − T)(H W)ᴴ` with `H = Gᴴ G`, `K = Gᴴ − H W Gᴴ`
(`posSemidef_sub_mul_pinv_mul`), and likewise `F ⪯ E`. The cross term is bounded by the Cauchy–Schwarz inequality
for the Hilbert–Schmidt inner product (`norm_trace_mul_conjTranspose_le`).

## Main results

* `exists_uniform_perturb`: Lemma 3.2;
* `exists_uniform_perturb_of_le`: the form `δ/2 + √(2δ)` used in Eisert (3.26);
* `mul_eq_zero_of_posSemidef_sub`: `0 ⪯ T ⪯ S` and `S v = 0` give `T v = 0`;
* `exists_hermitian_penrose_of_isHermitian`: a Hermitian matrix has a Hermitian pseudo-inverse commuting with it;
* `posSemidef_sub_mul_pinv_mul`: `H W T W H ⪯ H` when `H, T ⪯ S` and `W S W = W`;
* `norm_trace_mul_conjTranspose_le`: `‖Tr(A Bᴴ)‖ ≤ √Tr(A Aᴴ) · √Tr(B Bᴴ)`, for rectangular matrices.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {m : Type*} [Fintype m] [DecidableEq m]

/-! ## Auxiliary facts -/

section Factor

open scoped MatrixOrder

/-- A positive semidefinite matrix is `yᴴ y`. -/
theorem exists_eq_conjTranspose_mul_self_of_posSemidef {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    ∃ y : Matrix m m ℂ, A = yᴴ * y := by
  obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.2 hA)
  exact ⟨y, hy⟩

end Factor

/-- If `0 ⪯ T ⪯ S` and `S v = 0`, then `T v = 0`. -/
theorem mul_eq_zero_of_posSemidef_sub {p : Type*} [Fintype p] {T S : Matrix m m ℂ} (hT : T.PosSemidef)
    (hST : (S - T).PosSemidef) {v : Matrix m p ℂ} (hv : S * v = 0) : T * v = 0 := by
  obtain ⟨z, rfl⟩ := exists_eq_conjTranspose_mul_self_of_posSemidef hT
  have h1 := (hST.conjTranspose_mul_mul_same v).trace_nonneg
  have h2 := (posSemidef_conjTranspose_mul_self (z * v)).trace_nonneg
  have e : vᴴ * (S - zᴴ * z) * v = -((z * v)ᴴ * (z * v)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc vᴴ S v, hv, Matrix.mul_zero, zero_sub,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, trace_neg] at h1
  have h3 : ((z * v)ᴴ * (z * v)).trace = 0 := le_antisymm (neg_nonneg.mp h1) h2
  rw [trace_conjTranspose_mul_self_eq_zero_iff] at h3
  rw [Matrix.mul_assoc, h3, Matrix.mul_zero]

/-- A Hermitian matrix has a Hermitian Moore–Penrose pseudo-inverse, which commutes with it. -/
theorem exists_hermitian_penrose_of_isHermitian {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ∃ W : Matrix m m ℂ, Wᴴ = W ∧ A * W * A = A ∧ W * A * W = W ∧ A * W = W * A := by
  obtain ⟨W, h1, h2, h3, h4⟩ := penrose_exists_of_isHermitian hA
  have hAh : Aᴴ = A := hA
  have hWh : Wᴴ = W := by
    refine penrose_unique A Wᴴ W ⟨?_, ?_, ?_, ?_⟩ ⟨h1, h2, h3, h4⟩
    · have := congrArg conjTranspose h1
      simpa only [conjTranspose_mul, hAh, Matrix.mul_assoc] using this
    · have := congrArg conjTranspose h2
      simpa only [conjTranspose_mul, hAh, Matrix.mul_assoc] using this
    · have h4' := h4
      rw [conjTranspose_mul, hAh] at h4'
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hAh]
      exact h4'.symm
    · have h3' := h3
      rw [conjTranspose_mul, hAh] at h3'
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hAh]
      exact h3'.symm
  refine ⟨W, hWh, h1, h2, ?_⟩
  have h3' := h3
  rw [conjTranspose_mul, hWh, hAh] at h3'
  exact h3'.symm

/-- `‖x‖²` as `x · x̄`. -/
theorem re_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']
  norm_cast

omit [DecidableEq m] in
/-- `Tr(A Aᴴ) = ∑ᵢⱼ ‖Aᵢⱼ‖²`, a nonnegative real number. -/
theorem trace_mul_conjTranspose_self_eq {n : Type*} [Fintype n] (A : Matrix m n ℂ) :
    (A * Aᴴ).trace = ((∑ x : m × n, ‖A x.1 x.2‖ ^ 2 : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact re_mul_star_self _

omit [DecidableEq m] in
/-- Cauchy–Schwarz for the Hilbert–Schmidt inner product: `‖Tr(A Bᴴ)‖ ≤ √Tr(A Aᴴ) · √Tr(B Bᴴ)`. -/
theorem norm_trace_mul_conjTranspose_le {n : Type*} [Fintype n] (A B : Matrix m n ℂ) :
    ‖(A * Bᴴ).trace‖ ≤ √((A * Aᴴ).trace.re) * √((B * Bᴴ).trace.re) := by
  rw [trace_mul_conjTranspose_self_eq, trace_mul_conjTranspose_self_eq, Complex.ofReal_re, Complex.ofReal_re]
  have e : (A * Bᴴ).trace = ∑ x : m × n, A x.1 x.2 * star (B x.1 x.2) := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
  rw [e]
  calc ‖∑ x : m × n, A x.1 x.2 * star (B x.1 x.2)‖ ≤ ∑ x : m × n, ‖A x.1 x.2‖ * ‖B x.1 x.2‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

omit [DecidableEq m] in
/-- `Tr(y A yᴴ) = Tr(A yᴴ y)`. -/
theorem trace_mul_mul_conjTranspose (y A : Matrix m m ℂ) : (y * A * yᴴ).trace = (A * (yᴴ * y)).trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm]

/-- If `0 ⪯ H ⪯ S`, `T ⪯ S` and `W = Wᴴ` with `W S W = W` (a Hermitian pseudo-inverse of `S`), then
`H W T W H ⪯ H`. -/
theorem posSemidef_sub_mul_pinv_mul {H S T W : Matrix m m ℂ} (hH : H.PosSemidef) (hSH : (S - H).PosSemidef)
    (hST : (S - T).PosSemidef) (hW : Wᴴ = W) (hWSW : W * S * W = W) :
    (H - H * W * T * W * H).PosSemidef := by
  obtain ⟨G, rfl⟩ := exists_eq_conjTranspose_mul_self_of_posSemidef hH
  have h1 := posSemidef_self_mul_conjTranspose (Gᴴ - Gᴴ * G * W * Gᴴ)
  have h2 := hSH.mul_mul_conjTranspose_same (Gᴴ * G * W)
  have h3 := hST.mul_mul_conjTranspose_same (Gᴴ * G * W)
  have e : (Gᴴ - Gᴴ * G * W * Gᴴ) * (Gᴴ - Gᴴ * G * W * Gᴴ)ᴴ + Gᴴ * G * W * (S - Gᴴ * G) * (Gᴴ * G * W)ᴴ +
      Gᴴ * G * W * (S - T) * (Gᴴ * G * W)ᴴ =
      (Gᴴ * G - Gᴴ * G * W * T * W * (Gᴴ * G)) +
        (Gᴴ * G * (W * S * W - W) * (Gᴴ * G) + Gᴴ * G * (W * S * W - W) * (Gᴴ * G)) := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hW]
    noncomm_ring
  rw [hWSW, sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero] at e
  rw [← e]
  exact (h1.add h2).add h3

/-! ## Lemma 3.2 -/

/-- **Eisert notes, Lemma 3.2.** For `H, E ⪰ 0` and `0 ⪯ T ⪯ H + E` there is one `T₀` with `0 ⪯ T₀ ⪯ H` and
`‖Tr((T − T₀) J)‖ ≤ Tr(E J) + 2 √(Tr(H J) Tr(E J))` for every `J ⪰ 0`. -/
theorem exists_uniform_perturb {H E T : Matrix m m ℂ} (hH : H.PosSemidef) (hE : E.PosSemidef)
    (hT : T.PosSemidef) (hTHE : (H + E - T).PosSemidef) :
    ∃ T₀ : Matrix m m ℂ, T₀.PosSemidef ∧ (H - T₀).PosSemidef ∧ ∀ J : Matrix m m ℂ, J.PosSemidef →
      ‖((T - T₀) * J).trace‖ ≤ (E * J).trace.re + 2 * √((H * J).trace.re * (E * J).trace.re) := by
  have hS : (H + E).PosSemidef := hH.add hE
  obtain ⟨W, hW, h1, h2, -⟩ := exists_hermitian_penrose_of_isHermitian hS.isHermitian
  have hSH : (H + E - H).PosSemidef := by rw [add_sub_cancel_left]; exact hE
  have hSE : (H + E - E).PosSemidef := by rw [add_sub_cancel_right]; exact hH
  have hHh : Hᴴ = H := hH.isHermitian
  have hEh : Eᴴ = E := hE.isHermitian
  have hTh : Tᴴ = T := hT.isHermitian
  -- `T` lives on the support of `S = H + E`
  have hT0 : T * (1 - W * (H + E)) = 0 := by
    refine mul_eq_zero_of_posSemidef_sub hT hTHE ?_
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h1, sub_self]
  have hTr : T = T * (W * (H + E)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hT0
    exact hT0
  have hTl : T = (H + E) * W * T := by
    have := congrArg conjTranspose hTr
    rwa [conjTranspose_mul, conjTranspose_mul, hTh, hW, hS.isHermitian.eq] at this
  have hTeq : T = (H + E) * W * T * W * (H + E) := by
    calc T = (H + E) * W * T := hTl
      _ = (H + E) * W * (T * (W * (H + E))) := by rw [← hTr]
      _ = (H + E) * W * T * W * (H + E) := by simp only [Matrix.mul_assoc]
  have e : T = H * W * T * W * H + E * W * T * W * E + H * W * T * W * E + E * W * T * W * H := by
    calc T = (H + E) * W * T * W * (H + E) := hTeq
      _ = _ := by noncomm_ring
  have e2 : T - H * W * T * W * H = E * W * T * W * E + H * W * T * W * E + E * W * T * W * H := by
    calc T - H * W * T * W * H =
        (H * W * T * W * H + E * W * T * W * E + H * W * T * W * E + E * W * T * W * H) - H * W * T * W * H := by
          rw [← e]
      _ = _ := by abel
  -- the two diagonal pieces
  have hT₀ : (H * W * T * W * H).PosSemidef := by
    have := hT.mul_mul_conjTranspose_same (H * W)
    simpa only [conjTranspose_mul, hW, hHh, Matrix.mul_assoc] using this
  have hHT₀ : (H - H * W * T * W * H).PosSemidef := posSemidef_sub_mul_pinv_mul hH hSH hTHE hW h2
  have hEF : (E - E * W * T * W * E).PosSemidef := posSemidef_sub_mul_pinv_mul hE hSE hTHE hW h2
  refine ⟨H * W * T * W * H, hT₀, hHT₀, fun J hJ => ?_⟩
  obtain ⟨y, hy⟩ := exists_eq_conjTranspose_mul_self_of_posSemidef hJ
  obtain ⟨z, hz⟩ := exists_eq_conjTranspose_mul_self_of_posSemidef hT
  have hJh : Jᴴ = J := hJ.isHermitian
  set a := y * H * W * zᴴ with ha
  set b := y * E * W * zᴴ with hb
  have eX : (H * W * T * W * E * J).trace = (a * bᴴ).trace := by
    have : a * bᴴ = y * (H * W * T * W * E) * yᴴ := by
      rw [ha, hb, hz]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hW, hEh, Matrix.mul_assoc]
    rw [this, trace_mul_mul_conjTranspose, ← hy]
  have eT₀ : (H * W * T * W * H * J).trace = (a * aᴴ).trace := by
    have : a * aᴴ = y * (H * W * T * W * H) * yᴴ := by
      rw [ha, hz]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hW, hHh, Matrix.mul_assoc]
    rw [this, trace_mul_mul_conjTranspose, ← hy]
  have eF : (E * W * T * W * E * J).trace = (b * bᴴ).trace := by
    have : b * bᴴ = y * (E * W * T * W * E) * yᴴ := by
      rw [hb, hz]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hW, hEh, Matrix.mul_assoc]
    rw [this, trace_mul_mul_conjTranspose, ← hy]
  have eXh : (E * W * T * W * H * J).trace = star (H * W * T * W * E * J).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hJh, trace_mul_comm]
    congr 2
    simp only [conjTranspose_mul, hW, hEh, hHh, hTh, Matrix.mul_assoc]
  have hsplit : ((T - H * W * T * W * H) * J).trace =
      (E * W * T * W * E * J).trace + ((H * W * T * W * E * J).trace + star (H * W * T * W * E * J).trace) := by
    rw [e2, Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, eXh, add_assoc]
  -- the numbers
  have hFre : ‖(E * W * T * W * E * J).trace‖ = (E * W * T * W * E * J).trace.re := by
    rw [eF, trace_mul_conjTranspose_self_eq, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hFE : (E * W * T * W * E * J).trace.re ≤ (E * J).trace.re := by
    have := re_trace_mul_nonneg hEF hJ
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at this
    linarith
  have hT₀H : (H * W * T * W * H * J).trace.re ≤ (H * J).trace.re := by
    have := re_trace_mul_nonneg hHT₀ hJ
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at this
    linarith
  have hHJ : 0 ≤ (H * J).trace.re := re_trace_mul_nonneg hH hJ
  have hCS : ‖(H * W * T * W * E * J).trace‖ ≤ √((H * J).trace.re) * √((E * J).trace.re) := by
    rw [eX]
    refine (norm_trace_mul_conjTranspose_le a b).trans ?_
    rw [← eT₀, ← eF]
    exact mul_le_mul (Real.sqrt_le_sqrt hT₀H) (Real.sqrt_le_sqrt hFE) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [hsplit, Real.sqrt_mul hHJ]
  have n1 := norm_add_le (E * W * T * W * E * J).trace
    ((H * W * T * W * E * J).trace + star (H * W * T * W * E * J).trace)
  have n2 := norm_add_le (H * W * T * W * E * J).trace (star (H * W * T * W * E * J).trace)
  rw [norm_star] at n2
  rw [hFre] at n1
  linarith

/-- Eisert (3.26): with `Tr(H J) ≤ 1` and `Tr(E J) ≤ δ/2`, the perturbation bound of Lemma 3.2 is
`δ/2 + √(2δ)`. -/
theorem exists_uniform_perturb_of_le {H E T : Matrix m m ℂ} (hH : H.PosSemidef) (hE : E.PosSemidef)
    (hT : T.PosSemidef) (hTHE : (H + E - T).PosSemidef) :
    ∃ T₀ : Matrix m m ℂ, T₀.PosSemidef ∧ (H - T₀).PosSemidef ∧ ∀ (δ : ℝ) (J : Matrix m m ℂ), J.PosSemidef →
      (H * J).trace.re ≤ 1 → (E * J).trace.re ≤ δ / 2 → ‖((T - T₀) * J).trace‖ ≤ δ / 2 + √(2 * δ) := by
  obtain ⟨T₀, h0, h1, h2⟩ := exists_uniform_perturb hH hE hT hTHE
  refine ⟨T₀, h0, h1, fun δ J hJ hHJ hEJ => (h2 J hJ).trans ?_⟩
  have hH0 : 0 ≤ (H * J).trace.re := re_trace_mul_nonneg hH hJ
  have hE0 : 0 ≤ (E * J).trace.re := re_trace_mul_nonneg hE hJ
  have hprod : (H * J).trace.re * (E * J).trace.re ≤ δ / 2 :=
    (mul_le_mul hHJ hEJ hE0 zero_le_one).trans_eq (one_mul _)
  have h4 : 2 * √((H * J).trace.re * (E * J).trace.re) = √(4 * ((H * J).trace.re * (E * J).trace.re)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h4]
  have h5 : √(4 * ((H * J).trace.re * (E * J).trace.re)) ≤ √(2 * δ) := Real.sqrt_le_sqrt (by linarith)
  linarith

end Rqc

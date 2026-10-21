import RqcLean.Haar.Twirl2
import RqcLean.Haar.Twirl3
import RqcLean.Haar.RowDirichlet
import RqcLean.Matrix.Pivot
import RqcLean.Spectral.PowerSums
import RqcLean.Haar.Basic
import RqcLean.Haar.Conj

/-!
# Diagonal moments of `U diag(c) U†`: the degree 2, 3 and 4 tables

For `c : Fin d → ℝ` with `Σ c = 0` put `C̃ = U diag(c) U†` (`Rqc.Cubic.Ct c U`, `U` Haar on `U(d)`) and let
`p_j = Σ c_i^j` (`Rqc.PowerSums.p`), `κ = d p₂/(d²−1)`. The degree-three table of `RqcLean.Haar.Twirl3` (the complex
patterns `Rqc.Cubic.m3`) is turned here into the real-valued moments of the diagonal entries `C̃_aa`, the off-diagonal
entries `C̃_ab` and the cubic cycle `C̃_ab C̃_bc C̃_ca`, in closed form in `p₂, p₃`, and the degree-four diagonal
moment `E C̃₁₁⁴ = (3p₂² + 6p₄)/(d(d+1)(d+2)(d+3))` and the fourth-moment bound `E (Σ K_i C̃_ii)⁴ ≤ c_b h₄ (Σ K²)²`
are proved. All declarations are in the namespace `Rqc.DiagMoments`.

* constants: `cb`, `h4` (degree four), `yP` (`E C̃₁₁² = p₂/(d(d+1))`), and the degree-three constants
  `h3 k3 g3 l3 f3 k111` and `omg` (`E|C̃_ab|² = κ/d`) as functions of `d` and `p₃`;
* section `closedForm`: `E_diag_mul_diag` (`E C̃_aa C̃_bb = −κ/d²`), `E_g3_closed`, `E_k3_closed`, `E_l3_closed`
  (the cubic patterns with the right-hand side written out in `p₃`), `E_u_colAbove`, `abs_g3_h3_le`;
* section `constForm`: the same table with the right-hand sides written with the constants (`E_h3`, `E_k3`, `E_g3`,
  `E_l3`, `E_uw`, `E_offdiag`, `E_f3`) and the two genuinely new degree-three moments `E_k111`
  (`E C̃_aa C̃_bb C̃_ee = k₁₁₁`) and `E_det3` (`E det C̃_[3] = 2p₃/(d(d−1)(d−2))`, with `det3` the expanded determinant);
* section `degree4`: `dm4`, its exchangeability and the five pattern values, the three trace relations
  `dm4_rel1..3`, `k22_le_h4`, `diag4_expand`, `diag4_scalar`, `diag4`;
* section `sphere4`: `Ct_zero_zero`, `sphere_moment4`, `m4diag_eq` (`E C̃₁₁⁴ = h₄`), `h4_bounds`. The Dirichlet moments
  they rest on (`Rqc.HC.dirichlet_moment`) are in `RqcLean.Haar.RowDirichlet`.

**Name trap.** `E_k3_closed` is `E[C̃_aa C̃_bb²]` while `E_k3` is `E[C̃_aa² C̃_bb] = k3 d c`: the roles of the two indices
are exchanged (the two theorems were proved in two different developments and are kept apart under different names).
`E_g3` is `E_g3_closed` with `g3 d c` unfolded (it is proved by it); `E_l3` and `E_k3` need a `field_simp`.

Not yet in this table (they are still part of the rate development and join it when its project files are cleaned up):
the generalisation `bulk_E_diag_colAbove` of `E_u_colAbove` to an arbitrary diagonal index `j < k`, and the variant of
`E_g3_closed` with the two indices exchanged.

The two `maxHeartbeats` overrides (`diag4_expand`, `diag4_scalar`) are the ones of the original proofs.
-/

noncomputable section

namespace Rqc.DiagMoments

/-! ## Constants

`cb d = 3(d²−3d+3)/((d−2)(d−3))` is the constant of the fourth-moment bound, `h4 d c = (3p₂² + 6p₄)/(d(d+1)(d+2)(d+3))`
the value of `E C̃₁₁⁴`, `yP d c = p₂/(d(d+1))` the value of `E C̃₁₁²`. The degree-three constants `h3 … k111` are the
values of the cubic patterns `E C̃_aa³`, `E C̃_aa² C̃_bb`, `E C̃_aa |C̃_ab|²`, `E C̃_cc |C̃_ab|²`,
`E C̃_ab C̃_bc C̃_ca`, `E C̃_aa C̃_bb C̃_cc`; `omg d c = κ/d = E|C̃_ab|²`. -/

section constants

/-- Lemma diag4: `c_b = 3(d² − 3d + 3)/((d−2)(d−3))` -/
def cb (d : ℝ) : ℝ := 3 * (d ^ 2 - 3 * d + 3) / ((d - 2) * (d - 3))

/-- Lemma diag4: `h₄ = (3p₂² + 6p₄)/(d(d+1)(d+2)(d+3))` (the value of `E C̃₁₁⁴` for `tr C = 0`) -/
def h4 (d : ℕ) (c : Fin d → ℝ) : ℝ :=
  (3 * Rqc.PowerSums.p c 2 ^ 2 + 6 * Rqc.PowerSums.p c 4) / ((d : ℝ) * (d + 1) * (d + 2) * (d + 3))

/-- `y = κ(d−1)/d² = p₂/(d(d+1))` (so `ζ_{(2)} = 1 + y`, `E u² = y`) -/
def yP (d : ℕ) (c : Fin d → ℝ) : ℝ := Rqc.PowerSums.p c 2 / ((d : ℝ) * ((d : ℝ) + 1))

/-- `h₃ = E C̃_{aa}³ = 2p₃/(d(d+1)(d+2))` -/
def h3 (d : ℕ) (c : Fin d → ℝ) : ℝ := 2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2))
/-- `k₃ = E C̃_{aa}²C̃_{bb} = −h₃/(d−1)` -/
def k3 (d : ℕ) (c : Fin d → ℝ) : ℝ := -(h3 d c / ((d : ℝ) - 1))
/-- `g₃ = E C̃_{aa}|C̃_{ab}|² = p₃/((d²−1)(d+2))` -/
def g3 (d : ℕ) (c : Fin d → ℝ) : ℝ := Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))
/-- `l₃ = E C̃_{cc}|C̃_{ab}|² = −2g₃/(d−2)` -/
def l3 (d : ℕ) (c : Fin d → ℝ) : ℝ := -(2 * g3 d c / ((d : ℝ) - 2))
/-- `f₃ = E C̃_{ab}C̃_{bc}C̃_{ca} = d p₃/((d−2)(d²−1)(d+2))` -/
def f3 (d : ℕ) (c : Fin d → ℝ) : ℝ :=
  (d : ℝ) * Rqc.PowerSums.p c 3 / (((d : ℝ) - 2) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))
/-- the new moment `k₁₁₁ = E C̃₁₁C̃₂₂C̃₃₃ = 2h₃/((d−1)(d−2))` -/
def k111 (d : ℕ) (c : Fin d → ℝ) : ℝ := 2 * h3 d c / (((d : ℝ) - 1) * ((d : ℝ) - 2))

/-- `ω = κ/d = E|C̃_{ab}|²` -/
def omg (d : ℕ) (c : Fin d → ℝ) : ℝ := Rqc.PowerSums.κ d c / d

end constants

/-! ## Degrees 2 and 3, closed form in `p₂, p₃`

`C̃ = U diag(c) U†` (`Rqc.Cubic.Ct c U`), `Σ c = 0`, `u = C̃₁₁`, `w = C̃₂₂`, `c₁₂ = C̃₁₂`. `Rqc.Cubic` already exports
`E_diag` (`E u = 0`), `E_diag_sq` (`E u² = y`), `E_offdiag_sq` (`E|c₁₂|² = κ/d`), `E_diag_cube` (`h₃`),
`E_colAbove_normSq`, `E_bCb` (`E₃(m)`). The three cubic pattern values `g₃`, `k₃`, `l₃` are only intermediate there
(`Rqc.Cubic.G_val` is public; `K` and `L` are determined by `Rqc.Cubic.rel_v`, `Rqc.Cubic.rel_vii`); they are exposed
here in real form, together with `E[u w]`:

* `E_diag_mul_diag`: `E[C̃_aa C̃_bb] = −p₂/(d(d²−1)) = −κ/d²` (`a ≠ b`; from the polarised degree-two twirl `twirl2_eq`,
  directly at the point `(a,b),(a,b)`);
* `E_g3_closed`: `g₃ = E[C̃_aa |C̃_ab|²] = p₃/((d²−1)(d+2))` (`Rqc.Cubic.G_val`);
* `E_k3_closed`: `E[C̃_aa C̃_bb²] = −h₃/(d−1)` (`Rqc.Cubic.rel_v` + `Rqc.Cubic.H_val`, symmetry), the cubic pattern `k₃` with the
  roles of `a` and `b` exchanged;
* `E_l3_closed`: `l₃ = E[C̃_ee |C̃_ab|²] = −2g₃/(d−2)` (`a, b, e` distinct; `Rqc.Cubic.rel_vii`);
* `E_u_colAbove`: `E[u |b_m|²] = g₃ + (m−2) l₃` (Lean column index `k = m − 1`);
* `abs_g3_h3_le`: `|g₃| ≤ qκ/(d(d+2))`, `|h₃| ≤ 2qκ/(d(d+2))`.

The helper lemmas `Ct_diag_im_eq_zero`, `Ct_diag_mul_re`, `Ct_diag_sq_re`, `norm_sq_Ct_eq_re_mul` (diagonal entries
of `C̃` are real) are public here. -/

section closedForm

open MeasureTheory Matrix

variable {d : ℕ} {c : Fin d → ℝ}

/-- the diagonal entries of `C̃` are real (imaginary part) -/
theorem Ct_diag_im_eq_zero (U : UG d) (k : Fin d) : (Rqc.Cubic.Ct c U k k).im = 0 := by
  rw [← Rqc.Cubic.Ct_diag_real U k]; exact Complex.ofReal_im _

/-- `C̃_kk * w` has real part `C̃_kk.re * w.re` since `C̃_kk` is real -/
theorem Ct_diag_mul_re (U : UG d) (k : Fin d) (w : ℂ) :
    (Rqc.Cubic.Ct c U k k * w).re = (Rqc.Cubic.Ct c U k k).re * w.re := by
  rw [Complex.mul_re, Ct_diag_im_eq_zero U k, zero_mul, sub_zero]

/-- `C̃_kk * C̃_kk` has real part `C̃_kk.re ^ 2` -/
theorem Ct_diag_sq_re (U : UG d) (k : Fin d) :
    (Rqc.Cubic.Ct c U k k * Rqc.Cubic.Ct c U k k).re = (Rqc.Cubic.Ct c U k k).re ^ 2 := by
  rw [Complex.mul_re, Ct_diag_im_eq_zero U k]; ring

/-- `‖C̃_ij‖² = Re(C̃_ij C̃_ji)` -/
theorem norm_sq_Ct_eq_re_mul (U : UG d) (i j : Fin d) :
    ‖Rqc.Cubic.Ct c U i j‖ ^ 2 = (Rqc.Cubic.Ct c U i j * Rqc.Cubic.Ct c U j i).re := by
  rw [← Rqc.Cubic.Ct_star c U i j, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

/-- `E[C̃_aa C̃_bb] = −p₂/(d(d²−1))` for `a ≠ b` (`= −κ/d²`) -/
theorem E_diag_mul_diag (hc0 : ∑ i, c i = 0) (hd : 2 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U b b).re ∂haarU
      = -(Rqc.PowerSums.p c 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))) := by
  have h : ∫ U, Rqc.Cubic.Ct c U a a * Rqc.Cubic.Ct c U b b ∂haarU
      = Rqc.twirl2 (Rqc.Cubic.Dm c) (a, b) (a, b) :=
    (Rqc.Cubic.twirl2_apply (Rqc.Cubic.Dm c) (a, b) (a, b)).symm
  rw [twirl2_eq (Rqc.Cubic.Dm c) hd] at h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, swapOp,
    Matrix.of_apply, hab, Ne.symm hab, and_self, ite_false, mul_zero, add_zero, mul_one,
    Rqc.Cubic.trace_Dm, hc0, Rqc.Cubic.trace_Dm2] at h
  have hpt : ∀ U : UG d, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U b b).re
      = (Rqc.Cubic.Ct c U a a * Rqc.Cubic.Ct c U b b).re :=
    fun U => (Ct_diag_mul_re U a (Rqc.Cubic.Ct c U b b)).symm
  simp only [hpt]
  rw [Rqc.Cubic.integral_re' (by fun_prop), h]
  have hne := Rqc.Cubic.d2_ne hd
  have hd0 : (d : ℂ) ≠ 0 := left_ne_zero_of_mul hne
  have : ((d : ℂ) * ((0 : ℝ) : ℂ) ^ 2 - ((Rqc.PowerSums.p c 2 : ℝ) : ℂ)) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1))
      = (((-(Rqc.PowerSums.p c 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)))) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [this, Complex.ofReal_re]

/-- `g₃ = E[C̃_aa |C̃_ab|²] = p₃/((d²−1)(d+2))` for `a ≠ b` -/
theorem E_g3_closed (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, (Rqc.Cubic.Ct c U a a).re * ‖Rqc.Cubic.Ct c U a b‖ ^ 2 ∂haarU
      = Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2)) := by
  have hpt : ∀ U : UG d, (Rqc.Cubic.Ct c U a a).re * ‖Rqc.Cubic.Ct c U a b‖ ^ 2
      = (Rqc.Cubic.Ct c U a a * (Rqc.Cubic.Ct c U a b * Rqc.Cubic.Ct c U b a)).re := by
    intro U
    rw [Ct_diag_mul_re U a, norm_sq_Ct_eq_re_mul U a b]
  simp only [hpt]
  rw [Rqc.Cubic.integral_re' (by fun_prop)]
  have hm3 : (∫ U, Rqc.Cubic.Ct c U a a * (Rqc.Cubic.Ct c U a b * Rqc.Cubic.Ct c U b a) ∂haarU)
      = Rqc.Cubic.m3 c a a a b b a := by
    unfold Rqc.Cubic.m3; congr 1; ext U; ring
  rw [hm3, Rqc.Cubic.G_val hc0 hd hab]
  have : ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / (((d : ℂ) - 1) * (d + 1) * (d + 2))
      = (((Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))) : ℝ) : ℂ) := by
    push_cast; ring_nf
  rw [this, Complex.ofReal_re]

/-- `k₃ = E[C̃_aa C̃_bb²] = −h₃/(d−1) = −2p₃/(d(d+1)(d+2)(d−1))` for `a ≠ b` -/
theorem E_k3_closed (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U b b).re ^ 2 ∂haarU
      = -(2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) - 1))) := by
  have hpt : ∀ U : UG d, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U b b).re ^ 2
      = (Rqc.Cubic.Ct c U a a * (Rqc.Cubic.Ct c U b b * Rqc.Cubic.Ct c U b b)).re := by
    intro U
    rw [Ct_diag_mul_re U a, Ct_diag_sq_re U b]
  simp only [hpt]
  rw [Rqc.Cubic.integral_re' (by fun_prop)]
  have hm3 : (∫ U, Rqc.Cubic.Ct c U a a * (Rqc.Cubic.Ct c U b b * Rqc.Cubic.Ct c U b b) ∂haarU)
      = Rqc.Cubic.m3 c a a b b b b := by
    unfold Rqc.Cubic.m3; congr 1; ext U; ring
  rw [hm3]
  have hK : Rqc.Cubic.m3 c a a b b b b = Rqc.Cubic.m3 c a a a a b b := by
    rw [Rqc.Cubic.m3_swap12, Rqc.Cubic.m3_swap23]
    exact Rqc.Cubic.K_eq (Ne.symm hab) hab
  rw [hK]
  obtain ⟨h0, h1, h1', h2', h2⟩ := Rqc.Cubic.d_ne hd
  have hv := Rqc.Cubic.rel_v hc0 hab
  have hH := Rqc.Cubic.H_val hc0 hd a
  have hHden : (d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) ≠ 0 := mul_ne_zero (mul_ne_zero h0 h1') h2'
  rw [eq_div_iff hHden] at hH
  have hval : Rqc.Cubic.m3 c a a a a b b
      = -(2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ)) / ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) * ((d : ℂ) - 1)) := by
    rw [eq_div_iff (mul_ne_zero hHden h1)]
    linear_combination ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2)) * hv - hH
  rw [hval]
  have : -(2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ)) / ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) * ((d : ℂ) - 1))
      = (((-(2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) - 1)))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

/-- `l₃ = E[C̃_ee |C̃_ab|²] = −2g₃/(d−2)` for `a, b, e` distinct -/
theorem E_l3_closed (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) :
    ∫ U, (Rqc.Cubic.Ct c U e e).re * ‖Rqc.Cubic.Ct c U a b‖ ^ 2 ∂haarU
      = -(2 * Rqc.PowerSums.p c 3 / (((d : ℝ) - 2) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))) := by
  have hpt : ∀ U : UG d, (Rqc.Cubic.Ct c U e e).re * ‖Rqc.Cubic.Ct c U a b‖ ^ 2
      = (Rqc.Cubic.Ct c U e e * (Rqc.Cubic.Ct c U a b * Rqc.Cubic.Ct c U b a)).re := by
    intro U
    rw [Ct_diag_mul_re U e, norm_sq_Ct_eq_re_mul U a b]
  simp only [hpt]
  rw [Rqc.Cubic.integral_re' (by fun_prop)]
  have hm3 : (∫ U, Rqc.Cubic.Ct c U e e * (Rqc.Cubic.Ct c U a b * Rqc.Cubic.Ct c U b a) ∂haarU)
      = Rqc.Cubic.m3 c e e a b b a := by
    unfold Rqc.Cubic.m3; congr 1; ext U; ring
  rw [hm3]
  obtain ⟨h0, h1, h1', h2', h2⟩ := Rqc.Cubic.d_ne hd
  have hvii := Rqc.Cubic.rel_vii hc0 hab hae hbe
  have hG := Rqc.Cubic.G_val hc0 hd hab
  have hGden : ((d : ℂ) - 1) * ((d : ℂ) + 1) * ((d : ℂ) + 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h1') h2'
  rw [eq_div_iff hGden] at hG
  have hval : Rqc.Cubic.m3 c e e a b b a
      = -(2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ))
        / (((d : ℂ) - 2) * (((d : ℂ) - 1) * ((d : ℂ) + 1)) * ((d : ℂ) + 2)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero h2 (mul_ne_zero h1 h1')) h2')]
    linear_combination (((d:ℂ)-1) * ((d:ℂ)+1) * ((d:ℂ)+2)) * hvii - 2 * hG
  rw [hval]
  have : -(2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ))
      / (((d : ℂ) - 2) * (((d : ℂ) - 1) * ((d : ℂ) + 1)) * ((d : ℂ) + 2))
      = (((-(2 * Rqc.PowerSums.p c 3 / (((d : ℝ) - 2) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2)))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

/-- `E[u |b|²] = g₃ + (k−1) l₃` for the column `b = (C̃_ik)_{i<k}` above the diagonal, `1 ≤ k < d`
(the note's `E[u|b_m|²] = g₃ + (m−2) l₃`, `m = k + 1`) -/
theorem E_u_colAbove (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d) :
    ∫ U, (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re
        * ∑ i : Fin k, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2 ∂haarU
      = Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))
        - ((k : ℝ) - 1) * (2 * Rqc.PowerSums.p c 3 / (((d : ℝ) - 2) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))) := by
  set z : Fin d := ⟨0, by omega⟩ with hz
  set K : Fin d := ⟨k, hk⟩ with hK
  have hzK : z ≠ K := by
    intro h; have := congrArg Fin.val h; simp [hz, hK] at this; omega
  simp only [Rqc.colAbove, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => (by fun_prop : Continuous fun U : UG d =>
      (Rqc.Cubic.Ct c U z z).re * ‖Rqc.Cubic.Ct c U (Fin.castLE hk.le i) K‖ ^ 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  set i0 : Fin k := ⟨0, by omega⟩ with hi0
  have hcast0 : Fin.castLE hk.le i0 = z := by
    apply Fin.ext; simp [hi0, hz]
  have hA : (∫ U, (Rqc.Cubic.Ct c U z z).re * ‖Rqc.Cubic.Ct c U (Fin.castLE hk.le i0) K‖ ^ 2 ∂haarU)
      = Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2)) := by
    rw [hcast0]; exact E_g3_closed hc0 hd hzK
  have hZ : ∀ i : Fin k, i ≠ i0 →
      (∫ U, (Rqc.Cubic.Ct c U z z).re * ‖Rqc.Cubic.Ct c U (Fin.castLE hk.le i) K‖ ^ 2 ∂haarU)
        = -(2 * Rqc.PowerSums.p c 3 / (((d : ℝ) - 2) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))) := by
    intro i hi
    have hne0 : Fin.castLE hk.le i ≠ z := by
      rw [← hcast0]
      intro h
      exact hi (Fin.castLE_injective hk.le h)
    have hneK : Fin.castLE hk.le i ≠ K := by
      intro h
      have hlt := i.isLt
      have : (Fin.castLE hk.le i).val = K.val := congrArg Fin.val h
      simp [hK] at this
      omega
    exact E_l3_closed hc0 hd hneK hne0 hzK.symm
  rw [← Finset.add_sum_erase _
      (fun i => ∫ U, (Rqc.Cubic.Ct c U z z).re * ‖Rqc.Cubic.Ct c U (Fin.castLE hk.le i) K‖ ^ 2 ∂haarU)
      (Finset.mem_univ i0),
    hA, Finset.sum_congr rfl (fun i hi => hZ i (Finset.ne_of_mem_erase hi)),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hk1' : 1 ≤ (k : ℝ) := by exact_mod_cast hk1
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1]; norm_num
  rw [hcast]; ring

/-- size of `g₃`, `h₃`: `|g₃| ≤ qκ/(d(d+2))`, `|h₃| ≤ 2qκ/(d(d+2))` (`q = |p₃|/p₂`, `κ = dp₂/(d²−1)`) -/
theorem abs_g3_h3_le (hd : 2 ≤ d) (hp2 : 0 < Rqc.PowerSums.p c 2) :
    |Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))|
        ≤ |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2 * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2)) ∧
      |2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2))|
        ≤ 2 * (|Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2) * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2)) := by
  have hD2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hDpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hD1pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hD1'pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hD2pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hDsqpos : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hκ : Rqc.PowerSums.κ d c = (d : ℝ) * Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1) := rfl
  have heq1 : |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2 * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2))
      = |Rqc.PowerSums.p c 3| / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2)) := by
    rw [hκ]; field_simp
  have heq2 : 2 * (|Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2) * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2))
      = 2 * |Rqc.PowerSums.p c 3| / (((d : ℝ) - 1) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
    rw [hκ]; field_simp; ring
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos (by nlinarith : (0 : ℝ) < ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2)), heq1]
  · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by nlinarith : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)), heq2]
    rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [abs_nonneg (Rqc.PowerSums.p c 3)]

end closedForm

/-! ## Degree three, in the notation of the constants (`h3 … k111`, `omg`)

`C̃ = U diag(c) U†` (`Rqc.Cubic.Ct c U`), `tr C = 0`, `a, b, e` distinct:
* wrappers of the closed-form values in the notation of the constants: `E_h3` (`E C̃_{aa}³ = h₃`, `Rqc.Cubic.E_diag_cube`),
  `E_k3` (`E C̃_{aa}²C̃_{bb} = k₃`, from `E_k3_closed` with `a ↔ b`), `E_g3` (`E_g3_closed`), `E_l3` (`E_l3_closed`),
  `E_uw` (`E C̃_{aa}C̃_{bb} = −κ/d²`, `E_diag_mul_diag`), `E_offdiag` (`E|C̃_{ab}|² = ω`, `Rqc.Cubic.E_offdiag_sq`);
* new: `E_f3` (`E Re(C̃_{ab}C̃_{be}C̃_{ea}) = f₃`, `Rqc.Cubic.F_val`), `E_k111` (`E C̃_{aa}C̃_{bb}C̃_{ee} = k₁₁₁ = 2h₃/((d−1)(d−2))`:
  insert `Σ_z C̃_{zz} = 0` into `E[C̃_{aa}C̃_{bb}·]`), and `E_det3` (`E det C̃_{[3]} = k₁₁₁ + 2f₃ − 3l₃ = 2p₃/(d(d−1)(d−2))`),
  with `det3` the expanded determinant of the leading `3 × 3` block of a Hermitian matrix. -/

section constForm

open MeasureTheory Matrix

variable {d : ℕ} {c : Fin d → ℝ}

/-- the expanded `3 × 3` leading determinant of `C̃` (Hermitian: real diagonal, `C̃_{ji} = conj C̃_{ij}`):
`C₀₀C₁₁C₂₂ + 2Re(C₀₁C₁₂C₂₀) − C₀₀|C₁₂|² − C₁₁|C₀₂|² − C₂₂|C₀₁|²` -/
def det3 {k : ℕ} (c : Fin (k + 3) → ℝ) (U : UG (k + 3)) : ℝ :=
  let C := Rqc.Cubic.Ct c U
  (C 0 0).re * (C 1 1).re * (C 2 2).re + 2 * (C 0 1 * C 1 2 * C 2 0).re
    - (C 0 0).re * ‖C 1 2‖ ^ 2 - (C 1 1).re * ‖C 0 2‖ ^ 2 - (C 2 2).re * ‖C 0 1‖ ^ 2

theorem E_h3 (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) (a : Fin d) :
    ∫ U, (Rqc.Cubic.Ct c U a a).re ^ 3 ∂haarU = h3 d c :=
  Rqc.Cubic.E_diag_cube hc0 hd a

theorem E_k3 (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, (Rqc.Cubic.Ct c U a a).re ^ 2 * (Rqc.Cubic.Ct c U b b).re ∂haarU = k3 d c := by
  have h := Rqc.DiagMoments.E_k3_closed hc0 hd hab.symm
  have hpt : ∀ U : UG d, (Rqc.Cubic.Ct c U a a).re ^ 2 * (Rqc.Cubic.Ct c U b b).re
      = (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U a a).re ^ 2 := fun U => by ring
  simp only [hpt]
  rw [h]
  have hD3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by intro h; linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by intro h; linarith
  have hd1' : (d : ℝ) + 1 ≠ 0 := by intro h; linarith
  have hd2 : (d : ℝ) + 2 ≠ 0 := by intro h; linarith
  unfold k3 h3
  field_simp

theorem E_g3 (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, (Rqc.Cubic.Ct c U a a).re * ‖Rqc.Cubic.Ct c U a b‖ ^ 2 ∂haarU = g3 d c :=
  Rqc.DiagMoments.E_g3_closed hc0 hd hab

theorem E_l3 (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) :
    ∫ U, (Rqc.Cubic.Ct c U e e).re * ‖Rqc.Cubic.Ct c U a b‖ ^ 2 ∂haarU = l3 d c := by
  rw [Rqc.DiagMoments.E_l3_closed hc0 hd hab hae hbe]
  have hD3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : (d : ℝ) - 2 ≠ 0 := by intro h; linarith
  have hd2' : (d : ℝ) + 2 ≠ 0 := by intro h; linarith
  have hdsq : (d : ℝ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  unfold l3 g3
  field_simp

theorem E_uw (hc0 : ∑ i, c i = 0) (hd : 2 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U b b).re ∂haarU
      = -(Rqc.PowerSums.κ d c / (d : ℝ) ^ 2) := by
  rw [Rqc.DiagMoments.E_diag_mul_diag hc0 hd hab]
  unfold Rqc.PowerSums.κ
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    exact ne_of_gt this
  field_simp

theorem E_offdiag (hc0 : ∑ i, c i = 0) (hd : 2 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, ‖Rqc.Cubic.Ct c U a b‖ ^ 2 ∂haarU = omg d c := by
  rw [Rqc.Cubic.E_offdiag_sq hc0 hd hab]
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    exact ne_of_gt this
  unfold omg Rqc.PowerSums.κ
  field_simp

theorem E_f3 (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) :
    ∫ U, (Rqc.Cubic.Ct c U a b * Rqc.Cubic.Ct c U b e * Rqc.Cubic.Ct c U e a).re ∂haarU = f3 d c := by
  rw [Rqc.Cubic.integral_re' (by fun_prop)]
  have hm3 : (∫ U, Rqc.Cubic.Ct c U a b * Rqc.Cubic.Ct c U b e * Rqc.Cubic.Ct c U e a ∂haarU)
      = Rqc.Cubic.m3 c a b b e e a := rfl
  rw [hm3, Rqc.Cubic.F_val hc0 hd hab hae hbe]
  have : (d : ℂ) * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / (((d : ℂ) - 2) * (d - 1) * (d + 1) * (d + 2))
      = (((f3 d c : ℝ) : ℂ)) := by
    unfold f3
    push_cast
    ring
  rw [this, Complex.ofReal_re]

/-- the "K"-pattern value `E C̃_xx² C̃_yy` (`x ≠ y`), as a complex number: `= -2p₃/(d(d+1)(d+2)(d-1))` -/
theorem m3_K_val (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {x y : Fin d} (hxy : x ≠ y) :
    Rqc.Cubic.m3 c x x x x y y
      = -(2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ)) / ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) * ((d : ℂ) - 1)) := by
  obtain ⟨h0, h1, h1', h2', h2⟩ := Rqc.Cubic.d_ne hd
  have hv := Rqc.Cubic.rel_v hc0 hxy
  have hH := Rqc.Cubic.H_val hc0 hd x
  have hHden : (d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) ≠ 0 := mul_ne_zero (mul_ne_zero h0 h1') h2'
  rw [eq_div_iff hHden] at hH
  rw [eq_div_iff (mul_ne_zero hHden h1)]
  linear_combination ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2)) * hv - hH

/-- the new moment (l. 463): `k₁₁₁ = −2k₃/(d−2) = 2h₃/((d−1)(d−2))` -/
theorem E_k111 (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) :
    ∫ U, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U e e).re ∂haarU
      = k111 d c := by
  -- pointwise: the triple product of diagonal entries is real
  have hpt : ∀ U : UG d, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U b b).re
      * (Rqc.Cubic.Ct c U e e).re
      = (Rqc.Cubic.Ct c U a a * Rqc.Cubic.Ct c U b b * Rqc.Cubic.Ct c U e e).re := by
    intro U
    rw [← Rqc.Cubic.Ct_diag_real U a, ← Rqc.Cubic.Ct_diag_real U b, ← Rqc.Cubic.Ct_diag_real U e]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [hpt]
  rw [Rqc.Cubic.integral_re' (by fun_prop)]
  have hm3 : (∫ U, Rqc.Cubic.Ct c U a a * Rqc.Cubic.Ct c U b b * Rqc.Cubic.Ct c U e e ∂haarU)
      = Rqc.Cubic.m3 c a a b b e e := rfl
  rw [hm3]
  -- exchangeability: for z ∉ {a, b}, m3 c a a b b z z = m3 c a a b b e e
  have hZ : ∀ z : Fin d, z ≠ a → z ≠ b → Rqc.Cubic.m3 c a a b b z z = Rqc.Cubic.m3 c a a b b e e := by
    intro z hza hzb
    have hperm := Rqc.Cubic.m3_perm c (Equiv.swap z e) a a b b z z
    rw [Equiv.swap_apply_of_ne_of_ne hza.symm hae,
      Equiv.swap_apply_of_ne_of_ne hzb.symm hbe, Equiv.swap_apply_left] at hperm
    exact hperm.symm
  -- the sum over z of E[C̃_aa C̃_bb C̃_zz] vanishes since tr C̃ = 0
  have hs : ∑ z, Rqc.Cubic.m3 c a a b b z z = 0 := by
    unfold Rqc.Cubic.m3
    rw [← integral_finsetSum _ (fun z _ => Rqc.Cubic.intg (by fun_prop))]
    have hzero : ∀ U : UG d,
        ∑ z, Rqc.Cubic.Ct c U a a * Rqc.Cubic.Ct c U b b * Rqc.Cubic.Ct c U z z = 0 := by
      intro U
      rw [← Finset.mul_sum, Rqc.Cubic.trace_Ct c U hc0, mul_zero]
    simp [hzero]
  rw [Rqc.Cubic.sum_split2 hab (fun z => Rqc.Cubic.m3 c a a b b z z)
      (Rqc.Cubic.m3 c a a b b a a) (Rqc.Cubic.m3 c a a b b b b) (Rqc.Cubic.m3 c a a b b e e)
      rfl rfl hZ] at hs
  have hA_eq : Rqc.Cubic.m3 c a a b b a a = Rqc.Cubic.m3 c a a a a b b :=
    Rqc.Cubic.m3_swap23 c a a b b a a
  have hB_eq : Rqc.Cubic.m3 c a a b b b b = Rqc.Cubic.m3 c b b b b a a :=
    (Rqc.Cubic.m3_swap12 c a a b b b b).trans (Rqc.Cubic.m3_swap23 c b b a a b b)
  obtain ⟨h0, h1, h1', h2', h2⟩ := Rqc.Cubic.d_ne hd
  have hDden : (d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) * ((d : ℂ) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1') h2') h1
  have hAval : Rqc.Cubic.m3 c a a b b a a * ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) * ((d : ℂ) - 1))
      = -(2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ)) := by
    rw [hA_eq, m3_K_val hc0 hd hab, div_mul_cancel₀ _ hDden]
  have hBval : Rqc.Cubic.m3 c a a b b b b * ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) * ((d : ℂ) - 1))
      = -(2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ)) := by
    rw [hB_eq, m3_K_val hc0 hd hab.symm, div_mul_cancel₀ _ hDden]
  have hs3 : (Rqc.Cubic.m3 c a a b b a a + Rqc.Cubic.m3 c a a b b b b
      + ((d : ℂ) - 2) * Rqc.Cubic.m3 c a a b b e e)
      * ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) * ((d : ℂ) - 1)) = 0 := by
    rw [hs]; ring
  rw [add_mul, add_mul, hAval, hBval] at hs3
  have hd2 : (d : ℂ) - 2 ≠ 0 := h2
  have hval : Rqc.Cubic.m3 c a a b b e e = (((k111 d c : ℝ) : ℂ)) := by
    unfold k111 h3
    push_cast
    field_simp
    linear_combination hs3
  rw [hval, Complex.ofReal_re]

/-- `E det C̃_{[3]} = k₁₁₁ + 2f₃ − 3l₃ = 2p₃/(d(d−1)(d−2))` (l. 477) -/
theorem E_det3 {k : ℕ} {c : Fin (k + 3) → ℝ} (hc0 : ∑ i, c i = 0) :
    ∫ U, det3 c U ∂haarU
      = 2 * Rqc.PowerSums.p c 3 / (((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) * (((k + 3 : ℕ) : ℝ) - 2)) := by
  have hd3 : 3 ≤ k + 3 := by omega
  have h01 : (0 : Fin (k + 3)) ≠ (1 : Fin (k + 3)) := by
    intro h; have := congrArg Fin.val h; simp at this
  have h02 : (0 : Fin (k + 3)) ≠ (2 : Fin (k + 3)) := by
    intro h; have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_two] at this; omega
  have h12 : (1 : Fin (k + 3)) ≠ (2 : Fin (k + 3)) := by
    intro h; have := congrArg Fin.val h
    simp only [Fin.val_one, Fin.val_two] at this; omega
  have hint : ∀ f : UG (k + 3) → ℝ, Continuous f → Integrable f haarU :=
    fun f hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA : Integrable (fun U : UG (k + 3) => (Rqc.Cubic.Ct c U 0 0).re
      * (Rqc.Cubic.Ct c U 1 1).re * (Rqc.Cubic.Ct c U 2 2).re) haarU := hint _ (by fun_prop)
  have hB : Integrable (fun U : UG (k + 3) =>
      2 * (Rqc.Cubic.Ct c U 0 1 * Rqc.Cubic.Ct c U 1 2 * Rqc.Cubic.Ct c U 2 0).re) haarU :=
    hint _ (by fun_prop)
  have hC : Integrable (fun U : UG (k + 3) =>
      (Rqc.Cubic.Ct c U 0 0).re * ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2) haarU := hint _ (by fun_prop)
  have hD : Integrable (fun U : UG (k + 3) =>
      (Rqc.Cubic.Ct c U 1 1).re * ‖Rqc.Cubic.Ct c U 0 2‖ ^ 2) haarU := hint _ (by fun_prop)
  have hE : Integrable (fun U : UG (k + 3) =>
      (Rqc.Cubic.Ct c U 2 2).re * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2) haarU := hint _ (by fun_prop)
  have hAB : Integrable (fun U : UG (k + 3) => (Rqc.Cubic.Ct c U 0 0).re
      * (Rqc.Cubic.Ct c U 1 1).re * (Rqc.Cubic.Ct c U 2 2).re
      + 2 * (Rqc.Cubic.Ct c U 0 1 * Rqc.Cubic.Ct c U 1 2 * Rqc.Cubic.Ct c U 2 0).re) haarU :=
    hint _ (by fun_prop)
  have hABC : Integrable (fun U : UG (k + 3) => (Rqc.Cubic.Ct c U 0 0).re
      * (Rqc.Cubic.Ct c U 1 1).re * (Rqc.Cubic.Ct c U 2 2).re
      + 2 * (Rqc.Cubic.Ct c U 0 1 * Rqc.Cubic.Ct c U 1 2 * Rqc.Cubic.Ct c U 2 0).re
      - (Rqc.Cubic.Ct c U 0 0).re * ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2) haarU := hint _ (by fun_prop)
  have hABCD : Integrable (fun U : UG (k + 3) => (Rqc.Cubic.Ct c U 0 0).re
      * (Rqc.Cubic.Ct c U 1 1).re * (Rqc.Cubic.Ct c U 2 2).re
      + 2 * (Rqc.Cubic.Ct c U 0 1 * Rqc.Cubic.Ct c U 1 2 * Rqc.Cubic.Ct c U 2 0).re
      - (Rqc.Cubic.Ct c U 0 0).re * ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2
      - (Rqc.Cubic.Ct c U 1 1).re * ‖Rqc.Cubic.Ct c U 0 2‖ ^ 2) haarU := hint _ (by fun_prop)
  simp only [det3]
  rw [integral_sub hABCD hE, integral_sub hABC hD, integral_sub hAB hC, integral_add hA hB,
    integral_const_mul,
    E_k111 hc0 hd3 h01 h02 h12, E_f3 hc0 hd3 h01 h02 h12,
    E_l3 hc0 hd3 h12 h01.symm h02.symm, E_l3 hc0 hd3 h02 h01 h12.symm,
    E_l3 hc0 hd3 h01 h02 h12]
  unfold k111 h3 f3 l3 g3
  push_cast
  have hkpos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk0 : (k : ℝ) + 3 ≠ 0 := by linarith
  have hk1 : (k : ℝ) + 2 ≠ 0 := by linarith
  have hk2 : (k : ℝ) + 1 ≠ 0 := by linarith
  have hk4 : (k : ℝ) + 4 ≠ 0 := by linarith
  have hk5 : (k : ℝ) + 5 ≠ 0 := by linarith
  have hk1' : (k : ℝ) + 3 - 1 ≠ 0 := by linarith
  have hk2' : (k : ℝ) + 3 - 2 ≠ 0 := by linarith
  have hksq : ((k : ℝ) + 3) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

end constForm

/-! ## Degree four: the fourth moment of a Haar diagonal functional (Lemma `diag4`)

`C̃ = U diag(c) U†`, `Σ c = 0`, `K ∈ ℝ^d` with `Σ K = 0`, `P₂ = Σ K²`, `P₄ = Σ K⁴`, `ξ = Σ_i K_i C̃_ii`. Then
`E ξ⁴ ≤ c_b h₄ P₂²` with `h₄ = E C̃₁₁⁴` and `c_b = cb d = 3(d²−3d+3)/((d−2)(d−3))` (`diag4`); `diag4` is stated with
`h₄ := E C̃₁₁⁴` (the integral), its value `h4 (k+1) c` is `m4diag_eq` (section `sphere4`) and its size `h4_bounds`.

Structure (all by invariance, as in `Rqc.Cubic` for degree three):
* `dm4 c i j k l = E[C̃_ii C̃_jj C̃_kk C̃_ll]`; exchangeability `dm4_perm`; the five pattern values
  `h₄, k₃₁, k₂₂, k₂₁₁, k₁₁₁₁` (`iiii, iiij, iijj, iijk, ijkl`);
* trace relations (`E[C̃₁₁³ tr C̃] = E[C̃₁₁²C̃₂₂ tr C̃] = E[C̃₁₁C̃₂₂C̃₃₃ tr C̃] = 0`):
  `h₄ + (d−1)k₃₁ = 0`, `k₃₁ + k₂₂ + (d−2)k₂₁₁ = 0`, `3k₂₁₁ + (d−3)k₁₁₁₁ = 0`;
* `k22_le_h4`: `0 ≤ k₂₂ ≤ h₄` (Cauchy–Schwarz + exchangeability);
* `diag4_expand`: `E ξ⁴ = P₄(h₄ − 4k₃₁ − 3k₂₂ + 12k₂₁₁ − 6k₁₁₁₁) + P₂²(3k₂₂ − 6k₂₁₁ + 3k₁₁₁₁)`;
* `diag4_scalar`: the elimination and the affine-in-`k₂₂` endpoint argument (pure real algebra).

Unlike the degree-three `Rqc.Cubic.m3`, `dm4 c i j k l` is a product of four *commuting* real numbers, so it is trivially
symmetric under any reordering of `i,j,k,l`; only the dependence on the *values* of the indices needs Haar invariance
(`dm4_perm`). -/

section degree4

open MeasureTheory

variable {d : ℕ} {c : Fin d → ℝ}

/-- `E[C̃_ii C̃_jj C̃_kk C̃_ll]` -/
def dm4 (c : Fin d → ℝ) (i j k l : Fin d) : ℝ :=
  ∫ U, (Rqc.Cubic.Ct c U i i).re * (Rqc.Cubic.Ct c U j j).re * (Rqc.Cubic.Ct c U k k).re
    * (Rqc.Cubic.Ct c U l l).re ∂haarU

/-! ### Basic integrability -/

theorem integrable_haarU_of_continuous_real {f : UG d → ℝ} (hf : Continuous f) : Integrable f (haarU (d := d)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- exchangeability of the diagonal of `C̃` (conjugation by permutation matrices) -/
theorem dm4_perm (σ : Equiv.Perm (Fin d)) (i j k l : Fin d) :
    dm4 c (σ i) (σ j) (σ k) (σ l) = dm4 c i j k l := by
  have key := integral_mul_left_eq_self (μ := haarU (d := d))
    (fun U : UG d => (Rqc.Cubic.Ct c U i i).re * (Rqc.Cubic.Ct c U j j).re
      * (Rqc.Cubic.Ct c U k k).re * (Rqc.Cubic.Ct c U l l).re) (permU σ)
  simp only [Rqc.Cubic.Ct_mul, Rqc.Cubic.cj_perm_apply] at key
  exact key

/-! ### Pattern-value lemmas (analogues of `Rqc.Cubic.K_eq`, `G_eq`, `H_eq`, `L_eq`) -/

section quad

theorem exists_perm_quad {a b e f a' b' e' f' : Fin d}
    (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f) (hbe : b ≠ e) (hbf : b ≠ f) (hef : e ≠ f)
    (hab' : a' ≠ b') (hae' : a' ≠ e') (haf' : a' ≠ f') (hbe' : b' ≠ e') (hbf' : b' ≠ f')
    (hef' : e' ≠ f') :
    ∃ σ : Equiv.Perm (Fin d), σ a = a' ∧ σ b = b' ∧ σ e = e' ∧ σ f = f' := by
  obtain ⟨σ0, h1, h2, h3⟩ := Rqc.Cubic.exists_perm_triple hab hae hbe hab' hae' hbe'
  have hx1 : σ0 f ≠ a' := by rw [← h1]; exact fun h => haf (σ0.injective h).symm
  have hx2 : σ0 f ≠ b' := by rw [← h2]; exact fun h => hbf (σ0.injective h).symm
  have hx3 : σ0 f ≠ e' := by rw [← h3]; exact fun h => hef (σ0.injective h).symm
  refine ⟨Equiv.swap (σ0 f) f' * σ0, ?_, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne hx1.symm haf'
  · simp only [Equiv.Perm.mul_apply, h2]
    exact Equiv.swap_apply_of_ne_of_ne hx2.symm hbf'
  · simp only [Equiv.Perm.mul_apply, h3]
    exact Equiv.swap_apply_of_ne_of_ne hx3.symm hef'
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

end quad

/-- the value at pattern `iiii` (`h₄`) doesn't depend on the point -/
theorem dm4_h4_val (x x' : Fin d) : dm4 c x x x x = dm4 c x' x' x' x' := by
  have := dm4_perm (c := c) (Equiv.swap x x') x x x x
  rw [Equiv.swap_apply_left] at this
  exact this.symm

/-- the value at pattern `iiij` (`k₃₁`) -/
theorem dm4_k31_val {x y x' y' : Fin d} (h : x ≠ y) (h' : x' ≠ y') :
    dm4 c x x x y = dm4 c x' x' x' y' := by
  obtain ⟨σ, h1, h2⟩ := exists_perm_pair h h'
  have := dm4_perm (c := c) σ x x x y
  rw [h1, h2] at this; exact this.symm

/-- the value at pattern `iijj` (`k₂₂`) -/
theorem dm4_k22_val {x y x' y' : Fin d} (h : x ≠ y) (h' : x' ≠ y') :
    dm4 c x x y y = dm4 c x' x' y' y' := by
  obtain ⟨σ, h1, h2⟩ := exists_perm_pair h h'
  have := dm4_perm (c := c) σ x x y y
  rw [h1, h2] at this; exact this.symm

/-- the value at pattern `iijk` (`k₂₁₁`) -/
theorem dm4_k211_val {a b e a' b' e' : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hab' : a' ≠ b') (hae' : a' ≠ e') (hbe' : b' ≠ e') :
    dm4 c a a b e = dm4 c a' a' b' e' := by
  obtain ⟨σ, h1, h2, h3⟩ := Rqc.Cubic.exists_perm_triple hab hae hbe hab' hae' hbe'
  have := dm4_perm (c := c) σ a a b e
  rw [h1, h2, h3] at this; exact this.symm

/-- the value at pattern `ijkl` (`k₁₁₁₁`) -/
theorem dm4_k1111_val {a b e f a' b' e' f' : Fin d}
    (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f) (hbe : b ≠ e) (hbf : b ≠ f) (hef : e ≠ f)
    (hab' : a' ≠ b') (hae' : a' ≠ e') (haf' : a' ≠ f') (hbe' : b' ≠ e') (hbf' : b' ≠ f')
    (hef' : e' ≠ f') :
    dm4 c a b e f = dm4 c a' b' e' f' := by
  obtain ⟨σ, h1, h2, h3, h4⟩ :=
    exists_perm_quad hab hae haf hbe hbf hef hab' hae' haf' hbe' hbf' hef'
  have := dm4_perm (c := c) σ a b e f
  rw [h1, h2, h3, h4] at this; exact this.symm

/-! ### Splitting sums over `Fin d` (real analogues of `Rqc.Cubic.sum_split1/2`) -/

section split

theorem realSplit1 (x : Fin d) (F : Fin d → ℝ) (A Z : ℝ)
    (hA : F x = A) (hZ : ∀ z, z ≠ x → F z = Z) : ∑ z, F z = A + ((d : ℝ) - 1) * Z := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hA,
    Finset.sum_congr rfl fun z hz => hZ z (Finset.ne_of_mem_erase hz), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact x.elim0)
  push_cast [this]; ring

theorem realSplit2 {x y : Fin d} (hxy : x ≠ y) (F : Fin d → ℝ) (A B Z : ℝ)
    (hA : F x = A) (hB : F y = B) (hZ : ∀ z, z ≠ x → z ≠ y → F z = Z) :
    ∑ z, F z = A + B + ((d : ℝ) - 2) * Z := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hA,
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩), hB,
    Finset.sum_congr rfl fun z hz => hZ z (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz))
      (Finset.ne_of_mem_erase hz), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : 2 ≤ d := by
    have := Fintype.card_le_of_injective (fun i : Fin 2 => if i = 0 then x else y) (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    simpa using this
  have h2' : ((d - 1 - 1 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.sub_sub, Nat.cast_sub h2]; norm_num
  rw [h2']; ring

theorem realSplit3 {x y z : Fin d} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (F : Fin d → ℝ) (A B C Z : ℝ)
    (hA : F x = A) (hB : F y = B) (hC : F z = C)
    (hZ : ∀ w, w ≠ x → w ≠ y → w ≠ z → F w = Z) :
    ∑ w, F w = A + B + C + ((d : ℝ) - 3) * Z := by
  have hy_mem : y ∈ (Finset.univ : Finset (Fin d)).erase x :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have hz_mem : z ∈ ((Finset.univ : Finset (Fin d)).erase x).erase y :=
    Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_univ z⟩⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hA,
    ← Finset.add_sum_erase _ _ hy_mem, hB, ← Finset.add_sum_erase _ _ hz_mem, hC]
  have hrest : ∀ w ∈ (((Finset.univ : Finset (Fin d)).erase x).erase y).erase z, F w = Z := by
    intro w hw
    exact hZ w (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)) (Finset.ne_of_mem_erase hw)
  rw [Finset.sum_congr rfl hrest, Finset.sum_const,
    Finset.card_erase_of_mem hz_mem, Finset.card_erase_of_mem hy_mem,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : 3 ≤ d := by
    have := Fintype.card_le_of_injective
      (fun i : Fin 3 => if i = 0 then x else if i = 1 then y else z)
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    simpa using this
  have h3' : (((d - 1 - 1 - 1 : ℕ)) : ℝ) = (d : ℝ) - 3 := by
    rw [Nat.sub_sub, Nat.sub_sub, Nat.cast_sub h3]; norm_num
  rw [h3']; ring

/-! ### Weighted splits: `Σ K_z F z` when `F` is constant outside a small exceptional set, using
`Σ K = 0` to replace the (infinite, in `d`) tail by minus the exceptional part. -/

theorem weightedSplit1 (x : Fin d) (K F : Fin d → ℝ) (hK : ∑ i, K i = 0)
    (VX VOFF : ℝ) (hX : F x = VX) (hOFF : ∀ z, z ≠ x → F z = VOFF) :
    ∑ z, K z * F z = K x * (VX - VOFF) := by
  have hsplit : ∑ z, K z * F z = K x * F x + ∑ z ∈ Finset.univ.erase x, K z * F z := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  rw [hsplit, hX]
  have houtside : ∑ z ∈ Finset.univ.erase x, K z * F z
      = VOFF * ∑ z ∈ Finset.univ.erase x, K z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z hz => by rw [hOFF z (Finset.ne_of_mem_erase hz), mul_comm])
  have hKerase : ∑ z ∈ Finset.univ.erase x, K z = -K x := by
    have h0 := Finset.add_sum_erase Finset.univ K (Finset.mem_univ x)
    rw [hK] at h0; linarith
  rw [houtside, hKerase]; ring

theorem weightedSplit2 {x y : Fin d} (hxy : x ≠ y) (K F : Fin d → ℝ) (hK : ∑ i, K i = 0)
    (VX VY VOFF : ℝ) (hX : F x = VX) (hY : F y = VY)
    (hOFF : ∀ z, z ≠ x → z ≠ y → F z = VOFF) :
    ∑ z, K z * F z = K x * (VX - VOFF) + K y * (VY - VOFF) := by
  have hy_mem : y ∈ (Finset.univ : Finset (Fin d)).erase x :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have hsplit : ∑ z, K z * F z
      = K x * F x + (K y * F y + ∑ z ∈ (Finset.univ.erase x).erase y, K z * F z) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase _ _ hy_mem]
  rw [hsplit, hX, hY]
  have houtside : ∑ z ∈ (Finset.univ.erase x).erase y, K z * F z
      = VOFF * ∑ z ∈ (Finset.univ.erase x).erase y, K z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [hOFF z (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)) (Finset.ne_of_mem_erase hz),
      mul_comm]
  have hKerase : ∑ z ∈ (Finset.univ.erase x).erase y, K z = -K x - K y := by
    have h0 := Finset.add_sum_erase Finset.univ K (Finset.mem_univ x)
    have h1 := Finset.add_sum_erase _ K hy_mem
    rw [hK] at h0; linarith
  rw [houtside, hKerase]; ring

theorem weightedSplit3 {x y z : Fin d} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (K F : Fin d → ℝ) (hK : ∑ i, K i = 0) (VX VY VZ VOFF : ℝ)
    (hX : F x = VX) (hY : F y = VY) (hZ : F z = VZ)
    (hOFF : ∀ w, w ≠ x → w ≠ y → w ≠ z → F w = VOFF) :
    ∑ w, K w * F w = K x * (VX - VOFF) + K y * (VY - VOFF) + K z * (VZ - VOFF) := by
  have hy_mem : y ∈ (Finset.univ : Finset (Fin d)).erase x :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have hz_mem : z ∈ ((Finset.univ : Finset (Fin d)).erase x).erase y :=
    Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_univ z⟩⟩
  have hsplit : ∑ w, K w * F w
      = K x * F x + (K y * F y + (K z * F z
          + ∑ w ∈ ((Finset.univ.erase x).erase y).erase z, K w * F w)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase _ _ hy_mem,
      ← Finset.add_sum_erase _ _ hz_mem]
  rw [hsplit, hX, hY, hZ]
  have houtside : ∑ w ∈ ((Finset.univ.erase x).erase y).erase z, K w * F w
      = VOFF * ∑ w ∈ ((Finset.univ.erase x).erase y).erase z, K w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [hOFF w (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)) (Finset.ne_of_mem_erase hw), mul_comm]
  have hKerase : ∑ w ∈ ((Finset.univ.erase x).erase y).erase z, K w = -K x - K y - K z := by
    have h0 := Finset.add_sum_erase Finset.univ K (Finset.mem_univ x)
    have h1 := Finset.add_sum_erase _ K hy_mem
    have h2 := Finset.add_sum_erase _ K hz_mem
    rw [hK] at h0; linarith
  rw [houtside, hKerase]; ring

end split

/-! ### Trace relations -/

/-- `h₄ + (d−1) k₃₁ = 0` -/
theorem dm4_rel1 (hc0 : ∑ i, c i = 0) {a b : Fin d} (hab : a ≠ b) :
    dm4 c a a a a + ((d : ℝ) - 1) * dm4 c a a a b = 0 := by
  have hs : ∑ z, dm4 c a a a z = 0 := by
    have heq : (∑ z, dm4 c a a a z)
        = ∫ U, ∑ z, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re
            * (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U z z).re ∂haarU := by
      unfold dm4
      exact (integral_finsetSum _ (fun z _ => integrable_haarU_of_continuous_real (by fun_prop))).symm
    rw [heq]
    have hpt : ∀ U : UG d, (∑ z, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re
        * (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U z z).re) = 0 := by
      intro U
      have hz0 : ∑ z : Fin d, (Rqc.Cubic.Ct c U z z).re = 0 := by
        rw [← Complex.re_sum, Rqc.Cubic.trace_Ct c U hc0]; simp
      rw [← Finset.mul_sum, hz0, mul_zero]
    simp [hpt]
  rw [realSplit1 a (fun z => dm4 c a a a z) (dm4 c a a a a) (dm4 c a a a b) rfl
    (fun z hz => dm4_k31_val hz.symm hab)] at hs
  linarith

/-- `k₃₁ + k₂₂ + (d−2) k₂₁₁ = 0` -/
theorem dm4_rel2 (hc0 : ∑ i, c i = 0) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    dm4 c a a a b + dm4 c a a b b + ((d : ℝ) - 2) * dm4 c a a b e = 0 := by
  have hs : ∑ z, dm4 c a a b z = 0 := by
    have heq : (∑ z, dm4 c a a b z)
        = ∫ U, ∑ z, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re
            * (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U z z).re ∂haarU := by
      unfold dm4
      exact (integral_finsetSum _ (fun z _ => integrable_haarU_of_continuous_real (by fun_prop))).symm
    rw [heq]
    have hpt : ∀ U : UG d, (∑ z, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re
        * (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U z z).re) = 0 := by
      intro U
      have hz0 : ∑ z : Fin d, (Rqc.Cubic.Ct c U z z).re = 0 := by
        rw [← Complex.re_sum, Rqc.Cubic.trace_Ct c U hc0]; simp
      rw [← Finset.mul_sum, hz0, mul_zero]
    simp [hpt]
  rw [realSplit2 hab (fun z => dm4 c a a b z) (dm4 c a a a b) (dm4 c a a b b) (dm4 c a a b e)
    (show dm4 c a a b a = dm4 c a a a b by unfold dm4; congr 1; funext U; ring)
    rfl
    (fun z hza hzb => dm4_k211_val hab hza.symm hzb.symm hab hae hbe)] at hs
  linarith

/-- `3 k₂₁₁ + (d−3) k₁₁₁₁ = 0` -/
theorem dm4_rel3 (hc0 : ∑ i, c i = 0) {a b e f : Fin d} (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f)
    (hbe : b ≠ e) (hbf : b ≠ f) (hef : e ≠ f) :
    3 * dm4 c a a b e + ((d : ℝ) - 3) * dm4 c a b e f = 0 := by
  have hs : ∑ z, dm4 c a b e z = 0 := by
    have heq : (∑ z, dm4 c a b e z)
        = ∫ U, ∑ z, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U b b).re
            * (Rqc.Cubic.Ct c U e e).re * (Rqc.Cubic.Ct c U z z).re ∂haarU := by
      unfold dm4
      exact (integral_finsetSum _ (fun z _ => integrable_haarU_of_continuous_real (by fun_prop))).symm
    rw [heq]
    have hpt : ∀ U : UG d, (∑ z, (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U b b).re
        * (Rqc.Cubic.Ct c U e e).re * (Rqc.Cubic.Ct c U z z).re) = 0 := by
      intro U
      have hz0 : ∑ z : Fin d, (Rqc.Cubic.Ct c U z z).re = 0 := by
        rw [← Complex.re_sum, Rqc.Cubic.trace_Ct c U hc0]; simp
      rw [← Finset.mul_sum, hz0, mul_zero]
    simp [hpt]
  rw [realSplit3 hab hae hbe (fun z => dm4 c a b e z) (dm4 c a a b e) (dm4 c a a b e)
      (dm4 c a a b e) (dm4 c a b e f)
    (show dm4 c a b e a = dm4 c a a b e by unfold dm4; congr 1; funext U; ring)
    (show dm4 c a b e b = dm4 c a a b e by
      calc dm4 c a b e b = dm4 c b b a e := by unfold dm4; congr 1; funext U; ring
        _ = dm4 c a a b e := dm4_k211_val hab.symm hbe hae hab hae hbe)
    (show dm4 c a b e e = dm4 c a a b e by
      calc dm4 c a b e e = dm4 c e e a b := by unfold dm4; congr 1; funext U; ring
        _ = dm4 c a a b e := dm4_k211_val hae.symm hbe.symm hab hab hae hbe)
    (fun w hwa hwb hwe =>
      dm4_k1111_val hab hae hwa.symm hbe hwb.symm hwe.symm hab hae haf hbe hbf hef)] at hs
  linarith

/-- `0 ≤ k₂₂ ≤ h₄` -/
theorem k22_le_h4 {a b : Fin d} (hab : a ≠ b) :
    0 ≤ dm4 c a a b b ∧ dm4 c a a b b ≤ dm4 c a a a a := by
  have hnn : 0 ≤ dm4 c a a b b := by
    apply integral_nonneg
    intro U
    simp only [Pi.zero_apply]
    nlinarith [sq_nonneg ((Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U b b).re)]
  refine ⟨hnn, ?_⟩
  have hi1 : Integrable (fun U : UG d => (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re
      * (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re) haarU := integrable_haarU_of_continuous_real (by fun_prop)
  have hi2 : Integrable (fun U : UG d => (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U b b).re
      * (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U b b).re) haarU := integrable_haarU_of_continuous_real (by fun_prop)
  have hle : (fun U : UG d => 2 * ((Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re
        * (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U b b).re))
      ≤ fun U : UG d =>
        (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re
            * (Rqc.Cubic.Ct c U a a).re
          + (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U b b).re
            * (Rqc.Cubic.Ct c U b b).re := fun U => by
    nlinarith [sq_nonneg ((Rqc.Cubic.Ct c U a a).re ^ 2 - (Rqc.Cubic.Ct c U b b).re ^ 2)]
  have h1 : Integrable (fun U : UG d => 2 * ((Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re
      * (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U b b).re)) haarU :=
    (integrable_haarU_of_continuous_real (by fun_prop)).const_mul 2
  have h2 : Integrable (fun U : UG d =>
      (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re
          * (Rqc.Cubic.Ct c U a a).re
        + (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U b b).re
          * (Rqc.Cubic.Ct c U b b).re) haarU := hi1.add hi2
  have hmono := integral_mono h1 h2 hle
  have hfint : ∫ U, 2 * ((Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re
      * (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U b b).re) ∂haarU = 2 * dm4 c a a b b := by
    rw [integral_const_mul]; rfl
  have hgint : ∫ U, ((Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re
        * (Rqc.Cubic.Ct c U a a).re * (Rqc.Cubic.Ct c U a a).re
      + (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U b b).re * (Rqc.Cubic.Ct c U b b).re
        * (Rqc.Cubic.Ct c U b b).re) ∂haarU = dm4 c a a a a + dm4 c b b b b := by
    rw [integral_add hi1 hi2]; rfl
  rw [hfint, hgint] at hmono
  have hval : dm4 c b b b b = dm4 c a a a a := dm4_h4_val b a
  linarith

set_option maxHeartbeats 1000000 in
/-- grouping `E ξ⁴` by index pattern, with `Σ K = 0`
(`Σ_{i≠j} K_i³K_j = −P₄`, `Σ_{i≠j} K_i²K_j² = P₂² − P₄`, `Σ_{distinct} K_i²K_jK_k = 2P₄ − P₂²`,
`Σ_{distinct} K_iK_jK_kK_l = 3P₂² − 6P₄`) -/
theorem diag4_expand (hd : 4 ≤ d) (K : Fin d → ℝ) (hK : ∑ i, K i = 0) {a b e f : Fin d}
    (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f) (hbe : b ≠ e) (hbf : b ≠ f) (hef : e ≠ f) :
    ∫ U, (∑ i, K i * (Rqc.Cubic.Ct c U i i).re) ^ 4 ∂haarU
      = (∑ i, K i ^ 4) * (dm4 c a a a a - 4 * dm4 c a a a b - 3 * dm4 c a a b b
            + 12 * dm4 c a a b e - 6 * dm4 c a b e f)
        + (∑ i, K i ^ 2) ^ 2 * (3 * dm4 c a a b b - 6 * dm4 c a a b e + 3 * dm4 c a b e f) := by
  set H4 : ℝ := dm4 c a a a a with hH4_def
  set K31 : ℝ := dm4 c a a a b with hK31_def
  set K22 : ℝ := dm4 c a a b b with hK22_def
  set K211 : ℝ := dm4 c a a b e with hK211_def
  set K1111 : ℝ := dm4 c a b e f with hK1111_def
  set P2 : ℝ := ∑ i, K i ^ 2 with hP2_def
  set P4 : ℝ := ∑ i, K i ^ 4 with hP4_def
  -- Step 1: expand the fourth power into a quadruple sum and integrate termwise
  have hpt : ∀ U : UG d, (∑ i, K i * (Rqc.Cubic.Ct c U i i).re) ^ 4
      = ∑ i, ∑ j, ∑ k, ∑ l, K i * K j * K k * K l *
          ((Rqc.Cubic.Ct c U i i).re * (Rqc.Cubic.Ct c U j j).re * (Rqc.Cubic.Ct c U k k).re
            * (Rqc.Cubic.Ct c U l l).re) := by
    intro U
    simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hint : ∫ U, (∑ i, K i * (Rqc.Cubic.Ct c U i i).re) ^ 4 ∂haarU
      = ∑ i, ∑ j, ∑ k, ∑ l, K i * K j * K k * K l * dm4 c i j k l := by
    simp only [hpt]
    rw [integral_finsetSum _ (fun i _ => integrable_haarU_of_continuous_real (by fun_prop))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => integrable_haarU_of_continuous_real (by fun_prop))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun k _ => integrable_haarU_of_continuous_real (by fun_prop))]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold dm4
    rw [integral_finsetSum _ (fun l _ => integrable_haarU_of_continuous_real (by fun_prop))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul]
  rw [hint]
  -- Step 2: the innermost (weighted) sum, by pattern of the fixed first three indices
  have hφ3AAA : ∀ x : Fin d, ∑ l, K l * dm4 c x x x l = K x * (H4 - K31) := by
    intro x
    have hVX : dm4 c x x x x = H4 := dm4_h4_val x a
    have hOFF : ∀ l, l ≠ x → dm4 c x x x l = K31 := fun l hl => dm4_k31_val hl.symm hab
    have := weightedSplit1 x K (fun l => dm4 c x x x l) hK (dm4 c x x x x) K31 rfl hOFF
    rwa [hVX] at this
  have hφ3AAB : ∀ x y : Fin d, x ≠ y →
      ∑ l, K l * dm4 c x x y l = K x * (K31 - K211) + K y * (K22 - K211) := by
    intro x y hxy
    have hVX : dm4 c x x y x = K31 := by
      have hre : dm4 c x x y x = dm4 c x x x y := by unfold dm4; congr 1; funext U; ring
      rw [hre]; exact dm4_k31_val hxy hab
    have hVY : dm4 c x x y y = K22 := dm4_k22_val hxy hab
    have hOFF : ∀ l, l ≠ x → l ≠ y → dm4 c x x y l = K211 := fun l hlx hly =>
      dm4_k211_val hxy hlx.symm hly.symm hab hae hbe
    exact weightedSplit2 hxy K (fun l => dm4 c x x y l) hK K31 K22 K211 hVX hVY hOFF
  have hφ3ABC : ∀ x y z : Fin d, x ≠ y → x ≠ z → y ≠ z →
      ∑ l, K l * dm4 c x y z l = (K x + K y + K z) * (K211 - K1111) := by
    intro x y z hxy hxz hyz
    have hVX : dm4 c x y z x = K211 := by
      have hre : dm4 c x y z x = dm4 c x x y z := by unfold dm4; congr 1; funext U; ring
      rw [hre]; exact dm4_k211_val hxy hxz hyz hab hae hbe
    have hVY : dm4 c x y z y = K211 := by
      have hre : dm4 c x y z y = dm4 c y y x z := by unfold dm4; congr 1; funext U; ring
      rw [hre]; exact dm4_k211_val hxy.symm hyz hxz hab hae hbe
    have hVZ : dm4 c x y z z = K211 := by
      have hre : dm4 c x y z z = dm4 c z z x y := by unfold dm4; congr 1; funext U; ring
      rw [hre]; exact dm4_k211_val hxz.symm hyz.symm hxy hab hae hbe
    have hOFF : ∀ l, l ≠ x → l ≠ y → l ≠ z → dm4 c x y z l = K1111 := fun l hlx hly hlz =>
      dm4_k1111_val hxy hxz hlx.symm hyz hly.symm hlz.symm hab hae haf hbe hbf hef
    have hsum := weightedSplit3 hxy hxz hyz K (fun l => dm4 c x y z l) hK K211 K211 K211 K1111
      hVX hVY hVZ hOFF
    linear_combination hsum
  -- Step 3: the second-innermost (weighted) sum `T(x,y) = Σ_k K_k φ₃(x,y,k)`, by pattern of `x,y`
  have hTxx : ∀ x : Fin d, ∑ k, K k * (∑ l, K l * dm4 c x x k l)
      = K x ^ 2 * (H4 - 2 * K31 - K22 + 2 * K211) + P2 * (K22 - K211) := by
    intro x
    have hsplit : ∑ k, K k * (∑ l, K l * dm4 c x x k l)
        = K x * (∑ l, K l * dm4 c x x x l)
          + ∑ k ∈ Finset.univ.erase x, K k * (∑ l, K l * dm4 c x x k l) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    rw [hsplit, hφ3AAA x]
    have hrest : ∑ k ∈ Finset.univ.erase x, K k * (∑ l, K l * dm4 c x x k l)
        = ∑ k ∈ Finset.univ.erase x, (K x * (K31 - K211) * K k + (K22 - K211) * K k ^ 2) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [hφ3AAB x k (Finset.ne_of_mem_erase hk).symm]; ring
    rw [hrest, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_erase_eq_sub (Finset.mem_univ x), Finset.sum_erase_eq_sub (Finset.mem_univ x),
      hK, ← hP2_def]
    ring
  have hTxy : ∀ x y : Fin d, x ≠ y → ∑ k, K k * (∑ l, K l * dm4 c x y k l)
      = (K x ^ 2 + K y ^ 2) * (K31 - K211) + 2 * K x * K y * (K22 - K211)
        + (K211 - K1111) * (P2 - 2 * K x ^ 2 - 2 * K y ^ 2 - 2 * K x * K y) := by
    intro x y hxy
    have hy_mem : y ∈ (Finset.univ : Finset (Fin d)).erase x :=
      Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
    have hsplit : ∑ k, K k * (∑ l, K l * dm4 c x y k l)
        = K x * (∑ l, K l * dm4 c x y x l)
          + (K y * (∑ l, K l * dm4 c x y y l)
             + ∑ k ∈ (Finset.univ.erase x).erase y, K k * (∑ l, K l * dm4 c x y k l)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase _ _ hy_mem]
    rw [hsplit]
    have hVX : (∑ l, K l * dm4 c x y x l) = K x * (K31 - K211) + K y * (K22 - K211) := by
      have hre : ∀ l, dm4 c x y x l = dm4 c x x y l := fun l => by
        unfold dm4; congr 1; funext U; ring
      simp_rw [hre]; exact hφ3AAB x y hxy
    have hVY : (∑ l, K l * dm4 c x y y l) = K y * (K31 - K211) + K x * (K22 - K211) := by
      have hre : ∀ l, dm4 c x y y l = dm4 c y y x l := fun l => by
        unfold dm4; congr 1; funext U; ring
      simp_rw [hre]; exact hφ3AAB y x hxy.symm
    rw [hVX, hVY]
    have hrest : ∑ k ∈ (Finset.univ.erase x).erase y, K k * (∑ l, K l * dm4 c x y k l)
        = ∑ k ∈ (Finset.univ.erase x).erase y,
            ((K211 - K1111) * (K x + K y) * K k + (K211 - K1111) * K k ^ 2) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkx := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
      have hky := (Finset.ne_of_mem_erase hk).symm
      rw [hφ3ABC x y k hxy hkx hky]; ring
    rw [hrest, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have herase2K : ∑ k ∈ (Finset.univ.erase x).erase y, K k = -K x - K y := by
      have h0 := Finset.add_sum_erase (Finset.univ : Finset (Fin d)) K (Finset.mem_univ x)
      have h1 := Finset.add_sum_erase _ K hy_mem
      rw [hK] at h0; linarith
    have herase2K2 : ∑ k ∈ (Finset.univ.erase x).erase y, K k ^ 2 = P2 - K x ^ 2 - K y ^ 2 := by
      have h0 := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
        (fun k => K k ^ 2) (Finset.mem_univ x)
      have h1 := Finset.add_sum_erase _ (fun k => K k ^ 2) hy_mem
      rw [← hP2_def] at h0; linarith
    rw [herase2K, herase2K2]
    ring
  -- power-sum identities (`Σ K = 0`)
  have hpsA : ∑ i, ∑ j ∈ Finset.univ.erase i, K i ^ 3 * K j = -P4 := by
    have : ∀ i, ∑ j ∈ Finset.univ.erase i, K i ^ 3 * K j = K i ^ 3 * (-K i) := by
      intro i
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i), hK]; ring
    simp_rw [this]
    rw [show (∑ i, K i ^ 3 * (-K i)) = -∑ i, K i ^ 4 by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring), ← hP4_def]
  have hpsB : ∑ i, ∑ j ∈ Finset.univ.erase i, K i ^ 2 * K j ^ 2 = P2 ^ 2 - P4 := by
    have : ∀ i, ∑ j ∈ Finset.univ.erase i, K i ^ 2 * K j ^ 2 = K i ^ 2 * (P2 - K i ^ 2) := by
      intro i
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i), ← hP2_def]
    simp_rw [this]
    rw [show (∑ i, K i ^ 2 * (P2 - K i ^ 2)) = P2 * ∑ i, K i ^ 2 - ∑ i, K i ^ 4 by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring),
      ← hP2_def, ← hP4_def]
    ring
  have hpsC : ∑ i, ∑ j ∈ Finset.univ.erase i, K i * K j = -P2 := by
    have : ∀ i, ∑ j ∈ Finset.univ.erase i, K i * K j = K i * (-K i) := by
      intro i
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i), hK]; ring
    simp_rw [this]
    rw [show (∑ i, K i * (-K i)) = -∑ i, K i ^ 2 by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring), ← hP2_def]
  -- Step 4: reassociate the quadruple sum and split into diagonal / off-diagonal in `i,j`
  have hreassoc : ∀ i j : Fin d, (∑ k, ∑ l, K i * K j * K k * K l * dm4 c i j k l)
      = K i * K j * ∑ k, K k * ∑ l, K l * dm4 c i j k l := by
    intro i j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  have hdiagoffdiag : ∀ i : Fin d, ∑ j, K i * K j * ∑ k, K k * ∑ l, K l * dm4 c i j k l
      = K i * K i * ∑ k, K k * ∑ l, K l * dm4 c i i k l
        + ∑ j ∈ Finset.univ.erase i, K i * K j * ∑ k, K k * ∑ l, K l * dm4 c i j k l := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  -- diagonal (`i = j`) contribution
  have hdiagsum : ∑ i, K i * K i * ∑ k, K k * ∑ l, K l * dm4 c i i k l
      = P4 * (H4 - 2 * K31 - K22 + 2 * K211) + P2 ^ 2 * (K22 - K211) := by
    have hpt : ∀ i, K i * K i * ∑ k, K k * ∑ l, K l * dm4 c i i k l
        = K i ^ 4 * (H4 - 2 * K31 - K22 + 2 * K211) + (P2 * (K22 - K211)) * K i ^ 2 := by
      intro i; rw [hTxx i]; ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hP4_def, ← hP2_def]
    ring
  -- off-diagonal (`i ≠ j`) contribution
  -- `Σ_j ne i, K_j^3` etc. are not directly power-sum-friendly (Σ K^3 ≠ 0 in general), so we
  -- instead prove the off-diagonal contribution using the *double* power sums `Σ_i Σ_{j≠i}`, via
  -- `sum_ne_comm` to reduce `Σ_i Σ_{j≠i} K_i K_j^3` to `Σ_i Σ_{j≠i} K_i^3 K_j` (= `hpsA`).
  have sum_ne_comm : ∀ f : Fin d → Fin d → ℝ,
      ∑ i, ∑ j ∈ Finset.univ.erase i, f i j = ∑ j, ∑ i ∈ Finset.univ.erase j, f i j := by
    intro f
    have h1 : ∑ i, ∑ j ∈ Finset.univ.erase i, f i j = (∑ i, ∑ j, f i j) - ∑ i, f i i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_erase_eq_sub (Finset.mem_univ i))
    have h2 : ∑ j, ∑ i ∈ Finset.univ.erase j, f i j = (∑ j, ∑ i, f i j) - ∑ j, f j j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_erase_eq_sub (Finset.mem_univ j))
    rw [h1, h2, Finset.sum_comm]
  have hpsAprime : ∑ i, ∑ j ∈ Finset.univ.erase i, K i * K j ^ 3 = -P4 := by
    have := sum_ne_comm (fun i j => K j ^ 3 * K i)
    have heq : ∑ i, ∑ j ∈ Finset.univ.erase i, K j ^ 3 * K i
        = ∑ i, ∑ j ∈ Finset.univ.erase i, K i * K j ^ 3 :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [heq] at this
    have heq2 : ∑ j, ∑ i ∈ Finset.univ.erase j, K j ^ 3 * K i
        = ∑ i, ∑ j ∈ Finset.univ.erase i, K i ^ 3 * K j := by
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
    rw [heq2] at this
    rw [this, hpsA]
  have hinner : ∀ i : Fin d,
      ∑ j ∈ Finset.univ.erase i, K i * K j * (∑ k, K k * ∑ l, K l * dm4 c i j k l)
        = (K31 - K211) * (∑ j ∈ Finset.univ.erase i, K i ^ 3 * K j)
          + (K31 - K211) * (∑ j ∈ Finset.univ.erase i, K i * K j ^ 3)
          + 2 * (K22 - K211) * (∑ j ∈ Finset.univ.erase i, K i ^ 2 * K j ^ 2)
          + (K211 - K1111) * P2 * (∑ j ∈ Finset.univ.erase i, K i * K j)
          - (K211 - K1111) * 2 * (∑ j ∈ Finset.univ.erase i, K i ^ 3 * K j)
          - (K211 - K1111) * 2 * (∑ j ∈ Finset.univ.erase i, K i * K j ^ 3)
          - (K211 - K1111) * 2 * (∑ j ∈ Finset.univ.erase i, K i ^ 2 * K j ^ 2) := by
    intro i
    have hpt : ∀ j ∈ Finset.univ.erase i,
        K i * K j * (∑ k, K k * ∑ l, K l * dm4 c i j k l)
        = (K31 - K211) * (K i ^ 3 * K j) + (K31 - K211) * (K i * K j ^ 3)
          + 2 * (K22 - K211) * (K i ^ 2 * K j ^ 2)
          + (K211 - K1111) * P2 * (K i * K j)
          - (K211 - K1111) * 2 * (K i ^ 3 * K j) - (K211 - K1111) * 2 * (K i * K j ^ 3)
          - (K211 - K1111) * 2 * (K i ^ 2 * K j ^ 2) := by
      intro j hj
      rw [hTxy i j (Finset.ne_of_mem_erase hj).symm]; ring
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have houter : ∑ i, ∑ j ∈ Finset.univ.erase i,
      K i * K j * (∑ k, K k * ∑ l, K l * dm4 c i j k l)
        = (K31 - K211) * (∑ i, ∑ j ∈ Finset.univ.erase i, K i ^ 3 * K j)
          + (K31 - K211) * (∑ i, ∑ j ∈ Finset.univ.erase i, K i * K j ^ 3)
          + 2 * (K22 - K211) * (∑ i, ∑ j ∈ Finset.univ.erase i, K i ^ 2 * K j ^ 2)
          + (K211 - K1111) * P2 * (∑ i, ∑ j ∈ Finset.univ.erase i, K i * K j)
          - (K211 - K1111) * 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, K i ^ 3 * K j)
          - (K211 - K1111) * 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, K i * K j ^ 3)
          - (K211 - K1111) * 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, K i ^ 2 * K j ^ 2) := by
    rw [Finset.sum_congr rfl (fun i _ => hinner i)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hoffdiag : ∑ i, ∑ j ∈ Finset.univ.erase i,
      K i * K j * (∑ k, K k * ∑ l, K l * dm4 c i j k l)
        = -2 * P4 * (K31 - K211) + 2 * (P2 ^ 2 - P4) * (K22 - K211)
          + (6 * P4 - 3 * P2 ^ 2) * (K211 - K1111) := by
    rw [houter, hpsA, hpsAprime, hpsB, hpsC]; ring
  -- Step 5: assemble diagonal + off-diagonal and match the target expansion
  have hS : ∑ i, ∑ j, K i * K j * ∑ k, K k * ∑ l, K l * dm4 c i j k l
      = P4 * (H4 - 4 * K31 - 3 * K22 + 12 * K211 - 6 * K1111)
        + P2 ^ 2 * (3 * K22 - 6 * K211 + 3 * K1111) := by
    rw [Finset.sum_congr rfl (fun i _ => hdiagoffdiag i), Finset.sum_add_distrib, hdiagsum,
      hoffdiag]
    ring
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hreassoc i j))]
  exact hS

set_option maxHeartbeats 1000000 in
/-- the scalar core of Lemma diag4: eliminate `k₃₁, k₂₁₁, k₁₁₁₁` with the trace relations; the result
is affine in `k₂₂ ∈ [0, h₄]`; check both endpoints (`c_a ≤ c_b`, `c″ ≥ 0`, `c_k ≥ c_a`) -/
theorem diag4_scalar (d : ℝ) (hd : 4 ≤ d) (h k31 k22 k211 k1111 P2 P4 : ℝ)
    (r1 : h + (d - 1) * k31 = 0) (r2 : k31 + k22 + (d - 2) * k211 = 0)
    (r3 : 3 * k211 + (d - 3) * k1111 = 0) (hk0 : 0 ≤ k22) (hkh : k22 ≤ h)
    (hP4 : 0 ≤ P4) (hP42 : P4 ≤ P2 ^ 2) :
    P4 * (h - 4 * k31 - 3 * k22 + 12 * k211 - 6 * k1111) + P2 ^ 2 * (3 * k22 - 6 * k211 + 3 * k1111)
      ≤ cb d * h * P2 ^ 2 := by
  have hh : 0 ≤ h := le_trans hk0 hkh
  have hd1 : (0:ℝ) < d - 1 := by linarith
  have hd2 : (0:ℝ) < d - 2 := by linarith
  have hd3 : (0:ℝ) < d - 3 := by linarith
  -- eliminate `k31, k211, k1111` (no division: multiplied-out linear relations)
  have hk31c : (d - 1) * k31 = -h := by linarith [r1]
  have hk211c : (d - 1) * (d - 2) * k211 = h - (d - 1) * k22 := by
    linear_combination (d - 1) * r2 - r1
  have hk1111c : (d - 1) * (d - 2) * (d - 3) * k1111 = -3 * (h - (d - 1) * k22) := by
    linear_combination (d - 1) * (d - 2) * r3 - 3 * hk211c
  have e1 : (d - 1) * (d - 2) * (d - 3) * k31 = (d - 2) * (d - 3) * (-h) := by
    rw [show (d - 1) * (d - 2) * (d - 3) * k31 = (d - 2) * (d - 3) * ((d - 1) * k31) by ring,
      hk31c]
  have e2 : (d - 1) * (d - 2) * (d - 3) * k211 = (d - 3) * (h - (d - 1) * k22) := by
    rw [show (d - 1) * (d - 2) * (d - 3) * k211
        = (d - 3) * ((d - 1) * (d - 2) * k211) by ring, hk211c]
  have ecb : (d - 1) * (d - 2) * (d - 3) * cb d = (d - 1) * (3 * (d ^ 2 - 3 * d + 3)) := by
    have hcb : cb d * ((d - 2) * (d - 3)) = 3 * (d ^ 2 - 3 * d + 3) := by
      unfold cb; field_simp
    rw [show (d - 1) * (d - 2) * (d - 3) * cb d = (d - 1) * (cb d * ((d - 2) * (d - 3))) by ring,
      hcb]
  -- the goal, scaled by `(d-1)(d-2)(d-3) > 0`, equals the affine-in-`k22` expression `c0 + c1 * k22`
  set c0 : ℝ := h * (3 * P2 ^ 2 * d ^ 3 - 12 * P2 ^ 2 * d ^ 2 + 24 * P2 ^ 2 * d - 18 * P2 ^ 2
      - P4 * d ^ 3 + 2 * P4 * d ^ 2 - 3 * P4 * d) with hc0_def
  set c1 : ℝ := -3 * P2 ^ 2 * d ^ 3 + 12 * P2 ^ 2 * d ^ 2 - 18 * P2 ^ 2 * d + 9 * P2 ^ 2
      + 3 * P4 * d ^ 3 - 6 * P4 * d ^ 2 + 3 * P4 * d with hc1_def
  have hscaled : (d - 1) * (d - 2) * (d - 3) * (cb d * h * P2 ^ 2
      - (P4 * (h - 4 * k31 - 3 * k22 + 12 * k211 - 6 * k1111)
          + P2 ^ 2 * (3 * k22 - 6 * k211 + 3 * k1111)))
      = c0 + c1 * k22 := by
    rw [hc0_def, hc1_def]
    linear_combination h * P2 ^ 2 * ecb + 4 * P4 * e1 + (6 * P2 ^ 2 - 12 * P4) * e2
      + (6 * P4 - 3 * P2 ^ 2) * hk1111c
  have hΔpos : (0:ℝ) < (d - 1) * (d - 2) * (d - 3) := by positivity
  -- the two endpoint nonnegativity facts
  have ha4 : (0:ℝ) ≤ d * (d ^ 2 - 2 * d + 3) := by nlinarith [sq_nonneg (d - 1)]
  have ha2a4 : (0:ℝ) ≤ (d - 2) * (2 * d ^ 2 - 6 * d + 9) := by
    nlinarith [sq_nonneg (2 * d - 3), hd2.le]
  have hc0nn : 0 ≤ c0 := by
    rw [hc0_def]
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hP42), mul_nonneg hh ha4, mul_nonneg hh ha2a4]
  have hb2 : (0:ℝ) ≤ 6 * d - 9 := by linarith
  have hb4 : (0:ℝ) ≤ 2 * d ^ 2 * (d - 2) := by positivity
  have hc0h_nn : 0 ≤ c0 + c1 * h := by
    have heq : c0 + c1 * h = h * ((6 * d - 9) * P2 ^ 2 + 2 * d ^ 2 * (d - 2) * P4) := by
      rw [hc0_def, hc1_def]; ring
    rw [heq]
    exact mul_nonneg hh (add_nonneg (mul_nonneg hb2 (sq_nonneg P2)) (mul_nonneg hb4 hP4))
  -- the affine (in `k22`) combination and a case split on `h = 0`
  have haffine : h * (c0 + c1 * k22) = (h - k22) * c0 + k22 * (c0 + c1 * h) := by ring
  have hprod : 0 ≤ h * (c0 + c1 * k22) := by
    rw [haffine]
    have t1 : 0 ≤ (h - k22) * c0 := mul_nonneg (by linarith) hc0nn
    have t2 : 0 ≤ k22 * (c0 + c1 * h) := mul_nonneg hk0 hc0h_nn
    linarith
  have hcnn : 0 ≤ c0 + c1 * k22 := by
    rcases hh.eq_or_lt with heq | hpos
    · have hk22z : k22 = 0 := by
        have hh0 : h = 0 := heq.symm
        linarith
      rw [hk22z]; simpa using hc0nn
    · by_contra hneg
      push_neg at hneg
      have : (0:ℝ) < -(c0 + c1 * k22) := by linarith
      have := mul_pos hpos this
      linarith [hprod]
  have hfinal : 0 ≤ (d - 1) * (d - 2) * (d - 3) * (cb d * h * P2 ^ 2
      - (P4 * (h - 4 * k31 - 3 * k22 + 12 * k211 - 6 * k1111)
          + P2 ^ 2 * (3 * k22 - 6 * k211 + 3 * k1111))) := by
    rw [hscaled]; exact hcnn
  by_contra hcon
  push_neg at hcon
  have : (0:ℝ) < -(cb d * h * P2 ^ 2
      - (P4 * (h - 4 * k31 - 3 * k22 + 12 * k211 - 6 * k1111)
          + P2 ^ 2 * (3 * k22 - 6 * k211 + 3 * k1111))) := by linarith
  have := mul_pos hΔpos this
  linarith [hfinal]

/-- **Lemma diag4**: `E ξ⁴ ≤ c_b h₄ P₂²` with `h₄ = E C̃₁₁⁴`, for `d ≥ 4`, `Σ c = 0`, `Σ K = 0` -/
theorem diag4 (hd : 4 ≤ d) (hc0 : ∑ i, c i = 0) (K : Fin d → ℝ) (hK : ∑ i, K i = 0) :
    ∫ U, (∑ i, K i * (Rqc.Cubic.Ct c U i i).re) ^ 4 ∂haarU
      ≤ cb d * (∫ U, (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re ^ 4 ∂haarU)
          * (∑ i, K i ^ 2) ^ 2 := by
  have ha : (0:ℕ) < d := by omega
  have hbb : (1:ℕ) < d := by omega
  have he : (2:ℕ) < d := by omega
  have hf : (3:ℕ) < d := by omega
  set a : Fin d := ⟨0, ha⟩ with ha_def
  set b : Fin d := ⟨1, hbb⟩ with hb_def
  set e : Fin d := ⟨2, he⟩ with he_def
  set f : Fin d := ⟨3, hf⟩ with hf_def
  have hab : a ≠ b := by simp [ha_def, hb_def, Fin.ext_iff]
  have hae : a ≠ e := by simp [ha_def, he_def, Fin.ext_iff]
  have haf : a ≠ f := by simp [ha_def, hf_def, Fin.ext_iff]
  have hbe : b ≠ e := by simp [hb_def, he_def, Fin.ext_iff]
  have hbf : b ≠ f := by simp [hb_def, hf_def, Fin.ext_iff]
  have hef : e ≠ f := by simp [he_def, hf_def, Fin.ext_iff]
  have hexpand := diag4_expand (c := c) hd K hK hab hae haf hbe hbf hef
  have hr1 := dm4_rel1 hc0 hab
  have hr2 := dm4_rel2 hc0 hab hae hbe
  have hr3 := dm4_rel3 hc0 hab hae haf hbe hbf hef
  have hk22 := k22_le_h4 (c := c) hab
  have hP4nn : (0:ℝ) ≤ ∑ i, K i ^ 4 := Finset.sum_nonneg (fun i _ => by positivity)
  have hP4P2 : (∑ i, K i ^ 4) ≤ (∑ i, K i ^ 2) ^ 2 := by
    have hexp : (∑ i, K i ^ 2) ^ 2 = ∑ i, ∑ j, K i ^ 2 * K j ^ 2 := by
      rw [sq]; exact Fintype.sum_mul_sum (fun i => K i ^ 2) (fun j => K j ^ 2)
    rw [hexp]
    apply Finset.sum_le_sum
    intro i _
    have hmem : K i ^ 2 * K i ^ 2 ≤ ∑ j, K i ^ 2 * K j ^ 2 :=
      Finset.single_le_sum (f := fun j => K i ^ 2 * K j ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ i)
    nlinarith [hmem]
  have hscalar := diag4_scalar d (by exact_mod_cast hd) (dm4 c a a a a) (dm4 c a a a b)
    (dm4 c a a b b) (dm4 c a a b e) (dm4 c a b e f) (∑ i, K i ^ 2) (∑ i, K i ^ 4)
    hr1 hr2 hr3 hk22.1 hk22.2 hP4nn hP4P2
  rw [hexpand]
  have h00 : dm4 c a a a a = ∫ U, (Rqc.Cubic.Ct c U a a).re ^ 4 ∂haarU := by
    unfold dm4
    congr 1; funext U; ring
  rw [h00] at hscalar ⊢
  linarith [hscalar]

end degree4

/-! ## Degree four: the sphere moment `h₄`

`h₄ = E C̃₁₁⁴ = (3p₂² + 6p₄)/(d(d+1)(d+2)(d+3))` for `C̃ = U diag(c) U†`, `Σ c = 0`, `d = k + 1`.

**Route (no Gaussian/Wick calculus).** `C̃₁₁ = Σ_j c_j |U₀ⱼ|²` (`Ct_zero_zero`) and the row `w = (|U₀ⱼ|²)ⱼ` is
flat-Dirichlet (`Rqc.HC.integral_rowNormSq_haar`) with the Dirichlet moments `Rqc.HC.dirichlet_moment`
(`E ∏ w_i^{a_i} = k! ∏ a_i! / (k + Σ a_i)!`, `RqcLean.Haar.RowDirichlet`). The multinomial expansion
`(Σ c_j w_j)⁴ = 4! Σ_{|a|=4} ∏ (c_j w_j)^{a_j}/a_j!` (`piAntidiagSum_pow`, by induction over `Finset.cons` with
`Finset.piAntidiag_cons`) then gives `E(Σ c_j w_j)⁴ = 4! k!/(k+4)! · h₄(c)` with `h₄` the complete homogeneous
symmetric sum, and `24 h₄ = p₁⁴ + 6p₁²p₂ + 3p₂² + 8p₁p₃ + 6p₄` (`homogSum_vals`, same induction) gives
`sphere_moment4`. -/

section sphere4

open MeasureTheory Set
open scoped ENNReal

/-- `C̃₁₁ = (U diag(c) U†)₀₀ = Σ_j c_j |U₀ⱼ|²` -/
theorem Ct_zero_zero (k : ℕ) (c : Fin (k + 1) → ℝ) (U : Rqc.UG (k + 1)) :
    (Rqc.Cubic.Ct c U 0 0).re = ∑ j, c j * Rqc.HC.rowNormSq U j := by
  simp only [Rqc.Cubic.Ct, Rqc.cj, Rqc.Cubic.Dm, Matrix.mul_apply,
    Matrix.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Rqc.HC.rowNormSq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, RCLike.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-! ### Sums over compositions `Σ_{|a| = n} ∏ F_j(a_j)`: multinomial expansion and the complete
homogeneous sums `h_n = Σ_{|a| = n} ∏ c^a` in terms of power sums -/

/-- `T(F; s, n) = Σ_{a ∈ piAntidiag s n} ∏_{j ∈ s} F_j(a_j)` -/
def piAntidiagSum {ι : Type*} [DecidableEq ι] (F : ι → ℕ → ℝ) (s : Finset ι) (n : ℕ) : ℝ :=
  ∑ a ∈ s.piAntidiag n, ∏ j ∈ s, F j (a j)

lemma piAntidiagSum_empty {ι : Type*} [DecidableEq ι] (F : ι → ℕ → ℝ) (n : ℕ) :
    piAntidiagSum F ∅ n = if n = 0 then 1 else 0 := by
  cases n <;> simp [piAntidiagSum]

lemma piAntidiagSum_cons {ι : Type*} [DecidableEq ι] (F : ι → ℕ → ℝ) (i : ι) (s : Finset ι)
    (hi : i ∉ s) (n : ℕ) :
    piAntidiagSum F (Finset.cons i s hi) n = ∑ p ∈ Finset.antidiagonal n, F i p.1 * piAntidiagSum F s p.2 := by
  unfold piAntidiagSum
  rw [Finset.piAntidiag_cons hi, Finset.sum_disjiUnion]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hfi : f i = 0 := by
    by_contra h
    exact hi ((Finset.mem_piAntidiag.1 hf).2 i h)
  simp only [addRightEmbedding_apply, Finset.prod_cons, Pi.add_apply, hfi, zero_add, ite_true]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [hji]

/-- multinomial expansion: `(Σ_{j ∈ s} x_j)^n = n! Σ_{|a| = n} ∏ x_j^{a_j}/a_j!` -/
lemma piAntidiagSum_pow {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (s : Finset ι) (n : ℕ) :
    (∑ j ∈ s, x j) ^ n = (n.factorial : ℝ) * piAntidiagSum (fun j m => x j ^ m / (m.factorial : ℝ)) s n := by
  induction s using Finset.cons_induction generalizing n with
  | empty => cases n <;> simp [piAntidiagSum_empty]
  | cons i s hi ih =>
    rw [Finset.sum_cons, piAntidiagSum_cons, (Commute.all _ _).add_pow', Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨p1, p2⟩ := p
    rw [Finset.mem_antidiagonal] at hp
    subst hp
    have h2 : piAntidiagSum (fun j m => x j ^ m / (m.factorial : ℝ)) s p2
        = (∑ j ∈ s, x j) ^ p2 / (p2.factorial : ℝ) := by
      rw [ih p2]
      field_simp
    have hc : ((p1 + p2).choose p1 : ℝ) * p1.factorial * p2.factorial = (p1 + p2).factorial := by
      rw [Nat.choose_symm_add]
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p1 p2
    simp only [h2, nsmul_eq_mul]
    have h1 : (p1.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h2' : (p2.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [← hc]
    field_simp

/-- `h_n(c; s) = Σ_{a ∈ piAntidiag s n} ∏_{j ∈ s} c_j^{a_j}` -/
abbrev homogSum {ι : Type*} [DecidableEq ι] (c : ι → ℝ) (s : Finset ι) (n : ℕ) : ℝ :=
  piAntidiagSum (fun j m => c j ^ m) s n

lemma homogSum_vals {ι : Type*} [DecidableEq ι] (c : ι → ℝ) (s : Finset ι) :
    homogSum c s 0 = 1 ∧ homogSum c s 1 = ∑ j ∈ s, c j ∧
      2 * homogSum c s 2 = (∑ j ∈ s, c j) ^ 2 + ∑ j ∈ s, c j ^ 2 ∧
      6 * homogSum c s 3 = (∑ j ∈ s, c j) ^ 3 + 3 * (∑ j ∈ s, c j) * (∑ j ∈ s, c j ^ 2)
        + 2 * ∑ j ∈ s, c j ^ 3 ∧
      24 * homogSum c s 4 = (∑ j ∈ s, c j) ^ 4 + 6 * (∑ j ∈ s, c j) ^ 2 * (∑ j ∈ s, c j ^ 2)
        + 3 * (∑ j ∈ s, c j ^ 2) ^ 2 + 8 * (∑ j ∈ s, c j) * (∑ j ∈ s, c j ^ 3)
        + 6 * ∑ j ∈ s, c j ^ 4 := by
  induction s using Finset.cons_induction with
  | empty =>
    simp [homogSum, piAntidiagSum_empty]
  | cons i s hi ih =>
    obtain ⟨e0, e1, e2, e3, e4⟩ := ih
    simp only [homogSum, piAntidiagSum_cons _ i s hi, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_cons]
    norm_num
    refine ⟨e0, ?_, ?_, ?_, ?_⟩
    · linear_combination e1 + c i * e0
    · linear_combination e2 + 2 * c i * e1 + 2 * c i ^ 2 * e0
    · linear_combination e3 + 3 * c i * e2 + 6 * c i ^ 2 * e1 + 6 * c i ^ 3 * e0
    · linear_combination e4 + 4 * c i * e3 + 12 * c i ^ 2 * e2 + 24 * c i ^ 3 * e1
        + 24 * c i ^ 4 * e0

/-- **Degree-four sphere moment** (`Σ c = 0`): `E(Σ_j c_j w_j)⁴ = (3p₂² + 6p₄)/(d(d+1)(d+2)(d+3))`,
`d = k + 1` (general `c`: `(p₁⁴ + 6p₁²p₂ + 3p₂² + 8p₁p₃ + 6p₄)/(d(d+1)(d+2)(d+3))`) -/
theorem sphere_moment4 (k : ℕ) (c : Fin (k + 1) → ℝ) (hc0 : ∑ i, c i = 0) :
    ∫ V, (∑ j, c j * Rqc.HC.rowNormSq V j) ^ 4 ∂Rqc.haarU = h4 (k + 1) c := by
  have hexp : ∀ V : Rqc.UG (k + 1), (∑ j, c j * Rqc.HC.rowNormSq V j) ^ 4
      = ∑ a ∈ Finset.univ.piAntidiag 4,
          24 * ∏ j, (c j * Rqc.HC.rowNormSq V j) ^ a j / ((a j).factorial : ℝ) := by
    intro V
    rw [piAntidiagSum_pow, piAntidiagSum, Finset.mul_sum]
    rfl
  simp_rw [hexp]
  rw [integral_finsetSum]
  swap
  · intro a _
    exact (continuous_const.mul (continuous_finsetProd _ fun j _ =>
      ((continuous_const.mul ((continuous_apply j).comp Rqc.HC.continuous_rowNormSq)).pow _).div_const _)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm : ∀ a ∈ Finset.univ.piAntidiag 4,
      ∫ V, 24 * ∏ j, (c j * Rqc.HC.rowNormSq V j) ^ a j / ((a j).factorial : ℝ) ∂Rqc.haarU
        = 24 * (k.factorial : ℝ) / ((k + 4).factorial : ℝ) * ∏ j, c j ^ a j := by
    intro a ha
    have hs : ∑ i, a i = 4 := (Finset.mem_piAntidiag.1 ha).1
    have hpt : ∀ V : Rqc.UG (k + 1),
        ∏ j, (c j * Rqc.HC.rowNormSq V j) ^ a j / ((a j).factorial : ℝ)
          = (∏ j, c j ^ a j / ((a j).factorial : ℝ)) * ∏ j, Rqc.HC.rowNormSq V j ^ a j := by
      intro V
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_pow]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_const_mul, Rqc.HC.dirichlet_moment, hs, Finset.prod_div_distrib]
    have hf : ((k + 4).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hP : (∏ j, ((a j).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hv := (homogSum_vals c Finset.univ).2.2.2.2
  have hp1 : ∑ j : Fin (k + 1), c j = 0 := hc0
  rw [hp1] at hv
  change 24 * (k.factorial : ℝ) / ((k + 4).factorial : ℝ) * homogSum c Finset.univ 4 = _
  have hfac : ((k + 4).factorial : ℝ)
      = (k + 4) * (k + 3) * (k + 2) * (k + 1) * (k.factorial : ℝ) := by
    simp only [Nat.factorial_succ]
    push_cast
    ring
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  unfold h4 Rqc.PowerSums.p
  rw [hfac]
  push_cast
  field_simp
  linear_combination ((k : ℝ) + 2) * (k + 3) * (k + 4) * hv

/-- **The value `h₄`** (Lemma diag4): `E C̃₁₁⁴ = (3p₂² + 6p₄)/(d(d+1)(d+2)(d+3))` -/
theorem m4diag_eq (k : ℕ) (c : Fin (k + 1) → ℝ) (hc0 : ∑ i, c i = 0) :
    ∫ U, (Rqc.Cubic.Ct c U 0 0).re ^ 4 ∂Rqc.haarU = h4 (k + 1) c := by
  simp_rw [Ct_zero_zero]
  exact sphere_moment4 k c hc0

/-- **Size of `h₄`** (Lemma diag4): `0 ≤ h₄ ≤ (3κ² + 6ε²κ/d)/d²` (`d ≥ 2`; uses `p₂ = κ(d²−1)/d`,
`|p₄| ≤ ε²p₂`) -/
theorem h4_bounds {d : ℕ} (hd : 2 ≤ d) (c : Fin d → ℝ) :
    0 ≤ h4 d c ∧
      h4 d c ≤ (3 * Rqc.PowerSums.κ d c ^ 2 + 6 * Rqc.PowerSums.ε c ^ 2 * Rqc.PowerSums.κ d c / d) / (d : ℝ) ^ 2 := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set D : ℝ := (d : ℝ) with hDdef
  set t := Rqc.PowerSums.p c 2 with ht
  set e2 := Rqc.PowerSums.ε c ^ 2 with he2
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hp40 : 0 ≤ Rqc.PowerSums.p c 4 := Finset.sum_nonneg fun i _ => by positivity
  have hp4 : Rqc.PowerSums.p c 4 ≤ e2 * t := (le_abs_self _).trans (Rqc.PowerSums.abs_p4_le c)
  have he20 : 0 ≤ e2 := sq_nonneg _
  have hQ : 0 < D * (D + 1) * (D + 2) * (D + 3) := by positivity
  have hD1 : 0 < D ^ 2 - 1 := by nlinarith
  refine ⟨div_nonneg (by positivity) hQ.le, ?_⟩
  have hR : (3 * Rqc.PowerSums.κ d c ^ 2 + 6 * Rqc.PowerSums.ε c ^ 2 * Rqc.PowerSums.κ d c / d) / D ^ 2
      = 3 * t ^ 2 / (D ^ 2 - 1) ^ 2 + 6 * e2 * t / ((D ^ 2 - 1) * D ^ 2) := by
    unfold Rqc.PowerSums.κ
    rw [← ht, ← he2, ← hDdef]
    field_simp
  rw [hR]
  unfold h4
  rw [← ht, ← hDdef, add_div]
  refine add_le_add ?_ ?_
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  · calc 6 * Rqc.PowerSums.p c 4 / (D * (D + 1) * (D + 2) * (D + 3))
        ≤ 6 * e2 * t / (D * (D + 1) * (D + 2) * (D + 3)) := by
          exact div_le_div_of_nonneg_right (by linarith) hQ.le
      _ ≤ 6 * e2 * t / ((D ^ 2 - 1) * D ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

end sphere4

end Rqc.DiagMoments

import ExactEntropy.HaarCubic
import RqcLean.Matrix.Pivot
import RqcLean.Spectral.PowerSums

/-!
# Rate note §5: the degree ≤ 3 Haar moments used by Lemmas P1–P3, exposed as statements

`C̃ = U diag(c) U†` (`HaarCubic.Ct c U`), `Σ c = 0`, `u = C̃₁₁`, `w = C̃₂₂`, `c₁₂ = C̃₁₂` (note, §5).
`HaarCubic` already exports `E_diag` (`E u = 0`), `E_diag_sq` (`E u² = y`), `E_offdiag_sq`
(`E|c₁₂|² = κ/d`), `E_diag_cube` (`h₃`), `E_colAbove_normSq`, `E_bCb` (`E₃(m)`). The three
cubic pattern values `g₃`, `k₃`, `l₃` are only intermediate in `HaarCubic` (`HaarCubic.G_val` is
public; `K` and `L` are determined by `HaarCubic.rel_v`, `HaarCubic.rel_vii`); they are exposed here
in real form, together with `E[u w]`:

* `E_diag_mul_diag`: `E[C̃_aa C̃_bb] = −p₂/(d(d²−1)) = −κ/d²` (`a ≠ b`; from the polarised degree-two
  twirl `twirl2_eq`, directly at the point `(a,b),(a,b)`);
* `E_g3`: `g₃ = E[C̃_aa |C̃_ab|²] = p₃/((d²−1)(d+2))` (`HaarCubic.G_val`);
* `E_k3`: `k₃ = E[C̃_aa C̃_bb²] = −h₃/(d−1)` (`HaarCubic.rel_v` + `HaarCubic.H_val`, symmetry);
* `E_l3`: `l₃ = E[C̃_ee |C̃_ab|²] = −2g₃/(d−2)` (`a, b, e` distinct; `HaarCubic.rel_vii`);
* `E_u_colAbove`: `E[u |b_m|²] = g₃ + (m−2) l₃` (Lean column index `k = m − 1`);
* `abs_g3_h3_le`: `|g₃| ≤ qκ/(d(d+2))`, `|h₃| ≤ 2qκ/(d(d+2))`.
-/

open MeasureTheory Matrix Rqc

noncomputable section

namespace Rate

variable {d : ℕ} {c : Fin d → ℝ}

/-- the diagonal entries of `C̃` are real (imaginary part) -/
private theorem Ct_diag_im (U : UG d) (k : Fin d) : (HaarCubic.Ct c U k k).im = 0 := by
  rw [← HaarCubic.Ct_diag_real U k]; exact Complex.ofReal_im _

/-- `C̃_kk * w` has real part `C̃_kk.re * w.re` since `C̃_kk` is real -/
private theorem mul_re_diag (U : UG d) (k : Fin d) (w : ℂ) :
    (HaarCubic.Ct c U k k * w).re = (HaarCubic.Ct c U k k).re * w.re := by
  rw [Complex.mul_re, Ct_diag_im U k, zero_mul, sub_zero]

/-- `C̃_kk * C̃_kk` has real part `C̃_kk.re ^ 2` -/
private theorem sq_re_diag (U : UG d) (k : Fin d) :
    (HaarCubic.Ct c U k k * HaarCubic.Ct c U k k).re = (HaarCubic.Ct c U k k).re ^ 2 := by
  rw [Complex.mul_re, Ct_diag_im U k]; ring

/-- `‖C̃_ij‖² = Re(C̃_ij C̃_ji)` -/
private theorem normSq_Ct (U : UG d) (i j : Fin d) :
    ‖HaarCubic.Ct c U i j‖ ^ 2 = (HaarCubic.Ct c U i j * HaarCubic.Ct c U j i).re := by
  rw [← HaarCubic.Ct_star c U i j, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

/-- `E[C̃_aa C̃_bb] = −p₂/(d(d²−1))` for `a ≠ b` (`= −κ/d²`) -/
theorem E_diag_mul_diag (hc0 : ∑ i, c i = 0) (hd : 2 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U b b).re ∂haarU
      = -(Rqc.PowerSums.p c 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))) := by
  have h : ∫ U, HaarCubic.Ct c U a a * HaarCubic.Ct c U b b ∂haarU
      = Rqc.twirl2 (HaarCubic.Dm c) (a, b) (a, b) :=
    (HaarCubic.twirl2_apply (HaarCubic.Dm c) (a, b) (a, b)).symm
  rw [twirl2_eq (HaarCubic.Dm c) hd] at h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, swapOp,
    Matrix.of_apply, hab, Ne.symm hab, and_self, ite_false, mul_zero, add_zero, mul_one,
    HaarCubic.trace_Dm, hc0, HaarCubic.trace_Dm2] at h
  have hpt : ∀ U : UG d, (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U b b).re
      = (HaarCubic.Ct c U a a * HaarCubic.Ct c U b b).re :=
    fun U => (mul_re_diag U a (HaarCubic.Ct c U b b)).symm
  simp only [hpt]
  rw [HaarCubic.integral_re' (by fun_prop), h]
  have hne := HaarCubic.d2_ne hd
  have hd0 : (d : ℂ) ≠ 0 := left_ne_zero_of_mul hne
  have : ((d : ℂ) * ((0 : ℝ) : ℂ) ^ 2 - ((Rqc.PowerSums.p c 2 : ℝ) : ℂ)) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1))
      = (((-(Rqc.PowerSums.p c 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)))) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [this, Complex.ofReal_re]

/-- `g₃ = E[C̃_aa |C̃_ab|²] = p₃/((d²−1)(d+2))` for `a ≠ b` -/
theorem E_g3 (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, (HaarCubic.Ct c U a a).re * ‖HaarCubic.Ct c U a b‖ ^ 2 ∂haarU
      = Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2)) := by
  have hpt : ∀ U : UG d, (HaarCubic.Ct c U a a).re * ‖HaarCubic.Ct c U a b‖ ^ 2
      = (HaarCubic.Ct c U a a * (HaarCubic.Ct c U a b * HaarCubic.Ct c U b a)).re := by
    intro U
    rw [mul_re_diag U a, normSq_Ct U a b]
  simp only [hpt]
  rw [HaarCubic.integral_re' (by fun_prop)]
  have hm3 : (∫ U, HaarCubic.Ct c U a a * (HaarCubic.Ct c U a b * HaarCubic.Ct c U b a) ∂haarU)
      = HaarCubic.m3 c a a a b b a := by
    unfold HaarCubic.m3; congr 1; ext U; ring
  rw [hm3, HaarCubic.G_val hc0 hd hab]
  have : ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / (((d : ℂ) - 1) * (d + 1) * (d + 2))
      = (((Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))) : ℝ) : ℂ) := by
    push_cast; ring_nf
  rw [this, Complex.ofReal_re]

/-- `k₃ = E[C̃_aa C̃_bb²] = −h₃/(d−1) = −2p₃/(d(d+1)(d+2)(d−1))` for `a ≠ b` -/
theorem E_k3 (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U b b).re ^ 2 ∂haarU
      = -(2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) - 1))) := by
  have hpt : ∀ U : UG d, (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U b b).re ^ 2
      = (HaarCubic.Ct c U a a * (HaarCubic.Ct c U b b * HaarCubic.Ct c U b b)).re := by
    intro U
    rw [mul_re_diag U a, sq_re_diag U b]
  simp only [hpt]
  rw [HaarCubic.integral_re' (by fun_prop)]
  have hm3 : (∫ U, HaarCubic.Ct c U a a * (HaarCubic.Ct c U b b * HaarCubic.Ct c U b b) ∂haarU)
      = HaarCubic.m3 c a a b b b b := by
    unfold HaarCubic.m3; congr 1; ext U; ring
  rw [hm3]
  have hK : HaarCubic.m3 c a a b b b b = HaarCubic.m3 c a a a a b b := by
    rw [HaarCubic.m3_swap12, HaarCubic.m3_swap23]
    exact HaarCubic.K_eq (Ne.symm hab) hab
  rw [hK]
  obtain ⟨h0, h1, h1', h2', h2⟩ := HaarCubic.d_ne hd
  have hv := HaarCubic.rel_v hc0 hab
  have hH := HaarCubic.H_val hc0 hd a
  have hHden : (d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) ≠ 0 := mul_ne_zero (mul_ne_zero h0 h1') h2'
  rw [eq_div_iff hHden] at hH
  have hval : HaarCubic.m3 c a a a a b b
      = -(2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ)) / ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) * ((d : ℂ) - 1)) := by
    rw [eq_div_iff (mul_ne_zero hHden h1)]
    linear_combination ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2)) * hv - hH
  rw [hval]
  have : -(2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ)) / ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) * ((d : ℂ) - 1))
      = (((-(2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) - 1)))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

/-- `l₃ = E[C̃_ee |C̃_ab|²] = −2g₃/(d−2)` for `a, b, e` distinct -/
theorem E_l3 (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) :
    ∫ U, (HaarCubic.Ct c U e e).re * ‖HaarCubic.Ct c U a b‖ ^ 2 ∂haarU
      = -(2 * Rqc.PowerSums.p c 3 / (((d : ℝ) - 2) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))) := by
  have hpt : ∀ U : UG d, (HaarCubic.Ct c U e e).re * ‖HaarCubic.Ct c U a b‖ ^ 2
      = (HaarCubic.Ct c U e e * (HaarCubic.Ct c U a b * HaarCubic.Ct c U b a)).re := by
    intro U
    rw [mul_re_diag U e, normSq_Ct U a b]
  simp only [hpt]
  rw [HaarCubic.integral_re' (by fun_prop)]
  have hm3 : (∫ U, HaarCubic.Ct c U e e * (HaarCubic.Ct c U a b * HaarCubic.Ct c U b a) ∂haarU)
      = HaarCubic.m3 c e e a b b a := by
    unfold HaarCubic.m3; congr 1; ext U; ring
  rw [hm3]
  obtain ⟨h0, h1, h1', h2', h2⟩ := HaarCubic.d_ne hd
  have hvii := HaarCubic.rel_vii hc0 hab hae hbe
  have hG := HaarCubic.G_val hc0 hd hab
  have hGden : ((d : ℂ) - 1) * ((d : ℂ) + 1) * ((d : ℂ) + 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h1') h2'
  rw [eq_div_iff hGden] at hG
  have hval : HaarCubic.m3 c e e a b b a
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
    ∫ U, (HaarCubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re
        * ∑ i : Fin k, ‖Rqc.colAbove k hk (HaarCubic.Ct c U) i‖ ^ 2 ∂haarU
      = Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))
        - ((k : ℝ) - 1) * (2 * Rqc.PowerSums.p c 3 / (((d : ℝ) - 2) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))) := by
  set z : Fin d := ⟨0, by omega⟩ with hz
  set K : Fin d := ⟨k, hk⟩ with hK
  have hzK : z ≠ K := by
    intro h; have := congrArg Fin.val h; simp [hz, hK] at this; omega
  simp only [Rqc.colAbove, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => (by fun_prop : Continuous fun U : UG d =>
      (HaarCubic.Ct c U z z).re * ‖HaarCubic.Ct c U (Fin.castLE hk.le i) K‖ ^ 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  set i0 : Fin k := ⟨0, by omega⟩ with hi0
  have hcast0 : Fin.castLE hk.le i0 = z := by
    apply Fin.ext; simp [hi0, hz]
  have hA : (∫ U, (HaarCubic.Ct c U z z).re * ‖HaarCubic.Ct c U (Fin.castLE hk.le i0) K‖ ^ 2 ∂haarU)
      = Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2)) := by
    rw [hcast0]; exact E_g3 hc0 hd hzK
  have hZ : ∀ i : Fin k, i ≠ i0 →
      (∫ U, (HaarCubic.Ct c U z z).re * ‖HaarCubic.Ct c U (Fin.castLE hk.le i) K‖ ^ 2 ∂haarU)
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
    exact E_l3 hc0 hd hneK hne0 hzK.symm
  rw [← Finset.add_sum_erase _
      (fun i => ∫ U, (HaarCubic.Ct c U z z).re * ‖HaarCubic.Ct c U (Fin.castLE hk.le i) K‖ ^ 2 ∂haarU)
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

end Rate

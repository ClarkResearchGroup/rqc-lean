import ExactEntropy.Rate.OneStep2
import ExactEntropy.Rate2.Defs
import RqcLean.Spectral.PowerSums

/-!
# Rate note 2, §5: degree-three Haar moments in `Rate2` form (l. 456–466)

`C̃ = U diag(c) U†` (`HaarCubic.Ct c U`), `tr C = 0`, `a, b, e` distinct:
* wrappers of the existing values in the notation of `Rate2.Defs`: `E_h3` (`E C̃_{aa}³ = h₃`,
  `HaarCubic.E_diag_cube`), `E_k3` (`E C̃_{aa}²C̃_{bb} = k₃`, from `Rate.E_k3` with `a ↔ b`), `E_g3`
  (`Rate.E_g3`), `E_l3` (`Rate.E_l3`), `E_uw` (`E C̃_{aa}C̃_{bb} = −κ/d²`, `Rate.E_diag_mul_diag`),
  `E_offdiag` (`E|C̃_{ab}|² = ω`, `HaarCubic.E_offdiag_sq`);
* new: `E_f3` (`E Re(C̃_{ab}C̃_{be}C̃_{ea}) = f₃`, `HaarCubic.F_val`), `E_k111` (`E C̃_{aa}C̃_{bb}C̃_{ee} = k₁₁₁
  = 2h₃/((d−1)(d−2))`: insert `Σ_z C̃_{zz} = 0` into `E[C̃_{aa}C̃_{bb}·]`, l. 463), and `E_det3`
  (`E det C̃_{[3]} = k₁₁₁ + 2f₃ − 3l₃ = 2p₃/(d(d−1)(d−2))`, l. 477), with `det3` the expanded
  determinant of the leading `3 × 3` block of a Hermitian matrix;
* `abs_g3_le`, `abs_h3_le`, … : the sizes `|g₃| ≤ qκ/(d(d+2))`, `|h₃| ≤ 2qκ(d−1)/(d²(d+2))`,
  `|k₁₁₁|, |l₃|, |k₃| = O(qκ/d²)` (scalar).
-/

open MeasureTheory Matrix Rqc

noncomputable section

namespace Rate2

variable {d : ℕ} {c : Fin d → ℝ}

/-- the expanded `3 × 3` leading determinant of `C̃` (Hermitian: real diagonal, `C̃_{ji} = conj C̃_{ij}`):
`C₀₀C₁₁C₂₂ + 2Re(C₀₁C₁₂C₂₀) − C₀₀|C₁₂|² − C₁₁|C₀₂|² − C₂₂|C₀₁|²` -/
def det3 {k : ℕ} (c : Fin (k + 3) → ℝ) (U : UG (k + 3)) : ℝ :=
  let C := HaarCubic.Ct c U
  (C 0 0).re * (C 1 1).re * (C 2 2).re + 2 * (C 0 1 * C 1 2 * C 2 0).re
    - (C 0 0).re * ‖C 1 2‖ ^ 2 - (C 1 1).re * ‖C 0 2‖ ^ 2 - (C 2 2).re * ‖C 0 1‖ ^ 2

theorem E_h3 (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) (a : Fin d) :
    ∫ U, (HaarCubic.Ct c U a a).re ^ 3 ∂haarU = h3 d c :=
  HaarCubic.E_diag_cube hc0 hd a

theorem E_k3 (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, (HaarCubic.Ct c U a a).re ^ 2 * (HaarCubic.Ct c U b b).re ∂haarU = k3 d c := by
  have h := Rate.E_k3 hc0 hd hab.symm
  have hpt : ∀ U : UG d, (HaarCubic.Ct c U a a).re ^ 2 * (HaarCubic.Ct c U b b).re
      = (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U a a).re ^ 2 := fun U => by ring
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
    ∫ U, (HaarCubic.Ct c U a a).re * ‖HaarCubic.Ct c U a b‖ ^ 2 ∂haarU = g3 d c :=
  Rate.E_g3 hc0 hd hab

theorem E_l3 (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) :
    ∫ U, (HaarCubic.Ct c U e e).re * ‖HaarCubic.Ct c U a b‖ ^ 2 ∂haarU = l3 d c := by
  rw [Rate.E_l3 hc0 hd hab hae hbe]
  have hD3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : (d : ℝ) - 2 ≠ 0 := by intro h; linarith
  have hd2' : (d : ℝ) + 2 ≠ 0 := by intro h; linarith
  have hdsq : (d : ℝ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  unfold l3 g3
  field_simp

theorem E_uw (hc0 : ∑ i, c i = 0) (hd : 2 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U b b).re ∂haarU
      = -(Rqc.PowerSums.κ d c / (d : ℝ) ^ 2) := by
  rw [Rate.E_diag_mul_diag hc0 hd hab]
  unfold Rqc.PowerSums.κ
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    exact ne_of_gt this
  field_simp

theorem E_offdiag (hc0 : ∑ i, c i = 0) (hd : 2 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∫ U, ‖HaarCubic.Ct c U a b‖ ^ 2 ∂haarU = omg d c := by
  rw [HaarCubic.E_offdiag_sq hc0 hd hab]
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    exact ne_of_gt this
  unfold omg Rqc.PowerSums.κ
  field_simp

theorem E_f3 (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) :
    ∫ U, (HaarCubic.Ct c U a b * HaarCubic.Ct c U b e * HaarCubic.Ct c U e a).re ∂haarU = f3 d c := by
  rw [HaarCubic.integral_re' (by fun_prop)]
  have hm3 : (∫ U, HaarCubic.Ct c U a b * HaarCubic.Ct c U b e * HaarCubic.Ct c U e a ∂haarU)
      = HaarCubic.m3 c a b b e e a := rfl
  rw [hm3, HaarCubic.F_val hc0 hd hab hae hbe]
  have : (d : ℂ) * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / (((d : ℂ) - 2) * (d - 1) * (d + 1) * (d + 2))
      = (((f3 d c : ℝ) : ℂ)) := by
    unfold f3
    push_cast
    ring
  rw [this, Complex.ofReal_re]

/-- the "K"-pattern value `E C̃_xx² C̃_yy` (`x ≠ y`), as a complex number: `= -2p₃/(d(d+1)(d+2)(d-1))` -/
private theorem K_val (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {x y : Fin d} (hxy : x ≠ y) :
    HaarCubic.m3 c x x x x y y
      = -(2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ)) / ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) * ((d : ℂ) - 1)) := by
  obtain ⟨h0, h1, h1', h2', h2⟩ := HaarCubic.d_ne hd
  have hv := HaarCubic.rel_v hc0 hxy
  have hH := HaarCubic.H_val hc0 hd x
  have hHden : (d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) ≠ 0 := mul_ne_zero (mul_ne_zero h0 h1') h2'
  rw [eq_div_iff hHden] at hH
  rw [eq_div_iff (mul_ne_zero hHden h1)]
  linear_combination ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2)) * hv - hH

/-- the new moment (l. 463): `k₁₁₁ = −2k₃/(d−2) = 2h₃/((d−1)(d−2))` -/
theorem E_k111 (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) :
    ∫ U, (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U e e).re ∂haarU
      = k111 d c := by
  -- pointwise: the triple product of diagonal entries is real
  have hpt : ∀ U : UG d, (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U b b).re
      * (HaarCubic.Ct c U e e).re
      = (HaarCubic.Ct c U a a * HaarCubic.Ct c U b b * HaarCubic.Ct c U e e).re := by
    intro U
    rw [← HaarCubic.Ct_diag_real U a, ← HaarCubic.Ct_diag_real U b, ← HaarCubic.Ct_diag_real U e]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [hpt]
  rw [HaarCubic.integral_re' (by fun_prop)]
  have hm3 : (∫ U, HaarCubic.Ct c U a a * HaarCubic.Ct c U b b * HaarCubic.Ct c U e e ∂haarU)
      = HaarCubic.m3 c a a b b e e := rfl
  rw [hm3]
  -- exchangeability: for z ∉ {a, b}, m3 c a a b b z z = m3 c a a b b e e
  have hZ : ∀ z : Fin d, z ≠ a → z ≠ b → HaarCubic.m3 c a a b b z z = HaarCubic.m3 c a a b b e e := by
    intro z hza hzb
    have hperm := HaarCubic.m3_perm c (Equiv.swap z e) a a b b z z
    rw [Equiv.swap_apply_of_ne_of_ne hza.symm hae,
      Equiv.swap_apply_of_ne_of_ne hzb.symm hbe, Equiv.swap_apply_left] at hperm
    exact hperm.symm
  -- the sum over z of E[C̃_aa C̃_bb C̃_zz] vanishes since tr C̃ = 0
  have hs : ∑ z, HaarCubic.m3 c a a b b z z = 0 := by
    unfold HaarCubic.m3
    rw [← integral_finsetSum _ (fun z _ => HaarCubic.intg (by fun_prop))]
    have hzero : ∀ U : UG d,
        ∑ z, HaarCubic.Ct c U a a * HaarCubic.Ct c U b b * HaarCubic.Ct c U z z = 0 := by
      intro U
      rw [← Finset.mul_sum, HaarCubic.trace_Ct c U hc0, mul_zero]
    simp [hzero]
  rw [HaarCubic.sum_split2 hab (fun z => HaarCubic.m3 c a a b b z z)
      (HaarCubic.m3 c a a b b a a) (HaarCubic.m3 c a a b b b b) (HaarCubic.m3 c a a b b e e)
      rfl rfl hZ] at hs
  have hA_eq : HaarCubic.m3 c a a b b a a = HaarCubic.m3 c a a a a b b :=
    HaarCubic.m3_swap23 c a a b b a a
  have hB_eq : HaarCubic.m3 c a a b b b b = HaarCubic.m3 c b b b b a a :=
    (HaarCubic.m3_swap12 c a a b b b b).trans (HaarCubic.m3_swap23 c b b a a b b)
  obtain ⟨h0, h1, h1', h2', h2⟩ := HaarCubic.d_ne hd
  have hDden : (d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) * ((d : ℂ) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1') h2') h1
  have hAval : HaarCubic.m3 c a a b b a a * ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) * ((d : ℂ) - 1))
      = -(2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ)) := by
    rw [hA_eq, K_val hc0 hd hab, div_mul_cancel₀ _ hDden]
  have hBval : HaarCubic.m3 c a a b b b b * ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) * ((d : ℂ) - 1))
      = -(2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ)) := by
    rw [hB_eq, K_val hc0 hd hab.symm, div_mul_cancel₀ _ hDden]
  have hs3 : (HaarCubic.m3 c a a b b a a + HaarCubic.m3 c a a b b b b
      + ((d : ℂ) - 2) * HaarCubic.m3 c a a b b e e)
      * ((d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 2) * ((d : ℂ) - 1)) = 0 := by
    rw [hs]; ring
  rw [add_mul, add_mul, hAval, hBval] at hs3
  have hd2 : (d : ℂ) - 2 ≠ 0 := h2
  have hval : HaarCubic.m3 c a a b b e e = (((k111 d c : ℝ) : ℂ)) := by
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
  have hA : Integrable (fun U : UG (k + 3) => (HaarCubic.Ct c U 0 0).re
      * (HaarCubic.Ct c U 1 1).re * (HaarCubic.Ct c U 2 2).re) haarU := hint _ (by fun_prop)
  have hB : Integrable (fun U : UG (k + 3) =>
      2 * (HaarCubic.Ct c U 0 1 * HaarCubic.Ct c U 1 2 * HaarCubic.Ct c U 2 0).re) haarU :=
    hint _ (by fun_prop)
  have hC : Integrable (fun U : UG (k + 3) =>
      (HaarCubic.Ct c U 0 0).re * ‖HaarCubic.Ct c U 1 2‖ ^ 2) haarU := hint _ (by fun_prop)
  have hD : Integrable (fun U : UG (k + 3) =>
      (HaarCubic.Ct c U 1 1).re * ‖HaarCubic.Ct c U 0 2‖ ^ 2) haarU := hint _ (by fun_prop)
  have hE : Integrable (fun U : UG (k + 3) =>
      (HaarCubic.Ct c U 2 2).re * ‖HaarCubic.Ct c U 0 1‖ ^ 2) haarU := hint _ (by fun_prop)
  have hAB : Integrable (fun U : UG (k + 3) => (HaarCubic.Ct c U 0 0).re
      * (HaarCubic.Ct c U 1 1).re * (HaarCubic.Ct c U 2 2).re
      + 2 * (HaarCubic.Ct c U 0 1 * HaarCubic.Ct c U 1 2 * HaarCubic.Ct c U 2 0).re) haarU :=
    hint _ (by fun_prop)
  have hABC : Integrable (fun U : UG (k + 3) => (HaarCubic.Ct c U 0 0).re
      * (HaarCubic.Ct c U 1 1).re * (HaarCubic.Ct c U 2 2).re
      + 2 * (HaarCubic.Ct c U 0 1 * HaarCubic.Ct c U 1 2 * HaarCubic.Ct c U 2 0).re
      - (HaarCubic.Ct c U 0 0).re * ‖HaarCubic.Ct c U 1 2‖ ^ 2) haarU := hint _ (by fun_prop)
  have hABCD : Integrable (fun U : UG (k + 3) => (HaarCubic.Ct c U 0 0).re
      * (HaarCubic.Ct c U 1 1).re * (HaarCubic.Ct c U 2 2).re
      + 2 * (HaarCubic.Ct c U 0 1 * HaarCubic.Ct c U 1 2 * HaarCubic.Ct c U 2 0).re
      - (HaarCubic.Ct c U 0 0).re * ‖HaarCubic.Ct c U 1 2‖ ^ 2
      - (HaarCubic.Ct c U 1 1).re * ‖HaarCubic.Ct c U 0 2‖ ^ 2) haarU := hint _ (by fun_prop)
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

/-! ## Sizes (l. 465–466; used in Lemmas 5.1–5.3 and §6) -/

/-- `|g₃| ≤ qκ/(d(d+2))`, `|h₃| ≤ 2qκ(d−1)/(d²(d+2))`, `|k₃| ≤ 2qκ/(d²(d+2))`,
`|l₃| ≤ 2qκ/(d(d+2)(d−2))`, `|k₁₁₁| ≤ 4qκ/(d²(d+2)(d−2))` (`d ≥ 3`, `p₂ > 0`; `κ = dp₂/(d²−1)`) -/
theorem abs_deg3_le (hd : 3 ≤ d) (hp2 : 0 < Rqc.PowerSums.p c 2) :
    |g3 d c| ≤ qq c * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2))
      ∧ |h3 d c| ≤ 2 * qq c * Rqc.PowerSums.κ d c * ((d : ℝ) - 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))
      ∧ |k3 d c| ≤ 2 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))
      ∧ |l3 d c| ≤ 2 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) - 2))
      ∧ |k111 d c| ≤ 4 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) ^ 2 * ((d : ℝ) + 2) * ((d : ℝ) - 2)) := by
  have hD3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hDpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hD1pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hD1'pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hD2pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hD2'pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hDsqpos : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hκ : Rqc.PowerSums.κ d c = (d : ℝ) * Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1) := rfl
  have hp2ne : (Rqc.PowerSums.p c 2) ≠ 0 := ne_of_gt hp2
  have hDne : (d : ℝ) ≠ 0 := ne_of_gt hDpos
  have hD1ne : (d : ℝ) - 1 ≠ 0 := ne_of_gt hD1pos
  have hD1'ne : (d : ℝ) + 1 ≠ 0 := ne_of_gt hD1'pos
  have hD2ne : (d : ℝ) + 2 ≠ 0 := ne_of_gt hD2pos
  have hD2'ne : (d : ℝ) - 2 ≠ 0 := ne_of_gt hD2'pos
  have hDsqne : (d : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hDsqpos
  have heqG : qq c * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2))
      = |Rqc.PowerSums.p c 3| / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2)) := by
    unfold qq; rw [hκ]; field_simp
  have heqH : 2 * qq c * Rqc.PowerSums.κ d c * ((d : ℝ) - 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))
      = 2 * |Rqc.PowerSums.p c 3| / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
    unfold qq; rw [hκ]; field_simp; ring
  have heqK : 2 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))
      = 2 * |Rqc.PowerSums.p c 3| / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) - 1)) := by
    unfold qq; rw [hκ]; field_simp; ring
  have heqL : 2 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) - 2))
      = 2 * |Rqc.PowerSums.p c 3| / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2) * ((d : ℝ) - 2)) := by
    unfold qq; rw [hκ]; field_simp
  have heqK111 : 4 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) ^ 2 * ((d : ℝ) + 2) * ((d : ℝ) - 2))
      = 4 * |Rqc.PowerSums.p c 3|
        / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) - 1) * ((d : ℝ) - 2)) := by
    unfold qq; rw [hκ]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold g3
    rw [abs_div, abs_of_pos (by nlinarith : (0:ℝ) < ((d:ℝ)^2-1)*((d:ℝ)+2)), heqG]
  · unfold h3
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by nlinarith : (0:ℝ) < (d:ℝ)*((d:ℝ)+1)*((d:ℝ)+2)), heqH]
  · unfold k3 h3
    rw [abs_neg, abs_div, abs_of_pos hD1pos, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by nlinarith : (0:ℝ) < (d:ℝ)*((d:ℝ)+1)*((d:ℝ)+2)), heqK, div_div]
  · unfold l3 g3
    rw [abs_neg, abs_div, abs_of_pos hD2'pos, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2), abs_div,
      abs_of_pos (by nlinarith : (0:ℝ) < ((d:ℝ)^2-1)*((d:ℝ)+2)), heqL, ← mul_div_assoc, div_div]
  · unfold k111 h3
    rw [abs_div, abs_of_pos (by nlinarith : (0:ℝ) < ((d:ℝ)-1)*((d:ℝ)-2)),
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_div, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by nlinarith : (0:ℝ) < (d:ℝ)*((d:ℝ)+1)*((d:ℝ)+2)), heqK111,
      ← mul_div_assoc, div_div]
    exact le_of_eq (by ring)

end Rate2

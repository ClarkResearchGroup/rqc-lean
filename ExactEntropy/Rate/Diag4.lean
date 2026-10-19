import ExactEntropy.HaarCubic
import ExactEntropy.Rate.Defs

/-!
# Rate note §7: fourth moment of a Haar diagonal functional (`lem:diag4`)

`C̃ = U diag(c) U†` (`HaarCubic.Ct`), `Σ c = 0`, `K ∈ ℝ^d` with `Σ K = 0`, `P₂ = Σ K²`, `P₄ = Σ K⁴`,
`ξ = Σ_i K_i C̃_ii`. Then `E ξ⁴ ≤ c_b h₄ P₂²` with `h₄ = E C̃₁₁⁴` and `c_b = 3(d²−3d+3)/((d−2)(d−3))`.

Deviation from the note: `diag4` is stated with `h₄ := E C̃₁₁⁴` (the integral); its value
`(3p₂²+6p₄)/(d(d+1)(d+2)(d+3))` is `Rate.m4diag_eq` (`Rate/Sphere4.lean`) and its size `Rate.h4_bounds`.

Structure (all by invariance, as `HaarCubic` does in degree three):
* `dm4 c i j k l = E[C̃_ii C̃_jj C̃_kk C̃_ll]`; exchangeability `dm4_perm` (`HaarCubic.cj_perm_apply`,
  `HaarCubic.E_inv`); the five pattern values `h₄, k₃₁, k₂₂, k₂₁₁, k₁₁₁₁` (`iiii, iiij, iijj, iijk, ijkl`);
* trace relations (`E[C̃₁₁³ tr C̃] = E[C̃₁₁²C̃₂₂ tr C̃] = E[C̃₁₁C̃₂₂C̃₃₃ tr C̃] = 0`):
  `h₄ + (d−1)k₃₁ = 0`, `k₃₁ + k₂₂ + (d−2)k₂₁₁ = 0`, `3k₂₁₁ + (d−3)k₁₁₁₁ = 0`;
* `k22_le_h4`: `0 ≤ k₂₂ ≤ h₄` (Cauchy–Schwarz + exchangeability);
* `diag4_expand`: `E ξ⁴ = P₄(h₄ − 4k₃₁ − 3k₂₂ + 12k₂₁₁ − 6k₁₁₁₁) + P₂²(3k₂₂ − 6k₂₁₁ + 3k₁₁₁₁)`;
* `diag4_scalar`: the elimination and the affine-in-`k₂₂` endpoint argument (pure real algebra);
* `diag4`, `cb_le`.

Note that `dm4 c i j k l`, unlike the degree-three `HaarCubic.m3`, is a product of four *commuting*
real numbers, so it is trivially symmetric under any reordering of `i,j,k,l`; only the dependence
on the *values* of the indices needs Haar invariance (`dm4_perm`).
-/

open MeasureTheory HaarTwirl

noncomputable section

namespace Rate

variable {d : ℕ} {c : Fin d → ℝ}

/-- `E[C̃_ii C̃_jj C̃_kk C̃_ll]` -/
def dm4 (c : Fin d → ℝ) (i j k l : Fin d) : ℝ :=
  ∫ U, (HaarCubic.Ct c U i i).re * (HaarCubic.Ct c U j j).re * (HaarCubic.Ct c U k k).re
    * (HaarCubic.Ct c U l l).re ∂haarU

/-! ### Basic integrability -/

private theorem intgR {f : UG d → ℝ} (hf : Continuous f) : Integrable f (haarU (d := d)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- exchangeability of the diagonal of `C̃` (conjugation by permutation matrices) -/
theorem dm4_perm (σ : Equiv.Perm (Fin d)) (i j k l : Fin d) :
    dm4 c (σ i) (σ j) (σ k) (σ l) = dm4 c i j k l := by
  have key := integral_mul_left_eq_self (μ := haarU (d := d))
    (fun U : UG d => (HaarCubic.Ct c U i i).re * (HaarCubic.Ct c U j j).re
      * (HaarCubic.Ct c U k k).re * (HaarCubic.Ct c U l l).re) (permU σ)
  simp only [HaarCubic.Ct_mul, HaarCubic.cj_perm_apply] at key
  exact key

/-! ### Pattern-value lemmas (analogues of `HaarCubic.K_eq`, `G_eq`, `H_eq`, `L_eq`) -/

section quad

private theorem exists_perm_quad {a b e f a' b' e' f' : Fin d}
    (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f) (hbe : b ≠ e) (hbf : b ≠ f) (hef : e ≠ f)
    (hab' : a' ≠ b') (hae' : a' ≠ e') (haf' : a' ≠ f') (hbe' : b' ≠ e') (hbf' : b' ≠ f')
    (hef' : e' ≠ f') :
    ∃ σ : Equiv.Perm (Fin d), σ a = a' ∧ σ b = b' ∧ σ e = e' ∧ σ f = f' := by
  obtain ⟨σ0, h1, h2, h3⟩ := HaarCubic.exists_perm_triple hab hae hbe hab' hae' hbe'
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
private theorem dm4_h4_val (x x' : Fin d) : dm4 c x x x x = dm4 c x' x' x' x' := by
  have := dm4_perm (c := c) (Equiv.swap x x') x x x x
  rw [Equiv.swap_apply_left] at this
  exact this.symm

/-- the value at pattern `iiij` (`k₃₁`) -/
private theorem dm4_k31_val {x y x' y' : Fin d} (h : x ≠ y) (h' : x' ≠ y') :
    dm4 c x x x y = dm4 c x' x' x' y' := by
  obtain ⟨σ, h1, h2⟩ := exists_perm_pair h h'
  have := dm4_perm (c := c) σ x x x y
  rw [h1, h2] at this; exact this.symm

/-- the value at pattern `iijj` (`k₂₂`) -/
private theorem dm4_k22_val {x y x' y' : Fin d} (h : x ≠ y) (h' : x' ≠ y') :
    dm4 c x x y y = dm4 c x' x' y' y' := by
  obtain ⟨σ, h1, h2⟩ := exists_perm_pair h h'
  have := dm4_perm (c := c) σ x x y y
  rw [h1, h2] at this; exact this.symm

/-- the value at pattern `iijk` (`k₂₁₁`) -/
private theorem dm4_k211_val {a b e a' b' e' : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hab' : a' ≠ b') (hae' : a' ≠ e') (hbe' : b' ≠ e') :
    dm4 c a a b e = dm4 c a' a' b' e' := by
  obtain ⟨σ, h1, h2, h3⟩ := HaarCubic.exists_perm_triple hab hae hbe hab' hae' hbe'
  have := dm4_perm (c := c) σ a a b e
  rw [h1, h2, h3] at this; exact this.symm

/-- the value at pattern `ijkl` (`k₁₁₁₁`) -/
private theorem dm4_k1111_val {a b e f a' b' e' f' : Fin d}
    (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f) (hbe : b ≠ e) (hbf : b ≠ f) (hef : e ≠ f)
    (hab' : a' ≠ b') (hae' : a' ≠ e') (haf' : a' ≠ f') (hbe' : b' ≠ e') (hbf' : b' ≠ f')
    (hef' : e' ≠ f') :
    dm4 c a b e f = dm4 c a' b' e' f' := by
  obtain ⟨σ, h1, h2, h3, h4⟩ :=
    exists_perm_quad hab hae haf hbe hbf hef hab' hae' haf' hbe' hbf' hef'
  have := dm4_perm (c := c) σ a b e f
  rw [h1, h2, h3, h4] at this; exact this.symm

/-! ### Splitting sums over `Fin d` (real analogues of `HaarCubic.sum_split1/2`) -/

section split

private theorem rsplit1 (x : Fin d) (F : Fin d → ℝ) (A Z : ℝ)
    (hA : F x = A) (hZ : ∀ z, z ≠ x → F z = Z) : ∑ z, F z = A + ((d : ℝ) - 1) * Z := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hA,
    Finset.sum_congr rfl fun z hz => hZ z (Finset.ne_of_mem_erase hz), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact x.elim0)
  push_cast [this]; ring

private theorem rsplit2 {x y : Fin d} (hxy : x ≠ y) (F : Fin d → ℝ) (A B Z : ℝ)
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

private theorem rsplit3 {x y z : Fin d} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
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

private theorem wsplit1 (x : Fin d) (K F : Fin d → ℝ) (hK : ∑ i, K i = 0)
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

private theorem wsplit2 {x y : Fin d} (hxy : x ≠ y) (K F : Fin d → ℝ) (hK : ∑ i, K i = 0)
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

private theorem wsplit3 {x y z : Fin d} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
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
        = ∫ U, ∑ z, (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re
            * (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U z z).re ∂haarU := by
      unfold dm4
      exact (integral_finsetSum _ (fun z _ => intgR (by fun_prop))).symm
    rw [heq]
    have hpt : ∀ U : UG d, (∑ z, (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re
        * (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U z z).re) = 0 := by
      intro U
      have hz0 : ∑ z : Fin d, (HaarCubic.Ct c U z z).re = 0 := by
        rw [← Complex.re_sum, HaarCubic.trace_Ct c U hc0]; simp
      rw [← Finset.mul_sum, hz0, mul_zero]
    simp [hpt]
  rw [rsplit1 a (fun z => dm4 c a a a z) (dm4 c a a a a) (dm4 c a a a b) rfl
    (fun z hz => dm4_k31_val hz.symm hab)] at hs
  linarith

/-- `k₃₁ + k₂₂ + (d−2) k₂₁₁ = 0` -/
theorem dm4_rel2 (hc0 : ∑ i, c i = 0) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    dm4 c a a a b + dm4 c a a b b + ((d : ℝ) - 2) * dm4 c a a b e = 0 := by
  have hs : ∑ z, dm4 c a a b z = 0 := by
    have heq : (∑ z, dm4 c a a b z)
        = ∫ U, ∑ z, (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re
            * (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U z z).re ∂haarU := by
      unfold dm4
      exact (integral_finsetSum _ (fun z _ => intgR (by fun_prop))).symm
    rw [heq]
    have hpt : ∀ U : UG d, (∑ z, (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re
        * (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U z z).re) = 0 := by
      intro U
      have hz0 : ∑ z : Fin d, (HaarCubic.Ct c U z z).re = 0 := by
        rw [← Complex.re_sum, HaarCubic.trace_Ct c U hc0]; simp
      rw [← Finset.mul_sum, hz0, mul_zero]
    simp [hpt]
  rw [rsplit2 hab (fun z => dm4 c a a b z) (dm4 c a a a b) (dm4 c a a b b) (dm4 c a a b e)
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
        = ∫ U, ∑ z, (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U b b).re
            * (HaarCubic.Ct c U e e).re * (HaarCubic.Ct c U z z).re ∂haarU := by
      unfold dm4
      exact (integral_finsetSum _ (fun z _ => intgR (by fun_prop))).symm
    rw [heq]
    have hpt : ∀ U : UG d, (∑ z, (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U b b).re
        * (HaarCubic.Ct c U e e).re * (HaarCubic.Ct c U z z).re) = 0 := by
      intro U
      have hz0 : ∑ z : Fin d, (HaarCubic.Ct c U z z).re = 0 := by
        rw [← Complex.re_sum, HaarCubic.trace_Ct c U hc0]; simp
      rw [← Finset.mul_sum, hz0, mul_zero]
    simp [hpt]
  rw [rsplit3 hab hae hbe (fun z => dm4 c a b e z) (dm4 c a a b e) (dm4 c a a b e)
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
    nlinarith [sq_nonneg ((HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U b b).re)]
  refine ⟨hnn, ?_⟩
  have hi1 : Integrable (fun U : UG d => (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re
      * (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re) haarU := intgR (by fun_prop)
  have hi2 : Integrable (fun U : UG d => (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U b b).re
      * (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U b b).re) haarU := intgR (by fun_prop)
  have hle : (fun U : UG d => 2 * ((HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re
        * (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U b b).re))
      ≤ fun U : UG d =>
        (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re
            * (HaarCubic.Ct c U a a).re
          + (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U b b).re
            * (HaarCubic.Ct c U b b).re := fun U => by
    nlinarith [sq_nonneg ((HaarCubic.Ct c U a a).re ^ 2 - (HaarCubic.Ct c U b b).re ^ 2)]
  have h1 : Integrable (fun U : UG d => 2 * ((HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re
      * (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U b b).re)) haarU :=
    (intgR (by fun_prop)).const_mul 2
  have h2 : Integrable (fun U : UG d =>
      (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re
          * (HaarCubic.Ct c U a a).re
        + (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U b b).re
          * (HaarCubic.Ct c U b b).re) haarU := hi1.add hi2
  have hmono := integral_mono h1 h2 hle
  have hfint : ∫ U, 2 * ((HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re
      * (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U b b).re) ∂haarU = 2 * dm4 c a a b b := by
    rw [integral_const_mul]; rfl
  have hgint : ∫ U, ((HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re
        * (HaarCubic.Ct c U a a).re * (HaarCubic.Ct c U a a).re
      + (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U b b).re * (HaarCubic.Ct c U b b).re
        * (HaarCubic.Ct c U b b).re) ∂haarU = dm4 c a a a a + dm4 c b b b b := by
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
    ∫ U, (∑ i, K i * (HaarCubic.Ct c U i i).re) ^ 4 ∂haarU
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
  have hpt : ∀ U : UG d, (∑ i, K i * (HaarCubic.Ct c U i i).re) ^ 4
      = ∑ i, ∑ j, ∑ k, ∑ l, K i * K j * K k * K l *
          ((HaarCubic.Ct c U i i).re * (HaarCubic.Ct c U j j).re * (HaarCubic.Ct c U k k).re
            * (HaarCubic.Ct c U l l).re) := by
    intro U
    simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hint : ∫ U, (∑ i, K i * (HaarCubic.Ct c U i i).re) ^ 4 ∂haarU
      = ∑ i, ∑ j, ∑ k, ∑ l, K i * K j * K k * K l * dm4 c i j k l := by
    simp only [hpt]
    rw [integral_finsetSum _ (fun i _ => intgR (by fun_prop))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => intgR (by fun_prop))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun k _ => intgR (by fun_prop))]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold dm4
    rw [integral_finsetSum _ (fun l _ => intgR (by fun_prop))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul]
  rw [hint]
  -- Step 2: the innermost (weighted) sum, by pattern of the fixed first three indices
  have hφ3AAA : ∀ x : Fin d, ∑ l, K l * dm4 c x x x l = K x * (H4 - K31) := by
    intro x
    have hVX : dm4 c x x x x = H4 := dm4_h4_val x a
    have hOFF : ∀ l, l ≠ x → dm4 c x x x l = K31 := fun l hl => dm4_k31_val hl.symm hab
    have := wsplit1 x K (fun l => dm4 c x x x l) hK (dm4 c x x x x) K31 rfl hOFF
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
    exact wsplit2 hxy K (fun l => dm4 c x x y l) hK K31 K22 K211 hVX hVY hOFF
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
    have hsum := wsplit3 hxy hxz hyz K (fun l => dm4 c x y z l) hK K211 K211 K211 K1111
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
    ∫ U, (∑ i, K i * (HaarCubic.Ct c U i i).re) ^ 4 ∂haarU
      ≤ cb d * (∫ U, (HaarCubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re ^ 4 ∂haarU)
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
  have h00 : dm4 c a a a a = ∫ U, (HaarCubic.Ct c U a a).re ^ 4 ∂haarU := by
    unfold dm4
    congr 1; funext U; ring
  rw [h00] at hscalar ⊢
  linarith [hscalar]

/-- `0 ≤ c_b ≤ 3.4781` for `d ≥ 16` (`c_b` is decreasing, `c_b(16) = 633/182 = 3.47802…`).
Paper slip: the note states `c_b ≤ 3.478`, which fails at `d = 16` by `2·10⁻⁵`; its only use,
`√2 · 9 c_b · 3.387 ≤ 150`, still holds (`149.94`). -/
theorem cb_le (d : ℝ) (hd : 16 ≤ d) : 0 ≤ cb d ∧ cb d ≤ 3.4781 := by
  have hd2 : (0:ℝ) < d - 2 := by linarith
  have hd3 : (0:ℝ) < d - 3 := by linarith
  have hden : (0:ℝ) < (d - 2) * (d - 3) := mul_pos hd2 hd3
  unfold cb
  constructor
  · apply div_nonneg
    · nlinarith [sq_nonneg (d - 3/2)]
    · linarith
  · rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg (d - 16), hd]

end Rate

import ExactEntropy.Rate2.HaarMoments3
import RqcLean.Matrix.Pivot
import RqcLean.Spectral.PowerSums
import RqcLean.Haar.DiagMoments
import RqcLean.Haar.Twirl3

/-!
# Rate note 2, Lemma 5.2 (`lem:bulk`, l. 495–501): the Haar/pivot form of the bulk expansions

Helper file for `Rate2/OneStep3.lean` (`bulk2`, `bulk11`). Everything is stated for a general
`c : Fin d → ℝ` with `Σ c = 0`, `ε < 1`, `C̃ = Rqc.Cubic.Ct c U`, the 0-indexed pivot
`π = Rate.piv c k` (`k` = the note's `m − 1`), `u = C̃₀₀`, `w = C̃₁₁`, `a = C̃_kk`,
`B = |b_k|² = Σ_{i<k} |C̃_ik|²`, `x = π − 1`:

* `bulk_E_diag_colAbove`: `E[C̃_jj B] = g₃ + (k−1) l₃` for `j < k` (generalises `Rqc.DiagMoments.E_u_colAbove`);
* `bulk_pt`: `|x − a + B| ≤ ε/(1−ε) · B`, `|x − a| ≤ B/(1−ε)` (`CChannel.pivA_pivot_identity`);
* `bulk2_core`: `|E[(1+u)²π] − Eπ − κ(d−3)/d²| ≤ 2|g₃| + |k₃| + 3ε'ωk`;
* `bulk11_core`: `|E[((1+u)(1+w) − |C̃₀₁|²)π] − Eπ + κ(d+3)/d²| ≤ 2|g₃| + |k₁₁₁| + |l₃| + 3ε'ωk`.
-/

open Rqc.DiagMoments (E_g3 E_k111 E_k3 E_l3 E_offdiag E_uw g3 k111 k3 l3 omg)
open MeasureTheory Matrix Rqc Real

noncomputable section

namespace Rate2

variable {d : ℕ}

private theorem bk_int {f : UG d → ℝ} (hf : Continuous f) : Integrable f haarU :=
  CChannel.pivR_integrable_of_continuous hf

/-- `U ↦ π_k(I + C̃)` is continuous (copy of the private `Rate.os2_continuous_piv`) -/
private theorem bk_continuous_piv (c : Fin d → ℝ) (hε : Rqc.PowerSums.ε c < 1) (m : ℕ) (hm : m < d) :
    Continuous (Rate.piv c m hm) := by
  have := CChannel.pivA_continuous_schurPivot c (Rqc.PowerSums.abs_le_eps c) hε m hm
  simp only [CChannel.pivA_cj_one_add] at this
  exact this

/-- `E[C̃_jj |b_k|²] = g₃ + (k−1) l₃` for `j < k < d` -/
theorem bulk_E_diag_colAbove {c : Fin d → ℝ} (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) (k : ℕ)
    (hk : k < d) (j : ℕ) (hj : j < k) :
    ∫ U, (Rqc.Cubic.Ct c U ⟨j, by omega⟩ ⟨j, by omega⟩).re
        * ∑ i : Fin k, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2 ∂haarU
      = g3 d c + ((k : ℝ) - 1) * l3 d c := by
  set z : Fin d := ⟨j, by omega⟩ with hz
  set K : Fin d := ⟨k, hk⟩ with hK
  have hzK : z ≠ K := by
    intro h; have := congrArg Fin.val h; simp [hz, hK] at this; omega
  simp only [Rqc.colAbove, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => bk_int (by fun_prop))]
  set i0 : Fin k := ⟨j, hj⟩ with hi0
  have hcast0 : Fin.castLE hk.le i0 = z := by
    apply Fin.ext; simp [hi0, hz]
  have hA : (∫ U, (Rqc.Cubic.Ct c U z z).re * ‖Rqc.Cubic.Ct c U (Fin.castLE hk.le i0) K‖ ^ 2 ∂haarU)
      = g3 d c := by
    rw [hcast0]; exact E_g3 hc0 hd hzK
  have hZ : ∀ i : Fin k, i ≠ i0 →
      (∫ U, (Rqc.Cubic.Ct c U z z).re * ‖Rqc.Cubic.Ct c U (Fin.castLE hk.le i) K‖ ^ 2 ∂haarU)
        = l3 d c := by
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
      (fun i => ∫ U, (Rqc.Cubic.Ct c U z z).re * ‖Rqc.Cubic.Ct c U (Fin.castLE hk.le i) K‖ ^ 2 ∂haarU)
      (Finset.mem_univ i0),
    hA, Finset.sum_congr rfl (fun i hi => hZ i (Finset.ne_of_mem_erase hi)),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  rw [hcast]

/-- `|g₃ + (k−1) l₃| ≤ |g₃|` for `1 ≤ k ≤ d − 1` -/
theorem bulk_abs_g3_l3 (c : Fin d → ℝ) (hd : 3 ≤ d) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d) :
    |g3 d c + ((k : ℝ) - 1) * l3 d c| ≤ |g3 d c| := by
  have hD3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk' : (k : ℝ) + 1 ≤ d := by exact_mod_cast hk
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have e : g3 d c + ((k : ℝ) - 1) * l3 d c = g3 d c * (1 - 2 * ((k : ℝ) - 1) / ((d : ℝ) - 2)) := by
    unfold l3; field_simp; ring
  have hfac : |1 - 2 * ((k : ℝ) - 1) / ((d : ℝ) - 2)| ≤ 1 := by
    rw [abs_le]; constructor
    · have : 2 * ((k : ℝ) - 1) / ((d : ℝ) - 2) ≤ 2 := by
        rw [div_le_iff₀ hd2]; linarith
      linarith
    · have : 0 ≤ 2 * ((k : ℝ) - 1) / ((d : ℝ) - 2) := div_nonneg (by linarith) hd2.le
      linarith
  rw [e, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hfac

/-- pointwise Schur-complement bounds: with `x = π_k − 1`, `a = C̃_kk`, `B = |b_k|²`,
`|x − a + B| ≤ ε/(1−ε) B` and `|x − a| ≤ B/(1−ε)` -/
theorem bulk_pt (c : Fin d → ℝ) (hε : Rqc.PowerSums.ε c < 1) (k : ℕ) (hk : k < d) (U : UG d) :
    |Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U ⟨k, hk⟩ ⟨k, hk⟩).re
        + ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2|
      ≤ Rqc.PowerSums.ε c / (1 - Rqc.PowerSums.ε c) * ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2
    ∧ |Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U ⟨k, hk⟩ ⟨k, hk⟩).re|
      ≤ (∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2) / (1 - Rqc.PowerSums.ε c) := by
  have hεc := Rqc.PowerSums.abs_le_eps c
  have hε0 := Rqc.PowerSums.eps_nonneg c
  set e := Rqc.PowerSums.ε c with he
  have hid := CChannel.pivA_pivot_identity U c hεc hε k hk
  obtain ⟨hR0, hR1⟩ := CChannel.pivA_R_bounds U c hεc hε k hk
  have hQ := abs_le.1 (CChannel.pivA_topLeft_quad_re_le U c k hk.le hεc
    (Rqc.colAbove k hk (CChannel.pivCt U c)))
  have hB0 : 0 ≤ ∑ i, ‖Rqc.colAbove k hk (CChannel.pivCt U c) i‖ ^ 2 :=
    Rqc.pivA_normSq_nonneg _
  change |Rate.piv c k hk U - 1 - (CChannel.pivCt U c ⟨k, hk⟩ ⟨k, hk⟩).re
        + ∑ i, ‖Rqc.colAbove k hk (CChannel.pivCt U c) i‖ ^ 2| ≤ _ ∧
      |Rate.piv c k hk U - 1 - (CChannel.pivCt U c ⟨k, hk⟩ ⟨k, hk⟩).re| ≤ _
  set B := ∑ i, ‖Rqc.colAbove k hk (CChannel.pivCt U c) i‖ ^ 2 with hB
  set Q := (star (Rqc.colAbove k hk (CChannel.pivCt U c)) ⬝ᵥ
    Rqc.topLeft k hk.le (CChannel.pivCt U c) *ᵥ Rqc.colAbove k hk (CChannel.pivCt U c)).re
  set R := (star (Rqc.colAbove k hk (CChannel.pivCt U c)) ⬝ᵥ
    (Rqc.topLeft k hk.le (CChannel.pivCt U c) * Rqc.topLeft k hk.le (CChannel.pivCt U c) *
      (1 + Rqc.topLeft k hk.le (CChannel.pivCt U c))⁻¹) *ᵥ
      Rqc.colAbove k hk (CChannel.pivCt U c)).re
  have hid' : Rate.piv c k hk U - 1 = (CChannel.pivCt U c ⟨k, hk⟩ ⟨k, hk⟩).re - B + Q - R := hid
  rw [hid']
  have h1e : 0 < 1 - e := by linarith
  have hK : e ^ 2 / (1 - e) * B = e * B * (e / (1 - e)) := by field_simp
  have hKe : e / (1 - e) * B = e * B + e ^ 2 / (1 - e) * B := by field_simp; ring
  have hK1 : B / (1 - e) = B + e * B + e ^ 2 / (1 - e) * B := by field_simp; ring
  constructor
  · rw [show (CChannel.pivCt U c ⟨k, hk⟩ ⟨k, hk⟩).re - B + Q - R - (CChannel.pivCt U c ⟨k, hk⟩ ⟨k, hk⟩).re
        + B = Q - R by ring, hKe, abs_le]
    constructor <;> linarith
  · rw [show (CChannel.pivCt U c ⟨k, hk⟩ ⟨k, hk⟩).re - B + Q - R - (CChannel.pivCt U c ⟨k, hk⟩ ⟨k, hk⟩).re
        = -B + Q - R by ring, hK1, abs_le]
    constructor <;> linarith

/-- the two integrated remainders: for continuous `f` with `|f| ≤ ε`, `|E[f(x − a + B)]| ≤ ε'κk/d`;
for `|f| ≤ ε²`, `|E[f(x − a)]| ≤ ε'κk/d` -/
theorem bulk_rem {c : Fin d → ℝ} (hc0 : ∑ i, c i = 0) (hε : Rqc.PowerSums.ε c < 1) (k : ℕ) (hk : k < d)
    {f : UG d → ℝ} (hf : Continuous f) :
    ((∀ U, |f U| ≤ Rqc.PowerSums.ε c) →
      |∫ U, f U * (Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U ⟨k, hk⟩ ⟨k, hk⟩).re
        + ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2) ∂haarU|
        ≤ epsP c * (Rqc.PowerSums.κ d c / d) * k)
    ∧ ((∀ U, |f U| ≤ Rqc.PowerSums.ε c ^ 2) →
      |∫ U, f U * (Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U ⟨k, hk⟩ ⟨k, hk⟩).re) ∂haarU|
        ≤ epsP c * (Rqc.PowerSums.κ d c / d) * k) := by
  have hε0 := Rqc.PowerSums.eps_nonneg c
  set e := Rqc.PowerSums.ε c with he
  have h1e : 0 < 1 - e := by linarith
  have hπc := bk_continuous_piv c hε k hk
  set B : UG d → ℝ := fun U => ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2 with hBdef
  have hBc : Continuous B := continuous_finsetSum _ fun i _ =>
    (Rqc.Cubic.continuous_Ct_apply c _ _).norm.pow 2
  have hB0 : ∀ U, 0 ≤ B U := fun U => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hEB : ∫ U, B U ∂haarU = Rqc.PowerSums.κ d c / d * k := by
    rw [Rqc.Cubic.E_colAbove_normSq hc0 k hk]
    unfold Rqc.PowerSums.κ
    have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hac : Continuous fun U : UG d => (Rqc.Cubic.Ct c U ⟨k, hk⟩ ⟨k, hk⟩).re :=
    Complex.continuous_re.comp (Rqc.Cubic.continuous_Ct_apply c _ _)
  have hpt := fun U => bulk_pt c hε k hk U
  have key : ∀ g : UG d → ℝ, Continuous g → (∀ U, |g U| ≤ epsP c * B U) →
      |∫ U, g U ∂haarU| ≤ epsP c * (Rqc.PowerSums.κ d c / d * k) := by
    intro g hg hgb
    rw [← hEB, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans ?_
    exact integral_mono (bk_int hg).abs (bk_int (hBc.const_mul _)) hgb
  constructor
  · intro hfb
    have := key (fun U => f U * (Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U ⟨k, hk⟩ ⟨k, hk⟩).re
        + ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2))
      (Continuous.mul hf (Continuous.add (Continuous.sub (Continuous.sub hπc continuous_const) hac) hBc))
      fun U => by
      simp only [hBdef]
      rw [abs_mul]
      refine (mul_le_mul (hfb U) (hpt U).1 (abs_nonneg _) hε0).trans (le_of_eq ?_)
      unfold epsP; rw [← he]; field_simp
    linarith [mul_assoc (epsP c) (Rqc.PowerSums.κ d c / d) k]
  · intro hfb
    have := key (fun U => f U * (Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U ⟨k, hk⟩ ⟨k, hk⟩).re))
      (Continuous.mul hf (Continuous.sub (Continuous.sub hπc continuous_const) hac)) fun U => by
      simp only [hBdef]
      rw [abs_mul]
      refine (mul_le_mul (hfb U) (hpt U).2 (abs_nonneg _) (sq_nonneg _)).trans (le_of_eq ?_)
      unfold epsP; rw [← he]; field_simp
    linarith [mul_assoc (epsP c) (Rqc.PowerSums.κ d c / d) k]

/-- column norms: `Σ_i |C̃_ij|² ≤ ε²` -/
theorem bulk_col_sq (c : Fin d → ℝ) (U : UG d) (j : Fin d) :
    ∑ i, ‖Rqc.Cubic.Ct c U i j‖ ^ 2 ≤ Rqc.PowerSums.ε c ^ 2 := by
  have h := CChannel.pivA_mulVec_normSq_le U c (Rqc.PowerSums.abs_le_eps c) (Pi.single j 1)
  rw [mulVec_single_one, Rqc.pivA_single_normSq, mul_one] at h
  exact h

/-- **bulk, `μ = (2)`** (Haar form, 0-indexed `k = m − 1`): `Ψ − ζ = E[(2u+u²)(1+x)]`,
`|E[(1+u)²π] − Eπ − κ(d−3)/d²| ≤ 2|g₃| + |k₃| + 3ε'ωk` -/
theorem bulk2_core {c : Fin d → ℝ} (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) (hε : Rqc.PowerSums.ε c < 1)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d) :
    |(∫ U, (1 + (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re) ^ 2 * Rate.piv c k hk U ∂haarU)
        - (∫ U, Rate.piv c k hk U ∂haarU) - Rqc.PowerSums.κ d c * ((d : ℝ) - 3) / (d : ℝ) ^ 2|
      ≤ 2 * |g3 d c| + |k3 d c| + 3 * epsP c * omg d c * k := by
  have hε0 := Rqc.PowerSums.eps_nonneg c
  set z : Fin d := ⟨0, by omega⟩ with hz
  set K : Fin d := ⟨k, hk⟩ with hK
  have hzK : z ≠ K := by
    intro h; have := congrArg Fin.val h; simp [hz, hK] at this; omega
  have huc : Continuous fun U : UG d => (Rqc.Cubic.Ct c U z z).re :=
    Complex.continuous_re.comp (Rqc.Cubic.continuous_Ct_apply c _ _)
  have hac : Continuous fun U : UG d => (Rqc.Cubic.Ct c U K K).re :=
    Complex.continuous_re.comp (Rqc.Cubic.continuous_Ct_apply c _ _)
  have hBc : Continuous fun U : UG d => ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (Rqc.Cubic.continuous_Ct_apply c _ _).norm.pow 2
  have hπc := bk_continuous_piv c hε k hk
  have hub : ∀ U : UG d, |(Rqc.Cubic.Ct c U z z).re| ≤ Rqc.PowerSums.ε c := fun U =>
    CChannel.pivA_diag_re_le U c (Rqc.PowerSums.abs_le_eps c) z
  have E1 := (bulk_rem hc0 hε k hk huc).1 hub
  have E2 := (bulk_rem hc0 hε k hk (f := fun U => (Rqc.Cubic.Ct c U z z).re ^ 2)
    (by fun_prop)).2 fun U => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hub U) 2
  set r1 := ∫ U, (Rqc.Cubic.Ct c U z z).re * (Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U K K).re
        + ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2) ∂haarU with hr1
  set r2 := ∫ U, (Rqc.Cubic.Ct c U z z).re ^ 2 * (Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U K K).re)
      ∂haarU with hr2
  have hdec : (∫ U, (1 + (Rqc.Cubic.Ct c U z z).re) ^ 2 * Rate.piv c k hk U ∂haarU)
        - (∫ U, Rate.piv c k hk U ∂haarU)
      = 2 * (∫ U, (Rqc.Cubic.Ct c U z z).re ∂haarU) + (∫ U, (Rqc.Cubic.Ct c U z z).re ^ 2 ∂haarU)
        + 2 * ((∫ U, (Rqc.Cubic.Ct c U z z).re * (Rqc.Cubic.Ct c U K K).re ∂haarU)
          - (∫ U, (Rqc.Cubic.Ct c U z z).re
              * ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2 ∂haarU) + r1)
        + ((∫ U, (Rqc.Cubic.Ct c U z z).re ^ 2 * (Rqc.Cubic.Ct c U K K).re ∂haarU) + r2) := by
    have hpt : ∀ U, (1 + (Rqc.Cubic.Ct c U z z).re) ^ 2 * Rate.piv c k hk U - Rate.piv c k hk U
        = 2 * (Rqc.Cubic.Ct c U z z).re + (Rqc.Cubic.Ct c U z z).re ^ 2
          + 2 * ((Rqc.Cubic.Ct c U z z).re * (Rqc.Cubic.Ct c U K K).re
            - (Rqc.Cubic.Ct c U z z).re * ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2
            + (Rqc.Cubic.Ct c U z z).re * (Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U K K).re
              + ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2))
          + ((Rqc.Cubic.Ct c U z z).re ^ 2 * (Rqc.Cubic.Ct c U K K).re
            + (Rqc.Cubic.Ct c U z z).re ^ 2 * (Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U K K).re)) :=
      fun U => by ring
    rw [hr1, hr2, ← integral_sub (bk_int (by fun_prop)) (bk_int hπc),
      integral_congr_ae (ae_of_all _ hpt)]
    simp (disch := exact bk_int (by fun_prop)) only [integral_add, integral_sub, integral_const_mul]
  change |(∫ U, (1 + (Rqc.Cubic.Ct c U z z).re) ^ 2 * Rate.piv c k hk U ∂haarU)
        - (∫ U, Rate.piv c k hk U ∂haarU) - _| ≤ _
  rw [hdec, Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag_sq hc0 (by omega), E_uw hc0 (by omega) hzK,
    bulk_E_diag_colAbove hc0 hd k hk 0 (by omega), E_k3 hc0 hd hzK]
  have hG := bulk_abs_g3_l3 c hd k hk1 hk
  have hD3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have e : Rqc.PowerSums.p c 2 / ((d : ℝ) * ((d : ℝ) + 1)) - 2 * (Rqc.PowerSums.κ d c / (d : ℝ) ^ 2)
      - Rqc.PowerSums.κ d c * ((d : ℝ) - 3) / (d : ℝ) ^ 2 = 0 := by
    have h1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have h0 : (d : ℝ) ≠ 0 := by positivity
    unfold Rqc.PowerSums.κ; field_simp; ring
  have e2 : 2 * 0 + Rqc.PowerSums.p c 2 / ((d : ℝ) * ((d : ℝ) + 1))
        + 2 * (-(Rqc.PowerSums.κ d c / (d : ℝ) ^ 2) - (g3 d c + ((k : ℝ) - 1) * l3 d c) + r1)
        + (k3 d c + r2) - Rqc.PowerSums.κ d c * ((d : ℝ) - 3) / (d : ℝ) ^ 2
      = -2 * (g3 d c + ((k : ℝ) - 1) * l3 d c) + k3 d c + 2 * r1 + r2 := by linarith
  rw [e2]
  have : omg d c = Rqc.PowerSums.κ d c / d := rfl
  rw [this]
  calc _ ≤ |-2 * (g3 d c + ((k : ℝ) - 1) * l3 d c)| + |k3 d c| + |2 * r1| + |r2| := by
        refine (abs_add_le _ _).trans ?_
        refine add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl
    _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_neg, abs_two]
        nlinarith

/-- **bulk, `μ = (1,1)`** (Haar form, 0-indexed `k ≥ 2`): with `Δ₂ = (1+u)(1+w) − |C̃₀₁|²`,
`|E[Δ₂π] − Eπ + κ(d+3)/d²| ≤ 2|g₃| + |k₁₁₁| + |l₃| + 3ε'ωk` -/
theorem bulk11_core {c : Fin d → ℝ} (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) (hε : Rqc.PowerSums.ε c < 1)
    (k : ℕ) (hk2 : 2 ≤ k) (hk : k < d) :
    |(∫ U, ((1 + (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re)
          * (1 + (Rqc.Cubic.Ct c U ⟨1, by omega⟩ ⟨1, by omega⟩).re)
          - ‖Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨1, by omega⟩‖ ^ 2) * Rate.piv c k hk U ∂haarU)
        - (∫ U, Rate.piv c k hk U ∂haarU) + Rqc.PowerSums.κ d c * ((d : ℝ) + 3) / (d : ℝ) ^ 2|
      ≤ 2 * |g3 d c| + |k111 d c| + |l3 d c| + 3 * epsP c * omg d c * k := by
  have hε0 := Rqc.PowerSums.eps_nonneg c
  set z : Fin d := ⟨0, by omega⟩ with hz
  set o : Fin d := ⟨1, by omega⟩ with ho
  set K : Fin d := ⟨k, hk⟩ with hK
  have hzK : z ≠ K := by
    intro h; have := congrArg Fin.val h; simp [hz, hK] at this; omega
  have hoK : o ≠ K := by
    intro h; have := congrArg Fin.val h; simp [ho, hK] at this; omega
  have hzo : z ≠ o := by
    intro h; have := congrArg Fin.val h; simp [hz, ho] at this
  have huc : Continuous fun U : UG d => (Rqc.Cubic.Ct c U z z).re :=
    Complex.continuous_re.comp (Rqc.Cubic.continuous_Ct_apply c _ _)
  have hwc : Continuous fun U : UG d => (Rqc.Cubic.Ct c U o o).re :=
    Complex.continuous_re.comp (Rqc.Cubic.continuous_Ct_apply c _ _)
  have hac : Continuous fun U : UG d => (Rqc.Cubic.Ct c U K K).re :=
    Complex.continuous_re.comp (Rqc.Cubic.continuous_Ct_apply c _ _)
  have hpc : Continuous fun U : UG d => ‖Rqc.Cubic.Ct c U z o‖ ^ 2 :=
    (Rqc.Cubic.continuous_Ct_apply c _ _).norm.pow 2
  have hBc : Continuous fun U : UG d => ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (Rqc.Cubic.continuous_Ct_apply c _ _).norm.pow 2
  have hπc := bk_continuous_piv c hε k hk
  have hub : ∀ U : UG d, |(Rqc.Cubic.Ct c U z z).re| ≤ Rqc.PowerSums.ε c := fun U =>
    CChannel.pivA_diag_re_le U c (Rqc.PowerSums.abs_le_eps c) z
  have hwb : ∀ U : UG d, |(Rqc.Cubic.Ct c U o o).re| ≤ Rqc.PowerSums.ε c := fun U =>
    CChannel.pivA_diag_re_le U c (Rqc.PowerSums.abs_le_eps c) o
  -- `|uw − |c|²| ≤ ε²` from the column norms of columns `0` and `1`
  have hvb : ∀ U : UG d, |(Rqc.Cubic.Ct c U z z).re * (Rqc.Cubic.Ct c U o o).re
      - ‖Rqc.Cubic.Ct c U z o‖ ^ 2| ≤ Rqc.PowerSums.ε c ^ 2 := by
    intro U
    have two : ∀ (f : Fin d → ℝ), (∀ i, 0 ≤ f i) → f z + f o ≤ ∑ i, f i := fun f hf => by
      rw [← Finset.sum_pair hzo]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)
    have c0 := (two _ (fun i => sq_nonneg _)).trans (bulk_col_sq c U z)
    have c1 := (two _ (fun i => sq_nonneg _)).trans (bulk_col_sq c U o)
    have n00 : ‖Rqc.Cubic.Ct c U z z‖ ^ 2 = (Rqc.Cubic.Ct c U z z).re ^ 2 := by
      conv_lhs => rw [← Rqc.Cubic.Ct_diag_real (c := c) U z]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have n11 : ‖Rqc.Cubic.Ct c U o o‖ ^ 2 = (Rqc.Cubic.Ct c U o o).re ^ 2 := by
      conv_lhs => rw [← Rqc.Cubic.Ct_diag_real (c := c) U o]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have n10 : ‖Rqc.Cubic.Ct c U o z‖ = ‖Rqc.Cubic.Ct c U z o‖ := by
      rw [← Rqc.Cubic.Ct_star, norm_star]
    rw [n00, n10] at c0
    rw [n11] at c1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((Rqc.Cubic.Ct c U z z).re - (Rqc.Cubic.Ct c U o o).re),
      sq_nonneg ((Rqc.Cubic.Ct c U z z).re + (Rqc.Cubic.Ct c U o o).re),
      sq_nonneg ‖Rqc.Cubic.Ct c U z o‖]
  have E1u := (bulk_rem hc0 hε k hk huc).1 hub
  have E1w := (bulk_rem hc0 hε k hk hwc).1 hwb
  have E2 := (bulk_rem hc0 hε k hk (f := fun U => (Rqc.Cubic.Ct c U z z).re * (Rqc.Cubic.Ct c U o o).re
      - ‖Rqc.Cubic.Ct c U z o‖ ^ 2) (by fun_prop)).2 hvb
  set r1 := ∫ U, (Rqc.Cubic.Ct c U z z).re * (Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U K K).re
        + ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2) ∂haarU with hr1
  set r1' := ∫ U, (Rqc.Cubic.Ct c U o o).re * (Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U K K).re
        + ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2) ∂haarU with hr1'
  set r2 := ∫ U, ((Rqc.Cubic.Ct c U z z).re * (Rqc.Cubic.Ct c U o o).re - ‖Rqc.Cubic.Ct c U z o‖ ^ 2)
      * (Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U K K).re) ∂haarU with hr2
  have hdec : (∫ U, ((1 + (Rqc.Cubic.Ct c U z z).re) * (1 + (Rqc.Cubic.Ct c U o o).re)
          - ‖Rqc.Cubic.Ct c U z o‖ ^ 2) * Rate.piv c k hk U ∂haarU)
        - (∫ U, Rate.piv c k hk U ∂haarU)
      = (∫ U, (Rqc.Cubic.Ct c U z z).re ∂haarU) + (∫ U, (Rqc.Cubic.Ct c U o o).re ∂haarU)
        + ((∫ U, (Rqc.Cubic.Ct c U z z).re * (Rqc.Cubic.Ct c U o o).re ∂haarU)
          - (∫ U, ‖Rqc.Cubic.Ct c U z o‖ ^ 2 ∂haarU))
        + ((∫ U, (Rqc.Cubic.Ct c U z z).re * (Rqc.Cubic.Ct c U K K).re ∂haarU)
          - (∫ U, (Rqc.Cubic.Ct c U z z).re
              * ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2 ∂haarU) + r1)
        + ((∫ U, (Rqc.Cubic.Ct c U o o).re * (Rqc.Cubic.Ct c U K K).re ∂haarU)
          - (∫ U, (Rqc.Cubic.Ct c U o o).re
              * ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2 ∂haarU) + r1')
        + (((∫ U, (Rqc.Cubic.Ct c U z z).re * (Rqc.Cubic.Ct c U o o).re * (Rqc.Cubic.Ct c U K K).re
              ∂haarU)
            - (∫ U, (Rqc.Cubic.Ct c U K K).re * ‖Rqc.Cubic.Ct c U z o‖ ^ 2 ∂haarU)) + r2) := by
    have hpt : ∀ U, ((1 + (Rqc.Cubic.Ct c U z z).re) * (1 + (Rqc.Cubic.Ct c U o o).re)
          - ‖Rqc.Cubic.Ct c U z o‖ ^ 2) * Rate.piv c k hk U - Rate.piv c k hk U
        = (Rqc.Cubic.Ct c U z z).re + (Rqc.Cubic.Ct c U o o).re
          + ((Rqc.Cubic.Ct c U z z).re * (Rqc.Cubic.Ct c U o o).re - ‖Rqc.Cubic.Ct c U z o‖ ^ 2)
          + ((Rqc.Cubic.Ct c U z z).re * (Rqc.Cubic.Ct c U K K).re
            - (Rqc.Cubic.Ct c U z z).re * ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2
            + (Rqc.Cubic.Ct c U z z).re * (Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U K K).re
              + ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2))
          + ((Rqc.Cubic.Ct c U o o).re * (Rqc.Cubic.Ct c U K K).re
            - (Rqc.Cubic.Ct c U o o).re * ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2
            + (Rqc.Cubic.Ct c U o o).re * (Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U K K).re
              + ∑ i, ‖Rqc.colAbove k hk (Rqc.Cubic.Ct c U) i‖ ^ 2))
          + (((Rqc.Cubic.Ct c U z z).re * (Rqc.Cubic.Ct c U o o).re * (Rqc.Cubic.Ct c U K K).re
              - (Rqc.Cubic.Ct c U K K).re * ‖Rqc.Cubic.Ct c U z o‖ ^ 2)
            + ((Rqc.Cubic.Ct c U z z).re * (Rqc.Cubic.Ct c U o o).re - ‖Rqc.Cubic.Ct c U z o‖ ^ 2)
              * (Rate.piv c k hk U - 1 - (Rqc.Cubic.Ct c U K K).re)) :=
      fun U => by ring
    rw [hr1, hr1', hr2, ← integral_sub (bk_int (by fun_prop)) (bk_int hπc),
      integral_congr_ae (ae_of_all _ hpt)]
    simp (disch := exact bk_int (by fun_prop)) only [integral_add, integral_sub]
  change |(∫ U, ((1 + (Rqc.Cubic.Ct c U z z).re) * (1 + (Rqc.Cubic.Ct c U o o).re)
          - ‖Rqc.Cubic.Ct c U z o‖ ^ 2) * Rate.piv c k hk U ∂haarU)
        - (∫ U, Rate.piv c k hk U ∂haarU) + _| ≤ _
  rw [hdec, Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag hc0, E_uw hc0 (by omega) hzo,
    E_offdiag hc0 (by omega) hzo, E_uw hc0 (by omega) hzK, E_uw hc0 (by omega) hoK,
    bulk_E_diag_colAbove hc0 hd k hk 0 (by omega), bulk_E_diag_colAbove hc0 hd k hk 1 (by omega),
    E_k111 hc0 hd hzo hzK hoK, E_l3 hc0 hd hzo hzK hoK]
  have hG := bulk_abs_g3_l3 c hd k (by omega) hk
  have hD3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have e : -(Rqc.PowerSums.κ d c / (d : ℝ) ^ 2) - omg d c - 2 * (Rqc.PowerSums.κ d c / (d : ℝ) ^ 2)
      + Rqc.PowerSums.κ d c * ((d : ℝ) + 3) / (d : ℝ) ^ 2 = 0 := by
    have h0 : (d : ℝ) ≠ 0 := by positivity
    unfold omg; field_simp; ring
  have e2 : 0 + 0 + (-(Rqc.PowerSums.κ d c / (d : ℝ) ^ 2) - omg d c)
        + (-(Rqc.PowerSums.κ d c / (d : ℝ) ^ 2) - (g3 d c + ((k : ℝ) - 1) * l3 d c) + r1)
        + (-(Rqc.PowerSums.κ d c / (d : ℝ) ^ 2) - (g3 d c + ((k : ℝ) - 1) * l3 d c) + r1')
        + (k111 d c - l3 d c + r2) + Rqc.PowerSums.κ d c * ((d : ℝ) + 3) / (d : ℝ) ^ 2
      = -2 * (g3 d c + ((k : ℝ) - 1) * l3 d c) + k111 d c - l3 d c + r1 + r1' + r2 := by linarith
  rw [e2]
  have : omg d c = Rqc.PowerSums.κ d c / d := rfl
  rw [this]
  have hsum : ∀ a b e f g h : ℝ, |a + b - e + f + g + h| ≤ |a| + |b| + |e| + |f| + |g| + |h| :=
    fun a b e f g h => by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _)
        le_rfl)) le_rfl)) le_rfl)) le_rfl)
  refine (hsum _ _ _ _ _ _).trans ?_
  rw [abs_mul, abs_neg, abs_two]
  nlinarith

end Rate2

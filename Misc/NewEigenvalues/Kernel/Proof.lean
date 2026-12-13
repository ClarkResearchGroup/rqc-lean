import Mathlib
import Misc.NewEigenvalues.Kernel.Statement

/-!
# The kernel `𝒦_k` as a positive operator, Theorems L and U(a): proofs

Proves, from the Statement hypotheses `GapBounds`, `MinMaxRatio`, `Uniqueness`, `LkGt`,
`UpperTrivial` (taken as explicit hypotheses):

* `kcPositive_of` : `KcPositive` (from `GapBounds`);
* `hypHUnique_of` : `HypHUnique` (from `Uniqueness`, `GapBounds`);
* `kcOneGe_of`, `theoremL_of`, `theoremLProduct_of` : `KcOneGe`, `TheoremL`, `TheoremLProduct`;
* `kcOneLe_of`, `theoremUa_of` : `KcOneLe`, `TheoremUa`.
-/

open MeasureTheory Matrix Real Filter Topology

noncomputable section

namespace NewEigenvalues

/-! ### Continuity of `numax`, `numin` -/

private theorem abs_quad_le (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) :
    |v ⬝ᵥ (A *ᵥ v)| ≤ ∑ i, ∑ j, |A i j| := by
  have hv1 : ∀ i, |v i| ≤ 1 := by
    intro i
    have h : v i ^ 2 ≤ 1 := by
      rw [← hv, dotProduct]
      calc v i ^ 2 = v i * v i := sq _
        _ ≤ ∑ j, v j * v j :=
          Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
            (Finset.mem_univ i)
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith only [h])
  have h1 : v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, v i * A i j * v j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  have := hv1 i
  have := hv1 j
  have := abs_nonneg (A i j)
  have := abs_nonneg (v i)
  have := abs_nonneg (v j)
  nlinarith only [mul_le_mul (hv1 i) (le_refl |A i j|) (abs_nonneg _) zero_le_one,
    mul_le_mul_of_nonneg_left (hv1 j) (mul_nonneg (abs_nonneg (v i)) (abs_nonneg (A i j)))]

private theorem sph3_nonempty : Nonempty Sph3 :=
  ⟨⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three]⟩⟩

private theorem numax_le_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    numax A ≤ numax B + ∑ i, ∑ j, |(A - B) i j| := by
  have hbdd : BddAbove (Set.range fun v : Sph3 => (v : Fin 3 → ℝ) ⬝ᵥ (B *ᵥ (v : Fin 3 → ℝ))) := by
    refine ⟨∑ i, ∑ j, |B i j|, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact (le_abs_self _).trans (abs_quad_le B v v.2)
  have := sph3_nonempty
  refine ciSup_le fun v => ?_
  have h1 : (v : Fin 3 → ℝ) ⬝ᵥ (A *ᵥ (v : Fin 3 → ℝ)) =
      (v : Fin 3 → ℝ) ⬝ᵥ (B *ᵥ (v : Fin 3 → ℝ)) + (v : Fin 3 → ℝ) ⬝ᵥ ((A - B) *ᵥ (v : Fin 3 → ℝ)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]; ring
  have h2 : (v : Fin 3 → ℝ) ⬝ᵥ (B *ᵥ (v : Fin 3 → ℝ)) ≤ numax B := le_ciSup hbdd v
  have h3 := (le_abs_self _).trans (abs_quad_le (A - B) v v.2)
  linarith only [h1, h2, h3]

private theorem numin_ge_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    numin B - ∑ i, ∑ j, |(A - B) i j| ≤ numin A := by
  have hbdd : BddBelow (Set.range fun v : Sph3 => (v : Fin 3 → ℝ) ⬝ᵥ (B *ᵥ (v : Fin 3 → ℝ))) := by
    refine ⟨-∑ i, ∑ j, |B i j|, ?_⟩
    rintro _ ⟨v, rfl⟩
    have h := abs_quad_le B v v.2
    linarith only [neg_abs_le ((v : Fin 3 → ℝ) ⬝ᵥ (B *ᵥ (v : Fin 3 → ℝ))), h]
  have := sph3_nonempty
  refine le_ciInf fun v => ?_
  have h1 : (v : Fin 3 → ℝ) ⬝ᵥ (A *ᵥ (v : Fin 3 → ℝ)) =
      (v : Fin 3 → ℝ) ⬝ᵥ (B *ᵥ (v : Fin 3 → ℝ)) + (v : Fin 3 → ℝ) ⬝ᵥ ((A - B) *ᵥ (v : Fin 3 → ℝ)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]; ring
  have h2 : numin B ≤ (v : Fin 3 → ℝ) ⬝ᵥ (B *ᵥ (v : Fin 3 → ℝ)) := ciInf_le hbdd v
  have h4 := abs_quad_le (A - B) v v.2
  have h5 := neg_abs_le ((v : Fin 3 → ℝ) ⬝ᵥ ((A - B) *ᵥ (v : Fin 3 → ℝ)))
  linarith only [h1, h2, h4, h5]

private theorem tendsto_delta (B : Matrix (Fin 3) (Fin 3) ℝ) :
    Tendsto (fun A : Matrix (Fin 3) (Fin 3) ℝ => ∑ i, ∑ j, |(A - B) i j|) (𝓝 B) (𝓝 0) := by
  have hc : Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ => ∑ i, ∑ j, |(A - B) i j| := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_id.matrix_elem i j).sub continuous_const).abs
  simpa using hc.tendsto B

theorem numax_continuous : Continuous numax := by
  refine continuous_iff_continuousAt.2 fun B => ?_
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun A => ?_)
    (tendsto_delta B))
  rw [Real.dist_eq, abs_le]
  have h1 := numax_le_add A B
  have h2 := numax_le_add B A
  have : ∑ i, ∑ j, |(B - A) i j| = ∑ i, ∑ j, |(A - B) i j| := by
    simp only [Matrix.sub_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
  constructor <;> linarith only [h1, h2, this]

theorem numin_continuous : Continuous numin := by
  refine continuous_iff_continuousAt.2 fun B => ?_
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun A => ?_)
    (tendsto_delta B))
  rw [Real.dist_eq, abs_le]
  have h1 := numin_ge_sub A B
  have h2 := numin_ge_sub B A
  have : ∑ i, ∑ j, |(B - A) i j| = ∑ i, ∑ j, |(A - B) i j| := by
    simp only [Matrix.sub_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
  constructor <;> linarith only [h1, h2, this]

/-! ### Measurability of `gap`, `sy`, `syS`, `l1`, `yv` -/

theorem nmat_continuous : Continuous fun p : Matrix (Fin 3) (Fin 6) ℝ × ℝ => Nmat p.1 p.2 := by
  unfold Nmat
  have hd : Continuous fun p : Matrix (Fin 3) (Fin 6) ℝ × ℝ =>
      (diagonal ![p.2, p.2, 1, 1, 0, 0] : Matrix (Fin 6) (Fin 6) ℝ) := by
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  exact (continuous_fst.matrix_mul hd).matrix_mul continuous_fst.matrix_transpose

theorem gap_continuous : Continuous fun p : Matrix (Fin 3) (Fin 6) ℝ × ℝ => gap p.1 p.2 :=
  (numax_continuous.comp nmat_continuous).sub (numin_continuous.comp nmat_continuous)

theorem numid_continuous : Continuous numid := by
  unfold numid
  exact ((continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i).sub
    numax_continuous).sub numin_continuous

theorem sy_measurable : Measurable fun p : Matrix (Fin 3) (Fin 6) ℝ × ℝ => sy p.1 p.2 := by
  have hN := nmat_continuous
  unfold sy
  refine Measurable.ite (measurableSet_eq_fun gap_continuous.measurable measurable_const)
    measurable_const ?_
  exact ((((numax_continuous.comp hN).sub (numid_continuous.comp hN)).min
    ((numid_continuous.comp hN).sub (numin_continuous.comp hN))).measurable).div
    gap_continuous.measurable

theorem syS_measurable :
    Measurable fun p : Matrix (Fin 3) (Fin 6) ℝ × Seg => syS p.1 p.2 := by
  have hf : Measurable fun p : Matrix (Fin 3) (Fin 6) ℝ × Seg =>
      ((p.1, (p.2 : ℝ)) : Matrix (Fin 3) (Fin 6) ℝ × ℝ) :=
    measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have h1 := sy_measurable.comp hf
  have h2 : Measurable (Set.projIcc (0 : ℝ) (1 / 2) (by norm_num)) :=
    (continuous_projIcc (a := (0 : ℝ)) (b := 1 / 2) (h := by norm_num)).measurable
  exact h2.comp h1

theorem measurable_integrand (k : ℕ) {w : Seg → ℝ} (hw : Measurable w) :
    Measurable fun p : Matrix (Fin 3) (Fin 6) ℝ × Seg => gap p.1 p.2 ^ (2 * k) * w (syS p.1 p.2) :=
  ((gap_continuous.measurable.comp
    (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))).pow_const _).mul
    (hw.comp syS_measurable)

theorem ae_gap_bounds (hG : GapBounds) {μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)}
    (hμ : IsStiefelHaar μ) : ∀ᵐ X ∂μ, ∀ s : Seg, 0 ≤ gap X s ∧ gap X s ≤ 1 :=
  hμ.ae_stiefel.mono fun X hX s => by
    have h := hG X s hX s.2.1 s.2.2
    exact ⟨h.1, h.2.1⟩

theorem integrable_integrand (hG : GapBounds) {μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)}
    (hμ : IsStiefelHaar μ) (k : ℕ) {w : Seg → ℝ} (hw : w ∈ bddMeas) (s : Seg) :
    Integrable (fun X => gap X s ^ (2 * k) * w (syS X s)) μ := by
  have := hμ.isProb
  obtain ⟨hwm, C, hC⟩ := hw
  refine Integrable.of_bound ?_ C ?_
  · exact ((measurable_integrand k hwm).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · filter_upwards [ae_gap_bounds hG hμ] with X hX
    obtain ⟨h0, h1⟩ := hX s
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0 h1)).trans (hC _)

theorem Kc_bound (hG : GapBounds) {μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)}
    (hμ : IsStiefelHaar μ) (k : ℕ) {w : Seg → ℝ} {C : ℝ} (hC : ∀ s, |w s| ≤ C) (s : Seg) :
    |Kc k μ w s| ≤ C := by
  have := hμ.isProb
  unfold Kc
  have := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun X => gap X s ^ (2 * k) * w (syS X s)) (C := C) (by
      filter_upwards [ae_gap_bounds hG hμ] with X hX
      obtain ⟨h0, h1⟩ := hX s
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0 h1)).trans (hC _))
  simpa using this

theorem Kc_add (hG : GapBounds) {μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)}
    (hμ : IsStiefelHaar μ) (k : ℕ) {w w' : Seg → ℝ} (hw : w ∈ bddMeas) (hw' : w' ∈ bddMeas)
    (s : Seg) : Kc k μ (w + w') s = Kc k μ w s + Kc k μ w' s := by
  unfold Kc
  rw [← integral_add (integrable_integrand hG hμ k hw s) (integrable_integrand hG hμ k hw' s)]
  simp [mul_add]

theorem Kc_smul {μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)} (k : ℕ) (c : ℝ) (w : Seg → ℝ)
    (s : Seg) : Kc k μ (c • w) s = c * Kc k μ w s := by
  unfold Kc
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem Kc_nonneg {μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)} (k : ℕ) {w : Seg → ℝ}
    (hw : ∀ s, 0 ≤ w s) (s : Seg) : 0 ≤ Kc k μ w s :=
  integral_nonneg fun X => mul_nonneg (by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (hw _)

theorem Kc_measurable {μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)} [IsProbabilityMeasure μ] (k : ℕ)
    {w : Seg → ℝ} (hw : Measurable w) : Measurable fun s : Seg => Kc k μ w s := by
  have := (measurable_integrand k hw).stronglyMeasurable.integral_prod_left' (μ := μ)
  exact this.measurable

/-- §5.1: `𝒦_k` is a positive operator on `𝓑(S)`. -/
theorem kcPositive_of (hG : GapBounds) : KcPositive := by
  intro k μ hμ
  have := hμ.isProb
  let Kf : bddMeas → bddMeas := fun w =>
    ⟨fun s => Kc k μ w s, Kc_measurable k w.2.1, by
      obtain ⟨C, hC⟩ := w.2.2
      exact ⟨C, Kc_bound hG hμ k hC⟩⟩
  let K : bddMeas →ₗ[ℝ] bddMeas :=
    { toFun := Kf
      map_add' := fun w w' => Subtype.ext (funext fun s => Kc_add hG hμ k w.2 w'.2 s)
      map_smul' := fun c w => Subtype.ext (funext fun s => Kc_smul k c w s) }
  refine ⟨⟨bddMeas, fun f hf => hf.2, K, ?_⟩, rfl, fun w s => rfl⟩
  intro f hf x
  exact Kc_nonneg k hf x

/-! ### The decoupling law: integrals of functions of `(l₁, y)` -/

private theorem entry_continuous (i : Fin 3) (j : Fin 6) :
    Continuous fun X : Matrix (Fin 3) (Fin 6) ℝ => X i j :=
  continuous_id.matrix_elem i j

theorem l1_continuous : Continuous l1 := by
  unfold l1
  have hd : Continuous fun X : Matrix (Fin 3) (Fin 6) ℝ =>
      X * diagonal (![0, 0, 1, 1, 0, 0] : Fin 6 → ℝ) * Xᵀ :=
    (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose
  exact numax_continuous.comp hd

private theorem nullVec_continuous : Continuous nullVec := by
  refine continuous_pi fun i => ?_
  have h := entry_continuous
  fin_cases i <;> simp only [nullVec, cross_apply, transpose_apply] <;> simp <;> fun_prop

private theorem dot_continuous {u v : Matrix (Fin 3) (Fin 6) ℝ → Fin 3 → ℝ} (hu : Continuous u)
    (hv : Continuous v) : Continuous fun X => u X ⬝ᵥ v X :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hu).mul ((continuous_apply i).comp hv)

private theorem col_continuous (j : Fin 6) :
    Continuous fun X : Matrix (Fin 3) (Fin 6) ℝ => Xᵀ j :=
  continuous_pi fun i => entry_continuous i j

theorem yv_measurable : Measurable yv := by
  unfold yv
  have hn := nullVec_continuous
  refine Measurable.ite (measurableSet_eq_fun hn.measurable measurable_const) measurable_const ?_
  have h0 := dot_continuous hn (col_continuous 0)
  have h1 := dot_continuous hn (col_continuous 1)
  exact (((h0.pow 2).add (h1.pow 2)).measurable).div (dot_continuous hn hn).measurable

theorem yv_nonneg (X : Matrix (Fin 3) (Fin 6) ℝ) : 0 ≤ yv X := by
  unfold yv
  split_ifs with h
  · exact zero_le_one
  · refine div_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem pairs_measurable :
    Measurable fun X : Matrix (Fin 3) (Fin 6) ℝ => (l1 X, yv X) :=
  l1_continuous.measurable.prodMk yv_measurable

/-- A continuous function of `(l₁, y)` that is integrable has the integral of the product law. -/
theorem integral_law {μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)} (hD : DecouplingLaw μ)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (hint : Integrable (fun X => φ (l1 X, yv X)) μ) :
    ∫ X, φ (l1 X, yv X) ∂μ = ∫ l in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, 3 * l ^ 2 * φ (l, y) := by
  have hP : Integrable φ (μ.map fun X => (l1 X, yv X)) :=
    (integrable_map_measure hφ.aestronglyMeasurable pairs_measurable.aemeasurable).2 hint
  rw [← integral_map pairs_measurable.aemeasurable hφ.aestronglyMeasurable, hD]
  rw [hD] at hP
  rw [integral_prod φ hP]
  have hdens : Measurable fun l : ℝ => ENNReal.ofReal (3 * l ^ 2) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [integral_withDensity_eq_integral_toReal_smul hdens
    (Filter.Eventually.of_forall fun l => ENNReal.ofReal_lt_top)]
  have : ∀ l : ℝ, (ENNReal.ofReal (3 * l ^ 2)).toReal • (∫ y, φ (l, y) ∂volume.restrict (Set.Icc (0 : ℝ) 1))
      = ∫ y in Set.Icc (0 : ℝ) 1, 3 * l ^ 2 * φ (l, y) := by
    intro l
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, integral_const_mul]
  simp only [this]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

theorem l1_le_one (hG : GapBounds) {X : Matrix (Fin 3) (Fin 6) ℝ} (hX : IsStiefel X) : l1 X ≤ 1 := by
  have := hG X 0 hX le_rfl (by norm_num)
  linarith only [this.2.1, this.2.2.1]

theorem phi_le_gap (hG : GapBounds) {X : Matrix (Fin 3) (Fin 6) ℝ} (hX : IsStiefel X) (s : Seg)
    (k : ℕ) : max (l1 X - yv X / 2) 0 ^ (2 * k) ≤ gap X s ^ (2 * k) := by
  have h := hG X s hX s.2.1 s.2.2
  have hy := yv_nonneg X
  have h2 : max (l1 X - yv X / 2) 0 ≤ gap X s := by
    refine max_le ?_ h.1
    nlinarith only [h.2.2.1, mul_nonneg hy (sub_nonneg.2 s.2.2)]
  exact pow_le_pow_left₀ (le_max_right _ _) h2 _

theorem kcOneGe_of (hG : GapBounds) : KcOneGe := by
  intro μ hμ hD k _ s
  have := hμ.isProb
  have hint : Integrable (fun X => gap X s ^ (2 * k) * (fun _ : Seg => (1 : ℝ)) (syS X s)) μ :=
    integrable_integrand hG hμ k (w := fun _ => 1) ⟨measurable_const, 1, fun _ => by simp⟩ s
  have hφ : Continuous fun p : ℝ × ℝ => max (p.1 - p.2 / 2) 0 ^ (2 * k) := by fun_prop
  have hφint : Integrable (fun X => (fun p : ℝ × ℝ => max (p.1 - p.2 / 2) 0 ^ (2 * k)) (l1 X, yv X)) μ := by
    refine Integrable.of_bound (hφ.measurable.comp pairs_measurable).aestronglyMeasurable 1 ?_
    filter_upwards [hμ.ae_stiefel, ae_gap_bounds hG hμ] with X hX hb
    have h1 := phi_le_gap hG hX s k
    have h2 := hb s
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact h1.trans (pow_le_one₀ h2.1 h2.2)
  have hL : (∫ X, max (l1 X - yv X / 2) 0 ^ (2 * k) ∂μ) = Lk k := integral_law hD hφ hφint
  rw [← hL]
  unfold Kc
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun X => by positivity) hint ?_
  filter_upwards [hμ.ae_stiefel] with X hX
  simpa using phi_le_gap hG hX s k

theorem kcOneLe_of (hG : GapBounds) (hU : UpperTrivial) : KcOneLe := by
  intro μ hμ hD k s
  have := hμ.isProb
  have hφ : Continuous fun p : ℝ × ℝ => ((1 + p.1) / 2) ^ (2 * k) := by fun_prop
  have hφint : Integrable (fun X => (fun p : ℝ × ℝ => ((1 + p.1) / 2) ^ (2 * k)) (l1 X, yv X)) μ := by
    refine Integrable.of_bound (hφ.measurable.comp pairs_measurable).aestronglyMeasurable 1 ?_
    filter_upwards [hμ.ae_stiefel] with X hX
    have h := hG X s hX s.2.1 s.2.2
    have h1 := l1_le_one hG hX
    have h0 : 0 ≤ (1 + l1 X) / 2 := h.1.trans h.2.2.2
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 _)]
    exact pow_le_one₀ h0 (by linarith only [h1])
  have hL : (∫ X, ((1 + l1 X) / 2) ^ (2 * k) ∂μ) =
      ∫ l in (0 : ℝ)..1, 3 * l ^ 2 * ((1 + l) / 2) ^ (2 * k) := by
    have := integral_law hD hφ hφint
    simpa using this
  have hint : Integrable (fun X => gap X s ^ (2 * k) * (fun _ : Seg => (1 : ℝ)) (syS X s)) μ :=
    integrable_integrand hG hμ k (w := fun _ => 1) ⟨measurable_const, 1, fun _ => by simp⟩ s
  have hle : Kc k μ (fun _ => 1) s ≤ ∫ X, ((1 + l1 X) / 2) ^ (2 * k) ∂μ := by
    unfold Kc
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun X => mul_nonneg ((even_two_mul k).pow_nonneg _) zero_le_one)
      hφint ?_
    filter_upwards [hμ.ae_stiefel] with X hX
    have h := hG X s hX s.2.1 s.2.2
    simpa using pow_le_pow_left₀ h.1 h.2.2.2 (2 * k)
  exact hle.trans (hL ▸ hU k)

private theorem one_mem : (fun _ : Seg => (1 : ℝ)) ∈ bddMeas :=
  ⟨measurable_const, 1, fun _ => by simp⟩

/-- Corollary 2.2 for `𝒦_k`. -/
theorem hypHUnique_of (hG : GapBounds) (hU : Uniqueness.{0}) : HypHUnique := by
  intro k μ r r' hμ ⟨f, hf, hfp, hfK⟩ ⟨f', hf', hfp', hfK'⟩
  obtain ⟨P, hD, hK⟩ := kcPositive_of hG k μ hμ
  have : Nonempty Seg := ⟨⟨0, by norm_num, by norm_num⟩⟩
  refine hU Seg P ⟨f, by rw [hD]; exact hf⟩ ⟨f', by rw [hD]; exact hf'⟩ r r' hfp hfp' ?_ ?_
  · exact Subtype.ext (funext fun s => by rw [hK]; exact hfK s)
  · exact Subtype.ext (funext fun s => by rw [hK]; exact hfK' s)

/-- Eigenfunction packaging: `(H_k)` gives a positive-operator eigenvector, and `1` lies in the
domain. -/
private theorem hyp_data (hG : GapBounds) {k : ℕ} {μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)}
    {r : ℝ} (hμ : IsStiefelHaar μ) (h : HypH k μ r) :
    ∃ (P : PosOp Seg) (f one : P.D),
      PosInf (f : Seg → ℝ) ∧ P.K f = r • f ∧ ((one : Seg → ℝ) = fun _ => 1) ∧
        ((P.K one : P.D) : Seg → ℝ) = fun s => Kc k μ (fun _ => 1) s := by
  obtain ⟨f, hf, hfp, hfK⟩ := h
  obtain ⟨P, hD, hK⟩ := kcPositive_of hG k μ hμ
  refine ⟨P, ⟨f, by rw [hD]; exact hf⟩, ⟨fun _ => 1, by rw [hD]; exact one_mem⟩, hfp, ?_, rfl,
    funext fun s => hK _ s⟩
  exact Subtype.ext (funext fun s => by rw [hK]; exact hfK s)

theorem theoremL_of (hG : GapBounds) (hM : MinMaxRatio.{0}) : TheoremL := by
  intro μ hμ hD k r hk h
  obtain ⟨P, f, one, hfp, hfK, h1, hK1⟩ := hyp_data hG hμ h
  have : Nonempty Seg := ⟨⟨0, by norm_num, by norm_num⟩⟩
  refine (hM Seg P f r hfp hfK).2.2 one (Lk k) (fun x => by simp [h1]) ⟨⟨0, by norm_num, by norm_num⟩, by simp [h1]⟩
    fun x => ?_
  rw [hK1, h1]
  simpa using kcOneGe_of hG μ hμ hD k hk x

theorem theoremLProduct_of (hG : GapBounds) (hM : MinMaxRatio.{0}) (hL : LkGt) :
    TheoremLProduct := by
  intro μ hμ hD k r hk h
  have h1 := theoremL_of hG hM μ hμ hD k r hk h
  have h2 := hL k hk
  have : 0 < ((k : ℝ) + 2) * ((k : ℝ) + 3) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left h1 this.le, h2]

theorem theoremUa_of (hG : GapBounds) (hM : MinMaxRatio.{0}) (hU : UpperTrivial) : TheoremUa := by
  intro μ hμ hD k r h
  obtain ⟨P, f, one, hfp, hfK, h1, hK1⟩ := hyp_data hG hμ h
  have : Nonempty Seg := ⟨⟨0, by norm_num, by norm_num⟩⟩
  refine (hM Seg P f r hfp hfK).2.1 one (6 / (2 * (k : ℝ) + 1)) ⟨1, one_pos, fun x => by simp [h1]⟩ fun x => ?_
  rw [hK1, h1]
  simpa using kcOneLe_of hG hU μ hμ hD k x

end NewEigenvalues

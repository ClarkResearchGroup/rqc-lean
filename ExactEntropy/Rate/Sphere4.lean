import RqcLean.Haar.RowDirichlet
import ExactEntropy.HaarCubic
import ExactEntropy.Rate.Defs
import RqcLean.Spectral.PowerSums

/-!
# Rate note §7 (Lemma diag4, "the value `h₄`"): the degree-four sphere moment via Dirichlet moments

`h₄ = E C̃₁₁⁴ = (3p₂² + 6p₄)/(d(d+1)(d+2)(d+3))` for `C̃ = U diag(c) U†`, `Σ c = 0`, `d = k + 1`.

**Route (no Gaussian/Wick calculus).** `C̃₁₁ = Σ_j c_j |U₀ⱼ|²` (`Ct_zero_zero`) and the row
`w = (|U₀ⱼ|²)ⱼ` is flat-Dirichlet (`Rqc.HC.integral_rowNormSq_haar`, `HC/DirichletRow.lean`). Its law is
that of `nrm e` for i.i.d. `Exp(1)` coordinates `e` (`lintegral_rowNormSq_eq_expLaw`, read off from the
proof of `Rqc.HC.lintegral_rowNormSq_haar`). The radial/angular factorisation
`lintegral_radial_nrm_expLaw` (the proof of `Rqc.HC.lintegral_nrm_expLaw`, which is the case `h = 1`, with
the extra radial weight `h(Σe)`: shear `t = s − Σy`, scale `y = s x`, Tonelli) gives, with
`h(s) = s^K`, `E ∏ e_i^{a_i} = (k+K)! · ∫_simplex ∏ x^a` and hence the Dirichlet moments
`dirichlet_moment`: `E ∏ w_i^{a_i} = k! ∏ a_i! / (k + Σ a_i)!`. The multinomial expansion
`(Σ c_j w_j)⁴ = 4! Σ_{|a|=4} ∏ (c_j w_j)^{a_j}/a_j!` (`s4T_pow`, proved by induction over `Finset.cons`
with `Finset.piAntidiag_cons`) then gives `E(Σ c_j w_j)⁴ = 4! k!/(k+4)! · h₄(c)` with `h₄` the complete
homogeneous symmetric sum, and `24 h₄ = p₁⁴ + 6p₁²p₂ + 3p₂² + 8p₁p₃ + 6p₄` (`s4H_vals`, same induction)
gives `sphere_moment4`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Rate

/-- the Haar law of row `0` is the law of normalised i.i.d. `Exp(1)` variables (lintegral form;
the first two rewrites of the proof of `Rqc.HC.lintegral_rowNormSq_haar`) -/
theorem lintegral_rowNormSq_eq_expLaw (k : ℕ) (g : (Fin (k + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ V, g (Rqc.HC.rowNormSq V) ∂Rqc.haarU
      = ∫⁻ e, g (Rqc.HC.nrm e) ∂(Measure.pi fun _ : Fin (k + 1) => Rqc.HC.expLaw) := by
  rw [Rqc.HC.lintegral_rowNormSq_haar k g hg, Rqc.HC.lintegral_nrm_expLaw k g hg]

/-- radial/angular factorisation of i.i.d. `Exp(1)`: `Σe` and `nrm e` are independent, `Σe ∼ Γ(k+1)`
(generalises `Rqc.HC.lintegral_nrm_expLaw`, which is `h = 1`) -/
theorem lintegral_radial_nrm_expLaw (k : ℕ) (h : ℝ → ℝ≥0∞) (hh : Measurable h)
    (g : (Fin (k + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ e, h (∑ i, e i) * g (Rqc.HC.nrm e) ∂(Measure.pi fun _ : Fin (k + 1) => Rqc.HC.expLaw)
      = (∫⁻ s in Ioi (0 : ℝ), h s * ENNReal.ofReal (Real.exp (-s) * s ^ k))
        * ∫⁻ x in Rqc.HC.simplexSet k, g (Rqc.HC.snocS x) := by
  have hsumk1 : Measurable fun e : Fin (k + 1) → ℝ => ∑ i, e i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  set G : (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun e => h (∑ i, e i) * g (Rqc.HC.nrm e) with hG
  have hGm : Measurable G := (hh.comp hsumk1).mul (hg.comp Rqc.HC.measurable_nrm)
  set I := ∫⁻ x in Rqc.HC.simplexSet k, g (Rqc.HC.snocS x)
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => Rqc.HC.expLaw) (Fin.last k)).symm
  have hsum : Measurable fun y : Fin k → ℝ => ∑ i, y i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hprod : Measurable fun y : Fin k → ℝ => ∏ i, Rqc.HC.expDens (y i) :=
    Finset.measurable_prod _ fun i _ => Rqc.HC.measurable_expDens.comp (measurable_pi_apply i)
  set H : (Fin k → ℝ) → ℝ → ℝ≥0∞ := fun y s =>
    (∏ i, Rqc.HC.expDens (y i)) * Rqc.HC.expDens (s - ∑ i, y i) * G (Fin.snoc y (s - ∑ i, y i)) with hH
  have hHm : Measurable (Function.uncurry H) := by
    refine ((hprod.comp measurable_fst).mul (Rqc.HC.measurable_expDens.comp
      (measurable_snd.sub (hsum.comp measurable_fst)))).mul (hGm.comp ?_)
    exact Rqc.HC.measurable_snoc2.comp
      (measurable_fst.prodMk (measurable_snd.sub (hsum.comp measurable_fst)))
  calc ∫⁻ e, G e ∂(Measure.pi fun _ : Fin (k + 1) => Rqc.HC.expLaw)
      = ∫⁻ y, ∫⁻ t, G (Fin.snoc y t) ∂Rqc.HC.expLaw ∂(Measure.pi fun _ : Fin k => Rqc.HC.expLaw) := by
        rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
          lintegral_prod_symm
            (fun p => G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm p))
            (hGm.comp (MeasurableEquiv.measurable _)).aemeasurable]
        simp only [Rqc.HC.piFinSuccAbove_last_symm]
    _ = ∫⁻ y, (∏ i, Rqc.HC.expDens (y i)) * ∫⁻ t, Rqc.HC.expDens t * G (Fin.snoc y t) := by
        rw [Rqc.HC.pi_expLaw, lintegral_withDensity_eq_lintegral_mul _ hprod
          (g := fun y => ∫⁻ t, G (Fin.snoc y t) ∂Rqc.HC.expLaw)
          (Measurable.lintegral_prod_right' (hGm.comp (Rqc.HC.measurable_snoc2)))]
        refine lintegral_congr fun y => ?_
        simp only [Pi.mul_apply]
        congr 1
        rw [Rqc.HC.expLaw, lintegral_withDensity_eq_lintegral_mul _ Rqc.HC.measurable_expDens
          (g := fun t => G (Fin.snoc y t))
          (hGm.comp (Rqc.HC.measurable_snoc2.comp (measurable_const.prodMk measurable_id)))]
        rfl
    _ = ∫⁻ y, ∫⁻ s, H y s := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_sub_right_eq_self _ (∑ i, y i), ← lintegral_const_mul]
        · simp only [hH, mul_assoc]
        · exact (Rqc.HC.measurable_expDens.comp (measurable_id.sub_const _)).mul
            (hGm.comp (Rqc.HC.measurable_snoc2.comp (measurable_const.prodMk (measurable_id.sub_const _))))
    _ = ∫⁻ s, ∫⁻ y, H y s := lintegral_lintegral_swap hHm.aemeasurable
    _ = ∫⁻ s, (Ioi (0:ℝ)).indicator
          (fun s => h s * ENNReal.ofReal (Real.exp (-s) * s ^ k) * I) s := by
        refine lintegral_congr_ae ?_
        have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by
          rw [ae_iff]; simp
        filter_upwards [h0] with s hs0
        rcases lt_or_gt_of_ne hs0 with hs | hs
        · rw [indicator_of_notMem (show s ∉ Ioi 0 from fun h => lt_asymm hs h)]
          refine (lintegral_congr fun y => ?_).trans lintegral_zero
          simp only [hH]
          have hne : ¬ ((∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ s) := by
            rintro ⟨h1, h2⟩
            have : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => h1 i
            linarith
          rw [Rqc.HC.dens_eq, ite_eq_right hne, zero_mul]
        · rw [indicator_of_mem (show s ∈ Ioi 0 from hs),
            Rqc.HC.lintegral_eq_smul hs.ne' (fun y => H y s) (hHm.comp (measurable_id.prodMk measurable_const))]
          have hpt : ∀ x : Fin k → ℝ, H (s • x) s =
              (Rqc.HC.simplexSet k).indicator
                (fun x => ENNReal.ofReal (Real.exp (-s)) * (h s * g (Rqc.HC.snocS x))) x := by
            intro x
            have hsn : (Fin.snoc (s • x) (s - ∑ i, (s • x) i) : Fin (k + 1) → ℝ) = s • Rqc.HC.snocS x := by
              ext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp [Rqc.HC.snocS, Finset.mul_sum, mul_sub]
              · simp [Rqc.HC.snocS]
            have hcond : ((∀ i, 0 ≤ (s • x) i) ∧ ∑ i, (s • x) i ≤ s) ↔ x ∈ Rqc.HC.simplexSet k := by
              simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Rqc.HC.simplexSet, mem_ofPred_eq]
              refine and_congr (forall_congr' fun i => ?_) ?_
              · exact mul_nonneg_iff_of_pos_left hs
              · constructor <;> intro h <;> nlinarith
            have hsS : ∑ i, (s • Rqc.HC.snocS x) i = s := by
              simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Rqc.HC.sum_snocS, mul_one]
            simp only [hH]
            rw [Rqc.HC.dens_eq, hsn]
            simp only [hG]
            rw [hsS, Rqc.HC.nrm_smul hs.ne', Rqc.HC.nrm_of_sum_eq_one _ (Rqc.HC.sum_snocS x)]
            by_cases hx : x ∈ Rqc.HC.simplexSet k
            · rw [ite_eq_left (hcond.2 hx), indicator_of_mem hx]
            · rw [ite_eq_right (fun h => hx (hcond.1 h)), indicator_of_notMem hx, zero_mul]
          simp_rw [hpt]
          rw [lintegral_indicator (Rqc.HC.measurableSet_simplexSet k),
            lintegral_const_mul (f := fun x => h s * g (Rqc.HC.snocS x)) _
              (measurable_const.mul (hg.comp Rqc.HC.measurable_snocS)),
            lintegral_const_mul (f := fun x => g (Rqc.HC.snocS x)) _ (hg.comp Rqc.HC.measurable_snocS),
            abs_of_pos (pow_pos hs k), ENNReal.ofReal_mul (Real.exp_pos _).le]
          ring
    _ = (∫⁻ s in Ioi (0 : ℝ), h s * ENNReal.ofReal (Real.exp (-s) * s ^ k)) * I := by
        rw [lintegral_indicator measurableSet_Ioi, lintegral_mul_const]
        exact hh.mul (Measurable.ennreal_ofReal ((Real.measurable_exp.comp measurable_neg).mul
          (measurable_id.pow_const k)))

/-- `E ∏ e_i^{a_i} = ∏ a_i!` for i.i.d. `Exp(1)` (`Rqc.HC.lintegral_pi_prod`, `Rqc.HC.lintegral_gamma_nat`) -/
theorem lintegral_prod_pow_expLaw (k : ℕ) (a : Fin (k + 1) → ℕ) :
    ∫⁻ e, ∏ i, ENNReal.ofReal (e i ^ a i) ∂(Measure.pi fun _ : Fin (k + 1) => Rqc.HC.expLaw)
      = ∏ i, ((a i).factorial : ℝ≥0∞) := by
  rw [Rqc.HC.lintegral_pi_prod Rqc.HC.expLaw (k + 1) (fun i t => ENNReal.ofReal (t ^ a i))
    (fun i => (measurable_id.pow_const _).ennreal_ofReal)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Rqc.HC.expLaw, lintegral_withDensity_eq_lintegral_mul _ Rqc.HC.measurable_expDens
    (g := fun t => ENNReal.ofReal (t ^ a i)) (measurable_id.pow_const _).ennreal_ofReal]
  have hpt : ∀ t : ℝ, (Rqc.HC.expDens * fun t => ENNReal.ofReal (t ^ a i)) t
      = (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t) * t ^ a i)) t := by
    intro t
    by_cases ht : t ∈ Ici (0 : ℝ)
    · simp only [Pi.mul_apply, Rqc.HC.expDens, indicator_of_mem ht, ENNReal.ofReal_mul (Real.exp_pos _).le]
    · simp only [Pi.mul_apply, Rqc.HC.expDens, indicator_of_notMem ht, zero_mul]
  simp_rw [hpt]
  rw [lintegral_indicator measurableSet_Ici, ← setLIntegral_congr Ioi_ae_eq_Ici,
    Rqc.HC.lintegral_gamma_nat]

/-- **Dirichlet moments**: for `V` Haar on `U(k+1)` and `w = (|V₀ᵢ|²)ᵢ`,
`E ∏ w_i^{a_i} = k! ∏ a_i! / (k + Σ a_i)!` -/
theorem dirichlet_moment (k : ℕ) (a : Fin (k + 1) → ℕ) :
    ∫ V, ∏ i, Rqc.HC.rowNormSq V i ^ a i ∂Rqc.haarU
      = (k.factorial : ℝ) * (∏ i, ((a i).factorial : ℝ)) / ((k + ∑ i, a i).factorial : ℝ) := by
  set K := ∑ i, a i with hK
  set g : (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (∏ i, x i ^ a i) with hg
  have hgm : Measurable g :=
    (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _).ennreal_ofReal
  set I := ∫⁻ x in Rqc.HC.simplexSet k, g (Rqc.HC.snocS x) with hI
  -- the Haar side
  have hA : ∫⁻ V, g (Rqc.HC.rowNormSq V) ∂Rqc.haarU = (k.factorial : ℝ≥0∞) * I :=
    Rqc.HC.lintegral_rowNormSq_haar k g hgm
  -- the exponential side
  have hB := lintegral_radial_nrm_expLaw k (fun s => ENNReal.ofReal (s ^ K))
    (measurable_id.pow_const _).ennreal_ofReal g hgm
  have hrad : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ K) * ENNReal.ofReal (Real.exp (-s) * s ^ k)
      = ((k + K).factorial : ℝ≥0∞) := by
    rw [← Rqc.HC.lintegral_gamma_nat (k + K)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hs) _)]
    congr 1
    ring
  have hlhs : ∫⁻ e, ENNReal.ofReal ((∑ i, e i) ^ K) * g (Rqc.HC.nrm e)
        ∂(Measure.pi fun _ : Fin (k + 1) => Rqc.HC.expLaw)
      = ∫⁻ e, ∏ i, ENNReal.ofReal (e i ^ a i) ∂(Measure.pi fun _ : Fin (k + 1) => Rqc.HC.expLaw) := by
    have hprod : Measurable fun y : Fin (k + 1) → ℝ => ∏ i, Rqc.HC.expDens (y i) :=
      Finset.measurable_prod _ fun i _ => Rqc.HC.measurable_expDens.comp (measurable_pi_apply i)
    rw [Rqc.HC.pi_expLaw, lintegral_withDensity_eq_lintegral_mul _ hprod
        (g := fun e => ENNReal.ofReal ((∑ i, e i) ^ K) * g (Rqc.HC.nrm e))
        (((Finset.measurable_sum _ fun i _ => measurable_pi_apply i).pow_const _).ennreal_ofReal.mul
          (hgm.comp Rqc.HC.measurable_nrm)),
      lintegral_withDensity_eq_lintegral_mul _ hprod
        (g := fun e => ∏ i, ENNReal.ofReal (e i ^ a i))
        (Finset.measurable_prod _ fun i _ => ((measurable_pi_apply i).pow_const _).ennreal_ofReal)]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    by_cases hy : ∀ i, 0 ≤ y i
    · congr 1
      set S := ∑ i, y i with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hy i
      have hmul : ∀ i, S * (y i / S) = y i := by
        intro i
        by_cases h0 : S = 0
        · have : y i = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hy j)).1 h0 i (Finset.mem_univ _)
          simp [this]
        · exact mul_div_cancel₀ _ h0
      simp only [hg, Rqc.HC.nrm]
      rw [← hS, ← ENNReal.ofReal_mul (pow_nonneg hS0 _), ← ENNReal.ofReal_prod_of_nonneg
          (fun i _ => pow_nonneg (hy i) _), hK, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      simp_rw [← mul_pow, hmul]
    · push Not at hy
      obtain ⟨i, hi⟩ := hy
      have : Rqc.HC.expDens (y i) = 0 := indicator_of_notMem (show y i ∉ Ici 0 by simpa using hi) _
      rw [Finset.prod_eq_zero (Finset.mem_univ i) this, zero_mul, zero_mul]
  rw [hlhs, lintegral_prod_pow_expLaw, hrad] at hB
  -- `I = ∏ a! / (k+K)!`
  have hIeq : I = (∏ i, ((a i).factorial : ℝ≥0∞)) / ((k + K).factorial : ℝ≥0∞) :=
    (ENNReal.eq_div_iff (by exact_mod_cast (Nat.factorial_pos _).ne') (ENNReal.natCast_ne_top _)).2
      hB.symm
  have hnn : 0 ≤ᵐ[Rqc.haarU] fun V : Rqc.UG (k + 1) => ∏ i, Rqc.HC.rowNormSq V i ^ a i :=
    Filter.Eventually.of_forall fun V => Finset.prod_nonneg fun i _ =>
      pow_nonneg (Complex.normSq_nonneg _) _
  rw [integral_eq_lintegral_of_nonneg_ae hnn
      ((Finset.measurable_prod _ fun i _ =>
        ((measurable_pi_apply i).comp Rqc.HC.measurable_rowNormSq).pow_const _).aestronglyMeasurable)]
  change (∫⁻ V, g (Rqc.HC.rowNormSq V) ∂Rqc.haarU).toReal = _
  rw [hA, hIeq, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_prod]
  simp only [ENNReal.toReal_natCast]
  ring

/-- `C̃₁₁ = (U diag(c) U†)₀₀ = Σ_j c_j |U₀ⱼ|²` -/
theorem Ct_zero_zero (k : ℕ) (c : Fin (k + 1) → ℝ) (U : Rqc.UG (k + 1)) :
    (HaarCubic.Ct c U 0 0).re = ∑ j, c j * Rqc.HC.rowNormSq U j := by
  simp only [HaarCubic.Ct, Rqc.cj, HaarCubic.Dm, Matrix.mul_apply,
    Matrix.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Rqc.HC.rowNormSq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, RCLike.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-! ### Sums over compositions `Σ_{|a| = n} ∏ F_j(a_j)`: multinomial expansion and the complete
homogeneous sums `h_n = Σ_{|a| = n} ∏ c^a` in terms of power sums -/

/-- `T(F; s, n) = Σ_{a ∈ piAntidiag s n} ∏_{j ∈ s} F_j(a_j)` -/
private def s4T {ι : Type*} [DecidableEq ι] (F : ι → ℕ → ℝ) (s : Finset ι) (n : ℕ) : ℝ :=
  ∑ a ∈ s.piAntidiag n, ∏ j ∈ s, F j (a j)

private lemma s4T_empty {ι : Type*} [DecidableEq ι] (F : ι → ℕ → ℝ) (n : ℕ) :
    s4T F ∅ n = if n = 0 then 1 else 0 := by
  cases n <;> simp [s4T]

private lemma s4T_cons {ι : Type*} [DecidableEq ι] (F : ι → ℕ → ℝ) (i : ι) (s : Finset ι)
    (hi : i ∉ s) (n : ℕ) :
    s4T F (Finset.cons i s hi) n = ∑ p ∈ Finset.antidiagonal n, F i p.1 * s4T F s p.2 := by
  unfold s4T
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
private lemma s4T_pow {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (s : Finset ι) (n : ℕ) :
    (∑ j ∈ s, x j) ^ n = (n.factorial : ℝ) * s4T (fun j m => x j ^ m / (m.factorial : ℝ)) s n := by
  induction s using Finset.cons_induction generalizing n with
  | empty => cases n <;> simp [s4T_empty]
  | cons i s hi ih =>
    rw [Finset.sum_cons, s4T_cons, (Commute.all _ _).add_pow', Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨p1, p2⟩ := p
    rw [Finset.mem_antidiagonal] at hp
    subst hp
    have h2 : s4T (fun j m => x j ^ m / (m.factorial : ℝ)) s p2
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
private abbrev s4H {ι : Type*} [DecidableEq ι] (c : ι → ℝ) (s : Finset ι) (n : ℕ) : ℝ :=
  s4T (fun j m => c j ^ m) s n

private lemma s4H_vals {ι : Type*} [DecidableEq ι] (c : ι → ℝ) (s : Finset ι) :
    s4H c s 0 = 1 ∧ s4H c s 1 = ∑ j ∈ s, c j ∧
      2 * s4H c s 2 = (∑ j ∈ s, c j) ^ 2 + ∑ j ∈ s, c j ^ 2 ∧
      6 * s4H c s 3 = (∑ j ∈ s, c j) ^ 3 + 3 * (∑ j ∈ s, c j) * (∑ j ∈ s, c j ^ 2)
        + 2 * ∑ j ∈ s, c j ^ 3 ∧
      24 * s4H c s 4 = (∑ j ∈ s, c j) ^ 4 + 6 * (∑ j ∈ s, c j) ^ 2 * (∑ j ∈ s, c j ^ 2)
        + 3 * (∑ j ∈ s, c j ^ 2) ^ 2 + 8 * (∑ j ∈ s, c j) * (∑ j ∈ s, c j ^ 3)
        + 6 * ∑ j ∈ s, c j ^ 4 := by
  induction s using Finset.cons_induction with
  | empty =>
    simp [s4H, s4T_empty]
  | cons i s hi ih =>
    obtain ⟨e0, e1, e2, e3, e4⟩ := ih
    simp only [s4H, s4T_cons _ i s hi, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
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
    rw [s4T_pow, s4T, Finset.mul_sum]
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
    rw [integral_const_mul, integral_const_mul, dirichlet_moment, hs, Finset.prod_div_distrib]
    have hf : ((k + 4).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hP : (∏ j, ((a j).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hv := (s4H_vals c Finset.univ).2.2.2.2
  have hp1 : ∑ j : Fin (k + 1), c j = 0 := hc0
  rw [hp1] at hv
  change 24 * (k.factorial : ℝ) / ((k + 4).factorial : ℝ) * s4H c Finset.univ 4 = _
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
    ∫ U, (HaarCubic.Ct c U 0 0).re ^ 4 ∂Rqc.haarU = h4 (k + 1) c := by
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

end Rate

import RqcLean.Haar.Basic
import ExactEntropy.Variance.AffSq
import ExactEntropy.Walk.GramSchmidt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import RqcLean.Matrix.Frobenius
import Mathlib.Analysis.Calculus.Deriv.Inv -- W4a: keeps the import closure of the old chain
import Mathlib.LinearAlgebra.Vandermonde -- W4a: keeps the import closure of the old chain

/-!
# The approximate identity on `U(d)` and uniform convergence of mollifications (P5a)

* `phi W = (1 + Re tr W / d)/2`, with `hs(W − 1)² = 4 d (1 − phi W)`; `0 ≤ phi ≤ 1`, `phi W = 1 ↔ W = 1`.
* `κn n W = phi W ^ n / ∫ phi ^ n`: a continuous probability density w.r.t. `haarU`.
* concentration: `∫_{hs(W−1) ≥ δ} κn n → 0`.
* mollification `gSm g n U = ∫ κn n W * g (W U)`: continuous, phase invariant if `g` is, converges
  uniformly to `g` and `varU (gSm g n) → varU g`.
* `ΓSm Γ n U = ∫ κn n W * Γ (W U)` satisfies `∫ (ΓSm Γ n)² ≤ ∫ Γ²`.
-/

open MeasureTheory Matrix Set Filter Topology
open Rqc

noncomputable section

namespace PoincareProof

variable {d : ℕ}

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Generalities -/

theorem int_of_cont {f : UG d → ℝ} (hf : Continuous f) : Integrable f (haarU (d := d)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem int_of_cont_prod {f : UG d × UG d → ℝ} (hf : Continuous f) :
    Integrable f ((haarU (d := d)).prod (haarU (d := d))) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem abs_integral_le_const {f : UG d → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂(haarU (d := d))| ≤ C := by
  have h := norm_integral_le_of_norm_le (μ := (haarU (d := d))) (f := f) (g := fun _ => C)
    (integrable_const C) (Filter.Eventually.of_forall fun x => by simpa using hf x)
  simpa using h

/-! ## The function `phi` -/

/-- `phi W = (1 + Re tr W / d) / 2` -/
def phi (W : UG d) : ℝ := (1 + (Matrix.trace (W : 𝕄)).re / d) / 2

theorem abs_re_trace_le (W : UG d) : |(Matrix.trace (W : 𝕄)).re| ≤ d := by
  have : (Matrix.trace (W : 𝕄)).re = ∑ i, ((W : 𝕄) i i).re := by
    simp [Matrix.trace, Complex.re_sum]
  rw [this]
  calc |∑ i, ((W : 𝕄) i i).re| ≤ ∑ i, |((W : 𝕄) i i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (Complex.abs_re_le_norm _).trans (entry_norm_bound_of_unitary W.2 i i)
    _ = d := by simp

theorem abs_div_le_one [NeZero d] (W : UG d) : |(Matrix.trace (W : 𝕄)).re / d| ≤ 1 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [abs_div, abs_of_pos hd, div_le_one hd]
  exact abs_re_trace_le W

theorem phi_nonneg [NeZero d] (W : UG d) : 0 ≤ phi W := by
  have := abs_le.mp (abs_div_le_one W)
  unfold phi; linarith [this.1]

theorem phi_le_one [NeZero d] (W : UG d) : phi W ≤ 1 := by
  have := abs_le.mp (abs_div_le_one W)
  unfold phi; linarith [this.2]

theorem phi_one [NeZero d] : phi (1 : UG d) = 1 := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp [phi, hd]

theorem continuous_phi : Continuous (phi : UG d → ℝ) := by
  unfold phi
  have : Continuous fun W : UG d => (Matrix.trace (W : 𝕄)) := continuous_coe.matrix_trace
  fun_prop

theorem hs_sub_one_sq (W : UG d) :
    Rqc.hs ((W : 𝕄) - 1) ^ 2 = 2 * d - 2 * (Matrix.trace (W : 𝕄)).re := by
  rw [Rqc.hs_sq]
  have h := Rqc.trace_conjTranspose_mul_self_eq ((W : 𝕄) - 1)
  have hW : (W : 𝕄)ᴴ * (W : 𝕄) = 1 := Matrix.mem_unitaryGroup_iff'.mp W.2
  have e : ((W : 𝕄) - 1)ᴴ * ((W : 𝕄) - 1) = (1 + 1) - (W : 𝕄)ᴴ - (W : 𝕄) := by
    simp only [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, Matrix.mul_one,
      Matrix.one_mul, hW]
    abel
  rw [e] at h
  have h2 := congrArg Complex.re h
  simp [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_conjTranspose] at h2
  linarith

theorem hs_sub_one_eq_zero_iff (W : UG d) : Rqc.hs ((W : 𝕄) - 1) = 0 ↔ W = 1 := by
  constructor
  · intro h
    have h0 : Rqc.frobSq ((W : 𝕄) - 1) = 0 := by
      rw [← Rqc.hs_sq, h]; norm_num
    unfold Rqc.frobSq at h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg ‖((W : 𝕄) - 1) i j‖).mp h0
    apply Subtype.ext
    ext i j
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖((W : 𝕄) - 1) i j‖).mp
      (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have h3 : ((W : 𝕄) - 1) i j = 0 := by simpa using h2
    have := sub_eq_zero.mp (by simpa using h3 : (W : 𝕄) i j - (1 : 𝕄) i j = 0)
    simpa using this
  · rintro rfl
    simp [Rqc.hs, Rqc.frobSq]

theorem hs_sub_one_sq_eq [NeZero d] (W : UG d) :
    Rqc.hs ((W : 𝕄) - 1) ^ 2 = 4 * d * (1 - phi W) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [hs_sub_one_sq]; unfold phi; field_simp; ring

theorem phi_eq_one_iff [NeZero d] (W : UG d) : phi W = 1 ↔ W = 1 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [← hs_sub_one_eq_zero_iff]
  have h := hs_sub_one_sq_eq W
  constructor
  · intro h1; rw [h1] at h; simpa using h
  · intro h1; rw [h1] at h
    have : 4 * (d : ℝ) * (1 - phi W) = 0 := by rw [← h]; norm_num
    rcases mul_eq_zero.mp this with h2 | h2
    · linarith
    · linarith

theorem continuous_hs_sub_one : Continuous fun W : UG d => Rqc.hs ((W : 𝕄) - 1) := by
  unfold Rqc.hs Rqc.frobSq
  refine Continuous.sqrt (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  have : Continuous fun W : UG d => ((W : 𝕄) - 1) i j :=
    (continuous_coe.sub continuous_const).matrix_elem i j
  exact this.norm.pow 2

theorem hs_mul_sub (W U : UG d) :
    Rqc.hs (((W * U : UG d) : 𝕄) - (U : 𝕄)) = Rqc.hs ((W : 𝕄) - 1) := by
  have : ((W * U : UG d) : 𝕄) - (U : 𝕄) = ((W : 𝕄) - 1) * (U : 𝕄) := by
    simp [sub_mul]
  unfold Rqc.hs
  rw [this, Rqc.frobSq_mul_right U.2]

/-! ## The kernel -/

/-- normalising constant -/
def Zn (d n : ℕ) : ℝ := ∫ W : UG d, phi W ^ n ∂haarU

/-- the approximate identity `κn n W = phi W ^ n / ∫ phi ^ n` -/
def κn (n : ℕ) (W : UG d) : ℝ := phi W ^ n / Zn d n

theorem continuous_phi_pow (n : ℕ) : Continuous fun W : UG d => phi W ^ n := continuous_phi.pow n

theorem Zn_pos [NeZero d] (n : ℕ) : 0 < (Zn d n : ℝ) := by
  unfold Zn
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : UG d))
    (continuous_phi_pow n) (HasCompactSupport.of_compactSpace _)
    (fun W => pow_nonneg (phi_nonneg W) n) ?_
  simp [phi_one]

theorem κn_nonneg [NeZero d] (n : ℕ) (W : UG d) : 0 ≤ κn n W :=
  div_nonneg (pow_nonneg (phi_nonneg W) n) (Zn_pos (d := d) n).le

theorem continuous_κn (n : ℕ) : Continuous (κn n : UG d → ℝ) :=
  (continuous_phi_pow n).div_const _

theorem integral_κn [NeZero d] (n : ℕ) : ∫ W : UG d, κn n W ∂haarU = 1 := by
  unfold κn
  rw [integral_div]
  exact div_self (Zn_pos (d := d) n).ne'

/-! ## Concentration -/

theorem concentration [NeZero d] {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => ∫ W in {W : UG d | δ ≤ Rqc.hs ((W : 𝕄) - 1)}, κn n W ∂haarU)
      atTop (𝓝 0) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set S : Set (UG d) := {W | δ ≤ Rqc.hs ((W : 𝕄) - 1)} with hS
  have hSm : MeasurableSet S := (isClosed_le continuous_const continuous_hs_sub_one).measurableSet
  set η : ℝ := min (δ ^ 2 / (4 * d)) 1 with hη
  have hη0 : 0 < η := lt_min (by positivity) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hη2 : η ≤ δ ^ 2 / (4 * d) := min_le_left _ _
  -- phi ≤ 1 - η on S
  have hphiS : ∀ W ∈ S, phi W ≤ 1 - η := by
    intro W hW
    have h1 := hs_sub_one_sq_eq W
    have h2 : δ ^ 2 ≤ Rqc.hs ((W : 𝕄) - 1) ^ 2 := pow_le_pow_left₀ hδ.le hW 2
    have h3 : δ ^ 2 / (4 * d) ≤ 1 - phi W := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  -- open set A around 1
  set c : ℝ := 1 - η / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set A : Set (UG d) := {W | c < phi W} with hA
  have hAo : IsOpen A := isOpen_lt continuous_const continuous_phi
  have hA1 : (1 : UG d) ∈ A := by
    show c < phi 1
    rw [phi_one, hc]; linarith
  have hmpos : 0 < (haarU (d := d)).real A := by
    have := hAo.measure_pos (haarU (d := d)) ⟨1, hA1⟩
    exact ENNReal.toReal_pos this.ne' (measure_ne_top _ _)
  set m : ℝ := (haarU (d := d)).real A with hm
  -- lower bound on Zn
  have hZ : ∀ n : ℕ, c ^ n * m ≤ Zn d n := by
    intro n
    have h1 : ∫ _ in A, c ^ n ∂(haarU (d := d)) ≤ ∫ W in A, phi W ^ n ∂(haarU (d := d)) :=
      setIntegral_mono_on (integrable_const _).integrableOn
        (int_of_cont (continuous_phi_pow n)).integrableOn hAo.measurableSet
        fun W hW => pow_le_pow_left₀ hc0.le (le_of_lt hW) n
    have h2 : ∫ W in A, phi W ^ n ∂(haarU (d := d)) ≤ Zn d n :=
      setIntegral_le_integral (int_of_cont (continuous_phi_pow n))
        (Filter.Eventually.of_forall fun W => pow_nonneg (phi_nonneg W) n)
    rw [setIntegral_const, smul_eq_mul] at h1
    linarith
  -- upper bound on numerator
  have hN : ∀ n : ℕ, ∫ W in S, phi W ^ n ∂(haarU (d := d)) ≤ (1 - η) ^ n := by
    intro n
    have h1 : ∫ W in S, phi W ^ n ∂(haarU (d := d)) ≤ ∫ _ in S, (1 - η) ^ n ∂(haarU (d := d)) :=
      setIntegral_mono_on (int_of_cont (continuous_phi_pow n)).integrableOn
        (integrable_const _).integrableOn hSm
        fun W hW => pow_le_pow_left₀ (phi_nonneg W) (hphiS W hW) n
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 : (haarU (d := d)).real S ≤ 1 := by
      have := measureReal_le_one (μ := (haarU (d := d))) (s := S)
      exact this
    have h3 : 0 ≤ (1 - η) ^ n := pow_nonneg (by linarith) n
    nlinarith
  -- squeeze
  set r : ℝ := (1 - η) / c with hr
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hc0.le
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hc0, hc]; linarith
  have hlim : Tendsto (fun n : ℕ => r ^ n / m) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).div_const m
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => ?_) (fun n => ?_)
  · exact setIntegral_nonneg hSm fun W _ => κn_nonneg n W
  · show ∫ W in S, κn n W ∂(haarU (d := d)) ≤ r ^ n / m
    have e : ∫ W in S, κn n W ∂(haarU (d := d)) =
        (∫ W in S, phi W ^ n ∂(haarU (d := d))) / Zn d n := by
      unfold κn; rw [integral_div]
    rw [e]
    have hcn : 0 < c ^ n * m := by positivity
    have hZp := Zn_pos (d := d) n
    calc (∫ W in S, phi W ^ n ∂(haarU (d := d))) / Zn d n
        ≤ (1 - η) ^ n / Zn d n := div_le_div_of_nonneg_right (hN n) hZp.le
      _ ≤ (1 - η) ^ n / (c ^ n * m) :=
          div_le_div_of_nonneg_left (pow_nonneg (by linarith) n) hcn (hZ n)
      _ = r ^ n / m := by
          rw [hr, div_pow]; field_simp

/-! ## Mollification -/

/-- `gSm g n U = ∫ κn n W * g (W U) dW` -/
def gSm (g : UG d → ℝ) (n : ℕ) (U : UG d) : ℝ := ∫ W, κn n W * g (W * U) ∂haarU

/-- `ΓSm Γ n U = ∫ κn n W * Γ (W U) dW` -/
def ΓSm (Γ : UG d → ℝ) (n : ℕ) (U : UG d) : ℝ := ∫ W, κn n W * Γ (W * U) ∂haarU

theorem continuous_gSm {g : UG d → ℝ} (hg : Continuous g) (n : ℕ) : Continuous (gSm g n) := by
  have h := continuous_parametric_integral_of_continuous (μ := haarU (d := d))
    (f := fun (U W : UG d) => κn n W * g (W * U)) ?_ isCompact_univ
  · simp only [Measure.restrict_univ] at h; exact h
  · exact ((continuous_κn n).comp continuous_snd).mul
      (hg.comp (continuous_snd.mul continuous_fst))

theorem continuous_ΓSm {Γ : UG d → ℝ} (hΓ : Continuous Γ) (n : ℕ) : Continuous (ΓSm Γ n) :=
  continuous_gSm hΓ n

/-- phase invariance is inherited by the mollification -/
theorem gSm_phase {g : UG d → ℝ}
    (hph : ∀ (u v : UG d) (z : ℂ), (v : 𝕄) = z • (u : 𝕄) → g v = g u) (n : ℕ)
    (u v : UG d) (z : ℂ) (h : (v : 𝕄) = z • (u : 𝕄)) : gSm g n v = gSm g n u := by
  unfold gSm
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  show κn n W * g (W * v) = κn n W * g (W * u)
  congr 1
  apply hph
  show ((W : 𝕄) * (v : 𝕄)) = z • ((W : 𝕄) * (u : 𝕄))
  rw [h, Matrix.mul_smul]

/-- neighbourhoods of `1` contain `hs`-balls -/
theorem exists_hs_ball [NeZero d] {u : Set (UG d)} (hu : IsOpen u) (h1 : (1 : UG d) ∈ u) :
    ∃ δ > 0, ∀ W : UG d, Rqc.hs ((W : 𝕄) - 1) < δ → W ∈ u := by
  by_cases hne : (uᶜ).Nonempty
  · obtain ⟨W0, hW0, hmin⟩ := (hu.isClosed_compl.isCompact).exists_isMinOn hne
      continuous_hs_sub_one.continuousOn
    have hpos : 0 < Rqc.hs ((W0 : 𝕄) - 1) := by
      rcases (Rqc.hs_nonneg _).lt_or_eq with h | h
      · exact h
      · exfalso
        have := (hs_sub_one_eq_zero_iff W0).mp h.symm
        exact hW0 (this ▸ h1)
    refine ⟨_, hpos, fun W hW => ?_⟩
    by_contra hWu
    have := hmin hWu
    simp only [Set.mem_ofPred_eq] at this
    linarith
  · refine ⟨1, one_pos, fun W _ => ?_⟩
    by_contra hWu
    exact hne ⟨W, hWu⟩

theorem exists_delta [NeZero d] {g : UG d → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ W U : UG d, Rqc.hs ((W : 𝕄) - 1) < δ → |g (W * U) - g U| < ε := by
  set N : Set (UG d × UG d) := {p | |g (p.1 * p.2) - g p.2| < ε} with hN
  have hNo : IsOpen N := isOpen_lt
    (by fun_prop : Continuous fun p : UG d × UG d => |g (p.1 * p.2) - g p.2|) continuous_const
  have hsub : ({1} : Set (UG d)) ×ˢ (univ : Set (UG d)) ⊆ N := by
    rintro ⟨W, U⟩ ⟨hW, -⟩
    have : W = 1 := hW
    subst this
    simp [hN, hε]
  obtain ⟨u, v, hu, -, h1u, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hNo hsub
  obtain ⟨δ, hδ, hball⟩ := exists_hs_ball hu (h1u rfl)
  refine ⟨δ, hδ, fun W U hW => ?_⟩
  have : (W, U) ∈ N := huv (Set.mk_mem_prod (hball W hW) (hv (mem_univ U)))
  exact this

theorem exists_bound {g : UG d → ℝ} (hg : Continuous g) : ∃ M, 0 ≤ M ∧ ∀ x, |g x| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨|C|, abs_nonneg _, fun x => by
    have := hC x (mem_univ x); rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self C)⟩

/-- uniform convergence of the mollifications -/
theorem gSm_uniform [NeZero d] {g : UG d → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ U, |gSm g n U - g U| ≤ ε := by
  obtain ⟨M, hM0, hM⟩ := exists_bound hg
  obtain ⟨δ, hδ, hball⟩ := exists_delta hg (half_pos hε)
  set S : Set (UG d) := {W | δ ≤ Rqc.hs ((W : 𝕄) - 1)} with hS
  have hSm : MeasurableSet S := (isClosed_le continuous_const continuous_hs_sub_one).measurableSet
  have hθ : 0 < ε / (4 * (M + 1)) := by positivity
  filter_upwards [(concentration (d := d) hδ).eventually (gt_mem_nhds hθ)] with n hn U
  have hκi : Integrable (κn n : UG d → ℝ) haarU := int_of_cont (continuous_κn n)
  have e : gSm g n U - g U = ∫ W, (κn n W * g (W * U) - κn n W * g U) ∂haarU := by
    have i1 : Integrable (fun W : UG d => κn n W * g (W * U)) haarU :=
      int_of_cont ((continuous_κn n).mul (hg.comp (continuous_id.mul continuous_const)))
    rw [integral_sub i1 (hκi.mul_const _), integral_mul_const, integral_κn, one_mul]
    rfl
  rw [e]
  set h : UG d → ℝ := fun W => κn n W * (ε / 2) + S.indicator (fun W => κn n W * (2 * M)) W
    with hh
  have hint : Integrable h haarU :=
    (hκi.mul_const _).add ((hκi.mul_const _).indicator hSm)
  have hb := norm_integral_le_of_norm_le (μ := haarU) hint
    (f := fun W => κn n W * g (W * U) - κn n W * g U)
    (Filter.Eventually.of_forall fun W => by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (κn_nonneg n W)]
      have hk := κn_nonneg n W
      by_cases hW : W ∈ S
      · have h1 : |g (W * U) - g U| ≤ 2 * M := by
          have := abs_sub (g (W * U)) (g U)
          linarith [hM (W * U), hM U]
        simp only [hh, indicator_of_mem hW]
        nlinarith [mul_le_mul_of_nonneg_left h1 hk]
      · have h1 : |g (W * U) - g U| ≤ ε / 2 :=
          (hball W U (not_le.mp hW)).le
        simp only [hh, indicator_of_notMem hW]
        nlinarith [mul_le_mul_of_nonneg_left h1 hk])
  rw [Real.norm_eq_abs] at hb
  refine hb.trans ?_
  have hI : ∫ W, h W ∂haarU = ε / 2 * 1 + 2 * M * ∫ W in S, κn n W ∂haarU := by
    simp only [hh]
    rw [integral_add (hκi.mul_const _) ((hκi.mul_const _).indicator hSm), integral_mul_const,
      integral_κn, integral_indicator hSm, integral_mul_const]
    ring
  rw [hI]
  have h3 : 2 * M * ∫ W in S, κn n W ∂haarU ≤ 2 * M * (ε / (4 * (M + 1))) :=
    mul_le_mul_of_nonneg_left hn.le (by positivity)
  have h4 : 2 * M * (ε / (4 * (M + 1))) ≤ ε / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-! ## Variance -/

/-- `Var f = ∫ (f − ∫ f)²` with respect to `haarU` -/
def varU (f : UG d → ℝ) : ℝ := ∫ U, (f U - ∫ V, f V ∂haarU) ^ 2 ∂haarU

theorem varU_diff {f h : UG d → ℝ} (hf : Continuous f) (hh : Continuous h) {ε M : ℝ}
    (hε : 0 ≤ ε) (hfh : ∀ x, |f x - h x| ≤ ε) (hM : ∀ x, |h x| ≤ M) :
    |varU f - varU h| ≤ 2 * ε * (4 * M + 2 * ε) := by
  have hm : |(∫ V, f V ∂haarU) - ∫ V, h V ∂haarU| ≤ ε := by
    rw [← integral_sub (int_of_cont hf) (int_of_cont hh)]
    exact abs_integral_le_const hfh
  have hmh : |∫ V, h V ∂haarU| ≤ M := abs_integral_le_const hM
  have hcf : Continuous fun U => (f U - ∫ V, f V ∂haarU) ^ 2 := (hf.sub continuous_const).pow 2
  have hch : Continuous fun U => (h U - ∫ V, h V ∂haarU) ^ 2 := (hh.sub continuous_const).pow 2
  unfold varU
  rw [← integral_sub (int_of_cont hcf) (int_of_cont hch)]
  refine abs_integral_le_const fun U => ?_
  set a := f U - ∫ V, f V ∂haarU
  set b := h U - ∫ V, h V ∂haarU
  have h1 : |a - b| ≤ 2 * ε := by
    have : a - b = (f U - h U) - ((∫ V, f V ∂haarU) - ∫ V, h V ∂haarU) := by simp only [a, b]; ring
    rw [this]
    calc _ ≤ |f U - h U| + |(∫ V, f V ∂haarU) - ∫ V, h V ∂haarU| := abs_sub _ _
      _ ≤ 2 * ε := by linarith [hfh U]
  have h2 : |b| ≤ 2 * M := by
    calc |b| ≤ |h U| + |∫ V, h V ∂haarU| := abs_sub _ _
      _ ≤ 2 * M := by linarith [hM U]
  have h3 : |a + b| ≤ 4 * M + 2 * ε := by
    have : a + b = (a - b) + 2 * b := by ring
    rw [this]
    calc _ ≤ |a - b| + |2 * b| := abs_add_le _ _
      _ ≤ 4 * M + 2 * ε := by rw [abs_mul]; norm_num; linarith
  have : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [this, abs_mul]
  exact mul_le_mul h1 h3 (abs_nonneg _) (by linarith)

theorem tendsto_varU_gSm [NeZero d] {g : UG d → ℝ} (hg : Continuous g) :
    Tendsto (fun n => varU (gSm g n)) atTop (𝓝 (varU g)) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K : ℝ := 2 * (4 * M + 2) with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  set ε0 : ℝ := min 1 (ε / (2 * K)) with hε0
  have hε00 : 0 < ε0 := lt_min one_pos (by positivity)
  have hε01 : ε0 ≤ 1 := min_le_left _ _
  have hε02 : ε0 ≤ ε / (2 * K) := min_le_right _ _
  filter_upwards [gSm_uniform hg hε00] with n hn
  rw [Real.dist_eq]
  have h := varU_diff (continuous_gSm hg n) hg hε00.le hn hM
  refine lt_of_le_of_lt h ?_
  have h1 : 2 * ε0 * (4 * M + 2 * ε0) ≤ ε0 * K := by
    rw [hK]; nlinarith
  have h2 : ε0 * K ≤ ε / 2 := by
    calc ε0 * K ≤ ε / (2 * K) * K := mul_le_mul_of_nonneg_right hε02 hK0.le
      _ = ε / 2 := by field_simp
  linarith

/-! ## The mollified gradient bound -/

theorem ΓSm_sq_le {Γ : UG d → ℝ} (hΓ : Continuous Γ) [NeZero d] (n : ℕ) (U : UG d) :
    ΓSm Γ n U ^ 2 ≤ ∫ W, κn n W * Γ (W * U) ^ 2 ∂haarU := by
  set a := ΓSm Γ n U with ha
  have hκ := int_of_cont (continuous_κn (d := d) n)
  have c1 : Continuous fun W : UG d => κn n W * Γ (W * U) :=
    (continuous_κn n).mul (hΓ.comp (continuous_id.mul continuous_const))
  have c2 : Continuous fun W : UG d => κn n W * Γ (W * U) ^ 2 :=
    (continuous_κn n).mul ((hΓ.comp (continuous_id.mul continuous_const)).pow 2)
  have hnn : 0 ≤ ∫ W, κn n W * (Γ (W * U) - a) ^ 2 ∂haarU :=
    integral_nonneg fun W => mul_nonneg (κn_nonneg n W) (sq_nonneg _)
  have e : (fun W => κn n W * (Γ (W * U) - a) ^ 2) =
      fun W => κn n W * Γ (W * U) ^ 2 - 2 * a * (κn n W * Γ (W * U)) + a ^ 2 * κn n W := by
    ext W; ring
  have i2 : Integrable (fun W : UG d => 2 * a * (κn n W * Γ (W * U))) haarU :=
    (int_of_cont c1).const_mul _
  have i3 : Integrable (fun W : UG d => κn n W * Γ (W * U) ^ 2 - 2 * a * (κn n W * Γ (W * U)))
      haarU := (int_of_cont c2).sub i2
  have i4 : Integrable (fun W : UG d => a ^ 2 * κn n W) haarU := hκ.const_mul _
  rw [e, integral_add i3 i4, integral_sub (int_of_cont c2) i2, integral_const_mul,
    integral_const_mul, integral_κn] at hnn
  have : ∫ W, κn n W * Γ (W * U) ∂haarU = a := rfl
  rw [this] at hnn
  nlinarith

/-- `∫ (ΓSm Γ n)² ≤ ∫ Γ²` -/
theorem int_ΓSm_sq_le [NeZero d] {Γ : UG d → ℝ} (hΓ : Continuous Γ) (n : ℕ) :
    ∫ U, ΓSm Γ n U ^ 2 ∂haarU ≤ ∫ U, Γ U ^ 2 ∂haarU := by
  have hF : Continuous fun p : UG d × UG d => κn n p.2 * Γ (p.2 * p.1) ^ 2 :=
    ((continuous_κn n).comp continuous_snd).mul
      ((hΓ.comp (continuous_snd.mul continuous_fst)).pow 2)
  have hint := int_of_cont_prod hF
  have hcont : Continuous fun U : UG d => ∫ W, κn n W * Γ (W * U) ^ 2 ∂haarU :=
    continuous_gSm (g := fun x => Γ x ^ 2) (hΓ.pow 2) n
  calc ∫ U, ΓSm Γ n U ^ 2 ∂haarU
      ≤ ∫ U, ∫ W, κn n W * Γ (W * U) ^ 2 ∂haarU ∂haarU :=
        integral_mono (int_of_cont ((continuous_ΓSm hΓ n).pow 2)) (int_of_cont hcont)
          fun U => ΓSm_sq_le hΓ n U
    _ = ∫ W, ∫ U, κn n W * Γ (W * U) ^ 2 ∂haarU ∂haarU := integral_integral_swap hint
    _ = ∫ W, κn n W * ∫ U, Γ U ^ 2 ∂haarU ∂haarU := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
        show ∫ U, κn n W * Γ (W * U) ^ 2 ∂haarU = _
        rw [integral_const_mul]
        congr 1
        exact integral_mul_left_eq_self (fun x : UG d => Γ x ^ 2) W
    _ = ∫ U, Γ U ^ 2 ∂haarU := by
        rw [integral_mul_const, integral_κn, one_mul]

end PoincareProof

#print axioms PoincareProof.int_ΓSm_sq_le
#print axioms PoincareProof.tendsto_varU_gSm

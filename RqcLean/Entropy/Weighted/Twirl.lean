import RqcLean.Entropy.Weighted.Hellinger
import RqcLean.Matrix.Positive.Factorization

/-!
# Twirling the first argument of a weighted divergence

For a group twirl `T = groupTwirl μ π`, `W ⪰ 0` and positive definite `x, y` with `Commute W y` and `y` commuting with
every `π g` (so `T y = y`), twirling only the first argument moves the twirl onto the weight, even when `W` is not
invariant (`f = drelDens`, `U_W = whell`):

* **`wdiv_groupTwirl_left_le`**: `re tr(W f(T x, y)) ≤ re tr(T W · f(x, y))`;
* **`whell_groupTwirl_left_le`**: `U_W(T x, y) ≤ U_{T W}(x, y)`.

Proof: the Lagrangian of `RqcLean/Entropy/Weighted/Divergence.lean` with the twirled argument splits over the group
(`wdLag_mint`); for each `g` the unitary moves onto the weight (`wdLag_conj_gen`, no commutation of `W` with `π g`
needed), giving the quadratic form `twQuad` with the averaged overlap weights `twOvl`; the scalar integral
representations then give `∫_g re tr((π g)ᴴ W (π g) f(x, y))`, which is `re tr(T W f(x, y))`
(`integral_re_trace_groupTwirl_mul`).
-/

noncomputable section

namespace Rqc

open Matrix MeasureTheory
open scoped ComplexOrder

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- The Lagrangian of conjugated arguments, for any unitary `U`:
`L_s(K, w; U X Uᴴ, U Y Uᴴ) = L_s(Uᴴ K U, Uᴴ w U; X, Y)`. -/
theorem wdLag_conj_gen (K w : Mat) (s : ℝ) {U : Mat} (hU : U ∈ unitaryGroup ι ℂ) (X Y : Mat) :
    wdLag K w s (U * X * Uᴴ) (U * Y * Uᴴ) = wdLag (Uᴴ * K * U) (Uᴴ * w * U) s X Y := by
  have hUU' : U * Uᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hU
  have h2 : ∀ Z : Mat, U * (Uᴴ * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hc : ∀ M Z : Mat, (M * (U * Z * Uᴴ)).trace = (Uᴴ * M * U * Z).trace := fun M Z => by
    calc (M * (U * Z * Uᴴ)).trace = ((M * U * Z) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (M * U * Z)).trace := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have m1 : Uᴴ * (K * wᴴ) * U = Uᴴ * K * U * (Uᴴ * w * U)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, h2]
  have m2 : Uᴴ * (w * wᴴ) * U = Uᴴ * w * U * (Uᴴ * w * U)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, h2]
  have m3 : Uᴴ * (wᴴ * K) * U = (Uᴴ * w * U)ᴴ * (Uᴴ * K * U) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, h2]
  have m4 : Uᴴ * (wᴴ * w) * U = (Uᴴ * w * U)ᴴ * (Uᴴ * w * U) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, h2]
  unfold wdLag
  rw [hc, hc, hc, hc, m1, m2, m3, m4]

/-- The quadratic form `Σᵢⱼ (a_i − b_j)² m_ij / (s a_i + (1 − s) b_j)` for weights `m`. -/
def twQuad {x y : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian) (m : ι → ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i, ∑ j, (hx.eigenvalues i - hy.eigenvalues j) ^ 2 /
    (s * hx.eigenvalues i + (1 - s) * hy.eigenvalues j) * m i j

theorem wdQuad_eq_twQuad {x y : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian) (K : Mat) (s : ℝ) :
    wdQuad hx hy K s = twQuad hx hy (fun i j => Complex.normSq (ovl hx hy K i j)) s := by
  unfold wdQuad twQuad
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  ring

theorem one_sub_mul_twQuad {x y : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian) (m : ι → ι → ℝ) (s : ℝ) :
    (1 - s) * twQuad hx hy m s =
      ∑ i, ∑ j, relEntKer (hx.eigenvalues i) (hy.eigenvalues j) s * m i j := by
  unfold twQuad relEntKer
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sin_sq_mul_twQuad {x y : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian) (m : ι → ι → ℝ) (θ : ℝ) :
    Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) * twQuad hx hy m (Real.sin θ ^ 2) =
      ∑ i, ∑ j, hellKer (hx.eigenvalues i) (hy.eigenvalues j) θ * m i j := by
  unfold twQuad hellKer
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem continuousOn_twQuad {x y : Mat} (hx : x.PosDef) (hy : y.PosDef) (m : ι → ι → ℝ) :
    ContinuousOn (fun s => (1 - s) * twQuad hx.isHermitian hy.isHermitian m s) (Set.uIcc 0 1) := by
  rw [show (fun s => (1 - s) * twQuad hx.isHermitian hy.isHermitian m s) = fun s => ∑ i, ∑ j,
      relEntKer (hx.isHermitian.eigenvalues i) (hy.isHermitian.eigenvalues j) s * m i j from
    funext (one_sub_mul_twQuad hx.isHermitian hy.isHermitian m)]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (continuousOn_relEntKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)).mul continuousOn_const

theorem continuous_hellTwQuad {x y : Mat} (hx : x.PosDef) (hy : y.PosDef) (m : ι → ι → ℝ) :
    Continuous (fun θ => Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) *
      twQuad hx.isHermitian hy.isHermitian m (Real.sin θ ^ 2)) := by
  rw [show (fun θ => Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) *
      twQuad hx.isHermitian hy.isHermitian m (Real.sin θ ^ 2)) = fun θ => ∑ i, ∑ j,
        hellKer (hx.isHermitian.eigenvalues i) (hy.isHermitian.eigenvalues j) θ * m i j from
    funext (sin_sq_mul_twQuad hx.isHermitian hy.isHermitian m)]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_hellKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)).mul continuous_const

/-- `∫₀¹ (1 − s) twQuad_m(s) ds = Σᵢⱼ φ(a_i, b_j) m_ij`. -/
theorem integral_one_sub_mul_twQuad {x y : Mat} (hx : x.PosDef) (hy : y.PosDef) (m : ι → ι → ℝ) :
    ∫ s in (0 : ℝ)..1, (1 - s) * twQuad hx.isHermitian hy.isHermitian m s =
      ∑ i, ∑ j, relEntFn (hx.isHermitian.eigenvalues i) (hy.isHermitian.eigenvalues j) * m i j := by
  simp_rw [one_sub_mul_twQuad hx.isHermitian hy.isHermitian m]
  have hint : ∀ i j, IntervalIntegrable (fun s => relEntKer (hx.isHermitian.eigenvalues i)
      (hy.isHermitian.eigenvalues j) s * m i j) volume 0 1 :=
    fun i j => ((continuousOn_relEntKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)).mul
      continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_finsetSum fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => hint i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_mul_const, integral_relEntKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)]
  · exact (continuousOn_finsetSum _ fun j _ =>
      (continuousOn_relEntKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)).mul continuousOn_const).intervalIntegrable

/-- `(4/π) ∫₀^{π/2} sin²θ cos²θ twQuad_m(sin²θ) dθ = Σᵢⱼ (√a_i − √b_j)² m_ij`. -/
theorem integral_sin_sq_mul_twQuad {x y : Mat} (hx : x.PosDef) (hy : y.PosDef) (m : ι → ι → ℝ) :
    4 / Real.pi * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) * twQuad hx.isHermitian hy.isHermitian m (Real.sin θ ^ 2) =
      ∑ i, ∑ j, hellFn (hx.isHermitian.eigenvalues i) (hy.isHermitian.eigenvalues j) * m i j := by
  simp_rw [sin_sq_mul_twQuad hx.isHermitian hy.isHermitian m]
  have hint : ∀ i j, IntervalIntegrable (fun θ => hellKer (hx.isHermitian.eigenvalues i)
      (hy.isHermitian.eigenvalues j) θ * m i j) volume 0 (Real.pi / 2) :=
    fun i j => ((continuous_hellKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun i _ => ?_]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_mul_const, integral_hellKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)]
    field_simp
  · exact (continuous_finsetSum _ fun j _ =>
      (continuous_hellKer (hx.eigenvalues_pos i) (hy.eigenvalues_pos j)).mul
        continuous_const).intervalIntegrable _ _

end Generic

section Twirl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

omit [Group G] [DecidableEq ι] in
theorem integral_sum_sum_const_mul {h : ι → ι → G → ℝ} (hc : ∀ i j, Continuous (h i j)) (c : ι → ι → ℝ) :
    ∫ g, ∑ i, ∑ j, c i j * h i j g ∂μ = ∑ i, ∑ j, c i j * ∫ g, h i j g ∂μ := by
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (integrable_of_cont_re (μ := μ) (hc i j)).const_mul (c i j)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  · exact integrable_of_cont_re (continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (hc i j) : Continuous fun g => c i j * h i j g))

/-- The averaged overlap weights `m_ij = ∫_g |⟨i| (π g)ᴴ K (π g) |j'⟩|² dμ`. -/
def twOvl (π : G →ₜ* unitaryGroup ι ℂ) {x y : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian) (K : Mat)
    (i j : ι) : ℝ :=
  ∫ g, Complex.normSq (ovl hx hy ((π g : Mat)ᴴ * K * (π g : Mat)) i j) ∂μ

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
theorem continuous_normSq_ovl_conj (π : G →ₜ* unitaryGroup ι ℂ) {x y : Mat} (hx : x.IsHermitian)
    (hy : y.IsHermitian) (K : Mat) (i j : ι) :
    Continuous fun g => Complex.normSq (ovl hx hy ((π g : Mat)ᴴ * K * (π g : Mat)) i j) := by
  have h := continuous_rep π
  unfold ovl
  exact Complex.continuous_normSq.comp
    (((continuous_const.matrix_mul ((h.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul h)).matrix_mul
      continuous_const).matrix_elem i j)

/-- **Pointwise bound** for the twirled first argument: `q_s(T x, y) ≤ twQuad_m(s)` with the averaged weights
`m = twOvl`, if `y` commutes with every `π g`. -/
theorem wdQuad_groupTwirl_left_le (π : G →ₜ* unitaryGroup ι ℂ) {x y : Mat} (hx : x.PosDef) (hy : y.PosDef)
    (hTx : (groupTwirl μ π x).PosDef) (hπy : ∀ g, Commute (π g : Mat) y) (K : Mat) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    wdQuad hTx.isHermitian hy.isHermitian K s ≤
      twQuad hx.isHermitian hy.isHermitian (twOvl μ π hx.isHermitian hy.isHermitian K) s := by
  have hTy : groupTwirl μ π y = y := groupTwirl_of_inRepCommutant μ (fun g => (hπy g).eq)
  obtain ⟨w, hw⟩ := exists_wdLag_eq_wdQuad hTx.isHermitian hy.isHermitian K s
  have e : wdLag K w s (groupTwirl μ π x) y = wdLag K w s (groupTwirl μ π x) (groupTwirl μ π y) := by rw [hTy]
  rw [← hw, e, groupTwirl_apply, groupTwirl_apply,
    wdLag_mint μ K w s (continuous_conj_rep π x) (continuous_conj_rep π y)]
  have hcont : Continuous fun g => twQuad hx.isHermitian hy.isHermitian
      (fun i j => Complex.normSq (ovl hx.isHermitian hy.isHermitian ((π g : Mat)ᴴ * K * (π g : Mat)) i j)) s := by
    unfold twQuad
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_normSq_ovl_conj π _ _ K i j)
  have hle : ∀ g, wdLag K w s ((π g : Mat) * x * (π g : Mat)ᴴ) ((π g : Mat) * y * (π g : Mat)ᴴ) ≤
      twQuad hx.isHermitian hy.isHermitian
        (fun i j => Complex.normSq (ovl hx.isHermitian hy.isHermitian ((π g : Mat)ᴴ * K * (π g : Mat)) i j)) s := by
    intro g
    rw [wdLag_conj_gen K w s (π g).2, ← wdQuad_eq_twQuad]
    exact wdLag_le_wdQuad hx hy hs _ _
  calc ∫ g, wdLag K w s ((π g : Mat) * x * (π g : Mat)ᴴ) ((π g : Mat) * y * (π g : Mat)ᴴ) ∂μ
      ≤ ∫ g, twQuad hx.isHermitian hy.isHermitian
          (fun i j => Complex.normSq (ovl hx.isHermitian hy.isHermitian ((π g : Mat)ᴴ * K * (π g : Mat)) i j)) s ∂μ :=
        integral_mono (integrable_of_cont_re (continuous_wdLag K w s (continuous_conj_rep π x)
          (continuous_conj_rep π y))) (integrable_of_cont_re hcont) hle
    _ = _ := by
        unfold twQuad twOvl
        exact integral_sum_sum_const_mul μ (fun i j => continuous_normSq_ovl_conj π _ _ K i j) _

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- `∫_g re tr((π g)ᴴ W (π g) M) dμ = re tr(T W · M)`. -/
theorem integral_re_trace_groupTwirl_mul (π : G →ₜ* unitaryGroup ι ℂ) (W M : Mat) :
    ∫ g, ((π g : Mat)ᴴ * W * (π g : Mat) * M).trace.re ∂μ = (groupTwirl μ π W * M).trace.re := by
  have e : ∀ g, ((π g : Mat)ᴴ * W * (π g : Mat) * M).trace.re =
      (W * ((π g : Mat) * M * (π g : Mat)ᴴ)).trace.re := fun g => by
    congr 1
    calc ((π g : Mat)ᴴ * W * (π g : Mat) * M).trace = ((π g : Mat)ᴴ * (W * (π g : Mat) * M)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (W * (π g : Mat) * M * (π g : Mat)ᴴ).trace := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  simp_rw [e]
  rw [← re_trace_mul_mint μ W (continuous_conj_rep π M), ← groupTwirl_apply, trace_groupTwirl_mul]

/-- `∫_g Σᵢⱼ c(a_i, b_j) |⟨i|(π g)ᴴ K (π g)|j'⟩|² = re tr(T(K K) · B)` whenever, for every Hermitian `K'`
commuting with `y`, `re tr(K' K' B) = Σᵢⱼ c(a_i, b_j) |⟨i|K'|j'⟩|²`. -/
theorem sum_twOvl_eq (π : G →ₜ* unitaryGroup ι ℂ) {x y K : Mat} (hx : x.IsHermitian) (hy : y.IsHermitian)
    (hK : Kᴴ = K) (hKy : Commute K y) (hπy : ∀ g, Commute (π g : Mat) y) (c : ℝ → ℝ → ℝ) (B : Mat)
    (hsum : ∀ K' : Mat, K'ᴴ = K' → Commute K' y →
      (K' * K' * B).trace.re = ∑ i, ∑ j, c (hx.eigenvalues i) (hy.eigenvalues j) * Complex.normSq (ovl hx hy K' i j)) :
    ∑ i, ∑ j, c (hx.eigenvalues i) (hy.eigenvalues j) * twOvl μ π hx hy K i j =
      (groupTwirl μ π (K * K) * B).trace.re := by
  unfold twOvl
  rw [← integral_sum_sum_const_mul μ (fun i j => continuous_normSq_ovl_conj π hx hy K i j),
    ← integral_re_trace_groupTwirl_mul μ π]
  congr 1
  funext g
  set U : Mat := (π g : Mat)
  have hUU' : U * Uᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup (π g).2
  have h2 : ∀ Z : Mat, U * (Uᴴ * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hUy : Commute Uᴴ y := by
    have h := congrArg conjTranspose (hπy g).eq
    rw [conjTranspose_mul, conjTranspose_mul, hy.eq] at h
    exact h.symm
  have hKg : (Uᴴ * K * U)ᴴ = Uᴴ * K * U := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hK, Matrix.mul_assoc]
  have hKgy : Commute (Uᴴ * K * U) y := (hUy.mul_left hKy).mul_left (hπy g)
  have hKK : Uᴴ * K * U * (Uᴴ * K * U) = Uᴴ * (K * K) * U := by simp only [Matrix.mul_assoc, h2]
  rw [← hKK, hsum _ hKg hKgy]

/-- **Twirl of the first argument, divergence form**: for `W ⪰ 0`, `x, y ≻ 0`, `Commute W y` and `y` commuting
with every `π g`, `re tr(W f(T x, y)) ≤ re tr(T W · f(x, y))`. -/
theorem wdiv_groupTwirl_left_le (π : G →ₜ* unitaryGroup ι ℂ) {W x y : Mat} (hW : W.PosSemidef)
    (hx : x.PosDef) (hy : y.PosDef) (hWy : Commute W y) (hπy : ∀ g, Commute (π g : Mat) y) :
    (W * drelDens (groupTwirl μ π x) y).trace.re ≤ (groupTwirl μ π W * drelDens x y).trace.re := by
  obtain ⟨K, hK, hKK, hKc⟩ := exists_hermitian_sqrt hW
  have hTx : (groupTwirl μ π x).PosDef :=
    posDef_map_of_unital (groupTwirl μ π) (fun Y hY => posSemidef_groupTwirl μ π hY) (groupTwirl_one μ π) hx
  rw [← hKK, re_trace_mul_drelDens_eq_integral hTx hy hK (hKc _ hWy)]
  calc ∫ s in (0 : ℝ)..1, (1 - s) * wdQuad hTx.isHermitian hy.isHermitian K s
      ≤ ∫ s in (0 : ℝ)..1, (1 - s) * twQuad hx.isHermitian hy.isHermitian
          (twOvl μ π hx.isHermitian hy.isHermitian K) s :=
        intervalIntegral.integral_mono_on zero_le_one (continuousOn_wdQuad hTx hy K).intervalIntegrable
          (continuousOn_twQuad hx hy _).intervalIntegrable fun s hs =>
            mul_le_mul_of_nonneg_left (wdQuad_groupTwirl_left_le μ π hx hy hTx hπy K hs) (by linarith [hs.2])
    _ = _ := by
        rw [integral_one_sub_mul_twQuad hx hy]
        exact sum_twOvl_eq μ π hx.isHermitian hy.isHermitian hK (hKc _ hWy) hπy relEntFn _
          fun K' hK' hK'y => re_trace_mul_drelDens_eq_sum hx.isHermitian hy.isHermitian hK' hK'y

/-- **Twirl of the first argument, Hellinger form**: for `W ⪰ 0`, `x, y ≻ 0`, `Commute W y` and `y` commuting
with every `π g`, `U_W(T x, y) ≤ U_{T W}(x, y)`. -/
theorem whell_groupTwirl_left_le (π : G →ₜ* unitaryGroup ι ℂ) {W x y : Mat} (hW : W.PosSemidef)
    (hx : x.PosDef) (hy : y.PosDef) (hWy : Commute W y) (hπy : ∀ g, Commute (π g : Mat) y) :
    whell W (groupTwirl μ π x) y ≤ whell (groupTwirl μ π W) x y := by
  obtain ⟨K, hK, hKK, hKc⟩ := exists_hermitian_sqrt hW
  have hTx : (groupTwirl μ π x).PosDef :=
    posDef_map_of_unital (groupTwirl μ π) (fun Y hY => posSemidef_groupTwirl μ π hY) (groupTwirl_one μ π) hx
  unfold whell
  rw [← hKK, re_trace_whell_eq_integral hTx hy hK (hKc _ hWy)]
  calc 4 / Real.pi * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) *
        wdQuad hTx.isHermitian hy.isHermitian K (Real.sin θ ^ 2)
      ≤ 4 / Real.pi * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) *
        twQuad hx.isHermitian hy.isHermitian (twOvl μ π hx.isHermitian hy.isHermitian K) (Real.sin θ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ four_div_pi_nonneg
        refine intervalIntegral.integral_mono_on (by positivity)
          ((continuous_hellQuad hTx hy K).intervalIntegrable _ _)
          ((continuous_hellTwQuad hx hy _).intervalIntegrable _ _) fun θ _ => ?_
        have hs := sin_sq_mem_Icc θ
        exact mul_le_mul_of_nonneg_left (wdQuad_groupTwirl_left_le μ π hx hy hTx hπy K hs)
          (mul_nonneg hs.1 (by linarith [hs.2]))
    _ = _ := by
        rw [integral_sin_sq_mul_twQuad hx hy]
        exact sum_twOvl_eq μ π hx.isHermitian hy.isHermitian hK (hKc _ hWy) hπy hellFn _
          fun K' hK' hK'y => re_trace_whell_eq_sum hx.isHermitian hy.isHermitian hK' hK'y

end Twirl

end Rqc

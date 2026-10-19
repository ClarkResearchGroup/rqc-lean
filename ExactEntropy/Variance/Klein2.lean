import ExactEntropy.Variance.Klein
import ExactEntropy.Variance.AffSq
import ExactEntropy.Variance.Spectral
import ExactEntropy.Variance.Pointwise
import ExactEntropy.Walk.Moments

/-!
# The two-sided Klein bound and `G = |∇_aff S|²` (plan §0(b))

* `Gm X`: `G` of the normalised state `X / tr X`, `Σ ρᵢ² (log ρᵢ + S)²` with `ρᵢ = λᵢ/Σλ`
  (`0` off the Hermitian matrices); `Gm_of_isHermitian` identifies it with `Pointwise.G` on the
  normalised eigenvalue vector (`normEig`), and `normEig_pos`, `normEig_sum` give the hypotheses of
  the `Pointwise` bounds; `Sm_eq_Sent` is the matching statement for `Sm`.
* `Gm_nonneg`, `Gm_spectral`;
* `Gm_eq_specSum`: `Gm` through unnormalised spectral sums (for PD `X`), whence
  `continuousOn_Gm` (on `specIn a b`, `0 < a`), `continuous_Gm_comp`, `continuous_Gm_X`.
* `klein2`: for `X, X' ≻ 0`, `Sm X' − Sm X ≤ √(Gm X · affSq X (X' − X)) · tr X / tr X'`,
  and `klein2_symm` (roles swapped).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Definition of `Gm` -/

/-- normalised eigenvalue vector `λᵢ / Σ λ` -/
def normEig {X : Mat} (hX : X.IsHermitian) : Fin d → ℝ :=
  fun i => hX.eigenvalues i / ∑ j, hX.eigenvalues j

/-- `G` of the normalised state `X / tr X` (`0` if `X` is not Hermitian) -/
def Gm (X : Mat) : ℝ :=
  if h : X.IsHermitian then Pointwise.G (normEig h) else 0

theorem Gm_of_isHermitian {X : Mat} (hX : X.IsHermitian) : Gm X = Pointwise.G (normEig hX) := by
  simp [Gm, hX]

theorem entVec_eq_Sent (lam : Fin d → ℝ) :
    entVec lam = Pointwise.Sent (fun i => lam i / ∑ j, lam j) := rfl

theorem Sm_eq_Sent {X : Mat} (hX : X.IsHermitian) : Sm X = Pointwise.Sent (normEig hX) := by
  rw [Sm_of_isHermitian hX]; rfl

theorem normEig_pos {X : Mat} (hX : X.PosDef) (i : Fin d) : 0 < normEig hX.1 i := by
  have hp := hX.eigenvalues_pos
  exact div_pos (hp i) (Finset.sum_pos (fun j _ => hp j) ⟨i, Finset.mem_univ _⟩)

theorem normEig_sum {X : Mat} (hX : X.PosDef) (hd : 0 < d) : ∑ i, normEig hX.1 i = 1 := by
  have hp := hX.eigenvalues_pos
  have hc : 0 < ∑ j, hX.1.eigenvalues j :=
    Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  unfold normEig
  rw [← Finset.sum_div, div_self hc.ne']

theorem Gm_nonneg (X : Mat) : 0 ≤ Gm X := by
  unfold Gm
  split_ifs
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact le_rfl

theorem Gm_spectral : IsSpectral (Gm (d := d)) := by
  intro Q hQ X
  by_cases hX : X.IsHermitian
  · have hY := (isHermitian_conj_iff hQ X).mpr hX
    rw [Gm_of_isHermitian hX, Gm_of_isHermitian hY]
    unfold normEig
    rw [(hY.eigenvalues_eq_eigenvalues_iff hX).mpr (charpoly_conj hQ X)]
  · have hY : ¬ (Q * X * Qᴴ).IsHermitian := fun h => hX ((isHermitian_conj_iff hQ X).mp h)
    simp [Gm, hX, hY]

/-! ## `Gm` through spectral sums, continuity -/

/-- vector identity: for `l > 0`, `c = Σ l > 0`, `m = Σ l log l / c`,
`G(l/c) = (Σ l² log² l − 2 m Σ l² log l + m² Σ l²)/c²`. -/
theorem G_normalise (l : Fin d → ℝ) (hl : ∀ i, 0 < l i) (hc : 0 < ∑ j, l j) :
    Pointwise.G (fun i => l i / ∑ j, l j) =
      ((∑ i, l i ^ 2 * Real.log (l i) ^ 2)
        - 2 * ((∑ i, l i * Real.log (l i)) / ∑ j, l j) * (∑ i, l i ^ 2 * Real.log (l i))
        + ((∑ i, l i * Real.log (l i)) / ∑ j, l j) ^ 2 * (∑ i, l i ^ 2)) / (∑ j, l j) ^ 2 := by
  set c := ∑ j, l j with hcdef
  set m := (∑ i, l i * Real.log (l i)) / c with hm
  have hlog : ∀ i, Real.log (l i / c) = Real.log (l i) - Real.log c := fun i =>
    Real.log_div (hl i).ne' hc.ne'
  have hS : Pointwise.Sent (fun i => l i / c) = Real.log c - m := by
    unfold Pointwise.Sent
    simp_rw [hlog]
    have : ∑ i, l i / c * (Real.log (l i) - Real.log c)
        = (∑ i, l i * Real.log (l i)) / c - (∑ i, l i) / c * Real.log c := by
      rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, ← hcdef, div_self hc.ne', hm]; ring
  unfold Pointwise.G
  rw [hS]
  simp_rw [hlog]
  have hq : ∀ i, (l i / c) ^ 2 * (Real.log (l i) - Real.log c + (Real.log c - m)) ^ 2
      = (l i ^ 2 * Real.log (l i) ^ 2 - 2 * m * (l i ^ 2 * Real.log (l i)) + m ^ 2 * l i ^ 2)
        / c ^ 2 := fun i => by
    field_simp; ring
  simp_rw [hq]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]

/-- `Gm` through (unnormalised) spectral sums, for `X ≻ 0` -/
theorem Gm_eq_specSum {X : Mat} (hX : X.PosDef) :
    Gm X =
      (Spectral.specSum (fun x => x ^ 2 * Real.log x ^ 2) X
        - 2 * (Spectral.specSum (fun x => x * Real.log x) X / Spectral.specSum id X)
            * Spectral.specSum (fun x => x ^ 2 * Real.log x) X
        + (Spectral.specSum (fun x => x * Real.log x) X / Spectral.specSum id X) ^ 2
            * Spectral.specSum (fun x => x ^ 2) X) / Spectral.specSum id X ^ 2 := by
  rw [Gm_of_isHermitian hX.1]
  simp only [Spectral.specSum_of_isHermitian hX.1, id]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [Pointwise.G]
  · exact G_normalise _ hX.eigenvalues_pos
      (Finset.sum_pos (fun j _ => hX.eigenvalues_pos j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩)

theorem specIn_posDef {a b : ℝ} (ha : 0 < a) {X : Mat} (hX : X ∈ Spectral.specIn a b) :
    X.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hX.1, fun x hx => ?_⟩
  have h := (hX.2 x).1
  have hxx : 0 < (star x ⬝ᵥ x).re := by
    have : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr hx
    exact (Complex.pos_iff.mp this).1
  have hre : 0 < (star x ⬝ᵥ X *ᵥ x).re := lt_of_lt_of_le (mul_pos ha hxx) h
  have him : (star x ⬝ᵥ X *ᵥ x).im = 0 := by
    have := hX.1.im_star_dotProduct_mulVec_self x
    simpa using this
  exact Complex.pos_iff.mpr ⟨hre, him.symm⟩

/-- continuity of `Gm` on a spectral window `[a, b]`, `0 < a` -/
theorem continuousOn_Gm {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (Gm (d := d)) (Spectral.specIn a b) := by
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hx => lt_of_lt_of_le ha hx.1
  have clog : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun x hx => (hsub hx).ne'
  have c1 := Spectral.continuousOn_specSum (d := d) (fun x => x ^ 2 * Real.log x ^ 2)
    ((continuousOn_id.pow 2).mul (clog.pow 2))
  have c2 := Spectral.continuousOn_specSum (d := d) (fun x => x * Real.log x)
    (continuousOn_id.mul clog)
  have c3 := Spectral.continuousOn_specSum (d := d) (fun x => x ^ 2 * Real.log x)
    ((continuousOn_id.pow 2).mul clog)
  have c4 := Spectral.continuousOn_specSum (d := d) (a := a) (b := b) (fun x => x ^ 2)
    (continuousOn_id.pow 2)
  have c5 := Spectral.continuousOn_specSum (d := d) (a := a) (b := b) id continuousOn_id
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine continuousOn_const (c := (0 : ℝ)) |>.congr fun X _ => ?_
    simp [Gm, Pointwise.G]
  have hne : ∀ X ∈ (Spectral.specIn a b : Set Mat), Spectral.specSum id X ≠ 0 := by
    intro X hX
    have hP := specIn_posDef ha hX
    rw [Spectral.specSum_of_isHermitian hP.1]
    exact (Finset.sum_pos (fun j _ => hP.eigenvalues_pos j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩).ne'
  have hm := c2.div c5 hne
  refine ((c1.sub (((continuousOn_const (c := (2 : ℝ))).mul hm).mul c3)).add ((hm.pow 2).mul c4)).div (c5.pow 2)
    (fun X hX => pow_ne_zero 2 (hne X hX)) |>.congr fun X hX => ?_
  exact Gm_eq_specSum (specIn_posDef ha hX)

theorem continuous_Gm_comp {Ω : Type*} [TopologicalSpace Ω] {a b : ℝ} (ha : 0 < a)
    {F : Ω → Mat} (hF : Continuous F) (hFs : ∀ ω, F ω ∈ Spectral.specIn a b) :
    Continuous fun ω => Gm (F ω) :=
  (continuousOn_Gm ha).comp_continuous hF hFs

/-- `Gm` along the walk is continuous in the path -/
theorem continuous_Gm_X (B : Mat) (hB : IsUnit B.det) (t : ℕ) :
    Continuous fun U => Gm (Walk.X B t U) :=
  continuous_Gm_comp (Walk.winLo_pos B t) (Walk.continuous_X B t) (Walk.X_mem_specIn B hB t)

/-! ## The two-sided Klein bound -/

/-- vector form of Klein's first-order bound: with `e = μ P` (`P` doubly stochastic),
`S(μ) − S(x) ≤ −(1/Σμ) Σⱼ (eⱼ − xⱼ)(log(xⱼ/Σx) + S(x))`. -/
theorem klein_diff_vec (μ x e : Fin d → ℝ) (P : Fin d → Fin d → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hx : ∀ j, 0 < x j) (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1)
    (he : ∀ j, e j = ∑ i, μ i * P i j) (hc' : 0 < ∑ i, μ i) (hc : 0 < ∑ j, x j) :
    entVec μ - entVec x ≤
      -(1 / ∑ i, μ i) * ∑ j, (e j - x j) * (Real.log (x j / ∑ k, x k) + entVec x) := by
  set c := ∑ j, x j with hcdef
  set c' := ∑ i, μ i with hc'def
  set L : Fin d → ℝ := fun j => Real.log (x j / c) with hL
  set S := entVec x with hSdef
  have hk := klein_vec (fun i => μ i / c') (fun j => x j / c) P
    (fun i => div_nonneg (hμ i) hc'.le) (fun j => div_pos (hx j) hc) hP hrow hcol
    (by rw [← Finset.sum_div, div_self hc'.ne']) (by rw [← Finset.sum_div, div_self hc.ne'])
  have hEnt : entVec μ = -∑ i, μ i / c' * Real.log (μ i / c') := rfl
  have h3 : ∑ i, ∑ j, μ i / c' * P i j * Real.log (x j / c) = (1 / c') * ∑ j, e j * L j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hL]; field_simp
  have h1 : ∑ j, e j = c' := by
    simp_rw [he]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, mul_one]
    rfl
  have h2 : ∑ j, x j * L j = -c * S := by
    rw [hSdef, entVec, ← hcdef, neg_mul_neg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hL]; field_simp
  have hexp : ∑ j, (e j - x j) * (L j + S) = ∑ j, e j * L j + S * c' + c * S - S * c := by
    have : ∀ j, (e j - x j) * (L j + S) = e j * L j + S * e j - x j * L j - S * x j :=
      fun j => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
    ring
  show entVec μ - S ≤ -(1 / c') * ∑ j, (e j - x j) * (L j + S)
  rw [hexp, hEnt]
  rw [h3] at hk
  have : -(1 / c') * (∑ j, e j * L j + S * c' + c * S - S * c)
      = -((1 / c') * ∑ j, e j * L j) - S := by field_simp; ring
  rw [this]
  linarith

/-- Cauchy–Schwarz step: `−(1/c') Σ Eⱼ qⱼ ≤ (c/c') √(Σ Eⱼ²/xⱼ²) √(Σ σⱼ² qⱼ²)`, `σ = x/c`. -/
theorem cs_step (x E q : Fin d → ℝ) (hx : ∀ j, 0 < x j) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    -(1 / c') * ∑ j, E j * q j ≤
      c / c' * (Real.sqrt (∑ j, E j ^ 2 / x j ^ 2) *
        Real.sqrt (∑ j, (x j / c) ^ 2 * q j ^ 2)) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => -(E j / x j))
    (fun j => x j / c * q j)
  have e1 : ∑ j, -(E j / x j) * (x j / c * q j) = -(1 / c) * ∑ j, E j * q j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by field_simp [(hx j).ne']
  have e2 : ∑ j, (-(E j / x j)) ^ 2 = ∑ j, E j ^ 2 / x j ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [neg_sq, div_pow]
  have e3 : ∑ j, (x j / c * q j) ^ 2 = ∑ j, (x j / c) ^ 2 * q j ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [mul_pow]
  rw [e1, e2, e3] at hcs
  have : -(1 / c') * ∑ j, E j * q j = c / c' * (-(1 / c) * ∑ j, E j * q j) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hcs (div_nonneg hc.le hc'.le)

/-- **Two-sided Klein bound** (plan §0(b)): for `X, X' ≻ 0`,
`Sm X' − Sm X ≤ √(Gm X · affSq X (X' − X)) · tr X / tr X'`. -/
theorem klein2 {X X' : Mat} (hX : X.PosDef) (hX' : X'.PosDef) :
    Sm X' - Sm X ≤ Real.sqrt (Gm X * affSq X (X' - X)) * X.trace.re / X'.trace.re := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [Sm, entVec, Gm, Pointwise.G]
  set V : Mat := (hX.1.eigenvectorUnitary : Mat) with hVdef
  set U' : Mat := (hX'.1.eigenvectorUnitary : Mat) with hU'def
  set x := hX.1.eigenvalues with hxdef
  set μ := hX'.1.eigenvalues with hμdef
  have hV : V ∈ unitaryGroup (Fin d) ℂ := hX.1.eigenvectorUnitary.2
  have hxpos : ∀ j, 0 < x j := hX.eigenvalues_pos
  have hμpos : ∀ j, 0 < μ j := hX'.eigenvalues_pos
  have hc : 0 < ∑ j, x j := Finset.sum_pos (fun j _ => hxpos j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hc' : 0 < ∑ j, μ j := Finset.sum_pos (fun j _ => hμpos j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have htr : X.trace.re = ∑ j, x j := by
    rw [hX.1.trace_eq_sum_eigenvalues, Complex.re_sum]; rfl
  have htr' : X'.trace.re = ∑ j, μ j := by
    rw [hX'.1.trace_eq_sum_eigenvalues, Complex.re_sum]; rfl
  -- doubly stochastic overlap matrix
  set W : Mat := Vᴴ * U' with hW
  have hUU : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hUU' : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hVV : U' * star U' = 1 := Matrix.mem_unitaryGroup_iff.mp hX'.1.eigenvectorUnitary.2
  have hVV' : star U' * U' = 1 := Matrix.mem_unitaryGroup_iff'.mp hX'.1.eigenvectorUnitary.2
  have hspec' : X' = U' * diagonal (fun i => ((μ i : ℝ) : ℂ)) * star U' := spec_eq hX'.1
  have hspec : X = V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V := spec_eq hX.1
  have hconj : Vᴴ * X' * V = W * diagonal (fun i => ((μ i : ℝ) : ℂ)) * Wᴴ := by
    rw [hspec', hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  have hWW : W * Wᴴ = 1 := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U', ← Matrix.star_eq_conjTranspose U', hVV, Matrix.one_mul,
      ← Matrix.star_eq_conjTranspose, hUU']
  have hWW' : Wᴴ * W = 1 := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V, ← Matrix.star_eq_conjTranspose V, hUU, Matrix.one_mul,
      ← Matrix.star_eq_conjTranspose, hVV']
  set P : Fin d → Fin d → ℝ := fun i j => Complex.normSq (W j i) with hP
  have hcol : ∀ j, ∑ i, P i j = 1 := by
    intro j
    have h := congrArg (fun M : Mat => (M j j).re) hWW
    simp only [Matrix.one_apply_eq, Complex.one_re] at h
    rw [← h, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hrow : ∀ i, ∑ j, P i j = 1 := by
    intro i
    have h := congrArg (fun M : Mat => (M i i).re) hWW'
    simp only [Matrix.one_apply_eq, Complex.one_re] at h
    rw [← h, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.ofReal_re]
  set e : Fin d → ℝ := fun j => ((star V * X' * V) j j).re with hedef
  have he : ∀ j, e j = ∑ i, μ i * P i j := by
    intro j
    show ((Vᴴ * X' * V) j j).re = _
    rw [hconj, diag_conj_diagonal_re]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- diagonal of `Vᴴ X V`
  have hdX : star V * X * V = diagonal (fun i => ((x i : ℝ) : ℂ)) := by
    rw [hspec]
    calc star V * (V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V) * V
        = (star V * V) * diagonal (fun i => ((x i : ℝ) : ℂ)) * (star V * V) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  set E : Mat := X' - X with hEdef
  have hEre : ∀ j, ((star V * E * V) j j).re = e j - x j := by
    intro j
    rw [hEdef, Matrix.mul_sub, Matrix.sub_mul, hdX, Matrix.sub_apply, Complex.sub_re]
    simp [hedef]
  have hE : Eᴴ = E := by
    rw [hEdef, Matrix.conjTranspose_sub, hX.1.eq, hX'.1.eq]
  have haff := diag_le_affSq hV hxpos hE
  rw [← hspec] at haff
  have hdiag : ∑ j, (e j - x j) ^ 2 / x j ^ 2 ≤ affSq X E := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) haff
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [← hEre j]
    exact sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_re_le_norm _)
  -- assemble
  have hK := klein_diff_vec μ x e P (fun i => (hμpos i).le) hxpos
    (fun i j => Complex.normSq_nonneg _) hrow hcol he hc' hc
  have hCS := cs_step x (fun j => e j - x j)
    (fun j => Real.log (x j / ∑ k, x k) + entVec x) hxpos hc hc'
  have hG : Gm X = ∑ j, (x j / ∑ k, x k) ^ 2 * (Real.log (x j / ∑ k, x k) + entVec x) ^ 2 := by
    rw [Gm_of_isHermitian hX.1]; rfl
  rw [Sm_of_isHermitian hX.1, Sm_of_isHermitian hX'.1, htr, htr']
  rw [← hG] at hCS
  have hsq : Real.sqrt (∑ j, (e j - x j) ^ 2 / x j ^ 2) * Real.sqrt (Gm X)
      ≤ Real.sqrt (Gm X * affSq X E) := by
    rw [Real.sqrt_mul (Gm_nonneg X), mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiag) (Real.sqrt_nonneg _)
  calc entVec μ - entVec x
      ≤ _ := hK
    _ ≤ _ := hCS
    _ ≤ (∑ j, x j) / (∑ j, μ j) * Real.sqrt (Gm X * affSq X E) :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg hc.le hc'.le)
    _ = _ := by ring

/-- the other direction of the two-sided bound -/
theorem klein2_symm {X X' : Mat} (hX : X.PosDef) (hX' : X'.PosDef) :
    Sm X - Sm X' ≤ Real.sqrt (Gm X' * affSq X' (X - X')) * X'.trace.re / X.trace.re :=
  klein2 hX' hX

end Variance

#print axioms Variance.Gm_nonneg
#print axioms Variance.Gm_spectral
#print axioms Variance.Gm_eq_specSum
#print axioms Variance.continuousOn_Gm
#print axioms Variance.continuous_Gm_X
#print axioms Variance.klein2
#print axioms Variance.klein2_symm

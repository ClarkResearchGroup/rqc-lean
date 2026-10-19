import ExactEntropy.Route2.ResolventPath
import ExactEntropy.Route2.Gradient
import ExactEntropy.Variance.AffSq
import ExactEntropy.Variance.OneStep1

/-!
# Push-through and the Schur bound for the logarithm term (route2 plan, row `Schur`)

`route2_alt.tex`, Proposition (the logarithm term), steps 2–4.

Setting: `M` invertible, `Γ = Mᴴ M`, `C` Hermitian with `−ε ⪯ C ⪯ ε` (explicit `PosSemidef`
hypotheses), `0 ≤ ε < 1`, and the linear path `Ω_s = M Mᴴ + s • M C Mᴴ = M (1 + sC) Mᴴ`.

* `push_through : Jᴴ (J Jᴴ + u)⁻¹ = (Jᴴ J + u)⁻¹ Jᴴ`;
* `sqP`, `isqP`: `(1 + sC)^{±1/2}`, written explicitly in the eigenbasis of `C`
  (`V diag((1 + s cᵢ)^{±1/2}) Vᴴ`; no CFC square root);
* `phi_eq_sum`: in an eigenbasis of `σ̃ = (1+sC)^{1/2} Γ (1+sC)^{1/2}` (eigenvalues `λᵢ > 0`),
  `φ(s,u) = Σᵢⱼ re(Ãᵢⱼ Ẽⱼᵢ) λᵢλⱼ/((λᵢ+u)(λⱼ+u))` with `Ã`, `Ẽ` the conjugated `W`, `C`;
* `schur_bound : |∫₀^∞ φ(s,u) du| ≤ (1−ε)⁻¹ · hs W · √(re tr(ΓCΓC))` for every `s ∈ [0,1]`
  (the note has `(1 − sε)⁻¹`; we use the cruder uniform `(1−ε)⁻¹`, which is what `ptBound` needs);
* `logterm_hs_le : hs(Mᴴ(log(M(1+C)Mᴴ) − log(MMᴴ))M) ≤ (1−ε)⁻¹ √(re tr(ΓCΓC))`
  (the plan's cruder form of `c_ε √tr(ΓC′ΓC′)`; `c_ε ≤ (1−ε)⁻¹`).
-/

open Matrix MeasureTheory Set
open scoped ComplexOrder

noncomputable section

namespace Route2

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Push-through -/

/-- `Jᴴ (J Jᴴ + u)⁻¹ = (Jᴴ J + u)⁻¹ Jᴴ` -/
theorem push_through (J : Mat) (u : ℝ) (h1 : IsUnit (J * Jᴴ + u • (1 : Mat)).det)
    (h2 : IsUnit (Jᴴ * J + u • (1 : Mat)).det) :
    Jᴴ * res (J * Jᴴ) u = res (Jᴴ * J) u * Jᴴ := by
  have key : Jᴴ * (J * Jᴴ + u • (1 : Mat)) = (Jᴴ * J + u • (1 : Mat)) * Jᴴ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  unfold res
  calc Jᴴ * (J * Jᴴ + u • (1 : Mat))⁻¹
      = (Jᴴ * J + u • (1 : Mat))⁻¹ * ((Jᴴ * J + u • (1 : Mat)) * Jᴴ) * (J * Jᴴ + u • (1 : Mat))⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h2, Matrix.one_mul]
    _ = (Jᴴ * J + u • (1 : Mat))⁻¹ * (Jᴴ * ((J * Jᴴ + u • (1 : Mat)) * (J * Jᴴ + u • (1 : Mat))⁻¹)) := by
        rw [← key]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_nonsing_inv _ h1, Matrix.mul_one]

/-! ## Small helpers -/

theorem real_smul_eq (s : ℝ) (X : Mat) : s • X = (s : ℂ) • X := by
  ext i j; simp [Complex.real_smul]

theorem fr_one {U : Mat} (hU : U ∈ unitaryGroup (Fin d) ℂ) : fr U (fun _ => 1) = 1 := by
  have h : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  unfold fr
  have : diagonal (fun _ : Fin d => (((1 : ℝ) : ℝ) : ℂ)) = 1 := by simp
  rw [this, Matrix.mul_one, h]

/-- eigenvalue bounds from `−ε ⪯ C ⪯ ε` -/
theorem eig_abs_le {C : Mat} (hC : C.IsHermitian) {ε : ℝ} (hlo : (C + ε • (1 : Mat)).PosSemidef)
    (hhi : (ε • (1 : Mat) - C).PosSemidef) (i : Fin d) :
    -ε ≤ hC.eigenvalues i ∧ hC.eigenvalues i ≤ ε := by
  have h1 := (Complex.nonneg_iff.mp ((hlo.conjTranspose_mul_mul_same
    (hC.eigenvectorUnitary : Mat)).diag_nonneg (i := i))).1
  have h2 := (Complex.nonneg_iff.mp ((hhi.conjTranspose_mul_mul_same
    (hC.eigenvectorUnitary : Mat)).diag_nonneg (i := i))).1
  have e1 := eig_conj_add_smul hC ε i
  have e2 := eig_conj_smul_sub hC ε i
  rw [e1] at h1; rw [e2] at h2
  constructor <;> linarith

/-- `X ≻ 0 ⇒ ∃ a > 0, X − a ⪰ 0` -/
theorem exists_shift_psd {X : Mat} (hX : X.PosDef) :
    ∃ a : ℝ, 0 < a ∧ (X - a • (1 : Mat)).PosSemidef := by
  obtain ⟨a, b, ha, hab⟩ := Variance.posDef_mem_specIn hX
  refine ⟨a, ha, Variance.psd_of_re (hX.1.sub (isHermitian_real_smul_one a)) fun x => ?_⟩
  have h := (hab.2 x).1
  have e : (star x ⬝ᵥ ((X - a • (1 : Mat)) *ᵥ x)).re
      = (star x ⬝ᵥ X *ᵥ x).re - a * (star x ⬝ᵥ x).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  rw [e]; linarith

/-! ## Square roots of `1 + sC` in the eigenbasis of `C` -/

/-- `(1 + sC)^{1/2}` -/
def sqP {C : Mat} (hC : C.IsHermitian) (s : ℝ) : Mat :=
  fr (hC.eigenvectorUnitary : Mat) (fun i => Real.sqrt (1 + s * hC.eigenvalues i))
/-- `(1 + sC)^{-1/2}` -/
def isqP {C : Mat} (hC : C.IsHermitian) (s : ℝ) : Mat :=
  fr (hC.eigenvectorUnitary : Mat) (fun i => (Real.sqrt (1 + s * hC.eigenvalues i))⁻¹)

theorem sqP_herm {C : Mat} (hC : C.IsHermitian) (s : ℝ) : (sqP hC s)ᴴ = sqP hC s :=
  fr_conjTranspose _ _
theorem isqP_herm {C : Mat} (hC : C.IsHermitian) (s : ℝ) : (isqP hC s)ᴴ = isqP hC s :=
  fr_conjTranspose _ _

theorem sqP_mul_sqP {C : Mat} (hC : C.IsHermitian) {s : ℝ}
    (hp : ∀ i, 0 ≤ 1 + s * hC.eigenvalues i) :
    sqP hC s * sqP hC s = 1 + s • C := by
  have hU := hC.eigenvectorUnitary.2
  unfold sqP
  rw [fr_mul_fr hU]
  have e : (fun i => Real.sqrt (1 + s * hC.eigenvalues i) * Real.sqrt (1 + s * hC.eigenvalues i))
      = fun i => s * hC.eigenvalues i + 1 := by
    funext i; rw [Real.mul_self_sqrt (hp i)]; ring
  rw [e, ← fr_add_smul_one hU, ← smul_fr, ← spectral_fr hC, real_smul_eq]
  simp only [Complex.ofReal_one, one_smul]; abel

theorem sqP_mul_isqP {C : Mat} (hC : C.IsHermitian) {s : ℝ}
    (hp : ∀ i, 0 < 1 + s * hC.eigenvalues i) :
    sqP hC s * isqP hC s = 1 := by
  have hU := hC.eigenvectorUnitary.2
  unfold sqP isqP
  rw [fr_mul_fr hU]
  have e : (fun i => Real.sqrt (1 + s * hC.eigenvalues i) * (Real.sqrt (1 + s * hC.eigenvalues i))⁻¹)
      = fun _ => 1 := by
    funext i; exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hp i)).ne'
  rw [e, fr_one hU]

theorem isqP_mul_sqP {C : Mat} (hC : C.IsHermitian) {s : ℝ}
    (hp : ∀ i, 0 < 1 + s * hC.eigenvalues i) :
    isqP hC s * sqP hC s = 1 := by
  have hU := hC.eigenvectorUnitary.2
  unfold sqP isqP
  rw [fr_mul_fr hU]
  have e : (fun i => (Real.sqrt (1 + s * hC.eigenvalues i))⁻¹ * Real.sqrt (1 + s * hC.eigenvalues i))
      = fun _ => 1 := by
    funext i; exact inv_mul_cancel₀ (Real.sqrt_pos.2 (hp i)).ne'
  rw [e, fr_one hU]


/-! ## Algebraic identities -/

theorem posDef_cmul {J : Mat} (hJ : IsUnit J) : (Jᴴ * J).PosDef := by
  simpa using (PosDef.one (n := Fin d) (R := ℂ)).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hJ)

theorem posDef_mulc {J : Mat} (hJ : IsUnit J) : (J * Jᴴ).PosDef := by
  have := posDef_cmul (J := Jᴴ) ((Matrix.isUnit_conjTranspose J).mpr hJ)
  simpa using this

theorem trace_diag_formula (A E : Mat) (δ : Fin d → ℂ) :
    (A * diagonal δ * E * diagonal δ).trace = ∑ i, ∑ j, A i j * δ j * E j i * δ i := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]

theorem trace_sandwich (W C P V D : Mat) :
    (W * (P * (V * D * Vᴴ) * P) * C * (P * (V * D * Vᴴ) * P)).trace
      = ((Vᴴ * P * W * P * V) * D * (Vᴴ * P * C * P * V) * D).trace := by
  have e : (Vᴴ * P * W * P * V) * D * (Vᴴ * P * C * P * V) * D
      = (Vᴴ * P) * (W * P * V * D * Vᴴ * P * C * P * V * D) := by simp only [Matrix.mul_assoc]
  conv_rhs => rw [e, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `frobSq (V diag(g) Vᴴ · W · V diag(g) Vᴴ) ≤ κ² frobSq W` when `gᵢ² ≤ κ` -/
theorem frobSq_sandwich_le {V : Mat} (hV : V ∈ unitaryGroup (Fin d) ℂ) (g : Fin d → ℝ) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ : ∀ i, g i ^ 2 ≤ κ) (W : Mat) :
    Walk.frobSq (fr V g * W * fr V g) ≤ κ ^ 2 * Walk.frobSq W := by
  have h1 : star V * V = 1 := mem_unitaryGroup_iff'.mp hV
  set B : Mat := star V * W * V with hB
  have e : fr V g * W * fr V g
      = V * (diagonal (fun i => ((g i : ℝ) : ℂ)) * B * diagonal (fun i => ((g i : ℝ) : ℂ))) * star V := by
    unfold fr
    simp only [hB, Matrix.mul_assoc]
  have hWB : Walk.frobSq B = Walk.frobSq W := by
    rw [hB, Matrix.mul_assoc, Variance.frobSq_mul_left (Variance.star_mem hV),
      Variance.frobSq_mul_right hV]
  rw [e, Variance.frobSq_mul_right (Variance.star_mem hV), Variance.frobSq_mul_left hV, ← hWB]
  unfold Walk.frobSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hi := hκ i
  have hj := hκ j
  have : |g i| ^ 2 * |g j| ^ 2 ≤ κ ^ 2 := by
    rw [sq_abs, sq_abs]
    calc g i ^ 2 * g j ^ 2 ≤ κ * κ := mul_le_mul hi hj (sq_nonneg _) hκ0
      _ = κ ^ 2 := (sq κ).symm
  calc (|g i| * ‖B i j‖ * |g j|) ^ 2 = (|g i| ^ 2 * |g j| ^ 2) * ‖B i j‖ ^ 2 := by ring
    _ ≤ κ ^ 2 * ‖B i j‖ ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-- Cauchy–Schwarz for double sums -/
theorem sum2_le (x y : Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, x i j * y i j ≤ Real.sqrt (∑ i, ∑ j, x i j ^ 2) * Real.sqrt (∑ i, ∑ j, y i j ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
    (fun p => x p.1 p.2) (fun p => y p.1 p.2)
  simp only [Fintype.sum_prod_type] at h
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-! ## Scalar weights -/

theorem weight_le_avg (l m u : ℝ) (hl : 0 < l) (hm : 0 < m) (hu : 0 ≤ u) :
    l * m / ((l + u) * (m + u)) ≤ (1 / 2) * (l ^ 2 / (l + u) ^ 2) + (1 / 2) * (m ^ 2 / (m + u) ^ 2) := by
  have hlu : 0 < l + u := by linarith
  have hmu : 0 < m + u := by linarith
  set f := l / (l + u)
  set g := m / (m + u)
  have e0 : l * m / ((l + u) * (m + u)) = f * g := by simp only [f, g]; field_simp
  have e1 : l ^ 2 / (l + u) ^ 2 = f ^ 2 := by simp only [f]; field_simp
  have e2 : m ^ 2 / (m + u) ^ 2 = g ^ 2 := by simp only [g]; field_simp
  rw [e0, e1, e2]
  nlinarith [sq_nonneg (f - g)]

theorem integrableOn_weight (l m : ℝ) (hl : 0 < l) (hm : 0 < m) :
    IntegrableOn (fun u : ℝ => l * m / ((l + u) * (m + u))) (Ioi 0) := by
  have hint : IntegrableOn (fun u : ℝ => (1 / 2) * (l ^ 2 / (l + u) ^ 2)
      + (1 / 2) * (m ^ 2 / (m + u) ^ 2)) (Ioi 0) :=
    ((integrableOn_sq_resolvent l hl).const_mul _).add ((integrableOn_sq_resolvent m hm).const_mul _)
  refine hint.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine continuousOn_const.div (by fun_prop) fun u hu => ?_
    have : (0:ℝ) < u := hu
    have : 0 < (l + u) * (m + u) := by positivity
    exact this.ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0:ℝ) < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact weight_le_avg l m u hl hm hu'.le


/-! ## The Schur bound at fixed `s` -/

/-- **Schur bound** (`route2_alt`, Prop. log, steps 2–3): for `s ∈ [0,1]`,
`|∫₀^∞ φ(s,u) du| ≤ (1−ε)⁻¹ ‖W‖₂ √(re tr(ΓCΓC))`, `φ(s,u) = re tr(N R Δ R)` with `N = M W Mᴴ`,
`Ω₀ = M Mᴴ`, `Δ = M C Mᴴ`, `Γ = Mᴴ M`. -/
theorem schur_bound {M W C : Mat} (hM : IsUnit M.det) (hC : C.IsHermitian) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hlo : (C + ε • (1 : Mat)).PosSemidef)
    (hhi : (ε • (1 : Mat) - C).PosSemidef) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    |∫ u in Ioi (0:ℝ), phi (M * W * Mᴴ) (M * Mᴴ) (M * C * Mᴴ) s u|
      ≤ (1 - ε)⁻¹ * Variance.hs W * Real.sqrt ((Mᴴ * M * C * (Mᴴ * M) * C).trace.re) := by
  obtain ⟨hs0, hs1⟩ := hs
  have hε1' : 0 < 1 - ε := by linarith
  have hp : ∀ i, 1 - ε ≤ 1 + s * hC.eigenvalues i := by
    intro i
    obtain ⟨h1, _⟩ := eig_abs_le hC hlo hhi i
    nlinarith
  have hpp : ∀ i, 0 < 1 + s * hC.eigenvalues i := fun i => hε1'.trans_le (hp i)
  set P := sqP hC s with hPdef
  set Q := isqP hC s with hQdef
  have hPQ : P * Q = 1 := sqP_mul_isqP hC hpp
  have hQP : Q * P = 1 := isqP_mul_sqP hC hpp
  have hP2 : P * P = 1 + s • C := sqP_mul_sqP hC fun i => (hpp i).le
  have hPh : Pᴴ = P := sqP_herm hC s
  have hQh : Qᴴ = Q := isqP_herm hC s
  have hMu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hM
  have hPu : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  set J := M * P with hJdef
  have hJ : IsUnit J := hMu.mul hPu
  have hJJ : M * Mᴴ + s • (M * C * Mᴴ) = J * Jᴴ := by
    rw [hJdef, conjTranspose_mul, hPh]
    calc M * Mᴴ + s • (M * C * Mᴴ) = M * (1 + s • C) * Mᴴ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      _ = M * P * (P * Mᴴ) := by rw [← hP2]; simp only [Matrix.mul_assoc]
  have hMJ : M = J * Q := by rw [hJdef, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have hMJh : Mᴴ = Q * Jᴴ := by
    conv_lhs => rw [hMJ]
    rw [conjTranspose_mul, hQh]
  obtain ⟨σ, hσdef⟩ : ∃ σ : Mat, σ = Jᴴ * J := ⟨_, rfl⟩
  have hσ : σ.PosDef := hσdef ▸ posDef_cmul hJ
  have hσP : σ = P * (Mᴴ * M) * P := by
    rw [hσdef, hJdef, conjTranspose_mul, hPh]; simp only [Matrix.mul_assoc]
  set V₂ : Mat := (hσ.1.eigenvectorUnitary : Mat) with hV₂
  set lam := hσ.1.eigenvalues with hlam
  have hlp : ∀ i, 0 < lam i := hσ.eigenvalues_pos
  have hV₂u : V₂ ∈ unitaryGroup (Fin d) ℂ := hσ.1.eigenvectorUnitary.2
  have hVV : V₂ᴴ * V₂ = 1 := eig_unitary hσ.1
  have hVV' : V₂ * V₂ᴴ = 1 := eig_unitary' hσ.1
  set A : Mat := V₂ᴴ * Q * W * Q * V₂ with hA
  set E : Mat := V₂ᴴ * Q * C * Q * V₂ with hE
  -- pointwise formula for φ
  have hphi : ∀ u : ℝ, 0 ≤ u → phi (M * W * Mᴴ) (M * Mᴴ) (M * C * Mᴴ) s u
      = ∑ i, ∑ j, (A i j * E j i).re * (lam i * lam j / ((lam i + u) * (lam j + u))) := by
    intro u hu
    have hR1 : IsUnit (J * Jᴴ + u • (1 : Mat)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        ((posDef_mulc hJ).add_posSemidef (PosSemidef.one.smul hu)).isUnit
    have hR2 : IsUnit (Jᴴ * J + u • (1 : Mat)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        ((posDef_cmul hJ).add_posSemidef (PosSemidef.one.smul hu)).isUnit
    have hpt := push_through J u hR1 hR2
    rw [← hσdef] at hpt
    set R := res (J * Jᴴ) u with hR
    have hK : Mᴴ * R * M = Q * (res σ u * σ) * Q := by
      calc Mᴴ * R * M = (Q * Jᴴ) * R * (J * Q) := by rw [← hMJh, ← hMJ]
        _ = Q * (Jᴴ * R) * J * Q := by simp only [Matrix.mul_assoc]
        _ = Q * (res σ u * Jᴴ) * J * Q := by rw [hpt]
        _ = Q * (res σ u * σ) * Q := by rw [hσdef]; simp only [Matrix.mul_assoc]
    set δ : Fin d → ℂ := fun i => (((lam i + u)⁻¹ * lam i : ℝ) : ℂ) with hδ
    have hres : res σ u * σ = V₂ * diagonal δ * V₂ᴴ := by
      have hne : ∀ k, hσ.1.eigenvalues k + u ≠ 0 := fun k => by linarith [hlp k]
      rw [res_eig hσ.1 u hne]
      conv_lhs => arg 2; rw [eig_self hσ.1]
      rw [← hV₂, ← hlam]
      calc V₂ * diagonal (fun k => (((lam k + u)⁻¹ : ℝ) : ℂ)) * V₂ᴴ
            * (V₂ * diagonal (fun i => (lam i : ℂ)) * V₂ᴴ)
          = V₂ * (diagonal (fun k => (((lam k + u)⁻¹ : ℝ) : ℂ)) * (V₂ᴴ * V₂)
            * diagonal (fun i => (lam i : ℂ))) * V₂ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hVV, Matrix.mul_one, diagonal_mul_diagonal]
          congr 2; funext i; simp [hδ]
    unfold phi
    rw [hJJ, ← hR]
    have e1 : (M * W * Mᴴ * (R * (M * C * Mᴴ) * R)).trace
        = (W * (Mᴴ * R * M) * C * (Mᴴ * R * M)).trace := by
      rw [show M * W * Mᴴ * (R * (M * C * Mᴴ) * R) = M * (W * Mᴴ * R * M * C * Mᴴ * R) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e1, hK, hres, trace_sandwich W C Q V₂ (diagonal δ), ← hA, ← hE, trace_diag_formula,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi := hlp i
    have hj := hlp j
    have e2 : A i j * δ j * E j i * δ i
        = (A i j * E j i) * ((((lam j + u)⁻¹ * lam j) * ((lam i + u)⁻¹ * lam i) : ℝ) : ℂ) := by
      simp only [hδ]; push_cast; ring
    rw [e2, Complex.re_mul_ofReal]
    congr 1
    have : 0 < lam i + u := by linarith
    have : 0 < lam j + u := by linarith
    field_simp
  -- integrate term by term
  set w : Fin d → Fin d → ℝ := fun i j => ∫ u in Ioi (0:ℝ), lam i * lam j / ((lam i + u) * (lam j + u))
    with hw
  have hintij : ∀ i j, Integrable (fun u => (A i j * E j i).re * (lam i * lam j / ((lam i + u) * (lam j + u))))
      (volume.restrict (Ioi (0:ℝ))) := fun i j => (integrableOn_weight _ _ (hlp i) (hlp j)).const_mul _
  have hΦ : ∫ u in Ioi (0:ℝ), phi (M * W * Mᴴ) (M * Mᴴ) (M * C * Mᴴ) s u
      = ∑ i, ∑ j, (A i j * E j i).re * w i j := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => hphi u (le_of_lt hu))]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hintij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hintij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => by
    refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
    have : (0:ℝ) < u := hu
    have := hlp i; have := hlp j
    positivity
  have hwle : ∀ i j, w i j ≤ Real.sqrt (lam i * lam j) := fun i j => schur_weight_le _ _ (hlp i) (hlp j)
  -- entrywise bound
  have hb1 : |∑ i, ∑ j, (A i j * E j i).re * w i j|
      ≤ ∑ i, ∑ j, ‖A i j‖ * (‖E j i‖ * Real.sqrt (lam i * lam j)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw0 i j)]
    have h1 : |(A i j * E j i).re| ≤ ‖A i j‖ * ‖E j i‖ :=
      (Complex.abs_re_le_norm _).trans (le_of_eq (norm_mul _ _))
    calc |(A i j * E j i).re| * w i j ≤ (‖A i j‖ * ‖E j i‖) * Real.sqrt (lam i * lam j) :=
          mul_le_mul h1 (hwle i j) (hw0 i j) (by positivity)
      _ = _ := by ring
  have hb2 := sum2_le (fun i j => ‖A i j‖) (fun i j => ‖E j i‖ * Real.sqrt (lam i * lam j))
  -- the A-factor
  have hAf : ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ (1 - ε)⁻¹ ^ 2 * Walk.frobSq W := by
    have e : ∑ i, ∑ j, ‖A i j‖ ^ 2 = Walk.frobSq (Q * W * Q) := by
      change Walk.frobSq A = _
      rw [hA, show V₂ᴴ * Q * W * Q * V₂ = V₂ᴴ * (Q * W * Q) * V₂ by simp only [Matrix.mul_assoc],
        Variance.frobSq_mul_right hV₂u]
      exact Variance.frobSq_mul_left (Variance.star_mem hV₂u) _
    rw [e, hQdef, isqP]
    refine frobSq_sandwich_le hC.eigenvectorUnitary.2 _ (inv_nonneg.2 hε1'.le) (fun i => ?_) W
    rw [inv_pow, Real.sq_sqrt (hpp i).le]
    exact inv_anti₀ hε1' (hp i)
  -- the E-factor
  have hEh : Eᴴ = E := by
    rw [hE]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, hQh, hC.eq, Matrix.mul_assoc]
  have hEf : ∑ i, ∑ j, (‖E j i‖ * Real.sqrt (lam i * lam j)) ^ 2
      = (Mᴴ * M * C * (Mᴴ * M) * C).trace.re := by
    have e1 : ∑ i, ∑ j, (‖E j i‖ * Real.sqrt (lam i * lam j)) ^ 2
        = (E * diagonal (fun i => (lam i : ℂ)) * E * diagonal (fun i => (lam i : ℂ))).trace.re := by
      rw [trace_diag_formula, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij : E i j = star (E j i) := by
        have := congrFun (congrFun hEh i) j
        rw [conjTranspose_apply] at this; exact this.symm
      have hsq : Real.sqrt (lam i * lam j) ^ 2 = lam i * lam j :=
        Real.sq_sqrt (mul_nonneg (hlp i).le (hlp j).le)
      rw [mul_pow, hsq, hij]
      have : star (E j i) * (lam j : ℂ) * E j i * (lam i : ℂ)
          = ((‖E j i‖ ^ 2 * (lam i * lam j) : ℝ) : ℂ) := by
        rw [show star (E j i) * (lam j : ℂ) * E j i * (lam i : ℂ)
            = (starRingEnd ℂ (E j i) * E j i) * ((lam i * lam j : ℝ) : ℂ) by
              push_cast; rw [Complex.star_def]; ring, Complex.conj_mul']
        push_cast; ring
      rw [this, Complex.ofReal_re]
    have hΛ : diagonal (fun i => (lam i : ℂ)) = V₂ᴴ * σ * V₂ := (eig_conj_self hσ.1).symm
    rw [e1, hΛ, hE]
    have hVX : ∀ X : Mat, V₂ * (V₂ᴴ * X) = X := fun X => by rw [← Matrix.mul_assoc, hVV', Matrix.one_mul]
    have hQPX : ∀ X : Mat, Q * (P * X) = X := fun X => by rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
    have hPQX : ∀ X : Mat, P * (Q * X) = X := fun X => by rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hVX]
    rw [Matrix.trace_mul_comm V₂ᴴ]
    simp only [Matrix.mul_assoc, hVV', Matrix.mul_one]
    rw [hσP]
    simp only [Matrix.mul_assoc, hQPX, hPQX]
    rw [Matrix.trace_mul_comm Q]
    simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
    rw [Matrix.trace_mul_comm C]
    simp only [Matrix.mul_assoc]
  -- assemble
  rw [hΦ]
  refine hb1.trans (hb2.trans ?_)
  rw [hEf]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ Real.sqrt ((1 - ε)⁻¹ ^ 2 * Walk.frobSq W) :=
        Real.sqrt_le_sqrt hAf
    _ = (1 - ε)⁻¹ * Variance.hs W := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hε1'.le)]; rfl


/-! ## The logarithm term -/

theorem mlog_conjTranspose (X : Mat) : (mlog X)ᴴ = mlog X := by
  by_cases hX : X.IsHermitian
  · rw [mlog_eq_eig hX]; exact fr_conjTranspose _ _
  · simp [mlog, hX]

theorem frobSq_herm {W : Mat} (hW : Wᴴ = W) : (W * W).trace.re = Walk.frobSq W := by
  have h := Variance.trace_conjTranspose_mul_self_eq W
  rw [hW] at h
  rw [h, Complex.ofReal_re]

/-- **The logarithm term** (`route2_alt`, Proposition log, crude form):
`‖Mᴴ(log(M(1+C)Mᴴ) − log(MMᴴ))M‖₂ ≤ (1−ε)⁻¹ √(re tr(ΓCΓC))`, `Γ = MᴴM`. -/
theorem logterm_hs_le {M C : Mat} (hM : IsUnit M.det) (hC : C.IsHermitian) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hlo : (C + ε • (1 : Mat)).PosSemidef)
    (hhi : (ε • (1 : Mat) - C).PosSemidef) :
    Variance.hs (Mᴴ * (mlog (M * (1 + C) * Mᴴ) - mlog (M * Mᴴ)) * M)
      ≤ (1 - ε)⁻¹ * Real.sqrt ((Mᴴ * M * C * (Mᴴ * M) * C).trace.re) := by
  have hε1' : 0 < 1 - ε := by linarith
  have hMu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hM
  set W := Mᴴ * (mlog (M * (1 + C) * Mᴴ) - mlog (M * Mᴴ)) * M with hWdef
  have hWh : Wᴴ = W := by
    rw [hWdef]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub, mlog_conjTranspose,
      Matrix.mul_assoc]
  obtain ⟨a, ha, hpsd⟩ := exists_shift_psd (posDef_mulc hMu)
  have hc : 0 < (1 - ε) * a := mul_pos hε1' ha
  have hΩ : ∀ s ∈ Icc (0:ℝ) 1,
      (M * Mᴴ + s • (M * C * Mᴴ) - ((1 - ε) * a) • (1 : Mat)).PosSemidef := by
    intro s hs
    obtain ⟨hs0, hs1⟩ := hs
    have e : M * Mᴴ + s • (M * C * Mᴴ) - ((1 - ε) * a) • (1 : Mat)
        = M * ((1 - s) • (ε • (1 : Mat)) + s • (C + ε • (1 : Mat))) * Mᴴ
          + (1 - ε) • (M * Mᴴ - a • (1 : Mat)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      module
    rw [e]
    refine PosSemidef.add ?_ (hpsd.smul hε1'.le)
    refine PosSemidef.mul_mul_conjTranspose_same ?_ M
    exact ((PosSemidef.one.smul hε0).smul (by linarith)).add (hlo.smul hs0)
  have hsum : M * (1 + C) * Mᴴ = M * Mᴴ + M * C * Mᴴ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  have key := log_diff_eq_iint_conj W M hc hΩ
  rw [← hsum, ← hWdef, frobSq_herm hWh] at key
  have hbd : ∀ s ∈ Set.uIoc (0:ℝ) 1, ‖∫ u in Ioi (0:ℝ), phi (M * W * Mᴴ) (M * Mᴴ) (M * C * Mᴴ) s u‖
      ≤ (1 - ε)⁻¹ * Variance.hs W * Real.sqrt ((Mᴴ * M * C * (Mᴴ * M) * C).trace.re) := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    rw [Real.norm_eq_abs]
    exact schur_bound hM hC hε0 hε1 hlo hhi (Ioc_subset_Icc_self hs)
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [← key, Real.norm_eq_abs, sub_zero, abs_one, mul_one, ← Variance.hs_sq] at h2
  have h0 := Variance.hs_nonneg W
  set K := (1 - ε)⁻¹ * Real.sqrt ((Mᴴ * M * C * (Mᴴ * M) * C).trace.re)
  have hK : 0 ≤ K := by positivity
  have h3 : Variance.hs W ^ 2 ≤ K * Variance.hs W := by
    calc Variance.hs W ^ 2 ≤ |Variance.hs W ^ 2| := le_abs_self _
      _ ≤ _ := h2
      _ = K * Variance.hs W := by ring
  nlinarith

end Route2

#print axioms Route2.push_through
#print axioms Route2.schur_bound
#print axioms Route2.logterm_hs_le

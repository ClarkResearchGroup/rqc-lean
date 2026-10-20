import ExactEntropy.Variance.Spectral
import ExactEntropy.Variance.AffSq
import ExactEntropy.Variance.Telescope
import RqcLean.Matrix.Frobenius

/-!
# One-step Loewner comparison and the Lipschitz bound (Tier 1, step 3)

Setting: `B Bᴴ = A = 1 + C`, `C` Hermitian with `−ε ⪯ C ⪯ ε` (explicit `PosSemidef` hypotheses
as in `AffSq`), and `g u = F (HaarTwirl.step B u Y) = F (Bᴴ uᴴ Y u B)` for a spectral `F`.

* `abs_re_quad_le` : `|re ⟨x, E x⟩| ≤ hs E · ‖x‖²` (Cauchy–Schwarz);
* `quad_comm_bound` : for `R = uᴴ v`, `|re ⟨x, (R C Rᴴ − C) x⟩| ≤ min (2ε hs(u − v)) (2ε) · ‖x‖²`;
* `loewner_A` / `step_loewner` : with `η = min (2ε hs(u − v)) (2ε) / (1 − ε)`,
  `(1 − η) K(uAuᴴ)Kᴴ ⪯ K(vAvᴴ)Kᴴ ⪯ (1 + η) K(uAuᴴ)Kᴴ` for every `K`;
* `step_swap` : `F (step B u Y) = F (Gᴴ (u A uᴴ) G)` when `Y = G Gᴴ` (the swap trick);
* `g_lipschitz` : for `F` spectral with the abstract Loewner modulus
  `X ≻ 0, 0 < a ≤ b, aX ⪯ Y ⪯ bX ⇒ |F X − F Y| ≤ (b/a − a/b)·M`,
  `|g u − g v| ≤ 8εM / ((1 − ε)(1 − η_max²)) · hs(u − v)`, `η_max = 2ε/(1 − ε)`, for `Y ≻ 0`,
  `3ε < 1`.  (With the plan's normalisation `½(b/a − a/b)·M'` this is `L = 4εM'/((1−ε)(1−η_max²))`.)
* `g_phase`, `g_continuous`.

Quadratic forms are `star x ⬝ᵥ (M *ᵥ x)` and Loewner order is explicit `PosSemidef` of differences.
-/

open Rqc
open Matrix
open scoped ComplexOrder

noncomputable section

namespace Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Quadratic-form toolkit -/

/-- squared Euclidean norm of a vector -/
def nsq (x : Fin d → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

theorem nsq_nonneg (x : Fin d → ℂ) : 0 ≤ nsq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem re_quad_one (x : Fin d → ℂ) : (star x ⬝ᵥ ((1 : Mat) *ᵥ x)).re = nsq x := by
  rw [one_mulVec, dotProduct, nsq, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem quad_congr (K M : Mat) (x : Fin d → ℂ) :
    star x ⬝ᵥ ((Kᴴ * M * K) *ᵥ x) = star (K *ᵥ x) ⬝ᵥ (M *ᵥ (K *ᵥ x)) := by
  simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]

theorem nsq_unitary {K : Mat} (hK : Kᴴ * K = 1) (x : Fin d → ℂ) : nsq (K *ᵥ x) = nsq x := by
  rw [← re_quad_one, ← quad_congr, Matrix.mul_one, hK, re_quad_one]

theorem re_quad_sub (M N : Mat) (x : Fin d → ℂ) :
    (star x ⬝ᵥ ((M - N) *ᵥ x)).re = (star x ⬝ᵥ (M *ᵥ x)).re - (star x ⬝ᵥ (N *ᵥ x)).re := by
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re]

theorem re_quad_add (M N : Mat) (x : Fin d → ℂ) :
    (star x ⬝ᵥ ((M + N) *ᵥ x)).re = (star x ⬝ᵥ (M *ᵥ x)).re + (star x ⬝ᵥ (N *ᵥ x)).re := by
  rw [add_mulVec, dotProduct_add, Complex.add_re]

theorem re_quad_smul (c : ℝ) (M : Mat) (x : Fin d → ℂ) :
    (star x ⬝ᵥ ((c • M) *ᵥ x)).re = c * (star x ⬝ᵥ (M *ᵥ x)).re := by
  rw [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]

theorem re_quad_nonneg {M : Mat} (h : M.PosSemidef) (x : Fin d → ℂ) :
    0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re :=
  (Complex.nonneg_iff.1 (h.dotProduct_mulVec_nonneg x)).1

theorem psd_of_re {M : Mat} (hM : M.IsHermitian) (h : ∀ x, 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re) :
    M.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg hM fun x =>
    Complex.nonneg_iff.2 ⟨h x, (hM.im_star_dotProduct_mulVec_self x).symm⟩

/-- Cauchy–Schwarz: `|re ⟨x, E x⟩| ≤ ‖E‖_HS ‖x‖²`. -/
theorem abs_re_quad_le (E : Mat) (x : Fin d → ℂ) :
    |(star x ⬝ᵥ (E *ᵥ x)).re| ≤ hs E * nsq x := by
  have h1 : ‖star x ⬝ᵥ (E *ᵥ x)‖ ≤ ∑ i, ∑ j, ‖E i j‖ * (‖x i‖ * ‖x j‖) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, Pi.star_apply, norm_star]
    exact le_of_eq (by ring)
  have h2 : ∑ i, ∑ j, ‖E i j‖ * (‖x i‖ * ‖x j‖) ≤ hs E * nsq x := by
    calc ∑ i, ∑ j, ‖E i j‖ * (‖x i‖ * ‖x j‖)
        = ∑ p ∈ Finset.univ ×ˢ Finset.univ,
            (fun p : Fin d × Fin d => ‖E p.1 p.2‖) p *
              (fun p : Fin d × Fin d => ‖x p.1‖ * ‖x p.2‖) p := by
          rw [Finset.sum_product]
      _ ≤ Real.sqrt (∑ p ∈ Finset.univ ×ˢ Finset.univ, (fun p : Fin d × Fin d => ‖E p.1 p.2‖) p ^ 2) *
            Real.sqrt (∑ p ∈ Finset.univ ×ˢ Finset.univ,
              (fun p : Fin d × Fin d => ‖x p.1‖ * ‖x p.2‖) p ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = hs E * nsq x := by
          congr 1
          · rw [hs, Rqc.frobSq, Finset.sum_product]
          · have : ∑ p ∈ Finset.univ ×ˢ Finset.univ,
                (fun p : Fin d × Fin d => ‖x p.1‖ * ‖x p.2‖) p ^ 2 = nsq x ^ 2 := by
              rw [Finset.sum_product, nsq, sq (∑ i, ‖x i‖ ^ 2), Finset.sum_mul_sum]
              simp only [mul_pow]
            rw [this, Real.sqrt_sq (nsq_nonneg x)]
  exact (Complex.abs_re_le_norm _).trans (h1.trans h2)

/-! ## The commutator bound -/

/-- `‖R C Rᴴ − C‖_HS ≤ 2ε ‖R − 1‖_HS` -/
theorem hs_conj_sub_le {C R : Mat} {ε : ℝ} (hε0 : 0 ≤ ε) (hC : Cᴴ = C)
    (hup : (ε • (1 : Mat) - C).PosSemidef) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    (hR : R ∈ unitaryGroup (Fin d) ℂ) :
    hs (R * C * Rᴴ - C) ≤ 2 * ε * hs (R - 1) := by
  have hR1 : R * star R = 1 := mem_unitaryGroup_iff.mp hR
  have hEeq : R * C * Rᴴ - C = ((R - 1) * C - C * (R - 1)) * star R := by
    have : Rᴴ = star R := rfl
    rw [this]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, hR1]
    abel
  have hfE : Rqc.frobSq (R * C * Rᴴ - C) ≤ (2 * ε) ^ 2 * Rqc.frobSq (R - 1) := by
    rw [hEeq, frobSq_mul_right (star_mem hR)]
    have hCe := spec_eq (show C.IsHermitian from hC)
    have hVu := (Matrix.IsHermitian.eigenvectorUnitary (show C.IsHermitian from hC)).2
    have hγ : ∀ i, |Matrix.IsHermitian.eigenvalues (show C.IsHermitian from hC) i| ≤ ε := by
      intro i
      have hd := diag_le_of_psd hVu (Matrix.IsHermitian.eigenvalues (show C.IsHermitian from hC))
        ε (by rw [← hCe]; exact hup) i
      have hd2 := diag_ge_of_psd hVu (Matrix.IsHermitian.eigenvalues (show C.IsHermitian from hC))
        (-ε) (by
          rw [← hCe]
          have : C - (-ε) • (1 : Mat) = ε • (1 : Mat) + C := by
            rw [neg_smul, sub_neg_eq_add, add_comm]
          rw [this]; exact hlo) i
      exact abs_le.mpr ⟨hd2, hd⟩
    have := frobSq_comm_le hVu hγ (R - 1)
    rw [← hCe] at this
    exact this
  rw [hs, hs]
  calc Real.sqrt (Rqc.frobSq (R * C * Rᴴ - C))
      ≤ Real.sqrt ((2 * ε) ^ 2 * Rqc.frobSq (R - 1)) := Real.sqrt_le_sqrt hfE
    _ = 2 * ε * Real.sqrt (Rqc.frobSq (R - 1)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

/-- `|re ⟨y, C y⟩| ≤ ε ‖y‖²` -/
theorem abs_re_quad_C {C : Mat} {ε : ℝ}
    (hup : (ε • (1 : Mat) - C).PosSemidef) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    (y : Fin d → ℂ) : |(star y ⬝ᵥ (C *ᵥ y)).re| ≤ ε * nsq y := by
  have h1 := re_quad_nonneg hup y
  have h2 := re_quad_nonneg hlo y
  rw [re_quad_sub, re_quad_smul, re_quad_one] at h1
  rw [re_quad_add, re_quad_smul, re_quad_one] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The one-step quadratic-form bound, general unitary `R`. -/
theorem quad_comm_bound_R {C R : Mat} {ε : ℝ} (hε0 : 0 ≤ ε) (hC : Cᴴ = C)
    (hup : (ε • (1 : Mat) - C).PosSemidef) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    (hR : R ∈ unitaryGroup (Fin d) ℂ) (x : Fin d → ℂ) :
    |(star x ⬝ᵥ ((R * C * Rᴴ - C) *ᵥ x)).re| ≤ min (2 * ε * hs (R - 1)) (2 * ε) * nsq x := by
  rw [min_mul_of_nonneg _ _ (nsq_nonneg x)]
  refine le_min ?_ ?_
  · exact (abs_re_quad_le _ x).trans
      (mul_le_mul_of_nonneg_right (hs_conj_sub_le hε0 hC hup hlo hR) (nsq_nonneg x))
  · have hRR : Rᴴᴴ * Rᴴ = 1 := by
      rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff.mp hR
    have e1 : (star x ⬝ᵥ ((R * C * Rᴴ) *ᵥ x)).re = (star (Rᴴ *ᵥ x) ⬝ᵥ (C *ᵥ (Rᴴ *ᵥ x))).re := by
      rw [← quad_congr, conjTranspose_conjTranspose]
    have h1 := abs_re_quad_C hup hlo (Rᴴ *ᵥ x)
    have h2 := abs_re_quad_C hup hlo x
    rw [nsq_unitary hRR, ← e1] at h1
    rw [re_quad_sub]
    have := abs_sub _ _ |>.trans (add_le_add h1 h2)
    linarith

/-- **`quad_comm_bound`**: for unitaries `u, v` and `R = uᴴ v`,
`|re ⟨x, (R C Rᴴ − C) x⟩| ≤ min (2ε hs(u − v)) (2ε) ‖x‖²`. -/
theorem quad_comm_bound {C u v : Mat} {ε : ℝ} (hε0 : 0 ≤ ε) (hC : Cᴴ = C)
    (hup : (ε • (1 : Mat) - C).PosSemidef) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    (hu : u ∈ unitaryGroup (Fin d) ℂ) (hv : v ∈ unitaryGroup (Fin d) ℂ) (x : Fin d → ℂ) :
    |(star x ⬝ᵥ (((uᴴ * v) * C * (uᴴ * v)ᴴ - C) *ᵥ x)).re| ≤
      min (2 * ε * hs (u - v)) (2 * ε) * nsq x := by
  have := quad_comm_bound_R hε0 hC hup hlo (mul_mem (star_mem hu) hv) x
  simp only [Matrix.star_eq_conjTranspose] at this
  rwa [hs_conj_sub hu] at this

/-! ## Loewner comparison -/

/-- `(1 − η) A ⪯ R A Rᴴ ⪯ (1 + η) A`, `η = min (2ε hs(R − 1)) (2ε) / (1 − ε)`. -/
theorem loewner_A {C R : Mat} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC : Cᴴ = C)
    (hup : (ε • (1 : Mat) - C).PosSemidef) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    (hR : R ∈ unitaryGroup (Fin d) ℂ) :
    (R * (1 + C) * Rᴴ - (1 - min (2 * ε * hs (R - 1)) (2 * ε) / (1 - ε)) • (1 + C)).PosSemidef ∧
    ((1 + min (2 * ε * hs (R - 1)) (2 * ε) / (1 - ε)) • (1 + C) - R * (1 + C) * Rᴴ).PosSemidef := by
  set m := min (2 * ε * hs (R - 1)) (2 * ε) with hm
  set η := m / (1 - ε) with hη
  have h1ε : 0 < 1 - ε := by linarith
  have hηm : η * (1 - ε) = m := by rw [hη]; field_simp
  have hm0 : 0 ≤ m := le_min (mul_nonneg (by linarith) (hs_nonneg _)) (by linarith)
  have hη0 : 0 ≤ η := div_nonneg hm0 h1ε.le
  have hA : (1 + C).IsHermitian := by
    show (1 + C)ᴴ = 1 + C
    rw [conjTranspose_add, conjTranspose_one, hC]
  have hRA : (R * (1 + C) * Rᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose R hA
  have hRR : R * Rᴴ = 1 := mem_unitaryGroup_iff.mp hR
  have hRAe : R * (1 + C) * Rᴴ = 1 + R * C * Rᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hRR]
  have hAq : ∀ x, (1 - ε) * nsq x ≤ (star x ⬝ᵥ ((1 + C) *ᵥ x)).re := by
    intro x
    have := re_quad_nonneg hlo x
    rw [re_quad_add, re_quad_smul, re_quad_one] at this
    rw [re_quad_add, re_quad_one]; linarith
  have hE := fun x => quad_comm_bound_R hε0 hC hup hlo hR x
  have hsa : IsSelfAdjoint (1 - η) := IsSelfAdjoint.all _
  have hsb : IsSelfAdjoint (1 + η) := IsSelfAdjoint.all _
  constructor
  · refine psd_of_re (hRA.sub (hA.smul hsa)) fun x => ?_
    have e : R * (1 + C) * Rᴴ - (1 - η) • (1 + C) = (R * C * Rᴴ - C) + η • (1 + C) := by
      rw [hRAe, sub_smul, one_smul]; abel
    rw [e, re_quad_add, re_quad_smul]
    have h1 := (abs_le.mp (hE x)).1
    rw [← hm] at h1
    have h2 := mul_le_mul_of_nonneg_left (hAq x) hη0
    have h3 : η * ((1 - ε) * nsq x) = m * nsq x := by rw [← hηm]; ring
    linarith
  · refine psd_of_re ((hA.smul hsb).sub hRA) fun x => ?_
    have e : (1 + η) • (1 + C) - R * (1 + C) * Rᴴ = η • (1 + C) - (R * C * Rᴴ - C) := by
      rw [hRAe, add_smul, one_smul]; abel
    rw [e, re_quad_sub, re_quad_smul]
    have h1 := (abs_le.mp (hE x)).2
    rw [← hm] at h1
    have h2 := mul_le_mul_of_nonneg_left (hAq x) hη0
    have h3 : η * ((1 - ε) * nsq x) = m * nsq x := by rw [← hηm]; ring
    linarith

/-- **`step_loewner`**: with `η = min (2ε hs(u − v)) (2ε) / (1 − ε)` and any `K`,
`(1 − η) K(uAuᴴ)Kᴴ ⪯ K(vAvᴴ)Kᴴ ⪯ (1 + η) K(uAuᴴ)Kᴴ`, `A = 1 + C`. -/
theorem step_loewner {C u v : Mat} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC : Cᴴ = C)
    (hup : (ε • (1 : Mat) - C).PosSemidef) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    (hu : u ∈ unitaryGroup (Fin d) ℂ) (hv : v ∈ unitaryGroup (Fin d) ℂ) (K : Mat) :
    (K * (v * (1 + C) * vᴴ) * Kᴴ -
        (1 - min (2 * ε * hs (u - v)) (2 * ε) / (1 - ε)) • (K * (u * (1 + C) * uᴴ) * Kᴴ)).PosSemidef ∧
    ((1 + min (2 * ε * hs (u - v)) (2 * ε) / (1 - ε)) • (K * (u * (1 + C) * uᴴ) * Kᴴ) -
        K * (v * (1 + C) * vᴴ) * Kᴴ).PosSemidef := by
  have hR : uᴴ * v ∈ unitaryGroup (Fin d) ℂ := mul_mem (star_mem hu) hv
  have hL := loewner_A hε0 hε1 hC hup hlo hR
  rw [hs_conj_sub hu] at hL
  set A := (1 + C) with hAdef
  have huu : u * uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  have c1 : ∀ X : Mat, u * (uᴴ * X) = X := fun X => by rw [← Matrix.mul_assoc, huu, Matrix.one_mul]
  have key : ∀ c : ℝ, (K * u) * ((uᴴ * v) * A * (uᴴ * v)ᴴ - c • A) * (K * u)ᴴ =
      K * (v * A * vᴴ) * Kᴴ - c • (K * (u * A * uᴴ) * Kᴴ) := by
    intro c
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, c1]
  have key2 : ∀ c : ℝ, (K * u) * (c • A - (uᴴ * v) * A * (uᴴ * v)ᴴ) * (K * u)ᴴ =
      c • (K * (u * A * uᴴ) * Kᴴ) - K * (v * A * vᴴ) * Kᴴ := by
    intro c
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, c1]
  exact ⟨key _ ▸ hL.1.mul_mul_conjTranspose_same (K * u),
    key2 _ ▸ hL.2.mul_mul_conjTranspose_same (K * u)⟩

/-! ## The swap trick -/

/-- `F (step B u Y) = F (Gᴴ (u A uᴴ) G)` for spectral `F`, `Y = G Gᴴ`, `A = B Bᴴ`. -/
theorem step_swap {F : Mat → ℝ} (hF : IsSpectral F) (B G : Mat) (u : HaarTwirl.UG d) :
    F (HaarTwirl.step B u (G * Gᴴ)) = F (Gᴴ * ((u : Mat) * (B * Bᴴ) * (u : Mat)ᴴ) * G) := by
  have h := hF.swap (Bᴴ * star (u : Mat) * G)
  have e1 : HaarTwirl.step B u (G * Gᴴ) = (Bᴴ * star (u : Mat) * G) * (Bᴴ * star (u : Mat) * G)ᴴ := by
    rw [step_eq]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc]
  have e2 : (Bᴴ * star (u : Mat) * G)ᴴ * (Bᴴ * star (u : Mat) * G) =
      Gᴴ * ((u : Mat) * (B * Bᴴ) * (u : Mat)ᴴ) * G := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc]
  rw [e1, h, e2]

/-- A positive definite `Y` factors as `G Gᴴ` with `G` invertible. -/
theorem exists_factor_of_posDef {Y : Mat} (hY : Y.PosDef) :
    ∃ G : Mat, Y = G * Gᴴ ∧ IsUnit G.det := by
  have hH : Y.IsHermitian := hY.isHermitian
  set P : Mat := (hH.eigenvectorUnitary : Mat) with hP
  set s : Fin d → ℝ := fun i => Real.sqrt (hH.eigenvalues i) with hs'
  have hpos : ∀ i, 0 < hH.eigenvalues i := hY.eigenvalues_pos
  have hs0 : ∀ i, s i ≠ 0 := fun i => (Real.sqrt_pos.2 (hpos i)).ne'
  have hPP : P * star P = 1 := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hPP' : star P * P = 1 := mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  refine ⟨P * diagonal (fun i => ((s i : ℝ) : ℂ)), ?_, ?_⟩
  · rw [conjTranspose_mul, diagonal_conjTranspose]
    have hd : star (fun i => ((s i : ℝ) : ℂ)) = fun i => ((s i : ℝ) : ℂ) := by
      funext i; simp
    rw [hd]
    have hdd : diagonal (fun i => ((s i : ℝ) : ℂ)) * diagonal (fun i => ((s i : ℝ) : ℂ)) =
        diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1; funext i
      rw [← Complex.ofReal_mul, hs', Real.mul_self_sqrt (hpos i).le]
    calc Y = P * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * star P := spec_eq hH
      _ = _ := by rw [← hdd]; simp only [Matrix.mul_assoc]; rfl
  · refine isUnit_det_of_right_inverse (B := diagonal (fun i => (((s i)⁻¹ : ℝ) : ℂ)) * star P) ?_
    have : diagonal (fun i => ((s i : ℝ) : ℂ)) * diagonal (fun i => (((s i)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hs0 i), Complex.ofReal_one]
    calc P * diagonal (fun i => ((s i : ℝ) : ℂ)) * (diagonal (fun i => (((s i)⁻¹ : ℝ) : ℂ)) * star P)
        = P * (diagonal (fun i => ((s i : ℝ) : ℂ)) * diagonal (fun i => (((s i)⁻¹ : ℝ) : ℂ))) *
            star P := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [this, Matrix.mul_one, hPP]

/-! ## The Lipschitz bound -/

/-- the elementary real inequality behind `g_lipschitz` -/
theorem ratio_bound {η ε h M : ℝ} (hM : 0 ≤ M) (hη0 : 0 ≤ η) (hε0 : 0 ≤ ε) (hε3 : 3 * ε < 1)
    (hηm : η ≤ 2 * ε / (1 - ε)) (hηh : η ≤ 2 * ε * h / (1 - ε)) :
    ((1 + η) / (1 - η) - (1 - η) / (1 + η)) * M ≤
      8 * ε * M / ((1 - ε) * (1 - (2 * ε / (1 - ε)) ^ 2)) * h := by
  have h1ε : 0 < 1 - ε := by linarith
  set ηm := 2 * ε / (1 - ε) with hηmdef
  have hηm1 : ηm < 1 := by rw [hηmdef, div_lt_one h1ε]; linarith
  have hηm0 : 0 ≤ ηm := div_nonneg (by linarith) h1ε.le
  have hη1 : η < 1 := lt_of_le_of_lt hηm hηm1
  have hD : 0 < 1 - ηm ^ 2 := by nlinarith
  have hDη : 1 - ηm ^ 2 ≤ 1 - η ^ 2 := by nlinarith
  have e : (1 + η) / (1 - η) - (1 - η) / (1 + η) = 4 * η / (1 - η ^ 2) := by
    have : (1 - η) ≠ 0 := by linarith
    have : (1 + η) ≠ 0 := by linarith
    have : (1 - η ^ 2) ≠ 0 := by nlinarith
    field_simp; ring
  rw [e]
  calc 4 * η / (1 - η ^ 2) * M ≤ 4 * η / (1 - ηm ^ 2) * M := by
        gcongr
    _ ≤ 4 * (2 * ε * h / (1 - ε)) / (1 - ηm ^ 2) * M := by gcongr
    _ = 8 * ε * M / ((1 - ε) * (1 - ηm ^ 2)) * h := by
        field_simp
        ring

/-- **`g_lipschitz`** (abstract modulus). `F` spectral with the Loewner modulus
`X ≻ 0, 0 < a ≤ b, aX ⪯ Y ⪯ bX ⇒ |F X − F Y| ≤ (b/a − a/b)·M`; `B Bᴴ = 1 + C`, `−ε ⪯ C ⪯ ε`,
`3ε < 1`, `Y ≻ 0`. Then `g u = F (step B u Y)` is `L`-Lipschitz in `hs`,
`L = 8εM / ((1 − ε)(1 − η_max²))`, `η_max = 2ε/(1 − ε)`. -/
theorem g_lipschitz {F : Mat → ℝ} (hF : IsSpectral F) {M : ℝ} (hM : 0 ≤ M)
    (hmod : ∀ X Y : Mat, ∀ a b : ℝ, X.PosDef → 0 < a → a ≤ b →
      (Y - a • X).PosSemidef → (b • X - Y).PosSemidef → |F X - F Y| ≤ (b / a - a / b) * M)
    {B C : Mat} {ε : ℝ} (hε0 : 0 ≤ ε) (hε3 : 3 * ε < 1) (hC : Cᴴ = C) (hBB : B * Bᴴ = 1 + C)
    (hup : (ε • (1 : Mat) - C).PosSemidef) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    {Y : Mat} (hY : Y.PosDef) (u v : HaarTwirl.UG d) :
    |F (HaarTwirl.step B u Y) - F (HaarTwirl.step B v Y)| ≤
      8 * ε * M / ((1 - ε) * (1 - (2 * ε / (1 - ε)) ^ 2)) * hs ((u : Mat) - (v : Mat)) := by
  have hε1 : ε < 1 := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  obtain ⟨G, rfl, hG⟩ := exists_factor_of_posDef hY
  rw [step_swap hF, step_swap hF, hBB]
  -- the comparison, with `K = Gᴴ`
  have hL := step_loewner hε0 hε1 hC hup hlo u.2 v.2 Gᴴ
  rw [conjTranspose_conjTranspose] at hL
  set m := min (2 * ε * hs ((u : Mat) - (v : Mat))) (2 * ε) with hm
  set η := m / (1 - ε) with hη
  have hm0 : 0 ≤ m := le_min (mul_nonneg (by linarith) (hs_nonneg _)) (by linarith)
  have hη0 : 0 ≤ η := div_nonneg hm0 h1ε.le
  have hηm : η ≤ 2 * ε / (1 - ε) := div_le_div_of_nonneg_right (min_le_right _ _) h1ε.le
  have hηh : η ≤ 2 * ε * hs ((u : Mat) - (v : Mat)) / (1 - ε) :=
    div_le_div_of_nonneg_right (min_le_left _ _) h1ε.le
  have hη1 : η < 1 := by
    refine lt_of_le_of_lt hηm ?_
    rw [div_lt_one h1ε]; linarith
  -- positive definiteness of `X_u`
  have hAdet : IsUnit B.det := by
    have hApd : (1 + C).PosDef := by
      have e : 1 + C = (1 - ε) • (1 : Mat) + (ε • (1 : Mat) + C) := by
        rw [sub_smul, one_smul]; abel
      rw [e]
      exact (PosDef.one.smul h1ε).add_posSemidef hlo
    have hdet := hApd.det_pos
    rw [← hBB, det_mul, det_conjTranspose] at hdet
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, zero_mul] at hdet
    exact lt_irrefl _ hdet
  have hXpd : (Gᴴ * ((u : Mat) * (1 + C) * (u : Mat)ᴴ) * G).PosDef := by
    have e : Gᴴ * ((u : Mat) * (1 + C) * (u : Mat)ᴴ) * G =
        (Bᴴ * star (u : Mat) * G)ᴴ * (Bᴴ * star (u : Mat) * G) := by
      rw [← hBB]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose,
        Matrix.mul_assoc]
    rw [e]
    refine PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 ?_)
    rw [isUnit_iff_isUnit_det, det_mul, det_mul, det_conjTranspose]
    have hu1 : IsUnit (star (u : Mat)).det :=
      isUnit_det_of_right_inverse (mem_unitaryGroup_iff'.mp u.2)
    exact (hAdet.star.mul hu1).mul hG
  have hab : 1 - η ≤ 1 + η := by linarith
  have h := hmod _ _ (1 - η) (1 + η) hXpd (by linarith) hab hL.1 hL.2
  exact h.trans (ratio_bound hM hη0 hε0 hε3 hηm hηh)

/-! ## Phase invariance and continuity -/

/-- **`g_phase`**: `step B (z u) Y = step B u Y` for `|z| = 1`, hence `g (z u) = g u`. -/
theorem step_phase (B Y : Mat) {z : ℂ} (hz : star z * z = 1) (u w : HaarTwirl.UG d)
    (hw : (w : Mat) = z • (u : Mat)) : HaarTwirl.step B w Y = HaarTwirl.step B u Y := by
  rw [step_eq, step_eq, hw, star_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm z, hz, one_smul]

theorem g_phase (F : Mat → ℝ) (B Y : Mat) {z : ℂ} (hz : star z * z = 1) (u w : HaarTwirl.UG d)
    (hw : (w : Mat) = z • (u : Mat)) : F (HaarTwirl.step B w Y) = F (HaarTwirl.step B u Y) := by
  rw [step_phase B Y hz u w hw]

theorem g_continuous {F : Mat → ℝ} (hF : Continuous F) (B Y : Mat) :
    Continuous fun u : HaarTwirl.UG d => F (HaarTwirl.step B u Y) := by
  have hu : Continuous fun u : HaarTwirl.UG d => (u : Mat) := HaarTwirl.continuous_coe
  have h2 : Continuous fun u : HaarTwirl.UG d => HaarTwirl.step B u Y := by
    simp only [step_eq]
    exact (((continuous_const.matrix_mul hu.star).matrix_mul continuous_const).matrix_mul
      hu).matrix_mul continuous_const
  exact hF.comp h2

end Variance

#print axioms Variance.abs_re_quad_le
#print axioms Variance.quad_comm_bound
#print axioms Variance.step_loewner
#print axioms Variance.step_swap
#print axioms Variance.exists_factor_of_posDef
#print axioms Variance.g_lipschitz
#print axioms Variance.g_phase
#print axioms Variance.g_continuous

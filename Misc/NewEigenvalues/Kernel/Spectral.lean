import Mathlib
import Misc.NewEigenvalues.Kernel.Statement
import RqcLean.Haar.Basic

/-!
# Kernel, part A: eigenvalues, gap bounds, the point `X_σ`, the map `τ_c`

Proves `NuEigenvalues`, `GapBounds`, `XSigmaPoint`, `TauCBij`, `OneSubTauC`
`StiefelHaarExists` (push-forward of the Haar probability measure of `O(6)` to the first three
rows).
-/

open MeasureTheory Matrix Real

noncomputable section

namespace NewEigenvalues

/-! ### `τ_c` -/

theorem oneSubTauC : OneSubTauC := by
  intro c
  have h : (3 + c ^ 2) ^ 3 ≠ 0 := by positivity
  unfold tauC
  field_simp
  ring

private theorem tauC_nonneg (c : ℝ) : 0 ≤ tauC c := by unfold tauC; positivity

private theorem tauC_le_one (c : ℝ) : tauC c ≤ 1 := by
  have := oneSubTauC c
  have h2 : 0 ≤ 27 * (1 - c ^ 2) ^ 2 / (3 + c ^ 2) ^ 3 := by positivity
  linarith

private theorem tauC_strictMonoOn : StrictMonoOn tauC (Set.Icc 0 1) := by
  intro a ha b hb hab
  have hu : a ^ 2 < b ^ 2 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hv : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
  have hu0 : 0 ≤ a ^ 2 := sq_nonneg a
  have e1 := oneSubTauC a
  have e2 := oneSubTauC b
  have key : 27 * (1 - b ^ 2) ^ 2 / (3 + b ^ 2) ^ 3 < 27 * (1 - a ^ 2) ^ 2 / (3 + a ^ 2) ^ 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1 - b ^ 2) ^ 2 < (1 - a ^ 2) ^ 2 := by nlinarith
    have h2 : (3 + a ^ 2) ^ 3 ≤ (3 + b ^ 2) ^ 3 := by gcongr
    have h3 : 0 ≤ (1 - b ^ 2) ^ 2 := sq_nonneg _
    have h4 : 0 < (3 + b ^ 2) ^ 3 := by positivity
    calc 27 * (1 - b ^ 2) ^ 2 * (3 + a ^ 2) ^ 3
        ≤ 27 * (1 - b ^ 2) ^ 2 * (3 + b ^ 2) ^ 3 := by gcongr
      _ < 27 * (1 - a ^ 2) ^ 2 * (3 + b ^ 2) ^ 3 := by
        have := mul_lt_mul_of_pos_right h1 h4
        linarith
  linarith

private theorem tauC_cont : Continuous tauC := by
  unfold tauC
  refine Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)

theorem tauCBij : TauCBij := by
  have h1 : tauC 1 = 1 := by unfold tauC; norm_num
  have h0 : tauC 0 = 0 := by unfold tauC; norm_num
  refine ⟨⟨?_, ?_, ?_⟩, h1, h0⟩
  · intro s hs
    exact ⟨tauC_nonneg _, tauC_le_one _⟩
  · intro a ha b hb hab
    simp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := tauC_strictMonoOn (a := 1 - 2 * b) (b := 1 - 2 * a)
        ⟨by linarith [hb.2], by linarith [hb.1]⟩ ⟨by linarith [ha.2], by linarith [ha.1]⟩
        (by linarith)
      linarith
    · have := tauC_strictMonoOn (a := 1 - 2 * a) (b := 1 - 2 * b)
        ⟨by linarith [ha.2], by linarith [ha.1]⟩ ⟨by linarith [hb.2], by linarith [hb.1]⟩
        (by linarith)
      linarith
  · intro y hy
    have hc : ContinuousOn (fun s : ℝ => tauC (1 - 2 * s)) (Set.Icc 0 (1 / 2)) :=
      (tauC_cont.comp (by fun_prop)).continuousOn
    have := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 / 2 by norm_num) hc
    have e1 : tauC (1 - 2 * (1 / 2 : ℝ)) = 0 := by norm_num [h0]
    have e2 : tauC (1 - 2 * (0 : ℝ)) = 1 := by norm_num [h1]
    rw [e1, e2] at this
    exact this hy

/-! ### Rayleigh quotient helpers -/

private def rq (N : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : ℝ := v ⬝ᵥ (N *ᵥ v)

private theorem abs_le_one_of_sph (v : Sph3) (i : Fin 3) : |(v : Fin 3 → ℝ) i| ≤ 1 := by
  have h := v.2
  simp only [dotProduct, Fin.sum_univ_three] at h
  have h0 := sq_nonneg ((v : Fin 3 → ℝ) 0)
  have h1 := sq_nonneg ((v : Fin 3 → ℝ) 1)
  have h2 := sq_nonneg ((v : Fin 3 → ℝ) 2)
  have key : ∀ x : ℝ, x ^ 2 ≤ 1 → |x| ≤ 1 := fun x hx => by
    rw [abs_le]; constructor <;> nlinarith
  have a0 : (v : Fin 3 → ℝ) 0 ^ 2 ≤ 1 := by nlinarith
  have a1 : (v : Fin 3 → ℝ) 1 ^ 2 ≤ 1 := by nlinarith
  have a2 : (v : Fin 3 → ℝ) 2 ^ 2 ≤ 1 := by nlinarith
  fin_cases i
  · exact key _ a0
  · exact key _ a1
  · exact key _ a2

private theorem term_bd (a b n : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * n * b| ≤ |n| := by
  rw [abs_mul, abs_mul]
  have := abs_nonneg n
  have := abs_nonneg a
  have := abs_nonneg b
  calc |a| * |n| * |b| ≤ 1 * |n| * 1 := by gcongr
    _ = |n| := by ring

private theorem rq_bdd (N : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ C : ℝ, ∀ v : Sph3, |rq N v| ≤ C := by
  refine ⟨∑ i, ∑ j, |N i j|, fun v => ?_⟩
  have hb := abs_le_one_of_sph v
  simp only [rq, dotProduct, mulVec, Fin.sum_univ_three]
  set a := (v : Fin 3 → ℝ)
  have t : ∀ i j, |a i * N i j * a j| ≤ |N i j| := fun i j => term_bd _ _ _ (hb i) (hb j)
  have t' : ∀ i j, -|N i j| ≤ a i * N i j * a j ∧ a i * N i j * a j ≤ |N i j| :=
    fun i j => abs_le.mp ((t i j).trans le_rfl)
  rw [abs_le]
  constructor <;>
  · have := t' 0 0; have := t' 0 1; have := t' 0 2; have := t' 1 0; have := t' 1 1
    have := t' 1 2; have := t' 2 0; have := t' 2 1; have := t' 2 2
    nlinarith [this]

private theorem sph_nonempty : Nonempty Sph3 := ⟨⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three]⟩⟩

private theorem le_numax (N : Matrix (Fin 3) (Fin 3) ℝ) (v : Sph3) :
    (v : Fin 3 → ℝ) ⬝ᵥ (N *ᵥ v) ≤ numax N := by
  obtain ⟨C, hC⟩ := rq_bdd N
  exact le_ciSup (f := fun v : Sph3 => (v : Fin 3 → ℝ) ⬝ᵥ (N *ᵥ v))
    ⟨C, by rintro _ ⟨w, rfl⟩; exact (le_abs_self _).trans (hC w)⟩ v

private theorem numin_le (N : Matrix (Fin 3) (Fin 3) ℝ) (v : Sph3) :
    numin N ≤ (v : Fin 3 → ℝ) ⬝ᵥ (N *ᵥ v) := by
  obtain ⟨C, hC⟩ := rq_bdd N
  exact ciInf_le (f := fun v : Sph3 => (v : Fin 3 → ℝ) ⬝ᵥ (N *ᵥ v))
    ⟨-C, by rintro _ ⟨w, rfl⟩; exact (neg_le_neg_iff.mpr (hC w)).trans (neg_abs_le _)⟩ v

private theorem numax_le (N : Matrix (Fin 3) (Fin 3) ℝ) {a : ℝ}
    (h : ∀ v : Sph3, (v : Fin 3 → ℝ) ⬝ᵥ (N *ᵥ v) ≤ a) : numax N ≤ a :=
  haveI := sph_nonempty
  ciSup_le h

private theorem le_numin (N : Matrix (Fin 3) (Fin 3) ℝ) {a : ℝ}
    (h : ∀ v : Sph3, a ≤ (v : Fin 3 → ℝ) ⬝ᵥ (N *ᵥ v)) : a ≤ numin N :=
  haveI := sph_nonempty
  le_ciInf h

private theorem numax_eq (N : Matrix (Fin 3) (Fin 3) ℝ) {a : ℝ}
    (h : ∀ v : Sph3, (v : Fin 3 → ℝ) ⬝ᵥ (N *ᵥ v) ≤ a) (v₀ : Sph3)
    (h0 : (v₀ : Fin 3 → ℝ) ⬝ᵥ (N *ᵥ v₀) = a) : numax N = a :=
  le_antisymm (numax_le N h) (h0 ▸ le_numax N v₀)

private theorem numin_eq (N : Matrix (Fin 3) (Fin 3) ℝ) {a : ℝ}
    (h : ∀ v : Sph3, a ≤ (v : Fin 3 → ℝ) ⬝ᵥ (N *ᵥ v)) (v₀ : Sph3)
    (h0 : (v₀ : Fin 3 → ℝ) ⬝ᵥ (N *ᵥ v₀) = a) : numin N = a :=
  le_antisymm (h0 ▸ numin_le N v₀) (le_numin N h)

/-! ### The point `X_σ` -/

theorem xSigmaPoint : XSigmaPoint := by
  intro σ h0 h1 s
  have hσ : √σ ^ 2 = σ := Real.sq_sqrt h0
  have hσ' : √(1 - σ) ^ 2 = 1 - σ := Real.sq_sqrt (by linarith)
  have hst : IsStiefel (XSigma σ) := by
    unfold IsStiefel XSigma
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_succ]; try nlinarith)
  have hN : Nmat (XSigma σ) s = diagonal ![1, σ, 0] := by
    unfold Nmat XSigma
    rw [Matrix.mul_assoc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]; try nlinarith)
  have hq : ∀ v : Fin 3 → ℝ, v ⬝ᵥ (diagonal ![1, σ, 0] *ᵥ v) = v 0 ^ 2 + σ * v 1 ^ 2 := by
    intro v
    simp [dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]
    ring
  have hmax : numax (diagonal ![1, σ, 0]) = 1 := by
    refine numax_eq _ (fun v => ?_) ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three]⟩ ?_
    · rw [hq]
      have h := v.2
      simp only [dotProduct, Fin.sum_univ_three] at h
      nlinarith [sq_nonneg ((v : Fin 3 → ℝ) 0), sq_nonneg ((v : Fin 3 → ℝ) 1),
        sq_nonneg ((v : Fin 3 → ℝ) 2), mul_nonneg h0 (sq_nonneg ((v : Fin 3 → ℝ) 1))]
    · simp [hq]
  have hmin : numin (diagonal ![1, σ, 0]) = 0 := by
    refine numin_eq _ (fun v => ?_) ⟨![0, 0, 1], by simp [dotProduct, Fin.sum_univ_three]⟩ ?_
    · rw [hq]
      positivity
    · simp [hq]
  have hid : numid (diagonal ![1, σ, 0]) = σ := by
    unfold numid
    rw [hmax, hmin]
    simp [Matrix.trace, Fin.sum_univ_three]
  have hg : gap (XSigma σ) s = 1 := by
    unfold gap; rw [hN, hmax, hmin]; norm_num
  refine ⟨hst, hN, hg, ?_⟩
  unfold sy
  rw [hg, hN, hmax, hmin, hid]
  simp
  linarith

/-! ### `ν₁ ≥ ν₂ ≥ ν₃` are the eigenvalues -/

private theorem rq_spectral (N : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.IsHermitian) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (N *ᵥ v) = ∑ j, hN.eigenvalues j * ((hN.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ v) j ^ 2 := by
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hN.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) with hU
  have hspec : N = U * diagonal hN.eigenvalues * Uᵀ := by
    have := hN.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  conv_lhs => rw [hspec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, sq]
  exact Finset.sum_congr rfl (fun x _ => by ring)

private theorem sum_sq_spectral (N : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.IsHermitian) (v : Sph3) :
    ∑ j, ((hN.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ (v : Fin 3 → ℝ)) j ^ 2 = 1 := by
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hN.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) with hU
  have hUU : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hN.eigenvectorUnitary
    simpa [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have h1 : (Uᵀ *ᵥ (v : Fin 3 → ℝ)) ⬝ᵥ (Uᵀ *ᵥ (v : Fin 3 → ℝ)) = 1 := by
    have : (v : Fin 3 → ℝ) ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ (v : Fin 3 → ℝ))) = 1 := by
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]; exact v.2
    rwa [dotProduct_mulVec, ← Matrix.mulVec_transpose] at this
  simpa [dotProduct, sq] using h1

private theorem eigvec_sph (N : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.IsHermitian) (m : Fin 3) :
    (⇑(hN.eigenvectorBasis m) : Fin 3 → ℝ) ⬝ᵥ (⇑(hN.eigenvectorBasis m) : Fin 3 → ℝ) = 1 := by
  have h := hN.eigenvectorBasis.orthonormal.1 m
  have h2 := EuclideanSpace.real_norm_sq_eq (hN.eigenvectorBasis m)
  rw [h] at h2
  simp only [dotProduct]
  simp only [sq] at h2
  rw [← h2]; simp

theorem nuEigenvalues : NuEigenvalues := by
  intro N hN
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3))) with he
  have hev : ∀ j, hN.eigenvalues j = hN.eigenvalues₀ (e.symm j) := fun j => rfl
  set m : Fin 3 := e ⟨0, by simp⟩ with hm
  set l : Fin 3 := e ⟨2, by simp⟩ with hl
  have hm0 : hN.eigenvalues m = hN.eigenvalues₀ ⟨0, by simp⟩ := by simp [hev, hm]
  have hl0 : hN.eigenvalues l = hN.eigenvalues₀ ⟨2, by simp⟩ := by simp [hev, hl]
  have hup : ∀ j, hN.eigenvalues j ≤ hN.eigenvalues m := fun j => by
    rw [hm0, hev]
    exact hN.eigenvalues₀_antitone (Fin.mk_le_of_le_val (by simp))
  have hlo : ∀ j, hN.eigenvalues l ≤ hN.eigenvalues j := fun j => by
    rw [hl0, hev]
    exact hN.eigenvalues₀_antitone (by
      rw [Fin.le_def]; have := (e.symm j).2; simp at this ⊢; omega)
  have hnumax : numax N = hN.eigenvalues m := by
    refine numax_eq N (fun v => ?_) ⟨_, eigvec_sph N hN m⟩ ?_
    · rw [rq_spectral N hN]
      calc _ ≤ ∑ j, hN.eigenvalues m * ((hN.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ (v : Fin 3 → ℝ)) j ^ 2 :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hup j) (sq_nonneg _))
        _ = _ := by rw [← Finset.mul_sum, sum_sq_spectral N hN v, mul_one]
    · simp only
      rw [hN.mulVec_eigenvectorBasis m, dotProduct_smul, eigvec_sph, smul_eq_mul, mul_one]
  have hnumin : numin N = hN.eigenvalues l := by
    refine numin_eq N (fun v => ?_) ⟨_, eigvec_sph N hN l⟩ ?_
    · rw [rq_spectral N hN]
      calc hN.eigenvalues l = ∑ j, hN.eigenvalues l * ((hN.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ (v : Fin 3 → ℝ)) j ^ 2 := by
            rw [← Finset.mul_sum, sum_sq_spectral N hN v, mul_one]
        _ ≤ _ := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hlo j) (sq_nonneg _))
    · simp only
      rw [hN.mulVec_eigenvectorBasis l, dotProduct_smul, eigvec_sph, smul_eq_mul, mul_one]
  have htr : N.trace = hN.eigenvalues₀ ⟨0, by simp⟩ + hN.eigenvalues₀ ⟨1, by simp⟩ + hN.eigenvalues₀ ⟨2, by simp⟩ := by
    have := hN.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at this
    rw [this]
    simp only [hev]
    rw [Equiv.sum_comp e.symm hN.eigenvalues₀]
    exact Fin.sum_univ_three hN.eigenvalues₀
  refine ⟨?_, ?_, ?_⟩
  · rw [hnumax, hm0]
  · unfold numid; rw [hnumax, hnumin, hm0, hl0, htr]; ring
  · rw [hnumin, hl0]


/-! ### Gap bounds -/

private theorem rq_diag (X : Matrix (Fin 3) (Fin 6) ℝ) (d : Fin 6 → ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ ((X * diagonal d * Xᵀ) *ᵥ v) = ∑ j, d j * (Xᵀ *ᵥ v) j ^ 2 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, sq]
  exact Finset.sum_congr rfl (fun x _ => by ring)

private theorem sum_sq_stiefel (X : Matrix (Fin 3) (Fin 6) ℝ) (hX : IsStiefel X) (v : Sph3) :
    (Xᵀ *ᵥ (v : Fin 3 → ℝ)) 0 ^ 2 + (Xᵀ *ᵥ (v : Fin 3 → ℝ)) 1 ^ 2 + (Xᵀ *ᵥ (v : Fin 3 → ℝ)) 2 ^ 2 +
      (Xᵀ *ᵥ (v : Fin 3 → ℝ)) 3 ^ 2 + (Xᵀ *ᵥ (v : Fin 3 → ℝ)) 4 ^ 2 +
      (Xᵀ *ᵥ (v : Fin 3 → ℝ)) 5 ^ 2 = 1 := by
  have h1 : (Xᵀ *ᵥ (v : Fin 3 → ℝ)) ⬝ᵥ (Xᵀ *ᵥ (v : Fin 3 → ℝ)) = 1 := by
    have : (v : Fin 3 → ℝ) ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ (v : Fin 3 → ℝ))) = 1 := by
      rw [Matrix.mulVec_mulVec]
      have hX' : X * Xᵀ = 1 := hX
      rw [hX', Matrix.one_mulVec]; exact v.2
    rwa [dotProduct_mulVec, ← Matrix.mulVec_transpose] at this
  simpa [dotProduct, Fin.sum_univ_six, sq] using h1

private theorem rq_N (X : Matrix (Fin 3) (Fin 6) ℝ) (s : ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (Nmat X s *ᵥ v) = s * ((Xᵀ *ᵥ v) 0 ^ 2 + (Xᵀ *ᵥ v) 1 ^ 2) +
      ((Xᵀ *ᵥ v) 2 ^ 2 + (Xᵀ *ᵥ v) 3 ^ 2) := by
  unfold Nmat
  rw [rq_diag]
  simp [Fin.sum_univ_six]
  ring

private theorem rq_34 (X : Matrix (Fin 3) (Fin 6) ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ ((X * diagonal (![0, 0, 1, 1, 0, 0] : Fin 6 → ℝ) * Xᵀ) *ᵥ v) =
      (Xᵀ *ᵥ v) 2 ^ 2 + (Xᵀ *ᵥ v) 3 ^ 2 := by
  rw [rq_diag]
  simp [Fin.sum_univ_six]

private theorem exists_unit_normal (X : Matrix (Fin 3) (Fin 6) ℝ) (hX : IsStiefel X) :
    ∃ v : Sph3, (Xᵀ *ᵥ (v : Fin 3 → ℝ)) 2 = 0 ∧ (Xᵀ *ᵥ (v : Fin 3 → ℝ)) 3 = 0 ∧
      (Xᵀ *ᵥ (v : Fin 3 → ℝ)) 0 ^ 2 + (Xᵀ *ᵥ (v : Fin 3 → ℝ)) 1 ^ 2 ≤ yv X := by
  by_cases hn : nullVec X = 0
  · -- the columns 3, 4 are dependent: any common orthogonal vector will do
    let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v => ![v ⬝ᵥ Xᵀ 2, v ⬝ᵥ Xᵀ 3]
        map_add' := fun a b => by ext i; fin_cases i <;> simp [add_dotProduct]
        map_smul' := fun c a => by ext i; fin_cases i <;> simp [smul_dotProduct] }
    have hker : LinearMap.ker f ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simp)
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hker
    have hu2 : u ⬝ᵥ Xᵀ 2 = 0 := by
      have := congrFun (LinearMap.mem_ker.mp hu) 0; simpa [f] using this
    have hu3 : u ⬝ᵥ Xᵀ 3 = 0 := by
      have := congrFun (LinearMap.mem_ker.mp hu) 1; simpa [f] using this
    have hpos : 0 < u ⬝ᵥ u := by
      rcases (dotProduct_self_star_nonneg u).lt_or_eq with h | h
      · simpa using h
      · exact absurd (dotProduct_self_eq_zero.mp (by simpa using h.symm)) hu0
    have hr : 0 < √(u ⬝ᵥ u) := Real.sqrt_pos.mpr hpos
    set v : Fin 3 → ℝ := (1 / √(u ⬝ᵥ u)) • u with hv
    have hvv : v ⬝ᵥ v = 1 := by
      rw [hv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have : √(u ⬝ᵥ u) * √(u ⬝ᵥ u) = u ⬝ᵥ u := Real.mul_self_sqrt hpos.le
      field_simp
      linarith
    refine ⟨⟨v, hvv⟩, ?_, ?_, ?_⟩
    · show (Xᵀ 2) ⬝ᵥ v = 0
      rw [hv, dotProduct_smul, dotProduct_comm (Xᵀ 2) u, hu2]; simp
    · show (Xᵀ 3) ⬝ᵥ v = 0
      rw [hv, dotProduct_smul, dotProduct_comm (Xᵀ 3) u, hu3]; simp
    · have h := sum_sq_stiefel X hX ⟨v, hvv⟩
      simp only [yv, hn, ite_true]
      have := sq_nonneg ((Xᵀ *ᵥ v) 2); have := sq_nonneg ((Xᵀ *ᵥ v) 3)
      have := sq_nonneg ((Xᵀ *ᵥ v) 4); have := sq_nonneg ((Xᵀ *ᵥ v) 5)
      linarith
  · set n := nullVec X with hnn
    have hpos : 0 < n ⬝ᵥ n := by
      rcases (dotProduct_self_star_nonneg n).lt_or_eq with h | h
      · simpa using h
      · exact absurd (dotProduct_self_eq_zero.mp (by simpa using h.symm)) hn
    have hr : 0 < √(n ⬝ᵥ n) := Real.sqrt_pos.mpr hpos
    have hsq : √(n ⬝ᵥ n) * √(n ⬝ᵥ n) = n ⬝ᵥ n := Real.mul_self_sqrt hpos.le
    set v : Fin 3 → ℝ := (1 / √(n ⬝ᵥ n)) • n with hv
    have hvv : v ⬝ᵥ v = 1 := by
      rw [hv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      field_simp
      linarith
    have n2 : n ⬝ᵥ Xᵀ 2 = 0 := by rw [hnn, nullVec, dotProduct_comm]; exact dot_self_cross _ _
    have n3 : n ⬝ᵥ Xᵀ 3 = 0 := by rw [hnn, nullVec, dotProduct_comm]; exact dot_cross_self _ _
    refine ⟨⟨v, hvv⟩, ?_, ?_, ?_⟩
    · show (Xᵀ 2) ⬝ᵥ v = 0
      rw [hv, dotProduct_smul, dotProduct_comm (Xᵀ 2) n, n2]; simp
    · show (Xᵀ 3) ⬝ᵥ v = 0
      rw [hv, dotProduct_smul, dotProduct_comm (Xᵀ 3) n, n3]; simp
    · have e0 : (Xᵀ *ᵥ v) 0 = (1 / √(n ⬝ᵥ n)) * (n ⬝ᵥ Xᵀ 0) := by
        show (Xᵀ 0) ⬝ᵥ v = _
        rw [hv, dotProduct_smul, dotProduct_comm (Xᵀ _) n, smul_eq_mul]
      have e1 : (Xᵀ *ᵥ v) 1 = (1 / √(n ⬝ᵥ n)) * (n ⬝ᵥ Xᵀ 1) := by
        show (Xᵀ 1) ⬝ᵥ v = _
        rw [hv, dotProduct_smul, dotProduct_comm (Xᵀ _) n, smul_eq_mul]
      simp only [yv, hn, ite_false, ← hnn]
      rw [e0, e1]
      apply le_of_eq
      field_simp
      nlinarith [hsq]

theorem gapBounds : GapBounds := by
  intro X s hX hs0 hs1
  have hl1_le : l1 X ≤ 1 := by
    refine numax_le _ (fun v => ?_)
    rw [rq_34]
    have h := sum_sq_stiefel X hX v
    nlinarith [sq_nonneg ((Xᵀ *ᵥ (v : Fin 3 → ℝ)) 0), sq_nonneg ((Xᵀ *ᵥ (v : Fin 3 → ℝ)) 1),
      sq_nonneg ((Xᵀ *ᵥ (v : Fin 3 → ℝ)) 4), sq_nonneg ((Xᵀ *ᵥ (v : Fin 3 → ℝ)) 5)]
  have hmin0 : 0 ≤ numin (Nmat X s) := by
    refine le_numin _ (fun v => ?_)
    rw [rq_N]
    positivity
  have hmax_le : numax (Nmat X s) ≤ s + (1 - s) * l1 X := by
    refine numax_le _ (fun v => ?_)
    rw [rq_N]
    have h := sum_sq_stiefel X hX v
    have hb : (Xᵀ *ᵥ (v : Fin 3 → ℝ)) 2 ^ 2 + (Xᵀ *ᵥ (v : Fin 3 → ℝ)) 3 ^ 2 ≤ l1 X := by
      have := le_numax (X * diagonal (![0, 0, 1, 1, 0, 0] : Fin 6 → ℝ) * Xᵀ) v
      rwa [rq_34] at this
    nlinarith [mul_nonneg (sub_nonneg.mpr (show s ≤ 1 by linarith)) (sub_nonneg.mpr hb),
      sq_nonneg ((Xᵀ *ᵥ (v : Fin 3 → ℝ)) 4), sq_nonneg ((Xᵀ *ᵥ (v : Fin 3 → ℝ)) 5),
      mul_nonneg hs0 (sq_nonneg ((Xᵀ *ᵥ (v : Fin 3 → ℝ)) 4)),
      mul_nonneg hs0 (sq_nonneg ((Xᵀ *ᵥ (v : Fin 3 → ℝ)) 5))]
  have hl1_ge : l1 X ≤ numax (Nmat X s) := by
    refine numax_le _ (fun v => ?_)
    refine le_trans ?_ (le_numax (Nmat X s) v)
    rw [rq_34, rq_N]
    nlinarith [mul_nonneg hs0 (sq_nonneg ((Xᵀ *ᵥ (v : Fin 3 → ℝ)) 0)),
      mul_nonneg hs0 (sq_nonneg ((Xᵀ *ᵥ (v : Fin 3 → ℝ)) 1))]
  have hmin_le : numin (Nmat X s) ≤ s * yv X := by
    obtain ⟨v, h2, h3, hy⟩ := exists_unit_normal X hX
    refine (numin_le _ v).trans ?_
    rw [rq_N, h2, h3]
    nlinarith [mul_le_mul_of_nonneg_left hy hs0]
  have hmm : numin (Nmat X s) ≤ numax (Nmat X s) :=
    (numin_le _ ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three]⟩).trans
      (le_numax _ _)
  unfold gap
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr (show s ≤ 1 by linarith)) (sub_nonneg.mpr hl1_le)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hl1_le)]

/-! ### Existence of the Haar law on `St(3,6)` -/

/-- The orthogonal group `O(6)` as a type. -/
private abbrev OG6 := Matrix.orthogonalGroup (Fin 6) ℝ

private instance : CompactSpace OG6 := by
  refine isCompact_iff_compactSpace.mp ?_
  let K : Set (Matrix (Fin 6) (Fin 6) ℝ) := {U | ∀ i j, U i j ∈ Metric.closedBall (0 : ℝ) 1}
  have hK : IsCompact K := by
    have hK' : K = Set.pi Set.univ (fun _ : Fin 6 => Set.pi Set.univ
        (fun _ : Fin 6 => Metric.closedBall (0 : ℝ) 1)) := by
      ext U
      simp only [K, Set.mem_ofPred_eq]
      constructor
      · intro h; exact Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => h i j
      · intro h i j; exact Set.mem_univ_pi.mp (Set.mem_univ_pi.mp h i) j
    rw [hK']
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hK.of_isClosed_subset (isClosed_unitary (R := Matrix (Fin 6) (Fin 6) ℝ)) ?_
  intro U hU i j
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary hU i j

private instance : Nonempty OG6 := ⟨1⟩

/-- The first three rows of an orthogonal `6 × 6` matrix. -/
private def firstRows (R : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 3) (Fin 6) ℝ :=
  R.submatrix (Fin.castLE (by norm_num)) id

private theorem continuous_firstRows : Continuous firstRows :=
  continuous_id.matrix_submatrix _ _

theorem stiefelHaarExists : StiefelHaarExists := by
  let ν : Measure OG6 := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  have hf : Continuous (fun R : OG6 => firstRows (R : Matrix (Fin 6) (Fin 6) ℝ)) :=
    continuous_firstRows.comp continuous_subtype_val
  refine ⟨ν.map (fun R : OG6 => firstRows (R : Matrix (Fin 6) (Fin 6) ℝ)), ?_, ?_, ?_⟩
  · infer_instance
  · have hcl : IsClosed {X : Matrix (Fin 3) (Fin 6) ℝ | IsStiefel X} :=
      isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
    rw [ae_map_iff hf.measurable.aemeasurable hcl.measurableSet]
    refine Filter.Eventually.of_forall (fun R => ?_)
    show firstRows (R : Matrix (Fin 6) (Fin 6) ℝ) * (firstRows (R : Matrix (Fin 6) (Fin 6) ℝ))ᵀ = 1
    have hR : (R : Matrix (Fin 6) (Fin 6) ℝ) * (R : Matrix (Fin 6) (Fin 6) ℝ)ᵀ = 1 := by
      have := Unitary.coe_mul_star_self R
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    have : firstRows (R : Matrix (Fin 6) (Fin 6) ℝ) * (firstRows (R : Matrix (Fin 6) (Fin 6) ℝ))ᵀ =
        ((R : Matrix (Fin 6) (Fin 6) ℝ) * (R : Matrix (Fin 6) (Fin 6) ℝ)ᵀ).submatrix
          (Fin.castLE (by norm_num)) (Fin.castLE (by norm_num)) := by
      unfold firstRows
      ext i j
      simp [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [this, hR]
    ext i j
    simp [Matrix.one_apply, Fin.ext_iff]
  · intro R' hR'
    set R'' : OG6 := ⟨R', hR'⟩
    have hm : Measurable (fun R : OG6 => R * R'') := (continuous_id.mul continuous_const).measurable
    have hinv : ν.map (fun R : OG6 => R * R'') = ν := Rqc.map_mul_right_of_haar_prob ν R''
    have hm2 : Measurable (fun X : Matrix (Fin 3) (Fin 6) ℝ => X * R') :=
      (continuous_id.matrix_mul continuous_const).measurable
    rw [Measure.map_map hm2 hf.measurable]
    have : ((fun X : Matrix (Fin 3) (Fin 6) ℝ => X * R') ∘
        fun R : OG6 => firstRows (R : Matrix (Fin 6) (Fin 6) ℝ)) =
        (fun R : OG6 => firstRows (R : Matrix (Fin 6) (Fin 6) ℝ)) ∘ (fun R : OG6 => R * R'') := by
      funext R
      have hc : ((R * R'' : OG6) : Matrix (Fin 6) (Fin 6) ℝ) =
          (R : Matrix (Fin 6) (Fin 6) ℝ) * R' := rfl
      show firstRows (R : Matrix (Fin 6) (Fin 6) ℝ) * R' = firstRows ((R * R'' : OG6) : Matrix (Fin 6) (Fin 6) ℝ)
      rw [hc]
      unfold firstRows
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    rw [this, ← Measure.map_map hf.measurable hm, hinv]

end NewEigenvalues

import RqcLean.Spectral.HarishChandra.Peel
import RqcLean.Spectral.HarishChandra.Secular
import Mathlib.Data.Fin.Tuple.Sort
import RqcLean.Haar.Basic
import RqcLean.Haar.Commutant
import RqcLean.Haar.Conj
import RqcLean.Matrix.Cholesky
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.Psi

/-!
# HC stage S6: assembly of Harish-Chandra's formula

`hc_plan.md`, stage S6. Main result: `Rqc.HC.harishChandra (d : ℕ) : Rqc.Spectral.HarishChandra d`.

Induction on `d = k + 1`. For `y` strictly increasing (WLOG, `Tuple.sort` + `spsi_nodes_perm` +
`permU`), `z = y⁻¹` is strictly decreasing and (`psi_diag_eq`)

  `ψ_α(diag y) = Q(y) · a_α(y)/Δ(α)`,   `Q(y)` independent of `α`,

by: peeling (`psi_peel`); on the full-measure event `|V₀·|² = φ(ν)`, `ν ∈ box z` (S4+S5), the
integrand is `h(ν) = (∏ν/∏z)^{s₀} ψ^{alt}_{α'}(ν⁻¹)` (`integrand_eq`, induction hypothesis inside);
Dixon–Anderson (`lintegral_rowNormSq_haar_box`, with the measurable function
`Function.extend (φ|_box) h 0`, Lusin–Souslin via `ContinuousOn.measurableEmbedding`);
`h(ν)Δ⁺(ν)/Δ⁺(z) = C · det[ν_j^{γ_l}]` (`hfun_mul_density`); the box integral (`integral_box_det_rpow`)
and algebra (`final_algebra`).  `Q(y)` is then eliminated with `α = δ` (`ψ_δ = 1`), which avoids
tracking the signs of `Δ(δ)` and `a_δ(y)`.
-/

open Matrix MeasureTheory Finset
open scoped ComplexOrder ENNReal

noncomputable section

namespace Rqc.HC

open Rqc.Spherical (staircase vand alternant)

/-! ## Algebraic lemmas -/

/-- `Δ(α) = ∏_l (α_{l+1} − α_0) · Δ(α ∘ succ)` -/
theorem vand_succ {k : ℕ} (α : Fin (k + 1) → ℝ) :
    vand α = (∏ l : Fin k, (α l.succ - α 0)) * vand (fun j => α j.succ) := by
  unfold vand
  rw [det_vandermonde, det_vandermonde]
  have h : ∀ {n : ℕ} (v : Fin n → ℝ), ∏ i, ∏ j ∈ Ioi i, (v j - v i)
      = ∏ i, ∏ j, if i < j then v j - v i else 1 := by
    intro n v
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter, Finset.filter_lt_eq_Ioi]
  rw [h, h, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ, lt_self_iff_false, ite_false, one_mul, Fin.succ_pos, ite_true,
    Fin.succ_lt_succ_iff, Fin.not_lt_zero]

/-- permuting the nodes changes the alternant by the sign -/
theorem alternant_nodes_perm {d : ℕ} (y β : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    alternant (y ∘ σ) β = (Equiv.Perm.sign σ : ℤ) * alternant y β := by
  unfold alternant
  have : (Matrix.of fun i j => (y ∘ σ) i ^ β j) = (Matrix.of fun i j => y i ^ β j).submatrix σ id := by
    ext i j; simp
  rw [this, det_permute]

theorem spsi_nodes_perm {d : ℕ} (α y : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    Rqc.Spherical.psi α (y ∘ σ) = Rqc.Spherical.psi α y := by
  unfold Rqc.Spherical.psi
  rw [alternant_nodes_perm, alternant_nodes_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, neg_div_neg_eq]

/-- `(ν⁻¹)^β = ν^{-c} ν^{c-β}` row by row -/
theorem alternant_inv {k : ℕ} {ν : Fin k → ℝ} (hν : ∀ j, 0 < ν j) (β : Fin k → ℝ) (c : ℝ) :
    alternant (fun j => (ν j)⁻¹) β
      = (∏ j, ν j ^ (-c)) * (Matrix.of fun j l => ν j ^ (c - β l)).det := by
  unfold alternant
  rw [← det_mul_column]
  congr 1
  ext j l
  simp only [of_apply]
  rw [Real.inv_rpow (hν j).le, ← Real.rpow_neg (hν j).le, ← Real.rpow_add (hν j)]
  congr 1; ring

theorem alternant_inv_staircase {k : ℕ} {ν : Fin k → ℝ} (hν : ∀ j, 0 < ν j) :
    alternant (fun j => (ν j)⁻¹) (staircase k)
      = (∏ j, ν j ^ (-((k : ℝ) - 1))) * (vdmSign k * vdmP ν) := by
  rw [alternant_inv hν _ ((k : ℝ) - 1), ← det_vandermonde_eq_vdmSign_mul]
  congr 1
  congr 1
  ext j l
  simp only [of_apply, vandermonde_apply, staircase]
  rw [← Real.rpow_natCast]
  congr 1; ring

theorem vdmSign_ne_zero (n : ℕ) : vdmSign n ≠ 0 := by
  intro h
  have := abs_vdmSign n
  rw [h, abs_zero] at this
  exact zero_ne_one this

/-! ## The induction data -/

section Data
variable {k : ℕ}

/-- `s₀ = α₀ − δ₀` -/
def sZero (α : Fin (k + 1) → ℝ) : ℝ := α 0 - staircase (k + 1) 0

/-- the exponents `γ_l = s₀ + k − 1 − α_{l+1}` of the box integrand -/
def gam (α : Fin (k + 1) → ℝ) (l : Fin k) : ℝ := sZero α + (k : ℝ) - 1 - α l.succ

/-- the box integrand before the density: `(∏ν/∏z)^{s₀} ψ_{α'}(ν⁻¹)` -/
def hfun (z : Fin (k + 1) → ℝ) (α : Fin (k + 1) → ℝ) (ν : Fin k → ℝ) : ℝ :=
  ((∏ j, ν j) / (∏ i, z i)) ^ sZero α * Rqc.Spherical.psi (fun j => α j.succ) (fun j => (ν j)⁻¹)

/-- the constant in front of the box determinant -/
def cC (z : Fin (k + 1) → ℝ) (α : Fin (k + 1) → ℝ) : ℝ :=
  (∏ i, z i) ^ (-sZero α) * vand (staircase k) / (vand (fun j => α j.succ) * (vdmSign k * vdmP z))

theorem staircase_zero : staircase (k + 1) 0 = k := by
  simp [staircase]

theorem gam_add_one (α : Fin (k + 1) → ℝ) (l : Fin k) : gam α l + 1 = α 0 - α l.succ := by
  simp only [gam, sZero, staircase_zero]; ring

/-- pointwise algebra: `h(ν) Δ⁺(ν)/Δ⁺(z) = C · det[ν_j^{γ_l}]` -/
theorem hfun_mul_density (z : Fin (k + 1) → ℝ) (hz : ∀ i, 0 < z i) (hvz : vdmP z ≠ 0)
    (α : Fin (k + 1) → ℝ) (hα' : vand (fun j => α j.succ) ≠ 0)
    {ν : Fin k → ℝ} (hν : ∀ j, 0 < ν j) (hvν : vdmP ν ≠ 0) :
    hfun z α ν * (vdmP ν / vdmP z)
      = cC z α * (Matrix.of fun j l => ν j ^ gam α l).det := by
  unfold hfun cC Rqc.Spherical.psi
  have hA := alternant_inv hν (fun j => α j.succ) (sZero α + (k : ℝ) - 1)
  rw [alternant_inv_staircase hν, hA]
  have hD : (Matrix.of fun j l => ν j ^ (sZero α + (k : ℝ) - 1 - α l.succ))
      = Matrix.of fun j l => ν j ^ gam α l := rfl
  rw [hD]
  set D := (Matrix.of fun j l => ν j ^ gam α l).det
  have hP : 0 < ∏ j, ν j := Finset.prod_pos fun j _ => hν j
  have hZ : 0 < ∏ i, z i := Finset.prod_pos fun i _ => hz i
  rw [Real.finsetProd_rpow _ _ (fun j _ => (hν j).le), Real.finsetProd_rpow _ _ (fun j _ => (hν j).le),
    Real.div_rpow hP.le hZ.le]
  set P := ∏ j, ν j
  set Z := ∏ i, z i
  have e1 : P ^ (-(sZero α + (k : ℝ) - 1)) = (P ^ sZero α)⁻¹ * P ^ (-((k : ℝ) - 1)) := by
    rw [← Real.rpow_neg hP.le, ← Real.rpow_add hP]; congr 1; ring
  rw [e1, Real.rpow_neg hZ.le]
  have h1 : P ^ sZero α ≠ 0 := (Real.rpow_pos_of_pos hP _).ne'
  have h2 : P ^ (-((k : ℝ) - 1)) ≠ 0 := (Real.rpow_pos_of_pos hP _).ne'
  have h3 : Z ^ sZero α ≠ 0 := (Real.rpow_pos_of_pos hZ _).ne'
  have h4 := vdmSign_ne_zero k
  field_simp

/-- the right-hand side of the box integral, back in the variables `y = z⁻¹` -/
theorem det_boxRHS (y : Fin (k + 1) → ℝ) (hy : ∀ i, 0 < y i) (α : Fin (k + 1) → ℝ) :
    (Matrix.of fun (j l : Fin (k + 1)) =>
        (y j)⁻¹ ^ (Fin.lastCases (0 : ℝ) (fun l' => gam α l' + 1) l : ℝ)).det
      = (∏ j, y j ^ (-α 0)) * (((Equiv.Perm.sign (finRotate (k + 1)) : ℤ) : ℝ) * alternant y α) := by
  rw [← Rqc.Spherical.alternant_perm, Rqc.Spherical.alternant, ← det_mul_column]
  congr 1
  ext j l
  simp only [of_apply, Function.comp_apply]
  rw [Real.inv_rpow (hy j).le, ← Real.rpow_neg (hy j).le, ← Real.rpow_add (hy j)]
  congr 1
  refine Fin.lastCases ?_ (fun l' => ?_) l
  · simp
  · rw [Fin.lastCases_castSucc, gam_add_one, finRotate_apply, Fin.coeSucc_eq_succ]; ring

theorem prod_mul_vand_succ (α : Fin (k + 1) → ℝ) :
    (∏ l : Fin k, (α 0 - α l.succ)) * vand (fun j => α j.succ) = (-1) ^ k * vand α := by
  rw [vand_succ α, ← mul_assoc]
  congr 1
  rw [show (fun l : Fin k => α 0 - α l.succ) = fun l => -(α l.succ - α 0) from
    funext fun l => by ring, Finset.prod_neg]
  simp

/-- the `α`-independent constant -/
def Qc (y : Fin (k + 1) → ℝ) : ℝ :=
  (k.factorial : ℝ) * (∏ i, y i) ^ (-(k : ℝ)) * vand (staircase k)
    * ((Equiv.Perm.sign (finRotate (k + 1)) : ℤ) : ℝ) / (vdmSign k * vdmP (fun i => (y i)⁻¹) * (-1) ^ k)

theorem final_algebra (y : Fin (k + 1) → ℝ) (hy : ∀ i, 0 < y i)
    {α : Fin (k + 1) → ℝ} (hα : Function.Injective α) :
    (k.factorial : ℝ) * (cC (fun i => (y i)⁻¹) α * ((∏ l, (gam α l + 1)⁻¹) *
      (Matrix.of fun (j l : Fin (k + 1)) =>
        (y j)⁻¹ ^ (Fin.lastCases (0 : ℝ) (fun l' => gam α l' + 1) l : ℝ)).det))
      = Qc y * alternant y α / vand α := by
  have hvα : vand α ≠ 0 := det_vandermonde_ne_zero_iff.2 hα
  have hvα' : vand (fun j => α j.succ) ≠ 0 :=
    det_vandermonde_ne_zero_iff.2 (hα.comp (Fin.succ_injective _))
  have hprod : ∏ l : Fin k, (α 0 - α l.succ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => sub_ne_zero.2 fun h => Fin.succ_ne_zero l (hα h).symm
  rw [det_boxRHS y hy α]
  simp_rw [gam_add_one]
  rw [Finset.prod_inv_distrib]
  have hY : 0 < ∏ i, y i := Finset.prod_pos fun i _ => hy i
  have hZ : ∏ i, (y i)⁻¹ = (∏ i, y i)⁻¹ := Finset.prod_inv_distrib _
  unfold cC Qc
  rw [hZ, Real.finsetProd_rpow _ _ (fun j _ => (hy j).le), Real.inv_rpow hY.le,
    ← Real.rpow_neg hY.le, neg_neg]
  have hpow : (∏ i, y i) ^ sZero α * (∏ i, y i) ^ (-α 0) = (∏ i, y i) ^ (-(k : ℝ)) := by
    rw [← Real.rpow_add hY]; congr 1; simp only [sZero, staircase_zero]; ring
  have hpv := prod_mul_vand_succ α
  set Y := ∏ i, y i
  set P := ∏ l : Fin k, (α 0 - α l.succ)
  have h4 := vdmSign_ne_zero k
  have h5 : ((-1 : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← hpow]
  field_simp
  linear_combination (vand (staircase k) * alternant y α / vdmP fun i => 1 / y i) * hpv.symm

end Data

/-! ## The pointwise identity -/

section Pointwise
variable {k : ℕ}

theorem cj_diag_zero_zero (V : Rqc.UG (k + 1)) (y : Fin (k + 1) → ℝ) :
    (Rqc.cj V (diagonal fun i => (y i : ℂ)) 0 0).re = ∑ i, rowNormSq V i * y i := by
  have h : Rqc.cj V (diagonal fun i => (y i : ℂ)) 0 0
      = ((∑ i, rowNormSq V i * y i : ℝ) : ℂ) := by
    show ((V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) * diagonal (fun i => (y i : ℂ)) * star V) 0 0 = _
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, rowNormSq, Complex.normSq_eq_conj_mul_self]
    simp only [RCLike.star_def]
    ring
  rw [h, Complex.ofReal_re]

/-- Lagrange at `x = 0`: `Σᵢ wᵢ / zᵢ = ∏ ν / ∏ z` -/
theorem sum_phiW_div {z : Fin (k + 1) → ℝ} (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (ν : Fin k → ℝ) : ∑ i, phiW z ν i * (z i)⁻¹ = (∏ j, ν j) / ∏ i, z i := by
  have h := sum_phiW_mul_prod_eval hz ν 0
  simp only [zero_sub, Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
  have hZ : ∏ i, z i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hz0 i
  have he : ∀ i, ∏ m ∈ univ.erase i, z m = (∏ m, z m) * (z i)⁻¹ := by
    intro i
    rw [← Finset.prod_erase_mul univ z (Finset.mem_univ i), mul_assoc, mul_inv_cancel₀ (hz0 i),
      mul_one]
  simp_rw [he] at h
  rw [eq_div_iff hZ]
  have h1 : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ h1
  rw [← h, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- the inverse of `U diag(ν) U†` -/
theorem inv_unitary_diag {k : ℕ} {U : Matrix (Fin k) (Fin k) ℂ} (hU : U ∈ unitary (Matrix (Fin k) (Fin k) ℂ))
    {ν : Fin k → ℝ} (hν : ∀ j, ν j ≠ 0) :
    (U * diagonal (fun j => (ν j : ℂ)) * star U)⁻¹
      = U * diagonal (fun j => (((ν j)⁻¹ : ℝ) : ℂ)) * star U := by
  refine Matrix.inv_eq_right_inv ?_
  have hd : diagonal (fun j => (ν j : ℂ)) * diagonal (fun j => (((ν j)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    push_cast
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hν i))
  calc _ = U * diagonal (fun j => (ν j : ℂ)) * (star U * U)
        * diagonal (fun j => (((ν j)⁻¹ : ℝ) : ℂ)) * star U := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [Unitary.star_mul_self_of_mem hU, Matrix.mul_one, Matrix.mul_assoc U, hd, Matrix.mul_one,
        Unitary.mul_star_self_of_mem hU]

/-- the inverse of `V diag(y) V†` -/
theorem inv_cj_diag (V : Rqc.UG (k + 1)) {y : Fin (k + 1) → ℝ} (hy : ∀ i, 0 < y i) :
    (Rqc.cj V (diagonal fun i => (y i : ℂ)))⁻¹
      = (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) * diagonal (fun i => (((y i)⁻¹ : ℝ) : ℂ))
          * star (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :=
  inv_unitary_diag V.2 fun i => (hy i).ne'

/-- **The pointwise identity**: on the event `|V₀·|² = φ(ν)`, `ν ∈ box z`, the peeled integrand is
`h(ν)` (induction hypothesis used for the inner `ψ`). -/
theorem integrand_eq (IH : Rqc.Spectral.HarishChandra k) {y : Fin (k + 1) → ℝ} (hy : ∀ i, 0 < y i)
    (hmono : StrictMono y) {α : Fin (k + 1) → ℝ} (hα : Function.Injective α)
    (V : Rqc.UG (k + 1)) {ν : Fin k → ℝ} (hν : ν ∈ box (fun i => (y i)⁻¹))
    (hw : rowNormSq V = phiW (fun i => (y i)⁻¹) ν) :
    Rqc.pivots (Rqc.cj V (diagonal fun i => (y i : ℂ))) 0 ^ (α 0 - staircase (k + 1) 0)
        * Rqc.Spectral.psi (fun j => α j.succ) (schurC (Rqc.cj V (diagonal fun i => (y i : ℂ))))
      = hfun (fun i => (y i)⁻¹) α ν := by
  set z : Fin (k + 1) → ℝ := fun i => (y i)⁻¹ with hzdef
  have hz : StrictAnti z := fun a b hab => inv_strictAntiOn (hy a) (hy b) (hmono hab)
  have hzpos : ∀ i, 0 < z i := fun i => inv_pos.2 (hy i)
  have hνpos : ∀ j, 0 < ν j := fun j => (hzpos _).trans (mem_box.1 hν j).1
  set M := Rqc.cj V (diagonal fun i => (y i : ℂ)) with hMdef
  have hM : M.PosDef := Rqc.cj_posDef (Rqc.Spectral.diagonal_posDef hy) V
  -- the first pivot
  have hpiv : Rqc.pivots M 0 = (∏ j, ν j) / ∏ i, z i := by
    rw [pivots_zero, hMdef, cj_diag_zero_zero, hw, ← sum_phiW_div hz.injective
      (fun i => (hzpos i).ne') ν]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hzdef, inv_inv]
  -- the Schur complement
  have hw' : ∀ i, Complex.normSq ((V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) 0 i) = phiW z ν i :=
    fun i => congrFun hw i
  obtain ⟨U, hU, hUeq⟩ := exists_unitary_compression hz hν (V : Matrix _ _ ℂ) V.2 hw'
  have hinv : (schurC M)⁻¹ = U * diagonal (fun j => (ν j : ℂ)) * star U := by
    rw [schurC_inv hM, hMdef, inv_cj_diag V hy, ← hUeq]
  have hS : schurC M = Rqc.cj ⟨U, hU⟩ (diagonal fun j => (((ν j)⁻¹ : ℝ) : ℂ)) := by
    rw [← Matrix.nonsing_inv_nonsing_inv (schurC M)
      ((isUnit_iff_isUnit_det _).1 (posDef_schurC hM).isUnit), hinv,
      inv_unitary_diag hU fun j => (hνpos j).ne']
  have hpsi : Rqc.Spectral.psi (fun j => α j.succ) (schurC M)
      = Rqc.Spherical.psi (fun j => α j.succ) (fun j => (ν j)⁻¹) := by
    rw [hS, Rqc.Spectral.psi_conj]
    refine (IH.formula (fun j => (ν j)⁻¹) (fun j => inv_pos.2 (hνpos j)) ?_ _
      (hα.comp (Fin.succ_injective _))).symm
    exact inv_injective.comp (strictAnti_of_mem_box hz hν).injective
  rw [hpiv, hpsi]
  rfl

end Pointwise

/-! ## Measurability and continuity of determinants of explicit matrices -/

section Regularity

theorem measurable_det_of {m : Type*} [MeasurableSpace m] {n : ℕ} {f : m → Fin n → Fin n → ℝ}
    (hf : ∀ i j, Measurable fun x => f x i j) : Measurable fun x => (Matrix.of (f x)).det := by
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hf _ _).const_mul _

theorem continuousOn_det_of {m : Type*} [TopologicalSpace m] {s : Set m} {n : ℕ}
    {f : m → Fin n → Fin n → ℝ} (hf : ∀ i j, ContinuousOn (fun x => f x i j) s) :
    ContinuousOn (fun x => (Matrix.of (f x)).det) s := by
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  exact continuousOn_finsetSum _ fun σ _ =>
    continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => hf _ _)

theorem measurable_alternant_inv {k : ℕ} (β : Fin k → ℝ) :
    Measurable fun ν : Fin k → ℝ => alternant (fun j => (ν j)⁻¹) β :=
  measurable_det_of fun i _ => ((measurable_pi_apply i).inv).pow_const _

theorem measurable_hfun {k : ℕ} (z α : Fin (k + 1) → ℝ) : Measurable (hfun z α) := by
  unfold hfun Rqc.Spherical.psi
  refine Measurable.mul ?_ (measurable_const.mul
    ((measurable_alternant_inv _).div (measurable_alternant_inv _)))
  exact ((Finset.measurable_prod _ fun j _ => measurable_pi_apply j).div_const _).pow_const _

theorem integrableOn_det_box {k : ℕ} {z : Fin (k + 1) → ℝ} (hz : StrictAnti z)
    (hzlast : 0 < z (Fin.last k)) (γ : Fin k → ℝ) :
    IntegrableOn (fun ν : Fin k → ℝ => (Matrix.of fun j l => ν j ^ γ l).det) (box z) := by
  have hc : ContinuousOn (fun ν : Fin k → ℝ => (Matrix.of fun j l => ν j ^ γ l).det)
      (Set.Icc (fun j : Fin k => z j.succ) (fun j => z j.castSucc)) := by
    refine continuousOn_det_of fun j l => ?_
    refine (continuous_apply j).continuousOn.rpow_const fun ν hν => Or.inl ?_
    have h1 : z j.succ ≤ ν j := hν.1 j
    have h2 : 0 < z j.succ := lt_of_lt_of_le hzlast (hz.antitone (Fin.le_last _))
    exact (h2.trans_le h1).ne'
  exact (hc.integrableOn_compact isCompact_Icc).mono_set (box_subset_Icc z)

end Regularity

/-! ## The induction step -/

section Step
variable {k : ℕ}

theorem hfun_pos (IH : Rqc.Spectral.HarishChandra k) {z : Fin (k + 1) → ℝ} (hz : StrictAnti z)
    (hzpos : ∀ i, 0 < z i) {α : Fin (k + 1) → ℝ} (hα : Function.Injective α)
    {ν : Fin k → ℝ} (hν : ν ∈ box z) : 0 < hfun z α ν := by
  have hνpos : ∀ j, 0 < ν j := fun j => (hzpos _).trans (mem_box.1 hν j).1
  unfold hfun
  refine mul_pos (Real.rpow_pos_of_pos (div_pos (Finset.prod_pos fun j _ => hνpos j)
    (Finset.prod_pos fun i _ => hzpos i)) _) ?_
  rw [IH.formula (fun j => (ν j)⁻¹) (fun j => inv_pos.2 (hνpos j))
    (inv_injective.comp (strictAnti_of_mem_box hz hν).injective) (fun j => α j.succ)
    (hα.comp (Fin.succ_injective _))]
  exact Rqc.Spectral.psi_pos _ (Rqc.Spectral.diagonal_posDef fun j => inv_pos.2 (hνpos j))

theorem continuous_phiW (z : Fin (k + 1) → ℝ) : Continuous (phiW (k := k) z) :=
  continuous_pi fun _ =>
    (continuous_finsetProd _ fun j _ => continuous_const.sub (continuous_apply j)).div_const _

theorem injOn_phiW {z : Fin (k + 1) → ℝ} (hz : StrictAnti z) : Set.InjOn (phiW z) (box z) :=
  fun _ hν _ hμ h => phi_injOn hz hν hμ (funext fun i => congrFun h i.castSucc)

/-- **Induction step**, at increasing simple positive spectrum: `ψ_α(diag y) = Q(y) a_α(y)/Δ(α)`
with `Q(y)` independent of `α`. -/
theorem psi_diag_eq (IH : Rqc.Spectral.HarishChandra k) {y : Fin (k + 1) → ℝ} (hy : ∀ i, 0 < y i)
    (hmono : StrictMono y) {α : Fin (k + 1) → ℝ} (hα : Function.Injective α) :
    Rqc.Spectral.psi α (diagonal fun i => (y i : ℂ)) = Qc y * alternant y α / vand α := by
  set z : Fin (k + 1) → ℝ := fun i => (y i)⁻¹ with hzdef
  have hz : StrictAnti z := fun a b hab => inv_strictAntiOn (hy a) (hy b) (hmono hab)
  have hzpos : ∀ i, 0 < z i := fun i => inv_pos.2 (hy i)
  have hX := Rqc.Spectral.diagonal_posDef hy
  set F : Rqc.UG (k + 1) → ℝ := fun V =>
    Rqc.pivots (Rqc.cj V (diagonal fun i => (y i : ℂ))) 0 ^ (α 0 - staircase (k + 1) 0)
      * Rqc.Spectral.psi (fun j => α j.succ) (schurC (Rqc.cj V (diagonal fun i => (y i : ℂ))))
    with hFdef
  rw [psi_peel α hX]
  change ∫ V, F V ∂Rqc.haarU = _
  -- the measurable embedding of the box
  set e : box z → (Fin (k + 1) → ℝ) := (box z).domRestrict (phiW z) with hedef
  have hE : MeasurableEmbedding e :=
    ContinuousOn.measurableEmbedding (measurableSet_box z) (continuous_phiW z).continuousOn
      (injOn_phiW hz)
  set G : (Fin (k + 1) → ℝ) → ℝ≥0∞ :=
    Function.extend e (fun ν => ENNReal.ofReal (hfun z α ν.1)) 0 with hGdef
  have hGm : Measurable G := hE.measurable_extend
    ((measurable_hfun z α).comp measurable_subtype_coe).ennreal_ofReal measurable_const
  have hGe : ∀ ν (hν : ν ∈ box z), G (phiW z ν) = ENNReal.ofReal (hfun z α ν) :=
    fun ν hν => hE.injective.extend_apply _ _ (⟨ν, hν⟩ : box z)
  have hGfin : ∀ w, G w < ∞ := by
    classical
    intro w
    rw [hGdef, Function.extend_def]
    split_ifs
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  -- almost every row lies in the image of the box
  have hrange : MeasurableSet (Set.range e)ᶜ := hE.measurableSet_range.compl
  have hae : ∀ᵐ V ∂Rqc.haarU, rowNormSq V ∈ Set.range e := by
    rw [ae_iff]
    have h1 : Rqc.haarU {V : Rqc.UG (k + 1) | ¬rowNormSq V ∈ Set.range e}
        = ∫⁻ V, (Set.range e)ᶜ.indicator 1 (rowNormSq V) ∂Rqc.haarU := by
      show Rqc.haarU (rowNormSq ⁻¹' (Set.range e)ᶜ) = _
      rw [← lintegral_indicator_one (measurable_rowNormSq hrange)]
      rfl
    rw [h1, lintegral_rowNormSq_haar_box hz _ (measurable_one.indicator hrange)]
    have h2 : ∫⁻ ν in box z, (Set.range e)ᶜ.indicator 1 (phiW z ν)
        * ENNReal.ofReal (vdmP ν / vdmP z) = ∫⁻ ν in box z, 0 := by
      refine setLIntegral_congr_fun (measurableSet_box z) fun ν hν => ?_
      rw [Set.indicator_of_notMem (by rw [Set.mem_compl_iff, not_not]; exact ⟨⟨ν, hν⟩, rfl⟩),
        zero_mul]
    rw [h2, lintegral_zero, mul_zero]
  -- `F` is `G ∘ rowNormSq` almost everywhere
  have hFae : F =ᵐ[Rqc.haarU] fun V => (G (rowNormSq V)).toReal := by
    filter_upwards [hae] with V hV
    obtain ⟨⟨ν, hν⟩, hνe⟩ := hV
    have hνe' : rowNormSq V = phiW z ν := hνe.symm
    rw [hνe', hGe ν hν, ENNReal.toReal_ofReal (hfun_pos IH hz hzpos hα hν).le]
    exact integrand_eq IH hy hmono hα V hν hνe'
  rw [integral_congr_ae hFae, integral_toReal (f := fun V => G (rowNormSq V))
    (hGm.comp measurable_rowNormSq).aemeasurable
    (ae_of_all _ fun V => hGfin _), lintegral_rowNormSq_haar_box hz G hGm]
  -- the box integral
  have hzlast : 0 < z (Fin.last k) := hzpos _
  have hvz : vdmP z ≠ 0 := (vdmP_pos hz).ne'
  have hvα' : vand (fun j => α j.succ) ≠ 0 :=
    det_vandermonde_ne_zero_iff.2 (hα.comp (Fin.succ_injective _))
  have hpt : ∀ ν ∈ box z, hfun z α ν * (vdmP ν / vdmP z)
      = cC z α * (Matrix.of fun j l => ν j ^ gam α l).det := fun ν hν =>
    hfun_mul_density z hzpos hvz α hvα' (fun j => (hzpos _).trans (mem_box.1 hν j).1)
      (vdmP_pos (strictAnti_of_mem_box hz hν)).ne'
  have h3 : ∫⁻ ν in box z, G (phiW z ν) * ENNReal.ofReal (vdmP ν / vdmP z)
      = ∫⁻ ν in box z, ENNReal.ofReal (cC z α * (Matrix.of fun j l => ν j ^ gam α l).det) := by
    refine setLIntegral_congr_fun (measurableSet_box z) fun ν hν => ?_
    rw [hGe ν hν, ← ENNReal.ofReal_mul (hfun_pos IH hz hzpos hα hν).le, hpt ν hν]
  have hnn : ∀ ν ∈ box z, 0 ≤ cC z α * (Matrix.of fun j l => ν j ^ gam α l).det := by
    intro ν hν
    rw [← hpt ν hν]
    exact mul_nonneg (hfun_pos IH hz hzpos hα hν).le
      (div_nonneg (vdmP_pos (strictAnti_of_mem_box hz hν)).le (vdmP_pos hz).le)
  have hint : IntegrableOn (fun ν : Fin k → ℝ => cC z α * (Matrix.of fun j l => ν j ^ gam α l).det)
      (box z) := (integrableOn_det_box hz hzlast (gam α)).const_mul _
  rw [h3, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' (measurableSet_box z)).2 (ae_of_all _ hnn))]
  have hI : 0 ≤ ∫ ν in box z, cC z α * (Matrix.of fun j l => ν j ^ gam α l).det :=
    setIntegral_nonneg (measurableSet_box z) hnn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hI, ENNReal.toReal_natCast, integral_const_mul]
  have hγ : ∀ l, gam α l ≠ -1 := by
    intro l h
    have := gam_add_one α l
    rw [h, neg_add_cancel] at this
    exact Fin.succ_ne_zero l (hα (sub_eq_zero.1 this.symm)).symm
  have hbox := integral_box_det_rpow z hz hzlast (gam α) hγ
  rw [show box z = Set.pi Set.univ (fun j : Fin k => Set.Ioo (z j.succ) (z j.castSucc)) from rfl,
    hbox]
  exact final_algebra y hy hα

end Step

/-! ## Harish-Chandra's formula -/

section Final

/-- the induction step at increasing spectrum -/
theorem hc_strictMono {k : ℕ} (IH : Rqc.Spectral.HarishChandra k) {y : Fin (k + 1) → ℝ}
    (hy : ∀ i, 0 < y i) (hmono : StrictMono y) {α : Fin (k + 1) → ℝ} (hα : Function.Injective α) :
    Rqc.Spherical.psi α y = Rqc.Spectral.psi α (diagonal fun i => (y i : ℂ)) := by
  have h1 := psi_diag_eq IH hy hmono hα
  have h2 := psi_diag_eq IH hy hmono (Rqc.Spherical.staircase_injective (d := k + 1))
  rw [Rqc.Spectral.psi_staircase] at h2
  have hvδ := Rqc.Spherical.vand_staircase_ne_zero (d := k + 1)
  have hvα : vand α ≠ 0 := det_vandermonde_ne_zero_iff.2 hα
  have halt : alternant y (staircase (k + 1)) ≠ 0 := by
    intro h; rw [h, mul_zero, zero_div] at h2; exact one_ne_zero h2
  have h3 : vand (staircase (k + 1)) = Qc y * alternant y (staircase (k + 1)) := by
    field_simp at h2; linarith
  rw [h1]
  unfold Rqc.Spherical.psi
  rw [h3]
  field_simp

theorem cj_permU_diagonal {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Fin d → ℝ) :
    Rqc.cj (Rqc.permU σ) (diagonal fun i => (y i : ℂ))
      = diagonal fun i => ((y ∘ σ) i : ℂ) := by
  ext i j
  have h : Rqc.cj (Rqc.permU σ) (diagonal fun i => (y i : ℂ)) i j
      = (diagonal fun i => (y i : ℂ)) (σ i) (σ j) := by
    simp only [Rqc.cj, Rqc.permU, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix]
    simp only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul,
      Matrix.submatrix_apply, id, Equiv.Perm.inv_def, Equiv.symm_symm]
  rw [h]
  simp [diagonal_apply, σ.injective.eq_iff]

end Final

/-- **Harish-Chandra's formula** (blueprint `thm:harish-chandra`), proved by induction on `d` via
the first Cholesky pivot (Gelfand–Tsetlin / Dixon–Anderson). -/
theorem harishChandra (d : ℕ) : Rqc.Spectral.HarishChandra d := by
  induction d with
  | zero =>
    refine ⟨fun y _ _ α _ => ?_⟩
    have hα : α = staircase 0 := Subsingleton.elim _ _
    subst hα
    rw [Rqc.Spectral.psi_staircase]
    simp [Rqc.Spherical.psi, vand, alternant, Matrix.det_isEmpty]
  | succ k IH =>
    refine ⟨fun y hy hinj α hα => ?_⟩
    set σ := Tuple.sort y
    have hmono : StrictMono (y ∘ σ) :=
      (Tuple.monotone_sort y).strictMono_of_injective (hinj.comp σ.injective)
    have h : Rqc.Spherical.psi α (y ∘ σ) = Rqc.Spectral.psi α (diagonal fun i => ((y ∘ σ) i : ℂ)) :=
      hc_strictMono IH (fun i => hy (σ i)) hmono hα
    rw [spsi_nodes_perm] at h
    rw [h, ← cj_permU_diagonal, Rqc.Spectral.psi_conj]

end Rqc.HC

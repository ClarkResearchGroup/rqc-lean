import Mathlib.Analysis.Real.Sqrt
import RqcLean.Channel.Cascade.Moments
import RqcLean.Channel.Cascade.Register

/-!
# Two-factor cascades: one call to a factor

The hybrid argument of the two-block lift (L6 of `Notes/plans/CASCADE_PLAN.md`), for an abstract group `G` with a
unitary representation `τ`. An experiment with two factors is described by a *two-variable state family*
`u : G → G → X → ℂ`, the state when the first factor is `g₁` and the second is `g₂`. The *real* experiment draws
`g₁ ∼ μ₁`, `g₂ ∼ μ₂`, the *ideal* one draws both from `ν`; both are kept in superposition in registers (`pur2`), the
real one through `R₁`, `R₂`, the ideal one through `K₁`, `K₂`. `hdist` is the distance between the two purified
vectors.

Source: Anthropic note 000117, "Two weak make one strong, against quantum queries" (github.com/anthropics/crypto-notes,
MIT / CC0), section 4 and the Lean file `TwoWeak/Adaptive/Hybrid.lean`, from which the order of the hybrid steps (real,
then the middle hybrid with the second factor ideal, then ideal) is adapted.

## Main definitions

* `Joint τ u`: every slice of `u` in one variable is a coefficient of `τ`, and the inner products of `u` are invariant
  under `(g₁, g₂) ↦ (h g₁, h g₂)`.
* `pur2 μ₁ V₁ μ₂ V₂ u`, `hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ u`.

## Main results

* `star_mul_mem_moments`: `conj f · f' ∈ moments τ` for `f, f' ∈ coeffs τ`; `comp_mul_left_mem_moments`,
  `comp_mul_right_mem_moments`: the moments are invariant under translations.
* `Joint.equiv`: under `LeftInv τ ν`, the ideal purification of the second variable is an equivariant family of the
  first.
* `hdist_call₁_le`, `hdist_call₂_le`: a call to the first (second) factor adds at most `2√(2η₁)` (`2√(2η₂)`).
* `hdist_mulVec`: a fixed isometry does not change the distance; `hdist_const_le`: a constant family starts at
  distance at most `√(2η₁) + √(2η₂)`.
* `hdist_call₂₁_le`, `hdist_call₁₂_le`: one query, two calls, adds at most `2√(2η₁) + 2√(2η₂)`; `CloseReg` bundles
  the conclusion of `exists_commonRegister` (`OverlapBound.exists_closeReg`).
* `half_sum_abs_sub_le`: two unit vectors give outcome distributions at total variation distance at most their
  distance; `sum_vecNormSq_kronecker`, `exists_povm_factor`: measurements beside a workspace.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc.Cascade

variable {G Y : Type}

/-! ## Moments -/

section Moments

variable [Group G] [Fintype Y] [DecidableEq Y] {τ : G →* unitaryGroup Y ℂ}

/-- `conj f · f'` is a moment function when `f` and `f'` are coefficients. -/
theorem star_mul_mem_moments {f f' : G → ℂ} (hf : f ∈ coeffs τ) (hf' : f' ∈ coeffs τ) :
    (fun g => star (f g) * f' g) ∈ moments τ := by
  obtain ⟨c, hc⟩ := (mem_coeffs_iff τ).1 hf
  obtain ⟨c', hc'⟩ := (mem_coeffs_iff τ).1 hf'
  have e : (fun g => star (f g) * f' g) = ∑ p, ∑ p', (star (c p) * c' p') • moment τ (p, p') := by
    funext g
    simp only [hc, hc', star_sum, Finset.sum_mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, moment, star_mul']
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => by ring
  rw [e]
  exact Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun p' _ =>
    Submodule.smul_mem _ _ (moment_mem_moments τ _)

theorem coe_map_mul (g h : G) : ((τ (g * h) : Matrix Y Y ℂ)) = (τ g : Matrix Y Y ℂ) * τ h := by
  rw [map_mul]; rfl

/-- The moments are invariant under left translation. -/
theorem comp_mul_left_mem_moments (h : G) {f : G → ℂ} (hf : f ∈ moments τ) : (fun g => f (h * g)) ∈ moments τ := by
  have hle : moments τ ≤ (moments τ).comap (LinearMap.funLeft ℂ ℂ (h * ·)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    show (fun g => moment τ p (h * g)) ∈ moments τ
    have e : (fun g => moment τ p (h * g)) = ∑ x, ∑ y,
        (star ((τ h : Matrix Y Y ℂ) p.1.1 x) * (τ h : Matrix Y Y ℂ) p.2.1 y) • moment τ ((x, p.1.2), (y, p.2.2)) := by
      funext g
      simp only [moment, coe_map_mul, Matrix.mul_apply, star_sum, Finset.sum_mul_sum, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, star_mul']
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (moment_mem_moments τ _)
  exact hle hf

/-- The moments are invariant under right translation. -/
theorem comp_mul_right_mem_moments (h : G) {f : G → ℂ} (hf : f ∈ moments τ) : (fun g => f (g * h)) ∈ moments τ := by
  have hle : moments τ ≤ (moments τ).comap (LinearMap.funLeft ℂ ℂ (· * h)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    show (fun g => moment τ p (g * h)) ∈ moments τ
    have e : (fun g => moment τ p (g * h)) = ∑ x, ∑ y,
        (star ((τ h : Matrix Y Y ℂ) x p.1.2) * (τ h : Matrix Y Y ℂ) y p.2.2) • moment τ ((p.1.1, x), (p.2.1, y)) := by
      funext g
      simp only [moment, coe_map_mul, Matrix.mul_apply, star_sum, Finset.sum_mul_sum, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, star_mul']
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (moment_mem_moments τ _)
  exact hle hf

/-- Left invariance on products of two coefficients. -/
theorem LeftInv.avg_star_mul {J : Type} [Fintype J] {ν : FinLaw G J} (hν : LeftInv τ ν) {f f' : G → ℂ}
    (hf : f ∈ coeffs τ) (hf' : f' ∈ coeffs τ) (h : G) :
    (ν.avg fun g => star (f (h * g)) * f' (h * g)) = ν.avg fun g => star (f g) * f' g :=
  hν h _ (star_mul_mem_moments hf hf')

/-- A constant family is a coefficient family when the constants are coefficients. -/
theorem isCoeff_const {X : Type} (hconst : (fun _ : G => (1 : ℂ)) ∈ coeffs τ) (v : X → ℂ) :
    IsCoeff τ fun _ : G => v := fun i => by
  convert (coeffs τ).smul_mem (v i) hconst using 1
  funext g; simp

end Moments

/-! ## Vectors and isometries -/

section Vec

theorem vecNormSq_comp_equiv {H H' : Type} [Fintype H] [Fintype H'] (e : H ≃ H') (v : H' → ℂ) :
    vecNormSq (v ∘ e) = vecNormSq v :=
  e.sum_comp fun i => ‖v i‖ ^ 2

theorem conjTranspose_kronecker_one_mul_self {H H' E : Type} [Fintype H] [Fintype H'] [DecidableEq H]
    [Fintype E] [DecidableEq E] {V : Matrix H' H ℂ} (hV : Vᴴ * V = 1) :
    (V ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (V ⊗ₖ (1 : Matrix E E ℂ)) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hV, conjTranspose_one, Matrix.one_mul, one_kronecker_one]

/-- `(T ⊗ 1) v` read slice by slice. -/
theorem kronecker_one_mulVec_apply {Z Z' E : Type} [Fintype Z] [Fintype E] [DecidableEq E] (T : Matrix Z' Z ℂ)
    (v : Z × E → ℂ) (i : Z') (e : E) :
    ((T ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v) (i, e) = (T *ᵥ fun j => v (j, e)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A measurement beside a workspace: if `∑ₒ ‖Tₒ v‖² = ‖v‖²`, the same holds for `Tₒ ⊗ 1`. -/
theorem sum_vecNormSq_kronecker {Z Z' E Ω : Type} [Fintype Z] [Fintype Z'] [Fintype E] [DecidableEq E] [Fintype Ω]
    (T : Ω → Matrix Z' Z ℂ) (hT : ∀ v, ∑ o, vecNormSq (T o *ᵥ v) = vecNormSq v) (v : Z × E → ℂ) :
    ∑ o, vecNormSq ((T o ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v) = vecNormSq v := by
  have slice (w : Z × E → ℂ) : vecNormSq w = ∑ e, vecNormSq fun j => w (j, e) := by
    simp only [vecNormSq, Fintype.sum_prod_type]; exact Finset.sum_comm
  have slice' (o : Ω) : vecNormSq ((T o ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v) = ∑ e, vecNormSq (T o *ᵥ fun j => v (j, e)) := by
    simp only [vecNormSq, Fintype.sum_prod_type, kronecker_one_mulVec_apply]; exact Finset.sum_comm
  simp only [slice', slice v]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => hT _

/-- A POVM is `Sₒᴴ Sₒ` for matrices `Sₒ` with `∑ₒ ‖Sₒ v‖² = ‖v‖²`. -/
theorem exists_povm_factor {Z Ω : Type} [Fintype Z] [DecidableEq Z] [Fintype Ω] (M : Ω → Matrix Z Z ℂ)
    (hM : ∀ o, (M o).PosSemidef) (hsum : ∑ o, M o = 1) :
    ∃ S : Ω → Matrix Z Z ℂ, (∀ o, (S o)ᴴ * S o = M o) ∧ ∀ v, ∑ o, vecNormSq (S o *ᵥ v) = vecNormSq v := by
  choose S hS hSS using fun o => exists_posSemidef_mul_self (hM o)
  have hS' (o : Ω) : (S o)ᴴ * S o = M o := by rw [(hS o).isHermitian.eq, hSS o]
  refine ⟨S, hS', fun v => ?_⟩
  have e (o : Ω) : vecNormSq (S o *ᵥ v) = (star v ⬝ᵥ (M o *ᵥ v)).re := by
    rw [vecNormSq_eq_re, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hS']
  simp only [e, ← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec, hsum, one_mulVec, vecNormSq_eq_re]

/-- **Distance bounds the total variation.** For vectors of norm at most `1` and a measurement `T`, the outcome
distributions `‖Tₒ x‖²` and `‖Tₒ y‖²` are at total variation distance at most `‖x − y‖`. -/
theorem half_sum_abs_sub_le {Z Z' Ω : Type} [Fintype Z] [Fintype Z'] [Fintype Ω] (T : Ω → Matrix Z' Z ℂ)
    (hT : ∀ v, ∑ o, vecNormSq (T o *ᵥ v) = vecNormSq v) {x y : Z → ℂ} (hx : vecNormSq x ≤ 1)
    (hy : vecNormSq y ≤ 1) :
    (1 / 2) * ∑ o, |vecNormSq (T o *ᵥ x) - vecNormSq (T o *ᵥ y)| ≤ √(vecNormSq (x - y)) := by
  set a : Ω → ℝ := fun o => √(vecNormSq (T o *ᵥ x))
  set b : Ω → ℝ := fun o => √(vecNormSq (T o *ᵥ y))
  set d : Ω → ℝ := fun o => √(vecNormSq (T o *ᵥ (x - y)))
  have ha (o : Ω) : a o ^ 2 = vecNormSq (T o *ᵥ x) := Real.sq_sqrt (vecNormSq_nonneg _)
  have hb (o : Ω) : b o ^ 2 = vecNormSq (T o *ᵥ y) := Real.sq_sqrt (vecNormSq_nonneg _)
  have hd (o : Ω) : d o ^ 2 = vecNormSq (T o *ᵥ (x - y)) := Real.sq_sqrt (vecNormSq_nonneg _)
  have step (o : Ω) : |vecNormSq (T o *ᵥ x) - vecNormSq (T o *ᵥ y)| ≤ d o * (a o + b o) := by
    have t1 := sqrt_vecNormSq_sub_le (T o *ᵥ x) (T o *ᵥ y) 0
    have t2 := sqrt_vecNormSq_sub_le (T o *ᵥ y) (T o *ᵥ x) 0
    rw [sub_zero, sub_zero] at t1 t2
    rw [vecNormSq_sub_comm (T o *ᵥ y)] at t2
    have hdo : d o = √(vecNormSq (T o *ᵥ x - T o *ᵥ y)) := by simp only [d, mulVec_sub]
    have hab : |a o - b o| ≤ d o := by
      rw [abs_sub_le_iff, hdo]; constructor <;> simp only [a, b] <;> linarith
    have hpos : 0 ≤ a o + b o := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← ha, ← hb, show a o ^ 2 - b o ^ 2 = (a o - b o) * (a o + b o) by ring, abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right hab hpos
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ d fun o => a o + b o
  have sd : ∑ o, d o ^ 2 = vecNormSq (x - y) := by simp only [hd, hT]
  have sab : ∑ o, (a o + b o) ^ 2 ≤ 2 ^ 2 := by
    have e1 : ∑ o, a o ^ 2 = vecNormSq x := by simp only [ha, hT]
    have e2 : ∑ o, b o ^ 2 = vecNormSq y := by simp only [hb, hT]
    have h2 : ∑ o, (a o + b o) ^ 2 ≤ ∑ o, (2 * a o ^ 2 + 2 * b o ^ 2) :=
      Finset.sum_le_sum fun o _ => by nlinarith [sq_nonneg (a o - b o)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2] at h2
    linarith
  have s2 : √(∑ o, (a o + b o) ^ 2) ≤ 2 := by
    calc _ ≤ √(2 ^ 2) := Real.sqrt_le_sqrt sab
      _ = 2 := Real.sqrt_sq (by norm_num)
  rw [sd] at cs
  have hsum := Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) => step o
  have hnn : 0 ≤ √(vecNormSq (x - y)) := Real.sqrt_nonneg _
  calc (1 / 2) * ∑ o, |vecNormSq (T o *ᵥ x) - vecNormSq (T o *ᵥ y)|
      ≤ (1 / 2) * (√(vecNormSq (x - y)) * √(∑ o, (a o + b o) ^ 2)) := by linarith
    _ ≤ (1 / 2) * (√(vecNormSq (x - y)) * 2) := by gcongr
    _ = √(vecNormSq (x - y)) := by ring

end Vec

/-! ## Joint families -/

section Joint

variable [Group G] [Fintype Y] [DecidableEq Y] {τ : G →* unitaryGroup Y ℂ}

variable {X : Type} [Fintype X]

/-- A two-variable state family: both slices are coefficient families, and the inner products are invariant under
`(g₁, g₂) ↦ (h g₁, h g₂)`. -/
structure Joint (τ : G →* unitaryGroup Y ℂ) (u : G → G → X → ℂ) : Prop where
  c₁ : ∀ g₂, IsCoeff τ fun g₁ => u g₁ g₂
  c₂ : ∀ g₁, IsCoeff τ fun g₂ => u g₁ g₂
  upd : ∀ h g₁ g₂ g₁' g₂', star (u (h * g₁) (h * g₂)) ⬝ᵥ u (h * g₁') (h * g₂') = star (u g₁ g₂) ⬝ᵥ u g₁' g₂'

theorem Joint.flip {u : G → G → X → ℂ} (hu : Joint τ u) : Joint τ fun g₂ g₁ => u g₁ g₂ where
  c₁ := hu.c₂
  c₂ := hu.c₁
  upd h g₂ g₁ g₂' g₁' := hu.upd h g₁ g₂ g₁' g₂'

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The ideal purification of the second variable is an equivariant family of the first. -/
theorem Joint.equiv {ν : FinLaw G J} (hν : LeftInv τ ν) {u : G → G → X → ℂ} (hu : Joint τ u) {K : Type}
    [Fintype K] {V : Matrix K J ℂ} (hV : Vᴴ * V = 1) : Equivariant fun g₁ => ν.purify V (u g₁) := by
  intro h g g'
  rw [ν.star_purify_dotProduct_purify_self hV, ν.star_purify_dotProduct_purify_self hV]
  have e : (ν.avg fun g₂ => star (u (h * g) g₂) ⬝ᵥ u (h * g') g₂) =
      ν.avg fun g₂ => star (u (h * g) (h * g₂)) ⬝ᵥ u (h * g') (h * g₂) := by
    simp only [dotProduct, Pi.star_apply]
    have sw (F : X → G → ℂ) : (ν.avg fun g => ∑ i, F i g) = ∑ i, ν.avg (F i) := by
      simp only [FinLaw.avg, Finset.smul_sum]; exact Finset.sum_comm
    rw [sw, sw]
    exact Finset.sum_congr rfl fun i _ => (hν.avg_star_mul (hu.c₂ _ i) (hu.c₂ _ i) h).symm
  rw [e]
  simp only [hu.upd]

omit [DecidableEq J] in
theorem Joint.coeff {ν : FinLaw G J} {u : G → G → X → ℂ} (hu : Joint τ u) {K : Type} (V : Matrix K J ℂ) :
    IsCoeff τ fun g₁ => ν.purify V (u g₁) := by
  intro p
  simp only [FinLaw.purify_apply]
  have := (coeffs τ).sum_mem (t := Finset.univ) fun j _ =>
    (coeffs τ).smul_mem (V p.2 j) ((coeffs τ).smul_mem (√(ν.wt j) : ℂ) (hu.c₁ (ν.pt j) p.1))
  convert this using 1
  funext g; simp [Finset.sum_apply]

end Joint

/-! ## The hybrid distance -/

section Hybrid

variable {X X' I₁ I₂ J L₁ L₂ : Type}

/-- The state `u g₁ g₂` beside a register that holds `g₂ ∼ μ₂` through `V₂` and one that holds `g₁ ∼ μ₁` through
`V₁`. -/
def pur2 [Fintype I₁] [Fintype I₂] (μ₁ : FinLaw G I₁) (V₁ : Matrix L₁ I₁ ℂ) (μ₂ : FinLaw G I₂)
    (V₂ : Matrix L₂ I₂ ℂ) (u : G → G → X → ℂ) : (X × L₂) × L₁ → ℂ :=
  μ₁.purify V₁ fun g₁ => μ₂.purify V₂ (u g₁)

/-- The distance between the real experiment (laws `μ₁`, `μ₂`, registers `R₁`, `R₂`) and the ideal one (law `ν` for
both, registers `K₁`, `K₂`). -/
def hdist [Fintype X] [Fintype I₁] [Fintype I₂] [Fintype J] [Fintype L₁] [Fintype L₂] (μ₁ : FinLaw G I₁)
    (R₁ : Matrix L₁ I₁ ℂ) (μ₂ : FinLaw G I₂) (R₂ : Matrix L₂ I₂ ℂ) (ν : FinLaw G J) (K₁ : Matrix L₁ J ℂ)
    (K₂ : Matrix L₂ J ℂ) (u : G → G → X → ℂ) : ℝ :=
  √(vecNormSq (pur2 μ₁ R₁ μ₂ R₂ u - pur2 ν K₁ ν K₂ u))

theorem pur2_flip [Fintype I₁] [Fintype I₂] (μ₁ : FinLaw G I₁) (V₁ : Matrix L₁ I₁ ℂ) (μ₂ : FinLaw G I₂)
    (V₂ : Matrix L₂ I₂ ℂ) (u : G → G → X → ℂ) (i : X) (k₁ : L₁) (k₂ : L₂) :
    pur2 μ₁ V₁ μ₂ V₂ u ((i, k₂), k₁) = pur2 μ₂ V₂ μ₁ V₁ (fun g₂ g₁ => u g₁ g₂) ((i, k₁), k₂) :=
  μ₁.purify_comm μ₂ V₁ V₂ u i k₁ k₂

/-- The order of the two registers. -/
def regSwap (X L₁ L₂ : Type) : (X × L₂) × L₁ ≃ (X × L₁) × L₂ where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The roles of the two factors can be exchanged. -/
theorem hdist_flip [Fintype X] [Fintype I₁] [Fintype I₂] [Fintype J] [Fintype L₁] [Fintype L₂]
    (μ₁ : FinLaw G I₁) (R₁ : Matrix L₁ I₁ ℂ) (μ₂ : FinLaw G I₂) (R₂ : Matrix L₂ I₂ ℂ) (ν : FinLaw G J)
    (K₁ : Matrix L₁ J ℂ) (K₂ : Matrix L₂ J ℂ) (u : G → G → X → ℂ) :
    hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ u = hdist μ₂ R₂ μ₁ R₁ ν K₂ K₁ (fun g₂ g₁ => u g₁ g₂) := by
  unfold hdist
  congr 1
  rw [← vecNormSq_comp_equiv (regSwap X L₁ L₂)]
  congr 1
  funext p
  obtain ⟨⟨i, k₂⟩, k₁⟩ := p
  show pur2 μ₁ R₁ μ₂ R₂ u ((i, k₂), k₁) - pur2 ν K₁ ν K₂ u ((i, k₂), k₁) =
    pur2 μ₂ R₂ μ₁ R₁ _ ((i, k₁), k₂) - pur2 ν K₂ ν K₁ _ ((i, k₁), k₂)
  rw [pur2_flip μ₁ R₁ μ₂ R₂, pur2_flip ν K₁ ν K₂]

theorem pur2_mulVec [Fintype X] [Fintype I₁] [Fintype I₂] [Fintype L₁] [Fintype L₂] [DecidableEq L₁] [DecidableEq L₂]
    (μ₁ : FinLaw G I₁) (V₁ : Matrix L₁ I₁ ℂ) (μ₂ : FinLaw G I₂) (V₂ : Matrix L₂ I₂ ℂ) (N : Matrix X' X ℂ)
    (u : G → G → X → ℂ) :
    pur2 μ₁ V₁ μ₂ V₂ (fun g₁ g₂ => N *ᵥ u g₁ g₂) =
      ((N ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) *ᵥ pur2 μ₁ V₁ μ₂ V₂ u := by
  unfold pur2
  simp only [FinLaw.purify_mulVec]

theorem vecNormSq_pur2 [Fintype X] [Fintype I₁] [Fintype I₂] [DecidableEq I₁] [DecidableEq I₂] [Fintype L₁]
    [Fintype L₂] (μ₁ : FinLaw G I₁) {V₁ : Matrix L₁ I₁ ℂ} (hV₁ : V₁ᴴ * V₁ = 1) (μ₂ : FinLaw G I₂)
    {V₂ : Matrix L₂ I₂ ℂ} (hV₂ : V₂ᴴ * V₂ = 1) (u : G → G → X → ℂ) :
    vecNormSq (pur2 μ₁ V₁ μ₂ V₂ u) = μ₁.avg fun g₁ => μ₂.avg fun g₂ => vecNormSq (u g₁ g₂) := by
  unfold pur2
  simp only [μ₁.vecNormSq_purify hV₁, μ₂.vecNormSq_purify hV₂]

/-- The outcome weights of the purified experiment are the averaged outcome weights. -/
theorem vecNormSq_kronecker_mulVec_pur2 [Fintype X] [Fintype X'] [Fintype I₁] [Fintype I₂] [DecidableEq I₁]
    [DecidableEq I₂] [Fintype L₁] [Fintype L₂] [DecidableEq L₁] [DecidableEq L₂] (μ₁ : FinLaw G I₁)
    {V₁ : Matrix L₁ I₁ ℂ} (hV₁ : V₁ᴴ * V₁ = 1) (μ₂ : FinLaw G I₂) {V₂ : Matrix L₂ I₂ ℂ} (hV₂ : V₂ᴴ * V₂ = 1)
    (N : Matrix X' X ℂ) (u : G → G → X → ℂ) :
    vecNormSq (((N ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) *ᵥ pur2 μ₁ V₁ μ₂ V₂ u) =
      μ₁.avg fun g₁ => μ₂.avg fun g₂ => vecNormSq (N *ᵥ u g₁ g₂) := by
  rw [← pur2_mulVec, vecNormSq_pur2 μ₁ hV₁ μ₂ hV₂]

/-- A fixed isometry on the state does not change the distance. -/
theorem hdist_mulVec [Fintype X] [DecidableEq X] [Fintype X'] [Fintype I₁] [Fintype I₂] [Fintype J] [Fintype L₁]
    [Fintype L₂] [DecidableEq L₁] [DecidableEq L₂] (μ₁ : FinLaw G I₁) (R₁ : Matrix L₁ I₁ ℂ) (μ₂ : FinLaw G I₂)
    (R₂ : Matrix L₂ I₂ ℂ) (ν : FinLaw G J) (K₁ : Matrix L₁ J ℂ) (K₂ : Matrix L₂ J ℂ) {V : Matrix X' X ℂ}
    (hV : Vᴴ * V = 1) (u : G → G → X → ℂ) :
    hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ => V *ᵥ u g₁ g₂) = hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ u := by
  unfold hdist
  rw [pur2_mulVec, pur2_mulVec, ← mulVec_sub,
    vecNormSq_mulVec (conjTranspose_kronecker_one_mul_self (conjTranspose_kronecker_one_mul_self hV))]

variable [Group G] [Fintype Y] [DecidableEq Y] {τ : G →* unitaryGroup Y ℂ} [Fintype X] [DecidableEq X] [Fintype X'] [Fintype I₁] [Fintype I₂] [Fintype J] [DecidableEq I₁]
  [DecidableEq I₂] [DecidableEq J] [Fintype L₁] [Fintype L₂] [DecidableEq L₁] [DecidableEq L₂]

omit [DecidableEq I₂] [DecidableEq L₁] in
/-- **A call to the first factor** adds at most `2√(2η₁)` to the distance. The real experiment is compared with the
middle hybrid `μ₁.purify R₁ (ν.purify K₂ ·)`, before and after the call; the call does not change their distance, and
the middle hybrid is within `√(2η₁)` of the ideal experiment, before and after. -/
theorem hdist_call₁_le {μ₁ : FinLaw G I₁} {μ₂ : FinLaw G I₂} {ν : FinLaw G J} (hν : LeftInv τ ν) {η₁ : ℝ}
    {R₁ : Matrix L₁ I₁ ℂ} {K₁ : Matrix L₁ J ℂ} (hR₁ : R₁ᴴ * R₁ = 1)
    (close : ∀ (H : Type) [Fintype H] (φ : G → H → ℂ), Equivariant φ → IsCoeff τ φ →
        vecNormSq (μ₁.purify R₁ φ - ν.purify K₁ φ) ≤ 2 * η₁ * vecNormSq (φ 1))
    (R₂ : Matrix L₂ I₂ ℂ) {K₂ : Matrix L₂ J ℂ} (hK₂ : K₂ᴴ * K₂ = 1)
    {u : G → G → X → ℂ} (hu : Joint τ u) (unit : ∀ g₁ g₂, vecNormSq (u g₁ g₂) = 1)
    (M : G → Matrix X' X ℂ) (hM : ∀ g, (M g)ᴴ * M g = 1) (hu' : Joint τ fun g₁ g₂ => M g₁ *ᵥ u g₁ g₂) :
    hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ => M g₁ *ᵥ u g₁ g₂) ≤ hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ u + 2 * √(2 * η₁) := by
  unfold hdist pur2
  have one {H : Type} [Fintype H] {u : G → G → H → ℂ} (hu : Joint τ u) (unit : ∀ g₁ g₂, vecNormSq (u g₁ g₂) = 1) :
      √(vecNormSq (μ₁.purify R₁ (fun g₁ => ν.purify K₂ (u g₁)) - ν.purify K₁ fun g₁ => ν.purify K₂ (u g₁))) ≤
        √(2 * η₁) := by
    refine Real.sqrt_le_sqrt ((close _ _ (hu.equiv hν hK₂) (hu.coeff K₂)).trans_eq ?_)
    rw [ν.vecNormSq_purify hK₂]; simp only [unit, ν.avg_const, mul_one]
  have n1 := one hu unit
  have n2 := one hu' fun g₁ g₂ => by rw [vecNormSq_mulVec (hM g₁), unit]
  have same : vecNormSq (μ₁.purify R₁ (fun g₁ => μ₂.purify R₂ fun g₂ => M g₁ *ᵥ u g₁ g₂) -
        μ₁.purify R₁ fun g₁ => ν.purify K₂ fun g₂ => M g₁ *ᵥ u g₁ g₂) =
      vecNormSq (μ₁.purify R₁ (fun g₁ => μ₂.purify R₂ (u g₁)) - μ₁.purify R₁ fun g₁ => ν.purify K₂ (u g₁)) := by
    rw [← FinLaw.purify_sub, ← FinLaw.purify_sub, μ₁.vecNormSq_purify hR₁, μ₁.vecNormSq_purify hR₁]
    congr 1; funext g₁
    rw [FinLaw.purify_mulVec, FinLaw.purify_mulVec, ← mulVec_sub]
    exact vecNormSq_mulVec (conjTranspose_kronecker_one_mul_self (hM g₁)) _
  have t1 := sqrt_vecNormSq_sub_le (μ₁.purify R₁ fun g₁ => μ₂.purify R₂ fun g₂ => M g₁ *ᵥ u g₁ g₂)
    (μ₁.purify R₁ fun g₁ => ν.purify K₂ fun g₂ => M g₁ *ᵥ u g₁ g₂)
    (ν.purify K₁ fun g₁ => ν.purify K₂ fun g₂ => M g₁ *ᵥ u g₁ g₂)
  have t2 := sqrt_vecNormSq_sub_le (μ₁.purify R₁ fun g₁ => μ₂.purify R₂ (u g₁))
    (ν.purify K₁ fun g₁ => ν.purify K₂ (u g₁)) (μ₁.purify R₁ fun g₁ => ν.purify K₂ (u g₁))
  rw [vecNormSq_sub_comm (ν.purify K₁ _)] at t2
  rw [same] at t1
  linarith

omit [DecidableEq I₁] [DecidableEq L₂] in
/-- **A call to the second factor** adds at most `2√(2η₂)` to the distance: `hdist_call₁_le` with the factors
exchanged. -/
theorem hdist_call₂_le {μ₁ : FinLaw G I₁} {μ₂ : FinLaw G I₂} {ν : FinLaw G J} (hν : LeftInv τ ν) {η₂ : ℝ}
    (R₁ : Matrix L₁ I₁ ℂ) {K₁ : Matrix L₁ J ℂ} (hK₁ : K₁ᴴ * K₁ = 1)
    {R₂ : Matrix L₂ I₂ ℂ} {K₂ : Matrix L₂ J ℂ} (hR₂ : R₂ᴴ * R₂ = 1)
    (close : ∀ (H : Type) [Fintype H] (φ : G → H → ℂ), Equivariant φ → IsCoeff τ φ →
        vecNormSq (μ₂.purify R₂ φ - ν.purify K₂ φ) ≤ 2 * η₂ * vecNormSq (φ 1))
    {u : G → G → X → ℂ} (hu : Joint τ u) (unit : ∀ g₁ g₂, vecNormSq (u g₁ g₂) = 1)
    (M : G → Matrix X' X ℂ) (hM : ∀ g, (M g)ᴴ * M g = 1) (hu' : Joint τ fun g₁ g₂ => M g₂ *ᵥ u g₁ g₂) :
    hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ => M g₂ *ᵥ u g₁ g₂) ≤ hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ u + 2 * √(2 * η₂) := by
  rw [hdist_flip, hdist_flip μ₁ R₁ μ₂ R₂ ν K₁ K₂ u]
  exact hdist_call₁_le hν hR₂ close R₁ hK₁ hu.flip (fun g₂ g₁ => unit g₁ g₂) M hM hu'.flip

omit [DecidableEq X] [Fintype X'] [DecidableEq I₂] [DecidableEq L₁] [DecidableEq L₂] in
/-- **The start.** A constant unit state is within `√(2η₁) + √(2η₂)` of itself in the two experiments. -/
theorem hdist_const_le {μ₁ : FinLaw G I₁} {μ₂ : FinLaw G I₂} {ν : FinLaw G J} {η₁ η₂ : ℝ}
    (hconst : (fun _ : G => (1 : ℂ)) ∈ coeffs τ)
    {R₁ : Matrix L₁ I₁ ℂ} {K₁ : Matrix L₁ J ℂ} (hR₁ : R₁ᴴ * R₁ = 1)
    (close₁ : ∀ (H : Type) [Fintype H] (φ : G → H → ℂ), Equivariant φ → IsCoeff τ φ →
        vecNormSq (μ₁.purify R₁ φ - ν.purify K₁ φ) ≤ 2 * η₁ * vecNormSq (φ 1))
    {R₂ : Matrix L₂ I₂ ℂ} {K₂ : Matrix L₂ J ℂ} (hK₂ : K₂ᴴ * K₂ = 1)
    (close₂ : ∀ (H : Type) [Fintype H] (φ : G → H → ℂ), Equivariant φ → IsCoeff τ φ →
        vecNormSq (μ₂.purify R₂ φ - ν.purify K₂ φ) ≤ 2 * η₂ * vecNormSq (φ 1))
    (ψ : X → ℂ) (hψ : vecNormSq ψ = 1) :
    hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun _ _ => ψ) ≤ √(2 * η₁) + √(2 * η₂) := by
  unfold hdist pur2
  have hw : vecNormSq (ν.purify K₂ fun _ => ψ) = 1 := by
    rw [ν.vecNormSq_purify hK₂]; simp only [hψ, ν.avg_const]
  have d2 : √(vecNormSq ((μ₁.purify R₁ fun _ => μ₂.purify R₂ fun _ => ψ) -
      μ₁.purify R₁ fun _ => ν.purify K₂ fun _ => ψ)) ≤ √(2 * η₂) := by
    rw [← FinLaw.purify_sub, μ₁.vecNormSq_purify hR₁, μ₁.avg_const]
    refine Real.sqrt_le_sqrt ((close₂ X (fun _ => ψ) (equivariant_const ψ) (isCoeff_const hconst ψ)).trans_eq ?_)
    rw [hψ, mul_one]
  have d1 : √(vecNormSq ((μ₁.purify R₁ fun _ => ν.purify K₂ fun _ => ψ) -
      ν.purify K₁ fun _ => ν.purify K₂ fun _ => ψ)) ≤ √(2 * η₁) := by
    refine Real.sqrt_le_sqrt ((close₁ _ (fun _ => ν.purify K₂ fun _ => ψ) (equivariant_const _)
      (isCoeff_const hconst _)).trans_eq ?_)
    rw [hw, mul_one]
  have t := sqrt_vecNormSq_sub_le (μ₁.purify R₁ fun _ => μ₂.purify R₂ fun _ => ψ)
    (μ₁.purify R₁ fun _ => ν.purify K₂ fun _ => ψ) (ν.purify K₁ fun _ => ν.purify K₂ fun _ => ψ)
  exact t.trans (by linarith)

end Hybrid


/-! ## Two calls -/

section TwoCalls

variable [Group G] [Fintype Y] [DecidableEq Y]

/-- The conclusion of `exists_commonRegister` for one factor: isometries `R` and `K` that bring the purifications under
`μ` and `ν` of every equivariant coefficient family within `√(2η) ‖φ 1‖` of each other. -/
structure CloseReg {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L]
    (τ : G →* unitaryGroup Y ℂ) (μ : FinLaw G I) (ν : FinLaw G J) (η : ℝ) (R : Matrix L I ℂ) (K : Matrix L J ℂ) :
    Prop where
  hR : Rᴴ * R = 1
  hK : Kᴴ * K = 1
  close : ∀ (H : Type) [Fintype H] (φ : G → H → ℂ), Equivariant φ → IsCoeff τ φ →
    vecNormSq (μ.purify R φ - ν.purify K φ) ≤ 2 * η * vecNormSq (φ 1)

theorem OverlapBound.exists_closeReg {τ : G →* unitaryGroup Y ℂ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {μ : FinLaw G I} {ν : FinLaw G J} {η : ℝ} (h : OverlapBound τ μ ν η) :
    ∃ (R : Matrix (I ⊕ J) I ℂ) (K : Matrix (I ⊕ J) J ℂ), CloseReg τ μ ν η R K :=
  let ⟨R, K, hR, hK, hc⟩ := exists_commonRegister h
  ⟨R, K, hR, hK, hc⟩

variable {τ : G →* unitaryGroup Y ℂ} {X I₁ I₂ J L₁ L₂ : Type} [Fintype X] [DecidableEq X] [Fintype I₁]
  [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J] [DecidableEq J] [Fintype L₁] [DecidableEq L₁] [Fintype L₂]
  [DecidableEq L₂] {μ₁ : FinLaw G I₁} {μ₂ : FinLaw G I₂} {ν : FinLaw G J} {η₁ η₂ : ℝ} {R₁ : Matrix L₁ I₁ ℂ}
  {K₁ : Matrix L₁ J ℂ} {R₂ : Matrix L₂ I₂ ℂ} {K₂ : Matrix L₂ J ℂ}

/-- One query whose first call goes to the second factor (`A g₂`), the second to the first (`B g₁`). -/
theorem hdist_call₂₁_le (hν : LeftInv τ ν) (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁) (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂)
    {u : G → G → X → ℂ} (hu : Joint τ u) (unit : ∀ g₁ g₂, vecNormSq (u g₁ g₂) = 1) (A B : G → Matrix X X ℂ)
    (hA : ∀ g, (A g)ᴴ * A g = 1) (hB : ∀ g, (B g)ᴴ * B g = 1) (hu₁ : Joint τ fun g₁ g₂ => A g₂ *ᵥ u g₁ g₂)
    (hu₂ : Joint τ fun g₁ g₂ => B g₁ *ᵥ (A g₂ *ᵥ u g₁ g₂)) :
    hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ => B g₁ *ᵥ (A g₂ *ᵥ u g₁ g₂)) ≤
      hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ u + (2 * √(2 * η₁) + 2 * √(2 * η₂)) := by
  have e1 := hdist_call₂_le (μ₁ := μ₁) hν R₁ h₁.hK h₂.hR h₂.close hu unit A hA hu₁
  have e2 := hdist_call₁_le (μ₂ := μ₂) hν h₁.hR h₁.close R₂ h₂.hK hu₁ (fun g₁ g₂ => by rw [vecNormSq_mulVec (hA g₂), unit]) B hB
    hu₂
  linarith

/-- One query whose first call goes to the first factor (`A g₁`), the second to the second (`B g₂`). -/
theorem hdist_call₁₂_le (hν : LeftInv τ ν) (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁) (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂)
    {u : G → G → X → ℂ} (hu : Joint τ u) (unit : ∀ g₁ g₂, vecNormSq (u g₁ g₂) = 1) (A B : G → Matrix X X ℂ)
    (hA : ∀ g, (A g)ᴴ * A g = 1) (hB : ∀ g, (B g)ᴴ * B g = 1) (hu₁ : Joint τ fun g₁ g₂ => A g₁ *ᵥ u g₁ g₂)
    (hu₂ : Joint τ fun g₁ g₂ => B g₂ *ᵥ (A g₁ *ᵥ u g₁ g₂)) :
    hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ => B g₂ *ᵥ (A g₁ *ᵥ u g₁ g₂)) ≤
      hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ u + (2 * √(2 * η₁) + 2 * √(2 * η₂)) := by
  have e1 := hdist_call₁_le (μ₂ := μ₂) hν h₁.hR h₁.close R₂ h₂.hK hu unit A hA hu₁
  have e2 := hdist_call₂_le (μ₁ := μ₁) hν R₁ h₁.hK h₂.hR h₂.close hu₁ (fun g₁ g₂ => by rw [vecNormSq_mulVec (hA g₁), unit]) B hB
    hu₂
  linarith

end TwoCalls

end Rqc.Cascade

end

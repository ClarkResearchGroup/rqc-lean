import PathGap.Sector.Theta
import PathGap.Sector.TracelessProj

/-!
# The variances of the parts of the Casimir operator on two legs

Let `R : LieRep (α × μ × γ) W`, `m = |μ|`, `c = |γ|`, `n = m c ≥ 4`, and let `v` be a unit vector with

* `ρ(B ⊗ 1) v = 0` and `ρ(1 ⊗ Y) v = 0` for all matrices `B` on `ℂ^α` and `Y` on `ℂ^μ ⊗ ℂ^γ`;
* `casimir v = L v`;
* for every unitary `u` on `ℂ^μ ⊗ ℂ^γ` a linear isometry `g` of `W` with `g v = v` and
  `g ρ(X) = ρ((1 ⊗ u) X (1 ⊗ u)ᴴ) g`.

Let `tS = R.weightS v` and `tA = R.weightA v` be the weights of `Θ` on the two traceless symmetry types, that is the
sums of `‖Θ(Π e)‖²` over the matrix units `e`, with `Π = tracelessPart (± 1)`. With `θ_M = (m² − 1) / (n² − 1)`,
`θ_C = (c² − 1) / (n² − 1)` and `K = 2 (m² − 1) (c² − 1) / (n² (n² − 1))`:

* `LieRep.IsFixedEigenvector.re_inner_XAM`, `re_inner_XAC`: `re ⟨v, XAM v⟩ = θ_M L` and `re ⟨v, XAC v⟩ = θ_C L`;
* `LieRep.IsFixedEigenvector.norm_XAM_sq`: `‖XAM v‖² − θ_M² L² = K (m / c) (tS / (n + 3) + tA / (n − 3))`;
* `LieRep.IsFixedEigenvector.norm_XAC_sq`: `‖XAC v‖² − θ_C² L² = K (c / m) (tS / (n + 3) + tA / (n − 3))`;
* `LieRep.IsFixedEigenvector.re_inner_XAM_XAC`:
  `re ⟨XAM v, XAC v⟩ − θ_M θ_C L² = K (tS / (n + 3) − tA / (n − 3))`.

Proof: `XAM v` and `XAC v` are values of `Θ` at combinations of `1`, of the swap `F` and of the swaps `F_μ`, `F_γ` of
the copies of one factor. By invariance the form `⟨Θ(Z), Θ(Z')⟩` is a scalar on each of the two traceless symmetry types
(`Rqc.invariant_form_scalar`), and the scalars are `tS`, `tA` divided by the dimensions.
-/

open Matrix Kronecker Rqc

noncomputable section

namespace PathGap

variable {α β μ γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype μ] [DecidableEq μ] [Fintype γ] [DecidableEq γ]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-! ## The algebra spanned by the swaps -/

/-- `p + q F_μ + r F_γ + s F` -/
def swapComb (μ γ : Type*) [DecidableEq μ] [DecidableEq γ] (p q r s : ℝ) :
    Matrix ((μ × γ) × (μ × γ)) ((μ × γ) × (μ × γ)) ℂ :=
  (p : ℂ) • 1 + (q : ℂ) • swapFst μ γ + (r : ℂ) • swapSnd μ γ + (s : ℂ) • swapOp

section Swaps

omit [Fintype μ] [Fintype γ] in
theorem swapComb_apply (p q r s : ℝ) (x y : (μ × γ) × (μ × γ)) : swapComb μ γ p q r s x y
    = p * (if y = x then 1 else 0) + q * (if y = ((x.2.1, x.1.2), (x.1.1, x.2.2)) then 1 else 0)
      + r * (if y = ((x.1.1, x.2.2), (x.2.1, x.1.2)) then 1 else 0) + s * (if y = x.swap then 1 else 0) := by
  have h : (x.1 = y.2 ∧ x.2 = y.1) ↔ y = x.swap :=
    ⟨fun h => Prod.ext h.2.symm h.1.symm, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  simp only [swapComb, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, swapFst, swapSnd, swapOp,
    Matrix.of_apply, h, eq_comm (a := x) (b := y)]

omit [Fintype μ] [Fintype γ] in
theorem conjTranspose_swapComb (p q r s : ℝ) : (swapComb μ γ p q r s)ᴴ = swapComb μ γ p q r s := by
  ext x y
  have h1 : x = y ↔ y = x := eq_comm
  have h2 : x = ((y.2.1, y.1.2), (y.1.1, y.2.2)) ↔ y = ((x.2.1, x.1.2), (x.1.1, x.2.2)) := by
    constructor <;> rintro rfl <;> rfl
  have h3 : x = ((y.1.1, y.2.2), (y.2.1, y.1.2)) ↔ y = ((x.1.1, x.2.2), (x.2.1, x.1.2)) := by
    constructor <;> rintro rfl <;> rfl
  have h4 : x = y.swap ↔ y = x.swap := by constructor <;> rintro rfl <;> rfl
  simp only [Matrix.conjTranspose_apply, swapComb_apply, star_add, star_mul', apply_ite star, star_one, star_zero,
    Complex.star_def, Complex.conj_ofReal, h1, h2, h3, h4]

theorem swapOp_mul_swapComb (p q r s : ℝ) : swapOp * swapComb μ γ p q r s = swapComb μ γ s r q p := by
  ext x y
  rw [twirl2op_swapOp_mul_apply, swapComb_apply, swapComb_apply]
  simp only [Prod.swap]
  ring

theorem swapComb_mul_swapOp (p q r s : ℝ) : swapComb μ γ p q r s * swapOp = swapComb μ γ s r q p := by
  have h := congrArg Matrix.conjTranspose (swapOp_mul_swapComb (μ := μ) (γ := γ) p q r s)
  rwa [Matrix.conjTranspose_mul, conjTranspose_swapComb, conjTranspose_swapComb, conjTranspose_swapOp] at h

theorem swapFst_mul_swapComb (p q r s : ℝ) : swapFst μ γ * swapComb μ γ p q r s = swapComb μ γ q p s r := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x.2.1, x.1.2), (x.1.1, x.2.2)) (fun z _ hz => by simp [swapFst, hz])
    (by simp), swapComb_apply, swapComb_apply]
  simp only [swapFst, Matrix.of_apply, ite_true, Prod.swap]
  ring

theorem swapSnd_mul_swapComb (p q r s : ℝ) : swapSnd μ γ * swapComb μ γ p q r s = swapComb μ γ r s p q := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x.1.1, x.2.2), (x.2.1, x.1.2)) (fun z _ hz => by simp [swapSnd, hz])
    (by simp), swapComb_apply, swapComb_apply]
  simp only [swapSnd, Matrix.of_apply, ite_true, Prod.swap]
  ring

theorem swapComb_mul_swapComb (p q r s p' q' r' s' : ℝ) :
    swapComb μ γ p q r s * swapComb μ γ p' q' r' s'
      = swapComb μ γ (p * p' + q * q' + r * r' + s * s') (p * q' + q * p' + r * s' + s * r')
        (p * r' + r * p' + q * s' + s * q') (p * s' + s * p' + q * r' + r * q') := by
  conv_lhs => rw [swapComb]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, swapFst_mul_swapComb, swapSnd_mul_swapComb,
    swapOp_mul_swapComb]
  simp only [swapComb]
  push_cast
  module

theorem ptraceRight_swapComb (p q r s : ℝ) : ptraceRight (swapComb μ γ p q r s)
    = ((p * (Fintype.card μ * Fintype.card γ) + q * Fintype.card γ + r * Fintype.card μ + s : ℝ) : ℂ) • 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [ptraceRight_apply, swapComb_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Fintype.sum_prod_type, Prod.mk.injEq, Prod.swap]
  by_cases h1 : a' = a <;> by_cases h2 : b' = b <;>
    simp [h1, h2, Ne.symm, Finset.sum_add_distrib, ite_and, eq_comm]
  ring

/-- the trace form on the algebra spanned by the swaps -/
theorem trace_swapComb_mul (p q r s p' q' r' s' : ℝ) :
    ((swapComb μ γ p q r s)ᴴ * swapComb μ γ p' q' r' s').trace
      = (((Fintype.card μ * Fintype.card γ) ^ 2 * (p * p' + q * q' + r * r' + s * s')
        + Fintype.card μ * Fintype.card γ ^ 2 * (p * q' + q * p' + r * s' + s * r')
        + Fintype.card μ ^ 2 * Fintype.card γ * (p * r' + r * p' + q * s' + s * q')
        + Fintype.card μ * Fintype.card γ * (p * s' + s * p' + q * r' + r * q') : ℝ) : ℂ) := by
  rw [conjTranspose_swapComb, swapComb_mul_swapComb, ← trace_ptraceRight, ptraceRight_swapComb, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_prod, smul_eq_mul]
  push_cast
  ring

end Swaps

namespace LieRep

/-- A unit eigenvector `v` of the Casimir operator with eigenvalue `L` that is killed by `ρ(B ⊗ 1)` and `ρ(1 ⊗ Y)` and
fixed by the unitaries on the second factor: every unitary `u` on `ℂ^β` is implemented by a linear isometry of `W` that
fixes `v`. -/
structure IsFixedEigenvector (R : LieRep (α × β) W) (v : W) (L : ℝ) : Prop where
  norm_eq : ‖v‖ = 1
  left : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ (1 : Matrix β β ℂ)) v = 0
  right : ∀ Y : Matrix β β ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ Y) v = 0
  casimir : R.casimir v = (L : ℂ) • v
  invariant : ∀ u ∈ Matrix.unitaryGroup β ℂ, ∃ g : W →ₗᵢ[ℂ] W, g v = v ∧
    ∀ X w, g (R.ρ X w) = R.ρ (((1 : Matrix α α ℂ) ⊗ₖ u) * X * ((1 : Matrix α α ℂ) ⊗ₖ u)ᴴ) (g w)

namespace IsFixedEigenvector

section General

variable {R : LieRep (α × β) W} {v : W} {L : ℝ} (hv : R.IsFixedEigenvector v L)

include hv

/-- `⟨v, Θ(Z)⟩ = 0` if `tr Z = tr (F Z) = 0` -/
theorem inner_Theta_eq_zero (hn : 2 ≤ Fintype.card β) {Z : Matrix (β × β) (β × β) ℂ} (h1 : Z.trace = 0)
    (hF : (swapOp * Z).trace = 0) : inner ℂ v (R.Theta v Z) = 0 := by
  refine invariant_functional_eq_zero hn ((innerₛₗ ℂ v) ∘ₗ R.thetaL v) (fun u hu Z => ?_) h1 hF
  obtain ⟨g, hgv, hg⟩ := hv.invariant u hu
  have h := R.Theta_equivariant v g.toLinearMap hgv hg Z
  simp only [LinearMap.comp_apply, thetaL_apply, innerₛₗ_apply_apply]
  rw [← h]
  calc inner ℂ v (g (R.Theta v Z)) = inner ℂ (g v) (g (R.Theta v Z)) := by rw [hgv]
    _ = _ := g.inner_map_map _ _

/-- On the two traceless symmetry types the form `⟨Θ(Z), Θ(Z')⟩` is the trace form times `tS / dim`, `tA / dim`, and the
two types have orthogonal images. -/
theorem inner_Theta_Theta (hn : 4 ≤ Fintype.card β) :
    (∀ Z Z', IsTracelessSym 1 Z → IsTracelessSym 1 Z' → inner ℂ (R.Theta v Z) (R.Theta v Z')
      = (R.weightS v / ((Fintype.card β : ℝ) ^ 2 * (Fintype.card β - 1) * (Fintype.card β + 3) / 4) : ℝ)
        * (Zᴴ * Z').trace) ∧
    (∀ Z Z', IsTracelessSym (-1) Z → IsTracelessSym (-1) Z' → inner ℂ (R.Theta v Z) (R.Theta v Z')
      = (R.weightA v / ((Fintype.card β : ℝ) ^ 2 * (Fintype.card β + 1) * (Fintype.card β - 3) / 4) : ℝ)
        * (Zᴴ * Z').trace) ∧
    (∀ Z Z', IsTracelessSym 1 Z → IsTracelessSym (-1) Z' →
      inner ℂ (R.Theta v Z) (R.Theta v Z') = 0 ∧ inner ℂ (R.Theta v Z') (R.Theta v Z) = 0) := by
  let h : Matrix (β × β) (β × β) ℂ →ₗ⋆[ℂ] Matrix (β × β) (β × β) ℂ →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun Z Z' => inner ℂ (R.thetaL v Z) (R.thetaL v Z'))
      (fun Z₁ Z₂ Z' => by rw [map_add, inner_add_left]) (fun a Z Z' => by rw [map_smul, inner_smul_left, smul_eq_mul])
      (fun Z Z₁ Z₂ => by rw [map_add, inner_add_right])
      (fun a Z Z' => by rw [map_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply])
  have hh : ∀ Z Z', h Z Z' = inner ℂ (R.Theta v Z) (R.Theta v Z') := fun Z Z' => rfl
  obtain ⟨a, b, ha, hb, hab⟩ := invariant_form_scalar h fun u hu Z Z' => by
    obtain ⟨g, hgv, hg⟩ := hv.invariant u hu
    rw [hh, hh, ← R.Theta_equivariant v g.toLinearMap hgv hg Z, ← R.Theta_equivariant v g.toLinearMap hgv hg Z']
    exact g.inner_map_map _ _
  simp only [hh] at ha hb hab
  have hn4 : (4 : ℝ) ≤ Fintype.card β := by exact_mod_cast hn
  have key : ∀ (ε w : ℂ), (ε = 1 ∨ ε = -1) → (∀ Z Z', IsTracelessSym ε Z → IsTracelessSym ε Z' →
      inner ℂ (R.Theta v Z) (R.Theta v Z') = w * (Zᴴ * Z').trace) →
      ((∑ x : β × β, ∑ y : β × β, ‖R.Theta v (tracelessPart ε (Matrix.single x y 1))‖ ^ 2 : ℝ) : ℂ)
        = w * ((Fintype.card β : ℂ) ^ 2 * (Fintype.card β - ε) * (Fintype.card β + 3 * ε) / 4) := by
    intro ε w hε hw
    have hs := fun Z => isTracelessSym_tracelessPart hε (by omega : 3 ≤ Fintype.card β) Z
    rw [← sum_trace_tracelessPart hε (by omega), Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hw _ _ (hs _) (hs _), inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  refine ⟨fun Z Z' h1 h2 => ?_, fun Z Z' h1 h2 => ?_, hab⟩
  · have hk := key 1 a (Or.inl rfl) ha
    have hne : ((Fintype.card β : ℝ) ^ 2 * (Fintype.card β - 1) * (Fintype.card β + 3) / 4) ≠ 0 := by
      have : (0 : ℝ) < (Fintype.card β : ℝ) ^ 2 * (Fintype.card β - 1) * (Fintype.card β + 3) := by
        have : (0 : ℝ) < Fintype.card β - 1 := by linarith
        positivity
      positivity
    rw [ha Z Z' h1 h2]
    congr 1
    rw [weightS, Complex.ofReal_div, hk, eq_div_iff (Complex.ofReal_ne_zero.mpr hne)]
    push_cast
    ring
  · have hk := key (-1) b (Or.inr rfl) hb
    have hne : ((Fintype.card β : ℝ) ^ 2 * (Fintype.card β + 1) * (Fintype.card β - 3) / 4) ≠ 0 := by
      have : (0 : ℝ) < (Fintype.card β : ℝ) ^ 2 * (Fintype.card β + 1) * (Fintype.card β - 3) := by
        have : (0 : ℝ) < Fintype.card β - 3 := by linarith
        positivity
      positivity
    rw [hb Z Z' h1 h2]
    congr 1
    rw [weightA, Complex.ofReal_div, hk, eq_div_iff (Complex.ofReal_ne_zero.mpr hne)]
    push_cast
    ring

end General

section ThreeLegs

variable {R : LieRep (α × μ × γ) W} {v : W} {L : ℝ} (hv : R.IsFixedEigenvector v L)

include hv

/-- `Θ(t F + Z) = t L v + Θ(Z)` applied to combinations of swaps -/
theorem Theta_swapComb (p q r s t : ℝ) :
    R.Theta v (swapComb μ γ p q r s) = ((t * L : ℝ) : ℂ) • v + R.Theta v (swapComb μ γ p q r (s - t)) := by
  have h : swapComb μ γ p q r s = (t : ℂ) • swapOp + swapComb μ γ p q r (s - t) := by
    simp only [swapComb, Complex.ofReal_sub, sub_smul]
    abel
  rw [h, ← thetaL_apply, map_add, map_smul, thetaL_apply, thetaL_apply, R.Theta_swap hv.right, hv.casimir, smul_smul,
    Complex.ofReal_mul]

/-- shifting the coefficient of `1` does not change `Θ` -/
theorem Theta_swapComb_one (p p' q r s : ℝ) :
    R.Theta v (swapComb μ γ p q r s) = R.Theta v (swapComb μ γ p' q r s) := by
  have h : swapComb μ γ p q r s = ((p - p' : ℝ) : ℂ) • 1 + swapComb μ γ p' q r s := by
    simp only [swapComb, Complex.ofReal_sub, sub_smul]
    abel
  rw [h, ← thetaL_apply, map_add, map_smul, thetaL_apply, thetaL_apply, R.Theta_one hv.left, smul_zero, zero_add]

/-- the trace form on the parts of symmetry `ε` of two combinations of swaps -/
private def halfForm (ε m c p q r s p' q' r' s' : ℝ) : ℝ :=
  ((m * c) ^ 2 + ε * (m * c)) / 2 * (p * p' + q * q' + r * r' + s * s')
    + (m * c ^ 2 + ε * (m ^ 2 * c)) / 2 * (p * q' + q * p' + r * s' + s * r')
    + (m ^ 2 * c + ε * (m * c ^ 2)) / 2 * (p * r' + r * p' + q * s' + s * q')
    + (m * c + ε * (m * c) ^ 2) / 2 * (p * s' + s * p' + q * r' + r * q')

/-- `⟨v, Θ(Z)⟩ = 0` for a combination `Z` of swaps with `tr₂ Z = tr₂ (F Z) = 0` -/
private theorem inner_Theta_swapComb (hn : 2 ≤ Fintype.card μ * Fintype.card γ) {p q r s : ℝ}
    (h1 : p * (Fintype.card μ * Fintype.card γ) + q * Fintype.card γ + r * Fintype.card μ + s = 0)
    (h2 : s * (Fintype.card μ * Fintype.card γ) + r * Fintype.card γ + q * Fintype.card μ + p = 0) :
    inner ℂ v (R.Theta v (swapComb μ γ p q r s)) = 0 := by
  refine hv.inner_Theta_eq_zero (by rwa [Fintype.card_prod]) ?_ ?_
  · rw [← trace_ptraceRight, ptraceRight_swapComb, h1, Complex.ofReal_zero, zero_smul, Matrix.trace_zero]
  · rw [swapOp_mul_swapComb, ← trace_ptraceRight, ptraceRight_swapComb, h2, Complex.ofReal_zero, zero_smul,
      Matrix.trace_zero]

/-- inner products of vectors `t L v + Θ(Z)` for combinations `Z` of swaps with `tr₂ Z = tr₂ (F Z) = 0` -/
private theorem inner_shift (hn : 4 ≤ Fintype.card μ * Fintype.card γ) (t t' p q r s p' q' r' s' : ℝ)
    (h1 : p * (Fintype.card μ * Fintype.card γ) + q * Fintype.card γ + r * Fintype.card μ + s = 0)
    (h2 : s * (Fintype.card μ * Fintype.card γ) + r * Fintype.card γ + q * Fintype.card μ + p = 0)
    (h1' : p' * (Fintype.card μ * Fintype.card γ) + q' * Fintype.card γ + r' * Fintype.card μ + s' = 0)
    (h2' : s' * (Fintype.card μ * Fintype.card γ) + r' * Fintype.card γ + q' * Fintype.card μ + p' = 0) :
    inner ℂ (((t * L : ℝ) : ℂ) • v + R.Theta v (swapComb μ γ p q r s))
        (((t' * L : ℝ) : ℂ) • v + R.Theta v (swapComb μ γ p' q' r' s'))
      = ((t * t' * L ^ 2
        + R.weightS v / ((Fintype.card μ * Fintype.card γ : ℝ) ^ 2 * (Fintype.card μ * Fintype.card γ - 1)
            * (Fintype.card μ * Fintype.card γ + 3) / 4)
          * halfForm 1 (Fintype.card μ) (Fintype.card γ) p q r s p' q' r' s'
        + R.weightA v / ((Fintype.card μ * Fintype.card γ : ℝ) ^ 2 * (Fintype.card μ * Fintype.card γ + 1)
            * (Fintype.card μ * Fintype.card γ - 3) / 4)
          * halfForm (-1) (Fintype.card μ) (Fintype.card γ) p q r s p' q' r' s' : ℝ) : ℂ) := by
  have hcard : 4 ≤ Fintype.card (μ × γ) := by rwa [Fintype.card_prod]
  -- the parts of symmetry `ε`
  let half : ℝ → ℝ → ℝ → ℝ → ℝ → Matrix ((μ × γ) × (μ × γ)) ((μ × γ) × (μ × γ)) ℂ := fun ε p q r s =>
    swapComb μ γ ((p + ε * s) / 2) ((q + ε * r) / 2) ((r + ε * q) / 2) ((s + ε * p) / 2)
  have hhalf : ∀ ε : ℝ, ε * ε = 1 → ∀ p q r s : ℝ,
      p * (Fintype.card μ * Fintype.card γ) + q * Fintype.card γ + r * Fintype.card μ + s = 0 →
      s * (Fintype.card μ * Fintype.card γ) + r * Fintype.card γ + q * Fintype.card μ + p = 0 →
      IsTracelessSym (ε : ℂ) (half ε p q r s) := by
    intro ε hε p q r s h1 h2
    have hs : swapComb μ γ ((s + ε * p) / 2) ((r + ε * q) / 2) ((q + ε * r) / 2) ((p + ε * s) / 2)
        = (ε : ℂ) • half ε p q r s := by
      have e : ∀ a b : ℝ, (a + ε * b) / 2 = ε * ((b + ε * a) / 2) := fun a b => by
        linear_combination (-a / 2) * hε
      simp only [half, swapComb, smul_add, smul_smul, ← Complex.ofReal_mul]
      rw [← e s p, ← e r q, ← e q r, ← e p s]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hs]; exact swapOp_mul_swapComb _ _ _ _
    · rw [← hs]; exact swapComb_mul_swapOp _ _ _ _
    · simp only [half]
      rw [ptraceRight_swapComb]
      convert zero_smul ℂ _
      rw [Complex.ofReal_eq_zero]
      linear_combination h1 / 2 + ε / 2 * h2
  have hsplit : ∀ p q r s : ℝ, R.Theta v (swapComb μ γ p q r s)
      = R.Theta v (half 1 p q r s) + R.Theta v (half (-1) p q r s) := by
    intro p q r s
    rw [← thetaL_apply, ← thetaL_apply, ← thetaL_apply, ← map_add]
    congr 1
    simp only [half, swapComb]
    push_cast
    module
  have htr : ∀ ε : ℝ, ε * ε = 1 → ((half ε p q r s)ᴴ * half ε p' q' r' s').trace
      = (halfForm ε (Fintype.card μ) (Fintype.card γ) p q r s p' q' r' s' : ℂ) := by
    intro ε hε
    simp only [half]
    rw [trace_swapComb_mul, Complex.ofReal_inj, halfForm]
    generalize (Fintype.card μ : ℝ) = m
    generalize (Fintype.card γ : ℝ) = c
    linear_combination (((m * c) ^ 2 * (p * p' + q * q' + r * r' + s * s') + m * c ^ 2 * (p * q' + q * p' + r * s'
      + s * r') + m ^ 2 * c * (p * r' + r * p' + q * s' + s * q') + m * c * (p * s' + s * p' + q * r'
      + r * q')) / 4) * hε
  have hz := hv.inner_Theta_swapComb (by omega) h1 h2
  have hz' := hv.inner_Theta_swapComb (by omega) h1' h2'
  have hvv : inner ℂ v v = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hv.norm_eq]; simp
  obtain ⟨hS, hA, hSA⟩ := hv.inner_Theta_Theta hcard
  have hp := hhalf 1 (by norm_num) p q r s h1 h2
  have hm := hhalf (-1) (by norm_num) p q r s h1 h2
  have hp' := hhalf 1 (by norm_num) p' q' r' s' h1' h2'
  have hm' := hhalf (-1) (by norm_num) p' q' r' s' h1' h2'
  have htp := htr 1 (by norm_num)
  have htm := htr (-1) (by norm_num)
  rw [Complex.ofReal_one] at hp hp'
  rw [Complex.ofReal_neg, Complex.ofReal_one] at hm hm'
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, hvv, hz', inner_eq_zero_symm.mp hz, Complex.conj_ofReal, hsplit p q r s, hsplit p' q' r' s',
    inner_add_left, inner_add_right, inner_add_right, hS _ _ hp hp', hA _ _ hm hm', (hSA _ _ hp hm').1,
    (hSA _ _ hp' hm).2, htp, htm]
  simp only [Fintype.card_prod]
  push_cast
  ring

omit hv in
/-- the coefficients of the shifted combinations satisfy the two trace conditions -/
private theorem coeff_conditions {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (hn : 4 ≤ m * c) :
    let θ := (m ^ 2 - 1) / ((m * c) ^ 2 - 1)
    (θ - 1) / (m * c) * (m * c) + 1 / c * c - θ = 0 ∧ -θ * (m * c) + 1 / c * m + (θ - 1) / (m * c) = 0 := by
  have h : (m * c) ^ 2 - 1 ≠ 0 := by nlinarith
  have h' : m ^ 2 * c ^ 2 - 1 ≠ 0 := by rwa [← mul_pow]
  constructor
  · field_simp
    ring
  · field_simp
    ring

omit hv [DecidableEq μ] [DecidableEq γ] in
private theorem card_ne (hn : 4 ≤ Fintype.card μ * Fintype.card γ) :
    (0 : ℝ) < Fintype.card μ ∧ (0 : ℝ) < Fintype.card γ ∧ (4 : ℝ) ≤ Fintype.card μ * Fintype.card γ := by
  have h1 : Fintype.card μ ≠ 0 := fun h => by simp [h] at hn
  have h2 : Fintype.card γ ≠ 0 := fun h => by simp [h] at hn
  exact ⟨by exact_mod_cast Nat.pos_of_ne_zero h1, by exact_mod_cast Nat.pos_of_ne_zero h2, by exact_mod_cast hn⟩

/-- `XAM v = θ L v + Θ(Z)` with `tr₂ Z = tr₂ (F Z) = 0` -/
private theorem XAM_eq (θ : ℝ) : R.XAM v = ((θ * L : ℝ) : ℂ) • v + R.Theta v (swapComb μ γ
    ((θ - 1) / (Fintype.card μ * Fintype.card γ)) (1 / Fintype.card γ) 0 (-θ)) := by
  have h : (Fintype.card γ : ℂ)⁻¹ • (swapFst μ γ - (Fintype.card μ : ℂ)⁻¹ • 1)
      = swapComb μ γ (-(1 / (Fintype.card μ * Fintype.card γ))) (1 / Fintype.card γ) 0 0 := by
    simp only [swapComb, smul_sub, smul_smul]
    push_cast
    rw [zero_smul, zero_smul, add_zero, add_zero, one_div, one_div, mul_inv, neg_smul,
      mul_comm (Fintype.card μ : ℂ)⁻¹]
    abel
  rw [R.Theta_swapFst, h, hv.Theta_swapComb _ _ _ _ θ, zero_sub, hv.Theta_swapComb_one]

/-- `XAC v = θ L v + Θ(Z)` with `tr₂ Z = tr₂ (F Z) = 0` -/
private theorem XAC_eq (θ : ℝ) : R.XAC v = ((θ * L : ℝ) : ℂ) • v + R.Theta v (swapComb μ γ
    ((θ - 1) / (Fintype.card μ * Fintype.card γ)) 0 (1 / Fintype.card μ) (-θ)) := by
  have h : (Fintype.card μ : ℂ)⁻¹ • (swapSnd μ γ - (Fintype.card γ : ℂ)⁻¹ • 1)
      = swapComb μ γ (-(1 / (Fintype.card μ * Fintype.card γ))) 0 (1 / Fintype.card μ) 0 := by
    simp only [swapComb, smul_sub, smul_smul]
    push_cast
    rw [zero_smul, zero_smul, add_zero, add_zero, one_div, one_div, mul_inv, neg_smul]
    abel
  rw [R.Theta_swapSnd, h, hv.Theta_swapComb _ _ _ _ θ, zero_sub, hv.Theta_swapComb_one]

/-- the inner products of `v`, `XAM v`, `XAC v`, in terms of the trace forms -/
private theorem inner_all (hn : 4 ≤ Fintype.card μ * Fintype.card γ) {m c : ℝ} (hm : m = Fintype.card μ)
    (hc : c = Fintype.card γ) {θM θC : ℝ} (hM : θM = (m ^ 2 - 1) / ((m * c) ^ 2 - 1))
    (hC : θC = (c ^ 2 - 1) / ((m * c) ^ 2 - 1)) (a b : ℝ)
    (ha : a = R.weightS v / ((m * c) ^ 2 * (m * c - 1) * (m * c + 3) / 4))
    (hb : b = R.weightA v / ((m * c) ^ 2 * (m * c + 1) * (m * c - 3) / 4)) :
    inner ℂ v (R.XAM v) = ((θM * L : ℝ) : ℂ) ∧ inner ℂ v (R.XAC v) = ((θC * L : ℝ) : ℂ) ∧
    inner ℂ (R.XAM v) (R.XAM v) = ((θM * θM * L ^ 2
      + a * halfForm 1 m c ((θM - 1) / (m * c)) (1 / c) 0 (-θM) ((θM - 1) / (m * c)) (1 / c) 0 (-θM)
      + b * halfForm (-1) m c ((θM - 1) / (m * c)) (1 / c) 0 (-θM) ((θM - 1) / (m * c)) (1 / c) 0 (-θM) : ℝ) : ℂ) ∧
    inner ℂ (R.XAC v) (R.XAC v) = ((θC * θC * L ^ 2
      + a * halfForm 1 m c ((θC - 1) / (m * c)) 0 (1 / m) (-θC) ((θC - 1) / (m * c)) 0 (1 / m) (-θC)
      + b * halfForm (-1) m c ((θC - 1) / (m * c)) 0 (1 / m) (-θC) ((θC - 1) / (m * c)) 0 (1 / m) (-θC) : ℝ) : ℂ) ∧
    inner ℂ (R.XAM v) (R.XAC v) = ((θM * θC * L ^ 2
      + a * halfForm 1 m c ((θM - 1) / (m * c)) (1 / c) 0 (-θM) ((θC - 1) / (m * c)) 0 (1 / m) (-θC)
      + b * halfForm (-1) m c ((θM - 1) / (m * c)) (1 / c) 0 (-θM) ((θC - 1) / (m * c)) 0 (1 / m) (-θC) : ℝ) : ℂ) := by
  obtain ⟨hm0, hc0, h4⟩ := card_ne hn
  rw [← hm, ← hc] at h4
  rw [← hm] at hm0
  rw [← hc] at hc0
  obtain ⟨hM1, hM2⟩ := coeff_conditions hm0 hc0 h4
  obtain ⟨hC1, hC2⟩ := coeff_conditions hc0 hm0 (by linarith)
  rw [mul_comm c m] at hC1 hC2
  rw [← hM] at hM1 hM2
  rw [← hC] at hC1 hC2
  have h1 : (θM - 1) / (m * c) * (m * c) + 1 / c * c + 0 * m + -θM = 0 := by linear_combination hM1
  have h2 : -θM * (m * c) + 0 * c + 1 / c * m + (θM - 1) / (m * c) = 0 := by linear_combination hM2
  have h3 : (θC - 1) / (m * c) * (m * c) + 0 * c + 1 / m * m + -θC = 0 := by linear_combination hC1
  have h4 : -θC * (m * c) + 1 / m * c + 0 * m + (θC - 1) / (m * c) = 0 := by linear_combination hC2
  have hvv : inner ℂ v v = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hv.norm_eq]; simp
  have eM := hv.XAM_eq θM
  have eC := hv.XAC_eq θC
  subst hm hc
  rw [eM, eC, ha, hb]
  refine ⟨?_, ?_, hv.inner_shift hn _ _ _ _ _ _ _ _ _ _ h1 h2 h1 h2, hv.inner_shift hn _ _ _ _ _ _ _ _ _ _ h3 h4 h3 h4,
    hv.inner_shift hn _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4⟩
  · rw [inner_add_right, inner_smul_right, hvv, hv.inner_Theta_swapComb (by omega) h1 h2, mul_one, add_zero]
  · rw [inner_add_right, inner_smul_right, hvv, hv.inner_Theta_swapComb (by omega) h3 h4, mul_one, add_zero]

/-- `re ⟨v, XAM v⟩ = θ_M L` with `θ_M = (m² − 1) / (n² − 1)`, for `n = m c ≥ 4`. -/
theorem re_inner_XAM (hn : 4 ≤ Fintype.card μ * Fintype.card γ) {m c n : ℝ} (hm : m = Fintype.card μ)
    (hc : c = Fintype.card γ) (hmc : n = m * c) :
    (inner ℂ v (R.XAM v)).re = (m ^ 2 - 1) / (n ^ 2 - 1) * L := by
  rw [(hv.inner_all hn hm hc rfl rfl _ _ rfl rfl).1, Complex.ofReal_re, hmc]

/-- `re ⟨v, XAC v⟩ = θ_C L` with `θ_C = (c² − 1) / (n² − 1)`, for `n = m c ≥ 4`. -/
theorem re_inner_XAC (hn : 4 ≤ Fintype.card μ * Fintype.card γ) {m c n : ℝ} (hm : m = Fintype.card μ)
    (hc : c = Fintype.card γ) (hmc : n = m * c) :
    (inner ℂ v (R.XAC v)).re = (c ^ 2 - 1) / (n ^ 2 - 1) * L := by
  rw [(hv.inner_all hn hm hc rfl rfl _ _ rfl rfl).2.1, Complex.ofReal_re, hmc]

omit hv in
private theorem norm_sq_of_inner {w : W} {x : ℝ} (h : inner ℂ w w = (x : ℂ)) : ‖w‖ ^ 2 = x := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  exact Complex.ofReal_re x

omit hv in
private theorem halfForm_comm (ε m c p q r s p' q' r' s' : ℝ) :
    halfForm ε m c p q r s p' q' r' s' = halfForm ε c m p r q s p' r' q' s' := by
  simp only [halfForm]
  ring

omit hv in
/-- the arithmetic of the variance of `XAM v` -/
private theorem variance_identity {m c : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (h1 : m * c - 1 ≠ 0) (h2 : m * c + 1 ≠ 0)
    (h3 : m * c + 3 ≠ 0) (h4 : m * c - 3 ≠ 0) (L tS tA : ℝ) :
    let θ := (m ^ 2 - 1) / ((m * c) ^ 2 - 1)
    θ * θ * L ^ 2
      + tS / ((m * c) ^ 2 * (m * c - 1) * (m * c + 3) / 4)
        * halfForm 1 m c ((θ - 1) / (m * c)) (1 / c) 0 (-θ) ((θ - 1) / (m * c)) (1 / c) 0 (-θ)
      + tA / ((m * c) ^ 2 * (m * c + 1) * (m * c - 3) / 4)
        * halfForm (-1) m c ((θ - 1) / (m * c)) (1 / c) 0 (-θ) ((θ - 1) / (m * c)) (1 / c) 0 (-θ) - θ ^ 2 * L ^ 2
      = 2 * (m ^ 2 - 1) * (c ^ 2 - 1) / ((m * c) ^ 2 * ((m * c) ^ 2 - 1)) * (m / c)
        * (tS / (m * c + 3) + tA / (m * c - 3)) := by
  have h5 : (m * c) ^ 2 - 1 = (m * c - 1) * (m * c + 1) := by ring
  simp only [halfForm]
  rw [h5]
  field_simp
  ring

omit hv [DecidableEq μ] [DecidableEq γ] in
/-- the denominators are nonzero -/
private theorem denominators (hn : 4 ≤ Fintype.card μ * Fintype.card γ) {m c : ℝ} (hm : m = Fintype.card μ)
    (hc : c = Fintype.card γ) : m ≠ 0 ∧ c ≠ 0 ∧ m * c - 1 ≠ 0 ∧ m * c + 1 ≠ 0 ∧ m * c + 3 ≠ 0 ∧ m * c - 3 ≠ 0
      ∧ (m * c) ^ 2 - 1 = (m * c - 1) * (m * c + 1) := by
  obtain ⟨hm0, hc0, h4⟩ := card_ne hn
  rw [← hm] at hm0 h4
  rw [← hc] at hc0 h4
  exact ⟨hm0.ne', hc0.ne', by linarith, by linarith, by linarith, by linarith, by ring⟩

/-- `‖XAM v‖² − θ_M² L² = K (m / c) (tS / (n + 3) + tA / (n − 3))` for `n = m c ≥ 4`, where
`K = 2 (m² − 1) (c² − 1) / (n² (n² − 1))`. -/
theorem norm_XAM_sq (hn : 4 ≤ Fintype.card μ * Fintype.card γ) {m c n : ℝ} (hm : m = Fintype.card μ)
    (hc : c = Fintype.card γ) (hmc : n = m * c) :
    ‖R.XAM v‖ ^ 2 - ((m ^ 2 - 1) / (n ^ 2 - 1)) ^ 2 * L ^ 2
      = 2 * (m ^ 2 - 1) * (c ^ 2 - 1) / (n ^ 2 * (n ^ 2 - 1)) * (m / c)
        * (R.weightS v / (n + 3) + R.weightA v / (n - 3)) := by
  have h := norm_sq_of_inner (hv.inner_all hn hm hc rfl rfl _ _ rfl rfl).2.2.1
  obtain ⟨hm0, hc0, h1, h2, h3, h4, h5⟩ := denominators hn hm hc
  rw [h, hmc]
  exact variance_identity hm0 hc0 h1 h2 h3 h4 L _ _

/-- `‖XAC v‖² − θ_C² L² = K (c / m) (tS / (n + 3) + tA / (n − 3))` for `n = m c ≥ 4`, where
`K = 2 (m² − 1) (c² − 1) / (n² (n² − 1))`. -/
theorem norm_XAC_sq (hn : 4 ≤ Fintype.card μ * Fintype.card γ) {m c n : ℝ} (hm : m = Fintype.card μ)
    (hc : c = Fintype.card γ) (hmc : n = m * c) :
    ‖R.XAC v‖ ^ 2 - ((c ^ 2 - 1) / (n ^ 2 - 1)) ^ 2 * L ^ 2
      = 2 * (m ^ 2 - 1) * (c ^ 2 - 1) / (n ^ 2 * (n ^ 2 - 1)) * (c / m)
        * (R.weightS v / (n + 3) + R.weightA v / (n - 3)) := by
  have h := norm_sq_of_inner (hv.inner_all hn hm hc rfl rfl _ _ rfl rfl).2.2.2.1
  obtain ⟨hm0, hc0, h1, h2, h3, h4, h5⟩ := denominators hn hm hc
  rw [h, hmc, halfForm_comm, halfForm_comm (-1), mul_comm m c]
  have e := variance_identity hc0 hm0 (by rwa [mul_comm]) (by rwa [mul_comm]) (by rwa [mul_comm]) (by rwa [mul_comm]) L
    (R.weightS v) (R.weightA v)
  rw [e]
  ring

/-- `re ⟨XAM v, XAC v⟩ − θ_M θ_C L² = K (tS / (n + 3) − tA / (n − 3))` for `n = m c ≥ 4`, where
`K = 2 (m² − 1) (c² − 1) / (n² (n² − 1))`. -/
theorem re_inner_XAM_XAC (hn : 4 ≤ Fintype.card μ * Fintype.card γ) {m c n : ℝ} (hm : m = Fintype.card μ)
    (hc : c = Fintype.card γ) (hmc : n = m * c) :
    (inner ℂ (R.XAM v) (R.XAC v)).re - (m ^ 2 - 1) / (n ^ 2 - 1) * ((c ^ 2 - 1) / (n ^ 2 - 1)) * L ^ 2
      = 2 * (m ^ 2 - 1) * (c ^ 2 - 1) / (n ^ 2 * (n ^ 2 - 1))
        * (R.weightS v / (n + 3) - R.weightA v / (n - 3)) := by
  have h := congrArg Complex.re (hv.inner_all hn hm hc rfl rfl _ _ rfl rfl).2.2.2.2
  obtain ⟨hm0, hc0, h1, h2, h3, h4, h5⟩ := denominators hn hm hc
  rw [Complex.ofReal_re] at h
  rw [h, hmc, h5]
  simp only [halfForm]
  field_simp
  ring

end ThreeLegs

end IsFixedEigenvector

end LieRep

end PathGap

end

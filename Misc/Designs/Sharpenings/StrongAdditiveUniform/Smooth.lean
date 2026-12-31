import Misc.Designs.Sharpenings.StrongAdditiveUniform.SiteLaw
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Placement

/-!
# Smooth operators

An operator `Y` on the copies and a reference is smooth when it is at most a constant times `1 ⊗ G`, and its reduced operator on the
reference is at most `G`. In the proof `G` is close to the reduced state, so smoothness says that the copies are nearly maximally
mixed in the strongest sense (a max-entropy bound). The circuits preserve smoothness, and so does the choice of a vector of the
reference.

## Main definitions and results

* `Smooth c G Y`, with `Smooth.ch`: the averaged channel of a circuit keeps it;
* `refQuad G v`, `Smooth.quad`: the operator of the copies for a vector `v` of the reference;
* `hsN_traceOut_le_of_refQuad`: a bound for all vectors of the reference bounds the reduced operator.
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.TestersAux MatchAdd.RoundsAux

variable {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The quadratic form of `G` at `v`. -/
def refQuad (G : Matrix α α ℂ) (v : α → ℂ) : ℝ := (∑ a, ∑ b, star (v a) * G a b * v b).re

/-- `1 ⊗ G` on the copies and the reference. -/
def oneRef (n q p p' : ℕ) (G : Matrix α α ℂ) : SecOp n q p p' α := (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ G

/-- **Smooth operators**: `0 ≤ Y ≤ c (1 ⊗ G)`, and the reduced operator is at most `G`. -/
structure Smooth (c : ℝ) (G : Matrix α α ℂ) (Y : SecOp n q p p' α) : Prop where
  pos : Y.PosSemidef
  ref_pos : G.PosSemidef
  le : (c • oneRef n q p p' G - Y).PosSemidef
  traceOut_le : (G - traceOut Y).PosSemidef

omit [DecidableEq α] in
theorem refQuad_eq (G : Matrix α α ℂ) (v : α → ℂ) : refQuad G v = (star v ⬝ᵥ (G *ᵥ v)).re := by
  unfold refQuad
  congr 1
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq α] in
theorem refQuad_nonneg {G : Matrix α α ℂ} (hG : G.PosSemidef) (v : α → ℂ) : 0 ≤ refQuad G v := by
  rw [refQuad_eq]
  exact (Complex.nonneg_iff.1 (hG.dotProduct_mulVec_nonneg v)).1

omit [DecidableEq α] in
theorem refQuad_sub (G H : Matrix α α ℂ) (v : α → ℂ) : refQuad (G - H) v = refQuad G v - refQuad H v := by
  rw [refQuad_eq, refQuad_eq, refQuad_eq, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

omit [DecidableEq α] in
/-- For a positive `G` the quadratic form is real. -/
theorem refQuad_ofReal {G : Matrix α α ℂ} (hG : G.PosSemidef) (v : α → ℂ) :
    ∑ a, ∑ b, star (v a) * G a b * v b = (refQuad G v : ℂ) := by
  have h : ∑ a, ∑ b, star (v a) * G a b * v b = star v ⬝ᵥ (G *ᵥ v) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine Complex.ext rfl ?_
  rw [h, Complex.ofReal_im]
  exact (Complex.nonneg_iff.1 (hG.dotProduct_mulVec_nonneg v)).2.symm

/-- **A bound for all vectors of the reference** bounds the reduced operator. -/
theorem hsN_traceOut_le_of_refQuad {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    {Y : Matrix (ι × α) (ι × α) ℂ} (hY : Y.PosSemidef) {G : Matrix α α ℂ} (hG : G.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : α → ℂ, (M * Matrix.of fun x y => ∑ a, ∑ b, star (v a) * Y (x, a) (y, b) * v b).trace.re ≤ c * refQuad G v) :
    hsN (traceOut ((M ⊗ₖ (1 : Matrix α α ℂ)) * Y)) ≤ c ^ 2 * hsN G := by
  obtain ⟨K, hK⟩ := exists_traceOut_factor hY
  obtain ⟨m, hm⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hM
  obtain ⟨S, hS⟩ : ∃ S : Matrix α α ℂ, S = traceOut ((M ⊗ₖ (1 : Matrix α α ℂ)) * Y) := ⟨_, rfl⟩
  have hSp : S.PosSemidef := by
    have h1 : (Sᵀ).PosSemidef := by
      rw [hS, hK M, hm, ← conj_kron_sq]
      exact posSemidef_conjTranspose_mul_self _
    have h2 := h1.transpose
    rwa [Matrix.transpose_transpose] at h2
  have hD : (c • G - S).IsHermitian := by
    show (c • G - S)ᴴ = c • G - S
    rw [conjTranspose_sub, conjTranspose_smul, star_trivial, hG.isHermitian.eq, hSp.isHermitian.eq]
  have hsub : (c • G - S).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hD fun v => ?_
    refine Complex.nonneg_iff.2 ⟨?_, (hD.im_star_dotProduct_mulVec_self v).symm⟩
    have h1 := h v
    rw [trace_mul_quad M Y v, ← hS] at h1
    have h2 : (∑ a, ∑ b, star (v a) * S a b * v b).re = (star v ⬝ᵥ (S *ᵥ v)).re := refQuad_eq S v
    rw [h2, refQuad_eq] at h1
    rw [Matrix.sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, Complex.sub_re, Complex.real_smul,
      Complex.re_ofReal_mul]
    linarith only [h1]
  rw [← hS]
  exact hsN_le_of_posSemidef_sub hSp hG hc hsub

/-! ## The channels -/

theorem gateCE_oneRef (e : Edge n) (G : Matrix α α ℂ) : gateCE p p' α e (oneRef n q p p' G) = oneRef n q p p' G := by
  have h := gateCE_haarCE p p' α e (oneRef n q p p' G)
  unfold oneRef at h ⊢
  rwa [haarCE_ref] at h

theorem traceOut_chanList (l : List (Edge n)) (Y : SecOp n q p p' α) : traceOut (chanList p p' α l Y) = traceOut Y := by
  have h := traceOut_mul_chanList l (1 : SecOp n q p p' Unit) Y
  rw [dropU_one, MatchAdd.ConeOp.chanList_one, dropU_one, one_kronecker_one, Matrix.one_mul, Matrix.one_mul] at h
  exact h

omit [Fintype α] [DecidableEq α] in
theorem traceOut_sub {ι : Type*} [Fintype ι] (X Y : Matrix (ι × α) (ι × α) ℂ) :
    traceOut (X - Y) = traceOut X - traceOut Y := by
  ext a b
  exact Finset.sum_sub_distrib _ _

/-- The partial trace as a linear map. -/
def traceOutL (ι : Type) [Fintype ι] (α : Type) : Matrix (ι × α) (ι × α) ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun := traceOut
  map_add' X Y := by
    ext a b
    exact Finset.sum_add_distrib
  map_smul' z X := by
    ext a b
    exact (Finset.mul_sum _ _ _).symm

theorem traceOut_ch (L : SiteLaw n) (Y : SecOp n q p p' α) : traceOut (L.ch q p p' α Y) = traceOut Y :=
  L.map_ch_of_forall (traceOutL _ α) fun l => traceOut_chanList l Y

theorem Smooth.ch {c : ℝ} {G : Matrix α α ℂ} {Y : SecOp n q p p' α} (h : Smooth c G Y) (L : SiteLaw n) :
    Smooth c G (L.ch q p p' α Y) where
  pos := L.posSemidef_ch h.pos
  ref_pos := h.ref_pos
  le := by
    have h1 := L.posSemidef_ch h.le
    rwa [map_sub, LinearMap.map_smul_of_tower, L.ch_of_fixed fun e => gateCE_oneRef e G] at h1
  traceOut_le := by
    rw [traceOut_ch]
    exact h.traceOut_le

/-! ## The vectors of the reference -/

theorem trace_quadOp (Y : SecOp n q p p' α) (v : α → ℂ) : (quadOp Y v).trace.re = refQuad (traceOut Y) v := by
  have h := trace_mul_quad (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) Y v
  rw [Matrix.one_mul, one_kronecker_one, Matrix.one_mul] at h
  exact congrArg Complex.re h

theorem trace_quadOp_unit (Y : SecOp n q p p' α) (v : α → ℂ) :
    (quadOp Y v ⊗ₖ (1 : Matrix Unit Unit ℂ)).trace.re = refQuad (traceOut Y) v := by
  rw [trace_kronecker, trace_one, Fintype.card_unit, Nat.cast_one, mul_one, trace_quadOp]

/-- **The operator of the copies for a vector of the reference.** -/
theorem Smooth.quad {c : ℝ} {G : Matrix α α ℂ} {Y : SecOp n q p p' α} (h : Smooth c G Y) (v : α → ℂ) :
    (quadOp Y v ⊗ₖ (1 : Matrix Unit Unit ℂ)).PosSemidef ∧
      (quadOp Y v ⊗ₖ (1 : Matrix Unit Unit ℂ)).trace.re ≤ refQuad G v ∧
      ((c * refQuad G v) • (1 : SecOp n q p p' Unit) - quadOp Y v ⊗ₖ (1 : Matrix Unit Unit ℂ)).PosSemidef := by
  refine ⟨posSemidef_quadOp_kron h.pos v, ?_, ?_⟩
  · have h1 := refQuad_nonneg h.traceOut_le v
    rw [refQuad_sub] at h1
    rw [trace_quadOp_unit]
    linarith only [h1]
  · have h1 := posSemidef_quadOp_kron h.le v
    have h2 : quadOp (c • oneRef n q p p' G - Y) v ⊗ₖ (1 : Matrix Unit Unit ℂ) =
        (c * refQuad G v) • (1 : SecOp n q p p' Unit) - quadOp Y v ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
      have h3 : quadOp (c • oneRef n q p p' G - Y) v =
          (c * refQuad G v) • (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) - quadOp Y v := by
        ext x y
        have h4 : ∀ a b, star (v a) * (c • oneRef n q p p' G - Y) (x, a) (y, b) * v b =
            (c : ℂ) * (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) x y * (star (v a) * G a b * v b) -
              star (v a) * Y (x, a) (y, b) * v b := by
          intro a b
          have h5 : (c • oneRef n q p p' G - Y) (x, a) (y, b) =
              (c : ℂ) * ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) x y * G a b) - Y (x, a) (y, b) := by
            rw [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
            rfl
          rw [h5]
          ring
        calc quadOp (c • oneRef n q p p' G - Y) v x y
            = ∑ a, ∑ b, ((c : ℂ) * (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) x y * (star (v a) * G a b * v b) -
              star (v a) * Y (x, a) (y, b) * v b) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h4 a b
          _ = (c : ℂ) * (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) x y * (refQuad G v : ℂ) - quadOp Y v x y := by
              simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
              rw [refQuad_ofReal h.ref_pos v]
              rfl
          _ = _ := by
              rw [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul]
              ring
      rw [h3]
      ext x y
      obtain ⟨x, u⟩ := x
      obtain ⟨y, u'⟩ := y
      rw [Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply,
        Subsingleton.elim u' u, Matrix.one_apply_eq, mul_one, mul_one]
      congr 2
      simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
    rwa [h2] at h1

/-- The normalized reference operator: `1 ⊗ G / D`, with the reduced operator `G`. -/
def mixRef (n q p p' : ℕ) (G : Matrix α α ℂ) : SecOp n q p p' α :=
  ((Fintype.card (PReg n q p p') : ℂ)⁻¹) • oneRef n q p p' G

omit [Fintype α] [DecidableEq α] in
theorem traceOut_mixRef (hq : 1 ≤ q) (G : Matrix α α ℂ) : traceOut (mixRef n q p p' G) = G := by
  have : NeZero q := ⟨by omega⟩
  have hD : (Fintype.card (PReg n q p p') : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext a b
  have h1 : ∀ x : PReg n q p p', mixRef n q p p' G (x, a) (x, b) = (Fintype.card (PReg n q p p') : ℂ)⁻¹ * G a b := fun x => by
    show (Fintype.card (PReg n q p p') : ℂ)⁻¹ * ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) x x * G a b) = _
    rw [Matrix.one_apply_eq, one_mul]
  show ∑ x, mixRef n q p p' G (x, a) (x, b) = G a b
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hD, one_mul]

end StrongKDesign.UnifAdd

end

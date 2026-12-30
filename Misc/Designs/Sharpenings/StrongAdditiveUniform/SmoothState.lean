import Misc.Designs.Sharpenings.MatchingStrongAdditive.Relaxation
import Misc.Designs.Sharpenings.MatchingStrongAdditive.Testers
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.RegionComponents
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Smoothing
import Misc.Designs.Sharpenings.StrongAdditiveUniform.SmoothCaps

/-!
# The output of a circuit is close to a smooth operator

Let the state `X` on the copies and a reference have no weight on the permutations that are not through. If the output of a
random circuit on `Z = (1 - δ) X + δ · (maximally mixed)` is within relative entropy `d` of the Haar output, then it is
`3 √η`-close in trace norm to a smooth operator, at level `Λ / D` with `log (Λ / 16 (p+p')!) ≥ 2 (d + log 2) / η`.

## Main results

* **`exists_smooth_of_drel`**: the smooth approximation;
* `notThrough_of_typ`, `notThrough_of_fwd`: the hypothesis on `X` holds for `0`-typical states, and when all copies are
  forward copies.
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.TestersAux MatchAdd.RoundsAux MatchAdd.RelaxAux SweepColour

variable {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-! ## Two general facts -/

theorem posDef_of_sub_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c)
    (h : (M - c • (1 : Matrix ι ι ℂ)).PosSemidef) : M.PosDef := by
  have h1 : (c • (1 : Matrix ι ι ℂ)).PosDef := PosDef.one.smul hc
  have h2 := h1.add_posSemidef h
  rwa [add_sub_cancel] at h2

theorem hsN_one_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι] : hsN (1 : Matrix ι ι ℂ) = Fintype.card ι := by
  simp [hsN]

omit [Fintype α] in
theorem traceOut_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι] :
    traceOut (1 : Matrix (ι × α) (ι × α) ℂ) = (Fintype.card ι : ℝ) • (1 : Matrix α α ℂ) := by
  ext a b
  show ∑ x : ι, (1 : Matrix (ι × α) (ι × α) ℂ) (x, a) (x, b) = _
  have h : ∀ x : ι, (1 : Matrix (ι × α) (ι × α) ℂ) (x, a) (x, b) = (1 : Matrix α α ℂ) a b := by
    intro x
    simp only [Matrix.one_apply, Prod.mk.injEq, true_and]
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_const, Finset.card_univ, Matrix.smul_apply, Complex.real_smul,
    nsmul_eq_mul, Complex.ofReal_natCast]

/-! ## The components on the empty set -/

/-- **Permutations that are through**: the component on the empty set is at most the reduced operator. -/
theorem compNorm_pT_le_refNorm (hq : 1 ≤ q) {π : Equiv.Perm (Fin (p + p'))} (hπ : IsThrough p p' π)
    {W : SecOp n q p p' α} (hW : W.PosSemidef) : compNorm π ∅ (pT W) ≤ refNorm (pT W) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨R, hR, -, h⟩ := exists_through (n := n) hq hπ
  have h1 := h α ∅ W W 1 zero_le_one fun E _ _ => by
    have e : siteProd ∅ E = 1 := by simp [siteProd]
    have hO : Ops.dropU R * (Ops.dropU R)ᴴ = 1 := by
      rw [Ops.dropU_conjTranspose, ← Ops.dropU_mul, hR, dropU_one]
    rw [e, Matrix.one_mul, one_pow, one_mul]
    refine hsN_traceOut_contr_le ?_ hW
    rw [hO, sub_self]
    exact PosSemidef.zero
  rwa [Finset.card_empty, mul_zero, pow_zero, one_mul, one_mul] at h1

/-- A part without component on the empty set can be dropped. -/
theorem compNorm_pT_add_of_zero (π : Equiv.Perm (Fin (p + p'))) {X M : SecOp n q p p' α} (c : ℝ)
    (h : compNorm π ∅ (pT X) = 0) : compNorm π ∅ (pT (c • X + M)) = compNorm π ∅ (pT M) := by
  have h0 : siteComp ∅ (permR n q α π * pT X) = 0 :=
    eq_zero_of_hsN ((Real.sqrt_eq_zero (hsN_nonneg _)).1 h)
  unfold compNorm
  rw [map_add, LinearMap.map_smul_of_tower, Matrix.mul_add, Matrix.mul_smul, map_add, LinearMap.map_smul_of_tower, h0,
    smul_zero, zero_add]

/-! ## The scaled state -/

/-- `Q A Q = P²` for the fourth root `P` of `A`. -/
theorem fourth_root_scaled {P Q A : Matrix α α ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1) (hP4 : P * P * (P * P) = A) :
    Q * A * Q = P * P := by
  calc Q * A * Q = (Q * P) * P * P * (P * Q) := by
        rw [← hP4]
        simp only [Matrix.mul_assoc]
    _ = P * P := by rw [hQP, hPQ, Matrix.one_mul, Matrix.mul_one]

theorem hsN_fourth_root_scaled {P Q A : Matrix α α ℂ} (hP : Pᴴ = P) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP4 : P * P * (P * P) = A) : hsN (Q * A * Q) = A.trace.re := by
  rw [fourth_root_scaled hPQ hQP hP4]
  unfold hsN
  rw [conjTranspose_mul, hP, hP4]

/-- The scaled maximally mixed part is small. -/
theorem hsN_mixed_part_le {P Q A : Matrix α α ℂ} (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP4 : P * P * (P * P) = A) (hA1 : A.trace.re = 1) {e : ℝ} (he : 0 ≤ e)
    (hA : (A - e • (1 : Matrix α α ℂ)).PosSemidef) : e ^ 2 * hsN (Q * Q) ≤ 1 := by
  have h1 : (e • (Q * Q)).PosSemidef := by
    have h := (posSemidef_conjTranspose_mul_self Q).smul he
    rwa [hQ] at h
  have h2 : (Q * A * Q).PosSemidef := by
    rw [fourth_root_scaled hPQ hQP hP4]
    have h := posSemidef_conjTranspose_mul_self P
    rwa [hP] at h
  have h3 : ((1 : ℝ) • (Q * A * Q) - e • (Q * Q)).PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same Q
    rw [hQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h
    rwa [one_smul]
  have h4 := hsN_le_of_posSemidef_sub h1 h2 zero_le_one h3
  rwa [hsN_smul, one_pow, one_mul, hsN_fourth_root_scaled hP hPQ hQP hP4, hA1] at h4

/-- **The Haar average of the scaled state** has a small norm. -/
theorem hsN_haarCE_scaled_le (hq : 2 ≤ q) (hn : 2 * (p + p') ^ 2 ≤ n) {Z : SecOp n q p p' α} (hZ : Z.PosSemidef) {D : ℝ}
    (hDc : D = (q : ℝ) ^ ((p + p') * n)) {Q : Matrix α α ℂ}
    (htr : hsN (traceOut (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q) * Z *
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q))) = 1) (hQ : Qᴴ = Q)
    (hnot : ∀ π : Equiv.Perm (Fin (p + p')), ¬ IsThrough p p' π →
      compNorm π ∅ (pT (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q) * Z *
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q))) ^ 2 ≤ D⁻¹) :
    hsN (haarCE p p' α (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q) * Z *
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q))) ≤ 2 * (p + p').factorial * D⁻¹ := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨W, hW⟩ : ∃ W : SecOp n q p p' α, W = ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q) * Z *
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q) := ⟨_, rfl⟩
  rw [← hW] at htr hnot ⊢
  have hWp : W.PosSemidef := by
    have h := hZ.conjTranspose_mul_mul_same ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q)
    rwa [conjTranspose_ref hQ, ← hW] at h
  have href : refNorm (pT W) ^ 2 = D⁻¹ := by
    have h := hsN_traceOut_eq_refNorm hq1 W
    rw [htr, ← hDc] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have hcomp : ∀ π : Equiv.Perm (Fin (p + p')), compNorm π ∅ (pT W) ^ 2 ≤ D⁻¹ := by
    intro π
    by_cases hπ : IsThrough p p' π
    · have h0 : 0 ≤ compNorm π ∅ (pT W) := hsNorm_nonneg _
      exact (pow_le_pow_left₀ h0 (compNorm_pT_le_refNorm hq1 hπ hWp) 2).trans_eq href
    · exact hnot π hπ
  have hreg := hsN_regionCE_le (n := n) hq (p + p') (α := α) Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hn) (pT W)
  rw [← haarCE_eq_regionCE_univ, ← pT_haarCE, hsN_pT, Finset.compl_univ, Finset.powerset_empty] at hreg
  refine hreg.trans ?_
  simp only [Finset.sum_singleton]
  have hs := Finset.sum_le_sum fun π (_ : π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (p + p'))))) => hcomp π
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

/-! ## The mixed state -/

/-- The bound for `Z = (1 - δ) X + δ (maximally mixed)`, scaled by the inverse fourth root of its reduced state. -/
theorem hsN_haarCE_mix_le (hq : 2 ≤ q) (hn : 2 * (p + p') ^ 2 ≤ n) {X : SecOp n q p p' α}
    (hN : ∀ (g : Matrix α α ℂ) (π : Equiv.Perm (Fin (p + p'))), gᴴ = g → ¬ IsThrough p p' π →
      compNorm π ∅ (pT (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g) * X *
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g))) = 0)
    {a b : ℝ} (hb : 0 ≤ b) {Z : SecOp n q p p' α} (hZ : Z.PosSemidef)
    (hZe : Z = a • X + (b / Fintype.card (PReg n q p p' × α)) • (1 : SecOp n q p p' α))
    {P Q : Matrix α α ℂ} (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP4 : P * P * (P * P) = traceOut Z) (hA1 : (traceOut Z).trace.re = 1)
    (hAe : (traceOut Z - (b / Fintype.card α) • (1 : Matrix α α ℂ)).PosSemidef)
    {D : ℝ} (hD : 0 < D) (hDc : D = Fintype.card (PReg n q p p')) :
    hsN (haarCE p p' α (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q) * Z *
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q))) ≤ 2 * (p + p').factorial * D⁻¹ := by
  have hDq : D = (q : ℝ) ^ ((p + p') * n) := hDc.trans (natCast_card_PReg n q p p')
  refine hsN_haarCE_scaled_le hq hn hZ hDq ?_ hQ fun π hπ => ?_
  · rw [traceOut_ref_mul_ref, hsN_fourth_root_scaled hP hPQ hQP hP4, hA1]
  have hsplit : ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q) * Z *
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q) =
      a • (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q) * X *
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q)) +
      (b / Fintype.card (PReg n q p p' × α)) • ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ (Q * Q)) := by
    rw [hZe, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_one, ref_mul_ref]
  rw [hsplit, compNorm_pT_add_of_zero π a (hN Q π hQ hπ)]
  obtain ⟨M, hM⟩ : ∃ M : SecOp n q p p' α, M = (b / Fintype.card (PReg n q p p' × α)) •
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ (Q * Q)) := ⟨_, rfl⟩
  rw [← hM]
  have h1 : compNorm π ∅ (pT M) ^ 2 ≤ hsN M := by
    have h0 : 0 ≤ compNorm π ∅ (pT M) := hsNorm_nonneg _
    exact (pow_le_pow_left₀ h0 (compNorm_pT_le (by omega) π ∅ M) 2).trans_eq (hsNorm_sq _)
  refine h1.trans ?_
  have h2 := hsN_mixed_part_le hP hQ hPQ hQP hP4 hA1 (div_nonneg hb (Nat.cast_nonneg _)) hAe
  have h3 : hsN M = D⁻¹ * ((b / Fintype.card α) ^ 2 * hsN (Q * Q)) := by
    rw [hM, hsN_smul, hsN_kron, hsN_one_eq_card, Fintype.card_prod, Nat.cast_mul, ← hDc]
    field_simp
  rw [h3]
  exact mul_le_of_le_one_right (inv_nonneg.2 hD.le) h2

/-! ## The smooth approximation -/

theorem gateCE_one (e : Edge n) : gateCE p p' α e (1 : SecOp n q p p' α) = 1 := by
  have h := gateCE_oneRef (q := q) (p := p) (p' := p') e (1 : Matrix α α ℂ)
  unfold oneRef at h
  rwa [one_kronecker_one] at h

theorem posDef_ch_of_sub (L : SiteLaw n) {Z : SecOp n q p p' α} {c : ℝ} (hc : 0 < c)
    (h : (Z - c • (1 : SecOp n q p p' α)).PosSemidef) : (L.ch q p p' α Z).PosDef := by
  refine posDef_of_sub_smul_one hc ?_
  have h1 := L.posSemidef_ch h
  rwa [map_sub, LinearMap.map_smul_of_tower, L.ch_of_fixed fun e => gateCE_one e] at h1

theorem posDef_haarCE_of_sub {Z : SecOp n q p p' α} {c : ℝ} (hc : 0 < c)
    (h : (Z - c • (1 : SecOp n q p p' α)).PosSemidef) : (haarCE p p' α Z).PosDef := by
  refine posDef_of_sub_smul_one hc ?_
  have h1 : (haarCE p p' α (Z - c • (1 : SecOp n q p p' α))).PosSemidef := by
    rw [haarCE_eq_regionCE_univ]
    exact (isCondExp_regionCE p p' α _).posSemidef _ h
  have e : haarCE p p' α (1 : SecOp n q p p' α) = 1 := by
    have h2 := haarCE_ref (n := n) (q := q) (p := p) (p' := p') (1 : Matrix α α ℂ)
    rwa [one_kronecker_one] at h2
  rwa [map_sub, LinearMap.map_smul_of_tower, e] at h1

theorem trace_haarCE_eq (Z : SecOp n q p p' α) : (haarCE p p' α Z).trace = Z.trace := by
  rw [haarCE_eq_regionCE_univ]
  exact (isCondExp_regionCE p p' α _).trace Z

/-- **The smooth approximation** from the Haar bound and the entropy. -/
theorem exists_smooth_of_bounds (hq : 2 ≤ q) (L : SiteLaw n) {Z : SecOp n q p p' α} {c : ℝ} (hc : 0 < c)
    (hZc : (Z - c • (1 : SecOp n q p p' α)).PosSemidef) (hZ1 : Z.trace.re = 1) {P0 Q0 : Matrix α α ℂ} (hP : P0ᴴ = P0)
    (hQ : Q0ᴴ = Q0) (hPQ : P0 * Q0 = 1) (hQP : Q0 * P0 = 1) (hP4 : P0 * P0 * (P0 * P0) = traceOut Z)
    (hApd : (traceOut Z).PosDef) {D : ℝ} (hD : 0 < D) (hDc : D = Fintype.card (PReg n q p p')) {C : ℝ} (hC0 : 0 < C)
    (hC : hsN (haarCE p p' α (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q0) * Z *
      ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q0))) ≤ C * D⁻¹)
    {d η Λ : ℝ} (hd : Rqc.Drel (L.ch q p p' α Z) (haarCE p p' α Z) ≤ d) (hη : 0 < η) (hη1 : η ≤ 1)
    (hΛ : 2 * (d + Real.log 2) / η ≤ Real.log (Λ / C)) (hΛ' : C < Λ) :
    ∃ (G : Matrix α α ℂ) (Y : SecOp n q p p' α), G.PosDef ∧ G.trace.re ≤ 2 ∧ Y.PosSemidef ∧
      Smooth (Λ / Fintype.card (PReg n q p p' × Unit)) G Y ∧
      ApproxDesign.traceNorm (L.ch q p p' α Z - Y) ≤ 3 * √η := by
  have : NeZero q := ⟨by omega⟩
  have hΛ0 : 0 < Λ := hC0.trans hΛ'
  have hA1 : (traceOut Z).trace.re = 1 := by rw [trace_traceOut]; exact hZ1
  obtain ⟨σ, hσ⟩ : ∃ σ : SecOp n q p p' α, σ = D⁻¹ • oneRef n q p p' (traceOut Z) := ⟨_, rfl⟩
  have hσpd : σ.PosDef := by
    rw [hσ]
    exact (PosDef.one.kronecker hApd).smul (inv_pos.2 hD)
  have hσ1 : σ.trace.re = 1 := by
    rw [hσ]
    unfold oneRef
    rw [trace_smul, trace_kronecker, trace_one, Complex.smul_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, hA1,
      mul_one, smul_eq_mul, ← hDc, inv_mul_cancel₀ hD.ne']
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √(√(D⁻¹)) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.sqrt_pos.2 (Real.sqrt_pos.2 (inv_pos.2 hD))
  have hr2 : r * r = √(D⁻¹) := hr ▸ Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hr4 : r * r * (r * r) = D⁻¹ := by rw [hr2, Real.mul_self_sqrt (inv_nonneg.2 hD.le)]
  obtain ⟨P, hPdef⟩ : ∃ P : SecOp n q p p' α,
      P = r • ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ P0) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : SecOp n q p p' α,
      Q = r⁻¹ • ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q0) := ⟨_, rfl⟩
  have hPh : Pᴴ = P := by rw [hPdef, conjTranspose_smul, star_trivial, conjTranspose_ref hP]
  have hQh : Qᴴ = Q := by rw [hQdef, conjTranspose_smul, star_trivial, conjTranspose_ref hQ]
  have hPQ1 : P * Q = 1 := by
    rw [hPdef, hQdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, ref_mul_ref, hPQ,
      one_kronecker_one]
  have hQP1 : Q * P = 1 := by
    rw [hPdef, hQdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul, ref_mul_ref, hQP,
      one_kronecker_one]
  have hP4' : P * P * (P * P) = σ := by
    have e1 : P * P = (r * r) • ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ (P0 * P0)) := by
      rw [hPdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ref_mul_ref]
    rw [e1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ref_mul_ref, hP4, hr4, hσ]
    rfl
  have hQρ : hsN (Q * haarCE p p' α Z * Q) ≤ C := by
    have hfix : haarCE p p' α (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q0) * Z *
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q0)) =
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q0) * haarCE p p' α Z *
          ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q0) := by
      have h1 := haarCE_ref (n := n) (q := q) (p := p) (p' := p') Q0
      rw [haarCE_eq_regionCE_univ] at h1 ⊢
      exact (isCondExp_regionCE p p' α _).map_mul_mul_of_fixed h1 h1 Z
    have e : Q * haarCE p p' α Z * Q = (r⁻¹ * r⁻¹) • haarCE p p' α
        (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q0) * Z *
          ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ Q0)) := by
      rw [hfix, hQdef, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have e2 : (r⁻¹ * r⁻¹) ^ 2 = D := by
      rw [sq, ← mul_inv, ← mul_inv, hr4, inv_inv]
    rw [e, hsN_smul, e2]
    refine (mul_le_mul_of_nonneg_left hC hD.le).trans_eq ?_
    rw [mul_left_comm, mul_inv_cancel₀ hD.ne', mul_one]
  have hρ1 : (L.ch q p p' α Z).trace.re = 1 := by rw [L.trace_ch]; exact hZ1
  have hρF1 : (haarCE p p' α Z).trace.re = 1 := by rw [trace_haarCE_eq]; exact hZ1
  obtain ⟨Y, hY, hYσ, hY1, hYd⟩ := exists_smoothed (posDef_ch_of_sub L hc hZc) hρ1 (posDef_haarCE_of_sub hc hZc) hρF1
    hσpd hσ1 hPh hQh hPQ1 hQP1 hP4' hd hC0 hQρ hη hη1 hΛ0 hΛ hΛ'
  have hTY := posSemidef_traceOut hY
  refine ⟨traceOut Z + traceOut Y, Y, hApd.add_posSemidef hTY, ?_, hY,
    ⟨hY, hApd.posSemidef.add hTY, ?_, ?_⟩, hYd⟩
  · rw [trace_add, Complex.add_re, trace_traceOut Y, hA1]
    linarith only [hY1]
  · have hcard : (Fintype.card (PReg n q p p' × Unit) : ℝ) = D := by
      rw [Fintype.card_prod, Fintype.card_unit, mul_one, hDc]
    have e : (Λ / D) • oneRef n q p p' (traceOut Z + traceOut Y) - Y =
        (Λ • σ - Y) + (Λ / D) • oneRef n q p p' (traceOut Y) := by
      unfold oneRef at hσ ⊢
      rw [hσ, smul_smul, ← div_eq_mul_inv, kronecker_add, smul_add]
      abel
    rw [hcard, e]
    exact hYσ.add ((PosSemidef.one.kronecker hTY).smul (div_nonneg hΛ0.le hD.le))
  · rw [add_sub_cancel_right]
    exact hApd.posSemidef

/-- **The output of a random circuit is close to a smooth operator**, if the state has no weight on the permutations that
are not through, and the output is within relative entropy `d` of the Haar output. -/
theorem exists_smooth_of_drel (hq : 2 ≤ q) {p p' : ℕ} (hn : 2 * (p + p') ^ 2 ≤ n) {α : Type} [Fintype α] [DecidableEq α]
    {X : SecOp n q p p' α} (hX : X ∈ Rqc.stateSet (PReg n q p p' × α))
    (hN : ∀ (g : Matrix α α ℂ) (π : Equiv.Perm (Fin (p + p'))), gᴴ = g → ¬ IsThrough p p' π →
      compNorm π ∅ (pT (((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g) * X *
        ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g))) = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (L : SiteLaw n) {d η Λ : ℝ}
    (hd : Rqc.Drel (L.ch q p p' α (Rqc.mixId δ X)) (haarCE p p' α (Rqc.mixId δ X)) ≤ d) (hη : 0 < η) (hη1 : η ≤ 1)
    (hΛ : 2 * (d + Real.log 2) / η ≤ Real.log (Λ / (16 * (p + p').factorial))) (hΛ' : 16 * (p + p').factorial < Λ) :
    ∃ (G : Matrix α α ℂ) (Y : SecOp n q p p' α), G.PosDef ∧ G.trace.re ≤ 2 ∧ Y.PosSemidef ∧
      Smooth (Λ / Fintype.card (PReg n q p p' × Unit)) G Y ∧
      ApproxDesign.traceNorm (L.ch q p p' α (Rqc.mixId δ X) - Y) ≤ 3 * √η := by
  have : NeZero q := ⟨by omega⟩
  have hD : (0 : ℝ) < Fintype.card (PReg n q p p') := Nat.cast_pos.2 Fintype.card_pos
  have hcard : 0 < Fintype.card (PReg n q p p' × α) := Rqc.card_pos_of_re_trace hX.2
  have hα : (0 : ℝ) < Fintype.card α := by
    rw [Fintype.card_prod] at hcard
    exact Nat.cast_pos.2 (Nat.pos_of_mul_pos_left hcard)
  obtain ⟨Z, hZ⟩ : ∃ Z : SecOp n q p p' α, Z = Rqc.mixId δ X := ⟨_, rfl⟩
  have hZp : Z.PosSemidef := hZ ▸ (Rqc.mixId_mem_stateSet hX hδ hδ1).1
  have hZ1 : Z.trace.re = 1 := hZ ▸ (Rqc.mixId_mem_stateSet hX hδ hδ1).2
  have hZe : Z = (1 - δ) • X + (δ / Fintype.card (PReg n q p p' × α)) • (1 : SecOp n q p p' α) := hZ
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.2 hδ1
  have hZc : (Z - (δ / Fintype.card (PReg n q p p' × α)) • (1 : SecOp n q p p' α)).PosSemidef := by
    rw [hZe, add_sub_cancel_right]
    exact hX.1.smul h1δ
  have hAe : (traceOut Z - (δ / Fintype.card α) • (1 : Matrix α α ℂ)).PosSemidef := by
    have e : traceOut Z = (1 - δ) • traceOut X + (δ / Fintype.card α) • (1 : Matrix α α ℂ) := by
      have e3 : δ / (Fintype.card (PReg n q p p' × α) : ℝ) * Fintype.card (PReg n q p p') = δ / Fintype.card α := by
        rw [Fintype.card_prod, Nat.cast_mul]
        field_simp
      show traceOutL _ α Z = (1 - δ) • traceOutL _ α X + _
      rw [hZe, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
      show _ + (δ / (Fintype.card (PReg n q p p' × α) : ℝ)) • traceOut (1 : SecOp n q p p' α) = _
      rw [traceOut_one_eq, smul_smul, e3]
    rw [e, add_sub_cancel_right]
    exact (posSemidef_traceOut hX.1).smul h1δ
  have hApd : (traceOut Z).PosDef := posDef_of_sub_smul_one (div_pos hδ hα) hAe
  have hA1 : (traceOut Z).trace.re = 1 := by rw [trace_traceOut]; exact hZ1
  obtain ⟨P0, Q0, hP, hQ, hPQ, hQP, hP4, -⟩ := Rqc.exists_fourth_root hApd
  have hC := hsN_haarCE_mix_le hq hn hN hδ.le hZp hZe hP hQ hPQ hQP hP4 hA1 hAe hD rfl
  have hfac : (0 : ℝ) < (p + p').factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hC16 := hC.trans (mul_le_mul_of_nonneg_right (by linarith only [hfac] :
    2 * ((p + p').factorial : ℝ) ≤ 16 * (p + p').factorial) (inv_nonneg.2 hD.le))
  rw [← hZ] at hd ⊢
  exact exists_smooth_of_bounds hq L (div_pos hδ (Nat.cast_pos.2 hcard)) hZc hZ1 hP hQ hPQ hQP hP4 hApd hD rfl
    (by linarith only [hfac]) hC16 hd hη hη1 hΛ hΛ'

/-! ## The hypothesis on the state -/

/-- `0`-typical states have no weight on the permutations that are not through. -/
theorem notThrough_of_typ (hq : 1 ≤ q) {r r' : ℕ} {X : SecOp n q (r+1) (r'+1) α} (hT : Typ 0 X) :
    ∀ (g : Matrix α α ℂ) (π : Equiv.Perm (Fin (r + 1 + (r' + 1)))), gᴴ = g → ¬ IsThrough (r + 1) (r' + 1) π →
      compNorm π ∅ (pT (((1 : Matrix (PReg n q (r+1) (r'+1)) (PReg n q (r+1) (r'+1)) ℂ) ⊗ₖ g) * X *
        ((1 : Matrix (PReg n q (r+1) (r'+1)) (PReg n q (r+1) (r'+1)) ℂ) ⊗ₖ g))) = 0 :=
  fun g _ _ hπ => compNorm_pT_eq_zero hq ((hT.ref_mul hq g).mul_right _) hπ (by simp)

/-- With forward copies only every permutation is through. -/
theorem notThrough_of_fwd {X : SecOp n q p 0 α} :
    ∀ (g : Matrix α α ℂ) (π : Equiv.Perm (Fin (p + 0))), gᴴ = g → ¬ IsThrough p 0 π →
      compNorm π ∅ (pT (((1 : Matrix (PReg n q p 0) (PReg n q p 0) ℂ) ⊗ₖ g) * X *
        ((1 : Matrix (PReg n q p 0) (PReg n q p 0) ℂ) ⊗ₖ g))) = 0 :=
  fun _ π _ hπ => absurd (fun c => (π (Fin.castAdd 0 c)).isLt) hπ

end StrongKDesign.UnifAdd

end

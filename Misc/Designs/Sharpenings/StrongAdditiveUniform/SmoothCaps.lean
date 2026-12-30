import Misc.Designs.Sharpenings.MatchingStrongAdditive.Rounds
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Circuit

/-!
# The Bell pairs of a smooth operator

A smooth operator `0 ≤ Y ≤ (Λ/D) (1 ⊗ G)` has an exponentially small weight on the states with a maximally entangled pair of a
forward and a conjugate copy on almost all sites, since the projection onto these states has a small trace. So the permutations
that connect a forward with a conjugate copy contribute nothing, without any truncation.

## Main results

* `Smooth.hsN_le`: the squared Hilbert-Schmidt norm is at most `Λ` times the one of the reference operator;
* `Smooth.compNorm_notThrough_le`: the components for the permutations that are not through.

`Circuit.SmallComps` is the property of a circuit that the light cones and this file give together: after `s` steps the components
of a smooth operator on `1 ≤ w ≤ J` sites are at most `z ^ w`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd SweepColour RoundsAux

section General

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

omit [DecidableEq ι] [DecidableEq α] in
theorem hsN_kron (A : Matrix ι ι ℂ) (B : Matrix α α ℂ) : hsN (A ⊗ₖ B) = hsN A * hsN B := by
  have h : ∀ {κ : Type} [Fintype κ] (X : Matrix κ κ ℂ), hsN X = ∑ b, ∑ a, ‖X a b‖ ^ 2 := fun X => hsN_eq_sum X
  rw [h, h, h, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [kroneckerMap_apply, norm_mul, mul_pow]

omit [DecidableEq α] in
theorem trace_mul_one_kron (Y : Matrix (ι × α) (ι × α) ℂ) (G : Matrix α α ℂ) :
    (Y * ((1 : Matrix ι ι ℂ) ⊗ₖ G)).trace = (traceOut Y * G).trace := by
  have h1 : ∀ x a, (Y * ((1 : Matrix ι ι ℂ) ⊗ₖ G)) (x, a) (x, a) = ∑ b, Y (x, a) (x, b) * G b a := by
    intro x a
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine (Finset.sum_eq_single x (fun y _ hy => Finset.sum_eq_zero fun b _ => ?_) fun h => absurd (Finset.mem_univ x) h).trans
      (Finset.sum_congr rfl fun b _ => ?_)
    · rw [kroneckerMap_apply, Matrix.one_apply_ne hy, zero_mul, mul_zero]
    · rw [kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  have h2 : ∀ a, (traceOut Y * G) a a = ∑ x, ∑ b, Y (x, a) (x, b) * G b a := by
    intro a
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    show (∑ x, Y (x, a) (x, b)) * G b a = _
    rw [Finset.sum_mul]
  show ∑ v : ι × α, (Y * ((1 : Matrix ι ι ℂ) ⊗ₖ G)) v v = ∑ a, (traceOut Y * G) a a
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (Finset.sum_congr rfl fun x _ => h1 x a).trans (h2 a).symm

/-- Cauchy-Schwarz for the block of a positive operator. -/
theorem hsN_mul_le_of_proj {Y L : Matrix ι ι ℂ} (hY : Y.PosSemidef) (hL : Lᴴ = L) :
    hsN (L * Y) ≤ hsNorm Y * hsNorm (L * Y * L) := by
  obtain ⟨m, hm⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hY
  have e1 : hsN (L * Y) = ((m * mᴴ)ᴴ * (m * (L * L) * mᴴ)).trace.re := by
    show ((L * Y)ᴴ * (L * Y)).trace.re = _
    rw [hm, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hL,
      show mᴴ * m * L * (L * (mᴴ * m)) = mᴴ * (m * (L * L) * mᴴ * m) by simp only [Matrix.mul_assoc], trace_mul_comm,
      show m * (L * L) * mᴴ * m * mᴴ = m * (L * L) * mᴴ * (m * mᴴ) by simp only [Matrix.mul_assoc], trace_mul_comm]
  have e2 : hsN (m * mᴴ) = hsN Y := by
    show ((m * mᴴ)ᴴ * (m * mᴴ)).trace.re = (Yᴴ * Y).trace.re
    rw [hm, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      show m * mᴴ * (m * mᴴ) = m * (mᴴ * m * mᴴ) by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e3 : hsN (m * (L * L) * mᴴ) = hsN (L * Y * L) := by
    show ((m * (L * L) * mᴴ)ᴴ * (m * (L * L) * mᴴ)).trace.re = ((L * Y * L)ᴴ * (L * Y * L)).trace.re
    rw [hm]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hL]
    rw [show m * (L * L * mᴴ) * (m * (L * L) * mᴴ) = m * L * (L * mᴴ * m * L * L * mᴴ) by simp only [Matrix.mul_assoc],
      trace_mul_comm,
      show L * (mᴴ * m * L) * (L * (mᴴ * m) * L) = L * mᴴ * m * L * L * mᴴ * (m * L) by simp only [Matrix.mul_assoc]]
  rw [e1]
  refine (le_abs_self _).trans ((abs_re_trace_le _ _).trans (le_of_eq ?_))
  unfold hsNorm
  rw [e2, e3]

end General

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **The squared norm of a smooth operator.** -/
theorem Smooth.hsN_le {p p' : ℕ} {c : ℝ} (hc : 0 ≤ c) {G : Matrix α α ℂ} {Y : SecOp n q p p' α} (h : Smooth c G Y) :
    hsN Y ≤ c * hsN G := by
  have h1 := Rqc.re_trace_mul_nonneg h.pos h.le
  have h2 := Rqc.re_trace_mul_nonneg h.traceOut_le h.ref_pos
  rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul] at h1
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at h2
  have h3 : (Y * oneRef n q p p' G).trace = (traceOut Y * G).trace := trace_mul_one_kron Y G
  have h4 : hsN Y = (Y * Y).trace.re := by
    show (Yᴴ * Y).trace.re = _
    rw [h.pos.1.eq]
  have h5 : hsN G = (G * G).trace.re := by
    show (Gᴴ * G).trace.re = _
    rw [h.ref_pos.1.eq]
  rw [h3] at h1
  have h6 := mul_le_mul_of_nonneg_left (sub_nonneg.1 h2) hc
  rw [h4, h5]
  linarith only [h1, h6]

/-- The trace of the projection onto a maximally entangled pair on `V`. -/
theorem hsN_latPair_unit (hq : 1 ≤ q) (V : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    hsN (latPair (q := q) Unit V i j) * ((q : ℝ) ^ V.card) ^ 2 = Fintype.card (PReg n q (r + 1) (r' + 1) × Unit) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : hsN (latPair (q := q) Unit V i j) = (latPair (q := q) Unit V i j).trace.re := by
    show ((latPair (q := q) Unit V i j)ᴴ * latPair (q := q) Unit V i j).trace.re = _
    rw [conjTranspose_latPair, latPair_mul_self Unit hq]
  have h2 : (latPair (q := q) Unit V i j).trace =
      ((((q : ℝ) ^ (n - V.card)) ^ 2 * Fintype.card (PReg n q r r' × Unit) : ℝ) : ℂ) := by
    unfold latPair
    rw [Rqc.trace_submatrix_equiv, trace_kronecker, trace_regionEpr hq, trace_one]
    push_cast
    rfl
  have h3 : Fintype.card (PReg n q (r + 1) (r' + 1) × Unit) = (q ^ n * q ^ n) * Fintype.card (PReg n q r r' × Unit) := by
    rw [Fintype.card_congr (pairSplit (n := n) (q := q) Unit i j), Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have h4 : (q : ℝ) ^ (n - V.card) * (q : ℝ) ^ V.card = (q : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (card_finset_fin_le V)]
  rw [h1, h2, Complex.ofReal_re, h3]
  push_cast
  rw [← h4]
  ring

/-- The weight of a maximally entangled pair on `V`. -/
theorem Smooth.hsN_latPair_le (hq : 1 ≤ q) {c : ℝ} (hc : 0 ≤ c) {G : Matrix α α ℂ} {Y : SecOp n q (r + 1) (r' + 1) α}
    (h : Smooth c G Y) (V : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    hsN (latPair α V i j * Y * latPair α V i j) ≤ c ^ 2 * (hsN (latPair (q := q) Unit V i j) * hsN G) := by
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ,
      L₀ = Matrix.of fun x x' => latPair Unit V i j (x, ()) (x', ()) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : SecOp n q (r + 1) (r' + 1) α, L = latPair α V i j := ⟨_, rfl⟩
  have e0 : L = L₀ ⊗ₖ (1 : Matrix α α ℂ) := by
    rw [hL, hL₀]
    exact latPair_eq_kron_unit V i j
  have hLh : Lᴴ = L := by
    rw [hL]
    exact conjTranspose_latPair α V i j
  have hLL : L * L = L := by
    rw [hL]
    exact latPair_mul_self α hq V i j
  have e1 : L * oneRef n q (r + 1) (r' + 1) G * L = L₀ ⊗ₖ G := by
    have c1 : L * oneRef n q (r + 1) (r' + 1) G = L₀ ⊗ₖ G := by
      rw [e0]
      unfold oneRef
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have c2 : oneRef n q (r + 1) (r' + 1) G * L = L₀ ⊗ₖ G := by
      rw [e0]
      unfold oneRef
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [Matrix.mul_assoc, c2, ← c1, ← Matrix.mul_assoc, hLL]
  have e2 : hsN (latPair (q := q) Unit V i j) = hsN L₀ := by
    have h1 : hsN (1 : Matrix Unit Unit ℂ) = 1 := by simp [hsN]
    have h2 := hsN_kron L₀ (1 : Matrix Unit Unit ℂ)
    rw [h1, mul_one, hL₀, ← latPair_eq_kron_unit V i j] at h2
    rw [h2, hL₀]
  have hO : (oneRef n q (r + 1) (r' + 1) G).PosSemidef := Matrix.PosSemidef.one.kronecker h.ref_pos
  have h1 := h.pos.mul_mul_conjTranspose_same L
  have h2 := hO.mul_mul_conjTranspose_same L
  have h3 := h.le.mul_mul_conjTranspose_same L
  rw [hLh] at h1 h2 h3
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at h3
  have h4 := hsN_le_of_posSemidef_sub h1 h2 hc h3
  rw [e1, hsN_kron, ← e2] at h4
  rw [← hL]
  exact h4

/-- A component is at most the whole operator. -/
theorem compNorm_pT_le (hq : 1 ≤ q) {p p' : ℕ} (π : Equiv.Perm (Fin (p + p'))) (B : Finset (Fin n)) (Y : SecOp n q p p' α) :
    compNorm π B (pT Y) ≤ hsNorm Y := by
  have h1 : hsN (permR n q α π * pT Y) = hsN Y := by
    rw [← hsN_pT Y]
    show ((permR n q α π * pT Y)ᴴ * (permR n q α π * pT Y)).trace.re = ((pT Y)ᴴ * pT Y).trace.re
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (permR n q α π) (pT Y), permR_conjTranspose_mul_self,
      Matrix.one_mul]
  have h2 := hsN_depol_eq_sum_siteComp hq ∅ (permR n q α π * pT Y)
  have h3 : depol ∅ (permR n q α π * pT Y) = permR n q α π * pT Y := by
    have h : (Finset.univ : Finset (Fin (p + p'))) ×ˢ (∅ : Finset (Fin n)) = ∅ := Finset.product_empty _
    show depolC ((Finset.univ : Finset (Fin (p + p'))) ×ˢ (∅ : Finset (Fin n))) (permR n q α π * pT Y) = _
    rw [h]
    exact depolC_empty hq _
  rw [h3, h1] at h2
  refine Real.sqrt_le_sqrt ?_
  rw [h2]
  exact Finset.single_le_sum (f := fun B => hsN (siteComp B (permR n q α π * pT Y))) (fun _ _ => hsN_nonneg _)
    (Finset.mem_powerset.2 fun v _ => Finset.mem_compl.2 (Finset.notMem_empty v))

/-- **Permutations that are not through** see only the pair weights, and these are small for a smooth operator. -/
theorem Smooth.compNorm_notThrough_le (hq : 1 ≤ q) {Λ : ℝ} (hΛ : 1 ≤ Λ) {G : Matrix α α ℂ} {Y : SecOp n q (r + 1) (r' + 1) α}
    (h : Smooth (Λ / Fintype.card (PReg n q (r + 1) (r' + 1) × Unit)) G Y) {π : Equiv.Perm (Fin (r + 1 + (r' + 1)))}
    (hπ : ¬ IsThrough (r + 1) (r' + 1) π) (B : Finset (Fin n)) :
    compNorm π B (pT Y) ^ 2 ≤
      4 * (Λ ^ 2 * ((q : ℝ) ^ (n - B.card))⁻¹ * (hsN G / Fintype.card (PReg n q (r + 1) (r' + 1) × Unit))) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Fintype.card (PReg n q (r + 1) (r' + 1) × Unit) := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    exact Nat.cast_pos.2 Fintype.card_pos
  rw [← hD] at h ⊢
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hπ' : ¬ ∀ c : Fin (r + 1), (π (Fin.castAdd (r' + 1) c)).val < r + 1 := hπ
  obtain ⟨c, hc⟩ := not_forall.1 hπ'
  have hlt := (π (Fin.castAdd (r' + 1) c)).isLt
  obtain ⟨j, hcj⟩ : ∃ j : Fin (r' + 1), π (Fin.castAdd (r' + 1) c) = Fin.natAdd (r + 1) j := by
    refine ⟨⟨(π (Fin.castAdd (r' + 1) c)).val - (r + 1), by omega⟩, Fin.ext ?_⟩
    show (π (Fin.castAdd (r' + 1) c)).val = r + 1 + ((π (Fin.castAdd (r' + 1) c)).val - (r + 1))
    omega
  obtain ⟨L, hL⟩ : ∃ L : SecOp n q (r + 1) (r' + 1) α, L = latPair α Bᶜ c j := ⟨_, rfl⟩
  have hLh : Lᴴ = L := by
    rw [hL]
    exact conjTranspose_latPair α _ c j
  have hLL : L * L = L := by
    rw [hL]
    exact latPair_mul_self α hq _ c j
  -- the part without the pair has no component
  have h0 : compNorm π B (pT ((1 - L) * Y)) = 0 := by
    have h1 : L * ((1 - L) * Y) = 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hLL, sub_self, Matrix.zero_mul]
    rw [hL] at h1
    have h2 := depol_permR_pT_eq_zero hq hcj h1
    rw [← hL] at h2
    have h3 : siteComp B (permR n q α π * pT ((1 - L) * Y)) = 0 := by
      rw [siteComp_apply]
      refine Finset.sum_eq_zero fun S _ => ?_
      rw [Finset.union_comm, ← depol_depol hq, h2, map_zero, smul_zero]
    unfold compNorm
    rw [h3]
    simp [hsNorm, hsN]
  have h4 : compNorm π B (pT Y) ≤ hsNorm (L * Y) := by
    have e : Y = L * Y - (-((1 - L) * Y)) := by
      rw [sub_neg_eq_add, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    have e2 : compNorm π B (pT (-((1 - L) * Y))) = compNorm π B (pT ((1 - L) * Y)) := by
      unfold compNorm hsNorm
      rw [map_neg, Matrix.mul_neg, map_neg, hsN_neg]
    have h5 := compNorm_sub_le π B (pT (L * Y)) (pT (-((1 - L) * Y)))
    rw [← map_sub, ← e, e2, h0, add_zero] at h5
    exact h5.trans (compNorm_pT_le hq π B _)
  -- the weight of the pair
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = hsN G / D := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact div_nonneg (hsN_nonneg G) hD0.le
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ((q : ℝ) ^ (n - B.card))⁻¹ := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    positivity
  have hwq : w * (q : ℝ) ^ (n - B.card) = 1 := by
    rw [hw]
    exact inv_mul_cancel₀ (by positivity)
  have hV : (Bᶜ).card = n - B.card := by rw [Finset.card_compl, Fintype.card_fin]
  have h6 : hsN Y ≤ Λ * N := by
    refine (h.hsN_le (div_nonneg hΛ0.le hD0.le)).trans (le_of_eq ?_)
    rw [hN]
    ring
  have h7 : hsN (L * Y * L) ≤ (Λ * w) ^ 2 * N := by
    have h8 := h.hsN_latPair_le hq (div_nonneg hΛ0.le hD0.le) Bᶜ c j
    have h9 := hsN_latPair_unit (q := q) hq Bᶜ c j
    rw [← hD, hV] at h9
    have h10 : hsN (latPair (q := q) Unit Bᶜ c j) = D * w ^ 2 := by
      rw [← h9]
      calc hsN (latPair (q := q) Unit Bᶜ c j) = hsN (latPair (q := q) Unit Bᶜ c j) * (w * (q : ℝ) ^ (n - B.card)) ^ 2 := by
            rw [hwq, one_pow, mul_one]
        _ = _ := by ring
    rw [← hL, h10] at h8
    refine h8.trans (le_of_eq ?_)
    rw [hN]
    field_simp
  have h8 : hsN (L * Y) ≤ Λ ^ 2 * w * N := by
    refine (hsN_mul_le_of_proj h.pos hLh).trans ?_
    unfold hsNorm
    rw [← Real.sqrt_mul (hsN_nonneg Y)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    refine (mul_le_mul h6 h7 (hsN_nonneg _) (mul_nonneg hΛ0.le hN0)).trans ?_
    have h11 : 0 ≤ (Λ - 1) * (Λ ^ 3 * w ^ 2 * N ^ 2) := mul_nonneg (by linarith only [hΛ]) (by positivity)
    linarith only [h11, show (Λ ^ 2 * w * N) ^ 2 - Λ * N * ((Λ * w) ^ 2 * N) = (Λ - 1) * (Λ ^ 3 * w ^ 2 * N ^ 2) by ring]
  have h9 : compNorm π B (pT Y) ^ 2 ≤ hsN (L * Y) := by
    rw [← hsNorm_sq (L * Y)]
    exact pow_le_pow_left₀ (compNorm_nonneg π B _) h4 2
  rw [← hN, ← hw]
  have h10 : 0 ≤ Λ ^ 2 * w * N := by positivity
  linarith only [h9, h8, h10]

/-- **Small components after `s` steps**, for every smooth operator and every permutation of the copies. -/
def Circuit.SmallComps (𝒞 : Circuit n) (q p p' s J : ℕ) (z Λ : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (G : Matrix α α ℂ) (Y : SecOp n q p p' α),
    Smooth (Λ / Fintype.card (PReg n q p p' × Unit)) G Y → ∀ (π : Equiv.Perm (Fin (p + p'))) (B : Finset (Fin n)), B.card ≤ J →
      compNorm π B (pT (𝒞.run q p p' α s Y)) ≤ (if B.card = 0 then 2 else z ^ B.card) * refNorm (pT (mixRef n q p p' G))

end StrongKDesign.UnifAdd

end

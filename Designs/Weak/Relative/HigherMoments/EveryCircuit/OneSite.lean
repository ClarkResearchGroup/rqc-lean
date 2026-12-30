import Designs.Weak.Relative.HigherMoments.EveryCircuit.OperatorPowers
import Designs.Weak.Relative.HigherMoments.OneCopy.AveragedBlock

/-!
# A part of an averaged block sees what the whole block sees

Let `O` and `R` be disjoint averaged blocks and `S` a nonempty part of `O`, for example one site. The Casimir operator
of `S ∪ R`, between two copies of the averages over `O` and `R`, is that of `O ∪ R` times a number in `[1/2, 1]`. So a
comparison of a large averaged block with `R` may be replaced by a comparison of one of its sites with `R`, and back,
at the price of a constant that depends on the local dimension `q` only.

## Main definitions and results

* `blockAvg q t α A`: the average over the unitaries on `A`, as an operator on the Hilbert space of operators.
* **`blockAvg_mul_regionV_mul`** (Lemma 1, an identity).
* **`exists_site_shiftRpow_le`**: the consequence for powers of both signs.
* **`exists_forget_le`** (Lemma 2, forgetting): `(L + V_(O ∪ R))^r p ≤ C (L + V_(S ∪ R))^r p'` for both signs of `r`,
  where `p` averages over `O` and `R`, and `p'` over `O \ S`, `S` and `R`.
* **`exists_start_le`**: a comparison of parts `S ⊆ B`, `S' ⊆ B'` of two averaged blocks may be used after the averages
  are weakened to `B \ S`, `S`, `B' \ S'`, `S'`. This puts both ends of a comparison on single sites.
* `exists_moment_le`: `ln (L + V_(S ∪ R)) - ln (L + V_(O ∪ R))` has bounded exponential moments of both signs.
* `site_shiftRpow_le`, `forget_shiftRpow_le`, `start_shiftRpow_le`, `moment_shiftRpow_le`: the last four statements with
  the explicit constants `blockConst q = exp (4 (9 + 86 q⁶))` (`OneCopy/AveragedBlock.lean`) and, for the start,
  `blockConst q ^ 4`.

**Proof ideas.** *Lemma 1.* For `Y` fixed by both averages, `(h, k) ↦ ⟨Y, pairB h k Y⟩` is an invariant bilinear form on
matrices on `O`, so it is `a tr h tr k + b tr (h k)` (`exists_bilin_eq_trace`). The Casimir operators of `R`, `S ∪ R`
and `O ∪ R` are values of it (`casOn_refl_eq_pairB`, `casOn_blockHat`, `cas_eq_sum_pairB`), and `V_R Y = 0` gives
`b = - a q^|O|`. *Powers.* For `r ≥ 0` concavity (`Rqc.conj_shiftRpow_le_of_conj_le`), for `r < 0` the bound for an
averaged block (`averaged_block_le`) and `Rqc.conj_shiftRpow_le_of_le`; together `OneSite.conj_shiftRpow_le_of_both`.
*Lemma 2* is `Rqc.shiftRpow_mul_proj_le`. *Start.* Lemma 1 for powers twice, for `O = B` and for `O = B'`, bounds the
left side by `(L + V_(B ∪ B'))^r`; then Lemma 2 twice.
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsCLM vecE splitReg shiftRpow SiteReg)

/-! ## Order and projections

These lemmas are about operators on any Hilbert space. The Hilbert space of operators is a large type, on which the
order lemmas are slow to elaborate. -/

namespace OneSite

section Order

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {P S T E E' F : H →L[ℂ] H}

/-- A self-adjoint operator may be put on both sides of an inequality. -/
theorem conj_le_smul_conj (hP : IsSelfAdjoint P) {c : ℝ} (h : S ≤ c • T) : P * S * P ≤ c • (P * T * P) := by
  have h1 := hP.conjugate_le_conjugate h
  rwa [mul_smul_comm, smul_mul_assoc] at h1

/-- The product of two commuting projections is a projection. -/
theorem isStarProjection_mul_of_commute (hE : IsStarProjection E) (hF : IsStarProjection F) (h : Commute E F) :
    IsStarProjection (E * F) where
  isIdempotentElem := by
    change E * F * (E * F) = E * F
    rw [mul_assoc, ← mul_assoc F E F, ← h.eq, mul_assoc E F F, hF.isIdempotentElem.eq, ← mul_assoc,
      hE.isIdempotentElem.eq]
  isSelfAdjoint := (hE.isSelfAdjoint.commute_iff hF.isSelfAdjoint).1 h

/-- A nonnegative operator that commutes with a projection stays nonnegative after a product with it. -/
theorem mul_proj_nonneg (hE : IsStarProjection E) (hT : 0 ≤ T) (h : Commute E T) : 0 ≤ T * E := by
  have h1 := hE.isSelfAdjoint.conjugate_le_conjugate hT
  rwa [mul_zero, zero_mul, h.eq, mul_assoc, hE.isIdempotentElem.eq] at h1

/-- Powers of `L + A` are nonnegative. -/
theorem shiftRpow_nonneg {A : H →L[ℂ] H} {L : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A) (r : ℝ) : 0 ≤ shiftRpow L A r :=
  cfc_nonneg fun _ hz => Real.rpow_nonneg (add_nonneg hL (spectrum_nonneg_of_nonneg hA hz)) _

/-- A larger constant in front of a nonnegative operator. -/
theorem le_smul_of_le (hT : 0 ≤ T) {c d : ℝ} (hcd : c ≤ d) (h : S ≤ c • T) : S ≤ d • T :=
  h.trans (smul_le_smul_of_nonneg_right hcd hT)

/-- A bound between two copies of `E` is a bound between two copies of `E F`, for a projection `F` that commutes with
`E`. -/
theorem conj_mul_le (hF : IsSelfAdjoint F) (hEF : Commute E F) {c : ℝ} (h : E * S * E ≤ c • (E * T * E)) :
    E * F * S * (E * F) ≤ c • (E * F * T * (E * F)) := by
  have h1 := conj_le_smul_conj hF h
  have h2 : ∀ X : H →L[ℂ] H, F * (E * X * E) * F = E * F * X * (E * F) := fun X => by
    rw [hEF.eq]
    simp only [mul_assoc]
    rw [← hEF.eq]
  rwa [h2, h2] at h1

/-- A bound between two copies of `E F` is weakened to a bound between two copies of `E E'`, if `E'` absorbs `F`. -/
theorem conj_absorb_le (hE' : IsSelfAdjoint E') (hEE' : Commute E E') (h1 : E' * F = E') (h2 : F * E' = E')
    (hF : IsStarProjection (E * F)) (hT : Commute T (E * F)) {c : ℝ} (h : E * F * S * (E * F) ≤ c • (T * (E * F))) :
    E * E' * S * (E * E') ≤ c • (E * E' * T * (E * E')) := by
  have h3 : T * (E * F) = E * F * T * (E * F) := by
    rw [← hT.eq, mul_assoc, hF.isIdempotentElem.eq]
  rw [h3] at h
  have h4 := conj_le_smul_conj hE' h
  have h5 : ∀ X : H →L[ℂ] H, E' * (E * F * X * (E * F)) * E' = E * E' * X * (E * E') := fun X => by
    have e1 : E' * (E * F) = E * E' := by rw [← mul_assoc, ← hEE'.eq, mul_assoc, h1]
    have e2 : E * F * E' = E * E' := by rw [mul_assoc, h2]
    calc E' * (E * F * X * (E * F)) * E' = E' * (E * F) * X * (E * F * E') := by simp only [mul_assoc]
      _ = _ := by rw [e1, e2]
  rwa [h5, h5] at h4

/-- A bound is multiplied by one more projection `D` that commutes with everything. -/
theorem mul_proj_le {D X X' G G' : H →L[ℂ] H} (hD : IsStarProjection D) (hX : Commute D X) (hX' : Commute D X')
    (hG : Commute D G) (hG' : Commute D G') (hE : Commute D E) (hGE : Commute G E) (hGE' : Commute G' E) {c : ℝ}
    (h : X * (G * E) ≤ c • (X' * (G' * E))) : X * (D * E * G) ≤ c • (X' * (D * E * G')) := by
  have h1 := conj_le_smul_conj hD.isSelfAdjoint h
  have h2 : ∀ {Z K : H →L[ℂ] H}, Commute D Z → Commute D K → Commute K E → D * (Z * (K * E)) * D = Z * (D * E * K) :=
    fun {Z K} hZ hK hKE => by
      calc D * (Z * (K * E)) * D = D * Z * (K * E * D) := by simp only [mul_assoc]
        _ = Z * D * (D * (K * E)) := by rw [hZ.eq, (hK.mul_right hE).eq]
        _ = Z * (D * D * (K * E)) := by simp only [mul_assoc]
        _ = Z * (D * E * K) := by rw [hD.isIdempotentElem.eq, hKE.eq, mul_assoc]
  rwa [h2 hX hG hGE, h2 hX' hG' hGE'] at h1

/-- Four bounds in a row. -/
theorem le_smul_pow_four {T₁ T₂ T₃ T₄ : H →L[ℂ] H} {c : ℝ} (hc : 0 ≤ c) (h1 : S ≤ c • T₁) (h2 : T₁ ≤ c • T₂)
    (h3 : T₂ ≤ c • T₃) (h4 : T₃ ≤ c • T₄) : S ≤ c ^ 4 • T₄ := by
  have h5 := h3.trans (smul_le_smul_of_nonneg_left h4 hc)
  have h6 := h2.trans (smul_le_smul_of_nonneg_left h5 hc)
  have h7 := h1.trans (smul_le_smul_of_nonneg_left h6 hc)
  rw [smul_smul, smul_smul, smul_smul] at h7
  have h8 : c * c * c * c = c ^ 4 := by ring
  rwa [h8] at h7

omit [CompleteSpace H] in
/-- The product of two operators that commute with `T` commutes with `T`. -/
theorem commute_mul_of_commute (h1 : Commute T E) (h2 : Commute T F) : Commute (E * F) T := (h1.mul_right h2).symm

omit [CompleteSpace H] in
/-- If the product `D S` is absorbed by `E`, then `D S F` is absorbed by `E F`. -/
theorem mul_mul_parts {D : H →L[ℂ] H} (hF : F * F = F) (h : Commute (D * S) F) (h1 : E * (D * S) = E) :
    E * F * (D * S * F) = E * F := by
  rw [h.eq, ← mul_assoc, mul_assoc E, hF, mul_assoc, ← h.eq, ← mul_assoc, h1]

/-- An identity between two copies of a projection, from its matrix elements. -/
theorem conj_eq_smul_of_inner {A B : H →L[ℂ] H} (hE : IsStarProjection E) (hEB : Commute E B) {c : ℝ}
    (h : ∀ z x, ⟪E z, A (E x)⟫_ℂ = (c : ℂ) * ⟪E z, B (E x)⟫_ℂ) : E * A * E = c • (B * E) := by
  have hsym : ∀ x y, ⟪x, E y⟫_ℂ = ⟪E x, y⟫_ℂ := fun x y => (hE.isSelfAdjoint.isSymmetric x y).symm
  have h1 : B * E = E * (B * E) := by
    rw [← mul_assoc, hEB.eq, mul_assoc, hE.isIdempotentElem.eq]
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun z => ?_
  rw [h1]
  change ⟪z, E (A (E x))⟫_ℂ = ⟪z, (c : ℂ) • E (B (E x))⟫_ℂ
  rw [inner_smul_right, hsym, hsym, h]

variable {A B : H →L[ℂ] H} {L C r : ℝ}

/-- A comparison of powers as a bound for the power of the quotient. -/
theorem conj_quotient_le (hL : 0 < L) (hB : 0 ≤ B) (hAB : Commute A B) (hEB : Commute E B)
    (h : E * shiftRpow L A r * E ≤ C • (shiftRpow L B r * E)) :
    E * (shiftRpow L A r * shiftRpow L B (-r)) * E ≤ C • E := by
  obtain ⟨W, hW⟩ : ∃ W, W = shiftRpow L B (-r / 2) := ⟨_, rfl⟩
  have hWs : IsSelfAdjoint W := by
    rw [hW]
    exact Rqc.isSelfAdjoint_shiftRpow _ _
  have hWE : Commute E W := by
    rw [hW]
    exact Rqc.commute_shiftRpow hEB _
  have hAW : Commute (shiftRpow L A r) W := by
    rw [hW]
    exact Rqc.commute_shiftRpow_shiftRpow hAB _ _
  have hWW : W * W = shiftRpow L B (-r) := by
    rw [hW, ← Rqc.shiftRpow_add hL hB, add_halves]
  have hWY : W * W * shiftRpow L B r = 1 := by
    rw [hWW, ← Rqc.shiftRpow_add hL hB, neg_add_cancel, Rqc.shiftRpow_zero hB]
  have hYW : Commute (shiftRpow L B r) W := by
    rw [hW]
    exact Rqc.commute_shiftRpow_shiftRpow (Commute.refl _) _ _
  have h2 := conj_le_smul_conj hWs h
  have e1 : W * (E * shiftRpow L A r * E) * W = E * (shiftRpow L A r * (W * W)) * E := by
    calc W * (E * shiftRpow L A r * E) * W = W * E * shiftRpow L A r * (E * W) := by simp only [mul_assoc]
      _ = E * W * shiftRpow L A r * (W * E) := by rw [← hWE.eq]
      _ = E * (W * shiftRpow L A r) * (W * E) := by simp only [mul_assoc]
      _ = E * (shiftRpow L A r * W) * (W * E) := by rw [← hAW.eq]
      _ = _ := by simp only [mul_assoc]
  have e2 : W * (shiftRpow L B r * E) * W = E := by
    calc W * (shiftRpow L B r * E) * W = W * shiftRpow L B r * (E * W) := by simp only [mul_assoc]
      _ = W * (shiftRpow L B r * W) * E := by rw [hWE.eq]; simp only [mul_assoc]
      _ = E := by rw [hYW.eq, ← mul_assoc, hWY, one_mul]
  rwa [e1, e2, hWW] at h2

variable [FiniteDimensional ℂ H]

/-- **Powers of both signs.** A comparison of `A` and `B` between two copies of a projection, and the reverse
comparison of negative powers, give the comparison for all small powers. -/
theorem conj_shiftRpow_le_of_both (hL : 0 < L) (hE : IsStarProjection E) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : Commute A B)
    (hEB : Commute E B) (hC : 1 ≤ C) {c : ℝ} (hc : c ≤ 1) (h1 : E * A * E = c • (B * E))
    (h2 : E * shiftRpow L A (-(1 / 1024)) * E ≤ C • (E * shiftRpow L B (-(1 / 1024)) * E)) (hr : |r| ≤ 1 / 1024) :
    E * shiftRpow L A r * E ≤ C • (shiftRpow L B r * E) := by
  have hpos : 0 ≤ shiftRpow L B r * E :=
    mul_proj_nonneg hE (shiftRpow_nonneg hL.le hB r) (Rqc.commute_shiftRpow hEB r)
  have hr' := abs_le.1 hr
  rcases le_total 0 r with h0 | h0
  · have h3 : E * A * E ≤ B * E := by
      have h4 := le_smul_of_le (mul_proj_nonneg hE hB hEB) hc h1.le
      rwa [one_smul] at h4
    have h5 := Rqc.conj_shiftRpow_le_of_conj_le hL hE hA hB hAB hEB h3 h0 (by linarith only [hr'.2])
    exact le_smul_of_le hpos hC (h5.trans_eq (one_smul ℝ _).symm)
  · have h3 : E * shiftRpow L B (-(1 / 1024)) * E = shiftRpow L B (-(1 / 1024)) * E := by
      rw [(Rqc.commute_shiftRpow hEB _).eq, mul_assoc, hE.isIdempotentElem.eq]
    rw [h3] at h2
    have h5 := Rqc.conj_shiftRpow_le_of_le hL hE hA hB hAB hEB (one_pos.trans_le hC)
      (by norm_num : (0 : ℝ) < 1 / 1024) h2 (neg_nonneg.2 h0) (by linarith only [hr'.1])
    rw [neg_neg] at h5
    refine le_smul_of_le hpos ?_ h5
    calc C ^ (-r / (1 / 1024)) ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC
          ((div_le_one (by norm_num)).2 (by linarith only [hr'.1]))
      _ = C := Real.rpow_one _

end Order

end OneSite

open OneSite

/-! ## Averages over blocks -/

variable {n : ℕ}

/-- The average over the unitaries on the set `A`, as an operator on the Hilbert space of operators. -/
abbrev blockAvg (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (A : Finset (Fin n)) :
    OpSpace n q t α →L[ℂ] OpSpace n q t α := hsCLM (regionCE t 0 α A)

section Averages

variable {q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {A B S T : Finset (Fin n)}

/-- Averages over disjoint blocks commute. -/
theorem commute_blockAvg (h : Disjoint A B) : Commute (blockAvg q t α A) (blockAvg q t α B) := by
  refine Rqc.clm_ext_vecE fun X => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, Rqc.hsCLM_vecE, Rqc.hsCLM_vecE, Rqc.hsCLM_vecE, Rqc.hsCLM_vecE]
  exact congrArg vecE (LinearMap.congr_fun (regionCE_comm_of_disjoint t 0 α h) X)

/-- The averages over two disjoint blocks together are a projection. -/
theorem isStarProjection_blockAvg_mul (h : Disjoint A B) : IsStarProjection (blockAvg q t α A * blockAvg q t α B) :=
  isStarProjection_mul_of_commute (isStarProjection_regionCE A) (isStarProjection_regionCE B) (commute_blockAvg h)

/-- The Casimir operator of a set vanishes on the vectors that are averaged over the set. -/
theorem regionV_apply_eq_zero_of_fixed {Y : OpSpace n q t α} (hY : blockAvg q t α S Y = Y) :
    regionV q t α S Y = 0 := by
  obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective Y
  rw [Rqc.hsCLM_vecE] at hY
  exact regionV_vecE_eq_zero (vecE.injective hY)

/-- The average over a block is weakened to the averages over two parts of it. -/
theorem blockAvg_mul_parts (h : S ⊆ A) :
    blockAvg q t α A * (blockAvg q t α (A \ S) * blockAvg q t α S) = blockAvg q t α A := by
  rw [← mul_assoc, regionCE_mul_regionCE' Finset.sdiff_subset, regionCE_mul_regionCE' h]

/-- The averages over two blocks commute with the Casimir operator of both blocks together. -/
theorem commute_blockAvg_mul_regionV (A B : Finset (Fin n)) :
    Commute (blockAvg q t α A * blockAvg q t α B) (regionV q t α (A ∪ B)) := by
  have h1 : Commute (regionV q t α (A ∪ B)) (blockAvg q t α A) :=
    commute_regionV_regionCE (Or.inl Finset.subset_union_left)
  have h2 : Commute (regionV q t α (A ∪ B)) (blockAvg q t α B) :=
    commute_regionV_regionCE (Or.inl Finset.subset_union_right)
  exact commute_mul_of_commute h1 h2

/-- The average over a block off a set commutes with the powers of the Casimir operator of the set. -/
theorem commute_blockAvg_shiftRpow {L : ℝ} (h : Disjoint A S) (r : ℝ) :
    Commute (blockAvg q t α A) (shiftRpow L (regionV q t α S) r) := by
  have h1 : Commute (regionV q t α S) (blockAvg q t α A) := commute_regionV_regionCE (Or.inr (Or.inr h))
  exact Rqc.commute_shiftRpow h1.symm r

end Averages

/-! ## Lemma 1 -/

/-- The algebra of Lemma 1. The numbers `a` and `b` are the parameters of the invariant bilinear form; `N`, `D₁` and
`D₂` are the dimensions of the region, of the part of the block, and of the rest of the block. -/
theorem lemma_one_arith {N D₁ D₂ : ℝ} (hN : 0 < N) (h₁ : 1 < D₁) (h₂ : 1 ≤ D₂) {a b x y : ℂ}
    (h0 : a * ((D₁ * D₂ : ℝ) : ℂ) ^ 2 + b * ((D₁ * D₂ : ℝ) : ℂ) = 0)
    (hx : ((N * D₁ : ℝ) : ℂ) * x = a * ((D₁ : ℂ) * (D₂ : ℂ) ^ 2) + b * ((D₁ : ℂ) ^ 2 * D₂))
    (hy : ((N * (D₁ * D₂) : ℝ) : ℂ) * y = a * ((D₁ * D₂ : ℝ) : ℂ) + b * ((D₁ * D₂ : ℝ) : ℂ) ^ 2) :
    x = (((1 - (D₁ ^ 2)⁻¹) / (1 - ((D₁ * D₂) ^ 2)⁻¹) : ℝ) : ℂ) * y := by
  have hD : 1 < D₁ * D₂ := one_lt_mul_of_lt_of_le h₁ h₂
  have p1 : 0 < D₁ := one_pos.trans h₁
  have p2 : 0 < D₂ := one_pos.trans_le h₂
  have p3 : 0 < (D₁ * D₂) ^ 2 - 1 := by nlinarith only [hD]
  have c0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
  have c1 : (D₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p1.ne'
  have c2 : (D₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p2.ne'
  have c3 : ((D₁ : ℂ) * D₂) ^ 2 - 1 ≠ 0 := by exact_mod_cast p3.ne'
  have hr : (1 - (D₁ ^ 2)⁻¹) / (1 - ((D₁ * D₂) ^ 2)⁻¹) = D₂ ^ 2 * (D₁ ^ 2 - 1) / ((D₁ * D₂) ^ 2 - 1) := by
    have h3 : 1 - ((D₁ * D₂) ^ 2)⁻¹ = ((D₁ * D₂) ^ 2 - 1) / (D₁ * D₂) ^ 2 := by
      field_simp
    rw [h3, div_div_eq_mul_div]
    congr 1
    field_simp
  push_cast at h0 hx hy
  have hb : b = -(a * (D₁ * D₂)) := by
    have h4 : ((D₁ : ℂ) * D₂) * (b + a * (D₁ * D₂)) = 0 := by linear_combination h0
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h4).resolve_left (mul_ne_zero c1 c2))
  subst hb
  have ex : (N : ℂ) * x = -(a * (D₂ ^ 2 * (D₁ ^ 2 - 1))) := by
    refine mul_left_cancel₀ c1 ?_
    linear_combination hx
  have ey : (N : ℂ) * y = -(a * ((D₁ * D₂) ^ 2 - 1)) := by
    refine mul_left_cancel₀ (mul_ne_zero c1 c2) ?_
    linear_combination hy
  rw [hr]
  push_cast
  refine mul_left_cancel₀ (mul_ne_zero c0 c3) ?_
  have hQ := div_mul_cancel₀ ((D₂ : ℂ) ^ 2 * (D₁ ^ 2 - 1)) c3
  obtain ⟨Q, hQ'⟩ : ∃ Q : ℂ, Q = (D₂ : ℂ) ^ 2 * (D₁ ^ 2 - 1) / ((D₁ * D₂) ^ 2 - 1) := ⟨_, rfl⟩
  rw [← hQ'] at hQ ⊢
  linear_combination (((D₁ : ℂ) * D₂) ^ 2 - 1) * ex - ((D₂ : ℂ) ^ 2 * (D₁ ^ 2 - 1)) * ey - N * y * hQ

section LemmaOne

variable {q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {R S M : Finset (Fin n)}

/-- **Lemma 1 for vectors.** The block is `S ∪ M`. Both vectors are averaged over the block, the second one also over
`R`. -/
theorem inner_regionV_part (hq : 2 ≤ q) (hS : S.Nonempty) (hSM : Disjoint S M) (hR : Disjoint R (S ∪ M))
    {Z Y : OpSpace n q t α} (hZ : blockAvg q t α (S ∪ M) Z = Z) (hY : blockAvg q t α (S ∪ M) Y = Y)
    (hYR : blockAvg q t α R Y = Y) :
    ⟪Z, regionV q t α (R ∪ S) Y⟫_ℂ =
      (((1 - ((q : ℝ) ^ (2 * S.card))⁻¹) / (1 - ((q : ℝ) ^ (2 * (S ∪ M).card))⁻¹) : ℝ) : ℂ) *
        ⟪Z, regionV q t α (R ∪ (S ∪ M)) Y⟫_ℂ := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (1 : ℝ) < q := by exact_mod_cast hq
  have := nonempty_region hq1 R
  have := nonempty_region hq1 S
  have := nonempty_region hq1 M
  -- the splitting of the register
  let f : SiteReg (S ∪ M) q ≃ SiteReg S q × SiteReg M q :=
    (unionReg hSM q).trans ((Equiv.refl _).prodCongr (Equiv.refl _))
  let P := refAction n q t α
  let Q := P.restrict (blockSplit hR f)
  have hVT : P.V (blockSplit hR f) = regionV q t α (R ∪ (S ∪ M)) := V_blockSplit P hR f
  have hVR : Q.V (Equiv.refl _) = regionV q t α R := V_restrict_blockSplit_refl P hR f
  have hVS : Q.V (LieAction.blockHat (SiteReg R q) (Equiv.refl (SiteReg S q × SiteReg M q))) =
      regionV q t α (R ∪ S) :=
    V_restrict_blockSplit_blockHat P hR f (Finset.disjoint_union_right.1 hR).1 (Equiv.refl _) (Equiv.refl _)
      fun K => embFst_union_kronecker_one hSM (Equiv.refl _) (Equiv.refl _) K
  have hfix : ∀ X : OpSpace n q t α, blockAvg q t α (S ∪ M) X = X → ∀ w,
      (Q.R (embSndU (Equiv.refl (SiteReg R q × (SiteReg S q × SiteReg M q))) w) :
        OpSpace n q t α →L[ℂ] OpSpace n q t α) X = X := fun X hX w => by
    have h1 := R_mul_regionCE (t := t) (α := α) (Finset.Subset.refl (S ∪ M)) (Rqc.reindexUG f.symm w)
    have h2 : Q.R (embSndU (Equiv.refl _) w) = P.R (embFstU (splitReg (S ∪ M) q) (Rqc.reindexUG f.symm w)) :=
      R_restrict_blockSplit P hR f w
    rw [h2]
    conv_lhs => rw [← hX]
    rw [← mul_apply_eq_comp]
    exact (DFunLike.congr_fun h1 X).trans hX
  -- the dimensions
  have c1 : (Fintype.card (SiteReg R q) : ℝ) = (q : ℝ) ^ R.card := by rw [Rqc.card_SiteReg, Nat.cast_pow]
  have c2 : (Fintype.card (SiteReg S q) : ℝ) = (q : ℝ) ^ S.card := by rw [Rqc.card_SiteReg, Nat.cast_pow]
  have c3 : (Fintype.card (SiteReg M q) : ℝ) = (q : ℝ) ^ M.card := by rw [Rqc.card_SiteReg, Nat.cast_pow]
  have c4 : (Fintype.card (SiteReg S q × SiteReg M q) : ℝ) = (q : ℝ) ^ S.card * (q : ℝ) ^ M.card := by
    rw [Fintype.card_prod, Nat.cast_mul, c2, c3]
  have c2' : (Fintype.card (SiteReg S q) : ℂ) = (((q : ℝ) ^ S.card : ℝ) : ℂ) := by
    rw [← c2, Complex.ofReal_natCast]
  have c3' : (Fintype.card (SiteReg M q) : ℂ) = (((q : ℝ) ^ M.card : ℝ) : ℂ) := by
    rw [← c3, Complex.ofReal_natCast]
  have c4' : (Fintype.card (SiteReg S q × SiteReg M q) : ℂ) = (((q : ℝ) ^ S.card * (q : ℝ) ^ M.card : ℝ) : ℂ) := by
    rw [← c4, Complex.ofReal_natCast]
  have hS1 : (1 : ℝ) < (q : ℝ) ^ S.card := one_lt_pow₀ hq0 (Finset.card_pos.2 hS).ne'
  have hM1 : (1 : ℝ) ≤ (q : ℝ) ^ M.card := one_le_pow₀ hq0.le
  have hcard : 2 ≤ Fintype.card (SiteReg S q × SiteReg M q) := by
    have h1 : (1 : ℝ) < Fintype.card (SiteReg S q × SiteReg M q) := by
      rw [c4]
      exact one_lt_mul_of_lt_of_le hS1 hM1
    exact_mod_cast h1
  -- the invariant form
  obtain ⟨a, b, hab⟩ := Q.exists_form (ρ := Unit) hcard (Z := Z) (Y := Y) (fun _ => LinearMap.id)
    (fun _ => LinearMap.id) id (fun _ _ _ => rfl) (fun _ _ _ => rfl) (hfix Z hZ) (hfix Y hY)
  simp only [Finset.univ_unique, Finset.sum_singleton, LinearMap.id_apply] at hab
  have e0 : a * (((q : ℝ) ^ S.card * (q : ℝ) ^ M.card : ℝ) : ℂ) ^ 2 +
      b * (((q : ℝ) ^ S.card * (q : ℝ) ^ M.card : ℝ) : ℂ) = 0 := by
    have h1 := hab 1 1
    rw [← LieAction.casOn_refl_eq_pairB, casOn_eq_smul_V, hVR, regionV_apply_eq_zero_of_fixed hYR, smul_zero,
      inner_zero_right, Matrix.mul_one, Matrix.trace_one, c4'] at h1
    rw [h1]
    ring
  have e1 : (((q : ℝ) ^ R.card * (q : ℝ) ^ S.card : ℝ) : ℂ) * ⟪Z, regionV q t α (R ∪ S) Y⟫_ℂ =
      a * ((((q : ℝ) ^ S.card : ℝ) : ℂ) * (((q : ℝ) ^ M.card : ℝ) : ℂ) ^ 2) +
        b * ((((q : ℝ) ^ S.card : ℝ) : ℂ) ^ 2 * (((q : ℝ) ^ M.card : ℝ) : ℂ)) := by
    have h1 := sum_units_form_embFst (Equiv.refl (SiteReg S q × SiteReg M q)) a b
    rw [c2', c3'] at h1
    rw [← h1, ← hVS, ← inner_smul_right, ← c1, ← c2, ← Nat.cast_mul, ← Fintype.card_prod, ← casOn_eq_smul_V,
      LieAction.casOn_blockHat]
    simp only [_root_.sum_apply, inner_sum, hab]
  have e2 : (((q : ℝ) ^ R.card * ((q : ℝ) ^ S.card * (q : ℝ) ^ M.card) : ℝ) : ℂ) *
      ⟪Z, regionV q t α (R ∪ (S ∪ M)) Y⟫_ℂ =
      a * (((q : ℝ) ^ S.card * (q : ℝ) ^ M.card : ℝ) : ℂ) +
        b * (((q : ℝ) ^ S.card * (q : ℝ) ^ M.card : ℝ) : ℂ) ^ 2 := by
    have h1 := sum_units_form (δ := SiteReg S q × SiteReg M q) a b
    rw [c4'] at h1
    have h2 : P.casOn (blockSplit hR f) = Q.cas := rfl
    rw [← h1, ← hVT, ← inner_smul_right, ← c1, ← c4, ← Nat.cast_mul, ← Fintype.card_prod, ← casOn_eq_smul_V, h2,
      LieAction.cas_eq_sum_pairB]
    simp only [_root_.sum_apply, inner_sum, hab]
  have h := lemma_one_arith (pow_pos (one_pos.trans hq0) R.card) hS1 hM1 e0 e1 e2
  rwa [← pow_add, ← Finset.card_union_of_disjoint hSM, ← pow_mul, ← pow_mul, mul_comm S.card, mul_comm (S ∪ M).card]
    at h

end LemmaOne

/-- **Lemma 1: one site of an averaged block sees what the block sees.** -/
theorem blockAvg_mul_regionV_mul {q : ℕ} (hq : 2 ≤ q) {t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    {O S R : Finset (Fin n)} (hS : S ⊆ O) (hS0 : S.Nonempty) (hR : Disjoint O R) :
    blockAvg q t α O * blockAvg q t α R * regionV q t α (S ∪ R) * (blockAvg q t α O * blockAvg q t α R) =
      ((1 - ((q : ℝ) ^ (2 * S.card))⁻¹) / (1 - ((q : ℝ) ^ (2 * O.card))⁻¹)) •
        (regionV q t α (O ∪ R) * (blockAvg q t α O * blockAvg q t α R)) := by
  have hpp : IsStarProjection (blockAvg q t α O * blockAvg q t α R) := isStarProjection_blockAvg_mul hR
  have hOO : blockAvg q t α O * blockAvg q t α O = blockAvg q t α O :=
    (isStarProjection_regionCE O).isIdempotentElem.eq
  have hRR : blockAvg q t α R * blockAvg q t α R = blockAvg q t α R :=
    (isStarProjection_regionCE R).isIdempotentElem.eq
  have hO : S ∪ O \ S = O := Finset.union_sdiff_of_subset hS
  -- the vectors in the range are averaged over both blocks
  have fO : ∀ x : OpSpace n q t α, blockAvg q t α (S ∪ O \ S) ((blockAvg q t α O * blockAvg q t α R) x) =
      (blockAvg q t α O * blockAvg q t α R) x := fun x => by
    rw [hO]
    exact DFunLike.congr_fun hOO (blockAvg q t α R x)
  have fR : ∀ x : OpSpace n q t α, blockAvg q t α R ((blockAvg q t α O * blockAvg q t α R) x) =
      (blockAvg q t α O * blockAvg q t α R) x := fun x => by
    have h1 : blockAvg q t α O * blockAvg q t α R = blockAvg q t α R * blockAvg q t α O := (commute_blockAvg hR).eq
    rw [h1]
    exact DFunLike.congr_fun hRR (blockAvg q t α O x)
  have hd : Disjoint R (S ∪ O \ S) := by
    rw [hO]
    exact hR.symm
  refine conj_eq_smul_of_inner hpp (commute_blockAvg_mul_regionV O R) fun z x => ?_
  have h := inner_regionV_part (t := t) (α := α) hq hS0 Finset.disjoint_sdiff hd (fO z) (fO x) (fR x)
  rwa [hO, Finset.union_comm R S, Finset.union_comm R O] at h

/-! ## Powers -/

section Powers

variable {q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {O S R B B' S' : Finset (Fin n)} {L : ℝ}

/-- The constant of Lemma 1 is at most `1`. -/
theorem lemma_one_const_le (hq : 2 ≤ q) (hS : S ⊆ O) (hS0 : S.Nonempty) :
    (1 - ((q : ℝ) ^ (2 * S.card))⁻¹) / (1 - ((q : ℝ) ^ (2 * O.card))⁻¹) ≤ 1 := by
  have hq0 : (1 : ℝ) < q := by exact_mod_cast hq
  have h1 : S.card ≤ O.card := Finset.card_le_card hS
  have h2 : 0 < S.card := Finset.card_pos.2 hS0
  have h3 : ((q : ℝ) ^ (2 * O.card))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq0 (by omega))
  have h4 : ((q : ℝ) ^ (2 * O.card))⁻¹ ≤ ((q : ℝ) ^ (2 * S.card))⁻¹ :=
    inv_anti₀ (pow_pos (one_pos.trans hq0) _) (pow_le_pow_right₀ hq0.le (by omega))
  rw [div_le_one (by linarith only [h3])]
  linarith only [h4]

/-- **Lemma 1 for powers**, with an explicit constant. -/
theorem site_shiftRpow_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hS : S ⊆ O)
    (hS0 : S.Nonempty) (hR : Disjoint O R) {r : ℝ} (hr : |r| ≤ 1 / 1024) :
    blockAvg q t α O * blockAvg q t α R * shiftRpow L (regionV q t α (S ∪ R)) r *
        (blockAvg q t α O * blockAvg q t α R) ≤
      blockConst q • (shiftRpow L (regionV q t α (O ∪ R)) r * (blockAvg q t α O * blockAvg q t α R)) := by
  -- the averaged block `O` meets the region `S ∪ R`
  have hmeet : (O ∩ (S ∪ R)).Nonempty := by
    obtain ⟨x, hx⟩ := hS0
    exact ⟨x, Finset.mem_inter.2 ⟨hS hx, Finset.mem_union_left _ hx⟩⟩
  have hun : S ∪ R ∪ O = O ∪ R := by
    rw [Finset.union_right_comm, Finset.union_eq_right.2 hS]
  have h1 := averaged_block_le (t := t) (α := α) hq hL hb hmeet
  rw [hun] at h1
  have h2 := conj_mul_le (isStarProjection_regionCE R).isSelfAdjoint (commute_blockAvg (q := q) (t := t) (α := α) hR) h1
  have hAB : Commute (regionV q t α (S ∪ R)) (regionV q t α (O ∪ R)) :=
    commute_regionV (Or.inl (Finset.union_subset_union_left hS))
  exact conj_shiftRpow_le_of_both (one_pos.trans_le hL) (isStarProjection_blockAvg_mul hR) (regionV_nonneg _)
    (regionV_nonneg _) hAB (commute_blockAvg_mul_regionV O R) (one_le_blockConst q) (lemma_one_const_le hq hS hS0)
    (blockAvg_mul_regionV_mul hq α hS hS0 hR) h2 hr

/-- **Lemma 2**, with an explicit constant. -/
theorem forget_shiftRpow_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hS : S ⊆ O)
    (hS0 : S.Nonempty) (hR : Disjoint O R) {r : ℝ} (hr : |r| ≤ 1 / 1024) :
    shiftRpow L (regionV q t α (O ∪ R)) r * (blockAvg q t α O * blockAvg q t α R) ≤
      blockConst q • (shiftRpow L (regionV q t α (S ∪ R)) r *
        (blockAvg q t α (O \ S) * blockAvg q t α S * blockAvg q t α R)) := by
  have hSR : Disjoint S R := hR.mono_left hS
  have hdR : Disjoint (O \ S) R := hR.mono_left Finset.sdiff_subset
  have h1 : IsStarProjection (blockAvg q t α (O \ S) * blockAvg q t α S) :=
    isStarProjection_blockAvg_mul Finset.sdiff_disjoint
  have c1 : Commute (blockAvg q t α R) (blockAvg q t α (O \ S)) := commute_blockAvg hdR.symm
  have c2 : Commute (blockAvg q t α R) (blockAvg q t α S) := commute_blockAvg hSR.symm
  have h2 : Commute (blockAvg q t α (O \ S) * blockAvg q t α S) (blockAvg q t α R) := commute_mul_of_commute c1 c2
  have hRR : blockAvg q t α R * blockAvg q t α R = blockAvg q t α R :=
    (isStarProjection_regionCE R).isIdempotentElem.eq
  have h3 := mul_mul_parts hRR h2 (blockAvg_mul_parts hS)
  -- the averages on the right side commute with the Casimir operator of `S ∪ R`
  have v1 : Commute (regionV q t α (S ∪ R)) (blockAvg q t α (O \ S)) :=
    commute_regionV_regionCE (Or.inr (Or.inr (Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint, hdR⟩)))
  have v2 : Commute (regionV q t α (S ∪ R)) (blockAvg q t α S) :=
    commute_regionV_regionCE (Or.inl Finset.subset_union_left)
  have v3 : Commute (regionV q t α (S ∪ R)) (blockAvg q t α R) :=
    commute_regionV_regionCE (Or.inl Finset.subset_union_right)
  have v4 : Commute (blockAvg q t α (O \ S) * blockAvg q t α S * blockAvg q t α R) (regionV q t α (S ∪ R)) :=
    commute_mul_of_commute (commute_mul_of_commute v1 v2).symm v3
  have h4 := site_shiftRpow_le (t := t) (α := α) hq hL hb hS hS0 hR (r := -r) (by rwa [abs_neg])
  exact Rqc.shiftRpow_mul_proj_le (one_pos.trans_le hL) (isStarProjection_blockAvg_mul hR)
    (isStarProjection_mul_of_commute h1 (isStarProjection_regionCE R) h2) h3 (regionV_nonneg _) (regionV_nonneg _)
    (commute_blockAvg_mul_regionV O R) v4 (zero_le_one.trans (one_le_blockConst q)) h4

/-- First step of the start: from the part `S` to the block `B`. -/
theorem start_first_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hS : S ⊆ B)
    (hS0 : S.Nonempty) (hS' : S' ⊆ B') (hd : Disjoint B B') {r : ℝ} (hr : |r| ≤ 1 / 1024) :
    blockAvg q t α B * blockAvg q t α B' * shiftRpow L (regionV q t α (S ∪ S')) r *
        (blockAvg q t α B * blockAvg q t α B') ≤
      blockConst q • (blockAvg q t α B * blockAvg q t α B' * shiftRpow L (regionV q t α (B ∪ S')) r *
        (blockAvg q t α B * blockAvg q t α B')) := by
  have hBS' : Disjoint B S' := hd.mono_right hS'
  have h1 := site_shiftRpow_le (t := t) (α := α) hq hL hb hS hS0 hBS' hr
  have h2 : Commute (shiftRpow L (regionV q t α (B ∪ S')) r) (blockAvg q t α B * blockAvg q t α S') :=
    (Rqc.commute_shiftRpow (commute_blockAvg_mul_regionV B S') r).symm
  have h3 : blockAvg q t α B' * blockAvg q t α S' = blockAvg q t α B' := regionCE_mul_regionCE' hS'
  have h4 : blockAvg q t α S' * blockAvg q t α B' = blockAvg q t α B' := regionCE_mul_regionCE hS'
  exact conj_absorb_le (isStarProjection_regionCE B').isSelfAdjoint (commute_blockAvg hd) h3 h4
    (isStarProjection_blockAvg_mul hBS') h2 h1

/-- Second step of the start: from the part `S'` to the block `B'`. -/
theorem start_second_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hS' : S' ⊆ B')
    (hS0' : S'.Nonempty) (hd : Disjoint B B') {r : ℝ} (hr : |r| ≤ 1 / 1024) :
    blockAvg q t α B * blockAvg q t α B' * shiftRpow L (regionV q t α (B ∪ S')) r *
        (blockAvg q t α B * blockAvg q t α B') ≤
      blockConst q • (shiftRpow L (regionV q t α (B ∪ B')) r * (blockAvg q t α B * blockAvg q t α B')) := by
  have h1 := site_shiftRpow_le (t := t) (α := α) hq hL hb hS' hS0' hd.symm hr
  have h2 : blockAvg q t α B' * blockAvg q t α B = blockAvg q t α B * blockAvg q t α B' :=
    (commute_blockAvg hd.symm).eq
  rwa [Finset.union_comm S' B, Finset.union_comm B' B, h2] at h1

/-- Last step of the start: the block `B'` is forgotten except for `S'`, after `B` was forgotten except for `S`. -/
theorem start_last_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hS : S ⊆ B)
    (hS' : S' ⊆ B') (hS0' : S'.Nonempty) (hd : Disjoint B B') {r : ℝ} (hr : |r| ≤ 1 / 1024) :
    shiftRpow L (regionV q t α (S ∪ B')) r * (blockAvg q t α (B \ S) * blockAvg q t α S * blockAvg q t α B') ≤
      blockConst q • (shiftRpow L (regionV q t α (S ∪ S')) r * (blockAvg q t α (B \ S) * blockAvg q t α S *
        (blockAvg q t α (B' \ S') * blockAvg q t α S'))) := by
  have hSB' : Disjoint S B' := hd.mono_left hS
  have hdB' : Disjoint (B \ S) B' := hd.mono_left Finset.sdiff_subset
  have h1 := forget_shiftRpow_le (t := t) (α := α) hq hL hb hS' hS0' hSB'.symm hr
  rw [Finset.union_comm B' S, Finset.union_comm S' S] at h1
  -- the average over `B \ S` commutes with all operators of this bound
  have k1 : Commute (blockAvg q t α (B \ S)) (shiftRpow L (regionV q t α (S ∪ B')) r) :=
    commute_blockAvg_shiftRpow (Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint, hdB'⟩) r
  have k2 : Commute (blockAvg q t α (B \ S)) (shiftRpow L (regionV q t α (S ∪ S')) r) :=
    commute_blockAvg_shiftRpow (Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint, hdB'.mono_right hS'⟩) r
  have k3 : Commute (blockAvg q t α (B \ S)) (blockAvg q t α (B' \ S')) :=
    commute_blockAvg (hdB'.mono_right Finset.sdiff_subset)
  have k4 : Commute (blockAvg q t α (B \ S)) (blockAvg q t α S') := commute_blockAvg (hdB'.mono_right hS')
  have k5 : Commute (blockAvg q t α S) (blockAvg q t α (B' \ S')) :=
    commute_blockAvg (hSB'.mono_right Finset.sdiff_subset)
  have k6 : Commute (blockAvg q t α S) (blockAvg q t α S') := commute_blockAvg (hSB'.mono_right hS')
  have k7 : Commute (blockAvg q t α (B \ S)) (blockAvg q t α S) := commute_blockAvg Finset.sdiff_disjoint
  have k8 : Commute (blockAvg q t α (B \ S)) (blockAvg q t α B') := commute_blockAvg hdB'
  have k9 : Commute (blockAvg q t α B') (blockAvg q t α S) := commute_blockAvg hSB'.symm
  exact mul_proj_le (isStarProjection_regionCE (B \ S)) k1 k2 k8 (commute_mul_of_commute k3 k4).symm k7 k9
    (commute_mul_of_commute k5 k6) h1

/-- **Start**, with an explicit constant. -/
theorem start_shiftRpow_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hS : S ⊆ B)
    (hS0 : S.Nonempty) (hS' : S' ⊆ B') (hS0' : S'.Nonempty) (hd : Disjoint B B') {r : ℝ} (hr : |r| ≤ 1 / 1024) :
    blockAvg q t α B * blockAvg q t α B' * shiftRpow L (regionV q t α (S ∪ S')) r *
        (blockAvg q t α B * blockAvg q t α B') ≤
      blockConst q ^ 4 • (shiftRpow L (regionV q t α (S ∪ S')) r * (blockAvg q t α (B \ S) * blockAvg q t α S *
        (blockAvg q t α (B' \ S') * blockAvg q t α S'))) :=
  le_smul_pow_four (zero_le_one.trans (one_le_blockConst q)) (start_first_le hq hL hb hS hS0 hS' hd hr)
    (start_second_le hq hL hb hS' hS0' hd hr) (forget_shiftRpow_le hq hL hb hS hS0 hd hr)
    (start_last_le hq hL hb hS hS' hS0' hd hr)

/-- **Exponential moments**, with an explicit constant. -/
theorem moment_shiftRpow_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hS : S ⊆ O)
    (hS0 : S.Nonempty) (hR : Disjoint O R) {r : ℝ} (hr : |r| ≤ 1 / 1024) :
    blockAvg q t α O * blockAvg q t α R *
        (shiftRpow L (regionV q t α (S ∪ R)) r * shiftRpow L (regionV q t α (O ∪ R)) (-r)) *
        (blockAvg q t α O * blockAvg q t α R) ≤
      blockConst q • (blockAvg q t α O * blockAvg q t α R) := by
  have hAB : Commute (regionV q t α (S ∪ R)) (regionV q t α (O ∪ R)) :=
    commute_regionV (Or.inl (Finset.union_subset_union_left hS))
  exact conj_quotient_le (one_pos.trans_le hL) (regionV_nonneg _) hAB (commute_blockAvg_mul_regionV O R)
    (site_shiftRpow_le (t := t) (α := α) hq hL hb hS hS0 hR hr)

end Powers

/-! ## The statements with a constant that depends on `q` only -/

/-- **Lemma 1 for powers of both signs.** For `r ≥ 0` the constant `1` is enough. -/
theorem exists_site_shiftRpow_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
      {O S R : Finset (Fin n)}, S ⊆ O → S.Nonempty → Disjoint O R → ∀ r : ℝ, |r| ≤ 1 / 1024 →
        blockAvg q t α O * blockAvg q t α R * shiftRpow L (regionV q t α (S ∪ R)) r *
            (blockAvg q t α O * blockAvg q t α R) ≤
          C • (shiftRpow L (regionV q t α (O ∪ R)) r * (blockAvg q t α O * blockAvg q t α R)) := by
  exact ⟨blockConst q, one_le_blockConst q, fun {_ _} α _ _ {_ _ _} hS hS0 hR _ hr =>
    site_shiftRpow_le hq hL hb hS hS0 hR hr⟩

/-- **Lemma 2: all of an averaged block except the part `S` may be forgotten**, for powers of both signs. -/
theorem exists_forget_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
      {O S R : Finset (Fin n)}, S ⊆ O → S.Nonempty → Disjoint O R → ∀ r : ℝ, |r| ≤ 1 / 1024 →
        shiftRpow L (regionV q t α (O ∪ R)) r * (blockAvg q t α O * blockAvg q t α R) ≤
          C • (shiftRpow L (regionV q t α (S ∪ R)) r *
            (blockAvg q t α (O \ S) * blockAvg q t α S * blockAvg q t α R)) := by
  exact ⟨blockConst q, one_le_blockConst q, fun {_ _} α _ _ {_ _ _} hS hS0 hR _ hr =>
    forget_shiftRpow_le hq hL hb hS hS0 hR hr⟩

/-- **Start.** Both ends of a comparison of two averaged blocks are put on parts of the blocks, for example on single
sites. The averages on the left are those over the whole blocks. -/
theorem exists_start_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
      {B B' S S' : Finset (Fin n)}, S ⊆ B → S.Nonempty → S' ⊆ B' → S'.Nonempty → Disjoint B B' →
      ∀ r : ℝ, |r| ≤ 1 / 1024 →
        blockAvg q t α B * blockAvg q t α B' * shiftRpow L (regionV q t α (S ∪ S')) r *
            (blockAvg q t α B * blockAvg q t α B') ≤
          C • (shiftRpow L (regionV q t α (S ∪ S')) r * (blockAvg q t α (B \ S) * blockAvg q t α S *
            (blockAvg q t α (B' \ S') * blockAvg q t α S'))) := by
  exact ⟨blockConst q ^ 4, one_le_pow₀ (one_le_blockConst q), fun {_ _} α _ _ {_ _ _ _} hS hS0 hS' hS0' hd _ hr =>
    start_shiftRpow_le hq hL hb hS hS0 hS' hS0' hd hr⟩

/-- **Exponential moments.** On the range of the averages over `O` and `R`, the logarithm of the quotient of
`L + V_(S ∪ R)` and `L + V_(O ∪ R)` has bounded exponential moments of both signs. -/
theorem exists_moment_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
      {O S R : Finset (Fin n)}, S ⊆ O → S.Nonempty → Disjoint O R → ∀ r : ℝ, |r| ≤ 1 / 1024 →
        blockAvg q t α O * blockAvg q t α R *
            (shiftRpow L (regionV q t α (S ∪ R)) r * shiftRpow L (regionV q t α (O ∪ R)) (-r)) *
            (blockAvg q t α O * blockAvg q t α R) ≤
          C • (blockAvg q t α O * blockAvg q t α R) := by
  exact ⟨blockConst q, one_le_blockConst q, fun {_ _} α _ _ {_ _ _} hS hS0 hR _ hr =>
    moment_shiftRpow_le hq hL hb hS hS0 hR hr⟩

end StrongKDesign

end

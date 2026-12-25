import RqcLean.Haar.Mixed.Commutant

/-!
# The sum of the pairing projectors (Eisert's notes, Lemma 5.1)

On `Idx d p × Idx d p'` (`p` forward and `p'` conjugate replicas of `ℂ^d`), the pair operators
`pairOp d i j = d · Ω_{ij}` (`RqcLean/Haar/MixedCommutant.lean`) are `d` times the projectors onto the maximally
entangled vector of forward replica `i` and conjugate replica `j`. Write `S = Σ_{ij} pairOp d i j = d Σ_{ij} Ω_{ij}`
(`pairSum`) and `P = 1 − Q` for the projector onto the sum of the ranges of the `Ω_{ij}`, where
`Q = pairKerProj d p p'` is the projector onto their common kernel.

**Lemma 5.1 of the notes.** With `r = p + p'` and `α = 1 − (r − 2)/d`,

  `α P ≤ Σ_{ij} Ω_{ij} = S/d`.

Proof (as in the notes, in a purely algebraic form). Two pair operators sharing one replica satisfy
`E₁ E₂ E₁ = E₁` (`pairOp_mul_pairOp_mul_pairOp_left/right`); with `E² = d E` this gives the square identity
`(E₁E₂ + E₁)ᴴ(E₁E₂ + E₁) = d (E₁E₂ + E₂E₁ + E₁ + E₂)`, hence `E₁E₂ + E₂E₁ ≥ −(E₁ + E₂)`. Pair operators on disjoint
replicas commute and have positive product. Each pair has exactly `r − 2` pairs sharing a replica with it, so
`S² ≥ (d − (r − 2)) S`, i.e. every eigenvalue of `S` is `0` or at least `d − (r − 2)`; functional calculus then gives
`(d − (r − 2)) P ≤ S`.

The products are computed through one rule for walled Brauer operators: if `σ (inr j) ≠ inl i`, then
`pairOp d i j * mixedPermOp d σ = mixedPermOp d (σ * swap (σ⁻¹ (inl i)) (inr j))`
(`pairOp_mul_mixedPermOp_of_ne`; the case `σ (inr j) = inl i` is the crossing fact `pairOp_mul_mixedPermOp`).

## Main results

* `pairOp_mul_mixedPermOp_of_ne`: the product rule above;
* `pairOp_mul_pairOp_mul_pairOp_of_ne_right`, `pairOp_mul_pairOp_mul_pairOp_of_ne_left`: `E₁ E₂ E₁ = E₁` for two
  pairs sharing the forward, resp. the conjugate, replica;
* `pairOp_commute_of_ne`: pair operators on disjoint replicas commute;
* `posSemidef_pairOp`, `posSemidef_pairSum`;
* `posSemidef_mul_add_mul_add_add` (`E₁E₂ + E₂E₁ + E₁ + E₂ ⪰ 0` for a shared replica),
  `posSemidef_mul_of_commute_of_sq` (`E₁E₂ ⪰ 0` for disjoint replicas);
* `posSemidef_pairSum_sq_sub`: `S² − (d − (p + p' − 2)) S ⪰ 0` (for `p, p' ≥ 1`);
* **`posSemidef_pairSum_sub_pairKerCompl`** (Lemma 5.1): `d⁻¹ S − α (1 − Q) ⪰ 0` with
  `α = 1 − (p + p' − 2)/d`; and `pairKerCompl_le_pairSum_div` (`1 − Q ⪯ (α d)⁻¹ S` for `α > 0`);
* `posSemidef_smul_pairKerCompl_sub_pairOp`: `pairOp d i j ⪯ d (1 − Q)`, i.e. `Ω_{ij} ⪯ P`.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open Rqc Rqc.Weingarten

variable {d p p' : ℕ}

/-! ## A product rule for walled Brauer operators -/

section Product

/-- **Product rule.** If `σ` does not map the conjugate slot `j` to the forward slot `i`, then
`pairOp d i j * mixedPermOp d σ = mixedPermOp d (σ * swap (σ⁻¹ (inl i)) (inr j))` (no closed loop is formed). -/
theorem pairOp_mul_mixedPermOp_of_ne {σ : Equiv.Perm (Fin p ⊕ Fin p')} {i : Fin p} {j : Fin p'}
    (hσ : σ (Sum.inr j) ≠ Sum.inl i) :
    pairOp d i j * mixedPermOp d σ = mixedPermOp d (σ * Equiv.swap (σ⁻¹ (Sum.inl i)) (Sum.inr j)) := by
  set u := σ⁻¹ (Sum.inl i) with hu_def
  have hσu : σ u = Sum.inl i := σ.apply_symm_apply _
  have hu : u ≠ Sum.inr j := fun h => hσ (h ▸ hσu)
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [pairOp_mul_apply, mixedPermOp_apply]
  split_ifs with hab hR hR
  · -- `a i = b j` and the right condition holds
    set c0 : Fin d := Sum.elim a b' (σ (Sum.inr j)) with hc0
    rw [Finset.sum_eq_single c0]
    · rw [mixedPermOp_apply, ite_eq_left]
      funext s
      have hRs := congrFun hR s
      simp only [Function.comp_apply, Equiv.Perm.mul_apply] at hRs ⊢
      by_cases hs1 : s = Sum.inr j
      · subst hs1
        simp only [Sum.elim_inr, Function.update_self]
        rw [sumElim_update_inl_of_ne _ _ _ _ hσ]
      · by_cases hs2 : s = u
        · subst hs2
          rw [hσu, sumElim_update_inr_of_ne _ _ _ _ hs1, Sum.elim_inl, Function.update_self]
          rw [Equiv.swap_apply_left] at hRs
          exact hRs
        · have hσs : σ s ≠ Sum.inl i := fun h => hs2 (by rw [hu_def, ← h]; simp)
          rw [sumElim_update_inr_of_ne _ _ _ _ hs1, sumElim_update_inl_of_ne _ _ _ _ hσs]
          rw [Equiv.swap_apply_of_ne_of_ne hs2 hs1] at hRs
          exact hRs
    · intro c _ hc
      rw [mixedPermOp_apply, ite_eq_right]
      intro h
      have := congrFun h (Sum.inr j)
      simp only [Function.comp_apply, Sum.elim_inr, Function.update_self] at this
      rw [sumElim_update_inl_of_ne _ _ _ _ hσ] at this
      exact hc this
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- `a i = b j` but the right condition fails: every term vanishes
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [mixedPermOp_apply, ite_eq_right]
    intro h
    apply hR
    funext s
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    have hj := congrFun h (Sum.inr j)
    simp only [Function.comp_apply, Sum.elim_inr, Function.update_self] at hj
    rw [sumElim_update_inl_of_ne _ _ _ _ hσ] at hj
    by_cases hs1 : s = Sum.inr j
    · subst hs1
      rw [Equiv.swap_apply_right, hσu]
      simpa using hab.symm
    · by_cases hs2 : s = u
      · subst hs2
        rw [Equiv.swap_apply_left]
        have hs := congrFun h u
        simp only [Function.comp_apply] at hs
        rw [hσu, sumElim_update_inr_of_ne _ _ _ _ hs1, Sum.elim_inl, Function.update_self] at hs
        rw [hs, hj]
      · have hσs : σ s ≠ Sum.inl i := fun h' => hs2 (by rw [hu_def, ← h']; simp)
        rw [Equiv.swap_apply_of_ne_of_ne hs2 hs1]
        have hs := congrFun h s
        simp only [Function.comp_apply] at hs
        rwa [sumElim_update_inr_of_ne _ _ _ _ hs1, sumElim_update_inl_of_ne _ _ _ _ hσs] at hs
  · -- `a i ≠ b j` but the right condition holds: impossible
    exfalso
    have := congrFun hR (Sum.inr j)
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, Sum.elim_inr, Equiv.swap_apply_right, hσu,
      Sum.elim_inl] at this
    exact hab this.symm
  · rfl

end Product

/-! ## Relations between pair operators -/

section Relations

theorem pairOp_eq_mixedPermOp (i : Fin p) (j : Fin p') :
    pairOp d i j = mixedPermOp d (Equiv.swap (Sum.inl i) (Sum.inr j)) := rfl

/-- Two pairs sharing the forward replica `i`: `E_{ij} E_{ij'} E_{ij} = E_{ij}`. -/
theorem pairOp_mul_pairOp_mul_pairOp_of_ne_right (i : Fin p) {j j' : Fin p'} (hj : j ≠ j') :
    pairOp d i j * pairOp d i j' * pairOp d i j = pairOp d i j := by
  have hjj : (Sum.inr j' : Fin p ⊕ Fin p') ≠ Sum.inr j := fun h => hj (Sum.inr_injective h).symm
  have h1 : pairOp d i j' * pairOp d i j
      = mixedPermOp d (Equiv.swap (Sum.inl i) (Sum.inr j) * Equiv.swap (Sum.inr j) (Sum.inr j')) := by
    rw [pairOp_eq_mixedPermOp i j, pairOp_mul_mixedPermOp_of_ne (by
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) hjj]; simp), Equiv.swap_inv, Equiv.swap_apply_left]
  rw [Matrix.mul_assoc, h1, pairOp_mul_mixedPermOp_of_ne (by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by simp) hjj]; simp),
    pairOp_eq_mixedPermOp i j]
  congr 1
  have h2 : (Equiv.swap (Sum.inl i) (Sum.inr j) * Equiv.swap (Sum.inr j) (Sum.inr j') :
        Equiv.Perm (Fin p ⊕ Fin p'))⁻¹ (Sum.inl i)
      = (Sum.inr j' : Fin p ⊕ Fin p') := by
    rw [_root_.mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_left]
  rw [h2, Equiv.swap_comm (Sum.inr j') (Sum.inr j), mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Two pairs sharing the conjugate replica `j`: `E_{ij} E_{i'j} E_{ij} = E_{ij}`. -/
theorem pairOp_mul_pairOp_mul_pairOp_of_ne_left {i i' : Fin p} (hi : i ≠ i') (j : Fin p') :
    pairOp d i j * pairOp d i' j * pairOp d i j = pairOp d i j := by
  have hii : (Sum.inl i' : Fin p ⊕ Fin p') ≠ Sum.inl i := fun h => hi (Sum.inl_injective h).symm
  have h1 : pairOp d i' j * pairOp d i j
      = mixedPermOp d (Equiv.swap (Sum.inl i) (Sum.inr j) * Equiv.swap (Sum.inl i') (Sum.inr j)) := by
    rw [pairOp_eq_mixedPermOp i j, pairOp_mul_mixedPermOp_of_ne (by
      rw [Equiv.swap_apply_right]; exact hii.symm), Equiv.swap_inv,
      Equiv.swap_apply_of_ne_of_ne hii (by simp)]
  rw [Matrix.mul_assoc, h1, pairOp_mul_mixedPermOp_of_ne (by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hii (by simp)]; exact hii),
    pairOp_eq_mixedPermOp i j]
  congr 1
  have h2 : (Equiv.swap (Sum.inl i) (Sum.inr j) * Equiv.swap (Sum.inl i') (Sum.inr j) :
        Equiv.Perm (Fin p ⊕ Fin p'))⁻¹ (Sum.inl i)
      = (Sum.inl i' : Fin p ⊕ Fin p') := by
    rw [_root_.mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
  rw [h2, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- The product of the pair operators of two disjoint pairs is a walled Brauer operator. -/
theorem pairOp_mul_pairOp_of_ne {i i' : Fin p} {j j' : Fin p'} (hi : i ≠ i') (hj : j ≠ j') :
    pairOp d i j * pairOp d i' j'
      = mixedPermOp d (Equiv.swap (Sum.inl i') (Sum.inr j') * Equiv.swap (Sum.inl i) (Sum.inr j)) := by
  have hii : (Sum.inl i : Fin p ⊕ Fin p') ≠ Sum.inl i' := fun h => hi (Sum.inl_injective h)
  have hjj : (Sum.inr j : Fin p ⊕ Fin p') ≠ Sum.inr j' := fun h => hj (Sum.inr_injective h)
  rw [pairOp_eq_mixedPermOp i' j', pairOp_mul_mixedPermOp_of_ne (by
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) hjj]; simp), Equiv.swap_inv,
    Equiv.swap_apply_of_ne_of_ne hii (by simp)]

/-- Pair operators on disjoint replicas commute. -/
theorem pairOp_commute_of_ne {i i' : Fin p} {j j' : Fin p'} (hi : i ≠ i') (hj : j ≠ j') :
    Commute (pairOp d i j) (pairOp d i' j') := by
  have hii : (Sum.inl i : Fin p ⊕ Fin p') ≠ Sum.inl i' := fun h => hi (Sum.inl_injective h)
  have hjj : (Sum.inr j : Fin p ⊕ Fin p') ≠ Sum.inr j' := fun h => hj (Sum.inr_injective h)
  show pairOp d i j * pairOp d i' j' = pairOp d i' j' * pairOp d i j
  rw [pairOp_mul_pairOp_of_ne hi hj, pairOp_mul_pairOp_of_ne hi.symm hj.symm]
  congr 1
  refine (Equiv.Perm.Disjoint.commute (fun x => ?_)).eq
  by_cases h1 : x = Sum.inl i'
  · subst h1
    exact Or.inr (Equiv.swap_apply_of_ne_of_ne hii.symm (by simp))
  by_cases h2 : x = Sum.inr j'
  · subst h2
    exact Or.inr (Equiv.swap_apply_of_ne_of_ne (by simp) hjj.symm)
  exact Or.inl (Equiv.swap_apply_of_ne_of_ne h1 h2)

end Relations

/-! ## Positivity -/

section Positivity

open scoped ComplexOrder

theorem pairOp_conjTranspose_mul_self (i : Fin p) (j : Fin p') :
    (pairOp d i j)ᴴ * pairOp d i j = (d : ℂ) • pairOp d i j := by
  rw [conjTranspose_pairOp, pairOp_mul_pairOp]

/-- `pairOp d i j = d Ω_{ij}` is positive semidefinite. -/
theorem posSemidef_pairOp (i : Fin p) (j : Fin p') : (pairOp d i j).PosSemidef := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : pairOp 0 i j = 0 := by ext ⟨a, _⟩; exact (a i).elim0
    rw [this]; exact PosSemidef.zero
  · have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
    have h := (posSemidef_conjTranspose_mul_self (pairOp d i j)).smul (inv_pos.2 hd').le
    rwa [pairOp_conjTranspose_mul_self, ← smul_assoc, show ((d : ℝ)⁻¹ : ℝ) • (d : ℂ) = 1 by
      rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 hd.ne'), one_smul] at h

theorem posSemidef_pairSum : (pairSum d p p').PosSemidef :=
  posSemidef_sum _ fun i _ => posSemidef_sum _ fun j _ => posSemidef_pairOp i j

/-- **Shared replica.** If `E₁ E₂ E₁ = E₁`, `E₂ E₁ E₂ = E₂`, `E₁, E₂` are Hermitian and `E_k² = d E_k` with
`d > 0`, then `E₁E₂ + E₂E₁ + E₁ + E₂ ⪰ 0`: it equals `d⁻¹ (E₁E₂ + E₁)ᴴ (E₁E₂ + E₁)`. -/
theorem posSemidef_mul_add_mul_add_add {ι : Type*} [Fintype ι] {E₁ E₂ : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c)
    (h1 : E₁ᴴ = E₁) (h2 : E₂ᴴ = E₂) (hsq1 : E₁ * E₁ = (c : ℂ) • E₁) (h121 : E₂ * E₁ * E₂ = E₂) :
    (E₁ * E₂ + E₂ * E₁ + E₁ + E₂).PosSemidef := by
  have key : (E₁ * E₂ + E₁)ᴴ * (E₁ * E₂ + E₁) = (c : ℂ) • (E₁ * E₂ + E₂ * E₁ + E₁ + E₂) := by
    rw [conjTranspose_add, conjTranspose_mul, h1, h2]
    have e1 : E₂ * E₁ * (E₁ * E₂) = (c : ℂ) • E₂ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc E₁, hsq1, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_assoc, h121]
    have e2 : E₂ * E₁ * E₁ = (c : ℂ) • (E₂ * E₁) := by rw [Matrix.mul_assoc, hsq1, Matrix.mul_smul]
    have e3 : E₁ * (E₁ * E₂) = (c : ℂ) • (E₁ * E₂) := by rw [← Matrix.mul_assoc, hsq1, Matrix.smul_mul]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e1, e2, e3, hsq1]
    simp only [smul_add]
    abel
  have h := (posSemidef_conjTranspose_mul_self (E₁ * E₂ + E₁)).smul (inv_pos.2 hc).le
  rwa [key, ← smul_assoc, show ((c⁻¹ : ℝ) : ℝ) • (c : ℂ) = 1 by
    rw [Complex.real_smul, Complex.ofReal_inv]; exact inv_mul_cancel₀ (by exact_mod_cast hc.ne'),
    one_smul] at h

/-- **Disjoint replicas.** If `E₁, E₂` are Hermitian, commute and `E₂² = d E₂`, `E₁² = d E₁` with `d > 0`,
then `E₁ E₂ ⪰ 0`: it equals `d⁻² (E₁E₂)ᴴ(E₁E₂)`. -/
theorem posSemidef_mul_of_commute_of_sq {ι : Type*} [Fintype ι] {E₁ E₂ : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c)
    (h1 : E₁ᴴ = E₁) (h2 : E₂ᴴ = E₂) (hsq1 : E₁ * E₁ = (c : ℂ) • E₁) (hsq2 : E₂ * E₂ = (c : ℂ) • E₂)
    (hcomm : Commute E₁ E₂) : (E₁ * E₂).PosSemidef := by
  have key : (E₁ * E₂)ᴴ * (E₁ * E₂) = ((c : ℂ) * c) • (E₁ * E₂) := by
    rw [conjTranspose_mul, h1, h2]
    calc E₂ * E₁ * (E₁ * E₂) = E₂ * (E₁ * E₁) * E₂ := by simp only [Matrix.mul_assoc]
      _ = (c : ℂ) • (E₂ * E₁ * E₂) := by rw [hsq1, Matrix.mul_smul, Matrix.smul_mul]
      _ = (c : ℂ) • (E₁ * (E₂ * E₂)) := by rw [← hcomm.eq, Matrix.mul_assoc]
      _ = ((c : ℂ) * c) • (E₁ * E₂) := by rw [hsq2, Matrix.mul_smul, smul_smul]
  have hc2 : 0 < c * c := mul_pos hc hc
  have h := (posSemidef_conjTranspose_mul_self (E₁ * E₂)).smul (inv_pos.2 hc2).le
  rwa [key, ← smul_assoc, show (((c * c)⁻¹ : ℝ) : ℝ) • ((c : ℂ) * c) = 1 by
    rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc2.ne',
      Complex.ofReal_one], one_smul] at h

end Positivity

/-! ## `S² ≥ (d − (r − 2)) S` -/

section Square

open scoped ComplexOrder

/-- Two distinct pairs share a replica: same forward replica and different conjugate ones, or conversely. -/
def SharesReplica (x y : Fin p × Fin p') : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)

instance : DecidableRel (SharesReplica (p := p) (p' := p')) := fun _ _ => by
  unfold SharesReplica; infer_instance

theorem SharesReplica.symm {x y : Fin p × Fin p'} (h : SharesReplica x y) : SharesReplica y x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, Ne.symm h2⟩
  · exact Or.inr ⟨Ne.symm h1, h2.symm⟩

/-- Every pair shares a replica with exactly `(p − 1) + (p' − 1)` other pairs. -/
theorem sum_sharesReplica (x : Fin p × Fin p') :
    (∑ y : Fin p × Fin p', if SharesReplica x y then (1 : ℂ) else 0) = ((p - 1 : ℕ) : ℂ) + ((p' - 1 : ℕ) : ℂ) := by
  obtain ⟨i, j⟩ := x
  rw [Fintype.sum_prod_type]
  simp only [SharesReplica]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : (∑ y : Fin p', if (i = i ∧ j ≠ y) ∨ (i ≠ i ∧ j = y) then (1 : ℂ) else 0) = ((p' - 1 : ℕ) : ℂ) := by
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    rw [Finset.sum_boole, show (Finset.univ.filter fun y : Fin p' => ¬ j = y) = Finset.univ.erase j by
      ext y; simp [eq_comm], Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h2 : ∀ i' ∈ Finset.univ.erase i,
      (∑ y : Fin p', if (i = i' ∧ j ≠ y) ∨ (i ≠ i' ∧ j = y) then (1 : ℂ) else 0) = 1 := by
    intro i' hi'
    have hne : i ≠ i' := (Finset.ne_of_mem_erase hi').symm
    simp only [hne, false_and, false_or, true_and, ne_eq, not_false_eq_true]
    rw [Finset.sum_ite_eq Finset.univ j]
    simp
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, add_comm]

/-- The pair operator indexed by a pair `x = (i, j)`. -/
abbrev pairOpX (d : ℕ) (x : Fin p × Fin p') : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ :=
  pairOp d x.1 x.2

theorem pairSum_eq_sum_pairOpX : pairSum d p p' = ∑ x : Fin p × Fin p', pairOpX d x := by
  rw [pairSum, Fintype.sum_prod_type]

/-- The summand `G x y` of `S² − (d − (r − 2)) S = Σ_{x,y} G x y`. -/
def sqTerm (d : ℕ) (x y : Fin p × Fin p') : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ :=
  pairOpX d x * pairOpX d y - (if x = y then (d : ℂ) • pairOpX d x else 0)
    + (if SharesReplica x y then pairOpX d x else 0)

theorem sum_sqTerm :
    ∑ x : Fin p × Fin p', ∑ y : Fin p × Fin p', sqTerm d x y
      = pairSum d p p' * pairSum d p p'
        - ((d : ℂ) - (((p - 1 : ℕ) : ℂ) + ((p' - 1 : ℕ) : ℂ))) • pairSum d p p' := by
  have hrow : ∀ x : Fin p × Fin p', ∑ y, sqTerm d x y
      = pairOpX d x * pairSum d p p' - (d : ℂ) • pairOpX d x
        + (((p - 1 : ℕ) : ℂ) + ((p' - 1 : ℕ) : ℂ)) • pairOpX d x := by
    intro x
    simp only [sqTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [pairSum_eq_sum_pairOpX, Finset.mul_sum, Finset.sum_ite_eq Finset.univ x, ite_eq_left (Finset.mem_univ _),
      ← sum_sharesReplica x, Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => hrow x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.smul_sum, ← Finset.smul_sum, ← pairSum_eq_sum_pairOpX, sub_smul]
  abel

theorem posSemidef_sqTerm_add (hd : 0 < d) (x y : Fin p × Fin p') :
    (sqTerm d x y + sqTerm d y x).PosSemidef := by
  have hc : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsq : ∀ z : Fin p × Fin p', pairOpX d z * pairOpX d z = ((d : ℝ) : ℂ) • pairOpX d z := fun z => by
    rw [Complex.ofReal_natCast]; exact pairOp_mul_pairOp _ _
  have hh : ∀ z : Fin p × Fin p', (pairOpX d z)ᴴ = pairOpX d z := fun z => conjTranspose_pairOp _ _
  by_cases hxy : x = y
  · subst hxy
    have : sqTerm d x x = 0 := by
      have hn : ¬ SharesReplica x x := by unfold SharesReplica; simp
      simp only [sqTerm, ↓reduceIte, hn, add_zero]
      rw [hsq, Complex.ofReal_natCast, sub_self]
    rw [this, add_zero]; exact PosSemidef.zero
  have hyx : ¬ y = x := fun h => hxy h.symm
  by_cases hs : SharesReplica x y
  · have hs' := hs.symm
    simp only [sqTerm, ite_eq_right hxy, ite_eq_right hyx, ite_eq_left hs, ite_eq_left hs', sub_zero]
    have h121 : pairOpX d y * pairOpX d x * pairOpX d y = pairOpX d y := by
      obtain ⟨i, j⟩ := x; obtain ⟨i', j'⟩ := y
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at h1 h2; subst h1
        exact pairOp_mul_pairOp_mul_pairOp_of_ne_right _ (Ne.symm h2)
      · simp only at h1 h2; subst h2
        exact pairOp_mul_pairOp_mul_pairOp_of_ne_left (Ne.symm h1) _
    have h := posSemidef_mul_add_mul_add_add hc (hh x) (hh y) (hsq x) h121
    convert h using 1
    abel
  · have hs' : ¬ SharesReplica y x := fun h => hs h.symm
    simp only [sqTerm, ite_eq_right hxy, ite_eq_right hyx, ite_eq_right hs, ite_eq_right hs', sub_zero, add_zero]
    have hne : x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
      refine ⟨fun h1 => ?_, fun h2 => ?_⟩
      · by_cases h2 : x.2 = y.2
        · exact hxy (Prod.ext h1 h2)
        · exact hs (Or.inl ⟨h1, h2⟩)
      · by_cases h1 : x.1 = y.1
        · exact hxy (Prod.ext h1 h2)
        · exact hs (Or.inr ⟨h1, h2⟩)
    have hcomm : Commute (pairOpX d x) (pairOpX d y) := pairOp_commute_of_ne hne.1 hne.2
    have h := posSemidef_mul_of_commute_of_sq hc (hh x) (hh y) (hsq x) (hsq y) hcomm
    rw [← hcomm.eq]
    exact h.add h

/-- **`S² ⪰ (d − (r − 2)) S`** for `p, p' ≥ 1` (the key step of Eisert's Lemma 5.1). -/
theorem posSemidef_pairSum_sq_sub (hd : 0 < d) :
    (pairSum d p p' * pairSum d p p'
      - ((d : ℂ) - (((p - 1 : ℕ) : ℂ) + ((p' - 1 : ℕ) : ℂ))) • pairSum d p p').PosSemidef := by
  rw [← sum_sqTerm]
  have hsym : ∑ x : Fin p × Fin p', ∑ y : Fin p × Fin p', (sqTerm d x y + sqTerm d y x)
      = (2 : ℝ) • ∑ x : Fin p × Fin p', ∑ y : Fin p × Fin p', sqTerm d x y := by
    rw [two_smul]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y => sqTerm d y x)]
  have h := posSemidef_sum Finset.univ fun x _ => posSemidef_sum Finset.univ fun y _ =>
    posSemidef_sqTerm_add (p := p) (p' := p') hd x y
  rw [hsym] at h
  have h' := h.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h'

end Square

/-! ## Lemma 5.1 -/

section Lemma51

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- `α = 1 − ((p − 1) + (p' − 1))/d` (Eisert's `α_h = 1 − (r − 2)/h` with `r = p + p'`, `h = d`, for `p, p' ≥ 1`;
see `pairAlpha_eq`). -/
def pairAlpha (d p p' : ℕ) : ℝ := 1 - (((p - 1 : ℕ) : ℝ) + ((p' - 1 : ℕ) : ℝ)) / d

theorem pairAlpha_eq (hp : 1 ≤ p) (hp' : 1 ≤ p') : pairAlpha d p p' = 1 - ((p : ℝ) + p' - 2) / d := by
  rw [pairAlpha, Nat.cast_sub hp, Nat.cast_sub hp', Nat.cast_one]
  ring_nf

/-- Every point of the spectrum of `S = pairSum` is `0` or at least `d − ((p − 1) + (p' − 1))`. -/
theorem spectrum_pairSum (hd : 0 < d) {x : ℝ} (hx : x ∈ spectrum ℝ (pairSum d p p')) :
    0 ≤ x ∧ (x = 0 ∨ (d : ℝ) - (((p - 1 : ℕ) : ℝ) + ((p' - 1 : ℕ) : ℝ)) ≤ x) := by
  set S := pairSum d p p'
  set c : ℝ := (d : ℝ) - (((p - 1 : ℕ) : ℝ) + ((p' - 1 : ℕ) : ℝ))
  have hS : IsSelfAdjoint S := isHermitian_pairSum
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 posSemidef_pairSum) hx
  have hcfc : cfc (fun y : ℝ => y * y - c * y) S = S * S - c • S := by
    rw [cfc_sub (fun y : ℝ => y * y) (fun y : ℝ => c * y) S (continuousOn_spectrum_pairSum _)
      (continuousOn_spectrum_pairSum _), cfc_mul (fun y : ℝ => y) (fun y : ℝ => y) S
      (continuousOn_spectrum_pairSum _) (continuousOn_spectrum_pairSum _),
      cfc_const_mul c (fun y : ℝ => y) S (continuousOn_spectrum_pairSum _), cfc_id' ℝ S hS]
  have hpsd : 0 ≤ S * S - c • S := by
    rw [Matrix.nonneg_iff_posSemidef]
    have h := posSemidef_pairSum_sq_sub (d := d) (p := p) (p' := p') hd
    convert h using 2
    rw [show (c : ℝ) • S = ((c : ℝ) : ℂ) • S from (Complex.coe_smul c S).symm]
    congr 1
    push_cast [c]; ring
  rw [← hcfc, cfc_nonneg_iff _ _ (continuousOn_spectrum_pairSum _) hS] at hpsd
  have h := hpsd x hx
  refine ⟨hx0, ?_⟩
  by_cases h0 : x = 0
  · exact Or.inl h0
  · right
    have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
    nlinarith

/-- **Eisert's Lemma 5.1.** With `α = pairAlpha d p p' = 1 − (r − 2)/d` and `P = 1 − Q` the projector onto the sum
of the ranges of the `Ω_{ij}`: `α P ⪯ Σ_{ij} Ω_{ij} = d⁻¹ S`. -/
theorem posSemidef_pairSum_sub_pairKerCompl (hd : 0 < d) :
    ((d : ℝ)⁻¹ • pairSum d p p' - pairAlpha d p p' • (1 - pairKerProj d p p')).PosSemidef := by
  set S := pairSum d p p'
  have hS : IsSelfAdjoint S := isHermitian_pairSum
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set g : ℝ → ℝ := fun x => (d : ℝ)⁻¹ * x - pairAlpha d p p' * (1 - zeroIndicator x)
  have hg : 0 ≤ cfc g S := by
    refine cfc_nonneg fun x hx => ?_
    obtain ⟨hx0, hx1⟩ := spectrum_pairSum hd hx
    simp only [g, zeroIndicator]
    by_cases h0 : x = 0
    · subst h0; simp
    · have h := hx1.resolve_left h0
      rw [ite_eq_right h0, sub_zero, mul_one, pairAlpha]
      have : (d : ℝ)⁻¹ * x - (1 - (((p - 1 : ℕ) : ℝ) + ((p' - 1 : ℕ) : ℝ)) / d)
          = (d : ℝ)⁻¹ * (x - ((d : ℝ) - (((p - 1 : ℕ) : ℝ) + ((p' - 1 : ℕ) : ℝ)))) := by
        field_simp
      rw [this]
      exact mul_nonneg (inv_nonneg.2 hdR.le) (sub_nonneg.2 h)
  have heq : cfc g S = (d : ℝ)⁻¹ • S - pairAlpha d p p' • (1 - pairKerProj d p p') := by
    simp only [g]
    rw [cfc_sub (fun x : ℝ => (d : ℝ)⁻¹ * x) (fun x : ℝ => pairAlpha d p p' * (1 - zeroIndicator x)) S
      (continuousOn_spectrum_pairSum _) (continuousOn_spectrum_pairSum _),
      cfc_const_mul _ (fun x : ℝ => x) S (continuousOn_spectrum_pairSum _),
      cfc_const_mul _ (fun x : ℝ => 1 - zeroIndicator x) S (continuousOn_spectrum_pairSum _),
      cfc_sub (fun _ : ℝ => (1 : ℝ)) zeroIndicator S (continuousOn_spectrum_pairSum _)
        (continuousOn_spectrum_pairSum _), cfc_const_one ℝ S hS, cfc_id' ℝ S hS]
    rfl
  rw [heq] at hg
  exact Matrix.nonneg_iff_posSemidef.1 hg

/-- Lemma 5.1, divided form: for `α > 0`, `P = 1 − Q ⪯ (α d)⁻¹ S = α⁻¹ Σ_{ij} Ω_{ij}`. -/
theorem pairKerCompl_le_pairSum_div (hd : 0 < d) (hα : 0 < pairAlpha d p p') :
    ((pairAlpha d p p' * d)⁻¹ • pairSum d p p' - (1 - pairKerProj d p p')).PosSemidef := by
  have h := (posSemidef_pairSum_sub_pairKerCompl (p := p) (p' := p') hd).smul (inv_pos.2 hα).le
  convert h using 1
  rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hα.ne', one_smul, mul_inv]

/-- **Each pairing projector lies below `P`**: `pairOp d i j ⪯ d (1 − Q)`, i.e. `Ω_{ij} ⪯ P`. -/
theorem posSemidef_smul_pairKerCompl_sub_pairOp (hd : 0 < d) (i : Fin p) (j : Fin p') :
    ((d : ℝ) • (1 - pairKerProj d p p') - pairOp d i j).PosSemidef := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hQh : (pairKerProj d p p')ᴴ = pairKerProj d p p' := isHermitian_pairKerProj
  generalize hR : (1 : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ) - pairKerProj d p p' = R
  have hRh : Rᴴ = R := by rw [← hR, conjTranspose_sub, conjTranspose_one, hQh]
  have hRE : R * pairOp d i j = pairOp d i j := by
    rw [← hR, Matrix.sub_mul, Matrix.one_mul, pairKerProj_mul_pairOp, sub_zero]
  have hER : pairOp d i j * R = pairOp d i j := by
    rw [← hR, Matrix.mul_sub, Matrix.mul_one, pairOp_mul_pairKerProj, sub_zero]
  have hRR : R * R = R := by
    rw [← hR, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      pairKerProj_mul_self]
    abel
  generalize hE : pairOp d i j = E at hRE hER
  have hEh : Eᴴ = E := hE ▸ conjTranspose_pairOp i j
  have hEE : E * E = (d : ℝ) • E := by
    rw [← hE, pairOp_mul_pairOp, ← Complex.ofReal_natCast, Complex.coe_smul]
  -- `M = d • 1 − E = d⁻¹ Mᴴ M`
  set M : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ := (d : ℝ) • (1 : Matrix _ _ ℂ) - E
  have hMh : Mᴴ = M := by
    simp only [M, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hEh, star_trivial]
  have hM : M.PosSemidef := by
    have key : Mᴴ * M = (d : ℝ) • M := by
      rw [hMh]
      simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hEE, smul_smul, smul_sub]
      module
    have h := (posSemidef_conjTranspose_mul_self M).smul (inv_pos.2 hdR).le
    rwa [key, smul_smul, inv_mul_cancel₀ hdR.ne', one_smul] at h
  have h := hM.mul_mul_conjTranspose_same R
  convert h using 1
  rw [hRh]
  simp only [M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRR, hRE, hER]

end Lemma51

end StrongKDesign

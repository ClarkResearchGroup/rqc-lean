import Mathlib
import BrauerLevels.PermDefs
import RqcLean.Haar.Weingarten.PermCycles

/-!
# Inclusion, deletion and the cycle identity (note, Lemma 2.1)

Main results, for `σ : Perm (Fin (t+1))`, `σ' σ'' : Perm (Fin t)`:

* `incl` is an injective monoid homomorphism `inclHom`; `incl_apply_castSucc`, `incl_apply_last`,
  `incl_mul`, `incl_inv`, `incl_injective`, `apply_last_eq_last_iff` (`σ` fixes `Fin.last t`
  iff it lies in the range of `incl`).
* `castSucc_del` (the characterization of `del`), `del_incl`, `del_incl_mul`, `del_mul_incl`.
* `cyc_eq_cyc_del_add`: `cyc ρ = cyc (del ρ) + [ρ (Fin.last t) = Fin.last t]` (the core's
  `Rqc.card_parts_partition_removeNone`).
* `cyc_incl_inv_mul`: `cyc ((incl σ')⁻¹ * σ) = cyc (σ'⁻¹ * del σ) + [σ (Fin.last t) = Fin.last t]`.
* `cyc_incl_inv_mul_incl`: `cyc ((incl σ')⁻¹ * incl σ'') = cyc (σ'⁻¹ * σ'') + 1`, and
  `cyc_incl : cyc (incl g) = cyc g + 1`.
-/

open Equiv

namespace BrauerLevels

variable {t : ℕ}

/-! ### `incl` -/

@[simp] theorem incl_apply_castSucc (g : Perm (Fin t)) (i : Fin t) :
    incl g (Fin.castSucc i) = Fin.castSucc (g i) := by
  simp [incl, Equiv.permCongr_apply]

@[simp] theorem incl_apply_last (g : Perm (Fin t)) : incl g (Fin.last t) = Fin.last t := by
  simp [incl, Equiv.permCongr_apply]

theorem incl_ext {σ τ : Perm (Fin (t + 1))} (h : ∀ i : Fin t, σ (Fin.castSucc i) = τ (Fin.castSucc i))
    (hl : σ (Fin.last t) = τ (Fin.last t)) : σ = τ := by
  ext x
  induction x using Fin.lastCases with
  | last => exact congrArg Fin.val hl
  | cast i => exact congrArg Fin.val (h i)

@[simp] theorem incl_one : incl (1 : Perm (Fin t)) = 1 := by
  apply incl_ext <;> simp

theorem incl_mul (g h : Perm (Fin t)) : incl (g * h) = incl g * incl h := by
  apply incl_ext <;> simp

theorem incl_inv (g : Perm (Fin t)) : incl g⁻¹ = (incl g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← incl_mul]; simp

/-- `incl` as a monoid homomorphism. -/
def inclHom : Perm (Fin t) →* Perm (Fin (t + 1)) where
  toFun := incl
  map_one' := incl_one
  map_mul' := incl_mul

theorem incl_injective : Function.Injective (incl : Perm (Fin t) → Perm (Fin (t + 1))) := by
  intro g h hgh
  refine Equiv.ext fun i => Fin.castSucc_injective _ ?_
  have := congrArg (fun σ => σ (Fin.castSucc i)) hgh
  simpa using this

theorem incl_apply_eq_last_iff (g : Perm (Fin t)) (x : Fin (t + 1)) :
    incl g x = Fin.last t ↔ x = Fin.last t := by
  induction x using Fin.lastCases with
  | last => simp
  | cast i => simp [Fin.castSucc_ne_last]

/-! ### `del` -/

theorem castSucc_del (σ : Perm (Fin (t + 1))) (i : Fin t) :
    Fin.castSucc (del σ i) =
      if σ (Fin.castSucc i) = Fin.last t then σ (Fin.last t) else σ (Fin.castSucc i) := by
  unfold del
  by_cases h : σ (Fin.castSucc i) = Fin.last t
  · have h1 : (finSuccEquivLast.permCongr σ) (some i) = none := by
      simp [Equiv.permCongr_apply, h]
    have h2 := Equiv.removeNone_none (finSuccEquivLast.permCongr σ) h1
    have h3 : (finSuccEquivLast.permCongr σ) none = finSuccEquivLast (σ (Fin.last t)) := by
      simp [Equiv.permCongr_apply]
    simp only [h, ↓reduceIte]
    apply finSuccEquivLast.injective
    rw [finSuccEquivLast_castSucc, ← h3, ← h2]
  · obtain ⟨y, hy⟩ := Fin.exists_castSucc_eq.2 h
    have h1 : (finSuccEquivLast.permCongr σ) (some i) = some y := by
      simp [Equiv.permCongr_apply, ← hy]
    have h2 := (Equiv.removeNone_some (finSuccEquivLast.permCongr σ) ⟨y, h1⟩).trans h1
    rw [Option.some.inj h2]
    simp only [h, ↓reduceIte, hy]

theorem del_incl (g : Perm (Fin t)) : del (incl g) = g := by
  ext i
  apply congrArg Fin.val
  apply Fin.castSucc_injective
  rw [castSucc_del]
  simp [Fin.castSucc_ne_last]

theorem del_incl_mul (g : Perm (Fin t)) (σ : Perm (Fin (t + 1))) :
    del (incl g * σ) = g * del σ := by
  ext i
  apply congrArg Fin.val
  apply Fin.castSucc_injective
  rw [castSucc_del]
  simp only [Perm.mul_apply, incl_apply_eq_last_iff]
  rw [← incl_apply_castSucc, castSucc_del]
  split_ifs <;> simp

theorem del_mul_incl (σ : Perm (Fin (t + 1))) (h : Perm (Fin t)) :
    del (σ * incl h) = del σ * h := by
  ext i
  apply congrArg Fin.val
  apply Fin.castSucc_injective
  rw [castSucc_del]
  simp only [Perm.mul_apply, incl_apply_castSucc, incl_apply_last]
  rw [castSucc_del]

theorem apply_last_eq_last_iff (σ : Perm (Fin (t + 1))) :
    σ (Fin.last t) = Fin.last t ↔ ∃ g, incl g = σ := by
  constructor
  · intro h
    refine ⟨del σ, incl_ext (fun i => ?_) (by simp [h])⟩
    rw [incl_apply_castSucc, castSucc_del]
    have : σ (Fin.castSucc i) ≠ Fin.last t := fun h' =>
      Fin.castSucc_ne_last i (σ.injective (h'.trans h.symm))
    simp only [this, ↓reduceIte]
  · rintro ⟨g, rfl⟩
    simp

/-! ### Cycle counts -/

theorem exists_perm_castSucc_eq {ρ : Perm (Fin (t + 1))} (h : ρ (Fin.last t) ≠ Fin.last t) :
    ∃ i j : Fin t, ρ (Fin.castSucc i) = Fin.last t ∧ ρ (Fin.last t) = Fin.castSucc j ∧
      del ρ i = j := by
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 h
  have hi : ρ.symm (Fin.last t) ≠ Fin.last t := fun h' => h (by simpa using (congrArg ρ h').symm)
  obtain ⟨i, hi'⟩ := Fin.exists_castSucc_eq.2 hi
  have hρ : ρ (Fin.castSucc i) = Fin.last t := by rw [hi']; simp
  refine ⟨i, j, hρ, hj.symm, Fin.castSucc_injective _ ?_⟩
  rw [castSucc_del]; simp only [hρ, ↓reduceIte, hj]

/-- Deleting the last point (`Rqc.card_parts_partition_removeNone`, transported along
`finSuccEquivLast`). -/
theorem cyc_eq_cyc_del_add (ρ : Perm (Fin (t + 1))) :
    cyc ρ = cyc (del ρ) + if ρ (Fin.last t) = Fin.last t then 1 else 0 := by
  have h := Rqc.card_parts_partition_removeNone (finSuccEquivLast.permCongr ρ)
  rw [Rqc.card_parts_partition_permCongr] at h
  have hl : (finSuccEquivLast.permCongr ρ) none = none ↔ ρ (Fin.last t) = Fin.last t := by
    rw [Equiv.permCongr_apply, finSuccEquivLast_symm_none, ← finSuccEquivLast_last,
      finSuccEquivLast.apply_eq_iff_eq]
  simp only [hl] at h
  exact h

theorem cyc_incl (g : Perm (Fin t)) : cyc (incl g) = cyc g + 1 := by
  rw [cyc_eq_cyc_del_add, del_incl]; simp

/-- Lemma 2.1 (cycle identity). -/
theorem cyc_incl_inv_mul (σ' : Perm (Fin t)) (σ : Perm (Fin (t + 1))) :
    cyc ((incl σ')⁻¹ * σ) =
      cyc (σ'⁻¹ * del σ) + if σ (Fin.last t) = Fin.last t then 1 else 0 := by
  rw [cyc_eq_cyc_del_add, ← incl_inv, del_incl_mul]
  simp only [Perm.mul_apply, incl_apply_eq_last_iff]

theorem cyc_incl_inv_mul_incl (σ' σ'' : Perm (Fin t)) :
    cyc ((incl σ')⁻¹ * incl σ'') = cyc (σ'⁻¹ * σ'') + 1 := by
  rw [cyc_incl_inv_mul, del_incl]; simp

end BrauerLevels

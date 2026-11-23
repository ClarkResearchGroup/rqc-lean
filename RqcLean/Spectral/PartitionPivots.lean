import RqcLean.Spectral.Psi

/-!
# Pivot forms of `ψ` at the labels `δ + (2) + n eₘ` and `δ + (1,1) + n eₘ`

The spherical function `psi α X = E_V ∏ᵢ πᵢ(V X V†)^{αᵢ − δᵢ}` (`Rqc.Spectral.psi`) at the labels one step
above the degree-two partitions `(2)` and `(1,1)`, written as an expectation of products of Cholesky pivots
(indices are 0-based, `δ = staircase d`).

* the labels `lab2 d = δ + (2)`, `lab11 d = δ + (1,1)` and their shifts `labM2 d m n = δ + (2) + n eₘ`,
  `labM11 d m n = δ + (1,1) + n eₘ` (`Rqc.Spherical.shift`);
* the label identities `labM2_zero_one` (`δ + (2) + e₁ = δ + (3)`), `labM2_one_one` and `labM11_zero_one`
  (`= δ + (2,1)`), `labM11_two_one` (`δ + (1,1) + e₃ = δ + (1³)`);
* the pivot forms `psi_labM2_eq` (`ψ_{δ+(2)+neₘ}(X) = E π₀² πₘⁿ`, `m ≠ 0`), `psi_labM2_zero_eq`
  (`ψ_{δ+(n+2)e₁}(X) = E π₀^{n+2}`), `psi_labM11_eq` (`ψ_{δ+(1,1)+neₘ}(X) = E π₀π₁πₘⁿ`, `m ≥ 2`),
  `psi_labM11_one_eq` (`ψ_{δ+e₁+(n+1)e₂}(X) = E π₀π₁^{n+1}`);
* the helpers `getD_two_cast`, `getD_one_one_cast` (entries of the lists `[2]`, `[1,1]` as reals) and
  `prod_rpow_eq_prod_subset` (a product of real powers supported on a finset).
-/

open MeasureTheory Matrix
open Rqc.Spherical (staircase shift)

noncomputable section

namespace Rqc.Spectral

/-- `δ + (2)` -/
def lab2 (d : ℕ) : Fin d → ℝ := Rqc.partLabel d [2]

/-- `δ + (1,1)` -/
def lab11 (d : ℕ) : Fin d → ℝ := Rqc.partLabel d [1, 1]

/-- `δ + (2) + n e_m` (`m` 0-indexed) -/
def labM2 (d : ℕ) (m : Fin d) (n : ℝ) : Fin d → ℝ := shift (lab2 d) n m

/-- `δ + (1,1) + n e_m` (`m` 0-indexed) -/
def labM11 (d : ℕ) (m : Fin d) (n : ℝ) : Fin d → ℝ := shift (lab11 d) n m


/-! ## Helpers -/

theorem getD_two_cast (j : ℕ) :
    ((([2] : List ℕ).getD j 0 : ℕ) : ℝ) = if j = 0 then 2 else 0 := by
  rcases j with _ | j <;> simp

theorem getD_one_one_cast (j : ℕ) :
    ((([1, 1] : List ℕ).getD j 0 : ℕ) : ℝ) = if j = 0 ∨ j = 1 then 1 else 0 := by
  rcases j with _ | _ | j <;> simp

theorem prod_rpow_eq_prod_subset {ι : Type*} [Fintype ι] [DecidableEq ι] (p e : ι → ℝ)
    (S : Finset ι) (he : ∀ i ∉ S, e i = 0) :
    ∏ i, p i ^ e i = ∏ i ∈ S, p i ^ e i :=
  (Finset.prod_subset (Finset.subset_univ S) fun i _ hi => by rw [he i hi, Real.rpow_zero]).symm


/-! ## Label identities -/

section labels

variable {k : ℕ}

/-- `δ + (2) + e₁ = δ + (3)` -/
theorem labM2_zero_one : labM2 (k + 1) 0 1 = Rqc.partLabel (k + 1) [3] := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, labM2, lab2, shift,
      Rqc.partLabel, Fin.ext_iff]
  all_goals (try simp only [List.getElem?_cons_zero, Option.getD_some])
  all_goals (try push_cast)
  all_goals ring

/-- `δ + (2) + e₂ = δ + (2,1)` -/
theorem labM2_one_one : labM2 (k + 2) 1 1 = Rqc.partLabel (k + 2) [2, 1] := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, labM2, lab2, shift,
      Rqc.partLabel, Fin.ext_iff]
  all_goals (try simp only [List.getElem?_cons_zero, Option.getD_some])
  all_goals (try push_cast)
  all_goals ring

/-- `δ + (1,1) + e₁ = δ + (2,1)` -/
theorem labM11_zero_one : labM11 (k + 2) 0 1 = Rqc.partLabel (k + 2) [2, 1] := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, labM11, lab11, shift,
      Rqc.partLabel, Fin.ext_iff]
  all_goals (try simp only [List.getElem?_cons_zero, Option.getD_some])
  all_goals (try push_cast)
  all_goals ring

/-- `δ + (1,1) + e₃ = δ + (1³)` -/
theorem labM11_two_one : labM11 (k + 3) 2 1 = Rqc.partLabel (k + 3) [1, 1, 1] := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, labM11, lab11, shift,
      Rqc.partLabel, Fin.ext_iff]
  all_goals (try simp only [List.getElem?_cons_zero, Option.getD_some])
  all_goals (try push_cast)
  all_goals ring

end labels

/-! ## Pivot forms -/

section pivot

variable {k : ℕ}

/-- `ψ_{δ+(2)+ne_m}(X) = E_V π₀² π_mⁿ` for `m ≠ 0` -/
theorem psi_labM2_eq (X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (m : Fin (k + 1)) (hm : m ≠ 0)
    (n : ℝ) :
    Rqc.Spectral.psi (labM2 (k + 1) m n) X
      = ∫ V, Rqc.pivots (Rqc.cj V X) 0 ^ 2 * Rqc.pivots (Rqc.cj V X) m ^ n
          ∂Rqc.haarU := by
  rw [Rqc.Spectral.psi_def]
  congr 1
  funext V
  set p : Fin (k + 1) → ℝ := fun i => Rqc.pivots (Rqc.cj V X) i with hpdef
  have he : ∀ i, labM2 (k + 1) m n i - staircase (k + 1) i
      = (if (i : ℕ) = 0 then 2 else 0) + (if i = m then n else 0) := by
    intro i
    simp only [labM2, lab2, shift, Rqc.partLabel, getD_two_cast]
    ring
  show ∏ i, p i ^ (labM2 (k + 1) m n i - staircase (k + 1) i) = p 0 ^ 2 * p m ^ n
  rw [prod_rpow_eq_prod_subset p _ {0, m} (fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hi0 : (i : ℕ) ≠ 0 := fun h => hi.1 (Fin.ext h)
      rw [he, ite_eq_right hi0, ite_eq_right hi.2, add_zero]),
    Finset.prod_pair (Ne.symm hm), he, he]
  simp [Ne.symm hm, hm]

/-- `ψ_{δ+(n+2)e₁}(X) = E_V π₀^{n+2}` -/
theorem psi_labM2_zero_eq (X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (n : ℝ) :
    Rqc.Spectral.psi (labM2 (k + 1) 0 n) X
      = ∫ V, Rqc.pivots (Rqc.cj V X) 0 ^ (n + 2) ∂Rqc.haarU := by
  rw [Rqc.Spectral.psi_def]
  congr 1
  funext V
  rw [Finset.prod_eq_single (0 : Fin (k + 1))]
  · congr 1
    simp only [labM2, lab2, shift, Rqc.partLabel, getD_two_cast, Fin.val_zero]
    norm_num
    ring
  · intro i _ hi
    have hin : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have he : labM2 (k + 1) 0 n i - staircase (k + 1) i = 0 := by
      simp only [labM2, lab2, shift, Rqc.partLabel, getD_two_cast, ite_eq_right hi, ite_eq_right hin]
      ring
    rw [he, Real.rpow_zero]
  · simp

/-- `ψ_{δ+(1,1)+ne_m}(X) = E_V π₀ π₁ π_mⁿ` for `m ≥ 2` (0-indexed) -/
theorem psi_labM11_eq (X : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (m : Fin (k + 2))
    (hm : 2 ≤ (m : ℕ)) (n : ℝ) :
    Rqc.Spectral.psi (labM11 (k + 2) m n) X
      = ∫ V, Rqc.pivots (Rqc.cj V X) 0 * Rqc.pivots (Rqc.cj V X) 1
          * Rqc.pivots (Rqc.cj V X) m ^ n ∂Rqc.haarU := by
  rw [Rqc.Spectral.psi_def]
  congr 1
  funext V
  set p : Fin (k + 2) → ℝ := fun i => Rqc.pivots (Rqc.cj V X) i with hpdef
  have hm0 : m ≠ 0 := fun h => by rw [h] at hm; simp at hm
  have hm1 : m ≠ 1 := fun h => by rw [h] at hm; simp at hm
  have h01 : (0 : Fin (k + 2)) ≠ 1 := by simp
  have he : ∀ i, labM11 (k + 2) m n i - staircase (k + 2) i
      = (if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then 1 else 0) + (if i = m then n else 0) := by
    intro i
    simp only [labM11, lab11, shift, Rqc.partLabel, getD_one_one_cast]
    ring
  show ∏ i, p i ^ (labM11 (k + 2) m n i - staircase (k + 2) i) = p 0 * p 1 * p m ^ n
  rw [prod_rpow_eq_prod_subset p _ {0, 1, m} (fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hi0 : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = 1) := by
        rintro (h | h)
        · exact hi.1 (Fin.ext h)
        · exact hi.2.1 (Fin.ext (by simp [h]))
      rw [he, ite_eq_right hi0, ite_eq_right hi.2.2, add_zero])]
  rw [Finset.prod_insert (by simp [h01, Ne.symm hm0]), Finset.prod_pair (Ne.symm hm1), he, he, he]
  have hm0' : (m : ℕ) ≠ 0 := by omega
  have hm1' : (m : ℕ) ≠ 1 := by omega
  simp [Ne.symm hm0, Ne.symm hm1, hm0', hm1']
  ring

/-- `ψ_{δ+e₁+(n+1)e₂}(X) = E_V π₀ π₁^{n+1}` -/
theorem psi_labM11_one_eq (X : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (n : ℝ) :
    Rqc.Spectral.psi (labM11 (k + 2) 1 n) X
      = ∫ V, Rqc.pivots (Rqc.cj V X) 0 * Rqc.pivots (Rqc.cj V X) 1 ^ (n + 1)
          ∂Rqc.haarU := by
  rw [Rqc.Spectral.psi_def]
  congr 1
  funext V
  set p : Fin (k + 2) → ℝ := fun i => Rqc.pivots (Rqc.cj V X) i with hpdef
  have h01 : (0 : Fin (k + 2)) ≠ 1 := by simp
  have he : ∀ i, labM11 (k + 2) 1 n i - staircase (k + 2) i
      = (if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then 1 else 0) + (if i = 1 then n else 0) := by
    intro i
    simp only [labM11, lab11, shift, Rqc.partLabel, getD_one_one_cast]
    ring
  show ∏ i, p i ^ (labM11 (k + 2) 1 n i - staircase (k + 2) i) = p 0 * p 1 ^ (n + 1)
  rw [prod_rpow_eq_prod_subset p _ {0, 1} (fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hi0 : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = 1) := by
        rintro (h | h)
        · exact hi.1 (Fin.ext h)
        · exact hi.2 (Fin.ext (by simp [h]))
      rw [he, ite_eq_right hi0, ite_eq_right hi.2, add_zero]),
    Finset.prod_pair h01, he, he]
  simp [h01]
  exact Or.inl (by rw [add_comm (1 : ℝ) n])

end pivot


end Rqc.Spectral

import Designs.TwoCopies.VoterReduction.MixedGeneric

/-!
# Strong designs, mixed types: circuits are unitary

`embedGate e u` is unitary for unitary `u` (`embedGate_mem_unitary`) and so is `circuit S g`
(`circuit_mem_unitary`). The overwrite-two-sites helper `upd` is a copy, in the namespace `Mixed`, of the one in
`Designs/Model/TwoQueries/GateTwirl.lean`.
-/

open MeasureTheory Matrix

noncomputable section

namespace StrongDesign.Mixed

variable {n q : ℕ} (e : Edge n)

/-- `x` with its values on the two sites `e = (i, j)` replaced by `a = (a₁, a₂)`. -/
def upd {α : Type*} (x : Fin n → α) (a : α × α) : Fin n → α :=
  fun k => if k = e.1.1 then a.1 else if k = e.1.2 then a.2 else x k

variable {e}

@[simp] theorem upd_fst {α : Type*} (x : Fin n → α) (a : α × α) : upd e x a e.1.1 = a.1 := by
  simp [upd]

@[simp] theorem upd_snd {α : Type*} (x : Fin n → α) (a : α × α) : upd e x a e.1.2 = a.2 := by
  simp [upd, Ne.symm e.2]

theorem upd_off {α : Type*} (x : Fin n → α) (a : α × α) {k : Fin n} (hi : k ≠ e.1.1) (hj : k ≠ e.1.2) :
    upd e x a k = x k := by
  simp [upd, hi, hj]

theorem upd_eq_iff {α : Type*} (x y : Fin n → α) (a : α × α) :
    upd e x a = y ↔ (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k) ∧ a = (y e.1.1, y e.1.2) := by
  constructor
  · rintro rfl
    exact ⟨fun k hi hj => (upd_off x a hi hj).symm, by simp⟩
  · rintro ⟨h, rfl⟩
    funext k
    by_cases hi : k = e.1.1
    · subst hi; simp
    by_cases hj : k = e.1.2
    · subst hj; simp
    rw [upd_off _ _ hi hj, h k hi hj]

theorem sum_agree_off (x : Reg n q) (g : Reg n q → ℂ) :
    ∑ x', (if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = x' k then g x' else 0) =
      ∑ a : Fin q × Fin q, g (upd e x a) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x' => (x' e.1.1, x' e.1.2)) (upd e x) (by simp) ?_ ?_ (by simp) ?_
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro k hi hj
    rw [upd_off x a hi hj]
  · intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    exact (upd_eq_iff x x' _).mpr ⟨hx', rfl⟩
  · intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    rw [(upd_eq_iff x x' _).mpr ⟨hx', rfl⟩]

theorem agree_upd_iff (x y : Reg n q) (a : Fin q × Fin q) :
    (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → upd e x a k = y k) ↔ (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k) := by
  refine forall_congr' fun k => imp_congr_right fun hi => imp_congr_right fun hj => ?_
  rw [upd_off x a hi hj]

theorem embedGate_mul (A B : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    embedGate e A * embedGate e B = embedGate e (A * B) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [embedGate, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_agree_off x]
  simp only [agree_upd_iff, upd_fst, upd_snd, mul_ite, mul_zero]
  rw [Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.mul_apply]

theorem conjTranspose_embedGate (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    (embedGate e A)ᴴ = embedGate e Aᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, embedGate, Matrix.of_apply]
  have : (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → y k = x k) ↔ (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k) :=
    forall_congr' fun k => by simp only [eq_comm]
  by_cases h : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k
  · rw [ite_eq_left_iff.mpr (fun h' => absurd (this.mpr h) h'), ite_eq_left_iff.mpr (fun h' => absurd h h')]
  · rw [ite_eq_right_iff.mpr (fun h' => absurd (this.mp h') h), ite_eq_right_iff.mpr (fun h' => absurd h' h),
      star_zero]

theorem embedGate_one : embedGate e (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) = (1 : Matrix (Reg n q) (Reg n q) ℂ) := by
  ext x y
  simp only [embedGate, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases h : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k
    · have : ¬ ((x e.1.1, x e.1.2) = (y e.1.1, y e.1.2)) := by
        intro h2
        apply hxy
        funext k
        by_cases hi : k = e.1.1
        · subst hi; exact (Prod.mk.inj h2).1
        by_cases hj : k = e.1.2
        · subst hj; exact (Prod.mk.inj h2).2
        exact h k hi hj
      simp [this, hxy]
    · simp [h, hxy]

theorem embedGate_mem_unitary {u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    (hu : u ∈ unitary (Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) :
    embedGate e u ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ) := by
  rw [Unitary.mem_iff] at hu ⊢
  obtain ⟨h1, h2⟩ := hu
  rw [Matrix.star_eq_conjTranspose] at h1 h2 ⊢
  constructor
  · rw [conjTranspose_embedGate, embedGate_mul, h1, embedGate_one]
  · rw [conjTranspose_embedGate, embedGate_mul, h2, embedGate_one]

end StrongDesign.Mixed

namespace StrongDesign

variable {n q : ℕ}

theorem circuit_mem_unitary {L : ℕ} (S : Fin L → Edge n) (g : Fin L → UG (Fin q × Fin q)) :
    circuit S g ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ) := by
  unfold circuit
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hx
  obtain ⟨k, rfl⟩ := hx
  exact Mixed.embedGate_mem_unitary (g k).2

end StrongDesign

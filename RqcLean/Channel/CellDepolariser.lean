import RqcLean.Channel.CondExp

/-!
# Depolariser of a set of cells

A register `Z → F` has one letter of the alphabet `F` in every cell `z : Z`; `S` is a spectator. The map `cellDep Q`
replaces the cells of `Q : Finset Z` by the maximally mixed state and leaves the other cells and `S` alone. The average
runs over all configurations `a : Z → F`, of which only the values on `Q` matter; this avoids dependent types. The
configuration `Q.piecewise a x` (`Finset.piecewise`) equals `a` on the cells of `Q` and `x` on the other cells.

## Main results

* `isCondExp_cellDep`: `cellDep Q` is a conditional expectation.
* `cellDep_cellDep`: `cellDep Q ∘ cellDep Q' = cellDep (Q ∪ Q')`.
* `cellDep_apply_piecewise`, `cellDep_apply_of_not`: a matrix in the range of `cellDep Q` is diagonal in the cells of
  `Q` and does not depend on their common value.
* `cellDep_commute_of_actsIn`: the range of `cellDep Q` commutes with every operator that acts on the cells of `Q` only.
* `cellDep_eq_self`: conversely, a matrix with the two properties of the range is fixed.

The proofs are entrywise. All sums are reindexed with the involution that exchanges the values of two configurations on
`Q`. Positivity uses the Kraus form with operators `|c⟩⟨a|` on `Q`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

section Piecewise

variable {Z F : Type*} [DecidableEq Z]

/-- Overwriting the values on `Q` with values that agree with the old ones changes nothing. -/
theorem piecewise_eq_right {Q : Finset Z} {a x : Z → F} (h : ∀ z ∈ Q, a z = x z) : Q.piecewise a x = x := by
  funext z
  by_cases hz : z ∈ Q
  · rw [Finset.piecewise_eq_of_mem _ _ _ hz, h z hz]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hz]

/-- Overwriting first on `Q` and then on `Q'` is the same as overwriting once on `Q ∪ Q'`. -/
theorem piecewise_piecewise_union (Q Q' : Finset Z) (a b x : Z → F) :
    Q'.piecewise b (Q.piecewise a x) = (Q ∪ Q').piecewise (Q'.piecewise b a) x := by
  funext z
  by_cases hz : z ∈ Q <;> by_cases hz' : z ∈ Q' <;> simp [Finset.piecewise, hz, hz']

variable [Fintype Z] [Fintype F]

/-- Exchanging the values of two configurations on `Q` is a bijection, so an average over pairs of a function of
`Q.piecewise b a` is an average over one configuration. -/
theorem sum_sum_piecewise (Q : Finset Z) (f : (Z → F) → ℂ) :
    ∑ a : Z → F, ∑ b : Z → F, f (Q.piecewise b a) = (Fintype.card (Z → F) : ℂ) * ∑ c, f c := by
  have h : ∑ p : (Z → F) × (Z → F), f (Q.piecewise p.2 p.1) = ∑ p : (Z → F) × (Z → F), f p.1 := by
    refine Finset.sum_nbij' (fun p => (Q.piecewise p.2 p.1, Q.piecewise p.1 p.2))
      (fun p => (Q.piecewise p.2 p.1, Q.piecewise p.1 p.2)) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl) <;>
    · rintro ⟨a, b⟩ _
      simp only [Finset.piecewise_idem_left, Finset.piecewise_idem_right, Finset.piecewise_same]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h]
  simp [Finset.mul_sum]

variable [DecidableEq F]

/-- The configurations that agree with `a` on `Q` are obtained from those that agree with `x` on `Q` by overwriting the
values on `Q` with those of `a`. -/
theorem sum_ite_piecewise (Q : Finset Z) (a x : Z → F) (g : (Z → F) → ℂ) :
    ∑ w : Z → F, (if ∀ z ∈ Q, a z = w z then g w else 0) =
      ∑ w : Z → F, if ∀ z ∈ Q, x z = w z then g (Q.piecewise a w) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun w => Q.piecewise x w) (fun w => Q.piecewise a w) ?_ ?_ ?_ ?_ ?_
  · intro w _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun z hz => (Q.piecewise_eq_of_mem x w hz).symm⟩
  · intro w _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun z hz => (Q.piecewise_eq_of_mem a w hz).symm⟩
  · intro w hw
    rw [Finset.piecewise_idem_right, piecewise_eq_right (Finset.mem_filter.1 hw).2]
  · intro w hw
    rw [Finset.piecewise_idem_right, piecewise_eq_right (Finset.mem_filter.1 hw).2]
  · intro w hw
    rw [Finset.piecewise_idem_right, piecewise_eq_right (Finset.mem_filter.1 hw).2]

end Piecewise

variable {Z F S : Type*} [Fintype Z] [DecidableEq Z] [Fintype F] [DecidableEq F] [Fintype S] [DecidableEq S]

/-- `cellDep Q` replaces the cells of `Q` by the maximally mixed state: the entry at `(x, y)` vanishes unless `x = y` on
`Q`, and is then the average over the common value of `x` and `y` on `Q`. -/
def cellDep (Q : Finset Z) :
    Matrix ((Z → F) × S) ((Z → F) × S) ℂ →ₗ[ℂ] Matrix ((Z → F) × S) ((Z → F) × S) ℂ where
  toFun X := Matrix.of fun x y => if ∀ z ∈ Q, x.1 z = y.1 z then
    ((Fintype.card (Z → F) : ℂ))⁻¹ * ∑ a : Z → F, X (Q.piecewise a x.1, x.2) (Q.piecewise a y.1, y.2) else 0
  map_add' X Y := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp [Finset.sum_add_distrib, mul_add]
  map_smul' c X := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]

section Entries

omit [Fintype S] [DecidableEq S]

/-- The entries of `cellDep Q X`. -/
theorem cellDep_apply (Q : Finset Z) (X : Matrix ((Z → F) × S) ((Z → F) × S) ℂ) (x y : (Z → F) × S) :
    cellDep Q X x y = if ∀ z ∈ Q, x.1 z = y.1 z then
      ((Fintype.card (Z → F) : ℂ))⁻¹ * ∑ a : Z → F, X (Q.piecewise a x.1, x.2) (Q.piecewise a y.1, y.2) else 0 := rfl

/-- The range of `cellDep Q` is diagonal in the cells of `Q`. -/
theorem cellDep_apply_of_not (Q : Finset Z) (X : Matrix ((Z → F) × S) ((Z → F) × S) ℂ) {x y : (Z → F) × S}
    (h : ¬ ∀ z ∈ Q, x.1 z = y.1 z) : cellDep Q X x y = 0 := by
  rw [cellDep_apply, ite_eq_right h]

/-- The entries of a matrix in the range of `cellDep Q` do not depend on the common value on `Q`. -/
theorem cellDep_apply_piecewise (Q : Finset Z) (X : Matrix ((Z → F) × S) ((Z → F) × S) ℂ) (a : Z → F)
    {x y : Z → F} (h : ∀ z ∈ Q, x z = y z) (s s' : S) :
    cellDep Q X (Q.piecewise a x, s) (Q.piecewise a y, s') = cellDep Q X (x, s) (y, s') := by
  have h' : ∀ z ∈ Q, Q.piecewise a x z = Q.piecewise a y z := fun z hz => by
    rw [Finset.piecewise_eq_of_mem _ _ _ hz, Finset.piecewise_eq_of_mem _ _ _ hz]
  rw [cellDep_apply, cellDep_apply, ite_eq_left h, ite_eq_left h']
  simp only [Finset.piecewise_idem_right]

omit [DecidableEq F] in
/-- The number of configurations is not zero if there is one. -/
theorem card_config_ne_zero [Nonempty (Z → F)] : (Fintype.card (Z → F) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- A matrix that is diagonal in the cells of `Q` and does not depend on their common value is fixed by `cellDep Q`. -/
theorem cellDep_eq_self [Nonempty (Z → F)] {Q : Finset Z} {X : Matrix ((Z → F) × S) ((Z → F) × S) ℂ}
    (h0 : ∀ x y : (Z → F) × S, (¬ ∀ z ∈ Q, x.1 z = y.1 z) → X x y = 0)
    (h1 : ∀ (a : Z → F) (x y : (Z → F) × S), (∀ z ∈ Q, x.1 z = y.1 z) →
      X (Q.piecewise a x.1, x.2) (Q.piecewise a y.1, y.2) = X x y) : cellDep Q X = X := by
  ext x y
  by_cases h : ∀ z ∈ Q, x.1 z = y.1 z
  · rw [cellDep_apply, ite_eq_left h, Finset.sum_congr rfl fun a _ => h1 a x y h, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ card_config_ne_zero, one_mul]
  · rw [cellDep_apply_of_not Q X h, h0 x y h]

/-- Depolarising `Q'` and then `Q` depolarises `Q ∪ Q'`, if there is a configuration. -/
theorem cellDep_cellDep_aux [Nonempty (Z → F)] (Q Q' : Finset Z) (X : Matrix ((Z → F) × S) ((Z → F) × S) ℂ) :
    cellDep Q (cellDep Q' X) = cellDep (Q ∪ Q') X := by
  ext ⟨x, s⟩ ⟨y, s'⟩
  by_cases h : ∀ z ∈ Q, x z = y z
  · rw [cellDep_apply, ite_eq_left h]
    by_cases h' : ∀ z ∈ Q', x z = y z
    · have hu : ∀ z ∈ Q ∪ Q', x z = y z := fun z hz => (Finset.mem_union.1 hz).elim (h z) (h' z)
      have ha : ∀ a : Z → F, ∀ z ∈ Q', Q.piecewise a x z = Q.piecewise a y z := fun a z hz => by
        simp only [Finset.piecewise, h' z hz]
      rw [cellDep_apply, ite_eq_left hu]
      simp only [cellDep_apply, ite_eq_left (ha _), piecewise_piecewise_union]
      rw [← Finset.mul_sum, sum_sum_piecewise Q' fun c => X ((Q ∪ Q').piecewise c x, s) ((Q ∪ Q').piecewise c y, s'),
        inv_mul_cancel_left₀ card_config_ne_zero]
    · have hu : ¬ ∀ z ∈ Q ∪ Q', x z = y z := fun hu => h' fun z hz => hu z (Finset.mem_union_right _ hz)
      rw [cellDep_apply_of_not _ _ hu, Finset.sum_eq_zero, mul_zero]
      intro a _
      refine cellDep_apply_of_not _ _ fun ha => h' fun z hz => ?_
      by_cases hzQ : z ∈ Q
      · exact h z hzQ
      · have : Q.piecewise a x z = Q.piecewise a y z := ha z hz
        rwa [Finset.piecewise_eq_of_notMem _ _ _ hzQ, Finset.piecewise_eq_of_notMem _ _ _ hzQ] at this
  · have hu : ¬ ∀ z ∈ Q ∪ Q', x z = y z := fun hu => h fun z hz => hu z (Finset.mem_union_left _ hz)
    rw [cellDep_apply_of_not _ _ h, cellDep_apply_of_not _ _ hu]

/-- `cellDep Q` commutes with the adjoint. -/
theorem conjTranspose_cellDep (Q : Finset Z) (X : Matrix ((Z → F) × S) ((Z → F) × S) ℂ) :
    cellDep Q Xᴴ = (cellDep Q X)ᴴ := by
  ext x y
  rw [conjTranspose_apply]
  by_cases h : ∀ z ∈ Q, x.1 z = y.1 z
  · rw [cellDep_apply, cellDep_apply, ite_eq_left h, ite_eq_left fun z hz => (h z hz).symm]
    simp [conjTranspose_apply]
  · rw [cellDep_apply_of_not _ _ h, cellDep_apply_of_not _ _ fun h' => h fun z hz => (h' z hz).symm, star_zero]

end Entries

omit [DecidableEq S] in
/-- `cellDep Q` is linear over its range from the left: `cellDep Q (A' X) = A' (cellDep Q X)` for `A' = cellDep Q A`. -/
theorem cellDep_mul_left (Q : Finset Z) (A X : Matrix ((Z → F) × S) ((Z → F) × S) ℂ) :
    cellDep Q (cellDep Q A * X) = cellDep Q A * cellDep Q X := by
  ext ⟨x, s⟩ ⟨y, s'⟩
  by_cases h : ∀ z ∈ Q, x z = y z
  · have hL : ∀ a : Z → F, (cellDep Q A * X) (Q.piecewise a x, s) (Q.piecewise a y, s') =
        ∑ r : S, ∑ w : Z → F, if ∀ z ∈ Q, x z = w z then
          cellDep Q A (x, s) (w, r) * X (Q.piecewise a w, r) (Q.piecewise a y, s') else 0 := by
      intro a
      rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : ∀ w : Z → F, cellDep Q A (Q.piecewise a x, s) (w, r) * X (w, r) (Q.piecewise a y, s') =
          if ∀ z ∈ Q, a z = w z then
            cellDep Q A (Q.piecewise a x, s) (w, r) * X (w, r) (Q.piecewise a y, s') else 0 := by
        intro w
        by_cases hw : ∀ z ∈ Q, a z = w z
        · rw [ite_eq_left hw]
        · rw [ite_eq_right hw, cellDep_apply_of_not, zero_mul]
          exact fun h' => hw fun z hz => (Q.piecewise_eq_of_mem a x hz).symm.trans (h' z hz)
      rw [Finset.sum_congr rfl fun w _ => h1 w, sum_ite_piecewise Q a x]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : ∀ z ∈ Q, x z = w z
      · rw [ite_eq_left hw, ite_eq_left hw, cellDep_apply_piecewise Q A a hw]
      · rw [ite_eq_right hw, ite_eq_right hw]
    have hR : ∀ (r : S) (w : Z → F), cellDep Q A (x, s) (w, r) * cellDep Q X (w, r) (y, s') =
        (Fintype.card (Z → F) : ℂ)⁻¹ * ∑ a : Z → F, if ∀ z ∈ Q, x z = w z then
          cellDep Q A (x, s) (w, r) * X (Q.piecewise a w, r) (Q.piecewise a y, s') else 0 := by
      intro r w
      by_cases hw : ∀ z ∈ Q, x z = w z
      · rw [cellDep_apply Q X, ite_eq_left fun z hz => (hw z hz).symm.trans (h z hz)]
        simp only [ite_eq_left hw]
        rw [← Finset.mul_sum, mul_left_comm]
      · rw [cellDep_apply_of_not Q A hw]
        simp only [ite_eq_right hw, zero_mul, Finset.sum_const_zero, mul_zero]
    rw [cellDep_apply, ite_eq_left h, Finset.sum_congr rfl fun a _ => hL a, Matrix.mul_apply,
      Fintype.sum_prod_type_right]
    simp only [hR, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
  · rw [cellDep_apply_of_not _ _ h, Matrix.mul_apply]
    refine (Finset.sum_eq_zero fun w _ => ?_).symm
    by_cases hw : ∀ z ∈ Q, x z = w.1 z
    · rw [cellDep_apply_of_not Q X fun h' => h fun z hz => (hw z hz).trans (h' z hz), mul_zero]
    · rw [cellDep_apply_of_not Q A hw, zero_mul]

omit [DecidableEq S] in
/-- `cellDep Q` is linear over its range from the right: `cellDep Q (X B') = (cellDep Q X) B'` for
`B' = cellDep Q B`. -/
theorem cellDep_mul_right (Q : Finset Z) (X B : Matrix ((Z → F) × S) ((Z → F) × S) ℂ) :
    cellDep Q (X * cellDep Q B) = cellDep Q X * cellDep Q B := by
  have h := congrArg conjTranspose (cellDep_mul_left Q Bᴴ Xᴴ)
  rwa [conjTranspose_cellDep Q B, ← conjTranspose_mul, conjTranspose_cellDep, conjTranspose_cellDep,
    ← conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h

omit [DecidableEq S] in
/-- `cellDep Q` preserves the trace. -/
theorem trace_cellDep [Nonempty (Z → F)] (Q : Finset Z) (X : Matrix ((Z → F) × S) ((Z → F) × S) ℂ) :
    (cellDep Q X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [cellDep_apply, implies_true, ite_true]
  rw [← Finset.mul_sum, sum_sum_piecewise Q fun c => X (c, s) (c, s), inv_mul_cancel_left₀ card_config_ne_zero]

omit [Fintype S] in
/-- `cellDep Q` fixes the identity. -/
theorem cellDep_one [Nonempty (Z → F)] (Q : Finset Z) :
    cellDep Q (1 : Matrix ((Z → F) × S) ((Z → F) × S) ℂ) = 1 := by
  refine cellDep_eq_self (fun x y h => Matrix.one_apply_ne fun h' => h fun z _ => by rw [h']) ?_
  rintro a ⟨x, s⟩ ⟨y, s'⟩ h
  by_cases hxy : (x, s) = (y, s')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hxy, Matrix.one_apply_ne]
    intro h'
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    refine hxy (Prod.ext (funext fun z => ?_) h2)
    by_cases hz : z ∈ Q
    · exact h z hz
    · have := congrFun h1 z
      rwa [Finset.piecewise_eq_of_notMem _ _ _ hz, Finset.piecewise_eq_of_notMem _ _ _ hz] at this

/-- Kraus form of `cellDep Q`, with the operators `|c⟩⟨a|` on the cells of `Q`. -/
theorem cellDep_eq_sum_kraus (Q : Finset Z) (X : Matrix ((Z → F) × S) ((Z → F) × S) ℂ) :
    cellDep Q X = (Fintype.card (Z → F) : ℂ)⁻¹ • ∑ a : Z → F, ∑ c : ↥Q → F,
      Matrix.diagonal (fun x : (Z → F) × S => if (fun z : ↥Q => x.1 z) = c then (1 : ℂ) else 0) *
        X.submatrix (fun x => (Q.piecewise a x.1, x.2)) (fun x => (Q.piecewise a x.1, x.2)) *
        (Matrix.diagonal fun x : (Z → F) × S => if (fun z : ↥Q => x.1 z) = c then (1 : ℂ) else 0)ᴴ := by
  ext x y
  rw [cellDep_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.sum_apply, diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, submatrix_apply,
    Pi.star_apply, apply_ite (star : ℂ → ℂ), star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero]
  have hiff : ((fun z : ↥Q => y.1 z) = fun z : ↥Q => x.1 z) ↔ ∀ z ∈ Q, x.1 z = y.1 z :=
    ⟨fun h z hz => (congrFun h ⟨z, hz⟩).symm, fun h => funext fun z => (h z z.2).symm⟩
  have hs : ∀ v : ℂ, (∑ c : ↥Q → F, if (fun z : ↥Q => y.1 z) = c then
      (if (fun z : ↥Q => x.1 z) = c then v else 0) else 0) = if ∀ z ∈ Q, x.1 z = y.1 z then v else 0 := by
    intro v
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    exact if_congr (eq_comm.trans hiff) rfl rfl
  simp only [hs]
  by_cases h : ∀ z ∈ Q, x.1 z = y.1 z
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, Finset.sum_const_zero, mul_zero]

/-- `cellDep Q` maps positive semidefinite matrices to positive semidefinite matrices. -/
theorem posSemidef_cellDep (Q : Finset Z) {X : Matrix ((Z → F) × S) ((Z → F) × S) ℂ} (hX : X.PosSemidef) :
    (cellDep Q X).PosSemidef := by
  rw [cellDep_eq_sum_kraus]
  refine Matrix.PosSemidef.smul (Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_sum _ fun c _ =>
    (hX.submatrix _).mul_mul_conjTranspose_same _) ?_
  exact inv_nonneg.2 (Nat.cast_nonneg _)

/-- **The depolariser of a set of cells is a conditional expectation**, if there is a configuration. -/
theorem isCondExp_cellDep [Nonempty (Z → F)] (Q : Finset Z) : Rqc.IsCondExp (cellDep (F := F) (S := S) Q) where
  idem X := by rw [cellDep_cellDep_aux, Finset.union_self]
  map_one := cellDep_one Q
  map_conjTranspose := conjTranspose_cellDep Q
  posSemidef _ hX := posSemidef_cellDep Q hX
  mul_left := cellDep_mul_left Q
  mul_right := cellDep_mul_right Q
  trace_mul X Y := by
    rw [← trace_cellDep Q (cellDep Q X * Y), cellDep_mul_left, ← cellDep_mul_right, trace_cellDep]

omit [Fintype S] [DecidableEq S] in
/-- **Depolarising `Q'` and then `Q` depolarises `Q ∪ Q'`.** -/
theorem cellDep_cellDep [Nonempty F] (Q Q' : Finset Z) (X : Matrix ((Z → F) × S) ((Z → F) × S) ℂ) :
    cellDep Q (cellDep Q' X) = cellDep (Q ∪ Q') X :=
  cellDep_cellDep_aux Q Q' X

omit [DecidableEq S] in
/-- **The range of `cellDep Q` commutes with operators on `Q`.** An operator `K` acts on the cells of `Q` only if it is
diagonal in the other cells and the spectator (`hK`), with entries that do not depend on them (`hinv`). -/
theorem cellDep_commute_of_actsIn {Q : Finset Z} {K : Matrix ((Z → F) × S) ((Z → F) × S) ℂ}
    (hK : ∀ x y : (Z → F) × S, K x y ≠ 0 → (∀ z ∉ Q, x.1 z = y.1 z) ∧ x.2 = y.2)
    (hinv : ∀ (x y : Z → F) (s s' : S), K (x, s) (Q.piecewise y x, s) = K (Q.piecewise x y, s') (y, s'))
    (X : Matrix ((Z → F) × S) ((Z → F) × S) ℂ) : K * cellDep Q X = cellDep Q X * K := by
  ext ⟨x, s⟩ ⟨y, s'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (Q.piecewise y x, s),
    Finset.sum_eq_single (Q.piecewise x y, s'), hinv x y s s', mul_comm]
  · congr 1
    have h := cellDep_apply_piecewise Q X x (x := Q.piecewise y x) (y := y)
      (fun z hz => Q.piecewise_eq_of_mem y x hz) s s'
    rw [Finset.piecewise_idem_right, Finset.piecewise_same] at h
    exact h.symm
  · rintro ⟨w, r⟩ _ hw
    by_cases h1 : ∀ z ∈ Q, x z = w z
    · by_cases h2 : K (w, r) (y, s') = 0
      · rw [h2, mul_zero]
      · obtain ⟨h3, h4⟩ := hK _ _ h2
        refine (hw (Prod.ext (funext fun z => ?_) h4)).elim
        by_cases hz : z ∈ Q
        · exact (h1 z hz).symm.trans (Q.piecewise_eq_of_mem x y hz).symm
        · exact (h3 z hz).trans (Q.piecewise_eq_of_notMem x y hz).symm
    · rw [cellDep_apply_of_not Q X h1, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · rintro ⟨w, r⟩ _ hw
    by_cases h1 : ∀ z ∈ Q, w z = y z
    · by_cases h2 : K (x, s) (w, r) = 0
      · rw [h2, zero_mul]
      · obtain ⟨h3, h4⟩ := hK _ _ h2
        refine (hw (Prod.ext (funext fun z => ?_) h4.symm)).elim
        by_cases hz : z ∈ Q
        · exact (h1 z hz).trans (Q.piecewise_eq_of_mem y x hz).symm
        · exact (h3 z hz).symm.trans (Q.piecewise_eq_of_notMem y x hz).symm
    · rw [cellDep_apply_of_not Q X h1, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end StrongKDesign

end

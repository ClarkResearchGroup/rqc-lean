import PathGap.Sector.ActionDefs

/-!
# The action of matrix units on a tensor product

For a representation of the matrices on `ℂ^α ⊗ ℂ^β` write `d a b j k` for the operator of `e_{ab} ⊗ e_{jk}`. The
structure `UnitFamily d v L` lists what the fourth-order bound uses: the commutation relations, the adjoints, a unit
vector `v` that is killed by `e_{ab} ⊗ 1` and `1 ⊗ e_{jk}`, and the value `L` of the Casimir operator on `v` and on the
vectors `d a b j k v`.

* `LieRep.casimir_comm`: the Casimir operator commutes with the representation;
* `LieRep.unitFamily`: a representation and an invariant unit eigenvector of the Casimir operator give a `UnitFamily`;
* `UnitFamily.sum_norm`: `∑ ‖d a b j k v‖² = L`;
* `UnitFamily.trace_left`, `UnitFamily.trace_right`: the action of `1 ⊗ e_{jk}` and `e_{ab} ⊗ 1` on the vectors
  `d c e l m v`;
* `UnitFamily.move`: the exchange of the two middle operators in a product of four.
-/

open Matrix Kronecker

noncomputable section

namespace PathGap

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The real part of the inner product. -/
def ip (x y : W) : ℝ := (inner ℂ x y).re

lemma ip_self (x : W) : ip x x = ‖x‖ ^ 2 := by
  have := inner_self_eq_norm_sq (𝕜 := ℂ) x
  simpa [ip] using this

lemma ip_comm (x y : W) : ip x y = ip y x := by
  unfold ip; rw [← inner_conj_symm, Complex.conj_re]

lemma ip_add_left (x y z : W) : ip (x + y) z = ip x z + ip y z := by simp [ip]
lemma ip_add_right (x y z : W) : ip x (y + z) = ip x y + ip x z := by simp [ip]
lemma ip_sub_left (x y z : W) : ip (x - y) z = ip x z - ip y z := by simp [ip]
lemma ip_sub_right (x y z : W) : ip x (y - z) = ip x y - ip x z := by simp [ip]
lemma ip_zero_left (x : W) : ip 0 x = 0 := by simp [ip]
lemma ip_zero_right (x : W) : ip x 0 = 0 := by simp [ip]

lemma ip_smul_left (r : ℝ) (x y : W) : ip ((r : ℂ) • x) y = r * ip x y := by
  simp [ip]

lemma ip_smul_right (r : ℝ) (x y : W) : ip x ((r : ℂ) • y) = r * ip x y := by
  simp [ip]

lemma ip_sum_left {κ : Type*} (s : Finset κ) (f : κ → W) (y : W) : ip (∑ i ∈ s, f i) y = ∑ i ∈ s, ip (f i) y := by
  simp [ip]

lemma ip_sum_right {κ : Type*} (s : Finset κ) (x : W) (f : κ → W) : ip x (∑ i ∈ s, f i) = ∑ i ∈ s, ip x (f i) := by
  simp [ip]

/-- The operators `d a b j k` of the matrix units `e_{ab} ⊗ e_{jk}` and an invariant unit vector `v` of Casimir value
`L`. -/
structure UnitFamily (d : α → α → β → β → W →ₗ[ℂ] W) (v : W) (L : ℝ) : Prop where
  comm : ∀ a b j k c e l m w, d a b j k (d c e l m w) - d c e l m (d a b j k w) =
    (if b = c then if k = l then d a e j m w else 0 else 0) - (if e = a then if m = j then d c b l k w else 0 else 0)
  adj : ∀ a b j k w w', ip (d a b j k w) w' = ip w (d b a k j w')
  left : ∀ j k, ∑ a, d a a j k v = 0
  right : ∀ a b, ∑ j, d a b j j v = 0
  cas : ∑ a, ∑ b, ∑ j, ∑ k, d b a k j (d a b j k v) = (L : ℂ) • v
  cas' : ∀ c e l m, ∑ a, ∑ b, ∑ j, ∑ k, d b a k j (d a b j k (d c e l m v)) = (L : ℂ) • d c e l m v
  norm_v : ‖v‖ = 1

namespace LieRep

/-- The Casimir operator commutes with the representation. -/
theorem casimir_comm (R : LieRep ι W) (X : Matrix ι ι ℂ) (w : W) : R.casimir (R.ρ X w) = R.ρ X (R.casimir w) := by
  have key : ∀ r s, R.casimir (R.ρ (Matrix.single r s 1) w) = R.ρ (Matrix.single r s 1) (R.casimir w) := by
    intro r s
    have hc : ∀ i j x, R.ρ (Matrix.single i j 1) (R.ρ (Matrix.single r s 1) x)
        = R.ρ (Matrix.single r s 1) (R.ρ (Matrix.single i j 1) x)
          + ((if j = r then R.ρ (Matrix.single i s 1) x else 0) - (if s = i then R.ρ (Matrix.single r j 1) x else 0))
              := by
      intro i j x
      rw [← sub_eq_iff_eq_add', ← R.lie]
      by_cases h1 : j = r <;> by_cases h2 : s = i
      · subst h1; subst h2; simp
      · subst h1; simp [h2]
      · subst h2; simp [h1]
      · simp [h1, h2]
    simp only [casimir, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    have h2 : ∀ i j, R.ρ (Matrix.single i j 1) (R.ρ (Matrix.single j i 1) (R.ρ (Matrix.single r s 1) w))
        = R.ρ (Matrix.single r s 1) (R.ρ (Matrix.single i j 1) (R.ρ (Matrix.single j i 1) w))
          + ((if j = r then R.ρ (Matrix.single i s 1) (R.ρ (Matrix.single j i 1) w) else 0)
            - (if s = i then R.ρ (Matrix.single r j 1) (R.ρ (Matrix.single j i 1) w) else 0))
          + ((if i = r then R.ρ (Matrix.single i j 1) (R.ρ (Matrix.single j s 1) w) else 0)
            - (if s = j then R.ρ (Matrix.single i j 1) (R.ρ (Matrix.single r i 1) w) else 0)) := by
      intro i j
      rw [hc j i, map_add, hc i j, map_sub]
      split_ifs <;> simp
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e1 : ∑ i, ∑ j, (if j = r then R.ρ (Matrix.single i s 1) (R.ρ (Matrix.single j i 1) w) else 0)
        = ∑ i, ∑ j, (if s = j then R.ρ (Matrix.single i j 1) (R.ρ (Matrix.single r i 1) w) else 0) := by
      simp
    have e2 : ∑ i, ∑ j, (if s = i then R.ρ (Matrix.single r j 1) (R.ρ (Matrix.single j i 1) w) else 0)
        = ∑ i, ∑ j, (if i = r then R.ρ (Matrix.single i j 1) (R.ρ (Matrix.single j s 1) w) else 0) := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      simp
    rw [e1, e2]; abel
  have hX : X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp [Matrix.smul_single]
  rw [hX]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, key]

/-- The operator of `e_{ab} ⊗ e_{jk}`. -/
def unit (R : LieRep (α × β) W) (a b : α) (j k : β) : W →ₗ[ℂ] W := R.ρ (Matrix.single (a, j) (b, k) 1)

omit [Fintype β] in
lemma one_kron_single (j k : β) : (1 : Matrix α α ℂ) ⊗ₖ Matrix.single j k (1 : ℂ) =
    ∑ a, Matrix.single (a, j) (a, k) 1 := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq, ite_and]
  simp
  split_ifs <;> rfl

omit [Fintype α] in
lemma single_kron_one (a b : α) : Matrix.single a b (1 : ℂ) ⊗ₖ (1 : Matrix β β ℂ) =
    ∑ j, Matrix.single (a, j) (b, j) 1 := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq, ite_and]
  simp
  split_ifs <;> rfl

/-- An invariant unit eigenvector of the Casimir operator gives a `UnitFamily`. -/
theorem unitFamily (R : LieRep (α × β) W) {v : W} {L : ℝ} (hv : ‖v‖ = 1)
    (hA : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ (1 : Matrix β β ℂ)) v = 0)
    (hB : ∀ Y : Matrix β β ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ Y) v = 0)
    (hL : R.casimir v = (L : ℂ) • v) : UnitFamily R.unit v L := by
  have hcas : ∀ w, ∑ a, ∑ b, ∑ j, ∑ k, R.unit b a k j (R.unit a b j k w) = R.casimir w := by
    intro w
    simp only [casimir, LinearMap.sum_apply, LinearMap.comp_apply, Fintype.sum_prod_type, unit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hv⟩
  · intro a b j k c e l m w
    simp only [unit]
    rw [← R.lie, map_sub, LinearMap.sub_apply]
    congr 1
    · by_cases h1 : b = c <;> by_cases h2 : k = l <;> simp [h1, h2]
    · by_cases h1 : e = a <;> by_cases h2 : m = j <;> simp [h1, h2]
  · intro a b j k w w'
    simp only [unit, ip, R.adj, Matrix.conjTranspose_single, star_one]
  · intro j k
    have := hB (Matrix.single j k 1)
    rwa [one_kron_single, map_sum, LinearMap.sum_apply] at this
  · intro a b
    have := hA (Matrix.single a b 1)
    rwa [single_kron_one, map_sum, LinearMap.sum_apply] at this
  · rw [hcas, hL]
  · intro c e l m
    rw [hcas, unit, casimir_comm, hL, map_smul]

end LieRep

namespace UnitFamily

variable {d : α → α → β → β → W →ₗ[ℂ] W} {v : W} {L : ℝ}

/-- `∑ ‖d a b j k v‖² = L`. -/
theorem sum_norm (h : UnitFamily d v L) : ∑ a, ∑ b, ∑ j, ∑ k, ‖d a b j k v‖ ^ 2 = L := by
  simp only [← ip_self, h.adj]
  simp only [← ip_sum_right, h.cas, ip_smul_right]
  simp [ip_self, h.norm_v]

/-- The action of `1 ⊗ e_{jk}` on `d c e l m v`. -/
theorem trace_left (h : UnitFamily d v L) (j k c e l m) : ∑ a, d a a j k (d c e l m v) =
    (if k = l then d c e j m v else 0) - (if m = j then d c e l k v else 0) := by
  have h1 : ∀ a, d a a j k (d c e l m v) = d c e l m (d a a j k v) +
      ((if a = c then if k = l then d a e j m v else 0 else 0) - (if e = a then if m = j then d c a l k v else 0 else
          0)) :=
    fun a => by rw [← h.comm]; abel
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, h.left, map_zero, zero_add]
  simp

/-- The action of `e_{ab} ⊗ 1` on `d c e l m v`. -/
theorem trace_right (h : UnitFamily d v L) (a b c e l m) : ∑ j, d a b j j (d c e l m v) =
    (if b = c then d a e l m v else 0) - (if e = a then d c b l m v else 0) := by
  have h1 : ∀ j, d a b j j (d c e l m v) = d c e l m (d a b j j v) +
      ((if b = c then if j = l then d a e j m v else 0 else 0) - (if e = a then if m = j then d c b l j v else 0 else
          0)) :=
    fun j => by rw [← h.comm]; abel
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, h.right, map_zero, zero_add]
  congr 1
  · by_cases hb : b = c <;> simp [hb]
  · by_cases hb : e = a <;> simp [hb]

/-- Exchange of the two middle operators in a product of four. -/
theorem move (h : UnitFamily d v L) (a b j k c e l m) (x y : W) : ip (d a b j k x) (d c e l m y) =
    ip (d e c m l x) (d b a k j y) + ip x ((if a = c then if j = l then d b e k m y else 0 else 0)
      - (if e = b then if m = k then d c a l j y else 0 else 0)) := by
  rw [h.adj, h.adj e c m l, ← h.comm, ip_sub_right]; ring

end UnitFamily

end PathGap

end

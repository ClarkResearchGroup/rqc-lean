import Designs.Weak.Relative.HigherMoments.Merging.LowerCopy
import RqcLean.Haar.Weingarten.ContractionForm
import RqcLean.Haar.Weingarten.LowDegreeCasimir

/-!
# Removing one copy of a region, summed over all pairs of a row copy and a column copy

Let `B` be a region with `N = q^|B|` configurations. `contractCopy B t α` maps matrices on `t + 1` copies with
reference `α` to matrices on `t` copies. It exchanges copy `0` with copy `u` for the rows and with copy `v` for the
columns, traces out `B` in copy `0`, and divides by `√N`. The other sites of copy `0` and the labels `u` and `v` become
part of the reference.

## Main results

* `posSemidef_contractCopy`: the map preserves positive semidefinite matrices;
* `contractCopy_conj`, `contractCopy_regionCE`, `contractCopy_lowDegree`: it commutes with unitaries on `B` that act on
  all copies, with the averages over regions inside `B`, and with the projection to bounded degree;
* `hsN_contractCopy`: `‖contractCopy X‖²` is the sum over `u` and `v` of the quadratic forms of the contractions of row
  copy `u` with column copy `v`;
* **`le_hsN_contractCopy`**: `(t + 1/2 - s) ‖X‖² ≤ ‖contractCopy X‖²` if `X` has degree at most `s` in `B`;
* **`hsN_contractCopy_le`**: `‖contractCopy X‖² ≤ (t + 3/2) ‖X‖²` if `X` is invariant under unitaries on `B`.

The last two hold for `4 (t + 1)² ≤ N`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten

variable {n q : ℕ}

/-! ## Maps in Kraus form -/

/-- If `A c R = ∑ c', u c c' (R' A c')` for a unitary `u`, then `X ↦ ∑ c, A c X (A c)ᴴ` intertwines the conjugations by
`R` and by `R'`. -/
theorem sum_kraus_conj {I I' κ : Type*} [Fintype I] [Fintype I'] [Fintype κ] [DecidableEq κ] {u : Matrix κ κ ℂ}
    (hu : u ∈ unitaryGroup κ ℂ) (A : κ → Matrix I' I ℂ) (R : Matrix I I ℂ) (R' : Matrix I' I' ℂ)
    (h : ∀ c, A c * R = ∑ c', u c c' • (R' * A c')) (X : Matrix I I ℂ) :
    ∑ c, A c * (R * X * Rᴴ) * (A c)ᴴ = R' * (∑ c, A c * X * (A c)ᴴ) * R'ᴴ := by
  have hu' : ∀ c' c'', ∑ c, u c c' * star (u c c'') = if c'' = c' then 1 else 0 := fun c' c'' => by
    have h1 := congrFun (congrFun (Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hu) c'') c'
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have h2 : ∀ c, A c * (R * X * Rᴴ) * (A c)ᴴ =
      ∑ c', ∑ c'', (u c c' * star (u c c'')) • (R' * A c' * X * (R' * A c'')ᴴ) := by
    intro c
    have h3 : A c * (R * X * Rᴴ) * (A c)ᴴ = (A c * R) * X * (A c * R)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h3, h c, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c'' _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  calc _ = ∑ c, ∑ c', ∑ c'', (u c c' * star (u c c'')) • (R' * A c' * X * (R' * A c'')ᴴ) :=
        Finset.sum_congr rfl fun c _ => h2 c
    _ = ∑ c', ∑ c'', ∑ c, (u c c' * star (u c c'')) • (R' * A c' * X * (R' * A c'')ᴴ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c' _ => Finset.sum_comm
    _ = ∑ c', R' * A c' * X * (R' * A c')ᴴ := by
        refine Finset.sum_congr rfl fun c' _ => ?_
        simp only [← Finset.sum_smul, hu', ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = _ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]

/-! ## The map -/

section Contract

variable (B : Finset (Fin n)) (t : ℕ) (α : Type*)

/-- The reference after the removal of one copy of `B`: the other sites of that copy, the old reference, and the label
of the copy. -/
abbrev ContractRef (q : ℕ) (B : Finset (Fin n)) (t : ℕ) (α : Type*) : Type _ := (↥Bᶜ → Fin q) × (α × Fin (t + 1))

/-- Insert the configuration `c` of `B` into the removed copy. -/
def insertCopy (c : ↥B → Fin q) (x : PReg n q t 0 × ContractRef q B t α) : PReg n q (t + 1) 0 × α :=
  (((splitCopy (regionSplit B) x.2.2.2).symm (c, (x.1.1, x.2.1)), Fin.elim0), x.2.2.1)

variable {B t α}

theorem insertCopy_injective {c c' : ↥B → Fin q} {x x' : PReg n q t 0 × ContractRef q B t α}
    (hs : x.2.2.2 = x'.2.2.2) (h : insertCopy B t α c x = insertCopy B t α c' x') : c = c' ∧ x = x' := by
  obtain ⟨⟨J, z⟩, w, a, u⟩ := x
  obtain ⟨⟨J', z'⟩, w', a', u'⟩ := x'
  obtain rfl : u = u' := hs
  have h1 : (splitCopy (regionSplit B) u).symm (c, (J, w)) = (splitCopy (regionSplit B) u).symm (c', (J', w')) :=
    congrArg (fun y => y.1.1) h
  have h2 : a = a' := congrArg Prod.snd h
  have h3 := (splitCopy (regionSplit B) u).symm.injective h1
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, rfl⟩ := h3
  obtain rfl := h2
  exact ⟨rfl, Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl⟩

theorem exists_insertCopy_eq (u : Fin (t + 1)) (y : PReg n q (t + 1) 0 × α) :
    ∃ (c : ↥B → Fin q) (x : PReg n q t 0 × ContractRef q B t α), x.2.2.2 = u ∧ insertCopy B t α c x = y := by
  let z := splitCopy (regionSplit B) u y.1.1
  refine ⟨z.1, ((z.2.1, Fin.elim0), (z.2.2, (y.2, u))), rfl, Prod.ext (Prod.ext ?_ (Subsingleton.elim _ _)) rfl⟩
  exact (splitCopy (regionSplit B) u).symm_apply_apply y.1.1

variable (B t α) [Fintype α] [DecidableEq α]

/-- **Remove one copy of the region `B`**, in all pairs of a row copy and a column copy. -/
def contractCopy : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q t 0 × ContractRef q B t α) (PReg n q t 0 × ContractRef q B t α) ℂ where
  toFun X := (((√(Fintype.card (↥B → Fin q) : ℝ))⁻¹ : ℝ) : ℂ) •
    ∑ c, X.submatrix (insertCopy B t α c) (insertCopy B t α c)
  map_add' X Y := by
    simp only [Matrix.submatrix_add, Pi.add_apply, Finset.sum_add_distrib, smul_add]
  map_smul' z X := by
    simp only [Matrix.submatrix_smul, Pi.smul_apply, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

omit [Fintype α] [DecidableEq α] in
theorem contractCopy_apply (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ)
    (x y : PReg n q t 0 × ContractRef q B t α) :
    contractCopy B t α X x y = (((√(Fintype.card (↥B → Fin q) : ℝ))⁻¹ : ℝ) : ℂ) *
      ∑ c, X (insertCopy B t α c x) (insertCopy B t α c y) := by
  change ((_ : ℂ) • ∑ c, X.submatrix (insertCopy B t α c) (insertCopy B t α c)) x y = _
  rw [Matrix.smul_apply, Matrix.sum_apply]
  rfl

omit [Fintype α] [DecidableEq α] in
/-- `contractCopy` maps positive semidefinite matrices to positive semidefinite matrices. -/
theorem posSemidef_contractCopy {X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ}
    (hX : X.PosSemidef) : (contractCopy B t α X).PosSemidef := by
  have h1 : (∑ c, X.submatrix (insertCopy B t α c) (insertCopy B t α c)).PosSemidef :=
    Matrix.posSemidef_sum _ fun c _ => hX.submatrix _
  exact h1.smul (Complex.zero_le_real.2 (inv_nonneg.2 (Real.sqrt_nonneg _)))

/-! ## Unitaries on the region -/

/-- The entries of a unitary on `B` in the coordinates `regionSplit B`. -/
theorem embedRegion_regionSplit_symm (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) (c c' : ↥B → Fin q)
    (w w' : ↥Bᶜ → Fin q) : embedRegion B u ((regionSplit B).symm (c, w)) ((regionSplit B).symm (c', w')) =
      u c c' * (1 : Matrix (↥Bᶜ → Fin q) (↥Bᶜ → Fin q) ℂ) w w' := by
  have h : ∀ (c : ↥B → Fin q) (w : ↥Bᶜ → Fin q), restrictB B ((regionSplit B).symm (c, w)) = c ∧
      restrictB Bᶜ ((regionSplit B).symm (c, w)) = w := fun c w =>
    ⟨restrictB_regionSplit_symm B (c, w), restrictB_compl_regionSplit_symm B (c, w)⟩
  have h1 : AgreeOff B ((regionSplit B).symm (c, w)) ((regionSplit B).symm (c', w')) ↔ w = w' := by
    rw [agreeOff_iff_compl, (h c w).2, (h c' w').2]
  simp only [embedRegion, Matrix.of_apply, h1, (h c w).1, (h c' w').1, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- A unitary on `B` in the two notations. -/
theorem embedRegion_eq_embFst (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) :
    embedRegion B u = embFst (regionSplit B) u := by
  ext x y
  obtain ⟨⟨c, w⟩, rfl⟩ := (regionSplit B).symm.surjective x
  obtain ⟨⟨c', w'⟩, rfl⟩ := (regionSplit B).symm.surjective y
  rw [embedRegion_regionSplit_symm, embFst_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Matrix.kroneckerMap_apply]

/-- The entries of `u^{⊗(t+1)}` between configurations with the same label of the removed copy. -/
theorem parRepA_insertCopy (u : UG (↥B → Fin q)) (c c' : ↥B → Fin q) (x x' : PReg n q t 0 × ContractRef q B t α)
    (hs : x.2.2.2 = x'.2.2.2) :
    (parRepA (t + 1) 0 α (regionRep B u) : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ)
        (insertCopy B t α c x) (insertCopy B t α c' x') =
      (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) c c' *
        (parRepA t 0 (ContractRef q B t α) (regionRep B u) :
          Matrix (PReg n q t 0 × ContractRef q B t α) (PReg n q t 0 × ContractRef q B t α) ℂ) x x' := by
  obtain ⟨⟨J, z⟩, w, a, s⟩ := x
  obtain ⟨⟨J', z'⟩, w', a', s'⟩ := x'
  obtain rfl : s = s' := hs
  rw [parRepA_zero_apply, parRepA_zero_apply]
  let f : Fin (t + 1) → ℂ := fun i => (regionRep B u : Matrix (Reg n q) (Reg n q) ℂ)
    ((Fin.cons ((regionSplit B).symm (c, w)) J : Fin (t + 1) → Reg n q) i)
    ((Fin.cons ((regionSplit B).symm (c', w')) J' : Fin (t + 1) → Reg n q) i)
  have h1 : ∏ i, f (Equiv.swap 0 s i) = f 0 * ∏ j : Fin t, f j.succ := by
    rw [Equiv.prod_comp (Equiv.swap 0 s) f, Fin.prod_univ_succ]
  have h2 : f 0 = (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) c c' *
      (1 : Matrix (↥Bᶜ → Fin q) (↥Bᶜ → Fin q) ℂ) w w' := by
    simp only [f, Fin.cons_zero, coe_regionRep, embedRegion_regionSplit_symm]
  have h3 : ∀ j : Fin t, f j.succ = (regionRep B u : Matrix (Reg n q) (Reg n q) ℂ) (J j) (J' j) := fun j => by
    simp only [f, Fin.cons_succ]
  have h4 : (1 : Matrix (ContractRef q B t α) (ContractRef q B t α) ℂ) (w, (a, s)) (w', (a', s)) =
      (1 : Matrix (↥Bᶜ → Fin q) (↥Bᶜ → Fin q) ℂ) w w' * (1 : Matrix α α ℂ) a a' := by
    simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
    split_ifs <;> simp_all
  change (∏ i, f (Equiv.swap 0 s i)) * (1 : Matrix α α ℂ) a a' =
    (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) c c' * ((∏ j : Fin t,
    (regionRep B u : Matrix (Reg n q) (Reg n q) ℂ) (J j) (J' j)) *
      (1 : Matrix (ContractRef q B t α) (ContractRef q B t α) ℂ) (w, (a, s)) (w', (a', s)))
  rw [h1, h2, h4]
  simp only [h3]
  ring

/-- **`contractCopy` intertwines the conjugations by `u^{⊗(t+1)}` and by `u^{⊗t}`** for unitaries `u` on `B`. -/
theorem contractCopy_conj (u : UG (↥B → Fin q))
    (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    contractCopy B t α ((parRepA (t + 1) 0 α (regionRep B u) :
        Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) * X *
        (parRepA (t + 1) 0 α (regionRep B u) : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ)ᴴ) =
      (parRepA t 0 (ContractRef q B t α) (regionRep B u) :
        Matrix (PReg n q t 0 × ContractRef q B t α) (PReg n q t 0 × ContractRef q B t α) ℂ) * contractCopy B t α X *
        (parRepA t 0 (ContractRef q B t α) (regionRep B u) :
          Matrix (PReg n q t 0 × ContractRef q B t α) (PReg n q t 0 × ContractRef q B t α) ℂ)ᴴ := by
  let A : (↥B → Fin q) → Matrix (PReg n q t 0 × ContractRef q B t α) (PReg n q (t + 1) 0 × α) ℂ := fun c =>
    Matrix.of fun x y => if insertCopy B t α c x = y then 1 else 0
  have hA1 : ∀ c (M : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) x y,
      (A c * M) x y = M (insertCopy B t α c x) y := fun c M x y => by
    simp only [A, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hA : ∀ c (M : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ),
      M.submatrix (insertCopy B t α c) (insertCopy B t α c) = A c * M * (A c)ᴴ := fun c M => by
    ext x y
    rw [Matrix.mul_apply]
    simp only [hA1, Matrix.conjTranspose_apply, A, Matrix.of_apply, apply_ite star, star_one, star_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.submatrix_apply]
  have hK : ∀ c, A c * (parRepA (t + 1) 0 α (regionRep B u) :
      Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) =
      ∑ c', (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) c c' • ((parRepA t 0 (ContractRef q B t α) (regionRep B u) :
        Matrix (PReg n q t 0 × ContractRef q B t α) (PReg n q t 0 × ContractRef q B t α) ℂ) * A c') := by
    intro c
    ext x y
    obtain ⟨c₀, x₀, hs, rfl⟩ := exists_insertCopy_eq (B := B) x.2.2.2 y
    rw [hA1, parRepA_insertCopy B t α u c c₀ x x₀ hs.symm, Matrix.sum_apply]
    have h1 : ∀ c' x', (parRepA t 0 (ContractRef q B t α) (regionRep B u) :
        Matrix (PReg n q t 0 × ContractRef q B t α) (PReg n q t 0 × ContractRef q B t α) ℂ) x x' *
          A c' x' (insertCopy B t α c₀ x₀) ≠ 0 → c' = c₀ ∧ x' = x₀ := by
      intro c' x' h
      have h2 := left_ne_zero_of_mul h
      have h3 : A c' x' (insertCopy B t α c₀ x₀) ≠ 0 := right_ne_zero_of_mul h
      rw [parRepA_zero_apply] at h2
      have h4 : x.2 = x'.2 := by
        by_contra hne
        exact right_ne_zero_of_mul h2 (Matrix.one_apply_ne hne)
      have h5 : insertCopy B t α c' x' = insertCopy B t α c₀ x₀ := by
        by_contra hne
        exact h3 (ite_eq_right hne)
      exact insertCopy_injective ((congrArg (fun z => z.2.2) h4).symm.trans hs.symm) h5
    rw [Finset.sum_eq_single c₀]
    · rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_eq_single x₀]
      · simp only [A, Matrix.of_apply, ite_true, mul_one]
      · intro x' _ hx'
        by_contra h
        exact hx' (h1 c₀ x' h).2
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro c' _ hc'
      rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero, smul_zero]
      intro x' _
      by_contra h
      exact hc' (h1 c' x' h).1
    · intro h
      exact absurd (Finset.mem_univ _) h
  change (_ : ℂ) • ∑ c, Matrix.submatrix _ (insertCopy B t α c) (insertCopy B t α c) =
    _ * ((_ : ℂ) • ∑ c, X.submatrix (insertCopy B t α c) (insertCopy B t α c)) * _
  simp only [hA]
  rw [sum_kraus_conj u.2 A _ _ hK X, Matrix.mul_smul, Matrix.smul_mul]

/-- `contractCopy` commutes with the average over a region inside `B`. -/
theorem contractCopy_regionCE {A : Finset (Fin n)} (hA : A ⊆ B)
    (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    contractCopy B t α (regionCE (t + 1) 0 α A X) =
      regionCE t 0 (ContractRef q B t α) A (contractCopy B t α X) :=
  Rqc.map_groupTwirl (haar (↥A → Fin q)) (π := (parRepA (t + 1) 0 α).comp (regionRep A))
    (σ := (parRepA t 0 (ContractRef q B t α)).comp (regionRep A)) (contractCopy B t α) (fun v Y => by
      obtain ⟨u, hu⟩ := exists_regionRep_eq_of_subset hA v
      have h := contractCopy_conj B t α u Y
      rw [hu] at h
      exact h) X

/-- `contractCopy` commutes with the averages over the blocks of a list of regions inside `B`. -/
theorem contractCopy_partCE {L : List (Finset (Fin n))} (hL : ∀ A ∈ L, A ⊆ B)
    (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    contractCopy B t α (partCE (t + 1) α L X) = partCE t (ContractRef q B t α) L (contractCopy B t α X) := by
  induction L generalizing X with
  | nil => rfl
  | cons A L ih =>
    rw [siteTw_partCE_cons (t + 1) α, ih fun A' hA' => hL A' (List.mem_cons_of_mem _ hA'),
      contractCopy_regionCE B t α (hL A List.mem_cons_self), siteTw_partCE_cons t (ContractRef q B t α)]

/-- `contractCopy` commutes with the projection to degree at most `s` in `B`. -/
theorem contractCopy_lowDegree (s : ℕ) (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    contractCopy B t α (Rqc.lowDegree s ((parRepA (t + 1) 0 α).comp (regionRep B)) X) =
      Rqc.lowDegree s ((parRepA t 0 (ContractRef q B t α)).comp (regionRep B)) (contractCopy B t α X) :=
  Rqc.map_lowDegree (π := (parRepA (t + 1) 0 α).comp (regionRep B))
    (σ := (parRepA t 0 (ContractRef q B t α)).comp (regionRep B)) (contractCopy B t α)
    (fun u Y => contractCopy_conj B t α u Y) X

/-! ## Blocks for fixed values of the reference -/

variable {α} in
omit [Fintype α] [DecidableEq α] in
/-- The block of a matrix on `t` copies for two fixed values of the reference. -/
def copiesBlock (t : ℕ) (a b : α) : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ]
    Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ where
  toFun X := Matrix.of fun J K => X ((J, Fin.elim0), a) ((K, Fin.elim0), b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {α} in
omit [Fintype α] [DecidableEq α] in
theorem copiesBlock_apply (t : ℕ) (a b : α) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)
    (J K : Fin t → Reg n q) : copiesBlock t a b X J K = X ((J, Fin.elim0), a) ((K, Fin.elim0), b) := rfl

omit [DecidableEq α] in
/-- A sum over the parallel register with reference, as a sum over the copies and the reference. -/
theorem sum_preg_ref {M : Type*} [AddCommMonoid M] (t : ℕ) (f : PReg n q t 0 × α → M) :
    ∑ x, f x = ∑ a : α, ∑ J : Fin t → Reg n q, f ((J, Fin.elim0), a) := by
  let e : (α × (Fin t → Reg n q)) ≃ PReg n q t 0 × α :=
    { toFun := fun y => ((y.2, Fin.elim0), y.1)
      invFun := fun x => (x.2, x.1.1)
      left_inv := fun _ => rfl
      right_inv := fun x => Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

omit [DecidableEq α] in
/-- The squared norm is the sum of the squared norms of the blocks. -/
theorem hsN_eq_sum_copiesBlock (t : ℕ) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN X = ∑ a : α, ∑ b : α, hsN (copiesBlock t a b X) := by
  rw [Rqc.hsN_eq_sum_prod, Fintype.sum_prod_type, sum_preg_ref]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (Finset.sum_congr rfl fun J _ => sum_preg_ref α t fun y => ‖X ((J, Fin.elim0), a) y‖ ^ 2).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Rqc.hsN_eq_sum_prod, Fintype.sum_prod_type]
  rfl

/-- The blocks of `u^{⊗t} X (u^{⊗t})ᴴ`. -/
theorem copiesBlock_conj (t : ℕ) (a b : α) (u : UG (↥B → Fin q)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    copiesBlock t a b (((parRepA t 0 α).comp (regionRep B) u : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) * X *
        ((parRepA t 0 α).comp (regionRep B) u : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)ᴴ) =
      (embTpowRep t (regionSplit B) u : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) * copiesBlock t a b X *
        (embTpowRep t (regionSplit B) u : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ)ᴴ := by
  have hR : ∀ (J K : Fin t → Reg n q) (a b : α),
      ((parRepA t 0 α).comp (regionRep B) u : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)
        ((J, Fin.elim0), a) ((K, Fin.elim0), b) =
        (embTpowRep t (regionSplit B) u : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) J K *
          (1 : Matrix α α ℂ) a b := by
    intro J K a b
    refine (parRepA_zero_apply t (regionRep B u) _ _).trans ?_
    rw [coe_embTpowRep, ← embedRegion_eq_embFst, Rqc.tpowι_apply]
    rfl
  have h1 : ∀ (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (J : Fin t → Reg n q) (y : PReg n q t 0 × α),
      (((parRepA t 0 α).comp (regionRep B) u : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) * Y)
        ((J, Fin.elim0), a) y =
        ∑ J', (embTpowRep t (regionSplit B) u : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) J J' *
          Y ((J', Fin.elim0), a) y := by
    intro Y J y
    rw [Matrix.mul_apply, sum_preg_ref, Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun J' _ => ?_
      rw [hR, Matrix.one_apply_eq, mul_one]
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun J' _ => ?_
      rw [hR, Matrix.one_apply_ne ha'.symm, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  ext J K
  rw [copiesBlock_apply, Matrix.mul_apply, sum_preg_ref, Finset.sum_eq_single b]
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun K' _ => ?_
    rw [h1, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hR, Matrix.one_apply_eq, mul_one, Matrix.mul_apply]
    rfl
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun K' _ => ?_
    rw [Matrix.conjTranspose_apply, hR, Matrix.one_apply_ne hb'.symm, mul_zero, star_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## The squared norm -/

omit [DecidableEq α] in
/-- **The squared norm of `contractCopy X`** is the sum of the quadratic forms of all contractions of a row copy with a
column copy. -/
theorem hsN_contractCopy (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    hsN (contractCopy B t α X) = ∑ a : α, ∑ b : α, ∑ u : Fin (t + 1), ∑ v : Fin (t + 1),
      Rqc.hsRe (copiesBlock (t + 1) a b X) (regionPairProj (regionSplit B) u v (copiesBlock (t + 1) a b X)) := by
  let e : ((α × Fin (t + 1)) × ((Fin t → Reg n q) × (↥Bᶜ → Fin q))) ≃ PReg n q t 0 × ContractRef q B t α :=
    { toFun := fun y => ((y.2.1, Fin.elim0), (y.2.2, y.1))
      invFun := fun x => (x.2.2, (x.1.1, x.2.1))
      left_inv := fun _ => rfl
      right_inv := fun x => Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl }
  let g : α → Fin (t + 1) → ((Fin t → Reg n q) × (↥Bᶜ → Fin q)) → α → Fin (t + 1) →
      ((Fin t → Reg n q) × (↥Bᶜ → Fin q)) → ℝ := fun a u p b v p' =>
    (Fintype.card (↥B → Fin q) : ℝ)⁻¹ * ‖∑ c, copiesBlock (t + 1) a b X
      ((splitCopy (regionSplit B) u).symm (c, p)) ((splitCopy (regionSplit B) v).symm (c, p'))‖ ^ 2
  have h1 : ∀ a u p b v p', ‖contractCopy B t α X (e ((a, u), p)) (e ((b, v), p'))‖ ^ 2 = g a u p b v p' := by
    intro a u p b v p'
    rw [contractCopy_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    rfl
  have h2 : hsN (contractCopy B t α X) = ∑ a, ∑ u, ∑ p, ∑ b, ∑ v, ∑ p', g a u p b v p' := by
    rw [Rqc.hsN_eq_sum_prod, Fintype.sum_prod_type, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ => ?_
    rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p' _ =>
      h1 a u p b v p'
  rw [h2]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h3 : ∀ u, ∑ p, ∑ b, ∑ v, ∑ p', g a u p b v p' = ∑ b, ∑ v, ∑ p, ∑ p', g a u p b v p' := fun u => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  simp only [h3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hsRe_regionPairProj_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm

/-! ## The two bounds -/

variable {B t α}

/-- **The lower bound on operators of degree at most `s` in `B`.** -/
theorem le_hsN_contractCopy {s : ℕ} (hst : s ≤ t + 1) (hN : 4 * (t + 1) ^ 2 ≤ Fintype.card (↥B → Fin q))
    {X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ}
    (hX : Rqc.lowDegree s ((parRepA (t + 1) 0 α).comp (regionRep B)) X = X) :
    ((t : ℝ) + 1 / 2 - s) * hsN X ≤ hsN (contractCopy B t α X) := by
  rw [hsN_contractCopy, hsN_eq_sum_copiesBlock, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have h1 : Rqc.lowDegree s (embTpowRep (t + 1) (regionSplit B)) (copiesBlock (t + 1) a b X) =
      copiesBlock (t + 1) a b X := by
    rw [← Rqc.map_lowDegree (π := (parRepA (t + 1) 0 α).comp (regionRep B)) (copiesBlock (t + 1) a b)
      (fun u Y => copiesBlock_conj B α (t + 1) a b u Y) X, hX]
  have h2 := le_sum_regionPairProj_of_lowDegree (regionSplit B) hst hN h1
  refine le_trans (le_of_eq ?_) h2
  change _ * Rqc.hsRe _ _ = _
  push_cast
  ring

/-- **The upper bound on operators that are invariant under unitaries on `B`.** -/
theorem hsN_contractCopy_le (hN : 4 * (t + 1) ^ 2 ≤ Fintype.card (↥B → Fin q))
    {X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ} (hX : regionCE (t + 1) 0 α B X = X) :
    hsN (contractCopy B t α X) ≤ ((t : ℝ) + 3 / 2) * hsN X := by
  rw [hsN_contractCopy, hsN_eq_sum_copiesBlock, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have h1 : regionCopiesTwirl (regionSplit B) (copiesBlock (t + 1) a b X) = copiesBlock (t + 1) a b X := by
    refine (Rqc.map_groupTwirl (haar (↥B → Fin q)) (π := (parRepA (t + 1) 0 α).comp (regionRep B))
      (σ := embTpowRep (t + 1) (regionSplit B)) (copiesBlock (t + 1) a b)
      (fun u Y => copiesBlock_conj B α (t + 1) a b u Y) X).symm.trans ?_
    exact congrArg (copiesBlock (t + 1) a b) hX
  have h2 := sum_regionPairProj_le_of_twirl_eq (regionSplit B) t.succ_pos
    ((Nat.mul_le_mul_right _ (by norm_num)).trans hN) h1
  refine h2.trans (le_of_eq ?_)
  change _ = _ * Rqc.hsRe _ _
  push_cast
  ring

end Contract

end StrongKDesign

end

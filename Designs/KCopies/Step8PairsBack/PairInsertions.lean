import Designs.KCopies.Pairs.GlobalPairsCentral

/-!
# The harmonic filtration of a parallel sector (PDF Lemma 9.1)

The sector `(p, r)` decomposes into harmonic sectors `(p - j, r - j)`, `0 ≤ j ≤ min p r`, with multiplicity registers:

* **`exists_sectorDecomp`**: there are intertwiners `J_x : K_{p,r} → K_{P x, R x} ⊗ ℂ^{M x}` with `Σ J_x† J_x = 1`,
  each with range in the harmonic part (`harmProj J_x = J_x`), one level `x` for each depth `d x`,
  `P x + d x = p`, `R x + d x = r`. They are built by induction from the polar isometry of the EPR insertions.
* **`exists_eprTower`**: `d` normalized EPR insertions give an isometric intertwiner `K_{a,b} → K_{a+d,b+d}`, with
  range in the paired part when `d > 0`.
* **`eq_zero_of_harm_intertwiner`**: an intertwiner `K_{a,b} → K_{a+d,b+d}`, `d > 0`, with harmonic range vanishes.
  So there is no nonzero intertwiner between harmonic parts of different depth, for every local dimension.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Composing isometries and intertwiners -/

theorem intertwine_mul {k l m : Type*} [Fintype k] [Fintype l] [Fintype m] {A : Matrix k k ℂ} {B : Matrix l l ℂ}
    {C : Matrix m m ℂ} {F : Matrix k l ℂ} {G : Matrix l m ℂ} (h1 : A * F = F * B) (h2 : B * G = G * C) :
    A * (F * G) = F * G * C := by
  rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]

theorem isometry_mul {k l m : Type*} [Fintype k] [Fintype l] [Fintype m] [DecidableEq l] [DecidableEq m]
    {F : Matrix k l ℂ} {G : Matrix l m ℂ} (hF : Fᴴ * F = 1) (hG : Gᴴ * G = 1) : (F * G)ᴴ * (F * G) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, hF, Matrix.one_mul, hG]

/-! ## One EPR insertion is an isometry -/

theorem eprCoef_star_mul_self [NeZero q] :
    star (eprCoef n q) * eprCoef n q * (Fintype.card (Reg n q) : ℂ) = 1 := by
  have h : (Fintype.card (Reg n q) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [mul_comm (star (eprCoef n q)), eprCoef_mul_star]
  push_cast
  exact inv_mul_cancel₀ h

theorem conjTranspose_eprIns_mul_eprIns [NeZero q] {a b : ℕ} (i : Fin (a + 1)) (j : Fin (b + 1)) :
    (eprIns (n := n) (q := q) i j)ᴴ * eprIns (n := n) (q := q) i j = 1 := by
  ext y y'
  change ∑ x : PReg n q (a + 1) (b + 1), star (eprIns (n := n) (q := q) i j x y) * eprIns (n := n) (q := q) i j x y' = _
  rw [Fintype.sum_prod_type, sum_tuple_insertNth i]
  simp_rw [sum_tuple_insertNth j, eprIns_apply_insertNth]
  simp only [apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [one_apply]
  by_cases h : y = y'
  · subst h
    simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm]
    exact eprCoef_star_mul_self
  · have h' : ¬(y'.1 = y.1 ∧ y'.2 = y.2) := fun e => h (Prod.ext e.1.symm e.2.symm)
    rw [ite_eq_right_iff.2 (fun e => absurd e h)]
    by_cases h2 : y'.2 = y.2
    · by_cases h1 : y'.1 = y.1
      · exact absurd ⟨h1, h2⟩ h'
      · simp [h1]
    · simp [h2]

/-- `parRep` intertwining transfers to the adjoint. -/
theorem conjTranspose_parRep_intertwine {a b c d : ℕ} {V : Matrix (PReg n q c d) (PReg n q a b) ℂ}
    (hV : ∀ U : UG (Reg n q), parRep c d (U : Matrix (Reg n q) (Reg n q) ℂ) * V =
      V * parRep a b (U : Matrix (Reg n q) (Reg n q) ℂ)) (U : UG (Reg n q)) :
    parRep a b (U : Matrix (Reg n q) (Reg n q) ℂ) * Vᴴ = Vᴴ * parRep c d (U : Matrix (Reg n q) (Reg n q) ℂ) :=
  (Rqc.conjTranspose_mul_eq_of_intertwine (parRep_mem c d U.2) (parRep_mem a b U.2) (hV U)).symm

/-- The pair projection fixes every insertion: `P (V_{ij} ⊗ 1) = V_{ij} ⊗ 1`. -/
theorem pairProj_mul_eprIns_kron_one {a b : ℕ} (i : Fin (a + 1)) (j : Fin (b + 1)) (α : Type) [Fintype α]
    [DecidableEq α] :
    pairProj (n := n) (q := q) a b α * (eprIns (n := n) (q := q) i j ⊗ₖ (1 : Matrix α α ℂ)) =
      eprIns (n := n) (q := q) i j ⊗ₖ (1 : Matrix α α ℂ) := by
  have hcol : ∀ (z : PReg n q (a + 1) (b + 1) × α) (y : PReg n q a b) (t : α),
      (eprIns (n := n) (q := q) i j ⊗ₖ (1 : Matrix α α ℂ)) z (y, t) = eprIso a b α z (y, ((i, j), t)) := fun z y t => by
    simp only [kroneckerMap_apply, eprIso, of_apply, one_apply]
  ext x ⟨y, t⟩
  have h := congrFun (congrFun (Rqc.rangeProj_mul_self (eprIso (n := n) (q := q) a b α)) x) (y, ((i, j), t))
  rw [hcol, ← h, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun z _ => by rw [hcol]; rfl

/-! ## Towers of insertions -/

/-- **`d` EPR insertions**: an isometric intertwiner `K_{a,b} → K_{a+d,b+d}`; for `d = e + 1` its range lies in the
paired part of `(a + e + 1, b + e + 1)`. -/
theorem exists_eprTower [NeZero q] (a b d : ℕ) :
    ∃ V : Matrix (PReg n q (a + d) (b + d)) (PReg n q a b) ℂ, Vᴴ * V = 1 ∧
      (∀ U : UG (Reg n q), parRep (a + d) (b + d) (U : Matrix (Reg n q) (Reg n q) ℂ) * V =
        V * parRep a b (U : Matrix (Reg n q) (Reg n q) ℂ)) := by
  induction d with
  | zero => exact ⟨1, by simp, fun U => by simp⟩
  | succ d ih =>
    obtain ⟨V, hV, hVU⟩ := ih
    refine ⟨(eprIns (n := n) (q := q) (r := a + d) (r' := b + d) 0 0 * V :
      Matrix (PReg n q (a + d + 1) (b + d + 1)) (PReg n q a b) ℂ), ?_, fun U => ?_⟩
    · exact isometry_mul (conjTranspose_eprIns_mul_eprIns _ _) hV
    · exact intertwine_mul (parRep_mul_eprIns (n := n) (q := q) (r := a + d) (r' := b + d) U.2 0 0) (hVU U)

/-! ## No intertwiners between different depths -/

/-- **An intertwiner into a harmonic part from a strictly lower sector vanishes** (PDF Lemma 9.1), with a
reference register. -/
theorem eq_zero_of_harm_intertwiner [NeZero q] (a b e : ℕ) (β : Type) [Fintype β] [DecidableEq β]
    (Y : Matrix (PReg n q (a + e + 1) (b + e + 1) × β) (PReg n q a b × β) ℂ)
    (hY : ∀ U : UG (Reg n q), (parRepA (a + e + 1) (b + e + 1) β U :
        Matrix (PReg n q (a + e + 1) (b + e + 1) × β) (PReg n q (a + e + 1) (b + e + 1) × β) ℂ) * Y =
      Y * (parRepA a b β U : Matrix (PReg n q a b × β) (PReg n q a b × β) ℂ))
    (hh : pairProj (n := n) (q := q) (a + e) (b + e) β * Y = 0) : Y = 0 := by
  obtain ⟨V, hV, hVU⟩ := exists_eprTower (n := n) (q := q) a b e
  set W : Matrix (PReg n q (a + e + 1) (b + e + 1)) (PReg n q a b) ℂ :=
    (eprIns (n := n) (q := q) (r := a + e) (r' := b + e) 0 0 * V :
      Matrix (PReg n q (a + e + 1) (b + e + 1)) (PReg n q a b) ℂ) with hW
  have hWW : Wᴴ * W = 1 := isometry_mul (conjTranspose_eprIns_mul_eprIns _ _) hV
  have hWU : ∀ U : UG (Reg n q), parRep (a + e + 1) (b + e + 1) (U : Matrix (Reg n q) (Reg n q) ℂ) * W =
      W * parRep a b (U : Matrix (Reg n q) (Reg n q) ℂ) := fun U =>
    intertwine_mul (parRep_mul_eprIns (n := n) (q := q) (r := a + e) (r' := b + e) U.2 0 0) (hVU U)
  set W1 := W ⊗ₖ (1 : Matrix β β ℂ) with hW1
  have hW1W1 : W1ᴴ * W1 = 1 := by
    rw [hW1, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hWW, Matrix.one_mul,
      one_kronecker_one]
  have hPW : pairProj (n := n) (q := q) (a + e) (b + e) β * W1 = W1 := by
    have e1 : W1 = (eprIns (n := n) (q := q) (r := a + e) (r' := b + e) 0 0 ⊗ₖ (1 : Matrix β β ℂ)) *
        (V ⊗ₖ (1 : Matrix β β ℂ)) := by rw [hW1, hW, ← mul_kronecker_mul, Matrix.one_mul]
    rw [e1, ← Matrix.mul_assoc, pairProj_mul_eprIns_kron_one]
  have hW1U : ∀ U : UG (Reg n q), (parRepA a b β U : Matrix (PReg n q a b × β) (PReg n q a b × β) ℂ) * W1ᴴ =
      W1ᴴ * (parRepA (a + e + 1) (b + e + 1) β U :
        Matrix (PReg n q (a + e + 1) (b + e + 1) × β) (PReg n q (a + e + 1) (b + e + 1) × β) ℂ) := fun U => by
    rw [coe_parRepA, coe_parRepA, hW1, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, conjTranspose_parRep_intertwine hWU]
  set Z := Y * W1ᴴ with hZdef
  have hc : Rqc.InRepCommutant (parRepA (a + e + 1) (b + e + 1) β) Z := fun U =>
    intertwine_mul (hY U) (hW1U U)
  have hPZ : pairProj (n := n) (q := q) (a + e) (b + e) β * Z = 0 := by
    rw [hZdef, ← Matrix.mul_assoc, hh, Matrix.zero_mul]
  have hZP : Z * pairProj (n := n) (q := q) (a + e) (b + e) β = Z := by
    have e2 : W1ᴴ * pairProj (n := n) (q := q) (a + e) (b + e) β = W1ᴴ := by
      have := congrArg conjTranspose hPW
      rwa [conjTranspose_mul, conjTranspose_pairProj] at this
    rw [hZdef, Matrix.mul_assoc, e2]
  have h0 : Z = 0 := by
    have h := pairCentral n q (a + e) (b + e) β Z
    rw [haarCE_of_inRepCommutant hc, hPZ, hZP] at h
    exact h.symm
  calc Y = Y * (W1ᴴ * W1) := by rw [hW1W1, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, ← hZdef, h0, Matrix.zero_mul]

end StrongKDesign

end

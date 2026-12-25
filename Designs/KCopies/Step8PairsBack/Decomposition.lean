import Designs.KCopies.Step8PairsBack.PairInsertions
import Designs.KCopies.Step8PairsBack.Definitions

/-!
# The decomposition of a sector into harmonic parts (PDF Lemma 9.1, completeness)

`Levels p r`: levels `x` of depth `d x`, sector `(P x, R x) = (p - d x, r - d x)` and a multiplicity register `Mu x`.
`SectorDecomp n q p r α`: levels (with `α` inside `Mu`) and intertwiners `J x : K_{p,r} ⊗ α → K_{P x,R x} ⊗ M x` with harmonic range and
`Σ_x J_x† J_x = 1`. **`exists_sectorDecomp`** builds one by induction: the harmonic part `1 - pairProj` stays, and the
paired part is carried to the sector `(p - 1, r - 1)` by the polar isometry of the EPR insertions.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The harmonic projection -/

section Harm

variable (p r : ℕ) (α : Type) [Fintype α] [DecidableEq α]

theorem conjTranspose_harmProj : (harmProj n q p r α)ᴴ = harmProj n q p r α := by
  match p, r with
  | a + 1, b + 1 => simp [harmProj, conjTranspose_pairProj]
  | 0, _ => simp [harmProj]
  | _ + 1, 0 => simp [harmProj]

theorem harmProj_mul_self : harmProj n q p r α * harmProj n q p r α = harmProj n q p r α := by
  match p, r with
  | a + 1, b + 1 =>
    simp [harmProj, Matrix.mul_sub, Matrix.sub_mul, pairProj_mul_self]
  | 0, _ => simp [harmProj]
  | _ + 1, 0 => simp [harmProj]

theorem inRepCommutant_harmProj : Rqc.InRepCommutant (parRepA p r α) (harmProj n q p r α) := by
  intro U
  match p, r with
  | a + 1, b + 1 =>
    simp only [harmProj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    rw [inRepCommutant_pairProj α U]
  | 0, _ => simp [harmProj]
  | _ + 1, 0 => simp [harmProj]

end Harm

/-! ## The decomposition -/

theorem absorb_mul {k l m : Type*} [Fintype k] [Fintype l] {H : Matrix k k ℂ} {F : Matrix k l ℂ} {G : Matrix l m ℂ}
    (h : H * F = F) : H * (F * G) = F * G := by
  rw [← Matrix.mul_assoc, h]

/-- The polar isometry of the EPR insertions carries the sector `(p + 1, r + 1)` to `(p, r)`. -/
theorem polarIso_eprIso_intertwine (p r : ℕ) (α : Type) [Fintype α] [DecidableEq α] (U : UG (Reg n q)) :
    (parRepA p r ((Fin (p + 1) × Fin (r + 1)) × α) U : Matrix (PReg n q p r × ((Fin (p + 1) × Fin (r + 1)) × α))
        (PReg n q p r × ((Fin (p + 1) × Fin (r + 1)) × α)) ℂ) * Rqc.polarIso (eprIso (n := n) (q := q) p r α) =
      Rqc.polarIso (eprIso (n := n) (q := q) p r α) * (parRepA (p + 1) (r + 1) α U :
        Matrix (PReg n q (p + 1) (r + 1) × α) (PReg n q (p + 1) (r + 1) × α) ℂ) :=
  (Rqc.polarIso_mul_eq (parRepA (p + 1) (r + 1) α U).2
    (parRepA p r ((Fin (p + 1) × Fin (r + 1)) × α) U).2 (isSectorIntertwiner_eprIso p r α U)).symm

/-- **The levels of a harmonic filtration** of the sector `(p, r)`: level `x` is the sector
`(P x, R x) = (p - d x, r - d x)` with a multiplicity register `Mu x`; different levels have different depths. The
direct sum of the levels is `⊕_x K_{P x, R x} ⊗ ℂ^{Mu x}`; any reference may be put into `Mu`. -/
structure Levels (p r : ℕ) where
  /-- the levels -/
  L : Type
  [fintypeL : Fintype L]
  [decEqL : DecidableEq L]
  /-- the number of removed pairs -/
  d : L → ℕ
  /-- the sector of a level -/
  P : L → ℕ
  R : L → ℕ
  /-- the multiplicity register of a level, references included -/
  Mu : L → Type
  [fintypeMu : ∀ x, Fintype (Mu x)]
  [decEqMu : ∀ x, DecidableEq (Mu x)]
  hP : ∀ x, P x + d x = p
  hR : ∀ x, R x + d x = r
  d_injective : Function.Injective d

attribute [instance] Levels.fintypeL Levels.decEqL Levels.fintypeMu Levels.decEqMu

/-- A decomposition of the sector `(p, r)` with reference `α` into harmonic sectors: levels together with
intertwiners `J x` with harmonic range and `Σ_x J_x† J_x = 1`. -/
structure SectorDecomp (n q p r : ℕ) (α : Type) [Fintype α] [DecidableEq α] extends Levels p r where
  J : ∀ x, Matrix (PReg n q (P x) (R x) × Mu x) (PReg n q p r × α) ℂ
  intertwine : ∀ x (U : UG (Reg n q)),
    (parRepA (P x) (R x) (Mu x) U : Matrix _ _ ℂ) * J x = J x * (parRepA p r α U : Matrix _ _ ℂ)
  harm : ∀ x, harmProj n q (P x) (R x) (Mu x) * J x = J x
  complete : ∑ x, (J x)ᴴ * J x = 1

/-- The one-level decomposition of a one-sided sector. -/
def SectorDecomp.oneSided {p r : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    (h : harmProj n q p r α = 1) : SectorDecomp n q p r α where
  L := Unit
  d _ := 0
  P _ := p
  R _ := r
  Mu _ := α
  J _ := 1
  hP _ := rfl
  hR _ := rfl
  d_injective _ _ _ := rfl
  intertwine _ _ := (Matrix.mul_one _).trans (Matrix.one_mul _).symm
  harm _ := by rw [h]; exact Matrix.one_mul _
  complete := by simp

/-- One more level: the harmonic part of `(p+1, r+1)` and a decomposition of `(p, r)` for the paired part. -/
def SectorDecomp.step {p r : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (D : SectorDecomp n q p r ((Fin (p + 1) × Fin (r + 1)) × α)) : SectorDecomp n q (p + 1) (r + 1) α where
  L := Option D.L
  d x := x.elim 0 fun y => D.d y + 1
  P x := x.elim (p + 1) D.P
  R x := x.elim (r + 1) D.R
  Mu x := x.elim α D.Mu
  fintypeMu x := match x with
    | none => inferInstanceAs (Fintype α)
    | some y => D.fintypeMu y
  decEqMu x := match x with
    | none => inferInstanceAs (DecidableEq α)
    | some y => D.decEqMu y
  J x := match x with
    | none => (1 - pairProj (n := n) (q := q) p r α :
        Matrix (PReg n q (p + 1) (r + 1) × α) (PReg n q (p + 1) (r + 1) × α) ℂ)
    | some y => (D.J y * Rqc.polarIso (eprIso (n := n) (q := q) p r α) :
        Matrix (PReg n q (D.P y) (D.R y) × D.Mu y) (PReg n q (p + 1) (r + 1) × α) ℂ)
  hP x := by
    cases x with
    | none => rfl
    | some y => exact congrArg (· + 1) (D.hP y)
  hR x := by
    cases x with
    | none => rfl
    | some y => exact congrArg (· + 1) (D.hR y)
  d_injective x y h := by
    cases x with
    | none => cases y with
      | none => rfl
      | some y => exact absurd h (Nat.succ_ne_zero _).symm
    | some x => cases y with
      | none => exact absurd h (Nat.succ_ne_zero _)
      | some y => exact congrArg some (D.d_injective (Nat.succ_injective h))
  intertwine x U := by
    cases x with
    | none => exact inRepCommutant_harmProj (p + 1) (r + 1) α U
    | some y =>
      have h := intertwine_mul (D.intertwine y U) (polarIso_eprIso_intertwine p r α U)
      exact h
  harm x := by
    cases x with
    | none => exact harmProj_mul_self (p + 1) (r + 1) α
    | some y =>
      have h := absorb_mul (G := Rqc.polarIso (eprIso (n := n) (q := q) p r α)) (D.harm y)
      exact h
  complete := by
    have key : ((1 - pairProj (n := n) (q := q) p r α :
          Matrix (PReg n q (p + 1) (r + 1) × α) (PReg n q (p + 1) (r + 1) × α) ℂ))ᴴ * (1 - pairProj p r α) +
      ∑ y, (D.J y * Rqc.polarIso (eprIso (n := n) (q := q) p r α))ᴴ *
        (D.J y * Rqc.polarIso (eprIso (n := n) (q := q) p r α)) = 1 := by
      have h1 : ∑ y, (D.J y * Rqc.polarIso (eprIso (n := n) (q := q) p r α))ᴴ *
          (D.J y * Rqc.polarIso (eprIso (n := n) (q := q) p r α)) = pairProj p r α := by
        have h2 : ∀ y, (D.J y * Rqc.polarIso (eprIso (n := n) (q := q) p r α))ᴴ *
            (D.J y * Rqc.polarIso (eprIso (n := n) (q := q) p r α)) =
            (Rqc.polarIso (eprIso (n := n) (q := q) p r α))ᴴ * ((D.J y)ᴴ * D.J y) * Rqc.polarIso (eprIso (n := n) (q := q) p r α) := fun y => by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        simp only [h2]
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, D.complete, Matrix.mul_one]
        exact Rqc.conjTranspose_polarIso_mul_polarIso _
      rw [h1, conjTranspose_sub, conjTranspose_one, conjTranspose_pairProj, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, pairProj_mul_self, sub_self, sub_zero, sub_add_cancel]
    exact (Fintype.sum_option _).trans key

/-- **Every sector decomposes into harmonic sectors.** -/
theorem exists_sectorDecomp (p r : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    Nonempty (SectorDecomp n q p r α) := by
  induction p generalizing r α with
  | zero => exact ⟨.oneSided α (by simp [harmProj])⟩
  | succ p ih =>
    cases r with
    | zero => exact ⟨.oneSided α (by simp [harmProj])⟩
    | succ r =>
      obtain ⟨D⟩ := ih r ((Fin (p + 1) × Fin (r + 1)) × α)
      exact ⟨D.step⟩

/-- There are at most `min p r + 1` levels. -/
theorem Levels.card_le {p r : ℕ} (D : Levels p r) : Fintype.card D.L ≤ min p r + 1 := by
  have h : ∀ x, D.d x < min p r + 1 := fun x => by
    have h1 := D.hP x
    have h2 := D.hR x
    omega
  have hinj : Function.Injective fun x => (⟨D.d x, h x⟩ : Fin (min p r + 1)) := fun x y e =>
    D.d_injective (Fin.mk.inj e)
  simpa using Fintype.card_le_of_injective _ hinj

end StrongKDesign

end

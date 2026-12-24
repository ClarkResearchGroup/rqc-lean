import PathGap.Layer
import PathGap.Qubit.Statement
import RqcLean.Haar.Weingarten.Casimir
import RqcLean.Haar.Weingarten.LieIndex
import RqcLean.Matrix.PauliLabelGraph
import RqcLean.Matrix.Weyl

/-!
# Qubits: definitions for the comparison of Haar and Clifford layers

The definitions follow Sections 3, 5 and 6 of Z. Dong and X. Fan, arXiv:2609.40164. They are used in proofs only; the
final statements are in `PathGap/Qubit/Statement.lean`.

## Main definitions

* `PauliSystem n V`: a finite family of projections `F p` on a Hilbert space `V`, indexed by the labels of `n`-qubit
  Pauli strings, and isometries `C r` that permute them by transvections. In the application `V` is the space
  `Op n 2 t`, `1 - F p` is the average over conjugation by `exp (i θ P)^{⊗t}`, and `C r` is conjugation by
  `exp (i π R / 4)^{⊗t}`. The fields are the properties that the general argument uses;
* `PauliSystem.cliffFix ℓ`, `PauliSystem.haarFix ℓ`: the vectors fixed by a Clifford layer and by a Haar layer, and
  `fixProj`, the orthogonal projection onto a subspace;
* `PauliSystem.H`, `PauliSystem.T`: the sum of the `F p`, and the map `f ↦ ∑ p, f p • F p u` on functions of labels;
* `OnBlock ℓ`: the labels supported on one block of the completed layer, in which the idle sites are blocks as well;
* `PauliSystem.pairDefect`: the sum of `F p ∘ F q` over the pairs of distinct commuting labels;
* `edgeAvg i`, `layerAvg ℓ`: the averages over a Clifford edge and a Clifford layer on real functions of labels;
* `word a b`: the function `2 ^ (-(b - a))` on the nonzero labels supported on the sites `a, …, b - 1`;
* `LabelGap n c`, `LayerForm n c`: the two statements about functions of labels from which the bound `c` on the norm
  of the product of the Haar layers follows; `LabelCertificate n c` is a sufficient condition for the second one;
* `hPauli`, `quarter`, `quarterConj`, `axisFix`, `defectL`: the operators that make `Op n 2 t` a `PauliSystem`.

The proof for `n ≥ 16` does not use `PauliSystem.pairDefect`, `JointForm` and `casimirSpace`. They are meant for the
shorter chains, which are not treated here.
-/

open Matrix Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit

/-! ## Labels on edges and layers -/

/-- The label `p` is supported on the sites `i, i + 1`. -/
def OnEdge {n : ℕ} (i : Fin (n - 1)) (p : PauliLabel n) : Prop := ∀ k, k ≠ siteL i → k ≠ siteR i → p k = 0

/-- The label `p` is supported on an edge `(i, i + 1)` with `i % 2 = ℓ`. -/
def OnLayer {n : ℕ} (ℓ : ℕ) (p : PauliLabel n) : Prop := ∃ i : Fin (n - 1), i.1 % 2 = ℓ ∧ OnEdge i p

/-- The label `p` is supported on the site `k`. -/
def OnSite {n : ℕ} (k : Fin n) (p : PauliLabel n) : Prop := ∀ j, j ≠ k → p j = 0

/-- The site `k` lies on no edge `(i, i + 1)` with `i % 2 = ℓ`. -/
def IsIdle {n : ℕ} (ℓ : ℕ) (k : Fin n) : Prop := ∀ i : Fin (n - 1), i.1 % 2 = ℓ → k ≠ siteL i ∧ k ≠ siteR i

/-- The label `p` is supported on one block of the completed layer `ℓ`: an edge `(i, i + 1)` with `i % 2 = ℓ`, or a site
that lies on no such edge. -/
def OnBlock {n : ℕ} (ℓ : ℕ) (p : PauliLabel n) : Prop := OnLayer ℓ p ∨ ∃ k, IsIdle ℓ k ∧ OnSite k p

/-! ## The abstract system -/

/-- Projections `F p` and isometries `C r`, indexed by the labels of `n`-qubit Pauli strings, with the covariance,
commutation and triangle properties of the defects of the Pauli rotations. -/
structure PauliSystem (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- the quarter rotation about `r` -/
  C : PauliLabel n → V →ₗ[ℂ] V
  /-- the defect of the average over the rotations about `p` -/
  F : PauliLabel n → V →ₗ[ℂ] V
  inner_C : ∀ r x y, inner ℂ (C r x) (C r y) = inner ℂ x y
  F_proj : ∀ p, (F p).IsSymmetricProjection
  F_zero : F 0 = 0
  /-- a vector fixed by all rotations about `r` is fixed by the quarter rotation -/
  C_of_F : ∀ r x, F r x = 0 → C r x = x
  cov : ∀ r p x, C r (F p x) = F (transvection r p) (C r x)
  comm : ∀ p q, sympl p q = 0 → ∀ x, F p (F q x) = F q (F p x)
  triangle : ∀ p q, sympl p q = 1 → ∀ x,
    5 / 4 * (inner ℂ x (F p x + F q x + F (p + q) x)).re ≤ ‖F p x + F q x + F (p + q) x‖ ^ 2

section Abstract

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The orthogonal projection onto a subspace, as a linear map. -/
def fixProj [FiniteDimensional ℂ V] (S : Submodule ℂ V) : V →ₗ[ℂ] V := S.starProjection.toLinearMap

namespace PauliSystem

variable (S : PauliSystem n V)

/-- The vectors fixed by the quarter rotations about the labels in `A`. -/
def cliffFixOn (A : Set (PauliLabel n)) : Submodule ℂ V where
  carrier := {x | ∀ r ∈ A, S.C r x = x}
  add_mem' {x y} hx hy r hr := by rw [map_add, hx r hr, hy r hr]
  zero_mem' r _ := map_zero _
  smul_mem' c x hx r hr := by rw [map_smul, hx r hr]

/-- The vectors fixed by all rotations about the labels in `A`. -/
def haarFixOn (A : Set (PauliLabel n)) : Submodule ℂ V where
  carrier := {x | ∀ p ∈ A, S.F p x = 0}
  add_mem' {x y} hx hy p hp := by rw [map_add, hx p hp, hy p hp, add_zero]
  zero_mem' p _ := map_zero _
  smul_mem' c x hx p hp := by rw [map_smul, hx p hp, smul_zero]

/-- The vectors fixed by the quarter rotations about the labels of the layer `ℓ`. -/
def cliffFix (ℓ : ℕ) : Submodule ℂ V := S.cliffFixOn {r | OnLayer ℓ r}

/-- The vectors fixed by all rotations about the labels of the layer `ℓ`. -/
def haarFix (ℓ : ℕ) : Submodule ℂ V := S.haarFixOn {p | OnLayer ℓ p}

/-- The vectors fixed by both Clifford layers. -/
def cliffAll : Submodule ℂ V := S.cliffFix 0 ⊓ S.cliffFix 1

/-- The vectors fixed by both Haar layers. -/
def haarAll : Submodule ℂ V := S.haarFix 0 ⊓ S.haarFix 1

/-- The Pauli defect `∑ p, F p`. -/
def H : V →ₗ[ℂ] V := ∑ p, S.F p

open Classical in
/-- The sum of `F p ∘ F q` over the ordered pairs of distinct commuting labels. The label `0` does not contribute. -/
def pairDefect : V →ₗ[ℂ] V := ∑ p, ∑ q, if p ≠ q ∧ sympl p q = 0 then S.F p ∘ₗ S.F q else 0

/-- The map `f ↦ ∑ p, f p • F p u` on real functions of labels. -/
def T (u : V) (f : PauliLabel n → ℝ) : V := ∑ p, (f p : ℂ) • S.F p u

/-- `‖P₁ P₀ - Π‖ ≤ c` for the projections onto the vectors fixed by the Clifford layers. -/
def CliffordBound [FiniteDimensional ℂ V] (c : ℝ) : Prop :=
  ∀ x, ‖fixProj (S.cliffFix 1) (fixProj (S.cliffFix 0) x) - fixProj S.cliffAll x‖ ≤ c * ‖x‖

/-- `‖Q₁ Q₀ - G‖ ≤ c` for the projections onto the vectors fixed by the Haar layers. -/
def HaarBound [FiniteDimensional ℂ V] (c : ℝ) : Prop :=
  ∀ x, ‖fixProj (S.haarFix 1) (fixProj (S.haarFix 0) x) - fixProj S.haarAll x‖ ≤ c * ‖x‖

end PauliSystem

end Abstract

/-! ## Functions of labels -/

section Labels

variable {n : ℕ}

/-- The label `p` with its entries on the sites `i, i + 1` replaced by `w`. -/
def setEdge (i : Fin (n - 1)) (p : PauliLabel n) (w : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) : PauliLabel n :=
  Function.update (Function.update p (siteL i) w.1) (siteR i) w.2

/-- The average over the Clifford group of the edge `i`: a nonzero restriction to the edge is replaced by the mean over
the 15 nonzero ones. -/
def edgeAvg (i : Fin (n - 1)) (f : PauliLabel n → ℝ) : PauliLabel n → ℝ := fun p =>
  if p (siteL i) = 0 ∧ p (siteR i) = 0 then f p
  else (∑ w : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2), if w = 0 then 0 else f (setEdge i p w)) / 15

/-- The composition of the averages over the edges `(i, i + 1)` with `i % 2 = ℓ`. -/
def layerAvg (ℓ : ℕ) (f : PauliLabel n → ℝ) : PauliLabel n → ℝ :=
  ((List.finRange (n - 1)).filter fun i => i.1 % 2 = ℓ).foldr (fun i g => edgeAvg i g) f

open Classical in
/-- The value `2 ^ (-(b - a))` on the nonzero labels supported on the sites `a ≤ k < b`, and `0` on the other labels. -/
def word (a b : ℕ) (p : PauliLabel n) : ℝ :=
  if p ≠ 0 ∧ ∀ k : Fin n, p k ≠ 0 → a ≤ k.1 ∧ k.1 < b then (2 : ℝ)⁻¹ ^ (b - a) else 0

/-- The number of nonzero labels, `4 ^ n - 1`. -/
def numLabels (n : ℕ) : ℝ := (4 : ℝ) ^ n - 1

/-- The Clifford bound on functions of nonzero labels with sum zero. -/
def LabelGap (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : PauliLabel n → ℝ, f 0 = 0 → ∑ p, f p = 0 → layerAvg 0 f = f → ∑ p, layerAvg 1 f p ^ 2 ≤ c ^ 2 * ∑ p, f p ^ 2

/-- `14 d (d - 1) / ((d - 2) (d - 8))` with `d = 2 ^ n`: the number `N² L / m₊` of (6.3) in the paper. -/
def certConst (n : ℕ) : ℝ := 14 * 2 ^ n * (2 ^ n - 1) / ((2 ^ n - 2) * (2 ^ n - 8))

/-- `X` minus its mean over the nonzero labels, and `0` at the label `0`. -/
def centered (X : PauliLabel n → ℝ) : PauliLabel n → ℝ := fun p =>
  if p = 0 then 0 else X p - (∑ q, X q) / numLabels n

/-- The quadratic form on functions of labels whose positivity gives the bound `c` for the Haar layers. The functions
are fixed by the average over the layer `0` and vanish on the labels of its edges and of its idle sites. -/
def LayerForm (n : ℕ) (c : ℝ) : Prop :=
  ∀ X : PauliLabel n → ℝ, X 0 = 0 → layerAvg 0 X = X → (∀ p, OnBlock 0 p → X p = 0) →
    (1 - c ^ 2) * certConst n * (∑ p, X p) ^ 2 ≤
      numLabels n ^ 2 * (c ^ 2 * ∑ p, centered X p ^ 2 - ∑ p, layerAvg 1 (centered X) p ^ 2)

/-- A weight `x` of mass one on the labels of the edges of the layer `0`, and a solution `z` of
`(c² - p₀ p₁) z = x - 1/N` for which `(1 - c²) (N² L / m₊) ⟨z, x - 1/N⟩ ≤ 1`. -/
def LabelCertificate (n : ℕ) (c : ℝ) : Prop :=
  ∃ x z : PauliLabel n → ℝ, x 0 = 0 ∧ (∀ p, x p ≠ 0 → OnLayer 0 p) ∧ ∑ p, x p = 1 ∧ z 0 = 0 ∧ ∑ p, z p = 0 ∧
    layerAvg 0 z = z ∧ (∀ p, p ≠ 0 → c ^ 2 * z p - layerAvg 0 (layerAvg 1 z) p = x p - (numLabels n)⁻¹) ∧
    (1 - c ^ 2) * certConst n * ∑ p, z p * x p ≤ 1

/-- The function `X` is invariant under the transvections of the blocks of the completed layer `ℓ`. -/
def BlockInvariant (ℓ : ℕ) (X : PauliLabel n → ℝ) : Prop := ∀ r, OnBlock ℓ r → ∀ p, X (transvection r p) = X p

/-- The normalised Fourier transform `(F f) p = 2 ^ (-n) ∑ q, (-1) ^ (sympl p q) f q`. -/
def fourier (f : PauliLabel n → ℝ) : PauliLabel n → ℝ := fun p => (∑ q, sgn (sympl p q) * f q) / 2 ^ n

/-- `c ⟨f, f'⟩ + c ⟨g, g'⟩ - ⟨f, g'⟩ - ⟨g, f'⟩` for the pairing `⟨f, g⟩ = ∑ p, f p * g p`. -/
def crossForm (c : ℝ) (f g f' g' : PauliLabel n → ℝ) : ℝ :=
  c * ∑ p, f p * f' p + c * ∑ p, g p * g' p - ∑ p, f p * g' p - ∑ p, g p * f' p

/-- The joint form of the two completed layers. `R` and `S` are the bounds on the two nonconstant eigenvalues of `T* T`,
on the eigenspaces `(1 - F) / 2` and `(1 + F) / 2` of the Fourier transform. -/
def JointForm (n : ℕ) (c R S : ℝ) : Prop :=
  ∀ X Y : PauliLabel n → ℝ, X 0 = 0 → Y 0 = 0 → BlockInvariant 0 X → BlockInvariant 1 Y →
    (∀ p, OnBlock 0 p → X p = 0) → (∀ p, OnBlock 1 p → Y p = 0) →
    0 ≤ c * (∑ p, X p) ^ 2 + c * (∑ p, Y p) ^ 2 - 2 * (∑ p, X p) * ∑ p, Y p +
      (crossForm c (centered X) (centered Y) (centered X) (centered Y) -
        crossForm c (centered X) (centered Y) (fourier (centered X)) (fourier (centered Y))) / (2 * R) +
      (crossForm c (centered X) (centered Y) (centered X) (centered Y) +
        crossForm c (centered X) (centered Y) (fourier (centered X)) (fourier (centered Y))) / (2 * S)

end Labels

/-! ## The operators on `t` copies -/

section Operators

variable {n : ℕ}

/-- The Hermitian Pauli string with label `p`: `X Z` is multiplied by `i` at every site where it occurs. -/
def hPauli (p : PauliLabel n) : Matrix (Reg n 2) (Reg n 2) ℂ :=
  Complex.I ^ (Finset.univ.filter fun k => p k = (1, 1)).card • pauliStr (q := 2) p

/-- The quarter rotation `exp (i π P / 4) = (1 + i P) / √2`. -/
def quarter (p : PauliLabel n) : Matrix (Reg n 2) (Reg n 2) ℂ :=
  ((√2 : ℝ) : ℂ)⁻¹ • (1 + Complex.I • hPauli p)

/-- Conjugation by the quarter rotation on `t` copies; the identity for the label `0`. -/
def quarterConj (t : ℕ) (p : PauliLabel n) : Op n 2 t →ₗ[ℂ] Op n 2 t where
  toFun X := tpowι t (quarter p) * X * (tpowι t (quarter p))ᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The operators that commute with `∑ c, P_c`, the sum of the copies of the Pauli string `P` with label `p`. They are
the operators fixed by conjugation with `exp (i θ P)^{⊗t}` for all `θ`. -/
def axisFix (t : ℕ) (p : PauliLabel n) : Submodule ℂ (Op n 2 t) where
  carrier := {X | Rqc.Weingarten.lieActι t (hPauli p) * X = X * Rqc.Weingarten.lieActι t (hPauli p)}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  zero_mem' := by simp
  smul_mem' c X hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [Matrix.mul_smul, Matrix.smul_mul, hX]

/-- The projection onto the Hilbert–Schmidt orthogonal complement of `axisFix t p`, on vectorised operators. -/
def defectL (t : ℕ) (p : PauliLabel n) :
    EuclideanSpace ℂ ((Fin t → Reg n 2) × (Fin t → Reg n 2)) →ₗ[ℂ]
      EuclideanSpace ℂ ((Fin t → Reg n 2) × (Fin t → Reg n 2)) :=
  LinearMap.id - fixProj ((axisFix t p).map (vecE (ι := Fin t → Reg n 2)).toLinearMap)

/-- The eigenspace of the Casimir operator of `U(2 ^ n)` for the eigenvalue `L`, on vectorised operators. -/
def casimirSpace (t : ℕ) (L : ℝ) :
    Submodule ℂ (EuclideanSpace ℂ ((Fin t → Reg n 2) × (Fin t → Reg n 2))) :=
  Submodule.map (vecE (ι := Fin t → Reg n 2)).toLinearMap
    (LinearMap.ker (Rqc.Weingarten.casimirL - (L : ℂ) • LinearMap.id))

/-- The exchange of the sites `k` and `n - 1 - k` on labels. -/
def revLabel (p : PauliLabel n) : PauliLabel n := fun k => p k.rev

end Operators

end PathGap.Qubit

end

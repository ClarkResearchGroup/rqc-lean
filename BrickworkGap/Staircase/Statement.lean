import Mathlib

/-!
# Section 3 of arXiv 2411.13739 (bounding the staircase by a single gate): statements

Paper numbering (shared counter, see `BrickworkGap/paper/numbering.txt`); line numbers refer to
`BrickworkGap/paper/main.tex`. This file imports only Mathlib. Proofs: `BrickworkGap/Staircase/Proof.lean`.

## Abstract setting

Section 3 uses only the following facts about the gate moment operators `G_i` (gate on sites
`i, i+1`, `1 ≤ i < N`) and the projectors `Π_i` onto the span of permutation states uniform on the
first `i` sites (`1 ≤ i ≤ N + 1`, `Π_{N+1} = 0`), all acting on the permutation space `V`:
* all are orthogonal projections, `Π_1 = 1`, `Π_{N+1} = 0`;
* `Π_i Π_j = Π_j` for `i ≤ j` (Lemma 12, first item);
* `G_i Π_j = Π_j` for `i < j` (Lemma 12, second item; `Π_j G_i = Π_j` follows by taking adjoints);
* `G_i Π_j = Π_j G_i` for `i > j` (the gate acts on sites disjoint from the first `j`). The paper uses
  this in Corollary 14 and Lemma 15 without stating it.

`Staircase V` packages these as hypotheses. Instantiating them for the actual moment operators is a
separate step (the gate restricted to `V` is the orthogonal projection onto the span of the
permutation states with `σ_i = σ_{i+1}`).

We write `U i` for `Π_i`. Operators are continuous linear maps with the operator norm, which is the
spectral norm `‖·‖_∞` of the paper.

## Corrections relative to the paper

* Lemma 15: the regrouped product at L437 ends in `K_j = Π_j G_j Π_j`, whose norm is `1`, not
  `λ_j`; the bound is right because `K_j (1 - Π_{j+1}) = K_j - Π_{j+1}` has norm `λ_j`.
* Lemma 17: Theorem 56 cannot be applied with the block `P_N = Π_N` included, since
  `‖P_N T P_N‖ = 1`. We bound only eigenvalues `c ≠ 1`; their eigenvectors are killed by `Π_N`, so
  only the blocks `P_1, …, P_{N-1}` enter.
* Theorem 56: the subgradient argument at L1286–1297 is not a proof. The statement is true (with
  "largest eigenvalue of `A`" read as its spectral radius, which for the nonnegative `A` is its
  Perron root, and "largest eigenvalue of `T`" as the largest modulus).
* The matrix displayed in eq. (aformat), L456–465, is the transpose of the bound of Corollary 16
  (and has one row and column too many). `stairBound` below follows Corollary 16; a matrix and its
  transpose have the same eigenvalues.
* Theorem 19 has no hypothesis `λ ≤ 1/2` although Section 3 assumes it (L454); it holds without
  it, because for `λ ≥ 1/2` the right-hand side is at least `1`.
-/

open scoped NNReal ENNReal

noncomputable section

namespace BrickworkGap

/-- Gates `G i` (`1 ≤ i < N`) and uniform-state projectors `U i = Π_i` (`1 ≤ i ≤ N + 1`) of an
`N`-site staircase, with the relations of Lemma 12 and the commutation of disjoint-support
operators. Values outside these ranges are unconstrained except for being orthogonal projections. -/
structure Staircase (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    where
  /-- Number of sites. -/
  N : ℕ
  /-- `G i`: moment operator of the gate on sites `i, i+1`. -/
  G : ℕ → V →L[ℂ] V
  /-- `U i = Π_i`: projector onto the span of permutation states uniform on the first `i` sites. -/
  U : ℕ → V →L[ℂ] V
  G_idem : ∀ i, IsIdempotentElem (G i)
  G_sa : ∀ i, IsSelfAdjoint (G i)
  U_idem : ∀ i, IsIdempotentElem (U i)
  U_sa : ∀ i, IsSelfAdjoint (U i)
  U_one : U 1 = 1
  U_last : U (N + 1) = 0
  /-- Lemma 12, first item: `Π_i Π_j = Π_j` for `i ≤ j`. -/
  U_nested : ∀ i j, 1 ≤ i → i ≤ j → j ≤ N + 1 → U i * U j = U j
  /-- Lemma 12, second item: `G_i Π_j = Π_j` for `i < j`. -/
  G_absorb : ∀ i j, 1 ≤ i → i < j → j ≤ N → G i * U j = U j
  /-- Gates to the right of the first `j` sites commute with `Π_j`. -/
  G_comm : ∀ i j, 1 ≤ j → j < i → i < N → G i * U j = U j * G i

namespace Staircase

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (D : Staircase V)

/-- `P_i = Π_i - Π_{i+1}` (L354). -/
def P (i : ℕ) : V →L[ℂ] V := D.U i - D.U (i + 1)

/-- `K_i = Π_i G_i Π_i` (L358). -/
def K (i : ℕ) : V →L[ℂ] V := D.U i * D.G i * D.U i

/-- `λ_i = ‖P_i G_i P_i‖_∞` (L355). -/
def lam (i : ℕ) : ℝ := ‖D.P i * D.G i * D.P i‖

/-- `μ_i = ‖(I - Π_i) G_i Π_i‖_∞` (L356). -/
def mu (i : ℕ) : ℝ := ‖(1 - D.U i) * D.G i * D.U i‖

/-- Partial staircase `T_j = G_j G_{j-1} ⋯ G_1` (`G_1` acts first; L400). -/
def partialStair : ℕ → V →L[ℂ] V
  | 0 => 1
  | j + 1 => D.G (j + 1) * partialStair j

/-- The staircase transfer matrix `T = T_{N-1} = G_{N-1} ⋯ G_1`. -/
def T : V →L[ℂ] V := D.partialStair (D.N - 1)

/-- Block norms `s_{ij} = ‖P_i T P_j‖_∞` (L402). -/
def s (i j : ℕ) : ℝ := ‖D.P i * D.T * D.P j‖

end Staircase

/-- A complete family of mutually orthogonal orthogonal projections. -/
def IsCompleteOrthogonal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {ι : Type*} [Fintype ι] (P : ι → V →L[ℂ] V) : Prop :=
  (∀ i, IsIdempotentElem (P i) ∧ IsSelfAdjoint (P i)) ∧ (∀ i j, i ≠ j → P i * P j = 0) ∧
    ∑ i, P i = 1

/-- The matrix of block norms `A_{ij} = ‖P_i T P_j‖_∞` of Theorem 56. -/
def blockNormMatrix {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {ι : Type*} (P : ι → V →L[ℂ] V) (T : V →L[ℂ] V) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ((‖P i * T * P j‖ : ℝ) : ℂ)

/-- The `n × n` bound matrix of Corollary 16 (0-indexed): `μ` on the superdiagonal, `λ μ^{i-j}` on
and below the diagonal, `0` elsewhere. The paper displays its transpose (eq. aformat). -/
def stairBound (n : ℕ) (lb μ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if (j : ℕ) = i + 1 then (μ : ℂ) else if j ≤ i then ((lb * μ ^ ((i : ℕ) - j) : ℝ) : ℂ) else 0

/-! ### Statements -/

/-- Lemma 12 (second item, other side) and **Corollary 14** (L391–398): `Π_j G_i = Π_j` for `i < j`;
`P_j G_i = G_i P_j = P_j` for `i < j`; `P_j G_i = G_i P_j` for `i > j + 1`. -/
def Corollary14 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (D : Staircase V) (i j : ℕ), 1 ≤ i → 1 ≤ j → j ≤ D.N →
    (i < j → D.U j * D.G i = D.U j ∧ D.P j * D.G i = D.P j ∧ D.G i * D.P j = D.P j) ∧
    (j + 1 < i → i < D.N → D.P j * D.G i = D.G i * D.P j)

/-- Resolution of the identity (L379–388): the `P_i`, `1 ≤ i ≤ N`, are mutually orthogonal
orthogonal projections summing to `1`. (Requires `N ≥ 1`; for `N = 0`, `Π_1 = Π_{N+1}` forces
`V = 0`.) -/
def ResolutionOfIdentity : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (D : Staircase V), 1 ≤ D.N →
    (∀ i, 1 ≤ i → i ≤ D.N → IsIdempotentElem (D.P i) ∧ IsSelfAdjoint (D.P i)) ∧
    (∀ i j, 1 ≤ i → i ≤ D.N → 1 ≤ j → j ≤ D.N → i ≠ j → D.P i * D.P j = 0) ∧
    ∑ i ∈ Finset.Icc 1 D.N, D.P i = 1

/-- `λ_i = ‖K_i - Π_{i+1}‖_∞` (L355, L358). -/
def LamEq : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (D : Staircase V) (i : ℕ), 1 ≤ i → i < D.N → ‖D.K i - D.U (i + 1)‖ = D.lam i

/-- **Lemma 13** (L362–378): if `λ_i ≤ 1/2` then `μ_i = √(λ_i (1 - λ_i))`. -/
def Lemma13 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (D : Staircase V) (i : ℕ), 1 ≤ i → i < D.N → D.lam i ≤ 1 / 2 →
    D.mu i = Real.sqrt (D.lam i * (1 - D.lam i))

/-- **Lemma 15** (L411–444): for `1 ≤ i, j < N`, `s_{ij} = 0` if `i < j - 1`, `s_{j-1,j} ≤ μ_j`, and
`s_{ij} ≤ λ_j ∏_{k=j+1}^{i} μ_k` if `i ≥ j`. -/
def Lemma15 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (D : Staircase V) (i j : ℕ), 1 ≤ i → i < D.N → 1 ≤ j → j < D.N →
    (i + 1 < j → D.s i j = 0) ∧ (i + 1 = j → D.s i j ≤ D.mu j) ∧
    (j ≤ i → D.s i j ≤ D.lam j * ∏ k ∈ Finset.Ioc j i, D.mu k)

/-- **Theorem 56** (L1272–1275): for a complete orthogonal family `P_i` and any operator `T`, every
eigenvalue of `T` has modulus at most the spectral radius of `A_{ij} = ‖P_i T P_j‖_∞`. -/
def Theorem56 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ι : Type) [Fintype ι] [DecidableEq ι] (P : ι → V →L[ℂ] V) (T : V →L[ℂ] V),
    IsCompleteOrthogonal P → ∀ c : ℂ, Module.End.HasEigenvalue (T : V →ₗ[ℂ] V) c →
      (‖c‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (blockNormMatrix P T)

/-- **Lemma 17** (L468–473), corrected as described in the module docstring: if `λ_i ≤ λ ≤ 1/2`
for all gates, every eigenvalue `c ≠ 1` of `T` has modulus at most the spectral radius of the
`(N-1) × (N-1)` bound matrix with `μ = √(λ(1-λ))`. -/
def Lemma17 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (D : Staircase V) (lb : ℝ), 0 ≤ lb → lb ≤ 1 / 2 → (∀ i, 1 ≤ i → i < D.N → D.lam i ≤ lb) →
    ∀ c : ℂ, Module.End.HasEigenvalue (D.T : V →ₗ[ℂ] V) c → c ≠ 1 →
      (‖c‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (stairBound (D.N - 1) lb (Real.sqrt (lb * (1 - lb))))

/-- **Lemma 18** (L475–492): every eigenvalue of the bound matrix has modulus at most
`(1 + √(1-λ))² λ`. (Stated for `0 ≤ λ ≤ 1`; the paper needs only `λ ≤ 1/2`.) -/
def Lemma18 : Prop :=
  ∀ (n : ℕ) (lb : ℝ), 0 ≤ lb → lb ≤ 1 →
    ∀ c ∈ spectrum ℂ (stairBound n lb (Real.sqrt (lb * (1 - lb)))),
      ‖c‖ ≤ (1 + Real.sqrt (1 - lb)) ^ 2 * lb

/-- **Theorem 19** (L495–505): if `‖K_m - Π_{m+1}‖_∞ ≤ λ` for every gate `m`, then every
non-unit eigenvalue of the staircase transfer matrix has modulus at most `(1 + √(1-λ))² λ`. -/
def Theorem19 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (D : Staircase V) (lb : ℝ), (∀ m, 1 ≤ m → m < D.N → ‖D.K m - D.U (m + 1)‖ ≤ lb) →
    ∀ c : ℂ, Module.End.HasEigenvalue (D.T : V →ₗ[ℂ] V) c → c ≠ 1 →
      ‖c‖ ≤ (1 + Real.sqrt (1 - lb)) ^ 2 * lb

end BrickworkGap

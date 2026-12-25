import Mathlib
import Misc.NewEigenvalues.Kernel.Statement

/-!
# The image quartic: exact identities K1, K2, K4 (note §5.3, Lemma 5.4): statements

Note: `NewEigenvalues/note/main.tex`, Lemma 5.4 (K1, K2, K4). These are polynomial identities (the
note checks them with sympy in generic symbols). This file imports only Mathlib and other Statement
files and is the audit surface. Proofs are in `Misc/NewEigenvalues/Quartic/Proof.lean`.

## Conventions

A binary quartic is its coefficient vector `c : Fin 5 → ℂ`, `q(ξ) = Σ_i c_i ξ₀^{4-i} ξ₁^i`. With
`a_i = c_i / C(4,i)` the invariants are `I = a₀a₄ - 4a₁a₃ + 3a₂²` and
`J = a₀a₂a₄ + 2a₁a₂a₃ - a₂³ - a₀a₃² - a₁²a₄` (the normalisation for which K1 holds as stated).

## Main definitions

* `qEval`, `qI`, `qJ`; `fTheta θ`, the quartic `f_{Ψ_θ}`; `vv ξ = (ξ₀²+ξ₁², i(ξ₀²-ξ₁²), 2iξ₀ξ₁)`;
  `qOf M`, the quartic `Q(M) = vᵀ M v` of a symmetric `3 × 3` matrix; `pencilDet U θ ξ`, the quartic
  `f_y(ξ) = det(ξ₀Ψ_{y,0} + ξ₁Ψ_{y,1})` for `Ψ_y = s₂₃(U ⊗ 1)Ψ_θ`, and `Pij U i j ξ = [M_iξ, M_jξ]`.

## Main statements

* `FThetaEval`, `K1Invariants` (K1): `f_{Ψ_θ} = ξ₀ξ₁(cos θ ξ₀ + sin θ ξ₁)(-sin θ ξ₀ + cos θ ξ₁)`,
  `I = (3+c²)/48`, `J = -c(9-c²)/1728`, `27 J² = τ_c(c) I³` with `c = cos 2θ = 1 - 2 sin² θ`.
* `K2Formula` (K2): `f_y = ½(c P₁₂P₃₄ + P₁₃P₂₄ + P₁₄P₂₃)` for every `4 × 4` matrix `U`.
* `VvNull`, `QOfEval`, `K4IJ`, `K4Product`, `K4Diag` (K4).
-/

open Matrix Complex

noncomputable section

namespace NewEigenvalues

/-- `q(ξ) = Σ_i c_i ξ₀^{4-i} ξ₁^i`. -/
def qEval (c : Fin 5 → ℂ) (ξ₀ ξ₁ : ℂ) : ℂ := ∑ i : Fin 5, c i * ξ₀ ^ (4 - (i : ℕ)) * ξ₁ ^ (i : ℕ)

/-- The binomially normalised coefficients `a_i = c_i / C(4,i)`. -/
def qa (c : Fin 5 → ℂ) : Fin 5 → ℂ := ![c 0, c 1 / 4, c 2 / 6, c 3 / 4, c 4]

/-- The degree-2 invariant `I`. -/
def qI (c : Fin 5 → ℂ) : ℂ := qa c 0 * qa c 4 - 4 * qa c 1 * qa c 3 + 3 * qa c 2 ^ 2

/-- The degree-3 invariant `J`. -/
def qJ (c : Fin 5 → ℂ) : ℂ :=
  qa c 0 * qa c 2 * qa c 4 + 2 * qa c 1 * qa c 2 * qa c 3 - qa c 2 ^ 3 - qa c 0 * qa c 3 ^ 2 -
    qa c 1 ^ 2 * qa c 4

/-- The coefficients of `f_{Ψ_θ}` (K1). -/
def fTheta (θ : ℝ) : Fin 5 → ℂ :=
  ![0, -(Real.cos θ * Real.sin θ : ℝ), (Real.cos θ ^ 2 - Real.sin θ ^ 2 : ℝ),
    (Real.cos θ * Real.sin θ : ℝ), 0]

/-- K1: `fTheta θ` is the product `ξ₀ξ₁(cos θ ξ₀ + sin θ ξ₁)(-sin θ ξ₀ + cos θ ξ₁)`. -/
def FThetaEval : Prop :=
  ∀ (θ : ℝ) (ξ₀ ξ₁ : ℂ), qEval (fTheta θ) ξ₀ ξ₁ =
    ξ₀ * ξ₁ * ((Real.cos θ : ℂ) * ξ₀ + (Real.sin θ : ℂ) * ξ₁) *
      (-(Real.sin θ : ℂ) * ξ₀ + (Real.cos θ : ℂ) * ξ₁)

/-- K1: the invariants of the normal form, with `c = cos 2θ`. -/
def K1Invariants : Prop :=
  ∀ θ : ℝ,
    qI (fTheta θ) = ((3 + Real.cos (2 * θ) ^ 2) / 48 : ℝ) ∧
    qJ (fTheta θ) = (-(Real.cos (2 * θ) * (9 - Real.cos (2 * θ) ^ 2)) / 1728 : ℝ) ∧
    27 * qJ (fTheta θ) ^ 2 = (tauC (Real.cos (2 * θ)) : ℂ) * qI (fTheta θ) ^ 3

/-- The column `M_j ξ` of the pencil: `(M_j ξ)_{q₁} = Σ_b U_{(q₁,b), j} ξ_b`. -/
def mcol (U : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ) (j : Fin 4) (ξ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun q₁ => ∑ b : Fin 2, U (q₁, b) j * ξ b

/-- `P_{ij}(ξ) = [M_iξ, M_jξ] = (M_iξ)₀(M_jξ)₁ - (M_iξ)₁(M_jξ)₀`. -/
def Pij (U : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ) (i j : Fin 4) (ξ : Fin 2 → ℂ) : ℂ :=
  mcol U i ξ 0 * mcol U j ξ 1 - mcol U i ξ 1 * mcol U j ξ 0

/-- The vectors `b₁ = (1,0)`, `b₂ = (0,1)`, `b₃ = (cos θ, sin θ)`, `b₄ = (-sin θ, cos θ)`. -/
def bvec (θ : ℝ) : Fin 4 → Fin 2 → ℂ :=
  ![![1, 0], ![0, 1], ![(Real.cos θ : ℂ), (Real.sin θ : ℂ)], ![-(Real.sin θ : ℂ), (Real.cos θ : ℂ)]]

/-- `f_y(ξ) = det(ξ₀Ψ_{y,0} + ξ₁Ψ_{y,1})` for `Ψ_y = s₂₃(U ⊗ 1)Ψ_θ`, `Ψ_θ` with columns
`e_j ⊗ b_j`: the pencil has entries `(q₁,q₂), j ↦ (M_jξ)_{q₁} (b_j)_{q₂}`, row `(q₁,q₂)` being
row `2q₁ + q₂` (`finProdFinEquiv`). -/
def pencilDet (U : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ) (θ : ℝ) (ξ : Fin 2 → ℂ) : ℂ :=
  Matrix.det (Matrix.of fun (r j : Fin 4) =>
    mcol U j ξ (finProdFinEquiv.symm (Fin.cast (by norm_num) r : Fin (2 * 2))).1 *
      bvec θ j (finProdFinEquiv.symm (Fin.cast (by norm_num) r : Fin (2 * 2))).2)

/-- K2: `f_y = ½(c P₁₂P₃₄ + P₁₃P₂₄ + P₁₄P₂₃)`, `c = cos 2θ`, for every `4 × 4` matrix `U`. -/
def K2Formula : Prop :=
  ∀ (U : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ) (θ : ℝ) (ξ : Fin 2 → ℂ),
    pencilDet U θ ξ =
      (1 / 2 : ℂ) * ((Real.cos (2 * θ) : ℂ) * Pij U 0 1 ξ * Pij U 2 3 ξ +
        Pij U 0 2 ξ * Pij U 1 3 ξ + Pij U 0 3 ξ * Pij U 1 2 ξ)

/-- `v(ξ) = (ξ₀² + ξ₁², i(ξ₀² - ξ₁²), 2iξ₀ξ₁)`. -/
def vv (ξ₀ ξ₁ : ℂ) : Fin 3 → ℂ := ![ξ₀ ^ 2 + ξ₁ ^ 2, I * (ξ₀ ^ 2 - ξ₁ ^ 2), 2 * I * ξ₀ * ξ₁]

/-- K4: `v · v = 0`. -/
def VvNull : Prop := ∀ ξ₀ ξ₁ : ℂ, vv ξ₀ ξ₁ ⬝ᵥ vv ξ₀ ξ₁ = 0

/-- The coefficients of `Q(M) = vᵀ M v` for symmetric `M`. -/
def qOf (M : Matrix (Fin 3) (Fin 3) ℂ) : Fin 5 → ℂ :=
  ![M 0 0 + 2 * I * M 0 1 - M 1 1, 4 * I * M 0 2 - 4 * M 1 2, 2 * (M 0 0 + M 1 1 - 2 * M 2 2),
    4 * I * M 0 2 + 4 * M 1 2, M 0 0 - 2 * I * M 0 1 - M 1 1]

/-- `qOf M` is `Q(M)` for symmetric `M`. -/
def QOfEval : Prop :=
  ∀ (M : Matrix (Fin 3) (Fin 3) ℂ), Mᵀ = M → ∀ ξ₀ ξ₁ : ℂ,
    qEval (qOf M) ξ₀ ξ₁ = vv ξ₀ ξ₁ ⬝ᵥ (M *ᵥ vv ξ₀ ξ₁)

/-- K4: `I(Q(M)) = 2 tr M₀²`, `J(Q(M)) = 4 det M₀` with `M₀ = M - (tr M / 3) 1`. -/
def K4IJ : Prop :=
  ∀ (M : Matrix (Fin 3) (Fin 3) ℂ), Mᵀ = M →
    qI (qOf M) = 2 * ((M - (M.trace / 3) • 1) * (M - (M.trace / 3) • 1)).trace ∧
    qJ (qOf M) = 4 * (M - (M.trace / 3) • 1).det

/-- K4: `(α·v) 𝒥(α·v) = Q(Re α Re αᵀ + Im α Im αᵀ)`, where `𝒥(α·v) = ᾱ·v`. -/
def K4Product : Prop :=
  ∀ (α : Fin 3 → ℂ) (ξ₀ ξ₁ : ℂ),
    (α ⬝ᵥ vv ξ₀ ξ₁) * (star α ⬝ᵥ vv ξ₀ ξ₁) =
      vv ξ₀ ξ₁ ⬝ᵥ ((fun a b => ((α a).re * (α b).re + (α a).im * (α b).im : ℂ)) *ᵥ vv ξ₀ ξ₁) ∧
    (∀ ξ₀ ξ₁ : ℂ, star (α ⬝ᵥ vv (star ξ₁) (-star ξ₀)) = star α ⬝ᵥ vv ξ₀ ξ₁)

/-- K4: for `N = diag(ν)`, `D = ν₁ - ν₃`, `w = ν₁ + ν₃ - 2ν₂`: `I(Q(N)/4) = (3D² + w²)/48` and
`27 J(Q(N)/4)² (3D² + w²)³ = I³ w² (9D² - w²)²`. -/
def K4Diag : Prop :=
  ∀ ν : Fin 3 → ℝ,
    qI ((1 / 4 : ℂ) • qOf (diagonal fun i => (ν i : ℂ))) =
      ((3 * (ν 0 - ν 2) ^ 2 + (ν 0 + ν 2 - 2 * ν 1) ^ 2) / 48 : ℝ) ∧
    27 * qJ ((1 / 4 : ℂ) • qOf (diagonal fun i => (ν i : ℂ))) ^ 2 *
        ((3 * (ν 0 - ν 2) ^ 2 + (ν 0 + ν 2 - 2 * ν 1) ^ 2 : ℝ) : ℂ) ^ 3 =
      qI ((1 / 4 : ℂ) • qOf (diagonal fun i => (ν i : ℂ))) ^ 3 *
        (((ν 0 + ν 2 - 2 * ν 1) ^ 2 * (9 * (ν 0 - ν 2) ^ 2 - (ν 0 + ν 2 - 2 * ν 1) ^ 2) ^ 2 : ℝ) : ℂ)

end NewEigenvalues

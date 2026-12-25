import Mathlib
import Misc.NewEigenvalues.Kernel.Statement

/-!
# Pointwise eigenvalue facts (E1)–(E6) and Weyl monotonicity (note §5.2, (F7)): statements

Note: `NewEigenvalues/note/main.tex`, §5.2, "Pointwise eigenvalue facts" (layer A) and fact (F7)
(Weyl monotonicity and Cauchy interlacing, here proved for `3 × 3` real symmetric matrices with the
Rayleigh–Ritz definitions `numax`, `numid`, `numin` of `Kernel/Statement.lean`). This file imports
only Mathlib and other Statement files and is the audit surface. Proofs are in
`Misc/NewEigenvalues/Pointwise/Proof.lean`.

## Main definitions

* `LoewnerLe A B`: `vᵀAv ≤ vᵀBv` for all `v`.
* `rmin A = min_{|v|=1} vᵀAv` for `A` of any size (for `2 × 2` blocks).
* `decN l₁ l₂ s W = diag(l₁,l₂,0) + s Y Yᵀ`, `Y = diag(√(1-l₁), √(1-l₂), 1) W` (Lemma 5.1), and
  `decT l₂ s W` its compression `diag(l₂,0) + s P̃ P̃ᵀ` to `span(e₂,e₃)`, `P̃` = rows 2, 3 of `Y`.

## Main statements

* `NuOrder`, `WeylMono` ((F7)): `ν₃ ≤ ν₂ ≤ ν₁`, and `A ≤ B` gives `νᵢ(A) ≤ νᵢ(B)`.
* `E1`, `E2`, `E3`, `E4`, `E4RankOne`, `E5`, `E5Det`, `E6Sy`, `E6Exp`: the facts (E1)–(E6) for the
  decoupled matrix, with `W` any `3 × 2` matrix with `W Wᵀ ≤ 1` (a block of an orthogonal matrix).
-/

open Matrix Real

noncomputable section

namespace NewEigenvalues

/-- Loewner order on real `n × n` matrices: `vᵀ A v ≤ vᵀ B v` for all `v`. -/
def LoewnerLe {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)

/-- `λ_min(A) = min_{|v|=1} vᵀAv`. -/
def rmin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨅ v : {v : Fin n → ℝ // v ⬝ᵥ v = 1}, (v : Fin n → ℝ) ⬝ᵥ (A *ᵥ v)

/-- `ν₃ ≤ ν₂ ≤ ν₁` for symmetric `N`. -/
def NuOrder : Prop :=
  ∀ N : Matrix (Fin 3) (Fin 3) ℝ, N.IsSymm → numin N ≤ numid N ∧ numid N ≤ numax N

/-- (F7), Weyl monotonicity: `A ≤ B` gives `ν₁(A) ≤ ν₁(B)`, `ν₂(A) ≤ ν₂(B)`, `ν₃(A) ≤ ν₃(B)`. -/
def WeylMono : Prop :=
  ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm → B.IsSymm → LoewnerLe A B →
    numax A ≤ numax B ∧ numid A ≤ numid B ∧ numin A ≤ numin B

/-- `Y = diag(√(1-l₁), √(1-l₂), 1) W`. -/
def decY (l₁ l₂ : ℝ) (W : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  diagonal ![√(1 - l₁), √(1 - l₂), 1] * W

/-- The decoupled matrix `diag(l₁,l₂,0) + s Y Yᵀ` of Lemma 5.1. -/
def decN (l₁ l₂ s : ℝ) (W : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![l₁, l₂, 0] + s • (decY l₁ l₂ W * (decY l₁ l₂ W)ᵀ)

/-- `P̃`: rows 2, 3 of `Y`, i.e. `(√(1-l₂) p₂; p₃)`. -/
def decPt (l₁ l₂ : ℝ) (W : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (decY l₁ l₂ W).submatrix Fin.succ id

/-- `T = diag(l₂,0) + s P̃ P̃ᵀ` (with `s` replaced by `s(1-δ)` this is `T'_δ`). -/
def decT (l₁ l₂ s : ℝ) (W : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![l₂, 0] + s • (decPt l₁ l₂ W * (decPt l₁ l₂ W)ᵀ)

/-- The standing hypotheses on `(l₁, l₂, s, W)`. -/
def DecHyp (l₁ l₂ s : ℝ) (W : Matrix (Fin 3) (Fin 2) ℝ) : Prop :=
  0 ≤ l₂ ∧ l₂ ≤ l₁ ∧ l₁ ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 / 2 ∧ LoewnerLe (W * Wᵀ) 1

/-- (E1): `l₁ ≤ ν₁ ≤ l₁ + s(1-l₁)` and `ν₂ ≤ l₂ + s(1-l₂)`. -/
def E1 : Prop :=
  ∀ l₁ l₂ s W, DecHyp l₁ l₂ s W →
    l₁ ≤ numax (decN l₁ l₂ s W) ∧ numax (decN l₁ l₂ s W) ≤ l₁ + s * (1 - l₁) ∧
      numid (decN l₁ l₂ s W) ≤ l₂ + s * (1 - l₂)

/-- (E2): `ν₃ ≤ s y` (`y = |p₃|²`) and `ν₃ ≤ λ_min(T)` (Cauchy interlacing). -/
def E2 : Prop :=
  ∀ l₁ l₂ s W, DecHyp l₁ l₂ s W →
    numin (decN l₁ l₂ s W) ≤ s * (W 2 0 ^ 2 + W 2 1 ^ 2) ∧
      numin (decN l₁ l₂ s W) ≤ rmin (decT l₁ l₂ s W)

/-- (E3): `ν₂ + ν₃ ∈ [tr T - s(1-l₁), tr T + s(1-l₁)]`. -/
def E3 : Prop :=
  ∀ l₁ l₂ s W, DecHyp l₁ l₂ s W →
    (decT l₁ l₂ s W).trace - s * (1 - l₁) ≤ numid (decN l₁ l₂ s W) + numin (decN l₁ l₂ s W) ∧
      numid (decN l₁ l₂ s W) + numin (decN l₁ l₂ s W) ≤ (decT l₁ l₂ s W).trace + s * (1 - l₁)

/-- (E4), the rank-one inequality `(u+v)(u+v)ᵀ ≥ (1-δ) uuᵀ + (1 - 1/δ) vvᵀ`. -/
def E4RankOne : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ) (δ : ℝ), 0 < δ → δ < 1 →
    LoewnerLe ((1 - δ) • vecMulVec u u + (1 - 1 / δ) • vecMulVec v v) (vecMulVec (u + v) (u + v))

/-- (E4): `ν₃ ≥ min(l₁ - s(1-l₁)(1/δ - 1), λ_min(T'_δ))`, and for `l₁ ≥ l*` the first term is
`≥ ν* = l* - (1-l*)(1/δ - 1)/2`. -/
def E4 : Prop :=
  ∀ l₁ l₂ s W (δ lstar : ℝ), DecHyp l₁ l₂ s W → 0 < δ → δ < 1 →
    min (l₁ - s * (1 - l₁) * (1 / δ - 1)) (rmin (decT l₁ l₂ (s * (1 - δ)) W)) ≤
        numin (decN l₁ l₂ s W) ∧
      (lstar ≤ l₁ → lstar - (1 - lstar) * (1 / δ - 1) / 2 ≤ l₁ - s * (1 - l₁) * (1 / δ - 1))

/-- (E5): for a `2 × 2` positive semidefinite `T` with `T₀₀ > 0`, `det/tr ≤ λ_min ≤ det/T₀₀`. -/
def E5 : Prop :=
  ∀ T : Matrix (Fin 2) (Fin 2) ℝ, T.IsSymm → LoewnerLe 0 T → 0 < T 0 0 →
    T.det / T.trace ≤ rmin T ∧ rmin T ≤ T.det / T 0 0

/-- (E5): `det T = s l₂ y + s² (1-l₂) (det P)²`, `P = (p₂; p₃)` the rows 2, 3 of `W`. -/
def E5Det : Prop :=
  ∀ l₁ l₂ s W, l₂ ≤ 1 →
    (decT l₁ l₂ s W).det = s * l₂ * (W 2 0 ^ 2 + W 2 1 ^ 2) +
      s ^ 2 * (1 - l₂) * (W.submatrix Fin.succ id).det ^ 2

/-- (E6): `s_y ≥ min(ν₂ - ν₃, ν₁ - ν₂)` on `St(3,6)`. -/
def E6Sy : Prop :=
  ∀ (X : Matrix (Fin 3) (Fin 6) ℝ) (s : ℝ), IsStiefel X → 0 ≤ s → s ≤ 1 / 2 →
    min (numid (Nmat X s) - numin (Nmat X s)) (numax (Nmat X s) - numid (Nmat X s)) ≤ sy X s

/-- (E6): `g^{2k} ≤ exp(-2k(1-ν₁) - 2kν₃)` for `g = 1 - (1-ν₁) - ν₃ ≥ 0`. -/
def E6Exp : Prop :=
  ∀ (a b : ℝ) (k : ℕ), 0 ≤ 1 - a - b → (1 - a - b) ^ (2 * k) ≤ exp (-(2 * k) * a - 2 * k * b)

end NewEigenvalues

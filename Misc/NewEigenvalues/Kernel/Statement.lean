import Mathlib
import Misc.NewEigenvalues.PositiveOp.Statement
import Misc.NewEigenvalues.RectBounds.Statement

/-!
# The `[k⁴, k⁴]` kernel `𝒦_k` and Theorems L, U(a) (note §5.1, §5.2, §5.4, §5.5(a)): statements

Note: `NewEigenvalues/note/main.tex`, §5.1 (the kernel), (E1), (E2), Theorem P(b) (the explicit
point `X_σ`), K1 (the map `τ_c`), Theorem L (5.7) and Theorem U (5.8)(a). This file imports only
Mathlib and other Statement files and is the audit surface. Proofs are in
`Misc/NewEigenvalues/Kernel/Proof.lean`.

## Main definitions

* `IsStiefelHaar μ`: `μ` is a probability measure on `3 × 6` real matrices, concentrated on
  `St(3,6) = {X Xᵀ = 1}` and invariant under `X ↦ X R` for `R ∈ O(6)`. (`O(6)` acts transitively on
  `St(3,6)`, so this characterises the Haar law of the note; existence is `StiefelHaarExists`.)
* `numax N`, `numin N`, `numid N`: `ν₁ = max_{|v|=1} vᵀNv`, `ν₃ = min_{|v|=1} vᵀNv` and
  `ν₂ = tr N - ν₁ - ν₃`. For symmetric `N` these are the eigenvalues in decreasing order
  (`NuEigenvalues`); defining them by the Rayleigh–Ritz formulas makes them continuous in `N`.
* `Nmat X s = X diag(s,s,1,1,0,0) Xᵀ = s X₁₂X₁₂ᵀ + X₃₄X₃₄ᵀ`, `gap X s = ν₁ - ν₃` (the note's `g`),
  `sy X s = min(ν₁-ν₂, ν₂-ν₃)/g` (`0` if `g = 0`), `syS` its value in `S = [0, 1/2]` (clamped; the
  clamp is inactive on `St(3,6)`).
* `Kc k μ w s = E[g^{2k} w(s_y)]`, the operator `𝒦_k`, on functions `w : S → ℝ`;
  `bddMeas` the bounded Borel functions on `S`.
* `HypH k μ r`: the hypothesis `(H_k)` with eigenvalue `r`.
* `l1 X = ν₁(X₃₄X₃₄ᵀ)` and `yv X = |X₁₂ᵀ v|²` with `v` the unit normal of the columns 3, 4 of `X`
  (`1` if they are dependent); `DecouplingLaw μ`: `(l₁, y)` has law `3l² dl ⊗ U[0,1]`. This is the
  part of Lemma 5.1 and Lemma 5.2(i) (modulo (F3), (F4)) that Theorems L and U(a) use; it is a
  hypothesis here.

## Main statements

* `StiefelHaarExists`, `NuEigenvalues`, `KcPositive` (§5.1: `𝒦_k` is a positive operator on
  `𝓑(S)`), `HypHUnique` (Corollary 2.2 for `𝒦_k`).
* `GapBounds` ((E1), (E2) as used in Theorems L, U): `0 ≤ g ≤ 1`, `l₁ - s y ≤ g ≤ (1 + l₁)/2`.
* `KcOneGe`, `TheoremL`, `TheoremLProduct` (Theorem L): `𝒦_k 1 ≥ L_k`, so `r ≥ L_k` and
  `(k+2)(k+3) r > 3/2`, under `DecouplingLaw` and `(H_k)`.
* `KcOneLe`, `TheoremUa` (Theorem U(a)): `𝒦_k 1 ≤ 6/(2k+1)`, so `r ≤ 6/(2k+1)`.
* `XSigmaPoint` (Theorem P(b)): `X_σ ∈ St(3,6)`, `N_s = diag(1,σ,0)`, `g = 1`, `s_y = σ`.
* `TauCBij`, `OneSubTauC` (K1): `s ↦ τ_c(1-2s)` is a bijection `[0,1/2] → [0,1]`.
-/

open MeasureTheory Matrix Real

noncomputable section

namespace NewEigenvalues

/-- `X` has orthonormal rows: `X ∈ St(3,6)`. -/
def IsStiefel (X : Matrix (Fin 3) (Fin 6) ℝ) : Prop := X * Xᵀ = 1

/-- `μ` is the Haar law on `St(3,6)`. -/
structure IsStiefelHaar (μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)) : Prop where
  isProb : IsProbabilityMeasure μ
  ae_stiefel : ∀ᵐ X ∂μ, IsStiefel X
  map_mul : ∀ R ∈ Matrix.orthogonalGroup (Fin 6) ℝ, μ.map (fun X => X * R) = μ

/-- The Haar law on `St(3,6)` exists. -/
def StiefelHaarExists : Prop := ∃ μ, IsStiefelHaar μ

/-- The unit sphere `{v · v = 1}` of `ℝ³`. -/
abbrev Sph3 := {v : Fin 3 → ℝ // v ⬝ᵥ v = 1}

/-- `ν₁ = max_{|v|=1} vᵀ N v`. -/
def numax (N : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ⨆ v : Sph3, (v : Fin 3 → ℝ) ⬝ᵥ (N *ᵥ v)

/-- `ν₃ = min_{|v|=1} vᵀ N v`. -/
def numin (N : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ⨅ v : Sph3, (v : Fin 3 → ℝ) ⬝ᵥ (N *ᵥ v)

/-- `ν₂ = tr N - ν₁ - ν₃`. -/
def numid (N : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := N.trace - numax N - numin N

/-- For symmetric `N`, `ν₁ ≥ ν₂ ≥ ν₃` are its eigenvalues, in the decreasing order of Mathlib's
sorted family `eigenvalues₀`. -/
def NuEigenvalues : Prop :=
  ∀ (N : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.IsHermitian),
    hN.eigenvalues₀ ⟨0, by simp⟩ = numax N ∧ hN.eigenvalues₀ ⟨1, by simp⟩ = numid N ∧
      hN.eigenvalues₀ ⟨2, by simp⟩ = numin N

/-- `N_s = X diag(s,s,1,1,0,0) Xᵀ = s X₁₂X₁₂ᵀ + X₃₄X₃₄ᵀ`. -/
def Nmat (X : Matrix (Fin 3) (Fin 6) ℝ) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  X * diagonal ![s, s, 1, 1, 0, 0] * Xᵀ

/-- `g = ν₁ - ν₃`. -/
def gap (X : Matrix (Fin 3) (Fin 6) ℝ) (s : ℝ) : ℝ := numax (Nmat X s) - numin (Nmat X s)

/-- `s_y = min(ν₁ - ν₂, ν₂ - ν₃)/g`, and `0` if `g = 0`. -/
def sy (X : Matrix (Fin 3) (Fin 6) ℝ) (s : ℝ) : ℝ :=
  if gap X s = 0 then 0
  else min (numax (Nmat X s) - numid (Nmat X s)) (numid (Nmat X s) - numin (Nmat X s)) / gap X s

/-- The segment `S = [0, 1/2]`. -/
abbrev Seg := Set.Icc (0 : ℝ) (1 / 2)

/-- `s_y` as a point of `S` (clamped to `S`; the clamp is inactive on `St(3,6)`). -/
def syS (X : Matrix (Fin 3) (Fin 6) ℝ) (s : ℝ) : Seg :=
  Set.projIcc 0 (1 / 2) (by norm_num) (sy X s)

/-- The operator `(𝒦_k w)(s) = E[g^{2k} w(s_y)]`. -/
def Kc (k : ℕ) (μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)) (w : Seg → ℝ) (s : Seg) : ℝ :=
  ∫ X, gap X s ^ (2 * k) * w (syS X s) ∂μ

/-- The bounded Borel functions on `S`. -/
def bddMeas : Submodule ℝ (Seg → ℝ) where
  carrier := {w | Measurable w ∧ ∃ C : ℝ, ∀ s, |w s| ≤ C}
  add_mem' := by
    rintro w w' ⟨hw, C, hC⟩ ⟨hw', C', hC'⟩
    exact ⟨hw.add hw', C + C', fun s => (abs_add_le _ _).trans (add_le_add (hC s) (hC' s))⟩
  zero_mem' := ⟨measurable_const, 0, fun _ => by simp⟩
  smul_mem' := by
    rintro c w ⟨hw, C, hC⟩
    exact ⟨hw.const_smul c, |c| * C, fun s => by
      simpa [abs_mul] using mul_le_mul_of_nonneg_left (hC s) (abs_nonneg c)⟩

/-- §5.1: `𝒦_k` is a positive operator on `𝓑(S)`. -/
def KcPositive : Prop :=
  ∀ (k : ℕ) (μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)), IsStiefelHaar μ →
    ∃ P : PosOp Seg, P.D = bddMeas ∧ ∀ (w : P.D) (s : Seg), (P.K w : Seg → ℝ) s = Kc k μ w s

/-- The hypothesis `(H_k)`: `𝒦_k f = r f` for some bounded Borel `f` with `inf f > 0`. -/
def HypH (k : ℕ) (μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)) (r : ℝ) : Prop :=
  ∃ f : Seg → ℝ, f ∈ bddMeas ∧ PosInf f ∧ ∀ s, Kc k μ f s = r * f s

/-- Corollary 2.2 for `𝒦_k`: the eigenvalue in `(H_k)` is unique. -/
def HypHUnique : Prop :=
  ∀ (k : ℕ) (μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)) (r r' : ℝ),
    IsStiefelHaar μ → HypH k μ r → HypH k μ r' → r = r'

/-- `l₁ = ν₁(X₃₄X₃₄ᵀ)`, the top eigenvalue of `X₃₄ᵀX₃₄`. -/
def l1 (X : Matrix (Fin 3) (Fin 6) ℝ) : ℝ := numax (X * diagonal (![0, 0, 1, 1, 0, 0] : Fin 6 → ℝ) * Xᵀ)

/-- A normal vector of columns 3 and 4 of `X` (the null direction of `X₃₄X₃₄ᵀ`). -/
def nullVec (X : Matrix (Fin 3) (Fin 6) ℝ) : Fin 3 → ℝ := crossProduct (Xᵀ 2) (Xᵀ 3)

/-- `y = |X₁₂ᵀ v|²` for the unit normal `v` of columns 3, 4 (`1` if these are dependent). -/
def yv (X : Matrix (Fin 3) (Fin 6) ℝ) : ℝ :=
  if nullVec X = 0 then 1
  else ((nullVec X ⬝ᵥ Xᵀ 0) ^ 2 + (nullVec X ⬝ᵥ Xᵀ 1) ^ 2) / (nullVec X ⬝ᵥ nullVec X)

/-- Lemma 5.1 and Lemma 5.2(i) (modulo (F3), (F4)), the part used by Theorems L and U(a): `l₁`
has density `3 l²` on `[0,1]`, `y` is uniform on `[0,1]`, and they are independent. -/
def DecouplingLaw (μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)) : Prop :=
  μ.map (fun X => (l1 X, yv X)) =
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun l => ENNReal.ofReal (3 * l ^ 2))).prod
      (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- (E1), (E2) in the form used by Theorems L and U(a): on `St(3,6)`, for `s ∈ S`,
`0 ≤ g ≤ 1` and `l₁ - s y ≤ g ≤ (1 + l₁)/2`. -/
def GapBounds : Prop :=
  ∀ (X : Matrix (Fin 3) (Fin 6) ℝ) (s : ℝ), IsStiefel X → 0 ≤ s → s ≤ 1 / 2 →
    0 ≤ gap X s ∧ gap X s ≤ 1 ∧ l1 X - s * yv X ≤ gap X s ∧ gap X s ≤ (1 + l1 X) / 2

/-- Theorem L, first step: `𝒦_k 1 ≥ L_k` pointwise. -/
def KcOneGe : Prop :=
  ∀ (μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)), IsStiefelHaar μ → DecouplingLaw μ →
    ∀ k : ℕ, 1 ≤ k → ∀ s : Seg, Lk k ≤ Kc k μ (fun _ => 1) s

/-- Theorem L: `r ≥ L_k`. -/
def TheoremL : Prop :=
  ∀ (μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)), IsStiefelHaar μ → DecouplingLaw μ →
    ∀ (k : ℕ) (r : ℝ), 1 ≤ k → HypH k μ r → Lk k ≤ r

/-- Theorem L: `(k+2)(k+3) r > 3/2`. -/
def TheoremLProduct : Prop :=
  ∀ (μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)), IsStiefelHaar μ → DecouplingLaw μ →
    ∀ (k : ℕ) (r : ℝ), 1 ≤ k → HypH k μ r → 3 / 2 < ((k : ℝ) + 2) * ((k : ℝ) + 3) * r

/-- Theorem U(a), first step: `𝒦_k 1 ≤ 6/(2k+1)` pointwise. -/
def KcOneLe : Prop :=
  ∀ (μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)), IsStiefelHaar μ → DecouplingLaw μ →
    ∀ (k : ℕ) (s : Seg), Kc k μ (fun _ => 1) s ≤ 6 / (2 * (k : ℝ) + 1)

/-- Theorem U(a): `r ≤ 6/(2k+1)`. -/
def TheoremUa : Prop :=
  ∀ (μ : Measure (Matrix (Fin 3) (Fin 6) ℝ)), IsStiefelHaar μ → DecouplingLaw μ →
    ∀ (k : ℕ) (r : ℝ), HypH k μ r → r ≤ 6 / (2 * (k : ℝ) + 1)

/-- The point `X_σ` of Theorem P(b): rows `e₃`, `√σ e₄ + √(1-σ) e₅`, `e₆`. -/
def XSigma (σ : ℝ) : Matrix (Fin 3) (Fin 6) ℝ :=
  !![0, 0, 1, 0, 0, 0; 0, 0, 0, √σ, √(1 - σ), 0; 0, 0, 0, 0, 0, 1]

/-- Theorem P(b): `X_σ ∈ St(3,6)`, `N_s = diag(1,σ,0)` for every `s`, `g = 1` and `s_y = σ`. -/
def XSigmaPoint : Prop :=
  ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 2 → ∀ s : ℝ,
    IsStiefel (XSigma σ) ∧ Nmat (XSigma σ) s = diagonal ![1, σ, 0] ∧
      gap (XSigma σ) s = 1 ∧ sy (XSigma σ) s = σ

/-- `τ_c(c) = c²(9-c²)²/(3+c²)³` (K1). -/
def tauC (c : ℝ) : ℝ := c ^ 2 * (9 - c ^ 2) ^ 2 / (3 + c ^ 2) ^ 3

/-- K1: `s ↦ τ_c(1-2s)` is a bijection `[0,1/2] → [0,1]` (`s = 0` is the cusp `τ = 1`). -/
def TauCBij : Prop :=
  Set.BijOn (fun s => tauC (1 - 2 * s)) (Set.Icc 0 (1 / 2)) (Set.Icc 0 1) ∧
    tauC 1 = 1 ∧ tauC 0 = 0

/-- K1: `1 - τ_c = 27(1-c²)²/(3+c²)³`. -/
def OneSubTauC : Prop := ∀ c : ℝ, 1 - tauC c = 27 * (1 - c ^ 2) ^ 2 / (3 + c ^ 2) ^ 3

end NewEigenvalues

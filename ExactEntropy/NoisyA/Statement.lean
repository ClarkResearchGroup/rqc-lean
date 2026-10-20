import ExactEntropy.Noisy.Statement
import ExactEntropy.NoisyA.Hierarchy

/-!
# Theorem A (leading-order noisy moment theorem): self-contained statements

This file contains only definitions and `Prop`-valued statements (no proofs). It imports
`ExactEntropy/Noisy/Statement.lean` (chain `chain`, Kraus scalars `Lst`, `purity`, entropy `vNE`, which in turn
imports only `ExactEntropy/Statement.lean` and Mathlib) and, for the two definitions `hA`, `hB` of the hierarchy,
`ExactEntropy/NoisyA/Hierarchy.lean`. Source: `writeups/noisy/moment_theorem.tex`, Theorem A, Lemma 0, §1.3;
plan: `writeups/noisy/thmA_formal_plan.md`, §0, §1.

**Dictionary tex ↔ Lean.** The Lean chain is the *effect chain* of `NoisyStatement`,
`X_{t+1} = ∑_α K_α† (U_t† X_t U_t) K_α`, `X_0 = 1`, for the Kraus family
`kraus B K : Option ι → M_d(ℂ)` (`none ↦ B`, `some i ↦ K i`), and `ρ_t = X_t / tr X_t`. This is the tex's *forward
chain* `ρ ↦ Φ(U ρ U†)/tr(·)` of the CP map `Φ(Y) = ∑_α K_α† Y K_α`, i.e. with the tex's Kraus operators `K_α†`
(and `U_t ↦ U_t†`, which has the same Haar law; scaling `X_0 = 1` versus `ρ_0 = 1/d` is irrelevant because `mt` is
scale invariant). Consequently, writing `L = Lst (kraus B K) = ∑_α K_α† K_α`:
* `Φ_tex(1) = L`, `C = Φ_tex(1) − 1 = L − 1`; `𝒩_tex(1) = ∑_{i≥1} K_i† K_i` (field `NF.eta₁`) and
  `𝒩_tex*(1) = ∑_{i≥1} K_i K_i†` (field `NF.eta₂`); the tex's `η = max(‖𝒩(1)‖, ‖𝒩*(1)‖)` is any common upper bound
  of the two (the fields `eta₁`, `eta₂` are *not* the tex's `η₁ = tr 𝒩(1)/d`).
* (NF2) `tr(B K_i†) = 0` is equivalent to `tr(B K_i) = 0` for Hermitian `B` (field `NF.orth`).
* `tr Φ_tex(1) = d` is `tr L = d` (field `NF.norm`), `‖B − 1‖ ≤ ε` is the pair of Loewner bounds `NF.eps_lo/eps_hi`.
* The Choi purity `p` (`NoisyStatement.purity`) is the same for `K` and `K†` (tex Remark "effect chain").

**Definitions.**
* `mt k X = d^{k-1} tr(X^k) / (tr X)^k` is `m̃_k(ρ)` for `ρ = X / tr X` (intended for `k ≥ 1`, real part of the trace).
* `vRate K = d tr (L − 1)² / (d² − 1)` (tex `v`), `gRate K = (1 − p)/2` (tex `γ`).
* `NF B K ε η`: the normal form of the tex (NF1, NF2, normalisation, `‖B − 1‖ ≤ ε`, `‖𝒩(1)‖, ‖𝒩*(1)‖ ≤ η`), with
  `ε, η` arbitrary upper bounds in Loewner form (equivalent to the tex's exact values: the hypotheses of Theorem A
  are monotone in `ε, η`).
* `IsHier v γ m`: `m n s = m_n(s)` solves `ṁ_n = v 𝖠_n(m) + γ 𝖡_n(m)`, `m_0 = m_1 ≡ 1`, `m_n(0) = 1` on `[0, ∞)`
  (`hA`, `hB` of `NoisyA/Hierarchy.lean`). A family `m τ l` of such solutions with rates `(τ, l)` gives
  `m_k(τ, λ) = m τ l k 1` (scaling, tex §1.3). `HierExists`: such a family exists.

**Statements.**
* `TheoremA_b` (case (b), `θ = 2γ/v ≥ θ₀`, uniform in `t ∈ ℕ`) and `TheoremA_a` (case (a), `(v + γ) t ≤ T`):
  for every `k ≥ 2`, `E |m̃_k(ρ_t) − m_k(vt, γt)|² → 0`, in the uniform form
  `∀ δ > 0, ∀ᶠ n, ∀ t, E |…|² ≤ δ`. Hypotheses: `d_n → ∞`, `ε_n, η_n → 0`, (H) `(ε³ + εη + η²)/(v + γ) → 0`
  together with `v_n + γ_n > 0` (implicit in (H); explicit because `x/0 = 0` in Lean).
* `TheoremA_entropy_b/_a`: the same hypotheses and, for any family `μ τ l` of probability measures on `[0, ∞)`
  with moments `m_k(τ, λ)`, `P(|S(ρ_t) − (log d − ∫ x log x dμ_{vt,γt})| ≥ δ) ≤ δ` eventually, for all `t`
  (resp. all `t` with `(v + γ) t ≤ T`), i.e. convergence in probability, uniformly in `t`.
* `MuExists`: for every solution family of the hierarchy such a family of laws `μ τ l` exists (otherwise the
  entropy statements could be vacuous).
-/

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

noncomputable section

namespace NoisyA

open ExactEntropyStatement (pathMeasure)
open NoisyStatement (chain Lst purity vNE)

/-- `M_d(ℂ)` -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- the Kraus family `(B, K_1, …, K_r)` indexed by `Option ι` (`none ↦ B`, `some i ↦ K i`) -/
def kraus (B : Mat d) (K : ι → Mat d) : Option ι → Mat d := fun o => o.elim B K

/-- `m̃_k(ρ) = d^{k-1} tr ρ^k` for `ρ = X / tr X` (real part of the traces; intended for `k ≥ 1`) -/
def mt (k : ℕ) (X : Mat d) : ℝ := (d : ℝ) ^ (k - 1) * (X ^ k).trace.re / X.trace.re ^ k

/-- the monitoring rate `v = d tr C² / (d² − 1)`, `C = Φ(1) − 1 = L − 1` -/
def vRate (K : ι → Mat d) : ℝ :=
  d * ((Lst K - 1) * (Lst K - 1)).trace.re / ((d : ℝ) ^ 2 - 1)

/-- the noise rate `γ = (1 − p)/2` (`p` the Choi purity) -/
def gRate (K : ι → Mat d) : ℝ := (1 - purity K) / 2

/-- Normal form with size parameters (tex §1.2): `B` Hermitian (NF1), `tr(B K_i) = 0` (NF2), `tr L = d`,
`‖B − 1‖ ≤ ε`, and `‖∑ K_i† K_i‖, ‖∑ K_i K_i†‖ ≤ η` (the two noise operators `𝒩_tex(1)`, `𝒩_tex*(1)`),
the norm bounds being given in Loewner form (any valid upper bounds `ε`, `η`). -/
structure NF (B : Mat d) (K : ι → Mat d) (ε η : ℝ) : Prop where
  herm : B.IsHermitian
  orth : ∀ i, (B * K i).trace = 0
  norm : (Lst (kraus B K)).trace.re = d
  eps_lo : (B - 1 + ε • (1 : Mat d)).PosSemidef
  eps_hi : (ε • (1 : Mat d) - (B - 1)).PosSemidef
  eta₁ : (η • (1 : Mat d) - ∑ i, (K i)ᴴ * K i).PosSemidef
  eta₂ : (η • (1 : Mat d) - ∑ i, K i * (K i)ᴴ).PosSemidef

/-- `m` solves the hierarchy `ṁ_n = v 𝖠_n(m) + γ 𝖡_n(m)`, `m_0 = m_1 ≡ 1`, `m_n(0) = 1`, on `[0, ∞)`
(`m n s = m_n(s)`) -/
def IsHier (v γ : ℝ) (m : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, m n 0 = 1) ∧ (∀ s, m 0 s = 1) ∧ (∀ s, m 1 s = 1) ∧
    ∀ n s, 0 ≤ s →
      HasDerivWithinAt (m n) (v * hA (fun j => m j s) n + γ * hB (fun j => m j s) n) (Set.Ici 0) s

/-- a family of solutions of the hierarchy with rates `(τ, l)` exists; `m τ l k 1 = m_k(τ, λ)` -/
def HierExists : Prop :=
  ∃ m : ℝ → ℝ → ℕ → ℝ → ℝ, ∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l)

/-- **Theorem A(b)**: `θ = 2γ/v ≥ θ₀` (`v = 0` allowed), uniform in `t ∈ ℕ`.
`E |m̃_k(ρ_t) − m_k(vt, γt)|² → 0`. -/
def TheoremA_b : Prop :=
  ∀ θ₀ : ℝ, 0 < θ₀ → ∀ k : ℕ, 2 ≤ k → ∀ m : ℝ → ℝ → ℕ → ℝ → ℝ,
    (∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l)) →
    ∀ (d : ℕ → ℕ) (ι : ℕ → Type) [∀ n, Fintype (ι n)] (B : ∀ n, Mat (d n)) (K : ∀ n, ι n → Mat (d n))
      (ε η : ℕ → ℝ),
      (∀ n, 2 ≤ d n) → (∀ n, NF (B n) (K n) (ε n) (η n)) →
      Tendsto (fun n => (d n : ℝ)) atTop atTop → Tendsto ε atTop (𝓝 0) → Tendsto η atTop (𝓝 0) →
      (∀ n, 0 < vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n))) →
      Tendsto (fun n => (ε n ^ 3 + ε n * η n + η n ^ 2)
        / (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))) atTop (𝓝 0) →
      (∀ n, θ₀ * vRate (kraus (B n) (K n)) ≤ 2 * gRate (kraus (B n) (K n))) →
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ t : ℕ,
        ∫ V, (mt k (chain (kraus (B n) (K n)) t 1 V)
            - m (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t) k 1) ^ 2
          ∂(pathMeasure t) ≤ δ

/-- **Theorem A(a)**: `(τ + λ) = (v + γ) t ≤ T`, uniform in such `t`. -/
def TheoremA_a : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ k : ℕ, 2 ≤ k → ∀ m : ℝ → ℝ → ℕ → ℝ → ℝ,
    (∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l)) →
    ∀ (d : ℕ → ℕ) (ι : ℕ → Type) [∀ n, Fintype (ι n)] (B : ∀ n, Mat (d n)) (K : ∀ n, ι n → Mat (d n))
      (ε η : ℕ → ℝ),
      (∀ n, 2 ≤ d n) → (∀ n, NF (B n) (K n) (ε n) (η n)) →
      Tendsto (fun n => (d n : ℝ)) atTop atTop → Tendsto ε atTop (𝓝 0) → Tendsto η atTop (𝓝 0) →
      (∀ n, 0 < vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n))) →
      Tendsto (fun n => (ε n ^ 3 + ε n * η n + η n ^ 2)
        / (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ t : ℕ,
        (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n))) * t ≤ T →
        ∫ V, (mt k (chain (kraus (B n) (K n)) t 1 V)
            - m (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t) k 1) ^ 2
          ∂(pathMeasure t) ≤ δ

/-- **Theorem A(b), entropy part**: for any family of laws `μ τ l` on `[0, ∞)` with moments `m_k(τ, λ)`,
`S(ρ_t) − (log d − ∫ x log x dμ_{vt,γt}) → 0` in probability, uniformly in `t ∈ ℕ`. -/
def TheoremA_entropy_b : Prop :=
  ∀ θ₀ : ℝ, 0 < θ₀ → ∀ m : ℝ → ℝ → ℕ → ℝ → ℝ,
    (∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l)) →
    ∀ μ : ℝ → ℝ → Measure ℝ,
    (∀ τ l, 0 ≤ τ → 0 ≤ l → IsProbabilityMeasure (μ τ l) ∧ μ τ l (Set.Iio 0) = 0 ∧
      ∀ k : ℕ, ∫ x, x ^ k ∂(μ τ l) = m τ l k 1) →
    ∀ (d : ℕ → ℕ) (ι : ℕ → Type) [∀ n, Fintype (ι n)] (B : ∀ n, Mat (d n)) (K : ∀ n, ι n → Mat (d n))
      (ε η : ℕ → ℝ),
      (∀ n, 2 ≤ d n) → (∀ n, NF (B n) (K n) (ε n) (η n)) →
      Tendsto (fun n => (d n : ℝ)) atTop atTop → Tendsto ε atTop (𝓝 0) → Tendsto η atTop (𝓝 0) →
      (∀ n, 0 < vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n))) →
      Tendsto (fun n => (ε n ^ 3 + ε n * η n + η n ^ 2)
        / (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))) atTop (𝓝 0) →
      (∀ n, θ₀ * vRate (kraus (B n) (K n)) ≤ 2 * gRate (kraus (B n) (K n))) →
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ t : ℕ,
        (pathMeasure t {V | δ ≤ |vNE (chain (kraus (B n) (K n)) t 1 V)
            - (Real.log (d n) - ∫ x, x * Real.log x
                ∂(μ (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t)))|}).toReal ≤ δ

/-- **Theorem A(a), entropy part**: as `TheoremA_entropy_b`, for `(v + γ) t ≤ T`. -/
def TheoremA_entropy_a : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ m : ℝ → ℝ → ℕ → ℝ → ℝ,
    (∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l)) →
    ∀ μ : ℝ → ℝ → Measure ℝ,
    (∀ τ l, 0 ≤ τ → 0 ≤ l → IsProbabilityMeasure (μ τ l) ∧ μ τ l (Set.Iio 0) = 0 ∧
      ∀ k : ℕ, ∫ x, x ^ k ∂(μ τ l) = m τ l k 1) →
    ∀ (d : ℕ → ℕ) (ι : ℕ → Type) [∀ n, Fintype (ι n)] (B : ∀ n, Mat (d n)) (K : ∀ n, ι n → Mat (d n))
      (ε η : ℕ → ℝ),
      (∀ n, 2 ≤ d n) → (∀ n, NF (B n) (K n) (ε n) (η n)) →
      Tendsto (fun n => (d n : ℝ)) atTop atTop → Tendsto ε atTop (𝓝 0) → Tendsto η atTop (𝓝 0) →
      (∀ n, 0 < vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n))) →
      Tendsto (fun n => (ε n ^ 3 + ε n * η n + η n ^ 2)
        / (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ t : ℕ,
        (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n))) * t ≤ T →
        (pathMeasure t {V | δ ≤ |vNE (chain (kraus (B n) (K n)) t 1 V)
            - (Real.log (d n) - ∫ x, x * Real.log x
                ∂(μ (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t)))|}).toReal ≤ δ

/-- the laws `μ_{τ,λ}` exist: for every solution family of the hierarchy there is a family of probability
measures on `[0, ∞)` with moments `m_k(τ, λ)` (Lemma 9(5)) -/
def MuExists : Prop :=
  ∀ m : ℝ → ℝ → ℕ → ℝ → ℝ, (∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l)) →
    ∃ μ : ℝ → ℝ → Measure ℝ, ∀ τ l, 0 ≤ τ → 0 ≤ l →
      IsProbabilityMeasure (μ τ l) ∧ μ τ l (Set.Iio 0) = 0 ∧ ∀ k : ℕ, ∫ x, x ^ k ∂(μ τ l) = m τ l k 1

end NoisyA

import BlockEquilibration.Statement

/-!
# Relative error when edges are sampled i.i.d.: statement

Audit surface for Theorem R of the note *Weak relative-error 2-designs when edges are sampled
i.i.d.* (2026-11-23, `BlockEquilibration/note/weak_random_edges.md`). Imports only Mathlib (through
`BlockEquilibration.Statement`). The proof is in `BlockEquilibration/RandomEdge/Main.lean`.

Model: `w : Gate n → ℝ` is a probability vector on ordered pairs of distinct sites; each step of the
sign chain applies `P_e` for an independent `e ∼ w`, so the `T`-step kernel is `P̄^T`,
`P̄ = ∑_e w_e P_e` (`avgKernel`). `cG` is any nonnegative lower bound for the cut weights
`w(∂A)` of the nonempty proper subsets `A` (the note's `c_G` is the best one).

## Main statements

* `TheoremR`: for all `T` and `σ, τ` of equal parity,
  `1 − (n−1)(1−κ)^T ≤ P̄^T(σ,τ)/π_s(τ) ≤ 1 + A_q (e^δ − 1)`, with `κ = p' c_G/2`,
  `p' = ((q−1)/(q+1))²`, `δ = (n−1)((q+1)/(q−1))(1−κ)^T` and `A_q = 2q²(1+q^{−n})/(q²−1)`.
* `TheoremRDepth`: `T ≥ (2/(p' c_G)) log(1.72 A_q (q+1) n/((q−1) ε))` gives relative error `≤ ε`.
* `TheoremRQubit`: `q = 2`, `T ≥ (18/c_G) log(17.2 n/ε)` gives relative error `≤ ε`.

This is the sign chain only. Its link to the circuit (the note's caveat) holds when every site is
touched, e.g. with a layer of single-site Haar gates before and after; that step is not stated here.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-- Gates are the ordered pairs of distinct sites. -/
def Gate.equivPair : Gate n ≃ {p : Fin n × Fin n // p.1 ≠ p.2} where
  toFun e := ⟨(e.fst, e.snd), e.ne⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Gate n) := Fintype.ofEquiv _ Gate.equivPair.symm

/-- `P̄ = ∑_e w_e P_e`, one step with an edge drawn from `w`. -/
def avgKernel (q : ℝ) (w : Gate n → ℝ) : Matrix (Config n) (Config n) ℝ :=
  ∑ e, w e • gateKernel q e

/-- The cut weight `w(∂A)`: total weight of the gates with exactly one endpoint in `A`. -/
def cutWeight (w : Gate n → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ e, if (e.fst ∈ A ↔ e.snd ∈ A) then 0 else w e

/-- `p' = ((q−1)/(q+1))²`. -/
def pPrime (q : ℝ) : ℝ := ((q - 1) / (q + 1)) ^ 2

/-- `κ = p' c_G / 2`. -/
def kappaR (q cG : ℝ) : ℝ := pPrime q * cG / 2

/-- `A_q = 2q²(1 + q^{−n})/(q² − 1)`. -/
def constA (n : ℕ) (q : ℝ) : ℝ := 2 * q ^ 2 * (1 + q⁻¹ ^ n) / (q ^ 2 - 1)

/-- `δ = (n−1)((q+1)/(q−1))(1−κ)^T`. -/
def deltaR (n : ℕ) (q cG : ℝ) (T : ℕ) : ℝ :=
  ((n : ℝ) - 1) * ((q + 1) / (q - 1)) * (1 - kappaR q cG) ^ T

/-- The hypotheses on the sampling: `w` is a probability vector and `cG ≥ 0` bounds every cut. -/
def IsCutBound (w : Gate n → ℝ) (cG : ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧ 0 ≤ cG ∧
    ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → cG ≤ cutWeight w A

/-- **Theorem R**: two-sided relative-error bound for the i.i.d.-edge sign chain. -/
def TheoremR : Prop :=
  ∀ (n : ℕ) (q : ℝ) (w : Gate n → ℝ) (cG : ℝ), 2 ≤ n → 1 < q → IsCutBound w cG →
    ∀ (T : ℕ) (σ τ : Config n), parity σ = parity τ →
      1 - ((n : ℝ) - 1) * (1 - kappaR q cG) ^ T ≤ (avgKernel q w ^ T) σ τ / sectorWeight q τ ∧
      (avgKernel q w ^ T) σ τ / sectorWeight q τ ≤
        1 + constA n q * (Real.exp (deltaR n q cG T) - 1)

/-- Theorem R, depth form: `T ≥ (2/(p' c_G)) log(1.72 A_q (q+1) n/((q−1) ε))` gives relative
error at most `ε`. -/
def TheoremRDepth : Prop :=
  ∀ (n : ℕ) (q : ℝ) (w : Gate n → ℝ) (cG ε : ℝ), 2 ≤ n → 1 < q → IsCutBound w cG → 0 < cG →
    0 < ε → ε ≤ 1 → ∀ T : ℕ,
    2 / (pPrime q * cG) * Real.log (1.72 * constA n q * (q + 1) * n / ((q - 1) * ε)) ≤ T →
    ∀ σ τ : Config n, parity σ = parity τ →
      |(avgKernel q w ^ T) σ τ / sectorWeight q τ - 1| ≤ ε

/-- Theorem R for qubits: `T ≥ (18/c_G) log(17.2 n/ε)` gives relative error at most `ε` (uniform
sampling of the edges of `G`: `c_G = mincut/|E|`). -/
def TheoremRQubit : Prop :=
  ∀ (n : ℕ) (w : Gate n → ℝ) (cG ε : ℝ), 2 ≤ n → IsCutBound w cG → 0 < cG →
    0 < ε → ε ≤ 1 → ∀ T : ℕ, 18 / cG * Real.log (17.2 * n / ε) ≤ T →
    ∀ σ τ : Config n, parity σ = parity τ →
      |(avgKernel 2 w ^ T) σ τ / sectorWeight 2 τ - 1| ≤ ε

end BlockEquilibration

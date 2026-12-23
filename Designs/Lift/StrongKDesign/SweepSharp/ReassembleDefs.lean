import StrongKDesign.BlockMiddle.HsSweepDefs
import StrongKDesign.Middle.SectorInduction

/-!
# Reassembly of a sector from its harmonic parts: interface

Definitions and the statement used by the sweep and matching middles (PDF Lemmas 9.1 and 9.2). A circuit is a finite
mixture of edge lists, `mixChan w ls = Σ_s w_s · chanList (ls s)`. The first mixture `(w₁, ls₁)` brings every harmonic
sector `(p - j, r - j)` of `(p, r)` within relative entropy `t` of Haar (`HarmLe`, any reference); the second one
`(w₂, ls₂)` contracts the squared Hilbert–Schmidt norm on `ker E` of the sector `(p, r)` by the factor `c` (`HsContr`).
Then every test of the sector `(p, r)` on the composition has `Σ_o |Δ_o| ≤ 2 √t + √(c · min p r)`
(`HarmonicReassembly`, proved in `StrongKDesign/SweepSharp/Reassemble.lean`). No step depends on the architecture.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The weights of a finite mixture: nonnegative with sum one. -/
structure IsMixWeight {σ : Type*} [Fintype σ] (w : σ → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ w s
  sum_eq_one : ∑ s, w s = 1

/-- The channel of the mixture `(w, ls)` on the sector `(p, p')` with reference `α`. -/
def mixChan {σ : Type*} [Fintype σ] (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : σ → ℝ)
    (ls : σ → List (Edge n)) : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  ∑ s, (w s : ℂ) • chanList p p' α (ls s)

/-- The projection onto the harmonic (traceless) part of the sector `(p, p')`: `1 − pairProj` when both `p` and `p'`
are positive, and `1` in the one-sided sectors. -/
def harmProj (n q : ℕ) : (p p' : ℕ) → (α : Type) → [Fintype α] → [DecidableEq α] →
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ
  | a + 1, b + 1, α, _, _ => 1 - pairProj a b α
  | 0, _, _, _, _ => 1
  | _ + 1, 0, _, _, _ => 1

/-- **Harmonic sector within `t`**: for every reference and every state supported on the harmonic part of the sector
`(p, p')`, `D(Φρ‖E Φρ) ≤ t`, `Φ` the mixture `(w, ls)`. -/
def HarmLe {σ : Type*} [Fintype σ] (n q p p' : ℕ) (w : σ → ℝ) (ls : σ → List (Edge n)) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q p p' × α) → harmProj n q p p' α * ρ = ρ →
      Rqc.Drel (mixChan p p' α w ls ρ) (haarCE p p' α (mixChan p p' α w ls ρ)) ≤ t

/-- **Hilbert–Schmidt contraction off Haar**: `‖Φ X‖₂² ≤ c ‖X‖₂²` for every `X` with `E X = 0`, every reference. -/
def HsContr {σ : Type*} [Fintype σ] (n q p p' : ℕ) (w : σ → ℝ) (ls : σ → List (Edge n)) (c : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
    haarCE p p' α X = 0 → hsN (mixChan p p' α w ls X) ≤ c * hsN X

/-- **Reassembly** (PDF Lemmas 9.1, 9.2): harmonic sectors `(p - j, r - j)` within `t` after `Φ₁`, followed by a
`c`-contraction `Φ₂`, give the whole sector `(p, r)`: `Σ_o |tr M_o (Φ₂Φ₁ρ) − tr M_o (Eρ)| ≤ 2√t + √(c · min p r)`. -/
def HarmonicReassembly : Prop :=
  ∀ (n q p r : ℕ), 1 ≤ q → ∀ (σ₁ σ₂ : Type) [Fintype σ₁] [Fintype σ₂] (w₁ : σ₁ → ℝ) (ls₁ : σ₁ → List (Edge n))
    (w₂ : σ₂ → ℝ) (ls₂ : σ₂ → List (Edge n)) (t c : ℝ), IsMixWeight w₁ → IsMixWeight w₂ → 0 ≤ t → 0 ≤ c →
    (∀ j a b : ℕ, a + j = p → b + j = r → HarmLe n q a b w₁ ls₁ t) → HsContr n q p r w₂ ls₂ c →
    ∀ (α Ω : Type) [Fintype α] [DecidableEq α] [Fintype Ω]
      (ρ : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ) (M : Ω → Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ),
      ρ ∈ Rqc.stateSet (PReg n q p r × α) → (∀ o, (M o).PosSemidef) → ∑ o, M o = 1 →
      ∑ o, |(M o * mixChan p r α w₂ ls₂ (mixChan p r α w₁ ls₁ ρ)).trace.re - (M o * haarCE p r α ρ).trace.re| ≤
        2 * Real.sqrt t + Real.sqrt (c * (min p r : ℕ))

end StrongKDesign

end

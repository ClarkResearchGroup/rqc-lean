import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Chan
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Const
import Misc.Designs.StrongKDesign.MiddleArbFree

/-!
# The annealed middle theorem: shared definitions

Notation of `Misc/Designs/StrongKDesign/RandomEdge/Annealed/Chan.lean` (`annChan p p' α T = Φ^T`, `Φ = Σ_e w_e E_e`).
This file fixes the
definitions that the tracks of `Notes/plans/ANNEALED_BRIEF.md` are written against: the entropy produced by one random
gate, the i.i.d. versions of the sector bounds of the middle theorem, and the two propositions `AnnEngine`
(per-gate relaxation) and `VAvg` (averaging over orders).

## Main definitions

* `gAvg p p' α ρ`: `g(ρ) = Σ_e w_e D(ρ‖E_e ρ)`;
* `SecLeI`, `EntropyLeI`, `QSecLeI`, `CohLeRI`, `PairWeightLeI`: `SecLe`, `EntropyLe`, `QSecLe`, `CohLeR`,
  `PairWeightLe` for `T` i.i.d. random gates;
* `AnnEngine n q k θ`, `VAvg n q`: propositions proved in track T4.

## Main results

* `SecLeI.mono`, `QSecLeI.mono`, `CohLeRI.mono`, `PairWeightLeI.mono`, `secLeI_two_sq_iff`.
-/

open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

section GAvg

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- Entropy produced by one random gate at `ρ`: `g(ρ) = Σ_e w_e D(ρ‖E_e ρ)`. -/
def gAvg (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : ℝ :=
  ∑ e : Edge n, unifW n e * Rqc.Drel ρ (gateCE p p' α e ρ)

end GAvg

/-- `SecLe` for `T` i.i.d. random gates. -/
def SecLeI (n q p p' T : ℕ) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q p p' × α) → ρ.PosDef →
      Rqc.Drel (annChan p p' α T ρ) (haarCE p p' α (annChan p p' α T ρ)) ≤ t

/-- `EntropyLe` for `T` i.i.d. random gates: `SecLeI` at `2 θ²`. -/
def EntropyLeI (n q p p' T : ℕ) (θ : ℝ) : Prop := SecLeI n q p p' T (2 * θ ^ 2)

/-- `QSecLe` for `T` i.i.d. random gates (inputs supported on `Q = 1 − pairProj`). -/
def QSecLeI (n q r r' T : ℕ) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
      Rqc.Drel (annChan (r + 1) (r' + 1) α T ρ) (haarCE (r + 1) (r' + 1) α (annChan (r + 1) (r' + 1) α T ρ)) ≤ t

/-- `CohLeR` for `T` i.i.d. random gates. -/
def CohLeRI (n q r r' : ℕ) (B : Finset (Fin n)) (T : ℕ) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → ρ.PosDef →
      Rqc.Drel (regionCE (r + 1) (r' + 1) α B (annChan (r + 1) (r' + 1) α T ρ))
        (Rqc.pinch (pairProj r r' α) (regionCE (r + 1) (r' + 1) α B (annChan (r + 1) (r' + 1) α T ρ))) ≤ t

/-- `PairWeightLe` (Lemma 5.2 hypothesis form) for `T` i.i.d. random gates. -/
def PairWeightLeI (n q r r' : ℕ) (B : Finset (Fin n)) (T : ℕ) (τ : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
      ((1 - regionPairKerProj (regionMixedEquiv (q := q) B (r + 1) (r' + 1) α)) *
        annChan (r + 1) (r' + 1) α T ρ).trace.re ≤ τ

/-- The per-gate relaxation engine: a static bound `x ≤ c g + β` along the trajectory `Φ^s ρ` for `s < N`,
`N ≥ (1 + A) Λ`, `0 ≤ c ≤ A`, gives `x_N ≤ tmin/2 + β`. Proved as `annEngine` (track T4). -/
def AnnEngine (n q k : ℕ) (θ : ℝ) : Prop :=
  ∀ (p p' : ℕ), p + p' ≤ k → ∀ (c A β : ℝ), 0 ≤ c → c ≤ A → 0 ≤ β →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      ρ.PosDef → ρ.trace.re = 1 → ∀ N : ℕ, (1 + A) * arbLam n q k θ ≤ N →
      (∀ s < N, Rqc.Drel (annChan p p' α s ρ) (haarCE p p' α (annChan p p' α s ρ)) ≤
        c * gAvg p p' α (annChan p p' α s ρ) + β) →
      Rqc.Drel (annChan p p' α N ρ) (haarCE p p' α (annChan p p' α N ρ)) ≤ midTmin k θ / 2 + β

/-- Averaging over orders: for every state and every prefix of `b − 1` consecutive positions, some order `v` has
`Σ_{j < b−1} D(ρ‖E_{(v j, v(j+1))}ρ) ≤ (b − 1) g(ρ)`. Proved as `vAvg` (track T4). -/
def VAvg (n q : ℕ) : Prop :=
  ∀ (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (b : ℕ), 1 ≤ b → b ≤ n →
    ∃ v : Fin n ≃ Fin n, ∑ j ∈ Finset.range (b - 1), vEdgeDrel p p' α v ρ j ≤ ((b : ℝ) - 1) * gAvg p p' α ρ

theorem SecLeI.mono {p p' T : ℕ} {t t' : ℝ} (h : SecLeI n q p p' T t) (ht : t ≤ t') : SecLeI n q p p' T t' :=
  fun α _ _ ρ hρ hpd => (h α ρ hρ hpd).trans ht

theorem QSecLeI.mono {r r' T : ℕ} {t t' : ℝ} (h : QSecLeI n q r r' T t) (ht : t ≤ t') : QSecLeI n q r r' T t' :=
  fun α _ _ ρ hρ hQ => (h α ρ hρ hQ).trans ht

theorem CohLeRI.mono {r r' : ℕ} {B : Finset (Fin n)} {T : ℕ} {t t' : ℝ} (h : CohLeRI n q r r' B T t)
    (ht : t ≤ t') : CohLeRI n q r r' B T t' :=
  fun α _ _ ρ hρ hpd => (h α ρ hρ hpd).trans ht

theorem PairWeightLeI.mono {r r' : ℕ} {B : Finset (Fin n)} {T : ℕ} {τ τ' : ℝ} (h : PairWeightLeI n q r r' B T τ)
    (ht : τ ≤ τ') : PairWeightLeI n q r r' B T τ' :=
  fun α _ _ ρ hρ hQ => (h α ρ hρ hQ).trans ht

theorem secLeI_two_sq_iff {p p' T : ℕ} {θ : ℝ} : SecLeI n q p p' T (2 * θ ^ 2) ↔ EntropyLeI n q p p' T θ :=
  Iff.rfl

end StrongKDesign

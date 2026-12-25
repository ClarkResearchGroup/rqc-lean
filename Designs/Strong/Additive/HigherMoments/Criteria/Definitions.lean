import Designs.Graphs.VirtualPath

/-!
# Entropy bounds for one window: definitions

A window `B` is a gate list that is a `g`-sweep (`IsGSweep g`), `v` a virtual order of the sites for `B` (`VPath`,
`Designs/Graphs/VirtualPath.lean`), `ρ` a state before the window and `ρ' = chanList B ρ` the state after it. The
bounds are hypotheses of the recursion over windows; they are proved in
`Designs/Strong/Additive/HigherMoments/Criteria/WindowBounds.lean` and
`Designs/Strong/Additive/HigherMoments/Criteria/CellCost.lean`.

## Main definitions

* `WinBound`: the relative entropy to the global twirl after a window is at most `c` times the entropy produced, plus
  `β`.
* `WinBlk`, `WinCoh`: the same for the sum over the blocks of some virtual order of the window, and for its first `b`
  sites.
* `CohLeR`: after a gate list, the coherence of the region-twirled state between the paired sector and its complement
  is at most `t` (the hypothesis of Eisert's Lemma 6.2, with the region as a parameter).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

section Windows

/-- Lemma 6.2 hypothesis form with the region `B` as a parameter: after the gate list `l`, the coherence of the
region-twirled state between the paired sector and its complement is at most `t`. -/
def CohLeR (n q r r' : ℕ) (B : Finset (Fin n)) (l : List (Edge n)) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → ρ.PosDef →
      Rqc.Drel (regionCE (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α l ρ))
        (Rqc.pinch (pairProj r r' α)
          (regionCE (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α l ρ))) ≤ t

/-- Per-window bound: after every `g`-sweep `B`, `D(ρ'‖Eρ') ≤ c (S(ρ') − S(ρ)) + β`, `ρ' = chanList B ρ`. -/
def WinBound (n q g p p' : ℕ) (c β : ℝ) : Prop :=
  ∀ B : List (Edge n), IsGSweep g B →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      ρ.PosDef → ρ.trace.re = 1 →
      Rqc.Drel (chanList p p' α B ρ) (haarCE p p' α (chanList p p' α B ρ)) ≤
        c * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ) + β

/-- Per-window bound for the blocks of some virtual order `v` of `B`. -/
def WinBlk (n q g p p' ℓ : ℕ) (c : ℝ) : Prop :=
  ∀ B : List (Edge n), IsGSweep g B → ∃ v : Fin n ≃ Fin n,
    ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      ρ.PosDef → ρ.trace.re = 1 →
      ∑ i : Fin (n / ℓ - 1), Rqc.Drel (chanList p p' α B ρ)
          (regionCE p p' α (blockSitesV v ℓ i) (chanList p p' α B ρ)) ≤
        c * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ)

/-- Per-window bound for the first `b` sites of some virtual order `v` of `B`. -/
def WinCoh (n q g p p' b : ℕ) (c : ℝ) : Prop :=
  ∀ B : List (Edge n), IsGSweep g B → ∃ v : Fin n ≃ Fin n,
    ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      ρ.PosDef → ρ.trace.re = 1 →
      Rqc.Drel (chanList p p' α B ρ) (regionCE p p' α (pathSitesV v 0 b) (chanList p p' α B ρ)) ≤
        c * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ)

end Windows

end StrongKDesign

end

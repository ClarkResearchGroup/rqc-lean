import Designs.Graphs.VirtualPath

/-!
# Entropy bounds for one window: definitions

A window `B` is a gate list that is a `g`-sweep (`IsGSweep g`), `v` a virtual order of the sites for `B` (`VPath`,
`Designs/Graphs/VirtualPath.lean`), `ρ` a state before the window and `ρ' = chanList B ρ` the state after it. The
bounds are hypotheses of the recursion over windows; they are proved in
`Designs/Strong/Additive/HigherMoments/Criteria/WindowBounds.lean`.

## Main definitions

* `WinBound`: the relative entropy to the global twirl after a window is at most `c` times the entropy produced, plus
  `β`.
* `WinBlk`, `WinCoh`: the same for the sum over the blocks of some virtual order of the window, and for its first `b`
  sites.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

section Windows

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

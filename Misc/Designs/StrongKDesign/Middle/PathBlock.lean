import Designs.KCopies.Step2GatesToRegion.PathBlock
import Designs.KCopies.Step2GatesToRegion.PathBlockRegister
import Designs.Constants.Basic
import Misc.Designs.StrongKDesign.Brickwork.Middle.Snake

/-!
# Entropy factorisation inside a path block (Eisert Lemma 4.3): superseded part

The part of `Designs/KCopies/Step2GatesToRegion/PathBlock.lean` that the main line does not use.

## Main declarations

* `snakeInterval`, `blockEdge_snakeInterval`, `Drel_snakeBlock_le_Kblk`: the same for an interval `[a, a + b)` of
  the snake path, whose block edges are the snake edges `snakeEdge L D (a + i)`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (blk groupTwirl groupTwirl_apply twirlDim IsCondExp isCondExp_groupTwirl groupTwirl_of_inRepCommutant
  inRepCommutant_groupTwirl Drel Drel_groupTwirl_le_of_gap Drel_nonneg posDef_groupTwirl trace_groupTwirl)

variable {n b q : ℕ}

/-! ## Blocks of the snake path -/

section Snake

/-- The positions `[a, a + b)` of the snake path, as a block `Fin b ↪ Fin (L ^ D)`. -/
def snakeInterval (L D a b : ℕ) (h : a + b ≤ L ^ D) : Fin b ↪ Fin (L ^ D) :=
  ⟨fun j => snake L D ⟨a + j, by omega⟩, fun j j' hjj => by
    have := congrArg Fin.val ((snake L D).injective hjj)
    exact Fin.ext (by simpa using this)⟩

/-- The block edges of a snake interval are the snake edges. -/
theorem blockEdge_snakeInterval {L D a b : ℕ} (h : a + b ≤ L ^ D) (i : Fin (b - 1)) :
    blockEdge (snakeInterval L D a b h) i = snakeEdge L D (a + i) (by have := i.2; omega) :=
  Subtype.ext rfl

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Eisert Lemma 4.3 on the snake path.** For the block of the positions `[a, a + b)` of the snake,
`2 ≤ b ≤ 3ℓ`, `1 ≤ p + p' ≤ k`, `PathGapGe q k Δ` with `Δ > 0` (paths of all lengths) and a density matrix `ρ ≻ 0`:
`D(ρ‖E_B ρ) ≤ ((12 k ℓ ln q + 3)/Δ + 4) Σ_{i < b − 1} D(ρ‖E_{a+i} ρ)`, where `E_{a+i}` is the twirl over a Haar gate
on the snake edge `snakeEdge L D (a + i)`. -/
theorem Drel_snakeBlock_le_Kblk {L D a b k ℓ : ℕ} (hq : 1 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hr : 1 ≤ p + p') (hrk : p + p' ≤ k) (hab : a + b ≤ L ^ D) (hb : 2 ≤ b) (hbℓ : b ≤ 3 * ℓ)
    (π : Fin (b - 1) → (UG (Fin q × Fin q) →ₜ* unitaryGroup (PReg (L ^ D) q p p' × α) ℂ))
    (hπ : ∀ i u, (π i u : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ) =
      parRep p p' (embedGate (snakeEdge L D (a + i) (by have := i.2; omega))
        (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ))
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef)
    (hρ1 : ρ.trace.re = 1) :
    Drel ρ (blockTwirl (snakeInterval L D a b hab) p p' α ρ) ≤
      ((12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ + 4) *
        ∑ i, Drel ρ (groupTwirl (haar (Fin q × Fin q)) (π i) ρ) :=
  Drel_blockTwirl_le_Kblk (snakeInterval L D a b hab) p p' α hq hΔ hgap hr hrk hb hbℓ π
    (fun i u => by rw [hπ i u, blockEdge_snakeInterval]) hρ hρ1

end Snake

end StrongKDesign

end

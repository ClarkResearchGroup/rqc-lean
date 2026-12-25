import Designs.TwoCopies.VoterReduction.LightConeProof
import Misc.Designs.Architectures.Grid.LightconeStatement
import Misc.Designs.Architectures.Grid.GridStatement

/-!
# Lightcone lower bound on the two-dimensional grid: proof

Proof of `LightconeGrid` (`Misc/Designs/Architectures/Grid/LightconeStatement.lean`): the potential `row + column` changes by at most
one along a grid edge (`gridAdj_potential`) and is `0` at one corner and `2(L − 1)` at the opposite one, so
`tau_ge_of_potential` (`Designs/TwoCopies/VoterReduction/LightConeProof.lean`) applies.

## Main results

* `StrongDesign.gridAdj_potential`, `StrongDesign.lightconeGrid : LightconeGrid`.
-/

open Finset

noncomputable section

namespace StrongDesign

theorem gridAdj_potential (L : ℕ) {a b : Fin (L * L)} (h : gridAdj L a b) :
    a.1 / L + a.1 % L ≤ b.1 / L + b.1 % L + 1 ∧ b.1 / L + b.1 % L ≤ a.1 / L + a.1 % L + 1 := by
  unfold gridAdj at h
  generalize a.1 / L = r₁ at *
  generalize a.1 % L = c₁ at *
  generalize b.1 / L = r₂ at *
  generalize b.1 % L = c₂ at *
  omega

theorem lightconeGrid : LightconeGrid := by
  intro L q M R _ S hq hG hS hR
  have hL : 2 ≤ L := by omega
  have hpos : 0 < L * L := Nat.mul_pos (by omega) (by omega)
  have hsplit : L * L - 1 = (L - 1) + L * (L - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  have hdiv : (L * L - 1) / L = L - 1 := by
    rw [hsplit, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : (L * L - 1) % L = L - 1 := by
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  refine tau_ge_of_potential hq hS (fun a => a.1 / L + a.1 % L) (fun k => gridAdj_potential L (hG k))
    (y := ⟨0, hpos⟩) (x := ⟨L * L - 1, by omega⟩) ?_
  simp only [Nat.zero_div, Nat.zero_mod, hdiv, hmod]
  omega

end StrongDesign

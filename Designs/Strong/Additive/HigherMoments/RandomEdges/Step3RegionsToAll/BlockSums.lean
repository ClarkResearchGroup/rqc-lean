import Designs.KCopies.Step2GatesToRegion.RelativeEntropyForm
import Designs.KCopies.Step5OneUnitaryOrTwo.Detect
import Designs.Graphs.Intervals
import Designs.KCopies.Step6DefectShrinks.Scaled
import RqcLean.Analysis.Sums

/-!
# The static estimate on one block

`A` is a set of sites and `Γ` a connected edge set on it (`ConnOn Γ A`). `σ` is a state of the sector `(r + 1, r' + 1)`,
positive definite and of trace one.

## Main results

* `Drel_latIndepCE_block_le`: the relative entropy to the independent twirl on `A` is at most `lcE(a_max)` times the sum
  of the edge terms over `Γ` plus `lem7C(a_max)` times `bellH α R A σ`. It adds Lemma 7
  (`Designs/KCopies/Step5OneUnitaryOrTwo/Detect.lean`) and the comparison of the shared twirl on `A` with the edge terms
  (`Designs/KCopies/Step2GatesToRegion/RelativeEntropyForm.lean`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q r r' k : ℕ} {Δ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- Lemma 7 and T2 on one block of `amin ≤ |A| ≤ amax` sites. -/
theorem Drel_latIndepCE_block_le (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hpk : (r + 1) + (r' + 1) ≤ k) {R : ℝ} (hR : 1 ≤ R) {Γ : Finset (Sym2 (Fin n))} {A : Finset (Fin n)}
    (hconn : ConnOn Γ A) (hne : Γ.Nonempty) {amin amax : ℕ} (hmin : amin ≤ A.card) (hmax : A.card ≤ amax)
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin) {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α A σ) ≤
      lcE q k Δ amax * ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z + lem7C q r r' amax * bellH α R A σ := by
  have hq1 : 1 ≤ q := by omega
  have hdA : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card := hd.trans (Nat.pow_le_pow_right (by omega) hmin)
  have h7 := Drel_latIndepCE_le_regionCE_add_bellH hq1 hdA hR hσ htr
  have hT2 := Drel_regionCE_le_connOn (r + 1) (r' + 1) α hq1 hΔ hgap (by omega) hpk hconn hne hσ htr
  have hsum : 0 ≤ ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z :=
    Finset.sum_nonneg fun z _ => edgeDE_nonneg _ _ α hσ htr z
  have hE : lcE q k Δ A.card * ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z ≤
      lcE q k Δ amax * ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z :=
    mul_le_mul_of_nonneg_right (lcE_mono hq1 k hΔ hmax) hsum
  have hH : 0 ≤ bellH α R A σ := bellH_nonneg hq1 (by linarith) A hσ
  have hc : 24 * (r + 1) * (r' + 1) * (10 + 52 / 5 * Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))))) =
      lem7C q r r' A.card := by
    unfold lem7C bellK0
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  have hB : 24 * (r + 1) * (r' + 1) * (10 + 52 / 5 * Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))))) *
      bellH α R A σ ≤ lem7C q r r' amax * bellH α R A σ := by
    rw [hc]
    exact mul_le_mul_of_nonneg_right (lem7C_mono hq1 r r' hmax) hH
  linarith

end StrongKDesign

end

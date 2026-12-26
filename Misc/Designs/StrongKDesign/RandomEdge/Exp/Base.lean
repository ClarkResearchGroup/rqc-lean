import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.PathConstants
import Misc.Designs.StrongKDesign.PairLevels.SectorLemmas

/-!
# Random gates drawn from a weight `w`: sector bounds, engine, transport

This file holds the part of `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/PathConstants.lean` that only
superseded results use.

Notation of `Designs/KCopies/Averages/RandomEdge.lean`: `w : Edge n → ℝ` a probability vector (`hw0 : ∀ e, 0 ≤ w e`,
`hw1 : ∑ e, w e = 1`), `Φ = Σ_e w_e E_e` (`avgGateCEw`), `Φ^T = annChanW p p' α w T`, `E = haarCE`,
`x(ρ) = D(ρ‖Eρ)`, `g_w(ρ) = Σ_e w_e D(ρ‖E_e ρ)` (`gAvgW`). This file holds the `w`-copies of the definitions and
general facts of `Annealed/Base.lean`, `Annealed/Chan.lean` (transport, pinching), `Annealed/Engine.lean`
(`annEngine`), `Annealed/QSector.lean` (continuity) and `Annealed/Weight.lean` (trace pairing).

## Main definitions

* `QSecLeW n q w r r' T t`: the same for states of the sector `(r + 1, r' + 1)` supported on `Q = 1 − pairProj`;
* `LvlStepW n q w r r' a T t`: the level step `x(σ) ≤ a g_w(σ) + t + D(Zσ‖E Zσ)` at `σ = Φ^T ρ₀`, `Z = pinch P`.

## Main results

* `polarIso_annChanW`, `rangeProj_mul_annChanW`, `annChanW_mul_rangeProj`, `pinch_annChanW`;
* `annW_continuousWithinAt`: `ρ ↦ x(Φ^T ρ)` is continuous on states;
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {θ : ℝ}

/-! ## Sector bounds for gates drawn from `w` -/

/-- `QSecLeI` for `T` i.i.d. gates on edges drawn from `w` (inputs supported on `Q = 1 − pairProj`). -/
def QSecLeW (n q : ℕ) (w : Edge n → ℝ) (r r' T : ℕ) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
      Rqc.Drel (annChanW (r + 1) (r' + 1) α w T ρ)
        (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α w T ρ)) ≤ t

/-- The level step at time `T`: `x(σ) ≤ a g_w(σ) + t + D(Zσ‖E Zσ)` for `σ = Φ^T ρ₀`, `Z = pinch (pairProj r r' α)`. -/
def LvlStepW (n q : ℕ) (w : Edge n → ℝ) (r r' : ℕ) (a : ℝ) (T : ℕ) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ0 : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ0 ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → ρ0.PosDef →
      Rqc.Drel (annChanW (r + 1) (r' + 1) α w T ρ0)
          (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α w T ρ0)) ≤
        a * gAvgW (r + 1) (r' + 1) α w (annChanW (r + 1) (r' + 1) α w T ρ0) + t +
          Rqc.Drel (Rqc.pinch (pairProj (n := n) (q := q) r r' α) (annChanW (r + 1) (r' + 1) α w T ρ0))
            (haarCE (r + 1) (r' + 1) α
              (Rqc.pinch (pairProj (n := n) (q := q) r r' α) (annChanW (r + 1) (r' + 1) α w T ρ0)))

theorem QSecLeW.mono {w : Edge n → ℝ} {r r' T : ℕ} {t t' : ℝ} (h : QSecLeW n q w r r' T t) (ht : t ≤ t') :
    QSecLeW n q w r r' T t' :=
  fun α _ _ ρ hρ hQ => (h α ρ hρ hQ).trans ht

theorem LvlStepW.mono {w : Edge n → ℝ} {r r' T : ℕ} {a t t' : ℝ} (h : LvlStepW n q w r r' a T t)
    (ht : t ≤ t') : LvlStepW n q w r r' a T t' :=
  fun α _ _ ρ hρ hpd => by have := h α ρ hρ hpd; linarith

/-! ## Transport along intertwiners and pinchings -/

section Transport

variable {p p' r r' : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {A : Matrix (PReg n q p p' × α) (PReg n q r r' × β) ℂ}

theorem polarIso_avgGateCEw (hA : IsSectorIntertwiner p p' r r' α β A) (w : Edge n → ℝ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Rqc.polarIso A * avgGateCEw p p' α w X * (Rqc.polarIso A)ᴴ =
      avgGateCEw r r' β w (Rqc.polarIso A * X * (Rqc.polarIso A)ᴴ) := by
  rw [avgGateCEw_apply, avgGateCEw_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, polarIso_gateCE hA]

theorem polarIso_annChanW (hA : IsSectorIntertwiner p p' r r' α β A) (w : Edge n → ℝ) (T : ℕ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Rqc.polarIso A * annChanW p p' α w T X * (Rqc.polarIso A)ᴴ =
      annChanW r r' β w T (Rqc.polarIso A * X * (Rqc.polarIso A)ᴴ) := by
  induction T generalizing X with
  | zero => rw [annChanW_zero, annChanW_zero]
  | succ T ih => rw [annChanW_succ', annChanW_succ', ih, polarIso_avgGateCEw hA]

theorem rangeProj_mul_annChanW (hA : IsSectorIntertwiner p p' r r' α β A) (w : Edge n → ℝ) (T : ℕ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Rqc.rangeProj A * annChanW p p' α w T X = annChanW p p' α w T (Rqc.rangeProj A * X) := by
  induction T generalizing X with
  | zero => rw [annChanW_zero, annChanW_zero]
  | succ T ih =>
    rw [annChanW_succ', annChanW_succ', ih, avgGateCEw_apply, avgGateCEw_apply, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_smul, rangeProj_mul_gateCE hA]

theorem annChanW_mul_rangeProj (hA : IsSectorIntertwiner p p' r r' α β A) (w : Edge n → ℝ) (T : ℕ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    annChanW p p' α w T X * Rqc.rangeProj A = annChanW p p' α w T (X * Rqc.rangeProj A) := by
  induction T generalizing X with
  | zero => rw [annChanW_zero, annChanW_zero]
  | succ T ih =>
    rw [annChanW_succ', annChanW_succ', ih, avgGateCEw_apply, avgGateCEw_apply, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.smul_mul, gateCE_mul_rangeProj hA]

end Transport

theorem pinch_annChanW {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hP : Rqc.InRepCommutant (parRepA p p' α) P)
    (w : Edge n → ℝ) (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Rqc.pinch P (annChanW p p' α w T X) = annChanW p p' α w T (Rqc.pinch P X) := by
  induction T generalizing X with
  | zero => rw [annChanW_zero, annChanW_zero]
  | succ T ih =>
    rw [annChanW_succ', annChanW_succ', ih, avgGateCEw_apply, avgGateCEw_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [LinearMap.map_smul, pinch_gateCE hP]

/-! ## Continuity and the reduction to `AFwdLe` -/

/-- `ρ ↦ D(Φ^T ρ‖E Φ^T ρ)` is continuous on states (`w`-copy of `annQ_continuousWithinAt`). -/
theorem annW_continuousWithinAt {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {p p' : ℕ}
    (T : ℕ) (α : Type) [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    ContinuousWithinAt (fun σ => Rqc.Drel (annChanW p p' α w T σ) (haarCE p p' α (annChanW p p' α w T σ)))
      (Rqc.stateSet (PReg n q p p' × α)) ρ := by
  set Φ := annChanW (n := n) (q := q) p p' α w T
  set E := haarCE (n := n) (q := q) p p' α
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hΦc : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hEc : Continuous E := LinearMap.continuous_of_finiteDimensional E
  have hΦs : Set.MapsTo Φ (Rqc.stateSet _) (Rqc.stateSet _) := fun σ hσ =>
    mem_stateSet_annChanW p p' α w hw0 hw1 T hσ
  have hEs : Set.MapsTo E (Rqc.stateSet _) (Rqc.stateSet _) := fun σ hσ =>
    ⟨hE.posSemidef σ hσ.1, by rw [hE.trace]; exact hσ.2⟩
  have hF : ContinuousOn (fun σ => Rqc.vnEntropy (E (Φ σ)) - Rqc.vnEntropy (Φ σ)) (Rqc.stateSet _) :=
    (Rqc.continuousOn_vnEntropy_stateSet.comp (hEc.comp hΦc).continuousOn (hEs.comp hΦs)).sub
      (Rqc.continuousOn_vnEntropy_stateSet.comp hΦc.continuousOn hΦs)
  have heq : ∀ σ ∈ Rqc.stateSet (PReg n q p p' × α),
      Rqc.Drel (Φ σ) (E (Φ σ)) = Rqc.vnEntropy (E (Φ σ)) - Rqc.vnEntropy (Φ σ) := fun σ hσ =>
    hE.Drel_eq_vnEntropy_sub' (hΦs hσ).1 (hΦs hσ).2
  exact (hF ρ hρ).congr heq (heq ρ hρ)

end StrongKDesign

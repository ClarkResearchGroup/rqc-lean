import PathGap.Contraction
import PathGap.Spectral
import RqcLean.Haar.Weingarten.CasimirBound
import RqcLean.Matrix.Projections.Eigenspaces

/-!
# Reduction of the three-site bound to finitely many orders: proof

Let `E₀ E₁ E₀ X = x X` at order `t + 1` with `overlap(q)² < x < 1`. Contractions commute with the twirls, so by the
three-site bound at order `t` every contraction of `X` vanishes, that is, `X` is traceless. The Casimir operator is
self-adjoint, commutes with the twirls and preserves traceless operators, so `X` can be chosen to be a Casimir
eigenvector as well. Its Casimir eigenvalue is large by `Rqc.Weingarten.casimir_ge_of_isTraceless`, and there the
eigenvalue `x` is excluded by `CasimirSectorBound`.

The three-site bound at one order and `CasimirSectorBound` are hypotheses here. For `q ≥ 3` both are proved
(`PathGap/SmallOrder/`, `PathGap/Sector/SectorBound.lean`) and combined in `PathGap/Main.lean` (`threeSiteTheorem`).

## Main results

* `threeSiteBound_succ`: the step from order `t` to order `t + 1`;
* **`reductionTheorem`**: the proposition `ReductionTheorem` of `PathGap/ReductionStatement.lean`.
-/

open Matrix

noncomputable section

namespace PathGap

/-- The three-site bound at order `t` and the bound on the sectors of large Casimir eigenvalue at order `t + 1` imply
the three-site bound at order `t + 1`. -/
theorem threeSiteBound_succ {q t t₀ : ℕ} (hq : 2 ≤ q) (h1 : 1 ≤ t₀) (ht : t₀ ≤ t + 1) (h2 : 2 * t₀ ≤ q ^ 3)
    (h : ThreeSiteBound q t)
    (hsec : CasimirSectorBound q (t + 1) (2 * t₀ * (q : ℝ) ^ 3 - 2 * t₀ * ((t₀ : ℝ) - 1))) :
    ThreeSiteBound q (t + 1) := by
  rw [threeSiteBound_iff_eigenvalue hq] at h ⊢
  intro x X hX hx hx1
  by_contra hlt
  have htr : Rqc.Weingarten.IsTraceless X := isTraceless_iff_contract.2 fun r s => by
    by_contra hne
    refine hlt (h x (contract r s X) hne ?_ hx1)
    rw [← contract_edgeTwirl, ← contract_edgeTwirl, ← contract_edgeTwirl, hx, map_smul]
  let W : Submodule ℂ (Op 3 q (t + 1)) := ⨅ r, ⨅ s, LinearMap.ker (contract r s)
  have hW : ∀ Y, Y ∈ W ↔ Rqc.Weingarten.IsTraceless Y := fun Y => by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, isTraceless_iff_contract]
  obtain ⟨L, Y, hYW, hY0, hxY, hLY⟩ := Rqc.exists_joint_eigenvector
    (A := edgeTwirlL q (t + 1) (n := 3) 0 ∘ₗ edgeTwirlL q (t + 1) (n := 3) 1 ∘ₗ edgeTwirlL q (t + 1) (n := 3) 0)
    (B := Rqc.Weingarten.casimirL)
    (fun Z => by
      simp only [LinearMap.comp_apply, edgeTwirlL_apply, Rqc.Weingarten.casimirL_apply, ← casimir_eq_casimir,
        casimir_edgeTwirl])
    Rqc.Weingarten.trace_casimir_conjTranspose_mul (W := W)
    (fun Z hZ => (hW _).2 ((hW Z).1 hZ).casimir) ((hW X).2 htr) hX hx
  have hL := Rqc.Weingarten.casimir_ge_of_isTraceless h1 ht (by simpa using h2) hY0 ((hW Y).1 hYW) hLY
  have hcard : (Fintype.card (Reg 3 q) : ℝ) = (q : ℝ) ^ 3 := by simp
  rw [hcard] at hL
  exact hlt (hsec L x Y hL hY0 hLY hxY hx1)

/-- **Reduction to finitely many orders.** If `1 ≤ t₀` and `2 t₀ ≤ q³`, the three-site bound at order `t₀ − 1` and the
bound on the sectors of large Casimir eigenvalue at all orders `t ≥ t₀` imply the three-site bound at every order. -/
theorem reductionTheorem : ReductionTheorem := by
  intro q t₀ hq h1 h2 h0 hsec t
  have hup : ∀ s, ThreeSiteBound q (t₀ - 1 + s) := fun s => by
    induction s with
    | zero => exact h0
    | succ s ih =>
      have hs : t₀ ≤ t₀ - 1 + s + 1 := by omega
      exact threeSiteBound_succ hq h1 hs h2 ih (hsec _ hs)
  have hdown : ∀ s, ThreeSiteBound q (t + s) → ThreeSiteBound q t := fun s => by
    induction s with
    | zero => exact id
    | succ s ih => exact fun h => ih (threeSiteBound_of_succ (by omega) h)
  exact hdown (t₀ - 1) (Nat.add_comm t _ ▸ hup t)

end PathGap

end

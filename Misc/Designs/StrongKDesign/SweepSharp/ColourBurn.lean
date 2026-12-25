import Designs.Strong.Additive.HigherMoments.Sweeps.ColouringBurnIn
import Designs.KCopies.Step4PairsAreRare.AfterLaterGates
import Designs.Strong.Additive.HigherMoments.Sweeps.Colouring
import Misc.Designs.StrongKDesign.SweepSharp.ColourLemma

/-!
# Burn-in: from a seed of constant accuracy to capped Bell weights: superseded part

The part of `Designs/Strong/Additive/HigherMoments/Sweeps/ColouringBurnIn.lean` that the main line does not use.

## Main declarations

* **`seed_burn_in`**: the combination, with the cap in the form used by `qsec_sweep_of_cap`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.SweepColour

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q r r' d : ℕ}

/-! ## The backward recursion -/

section Walk

variable {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-! ## Channel facts -/

theorem trace_mul_chanList (l : List (Edge n)) (M X : LatW) :
    (M * chanList (r + 1) (r' + 1) α l X).trace = (chanList (r + 1) (r' + 1) α l.reverse M * X).trace := by
  induction l generalizing M X with
  | nil => rfl
  | cons e l ih =>
    change (M * chanList (r + 1) (r' + 1) α l (gateCE (r + 1) (r' + 1) α e X)).trace = _
    rw [ih, ← (isCondExp_gateCE (r + 1) (r' + 1) α e).trace_mul, List.reverse_cons, chanList_append]
    rfl

/-- Closeness in half trace norm survives any gates. -/
theorem effClose_chanList {ρ σ : LatW} {β : ℝ} (h : EffClose ρ σ β) (l : List (Edge n)) :
    EffClose (chanList (r + 1) (r' + 1) α l ρ) (chanList (r + 1) (r' + 1) α l σ) β := by
  intro M hM hM1
  rw [trace_mul_chanList, trace_mul_chanList]
  refine h _ (posSemidef_chanList _ _ α _ hM) ?_
  have h1 := posSemidef_chanList (r + 1) (r' + 1) α l.reverse hM1
  rwa [map_sub, chanList_one] at h1

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- A positive semidefinite matrix with no weight on a projection is killed by it. -/
theorem proj_mul_eq_zero_of_trace {κ : Type*} [Fintype κ] [DecidableEq κ] {P X : Matrix κ κ ℂ} (hP : IsProj P)
    (hX : X.PosSemidef) (h : (P * X).trace.re = 0) : P * X = 0 := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.2 hX)
  have e : (C * P)ᴴ * (C * P) = P * (star C * C) * P := by
    rw [conjTranspose_mul, hP.1, star_eq_conjTranspose]
    simp only [Matrix.mul_assoc]
  have htr : ((C * P)ᴴ * (C * P)).trace = 0 := by
    have hpsd := posSemidef_conjTranspose_mul_self (C * P)
    have him := (Complex.nonneg_iff.1 hpsd.trace_nonneg).2
    have hre : ((C * P)ᴴ * (C * P)).trace.re = 0 := by
      rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.2]; exact h
    exact Complex.ext (by simpa using hre) (by simpa using him.symm)
  have h0 : C * P = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 htr
  have h1 : P * star C = 0 := by
    have := congrArg conjTranspose h0
    rwa [conjTranspose_mul, hP.1, conjTranspose_zero, ← star_eq_conjTranspose] at this
  rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]

/-- Gates preserve the weight of a global pair projector. -/
theorem trace_globalPair_chanList (hq : 2 ≤ q) (i : Fin (r + 1)) (j : Fin (r' + 1)) (l : List (Edge n)) (X : LatW) :
    (globalPair α i j * chanList (r + 1) (r' + 1) α l X).trace = (globalPair α i j * X).trace := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    change (globalPair α i j * chanList (r + 1) (r' + 1) α l (gateCE (r + 1) (r' + 1) α e X)).trace = _
    rw [ih, ← latPair_univ, re_trace_latPair_gateCE, gateCE_latPair_of_subset α hq e (Finset.mem_univ _)
      (Finset.mem_univ _)]

/-- Gates preserve harmonicity of positive semidefinite operators. -/
theorem harmonic_chanList (hq : 2 ≤ q) (l : List (Edge n)) {σ : LatW} (hσ : σ.PosSemidef)
    (h : (1 - pairProj (n := n) (q := q) r r' α) * σ = σ) :
    (1 - pairProj (n := n) (q := q) r r' α) * chanList (r + 1) (r' + 1) α l σ =
      chanList (r + 1) (r' + 1) α l σ := by
  have h0 : ∀ i j, globalPair (n := n) (q := q) α i j * chanList (r + 1) (r' + 1) α l σ = 0 := by
    intro i j
    refine proj_mul_eq_zero_of_trace ?_ (posSemidef_chanList _ _ α _ hσ) ?_
    · rw [← latPair_univ]
      exact ⟨conjTranspose_latPair α _ i j, latPair_mul_self α (by omega) _ i j⟩
    · rw [trace_globalPair_chanList hq]
      exact globalPair_weight_eq_zero hσ h i j
  rw [Matrix.sub_mul, Matrix.one_mul, pairProj_mul_eq_zero h0, sub_zero]

/-! ## Seed and burn-in -/

/-- **A seed of constant accuracy and a burn-in.** Sector `(r + 1, r' + 1)`, `d ≥ 2, r + 1, r' + 1`; a seed `W` with
`(1,1)` error `η`, `8 (r+1)(r'+1) η ≤ 1`, on a harmonic state `ρ₀`; then `T ≥ 3 d (log max(4, η⁻¹) + 2 L log q)`
sweeps of a connected graph. There is a harmonic state `σ` such that

* after any further gates `l`, the true state is within half trace norm `√(4 (r+1)(r'+1) η)` of `σ` evolved by `l`;
* `σ` evolved by any gates `l`, also mixed with the maximally mixed state, has `tr(K_S ·) ≤ 3 u_S` for `|S| ≤ L`.

The count does not depend on `n` except through `L`. -/
theorem seed_burn_in (hq : 2 ≤ q) (hn : 1 ≤ n) (hd : 2 ≤ d) (hr : r + 1 ≤ d) (hr' : r' + 1 ≤ d)
    {G : SimpleGraph (Fin n)} (hG : G.Connected) {Bs : ℕ → List (Edge n)}
    (hB : ∀ t u v, G.Adj u v → ∃ e ∈ Bs t, edgeSym e = s(u, v)) {a : ℕ} (W : Fin a → Edge n) {η : ℝ}
    (hη : 0 < η) (hη1 : 8 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * η ≤ 1)
    (hW : ParErrLe (lawAvg (q := q) W) 1 1 η) {ρ₀ : LatW}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {L T : ℕ}
    (hT : 3 * (d : ℝ) * (Real.log (max 4 η⁻¹) + 2 * L * Real.log q) ≤ T) :
    ∃ σ : LatW, σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) ∧
      (1 - pairProj (n := n) (q := q) r r' α) * σ = σ ∧
      (∀ l : List (Edge n), EffClose
        (chanList (r + 1) (r' + 1) α (List.ofFn W ++ winList Bs T ++ l) ρ₀)
        (chanList (r + 1) (r' + 1) α l σ) (Real.sqrt (4 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * η))) ∧
      ∀ (l : List (Edge n)) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → ∀ S : Finset (Fin n), S.card ≤ L →
        (bellK α S * chanList (r + 1) (r' + 1) α l (Rqc.mixId δ σ)).trace.re ≤ 3 * bellU q S := by
  have hq1 : 1 ≤ q := by omega
  set ρ := chanList (r + 1) (r' + 1) α (List.ofFn W) ρ₀ with hρdef
  have hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) := mem_stateSet_chanList _ _ α _ hρ₀
  have hQρ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ := harmonic_chanList hq _ hρ₀.1 hQ
  obtain ⟨σ₀, hσ₀, hQσ, hclose, hbell⟩ := simultaneous_bell hq hn hr hr' hη hη1 hρ hQρ
    (pairMarg_of_seed hq hn W hW hρ₀ hQ)
  refine ⟨chanList (r + 1) (r' + 1) α (winList Bs T) σ₀, mem_stateSet_chanList _ _ α _ hσ₀,
    harmonic_chanList hq _ hσ₀.1 hQσ, fun l => ?_, fun l δ hδ0 hδ1 S hS => ?_⟩
  · rw [List.append_assoc, chanList_append, ← hρdef, ← chanList_append (r + 1) (r' + 1) α (winList Bs T) l σ₀]
    exact effClose_chanList hclose _
  · have hne : Nonempty (PReg n q r r' × α) := by
      rcases isEmpty_or_nonempty (PReg n q (r + 1) (r' + 1) × α) with h | h
      · have := hρ₀.2
        simp [Matrix.trace] at this
      · obtain ⟨w⟩ := h
        exact ⟨(pairSplit α 0 0 w).2⟩
    refine re_trace_bellK_le_of_latPair fun i j => ?_
    have hD : (1 : ℝ) ≤ max 4 η⁻¹ := le_trans (by norm_num) (le_max_left _ _)
    have h1 := cap_of_bell_bounds hq hd hG hB hσ₀ hQσ hD hbell hT l S hS i j
    rw [chanList_append] at h1
    set τ := chanList (r + 1) (r' + 1) α l (chanList (r + 1) (r' + 1) α (winList Bs T) σ₀) with hτ
    have hu : (0 : ℝ) ≤ bellU q S := by unfold bellU; positivity
    have hmix : (latPair α S i j * chanList (r + 1) (r' + 1) α l
          (Rqc.mixId δ (chanList (r + 1) (r' + 1) α (winList Bs T) σ₀))).trace.re =
        (1 - δ) * (latPair α S i j * τ).trace.re + δ * bellU q S := by
      have e : (δ / (Fintype.card (PReg n q (r + 1) (r' + 1) × α) : ℝ)) * (latPair (q := q) α S i j).trace.re =
          δ * bellU q S := by
        rw [← re_trace_latPair_div (α := α) hq1 S i j]; ring
      rw [Rqc.mixId, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, chanList_one, ← hτ,
        Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, trace_smul,
        Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, e]
    rw [hmix]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - δ by linarith)
    have h3 : (1 - δ) * (2 * bellU q S) ≤ 2 * bellU q S :=
      mul_le_of_le_one_left (by linarith) (by linarith)
    have h4 : δ * bellU q S ≤ bellU q S := mul_le_of_le_one_left hu hδ1
    linarith

end Walk

end StrongKDesign.SweepColour

end

import Designs.KCopies.Pairs.GlobalPairsCentral
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.MixtureInvariance
import Designs.KCopies.Step2GatesToRegion.BlockAsRegion
import Designs.KCopies.Pairs.PairWeightOperator
import Designs.KCopies.Step5OneUnitaryOrTwo.Defect
import Designs.KCopies.Step2GatesToRegion.RelativeEntropyForm
import Designs.KCopies.Step3RegionsToAll.IndependentBisection

/-!
# Sector reduction for mixtures of circuits

Notation of `Designs/Strong/Additive/HigherMoments/RandomEdges/Step8PairsBack/Mixtures.lean`. The theorem on two cliques joined by few edges, for which these tools were written, is in
`Misc/Designs/StrongKDesign/RandomEdge/Window/`.

## Main results

* `win_pblock`: input in the paired sector; the polar isometry of `eprIso` transports the statement to the sector
  `(r, r')` with a larger reference.
* `win_mapErr_of_posDef`, `win_effect_dual`, `win_trace_pinch`, `win_haarCE_ev_one`: general lemmas used together with
  `win_pblock` in the sector step (`SectorStep.lean`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

/-! ## Generalities -/

/-- It is enough to bound the error on positive definite states. -/
theorem win_mapErr_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ Λ' : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {δ : ℝ}
    (h : ∀ ρ ∈ Rqc.stateSet ι, ρ.PosDef → ∀ M : Matrix ι ι ℂ, M.PosSemidef → (1 - M).PosSemidef →
      |(M * Λ ρ).trace.re - (M * Λ' ρ).trace.re| ≤ δ) : MapErr Λ Λ' δ := by
  intro ρ hρ M hM hM1
  have hc : ∀ F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, Continuous fun X => (M * F X).trace.re := fun F =>
    Complex.continuous_re.comp
      ((continuous_const.matrix_mul (LinearMap.continuous_of_finiteDimensional F)).matrix_trace)
  exact Rqc.le_of_le_on_posDef (f := fun X => |(M * Λ X).trace.re - (M * Λ' X).trace.re|) (g := fun _ => δ) hρ
    ((hc Λ).sub (hc Λ')).abs.continuousWithinAt continuousWithinAt_const fun σ hσ hpd => h σ hσ hpd M hM hM1

theorem win_trace_pinch {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (hPP : P * P = P)
    (X : Matrix ι ι ℂ) : (Rqc.pinch P X).trace = X.trace := by
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  rw [Rqc.pinch_apply, trace_add, Matrix.trace_mul_cycle, hPP, Matrix.trace_mul_cycle, hQQ, Matrix.sub_mul,
    Matrix.one_mul, trace_sub, add_sub_cancel]

section Sec

variable {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "SecM" => Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ

/-- An effect measured after a mixture of mass one is an effect measured before it. -/
theorem win_effect_dual {a : WinAlg n} (ha : GateMix 1 a) {M : SecM} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    ∃ M' : SecM, M'.PosSemidef ∧ (1 - M').PosSemidef ∧
      ∀ X : SecM, (M * winEv q p p' α a X).trace = (M' * X).trace := by
  obtain ⟨a', ha', hd⟩ := ha.exists_dual
  refine ⟨winEv q p p' α a' M, ha'.posSemidef hM, ?_, fun X => ?_⟩
  · have h1 := ha'.posSemidef (q := q) (p := p) (p' := p') hM1
    rwa [map_sub, ha'.map_one, Complex.ofReal_one, one_smul] at h1
  · rw [trace_mul_comm, hd, trace_mul_comm]

theorem win_haarCE_ev_one {a : WinAlg n} (ha : GateMix 1 a) (X : SecM) :
    haarCE p p' α (winEv q p p' α a X) = haarCE p p' α X := by
  rw [ha.haarCE_ev, Complex.ofReal_one, one_smul]

end Sec

section Mixed

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "SecW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- Input in the paired sector: transport to the sector `(r, r')`. -/
theorem win_pblock {a : WinAlg n} {c : ℝ} (ha : GateMix c a) {δ : ℝ}
    (hlow : MapErr (winEv q r r' ((Fin (r + 1) × Fin (r' + 1)) × α) a)
      (winEv q r r' ((Fin (r + 1) × Fin (r' + 1)) × α) winE) δ)
    {X : SecW} (hX : X.PosSemidef) (h1 : pairProj (n := n) (q := q) r r' α * X = X)
    (h2 : X * pairProj (n := n) (q := q) r r' α = X) {M : SecW} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    |(M * winEv q (r + 1) (r' + 1) α a X).trace.re - (M * haarCE (r + 1) (r' + 1) α X).trace.re| ≤
      X.trace.re * δ := by
  have hV := isSectorIntertwiner_eprIso (n := n) (q := q) r r' α
  have hPc := inRepCommutant_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hJJ : (Rqc.polarIso (eprIso (n := n) (q := q) r r' α))ᴴ * Rqc.polarIso (eprIso r r' α) = pairProj r r' α :=
    Rqc.conjTranspose_polarIso_mul_polarIso _
  have hid := Rqc.polarIso_mul_conjTranspose_idem (eprIso (n := n) (q := q) r r' α)
  have key : ∀ {b : WinAlg n} {d : ℝ}, GateMix d b → (M * winEv q (r + 1) (r' + 1) α b X).trace =
      (Rqc.polarIso (eprIso (n := n) (q := q) r r' α) * M * (Rqc.polarIso (eprIso (n := n) (q := q) r r' α))ᴴ *
        winEv q r r' ((Fin (r + 1) × Fin (r' + 1)) × α) b (Rqc.polarIso (eprIso (n := n) (q := q) r r' α) * X *
          (Rqc.polarIso (eprIso (n := n) (q := q) r r' α))ᴴ)).trace := by
    intro b d hb
    have e1 : pairProj r r' α * winEv q (r + 1) (r' + 1) α b X = winEv q (r + 1) (r' + 1) α b X := by
      rw [hb.mul_ev hPc, h1]
    have e2 : winEv q (r + 1) (r' + 1) α b X * pairProj r r' α = winEv q (r + 1) (r' + 1) α b X := by
      rw [hb.ev_mul hPc, h2]
    rw [← hb.polarIso hV X]
    conv_lhs => rw [← e2, ← e1, ← hJJ]
    generalize Rqc.polarIso (eprIso (n := n) (q := q) r r' α) = J
    generalize winEv q (r + 1) (r' + 1) α b X = W
    calc (M * (Jᴴ * J * W * (Jᴴ * J))).trace = (M * Jᴴ * J * W * Jᴴ * J).trace := by simp only [Matrix.mul_assoc]
      _ = (J * (M * Jᴴ * J * W * Jᴴ)).trace := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have k1 := key ha
  have k2 := key gateMix_winE
  rw [winEv_winE] at k2
  rw [k1, k2]
  have htr : (Rqc.polarIso (eprIso (n := n) (q := q) r r' α) * X *
      (Rqc.polarIso (eprIso (n := n) (q := q) r r' α))ᴴ).trace.re = X.trace.re := by
    have h5 := h1
    rw [← hJJ] at h5
    rw [trace_mul_comm, ← Matrix.mul_assoc]
    exact congrArg (fun Y => Y.trace.re) h5
  refine hlow.of_trace (hX.mul_mul_conjTranspose_same _) htr (hM.mul_mul_conjTranspose_same _) ?_
  have h3 := hM1.mul_mul_conjTranspose_same (Rqc.polarIso (eprIso (n := n) (q := q) r r' α))
  generalize Rqc.polarIso (eprIso (n := n) (q := q) r r' α) = J at hid h3 ⊢
  have hh : (1 - J * Jᴴ)ᴴ = 1 - J * Jᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hi : (1 - J * Jᴴ) * (1 - J * Jᴴ) = 1 - J * Jᴴ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hid, sub_self, sub_zero]
  have h4 := (Rqc.posSemidef_of_proj hh hi).add h3
  have e : 1 - J * Jᴴ + J * (1 - M) * Jᴴ = 1 - J * M * Jᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  rwa [e] at h4

end Mixed

end StrongKDesign

end

import ExactEntropy.Variance.PropA
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.Order
import RqcLean.Matrix.Frobenius
import RqcLean.Matrix.SpecSum
import RqcLean.Probability.Integrable
import RqcLean.Haar.MatrixIntegral
import ExactEntropy.HaarStep
import RqcLean.Matrix.EntropyGrad
import RqcLean.Matrix.Klein
import RqcLean.Matrix.Loewner

/-!
# The entropy gradient, its pulled-back average, and Jensen (route2 plan, row `Gradient`)

Conventions (checked numerically, `route2_note.tex` §3 with the factor form of plan §0.1):
* `gradS Y = −(log(Y/T) + S(Y))/T`, `T = re tr Y`, the Euclidean gradient of `Sm` at `Y ≻ 0`
  (`∇S(Y) = −L(Y/tr Y)/tr Y`): `Sm(Y + tE) = Sm Y + t·re tr(gradS Y · E) + O(t²)`.
  Defined by the continuous functional calculus (`cfc Real.log`), no derivative;
  `gradS_eq_eig` is the eigen form.
* `Nw Y W = re tr(Y W Y Wᴴ)` (`= ‖Y^{1/2} W Y^{1/2}‖₂²`); `Nw Y (gradS Y) = Gm Y` (`Nw_gradS`),
  `tr(Y gradS Y) = 0` (`trace_mul_gradS`).
* `push B k V Y = W_Vᴴ Y W_V` (`W = Walk.W`): the state after the `k` steps `V` started at `Y`,
  so `Pk B f k Y = ∫ f (push B k V Y) ∂P k` (`Pk_eq_integral`).
* `gradPk B k Y = E_V[W_V gradS(push V Y) W_Vᴴ]` (entrywise integrals over `Walk.P k`), the gradient
  of `Pk B Sm k` at `Y`.  With `Y = N₀ = GᴴG` (`step_swap`), the note's `Z̄ = G (gradPk B k N₀) Gᴴ`,
  whose linear term is `re tr(Z̄ C′)` and whose squared HS norm is `Nw N₀ (gradPk B k N₀)`
  (`frobSq_conj_eq_Nw`).
* Jensen: `Nw Y (gradPk B k Y) ≤ Pk B Gm k Y` (`Nw_gradPk_le`) and, for differences,
  `Nw Y (gradPk B k Y′ − gradPk B k Y) ≤ ∫ Nw (push V Y) (gradS (push V Y′) − gradS (push V Y))`
  (`jensen_N`).
* `EU_swap`: Fubini between a Haar `U`-integral and the `k`-step path integral.
-/

/-! **W3**: The generic first half (frame algebra, `gradS`, the weighted norm, Jensen for matrix integrals) moved to `RqcLean.Matrix.{Frame,EntropyGrad,Log}` (W3); the `push`/`Pk` half stays. -/

open Rqc
open MeasureTheory Matrix Rqc
open scoped ComplexOrder

noncomputable section

namespace Route2

open Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Topological preliminaries -/

theorem isClosed_specIn (a b : ℝ) : IsClosed (Rqc.specIn (d := d) a b) := by
  have e : Rqc.specIn (d := d) a b = {X : Mat | Xᴴ = X} ∩ ⋂ x : Fin d → ℂ,
      ({X : Mat | a * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ X *ᵥ x).re} ∩
        {X : Mat | (star x ⬝ᵥ X *ᵥ x).re ≤ b * (star x ⬝ᵥ x).re}) := by
    ext X; simp [Rqc.specIn, Matrix.IsHermitian, forall_and]
  rw [e]
  have hq : ∀ x : Fin d → ℂ, Continuous fun X : Mat => (star x ⬝ᵥ X *ᵥ x).re := fun x =>
    Complex.continuous_re.comp
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  refine IsClosed.inter (isClosed_eq continuous_id.matrix_conjTranspose continuous_id) ?_
  exact isClosed_iInter fun x =>
    (isClosed_le continuous_const (hq x)).inter (isClosed_le (hq x) continuous_const)

/-! ## The path push-forward `push` and the averaged gradient `gradPk` -/

/-- the state after the steps `V` (the walk's increments), started at `Y`: `W_Vᴴ Y W_V` -/
def push (B : Mat) (k : ℕ) (V : Fin k → Rqc.UG d) (Y : Mat) : Mat :=
  (Walk.W B k V)ᴴ * Y * Walk.W B k V

theorem push_zero (B : Mat) (V : Fin 0 → Rqc.UG d) (Y : Mat) : push B 0 V Y = Y := by
  simp [push, Walk.W]

theorem push_cons (B : Mat) (k : ℕ) (u : Rqc.UG d) (V : Fin k → Rqc.UG d) (Y : Mat) :
    push B (k + 1) (Fin.cons u V) Y = HaarTwirl.step B u (push B k V Y) := by
  unfold push
  rw [Walk.W_cons, step_eq]
  simp only [conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

theorem push_posDef {B : Mat} (hB : IsUnit B.det) (k : ℕ) (V : Fin k → Rqc.UG d) {Y : Mat}
    (hY : Y.PosDef) : (push B k V Y).PosDef :=
  hY.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (Walk.isUnit_W B hB k V))

theorem continuous_push (B : Mat) (k : ℕ) :
    Continuous fun p : Mat × (Fin k → Rqc.UG d) => push B k p.2 p.1 := by
  unfold push
  have hW : Continuous fun p : Mat × (Fin k → Rqc.UG d) => Walk.W B k p.2 :=
    (Walk.continuous_W B k).comp continuous_snd
  exact (hW.matrix_conjTranspose.matrix_mul continuous_fst).matrix_mul hW

theorem continuous_push_left (B : Mat) (k : ℕ) (Y : Mat) :
    Continuous fun V : Fin k → Rqc.UG d => push B k V Y := by
  unfold push
  have hW := Walk.continuous_W B k
  exact (hW.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hW

theorem push_mem_specIn {B : Mat} (hB : IsUnit B.det) (k : ℕ) {a b : ℝ} (ha : 0 < a) :
    ∃ a' b' : ℝ, 0 < a' ∧ ∀ Y ∈ Rqc.specIn (d := d) a b, ∀ V : Fin k → Rqc.UG d,
      push B k V Y ∈ Rqc.specIn a' b' := by
  induction k with
  | zero => exact ⟨a, b, ha, fun Y hY V => by rwa [push_zero]⟩
  | succ k ih =>
    obtain ⟨a', b', ha', h⟩ := ih
    refine ⟨a' / (Rqc.frobSq B⁻¹ + 1), max b' 0 * Rqc.frobSq B,
      div_pos ha' (by linarith [Rqc.frobSq_nonneg B⁻¹]), fun Y hY V => ?_⟩
    rw [← Fin.cons_self_tail V, push_cons]
    exact step_mem_specIn hB ha' (h Y hY _) _

/-- `P^k f (Y) = E f(W_Vᴴ Y W_V)` over the path measure (`Rqc.Chain.integral_chain` for the
newest-first process `push B · · Y`) -/
theorem Pk_eq_integral {f : Mat → ℝ} (hf : WinReg f) {B : Mat} (hB : IsUnit B.det) (k : ℕ)
    {Y : Mat} (hY : Y.PosDef) :
    Pk B f k Y = ∫ V, f (push B k V Y) ∂Walk.P k := by
  obtain ⟨a, b, ha, hab⟩ := posDef_mem_specIn hY
  have hc : ∀ s, Continuous fun U : Fin s → Rqc.UG d => f (push B s U Y) := fun s => by
    obtain ⟨a', b', ha', hm⟩ := push_mem_specIn hB s ha
    exact (hf a' b' ha').1.comp_continuous (continuous_push_left B s Y) fun U => hm Y hab U
  have h0 : ∀ V : Fin 0 → Rqc.UG d, push B 0 V Y = Y := fun V => push_zero B V Y
  have hs : ∀ (t : ℕ) (u : Rqc.UG d) (V : Fin t → Rqc.UG d),
      push B (t + 1) (Fin.cons u V) Y = HaarTwirl.step B u (push B t V Y) :=
    fun t u V => push_cons B t u V Y
  show Chain.kernelPow Rqc.haarU (HaarTwirl.step B) k f Y = _
  rw [← Chain.integral_chain
    (Chain.ChainIntegrable.of_continuous_process (X := fun t V => push B t V Y) h0 hs hc) k]
  exact (Chain.integral_eq_chain (X := fun t V => push B t V Y) h0 hs f k).symm

/-- the averaged pulled-back gradient `E_V[W_V gradS(W_Vᴴ Y W_V) W_Vᴴ]` (entrywise integrals) -/
def gradPk (B : Mat) (k : ℕ) (Y : Mat) : Mat :=
  mint (Walk.P k) fun V => Walk.W B k V * gradS (push B k V Y) * (Walk.W B k V)ᴴ

theorem gradPk_zero (B Y : Mat) : gradPk B 0 Y = gradS Y := by
  ext i j
  simp [gradPk, mint, push_zero, Walk.W, integral_const]

theorem continuous_gradPk_integrand {B : Mat} (hB : IsUnit B.det) (k : ℕ) {Y : Mat}
    (hY : Y.PosDef) :
    Continuous fun V : Fin k → Rqc.UG d =>
      Walk.W B k V * gradS (push B k V Y) * (Walk.W B k V)ᴴ := by
  have hW := Walk.continuous_W B k
  have hg : Continuous fun V : Fin k → Rqc.UG d => gradS (push B k V Y) :=
    continuousOn_gradS.comp_continuous (continuous_push_left B k Y) fun V => push_posDef hB k V hY
  exact (hW.matrix_mul hg).matrix_mul hW.matrix_conjTranspose

/-- continuity of `gradPk` on every spectral window -/
theorem continuousOn_gradPk {B : Mat} (hB : IsUnit B.det) (k : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (gradPk B k) (Rqc.specIn (d := d) a b) := by
  set S := Rqc.specIn (d := d) a b
  have : LocallyCompactSpace Mat := inferInstanceAs (LocallyCompactSpace (Fin d → Fin d → ℂ))
  have : LocallyCompactSpace S := (isClosed_specIn a b).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hPD : ∀ Y ∈ S, Y.PosDef := fun Y hY => specIn_posDef ha hY
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hW' : Continuous fun p : S × (Fin k → Rqc.UG d) => Walk.W B k p.2 :=
    (Walk.continuous_W B k).comp continuous_snd
  have hY' : Continuous fun p : S × (Fin k → Rqc.UG d) => (p.1 : Mat) :=
    continuous_subtype_val.comp continuous_fst
  have hg : Continuous fun p : S × (Fin k → Rqc.UG d) =>
      (Walk.W B k p.2 * gradS (push B k p.2 p.1) * (Walk.W B k p.2)ᴴ) i j := by
    have hp : Continuous fun p : S × (Fin k → Rqc.UG d) => push B k p.2 (p.1 : Mat) := by
      unfold push
      exact (hW'.matrix_conjTranspose.matrix_mul hY').matrix_mul hW'
    have hgr : Continuous fun p : S × (Fin k → Rqc.UG d) => gradS (push B k p.2 p.1) :=
      continuousOn_gradS.comp_continuous hp fun p => push_posDef hB k p.2 (hPD _ p.1.2)
    exact (((hW'.matrix_mul hgr).matrix_mul hW'.matrix_conjTranspose).matrix_elem i j)
  have h := continuous_parametric_integral_of_continuous (μ := Walk.P (d := d) k)
    (f := fun (Y : S) (V : Fin k → Rqc.UG d) =>
      (Walk.W B k V * gradS (push B k V Y) * (Walk.W B k V)ᴴ) i j) hg isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

/-- `tr(Y · gradPk B k Y) = 0` (the note's `tr Z̄ = 0`) -/
theorem trace_mul_gradPk {B : Mat} (hB : IsUnit B.det) (k : ℕ) {Y : Mat} (hY : Y.PosDef) :
    (Y * gradPk B k Y).trace = 0 := by
  have hc := continuous_gradPk_integrand hB k hY
  unfold gradPk
  rw [mint_mul_left _ hc, trace_mint (continuous_const.matrix_mul hc)]
  have h0 : ∀ V : Fin k → Rqc.UG d,
      (Y * (Walk.W B k V * gradS (push B k V Y) * (Walk.W B k V)ᴴ)).trace = 0 := by
    intro V
    have e : (Y * (Walk.W B k V * gradS (push B k V Y) * (Walk.W B k V)ᴴ)).trace
        = (push B k V Y * gradS (push B k V Y)).trace := by
      unfold push
      rw [← Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e, trace_mul_gradS (push_posDef hB k V hY)]
  simp only [h0, integral_zero]

/-- **Jensen**: `‖Z̄‖₂² = Nw Y (gradPk B k Y) ≤ P^k Gm (Y)` -/
theorem Nw_gradPk_le {B : Mat} (hB : IsUnit B.det) (k : ℕ) {Y : Mat} (hY : Y.PosDef) :
    Rqc.sandwichNormSq Y (gradPk B k Y) ≤ Pk B Rqc.vnGradSq k Y := by
  have hW := Walk.continuous_W B k
  have hg : Continuous fun V : Fin k → Rqc.UG d => gradS (push B k V Y) :=
    continuousOn_gradS.comp_continuous (continuous_push_left B k Y) fun V => push_posDef hB k V hY
  refine (Nw_mint_le hY hW hg).trans (le_of_eq ?_)
  rw [Pk_eq_integral WinReg_Gm hB k hY]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  exact Nw_gradS (push_posDef hB k V hY)

/-- **Jensen for differences** (`jensen_N`):
`Nw Y (gradPk Y′ − gradPk Y) ≤ E_V Nw (push V Y) (gradS (push V Y′) − gradS (push V Y))`. -/
theorem jensen_N {B : Mat} (hB : IsUnit B.det) (k : ℕ) {Y Y' : Mat} (hY : Y.PosDef)
    (hY' : Y'.PosDef) :
    Rqc.sandwichNormSq Y (gradPk B k Y' - gradPk B k Y) ≤
      ∫ V, Rqc.sandwichNormSq (push B k V Y) (gradS (push B k V Y') - gradS (push B k V Y)) ∂Walk.P k := by
  have hW := Walk.continuous_W B k
  have hg : ∀ {Z : Mat}, Z.PosDef →
      Continuous fun V : Fin k → Rqc.UG d => gradS (push B k V Z) := fun hZ =>
    continuousOn_gradS.comp_continuous (continuous_push_left B k _) fun V => push_posDef hB k V hZ
  unfold gradPk
  rw [mint_sub (continuous_gradPk_integrand hB k hY') (continuous_gradPk_integrand hB k hY)]
  have e : (fun V : Fin k → Rqc.UG d =>
      Walk.W B k V * gradS (push B k V Y') * (Walk.W B k V)ᴴ
        - Walk.W B k V * gradS (push B k V Y) * (Walk.W B k V)ᴴ)
      = fun V => Walk.W B k V * (gradS (push B k V Y') - gradS (push B k V Y)) * (Walk.W B k V)ᴴ := by
    funext V; rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  exact Nw_mint_le hY hW ((hg hY').sub (hg hY))

/-- **Fubini** between a Haar `U`-integral and the `k`-step path integral -/
theorem EU_swap (k : ℕ) {Φ : Rqc.UG d → (Fin k → Rqc.UG d) → ℝ}
    (hΦ : Continuous (Function.uncurry Φ)) :
    ∫ u, ∫ V, Φ u V ∂Walk.P k ∂Rqc.haarU = ∫ V, ∫ u, Φ u V ∂Rqc.haarU ∂Walk.P k :=
  integral_integral_swap (hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end Route2

#print axioms Route2.Pk_eq_integral
#print axioms Route2.continuousOn_gradPk
#print axioms Route2.trace_mul_gradPk
#print axioms Route2.Nw_gradPk_le
#print axioms Route2.jensen_N
#print axioms Route2.EU_swap

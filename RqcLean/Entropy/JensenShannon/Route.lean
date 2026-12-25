import RqcLean.Entropy.JensenShannon.Bounds
import RqcLean.Entropy.JensenShannon.Metric
import RqcLean.Haar.Conj
import RqcLean.Channel.CondExp

/-!
# Routing a conditional expectation along unitaries: metric bounds for the Jensen–Shannon divergence

Gap-free comparisons of `JS(ρ, E ρ)` for conditional expectations related by conjugation with a unitary, from
Virosztek's triangle inequality for `√JS` (`sqrt_qjs_triangle`) and data processing (`qjs_map_le_of_unital`).
They route a two-site twirl along a path with swaps (Lemma 3.1 of the bounded-degree strong-design notes).

## Main results

* `cjιL`: conjugation `X ↦ U X U†` as a linear map; `cjι_posDef`, `cjι_star_cjι`, `cjι_cjι_star`.
* `qjs_cjι`: unitary invariance, `JS(U ρ U†, U σ U†) = JS(ρ, σ)`.
* `sqrt_qjs_cjι_le_two`: if `U` commutes with `E ρ`, then `√JS(ρ, U ρ U†) ≤ 2 √JS(ρ, E ρ)`.
* `sqrt_qjs_route`: if `F X = U G(U† X U) U†`, then `√JS(ρ, F ρ) ≤ 2 √JS(ρ, U† ρ U) + √JS(ρ, G ρ)`.
-/

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- Conjugation `X ↦ U X U†` by a unitary, as a linear map. -/
def cjιL (U : UGι ι) : Mat →ₗ[ℂ] Mat where
  toFun X := cjι U X
  map_add' X Y := by simp only [cjι, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [cjι, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem cjιL_apply (U : UGι ι) (X : Mat) : cjιL U X = cjι U X := rfl

theorem cjι_posDef {X : Mat} (hX : X.PosDef) (U : UGι ι) : (cjι U X).PosDef := by
  have h := hX.conjTranspose_mul_mul_same (B := (U : Mat)ᴴ)
    (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2
      (isUnit_det_of_left_inverse (mul_conjTranspose_self_of_mem_unitaryGroup U.2))))
  simpa [cjι] using h

theorem cjι_posSemidef {X : Mat} (hX : X.PosSemidef) (U : UGι ι) : (cjι U X).PosSemidef :=
  hX.mul_mul_conjTranspose_same (U : Mat)

theorem cjι_star_cjι (U : UGι ι) (X : Mat) : cjι (star U) (cjι U X) = X := by
  show (U : Mat)ᴴ * ((U : Mat) * X * (U : Mat)ᴴ) * ((U : Mat)ᴴ)ᴴ = X
  rw [conjTranspose_conjTranspose,
    show (U : Mat)ᴴ * ((U : Mat) * X * (U : Mat)ᴴ) * (U : Mat) = ((U : Mat)ᴴ * U) * X * ((U : Mat)ᴴ * U) by
      simp only [Matrix.mul_assoc],
    conjTranspose_mul_self_of_mem_unitaryGroup U.2, Matrix.one_mul, Matrix.mul_one]

theorem cjι_cjι_star (U : UGι ι) (X : Mat) : cjι U (cjι (star U) X) = X := by
  show (U : Mat) * ((U : Mat)ᴴ * X * ((U : Mat)ᴴ)ᴴ) * (U : Mat)ᴴ = X
  rw [conjTranspose_conjTranspose,
    show (U : Mat) * ((U : Mat)ᴴ * X * (U : Mat)) * (U : Mat)ᴴ = ((U : Mat) * (U : Mat)ᴴ) * X * ((U : Mat) * (U : Mat)ᴴ) by
      simp only [Matrix.mul_assoc],
    mul_conjTranspose_self_of_mem_unitaryGroup U.2, Matrix.one_mul, Matrix.mul_one]

/-- The conjugation map is positive, trace preserving and unital. -/
theorem qjs_cjι_le (U : UGι ι) {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    qjs (cjι U ρ) (cjι U σ) ≤ qjs ρ σ :=
  qjs_map_le_of_unital (cjιL U) (fun X hX => cjι_posSemidef hX U) (fun X => trace_cjι U X)
    (by rw [cjιL_apply]; simp only [cjι, Matrix.mul_one]; exact mul_conjTranspose_self_of_mem_unitaryGroup U.2)
    hρ hσ

/-- **Unitary invariance of the Jensen–Shannon divergence**: `JS(U ρ U†, U σ U†) = JS(ρ, σ)`. -/
theorem qjs_cjι (U : UGι ι) {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    qjs (cjι U ρ) (cjι U σ) = qjs ρ σ := by
  refine le_antisymm (qjs_cjι_le U hρ hσ) ?_
  have h := qjs_cjι_le (star U) (cjι_posDef hρ U) (cjι_posDef hσ U)
  rwa [cjι_star_cjι, cjι_star_cjι] at h

/-- **The swap step.** If the unitary `U` commutes with `E ρ` (`U (E ρ) U† = E ρ`) for a conditional expectation
`E`, then `√JS(ρ, U ρ U†) ≤ √JS(ρ, E ρ) + √JS(E ρ, U ρ U†) = 2 √JS(ρ, E ρ)`. -/
theorem sqrt_qjs_cjι_le_two {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (U : UGι ι) {ρ : Mat} (hρ : ρ.PosDef)
    (hU : cjι U (E ρ) = E ρ) : √(qjs ρ (cjι U ρ)) ≤ 2 * √(qjs ρ (E ρ)) := by
  have hEρ := hE.posDef hρ
  have h1 := sqrt_qjs_triangle hρ hEρ (cjι_posDef hρ U)
  have h2 : qjs (E ρ) (cjι U ρ) = qjs ρ (E ρ) := by
    rw [← hU, qjs_cjι U hEρ hρ, hU, qjs_comm]
  rw [h2] at h1
  linarith

/-- **The routing step.** If `F X = U G(U† X U) U†` for a conditional expectation `G` and a unitary `U`, then with
`τ = U† ρ U`: `√JS(ρ, F ρ) = √JS(τ, G τ) ≤ √JS(τ, ρ) + √JS(ρ, G ρ) + √JS(G ρ, G τ) ≤ 2 √JS(ρ, τ) + √JS(ρ, G ρ)`. -/
theorem sqrt_qjs_route {F G : Mat →ₗ[ℂ] Mat} (hG : IsCondExp G) (U : UGι ι)
    (hF : ∀ X, F X = cjι U (G (cjι (star U) X))) {ρ : Mat} (hρ : ρ.PosDef) :
    √(qjs ρ (F ρ)) ≤ 2 * √(qjs ρ (cjι (star U) ρ)) + √(qjs ρ (G ρ)) := by
  set τ := cjι (star U) ρ with hτdef
  have hτ : τ.PosDef := cjι_posDef hρ (star U)
  have hGτ := hG.posDef hτ
  have hGρ := hG.posDef hρ
  have e : qjs ρ (F ρ) = qjs τ (G τ) := by
    rw [hF, ← hτdef]
    conv_lhs => rw [← cjι_cjι_star U ρ, ← hτdef]
    exact qjs_cjι U hτ hGτ
  rw [e]
  have h1 := sqrt_qjs_triangle hτ hρ hGτ
  have h2 := sqrt_qjs_triangle hρ hGρ hGτ
  have h3 : qjs (G ρ) (G τ) ≤ qjs ρ τ :=
    qjs_map_le_of_unital G hG.posSemidef hG.trace hG.map_one hρ hτ
  have h4 := Real.sqrt_le_sqrt h3
  rw [qjs_comm τ ρ] at h1
  linarith

end Rqc

import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import RqcLean.Channel.TesterPerturb

/-!
# An effect dominated by an invariant operator, as an effect on a state

The core of Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), Lemma 3.3, eq. (3.11). Let `H ⪰ 0` and
`0 ⪯ T ⪯ H`. With `G = √H` (`cfc Real.sqrt H`) and `W` the pseudo-inverse of `G`, the effect `F = W T W` satisfies
`0 ⪯ F ⪯ 1` and `G F G = T`. Moreover `G` commutes with every matrix that commutes with `H`. Consequently, for any
`Y` commuting with `H` and any `Z`, `Tr(T · Y Z Yᴴ) = Tr(F · Y (G Z G) Yᴴ)` (`trace_mul_conj_eq_of_factor`): the
pairing of `T` with `Y Z Yᴴ` is the acceptance probability of the effect `F` on the state `Y ρ₀ Yᴴ`,
`ρ₀ = G Z G`, the same `F` and `ρ₀` for all such `Y`.

## Main results

* `exists_sqrt_factor_effect`: `G = Gᴴ`, `G G = H`, `0 ⪯ F ⪯ 1`, `G F G = T`, and `G` commutes with the commutant
  of `H`;
* `trace_mul_conj_eq_of_factor`: `Tr(T Y Z Yᴴ) = Tr(F Y (G Z Gᴴ) Yᴴ)` for `Y` commuting with `G`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `cfc Real.sqrt H` is a Hermitian square root of `H ⪰ 0`, and it commutes with every matrix commuting with `H`. -/
theorem exists_hermitian_sqrt {H : Matrix m m ℂ} (hH : H.PosSemidef) :
    ∃ G : Matrix m m ℂ, Gᴴ = G ∧ G * G = H ∧ ∀ Y : Matrix m m ℂ, Commute H Y → Commute G Y := by
  have hHsa : IsSelfAdjoint H := hH.isHermitian
  refine ⟨cfc Real.sqrt H, (cfc_predicate Real.sqrt H : IsSelfAdjoint (cfc Real.sqrt H)).star_eq, ?_,
    fun Y hY => hY.cfc_real Real.sqrt⟩
  calc cfc Real.sqrt H * cfc Real.sqrt H = cfc (fun x => Real.sqrt x * Real.sqrt x) H :=
        (cfc_mul Real.sqrt Real.sqrt H).symm
    _ = cfc (id : ℝ → ℝ) H := by
        refine cfc_congr fun x hx => ?_
        rw [hH.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
        obtain ⟨i, rfl⟩ := hx
        exact Real.mul_self_sqrt (hH.eigenvalues_nonneg i)
    _ = H := cfc_id ℝ H hHsa

/-- **Factorization of a dominated effect.** For `H ⪰ 0` and `0 ⪯ T ⪯ H` there are `G = Gᴴ` with `G G = H` and an
effect `0 ⪯ F ⪯ 1` with `G F G = T`; `G` commutes with every matrix commuting with `H`. -/
theorem exists_sqrt_factor_effect {H T : Matrix m m ℂ} (hH : H.PosSemidef) (hT : T.PosSemidef)
    (hTH : (H - T).PosSemidef) :
    ∃ G F : Matrix m m ℂ, Gᴴ = G ∧ G * G = H ∧ F.PosSemidef ∧ (1 - F).PosSemidef ∧ G * F * G = T ∧
      ∀ Y : Matrix m m ℂ, Commute H Y → Commute G Y := by
  obtain ⟨G, hG, hGG, hcomm⟩ := exists_hermitian_sqrt hH
  obtain ⟨W, hW, h1, h2, hc⟩ := exists_hermitian_penrose_of_isHermitian (show G.IsHermitian from hG)
  refine ⟨G, W * T * W, hG, hGG, ?_, ?_, ?_, hcomm⟩
  · have := hT.mul_mul_conjTranspose_same W
    rwa [hW] at this
  · have z1 : W * G * G * W - W * G = 0 := by
      rw [sub_eq_zero, Matrix.mul_assoc (W * G) G W, hc, ← Matrix.mul_assoc, h2]
    have z2 : W * G * G * W - G * W = 0 := by
      rw [sub_eq_zero, sub_eq_zero.mp z1, hc]
    have key : W * (G * G - T) * Wᴴ + (1 - G * W)ᴴ * (1 - G * W) =
        (1 - W * T * W) + ((W * G * G * W - W * G) + (W * G * G * W - G * W)) := by
      simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hW, hG]
      noncomm_ring
    rw [z1, z2, add_zero, add_zero] at key
    rw [← key]
    refine PosSemidef.add ?_ (posSemidef_conjTranspose_mul_self _)
    rw [hGG]
    exact hTH.mul_mul_conjTranspose_same W
  · -- `T` lives on the support of `H = G G`
    have hT0 : T * (1 - W * G) = 0 := by
      refine mul_eq_zero_of_posSemidef_sub hT hTH ?_
      rw [← hGG, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc G G, ← Matrix.mul_assoc G W G, h1, sub_self]
    have hTr : T * (W * G) = T := by
      rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hT0
      exact hT0.symm
    have hTl : G * W * T = T := by
      have := congrArg conjTranspose hTr
      rwa [conjTranspose_mul, conjTranspose_mul, hT.isHermitian.eq, hW, hG] at this
    calc G * (W * T * W) * G = G * W * T * (W * G) := by simp only [Matrix.mul_assoc]
      _ = T := by rw [hTl, hTr]

omit [DecidableEq m] in
/-- With `T = G F G` and `Y` commuting with `G = Gᴴ`: `Tr(T · Y Z Yᴴ) = Tr(F · Y (G Z Gᴴ) Yᴴ)`. -/
theorem trace_mul_conj_eq_of_factor {G F Y : Matrix m m ℂ} (hG : Gᴴ = G) (hY : Commute G Y)
    (Z : Matrix m m ℂ) : (G * F * G * (Y * Z * Yᴴ)).trace = (F * (Y * (G * Z * Gᴴ) * Yᴴ)).trace := by
  have hY' : Yᴴ * G = G * Yᴴ := by
    have := congrArg conjTranspose hY.eq
    rwa [conjTranspose_mul, conjTranspose_mul, hG] at this
  rw [hG]
  calc (G * F * G * (Y * Z * Yᴴ)).trace = (F * (G * Y * Z * (Yᴴ * G))).trace := by
        rw [show G * F * G * (Y * Z * Yᴴ) = G * (F * G * (Y * Z * Yᴴ)) by simp only [Matrix.mul_assoc],
          trace_mul_comm]
        congr 1
        simp only [Matrix.mul_assoc]
    _ = (F * (Y * (G * Z * G) * Yᴴ)).trace := by
        rw [hY', hY.eq]
        simp only [Matrix.mul_assoc]

end Rqc

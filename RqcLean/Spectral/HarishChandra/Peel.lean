import RqcLean.Matrix.Cholesky
import RqcLean.Spectral.Psi
import RqcLean.Probability.Integrable
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import RqcLean.Haar.Basic
import RqcLean.Haar.Conj
import RqcLean.Spectral.Alternant

/-!
# HC stage S3: Haar peeling

`hc_plan.md`, stage S3 ("Haar peeling `ψ_α = E[π₁^{s₁} ψ^{(d−1)}(N)]`"); the matrix part (stage S2: the Schur
complement `schurC`, `posDef_schurC`, `pivots_succ`, `schurC_inv`, the block-diagonal unitary `embedU` and
`schurC_cj_embedU`) is in `RqcLean.Matrix.Cholesky` (namespace `Rqc.HC`).

* `psi_peel` (S3): `ψ_α(X) = E_V[ π₀(VXV†)^{α₀−δ₀} · ψ_{α∘succ}(schurC(VXV†)) ]`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace Rqc.HC

variable {k : ℕ}

/-! ## S3: Haar peeling -/

/-- the staircase is compatible with the successor embedding. -/
theorem staircase_succ (j : Fin k) :
    Rqc.Spherical.staircase (k + 1) j.succ = Rqc.Spherical.staircase k j := by
  unfold Rqc.Spherical.staircase
  simp only [Fin.val_succ]
  push_cast
  ring

/-- `embedU` is continuous, as a map into matrices. -/
theorem continuous_embedU_coe :
    Continuous fun U' : Rqc.UG k => (embedU U' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :=
  (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const
    Rqc.continuous_coe).matrix_submatrix _ _

/-- `embedU` is continuous. -/
theorem continuous_embedU : Continuous (embedU : Rqc.UG k → Rqc.UG (k + 1)) :=
  continuous_embedU_coe.subtype_mk (fun U' => (embedU U').2)

/-- **S3**: peeling the first pivot off `ψ_α` by Haar invariance. -/
theorem psi_peel {k : ℕ} (α : Fin (k + 1) → ℝ) {X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hX : X.PosDef) :
    Rqc.Spectral.psi α X = ∫ V, (Rqc.pivots (Rqc.cj V X) 0) ^ (α 0 - Rqc.Spherical.staircase (k + 1) 0)
        * Rqc.Spectral.psi (fun j => α j.succ) (schurC (Rqc.cj V X)) ∂Rqc.haarU := by
  set s : Fin (k + 1) → ℝ := fun i => α i - Rqc.Spherical.staircase (k + 1) i with hsdef
  set K : Rqc.UG (k + 1) → ℝ :=
    fun V => ∏ i, Rqc.pivots (Rqc.cj V X) i ^ s i with hKdef
  -- `K` agrees with `psiInt`, hence is continuous and integrable
  have hKeq : ∀ V, K V = Rqc.Spectral.psiInt s (X, V) := by
    intro V
    show (∏ i, Rqc.pivots (Rqc.cj V X) i ^ s i) = Rqc.Spectral.psiInt s (X, V)
    unfold Rqc.Spectral.psiInt Rqc.Spectral.psiDelta
    exact Finset.prod_congr rfl fun i _ => by rw [Rqc.pivots_eq (Rqc.cj_posDef hX V)]
  have hKcont : Continuous K := by
    have hKfun : K = fun V => Rqc.Spectral.psiInt s (X, V) := funext hKeq
    rw [hKfun]
    exact Rqc.Spectral.psiInt_continuous_V s (Rqc.Spectral.psiGood_of_posDef hX)
  have hKint : Integrable K Rqc.haarU := Rqc.integrable_of_continuous _ hKcont
  -- the pointwise peeling identity
  have hpt : ∀ (U' : Rqc.UG k) (V : Rqc.UG (k + 1)),
      K (embedU U' * V) =
        (Rqc.pivots (Rqc.cj V X) 0) ^ s 0 *
          ∏ j : Fin k, Rqc.pivots (Rqc.cj U' (schurC (Rqc.cj V X))) j ^ s j.succ := by
    intro U' V
    have hcocycle : Rqc.cj (embedU U' * V) X = Rqc.cj (embedU U') (Rqc.cj V X) :=
      (Rqc.cj_cj (embedU U') V X).symm
    have hVXpd : (Rqc.cj V X).PosDef := Rqc.cj_posDef hX V
    have hMpd : (Rqc.cj (embedU U') (Rqc.cj V X)).PosDef :=
      Rqc.cj_posDef hVXpd (embedU U')
    have h0 : Rqc.pivots (Rqc.cj (embedU U') (Rqc.cj V X)) 0 =
        Rqc.pivots (Rqc.cj V X) 0 := by
      rw [pivots_zero, pivots_zero, cj_embedU_zero_zero U' hVXpd.1]
    have hS : schurC (Rqc.cj (embedU U') (Rqc.cj V X)) =
        Rqc.cj U' (schurC (Rqc.cj V X)) := schurC_cj_embedU hVXpd U'
    show (∏ i : Fin (k + 1), Rqc.pivots (Rqc.cj (embedU U' * V) X) i ^ s i) = _
    rw [hcocycle, Fin.prod_univ_succ, h0]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pivots_succ hMpd, hS]
  -- integrating out `U'` produces `ψ` of the Schur complement
  have hU'int : ∀ V : Rqc.UG (k + 1),
      ∫ U', K (embedU U' * V) ∂Rqc.haarU =
        (Rqc.pivots (Rqc.cj V X) 0) ^ s 0 *
          Rqc.Spectral.psi (fun j => α j.succ) (schurC (Rqc.cj V X)) := by
    intro V
    have hpt' : ∀ U', K (embedU U' * V) =
        (Rqc.pivots (Rqc.cj V X) 0) ^ s 0 *
          ∏ j : Fin k, Rqc.pivots (Rqc.cj U' (schurC (Rqc.cj V X))) j ^
            ((fun j => α j.succ) j - Rqc.Spherical.staircase k j) := by
      intro U'
      rw [hpt U' V]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      show s j.succ = α j.succ - Rqc.Spherical.staircase k j
      rw [hsdef]
      exact staircase_succ j ▸ rfl
    simp_rw [hpt']
    rw [integral_const_mul, ← Rqc.Spectral.psi_def]
  -- Fubini + left-invariance to integrate out `V` on the other side
  have hjoint_cont : Continuous fun p : Rqc.UG (k + 1) × Rqc.UG k =>
      K (embedU p.2 * p.1) :=
    hKcont.comp ((continuous_embedU.comp continuous_snd).mul continuous_fst)
  have hjoint_int : Integrable
      (Function.uncurry fun (V : Rqc.UG (k + 1)) (U' : Rqc.UG k) =>
        K (embedU U' * V)) (Rqc.haarU.prod Rqc.haarU) :=
    Rqc.integrable_of_continuous _ hjoint_cont
  have hstep : ∫ V, K V ∂Rqc.haarU =
      ∫ V, ∫ U', K (embedU U' * V) ∂Rqc.haarU ∂Rqc.haarU := by
    rw [integral_integral_swap hjoint_int]
    have hinv : ∀ U' : Rqc.UG k,
        ∫ V, K (embedU U' * V) ∂Rqc.haarU = ∫ V, K V ∂Rqc.haarU :=
      fun U' => integral_mul_left_eq_self K (embedU U')
    simp_rw [hinv]
    simp
  have hpsi_eq : Rqc.Spectral.psi α X = ∫ V, K V ∂Rqc.haarU := by
    rw [Rqc.Spectral.psi_def]
  calc Rqc.Spectral.psi α X
      = ∫ V, K V ∂Rqc.haarU := hpsi_eq
    _ = ∫ V, ∫ U', K (embedU U' * V) ∂Rqc.haarU ∂Rqc.haarU := hstep
    _ = ∫ V, (Rqc.pivots (Rqc.cj V X) 0) ^ (α 0 - Rqc.Spherical.staircase (k + 1) 0) *
          Rqc.Spectral.psi (fun j => α j.succ) (schurC (Rqc.cj V X)) ∂Rqc.haarU := by
        congr 1
        funext V
        exact hU'int V

end Rqc.HC

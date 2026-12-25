import RqcLean.Matrix.Pivots.Cholesky
import RqcLean.Spectral.Psi
import RqcLean.Probability.Integrable
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import RqcLean.Haar.Basic
import RqcLean.Haar.Conj
import RqcLean.Spectral.Alternant

/-!
# Haar peeling of the first pivot

The identity `ψ_α = E[π₁^{s₁} ψ^{(d−1)}(N)]`; the Schur complement `schurC`,
`posDef_schurC`, `pivots_succ` and `schurC_inv` are in `RqcLean.Matrix.Pivots.Cholesky` (namespace `Rqc.HC`).

* `embedU U′`: the block-diagonal unitary `diag(1, U′)`; `cj_embedU_eq`, `cj_embedU_zero_zero`, `schurC_cj_embedU`:
  conjugation by it fixes the `(0,0)` entry and conjugates the Schur complement by `U′`;
* `psi_peel`: `ψ_α(X) = E_V[ π₀(VXV†)^{α₀−δ₀} · ψ_{α∘succ}(schurC(VXV†)) ]`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace Rqc.HC

variable {k : ℕ}

/-! ## The block-diagonal unitary `diag(1, U′)` -/

/-- the block-diagonal unitary `diag(1, U′)` -/
def embedU (U' : Rqc.UG k) : Rqc.UG (k + 1) :=
  ⟨(Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (U' : Matrix (Fin k) (Fin k) ℂ)).submatrix
      (splitZero k) (splitZero k), by
    rw [mem_unitaryGroup_iff_mul_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hU' : (U' : Matrix (Fin k) (Fin k) ℂ) * (U' : Matrix (Fin k) (Fin k) ℂ)ᴴ = 1 :=
      mul_conjTranspose_self_of_mem_unitaryGroup U'.2
    simp [hU']⟩

theorem cj_embedU_eq (U' : Rqc.UG k) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hM : M.IsHermitian) :
    Rqc.cj (embedU U') M =
      (Matrix.fromBlocks (blockA M) (blockB M * (U' : Matrix (Fin k) (Fin k) ℂ)ᴴ)
          ((U' : Matrix (Fin k) (Fin k) ℂ) * (blockB M)ᴴ)
          ((U' : Matrix (Fin k) (Fin k) ℂ) * blockD M * (U' : Matrix (Fin k) (Fin k) ℂ)ᴴ)
        ).submatrix (splitZero k) (splitZero k) := by
  have hA : (embedU U' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) =
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
        (U' : Matrix (Fin k) (Fin k) ℂ)).submatrix (splitZero k) (splitZero k) := rfl
  have hM' : M = (Matrix.fromBlocks (blockA M) (blockB M) (blockB M)ᴴ (blockD M)).submatrix
      (splitZero k) (splitZero k) := by
    rw [← submatrix_splitZero_symm M hM, Matrix.submatrix_submatrix]
    have hcomp : (splitZero k).symm ∘ (splitZero k) = id :=
      funext fun x => (splitZero k).symm_apply_apply x
    rw [hcomp, Matrix.submatrix_id_id]
  have hstar : (embedU U' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)ᴴ =
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
        ((U' : Matrix (Fin k) (Fin k) ℂ)ᴴ)).submatrix (splitZero k) (splitZero k) := by
    rw [hA, conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]
    simp
  show (embedU U' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) * M *
      (embedU U' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)ᴴ = _
  rw [hstar, hA]
  conv_lhs => rw [hM']
  rw [submatrix_mul_equiv, submatrix_mul_equiv]
  congr 1
  simp [Matrix.fromBlocks_multiply]

/-- conjugation by `embedU U′` fixes the `(0,0)` entry. -/
theorem cj_embedU_zero_zero (U' : Rqc.UG k) {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hM : M.IsHermitian) : Rqc.cj (embedU U') M 0 0 = M 0 0 := by
  rw [cj_embedU_eq U' M hM]
  simp [Matrix.submatrix_apply, blockA]

/-- conjugation by `embedU U′` conjugates the Schur complement by `U′`. -/
theorem schurC_cj_embedU {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hM : M.PosDef)
    (U' : Rqc.UG k) :
    schurC (Rqc.cj (embedU U') M) = Rqc.cj U' (schurC M) := by
  have h00 := posDef_diag_ne_zero hM
  have hcj00 : Rqc.cj (embedU U') M 0 0 = M 0 0 := cj_embedU_zero_zero U' hM.1
  have hcjHerm : (Rqc.cj (embedU U') M).IsHermitian :=
    (Rqc.cj_posDef hM (embedU U')).1
  have hblockA : blockA (Rqc.cj (embedU U') M) = blockA M := by
    ext i j; simp [blockA, hcj00]
  have hblockB : blockB (Rqc.cj (embedU U') M) =
      blockB M * (U' : Matrix (Fin k) (Fin k) ℂ)ᴴ := by
    ext i j
    have hij : i = 0 := Subsingleton.elim i 0
    subst hij
    rw [cj_embedU_eq U' M hM.1]
    simp [blockB, Matrix.submatrix_apply]
  have hblockD : blockD (Rqc.cj (embedU U') M) =
      (U' : Matrix (Fin k) (Fin k) ℂ) * blockD M * (U' : Matrix (Fin k) (Fin k) ℂ)ᴴ := by
    ext i j
    rw [cj_embedU_eq U' M hM.1]
    simp [blockD, Matrix.submatrix_apply]
  rw [← schurC_eq_block _ hcjHerm (hcj00 ▸ h00), hblockA, hblockB, hblockD]
  rw [← schurC_eq_block M hM.1 h00]
  have hBH : (blockB M * (U' : Matrix (Fin k) (Fin k) ℂ)ᴴ)ᴴ =
      (U' : Matrix (Fin k) (Fin k) ℂ) * (blockB M)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    congr 1
    exact Matrix.conjTranspose_conjTranspose _
  rw [hBH]
  unfold Rqc.cj
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-! ## Haar peeling -/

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

/-- Peeling the first pivot off `ψ_α` by Haar invariance. -/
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

import Designs.KCopies.TwoHalves.Hybrid
import Designs.Operational.Coherent.Basic

/-!
# Coherent queries: the purified experiment

The coherent version of the section "Pure dynamics" of `Designs/KCopies/TwoHalves/Hybrid.lean`. The input is purified (`vin`)
and each channel is replaced by its Stinespring isometry (`dil`), so that the state after `j` queries is the vector
`cpsi x v₀ U j`.

* `vecNormSq_cpsi`: the states `cpsi` are unit vectors.
* `ptr_cpsi`: the partial trace of `cpsi` over the environment is the mixed state after `j` queries (`coutP`).
* `CoherentExperiment.outcome_eq_vecNormSq`: the probability of an outcome is `‖(Sₒ ⊗ 1) cpsi‖²` when `Mₒ = Sₒᴴ Sₒ`.
-/

open Matrix MeasureTheory Rqc.Cascade
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment
open StrongKDesign

variable {n q t : ℕ}

/-- The state after `j` queries of the purified experiment, when the black box is `U`. -/
def cpsi (x : CoherentExperiment (Reg n q) t) [DecidableEq x.Kraus] (v₀ : Sp n q x.Memory x.Kraus 0 → ℂ)
    (U : Matrix (Reg n q) (Reg n q) ℂ) : (j : ℕ) → Sp n q x.Memory x.Kraus j → ℂ
  | 0 => v₀
  | j + 1 => if h : j < t then
      (oracle (x.query ⟨j, h⟩) U ⊗ₖ (1 : Matrix (Env n q x.Memory x.Kraus (j + 1)) (Env n q x.Memory x.Kraus (j + 1)) ℂ)) *ᵥ
        (dil (x.K ⟨j, h⟩) j *ᵥ cpsi x v₀ U j) else 0

theorem cpsi_succ (x : CoherentExperiment (Reg n q) t) [DecidableEq x.Kraus] (v₀ : Sp n q x.Memory x.Kraus 0 → ℂ)
    {j : ℕ} (hj : j < t) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    cpsi x v₀ U (j + 1) =
      (oracle (x.query ⟨j, hj⟩) U ⊗ₖ
        (1 : Matrix (Env n q x.Memory x.Kraus (j + 1)) (Env n q x.Memory x.Kraus (j + 1)) ℂ)) *ᵥ
          (dil (x.K ⟨j, hj⟩) j *ᵥ cpsi x v₀ U j) := by
  rw [cpsi, dite_eq_left_of_eq_true (eq_true hj)]

/-- The states of the purified experiment are unit vectors. -/
theorem vecNormSq_cpsi (x : CoherentExperiment (Reg n q) t) [DecidableEq x.Kraus]
    {v₀ : Sp n q x.Memory x.Kraus 0 → ℂ} (hv₀ : vecNormSq v₀ = 1) (U : UG (Reg n q)) :
    ∀ j ≤ t, vecNormSq (cpsi x v₀ (U : Matrix (Reg n q) (Reg n q) ℂ) j) = 1
  | 0, _ => hv₀
  | j + 1, hj => by
    have hj' : j < t := by omega
    have h₁ : (oracle (x.query ⟨j, hj'⟩) (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ
          (1 : Matrix (Env n q x.Memory x.Kraus (j + 1)) (Env n q x.Memory x.Kraus (j + 1)) ℂ))ᴴ *
        (oracle (x.query ⟨j, hj'⟩) (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ
          (1 : Matrix (Env n q x.Memory x.Kraus (j + 1)) (Env n q x.Memory x.Kraus (j + 1)) ℂ)) = 1 :=
      conjTranspose_kronecker_one_mul_self (oracle_isometry (x.query ⟨j, hj'⟩) U)
    have h₂ : (dil (x.K ⟨j, hj'⟩) j)ᴴ * dil (x.K ⟨j, hj'⟩) j = 1 := dil_isometry (x.K_sum ⟨j, hj'⟩) j
    rw [cpsi_succ x v₀ hj', vecNormSq_mulVec h₁, vecNormSq_mulVec h₂]
    exact vecNormSq_cpsi x hv₀ U j (by omega)

/-! ## The mixed state, query by query -/

/-- One round of a coherent experiment: the channel `K`, then the controlled query. -/
def cstep {N κ : Type} [Fintype N] [DecidableEq N] [Fintype κ] (f : N → Option Query) (U : Matrix (Reg n q) (Reg n q) ℂ)
    (K : κ → Matrix (Reg n q × N) (Reg n q × N) ℂ) (X : Matrix (Reg n q × N) (Reg n q × N) ℂ) :
    Matrix (Reg n q × N) (Reg n q × N) ℂ :=
  oracle f U * krausApply K X * (oracle f U)ᴴ

/-- The mixed state after `j` queries. -/
def coutP (x : CoherentExperiment (Reg n q) t) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    ℕ → Matrix (Reg n q × x.Memory) (Reg n q × x.Memory) ℂ
  | 0 => x.ρ
  | j + 1 => if h : j < t then cstep (x.query ⟨j, h⟩) U (x.K ⟨j, h⟩) (coutP x U j) else coutP x U j

theorem foldl_eq_coutP (x : CoherentExperiment (Reg n q) t) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    ∀ (m : ℕ) (hm : m ≤ t), Fin.foldl m (fun X (i : Fin m) =>
      cstep (x.query (Fin.castLE hm i)) U (x.K (Fin.castLE hm i)) X) x.ρ = coutP x U m
  | 0, _ => by simp [coutP]
  | m + 1, hm => by
    rw [Fin.foldl_succ_last]
    simp only [Fin.castLE_castSucc]
    rw [foldl_eq_coutP x U m (by omega), coutP, dite_eq_left_of_eq_true (eq_true (by omega : m < t))]
    rfl

theorem CoherentExperiment.run_eq_coutP (x : CoherentExperiment (Reg n q) t) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    x.run U = coutP x U t :=
  foldl_eq_coutP x U t le_rfl

/-- The mixed state is the partial trace of the pure one over the environment. -/
theorem ptr_cpsi (x : CoherentExperiment (Reg n q) t) [DecidableEq x.Kraus]
    {B : Matrix (Reg n q × x.Memory) (Reg n q × x.Memory) ℂ} (hB : B * Bᴴ = x.ρ)
    (U : Matrix (Reg n q) (Reg n q) ℂ) : ∀ j ≤ t, ptr (cpsi x (vin B) U j) = coutP x U j
  | 0, _ => by rw [coutP, ← hB]; exact ptr_vin B
  | j + 1, hj => by
    have hj' : j < t := by omega
    rw [cpsi_succ x _ hj', coutP, dite_eq_left_of_eq_true (eq_true hj'), ptr_kronecker_one_mulVec, ptr_dil,
      ptr_cpsi x hB U j (by omega)]
    rfl

/-- **The outcome probabilities as norms.** -/
theorem CoherentExperiment.outcome_eq_vecNormSq (x : CoherentExperiment (Reg n q) t) [DecidableEq x.Kraus]
    {B : Matrix (Reg n q × x.Memory) (Reg n q × x.Memory) ℂ} (hB : B * Bᴴ = x.ρ)
    {S : x.Outcome → Matrix (Reg n q × x.Memory) (Reg n q × x.Memory) ℂ} (hS : ∀ o, (S o)ᴴ * S o = x.M o)
    (U : Matrix (Reg n q) (Reg n q) ℂ) (o : x.Outcome) :
    (x.M o * x.run U).trace.re =
      vecNormSq ((S o ⊗ₖ (1 : Matrix (Env n q x.Memory x.Kraus t) (Env n q x.Memory x.Kraus t) ℂ)) *ᵥ
        cpsi x (vin B) U t) := by
  rw [x.run_eq_coutP U, ← ptr_cpsi x hB U t le_rfl, trace_mul_ptr, ← hS, vecNormSq_eq_re]
  congr 1
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul]

theorem CoherentExperiment.vecNormSq_vin (x : CoherentExperiment (Reg n q) t)
    {B : Matrix (Reg n q × x.Memory) (Reg n q × x.Memory) ℂ} (hB : B * Bᴴ = x.ρ) :
    vecNormSq (vin (κ := x.Kraus) B) = 1 := by
  classical
  have h := trace_mul_ptr (1 : Matrix (Reg n q × x.Memory) (Reg n q × x.Memory) ℂ) (vin (κ := x.Kraus) B)
  rw [Matrix.one_mul, ptr_vin, hB, x.ρ_trace, one_kronecker_one, one_mulVec] at h
  rw [vecNormSq_eq_re, ← h, Complex.one_re]

end ApproxDesign

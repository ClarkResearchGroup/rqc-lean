import RqcLean.Entropy.Klein
import RqcLean.Matrix.Functions.Log
import RqcLean.Matrix.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Basic properties of the von Neumann entropy and the relative entropy

All statements are for `Matrix ι ι ℂ` with `ι` any finite index type. A *state* is a matrix `ρ ⪰ 0` with
`re tr ρ = 1` (`stateSet ι`); `S = vnEntropy`, `D = Drel`, `η = Real.negMulLog` (`η x = −x log x`).

* **Doubly stochastic Jensen** `sum_negMulLog_le_doublyStochastic : Σⱼ η(xⱼ) ≤ Σₖ η(Σⱼ Pₖⱼ xⱼ)`.
* `vnEntropy_eq_sum_negMulLog : S(ρ) = Σ η(λᵢ)`; the rank-one eigenprojectors `eigProj` (`eq_sum_eigProj`,
  `sum_eigProj`, `posSemidef_eigProj`, `trace_eigProj`).
* **Entropy increase under unital positive trace-preserving maps.** The core inequality
  `sum_negMulLog_eig_le_diag_map : Σ η(λⱼ(ρ)) ≤ Σₖ η(re (Vᴴ Ψ(ρ) V)ₖₖ)` for a positive, unital, trace-preserving
  linear `Ψ` and a unitary `V`; its consequences `vnEntropy_le_map : S(ρ) ≤ S(Ψ ρ)` and
  `sum_negMulLog_eig_le_diag` (the diagonal of `ρ` in any orthonormal basis has larger entropy). No positive
  definiteness is needed. This covers twirls and conditional expectations, which are positive, unital and
  trace-preserving.
* `conjLin U X = U X Uᴴ`, unitary invariance `vnEntropy_conj`, and `vnEntropy_le_unitary_mix :
  S(ρ) ≤ S(Σ pᵢ Uᵢ ρ Uᵢᴴ)`.
* **Concavity** `vnEntropy_mix_ge : Σ pᵢ S(ρᵢ) ≤ S(Σ pᵢ ρᵢ)` (states, no positive definiteness).
* **Loewner modulus** `vnEntropy_loewner_log`: `a X ⪯ Y ⪯ b X ⇒ |S(X) − S(Y)| ≤ (1 − a/b) log d` for positive definite `X`, `Y`
  (`Matrix (Fin d) (Fin d) ℂ`), from concavity; on the way `0 ≤ S(ρ) ≤ log d` (`vnEntropy_nonneg_le_log`).
* **Mixture bounds**: `vnEntropy_mix_le : S(Σ pᵢ ρᵢ) ≤ Σ pᵢ S(ρᵢ) + Σ η(pᵢ)` (states, weights `pᵢ > 0`) and
  `Drel_mix_le : D(Σ pᵢ ρᵢ ‖ Σ pᵢ σᵢ) ≤ Σ pᵢ D(ρᵢ‖σᵢ) + Σ η(pᵢ)` (`σᵢ ≻ 0`), from the operator monotonicity
  of `log` (`re_trace_mul_mlog_ge_of_le`).
* **Convexity of `D(ρ‖·)`**: `convexOn_Drel_right` (on positive definite matrices) and `Drel_mix_right_le`.
* `vnEntropy_sub_eq_Drel`: `S(σ) − S(ρ) = D(ρ‖σ)` whenever `re tr(ρ log σ) = re tr(σ log σ)` (the identity
  `δ_E(ρ) = S(Eρ) − S(ρ) = D(ρ‖Eρ)` for a trace-preserving conditional expectation `E`).
* **Continuity**: `continuousOn_vnEntropy` (on Hermitian matrices of trace one), `continuousOn_vnEntropy_stateSet`,
  `continuousOn_vnEntropy_map`, `continuousOn_Drel_left`.
* **Density device** (positive definite to positive semidefinite): `mixId δ ρ = (1 − δ) ρ + δ I/|ι|`
  (`posDef_mixId`, `re_trace_mixId`, `tendsto_mixId`, `sum_smul_mixId`), and `le_of_le_on_posDef`: an inequality
  `f ≤ g` between functions continuous within `stateSet ι` that holds on positive definite states holds on all
  states;
* `StrongKDesign.trace_eq_one_of_mem_stateSet`: a state has trace `1` (as a complex number).
-/

noncomputable section

namespace Rqc

open Matrix

/-! ## Doubly stochastic Jensen inequality for `η = negMulLog` -/

section Jensen

/-- **Doubly stochastic Jensen**: for `P ≥ 0` with unit row and column sums and `x ≥ 0`,
`Σⱼ η(xⱼ) ≤ Σₖ η(Σⱼ Pₖⱼ xⱼ)`. -/
theorem sum_negMulLog_le_doublyStochastic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : κ → ι → ℝ) (x : ι → ℝ) (hP : ∀ k j, 0 ≤ P k j) (hrow : ∀ k, ∑ j, P k j = 1)
    (hcol : ∀ j, ∑ k, P k j = 1) (hx : ∀ j, 0 ≤ x j) :
    ∑ j, Real.negMulLog (x j) ≤ ∑ k, Real.negMulLog (∑ j, P k j * x j) := by
  have hJ : ∀ k, ∑ j, P k j * Real.negMulLog (x j) ≤ Real.negMulLog (∑ j, P k j * x j) := by
    intro k
    have h := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := P k) (p := x)
      (fun j _ => hP k j) (hrow k) (fun j _ => Set.mem_Ici.mpr (hx j))
    simpa only [smul_eq_mul] using h
  calc ∑ j, Real.negMulLog (x j) = ∑ j, (∑ k, P k j) * Real.negMulLog (x j) := by
        simp only [hcol, one_mul]
    _ = ∑ k, ∑ j, P k j * Real.negMulLog (x j) := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun k _ => hJ k

end Jensen

section Core
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## Entropy as a sum over eigenvalues -/

/-- `S(ρ) = Σ η(λᵢ)` for a Hermitian `ρ` of trace one -/
theorem vnEntropy_eq_sum_negMulLog {ρ : Mat} (hρ : ρ.IsHermitian) (htr : ρ.trace.re = 1) :
    vnEntropy ρ = ∑ i, Real.negMulLog (hρ.eigenvalues i) := by
  have hs : ∑ j, hρ.eigenvalues j = 1 := by
    have h := congrArg Complex.re hρ.trace_eq_sum_eigenvalues
    rw [htr, Complex.re_sum] at h
    rw [h]; rfl
  rw [vnEntropy_of_isHermitian hρ, entVec, hs]
  simp only [div_one, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]

/-! ## Entropy increase under unital positive trace-preserving maps -/

/-- **Core inequality.** For a positive, unital, trace-preserving linear map `Ψ`, a state-like `ρ ⪰ 0` and a
unitary `V`: `Σⱼ η(λⱼ(ρ)) ≤ Σₖ η(re (Vᴴ Ψ(ρ) V)ₖₖ)`. The weights `Pₖⱼ = re (Vᴴ Ψ(uⱼuⱼᴴ) V)ₖₖ` form a doubly
stochastic matrix. -/
theorem sum_negMulLog_eig_le_diag_map {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Ψ : Mat →ₗ[ℂ] Matrix κ κ ℂ) (hpos : ∀ X : Mat, X.PosSemidef → (Ψ X).PosSemidef)
    (hunit : Ψ 1 = 1) (htp : ∀ X : Mat, (Ψ X).trace = X.trace)
    {ρ : Mat} (hρ : ρ.PosSemidef) {V : Matrix κ κ ℂ} (hV : V ∈ unitaryGroup κ ℂ) :
    ∑ j, Real.negMulLog (hρ.1.eigenvalues j) ≤ ∑ k, Real.negMulLog ((Vᴴ * Ψ ρ * V) k k).re := by
  obtain ⟨P, hPdef⟩ : ∃ P : κ → ι → ℝ, P = fun k j => ((Vᴴ * Ψ (eigProj hρ.1 j) * V) k k).re :=
    ⟨_, rfl⟩
  have hP : ∀ k j, 0 ≤ P k j := fun k j => by
    have h := ((hpos _ (posSemidef_eigProj hρ.1 j)).conjTranspose_mul_mul_same V).diag_nonneg (i := k)
    rw [hPdef]
    exact (Complex.nonneg_iff.mp h).1
  have hrow : ∀ k, ∑ j, P k j = 1 := fun k => by
    have e : ∑ j, P k j = ((Vᴴ * Ψ (∑ j, eigProj hρ.1 j) * V) k k).re := by
      simp only [hPdef, map_sum, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, Complex.re_sum]
    rw [e, sum_eigProj, hunit, Matrix.mul_one, conjTranspose_mul_self_of_mem_unitaryGroup hV]
    simp
  have hcol : ∀ j, ∑ k, P k j = 1 := fun j => by
    have e : ∑ k, P k j = (Vᴴ * Ψ (eigProj hρ.1 j) * V).trace.re := by
      simp only [hPdef, Matrix.trace, Matrix.diag, Complex.re_sum]
    rw [e, trace_mul_comm, ← Matrix.mul_assoc, mul_conjTranspose_self_of_mem_unitaryGroup hV,
      Matrix.one_mul, htp, trace_eigProj, Complex.one_re]
  have hd : ∀ k, ((Vᴴ * Ψ ρ * V) k k).re = ∑ j, P k j * hρ.1.eigenvalues j := fun k => by
    have hρs := congrArg Ψ (eq_sum_eigProj hρ.1)
    rw [hρs]
    simp only [hPdef, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
      Complex.re_ofReal_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hJ := sum_negMulLog_le_doublyStochastic P hρ.1.eigenvalues hP hrow hcol hρ.eigenvalues_nonneg
  exact hJ.trans (le_of_eq (Finset.sum_congr rfl fun k _ => by rw [hd k]))

/-- the diagonal of `ρ ⪰ 0` in any orthonormal basis has entropy at least that of the spectrum -/
theorem sum_negMulLog_eig_le_diag {ρ : Mat} (hρ : ρ.PosSemidef) {V : Mat} (hV : V ∈ unitaryGroup ι ℂ) :
    ∑ j, Real.negMulLog (hρ.1.eigenvalues j) ≤ ∑ k, Real.negMulLog ((Vᴴ * ρ * V) k k).re := by
  simpa using sum_negMulLog_eig_le_diag_map (LinearMap.id) (fun X h => by simpa using h) (by simp)
    (fun X => by simp) hρ hV

/-- **Entropy increase**: `S(ρ) ≤ S(Ψ ρ)` for a positive, unital, trace-preserving linear map `Ψ` and a state
`ρ`. -/
theorem vnEntropy_le_map {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Ψ : Mat →ₗ[ℂ] Matrix κ κ ℂ) (hpos : ∀ X : Mat, X.PosSemidef → (Ψ X).PosSemidef)
    (hunit : Ψ 1 = 1) (htp : ∀ X : Mat, (Ψ X).trace = X.trace)
    {ρ : Mat} (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) :
    vnEntropy ρ ≤ vnEntropy (Ψ ρ) := by
  have hσ := hpos ρ hρ
  have hσtr : (Ψ ρ).trace.re = 1 := by rw [htp]; exact htr
  rw [vnEntropy_eq_sum_negMulLog hρ.1 htr, vnEntropy_eq_sum_negMulLog hσ.1 hσtr]
  have h := sum_negMulLog_eig_le_diag_map Ψ hpos hunit htp hρ hσ.1.eigenvectorUnitary.2
  rw [eig_conj_self hσ.1] at h
  simpa using h

/-! ## Unitary conjugation and mixtures of unitaries -/

/-- conjugation `X ↦ U X Uᴴ` as a linear map -/
def conjLin (U : Mat) : Mat →ₗ[ℂ] Mat where
  toFun X := U * X * Uᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

omit [DecidableEq ι] in
theorem conjLin_apply (U X : Mat) : conjLin U X = U * X * Uᴴ := rfl

theorem vnEntropy_le_conj {U : Mat} (hU : U ∈ unitaryGroup ι ℂ) {ρ : Mat} (hρ : ρ.PosSemidef)
    (htr : ρ.trace.re = 1) : vnEntropy ρ ≤ vnEntropy (U * ρ * Uᴴ) :=
  vnEntropy_le_map (conjLin U) (fun X hX => hX.mul_mul_conjTranspose_same U)
    (by rw [conjLin_apply, Matrix.mul_one, mul_conjTranspose_self_of_mem_unitaryGroup hU])
    (fun X => trace_conj_of_isometry (conjTranspose_mul_self_of_mem_unitaryGroup hU) X) hρ htr

/-- **Unitary invariance** of the entropy of a state -/
theorem vnEntropy_conj {U : Mat} (hU : U ∈ unitaryGroup ι ℂ) {ρ : Mat} (hρ : ρ.PosSemidef)
    (htr : ρ.trace.re = 1) : vnEntropy (U * ρ * Uᴴ) = vnEntropy ρ := by
  refine le_antisymm ?_ (vnEntropy_le_conj hU hρ htr)
  have hU' := conjTranspose_mem_unitaryGroup hU
  have h := vnEntropy_le_conj hU' (hρ.mul_mul_conjTranspose_same U)
    (by rw [trace_conj_of_isometry (conjTranspose_mul_self_of_mem_unitaryGroup hU)]; exact htr)
  have e : Uᴴ * (U * ρ * Uᴴ) * Uᴴᴴ = ρ := by
    rw [conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc,
      conjTranspose_mul_self_of_mem_unitaryGroup hU, Matrix.mul_one, ← Matrix.mul_assoc,
      conjTranspose_mul_self_of_mem_unitaryGroup hU, Matrix.one_mul]
  rwa [e] at h

/-! ## Mixtures -/

omit [DecidableEq ι] in
/-- `re tr((Σ pᵢ ρᵢ) M) = Σ pᵢ re tr(ρᵢ M)` -/
theorem re_trace_sum_smul_mul {κ : Type*} (s : Finset κ) (p : κ → ℝ) (ρ : κ → Mat) (M : Mat) :
    ((∑ i ∈ s, p i • ρ i) * M).trace.re = ∑ i ∈ s, p i * (ρ i * M).trace.re := by
  rw [Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]

omit [DecidableEq ι] in
/-- `re tr(Σ pᵢ ρᵢ) = Σ pᵢ re tr ρᵢ` -/
theorem re_trace_sum_smul {κ : Type*} (s : Finset κ) (p : κ → ℝ) (ρ : κ → Mat) :
    (∑ i ∈ s, p i • ρ i).trace.re = ∑ i ∈ s, p i * (ρ i).trace.re := by
  rw [trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [trace_smul, Complex.smul_re, smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem posSemidef_sum_smul {κ : Type*} (s : Finset κ) (p : κ → ℝ) (ρ : κ → Mat)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hρ : ∀ i ∈ s, (ρ i).PosSemidef) : (∑ i ∈ s, p i • ρ i).PosSemidef :=
  posSemidef_sum s fun i hi => (hρ i hi).smul (hp i hi)

omit [DecidableEq ι] in
theorem re_trace_sum_smul_of_state {κ : Type*} (s : Finset κ) (p : κ → ℝ) (ρ : κ → Mat)
    (hp1 : ∑ i ∈ s, p i = 1) (htr : ∀ i ∈ s, (ρ i).trace.re = 1) :
    (∑ i ∈ s, p i • ρ i).trace.re = 1 := by
  rw [re_trace_sum_smul, ← hp1]
  exact Finset.sum_congr rfl fun i hi => by rw [htr i hi, mul_one]

/-- **Concavity of the von Neumann entropy**: `Σ pᵢ S(ρᵢ) ≤ S(Σ pᵢ ρᵢ)` for states `ρᵢ` and probability
weights `p`. -/
theorem vnEntropy_mix_ge {κ : Type*} (s : Finset κ) (p : κ → ℝ) (ρ : κ → Mat)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    (hρ : ∀ i ∈ s, (ρ i).PosSemidef) (htr : ∀ i ∈ s, (ρ i).trace.re = 1) :
    ∑ i ∈ s, p i * vnEntropy (ρ i) ≤ vnEntropy (∑ i ∈ s, p i • ρ i) := by
  obtain ⟨σ, hσdef⟩ : ∃ σ : Mat, σ = ∑ i ∈ s, p i • ρ i := ⟨_, rfl⟩
  rw [← hσdef]
  have hσ : σ.PosSemidef := hσdef ▸ posSemidef_sum_smul s p ρ hp hρ
  have hσtr : σ.trace.re = 1 := hσdef ▸ re_trace_sum_smul_of_state s p ρ hp1 htr
  obtain ⟨V, hVdef⟩ : ∃ V : Mat, V = (hσ.1.eigenvectorUnitary : Mat) := ⟨_, rfl⟩
  have hV : V ∈ unitaryGroup ι ℂ := hVdef ▸ hσ.1.eigenvectorUnitary.2
  have hc : ∀ i ∈ s, ∀ k, 0 ≤ ((Vᴴ * ρ i * V) k k).re := fun i hi k =>
    (Complex.nonneg_iff.mp (((hρ i hi).conjTranspose_mul_mul_same V).diag_nonneg (i := k))).1
  have hdiag : ∀ k, hσ.1.eigenvalues k = ∑ i ∈ s, p i * ((Vᴴ * ρ i * V) k k).re := by
    intro k
    have h := congrArg (fun M : Mat => (M k k).re) (eig_conj_self hσ.1)
    simp only [diagonal_apply_eq, Complex.ofReal_re] at h
    rw [← h, ← hVdef, hσdef]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
      Matrix.smul_apply, Complex.re_sum, Complex.smul_re, smul_eq_mul]
  rw [vnEntropy_eq_sum_negMulLog hσ.1 hσtr]
  calc ∑ i ∈ s, p i * vnEntropy (ρ i)
      ≤ ∑ i ∈ s, p i * ∑ k, Real.negMulLog ((Vᴴ * ρ i * V) k k).re :=
        Finset.sum_le_sum fun i hi => by
          rw [vnEntropy_eq_sum_negMulLog (hρ i hi).1 (htr i hi)]
          exact mul_le_mul_of_nonneg_left (sum_negMulLog_eig_le_diag (hρ i hi) hV) (hp i hi)
    _ = ∑ k, ∑ i ∈ s, p i * Real.negMulLog ((Vᴴ * ρ i * V) k k).re := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ k, Real.negMulLog (hσ.1.eigenvalues k) := Finset.sum_le_sum fun k _ => by
        rw [hdiag k]
        have h := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := p)
          (p := fun i => ((Vᴴ * ρ i * V) k k).re) hp hp1 (fun i hi => Set.mem_Ici.mpr (hc i hi k))
        simpa only [smul_eq_mul] using h

/-- **Mixtures of unitary conjugations increase entropy**: `S(ρ) ≤ S(Σ pᵢ Uᵢ ρ Uᵢᴴ)`. -/
theorem vnEntropy_le_unitary_mix {κ : Type*} (s : Finset κ) (p : κ → ℝ) (U : κ → Mat)
    (hU : ∀ i ∈ s, U i ∈ unitaryGroup ι ℂ) (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    {ρ : Mat} (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) :
    vnEntropy ρ ≤ vnEntropy (∑ i ∈ s, p i • (U i * ρ * (U i)ᴴ)) := by
  have h := vnEntropy_mix_ge s p (fun i => U i * ρ * (U i)ᴴ) hp hp1
    (fun i _ => hρ.mul_mul_conjTranspose_same (U i))
    (fun i hi => by
      show (U i * ρ * (U i)ᴴ).trace.re = 1
      rw [trace_conj_of_isometry (conjTranspose_mul_self_of_mem_unitaryGroup (hU i hi))]; exact htr)
  have e : ∑ i ∈ s, p i * vnEntropy (U i * ρ * (U i)ᴴ) = vnEntropy ρ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [vnEntropy_conj (hU i hi) hρ htr], ← Finset.sum_mul,
      hp1, one_mul]
  rw [← e]; exact h

/-! ## The conditional-expectation identity -/

/-- `S(σ) − S(ρ) = D(ρ‖σ)` for states with `re tr(ρ log σ) = re tr(σ log σ)`. For a trace-preserving conditional
expectation `E` and `σ = Eρ` this is `δ_E(ρ) = S(Eρ) − S(ρ) = D(ρ‖Eρ)`. -/
theorem vnEntropy_sub_eq_Drel {ρ σ : Mat} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρtr : ρ.trace.re = 1) (hσtr : σ.trace.re = 1)
    (h : (ρ * mlog σ).trace.re = (σ * mlog σ).trace.re) :
    vnEntropy σ - vnEntropy ρ = Drel ρ σ := by
  rw [vnEntropy_eq_neg_trace_mlog_psd hσ hσtr, vnEntropy_eq_neg_trace_mlog_psd hρ hρtr]
  unfold Drel
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, h]
  ring

/-! ## Operator monotonicity of `log` and the mixture bounds -/

/-- If `τ ⪰ c σ` with `σ ≻ 0`, `c > 0`, then `log c · re tr ρ + re tr(ρ log σ) ≤ re tr(ρ log τ)` for `ρ ⪰ 0`. -/
theorem re_trace_mul_mlog_ge_of_le {ρ σ τ : Mat} (hρ : ρ.PosSemidef) (hσ : σ.PosDef) {c : ℝ} (hc : 0 < c)
    (hle : (τ - c • σ).PosSemidef) :
    Real.log c * ρ.trace.re + (ρ * mlog σ).trace.re ≤ (ρ * mlog τ).trace.re := by
  have hm := mlog_mono (hσ.smul hc) hle
  rw [mlog_smul hσ hc] at hm
  have h := re_trace_mul_nonneg hρ hm
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_add,
    trace_smul, Complex.sub_re, Complex.add_re, Complex.smul_re, smul_eq_mul] at h
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem posSemidef_sum_smul_sub {κ : Type*} [DecidableEq κ] (s : Finset κ) (p : κ → ℝ) (σ : κ → Mat)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hσ : ∀ i ∈ s, (σ i).PosSemidef) {i : κ} (hi : i ∈ s) :
    ((∑ j ∈ s, p j • σ j) - p i • σ i).PosSemidef := by
  rw [← Finset.add_sum_erase s _ hi, add_sub_cancel_left]
  exact posSemidef_sum_smul _ p σ (fun j hj => hp j (Finset.mem_of_mem_erase hj))
    (fun j hj => hσ j (Finset.mem_of_mem_erase hj))

theorem sum_negMulLog_eq {κ : Type*} (s : Finset κ) (p : κ → ℝ) :
    ∑ i ∈ s, Real.negMulLog (p i) = -∑ i ∈ s, p i * Real.log (p i) := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.negMulLog]; ring

/-- `Σ pᵢ (log pᵢ + re tr(ρᵢ log σᵢ)) ≤ re tr((Σ pᵢ ρᵢ) log(Σ pᵢ σᵢ))` for states `ρᵢ`, `σᵢ ≻ 0`, `pᵢ > 0`. -/
theorem sum_mul_log_add_le {κ : Type*} (s : Finset κ) (p : κ → ℝ) (ρ σ : κ → Mat)
    (hp : ∀ i ∈ s, 0 < p i) (hρ : ∀ i ∈ s, (ρ i).PosSemidef) (htr : ∀ i ∈ s, (ρ i).trace.re = 1)
    (hσ : ∀ i ∈ s, (σ i).PosDef) :
    ∑ i ∈ s, p i * (Real.log (p i) + (ρ i * mlog (σ i)).trace.re)
      ≤ ((∑ i ∈ s, p i • ρ i) * mlog (∑ i ∈ s, p i • σ i)).trace.re := by
  classical
  rw [re_trace_sum_smul_mul]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i hi).le
  have h := re_trace_mul_mlog_ge_of_le (hρ i hi) (hσ i hi) (hp i hi)
    (posSemidef_sum_smul_sub s p σ (fun j hj => (hp j hj).le) (fun j hj => (hσ j hj).posSemidef) hi)
  rwa [htr i hi, mul_one] at h

/-- **Mixture bound for the relative entropy**:
`D(Σ pᵢ ρᵢ ‖ Σ pᵢ σᵢ) ≤ Σ pᵢ D(ρᵢ‖σᵢ) + Σ η(pᵢ)` for states `ρᵢ`, `σᵢ ≻ 0` and weights `pᵢ > 0` summing to one. -/
theorem Drel_mix_le {κ : Type*} (s : Finset κ) (p : κ → ℝ) (ρ σ : κ → Mat)
    (hp : ∀ i ∈ s, 0 < p i) (hp1 : ∑ i ∈ s, p i = 1)
    (hρ : ∀ i ∈ s, (ρ i).PosSemidef) (htr : ∀ i ∈ s, (ρ i).trace.re = 1)
    (hσ : ∀ i ∈ s, (σ i).PosDef) :
    Drel (∑ i ∈ s, p i • ρ i) (∑ i ∈ s, p i • σ i)
      ≤ ∑ i ∈ s, p i * Drel (ρ i) (σ i) + ∑ i ∈ s, Real.negMulLog (p i) := by
  have h2 := sum_mul_log_add_le s p ρ σ hp hρ htr hσ
  have hconc := vnEntropy_mix_ge s p ρ (fun i hi => (hp i hi).le) hp1 hρ htr
  obtain ⟨R, hR⟩ : ∃ R : Mat, R = ∑ i ∈ s, p i • ρ i := ⟨_, rfl⟩
  rw [← hR] at h2 hconc ⊢
  have hRpsd : R.PosSemidef := hR ▸ posSemidef_sum_smul s p ρ (fun i hi => (hp i hi).le) hρ
  have hRtr : R.trace.re = 1 := hR ▸ re_trace_sum_smul_of_state s p ρ hp1 htr
  have e1 : ∑ i ∈ s, p i * vnEntropy (ρ i) = -∑ i ∈ s, p i * (ρ i * mlog (ρ i)).trace.re := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      rw [vnEntropy_eq_neg_trace_mlog_psd (hρ i hi) (htr i hi)]; ring
  rw [e1, vnEntropy_eq_neg_trace_mlog_psd hRpsd hRtr] at hconc
  have h3 : ∑ i ∈ s, p i * Drel (ρ i) (σ i)
      = ∑ i ∈ s, p i * (ρ i * mlog (ρ i)).trace.re - ∑ i ∈ s, p i * (ρ i * mlog (σ i)).trace.re := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      unfold Drel; rw [Matrix.mul_sub, trace_sub, Complex.sub_re]; ring
  have h5 : ∑ i ∈ s, p i * (Real.log (p i) + (ρ i * mlog (σ i)).trace.re)
      = ∑ i ∈ s, p i * Real.log (p i) + ∑ i ∈ s, p i * (ρ i * mlog (σ i)).trace.re := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3, sum_negMulLog_eq]
  unfold Drel
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith

/-- **Mixture bound for the entropy**, positive definite form:
`S(Σ pᵢ ρᵢ) ≤ Σ pᵢ S(ρᵢ) + Σ η(pᵢ)` for positive definite states `ρᵢ` and weights `pᵢ > 0` summing to one. -/
theorem vnEntropy_mix_le_of_posDef {κ : Type*} (s : Finset κ) (p : κ → ℝ) (ρ : κ → Mat)
    (hp : ∀ i ∈ s, 0 < p i) (hp1 : ∑ i ∈ s, p i = 1)
    (hρ : ∀ i ∈ s, (ρ i).PosDef) (htr : ∀ i ∈ s, (ρ i).trace.re = 1) :
    vnEntropy (∑ i ∈ s, p i • ρ i) ≤ ∑ i ∈ s, p i * vnEntropy (ρ i) + ∑ i ∈ s, Real.negMulLog (p i) := by
  have hρ' : ∀ i ∈ s, (ρ i).PosSemidef := fun i hi => (hρ i hi).posSemidef
  have h2 := sum_mul_log_add_le s p ρ ρ hp hρ' htr hρ
  rw [vnEntropy_eq_neg_trace_mlog_psd (posSemidef_sum_smul s p ρ (fun i hi => (hp i hi).le) hρ')
    (re_trace_sum_smul_of_state s p ρ hp1 htr)]
  have e1 : ∑ i ∈ s, p i * vnEntropy (ρ i) = -∑ i ∈ s, p i * (ρ i * mlog (ρ i)).trace.re := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      rw [vnEntropy_eq_neg_trace_mlog_psd (hρ' i hi) (htr i hi)]; ring
  have h5 : ∑ i ∈ s, p i * (Real.log (p i) + (ρ i * mlog (ρ i)).trace.re)
      = ∑ i ∈ s, p i * Real.log (p i) + ∑ i ∈ s, p i * (ρ i * mlog (ρ i)).trace.re := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, sum_negMulLog_eq]
  linarith

end Core

/-! ## The Loewner modulus of the entropy

If `a X ⪯ Y ⪯ b X`, the normalised state of `Y` is a mixture of that of `X`, with weight `a / b`, and another state. Concavity
then bounds `S(X) - S(Y)`, and exchanging `X` and `Y` gives the other sign. -/

section LoewnerModulus
open scoped ComplexOrder
variable {d : ℕ}

/-- `0 ≤ S(ρ) ≤ log d` for a state `ρ` -/
theorem vnEntropy_nonneg_le_log (hd : 0 < d) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace.re = 1) : 0 ≤ vnEntropy ρ ∧ vnEntropy ρ ≤ Real.log d := by
  have hs : ∑ i, hρ.1.eigenvalues i = 1 := (re_trace_eq_sum_eigenvalues hρ.1).symm.trans htr
  have e : vnEntropy ρ = -∑ i, hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i) := by
    rw [vnEntropy_of_isHermitian hρ.1]
    simp [entVec, hs]
  rw [e]
  exact ent_nonneg_le_log hd _ (fun i => hρ.eigenvalues_nonneg i) hs

/-- `σ ⪰ s ρ` for states `ρ`, `σ` and `s ≥ 0` implies `S(ρ) - S(σ) ≤ (1 - s) log d`. -/
theorem vnEntropy_sub_le_of_state {ρ σ : Matrix (Fin d) (Fin d) ℂ} (hd : 0 < d) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hρtr : ρ.trace.re = 1) (hσtr : σ.trace.re = 1) {s : ℝ} (hs : 0 ≤ s)
    (h : (σ - s • ρ).PosSemidef) : vnEntropy ρ - vnEntropy σ ≤ (1 - s) * Real.log d := by
  obtain ⟨h0, h1⟩ := vnEntropy_nonneg_le_log hd hρ hρtr
  have htr : (σ - s • ρ).trace.re = 1 - s := by
    rw [trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul, hσtr, hρtr, mul_one]
  obtain ⟨hre, him⟩ := Complex.le_def.mp h.trace_nonneg
  have hs1 : 0 ≤ 1 - s := by
    rw [← htr]
    exact hre
  rcases hs1.eq_or_lt with hs' | hs'
  · have hz : σ - s • ρ = 0 :=
      h.trace_eq_zero_iff.mp (Complex.ext (by rw [htr, ← hs']; rfl) him.symm)
    have hs1' : s = 1 := by linarith
    rw [hs1', one_smul, sub_eq_zero] at hz
    rw [hz, sub_self]
    exact mul_nonneg hs1 (h0.trans h1)
  · obtain ⟨w, hw⟩ : ∃ w : Matrix (Fin d) (Fin d) ℂ, w = (1 - s)⁻¹ • (σ - s • ρ) := ⟨_, rfl⟩
    have hwpsd : w.PosSemidef := by
      rw [hw]
      exact h.smul (inv_nonneg.mpr hs1)
    have hwtr : w.trace.re = 1 := by
      rw [hw, trace_smul, Complex.smul_re, smul_eq_mul, htr, inv_mul_cancel₀ hs'.ne']
    have hσw : s • ρ + (1 - s) • w = σ := by
      rw [hw, smul_smul, mul_inv_cancel₀ hs'.ne', one_smul]
      abel
    have hmix : s * vnEntropy ρ + (1 - s) * vnEntropy w ≤ vnEntropy (s • ρ + (1 - s) • w) := by
      have hc := vnEntropy_mix_ge (Finset.univ : Finset Bool) (fun b => cond b s (1 - s)) (fun b => cond b ρ w)
        (fun b _ => by cases b; exacts [hs1, hs])
        (by rw [Fintype.sum_bool]; exact add_sub_cancel s 1)
        (fun b _ => by cases b; exacts [hwpsd, hρ])
        (fun b _ => by cases b; exacts [hwtr, hρtr])
      rw [Fintype.sum_bool, Fintype.sum_bool] at hc
      exact hc
    rw [hσw] at hmix
    have h3 := mul_nonneg hs1 (vnEntropy_nonneg_le_log hd hwpsd hwtr).1
    have h4 := mul_le_mul_of_nonneg_left h1 hs1
    linarith

/-- One side of the modulus: `Y ⪰ a X` and `tr Y ≤ b tr X` imply `S(X) - S(Y) ≤ (1 - a/b) log d`. -/
theorem vnEntropy_sub_le_of_smul_le {X Y : Matrix (Fin d) (Fin d) ℂ} (hd : 0 < d) (hX : X.PosDef) (hY : Y.PosDef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : (Y - a • X).PosSemidef) (ht : Y.trace.re ≤ b * X.trace.re) :
    vnEntropy X - vnEntropy Y ≤ (1 - a / b) * Real.log d := by
  have tX := trace_re_pos hd hX
  have tY := trace_re_pos hd hY
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X.trace.re := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Y.trace.re := ⟨_, rfl⟩
  rw [← hx] at tX ht
  rw [← hy] at tY ht
  have hx0 : 0 < 1 / x := one_div_pos.mpr tX
  have hy0 : 0 < 1 / y := one_div_pos.mpr tY
  have hXtr : ((1 / x) • X).trace.re = 1 := by
    rw [trace_smul, Complex.smul_re, smul_eq_mul, ← hx, one_div, inv_mul_cancel₀ tX.ne']
  have hYtr : ((1 / y) • Y).trace.re = 1 := by
    rw [trace_smul, Complex.smul_re, smul_eq_mul, ← hy, one_div, inv_mul_cancel₀ tY.ne']
  have hsub : ((1 / y) • Y - (a / b) • ((1 / x) • X)).PosSemidef := by
    have e : (1 / y) • Y - (a / b) • ((1 / x) • X)
        = (1 / y) • (Y - a • X) + (a / y - a / b * (1 / x)) • X := by
      simp only [smul_sub, smul_smul, sub_smul]
      simp only [mul_one_div]
      module
    rw [e]
    refine PosSemidef.add (h.smul hy0.le) (hX.posSemidef.smul ?_)
    have : a / b * (1 / x) ≤ a / y := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (mul_pos hb tX) tY]
      exact mul_le_mul_of_nonneg_left ht ha.le
    linarith
  have hS := vnEntropy_sub_le_of_state hd (hX.posSemidef.smul hx0.le) (hY.posSemidef.smul hy0.le) hXtr hYtr
    (div_pos ha hb).le hsub
  rwa [vnEntropy_smul hX.1 hx0, vnEntropy_smul hY.1 hy0] at hS

/-- **Loewner modulus of the entropy**: `a X ⪯ Y ⪯ b X` with `0 < a ≤ b` implies `|S(X) - S(Y)| ≤ (1 - a/b) log d`. -/
theorem vnEntropy_loewner_log (hd : 0 < d) {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h1 : (Y - a • X).PosSemidef) (h2 : (b • X - Y).PosSemidef) :
    |vnEntropy X - vnEntropy Y| ≤ (1 - a / b) * Real.log d := by
  have hb : 0 < b := ha.trans_le hab
  have A := vnEntropy_sub_le_of_smul_le hd hX hY ha hb h1 (trace_re_sub_smul h2)
  have h2' : (X - b⁻¹ • Y).PosSemidef := by
    have := h2.smul (a := b⁻¹) (inv_pos.mpr hb).le
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at this
  have ht : X.trace.re ≤ a⁻¹ * Y.trace.re := by
    rw [inv_mul_eq_div, le_div_iff₀ ha, mul_comm]
    exact trace_re_smul_sub h1
  have B := vnEntropy_sub_le_of_smul_le hd hY hX (inv_pos.mpr hb) (inv_pos.mpr ha) h2' ht
  rw [inv_div_inv] at B
  exact abs_le.mpr ⟨by linarith, A⟩

end LoewnerModulus

/-! ## Convexity of `D(ρ‖·)` -/

section Convex
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

section Scoped
open scoped Matrix.Norms.L2Operator MatrixOrder

/-- **Convexity of `σ ↦ D(ρ‖σ)`** on positive definite matrices, for `ρ ⪰ 0` (from the operator concavity of
`log`). -/
theorem convexOn_Drel_right {ρ : Mat} (hρ : ρ.PosSemidef) :
    ConvexOn ℝ {σ : Mat | σ.PosDef} (Drel ρ) := by
  have hc := CFC.concaveOn_log (A := Mat)
  have hset : {σ : Mat | σ.PosDef} = {a : Mat | IsStrictlyPositive a} := by
    ext σ; exact isStrictlyPositive_iff_posDef.symm
  rw [hset]
  refine ⟨hc.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h := hc.2 hx hy ha hb hab
  simp only [← mlog_eq_log] at h
  have hn := re_trace_mul_nonneg hρ (Matrix.le_iff.mp h)
  have hab' : (ρ * mlog ρ).trace.re = a * (ρ * mlog ρ).trace.re + b * (ρ * mlog ρ).trace.re := by
    rw [← add_mul, hab, one_mul]
  unfold Drel
  simp only [smul_eq_mul, Matrix.mul_add, Matrix.mul_smul, trace_sub, trace_add,
    trace_smul, Complex.sub_re, Complex.add_re, Complex.smul_re, mul_sub] at hn ⊢
  linarith

end Scoped

/-- **Convexity of `D(ρ‖·)`**, finite form: `D(ρ‖Σ pᵢ σᵢ) ≤ Σ pᵢ D(ρ‖σᵢ)` for `ρ ⪰ 0`, `σᵢ ≻ 0` and probability
weights `p`. -/
theorem Drel_mix_right_le {κ : Type*} (s : Finset κ) (p : κ → ℝ) (σ : κ → Mat) {ρ : Mat}
    (hρ : ρ.PosSemidef) (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (hσ : ∀ i ∈ s, (σ i).PosDef) :
    Drel ρ (∑ i ∈ s, p i • σ i) ≤ ∑ i ∈ s, p i * Drel ρ (σ i) := by
  simpa only [smul_eq_mul] using (convexOn_Drel_right hρ).map_sum_le hp hp1 hσ

end Convex

/-! ## Continuity -/

section Continuity
open scoped ComplexOrder
open Filter Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- the states: `ρ ⪰ 0` with `re tr ρ = 1` -/
def stateSet (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ) := {X | X.PosSemidef ∧ X.trace.re = 1}

section Scoped
open scoped Matrix.Norms.L2Operator MatrixOrder

theorem re_trace_cfc_eq_sum {X : Mat} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    (cfc f X).trace.re = ∑ i, f (hX.eigenvalues i) := by
  rw [hX.cfc_eq]
  show (conjDiag (hX.eigenvectorUnitary : Mat) (fun i => f (hX.eigenvalues i))).trace.re = _
  rw [trace_conjDiag hX.eigenvectorUnitary.2, Complex.ofReal_re]

/-- **Continuity of the von Neumann entropy** on Hermitian matrices of trace one -/
theorem continuousOn_vnEntropy :
    ContinuousOn (vnEntropy (ι := ι)) {X : Mat | X.IsHermitian ∧ X.trace.re = 1} := by
  have hc : ContinuousOn (fun X : Mat => cfc Real.negMulLog X) {X : Mat | X.IsHermitian} :=
    ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ) Real.negMulLog (a := fun X : Mat => X)
      Filter.univ_mem continuousOn_id (fun X hX => hX.isSelfAdjoint)
      Real.continuous_negMulLog.continuousOn
  have hg : ContinuousOn (fun X : Mat => (cfc Real.negMulLog X).trace.re) {X : Mat | X.IsHermitian} :=
    (Complex.continuous_re.comp continuous_id.matrix_trace).comp_continuousOn hc
  refine (hg.mono fun X hX => hX.1).congr fun X hX => ?_
  show vnEntropy X = (cfc Real.negMulLog X).trace.re
  rw [vnEntropy_eq_sum_negMulLog hX.1 hX.2, re_trace_cfc_eq_sum hX.1]

end Scoped

theorem continuousOn_vnEntropy_stateSet : ContinuousOn (vnEntropy (ι := ι)) (stateSet ι) :=
  continuousOn_vnEntropy.mono fun _ hX => ⟨hX.1.1, hX.2⟩

omit [DecidableEq ι] in
/-- a positive trace-preserving linear map sends states to states -/
theorem mapsTo_stateSet {κ : Type*} [Fintype κ] [DecidableEq κ] (Ψ : Mat →ₗ[ℂ] Matrix κ κ ℂ)
    (hpos : ∀ X : Mat, X.PosSemidef → (Ψ X).PosSemidef) (htp : ∀ X : Mat, (Ψ X).trace = X.trace) :
    Set.MapsTo Ψ (stateSet ι) (stateSet κ) :=
  fun X hX => ⟨hpos X hX.1, by rw [htp]; exact hX.2⟩

omit [DecidableEq ι] in
/-- `ρ ↦ S(Ψ ρ)` is continuous on states for a linear `Ψ` sending states to states -/
theorem continuousOn_vnEntropy_map {κ : Type*} [Fintype κ] [DecidableEq κ] (Ψ : Mat →ₗ[ℂ] Matrix κ κ ℂ)
    (hΨ : Set.MapsTo Ψ (stateSet ι) (stateSet κ)) :
    ContinuousOn (fun ρ => vnEntropy (Ψ ρ)) (stateSet ι) :=
  continuousOn_vnEntropy_stateSet.comp Ψ.continuous_of_finiteDimensional.continuousOn hΨ

/-- `ρ ↦ D(ρ‖σ)` is continuous on states (any fixed `σ`) -/
theorem continuousOn_Drel_left (σ : Mat) : ContinuousOn (fun ρ => Drel ρ σ) (stateSet ι) := by
  have h2 : Continuous fun ρ : Mat => (ρ * mlog σ).trace.re :=
    Complex.continuous_re.comp (continuous_id.matrix_mul continuous_const).matrix_trace
  refine (continuousOn_vnEntropy_stateSet.neg.sub h2.continuousOn).congr fun ρ hρ => ?_
  show Drel ρ σ = -vnEntropy ρ - (ρ * mlog σ).trace.re
  rw [vnEntropy_eq_neg_trace_mlog_psd hρ.1 hρ.2]
  unfold Drel
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  ring

/-! ## The density device: from positive definite to positive semidefinite states -/

/-- `(1 − δ) ρ + δ I / |ι|`, the mixture of `ρ` with the maximally mixed state -/
def mixId (δ : ℝ) (ρ : Mat) : Mat := (1 - δ) • ρ + (δ / Fintype.card ι) • (1 : Mat)

theorem mixId_zero (ρ : Mat) : mixId 0 ρ = ρ := by simp [mixId]

theorem continuous_mixId (ρ : Mat) : Continuous fun δ : ℝ => mixId δ ρ :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    ((continuous_id.div_const _).smul continuous_const)

omit [DecidableEq ι] in
theorem card_pos_of_re_trace {ρ : Mat} (htr : ρ.trace.re = 1) : 0 < Fintype.card ι := by
  rcases isEmpty_or_nonempty ι with h | h
  · exfalso; simp [Matrix.trace] at htr
  · exact Fintype.card_pos

theorem re_trace_mixId {ρ : Mat} (htr : ρ.trace.re = 1) (δ : ℝ) : (mixId δ ρ).trace.re = 1 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (card_pos_of_re_trace htr).ne'
  simp only [mixId, trace_add, trace_smul, trace_one, Complex.add_re, Complex.smul_re, htr,
    smul_eq_mul, Complex.natCast_re]
  field_simp
  ring

theorem posDef_mixId {ρ : Mat} (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : (mixId δ ρ).PosDef := by
  have h1 : ((δ / Fintype.card ι) • (1 : Mat)).PosDef :=
    PosDef.one.smul (div_pos hδ (by exact_mod_cast card_pos_of_re_trace htr))
  have h2 : ((1 - δ) • ρ).PosSemidef := hρ.smul (by linarith)
  unfold mixId
  rw [add_comm]
  exact h1.add_posSemidef h2

theorem mixId_mem_stateSet {ρ : Mat} (hρ : ρ ∈ stateSet ι) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    mixId δ ρ ∈ stateSet ι :=
  ⟨(posDef_mixId hρ.1 hρ.2 hδ hδ1).posSemidef, re_trace_mixId hρ.2 δ⟩

/-- `mixId δ ρ` is eventually a positive definite state as `δ → 0⁺` -/
theorem eventually_mixId {ρ : Mat} (hρ : ρ ∈ stateSet ι) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), mixId δ ρ ∈ stateSet ι ∧ (mixId δ ρ).PosDef := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
  exact ⟨mixId_mem_stateSet hρ hδ.1 hδ.2.le, posDef_mixId hρ.1 hρ.2 hδ.1 hδ.2.le⟩

/-- `mixId δ ρ → ρ` within the states as `δ → 0⁺` -/
theorem tendsto_mixId {ρ : Mat} (hρ : ρ ∈ stateSet ι) :
    Tendsto (fun δ => mixId δ ρ) (𝓝[>] 0) (𝓝[stateSet ι] ρ) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, (eventually_mixId hρ).mono fun δ h => h.1⟩
  have h := (continuous_mixId ρ).tendsto 0
  rw [mixId_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- mixing commutes with convex combinations: `Σ pᵢ mixId δ ρᵢ = mixId δ (Σ pᵢ ρᵢ)` -/
theorem sum_smul_mixId {κ : Type*} (s : Finset κ) (p : κ → ℝ) (ρ : κ → Mat) (hp1 : ∑ i ∈ s, p i = 1)
    (δ : ℝ) : ∑ i ∈ s, p i • mixId δ (ρ i) = mixId δ (∑ i ∈ s, p i • ρ i) := by
  simp only [mixId, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  · rw [← Finset.sum_smul, hp1, one_smul]

/-- **Density device.** If `f ≤ g` on positive definite states and `f`, `g` are continuous within the states at
a state `ρ`, then `f ρ ≤ g ρ`. -/
theorem le_of_le_on_posDef {f g : Mat → ℝ} {ρ : Mat} (hρ : ρ ∈ stateSet ι)
    (hf : ContinuousWithinAt f (stateSet ι) ρ) (hg : ContinuousWithinAt g (stateSet ι) ρ)
    (h : ∀ σ ∈ stateSet ι, σ.PosDef → f σ ≤ g σ) : f ρ ≤ g ρ :=
  le_of_tendsto_of_tendsto (hf.tendsto.comp (tendsto_mixId hρ)) (hg.tendsto.comp (tendsto_mixId hρ))
    ((eventually_mixId hρ).mono fun _ hδ => h _ hδ.1 hδ.2)

/-- **Mixture bound for the entropy**: `S(Σ pᵢ ρᵢ) ≤ Σ pᵢ S(ρᵢ) + Σ η(pᵢ)` for states `ρᵢ` and weights `pᵢ > 0`
summing to one. -/
theorem vnEntropy_mix_le {κ : Type*} (s : Finset κ) (p : κ → ℝ) (ρ : κ → Mat)
    (hp : ∀ i ∈ s, 0 < p i) (hp1 : ∑ i ∈ s, p i = 1) (hρ : ∀ i ∈ s, ρ i ∈ stateSet ι) :
    vnEntropy (∑ i ∈ s, p i • ρ i) ≤ ∑ i ∈ s, p i * vnEntropy (ρ i) + ∑ i ∈ s, Real.negMulLog (p i) := by
  have hR : ∑ i ∈ s, p i • ρ i ∈ stateSet ι :=
    ⟨posSemidef_sum_smul s p ρ (fun i hi => (hp i hi).le) fun i hi => (hρ i hi).1,
      re_trace_sum_smul_of_state s p ρ hp1 fun i hi => (hρ i hi).2⟩
  have hL : Tendsto (fun δ => vnEntropy (∑ i ∈ s, p i • mixId δ (ρ i))) (𝓝[>] 0)
      (𝓝 (vnEntropy (∑ i ∈ s, p i • ρ i))) := by
    simp_rw [sum_smul_mixId s p ρ hp1]
    exact (continuousOn_vnEntropy_stateSet _ hR).tendsto.comp (tendsto_mixId hR)
  have hRt : Tendsto (fun δ => ∑ i ∈ s, p i * vnEntropy (mixId δ (ρ i)) + ∑ i ∈ s, Real.negMulLog (p i))
      (𝓝[>] 0) (𝓝 (∑ i ∈ s, p i * vnEntropy (ρ i) + ∑ i ∈ s, Real.negMulLog (p i))) := by
    refine Tendsto.add_const _ (tendsto_finsetSum s fun i hi => Tendsto.const_mul _ ?_)
    exact (continuousOn_vnEntropy_stateSet _ (hρ i hi)).tendsto.comp (tendsto_mixId (hρ i hi))
  refine le_of_tendsto_of_tendsto hL hRt ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
  exact vnEntropy_mix_le_of_posDef s p (fun i => mixId δ (ρ i)) hp hp1
    (fun i hi => posDef_mixId (hρ i hi).1 (hρ i hi).2 hδ.1 hδ.2.le)
    (fun i hi => re_trace_mixId (hρ i hi).2 δ)

end Continuity

end Rqc

namespace StrongKDesign

open Matrix
open scoped ComplexOrder

/-- A state has trace `1`. -/
theorem trace_eq_one_of_mem_stateSet {κ : Type*} [Fintype κ] {σ : Matrix κ κ ℂ} (hσ : σ ∈ Rqc.stateSet κ) :
    σ.trace = 1 := by
  have him := (Complex.nonneg_iff.1 hσ.1.trace_nonneg).2
  exact Complex.ext (by simpa using hσ.2) (by simpa using him.symm)

end StrongKDesign

end

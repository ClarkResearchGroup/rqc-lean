import RqcLean.Spectral.HarishChandra.Assembly

/-!
# The Pieri rule for power sums: `tr Xⁿ · s_α(X) = Σₘ s_{α+neₘ}(X)`

Consequences of Harish-Chandra's formula (`Rqc.HC.harishChandra`) for the master formula with an **arbitrary base
label** `α`. For a label `α : Fin d → ℝ` put

* `cLab α = Δ(α)/Δ(δ)` (`Δ = Rqc.Spherical.vand`, `δ` the staircase; for `α = δ + μ` the Weyl dimension `n_μ`);
* `altRatio α X = cLab α · ψ_α(X)`, the alternant ratio `a_α/a_δ` extended from simple spectra (`altRatio_diag`:
  `altRatio α (diag y) = a_α(y)/a_δ(y)`) to every `X ≻ 0` by the spherical function `ψ_α`. For `α = δ + μ` it is the Schur
  polynomial `s_μ` of the eigenvalues of `X`, and it vanishes for a label with a repeated entry.

Main results:

* `alt_ratio_eq_psi`: at simple spectrum, Harish-Chandra turns alternant ratios into `ψ`,
  `a_α(y)/a_δ(y) = (Δ(α)/Δ(δ)) ψ_α(diag y)`;
* `pieri`: for `X ≻ 0`, every label `α` and real `n`, `tr Xⁿ · altRatio α X = Σₘ altRatio (α + n eₘ) X`
  (algebraic half `Rqc.Spherical.node_shift`; simple spectra by `altRatio_diag` (`pieri_simple`), all `X` by density and
  continuity, `Rqc.Spectral.eq_of_simple`);
* `altRatio_staircase`: `altRatio δ X = 1`, so the case `α = δ` of `pieri` is the master formula
  (`cLab (δ + n eₘ) = Rqc.Spherical.cm d m n`): `Rqc.Spectral.master_simple` and `Rqc.Spectral.master` in
  `RqcLean.Spectral.Master` are its corollaries;
* the weight `tr X` of the project libraries: `specSum_id_eq_altRatio` (`tr X = altRatio (δ + e₁) X`, `d = k + 1`); the
  weight `(tr X)²` (`trace_sq_eq_altRatio`, base labels `δ + (2)`, `δ + (1,1)`) needs the degree-two expansion and is in
  `RqcLean.Spectral.Master`. With `pieri` they give the master formulas of base `δ + e₁` and `δ + (2)`, `δ + (1,1)`
  (`tr X · tr Xⁿ`, `(tr X)² tr Xⁿ` as sums of `ψ`).
-/

open Matrix
open scoped ComplexOrder
open Rqc.Spherical (staircase shift vand alternant rpowSum)

noncomputable section

namespace Rqc.Spectral

variable {d : ℕ}

/-- at simple spectrum, Harish-Chandra turns alternant ratios into `ψ`:
`a_α(y)/a_δ(y) = (Δ(α)/Δ(δ)) ψ_α(diag y)` -/
theorem alt_ratio_eq_psi {y : Fin d → ℝ} (hy : ∀ i, 0 < y i)
    (hinj : Function.Injective y) {α : Fin d → ℝ} (hv : vand α ≠ 0) :
    alternant y α / alternant y (staircase d)
      = vand α / vand (staircase d) * psi α (diagonal fun i => (y i : ℂ)) := by
  rw [← (Rqc.HC.harishChandra _).formula y hy hinj α (det_vandermonde_ne_zero_iff.1 hv)]
  have := Rqc.Spherical.vand_staircase_ne_zero (d := d)
  unfold Rqc.Spherical.alternantPsi
  field_simp

/-- `cLab α = Δ(α)/Δ(δ)`, the coefficient with which `ψ_α` enters the alternant ratio `a_α/a_δ` -/
def cLab (α : Fin d → ℝ) : ℝ := vand α / vand (staircase d)

/-- the alternant ratio `a_α/a_δ` of a positive definite matrix, `cLab α · ψ_α(X)` -/
def altRatio (α : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℂ) : ℝ := cLab α * psi α X

/-- at simple positive spectrum `altRatio α (diag y)` is the alternant ratio `a_α(y)/a_δ(y)`, for every label `α`
(a label with a repeated entry has `Δ(α) = 0 = a_α(y)`) -/
theorem altRatio_diag {y : Fin d → ℝ} (hy : ∀ i, 0 < y i) (hinj : Function.Injective y)
    (α : Fin d → ℝ) :
    altRatio α (diagonal fun i => (y i : ℂ)) = alternant y α / alternant y (staircase d) := by
  by_cases hv : vand α = 0
  · rw [Rqc.Spherical.alternant_eq_zero_of_vand_eq_zero y α hv]
    simp [altRatio, cLab, hv]
  · exact (alt_ratio_eq_psi hy hinj hv).symm

/-- `a_δ/a_δ = 1` -/
theorem altRatio_staircase (X : Matrix (Fin d) (Fin d) ℂ) : altRatio (staircase d) X = 1 := by
  rw [altRatio, cLab, div_self Rqc.Spherical.vand_staircase_ne_zero, psi_staircase, one_mul]

/-- **Pieri rule for power sums, at simple spectrum**: `p_n(y) · a_α/a_δ = Σₘ a_{α+neₘ}/a_δ`. -/
theorem pieri_simple {y : Fin d → ℝ} (hy : ∀ i, 0 < y i) (hinj : Function.Injective y)
    (α : Fin d → ℝ) (n : ℝ) :
    (∑ i, y i ^ n) * altRatio α (diagonal fun i => (y i : ℂ))
      = ∑ m, altRatio (shift α n m) (diagonal fun i => (y i : ℂ)) := by
  simp only [altRatio_diag hy hinj]
  rw [← Finset.sum_div, ← Rqc.Spherical.node_shift y α n hy, mul_div_assoc]
  rfl

/-- **Pieri rule for power sums** (master formula with an arbitrary base label): for every `X ≻ 0`, every label
`α` and real `n`,
`tr Xⁿ · altRatio α X = Σₘ altRatio (α + n eₘ) X`, i.e.
`tr Xⁿ · cLab α · ψ_α(X) = Σₘ cLab (α + n eₘ) · ψ_{α+neₘ}(X)`. -/
theorem pieri {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (α : Fin d → ℝ) (n : ℝ) :
    specSum (fun x => x ^ n) X * altRatio α X = ∑ m, altRatio (shift α n m) X := by
  obtain ⟨y, hy, hspec, hpsi⟩ := exists_diag hX
  have e : ∀ β : Fin d → ℝ, altRatio β X = altRatio β (diagonal fun i => (y i : ℂ)) := fun β => by
    simp only [altRatio, hpsi]
  have hc : ∀ β : Fin d → ℝ, ContinuousOn
      (fun y : Fin d → ℝ => altRatio β (diagonal fun i => (y i : ℂ))) {y | ∀ i, 0 < y i} :=
    fun β => continuousOn_const.mul (continuousOn_psi_diag β)
  rw [hspec]
  simp_rw [e]
  exact eq_of_simple
    (f := fun y : Fin d → ℝ => (∑ i, y i ^ n) * altRatio α (diagonal fun i => (y i : ℂ)))
    (g := fun y : Fin d → ℝ => ∑ m, altRatio (shift α n m) (diagonal fun i => (y i : ℂ)))
    ((continuousOn_sum_rpow n).mul (hc α)) (continuousOn_finsetSum _ fun m _ => hc _)
    (fun y hy hinj => pieri_simple hy hinj α n) hy

/-- **`tr X = a_{δ+e₁}/a_δ`**, `d = k + 1`: the weight `tr X` is the alternant ratio of the label `δ + e₁`
(the case `α = δ`, `n = 1` of `pieri`, in which the labels `δ + e_m`, `m ≥ 2`, have a repeated entry). -/
theorem specSum_id_eq_altRatio {k : ℕ} {X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hX : X.PosDef) :
    specSum id X = altRatio (shift (staircase (k + 1)) 1 0) X := by
  have h := pieri hX (staircase (k + 1)) 1
  rw [altRatio_staircase, mul_one, Fin.sum_univ_succ] at h
  have hz : ∀ m : Fin k, altRatio (shift (staircase (k + 1)) 1 m.succ) X = 0 := fun m => by
    simp [altRatio, cLab, Rqc.Spherical.vand_shift_staircase_one_succ m]
  simp only [hz, Finset.sum_const_zero, add_zero] at h
  have e : (fun x : ℝ => x ^ (1 : ℝ)) = id := funext Real.rpow_one
  rw [e] at h
  exact h

end Rqc.Spectral

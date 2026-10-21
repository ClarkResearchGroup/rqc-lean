import RqcLean.Analysis.Entropy
import RqcLean.Matrix.UnitaryInvariant
import RqcLean.Matrix.Frame
import RqcLean.Matrix.Loewner
import RqcLean.Matrix.AffSq
import RqcLean.Matrix.Log
import RqcLean.Matrix.SpecSum
import RqcLean.Matrix.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Von Neumann entropy and Klein's inequality

* `Rqc.entVec lam = −Σ (λᵢ/Σλ) log(λᵢ/Σλ)`, `Rqc.vnEntropy X` (the von Neumann entropy of `X / tr X`, total: `0` off the
  Hermitian matrices; lemmas `Sm_of_isHermitian`, `Sm_spectral`, `Sm_eq_specSum`, `Sm_eq_log`, which keep the historic `Sm_`/`Gm_`
  prefixes);
* `Rqc.normEig`, `Rqc.vnGradSq X` (`Σ ρᵢ² (log ρᵢ + S)²`, the squared affine gradient of the entropy), `Gm_nonneg`,
  `Gm_spectral`, `Gm_eq_specSum`, `continuousOn_Gm`;
* **Klein's inequality**: `klein_vec` (vector form with a doubly stochastic matrix), `klein` (matrix form in the eigenbasis of
  the reference state), `klein_mlog`, `Drel` (relative entropy), `Drel_nonneg`, `Drel_le_sym`, `Drel_le_log`;
* the exact split `S_diff_eq`, `S_diff_eq_unnorm` (with `vnEntropyL X = mlog (X/tr X) + S(X) I`);
* the two-sided bound `klein_diff_vec`, `cs_step`, `klein2 : S(X') − S(X) ≤ √(vnGradSq X · affSq X (X'−X)) · tr X / tr X'`;
* Loewner modulus of the entropy: `S_loewner_one`, `S_loewner`, `S_loewner_log : |S X − S Y| ≤ (b/a − a/b) log d`.
-/

noncomputable section

namespace Rqc

section
open MeasureTheory Matrix
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## The entropy of a matrix -/

/-- entropy `−Σ (λᵢ/Σλ) log(λᵢ/Σλ)` of a real vector (the formula of `Fluct.S`) -/
def entVec (lam : Fin d → ℝ) : ℝ :=
  -∑ i, (lam i / ∑ j, lam j) * Real.log (lam i / ∑ j, lam j)

/-- von Neumann entropy of `X / tr X` (`0` if `X` is not Hermitian) -/
def vnEntropy (X : Mat) : ℝ :=
  if h : X.IsHermitian then entVec h.eigenvalues else 0

theorem Sm_of_isHermitian {X : Mat} (hX : X.IsHermitian) : Rqc.vnEntropy X = entVec hX.eigenvalues := by
  simp [Rqc.vnEntropy, hX]

/-- `Sm` through `Rqc.specSum` (useful for continuity) -/
theorem Sm_eq_specSum (X : Mat) :
    Rqc.vnEntropy X = -Rqc.specSum
      (fun x => x / Rqc.specSum id X * Real.log (x / Rqc.specSum id X)) X := by
  by_cases hX : X.IsHermitian
  · simp [Rqc.vnEntropy, Rqc.specSum, hX, entVec]
  · simp [Rqc.vnEntropy, Rqc.specSum, hX]

theorem Sm_spectral : IsSpectral (Rqc.vnEntropy (d := d)) := by
  intro Q hQ X
  by_cases hX : X.IsHermitian
  · have hY := (isHermitian_conj_iff hQ X).mpr hX
    rw [Sm_of_isHermitian hX, Sm_of_isHermitian hY,
      (hY.eigenvalues_eq_eigenvalues_iff hX).mpr (charpoly_conj hQ X)]
  · have hY : ¬ (Q * X * Qᴴ).IsHermitian := fun h => hX ((isHermitian_conj_iff hQ X).mp h)
    simp [Rqc.vnEntropy, hX, hY]

end

section
open Matrix BigOperators ComplexOrder

/-- **Klein's inequality**, vector form with a doubly stochastic matrix. -/
theorem klein_vec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : ι → ℝ) (σ : κ → ℝ) (P : ι → κ → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (hσ : ∀ j, 0 < σ j) (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1)
    (hρ1 : ∑ i, ρ i = 1) (hσ1 : ∑ j, σ j = 1) :
    ∑ i, ∑ j, ρ i * P i j * Real.log (σ j) ≤ ∑ i, ρ i * Real.log (ρ i) := by
  have hsum : ∑ i, ∑ j, P i j * (σ j - ρ i) = 0 := by
    have h1 : ∑ i, ∑ j, P i j * σ j = 1 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hcol, one_mul, hσ1]
    have h2 : ∑ i, ∑ j, P i j * ρ i = 1 := by
      simp_rw [← Finset.sum_mul, hrow, one_mul, hρ1]
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
  have hle : ∑ i, ∑ j, ρ i * P i j * (Real.log (σ j) - Real.log (ρ i)) ≤ 0 := by
    rw [← hsum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      klein_pointwise (hρ i) (hσ j) (hP i j)
  have hρρ : ∑ i, ∑ j, ρ i * P i j * Real.log (ρ i) = ∑ i, ρ i * Real.log (ρ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, ρ i * P i j * Real.log (ρ i) = ρ i * Real.log (ρ i) * ∑ j, P i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hrow, mul_one]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hρρ] at hle
  linarith

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Diagonal of `W diag(m) Wᴴ` (real part) as a `|W|²`-weighted sum. -/
lemma diag_conj_diagonal_re (W : Matrix n n ℂ) (m : n → ℝ) (j : n) :
    ((W * diagonal (fun i => (m i : ℂ)) * Wᴴ) j j).re = ∑ i, Complex.normSq (W j i) * m i := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have : W j i * (m i : ℂ) * star (W j i) = ((Complex.normSq (W j i) * m i : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_right_comm, Complex.mul_conj]; push_cast; ring
  rw [this, Complex.ofReal_re]

/-- **Klein's inequality**, matrix form: `S(X') ≤ -∑ⱼ (UᴴX'U)ⱼⱼ log λⱼ`, `U` = eigenvectors of `X`. -/
theorem klein {X' X : Matrix n n ℂ} (hX'psd : X'.PosSemidef) (hX : X.IsHermitian)
    (htr' : X'.trace.re = 1) (htr : X.trace.re = 1) (hpos : ∀ j, 0 < hX.eigenvalues j) :
    -∑ i, hX'psd.1.eigenvalues i * Real.log (hX'psd.1.eigenvalues i)
      ≤ -∑ j, (((hX.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X' *
          (hX.eigenvectorUnitary : Matrix n n ℂ)) j j).re * Real.log (hX.eigenvalues j) := by
  set hX' := hX'psd.1
  set μ := hX'.eigenvalues
  set lam := hX.eigenvalues
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hU
  set U' : Matrix n n ℂ := (hX'.eigenvectorUnitary : Matrix n n ℂ) with hU'
  set W : Matrix n n ℂ := Uᴴ * U' with hW
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hX.eigenvectorUnitary.2
  have hUU' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
  have hVV : U' * star U' = 1 := Matrix.mem_unitaryGroup_iff.mp hX'.eigenvectorUnitary.2
  have hVV' : star U' * U' = 1 := Matrix.mem_unitaryGroup_iff'.mp hX'.eigenvectorUnitary.2
  have hspec : X' = U' * diagonal (fun i => (μ i : ℂ)) * star U' := by
    have h := hX'.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hconj : Uᴴ * X' * U = W * diagonal (fun i => (μ i : ℂ)) * Wᴴ := by
    rw [hspec, hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  have hWW : W * Wᴴ = 1 := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U', ← Matrix.star_eq_conjTranspose U', hVV, Matrix.one_mul,
      ← Matrix.star_eq_conjTranspose, hUU']
  have hWW' : Wᴴ * W = 1 := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, ← Matrix.star_eq_conjTranspose U, hUU, Matrix.one_mul,
      ← Matrix.star_eq_conjTranspose, hVV']
  -- P i j = |W j i|²
  set P : n → n → ℝ := fun i j => Complex.normSq (W j i) with hP
  have hcol : ∀ j, ∑ i, P i j = 1 := by
    intro j
    have h := congrArg (fun M : Matrix n n ℂ => (M j j).re) hWW
    simp only [Matrix.one_apply_eq, Complex.one_re] at h
    rw [← h, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hrow : ∀ i, ∑ j, P i j = 1 := by
    intro i
    have h := congrArg (fun M : Matrix n n ℂ => (M i i).re) hWW'
    simp only [Matrix.one_apply_eq, Complex.one_re] at h
    rw [← h, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.ofReal_re]
  have hμ1 : ∑ i, μ i = 1 := by
    have h := congrArg Complex.re (hX'.trace_eq_sum_eigenvalues)
    rw [htr', Complex.re_sum] at h
    rw [h]; rfl
  have hl1 : ∑ j, lam j = 1 := by
    have h := congrArg Complex.re (hX.trace_eq_sum_eigenvalues)
    rw [htr, Complex.re_sum] at h
    rw [h]; rfl
  have hk := klein_vec μ lam P (fun i => hX'psd.eigenvalues_nonneg i) hpos
    (fun i j => Complex.normSq_nonneg _) hrow hcol hμ1 hl1
  have hdiag : ∀ j, ((Uᴴ * X' * U) j j).re = ∑ i, μ i * P i j := by
    intro j
    rw [hconj, diag_conj_diagonal_re]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hrhs : ∑ j, ((Uᴴ * X' * U) j j).re * Real.log (lam j)
      = ∑ i, ∑ j, μ i * P i j * Real.log (lam j) := by
    simp_rw [hdiag, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hrhs]
  linarith

end

section
open Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Definition of `Gm` -/

/-- normalised eigenvalue vector `λᵢ / Σ λ` -/
def normEig {X : Mat} (hX : X.IsHermitian) : Fin d → ℝ :=
  fun i => hX.eigenvalues i / ∑ j, hX.eigenvalues j

/-- `G` of the normalised state `X / tr X` (`0` if `X` is not Hermitian) -/
def vnGradSq (X : Mat) : ℝ :=
  if h : X.IsHermitian then Rqc.sqLogVar (normEig h) else 0

theorem Gm_of_isHermitian {X : Mat} (hX : X.IsHermitian) : Rqc.vnGradSq X = Rqc.sqLogVar (normEig hX) := by
  simp [Rqc.vnGradSq, hX]

theorem entVec_eq_Sent (lam : Fin d → ℝ) :
    entVec lam = Rqc.Sent (fun i => lam i / ∑ j, lam j) := rfl

theorem Sm_eq_Sent {X : Mat} (hX : X.IsHermitian) : Rqc.vnEntropy X = Rqc.Sent (normEig hX) := by
  rw [Sm_of_isHermitian hX]; rfl

theorem normEig_pos {X : Mat} (hX : X.PosDef) (i : Fin d) : 0 < normEig hX.1 i := by
  have hp := hX.eigenvalues_pos
  exact div_pos (hp i) (Finset.sum_pos (fun j _ => hp j) ⟨i, Finset.mem_univ _⟩)

theorem normEig_sum {X : Mat} (hX : X.PosDef) (hd : 0 < d) : ∑ i, normEig hX.1 i = 1 := by
  have hp := hX.eigenvalues_pos
  have hc : 0 < ∑ j, hX.1.eigenvalues j :=
    Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  unfold normEig
  rw [← Finset.sum_div, div_self hc.ne']

theorem Gm_nonneg (X : Mat) : 0 ≤ Rqc.vnGradSq X := by
  unfold Rqc.vnGradSq
  split_ifs
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact le_rfl

theorem Gm_spectral : IsSpectral (Rqc.vnGradSq (d := d)) := by
  intro Q hQ X
  by_cases hX : X.IsHermitian
  · have hY := (isHermitian_conj_iff hQ X).mpr hX
    rw [Gm_of_isHermitian hX, Gm_of_isHermitian hY]
    unfold normEig
    rw [(hY.eigenvalues_eq_eigenvalues_iff hX).mpr (charpoly_conj hQ X)]
  · have hY : ¬ (Q * X * Qᴴ).IsHermitian := fun h => hX ((isHermitian_conj_iff hQ X).mp h)
    simp [Rqc.vnGradSq, hX, hY]

/-! ## `Gm` through spectral sums, continuity -/

/-- vector identity: for `l > 0`, `c = Σ l > 0`, `m = Σ l log l / c`,
`G(l/c) = (Σ l² log² l − 2 m Σ l² log l + m² Σ l²)/c²`. -/
theorem G_normalise (l : Fin d → ℝ) (hl : ∀ i, 0 < l i) (hc : 0 < ∑ j, l j) :
    Rqc.sqLogVar (fun i => l i / ∑ j, l j) =
      ((∑ i, l i ^ 2 * Real.log (l i) ^ 2)
        - 2 * ((∑ i, l i * Real.log (l i)) / ∑ j, l j) * (∑ i, l i ^ 2 * Real.log (l i))
        + ((∑ i, l i * Real.log (l i)) / ∑ j, l j) ^ 2 * (∑ i, l i ^ 2)) / (∑ j, l j) ^ 2 := by
  set c := ∑ j, l j with hcdef
  set m := (∑ i, l i * Real.log (l i)) / c with hm
  have hlog : ∀ i, Real.log (l i / c) = Real.log (l i) - Real.log c := fun i =>
    Real.log_div (hl i).ne' hc.ne'
  have hS : Rqc.Sent (fun i => l i / c) = Real.log c - m := by
    unfold Rqc.Sent
    simp_rw [hlog]
    have : ∑ i, l i / c * (Real.log (l i) - Real.log c)
        = (∑ i, l i * Real.log (l i)) / c - (∑ i, l i) / c * Real.log c := by
      rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, ← hcdef, div_self hc.ne', hm]; ring
  unfold Rqc.sqLogVar
  rw [hS]
  simp_rw [hlog]
  have hq : ∀ i, (l i / c) ^ 2 * (Real.log (l i) - Real.log c + (Real.log c - m)) ^ 2
      = (l i ^ 2 * Real.log (l i) ^ 2 - 2 * m * (l i ^ 2 * Real.log (l i)) + m ^ 2 * l i ^ 2)
        / c ^ 2 := fun i => by
    field_simp; ring
  simp_rw [hq]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]

/-- `Gm` through (unnormalised) spectral sums, for `X ≻ 0` -/
theorem Gm_eq_specSum {X : Mat} (hX : X.PosDef) :
    Rqc.vnGradSq X =
      (Rqc.specSum (fun x => x ^ 2 * Real.log x ^ 2) X
        - 2 * (Rqc.specSum (fun x => x * Real.log x) X / Rqc.specSum id X)
            * Rqc.specSum (fun x => x ^ 2 * Real.log x) X
        + (Rqc.specSum (fun x => x * Real.log x) X / Rqc.specSum id X) ^ 2
            * Rqc.specSum (fun x => x ^ 2) X) / Rqc.specSum id X ^ 2 := by
  rw [Gm_of_isHermitian hX.1]
  simp only [Rqc.specSum_of_isHermitian hX.1, id]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [Rqc.sqLogVar]
  · exact G_normalise _ hX.eigenvalues_pos
      (Finset.sum_pos (fun j _ => hX.eigenvalues_pos j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩)

/-- continuity of `Gm` on a spectral window `[a, b]`, `0 < a` -/
theorem continuousOn_Gm {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (Rqc.vnGradSq (d := d)) (Rqc.specIn a b) := by
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hx => lt_of_lt_of_le ha hx.1
  have clog : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun x hx => (hsub hx).ne'
  have c1 := Rqc.continuousOn_specSum (d := d) (fun x => x ^ 2 * Real.log x ^ 2)
    ((continuousOn_id.pow 2).mul (clog.pow 2))
  have c2 := Rqc.continuousOn_specSum (d := d) (fun x => x * Real.log x)
    (continuousOn_id.mul clog)
  have c3 := Rqc.continuousOn_specSum (d := d) (fun x => x ^ 2 * Real.log x)
    ((continuousOn_id.pow 2).mul clog)
  have c4 := Rqc.continuousOn_specSum (d := d) (a := a) (b := b) (fun x => x ^ 2)
    (continuousOn_id.pow 2)
  have c5 := Rqc.continuousOn_specSum (d := d) (a := a) (b := b) id continuousOn_id
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine continuousOn_const (c := (0 : ℝ)) |>.congr fun X _ => ?_
    simp [Rqc.vnGradSq, Rqc.sqLogVar]
  have hne : ∀ X ∈ (Rqc.specIn a b : Set Mat), Rqc.specSum id X ≠ 0 := by
    intro X hX
    have hP := specIn_posDef ha hX
    rw [Rqc.specSum_of_isHermitian hP.1]
    exact (Finset.sum_pos (fun j _ => hP.eigenvalues_pos j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩).ne'
  have hm := c2.div c5 hne
  refine ((c1.sub (((continuousOn_const (c := (2 : ℝ))).mul hm).mul c3)).add ((hm.pow 2).mul c4)).div (c5.pow 2)
    (fun X hX => pow_ne_zero 2 (hne X hX)) |>.congr fun X hX => ?_
  exact Gm_eq_specSum (specIn_posDef ha hX)

theorem continuous_Gm_comp {Ω : Type*} [TopologicalSpace Ω] {a b : ℝ} (ha : 0 < a)
    {F : Ω → Mat} (hF : Continuous F) (hFs : ∀ ω, F ω ∈ Rqc.specIn a b) :
    Continuous fun ω => Rqc.vnGradSq (F ω) :=
  (continuousOn_Gm ha).comp_continuous hF hFs

end

section
open MeasureTheory Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- `Sm` through unnormalised spectral sums, for `X ≻ 0`, `d > 0` -/
theorem Sm_eq_log {X : Mat} (hX : X.PosDef) (hd : 0 < d) :
    Rqc.vnEntropy X = Real.log (Rqc.specSum id X)
      - Rqc.specSum (fun x => x * Real.log x) X / Rqc.specSum id X := by
  rw [Sm_of_isHermitian hX.1]
  simp only [Rqc.specSum_of_isHermitian hX.1, id, entVec]
  have hp := hX.eigenvalues_pos
  set c := ∑ j, hX.1.eigenvalues j
  have hc : 0 < c := Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have e : ∀ i, hX.1.eigenvalues i / c * Real.log (hX.1.eigenvalues i / c)
      = hX.1.eigenvalues i * Real.log (hX.1.eigenvalues i) / c
        - Real.log c * (hX.1.eigenvalues i / c) := by
    intro i
    rw [Real.log_div (hp i).ne' hc.ne']
    field_simp
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, div_self hc.ne']
  ring

theorem Sm_dim_zero (hd : d = 0) (X : Mat) : Rqc.vnEntropy X = 0 := by
  subst hd
  unfold Rqc.vnEntropy; split_ifs <;> simp [entVec]

theorem Gm_dim_zero (hd : d = 0) (X : Mat) : Rqc.vnGradSq X = 0 := by
  subst hd
  unfold Rqc.vnGradSq; split_ifs <;> simp [Rqc.sqLogVar]

end

section
open Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## The entropy gradient `L` and the entropy -/

/-- `L(X) = log(X / tr X) + S(X / tr X) I` (the note's `L(ρ) = log ρ + S(ρ) I`) -/
def vnEntropyL (X : Mat) : Mat :=
  mlog ((X.trace.re)⁻¹ • X) + Rqc.vnEntropy X • (1 : Mat)

/-- `Sm X = −re tr(ρ log ρ)`, `ρ = X / tr X`, for `X ≻ 0` -/
theorem Sm_eq_neg_trace_mlog {X : Mat} (hX : X.PosDef) :
    Rqc.vnEntropy X = -(((X.trace.re)⁻¹ • X) * mlog ((X.trace.re)⁻¹ • X)).trace.re := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [Rqc.vnEntropy, Rqc.entVec, Matrix.trace]
  set T := X.trace.re with hTdef
  set lam := hX.1.eigenvalues with hlam
  have hT : T = ∑ i, lam i := by
    rw [hTdef, hX.1.trace_eq_sum_eigenvalues, Complex.re_sum]; simp [hlam]
  have hpos : ∀ i, 0 < lam i := hX.eigenvalues_pos
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hT0 : 0 < T := hT ▸ Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  rw [mlog_smul hX (inv_pos.mpr hT0)]
  have h1 : ((T⁻¹ • X) * (Real.log T⁻¹ • (1 : Mat) + mlog X)).trace.re
      = T⁻¹ * Real.log T⁻¹ * T + T⁻¹ * (X * mlog X).trace.re := by
    simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, trace_add,
      trace_smul, smul_smul, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    rw [← hTdef]; ring
  rw [h1, re_trace_self_mul_mlog hX.1, Rqc.Sm_of_isHermitian hX.1, Rqc.entVec, ← hlam,
    ← hT]
  have e : ∑ i, lam i / T * Real.log (lam i / T)
      = T⁻¹ * ∑ i, lam i * Real.log (lam i) - T⁻¹ * Real.log T * ∑ i, lam i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (hpos i).ne' hT0.ne']; ring
  rw [e, ← hT, Real.log_inv]
  field_simp
  ring

/-- **Klein's inequality** for `mlog`. -/
theorem klein_mlog {ρ' ρ : Mat} (hρ' : ρ'.PosSemidef) (hρ : ρ.PosDef)
    (htr' : ρ'.trace.re = 1) (htr : ρ.trace.re = 1) :
    (ρ' * mlog ρ).trace.re ≤ (ρ' * mlog ρ').trace.re := by
  have h := Rqc.klein hρ' hρ.1 htr' htr hρ.eigenvalues_pos
  rw [re_trace_mul_mlog ρ' hρ.1, re_trace_self_mul_mlog hρ'.1]
  linarith

/-- relative entropy `D(ρ′‖ρ) = re tr(ρ′(log ρ′ − log ρ))` -/
def Drel (ρ' ρ : Mat) : ℝ := (ρ' * (mlog ρ' - mlog ρ)).trace.re

theorem Drel_nonneg {ρ' ρ : Mat} (hρ' : ρ'.PosSemidef) (hρ : ρ.PosDef)
    (htr' : ρ'.trace.re = 1) (htr : ρ.trace.re = 1) : 0 ≤ Drel ρ' ρ := by
  have := klein_mlog hρ' hρ htr' htr
  unfold Drel; rw [Matrix.mul_sub, trace_sub, Complex.sub_re]; linarith

/-- symmetrised bound `D(ρ′‖ρ) ≤ tr((ρ′ − ρ)(log ρ′ − log ρ))` -/
theorem Drel_le_sym {ρ' ρ : Mat} (hρ' : ρ'.PosDef) (hρ : ρ.PosDef)
    (htr' : ρ'.trace.re = 1) (htr : ρ.trace.re = 1) :
    Drel ρ' ρ ≤ ((ρ' - ρ) * (mlog ρ' - mlog ρ)).trace.re := by
  have h1 := Drel_nonneg hρ.posSemidef hρ' htr htr'
  unfold Drel at *
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re] at h1 ⊢
  linarith

/-- Loewner sandwich bound: `ρ′ ⪯ r ρ ⇒ D(ρ′‖ρ) ≤ log r` (`ρ′, ρ ≻ 0`, `tr ρ′ = 1`) -/
theorem Drel_le_log {ρ' ρ : Mat} (hρ' : ρ'.PosDef) (hρ : ρ.PosDef)
    (htr' : ρ'.trace.re = 1) {r : ℝ} (hr : 0 < r) (hle : (r • ρ - ρ').PosSemidef) :
    Drel ρ' ρ ≤ Real.log r := by
  have hm := mlog_mono hρ' hle
  rw [mlog_smul hρ hr] at hm
  have h := Rqc.re_trace_mul_nonneg hρ'.posSemidef hm
  unfold Drel
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_sub,
    trace_add, trace_smul, Complex.sub_re, Complex.add_re, Complex.real_smul,
    Complex.re_ofReal_mul, htr', mul_one] at h ⊢
  linarith

/-- `S(X) = −re tr(X log X)` for `X ⪰ 0` of trace one -/
theorem Sm_eq_neg_trace_mlog_psd {X : Mat} (hX : X.PosSemidef) (htr : X.trace.re = 1) :
    Rqc.vnEntropy X = -(X * mlog X).trace.re := by
  rw [Rqc.Sm_of_isHermitian hX.1, Rqc.entVec, re_trace_self_mul_mlog hX.1]
  have hs : ∑ j, hX.1.eigenvalues j = 1 := by
    have h := congrArg Complex.re (hX.1.trace_eq_sum_eigenvalues)
    rw [htr, Complex.re_sum] at h
    rw [h]; rfl
  rw [hs]; simp

/-- **Exact split** (density matrices):
`S(ρ′) − S(ρ) = −re tr((ρ′ − ρ)(mlog ρ + S(ρ) I)) − D(ρ′‖ρ)`. -/
theorem S_diff_eq {ρ' ρ : Mat} (hρ' : ρ'.PosSemidef) (hρ : ρ.PosSemidef)
    (htr' : ρ'.trace.re = 1) (htr : ρ.trace.re = 1) :
    Rqc.vnEntropy ρ' - Rqc.vnEntropy ρ
      = -((ρ' - ρ) * (mlog ρ + Rqc.vnEntropy ρ • (1 : Mat))).trace.re - Drel ρ' ρ := by
  rw [Sm_eq_neg_trace_mlog_psd hρ' htr', Sm_eq_neg_trace_mlog_psd hρ htr]
  unfold Drel
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    trace_sub, trace_add, trace_smul, Complex.sub_re, Complex.add_re,
    Complex.real_smul, Complex.re_ofReal_mul, htr, htr']
  ring

/-- Unnormalised version: `X′, X ≻ 0` with traces `T′, T`, `ρ′ = X′/T′`, `ρ = X/T`:
`S(X′) − S(X) = −re tr((ρ′ − ρ) Lm X) − D(ρ′‖ρ)`, `Lm X = mlog ρ + S(X) I`. -/
theorem S_diff_eq_unnorm (hd : 0 < d) {X' X : Mat} (hX' : X'.PosDef) (hX : X.PosDef) :
    Rqc.vnEntropy X' - Rqc.vnEntropy X
      = -(((X'.trace.re)⁻¹ • X' - (X.trace.re)⁻¹ • X) * Rqc.vnEntropyL X).trace.re
        - Drel ((X'.trace.re)⁻¹ • X') ((X.trace.re)⁻¹ • X) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hT : ∀ Y : Mat, Y.PosDef → 0 < Y.trace.re := fun Y hY =>
    (Complex.pos_iff.mp hY.trace_pos).1
  have hT' := hT _ hX'
  have hT0 := hT _ hX
  have hp' : ((X'.trace.re)⁻¹ • X').PosDef := hX'.smul (inv_pos.mpr hT')
  have hp : ((X.trace.re)⁻¹ • X).PosDef := hX.smul (inv_pos.mpr hT0)
  have tr1 : ∀ (Y : Mat), 0 < Y.trace.re → ((Y.trace.re)⁻¹ • Y).trace.re = 1 := fun Y h => by
    rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]; field_simp
  have h := S_diff_eq hp'.posSemidef hp.posSemidef (tr1 _ hT') (tr1 _ hT0)
  have e1 : Rqc.vnEntropy ((X'.trace.re)⁻¹ • X') = Rqc.vnEntropy X' := by
    rw [Sm_eq_neg_trace_mlog_psd hp'.posSemidef (tr1 _ hT'), Sm_eq_neg_trace_mlog hX']
  have e2 : Rqc.vnEntropy ((X.trace.re)⁻¹ • X) = Rqc.vnEntropy X := by
    rw [Sm_eq_neg_trace_mlog_psd hp.posSemidef (tr1 _ hT0), Sm_eq_neg_trace_mlog hX]
  rw [e1, e2] at h
  rw [h]; rfl

/-! ## The two-sided Klein bound -/

/-- vector form of Klein's first-order bound: with `e = μ P` (`P` doubly stochastic),
`S(μ) − S(x) ≤ −(1/Σμ) Σⱼ (eⱼ − xⱼ)(log(xⱼ/Σx) + S(x))`. -/
theorem klein_diff_vec (μ x e : Fin d → ℝ) (P : Fin d → Fin d → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hx : ∀ j, 0 < x j) (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1)
    (he : ∀ j, e j = ∑ i, μ i * P i j) (hc' : 0 < ∑ i, μ i) (hc : 0 < ∑ j, x j) :
    entVec μ - entVec x ≤
      -(1 / ∑ i, μ i) * ∑ j, (e j - x j) * (Real.log (x j / ∑ k, x k) + entVec x) := by
  set c := ∑ j, x j with hcdef
  set c' := ∑ i, μ i with hc'def
  set L : Fin d → ℝ := fun j => Real.log (x j / c) with hL
  set S := entVec x with hSdef
  have hk := klein_vec (fun i => μ i / c') (fun j => x j / c) P
    (fun i => div_nonneg (hμ i) hc'.le) (fun j => div_pos (hx j) hc) hP hrow hcol
    (by rw [← Finset.sum_div, div_self hc'.ne']) (by rw [← Finset.sum_div, div_self hc.ne'])
  have hEnt : entVec μ = -∑ i, μ i / c' * Real.log (μ i / c') := rfl
  have h3 : ∑ i, ∑ j, μ i / c' * P i j * Real.log (x j / c) = (1 / c') * ∑ j, e j * L j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hL]; field_simp
  have h1 : ∑ j, e j = c' := by
    simp_rw [he]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, mul_one]
    rfl
  have h2 : ∑ j, x j * L j = -c * S := by
    rw [hSdef, entVec, ← hcdef, neg_mul_neg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hL]; field_simp
  have hexp : ∑ j, (e j - x j) * (L j + S) = ∑ j, e j * L j + S * c' + c * S - S * c := by
    have : ∀ j, (e j - x j) * (L j + S) = e j * L j + S * e j - x j * L j - S * x j :=
      fun j => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
    ring
  show entVec μ - S ≤ -(1 / c') * ∑ j, (e j - x j) * (L j + S)
  rw [hexp, hEnt]
  rw [h3] at hk
  have : -(1 / c') * (∑ j, e j * L j + S * c' + c * S - S * c)
      = -((1 / c') * ∑ j, e j * L j) - S := by field_simp; ring
  rw [this]
  linarith

/-- Cauchy–Schwarz step: `−(1/c') Σ Eⱼ qⱼ ≤ (c/c') √(Σ Eⱼ²/xⱼ²) √(Σ σⱼ² qⱼ²)`, `σ = x/c`. -/
theorem cs_step (x E q : Fin d → ℝ) (hx : ∀ j, 0 < x j) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    -(1 / c') * ∑ j, E j * q j ≤
      c / c' * (Real.sqrt (∑ j, E j ^ 2 / x j ^ 2) *
        Real.sqrt (∑ j, (x j / c) ^ 2 * q j ^ 2)) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => -(E j / x j))
    (fun j => x j / c * q j)
  have e1 : ∑ j, -(E j / x j) * (x j / c * q j) = -(1 / c) * ∑ j, E j * q j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by field_simp [(hx j).ne']
  have e2 : ∑ j, (-(E j / x j)) ^ 2 = ∑ j, E j ^ 2 / x j ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [neg_sq, div_pow]
  have e3 : ∑ j, (x j / c * q j) ^ 2 = ∑ j, (x j / c) ^ 2 * q j ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [mul_pow]
  rw [e1, e2, e3] at hcs
  have : -(1 / c') * ∑ j, E j * q j = c / c' * (-(1 / c) * ∑ j, E j * q j) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hcs (div_nonneg hc.le hc'.le)

/-- **Two-sided Klein bound** (plan §0(b)): for `X, X' ≻ 0`,
`Sm X' − Sm X ≤ √(Gm X · affSq X (X' − X)) · tr X / tr X'`. -/
theorem klein2 {X X' : Mat} (hX : X.PosDef) (hX' : X'.PosDef) :
    Rqc.vnEntropy X' - Rqc.vnEntropy X ≤ Real.sqrt (Rqc.vnGradSq X * affSq X (X' - X)) * X.trace.re / X'.trace.re := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [Rqc.vnEntropy, entVec, Rqc.vnGradSq, Rqc.sqLogVar]
  set V : Mat := (hX.1.eigenvectorUnitary : Mat) with hVdef
  set U' : Mat := (hX'.1.eigenvectorUnitary : Mat) with hU'def
  set x := hX.1.eigenvalues with hxdef
  set μ := hX'.1.eigenvalues with hμdef
  have hV : V ∈ unitaryGroup (Fin d) ℂ := hX.1.eigenvectorUnitary.2
  have hxpos : ∀ j, 0 < x j := hX.eigenvalues_pos
  have hμpos : ∀ j, 0 < μ j := hX'.eigenvalues_pos
  have hc : 0 < ∑ j, x j := Finset.sum_pos (fun j _ => hxpos j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hc' : 0 < ∑ j, μ j := Finset.sum_pos (fun j _ => hμpos j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have htr : X.trace.re = ∑ j, x j := by
    rw [hX.1.trace_eq_sum_eigenvalues, Complex.re_sum]; rfl
  have htr' : X'.trace.re = ∑ j, μ j := by
    rw [hX'.1.trace_eq_sum_eigenvalues, Complex.re_sum]; rfl
  -- doubly stochastic overlap matrix
  set W : Mat := Vᴴ * U' with hW
  have hUU : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hUU' : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hVV : U' * star U' = 1 := Matrix.mem_unitaryGroup_iff.mp hX'.1.eigenvectorUnitary.2
  have hVV' : star U' * U' = 1 := Matrix.mem_unitaryGroup_iff'.mp hX'.1.eigenvectorUnitary.2
  have hspec' : X' = U' * diagonal (fun i => ((μ i : ℝ) : ℂ)) * star U' := spec_eq hX'.1
  have hspec : X = V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V := spec_eq hX.1
  have hconj : Vᴴ * X' * V = W * diagonal (fun i => ((μ i : ℝ) : ℂ)) * Wᴴ := by
    rw [hspec', hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  have hWW : W * Wᴴ = 1 := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U', ← Matrix.star_eq_conjTranspose U', hVV, Matrix.one_mul,
      ← Matrix.star_eq_conjTranspose, hUU']
  have hWW' : Wᴴ * W = 1 := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V, ← Matrix.star_eq_conjTranspose V, hUU, Matrix.one_mul,
      ← Matrix.star_eq_conjTranspose, hVV']
  set P : Fin d → Fin d → ℝ := fun i j => Complex.normSq (W j i) with hP
  have hcol : ∀ j, ∑ i, P i j = 1 := by
    intro j
    have h := congrArg (fun M : Mat => (M j j).re) hWW
    simp only [Matrix.one_apply_eq, Complex.one_re] at h
    rw [← h, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hrow : ∀ i, ∑ j, P i j = 1 := by
    intro i
    have h := congrArg (fun M : Mat => (M i i).re) hWW'
    simp only [Matrix.one_apply_eq, Complex.one_re] at h
    rw [← h, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.ofReal_re]
  set e : Fin d → ℝ := fun j => ((star V * X' * V) j j).re with hedef
  have he : ∀ j, e j = ∑ i, μ i * P i j := by
    intro j
    show ((Vᴴ * X' * V) j j).re = _
    rw [hconj, diag_conj_diagonal_re]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- diagonal of `Vᴴ X V`
  have hdX : star V * X * V = diagonal (fun i => ((x i : ℝ) : ℂ)) := by
    rw [hspec]
    calc star V * (V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V) * V
        = (star V * V) * diagonal (fun i => ((x i : ℝ) : ℂ)) * (star V * V) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  set E : Mat := X' - X with hEdef
  have hEre : ∀ j, ((star V * E * V) j j).re = e j - x j := by
    intro j
    rw [hEdef, Matrix.mul_sub, Matrix.sub_mul, hdX, Matrix.sub_apply, Complex.sub_re]
    simp [hedef]
  have hE : Eᴴ = E := by
    rw [hEdef, Matrix.conjTranspose_sub, hX.1.eq, hX'.1.eq]
  have haff := diag_le_affSq hV hxpos hE
  rw [← hspec] at haff
  have hdiag : ∑ j, (e j - x j) ^ 2 / x j ^ 2 ≤ affSq X E := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) haff
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [← hEre j]
    exact sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_re_le_norm _)
  -- assemble
  have hK := klein_diff_vec μ x e P (fun i => (hμpos i).le) hxpos
    (fun i j => Complex.normSq_nonneg _) hrow hcol he hc' hc
  have hCS := cs_step x (fun j => e j - x j)
    (fun j => Real.log (x j / ∑ k, x k) + entVec x) hxpos hc hc'
  have hG : Rqc.vnGradSq X = ∑ j, (x j / ∑ k, x k) ^ 2 * (Real.log (x j / ∑ k, x k) + entVec x) ^ 2 := by
    rw [Gm_of_isHermitian hX.1]; rfl
  rw [Sm_of_isHermitian hX.1, Sm_of_isHermitian hX'.1, htr, htr']
  rw [← hG] at hCS
  have hsq : Real.sqrt (∑ j, (e j - x j) ^ 2 / x j ^ 2) * Real.sqrt (Rqc.vnGradSq X)
      ≤ Real.sqrt (Rqc.vnGradSq X * affSq X E) := by
    rw [Real.sqrt_mul (Gm_nonneg X), mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiag) (Real.sqrt_nonneg _)
  calc entVec μ - entVec x
      ≤ _ := hK
    _ ≤ _ := hCS
    _ ≤ (∑ j, x j) / (∑ j, μ j) * Real.sqrt (Rqc.vnGradSq X * affSq X E) :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg hc.le hc'.le)
    _ = _ := by ring

/-- the other direction of the two-sided bound -/
theorem klein2_symm {X X' : Mat} (hX : X.PosDef) (hX' : X'.PosDef) :
    Rqc.vnEntropy X - Rqc.vnEntropy X' ≤ Real.sqrt (Rqc.vnGradSq X' * affSq X' (X - X')) * X'.trace.re / X.trace.re :=
  klein2 hX' hX

end

section
open Matrix BigOperators
open scoped ComplexOrder

/-! ## Scalar entropy facts -/

/-- `∑ ρᵢ |log ρᵢ + S|` for the normalised vector `ρ = lam/∑lam`, `S = entVec lam`. -/
noncomputable def entAbsDev {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  ∑ i, (lam i / ∑ j, lam j) * |Real.log (lam i / ∑ j, lam j) + entVec lam|

theorem entVec_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (lam : Fin d → ℝ) :
    entVec (fun i => c * lam i) = entVec lam := by
  unfold entVec
  have : ∀ i, c * lam i / ∑ j, c * lam j = lam i / ∑ j, lam j := by
    intro i
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hc]
  simp_rw [this]

theorem M1_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (lam : Fin d → ℝ) :
    Rqc.entAbsDev (fun i => c * lam i) = Rqc.entAbsDev lam := by
  unfold Rqc.entAbsDev
  have : ∀ i, c * lam i / ∑ j, c * lam j = lam i / ∑ j, lam j := by
    intro i
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hc]
  simp_rw [this, entVec_smul hc]

/-- Symmetric sums only depend on the multiset of values. -/
theorem sum_eq_of_multiset {d : ℕ} {a b : Fin d → ℝ}
    (h : Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val) (f : ℝ → ℝ) :
    ∑ i, f (a i) = ∑ i, f (b i) := by
  have := congrArg (fun m => (m.map f).sum) h
  simpa [Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_def] using this

theorem entVec_eq_of_multiset {d : ℕ} {a b : Fin d → ℝ}
    (h : Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val) :
    entVec a = entVec b := by
  have hs : ∑ j, a j = ∑ j, b j := sum_eq_of_multiset h id
  unfold entVec
  rw [hs]
  exact congrArg Neg.neg (sum_eq_of_multiset h (fun x => (x / ∑ j, b j) * Real.log (x / ∑ j, b j)))

theorem M1_eq_of_multiset {d : ℕ} {a b : Fin d → ℝ}
    (h : Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val) :
    Rqc.entAbsDev a = Rqc.entAbsDev b := by
  have hs : ∑ j, a j = ∑ j, b j := sum_eq_of_multiset h id
  have he := entVec_eq_of_multiset h
  unfold Rqc.entAbsDev
  rw [hs, he]
  exact sum_eq_of_multiset h
    (fun x => (x / ∑ j, b j) * |Real.log (x / ∑ j, b j) + entVec b|)

/-- eigenvalues of `c • X` are `c` times those of `X` (as multisets) -/
theorem eig_multiset_smul {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) {c : ℝ}
    (hcX : (c • X).IsHermitian) :
    Multiset.map hcX.eigenvalues Finset.univ.val
      = Multiset.map (fun i => c * hX.eigenvalues i) Finset.univ.val := by
  have hspec := spec_eq hX
  rw [Matrix.star_eq_conjTranspose] at hspec
  have h1 : c • X = (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      diagonal (fun i => ((c * hX.eigenvalues i : ℝ) : ℂ)) *
      (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h; simp [Complex.real_smul]
    · simp [h]
  have h2 : (c • X).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((c * hX.eigenvalues i : ℝ) : ℂ)) := by
    rw [h1, charpoly_conj (d := d) hX.eigenvectorUnitary.2]
    simp [charpoly_diagonal]
  have h3 := hcX.roots_charpoly_eq_eigenvalues
  rw [h2, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)] at h3
  simp only [Polynomial.roots_X_sub_C] at h3
  refine Multiset.map_injective Complex.ofReal_injective ?_
  simp only [Multiset.map_map, Function.comp_def]
  simpa [Multiset.map_map, Function.comp_def, eq_comm] using h3

theorem Sm_smul {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) {c : ℝ} (hc : 0 < c) :
    Rqc.vnEntropy (c • X) = Rqc.vnEntropy X := by
  have hcX : (c • X).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, hX.eq]
  rw [Sm_of_isHermitian hcX, Sm_of_isHermitian hX,
    entVec_eq_of_multiset (eig_multiset_smul hX hcX), entVec_smul hc.ne']

theorem M1_eig_smul {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) {c : ℝ}
    (hc : 0 < c) (hcX : (c • X).IsHermitian) :
    Rqc.entAbsDev hcX.eigenvalues = Rqc.entAbsDev hX.eigenvalues := by
  rw [M1_eq_of_multiset (eig_multiset_smul hX hcX), M1_smul hc.ne']

/-! ## `M1 ≤ 2 S ≤ 2 log d` -/

theorem ent_nonneg_le_log {d : ℕ} (hd : 0 < d) (ρ : Fin d → ℝ) (h0 : ∀ i, 0 ≤ ρ i)
    (h1 : ∑ i, ρ i = 1) :
    0 ≤ -∑ i, ρ i * Real.log (ρ i) ∧ -∑ i, ρ i * Real.log (ρ i) ≤ Real.log d := by
  have hle : ∀ i, ρ i ≤ 1 := fun i => h1 ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · rw [neg_nonneg]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h0 i)
      (Real.log_nonpos (h0 i) (hle i))
  · have key : ∀ i, -(ρ i * Real.log (ρ i)) - ρ i * Real.log d ≤ 1 / d - ρ i := by
      intro i
      rcases (h0 i).eq_or_lt with h | h
      · rw [← h]; simp
      · have hx : 0 < 1 / ((d : ℝ) * ρ i) := by positivity
        have hl := Real.log_le_sub_one_of_pos hx
        rw [one_div, Real.log_inv, Real.log_mul hdpos.ne' h.ne'] at hl
        have := mul_le_mul_of_nonneg_left hl h.le
        have e : ρ i * (((d : ℝ) * ρ i)⁻¹ - 1) = 1 / d - ρ i := by field_simp
        nlinarith
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, h1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have : (d : ℝ) * (1 / d) = 1 := by field_simp
    linarith

theorem M1_le_two_log {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ) (h0 : ∀ i, 0 ≤ lam i)
    (hpos : 0 < ∑ i, lam i) : Rqc.entAbsDev lam ≤ 2 * Real.log d := by
  set T := ∑ j, lam j with hT
  have hρ0 : ∀ i, 0 ≤ lam i / T := fun i => div_nonneg (h0 i) hpos.le
  have hρ1 : ∑ i, lam i / T = 1 := by rw [← Finset.sum_div]; exact div_self hpos.ne'
  have hle : ∀ i, lam i / T ≤ 1 := fun i => hρ1 ▸ Finset.single_le_sum (fun j _ => hρ0 j)
    (Finset.mem_univ i)
  obtain ⟨hS0, hSd⟩ := ent_nonneg_le_log hd (fun i => lam i / T) hρ0 hρ1
  have hS : entVec lam = -∑ i, lam i / T * Real.log (lam i / T) := rfl
  set S := entVec lam
  have term : ∀ i, lam i / T * |Real.log (lam i / T) + S|
      ≤ -(lam i / T * Real.log (lam i / T)) + lam i / T * S := by
    intro i
    have hl := Real.log_nonpos (hρ0 i) (hle i)
    have : |Real.log (lam i / T) + S| ≤ -Real.log (lam i / T) + S :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have := mul_le_mul_of_nonneg_left this (hρ0 i)
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => term i)
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hρ1] at hsum
  unfold Rqc.entAbsDev
  linarith

/-! ## The scalar heart of the Loewner modulus -/

theorem scalar_step {d : ℕ} (lam dd : Fin d → ℝ) (h1 : ∑ i, lam i = 1) (hd1 : ∑ i, dd i = 1)
    {r : ℝ} (_hr : 0 < r) (hlo : ∀ j, r⁻¹ * lam j ≤ dd j) (hhi : ∀ j, dd j ≤ r * lam j)
    (hl0 : ∀ j, 0 ≤ lam j) :
    -∑ j, dd j * Real.log (lam j) - entVec lam ≤ (r - r⁻¹) / 2 * Rqc.entAbsDev lam := by
  have hS : entVec lam = -∑ i, lam i * Real.log (lam i) := by simp [entVec, h1]
  set S := entVec lam with hSdef
  have hq0 : ∑ j, lam j * (Real.log (lam j) + S) = 0 := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1]
    rw [hS]; ring
  have hM : Rqc.entAbsDev lam = ∑ j, lam j * |Real.log (lam j) + S| := by simp [Rqc.entAbsDev, h1, hSdef]
  have hdq : -∑ j, dd j * Real.log (lam j) - S = -∑ j, dd j * (Real.log (lam j) + S) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hd1]; ring
  set c := (r + r⁻¹) / 2
  set w := (r - r⁻¹) / 2
  have hc : ∑ j, (dd j - c * lam j) * (Real.log (lam j) + S) = ∑ j, dd j * (Real.log (lam j) + S) := by
    have : ∑ j, c * lam j * (Real.log (lam j) + S) = 0 := by
      simp only [mul_assoc, ← Finset.mul_sum, hq0, mul_zero]
    simp only [sub_mul, Finset.sum_sub_distrib, this, sub_zero]
  have hb : ∀ j, |dd j - c * lam j| ≤ w * lam j := by
    intro j
    have := hl0 j
    rw [abs_le]; constructor <;> simp only [c, w] <;> nlinarith [hlo j, hhi j]
  have term : ∀ j, -((dd j - c * lam j) * (Real.log (lam j) + S))
      ≤ w * (lam j * |Real.log (lam j) + S|) := by
    intro j
    calc -((dd j - c * lam j) * (Real.log (lam j) + S))
        ≤ |(dd j - c * lam j) * (Real.log (lam j) + S)| := neg_le_abs _
      _ = |dd j - c * lam j| * |Real.log (lam j) + S| := abs_mul _ _
      _ ≤ (w * lam j) * |Real.log (lam j) + S| :=
          mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => term j)
  rw [Finset.sum_neg_distrib, hc, ← Finset.mul_sum, ← hM] at hsum
  rw [hdq]; exact hsum

theorem S_loewner_one {d : ℕ} (hd : 0 < d) {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h1 : (Y - a • X).PosSemidef) (h2 : (b • X - Y).PosSemidef) :
    Rqc.vnEntropy Y - Rqc.vnEntropy X ≤ (b / a - a / b) / 2 * Rqc.entAbsDev hX.1.eigenvalues := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have tX := trace_re_pos hd hX
  have tY := trace_re_pos hd hY
  have t1 := trace_re_smul_sub h1
  have t2 := trace_re_sub_smul h2
  set tx := X.trace.re
  set ty := Y.trace.re
  have hρ : ((1 / tx) • X).PosDef := hX.smul (by positivity)
  have hσ : ((1 / ty) • Y).PosDef := hY.smul (by positivity)
  set ρ := (1 / tx) • X with hρdef
  set σ := (1 / ty) • Y with hσdef
  have hρH := hρ.1
  have hσH := hσ.1
  have htrρ : ρ.trace.re = 1 := by
    simp only [hρdef, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]; field_simp; rfl
  have htrσ : σ.trace.re = 1 := by
    simp only [hσdef, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]; field_simp; rfl
  -- Loewner sandwich for the normalised states
  have hσlo : (σ - (a / b) • ρ).PosSemidef := by
    have e : σ - (a / b) • ρ
        = (1 / ty) • (Y - a • X) + (a / ty - a / b * (1 / tx)) • X := by
      simp only [hσdef, hρdef, smul_sub, smul_smul, sub_smul]
      simp only [mul_one_div]
      module
    rw [e]
    refine PosSemidef.add (h1.smul (by positivity)) (hX.posSemidef.smul ?_)
    have : a / b * (1 / tx) ≤ a / ty := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) tY]
      nlinarith
    linarith
  have hσhi : ((b / a) • ρ - σ).PosSemidef := by
    have e : (b / a) • ρ - σ
        = (1 / ty) • (b • X - Y) + (b / a * (1 / tx) - b / ty) • X := by
      simp only [hσdef, hρdef, smul_sub, smul_smul, sub_smul]
      simp only [mul_one_div]
      module
    rw [e]
    refine PosSemidef.add (h2.smul (by positivity)) (hX.posSemidef.smul ?_)
    have : b / ty ≤ b / a * (1 / tx) := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ tY (by positivity)]
      nlinarith
    linarith
  set V : Matrix (Fin d) (Fin d) ℂ := (hρH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hV
  have hVu : V ∈ Matrix.unitaryGroup (Fin d) ℂ := hρH.eigenvectorUnitary.2
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hVu
  have hVV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hVu
  set lam := hρH.eigenvalues with hlam
  have hlpos : ∀ j, 0 < lam j := hρ.eigenvalues_pos
  -- diagonal of Vᴴ ρ V
  have hdiagρ : ∀ j, ((Vᴴ * ρ * V) j j).re = lam j := by
    intro j
    have hs := spec_eq hρH
    rw [Matrix.star_eq_conjTranspose] at hs
    have : Vᴴ * ρ * V = diagonal (fun i => ((lam i : ℝ) : ℂ)) := by
      conv_lhs => rw [hs]
      calc Vᴴ * (V * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Vᴴ) * V
          = (Vᴴ * V) * diagonal (fun i => ((lam i : ℝ) : ℂ)) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hVV']; simp
    rw [this]; simp
  have hb' := fun j => diag_conj_bounds hσlo hσhi V j
  have hlam1 : ∑ j, lam j = 1 := by
    have h := congrArg Complex.re hρH.trace_eq_sum_eigenvalues
    rw [htrρ, Complex.re_sum] at h
    rw [h]; rfl
  have hsumd : ∑ j, ((Vᴴ * σ * V) j j).re = 1 := by
    have : (Vᴴ * σ * V).trace = σ.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
    have h := congrArg Complex.re this
    rw [htrσ] at h
    rw [← h, Matrix.trace, Complex.re_sum]; rfl
  have hk := klein hσ.posSemidef hρH htrσ htrρ hlpos
  have hμ1 : ∑ i, hσ.posSemidef.1.eigenvalues i = 1 := by
    have h := congrArg Complex.re hσ.posSemidef.1.trace_eq_sum_eigenvalues
    rw [htrσ, Complex.re_sum] at h
    rw [h]; rfl
  have hSσ : Rqc.vnEntropy σ = -∑ i, hσ.posSemidef.1.eigenvalues i * Real.log (hσ.posSemidef.1.eigenvalues i) := by
    rw [Sm_of_isHermitian hσH]; simp [entVec, hμ1]
  have hsc := scalar_step lam (fun j => ((Vᴴ * σ * V) j j).re) hlam1 hsumd
    (r := b / a) (by positivity)
    (fun j => by
      have := (hb' j).1
      rw [hdiagρ j] at this
      rw [inv_div]; exact this)
    (fun j => by
      have := (hb' j).2
      rw [hdiagρ j] at this
      exact this)
    (fun j => (hlpos j).le)
  have hSρ : Rqc.vnEntropy ρ = entVec lam := Sm_of_isHermitian hρH
  have hYσ : Rqc.vnEntropy Y = Rqc.vnEntropy σ := (Sm_smul hY.1 (by positivity)).symm
  have hXρ : Rqc.vnEntropy X = Rqc.vnEntropy ρ := (Sm_smul hX.1 (by positivity)).symm
  have hM := M1_eig_smul hX.1 (c := 1 / tx) (by positivity) hρH
  rw [hYσ, hXρ, hSρ, ← hM]
  rw [inv_div] at hsc
  linarith

/-! ## The Loewner modulus of the entropy -/

/-- **Loewner modulus of `Sm`**: `a X ⪯ Y ⪯ b X` ⇒ `|Sm X - Sm Y| ≤ (b/a - a/b)/2 · M` for any `M`
dominating `M1` of both spectra. -/
theorem S_loewner {d : ℕ} (hd : 0 < d) {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h1 : (Y - a • X).PosSemidef) (h2 : (b • X - Y).PosSemidef) {M : ℝ}
    (hMX : Rqc.entAbsDev hX.1.eigenvalues ≤ M) (hMY : Rqc.entAbsDev hY.1.eigenvalues ≤ M) :
    |Rqc.vnEntropy X - Rqc.vnEntropy Y| ≤ (b / a - a / b) / 2 * M := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hw : 0 ≤ (b / a - a / b) / 2 := by
    have : a / b ≤ b / a := by
      rw [div_le_div_iff₀ hb ha]; nlinarith
    linarith
  have A := S_loewner_one hd hX hY ha hab h1 h2
  have h1' : (X - b⁻¹ • Y).PosSemidef := by
    have := h2.smul (a := b⁻¹) (by positivity)
    convert this using 1
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  have h2' : (a⁻¹ • Y - X).PosSemidef := by
    have := h1.smul (a := a⁻¹) (by positivity)
    convert this using 1
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have B := S_loewner_one hd hY hX (inv_pos.mpr hb) (inv_anti₀ ha hab) h1' h2'
  have e : (a⁻¹ / b⁻¹ - b⁻¹ / a⁻¹) / 2 = (b / a - a / b) / 2 := by
    rw [inv_div_inv, inv_div_inv]
  rw [e] at B
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hMY hw]
  · nlinarith [mul_le_mul_of_nonneg_left hMX hw]

/-- `|Sm X - Sm Y| ≤ (b/a - a/b) · log d`. -/
theorem S_loewner_log {d : ℕ} (hd : 0 < d) {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h1 : (Y - a • X).PosSemidef) (h2 : (b • X - Y).PosSemidef) :
    |Rqc.vnEntropy X - Rqc.vnEntropy Y| ≤ (b / a - a / b) * Real.log d := by
  have key : ∀ {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.PosDef),
      Rqc.entAbsDev hZ.1.eigenvalues ≤ 2 * Real.log d := by
    intro Z hZ
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact M1_le_two_log hd _ (fun i => (hZ.eigenvalues_pos i).le)
      (Finset.sum_pos (fun i _ => hZ.eigenvalues_pos i) Finset.univ_nonempty)
  have := S_loewner hd hX hY ha hab h1 h2 (key hX) (key hY)
  linarith

end

end Rqc

end

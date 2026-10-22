import RqcLean.Analysis.MellinDeriv
import RqcLean.Spectral.HarishChandra.Assembly

/-!
# The master formula and the spherical expansions of `tr X²`, `(tr X)²` and `(tr X²)²`

Consequences of Harish-Chandra's formula (`Rqc.HC.harishChandra`) for positive definite matrices `X`:

* `alt_ratio_eq_psi`: at simple spectrum, `a_α(y)/a_δ(y) = (Δ(α)/Δ(δ)) ψ_α(diag y)`;
* `master_simple`, `master`: `tr Xⁿ = Σₘ cₘ(n) ψ_{δ+neₘ}(X)` for diagonal `X` with simple spectrum, and for
  **every** `X ≻ 0` and real `n`;
* `deg2_simple`, `trace_sq_eq_psi`, `specSum_sq_eq_psi`: `(tr X)²` and `tr X²` through the labels `δ+(2)`, `δ+(1,1)`
  (`d = k+2`; the first at simple spectrum);
* `deg4_simple`, `specSum_sq_sq_eq_psi`: `(tr X²)²` through the five partitions of `4` (`d = k+4`; the first at simple
  spectrum);
* `continuous_pivot_cj`: the pivots `πₘ(V X V†)` are continuous in `V`;
* `prod_rpow_shift_sub_erase`, `prod_rpow_shift_sub`: shifting the label at `m` changes only the `m`-th factor of the
  pivot product, `∏ᵢ pᵢ^{(α+neₘ)ᵢ−δᵢ} = (∏_{i≠m} pᵢ^{αᵢ−δᵢ}) pₘ^{αₘ+n−δₘ}` for any real `p`, and
  `= (∏ᵢ pᵢ^{αᵢ−δᵢ}) pₘⁿ` for positive `p`;
* `psi_shift_eq_integral`, `hasDerivAt_psi_shift_gen`: `n ↦ ψ_{α+neₘ}(X) = E_V G_α(V) πₘ(V X V†)ⁿ`
  (`G_α = ∏ᵢ πᵢ^{αᵢ−δᵢ}`) is differentiable at every `n₀` with derivative `E_V G_α πₘⁿ⁰ log πₘ` (a corollary of
  `Rqc.hasDerivAt_integral_mul_rpow`).

Proof pattern for the identities: at simple spectrum, an alternant identity (node shift,
`charformula22`) divided by `a_δ(y) ≠ 0`, then Harish-Chandra label by label; extension to all
positive `y` by continuity (`psi` is continuous, simple spectra are dense: `dense_injective`), and to
all `X ≻ 0` by the spectral theorem and unitary invariance (`exists_diag`).
-/

open MeasureTheory Matrix Filter Topology
open scoped ComplexOrder
open Rqc.Spherical (staircase shift vand alternant rpowSum)

noncomputable section

namespace Rqc.Spectral

variable {d : ℕ}

/-! ## Simple spectra -/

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

/-! ## The master formula -/

/-- master formula on diagonal matrices with simple spectrum -/
theorem master_simple {y : Fin d → ℝ} (hy : ∀ i, 0 < y i)
    (hinj : Function.Injective y) (n : ℝ) :
    ∑ i, y i ^ n = ∑ m : Fin d, Rqc.Spherical.cm d m n
      * psi (shift (staircase d) n m) (diagonal fun i => (y i : ℂ)) := by
  have h := Rqc.Spherical.master_pointwise y (staircase d) n hy
  rw [div_self (alternant_staircase_ne_zero hinj), mul_one] at h
  change ∑ i, y i ^ n = _ at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  change Rqc.Spherical.cm d m n * _ = _
  by_cases hv : vand (shift (staircase d) n m) = 0
  · simp [Rqc.Spherical.cm, hv]
  · rw [(Rqc.HC.harishChandra _).formula y hy hinj _ (det_vandermonde_ne_zero_iff.1 hv)]

/-- **Master formula, pointwise**: for every `X ≻ 0` and real `n`,
`tr Xⁿ = Σₘ cₘ(n) ψ_{δ+neₘ}(X)`, `cₘ(n) = Δ(δ+neₘ)/Δ(δ)` (`Rqc.Spherical.cm`). -/
theorem master {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (n : ℝ) :
    specSum (fun x => x ^ n) X
      = ∑ m : Fin d, Rqc.Spherical.cm d m n * psi (shift (staircase d) n m) X := by
  obtain ⟨y, hy, hspec, hpsi⟩ := exists_diag hX
  rw [hspec]
  simp_rw [hpsi]
  exact eq_of_simple (continuousOn_sum_rpow n)
    (continuousOn_finsetSum _ fun m _ => continuousOn_const.mul (continuousOn_psi_diag _))
    (fun y hy hinj => master_simple hy hinj n) hy

/-! ## Degree two: `(tr X)²` and `tr X²` -/

section Deg2
variable {k : ℕ}

theorem deg2_simple {y : Fin (k + 2) → ℝ} (hy : ∀ i, 0 < y i)
    (hinj : Function.Injective y) :
    (∑ i, y i) ^ 2 = ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2
          * psi (Rqc.partLabel (k + 2) [2]) (diagonal fun i => (y i : ℂ))
        + ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2
          * psi (Rqc.partLabel (k + 2) [1, 1]) (diagonal fun i => (y i : ℂ)) ∧
    ∑ i, y i ^ 2 = ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2
          * psi (Rqc.partLabel (k + 2) [2]) (diagonal fun i => (y i : ℂ))
        - ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2
          * psi (Rqc.partLabel (k + 2) [1, 1]) (diagonal fun i => (y i : ℂ)) := by
  have hδ := alternant_staircase_ne_zero (d := k + 2) hinj
  have hA := alt_ratio_eq_psi hy hinj (CharFormula.vand_ne_of_ratio (n_two (k := k)) (by positivity))
  have hB := alt_ratio_eq_psi hy hinj (CharFormula.vand_ne_of_ratio (n_one_one (k := k)) (by positivity))
  rw [n_two] at hA
  rw [n_one_one] at hB
  rw [partLabel_two] at hA ⊢
  rw [partLabel_one_one] at hB ⊢
  obtain ⟨h1, h2⟩ := alt_deg2 y hy
  rw [← hA, ← hB]
  constructor
  · field_simp; linarith
  · field_simp; linarith

/-- **`(tr X)²` through spherical functions**, `d = k + 2`:
`(tr X)² = n_{(2)} ψ_{δ+(2)}(X) + n_{(1,1)} ψ_{δ+(1,1)}(X)`, `n_{(2)} = d(d+1)/2`,
`n_{(1,1)} = d(d−1)/2`. -/
theorem trace_sq_eq_psi {X : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ}
    (hX : X.PosDef) :
    X.trace.re ^ 2 = ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2 * psi (Rqc.partLabel (k + 2) [2]) X
      + ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 * psi (Rqc.partLabel (k + 2) [1, 1]) X := by
  obtain ⟨y, hy, hspec, hpsi⟩ := exists_diag hX
  rw [← specSum_id hX.1, hspec, hpsi, hpsi]
  exact eq_of_simple (f := fun y : Fin (k + 2) → ℝ => (∑ i, id (y i)) ^ 2)
    ((continuous_finsetSum _ fun i _ => continuous_apply i).pow 2).continuousOn
    (continuousOn_deg2_rhs _ _ _ _) (fun y hy hinj => (deg2_simple hy hinj).1) hy

/-- **`tr X²` through spherical functions**, `d = k + 2`:
`tr X² = n_{(2)} ψ_{δ+(2)}(X) − n_{(1,1)} ψ_{δ+(1,1)}(X)`. -/
theorem specSum_sq_eq_psi {X : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ}
    (hX : X.PosDef) :
    specSum (fun x => x ^ 2) X
      = ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2 * psi (Rqc.partLabel (k + 2) [2]) X
        - ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 * psi (Rqc.partLabel (k + 2) [1, 1]) X := by
  obtain ⟨y, hy, hspec, hpsi⟩ := exists_diag hX
  rw [hspec, hpsi, hpsi, sub_eq_add_neg, ← neg_mul]
  exact eq_of_simple (f := fun y : Fin (k + 2) → ℝ => ∑ i, y i ^ 2)
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).continuousOn
    (continuousOn_deg2_rhs _ _ _ _)
    (fun y hy hinj => by rw [(deg2_simple hy hinj).2]; ring) hy

end Deg2

/-! ## Degree four: `(tr X²)²` -/

section Deg4
variable {k : ℕ}

theorem deg4_simple {y : Fin (k + 4) → ℝ} (hy : ∀ i, 0 < y i)
    (hinj : Function.Injective y) :
    (∑ i, y i ^ 2) ^ 2
      = Rqc.CharFormula.n4 k * psi (Rqc.CharFormula.lab4 k) (diagonal fun i => (y i : ℂ))
        - Rqc.CharFormula.n31 k * psi (Rqc.CharFormula.lab31 k) (diagonal fun i => (y i : ℂ))
        + 2 * Rqc.CharFormula.n22 k * psi (Rqc.CharFormula.lab22 k) (diagonal fun i => (y i : ℂ))
        - Rqc.CharFormula.n211 k * psi (Rqc.CharFormula.lab211 k) (diagonal fun i => (y i : ℂ))
        + Rqc.CharFormula.n1111 k * psi (Rqc.CharFormula.lab1111 k) (diagonal fun i => (y i : ℂ)) := by
  have hδ := alternant_staircase_ne_zero (d := k + 4) hinj
  have hc := Rqc.CharFormula.charformula22 y hy
  unfold Rqc.CharFormula.n4 Rqc.CharFormula.n31 Rqc.CharFormula.n22 Rqc.CharFormula.n211 Rqc.CharFormula.n1111
  rw [← alt_ratio_eq_psi hy hinj Rqc.CharFormula.vand_lab4_ne,
    ← alt_ratio_eq_psi hy hinj Rqc.CharFormula.vand_lab31_ne,
    mul_assoc 2, ← alt_ratio_eq_psi hy hinj Rqc.CharFormula.vand_lab22_ne,
    ← alt_ratio_eq_psi hy hinj Rqc.CharFormula.vand_lab211_ne,
    ← alt_ratio_eq_psi hy hinj Rqc.CharFormula.vand_lab1111_ne]
  field_simp
  linarith

/-- **`(tr X²)²` through spherical functions** (character formula
`p₂² = s₍₄₎ − s₍₃,₁₎ + 2s₍₂,₂₎ − s₍₂,₁,₁₎ + s₍₁⁴₎`), `d = k + 4`:
`(tr X²)² = Σ_{μ ⊢ 4} χ_μ n_μ ψ_{δ+μ}(X)`, `χ = (1, −1, 2, −1, 1)`, `n_μ = Δ(δ+μ)/Δ(δ)`
(`Rqc.CharFormula.n4`, …; closed forms `Rqc.CharFormula.nμ_closed_forms`). -/
theorem specSum_sq_sq_eq_psi {X : Matrix (Fin (k + 4)) (Fin (k + 4)) ℂ} (hX : X.PosDef) :
    (specSum (fun x => x ^ 2) X) ^ 2
      = Rqc.CharFormula.n4 k * psi (Rqc.partLabel (k + 4) [4]) X
        - Rqc.CharFormula.n31 k * psi (Rqc.partLabel (k + 4) [3, 1]) X
        + 2 * Rqc.CharFormula.n22 k * psi (Rqc.partLabel (k + 4) [2, 2]) X
        - Rqc.CharFormula.n211 k * psi (Rqc.partLabel (k + 4) [2, 1, 1]) X
        + Rqc.CharFormula.n1111 k * psi (Rqc.partLabel (k + 4) [1, 1, 1, 1]) X := by
  obtain ⟨y, hy, hspec, hpsi⟩ := exists_diag hX
  rw [partLabel_four, partLabel_three_one, partLabel_two_two, partLabel_two_one_one,
    partLabel_one_one_one_one, hspec, hpsi, hpsi, hpsi, hpsi, hpsi]
  have hc : ∀ α : Fin (k + 4) → ℝ, ∀ c : ℝ, ContinuousOn
      (fun y : Fin (k + 4) → ℝ => c * psi α (diagonal fun i => (y i : ℂ))) {y | ∀ i, 0 < y i} :=
    fun α c => continuousOn_const.mul (continuousOn_psi_diag α)
  exact eq_of_simple (f := fun y : Fin (k + 4) → ℝ => (∑ i, y i ^ 2) ^ 2)
    ((continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).pow 2).continuousOn
    (((((hc _ _).sub (hc _ _)).add (hc _ _)).sub (hc _ _)).add (hc _ _))
    (fun y hy hinj => deg4_simple hy hinj) hy

end Deg4

/-! ## Differentiation in the label -/

section LabelDeriv

/-- the pivot `πₘ(V X V†)` is continuous in the unitary `V` -/
theorem continuous_pivot_cj {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (m : Fin d) :
    Continuous fun V : Rqc.UG d => Rqc.pivots (Rqc.cj V X) m := by
  have hc : Continuous fun V : Rqc.UG d => Rqc.cj V X := Rqc.continuous_cj X
  have e : (fun V : Rqc.UG d => Rqc.pivots (Rqc.cj V X) m) = fun V =>
      Rqc.leadingMinor (m + 1) m.isLt (Rqc.cj V X) / Rqc.leadingMinor m m.isLt.le (Rqc.cj V X) :=
    funext fun V => Rqc.pivots_eq (Rqc.cj_posDef hX V) m
  rw [e]
  exact (Rqc.continuous_leadingMinor hc _ _).div (Rqc.continuous_leadingMinor hc _ _) fun V =>
    (Rqc.leadingMinor_spec (Rqc.cj_posDef hX V) _ _).2.ne'

/-- shifting one coordinate of the label changes only the factor of the pivot product at `m`, and needs no
positivity: `∏ᵢ pᵢ^{(α+neₘ)ᵢ−δᵢ} = (∏_{i≠m} pᵢ^{αᵢ−δᵢ}) pₘ^{αₘ+n−δₘ}` -/
theorem prod_rpow_shift_sub_erase (p : Fin d → ℝ) (α : Fin d → ℝ) (m : Fin d) (n : ℝ) :
    ∏ i, p i ^ (shift α n m i - staircase d i)
      = (∏ i ∈ Finset.univ.erase m, p i ^ (α i - staircase d i)) * p m ^ (α m + n - staircase d m) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [shift, Finset.ne_of_mem_erase hi]
  · simp [shift]

/-- shifting one coordinate of the label multiplies the pivot product by `πₘⁿ`:
`∏ᵢ πᵢ^{(α+neₘ)ᵢ−δᵢ} = (∏ᵢ πᵢ^{αᵢ−δᵢ}) πₘⁿ` for positive `π` -/
theorem prod_rpow_shift_sub {p : Fin d → ℝ} (hp : ∀ i, 0 < p i) (α : Fin d → ℝ) (m : Fin d)
    (n : ℝ) :
    ∏ i, p i ^ (shift α n m i - staircase d i)
      = (∏ i, p i ^ (α i - staircase d i)) * p m ^ n := by
  rw [prod_rpow_shift_sub_erase,
    ← Finset.mul_prod_erase Finset.univ (fun i => p i ^ (α i - staircase d i)) (Finset.mem_univ m),
    add_sub_right_comm, Real.rpow_add (hp m)]
  ring

/-- **Pivot form of a shifted label**: `ψ_{α+neₘ}(X) = E_V G_α(V) πₘ(V X V†)ⁿ`,
`G_α(V) = ∏ᵢ πᵢ(V X V†)^{αᵢ−δᵢ}`. -/
theorem psi_shift_eq_integral {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (α : Fin d → ℝ)
    (m : Fin d) (n : ℝ) :
    psi (shift α n m) X
      = ∫ V, (∏ i, Rqc.pivots (Rqc.cj V X) i ^ (α i - staircase d i))
          * Rqc.pivots (Rqc.cj V X) m ^ n ∂Rqc.haarU := by
  rw [psi_def]
  exact integral_congr_ae (Eventually.of_forall fun V =>
    prod_rpow_shift_sub (fun i => Rqc.pivots_pos (Rqc.cj_posDef hX V) i) α m n)

/-- **Label derivative**: for `X ≻ 0` and any base label `α`, `n ↦ ψ_{α+neₘ}(X)` is differentiable at every
`n₀`, with derivative `E_V (∏ᵢ πᵢ^{(α+n₀eₘ)ᵢ−δᵢ}) log πₘ`, `π = pivots (V X V†)` (dominated differentiation:
all pivots lie in a compact subset of `(0, ∞)`). -/
theorem hasDerivAt_psi_shift_gen {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (α : Fin d → ℝ)
    (m : Fin d) (n₀ : ℝ) :
    HasDerivAt (fun n => psi (shift α n m) X)
      (∫ V, (∏ i, Rqc.pivots (Rqc.cj V X) i ^ (shift α n₀ m i - staircase d i))
          * Real.log (Rqc.pivots (Rqc.cj V X) m) ∂Rqc.haarU) n₀ := by
  have hpos : ∀ i V, 0 < Rqc.pivots (Rqc.cj V X) i := fun i V =>
    Rqc.pivots_pos (Rqc.cj_posDef hX V) i
  have hG : Continuous fun V : Rqc.UG d => ∏ i, Rqc.pivots (Rqc.cj V X) i ^ (α i - staircase d i) :=
    continuous_finsetProd _ fun i _ =>
      (continuous_pivot_cj hX i).rpow_const fun V => Or.inl (hpos i V).ne'
  have h := Rqc.hasDerivAt_integral_mul_rpow (μ := Rqc.haarU) hG (continuous_pivot_cj hX m)
    (hpos m) n₀
  simp_rw [← psi_shift_eq_integral hX α m] at h
  convert h using 1
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show (∏ i, Rqc.pivots (Rqc.cj V X) i ^ (shift α n₀ m i - staircase d i)) * _ = _
  rw [prod_rpow_shift_sub (fun i => hpos i V)]
  ring

end LabelDeriv

end Rqc.Spectral

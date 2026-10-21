import ExactEntropy.EulerMaclaurin
import RqcLean.Spectral.Alternant
import RqcLean.Analysis.EulerMaclaurin

/-!
# The Brownian model (`§4` of `exact_entropy_brownian.tex`)

Pure real algebra and calculus: no probability enters this file.

The Brownian model `ν_{τ,d}` is the (unformalised) law on positive matrices with Gaussian
log-pivots `N(τ b, τ Σ)`; equivalently it is specified by its spherical transform
`E_{ν_{τ,d}} ψ_{δ+s} := e^{τΛ(s)}` for `s ∈ ℝ^d` (`def:brownian`), where `Λ` is the quadratic form
`Λ(μ) = (1/d)[c(μ) − |μ|(|μ|−1)/(2d)]`, `c(μ) = (1/2)Σᵢ(μᵢ² − (2i−1)μᵢ)` (`def:Lambda`, `i`
`1`-indexed in the paper; here `μ : Fin d → ℝ` is `0`-indexed, so the paper's `i` is Lean's `i+1`
and `2i−1` becomes `2i+1`). Realising this law is a genuine matrix Brownian motion
`dX = X^{1/2} dH X^{1/2}` (`§4`, before `def:brownian`) is *not* formalised here — there is no
theory of matrix-valued SDEs in this Mathlib snapshot — nor is the martingale argument
(Prop. before `thm:ED-brownian`) that identifies `E ψ_{δ+s}(X_τ) = e^{τΛ(s)}` with an actual
stochastic process. What *is* formalised is exactly what `Corollary ED` (`Spherical.ED`) computes
when the value `ψ_{δ+ne_m}(A)^t` is replaced, term by term, by its postulated Brownian value
`zetaB τ n m = e^{τΛ(ne_m)}` (`§4`, "substituting `e^{τΛ(α-δ)}` for `E ψ_α`"): the resulting mean
density `E_{ν_{τ,d}} D̂ := (1/d) ∂_n[Σ_m c_m(n) e^{τΛ(ne_m)}]_{n=1}` (`EDhatB`) equals the
closed-form `EDEM(τ,d)` of `EulerMaclaurin.EDEM` *exactly*, with no error term
(`thm:ED-brownian`) — unlike the general process, where `Spherical.ED` only expresses
`E tr(X_t log X_t)` in terms of confluent limits of `ψ`.  Since `n ↦ Λ(ne_m)` is a polynomial
(not merely the value at `n = 1` of some analytic family with a confluent singularity elsewhere),
`zetaB τ · m` is smooth at every `n`, so no confluent limit is needed in the `m ≥ 2` terms here:
the `HasDerivAt` combinators below apply unconditionally, in contrast to
`Spherical.psi_confluent_tendsto`.
-/

open Finset

namespace Brownian

/-- the quadratic symbol `Λ(μ)` of the Brownian model (`μ = α − δ`; the paper's `1`-indexed `i`
is Lean's `i + 1`, so the paper's `2i − 1` becomes `2i + 1` below). -/
noncomputable def Lambda (d : ℕ) (μ : Fin d → ℝ) : ℝ :=
  (1 / d) * ((1 / 2) * ∑ i, (μ i ^ 2 - (2 * (i : ℝ) + 1) * μ i)
    - (∑ i, μ i) * ((∑ i, μ i) - 1) / (2 * d))

/-- the Brownian model's transform at single-column labels: `E ψ_{δ+n eₘ} = exp(τ Λ(n eₘ))`. -/
noncomputable def zetaB (d : ℕ) (τ n : ℝ) (m : Fin d) : ℝ :=
  Real.exp (τ * Lambda d (Pi.single m n))

section Single

variable {d : ℕ}

private lemma sum_pi_single_sq_sub (m : Fin d) (n : ℝ) :
    ∑ i, ((Pi.single m n : Fin d → ℝ) i ^ 2
        - (2 * (i : ℝ) + 1) * (Pi.single m n : Fin d → ℝ) i)
      = n ^ 2 - (2 * (m : ℝ) + 1) * n := by
  rw [Finset.sum_eq_single m]
  · simp [Pi.single_eq_same]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro h; exact absurd (Finset.mem_univ m) h

private lemma sum_pi_single (m : Fin d) (n : ℝ) :
    ∑ i, (Pi.single m n : Fin d → ℝ) i = n := by
  rw [Finset.sum_eq_single m]
  · simp [Pi.single_eq_same]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro h; exact absurd (Finset.mem_univ m) h

/-- `Λ` at a single-column label, in closed form. -/
theorem Lambda_single_eq (m : Fin d) (n : ℝ) :
    Lambda d (Pi.single m n)
      = (n ^ 2 - (2 * (m : ℝ) + 1) * n) / (2 * (d : ℝ)) - (n * (n - 1)) / (2 * (d : ℝ) ^ 2) := by
  unfold Lambda
  rw [sum_pi_single_sq_sub, sum_pi_single]
  ring

/-- `Λ(eₘ) = −m/d` (`0`-indexed `m`; the paper's `Λ(e_m) = -(m-1)/d`, `m` `1`-indexed). -/
theorem Lambda_single_one (m : Fin d) : Lambda d (Pi.single m 1) = -((m : ℝ)) / d := by
  rw [Lambda_single_eq]; ring

/-- `∂_n Λ(n eₘ)` at any `n`. -/
theorem hasDerivAt_Lambda_single (m : Fin d) (n : ℝ) :
    HasDerivAt (fun n : ℝ => Lambda d (Pi.single m n))
      ((2 * n - (2 * (m : ℝ) + 1)) / (2 * (d : ℝ)) - (2 * n - 1) / (2 * (d : ℝ) ^ 2)) n := by
  have heq : (fun n : ℝ => Lambda d (Pi.single m n))
      = fun n => (n ^ 2 - (2 * (m : ℝ) + 1) * n) / (2 * (d : ℝ)) - (n * (n - 1)) / (2 * (d : ℝ) ^ 2) :=
    funext (Lambda_single_eq m)
  rw [heq]
  have hA : HasDerivAt (fun n : ℝ => n ^ 2 - (2 * (m : ℝ) + 1) * n) (2 * n - (2 * (m : ℝ) + 1)) n := by
    have h := (hasDerivAt_pow 2 n).sub ((hasDerivAt_id n).const_mul (2 * (m : ℝ) + 1))
    exact h.congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have hB : HasDerivAt (fun n : ℝ => n * (n - 1)) (2 * n - 1) n := by
    have h := (hasDerivAt_id' (x := n)).mul ((hasDerivAt_id' (x := n)).sub_const 1)
    exact h.congr_deriv (by ring)
  exact (hA.div_const (2 * (d : ℝ))).sub (hB.div_const (2 * (d : ℝ) ^ 2))

/-- `∂_n Λ(n eₘ)` specialised at `n = 1`. -/
theorem hasDerivAt_Lambda_single_one (m : Fin d) :
    HasDerivAt (fun n : ℝ => Lambda d (Pi.single m n))
      ((1 - 2 * (m : ℝ)) / (2 * (d : ℝ)) - 1 / (2 * (d : ℝ) ^ 2)) 1 :=
  (hasDerivAt_Lambda_single m 1).congr_deriv (by ring)

/-- `brownianG1(d) = ∂_n Λ(n e₀)|_{n=1} = (d-1)/(2d²)` (`m = 0`, i.e. the paper's `m = 1`). -/
theorem hasDerivAt_Lambda_single_zero [NeZero d] :
    HasDerivAt (fun n : ℝ => Lambda d (Pi.single (0 : Fin d) n)) (((d : ℝ) - 1) / (2 * (d : ℝ) ^ 2)) 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  refine (hasDerivAt_Lambda_single_one (0 : Fin d)).congr_deriv ?_
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
  field_simp

/-- `∂_n zetaB(τ,d,m)(n)` at any `n`. -/
theorem hasDerivAt_zetaB (τ : ℝ) (m : Fin d) (n : ℝ) :
    HasDerivAt (fun n : ℝ => zetaB d τ n m)
      (zetaB d τ n m
        * (τ * ((2 * n - (2 * (m : ℝ) + 1)) / (2 * (d : ℝ)) - (2 * n - 1) / (2 * (d : ℝ) ^ 2)))) n := by
  unfold zetaB
  exact ((hasDerivAt_Lambda_single m n).const_mul τ).exp

/-- `∂_n zetaB(τ,d,m)(n)` at `n = 1`. -/
theorem hasDerivAt_zetaB_one (τ : ℝ) (m : Fin d) :
    HasDerivAt (fun n : ℝ => zetaB d τ n m)
      (zetaB d τ 1 m * (τ * ((1 - 2 * (m : ℝ)) / (2 * (d : ℝ)) - 1 / (2 * (d : ℝ) ^ 2)))) 1 := by
  unfold zetaB
  exact ((hasDerivAt_Lambda_single_one m).const_mul τ).exp

end Single

/-- mean-density term of the Brownian model, via the master formula with `ψ_{δ+ne_m}(A)^t`
replaced by its Brownian value `zetaB d τ n m` (`§4`, before `thm:ED-brownian`). -/
noncomputable def EDhatB (d : ℕ) (τ : ℝ) : ℝ :=
  (1 / (d : ℝ)) * deriv (fun n => ∑ m : Fin d, Rqc.Spherical.cm d m n * zetaB d τ n m) 1

/-- `H_{k+1} − 1 = Σ_{j<k} 1/(j+2)`, the `m = 0` weight of `Rqc.Spherical.cOne_hasDerivAt` matched to
`Rqc.EulerMaclaurin.H`. -/
theorem H_succ_sub_one (k : ℕ) :
    Rqc.EulerMaclaurin.H (k + 1) - 1 = ∑ j : Fin k, 1 / ((j : ℝ) + 2) := by
  induction k with
  | zero => simp [Rqc.EulerMaclaurin.H]
  | succ k ih =>
    have hH : Rqc.EulerMaclaurin.H (k + 1 + 1) = Rqc.EulerMaclaurin.H (k + 1) + 1 / ((k : ℝ) + 2) := by
      unfold Rqc.EulerMaclaurin.H
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      ring
    rw [hH, Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin k, (1 : ℝ) / ((i.castSucc : ℝ) + 2) = 1 / ((i : ℝ) + 2) := by
      intro i; rw [Fin.val_castSucc]
    rw [Finset.sum_congr rfl (fun i _ => hcast i)]
    simp only [Fin.val_last]
    linarith [ih]

/-- the `m ≥ 1` weights of the master formula, reindexed from `Fin k` to `Icc 1 k` to match
`EulerMaclaurin.EDEM`'s sum. -/
theorem reindex_tail_sum (k : ℕ) (τ : ℝ) :
    ∑ i : Fin k, ((k : ℝ) - (i : ℝ)) / ((i : ℝ) + 1) * Real.exp (-τ * ((i : ℝ) + 1) / ((k : ℝ) + 1))
      = ∑ j ∈ Icc 1 k, (((k : ℝ) + 1) - (j : ℝ)) / (j : ℝ) * Real.exp (-τ * (j : ℝ) / ((k : ℝ) + 1)) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ => ((k : ℝ) - (i : ℝ)) / ((i : ℝ) + 1) * Real.exp (-τ * ((i : ℝ) + 1) / ((k : ℝ) + 1))) k]
  have hIcc : Icc 1 k = Ico 1 (k + 1) := by
    ext x; rw [mem_Icc, mem_Ico]; omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro p _
  push_cast
  congr 1
  · ring
  · congr 1
    ring

/-- **Theorem ED-brownian.**  `E_{ν_{τ,d}} D̂ = EDEM(τ,d)` exactly, with no error term (contrast
`Spherical.ED`, whose `m ≥ 2` terms are confluent limits of `ψ`). -/
theorem ED_brownian (hd : 1 ≤ d) (τ : ℝ) : EDhatB d τ = EulerMaclaurin.EDEM τ d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  unfold EDhatB
  -- the `m = 0` term
  have hcm0 : HasDerivAt (Rqc.Spherical.cm (k + 1) 0) (((k : ℝ) + 1) * ∑ j : Fin k, 1 / ((j : ℝ) + 2)) 1 := by
    have heq : Rqc.Spherical.cm (k + 1) 0 = Rqc.Spherical.cOne k := funext Rqc.Spherical.cm_zero_eq
    rw [heq]; exact Rqc.Spherical.cOne_hasDerivAt k
  have hz0 := hasDerivAt_zetaB_one τ (0 : Fin (k + 1))
  have hterm0 : HasDerivAt (fun n => Rqc.Spherical.cm (k + 1) 0 n * zetaB (k + 1) τ n 0) _ 1 :=
    hcm0.mul hz0
  -- the `m = i.succ ≥ 1` terms
  have hcmS : ∀ i : Fin k, HasDerivAt (Rqc.Spherical.cm (k + 1) i.succ) (-(Rqc.Spherical.Rfac k i 1)) 1 :=
    fun i => Rqc.Spherical.cm_succ_hasDerivAt i
  -- assemble the derivative of the whole sum
  have hraw := hterm0.add
    (HasDerivAt.sum (u := (Finset.univ : Finset (Fin k)))
      fun i _ => (hcmS i).mul (hasDerivAt_zetaB_one τ i.succ))
  have hsum : HasDerivAt
      (fun n : ℝ => ∑ m : Fin (k + 1), Rqc.Spherical.cm (k + 1) m n * zetaB (k + 1) τ n m) _ 1 :=
    hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun n => by
      simp only [Pi.add_apply, Finset.sum_apply]
      exact Fin.sum_univ_succ (fun m => Rqc.Spherical.cm (k + 1) m n * zetaB (k + 1) τ n m))
  rw [hsum.deriv]
  -- numeric facts at `n = 1`
  have hcm01 : Rqc.Spherical.cm (k + 1) 0 1 = (k : ℝ) + 1 := by
    rw [Rqc.Spherical.cm_zero_eq]; exact Rqc.Spherical.cOne_one k
  have hz01 : zetaB (k + 1) τ 1 0 = 1 := by
    unfold zetaB; rw [Lambda_single_one]; norm_num
  have hcmS1 : ∀ i : Fin k, Rqc.Spherical.cm (k + 1) i.succ 1 = 0 := by
    intro i; rw [Rqc.Spherical.cm_succ]; ring
  have hRfac : ∀ i : Fin k, Rqc.Spherical.Rfac k i 1 = ((k : ℝ) - i) / ((i : ℝ) + 1) :=
    fun i => Rqc.Spherical.Rfac_one' i
  have hzS1 : ∀ i : Fin k, zetaB (k + 1) τ 1 i.succ = Real.exp (-τ * ((i : ℝ) + 1) / ((k : ℝ) + 1)) := by
    intro i
    unfold zetaB
    rw [Lambda_single_one]
    congr 1
    rw [Fin.val_succ]
    push_cast
    ring
  simp only [hcm01, hz01, hcmS1, hRfac, hzS1, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero,
    mul_one, one_mul, zero_mul, add_zero]
  have hnegsum :
      ∑ x : Fin k, -(((k : ℝ) - (x : ℝ)) / ((x : ℝ) + 1)) * Real.exp (-τ * ((x : ℝ) + 1) / ((k : ℝ) + 1))
        = -(∑ x : Fin k, ((k : ℝ) - (x : ℝ)) / ((x : ℝ) + 1) * Real.exp (-τ * ((x : ℝ) + 1) / ((k : ℝ) + 1))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hnegsum, ← H_succ_sub_one k, reindex_tail_sum k τ]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold EulerMaclaurin.EDEM
  have hsub : (k + 1 - 1 : ℕ) = k := by omega
  rw [hsub]
  push_cast
  field_simp
  ring

end Brownian

#print axioms Brownian.Lambda_single_one
#print axioms Brownian.hasDerivAt_Lambda_single_zero
#print axioms Brownian.ED_brownian

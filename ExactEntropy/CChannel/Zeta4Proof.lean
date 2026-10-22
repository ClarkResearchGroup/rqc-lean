import RqcLean.Spectral.Psi
import ExactEntropy.CChannel.Zeta4
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.CharFormula
import RqcLean.Spectral.PowerSums

/-!
# AX5 discharged: `CChannel.zeta4Facts`

`ψ_{δ+μ}(y) = s_μ(y)/s_μ(1^d)` for the five partitions `μ ⊢ 4`, with `s_μ` written in power sums, and
then `y = 1 + c`.

Route (pure alternant algebra, `d = k + 4`): with `L k a b c e = δ + (a,b,c,e,0,…)`,
* Pieri steps `p₁ a_{δ+λ} = Σ a_{δ+λ+□}` and Murnaghan–Nakayama for `p₂, p₃, p₄` on `a_δ`, all by one
  node shift (`Rqc.Spherical.node_shift`) whose tail terms (`m ≥ 4`) vanish and whose head terms either have
  a repeated entry or are sorted by one to three transpositions;
* together with `charformula22` (`p₂² a_δ`) these are eleven linear equations, solved degree by degree:
  `a_{δ+μ} = s_μ(P) a_δ` (`alt_s4`, …);
* `ψ_{δ+μ}(y) = s_μ(P)/n_μ` with the Weyl dimensions `n_μ` of `CharFormula22`;
* `P_n(1+c) = Σ_j C(n,j) p_j(c)`, `p₀ = d`, `p₁ = 0`, and a rational-function identity.
-/

open Rqc.PowerSums
open Rqc.CharFormula
open Rqc.Spherical Finset

namespace CChannel
namespace Zeta4Proof

variable {k : ℕ}

/-- `δ + (a, b, c, e, 0, …, 0)` in dimension `d = k + 4` -/
noncomputable def L (k : ℕ) (a b c e : ℕ) : Fin (k + 4) → ℝ := fun j =>
  staircase (k + 4) j + (if (j : ℕ) = 0 then (a : ℝ) else if (j : ℕ) = 1 then (b : ℝ)
    else if (j : ℕ) = 2 then (c : ℝ) else if (j : ℕ) = 3 then (e : ℝ) else 0)

/-- evaluate `L`, shifts of `L` and swaps of `L` at explicit indices -/
macro "Lval" : tactic => `(tactic| (
  simp (disch := omega) [L, shift_apply_val, staircase_apply, Nat.mod_eq_of_lt, Fin.val_succ,
    Fin.val_castSucc, Equiv.swap_apply_def, Fin.ext_iff]
  try push_cast
  try ring_nf))

theorem L_zero : L k 0 0 0 0 = staircase (k + 4) := by
  funext j; simp [L]

/-! ## Node shifts of `L` -/

theorem shift_L0 (a b c e n : ℕ) : shift (L k a b c e) (n : ℝ) 0 = L k (a + n) b c e := by
  apply funext_fin4 <;> intros <;> Lval

theorem shift_L1 (a b c e n : ℕ) : shift (L k a b c e) (n : ℝ) 1 = L k a (b + n) c e := by
  apply funext_fin4 <;> intros <;> Lval

theorem shift_L2 (a b c e n : ℕ) : shift (L k a b c e) (n : ℝ) 2 = L k a b (c + n) e := by
  apply funext_fin4 <;> intros <;> Lval

theorem shift_L3 (a b c e n : ℕ) : shift (L k a b c e) (n : ℝ) 3 = L k a b c (e + n) := by
  apply funext_fin4 <;> intros <;> Lval

/-- one node shift of `L`, when the tail terms vanish -/
theorem nsL (y : Fin (k + 4) → ℝ) (hy : ∀ i, 0 < y i) (a b c e n : ℕ)
    (htail : ∀ j : Fin k, alternant y (shift (L k a b c e) (n : ℝ) j.succ.succ.succ.succ) = 0) :
    (∑ i, y i ^ n) * alternant y (L k a b c e)
      = alternant y (L k (a + n) b c e) + alternant y (L k a (b + n) c e)
        + alternant y (L k a b (c + n) e) + alternant y (L k a b c (e + n)) := by
  have hpow : rpowSum y (n : ℝ) = ∑ i, y i ^ n := by
    unfold rpowSum; exact Finset.sum_congr rfl fun i _ => Real.rpow_natCast (y i) n
  rw [← hpow, node_shift y _ _ hy]
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, succ_two_eq_three]
  simp only [htail, Finset.sum_const_zero, add_zero]
  rw [shift_L0, shift_L1, shift_L2, shift_L3]
  ring

/-! ## Tails -/

theorem tail1 (y : Fin (k + 4) → ℝ) (a b c : ℕ) (j : Fin k) :
    alternant y (shift (L k a b c 0) ((1 : ℕ) : ℝ) j.succ.succ.succ.succ) = 0 :=
  alternant_eq_zero_of_apply_eq y _ j.succ.succ.succ.succ j.succ.succ.succ.castSucc (by finne)
    (by Lval)

theorem tail2 (y : Fin (k + 4) → ℝ) (j : Fin k) :
    alternant y (shift (L k 0 0 0 0) ((2 : ℕ) : ℝ) j.succ.succ.succ.succ) = 0 :=
  alternant_eq_zero_of_apply_eq y _ j.succ.succ.succ.succ j.succ.succ.castSucc.castSucc (by finne)
    (by Lval)

theorem tail3 (y : Fin (k + 4) → ℝ) (j : Fin k) :
    alternant y (shift (L k 0 0 0 0) ((3 : ℕ) : ℝ) j.succ.succ.succ.succ) = 0 :=
  alternant_eq_zero_of_apply_eq y _ j.succ.succ.succ.succ j.succ.castSucc.castSucc.castSucc (by finne)
    (by Lval)

theorem tail4 (y : Fin (k + 4) → ℝ) (j : Fin k) :
    alternant y (shift (L k 0 0 0 0) ((4 : ℕ) : ℝ) j.succ.succ.succ.succ) = 0 :=
  alternant_eq_zero_of_apply_eq y _ j.succ.succ.succ.succ j.castSucc.castSucc.castSucc.castSucc
    (by finne) (by Lval; split_ifs with h <;> first | exact absurd h (by omega) | ring)

/-! ## Heads with a repeated entry -/

section Van
variable (y : Fin (k + 4) → ℝ) {a b c e : ℕ}

theorem van01 (h : b = a + 1) : alternant y (L k a b c e) = 0 :=
  alternant_eq_zero_of_apply_eq y _ 0 1 (by finne)
    (by subst h; Lval)
theorem van12 (h : c = b + 1) : alternant y (L k a b c e) = 0 :=
  alternant_eq_zero_of_apply_eq y _ 1 2 (by finne)
    (by subst h; Lval)
theorem van23 (h : e = c + 1) : alternant y (L k a b c e) = 0 :=
  alternant_eq_zero_of_apply_eq y _ 2 3 (by finne)
    (by subst h; Lval)
theorem van02 (h : c = a + 2) : alternant y (L k a b c e) = 0 :=
  alternant_eq_zero_of_apply_eq y _ 0 2 (by finne)
    (by subst h; Lval)
theorem van13 (h : e = b + 2) : alternant y (L k a b c e) = 0 :=
  alternant_eq_zero_of_apply_eq y _ 1 3 (by finne)
    (by subst h; Lval)
theorem van03 (h : e = a + 3) : alternant y (L k a b c e) = 0 :=
  alternant_eq_zero_of_apply_eq y _ 0 3 (by finne)
    (by subst h; Lval)

end Van

/-! ## Sorting heads by transpositions -/

theorem L_swap01 (a b c e : ℕ) : L k a (b + 1) c e ∘ Equiv.swap (0 : Fin (k + 4)) 1 = L k b (a + 1) c e := by
  apply funext_fin4 <;> intros <;> Lval

theorem L_swap12 (a b c e : ℕ) : L k a b (c + 1) e ∘ Equiv.swap (1 : Fin (k + 4)) 2 = L k a c (b + 1) e := by
  apply funext_fin4 <;> intros <;> Lval

theorem L_swap23 (a b c e : ℕ) : L k a b c (e + 1) ∘ Equiv.swap (2 : Fin (k + 4)) 3 = L k a b e (c + 1) := by
  apply funext_fin4 <;> intros <;> Lval

section Swap
variable (y : Fin (k + 4) → ℝ)

theorem alt_sw01 (a b c e : ℕ) :
    alternant y (L k a (b + 1) c e) = - alternant y (L k b (a + 1) c e) := by
  rw [← L_swap01, alternant_perm, Equiv.Perm.sign_swap ne01]; simp

theorem alt_sw12 (a b c e : ℕ) :
    alternant y (L k a b (c + 1) e) = - alternant y (L k a c (b + 1) e) := by
  rw [← L_swap12, alternant_perm, Equiv.Perm.sign_swap ne12]; simp

theorem alt_sw23 (a b c e : ℕ) :
    alternant y (L k a b c (e + 1)) = - alternant y (L k a b e (c + 1)) := by
  rw [← L_swap23, alternant_perm, Equiv.Perm.sign_swap ne23]; simp

end Swap

/-! ## Bridges to the labels of `CharFormula22` -/

theorem lab4_eq : lab4 k = L k 4 0 0 0 := by
  apply funext_fin4 <;> intros <;> simp only [lab4] <;> Lval
theorem lab31_eq' : lab31 k = L k 3 1 0 0 := by
  apply funext_fin4 <;> intros <;> simp only [lab31] <;> Lval
theorem lab22_eq : lab22 k = L k 2 2 0 0 := by
  apply funext_fin4 <;> intros <;> simp only [lab22] <;> Lval
theorem lab211_eq : lab211 k = L k 2 1 1 0 := by
  apply funext_fin4 <;> intros <;> simp only [lab211] <;> Lval
theorem lab1111_eq : lab1111 k = L k 1 1 1 1 := by
  apply funext_fin4 <;> intros <;> simp only [lab1111] <;> Lval

/-! ## The eleven alternant equations and their solution -/

/-- normalise the output of `nsL`: add the literal indices, drop heads with a repeated entry -/
macro "nsnorm" h:ident : tactic => `(tactic| (
  simp (disch := decide) only [Nat.reduceAdd, van01, van12, van23, van02, van13, van03,
    add_zero] at $h:ident))

section Solve
variable (y : Fin (k + 4) → ℝ) (hy : ∀ i, 0 < y i)
include hy

/-- `a_{δ+μ} = s_μ(y) a_δ` for `μ ⊢ 4`, `s_μ` in power sums `P_n = Σ yᵢⁿ` -/
theorem alt_schur :
    alternant y (L k 4 0 0 0) = ((∑ i, y i ^ 1) ^ 4 / 24 + (∑ i, y i ^ 1) ^ 2 * (∑ i, y i ^ 2) / 4
        + (∑ i, y i ^ 2) ^ 2 / 8 + (∑ i, y i ^ 1) * (∑ i, y i ^ 3) / 3 + (∑ i, y i ^ 4) / 4)
        * alternant y (L k 0 0 0 0) ∧
    alternant y (L k 3 1 0 0) = ((∑ i, y i ^ 1) ^ 4 / 8 + (∑ i, y i ^ 1) ^ 2 * (∑ i, y i ^ 2) / 4
        - (∑ i, y i ^ 2) ^ 2 / 8 - (∑ i, y i ^ 4) / 4) * alternant y (L k 0 0 0 0) ∧
    alternant y (L k 2 2 0 0) = ((∑ i, y i ^ 1) ^ 4 / 12 + (∑ i, y i ^ 2) ^ 2 / 4
        - (∑ i, y i ^ 1) * (∑ i, y i ^ 3) / 3) * alternant y (L k 0 0 0 0) ∧
    alternant y (L k 2 1 1 0) = ((∑ i, y i ^ 1) ^ 4 / 8 - (∑ i, y i ^ 1) ^ 2 * (∑ i, y i ^ 2) / 4
        - (∑ i, y i ^ 2) ^ 2 / 8 + (∑ i, y i ^ 4) / 4) * alternant y (L k 0 0 0 0) ∧
    alternant y (L k 1 1 1 1) = ((∑ i, y i ^ 1) ^ 4 / 24 - (∑ i, y i ^ 1) ^ 2 * (∑ i, y i ^ 2) / 4
        + (∑ i, y i ^ 2) ^ 2 / 8 + (∑ i, y i ^ 1) * (∑ i, y i ^ 3) / 3 - (∑ i, y i ^ 4) / 4)
        * alternant y (L k 0 0 0 0) := by
  -- the eleven equations
  have E1 := nsL y hy 0 0 0 0 1 (tail1 y 0 0 0); nsnorm E1
  have E2 := nsL y hy 1 0 0 0 1 (tail1 y 1 0 0); nsnorm E2
  have E3 := nsL y hy 0 0 0 0 2 (tail2 y); nsnorm E3
  have E4 := nsL y hy 2 0 0 0 1 (tail1 y 2 0 0); nsnorm E4
  have E5 := nsL y hy 1 1 0 0 1 (tail1 y 1 1 0); nsnorm E5
  have E6 := nsL y hy 0 0 0 0 3 (tail3 y); nsnorm E6
  have E7 := nsL y hy 3 0 0 0 1 (tail1 y 3 0 0); nsnorm E7
  have E8 := nsL y hy 2 1 0 0 1 (tail1 y 2 1 0); nsnorm E8
  have E9 := nsL y hy 1 1 1 0 1 (tail1 y 1 1 1); nsnorm E9
  have E10 := nsL y hy 0 0 0 0 4 (tail4 y); nsnorm E10
  have E11 := charformula22 y hy
  rw [lab4_eq, lab31_eq', lab22_eq, lab211_eq, lab1111_eq, ← L_zero] at E11
  -- sorting the heads
  have S0200 := alt_sw01 y 0 1 0 0
  have S0300 := alt_sw01 y 0 2 0 0
  have S0400 := alt_sw01 y 0 3 0 0
  have S0030 := alt_sw12 y 0 0 2 0
  have S0210 := alt_sw01 y 0 1 1 0
  have S0040 := alt_sw12 y 0 0 3 0
  have S0310 := alt_sw01 y 0 2 1 0
  have S0004 := alt_sw23 y 0 0 0 3
  have S0031 := alt_sw12 y 0 0 2 1
  have S0211 := alt_sw01 y 0 1 1 1
  simp only [Nat.reduceAdd] at S0200 S0300 S0400 S0030 S0210 S0040 S0310 S0004 S0031 S0211
  set P1 := ∑ i, y i ^ 1
  set P2 := ∑ i, y i ^ 2
  set P3 := ∑ i, y i ^ 3
  set P4 := ∑ i, y i ^ 4
  set aδ := alternant y (L k 0 0 0 0)
  rw [S0200] at E3
  rw [S0300, S0030, S0210] at E6
  rw [S0400, S0040, S0310, S0004, S0031, S0211] at E10
  -- degree by degree
  have h1 : alternant y (L k 1 0 0 0) = P1 * aδ := by linear_combination -E1
  have h2 : alternant y (L k 2 0 0 0) = (P1 ^ 2 + P2) / 2 * aδ := by
    linear_combination (-1/2 : ℝ) * E2 - 1/2 * E3 + 1/2 * P1 * h1
  have h11 : alternant y (L k 1 1 0 0) = (P1 ^ 2 - P2) / 2 * aδ := by
    linear_combination (-1/2 : ℝ) * E2 + 1/2 * E3 + 1/2 * P1 * h1
  have h3 : alternant y (L k 3 0 0 0) = (P1 ^ 3 / 6 + P1 * P2 / 2 + P3 / 3) * aδ := by
    linear_combination (-2/3 : ℝ) * E4 + 1/3 * E5 - 1/3 * E6 + 2/3 * P1 * h2 - 1/3 * P1 * h11
  have h21 : alternant y (L k 2 1 0 0) = (P1 ^ 3 / 3 - P3 / 3) * aδ := by
    linear_combination (-1/3 : ℝ) * E4 - 1/3 * E5 + 1/3 * E6 + 1/3 * P1 * h2 + 1/3 * P1 * h11
  have h111 : alternant y (L k 1 1 1 0) = (P1 ^ 3 / 6 - P1 * P2 / 2 + P3 / 3) * aδ := by
    linear_combination (1/3 : ℝ) * E4 - 2/3 * E5 - 1/3 * E6 - 1/3 * P1 * h2 + 2/3 * P1 * h11
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-5/8 : ℝ) * E7 + 1/4 * E8 - 1/8 * E9 - 1/4 * E10 - 1/8 * E11
      + 5/8 * P1 * h3 - 1/4 * P1 * h21 + 1/8 * P1 * h111
  · linear_combination (-3/8 : ℝ) * E7 - 1/4 * E8 + 1/8 * E9 + 1/4 * E10 + 1/8 * E11
      + 3/8 * P1 * h3 + 1/4 * P1 * h21 - 1/8 * P1 * h111
  · linear_combination (1/4 : ℝ) * E7 - 1/2 * E8 + 1/4 * E9 - 1/4 * E11
      - 1/4 * P1 * h3 + 1/2 * P1 * h21 - 1/4 * P1 * h111
  · linear_combination (1/8 : ℝ) * E7 - 1/4 * E8 - 3/8 * E9 - 1/4 * E10 + 1/8 * E11
      - 1/8 * P1 * h3 + 1/4 * P1 * h21 + 3/8 * P1 * h111
  · linear_combination (-1/8 : ℝ) * E7 + 1/4 * E8 - 5/8 * E9 + 1/4 * E10 - 1/8 * E11
      + 1/8 * P1 * h3 - 1/4 * P1 * h21 + 5/8 * P1 * h111

end Solve

/-! ## `ψ_{δ+μ} = s_μ / n_μ` -/

theorem psi_of {α y : Fin (k + 4) → ℝ} {n s : ℝ} (hα : vand α / vand (staircase (k + 4)) = n)
    (hn : n ≠ 0) (h : alternant y α = s * alternant y (staircase (k + 4)))
    (hδ : alternant y (staircase (k + 4)) ≠ 0) : alternantPsi α y = s / n := by
  unfold alternantPsi
  rw [h, ← inv_div, hα]
  field_simp

/-- `P_n(1 + c)` for `n ≤ 4`, `Σ c = 0` -/
theorem sum_one_add_pow (c : Fin (k + 4) → ℝ) (hc0 : ∑ i, c i = 0) :
    ∑ i, (1 + c i) ^ 1 = (k : ℝ) + 4 ∧
    ∑ i, (1 + c i) ^ 2 = (k : ℝ) + 4 + p c 2 ∧
    ∑ i, (1 + c i) ^ 3 = (k : ℝ) + 4 + 3 * p c 2 + p c 3 ∧
    ∑ i, (1 + c i) ^ 4 = (k : ℝ) + 4 + 6 * p c 2 + 4 * p c 3 + p c 4 := by
  have e1 : ∀ i, (1 + c i) ^ 1 = 1 + c i := fun i => by ring
  have e2 : ∀ i, (1 + c i) ^ 2 = 1 + 2 * c i + c i ^ 2 := fun i => by ring
  have e3 : ∀ i, (1 + c i) ^ 3 = 1 + 3 * c i + 3 * c i ^ 2 + c i ^ 3 := fun i => by ring
  have e4 : ∀ i, (1 + c i) ^ 4 = 1 + 4 * c i + 6 * c i ^ 2 + 4 * c i ^ 3 + c i ^ 4 :=
    fun i => by ring
  simp only [e1, e2, e3, e4, sum_add_distrib, ← mul_sum, hc0, p, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end Zeta4Proof

open Zeta4Proof in
/-- **AX5.**  `ψ_{δ+μ}(1+c)` for `μ ⊢ 4` in terms of `p₂, p₃, p₄` of `c`, `d ≥ 4`. -/
theorem zeta4Facts (d : ℕ) : Zeta4Facts d := by
  refine ⟨fun c hd hc hn hc0 => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  set y : Fin (k + 4) → ℝ := fun i => 1 + c i with hy_def
  have hy : ∀ i, 0 < y i := by
    intro i
    have h1 := abs_le_eps c i
    have h2 : ε c < 1 := hn
    have h3 := neg_abs_le (c i)
    simp only [y]; linarith
  have hinj : Function.Injective y := fun i j h => hc (by simpa [y] using h)
  have hδ := Rqc.Spectral.alternant_staircase_ne_zero hinj
  obtain ⟨h4, h31, h22, h211, h1111⟩ := alt_schur y hy
  obtain ⟨e1, e2, e3, e4⟩ := sum_one_add_pow c hc0
  simp only [y] at h4 h31 h22 h211 h1111
  simp only [e1, e2, e3, e4, L_zero] at h4 h31 h22 h211 h1111
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have d0 : (k : ℝ) + 4 ≠ 0 := by positivity
  have d1 : (k : ℝ) + 4 + 1 ≠ 0 := by positivity
  have d2 : (k : ℝ) + 4 + 2 ≠ 0 := by positivity
  have d3 : (k : ℝ) + 4 + 3 ≠ 0 := by positivity
  have m1 : (k : ℝ) + 4 - 1 ≠ 0 := ne_of_gt (by linarith)
  have m2 : (k : ℝ) + 4 - 2 ≠ 0 := ne_of_gt (by linarith)
  have m3 : (k : ℝ) + 4 - 3 ≠ 0 := ne_of_gt (by linarith)
  have sq : ((k : ℝ) + 4) ^ 2 - 1 ≠ 0 := ne_of_gt (by nlinarith)
  have hn := nμ_closed_forms (k := k)
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Rqc.Spectral.partLabel_four, psi_of hn.1 (by rw [← hn.1]; exact n4_pos.ne')
      (by rw [lab4_eq]; exact h4) hδ]
    generalize (k : ℝ) + 4 = D at d0 d1 d2 d3 m1 m2 m3 sq ⊢
    field_simp
    ring
  · rw [Rqc.Spectral.partLabel_three_one, psi_of hn.2.1 (by rw [← hn.2.1]; exact n31_pos.ne')
      (by rw [lab31_eq']; exact h31) hδ]
    generalize (k : ℝ) + 4 = D at d0 d1 d2 d3 m1 m2 m3 sq ⊢
    field_simp
    ring
  · rw [Rqc.Spectral.partLabel_two_two, psi_of hn.2.2.1 (by rw [← hn.2.2.1]; exact n22_pos.ne')
      (by rw [lab22_eq]; exact h22) hδ]
    generalize (k : ℝ) + 4 = D at d0 d1 d2 d3 m1 m2 m3 sq ⊢
    field_simp
    ring
  · rw [Rqc.Spectral.partLabel_two_one_one,
      psi_of hn.2.2.2.1 (by rw [← hn.2.2.2.1]; exact n211_pos.ne') (by rw [lab211_eq]; exact h211) hδ]
    generalize (k : ℝ) + 4 = D at d0 d1 d2 d3 m1 m2 m3 sq ⊢
    field_simp
    ring
  · rw [Rqc.Spectral.partLabel_one_one_one_one,
      psi_of hn.2.2.2.2 (by rw [← hn.2.2.2.2]; exact n1111_pos.ne') (by rw [lab1111_eq]; exact h1111) hδ]
    generalize (k : ℝ) + 4 = D at d0 d1 d2 d3 m1 m2 m3 sq ⊢
    field_simp
    ring

end CChannel

#print axioms CChannel.zeta4Facts

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Mixtures of finitely many vectors below a bound

A finite form of the minimax theorem, proved by the separation of a compact convex set from a closed convex set
(`geometric_hahn_banach_compact_closed`). Given finitely many vectors `χ i : κ → ℝ` and a bound `b : κ → ℝ`, if
every nonnegative test vector `y` is beaten by some `χ i` (`⟪y, χ i⟫ ≤ ⟪y, b⟫`), then some convex combination of
the `χ i` lies below `b` in every coordinate.

## Main results

* `Rqc.exists_simplex_le_of_forall_exists`: the statement above.
-/

namespace Rqc

open Finset

/-- If for every `y ≥ 0` some `χ i` satisfies `Σ_k y_k χ_i(k) ≤ Σ_k y_k b_k`, then a probability vector `π` has
`Σ_i π_i χ_i(k) ≤ b_k` for every `k`. -/
theorem exists_simplex_le_of_forall_exists {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (χ : ι → κ → ℝ) (b : κ → ℝ)
    (h : ∀ y : κ → ℝ, (∀ k, 0 ≤ y k) → ∃ i, ∑ k, y k * χ i k ≤ ∑ k, y k * b k) :
    ∃ π : ι → ℝ, (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ ∀ k, ∑ i, π i * χ i k ≤ b k := by
  classical
  by_contra hne
  push Not at hne
  set S : Set (ι → ℝ) := {π | (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1}
  have hSc : IsCompact S := by
    refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · have : S = (⋂ i, {π : ι → ℝ | 0 ≤ π i}) ∩ {π | ∑ i, π i = 1} := by ext π; simp [S]
      rw [this]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    · rintro π ⟨h0, h1⟩
      refine ⟨fun i => h0 i, fun i => ?_⟩
      rw [Pi.one_apply, ← h1]
      exact single_le_sum (fun j _ => h0 j) (mem_univ i)
  have hSv : Convex ℝ S := by
    rintro x ⟨hx0, hx1⟩ z ⟨hz0, hz1⟩ a c ha hc hac
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hc (hz0 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx1, hz1]
      linarith
  let L : (ι → ℝ) → κ → ℝ := fun π k => ∑ i, π i * χ i k
  have hL : IsLinearMap ℝ L :=
    ⟨fun x y => by ext k; simp [L, add_mul, sum_add_distrib],
     fun a x => by ext k; simp [L, mul_sum, mul_assoc]⟩
  have hLc : Continuous L :=
    continuous_pi fun k => continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  set K := L '' S
  set t : Set (κ → ℝ) := {x | ∀ k, x k ≤ b k}
  have hKc : IsCompact K := hSc.image hLc
  have hKv : Convex ℝ K := hSv.is_linear_image hL
  have htv : Convex ℝ t := by
    intro x hx z hz a c ha hc hac k
    have h1 := hx k
    have h2 := hz k
    have h3 : a * b k + c * b k = b k := by rw [← add_mul, hac, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hc]
  have htc : IsClosed t := by
    have : t = ⋂ k, {x : κ → ℝ | x k ≤ b k} := by ext x; simp [t]
    rw [this]
    exact isClosed_iInter fun k => isClosed_le (continuous_apply k) continuous_const
  have hdis : Disjoint K t := by
    rw [Set.disjoint_left]
    rintro x ⟨π, ⟨hπ0, hπ1⟩, rfl⟩ hx
    obtain ⟨k, hk⟩ := hne π hπ0 hπ1
    exact absurd (hx k) (not_le.mpr hk)
  obtain ⟨f, u, v, hfK, huv, hft⟩ := geometric_hahn_banach_compact_closed hKv hKc htv htc hdis
  set δ : κ → κ → ℝ := fun k j => if k = j then 1 else 0
  set y : κ → ℝ := fun k => -f (δ k)
  have hlin : ∀ x : κ → ℝ, f x = -∑ k, y k * x k := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ x]
    simp [y, δ, map_sum, map_smul, mul_comm]
  have hbt : b ∈ t := fun k => le_rfl
  have hy : ∀ k, 0 ≤ y k := by
    intro k
    by_contra hk
    push Not at hk
    have hv : v < f b := hft b hbt
    have hmem : b - ((f b - v) / f (δ k)) • δ k ∈ t := by
      intro j
      have hd : 0 ≤ δ k j := by simp only [δ]; split_ifs <;> norm_num
      have hq : 0 ≤ (f b - v) / f (δ k) := div_nonneg (by linarith) (by simp only [y] at hk; linarith)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    have := hft _ hmem
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (by simp only [y] at hk; linarith)] at this
    linarith
  obtain ⟨i, hi⟩ := h y hy
  have hχK : χ i ∈ K := by
    refine ⟨Pi.single i 1, ⟨fun j => ?_, by simp⟩, ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · ext k
      simp [L, Pi.single_apply, ite_mul]
  have h1 := hfK _ hχK
  have h2 := hft b hbt
  rw [hlin] at h1 h2
  linarith

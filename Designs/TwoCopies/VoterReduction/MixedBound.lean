import Designs.Model.TwoQueries.Statement

/-!
# Strong designs, mixed types: the total variation estimate

* `abs_sum_mul_le`: `|∑ δ a| ≤ p · tv` when `∑ δ = 0` and `0 ≤ a ≤ p`;
* `bound_core`: `|∑_{s,s'} (K₁ − K₂)(s,s') a(s,s')| ≤ T` when the rows of `K₁, K₂` sum to `1`, agree at one
  index `z`, `0 ≤ a(s,s') ≤ p_s`, `∑ p_s ≤ 1` and `tv(K₁(s,·), K₂(s,·)) ≤ T` for `s ≠ z`;
* `sum_pos_eq_tv`: `∑_{ν < μ} (μ − ν) = tv(μ, ν)` when `∑ μ = ∑ ν`.
-/

open Finset

noncomputable section

namespace StrongDesign

theorem tv_nonneg {β : Type*} [Fintype β] (μ ν : β → ℝ) : 0 ≤ tv μ ν := by
  unfold tv
  positivity

theorem abs_sum_mul_le {β : Type*} [Fintype β] (δ a : β → ℝ) (p : ℝ) (h0 : ∑ b, δ b = 0)
    (ha0 : ∀ b, 0 ≤ a b) (hap : ∀ b, a b ≤ p) :
    |∑ b, δ b * a b| ≤ p * ((1 / 2) * ∑ b, |δ b|) := by
  have e : ∑ b, δ b * a b = ∑ b, δ b * (a b - p / 2) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h0, zero_mul, sub_zero]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ b, |δ b * (a b - p / 2)| ≤ |δ b| * (p / 2) := by
    intro b
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [ha0 b, hap b]
  refine (Finset.sum_le_sum fun b _ => this b).trans ?_
  rw [← Finset.sum_mul]
  linarith

theorem bound_core {σ : Type*} [Fintype σ] (z : σ) (K₁ K₂ a : σ → σ → ℝ) (p : σ → ℝ)
    (hz : ∀ s', K₁ z s' = K₂ z s') (h1 : ∀ s, ∑ s', K₁ s s' = 1) (h2 : ∀ s, ∑ s', K₂ s s' = 1)
    (ha0 : ∀ s s', 0 ≤ a s s') (hap : ∀ s s', a s s' ≤ p s) (hp1 : ∑ s, p s ≤ 1) (T : ℝ) (hT0 : 0 ≤ T)
    (hT : ∀ s, s ≠ z → tv (K₁ s) (K₂ s) ≤ T) :
    |∑ s, ∑ s', (K₁ s s' - K₂ s s') * a s s'| ≤ T := by
  have hp0 : ∀ s, 0 ≤ p s := fun s => by
    have : Nonempty σ := ⟨z⟩
    exact (ha0 s z).trans (hap s z)
  have hs : ∀ s, |∑ s', (K₁ s s' - K₂ s s') * a s s'| ≤ p s * T := by
    intro s
    by_cases hsz : s = z
    · subst hsz
      simp only [hz, sub_self, zero_mul, Finset.sum_const_zero, abs_zero]
      exact mul_nonneg (hp0 _) hT0
    · refine (abs_sum_mul_le (fun s' => K₁ s s' - K₂ s s') (a s) (p s) ?_ (ha0 s) (hap s)).trans ?_
      · simp [Finset.sum_sub_distrib, h1, h2]
      · exact mul_le_mul_of_nonneg_left (hT s hsz) (hp0 s)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun s _ => hs s).trans ?_
  rw [← Finset.sum_mul]
  nlinarith

theorem sum_pos_eq_tv {β : Type*} [Fintype β] [DecidableEq β] (μ ν : β → ℝ) (h : ∑ b, μ b = ∑ b, ν b) :
    ∑ b ∈ Finset.univ.filter (fun b => ν b < μ b), (μ b - ν b) = tv μ ν := by
  unfold tv
  have h0 : ∑ b, (μ b - ν b) = 0 := by rw [Finset.sum_sub_distrib, h, sub_self]
  set A := Finset.univ.filter (fun b => ν b < μ b) with hA
  have hAc : ∑ b ∈ Aᶜ, (μ b - ν b) = - ∑ b ∈ A, (μ b - ν b) := by
    have := Finset.sum_add_sum_compl A (fun b => μ b - ν b)
    linarith
  have e1 : ∑ b, |μ b - ν b| = ∑ b ∈ A, |μ b - ν b| + ∑ b ∈ Aᶜ, |μ b - ν b| :=
    (Finset.sum_add_sum_compl A _).symm
  have e2 : ∑ b ∈ A, |μ b - ν b| = ∑ b ∈ A, (μ b - ν b) :=
    Finset.sum_congr rfl fun b hb => abs_of_pos (sub_pos.mpr (Finset.mem_filter.mp hb).2)
  have e3 : ∑ b ∈ Aᶜ, |μ b - ν b| = ∑ b ∈ Aᶜ, (-(μ b - ν b)) :=
    Finset.sum_congr rfl fun b hb => by
      have : ¬ ν b < μ b := by simpa [hA] using hb
      exact abs_of_nonpos (by linarith [not_lt.mp this])
  rw [e1, e2, e3, Finset.sum_neg_distrib, hAc]
  linarith

end StrongDesign

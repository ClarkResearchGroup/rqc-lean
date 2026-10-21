import PcgLean.Basic

/-!
# Scalar facts shared by the files of `PcgLean`

* `klb` (the Bernoulli relative entropy of `PcgLean/Basic.lean`) is the core `Rqc.klBern`
  (`klb_eq_klBern`, by `rfl`), so `klb_nonneg` is `Rqc.klBern_nonneg`; the pointwise Gibbs
  inequality and the `x log (x/y)` identities used throughout are `Rqc.sub_le_mul_log_sub_log`,
  `Rqc.mul_log_div_eq`, `Rqc.mul_log_div_sub` (`RqcLean/Analysis/KL.lean`);
* the parameters `xs q`, `beta q`, `rr q` lie in `(0,1)` for `q ≥ 2` (`xs_mem_Ioo`, `beta_mem_Ioo`,
  `rr_mem_Ioo`), and satisfy `xs² = (1-β) r`, `(1-xs)² = (1-β)(1-r)`, `xs (1-xs) = β/2`.
-/

open Real Set

noncomputable section

namespace PCG

/-! ## `klb` as the core Bernoulli relative entropy -/

theorem klb_eq_klBern (s t : ℝ) : klb s t = Rqc.klBern s t := rfl

/-- `klb` is nonnegative whenever the reference point `t` is interior. -/
lemma klb_nonneg {y t : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ klb y t :=
  Rqc.klBern_nonneg hy ht

/-! ## The parameters `xs`, `beta`, `rr` -/

lemma xs_mem_Ioo {q : ℝ} (hq : 2 ≤ q) : xs q ∈ Ioo (0:ℝ) 1 := by
  unfold xs
  constructor
  · apply div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

lemma beta_mem_Ioo {q : ℝ} (hq : 2 ≤ q) : beta q ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hx0, hx1⟩ := xs_mem_Ioo hq
  unfold beta
  constructor
  · have : 0 < 1 - xs q := by linarith
    positivity
  · nlinarith [sq_nonneg (xs q - 1/2)]

lemma rr_mem_Ioo {q : ℝ} (hq : 2 ≤ q) : rr q ∈ Ioo (0:ℝ) 1 := by
  unfold rr
  have hq2 : (0:ℝ) < q ^ 2 + 1 := by positivity
  constructor
  · rw [sub_pos, div_lt_iff₀ hq2]; nlinarith [sq_nonneg (q - 1)]
  · have : q / (q ^ 2 + 1) > 0 := by positivity
    linarith

lemma xs_pos {q : ℝ} (hq : 2 ≤ q) : 0 < xs q := (xs_mem_Ioo hq).1

lemma xs_lt_one {q : ℝ} (hq : 2 ≤ q) : xs q < 1 := (xs_mem_Ioo hq).2

lemma beta_pos {q : ℝ} (hq : 2 ≤ q) : 0 < beta q := (beta_mem_Ioo hq).1

lemma beta_lt_one {q : ℝ} (hq : 2 ≤ q) : beta q < 1 := (beta_mem_Ioo hq).2

lemma xs_sq_eq {q : ℝ} (hq : 2 ≤ q) : (xs q) ^ 2 = (1 - beta q) * rr q := by
  have hq0 : q ≠ 0 := by intro h; rw [h] at hq; linarith
  have hq2 : q ^ 2 + 1 ≠ 0 := by positivity
  simp only [xs, beta, rr]
  field_simp
  ring

lemma one_sub_xs_sq_eq {q : ℝ} (hq : 2 ≤ q) : (1 - xs q) ^ 2 = (1 - beta q) * (1 - rr q) := by
  have hq0 : q ≠ 0 := by intro h; rw [h] at hq; linarith
  have hq2 : q ^ 2 + 1 ≠ 0 := by positivity
  simp only [xs, beta, rr]
  field_simp
  ring

lemma xs_mul_one_sub_eq {q : ℝ} (_hq : 2 ≤ q) : xs q * (1 - xs q) = beta q / 2 := by
  simp only [beta]
  ring

end PCG

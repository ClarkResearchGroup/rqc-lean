import Designs.TwoCopies.ConflictCounts.MatchingConflicts
import Misc.Designs.StrongDesign.Coins
import Misc.Designs.StrongDesign.DepthStatement
import Misc.Designs.StrongDesign.Theorem3a
import Misc.Designs.StrongDesign.Theorem3bRun

/-!
# Tail bounds for the conflict walk (Step 1 of note §4)

Note `Designs/TwoCopies/note/depth_proofs.md`, Section 4. The coins `ξ` are independent with `Pr[ξ_i = 1] = p`; the
event `Good θ b M ξ` says that every partial sum `Sum(m', m) = x_{m'} + ⋯ + x_{m−1}` with `m' ≤ m ≤ M` is at least
`θ (m − m') − b`. Its complement is bounded by the union bound and the exponential Markov inequality
`1[Sum < c] ≤ exp(λ (c − Sum))`.

## Main results (namespace `StrongDesign.Thm3b`)

* `sum_wt_exp_csum`: `E[exp(λ (c − Sum(a, a + k)))] = e^{λ c} (p e^{−λ} + (1 − p) e^{λ})^k`.
* `one_le_of_not_good`: off `Good`, a sum over the pairs `(a, k) ∈ [0, M)²` of Markov majorants is at least `1`.
* `rate3b_le`: `e^{0.09} (p e^{−0.3} + (1 − p) e^{0.3}) ≤ 0.95` (Hoeffding step with `λ = 0.3`, slope `0.3`).
* `coefEta_le`, `q_mul_eta_pow_seven_le`: `η ≤ 4/5` and `q η^7 ≤ 0.42`; `sum_pow_div_seven_le`:
  `∑_{k < 7J} q^{⌊k/7⌋} η^{k+1} ≤ 7` (Step 1').
-/

open Finset StrongDesign.Coins

noncomputable section

namespace StrongDesign.Thm3b

/-! ## Expectations of products -/

theorem sum_wt_prod (q N : ℕ) (h : Fin N → Bool → ℝ) :
    ∑ ω : Fin N → Bool, wt q ω * ∏ i, h i (ω i) =
      ∏ i, (coefP q * h i true + (1 - coefP q) * h i false) := by
  calc ∑ ω : Fin N → Bool, wt q ω * ∏ i, h i (ω i)
      = ∑ ω : Fin N → Bool, ∏ i, ((if ω i then coefP q else 1 - coefP q) * h i (ω i)) := by
        unfold wt
        simp_rw [Finset.prod_mul_distrib]
    _ = ∏ i, ∑ β : Bool, ((if β then coefP q else 1 - coefP q) * h i β) :=
        (Fintype.prod_sum (fun i (β : Bool) => (if β then coefP q else 1 - coefP q) * h i β)).symm
    _ = _ := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fintype.sum_bool]; simp

theorem prod_fin_ite (N a k : ℕ) (hk : a + k ≤ N) (F : ℕ → ℝ) :
    ∏ i : Fin N, (if (i : ℕ) ∈ Ico a (a + k) then F i else 1) = ∏ i ∈ Ico a (a + k), F i := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if j ∈ Ico a (a + k) then F j else 1), Finset.prod_ite_mem,
    Finset.inter_eq_right.2]
  intro i hi
  rw [Finset.mem_Ico] at hi
  rw [Finset.mem_range]; omega

/-- The moment generating function of a window of the conflict walk. -/
theorem sum_wt_exp_csum (q N a k : ℕ) (hk : a + k ≤ N) (l c : ℝ) :
    ∑ ω : Fin N → Bool, wt q ω * Real.exp (l * (c - csum (extC ω) a (a + k))) =
      Real.exp (l * c) * (coefP q * Real.exp (-l) + (1 - coefP q) * Real.exp l) ^ k := by
  have hsplit : ∀ ω : Fin N → Bool, Real.exp (l * (c - csum (extC ω) a (a + k))) =
      Real.exp (l * c) * ∏ i : Fin N,
        (if (i : ℕ) ∈ Ico a (a + k) then Real.exp (-l * (xv (ω i) : ℝ)) else 1) := by
    intro ω
    have h1 : ∀ i : Fin N, (if (i : ℕ) ∈ Ico a (a + k) then Real.exp (-l * (xv (ω i) : ℝ)) else 1) =
        (fun j : ℕ => if j ∈ Ico a (a + k) then Real.exp (-l * (xv (extC ω j) : ℝ)) else 1) i := by
      intro i
      simp only [extC, i.isLt, dite_true]
    rw [Finset.prod_congr rfl fun i _ => h1 i,
      prod_fin_ite N a k hk (fun j => Real.exp (-l * (xv (extC ω j) : ℝ))), ← Real.exp_sum, ← Real.exp_add]
    congr 1
    simp only [csum]
    push_cast
    rw [← Finset.mul_sum]; ring
  simp_rw [hsplit, mul_left_comm _ (Real.exp (l * c)), ← Finset.mul_sum]
  rw [sum_wt_prod q N (fun i β => if (i : ℕ) ∈ Ico a (a + k) then Real.exp (-l * (xv β : ℝ)) else 1)]
  congr 1
  have h2 : ∀ i : Fin N, (coefP q * (if (i : ℕ) ∈ Ico a (a + k) then Real.exp (-l * (xv true : ℝ)) else 1) +
      (1 - coefP q) * (if (i : ℕ) ∈ Ico a (a + k) then Real.exp (-l * (xv false : ℝ)) else 1)) =
      (fun _ : ℕ => if (i : ℕ) ∈ Ico a (a + k) then
        (coefP q * Real.exp (-l) + (1 - coefP q) * Real.exp l) else 1) i := by
    intro i
    split_ifs
    · simp [xv]
    · ring
  rw [Finset.prod_congr rfl fun i _ => h2 i]
  rw [prod_fin_ite N a k hk (fun _ => coefP q * Real.exp (-l) + (1 - coefP q) * Real.exp l),
    Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]

/-! ## The event `Good` -/

/-- `Good`: every partial sum `Sum(m', m)` with `m' ≤ m ≤ M` is at least `θ (m − m') − b`. -/
def Good (θ : ℝ) (b M : ℕ) (ξ : ℕ → Bool) : Prop :=
  ∀ m' m, m' ≤ m → m ≤ M → θ * ((m : ℝ) - m') - b ≤ csum ξ m' m

/-- Off `Good`, the sum of Markov majorants over the pairs `(a, k) ∈ [0, M)²` is at least `1`. -/
theorem one_le_of_not_good {θ : ℝ} {b M : ℕ} {G : ℕ → ℕ → (ℕ → Bool) → ℝ}
    (hG0 : ∀ a k ξ, 0 ≤ G a k ξ)
    (hG1 : ∀ a k ξ, (csum ξ a (a + k + 1) : ℝ) < θ * (k + 1) - b → 1 ≤ G a k ξ)
    {ξ : ℕ → Bool} (h : ¬ Good θ b M ξ) :
    1 ≤ ∑ a ∈ range M, ∑ k ∈ range M, G a k ξ := by
  unfold Good at h
  push Not at h
  obtain ⟨m', m, hle, hm, hlt⟩ := h
  rcases Nat.eq_or_lt_of_le hle with heq | hlt'
  · subst heq
    rw [csum_self] at hlt
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    simp at hlt; linarith
  obtain ⟨k, rfl⟩ : ∃ k, m = m' + k + 1 := ⟨m - m' - 1, by omega⟩
  have hG := hG1 m' k ξ (by push_cast at hlt ⊢; linarith)
  calc (1 : ℝ) ≤ G m' k ξ := hG
    _ ≤ ∑ k' ∈ range M, G m' k' ξ :=
        Finset.single_le_sum (f := fun k' => G m' k' ξ) (fun _ _ => hG0 _ _ _)
          (Finset.mem_range.2 (by omega))
    _ ≤ ∑ a ∈ range M, ∑ k ∈ range M, G a k ξ :=
        Finset.single_le_sum (f := fun a => ∑ k ∈ range M, G a k ξ)
          (fun _ _ => Finset.sum_nonneg fun _ _ => hG0 _ _ _) (Finset.mem_range.2 (by omega))

theorem geom_range_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (M : ℕ) : ∑ i ∈ range M, x ^ i ≤ 1 / (1 - x) := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := M) h0 h1
  rwa [← Finset.range_eq_Ico, pow_zero] at this

/-! ## Numbers for Theorem 3b -/

theorem one_sub_coefP_le (q : ℕ) (hq : 2 ≤ q) : 1 - coefP q ≤ 1 / 5 := by
  unfold coefP
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  rw [one_sub_div hpos.ne', div_le_div_iff₀ hpos (by norm_num)]
  nlinarith

theorem exp_neg_021_le : Real.exp (-0.21) ≤ 0.8117 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 0.21) (by norm_num)
  have h2 : Real.exp (-0.21) * Real.exp 0.21 = 1 := by rw [← Real.exp_add]; norm_num
  have h3 : 0 < Real.exp (-0.21) := Real.exp_pos _
  nlinarith

theorem exp_039_le : Real.exp 0.39 ≤ 1.4793 := by
  have h := Real.exp_bound' (x := 0.39) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- The Hoeffding rate with `λ = 0.3` and slope `0.3`: `e^{0.09} (p e^{−0.3} + (1 − p) e^{0.3}) ≤ 0.95`. -/
theorem rate3b_le (q : ℕ) (hq : 2 ≤ q) :
    Real.exp (0.3 * 0.3) * (coefP q * Real.exp (-0.3) + (1 - coefP q) * Real.exp 0.3) ≤ 0.95 := by
  have hu := one_sub_coefP_le q hq
  have hu0 := one_sub_coefP_nonneg q
  have e1 : Real.exp (0.3 * 0.3) * Real.exp (-0.3) = Real.exp (-0.21) := by rw [← Real.exp_add]; norm_num
  have e2 : Real.exp (0.3 * 0.3) * Real.exp 0.3 = Real.exp 0.39 := by rw [← Real.exp_add]; norm_num
  have hmono : Real.exp (-0.21) ≤ Real.exp 0.39 := Real.exp_le_exp.2 (by norm_num)
  have h1 := exp_neg_021_le
  have h2 := exp_039_le
  have : Real.exp (0.3 * 0.3) * (coefP q * Real.exp (-0.3) + (1 - coefP q) * Real.exp 0.3) =
      Real.exp (-0.21) + (1 - coefP q) * (Real.exp 0.39 - Real.exp (-0.21)) := by
    rw [mul_add, mul_left_comm, e1, mul_left_comm, e2]; ring
  rw [this]
  nlinarith

theorem rate3b_nonneg (q : ℕ) :
    0 ≤ Real.exp (0.3 * 0.3) * (coefP q * Real.exp (-0.3) + (1 - coefP q) * Real.exp 0.3) := by
  have := coefP_nonneg q
  have := one_sub_coefP_nonneg q
  positivity

/-! ## Numbers for Theorem 3b' -/

theorem coefEta_le (q : ℕ) (hq : 2 ≤ q) : coefEta q ≤ 4 / 5 := by
  unfold coefEta
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem q_mul_eta_sq_le (q : ℕ) (hq : 2 ≤ q) : (q : ℝ) * coefEta q ^ 2 ≤ 32 / 25 := by
  unfold coefEta
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : 0 ≤ (q : ℝ) - 2 := by linarith
  have h2 : 0 ≤ 32 * (q : ℝ) ^ 3 - 36 * (q : ℝ) ^ 2 - 8 * q - 16 := by nlinarith
  nlinarith [mul_nonneg h1 h2]

theorem q_mul_eta_pow_seven_le (q : ℕ) (hq : 2 ≤ q) : (q : ℝ) * coefEta q ^ 7 ≤ 0.42 := by
  have h1 := q_mul_eta_sq_le q hq
  have h2 := coefEta_le q hq
  have h0 := coefEta_nonneg q
  have h5 : coefEta q ^ 5 ≤ (4 / 5) ^ 5 := pow_le_pow_left₀ h0 h2 5
  have : (q : ℝ) * coefEta q ^ 7 = ((q : ℝ) * coefEta q ^ 2) * coefEta q ^ 5 := by ring
  rw [this]
  have hq0 : 0 ≤ (q : ℝ) * coefEta q ^ 2 := by positivity
  calc ((q : ℝ) * coefEta q ^ 2) * coefEta q ^ 5 ≤ (32 / 25) * (4 / 5) ^ 5 :=
        mul_le_mul h1 h5 (by positivity) (by norm_num)
    _ ≤ 0.42 := by norm_num

theorem sum_eta_pow_le (q : ℕ) (hq : 2 ≤ q) : ∑ r ∈ range 7, coefEta q ^ (r + 1) ≤ 4 := by
  have h2 := coefEta_le q hq
  have h0 := coefEta_nonneg q
  calc ∑ r ∈ range 7, coefEta q ^ (r + 1) ≤ ∑ r ∈ range 7, (4 / 5 : ℝ) ^ (r + 1) :=
        Finset.sum_le_sum fun r _ => pow_le_pow_left₀ h0 h2 _
    _ ≤ 4 := by norm_num [Finset.sum_range_succ]

/-- Step 1': `∑_{k < 7J} q^{⌊k/7⌋} η^{k+1} ≤ 7`. -/
theorem sum_pow_div_seven_le (q : ℕ) (hq : 2 ≤ q) (J : ℕ) :
    ∑ k ∈ range (7 * J), (q : ℝ) ^ (k / 7) * coefEta q ^ (k + 1) ≤ 7 := by
  set c := (q : ℝ) * coefEta q ^ 7 with hc
  have hc0 : 0 ≤ c := by have := coefEta_nonneg q; positivity
  have hc1 : c ≤ 0.42 := q_mul_eta_pow_seven_le q hq
  have hblock : ∀ J, ∑ k ∈ range (7 * J), (q : ℝ) ^ (k / 7) * coefEta q ^ (k + 1) =
      ∑ j ∈ range J, c ^ j * ∑ r ∈ range 7, coefEta q ^ (r + 1) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [show 7 * (J + 1) = 7 * J + 7 by ring, Finset.sum_range_add, ih,
        Finset.sum_range_succ (fun j => c ^ j * ∑ r ∈ range 7, coefEta q ^ (r + 1)) J]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr7 : r < 7 := Finset.mem_range.1 hr
      have hdiv : (7 * J + r) / 7 = J := by omega
      rw [hdiv, hc, mul_pow, ← pow_mul, show 7 * J + r + 1 = 7 * J + (r + 1) by ring, pow_add]
      ring
  rw [hblock, ← Finset.sum_mul]
  have hg := geom_range_le hc0 (by linarith) J
  have hs := sum_eta_pow_le q hq
  have hs0 : 0 ≤ ∑ r ∈ range 7, coefEta q ^ (r + 1) :=
    Finset.sum_nonneg fun r _ => pow_nonneg (coefEta_nonneg q) _
  have h3 : 1 / (1 - c) ≤ 1 / 0.58 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  calc (∑ j ∈ range J, c ^ j) * ∑ r ∈ range 7, coefEta q ^ (r + 1) ≤ (1 / 0.58) * 4 :=
        mul_le_mul (le_trans hg h3) hs hs0 (by norm_num)
    _ ≤ 7 := by norm_num

end StrongDesign.Thm3b

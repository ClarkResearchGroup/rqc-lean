import Designs.Weak.Relative.HigherMoments.Merging.Iterate

/-!
# Relative-error `k`-designs: recursion in the number of copies

This file proves the start bound for the iteration in `Merging/Iterate.lean`, for families of functions of partitions
that are indexed by the number `d ≤ k` of copies.

## Main results

* `CopyFamily`: the hypotheses. Each function improves exponential bounds at every step (`StepGain`), and removing one
  of `d + 1` copies costs a factor `(d+1)²` per block.
* `RateDecay`: a sequence `G i` of real numbers that shrinks by the factor `1 − r l γ` per step, where `l` has the
  largest rate among the scales that may be used at the value `G i`. `RateDecay.le_end` bounds the time until it is at
  most `c`.
* `CopyFamily.le_decay`: such a sequence bounds the logarithms of all functions of the family, up to a delay of `S`
  steps per copy.
* `CopyFamily.exists_start`: after `3500000000 (k L / r 0 + L (J + 1) X)` steps, `L = log (2 k)`, all functions of the
  family are at most `exp (16 L + Φ(P) / 200000)`.
* **`CopyFamily.singlesP_le`**: after `4000000000 (k L / r 0 + L (J + 1) X + log (1 / ε) / r 0)` steps they are at most
  `1 + ε` at the partition into single sites.

## Proof idea

Without any step, removing all copies one after the other gives the bound `exp (2 L d m)` for `d` copies and a
partition with `m` nonempty blocks, so `G 0 = 2 L n k` bounds all exponents. Suppose that after `S d + i` steps the
functions with `d` copies are at most `exp (G i + Φ(P) / 200000)`. If `G i ≤ 8 L m`, then the partition has so many
blocks that the gain of one step lowers the exponent by `G i − G (i + 1)`. If `G i > 8 L m`, then one copy is removed
at the cost `2 L m ≤ G i / 4 ≤ G (i + 1) / 2`. For `d − 1` copies the same number of steps is
`S (d − 1) + (i + 1 + S)`, so the bound for `d − 1` copies has the exponent `G (i + 1 + S)`, and this is at most
`G (i + 1) / 2` if `S` steps at the rate `r 0` halve the sequence `G`. This is an induction on `d` and, for fixed `d`,
on `i`.

The scale `l` may be used if `16 L R l ≤ G i`, because then `G i ≤ 8 L m` implies `m ≥ 2 R l`. About `log k` halving
times at the rate `r 0` bring `G` from `2 L n k` to `2 L n`. After that, `X / γ` steps bring `G` from `16 L R (l + 1)`
to `16 L R l`, for `l = J, …, 0`, and `R 0 = 1`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Sequences that shrink at the largest possible rate -/

/-- A sequence with `G (i + 1) = (1 − r l γ) G i`, where the scale `l ≤ J` has the largest rate among those with
`c R l ≤ G i`. The scale `0` may always be used. -/
structure RateDecay (J : ℕ) (R : ℕ → ℕ) (r : ℕ → ℝ) (c γ : ℝ) (G : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ G 0
  step : ∀ i, ∃ l, l ≤ J ∧ (l = 0 ∨ c * R l ≤ G i) ∧ (∀ l' ≤ J, c * R l' ≤ G i → r l' ≤ r l) ∧
    G (i + 1) = (1 - r l * γ) * G i

/-- There is such a sequence for every start value. -/
theorem exists_rateDecay (J : ℕ) (R : ℕ → ℕ) (r : ℕ → ℝ) (c γ : ℝ) {G₀ : ℝ} (hG₀ : 0 ≤ G₀) :
    ∃ G : ℕ → ℝ, G 0 = G₀ ∧ RateDecay J R r c γ G := by
  have h : ∀ g : ℝ, ∃ l, l ≤ J ∧ (l = 0 ∨ c * R l ≤ g) ∧ ∀ l' ≤ J, c * R l' ≤ g → r l' ≤ r l := by
    intro g
    obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image
      ((Finset.range (J + 1)).filter fun l => l = 0 ∨ c * R l ≤ g) r
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos J), Or.inl rfl⟩⟩
    obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
    exact ⟨l, Nat.le_of_lt_succ (Finset.mem_range.1 hl1), hl2, fun l' hl' hg =>
      hmax l' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hl'), Or.inr hg⟩)⟩
  choose σ hσ₁ hσ₂ hσ₃ using h
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ g, f g = (1 - r (σ g) * γ) * g := ⟨fun g => (1 - r (σ g) * γ) * g, fun _ => rfl⟩
  refine ⟨fun i => f^[i] G₀, rfl, ⟨hG₀, fun i => ?_⟩⟩
  exact ⟨σ (f^[i] G₀), hσ₁ _, hσ₂ _, hσ₃ _, (Function.iterate_succ_apply' f i G₀).trans (hf _)⟩

section RateDecay

variable {n J : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X c γ : ℝ} {G : ℕ → ℝ}

/-- One step shrinks the sequence at least by the factor `1 − r 0 γ` and at most by the factor `1 / 2`. -/
theorem RateDecay.bounds (hG : RateDecay J R r c γ G) (hR : RateScales n J R r X) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    ∀ i, 0 ≤ G i ∧ G i / 2 ≤ G (i + 1) ∧ G (i + 1) ≤ (1 - r 0 * γ) * G i := by
  have hs : ∀ i, 0 ≤ G i → G i / 2 ≤ G (i + 1) ∧ G (i + 1) ≤ (1 - r 0 * γ) * G i := by
    intro i hi
    obtain ⟨l, hl, -, -, e⟩ := hG.step i
    have h1 : r l * γ ≤ 1 / 2 := (mul_le_of_le_one_left hγ.le (hR.rate_le l hl)).trans hγ1
    have h2 : r 0 * γ ≤ r l * γ := mul_le_mul_of_nonneg_right (hR.rate_ge l hl) hγ.le
    have h3 := mul_le_mul_of_nonneg_right h1 hi
    have h4 := mul_le_mul_of_nonneg_right h2 hi
    exact ⟨by linarith only [h3, e], by linarith only [h4, e]⟩
  have h0 : ∀ i, 0 ≤ G i := by
    intro i
    induction i with
    | zero => exact hG.nonneg
    | succ i ih => linarith only [ih, (hs i ih).1]
  exact fun i => ⟨h0 i, hs i (h0 i)⟩

/-- The sequence decreases. -/
theorem RateDecay.antitone (hG : RateDecay J R r c γ G) (hR : RateScales n J R r X) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    Antitone G := by
  refine antitone_nat_of_succ_le fun i => ?_
  obtain ⟨h1, -, h2⟩ := hG.bounds hR hγ hγ1 i
  have h3 := mul_nonneg (mul_pos (hR.rate_pos 0 (Nat.zero_le _)) hγ).le h1
  linarith only [h2, h3]

/-- `m` steps shrink the sequence at least by the factor `(1 − r 0 γ) ^ m`. -/
theorem RateDecay.le_pow (hG : RateDecay J R r c γ G) (hR : RateScales n J R r X) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (i m : ℕ) : G (i + m) ≤ (1 - r 0 * γ) ^ m * G i := by
  have h1 : r 0 * γ ≤ 1 := by
    linarith only [mul_le_of_le_one_left hγ.le (hR.rate_le 0 (Nat.zero_le _)), hγ1]
  induction m with
  | zero => exact le_of_eq (by rw [add_zero, pow_zero, one_mul])
  | succ m ih =>
    calc G (i + (m + 1)) = G (i + m + 1) := congrArg G (Nat.add_assoc i m 1).symm
      _ ≤ (1 - r 0 * γ) * G (i + m) := (hG.bounds hR hγ hγ1 (i + m)).2.2
      _ ≤ (1 - r 0 * γ) * ((1 - r 0 * γ) ^ m * G i) := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 h1)
      _ = (1 - r 0 * γ) ^ (m + 1) * G i := by ring

/-- `m ≥ X / γ` steps bring the sequence from `c R (l + 1)` to `c R l`: as long as it is above `c R l`, the rate is at
least `r l`. -/
theorem RateDecay.le_scale (hG : RateDecay J R r c γ G) (hR : RateScales n J R r X) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (hc : 0 ≤ c) {l : ℕ} (hl : l ≤ J) {s m : ℕ} (hm : X / γ ≤ m) (hs : G s ≤ c * R (l + 1)) :
    G (s + m) ≤ c * R l := by
  by_contra hcon
  have hcon' : c * R l < G (s + m) := not_le.1 hcon
  have h1 : r l * γ ≤ 1 := by linarith only [mul_le_of_le_one_left hγ.le (hR.rate_le l hl), hγ1]
  have key : ∀ i ≤ m, G (s + i) ≤ (1 - r l * γ) ^ i * G s := by
    intro i
    induction i with
    | zero => exact fun _ => le_of_eq (by rw [add_zero, pow_zero, one_mul])
    | succ i ih =>
      intro hi
      have hi' : i ≤ m := Nat.le_of_succ_le hi
      obtain ⟨l', -, -, hmax, e⟩ := hG.step (s + i)
      have h2 : c * R l ≤ G (s + i) :=
        hcon'.le.trans (hG.antitone hR hγ hγ1 (Nat.add_le_add_left hi' s))
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hmax l hl h2) hγ.le)
        (hG.bounds hR hγ hγ1 (s + i)).1
      calc G (s + (i + 1)) = G (s + i + 1) := congrArg G (Nat.add_assoc s i 1).symm
        _ = (1 - r l' * γ) * G (s + i) := e
        _ ≤ (1 - r l * γ) * G (s + i) := by linarith only [h3]
        _ ≤ (1 - r l * γ) * ((1 - r l * γ) ^ i * G s) := mul_le_mul_of_nonneg_left (ih hi') (sub_nonneg.2 h1)
        _ = (1 - r l * γ) ^ (i + 1) * G s := by ring
  have h5 := hR.pow_mul_le hl hγ h1 hm
  have h6 : G (s + m) ≤ c := by
    calc G (s + m) ≤ (1 - r l * γ) ^ m * G s := key m le_rfl
      _ ≤ (1 - r l * γ) ^ m * (c * R (l + 1)) :=
        mul_le_mul_of_nonneg_left hs (pow_nonneg (sub_nonneg.2 h1) m)
      _ = c * ((1 - r l * γ) ^ m * R (l + 1)) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left h5 hc
      _ = c := mul_one c
  have h7 : (1 : ℝ) ≤ R l := by exact_mod_cast hR.one_le l
  have h8 := mul_le_mul_of_nonneg_left h7 hc
  linarith only [h6, h8, hcon']

/-- From a value of at most `c n`, `m ≥ X / γ` steps for each of the scales `J, …, 0` bring the sequence to at most
`c`. -/
theorem RateDecay.le_end (hG : RateDecay J R r c γ G) (hR : RateScales n J R r X) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (hc : 0 ≤ c) {s m : ℕ} (hm : X / γ ≤ m) (hs : G s ≤ c * n) : G (s + (J + 1) * m) ≤ c := by
  have key : ∀ i l : ℕ, i + l = J + 1 → G (s + i * m) ≤ c * R l := by
    intro i
    induction i with
    | zero =>
      intro l hl
      obtain rfl : l = J + 1 := by omega
      rw [zero_mul, add_zero, hR.last]
      exact hs
    | succ i ih =>
      intro l hl
      have hlJ : l ≤ J := by omega
      have h1 := hG.le_scale hR hγ hγ1 hc hlJ hm (ih (l + 1) (by omega))
      rw [Nat.succ_mul, ← add_assoc]
      exact h1
  have h := key (J + 1) 0 rfl
  rw [hR.first, Nat.cast_one] at h
  exact h.trans_eq (mul_one c)

end RateDecay

/-! ## Families indexed by the number of copies -/

/-- Functions `F j P` of the step `j` and the partition `P`, sorted by the number `d ≤ k` of copies. Without copies,
and on partitions with one block, they are at most `1`. Removing one of `d + 1` copies costs a factor `(d+1)²` per
block, and each of the first `N` steps improves exponential bounds at the rate `r l` for partitions with at least
`2 R l` blocks. -/
structure CopyFamily (n k J N : ℕ) (R : ℕ → ℕ) (r : ℕ → ℝ)
    (Fam : ℕ → (ℕ → List (Finset (Fin n)) → ℝ) → Prop) : Prop where
  zero : ∀ F, Fam 0 F → ∀ j P, ValidP P → F j P ≤ 1
  one_block : ∀ d F, Fam d F → ∀ j P, ValidP P → nBlocks P = 1 → F j P ≤ 1
  lower : ∀ d < k, ∀ F, Fam (d + 1) F → ∃ F', Fam d F' ∧
    ∀ j P, ValidP P → F j P ≤ ((d + 1 : ℕ) : ℝ) ^ (2 * nBlocks P) * F' j P
  gain : ∀ d F, Fam d F → ∀ j < N, ∀ l ≤ J, StepGain (r l) (2 * R l) (F j) (F (j + 1))

variable {n k J N : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} {Fam : ℕ → (ℕ → List (Finset (Fin n)) → ℝ) → Prop}

/-- The cost of removing one of at most `k` copies on `m` blocks, as an exponential. -/
theorem copy_pow_le {d k : ℕ} (hd : d < k) (m : ℕ) :
    ((d + 1 : ℕ) : ℝ) ^ (2 * m) ≤ Real.exp (2 * Real.log (2 * k) * m) := by
  have h0 : ((d + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hd
  have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_le d).trans_lt hd
  have h1 : ((d + 1 : ℕ) : ℝ) ≤ 2 * k := by linarith only [h0, hk]
  have h2 : (0 : ℝ) < 2 * k := by linarith only [hk]
  have e : 2 * Real.log (2 * k) * m = ((2 * m : ℕ) : ℝ) * Real.log (2 * k) := by
    push_cast
    ring
  rw [e, Real.exp_nat_mul, Real.exp_log h2]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _

/-- The number `log (2 k)` is at least `1 / 2`. -/
theorem half_le_log_two_mul {k : ℕ} (hk : 1 ≤ k) : 1 / 2 ≤ Real.log (2 * k) := by
  have h0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [h0] : (2 : ℝ) ≤ 2 * k)
  linarith only [h1, Real.log_two_gt_d9]

/-- The bound at any step from removing all copies: with `d` copies and `m` nonempty blocks the functions of the family
are at most `exp (2 log (2 k) m d)`. -/
theorem CopyFamily.le_exp (h : CopyFamily n k J N R r Fam) {d : ℕ} (hd : d ≤ k) :
    ∀ F, Fam d F → ∀ j P, ValidP P → F j P ≤ Real.exp (2 * Real.log (2 * k) * nBlocks P * d) := by
  induction d with
  | zero =>
    intro F hF j P hP
    rw [Nat.cast_zero, mul_zero, Real.exp_zero]
    exact h.zero F hF j P hP
  | succ d ih =>
    intro F hF j P hP
    have hd' : d < k := Nat.lt_of_succ_le hd
    obtain ⟨F', hF', hle⟩ := h.lower d hd' F hF
    have h1 := ih hd'.le F' hF' j P hP
    have e : 2 * Real.log (2 * k) * nBlocks P * ((d + 1 : ℕ) : ℝ) =
        2 * Real.log (2 * k) * nBlocks P + 2 * Real.log (2 * k) * nBlocks P * d := by
      push_cast
      ring
    rw [e, Real.exp_add]
    calc F j P ≤ ((d + 1 : ℕ) : ℝ) ^ (2 * nBlocks P) * F' j P := hle j P hP
      _ ≤ ((d + 1 : ℕ) : ℝ) ^ (2 * nBlocks P) * Real.exp (2 * Real.log (2 * k) * nBlocks P * d) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ Real.exp (2 * Real.log (2 * k) * nBlocks P) * Real.exp (2 * Real.log (2 * k) * nBlocks P * d) :=
        mul_le_mul_of_nonneg_right (copy_pow_le hd' _) (Real.exp_pos _).le

/-- **The recursion in the number of copies.** Let `G` be a sequence as in `RateDecay` that starts above `2 L n k`, with
`L = log (2 k)`, `c = 16 L` and `γ = 1 / (1600000000 L)`, and let it halve in `S` steps. Then after `S d + i` steps the
functions with `d` copies are at most `exp (G i + Φ(P) / 200000)`. -/
theorem CopyFamily.le_decay (h : CopyFamily n k J N R r Fam) (hR : RateScales n J R r X) (hn : 1 ≤ n) {L γ : ℝ}
    (hL : L = Real.log (2 * k)) (hL0 : 0 < L) (hγ : 0 < γ) (hγL : γ * (1600000000 * L) = 1) (hγ1 : γ ≤ 1 / 2)
    {G : ℕ → ℝ} (hG : RateDecay J R r (16 * L) γ G) (hG0 : 2 * L * n * k ≤ G 0) {S : ℕ}
    (hS : ∀ i, G (i + S) ≤ G i / 2) {d : ℕ} (hd : d ≤ k) :
    ∀ F, Fam d F → ∀ i, S * d + i ≤ N → ∀ P, ValidP P →
      F (S * d + i) P ≤ Real.exp (G i + 1 / 200000 * potPhi P) := by
  have hb := hG.bounds hR hγ hγ1
  have hΦ : ∀ P : List (Finset (Fin n)), 0 ≤ 1 / 200000 * potPhi P := fun P =>
    mul_nonneg (by norm_num) (iter_potPhi_nonneg P)
  induction d with
  | zero =>
    intro F hF i _ P hP
    exact (h.zero F hF _ P hP).trans (Real.one_le_exp (add_nonneg (hb i).1 (hΦ P)))
  | succ d ih =>
    intro F hF i
    have hd' : d < k := Nat.lt_of_succ_le hd
    induction i with
    | zero =>
      intro _ P hP
      refine (h.le_exp hd F hF _ P hP).trans (Real.exp_le_exp.2 ?_)
      rw [← hL]
      have h1 : (nBlocks P : ℝ) ≤ n := by exact_mod_cast hP.nBlocks_le
      have h2 : ((d + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hd
      have h3 : 2 * L * nBlocks P * ((d + 1 : ℕ) : ℝ) ≤ 2 * L * n * k :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith only [hL0])) h2 (Nat.cast_nonneg _) (by positivity)
      linarith only [h3, hG0, hΦ P]
    | succ i ihi =>
      intro hi P hP
      obtain ⟨l, hl, hl0, -, e⟩ := hG.step i
      have hG2 : G i / 2 ≤ G (i + 1) := (hb i).2.1
      have hm1 := hP.one_le_nBlocks hn
      by_cases hone : nBlocks P = 1
      · exact (h.one_block _ F hF _ P hP hone).trans (Real.one_le_exp (add_nonneg (hb (i + 1)).1 (hΦ P)))
      by_cases hm : G i ≤ 8 * L * nBlocks P
      · -- many blocks: the gain of one step
        have h2 : 2 * R l ≤ nBlocks P := by
          rcases hl0 with h0 | h0
          · rw [h0, hR.first]
            omega
          · have h3 : 8 * L * ((2 * R l : ℕ) : ℝ) ≤ 8 * L * nBlocks P := by
              push_cast
              linarith only [h0, hm]
            have h4 : ((2 * R l : ℕ) : ℝ) ≤ nBlocks P := le_of_mul_le_mul_left h3 (by linarith only [hL0])
            exact_mod_cast h4
        have hi1 : S * (d + 1) + i < N := by omega
        have h3 := h.gain _ F hF (S * (d + 1) + i) hi1 l hl 1 0 (1 / 200000) (G i) zero_le_one (by norm_num) le_rfl
          (fun P' hP' => by
            rw [one_mul, add_zero]
            exact ihi hi1.le P' hP') P hP h2
        rw [one_mul, add_zero] at h3
        refine h3.trans (Real.exp_le_exp.2 ?_)
        have h4 := mul_le_mul_of_nonneg_left hm (mul_nonneg (hR.rate_pos l hl).le hγ.le)
        have h5 : r l * γ * (8 * L * nBlocks P) = r l * (1 / 200000 / 1000) * nBlocks P := by
          linear_combination (r l * nBlocks P / 200000000) * hγL
        rw [e]
        linarith only [h4, h5]
      · -- few blocks: one copy less
        have hm' : 8 * L * nBlocks P < G i := not_le.1 hm
        obtain ⟨F', hF', hle⟩ := h.lower d hd' F hF
        have hj : S * (d + 1) + (i + 1) = S * d + (i + 1 + S) := by ring
        have h2 := ih hd'.le F' hF' (i + 1 + S) (by rw [← hj]; exact hi) P hP
        rw [← hj] at h2
        have h3 := copy_pow_le hd' (nBlocks P)
        rw [← hL] at h3
        calc F (S * (d + 1) + (i + 1)) P
            ≤ ((d + 1 : ℕ) : ℝ) ^ (2 * nBlocks P) * F' (S * (d + 1) + (i + 1)) P := hle _ P hP
          _ ≤ ((d + 1 : ℕ) : ℝ) ^ (2 * nBlocks P) * Real.exp (G (i + 1 + S) + 1 / 200000 * potPhi P) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg _) _)
          _ ≤ Real.exp (2 * L * nBlocks P) * Real.exp (G (i + 1 + S) + 1 / 200000 * potPhi P) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
          _ = Real.exp (2 * L * nBlocks P + (G (i + 1 + S) + 1 / 200000 * potPhi P)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (G (i + 1) + 1 / 200000 * potPhi P) :=
            Real.exp_le_exp.2 (by linarith only [hm', hG2, hS (i + 1)])

/-- **The start bound.** After `N₁ ≤ 3500000000 (k L / r 0 + L (J + 1) X)` steps, with `L = log (2 k)`, every function
of the family is at most `exp (16 L + Φ(P) / 200000)`. The number `N₁` may depend on the number of copies. -/
theorem CopyFamily.exists_start (h : CopyFamily n k J N R r Fam) (hR : RateScales n J R r X) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hN : 3500000000 * (k * Real.log (2 * k) / r 0 + Real.log (2 * k) * ((J + 1) * X)) ≤ N) {d : ℕ} (hd : d ≤ k) :
    ∃ N₁ : ℕ, (N₁ : ℝ) ≤ 3500000000 * (k * Real.log (2 * k) / r 0 + Real.log (2 * k) * ((J + 1) * X)) ∧
      ∀ F, Fam d F → ∀ P, ValidP P → F N₁ P ≤ Real.exp (16 * Real.log (2 * k) + 1 / 200000 * potPhi P) := by
  have hLh := half_le_log_two_mul hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := one_pos.trans_le hk1
  have hdk : (d : ℝ) ≤ k := by exact_mod_cast hd
  have hr0 := hR.rate_pos 0 (Nat.zero_le _)
  have hr1 := hR.rate_le 0 (Nat.zero_le _)
  have hX := hR.one_le_X
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hJ1 : (0 : ℝ) ≤ (J : ℝ) + 1 := by linarith only [hJ0]
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (2 * k) := ⟨_, rfl⟩
  rw [← hL] at hN hLh ⊢
  have hL0 : 0 < L := by linarith only [hLh]
  have hc : 0 ≤ 16 * L := by linarith only [hL0]
  -- the constant `γ`
  obtain ⟨γ, hγd⟩ : ∃ γ : ℝ, γ = 1 / (1600000000 * L) := ⟨_, rfl⟩
  have hγ : 0 < γ := by rw [hγd]; positivity
  have hγL : γ * (1600000000 * L) = 1 := by rw [hγd]; exact div_mul_cancel₀ _ (mul_pos (by norm_num) hL0).ne'
  have hγ1 : γ ≤ 1 / 2 := by linarith only [mul_le_mul_of_nonneg_left hLh hγ.le, hγL]
  have hx0 : 0 < r 0 * γ := mul_pos hr0 hγ
  have hx1 : r 0 * γ ≤ 1 := by linarith only [mul_le_of_le_one_left hγ.le hr1, hγ1]
  -- the three numbers of steps
  obtain ⟨S, hSd⟩ : ∃ S : ℕ, S = ⌈1 / (r 0 * γ)⌉₊ := ⟨_, rfl⟩
  have hSl : 1 / (r 0 * γ) ≤ S := by rw [hSd]; exact Nat.le_ceil _
  have hSu : (S : ℝ) ≤ 1 / (r 0 * γ) + 1 := by
    rw [hSd]; exact (Nat.ceil_lt_add_one (div_nonneg zero_le_one hx0.le)).le
  have hlk : 0 ≤ Real.log k := Real.log_nonneg hk1
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = ⌈Real.log k / (r 0 * γ)⌉₊ := ⟨_, rfl⟩
  have hm₀l : Real.log k / (r 0 * γ) ≤ m₀ := by rw [hm₀]; exact Nat.le_ceil _
  have hm₀u : (m₀ : ℝ) ≤ Real.log k / (r 0 * γ) + 1 := by
    rw [hm₀]; exact (Nat.ceil_lt_add_one (div_nonneg hlk hx0.le)).le
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, m₁ = ⌈X / γ⌉₊ := ⟨_, rfl⟩
  have hm₁l : X / γ ≤ m₁ := by rw [hm₁]; exact Nat.le_ceil _
  have hm₁u : (m₁ : ℝ) ≤ X / γ + 1 := by
    rw [hm₁]; exact (Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans hX) hγ.le)).le
  -- the sequence that bounds the exponents
  obtain ⟨G, hG0, hG⟩ := exists_rateDecay J R r (16 * L) γ (G₀ := 2 * L * n * k) (by positivity)
  have hb := hG.bounds hR hγ hγ1
  have hS : ∀ i, G (i + S) ≤ G i / 2 := by
    intro i
    have h1 : (1 - r 0 * γ) ^ S ≤ Real.exp (-1) := iter_pow_le hx0 hx1 hSl
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      have a1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (-1)).le
      linarith only [a1, a2]
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (hb i).1
    have h4 := hG.le_pow hR hγ hγ1 i S
    linarith only [h3, h4]
  have hs : G m₀ ≤ 16 * L * n := by
    have h1 := hG.le_pow hR hγ hγ1 0 m₀
    rw [Nat.zero_add, hG0] at h1
    have h2 := iter_pow_le hx0 hx1 hm₀l
    rw [Real.exp_neg, Real.exp_log hk0] at h2
    have h3 : (1 - r 0 * γ) ^ m₀ * (2 * L * n * k) ≤ (k : ℝ)⁻¹ * (2 * L * n * k) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : (k : ℝ)⁻¹ * k = 1 := inv_mul_cancel₀ hk0.ne'
    have h5 : (k : ℝ)⁻¹ * (2 * L * n * k) = 2 * L * n := by linear_combination (2 * L * n) * h4
    have h6 : 0 ≤ L * n := mul_nonneg hL0.le (Nat.cast_nonneg n)
    linarith only [h1, h3, h5, h6]
  have hend := hG.le_end hR hγ hγ1 hc hm₁l hs
  -- the total number of steps
  have hN₁ : ((S * d + (m₀ + (J + 1) * m₁) : ℕ) : ℝ) ≤
      3500000000 * (k * L / r 0 + L * ((J + 1) * X)) := by
    have e1 : 1 / (r 0 * γ) = 1600000000 * (L / r 0) := by
      have a := div_mul_cancel₀ L hr0.ne'
      rw [div_eq_iff hx0.ne']
      linear_combination (-1) * hγL - 1600000000 * γ * a
    have e2 : X / γ = 1600000000 * (L * X) := by
      rw [div_eq_iff hγ.ne']
      linear_combination (-X) * hγL
    have e3 : (k : ℝ) * L / r 0 = k * (L / r 0) := mul_div_assoc _ _ _
    rw [e1] at hSu
    rw [div_eq_mul_one_div, e1] at hm₀u
    rw [e2] at hm₁u
    have hq0 : 1 / 2 ≤ L / r 0 := by
      rw [le_div_iff₀ hr0]
      linarith only [hLh, hr1]
    have hqn : 0 ≤ 1600000000 * (L / r 0) := by linarith only [hq0]
    have hlk1 : Real.log k ≤ k := by linarith only [Real.log_le_sub_one_of_pos hk0]
    have a1 : (S : ℝ) * d ≤ (1600000000 * (L / r 0) + 1) * k :=
      mul_le_mul hSu hdk (Nat.cast_nonneg _) (by linarith only [hqn])
    have a2 : Real.log k * (1600000000 * (L / r 0)) ≤ k * (1600000000 * (L / r 0)) :=
      mul_le_mul_of_nonneg_right hlk1 hqn
    have a3 : ((J : ℝ) + 1) * m₁ ≤ (J + 1) * (1600000000 * (L * X) + 1) := mul_le_mul_of_nonneg_left hm₁u hJ1
    have a4 : (k : ℝ) * (1 / 2) ≤ k * (L / r 0) := mul_le_mul_of_nonneg_left hq0 hk0.le
    have a5 : (1 / 2 : ℝ) * 1 ≤ L * X := mul_le_mul hLh hX zero_le_one hL0.le
    have a6 := mul_le_mul_of_nonneg_left a5 hJ1
    push_cast
    linarith only [e3, a1, a2, hm₀u, a3, a4, a6, hk1, hJ0]
  refine ⟨S * d + (m₀ + (J + 1) * m₁), hN₁, fun F hF P hP => ?_⟩
  have hle : S * d + (m₀ + (J + 1) * m₁) ≤ N := by exact_mod_cast hN₁.trans hN
  have h1 := h.le_decay hR hn hL hL0 hγ hγL hγ1 hG hG0.ge hS hd F hF (m₀ + (J + 1) * m₁) hle P hP
  exact h1.trans (Real.exp_le_exp.2 (by linarith only [hend]))

/-- **The number of steps for a family with at most `k` copies.** After
`4000000000 (k L / r 0 + L (J + 1) X + log (1 / ε) / r 0)` steps, with `L = log (2 k)`, every function of the family is
at most `1 + ε` at the partition into single sites. -/
theorem CopyFamily.singlesP_le (h : CopyFamily n k J N R r Fam) (hR : RateScales n J R r X) (hk : 1 ≤ k) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 4000000000 * (k * Real.log (2 * k) / r 0 + Real.log (2 * k) * ((J + 1) * X) + Real.log (1 / ε) / r 0) ≤ N)
    {d : ℕ} (hd : d ≤ k) {F : ℕ → List (Finset (Fin n)) → ℝ} (hF : Fam d F) : F N (singlesP n) ≤ 1 + ε := by
  have hLh := half_le_log_two_mul hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 := hR.rate_pos 0 (Nat.zero_le _)
  have hX := hR.one_le_X
  have hJX : 0 ≤ ((J : ℝ) + 1) * X := mul_nonneg (add_nonneg (Nat.cast_nonneg J) zero_le_one) (zero_le_one.trans hX)
  have hle : 0 ≤ Real.log (1 / ε) / r 0 := div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) hr0.le
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (2 * k) := ⟨_, rfl⟩
  rw [← hL] at hN hLh
  have hL0 : 0 < L := by linarith only [hLh]
  have hq : 0 ≤ L / r 0 := div_nonneg hL0.le hr0.le
  have e1 : (k : ℝ) * L / r 0 = k * (L / r 0) := mul_div_assoc _ _ _
  have e2 : 16 * L / r 0 = 16 * (L / r 0) := mul_div_assoc _ _ _
  have a1 : L / r 0 ≤ k * (L / r 0) := le_mul_of_one_le_left hq hk1
  have a2 : 1 / 2 * (((J : ℝ) + 1) * X) ≤ L * ((J + 1) * X) := mul_le_mul_of_nonneg_right hLh hJX
  have hN' : 3500000000 * (k * Real.log (2 * k) / r 0 + Real.log (2 * k) * ((J + 1) * X)) ≤ N := by
    rw [← hL]
    linarith only [hN, hle, hq, e1, a1, a2, hJX]
  obtain ⟨N₁, hN₁, hst⟩ := h.exists_start hR hk hn hN' hd
  have hNle : N₁ ≤ N := by exact_mod_cast hN₁.trans hN'
  have hst := hst F hF
  rw [← hL] at hN₁ hst
  obtain ⟨N₂, rfl⟩ : ∃ N₂, N = N₁ + N₂ := Nat.exists_eq_add_of_le hNle
  have hN₂ : 1100000 * (16 * L / r 0 + (J + 1) * X + Real.log (1 / ε) / r 0) ≤ N₂ := by
    push_cast at hN
    linarith only [hN, hN₁, hle, hq, e1, e2, a1, a2, hJX]
  exact singlesP_le_of_start (F := fun j => F (N₁ + j)) (N := N₂) (B := 16 * L) hn hR
    (fun j P hP hone => h.one_block d F hF (N₁ + j) P hP hone) (by linarith only [hL0]) (fun P hP => hst P hP)
    (fun j hj l hl => h.gain d F hF (N₁ + j) (Nat.add_lt_add_left hj N₁) l hl) hε hε1 hN₂

end StrongKDesign

end

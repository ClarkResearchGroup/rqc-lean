import StrongKDesign.Middle.SweepMiddle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Misc.Designs.StrongKDesign.Brickwork.Middle.OrdinaryLog
import Misc.Designs.StrongKDesign.Middle.SweepMiddle
import Misc.Designs.StrongKDesign.MiddleArbRouteStatement
import Misc.Designs.StrongKDesign.SweepStatement
import Misc.Designs.StrongKDesign.Tools.BellDefect.SweepConst

/-!
# The number of sweeps in the middle theorem is logarithmic

For fixed `q, k, g, θ`, the count `gsNmid` of `MiddleSweep` and the logarithm of the inverse seed accuracy `gsEtaMid`
are `O(log n)`. The cutoff `gsL` is `O(log n)`, so `SweepLarge` holds for all but finitely many `n`; the finitely many
others contribute a constant.

## Main results

* `LogB`: `f n ≤ C log n` for all `n ≥ 2`, with closure rules;
* `exists_sweepLarge`: `SweepLarge` holds for all large `n`;
* **`middleSweepLog`** : `MiddleSweepLog`.
-/

noncomputable section

namespace StrongKDesign

/-- `f n ≤ C log n` for all `n ≥ 2`. -/
def LogB (f : ℕ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → f n ≤ C * Real.log n

theorem log_two_le_log_nat {n : ℕ} (hn : 2 ≤ n) : Real.log 2 ≤ Real.log n :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hn)

theorem LogB.mono {f f' : ℕ → ℝ} (h : LogB f) (hf : ∀ n, 2 ≤ n → f' n ≤ f n) : LogB f' := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun n hn => (hf n hn).trans (h n hn)⟩

theorem LogB.const (c : ℝ) : LogB fun _ => c := by
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨|c| / Real.log 2, by positivity, fun n hn => ?_⟩
  calc c ≤ |c| := le_abs_self c
    _ = |c| / Real.log 2 * Real.log 2 := by field_simp
    _ ≤ |c| / Real.log 2 * Real.log n := mul_le_mul_of_nonneg_left (log_two_le_log_nat hn) (by positivity)

theorem LogB.add {f f' : ℕ → ℝ} (h : LogB f) (h' : LogB f') : LogB fun n => f n + f' n := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  exact ⟨C + C', by positivity, fun n hn => by have := h n hn; have := h' n hn; linarith⟩

theorem LogB.const_mul {f : ℕ → ℝ} (h : LogB f) {c : ℝ} (hc : 0 ≤ c) : LogB fun n => c * f n := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨c * C, by positivity, fun n hn => by have := mul_le_mul_of_nonneg_left (h n hn) hc; linarith⟩

theorem LogB.max {f f' : ℕ → ℝ} (h : LogB f) (h' : LogB f') : LogB fun n => max (f n) (f' n) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  refine ⟨Max.max C C', hC.trans (le_max_left _ _), fun n hn => ?_⟩
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  exact max_le ((h n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl))
    ((h' n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hl))

theorem LogB.ceil {f : ℕ → ℝ} (h : LogB f) : LogB fun n => (⌈f n⌉₊ : ℝ) := by
  refine ((h.max (LogB.const 0)).add (LogB.const 1)).mono fun n _ => ?_
  have h1 := Nat.ceil_mono (le_max_left (f n) 0)
  have h2 := Nat.ceil_lt_add_one (le_max_right (f n) 0)
  have h3 : ((⌈f n⌉₊ : ℕ) : ℝ) ≤ (⌈Max.max (f n) 0⌉₊ : ℝ) := by exact_mod_cast h1
  exact h3.trans h2.le

theorem LogB.log_mul_pow (a : ℝ) (p : ℕ) : LogB fun n => Real.log (a * (n : ℝ) ^ p) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using LogB.const 0
  · have h : LogB fun n => Real.log n := ⟨1, zero_le_one, fun n _ => by rw [one_mul]⟩
    refine ((LogB.const (Real.log a)).add (h.const_mul (Nat.cast_nonneg p))).mono fun n hn => ?_
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Real.log_mul ha (pow_ne_zero p hn0), Real.log_pow]

/-! ## The constants -/

variable {q k g : ℕ} {Δ θ : ℝ}

theorem logB_gsNord (hΔ : 0 < Δ) (hq : 1 ≤ q) : LogB fun n => (gsNord n q k g Δ θ : ℝ) := by
  have hc : 0 ≤ 66 * gsCpath q k Δ * arbPsweep q k g :=
    mul_nonneg (mul_nonneg (by norm_num) (pfCpath_nonneg hq hΔ)) arbPsweep_nonneg
  refine LogB.ceil (LogB.const_mul ((LogB.log_mul_pow (2 * (k : ℝ) * Real.log q / midTmin k θ) 1).mono
    fun n _ => le_of_eq ?_) (by linarith))
  congr 1
  ring

theorem logB_gsNQ (hq : 2 ≤ q) (hΔ : 0 < Δ) : LogB fun n => (gsNQ n q k g Δ θ : ℝ) := by
  have hmu := gsMuInv_pos (k := k) (g := g) hq hΔ
  refine LogB.ceil (LogB.const_mul ((LogB.log_mul_pow (2 * gsZ0 1 q k g Δ / midTmin k θ) 4).mono
    fun n _ => le_of_eq ?_) (by linarith))
  congr 1
  unfold gsZ0
  push_cast
  ring

theorem logB_gsL (hq : 2 ≤ q) : LogB fun n => (gsL n q k g Δ θ : ℝ) := by
  have hl := rs_log_q_pos hq
  have h1 : LogB fun n => Real.logb q (gsY n q k g Δ θ) := by
    refine ((LogB.log_mul_pow (gsY 1 q k g Δ θ) 4).const_mul (inv_nonneg.2 hl.le)).mono fun n _ => le_of_eq ?_
    rw [Real.logb, div_eq_inv_mul]
    congr 2
    unfold gsY
    push_cast
    ring
  refine ((h1.ceil.max (LogB.const ((5 * gsM q k g Δ + 1 : ℕ) : ℝ))).const_mul (zero_le_two (α := ℝ))).mono
    fun n _ => le_of_eq ?_
  unfold gsL
  push_cast
  rfl

theorem logB_gsN (hq : 2 ≤ q) (hΔ : 0 < Δ) : LogB fun n => (gsN n q k g Δ θ : ℝ) := by
  refine (((logB_gsNord (q := q) (k := k) (g := g) (θ := θ) hΔ (by omega)).max (logB_gsNQ (k := k) (g := g) (θ := θ) hq hΔ)).add
    (LogB.const ((midJ k * lvlN (lvlAc q k g Δ) k θ : ℕ) : ℝ))).mono fun n _ => le_of_eq ?_
  unfold gsN
  push_cast
  rfl

theorem logB_gsEta (hq : 2 ≤ q) : LogB fun n => |Real.log (1 / gsEta n q k g Δ θ)| := by
  have hl := rs_log_q_pos hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine (((logB_gsL (k := k) (g := g) (Δ := Δ) (θ := θ) hq).const_mul (show 0 ≤ 2 * Real.log q by linarith)).add
    (LogB.const |Real.log (1 / etaLvl k θ)|)).mono fun n _ => ?_
  have hQ : |Real.log (1 / gsEtaQ n q k g Δ θ)| = 2 * Real.log q * gsL n q k g Δ θ := by
    have h0 : 0 ≤ 2 * Real.log q * gsL n q k g Δ θ := by positivity
    rw [gsEtaQ, one_div_one_div, Real.log_pow, ← abs_of_nonneg h0]
    push_cast
    congr 1
    ring
  have h1 : 0 ≤ 2 * Real.log q * gsL n q k g Δ θ := by positivity
  have h2 := abs_nonneg (Real.log (1 / etaLvl k θ))
  unfold gsEta
  rcases min_choice (gsEtaQ n q k g Δ θ) (etaLvl k θ) with h | h
  · rw [h, hQ]; linarith
  · rw [h]; linarith

/-- `SweepLarge` holds for all large `n`. -/
theorem exists_sweepLarge (hq : 2 ≤ q) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → SweepLarge n q k g Δ θ := by
  obtain ⟨C, hC, h⟩ := logB_gsL (k := k) (g := g) (Δ := Δ) (θ := θ) hq
  have hlim : ∀ᶠ x : ℝ in Filter.atTop, C * Real.log x ≤ x := by
    have h1 := (Real.isLittleO_log_id_atTop.const_mul_left C).bound zero_lt_one
    filter_upwards [h1, Filter.eventually_ge_atTop 0] with x hx hx0
    rw [one_mul, id, Real.norm_of_nonneg hx0] at hx
    exact (Real.le_norm_self _).trans hx
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hlim)
  refine ⟨max (max n₁ 2) (lvlS k θ * lvlM q k), fun n hn => ⟨?_, (le_max_right _ _).trans hn⟩⟩
  have h2 : max n₁ 2 ≤ n := (le_max_left _ _).trans hn
  have h3 : (gsL n q k g Δ θ : ℝ) ≤ n :=
    (h n ((le_max_right _ _).trans h2)).trans (hn₁ n ((le_max_left _ _).trans h2))
  exact_mod_cast h3

/-- **`MiddleSweepLog` holds.** -/
theorem middleSweepLog : MiddleSweepLog := by
  intro q k g θ hq hk hθ _
  have hΔ := pathGap_pos hq (by omega : 1 ≤ k)
  set Δ := pathGap q k
  obtain ⟨n₀, hn₀⟩ := exists_sweepLarge (k := k) (g := g) (Δ := Δ) (θ := θ) hq
  have h1 : LogB fun n => (gsNmid n q k g Δ θ : ℝ) := by
    refine ((logB_gsN (k := k) (g := g) (θ := θ) hq hΔ).add
      (LogB.const (∑ m ∈ Finset.range n₀, (NarbR m q k g Δ θ : ℝ)))).mono fun n _ => ?_
    have hs : 0 ≤ ∑ m ∈ Finset.range n₀, (NarbR m q k g Δ θ : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    unfold gsNmid
    split_ifs with hL
    · linarith
    · have hlt : n < n₀ := not_le.1 fun h => hL (hn₀ n h)
      have h3 := Finset.single_le_sum (f := fun m => (NarbR m q k g Δ θ : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.2 hlt)
      have h4 : (0 : ℝ) ≤ gsN n q k g Δ θ := Nat.cast_nonneg _
      linarith
  have h2 : LogB fun n => Real.log (1 / gsEtaMid n q k g Δ θ) := by
    refine ((logB_gsEta (k := k) (g := g) (Δ := Δ) (θ := θ) hq).add
      (LogB.const (∑ m ∈ Finset.range n₀, |Real.log (1 / etaArb m q k θ)|))).mono fun n _ => ?_
    have hs : 0 ≤ ∑ m ∈ Finset.range n₀, |Real.log (1 / etaArb m q k θ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    unfold gsEtaMid
    split_ifs with hL
    · linarith [le_abs_self (Real.log (1 / gsEta n q k g Δ θ))]
    · have hlt : n < n₀ := not_le.1 fun h => hL (hn₀ n h)
      have h3 := Finset.single_le_sum (f := fun m => |Real.log (1 / etaArb m q k θ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hlt)
      linarith [le_abs_self (Real.log (1 / etaArb n q k θ)), abs_nonneg (Real.log (1 / gsEta n q k g Δ θ))]
  obtain ⟨C, hC, h1⟩ := h1
  obtain ⟨C', hC', h2⟩ := h2
  refine ⟨C + C' + 1, by linarith, fun n hn => ?_⟩
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h3 := h1 n hn
  have h4 := h2 n hn
  exact ⟨by nlinarith, gsEtaMid_pos hq hk hn hθ, by nlinarith⟩

end StrongKDesign

end

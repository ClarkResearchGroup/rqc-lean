import Designs.Weak.Relative.SecondMoments.CrossingRate
import Designs.TwoCopies.Criteria.CriteriaProof
import Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks
import Designs.Weak.Relative.SecondMoments.ChannelComparison
import Designs.Weak.Relative.SecondMoments.Converse

/-!
# The relative-error criterion: proof

Proofs of `RelativeCriterion` (`Results/Weak/Relative/SecondMoments.lean`) and `RelativeCriterionQubit`
(`CriterionStatement.lean`). The converse is in
`Designs/Weak/Relative/SecondMoments/Converse.lean` and the bounds on the crossing rate are in
`Designs/Weak/Relative/SecondMoments/CrossingRate.lean`.

## Main results

* `relativeCriterion`: enough independent blocks of crossing rate at least `κ` form a 2-design with relative error `ε`.
* `relativeCriterionQubit`: for qubits `(10/κ) log (27 n²/ε) + 2` blocks suffice.

## Proof

For the upper bound the blocks are split in two groups. The first contains `⌈(1/κ) log (2 n μ²/ε)⌉` good blocks and pays
for the sites that are not touched, the second contains `⌈(1/(κγ)) log (5.4 q² n²/((q-1)² ε))⌉` good blocks and brings
the sign kernel close to its limit, with `γ = ((q-1)/(q+1))²`. Each group costs a factor `1 + ε/3`. The lower bound uses
all blocks for the sign kernel.
-/

noncomputable section

namespace StrongDesign

open BlockEquilibration (pPrime)

variable {n q : ℕ}

/-! ## Splitting the list of blocks -/

/-- The channel of two groups of blocks is that of the first group followed by the second. -/
private theorem channel_concat_append : ∀ As Bs : List (RandomSchedule n),
    (RandomSchedule.concat (As ++ Bs)).channel q =
      ((RandomSchedule.concat As).append (RandomSchedule.concat Bs)).channel q
  | [], Bs => by
    rw [RandomSchedule.channel_append]
    change _ = _ ∘ₗ (RandomSchedule.fixed []).channel q
    rw [RandomSchedule.channel_fixed]
    rfl
  | A :: As, Bs => by
    change (A.append (RandomSchedule.concat (As ++ Bs))).channel q =
      ((A.append (RandomSchedule.concat As)).append (RandomSchedule.concat Bs)).channel q
    simp only [RandomSchedule.channel_append, channel_concat_append As Bs, LinearMap.comp_assoc]

/-- A list with `a + b` good blocks splits into a part with `a` and a part with `b` good blocks. -/
private theorem exists_split (P : RandomSchedule n → Prop) : ∀ (Bs : List (RandomSchedule n)) (a b : ℕ),
    a + b ≤ countBlocks P Bs → ∃ As Cs, Bs = As ++ Cs ∧ a ≤ countBlocks P As ∧ b ≤ countBlocks P Cs
  | Bs, 0, b, h => ⟨[], Bs, rfl, Nat.zero_le _, by simpa using h⟩
  | [], a + 1, b, h => by simp [countBlocks] at h
  | B :: Bs, a + 1, b, h => by
    classical
    by_cases hB : P B
    · obtain ⟨As, Cs, h1, h2, h3⟩ := exists_split P Bs a b (by
        simp only [countBlocks, List.countP_cons, hB, decide_true, ite_true] at h ⊢
        omega)
      refine ⟨B :: As, Cs, by rw [h1, List.cons_append], ?_, h3⟩
      simp only [countBlocks, List.countP_cons, hB, decide_true, ite_true] at h2 ⊢
      omega
    · obtain ⟨As, Cs, h1, h2, h3⟩ := exists_split P Bs (a + 1) b (by
        simpa [countBlocks, List.countP_cons, hB] using h)
      refine ⟨B :: As, Cs, by rw [h1, List.cons_append], ?_, h3⟩
      simpa [countBlocks, List.countP_cons, hB] using h2

/-! ## Estimates -/

/-- `e^x - 1 - x ≤ 0.72 x²` for `0 ≤ x ≤ 0.9`. -/
private theorem exp_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 0.9) : Real.exp x - 1 - x ≤ 0.72 * x ^ 2 := by
  have h := Real.exp_bound' h0 (by linarith) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg x)]

/-- If `R ≥ (1/x) log Y` then `e^(-x R) ≤ 1/Y`. -/
private theorem exp_neg_le {x Y R : ℝ} (hx : 0 < x) (hY : 0 < Y) (h : 1 / x * Real.log Y ≤ R) :
    Real.exp (-(x * R)) ≤ 1 / Y := by
  rw [one_div, inv_mul_le_iff₀ hx] at h
  calc Real.exp (-(x * R)) ≤ Real.exp (-Real.log Y) := Real.exp_le_exp.2 (neg_le_neg h)
    _ = 1 / Y := by rw [Real.exp_neg, Real.exp_log hY, one_div]

private theorem pPrime_pos {x : ℝ} (hx : 2 ≤ x) : 0 < pPrime x :=
  pow_pos (div_pos (by linarith) (by linarith)) 2

/-- `R ≥ (1/(κγ)) log (5.4 q² n²/((q-1)² ε))` good blocks bring the sign chain within `ε/3` of its limit. -/
private theorem chainDev_le {x κ ε : ℝ} {R : ℕ} (hx : 2 ≤ x) (hn : 2 ≤ n) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hR : 1 / (κ * pPrime x) * Real.log (5.4 * x ^ 2 * (n : ℝ) ^ 2 / ((x - 1) ^ 2 * ε)) ≤ R) :
    chainDev n x κ R ≤ ε / 3 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hx2 : 0 < x + 1 := by linarith
  have hγ := pPrime_pos hx
  have hγ1 := BlockEquilibration.pPrime_le_one (by linarith : 1 < x)
  have hκγ : κ * pPrime x ≤ 1 := (mul_le_of_le_one_left hγ.le hκ1).trans hγ1
  have hY : 0 < 5.4 * x ^ 2 * (n : ℝ) ^ 2 / ((x - 1) ^ 2 * ε) := by positivity
  have hexp := exp_neg_le (mul_pos hκ hγ) hY hR
  set r : ℝ := 1 - κ * pPrime x / 2 with hr
  have hr0 : 0 ≤ r := by linarith
  have hrR : (r ^ R) ^ 2 ≤ Real.exp (-(κ * pPrime x * R)) := by
    have h1 : r ≤ Real.exp (-(κ * pPrime x / 2)) := by
      have := Real.add_one_le_exp (-(κ * pPrime x / 2)); linarith
    calc (r ^ R) ^ 2 ≤ (Real.exp (-(κ * pPrime x / 2)) ^ R) ^ 2 := by gcongr
      _ = Real.exp (-(κ * pPrime x * R)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  set δ : ℝ := n * ((x + 1) / (x - 1)) * r ^ R with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hsq : δ ^ 2 ≤ (x + 1) ^ 2 * ε / (5.4 * x ^ 2) := by
    calc δ ^ 2 = (n * ((x + 1) / (x - 1))) ^ 2 * (r ^ R) ^ 2 := by rw [hδ]; ring
      _ ≤ (n * ((x + 1) / (x - 1))) ^ 2 * (1 / (5.4 * x ^ 2 * (n : ℝ) ^ 2 / ((x - 1) ^ 2 * ε))) := by
        gcongr; exact hrR.trans hexp
      _ = _ := by field_simp
  have hδ1 : δ ≤ 0.9 := by
    have : (x + 1) ^ 2 * ε / (5.4 * x ^ 2) ≤ 0.9 ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (x + 1) ^ 2 * ε ≤ (x + 1) ^ 2 * 1 := by gcongr
      nlinarith
    exact le_of_sq_le_sq (hsq.trans this) (by norm_num)
  have h := exp_sub_le hδ0 hδ1
  calc chainDev n x κ R = 5 / 8 * (2 * x / (x + 1)) ^ 2 * (Real.exp δ - 1 - δ) := rfl
    _ ≤ 5 / 8 * (2 * x / (x + 1)) ^ 2 * (0.72 * ((x + 1) ^ 2 * ε / (5.4 * x ^ 2))) := by
      gcongr; exact h.trans (by gcongr)
    _ = ε / 3 := by field_simp; norm_num

/-- `R ≥ (1/κ) log (2 n μ²/ε)` good blocks pay for the untouched sites up to a factor `1 + ε/3`. -/
private theorem untouched_le {μ κ ε : ℝ} {R : ℕ} (hμ : 9 ≤ μ) (hn : 2 ≤ n) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hR : 1 / κ * Real.log (2 * n * μ ^ 2 / ε) ≤ R) :
    μ * (1 - κ) ^ R ≤ 1 ∧ Real.exp (n * μ * (1 - κ) ^ R) + μ ^ 2 * (1 - κ) ^ R ≤ 1 + ε / 3 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hμ0 : 0 < μ := by linarith
  have hexp := exp_neg_le hκ (by positivity : 0 < 2 * n * μ ^ 2 / ε) hR
  have hρ0 : 0 ≤ (1 - κ) ^ R := pow_nonneg (by linarith) R
  have hρ : (1 - κ) ^ R ≤ ε / (2 * n * μ ^ 2) := by
    calc (1 - κ) ^ R ≤ Real.exp (-κ) ^ R :=
          pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-κ); linarith) R
      _ = Real.exp (-(κ * R)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := hexp
      _ = _ := by rw [one_div_div]
  set ρ := (1 - κ) ^ R
  have h1 : μ ^ 2 * ρ ≤ ε / 4 := by
    calc μ ^ 2 * ρ ≤ μ ^ 2 * (ε / (2 * n * μ ^ 2)) := by gcongr
      _ = ε / (2 * n) := by field_simp
      _ ≤ ε / 4 := by gcongr; linarith
  have h2 : n * μ * ρ ≤ ε / 18 := by
    calc n * μ * ρ ≤ n * μ * (ε / (2 * n * μ ^ 2)) := by gcongr
      _ = ε / (2 * μ) := by field_simp
      _ ≤ ε / 18 := by gcongr; linarith
  have h0 : 0 ≤ n * μ * ρ := by positivity
  have h3 := exp_sub_le h0 (by linarith)
  constructor
  · nlinarith [mul_nonneg hμ0.le hρ0]
  · nlinarith

/-! ## The criterion -/

/-- The bound on the potential that the sign chain needs, from the crossing condition. -/
private theorem blockRate {x κ : ℝ} (hx : 2 ≤ x) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) : BlockRate n x κ :=
  fun _ hB _ ha l hm =>
    mean_pairPotential_le hκ hκ1 (pPrime_pos hx).le (BlockEquilibration.pPrime_le_one (by linarith : 1 < x)) ha hB l hm

/-- **Relative-error criterion.** -/
theorem relativeCriterion : RelativeCriterion := by
  intro n q _ hq hn κ ε Bs R hκ hε hε1 hR hlog
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  set μ : ℝ := (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 1) / 2 - 1 with hμdef
  have hμ : 9 ≤ μ := by
    have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    rw [hμdef]; nlinarith
  have hγ := pPrime_pos hq'
  have hcoef : 1 / κ * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 = 1 / (κ * pPrime q) := by
    have : (q : ℝ) - 1 ≠ 0 := by linarith
    have : (q : ℝ) + 1 ≠ 0 := by linarith
    unfold pPrime; field_simp
  rw [hcoef] at hlog
  set x₀ := 1 / κ * Real.log (2 * n * μ ^ 2 / ε) with hx₀
  set x₁ := 1 / (κ * pPrime q) * Real.log (5.4 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / (((q : ℝ) - 1) ^ 2 * ε)) with hx₁
  have h0 : 0 ≤ x₀ := by
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε]; nlinarith [mul_le_mul hn' hμ (by norm_num) (by linarith)]
  have h1 : 0 ≤ x₁ := by
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    have hs : 0 < (q : ℝ) - 1 := by linarith
    rw [le_div_iff₀ (by positivity)]
    have ha : ((q : ℝ) - 1) ^ 2 * ε ≤ (q : ℝ) ^ 2 * 1 := by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (1 : ℝ) ≤ (n : ℝ) ^ 2) (sq_nonneg (q : ℝ))]
  have hceil : ⌈x₀⌉₊ + ⌈x₁⌉₊ ≤ R := by
    have a := Nat.ceil_lt_add_one h0
    have b := Nat.ceil_lt_add_one h1
    exact_mod_cast (by linarith : (⌈x₀⌉₊ : ℝ) + ⌈x₁⌉₊ ≤ R)
  have hκ1 : κ ≤ 1 := by
    have hRpos : 0 < R := by
      have : (0 : ℝ) < R := by linarith
      exact_mod_cast this
    obtain ⟨B, hB⟩ := exists_of_countBlocks_pos (hRpos.trans_le hR)
    exact hB.trans B.crossingRate_le_one
  have hgood : R ≤ countBlocks (fun B => B.CrossesJointly κ) Bs :=
    hR.trans (countBlocks_mono (fun _ hB => RandomSchedule.crossesJointly_of_le_crossingRate hB) Bs)
  have H : BlockRate n q κ := blockRate hq' hκ.le hκ1
  constructor
  · have hdev : chainDev n q κ R ≤ ε / 3 := chainDev_le hq' hn hκ hκ1 hε hε1 (by linarith)
    refine momentGe_of_kernel hn1 hq _ (fun S τ => onePartProb q S τ) (fun S σ τ h => ?_) (fun S hS τ => ?_)
      fun τ => ?_
    · exact onePartProb_mul_le (by linarith) S h
    · obtain ⟨k, hk⟩ := hS
      refine onePartProb_eq_zero _ hn (k := k) (fun e he => ?_) τ
      have := (Finset.mem_filter.1 hk).2 e he
      exact ⟨this.1.symm, this.2.symm⟩
    · have := one_sub_chainDev_le (q := (q : ℝ)) (by linarith) hn1 hκ1 H hgood τ
      linarith
  · obtain ⟨As, Cs, rfl, hA, hC⟩ := exists_split _ Bs _ _ (hceil.trans hgood)
    have hdev : chainDev n q κ ⌈x₁⌉₊ ≤ ε / 3 := chainDev_le hq' hn hκ hκ1 hε hε1 (Nat.le_ceil x₁)
    obtain ⟨hρ, hunt⟩ := untouched_le hμ hn hκ hκ1 hε hε1 (Nat.le_ceil x₀)
    have hkey := momentLe_append_of_kernel (q := q) hn1 hq (RandomSchedule.concat As) (RandomSchedule.concat Cs)
      (dev := ε / 3) (dev' := ε / 3) (by linarith)
      (fun σ τ h => (mean_schedKernel_le hq' hn hκ1 H hC h).trans
        (mul_le_mul_of_nonneg_right (by linarith) (BlockEquilibration.sectorWeight_pos (by linarith) τ).le))
      ((mean_twirlConst_pow_untouched_le hn hq hκ.le hκ1 As _ hA hρ).trans hunt)
    have hle := hkey.mono hn1 hq (by nlinarith : (1 + ε / 3) * (1 + ε / 3) ≤ 1 + ε)
    rw [momentLe_iff hn1 hq] at hle ⊢
    rwa [channel_concat_append]

/-- **The criterion for qubits**: `(10/κ) log (27 n²/ε) + 2` good blocks suffice. -/
theorem relativeCriterionQubit : RelativeCriterionQubit := by
  intro n hn κ ε Bs R hκ hε hε1 hR hlog
  refine relativeCriterion n 2 le_rfl hn κ ε Bs R hκ hε hε1 hR (le_trans ?_ hlog)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hmain : Real.log (162 * n / ε) + 9 * Real.log (21.6 * (n : ℝ) ^ 2 / ε) ≤
      10 * Real.log (27 * (n : ℝ) ^ 2 / ε) := by
    have h9 : (9 : ℝ) * Real.log (21.6 * (n : ℝ) ^ 2 / ε) = Real.log ((21.6 * (n : ℝ) ^ 2 / ε) ^ 9) := by
      rw [Real.log_pow]; norm_num
    have h10 : (10 : ℝ) * Real.log (27 * (n : ℝ) ^ 2 / ε) = Real.log ((27 * (n : ℝ) ^ 2 / ε) ^ 10) := by
      rw [Real.log_pow]; norm_num
    rw [h9, h10, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have hc : 162 * 21.6 ^ 9 * (n : ℝ) ^ 19 ≤ 27 ^ 10 * (n : ℝ) ^ 20 := by
      have hp : 0 < (n : ℝ) ^ 19 := by positivity
      rw [pow_succ (n : ℝ) 19]
      nlinarith [mul_le_mul_of_nonneg_left hn' hp.le]
    calc 162 * n / ε * (21.6 * (n : ℝ) ^ 2 / ε) ^ 9 = 162 * 21.6 ^ 9 * (n : ℝ) ^ 19 / ε ^ 10 := by
          field_simp
      _ ≤ 27 ^ 10 * (n : ℝ) ^ 20 / ε ^ 10 := by gcongr
      _ = _ := by field_simp
  have hm := mul_le_mul_of_nonneg_left hmain (one_div_pos.2 hκ).le
  have e1 : 2 * (n : ℝ) * (((2 : ℕ) : ℝ) ^ 2 * (((2 : ℕ) : ℝ) ^ 2 + 1) / 2 - 1) ^ 2 / ε = 162 * n / ε := by
    push_cast; ring
  have e2 : 5.4 * ((2 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 2 / ((((2 : ℕ) : ℝ) - 1) ^ 2 * ε) = 21.6 * (n : ℝ) ^ 2 / ε := by
    push_cast; norm_num
  have e3 : ((((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) - 1)) ^ 2 = 9 := by push_cast; norm_num
  rw [e1, e2, e3]
  have e4 : 10 / κ * Real.log (27 * (n : ℝ) ^ 2 / ε) = 1 / κ * (10 * Real.log (27 * (n : ℝ) ^ 2 / ε)) := by ring
  rw [e4]
  linarith

end StrongDesign

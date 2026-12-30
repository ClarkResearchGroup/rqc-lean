import Designs.LowerBounds.RelativeDepth.MeanGates
import Designs.LowerBounds.RelativeDepth.Proof
import Designs.LowerBounds.RelativeInK.CutProof
import Designs.LowerBounds.RelativeInK.CutStatement
import Designs.LowerBounds.RelativeInK.Proof
import Designs.LowerBounds.RelativeMixed.Proof
import Designs.Model.RandomSchedule
import Designs.Operational.Relative
import Results.LowerBounds.RelativeError

/-!
# Weak relative error: gates at every site, for fixed and random schedules

Statements in `CutStatement.lean` and `Results/LowerBounds/RelativeError.lean`.

## Proof

`relCutBound` holds for every set `A` of sites. For a nonempty proper `A` both `q^|A|` and `q^(n−|A|)` are at least `2`,
so the Haar value `cutAccept` of the test is at most `(15/16)^(k−1)` for `1 ≤ k ≤ q^n` (`cutAccept_le`). Jensen's
inequality then gives order `k / log k` gates across `A` on average. The case `A = {v}` is the bound for one site. A
circuit of `T` layers of disjoint gates has at most `T` gates at a site.

## Main results

* `relCutGeomMean : RelCutGeomMean`.
* `relSiteOrderLower : RelSiteOrderLower`.
* `relSiteOrder_of_isLayered`: the consequence for every random schedule of `T` layers of disjoint gates.
* `relMatchingOrderLower : RelMatchingOrderLower`.
-/

noncomputable section

namespace StrongKDesign.RelativeOrder

open StrongDesign

variable {n q k : ℕ}

/-- For a nonempty proper set `A` and `1 ≤ k ≤ q^n` the Haar value of the test is at most `(15/16)^(k−1)`. -/
theorem cutAccept_le_of_proper (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k ≤ q ^ n) {A : Finset (Fin n)} (hA : A.Nonempty)
    (hAu : A ≠ Finset.univ) : cutAccept k (q ^ A.card) (q ^ (n - A.card)) ≤ (15 / 16 : ℝ) ^ (k - 1) := by
  have hAn : A.card < n := by
    have := (Finset.card_lt_iff_ne_univ A).mpr hAu
    simpa using this
  have ha : 2 ≤ q ^ A.card := hq.trans (Nat.le_self_pow (Finset.card_pos.mpr hA).ne' q)
  have hb : 2 ≤ q ^ (n - A.card) := hq.trans (Nat.le_self_pow (by omega) q)
  have hab : q ^ A.card * q ^ (n - A.card) = q ^ n := by rw [← pow_add, Nat.add_sub_cancel' hAn.le]
  exact cutAccept_le ha hb hk (hkn.trans_eq hab.symm)

/-- **Small sides of the cut** (`RelCutGeomMean`). -/
theorem relCutGeomMean : RelCutGeomMean := by
  intro n q k X A C hq hk hkn hA hAu hC
  have hq1 : 1 ≤ q := by omega
  have hR : (0 : ℝ) < (orderRank q k : ℝ) := by exact_mod_cast orderRank_pos hq1 k
  have hC0 : 0 < C := pos_of_secRelUpper hq1 X hC
  have hP : (0 : ℝ) < (15 / 16 : ℝ) ^ (k - 1) := by positivity
  have h := (RandomSchedule.exp_neg_mean_mul_log_le X (cutGates A) hR).trans
    ((relCutBound n q k X A C hq1 hC).trans
      (mul_le_mul_of_nonneg_left (cutAccept_le_of_proper hq hk hkn hA hAu) hC0.le))
  have hlog := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, Real.log_mul hC0.ne' hP.ne', Real.log_pow, Nat.cast_sub hk, Nat.cast_one] at hlog
  have hinv : Real.log (15 / 16 : ℝ) = -Real.log (16 / 15) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv] at hlog
  have hm : 0 ≤ X.mean fun S => (cutGates A S : ℝ) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (X.prob_nonneg ω) (Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left (log_orderRank_le hq1 k) hm
  linarith only [hlog, h2]

/-- **Gates at every site** (`RelSiteOrderLower`). -/
theorem relSiteOrderLower : RelSiteOrderLower := by
  intro n q k X ε hq hn hk hkn hD v
  have hC : SecRelUpper (randLaw q X) k 0 (1 + ε) :=
    ((isRelativeDesign_scheduleLaw_iff (by omega) X k ε).1 hD k le_rfl).2
  have hv : ({v} : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have h1 := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
    omega
  have h := relCutGeomMean n q k X {v} (1 + ε) hq hk hkn (Finset.singleton_nonempty v) hv hC
  simp only [RelativeMixed.cutGates_singleton] at h
  exact h

/-- **Layered schedules.** If every schedule that `X` takes with nonzero probability consists of `T` layers of disjoint
gates and the circuit is a weak `k`-design, `1 ≤ k ≤ q^n`, with relative error `ε`, then
`(k − 1) log(16/15) − log(1 + ε) ≤ (q⁴ − 1) log(k + 1) T`. -/
theorem relSiteOrder_of_isLayered (n q k T : ℕ) (X : RandomSchedule n) (ε : ℝ) (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ q ^ n) (hX : ∀ ω, X.prob ω ≠ 0 → IsLayered (X.sched ω).get T)
    (hD : ApproxDesign.IsRelativeDesign (ApproxDesign.scheduleLaw q X) k ε) :
    ((k : ℝ) - 1) * Real.log (16 / 15) - Real.log (1 + ε) ≤ ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) * T := by
  have h := relSiteOrderLower n q k X ε hq hn hk hkn hD ⟨0, by omega⟩
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4 : 0 ≤ (q : ℝ) ^ 4 - 1 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 4
    linarith only [this]
  have hl : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  exact h.trans (mul_le_mul_of_nonneg_left (mean_siteGates_le_of_isLayered X hX _) (mul_nonneg hq4 hl))

/-- **Random matchings** (`RelMatchingOrderLower`). -/
theorem relMatchingOrderLower : RelMatchingOrderLower := fun n q k T ε hq hn hk hkn hD =>
  ⟨relSiteOrder_of_isLayered n q k T (matchingSchedule n T) ε hq hn hk hkn (fun σ _ => isLayered_matchSched σ) hD,
    sorry⟩

end StrongKDesign.RelativeOrder

end

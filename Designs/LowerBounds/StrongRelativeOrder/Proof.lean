import Designs.Graphs.EdgeWeight
import Designs.Graphs.GridDBrick
import Designs.LowerBounds.RelativeDepth.Proof
import Designs.LowerBounds.RelativeInK.CutProof
import Designs.LowerBounds.RelativeInK.Proof
import Designs.LowerBounds.RelativeMixed.Proof
import Designs.LowerBounds.StrongRelativeOrder.SiteTest
import Designs.LowerBounds.StrongRelativeOrder.Statement
import Designs.Model.RandomEdgeUniform
import Designs.Model.RandomSchedule
import Designs.Operational.Graph
import Designs.Operational.Relative
import Designs.Operational.Strong
import Designs.Strong.Additive.SecondMoments.Architectures
import Designs.Strong.Relative.BrickworkDesign
import Designs.Strong.Relative.BrickworkNorm

/-!
# Strong relative-error designs need order `n k / log k` gates at every site: proofs

Statements in `Statement.lean` and `Results/LowerBounds/StrongRelativeOrder.lean`.

## Proof

Let `F` be the test function of `SiteTest.lean` for the site `v`. `|F|^(2k)` is a quadratic form in the sector `(k, k)`,
its Haar average is at most `4^k k!`, and its average over a circuit without gates at `v` is `q^(2k(n−1))`.

* **Independent random edges.** With probability `(1 − c)^T` no gate acts on `v`, so
  `(1 − c)^T q^(2k(n−1)) ≤ C 4^k k!`. Take logarithms and use `(1 − c) log (1 − c) ≥ −c`.
* **Any schedule.** One Haar gate reduces the average of a nonnegative quadratic form in the sector `(k, k)` by at most a
  factor `R²`, `R = orderRank q k` (`RelativeOrder.posSemidef_orderRank_smul_gateCE_sub`). Hence the average of
  `|F|^(2k)` over a circuit with `T_v` gates at `v` is at least `R^(−2 T_v) q^(2k(n−1))` (`le_formAvg_siteVec`). This gives
  `strongRelStayBound`, and with Jensen's inequality and `log R ≤ (q⁴ − 1) log (k + 1)` the bounds on the mean of `T_v`.

## Main results

* `strongRelStayBound`, `strongRelOrderMean`, `strongRelFixedOrder`, `strongRelDepthOrder`: any schedule.
* `strongRelIidOrder`, `strongRelRandomPairsOrder`, `strongRelRandomEdgeOrder`: independent random edges.
* `le_strongOrderBound`: a simple lower bound for `strongOrderBound` when `4k ≤ q^(n−1)`.
* `strongRelOrder_matchings`, `strongRelOrder_chainBrickwork`, `strongRelOrder_gridBrickwork`: the depth bound for random
  perfect matchings and for brickwork in one and in `D` dimensions.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.StrongRelativeOrder

open StrongDesign
open ApproxDesign (circuitLaw randomEdgeLaw scheduleLaw integral_circuitLaw integral_randomEdgeLaw integral_scheduleLaw)

variable {n q : ℕ}

/-! ## Averages of the test over random circuits -/

section Averages

variable {β : Type*} [Fintype β]

theorem formAvg_randomEdgeLaw_cornerVec {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (T : ℕ) (i₀ i₁ : β → Reg n q) (k : ℕ) :
    formAvg (randomEdgeLaw q w T) (cornerVec i₀ i₁ k) =
      ∑ S : Fin T → Edge n, schedWeight w S * formAvg (circuitLaw q S) (cornerVec i₀ i₁ k) := by
  have hc := continuous_norm_cornerSum_pow i₀ i₁ (2 * k)
  rw [formAvg_cornerVec, integral_randomEdgeLaw hw T hc]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [formAvg_cornerVec, integral_circuitLaw S hc]

theorem formAvg_scheduleLaw_cornerVec (X : RandomSchedule n) (i₀ i₁ : β → Reg n q) (k : ℕ) :
    formAvg (scheduleLaw q X) (cornerVec i₀ i₁ k) =
      ∑ ω, X.prob ω * formAvg (circuitLaw q (X.sched ω).get) (cornerVec i₀ i₁ k) := by
  have hc := continuous_norm_cornerSum_pow i₀ i₁ (2 * k)
  rw [formAvg_cornerVec, integral_scheduleLaw X hc]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [formAvg_cornerVec, integral_circuitLaw (X.sched ω).get hc]

end Averages

/-- If a positive number is at most `C` times an average of the test, then `C > 0`. -/
theorem pos_of_le_mul_formAvg {p p' : ℕ} {ν : Measure (UG (Reg n q))} {z : PReg n q p p' × PReg n q p p' → ℂ}
    {a C : ℝ} (ha : 0 < a) (h : a ≤ C * formAvg ν z) : 0 < C :=
  pos_of_mul_pos_left (ha.trans_le h) (formAvg_nonneg ν z)

/-- A gate that does not cross `{v}` does not act on `v`. -/
theorem ne_of_not_cross {v : Fin n} {e : Edge n}
    (h : e.1.1 ∈ ({v} : Finset (Fin n)) ↔ e.1.2 ∈ ({v} : Finset (Fin n))) : e.1.1 ≠ v ∧ e.1.2 ≠ v := by
  rw [Finset.mem_singleton, Finset.mem_singleton] at h
  exact ⟨fun h1 => e.2 (h1.trans (h.1 h1).symm), fun h2 => e.2 ((h.2 h2).trans h2.symm)⟩

/-! ## Logarithms -/

theorem log_four_pow_mul_factorial_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (4 ^ k * (k.factorial : ℝ)) ≤ k * Real.log (4 * k) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have h2 : 4 ^ k * (k.factorial : ℝ) ≤ (4 * (k : ℝ)) ^ k := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 := Real.log_le_log (mul_pos (by positivity) hfac) h2
  rwa [Real.log_pow] at h3

/-- The logarithm of `x q^(2k(n−1)) ≤ C 4^k k!`. -/
theorem log_le_of_mul_le {k : ℕ} {x C : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : 1 ≤ k) (hx : 0 < x) (hC : 0 < C)
    (h : x * ((q : ℝ) ^ (n - 1)) ^ (2 * k) ≤ C * (4 ^ k * (k.factorial : ℝ))) :
    k * (2 * ((n : ℝ) - 1) * Real.log q - Real.log (4 * k)) - Real.log C ≤ -Real.log x := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hN : 0 < ((q : ℝ) ^ (n - 1)) ^ (2 * k) := pow_pos (pow_pos hq0 _) _
  have hF : 0 < 4 ^ k * (k.factorial : ℝ) := mul_pos (by positivity) (by exact_mod_cast k.factorial_pos)
  have h1 := Real.log_le_log (mul_pos hx hN) h
  have h2 : Real.log (((q : ℝ) ^ (n - 1)) ^ (2 * k)) = 2 * k * (((n : ℝ) - 1) * Real.log q) := by
    rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn, Nat.cast_one]
  rw [Real.log_mul hx.ne' hN.ne', Real.log_mul hC.ne' hF.ne', h2] at h1
  have h3 := log_four_pow_mul_factorial_le hk
  linarith only [h1, h3]

/-! ## Independent random edges -/

/-- With probability `(1 − cutW w {v})^T` no gate acts on `v`. -/
theorem pow_mul_le_formAvg_randomEdgeLaw (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    (T : ℕ) (v : Fin n) (k : ℕ) :
    (1 - cutW w {v}) ^ T * ((q : ℝ) ^ (n - 1)) ^ (2 * k) ≤ formAvg (randomEdgeLaw q w T) (siteVec hq v k) := by
  rw [siteVec, formAvg_randomEdgeLaw_cornerVec hw0, ← RelativeOrder.sum_uncrossed T w hw1 {v}, Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ => ?_
  split_ifs with hS
  · exact mul_le_mul_of_nonneg_left (formAvg_circuitLaw_siteVec hq S (fun t => ne_of_not_cross (hS t)) k).ge
      (schedWeight_nonneg w hw0 S)
  · rw [zero_mul]
    exact mul_nonneg (schedWeight_nonneg w hw0 S) (formAvg_nonneg _ _)

/-- **Independent random edges** (`StrongRelIidOrder`). -/
theorem strongRelIidOrder : StrongRelIidOrder := by
  intro n q k T w v C hq hk hw0 hw1 hC
  have hprob := ApproxDesign.isProbabilityMeasure_randomEdgeLaw (q := q) hw0 hw1 T
  have h := (pow_mul_le_formAvg_randomEdgeLaw hq hw0 hw1 T v k).trans
    (((isLawOf_randomEdgeLaw hw0 T).secRelUpper_iff k k C).1 hC (siteVec hq v k))
  rcases (cutW_le_one hw0 hw1 {v}).lt_or_eq with hlt | heq
  swap
  · rw [heq, sub_self, zero_mul, one_mul]
    exact Nat.cast_nonneg _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpos : 0 < 1 - cutW w {v} := sub_pos.mpr hlt
  have hpow : 0 < (1 - cutW w {v}) ^ T := pow_pos hpos T
  have hN : 0 < ((q : ℝ) ^ (n - 1)) ^ (2 * k) := pow_pos (pow_pos hq0 _) _
  have hC0 : 0 < C := pos_of_le_mul_formAvg (mul_pos hpow hN) h
  have hlog := log_le_of_mul_le hq (by have := v.2; omega) hk hpow hC0
    (h.trans (mul_le_mul_of_nonneg_left (formAvg_haar_siteVec_le hq v k) hC0.le))
  rw [Real.log_pow] at hlog
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : -cutW w {v} ≤ (1 - cutW w {v}) * Real.log (1 - cutW w {v}) := by
    have := mul_le_mul_of_nonneg_left h1 hpos.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hpos.ne', sub_sub_cancel_left] at this
  have h3 := mul_le_mul_of_nonneg_left hlog hpos.le
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) T)
  linear_combination h3 + h4

/-! ## Any schedule -/

/-- The gates of `l` that do not act on `v`. -/
def offSite (v : Fin n) (l : List (Edge n)) : List (Edge n) :=
  l.filter fun e => decide (e.1.1 ∈ ({v} : Finset (Fin n)) ↔ e.1.2 ∈ ({v} : Finset (Fin n)))

theorem offSite_get_ne (v : Fin n) (l : List (Edge n)) (t : Fin (offSite v l).length) :
    ((offSite v l).get t).1.1 ≠ v ∧ ((offSite v l).get t).1.2 ≠ v :=
  ne_of_not_cross (of_decide_eq_true (List.mem_filter.1 ((offSite v l).get_mem t)).2)

/-- **Removing the gates at `v`** increases the average of a quadratic form in the sector `(k, k)` by at most a factor
`orderRank q k ^ 2` for each gate. -/
theorem formAvg_offSite_le (v : Fin n) (l : List (Edge n)) {k : ℕ} (z : PReg n q k k × PReg n q k k → ℂ) :
    formAvg (circuitLaw q (offSite v l).get) z ≤
      ((orderRank q k : ℝ) ^ 2) ^ siteGates v l * formAvg (circuitLaw q l.get) z := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ((orderRank q k * orderRank q k : ℕ) : ℝ) ^ siteGates v l := ⟨_, rfl⟩
  have h : (R • measChoi k k (circuitLaw q l.get) - measChoi k k (circuitLaw q (offSite v l).get)).PosSemidef := by
    rw [measChoi_circuitLaw, measChoi_circuitLaw, hR, ← RelativeMixed.cutGates_singleton]
    exact RelativeOrder.posSemidef_pow_smul_chanList_sub (q := q) (p := k) (p' := k) (α := PReg n q k k) {v} l
      (posSemidef_bellOmega (PReg n q k k))
  have e1 : (R : ℂ) • measChoi k k (circuitLaw q l.get) = R • measChoi k k (circuitLaw q l.get) := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  have h1 := (ApproxDesign.posSemidef_sub_smul_iff (measChoi_isHermitian k k (circuitLaw q l.get))
    (measChoi_isHermitian k k (circuitLaw q (offSite v l).get)) R 1).1
    (by rw [Complex.ofReal_one, one_smul, e1]; exact h) z
  have e2 : R = ((orderRank q k : ℝ) ^ 2) ^ siteGates v l := by rw [hR, Nat.cast_mul, sq]
  rw [re_form_measChoi, re_form_measChoi, one_mul, e2] at h1
  exact h1

theorem orderRank_sq_pos (hq : 1 ≤ q) (k : ℕ) : (0 : ℝ) < (orderRank q k : ℝ) ^ 2 :=
  pow_pos (by exact_mod_cast RelativeOrder.orderRank_pos hq k) 2

/-- A circuit with `T_v` gates at `v` keeps at least the fraction `orderRank q k ^ (−2 T_v)` of the value of the test on
circuits without gates at `v`. -/
theorem le_formAvg_siteVec (hq : 2 ≤ q) (v : Fin n) (l : List (Edge n)) (k : ℕ) :
    (((orderRank q k : ℝ) ^ 2) ^ siteGates v l)⁻¹ * ((q : ℝ) ^ (n - 1)) ^ (2 * k) ≤
      formAvg (circuitLaw q l.get) (siteVec hq v k) := by
  have h := formAvg_offSite_le v l (siteVec hq v k)
  rw [formAvg_circuitLaw_siteVec hq (offSite v l).get (offSite_get_ne v l) k] at h
  have hR : (0 : ℝ) < ((orderRank q k : ℝ) ^ 2) ^ siteGates v l := pow_pos (orderRank_sq_pos (by omega) k) _
  rw [inv_mul_le_iff₀ hR]
  exact h

/-- The averages over a random schedule, before the Haar value is inserted. -/
theorem mean_mul_le_formAvg_haar {k : ℕ} (hq : 2 ≤ q) (v : Fin n) (X : RandomSchedule n) {C : ℝ}
    (hC : SecRelUpper (randLaw q X) k k C) :
    X.mean (fun S => (((orderRank q k : ℝ) ^ 2) ^ siteGates v S)⁻¹) * ((q : ℝ) ^ (n - 1)) ^ (2 * k) ≤
      C * formAvg (haar (Reg n q)) (siteVec hq v k) := by
  refine le_trans ?_ (((isLawOf_scheduleLaw X).secRelUpper_iff k k C).1 hC (siteVec hq v k))
  rw [siteVec, formAvg_scheduleLaw_cornerVec, StrongDesign.RandomSchedule.mean, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_formAvg_siteVec hq v (X.sched ω) k) (X.prob_nonneg ω)

/-- `orderRank(q, k)^(−2 𝔼 T_v)` is at most the mean of `orderRank(q, k)^(−2 T_v)`. -/
theorem exp_mean_le (hq : 1 ≤ q) (k : ℕ) (v : Fin n) (X : RandomSchedule n) :
    Real.exp (-((X.mean fun S => (siteGates v S : ℝ)) * Real.log ((orderRank q k : ℝ) ^ 2))) ≤
      X.mean fun S => (((orderRank q k : ℝ) ^ 2) ^ siteGates v S)⁻¹ :=
  RandomSchedule.exp_neg_mean_mul_log_le X (siteGates v) (orderRank_sq_pos hq k)

/-- The constant of the upper half of the relative error in the sector `(k, k)` is positive. -/
theorem pos_of_secRelUpper {k : ℕ} (hq : 2 ≤ q) (v : Fin n) (X : RandomSchedule n) {C : ℝ}
    (hC : SecRelUpper (randLaw q X) k k C) : 0 < C := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact pos_of_le_mul_formAvg
    (mul_pos ((Real.exp_pos _).trans_le (exp_mean_le (q := q) (by omega) k v X)) (pow_pos (pow_pos hq0 _) _))
    (mean_mul_le_formAvg_haar hq v X hC)

/-- The averages over a random schedule: `𝔼_X orderRank(q, k)^(−2 T_v) · q^(2k(n−1)) ≤ C 4^k k!`. -/
theorem mean_mul_le {k : ℕ} (hq : 2 ≤ q) (v : Fin n) (X : RandomSchedule n) {C : ℝ}
    (hC : SecRelUpper (randLaw q X) k k C) :
    X.mean (fun S => (((orderRank q k : ℝ) ^ 2) ^ siteGates v S)⁻¹) * ((q : ℝ) ^ (n - 1)) ^ (2 * k) ≤
      C * (4 ^ k * (k.factorial : ℝ)) :=
  (mean_mul_le_formAvg_haar hq v X hC).trans
    (mul_le_mul_of_nonneg_left (formAvg_haar_siteVec_le hq v k) (pos_of_secRelUpper hq v X hC).le)

/-- The denominator of `strongOrderBound` is positive. -/
theorem denom_pos {k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : 0 < 2 * ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq4 : 0 < (q : ℝ) ^ 4 - 1 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 4
    linarith only [this]
  exact mul_pos (mul_pos two_pos hq4) (Real.log_pos (by linarith only [hkR]))

/-- The expected number of gates at `v` is at least `strongOrderBound n q k C`. -/
theorem strongOrderBound_le_mean {k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (v : Fin n) (X : RandomSchedule n) {C : ℝ}
    (hC : SecRelUpper (randLaw q X) k k C) : strongOrderBound n q k C ≤ X.mean fun S => (siteGates v S : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hN : 0 < ((q : ℝ) ^ (n - 1)) ^ (2 * k) := pow_pos (pow_pos hq0 _) _
  have h := (mul_le_mul_of_nonneg_right (exp_mean_le (q := q) (by omega) k v X) hN.le).trans (mean_mul_le hq v X hC)
  have hlog := log_le_of_mul_le hq (by have := v.2; omega) hk (Real.exp_pos _) (pos_of_secRelUpper hq v X hC) h
  rw [Real.log_exp, neg_neg, Real.log_pow, Nat.cast_ofNat] at hlog
  have hm : 0 ≤ X.mean fun S => (siteGates v S : ℝ) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (X.prob_nonneg ω) (Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left (RelativeOrder.log_orderRank_le (q := q) (by omega) k) hm
  rw [strongOrderBound, div_le_iff₀ (denom_pos hq hk)]
  linarith only [hlog, h2]

/-- **Every site is touched** (`StrongRelStayBound`). -/
theorem strongRelStayBound : StrongRelStayBound := by
  intro n q k X v C hq hC
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hN : 0 < ((q : ℝ) ^ (n - 1)) ^ (2 * k) := pow_pos (pow_pos hq0 _) _
  rw [← mul_div_assoc, le_div_iff₀ hN]
  exact mean_mul_le hq v X hC

/-- **The expected number of gates at every site, and in total** (`StrongRelOrderMean`). -/
theorem strongRelOrderMean : StrongRelOrderMean := by
  intro n q k X C hq hk hC
  have hsite : ∀ v : Fin n, strongOrderBound n q k C ≤ X.mean fun S => (siteGates v S : ℝ) :=
    fun v => strongOrderBound_le_mean hq hk v X hC
  refine ⟨hsite, ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun v _ => hsite v
  have h2 : (fun S : List (Edge n) => ∑ v, (siteGates v S : ℝ)) = fun S => 2 * (S.length : ℝ) := by
    funext S
    exact_mod_cast RelativeMixed.sum_siteGates S
  rw [← X.mean_sum, h2, X.mean_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [h]

/-- **Uniformly random edges of a graph** (`StrongRelRandomEdgeOrder`). -/
theorem strongRelRandomEdgeOrder : StrongRelRandomEdgeOrder := by
  intro n q k T G _ v C hq hk hE hC
  have h := strongRelIidOrder n q k T (reW G) v C hq hk (reW_nonneg G) (RelativeOrder.sum_reW G hE) hC
  have hER : (0 : ℝ) < (reE G : ℝ) := by exact_mod_cast hE
  rw [RelativeOrder.cutW_reW] at h
  have h' := mul_le_mul_of_nonneg_left h hER.le
  have e1 : (reE G : ℝ) * (1 - (cutEdges G {v} : ℝ) / (reE G : ℝ)) = (reE G : ℝ) - cutEdges G {v} := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hER.ne']
  have e2 : (reE G : ℝ) * ((cutEdges G {v} : ℝ) / (reE G : ℝ)) = cutEdges G {v} := mul_div_cancel₀ _ hER.ne'
  rw [← mul_assoc, ← mul_assoc, e1, e2] at h'
  exact h'

end StrongKDesign.StrongRelativeOrder

/-! ## Designs -/

namespace StrongKDesign

open StrongDesign StrongRelativeOrder
open ApproxDesign (IsStrongRelativeDesign circuitLaw scheduleLaw)

/-- **Random pairs of sites** (`StrongRelRandomPairsOrder`). -/
theorem strongRelRandomPairsOrder : StrongRelRandomPairsOrder := by
  intro n q k t T ε hq hn hk ht hD
  have hw0 : ∀ e : Edge n, 0 ≤ unifW n e := ApproxDesign.unifW_nonneg hn
  have hC : SecRelUpper (iidLawW n q (unifW n) T) k k (1 + ε) :=
    ((isStrongRelativeDesign_randomEdgeLaw_iff (by omega) hw0 (sum_unifW hn) T t ε).1 hD k k (by omega)).2
  let v : Fin n := ⟨0, by omega⟩
  have h := strongRelIidOrder n q k T (unifW n) v (1 + ε) hq hk hw0 (sum_unifW hn) hC
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := (by linarith only [hnR] : (0 : ℝ) < n).ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := (by linarith only [hnR] : (0 : ℝ) < (n : ℝ) - 1).ne'
  have hc : cutW (unifW n) {v} = 2 / n := by
    rw [cutW_unifW hn, Finset.card_singleton, Nat.cast_one, div_eq_div_iff (mul_ne_zero hn0 hn1) hn0]
    ring
  rw [hc] at h
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have e1 : (n : ℝ) * (1 - 2 / n) = n - 2 := by rw [mul_sub, mul_one, mul_div_cancel₀ _ hn0]
  have e2 : (n : ℝ) * (2 / n) = 2 := mul_div_cancel₀ _ hn0
  rw [← mul_assoc, ← mul_assoc, e1, e2] at h'
  exact h'

/-- **Fixed circuits** (`StrongRelFixedOrder`). -/
theorem strongRelFixedOrder : StrongRelFixedOrder := by
  intro n q k t L S ε hq hk ht hD
  have hC : SecRelUpper (randLaw q (RandomSchedule.fixed (List.ofFn S))) k k (1 + ε) := by
    rw [randLaw_fixed]
    exact ((isStrongRelativeDesign_circuitLaw_iff (by omega) S t ε).1 hD k k (by omega)).2
  have h := strongRelOrderMean n q k _ (1 + ε) hq hk hC
  have hmean : ∀ f : List (Edge n) → ℝ, (RandomSchedule.fixed (List.ofFn S)).mean f = f (List.ofFn S) :=
    fun f => RandomSchedule.mean_eq_const _ fun _ _ => rfl
  simpa only [hmean, List.length_ofFn] using h

/-- **Depth** (`StrongRelDepthOrder`). -/
theorem strongRelDepthOrder : StrongRelDepthOrder := by
  intro n q k t T X ε hq hn hk ht hlay hD
  have hC : SecRelUpper (randLaw q X) k k (1 + ε) :=
    ((isStrongRelativeDesign_scheduleLaw_iff (by omega) X t ε).1 hD k k (by omega)).2
  let v : Fin n := ⟨0, by omega⟩
  refine (strongOrderBound_le_mean hq hk v X hC).trans ?_
  calc X.mean (fun S => (siteGates v S : ℝ)) = ∑ ω, X.prob ω * (siteGates v (X.sched ω) : ℝ) := rfl
    _ ≤ ∑ ω, X.prob ω * (T : ℝ) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases h0 : X.prob ω = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (siteGates_le_of_isLayered v (hlay ω h0)))
            (X.prob_nonneg ω)
    _ = T := by rw [← Finset.sum_mul, X.sum_prob, one_mul]

/-- **A simple form of the bound**: for `1 ≤ k ≤ q^(n−1)/4` it is at least
`(k (n−1) log q − log C) / (2 (q⁴ − 1) log (k + 1))`. -/
theorem le_strongOrderBound {n q k : ℕ} {C : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : 1 ≤ k) (h : 4 * k ≤ q ^ (n - 1)) :
    (k * (((n : ℝ) - 1) * Real.log q) - Real.log C) / (2 * ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1))
      ≤ strongOrderBound n q k C := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 4 * (k : ℝ) ≤ (q : ℝ) ^ (n - 1) := by exact_mod_cast h
  have h2 := Real.log_le_log (mul_pos four_pos hk0) h1
  rw [Real.log_pow, Nat.cast_sub hn, Nat.cast_one] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hk0.le
  unfold strongOrderBound
  refine div_le_div_of_nonneg_right ?_ (denom_pos hq hk).le
  linarith only [h3]

/-! ## Special circuits -/

/-- A fixed circuit of `T` layers of disjoint gates that is a strong `t`-design with relative error `ε` has
`T ≥ strongOrderBound n q k (1 + ε)`, for `1 ≤ k` and `2k ≤ t`. -/
theorem strongOrderBound_le_of_isLayered {n q k t L T : ℕ} {S : Fin L → Edge n} {ε : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (ht : 2 * k ≤ t) (hS : IsLayered S T) (hD : IsStrongRelativeDesign (circuitLaw q S) t ε) :
    strongOrderBound n q k (1 + ε) ≤ T := by
  obtain ⟨layers, h1, h2, h3⟩ := hS
  have hS' : IsLayered (List.ofFn S).get T := ⟨layers, h1, h2, (List.ofFn_get _).trans h3⟩
  let v : Fin n := ⟨0, by omega⟩
  exact ((strongRelFixedOrder n q k t L S ε hq hk ht hD).1 v).trans
    (Nat.cast_le.2 (siteGates_le_of_isLayered v hS'))

/-- `T` independent uniformly random perfect matchings that form a strong `t`-design with relative error `ε` have
`T ≥ strongOrderBound n q k (1 + ε)`, for `1 ≤ k` and `2k ≤ t`. -/
theorem strongRelOrder_matchings {n q k t T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : 1 ≤ k) (ht : 2 * k ≤ t)
    (hD : IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) t ε) : strongOrderBound n q k (1 + ε) ≤ T :=
  strongRelDepthOrder n q k t T (matchingSchedule n T) ε hq hn hk ht (fun ω _ => isLayered_matchSched ω) hD

/-- One-dimensional brickwork of depth `T` that is a strong `t`-design with relative error `ε` has
`T ≥ strongOrderBound n q k (1 + ε)`, for `1 ≤ k` and `2k ≤ t`. -/
theorem strongRelOrder_chainBrickwork {n q k t s T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (ht : 2 * k ≤ t) (hD : IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) t ε) :
    strongOrderBound n q k (1 + ε) ≤ T :=
  strongOrderBound_le_of_isLayered hq hn hk ht (isLayered_chainBrickwork n s T) hD

/-- Brickwork of depth `T` on the `D`-dimensional grid of side `L`, with any order `σ` of the layers. If it is a strong
`t`-design with relative error `ε`, then `T ≥ strongOrderBound (L^D) q k (1 + ε)`, for `1 ≤ k` and `2k ≤ t`. -/
theorem strongRelOrder_gridBrickwork {L D q k t T : ℕ} {σ : ℕ → Fin D × Fin 2} {ε : ℝ} (hq : 2 ≤ q) (hL : 1 ≤ L)
    (hk : 1 ≤ k) (ht : 2 * k ≤ t) (hD : IsStrongRelativeDesign (circuitLaw q (brickwork L D T σ).get) t ε) :
    strongOrderBound (L ^ D) q k (1 + ε) ≤ T :=
  strongOrderBound_le_of_isLayered hq (Nat.one_le_pow D L hL) hk ht
    (GridDBrick.brickwork_layered (List.ofFn_get _)) hD

end StrongKDesign

end

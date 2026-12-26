import Designs.LowerBounds.RelativeMixed.Proof
import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.TwoCopies.SupportCoupling.Coupling
import Designs.TwoCopies.VoterReduction.LightConeProof
import Designs.TwoCopies.VoterReduction.SupportChain

/-!
# A test for strong designs: the size of the support of an evolved one-site operator

Take a Pauli string `s₀` with support `{u}`. For every set of strings some experiment with the queries `U` and `U†`
accepts with the weight of `Uᴴ P_{s₀} U` on this set. Averaged over the circuit, the support of the evolved string follows
the support chain; under Haar the string is uniform on the nonzero strings. So for a strong design the two probabilities of
every event for the support differ by at most `ε`.

## Main results

* `mean_support_le`: for a strong design, the probability of an event for the support is at most `ε` plus its
  probability for a uniform nonzero string.
* `card_small_supp_le`: for a uniform nonzero string, the support has size at most `meanSize n q - θ` with probability at
  most `2 exp (-θ² / (8 n))`, where `meanSize n q = 1 + (1 - 1/q²) (n - 1)`.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.SharpLower

open Graphical MixedLower StrongKDesign

variable {n q : ℕ}

/-! ## The experiment -/

/-- **The test.** For a strong design, the probability that the support chain started from `{u}` ends in a set with the
property `φ` is at most `ε` plus the fraction of strings with this property (relative to the number of nonzero strings). -/
theorem mean_support_le [NeZero q] (hq : 2 ≤ q) {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (X : RandomSchedule n)
    (h : ApproxDesign.IsStrongDesign (ApproxDesign.scheduleLaw q X) k ε) (u : Fin n) (φ : Finset (Fin n) → Prop)
    [DecidablePred φ] :
    X.mean (fun S => suppEx q S fun f => if φ (f {u}) then 1 else 0) ≤
      ε + ((Finset.univ.filter fun s : PString n q => φ (supp s)).card : ℝ) / ((q : ℝ) ^ (2 * n) - 1) := by
  have hn : 1 ≤ n := by
    have := u.isLt
    omega
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hZ : 0 < (q : ℝ) ^ (2 * n) - 1 := sub_pos.2 (one_lt_pow₀ hq' (by omega))
  obtain ⟨l₀, hl⟩ : ∃ l : Fin q × Fin q, l ≠ 0 := by
    refine ⟨(⟨1, hq⟩, 0), fun h => ?_⟩
    have := congrArg (fun p : Fin q × Fin q => (p.1 : ℕ)) h
    simp at this
  obtain ⟨s₀, hs₀⟩ : ∃ s : PString n q, supp s = {u} := by
    refine ⟨Function.update 0 u l₀, ?_⟩
    ext x
    rw [mem_supp, Finset.mem_singleton]
    by_cases hx : x = u
    · rw [hx, Function.update_self]
      exact iff_of_true hl rfl
    · rw [Function.update_of_ne hx]
      exact iff_of_false (fun h => h rfl) hx
  have hs0 : s₀ ≠ 0 := by
    intro h0
    have h1 : u ∈ supp s₀ := by
      rw [hs₀]
      exact Finset.mem_singleton_self u
    rw [h0] at h1
    exact (mem_supp.1 h1) rfl
  set A : Finset (PString n q) := Finset.univ.filter fun s : PString n q => φ (supp s) with hA
  obtain ⟨x, hacc, hhaar⟩ := hasExp_fwd_adj hq hn s₀ A
  have hadv : X.advantage Query.fwd Query.adj x ≤ ε :=
    sErrLe_randLaw_two_iff.1 ((ApproxDesign.isStrongDesign_scheduleLaw_iff X 2 ε).1 (h.of_le hk))
      Query.fwd Query.adj _ x
  -- the circuit average
  have hS : ∀ S : List (Edge n), ∫ g, accept Query.fwd Query.adj x (circuit S.get g) ∂gateMeasure q S.length =
      suppEx q S fun f => if φ (f {u}) then 1 else 0 := by
    intro S
    have hc : ∀ s : PString n q, Continuous fun g : Fin S.length → UG (Fin q × Fin q) =>
        ‖pc (tw1 s₀ (circuit S.get g)) s‖ ^ 2 := by
      intro s
      have h1 : Continuous fun g : Fin S.length → UG (Fin q × Fin q) => tw1 s₀ (circuit S.get g) :=
        (continuous_tw1 s₀).comp (continuous_circuit S.get)
      refine Continuous.pow (Continuous.norm ?_) 2
      unfold pc
      exact continuous_const.mul (continuous_const.matrix_mul h1).matrix_trace
    calc ∫ g, accept Query.fwd Query.adj x (circuit S.get g) ∂gateMeasure q S.length
        = ∫ g, ∑ s ∈ A, ‖pc (tw1 s₀ (circuit S.get g)) s‖ ^ 2 ∂gateMeasure q S.length :=
          integral_congr_ae (Filter.Eventually.of_forall fun g => hacc _ (circuit_mem_unitary S.get g))
      _ = ∑ s ∈ A, ∫ g, ‖pc (tw1 s₀ (circuit S.get g)) s‖ ^ 2 ∂gateMeasure q S.length :=
          integral_finsetSum _ fun s _ => integrable_gate_of_continuous (hc s)
      _ = ∑ s ∈ A, circuitKernel S.get s₀ s :=
          Finset.sum_congr rfl fun s _ => RelativeMixed.integral_pc_sq hq S.get s₀ s
      _ = ∑ s : PString n q, circuitKernel S.get s₀ s * (if φ (supp s) then 1 else 0) := by
          rw [hA, Finset.sum_filter]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [mul_ite, mul_one, mul_zero]
      _ = ∑ T, suppKernel q S.get (supp s₀) T * (if φ T then 1 else 0) :=
          sum_circuitKernel_supp hq S.get s₀ fun T => if φ T then 1 else 0
      _ = suppEx q S fun f => if φ (f {u}) then 1 else 0 := by
          rw [hs₀]
          exact suppKernel_sum q S.get {u} fun T => if φ T then 1 else 0
  have hadv' : |X.mean (fun S => ∫ g, accept Query.fwd Query.adj x (circuit S.get g) ∂gateMeasure q S.length) -
      ∫ U, accept Query.fwd Query.adj x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q)| ≤ ε := hadv
  have e : (fun S : List (Edge n) =>
      ∫ g, accept Query.fwd Query.adj x (circuit S.get g) ∂gateMeasure q S.length) =
        fun S => suppEx q S fun f => if φ (f {u}) then 1 else 0 := funext hS
  rw [e, hhaar] at hadv'
  have h1 := (le_abs_self _).trans hadv'
  -- the Haar average
  have h2 : ∑ s ∈ A, haarKernel s₀ s ≤ (A.card : ℝ) / ((q : ℝ) ^ (2 * n) - 1) := by
    rw [div_eq_mul_one_div, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
    unfold haarKernel
    rw [ite_eq_right hs0]
    split_ifs
    exacts [(one_div_pos.2 hZ).le, le_rfl]
  linarith only [h1, h2]

/-! ## A uniform string -/

/-- The mean size of the support of a uniform nonzero string, up to an exponentially small error: `1 + (1 - 1/q²)(n - 1)`.
It is also the fixed point of the mean size under a gate on a random pair and under a random perfect matching. -/
def meanSize (n q : ℕ) : ℝ := 1 + (1 - 1 / (q : ℝ) ^ 2) * ((n : ℝ) - 1)

theorem exp_neg_le {l : ℝ} (hl : 0 ≤ l) : Real.exp (-l) ≤ 1 - l + l ^ 2 := by
  have h1 : 1 + l ≤ Real.exp l := by linarith only [Real.add_one_le_exp l]
  have h0 : 0 < 1 + l := by linarith only [hl]
  have h2 : (Real.exp l)⁻¹ ≤ (1 + l)⁻¹ := inv_anti₀ h0 h1
  have h3 : (1 + l)⁻¹ ≤ 1 - l + l ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ h0]
    have h4 : (1 - l + l ^ 2) * (1 + l) = 1 + l ^ 3 := by ring
    rw [h4]
    linarith only [pow_nonneg hl 3]
  rw [Real.exp_neg]
  exact h2.trans h3

/-- The generating function of the size of the support. -/
theorem sum_pow_card_supp [NeZero q] (x : ℝ) :
    ∑ s : PString n q, x ^ (supp s).card = (((q : ℝ) ^ 2 - 1) * x + 1) ^ n := by
  have h := Fin.sum_pow_mul_eq_add_pow (n := n) (((q : ℝ) ^ 2 - 1) * x) 1
  simp only [one_pow, mul_one] at h
  rw [← h]
  refine (sum_supp (q := q) fun T : Finset (Fin n) => x ^ T.card).trans ?_
  exact Finset.sum_congr rfl fun T _ => (mul_pow _ _ _).symm

/-- **Chernoff bound** for the size of the support of a uniform string. -/
theorem card_small_supp_le [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) {θ : ℝ} (hθ : 1 ≤ θ) :
    ((Finset.univ.filter fun s : PString n q => ((supp s).card : ℝ) ≤ meanSize n q - θ).card : ℝ) /
      ((q : ℝ) ^ (2 * n) - 1) ≤ 2 * Real.exp (-(θ ^ 2 / (8 * n))) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (n : ℝ) ≠ 0 := hn0.ne'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ 2 := ⟨_, rfl⟩
  have hQ4 : 4 ≤ Q := by
    rw [hQ]
    nlinarith only [hq']
  have hQ0 : 0 < Q := by linarith only [hQ4]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - 1 / Q := ⟨_, rfl⟩
  have hQa : Q * a = Q - 1 := by
    rw [ha, mul_sub, mul_one, mul_one_div_cancel hQ0.ne']
  have ha1 : 1 - a ≤ 1 / 4 := by
    have : 1 / Q ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hQ4
    linarith only [this, ha]
  have ha2 : a ≤ 1 := by
    have : 0 < 1 / Q := one_div_pos.2 hQ0
    linarith only [this, ha]
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = θ / (2 * n) := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by
    rw [hl]
    exact div_nonneg (by linarith only [hθ]) (by linarith only [hn0])
  have hln : (n : ℝ) * l = θ / 2 := by
    rw [hl, ← mul_div_assoc, div_eq_div_iff (mul_pos two_pos hn0).ne' two_ne_zero]
    ring
  have hlt : θ ^ 2 / (8 * n) = l * θ / 4 := by
    have h1 : (8 * n : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hn1
    have h2 : (2 * n * 4 : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hn1) (by norm_num)
    rw [hl, div_mul_eq_mul_div, div_div, div_eq_div_iff h1 h2]
    ring
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = meanSize n q - θ := ⟨_, rfl⟩
  have ht' : t = 1 + a * ((n : ℝ) - 1) - θ := by
    rw [ht, meanSize, ha, hQ]
  rw [← ht]
  -- Markov's inequality for the exponential
  have h1 : ((Finset.univ.filter fun s : PString n q => ((supp s).card : ℝ) ≤ t).card : ℝ) ≤
      ∑ s : PString n q, Real.exp (l * t) * Real.exp (-l) ^ (supp s).card := by
    rw [← Finset.sum_boole]
    refine Finset.sum_le_sum fun s _ => ?_
    have e : Real.exp (l * t) * Real.exp (-l) ^ (supp s).card = Real.exp (l * (t - (supp s).card)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    split_ifs with h
    · exact Real.one_le_exp (mul_nonneg hl0 (sub_nonneg.2 h))
    · exact (Real.exp_pos _).le
  rw [← Finset.mul_sum, sum_pow_card_supp, ← hQ] at h1
  -- the generating function
  have h2 : (Q - 1) * Real.exp (-l) + 1 ≤ Q * Real.exp (-(a * (l - l ^ 2))) := by
    have h3 : (Q - 1) * Real.exp (-l) ≤ (Q - 1) * (1 - l + l ^ 2) :=
      mul_le_mul_of_nonneg_left (exp_neg_le hl0) (by linarith only [hQ4])
    have h4 : (Q - 1) * (1 - l + l ^ 2) + 1 = Q * (1 - a * (l - l ^ 2)) := by
      linear_combination (l - l ^ 2) * hQa
    have h5 : Q * (1 - a * (l - l ^ 2)) ≤ Q * Real.exp (-(a * (l - l ^ 2))) :=
      mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) hQ0.le
    linarith only [h3, h4, h5]
  have h3 : ((Q - 1) * Real.exp (-l) + 1) ^ n ≤ Q ^ n * Real.exp (n * -(a * (l - l ^ 2))) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    refine pow_le_pow_left₀ ?_ h2 n
    have := mul_nonneg (show 0 ≤ Q - 1 by linarith only [hQ4]) (Real.exp_pos (-l)).le
    linarith only [this]
  -- the exponent
  have h4 : l * t + n * -(a * (l - l ^ 2)) ≤ -(θ ^ 2 / (8 * n)) := by
    rw [hlt, ht']
    have g1 := mul_le_mul_of_nonneg_left ha1 hl0
    have g2 : a * ((n : ℝ) * l * l) ≤ 1 * ((n : ℝ) * l * l) :=
      mul_le_mul_of_nonneg_right ha2 (mul_nonneg (mul_nonneg hn0.le hl0) hl0)
    have g3 := mul_le_mul_of_nonneg_left hθ hl0
    have g4 : (n : ℝ) * l * l = θ / 2 * l := by rw [hln]
    have g5 : l * (1 + a * ((n : ℝ) - 1) - θ) + n * -(a * (l - l ^ 2)) =
        l * (1 - a) - l * θ + a * ((n : ℝ) * l * l) := by ring
    rw [g5]
    linarith only [g1, g2, g3, g4]
  have h5 : ((Finset.univ.filter fun s : PString n q => ((supp s).card : ℝ) ≤ t).card : ℝ) ≤
      Q ^ n * Real.exp (-(θ ^ 2 / (8 * n))) := by
    refine h1.trans ((mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_)
    have e : Real.exp (l * t) * (Q ^ n * Real.exp (n * -(a * (l - l ^ 2)))) =
        Q ^ n * Real.exp (l * t + n * -(a * (l - l ^ 2))) := by
      rw [Real.exp_add]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) (pow_nonneg hQ0.le n)
  have hQn : 2 ≤ Q ^ n := by
    have h6 : Q ^ 1 ≤ Q ^ n := pow_le_pow_right₀ (by linarith only [hQ4]) hn
    rw [pow_one] at h6
    linarith only [h6, hQ4]
  have hpow : (q : ℝ) ^ (2 * n) = Q ^ n := by rw [hQ, pow_mul]
  rw [hpow, div_le_iff₀ (by linarith only [hQn])]
  refine h5.trans ?_
  have h7 : Q ^ n ≤ 2 * (Q ^ n - 1) := by linarith only [hQn]
  have h8 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-(θ ^ 2 / (8 * n)))).le
  linarith only [h8]

end StrongDesign.SharpLower

end

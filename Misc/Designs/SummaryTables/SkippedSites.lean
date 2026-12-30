import Designs.LowerBounds.AdditiveInK.Proof
import Designs.LowerBounds.WeakRelative.Proof
import Designs.Operational.AdditiveFromRelative
import Designs.Operational.Coherent.Doubling
import Designs.Strong.Relative.BrickworkNorm
import Designs.TwoCopies.Criteria.ScheduleAverages

/-!
# Weak relative error: lower bounds for circuits that may leave sites without a gate

`RelativeGatesLowerSharp` and `RelativeDepthLowerSharp` (`Results/LowerBounds/WeakRelativeError.lean`) assume that every
site has a gate in every schedule. Here a random circuit may skip sites. The leading terms are the same, for qubits
`0.55 n log (n/ε)` gates and `1.09 log (n/ε)` layers.

* `RelativeGatesLowerAll`: the expected number of gates.
* `RelativeDepthLowerAll`: the depth.

**Proof.** More gates at the end do not increase the relative error (`isRelativeDesign_append`). One layer of brickwork
gives every site a gate if `n` is even, two layers if `n` is odd. The bounds for circuits that touch every site apply to
the longer circuit.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign scheduleLaw)

/-- **Every circuit, number of gates.** Let the circuit with the random schedule `X` on `n ≥ 2` sites be a weak
`k`-design, `k ≥ 2`, with relative error `ε`, where `ρ^n ≤ ε ≤ 1` and `ρ² = 1 − ((q − 1)/(q + 1))⁴`. Then the expected
number of gates is at least `(n/2) ((log (n/ε) − log (3 (q + 1)/(q − 1))) / log ((q² + 1)/2) − c)`, with `c = 1` for even
and `c = 2` for odd `n`. Sites without a gate are allowed. -/
def RelativeGatesLowerAll : Prop :=
  ∀ (n q k : ℕ) (X : RandomSchedule n) (ε : ℝ), 2 ≤ q → 2 ≤ n → 2 ≤ k → ε ≤ 1 →
    Real.sqrt (1 - (((q : ℝ) - 1) / (q + 1)) ^ 4) ^ n ≤ ε →
    IsRelativeDesign (scheduleLaw q X) k ε →
      (n : ℝ) / 2 * ((Real.log (n / ε) - Real.log (3 * ((q : ℝ) + 1) / ((q : ℝ) - 1))) /
        Real.log (((q : ℝ) ^ 2 + 1) / 2) - ((1 + n % 2 : ℕ) : ℝ)) ≤ X.mean fun S => (S.length : ℝ)

/-- **Every circuit, depth.** If the circuit of `RelativeGatesLowerAll` consists of `T` layers of disjoint gates, then
`T ≥ (log (n/ε) − log (3 (q + 1)/(q − 1))) / log ((q² + 1)/2) − c`, with `c = 1` for even and `c = 2` for odd `n`. Sites
without a gate are allowed. -/
def RelativeDepthLowerAll : Prop :=
  ∀ (n q k T : ℕ) (X : RandomSchedule n) (ε : ℝ), 2 ≤ q → 2 ≤ n → 2 ≤ k →
    (∀ ω, X.prob ω ≠ 0 → IsLayered (X.sched ω).get T) → ε ≤ 1 →
    Real.sqrt (1 - (((q : ℝ) - 1) / (q + 1)) ^ 4) ^ n ≤ ε →
    IsRelativeDesign (scheduleLaw q X) k ε →
      (Real.log (n / ε) - Real.log (3 * ((q : ℝ) + 1) / ((q : ℝ) - 1))) / Real.log (((q : ℝ) ^ 2 + 1) / 2) -
        ((1 + n % 2 : ℕ) : ℝ) ≤ T

variable {n q : ℕ}

/-- **More gates at the end do not increase the relative error.** -/
theorem isRelativeDesign_append (hq : 1 ≤ q) (X Y : RandomSchedule n) {t : ℕ} {ε : ℝ}
    (h : IsRelativeDesign (scheduleLaw q X) t ε) : IsRelativeDesign (scheduleLaw q (X.append Y)) t ε := by
  have : Nonempty (Reg n q) := ⟨fun _ => ⟨0, hq⟩⟩
  have : NeZero q := ⟨by omega⟩
  have h' := h.mconv_left (scheduleLaw q Y)
  refine ⟨inferInstance, fun x hx o => ?_⟩
  have hrun : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => x.run U := by
    refine ApproxDesign.continuous_foldl (fun k => ?_) continuous_const
    have hA : Continuous fun p : Matrix (Reg n q) (Reg n q) ℂ × Matrix (Reg n q × x.Memory) (Reg n q × x.Memory) ℂ =>
        (x.query k).apply p.1 ⊗ₖ (1 : Matrix x.Memory x.Memory ℂ) :=
      continuous_matrix fun _ _ => (((x.query k).continuous_apply.comp continuous_fst).matrix_elem _ _).mul
        continuous_const
    have hK : Continuous fun p : Matrix (Reg n q) (Reg n q) ℂ × Matrix (Reg n q × x.Memory) (Reg n q × x.Memory) ℂ =>
        ∑ j, x.K k j * p.2 * (x.K k j)ᴴ :=
      continuous_finsetSum _ fun _ _ => (continuous_const.matrix_mul continuous_snd).matrix_mul continuous_const
    exact (hA.matrix_mul hK).matrix_mul hA.matrix_conjTranspose
  have hf : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => (x.M o * x.run U).trace.re :=
    Complex.continuous_re.comp (continuous_const.matrix_mul hrun).matrix_trace
  have hf' : Continuous fun U : UG (Reg n q) => (x.M o * x.run (U : Matrix (Reg n q) (Reg n q) ℂ)).trace.re :=
    hf.comp continuous_subtype_val
  have e : x.prob (scheduleLaw q (X.append Y)) o = x.prob (scheduleLaw q Y ∗ₘ scheduleLaw q X) o := by
    refine (ApproxDesign.integral_scheduleLaw_append X Y hf).trans ?_
    unfold ApproxDesign.Experiment.prob
    rw [Measure.mconv, integral_map measurable_mul.aemeasurable hf'.aestronglyMeasurable, ← integral_prod_swap]
    rfl
  rw [e]
  exact h'.2 x hx o

/-- One layer of brickwork gives every site a gate if `n` is even, two layers if `n` is odd. -/
theorem exists_mem_chainBrickwork (hn : 2 ≤ n) (v : Fin n) :
    ∃ e ∈ chainBrickwork n 0 (1 + n % 2), e.1.1 = v ∨ e.1.2 = v := by
  have key : ∀ i : Fin (n - 1), i.1 % 2 < 1 + n % 2 → pathEdge n i ∈ chainBrickwork n 0 (1 + n % 2) := by
    intro i hi
    refine List.mem_flatMap.2 ⟨i.1 % 2, List.mem_range.2 hi, ?_⟩
    refine List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, rfl⟩
    simp only [decide_eq_true_eq]
    omega
  have hv := v.isLt
  by_cases h : v.1 % 2 = 0 ∧ v.1 < n - 1
  · refine ⟨_, key ⟨v.1, h.2⟩ ?_, Or.inl (Fin.ext rfl)⟩
    change v.1 % 2 < 1 + n % 2
    omega
  · refine ⟨_, key ⟨v.1 - 1, by omega⟩ ?_, Or.inr (Fin.ext ?_)⟩
    · change (v.1 - 1) % 2 < 1 + n % 2
      omega
    · change v.1 - 1 + 1 = v.1
      omega

/-- **Every circuit, number of gates.** -/
theorem relativeGatesLowerAll : RelativeGatesLowerAll := by
  intro n q k X ε hq hn hk hε1 hρ h
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε0 : 0 < ε := WeakRelativeLower.relEps_pos hq' hρ
  have hD : (2 : ℝ) < (q : ℝ) ^ 2 + 1 := by nlinarith only [hq']
  have hb : 1 < ((q : ℝ) ^ 2 + 1) / 2 := (one_lt_div two_pos).2 hD
  have hb0 : 0 < ((q : ℝ) ^ 2 + 1) / 2 := by linarith only [hb]
  have h1 := relativeGatesLowerSharp n q k (X.append (RandomSchedule.fixed (chainBrickwork n 0 (1 + n % 2)))) ε hq
    (by omega) hk (fun ω _ v => by
      obtain ⟨e, he, hv⟩ := exists_mem_chainBrickwork hn v
      have hmem : e ∈ X.sched ω.1 ++ chainBrickwork n 0 (1 + n % 2) := List.mem_append_right _ he
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
      refine ⟨i, ?_⟩
      change ((X.sched ω.1 ++ chainBrickwork n 0 (1 + n % 2)).get i).1.1 = v ∨
        ((X.sched ω.1 ++ chainBrickwork n 0 (1 + n % 2)).get i).1.2 = v
      rw [hi]
      exact hv) hε1 hρ (isRelativeDesign_append (by omega) X _ h)
  -- the number of gates of the longer circuit
  have hmean : ((X.append (RandomSchedule.fixed (chainBrickwork n 0 (1 + n % 2)))).mean fun S => (S.length : ℝ)) =
      (X.mean fun S => (S.length : ℝ)) + ((chainBrickwork n 0 (1 + n % 2)).length : ℝ) := by
    rw [RandomSchedule.mean_append]
    simp only [RandomSchedule.mean_fixed, List.length_append, Nat.cast_add]
    rw [X.mean_add, X.mean_const]
  rw [hmean] at h1
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = X.mean fun S => (S.length : ℝ) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = ((chainBrickwork n 0 (1 + n % 2)).length : ℝ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((1 + n % 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hlc : 2 * l ≤ c * n := by
    rw [hl, hc]
    exact_mod_cast OrderLower.two_mul_card_le_of_isLayered (isLayered_chainBrickwork n 0 (1 + n % 2))
  rw [← hm, ← hl] at h1
  rw [← hm, ← hc]
  have hu : 2 / ((q : ℝ) ^ 2 + 1) = (((q : ℝ) ^ 2 + 1) / 2)⁻¹ := (inv_div _ _).symm
  rw [hu, Real.inv_rpow hb0.le] at h1
  have h2 := WeakRelativeLower.log_sub_log_le hq' hn' hε0 (Real.rpow_pos_of_pos hb0 _) h1
  rw [Real.log_rpow hb0] at h2
  have h3 := (div_le_iff₀ (Real.log_pos hb)).2 h2
  have h4 : 2 * (m + l) / n ≤ 2 * m / n + c := by
    rw [mul_add, add_div]
    have h5 : 2 * l / n ≤ c := (div_le_iff₀ hn').2 hlc
    linarith only [h5]
  have h6 : (n : ℝ) / 2 * (2 * m / n) = m := by
    field_simp
  calc (n : ℝ) / 2 * ((Real.log (n / ε) - Real.log (3 * ((q : ℝ) + 1) / ((q : ℝ) - 1))) /
        Real.log (((q : ℝ) ^ 2 + 1) / 2) - c) ≤ n / 2 * (2 * m / n) :=
        mul_le_mul_of_nonneg_left (by linarith only [h3, h4]) (by linarith only [hn'])
    _ = m := h6

/-- **Every circuit, depth.** -/
theorem relativeDepthLowerAll : RelativeDepthLowerAll := by
  intro n q k T X ε hq hn hk hT hε1 hρ h
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := relativeGatesLowerAll n q k X ε hq hn hk hε1 hρ h
  -- `T` layers have at most `n T / 2` gates
  have h2 : (X.mean fun S => (S.length : ℝ)) ≤ n / 2 * T := by
    have e : (X.mean fun _ => (n : ℝ) / 2 * T) = n / 2 * T := X.mean_const _
    rw [← e]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h0 : X.prob ω = 0
    · simp only [h0, zero_mul, le_refl]
    · refine mul_le_mul_of_nonneg_left ?_ (X.prob_nonneg ω)
      have h3 : 2 * ((X.sched ω).length : ℝ) ≤ (T : ℝ) * n := by
        exact_mod_cast OrderLower.two_mul_card_le_of_isLayered (hT ω h0)
      change ((X.sched ω).length : ℝ) ≤ (n : ℝ) / 2 * T
      linarith only [h3]
  exact le_of_mul_le_mul_left (h1.trans h2) (by linarith only [hn'])

end StrongKDesign

end

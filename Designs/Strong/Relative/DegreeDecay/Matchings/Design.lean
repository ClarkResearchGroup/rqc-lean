import Designs.Strong.Additive.HigherMoments.Matchings.Law
import Designs.Strong.Relative.DegreeDecay.Matchings.LayerNorm
import Designs.Strong.Relative.DegreeDecay.Theorem19

/-!
# Random matchings of qubits: strong relative error in depth of order `n k / log k`

* `groupTwirl_scheduleLaw`: the average over a random schedule is the average over the schedules of the averages over
  their circuits;
* `groupTwirl_matchingSchedule`: for `T` independent random matchings it is the `T`-th power of `matchMean`;
* `exists_strongRelMatching_of_degreeDecay`: if two brickwork layers have norm at most `C (1 + j)^(-c)` on traceless
  operators on `j` copies (`BrickworkDegreeDecay q C c`), then `K (n k / log (1 + min n k) + log (1/ε))` random matchings
  form a strong `k`-design with relative error `ε`;
* **`strongRelMatchingQubits : StrongRelMatchingQubits`**: the case of qubits, where `Theorem19` gives the hypothesis.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign hiding Experiment
open ApproxDesign (IsStrongRelativeDesign circuitLaw scheduleLaw)
open Rqc (tpowι tpowRepι groupTwirl)
open Rqc.Weingarten (IsTraceless)

namespace PermSpaces

variable {n q : ℕ}

/-! ## The average over a random schedule -/

theorem groupTwirl_scheduleLaw (j : ℕ) (S : RandomSchedule n) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    groupTwirl (scheduleLaw q S) (tpowRepι j (Reg n q)) X =
      ∑ ω, ((S.prob ω : ℝ) : ℂ) • (S.sched ω).foldl (fun Y e => edgeTwirlR q j e Y) X := by
  ext I J
  have hcont := (Rqc.continuous_conj_rep (tpowRepι j (Reg n q)) X).matrix_elem I J
  have hint : ∀ ω, Integrable (fun U : UG (Reg n q) => ((tpowRepι j (Reg n q) U : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) * X *
      (tpowRepι j (Reg n q) U : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ)ᴴ) I J) (circuitLaw q (S.sched ω).get) :=
    fun ω => Rqc.integrable_of_cont hcont
  rw [Matrix.sum_apply]
  show ∫ U : UG (Reg n q), ((tpowRepι j (Reg n q) U : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) * X *
      (tpowRepι j (Reg n q) U : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ)ᴴ) I J ∂scheduleLaw q S = _
  rw [scheduleLaw, integral_finsetSum_measure fun ω _ => (hint ω).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (S.prob_nonneg ω), Matrix.smul_apply, ← groupTwirl_circuitLaw,
    Complex.real_smul, smul_eq_mul]
  rfl

/-- The sum over all sequences of `T` matchings is the `T`-th power of the sum over one matching. -/
theorem sum_foldl_matchSched (j T : ℕ) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    ∑ σ : Fin T → Equiv.Perm (Fin n), (matchSched σ).foldl (fun Y e => edgeTwirlR q j e Y) X =
      (matchSum q j n ^ T) X := by
  induction T generalizing X with
  | zero =>
    rw [Fintype.sum_unique, pow_zero]
    rfl
  | succ T ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (T + 1) => Equiv.Perm (Fin n)), Fintype.sum_prod_type, pow_succ,
      Module.End.mul_apply, matchSum_apply, map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← ih]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [matchSched_succ, List.foldl_append]
    show (matchSched σ).foldl (fun Y e => edgeTwirlR q j e Y) ((matchLayer τ).foldl (fun Y e => edgeTwirlR q j e Y) X) = _
    rw [foldl_matchLayer]

/-- **The average over `T` independent random matchings** is the `T`-th power of the average over one. -/
theorem groupTwirl_matchingSchedule (j T : ℕ) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    groupTwirl (scheduleLaw q (matchingSchedule n T)) (tpowRepι j (Reg n q)) X = (matchMean q j n ^ T) X := by
  have hcard : (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ ^ T := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]
  rw [groupTwirl_scheduleLaw]
  show ∑ σ : Fin T → Equiv.Perm (Fin n), (((Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ : ℝ) : ℂ) •
    (matchSched σ).foldl (fun Y e => edgeTwirlR q j e Y) X = _
  rw [← Finset.smul_sum, sum_foldl_matchSched, matchMean, smul_pow, LinearMap.smul_apply, hcard, Complex.ofReal_pow]

theorem hsN_pow_matchMean_le {j : ℕ} {β : ℝ}
    (h : ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ, IsTraceless X → hsN (matchMean q j n X) ≤ β ^ 2 * hsN X)
    (T : ℕ) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X) :
    hsN ((matchMean q j n ^ T) X) ≤ (β ^ T) ^ 2 * hsN X := by
  induction T generalizing X with
  | zero =>
    rw [pow_zero, pow_zero, one_pow, one_mul]
    exact le_rfl
  | succ T ih =>
    rw [pow_succ, Module.End.mul_apply]
    refine (ih (isTraceless_matchMean hX)).trans ((mul_le_mul_of_nonneg_left (h X hX) (sq_nonneg _)).trans
      (le_of_eq ?_))
    ring

/-! ## The number of layers -/

/-- `j log (1 + min n k) ≤ k log (1 + min n j)` for `1 ≤ j ≤ k`. -/
theorem mul_log_min_le {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (n : ℕ) :
    (j : ℝ) * Real.log (1 + ((min n k : ℕ) : ℝ)) ≤ k * Real.log (1 + ((min n j : ℕ) : ℝ)) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  rcases le_total n j with h | h
  · rw [min_eq_left h, min_eq_left (h.trans hjk)]
    exact mul_le_mul_of_nonneg_right hjk'
      (Real.log_nonneg (by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  · rw [min_eq_right h]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hj0.le)
      (mul_log_one_add_le hj0 hjk')
    have : ((min n k : ℕ) : ℝ) ≤ k := by exact_mod_cast min_le_right n k
    linarith only [this]

/-- **Strong relative-error designs from random matchings and the decay with the number of copies.** -/
theorem exists_strongRelMatching_of_degreeDecay {C a : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (ha : 0 < a)
    (hdec : BrickworkDegreeDecay q C a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n k T : ℕ) (ε : ℝ), 2 ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
      K * (n * k / Real.log (1 + ((min n k : ℕ) : ℝ)) + Real.log (1 / ε)) ≤ T →
      IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε := by
  obtain ⟨g, C', a', hg, hC', ha', hbound⟩ := exists_matchMean_bound hq hC ha hdec
  have hr : 0 < decayRate g C' a' := decayRate_pos hg hC' ha'
  have hQ : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  refine ⟨5 * Real.log q / decayRate g C' a' + 1 / g, by positivity, fun n k T ε hn hk hε hε1 hT => ?_⟩
  have hmin : (0 : ℝ) < ((min n k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < min n k)
  have hL : 0 < Real.log (1 + ((min n k : ℕ) : ℝ)) := Real.log_pos (by linarith only [hmin])
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hT' : 5 * (n * k * Real.log q) / (decayRate g C' a' * Real.log (1 + ((min n k : ℕ) : ℝ))) +
      Real.log (1 / ε) / g ≤ T := by
    refine le_trans ?_ hT
    have e1 : 5 * (n * k * Real.log q) / (decayRate g C' a' * Real.log (1 + ((min n k : ℕ) : ℝ))) =
        5 * Real.log q / decayRate g C' a' * (n * k / Real.log (1 + ((min n k : ℕ) : ℝ))) := by
      rw [div_mul_div_comm]
      ring
    rw [e1, div_eq_mul_one_div (Real.log (1 / ε)) g]
    have h1 : 0 ≤ 5 * Real.log q / decayRate g C' a' * Real.log (1 / ε) := by positivity
    have h2 : 0 ≤ 1 / g * (n * k / Real.log (1 + ((min n k : ℕ) : ℝ))) := by positivity
    linarith only [h1, h2]
  choose β hβ0 hβ1 hβ2 hβ using fun (j : ℕ) (hj : 1 ≤ j) => hbound n j hn hj
  let b : ℕ → ℝ := fun j => if hj : 1 ≤ j then β j hj else 0
  have hb : ∀ j (hj : 1 ≤ j), b j = β j hj := fun j hj => by simp [b, hj]
  refine isStrongRelativeDesign_of_isTraceless_bound (c := fun j => b j ^ T) (by omega)
    (fun j hj _ => by
      rw [hb j hj]
      exact pow_nonneg (hβ0 j hj) T)
    (fun j hj _ X hX => by
      rw [hb j hj, groupTwirl_matchingSchedule]
      exact hsN_pow_matchMean_le (hβ j hj) T hX) ?_
  calc ∑ j ∈ Finset.Icc 1 k, (q : ℝ) ^ (4 * n * j) * b j ^ T
      ≤ ∑ j ∈ Finset.Icc 1 k, ε * (1 / 2) ^ j := Finset.sum_le_sum fun j hj => by
        obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.1 hj
        rw [hb j hj1]
        exact pow_mul_pow_le_of_log_le hq (by omega) (Nat.cast_nonneg (min n j)) hL (mul_log_min_le hj1 hjk n) hg hC' ha'
          hε hε1 (hβ0 j hj1) (hβ1 j hj1) (hβ2 j hj1) hT'
    _ = ε * (1 - (1 / 2) ^ k) := by rw [← Finset.mul_sum, sum_Icc_half_pow]
    _ ≤ ε := mul_le_of_le_one_right hε.le (sub_le_self _ (by positivity))

end PermSpaces

/-- **Strong relative-error `k`-designs from random matchings of qubits** in depth of order
`n k / log (1 + min n k) + log (1/ε)`. -/
theorem strongRelMatchingQubits : StrongRelMatchingQubits := by
  obtain ⟨C, a, hC, ha, hdec⟩ := theorem19
  exact PermSpaces.exists_strongRelMatching_of_degreeDecay le_rfl hC ha hdec

end StrongKDesign

end

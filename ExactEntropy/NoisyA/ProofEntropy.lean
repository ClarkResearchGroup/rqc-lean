import ExactEntropy.NoisyA.Lemma12
import ExactEntropy.NoisyA.HierODE
import ExactEntropy.NoisyA.Rates

/-!
# NoisyA/ProofEntropy: the entropy part of Theorem A from the moment part

`entropy_b_of_moments : TheoremA_b → TheoremA_entropy_b` and `entropy_a_of_moments : TheoremA_a → TheoremA_entropy_a`.

* `entropy_core`: for a fixed `R > 0` and `δ > 0`, if for every `k ≥ 2` and `η' > 0` the `L²` distance
  `E (m̃_k(X_t) − m_k(vt, γt))²` is eventually (in `n`) `≤ η'` for all `t` with `Cond n t`, and for all such `(n, t)` the law
  `μ_{vt,γt}` is a probability measure on `[0, R]` with moments `m_k(vt, γt)` (and `m_1 = 1`), then the entropy
  statement holds eventually, for all `t` with `Cond n t`. (`Lemma12.entropy_prob` with finitely many moments `k ≤ K`,
  combined with `Filter.eventually_all_finset`; `k = 1` is trivial, `m̃_1 = 1`.)
* The uniform radius `R` comes from the hierarchy bounds: `R = 4 (1 + 1/θ₀)` in case (b) (`IsHier.le_stat`),
  `R = 4 e^T` in case (a) (`IsHier.le_four_exp`), via `Lemma12.measure_Ioi_eq_zero_of_moments`.
-/

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

noncomputable section

namespace NoisyA

open ExactEntropyStatement (pathMeasure)
open NoisyStatement (chain vNE)

/-- **Core assembly** (see the module docstring). -/
theorem entropy_core {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (m : ℝ → ℝ → ℕ → ℝ → ℝ) (μ : ℝ → ℝ → Measure ℝ)
    (d : ℕ → ℕ) (ι : ℕ → Type) [∀ n, Fintype (ι n)] (B : ∀ n, Mat (d n)) (K : ∀ n, ι n → Mat (d n))
    (ε η : ℕ → ℝ) (hd : ∀ n, 2 ≤ d n) (hNF : ∀ n, NF (B n) (K n) (ε n) (η n))
    (Cond : ℕ → ℕ → Prop)
    (hμ : ∀ n t, Cond n t →
      IsProbabilityMeasure (μ (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t)) ∧
      μ (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t) (Set.Iio 0) = 0 ∧
      μ (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t) (Set.Ioi R) = 0 ∧
      (∀ k : ℕ, ∫ x, x ^ k ∂(μ (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t))
        = m (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t) k 1) ∧
      m (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t) 1 1 = 1)
    (hmom : ∀ k : ℕ, 2 ≤ k → ∀ η' : ℝ, 0 < η' → ∀ᶠ n in atTop, ∀ t : ℕ, Cond n t →
        ∫ V, (mt k (chain (kraus (B n) (K n)) t 1 V)
            - m (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t) k 1) ^ 2
          ∂(pathMeasure t) ≤ η') :
    ∀ᶠ n in atTop, ∀ t : ℕ, Cond n t →
        (pathMeasure t {V | δ ≤ |vNE (chain (kraus (B n) (K n)) t 1 V)
            - (Real.log (d n) - ∫ x, x * Real.log x
                ∂(μ (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t)))|}).toReal ≤ δ := by
  obtain ⟨Kb, η', hη', H⟩ := Lemma12.entropy_prob hR hδ
  have hev : ∀ᶠ n in atTop, ∀ k ∈ Finset.Icc 2 Kb, ∀ t : ℕ, Cond n t →
      ∫ V, (mt k (chain (kraus (B n) (K n)) t 1 V)
            - m (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t) k 1) ^ 2
          ∂(pathMeasure t) ≤ η' :=
    (Filter.eventually_all_finset _).2 fun k hk => hmom k (Finset.mem_Icc.1 hk).1 η' hη'
  filter_upwards [hev] with n hn t ht
  obtain ⟨hprob, h0, hR', hmk, hm1⟩ := hμ n t ht
  have := hprob
  have hd0 : 0 < d n := by have := hd n; omega
  have hae := chain_trace_pos_ae_NF (hNF n) (hd n) t
  refine H (pathMeasure t) hd0 (fun V => chain (kraus (B n) (K n)) t 1 V) _ h0 hR' ?_ ?_ ?_
  · intro k
    exact ((measurable_mt k).comp (NoisyStatement.continuous_chain_one _ t).measurable).aemeasurable
  · filter_upwards [hae] with V hV
    exact ⟨NoisyStatement.chain_posSemidef _ t 1 V Matrix.PosSemidef.one, hV⟩
  · intro k hk1 hkK
    rw [hmk k]
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
    · have : ∀ᵐ V ∂(pathMeasure t), (mt 1 (chain (kraus (B n) (K n)) t 1 V)
          - m (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t) 1 1) ^ 2 = 0 := by
        filter_upwards [hae] with V hV
        rw [Lemma12.mt_one_of_pos hV, hm1]; simp
      rw [integral_congr_ae this]
      simpa using hη'.le
    · exact hn k (Finset.mem_Icc.2 ⟨hk2, hkK⟩) t ht

/-- **Theorem A(b), entropy part, from the moment part.** -/
theorem entropy_b_of_moments (h : TheoremA_b) : TheoremA_entropy_b := by
  intro θ₀ hθ₀ m hm μ hμ d ι _ B K ε η hd hNF hdt hε hη hpos hH hθ δ hδ
  have hρ : 1 ≤ 1 + 1 / θ₀ := by
    have : 0 < 1 / θ₀ := by positivity
    linarith
  have hR : 0 < 4 * (1 + 1 / θ₀) := by linarith
  have hv : ∀ n, 0 ≤ vRate (kraus (B n) (K n)) := fun n => Rates.vRate_nonneg _ (hd n)
  have hg : ∀ n, 0 ≤ gRate (kraus (B n) (K n)) := fun n => Rates.gRate_nonneg (hNF n) (hd n)
  refine (entropy_core hR hδ m μ d ι B K ε η hd hNF (fun _ _ => True) ?_ ?_).mono
    fun n hn t => hn t trivial
  · intro n t _
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hτ : 0 ≤ vRate (kraus (B n) (K n)) * t := mul_nonneg (hv n) ht0
    have hl : 0 ≤ gRate (kraus (B n) (K n)) * t := mul_nonneg (hg n) ht0
    obtain ⟨hp, h0, hmom⟩ := hμ _ _ hτ hl
    have hhier := hm _ _ hτ hl
    have hθ' : θ₀ * (vRate (kraus (B n) (K n)) * t) ≤ 2 * (gRate (kraus (B n) (K n)) * t) := by
      have := mul_le_mul_of_nonneg_right (hθ n) ht0
      linarith
    have := hp
    refine ⟨hp, h0, ?_, hmom, hhier.2.2.1 1⟩
    refine Lemma12.measure_Ioi_eq_zero_of_moments (A := 1) h0 hR.le hmom
      (fun k => hhier.one_le hτ hl k 1 zero_le_one) (fun k => ?_)
    refine (hhier.le_stat hτ hl hθ₀ hθ' k 1 zero_le_one).trans ?_
    unfold statSup
    calc (1 + 1 / θ₀) ^ (k - 1) * (catalan (k - 1) : ℝ)
        ≤ (1 + 1 / θ₀) ^ (k - 1) * 4 ^ (k - 1) :=
          mul_le_mul_of_nonneg_left (catalan_le_four_pow' _) (by positivity)
      _ = (4 * (1 + 1 / θ₀)) ^ (k - 1) := by rw [mul_pow]; ring
      _ ≤ (4 * (1 + 1 / θ₀)) ^ k := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
      _ = 1 * (4 * (1 + 1 / θ₀)) ^ k := (one_mul _).symm
  · intro k hk η' hη'
    have := h θ₀ hθ₀ k hk m hm d ι B K ε η hd hNF hdt hε hη hpos hH hθ η' hη'
    filter_upwards [this] with n hn t _ using hn t

/-- **Theorem A(a), entropy part, from the moment part.** -/
theorem entropy_a_of_moments (h : TheoremA_a) : TheoremA_entropy_a := by
  intro T hT m hm μ hμ d ι _ B K ε η hd hNF hdt hε hη hpos hH δ hδ
  have hR : 0 < 4 * Real.exp T := by positivity
  have hv : ∀ n, 0 ≤ vRate (kraus (B n) (K n)) := fun n => Rates.vRate_nonneg _ (hd n)
  have hg : ∀ n, 0 ≤ gRate (kraus (B n) (K n)) := fun n => Rates.gRate_nonneg (hNF n) (hd n)
  refine entropy_core hR hδ m μ d ι B K ε η hd hNF
    (fun n t => (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n))) * t ≤ T) ?_ ?_
  · intro n t ht
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hτ : 0 ≤ vRate (kraus (B n) (K n)) * t := mul_nonneg (hv n) ht0
    have hl : 0 ≤ gRate (kraus (B n) (K n)) * t := mul_nonneg (hg n) ht0
    obtain ⟨hp, h0, hmom⟩ := hμ _ _ hτ hl
    have hhier := hm _ _ hτ hl
    have hτT : vRate (kraus (B n) (K n)) * t * 1 ≤ T := by linarith
    have := hp
    refine ⟨hp, h0, ?_, hmom, hhier.2.2.1 1⟩
    refine Lemma12.measure_Ioi_eq_zero_of_moments (A := 1) h0 hR.le hmom
      (fun k => hhier.one_le hτ hl k 1 zero_le_one) (fun k => ?_)
    refine (hhier.le_four_exp hτ hl zero_le_one hτT k).trans ?_
    calc (4 : ℝ) ^ (k - 1) * Real.exp (k * T) ≤ 4 ^ k * Real.exp (k * T) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
            (Real.exp_pos _).le
      _ = 1 * (4 * Real.exp T) ^ k := by rw [one_mul, mul_pow, Real.exp_nat_mul]
  · intro k hk η' hη'
    have := h T hT k hk m hm d ι B K ε η hd hNF hdt hε hη hpos hH η' hη'
    filter_upwards [this] with n hn t ht using hn t ht

end NoisyA

end

#print axioms NoisyA.entropy_core
#print axioms NoisyA.entropy_b_of_moments
#print axioms NoisyA.entropy_a_of_moments

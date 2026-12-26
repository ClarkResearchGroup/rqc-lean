import Noisy.TheoremA.SpectralConvergence
import Noisy.TheoremA.HierODE
import Noisy.TheoremA.Rates

/-!
# Noisy/TheoremA/EntropyProof: the entropy part of Theorem A from the moment part

`entropy_b_of_moments : TheoremA_b → TheoremA_entropy_b` and `entropy_a_of_moments : TheoremA_a → TheoremA_entropy_a`.

* `entropy_core`: for a fixed `R > 0` and `δ > 0`, if for every `k ≥ 2` and `η' > 0` the `L²` distance
  `E (m̃_k(X_t) − m_k(vt, γt))²` is eventually (in `n`) `≤ η'` for all `t` with `Cond n t`, and for all such `(n, t)` the law
  `μ_{vt,γt}` is a probability measure on `[0, R]` with moments `m_k(vt, γt)` (and `m_1 = 1`), then the entropy
  statement holds eventually, for all `t` with `Cond n t`. (`SpectralConvergence.entropy_prob` with finitely many moments `k ≤ K`,
  combined with `Filter.eventually_all_finset`; `k = 1` is trivial, `m̃_1 = 1`.)
* `entropy_of_budget`: the hypotheses on `μ` hold with `R = 4 (1 + H)` whenever `Cond n t` implies the budget
  `(v + γ) ∑_{s<t} (1 − γ)^s ≤ H`, since then `m_k ≤ (4 (1 + H))^k` (`hier_family_le`, `statSup_le_pow`,
  `SpectralConvergence.measure_Ioi_eq_zero_of_moments`). Case (b): `H = 1 + 2/θ₀`; case (a): `H = T + 1`.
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
  obtain ⟨Kb, η', hη', H⟩ := SpectralConvergence.entropy_prob hR hδ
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
        rw [SpectralConvergence.mt_one_of_pos hV, hm1]; simp
      rw [integral_congr_ae this]
      simpa using hη'.le
    · exact hn k (Finset.mem_Icc.2 ⟨hk2, hkK⟩) t ht

/-- **Entropy from moments under a budget.** If `Cond n t` implies `(v + γ) ∑_{s<t} (1 − γ)^s ≤ H`, the moment part gives
the entropy statement. -/
theorem entropy_of_budget {H : ℝ} (hH : 0 ≤ H) {δ : ℝ} (hδ : 0 < δ) {m : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hm : ∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l)) {μ : ℝ → ℝ → Measure ℝ}
    (hμ : ∀ τ l, 0 ≤ τ → 0 ≤ l → IsProbabilityMeasure (μ τ l) ∧ μ τ l (Set.Iio 0) = 0 ∧
      ∀ k : ℕ, ∫ x, x ^ k ∂(μ τ l) = m τ l k 1)
    (d : ℕ → ℕ) (ι : ℕ → Type) [∀ n, Fintype (ι n)] (B : ∀ n, Mat (d n)) (K : ∀ n, ι n → Mat (d n))
    (ε η : ℕ → ℝ) (hd : ∀ n, 2 ≤ d n) (hNF : ∀ n, NF (B n) (K n) (ε n) (η n)) (Cond : ℕ → ℕ → Prop)
    (hbud : ∀ n t, Cond n t → (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))
      * Rqc.geoSum (gRate (kraus (B n) (K n))) t ≤ H)
    (hmom : ∀ k : ℕ, 2 ≤ k → ∀ η' : ℝ, 0 < η' → ∀ᶠ n in atTop, ∀ t : ℕ, Cond n t →
        ∫ V, (mt k (chain (kraus (B n) (K n)) t 1 V)
            - m (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t) k 1) ^ 2
          ∂(pathMeasure t) ≤ η') :
    ∀ᶠ n in atTop, ∀ t : ℕ, Cond n t →
        (pathMeasure t {V | δ ≤ |vNE (chain (kraus (B n) (K n)) t 1 V)
            - (Real.log (d n) - ∫ x, x * Real.log x
                ∂(μ (vRate (kraus (B n) (K n)) * t) (gRate (kraus (B n) (K n)) * t)))|}).toReal ≤ δ := by
  have hR : 0 < 4 * (1 + H) := by linarith
  refine entropy_core hR hδ m μ d ι B K ε η hd hNF Cond (fun n t ht => ?_) hmom
  have hv : 0 ≤ vRate (kraus (B n) (K n)) := Rates.vRate_nonneg _ (hd n)
  have hg : 0 ≤ gRate (kraus (B n) (K n)) := Rates.gRate_nonneg (hNF n) (hd n)
  have hτ : 0 ≤ vRate (kraus (B n) (K n)) * t := mul_nonneg hv (Nat.cast_nonneg t)
  have hl : 0 ≤ gRate (kraus (B n) (K n)) * t := mul_nonneg hg (Nat.cast_nonneg t)
  obtain ⟨hp, h0, hmk⟩ := hμ _ _ hτ hl
  have hhier := hm _ _ hτ hl
  refine ⟨hp, h0, ?_, hmk, hhier.2.2.1 1⟩
  refine SpectralConvergence.measure_Ioi_eq_zero_of_moments (A := 1) h0 hR.le hmk
    (fun k => hhier.one_le hτ hl k 1 zero_le_one) (fun k => ?_)
  rw [one_mul]
  exact (hier_family_le hm hv hg (Rates.gRate_le_one _) (hbud n t ht) k).trans
    (statSup_le_pow (by linarith) k)

/-- **Theorem A(b), entropy part, from the moment part.** -/
theorem entropy_b_of_moments (h : TheoremA_b) : TheoremA_entropy_b := by
  intro θ₀ hθ₀ m hm μ hμ d ι _ B K ε η hd hNF hdt hε hη hpos hH hθ δ hδ
  have hB : 0 ≤ 1 + 2 / θ₀ := by linarith [div_pos two_pos hθ₀]
  refine (entropy_of_budget hB hδ hm hμ d ι B K ε η hd hNF (fun _ _ => True)
    (fun n t _ => budget_b (Rates.gRate_le_one _) hθ₀ (hθ n) t) (fun k hk η' hη' => ?_)).mono
    fun n hn t => hn t trivial
  filter_upwards [h θ₀ hθ₀ k hk m hm d ι B K ε η hd hNF hdt hε hη hpos hH hθ η' hη'] with n hn t _ using hn t

/-- **Theorem A(a), entropy part, from the moment part.** -/
theorem entropy_a_of_moments (h : TheoremA_a) : TheoremA_entropy_a := by
  intro T hT m hm μ hμ d ι _ B K ε η hd hNF hdt hε hη hpos hH δ hδ
  exact entropy_of_budget (by linarith : 0 ≤ T + 1) hδ hm hμ d ι B K ε η hd hNF
    (fun n t => (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n))) * t ≤ T)
    (fun n t ht => budget_a (Rates.vRate_nonneg _ (hd n)) (Rates.gRate_nonneg (hNF n) (hd n))
      (Rates.gRate_le_one _) ht)
    (fun k hk η' hη' => h T hT k hk m hm d ι B K ε η hd hNF hdt hε hη hpos hH η' hη')

end NoisyA

end

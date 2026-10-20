import ExactEntropy.Noisy.ProofN2

/-!
# Theorem N(2): uniformity in `t` by restart

Proof of `NoisyStatement.TheoremN2`:

* `chain_split`: `X_{m+k}(V) = X_k(X_m(V₁), V₂)` with `V₁ = V ∘ castAdd`, `V₂ = V ∘ natAdd` (the chain is a deterministic
  function of its start and the path);
* `measurePreserving_split`: `V ↦ (V₁, V₂)` maps `pathMeasure (m+k)` to `pathMeasure m ⊗ pathMeasure k`
  (`piCongrLeft finSumFinEquiv` and `sumPiEquivProdPi`);
* the restart: the event is contained in the preimage of a measurable set `S` of pairs `(V₁, V₂)`; by
  `Measure.prod_apply`, `P(S) = ∫ P_k(S_{V₁}) dP_m(V₁)`, and each slice `S_{V₁}` is the union of the two bad events of
  `master_sets` for the start `Y = X_m(V₁)` (or empty if `tr Y = 0`), bounded uniformly by the worst case
  `y₀(Y) ≤ d − 1`;
* `t < k`: Theorem N(1) explicit, by monotonicity.
-/

open Matrix MeasureTheory HaarTwirl
open scoped ComplexOrder

noncomputable section

namespace NoisyStatement

open ExactEntropyStatement (U haar pathMeasure)

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-! ## Splitting the path -/

theorem effStep_zero (K : ι → Matrix (Fin d) (Fin d) ℂ) (u : UG d) : effStep K u 0 = 0 := by
  simp [effStep]

theorem chain_zero_start (K : ι → Matrix (Fin d) (Fin d) ℂ) :
    ∀ (t : ℕ) (V : Fin t → UG d), chain K t 0 V = 0
  | 0, _ => rfl
  | t + 1, V => by rw [chain_succ, effStep_zero]; exact chain_zero_start K t _

theorem chain_cast (K : ι → Matrix (Fin d) (Fin d) ℂ) {t t' : ℕ} (h : t = t')
    (X : Matrix (Fin d) (Fin d) ℂ) (V : Fin t' → UG d) :
    chain K t X (fun i => V (Fin.cast h i)) = chain K t' X V := by
  subst h; rfl

theorem chain_split (K : ι → Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    ∀ (m : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) (V : Fin (m + k) → UG d),
      chain K (m + k) X V
        = chain K k (chain K m X (fun i => V (Fin.castAdd k i))) (fun j => V (Fin.natAdd m j))
  | 0, X, V => by
    rw [← chain_cast K (Nat.zero_add k).symm X V]
    show chain K k X _ = chain K k X _
    congr 1
    funext j
    congr 1
    ext; simp
  | m + 1, X, V => by
    have h : m + k + 1 = m + 1 + k := by omega
    rw [← chain_cast K h X V, chain_succ, chain_split K k m, chain_succ]
    have e3 : (fun j : Fin k => Fin.tail (fun i => V (Fin.cast h i)) (Fin.natAdd m j))
        = fun j => V (Fin.natAdd (m + 1) j) := funext fun j => congrArg V (Fin.ext (by simp; omega))
    congr 1

/-- the split map `V ↦ (V ∘ castAdd, V ∘ natAdd)` -/
def splitPath (m k : ℕ) (V : Fin (m + k) → UG d) : (Fin m → UG d) × (Fin k → UG d) :=
  (fun i => V (Fin.castAdd k i), fun j => V (Fin.natAdd m j))

theorem measurePreserving_split (m k : ℕ) :
    MeasurePreserving (splitPath (d := d) m k) (pathMeasure (m + k)) ((pathMeasure m).prod (pathMeasure k)) := by
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin (m + k) => (haarU : Measure (UG d)))
    finSumFinEquiv).symm
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => (haarU : Measure (UG d)))
  have h3 := h2.comp h1
  have e : (⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin m ⊕ Fin k => U d)
      ∘ ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (m + k) => U d) finSumFinEquiv).symm)
      = splitPath m k := by
    funext V
    rfl
  rw [e] at h3
  exact h3

/-! ## Theorem N(2) -/

/-- the uniform bound for the two bad events after `k` steps from any start `Y ⪰ 0`, `tr Y > 0`
(worst case `y₀(Y) ≤ d − 1`) -/
theorem slice_bound (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d)
    (hp1 : purity K < 1) {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.PosSemidef) (hτ : 0 < Y.trace.re) (k : ℕ)
    {s u : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hu : 0 < u) :
    (pathMeasure k).real
        ({V | u * (1 - s) ^ 2 * Y.trace.re ^ 2
            ≤ d * (chain K k Y V * chain K k Y V).trace.re - (chain K k Y V).trace.re ^ 2}
          ∪ {V | s ^ 2 * Y.trace.re ^ 2 ≤ ((chain K k Y V).trace.re - Y.trace.re) ^ 2})
      ≤ Ak K k * Real.exp (Gk K k) / ((1 - s) ^ 2 * u) + (Real.exp (Gk K k) - 1) / s ^ 2 := by
  refine (master_sets K hd hL hY.1 hτ k hs0 hs1 hu).trans ?_
  obtain ⟨hW, hy⟩ := WyFrom_bounds K hd hp1 (yInit_nonneg hY.1) (WyFrom_snd_nonneg K hd hL hY.1 hτ) k
  have hy0 := yInit_nonneg hY.1
  have hy1 := yInit_le hY hτ
  have hp0 := purity_nonneg K
  have heps := epsK_nonneg K hd
  have h1p : 0 < 1 - purity K := by linarith
  have hG : epsK K * (k * yBar K + yInit Y / (1 - purity K)) ≤ Gk K k := by
    unfold Gk
    apply mul_le_mul_of_nonneg_left _ heps
    gcongr
  have hA : yBar K + purity K ^ k * yInit Y ≤ Ak K k := by
    unfold Ak
    gcongr
  have hyb0 : 0 ≤ yBar K := div_nonneg (vS_nonneg K) h1p.le
  have h1s : 0 < 1 - s := by linarith
  gcongr
  · calc _ ≤ _ := hy
      _ ≤ Ak K k * Real.exp (Gk K k) := by
        apply mul_le_mul hA (Real.exp_le_exp.mpr hG) (Real.exp_pos _).le
        exact le_trans (by positivity) hA
  · exact hW.trans (Real.exp_le_exp.mpr hG)

theorem theoremN2 : TheoremN2 := by
  intro d hd ι _ K hL hp1 k t s u hs0 hs1 hu
  have hd0 : 0 < d := by omega
  have hp0 := purity_nonneg K
  have heps := epsK_nonneg K hd
  have h1p : 0 < 1 - purity K := by linarith
  have hyb0 : 0 ≤ yBar K := div_nonneg (vS_nonneg K) h1p.le
  have h1s : 0 < 1 - s := by linarith
  have hdm1 : (0 : ℝ) ≤ d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hA0 : 0 ≤ Ak K k := add_nonneg hyb0 (mul_nonneg (pow_nonneg hp0 k) hdm1)
  have hG0 : 0 ≤ Gk K k :=
    mul_nonneg heps (add_nonneg (mul_nonneg (Nat.cast_nonneg k) hyb0) (div_nonneg hdm1 h1p.le))
  have hB0 : 0 ≤ Ak K k * Real.exp (Gk K k) / ((1 - s) ^ 2 * u) + (Real.exp (Gk K k) - 1) / s ^ 2 := by
    have : 0 ≤ Real.exp (Gk K k) - 1 := by linarith [Real.add_one_le_exp (Gk K k)]
    positivity
  rcases le_or_gt k t with hkt | htk
  · -- restart at time `t − k`
    obtain ⟨m, rfl⟩ : ∃ m, t = m + k := ⟨t - k, by omega⟩
    set τ : (Fin m → UG d) → ℝ := fun V₁ => (chain K m 1 V₁).trace.re with hτdef
    set X' : (Fin m → UG d) × (Fin k → UG d) → Matrix (Fin d) (Fin d) ℂ :=
      fun q => chain K k (chain K m 1 q.1) q.2 with hX'def
    set S : Set ((Fin m → UG d) × (Fin k → UG d)) := {q | 0 < τ q.1 ∧
        (u * (1 - s) ^ 2 * τ q.1 ^ 2 ≤ d * (X' q * X' q).trace.re - (X' q).trace.re ^ 2
          ∨ s ^ 2 * τ q.1 ^ 2 ≤ ((X' q).trace.re - τ q.1) ^ 2)} with hSdef
    have hτc : Continuous τ := Complex.continuous_re.comp (continuous_chain_one K m).matrix_trace
    have hX'c : Continuous X' :=
      (continuous_chain K k).comp (((continuous_chain_one K m).comp continuous_fst).prodMk continuous_snd)
    have hS : MeasurableSet S := by
      have c1 : Continuous fun q : (Fin m → UG d) × (Fin k → UG d) => τ q.1 := hτc.comp continuous_fst
      have c2 : Continuous fun q => (X' q).trace.re := Complex.continuous_re.comp hX'c.matrix_trace
      have c3 : Continuous fun q => (X' q * X' q).trace.re :=
        Complex.continuous_re.comp (hX'c.matrix_mul hX'c).matrix_trace
      exact (measurableSet_lt measurable_const c1.measurable).inter
        ((measurableSet_le (continuous_const.mul (c1.pow 2)).measurable
          ((continuous_const.mul c3).sub (c2.pow 2)).measurable).union
        (measurableSet_le (continuous_const.mul (c1.pow 2)).measurable
          ((c2.sub c1).pow 2).measurable))
    have hsub : {V | 0 < (chain K (m + k) 1 V).trace.re
        ∧ Real.log (1 + u) ≤ Real.log d - vNE (chain K (m + k) 1 V)} ⊆ splitPath m k ⁻¹' S := by
      rintro V ⟨hV1, hV2⟩
      rw [chain_split K k m] at hV1 hV2
      have hY := chain_posSemidef K m 1 (fun i => V (Fin.castAdd k i)) Matrix.PosSemidef.one
      have hτpos : 0 < τ (splitPath m k V).1 := by
        have h0 : 0 ≤ τ (splitPath m k V).1 := by
          have := hY.trace_nonneg
          simp only [hτdef, splitPath]
          exact (Complex.nonneg_iff.mp this).1
        rcases h0.eq_or_lt with h | h
        · exfalso
          have hz : chain K m 1 (fun i => V (Fin.castAdd k i)) = 0 := by
            apply hY.trace_eq_zero_iff.mp
            apply Complex.ext
            · simpa [hτdef, splitPath] using h.symm
            · have := (Complex.nonneg_iff.mp hY.trace_nonneg).2
              simpa using this.symm
          rw [hz, chain_zero_start] at hV1
          simp at hV1
        · exact h
      have hP := chain_posSemidef K k _ (fun j => V (Fin.natAdd m j)) hY
      exact ⟨hτpos, event_incl hP hτpos hs0 hs1 hu hd0 hV2⟩
    have hslice : ∀ V₁, pathMeasure k (Prod.mk V₁ ⁻¹' S)
        ≤ ENNReal.ofReal (Ak K k * Real.exp (Gk K k) / ((1 - s) ^ 2 * u) + (Real.exp (Gk K k) - 1) / s ^ 2) := by
      intro V₁
      by_cases hτ : 0 < τ V₁
      · have e : Prod.mk V₁ ⁻¹' S
            = {V | u * (1 - s) ^ 2 * (chain K m 1 V₁).trace.re ^ 2
                ≤ d * (chain K k (chain K m 1 V₁) V * chain K k (chain K m 1 V₁) V).trace.re
                  - (chain K k (chain K m 1 V₁) V).trace.re ^ 2}
              ∪ {V | s ^ 2 * (chain K m 1 V₁).trace.re ^ 2
                ≤ ((chain K k (chain K m 1 V₁) V).trace.re - (chain K m 1 V₁).trace.re) ^ 2} := by
          ext V
          simp only [hSdef, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, hX'def]
          exact ⟨fun h => h.2, fun h => ⟨hτ, h⟩⟩
        rw [e]
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hB0).mpr
          (slice_bound K hd hL hp1 (chain_posSemidef K m 1 V₁ Matrix.PosSemidef.one) hτ k hs0 hs1 hu)
      · have e : Prod.mk V₁ ⁻¹' S = ∅ := by
          ext V
          simp only [hSdef, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hτ h.1
        rw [e, measure_empty]
        exact zero_le
    have hmp := measurePreserving_split (d := d) m k
    have hle : pathMeasure (m + k) {V | 0 < (chain K (m + k) 1 V).trace.re
        ∧ Real.log (1 + u) ≤ Real.log d - vNE (chain K (m + k) 1 V)}
        ≤ ENNReal.ofReal (Ak K k * Real.exp (Gk K k) / ((1 - s) ^ 2 * u) + (Real.exp (Gk K k) - 1) / s ^ 2) :=
      calc _ ≤ pathMeasure (m + k) (splitPath m k ⁻¹' S) := measure_mono hsub
        _ = ((pathMeasure m).prod (pathMeasure k)) S := hmp.measure_preimage hS.nullMeasurableSet
        _ = ∫⁻ V₁, pathMeasure k (Prod.mk V₁ ⁻¹' S) ∂(pathMeasure m) := Measure.prod_apply hS
        _ ≤ ∫⁻ _, ENNReal.ofReal (Ak K k * Real.exp (Gk K k) / ((1 - s) ^ 2 * u)
              + (Real.exp (Gk K k) - 1) / s ^ 2) ∂(pathMeasure m) := lintegral_mono hslice
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hle
  · -- `t < k`: Theorem N(1)
    have h := theoremN1explicit d hd ι K hL hp1 t s u hs0 hs1 hu
    refine le_trans (measureReal_mono (fun V hV => hV.2)) (h.trans ?_)
    have hyb : vS K / (1 - purity K) = yBar K := rfl
    rw [hyb]
    have hA : yBar K * (1 - purity K ^ t) ≤ Ak K k := by
      unfold Ak
      have : 0 ≤ purity K ^ t := pow_nonneg hp0 t
      nlinarith [mul_nonneg (pow_nonneg hp0 k) hdm1]
    have hG : t * epsK K * yBar K ≤ Gk K k := by
      unfold Gk
      have htk' : (t : ℝ) ≤ k := by exact_mod_cast htk.le
      have : 0 ≤ epsK K * ((d - 1) / (1 - purity K)) := mul_nonneg heps (div_nonneg hdm1 h1p.le)
      nlinarith [mul_nonneg heps hyb0]
    have hA' : 0 ≤ yBar K * (1 - purity K ^ t) := mul_nonneg hyb0 (by
      have : purity K ^ t ≤ 1 := pow_le_one₀ hp0 hp1.le
      linarith)
    gcongr

end NoisyStatement

#print axioms NoisyStatement.theoremN2

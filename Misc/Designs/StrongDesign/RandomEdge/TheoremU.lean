import Designs.TwoCopies.WeightFunction.WeightRandomEdges
import Designs.TwoCopies.WeightFunction.WeightOneGate
import Designs.TwoCopies.Criteria.RandomEdgeLyapunov
import Designs.TwoCopies.Criteria.RandomEdgeReduction
import Designs.TwoCopies.WeightFunction.VolumeFromDegree
import Misc.Designs.StrongDesign.RandomEdge.Statement

/-!
# Theorem U and Lemma B(a) for independently sampled edges (part not on the main line)

Split off from `Designs/TwoCopies/WeightFunction/WeightRandomEdges.lean`, which keeps what the main line uses.

Proofs of `TheoremU`, `LemmaBa`, `TheoremUSparsestTau` and, given `LemmaBb`, `TheoremUTau`
(note `Designs/TwoCopies/note/unified.md`, Section 3).

The Lyapunov function is `F(V) = min_o P_o(V)` on non-absorbed sets and `0` on absorbed ones, with
`P_o(V) = (m₀ + 1) D_o(V) / ((Ω_o − 1)(m₀ + M_o(V)))`. Lemma A, summed over the sampled edge, shows
`E F(V') ≤ (1 − c κ) F(V)`; `abarFrom_le_of_lyap` turns this into the bound of Theorem U.

## Main results (namespace `StrongDesign`)

* `theoremU : TheoremU`, `lemmaBa : LemmaBa`.
* `theoremUTau_of : LemmaBb → TheoremUTau`, `theoremUSparsestTau : TheoremUSparsestTau`.
-/

open Real

noncomputable section

namespace StrongDesign

open TU

/-- Theorem U. -/
theorem theoremU : TheoremU := by
  intro n q G w lam Ω κ hq hn hG hs hl1 hl2 hΩ hκ T V
  exact (theoremU_aux n q G w lam Ω κ hq hn hG hs hl1 hl2 hΩ hκ).2 T V

/-- Lemma B(a). -/
theorem lemmaBa : LemmaBa := by
  intro n q G w chat hq hn hs hchat hcut o V hV hM
  have hq1 : (1 : ℝ) < (q : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hm0 := m0U_pos q 1 hq1
  have hk : ∀ z, kWt G 1 o z = 1 := fun z => by simp [kWt]
  have hVn : V.card ≤ n := by simpa using Finset.card_le_univ V
  have hmass : massW G 1 o V = V.card := by simp [massW, hk]
  have hdef : defW G 1 o V = (n : ℝ) - V.card := by
    simp only [defW, hk, Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hVn]
  have hvol : volW G 1 o = n := by simp [volW, hk]
  have hbd : boundaryW G w 1 o V = cutW w V := by
    simp [boundaryW, cutW, hk]
  rw [hmass] at hM ⊢
  rw [hdef, hvol, hbd]
  have hMc : (1 : ℝ) ≤ V.card := by exact_mod_cast hM
  have hMn : (V.card : ℝ) ≤ n := by exact_mod_cast hVn
  have hcutV := hcut V hV
  unfold kappaA
  set m0 := m0U q 1
  set M : ℝ := (V.card : ℝ)
  set B := cutW w V
  have hnM : 0 ≤ (n : ℝ) - M := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + m0)]
  have e1 := mul_le_mul_of_nonneg_right hcutV (by positivity : 0 ≤ ((n : ℝ) + m0) * (1 + m0))
  have e2 : 0 ≤ chat * ((n : ℝ) - M) * ((n : ℝ) + m0) * (m0 * (M - 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hchat hnM) (by linarith)) (mul_nonneg hm0.le (by linarith))
  nlinarith [e1, e2]

/-- Theorem U, explicit form, given Lemma B(b). -/
theorem theoremUTau_of (hB : LemmaBb) : TheoremUTau := by
  intro n q _ G _ w Δ lam wmin ε hq hn hG hs hΔ hl1 hΔl hl2 hwmin hwe hε hε1 T hT Q₁ Q₂ hQ α _ _ x
  have hl0 : 0 < lam := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set Ω := omegaDeg lam Δ with hΩdef
  have hΩ : ∀ o, volW G lam o ≤ Ω := fun o => omegaDegree n G Δ lam o hG hΔ hΔl hl1
  have hΩ1 : 1 ≤ Ω := (one_le_volW G hl0 ⟨0, by omega⟩).trans (hΩ _)
  have hΩpos : 0 < Ω := by linarith
  have hκB := hB n q G w lam Ω wmin hq hn hG hs hl1 hl2 hΩ hwmin.le hwe
  obtain ⟨hr, hbar⟩ := theoremU_aux n q G w lam Ω _ hq hn hG hs hl1 hl2 hΩ hκB
  have hm0 := m0U_pos q lam hl2
  have hc := cU_pos q lam hl2
  have hκpos : 0 < kappaB q lam wmin Ω := by
    unfold kappaB
    have : 0 < min 1 (lam / (m0U q lam + 1)) := lt_min one_pos (by positivity)
    positivity
  set x' := cU q lam * kappaB q lam wmin Ω with hx'
  have hx0 : 0 < x' := mul_pos hc hκpos
  have hx1 : x' ≤ 1 := by linarith
  have hT' : (G.diam : ℝ) * Real.log lam + 2 * Real.log Ω + Real.log (n / ε) ≤ x' * T := by
    have := (div_le_iff₀ hx0).1 hT
    linarith
  have hsum := annAdvantage_le_sum_abar hq hn w hs.1 hs.2.1 T Q₁ Q₂ hQ α x
  refine hsum.trans ?_
  calc ∑ y, abarFrom q w T {y} ≤ ∑ _y : Fin n, Ω ^ 2 * lam ^ G.diam * (1 - x') ^ T :=
        Finset.sum_le_sum fun y _ => hbar T _
    _ = (n : ℝ) * (Ω ^ 2 * lam ^ G.diam * (1 - x') ^ T) := by simp
    _ ≤ ε := tail_le hn0 hΩpos hl0 G.diam hx0 hx1 hε T hT'

/-- Theorem U at `λ = 1`. -/
theorem theoremUSparsestTau : TheoremUSparsestTau := by
  intro n q _ w chat ε hq hn hw0 hw1 hchat hcut hε hε1 T hT Q₁ Q₂ hQ α _ _ x
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq1 : (1 : ℝ) < (q : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hs : IsSampling (⊤ : SimpleGraph (Fin n)) w :=
    ⟨hw0, hw1, fun e _ => (SimpleGraph.top_adj _ _).2 e.2⟩
  have hκ := lemmaBa n q ⊤ w chat hq hn hs hchat.le hcut
  have hvol : ∀ o, volW (⊤ : SimpleGraph (Fin n)) 1 o ≤ (n : ℝ) := fun o => by
    simp [volW, kWt]
  obtain ⟨hr, hbar⟩ := theoremU_aux n q ⊤ w 1 n _ hq hn SimpleGraph.connected_top hs le_rfl hq1 hvol hκ
  have hm0 := m0U_pos q 1 hq1
  have hc := cU_pos q 1 hq1
  have hκpos : 0 < kappaA n q chat := by
    unfold kappaA; positivity
  set x' := cU q 1 * kappaA n q chat with hx'
  have hx0 : 0 < x' := mul_pos hc hκpos
  have hx1 : x' ≤ 1 := by linarith
  have hT' : ((0 : ℕ) : ℝ) * Real.log 1 + 2 * Real.log n + Real.log (n / ε) ≤ x' * T := by
    have := (div_le_iff₀ hx0).1 hT
    simp only [Nat.cast_zero, zero_mul, zero_add]
    linarith
  have hsum := annAdvantage_le_sum_abar hq hn w hw0 hw1 T Q₁ Q₂ hQ α x
  refine hsum.trans ?_
  calc ∑ y, abarFrom q w T {y} ≤ ∑ _y : Fin n, (n : ℝ) ^ 2 * (1 : ℝ) ^ (0 : ℕ) * (1 - x') ^ T :=
        Finset.sum_le_sum fun y _ => by simpa using hbar T {y}
    _ = (n : ℝ) * ((n : ℝ) ^ 2 * (1 : ℝ) ^ (0 : ℕ) * (1 - x') ^ T) := by simp
    _ ≤ ε := tail_le hn0 hn0 one_pos 0 hx0 hx1 hε T hT'

end StrongDesign

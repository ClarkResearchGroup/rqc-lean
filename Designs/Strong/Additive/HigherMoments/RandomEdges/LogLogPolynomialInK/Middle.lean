import Designs.CutBounds.CutFacts
import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.Middle
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.Submultiplicative
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Engine
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Instances
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Parameters
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.SectorError

/-!
# The middle theorem with the factor `log log n`, polynomial in `k`

If `T₁` uniformly random edges of a connected graph `G` have `(1,1)` parallel error at most `β²/(64 k²)`, then
`T₁ + llTail` of them have parallel error at most `β` in every sector `p + p' ≤ k`. The structure is that of
`aFwdLe_of_seed_polyK` (`PolynomialInK/Middle.lean`): seed, entropy decay, contraction of the Hilbert–Schmidt norm.
Only the entropy decay is new; it uses the recursion over the cut levels (`Engine.lean`) and no separate growth phase.

`X` bounds `E/c` and `(E/κ) log |classes G κ|` for every cut level `κ`. A 2-design count supplies it (`X_of_design`).

## Main results

* `latPair_mixId_le`: mixing with the maximally mixed state keeps the bound `D₀ α^|A|` of the pair weights.
* `Drel_state_le_logLog`: entropy decay of one state.
* **`aFwdLe_of_seed_logLog`**.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SweepColour ScaleChain

variable {n q k : ℕ}

/-- The pair weights of a mixture with the maximally mixed state. -/
theorem latPair_mixId_le {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (hq : 1 ≤ q) (hk : 1 ≤ k)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) {D₀ : ℝ} (hD : 1 ≤ D₀)
    (hcap : CapH n q (fun A => D₀ * colourAlpha q k ^ A.card) (r + 1) (r' + 1) α σ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (latPair α A i j * Rqc.mixId δ σ).trace.re ≤ D₀ * colourAlpha q k ^ A.card := by
  have hne : Nonempty (PReg n q r r' × α) := by
    rcases isEmpty_or_nonempty (PReg n q (r + 1) (r' + 1) × α) with h | h
    · have := hσ.2
      simp [Matrix.trace] at this
    · obtain ⟨w⟩ := h
      exact ⟨(pairSplit α 0 0 w).2⟩
  have h1 : (latPair α A i j * σ).trace.re ≤ D₀ * colourAlpha q k ^ A.card := hcap A i j
  have hα := inv_sq_le_colourAlpha hq hk
  have hu : bellU q A ≤ D₀ * colourAlpha q k ^ A.card := by
    have h2 : bellU q A = ((q : ℝ) ^ 2)⁻¹ ^ A.card := by
      unfold bellU
      rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    have h3 : ((q : ℝ) ^ 2)⁻¹ ^ A.card ≤ colourAlpha q k ^ A.card := pow_le_pow_left₀ (by positivity) hα _
    rw [h2]
    exact h3.trans (le_mul_of_one_le_left (pow_nonneg (colourAlpha_pos hq hk).le _) hD)
  have e : (δ / (Fintype.card (PReg n q (r + 1) (r' + 1) × α) : ℝ)) * (latPair (q := q) α A i j).trace.re =
      δ * bellU q A := by
    rw [← re_trace_latPair_div (α := α) hq A i j]; ring
  have hmix : (latPair α A i j * Rqc.mixId δ σ).trace.re =
      (1 - δ) * (latPair α A i j * σ).trace.re + δ * bellU q A := by
    rw [Rqc.mixId, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul,
      trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, e]
  rw [hmix]
  have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hδ1)
  have h5 := mul_le_mul_of_nonneg_left hu hδ0
  linarith only [h4, h5]

/-- If the size cut-off is at most `n/4`, a block fits into the graph. -/
theorem nine_mul_llM_add_one_le (hq : 2 ≤ q) (hk : 2 ≤ k) {D₀ v : ℝ} (hD : 1 ≤ D₀) (hv : 0 < v) (hv1 : v ≤ 1)
    (hK : 4 * llK q k D₀ v n ≤ n) : 9 * llM q k + 1 ≤ n := by
  have h1 := add_two_le_cutC (llRoom hq hk D₀) (llDC_valid hq hk hD).valid
  have h2 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h3 : 0 ≤ Real.log (1 / v) := Real.log_nonneg ((one_le_div hv).2 hv1)
  have h4 : cutC (llDC q k D₀) (llBeta q k) (llB1 q k) * (1 + Real.log n + Real.log (1 / v)) ≤ llK q k D₀ v n :=
    Nat.le_ceil _
  have h5 : (0 : ℝ) ≤ (llDC q k D₀).a := Nat.cast_nonneg _
  have h6 := le_mul_of_one_le_right (by linarith only [h1, h5] : 0 ≤ cutC (llDC q k D₀) (llBeta q k) (llB1 q k))
    (by linarith only [h2, h3] : 1 ≤ 1 + Real.log n + Real.log (1 / v))
  have h7 : (((llDC q k D₀).a : ℕ) : ℝ) ≤ (llK q k D₀ v n : ℝ) := by linarith only [h1, h4, h6]
  have h8 : (llDC q k D₀).a ≤ llK q k D₀ v n := by exact_mod_cast h7
  have h9 : 9 * llM q k + 1 ≤ llK q k D₀ v n := h8
  omega

/-- **Entropy decay of one state** with pair weights at most `D₀ α^|A|`. In the sectors with one kind of copy the
condition `hcap` is empty. -/
theorem Drel_state_le_logLog (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 3 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) {c : ℕ} (hc1 : 1 ≤ c)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → c ≤ (SetChain.bd G A).card)
    (hcn : c * n ≤ 2 * G.edgeFinset.card) {X : ℝ} (hXc : (G.edgeFinset.card : ℝ) / c ≤ X)
    (hX : ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
      (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X)
    {t D₀ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hD : 1 ≤ D₀) (hK : 4 * llK q k D₀ t n ≤ n) {p r : ℕ} (hpr : p + r ≤ k)
    (β : Type) [Fintype β] [DecidableEq β] (σ : Matrix (PReg n q p r × β) (PReg n q p r × β) ℂ)
    (hσ : σ ∈ Rqc.stateSet (PReg n q p r × β))
    (hcap : CapH n q (fun A => D₀ * colourAlpha q k ^ A.card) p r β σ) {s : ℕ}
    (hs : llDecay q k D₀ t X ((G.edgeFinset.card : ℝ) / c) n ≤ s) :
    Rqc.Drel (annChanW p r β (reW G) s σ) (haarCE p r β (annChanW p r β (reW G) s σ)) ≤ t := by
  have hn2 : 2 ≤ n := by omega
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn2 hconn)
  have hMn := nine_mul_llM_add_one_le hq hk hD ht ht1 hK
  have hdecay : ∀ Y : TreeData (llDC q k D₀) (llM q k) G, Y.y s ≤ t := fun Y =>
    engine_decay_explicit (K := llK q k D₀ t n) (llDC_valid hq hk hD) (llRoom hq hk D₀) G Y hn hconn hc1
      hcut hcn ht ht1 (Nat.le_ceil _) hK hX hXc ((Nat.le_ceil _).trans (Nat.cast_le.2 hs))
  refine Drel_annChanW_le_of_mixId hw0 hw1 _ one_pos hσ fun δ hδ0 hδ1 _ => ?_
  have hpd := Rqc.posDef_mixId hσ.1 hσ.2 hδ0 hδ1
  have htr := Rqc.re_trace_mixId hσ.2 δ
  by_cases h0 : p = 0 ∨ r = 0
  · by_cases h1 : 1 ≤ p + r
    · -- one kind of copy
      obtain ⟨Y, hY⟩ := exists_treeData_oneKind hq hk hD h0 h1 hpr G hconn hn2 hMn β _ hpd htr
      rw [haarCE_annChanW p r β _ hw1, ← hY s]
      exact hdecay Y
    · -- no copy
      obtain rfl : p = 0 := by omega
      obtain rfl : r = 0 := by omega
      refine (Drel_haarCE_le_index_n 0 0 β (by omega) (posDef_annChanW 0 0 β _ hw0 hw1 s hpd)
        (by rw [trace_annChanW 0 0 β _ hw1]; exact htr)).trans (le_of_eq_of_le ?_ ht.le)
      simp
  · -- both kinds of copies
    obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
    obtain ⟨Y, hY⟩ := exists_treeData_mixed hq hk hD hpr G hconn hn2 hMn β _ hpd htr
      (latPair_mixId_le (by omega) (by omega) hσ hD hcap hδ0.le hδ1)
    rw [haarCE_annChanW (a + 1) (b + 1) β _ hw1, ← hY s]
    exact hdecay Y

/-- **The middle theorem.** `X` bounds `E/c` and `(E/κ) log |classes G κ|` for every cut level `κ`. -/
theorem aFwdLe_of_seed_logLog (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 3 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) {c : ℕ} (hc : IsMinCut G c) {X : ℝ} (hXc : (reE G : ℝ) / c ≤ X)
    (hX : ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
      (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 4 * llK q k (llD0 k β) (β ^ 2 / 16) n ≤ n) {T₁ m : ℕ}
    (hseed : ParErrLe (iidLawW n q (reW G) T₁) 1 1 (β ^ 2 / (64 * (k : ℝ) ^ 2)))
    (hm : T₁ + llTail q k (reE G) c n X β ≤ m) : AFwdLe (iidLawW n q (reW G) m) k β := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hc1, hcut, hcn⟩ := cut_facts hn2 hconn hc
  have hΔ : 0 < llGap q := pathGapGe_value_pos hq
  have hgap : PathGapGe q k (llGap q) := pathGapGe_value hq k
  have hE := reE_pos hn2 hconn
  have hEc : reE G = G.edgeFinset.card := reE_eq_card_edgeFinset G
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) hE
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hβ2 : β ^ 2 ≤ 1 := pow_le_one₀ hβ0.le hβ1
  have ht : 0 < β ^ 2 / 16 := by positivity
  have ht1 : β ^ 2 / 16 ≤ 1 := by linarith only [hβ2]
  unfold llTail at hm
  -- the entropy decay in every sector
  have hdecay : ∀ (s P R : ℕ), llDecay q k (llD0 k β) (β ^ 2 / 16) X ((reE G : ℝ) / c) n ≤ s → P + R ≤ k →
      ∀ (β' : Type) [Fintype β'] [DecidableEq β'] (σ : Matrix (PReg n q P R × β') (PReg n q P R × β') ℂ),
        σ ∈ Rqc.stateSet (PReg n q P R × β') → CapH n q (fun A => llD0 k β * colourAlpha q k ^ A.card) P R β' σ →
        Rqc.Drel (annChanW P R β' (reW G) s σ) (haarCE P R β' (annChanW P R β' (reW G) s σ)) ≤ β ^ 2 / 16 := by
    intro s P R hs hPR β' _ _ σ hσ hcap
    rw [hEc] at hs hXc
    exact Drel_state_le_logLog hq hk hn hconn hc1 hcut hcn hXc hX ht ht1 (one_le_llD0 k β) hK hPR β' σ hσ hcap hs
  intro p p' hpk
  by_cases h0 : p = 0 ∨ p' = 0
  · -- one kind of copy: no seed is needed
    refine parErrLe_iidLawW_of_Drel (reW G) hw0 hw1 m p p' hβ0.le fun α _ _ σ hσ _ => ?_
    have hcap : CapH n q (fun A => llD0 k β * colourAlpha q k ^ A.card) p p' α σ := by
      rcases h0 with rfl | rfl
      · trivial
      · cases p <;> trivial
    refine (hdecay m p p' (by omega) hpk α σ hσ hcap).trans ?_
    linarith only [sq_nonneg β]
  · -- both kinds of copies
    have hg0 := mlGap_pos hΔ hE c
    have hg1 := mlGap_le_one hq (by omega : 1 ≤ k) hΔ hgap hn2 hconn hc.1
    have hz0 : 0 < β ^ 2 / (64 * (k : ℝ) ^ 2) := by positivity
    have hz1 : 8 * ((p : ℝ) * p') * (β ^ 2 / (64 * (k : ℝ) ^ 2)) ≤ 1 := by
      have h1 : (p : ℝ) * p' ≤ k * k :=
        mul_le_mul (by exact_mod_cast (by omega : p ≤ k)) (by exact_mod_cast (by omega : p' ≤ k))
          (Nat.cast_nonneg _) hk0.le
      have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg β)
      have h4 := mul_le_mul_of_nonneg_left hβ2 (mul_nonneg hk0.le hk0.le)
      have h5 : 0 ≤ (k : ℝ) * k := mul_nonneg hk0.le hk0.le
      rw [← mul_div_assoc, div_le_one (by positivity)]
      linarith only [h3, h4, h5]
    refine parErrLe_iidLawW_of_le hw0 hw1
      (T := T₁ + llDecay q k (llD0 k β) (β ^ 2 / 16) X ((reE G : ℝ) / c) n + pkContr k (reE G) c (llGap q) β)
      (by omega) ?_
    refine parErrLe_iidLawW_of_filtered (t := β ^ 2 / 16)
      (c := (1 - mlGap (llGap q) (reE G) c) ^ pkContr k (reE G) c (llGap q) β) hq hk (by omega) hpk hw0 hw1 hβ0 hz0 hz1
      hseed ht.le (pow_nonneg (sub_nonneg.2 hg1) _) ?_ ?_ ?_ (le_of_eq (by ring))
      (one_sub_mlGap_pow_mul_le (by omega) hβ0 hg0 hg1 le_rfl)
    · intro P R hPR β' _ _ σ hσ _ hcap
      exact hdecay _ P R le_rfl hPR β' σ hσ hcap
    · intro β' _ _ Z hZ
      have h := hsN_annChanW_sub_haarCE_le hq hΔ hgap (by omega : 1 ≤ p + p') hpk hn2 hconn hc.1 β'
        (pkContr k (reE G) c (llGap q) β) Z
      rwa [hZ, sub_zero] at h
    · refine le_of_eq ?_
      rw [← mul_div_assoc, div_pow, div_eq_div_iff (by positivity) (by positivity)]
      ring

end StrongKDesign

end

import StrongDesign.StrongStatement
import StrongDesign.TheoremW
import StrongDesign.Theorem3a

/-!
# Strong additive-error 2-designs: assembly

Proofs of the four Props of `StrongStatement.lean` from `SameTypeWindows` (the relative-error bound for the experiments
with two forward or two backward queries) and the mixed-type bound `theorem1Mixed`.

## Main results

* `StrongDesign.strongDesignTheorem_of`, `strongDesignUniversal_of`, `strongDesignGrid_of`,
  `strongDesignBoundedDegree_of`: `SameTypeWindows → ` the respective Prop.

For a mixed pair the advantage is at most `τ(S)` or `τ(S^rev)` (`theorem1Mixed`); the routes bound both by `ε`
(Theorem 2 with Corollary 3b or 3a, `gridBrickwork`, `theoremWTau`). Same-type pairs use `SameTypeWindows`, whose window
count is bounded by `18 (log n + log (1/ε))` (`sameTypeCount_le`).
-/

open Real

noncomputable section

namespace StrongDesign

/-! ## Windows: monotonicity and reversal -/

theorem hasWindows_mono {n L R : ℕ} {S : Fin L → Edge n} {P Q : List (Edge n) → Prop} (hPQ : ∀ B, P B → Q B)
    (h : HasWindows S R P) : HasWindows S R Q := by
  obtain ⟨W, Bw, hP, hS⟩ := h
  exact ⟨W, Bw, fun k => hPQ _ (hP k), hS⟩

theorem hasWindows_rev_of {n L R : ℕ} {S : Fin L → Edge n} {P : List (Edge n) → Prop}
    (hP : ∀ B, P B → P B.reverse) (h : HasWindows S R P) : HasWindows (rev S) R P := by
  have h1 : Grid.HW (List.ofFn S) R P := h
  have h2 := Grid.HW_reverse hP R _ h1
  have h3 : List.ofFn (rev S) = (List.ofFn S).reverse := Grid.ofFn_rev S
  show Grid.HW (List.ofFn (rev S)) R P
  rw [h3]; exact h2

theorem gateGraph_reverse {n : ℕ} (B : List (Edge n)) : gateGraph B.reverse = gateGraph B := by
  unfold gateGraph
  congr 1
  ext z
  simp [List.mem_reverse]

theorem isWindow_reverse {n : ℕ} {B : List (Edge n)} (h : IsWindow B) : IsWindow B.reverse := by
  unfold IsWindow at *
  rw [gateGraph_reverse]; exact h

theorem matchingBound_reverse {n : ℕ} {f : ℕ → ℝ} {B : List (Edge n)} (h : MatchingBound n f B) :
    MatchingBound n f B.reverse := by
  intro A hA
  obtain ⟨Mt, h1, h2, h3, h4⟩ := h A hA
  exact ⟨Mt, fun e he => List.mem_reverse.2 (h1 e he), h2, h3, h4⟩

/-! ## Numerics -/

theorem sameTypeCount_le (n q : ℕ) (ε : ℝ) (hn : 1 ≤ n) (hq : 2 ≤ q) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    sameTypeCount n q ε ≤ 18 * (Real.log n + Real.log (1 / ε)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hx : (9 / 8 : ℝ) ≤ ((q : ℝ) + 1) ^ 2 / (4 * q) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hxpos : (0 : ℝ) < ((q : ℝ) + 1) ^ 2 / (4 * q) := by linarith
  have hlog : 1 / 9 ≤ Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hxpos
    have h2 : (((q : ℝ) + 1) ^ 2 / (4 * q))⁻¹ ≤ 8 / 9 := by
      rw [inv_le_comm₀ hxpos (by norm_num)]; linarith
    linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ Real.log n + Real.log (1 / ε) := by
    have a := Real.log_nonneg hn'
    have b : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    linarith
  unfold sameTypeCount
  have hc : 2 / Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) ≤ 18 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  exact mul_le_mul_of_nonneg_right hc hs

/-! ## Mixed pairs and `τ` -/

/-- Every mixed pair has advantage at most `ε` once `τ(S), τ(S^rev) ≤ ε`. -/
theorem mixed_le {n q : ℕ} [NeZero q] (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) (hT : EveryTouched S) (ε : ℝ)
    (h1 : tau (q := q) S ≤ ε) (h2 : tau (q := q) (rev S) ≤ ε) (Q₁ Q₂ : Query) (hne : Q₁.forward ≠ Q₂.forward)
    (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α) : advantage S Q₁ Q₂ x ≤ ε := by
  refine ((theorem1Mixed n q hq L S hT Q₁ Q₂ hne).1 α x).trans ?_
  cases Q₂ <;> simp only [tauFor] <;> assumption

theorem tau_le_of_alphaAt {n q : ℕ} [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {L : ℕ} (S : Fin L → Edge n)
    (hT : EveryTouched S) (ε : ℝ) (hα : ∀ y, alphaAt q S y ≤ ε / n) : tau (q := q) S ≤ ε := by
  refine (theorem2 n q hq hn L S hT).2.1.trans ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc ∑ y, alphaAt q S y ≤ ∑ _y : Fin n, ε / n := Finset.sum_le_sum fun y _ => hα y
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

theorem one_le_of_ge_510 {R : ℕ} {a : ℝ} (ha : 0 ≤ a) (h : a + 510 ≤ R) : 1 ≤ R := by
  have : (1 : ℝ) ≤ R := by linarith
  exact_mod_cast this

/-! ## Theorem 3b route -/

theorem sigmaF_nonneg {n : ℕ} {f : ℕ → ℝ} (hf : AdmissibleF n f) : 0 ≤ sigmaF n f := by
  unfold sigmaF
  refine Finset.sum_nonneg fun s hs => ?_
  rw [Finset.mem_Icc] at hs
  have := hf.1 s hs.1 hs.2
  positivity

theorem tau_le_3b {n q L R : ℕ} [NeZero q] (S : Fin L → Edge n) (f : ℕ → ℝ) (ε : ℝ) (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hf : AdmissibleF n f)
    (hW : HasWindows S R (fun B => IsWindow B ∧ MatchingBound n f B))
    (hR : 54 * sigmaF n f + 97 * Real.log ((n : ℝ) ^ 2 / ε) + 510 ≤ R) : tau (q := q) S ≤ ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : 0 ≤ Real.log ((n : ℝ) ^ 2 / ε) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hε]
    nlinarith
  have hσ := sigmaF_nonneg hf
  have hR1 := one_le_of_ge_510 (a := 54 * sigmaF n f + 97 * Real.log ((n : ℝ) ^ 2 / ε)) (by positivity) hR
  have hT := Grid.everyTouched_of hn S hR1 (hasWindows_mono (fun B hB => hB.1) hW)
  refine tau_le_of_alphaAt hq hn S hT ε fun y => ?_
  rw [Grid.alphaAt_eq_alphaFrom]
  refine corollary3b n q L R S {y} f (ε / n) hq hn hf hW (by positivity) ?_ ?_
  · rw [div_le_one hn0]; linarith
  · have : (n : ℝ) / (ε / n) = (n : ℝ) ^ 2 / ε := by field_simp
    rw [this]; exact hR

theorem strongDesignTheorem_of (h : SameTypeWindows) : StrongDesignTheorem := by
  intro n q _ L R S f ε hn hq hε hε1 hf hW hR Q₁ Q₂ α _ _ x
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : 0 ≤ Real.log ((n : ℝ) ^ 2 / ε) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hε]
    nlinarith
  have hσ := sigmaF_nonneg hf
  by_cases hfw : Q₁.forward = Q₂.forward
  · refine h n q L R S ε hn hq hε hε1 (hasWindows_mono (fun B hB => hB.1) hW) ?_ Q₁ Q₂ hfw α x
    refine (sameTypeCount_le n q ε (by omega) hq hε hε1).trans ?_
    have e : Real.log ((n : ℝ) ^ 2 / ε) = 2 * Real.log n + Real.log (1 / ε) := by
      rw [Real.log_div (by positivity) hε.ne', one_div, Real.log_inv, Real.log_pow]; push_cast; ring
    have a := Real.log_nonneg hn1
    have b : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    rw [e] at hR hlog
    linarith
  · have hR1 := one_le_of_ge_510 (a := 54 * sigmaF n f + 97 * Real.log ((n : ℝ) ^ 2 / ε)) (by positivity) hR
    have hT := Grid.everyTouched_of hn S hR1 (hasWindows_mono (fun B hB => hB.1) hW)
    refine mixed_le hq S hT ε (tau_le_3b S f ε hn hq hε hε1 hf hW hR) ?_ Q₁ Q₂ hfw α x
    refine tau_le_3b (rev S) f ε hn hq hε hε1 hf ?_ hR
    exact hasWindows_rev_of (fun B hB => ⟨isWindow_reverse hB.1, matchingBound_reverse hB.2⟩) hW

/-! ## Theorem 3a route -/

theorem tau_le_3a {n q L R : ℕ} [NeZero q] (S : Fin L → Edge n) (ε : ℝ) (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hW : HasWindows S R IsWindow) (hT : EveryTouched S)
    (hR : 3.11 * (n - 2 : ℝ) + 4.49 * Real.log (n / ε) ≤ R) : tau (q := q) S ≤ ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine tau_le_of_alphaAt hq hn S hT ε fun y => ?_
  refine corollary3aNumeric n q L R S y (ε / n) hq hn (by positivity) ?_ hW ?_
  · rw [div_le_one hn0]
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  · rw [one_div_div]; exact hR

theorem strongDesignUniversal_of (h : SameTypeWindows) : StrongDesignUniversal := by
  intro n q _ L R S ε hn hq hε hε1 hW hR hcnt Q₁ Q₂ α _ _ x
  by_cases hfw : Q₁.forward = Q₂.forward
  · exact h n q L R S ε hn hq hε hε1 hW hcnt Q₁ Q₂ hfw α x
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < Real.log (n / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
    have hR1 : 1 ≤ R := by
      have : (0 : ℝ) < R := by nlinarith
      exact_mod_cast this
    have hT := Grid.everyTouched_of hn S hR1 hW
    have hW' := hasWindows_rev_of (fun B hB => isWindow_reverse hB) hW
    refine mixed_le hq S hT ε (tau_le_3a S ε hn hq hε hε1 hW hT hR) ?_ Q₁ Q₂ hfw α x
    exact tau_le_3a (rev S) ε hn hq hε hε1 hW' (Grid.everyTouched_of hn (rev S) hR1 hW') hR

/-! ## Grid -/

theorem strongDesignGrid_of (h : SameTypeWindows) : StrongDesignGrid := by
  intro L q M R _ S ε hL hq hε hε1 hW hR Q₁ Q₂ α _ _ x
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLL : 2 ≤ L * L := by nlinarith
  have hWin : HasWindows S R IsWindow := hasWindows_mono (fun B hB => Grid.isWindow_of_grid (by omega) hB) hW
  have hb : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hlL : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL1
  have e : Real.log ((L : ℝ) ^ 4 / ε) = 4 * Real.log L + Real.log (1 / ε) := by
    rw [Real.log_div (by positivity) hε.ne', one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  by_cases hfw : Q₁.forward = Q₂.forward
  · refine h (L * L) q M R S ε hLL hq hε hε1 hWin ?_ Q₁ Q₂ hfw α x
    refine (sameTypeCount_le (L * L) q ε (by omega) hq hε hε1).trans ?_
    have e2 : Real.log ((L * L : ℕ) : ℝ) = 2 * Real.log L := by
      push_cast; rw [Real.log_mul (by positivity) (by positivity)]; ring
    rw [e] at hR
    rw [e2]
    linarith
  · have hlog : 0 ≤ Real.log ((L : ℝ) ^ 4 / ε) := by rw [e]; linarith
    have hR1 := one_le_of_ge_510 (a := 756 * (L : ℝ) + 97 * Real.log ((L : ℝ) ^ 4 / ε)) (by positivity) hR
    have hT := Grid.everyTouched_of hLL S hR1 hWin
    obtain ⟨h1, h2⟩ := gridBrickwork L q M R S ε hL hq hε hε1 hW hR
    exact mixed_le hq S hT ε h1 h2 Q₁ Q₂ hfw α x

/-! ## Bounded degree -/

theorem isWindow_of_coversG {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) {B : List (Edge n)}
    (h : CoversG G B) : IsWindow B := by
  refine hG.mono (fun x y hxy => ?_)
  unfold gateGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  obtain ⟨e, he, hs⟩ := h x y hxy
  exact ⟨⟨e, he, hs.symm⟩, hxy.ne⟩

theorem strongDesignBoundedDegree_of (h : SameTypeWindows) : StrongDesignBoundedDegree := by
  intro n q _ G _ Δ lam ε L R S hq hn hG hdeg hl hlt hlq hε hε1 hSadj hW hR hcnt Q₁ Q₂ α _ _ x
  by_cases hfw : Q₁.forward = Q₂.forward
  · exact h n q L R S ε hn hq hε hε1 (hasWindows_mono (fun B hB => isWindow_of_coversG hG hB) hW) hcnt Q₁ Q₂ hfw α x
  · open WProof in
    have hR1 : 1 ≤ R := by
      set Ω := omegaDeg lam Δ with hΩdef
      have hl0 : 0 < lam := by linarith
      have hΩ : ∀ o, volW G lam o ≤ Ω := fun o => omegaDegree n G Δ lam o hG hdeg hlt hl
      have hΔ := one_le_Δ hn hG hdeg
      have hΩ1 : 1 < Ω := (one_lt_volW G hl0 hn ⟨0, by omega⟩).trans_le (hΩ _)
      have hρ0 : 0 < rhoW q lam Δ Ω := by
        have := cU_pos q lam hlq
        have := m0U_pos q lam hlq
        have : (0 : ℝ) < Δ := by exact_mod_cast hΔ
        unfold rhoW
        have : (0 : ℝ) < Ω := by linarith
        positivity
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hnε : 1 < (n : ℝ) / ε := by
        rw [lt_div_iff₀ hε]; linarith
      have hnum0 : 0 < G.diam * Real.log lam + 2 * Real.log Ω + Real.log (n / ε) := by
        have a1 : 0 ≤ (G.diam : ℝ) * Real.log lam := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hl)
        have a2 : 0 < Real.log Ω := Real.log_pos hΩ1
        have a3 : 0 < Real.log (n / ε) := Real.log_pos hnε
        linarith
      have : (0 : ℝ) < R := (div_pos hnum0 hρ0).trans_le hR
      exact_mod_cast this
    have hT := WProof.everyTouched_of hn hG S hR1 hW
    obtain ⟨h1, h2⟩ := theoremWTau n q G Δ lam ε L R S hq hn hG hdeg hl hlt hlq hε hε1 hSadj hW hR
    exact mixed_le hq S hT ε h1 h2 Q₁ Q₂ hfw α x

end StrongDesign

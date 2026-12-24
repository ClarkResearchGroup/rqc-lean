import StrongDesign.StrongStatement
import StrongDesign.TheoremW
import StrongDesign.Coins

/-!
# Strong additive-error 2-designs: assembly for bounded-degree graphs

`strongDesignBoundedDegree_of : SameTypeWindows → StrongDesignBoundedDegree` (`StrongStatement.lean`). For a mixed pair the
advantage is at most `τ(S)` or `τ(S^rev)` (`theorem1Mixed`), and `theoremWTau` bounds both by `ε`. Same-type pairs use
`SameTypeWindows` (the relative-error bound for two forward or two backward queries), whose window count is bounded by
`18 (log n + log (1/ε))` (`sameTypeCount_le`). The route through Corollary 3b (`strongDesignTheorem_of`) is in
`Misc/StrongDesign/StrongAssembly.lean`.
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

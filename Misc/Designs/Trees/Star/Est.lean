import Designs.Strong.Additive.SecondMoments.Trees.Star.Est

/-!
# Weakly good sites stay weakly good with a relaxed threshold

Setting of `Designs/Strong/Additive/SecondMoments/Trees/Star/Est.lean`: `T : IsDaryTree d H root par ht`, `2 ≤ n`,
`2 ≤ q`, `p = coefP q ≥ 4/5`.

## Main definitions (namespace `StrongDesign`)

* `riseEv d a b a' b'`: some star with `b · inact ≤ a d` at the start later has `b' · inact > a' d`.

## Main results

* `wkAt_mono` (in the configuration), `wkAt_of_le` (in the threshold).
* `IsDaryTree.riseEv_half_le`, `IsDaryTree.riseEv_mid_le`: the probabilities of `riseEv d 1 2 11 20` and
  `riseEv d 11 20 3 5` are at most `#stars · (1 / 2 ^ (d / 20) + 2 (1 - p) L / (#(ownEdges z) 2 ^ M))` with
  `M = 11 d / 20 + 1`, resp. `M = 3 d / 5 + 1`.
* `IsDaryTree.wkAt_of_not_riseEv`: outside `riseEv d a b a' b'`, `wkAt a b j x D₀ → wkAt a' b' j x (path s'')`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Definitions -/

/-- Some star of the subtree of `z` with `b · inact ≤ a d` at the start has `a' d < b' · inact` at some step `≤ L`. -/
def riseEv (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (d a b a' b' : ℕ) (z : Fin n)
    (D₀ : Finset (Fin n)) (L : ℕ) : Set (Fin L → OwnGate root par z) :=
  {γ | ∃ y ∈ starsOf par ht z, b * starInact root par y D₀ ≤ a * d ∧
    ∃ s ≤ L, a' * d < b' * starInact root par y (pathOf root par z γ D₀ s)}

/-! ## Monotonicity -/

open Classical in
/-- `wkAt` is monotone in the configuration. -/
theorem wkAt_mono (root : Fin n) (par : Fin n → Fin n) (d a b : ℕ) {D D' : Finset (Fin n)} (hD : D ⊆ D') :
    ∀ (j : ℕ) (x : Fin n), wkAt root par d a b j x D → wkAt root par d a b j x D'
  | 0, _, _ => trivial
  | 1, x, h => by
    simp only [wkAt] at h ⊢
    exact (Nat.mul_le_mul_left b (starInact_anti hD)).trans h
  | j + 2, x, h => by
    simp only [wkAt] at h ⊢
    exact h.trans (Nat.mul_le_mul_left 20
      (card_filter_le_of_imp fun c _ hc => wkAt_mono root par d a b hD (j + 1) c hc))

open Classical in
/-- `wkAt` is monotone in the threshold: `a / b ≤ a' / b'`. -/
theorem wkAt_of_le (root : Fin n) (par : Fin n → Fin n) (d : ℕ) {a b a' b' : ℕ} (hb : 0 < b)
    (hab : a * b' ≤ a' * b) (D : Finset (Fin n)) :
    ∀ (j : ℕ) (x : Fin n), wkAt root par d a b j x D → wkAt root par d a' b' j x D
  | 0, _, _ => trivial
  | 1, x, h => by
    simp only [wkAt] at h ⊢
    refine Nat.le_of_mul_le_mul_left ?_ hb
    calc b * (b' * starInact root par x D) = b' * (b * starInact root par x D) := by ring
      _ ≤ b' * (a * d) := Nat.mul_le_mul_left b' h
      _ = (a * b') * d := by ring
      _ ≤ (a' * b) * d := Nat.mul_le_mul_right d hab
      _ = b * (a' * d) := by ring
  | j + 2, x, h => by
    simp only [wkAt] at h ⊢
    exact h.trans (Nat.mul_le_mul_left 20
      (card_filter_le_of_imp fun c _ hc => wkAt_of_le root par d hb hab D (j + 1) c hc))

theorem wkAt_half_mid (D : Finset (Fin n)) (j : ℕ) (x : Fin n) (h : wkAt root par d 1 2 j x D) :
    wkAt root par d 11 20 j x D :=
  wkAt_of_le root par d (by norm_num) (by norm_num) D j x h

theorem wkAt_mid_wide (D : Finset (Fin n)) (j : ℕ) (x : Fin n) (h : wkAt root par d 11 20 j x D) :
    wkAt root par d 3 5 j x D :=
  wkAt_of_le root par d (by norm_num) (by norm_num) D j x h

/-! ## Stars from a fixed start -/

/-- **A star from a fixed start, generic thresholds.** Let `M ≤ i` whenever `a' d < b' i`, and
`2 ^ (i + 1) / 2 ^ M ≤ B` whenever `b i ≤ a d`. The probability of `riseEv d a b a' b'` is at most
`#(starsOf z) · (B + 2 (1 - p) L / (#(ownEdges z) 2 ^ M))`. -/
theorem IsDaryTree.riseEv_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (z : Fin n) (L : ℕ) (D₀ : Finset (Fin n)) {a b a' b' M : ℕ} {B : ℝ}
    (hM : ∀ i : ℕ, a' * d < b' * i → M ≤ i) (hB : ∀ i : ℕ, b * i ≤ a * d → (2 : ℝ) ^ (i + 1) / 2 ^ M ≤ B)
    (hB0 : 0 ≤ B) :
    Rqc.wordProb (ownW q root par z) L (riseEv root par ht d a b a' b' z D₀ L) ≤
      #(starsOf par ht z) * (B + 2 * (1 - coefP q) * L / (#(ownEdges root par z) * 2 ^ M)) := by
  have hp1 := Coins.coefP_le_one q
  unfold riseEv
  refine wordProb_exists_le (ownW_nonneg q root par z) (starsOf par ht z)
    (fun y γ => b * starInact root par y D₀ ≤ a * d ∧
      ∃ s ≤ L, a' * d < b' * starInact root par y (pathOf root par z γ D₀ s)) ?_
  intro y hy
  obtain ⟨hyz, hy1⟩ := mem_starsOf.1 hy
  by_cases h0 : b * starInact root par y D₀ ≤ a * d
  · have hsub : {γ : Fin L → OwnGate root par z | b * starInact root par y D₀ ≤ a * d ∧
        ∃ s ≤ L, a' * d < b' * starInact root par y (pathOf root par z γ D₀ s)} ⊆
        {γ | ∃ (k : ℕ) (hk : k ≤ L), M ≤ starInact root par y (localRun root par z (wordTake γ k hk) D₀)} := by
      rintro γ ⟨-, s, hs, h⟩
      rw [pathOf_eq γ D₀ hs] at h
      exact ⟨s, hs, hM _ h⟩
    refine (wordProb_mono_set (ownW_nonneg q root par z) hsub).trans
      ((T.star_stays_good hn hq hy1 hyz M L D₀).trans ?_)
    linarith [hB _ h0]
  · have hemp : {γ : Fin L → OwnGate root par z | b * starInact root par y D₀ ≤ a * d ∧
        ∃ s ≤ L, a' * d < b' * starInact root par y (pathOf root par z γ D₀ s)} = ∅ := by
      ext γ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h => absurd h h0
    rw [hemp, Rqc.wordProb_empty]
    have hE : (0 : ℝ) < #(ownEdges root par z) := by
      rcases Nat.eq_zero_or_pos #(ownEdges root par z) with h | h
      · exact absurd h (T.ownEdges_nonempty hn z).card_pos.ne'
      · exact_mod_cast h
    have : (0 : ℝ) ≤ 2 * (1 - coefP q) * L / (#(ownEdges root par z) * 2 ^ M) :=
      div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)
    linarith

/-- **From half good to `11/20`.** The probability that a star of the subtree of `z` with `2 · inact ≤ d` at `D₀`
has `11 d < 20 · inact` at some step `≤ L` is at most
`#(starsOf z) · (1 / 2 ^ (d / 20) + 2 (1 - p) L / (#(ownEdges z) 2 ^ (11 d / 20 + 1)))`. -/
theorem IsDaryTree.riseEv_half_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (z : Fin n) (L : ℕ) (D₀ : Finset (Fin n)) :
    Rqc.wordProb (ownW q root par z) L (riseEv root par ht d 1 2 11 20 z D₀ L) ≤
      #(starsOf par ht z) *
        (1 / 2 ^ (d / 20) + 2 * (1 - coefP q) * L / (#(ownEdges root par z) * 2 ^ (11 * d / 20 + 1))) := by
  refine T.riseEv_le hn hq z L D₀ (fun i h => by omega) (fun i h => ?_) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **From `11/20` to `3/5`.** The probability that a star of the subtree of `z` with `20 · inact ≤ 11 d` at `D₀`
has `3 d < 5 · inact` at some step `≤ L` is at most
`#(starsOf z) · (1 / 2 ^ (d / 20) + 2 (1 - p) L / (#(ownEdges z) 2 ^ (3 d / 5 + 1)))`. -/
theorem IsDaryTree.riseEv_mid_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (z : Fin n) (L : ℕ) (D₀ : Finset (Fin n)) :
    Rqc.wordProb (ownW q root par z) L (riseEv root par ht d 11 20 3 5 z D₀ L) ≤
      #(starsOf par ht z) *
        (1 / 2 ^ (d / 20) + 2 * (1 - coefP q) * L / (#(ownEdges root par z) * 2 ^ (3 * d / 5 + 1))) := by
  refine T.riseEv_le hn hq z L D₀ (fun i h => by omega) (fun i h => ?_) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-! ## Deterministic consequences -/

open Classical in
/-- **Weakly good sites stay weakly good with a relaxed threshold.** Outside `riseEv d a b a' b'`, for every `x` of
height `j` in the subtree of `z` and every `s'' ≤ L`: weakly good at `D₀` with threshold `a / b` implies weakly good
at step `s''` with threshold `a' / b'`. -/
theorem IsDaryTree.wkAt_of_not_riseEv (T : IsDaryTree d H root par ht) {a b a' b' : ℕ} {z : Fin n} {L : ℕ}
    {γ : Fin L → OwnGate root par z} {D₀ : Finset (Fin n)} (hγ : γ ∉ riseEv root par ht d a b a' b' z D₀ L)
    {s'' : ℕ} (hs'' : s'' ≤ L) :
    ∀ (j : ℕ) (x : Fin n), x ∈ darySub par z → ht x = j → wkAt root par d a b j x D₀ →
      wkAt root par d a' b' j x (pathOf root par z γ D₀ s'')
  | 0, _, _, _, _ => trivial
  | 1, x, hx, hhx, h => by
    simp only [wkAt] at h ⊢
    by_contra hcon
    unfold riseEv at hγ
    exact hγ ⟨x, mem_starsOf.2 ⟨hx, hhx⟩, h, s'', hs'', by omega⟩
  | j + 2, x, hx, hhx, h => by
    simp only [wkAt] at h ⊢
    have hle := card_filter_le_of_imp (s := daryChildren root par x)
      (p := fun c => wkAt root par d a b (j + 1) c D₀)
      (p' := fun c => wkAt root par d a' b' (j + 1) c (pathOf root par z γ D₀ s''))
      (fun c hc hce => IsDaryTree.wkAt_of_not_riseEv T hγ hs'' (j + 1) c (child_mem_darySub hx hc)
        (by have := T.ht_child hc; omega) hce)
    omega

end StrongDesign

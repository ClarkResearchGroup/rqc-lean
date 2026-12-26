import Misc.Designs.StrongDesign.Theorem3bBands
import Misc.Designs.StrongDesign.Theorem3bTail
import Misc.Designs.StrongDesign.Coins
import Misc.Designs.StrongDesign.DepthStatement
import Misc.Designs.StrongDesign.Theorem3a
import Misc.Designs.StrongDesign.Theorem3bRun
import Misc.Designs.StrongDesign.WallBasic

/-!
# Theorem 3b, the pathwise part: on `Good` the run is absorbed (Steps 0, 2 and 5 of note §4)

Note `Designs/TwoCopies/note/depth_proofs.md`, Section 4.

## Main results (namespace `StrongDesign.Thm3b`)

* `absorbed_of_good`: if `θ M ≥ n + b`, the coins are in `Good θ b M` and
  `R > 2 + 4b/θ + 2 H(b) + (16/θ) Σ_f`, then the conflict-indexed run of `S` from any set ends absorbed.
* `alpha_le_markov`: `alpha(S, V) ≤ ∑_{a, k < M} E[G a k]` for any nonnegative family `G` that is `≥ 1` on the bad
  event of the pair `(a, a + k + 1)` (Lemma I, the union bound and the pathwise statement combined).
-/

open Finset StrongDesign.Coins

noncomputable section

namespace StrongDesign.Thm3b

variable {n : ℕ}

/-- The run of `G 0, G 1, …, G (k − 1)`. -/
def iterC (G : ℕ → List (Edge n)) (s : Finset (Fin n) × ℕ) (ξ : ℕ → Bool) : ℕ → Finset (Fin n) × ℕ
  | 0 => s
  | k + 1 => runC (G k) (iterC G s ξ k) ξ

theorem runC_flatten (G : ℕ → List (Edge n)) (s : Finset (Fin n) × ℕ) (ξ : ℕ → Bool) (R : ℕ) :
    runC (List.ofFn fun k : Fin R => G k).flatten s ξ = iterC G s ξ R := by
  induction R with
  | zero => simp [iterC]
  | succ R ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, runC_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.flatten_singleton]
    rw [ih]; rfl

/-- Step 2: along the run the size is `|V| + Sum(0, c)` and fewer than `M` coins are used. -/
theorem inv_step {θ : ℝ} {b M : ℕ} {ξ : ℕ → Bool} (hG : Good θ b M ξ) (hM : (n : ℝ) + b ≤ θ * M)
    {V : Finset (Fin n)} (hV : 1 ≤ V.card) (s : Finset (Fin n) × ℕ) (e : Edge n)
    (hs : (s.1.card : ℤ) = V.card + csum ξ 0 s.2 ∧ s.2 < M) (hc : IsConflict s.1 e) :
    ((step s.1 e (ξ s.2)).card : ℤ) = V.card + csum ξ 0 (s.2 + 1) ∧ s.2 + 1 < M := by
  have h1 := card_step_conflict hc (ξ s.2)
  have h3 : csum ξ s.2 (s.2 + 1) = xv (ξ s.2) := by simp [csum]
  have h4 := csum_add ξ (Nat.zero_le s.2) (Nat.le_succ s.2)
  have hcard : ((step s.1 e (ξ s.2)).card : ℤ) = V.card + csum ξ 0 (s.2 + 1) := by
    rw [h1, hs.1, ← h4, h3]; ring
  refine ⟨hcard, ?_⟩
  by_contra hlt
  have hMeq : s.2 + 1 = M := by have := hs.2; omega
  have hgood := hG 0 M (Nat.zero_le _) le_rfl
  rw [← hMeq] at hgood
  have hle : (step s.1 e (ξ s.2)).card ≤ n := by
    have := Finset.card_le_univ (step s.1 e (ξ s.2)); simpa using this
  have hR : ((step s.1 e (ξ s.2)).card : ℝ) = V.card + (csum ξ 0 (s.2 + 1) : ℝ) := by exact_mod_cast hcard
  have hle' : ((step s.1 e (ξ s.2)).card : ℝ) ≤ n := by exact_mod_cast hle
  have hV' : (1 : ℝ) ≤ V.card := by exact_mod_cast hV
  rw [hMeq] at hgood hR
  push_cast at hgood
  nlinarith

/-- Steps 0, 2–5: on `Good` the conflict-indexed run of `S` ends absorbed. -/
theorem absorbed_of_good {L R b M : ℕ} {S : Fin L → Edge n} {f : ℕ → ℝ} (hf : AdmissibleF n f)
    (hS : HasWindows S R fun B => IsWindow B ∧ MatchingBound n f B) {θ : ℝ} (hθ : 0 < θ) (hb : 1 ≤ b)
    (hM : (n : ℝ) + b ≤ θ * M) (hR : 2 + 4 * b / θ + 2 * bandCount n b + 16 / θ * sigmaF n f < R)
    {V : Finset (Fin n)} (hV : ¬ Absorbed V) {ξ : ℕ → Bool} (hG : Good θ b M ξ) :
    Absorbed (runC (List.ofFn S) (V, 0) ξ).1 := by
  by_contra hfin
  obtain ⟨W, Bw, hP, hSeq⟩ := hS
  set Bw' : ℕ → List (Edge n) := fun k => if h : k < R then Bw ⟨k, h⟩ else [] with hBw'
  set W' : ℕ → List (Edge n) := fun k => if h : k < R + 1 then W ⟨k, h⟩ else [] with hW'
  set G : ℕ → List (Edge n) := fun k => Bw' k ++ W' (k + 1) with hGdef
  have hfun : (fun k : Fin R => Bw k ++ W k.succ) = fun k : Fin R => G k := by
    funext k
    simp only [hGdef, hBw', hW', k.isLt, dite_true, show (k : ℕ) + 1 < R + 1 by omega]
    rfl
  set s0 := runC (W 0) (V, 0) ξ with hs0
  have hfinal : runC (List.ofFn S) (V, 0) ξ = iterC G s0 ξ R := by
    rw [hSeq, runC_append, hfun, runC_flatten]
  set st := iterC G s0 ξ with hst
  have hst_succ : ∀ k, st (k + 1) = runC (G k) (st k) ξ := fun k => rfl
  rw [hfinal] at hfin
  have hVne : 1 ≤ V.card := by
    rcases Nat.eq_zero_or_pos V.card with h | h
    · exact absurd (Or.inl (Finset.card_eq_zero.1 h)) hV
    · exact h
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hM
      have : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp at hM; linarith
    · exact h
  -- the invariant
  set Pinv : Finset (Fin n) × ℕ → Prop := fun s => (s.1.card : ℤ) = V.card + csum ξ 0 s.2 ∧ s.2 < M
  have hpres : ∀ s e, Pinv s → IsConflict s.1 e → Pinv (step s.1 e (ξ s.2), s.2 + 1) :=
    fun s e hs hc => inv_step hG hM hVne s e hs hc
  have hinv : ∀ k, Pinv (st k) := by
    intro k
    induction k with
    | zero => exact runC_inv Pinv ξ hpres (W 0) (V, 0) ⟨by simp [csum_self], hM0⟩
    | succ k ih => rw [hst_succ]; exact runC_inv Pinv ξ hpres (G k) (st k) ih
  -- every window starts alive
  have halive : ∀ k ≤ R, ¬ Absorbed (st k).1 := by
    intro k hk habs
    have : ∀ j, Absorbed (st (k + j)).1 := by
      intro j
      induction j with
      | zero => exact habs
      | succ j ih =>
        rw [← add_assoc, hst_succ, runC_of_absorbed _ ih]; exact ih
    have := this (R - k)
    rw [show k + (R - k) = R by omega] at this
    exact hfin this
  -- the sequences
  set s : ℕ → ℕ := fun k => (st k).1.card with hsdef
  set C : ℕ → ℕ := fun k => (st k).2 with hCdef
  have hmono : ∀ k, C k ≤ C (k + 1) := fun k => by
    simp only [hCdef, hst_succ]; exact le_runC_snd _ _ _
  have hmono' : ∀ k j, C k ≤ C (k + j) := by
    intro k j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact le_trans ih (hmono (k + j))
  have hgap : ∀ k < R, f (min (s k) (n - s k)) ≤ 2 * ((C (k + 1) : ℝ) - C k) ∧ C k + 1 ≤ C (k + 1) := by
    intro k hk
    have hA := halive k hk.le
    have hMB := (hP ⟨k, hk⟩).2 (st k).1 hA
    obtain ⟨Mt, hmem, hconf, hdisj, hcard⟩ := hMB
    have hBk : Bw' k = Bw ⟨k, hk⟩ := by simp only [hBw', hk, dite_true]
    have hlem := matching_le_conflicts (Bw' k) (st k).1 (st k).2 ξ Mt (by rw [hBk]; exact hmem) hconf hdisj
    rw [Prod.mk.eta] at hlem
    have hmid : (runC (Bw' k) (st k) ξ).2 ≤ C (k + 1) := by
      simp only [hCdef, hst_succ, hGdef, runC_append]; exact le_runC_snd _ _ _
    have hnat : Mt.card + C k ≤ C (k + 1) := le_trans hlem hmid
    have hs1 : 1 ≤ min (s k) (n - s k) := by
      have h1 : 1 ≤ s k := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h => hA (Or.inl h))
      have h2 := card_lt_of_not_absorbed hA
      simp only [hsdef] at h1 ⊢
      omega
    have hs2 : min (s k) (n - s k) ≤ n / 2 := by omega
    have hf1 := hf.1 _ hs1 hs2
    have hR' : (Mt.card : ℝ) + C k ≤ C (k + 1) := by exact_mod_cast hnat
    have hMt1 : 1 ≤ Mt.card := by
      have : (1 : ℝ) ≤ Mt.card := le_trans hf1 hcard
      exact_mod_cast this
    have hcard' : f (min (s k) (n - s k)) ≤ Mt.card := hcard
    exact ⟨by linarith only [hR', hcard', hf1], by omega⟩
  have hbound := windows_le (s := s) (C := C) (R := R) hf hθ hb
    (fun k hk => by
      have hA := halive k hk.le
      exact ⟨Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h => hA (Or.inl h)),
        card_lt_of_not_absorbed hA⟩)
    (fun k _ => hmono k)
    (fun k hk => by
      have := (hgap k hk).2
      have : ((C k + 1 : ℕ) : ℝ) ≤ C (k + 1) := by exact_mod_cast this
      push_cast at this; linarith)
    (fun k hk => by have := (hgap k hk).1; linarith)
    (fun k l hkl hl => by
      obtain ⟨j, rfl⟩ : ∃ j, l = k + j := ⟨l - k, by omega⟩
      have hCkl := hmono' k j
      have hCl := (hinv (k + j)).2
      have hgood := hG (C k) (C (k + j)) hCkl hCl.le
      have h1 := (hinv k).1
      have h2 := (hinv (k + j)).1
      have h3 := csum_add ξ (Nat.zero_le (C k)) hCkl
      have hdiff : ((s (k + j) : ℤ) - s k) = csum ξ (C k) (C (k + j)) := by
        simp only [hsdef, hCdef] at h1 h2 h3 ⊢; rw [h1, h2, ← h3]; ring
      have hdiffR : ((s (k + j) : ℝ) - s k) = (csum ξ (C k) (C (k + j)) : ℝ) := by exact_mod_cast hdiff
      linarith)
  linarith

/-- Lemma I, the union bound and the pathwise statement: `alpha` is bounded by the expected Markov majorants. -/
theorem alpha_le_markov {L : ℕ} (q : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)) {θ : ℝ} {b M : ℕ}
    (G : ℕ → ℕ → (ℕ → Bool) → ℝ) (hG0 : ∀ a k ξ, 0 ≤ G a k ξ)
    (hG1 : ∀ a k ξ, (csum ξ a (a + k + 1) : ℝ) < θ * (k + 1) - b → 1 ≤ G a k ξ)
    (hdet : ∀ ξ, Good θ b M ξ → Absorbed (runC (List.ofFn S) (V, 0) ξ).1) (N : ℕ) (hN : L ≤ N) :
    alphaFrom q S V ≤ ∑ a ∈ range M, ∑ k ∈ range M, ∑ ω : Fin N → Bool, wt q ω * G a k (extC ω) := by
  rw [alphaFrom_eq_ex, ex_eq_sum_runC q _ V notAbs N (by simpa using hN)]
  have hpt : ∀ ω : Fin N → Bool, wt q ω * notAbs (runC (List.ofFn S) (V, 0) (extC ω)).1 ≤
      wt q ω * ∑ a ∈ range M, ∑ k ∈ range M, G a k (extC ω) := by
    intro ω
    refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg q ω)
    by_cases hg : Good θ b M (extC ω)
    · have h0 : notAbs (runC (List.ofFn S) (V, 0) (extC ω)).1 = 0 := by simp [notAbs, hdet _ hg]
      rw [h0]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hG0 _ _ _
    · have := one_le_of_not_good hG0 hG1 hg
      unfold notAbs
      split_ifs <;> linarith
  calc _ ≤ ∑ ω : Fin N → Bool, wt q ω * ∑ a ∈ range M, ∑ k ∈ range M, G a k (extC ω) :=
        Finset.sum_le_sum fun ω _ => hpt ω
    _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

end StrongDesign.Thm3b

import Misc.Designs.Sharpenings.BlockFreeCross
import Misc.Designs.Sharpenings.BlockFreeBands
import Misc.Designs.StrongDesign.DepthStatement
import Misc.Designs.StrongDesign.Theorem3bPath
import Misc.Designs.StrongDesign.Theorem3bRun
import Misc.Designs.StrongDesign.Theorem3bTail

/-!
# The block-free pathwise argument

On the event `Good`, the conflict-indexed run of `S` from a non-absorbed set is absorbed, provided
`L ≥ τ(1) (3 + 4b/θ + 2 H(b)) + (8/θ) ∑_s τ(s)` with `τ = crossTime S`.

The gate list is cut greedily into stretches: a stretch starts at a position `t`, where the current set has smaller side
`u`, and has `τ(u)` gates. A complete stretch contains a gate crossing the current set, hence a conflict, so every
complete stretch advances the coin counter by at least one, and `windows_weighted_le` bounds the total length of the
complete stretches. The last stretch is incomplete and has at most `τ(1)` gates.

## Main results (namespace `StrongDesign.Thm3b`)

* `stretch_conflict`: a gate window that crosses `A` uses a coin from `A`.
* `absorbed_of_good_free`: the pathwise statement.
-/

open Finset StrongDesign.Coins StrongDesign.Thm3b

noncomputable section

namespace StrongDesign

namespace Thm3b

variable {n : ℕ}

/-- A stretch of gates containing a conflict at `s.1` uses at least one coin. -/
theorem stretch_conflict {L : ℕ} (S : Fin L → Edge n) {t ℓ : ℕ} (s : Finset (Fin n) × ℕ) (ξ : ℕ → Bool)
    (hc : ∃ i : Fin L, t ≤ i.1 ∧ i.1 < t + ℓ ∧ IsConflict s.1 (S i)) :
    s.2 + 1 ≤ (runC (((List.ofFn S).drop t).take ℓ) s ξ).2 := by
  obtain ⟨i, h1, h2, hc⟩ := hc
  have := matching_le_conflicts (((List.ofFn S).drop t).take ℓ) s.1 s.2 ξ {S i}
    (by intro e he; rw [Finset.mem_singleton] at he; rw [he]; exact mem_chunk S t ℓ i h1 h2)
    (by intro e he; rw [Finset.mem_singleton] at he; rw [he]; exact hc)
    (by
      intro e he e' he' hne
      rw [Finset.mem_singleton] at he he'
      exact absurd (he.trans he'.symm) hne)
  rw [Finset.card_singleton, Prod.mk.eta] at this
  omega

/-- On `Good`, the conflict-indexed run of `S` from a non-absorbed set ends absorbed. -/
theorem absorbed_of_good_free {L b M : ℕ} {S : Fin L → Edge n} {θ : ℝ} (hθ : 0 < θ)
    (hb : 1 ≤ b) (hM : (n : ℝ) + b ≤ θ * M)
    (hL : (crossTime S 1 : ℝ) * (2 + 4 * b / θ + 2 * bandCount n b + 1) + 8 / θ * crossSum S ≤ L)
    {V : Finset (Fin n)} (hV : ¬ Absorbed V) {ξ : ℕ → Bool} (hG : Good θ b M ξ) :
    Absorbed (runC (List.ofFn S) (V, 0) ξ).1 := by
  classical
  by_contra hfin
  set lst := List.ofFn S with hlst
  have hlen : lst.length = L := List.length_ofFn
  set st : ℕ → Finset (Fin n) × ℕ := fun t => runC (lst.take t) (V, 0) ξ with hst
  have hsplit : ∀ t ℓ, st (t + ℓ) = runC ((lst.drop t).take ℓ) (st t) ξ := by
    intro t ℓ
    simp only [hst]
    rw [List.take_add, runC_append]
  have hstL : st L = runC lst (V, 0) ξ := by
    simp only [hst]; rw [List.take_of_length_le (by omega)]
  have hnabs : ∀ t, ¬ Absorbed (st t).1 := by
    intro t habs
    apply hfin
    by_cases htL : t ≤ L
    · have h1 := hsplit t (L - t)
      rw [show t + (L - t) = L by omega, hstL, runC_of_absorbed _ habs] at h1
      rw [h1]; exact habs
    · have : st t = runC lst (V, 0) ξ := by
        simp only [hst]; rw [List.take_of_length_le (by omega)]
      rw [← this]; exact habs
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
  set Pinv : Finset (Fin n) × ℕ → Prop := fun s => (s.1.card : ℤ) = V.card + csum ξ 0 s.2 ∧ s.2 < M
  have hpres : ∀ s e, Pinv s → IsConflict s.1 e → Pinv (step s.1 e (ξ s.2), s.2 + 1) :=
    fun s e hs hc => inv_step hG hM hVne s e hs hc
  have hinv : ∀ t, Pinv (st t) := fun t =>
    runC_inv Pinv ξ hpres (lst.take t) (V, 0) ⟨by simp [csum_self], hM0⟩
  -- the stretches
  set u : ℕ → ℕ := fun t => min (st t).1.card (n - (st t).1.card) with hu
  set wt : ℕ → ℕ := fun t => crossTime S (u t) with hwt
  have hu1 : ∀ t, 1 ≤ u t ∧ 2 * u t ≤ n := by
    intro t
    have := not_absorbed_card (hnabs t)
    simp only [hu]; omega
  have hwt1 : ∀ t, 1 ≤ wt t := fun t => crossTime_pos S (hu1 t).2
  have hwtle : ∀ t, wt t ≤ crossTime S 1 := fun t => crossTime_anti S (hu1 t).1
  set p : ℕ → ℕ := fun k => Nat.rec (motive := fun _ => ℕ) 0 (fun _ pk => pk + wt pk) k with hp
  have hp0 : p 0 = 0 := rfl
  have hpS : ∀ k, p (k + 1) = p k + wt (p k) := fun k => rfl
  have hpk : ∀ k, k ≤ p k := by
    intro k
    induction k with
    | zero => simp [hp0]
    | succ k ih => rw [hpS]; have := hwt1 (p k); omega
  have hex : ∃ k, L < p (k + 1) := ⟨L, by have := hpk (L + 1); omega⟩
  set K := Nat.find hex with hK
  have hK1 : L < p (K + 1) := Nat.find_spec hex
  have hK2 : ∀ k < K, p (k + 1) ≤ L := fun k hk => not_lt.1 (Nat.find_min hex hk)
  have hpKL : p K ≤ L := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0, hp0]; omega
    · have := hK2 (K - 1) (by omega)
      rw [show K - 1 + 1 = K by omega] at this
      exact this
  have hsumw : ∀ j, ∑ k ∈ range j, wt (p k) = p j := by
    intro j
    induction j with
    | zero => simp [hp0]
    | succ j ih => rw [Finset.sum_range_succ, ih, hpS]
  set s : ℕ → ℕ := fun k => (st (p k)).1.card with hs
  set C : ℕ → ℕ := fun k => (st (p k)).2 with hC
  have hst_succ : ∀ k, st (p (k + 1)) = runC ((lst.drop (p k)).take (wt (p k))) (st (p k)) ξ :=
    fun k => by rw [hpS]; exact hsplit _ _
  have hmono : ∀ k, C k ≤ C (k + 1) := fun k => by
    simp only [hC]; rw [hst_succ]; exact le_runC_snd _ _ _
  have hmono' : ∀ k j, C k ≤ C (k + j) := by
    intro k j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact le_trans ih (hmono (k + j))
  have hgap : ∀ k < K, C k + 1 ≤ C (k + 1) := by
    intro k hk
    have hle := hK2 k hk
    rw [hpS] at hle
    have hnb := not_absorbed_card (hnabs (p k))
    have hcr := crossTime_mem S (u (p k))
    obtain ⟨i, h1, h2, hc⟩ := hcr (p k) hle (st (p k)).1 (by simp only [hu]; omega) (by simp only [hu]; omega)
    have := stretch_conflict S (st (p k)) ξ (ℓ := wt (p k)) ⟨i, h1, h2, hc⟩
    simp only [hC]; rw [hst_succ]; exact this
  have hS : ∀ k l, k ≤ l → l ≤ K → θ * ((C l : ℝ) - C k) - b ≤ (s l : ℝ) - s k := by
    intro k l hkl hl
    obtain ⟨j, rfl⟩ : ∃ j, l = k + j := ⟨l - k, by omega⟩
    have hCkl := hmono' k j
    have hCl := (hinv (p (k + j))).2
    have hgood := hG (C k) (C (k + j)) hCkl hCl.le
    have h1 := (hinv (p k)).1
    have h2 := (hinv (p (k + j))).1
    have h3 := csum_add ξ (Nat.zero_le (C k)) hCkl
    have hdiff : ((s (k + j) : ℤ) - s k) = csum ξ (C k) (C (k + j)) := by
      simp only [hs, hC] at h1 h2 h3 ⊢; rw [h1, h2, ← h3]; ring
    have hdiffR : ((s (k + j) : ℝ) - s k) = (csum ξ (C k) (C (k + j)) : ℝ) := by exact_mod_cast hdiff
    linarith
  have hbound := windows_weighted_le (n := n) (R := K) (b := b) (g := fun u => (crossTime S u : ℝ))
    (s := s) (C := C) (fun _ => Nat.cast_nonneg _)
    (fun s t _ h2 _ => by exact_mod_cast crossTime_anti S h2) hθ hb
    (fun k hk => by
      have := not_absorbed_card (hnabs (p k))
      exact ⟨this.1, this.2⟩)
    (fun k _ => hmono k)
    (fun k hk => by
      have := hgap k hk
      have : ((C k + 1 : ℕ) : ℝ) ≤ C (k + 1) := by exact_mod_cast this
      push_cast at this; linarith)
    hS
  have hsumR : ∑ k ∈ range K, (crossTime S (min (s k) (n - s k)) : ℝ) = (p K : ℝ) := by
    have h1 : ∀ k, crossTime S (min (s k) (n - s k)) = wt (p k) := fun k => rfl
    simp only [h1]
    exact_mod_cast hsumw K
  have hlast : (L : ℝ) < p K + crossTime S 1 := by
    have h1 := hwtle (p K)
    have h2 := hpS K
    have : L < p K + crossTime S 1 := by omega
    exact_mod_cast this
  unfold crossSum at hL
  rw [hsumR] at hbound
  nlinarith [hbound, hL, hlast]

end Thm3b

end StrongDesign

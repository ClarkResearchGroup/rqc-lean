import Designs.TwoCopies.ConflictCounts.WallCost
import Misc.Designs.StrongDesign.Theorem3b
import Misc.Designs.StrongDesign.WallBasic

/-!
# Theorem 3b with a conflict-count hypothesis

`ConfBound n f B` asks that every path of the voter model through `B` from a non-absorbed `A` makes at least
`max(1, f(min(|A|, n − |A|))/2)` conflicts (`minConf`). This replaces the matching bound of Theorem 3b, whose only
use in the proof is that bound on the conflicts of a window (`minConf_le_runC` replaces `matching_le_conflicts`).

## Main results

* `theorem3b_conf`, `corollary3b_conf`: Theorem 3b and Corollary 3b with `HasWindows S R (ConfBound n f)`.
-/

open Finset StrongDesign.Coins StrongDesign.Thm3b

noncomputable section

namespace StrongDesign

/-- Every non-absorbed `A` costs a path through `B` at least `1` and `f(min(|A|, n − |A|))/2` conflicts. -/
def ConfBound (n : ℕ) (f : ℕ → ℝ) (B : List (Edge n)) : Prop :=
  ∀ A : Finset (Fin n), ¬ Absorbed A →
    1 ≤ minConf B A ∧ f (min A.card (n - A.card)) / 2 ≤ (minConf B A : ℝ)

namespace Thm3b

variable {n : ℕ}

/-- Steps 0, 2–5: on `Good` the conflict-indexed run of `S` ends absorbed. -/
theorem absorbed_of_good_conf {L R b M : ℕ} {S : Fin L → Edge n} {f : ℕ → ℝ} (hf : AdmissibleF n f)
    (hS : HasWindows S R (ConfBound n f)) {θ : ℝ} (hθ : 0 < θ) (hb : 1 ≤ b)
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
  have hgap : ∀ k < R, f (min (s k) (n - s k)) / 2 ≤ (C (k + 1) : ℝ) - C k ∧ C k + 1 ≤ C (k + 1) := by
    intro k hk
    have hA := halive k hk.le
    have hCB := hP ⟨k, hk⟩ (st k).1 hA
    have hBk : Bw' k = Bw ⟨k, hk⟩ := by simp only [hBw', hk, dite_true]
    have hlem := minConf_le_runC (Bw' k) (st k).1 (st k).2 ξ
    rw [Prod.mk.eta] at hlem
    have hmid : (runC (Bw' k) (st k) ξ).2 ≤ C (k + 1) := by
      simp only [hCdef, hst_succ, hGdef, runC_append]; exact le_runC_snd _ _ _
    have hnat : C k + minConf (Bw ⟨k, hk⟩) (st k).1 ≤ C (k + 1) := by
      rw [← hBk]; exact le_trans hlem hmid
    have hR' : (C k : ℝ) + (minConf (Bw ⟨k, hk⟩) (st k).1 : ℝ) ≤ C (k + 1) := by exact_mod_cast hnat
    have h2 := hCB.2
    refine ⟨?_, by have := hCB.1; omega⟩
    simp only [hsdef]
    linarith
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


end Thm3b

/-- Theorem 3b. -/
theorem theorem3b_conf : ∀ (n q L R b : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)) (f : ℕ → ℝ), 2 ≤ q → 2 ≤ n →
    AdmissibleF n f → HasWindows S R (ConfBound n f) → 1 ≤ b →
    54 * sigmaF n f + 14 * b + 2 * bandCount n b + 3 ≤ R →
    alphaFrom q S V ≤ 191 * n * Real.exp (-0.15 * b) := by
  intro n q L R b S V f hq hn hf hS hb hR
  have hpos : 0 ≤ 191 * (n : ℝ) * Real.exp (-0.15 * b) := by positivity
  by_cases hV : Absorbed V
  · rw [alphaFrom_of_absorbed q S hV]; exact hpos
  set M := 4 * (n + b) with hMdef
  set N := L + 2 * M with hNdef
  set r := Real.exp (0.3 * 0.3) * (coefP q * Real.exp (-0.3) + (1 - coefP q) * Real.exp 0.3) with hr
  have hSig := sigmaF_nonneg hf
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hR' : 2 + 4 * b / (0.3 : ℝ) + 2 * bandCount n b + 16 / (0.3 : ℝ) * sigmaF n f < R := by
    have e1 : 4 * (b : ℝ) / 0.3 = 40 / 3 * b := by norm_num; ring
    have e2 : 16 / (0.3 : ℝ) = 160 / 3 := by norm_num
    rw [e1, e2]; linarith
  have hM : (n : ℝ) + b ≤ 0.3 * (M : ℝ) := by
    rw [hMdef]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have key := alpha_le_markov q S V (θ := 0.3) (b := b) (M := M)
    (fun a k ξ => Real.exp (0.3 * (0.3 * ((k : ℝ) + 1) - b - csum ξ a (a + k + 1))))
    (fun _ _ _ => (Real.exp_pos _).le)
    (fun a k ξ h => Real.one_le_exp (by linarith))
    (fun ξ hg => absorbed_of_good_conf hf hS (by norm_num) hb hM hR' hV hg) N (by omega)
  refine le_trans key ?_
  have hr0 : 0 ≤ r := rate3b_nonneg q
  have hr1 : r ≤ 0.95 := rate3b_le q hq
  have hE : ∀ a ∈ range M, ∀ k ∈ range M, ∑ ω : Fin N → Bool, wt q ω *
      Real.exp (0.3 * (0.3 * ((k : ℝ) + 1) - b - csum (extC ω) a (a + k + 1))) =
      Real.exp (-0.3 * b) * r ^ (k + 1) := by
    intro a ha k hk
    have ha' := Finset.mem_range.1 ha
    have hk' := Finset.mem_range.1 hk
    have h := sum_wt_exp_csum q N a (k + 1) (by omega) 0.3 (0.3 * ((k : ℝ) + 1) - b)
    simp only [← Nat.add_assoc] at h
    rw [h, hr, mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast; ring
  have hgeo : ∑ k ∈ range M, r ^ (k + 1) ≤ 19 := by
    have hg := geom_range_le hr0 (by linarith) M
    have : ∑ k ∈ range M, r ^ (k + 1) = r * ∑ k ∈ range M, r ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => pow_succ' r k
    rw [this]
    have h1 : r * (1 / (1 - r)) ≤ 19 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    calc r * ∑ k ∈ range M, r ^ k ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hg hr0
      _ ≤ 19 := h1
  calc ∑ a ∈ range M, ∑ k ∈ range M, ∑ ω : Fin N → Bool, wt q ω *
        Real.exp (0.3 * (0.3 * ((k : ℝ) + 1) - b - csum (extC ω) a (a + k + 1)))
      = ∑ a ∈ range M, ∑ k ∈ range M, Real.exp (-0.3 * b) * r ^ (k + 1) :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun k hk => hE a ha k hk
    _ = (M : ℝ) * (Real.exp (-0.3 * b) * ∑ k ∈ range M, r ^ (k + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (M : ℝ) * (Real.exp (-0.3 * b) * 19) := by
        gcongr
    _ ≤ 191 * n * Real.exp (-0.15 * b) := final3b n b hn

/-- Corollary 3b. -/
theorem corollary3b_conf : ∀ (n q L R : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)) (f : ℕ → ℝ) (tol : ℝ), 2 ≤ q → 2 ≤ n →
    AdmissibleF n f → HasWindows S R (ConfBound n f) → 0 < tol → tol ≤ 1 →
    54 * sigmaF n f + 97 * Real.log (n / tol) + 510 ≤ R →
    alphaFrom q S V ≤ tol := by
  intro n q L R S V f tol hq hn hf hS htol htol1 hR
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set Lt := Real.log (n / tol) with hLt
  set Lg := Real.log (191 * n / tol) with hLg
  have hsplit : Lg = Real.log 191 + Lt := by
    rw [hLg, hLt, mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
  have hnt : (n : ℝ) ≤ n / tol := by rw [le_div_iff₀ htol]; nlinarith
  have hLtn : Real.log n ≤ Lt := Real.log_le_log hnpos hnt
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have h191 : 0 < Real.log 191 := Real.log_pos (by norm_num)
  have hLg0 : 0 < Lg := by rw [hsplit]; linarith
  set b := ⌈20 / 3 * Lg⌉₊ with hbdef
  have hb1 : 1 ≤ b := Nat.ceil_pos.2 (by positivity)
  have hbup : (b : ℝ) < 20 / 3 * Lg + 1 := Nat.ceil_lt_add_one (by positivity)
  have hblo : 20 / 3 * Lg ≤ b := Nat.le_ceil _
  have hH := Thm3b.bandCount_le_log n b (by omega) hb1
  have hl2 := Real.log_two_gt_d9
  have hH' : 2 * (bandCount n b : ℝ) ≤ 2.886 * Lt := by
    have h1 : Real.log n / Real.log 2 ≤ Real.log n / 0.6931 :=
      div_le_div_of_nonneg_left hlogn.le (by norm_num) (by linarith)
    have h2 : Real.log n / 0.6931 ≤ Lt / 0.6931 := div_le_div_of_nonneg_right hLtn (by norm_num)
    have h3 : 2 * (Lt / 0.6931) ≤ 2.886 * Lt := by
      rw [mul_div_assoc', div_le_iff₀ (by norm_num)]; nlinarith [hLtn, hlogn]
    linarith
  have h191' := Thm3b.log_191_le
  have hR' : 54 * sigmaF n f + 14 * b + 2 * bandCount n b + 3 ≤ R := by
    rw [hsplit] at hbup
    nlinarith
  refine le_trans (theorem3b_conf n q L R b S V f hq hn hf hS hb1 hR') ?_
  have hexp : Real.exp (-0.15 * b) ≤ tol / (191 * n) := by
    have h1 : Real.exp (-0.15 * b) ≤ Real.exp (-Lg) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-Lg) = tol / (191 * n) := by
      rw [Real.exp_neg, hLg, Real.exp_log (by positivity)]; field_simp
    linarith
  calc 191 * (n : ℝ) * Real.exp (-0.15 * b) ≤ 191 * n * (tol / (191 * n)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = tol := by field_simp

end StrongDesign

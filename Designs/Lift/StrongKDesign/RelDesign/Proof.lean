import StrongDesign.StrongAssembly
import StrongDesign.WindowLists
import StrongKDesign.LargeQAdaptive
import StrongKDesign.Middle.ArbReverse
import StrongKDesign.Middle.PathGapPos
import StrongKDesign.Middle.PathGapSanity
import StrongKDesign.RandomEdge.Matched.Convert
import StrongKDesign.RelDesign.ChoiBridge
import StrongKDesign.RelDesign.ErrorForms
import StrongKDesign.RelDesign.Index
import StrongKDesign.RelDesign.Iterate
import StrongKDesign.RelDesign.LargePair
import StrongKDesign.RelDesign.Merge
import StrongKDesign.RelDesign.PathPair
import StrongKDesign.RelDesign.RelSandwich
import StrongKDesign.RelDesignStatement

/-!
# Weak relative-error `k`-designs on every architecture: proof

This file assembles the proofs of the three statements of `StrongKDesign/RelDesignStatement.lean`.

## Main results

* `relKDesign`: every schedule with `K ≥ C log (n/ε)` disjoint windows is a weak `k`-design with relative error `ε`.
  There is no condition on the geometry, the degree or the order of the gates.
* `relKDesignAdaptive`: the same number of windows gives error at most `ε` against adaptive experiments with at most `k`
  queries of one direction.
* `relKDesignWeak`: the same number of windows gives additive weak `k`-error at most `ε`.
* `hsN_chanList_le`: `C log (n/ε)` windows bring the squared norm of every PSD matrix within the factor `1 + ε` of its
  value after the global Haar twirl.
* `relDesignLe_of_hsN`: this norm bound for a first part of the circuit and for the reversed second part gives relative
  error `ε` for the circuit.

Proof idea. The squared norm after the word `l` and the block twirls of a partition satisfies the merge recursion
(`mergeRec_procK`), with weight `59/100` if one of the two blocks is large (`pairGapAt_of_large`) and `min (pathGap q k)
(18/100)` otherwise (`pairGapAt_of_pathGapGe`). It is at most `κ ^ (blocks - 1)` times the Haar value for every word
(`hsN_partCE_le`). The iteration `exists_window_count` turns both facts into the factor `1 + ε` for the partition into
single sites, whose twirl does nothing after a gate has touched every site. The relative sandwich `relSandwich_of_hsN`
and the Choi bridge then give the PSD inequalities.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- If a circuit splits into two parts such that the first part and the reversed second part bring the squared norm of
every PSD matrix within the factor `1 + ε` of its Haar value, then the circuit has relative error `ε`. -/
theorem relDesignLe_of_hsN {n q t : ℕ} {l₁ l₂ : List (Edge n)} {L : ℕ} {S : Fin L → Edge n}
    (hS : List.ofFn S = l₁ ++ l₂) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ l ∈ [l₁, l₂.reverse], ∀ Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ,
      Y.PosSemidef → hsN (chanList t 0 _ l Y) ≤ (1 + ε) * hsN (haarCE t 0 _ Y)) : RelDesignLe q t S ε := by
  have hF := isCondExp_haarCE (n := n) (q := q) t 0 (Fin t → Reg n q)
  have hsand := relSandwich_of_hsN (M := chanList t 0 (Fin t → Reg n q) (l₁ ++ l₂)) (M₁ := chanList t 0 _ l₁)
    (M₂ := chanList t 0 _ l₂) (N₂ := chanList t 0 _ l₂.reverse) hF
    (fun X => by rw [chanList_append]) (hsRe_chanList t _ l₂)
    (fun X hX => posSemidef_chanList t 0 _ _ hX)
    (fun X => chanList_haarCE t 0 _ _ X)
    (haarCE_chanList t 0 _ l₁) (haarCE_chanList t 0 _ l₂.reverse)
    (fun A B X hA hB => chanList_mul_mul_of_fixed t _ _ hA hB X) hε (h _ (by simp)) (h _ (by simp))
    (posSemidef_choiOmega t)
  unfold RelDesignLe
  rw [lawChoi_eq_submatrix, haarChoi_eq_submatrix, hS]
  exact ⟨hsand.1.submatrix (choiIdx t), hsand.2.submatrix (choiIdx t)⟩

/-- A gap bound implies every smaller gap bound. -/
theorem pairGapAt_mono {n q t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] {A B : Finset (Fin n)} {e : Edge n}
    {c c' : ℝ} (h : c' ≤ c) (hg : PairGapAt t α q A B e c) : PairGapAt t α q A B e c' := fun V h₁ h₂ h₃ =>
  (hg V h₁ h₂ h₃).trans (mul_le_mul_of_nonneg_right (by linarith) (hsN_nonneg V))

/-- Without copies (`t = 0`) every gap bound holds, because the only matrix that a twirl maps to zero is zero. -/
theorem pairGapAt_zero {n q : ℕ} (α : Type*) [Fintype α] [DecidableEq α] {A B : Finset (Fin n)} {e : Edge n}
    {c : ℝ} : PairGapAt 0 α q A B e c := by
  intro V _ _ h
  rw [regionCE_zero] at h
  simp [h, hsN]

/-- For `t ≤ k` a gate that joins two disjoint blocks has gap `59/100` if one of them has at least `100 k! + 3` sites,
and gap `min (pathGap q k) (18/100)` otherwise. -/
theorem pairGapAt_mergeP {n q k t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (ht : t ≤ k)
    {A B : Finset (Fin n)} {e : Edge n} (hAB : Disjoint A B) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) :
    PairGapAt t α q A B e (mergeP (min (pathGap q k) (18 / 100)) (100 * k.factorial + 3) A.card B.card) := by
  unfold mergeP
  split_ifs with hb
  · exact pairGapAt_of_large t _ hq ht hAB h₁ h₂ hb
  · rcases Nat.eq_zero_or_pos t with rfl | ht0
    · exact pairGapAt_zero _
    · exact pairGapAt_mono _ (min_le_left _ _) (pairGapAt_of_pathGapGe _ (pathGapGe_pathGap q k) ht0 ht hAB h₁ h₂)

/-- **Norm bound after `C log (n/ε)` windows.** For every `t ≤ k` and every PSD matrix the squared norm after the gate
twirls is at most `1 + ε` times the squared norm after the global Haar twirl. -/
theorem hsN_chanList_le {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (l : List (Edge n)) (N : ℕ), HasWindowsL l N IsWindow →
      C * Real.log (n / ε) ≤ N → ∀ t ≤ k,
        ∀ Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ,
        Y.PosSemidef → hsN (chanList t 0 _ l Y) ≤ (1 + ε) * hsN (haarCE t 0 _ Y) := by
  have hΔ := pathGap_pos hq hk
  have hp : 0 < min (pathGap q k) (18 / 100) := lt_min hΔ (by norm_num)
  obtain ⟨C, hC, H⟩ := exists_window_count hp (min_le_right _ _) (b₀ := 100 * k.factorial + 3) (by omega)
    (one_le_relKappa (q := q) (k := k) (by omega))
  refine ⟨C, hC, fun n hn ε hε hε1 l N hl hN t ht Y hY => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < N := (mul_pos hC hlog).trans_le hN
    exact_mod_cast this
  have htouch : ∀ x : Fin n, ∃ e ∈ l, e.1.1 = x ∨ e.1.2 = x := by
    intro x
    obtain ⟨i, hi⟩ := StrongDesign.Grid.everyTouched_of hn l.get hN1 ((hasWindows_get_iff l N _).2 hl) x
    exact ⟨l.get i, List.get_mem _ _, hi⟩
  have hrec := mergeRec_procK t (Fin t → Reg n q) (b₀ := 100 * k.factorial + 3)
    ((min_le_right (pathGap q k) (18 / 100)).trans_lt (by norm_num))
    (fun _ _ _ hAB h₁ h₂ => pairGapAt_mergeP _ hq ht hAB h₁ h₂) Y
  have hidx : ∀ l P, ValidP P → procK t (Fin t → Reg n q) Y l P ≤
      relKappa q k ^ (nBlocks P - 1) * hsN (haarCE t 0 _ Y) := by
    intro l P hP
    have h := hsN_partCE_le (Fin t → Reg n q) hq ht hP (posSemidef_chanList t 0 _ l hY)
    rwa [haarCE_chanList] at h
  have hfin : procK t (Fin t → Reg n q) Y l (singlesP n) = hsN (chanList t 0 _ l Y) := by
    unfold procK
    rw [partCE_chanList_singlesP t _ htouch]
  rcases (hsN_nonneg (haarCE t 0 (Fin t → Reg n q) Y)).eq_or_lt with h0 | h0
  · have h := hidx l _ (validP_singlesP n)
    rw [hfin, ← h0, mul_zero] at h
    rw [← h0, mul_zero]; exact h
  · have h := H n hn _ (hrec.affine (inv_nonneg.2 h0.le) 0) (fun l P hP => by
      rw [add_zero, inv_mul_le_iff₀ h0, mul_comm]; exact hidx l P hP) ε hε hε1 l N hl hN
    rw [add_zero, inv_mul_le_iff₀ h0, hfin, mul_comm] at h
    exact h

/-- **Weak relative-error `k`-designs on every architecture**: the proof of `RelKDesign`. The windows are divided into
two halves, and `hsN_chanList_le` is applied to the first half and to the reversed second half. -/
theorem relKDesign : RelKDesign := by
  intro q k hq hk
  obtain ⟨C, hC, H⟩ := hsN_chanList_le hq hk
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * C + 2 / Real.log 2, by positivity, fun n L K S ε hn hε hε1 hS hK =>
    (forall_relDesignLe_iff_weakRelLe (q := q) S k ε).1 fun t ht => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log 2 ≤ Real.log (n / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; nlinarith)
  set a := ⌈C * Real.log (n / ε)⌉₊ with ha
  have ha1 : C * Real.log (n / ε) ≤ a := Nat.le_ceil _
  have ha2 : (a : ℝ) < C * Real.log (n / ε) + 1 := Nat.ceil_lt_add_one (mul_nonneg hC.le (hl2.le.trans hlog))
  have h2 : 2 ≤ 2 / Real.log 2 * Real.log (n / ε) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; linarith
  have haK : a + a ≤ K := by
    have : ((a + a : ℕ) : ℝ) ≤ K := by push_cast; linarith [add_mul (2 * C) (2 / Real.log 2) (Real.log (n / ε))]
    exact_mod_cast this
  obtain ⟨l₁, l₂, hl, h₁, h₂⟩ := hasWindowsL_split a a _ (hasWindowsL_le ((hasWindows_iff S K _).1 hS) haK)
  refine relDesignLe_of_hsN hl hε.le fun l hmem Y hY => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact H n hn ε hε hε1 _ a h₁ ha1 t ht Y hY
  · exact H n hn ε hε hε1 _ a (hasWindowsL_reverse (fun _ => isWindow_reverse) h₂) ha1 t ht Y hY

/-- **Adaptive experiments with queries of one direction**: the proof of `RelKDesignAdaptive`, from the lower PSD
inequality of `relKDesign`. -/
theorem relKDesignAdaptive : RelKDesignAdaptive := by
  intro q k hq hk
  obtain ⟨C, hC, H⟩ := relKDesign q k hq hk
  refine ⟨C, hC, fun n L K S ε hn hε hε1 hS hK => ?_⟩
  have h := (forall_relDesignLe_iff_weakRelLe (q := q) S k ε).2 (H n L K S ε hn hε hε1 hS hK)
  refine ⟨fun r hr w hw => ?_, fun r hr w hw => ?_⟩
  · exact wordErrLe_of_choi_lower S true w hw hε.le (h r hr).1
  · exact wordErrLe_of_choi_lower S false w hw hε.le (h r hr).1

/-- **Weak additive error**: the proof of `RelKDesignWeak`. A parallel test is an adaptive experiment with the word
`U, …, U`. -/
theorem relKDesignWeak : RelKDesignWeak := by
  intro q k hq hk
  obtain ⟨C, hC, H⟩ := relKDesignAdaptive q k hq hk
  refine ⟨C, hC, fun n L K S ε hn hε hε1 hS hK p hp => ?_⟩
  have := nonempty_reg (n := n) (q := q) (by omega)
  refine parErrLe_of_wordErrLe ((H n L K S ε hn hε hε1 hS hK).1 p hp (parWord p 0) fun j => ?_)
  have hj : parWord p 0 j = Query.fwd := Fin.append_left (fun _ : Fin p => Query.fwd) (fun _ : Fin 0 => Query.conj) j
  rw [hj]
  rfl

end StrongKDesign

end

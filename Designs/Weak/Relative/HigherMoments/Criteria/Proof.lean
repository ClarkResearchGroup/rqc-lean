import Designs.Graphs.ReverseSweeps
import Designs.Graphs.Staircase
import Designs.Model.ChoiAdaptive
import Designs.Model.RandomEdgeErrors
import Designs.Model.TwoQueries.WindowLists
import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.Weak.Relative.HigherMoments.Criteria.Statement
import Designs.Weak.Relative.HigherMoments.Merging.Choi
import Designs.Weak.Relative.HigherMoments.Merging.Count
import Designs.Weak.Relative.HigherMoments.Merging.Iterate
import Designs.Weak.Relative.HigherMoments.Merging.Merge
import Results.Weak.Relative.HigherMoments
import RqcLean.Channel.HSToRelativeError

/-!
# Weak relative-error `k`-designs on every architecture: proof

This file assembles the proofs of `RelKDesign` and `IntervalProj.WeakRelSweep`
(`Results/Weak/Relative/HigherMoments.lean`) and of `RelKDesignAdaptive`
(`Designs/Weak/Relative/HigherMoments/Criteria/Statement.lean`).

## Main results

* `relKDesign`: every schedule with `K ≥ 4 · 10¹¹ log(q) relCount k n ε` disjoint windows is a weak `k`-design with
  relative error `ε`, where `relCount k n ε = k L log (1 + n / L) + log (1 / ε)` and `L = log (2 k)`. There is no
  condition on the geometry, the degree or the order of the gates.
* `relKDesignAdaptive`: the same number of windows gives error at most `ε` against adaptive experiments with at most `k`
  queries of one direction.
* `IntervalProj.weakRelSweep`: repeated sweeps of a connected graph, a special case of `relKDesign`, because every sweep
  is a window.
* `hsN_chanList_le`: `175 · 10⁹ log(q) relCount k n ε` windows bring the squared norm of every PSD matrix within
  the factor `1 + ε` of its value after the global Haar twirl.
* `relDesignLe_of_hsN`: this norm bound for a first part of the circuit and for the reversed second part gives relative
  error `ε` for the circuit.

Proof idea. The squared norm after the word `l` and the block twirls of a partition satisfies the merge recursion
(`mergeRec_procK`), with the weight `103/200` if one of the two blocks is a single site and `9/25` otherwise. For every
word it is at most `κ ^ (blocks - 1)` and at most `κ ^ (2 N₁)` times the Haar value, for the constants `κ` and `N₁` of
`exists_startConst`. The iteration `singlesP_le_of_windows` turns these facts into the factor `1 + ε` for the partition
into single sites, whose twirl does nothing after a gate has touched every site. The relative sandwich
`relSandwich_of_hsN` and the Choi bridge then give the PSD inequalities.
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

/-- `1 + log n ≤ 3 relCount k n ε`. In particular `relCount k n ε`, the unit of the numbers of windows and gates, is at
least `1/3`. -/
theorem one_le_three_mul_relCount {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 + Real.log n ≤ 3 * relCount k n ε := by
  have h1 := one_add_log_le hk hn
  have h2 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have h3 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have h4 : (0 : ℝ) ≤ k - 1 := sub_nonneg.2 (by exact_mod_cast hk)
  rw [relCount, mul_assoc (k : ℝ)]
  generalize Real.log (2 * k) * Real.log (1 + n / Real.log (2 * k)) = z at *
  linarith only [h1, h2, mul_nonneg h4 (by linarith only [h1, h3] : 0 ≤ z)]

/-- **Norm bound after `175 · 10⁹ log(q) relCount k n ε` windows.** For every `t ≤ k` and every PSD
matrix the squared norm after the gate twirls is at most `1 + ε` times the squared norm after the global Haar twirl. -/
theorem hsN_chanList_le {q k n : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {l : List (Edge n)} {N : ℕ} (hl : HasWindowsL l N IsWindow)
    (hN : 175 * 10 ^ 9 * Real.log q * relCount k n ε ≤ N) {t : ℕ} (ht : t ≤ k)
    {Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ} (hY : Y.PosSemidef) :
    hsN (chanList t 0 _ l Y) ≤ (1 + ε) * hsN (haarCE t 0 _ Y) := by
  obtain ⟨κ, N₁, hN₁, hκ, hcount⟩ := exists_startConst hq hk hn
  have hlq := half_le_log_q hq
  have hlq0 := log_q_pos hq
  have hunit := one_le_three_mul_relCount hk (by omega : 1 ≤ n) hε hε1
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have hN1 : 1 ≤ N := by
    have h1 : 0 < relCount k n ε := by linarith only [hunit, hlogn]
    have h2 : (0 : ℝ) < N := (by positivity : 0 < 175 * 10 ^ 9 * Real.log q * relCount k n ε).trans_le hN
    exact_mod_cast h2
  have hbound : 1002000000 * ((1 + Real.log κ) * (1 + Real.log N₁) + Real.log n + Real.log (1 / ε)) ≤ N := by
    refine le_trans ?_ hN
    have h0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
    have h1 := mul_le_mul_of_nonneg_right hlq h0
    have h2 : 0 ≤ 173 * Real.log q * (k * Real.log (2 * k) * Real.log (1 + n / Real.log (2 * k))) := by
      refine le_trans ?_ hcount
      have h3 := mul_nonneg (add_nonneg zero_le_one (Real.log_nonneg hκ.one_le))
        (add_nonneg zero_le_one (Real.log_natCast_nonneg N₁))
      linarith only [h3, hlogn]
    rw [relCount]
    linarith only [h0, h1, h2, hcount]
  have htouch : ∀ x : Fin n, ∃ e ∈ l, e.1.1 = x ∨ e.1.2 = x := by
    intro x
    obtain ⟨i, hi⟩ := StrongDesign.Grid.everyTouched_of hn l.get hN1 ((hasWindows_get_iff l N _).2 hl) x
    exact ⟨l.get i, List.get_mem _ _, hi⟩
  have hrec := mergeRec_procK t (Fin t → Reg n q) hq Y
  have hpos := fun l => posSemidef_chanList t 0 (Fin t → Reg n q) l hY
  have hidx : ∀ l P, ValidP P → procK t (Fin t → Reg n q) Y l P ≤ κ ^ (nBlocks P - 1) * hsN (haarCE t 0 _ Y) := by
    intro l P hP
    have h := hκ.hsN_partCE_le _ hq ht hP (hpos l)
    rwa [haarCE_chanList] at h
  have htot : ∀ l P, ValidP P → procK t (Fin t → Reg n q) Y l P ≤ κ ^ (2 * N₁) * hsN (haarCE t 0 _ Y) := by
    intro l P hP
    have h := hκ.hsN_partCE_le_total _ hq ht hP (hpos l)
    rwa [haarCE_chanList] at h
  have hfin : procK t (Fin t → Reg n q) Y l (singlesP n) = hsN (chanList t 0 _ l Y) := by
    unfold procK
    rw [partCE_chanList_singlesP t _ htouch]
  rcases (hsN_nonneg (haarCE t 0 (Fin t → Reg n q) Y)).eq_or_lt with h0 | h0
  · have h := hidx l _ (validP_singlesP n)
    rw [hfin, ← h0, mul_zero] at h
    rw [← h0, mul_zero]
    exact h
  · have h := singlesP_le_of_windows hκ.one_le (by omega) hN₁ (hrec.affine (inv_nonneg.2 h0.le) 0)
      (fun l P hP => by rw [add_zero, inv_mul_le_iff₀ h0, mul_comm]; exact hidx l P hP)
      (fun l P hP => by rw [add_zero, inv_mul_le_iff₀ h0, mul_comm]; exact htot l P hP) hε hε1 hl hbound
    rw [add_zero, inv_mul_le_iff₀ h0, hfin, mul_comm] at h
    exact h

/-- **Weak relative-error `k`-designs on every architecture**: the proof of `RelKDesign`. The windows are divided into
two halves, and `hsN_chanList_le` is applied to the first half and to the reversed second half. -/
theorem relKDesign : RelKDesign := by
  intro q k n L K S ε hq hk hn hε hε1 hS hK
  refine (isRelativeDesign_circuitLaw_iff (by omega) S k ε).2
    ((forall_relDesignLe_iff_weakRelLe (q := q) S k ε).1 fun t ht => ?_)
  have hunit := one_le_three_mul_relCount hk (by omega : 1 ≤ n) hε hε1
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have hu : 1 / 2 * (1 / 3) ≤ Real.log q * relCount k n ε :=
    mul_le_mul (half_le_log_q hq) (by linarith only [hunit, hlogn]) (by norm_num) (Real.log_natCast_nonneg _)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌈175 * 10 ^ 9 * Real.log q * relCount k n ε⌉₊ := ⟨_, rfl⟩
  have ha1 : 175 * 10 ^ 9 * Real.log q * relCount k n ε ≤ a := by rw [ha]; exact Nat.le_ceil _
  have ha2 : (a : ℝ) ≤ 175 * 10 ^ 9 * Real.log q * relCount k n ε + 1 := by
    rw [ha]; exact (Nat.ceil_lt_add_one (by linarith only [hu])).le
  have haK : a + a ≤ K := by
    have : ((a + a : ℕ) : ℝ) ≤ K := by
      push_cast
      linarith only [ha2, hK, hu]
    exact_mod_cast this
  obtain ⟨l₁, l₂, hl, h₁, h₂⟩ := hasWindowsL_split a a _ (hasWindowsL_le ((hasWindows_iff S K _).1 hS) haK)
  refine relDesignLe_of_hsN hl hε.le fun l hmem Y hY => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact hsN_chanList_le hq hk hn hε hε1 h₁ ha1 ht hY
  · exact hsN_chanList_le hq hk hn hε hε1 (hasWindowsL_reverse (fun _ => isWindow_reverse) h₂) ha1 ht hY

/-- **Adaptive experiments with queries of one direction**: the proof of `RelKDesignAdaptive`, from the lower PSD
inequality of `relKDesign`. -/
theorem relKDesignAdaptive : RelKDesignAdaptive := by
  intro q hq
  refine ⟨4 * 10 ^ 11 * Real.log q, by linarith only [half_le_log_q hq], fun k n L K S ε hk hn hε hε1 hS hK => ?_⟩
  have h := (forall_relDesignLe_iff_weakRelLe (q := q) S k ε).2
    ((isRelativeDesign_circuitLaw_iff (by omega) S k ε).1 (relKDesign q k n L K S ε hq hk hn hε hε1 hS hK))
  refine ⟨fun r hr w hw => ?_, fun r hr w hw => ?_⟩
  · exact wordErrLe_of_choi_lower S true w hw hε.le (h r hr).1
  · exact wordErrLe_of_choi_lower S false w hw hε.le (h r hr).1

namespace IntervalProj

/-- **Weak `k`-designs with relative error from a repeated sweep**: the proof of `WeakRelSweep`. Every sweep fires all
edges of a connected graph, so it is a window, and `relKDesign` applies. -/
theorem weakRelSweep : WeakRelSweep := by
  intro q _ _ hq
  refine ⟨4 * 10 ^ 11 * Real.log q, by linarith only [half_le_log_q hq],
    fun k n G _ B t W₀ W₁ L S ε hk hn hG _ hB hS hε hε1 ht => relKDesign q k n L t S ε hq hk hn hε hε1 ?_ ht⟩
  have hwin : IsWindow B := isWindow_of_coversG hG fun u v huv => List.mem_map.1 (hB.2.1 u v huv)
  rw [hasWindows_iff, hS, List.append_assoc]
  exact hasWindowsL_prepend _ (hasWindowsL_append (hasWindowsL_replicate hwin t) W₁)

end IntervalProj

end StrongKDesign

end

import Designs.Graphs.Staircase
import Designs.Strong.Relative.BrickworkDesign
import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Misc.Designs.Sharpenings.BurnIn.General
import Misc.Designs.Sharpenings.BurnIn.Statement

/-!
# One-dimensional brickwork with a burn-in

Two consecutive layers of brickwork contain every edge of the chain, so they are a window. Hence `2 K` layers contain `K`
windows, and with `K ≥ C' relCount k n 1` they are a weak `k`-design with relative error `1` (`relKDesign`). The remaining
layers contract by `2 q / (q² + 1)` each (`hsN_chainBrickwork_sub_haarCE_le`).

## Main results

* `measChoi_circuitLaw`: the Choi matrix of a fixed circuit as the value of its averaged channel;
* `hasWindowsL_chainBrickwork`: `2 K` layers contain `K` windows;
* **`brickworkBurnInDesign : BrickworkBurnInDesign`**.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign IsStrongRelativeDesign circuitLaw)

variable {n q : ℕ}

/-- The Choi matrix of the circuit with gate list `l` is the image of the entangled state under its averaged channel. -/
theorem measChoi_circuitLaw (p p' : ℕ) (l : List (Edge n)) :
    measChoi p p' (circuitLaw q l.get) = chanList p p' (PReg n q p p') l (bellOmega (PReg n q p p')) := by
  rw [← (isLawOf_circuitLaw l.get).secChoi_eq p p', secChoi_lawAvg]
  exact secChoi_circuitAvgC q p p' l

/-! ## The windows of brickwork -/

theorem isWindow_of_stairGate_mem (hn : 2 ≤ n) {l : List (Edge n)} (h : ∀ i, stairGate n i ∈ l) : IsWindow l := by
  refine SimpleGraph.Connected.mono ?_ (stair_isWindow hn)
  refine SimpleGraph.fromEdgeSet_mono ?_
  rintro z ⟨e, he, rfl⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
  exact ⟨_, h i, rfl⟩

theorem mem_chainLayer {r : ℕ} {i : Fin (n - 1)} (h : i.1 % 2 = r) : stairGate n i ∈ chainLayer n r :=
  List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, by simpa using h⟩, rfl⟩

/-- `2 K` layers of brickwork contain `K` windows. -/
theorem hasWindowsL_chainBrickwork (hn : 2 ≤ n) (K : ℕ) : ∀ s : ℕ, HasWindowsL (chainBrickwork n s (2 * K)) K IsWindow := by
  induction K with
  | zero => exact fun s => hasWindowsL_zero _ _
  | succ K ih =>
    intro s
    refine hasWindowsL_succ.2 ⟨[], chainLayer n (s % 2) ++ chainLayer n ((s + 1) % 2), _,
      isWindow_of_stairGate_mem hn fun i => List.mem_append.2 ?_, ih (s + 2), ?_⟩
    · rcases (by omega : i.1 % 2 = s % 2 ∨ i.1 % 2 = (s + 1) % 2) with h | h
      · exact .inl (mem_chainLayer h)
      · exact .inr (mem_chainLayer h)
    · rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, chainBrickwork_succ', chainBrickwork_succ', List.nil_append,
        List.append_assoc]

theorem chainBrickwork_add (n s a b : ℕ) :
    chainBrickwork n s (a + b) = chainBrickwork n s a ++ chainBrickwork n (s + a) b := by
  induction b with
  | zero => simp [chainBrickwork]
  | succ b ih => rw [← add_assoc, chainBrickwork_succ, ih, chainBrickwork_succ, List.append_assoc, add_assoc s a b]

/-! ## The design -/

/-- **Strong relative-error `k`-designs from one-dimensional brickwork, with a burn-in.** -/
theorem brickworkBurnInDesign : BrickworkBurnInDesign := by
  intro q hq
  obtain ⟨C, hC, hweak⟩ := relKDesign q hq
  have hρ := brickRate_pos hq
  have hb := burnC_nonneg (show 1 ≤ q by omega)
  refine ⟨2 * C + 9 + burnC q / brickRate q, by positivity, fun k n s ε hk hn hε hε1 T hT => ?_⟩
  have hR1 := one_le_relCount (n := n) hk (by omega)
  have hR : 0 ≤ relCount k n 1 := by linarith only [hR1]
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hQ : 0 ≤ n * k * Real.log q := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
  change (n * k * Real.log q + Real.log (1 / ε)) / brickRate q + _ ≤ (T : ℝ) at hT
  set K := ⌈C * relCount k n 1⌉₊ with hK
  have hK1 : (K : ℝ) < C * relCount k n 1 + 1 := Nat.ceil_lt_add_one (mul_nonneg hC.le hR)
  have hmain : (n * k * Real.log q + Real.log (1 / ε) + burnC q * relCount k n 1) / brickRate q + (2 * K + 1) ≤ T := by
    refine le_trans ?_ hT
    rw [add_div _ (burnC q * relCount k n 1), mul_div_right_comm (burnC q)]
    linarith only [hK1, hR1]
  have h0 : 0 ≤ (n * k * Real.log q + Real.log (1 / ε) + burnC q * relCount k n 1) / brickRate q := by positivity
  obtain ⟨T₁, rfl⟩ : ∃ T₁, T = 2 * K + (T₁ + 1) := by
    have h1 : 2 * K + 1 ≤ T := by
      have : ((2 * K + 1 : ℕ) : ℝ) ≤ T := by push_cast; linarith only [hmain, h0]
      exact_mod_cast this
    exact ⟨T - (2 * K + 1), by omega⟩
  have hburn : IsRelativeDesign (circuitLaw q (chainBrickwork n s (2 * K)).get) k 1 :=
    hweak k n _ K _ 1 hk hn one_pos le_rfl ((hasWindows_get_iff _ _ _).2 (hasWindowsL_chainBrickwork hn K s))
      (Nat.le_ceil _)
  have := nonempty_reg (n := n) (show 1 ≤ q by omega)
  have := hburn.1
  have : IsProbabilityMeasure (circuitLaw q (chainBrickwork n s (2 * K + (T₁ + 1))).get) :=
    (isLawOf_circuitLaw _).isProbabilityMeasure (lawAvg_const_one _)
  refine isStrongRelativeDesign_of_burnIn_count (D := T₁ * brickRate q) (by omega) hk hε (fun p p' hp V =>
    (formAvg_sectorVec_le hburn hp V).trans (by linarith only [(Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ _)])) (fun p p' _ => ?_) ?_
  · have h := hsN_chainBrickwork_sub_haarCE_le p p' (PReg n q p p') hq hn (s + 2 * K) (T₁ + 1)
      (measChoi p p' (circuitLaw q (chainBrickwork n s (2 * K)).get))
    rw [← exp_neg_brickRate hq, ← Real.exp_nat_mul, Nat.add_sub_cancel, mul_neg, measChoi_circuitLaw, ← chanList_append,
      ← chainBrickwork_add, haarCE_chanList, ← measChoi_haar] at h
    rwa [measChoi_circuitLaw, measChoi_circuitLaw]
  · rw [← div_le_iff₀ hρ]
    push_cast at hmain
    linarith only [hmain]

end StrongKDesign

end

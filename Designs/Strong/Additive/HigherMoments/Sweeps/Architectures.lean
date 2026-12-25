import Designs.Graphs.CompleteTree
import Designs.Graphs.CompleteTreeStatement
import Designs.Graphs.ExpansionStatement
import Designs.Graphs.GridDStatement
import Designs.Model.SweepStatement
import Designs.Strong.Additive.HigherMoments.Sweeps.BrickworkPeriods
import Designs.Strong.Additive.HigherMoments.Sweeps.RepeatedSweep
import Designs.Strong.Additive.SecondMoments.Sweeps.DiamStatement
import Results.Definitions.Laws
import Results.Strong.Additive.HigherMoments.Sweeps.AnyGraph
import Results.Strong.Additive.HigherMoments.Sweeps.Architectures

/-!
# Table rows for one fixed sweep, cost `k log(2k)`

Proofs of `RowDiam` (`Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph.lean`) and of the statements of
`Results/Strong/Additive/HigherMoments/Sweeps/Architectures.lean`, from `periodicDesign`, `periodicProfileDesign` and
`sweepSharpDesignPoly`.

## Main results

* **`rowDiam`**, **`rowPathCycle`**, **`rowTree`**, **`rowDaryTree`**, **`rowExpander`**, **`rowGrid`**.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## Arithmetic of `A` -/

/-- `log (2nk/ε) ≤ A` and `1 ≤ log (2nk/ε)`. -/
theorem log_le_rowA {k n : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (2 * n * k / ε) ≤ rowA k n ε ∧ 1 ≤ Real.log (2 * n * k / ε) ∧ Real.log n ≤ Real.log (2 * n * k / ε) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨h1, h2⟩ := headline_logs hk hn hε hε1
  have hnX : (n : ℝ) ≤ 2 * n * k / ε := by
    rw [le_div_iff₀ hε]
    have h := mul_le_mul_of_nonneg_left hε1 hn0.le
    have h' := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 * n) (show (1 : ℝ) ≤ k by linarith)
    linarith only [h, h', hn0]
  have hkl : 1 ≤ (k : ℝ) * Real.log (2 * k) := one_le_mul_of_one_le_of_one_le (by linarith) h1
  refine ⟨le_mul_of_one_le_left (by linarith) hkl, by linarith, Real.log_le_log hn0 hnX⟩

/-! ## Degree at most `q² + 1`: the diameter -/

/-- **`RowDiam` holds.** -/
theorem rowDiam : RowDiam := by
  intro q Δ χ hq hΔ
  obtain ⟨C, hC, H⟩ := periodicDesign q Δ χ hq
  refine ⟨C, hC, fun k n ε G _ B₀ R M S hk hn hε hε1 hconn hdeg hB hS hR => ?_⟩
  refine H k n ε G B₀ R M S hk hn hε hε1 hconn hdeg hB hS (le_trans ?_ hR)
  rw [rowA, sweepPhi, ite_eq_left hΔ]
  refine mul_le_mul_of_nonneg_left (add_le_add_left (min_le_right _ _) _) hC.le

/-- The diameter of a connected graph is at most its number of sites. -/
theorem diam_le_card {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 0 < n) (hconn : G.Connected) : G.diam ≤ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, v, h⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hl⟩ := hconn.exists_path_of_dist u v
  have := hp.length_lt
  rw [Fintype.card_fin] at this
  omega

/-- **`RowPathCycle` holds.** -/
theorem rowPathCycle : RowPathCycle := by
  intro q χ hq
  have h4 : 4 ≤ q ^ 2 := by nlinarith
  obtain ⟨C, hC, H⟩ := rowDiam q 2 χ hq (by omega)
  refine ⟨C, hC, fun k n ε G _ B₀ R M S hk hn hε hε1 hconn hdeg hB hS hR => ?_⟩
  refine H k n ε G B₀ R M S hk hn hε hε1 hconn hdeg hB hS (le_trans ?_ hR)
  have h : (G.diam : ℝ) ≤ n := by exact_mod_cast diam_le_card (by omega) hconn
  exact mul_le_mul_of_nonneg_left (add_le_add_left h _) hC.le

/-! ## Trees -/

/-- A connected graph of radius at most `H` has diameter at most `2H`. -/
theorem diam_le_two_mul {n H : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) (r : Fin n)
    (hr : ∀ v, G.dist r v ≤ H) : G.diam ≤ 2 * H := by
  have : Nonempty (Fin n) := ⟨r⟩
  obtain ⟨u, v, h⟩ := G.exists_dist_eq_diam
  have h1 := hconn.dist_triangle (u := u) (v := r) (w := v)
  rw [SimpleGraph.dist_comm (u := u) (v := r)] at h1
  have := hr u
  have := hr v
  omega

/-- **`RowTree` holds.** -/
theorem rowTree : RowTree := by
  intro q Δ χ hq hΔ
  obtain ⟨C, hC, H'⟩ := rowDiam q Δ χ hq hΔ
  refine ⟨2 * C, by linarith, fun k n H ε G _ r B₀ R M S hk hn hε hε1 hconn hdeg hr hB hS hR => ?_⟩
  refine H' k n ε G B₀ R M S hk hn hε hε1 hconn hdeg hB hS (le_trans ?_ hR)
  have h : (G.diam : ℝ) ≤ 2 * H := by exact_mod_cast diam_le_two_mul hconn r hr
  have hA := log_le_rowA hk hn hε hε1
  have hA0 : 0 ≤ rowA k n ε := by linarith [hA.1, hA.2.1]
  rw [mul_comm 2 C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

/-! ## Complete `b`-ary trees -/

section Dary

variable {n b H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

theorem daryGraph_adj_par (T : IsDaryTree b H root par ht) {x : Fin n} (hx : x ≠ root) :
    (daryGraph root par).Adj x (par x) :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨(T.par_ne_self hx).symm, Or.inl ⟨hx, rfl⟩⟩

/-- Every site of the `b`-ary tree is joined to the root by a walk of length at most `H`. -/
theorem daryGraph_walk (T : IsDaryTree b H root par ht) (x : Fin n) :
    ∃ p : (daryGraph root par).Walk x root, p.length ≤ H := by
  have key : ∀ (m : ℕ) (x : Fin n), H - ht x = m →
      ∃ p : (daryGraph root par).Walk x root, p.length ≤ m := by
    intro m
    induction m with
    | zero =>
      intro x hx
      have hxr : x = root := (T.ht_eq_iff x).1 (by have := T.ht_le x; omega)
      subst hxr
      exact ⟨.nil, le_rfl⟩
    | succ m ih =>
      intro x hx
      have hxr : x ≠ root := fun h => by
        rw [h, T.ht_root] at hx
        omega
      obtain ⟨p, hp⟩ := ih (par x) (by rw [T.ht_par x hxr]; omega)
      exact ⟨.cons (daryGraph_adj_par T hxr) p, by simpa using hp⟩
  obtain ⟨p, hp⟩ := key _ x rfl
  exact ⟨p, hp.trans (Nat.sub_le _ _)⟩

theorem daryGraph_connected (T : IsDaryTree b H root par ht) : (daryGraph root par).Connected := by
  have : Nonempty (Fin n) := ⟨root⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, -⟩ := daryGraph_walk T u
  obtain ⟨p', -⟩ := daryGraph_walk T v
  exact p.reachable.trans p'.reachable.symm

theorem daryGraph_dist (T : IsDaryTree b H root par ht) (v : Fin n) : (daryGraph root par).dist root v ≤ H := by
  obtain ⟨p, hp⟩ := daryGraph_walk T v
  rw [SimpleGraph.dist_comm]
  exact (SimpleGraph.dist_le p).trans hp

theorem daryGraph_degree (T : IsDaryTree b H root par ht) [DecidableRel (daryGraph root par).Adj] (v : Fin n) :
    (daryGraph root par).degree v ≤ b + 1 := by
  have hsub : (daryGraph root par).neighborFinset v ⊆ insert (par v) (daryChildren root par v) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset, daryGraph, SimpleGraph.fromRel_adj] at hw
    rw [Finset.mem_insert, mem_daryChildren]
    rcases hw.2 with h | h
    · exact Or.inl h.2.symm
    · exact Or.inr h
  have hch : (daryChildren root par v).card ≤ b := by
    rcases Nat.eq_zero_or_pos (ht v) with h | h
    · rw [T.daryChildren_eq_empty h]
      exact Nat.zero_le _
    · rw [T.card_daryChildren h]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))

/-- The height of a `b`-ary tree with `b ≥ 2` is logarithmic. -/
theorem dary_height_le (T : IsDaryTree b H root par ht) (hb : 2 ≤ b) :
    (H : ℝ) * Real.log 2 ≤ Real.log n := by
  have h1 : 2 ^ H ≤ n := by
    have h : b ^ H ≤ ∑ i ∈ Finset.range (H + 1), b ^ i :=
      Finset.single_le_sum (f := fun i => b ^ i) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ H)
    rw [← T.card_eq] at h
    exact (Nat.pow_le_pow_left hb H).trans h
  have h2 : ((2 : ℝ) ^ H) ≤ n := by exact_mod_cast h1
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h2

end Dary

/-- **`RowDaryTree` holds.** -/
theorem rowDaryTree : RowDaryTree := by
  classical
  intro q b χ hq hb hbq
  obtain ⟨C, hC, H'⟩ := rowTree q (b + 1) χ hq (by omega)
  refine ⟨5 * C, by linarith, fun k n H ε root par ht B₀ R M S T hk hn hε hε1 hB hS hR => ?_⟩
  refine H' k n H ε (daryGraph root par) root B₀ R M S hk hn hε hε1 (daryGraph_connected T)
    (fun v => daryGraph_degree T v) (daryGraph_dist T) hB hS (le_trans ?_ hR)
  obtain ⟨hA, -, hln⟩ := log_le_rowA hk hn hε hε1
  have hH := dary_height_le T hb
  have h2 : (H : ℝ) * (1 / 2) ≤ H * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg H)
  rw [mul_comm 5 C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

/-! ## Expanders -/

/-- **`RowExpander` holds.** -/
theorem rowExpander : RowExpander := by
  intro q Δ h hq hh
  obtain ⟨C, hC, H⟩ := periodicProfileDesign q Δ hq
  set c : ℝ := 96 * Δ / h with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c + C, by linarith, fun k n χ ε G _ B₀ R M S hk hn hε hε1 hconn hdeg hexp hB hS hR => ?_⟩
  refine H k n χ ε G B₀ R M S hk hn hε hε1 hconn hdeg hB hS (le_trans ?_ hR)
  have hW := boundarySumLog n G h hh hexp
  obtain ⟨hA, h1, hln⟩ := log_le_rowA hk hn hε hε1
  have hW' : boundarySum G ≤ 2 / h * rowA k n ε := by
    refine hW.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [hA, h1, hln]) hh.le
  have e : C * k * Real.log (2 * k) * Real.log (2 * n * k / ε) = C * rowA k n ε := by
    unfold rowA
    ring
  have hW'' := mul_le_mul_of_nonneg_left hW' (show (0 : ℝ) ≤ 48 * Δ by positivity)
  rw [e, hc]
  linear_combination hW''

/-! ## Brickwork -/

/-- **`RowGrid` holds.** -/
theorem rowGrid : RowGrid := by
  intro q D hq hD
  obtain ⟨C, A, hC, hA, H⟩ := sweepSharpDesignPoly q (4 * D - 2) hq (by omega)
  set C' : ℝ := 156 * (D : ℝ) ^ 2 + 194 * (2 + A) + 1026 + C with hC'
  have hD2 : (0 : ℝ) ≤ 156 * (D : ℝ) ^ 2 := by positivity
  refine ⟨C', by linarith, fun k L s M ε σ S hk hL hε hε1 hσ hS hs => ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hn : 2 ≤ L ^ D := GridD.two_le_pow hD hL
  have hB := period_isGSweep hL hσ 0
  obtain ⟨h0, h1, h2⟩ := headline_seed_log (A := A) hk hn hε hε1 hA
  obtain ⟨ha, -, hln⟩ := log_le_rowA hk hn hε hε1
  set ε' := (ε / (2 * ((L ^ D : ℕ) : ℝ) * k)) ^ A with hε'
  have hε'0 : 0 < ε' := by
    have : (0 : ℝ) < ((L ^ D : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L ^ D)
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hlog : Real.log ((L : ℝ) ^ (2 * D) / ε') =
      Real.log ((L ^ D : ℕ) : ℝ) + Real.log (((L ^ D : ℕ) : ℝ) / ε') := by
    have hn0 : ((L ^ D : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ^ D ≠ 0)
    rw [← Real.log_mul hn0 (div_ne_zero hn0 hε'0.ne'), ← mul_div_assoc]
    congr 2
    push_cast
    ring
  have hln0 : 0 ≤ Real.log ((L ^ D : ℕ) : ℝ) := Real.log_natCast_nonneg _
  refine H k (L ^ D) ε (gateGraph (period L D σ 0)) (fun B => B = period L D σ 0)
    (fun ε' => 78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε') + 512) s M S hk hn hε hε1 hB.1
    (fun B h => by rw [h]; exact graphSweep_gateGraph hB) ?_ ?_ ?_
  · intro ε'' h0' h1' R M' S' hS' hR
    refine (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S' 2 ε'').2 (brickworkDepth_k2 L D q (2 * D * R) M' σ S' ε'' hD hL hq h0' h1' hσ
      ((tiled_const_iff.1 hS').trans (brickwork_eq_replicate hσ R).symm) ?_)
    have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    push_cast
    have h2 := mul_le_mul_of_nonneg_left hR (by linarith : (0 : ℝ) ≤ 2 * D)
    nlinarith
  · refine (hasWindows_iff S 1 _).2 (hasWindowsL_one_tiled.2 ⟨[], _, [], ?_, by rw [List.nil_append, List.append_nil]⟩)
    exact tiled_const_iff.2 (hS.trans (brickwork_eq_replicate hσ s))
  · rw [← hε']
    set a := rowA k (L ^ D) ε with haa
    have e : C * k * Real.log (2 * k) * Real.log (2 * ((L ^ D : ℕ) : ℝ) * k / ε) = C * a := by
      rw [haa, rowA]
      ring
    have h1' : Real.log (((L ^ D : ℕ) : ℝ) / ε') ≤ (1 + A) * a := by
      rw [haa, rowA]
      exact h1
    have h2' : 1 ≤ a := by
      rw [haa, rowA]
      exact h2
    have hP0 : 0 ≤ 78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε') + 512 := by
      have : 0 ≤ Real.log ((L : ℝ) ^ (2 * D) / ε') := by
        rw [hlog]
        exact add_nonneg hln0 h0
      positivity
    have hceil := (Nat.ceil_lt_add_one hP0).le
    have hlogle : Real.log ((L : ℝ) ^ (2 * D) / ε') ≤ (2 + A) * a := by
      rw [hlog]
      linear_combination h1' + hln + ha
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hx : 0 ≤ (194 * (2 + A) + 1026 + C) * L := mul_nonneg (by linarith) hL0
    have hy : 0 ≤ 156 * (D : ℝ) ^ 2 * a := mul_nonneg hD2 (by linarith)
    rw [e]
    rw [hC'] at hs
    linear_combination hs + 2 * hceil + 194 * hlogle + hx + hy + 1026 * h2'

end StrongKDesign

end

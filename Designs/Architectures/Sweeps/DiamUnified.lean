import Architectures.Sweeps.DiamPath
import Architectures.Sweeps.DiamProof
import Architectures.Sweeps.DiamUnifiedStatement
import Architectures.TwoDesign
import StrongDesign.Core.Proof
import StrongDesign.Core.Windows

/-!
# Repeated sweeps of a bounded-degree graph: proofs

Proofs of `Sweeps/DiamUnifiedStatement.lean`, and of `DiameterSweeps` and `PathPowerK2` from them.

Two queries in the same direction go through the connectivity criterion (`connectivityWindows`). A mixed pair goes
through the influence criterion: `RandomSchedule.advantage_mixed_le_voter` needs only that the biased voter model from
each single site reaches consensus, with error `ε/(2 n²)`. Consensus is `alpha_le` (`DiamProof.lean`) up to degree
`q² + 1` and `path_alpha_le` (`DiamPath.lean`) above it. For degree at most `q²` and windows with further gates the
bound is `twoDesignDiamSweeps` (`Architectures/TwoDesign.lean`).

## Main results

* `advantage_le_of_consensus`: connected windows and consensus give a strong 2-design.
* **`diameterDesign : DiameterDesign`**, **`repeatedSweepDesign : RepeatedSweepDesign`**.
* `diameterSweeps : DiameterSweeps`, `pathPowerK2 : PathPowerK2`.
-/

open Finset

noncomputable section

namespace StrongKDesign.Diam

open StrongDesign StrongDesign.Coins

variable {n q : ℕ}

/-- **Connected windows and consensus give a strong 2-design.** -/
theorem advantage_le_of_consensus [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {M R : ℕ} (S : Fin M → Edge n) {ε : ℝ}
    (hε : 0 < ε) (hW : HasWindows S R IsWindow) (hR : 9 * Real.log ((n : ℝ) / ε) ≤ R)
    (h1 : ∀ y, ex q (List.ofFn S) {y} notAbs ≤ ε / (2 * n) / n)
    (Q₁ Q₂ : Query) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    StrongDesign.advantage S Q₁ Q₂ x ≤ ε := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  by_cases hQ : Q₁.forward = Q₂.forward
  · obtain ⟨W, Bw, hP, hS⟩ := hW
    have hflat : List.ofFn S = (W 0 :: (List.ofFn fun k : Fin R => [Bw k, W k.succ]).flatten).flatten := by
      rw [hS, List.flatten_cons, List.flatten_flatten, List.map_ofFn]
      congr 2
      exact congrArg List.ofFn (funext fun k => by simp)
    rw [← FixedSchedule.advantage_concat_fixed S _ hflat]
    refine (connectivityWindows n q hq hn _ R ?_ Q₁ Q₂ hQ α x).trans ?_
    · have hc := FixedSchedule.le_countBlocks_windows (P := RandomSchedule.AlwaysConnected) R Bw (fun k => W k.succ)
        fun k _ _ => hP k
      refine hc.trans ?_
      classical
      unfold countBlocks
      rw [List.map_cons, List.countP_cons]
      exact Nat.le_add_right _ _
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hθ : 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2 ≤ Real.exp (-(1 / 9)) := by
      have h89 : 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2 ≤ 8 / 9 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [mul_nonneg (show (0 : ℝ) ≤ q - 2 by linarith) (show (0 : ℝ) ≤ 2 * q - 1 by linarith)]
      have := Real.add_one_le_exp (-(1 / 9 : ℝ))
      linarith
    have hpow : (4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2) ^ R ≤ ε / n := by
      refine (pow_le_pow_left₀ (by positivity) hθ R).trans ?_
      have hεn : ε / n = Real.exp (-Real.log ((n : ℝ) / ε)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [← Real.exp_nat_mul, hεn, Real.exp_le_exp]
      linarith
    refine (mul_le_mul_of_nonneg_left hpow (by linarith)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hn0, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
  · have e : (RandomSchedule.fixed (List.ofFn S)).advantage Q₁ Q₂ x = StrongDesign.advantage S Q₁ Q₂ x := by
      unfold RandomSchedule.advantage
      rw [RandomSchedule.mean_fixed]
      exact Boundary.apply_get_ofFn S fun _ T => StrongDesign.advantage T Q₁ Q₂ x
    rw [← e]
    refine (RandomSchedule.advantage_mixed_le_voter hq hn _ Q₁ Q₂ hQ x).trans ?_
    simp only [RandomSchedule.mean_fixed]
    have h2 : ∑ y, ex q (List.ofFn S) {y} notAbs ≤ ε / (2 * n) := by
      refine (Finset.sum_le_sum fun y _ => h1 y).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hn0.ne'
    have h3 : ((n : ℝ) - 1) * ∑ y, ex q (List.ofFn S) {y} notAbs ≤ ε / 2 := by
      refine (mul_le_mul_of_nonneg_left h2 (by linarith)).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [hε, hn2]
    linarith only [h3, hε]

/-- Consensus with error `ε/(2 n²)` costs a constant factor in the count. -/
theorem log_refine (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log ((n : ℝ) / (ε / (2 * n))) ≤ 3 * Real.log ((n : ℝ) / ε) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn2]
  have e : (n : ℝ) / (ε / (2 * n)) = 2 * (n * (n / ε)) := by field_simp
  have h1 : Real.log ((n : ℝ) / (ε / (2 * n))) = Real.log 2 + (Real.log n + Real.log ((n : ℝ) / ε)) := by
    rw [e, Real.log_mul two_ne_zero (by positivity), Real.log_mul hn0.ne' (by positivity)]
  have h2 : Real.log 2 ≤ Real.log ((n : ℝ) / ε) :=
    Real.log_le_log two_pos (hn2.trans (le_div_self hn0.le hε hε1))
  have h3 : Real.log n ≤ Real.log ((n : ℝ) / ε) := Real.log_le_log hn0 (le_div_self hn0.le hε hε1)
  linarith only [h1, h2, h3]

/-- The count for the error `ε/(2 n)`, from three times the count for `ε`. -/
theorem count_refine (hn : 2 ≤ n) {ε C M R : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hR : 3 * C * (M + Real.log ((n : ℝ) / ε)) ≤ R) :
    C * (M + Real.log ((n : ℝ) / (ε / (2 * n)))) ≤ R := by
  refine le_trans ?_ hR
  rw [mul_comm 3 C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [log_refine hn hε hε1, hM]) hC

theorem refine_bounds (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 < ε / (2 * n) ∧ ε / (2 * n) ≤ 1 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith only [hn2, hε1]

theorem diamCount_of_le {Δ : ℕ} (h : Δ ≤ q ^ 2 + 1) (G : SimpleGraph (Fin n)) (ε : ℝ) :
    diamCount q Δ G ε = (G.diam : ℝ) + Real.log ((n : ℝ) / ε) := by
  simp [diamCount, diamAlpha, h]

theorem diamCount_of_gt {Δ : ℕ} (h : ¬ Δ ≤ q ^ 2 + 1) (G : SimpleGraph (Fin n)) (ε : ℝ) :
    diamCount q Δ G ε = sizeM n G.diam (pathAlpha q Δ) + Real.log ((n : ℝ) / ε) := by
  unfold diamCount diamAlpha sizeM
  rw [ite_eq_right h]

theorem log_div_pos (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : 0 < Real.log ((n : ℝ) / ε) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine Real.log_pos ?_
  rw [lt_div_iff₀ hε]; linarith

/-- Part (i) above the degree threshold. -/
theorem windows_above [NeZero q] {Δ : ℕ} (hq : 2 ≤ q) (hΔ : q ^ 2 + 1 < Δ) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hn : 2 ≤ n) (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {R M : ℕ} (S : Fin M → Edge n) (hadj : ∀ i, G.Adj (S i).1.1 (S i).1.2)
    (hW : HasWindows S R (CoversG G)) (hR : 3 * pathC q Δ * diamCount q Δ G ε ≤ R)
    (Q₁ Q₂ : Query) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    StrongDesign.advantage S Q₁ Q₂ x ≤ ε := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hD : 1 ≤ G.diam :=
    Nat.one_le_iff_ne_zero.2 (SimpleGraph.diam_ne_zero_of_ediam_ne_top
      (SimpleGraph.connected_iff_ediam_ne_top.1 hG))
  obtain ⟨hα0, hα1⟩ := alpha_bounds hq hΔ
  have hM : 1 ≤ sizeM n G.diam (pathAlpha q Δ) := one_le_sizeM hD hα0 hα1 (by omega)
  have hl := log_div_pos hn hε hε1
  rw [diamCount_of_gt (by omega)] at hR
  have hadjl : ∀ e ∈ List.ofFn S, G.Adj e.1.1 e.1.2 := fun e he => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    exact hadj i
  have hC := pathC_ge hq hΔ
  have h9 : 9 * Real.log ((n : ℝ) / ε) ≤ R := by
    refine le_trans ?_ hR
    exact mul_le_mul (by linarith only [hC]) (le_add_of_nonneg_left (by linarith)) hl.le (by linarith only [hC])
  obtain ⟨hε0', hε1'⟩ := refine_bounds hn hε hε1
  have hR' := count_refine hn hε hε1 (by linarith only [hC]) (zero_le_one.trans hM) hR
  exact advantage_le_of_consensus hq hn S hε (StrongDesign.hasWindows_mono (fun _ => isWindow_of_coversG hG) hW) h9
    (fun y => path_alpha_le hq hΔ hn hG hdeg hD hε0' hε1' hR' hW hadjl y) Q₁ Q₂ x

/-- Part (ii): one fixed layered sweep repeated, up to degree `q² + 1`. -/
theorem repeated_below [NeZero q] {Δ χ : ℕ} (hq : 2 ≤ q) (hΔ : Δ ≤ q ^ 2 + 1) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hn : 2 ≤ n) (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) {B₀ : List (Edge n)}
    (hB : LayeredSweep G χ B₀) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {R M : ℕ} (S : Fin M → Edge n)
    (hlist : List.ofFn S = (List.replicate R B₀).flatten) (hR : 3 * diamC q Δ χ * diamCount q Δ G ε ≤ R)
    (Q₁ Q₂ : Query) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    StrongDesign.advantage S Q₁ Q₂ x ≤ ε := by
  rw [diamCount_of_le hΔ] at hR
  have hl := log_div_pos hn hε hε1
  have hwindow : IsWindow B₀ :=
    isWindow_of_coversG hG fun u v huv => List.mem_map.1 (hB.2.1 u v huv)
  have hW : HasWindows S R IsWindow := by
    refine ⟨fun _ => [], fun _ => B₀, fun _ => hwindow, ?_⟩
    simp [hlist, List.ofFn_const]
  have hC := diamC_bound hq Δ χ
  have h9 : 9 * Real.log ((n : ℝ) / ε) ≤ R := by
    refine le_trans ?_ hR
    exact mul_le_mul (by linarith only [hC]) (le_add_of_nonneg_left (Nat.cast_nonneg _)) hl.le
      (by linarith only [hC])
  obtain ⟨hε0', hε1'⟩ := refine_bounds hn hε hε1
  have hR' := count_refine hn hε hε1 (by linarith only [hC]) (Nat.cast_nonneg _) hR
  refine advantage_le_of_consensus hq hn S hε hW h9 (fun y => ?_) Q₁ Q₂ x
  rw [hlist]
  exact alpha_le hq hΔ hn hG hdeg hB hε0' hε1' hR' y

end StrongKDesign.Diam

namespace StrongKDesign

open StrongDesign StrongDesign.Coins Diam

/-- **The diameter bound for repeated sweeps, at every degree.** -/
theorem diameterDesign : DiameterDesign := by
  intro q Δ _ hq
  refine ⟨fun hne => ?_, fun hΔ χ => ?_⟩
  · by_cases hΔ : Δ ≤ q ^ 2
    · refine ⟨max (diamSweepsC q) 1, lt_max_of_lt_right one_pos, ?_⟩
      intro n G _ ε R M S hn hG hdeg hε hε1 hadj hW hR Q₁ Q₂ α _ _ x
      rw [diamCount_of_le (by omega)] at hR
      refine twoDesignDiamSweeps n q G ε M R S hq hn hG (fun v => (hdeg v).trans hΔ) hε hε1 hadj hW ?_ Q₁ Q₂ α x
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have h0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [le_div_iff₀ hε, one_mul])
      have h1 : Real.log (1 / ε) ≤ Real.log ((n : ℝ) / ε) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hn1 hε.le)
      refine le_trans ?_ hR
      exact mul_le_mul (le_max_left _ _) (by linarith) (add_nonneg (Nat.cast_nonneg _) h0)
        (le_trans zero_le_one (le_max_right _ _))
    · have hgt : q ^ 2 + 1 < Δ := by omega
      refine ⟨3 * pathC q Δ, by linarith only [pathC_ge hq hgt], ?_⟩
      intro n G _ ε R M S hn hG hdeg hε hε1 hadj hW hR Q₁ Q₂ α _ _ x
      exact windows_above hq hgt hn hG hdeg hε hε1 S hadj hW hR Q₁ Q₂ x
  · refine ⟨3 * diamC q Δ χ, by linarith only [diamC_bound hq Δ χ], ?_⟩
    intro n G _ B₀ ε R M S hn hG hdeg hB hε hε1 hlist hR Q₁ Q₂ α _ _ x
    exact repeated_below hq hΔ.le hn hG hdeg hB hε hε1 S hlist hR Q₁ Q₂ x

/-- **One fixed layered sweep repeated, at every degree.** -/
theorem repeatedSweepDesign : RepeatedSweepDesign := by
  intro q Δ χ _ hq
  by_cases hΔ : Δ = q ^ 2 + 1
  · exact (diameterDesign q Δ hq).2 hΔ χ
  obtain ⟨C, hC, H⟩ := (diameterDesign q Δ hq).1 hΔ
  refine ⟨C, hC, fun n G _ B₀ ε R M S hn hG hdeg hB hε hε1 hlist hR => ?_⟩
  refine H n G ε R M S hn hG hdeg hε hε1 (fun i => hB.1 _ ?_) ?_ hR
  · have h : S i ∈ (List.replicate R B₀).flatten := hlist ▸ List.mem_ofFn.2 ⟨i, rfl⟩
    obtain ⟨l, hl, hil⟩ := List.mem_flatten.1 h
    exact List.eq_of_mem_replicate hl ▸ hil
  · have h := hw_flatten (Pw := fun B => B = B₀) (Q := CoversG G)
      (fun B h u v huv => h ▸ List.mem_map.1 (hB.2.1 u v huv)) R (fun _ => B₀) fun _ => rfl
    rwa [List.ofFn_const, ← hlist] at h

/-- A strong 2-design for every experiment gives the two error bounds that the `k`-design lift takes as input. -/
theorem sErrLe_and_mErrLe {n q M : ℕ} [NeZero q] {S : Fin M → Edge n} {ε : ℝ}
    (h : ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      StrongDesign.advantage S Q₁ Q₂ x ≤ ε) : SErrLe (lawAvg (q := q) S) 2 ε ∧ MErrLe (q := q) S ε := by
  have hmeas : MeasErrLe (q := q) S ε := measErrLe_of_advantage fun Q₁ Q₂ α _ _ x => h Q₁ Q₂ α x
  exact ⟨sErrLe_two_of_measErrLe hmeas, mErrLe_of_measErrLe hmeas⟩

/-- **Strong `2`-designs from repetitions of one sweep, in depth `O (D + log (n / ε))`.** -/
theorem diameterSweeps : DiameterSweeps := by
  intro q Δ χ hq hΔ
  have : NeZero q := ⟨by omega⟩
  obtain ⟨C, hC, H⟩ := repeatedSweepDesign q Δ χ hq
  refine ⟨C, hC, ?_⟩
  intro n G _ B₀ hn hG hdeg hB ε hε hε1 R M S hS hR
  have hlist : List.ofFn S = (List.replicate R B₀).flatten := by
    obtain ⟨Bw, hBw, h⟩ := hS
    have : Bw = fun _ => B₀ := funext hBw
    rw [h, this, List.ofFn_const]
  refine sErrLe_and_mErrLe (H n G B₀ ε R M S hn hG hdeg hB hε hε1 hlist ?_)
  rw [diamCount_of_le hΔ]
  exact hR

/-- **Strong `2`-designs from `O (D^α n^{1−α} + log (n / ε))` sweeps above the degree threshold.** -/
theorem pathPowerK2 : PathPowerK2 := by
  intro q Δ hq hΔ
  have : NeZero q := ⟨by omega⟩
  obtain ⟨C, hC, H⟩ := (diameterDesign q Δ hq).1 (by omega)
  refine ⟨C, hC, ?_⟩
  intro n G _ hn hG hdeg ε hε hε1 R M S hS hR
  have hadj : ∀ i, G.Adj (S i).1.1 (S i).1.2 := fun i => by
    obtain ⟨Bw, hBw, hlist⟩ := hS
    have h : S i ∈ (List.ofFn Bw).flatten := hlist ▸ List.mem_ofFn.2 ⟨i, rfl⟩
    obtain ⟨l, hl, hil⟩ := List.mem_flatten.1 h
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hl
    exact (hBw k).2 _ hil
  have hW : HasWindows S R (CoversG G) := by
    obtain ⟨Bw, hBw, hlist⟩ := hS
    have h := hw_flatten (Pw := EdgeSweep G) (Q := CoversG G) (fun _ h => h.1) R Bw hBw
    rwa [← hlist] at h
  refine sErrLe_and_mErrLe (H n G ε R M S hn hG hdeg hε hε1 hadj hW ?_)
  rw [diamCount_of_gt (by omega)]
  exact hR

end StrongKDesign

end

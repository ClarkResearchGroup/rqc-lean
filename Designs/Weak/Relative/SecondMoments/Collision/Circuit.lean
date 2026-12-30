import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.TwoCopies.Criteria.SameKernel
import Designs.TwoCopies.FlipRatio.CircuitBound
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.Weak.Relative.SecondMoments.Collision.CollisionProbability
import Designs.Weak.Relative.SecondMoments.Collision.Main
import Results.Weak.Relative.Anticoncentration

/-!
# Anticoncentration gives a weak 2-design with relative error: proof for circuits

* `momentBetween_of_relDev`: a bound on all relative deviations of the label chain bounds the two-copy channel of the
  circuit in the completely positive order, if every site has a gate.
* `relDev_plus_le_of_meanCollision`: the deviation of the label chain at the labels that are all `+` is at most the
  relative deviation of the mean collision probability on any input. For sites without a gate this is an inequality. The
  proof averages the input site by site (`Probability.kernel_plus_le_meanCollision` in `CollisionProbability.lean`).
* `anticoncentrationRelative` proves `ApproxDesign.AnticoncentrationRelative`. The constant `C` of `collisionRelative`
  is absorbed in `L₀`, and `Real.posLog` covers the case that `M` is already below `ε`. `StrongDesign.toGateList`
  reverses the order of the gates, and with it the order of the layouts (`reverse_map_flatten`), so the statement for the
  label chain with the layouts before the circuit gives the one for circuits with the layouts after it, and conversely.
-/

noncomputable section

namespace BlockEquilibration.Collision

open StrongDesign

variable {n q : ℕ}

theorem momentBetween_of_relDev (hn : 1 ≤ n) (hq : 2 ≤ q) {S : List (Gate n)}
    (hcov : ∀ k, ∃ e ∈ S, k = e.fst ∨ k = e.snd) {ε : ℝ}
    (h : ∀ a b : Config n, parity a = parity b → |relDev (q : ℝ) S a b| ≤ ε) :
    MomentBetween (q := q) S (1 - ε) (1 + ε) := by
  refine momentBetween_of_kernel_ratio hn hq hcov fun σ τ hστ => ?_
  have h' := abs_le.1 (h σ τ hστ)
  rw [relDev] at h'
  exact ⟨by linarith only [h'.1], by linarith only [h'.2]⟩

theorem relDev_plus_le_of_meanCollision (_hn : 1 ≤ n) (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) (x : Reg n q) {M : ℝ}
    (h : ApproxDesign.meanCollision (ApproxDesign.circuitLaw q S) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1))) :
    relDev (q : ℝ) (toGateList S) (plus : Config n) plus ≤ M := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith
  have ht : (0 : ℝ) < (2 / ((q : ℝ) + 1)) ^ n := pow_pos (div_pos two_pos (by linarith)) n
  have h1 := (Probability.kernel_plus_le_meanCollision hq S x).trans h
  rw [← Probability.sectorWeight_plus_mul (n := n) hq, ← mul_assoc] at h1
  have h2 := le_of_mul_le_mul_right h1 ht
  rw [relDev, sub_le_iff_le_add, div_le_iff₀ (sectorWeight_pos hq1 plus), add_comm M 1]
  exact h2

namespace CircuitProof

/-! ## Schedules -/

theorem connected_reverse_map {W : List (Edge n)} (hW : StrongDesign.IsWindow W) :
    (BlockEquilibration.gateGraph (W.map toGate).reverse).Connected := by
  have h : (StrongDesign.gateGraph W).Connected := hW
  refine h.mono (SimpleGraph.fromEdgeSet_mono ?_)
  rintro z ⟨e, he, rfl⟩
  exact ⟨toGate e, List.mem_reverse.2 (List.mem_map_of_mem he), rfl⟩

/-- The gates of a connected layout touch every site. -/
theorem covers_of_connected (hn : 2 ≤ n) {W : List (Gate n)} (h : (BlockEquilibration.gateGraph W).Connected)
    (k : Fin n) : ∃ e ∈ W, k = e.fst ∨ k = e.snd := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne k
  obtain ⟨p⟩ := h.preconnected k j
  cases p with
  | nil => exact absurd rfl hj
  | cons hadj _ =>
    rw [BlockEquilibration.gateGraph, SimpleGraph.fromEdgeSet_adj] at hadj
    obtain ⟨⟨e, he, hz⟩, -⟩ := hadj
    refine ⟨e, he, ?_⟩
    rcases Sym2.eq_iff.1 hz with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1

/-- A bound on the label chain gives a weak 2-design with relative error. -/
theorem isRelativeDesign_of_relDev (hn : 2 ≤ n) (hq : 2 ≤ q) (T : List (Edge n)) {R : List (Gate n)}
    (hR : (T.map toGate).reverse = R) {ε : ℝ} (hcov : ∀ k, ∃ e ∈ R, k = e.fst ∨ k = e.snd)
    (h : ∀ a b : Config n, parity a = parity b → |relDev (q : ℝ) R a b| ≤ ε) :
    ApproxDesign.IsRelativeDesign (ApproxDesign.circuitLaw q T.get) 2 ε := by
  have hT : toGateList T.get = R := (toGateList_get T).trans hR
  have h1 : MomentBetween (q := q) (toGateList T.get) (1 - ε) (1 + ε) := by
    rw [hT]
    exact momentBetween_of_relDev (by omega) hq hcov h
  exact (StrongKDesign.isRelativeDesign_circuitLaw_iff (by omega) T.get 2 ε).2
    ((StrongKDesign.relErr_iff_weakRelLe (q := q) (by omega) T.get ε).1 (relErr_of_momentBetween h1))

/-! ## The number of layouts -/

theorem rate_nonneg {r : ℝ} (hr : 2 ≤ r) : 0 ≤ 2 * r / (r ^ 2 + 1) :=
  div_nonneg (by linarith) (add_nonneg (sq_nonneg r) zero_le_one)

theorem rate_lt_one {r : ℝ} (hr : 2 ≤ r) : 2 * r / (r ^ 2 + 1) < 1 := by
  have h1 : 0 < r - 1 := by linarith
  have h2 : (0 : ℝ) < r ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg r) one_pos
  rw [div_lt_one h2]
  nlinarith only [mul_pos h1 h1]

/-- A constant is absorbed by a constant number of layouts. -/
theorem exists_absorb {r C : ℝ} (hr : 2 ≤ r) (hC : 0 < C) : ∃ J : ℕ, C * (2 * r / (r ^ 2 + 1)) ^ J ≤ 1 := by
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hC) (rate_lt_one hr)
  refine ⟨J, ?_⟩
  have h := mul_le_mul_of_nonneg_left hJ.le hC.le
  rwa [mul_inv_cancel₀ hC.ne'] at h

/-- The condition of `AnticoncentrationRelative` on the number `m` of layouts. -/
theorem exists_extra_copies {r M ε : ℝ} (hr : 2 ≤ r) (hM : 0 ≤ M) (hε : 0 < ε) {L m : ℕ}
    (h : (L : ℝ) + Real.posLog (M / ε) / Real.log ((r ^ 2 + 1) / (2 * r)) ≤ m) :
    ∃ j : ℕ, m = L + j ∧ (2 * r / (r ^ 2 + 1)) ^ j * M ≤ ε := by
  have h1 : 0 < r - 1 := by linarith
  have h2r : (0 : ℝ) < 2 * r := by linarith
  have hd : (0 : ℝ) < r ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg r) one_pos
  have hgt : 1 < (r ^ 2 + 1) / (2 * r) := by
    rw [one_lt_div h2r]
    nlinarith only [mul_pos h1 h1]
  have hlog : 0 < Real.log ((r ^ 2 + 1) / (2 * r)) := Real.log_pos hgt
  have hx : 0 ≤ Real.posLog (M / ε) / Real.log ((r ^ 2 + 1) / (2 * r)) := div_nonneg Real.posLog_nonneg hlog.le
  have hLm : L ≤ m := by
    have h' : (L : ℝ) ≤ m := by linarith only [h, hx]
    exact_mod_cast h'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hLm
  refine ⟨j, rfl, ?_⟩
  rcases hM.eq_or_lt with h0 | hMpos
  · rw [← h0, mul_zero]
    exact hε.le
  · have hj : Real.posLog (M / ε) / Real.log ((r ^ 2 + 1) / (2 * r)) ≤ j := by
      rw [Nat.cast_add] at h
      linarith only [h]
    rw [div_le_iff₀ hlog] at hj
    have h3 : Real.log (M / ε) ≤ Real.log (((r ^ 2 + 1) / (2 * r)) ^ j) := by
      rw [Real.log_pow]
      exact le_trans (show Real.log (M / ε) ≤ Real.posLog (M / ε) from le_max_right 0 _) hj
    have h4 : M / ε ≤ ((r ^ 2 + 1) / (2 * r)) ^ j :=
      (Real.log_le_log_iff (div_pos hMpos hε) (pow_pos (by linarith only [hgt]) j)).1 h3
    rw [div_le_iff₀ hε] at h4
    have hinv : (2 * r / (r ^ 2 + 1)) ^ j * ((r ^ 2 + 1) / (2 * r)) ^ j = 1 := by
      have e : 2 * r / (r ^ 2 + 1) * ((r ^ 2 + 1) / (2 * r)) = 1 := by
        rw [div_mul_div_comm, mul_comm (r ^ 2 + 1) (2 * r), div_self (mul_pos h2r hd).ne']
      rw [← mul_pow, e, one_pow]
    calc (2 * r / (r ^ 2 + 1)) ^ j * M
        ≤ (2 * r / (r ^ 2 + 1)) ^ j * (((r ^ 2 + 1) / (2 * r)) ^ j * ε) :=
          mul_le_mul_of_nonneg_left h4 (pow_nonneg (rate_nonneg hr) j)
      _ = ε := by rw [← mul_assoc, hinv, one_mul]

/-- The error after `J + 1 + j` layouts. -/
theorem error_le {r C D M ε : ℝ} (hr : 2 ≤ r) (hC : 0 < C) (hM : 0 ≤ M) (hD : D ≤ M) {J j : ℕ}
    (hJ : C * (2 * r / (r ^ 2 + 1)) ^ J ≤ 1) (hj : (2 * r / (r ^ 2 + 1)) ^ j * M ≤ ε) :
    C * (2 * r / (r ^ 2 + 1)) ^ (J + 1 + j) * D ≤ ε := by
  have h0 := rate_nonneg hr
  have h1 := (rate_lt_one hr).le
  generalize 2 * r / (r ^ 2 + 1) = ρ at h0 h1 hJ hj ⊢
  have hX : 0 ≤ ρ ^ j * M := mul_nonneg (pow_nonneg h0 j) hM
  calc C * ρ ^ (J + 1 + j) * D ≤ C * ρ ^ (J + 1 + j) * M :=
        mul_le_mul_of_nonneg_left hD (mul_nonneg hC.le (pow_nonneg h0 _))
    _ = C * ρ ^ J * (ρ * (ρ ^ j * M)) := by ring
    _ ≤ ρ * (ρ ^ j * M) := mul_le_of_le_one_left (mul_nonneg h0 hX) hJ
    _ ≤ ρ ^ j * M := mul_le_of_le_one_left hX h1
    _ ≤ ε := hj

end CircuitProof

/-! ## The theorem -/

/-- Reversal reverses the order of the layouts and of the gates in each of them. -/
theorem reverse_map_flatten (Ws : List (List (Edge n))) :
    (Ws.flatten.map toGate).reverse = (Ws.reverse.map fun W => (W.map toGate).reverse).flatten := by
  induction Ws with
  | nil => rfl
  | cons W Ws ih =>
    rw [List.flatten_cons, List.map_append, List.reverse_append, ih, List.reverse_cons, List.map_append,
      List.flatten_append, List.map_singleton, List.flatten_singleton]

/-- **Anticoncentration controls the relative error, any fixed layouts.** -/
theorem anticoncentrationRelative : ApproxDesign.AnticoncentrationRelative := by
  intro q hq
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨L₀, C, hC, hmain⟩ := collisionRelative (q : ℝ) hq2
  obtain ⟨J, hJ⟩ := CircuitProof.exists_absorb hq2 hC
  refine ⟨L₀ + J + 1, ?_⟩
  intro n S Ws x M ε hn hWs hM hε hcoll hm
  obtain ⟨j, hmj, hj⟩ := CircuitProof.exists_extra_copies hq2 hM hε hm
  have hD := relDev_plus_le_of_meanCollision (by omega) hq S.get x hcoll
  rw [toGateList_get] at hD
  -- the layouts in the order of the label chain
  obtain ⟨Rs, hRs⟩ : ∃ Rs : List (List (Gate n)), Rs = Ws.reverse.map fun W => (W.map toGate).reverse := ⟨_, rfl⟩
  have hflat : (Ws.flatten.map toGate).reverse = Rs.flatten :=
    (reverse_map_flatten Ws).trans (congrArg List.flatten hRs.symm)
  have hlen0 : Rs.length = Ws.length := by rw [hRs, List.length_map, List.length_reverse]
  have hlen : Rs.length = L₀ + (J + 1 + j) := by omega
  have hconn : ∀ R ∈ Rs, (BlockEquilibration.gateGraph R).Connected := by
    intro R hR
    rw [hRs] at hR
    obtain ⟨W, hW, rfl⟩ := List.mem_map.1 hR
    exact CircuitProof.connected_reverse_map (hWs W (List.mem_reverse.1 hW))
  have hne : Rs ≠ [] := by
    intro h0
    have h1 : Rs.length = 0 := by rw [h0, List.length_nil]
    omega
  have hcov : ∀ k : Fin n, ∃ e ∈ Rs.flatten, k = e.fst ∨ k = e.snd := by
    intro k
    obtain ⟨R, hR⟩ := List.exists_mem_of_ne_nil Rs hne
    obtain ⟨e, he, hk⟩ := CircuitProof.covers_of_connected hn (hconn R hR) k
    exact ⟨e, List.mem_flatten.2 ⟨R, hR, he⟩, hk⟩
  have herr : C * (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ (J + 1 + j) *
      (schedKernel (q : ℝ) (S.map toGate).reverse (fun _ => true) (fun _ => true) /
        sectorWeight (q : ℝ) (fun _ : Fin n => true) - 1) ≤ ε := CircuitProof.error_le hq2 hC hM hD hJ hj
  constructor
  · refine CircuitProof.isRelativeDesign_of_relDev hn hq (S ++ Ws.flatten)
      (R := Rs.flatten ++ (S.map toGate).reverse) ?_ ?_ ?_
    · rw [List.map_append, List.reverse_append, hflat]
    · intro k
      obtain ⟨e, he, hk⟩ := hcov k
      exact ⟨e, List.mem_append_left _ he, hk⟩
    · intro a b hab
      exact (hmain n (J + 1 + j) Rs (S.map toGate).reverse hn hconn hlen a b hab).2.trans herr
  · refine CircuitProof.isRelativeDesign_of_relDev hn hq (Ws.flatten ++ S)
      (R := (S.map toGate).reverse ++ Rs.flatten) ?_ ?_ ?_
    · rw [List.map_append, List.reverse_append, hflat]
    · intro k
      obtain ⟨e, he, hk⟩ := hcov k
      exact ⟨e, List.mem_append_right _ he, hk⟩
    · intro a b hab
      exact (hmain n (J + 1 + j) Rs (S.map toGate).reverse hn hconn hlen a b hab).1.trans herr

end BlockEquilibration.Collision

end

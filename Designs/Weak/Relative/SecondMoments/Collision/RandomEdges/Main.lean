import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Averages
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Circuit
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.EdgeSlice
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Statement
import Designs.Weak.Relative.SecondMoments.Collision.Slices.CutCost

/-!
# Collision probability and relative error, random edges: the proof

`collisionRelativeRandomEdges` proves `CollisionRelativeRandomEdges` for a connected graph with `E` edges and at least `c`
edges in every cut, and `anticoncentrationRelativeRandomEdges` is the consequence for circuits. The random edges are split
into three parts.

* The first `C E/c` edges make small blocks rare (`looseRare_randomEdges`).
* The next `K` groups of `C E/c` edges are the slices of `exists_slices_weight` (`exists_sliceBound_edgeStep`). Both parts
  together are `exists_burn_in`.
* Every further edge gives a factor `exp (- (1 - 2u) c/E)` (`iterate_edgeStep_le`).

`abs_mean_relDev_le_of` puts the parts together, and `rate_split` replaces the number of edges in the third part by the
total number.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

open StrongDesign StrongKDesign MainSteps RandomEdges.MainProof

variable {n : ℕ} {q : ℝ}

/-- `K` equal slices of `k` steps are `K k` steps. -/
theorem applySlices_ofFn_iterate (T : CoeffMap n) (K k : ℕ) (f : Finset (Fin n) → ℝ) :
    applySlices (List.ofFn fun _ : Fin K => (T^[k])) f = T^[K * k] f := by
  induction K generalizing f with
  | zero =>
    have e1 : (List.ofFn fun _ : Fin 0 => (T^[k]) : List (CoeffMap n)) = [] := List.ofFn_zero
    have e2 : 0 * k = 0 := Nat.zero_mul k
    calc applySlices (List.ofFn fun _ : Fin 0 => (T^[k])) f = applySlices ([] : List (CoeffMap n)) f :=
          congrArg (fun l : List (CoeffMap n) => applySlices l f) e1
      _ = T^[0] f := rfl
      _ = T^[0 * k] f := congrArg (fun i : ℕ => T^[i] f) e2.symm
  | succ K ih =>
    have e1 : (List.ofFn fun _ : Fin (K + 1) => (T^[k]) : List (CoeffMap n)) =
        (T^[k]) :: List.ofFn fun _ : Fin K => (T^[k]) := List.ofFn_succ
    have e2 : (K + 1) * k = K * k + k := Nat.succ_mul K k
    calc applySlices (List.ofFn fun _ : Fin (K + 1) => (T^[k])) f =
          applySlices ((T^[k]) :: List.ofFn fun _ : Fin K => (T^[k])) f :=
          congrArg (fun l : List (CoeffMap n) => applySlices l f) e1
      _ = applySlices (List.ofFn fun _ : Fin K => (T^[k])) (T^[k] f) := rfl
      _ = T^[K * k] (T^[k] f) := ih (T^[k] f)
      _ = T^[K * k + k] f := (Function.iterate_add_apply T (K * k) k f).symm
      _ = T^[(K + 1) * k] f := congrArg (fun i : ℕ => T^[i] f) e2.symm

/-- The first two parts. -/
theorem exists_burn_in (hq : 2 ≤ q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n c : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ n → G.Connected → 1 ≤ c →
      G.IsEdgeConnected c → ∃ t k : ℕ, ((t + k : ℕ) : ℝ) ≤ B * ((reE G : ℝ) / c) ∧ ∀ a : Config n,
        ∃ H : Finset (Fin n) → ℝ,
          (∀ A, (edgeStep q (reW G))^[k] H A ≤ if Transient A then runCost q else 0) ∧
          ∀ (S : List (Gate n)) (b : Config n),
            |act q S (meanAct q (reW G) t (pointDensity q a)) b - act q S (haarDensity q a) b| ≤
              ∑ B, 2 * kappaPow n q * H B * plusValue q S B := by
  have hq1 : 1 < q := by linarith only [hq]
  obtain ⟨ζ, δ, hζ, hδ, hδ1, hch⟩ := exists_charges hq1
  obtain ⟨K, c₀, η, hη, hslices⟩ := exists_slices_weight hq hζ hδ
  obtain ⟨C₁, hC₁, hloose⟩ := looseRare_randomEdges hq c₀ hη
  obtain ⟨C₂, hC₂, hslice⟩ := exists_sliceBound_edgeStep hq1 hζ.le hδ hδ1 hch
  have hC₁0 : 0 ≤ C₁ := by linarith only [hC₁]
  have hC₂0 : 0 ≤ C₂ := by linarith only [hC₂]
  have hKC : 0 ≤ (K : ℝ) * (C₂ + 1) := mul_nonneg (Nat.cast_nonneg K) (by linarith only [hC₂0])
  refine ⟨C₁ + 1 + K * (C₂ + 1), by linarith only [hC₁0, hKC], ?_⟩
  intro n c G _ hn hG hc1 hc
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (reE G : ℝ) / c := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by
    rw [hE]
    exact one_le_edges_div_cut hn G hG hc1 hc
  have hE0 : 0 ≤ E := by linarith only [hE1]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈C₁ * E⌉₊ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈C₂ * E⌉₊ := ⟨_, rfl⟩
  have ht1 : C₁ * E ≤ t := by
    rw [ht]
    exact Nat.le_ceil _
  have ht2 : (t : ℝ) ≤ C₁ * E + 1 := by
    rw [ht]
    exact (Nat.ceil_lt_add_one (mul_nonneg hC₁0 hE0)).le
  have hk1 : C₂ * E ≤ k := by
    rw [hk]
    exact Nat.le_ceil _
  have hk2 : (k : ℝ) ≤ C₂ * E + 1 := by
    rw [hk]
    exact (Nat.ceil_lt_add_one (mul_nonneg hC₂0 hE0)).le
  rw [hE] at ht1 hk1
  refine ⟨t, K * k, ?_, fun a => ?_⟩
  · rw [← hE]
    have h1 : (K : ℝ) * k ≤ K * ((C₂ + 1) * E) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
      have e : (C₂ + 1) * E = C₂ * E + E := by ring
      rw [e]
      linarith only [hk2, hE1]
    have e : (C₁ + 1 + K * (C₂ + 1)) * E = C₁ * E + E + K * ((C₂ + 1) * E) := by ring
    rw [Nat.cast_add, Nat.cast_mul, e]
    linarith only [ht2, h1, hE1]
  · have hsupp : ∀ x, parity a ≠ parity x → meanAct q (reW G) t (pointDensity q a) x = 0 := by
      intro x hx
      change ∑ γ : Fin t → Edge n,
        schedWeight (reW G) γ * act q ((List.ofFn γ).map toGate) (pointDensity q a) x = 0
      refine Finset.sum_eq_zero fun γ _ => mul_eq_zero_of_right _ ?_
      rw [act_pointDensity hq1, sched_parity hq1 _ hx, zero_div]
    obtain ⟨ℒ, hℒ⟩ := hslice n c G hn hG hc1 hc
    obtain ⟨H, hH, hdev⟩ := hslices n (fun _ => (edgeStep q (reW G))^[k])
      (meanAct q (reW G) t (pointDensity q a)) a hn (fun _ => ⟨ℒ, hℒ k hk1⟩) (hloose n t c G hn hG hc1 hc ht1 a) hsupp
    refine ⟨H, fun A => ?_, hdev⟩
    have h2 := hH A
    rw [applySlices_ofFn_iterate] at h2
    exact h2

/-- **Anticoncentration controls the relative error**, random edges of a `c`-edge-connected graph,
label chain. -/
theorem collisionRelativeRandomEdges : CollisionRelativeRandomEdges := by
  intro q hq
  have hq1 : 1 < q := by linarith only [hq]
  have hK0 : 0 ≤ runCost q := zero_le_one.trans (one_le_runCost hq1)
  obtain ⟨B, hB0, hB⟩ := exists_burn_in hq
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 - 2 * moveRate q := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact sub_pos.2 (two_mul_moveRate_lt hq1)
  have hθi : 0 < θ⁻¹ := inv_pos.2 hθ0
  have hD0 : 0 ≤ 16 * runCost q * Real.exp (θ * B) :=
    mul_nonneg (mul_nonneg (by norm_num) hK0) (Real.exp_pos _).le
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 + B + 16 * runCost q * Real.exp (θ * B) + θ⁻¹ := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by linarith only [hC, hB0, hD0, hθi]
  have hCB : B ≤ C := by linarith only [hC, hD0, hθi]
  have hCD : 16 * runCost q * Real.exp (θ * B) ≤ C := by linarith only [hC, hB0, hθi]
  have hCθ' : θ⁻¹ ≤ C := by linarith only [hC, hB0, hD0]
  have hCθ : 1 ≤ C * θ := by
    have h := mul_le_mul_of_nonneg_right hCθ' hθ0.le
    rw [inv_mul_cancel₀ hθ0.ne'] at h
    exact h
  have hC0 : 0 < C := by linarith only [hC1]
  refine ⟨C, hC1, ?_⟩
  intro n T c G _ S hn hG hc1 hc hT a b hab
  have hEpos : 0 < reE G := reE_pos hn hG
  have h0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have h1 : ∑ e, reW G e = 1 := sum_reW hEpos
  have hE0 : (0 : ℝ) < (reE G : ℝ) / c := lt_of_lt_of_le one_pos (one_le_edges_div_cut hn G hG hc1 hc)
  obtain ⟨t, k, htk, hrest⟩ := hB n c G hn hG hc1 hc
  obtain ⟨H, hH, hdev⟩ := hrest a
  have hle : t + k ≤ T := by
    have h2 : B * ((reE G : ℝ) / c) ≤ C * ((reE G : ℝ) / c) := mul_le_mul_of_nonneg_right hCB hE0.le
    have h3 : ((t + k : ℕ) : ℝ) ≤ (T : ℝ) := htk.trans (h2.trans hT)
    exact_mod_cast h3
  obtain ⟨m, hm⟩ : ∃ m : ℕ, T = t + (m + k) := ⟨T - (t + k), by omega⟩
  have hTm : (T : ℝ) ≤ m + B * ((reE G : ℝ) / c) := by
    have e : (T : ℝ) = m + ((t + k : ℕ) : ℝ) := by
      rw [hm]
      push_cast
      ring
    rw [e]
    linarith only [htk]
  have hd : 0 ≤ relDev q S (plus : Config n) plus := relDev_plus_nonneg hq hn S
  have hmain : |(iidSchedule (reW G) h0 h1 T).mean fun L => relDev q (L.map toGate ++ S) a b| ≤
      16 * runCost q * Real.exp (-(θ * m / ((reE G : ℝ) / c))) * relDev q S plus plus := by
    rw [hm, hθ]
    exact abs_mean_relDev_le_of hq hn h0 h1 (Real.exp_pos _).le
      (fun f M hM hf A => iterate_edgeStep_le hq1 hn G hG hc1 hc m hM hf A) hab hH hdev S
  have hrate : Real.exp (-(θ * m / ((reE G : ℝ) / c))) ≤
      Real.exp (θ * B) * Real.exp (-((T : ℝ) / (C * ((reE G : ℝ) / c)))) :=
    rate_split hθ0 hE0 (Nat.cast_nonneg T) hC0 hCθ hTm
  have hconst : 16 * runCost q * Real.exp (-(θ * m / ((reE G : ℝ) / c))) ≤
      C * Real.exp (-((T : ℝ) / (C * ((reE G : ℝ) / c)))) := by
    calc 16 * runCost q * Real.exp (-(θ * m / ((reE G : ℝ) / c)))
        ≤ 16 * runCost q * (Real.exp (θ * B) * Real.exp (-((T : ℝ) / (C * ((reE G : ℝ) / c))))) :=
          mul_le_mul_of_nonneg_left hrate (mul_nonneg (by norm_num) hK0)
      _ = 16 * runCost q * Real.exp (θ * B) * Real.exp (-((T : ℝ) / (C * ((reE G : ℝ) / c)))) := (mul_assoc _ _ _).symm
      _ ≤ C * Real.exp (-((T : ℝ) / (C * ((reE G : ℝ) / c)))) := mul_le_mul_of_nonneg_right hCD (Real.exp_pos _).le
  have hsum := sum_div_sub_one_eq (q := q) h0 h1 T S a b
  refine (le_of_eq (congrArg (fun z : ℝ => |z|) hsum)).trans ?_
  exact hmain.trans (mul_le_mul_of_nonneg_right hconst hd)

/-- **Anticoncentration controls the relative error, random edges of a connected graph.** -/
theorem anticoncentrationRelativeRandomEdges : ApproxDesign.AnticoncentrationRelativeRandomEdges :=
  anticoncentrationRelativeRandomEdges_of collisionRelativeRandomEdges

end BlockEquilibration.Collision

end

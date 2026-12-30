import Designs.Weak.Relative.SecondMoments.Collision.Circuit

/-!
# Anticoncentration and relative error: a fixed sequence of layers

`anticoncentrationRelativeLayers` proves `ApproxDesign.AnticoncentrationRelativeLayers` from `anticoncentrationRelative`:
the layers after the first `T` are cut into groups of `ℓ` layers, each of which connects all sites, and the layers that
are left over are added to the last group (`exists_layer_groups`).
-/

noncomputable section

namespace BlockEquilibration.Collision

open StrongDesign

variable {n q : ℕ}

/-! ## Groups of layers -/

/-- `a + b` layers are `a` layers and then `b` layers. -/
theorem layerGates_add (layer : ℕ → List (Edge n)) (s a b : ℕ) :
    ApproxDesign.layerGates layer s (a + b) =
      ApproxDesign.layerGates layer s a ++ ApproxDesign.layerGates layer (s + a) b := by
  have e : ((List.range b).map fun t => a + t).map (fun t => layer (s + t)) =
      (List.range b).map fun t => layer (s + a + t) := by
    rw [List.map_map]
    refine List.map_congr_left fun t _ => ?_
    change layer (s + (a + t)) = layer (s + a + t)
    rw [Nat.add_assoc]
  change ((List.range (a + b)).map fun t => layer (s + t)).flatten =
    ((List.range a).map fun t => layer (s + t)).flatten ++ ((List.range b).map fun t => layer (s + a + t)).flatten
  rw [List.range_add, List.map_append, List.flatten_append, e]

/-- More gates keep the graph connected. -/
theorem isWindow_append {A : List (Edge n)} (h : StrongDesign.IsWindow A) (B : List (Edge n)) :
    StrongDesign.IsWindow (A ++ B) := by
  have h' : (StrongDesign.gateGraph A).Connected := h
  change (StrongDesign.gateGraph (A ++ B)).Connected
  refine h'.mono (SimpleGraph.fromEdgeSet_mono ?_)
  rintro z ⟨e, he, rfl⟩
  exact ⟨e, List.mem_append_left B he, rfl⟩

/-- At least `(m + 1) ℓ` layers are `m + 1` groups. Every group has at least `ℓ` layers. -/
theorem exists_layer_groups_succ {ℓ : ℕ} {layer : ℕ → List (Edge n)}
    (h : ∀ s, StrongDesign.IsWindow (ApproxDesign.layerGates layer s ℓ)) (m : ℕ) :
    ∀ s k : ℕ, ℓ + m * ℓ ≤ k → ∃ Ws : List (List (Edge n)), Ws.length = m + 1 ∧
      (∀ W ∈ Ws, StrongDesign.IsWindow W) ∧ ApproxDesign.layerGates layer s k = Ws.flatten := by
  induction m with
  | zero =>
    intro s k hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right ℓ (0 * ℓ)).trans hk)
    refine ⟨[ApproxDesign.layerGates layer s (ℓ + r)], rfl, fun W hW => ?_, by rw [List.flatten_singleton]⟩
    rw [List.mem_singleton.1 hW, layerGates_add]
    exact isWindow_append (h s) _
  | succ m ih =>
    intro s k hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right ℓ ((m + 1) * ℓ)).trans hk)
    have hr : (m + 1) * ℓ ≤ r := Nat.le_of_add_le_add_left hk
    have e : (m + 1) * ℓ = ℓ + m * ℓ := by ring
    obtain ⟨Ws, hlen, hwin, hflat⟩ := ih (s + ℓ) r (e.symm.le.trans hr)
    refine ⟨ApproxDesign.layerGates layer s ℓ :: Ws, by rw [List.length_cons, hlen], fun W hW => ?_, ?_⟩
    · rcases List.mem_cons.1 hW with hW' | hW'
      · rw [hW']
        exact h s
      · exact hwin W hW'
    · rw [List.flatten_cons, ← hflat]
      exact layerGates_add layer s ℓ r

/-- `m` groups of layers. Every group connects all sites. -/
theorem exists_layer_groups {ℓ : ℕ} {layer : ℕ → List (Edge n)}
    (h : ∀ s, StrongDesign.IsWindow (ApproxDesign.layerGates layer s ℓ)) {T T' m : ℕ} (hm : 1 ≤ m)
    (hT : T + m * ℓ ≤ T') :
    ∃ Ws : List (List (Edge n)), Ws.length = m ∧ (∀ W ∈ Ws, StrongDesign.IsWindow W) ∧
      ApproxDesign.layerGates layer 0 T' = ApproxDesign.layerGates layer 0 T ++ Ws.flatten := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right T ((m' + 1) * ℓ)).trans hT)
  have hk : (m' + 1) * ℓ ≤ k := Nat.le_of_add_le_add_left hT
  have e : (m' + 1) * ℓ = ℓ + m' * ℓ := by ring
  obtain ⟨Ws, hlen, hwin, hflat⟩ := exists_layer_groups_succ h m' (0 + T) k (e.symm.le.trans hk)
  refine ⟨Ws, hlen, hwin, ?_⟩
  rw [← hflat]
  exact layerGates_add layer 0 T k

/-- **A fixed sequence of layers.** -/
theorem anticoncentrationRelativeLayers : ApproxDesign.AnticoncentrationRelativeLayers := by
  intro q hq
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨L₀, hL⟩ := anticoncentrationRelative q hq
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    have h1 : 0 < (q : ℝ) - 1 := by linarith only [hq2]
    have h2 : (0 : ℝ) < 2 * q := by linarith only [hq2]
    rw [hρ]
    refine Real.log_pos ?_
    rw [one_lt_div h2]
    nlinarith only [mul_pos h1 h1]
  have hρi : 0 ≤ ρ⁻¹ := (inv_pos.2 hρ0).le
  have hL0 : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg L₀
  refine ⟨L₀ + 2 + ρ⁻¹, by linarith only [hL0, hρi], ?_⟩
  intro n ℓ layer x T T' M ε hn hwin hM hε hcoll hT
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Real.posLog (M / ε) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    exact Real.posLog_nonneg
  rw [← hp] at hT
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hx : 0 ≤ (L₀ : ℝ) + p / ρ := add_nonneg hL0 (div_nonneg hp0 hρ0.le)
  -- the number of groups
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈(L₀ : ℝ) + p / ρ⌉₊ := ⟨_, rfl⟩
  have hm1 : (L₀ : ℝ) + p / ρ ≤ m := by
    rw [hm]
    exact Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ L₀ + p / ρ + 1 := by
    rw [hm]
    exact (Nat.ceil_lt_add_one hx).le
  have h1 : ((m : ℝ) + 1) * ℓ ≤ (L₀ + p / ρ + 2) * ℓ :=
    mul_le_mul_of_nonneg_right (by linarith only [hm2]) hℓ
  have h2 : 0 ≤ (ρ⁻¹ + p * (L₀ + 2)) * ℓ :=
    mul_nonneg (add_nonneg hρi (mul_nonneg hp0 (by linarith only [hL0]))) hℓ
  have e : ((L₀ : ℝ) + 2 + ρ⁻¹) * ℓ * (1 + p) = (L₀ + p / ρ + 2) * ℓ + (ρ⁻¹ + p * (L₀ + 2)) * ℓ := by
    rw [div_eq_mul_inv]
    ring
  rw [e] at hT
  have hTm : T + (m + 1) * ℓ ≤ T' := by
    have h3 : (T : ℝ) + ((m : ℝ) + 1) * ℓ ≤ T' := by linarith only [h1, h2, hT]
    exact_mod_cast h3
  obtain ⟨Ws, hWl, hWw, hWe⟩ := exists_layer_groups hwin (Nat.le_add_left 1 m) hTm
  have hnum : (L₀ : ℝ) + Real.posLog (M / ε) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ (Ws.length : ℝ) := by
    rw [← hρ, ← hp, hWl, Nat.cast_add, Nat.cast_one]
    linarith only [hm1]
  rw [hWe]
  exact (hL n (ApproxDesign.layerGates layer 0 T) Ws x M ε hn hWw hM hε hcoll hnum).1

end BlockEquilibration.Collision

end

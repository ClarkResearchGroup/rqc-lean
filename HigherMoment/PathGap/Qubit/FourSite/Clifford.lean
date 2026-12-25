import PathGap.Qubit.CliffordBound
import PathGap.Qubit.FourSite.Compare
import RqcLean.Matrix.Projections.ThreeProjections

/-!
# The Clifford bound for the cuts at 2 and at 1 of four sites

Let `P₀, P₁, P₂` be the projections onto the operators on `t` copies of four qubits that are fixed by the Clifford groups
of the edges `{0, 1}`, `{1, 2}`, `{2, 3}`. The bounds `‖P₁ P₀ - ·‖ ≤ 2 / 5` and `‖P₂ P₁ - ·‖ ≤ 2 / 5` for neighbouring edges
(`norm_edge_comp_sub_le`) and the lemma on three projections (`Rqc.ProdSqLe.outer`, with `p = P₂`, `e = P₁`, `f = P₀`)
give the constant `(4 / 25) / (1 - 4 / 25) = 4 / 21` for the square of the norm.

## Main result

* **`cutCliffordBound_four`**: `CutCliffordBound (opSystem 4 t) 2 1 (√(4 / 21))`.

Used from `CliffordBound.lean`: `edgeProj`, `edgeProj_comm`, `norm_edge_comp_sub_le`.
-/

open Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit.FourSite

variable {t : ℕ}

/-- The projection `G` of a bound `‖B A - G‖ ≤ 2 / 5` fixes every vector fixed by `A` and by `B`, if `A` and `B` fix the
range of `G`. -/
private lemma fixed_of_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {A B G : V →ₗ[ℂ] V}
    (hG : G.IsSymmetricProjection) (hAG : ∀ x, A (G x) = G x) (hBG : ∀ x, B (G x) = G x)
    (h : ∀ x, ‖B (A x) - G x‖ ≤ 2 / 5 * ‖x‖) {x : V} (hA : A x = x) (hB : B x = x) : G x = x := by
  have h1 := h (x - G x)
  rw [map_sub, hA, hAG, map_sub, hB, hBG, map_sub, symProj_idem hG, sub_self, sub_zero] at h1
  have h2 : ‖x - G x‖ = 0 := le_antisymm (by linarith only [h1, norm_nonneg (x - G x)]) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 h2)).symm

private lemma onEdge_mem_onCut {i : Fin (4 - 1)} {c : ℕ} (h : i.1 + 1 < c ∨ c ≤ i.1) {p : PauliLabel 4}
    (hp : OnEdge i p) : p ∈ onCut 4 c := by
  have h1 : ∀ k : Fin 4, p k ≠ 0 → k.1 = i.1 ∨ k.1 = i.1 + 1 := fun k hk => by
    by_contra hne
    push Not at hne
    exact hk (hp k (fun e => hne.1 (by rw [e]; rfl)) fun e => hne.2 (by rw [e]; rfl))
  rcases h with h | h
  · refine ⟨true, fun k hk => ?_⟩
    have := h1 k hk
    simp only [side, Nat.blt_eq]
    omega
  · refine ⟨false, fun k hk => ?_⟩
    have := h1 k hk
    rw [side, Bool.eq_false_iff, ne_eq, Nat.blt_eq]
    omega

/-- **The bound `√(4 / 21)` for the quarter rotations.** -/
theorem cutCliffordBound_four (t : ℕ) : CutCliffordBound (opSystem 4 t) 2 1 (√(4 / 21)) := by
  let e₀ : Fin (4 - 1) := ⟨0, by norm_num⟩
  let e₁ : Fin (4 - 1) := ⟨1, by norm_num⟩
  let e₂ : Fin (4 - 1) := ⟨2, by norm_num⟩
  obtain ⟨Y, hY, hY0, hY1, hYb⟩ := norm_edge_comp_sub_le t (i := e₀) (j := e₁) rfl
  obtain ⟨G, hG, hG1, hG2, hGb⟩ := norm_edge_comp_sub_le t (i := e₁) (j := e₂) rfl
  have hE : ∀ i : Fin (4 - 1), (edgeProj t i).IsSymmetricProjection := fun i => fixProj_isSymmetricProjection _
  have hF := fixProj_isSymmetricProjection (opSystem 4 t).cliffAll
  have hEfix : ∀ (i : Fin (4 - 1)) (x : OpVec 4 t), edgeProj t i x = x ↔
      ∀ r, OnEdge i r → (opSystem 4 t).C r x = x := fun i x => fixProj_eq_self_iff
  -- the vectors fixed by the three edges
  have hall : ∀ x : OpVec 4 t, x ∈ (opSystem 4 t).cliffAll ↔ ∀ i, edgeProj t i x = x := by
    intro x
    rw [PauliSystem.mem_cliffAll_iff]
    constructor
    · intro h i
      exact (hEfix i x).2 fun r hr => h r ⟨siteL i, siteR i, rfl, hr⟩
    · intro h r hr
      rcases isLocal_iff.1 hr with ⟨i, -, hi⟩ | ⟨i, -, hi⟩ <;> exact (hEfix i x).1 (h i) r hi
  have hFx : ∀ i x, edgeProj t i (fixProj (opSystem 4 t).cliffAll x) = fixProj (opSystem 4 t).cliffAll x := fun i x =>
    (hall _).1 (fixProj_mem _ x) i
  have hsq : ∀ {a : ℝ} {x : OpVec 4 t}, a ^ 2 = 4 / 25 → 0 ≤ a → ∀ {v : OpVec 4 t}, ‖v‖ ≤ a * ‖x‖ →
      ‖v‖ ^ 2 ≤ 4 / 25 * ‖x‖ ^ 2 := fun ha _ v hv => by
    rw [← ha, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hA : ProdSqLe (edgeProj t e₂) (edgeProj t e₁) G (4 / 25) := fun x =>
    hsq (a := 2 / 5) (by norm_num) (by norm_num) (hGb x)
  have hB : ProdSqLe (edgeProj t e₀) (edgeProj t e₁) Y (4 / 25) :=
    ProdSqLe.symm (fun x => hsq (a := 2 / 5) (by norm_num) (by norm_num) (hYb x)) (by norm_num) (hE e₁) (hE e₀) hY
  have key := ProdSqLe.outer (hE e₂) (hE e₀) hG hY hF (fun x => (edgeProj_comm (i := e₀) (j := e₂) (by decide) x).symm)
    hG2 hG1 hY1 hY0 (fun x => fixed_of_bound hG hG1 hG2 hGb (hFx e₁ x) (hFx e₂ x))
    (fun x => fixed_of_bound hY hY0 hY1 hYb (hFx e₀ x) (hFx e₁ x))
    (fun x h1 h2 => fixProj_eq_self_iff.2 ((hall x).2 fun i => by
      fin_cases i
      · change edgeProj t e₀ x = x
        rw [← h2, hY0]
      · change edgeProj t e₁ x = x
        rw [← h1, hG1]
      · change edgeProj t e₂ x = x
        rw [← h1, hG2])) hA hB (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (4 / 25 : ℝ) / (1 - 4 / 25) = 4 / 21 by norm_num] at key
  intro w₀ h0 w₁ h1 hz
  have k0 : edgeProj t e₀ w₀ = w₀ := (hEfix e₀ w₀).2 fun r hr => h0 r (onEdge_mem_onCut (Or.inl (by decide)) hr)
  have k1 : edgeProj t e₁ w₁ = w₁ := (hEfix e₁ w₁).2 fun r hr => h1 r (onEdge_mem_onCut (Or.inr (by decide)) hr)
  have k2 : edgeProj t e₂ w₁ = w₁ := (hEfix e₂ w₁).2 fun r hr => h1 r (onEdge_mem_onCut (Or.inr (by decide)) hr)
  have k3 : G w₁ = w₁ := fixed_of_bound hG hG1 hG2 hGb k1 k2
  have k4 := key w₀
  rw [k0, hz, sub_zero] at k4
  have k5 : ‖G w₀‖ ≤ √(4 / 21) * ‖w₀‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by norm_num)]
  calc ‖inner ℂ w₀ w₁‖ = ‖inner ℂ (G w₀) w₁‖ := by rw [hG.isSymmetric, k3]
    _ ≤ ‖G w₀‖ * ‖w₁‖ := norm_inner_le_norm _ _
    _ ≤ √(4 / 21) * ‖w₀‖ * ‖w₁‖ := mul_le_mul_of_nonneg_right k5 (norm_nonneg _)

end PathGap.Qubit.FourSite

end

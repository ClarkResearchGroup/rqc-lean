import StrongDesign.Brickwork.GridDBrick
import StrongKDesign.Hyp
import StrongKDesign.Middle.Reduction
import StrongKDesign.Middle.SweepBrickwork

/-!
# `MiddleBrickwork` from a forward entropy bound

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P1 (mirror case) and the interface to P12. Notation of
`StrongKDesign/Middle/LawCE.lean` and `StrongKDesign/Middle/Reduction.lean`: `chanList p p' α l` is the composition
of the gate twirls along the edge list `l` (head first), and `EntropyLe n q p p' l θ` says
`D(Φρ ‖ E Φρ) ≤ 2θ²` for `Φ = chanList l`, every finite reference and every positive definite state `ρ`.

`middle_of_Drel` (`Reduction.lean`) needs an entropy bound for the forward channel (`W`, then the brickwork `T`) and
one for the mirror channel (`W` reversed, then `T` reversed). This file removes the mirror hypothesis for brickwork:

* the gates of one brickwork layer are pairwise disjoint, so their twirls commute and a reversed layer acts like the
  layer itself (`chanList_reverse_of_pairwise`);
* hence reversed brickwork of depth `T` in the order `σ` acts like brickwork of depth `T` in the reversed order
  `revOrder D T σ` (`chanList_brickwork_reverse`), which is again a periodic brick order (`isBrickOrder_revOrder`);
* `rev W` satisfies `MErrLe` whenever `W` does (`mErrLe_rev`), since the law of `rev W` is the inverse law of `W`.

## Main results

* `chanList_reverse_of_pairwise`, `chanList_flatMap_congr`.
* `revOrder D T σ t = σ (2D + T − 1 − (t mod 2D))`; `revOrder_of_lt`: `revOrder D T σ t = σ (T − 1 − t)` for `t < T`;
  `isBrickOrder_revOrder`.
* `chanList_brickwork_reverse`: `chanList (brickwork L D T σ).reverse = chanList (brickwork L D T (revOrder D T σ))`.
* `mErrLe_rev`: `MErrLe W ε → MErrLe (rev W) ε`.
* **`middleBrickwork_of_entropy`**: `MiddleBrickwork L D q k N η` follows from the forward entropy bound
  `EntropyLe (L^D) q p p' (List.ofFn W ++ brickwork L D (2Ds) σ) θ` for every brick order `σ`, every `s ≥ N θ`,
  every `W` with `m(ν_W) ≤ η θ` and every sector `p + p' ≤ k` (and `0 < θ ≤ 1/2`, `1 ≤ D`, `2 ≤ L`, `2 ≤ q`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Reversing lists of commuting gate twirls -/

section Commute

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem not_touches_of_gateDisjoint {e f : Edge n} (h : GateDisjoint e f) : ¬Touches e f := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rintro (h | h | h | h)
  exacts [h1 h, h2 h, h3 h, h4 h]

/-- A gate twirl commutes with the twirls along a list of edges none of which touches it. -/
theorem gateCE_chanList_comm {e : Edge n} {l : List (Edge n)} (hl : ∀ f ∈ l, ¬Touches e f)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    gateCE p p' α e (chanList p p' α l X) = chanList p p' α l (gateCE p p' α e X) := by
  induction l generalizing X with
  | nil => rfl
  | cons f l ih =>
    rw [chanList_cons, chanList_cons, ih (fun g hg => hl g (List.mem_cons_of_mem f hg)),
      gateCE_comm_of_not_touches p p' α (hl f List.mem_cons_self)]

/-- **A reversed list of pairwise non-touching gates acts like the list itself.** -/
theorem chanList_reverse_of_pairwise {l : List (Edge n)} (hl : l.Pairwise fun e f => ¬Touches e f) :
    chanList (q := q) p p' α l.reverse = chanList p p' α l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.pairwise_cons] at hl
    refine LinearMap.ext fun X => ?_
    rw [List.reverse_cons, chanList_append, ih hl.2, chanList_cons, chanList_cons, chanList_nil,
      gateCE_chanList_comm p p' α hl.1]

/-- Concatenations of lists with equal channels have equal channels. -/
theorem chanList_flatMap_congr {β : Type*} (m : List β) {f g : β → List (Edge n)}
    (h : ∀ b ∈ m, chanList (q := q) p p' α (f b) = chanList p p' α (g b)) :
    chanList (q := q) p p' α (m.flatMap f) = chanList p p' α (m.flatMap g) := by
  induction m with
  | nil => rfl
  | cons b m ih =>
    refine LinearMap.ext fun X => ?_
    rw [List.flatMap_cons, List.flatMap_cons, chanList_append, chanList_append, h b List.mem_cons_self,
      ih fun c hc => h c (List.mem_cons_of_mem b hc)]

end Commute

/-! ## Reversed brick orders -/

section RevOrder

/-- The reversed brick order: `revOrder D T σ t = σ (T − 1 − t)` for `t < T` (`revOrder_of_lt`), extended
`2D`-periodically. -/
def revOrder (D T : ℕ) (σ : ℕ → Fin D × Fin 2) (t : ℕ) : Fin D × Fin 2 :=
  σ (2 * D + T - 1 - t % (2 * D))

theorem isBrickOrder_add_mul {D : ℕ} {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (x j : ℕ) :
    σ (x + 2 * D * j) = σ x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [show x + 2 * D * (j + 1) = x + 2 * D * j + 2 * D by ring, hσ.1, ih]

theorem revOrder_of_lt {D T : ℕ} (hD : 1 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {t : ℕ}
    (ht : t < T) : revOrder D T σ t = σ (T - 1 - t) := by
  unfold revOrder
  have h1 := Nat.div_add_mod t (2 * D)
  have h2 := Nat.mod_lt t (show 0 < 2 * D by omega)
  rw [show 2 * D + T - 1 - t % (2 * D) = (T - 1 - t) + 2 * D * (t / (2 * D) + 1) by
    rw [Nat.mul_add, Nat.mul_one]; omega]
  exact isBrickOrder_add_mul hσ _ _

theorem isBrickOrder_revOrder {D : ℕ} (hD : 1 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (T : ℕ) :
    IsBrickOrder D (revOrder D T σ) := by
  have hpos : 0 < 2 * D := by omega
  refine ⟨fun t => ?_, fun a => ?_⟩
  · unfold revOrder
    rw [Nat.add_mod_right]
  · obtain ⟨t₀, ht₀, rfl⟩ := hσ.2 a
    refine ⟨(T + 2 * D - 1 - t₀) % (2 * D), Nat.mod_lt _ hpos, ?_⟩
    unfold revOrder
    rw [Nat.mod_mod]
    have h1 := Nat.div_add_mod (T + 2 * D - 1 - t₀) (2 * D)
    have h2 := Nat.mod_lt (T + 2 * D - 1 - t₀) hpos
    rw [show 2 * D + T - 1 - (T + 2 * D - 1 - t₀) % (2 * D) = t₀ + 2 * D * ((T + 2 * D - 1 - t₀) / (2 * D)) by
      omega]
    exact isBrickOrder_add_mul hσ _ _

end RevOrder

/-! ## Reversed brickwork -/

section Brick

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem chanList_brickLayer_reverse {L D : ℕ} (i : Fin D) (b : Fin 2) :
    chanList (q := q) p p' α (brickLayer L D i b).reverse = chanList p p' α (brickLayer L D i b) :=
  chanList_reverse_of_pairwise p p' α ((GridDBrick.brickLayer_pairwise i b).imp not_touches_of_gateDisjoint)

/-- **Reversed brickwork is brickwork in the reversed order**, as a composition of gate twirls. -/
theorem chanList_brickwork_reverse {L D : ℕ} (hD : 1 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (T : ℕ) : chanList (q := q) p p' α (brickwork L D T σ).reverse =
      chanList p p' α (brickwork L D T (revOrder D T σ)) := by
  unfold brickwork
  rw [List.reverse_flatMap, List.range_eq_range', List.reverse_range', List.flatMap_map,
    ← List.range_eq_range']
  refine chanList_flatMap_congr p p' α _ fun t ht => ?_
  have ht' : t < T := by simpa using ht
  simp only [Function.comp_apply, Nat.zero_add]
  rw [chanList_brickLayer_reverse, revOrder_of_lt hD hσ ht']

end Brick

/-! ## The interface for P12 -/

/-- The law of `rev W` is the inverse law of `W` and conversely, so `m(ν_{rev W}) = m(ν_W)`. -/
theorem mErrLe_rev {L : ℕ} {W : Fin L → Edge n} {ε : ℝ} (h : MErrLe (q := q) W ε) : MErrLe (q := q) (rev W) ε := by
  refine ⟨?_, ?_⟩
  · rw [← lawInvAvg_eq_lawAvg_rev]; exact h.2
  · rw [lawInvAvg_eq_lawAvg_rev, show rev (rev W) = W from funext fun k => by simp [rev]]; exact h.1

/-- `EntropyLe` only sees the channel of the last part of the edge list. -/
theorem entropyLe_append_congr {p p' : ℕ} (l : List (Edge n)) {m m' : List (Edge n)}
    (hm : ∀ (α : Type) [Fintype α] [DecidableEq α], chanList (q := q) p p' α m = chanList p p' α m') {θ : ℝ}
    (h : EntropyLe n q p p' (l ++ m) θ) : EntropyLe n q p p' (l ++ m') θ := by
  rw [entropyLe_append_iff] at h ⊢
  intro α _ _ ρ hρ hρpd
  rw [← hm α]
  exact h α ρ hρ hρpd

/-- **`MiddleBrickwork` from the forward entropy bound.** Suppose that for `1 ≤ D`, `2 ≤ L`, `2 ≤ q`,
`0 < θ ≤ 1/2`, every brick order `σ`, every `s ≥ N θ`, every `W` with `m(ν_W) ≤ η θ` and every sector
`p + p' ≤ k`, the channel "the gates of `W`, then `s` brickwork sweeps in the order `σ`" satisfies
`D(Φρ ‖ E Φρ) ≤ 2θ²` for every positive definite state `ρ` (any finite reference). Then
`MiddleBrickwork L D q k N η`. The mirror half of `MiddleBrickwork` is the forward bound for `rev W` and the order
`revOrder D (2Ds) σ`. -/
theorem middleBrickwork_of_entropy {L D q k : ℕ} (N : ℝ → ℕ) (η : ℝ → ℝ)
    (h : 1 ≤ D → 2 ≤ L → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 →
      ∀ σ : ℕ → Fin D × Fin 2, IsBrickOrder D σ → ∀ s : ℕ, N θ ≤ s →
      ∀ (a : ℕ) (W : Fin a → Edge (L ^ D)), MErrLe (q := q) W (η θ) →
      ∀ p p', p + p' ≤ k → EntropyLe (L ^ D) q p p' (List.ofFn W ++ brickwork L D (2 * D * s) σ) θ) :
    MiddleBrickwork L D q k N η := by
  intro hD hL hq θ hθ hθ2 σ hσ s hs a b W T hW hT
  refine middle_of_Drel W T k hθ.le (fun p p' hpp => ?_) (fun p p' hpp => ?_)
  · rw [hT]
    exact h hD hL hq θ hθ hθ2 σ hσ s hs a W hW p p' hpp
  · have hW' : (List.ofFn W).reverse = List.ofFn (rev W) := (ofFn_comp_rev' W).symm
    rw [hW', hT]
    refine entropyLe_append_congr _ (fun α _ _ => (chanList_brickwork_reverse p p' α hD hσ _).symm) ?_
    exact h hD hL hq θ hθ hθ2 (revOrder D (2 * D * s) σ) (isBrickOrder_revOrder hD hσ _) s hs a (rev W)
      (mErrLe_rev hW) p p' hpp

end StrongKDesign

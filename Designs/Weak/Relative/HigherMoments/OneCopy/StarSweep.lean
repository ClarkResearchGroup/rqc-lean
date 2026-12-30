import Designs.Model.WindowSequenceStatement
import Designs.Weak.Relative.HigherMoments.OneCopy.GraphCuts
import Designs.Weak.Relative.HigherMoments.OneCopy.HubState
import Designs.Weak.Relative.HigherMoments.OneCopy.TwoRegions.JoinByGate

/-!
# One sweep of a star makes groups of low degree

Part C of the plan. After one sweep of a star the averages over any partition are bounded by the bounds for states
with groups before the sweep, and the exponent is a small constant times the number of blocks minus one. The order of
the gates is arbitrary, and gates may be repeated.

## Main result

* **`exists_makesGroups_starSweep`**: for every `a > 0` there are `v ≤ a`, `c > 0` and `s₀`, which depend on `q` and
  `a` only, such that a sweep satisfies `MakesGroups` with the cost `c log (1 + s)` for a group and the weight `a`.

**Proof idea.** Read the sweep backwards from the averages over a partition `P`. All gates contain the centre. The
group of the centre is *open*: it has the factor `regionVLow τ`, at first with `τ = 0`. All other blocks are closed
groups. When a gate meets a block `D` of another group, take `D` out of its group and let `W` be the union of the open
group and `D`. On the part with `1 + regionV W ≤ θ (1 + τ)` use the merging inequality `mergeRec_procK`; `W` is the
new open group. The part on which `1 + regionV W` is about `2^j θ (1 + τ)` has the weight `(2^j θ)^(-c)` by
`exists_norm_gate_block_le`. If the threshold would exceed `s`, the open group is closed and the block of the centre
becomes the new open group. The price `u` of a closed group is a small multiple of `log (1 + s)`. It is paid by the
term `κ log (1 + τ)` of the exponent, which grows by `κ log θ` in every step; this growth is paid by the gain `a / 29`
of a merging attempt (`exp_potPhi_merge_le`). Every block is met, so no unpaid groups remain at the end. One gate is
`HubState.gate_le`; this file chooses the constants.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

theorem IsStarSweep.reverse {n : ℕ} {c : Fin n} {B : List (Edge n)} (h : IsStarSweep c B) : IsStarSweep c B.reverse :=
  ⟨fun e he => h.1 e (List.mem_reverse.1 he), fun x hx => by
    obtain ⟨e, he, hex⟩ := h.2 x hx
    exact ⟨e, List.mem_reverse.2 he, hex⟩⟩

/-- A sweep touches every site. For the centre this needs a second site. -/
theorem IsStarSweep.touches {n : ℕ} (hn : 2 ≤ n) {c : Fin n} {B : List (Edge n)} (h : IsStarSweep c B) (x : Fin n) :
    ∃ e ∈ B, e.1.1 = x ∨ e.1.2 = x := by
  by_cases hx : x = c
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    obtain ⟨y, hy⟩ := exists_ne c
    obtain ⟨e, he, -⟩ := h.2 y hy
    exact ⟨e, he, by rw [hx]; exact h.1 e he⟩
  · exact h.2 x hx

/-- A sweep connects all sites. -/
theorem IsStarSweep.isWindow {n : ℕ} {c : Fin n} {B : List (Edge n)} (h : IsStarSweep c B) : IsWindow B := by
  have key : ∀ x, (gateGraph B).Reachable c x := by
    intro x
    by_cases hx : x = c
    · rw [hx]
    · obtain ⟨e, he, hex⟩ := h.2 x hx
      have hs : s(c, x) = edgeSym e := by
        rcases h.1 e he with h1 | h1 <;> rcases hex with h2 | h2
        · exact absurd (h2.symm.trans h1) hx
        · rw [edgeSym, h1, h2]
        · rw [edgeSym, h1, h2, Sym2.eq_swap]
        · exact absurd (h2.symm.trans h1) hx
      have h2 : (gateGraph B).Adj c x := (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, he, hs⟩, Ne.symm hx⟩
      exact h2.reachable
  have : Nonempty (Fin n) := ⟨c⟩
  show (gateGraph B).Connected
  exact ⟨fun x y => (key x).symm.trans (key y)⟩

/-- The constants of `HubState.gate_le` exist, for all large `s`. -/
theorem exists_hubConst {C₀ c a : ℝ} (hC₀ : 0 < C₀) (hc : 0 < c) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ (κ ℓ : ℝ) (s₀ : ℕ), 0 < κ ∧ ∀ s : ℕ, s₀ ≤ s → HubConst C₀ c a κ ℓ (κ / 4 * Real.log (1 + s)) s := by
  have hζ : Real.exp (-(c / 2 * Real.log 2)) < 1 :=
    Real.exp_lt_one (neg_lt_zero.2 (mul_pos (half_pos hc) (Real.log_pos one_lt_two)))
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * C₀ / (1 - Real.exp (-(c / 2 * Real.log 2))) * Real.exp 5 := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    exact mul_pos (div_pos (by linarith only [hC₀]) (sub_pos.2 hζ)) (Real.exp_pos _)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 - Real.exp (-(a / 58)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact sub_pos.2 (Real.exp_lt_one (neg_lt_zero.2 (by linarith only [ha])))
  -- the length `ℓ` of one step makes the tail small
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = K / ε / (c / 2) := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]
    exact (div_pos (div_pos hK0 hε0) (half_pos hc)).le
  have hp : c / 2 * ℓ = K / ε := by
    rw [hℓ]
    field_simp
  have htail : K * Real.exp (-(c / 2 * ℓ)) ≤ ε := by
    have h1 : K / ε * Real.exp (-(K / ε)) ≤ 1 := by
      have h2 : K / ε ≤ Real.exp (K / ε) := by linarith only [Real.add_one_le_exp (K / ε)]
      calc _ ≤ Real.exp (K / ε) * Real.exp (-(K / ε)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hp]
    calc _ = ε * (K / ε * Real.exp (-(K / ε))) := by field_simp
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε0.le
      _ = ε := mul_one ε
  have hℓ1 : 0 < ℓ + 1 := by linarith only [hℓ0]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (min (c / 2) 1) (a / 58 / (ℓ + 1)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact lt_min (lt_min (half_pos hc) one_pos) (div_pos (by linarith only [ha]) hℓ1)
  have hκ1 : κ ≤ min (c / 2) 1 := by
    rw [hκ]
    exact min_le_left _ _
  have hκ2 : κ * (ℓ + 1) ≤ a / 58 := by
    rw [← le_div_iff₀ hℓ1, hκ]
    exact min_le_right _ _
  refine ⟨κ, ℓ, ⌈Real.exp (2 * ℓ)⌉₊, hκ0, fun s hs => ?_⟩
  refine ⟨hC₀.le, hc, ha.le, ha1, hκ0.le, hκ1.trans (min_le_left _ _), hκ1.trans (min_le_right _ _), hℓ0,
    ?_, ?_, ?_, ?_⟩
  · linarith only [hκ2, hκ0]
  · rw [← hε]
    refine le_trans (le_of_eq ?_) htail
    rw [hK]
    ring
  · have h1 : Real.exp (2 * ℓ) ≤ s := (Nat.le_ceil _).trans (Nat.cast_le.2 hs)
    have h2 := Real.exp_pos (2 * ℓ)
    exact (Real.le_log_iff_exp_le (by linarith only [h1, h2])).2 (by linarith only [h1])
  · ring

/-- **One sweep makes groups** (Proposition 3 of the paper proof). -/
theorem exists_makesGroups_starSweep {q : ℕ} (hq : 2 ≤ q) {a : ℝ} (ha : 0 < a) : ∃ (v c : ℝ) (s₀ : ℕ), 0 < v ∧ v ≤ a ∧
    0 < c ∧ ∀ {n : ℕ} {x : Fin n} {B : List (Edge n)}, 2 ≤ n → IsStarSweep x B → ∀ s : ℕ, s₀ ≤ s →
      MakesGroups q extraBlocks s (c * Real.log (1 + s)) v a B := by
  obtain ⟨C₀, c, hC₀, hc, hgate⟩ := exists_norm_gate_block_le q hq
  have hq1 : 1 ≤ q := by omega
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = min a 1 / 2 := ⟨_, rfl⟩
  have ha₁0 : 0 < a₁ := by
    rw [ha₁]
    exact half_pos (lt_min ha one_pos)
  have ha₁1 : 2 * a₁ ≤ a := by
    rw [ha₁]
    linarith only [min_le_left a 1]
  have ha₁2 : a₁ ≤ 1 := by
    rw [ha₁]
    linarith only [min_le_right a 1]
  obtain ⟨κ, ℓ, s₀, hκ, hK⟩ := exists_hubConst (one_pos.trans_le hC₀) hc ha₁0 ha₁2
  refine ⟨a₁ / 4, κ / 4, s₀, by linarith only [ha₁0], by linarith only [ha₁1, ha₁0], by linarith only [hκ], ?_⟩
  intro n x B hn hB s hs t α _ _ Y _ _ b hY P hP
  have hu : 0 ≤ κ / 4 * Real.log (1 + s) := mul_nonneg (by linarith only [hκ])
    (Real.log_nonneg (by linarith only [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]))
  have he := extraBlocks_nonneg (by omega : 1 ≤ n) hP
  by_cases h1 : nBlocks P ≤ 1
  · -- one block: all gates are inside it
    obtain ⟨A, hA, hAu⟩ := hP.exists_forall_mem (by omega) h1
    have h2 : extraBlocks P = 0 := le_antisymm (by
      have h3 : (nBlocks P : ℝ) ≤ 1 := by exact_mod_cast h1
      unfold extraBlocks
      linarith only [h3]) he
    have h3 := hY (GroupState.ofBlocks hP)
    rw [groupCE_ofBlocks hq1] at h3
    refine ((mergeRec_procK t α hq Y).le_nil hP hA hAu B).trans (h3.trans_eq (congrArg Real.exp ?_))
    show b + (_ * extraBlocks P + _ * extraBlocks P) = _
    simp only [h2, mul_zero, add_zero]
  · -- at least two blocks: the block of the hub is the open group
    obtain ⟨A, hA, hxA⟩ := hP.2 x
    have hp : P.Perm (A :: P.erase A) := List.perm_cons_erase hA
    have hst : HubState x s B P A 0 [] (P.erase A) := by
      refine ⟨hxA, le_rfl, Nat.cast_nonneg s, hP, hP.perm hp, fun C hC => ⟨C, hp.mem_iff.1 hC, Finset.Subset.refl C⟩,
        fun S hS => Or.inr (List.mem_of_mem_erase hS), fun S hS hne => ?_⟩
      obtain ⟨y, hy⟩ := hne
      obtain ⟨e, he, hey⟩ := hB.touches hn y
      exact ⟨e, he, hey.imp (fun h => by rw [h]; exact hy) fun h => by rw [h]; exact hy⟩
    have hg : BlockGateBound q t α n C₀ c := by
      intro R S e hRS he
      exact hgate α hRS he
    have h2 := hst.chanList_le hq (hK s hs) hg hu hY B hB.1 P A 0 [] (P.erase A) hst
    -- the projections of this state do nothing after the averages
    have h3 : openOp q t α s P A 0 ([] ++ P.erase A) (Rqc.vecE (chanList t 0 α B Y)) =
        partOp q t α P (Rqc.vecE (chanList t 0 α B Y)) := by
      have h4 : ∀ (G : List (Finset (Fin n))), (∀ S ∈ G, S ∈ P) → ∀ w : OpSpace n q t α,
          lowOps q t α s G (partOp q t α P w) = partOp q t α P w := by
        intro G
        induction G with
        | nil => exact fun _ _ => rfl
        | cons S G ih =>
          intro hG w
          rw [lowOps_cons, mul_apply_eq_comp, ih (fun C hC => hG C (List.mem_cons_of_mem _ hC)),
            lowOp_partOp hq1 s hP.1 (hG S List.mem_cons_self)]
      rw [openOp_apply, regionVLow_zero_eq_avgOp hq1, avgOp_partOp hP.1 hA (Finset.Subset.refl A), List.nil_append,
        h4 _ fun S hS => List.mem_of_mem_erase hS]
    rw [h3, partOp_vecE, norm_vecE_sq] at h2
    refine h2.trans (Real.exp_le_exp.2 ?_)
    have h4 : (2 : ℝ) ≤ nBlocks P := by exact_mod_cast (by omega : 2 ≤ nBlocks P)
    have h5 : potPhi P ≤ 2 * extraBlocks P := by
      unfold extraBlocks
      linarith only [potPhi_le P, h4]
    have h6 := mul_le_mul_of_nonneg_left h5 ha₁0.le
    have h7 := mul_le_mul_of_nonneg_right ha₁1 he
    simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero, Real.log_one]
    linarith only [h6, h7]

end StrongKDesign

end

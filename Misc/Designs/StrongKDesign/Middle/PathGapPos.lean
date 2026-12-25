import Misc.RqcLean.Entropy.ProjectionGap
import Misc.Designs.StrongKDesign.Middle.PathGapPos.Overlap
import Misc.Designs.StrongKDesign.Middle.PathGapPos.Universal
import Misc.Designs.StrongKDesign.Middle.PathGapPos.Short
import Misc.Designs.StrongKDesign.Middle.PathGapPos.Transfer
import Misc.Designs.StrongKDesign.Middle.PathGapPos.Assembly
import Misc.Designs.StrongKDesign.Middle.PathGapSanity

/-!
# The path gap is positive

`pathGap_pos`: `0 < pathGap q k` for every local dimension `q ≥ 2` and every order `k ≥ 1`. The theorems
of `Misc/` whose constants are written in terms of `pathGap q k` use it. The proof gives existence of a positive constant
and no useful numerical value. The main line uses the value `(q − 1)² / (q² + 1)` instead (`pathGapGe_value`,
`Designs/KCopies/Step2GatesToRegion/PathGapValue.lean`), whose proof is independent of this one.

## Main statements

* `exists_pathGapAt`: a positive gap for each fixed path length (the common fixed space of the edge twirls is the fixed
  space of the global twirl, and there are finitely many eigenvalues).
* `exists_pathGapGe_pos`: one positive constant for all orders `1 ≤ r ≤ k` and all lengths `b ≥ 2`. Paths longer than
  `2m`, with `12 k² ≤ q^m`, are covered by windows of at most `2m` sites whose neighbours overlap in `m` sites.
* `pathGap_pos`.
-/

namespace StrongKDesign

open StrongDesign
open Rqc (hsRe IsCondExp)

variable {n q : ℕ}

theorem PathGapAt.mono {r b : ℕ} {Δ Δ' : ℝ} (h : PathGapAt q r b Δ) (h' : Δ' ≤ Δ) : PathGapAt q r b Δ' := fun X => by
  refine (mul_le_mul_of_nonneg_right h' ?_).trans (h X)
  rw [globalTwirlR_eq_groupTwirl]
  exact hsRe_sub_condExp_nonneg (isCondExp_globalTwirlR r b) X

theorem exists_pathGapAt (hq : 2 ≤ q) (r : ℕ) {b : ℕ} (hb : 2 ≤ b) : ∃ Δ : ℝ, 0 < Δ ∧ PathGapAt q r b Δ :=
  Rqc.exists_hsGap (E := fun i : Fin (b - 1) =>
      Rqc.groupTwirl (haar (Fin q × Fin q)) ((rCopyRep r (Reg b q)).comp (gateRep (pathEdge b i))))
    (F := Rqc.groupTwirl (haar (Reg b q)) (rCopyRep r (Reg b q)))
    (fun i => isCondExp_edgeTwirlR r (pathEdge b i)) (isCondExp_globalTwirlR r b)
    (fun X h => globalTwirlR_of_edge_fixed hq hb (fun _ _ hST _ => regTwirlR_union_fixed hq hST) X h)

theorem exists_pathGapGe_pos (hq : 2 ≤ q) (k : ℕ) : ∃ Δ : ℝ, 0 < Δ ∧ PathGapGe q k Δ := by
  obtain ⟨m₀, hm₀⟩ : ∃ m, 12 * k ^ 2 < q ^ m := ⟨_, Nat.lt_pow_self (by omega)⟩
  set m := m₀ + 1 with hmdef
  have hmk : 12 * k ^ 2 ≤ q ^ m := hm₀.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hm : 1 ≤ m := by omega
  -- one constant for the finitely many short lengths and orders
  have hfin : ∀ s : Finset (ℕ × ℕ), ∃ Δ : ℝ, 0 < Δ ∧ ∀ x ∈ s, 2 ≤ x.2 → PathGapAt q x.1 x.2 Δ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert x s _ ih =>
      obtain ⟨Δ, hΔ, h⟩ := ih
      by_cases hx : 2 ≤ x.2
      · obtain ⟨Δ', hΔ', h'⟩ := exists_pathGapAt hq x.1 hx
        refine ⟨min Δ Δ', lt_min hΔ hΔ', fun y hy hy2 => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact h'.mono (min_le_right _ _)
        · exact (h y hy hy2).mono (min_le_left _ _)
      · refine ⟨Δ, hΔ, fun y hy hy2 => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact absurd hy2 hx
        · exact h y hy hy2
  obtain ⟨Δ, hΔ, hshort⟩ := hfin (Finset.range (k + 1) ×ˢ Finset.range (2 * m + 1))
  refine ⟨Δ / 4, by positivity, fun r _ hrk b hb => ?_⟩
  have hs : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ 2 * m → PathGapAt q r ℓ Δ := fun ℓ h2 hℓ =>
    hshort (r, ℓ) (by simp only [Finset.mem_product, Finset.mem_range]; omega) h2
  rcases le_or_gt b (2 * m) with hbm | hbm
  · exact (hs b hb hbm).mono (by linarith)
  · refine pathGapAt_of_parts hm hΔ (fun h1 h2 h3 h4 _ h5 h6 => Rqc.hsGap_chain h1 h2 h3 h4 h5 h6)
      (regTwirlR_comm_of_disjoint r) (regTwirlR_of_subset r) (fun S T hST => ?_)
      (regTwirlR_union_fixed hq) (fun h2 hℓ hab => (hs _ h2 hℓ).interval hab) hbm
    refine regTwirlR_overlap (by omega) S T ?_
    calc 12 * r ^ 2 ≤ 12 * k ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrk 2)
      _ ≤ q ^ m := hmk
      _ ≤ q ^ (S ∩ T).card := Nat.pow_le_pow_right (by omega) hST

/-- **The path gap is positive** for every `q ≥ 2` and `k ≥ 1`. -/
theorem pathGap_pos {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : 0 < pathGap q k := by
  obtain ⟨Δ, hΔ, h⟩ := exists_pathGapGe_pos hq k
  exact hΔ.trans_le (le_pathGap hq hk h)

end StrongKDesign

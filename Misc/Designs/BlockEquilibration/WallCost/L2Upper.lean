import Misc.Designs.BlockEquilibration.WallCost.Chars
import Misc.Designs.BlockEquilibration.WallCost.ProjPi

/-!
# Theorem 1 (strong form): `‖P_S - Π‖² ≤ c_n^{m*(S^rev S)}`

Section 2 of the note `BlockEquilibration/note/wall_cost.md`, proved without spectral theory.

Let `B = S^rev S` (a palindrome), `Y = P_B - Π` (`L²(π)`-self-adjoint) and `λ = c_n^{m*(B)}`.

1. `‖(P_S - Π) f‖² = ⟨f, Y f⟩` (`wc_l2sq_sub_proj`).
2. `Y^(N+1) = P_{B^{N+1}} - Π` (`wc_pow_sub_proj`), and `tr P_V = tr M_V` (`trace_sched_eq_trace_schedCharMat`),
   so `tr Y^(N+1) ≤ 2^n λ^(N+1)` (`wc_trace_pow_le`, from the weight bound `wc_weight_bound` and the
   superadditivity of `m*`, `wc_epow_replicate`).
3. The Cauchy–Schwarz iteration (`wc_cs_pow`) and the Hilbert–Schmidt bound (`wc_l2sq_mulVec_le`) give
   `⟨f, Y f⟩^(2^j) ≤ 2^n (λ ‖f‖²)^(2^j)` for all `j ≥ 1`, hence `⟨f, Y f⟩ ≤ λ ‖f‖²` (`wc_le_of_pow_le`).

Main result: `wallL2Strong : WallL2Strong`.
-/

open Finset
open scoped Matrix

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

theorem wc_replicate_flatten_reverse {B : List (Gate n)} (hB : B.reverse = B) (N : ℕ) :
    (List.replicate N B).flatten.reverse = (List.replicate N B).flatten := by
  simp [List.reverse_flatten, List.map_replicate, hB]

/-- `c^{m*(B^N)} ≤ (c^{m*(B)})^N` (superadditivity of `m*`). -/
theorem wc_epow_replicate {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (B : List (Gate n)) (N : ℕ) :
    epow c (mstar (List.replicate N B).flatten) ≤ epow c (mstar B) ^ N := by
  induction N with
  | zero => simpa using epow_le_one hc0 hc1 (mstar ([] : List (Gate n)))
  | succ N ih =>
    rw [List.replicate_succ, List.flatten_cons, pow_succ']
    calc epow c (mstar (B ++ (List.replicate N B).flatten))
        ≤ epow c (mstar B + mstar (List.replicate N B).flatten) :=
          epow_anti hc0 hc1 (mstarSuperadd n B _)
      _ = epow c (mstar B) * epow c (mstar (List.replicate N B).flatten) := epow_add _ _ _
      _ ≤ epow c (mstar B) * epow c (mstar B) ^ N :=
          mul_le_mul_of_nonneg_left ih (epow_nonneg hc0 _)

/-- `tr (P_B - Π)^(N+1) ≤ 2^n (c_n^{m*(B)})^(N+1)` for a palindrome `B`. -/
theorem wc_trace_pow_le {q : ℝ} (hq : 1 < q) (hn : 2 ≤ n) (B : List (Gate n)) (hB : B.reverse = B)
    (N : ℕ) :
    ((schedKernel q B - projPi q) ^ (N + 1)).trace ≤
      2 ^ n * epow (cWall n q) (mstar B) ^ (N + 1) := by
  have hc0 := cWall_nonneg hq hn
  have hc1 := cWall_le_one hq n
  rw [wc_pow_sub_proj hq, Matrix.trace_sub, trace_sched_eq_trace_schedCharMat hq,
    wc_trace_projPi hq (by omega)]
  have h1 := wc_trace_schedCharMat_le hq hn (List.replicate (N + 1) B).flatten
    (wc_replicate_flatten_reverse hB _)
  have h2 := mul_le_mul_of_nonneg_left (wc_epow_replicate hc0 hc1 B (N + 1))
    (by positivity : (0 : ℝ) ≤ 2 ^ n)
  linarith

/-- **Theorem 1**, strong form: `‖P_S - Π‖²_{L²(π)} ≤ c_n^{m*(S^rev S)}`. -/
theorem wallL2Strong : WallL2Strong := by
  intro n q S f hn hq
  have hc0 := cWall_nonneg hq hn
  have hc1 := cWall_le_one hq n
  set B : List (Gate n) := S.reverse ++ S with hBdef
  have hB : B.reverse = B := by simp [hBdef]
  set Y := schedKernel q B - projPi q with hYdef
  set lam := epow (cWall n q) (mstar B) with hlam
  have hl : 0 ≤ lam := epow_nonneg hc0 _
  have hF : 0 ≤ l2sq q f := wc_l2sq_nonneg hq f
  have hY : IsPiAdj q Y Y := wc_sub_proj_adj hq hB
  have hx : l2sq q ((schedKernel q S - projPi q).mulVec f) = piInner q f (Y.mulVec f) :=
    wc_l2sq_sub_proj hq S f
  have ha : 0 ≤ piInner q f (Y.mulVec f) := by rw [← hx]; exact wc_l2sq_nonneg hq _
  rw [hx]
  refine wc_le_of_pow_le (C := 2 ^ n) (mul_nonneg hl hF) ?_
  intro k
  have hcs := wc_cs_pow hq hY f ha (k + 1)
  have hpos : 0 < 2 ^ (k + 1) := by positivity
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ (k + 1) = M + 1 := ⟨2 ^ (k + 1) - 1, by omega⟩
  have hhalf : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have hHS := wc_l2sq_mulVec_le hq (isPiAdj_pow hY (2 ^ k)) f
  have hYY : Y ^ (2 ^ k) * Y ^ (2 ^ k) = Y ^ (M + 1) := by rw [← pow_add, ← hhalf, hM]
  have hinner : piInner q f ((Y ^ (M + 1)).mulVec f) = l2sq q ((Y ^ (2 ^ k)).mulVec f) := by
    rw [← hYY, wc_l2sq_eq_piInner, piInner_mulVec (isPiAdj_pow hY _), Matrix.mulVec_mulVec]
  have htr := wc_trace_pow_le hq hn B hB M
  rw [hM] at hcs ⊢
  rw [Nat.add_sub_cancel, hinner] at hcs
  rw [hYY] at hHS
  calc piInner q f (Y.mulVec f) ^ (M + 1)
      ≤ l2sq q f ^ M * l2sq q ((Y ^ (2 ^ k)).mulVec f) := hcs
    _ ≤ l2sq q f ^ M * ((Y ^ (M + 1)).trace * l2sq q f) :=
        mul_le_mul_of_nonneg_left hHS (pow_nonneg hF _)
    _ ≤ l2sq q f ^ M * ((2 ^ n * lam ^ (M + 1)) * l2sq q f) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htr hF) (pow_nonneg hF _)
    _ = 2 ^ n * (lam * l2sq q f) ^ (M + 1) := by ring

end BlockEquilibration

import Misc.Designs.BlockEquilibration.WallCost.Reverse
import Misc.Designs.BlockEquilibration.WallCost.L2Upper

/-!
# Theorem 3: `β^{m*(S)} ≤ ‖P_S - Π‖`, and Theorem 1 in the form `‖P_S - Π‖ ≤ c_n^{m*(S)}`

Section 4 (Step 2) of the note `BlockEquilibration/note/wall_cost.md`, and the corollaries of Theorem 2(b).

Let `V = S^rev S` (a palindrome), `Y = P_V - Π` and `k = m*(S)`. By `wc_closed_wall` some live `T` has a closed
wall `T → T` through `V` of cost `≤ 2k`, so `M_V(T, T) ≥ β^{2k}` for every `q > 1` (P2). Then
`tr Y^N = tr M_{V^N} - 2 ≥ M_{V^N}(T, T) ≥ M_V(T, T)^N ≥ β^{2kN}` (`wc_trace_schedCharMat_ge`,
`wc_diag_pow_ge`). On the other side, `‖(P_S - Π) f‖² ≤ C ‖f‖²` gives `‖Y g‖ ≤ C ‖g‖` (`wc_opnorm_of_form`, from
`Y = (P_S - Π)^* (P_S - Π)` and Cauchy–Schwarz), hence `Y^N(x, x) ≤ C^N` and `tr Y^N ≤ 2^n C^N`
(`wc_trace_pow_le_of_norm`). Letting `N → ∞` gives `β^{2k} ≤ C`.

Main results: `wallL2Lower : WallL2Lower` (Theorem 3), `wallL2 : WallL2` (Theorem 1 with Theorem 2(b)),
`wallL2Exact3 : WallL2Exact3` (`c_3 = β`).
-/

open Finset
open scoped Matrix

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## Lower bound on the trace -/

theorem wc_schedCharMat_replicate (q : ℝ) (V : List (Gate n)) (N : ℕ) :
    schedCharMat q (List.replicate N V).flatten = schedCharMat q V ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.replicate_succ, List.flatten_cons, schedCharMat_append, ih, pow_succ']

theorem wc_pow_nonneg_entries {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (N : ℕ) (i j : ι) : 0 ≤ (M ^ N) i j := by
  induction N generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ N ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hM l j)

/-- `M(i, i)^N ≤ M^N(i, i)` for a nonnegative matrix. -/
theorem wc_diag_pow_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (i : ι) (N : ℕ) : M i i ^ N ≤ (M ^ N) i i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    calc M i i ^ N * M i i ≤ (M ^ N) i i * M i i := mul_le_mul_of_nonneg_right ih (hM i i)
      _ ≤ ∑ l, (M ^ N) i l * M l i :=
        Finset.single_le_sum (f := fun l => (M ^ N) i l * M l i)
          (fun l _ => mul_nonneg (wc_pow_nonneg_entries hM N i l) (hM l i)) (Finset.mem_univ i)

/-- `2 + M_X(T, T) ≤ tr M_X` for live `T`. -/
theorem wc_trace_schedCharMat_ge {q : ℝ} (hq : 1 < q) (X : List (Gate n)) {T : Finset (Fin n)}
    (hT : IsLive T) : 2 + schedCharMat q X T T ≤ (schedCharMat q X).trace := by
  have hne : (∅ : Finset (Fin n)) ≠ univ := by
    obtain ⟨i, _⟩ := hT.1
    intro h
    have : i ∈ (∅ : Finset (Fin n)) := by rw [h]; exact Finset.mem_univ i
    simp at this
  have hT0 : T ≠ ∅ := Finset.nonempty_iff_ne_empty.1 hT.1
  have hT1 : T ≠ univ := hT.2
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun U => schedCharMat q X U U)
    (Finset.subset_univ ({∅, univ, T} : Finset (Finset (Fin n))))
    (fun U _ _ => schedCharMat_nonneg hq X U U)
  have h3 : ∑ U ∈ ({∅, univ, T} : Finset (Finset (Fin n))), schedCharMat q X U U =
      2 + schedCharMat q X T T := by
    rw [Finset.sum_insert (by simp [hne, hT0.symm]), Finset.sum_pair (Ne.symm hT1),
      schedCharMat_of_not_live q (wc_not_isLive_iff.2 (Or.inl rfl)),
      schedCharMat_of_not_live q (wc_not_isLive_iff.2 (Or.inr rfl))]
    simp only [ite_true]
    ring
  rw [h3] at hsub
  exact hsub

/-! ## Upper bound on the trace from an operator-norm bound -/

/-- `‖(P_S - Π) f‖² ≤ C ‖f‖²` for all `f` gives `‖(P_{S^rev S} - Π) g‖² ≤ C² ‖g‖²`. -/
theorem wc_opnorm_of_form {q : ℝ} (hq : 1 < q) (S : List (Gate n)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ f : Config n → ℝ, l2sq q ((schedKernel q S - projPi q).mulVec f) ≤ C * l2sq q f)
    (g : Config n → ℝ) :
    l2sq q ((schedKernel q (S.reverse ++ S) - projPi q).mulVec g) ≤ C ^ 2 * l2sq q g := by
  set Z := schedKernel q S - projPi q
  have hZ : IsPiAdj q Z (schedKernel q S.reverse - projPi q) :=
    isPiAdj_sub (wc_sched_detailed hq S) (wc_projPi_adj q)
  have hY : schedKernel q (S.reverse ++ S) - projPi q = (schedKernel q S.reverse - projPi q) * Z :=
    (wc_sub_mul_sub hq S.reverse S).symm
  set h := (schedKernel q (S.reverse ++ S) - projPi q).mulVec g
  have hL : l2sq q h = piInner q (Z.mulVec h) (Z.mulVec g) := by
    rw [wc_l2sq_eq_piInner, piInner_mulVec hZ, Matrix.mulVec_mulVec, ← hY]
  have hcs := piInner_sq_le hq (Z.mulVec h) (Z.mulVec g)
  rw [← hL, ← wc_l2sq_eq_piInner, ← wc_l2sq_eq_piInner] at hcs
  have h1 := hC h
  have h2 := hC g
  have hL0 := wc_l2sq_nonneg hq h
  have hg0 := wc_l2sq_nonneg hq g
  have hz0 := wc_l2sq_nonneg hq (Z.mulVec h)
  have hz1 := wc_l2sq_nonneg hq (Z.mulVec g)
  have h3 : l2sq q h ^ 2 ≤ (C * l2sq q h) * (C * l2sq q g) :=
    hcs.trans (mul_le_mul h1 h2 hz1 (mul_nonneg hC0 hL0))
  rcases hL0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have h4 : l2sq q h * l2sq q h ≤ l2sq q h * (C ^ 2 * l2sq q g) := by nlinarith only [h3]
    exact le_of_mul_le_mul_left h4 hpos

/-- `‖Y g‖² ≤ C² ‖g‖²` for all `g` gives `tr Y^N ≤ 2^n C^N`. -/
theorem wc_trace_pow_le_of_norm {q : ℝ} (hq : 1 < q) {Y : Matrix (Config n) (Config n) ℝ} {C : ℝ}
    (hC0 : 0 ≤ C) (hY : ∀ g : Config n → ℝ, l2sq q (Y.mulVec g) ≤ C ^ 2 * l2sq q g) (N : ℕ) :
    (Y ^ N).trace ≤ 2 ^ n * C ^ N := by
  have hpow : ∀ (N : ℕ) (g : Config n → ℝ), l2sq q ((Y ^ N).mulVec g) ≤ (C ^ 2) ^ N * l2sq q g := by
    intro N
    induction N with
    | zero => intro g; simp
    | succ N ih =>
      intro g
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ']
      calc l2sq q (Y.mulVec ((Y ^ N).mulVec g)) ≤ C ^ 2 * l2sq q ((Y ^ N).mulVec g) := hY _
        _ ≤ C ^ 2 * ((C ^ 2) ^ N * l2sq q g) := mul_le_mul_of_nonneg_left (ih g) (by positivity)
        _ = C ^ 2 * (C ^ 2) ^ N * l2sq q g := by ring
  have hdiag : ∀ x : Config n, (Y ^ N) x x ≤ C ^ N := by
    intro x
    set δ : Config n → ℝ := fun y => if y = x then 1 else 0
    have hp := piWeight_pos hq x
    have e1 : piInner q δ ((Y ^ N).mulVec δ) = piWeight q x * (Y ^ N) x x := by
      simp [piInner, δ, Matrix.mulVec, dotProduct]
    have e2 : l2sq q δ = piWeight q x := by simp [l2sq, δ]
    have hcs := piInner_sq_le hq δ ((Y ^ N).mulVec δ)
    rw [e1, ← wc_l2sq_eq_piInner, ← wc_l2sq_eq_piInner, e2] at hcs
    have h2 := hpow N δ
    rw [e2] at h2
    have h3 : (piWeight q x * (Y ^ N) x x) ^ 2 ≤ (piWeight q x * C ^ N) ^ 2 := by
      calc (piWeight q x * (Y ^ N) x x) ^ 2 ≤ piWeight q x * ((C ^ 2) ^ N * piWeight q x) :=
            hcs.trans (mul_le_mul_of_nonneg_left h2 hp.le)
        _ = (piWeight q x * C ^ N) ^ 2 := by ring
    have h4 := abs_le_of_sq_le_sq' h3 (mul_nonneg hp.le (pow_nonneg hC0 N))
    exact le_of_mul_le_mul_left h4.2 hp
  calc (Y ^ N).trace = ∑ x, (Y ^ N) x x := rfl
    _ ≤ ∑ _x : Config n, C ^ N := Finset.sum_le_sum fun x _ => hdiag x
    _ = 2 ^ n * C ^ N := by simp

/-! ## Theorem 3 -/

/-- **Theorem 3**: `β^{m*(S)} ≤ ‖P_S - Π‖_{L²(π)}`. -/
theorem wallL2Lower : WallL2Lower := by
  intro n q S C hn hq hC
  have hβ0 := wc_beta_nonneg hq
  have hβ1 := wc_beta_le_one hq
  have hC0 : 0 ≤ C := by
    have h1 := hC (fun _ => 1)
    have h2 : 0 < l2sq q (fun _ : Config n => (1 : ℝ)) :=
      Finset.sum_pos (fun x _ => by simpa using piWeight_pos hq x) Finset.univ_nonempty
    have h3 := wc_l2sq_nonneg hq ((schedKernel q S - projPi q).mulVec (fun _ => 1))
    by_contra hneg
    have : C * l2sq q (fun _ : Config n => (1 : ℝ)) < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) h2
    linarith
  cases hk : mstar S using ENat.recTopCoe with
  | top => simpa using hC0
  | coe k =>
  rw [epow_coe, ← pow_mul]
  obtain ⟨T, hTl, hcyc⟩ := wc_closed_wall S hk
  have hV : (S.reverse ++ S).reverse = S.reverse ++ S := by simp
  have ha : beta q ^ (k * 2) ≤ schedCharMat q (S.reverse ++ S) T T := by
    have h := wc_cycFrom_le_M hq (S.reverse ++ S) T T
    rw [hV] at h
    refine le_trans ?_ h
    calc beta q ^ (k * 2) = epow (beta q) ((2 * k : ℕ) : ℕ∞) := by rw [epow_coe, mul_comm]
      _ ≤ epow (beta q) (wcCycFrom (S.reverse ++ S) T T) := epow_anti hβ0 hβ1 hcyc
  have hY := wc_opnorm_of_form hq S hC0 hC
  refine wc_le_of_pow_le (C := 2 ^ n) hC0 fun j => ?_
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ (j + 1) = M + 1 := ⟨2 ^ (j + 1) - 1, by have := Nat.one_le_two_pow (n := j + 1); omega⟩
  rw [hM]
  have hnn := schedCharMat_nonneg hq (S.reverse ++ S)
  calc (beta q ^ (k * 2)) ^ (M + 1) ≤ schedCharMat q (S.reverse ++ S) T T ^ (M + 1) :=
        pow_le_pow_left₀ (pow_nonneg hβ0 _) ha _
    _ ≤ (schedCharMat q (S.reverse ++ S) ^ (M + 1)) T T := wc_diag_pow_ge hnn T _
    _ = schedCharMat q (List.replicate (M + 1) (S.reverse ++ S)).flatten T T := by
        rw [wc_schedCharMat_replicate]
    _ ≤ (schedCharMat q (List.replicate (M + 1) (S.reverse ++ S)).flatten).trace - 2 := by
        linarith [wc_trace_schedCharMat_ge hq (List.replicate (M + 1) (S.reverse ++ S)).flatten hTl]
    _ = ((schedKernel q (S.reverse ++ S) - projPi q) ^ (M + 1)).trace := by
        rw [wc_pow_sub_proj hq, Matrix.trace_sub, trace_sched_eq_trace_schedCharMat hq,
          wc_trace_projPi hq (by omega)]
    _ ≤ 2 ^ n * C ^ (M + 1) := wc_trace_pow_le_of_norm hq hC0 hY _

/-! ## Corollaries -/

/-- **Theorem 1**: `‖P_S - Π‖_{L²(π)} ≤ c_n^{m*(S)}`. -/
theorem wallL2 : WallL2 := by
  intro n q S f hn hq
  have h := wallL2Strong n q S f hn hq
  rwa [(mstarDouble n S hn).1, two_mul, epow_add, ← sq] at h

/-- **Theorem 3** at `n = 3`: `‖P_S - Π‖ = β^{m*(S)}`, since `c_3 = 2β cos(π/3) = β`. -/
theorem wallL2Exact3 : WallL2Exact3 := by
  intro q S hq
  have hc : cWall 3 q = beta q := by
    unfold cWall
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.cos_pi_div_three]
    ring
  refine ⟨fun f => ?_, fun C hC => wallL2Lower 3 q S C (by norm_num) hq hC⟩
  have h := wallL2 3 q S f (by norm_num) hq
  rwa [hc] at h

end BlockEquilibration

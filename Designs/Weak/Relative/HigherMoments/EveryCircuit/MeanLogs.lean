import Designs.Weak.Relative.HigherMoments.EveryCircuit.ProductLogs
import Designs.Weak.Relative.HigherMoments.EveryCircuit.Tours
import Designs.Weak.Relative.HigherMoments.EveryCircuit.WindowLinks

/-!
# Mean logarithms of the Casimir operators along a walk through the blocks

After one window the averaged blocks agree along links that connect them (`OneWindowBound`). By Jensen's inequality the
mean values of `ln (1 + V)` over all links have a sum of order `z + N` in the normalised state, where `N` is the number
of blocks and `exp (-z)` the loss of the squared norm. Walk through the blocks along the links, so that every link is
used at most twice. By `exists_mean_regionLog_le` the union of the blocks that are visited in a part of the walk has a
mean logarithm of at most the sum of the costs of the steps in this part.

## Main definitions and results

* `meanLog t α Z U`: the mean value of `ln (1 + V_U)` in `Z`, not normalised.
* `AgreesAlongWalk P K Z`: there is a walk through all nonempty blocks of `P` with at most `K` steps, and costs of the
  steps with sum at most `K`, that bound the mean logarithm of every part of the walk. The links do not occur in this
  statement, and it is all that the removal of a copy uses (`RemoveCopy.lean`).
* `walkConst q L τ C m`: the constant.
* **`agreesAlongWalk_of_oneWindowBound`**: it holds after one window, with `K = walkConst (z + N)`.

**Proof idea.** *Jensen.* The factors of `linkWeight` commute, because the links of a class have no common block. The
product of the `(L + V_l)^τ` has mean at most `exp (C N + z)` in the normalised state, so the sum of the `τ ln (L + V_l)`
has mean at most `C N + z` (`sum_mean_log_le`). Add the at most `m` classes.
*The walk.* `exists_tour`: a walk through the blocks with at most `2 N` steps that uses every link at most twice.
*One step* (`mean_step_le`). Let `U` be the union so far, and let `{x, y}` be a link with `x ∈ U` and `y` in the next
block `B'`. If `y ∉ U`, add `y` with `mean_link_le`. Then add `B'` with `mean_regionLog_block_le`. A single block has `V
= 0` on the averaged state.
*The constant.* Let `c_l` be the mean of `ln (1 + V_l)` in the normalised state. The sum over all links is at most
`m (C N + z) / τ`. A step along the link `l` costs `edgeConst q c_l + stepConst q + ln L` with
`stepConst q = 512 ln 20 + 4096 (9 + 86 q⁶)`, and both constants are at most `4 · 10⁵ q⁶`. The term `ln L` pays for the
first block, because `ln (1 + V) ≤ ln (L + V)`. Every link is used at most twice.
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsCLM shiftRpow vecE)

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α]

variable (t α) in
/-- The mean value of `ln (1 + V_U)` in the operator `Z`, not divided by the squared norm of `Z`. -/
def meanLog (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (U : Finset (Fin n)) : ℝ :=
  (⟪vecE Z, regionLog q t α 1 U (vecE Z)⟫_ℂ).re

/-- **The blocks agree along a walk.** There is a walk `B 0, B 1, …, B m` through the nonempty blocks of `P` that visits
all of them, with costs `c i ≥ 0` of its steps. The number of steps and the sum of the costs are at most `K`. For every
part of the walk the mean value of `ln (1 + V)` for the union of its blocks is at most the sum of the costs of its
steps. -/
def AgreesAlongWalk (P : List (Finset (Fin n))) (K : ℝ) (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : Prop :=
  ∃ (m : ℕ) (B : ℕ → Finset (Fin n)) (c : ℕ → ℝ), (m : ℝ) ≤ K ∧ (∀ i ≤ m, B i ∈ P ∧ (B i).Nonempty) ∧
    (∀ A ∈ P, A.Nonempty → ∃ i ≤ m, B i = A) ∧ (∀ i, 0 ≤ c i) ∧ ∑ i ∈ Finset.range m, c i ≤ K ∧
      ∀ i j, i ≤ j → j ≤ m →
        meanLog t α Z ((Finset.Icc i j).biUnion B) ≤ (∑ l ∈ Finset.Ico i j, c l) * hsN Z

theorem AgreesAlongWalk.mono {P : List (Finset (Fin n))} {K K' : ℝ} (h : K ≤ K')
    {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hZ : AgreesAlongWalk P K Z) : AgreesAlongWalk P K' Z := by
  obtain ⟨m, B, c, h1, h2, h3, h4, h5, h6⟩ := hZ
  exact ⟨m, B, c, h1.trans h, h2, h3, h4, h5.trans h, h6⟩

/-- The constant for the costs of the walk after one window. It does not depend on `a`. -/
def walkConst (q : ℕ) (L τ C : ℝ) (m : ℕ) : ℝ := 10 ^ 6 * (q : ℝ) ^ 6 * (1 + Real.log L) * (1 + m * (C + 1) / τ)

theorem one_le_walkConst {q : ℕ} (hq : 2 ≤ q) {L τ C : ℝ} (m : ℕ) (hL : 1 ≤ L) (hτ : 0 < τ) (hC : 0 ≤ C) :
    1 ≤ walkConst q L τ C m := by
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have h2 : (1 : ℝ) ≤ (q : ℝ) ^ 6 := one_le_pow₀ h1
  have h3 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h4 : 0 ≤ m * (C + 1) / τ := div_nonneg (mul_nonneg (Nat.cast_nonneg m) (by linarith only [hC])) hτ.le
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [h2])
    (by linarith only [h3])) (by linarith only [h4])

/-! ### One step of the walk -/

section Step

variable {L : ℝ} {U A : Finset (Fin n)} {x y : Fin n}

/-- `ln (1 + V) ≤ ln (L + V)` for `L ≥ 1`, in the mean. -/
theorem mean_regionLog_one_le (hL : 1 ≤ L) (S : Finset (Fin n)) (Y : OpSpace n q t α) :
    0 ≤ (⟪Y, regionLog q t α 1 S Y⟫_ℂ).re ∧
      (⟪Y, regionLog q t α 1 S Y⟫_ℂ).re ≤ (⟪Y, regionLog q t α L S Y⟫_ℂ).re := by
  obtain ⟨N, p, l, hp, hl, -, hf, -⟩ := exists_spectral_weights (regionV_nonneg (q := q) (t := t) (α := α) S) Y
  have h1 : (⟪Y, regionLog q t α 1 S Y⟫_ℂ).re = ∑ i, p i * Real.log (1 + l i) := hf _
  have h2 : (⟪Y, regionLog q t α L S Y⟫_ℂ).re = ∑ i, p i * Real.log (L + l i) := hf _
  rw [h1, h2]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.log_nonneg (by linarith only [hl i])),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [hl i])
      (by linarith only [hL])) (hp i)⟩

/-- The mean logarithm of an averaged block is `ln L`. -/
theorem mean_regionLog_of_fixed {Y : OpSpace n q t α} (hY : hsCLM (regionCE t 0 α A) Y = Y) :
    (⟪Y, regionLog q t α L A Y⟫_ℂ).re = Real.log L * ‖Y‖ ^ 2 := by
  obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective Y
  rw [Rqc.hsCLM_vecE] at hY
  have h1 : regionV q t α A (vecE X) = ((0 : ℝ) : ℂ) • vecE X := by
    rw [regionV_vecE_eq_zero (vecE.injective hY), Complex.ofReal_zero, zero_smul]
  have h2 := regionLog_apply_of_eigenvector h1 L
  rw [add_zero] at h2
  exact Rqc.re_inner_of_eigenvector h2

/-- One more site `y`, joined to `U` by the link `{x, y}`. -/
theorem mean_link_le (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hx : x ∈ U) (hy : y ∉ U)
    (Y : OpSpace n q t α) : (⟪Y, regionLog q t α L (insert y U) Y⟫_ℂ).re ≤
      (⟪Y, regionLog q t α L U Y⟫_ℂ).re + edgeConst q * (⟪Y, regionLog q t α 1 {x, y} Y⟫_ℂ).re +
        512 * Real.log 20 * ‖Y‖ ^ 2 := by
  have h := Rqc.re_inner_le_of_le (regionLog_insert_le (t := t) (α := α) hq hL hb hx hy) Y
  rw [re_inner_add_apply, re_inner_add_apply, re_inner_real_smul_apply, re_inner_real_smul_apply,
    re_inner_one_apply] at h
  exact h

/-- The additive constant for one step of the walk. -/
def stepConst (q : ℕ) : ℝ := 512 * Real.log 20 + 4096 * (9 + 86 * (q : ℝ) ^ 6)

theorem stepConst_nonneg (q : ℕ) : 0 ≤ stepConst q := by
  have h1 : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  unfold stepConst
  positivity

/-- **One step of the walk.** The block `A` contains `y`, and `x ∈ U`. On a vector that is averaged over `A` the mean
logarithm of `U ∪ A` exceeds that of `U` by at most a constant and the term of the link `{x, y}`. -/
theorem mean_step_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hx : x ∈ U) (hy : y ∈ A)
    {Y : OpSpace n q t α} (hY : hsCLM (regionCE t 0 α A) Y = Y) :
    (⟪Y, regionLog q t α L (U ∪ A) Y⟫_ℂ).re ≤ (⟪Y, regionLog q t α L U Y⟫_ℂ).re +
      edgeConst q * (⟪Y, regionLog q t α 1 {x, y} Y⟫_ℂ).re + stepConst q * ‖Y‖ ^ 2 := by
  have h0 := mul_nonneg (edgeConst_nonneg q) (mean_regionLog_one_le le_rfl {x, y} Y).1
  have h1 : 0 ≤ 512 * Real.log 20 * ‖Y‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (sq_nonneg _)
  unfold stepConst
  by_cases hyU : y ∈ U
  · have h2 := mean_regionLog_block_le hq hL hb ⟨y, Finset.mem_inter.2 ⟨hy, hyU⟩⟩ hY
    linarith only [h0, h1, h2]
  · have h2 := mean_regionLog_block_le hq hL hb ⟨y, Finset.mem_inter.2 ⟨hy, Finset.mem_insert_self y U⟩⟩ hY
    have h3 : insert y U ∪ A = U ∪ A := by
      rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right U hy)]
    rw [h3] at h2
    have h4 := mean_link_le (by omega) hL hb hx hyU Y
    linarith only [h2, h4]

/-- **The mean logarithms along a walk.** The step from `B i` to `B (i + 1)` costs `c i ≥ ln L`, in units of the squared
norm of `Y`. -/
theorem mean_walk_le (hL : 1 ≤ L) {Y : OpSpace n q t α} {B : ℕ → Finset (Fin n)} {c : ℕ → ℝ} {m : ℕ}
    (hY : ∀ i ≤ m, hsCLM (regionCE t 0 α (B i)) Y = Y)
    (hstep : ∀ i < m, ∀ U : Finset (Fin n), B i ⊆ U → (⟪Y, regionLog q t α L (U ∪ B (i + 1)) Y⟫_ℂ).re ≤
      (⟪Y, regionLog q t α L U Y⟫_ℂ).re + (c i - Real.log L) * ‖Y‖ ^ 2) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    (⟪Y, regionLog q t α 1 ((Finset.Icc i j).biUnion B) Y⟫_ℂ).re ≤ (∑ l ∈ Finset.Ico i j, c l) * ‖Y‖ ^ 2 := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hij
  · rw [Finset.Icc_self, Finset.singleton_biUnion, regionLog_one_apply_eq_zero (hY i hj), inner_zero_right,
      Complex.zero_re, Finset.Ico_self, Finset.sum_empty, zero_mul]
  refine (mean_regionLog_one_le hL _ Y).2.trans ?_
  have hlog : 0 ≤ Real.log L * ‖Y‖ ^ 2 := mul_nonneg (Real.log_nonneg hL) (sq_nonneg _)
  have hU : ∀ k, i ≤ k → (Finset.Icc i (k + 1)).biUnion B = (Finset.Icc i k).biUnion B ∪ B (k + 1) := fun k hk => by
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.biUnion_insert, Finset.union_comm]
  have hB : ∀ k, i ≤ k → B k ⊆ (Finset.Icc i k).biUnion B := fun k hk =>
    Finset.subset_biUnion_of_mem B (Finset.mem_Icc.2 ⟨hk, le_rfl⟩)
  induction j, hij using Nat.le_induction with
  | base =>
    have h1 := hstep i (by omega) _ (hB i le_rfl)
    rw [← hU i le_rfl, Finset.Icc_self, Finset.singleton_biUnion, mean_regionLog_of_fixed (hY i (by omega))] at h1
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
    linarith only [h1]
  | succ k hk ih =>
    have hik : i ≤ k := by omega
    have h1 := hstep k (by omega) _ (hB k hik)
    rw [← hU k hik] at h1
    rw [Finset.sum_Ico_succ_top hik]
    have h2 := ih hik (by omega)
    linarith only [h1, h2, hlog]

end Step

/-! ### The links of one class -/

/-- The mean logarithms of the links of a class add up to at most `(C N + z) / τ`, in units of the squared norm. -/
theorem sum_links_le {L τ c : ℝ} (hL : 1 ≤ L) (hτ : 0 < τ) {P : List (Finset (Fin n))} (hP : ValidP P)
    {l : List (Edge n)}
    (hl : l.Pairwise fun e e' => ∀ B ∈ P, ¬((e.1.1 ∈ B ∨ e.1.2 ∈ B) ∧ (e'.1.1 ∈ B ∨ e'.1.2 ∈ B)))
    {Y : OpSpace n q t α} (h : (⟪Y, linkWeight q t α L τ l Y⟫_ℂ).re ≤ Real.exp c * ‖Y‖ ^ 2) :
    (l.map fun e => (⟪Y, regionLog q t α 1 {e.1.1, e.1.2} Y⟫_ℂ).re).sum ≤ c / τ * ‖Y‖ ^ 2 := by
  have h1 : (l.map fun e => (⟪Y, regionLog q t α L {e.1.1, e.1.2} Y⟫_ℂ).re).sum ≤ c / τ * ‖Y‖ ^ 2 := by
    refine sum_mean_log_le (A := fun e : Edge n => regionV q t α {e.1.1, e.1.2}) (zero_lt_one.trans_le hL) hτ
      (fun e _ => regionV_nonneg _) (hl.imp fun {e e'} he => commute_regionV (Or.inr (Or.inr ?_))) h
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨B, hB, hxB⟩ := hP.2 x
    refine he B hB ⟨?_, ?_⟩
    · rcases Finset.mem_insert.1 hx with h2 | h2
      · exact Or.inl (h2 ▸ hxB)
      · exact Or.inr (Finset.mem_singleton.1 h2 ▸ hxB)
    · rcases Finset.mem_insert.1 hx' with h2 | h2
      · exact Or.inl (h2 ▸ hxB)
      · exact Or.inr (Finset.mem_singleton.1 h2 ▸ hxB)
  exact (List.sum_le_sum fun e _ => (mean_regionLog_one_le hL _ Y).2).trans h1

/-! ### The walk -/

/-- The link `e` joins the blocks `A` and `B` of `P`. -/
def Joins (P : List (Finset (Fin n))) (e : Edge n) (A B : Finset (Fin n)) : Prop :=
  A ∈ P ∧ B ∈ P ∧ (e.1.1 ∈ A ∧ e.1.2 ∈ B ∨ e.1.2 ∈ A ∧ e.1.1 ∈ B)

theorem Joins.symm {P : List (Finset (Fin n))} {e : Edge n} {A B : Finset (Fin n)} (h : Joins P e A B) :
    Joins P e B A :=
  ⟨h.2.1, h.1, h.2.2.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩⟩

/-- Two blocks of a partition with a common site are equal. -/
theorem ValidP.eq_of_mem {P : List (Finset (Fin n))} (hP : ValidP P) {A B : Finset (Fin n)} (hA : A ∈ P) (hB : B ∈ P)
    {x : Fin n} (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra h
  have : Std.Symm (Disjoint : Finset (Fin n) → Finset (Fin n) → Prop) := ⟨fun _ _ h => h.symm⟩
  exact Finset.disjoint_left.1 (hP.1.forall hA hB h) hxA hxB

/-- The two blocks of a link are determined by the link. -/
theorem Joins.unique {P : List (Finset (Fin n))} (hP : ValidP P) {e : Edge n} {A B A' B' : Finset (Fin n)}
    (h : Joins P e A B) (h' : Joins P e A' B') : B' = A ∨ B' = B := by
  obtain ⟨hA, hB, h⟩ := h
  obtain ⟨-, hB', h'⟩ := h'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨-, h3⟩ | ⟨-, h3⟩
  · exact Or.inr (hP.eq_of_mem hB' hB h3 h2)
  · exact Or.inl (hP.eq_of_mem hB' hA h3 h1)
  · exact Or.inl (hP.eq_of_mem hB' hA h3 h1)
  · exact Or.inr (hP.eq_of_mem hB' hB h3 h2)

/-- The arithmetic of the constant: `S` is the sum of the means over the links, `N` the number of blocks. -/
theorem walk_cost_le {q : ℕ} (hq : 2 ≤ q) {L τ C z N S : ℝ} {m : ℕ} (hL : 1 ≤ L) (hτ : 0 < τ) (hC : 0 ≤ C) (hz : 0 ≤ z)
    (hN : 0 ≤ N) (hS : S ≤ m * ((C * N + z) / τ)) :
    2 * (edgeConst q * S + N * (stepConst q + Real.log L)) ≤ walkConst q L τ C m * (z + N) := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (q : ℝ) ^ 6 := ⟨_, rfl⟩
  have hQ64 : 64 ≤ Q := by
    rw [hQ]
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 6
  have hQ4 : (q : ℝ) ^ 4 ≤ Q := by
    rw [hQ]
    exact pow_le_pow_right₀ (by linarith only [h2]) (by norm_num)
  have ha : edgeConst q ≤ 2048 * Q := by
    unfold edgeConst
    linarith only [hQ4, hQ64]
  have h20 : Real.log 20 ≤ 19 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hs : stepConst q ≤ 400000 * Q := by
    unfold stepConst
    rw [← hQ]
    linarith only [h20, hQ64]
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = m / τ := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact div_nonneg (Nat.cast_nonneg m) hτ.le
  have hzN : 0 ≤ z + N := add_nonneg hz hN
  have hCN : C * N + z ≤ (C + 1) * (z + N) := by
    have h3 := mul_nonneg hC hz
    linarith only [h3, hN]
  have hR0 : 0 ≤ T * (C + 1) * (z + N) := mul_nonneg (mul_nonneg hT0 (by linarith only [hC])) hzN
  have hS' : S ≤ T * (C + 1) * (z + N) := by
    refine hS.trans ?_
    have h3 : (m : ℝ) * ((C * N + z) / τ) = T * (C * N + z) := by
      rw [hT]
      ring
    rw [h3, mul_assoc]
    exact mul_le_mul_of_nonneg_left hCN hT0
  have e1 : walkConst q L τ C m * (z + N) =
      10 ^ 6 * Q * (1 + Real.log L) * (z + N) + 10 ^ 6 * Q * (1 + Real.log L) * (T * (C + 1) * (z + N)) := by
    unfold walkConst
    rw [← hQ, hT]
    ring
  rw [e1]
  have hQ0 : 0 ≤ Q := by linarith only [hQ64]
  -- the links
  have h4 : 2 * (edgeConst q * S) ≤ 10 ^ 6 * Q * (1 + Real.log L) * (T * (C + 1) * (z + N)) := by
    have h5 := mul_le_mul_of_nonneg_left hS' (edgeConst_nonneg q)
    have h6 := mul_le_mul_of_nonneg_right ha hR0
    have h7 := mul_nonneg hQ0 hR0
    have h8 := mul_nonneg (mul_nonneg hQ0 hl) hR0
    linarith only [h5, h6, h7, h8]
  -- the blocks
  have h9 : 2 * (N * (stepConst q + Real.log L)) ≤ 10 ^ 6 * Q * (1 + Real.log L) * (z + N) := by
    have h5 : stepConst q + Real.log L ≤ 400000 * Q * (1 + Real.log L) := by
      have h6 := mul_le_mul_of_nonneg_right hQ64 hl
      linarith only [hs, h6, hl]
    have h6 := mul_le_mul_of_nonneg_left h5 hN
    have h7 := mul_nonneg (mul_nonneg hQ0 (by linarith only [hl] : 0 ≤ 1 + Real.log L)) hN
    have h8 := mul_nonneg (mul_nonneg hQ0 (by linarith only [hl] : 0 ≤ 1 + Real.log L)) hz
    linarith only [h6, h7, h8]
  linarith only [h4, h9]

/-- The number of steps is at most twice the number of blocks. -/
theorem two_le_walkConst {q : ℕ} (hq : 2 ≤ q) {L τ C : ℝ} (m : ℕ) (hL : 1 ≤ L) (hτ : 0 < τ) (hC : 0 ≤ C) :
    2 ≤ walkConst q L τ C m := by
  have h1 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (2 : ℝ) ≤ (q : ℝ) ^ 6 := h1.trans (le_self_pow₀ (by linarith only [h1]) (by norm_num))
  have h3 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h4 : 0 ≤ m * (C + 1) / τ := div_nonneg (mul_nonneg (Nat.cast_nonneg m) (by linarith only [hC])) hτ.le
  have h5 := one_le_mul_of_one_le_of_one_le (show 1 ≤ 1 + Real.log L by linarith only [h3])
    (show 1 ≤ 1 + m * (C + 1) / τ by linarith only [h4])
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 10 ^ 6 * (q : ℝ) ^ 6 by positivity)
  unfold walkConst
  rw [mul_assoc]
  linarith only [h2, h6]

/-- **After one window all blocks agree along a walk.** Let the squared norm of `Y` after the averages over the blocks
of `P'` be at most `exp (b + a potPhi P')` for all partitions `P'`. If after the window `W` and the averages over the
blocks of `P` the squared norm is still at least `exp (b - z)`, then the blocks of `P` agree along a walk with a number
of steps and costs of order `z` plus the number of blocks. -/
theorem agreesAlongWalk_of_oneWindowBound (hq : 2 ≤ q) {L a τ C : ℝ} {m : ℕ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) (hτ : 0 < τ) (hC : 0 ≤ C) (h : OneWindowBound q L a τ C m)
    {W : List (Edge n)} {P : List (Finset (Fin n))} (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) {b z : ℝ}
    (hn : 1 ≤ n) (hW : IsWindow W) (hP : ValidP P) (hY : FineBound potPhi t a b Y) (hz : 0 ≤ z)
    (hlow : Real.exp (b - z) ≤ hsN (partCE t α P (chanList t 0 α W Y))) :
    AgreesAlongWalk P (walkConst q L τ C m * (z + nBlocks P)) (partCE t α P (chanList t 0 α W Y)) := by
  obtain ⟨Λ, hΛm, hΛ, hΛw⟩ := h W hW P hP
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = partCE t α P (chanList t 0 α W Y) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = nBlocks P := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Nat.cast_nonneg _
  rw [← hZ, ← hN]
  rw [← hZ] at hlow
  have hfix : ∀ A ∈ P, hsCLM (regionCE t 0 α A) (vecE Z) = (vecE Z : OpSpace n q t α) := fun A hA => by
    rw [Rqc.hsCLM_vecE, hZ, regionCE_partCE t α hP.1 hA (Finset.Subset.refl A)]
  have hnorm : ‖(vecE Z : OpSpace n q t α)‖ ^ 2 = hsN Z := norm_vecE_sq Z
  have hZ0 : 0 < hsN Z := (Real.exp_pos _).trans_le hlow
  -- the mean logarithms of the links, normalised
  obtain ⟨μ, hμ⟩ : ∃ μ : Edge n → ℝ, μ = fun e => meanLog t α Z {e.1.1, e.1.2} / hsN Z := ⟨_, rfl⟩
  have hμ0 : ∀ e, 0 ≤ μ e := fun e => by
    rw [hμ]
    exact div_nonneg (mean_regionLog_one_le le_rfl _ _).1 hZ0.le
  have hμe : ∀ e : Edge n, (⟪vecE Z, regionLog q t α 1 {e.1.1, e.1.2} (vecE Z)⟫_ℂ).re = μ e * hsN Z := fun e => by
    rw [hμ]
    exact (div_mul_cancel₀ _ hZ0.ne').symm
  have hcl : 0 ≤ (C * N + z) / τ := div_nonneg (add_nonneg (mul_nonneg hC hN0) hz) hτ.le
  have hclass : ∀ l ∈ Λ, (l.map μ).sum ≤ (C * N + z) / τ := fun l hl => by
    have h1 : (⟪vecE Z, linkWeight q t α L τ l (vecE Z)⟫_ℂ).re ≤
        Real.exp (C * N + z) * ‖(vecE Z : OpSpace n q t α)‖ ^ 2 := by
      have h2 := hΛw l hl t α Y b hY
      rw [← hZ, ← hN] at h2
      refine h2.trans ?_
      rw [hnorm]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le)
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 := sum_links_le hL hτ hP (hΛ.disjoint l hl) h1
    simp only [hμe] at h2
    rw [List.sum_map_mul_right, hnorm] at h2
    exact le_of_mul_le_mul_right h2 hZ0
  have hsum : ∑ e ∈ Λ.flatten.toFinset, μ e ≤ m * ((C * N + z) / τ) :=
    (sum_toFinset_le hμ0 _).trans (sum_flatten_le hcl hΛm hclass)
  -- the walk
  obtain ⟨V, hV⟩ : ∃ V, V = P.toFinset.filter fun A => A ≠ ∅ := ⟨_, rfl⟩
  have hmem : ∀ A, A ∈ V ↔ A ∈ P ∧ A.Nonempty := fun A => by
    rw [hV, Finset.mem_filter, List.mem_toFinset, Finset.nonempty_iff_ne_empty]
  have hVN : (V.card : ℝ) = N := by rw [hV, hP.card_blocks, hN]
  have hVpos : 1 ≤ V.card := by
    rw [hV, hP.card_blocks]
    exact hP.one_le_nBlocks hn
  obtain ⟨cost, hcost⟩ : ∃ cost : Edge n → ℝ, cost = fun e => edgeConst q * μ e + (stepConst q + Real.log L) :=
    ⟨_, rfl⟩
  have hcost0 : ∀ e, 0 ≤ cost e := fun e => by
    rw [hcost]
    exact add_nonneg (mul_nonneg (edgeConst_nonneg q) (hμ0 e)) (add_nonneg (stepConst_nonneg q) (Real.log_nonneg hL))
  have hconn : ∀ A ∈ V, ∀ B ∈ V,
      Relation.ReflTransGen (fun A B => B ∈ V ∧ ∃ e ∈ Λ.flatten.toFinset, Joins P e A B) A B := fun A hA B hB => by
    refine Relation.ReflTransGen.mono ?_ _ _
      (hΛ.connected A ((hmem A).1 hA).1 B ((hmem B).1 hB).1 ((hmem A).1 hA).2 ((hmem B).1 hB).2)
    rintro A' B' ⟨hA', hB', c, hc, l, hl, h1⟩
    refine ⟨(hmem B').2 ⟨hB', h1.elim (fun h => ⟨_, h.2⟩) fun h => ⟨_, h.2⟩⟩, l, ?_, hA', hB', h1⟩
    exact List.mem_toFinset.2 (List.mem_flatten.2 ⟨c, hc, hl⟩)
  obtain ⟨S, a, k, s, F, hSV, hS, hFE, T, -, hk, hF, hs⟩ := exists_tour (cost := cost) (fun e A B h => h.symm)
    (fun e A B A' B' h h' => h.unique hP h') hconn (Finset.card_pos.1 hVpos) hVpos le_rfl
  have hSV' : S = V := Finset.eq_of_subset_of_card_le hSV hS.ge
  obtain ⟨B, c, -, hB, hBS, hc, hcs, hstep⟩ := T.exists_functions (by
    rintro A c B ⟨e, -, -, rfl⟩
    exact hcost0 e)
  rw [hSV'] at hB hBS
  have hsF : ∑ e ∈ F, cost e ≤ edgeConst q * (∑ e ∈ Λ.flatten.toFinset, μ e) + N * (stepConst q + Real.log L) := by
    have h1 : ∑ e ∈ F, cost e = edgeConst q * (∑ e ∈ F, μ e) + F.card * (stepConst q + Real.log L) := by
      rw [hcost, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : (F.card : ℝ) ≤ N := by
      rw [← hVN]
      exact_mod_cast (Nat.le_succ _).trans hF
    rw [h1]
    exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hFE fun e _ _ => hμ0 e)
      (edgeConst_nonneg q)) (mul_le_mul_of_nonneg_right h2 (add_nonneg (stepConst_nonneg q) (Real.log_nonneg hL)))
  refine ⟨k, B, c, ?_, fun i hi => (hmem _).1 (hB i hi), fun A hA hA0 => hBS A ((hmem A).2 ⟨hA, hA0⟩), hc, ?_, ?_⟩
  · -- the number of steps
    have h1 : (k : ℝ) ≤ 2 * N := by
      rw [← hVN]
      exact_mod_cast (Nat.le_add_right k 2).trans hk
    have h2 : 2 * (z + N) ≤ walkConst q L τ C m * (z + N) :=
      mul_le_mul_of_nonneg_right (two_le_walkConst hq m hL hτ hC) (add_nonneg hz hN0)
    linarith only [h1, h2, hz]
  · -- the sum of the costs
    rw [hcs, hs]
    exact (mul_le_mul_of_nonneg_left hsF zero_le_two).trans (walk_cost_le hq hL hτ hC hz hN0 hsum)
  · -- the parts of the walk
    intro i j hij hj
    rw [← hnorm]
    refine mean_walk_le hL (fun i hi => hfix _ ((hmem _).1 (hB i hi)).1) (fun i hi U hU => ?_) hij hj
    obtain ⟨e, -, ⟨-, hB', he⟩, hce⟩ := hstep i hi
    have h1 : c i - Real.log L = edgeConst q * μ e + stepConst q := by
      rw [hce, hcost]
      ring
    have h2 := hμe e
    rw [h1, add_mul, mul_assoc, hnorm, ← h2, ← hnorm, ← add_assoc]
    rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact mean_step_le hq hL hb (hU hx) hy (hfix _ hB')
    · rw [Finset.pair_comm]
      exact mean_step_le hq hL hb (hU hx) hy (hfix _ hB')

end StrongKDesign

end

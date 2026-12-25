import Misc.Designs.BlockEquilibration.WallCost.Moment
import Misc.Designs.BlockEquilibration.WallCost.Union
import Misc.Designs.BlockEquilibration.WallCost.Layers
import Misc.Designs.BlockEquilibration.WallCost.Hypercube
import Designs.TwoCopies.ConnectedBlocks.Equilibration

/-!
# Burn-in, then walls (Corollary 5.1, Corollary 5.4) and Proposition 7

Proofs of the statements of `Misc/Designs/BlockEquilibration/WallCostStatement.lean` for sections 6 and 8 of
`note/wall_cost.md`:

* `burnIn` (`BurnIn`, Corollary 5.1): `advValue (L W)` is `advValue` of `L` against the terminal function
  `advValue W`, which `wallUnionCount` bounds by `(2^{|p|-1} - 1) θ^{m*(W)}`; then `windowMoment` with `a = 1`.
* `burnInSimple` (`BurnInSimple`): `e^x - 1 ≤ (e - 1) x` on `[0, 1]` and `(1 + y)^m ≤ exp (m y)`.
* `burnInRatio_of` (`BurnInRatio`, theorem form of Corollary 5.1), from `MstarReverse`: `ratio_of_Fval`, with the
  orientations of `S^rev` bounded by `fixLeAdv` and `burnIn`; the arrangement `S = V U` is reduced to `S = U V`
  for `S^rev` by detailed balance of `P_S` against `P_{S^rev}`.
* `brickworkRatio_of`, `hypercubeRatio_of` (Corollary 5.4), from `MstarReverse`, `brickworkMstar` and
  `hypercubeMstar`; the burn-in part is `K` consecutive connected blocks (periods resp. sweeps).
* `wallLowerDelta_of` (`WallLowerDelta`, Proposition 7), from `MstarReverse` and `wallLowerFixPos`.
-/

open Finset
open scoped Matrix

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## Corollary 5.1 -/

private theorem bi_theta_nonneg {q : ℝ} (hq : 1 < q) : 0 ≤ theta q := by
  unfold theta
  have : 0 < q := by linarith
  positivity

private theorem bi_theta_le_one {q : ℝ} (hq : 1 < q) : theta q ≤ 1 := by
  unfold theta
  have h : 0 < (q + 1) ^ 2 := by positivity
  rw [div_le_one h]
  nlinarith [sq_nonneg (q - 1)]

/-- `advValue` commutes with `x ↦ c x + d` for `c ≥ 0`. -/
private theorem bi_adv_affine {th : ℝ} {c d : ℝ} (hc : 0 ≤ c) (f : Setoid (Fin n) → ℝ) (W : List (Gate n))
    (t : Setoid (Fin n)) :
    advValue th (fun s => c * f s + d) W t = c * advValue th f W t + d := by
  have hm : Monotone (fun x : ℝ => c * x + d) := fun x y h => by
    simp only
    linarith [mul_le_mul_of_nonneg_left h hc]
  induction W generalizing t with
  | nil => rfl
  | cons e W ih =>
    by_cases hr : t e.fst e.snd
    · simp only [advValue, hr, ite_true]
      exact ih t
    · simp only [advValue, hr, ite_false, ih]
      generalize advValue th f W (t ⊔ joinPair e.fst e.snd) = a
      generalize advValue th f W (moveTo t e.fst e.snd) = b
      generalize advValue th f W (moveTo t e.snd e.fst) = b'
      have e1 : max (c * b + d) (c * b' + d) = c * max b b' + d := (hm.map_max).symm
      have e2 : (1 - th) * (c * a + d) + th * (c * max b b' + d) = c * ((1 - th) * a + th * max b b') + d := by
        ring
      rw [e1, e2]
      exact (hm.map_max).symm

/-- **Corollary 5.1**. -/
theorem burnIn : BurnIn := by
  intro n q L W K hn hq hK hL
  have h0 := bi_theta_nonneg hq
  have h1 := bi_theta_le_one hq
  set ε := epow (theta q) (mstar W) with hε
  have hε0 : 0 ≤ ε := epow_nonneg h0 _
  rw [advValue_append]
  have step1 : advValue (theta q) (advValue (theta q) excess W) L ⊥ ≤
      advValue (theta q) (fun t => ε * (1 + 1 : ℝ) ^ (nParts t - 1) + (-ε)) L ⊥ := by
    refine advValue_mono h0 h1 (fun t => ?_) L ⊥
    have := wallUnionCount n q W t (by omega) hq
    simp only [one_add_one_eq_two]
    linarith
  refine step1.trans ?_
  rw [bi_adv_affine hε0]
  have hw := windowMoment n q 1 L K hn hq zero_le_one hK hL
  simp only [one_mul] at hw
  simp only [one_add_one_eq_two] at hw ⊢
  nlinarith only [mul_le_mul_of_nonneg_left hw hε0]

private theorem bi_exp_sub_one_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x - 1 ≤ (Real.exp 1 - 1) * x := by
  have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (show 0 ≤ 1 - x by linarith) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at this
  nlinarith only [this]

/-- **Corollary 5.1**, simplified. -/
theorem burnInSimple : BurnInSimple := by
  intro n q L W K hn hq hK hL hx
  have h0 := bi_theta_nonneg hq
  have hb := burnIn n q L W K hn hq hK hL
  have hε0 : 0 ≤ epow (theta q) (mstar W) := epow_nonneg h0 _
  refine hb.trans ?_
  have hy : 0 ≤ theta q ^ K := pow_nonneg h0 K
  have hn' : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpow : (1 + theta q ^ K) ^ (n - 2) ≤ Real.exp (((n : ℝ) - 2) * theta q ^ K) := by
    have e1 : 1 + theta q ^ K ≤ Real.exp (theta q ^ K) := by linarith [Real.add_one_le_exp (theta q ^ K)]
    calc (1 + theta q ^ K) ^ (n - 2) ≤ Real.exp (theta q ^ K) ^ (n - 2) := pow_le_pow_left₀ (by linarith) e1 _
      _ = Real.exp (((n : ℝ) - 2) * theta q ^ K) := by
        rw [← Real.exp_nat_mul]
        congr 1
        rw [Nat.cast_sub hn]
        norm_num
  have hxe := bi_exp_sub_one_le (mul_nonneg hn' hy) hx
  have : (1 + theta q ^ K) ^ (n - 2) - 1 ≤ (Real.exp 1 - 1) * ((n : ℝ) - 2) * theta q ^ K := by
    linarith only [hpow, hxe]
  exact mul_le_mul_of_nonneg_right this hε0

/-! ## Proposition 7 -/

/-- **Proposition 7**, `δ(S) ≥ θ^{m*(S)}`, from `m*(S^rev) = m*(S)`. -/
theorem wallLowerDelta_of (hR : MstarReverse) : WallLowerDelta := by
  intro n q S hn hq
  obtain ⟨A, hA⟩ := exists_mstar_eq S.reverse
  have hs : Saturated (⊥ : Setoid (Fin n)) A := by
    intro x y h
    have : x = y := h
    rw [this]
  obtain ⟨D, hD, h⟩ := wallLowerFixPos n q S.reverse A ⊥ (by omega) hq hs
  refine ⟨D, hD, ?_⟩
  rw [← hR n S hn, ← hA]
  exact h

/-! ## Reversal of windows -/

private theorem bi_window_reverse {V : List (Gate n)} {a b : ℕ} (h : IsWindow V a b) :
    IsWindow V.reverse (V.length - 1 - b) (V.length - 1 - a) := by
  obtain ⟨hab, hb, hc⟩ := h
  refine ⟨by omega, by rw [List.length_reverse]; omega, ?_⟩
  have h1 : V.length - 1 - a + 1 - (V.length - 1 - b) = b + 1 - a := by omega
  have h2 : V.length - (V.length - 1 - b) = b + 1 := by omega
  have h3 : (V.take (b + 1)).length = b + 1 := by rw [List.length_take]; omega
  have e : (V.reverse.drop (V.length - 1 - b)).take (V.length - 1 - a + 1 - (V.length - 1 - b)) =
      ((V.drop a).take (b + 1 - a)).reverse := by
    rw [h1, List.drop_reverse, h2, List.take_reverse, h3, ← List.drop_take]
    congr 3
    omega
  rw [e]
  have : gateGraph ((V.drop a).take (b + 1 - a)).reverse = gateGraph ((V.drop a).take (b + 1 - a)) := by
    unfold gateGraph
    simp
  rw [this]
  exact hc

private theorem bi_windows_reverse {V : List (Gate n)} {K : ℕ} (h : HasDisjointWindows V K) :
    HasDisjointWindows V.reverse K := by
  obtain ⟨w, hw, hd⟩ := h
  refine ⟨fun k => (V.length - 1 - (w k).2, V.length - 1 - (w k).1), fun k => bi_window_reverse (hw k), ?_⟩
  intro k l hkl
  have hk := hw k
  have hl := hw l
  have hdkl := Finset.disjoint_left.mp (hd k l hkl)
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_Icc] at hx hx' hdkl
  obtain ⟨hk1, hk2, -⟩ := hk
  obtain ⟨hl1, hl2, -⟩ := hl
  exact hdkl (a := V.length - 1 - x) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-! ## Detailed balance -/

private theorem bi_gate_db {q : ℝ} (hq : 1 < q) (e : Gate n) :
    Matrix.diagonal (piWeight q) * gateKernel q e = (gateKernel q e)ᵀ * Matrix.diagonal (piWeight q) := by
  ext x y
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  by_cases hyx : y = x
  · subst hyx
    ring
  · have hxy : x ≠ y := fun h => hyx h.symm
    have hx := piWeight_pos hq x
    have hy := piWeight_pos hq y
    have hxe := piWeight_pos hq (e.flip x)
    have hye := piWeight_pos hq (e.flip y)
    by_cases h : y = e.flip x
    · subst h
      simp only [gateKernel, hyx, hxy, ite_false, zero_add, flip_flip, ite_true]
      field_simp
      ring
    · have h' : ¬ x = e.flip y := fun h' => h (by rw [h', flip_flip])
      simp [gateKernel, hyx, hxy, h, h']

private theorem bi_sched_db {q : ℝ} (hq : 1 < q) (S : List (Gate n)) :
    Matrix.diagonal (piWeight q) * schedKernel q S =
      (schedKernel q S.reverse)ᵀ * Matrix.diagonal (piWeight q) := by
  induction S with
  | nil => simp [schedKernel]
  | cons e S ih =>
    have h1 : schedKernel q (e :: S) = gateKernel q e * schedKernel q S := by simp [schedKernel]
    have h2 : schedKernel q (e :: S).reverse = schedKernel q S.reverse * gateKernel q e := by
      simp [schedKernel]
    rw [h1, h2, ← Matrix.mul_assoc, bi_gate_db hq, Matrix.mul_assoc, ih, Matrix.transpose_mul,
      Matrix.mul_assoc]

private theorem bi_ratio_swap {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (σ τ : Config n)
    (hστ : parity σ = parity τ) :
    schedKernel q S σ τ / sectorWeight q τ = schedKernel q S.reverse τ σ / sectorWeight q σ := by
  have hdb := congrFun (congrFun (bi_sched_db hq S) σ) τ
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply] at hdb
  have hσ := piWeight_pos hq σ
  have hτ := piWeight_pos hq τ
  have hZ : 0 < ∑ y : Config n with parity y = parity τ, piWeight q y :=
    Finset.sum_pos (fun y _ => piWeight_pos hq y) ⟨τ, by simp⟩
  unfold sectorWeight
  rw [hστ]
  field_simp
  linarith only [hdb]

/-! ## Corollary 5.1, theorem form -/

private theorem bi_core {q : ℝ} (hn : 2 ≤ n) (hq : 1 < q) {S U V : List (Gate n)} {K : ℕ} (hK : 1 ≤ K)
    (hS : S = U ++ V) (hV : HasDisjointWindows V.reverse K)
    (hδ : ((1 + theta q ^ K) ^ (n - 2) - 1) * epow (theta q) (mstar U.reverse) < 1)
    (σ τ : Config n) (hστ : parity σ = parity τ) :
    1 - ((1 + theta q ^ K) ^ (n - 2) - 1) * epow (theta q) (mstar U.reverse) ≤
        schedKernel q S σ τ / sectorWeight q τ ∧
      schedKernel q S σ τ / sectorWeight q τ ≤
        1 / (1 - ((1 + theta q ^ K) ^ (n - 2) - 1) * epow (theta q) (mstar U.reverse)) := by
  refine ratio_of_Fval hn hq hδ (fun D hD => ?_) σ τ hστ
  rw [← fixValue_eq_Fval]
  refine (fixLeAdv n q S.reverse D ⊥ hq hD).trans ?_
  rw [hS, List.reverse_append]
  exact burnIn n q V.reverse U.reverse K hn hq hK hV

/-- **Corollary 5.1**, theorem form. -/
theorem burnInRatio_of (hR : MstarReverse) : BurnInRatio := by
  intro n q S U V K hn hq hK hS hV hδ σ τ hστ
  rcases hS with hS | hS
  · have hU := hR n U hn
    unfold deltaWall at hδ ⊢
    rw [← hU] at hδ ⊢
    exact bi_core hn hq hK hS (bi_windows_reverse hV) hδ σ τ hστ
  · unfold deltaWall at hδ ⊢
    have hS' : S.reverse = U.reverse ++ V.reverse := by rw [hS, List.reverse_append]
    have hc := bi_core (S := S.reverse) (U := U.reverse) (V := V.reverse) hn hq hK hS'
      (by rw [List.reverse_reverse]; exact hV) (by rwa [List.reverse_reverse]) τ σ hστ.symm
    rw [List.reverse_reverse] at hc
    rw [bi_ratio_swap hq S σ τ hστ]
    exact hc

/-! ## Consecutive connected blocks -/

private theorem bi_ne_nil_of_connected (hn : 2 ≤ n) {B : List (Gate n)} (hB : (gateGraph B).Connected) :
    B ≠ [] := by
  rintro rfl
  have key : ∀ x y : Fin n, (gateGraph ([] : List (Gate n))).Reachable x y → x = y := by
    rintro x y ⟨w⟩
    cases w with
    | nil => rfl
    | cons h _ => simp [gateGraph] at h
  have := key ⟨0, by omega⟩ ⟨1, by omega⟩ (hB.preconnected _ _)
  simp [Fin.ext_iff] at this

private theorem bi_windows_cons {B R : List (Gate n)} {j : ℕ} (hB : (gateGraph B).Connected) (hne : B ≠ [])
    (hR : HasDisjointWindows R j) : HasDisjointWindows (B ++ R) (j + 1) := by
  obtain ⟨w, hw, hd⟩ := hR
  have hm : 1 ≤ B.length := List.length_pos_of_ne_nil hne
  let w' : Fin (j + 1) → ℕ × ℕ := fun k =>
    Fin.cases (0, B.length - 1) (fun k => (B.length + (w k).1, B.length + (w k).2)) k
  refine ⟨w', ?_, ?_⟩
  · intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · refine ⟨by simp [w'], by simp [w']; omega, ?_⟩
      have : ((B ++ R).drop 0).take (B.length - 1 + 1 - 0) = B := by
        rw [show B.length - 1 + 1 - 0 = B.length by omega, List.drop_zero]
        exact List.take_left
      show (gateGraph (((B ++ R).drop 0).take (B.length - 1 + 1 - 0))).Connected
      rw [this]
      exact hB
    · obtain ⟨h1, h2, h3⟩ := hw k
      refine ⟨by simp [w']; omega, by simp [w']; omega, ?_⟩
      have : ((B ++ R).drop (B.length + (w k).1)).take (B.length + (w k).2 + 1 - (B.length + (w k).1)) =
          (R.drop (w k).1).take ((w k).2 + 1 - (w k).1) := by
        rw [List.drop_length_add_append, show B.length + (w k).2 + 1 - (B.length + (w k).1) =
          (w k).2 + 1 - (w k).1 by omega]
      show (gateGraph (((B ++ R).drop (B.length + (w k).1)).take
        (B.length + (w k).2 + 1 - (B.length + (w k).1)))).Connected
      rw [this]
      exact h3
  · intro k l hkl
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Icc] at hx hx'
    revert hx hx' hkl
    refine Fin.cases ?_ (fun k => ?_) k <;> refine Fin.cases ?_ (fun l => ?_) l
    · intro h; exact absurd rfl h
    · intro _ hx hx'
      simp only [w', Fin.cases_zero, Fin.cases_succ] at hx hx'
      omega
    · intro _ hx hx'
      simp only [w', Fin.cases_zero, Fin.cases_succ] at hx hx'
      omega
    · intro hkl hx hx'
      simp only [w', Fin.cases_succ] at hx hx'
      have hkl' : k ≠ l := fun h => hkl (by rw [h])
      have h5 := Finset.disjoint_left.mp (hd k l hkl')
        (show x - B.length ∈ Finset.Icc (w k).1 (w k).2 by rw [Finset.mem_Icc]; omega)
      exact h5 (by rw [Finset.mem_Icc]; omega)

private theorem bi_windows_replicate (hn : 2 ≤ n) {B : List (Gate n)} (hB : (gateGraph B).Connected) (K : ℕ) :
    HasDisjointWindows (List.replicate K B).flatten K := by
  induction K with
  | zero => exact ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  | succ K ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact bi_windows_cons hB (bi_ne_nil_of_connected hn hB) ih

/-! ## Brickwork -/

private theorem bi_brickLayer_add_two (l : ℕ) : brickLayer n (l + 2) = brickLayer n l := by
  unfold brickLayer
  simp only [Nat.add_mod_right]

private theorem bi_brickwork_add_two (L : ℕ) :
    brickwork n (L + 2) = (brickLayer n 0 ++ brickLayer n 1) ++ brickwork n L := by
  simp only [brickwork, List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map,
    Function.comp_def, bi_brickLayer_add_two, List.append_assoc]

private theorem bi_brick_split (K M : ℕ) :
    brickwork n (2 * (K + M)) = (List.replicate K (brickLayer n 0 ++ brickLayer n 1)).flatten ++
      brickwork n (2 * M) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1 + M) = 2 * (K + M) + 2 by ring, bi_brickwork_add_two, ih, List.replicate_succ,
      List.flatten_cons]
    simp only [List.append_assoc]

private theorem bi_exists_mem_brickLayer {par i : ℕ} (hi : i + 1 < n) (hp : i % 2 = par % 2) :
    ∃ e ∈ brickLayer n par, e.fst.val = i ∧ e.snd.val = i + 1 := by
  refine ⟨⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, fun hc => by simpa using congrArg Fin.val hc⟩, ?_, rfl, rfl⟩
  unfold brickLayer
  rw [List.mem_filterMap]
  refine ⟨⟨i, by omega⟩, List.mem_finRange _, ?_⟩
  simp [hp, hi]

private theorem bi_brick_connected (hn : 3 ≤ n) (a : ℕ) :
    (gateGraph (brickLayer n a ++ brickLayer n (a + 1))).Connected := by
  have hadj : ∀ i : ℕ, ∀ h : i + 1 < n,
      (gateGraph (brickLayer n a ++ brickLayer n (a + 1))).Adj ⟨i, by omega⟩ ⟨i + 1, h⟩ := by
    intro i h
    simp only [gateGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [Fin.ext_iff]⟩
    obtain ⟨e, he, h1, h2⟩ : ∃ e ∈ brickLayer n a ++ brickLayer n (a + 1), e.fst.val = i ∧ e.snd.val = i + 1 := by
      by_cases hp : i % 2 = a % 2
      · obtain ⟨e, he, h⟩ := bi_exists_mem_brickLayer (par := a) h hp
        exact ⟨e, List.mem_append_left _ he, h⟩
      · obtain ⟨e, he, h⟩ := bi_exists_mem_brickLayer (par := a + 1) h (by omega)
        exact ⟨e, List.mem_append_right _ he, h⟩
    refine ⟨e, he, ?_⟩
    have : e.fst = ⟨i, by omega⟩ := Fin.ext h1
    have h' : e.snd = ⟨i + 1, h⟩ := Fin.ext h2
    rw [this, h']
  have hreach : ∀ i : ℕ, ∀ h : i < n,
      (gateGraph (brickLayer n a ++ brickLayer n (a + 1))).Reachable ⟨0, by omega⟩ ⟨i, h⟩ := by
    intro i
    induction i with
    | zero => intro h; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro h
      exact (ih (by omega)).trans (hadj i h).reachable
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro x y
  exact ((hreach x.val x.isLt).symm).trans (hreach y.val y.isLt)

/-- **Corollary 5.4(a)**. -/
theorem brickworkRatio_of (hR : MstarReverse) : BrickworkRatio := by
  intro n q P K hn hq hK hKP hδ σ τ hστ
  have hn3 : 3 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hS : brickwork n (2 * P) = (List.replicate K (brickLayer n 0 ++ brickLayer n 1)).flatten ++
      brickwork n (2 * (P - K)) := by
    rw [← bi_brick_split]
    congr 2
    omega
  have hV := bi_windows_replicate hn2 (bi_brick_connected hn3 0) K
  have hdw : deltaWall n q K (brickwork n (2 * (P - K))) =
      ((1 + theta q ^ K) ^ (n - 2) - 1) * theta q ^ (2 * (P - K) - 1) := by
    unfold deltaWall
    rw [brickworkMstar n (2 * (P - K)) hn3, epow_coe]
  have := burnInRatio_of hR n q (brickwork n (2 * P)) (brickwork n (2 * (P - K)))
    (List.replicate K (brickLayer n 0 ++ brickLayer n 1)).flatten K hn2 hq hK (Or.inr hS) hV
    (by rw [hdw]; exact hδ) σ τ hστ
  rwa [hdw] at this


/-! ## Hypercube -/

section Hypercube

variable {d : ℕ}

private theorem bi_hcSched_add (k₀ : ℕ) (up : Bool) {L : ℕ} (hdL : d ∣ L) (M : ℕ) :
    hcSched d k₀ up (L + M) = hcSched d k₀ up L ++ hcSched d k₀ up M := by
  obtain ⟨c, rfl⟩ := hdL
  unfold hcSched
  rw [List.range_add, List.map_append, List.flatten_append, List.map_map]
  congr 2
  apply List.map_congr_left
  intro m _
  simp only [Function.comp]
  congr 1
  split_ifs
  · rw [show k₀ + (d * c + m) = (k₀ + m) + d * c by ring, Nat.add_mul_mod_self_left]
  · rw [show k₀ + (d - 1) * (d * c + m) = (k₀ + (d - 1) * m) + d * ((d - 1) * c) by ring,
      Nat.add_mul_mod_self_left]

private theorem bi_hcSched_sweeps (k₀ : ℕ) (up : Bool) (K : ℕ) :
    hcSched d k₀ up (d * K) = (List.replicate K (hcSched d k₀ up d)).flatten := by
  induction K with
  | zero => simp [hcSched]
  | succ K ih =>
    rw [show d * (K + 1) = d + d * K by ring, bi_hcSched_add k₀ up (dvd_refl d), ih, List.replicate_succ,
      List.flatten_cons]

private theorem bi_dir_surj (hd : 0 < d) (k₀ : ℕ) (up : Bool) {k : ℕ} (hk : k < d) :
    ∃ l, l < d ∧ (if up then (k₀ + l) % d else (k₀ + (d - 1) * l) % d) = k := by
  have hkk : k % d = k := Nat.mod_eq_of_lt hk
  cases up
  · refine ⟨(k₀ + d - k) % d, Nat.mod_lt _ hd, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    refine Eq.trans ((ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_) hkk
    push_cast [ZMod.natCast_mod, Nat.cast_sub (show k ≤ k₀ + d by omega), Nat.cast_sub (show 1 ≤ d by omega),
      ZMod.natCast_self]
    ring
  · refine ⟨(d - k₀ % d + k) % d, Nat.mod_lt _ hd, ?_⟩
    simp only [ite_true]
    refine Eq.trans ((ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_) hkk
    have : k₀ % d ≤ d := (Nat.mod_lt _ hd).le
    push_cast [ZMod.natCast_mod, Nat.cast_sub this, ZMod.natCast_self]
    ring

private theorem bi_hc_mem {k : ℕ} (hk : k < d) (a b : Fin (2 ^ d)) (hab : a ≠ b)
    (h1 : a.val.testBit k = false) (h2 : b.val = a.val ^^^ 2 ^ k) :
    (⟨a, b, hab⟩ : Gate (2 ^ d)) ∈ hcLayer d k := by
  unfold hcLayer
  simp only [hk, ↓reduceDIte, List.mem_filterMap]
  refine ⟨a, List.mem_finRange _, ?_⟩
  simp only [h1, ↓reduceIte]
  have : b = ⟨a.val ^^^ 2 ^ k, Nat.xor_lt_two_pow a.isLt (Nat.pow_lt_pow_right (by norm_num) hk)⟩ :=
    Fin.ext h2
  subst this
  rfl

private theorem bi_testBit_xor_pow (x k : ℕ) : (x ^^^ 2 ^ k).testBit k = !x.testBit k := by
  simp [Nat.testBit_xor]

private theorem bi_hc_reach {B : List (Gate (2 ^ d))} {k : ℕ} (hk : k < d)
    (hsub : ∀ e ∈ hcLayer d k, e ∈ B) (x : Fin (2 ^ d)) :
    (gateGraph B).Reachable x
      ⟨x.val ^^^ 2 ^ k, Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by norm_num) hk)⟩ := by
  have hne : ∀ y : Fin (2 ^ d), y ≠ ⟨y.val ^^^ 2 ^ k,
      Nat.xor_lt_two_pow y.isLt (Nat.pow_lt_pow_right (by norm_num) hk)⟩ := by
    intro y h
    have := congrArg (fun z : Fin (2 ^ d) => z.val.testBit k) h
    simp only [bi_testBit_xor_pow] at this
    cases hb : y.val.testBit k <;> simp [hb] at this
  have hadj : ∀ (a b : Fin (2 ^ d)) (hab : a ≠ b), a.val.testBit k = false → b.val = a.val ^^^ 2 ^ k →
      (gateGraph B).Adj a b := by
    intro a b hab h1 h2
    simp only [gateGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    exact ⟨⟨⟨a, b, hab⟩, hsub _ (bi_hc_mem hk a b hab h1 h2), rfl⟩, hab⟩
  by_cases hb : x.val.testBit k = false
  · exact (hadj x _ (hne x) hb rfl).reachable
  · have hb' : x.val.testBit k = true := by simpa using hb
    set x' : Fin (2 ^ d) := ⟨x.val ^^^ 2 ^ k, Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by norm_num) hk)⟩
      with hx'
    have h1 : x'.val.testBit k = false := by
      simp only [hx', bi_testBit_xor_pow, hb']
      rfl
    have h2 : x.val = x'.val ^^^ 2 ^ k := by
      simp only [hx', Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    exact (hadj x' x (fun h => hne x (h.symm)) h1 h2).reachable.symm

private theorem bi_hc_connected {B : List (Gate (2 ^ d))}
    (hsub : ∀ k, k < d → ∀ e ∈ hcLayer d k, e ∈ B) : (gateGraph B).Connected := by
  have hz : 0 < 2 ^ d := by positivity
  have key : ∀ m : ℕ, ∀ x : Fin (2 ^ d), x.val = m → (gateGraph B).Reachable ⟨0, hz⟩ x := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx
      by_cases h0 : x.val = 0
      · have : x = ⟨0, hz⟩ := Fin.ext h0
        rw [this]
      · obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h0
        have hjd : j < d := by
          by_contra h
          have : x.val < 2 ^ j := lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (by norm_num) (not_lt.1 h))
          rw [Nat.testBit_eq_false_of_lt this] at hj
          exact absurd hj (by simp)
        have hlt : (x.val ^^^ 2 ^ j) < x.val := by
          refine Nat.lt_of_testBit j ?_ hj ?_
          · simp [hj]
          · intro i hi
            simp [Nat.testBit_xor, show j ≠ i by omega]
        have hr := ih _ (by show x.val ^^^ 2 ^ j < m; rw [← hx]; exact hlt) ⟨x.val ^^^ 2 ^ j,
          Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by norm_num) hjd)⟩ rfl
        exact hr.trans (bi_hc_reach hjd (hsub j hjd) x).symm
  have : Nonempty (Fin (2 ^ d)) := ⟨⟨0, hz⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro x y
  exact ((key _ x rfl).symm).trans (key _ y rfl)

private theorem bi_sweep_connected (hd : 0 < d) (k₀ : ℕ) (up : Bool) :
    (gateGraph (hcSched d k₀ up d)).Connected := by
  refine bi_hc_connected fun k hk e he => ?_
  obtain ⟨l, hl, hlk⟩ := bi_dir_surj hd k₀ up hk
  unfold hcSched
  rw [List.mem_flatten]
  refine ⟨hcLayer d (if up then (k₀ + l) % d else (k₀ + (d - 1) * l) % d),
    List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩, ?_⟩
  rw [hlk]
  exact he

/-- **Corollary 5.4(b)**. -/
theorem hypercubeRatio_of (hR : MstarReverse) : HypercubeRatio := by
  intro d k₀ up N K q hd hq hK hdK hδ σ τ hστ
  have hd0 : 0 < d := by omega
  have hn2 : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h0 := bi_theta_nonneg hq
  have h1 := bi_theta_le_one hq
  have hS : hcSched d k₀ up N = (List.replicate K (hcSched d k₀ up d)).flatten ++
      hcSched d k₀ up (N - d * K) := by
    rw [← bi_hcSched_sweeps, ← bi_hcSched_add k₀ up (dvd_mul_right d K)]
    congr 1
    omega
  have hV := bi_windows_replicate hn2 (bi_sweep_connected hd0 k₀ up) K
  have hm := hypercubeMstar d k₀ up (N - d * K) hd
  have hpos : 0 ≤ (1 + theta q ^ K) ^ (2 ^ d - 2) - 1 := by
    have : 1 ≤ (1 + theta q ^ K) ^ (2 ^ d - 2) :=
      one_le_pow₀ (by linarith [pow_nonneg h0 K])
    linarith
  have hdw : deltaWall (2 ^ d) q K (hcSched d k₀ up (N - d * K)) ≤
      ((1 + theta q ^ K) ^ (2 ^ d - 2) - 1) * theta q ^ (2 * (N - d * K) + 2 - 2 * d) := by
    unfold deltaWall
    refine mul_le_mul_of_nonneg_left ?_ hpos
    have := epow_anti h0 h1 hm
    rwa [epow_coe] at this
  have hr := burnInRatio_of hR (2 ^ d) q (hcSched d k₀ up N) (hcSched d k₀ up (N - d * K))
    (List.replicate K (hcSched d k₀ up d)).flatten K hn2 hq hK (Or.inr hS) hV (lt_of_le_of_lt hdw hδ) σ τ hστ
  set δs := ((1 + theta q ^ K) ^ (2 ^ d - 2) - 1) * theta q ^ (2 * (N - d * K) + 2 - 2 * d) with hδs
  refine ⟨by linarith [hr.1], hr.2.trans ?_⟩
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

end Hypercube

end BlockEquilibration

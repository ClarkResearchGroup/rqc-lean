import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeWall
import Designs.TwoCopies.ConflictCounts.BlockCriterionProof
import Misc.Designs.Sharpenings.HubCircuit.Defs
import Misc.Designs.Sharpenings.LabelChain.GateLists
import Misc.Designs.Sharpenings.LabelChain.TotalVariation

/-!
# The chain of labels: the scrambler and the reduction

The chain `labelChain` on the sites `Fin n` is the chain of `BlockEquilibration` (`run_pairs`). So two results about
that chain apply. The advantage of two queries in the same direction is at most the distance of the kernel from the
projection to the two parity sectors. The layers of the hypercube cross every cut in every repetition, so `O(d)`
repetitions bring the kernel close to that projection.

## Main results

* `labelReduction : LabelReduction q hq`.
* `labelScrambler : LabelScrambler q hq`.
-/

open Finset Matrix

noncomputable section

namespace StrongDesign

namespace HubCircuit

namespace Label

variable {q n : ℕ}

theorem one_lt_cast (hq : 2 ≤ q) : (1 : ℝ) < q := by linarith only [two_le_cast hq]

/-! ## The same chain -/

theorem eta_eq (q : ℕ) : BlockEquilibration.eta (q : ℝ) = 2 * q * rh q ^ 2 := by
  unfold BlockEquilibration.eta
  rw [rh_sq, mul_one_div]

theorem rh_sq_mul_add (q : ℕ) : ((q : ℝ) ^ 2 + 1) * rh q ^ 2 = 1 := by
  have h0 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  rw [rh_sq]
  exact mul_one_div_cancel h0

theorem coin_true_true (q : ℕ) : BlockEquilibration.coin (q : ℝ) true true = ((q : ℝ) + 1) ^ 2 * rh q ^ 2 / 2 := by
  have s : BlockEquilibration.spin true = 1 := by simp [BlockEquilibration.spin]
  unfold BlockEquilibration.coin
  rw [s, eta_eq]
  linear_combination (-(1 / 2) : ℝ) * rh_sq_mul_add q

theorem coin_false_false (q : ℕ) :
    BlockEquilibration.coin (q : ℝ) false false = ((q : ℝ) - 1) ^ 2 * rh q ^ 2 / 2 := by
  have s : BlockEquilibration.spin false = -1 := by simp [BlockEquilibration.spin]
  unfold BlockEquilibration.coin
  rw [s, eta_eq]
  linear_combination (-(1 / 2) : ℝ) * rh_sq_mul_add q

theorem coin_true_false (q : ℕ) : BlockEquilibration.coin (q : ℝ) true false = 1 / 2 := by
  have s : BlockEquilibration.spin true = 1 := by simp [BlockEquilibration.spin]
  have s' : BlockEquilibration.spin false = -1 := by simp [BlockEquilibration.spin]
  unfold BlockEquilibration.coin
  rw [s, s']
  ring

theorem coin_false_true (q : ℕ) : BlockEquilibration.coin (q : ℝ) false true = 1 / 2 := by
  have s : BlockEquilibration.spin true = 1 := by simp [BlockEquilibration.spin]
  have s' : BlockEquilibration.spin false = -1 := by simp [BlockEquilibration.spin]
  unfold BlockEquilibration.coin
  rw [s, s']
  ring

/-- One gate keeps the two labels or flips both. -/
theorem sum_labelK (q : ℕ) (c d : Bool) (F : Bool → Bool → ℝ) :
    ∑ a, ∑ b, labelK (((q : ℝ) + 1) ^ 2 * rh q ^ 2 / 2) (((q : ℝ) - 1) ^ 2 * rh q ^ 2 / 2) c d a b * F a b =
      BlockEquilibration.coin (q : ℝ) c d * F c d + BlockEquilibration.coin (q : ℝ) (!c) (!d) * F (!c) (!d) := by
  cases c <;> cases d <;>
    simp only [Fintype.sum_bool, labelK, labelEven, labelOdd, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
      ite_false, coin_true_true, coin_false_false, coin_true_false, coin_false_true] <;>
    ring

theorem update_same (x : Fin n → Bool) (i j : Fin n) :
    Function.update (Function.update x i (x i)) j (x j) = x := by
  rw [Function.update_eq_self i x, Function.update_eq_self j x]

theorem update_flip (e : Edge n) (x : Fin n → Bool) :
    Function.update (Function.update x e.1.1 (!x e.1.1)) e.1.2 (!x e.1.2) = (toGate e).flip x := by
  funext k
  change _ = if k = e.1.1 ∨ k = e.1.2 then !x k else x k
  by_cases h2 : k = e.1.2
  · rw [ite_eq_left (Or.inr h2), h2, Function.update_self]
  · rw [Function.update_of_ne h2]
    by_cases h1 : k = e.1.1
    · rw [ite_eq_left (Or.inl h1), h1, Function.update_self]
    · rw [Function.update_of_ne h1, ite_eq_right (not_or.2 ⟨h1, h2⟩)]

theorem act_label (hq : 2 ≤ q) (e : Edge n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    act (labelChain q hq) e.1 f x = BlockEquilibration.coin (q : ℝ) (x e.1.1) (x e.1.2) * f x +
      BlockEquilibration.coin (q : ℝ) (!x e.1.1) (!x e.1.2) * f ((toGate e).flip x) := by
  have h : ∑ a, ∑ b,
        labelK (((q : ℝ) + 1) ^ 2 * rh q ^ 2 / 2) (((q : ℝ) - 1) ^ 2 * rh q ^ 2 / 2) (x e.1.1) (x e.1.2) a b *
          f (Function.update (Function.update x e.1.1 a) e.1.2 b) =
      BlockEquilibration.coin (q : ℝ) (x e.1.1) (x e.1.2) *
          f (Function.update (Function.update x e.1.1 (x e.1.1)) e.1.2 (x e.1.2)) +
        BlockEquilibration.coin (q : ℝ) (!x e.1.1) (!x e.1.2) *
          f (Function.update (Function.update x e.1.1 (!x e.1.1)) e.1.2 (!x e.1.2)) :=
    sum_labelK q (x e.1.1) (x e.1.2) fun a b => f (Function.update (Function.update x e.1.1 a) e.1.2 b)
  rw [update_same x e.1.1 e.1.2, update_flip e x] at h
  exact h

/-- The chain of labels on `Fin n` is the chain of `BlockEquilibration`. -/
theorem run_pairs (hq : 2 ≤ q) (S : List (Edge n)) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    run (labelChain q hq) (pairs S) f x = (BlockEquilibration.schedKernel (q : ℝ) (S.map toGate) *ᵥ f) x := by
  induction S generalizing x with
  | nil =>
    change f x = _
    rw [List.map_nil, BlockEquilibration.sched_nil_mulVec]
  | cons e S ih =>
    change act (labelChain q hq) e.1 (run (labelChain q hq) (pairs S) f) x = _
    have h : run (labelChain q hq) (pairs S) f = BlockEquilibration.schedKernel (q : ℝ) (S.map toGate) *ᵥ f := funext ih
    rw [h, List.map_cons, BlockEquilibration.sched_cons_mulVec]
    exact (act_label hq e _ x).trans (BlockEquilibration.gate_mulVec (one_lt_cast hq) (toGate e) _ x).symm

/-! ## The reduction -/

theorem labelKernel_fixed (q : ℕ) (S : List (Edge n)) :
    labelKernel q (RandomSchedule.fixed S) = BlockEquilibration.schedKernel (q : ℝ) (S.map toGate) := by
  ext a b
  rw [labelKernel_apply, RandomSchedule.mean_fixed]

theorem labelKernel_fixed_rev (q : ℕ) (S : List (Edge n)) :
    labelKernel q (RandomSchedule.fixed S).rev = BlockEquilibration.schedKernel (q : ℝ) (S.reverse.map toGate) := by
  ext a b
  rw [labelKernel_apply, RandomSchedule.mean_rev, RandomSchedule.mean_fixed]

/-- Mixing on the sets of given parity bounds the distance from the projection to these sectors. -/
theorem sector_of_mixes (hq : 2 ≤ q) (S : List (Edge n)) {δ : ℝ} (h : MixesParity (labelChain q hq) (pairs S) δ)
    (σ : BlockEquilibration.Config n) :
    ∑ τ, max (BlockEquilibration.sectorKernel (q : ℝ) σ τ -
      BlockEquilibration.schedKernel (q : ℝ) (S.map toGate) σ τ) 0 ≤ δ := by
  refine sum_pos_sector_sub_le_of_osc (one_lt_cast hq) (BlockEquilibration.schedKernel (q : ℝ) (S.map toGate))
    (BlockEquilibration.sched_stationary (one_lt_cast hq) (S.map toGate))
    (fun _ _ hp => BlockEquilibration.sched_parity (one_lt_cast hq) (S.map toGate) hp) ?_ σ
  intro f hf x y hxy
  rw [← run_pairs hq S f y, ← run_pairs hq S f x]
  exact (le_abs_self _).trans (h f hf y x hxy.symm)

/-! ## The scrambler -/

theorem mean_concat_replicate (B : List (Edge n)) (t : ℕ) (f : List (Edge n) → ℝ) :
    (RandomSchedule.concat (List.replicate t (RandomSchedule.fixed B))).mean f = f (List.replicate t B).flatten := by
  induction t generalizing f with
  | zero => exact RandomSchedule.mean_concat_nil f
  | succ t ih =>
    rw [List.replicate_succ, RandomSchedule.mean_concat_cons, RandomSchedule.mean_fixed, ih, List.replicate_succ,
      List.flatten_cons]

theorem minConf_eq_zero (B : List (Edge n)) (A : Finset (Fin n)) (h : ∀ e ∈ B, ¬ IsConflict A e) : minConf B A = 0 := by
  induction B with
  | nil => rfl
  | cons e B ih =>
    have h1 : ¬ IsConflict A e := h e List.mem_cons_self
    simp only [minConf, h1, ↓reduceIte]
    exact ih fun e' he' => h e' (List.mem_cons_of_mem _ he')

/-- Every cut is crossed by a gate of one repetition of the layers of the hypercube. -/
theorem exists_conflict_cube {d : ℕ} (A : Finset (Fin (2 ^ d))) (hA : A.Nonempty) (hA' : A ≠ Finset.univ) :
    ∃ e ∈ hcBlock d 1, IsConflict A e := by
  by_contra hno
  have h0 : minConf (hcBlock d 1) A = 0 := minConf_eq_zero _ _ fun e he hc => hno ⟨e, he, hc⟩
  have hnA : ¬ Absorbed A := fun h => h.elim hA.ne_empty hA'
  obtain ⟨h1, h2⟩ := not_absorbed_card hnA
  have h3 := hypercubeWall d 1 A
  have h4 := wallCost_le_minConf (hcBlock d 1) A
  rw [h0] at h4
  have h5 : 1 ≤ min A.card (2 ^ d - A.card) := le_min h1 (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact h2))
  exact Nat.not_succ_le_zero 0 (h5.trans (h3.trans h4))

theorem crossesCuts_cube (d : ℕ) : (RandomSchedule.fixed (hcBlock d 1)).CrossesCuts 1 := by
  intro A hA hA'
  refine le_of_eq ?_
  rw [RandomSchedule.mean_fixed, ite_eq_left (exists_conflict_cube A hA hA')]

/-- If the partition of the sites merges, then the starts of equal parity are forgotten. -/
theorem mixes_of_classPart (hq : 2 ≤ q) (hn : 2 ≤ n) (S : List (Edge n)) {u : ℝ} (h : classPart q S.reverse ≤ u) :
    MixesParity (labelChain q hq) (pairs S) (2 * u) := by
  have hq' := one_lt_cast hq
  obtain ⟨P, hP⟩ : ∃ P : Matrix (BlockEquilibration.Config n) (BlockEquilibration.Config n) ℝ,
      P = BlockEquilibration.schedKernel (q : ℝ) (S.map toGate) := ⟨_, rfl⟩
  have hD : ∀ σ, ∑ τ, max (BlockEquilibration.sectorKernel (q : ℝ) σ τ - P σ τ) 0 ≤ u := by
    intro σ
    rw [hP]
    refine (sum_pos_sector_sub_le hq' hn (S.map toGate) σ).trans ?_
    rw [← List.map_reverse, avgDir_Fval_eq_sameVal]
    exact h
  have key : ∀ f : (Fin n → Bool) → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) → ∀ σ,
      ∑ τ, BlockEquilibration.sectorKernel (q : ℝ) σ τ * f τ - ∑ τ, P σ τ * f τ ≤ u := by
    intro f hf σ
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun τ _ => ?_).trans (hD σ)
    have h1 : (BlockEquilibration.sectorKernel (q : ℝ) σ τ - P σ τ) * f τ ≤
        max (BlockEquilibration.sectorKernel (q : ℝ) σ τ - P σ τ) 0 * f τ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hf τ).1
    have h2 : max (BlockEquilibration.sectorKernel (q : ℝ) σ τ - P σ τ) 0 * f τ ≤
        max (BlockEquilibration.sectorKernel (q : ℝ) σ τ - P σ τ) 0 :=
      mul_le_of_le_one_right (le_max_right _ _) (hf τ).2
    rw [← sub_mul]
    exact h1.trans h2
  intro f hf x y hxy
  have two : ∀ σ, |∑ τ, P σ τ * f τ - ∑ τ, BlockEquilibration.sectorKernel (q : ℝ) σ τ * f τ| ≤ u := by
    intro σ
    have k1 := key f hf σ
    have k2 : ∑ τ, BlockEquilibration.sectorKernel (q : ℝ) σ τ * (1 - f τ) - ∑ τ, P σ τ * (1 - f τ) ≤ u :=
      key (fun z => 1 - f z) (fun z => ⟨sub_nonneg.2 (hf z).2, sub_le_self 1 (hf z).1⟩) σ
    have a : ∀ K : (Fin n → Bool) → ℝ, ∑ τ, K τ = 1 → ∑ τ, K τ * (1 - f τ) = 1 - ∑ τ, K τ * f τ := by
      intro K hK
      have a1 : ∑ τ, K τ * (1 - f τ) = ∑ τ, K τ - ∑ τ, K τ * f τ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun τ _ => by ring
      rw [a1, hK]
    have b1 : ∑ τ, P σ τ = 1 := by
      rw [hP]
      exact sum_schedKernel hq' (S.map toGate) σ
    have b2 : ∑ τ, P σ τ * (1 - f τ) = 1 - ∑ τ, P σ τ * f τ := a (fun τ => P σ τ) b1
    have b3 : ∑ τ, BlockEquilibration.sectorKernel (q : ℝ) σ τ * (1 - f τ) =
        1 - ∑ τ, BlockEquilibration.sectorKernel (q : ℝ) σ τ * f τ :=
      a (fun τ => BlockEquilibration.sectorKernel (q : ℝ) σ τ) (sum_sectorKernel hq' σ)
    rw [b2, b3] at k2
    exact abs_le.2 ⟨by linarith only [k1], by linarith only [k2]⟩
  have hs : ∀ τ, BlockEquilibration.sectorKernel (q : ℝ) x τ = BlockEquilibration.sectorKernel (q : ℝ) y τ := by
    intro τ
    have hxy' : BlockEquilibration.parity x = BlockEquilibration.parity y := hxy
    unfold BlockEquilibration.sectorKernel
    rw [hxy']
  have hsum : ∑ τ, BlockEquilibration.sectorKernel (q : ℝ) x τ * f τ =
      ∑ τ, BlockEquilibration.sectorKernel (q : ℝ) y τ * f τ := Finset.sum_congr rfl fun τ _ => by rw [hs τ]
  have hrun : ∀ σ, run (labelChain q hq) (pairs S) f σ = ∑ τ, P σ τ * f τ := by
    intro σ
    have h1 := run_pairs hq S f σ
    rw [← hP] at h1
    exact h1
  have t1 := abs_le.1 (two x)
  have t2 := abs_le.1 (two y)
  rw [hsum] at t1
  rw [hrun x, hrun y]
  exact abs_le.2 ⟨by linarith only [t1.1, t2.2], by linarith only [t1.2, t2.1]⟩

theorem two_mul_inv_eq (z : ℝ) {P : ℝ} (hP : 0 < P) : 2 * P * (4 / z * P)⁻¹ = z / 2 := by
  rw [mul_inv, inv_div]
  linear_combination (z / 2) * mul_inv_cancel₀ hP.ne'

/-- `O(d)` repetitions merge the partition of the sites. -/
theorem classPart_cube_le (hq : 2 ≤ q) {z : ℝ} (hz : 0 < z) {d R : ℕ} (hd : 1 ≤ d)
    (hR : 18 * (1 + |Real.log (4 / z)|) * d ≤ R) :
    classPart q (cubeSched d R) ≤ z / 2 ∧ classPart q (cubeSched d R).reverse ≤ z / 2 := by
  have hn : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
  have hcross := crossesCuts_cube d
  have hcount : R ≤ countBlocks (RandomSchedule.CrossesCuts 1)
      (List.replicate R (RandomSchedule.fixed (hcBlock d 1))) := by
    classical
    unfold countBlocks
    rw [List.countP_replicate, ite_eq_left (by simpa using hcross)]
  have e : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by norm_num
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have h4z : 0 < 4 / z := div_pos (by norm_num) hz
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (4 / z * 2 ^ d) := ⟨_, rfl⟩
  have hL1 : L = Real.log (4 / z) + d * Real.log 2 := by
    rw [hL, Real.log_mul h4z.ne' h2d.ne', Real.log_pow]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hL2 : 18 * L ≤ 1 * R := by
    have k1 : Real.log (4 / z) ≤ |Real.log (4 / z)| := le_abs_self _
    have k2 : |Real.log (4 / z)| * 1 ≤ |Real.log (4 / z)| * d := mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
    have k3 : (d : ℝ) * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left hlog2 (by linarith only [hd1])
    have k4 : 18 * (1 + |Real.log (4 / z)|) * (d : ℝ) = 18 * (d * 1 + |Real.log (4 / z)| * d) := by ring
    rw [k4] at hR
    rw [hL1]
    linarith only [k1, k2, k3, hR]
  have hval : 2 * ((2 ^ d : ℕ) : ℝ) * Real.exp (-L) = z / 2 := by
    rw [e, Real.exp_neg, hL, Real.exp_log (mul_pos h4z h2d)]
    exact two_mul_inv_eq z h2d
  have b1 := mean_classPart_le (L := L) hq hn zero_le_one hcount hL2
  have b2 := mean_classPart_reverse_le (L := L) hq hn zero_le_one hcount hL2
  rw [mean_concat_replicate, hval] at b1 b2
  exact ⟨b1, b2⟩

end Label

/-- **The reduction for two queries in the same direction.** -/
theorem labelReduction (q : ℕ) (hq : 2 ≤ q) : LabelReduction q hq := by
  intro _ n S δ hn hS h1 h2 Q₁ Q₂ hQ α _ _ x
  have k1 : ∀ σ, ∑ τ, max (BlockEquilibration.sectorKernel (q : ℝ) σ τ -
      labelKernel q (RandomSchedule.fixed S) σ τ) 0 ≤ δ := by
    rw [Label.labelKernel_fixed]
    exact Label.sector_of_mixes hq S h1
  have k2 : ∀ σ, ∑ τ, max (BlockEquilibration.sectorKernel (q : ℝ) σ τ -
      labelKernel q (RandomSchedule.fixed S).rev σ τ) 0 ≤ δ := by
    rw [Label.labelKernel_fixed_rev]
    exact Label.sector_of_mixes hq S.reverse h2
  have h := advantage_same_le_labelKernel hq hn (RandomSchedule.fixed S) Q₁ Q₂ hQ x k1 k2
  unfold RandomSchedule.advantage at h
  simp only [RandomSchedule.mean_fixed] at h
  rw [ite_eq_left hS, add_zero] at h
  exact h

/-- **The scrambler.** `O(d)` repetitions of the layers of the hypercube mix the labels of given parity. -/
theorem labelScrambler (q : ℕ) (hq : 2 ≤ q) : LabelScrambler q hq := by
  intro z hz
  refine ⟨18 * (1 + |Real.log (4 / z)|), by positivity, fun d R hd hR => ?_⟩
  obtain ⟨h1, h2⟩ := Label.classPart_cube_le hq hz hd hR
  have hn : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
  have e : 2 * (z / 2) = z := by ring
  have m1 := Label.mixes_of_classPart hq hn (cubeSched d R) h2
  have h3 : classPart q (cubeSched d R).reverse.reverse ≤ z / 2 := by
    rw [List.reverse_reverse]
    exact h1
  have m2 := Label.mixes_of_classPart hq hn (cubeSched d R).reverse h3
  rw [e] at m1 m2
  exact ⟨m1, m2⟩

end HubCircuit

end StrongDesign

end

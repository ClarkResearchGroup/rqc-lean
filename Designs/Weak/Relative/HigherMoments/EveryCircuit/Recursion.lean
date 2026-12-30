import Designs.Weak.Relative.HigherMoments.OneCopy.FreeGates

/-!
# Steps that gain or remove a copy, and the recursion in the number of copies

A step is a gate list `M` with the property `StepPays q v D M`. It halves small weights, and for every number `z > 0`
the bound after the step is lower by `z` than the one before it, or it is the bound for one copy less plus `D z`, or it
is that of the Haar average plus `D` for each copy. The number `D` does not depend on the number of copies. This file
shows that `C (k + log n + log (1/ε))` steps in each half of a circuit form a weak `k`-design with relative error `ε`.
Nothing is assumed on the gates of a step.

Partitions are measured by the number of blocks minus one (`extraBlocks`). `HasExcess` and `StepHalves` of
`OneCopy/GroupStates.lean` are used with the parameter `D := k`. Then the parts on groups, which are about more than
`e^k` copies, are empty.

## Main definitions and results

* `StepPays q v D M`.
* `hasExcess_flatten_of_stepPays`: after `l` steps the excess on `t ≤ k` copies is at most
  `D k + 2 n k log q · exp (2 t - l / (8 D))`.
* `hsN_flatten_le_of_stepPays`: the bound for the squared norm after `C (k + log n + log (1/ε))` steps, where
  `C = stepsConst q v D = 500 (1 + log q) D / v`.
* **`isRelativeDesign_of_stepPays`**: if every `r` consecutive windows form a step, then a schedule with
  `2 r (C + 1) (k + log n + log (1/ε))` disjoint windows is a weak `k`-design with relative error `ε`. The gates between
  the windows are arbitrary, because a window with the gates behind it is again a window. The second half of the circuit
  is read backwards and is cut into steps of its own.

**Proof idea.** In the recursion `z` is a fixed fraction of the part of the excess that decays (`exists_step_size`).
As long as the excess is positive it decreases by `v / 2` in every step, so after a further `C k` steps it is zero.
After that every step halves the weight.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **One step gains or removes a copy.** `M` touches every site and halves weights `w ≤ v`. Let `Y ⪰ 0` be an operator
on `t + 1` copies that is fixed by the averages over single sites. Suppose that its squared norm after the averages over
the blocks of a partition `P` is at most `exp (b + v (|P| - 1))` for all `P`, that the same holds with `b'` after any of
the copies has been averaged, and that the squared norm of the Haar average is at most `exp b''`. Then for every
`z > 0` the bound after the step is the maximum of `b - z`, `b' + D z` and `b'' + D (t + 1)`. -/
structure StepPays {n : ℕ} (q : ℕ) (v D : ℝ) (M : List (Edge n)) : Prop where
  touches : ∀ x, ∃ e ∈ M, e.1.1 = x ∨ e.1.2 = x
  halveFine : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (b w : ℝ), 0 ≤ w → w ≤ v →
      FineBound extraBlocks t w b Y → FineBound extraBlocks t (w / 2) b (chanList t 0 α M Y)
  pays : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ), Y.PosSemidef → SiteInvariant (t + 1) α Y →
      ∀ b b' b'' B z : ℝ, 0 < z → FineBound extraBlocks (t + 1) v b Y →
        (∀ c, FineBound extraBlocks t v b' (dropCopyAt t α c Y)) → hsN (haarCE (t + 1) 0 α Y) ≤ Real.exp b'' →
        b - z ≤ B → b' + D * z ≤ B → b'' + D * ((t : ℝ) + 1) ≤ B →
          FineBound extraBlocks (t + 1) v B (chanList (t + 1) 0 α M Y)

variable {n q k : ℕ} {v D : ℝ}

/-- There are never more than `e^k` of at most `k` copies. -/
theorem lt_exp_of_le {t k : ℕ} (ht : t ≤ k) : (t : ℝ) < Real.exp k := by
  have h1 : (t : ℝ) ≤ k := by exact_mod_cast ht
  have h2 := Real.add_one_le_exp (k : ℝ)
  linarith only [h1, h2]

/-- A step halves the weights in the sense of the criterion for at most `k` copies, with no groups. -/
theorem StepPays.stepHalves {M : List (Edge n)} (h : StepPays q v D M) (k : ℕ) :
    StepHalves q extraBlocks (fun _ => 0) v k k M where
  touches := h.touches
  halve _ ht ht' := absurd ht' (not_le.2 (lt_exp_of_le ht))
  regroup _ ht ht' := absurd ht' (not_le.2 (lt_exp_of_le ht))
  halveFine t _ α _ _ Y _ _ b w hw hwv hY := h.halveFine t α Y b w hw.le hwv hY

/-- **The recursion.** After `l` steps the excess on `t ≤ k` copies is at most
`D k + 2 n k log q · exp (2 t - l / (8 D))`. -/
theorem hasExcess_flatten_of_stepPays (hq : 2 ≤ q) (hn : 1 ≤ n) (hv : 0 < v) (hD : 1 ≤ D) (Ms : List (List (Edge n)))
    (hMs : ∀ M ∈ Ms, StepPays q v D M) : ∀ t ≤ k, HasExcess q extraBlocks (fun _ => 0) v k t Ms.flatten
      (D * k + 2 * n * k * Real.log q * Real.exp (2 * t - Ms.length / (8 * D))) := by
  have hf := isSize_extraBlocks hn
  have hq1 : 1 ≤ q := by omega
  have hu : ∀ t : ℕ, (0 : ℝ) ≤ (fun _ => 0 : ℕ → ℝ) t := fun _ => le_rfl
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hDk : 0 ≤ D * k := mul_nonneg hD0.le (Nat.cast_nonneg k)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hg : 0 ≤ 2 * (n : ℝ) * k * Real.log q :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) (Nat.cast_nonneg k)) hlq.le
  induction Ms using List.reverseRecOn with
  | nil =>
    intro t ht
    refine HasExcess.mono ?_ (hasExcess_nil hq1 hn hf hu hv.le ht)
    have h1 : 1 ≤ Real.exp (2 * (t : ℝ) - (([] : List (List (Edge n))).length : ℝ) / (8 * D)) := by
      refine Real.one_le_exp ?_
      rw [List.length_nil, Nat.cast_zero, zero_div, sub_zero]
      exact mul_nonneg zero_le_two (Nat.cast_nonneg t)
    have h2 := mul_le_mul_of_nonneg_left h1 hg
    linarith only [h2, hDk]
  | append_singleton Ms M ih =>
    intro t ht
    have hM := hMs M (List.mem_append_right _ List.mem_cons_self)
    have ih' := ih fun M' h => hMs M' (List.mem_append_left _ h)
    rw [List.flatten_concat]
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      refine HasExcess.mono ?_ (hasExcess_zero hq1 hn hf hu hv.le _)
      have h1 := mul_nonneg hg (Real.exp_pos (2 * ((0 : ℕ) : ℝ) - ((Ms ++ [M]).length : ℝ) / (8 * D))).le
      linarith only [h1, hDk]
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have h1 := ih' (t + 1) ht
    have h2 := ih' t (by omega)
    -- the part that decays
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hg0 : 0 < 2 * (n : ℝ) * k * Real.log q := mul_pos (mul_pos (mul_pos two_pos hn0) hk0) hlq
    obtain ⟨g, hgdef⟩ : ∃ g, g = 2 * (n : ℝ) * k * Real.log q := ⟨_, rfl⟩
    obtain ⟨h, hh⟩ : ∃ h, h = g * Real.exp (2 * ((t + 1 : ℕ) : ℝ) - ((Ms ++ [M]).length : ℝ) / (8 * D)) := ⟨_, rfl⟩
    have hlen : ((Ms ++ [M]).length : ℝ) = (Ms.length : ℝ) + 1 := by
      simp
    have e1 : g * Real.exp (2 * ((t + 1 : ℕ) : ℝ) - (Ms.length : ℝ) / (8 * D)) = h * Real.exp (1 / (8 * D)) := by
      rw [hh, mul_assoc g, ← Real.exp_add, hlen]
      congr 2
      ring
    have e2 : g * Real.exp (2 * (t : ℝ) - (Ms.length : ℝ) / (8 * D)) = h * Real.exp (1 / (8 * D) - 2) := by
      rw [hh, mul_assoc g, ← Real.exp_add, hlen]
      congr 2
      push_cast
      ring
    rw [← hgdef, e1] at h1
    rw [← hgdef, e2] at h2
    rw [← hgdef, ← hh]
    have hh0 : 0 < h := by
      rw [hh, hgdef]
      exact mul_pos hg0 (Real.exp_pos _)
    obtain ⟨z, hz, z1, -, z3⟩ := exists_step_size le_rfl hD hh0
    rw [mul_one] at z1 z3
    rw [one_mul] at z3
    -- one step
    intro α _ _ Y hY hs b hb
    refine ⟨fun h' => absurd h' (not_le.2 (lt_exp_of_le ht)), fun _ => ?_⟩
    rw [chanList_append]
    refine hM.pays t α _ (posSemidef_chanList (t + 1) 0 α _ hY) (hs.map_chanList _) _
      (b + (D * k + h * Real.exp (1 / (8 * D) - 2))) b _ z hz
      ((h1 α Y hY hs b hb).2 (lt_exp_of_le ht)) (fun c => ?_) (by rwa [haarCE_chanList]) ?_ ?_ ?_
    · rw [dropCopyAt_chanList]
      exact (h2 _ (dropCopyAt t α c Y) (posSemidef_dropCopyAt c hY) (hs.map_dropCopyAt c) b
        ((hsN_haarCE_dropCopyAt_le c).trans hb)).2 (lt_exp_of_le (by omega))
    · linarith only [z1, hz]
    · linarith only [z3]
    · have h3 : (t : ℝ) + 1 ≤ k := by exact_mod_cast ht
      have h4 := mul_le_mul_of_nonneg_left h3 hD0.le
      linarith only [h4, hh0]

/-- The number of steps in each half of the circuit is this constant times `k + log n + log (1/ε)`. -/
def stepsConst (q : ℕ) (v D : ℝ) : ℝ := 500 * (1 + Real.log q) * (D * v⁻¹)

theorem stepsConst_pos (hq : 2 ≤ q) (hv : 0 < v) (hD : 1 ≤ D) : 0 < stepsConst q v D :=
  mul_pos (mul_pos (by norm_num) (by linarith only [half_le_log_q hq]))
    (mul_pos (zero_lt_one.trans_le hD) (inv_pos.2 hv))

/-- **The numbers of steps.** `a` steps bring the excess to `D k + 1`, `m` steps to zero, and `j` steps bring the
exponent `n²` below `ε / 2`. -/
theorem stepPays_counts (hq : 2 ≤ q) (hv : 0 < v) (hv1 : v ≤ 1) (hD : 1 ≤ D) {n k L : ℕ} {ε : ℝ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : stepsConst q v D * (k + Real.log n + Real.log (1 / ε)) ≤ L) :
      ∃ a m j : ℕ, L = 1 + (a + (m + (1 + j))) ∧
        (∀ t ≤ k, D * k + 2 * n * k * Real.log q * Real.exp (2 * t - a / (8 * D)) ≤ m * (v / 2)) ∧
        (1 / 2 : ℝ) ^ j * (n : ℝ) ^ 2 ≤ ε / 2 := by
  have h := fun L' : ℕ => step_counts (L := L') hq hv (show (1 : ℝ) ≤ 8 by norm_num) hn hk hD hε hε1
  have hC := stepCountConst_pos hq hv (show (1 : ℝ) ≤ 8 by norm_num)
  have hlq := half_le_log_q hq
  have hw0 : 0 < v⁻¹ := inv_pos.2 hv
  have hvw : v * v⁻¹ = 1 := mul_inv_cancel₀ hv.ne'
  have hw1 : 1 ≤ v⁻¹ := (one_le_inv₀ hv).2 hv1
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hconst : stepCountConst q v 8 * D + 2 * (D * v⁻¹) + 1 ≤ stepsConst q v D := by
    unfold stepCountConst stepsConst
    have h1 := le_mul_of_one_le_right hD0.le hw1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.log q by linarith only [hlq])
    have h3 := mul_nonneg (show 0 ≤ Real.log q by linarith only [hlq]) (mul_pos hD0 hw0).le
    linarith only [h1, h2, h3, hD]
  generalize stepCountConst q v 8 = C at h hC hconst
  generalize v⁻¹ = w at hw0 hvw hconst
  have hCD := mul_pos hC hD0
  have hDw := mul_pos hD0 hw0
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hln : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hle : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  obtain ⟨E, hE⟩ : ∃ E, E = k + Real.log n + Real.log (1 / ε) := ⟨_, rfl⟩
  rw [← hE] at hL
  have hEk : k ≤ E := by linarith only [hE, hln, hle]
  replace hL := (mul_le_mul_of_nonneg_right hconst (by linarith only [hEk, hk'])).trans hL
  -- the steps for the excess `D k`
  have hx0 : 0 ≤ 2 * (D * w) * k := mul_nonneg (by linarith only [hDw]) (by linarith only [hk'])
  have hx1 := Nat.le_ceil (2 * (D * w) * k)
  have hx2 := (Nat.ceil_lt_add_one hx0).le
  obtain ⟨x, hx⟩ : ∃ x, x = ⌈2 * (D * w) * k⌉₊ := ⟨_, rfl⟩
  rw [← hx] at hx1 hx2
  have h1 : 2 * (D * w) * k ≤ 2 * (D * w) * E := mul_le_mul_of_nonneg_left hEk (by linarith only [hDw])
  have h2 : C * D * E + x ≤ L := by
    linarith only [hL, hx2, h1, hEk, hk', show (C * D + 2 * (D * w) + 1) * E = C * D * E + 2 * (D * w) * E + E by ring]
  have h3 : 0 ≤ C * D * E := mul_nonneg hCD.le (by linarith only [hEk, hk'])
  have h4 : x ≤ L := by
    have h5 : (x : ℝ) ≤ L := by linarith only [h2, h3]
    exact_mod_cast h5
  obtain ⟨a, m, j, e, h6, h7⟩ := h (L - x) (by
    rw [Nat.cast_sub h4]
    have h5 : D * (k + Real.log n) + Real.log (1 / ε) ≤ D * E := by
      rw [hE]
      linarith only [le_mul_of_one_le_left hle hD]
    have h6 := mul_le_mul_of_nonneg_left h5 hC.le
    linarith only [h2, h6])
  refine ⟨a, m + x, j, by omega, fun t ht => ?_, h7⟩
  have h8 := h6 t ht
  have h9 := mul_nonneg (show (0 : ℝ) ≤ 8 by norm_num) (excessFloor_nonneg k)
  have h10 := mul_le_mul_of_nonneg_right hx1 (half_pos hv).le
  have h11 : 2 * (D * w) * k * (v / 2) = D * k := by
    rw [show 2 * (D * w) * k * (v / 2) = D * k * (v * w) by ring, hvw, mul_one]
  push_cast
  linarith only [h8, h9, h10, h11]

/-- **The norm bound for a sequence of steps.** -/
theorem hsN_flatten_le_of_stepPays (hq : 2 ≤ q) (hv : 0 < v) (hv1 : v ≤ 1) (hD : 1 ≤ D) {n k : ℕ} {ε : ℝ}
    {Ms : List (List (Edge n))} (hn : 1 ≤ n) (hk : 1 ≤ k) (hMs' : ∀ M ∈ Ms, StepPays q v D M) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hlen : stepsConst q v D * (k + Real.log n + Real.log (1 / ε)) ≤ Ms.length) {t : ℕ} (ht : t ≤ k) (α : Type)
    [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (hY : Y.PosSemidef) :
    hsN (chanList t 0 α Ms.flatten Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  have hf := isSize_extraBlocks hn
  have hu : ∀ t : ℕ, (0 : ℝ) ≤ (fun _ => 0 : ℕ → ℝ) t := fun _ => le_rfl
  have hMs : ∀ M ∈ Ms, StepHalves q extraBlocks (fun _ => 0) v k k M := fun M h => (hMs' M h).stepHalves k
  obtain ⟨a, m, j, hL, h1, h2⟩ := stepPays_counts hq hv hv1 hD hn hk hε hε1 hlen
  -- the parts of the circuit
  obtain ⟨I, R₁, e1, hI, hR₁⟩ := exists_append_of_length hL
  obtain ⟨A, R₂, e2, hA, hR₂⟩ := exists_append_of_length hR₁
  obtain ⟨B, R₃, e3, hB, hR₃⟩ := exists_append_of_length hR₂
  obtain ⟨E, J, e4, hE, hJ⟩ := exists_append_of_length hR₃
  obtain ⟨M₀, rfl⟩ := List.length_eq_one_iff.1 hI
  obtain ⟨M₁, rfl⟩ := List.length_eq_one_iff.1 hE
  subst e4 e3 e2 e1
  have hM₀ := hMs M₀ (by simp)
  have hAs : ∀ M ∈ A, StepPays q v D M := fun M h => hMs' M (by simp [h])
  have hBs : ∀ M ∈ B, StepHalves q extraBlocks (fun _ => 0) v k k M := fun M h => hMs M (by simp [h])
  have hM₁ := hMs M₁ (by simp)
  have hJs : ∀ M ∈ J, StepHalves q extraBlocks (fun _ => 0) v k k M := fun M h => hMs M (by simp [h])
  -- the operator after the first step
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁, Y₁ = chanList t 0 α M₀ Y := ⟨_, rfl⟩
  have hY₁0 : Y₁.PosSemidef := by
    rw [hY₁]
    exact posSemidef_chanList t 0 α M₀ hY
  have hY₁s : SiteInvariant t α Y₁ := by
    rw [hY₁]
    exact siteInvariant_chanList hM₀.touches Y
  have hY₁h : haarCE t 0 α Y₁ = haarCE t 0 α Y := by rw [hY₁, haarCE_chanList]
  obtain ⟨W, hW⟩ : ∃ W, W = chanList t 0 α ((A.flatten ++ B.flatten) ++ M₁) Y₁ := ⟨_, rfl⟩
  have hWJ : chanList t 0 α ([M₀] ++ (A ++ (B ++ ([M₁] ++ J)))).flatten Y = chanList t 0 α J.flatten W := by
    rw [hW, hY₁]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, chanList_append]
  have hW0 : W.PosSemidef := by
    rw [hW]
    exact posSemidef_chanList t 0 α _ hY₁0
  have hWs : SiteInvariant t α W := by
    rw [hW]
    exact hY₁s.map_chanList _
  -- the excess is zero
  have h3 : HasExcess q extraBlocks (fun _ => 0) v k t (A.flatten ++ B.flatten) 0 := by
    have h4 := hasExcess_flatten_of_stepPays hq hn hv hD A hAs t ht
    refine HasExcess.steps hq hn hf hu hv ht B hBs _ _ _ h4 le_rfl ?_
    have h5 := h1 t ht
    rw [hA, hB]
    linarith only [h5]
  -- the bound for the average over single sites, which acts trivially
  have hmain : ∀ x : ℝ, 0 < x → hsN (haarCE t 0 α Y) ≤ x → hsN (chanList t 0 α J.flatten W) ≤ (1 + ε) * x := by
    intro x hx hxY
    have h4 : FineBound extraBlocks t v (Real.log x + 0) W := by
      rw [hW]
      exact h3.fineBound hf hv ht hM₁ hY₁0 hY₁s (by rw [hY₁h, Real.exp_log hx]; exact hxY)
    have h5 := FineBound.steps hv ht J hJs v W hv le_rfl hW0 hWs h4 (singlesP n) (validP_singlesP n)
    have h6 : partCE t α (singlesP n) (chanList t 0 α J.flatten W) = chanList t 0 α J.flatten W := by
      rw [← hWJ]
      refine partCE_chanList_singlesP t α (fun y => ?_) Y
      obtain ⟨e, he, hy⟩ := hM₀.touches y
      exact ⟨e, by simp [he], hy⟩
    rw [h6, hJ, add_zero, Real.exp_add, Real.exp_log hx, mul_comm x] at h5
    refine h5.trans (mul_le_mul_of_nonneg_right (exp_le_one_add hε hε1 (le_trans ?_ h2)) hx.le)
    have h7 : 0 ≤ (1 / 2 : ℝ) ^ j := pow_nonneg (by norm_num) j
    have h8 := hf.nonneg (singlesP n) (validP_singlesP n)
    have h9 : v * extraBlocks (singlesP n) ≤ (n : ℝ) ^ 2 :=
      (mul_le_of_le_one_left h8 hv1).trans (hf.le_sq (singlesP n) (validP_singlesP n))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h9 h7
  rw [hWJ]
  have hε' : 0 < 1 + ε := by linarith only [hε]
  have hN := hsN_nonneg (haarCE t 0 α Y)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h4 : 0 < δ / (1 + ε) := div_pos hδ hε'
  refine (hmain (hsN (haarCE t 0 α Y) + δ / (1 + ε)) (by linarith only [hN, h4])
    (by linarith only [h4])).trans (le_of_eq ?_)
  rw [mul_add, mul_div_cancel₀ _ hε'.ne']

/-- **The criterion.** Suppose that every `r` consecutive windows form a step. Then a schedule with
`K ≥ 2 r (C + 1) (k + log n + log (1/ε))` disjoint windows and arbitrary other gates is a weak `k`-design with relative
error `ε`, where `C = stepsConst q v D`. -/
theorem isRelativeDesign_of_stepPays (hq : 2 ≤ q) (hv : 0 < v) (hv1 : v ≤ 1) (hD : 1 ≤ D) {r : ℕ} (hr : 1 ≤ r)
    {n k L K : ℕ} {S : Fin L → Edge n} {ε : ℝ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hstep : ∀ Ws : List (List (Edge n)), (∀ B ∈ Ws, IsWindow B) → Ws.length = r → StepPays q v D Ws.flatten)
    (hS : HasWindows S K IsWindow) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hlen : 2 * r * (stepsConst q v D + 1) * (k + Real.log n + Real.log (1 / ε)) ≤ K) :
    IsRelativeDesign (circuitLaw q S) k ε := by
  obtain ⟨C, hC⟩ : ∃ C, C = stepsConst q v D := ⟨_, rfl⟩
  rw [← hC] at hlen
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hle : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  -- a list of windows, after arbitrary gates, that contains half of the windows
  have key : ∀ (X : List (Edge n)) (Qs : List (List (Edge n))), (∀ B ∈ Qs, IsWindow B) → K ≤ 2 * Qs.length + 1 →
      ∀ d ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q d 0 × α) (PReg n q d 0 × α) ℂ),
      Y.PosSemidef → hsN (chanList d 0 α (X ++ Qs.flatten) Y) ≤ (1 + ε) * hsN (haarCE d 0 α Y) := by
    intro X Qs hQs hQl d hd α _ _ Y hY
    obtain ⟨rest, Ls, e, hLs, hLl⟩ := exists_append_flatten r (Qs.length / r) Qs (Nat.div_mul_le_self _ _)
    have hMs : ∀ M ∈ Ls.map List.flatten, StepPays q v D M := fun M hM => by
      obtain ⟨N, hN, rfl⟩ := List.mem_map.1 hM
      exact hstep N (fun B hB => hQs B (by
        rw [e]
        exact List.mem_append_right _ (List.mem_flatten.2 ⟨N, hN, hB⟩))) (hLl N hN)
    have hcount : C * (k + Real.log n + Real.log (1 / ε)) ≤ (Ls.map List.flatten).length := by
      rw [List.length_map, hLs]
      obtain ⟨m, hm⟩ : ∃ m, m = Qs.length / r := ⟨_, rfl⟩
      rw [← hm]
      have h1 : Qs.length < (m + 1) * r := by
        rw [hm]
        exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hr
      have h2 : (K : ℝ) ≤ 2 * (((m : ℝ) + 1) * r) := by exact_mod_cast (by omega : K ≤ 2 * ((m + 1) * r))
      have h3 : (C + 1) * (k + Real.log n + Real.log (1 / ε)) ≤ (m : ℝ) + 1 := by
        refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hr0)
        linarith only [hlen, h2, show 2 * (r : ℝ) * ((C + 1) * (k + Real.log n + Real.log (1 / ε))) =
          2 * r * (C + 1) * (k + Real.log n + Real.log (1 / ε)) by ring,
          show 2 * (r : ℝ) * ((m : ℝ) + 1) = 2 * (((m : ℝ) + 1) * r) by ring]
      linarith only [h3, hk', hln, hle]
    rw [hC] at hcount
    have h1 := hsN_flatten_le_of_stepPays hq hv hv1 hD (by omega : 1 ≤ n) hk hMs hε hε1 hcount hd α
      (chanList d 0 α (X ++ rest.flatten) Y) (posSemidef_chanList d 0 α _ hY)
    rw [haarCE_chanList, ← chanList_append] at h1
    have e' : X ++ Qs.flatten = (X ++ rest.flatten) ++ (Ls.map List.flatten).flatten := by
      rw [e, List.flatten_append, ← List.flatten_flatten, List.append_assoc]
    rw [e']
    exact h1
  -- the gates behind a window belong to the window
  obtain ⟨E₀, Ps, hPs, hPl, e⟩ := exists_pairs_of_hasWindowsL K _ ((hasWindows_iff S K IsWindow).1 hS)
  obtain ⟨Ws, hWs⟩ : ∃ Ws, Ws = Ps.map fun p => p.1 ++ p.2 := ⟨_, rfl⟩
  have hWw : ∀ B ∈ Ws, IsWindow B := fun B hB => by
    rw [hWs] at hB
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hB
    exact isWindow_append_append (hPs p hp) [] p.2
  have hWl : Ws.length = K := by rw [hWs, List.length_map, hPl]
  rw [← hWs] at e
  -- the two halves
  obtain ⟨A, B, e1, hA, hB⟩ := exists_append_of_length (show Ws.length = K / 2 + (K - K / 2) by omega)
  refine (isRelativeDesign_circuitLaw_iff (by omega) _ k ε).2
    ((forall_relDesignLe_iff_weakRelLe _ k ε).1 fun d hd => ?_)
  refine relDesignLe_of_hsN (l₁ := E₀ ++ A.flatten) (l₂ := B.flatten)
    (by rw [e, e1, List.flatten_append, List.append_assoc]) hε.le fun l hl Y hY => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact key E₀ A (fun B' h => hWw B' (by rw [e1]; exact List.mem_append_left _ h)) (by omega) d hd _ Y hY
  · have h1 := key [] (B.map List.reverse).reverse (fun B' h => by
      rw [List.mem_reverse, List.mem_map] at h
      obtain ⟨B'', h, rfl⟩ := h
      exact isWindow_reverse (hWw B'' (by rw [e1]; exact List.mem_append_right _ h)))
      (by rw [List.length_reverse, List.length_map]; omega) d hd _ Y hY
    rwa [List.nil_append, ← List.reverse_flatten] at h1

end StrongKDesign

end

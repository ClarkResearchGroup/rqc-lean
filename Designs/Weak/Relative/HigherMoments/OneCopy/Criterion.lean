import Designs.Weak.Relative.HigherMoments.Brickwork.Proof
import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Designs.Weak.Relative.HigherMoments.OneCopy.CopyRecursion

/-!
# The criterion: one window makes groups, and small weights decay

A criterion for circuits that contain many windows of a given class: two conditions on one window (`WindowLaw`, in
`GroupStates.lean`) imply a weak `k`-design with relative error after `C (k + log n + log (1/ε))` windows.

## Main results

* **`isRelativeDesign_of_two_stepLists`**: a circuit is cut into two halves. The first half, read forwards, and the
  second half, read backwards, each begin with arbitrary gates, followed by steps that satisfy `StepHalves` with a cost
  of at least `log (2 t) / D` per group. If each half has `C (D (k + log n) + log (1/ε))` steps, the circuit is a weak
  `k`-design with relative error `ε`. `C` depends on `q` and `v` only. Every step is used in one reading direction only.
* `isRelativeDesign_of_stepHalves`: the special case of one list of steps that satisfy `StepHalves` in both directions.
* `PaddedWindowLaw`: the conditions on a class `W` of windows and a class `V` of gate lists that may stand between them.
* `stepHalves_of_paddedLaw`, `stepHalves_of_windowLaw`: a fixed number of windows, each followed by a list from `V`, or
  by no gates, is a step.
* **`isRelativeDesign_of_paddedLaw`**: `C (k + log n + log (1/ε))` windows with lists from `V` behind them, after
  arbitrary gates, form a weak `k`-design with relative error `ε`. `C` depends on `q` and on the constants of the law.
* `isRelativeDesign_of_windowLaw`: the special case of consecutive windows, for a class with `WindowLaw`.

`OneCopy/FreeGates.lean` contains the case in which `V` is the class of all gate lists.

**Proof idea.** By `hasExcess_flatten` the excess is of order `k^(1/4) log² k` after `C D (k + log n)` steps. As long
as it is positive it decreases by `v / 2` in every step, so after a further `C k` steps it is zero.
`StepHalves.regroup` then removes the groups, and `StepHalves.halveFine` halves the remaining exponent
`v f(blocks) ≤ v n²` in every step, until it is at most `ε / 2`. For the partition into single sites this bounds the
norm itself. The two halves of the circuit are combined by `relDesignLe_of_hsN`.

A step that consists of windows and other gates must begin with a window, because the first window makes the groups and
nothing is known about groups in front of other gates. If such a step is read backwards, it begins with the other gates.
Therefore the second half of the circuit is cut into steps separately, after it has been reversed
(`exists_reverse_pairs`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-! ## Lists -/

/-- A list of length `a + b` is a list of length `a` followed by one of length `b`. -/
theorem exists_append_of_length {β : Type*} {l : List β} {a b : ℕ} (h : l.length = a + b) :
    ∃ l₁ l₂ : List β, l = l₁ ++ l₂ ∧ l₁.length = a ∧ l₂.length = b := by
  refine ⟨l.take a, l.drop a, (List.take_append_drop a l).symm, ?_, ?_⟩
  · rw [List.length_take]
    omega
  · rw [List.length_drop]
    omega

/-- A list of length at least `m s` contains `m` consecutive pieces of length `s`, followed by a rest. -/
theorem exists_flatten_append {β : Type*} (s : ℕ) : ∀ (m : ℕ) (l : List β), m * s ≤ l.length →
    ∃ (Ls : List (List β)) (rest : List β), l = Ls.flatten ++ rest ∧ Ls.length = m ∧ ∀ L ∈ Ls, L.length = s := by
  intro m
  induction m with
  | zero => exact fun l _ => ⟨[], l, rfl, rfl, fun L hL => absurd hL List.not_mem_nil⟩
  | succ m ih =>
    intro l hl
    rw [Nat.succ_mul] at hl
    obtain ⟨l₁, l₂, h1, h2, h3⟩ := exists_append_of_length (show l.length = s + (l.length - s) by omega)
    obtain ⟨Ls, rest, h4, h5, h6⟩ := ih l₂ (by omega)
    refine ⟨l₁ :: Ls, rest, ?_, by rw [List.length_cons, h5], fun L hL => ?_⟩
    · rw [h1, h4, List.flatten_cons, List.append_assoc]
    · rcases List.mem_cons.1 hL with h | h
      · rw [h, h2]
      · exact h6 L h

/-- A list of length at least `m s` ends with `m` consecutive pieces of length `s`. -/
theorem exists_append_flatten {β : Type*} (s m : ℕ) (l : List β) (hl : m * s ≤ l.length) :
    ∃ (rest : List β) (Ls : List (List β)), l = rest ++ Ls.flatten ∧ Ls.length = m ∧ ∀ L ∈ Ls, L.length = s := by
  obtain ⟨Ls, rest, h1, h2, h3⟩ := exists_flatten_append s m l.reverse (by rwa [List.length_reverse])
  refine ⟨rest.reverse, (Ls.map List.reverse).reverse, ?_, by rw [List.length_reverse, List.length_map, h2],
    fun L hL => ?_⟩
  · rw [← List.reverse_flatten, ← List.reverse_append, ← h1, List.reverse_reverse]
  · rw [List.mem_reverse, List.mem_map] at hL
    obtain ⟨L', hL', rfl⟩ := hL
    rw [List.length_reverse, h3 L' hL']

/-! A circuit of windows with other gates between them is written as a list of pairs `(B, E)` of a window `B` and the
gates `E` that follow it. The circuit is the list `B₁ E₁ B₂ E₂ ⋯`. -/

/-- The gate list of pairs that are grouped into pieces is the concatenation of the gate lists of the pieces. -/
theorem flatten_map_flatten {β : Type*} (Ls : List (List (List β × List β))) :
    (Ls.flatten.map fun p => p.1 ++ p.2).flatten =
      (Ls.map fun L => (L.map fun p => p.1 ++ p.2).flatten).flatten := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
    rw [List.flatten_cons, List.map_append, List.flatten_append, ih, List.map_cons, List.flatten_cons]

/-- Windows with no gates behind them. -/
theorem map_pair_nil {β : Type*} (Ws : List (List β)) :
    ((Ws.map fun B => (B, ([] : List β))).map fun p => p.1 ++ p.2) = Ws := by
  induction Ws with
  | nil => rfl
  | cons B Ws ih => rw [List.map_cons, List.map_cons, ih, List.append_nil]

/-- **The reversed circuit begins with a window again.** Let `V` and `W` be classes of lists that contain with every
list the reversed list. If `B₁ E₁ ⋯ B_T E_T` with `Bᵢ ∈ W`, `Eᵢ ∈ V` is reversed and followed by a list `X ∈ V`, then
the result is a list `E` followed by `T` pairs of the same kind: the reversed `Eᵢ` stands behind the reversed `Bᵢ₊₁`. -/
theorem exists_reverse_pairs {β : Type*} {V W : List β → Prop} (hV : ∀ E, V E → V E.reverse)
    (hW : ∀ B, W B → W B.reverse) (Ps : List (List β × List β)) : (∀ p ∈ Ps, W p.1 ∧ V p.2) → ∀ X, V X →
      ∃ (E : List β) (Qs : List (List β × List β)), (∀ p ∈ Qs, W p.1 ∧ V p.2) ∧ Qs.length = Ps.length ∧
        (Ps.map fun p => p.1 ++ p.2).flatten.reverse ++ X = E ++ (Qs.map fun p => p.1 ++ p.2).flatten := by
  induction Ps with
  | nil => exact fun _ X _ => ⟨X, [], fun p hp => absurd hp List.not_mem_nil, rfl, (List.append_nil X).symm⟩
  | cons p Ps ih =>
    intro hPs X hX
    obtain ⟨h1, h2⟩ := hPs p List.mem_cons_self
    obtain ⟨E, Qs, h3, h4, h5⟩ := ih (fun p' h => hPs p' (List.mem_cons_of_mem _ h)) p.2.reverse (hV _ h2)
    refine ⟨E, Qs ++ [(p.1.reverse, X)], fun p' hp' => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hp' with h | h
      · exact h3 p' h
      · rw [List.mem_singleton.1 h]
        exact ⟨hW _ h1, hX⟩
    · rw [List.length_append, h4, List.length_singleton, List.length_cons]
    · rw [List.map_cons, List.flatten_cons, List.reverse_append, List.reverse_append, ← List.append_assoc, h5,
        List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
      simp only [List.append_assoc]

/-! ## The excess vanishes, and then the weight decays -/

section Steps

variable {n q k t : ℕ} {f : List (Finset (Fin n)) → ℝ} {u : ℕ → ℝ} {v D : ℝ}

/-- One step lowers a positive excess by `v / 2`. -/
theorem HasExcess.step (hq : 2 ≤ q) (hn : 1 ≤ n) (hf : IsSize f) (hu : ∀ t, 0 ≤ u t) (hv : 0 < v) (ht : t ≤ k)
    {X M : List (Edge n)} {B B' : ℝ} (hX : HasExcess q f u v D t X B) (hM : StepHalves q f u v D k M) (h0 : 0 ≤ B')
    (h1 : B - v / 2 ≤ B') : HasExcess q f u v D t (X ++ M) B' := by
  intro α _ _ Y hY hs b hb
  have hZ := posSemidef_chanList t 0 α (X ++ M) hY
  have hW := posSemidef_chanList t 0 α X hY
  have hWs := hs.map_chanList X
  obtain ⟨h2, h3⟩ := hX α Y hY hs b hb
  -- one block
  have hone : ∀ P, ValidP P → f P < 1 → hsN (partCE t α P (chanList t 0 α (X ++ M) Y)) ≤ Real.exp b :=
    fun P hP hP1 => by
      have h4 := hsN_partCE_le_of_lt_one hq hf hP hP1 hZ
      rw [haarCE_chanList] at h4
      exact h4.trans hb
  refine ⟨fun hD S => ?_, fun hD P hP => ?_⟩
  · have hF := mul_nonneg hv.le (hf.nonneg S.blocks S.validP_blocks)
    have hUa := mul_nonneg (hu t) (extraBlocks_nonneg hn S.validP_groups)
    rcases lt_or_ge (f S.blocks) 1 with h4 | h4
    · refine (hsN_groupCE_le _ S _).trans ((hone S.blocks S.validP_blocks h4).trans (Real.exp_le_exp.2 ?_))
      linarith only [hF, hUa, h0]
    · have h5 := hM.halve t ht hD α _ hW hWs (b + B) (h2 hD) S
      rw [chanList_append]
      refine h5.trans (Real.exp_le_exp.2 ?_)
      have h6 := mul_le_mul_of_nonneg_left h4 hv.le
      linarith only [h6, hUa, h1]
  · have hF := mul_nonneg hv.le (hf.nonneg P hP)
    rcases lt_or_ge (f P) 1 with h4 | h4
    · refine (hone P hP h4).trans (Real.exp_le_exp.2 ?_)
      linarith only [hF, h0]
    · have h5 := hM.halveFine t ht α _ hW hWs (b + B) v hv le_rfl (h3 hD) P hP
      rw [chanList_append]
      refine h5.trans (Real.exp_le_exp.2 ?_)
      have h6 := mul_le_mul_of_nonneg_left h4 hv.le
      linarith only [h6, h1]

/-- After `2 B / v` further steps there is no excess. -/
theorem HasExcess.steps (hq : 2 ≤ q) (hn : 1 ≤ n) (hf : IsSize f) (hu : ∀ t, 0 ≤ u t) (hv : 0 < v) (ht : t ≤ k)
    (Ms : List (List (Edge n))) : (∀ M ∈ Ms, StepHalves q f u v D k M) → ∀ (X : List (Edge n)) (B B' : ℝ),
      HasExcess q f u v D t X B → 0 ≤ B' → B - Ms.length * (v / 2) ≤ B' →
      HasExcess q f u v D t (X ++ Ms.flatten) B' := by
  induction Ms with
  | nil =>
    intro _ X B B' hX _ h1
    rw [List.flatten_nil, List.append_nil]
    refine hX.mono ?_
    rwa [List.length_nil, Nat.cast_zero, zero_mul, sub_zero] at h1
  | cons M Ms ih =>
    intro hMs X B B' hX h0 h1
    have h2 : 0 ≤ (Ms.length : ℝ) * (v / 2) := mul_nonneg (Nat.cast_nonneg _) (half_pos hv).le
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at h1
    have h3 := hX.step hq hn hf hu hv ht (B' := B' + Ms.length * (v / 2)) (hMs M List.mem_cons_self)
      (by linarith only [h0, h2]) (by linarith only [h1])
    rw [List.flatten_cons, ← List.append_assoc]
    exact ih (fun M' h => hMs M' (List.mem_cons_of_mem _ h)) (X ++ M) _ B' h3 h0
      (add_sub_cancel_right _ _).le

/-- Every step halves the weight of the blocks. -/
theorem FineBound.steps (_hv : 0 < v) (ht : t ≤ k) {α : Type} [Fintype α] [DecidableEq α] {b : ℝ}
    (Ms : List (List (Edge n))) : (∀ M ∈ Ms, StepHalves q f u v D k M) → ∀ (w : ℝ)
      (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), 0 < w → w ≤ v → Y.PosSemidef → SiteInvariant t α Y →
      FineBound f t w b Y → FineBound f t ((1 / 2) ^ Ms.length * w) b (chanList t 0 α Ms.flatten Y) := by
  induction Ms with
  | nil =>
    intro _ w Y _ _ _ _ h
    rw [List.length_nil, pow_zero, one_mul]
    exact h
  | cons M Ms ih =>
    intro hMs w Y hw hwv hY hs h
    have h1 := (hMs M List.mem_cons_self).halveFine t ht α Y hY hs b w hw hwv h
    have h2 := ih (fun M' h => hMs M' (List.mem_cons_of_mem _ h)) (w / 2) (chanList t 0 α M Y) (half_pos hw)
      ((half_le_self hw.le).trans hwv) (posSemidef_chanList t 0 α M hY) (hs.map_chanList M) h1
    rw [List.flatten_cons, chanList_append, List.length_cons,
      show (1 / 2 : ℝ) ^ (Ms.length + 1) * w = (1 / 2) ^ Ms.length * (w / 2) by ring]
    exact h2

end Steps

/-- The constant in the number of steps (`step_counts`). -/
def stepCountConst (q : ℕ) (v c : ℝ) : ℝ := c * (2 + 2 * Real.log q) + 52 * (c * v⁻¹) + 10

theorem stepCountConst_pos {q : ℕ} (hq : 2 ≤ q) {v c : ℝ} (hv : 0 < v) (hc : 1 ≤ c) : 0 < stepCountConst q v c := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have h1 := mul_pos hc0 (inv_pos.2 hv)
  have h2 : 0 ≤ c * Real.log q := mul_nonneg hc0.le (by linarith only [half_le_log_q hq])
  unfold stepCountConst
  linarith only [hc, h1, h2]

/-- **The numbers of steps.** `a` steps bring the excess to order `k^(1/4) log² k`, `m` steps to zero, and `j` steps
bring the exponent `n²` below `ε / 2`. -/
theorem step_counts {q : ℕ} (hq : 2 ≤ q) {v c : ℝ} (hv : 0 < v) (hc : 1 ≤ c) {n k L : ℕ} {D ε : ℝ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hD : 1 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : stepCountConst q v c * (D * (k + Real.log n) + Real.log (1 / ε)) ≤ L) :
      ∃ a m j : ℕ, L = 1 + (a + (m + (1 + j))) ∧
        (∀ t ≤ k, c * excessFloor k + 2 * n * k * Real.log q * Real.exp (2 * t - a / (c * D)) ≤ m * (v / 2)) ∧
        (1 / 2 : ℝ) ^ j * (n : ℝ) ^ 2 ≤ ε / 2 := by
  unfold stepCountConst at hL
  have hw0 : 0 < v⁻¹ := inv_pos.2 hv
  have hvw : v * v⁻¹ = 1 := mul_inv_cancel₀ hv.ne'
  generalize v⁻¹ = w at hL hw0 hvw
  have hlq := half_le_log_q hq
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hcw := mul_pos hc0 hw0
  have hclq : 0 ≤ c * Real.log q := mul_nonneg hc0.le (by linarith only [hlq])
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have hk0 : (0 : ℝ) < k := zero_lt_one.trans_le hk'
  have hlq0 : 0 < Real.log q := by linarith only [hlq]
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hcD : 0 < c * D := mul_pos hc0 hD0
  have hln : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hle : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  -- the start value of the excess
  obtain ⟨g, hg⟩ : ∃ g, g = 2 * (n : ℝ) * k * Real.log q := ⟨_, rfl⟩
  have hkq : 0 < 2 * (k : ℝ) * Real.log q := mul_pos (mul_pos two_pos hk0) hlq0
  have hg0 : 0 < g := by
    rw [hg, show 2 * (n : ℝ) * k * Real.log q = n * (2 * k * Real.log q) by ring]
    exact mul_pos hn0 hkq
  have hlg : Real.log g ≤ Real.log n + 2 * k * Real.log q := by
    rw [hg, show 2 * (n : ℝ) * k * Real.log q = n * (2 * k * Real.log q) by ring, Real.log_mul hn0.ne' hkq.ne']
    have h1 := Real.log_le_sub_one_of_pos hkq
    linarith only [h1]
  have hlg0 : 0 ≤ Real.log g := by
    refine Real.log_nonneg ?_
    have h1 := one_le_mul_of_one_le_of_one_le hn' hk'
    have h2 := mul_le_mul h1 hlq (by norm_num) (zero_le_one.trans h1)
    rw [hg]
    linarith only [h2]
  -- the three numbers
  obtain ⟨x, hx⟩ : ∃ x, x = c * D * (2 * k + Real.log g) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact mul_nonneg hcD.le (by linarith only [hk', hlg0])
  obtain ⟨y, hy⟩ : ∃ y, y = (25 * (c * k) + 1) * (2 * w) := ⟨_, rfl⟩
  have hck := mul_pos hc0 hk0
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact mul_nonneg (by linarith only [hck]) (by linarith only [hw0])
  obtain ⟨z, hz⟩ : ∃ z, z = 2 * (1 + 2 * Real.log n + Real.log (1 / ε)) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by linarith only [hz, hln, hle]
  have ha1 := Nat.le_ceil x
  have ha2 := (Nat.ceil_lt_add_one hx0).le
  have hm1 := Nat.le_ceil y
  have hm2 := (Nat.ceil_lt_add_one hy0).le
  have hj1 := Nat.le_ceil z
  have hj2 := (Nat.ceil_lt_add_one hz0).le
  have hsum : ⌈x⌉₊ + ⌈y⌉₊ + 2 + ⌈z⌉₊ ≤ L := by
    have h1 : ((⌈x⌉₊ + ⌈y⌉₊ + 2 + ⌈z⌉₊ : ℕ) : ℝ) ≤ L := by
      refine le_trans ?_ hL
      obtain ⟨P, hP⟩ : ∃ P, P = D * (k + Real.log n) := ⟨_, rfl⟩
      have hP1 : k + Real.log n ≤ P := by
        rw [hP]
        exact le_mul_of_one_le_left (by linarith only [hk', hln]) hD
      have h2 : x ≤ c * (2 + 2 * Real.log q) * P := by
        have h3 := mul_le_mul_of_nonneg_left
          (show 2 * k + Real.log g ≤ (2 + 2 * Real.log q) * (k + Real.log n) by
            have h4 := mul_nonneg hlq0.le hln
            linarith only [hlg, hln, h4, show (2 + 2 * Real.log q) * (k + Real.log n) =
              2 * k + 2 * Real.log n + 2 * k * Real.log q + 2 * (Real.log q * Real.log n) by ring]) hcD.le
        rw [hx, hP]
        refine h3.trans (le_of_eq ?_)
        ring
      have h4 : c * w * k ≤ c * w * P := mul_le_mul_of_nonneg_left (by linarith only [hP1, hln]) hcw.le
      have h5 : w ≤ c * w * P := by
        have h6 := one_le_mul_of_one_le_of_one_le hc (show 1 ≤ P by linarith only [hP1, hln, hk'])
        have h7 := mul_le_mul_of_nonneg_left h6 hw0.le
        linarith only [h7, show w * (c * P) = c * w * P by ring]
      have h6 : y ≤ 52 * (c * w * P) := by
        rw [hy]
        linarith only [h4, h5, show (25 * (c * k) + 1) * (2 * w) = 50 * (c * w * k) + 2 * w by ring]
      have h7 : 0 ≤ (c * (2 + 2 * Real.log q) + 52 * (c * w)) * Real.log (1 / ε) :=
        mul_nonneg (by linarith only [hc0, hcw, hclq]) hle
      rw [← hP]
      push_cast
      linarith only [ha2, hm2, hj2, h2, h6, h7, hz, hP1, hln, hle, hk',
        show (c * (2 + 2 * Real.log q) + 52 * (c * w) + 10) * (P + Real.log (1 / ε)) =
          c * (2 + 2 * Real.log q) * P + 52 * (c * w * P) +
            (c * (2 + 2 * Real.log q) + 52 * (c * w)) * Real.log (1 / ε) + 10 * P + 10 * Real.log (1 / ε) by ring]
    exact_mod_cast h1
  refine ⟨⌈x⌉₊, ⌈y⌉₊, L - (⌈x⌉₊ + ⌈y⌉₊ + 2), by omega, fun t ht => ?_, ?_⟩
  · have ht' : (t : ℝ) ≤ k := by exact_mod_cast ht
    have h1 : g * Real.exp (2 * t - (⌈x⌉₊ : ℝ) / (c * D)) ≤ 1 := by
      have h2 : 2 * k + Real.log g ≤ (⌈x⌉₊ : ℝ) / (c * D) := by
        rw [le_div_iff₀ hcD, mul_comm, ← hx]
        exact ha1
      have h3 : g * Real.exp (2 * t - (⌈x⌉₊ : ℝ) / (c * D)) =
          Real.exp (Real.log g + (2 * t - (⌈x⌉₊ : ℝ) / (c * D))) := by
        rw [Real.exp_add, Real.exp_log hg0]
      rw [h3, ← Real.exp_zero]
      exact Real.exp_le_exp.2 (by linarith only [h2, ht'])
    have h2 := mul_le_mul_of_nonneg_left (excessFloor_le hk) hc0.le
    have h3 := mul_le_mul_of_nonneg_right hm1 (half_pos hv).le
    have h4 : y * (v / 2) = 25 * (c * k) + 1 := by
      rw [hy, show (25 * (c * k) + 1) * (2 * w) * (v / 2) = (25 * (c * k) + 1) * (v * w) by ring, hvw, mul_one]
    rw [← hg]
    linarith only [h1, h2, h3, h4]
  · obtain ⟨i, hi⟩ : ∃ i, i = 1 / ε := ⟨_, rfl⟩
    have hiε : i * ε = 1 := by rw [hi, one_div_mul_cancel hε.ne']
    have hi0 : 0 < i := by
      rw [hi]
      exact one_div_pos.2 hε
    have hX : 0 < 2 * (n : ℝ) ^ 2 * i := mul_pos (mul_pos two_pos (pow_pos hn0 2)) hi0
    obtain ⟨j, hj⟩ : ∃ j, j = L - (⌈x⌉₊ + ⌈y⌉₊ + 2) := ⟨_, rfl⟩
    have hj3 : ((⌈z⌉₊ : ℕ) : ℝ) ≤ j := by exact_mod_cast (by omega : ⌈z⌉₊ ≤ j)
    have h1 : Real.log (2 * (n : ℝ) ^ 2 * i) ≤ 1 / 2 * j := by
      have h2 := Real.log_le_sub_one_of_pos two_pos
      have h3 : Real.log ((n : ℝ) ^ 2) = 2 * Real.log n := by
        rw [Real.log_pow, Nat.cast_ofNat]
      rw [Real.log_mul (mul_pos two_pos (pow_pos hn0 2)).ne' hi0.ne', Real.log_mul two_ne_zero (pow_pos hn0 2).ne', h3]
      rw [← hi] at hz
      linarith only [h2, hz, hj1, hj3]
    have h2 := one_sub_pow_le_one_div (δ := 1 / 2) (N := j) (by norm_num) hX h1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, le_div_iff₀ hX] at h2
    rw [← hj]
    have h3 := mul_le_mul_of_nonneg_right h2 (half_pos hε).le
    have h4 : (1 / 2 : ℝ) ^ j * (2 * (n : ℝ) ^ 2 * i) * (ε / 2) = (1 / 2) ^ j * (n : ℝ) ^ 2 * (i * ε) := by ring
    rw [h4, hiε, mul_one, one_mul] at h3
    exact h3

/-- `step_counts` without the formula for the constant. -/
theorem exists_step_counts {q : ℕ} (hq : 2 ≤ q) {v c : ℝ} (hv : 0 < v) (hc : 1 ≤ c) : ∃ C : ℝ, 0 < C ∧
    ∀ {n k L : ℕ} {D ε : ℝ}, 1 ≤ n → 1 ≤ k → 1 ≤ D → 0 < ε → ε ≤ 1 →
      C * (D * (k + Real.log n) + Real.log (1 / ε)) ≤ L → ∃ a m j : ℕ, L = 1 + (a + (m + (1 + j))) ∧
        (∀ t ≤ k, c * excessFloor k + 2 * n * k * Real.log q * Real.exp (2 * t - a / (c * D)) ≤ m * (v / 2)) ∧
        (1 / 2 : ℝ) ^ j * (n : ℝ) ^ 2 ≤ ε / 2 :=
  ⟨stepCountConst q v c, stepCountConst_pos hq hv hc, fun hn hk hD hε hε1 hL => step_counts hq hv hc hn hk hD hε hε1 hL⟩

/-! ## The criterion for steps -/

/-- **The norm bound for a sequence of steps.** -/
theorem hsN_flatten_le_of_stepHalves {q : ℕ} (hq : 2 ≤ q) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : ∃ C D₀ : ℝ,
    0 < C ∧ 1 ≤ D₀ ∧ ∀ {n k : ℕ} {f : List (Finset (Fin n)) → ℝ} {u : ℕ → ℝ} {D ε : ℝ}
      {Ms : List (List (Edge n))}, 2 ≤ n → 1 ≤ k → D₀ ≤ D → IsSize f → (∀ t, 0 ≤ u t) →
      (∀ t : ℕ, Real.exp D ≤ t → Real.log (2 * t) ≤ D * u t) → (∀ M ∈ Ms, StepHalves q f u v D k M) →
      0 < ε → ε ≤ 1 → C * (D * (k + Real.log n) + Real.log (1 / ε)) ≤ Ms.length →
      ∀ t ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
        Y.PosSemidef → hsN (chanList t 0 α Ms.flatten Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  obtain ⟨c, D₀, hc, hD₀, hflat⟩ := hasExcess_flatten hv
  obtain ⟨C, hC, hcount⟩ := exists_step_counts hq hv hc
  refine ⟨C, D₀, hC, hD₀,
    fun {n k f u D ε Ms} hn hk hD hf hu hlog hMs hε hε1 hlen t ht α _ _ Y hY => ?_⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨a, m, j, hL, h1, h2⟩ := hcount hn1 hk (hD₀.trans hD) hε hε1 hlen
  -- the parts of the circuit
  obtain ⟨I, R₁, e1, hI, hR₁⟩ := exists_append_of_length hL
  obtain ⟨A, R₂, e2, hA, hR₂⟩ := exists_append_of_length hR₁
  obtain ⟨B, R₃, e3, hB, hR₃⟩ := exists_append_of_length hR₂
  obtain ⟨E, J, e4, hE, hJ⟩ := exists_append_of_length hR₃
  obtain ⟨M₀, rfl⟩ := List.length_eq_one_iff.1 hI
  obtain ⟨M₁, rfl⟩ := List.length_eq_one_iff.1 hE
  subst e4 e3 e2 e1
  have hM₀ := hMs M₀ (by simp)
  have hAs : ∀ M ∈ A, StepHalves q f u v D k M := fun M h => hMs M (by simp [h])
  have hBs : ∀ M ∈ B, StepHalves q f u v D k M := fun M h => hMs M (by simp [h])
  have hM₁ := hMs M₁ (by simp)
  have hJs : ∀ M ∈ J, StepHalves q f u v D k M := fun M h => hMs M (by simp [h])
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
  have h3 : HasExcess q f u v D t (A.flatten ++ B.flatten) 0 := by
    have h4 := hflat hq hn1 hD hf hu hlog A hAs t ht
    refine HasExcess.steps hq hn1 hf hu hv ht B hBs _ _ _ h4 le_rfl ?_
    have h5 := h1 t ht
    rw [hA, hB]
    linarith only [h5]
  -- the bound for the average over single sites, which acts trivially
  have hmain : ∀ x : ℝ, 0 < x → hsN (haarCE t 0 α Y) ≤ x → hsN (chanList t 0 α J.flatten W) ≤ (1 + ε) * x := by
    intro x hx hxY
    have h4 : FineBound f t v (Real.log x + 0) W := by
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
    have h9 : v * f (singlesP n) ≤ (n : ℝ) ^ 2 :=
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

/-- **The criterion for steps, one list for each half.** The circuit is `W₀ A₁ ⋯ A_a` followed by the reverse of
`W₁ B₁ ⋯ B_b`. The gates `W₀` at its beginning and `W₁` at its end are arbitrary. The steps `Aᵢ` of the first half are
used forwards. The `Bᵢ` are the steps of the second half read backwards, and they are used in this direction only. -/
theorem isRelativeDesign_of_two_stepLists {q : ℕ} (hq : 2 ≤ q) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : ∃ C D₀ : ℝ,
    0 < C ∧ 1 ≤ D₀ ∧ ∀ {n k : ℕ} {f : List (Finset (Fin n)) → ℝ} {u : ℕ → ℝ} {D ε : ℝ}
      {As Bs : List (List (Edge n))} {W₀ W₁ : List (Edge n)}, 2 ≤ n → 1 ≤ k → D₀ ≤ D → IsSize f → (∀ t, 0 ≤ u t) →
      (∀ t : ℕ, Real.exp D ≤ t → Real.log (2 * t) ≤ D * u t) →
      (∀ M ∈ As, StepHalves q f u v D k M) → (∀ M ∈ Bs, StepHalves q f u v D k M) → 0 < ε → ε ≤ 1 →
      C * (D * (k + Real.log n) + Real.log (1 / ε)) ≤ As.length →
      C * (D * (k + Real.log n) + Real.log (1 / ε)) ≤ Bs.length →
      IsRelativeDesign (circuitLaw q ((W₀ ++ As.flatten) ++ (W₁ ++ Bs.flatten).reverse).get) k ε := by
  obtain ⟨C, D₀, hC, hD₀, h⟩ := hsN_flatten_le_of_stepHalves hq hv hv1
  refine ⟨C, D₀, hC, hD₀,
    fun {n k f u D ε As Bs W₀ W₁} hn hk hD hf hu hlog hAs hBs hε hε1 hlA hlB => ?_⟩
  -- gates at the input change neither the positivity nor the Haar average
  have key : ∀ (Ms : List (List (Edge n))) (X : List (Edge n)), (∀ M ∈ Ms, StepHalves q f u v D k M) →
      C * (D * (k + Real.log n) + Real.log (1 / ε)) ≤ Ms.length → ∀ d ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α]
      (Y : Matrix (PReg n q d 0 × α) (PReg n q d 0 × α) ℂ), Y.PosSemidef →
      hsN (chanList d 0 α (X ++ Ms.flatten) Y) ≤ (1 + ε) * hsN (haarCE d 0 α Y) := by
    intro Ms X hMs hlen d hd α _ _ Y hY
    have h1 := h hn hk hD hf hu hlog hMs hε hε1 hlen d hd α (chanList d 0 α X Y) (posSemidef_chanList d 0 α X hY)
    rw [haarCE_chanList] at h1
    rw [chanList_append]
    exact h1
  refine (isRelativeDesign_circuitLaw_iff (by omega) _ k ε).2
    ((forall_relDesignLe_iff_weakRelLe _ k ε).1 fun d hd => ?_)
  refine relDesignLe_of_hsN (l₁ := W₀ ++ As.flatten) (l₂ := (W₁ ++ Bs.flatten).reverse)
    (by rw [List.ofFn_get]) hε.le fun l hl Y hY => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact key As W₀ hAs hlA d hd _ Y hY
  · rw [List.reverse_reverse]
    exact key Bs W₁ hBs hlB d hd _ Y hY

/-- **The criterion for steps.** `Ms` are the steps of the circuit, and any gates `rest` may follow. -/
theorem isRelativeDesign_of_stepHalves {q : ℕ} (hq : 2 ≤ q) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : ∃ C D₀ : ℝ,
    0 < C ∧ 1 ≤ D₀ ∧ ∀ {n k : ℕ} {f : List (Finset (Fin n)) → ℝ} {u : ℕ → ℝ} {D ε : ℝ}
      {Ms : List (List (Edge n))} {rest : List (Edge n)}, 2 ≤ n → 1 ≤ k → D₀ ≤ D → IsSize f → (∀ t, 0 ≤ u t) →
      (∀ t : ℕ, Real.exp D ≤ t → Real.log (2 * t) ≤ D * u t) →
      (∀ M ∈ Ms, StepHalves q f u v D k M ∧ StepHalves q f u v D k M.reverse) →
      0 < ε → ε ≤ 1 → C * (D * (k + Real.log n) + Real.log (1 / ε)) ≤ Ms.length →
      IsRelativeDesign (circuitLaw q (Ms.flatten ++ rest).get) k ε := by
  obtain ⟨C, D₀, hC, hD₀, h⟩ := isRelativeDesign_of_two_stepLists hq hv hv1
  refine ⟨2 * C + 1, D₀, by linarith only [hC], hD₀,
    fun {n k f u D ε Ms rest} hn hk hD hf hu hlog hMs hε hε1 hlen => ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hle : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  obtain ⟨E, hE⟩ : ∃ E, E = D * (k + Real.log n) + Real.log (1 / ε) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by
    have h1 := one_le_mul_of_one_le_of_one_le (hD₀.trans hD) (show 1 ≤ k + Real.log n by linarith only [hk', hln])
    linarith only [h1, hE, hle]
  rw [← hE] at hlen
  -- the two halves
  obtain ⟨A, B, e, hA, hB⟩ := exists_append_of_length
    (show Ms.length = Ms.length / 2 + (Ms.length - Ms.length / 2) by omega)
  have hhalf : ∀ {x : ℕ}, Ms.length ≤ 2 * x + 1 → C * (D * (k + Real.log n) + Real.log (1 / ε)) ≤ x :=
    fun {x} hx => by
      have h1 : (Ms.length : ℝ) ≤ 2 * x + 1 := by exact_mod_cast hx
      rw [← hE]
      linarith only [h1, hlen, hE1]
  have hAs : ∀ M ∈ A, StepHalves q f u v D k M := fun M hM => (hMs M (by rw [e]; exact List.mem_append_left _ hM)).1
  have hBs : ∀ M ∈ (B.map List.reverse).reverse, StepHalves q f u v D k M := fun M hM => by
    rw [List.mem_reverse, List.mem_map] at hM
    obtain ⟨M', hM', rfl⟩ := hM
    exact (hMs M' (by rw [e]; exact List.mem_append_right _ hM')).2
  have e' : Ms.flatten ++ rest =
      ([] ++ A.flatten) ++ (rest.reverse ++ ((B.map List.reverse).reverse).flatten).reverse := by
    rw [e, List.flatten_append, List.nil_append, List.reverse_append, ← List.reverse_flatten, List.reverse_reverse,
      List.reverse_reverse, List.append_assoc]
  rw [e']
  exact h hn hk hD hf hu hlog hAs hBs hε hε1 (hhalf (by rw [hA]; omega))
    (hhalf (by rw [List.length_reverse, List.length_map, hB]; omega))

/-! ## The criterion for windows -/

/-- The cost `c log (1 + s)` of a group with `s = copyThreshold t` is at least `log (2 t) / D` for `t ≥ e^D`, and then
`s ≥ s₀`, if `D` is large enough. -/
theorem exists_log_le_copyThreshold {c : ℝ} (hc : 0 < c) (s₀ : ℕ) : ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ t : ℕ,
    Real.exp D ≤ t → s₀ ≤ copyThreshold t ∧ Real.log (2 * t) ≤ D * (c * Real.log (1 + copyThreshold t)) := by
  have h8 : 0 < 8 / c := div_pos (by norm_num) hc
  have hs₀ : (0 : ℝ) ≤ ((s₀ : ℝ) + 1) ^ 4 := pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) 4
  refine ⟨1 + 8 / c + ((s₀ : ℝ) + 1) ^ 4, by linarith only [h8, hs₀], fun D hD t ht => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = copyThreshold t := ⟨_, rfl⟩
  rw [← hs]
  -- `t < (s + 1)^4`
  have h1 : t < (s + 1) ^ 4 := by
    have h2 : t < (Nat.sqrt t + 1) * (Nat.sqrt t + 1) := Nat.lt_succ_sqrt t
    have h3 : Nat.sqrt t < (s + 1) * (s + 1) := by
      rw [hs]
      exact Nat.lt_succ_sqrt (Nat.sqrt t)
    have h4 : Nat.sqrt t + 1 ≤ (s + 1) * (s + 1) := h3
    calc t < (Nat.sqrt t + 1) * (Nat.sqrt t + 1) := h2
      _ ≤ ((s + 1) * (s + 1)) * ((s + 1) * (s + 1)) := Nat.mul_le_mul h4 h4
      _ = (s + 1) ^ 4 := by ring
  have h2 : (t : ℝ) ≤ ((s : ℝ) + 1) ^ 4 := by exact_mod_cast h1.le
  have h3 := Real.add_one_le_exp D
  have ht0 : (0 : ℝ) < t := (Real.exp_pos D).trans_le ht
  have hD1 : 1 ≤ D := by linarith only [hD, h8, hs₀]
  constructor
  · -- `(s₀ + 1)^4 < (s + 1)^4`
    by_contra hlt
    have h4 : (s : ℝ) + 1 ≤ (s₀ : ℝ) + 1 := by
      have h5 : (s : ℝ) ≤ s₀ := by exact_mod_cast (not_le.1 hlt).le
      linarith only [h5]
    have h5 := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg s) zero_le_one) h4 4
    linarith only [h2, h3, h5, ht, hD, h8]
  · have hs1 : (0 : ℝ) < (s : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg s) one_pos
    have h4 : Real.log t ≤ 4 * Real.log (1 + s) := by
      have h5 := Real.log_le_log ht0 h2
      rw [Real.log_pow, Nat.cast_ofNat, add_comm (s : ℝ) 1] at h5
      exact h5
    have h5 : D ≤ Real.log t := (Real.le_log_iff_exp_le ht0).2 ht
    have h6 : Real.log (2 * t) = Real.log 2 + Real.log t := Real.log_mul two_ne_zero ht0.ne'
    have h7 := Real.log_le_sub_one_of_pos two_pos
    have h9 : 8 ≤ D * c := by
      have h10 := mul_le_mul_of_nonneg_right (show 8 / c ≤ D by linarith only [hD, hs₀]) hc.le
      rwa [div_mul_cancel₀ _ hc.ne'] at h10
    have h10 := mul_le_mul_of_nonneg_right h9 (show 0 ≤ Real.log (1 + s) by linarith only [h4, h5, hD1])
    linarith only [h4, h5, h6, h7, h10, hD1, show D * (c * Real.log (1 + s)) = D * c * Real.log (1 + s) by ring]

/-! ### Windows with gates between them -/

/-- `M` consists of a list of the class `W` with one list of the class `V` before it and one after it. -/
def Padded {n : ℕ} (V W : List (Edge n) → Prop) (M : List (Edge n)) : Prop :=
  ∃ E B E' : List (Edge n), V E ∧ W B ∧ V E' ∧ M = E ++ (B ++ E')

/-- **The conditions on a class `W` of windows with gate lists of a class `V` between them.** Both classes contain with
every list the reversed list, and `V` contains the empty list. Every window touches every site. One window makes groups
for every threshold `s ≥ s₀`, where a group costs `c log (1 + s)`. Small weights decay exponentially in the number of
windows, also if every window has gates of the class `V` before and after it. Groups are made by the windows alone:
for a window with gates before it nothing is assumed. For `V = {[]}` this is `WindowLaw` (`WindowLaw.padded`). -/
structure PaddedWindowLaw {n : ℕ} (q : ℕ) (V W : List (Edge n) → Prop) (f : List (Finset (Fin n)) → ℝ)
    (a₀ K ζ v c : ℝ) (s₀ : ℕ) : Prop where
  nil_pad : V []
  reverse_pad : ∀ E, V E → V E.reverse
  reverse : ∀ B, W B → W B.reverse
  touches : ∀ B, W B → ∀ x, ∃ e ∈ B, e.1.1 = x ∨ e.1.2 = x
  makesGroups : ∀ B, W B → ∀ s : ℕ, s₀ ≤ s → MakesGroups q f s (c * Real.log (1 + s)) v a₀ B
  fineDecay : ∀ Ws : List (List (Edge n)), (∀ M ∈ Ws, Padded V W M) → FineDecay q f a₀ K ζ Ws

/-- `WindowLaw` is the case in which there are no gates between the windows. -/
theorem WindowLaw.padded {n q : ℕ} {W : List (Edge n) → Prop} {f : List (Finset (Fin n)) → ℝ} {a₀ K ζ v c : ℝ}
    {s₀ : ℕ} (hW : WindowLaw q W f a₀ K ζ v c s₀) : PaddedWindowLaw q (fun E => E = []) W f a₀ K ζ v c s₀ where
  nil_pad := rfl
  reverse_pad := by
    intro E hE
    have h : E = [] := hE
    rw [h]
    exact List.reverse_nil
  reverse := hW.reverse
  touches := hW.touches
  makesGroups := hW.makesGroups
  fineDecay Ws hWs := hW.fineDecay Ws fun M hM => by
    obtain ⟨E, B, E', hE, hB, hE', h⟩ := hWs M hM
    have h1 : E = [] := hE
    have h2 : E' = [] := hE'
    rw [h, h1, h2, List.nil_append, List.append_nil]
    exact hB

/-- **A bounded number of windows with gates behind them is a step.** The step is `B₁ E₁ B₂ E₂ ⋯` with windows `Bᵢ` and
`Eᵢ` of the class `V`. The first window `B₁` makes groups. In the rest, which is cut into `E₁ B₂ E₂`, `B₃ E₃`, and so
on, the weight of the blocks decays. -/
theorem stepHalves_of_paddedLaw {a₀ K ζ v c : ℝ} (ha₀ : 0 < a₀) (hK : 1 ≤ K) (hζ : 0 ≤ ζ) (hζ1 : ζ < 1) (hv : 0 < v)
    (hva : v ≤ a₀) (hc : 0 < c) (s₀ : ℕ) : ∃ (r : ℕ) (D₀ : ℝ), 1 ≤ D₀ ∧ ∀ {n q k : ℕ}
      {V W : List (Edge n) → Prop} {f : List (Finset (Fin n)) → ℝ} {D : ℝ}
      {Ps : List (List (Edge n) × List (Edge n))}, 1 ≤ n → D₀ ≤ D → IsSize f →
      PaddedWindowLaw q V W f a₀ K ζ v c s₀ → (∀ p ∈ Ps, W p.1 ∧ V p.2) → Ps.length = r + 1 →
      StepHalves q f (fun t => c * Real.log (1 + copyThreshold t)) v D k (Ps.map fun p => p.1 ++ p.2).flatten := by
  obtain ⟨D₀, hD₀, hthr⟩ := exists_log_le_copyThreshold hc s₀
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show 0 < v / (2 * a₀ * K) from
    div_pos hv (mul_pos (mul_pos two_pos ha₀) hK0)) hζ1
  -- after `r + 1` windows the weight `a₀` is at most `v / 2`
  have hr1 : K * ζ ^ (r + 1) * a₀ ≤ v / 2 := by
    have h1 := (lt_div_iff₀ (mul_pos (mul_pos two_pos ha₀) hK0)).1 hr
    have h2 : ζ ^ (r + 1) ≤ ζ ^ r := pow_le_pow_of_le_one hζ hζ1.le (Nat.le_succ r)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK0.le) ha₀.le
    linarith only [h1, h3, show ζ ^ r * (2 * a₀ * K) = 2 * (K * ζ ^ r * a₀) by ring]
  have hr2 : K * ζ ^ (r + 1 + 1) ≤ 1 / 2 := by
    have h1 : K * ζ ^ (r + 1) ≤ 1 / 2 := by
      refine le_of_mul_le_mul_right (hr1.trans ?_) ha₀
      linarith only [hva]
    have h2 : ζ ^ (r + 1 + 1) ≤ ζ ^ (r + 1) := pow_le_pow_of_le_one hζ hζ1.le (Nat.le_succ (r + 1))
    exact (mul_le_mul_of_nonneg_left h2 hK0.le).trans h1
  refine ⟨r + 1, D₀, hD₀, fun {n q k V W f D Ps} hn hD hf hW hPs hlen => ?_⟩
  have hlen' := hlen
  obtain ⟨⟨B, E⟩, Ps', rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  rw [List.length_cons] at hlen
  obtain ⟨⟨B', E'⟩, Rs, rfl⟩ := List.exists_cons_of_length_eq_add_one (Nat.succ.inj hlen)
  rw [List.length_cons] at hlen
  obtain ⟨hB, hE⟩ : W B ∧ V E := hPs (B, E) List.mem_cons_self
  obtain ⟨hB', hE'⟩ : W B' ∧ V E' := hPs (B', E') (List.mem_cons_of_mem _ List.mem_cons_self)
  have hpad : ∀ p ∈ (B, E) :: (B', E') :: Rs, Padded V W (p.1 ++ p.2) := fun p hp =>
    ⟨[], p.1, p.2, hW.nil_pad, (hPs p hp).1, (hPs p hp).2, (List.nil_append _).symm⟩
  -- the first window, and the rest cut into windows with gates around them
  have hsplit : (((B, E) :: (B', E') :: Rs).map fun p => p.1 ++ p.2).flatten =
      B ++ ((E ++ (B' ++ E')) :: Rs.map fun p => p.1 ++ p.2).flatten := by
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
  have hrest : ∀ M ∈ (E ++ (B' ++ E')) :: Rs.map fun p => p.1 ++ p.2, Padded V W M := by
    intro M hM
    rcases List.mem_cons.1 hM with h | h
    · exact ⟨E, B', E', hE, hB', hE', h⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact hpad p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
  have hrl : ((E ++ (B' ++ E')) :: Rs.map fun p => p.1 ++ p.2).length = r + 1 := by
    rw [List.length_cons, List.length_map]
    omega
  -- all groups are made in the first window
  have hmake : ∀ (t : ℕ), Real.exp D ≤ t → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), Y.PosSemidef → SiteInvariant t α Y → ∀ b : ℝ,
      GroupBound f (copyThreshold t) t (c * Real.log (1 + copyThreshold t)) v b Y →
        FineBound f t (v / 2) b (chanList t 0 α (((B, E) :: (B', E') :: Rs).map fun p => p.1 ++ p.2).flatten Y) := by
    intro t ht α _ _ Y hY hs b hb
    have h1 := hW.makesGroups B hB (copyThreshold t) (hthr D hD t ht).1 t α Y hY hs b hb
    have h2 := hW.fineDecay _ hrest t α (chanList t 0 α B Y) b a₀ ha₀.le le_rfl h1
    rw [hrl] at h2
    rw [hsplit, chanList_append]
    exact h2.mono_weight hf hr1
  refine ⟨fun x => ?_, fun t _ ht α _ _ Y hY hs b hb => ?_, fun t _ ht α _ _ Y hY hs b hb => ?_,
    fun t _ α _ _ Y _ _ b w hw hwv hb => ?_⟩
  · obtain ⟨e, he, hx⟩ := hW.touches B hB x
    exact ⟨e, by rw [hsplit]; exact List.mem_append_left _ he, hx⟩
  · have h1 : (0 : ℝ) ≤ c * Real.log (1 + copyThreshold t) :=
      mul_nonneg hc.le (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    exact (hmake t ht α Y hY hs b hb).groupBound hn _ (div_nonneg h1 zero_le_two)
  · exact (hmake t ht α Y hY hs b hb).mono_weight hf (half_le_self hv.le)
  · have h1 := hW.fineDecay (((B, E) :: (B', E') :: Rs).map fun p => p.1 ++ p.2) (fun M hM => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hM
      exact hpad p hp) t α Y b w hw.le (hwv.trans hva) hb
    rw [List.length_map, hlen'] at h1
    refine h1.mono_weight hf ?_
    have h2 := mul_le_mul_of_nonneg_right hr2 hw.le
    linarith only [h2]

/-- **A bounded number of windows is a step.** The first window makes groups, and in the other `r` windows the weight of
the blocks decays. -/
theorem stepHalves_of_windowLaw {a₀ K ζ v c : ℝ} (ha₀ : 0 < a₀) (hK : 1 ≤ K) (hζ : 0 ≤ ζ) (hζ1 : ζ < 1) (hv : 0 < v)
    (hva : v ≤ a₀) (hc : 0 < c) (s₀ : ℕ) : ∃ (r : ℕ) (D₀ : ℝ), 1 ≤ D₀ ∧ ∀ {n q k : ℕ} {W : List (Edge n) → Prop}
      {f : List (Finset (Fin n)) → ℝ} {D : ℝ} {Ws : List (List (Edge n))}, 1 ≤ n → D₀ ≤ D → IsSize f →
      WindowLaw q W f a₀ K ζ v c s₀ → (∀ B ∈ Ws, W B) → Ws.length = r + 1 →
      StepHalves q f (fun t => c * Real.log (1 + copyThreshold t)) v D k Ws.flatten := by
  obtain ⟨r, D₀, hD₀, h⟩ := stepHalves_of_paddedLaw ha₀ hK hζ hζ1 hv hva hc s₀
  refine ⟨r, D₀, hD₀, fun {n q k W f D Ws} hn hD hf hW hWs hlen => ?_⟩
  have h1 := h (k := k) (Ps := Ws.map fun B => (B, ([] : List (Edge n)))) hn hD hf hW.padded (fun p hp => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hp
    exact ⟨hWs B hB, rfl⟩) (by rw [List.length_map, hlen])
  rwa [map_pair_nil] at h1

/-- **The criterion for windows with gates between them.** The circuit is `E₀ B₁ E₁ ⋯ B_T E_T` with arbitrary gates
`E₀`, windows `Bᵢ` of a class `W` and gate lists `Eᵢ`, `i ≥ 1`, of a class `V`, where `V` and `W` satisfy
`PaddedWindowLaw`. Then `T ≥ C (k + log n + log (1/ε))` windows form a weak `k`-design with relative error `ε`. -/
theorem isRelativeDesign_of_paddedLaw {q : ℕ} (hq : 2 ≤ q) {a₀ K ζ v c : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ 1) (hK : 1 ≤ K)
    (hζ : 0 ≤ ζ) (hζ1 : ζ < 1) (hv : 0 < v) (hva : v ≤ a₀) (hc : 0 < c) (s₀ : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ}
      {V W : List (Edge n) → Prop} {f : List (Finset (Fin n)) → ℝ} {E₀ : List (Edge n)}
      {Ps : List (List (Edge n) × List (Edge n))} {ε : ℝ}, 2 ≤ n → 1 ≤ k → IsSize f →
      PaddedWindowLaw q V W f a₀ K ζ v c s₀ → (∀ p ∈ Ps, W p.1 ∧ V p.2) → 0 < ε → ε ≤ 1 →
      C * (k + Real.log n + Real.log (1 / ε)) ≤ Ps.length →
      IsRelativeDesign (circuitLaw q (E₀ ++ (Ps.map fun p => p.1 ++ p.2).flatten).get) k ε := by
  obtain ⟨r, D₁, hD₁, hstep⟩ := stepHalves_of_paddedLaw ha₀ hK hζ hζ1 hv hva hc s₀
  obtain ⟨D₂, hD₂, hthr⟩ := exists_log_le_copyThreshold hc s₀
  obtain ⟨C, D₃, hC, hD₃, hcrit⟩ := isRelativeDesign_of_two_stepLists hq hv (hva.trans ha₁)
  obtain ⟨D, hD⟩ : ∃ D, D = D₁ + D₂ + D₃ := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by linarith only [hD, hD₁, hD₂, hD₃]
  have hCD : 0 < C * D := mul_pos hC (zero_lt_one.trans_le hD1)
  have hr0 : (0 : ℝ) < (r : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg r) one_pos
  refine ⟨2 * ((r : ℝ) + 1) * (C * D + 1), mul_pos (mul_pos two_pos hr0) (by linarith only [hCD]),
    fun {n k V W f E₀ Ps ε} hn hk hf hW hPs hε hε1 hlen => ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hle : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  obtain ⟨E, hE⟩ : ∃ E, E = k + Real.log n + Real.log (1 / ε) := ⟨_, rfl⟩
  rw [← hE] at hlen
  have hE1 : 1 ≤ E := by linarith only [hE, hk', hln, hle]
  -- half of the windows, cut into steps of `r + 1` windows; the windows left over come first
  have hcut : ∀ Qs : List (List (Edge n) × List (Edge n)), (∀ p ∈ Qs, W p.1 ∧ V p.2) →
      Ps.length ≤ 2 * Qs.length + 1 → ∃ (X : List (Edge n)) (Ms : List (List (Edge n))),
        (Qs.map fun p => p.1 ++ p.2).flatten = X ++ Ms.flatten ∧
        (∀ M ∈ Ms, StepHalves q f (fun t => c * Real.log (1 + copyThreshold t)) v D k M) ∧
        C * (D * (k + Real.log n) + Real.log (1 / ε)) ≤ Ms.length := by
    intro Qs hQs hQl
    obtain ⟨rest, Ls, e, hLs, hL⟩ := exists_append_flatten (r + 1) (Qs.length / (r + 1)) Qs (Nat.div_mul_le_self _ _)
    have hmem : ∀ L ∈ Ls, ∀ p ∈ L, W p.1 ∧ V p.2 := fun L h p hp => hQs p (by
      rw [e]
      exact List.mem_append_right _ (List.mem_flatten.2 ⟨L, h, hp⟩))
    refine ⟨(rest.map fun p => p.1 ++ p.2).flatten, Ls.map fun L => (L.map fun p => p.1 ++ p.2).flatten, ?_,
      fun M hM => ?_, ?_⟩
    · rw [e, List.map_append, List.flatten_append, flatten_map_flatten]
    · obtain ⟨L, h, rfl⟩ := List.mem_map.1 hM
      exact hstep (by omega) (by linarith only [hD, hD₂, hD₃]) hf hW (hmem L h) (hL L h)
    · -- the number of steps
      rw [List.length_map, hLs]
      obtain ⟨m, hm⟩ : ∃ m, m = Qs.length / (r + 1) := ⟨_, rfl⟩
      rw [← hm]
      have h1 : Qs.length < (m + 1) * (r + 1) := by
        rw [hm]
        exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (Nat.succ_pos r)
      have h2 : (Ps.length : ℝ) ≤ 2 * (((m : ℝ) + 1) * ((r : ℝ) + 1)) := by
        exact_mod_cast (by omega : Ps.length ≤ 2 * ((m + 1) * (r + 1)))
      have h3 : (C * D + 1) * E ≤ (m : ℝ) + 1 := by
        refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hr0)
        linarith only [hlen, h2,
          show 2 * ((r : ℝ) + 1) * ((C * D + 1) * E) = 2 * ((r : ℝ) + 1) * (C * D + 1) * E by ring,
          show 2 * ((r : ℝ) + 1) * ((m : ℝ) + 1) = 2 * (((m : ℝ) + 1) * ((r : ℝ) + 1)) by ring]
      have h4 : D * (k + Real.log n) + Real.log (1 / ε) ≤ D * E := by
        have h5 := le_mul_of_one_le_left hle hD1
        rw [hE]
        linarith only [h5]
      have h5 := mul_le_mul_of_nonneg_left h4 hC.le
      linarith only [h3, h5, hE1]
  -- the two halves; the second one is reversed before it is cut into steps
  obtain ⟨A, B, e, hA, hB⟩ := exists_append_of_length
    (show Ps.length = Ps.length / 2 + (Ps.length - Ps.length / 2) by omega)
  obtain ⟨X, As, e1, hAs, hAl⟩ := hcut A (fun p hp => hPs p (by rw [e]; exact List.mem_append_left _ hp))
    (by rw [hA]; omega)
  obtain ⟨Y, Qs, hQs, hQl, e2⟩ := exists_reverse_pairs hW.reverse_pad hW.reverse B
    (fun p hp => hPs p (by rw [e]; exact List.mem_append_right _ hp)) [] hW.nil_pad
  obtain ⟨Z, Bs, e3, hBs, hBl⟩ := hcut Qs hQs (by rw [hQl, hB]; omega)
  have e4 : (B.map fun p => p.1 ++ p.2).flatten = ((Y ++ Z) ++ Bs.flatten).reverse := by
    rw [List.append_assoc, ← e3, ← e2, List.append_nil, List.reverse_reverse]
  have e5 : E₀ ++ (Ps.map fun p => p.1 ++ p.2).flatten =
      ((E₀ ++ X) ++ As.flatten) ++ ((Y ++ Z) ++ Bs.flatten).reverse := by
    rw [e, List.map_append, List.flatten_append, e1, e4]
    simp only [List.append_assoc]
  rw [e5]
  exact hcrit (u := fun t => c * Real.log (1 + copyThreshold t)) (D := D) hn hk (by linarith only [hD, hD₁, hD₂]) hf
    (fun t => mul_nonneg hc.le (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))))
    (fun t ht => (hthr D (by linarith only [hD, hD₁, hD₃]) t ht).2) hAs hBs hε hε1 hAl hBl

/-- **The criterion for windows.** Let every window of the circuit belong to a class `W` with `WindowLaw`: one window
makes groups of low degree out of the averages over blocks, and small weights decay exponentially in the number of
windows. Then `C (k + log n + log (1/ε))` windows form a weak `k`-design with relative error `ε`. -/
theorem isRelativeDesign_of_windowLaw {q : ℕ} (hq : 2 ≤ q) {a₀ K ζ v c : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ 1) (hK : 1 ≤ K)
    (hζ : 0 ≤ ζ) (hζ1 : ζ < 1) (hv : 0 < v) (hva : v ≤ a₀) (hc : 0 < c) (s₀ : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ}
      {W : List (Edge n) → Prop} {f : List (Finset (Fin n)) → ℝ} {Ws : List (List (Edge n))} {ε : ℝ}, 2 ≤ n →
      1 ≤ k → IsSize f → WindowLaw q W f a₀ K ζ v c s₀ → (∀ B ∈ Ws, W B) → 0 < ε → ε ≤ 1 →
      C * (k + Real.log n + Real.log (1 / ε)) ≤ Ws.length →
      IsRelativeDesign (circuitLaw q Ws.flatten.get) k ε := by
  obtain ⟨C, hC, h⟩ := isRelativeDesign_of_paddedLaw hq ha₀ ha₁ hK hζ hζ1 hv hva hc s₀
  refine ⟨C, hC, fun {n k W f Ws ε} hn hk hf hW hWs hε hε1 hlen => ?_⟩
  have h1 := h (k := k) (E₀ := []) (Ps := Ws.map fun B => (B, ([] : List (Edge n)))) hn hk hf hW.padded
    (fun p hp => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hp
      exact ⟨hWs B hB, rfl⟩) hε hε1 (by rw [List.length_map]; exact hlen)
  rwa [map_pair_nil, List.nil_append] at h1

end StrongKDesign

end

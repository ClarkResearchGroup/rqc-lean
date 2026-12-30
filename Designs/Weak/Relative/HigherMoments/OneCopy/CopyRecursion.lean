import Designs.Weak.Relative.HigherMoments.Merging.InitialCost
import Designs.Weak.Relative.HigherMoments.OneCopy.RemoveCopy

/-!
# Every step gains or removes a copy

Part A of the plan, first half. `HasExcess q f u v D t X B` says that after the gates `X` the squared norm is at most
`exp (B + weight)` times that of the Haar average, for `t` copies. This file bounds `B` by a recursion in the number
of steps and in the number of copies.

## Main results

* `hasExcess_nil`: before the first step `B = 2 n k log q`.
* `HasExcess.fineBound`: one more step replaces the weight of a state by `v f(blocks)`, for the averages alone.
* **`hasExcess_step_large`**, `hasExcess_step_small`: for every number `z > 0`, one step lowers `B` by `z / 2`, or by
  a large multiple of `z`, or removes a copy and raises `B` by at most `C D z`, or `B` is already of order
  `k^(1/4) log² k`. The number `z` is free, and in the solution it is a fixed fraction of the part of `B` that decays.
* **`hasExcess_flatten`**: after `l` steps `B ≤ C k^(1/4) log² k + 2 n k log q · exp (2 t - l / (C D))`. So `B` is of
  this first order after `C D (k + log n)` steps.

**Proof idea.** Let `Z` be the weight of a state. If `Z ≥ z`, the step halves it (`StepHalves.halve`). If `Z < z`,
there are at most `C z` blocks and `C D z / log (2 t)` groups, or one group and fewer than `log t` blocks. In the
first case `hsN_groupCE_le_or_exists_dropCopyAt` with `Λ = √t z` either gains `√t z` or removes a copy at the price
`C D z`; `StepHalves.regroup` makes the groups that are needed for the next step. In the second case the low degree of
the whole system bounds the norm directly (`hsN_lowDegree_partCE_le`). For fewer than `e^D` copies there are no
groups, and a copy is removed with `hsN_partCE_succ_le` at the price `(2 log t) · blocks ≤ C D z`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Real numbers -/

/-- The value of the excess that a state with one group and few blocks can have, up to a constant. -/
def excessFloor (k : ℕ) : ℝ := (k : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log k) ^ 2

/-- The fourth root `r` of a number `x ≥ 1`. -/
theorem exists_fourth_root {x : ℝ} (hx : 1 ≤ x) : ∃ r : ℝ, r = Real.sqrt (Real.sqrt x) ∧ 1 ≤ r ∧
    r ^ 2 = Real.sqrt x ∧ r ^ 4 = x ∧ Real.log x ≤ 4 * r := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (Real.sqrt x) := ⟨_, rfl⟩
  have h2 : r ^ 2 = Real.sqrt x := by rw [hr, Real.sq_sqrt (Real.sqrt_nonneg x)]
  have h4 : r ^ 4 = x := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, h2, Real.sq_sqrt (zero_le_one.trans hx)]
  have h1 : 1 ≤ r := by
    rw [hr]
    refine Real.le_sqrt_of_sq_le ?_
    rw [one_pow]
    refine Real.le_sqrt_of_sq_le ?_
    rw [one_pow]
    exact hx
  refine ⟨r, hr, h1, h2, h4, ?_⟩
  have h5 : Real.log x = 4 * Real.log r := by
    rw [← h4, Real.log_pow]
    norm_num
  have h6 := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)
  linarith only [h5, h6]

theorem excessFloor_eq (k : ℕ) : excessFloor k = Real.sqrt (Real.sqrt k) * (1 + Real.log k) ^ 2 := by
  have h : (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
  rw [excessFloor, h, Real.rpow_mul (Nat.cast_nonneg k), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

theorem excessFloor_nonneg (k : ℕ) : 0 ≤ excessFloor k := by
  rw [excessFloor_eq]
  exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

theorem excessFloor_le {k : ℕ} (hk : 1 ≤ k) : excessFloor k ≤ 25 * k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨r, hr, h1, -, h4, hl⟩ := exists_fourth_root hk'
  have hl0 := Real.log_nonneg hk'
  have h0 : 0 ≤ r := zero_le_one.trans h1
  rw [excessFloor_eq, ← hr]
  have h5 : (1 + Real.log k) ^ 2 ≤ (5 * r) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hl0]) (by linarith only [h1, hl]) 2
  have h6 : r ^ 3 ≤ r ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  calc r * (1 + Real.log k) ^ 2 ≤ r * (5 * r) ^ 2 := mul_le_mul_of_nonneg_left h5 h0
    _ = 25 * r ^ 3 := by ring
    _ ≤ 25 * r ^ 4 := mul_le_mul_of_nonneg_left h6 (by norm_num)
    _ = 25 * k := by rw [h4]

theorem copyThreshold_le_sqrt (t : ℕ) : (copyThreshold t : ℝ) ≤ Real.sqrt (Real.sqrt t) := by
  have h1 : ∀ m : ℕ, ((Nat.sqrt m : ℕ) : ℝ) ≤ Real.sqrt m := fun m => by
    refine Real.le_sqrt_of_sq_le ?_
    have h : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
    rw [pow_two]
    exact_mod_cast h
  exact (h1 (Nat.sqrt t)).trans (Real.sqrt_le_sqrt (h1 t))

theorem one_le_copyThreshold {t : ℕ} (ht : 1 ≤ t) : 1 ≤ copyThreshold t := by
  have h1 : 0 < Nat.sqrt t := Nat.sqrt_pos.2 ht
  have h2 : 0 < Nat.sqrt (Nat.sqrt t) := Nat.sqrt_pos.2 h1
  exact h2

theorem copyThreshold_le_self (t : ℕ) : copyThreshold t ≤ t :=
  (Nat.sqrt_le_self (Nat.sqrt t)).trans (Nat.sqrt_le_self t)

theorem copyThreshold_mul_log_le {t : ℕ} (ht : 1 ≤ t) :
    (copyThreshold t : ℝ) * Real.log t ≤ 4 * Real.sqrt t := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨r, hr, h1, h2, -, hl⟩ := exists_fourth_root ht'
  have h3 := copyThreshold_le_sqrt t
  rw [← hr] at h3
  have h4 := mul_le_mul h3 hl (Real.log_nonneg ht') (zero_le_one.trans h1)
  rw [← h2]
  linarith only [h4, pow_two r, show r * (4 * r) = 4 * (r * r) by ring]

/-- If `x ≤ e^a y` and `y ≤ e^c` with `a + c ≤ d`, then `x ≤ e^d`. -/
theorem le_exp_of_le_mul {x y a c d : ℝ} (h1 : x ≤ Real.exp a * y) (h2 : y ≤ Real.exp c) (h3 : a + c ≤ d) :
    x ≤ Real.exp d := by
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos a).le).trans ?_)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 h3

/-- **The choice of `z` in one step of the recursion.** Let `h` be the part of the excess that decays, after the step.
Before the step it was `h e^ν`, `ν = 1 / (8 K D)`, and for one copy less it was `h e^(ν - 2)`. -/
theorem exists_step_size {K D h : ℝ} (hK : 1 ≤ K) (hD : 1 ≤ D) (hh : 0 < h) : ∃ z : ℝ, 0 < z ∧
    h * Real.exp (1 / (8 * K * D)) - z / 2 ≤ h ∧ (∀ r : ℝ, 1 / 2 ≤ r → h * Real.exp (1 / (8 * K * D)) - r * z ≤ h) ∧
      h * Real.exp (1 / (8 * K * D) - 2) + K * D * z ≤ h := by
  have hKD : 1 ≤ K * D := one_le_mul_of_one_le_of_one_le hK hD
  obtain ⟨ν, hν⟩ : ∃ ν, ν = 1 / (8 * K * D) := ⟨_, rfl⟩
  have hν1 : K * D * ν = 1 / 8 := by
    have h0 : 8 * K * D ≠ 0 := by
      have h1 : 0 < 8 * K * D := by linarith only [hKD]
      exact h1.ne'
    rw [hν, mul_one_div, div_eq_div_iff h0 (by norm_num)]
    ring
  have hν0 : 0 < ν := by
    rw [hν]
    have : 0 < 8 * K * D := by linarith only [hKD]
    exact one_div_pos.2 this
  have hν2 : ν ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_right hKD hν0.le
    linarith only [h1, hν1]
  rw [← hν]
  obtain ⟨g, hg⟩ : ∃ g, g = Real.exp ν - 1 := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    have h1 := Real.add_one_le_exp ν
    linarith only [h1, hg, hν0]
  have hg1 : g ≤ 2 * ν := by
    have h1 := (le_abs_self _).trans (Real.abs_exp_sub_one_le (x := ν)
      (by rw [abs_of_pos hν0]; linarith only [hν2]))
    rw [abs_of_pos hν0] at h1
    rw [hg]
    exact h1
  have hz : 0 < 2 * g * h := mul_pos (mul_pos two_pos hg0) hh
  have he : h * Real.exp ν = h + g * h := by
    rw [hg]
    ring
  have h1 : h * Real.exp ν - 2 * g * h / 2 ≤ h := by linarith only [he]
  refine ⟨2 * g * h, hz, h1, fun r hr => ?_, ?_⟩
  · have h2 := mul_le_mul_of_nonneg_right hr hz.le
    linarith only [h1, h2]
  · have h2 : Real.exp (ν - 2) ≤ 1 / 2 := by
      have h3 : Real.exp (ν - 2) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith only [hν2])
      have h4 : Real.exp (-1) * Real.exp 1 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (-1)).le
      linarith only [h3, h4, h5]
    have h3 := mul_le_mul_of_nonneg_left h2 hh.le
    have h4 : K * D * (2 * g * h) ≤ h / 2 := by
      have h5 := mul_le_mul_of_nonneg_left hg1 (mul_nonneg (zero_le_one.trans hKD) hh.le)
      have h6 : K * D * h * (2 * ν) = h / 4 := by
        rw [show K * D * h * (2 * ν) = 2 * h * (K * D * ν) by ring, hν1]
        ring
      linarith only [h5, h6, show K * D * (2 * g * h) = 2 * (K * D * h * g) by ring]
    linarith only [h3, h4]

/-! ## States with few blocks or one group -/

section Facts

variable {n q t : ℕ} {f : List (Finset (Fin n)) → ℝ} {α : Type} [Fintype α] [DecidableEq α]

/-- A partition of size smaller than `1` has one block. -/
theorem hsN_partCE_le_of_lt_one (hq : 2 ≤ q) (hf : IsSize f) {P : List (Finset (Fin n))} (hP : ValidP P)
    (h : f P < 1) {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hZ : Z.PosSemidef) :
    hsN (partCE t α P Z) ≤ hsN (haarCE t 0 α Z) := by
  have h1 : (nBlocks P : ℝ) < 2 := by linarith only [hf.nBlocks_le P hP, h]
  have h2 : nBlocks P < 2 := by exact_mod_cast h1
  have h3 := hsN_partCE_le α hq (le_refl t) hP hZ
  rwa [show nBlocks P - 1 = 0 by omega, pow_zero, one_mul] at h3

/-- The projections to all groups give a norm at most that of the projection to one of them. -/
theorem hsN_groupCE_le_of_mem (s : ℕ) (S : GroupState n) {g : Finset (Fin n)} (hg : g ∈ S.groups)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN (groupCE s t α S Y) ≤ hsN (regionLow s t g α (partCE t α S.blocks Y)) := by
  have hE : ∀ A ∈ S.groups, Rqc.IsHSProjection (regionLow (q := q) s t A α) := fun _ _ => isHSProjection_regionLow
  have hc : ∀ A ∈ S.groups, ∀ B ∈ S.groups, ∀ X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
      regionLow s t A α (regionLow s t B α X) = regionLow s t B α (regionLow s t A α X) := by
    intro A hA B hB X
    rcases eq_or_ne A B with h | h
    · rw [h]
    · exact regionLow_regionLow_comm (Or.inr (S.validP_groups.disjoint_of_ne hB hA h.symm)) X
  have hL := Rqc.isHSProjection_listComp hE hc
  exact hL.hsN_le_of_range (hE g hg)
    (fun X => (Rqc.listComp_eq_self_iff hE hc _).1 (hL.idem X) g hg) (partCE t α S.blocks Y)

/-- **One group.** If there is one group, then the operator has degree at most `s` on the whole system, and the norm is
bounded by that of the Haar average. -/
theorem hsN_groupCE_le_of_one_group (hq : 1 ≤ q) (hn : 1 ≤ n) {s : ℕ} (hs : 1 ≤ s) (S : GroupState n)
    (hS : nBlocks S.groups ≤ 1) {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hZ : Z.PosSemidef) :
    hsN (groupCE s t α S Z) ≤
      ((2 * t + 1 : ℕ) : ℝ) ^ ((2 * nBlocks S.blocks + 8) * s) * hsN (haarCE t 0 α Z) := by
  obtain ⟨g, hg, h0⟩ := S.validP_groups.2 ⟨0, hn⟩
  have hu : g = Finset.univ := by
    refine Finset.eq_univ_iff_forall.2 fun x => ?_
    obtain ⟨g', hg', hx⟩ := S.validP_groups.2 x
    rw [← S.validP_groups.card_blocks] at hS
    have h1 := Finset.card_le_one.1 hS g
      (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hg, Finset.ne_empty_of_mem h0⟩) g'
      (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hg', Finset.ne_empty_of_mem hx⟩)
    rw [h1]
    exact hx
  have hB : BlockCover (Finset.univ : Finset (Fin n)) S.blocks :=
    ⟨S.validP_blocks.1, fun x => ⟨fun _ => S.validP_blocks.2 x, fun _ => Finset.mem_univ x⟩⟩
  rw [haarCE_eq_regionCE_univ]
  refine (hsN_groupCE_le_of_mem s S hg Z).trans ?_
  rw [hu]
  exact hsN_lowDegree_partCE_le hq hs hB (le_refl t) hZ

/-- For the first copy no exchange of copies is needed. -/
theorem dropCopyAt_zero (Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    dropCopyAt t α 0 Y = dropCopy t α Y := by
  have h : swapCopies (n := n) (q := q) (t + 1) α 0 0 = Equiv.refl _ := by
    unfold swapCopies
    rw [Equiv.swap_self]
    rfl
  unfold dropCopyAt
  rw [h, Equiv.coe_refl, Matrix.submatrix_id_id]

end Facts

/-! ## The start, and one more step -/

section

variable {n q k : ℕ} {f : List (Finset (Fin n)) → ℝ} {u : ℕ → ℝ} {v D : ℝ}

theorem HasExcess.mono {t : ℕ} {X : List (Edge n)} {B B' : ℝ} (h : B ≤ B') (hX : HasExcess q f u v D t X B) :
    HasExcess q f u v D t X B' := by
  intro α _ _ Y hY hs b hb
  obtain ⟨h1, h2⟩ := hX α Y hY hs b hb
  refine ⟨fun hD S => (h1 hD S).trans (Real.exp_le_exp.2 ?_), fun hD P hP => (h2 hD P hP).trans (Real.exp_le_exp.2 ?_)⟩
  · linarith only [h]
  · linarith only [h]

/-- A bound for the averages over blocks without a weight gives a bound for the excess. -/
theorem hasExcess_of_partCE_le (hn : 1 ≤ n) (hf : IsSize f) (hu : ∀ t, 0 ≤ u t) (hv : 0 ≤ v) {t : ℕ}
    {X : List (Edge n)} {B : ℝ}
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), Y.PosSemidef →
      ∀ P, ValidP P → hsN (partCE t α P (chanList t 0 α X Y)) ≤ Real.exp B * hsN (haarCE t 0 α Y)) :
    HasExcess q f u v D t X B := by
  intro α _ _ Y hY _ b hb
  have h1 : FineBound f t v (b + B) (chanList t 0 α X Y) := fun P hP =>
    le_exp_of_le_mul (h α Y hY P hP) hb (by linarith only [mul_nonneg hv (hf.nonneg P hP)])
  exact ⟨fun _ => h1.groupBound hn _ (hu t), fun _ => h1⟩

/-- Before the first step. -/
theorem hasExcess_nil (hq : 1 ≤ q) (hn : 1 ≤ n) (hf : IsSize f) (hu : ∀ t, 0 ≤ u t) (hv : 0 ≤ v) {t : ℕ} (ht : t ≤ k) :
    HasExcess q f u v D t [] (2 * n * k * Real.log q) := by
  refine hasExcess_of_partCE_le hn hf hu hv fun α _ _ Y hY P hP => ?_
  rw [chanList_nil]
  have h1 := hsN_partCE_le_pow α hq ht hP hY
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : Real.exp (2 * n * k * Real.log q) = (q : ℝ) ^ (2 * n * k) := by
    rw [show (2 * n * k * Real.log q : ℝ) = ((2 * n * k : ℕ) : ℝ) * Real.log q by
      simp only [Nat.cast_mul, Nat.cast_ofNat], Real.exp_nat_mul, Real.exp_log hq0]
  rw [h2]
  exact h1

/-- Without copies there is no excess. -/
theorem hasExcess_zero (hq : 1 ≤ q) (hn : 1 ≤ n) (hf : IsSize f) (hu : ∀ t, 0 ≤ u t) (hv : 0 ≤ v)
    (X : List (Edge n)) : HasExcess q f u v D 0 X 0 := by
  refine hasExcess_of_partCE_le hn hf hu hv fun α _ _ Y hY P hP => ?_
  have h1 := hsN_partCE_le_pow α hq (le_refl 0) hP (posSemidef_chanList 0 0 α X hY)
  rwa [haarCE_chanList, Nat.mul_zero, pow_zero, ← Real.exp_zero] at h1

/-- **After one more step the groups are not needed.** -/
theorem HasExcess.fineBound {t : ℕ} {X M : List (Edge n)} {B : ℝ} (hX : HasExcess q f u v D t X B) (hf : IsSize f)
    (hv : 0 < v) (ht : t ≤ k) (hM : StepHalves q f u v D k M) {α : Type} [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) (hs : SiteInvariant t α Y) {b : ℝ}
    (hb : hsN (haarCE t 0 α Y) ≤ Real.exp b) : FineBound f t v (b + B) (chanList t 0 α (X ++ M) Y) := by
  rw [chanList_append]
  have hW := posSemidef_chanList t 0 α X hY
  have hWs := hs.map_chanList X
  obtain ⟨h1, h2⟩ := hX α Y hY hs b hb
  rcases le_or_gt (Real.exp D) (t : ℝ) with hD | hD
  · exact hM.regroup t ht hD α _ hW hWs (b + B) (h1 hD)
  · exact (hM.halveFine t ht α _ hW hWs (b + B) v hv le_rfl (h2 hD)).mono_weight hf (half_le_self hv.le)

end

/-- **One step for fewer than `e^D` copies.** A state is a partition into blocks. The step halves its weight or
removes a copy. -/
theorem hasExcess_step_small {v : ℝ} (hv : 0 < v) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n q k t : ℕ}
    {f : List (Finset (Fin n)) → ℝ} {u : ℕ → ℝ} {D : ℝ} {X M : List (Edge n)} {B B' B'' z : ℝ}, 2 ≤ q → 1 ≤ D →
    IsSize f → StepHalves q f u v D k M → t + 1 ≤ k → ((t : ℝ) + 1) < Real.exp D → 0 < z →
    HasExcess q f u v D (t + 1) X B → HasExcess q f u v D t X B' →
    0 ≤ B'' → B - z / 2 ≤ B'' → B' + C * D * z ≤ B'' → HasExcess q f u v D (t + 1) (X ++ M) B'' := by
  obtain ⟨w, hw0, hvw⟩ : ∃ w : ℝ, 0 < w ∧ v * w = 1 := ⟨v⁻¹, inv_pos.2 hv, mul_inv_cancel₀ hv.ne'⟩
  refine ⟨1 + 4 * w, by linarith only [hw0],
    fun {n q k t f u D X M B B' B'' z} hq hD hf hM htk htD hz hX hX' h0 h1 h2 => ?_⟩
  intro α _ _ Y hY hs b hb
  have hc : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := Nat.cast_succ t
  refine ⟨fun h => absurd h (not_le.2 (by rw [hc]; exact htD)), fun hlt P hP => ?_⟩
  have hZ := posSemidef_chanList (t + 1) 0 α (X ++ M) hY
  have hfP := hf.nonneg P hP
  have hvf := mul_nonneg hv.le hfP
  rcases le_or_gt z (v * f P) with hz1 | hz1
  · -- the step halves the weight
    have h3 := hM.halveFine (t + 1) htk α _ (posSemidef_chanList (t + 1) 0 α X hY) (hs.map_chanList X) (b + B) v hv
      le_rfl ((hX α Y hY hs b hb).2 hlt) P hP
    rw [chanList_append]
    refine h3.trans (Real.exp_le_exp.2 ?_)
    linarith only [hz1, h1]
  rcases lt_or_ge (f P) 1 with hf1 | hf1
  · -- one block
    refine (hsN_partCE_le_of_lt_one hq hf hP hf1 hZ).trans ?_
    rw [haarCE_chanList]
    refine hb.trans (Real.exp_le_exp.2 ?_)
    linarith only [hvf, h0]
  · -- remove a copy
    have h3 := hX'.fineBound hf hv (by omega : t ≤ k) hM (posSemidef_dropCopyAt 0 hY) (hs.map_dropCopyAt 0)
      ((hsN_haarCE_dropCopyAt_le 0).trans hb) P hP
    rw [← dropCopyAt_chanList, dropCopyAt_zero] at h3
    have h4 := hsN_partCE_succ_le t α hP hZ
    have h5 : ((t + 1 : ℕ) : ℝ) ^ (2 * nBlocks P) ≤ Real.exp (((2 * nBlocks P : ℕ) : ℝ) * D) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le _
    refine le_exp_of_le_mul (h4.trans (mul_le_mul_of_nonneg_right h5 (hsN_nonneg _))) h3 ?_
    have h6 : f P ≤ w * z := by
      have h7 := mul_le_mul_of_nonneg_left hz1.le hw0.le
      rwa [← mul_assoc, mul_comm w v, hvw, one_mul] at h7
    have h7 : (nBlocks P : ℝ) ≤ 2 * (w * z) := by linarith only [hf.nBlocks_le P hP, hf1, h6]
    have hD0 : 0 ≤ D := zero_le_one.trans hD
    have h8 := mul_le_mul_of_nonneg_right h7 hD0
    have h9 := mul_nonneg hD0 hz.le
    push_cast
    linarith only [h2, h8, h9]

/-- **One step for at least `e^D` copies.** The step halves the weight of a state, or gains `(√(t+1) - C) z`, or
removes a copy, or the bound `C k^(1/4) (1 + log k)²` holds. A group must cost at least `log (2 (t+1)) / D`. -/
theorem hasExcess_step_large {v : ℝ} (hv : 0 < v) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n q k t : ℕ}
    {f : List (Finset (Fin n)) → ℝ} {u : ℕ → ℝ} {D : ℝ} {X M : List (Edge n)} {B B' B'' z : ℝ}, 2 ≤ q → 1 ≤ n → 1 ≤ D →
    IsSize f → (∀ t : ℕ, Real.exp D ≤ t → Real.log (2 * t) ≤ D * u t) → StepHalves q f u v D k M → t + 1 ≤ k →
    Real.exp D ≤ (t : ℝ) + 1 → 0 < z → HasExcess q f u v D (t + 1) X B → HasExcess q f u v D t X B' →
    C * excessFloor k ≤ B'' → B - z / 2 ≤ B'' → B - (Real.sqrt ((t : ℝ) + 1) - C) * z ≤ B'' → B' + C * D * z ≤ B'' →
    HasExcess q f u v D (t + 1) (X ++ M) B'' := by
  obtain ⟨w, hw0, hvw⟩ : ∃ w : ℝ, 0 < w ∧ v * w = 1 := ⟨v⁻¹, inv_pos.2 hv, mul_inv_cancel₀ hv.ne'⟩
  refine ⟨138 + 44 * w, by linarith only [hw0],
    fun {n q k t f u D X M B B' B'' z} hq hn hD hf hu hM htk htD hz hX hX' h0 h1 h2 h3 => ?_⟩
  intro α _ _ Y hY hs b hb
  have hc : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := Nat.cast_succ t
  have htD' : Real.exp D ≤ ((t + 1 : ℕ) : ℝ) := by rw [hc]; exact htD
  refine ⟨fun _ S => ?_, fun h => absurd htD' (not_le.2 h)⟩
  have hZ := posSemidef_chanList (t + 1) 0 α (X ++ M) hY
  -- the numbers
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (t : ℝ) + 1 := ⟨_, rfl⟩
  have hu1 := hu (t + 1) htD'
  have hthr := copyThreshold_mul_log_le (Nat.le_add_left 1 t)
  have hthr' := copyThreshold_le_sqrt (t + 1)
  rw [hc, ← hT] at hu1 hthr hthr'
  rw [← hT] at htD h2
  have hT0 : 0 < T := (Real.exp_pos D).trans_le htD
  have hDL : D ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 htD
  have hTk : T ≤ k := by
    rw [hT, ← hc]
    exact_mod_cast htk
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hLT : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hT0
  have hlog2 : Real.log (2 * T) = Real.log 2 + Real.log T := Real.log_mul two_ne_zero hT0.ne'
  have hl2 : Real.log 2 ≤ 1 := by
    have h4 := Real.log_le_sub_one_of_pos two_pos
    linarith only [h4]
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hU : 1 ≤ u (t + 1) := by
    refine le_of_mul_le_mul_left ?_ hD0
    linarith only [hu1, hlog2, hl2', hDL]
  have hF := hf.nonneg S.blocks S.validP_blocks
  have hN := hf.nBlocks_le S.blocks S.validP_blocks
  have hN0 : (0 : ℝ) ≤ nBlocks S.blocks := Nat.cast_nonneg _
  have hG0 : (0 : ℝ) ≤ nBlocks S.groups := Nat.cast_nonneg _
  have ha := extraBlocks_nonneg hn S.validP_groups
  have hUa := mul_nonneg (zero_le_one.trans hU) ha
  have hvF := mul_nonneg hv.le hF
  have hwz := mul_pos hw0 hz
  have hDz : z ≤ D * z := le_mul_of_one_le_left hz.le hD
  have hDwz : w * z ≤ D * (w * z) := le_mul_of_one_le_left hwz.le hD
  rcases le_or_gt z (u (t + 1) * extraBlocks S.groups + v * f S.blocks) with hz1 | hz1
  · -- the step halves the weight
    have h4 := hM.halve (t + 1) htk htD' α _ (posSemidef_chanList (t + 1) 0 α X hY) (hs.map_chanList X) (b + B)
      ((hX α Y hY hs b hb).1 htD') S
    rw [chanList_append]
    refine h4.trans (Real.exp_le_exp.2 ?_)
    linarith only [hz1, h1]
  have hFz : f S.blocks ≤ w * z := by
    have h4 := mul_le_mul_of_nonneg_left (show v * f S.blocks ≤ z by linarith only [hz1, hUa]) hw0.le
    rwa [← mul_assoc, mul_comm w v, hvw, one_mul] at h4
  -- either there are few blocks and few groups, or one group and very few blocks
  have hcases : ((nBlocks S.blocks : ℝ) ≤ (1 + 2 * w) * z ∧
      nBlocks S.groups * Real.log (2 * T) ≤ (2 + 2 * w) * (D * z)) ∨
      (nBlocks S.groups ≤ 1 ∧ f S.blocks < Real.log T) := by
    rcases le_or_gt (nBlocks S.groups) 1 with hG | hG
    · rcases le_or_gt (Real.log T) (f S.blocks) with hL | hL
      · left
        have hG' : (nBlocks S.groups : ℝ) ≤ 1 := by exact_mod_cast hG
        have h4 := mul_le_mul_of_nonneg_right hG' (show 0 ≤ Real.log (2 * T) by linarith only [hlog2, hl2', hDL, hD])
        constructor
        · linarith only [hN, hL, hDL, hD, hFz, hz]
        · linarith only [h4, hlog2, hl2, hL, hDL, hD, hFz, hDwz, hDz, hz]
      · exact Or.inr ⟨hG, hL⟩
    · left
      have hG' : (2 : ℝ) ≤ nBlocks S.groups := by exact_mod_cast hG
      have ha1 : 1 ≤ extraBlocks S.groups := by
        unfold extraBlocks
        linarith only [hG']
      have ha2 : (nBlocks S.groups : ℝ) ≤ 2 * extraBlocks S.groups := by
        unfold extraBlocks
        linarith only [hG']
      have hz2 : 1 ≤ z := by
        have h4 := one_le_mul_of_one_le_of_one_le hU ha1
        linarith only [h4, hz1, hvF]
      constructor
      · linarith only [hN, hFz, hz2, hwz]
      · have h4 := mul_le_mul ha2 hu1 (show 0 ≤ Real.log (2 * T) by linarith only [hlog2, hl2', hDL, hD])
          (mul_nonneg zero_le_two ha)
        have h5 := mul_le_mul_of_nonneg_left (show u (t + 1) * extraBlocks S.groups ≤ z by linarith only [hz1, hvF])
          hD0.le
        linarith only [h4, h5, hDwz, hwz]
  rcases hcases with ⟨hNz, hGz⟩ | ⟨hG, hFL⟩
  · -- Lemma R
    have hR0 := Real.sqrt_nonneg T
    rcases hsN_groupCE_le_or_exists_dropCopyAt hq (one_le_copyThreshold (Nat.le_add_left 1 t))
      (copyThreshold_le_self (t + 1)) (mul_nonneg hR0 hz.le) S hZ with h4 | ⟨c, h4⟩
    · -- the norm has decreased
      refine le_exp_of_le_mul h4 (hX.fineBound hf hv htk hM hY hs hb S.blocks S.validP_blocks) ?_
      linarith only [h2, hNz, hUa, hz, hwz]
    · -- a copy is removed
      have h5 := hX'.fineBound hf hv (by omega : t ≤ k) hM (posSemidef_dropCopyAt c hY) (hs.map_dropCopyAt c)
        ((hsN_haarCE_dropCopyAt_le c).trans hb) S.blocks S.validP_blocks
      rw [← dropCopyAt_chanList] at h5
      refine le_exp_of_le_mul h4 h5 ?_
      rw [← hT]
      have h6 : (24 * (copyThreshold (t + 1) : ℝ) * (Real.sqrt T * z) + nBlocks S.blocks) * Real.log T / T ≤
          96 * z + nBlocks S.blocks := by
        rw [div_le_iff₀ hT0]
        have h7 := mul_le_mul_of_nonneg_left hthr (mul_nonneg hR0 hz.le)
        have h8 := Real.mul_self_sqrt hT0.le
        have h9 := mul_le_mul_of_nonneg_left (show Real.log T ≤ T by linarith only [hLT]) hN0
        have h10 : Real.sqrt T * z * (4 * Real.sqrt T) = 4 * (T * z) := by
          rw [show Real.sqrt T * z * (4 * Real.sqrt T) = 4 * (Real.sqrt T * Real.sqrt T * z) by ring, h8]
        linarith only [h7, h9, h10]
      refine (add_le_add (add_le_add le_rfl h6) le_rfl).trans ?_
      linarith only [h3, hNz, hGz, hUa, hDz, hDwz]
  · -- one group: low degree on the whole system
    have h4 := hsN_groupCE_le_of_one_group (by omega : 1 ≤ q) hn (one_le_copyThreshold (Nat.le_add_left 1 t)) S hG hZ
    rw [haarCE_chanList] at h4
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (2 * nBlocks S.blocks + 8) * copyThreshold (t + 1) := ⟨_, rfl⟩
    rw [← hm] at h4
    have h5 : ((2 * (t + 1) + 1 : ℕ) : ℝ) ^ m ≤ Real.exp ((m : ℝ) * (2 + Real.log T)) := by
      rw [Real.exp_nat_mul]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
      rw [Real.exp_add, Real.exp_log hT0]
      have h6 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 2) hT0.le
      have h7 : ((2 * (t + 1) + 1 : ℕ) : ℝ) = 2 * T + 1 := by
        rw [hT]
        push_cast
        ring
      rw [h7]
      linarith only [h6, hLT, hDL, hD]
    refine le_exp_of_le_mul (h4.trans (mul_le_mul_of_nonneg_right h5 (hsN_nonneg _))) hb ?_
    have hL0 : 0 ≤ Real.log T := hD0.le.trans hDL
    have h6 : (m : ℝ) * (2 + Real.log T) ≤ 20 * excessFloor k := by
      have h7 : (2 * (nBlocks S.blocks : ℝ) + 8) * (2 + Real.log T) ≤ 20 * (1 + Real.log T) ^ 2 := by
        have h8 := mul_le_mul_of_nonneg_right
          (show 2 * (nBlocks S.blocks : ℝ) + 8 ≤ 2 * Real.log T + 10 by linarith only [hN, hFL])
          (show 0 ≤ 2 + Real.log T by linarith only [hL0])
        have h9 := sq_nonneg (Real.log T)
        linarith only [h8, h9, hL0, show (2 * Real.log T + 10) * (2 + Real.log T) =
          2 * Real.log T ^ 2 + 14 * Real.log T + 20 by ring, show 20 * (1 + Real.log T) ^ 2 =
          20 * Real.log T ^ 2 + 40 * Real.log T + 20 by ring]
      have h8 : (1 + Real.log T) ^ 2 ≤ (1 + Real.log k) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hL0]) (add_le_add le_rfl (Real.log_le_log hT0 hTk)) 2
      have h9 : (copyThreshold (t + 1) : ℝ) ≤ Real.sqrt (Real.sqrt k) :=
        hthr'.trans (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hTk))
      have h10 := mul_le_mul h9 (h7.trans (mul_le_mul_of_nonneg_left h8 (by norm_num)))
        (mul_nonneg (by linarith only [hN0]) (by linarith only [hL0])) (Real.sqrt_nonneg _)
      rw [excessFloor_eq, hm]
      push_cast
      linarith only [h10]
    have h7 := excessFloor_nonneg k
    have h8 := mul_nonneg hw0.le h7
    linarith only [h6, h7, h8, h0, hUa, hvF]

/-- **The solution of the recursion.** After `l` steps the excess on `t ≤ k` copies is at most
`C k^(1/4) (1 + log k)² + 2 n k log q · exp (2 t - l / (C D))`. -/
theorem hasExcess_flatten {v : ℝ} (hv : 0 < v) : ∃ C D₀ : ℝ, 1 ≤ C ∧ 1 ≤ D₀ ∧ ∀ {n q k : ℕ}
    {f : List (Finset (Fin n)) → ℝ} {u : ℕ → ℝ} {D : ℝ}, 2 ≤ q → 1 ≤ n → D₀ ≤ D → IsSize f → (∀ t, 0 ≤ u t) →
    (∀ t : ℕ, Real.exp D ≤ t → Real.log (2 * t) ≤ D * u t) → ∀ Ms : List (List (Edge n)),
    (∀ M ∈ Ms, StepHalves q f u v D k M) → ∀ t ≤ k,
      HasExcess q f u v D t Ms.flatten
        (C * excessFloor k + 2 * n * k * Real.log q * Real.exp (2 * t - Ms.length / (C * D))) := by
  obtain ⟨C₁, hC₁, hsmall⟩ := hasExcess_step_small hv
  obtain ⟨C₂, hC₂, hlarge⟩ := hasExcess_step_large hv
  obtain ⟨K, hK⟩ : ∃ K, K = C₁ + C₂ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by linarith only [hK, hC₁, hC₂]
  refine ⟨8 * K, 2 * K, by linarith only [hK1], by linarith only [hK1],
    fun {n q k f u D} hq hn hDK hf hu hlog Ms => ?_⟩
  have hD : 1 ≤ D := by linarith only [hDK, hK1]
  have hq1 : 1 ≤ q := by omega
  have hfl := excessFloor_nonneg k
  have hKfl := mul_nonneg (zero_le_one.trans hK1) hfl
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hg : 0 ≤ 2 * (n : ℝ) * k * Real.log q :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) (Nat.cast_nonneg k)) hlq.le
  induction Ms using List.reverseRecOn with
  | nil =>
    intro _ t ht
    refine HasExcess.mono ?_ (hasExcess_nil hq1 hn hf hu hv.le ht)
    have h1 : 1 ≤ Real.exp (2 * (t : ℝ) - (([] : List (List (Edge n))).length : ℝ) / (8 * K * D)) := by
      refine Real.one_le_exp ?_
      rw [List.length_nil, Nat.cast_zero, zero_div, sub_zero]
      exact mul_nonneg zero_le_two (Nat.cast_nonneg t)
    have h2 := mul_le_mul_of_nonneg_left h1 hg
    linarith only [h2, hKfl]
  | append_singleton Ms M ih =>
    intro hMs t ht
    have hM := hMs M (List.mem_append_right _ List.mem_cons_self)
    have ih' := ih fun M' h => hMs M' (List.mem_append_left _ h)
    rw [List.flatten_concat]
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      refine HasExcess.mono ?_ (hasExcess_zero hq1 hn hf hu hv.le _)
      have h1 := mul_nonneg hg
        (Real.exp_pos (2 * ((0 : ℕ) : ℝ) - ((Ms ++ [M]).length : ℝ) / (8 * K * D))).le
      linarith only [h1, hKfl]
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have h1 := ih' (t + 1) ht
    have h2 := ih' t (by omega)
    -- the part that decays
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hg0 : 0 < 2 * (n : ℝ) * k * Real.log q := mul_pos (mul_pos (mul_pos two_pos hn0) hk0) hlq
    obtain ⟨g, hgdef⟩ : ∃ g, g = 2 * (n : ℝ) * k * Real.log q := ⟨_, rfl⟩
    obtain ⟨h, hh⟩ : ∃ h, h = g * Real.exp (2 * ((t + 1 : ℕ) : ℝ) - ((Ms ++ [M]).length : ℝ) / (8 * K * D)) :=
      ⟨_, rfl⟩
    have hlen : ((Ms ++ [M]).length : ℝ) = (Ms.length : ℝ) + 1 := by
      simp
    have e1 : g * Real.exp (2 * ((t + 1 : ℕ) : ℝ) - (Ms.length : ℝ) / (8 * K * D)) =
        h * Real.exp (1 / (8 * K * D)) := by
      rw [hh, mul_assoc g, ← Real.exp_add, hlen]
      congr 2
      ring
    have e2 : g * Real.exp (2 * (t : ℝ) - (Ms.length : ℝ) / (8 * K * D)) = h * Real.exp (1 / (8 * K * D) - 2) := by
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
    obtain ⟨z, hz, z1, z2, z3⟩ := exists_step_size hK1 hD hh0
    have hDz : 0 ≤ D * z := mul_nonneg (zero_le_one.trans hD) hz.le
    rcases lt_or_ge ((t : ℝ) + 1) (Real.exp D) with htD | htD
    · refine hsmall hq hD hf hM ht htD hz h1 h2 ?_ ?_ ?_
      · linarith only [hKfl, hh0]
      · linarith only [z1]
      · have h3 := mul_le_mul_of_nonneg_right (show C₁ ≤ K by linarith only [hK, hC₂]) hDz
        linarith only [z3, h3]
    · refine hlarge hq hn hD hf hlog hM ht htD hz h1 h2 ?_ ?_ ?_ ?_
      · have h3 := mul_le_mul_of_nonneg_right (show C₂ ≤ 8 * K by linarith only [hK, hC₁, hC₂]) hfl
        linarith only [h3, hh0]
      · linarith only [z1]
      · -- `√(t + 1) ≥ e^(D/2) ≥ 1 + D / 2`
        have h3 : 1 + D / 2 ≤ Real.sqrt ((t : ℝ) + 1) := by
          refine Real.le_sqrt_of_sq_le (le_trans ?_ htD)
          have h4 := pow_le_pow_left₀ (show 0 ≤ D / 2 + 1 by linarith only [hD]) (Real.add_one_le_exp (D / 2)) 2
          have h5 : Real.exp (D / 2) ^ 2 = Real.exp D := by
            rw [pow_two, ← Real.exp_add, add_halves]
          rw [h5, add_comm] at h4
          exact h4
        have h4 := z2 (Real.sqrt ((t : ℝ) + 1) - C₂) (by linarith only [h3, hDK, hK, hC₁])
        linarith only [h4]
      · have h3 := mul_le_mul_of_nonneg_right (show C₂ ≤ K by linarith only [hK, hC₁]) hDz
        linarith only [z3, h3]

end StrongKDesign

end

import Designs.TwoCopies.Criteria.SameKernel

/-!
# Same-direction queries: total variation of the averaged label chain is enough

The label chain of a schedule is the Markov chain `schedKernel` on `{±1}ⁿ` (one label per site: the two copies are
symmetric or antisymmetric there). `labelKernel q X` is its kernel averaged over the random schedule `X`, with the first
gate of the schedule first. For two forward or two backward queries, sequential or not, the advantage against `X` is at
most the largest total variation distance between a row of `labelKernel` and the row of the sector projection
`sectorKernel`, for `X` or for the reversed schedule, plus the probability that some site is untouched.

The proof is that of `advantage_same_le_sameVal`, with the average over the schedule taken before the worst row.
Both kernels are stochastic, so the total variation distance of the rows is `∑ max (Π - K) 0`.

## Main results

* `advantage_same_le_labelKernel`: the bound, for every random schedule.
* `labelKernel_concat_replicate`: the kernel of `T` independent copies of a block is the `T`-th power of its kernel.
* `sum_pos_sector_sub_le_of_osc`: the row sums of `(Π - K)₊` are at most the largest difference `(K f) y - (K f) x`
  over `0 ≤ f ≤ 1` and `x`, `y` of equal parity.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign

open BlockEquilibration

open private sched_balance sector_balance sum_sectorKernel val val_nonneg val_le_val_one val_haar val_sched
  val_one_le_rows val_one_le_cols from Designs.TwoCopies.Criteria.SameKernel

variable {n q : ℕ}

/-- The kernel of the label chain, averaged over the schedule. The first gate acts first. -/
def labelKernel (q : ℕ) (X : RandomSchedule n) : Matrix (Config n) (Config n) ℝ :=
  Matrix.of fun x y => X.mean fun S => schedKernel (q : ℝ) (S.map toGate) x y

theorem labelKernel_apply (q : ℕ) (X : RandomSchedule n) (x y : Config n) :
    labelKernel q X x y = X.mean fun S => schedKernel (q : ℝ) (S.map toGate) x y := rfl

theorem labelKernel_stationary (hq : 2 ≤ q) (X : RandomSchedule n) (τ : Config n) :
    ∑ σ, piWeight (q : ℝ) σ * labelKernel q X σ τ = piWeight (q : ℝ) τ := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  simp only [labelKernel_apply, ← X.mean_const_mul, ← X.mean_sum, sched_stationary hq', X.mean_const]

theorem labelKernel_parity (hq : 2 ≤ q) (X : RandomSchedule n) {σ τ : Config n} (h : parity σ ≠ parity τ) :
    labelKernel q X σ τ = 0 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  simp only [labelKernel_apply, sched_parity hq' _ h, X.mean_const]

theorem labelKernel_balance (X : RandomSchedule n) (x y : Config n) :
    piWeight (q : ℝ) x * labelKernel q X.rev x y = piWeight (q : ℝ) y * labelKernel q X y x := by
  simp only [labelKernel_apply, ← RandomSchedule.mean_const_mul, RandomSchedule.mean_rev, List.map_reverse]
  exact congrArg X.mean (funext fun S => by rw [sched_balance, List.reverse_reverse])

theorem labelKernel_append (q : ℕ) (X Y : RandomSchedule n) :
    labelKernel q (X.append Y) = labelKernel q X * labelKernel q Y := by
  ext x y
  rw [labelKernel_apply, RandomSchedule.mean_append, Matrix.mul_apply]
  have h : ∀ S T : List (Edge n), schedKernel (q : ℝ) ((S ++ T).map toGate) x y =
      ∑ z, schedKernel (q : ℝ) (S.map toGate) x z * schedKernel (q : ℝ) (T.map toGate) z y := fun S T => by
    rw [← Matrix.mul_apply]
    simp [schedKernel]
  simp_rw [h, RandomSchedule.mean_sum, RandomSchedule.mean_const_mul, labelKernel_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_comm, ← X.mean_const_mul]
  exact congrArg X.mean (funext fun S => mul_comm _ _)

/-- `T` independent copies of one block. -/
theorem labelKernel_concat_replicate (q : ℕ) (B : RandomSchedule n) (T : ℕ) :
    labelKernel q (RandomSchedule.concat (List.replicate T B)) = labelKernel q B ^ T := by
  induction T with
  | zero =>
    ext x y
    rw [List.replicate_zero, labelKernel_apply, RandomSchedule.mean_concat_nil, pow_zero]
    simp [schedKernel]
  | succ T ih =>
    rw [List.replicate_succ, pow_succ', ← ih]
    exact labelKernel_append q B _

/-- The rows of the kernel of a gate list sum to one. -/
theorem sum_schedKernel {r : ℝ} (hr : 1 < r) (R : List (Gate n)) (σ : Config n) : ∑ τ, schedKernel r R σ τ = 1 := by
  have h : piWeight r σ * ∑ τ, schedKernel r R σ τ = piWeight r σ * 1 := by
    rw [mul_one, Finset.mul_sum]
    simp_rw [sched_balance R σ]
    exact sched_stationary hr _ σ
  exact mul_left_cancel₀ (piWeight_pos hr σ).ne' h

/-- The entries of the kernel of a gate list are nonnegative. -/
theorem schedKernel_nonneg {r : ℝ} (hr : 1 < r) (R : List (Gate n)) (σ τ : Config n) : 0 ≤ schedKernel r R σ τ := by
  induction R generalizing σ with
  | nil =>
    simp only [schedKernel, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons e R ih =>
    have hk : schedKernel r (e :: R) = BlockEquilibration.gateKernel r e * schedKernel r R := by simp [schedKernel]
    rw [hk, Matrix.mul_apply]
    refine Finset.sum_nonneg fun ρ _ => mul_nonneg ?_ (ih ρ)
    have h1 := (piWeight_pos hr σ).le
    have h2 := (piWeight_pos hr (e.flip σ)).le
    unfold BlockEquilibration.gateKernel
    refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity

/-! ## The advantage -/

open Classical in
/-- **Same directions: total variation is enough.** Every experiment with two forward or two backward queries, sequential
or not, has advantage at most `δ + P(some site is untouched)`, if `δ` bounds the total variation distance between the rows
of the averaged label chain and those of the sector projection, for the schedule and for the reversed schedule. -/
theorem advantage_same_le_labelKernel [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (X : RandomSchedule n) (Q₁ Q₂ : Query)
    (hQ : Q₁.forward = Q₂.forward) {α : Type*} [Fintype α] [DecidableEq α] (x : Experiment n q α) {δ : ℝ}
    (h : ∀ σ, ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q X σ τ) 0 ≤ δ)
    (h' : ∀ σ, ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q X.rev σ τ) 0 ≤ δ) :
    X.advantage Q₁ Q₂ x ≤ δ + X.mean fun S => if EveryTouched S.get then 0 else 1 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  set PS : List (Edge n) → Config n → Config n → ℝ := fun S => schedKernel (q : ℝ) (toGateList S.get) with hPS
  set P : Config n → Config n → ℝ := labelKernel q X.rev with hP
  set Qk : Config n → Config n → ℝ := sectorKernel (n := n) (q : ℝ) with hQk
  set K : Config n → Config n → ℝ := fun σ τ => max (Qk σ τ - P σ τ) 0 with hK
  have hK0 : ∀ σ τ, 0 ≤ K σ τ := fun σ τ => le_max_right _ _
  -- the averaged kernel is the average of the kernels
  have hPval : ∀ y : Experiment n q α, val Q₁ Q₂ y y.E P = X.mean fun S => val Q₁ Q₂ y y.E (PS S) := by
    intro y
    have e : P = ∑ ω, X.prob ω • PS (X.sched ω) := by
      funext σ τ
      rw [Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun ω _ => ?_
      change X.prob ω * schedKernel (q : ℝ) ((X.sched ω).reverse.map toGate) σ τ =
        X.prob ω * schedKernel (q : ℝ) (toGateList (X.sched ω).get) σ τ
      rw [toGateList_get, List.map_reverse]
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun ω _ => by rw [map_smul, smul_eq_mul]
  have hbound : ∀ y : Experiment n q α, val Q₁ Q₂ y 1 K ≤ δ := by
    intro y
    have rows : (∀ p : Reg n q × Reg n q, Q₂.idx p = p.swap) → val Q₁ Q₂ y 1 K ≤ δ := fun h1 =>
      val_one_le_rows hn hq Q₁ Q₂ hQ.symm h1 y K h'
    have cols : (∀ p : Reg n q × Reg n q, Q₂.idx p = p) → val Q₁ Q₂ y 1 K ≤ δ := by
      intro h1
      refine val_one_le_cols hn hq Q₁ Q₂ hQ.symm h1 y K fun τ => ?_
      have hbal : ∀ σ, piWeight (q : ℝ) σ * K σ τ =
          piWeight (q : ℝ) τ * max (Qk τ σ - labelKernel q X τ σ) 0 := by
        intro σ
        simp only [hK]
        rw [mul_max_of_nonneg _ _ (piWeight_pos hq' σ).le, mul_max_of_nonneg _ _ (piWeight_pos hq' τ).le,
          mul_zero, mul_zero, mul_sub, mul_sub, hQk, sector_balance σ τ, hP, labelKernel_balance]
      simp_rw [hbal]
      rw [← Finset.mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (h τ) (piWeight_pos hq' τ).le
    cases Q₂
    · exact cols fun _ => rfl
    · exact rows fun _ => rfl
    · exact rows fun _ => rfl
    · exact cols fun _ => rfl
  -- the kernel of a schedule has acceptance probability in `[0, 1]`
  have hPS1 : ∀ (y : Experiment n q α) (S : List (Edge n)),
      0 ≤ val Q₁ Q₂ y y.E (PS S) ∧ val Q₁ Q₂ y y.E (PS S) ≤ 1 := by
    intro y S
    have h0 : ∀ σ τ, 0 ≤ PS S σ τ := schedKernel_nonneg hq' _
    refine ⟨val_nonneg hq Q₁ Q₂ y y.E_psd h0, (val_le_val_one hq Q₁ Q₂ y h0).trans ?_⟩
    have rows : (∀ p : Reg n q × Reg n q, Q₂.idx p = p.swap) → val Q₁ Q₂ y 1 (PS S) ≤ 1 := fun h1 =>
      val_one_le_rows hn hq Q₁ Q₂ hQ.symm h1 y _ fun σ => (sum_schedKernel hq' _ σ).le
    have cols : (∀ p : Reg n q × Reg n q, Q₂.idx p = p) → val Q₁ Q₂ y 1 (PS S) ≤ 1 := fun h1 =>
      val_one_le_cols hn hq Q₁ Q₂ hQ.symm h1 y _ fun τ => by
        rw [one_mul]
        exact (sched_stationary hq' _ τ).le
    cases Q₂
    · exact cols fun _ => rfl
    · exact rows fun _ => rfl
    · exact rows fun _ => rfl
    · exact cols fun _ => rfl
  set acc : Experiment n q α → List (Edge n) → ℝ := fun y S =>
    ∫ g, accept Q₁ Q₂ y (circuit S.get g) ∂gateMeasure q S.length with hacc
  set H : Experiment n q α → ℝ := fun y =>
    ∫ U, accept Q₁ Q₂ y (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) with hH
  set un : ℝ := X.mean fun S => if EveryTouched S.get then 0 else 1 with hun
  have hdiff : ∀ y : Experiment n q α, val Q₁ Q₂ y y.E P ≤ X.mean (acc y) + un := by
    intro y
    rw [hPval, hun, ← X.mean_add]
    refine X.mean_mono fun S => ?_
    by_cases hS : EveryTouched S.get
    · rw [ite_eq_left hS, add_zero]
      exact (val_sched hq Q₁ Q₂ hQ.symm y S.get hS).le
    · rw [ite_eq_right hS]
      have := (hPS1 y S).2
      have := (integral_accept_circuit_mem (q := q) Q₁ Q₂ y S.get).1
      simp only [hacc]
      linarith
  have hupper : ∀ y : Experiment n q α, H y - X.mean (acc y) ≤ δ + un := by
    intro y
    have h1 := val_nonneg hq Q₁ Q₂ y y.E_psd (w := P + K - Qk) fun σ τ => by
      have := le_max_left (Qk σ τ - P σ τ) 0
      simp only [Pi.sub_apply, Pi.add_apply, hK]
      linarith
    rw [map_sub, map_add] at h1
    have h2 := (val_le_val_one hq Q₁ Q₂ y hK0).trans (hbound y)
    have h3 : val Q₁ Q₂ y y.E Qk = H y := val_haar hn hq Q₁ Q₂ hQ.symm y
    have h4 := hdiff y
    linarith
  have h1 := hupper x
  have h2 := hupper x.compl
  have h3 : H x.compl = 1 - H x := integral_accept_compl_haar Q₁ Q₂ x
  have h4 : X.mean (acc x.compl) = 1 - X.mean (acc x) := by
    rw [← X.mean_const 1, ← X.mean_sub]
    exact congrArg X.mean (funext fun S => integral_accept_compl_circuit Q₁ Q₂ x S.get)
  rw [h3, h4] at h2
  change |X.mean (acc x) - H x| ≤ _
  rw [abs_le]
  constructor <;> linarith

/-! ## Total variation from differences of rows -/

/-- For a `π`-stationary kernel that preserves the parity, the total variation distance to the sector projection is at
most the largest difference of two rows of equal parity, tested on functions with values in `[0, 1]`. -/
theorem sum_pos_sector_sub_le_of_osc {r : ℝ} (hr : 1 < r) (K : Matrix (Config n) (Config n) ℝ)
    (hstat : ∀ τ, ∑ σ, piWeight r σ * K σ τ = piWeight r τ)
    (hpar : ∀ σ τ, parity σ ≠ parity τ → K σ τ = 0) {δ : ℝ}
    (h : ∀ f : Config n → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) → ∀ x y, parity x = parity y →
      (K *ᵥ f) y - (K *ᵥ f) x ≤ δ) (σ : Config n) :
    ∑ τ, max (sectorKernel r σ τ - K σ τ) 0 ≤ δ := by
  classical
  have hmix : ∀ τ, ∑ y, sectorKernel r σ y * K y τ = sectorKernel r σ τ := by
    intro τ
    by_cases hp : parity σ = parity τ
    · have e : ∀ y, sectorKernel r σ y * K y τ =
          (piWeight r y * K y τ) / ∑ z : Config n with parity z = parity τ, piWeight r z := by
        intro y
        by_cases hy : parity y = parity τ
        · rw [sectorKernel, ite_eq_left (hp.trans hy.symm), sectorWeight, hy]
          ring
        · rw [hpar y τ hy, mul_zero, mul_zero, zero_div]
      simp_rw [e]
      rw [← Finset.sum_div, hstat, sectorKernel, ite_eq_left hp, sectorWeight]
    · rw [sectorKernel, ite_eq_right hp]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : parity σ = parity y
      · rw [hpar y τ (hy ▸ hp), mul_zero]
      · rw [sectorKernel, ite_eq_right hy, zero_mul]
  set f : Config n → ℝ := fun τ => if K σ τ < sectorKernel r σ τ then 1 else 0 with hf
  have hf01 : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z => by
    simp only [hf]
    split_ifs <;> norm_num
  have h1 : ∀ τ, max (sectorKernel r σ τ - K σ τ) 0 = sectorKernel r σ τ * f τ - K σ τ * f τ := by
    intro τ
    simp only [hf]
    split_ifs with hlt
    · rw [max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith)]
      ring
  have h2 : ∑ τ, sectorKernel r σ τ * f τ = ∑ y, sectorKernel r σ y * (K *ᵥ f) y := by
    have e : ∀ τ, sectorKernel r σ τ * f τ = ∑ y, sectorKernel r σ y * (K y τ * f τ) := fun τ => by
      rw [← hmix τ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun τ _ => e τ]
    exact Finset.sum_comm
  have h3 : ∑ y, sectorKernel r σ y * ((K *ᵥ f) y - (K *ᵥ f) σ) ≤ ∑ y, sectorKernel r σ y * δ := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : parity σ = parity y
    · exact mul_le_mul_of_nonneg_left (h f hf01 σ y hy) (BlockEquilibration.sectorKernel_nonneg hr σ y)
    · rw [sectorKernel, ite_eq_right hy, zero_mul, zero_mul]
  simp_rw [mul_sub] at h3
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_sectorKernel hr, one_mul, one_mul] at h3
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, h2]
  exact h3

end StrongDesign

import Misc.Designs.Sharpenings.HubCircuit.Defs
import Misc.Designs.Sharpenings.HubCircuit.LabelMiddle

/-!
# The chain of labels: the circuit mixes if its pieces do

A gate keeps the parity of the labels. In equilibrium the labels have the product law, conditioned on the parity; its density
relative to the product law is `(1 + σ sgn y) / (1 + σ q^{-|V|})` (`eqm`). After the scrambler of the cells, the labels of a
cell outside the hub have nearly the product law, for either parity of the cell, because the hub part of the cell absorbs the
parity (`cell_mixes`). The cells are independent, so the hypothesis on the middle part applies. The last scrambler of the hub
brings the labels of the hub to equilibrium for the parity that the other labels leave (`hub_mixes`).

## Main results

* `labelHub : LabelHub q hq`.
-/

open Finset

noncomputable section

namespace StrongDesign

namespace HubCircuit

namespace LabHub

variable {q : ℕ}

/-! ## The parity -/

theorem half_pos' : (0 : ℝ) < 1 / 2 := by norm_num

theorem spin_mul_self (b : Bool) : BlockEquilibration.spin b * BlockEquilibration.spin b = 1 := by
  cases b <;> simp [BlockEquilibration.spin]

theorem labelK_parity (A B : ℝ) (a b a' b' : Bool) (h : labelK A B a b a' b' ≠ 0) :
    BlockEquilibration.spin a * BlockEquilibration.spin b = BlockEquilibration.spin a' * BlockEquilibration.spin b' := by
  revert h
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [labelK, labelEven, labelOdd, BlockEquilibration.spin]

theorem K_parity (hq : 2 ≤ q) (a b a' b' : Bool) (h : (labelChain q hq).K a b a' b' ≠ 0) :
    BlockEquilibration.spin a * BlockEquilibration.spin b = BlockEquilibration.spin a' * BlockEquilibration.spin b' :=
  labelK_parity (((q : ℝ) + 1) ^ 2 * rh q ^ 2 / 2) (((q : ℝ) - 1) ^ 2 * rh q ^ 2 / 2) a b a' b' h

section Parity

variable {V : Type} [Fintype V]

theorem sgn_mul_self (x : V → Bool) : sgn x * sgn x = 1 := by
  unfold sgn
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => spin_mul_self (x v)

variable [DecidableEq V]

theorem sgn_split {i j : V} (h : i ≠ j) (x : V → Bool) :
    sgn x = BlockEquilibration.spin (x i) * (BlockEquilibration.spin (x j) *
      ∏ v ∈ (Finset.univ.erase i).erase j, BlockEquilibration.spin (x v)) := by
  have h1 := Finset.mul_prod_erase Finset.univ (fun v => BlockEquilibration.spin (x v)) (Finset.mem_univ i)
  have h2 := Finset.mul_prod_erase (Finset.univ.erase i) (fun v => BlockEquilibration.spin (x v))
    (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ j⟩)
  exact h1.symm.trans (congrArg (fun r => BlockEquilibration.spin (x i) * r) h2.symm)

theorem sgn_update {i j : V} (h : i ≠ j) (x : V → Bool) (c d : Bool) :
    sgn (Function.update (Function.update x i c) j d) = BlockEquilibration.spin c * (BlockEquilibration.spin d *
      ∏ v ∈ (Finset.univ.erase i).erase j, BlockEquilibration.spin (x v)) := by
  have h1 : Function.update (Function.update x i c) j d i = c := by
    rw [Function.update_of_ne h, Function.update_self]
  have h2 : Function.update (Function.update x i c) j d j = d := Function.update_self _ _ _
  have h3 : ∏ v ∈ (Finset.univ.erase i).erase j,
        BlockEquilibration.spin (Function.update (Function.update x i c) j d v) =
      ∏ v ∈ (Finset.univ.erase i).erase j, BlockEquilibration.spin (x v) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    have hj : v ≠ j := Finset.ne_of_mem_erase hv
    have hi : v ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
    rw [Function.update_of_ne hj, Function.update_of_ne hi]
  rw [sgn_split h, h1, h2, h3]

/-- The gates keep the parity. -/
theorem sgn_inv (hq : 2 ≤ q) {S : List (V × V)} (hS : ∀ e ∈ S, e.1 ≠ e.2) (σ : ℝ) :
    ∀ e ∈ S, ∀ x : V → Bool, sgn x = σ → ∀ a b, (labelChain q hq).K (x e.1) (x e.2) a b ≠ 0 →
      sgn (Function.update (Function.update x e.1 a) e.2 b) = σ := by
  intro e he x hx a b hK
  have h1 := K_parity hq _ _ _ _ hK
  rw [sgn_update (hS e he), ← hx, sgn_split (hS e he) x, ← mul_assoc, ← mul_assoc, h1]

/-- Two functions that agree on the states of parity `σ` have the same mean after the gates, from such a state. -/
theorem run_congr_sgn (hq : 2 ≤ q) {S : List (V × V)} (hS : ∀ e ∈ S, e.1 ≠ e.2) {f f' : (V → Bool) → ℝ} {σ : ℝ}
    (h : ∀ y, sgn y = σ → f y = f' y) (x : V → Bool) (hx : sgn x = σ) :
    run (labelChain q hq) S f x = run (labelChain q hq) S f' x := by
  have h1 := run_abs_sub_le_on (labelChain q hq) S (fun y => sgn y = σ) (sgn_inv hq hS σ) (f := f) (f' := f')
    (u := fun _ => (0 : ℝ)) (fun y hy => abs_nonpos_iff.2 (sub_eq_zero.2 (h y hy))) x hx
  rw [run_const] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

theorem run_sgn_mul (hq : 2 ≤ q) {S : List (V × V)} (hS : ∀ e ∈ S, e.1 ≠ e.2) (f : (V → Bool) → ℝ) (x : V → Bool) :
    run (labelChain q hq) S (fun y => sgn y * f y) x = sgn x * run (labelChain q hq) S f x :=
  (run_congr_sgn hq hS (f := fun y => sgn y * f y) (f' := fun y => sgn x * f y) (σ := sgn x)
    (fun y hy => congrArg (fun r => r * f y) hy) x rfl).trans (run_const_mul (labelChain q hq) S (sgn x) f x)

/-- If the constant `c` is within `z` on the states of parity `σ`, it is after the gates. -/
theorem run_near_const (hq : 2 ≤ q) {S : List (V × V)} (hS : ∀ e ∈ S, e.1 ≠ e.2) {f : (V → Bool) → ℝ} {σ c z : ℝ}
    (h : ∀ y, sgn y = σ → |f y - c| ≤ z) (x : V → Bool) (hx : sgn x = σ) :
    |run (labelChain q hq) S f x - c| ≤ z := by
  have h1 := run_abs_sub_le_on (labelChain q hq) S (fun y => sgn y = σ) (sgn_inv hq hS σ) (f := f) (f' := fun _ => c)
    (u := fun _ => z) h x hx
  rw [run_const, run_const] at h1
  exact h1

theorem mixes_nonneg {C : PairChain} {S : List (V × V)} {z : ℝ} (h : MixesParity C S z) : 0 ≤ z := by
  have h1 := h (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => false) (fun _ => false) rfl
  rw [sub_self, abs_zero] at h1
  exact h1

/-! ## Equilibrium for a given parity -/

theorem sum_w_spin (hq : 2 ≤ q) : ∑ b, (labelChain q hq).w b * BlockEquilibration.spin b = (q : ℝ)⁻¹ := by
  have h1 : (labelChain q hq).w true = (1 + (q : ℝ)⁻¹) / 2 :=
    show (if (true : Bool) then (1 + (q : ℝ)⁻¹) / 2 else (1 - (q : ℝ)⁻¹) / 2) = _ from ite_eq_left rfl
  have h2 : (labelChain q hq).w false = (1 - (q : ℝ)⁻¹) / 2 :=
    show (if (false : Bool) then (1 + (q : ℝ)⁻¹) / 2 else (1 - (q : ℝ)⁻¹) / 2) = _ from ite_eq_right Bool.false_ne_true
  have h3 : BlockEquilibration.spin true = 1 := by simp [BlockEquilibration.spin]
  have h4 : BlockEquilibration.spin false = -1 := by simp [BlockEquilibration.spin]
  rw [Fintype.sum_bool, h1, h2, h3, h4]
  ring

/-- The mean parity in the product law. -/
theorem sum_prodW_sgn (hq : 2 ≤ q) :
    ∑ y : V → Bool, prodW (labelChain q hq) y * sgn y = (q : ℝ)⁻¹ ^ Fintype.card V := by
  have h1 : ∀ y : V → Bool, prodW (labelChain q hq) y * sgn y =
      ∏ v, (labelChain q hq).w (y v) * BlockEquilibration.spin (y v) := fun y => Finset.prod_mul_distrib.symm
  have h2 : ∏ _v : V, ∑ b, (labelChain q hq).w b * BlockEquilibration.spin b = (q : ℝ)⁻¹ ^ Fintype.card V := by
    rw [sum_w_spin hq, Finset.prod_const, Finset.card_univ]
  exact (Finset.sum_congr rfl fun y _ => h1 y).trans
    ((Mid.sum_prod_pi fun (_ : V) (b : Bool) => (labelChain q hq).w b * BlockEquilibration.spin b).trans h2)

/-- The weight of a string of labels in equilibrium for the parity `σ`, before normalization. -/
def wt (hq : 2 ≤ q) (σ : ℝ) (y : V → Bool) : ℝ := prodW (labelChain q hq) y * (1 + σ * sgn y)

/-- The normalization of `wt`. -/
def nrm (q : ℕ) (V : Type) [Fintype V] (σ : ℝ) : ℝ := 1 + σ * (q : ℝ)⁻¹ ^ Fintype.card V

/-- The mean of `f` in equilibrium for the parity `σ`. -/
def eqm (hq : 2 ≤ q) (σ : ℝ) (f : (V → Bool) → ℝ) : ℝ := (∑ y, wt hq σ y * f y) / nrm q V σ

theorem sum_wt (hq : 2 ≤ q) (σ : ℝ) : ∑ y : V → Bool, wt hq σ y = nrm q V σ := by
  have h1 : ∀ y : V → Bool, wt hq σ y =
      prodW (labelChain q hq) y + σ * (prodW (labelChain q hq) y * sgn y) := fun y => by
    unfold wt
    ring
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_add_distrib, ← Finset.mul_sum, sum_prodW, sum_prodW_sgn]
  rfl

omit [DecidableEq V] in
theorem sgn_eq_or {σ : ℝ} (hσ : σ * σ = 1) (y : V → Bool) : σ * sgn y = 1 ∨ σ * sgn y = -1 := by
  refine mul_self_eq_one_iff.1 ?_
  have h := sgn_mul_self y
  calc σ * sgn y * (σ * sgn y) = σ * σ * (sgn y * sgn y) := by ring
    _ = 1 := by rw [hσ, h, one_mul]

omit [DecidableEq V] in
theorem wt_nonneg (hq : 2 ≤ q) {σ : ℝ} (hσ : σ * σ = 1) (y : V → Bool) : 0 ≤ wt hq σ y := by
  refine mul_nonneg (prodW_pos _ y).le ?_
  rcases sgn_eq_or hσ y with h | h <;> rw [h] <;> norm_num

omit [DecidableEq V] in
theorem wt_eq_zero (hq : 2 ≤ q) {σ : ℝ} (hσ : σ * σ = 1) (y : V → Bool) (hy : sgn y ≠ σ) : wt hq σ y = 0 := by
  unfold wt
  rcases sgn_eq_or hσ y with h | h
  · refine absurd ?_ hy
    calc sgn y = σ * σ * sgn y := by rw [hσ, one_mul]
      _ = σ * (σ * sgn y) := mul_assoc _ _ _
      _ = σ := by rw [h, mul_one]
  · rw [h, add_neg_cancel, mul_zero]

omit [DecidableEq V] in
theorem half_le_nrm (hq : 2 ≤ q) [Nonempty V] {σ : ℝ} (hσ : σ * σ = 1) : 1 / 2 ≤ nrm q V σ := by
  have h0 := inv_cast_pos hq
  have h1 : (q : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos (two_le_cast hq)
  have h2 : (q : ℝ)⁻¹ ^ Fintype.card V ≤ (q : ℝ)⁻¹ :=
    pow_le_of_le_one h0.le (inv_cast_lt_one hq).le Fintype.card_pos.ne'
  have h3 : 0 ≤ (q : ℝ)⁻¹ ^ Fintype.card V := pow_nonneg h0.le _
  unfold nrm
  rcases mul_self_eq_one_iff.1 hσ with h | h <;> rw [h] <;> linarith only [h1, h2, h3]

theorem eqm_mem (hq : 2 ≤ q) [Nonempty V] {σ : ℝ} (hσ : σ * σ = 1) (f : (V → Bool) → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) : 0 ≤ eqm hq σ f ∧ eqm hq σ f ≤ 1 := by
  have hD : 0 < nrm q V σ := half_pos'.trans_le (half_le_nrm hq hσ)
  refine ⟨div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (wt_nonneg hq hσ y) (hf y).1) hD.le,
    (div_le_one hD).2 ?_⟩
  rw [← sum_wt (V := V) hq σ]
  exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (wt_nonneg hq hσ y) (hf y).2

/-- The gates keep the equilibrium for a given parity. -/
theorem sum_wt_run (hq : 2 ≤ q) {S : List (V × V)} (hS : ∀ e ∈ S, e.1 ≠ e.2) (σ : ℝ) (f : (V → Bool) → ℝ) :
    ∑ y, wt hq σ y * run (labelChain q hq) S f y = ∑ y, wt hq σ y * f y := by
  have h1 : ∀ (g : (V → Bool) → ℝ) (y : V → Bool), wt hq σ y * g y =
      prodW (labelChain q hq) y * (g y + σ * (sgn y * g y)) := fun g y => by
    unfold wt
    ring
  have h2 : ∀ y, run (labelChain q hq) S (fun y => f y + σ * (sgn y * f y)) y =
      run (labelChain q hq) S f y + σ * (sgn y * run (labelChain q hq) S f y) := fun y =>
    (run_add (labelChain q hq) S f (fun y => σ * (sgn y * f y)) y).trans
      (congrArg (fun r => run (labelChain q hq) S f y + r)
        ((run_const_mul (labelChain q hq) S σ (fun y => sgn y * f y) y).trans
          (congrArg (fun r => σ * r) (run_sgn_mul hq hS f y))))
  calc ∑ y, wt hq σ y * run (labelChain q hq) S f y =
        ∑ y, prodW (labelChain q hq) y * run (labelChain q hq) S (fun y => f y + σ * (sgn y * f y)) y :=
        Finset.sum_congr rfl fun y _ => by rw [h1 (run (labelChain q hq) S f) y, h2 y]
    _ = ∑ y, prodW (labelChain q hq) y * (f y + σ * (sgn y * f y)) :=
        sum_prodW_run (labelChain q hq) S hS fun y => f y + σ * (sgn y * f y)
    _ = ∑ y, wt hq σ y * f y := Finset.sum_congr rfl fun y _ => (h1 f y).symm

/-- A mixing list of gates brings every start of parity `σ` close to the equilibrium for the parity `σ`. -/
theorem mixes_eqm (hq : 2 ≤ q) [Nonempty V] {S : List (V × V)} (hS : ∀ e ∈ S, e.1 ≠ e.2) {z : ℝ}
    (h : MixesParity (labelChain q hq) S z) (f : (V → Bool) → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : V → Bool) {σ : ℝ}
    (hx : sgn x = σ) : |run (labelChain q hq) S f x - eqm hq σ f| ≤ z := by
  have hσ : σ * σ = 1 := by
    rw [← hx]
    exact sgn_mul_self x
  have hD : 0 < nrm q V σ := half_pos'.trans_le (half_le_nrm hq hσ)
  have h1 : nrm q V σ * run (labelChain q hq) S f x - ∑ y, wt hq σ y * f y =
      ∑ y, wt hq σ y * (run (labelChain q hq) S f x - run (labelChain q hq) S f y) := by
    rw [← sum_wt_run hq hS σ f, ← sum_wt (V := V) hq σ, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => (mul_sub _ _ _).symm
  have h2 : |nrm q V σ * run (labelChain q hq) S f x - ∑ y, wt hq σ y * f y| ≤ nrm q V σ * z := by
    rw [h1, ← sum_wt (V := V) hq σ, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (wt_nonneg hq hσ y)]
    by_cases hy : sgn y = σ
    · exact mul_le_mul_of_nonneg_left (h f hf x y (hx.trans hy.symm)) (wt_nonneg hq hσ y)
    · exact le_of_eq (by rw [wt_eq_zero hq hσ y hy, zero_mul, zero_mul])
  have h3 : nrm q V σ * eqm hq σ f = ∑ y, wt hq σ y * f y := by
    unfold eqm
    exact mul_div_cancel₀ _ hD.ne'
  rw [← h3, ← mul_sub, abs_mul, abs_of_pos hD] at h2
  exact le_of_mul_le_mul_left h2 hD

end Parity

/-! ## One cell -/

section Cell

variable {N a : ℕ}

/-- The labels of a cell from those outside and inside the hub. -/
def slotE (N a : ℕ) : (Fin N → Bool) × (Fin a → Bool) ≃ (Slot N a → Bool) where
  toFun p := Sum.elim p.1 p.2
  invFun y := (fun i => y (Sum.inl i), fun j => y (Sum.inr j))
  left_inv _ := rfl
  right_inv y := by
    funext u
    rcases u with i | j
    · rfl
    · rfl

theorem sum_slot (F : (Slot N a → Bool) → ℝ) :
    ∑ y, F y = ∑ Y : Fin N → Bool, ∑ u : Fin a → Bool, F (Sum.elim Y u) := by
  have h : ∑ p : (Fin N → Bool) × (Fin a → Bool), F (Sum.elim p.1 p.2) = ∑ y, F y :=
    Fintype.sum_equiv (slotE N a) (fun p => F (Sum.elim p.1 p.2)) F fun _ => rfl
  exact h.symm.trans (Fintype.sum_prod_type fun p : (Fin N → Bool) × (Fin a → Bool) => F (Sum.elim p.1 p.2))

theorem prodW_elim (C : PairChain) (Y : Fin N → Bool) (u : Fin a → Bool) :
    prodW C (Sum.elim Y u : Slot N a → Bool) = prodW C Y * prodW C u :=
  Fintype.prod_sum_type fun v : Fin N ⊕ Fin a => C.w (Sum.elim Y u v)

theorem sgn_elim (Y : Fin N → Bool) (u : Fin a → Bool) : sgn (Sum.elim Y u : Slot N a → Bool) = sgn Y * sgn u :=
  Fintype.prod_sum_type fun v : Fin N ⊕ Fin a => BlockEquilibration.spin (Sum.elim Y u v)

/-- In equilibrium for either parity, the labels of a cell outside the hub have nearly the product law. -/
theorem eqm_rest (hq : 2 ≤ q) (ha : 1 ≤ a) {σ : ℝ} (hσ : σ * σ = 1) (f : (Fin N → Bool) → ℝ)
    (hf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) :
    |eqm hq σ (fun y : Slot N a → Bool => f fun i => y (Sum.inl i)) - ∑ Y, prodW (labelChain q hq) Y * f Y| ≤
      4 * (1 / 2) ^ a := by
  have hne : Nonempty (Slot N a) := ⟨Sum.inr ⟨0, ha⟩⟩
  have hD := half_le_nrm (V := Slot N a) hq hσ
  have hD0 : 0 < nrm q (Slot N a) σ := half_pos'.trans_le hD
  have t0 := inv_cast_pos hq
  have t1 : (q : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos (two_le_cast hq)
  have ta0 : 0 ≤ (q : ℝ)⁻¹ ^ a := pow_nonneg t0.le a
  have ta : (q : ℝ)⁻¹ ^ a ≤ (1 / 2) ^ a := pow_le_pow_left₀ t0.le t1 a
  have hN0 : 0 ≤ (q : ℝ)⁻¹ ^ N := pow_nonneg t0.le N
  have hN1 : (q : ℝ)⁻¹ ^ N ≤ 1 := pow_le_one₀ t0.le (inv_cast_lt_one hq).le
  have hnrm : nrm q (Slot N a) σ = 1 + σ * ((q : ℝ)⁻¹ ^ N * (q : ℝ)⁻¹ ^ a) := by
    unfold nrm
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pow_add]
  have hu : ∑ u : Fin a → Bool, prodW (labelChain q hq) u * sgn u = (q : ℝ)⁻¹ ^ a := by
    rw [sum_prodW_sgn hq, Fintype.card_fin]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∑ Y : Fin N → Bool, prodW (labelChain q hq) Y * f Y := ⟨_, rfl⟩
  have hnum : ∑ y : Slot N a → Bool, wt hq σ y * f (fun i => y (Sum.inl i)) =
      ∑ Y : Fin N → Bool, prodW (labelChain q hq) Y * f Y * (1 + σ * (sgn Y * (q : ℝ)⁻¹ ^ a)) := by
    rw [sum_slot]
    refine Finset.sum_congr rfl fun Y _ => ?_
    have e1 : ∀ u : Fin a → Bool, wt hq σ (Sum.elim Y u : Slot N a → Bool) * f Y =
        prodW (labelChain q hq) Y * f Y * prodW (labelChain q hq) u +
          prodW (labelChain q hq) Y * f Y * (σ * sgn Y) * (prodW (labelChain q hq) u * sgn u) := by
      intro u
      unfold wt
      rw [prodW_elim, sgn_elim]
      ring
    have e2 : ∑ u : Fin a → Bool, wt hq σ (Sum.elim Y u : Slot N a → Bool) * f Y =
        prodW (labelChain q hq) Y * f Y * (1 + σ * (sgn Y * (q : ℝ)⁻¹ ^ a)) := by
      rw [Finset.sum_congr rfl fun u _ => e1 u, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu,
        sum_prodW]
      ring
    exact e2
  have hdiff : (∑ y : Slot N a → Bool, wt hq σ y * f fun i => y (Sum.inl i)) - nrm q (Slot N a) σ * m =
      ∑ Y : Fin N → Bool, prodW (labelChain q hq) Y *
        (f Y * (σ * sgn Y * (q : ℝ)⁻¹ ^ a - σ * ((q : ℝ)⁻¹ ^ N * (q : ℝ)⁻¹ ^ a))) := by
    rw [hnum, hnrm, hm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun Y _ => by ring
  have hbound : |(∑ y : Slot N a → Bool, wt hq σ y * f fun i => y (Sum.inl i)) - nrm q (Slot N a) σ * m| ≤
      2 * (q : ℝ)⁻¹ ^ a := by
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e1 : ∀ Y : Fin N → Bool, |prodW (labelChain q hq) Y *
        (f Y * (σ * sgn Y * (q : ℝ)⁻¹ ^ a - σ * ((q : ℝ)⁻¹ ^ N * (q : ℝ)⁻¹ ^ a)))| ≤
          prodW (labelChain q hq) Y * (2 * (q : ℝ)⁻¹ ^ a) := by
      intro Y
      rw [abs_mul, abs_of_pos (prodW_pos _ Y)]
      refine mul_le_mul_of_nonneg_left ?_ (prodW_pos _ Y).le
      rw [abs_mul, abs_of_nonneg (hf Y).1]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hf Y).2).trans ?_
      have p0 : 0 ≤ (q : ℝ)⁻¹ ^ N * (q : ℝ)⁻¹ ^ a := mul_nonneg hN0 ta0
      have p1 : (q : ℝ)⁻¹ ^ N * (q : ℝ)⁻¹ ^ a ≤ (q : ℝ)⁻¹ ^ a := mul_le_of_le_one_left ta0 hN1
      rcases sgn_eq_or hσ Y with h | h <;> rcases mul_self_eq_one_iff.1 hσ with h' | h' <;> rw [h, h'] <;>
        exact abs_le.2 ⟨by linarith only [p0, p1, ta0], by linarith only [p0, p1, ta0]⟩
    refine (Finset.sum_le_sum fun Y _ => e1 Y).trans_eq ?_
    rw [← Finset.sum_mul, sum_prodW, one_mul]
  have hE : nrm q (Slot N a) σ * eqm hq σ (fun y : Slot N a → Bool => f fun i => y (Sum.inl i)) =
      ∑ y : Slot N a → Bool, wt hq σ y * f fun i => y (Sum.inl i) := by
    unfold eqm
    exact mul_div_cancel₀ _ hD0.ne'
  rw [← hE, ← mul_sub, abs_mul, abs_of_pos hD0] at hbound
  rw [← hm]
  have hA := abs_nonneg (eqm hq σ (fun y : Slot N a → Bool => f fun i => y (Sum.inl i)) - m)
  have h1 := mul_le_mul_of_nonneg_right hD hA
  linarith only [h1, hbound, ta]

/-- After the scrambler of a cell, its labels outside the hub have nearly the product law. -/
theorem cell_mixes (hq : 2 ≤ q) (ha : 1 ≤ a) {s : List (Slot N a × Slot N a)} (hs : ∀ e ∈ s, e.1 ≠ e.2) {z : ℝ}
    (h : MixesParity (labelChain q hq) s z) (f : (Fin N → Bool) → ℝ) (hf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1)
    (x : Slot N a → Bool) :
    |run (labelChain q hq) s (fun y => f fun i => y (Sum.inl i)) x - ∑ Y, prodW (labelChain q hq) Y * f Y| ≤
      z + 4 * (1 / 2) ^ a := by
  have hne : Nonempty (Slot N a) := ⟨Sum.inr ⟨0, ha⟩⟩
  have h1 := mixes_eqm hq hs h (fun y => f fun i => y (Sum.inl i)) (fun y => hf _) x rfl
  have h2 := eqm_rest (N := N) hq ha (sgn_mul_self x) f hf
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  exact abs_le.2 ⟨by linarith only [h3.1, h4.1], by linarith only [h3.2, h4.2]⟩

/-- The law of the labels of a cell outside the hub after the gates `s`, from the start `x`. -/
def cellLaw (hq : 2 ≤ q) (s : List (Slot N a × Slot N a)) (x : Slot N a → Bool) (Y : Fin N → Bool) : ℝ :=
  run (labelChain q hq) s (fun y => if (fun i => y (Sum.inl i)) = Y then 1 else 0) x

theorem cellLaw_nonneg (hq : 2 ≤ q) (s : List (Slot N a × Slot N a)) (x : Slot N a → Bool) (Y : Fin N → Bool) :
    0 ≤ cellLaw hq s x Y :=
  (run_mem (labelChain q hq) s (fun y => by split_ifs <;> norm_num) x).1

theorem sum_cellLaw_mul (hq : 2 ≤ q) (s : List (Slot N a × Slot N a)) (x : Slot N a → Bool) (f : (Fin N → Bool) → ℝ) :
    ∑ Y, cellLaw hq s x Y * f Y = run (labelChain q hq) s (fun y => f fun i => y (Sum.inl i)) x := by
  have h1 : (fun y : Slot N a → Bool => f fun i => y (Sum.inl i)) =
      fun y => ∑ Y : Fin N → Bool, f Y * (if (fun i => y (Sum.inl i)) = Y then (1 : ℝ) else 0) := by
    funext y
    refine Eq.symm (Eq.trans (Finset.sum_eq_single (fun i => y (Sum.inl i)) (fun Y _ hY => ?_)
      fun h => absurd (Finset.mem_univ _) h) ?_)
    · rw [ite_eq_right (Ne.symm hY), mul_zero]
    · rw [ite_eq_left rfl, mul_one]
  have h2 : run (labelChain q hq) s (fun y => f fun i => y (Sum.inl i)) x = ∑ Y, f Y * cellLaw hq s x Y :=
    (congrArg (fun F => run (labelChain q hq) s F x) h1).trans
      (run_sum_mul (labelChain q hq) s f
        (fun (Y : Fin N → Bool) (y : Slot N a → Bool) => if (fun i => y (Sum.inl i)) = Y then (1 : ℝ) else 0) x)
  rw [h2]
  exact Finset.sum_congr rfl fun Y _ => mul_comm _ _

theorem sum_cellLaw (hq : 2 ≤ q) (s : List (Slot N a × Slot N a)) (x : Slot N a → Bool) :
    ∑ Y, cellLaw hq s x Y = 1 := by
  have h : ∑ Y, cellLaw hq s x Y * (1 : ℝ) = run (labelChain q hq) s (fun _ => (1 : ℝ)) x :=
    sum_cellLaw_mul hq s x fun _ => (1 : ℝ)
  rw [run_const] at h
  simp only [mul_one] at h
  exact h

theorem cellLaw_near (hq : 2 ≤ q) (ha : 1 ≤ a) {s : List (Slot N a × Slot N a)} (hs : ∀ e ∈ s, e.1 ≠ e.2) {z : ℝ}
    (h : MixesParity (labelChain q hq) s z) (x : Slot N a → Bool) :
    ∑ Y, |cellLaw hq s x Y - prodW (labelChain q hq) Y| ≤ 2 * (z + 4 * (1 / 2) ^ a) := by
  refine sum_abs_sub_le_of_test (fun Y => cellLaw hq s x Y) (fun Y => prodW (labelChain q hq) Y) fun f hf => ?_
  have h1 := cell_mixes hq ha hs h f hf x
  rw [← sum_cellLaw_mul hq s x f] at h1
  exact h1

end Cell

/-! ## All cells -/

section Sites

variable {T m N a : ℕ}

/-- After the scramblers of the cells, the labels outside the hub are independent for different cells. -/
theorem run_cellPart (hq : 2 ≤ q) (s : List (Slot N a × Slot N a)) (G : (Cell T m → Fin N → Bool) → ℝ)
    (x : Site T m N a → Bool) :
    run (labelChain q hq) (cellPart s) (fun y => G (rest y)) x =
      ∑ Z : Cell T m → Fin N → Bool, (∏ c, cellLaw hq s (fun u => x (c, u)) (Z c)) * G Z := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (Cell T m → Fin N → Bool) → Cell T m → (Slot N a → Bool) → ℝ,
      ∀ Z c, φ Z c = fun y => if (fun i => y (Sum.inl i)) = Z c then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  have hφ' : ∀ (Z : Cell T m → Fin N → Bool) (c : Cell T m) (y : Site T m N a → Bool),
      φ Z c (fun u => y (c, u)) = if rest y c = Z c then 1 else 0 :=
    fun Z c y => congrFun (hφ Z c) fun u => y (c, u)
  have h1 : (fun y : Site T m N a → Bool => G (rest y)) =
      fun y => ∑ Z : Cell T m → Fin N → Bool, G Z * ∏ c, φ Z c fun u => y (c, u) := by
    funext y
    refine Eq.symm (Eq.trans (Finset.sum_eq_single (rest y) (fun Z _ hZ => ?_)
      fun h => absurd (Finset.mem_univ _) h) ?_)
    · obtain ⟨c, hc⟩ := Function.ne_iff.1 hZ
      have h2 : φ Z c (fun u => y (c, u)) = 0 := (hφ' Z c y).trans (ite_eq_right (Ne.symm hc))
      have h3 : ∏ c, φ Z c (fun u => y (c, u)) = 0 := Finset.prod_eq_zero (Finset.mem_univ c) h2
      rw [h3, mul_zero]
    · have h3 : ∏ c, φ (rest y) c (fun u => y (c, u)) = 1 :=
        Finset.prod_eq_one fun c _ => (hφ' (rest y) c y).trans (ite_eq_left rfl)
      rw [h3, mul_one]
  have h4 : run (labelChain q hq) (cellPart s) (fun y : Site T m N a → Bool => G (rest y)) x =
      ∑ Z : Cell T m → Fin N → Bool, G Z *
        run (labelChain q hq) (cellPart s) (fun y => ∏ c, φ Z c fun u => y (c, u)) x :=
    (congrArg (fun F => run (labelChain q hq) (cellPart s) F x) h1).trans
      (run_sum_mul (labelChain q hq) (cellPart s) G
        (fun (Z : Cell T m → Fin N → Bool) (y : Site T m N a → Bool) => ∏ c, φ Z c fun u => y (c, u)) x)
  rw [h4]
  refine Finset.sum_congr rfl fun Z _ => ?_
  have h5 : run (labelChain q hq) (cellPart s) (fun y : Site T m N a → Bool => ∏ c, φ Z c fun u => y (c, u)) x =
      ∏ c, run (labelChain q hq) (blockOf c (cellPart s : List (Site T m N a × Site T m N a))) (φ Z c)
        fun u => x (c, u) := run_prod (labelChain q hq) (cellPart s) (cellPart_block s) (φ Z) x
  have h6 : ∀ c : Cell T m, run (labelChain q hq) (blockOf c (cellPart s : List (Site T m N a × Site T m N a))) (φ Z c)
      (fun u => x (c, u)) = cellLaw hq s (fun u => x (c, u)) (Z c) := by
    intro c
    rw [blockOf_cellPart, hφ]
    rfl
  rw [h5, Finset.prod_congr rfl fun c _ => h6 c, mul_comm]

/-! ## The hub -/

/-- The labels of all sites from those outside the hub and those of the hub. -/
def glue (Y : Cell T m → Fin N → Bool) (y : Hub T m a → Bool) (v : Site T m N a) : Bool :=
  Sum.elim (Y v.1) (fun j => y (v.1, j)) v.2

theorem extend_hub (y : Hub T m a → Bool) (x : Site T m N a → Bool) :
    Function.extend hubSite y x = glue (rest x) y := by
  funext v
  obtain ⟨c, u⟩ := v
  rcases u with i | j
  · have h : ¬ ∃ h : Hub T m a, hubSite h = ((c, Sum.inl i) : Site T m N a) := by
      rintro ⟨h, hh⟩
      exact Sum.inr_ne_inl (congrArg Prod.snd hh)
    rw [Function.extend_apply' _ _ _ h]
    rfl
  · exact hubSite_injective.extend_apply y x ((c, j) : Hub T m a)

theorem sgn_sites (x : Site T m N a → Bool) : sgn x = (∏ c, sgn (rest x c)) * sgn (x ∘ hubSite) := by
  have h1 : sgn x = ∏ c : Cell T m, ∏ u : Slot N a, BlockEquilibration.spin (x (c, u)) :=
    Fintype.prod_prod_type fun v : Site T m N a => BlockEquilibration.spin (x v)
  have h2 : ∀ c : Cell T m, ∏ u : Slot N a, BlockEquilibration.spin (x (c, u)) =
      sgn (rest x c) * ∏ j : Fin a, BlockEquilibration.spin (x (c, Sum.inr j)) := fun c =>
    Fintype.prod_sum_type fun u : Fin N ⊕ Fin a => BlockEquilibration.spin (x (c, u))
  have h3 : sgn (x ∘ hubSite) = ∏ c : Cell T m, ∏ j : Fin a, BlockEquilibration.spin (x (c, Sum.inr j)) :=
    Fintype.prod_prod_type fun h : Hub T m a => BlockEquilibration.spin (x (hubSite h))
  rw [h1, h3, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun c _ => h2 c

theorem prod_sgn_mul_self (Y : Cell T m → Fin N → Bool) : (∏ c, sgn (Y c)) * ∏ c, sgn (Y c) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun c _ => sgn_mul_self (Y c)

/-- The mean of `F` when the hub is in equilibrium for the parity that the other labels leave. -/
def hubMean (hq : 2 ≤ q) (σ : ℝ) (F : (Site T m N a → Bool) → ℝ) (Y : Cell T m → Fin N → Bool) : ℝ :=
  eqm hq (σ * ∏ c, sgn (Y c)) fun y : Hub T m a → Bool => F (glue Y y)

theorem nonempty_hub (T m : ℕ) (ha : 1 ≤ a) : Nonempty (Hub T m a) :=
  ⟨((fun _ => false, ⟨0, Nat.two_pow_pos m⟩), ⟨0, ha⟩)⟩

theorem hubMean_mem (hq : 2 ≤ q) (ha : 1 ≤ a) {σ : ℝ} (hσ : σ * σ = 1) (F : (Site T m N a → Bool) → ℝ)
    (hF : ∀ y, 0 ≤ F y ∧ F y ≤ 1) (Y : Cell T m → Fin N → Bool) : 0 ≤ hubMean hq σ F Y ∧ hubMean hq σ F Y ≤ 1 := by
  have hne : Nonempty (Hub T m a) := nonempty_hub T m ha
  have h1 : (σ * ∏ c, sgn (Y c)) * (σ * ∏ c, sgn (Y c)) = 1 := by
    have h2 := prod_sgn_mul_self Y
    calc (σ * ∏ c, sgn (Y c)) * (σ * ∏ c, sgn (Y c)) = σ * σ * ((∏ c, sgn (Y c)) * ∏ c, sgn (Y c)) := by ring
      _ = 1 := by rw [hσ, h2, one_mul]
  exact eqm_mem hq h1 (fun y => F (glue Y y)) fun y => hF _

/-- The last scrambler of the hub. -/
theorem hub_mixes (hq : 2 ≤ q) (ha : 1 ≤ a) {r : List (Hub T m a × Hub T m a)} (hr : ∀ e ∈ r, e.1 ≠ e.2) {z : ℝ}
    (h : MixesParity (labelChain q hq) r z) (F : (Site T m N a → Bool) → ℝ) (hF : ∀ y, 0 ≤ F y ∧ F y ≤ 1) {σ : ℝ}
    (x : Site T m N a → Bool) (hx : sgn x = σ) :
    |run (labelChain q hq) (hubPart r) F x - hubMean hq σ F (rest x)| ≤ z := by
  have hne : Nonempty (Hub T m a) := nonempty_hub T m ha
  have h1 : run (labelChain q hq) (hubPart r) F x =
      run (labelChain q hq) r (fun y => F (glue (rest x) y)) (x ∘ hubSite) := by
    have h2 : (fun y : Hub T m a → Bool => F (Function.extend hubSite y x)) = fun y => F (glue (rest x) y) :=
      funext fun y => congrArg F (extend_hub y x)
    exact (run_embed (labelChain q hq) hubSite_injective r F x).trans
      (congrArg (fun F' => run (labelChain q hq) r F' (x ∘ hubSite)) h2)
  have h3 : sgn (x ∘ hubSite) = σ * ∏ c, sgn (rest x c) := by
    have h4 := prod_sgn_mul_self (rest x)
    rw [← hx, sgn_sites x]
    linear_combination (-sgn (x ∘ hubSite)) * h4
  rw [h1]
  exact mixes_eqm hq hr h (fun y => F (glue (rest x) y)) (fun y => hF _) (x ∘ hubSite) h3

/-- Gates of the hub do not change the labels outside. -/
theorem run_hubPart_rest (C : PairChain) (r : List (Hub T m a × Hub T m a)) (G : (Cell T m → Fin N → Bool) → ℝ) :
    run C (hubPart r) (fun y : Site T m N a → Bool => G (rest y)) = fun y => G (rest y) := by
  refine run_of_indep C (hubPart r) fun e he x b b' => ?_
  obtain ⟨e', _, rfl⟩ := List.mem_map.1 he
  refine congrArg G (funext fun c => funext fun i => ?_)
  have h1 : ∀ h : Hub T m a, ((c, Sum.inl i) : Site T m N a) ≠ hubSite h := fun h hh =>
    Sum.inl_ne_inr (congrArg Prod.snd hh)
  change Function.update (Function.update x (hubSite e'.1) b) (hubSite e'.2) b' (c, Sum.inl i) = x (c, Sum.inl i)
  rw [Function.update_of_ne (h1 e'.2), Function.update_of_ne (h1 e'.1)]

theorem cellPart_ne {s : List (Slot N a × Slot N a)} (hs : ∀ e ∈ s, e.1 ≠ e.2) :
    ∀ e ∈ (cellPart s : List (Site T m N a × Site T m N a)), e.1 ≠ e.2 := by
  intro e he
  unfold cellPart at he
  obtain ⟨c, _, h⟩ := List.mem_flatMap.1 he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 h
  exact fun hh => hs e' he' (congrArg Prod.snd hh)

theorem hubPart_ne {r : List (Hub T m a × Hub T m a)} (hr : ∀ e ∈ r, e.1 ≠ e.2) :
    ∀ e ∈ (hubPart r : List (Site T m N a × Site T m N a)), e.1 ≠ e.2 := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  exact fun hh => hr e' he' (hubSite_injective hh)

theorem append_ne {V : Type} {S S' : List (V × V)} (h : ∀ e ∈ S, e.1 ≠ e.2) (h' : ∀ e ∈ S', e.1 ≠ e.2) :
    ∀ e ∈ S ++ S', e.1 ≠ e.2 := fun e he => (List.mem_append.1 he).elim (h e) (h' e)

/-- From the second scrambler of the cells on, all starts of parity `σ` give nearly the same mean. -/
theorem second_half (hq : 2 ≤ q) (ha : 1 ≤ a) {s : List (Slot N a × Slot N a)} {r r' : List (Hub T m a × Hub T m a)}
    {M : List (Site T m N a × Site T m N a)} {z₁ z₂ z₃ δ : ℝ} (hs : ∀ e ∈ s, e.1 ≠ e.2) (hr : ∀ e ∈ r, e.1 ≠ e.2)
    (hr' : ∀ e ∈ r', e.1 ≠ e.2) (hM : ∀ e ∈ M, e.1 ≠ e.2) (h1 : MixesParity (labelChain q hq) s z₁)
    (h2 : MixesParity (labelChain q hq) r' z₂) (h3 : 2 * (z₁ + 4 * (1 / 2) ^ a) ≤ z₃)
    (hmid : MidMixes (labelChain q hq) M z₃ δ) (F : (Site T m N a → Bool) → ℝ) (hF : ∀ y, 0 ≤ F y ∧ F y ≤ 1) {σ : ℝ}
    (hσ : σ * σ = 1) (y : Site T m N a → Bool) (hy : sgn y = σ) :
    |run (labelChain q hq) (cellPart s ++ hubPart r ++ M) (run (labelChain q hq) (hubPart r') F) y -
      ∑ Y : Cell T m → Fin N → Bool, (∏ c, prodW (labelChain q hq) (Y c)) * hubMean hq σ F Y| ≤ z₂ + δ := by
  have hS := append_ne (append_ne (cellPart_ne (T := T) (m := m) hs) (hubPart_ne (N := N) hr)) hM
  -- the last scrambler of the hub
  have k1 := run_abs_sub_le_on (labelChain q hq) (cellPart s ++ hubPart r ++ M) (fun y => sgn y = σ)
    (sgn_inv hq hS σ) (f := run (labelChain q hq) (hubPart r') F) (f' := fun x => hubMean hq σ F (rest x))
    (u := fun _ => z₂) (fun x hx => hub_mixes hq ha hr' h2 F hF x hx) y hy
  rw [run_const (labelChain q hq) (cellPart s ++ hubPart r ++ M) z₂ y] at k1
  -- the middle part
  obtain ⟨G, hG, hGδ⟩ := hmid (fun c => cellLaw hq s fun u => y (c, u)) (fun c Y => cellLaw_nonneg hq s _ Y)
    (fun c => sum_cellLaw hq s _) (fun c => (cellLaw_near hq ha hs h1 _).trans h3) (hubMean hq σ F)
    (hubMean_mem hq ha hσ F hF)
  have k2 : run (labelChain q hq) M (fun x => hubMean hq σ F (rest x)) = fun x => G (rest x) := funext hG
  have k3 : run (labelChain q hq) (cellPart s ++ hubPart r ++ M) (fun x => hubMean hq σ F (rest x)) y =
      ∑ Z : Cell T m → Fin N → Bool, (∏ c, cellLaw hq s (fun u => y (c, u)) (Z c)) * G Z := by
    rw [run_append, run_append, k2, run_hubPart_rest (labelChain q hq) r G]
    exact run_cellPart hq s G y
  rw [k3] at k1
  have k4 := abs_le.1 k1
  have k5' : |∑ Z : Cell T m → Fin N → Bool, (∏ c, cellLaw hq s (fun u => y (c, u)) (Z c)) * G Z -
      ∑ Y : Cell T m → Fin N → Bool, (∏ c, prodW (labelChain q hq) (Y c)) * hubMean hq σ F Y| ≤ δ := hGδ
  have k5 := abs_le.1 k5'
  exact abs_le.2 ⟨by linarith only [k4.1, k5.1], by linarith only [k4.2, k5.2]⟩

end Sites

end LabHub

open LabHub

/-- **The circuit mixes the labels of given parity if its pieces do.** -/
theorem labelHub (q : ℕ) (hq : 2 ≤ q) : LabelHub q hq := by
  intro T m N a s r r' M Rest z₁ z₂ z₃ δ ha hs hr hr' hM h1 h2 h2' h3 hmid f hf x x' hxx
  have hσ : sgn x * sgn x = 1 := sgn_mul_self x
  have hF : ∀ y, 0 ≤ run (labelChain q hq) Rest f y ∧ run (labelChain q hq) Rest f y ≤ 1 :=
    fun y => run_mem (labelChain q hq) Rest hf y
  have hS : ∀ e ∈ (cellPart s ++ hubPart r : List (Site T m N a × Site T m N a)), e.1 ≠ e.2 :=
    append_ne (cellPart_ne hs) (hubPart_ne hr)
  have key : ∀ y : Site T m N a → Bool, sgn y = sgn x →
      |run (labelChain q hq) (cellPart s ++ hubPart r)
        (run (labelChain q hq) (cellPart s ++ hubPart r ++ M)
          (run (labelChain q hq) (hubPart r') (run (labelChain q hq) Rest f))) y -
        ∑ Y : Cell T m → Fin N → Bool, (∏ c, prodW (labelChain q hq) (Y c)) *
          hubMean hq (sgn x) (run (labelChain q hq) Rest f) Y| ≤ z₂ + δ := fun y hy =>
    run_near_const hq hS (fun y' hy' => second_half hq ha hs hr hr' (fun e he => (hM e he).1) h1 h2' h3 hmid
      (run (labelChain q hq) Rest f) hF hσ y' hy') y hy
  have e : run (labelChain q hq)
      (cellPart s ++ hubPart r ++ cellPart s ++ hubPart r ++ M ++ hubPart r' ++ Rest) f =
      run (labelChain q hq) (cellPart s ++ hubPart r)
        (run (labelChain q hq) (cellPart s ++ hubPart r ++ M)
          (run (labelChain q hq) (hubPart r') (run (labelChain q hq) Rest f))) := by
    simp only [run_append]
  rw [e]
  have k1 := abs_le.1 (key x rfl)
  have k2 := abs_le.1 (key x' hxx.symm)
  have p1 := mixes_nonneg h1
  have p2 := mixes_nonneg h2
  have p3 : (0 : ℝ) ≤ 7 * 2 ^ (T + m) * (1 / 2) ^ a := by positivity
  unfold hubErr
  exact abs_le.2 ⟨by linarith only [k1.1, k2.2, p1, p2, p3], by linarith only [k1.2, k2.1, p1, p2, p3]⟩

end HubCircuit

end StrongDesign

end

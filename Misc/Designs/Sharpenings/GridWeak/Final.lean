import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.TwoCopies.Criteria.RandomEdgeSameTypes
import Designs.Weak.Relative.HigherMoments.RandomEdges.UntouchedSites
import Designs.Weak.Relative.SecondMoments.Brickwork.Proof
import Misc.Designs.Sharpenings.GridWeak.Conflicts
import Misc.Designs.Sharpenings.GridWeak.Site
import Misc.Designs.Sharpenings.GridWeak.Statement

/-!
# Grid brickwork, two copies, weak relative error: proof

`isRelativeDesign_of_shells`: relative error of a circuit on any graph with boxes and connected shells (`ShellGeom`),
from a bound on the weight, over the last layers, of the sets in a box. By `near_site` the flip of an edge changes the
ratio of the kernel to its stationary law little; the flips along a spanning tree connect all labels of equal parity
(`flips_tree`), and the row sums of the kernel are one (`ratio_of_compare_col`).

`gridWeakRel` proves `GridWeakRel` from it: `wt_grid_le` bounds the weight, `exists_params` chooses the depths of the
phases.
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)

variable {n L D R N : ℕ}

/-- `ratio_of_compare` for a fixed starting label: the ratios of the kernel to the stationary law differ at most by the
factor `c`. -/
theorem ratio_of_compare_col {q c : ℝ} (hq : 1 < q) (hc : 0 < c) {S : List (Gate n)} {σ : Config n}
    (h : ∀ τ τ', parity τ = parity σ → parity τ' = parity σ →
      c * (schedKernel q S σ τ / piWeight q τ) ≤ schedKernel q S σ τ' / piWeight q τ')
    (τ : Config n) (hτ : parity σ = parity τ) :
    c ≤ schedKernel q S σ τ / sectorWeight q τ ∧ schedKernel q S σ τ / sectorWeight q τ ≤ 1 / c := by
  have e : ∀ y, schedKernel q S.reverse y σ / piWeight q σ = schedKernel q S σ y / piWeight q y := fun y => by
    rw [div_eq_div_iff (piWeight_pos hq σ).ne' (piWeight_pos hq y).ne']
    linarith only [sched_balance (r := q) S σ y]
  have h1 := ratio_of_compare hq hc (S := S.reverse) (τ := σ) (fun y y' hy hy' => by
    have := h y y' hy hy'
    rwa [← e, ← e, ← mul_div_assoc, div_le_div_iff_of_pos_right (piWeight_pos hq σ)] at this) τ hτ.symm
  rwa [sectorWeight, div_div_eq_mul_div, mul_div_right_comm, e, hτ, ← mul_div_right_comm, ← div_div_eq_mul_div,
    ← sectorWeight] at h1

/-- Two labels of equal parity that agree on all sites but `0` are equal. -/
private theorem eq_of_parity {x y : Config n} (hxy : parity x = parity y) (h : ∀ i : Fin n, 1 ≤ i.1 → x i = y i) :
    x = y := by
  have hr : ∀ z : Config n, parity (z ∘ Fin.rev) = parity z := fun z =>
    Equiv.prod_comp Fin.revPerm fun i => spin (z i)
  have h1 := eq_of_parity_eq (x := x ∘ Fin.rev) (y := y ∘ Fin.rev) (by rw [hr, hr, hxy]) fun i hi =>
    h _ (by rw [Fin.val_rev]; omega)
  funext i
  simpa using congrFun h1 (Fin.rev i)

/-- If the flips along the edges of a rooted tree change `f` at most by the factors `w`, two labels of equal parity
have values within the product of the factors. -/
theorem flips_tree {f : Config n → ℝ} (hf : ∀ x, 0 ≤ f x) (par : Fin n → Fin n)
    (hpar : ∀ x : Fin n, x.1 ≠ 0 → (par x).1 < x.1) (w : Fin n → ℝ) (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1)
    (h : ∀ (x : Fin n) (hx : x.1 ≠ 0), FlipLe f ⟨x, par x, fun he => (hpar x hx).ne (congrArg Fin.val he.symm)⟩ (w x))
    {x y : Config n} (hxy : parity x = parity y) : (∏ i, w i) * f x ≤ f y := by
  set v : ℕ → ℝ := fun i => if hi : i < n then w ⟨i, hi⟩ else 1 with hv
  have hv0 : ∀ i, 0 ≤ v i := fun i => by simp only [hv]; split_ifs <;> [exact h0 _; exact zero_le_one]
  have hv1 : ∀ i, v i ≤ 1 := fun i => by simp only [hv]; split_ifs <;> [exact h1 _; exact le_rfl]
  -- the sites are corrected from the largest one down
  have key : ∀ k ≤ n, ∀ x : Config n, parity x = parity y → (∀ i : Fin n, k ≤ i.1 → x i = y i) →
      (∏ i ∈ range k, v i) * f x ≤ f y := by
    intro k
    induction k with
    | zero => exact fun _ x _ hx => by rw [funext fun i => hx i (Nat.zero_le _)]; simp
    | succ k ih =>
      intro hk x hxy hx
      have hP : 0 ≤ ∏ i ∈ range k, v i := Finset.prod_nonneg fun i _ => hv0 i
      rw [Finset.prod_range_succ, mul_assoc]
      by_cases hxk : x ⟨k, hk⟩ = y ⟨k, hk⟩
      · refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hf x) (hv1 k)) hP).trans
          (ih (Nat.le_of_succ_le hk) x hxy fun i hi => ?_)
        rcases hi.eq_or_lt with hi | hi
        · rwa [show i = ⟨k, hk⟩ from Fin.ext hi.symm]
        · exact hx i hi
      · have hk0 : k ≠ 0 := by
          rintro rfl
          exact hxk (congrFun (eq_of_parity hxy hx) _)
        have hp := hpar ⟨k, hk⟩ hk0
        have hfl := h ⟨k, hk⟩ hk0
        set e : Gate n := ⟨⟨k, hk⟩, par ⟨k, hk⟩, fun he => hp.ne (congrArg Fin.val he.symm)⟩ with he
        have hvk : v k * f x ≤ f (e.flip x) := by
          have := hfl (e.flip x)
          rw [BlockEquilibration.flip_flip] at this
          simp only [hv]
          rwa [dite_eq_left (show k < n from hk)]
        refine (mul_le_mul_of_nonneg_left hvk hP).trans
          (ih (Nat.le_of_succ_le hk) _ ((parity_gate_flip e x).trans hxy) fun i hi => ?_)
        rcases hi.eq_or_lt with hi | hi
        · rw [show i = e.fst from Fin.ext hi.symm, flip_fst]
          revert hxk
          rw [he]
          cases x ⟨k, hk⟩ <;> cases y ⟨k, hk⟩ <;> simp
        · have h2 : i ≠ e.fst := fun h => hi.ne (congrArg Fin.val h).symm
          have h3 : i ≠ e.snd := fun h => by
            have := congrArg Fin.val h
            simp only [he] at this
            simp only at hp
            omega
          simpa [Gate.flip, h2, h3] using hx i hi
  have := key n le_rfl x hxy fun i hi => absurd i.2 (by omega)
  rwa [Finset.prod_range, Finset.prod_congr rfl fun i _ => show v i.1 = w i by simp [hv]] at this

/-! ## The parameters -/

private theorem log_le_nat {a : ℝ} (ha : 0 < a) (k : ℕ) (h : a ≤ 2.7 ^ k) : Real.log a ≤ k := by
  rw [Real.log_le_iff_le_exp ha, ← mul_one (k : ℝ), Real.exp_nat_mul]
  exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k)

private theorem exp_neg_le {a b x : ℝ} (hx : 0 < x) (h : a ≤ Real.log x - b) : Real.exp a * Real.exp b ≤ x := by
  rw [← Real.exp_add, ← Real.exp_log hx, Real.exp_le_exp]
  linarith

/-- `T₀` is at most the depth of the theorem, and the boxes have radius at most `B/2`. -/
private theorem params_arith {D Λ ℓ e X y R : ℝ} (hD : 2 ≤ D) (hΛ : Λ = 1 + (D * ℓ + e)) (he : 0 ≤ e) (hℓ : 6 ≤ ℓ)
    (hXℓ : X ≤ ℓ) (hX0 : 0 ≤ X) (hy : 0 ≤ y) (hX : X ≤ 6 + D + 2 * y) (hR : 1 / 5 ≤ R) {w₁ w₂ P m T : ℝ}
    (hT : T = 2 * D * (w₁ + w₂ + (P + 1))) (hT0 : 0 ≤ T) (hw₁ : w₁ ≤ 9 * (2 + D * X) + 1)
    (hw₂ : w₂ ≤ 18 * (2 + D * X) + 1) (hP : P ≤ ℓ / (4 * R) + (e + 5 + D * X) / (2 * R) + 1)
    (hm : m ≤ 3 + (D * ℓ + e) + 1) :
    T ≤ D * ℓ / (2 * R) + 10 * D * e + 500 * D ^ 3 * (1 + y) ∧
      2 * (1 + m * (2 * T + 2) + T) + 3 ≤ 1000 * D * Λ ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hD0 : 0 < D := by linarith
  have hDX : 0 ≤ D * X := mul_nonneg hD0.le hX0
  have hDℓ : 12 ≤ D * ℓ := by nlinarith only [hD, hℓ]
  have hDXℓ : D * X ≤ D * ℓ := mul_le_mul_of_nonneg_left hXℓ hD0.le
  have hinv : 1 / R ≤ 5 := by rw [div_le_iff₀ hR0]; linarith
  -- the leading term apart
  have h1 : T ≤ D * ℓ / (2 * R) + D * (5 * e + 59 * (D * X) + 141) := by
    have h2 : (e + 5 + D * X) * (1 / R) ≤ (e + 5 + D * X) * 5 := mul_le_mul_of_nonneg_left hinv (by linarith)
    have h3 : w₁ + w₂ + (P + 1) ≤ ℓ / (4 * R) + (e + 5 + D * X) * 5 / 2 + 58 + 27 * (D * X) := by
      have : (e + 5 + D * X) / (2 * R) = (e + 5 + D * X) * (1 / R) / 2 := by field_simp
      linarith only [hw₁, hw₂, hP, h2, this]
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * D)
    rw [hT]
    refine h4.trans (le_of_eq ?_)
    field_simp
    ring
  constructor
  · have h2 : D * (59 * (D * X)) ≤ 59 * D ^ 2 * (6 + D + 2 * y) := by
      have := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 59 * D ^ 2)
      linarith only [this]
    have h3 : 2 * D ^ 2 ≤ D ^ 3 := by nlinarith only [mul_nonneg (sq_nonneg D) (sub_nonneg.2 hD)]
    have h4 : 2 * D ≤ D ^ 2 := by nlinarith only [mul_nonneg hD0.le (sub_nonneg.2 hD)]
    have h5 := mul_le_mul_of_nonneg_right h3 hy
    have h6 := mul_nonneg hD0.le he
    have h7 : 0 ≤ D ^ 3 * y := by positivity
    have h8 : 0 ≤ D ^ 3 := by positivity
    linarith only [h1, h2, h3, h4, h5, h6, h7, h8]
  · have hΛ13 : 13 ≤ Λ := by linarith
    have h2 : D * ℓ / (2 * R) ≤ 5 / 2 * (D * ℓ) := by
      have := mul_le_mul_of_nonneg_left hinv (by linarith : 0 ≤ D * ℓ)
      have e2 : D * ℓ / (2 * R) = D * ℓ * (1 / R) / 2 := by field_simp
      linarith only [this, e2]
    have h3 : T ≤ 100 * (D * Λ) := by
      have h4 : D * (5 * e + 59 * (D * X) + 141) ≤ D * (70 * Λ) :=
        mul_le_mul_of_nonneg_left (by linarith) hD0.le
      have h5 : 2 * Λ ≤ D * Λ := mul_le_mul_of_nonneg_right hD (by linarith)
      linarith
    have h4 : m ≤ 2 * Λ := by linarith
    have h5 : 26 ≤ D * Λ := by nlinarith only [hD, hΛ13]
    have h6 : m * (2 * T + 2) ≤ 2 * Λ * (2 * (100 * (D * Λ)) + 2) :=
      mul_le_mul h4 (by linarith) (by linarith) (by linarith)
    have h7 : 13 * (D * Λ) ≤ D * Λ * Λ := by nlinarith only [h5, hΛ13]
    have h8 : 2 * Λ ≤ D * Λ := mul_le_mul_of_nonneg_right hD (by linarith)
    nlinarith only [h3, h5, h6, h7, h8]

/-- The parameters exist. -/
theorem exists_params {q ε : ℝ} (hq : 2 ≤ q) (hD : 2 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : 1000 * D * (1 + Real.log ((L : ℝ) ^ D / ε)) ^ 2 ≤ L) :
    ∃ (w₁ w₂ P m T₀ : ℕ) (B : ℝ), T₀ = 2 * D * (w₁ + w₂ + (P + 1)) ∧ 2 * (rad m T₀ : ℝ) + 3 ≤ B ∧ B ≤ L ∧
      (1 - pPrime q) ^ w₁ * B ^ D ≤ 1 / 3 ∧ 3 * B ^ D * (1 - pPrime q / 2) ^ w₂ ≤ 1 ∧
      (L : ℝ) * eta q ^ (4 * P) ≤ ε / (72 * B ^ D) ∧ eta q ^ (D * P) ≤ ε / (72 * B ^ D) ∧
      (L : ℝ) ^ D * (1 / 3) ^ m ≤ ε / 8 ∧
      (T₀ : ℝ) ≤ Real.log ((L : ℝ) ^ D) / (2 * Real.log ((q ^ 2 + 1) / (2 * q))) + 10 * D * Real.log (1 / ε) +
        500 * D ^ 3 * (1 + Real.log (1 + Real.log ((L : ℝ) ^ D / ε))) := by
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hr0 := eta_pos' hq
  -- `L` is positive, as the logarithm is not `-1`
  have hL0 : (0 : ℝ) < L := by
    rcases (Nat.cast_nonneg L : (0 : ℝ) ≤ L).eq_or_lt with h | h
    · rw [← h, zero_pow (by omega), zero_div, Real.log_zero] at hL
      nlinarith only [hL, hD2]
    · exact h
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (Nat.cast_pos.1 hL0 : 0 < L)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log L := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Real.log (1 / ε) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = Real.log ((q ^ 2 + 1) / (2 * q)) := ⟨_, rfl⟩
  have he' : Real.log ε = -e := by rw [he, one_div, Real.log_inv, neg_neg]
  have he0 : 0 ≤ e := he ▸ Real.log_nonneg ((one_le_div hε).2 hε1)
  have hℓ0 : 0 ≤ ℓ := hℓ ▸ Real.log_nonneg hL1
  have hlogn : Real.log ((L : ℝ) ^ D / ε) = D * ℓ + e := by
    rw [Real.log_div (by positivity) hε.ne', Real.log_pow, he', hℓ, sub_neg_eq_add]
  have hRr : Real.log (eta q) = -R := by rw [hR, ← Real.log_inv, inv_div, eta]
  have hR5 : 1 / 5 ≤ R := by
    have := Real.log_le_sub_one_of_pos hr0
    linarith [eta_le_four_fifths hq]
  have hR0 : 0 < R := by linarith
  rw [hlogn] at hL ⊢
  rw [Real.log_pow, ← hℓ, ← he, ← hR]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 1 + (D * ℓ + e) := ⟨_, rfl⟩
  rw [← hΛ] at hL ⊢
  have hΛ1 : 1 ≤ Λ := by linarith [mul_nonneg hD0.le hℓ0]
  have hy := Real.log_nonneg hΛ1
  have hB0 : 0 < 1000 * D * Λ ^ 2 := by positivity
  obtain ⟨X, hX⟩ : ∃ X, X = Real.log (1000 * D * Λ ^ 2) := ⟨_, rfl⟩
  have hXℓ : X ≤ ℓ := by rw [hX, hℓ]; exact Real.log_le_log hB0 hL
  have hX6 : 6 ≤ X := by
    rw [hX, Real.le_log_iff_exp_le hB0]
    have h1 : Real.exp 6 ≤ 3 ^ 6 := by
      rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 6
    nlinarith only [h1, hD2, hΛ1]
  have hXle : X ≤ 6 + D + 2 * Real.log Λ := by
    have h1 : Real.log 1000 ≤ 7 := by exact_mod_cast log_le_nat (a := 1000) (by norm_num) 7 (by norm_num)
    have h2 := Real.log_le_sub_one_of_pos hD0
    rw [hX, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hD0.ne', Real.log_pow]
    push_cast
    linarith only [h1, h2]
  have hBD : (1000 * D * Λ ^ 2) ^ D = Real.exp (D * X) := by rw [hX, Real.exp_nat_mul, Real.exp_log hB0]
  have hDX : 0 ≤ D * X := by positivity
  have hrpow : ∀ k : ℕ, eta q ^ k = Real.exp (-(k * R)) := fun k => by
    rw [← mul_neg, ← hRr, Real.exp_nat_mul, Real.exp_log hr0]
  -- the rate of the partition process
  have hγ : 1 / 9 ≤ pPrime q := by
    have h1 : 1 / 3 ≤ (q - 1) / (q + 1) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    unfold pPrime
    nlinarith only [h1]
  have hγ1 := pPrime_le_one (by linarith : 1 < q)
  have hdecay : ∀ (a : ℝ) (w : ℕ), 0 ≤ 1 - a → (1 - a) ^ w ≤ Real.exp (-(w * a)) := fun a w ha => by
    rw [← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ ha (by linarith [Real.add_one_le_exp (-a)]) w
  have hδ : Real.log (ε / (72 * Real.exp (D * X))) ≥ -e - 5 - D * X := by
    have h1 : Real.log 72 ≤ 5 := by exact_mod_cast log_le_nat (a := 72) (by norm_num) 5 (by norm_num)
    rw [Real.log_div hε.ne' (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, he']
    linarith only [h1]
  have hceil : ∀ {a : ℝ}, 0 ≤ a → (⌈a⌉₊ : ℝ) ≤ a + 1 := fun ha => (Nat.ceil_lt_add_one ha).le
  set w₁ := ⌈9 * (2 + D * X)⌉₊ with hw₁
  set w₂ := ⌈18 * (2 + D * X)⌉₊ with hw₂
  set P := ⌈ℓ / (4 * R) + (e + 5 + D * X) / (2 * R)⌉₊ with hP
  set m := ⌈3 + (D * ℓ + e)⌉₊ with hm
  have h₁ : 9 * (2 + D * X) ≤ w₁ := Nat.le_ceil _
  have h₂ : 18 * (2 + D * X) ≤ w₂ := Nat.le_ceil _
  have h₃ : ℓ / (4 * R) + (e + 5 + D * X) / (2 * R) ≤ P := Nat.le_ceil _
  have h₄ : 3 + (D * ℓ + e) ≤ m := Nat.le_ceil _
  have h₃' : ℓ + 2 * (e + 5 + D * X) ≤ 4 * P * R := by
    have := mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ 4 * R)
    have e2 : (ℓ / (4 * R) + (e + 5 + D * X) / (2 * R)) * (4 * R) = ℓ + 2 * (e + 5 + D * X) := by
      field_simp
      ring
    linarith only [this, e2]
  have h13 : Real.log (1 / 3) ≥ -2 := by
    rw [ge_iff_le, Real.le_log_iff_exp_le (by norm_num), Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = 2 * D * (w₁ + w₂ + (P + 1)) := ⟨_, rfl⟩
  obtain ⟨hA, hA'⟩ := params_arith (T := T₀) hD2 hΛ he0 (hX6.trans hXℓ) hXℓ (by linarith) hy hXle hR5
    (by rw [hT₀]; push_cast; ring) (Nat.cast_nonneg _) (hceil (by positivity))
    (hceil (by positivity)) (hceil (by positivity)) (hceil (by positivity))
  refine ⟨w₁, w₂, P, m, T₀, 1000 * D * Λ ^ 2, hT₀, ?_, hL, ?_, ?_, ?_, ?_, ?_, hA⟩
  · unfold rad
    push_cast
    exact hA'
  · rw [hBD]
    refine (mul_le_mul_of_nonneg_right (hdecay _ w₁ (by linarith)) (Real.exp_pos _).le).trans
      (exp_neg_le (by norm_num) ?_)
    have := mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg w₁ : (0 : ℝ) ≤ w₁)
    linarith only [this, h₁, h13]
  · rw [hBD]
    have h1 : (1 - pPrime q / 2) ^ w₂ * Real.exp (D * X) ≤ 1 / 3 := by
      refine (mul_le_mul_of_nonneg_right (hdecay _ w₂ (by linarith)) (Real.exp_pos _).le).trans
        (exp_neg_le (by norm_num) ?_)
      have := mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg w₂ : (0 : ℝ) ≤ w₂)
      linarith only [this, h₂, h13]
    linarith only [h1]
  · rw [hBD, hrpow, mul_comm]
    conv_lhs => rw [← Real.exp_log hL0, ← hℓ]
    refine exp_neg_le (by positivity) ?_
    push_cast
    linarith only [hδ, h₃', he0, hDX]
  · rw [hBD, hrpow, ← mul_one (Real.exp _), ← Real.exp_zero]
    refine exp_neg_le (by positivity) ?_
    push_cast
    have := mul_le_mul_of_nonneg_right hD2 (by positivity : 0 ≤ (P : ℝ) * R)
    linarith only [hδ, h₃', hℓ0, this]
  · have h1 : (1 / 3 : ℝ) ^ m ≤ Real.exp (-m) := by
      rw [← mul_neg_one, Real.exp_nat_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ m
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
    have h2 : (L : ℝ) ^ D = Real.exp (D * ℓ) := by rw [hℓ, Real.exp_nat_mul, Real.exp_log hL0]
    have h8 : Real.log 8 ≤ 3 := by exact_mod_cast log_le_nat (a := 8) (by norm_num) 3 (by norm_num)
    rw [h2, mul_comm]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (exp_neg_le (by positivity) ?_)
    rw [Real.log_div hε.ne' (by norm_num), he']
    linarith only [h₄, h8]

/-! ## The theorem -/

private theorem val_init {q : ℝ} (hq : 1 < q) (σ τ : Config n) (R : List (Edge n)) (d : Gate n) :
    val q σ R (SLab.init τ) / pairW q d (SLab.init τ) =
      2 ^ n * (∏ i ∈ (univ.erase d.fst).erase d.snd, siteW q (τ i)) *
        (schedKernel q (R.map toGate).reverse σ τ / piWeight q τ) := by
  have hR : 0 < ∏ i ∈ (univ.erase d.fst).erase d.snd, siteW q (τ i) := Finset.prod_pos fun i _ => siteW_pos hq (τ i)
  have hP : 0 < siteW q (τ d.fst) * siteW q (τ d.snd) := mul_pos (siteW_pos hq _) (siteW_pos hq _)
  have hv : val q σ R (SLab.init τ) = 2 ^ n * schedKernel q (R.map toGate).reverse σ τ := by
    simp only [val, Matrix.mulVec, dotProduct, SLab.init_g, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  have hw : pairW q d (SLab.init τ) = siteW q (τ d.fst) * siteW q (τ d.snd) := rfl
  rw [hv, hw, piWeight_split q d τ]
  field_simp

/-- From `Near` to the ratio under one flip. -/
private theorem flipLe_of_near {q lam : ℝ} (hq : 1 < q) (h0 : 0 ≤ lam) {σ : Config n} {d : Gate n} {R : List (Edge n)}
    (h : ∀ τ, Near q σ d lam R (SLab.init τ)) :
    FlipLe (fun τ => schedKernel q (R.map toGate).reverse σ τ / piWeight q τ) d (1 - 2 * lam) := by
  intro τ
  have hn := h τ
  have hneg : neg d (SLab.init τ) = SLab.init (d.flip τ) := rfl
  unfold Near at hn
  have hrest : ∏ i ∈ (univ.erase d.fst).erase d.snd, siteW q (d.flip τ i) =
      ∏ i ∈ (univ.erase d.fst).erase d.snd, siteW q (τ i) :=
    Finset.prod_congr rfl fun i hi => by rw [flip_rest d τ _ hi]
  have hR : 0 < 2 ^ n * ∏ i ∈ (univ.erase d.fst).erase d.snd, siteW q (τ i) :=
    mul_pos (by positivity) (Finset.prod_pos fun i _ => siteW_pos hq (τ i))
  rw [hneg, val_init hq, val_init hq, hrest] at hn
  have ha : ∀ y, 0 ≤ schedKernel q (R.map toGate).reverse σ y / piWeight q y := fun y =>
    div_nonneg (schedKernel_nonneg hq _ _ _) (piWeight_pos hq y).le
  have ha1 := ha τ
  have ha2 := ha (d.flip τ)
  simp only
  generalize schedKernel q (R.map toGate).reverse σ τ / piWeight q τ = a at hn ha1 ⊢
  generalize schedKernel q (R.map toGate).reverse σ (d.flip τ) / piWeight q (d.flip τ) = b at hn ha2 ⊢
  generalize 2 ^ n * ∏ i ∈ (univ.erase d.fst).erase d.snd, siteW q (τ i) = c at hn hR
  rw [← mul_sub, ← mul_add, abs_mul, abs_of_pos hR, mul_left_comm] at hn
  have h1 := (abs_le.1 (le_of_mul_le_mul_left hn hR)).1
  refine le_of_mul_le_mul_left (a := 1 + lam) ?_ (by linarith)
  nlinarith only [h1, mul_nonneg (mul_nonneg h0 h0) ha2, mul_nonneg h0 ha2]

/-- **Relative error from a bound `θ x` on the weight, over the last `s` layers, of the sets in a box around `x`.** -/
theorem isRelativeDesign_of_shells {q : ℕ} (G : ShellGeom n D R N) (hq : 2 ≤ q) (hn : 2 ≤ n) (hD : 1 ≤ D)
    (hN : 1 ≤ N) {w₁ w₂ s m T₀ T : ℕ} {B ε : ℝ} (hT₀ : T₀ = N * (w₁ + w₂) + s) (hT : T₀ ≤ T)
    (hB : 2 * (rad m T₀ : ℝ) + 3 ≤ B) (hBR : B ≤ R) (hw₁ : (1 - pPrime q) ^ w₁ * B ^ D ≤ 1 / 3)
    (hw₂ : 3 * B ^ D * (1 - pPrime q / 2) ^ w₂ ≤ 1) (θ : Fin n → ℝ)
    (hθ : ∀ x, ∀ A : Finset (Fin n), A.Nonempty → A ⊆ G.box x (rad m T₀ - s) →
      wt q ((List.range' (N * (w₁ + w₂)) s).flatMap G.lay) A ≤ θ x)
    (hθ1 : ∀ x, θ x ≤ 1 / 6) (hε : 0 < ε) (hε1 : ε ≤ 1) (hsum : ∑ x, (9 * θ x + (1 / 3) ^ m) ≤ ε / 4) :
    ApproxDesign.IsRelativeDesign (ApproxDesign.circuitLaw q ((List.range T).flatMap G.lay).get) 2 ε := by
  have _hN := hN
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith
  have hθ0 : ∀ z, 0 ≤ θ z := fun z => (wt_nonneg (n := n) hq1 _ {z}).trans
    (hθ z {z} (singleton_nonempty z) (singleton_subset_iff.2 (G.mono z (Nat.zero_le _) (G.self_mem z))))
  -- the errors of the single flips
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin n → ℝ, ∀ z, lam z = 9 * θ z + (1 / 3) ^ m :=
    ⟨fun z => 9 * θ z + (1 / 3) ^ m, fun _ => rfl⟩
  have hlam0 : ∀ z, 0 ≤ lam z := fun z => by
    have := hθ0 z
    rw [hlam]
    positivity
  have hlamsum : ∑ z, lam z ≤ ε / 4 := by simpa only [hlam] using hsum
  have hlam1 : ∀ z, 2 * lam z ≤ 1 := fun z => by
    linarith [(Finset.single_le_sum (fun i _ => hlam0 i) (mem_univ z)).trans hlamsum]
  -- the gates in the order of the kernel
  obtain ⟨S, hS⟩ : ∃ S, S = (List.range' 0 T₀).flatMap G.lay ++ (List.range' T₀ (T - T₀)).flatMap G.lay := ⟨_, rfl⟩
  have hsplit : (List.range T).flatMap G.lay = S := by
    have h := flatMap_range'_add G.lay 0 T₀ (T - T₀)
    rw [Nat.zero_add, Nat.add_sub_cancel' hT] at h
    rw [hS, List.range_eq_range']
    exact h
  have hgates : toGateList ((List.range T).flatMap G.lay).get = (S.map toGate).reverse := by
    rw [toGateList_get, hsplit]
  have hc : 1 - ε / 2 ≤ ∏ z, (1 - 2 * lam z) := by
    refine le_trans ?_ (StrongKDesign.one_sub_sum_le_prod univ (fun z => by linarith [hlam0 z]) hlam1)
    rw [← Finset.mul_sum]
    linarith only [hlamsum]
  have hcpos : 0 < 1 - ε / 2 := by linarith only [hε1]
  -- the first period touches every site
  have hw : w₂ ≠ 0 := by
    intro h
    have hB3 : 3 ≤ B := le_trans (by linarith [(Nat.cast_nonneg (rad m T₀) : (0 : ℝ) ≤ _)]) hB
    have hBD : 1 ≤ B ^ D := one_le_pow₀ (by linarith)
    rw [h, pow_zero, mul_one] at hw₂
    linarith only [hw₂, hBD]
  have hNT : N * 1 ≤ N * (w₁ + w₂) := Nat.mul_le_mul_left N (by omega)
  have hcov : ∀ k, ∃ e ∈ toGateList ((List.range T).flatMap G.lay).get, k = e.fst ∨ k = e.snd := by
    intro k
    obtain ⟨y, hy⟩ : ∃ y, G.adj k y := by
      by_cases h0 : k.1 = 0
      · obtain ⟨i, hi⟩ : ∃ i : Fin n, i.1 = 1 := ⟨⟨1, by omega⟩, rfl⟩
        have hi0 : i.1 ≠ 0 := by omega
        have h1 := G.par_lt i hi0
        have h2 := G.par_adj i hi0
        have h3 : G.par i = k := Fin.ext (by omega)
        rw [h3] at h2
        exact ⟨i, G.adj_symm h2⟩
      · exact ⟨G.par k, G.par_adj k h0⟩
    obtain ⟨t, ht, e, he, hes⟩ := G.adj_gate 0 hy
    refine ⟨toGate e, ?_, ?_⟩
    · rw [toGateList_get, List.mem_reverse]
      exact List.mem_map_of_mem (List.mem_flatMap.2 ⟨t, List.mem_range.2 (by omega), he⟩)
    · rcases ends_of_edgeSym hes with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact Or.inl h1.symm
      · exact Or.inr h1.symm
  refine (StrongKDesign.isRelativeDesign_circuitLaw_iff (by omega) _ 2 ε).2
    ((StrongKDesign.relErr_iff_weakRelLe (q := q) (by omega) _ ε).1 (relErr_of_momentBetween
      (momentBetween_of_kernel_ratio (by omega) hq hcov fun ς τ hςτ => ?_)))
  rw [hgates]
  have h0 : ∀ y, 0 ≤ schedKernel q (S.map toGate).reverse ς y / piWeight q y := fun y =>
    div_nonneg (schedKernel_nonneg hq1 _ _ _) (piWeight_pos hq1 y).le
  have hcmp : ∀ τ τ', parity τ = parity ς → parity τ' = parity ς →
      (1 - ε / 2) * (schedKernel q (S.map toGate).reverse ς τ / piWeight q τ) ≤
        schedKernel q (S.map toGate).reverse ς τ' / piWeight q τ' := by
    intro τ τ' h h'
    refine (mul_le_mul_of_nonneg_right hc (h0 τ)).trans ?_
    refine flips_tree h0 G.par G.par_lt (fun z => 1 - 2 * lam z) (fun z => by linarith [hlam1 z])
      (fun z => by linarith [hlam0 z]) (fun x hx => ?_) (h.trans h'.symm)
    have hnear : ∀ τ, Near (q : ℝ) ς ⟨x, G.par x, G.adj_ne (G.par_adj x hx)⟩ (lam x) S (SLab.init τ) := fun τ => by
      rw [hlam x, hS]
      exact near_append hq1 (near_site G hq2 hD hT₀ hB hBR hw₁ hw₂ (G.par_adj x hx) (hθ x) (hθ1 x) τ) _ ς
    exact flipLe_of_near hq1 (hlam0 x) hnear
  obtain ⟨h2, h3⟩ := ratio_of_compare_col hq1 hcpos hcmp τ hςτ
  refine ⟨by linarith only [h2, hε], h3.trans ?_⟩
  rw [div_le_iff₀ hcpos]
  nlinarith only [hε, hε1]

/-- Proof of `GridWeakRel`: weak 2-designs with relative error from brickwork on a `D`-dimensional grid. -/
theorem gridWeakRel : StrongKDesign.GridWeakRel := by
  intro q D L T σ ε hq hD hε hε1 hσ hpair hL hT
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith
  obtain ⟨w₁, w₂, P, m, T₀, B, hT₀, hB, hBL, hw₁, hw₂, hP1, hP2, hm, hTT⟩ := exists_params hq2 hD hε hε1 hL
  have hTT' : T₀ ≤ T := by exact_mod_cast hTT.trans hT
  have hB3 : 3 ≤ B := le_trans (by linarith [(Nat.cast_nonneg (rad m T₀) : (0 : ℝ) ≤ _)]) hB
  have hrL : 2 * rad m T₀ + 3 ≤ L := by exact_mod_cast hB.trans hBL
  have hn2 : 2 ≤ L ^ D := GridD.two_le_pow (by omega) (by omega)
  have hBD : 1 ≤ B ^ D := one_le_pow₀ (by linarith)
  have hr0 := eta_pos' hq2
  have hT₁ : T₀ = 2 * D * (w₁ + w₂) + 2 * D * (P + 1) := by rw [hT₀]; ring
  -- the bound on the weights
  set θ : Fin (L ^ D) → ℝ := fun z => eta q ^
    (if (cuts z (rad m T₀)).card = D then D * P else 4 * (D - (cuts z (rad m T₀)).card) * P) with hθ
  have hθ0 : ∀ z, 0 ≤ θ z := fun z => pow_nonneg hr0.le _
  have hsum : ∑ z, θ z ≤ ε / 72 := by
    refine (sum_sites_le (by positivity) ?_ (by omega) hr0.le hP1 hP2 hB).trans (le_of_eq ?_)
    · rw [div_le_one (by positivity)]
      linarith
    · field_simp
  have hθ1 : ∀ z, θ z ≤ 1 / 6 := fun z =>
    (Finset.single_le_sum (fun i _ => hθ0 i) (mem_univ z)).trans (hsum.trans (by linarith))
  have hlamsum : ∑ z, (9 * θ z + (1 / 3) ^ m) ≤ ε / 4 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    linarith only [hsum, hm]
  have hwt : ∀ (z : Fin (L ^ D)) (A : Finset (Fin (L ^ D))), A.Nonempty → A ⊆ box z (rad m T₀ - 2 * D * (P + 1)) →
      wt q (slab L D σ (2 * D * (w₁ + w₂)) (2 * D * (P + 1))) A ≤ θ z := fun z A _ hA => by
    have hr : rad m T₀ - 2 * D * (P + 1) + 2 * D * (P + 1) = rad m T₀ :=
      Nat.sub_add_cancel (by unfold rad; omega)
    have h := wt_grid_le (P := P) (a := w₁ + w₂) hq1 hD hσ hpair z (by omega) hA
    rw [hr] at h
    exact h
  have h := isRelativeDesign_of_shells (gridGeom (L := L) hD hσ) hq hn2 (by omega) (by omega) hT₁ hTT' hB hBL hw₁ hw₂
    θ hwt hθ1 hε hε1 hlamsum
  exact h

end StrongDesign.GridWeak

end

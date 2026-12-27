import Misc.Designs.Sharpenings.GridStrongRel.Block
import Misc.Designs.Sharpenings.GridStrongRel.Fold

/-!
# Grid brickwork, strong relative error: the decay rate of the one-site probability

`siteSeq q D σ b t` is the probability `siteProb` after `t` periods on the grid of side `4 D (t + 1) + b`. This side is
so large that no site sees two opposite walls within `t` periods.

* `exists_rate`: `siteSeq` has a decay rate `lam` strictly between `0` and `1`, and for every `μ > lam` there is a
  number `s` of periods after which all row sums are at most `μ ^ s`, on all large grids with the given parity of the
  side.
* `le_siteProb_of_rate`: `siteProb` is at least `ν ^ t` for every `ν < lam`, on every grid with this parity and at all
  large times, also if `t` is much larger than the side.
* `rowLe_brickwork`: from the row sums of one block of periods to the row sums at any depth.

The rate is the infimum of all `x` with `siteSeq t ≤ x ^ t` for infinitely many `t`. By `exists_rowLe_of_siteSeq` one
such time, if it is large, bounds the row sums of a whole block on all large grids, and by `siteSeq_le_of_rowLe` such a
block bounds `siteSeq` at all later times. So the upper and the lower rate agree (`exists_limit`).
-/

noncomputable section

namespace StrongDesign.GridSharp

open Filter Topology
open BlockEquilibration (eta zero_lt_eta eta_lt_one')
open StrongDesign (brickwork IsBrickOrder suppKernel)
open StrongKDesign (siteProb IsSiteRate)

variable {n L D : ℕ}

/-- The one-site probability after `t` periods on the grid of side `4 D (t + 1) + b`. -/
def siteSeq (q D : ℕ) (σ : ℕ → Fin D × Fin 2) (b t : ℕ) : ℝ := siteProb q D σ (4 * D * (t + 1) + b) t

/-! ## Powers -/

/-- A constant factor is absorbed by a larger base. -/
private theorem rate_mul_pow_le (C : ℝ) {x μ : ℝ} (hx : 0 < x) (hμ : x < μ) :
    ∃ T : ℕ, ∀ t, T ≤ t → C * x ^ t ≤ μ ^ t := by
  have h1 : 1 < μ / x := (one_lt_div hx).2 hμ
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt C h1
  refine ⟨T, fun t ht => ?_⟩
  have h2 : C ≤ (μ / x) ^ t := hT.le.trans (pow_le_pow_right₀ h1.le ht)
  calc C * x ^ t ≤ (μ / x) ^ t * x ^ t := mul_le_mul_of_nonneg_right h2 (pow_nonneg hx.le t)
    _ = μ ^ t := by rw [← mul_pow, div_mul_cancel₀ _ hx.ne']

/-- A linear factor is absorbed by a larger base. -/
private theorem rate_linear_mul_pow_le {C x μ : ℝ} (hC : 0 ≤ C) (hx : 0 < x) (hμ : x < μ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ((t : ℝ) + 2) * C * x ^ t ≤ μ ^ t := by
  obtain ⟨x₁, h1, h2⟩ := exists_between hμ
  obtain ⟨r, hr⟩ : ∃ r, r = x₁ / x := ⟨_, rfl⟩
  have hr1 : 1 < r := by rw [hr]; exact (one_lt_div hx).2 h1
  have hrx : r * x = x₁ := by rw [hr, div_mul_cancel₀ _ hx.ne']
  have hr0 : 0 < r - 1 := by linarith only [hr1]
  obtain ⟨T, hT⟩ := rate_mul_pow_le (((r - 1)⁻¹ + 2) * C) (hx.trans h1) h2
  refine ⟨T, fun t ht => (le_trans ?_ (hT t ht))⟩
  have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith only [hr1]) t
  rw [show 1 + (r - 1) = r by ring] at h3
  have h4 : (t : ℝ) ≤ (r - 1)⁻¹ * r ^ t := by
    rw [inv_mul_eq_div, le_div_iff₀ hr0]
    linarith only [h3]
  have h5 : (1 : ℝ) ≤ r ^ t := one_le_pow₀ hr1.le
  have h6 : (t : ℝ) + 2 ≤ ((r - 1)⁻¹ + 2) * r ^ t := by
    rw [add_mul]
    linarith only [h4, h5]
  calc ((t : ℝ) + 2) * C * x ^ t ≤ ((r - 1)⁻¹ + 2) * r ^ t * C * x ^ t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 hC) (pow_nonneg hx.le t)
    _ = ((r - 1)⁻¹ + 2) * C * x₁ ^ t := by rw [← hrx, mul_pow]; ring

/-- The term `n / q ^ n` is at most exponentially small in `t` with any base `x`, if `n ≥ j t` for a suitable `j`. -/
private theorem rate_card_div_le {q n j t : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : (3 / 4 : ℝ) ^ j ≤ x) (hn : j * t ≤ n) :
    (n : ℝ) / (q : ℝ) ^ n ≤ 2 * x ^ t := by
  have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 2 by norm_num) n
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h1
  have h2 : (n : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ n := by linarith only [h1]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h3 : (2 : ℝ) ^ n ≤ (q : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) hq2 n
  have h4 : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
  calc (n : ℝ) / (q : ℝ) ^ n ≤ (n : ℝ) / 2 ^ n := div_le_div_of_nonneg_left (Nat.cast_nonneg n) h4 h3
    _ ≤ 2 * (3 / 2 : ℝ) ^ n / 2 ^ n := div_le_div_of_nonneg_right h2 h4.le
    _ = 2 * (3 / 4 : ℝ) ^ n := by
        rw [mul_div_assoc, ← div_pow, show (3 / 2 / 2 : ℝ) = 3 / 4 by norm_num]
    _ ≤ 2 * (3 / 4 : ℝ) ^ (j * t) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num)
    _ = 2 * ((3 / 4 : ℝ) ^ j) ^ t := by rw [pow_mul]
    _ ≤ 2 * x ^ t :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (by norm_num) j) hx t) (by norm_num)

/-! ## The limit -/

/-- A sequence that is small at infinitely many times with base `x`, and then at all large times with every larger base,
has a decay rate. -/
private theorem exists_limit {m : ℕ → ℝ} {c η : ℝ} (hc : 0 < c) (hη0 : 0 < η) (hη : η < 1) (hlow : ∀ t, c ^ t ≤ m t)
    (hup : ∀ T : ℕ, ∃ t, T ≤ t ∧ m t ≤ η ^ t)
    (hstep : ∀ x μ : ℝ, 0 < x → x < μ → μ < 1 → (∀ T : ℕ, ∃ t, T ≤ t ∧ m t ≤ x ^ t) →
      ∃ T : ℕ, ∀ t, T ≤ t → m t ≤ μ ^ t) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ Tendsto (fun t : ℕ => m t ^ ((t : ℝ)⁻¹)) atTop (𝓝 lam) ∧
      ∀ μ : ℝ, lam < μ → ∃ x : ℝ, 0 < x ∧ x < μ ∧ ∀ T : ℕ, ∃ t, T ≤ t ∧ m t ≤ x ^ t := by
  obtain ⟨A, hA⟩ : ∃ A : Set ℝ, ∀ x, x ∈ A ↔ 0 < x ∧ ∀ T : ℕ, ∃ t, T ≤ t ∧ m t ≤ x ^ t :=
    ⟨{x | 0 < x ∧ ∀ T : ℕ, ∃ t, T ≤ t ∧ m t ≤ x ^ t}, fun _ => Iff.rfl⟩
  have hbound : ∀ x ∈ A, c ≤ x := by
    intro x hxA
    obtain ⟨hx0, hx⟩ := (hA x).1 hxA
    obtain ⟨t, ht, h⟩ := hx 1
    by_contra hlt
    have h1 : x ^ t < c ^ t := pow_lt_pow_left₀ (not_le.1 hlt) hx0.le (by omega)
    linarith only [h1, h, hlow t]
  have hηA : η ∈ A := (hA η).2 ⟨hη0, hup⟩
  have hbd : BddBelow A := ⟨c, fun x hx => hbound x hx⟩
  have hlam0 : 0 < sInf A := hc.trans_le (le_csInf ⟨η, hηA⟩ hbound)
  have hlam1 : sInf A < 1 := (csInf_le hbd hηA).trans_lt hη
  have hfreq : ∀ μ : ℝ, sInf A < μ → ∃ x : ℝ, 0 < x ∧ x < μ ∧ ∀ T : ℕ, ∃ t, T ≤ t ∧ m t ≤ x ^ t := by
    intro μ hμ
    obtain ⟨x, hxA, hxμ⟩ := exists_lt_of_csInf_lt ⟨η, hηA⟩ hμ
    exact ⟨x, ((hA x).1 hxA).1, hxμ, ((hA x).1 hxA).2⟩
  refine ⟨sInf A, hlam0, hlam1, tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩, hfreq⟩
  · obtain ⟨ν, hν, hνl⟩ := exists_between (max_lt ha hlam0)
    have hν0 : 0 < ν := (le_max_right a 0).trans_lt hν
    have hνA : ν ∉ A := fun h => absurd (csInf_le hbd h) (not_le.2 hνl)
    have h1 : ∃ T : ℕ, ∀ t, T ≤ t → ν ^ t < m t := by
      by_contra hcon
      refine hνA ((hA ν).2 ⟨hν0, fun T => ?_⟩)
      by_contra hT
      exact hcon ⟨T, fun t ht => not_le.1 fun h => hT ⟨t, ht, h⟩⟩
    obtain ⟨T, hT⟩ := h1
    filter_upwards [eventually_ge_atTop (max T 1)] with t ht
    have ht1 : 1 ≤ t := (le_max_right T 1).trans ht
    calc a ≤ max a 0 := le_max_left a 0
      _ < ν := hν
      _ = (ν ^ t) ^ ((t : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hν0.le (by omega)).symm
      _ ≤ m t ^ ((t : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg hν0.le t) (hT t ((le_max_left T 1).trans ht)).le
            (inv_nonneg.2 (Nat.cast_nonneg t))
  · obtain ⟨μ, hμ, hμa⟩ := exists_between (lt_min ha hlam1)
    obtain ⟨x, hx0, hxμ, hx⟩ := hfreq μ hμ
    have hμ0 : 0 < μ := hx0.trans hxμ
    obtain ⟨T, hT⟩ := hstep x μ hx0 hxμ (hμa.trans_le (min_le_right a 1)) hx
    filter_upwards [eventually_ge_atTop (max T 1)] with t ht
    have ht1 : 1 ≤ t := (le_max_right T 1).trans ht
    calc m t ^ ((t : ℝ)⁻¹) ≤ (μ ^ t) ^ ((t : ℝ)⁻¹) :=
          Real.rpow_le_rpow ((pow_nonneg hc.le t).trans (hlow t)) (hT t ((le_max_left T 1).trans ht))
            (inv_nonneg.2 (Nat.cast_nonneg t))
      _ = μ := Real.pow_rpow_inv_natCast hμ0.le (by omega)
      _ < a := hμa.trans_le (min_le_left a 1)

/-! ## Elementary facts on `siteProb` -/

private theorem rate_suppKernel_nonneg {q : ℕ} (hq : 1 ≤ q) {l : ℕ} (S : Fin l → Edge n) (T T' : Finset (Fin n)) :
    0 ≤ suppKernel q S T T' := by
  have h : ∀ m : Fin l → Graphical.Mark, (0 : ℝ) ≤ if Graphical.suppMap S m T = T' then 1 else 0 := fun m => by
    split_ifs <;> norm_num
  rw [Graphical.suppKernel_apply]
  exact Finset.sum_nonneg fun m _ => mul_nonneg (Graphical.wtSeq_nonneg hq m) (h m)

private theorem rate_siteProb_nonneg {q : ℕ} (hq : 1 ≤ q) (σ : ℕ → Fin D × Fin 2) (L t : ℕ) :
    0 ≤ siteProb q D σ L t :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => rate_suppKernel_nonneg hq _ _ _

private theorem rate_suppKernel_zero (q : ℕ) (S : Fin 0 → Edge n) : suppKernel q S = 1 := by simp [suppKernel]

private theorem rate_suppKernel_nil (q : ℕ) {S : List (Edge n)} (hS : S = []) : suppKernel q S.get = 1 := by
  subst hS
  exact rate_suppKernel_zero q _

private theorem rate_periods_zero (L D : ℕ) (σ : ℕ → Fin D × Fin 2) : periods L D σ 0 = [] := by
  simp [periods, brickwork]

/-- After no gate the support is where it was. -/
private theorem rate_one_le_siteProb_zero {q : ℕ} (hq : 1 ≤ q) (hL : 1 ≤ L) (σ : ℕ → Fin D × Fin 2) :
    1 ≤ siteProb q D σ L 0 := by
  have hn : 0 < L ^ D := pow_pos hL D
  have h0 : (periods L D σ 0).reverse = [] := by rw [rate_periods_zero, List.reverse_nil]
  have h1 : suppKernel q (periods L D σ 0).reverse.get {(⟨0, hn⟩ : Fin (L ^ D))} {(⟨0, hn⟩ : Fin (L ^ D))} = 1 := by
    rw [rate_suppKernel_nil q h0, Matrix.one_apply_eq]
  have h2 : suppKernel q (periods L D σ 0).reverse.get {(⟨0, hn⟩ : Fin (L ^ D))} {(⟨0, hn⟩ : Fin (L ^ D))} ≤
      ∑ y, suppKernel q (periods L D σ 0).reverse.get {(⟨0, hn⟩ : Fin (L ^ D))} {y} :=
    Finset.single_le_sum
      (f := fun y => suppKernel q (periods L D σ 0).reverse.get {(⟨0, hn⟩ : Fin (L ^ D))} {y})
      (fun _ _ => rate_suppKernel_nonneg hq _ _ _) (Finset.mem_univ _)
  exact (h1.ge.trans h2).trans
    (le_ciSup (f := fun x : Fin (L ^ D) => ∑ y, suppKernel q (periods L D σ 0).reverse.get {x} {y})
      (Set.finite_range _).bddAbove ⟨0, hn⟩)

/-- The side of the grid in `siteSeq`. -/
private theorem rate_side {D b : ℕ} (hD : 1 ≤ D) (hb : b < 2) (t : ℕ) :
    (4 * D * (t + 1) + b) % 2 = b ∧ t ≤ 4 * D * (t + 1) + b ∧ 1 ≤ 4 * D * (t + 1) + b ∧
      4 * D * t + 4 ≤ 4 * D * (t + 1) + b := by
  have e1 : 4 * D * (t + 1) + b = 2 * (2 * D * (t + 1)) + b := by ring
  have e2 : 4 * D * (t + 1) + b = 4 * D * t + 4 * D + b := by ring
  have h1 : 1 * t ≤ 4 * D * t := Nat.mul_le_mul_right t (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]
    omega
  · rw [e2]
    omega
  · rw [e2]
    omega
  · rw [e2]
    omega

/-- `siteSeq` decays at most exponentially: the Pauli matrix may stay where it is at each layer. -/
private theorem rate_pow_le_siteSeq {q D b : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D) (hb : b < 2) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (t : ℕ) : ((((q : ℝ) ^ 2 + 1) ^ (2 * D))⁻¹) ^ t ≤ siteSeq q D σ b t := by
  have hN := (rate_side hD hb t).2.2.1
  have h1 := siteProb_le_mul hq hN hσ 0 t
  rw [zero_add] at h1
  have h2 := (rate_one_le_siteProb_zero (by omega : 1 ≤ q) hN σ).trans h1
  have hP : 0 < ((q : ℝ) ^ 2 + 1) ^ (2 * D * t) := by positivity
  rw [inv_pow, ← pow_mul]
  calc (((q : ℝ) ^ 2 + 1) ^ (2 * D * t))⁻¹ = (((q : ℝ) ^ 2 + 1) ^ (2 * D * t))⁻¹ * 1 := (mul_one _).symm
    _ ≤ (((q : ℝ) ^ 2 + 1) ^ (2 * D * t))⁻¹ * (((q : ℝ) ^ 2 + 1) ^ (2 * D * t) * siteSeq q D σ b t) :=
        mul_le_mul_of_nonneg_left h2 (inv_pos.2 hP).le
    _ = siteSeq q D σ b t := inv_mul_cancel_left₀ hP.ne' _

/-! ## From one block to any depth -/

private theorem rate_rowLe_nil (q : ℝ) : RowLe q ([] : List (Edge n)) 1 := by
  intro A
  change nontriv A ≤ 1
  unfold nontriv
  split_ifs <;> norm_num

private theorem rate_rowLe_pow {q s : ℕ} (hq : 2 ≤ q) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {w : ℝ}
    (hw : 0 ≤ w) (h : RowLe (q : ℝ) (periods L D σ s) w) (k : ℕ) :
    RowLe (q : ℝ) (periods L D σ (s * k)) (w ^ k) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  induction k with
  | zero =>
    rw [Nat.mul_zero, rate_periods_zero, pow_zero]
    exact rate_rowLe_nil _
  | succ k ih =>
    rw [mul_add_one, periods_add hσ, pow_succ]
    exact RowLe.append hq1 ih h hw

/-- **From one block to any depth.** If the row sums of `s` periods are at most `μ ^ s`, those of `T` layers are at most
`μ ^ (T / (2 D) - 1 - s)`. -/
theorem rowLe_brickwork {q D s L : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hs : 1 ≤ s) (h : RowLe (q : ℝ) (periods L D σ s) (μ ^ s)) (T : ℕ) :
    RowLe (q : ℝ) (brickwork L D T σ) (μ ^ ((T : ℝ) / (2 * D) - 1 - s)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have h0 := brickwork_eq_periods_append (L := L) hσ T
  have hT : T < 2 * D * (T / (2 * D) + 1) := Nat.lt_mul_div_succ T (by omega)
  obtain ⟨P, hP⟩ : ∃ P, P = T / (2 * D) := ⟨_, rfl⟩
  rw [← hP] at h0 hT
  have h1 := RowLe.append_right hq1 (rate_rowLe_pow hq hσ (pow_nonneg hμ0.le s) h (P / s)) (periods L D σ (P % s))
  rw [← periods_add hσ, Nat.div_add_mod] at h1
  have h2 := RowLe.append_right hq1 h1 (brickwork L D (T % (2 * D)) σ)
  rw [← h0] at h2
  have hPs : P < s * (P / s + 1) := Nat.lt_mul_div_succ P (by omega)
  have hPs' : P + 1 ≤ s * (P / s) + s := by
    rw [mul_add_one] at hPs
    omega
  have hD0 : (0 : ℝ) < 2 * D := by
    have : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    linarith only [this]
  have h3 : (T : ℝ) ≤ 2 * D * (P + 1) := by exact_mod_cast hT.le
  have h4 : (P : ℝ) + 1 ≤ ((s * (P / s) : ℕ) : ℝ) + s := by exact_mod_cast hPs'
  have h5 : (T : ℝ) / (2 * D) ≤ P + 1 := (div_le_iff₀ hD0).2 (by linarith only [h3])
  have h6 : (μ ^ s) ^ (P / s) ≤ μ ^ ((T : ℝ) / (2 * D) - 1 - s) := by
    rw [← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1.le (by linarith only [h4, h5])
  exact fun A => (h2 A).trans h6

/-- Small row sums of one block on all large grids make `siteSeq` small at all large times. -/
private theorem siteSeq_le_of_rowLe {q D b s L₁ : ℕ} (hq : 2 ≤ q) (hD : 2 ≤ D) (hb : b < 2) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) {x μ : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hμ : x < μ) (hs : 1 ≤ s)
    (h : ∀ L, L₁ ≤ L → L % 2 = b → RowLe (q : ℝ) (periods L D σ s) (x ^ s)) :
    ∃ T : ℕ, ∀ t, T ≤ t → siteSeq q D σ b t ≤ μ ^ t := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hx0 (show (3 / 4 : ℝ) < 1 by norm_num)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = x ^ (-1 - (s : ℝ)) := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ := rate_mul_pow_le ((q : ℝ) * (K + 2)) hx0 hμ
  refine ⟨max (max T₁ L₁) j, fun t ht => ?_⟩
  have htT : T₁ ≤ t := ((le_max_left T₁ L₁).trans (le_max_left _ j)).trans ht
  have htL : L₁ ≤ t := ((le_max_right T₁ L₁).trans (le_max_left _ j)).trans ht
  have htj : j ≤ t := (le_max_right _ j).trans ht
  obtain ⟨hNb, htN, hN1, -⟩ := rate_side (b := b) (by omega : 1 ≤ D) hb t
  have hsup : siteSeq q D σ b t =
      ⨆ y : Fin ((4 * D * (t + 1) + b) ^ D), siteRow q (periods (4 * D * (t + 1) + b) D σ t) y := rfl
  obtain ⟨N, hN⟩ : ∃ N, N = 4 * D * (t + 1) + b := ⟨_, rfl⟩
  rw [← hN] at hNb htN hN1 hsup
  have hDr : (0 : ℝ) < 2 * D := by
    have : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    linarith only [this]
  have hw : x ^ (((2 * D * t : ℕ) : ℝ) / (2 * D) - 1 - s) = x ^ t * K := by
    have e1 : ((2 * D * t : ℕ) : ℝ) = 2 * D * t := by norm_num
    have e2 : ((2 * D * t : ℕ) : ℝ) / (2 * D) - 1 - s = (t : ℝ) + (-1 - s) := by
      rw [e1, mul_div_cancel_left₀ _ hDr.ne']
      ring
    rw [e2, Real.rpow_add hx0, Real.rpow_natCast, hK]
  have hrow := rowLe_brickwork hq (by omega : 1 ≤ D) hσ hx0 hx1 hs (h N (htL.trans htN) hNb) (2 * D * t)
  rw [hw] at hrow
  have hcard : j * t ≤ N ^ D := by
    calc j * t ≤ t * t := Nat.mul_le_mul_right t htj
      _ ≤ N * N := Nat.mul_le_mul htN htN
      _ = N ^ 2 := (sq N).symm
      _ ≤ N ^ D := Nat.pow_le_pow_right hN1 hD
  have htail := rate_card_div_le hq hj.le hcard
  have : Nonempty (Fin (N ^ D)) := ⟨⟨0, pow_pos hN1 D⟩⟩
  have hle : siteSeq q D σ b t ≤ q * (x ^ t * K + ((N ^ D : ℕ) : ℝ) / (q : ℝ) ^ (N ^ D)) := by
    rw [hsup]
    exact ciSup_le fun y => siteRow_le hq (periods N D σ t) hrow y
  calc siteSeq q D σ b t ≤ q * (x ^ t * K + ((N ^ D : ℕ) : ℝ) / (q : ℝ) ^ (N ^ D)) := hle
    _ ≤ q * (x ^ t * K + 2 * x ^ t) :=
        mul_le_mul_of_nonneg_left (by linarith only [htail]) (Nat.cast_nonneg q)
    _ = q * (K + 2) * x ^ t := by ring
    _ ≤ μ ^ t := hT₁ t htT

/-! ## From one time to one block -/

/-- The part of the block estimate that comes from the one-site probability `p`. -/
private theorem rate_good {Q y x c p : ℝ} {M s a : ℕ} (hQ : 1 ≤ Q) (hy : 1 ≤ y) (hQy : Q ≤ y ^ M) (hc : 0 ≤ c)
    (hp0 : 0 ≤ p) (hp : p ≤ x ^ s) (ha : a = s / M + 1) :
    ((a : ℝ) + 1) * (c * Q ^ a * p) ≤ ((s : ℝ) + 2) * (c * Q) * (y * x) ^ s := by
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have h1 : Q ^ a ≤ y ^ s * Q := by
    rw [ha, pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ hQ0
    calc Q ^ (s / M) ≤ (y ^ M) ^ (s / M) := pow_le_pow_left₀ hQ0 hQy _
      _ = y ^ (M * (s / M)) := (pow_mul y M (s / M)).symm
      _ ≤ y ^ s := pow_le_pow_right₀ hy (Nat.mul_div_le s M)
  have h2 : (a : ℝ) + 1 ≤ (s : ℝ) + 2 := by
    have h : a ≤ s + 1 := by
      rw [ha]
      exact Nat.succ_le_succ (Nat.div_le_self s M)
    have h' : (a : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast h
    linarith only [h']
  have h3 : c * Q ^ a * p ≤ c * (y ^ s * Q) * x ^ s :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) hp hp0 (mul_nonneg hc (mul_nonneg (pow_nonneg hy0 s) hQ0))
  calc ((a : ℝ) + 1) * (c * Q ^ a * p) ≤ ((s : ℝ) + 2) * (c * (y ^ s * Q) * x ^ s) :=
        mul_le_mul h2 h3 (mul_nonneg (mul_nonneg hc (pow_nonneg hQ0 a)) hp0)
          (add_nonneg (Nat.cast_nonneg s) zero_le_two)
    _ = ((s : ℝ) + 2) * (c * Q) * (y * x) ^ s := by
        rw [mul_pow]
        ring

private theorem rate_div_le {K R r : ℝ} (hr : 0 < r) (hR : 0 < R) (h : K * 4 / r ≤ R) : K / R ≤ r / 4 := by
  rw [div_le_div_iff₀ hR (by norm_num)]
  have h1 := (div_le_iff₀ hr).1 h
  linarith only [h1]

private theorem rate_sum {E A G F r u v : ℝ} (hr : 0 ≤ r) (h1 : E ≤ u) (h1' : 8 * u ≤ r) (h2 : A * G ≤ v)
    (h2' : 4 * v ≤ r) (h3 : A * F ≤ r / 4) : 2 * E + A * (G + F) ≤ r := by
  rw [mul_add]
  linarith only [hr, h1, h1', h2, h2', h3]

/-- If `siteSeq t ≤ x ^ t` at infinitely many times, then for each larger base `μ` there is a block of `s` periods whose
row sums are at most `μ ^ s` on all large grids. -/
private theorem exists_rowLe_of_siteSeq {q D b : ℕ} (hq : 2 ≤ q) (hD : 2 ≤ D) (hb : b < 2) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) {x μ : ℝ} (hx0 : 0 < x) (hxμ : x < μ)
    (h : ∀ T : ℕ, ∃ t, T ≤ t ∧ siteSeq q D σ b t ≤ x ^ t) :
    ∃ s L₁ : ℕ, 1 ≤ s ∧ ∀ L, L₁ ≤ L → L % 2 = b → RowLe (q : ℝ) (periods L D σ s) (μ ^ s) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hη0 : 0 < eta (q : ℝ) := zero_lt_eta hq1
  have hη1 : eta (q : ℝ) < 1 := eta_lt_one' hq1
  have hμ0 : 0 < μ := hx0.trans hxμ
  -- the constants that do not depend on the time
  obtain ⟨x₁, hx₁, hx₁μ⟩ := exists_between hxμ
  obtain ⟨y, hy⟩ : ∃ y, y = x₁ / x := ⟨_, rfl⟩
  have hy1 : 1 < y := by rw [hy]; exact (one_lt_div hx0).2 hx₁
  have hyx : y * x = x₁ := by rw [hy, div_mul_cancel₀ _ hx0.ne']
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((q : ℝ) ^ 2 + 1) ^ (4 * D) := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by
    rw [hQ]
    exact one_le_pow₀ (by linarith only [sq_nonneg (q : ℝ)])
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt Q hy1
  obtain ⟨M, hM⟩ : ∃ M, M = M₀ + 4 := ⟨_, rfl⟩
  have hQM : Q ≤ y ^ M := hM₀.le.trans (pow_le_pow_right₀ hy1.le (by omega))
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hx0 hη1
  obtain ⟨β, hβ⟩ := exists_fD_ge hD (M * j)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ β * (q : ℝ) ^ (3 * β) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hC0 : 0 ≤ 4 * (c * Q) := mul_nonneg (by norm_num) (mul_nonneg hc0 (zero_le_one.trans hQ1))
  obtain ⟨T₁, hT₁⟩ := rate_mul_pow_le 8 hx0 hxμ
  obtain ⟨T₂, hT₂⟩ := rate_linear_mul_pow_le hC0 (hx0.trans hx₁) hx₁μ
  -- the time
  obtain ⟨s, hs, hms⟩ := h (max (max T₁ T₂) 4)
  have hs1 : T₁ ≤ s := ((le_max_left T₁ T₂).trans (le_max_left _ 4)).trans hs
  have hs2 : T₂ ≤ s := ((le_max_right T₁ T₂).trans (le_max_left _ 4)).trans hs
  have hs4 : 4 ≤ s := (le_max_right _ 4).trans hs
  obtain ⟨a, ha⟩ : ∃ a, a = s / M + 1 := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by
    rw [ha]
    exact Nat.le_add_left 1 _
  have hsa : s ≤ M * a := by
    rw [ha]
    exact (Nat.lt_mul_div_succ s (by omega)).le
  have has : 2 * a ≤ s := by
    have h1 : 4 * (s / M) ≤ M * (s / M) := Nat.mul_le_mul_right _ (by omega)
    have h2 : M * (s / M) ≤ s := Nat.mul_div_le s M
    have h3 : 4 * (s / M) ≤ s := h1.trans h2
    rw [ha]
    generalize s / M = g at h3
    omega
  have hμs : 0 < μ ^ s := pow_pos hμ0 s
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (((a : ℝ) + 1) * (q : ℝ) ^ (2 * β) * 4 / μ ^ s)
  obtain ⟨hNb, -, hN1, -⟩ := rate_side (b := b) (by omega : 1 ≤ D) hb s
  refine ⟨s, L₀ + 2 * β + 4 * D * s + 4, by omega, fun L hL hLb => ?_⟩
  have hLD : L ≤ L ^ D := Nat.le_self_pow (by omega) L
  have hLs : 4 * D * s + 4 ≤ L := by omega
  have hL2 : 2 ≤ L := by omega
  have hβL : 2 * β < L ^ D := lt_of_lt_of_le (by omega) hLD
  -- the one-site probability on the grid of side `L`
  have hp : siteProb q D σ L s ≤ x ^ s :=
    (siteProb_le (by omega : 1 ≤ q) σ hN1 hLs (hLb.trans hNb.symm)).trans hms
  -- the three terms
  have b1 : eta (q : ℝ) ^ (M * j * a) ≤ x ^ s := by
    have e : j * s ≤ M * j * a := by
      calc j * s ≤ j * (M * a) := Nat.mul_le_mul_left j hsa
        _ = M * j * a := by ring
    calc eta (q : ℝ) ^ (M * j * a) ≤ eta (q : ℝ) ^ (j * s) := pow_le_pow_of_le_one hη0.le hη1.le e
      _ = (eta (q : ℝ) ^ j) ^ s := pow_mul _ j s
      _ ≤ x ^ s := pow_le_pow_left₀ (pow_nonneg hη0.le j) hj.le s
  have b2 : ((a : ℝ) + 1) *
      (2 ^ β * (q : ℝ) ^ (3 * β) * ((q : ℝ) ^ 2 + 1) ^ (4 * D * a) * siteProb q D σ L s) ≤
        ((s : ℝ) + 2) * (c * Q) * x₁ ^ s := by
    rw [pow_mul ((q : ℝ) ^ 2 + 1) (4 * D) a, ← hQ, ← hc, ← hyx]
    exact rate_good hQ1 hy1.le hQM hc0 (rate_siteProb_nonneg (by omega) σ L s) hp ha
  have b2' : 4 * (((s : ℝ) + 2) * (c * Q) * x₁ ^ s) ≤ μ ^ s := by
    calc 4 * (((s : ℝ) + 2) * (c * Q) * x₁ ^ s) = ((s : ℝ) + 2) * (4 * (c * Q)) * x₁ ^ s := by ring
      _ ≤ μ ^ s := hT₂ s hs2
  have b3 : ((a : ℝ) + 1) * ((q : ℝ) ^ (2 * β) / (q : ℝ) ^ (L ^ D)) ≤ μ ^ s / 4 := by
    have h1 : L₀ ≤ q ^ (L ^ D) :=
      ((by omega : L₀ ≤ L).trans hLD).trans (Nat.lt_pow_self (by omega : 1 < q)).le
    have h2 : (L₀ : ℝ) ≤ (q : ℝ) ^ (L ^ D) := by exact_mod_cast h1
    rw [← mul_div_assoc]
    exact rate_div_le hμs (pow_pos (by linarith only [hq1]) _) (hL₀.trans h2)
  have hblock := rowLe_block hq hD hL2 hσ hβ ha1 has hβL
  exact fun A => (hblock A).trans (rate_sum hμs.le b1 (hT₁ s hs1) b2 b2' b3)

/-! ## The rate -/

/-- **The one-site probability has a decay rate `lam`**, and `lam` controls all row sums: for every `μ > lam` there is a
number `s` of periods whose row sums are at most `μ ^ s` on all large grids with the parity `b` of the side. -/
theorem exists_rate {q D b : ℕ} (hq : 2 ≤ q) (hD : 2 ≤ D) (hb : b < 2) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ IsSiteRate q D σ b lam ∧ ∀ μ : ℝ, lam < μ → μ < 1 →
      ∃ s L₁ : ℕ, 1 ≤ s ∧ ∀ L, L₁ ≤ L → L % 2 = b → RowLe (q : ℝ) (periods L D σ s) (μ ^ s) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hη0 : 0 < eta (q : ℝ) := zero_lt_eta hq1
  have hη1 : eta (q : ℝ) < 1 := eta_lt_one' hq1
  obtain ⟨η, hη, hη'⟩ := exists_between hη1
  have hone : ∀ L, 2 ≤ L → L % 2 = b → RowLe (q : ℝ) (periods L D σ 1) (eta (q : ℝ) ^ 1) := fun L hL _ => by
    rw [pow_one]
    exact rowLe_period hq (by omega) hL hσ
  obtain ⟨T, hT⟩ := siteSeq_le_of_rowLe hq hD hb hσ hη0 hη1 hη le_rfl hone
  have hc : 0 < (((q : ℝ) ^ 2 + 1) ^ (2 * D))⁻¹ := by positivity
  obtain ⟨lam, h0, h1, hlim, hfreq⟩ := exists_limit (m := siteSeq q D σ b) hc (hη0.trans hη) hη'
    (rate_pow_le_siteSeq hq (by omega : 1 ≤ D) hb hσ)
    (fun T' => ⟨max T T', le_max_right T T', hT _ (le_max_left T T')⟩)
    (fun x μ hx0 hxμ hμ1 hx => by
      obtain ⟨x₁, hx₁, hx₁μ⟩ := exists_between hxμ
      obtain ⟨s, L₁, hs, hrow⟩ := exists_rowLe_of_siteSeq hq hD hb hσ hx0 hx₁ hx
      exact siteSeq_le_of_rowLe hq hD hb hσ (hx0.trans hx₁) (hx₁μ.trans hμ1) hx₁μ hs hrow)
  refine ⟨lam, h0, h1, hlim, fun μ hμ _ => ?_⟩
  obtain ⟨x, hx0, hxμ, hx⟩ := hfreq μ hμ
  exact exists_rowLe_of_siteSeq hq hD hb hσ hx0 hxμ hx

/-- **The one-site probability from below, on every grid.** By folding, a smaller grid has a larger one-site
probability, so the rate bounds `siteProb` also at times much larger than the side. -/
theorem le_siteProb_of_rate {q D b : ℕ} (hq : 2 ≤ q) (hD : 2 ≤ D) (hb : b < 2) {σ : ℕ → Fin D × Fin 2} {lam ν : ℝ}
    (h : IsSiteRate q D σ b lam) (hν0 : 0 < ν) (hν : ν < lam) :
    ∃ t₀ : ℕ, ∀ t L, t₀ ≤ t → 1 ≤ L → L % 2 = b → ν ^ t ≤ siteProb q D σ L t := by
  have h' : Tendsto (fun t : ℕ => siteSeq q D σ b t ^ ((t : ℝ)⁻¹)) atTop (𝓝 lam) := h
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_order.1 h').1 ν hν)
  refine ⟨max T 1, fun t L ht hL hLb => ?_⟩
  have ht1 : 1 ≤ t := (le_max_right T 1).trans ht
  have h1 : ν < siteSeq q D σ b t ^ ((t : ℝ)⁻¹) := hT t ((le_max_left T 1).trans ht)
  have h2 : 0 ≤ siteSeq q D σ b t := rate_siteProb_nonneg (by omega) σ _ t
  obtain ⟨hNb, -, -, hN⟩ := rate_side (b := b) (by omega : 1 ≤ D) hb t
  calc ν ^ t ≤ (siteSeq q D σ b t ^ ((t : ℝ)⁻¹)) ^ t := pow_le_pow_left₀ hν0.le h1.le t
    _ = siteSeq q D σ b t := Real.rpow_inv_natCast_pow h2 (by omega)
    _ ≤ siteProb q D σ L t := siteProb_le (by omega : 1 ≤ q) σ hL hN (hNb.trans hLb.symm)

end StrongDesign.GridSharp

end

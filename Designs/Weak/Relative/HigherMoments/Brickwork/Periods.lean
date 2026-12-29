import Designs.Weak.Relative.HigherMoments.Brickwork.CopyCost
import Designs.Weak.Relative.HigherMoments.Brickwork.CopyRecursion

/-!
# The number of periods

The pairs of cut sets with the norm `pairNorm` form a `CutFamily`: 48 periods of the brickwork circuit halve the
exponent (`pairNorm_step`), and `m` copies are removed at a cost linear in the numbers of groups
(`pairNorm_dropCopies_le`). With `m` of order `√k` and degree `s` of order `√m` the recursion `CutFamily.le_exp_add`
takes a number of periods of order `k`.

## Main results

* `exists_cutRate`: a weight `c₁ log (2 + s)` for every group in `Ac` that one round can still decrease;
* `cutFamily`: the instance of `CutFamily`;
* **`exists_periods`**: after at most `48 K k` periods `pairNorm` is at most `exp (2 u |Ac| + 2 v |Af|)`, for all pairs
  of sets of groups;
* **`pairNorm_halving`**: every further 48 periods halve the exponent.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign ChainCuts

/-! ## The weights -/

theorem two_mul_div_le {q : ℕ} (hq : 2 ≤ q) : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 4 / 5 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [hq']

theorem degreeNorm_pos {q : ℕ} {C c : ℝ} (hC : 1 ≤ C) (j : ℕ) : 0 < degreeNorm q C c j :=
  lt_min (Real.exp_pos _) (mul_pos (zero_lt_one.trans_le hC) (Real.rpow_pos_of_pos (by positivity) _))

/-- `log b ≤ -log (5/4)` for the norm `b` of two layers. -/
theorem log_degreeNorm_le {q : ℕ} {C c : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (j : ℕ) :
    Real.log (degreeNorm q C c j) ≤ -Real.log (5 / 4) := by
  have h1 : degreeNorm q C c j ≤ 4 / 5 := by
    refine (min_le_left _ _).trans ?_
    rw [exp_neg_brickRate hq]
    exact two_mul_div_le hq
  have h2 := Real.log_le_log (degreeNorm_pos hC j) h1
  rwa [show (4 : ℝ) / 5 = (5 / 4)⁻¹ by norm_num, Real.log_inv] at h2

/-- `b² exp y ≤ 4/5` if `2 log b + y ≤ -log (5/4)`. -/
theorem sq_mul_exp_le {b y : ℝ} (hb : 0 < b) (h : 2 * Real.log b + y ≤ -Real.log (5 / 4)) :
    b ^ 2 * Real.exp y ≤ 4 / 5 := by
  have h1 : b ^ 2 * Real.exp y = Real.exp (Real.log b + Real.log b + y) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hb]
    ring
  have h2 : Real.exp (-Real.log (5 / 4)) = 4 / 5 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [h1, ← h2]
  exact Real.exp_le_exp.2 (by linarith only [h])

/-- **The weight of a group in `Ac`** can be of order `log (2 + s)`. -/
theorem exists_cutRate {q : ℕ} {C c : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ s : ℕ,
      degreeNorm q C c (s + 1) ^ 2 * Real.exp (6 * (c₁ * Real.log (2 + s))) ≤ 4 / 5 := by
  set h := Real.log (5 / 4)
  have hh : 0 < h := Real.log_pos (by norm_num)
  have hlC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hD : 0 < 2 * (Real.log C + h) := by linarith only [hh, hlC]
  set l := h / (2 * (Real.log C + h))
  have hl : 0 < l := div_pos hh hD
  have hlD : l * (2 * (Real.log C + h)) = h := div_mul_cancel₀ h hD.ne'
  have hl1 : l ≤ 1 := (div_le_one hD).2 (by linarith only [hh, hlC])
  refine ⟨min 1 (l * c / 3), lt_min one_pos (by positivity), min_le_left _ _, fun s => ?_⟩
  refine sq_mul_exp_le (degreeNorm_pos hC _) ?_
  have hs : (0 : ℝ) < 2 + s := by positivity
  have hx : 0 ≤ Real.log (2 + s) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) s])
  have h1 := log_degreeNorm_le (c := c) hq hC (s + 1)
  have h2 : Real.log (degreeNorm q C c (s + 1)) ≤ Real.log C - c * Real.log (2 + s) := by
    have e : (1 : ℝ) + ((s + 1 : ℕ) : ℝ) = 2 + s := by
      push_cast
      ring
    have h3 := Real.log_le_log (degreeNorm_pos hC (s + 1)) (min_le_right (Real.exp (-brickRate q))
      (C * (1 + ((s + 1 : ℕ) : ℝ)) ^ (-c)))
    rw [e, Real.log_mul (by linarith only [hC]) (Real.rpow_pos_of_pos hs _).ne', Real.log_rpow hs] at h3
    linarith only [h3]
  set a := Real.log (degreeNorm q C c (s + 1))
  set x := Real.log (2 + (s : ℝ))
  have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hl1)
  have h5 := mul_le_mul_of_nonneg_left h2 hl.le
  have h6 := mul_le_mul_of_nonneg_right (min_le_right 1 (l * c / 3)) hx
  linarith only [h4, h5, h6, hlD]

/-- The weight of a group in `Af`. -/
theorem degreeNorm_mul_exp_le {q : ℕ} {C c y : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hy : y ≤ 1 / 5) (j : ℕ) :
    degreeNorm q C c j ^ 2 * Real.exp y ≤ 4 / 5 := by
  refine sq_mul_exp_le (degreeNorm_pos hC _) ?_
  have h1 := log_degreeNorm_le (c := c) hq hC j
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
  norm_num at h2
  linarith only [h1, h2, hy]

/-! ## 48 periods -/

section Step

variable {n q s t : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {p p' : ℕ} {Ac Af : Finset ℕ} {C c b u v : ℝ}

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-- **48 periods halve the exponent.** -/
theorem pairNorm_half {W : MatA} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 ≤ c) (h : BrickworkDegreeDecay q C c)
    (hpp : p + p' = 1) (hn : 1 ≤ n) (hA : Ac ⊆ Af) (hAn : ∀ g ∈ Af, 194 * g < n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hvu : 288 * v ≤ u) (hdu : degreeNorm q C c (s + 1) ^ 2 * Real.exp (3 * u) ≤ 4 / 5)
    (hdv : degreeNorm q C c 1 ^ 2 * Real.exp (3 * v) ≤ 4 / 5)
    (hb : ∀ Bc Bf, Bc ⊆ Bf → Bf ⊆ neighbours n 194 Af →
      pairNorm s p 194 0 Bc Bf W ≤ Real.exp (b + (u * Bc.card + v * Bf.card))) :
    pairNorm s p 194 0 Ac Af ((twoLayers n q t α p p')^[48] W) ≤
      Real.exp (b + 1 / 2 * (u * Ac.card + v * Af.card)) := by
  have h1 := pairNorm_step (r := 24) hq hC hc h hpp hn (by norm_num) hA hAn hu hv (by norm_num) (by norm_num) hdu hdv hb
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have h2 : ((1 + 4 / 5 : ℝ) / 2) ^ 24 ≤ 1 / 12 := by norm_num
  have h3 := mul_le_mul_of_nonneg_right h2 hu
  have h4 := mul_le_mul_of_nonneg_right h2 hv
  have h5 : 3 * (((1 + 4 / 5 : ℝ) / 2) ^ 24 * u + ((24 : ℕ) : ℝ) * v) ≤ 1 / 2 * u := by
    push_cast
    linarith only [h3, hvu]
  have h6 : 3 * (((1 + 4 / 5 : ℝ) / 2) ^ 24 * v) ≤ 1 / 2 * v := by linarith only [h4, hv]
  have h7 := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) Ac.card)
  have h8 := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (α := ℝ) Af.card)
  linarith only [h7, h8]

/-- **Every 48 periods halve the exponent**, if the bound holds for all pairs of sets of groups. -/
theorem pairNorm_halving {W : MatA} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 ≤ c) (h : BrickworkDegreeDecay q C c)
    (hpp : p + p' = 1) (hn : 1 ≤ n) (hu : 0 ≤ u) (hv : 0 ≤ v) (hvu : 288 * v ≤ u)
    (hdu : degreeNorm q C c (s + 1) ^ 2 * Real.exp (3 * u) ≤ 4 / 5)
    (hdv : degreeNorm q C c 1 ^ 2 * Real.exp (3 * v) ≤ 4 / 5)
    (hb : ∀ Ac Af, Ac ⊆ Af → (∀ g ∈ Af, 194 * g < n) →
      pairNorm s p 194 0 Ac Af W ≤ Real.exp (u * Ac.card + v * Af.card)) (w : ℕ) :
    ∀ Ac Af, Ac ⊆ Af → (∀ g ∈ Af, 194 * g < n) →
      pairNorm s p 194 0 Ac Af ((twoLayers n q t α p p')^[48 * w] W) ≤
        Real.exp ((1 / 2) ^ w * (u * Ac.card + v * Af.card)) := by
  induction w with
  | zero =>
    intro Ac Af hA hAn
    rw [pow_zero, one_mul]
    exact hb Ac Af hA hAn
  | succ w ih =>
    intro Ac Af hA hAn
    have hz0 : (0 : ℝ) ≤ (1 / 2) ^ w := by positivity
    have hz1 : ((1 : ℝ) / 2) ^ w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hmono : ∀ {x d : ℝ}, 0 ≤ x → d ^ 2 * Real.exp (3 * x) ≤ 4 / 5 →
        d ^ 2 * Real.exp (3 * ((1 / 2) ^ w * x)) ≤ 4 / 5 := fun {x d} hx hd => by
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg d)).trans hd
      have h1 := mul_le_mul_of_nonneg_right hz1 hx
      linarith only [h1]
    have h1 := pairNorm_half (b := 0) (u := (1 / 2) ^ w * u) (v := (1 / 2) ^ w * v)
      (W := (twoLayers n q t α p p')^[48 * w] W) hq hC hc h hpp hn hA hAn (mul_nonneg hz0 hu) (mul_nonneg hz0 hv)
      (by
        have h2 := mul_le_mul_of_nonneg_left hvu hz0
        linarith only [h2]) (hmono hu hdu) (hmono hv hdv) fun Bc Bf hB hBf => by
        refine (ih Bc Bf hB fun g hg => lt_of_mem_neighbours (hBf hg)).trans (Real.exp_le_exp.2 (le_of_eq ?_))
        ring
    rw [show 48 * (w + 1) = 48 + 48 * w by ring, Function.iterate_add_apply]
    refine h1.trans (Real.exp_le_exp.2 (le_of_eq ?_))
    ring

end Step

/-! ## The states -/

/-- The groups at distance at most `e` from `A`. -/
def ball (e : ℕ) (A : Finset ℕ) : Finset ℕ := A.biUnion fun a => Finset.Icc (a - e) (a + e)

theorem mem_ball {e g : ℕ} {A : Finset ℕ} : g ∈ ball e A ↔ ∃ a ∈ A, a - e ≤ g ∧ g ≤ a + e := by
  simp only [ball, Finset.mem_biUnion, Finset.mem_Icc]

theorem card_ball_le (e : ℕ) (A : Finset ℕ) : (ball e A).card ≤ (2 * e + 1) * A.card := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul A _ (2 * e + 1) fun a _ => ?_).trans (le_of_eq ?_))
  · rw [Nat.card_Icc]
    omega
  · rw [smul_eq_mul, mul_comm]

theorem subset_ball_zero (A : Finset ℕ) : A ⊆ ball 0 A := fun a ha => mem_ball.2 ⟨a, ha, by omega, by omega⟩

theorem neighbours_subset_ball {n ℓ e : ℕ} {A B : Finset ℕ} (h : B ⊆ ball e A) : neighbours n ℓ B ⊆ ball (e + 1) A := by
  intro g hg
  have h1 := (Finset.mem_filter.1 hg).1
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image] at h1
  rcases h1 with (h1 | ⟨g', h1, e1⟩) | ⟨g', h1, e1⟩ <;> obtain ⟨a, ha, h2, h3⟩ := mem_ball.1 (h h1) <;>
    exact mem_ball.2 ⟨a, ha, by omega, by omega⟩

/-- The pairs `(Ac, Af)` that are considered after `j` steps on the way to pairs near `A₀` after `T` steps. -/
def GoodState (n T : ℕ) (A₀ : Finset ℕ) (j : ℕ) (P : Finset ℕ × Finset ℕ) : Prop :=
  P.1 ⊆ P.2 ∧ (∀ g ∈ P.2, 194 * g < n) ∧ ∃ e, e + j ≤ T ∧ P.2 ⊆ ball e A₀

/-- The norms `pairNorm` after `48 j` periods, for all normalised `Y ⪰ 0` on `d ≤ k` copies. -/
def CutFam (n q s p p' k d : ℕ) (F : ℕ → Finset ℕ × Finset ℕ → ℝ) : Prop :=
  d ≤ k ∧ ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (Y : Matrix (PReg n q d 0 × α) (PReg n q d 0 × α) ℂ),
    Y.PosSemidef ∧ hsN (haarCE d 0 α Y) = 1 ∧
      F = fun j P => pairNorm s p 194 0 P.1 P.2 ((twoLayers n q d α p p')^[48 * j] Y)

/-- **The recursion applies to the pairs of cut sets.** -/
theorem cutFamily {n q s k m T p p' : ℕ} {C c A g₀ u v : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 ≤ c)
    (h : BrickworkDegreeDecay q C c) (hpp : p + p' = 1) (hn : 1 ≤ n) (hs : 1 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hvu : 288 * v ≤ u) (hdu : degreeNorm q C c (s + 1) ^ 2 * Real.exp (3 * u) ≤ 4 / 5)
    (hdv : degreeNorm q C c 1 ^ 2 * Real.exp (3 * v) ≤ 4 / 5) (hAv : Real.log (2 * k + 1) * (3880 * s) ≤ A * v)
    (hAu : Real.log (2 * k + 1) * (776 * m) ≤ A * u)
    (hg : Real.log (2 * k + 1) * (3880 * s + 776 * k) * (2 * T + 1) ≤ g₀ * v) (A₀ : Finset ℕ) :
    CutFamily m (1 / 2) A (v * A₀.card) g₀ (fun P : Finset ℕ × Finset ℕ => u * P.1.card + v * P.2.card)
      (GoodState n T A₀) (CutFam n q s p p' k) := by
  have hq1 : 1 ≤ q := by omega
  have hL : 0 ≤ Real.log (2 * (k : ℝ) + 1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  have hZ : ∀ P : Finset ℕ × Finset ℕ, 0 ≤ u * P.1.card + v * P.2.card := fun P => by positivity
  -- the cost of removing at most `m` copies
  have hcost : ∀ (P : Finset ℕ × Finset ℕ) (e : ℕ), e ≤ m →
      Real.log (2 * k + 1) * (20 * ((194 : ℕ) : ℝ) * s * P.2.card + 4 * ((194 : ℕ) : ℝ) * e * P.1.card) ≤
        A * (u * P.1.card + v * P.2.card) := by
    intro P e he
    have he' : (e : ℝ) ≤ m := by exact_mod_cast he
    have h1 := mul_le_mul_of_nonneg_right hAv (Nat.cast_nonneg (α := ℝ) P.2.card)
    have h2 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he'
      (by norm_num : (0 : ℝ) ≤ 776)) hL).trans hAu) (Nat.cast_nonneg (α := ℝ) P.1.card)
    push_cast
    linarith only [h1, h2]
  refine ⟨hZ, ?_, ?_, ?_, ?_⟩
  · rintro d F ⟨hdk, α, _, _, Y, hY, hY1, rfl⟩ P ⟨hP, -, e, he, hPe⟩
    refine (pairNorm_le_exp (k := k) hq1 hn hs (by norm_num) hdk α Y hY hY1 hP _).trans (Real.exp_le_exp.2 ?_)
    have h1 : (P.2.card : ℝ) ≤ (2 * T + 1) * A₀.card := by
      have h2 := (Finset.card_le_card hPe).trans (card_ball_le e A₀)
      have h3 : (2 * e + 1) * A₀.card ≤ (2 * T + 1) * A₀.card := Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast h2.trans h3
    have h4 : (P.1.card : ℝ) ≤ P.2.card := by exact_mod_cast Finset.card_le_card hP
    have h5 : (d : ℝ) ≤ k := by exact_mod_cast hdk
    have h6 : (d : ℝ) * P.1.card ≤ k * P.2.card := mul_le_mul h5 h4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h7 : 20 * ((194 : ℕ) : ℝ) * s * P.2.card + 4 * ((194 : ℕ) : ℝ) * d * P.1.card ≤
        (3880 * s + 776 * k) * P.2.card := by
      push_cast
      linarith only [h6]
    have h8 : (0 : ℝ) ≤ 3880 * s + 776 * k := by positivity
    have h9 := mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left h1 h8)) hL
    have h10 := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) A₀.card)
    have h11 := hZ P
    linarith only [h9, h10, h11]
  · rintro d F ⟨-, α, _, _, Y, -, -, rfl⟩ j b hb P ⟨hP, hPn, e, he, hPe⟩
    change pairNorm s p 194 0 P.1 P.2 ((twoLayers n q d α p p')^[48 * (j + 1)] Y) ≤ _
    rw [show 48 * (j + 1) = 48 + 48 * j by ring, Function.iterate_add_apply]
    exact pairNorm_half hq hC hc h hpp hn hP hPn hu hv hvu hdu hdv fun Bc Bf hB hBf =>
      hb (Bc, Bf) ⟨hB, fun g hg => lt_of_mem_neighbours (hBf hg), e + 1, by omega,
        hBf.trans (neighbours_subset_ball hPe)⟩
  · rintro d F ⟨hdk, α, _, _, Y, hY, hY1, rfl⟩
    obtain ⟨β, _, _, Y', hY', hY1', hb⟩ := pairNorm_dropCopies_le (k := k) (ℓ := 194) (p := p) (p' := p') hq1 hn hs
      (by norm_num) d hdk α Y hY hY1
    refine ⟨_, ⟨by omega, β, inferInstance, inferInstance, Y', hY', hY1', rfl⟩, fun j P hP => ?_⟩
    exact (hb P.1 P.2 (48 * j) hP.1).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hcost P m le_rfl))
      (hsN_nonneg _))
  · rintro d hd F ⟨hdk, α, _, _, Y, hY, hY1, rfl⟩ j P hP
    exact (pairNorm_le_exp (k := k) hq1 hn hs (by norm_num) hdk α Y hY hY1 hP.1 _).trans
      (Real.exp_le_exp.2 (hcost P d hd.le))

/-! ## The choice of the parameters -/

/-- The parameters: `m = ⌊√k⌋ + 1` copies are removed at a time, and `s = ⌊√m⌋`. -/
theorem copy_params {k : ℕ} (hk : 1 ≤ k) : ∃ m s : ℕ, 1 ≤ s ∧ 1 ≤ m ∧ s ≤ m ∧ k < m * m ∧ m * m ≤ 4 * k ∧
    Real.log (2 * k + 1) ≤ 5 * Real.log (2 + s) ∧ Real.log (2 * k + 1) * s ≤ 10 * m := by
  set r := Nat.sqrt k
  have hr1 : r * r ≤ k := Nat.sqrt_le k
  have hr2 : k < (r + 1) * (r + 1) := Nat.lt_succ_sqrt k
  have hr : 1 ≤ r := Nat.sqrt_pos.2 hk
  set s := Nat.sqrt (r + 1)
  have hs1 : s * s ≤ r + 1 := Nat.sqrt_le _
  have hs2 : r + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hs : 1 ≤ s := Nat.sqrt_pos.2 (by omega)
  have hlog : Real.log (2 * k + 1) ≤ 5 * Real.log (2 + s) := by
    have h1 : 2 * k + 1 ≤ (2 + s) ^ 5 := by
      have h2 : (r + 1) * (r + 1) ≤ (s + 1) * (s + 1) * ((s + 1) * (s + 1)) := Nat.mul_le_mul hs2.le hs2.le
      have h3 : (s + 1) * (s + 1) * ((s + 1) * (s + 1)) = (s + 1) ^ 4 := by ring
      have h4 : (s + 1) ^ 4 ≤ (2 + s) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h5 : 2 * (2 + s) ^ 4 ≤ (2 + s) * (2 + s) ^ 4 := Nat.mul_le_mul_right _ (by omega)
      have h6 : (2 + s) * (2 + s) ^ 4 = (2 + s) ^ 5 := by ring
      omega
    have h2 : (2 * (k : ℝ) + 1) ≤ (2 + (s : ℝ)) ^ 5 := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    exact_mod_cast h3
  refine ⟨r + 1, s, hs, by omega, by nlinarith only [hs1, hs], hr2, by nlinarith only [hr1, hr], hlog, ?_⟩
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : Real.log (2 + s) ≤ 2 * s := by
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + s by positivity)
    linarith only [h2, hs']
  have h2 : (s : ℝ) * s ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hs1
  have h3 := mul_le_mul_of_nonneg_right (hlog.trans (mul_le_mul_of_nonneg_left h1 (by norm_num)))
    (Nat.cast_nonneg (α := ℝ) s)
  linarith only [h2, h3]

/-- The number of steps is large enough for the logarithm of the start exponent `g₀ = G K M⁶`. -/
theorem log_start_le {a G : ℝ} (ha : 1 ≤ a) (hG : 1 ≤ G) {K M : ℝ} (hM : 1 ≤ M)
    (hK : 16 * a * (Real.log G + Real.log (16 * a) + 6) ≤ K) :
    Real.log (G * K * M ^ 6) ≤ 1 / (8 * (a * M)) * (K * M ^ 2) := by
  have ha0 : 0 < a := by linarith only [ha]
  have hlG := Real.log_nonneg hG
  have hla : 0 ≤ Real.log (16 * a) := Real.log_nonneg (by linarith only [ha])
  have hκ : Real.log G + Real.log (16 * a) + 6 ≤ K / (16 * a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hK]
  set κ := K / (16 * a)
  have hK' : K = 16 * a * κ := (mul_div_cancel₀ K (by positivity)).symm
  have hκ0 : 0 < κ := by linarith only [hκ, hlG, hla]
  have hM0 : 0 < M := by linarith only [hM]
  have h1 : Real.log (G * K * M ^ 6) = Real.log G + (Real.log (16 * a) + Real.log κ) + 6 * Real.log M := by
    rw [hK', Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hκ0.ne', Real.log_pow]
    push_cast
    ring
  have h2 : 1 / (8 * (a * M)) * (K * M ^ 2) = 2 * (κ * M) := by
    rw [hK']
    field_simp
    ring
  rw [h1, h2]
  have h3 := Real.log_le_sub_one_of_pos hκ0
  have h4 := Real.log_le_sub_one_of_pos hM0
  have h5 := mul_le_mul_of_nonneg_left hM hκ0.le
  have h6 := mul_le_mul_of_nonneg_right hκ hM0.le
  have h7 := mul_le_mul_of_nonneg_left hM (add_nonneg hlG hla)
  linarith only [h3, h4, h5, h6, h7]

/-- The start exponent. -/
theorem start_le {k m s T K : ℕ} {c₁ L : ℝ} (hc₁ : 0 < c₁) (hL : L ≤ 2 * k) (hm : 1 ≤ m) (hK : 1 ≤ K)
    (hs : s ≤ m) (hk : k ≤ m * m) (hT : T ≤ 2 * (K * (m * m))) :
    L * (3880 * s + 776 * k) * (2 * T + 1) ≤ 2 * 10 ^ 7 / c₁ * K * (m : ℝ) ^ 6 * (c₁ / 288) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hM : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm'
  have h1 : (k : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast hk
  have h2 : (s : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h3 : (s : ℝ) ≤ m := by exact_mod_cast hs
    exact h3.trans (le_self_pow₀ hm' two_ne_zero)
  have h3 : (T : ℝ) ≤ 2 * (K * (m : ℝ) ^ 2) := by
    rw [sq]
    exact_mod_cast hT
  have h4 : (1 : ℝ) ≤ K * (m : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hK' hM
  have h5 : L ≤ 2 * (m : ℝ) ^ 2 := by linarith only [hL, h1]
  have h6 : (3880 * (s : ℝ) + 776 * k) ≤ 4656 * (m : ℝ) ^ 2 := by linarith only [h1, h2]
  have h7 : (2 * (T : ℝ) + 1) ≤ 5 * (K * (m : ℝ) ^ 2) := by linarith only [h3, h4]
  have h8 : L * (3880 * s + 776 * k) * (2 * T + 1) ≤
      2 * (m : ℝ) ^ 2 * (4656 * (m : ℝ) ^ 2) * (5 * (K * (m : ℝ) ^ 2)) :=
    mul_le_mul (mul_le_mul h5 h6 (by positivity) (by positivity)) h7 (by positivity) (by positivity)
  have h9 : 2 * 10 ^ 7 / c₁ * K * (m : ℝ) ^ 6 * (c₁ / 288) = 2 * 10 ^ 7 / 288 * (K * (m : ℝ) ^ 6) := by
    field_simp
  rw [h9]
  refine h8.trans ?_
  have h10 : 2 * (m : ℝ) ^ 2 * (4656 * (m : ℝ) ^ 2) * (5 * (K * (m : ℝ) ^ 2)) = 46560 * (K * (m : ℝ) ^ 6) := by ring
  rw [h10]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **After a number of periods of order `k`** all pairs of sets of groups have `pairNorm` at most
`exp (2 u |Ac| + 2 v |Af|)`, for every normalised `Y ⪰ 0` on at most `k` copies. The weights `2 u` and `2 v` satisfy the
hypotheses of `pairNorm_halving`. -/
theorem exists_periods {q : ℕ} {C c : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hc : 0 < c) (h : BrickworkDegreeDecay q C c) :
    ∃ K : ℕ, ∀ {k : ℕ}, 1 ≤ k → ∃ (s T : ℕ) (u v : ℝ), 0 ≤ u ∧ 0 ≤ v ∧ 288 * v ≤ u ∧ u ≤ 3 * k ∧ T ≤ K * k ∧
      degreeNorm q C c (s + 1) ^ 2 * Real.exp (3 * (2 * u)) ≤ 4 / 5 ∧
      degreeNorm q C c 1 ^ 2 * Real.exp (3 * (2 * v)) ≤ 4 / 5 ∧
      ∀ {n p p' d : ℕ}, p + p' = 1 → 1 ≤ n → d ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
        (Y : Matrix (PReg n q d 0 × α) (PReg n q d 0 × α) ℂ), Y.PosSemidef → hsN (haarCE d 0 α Y) = 1 →
        ∀ Ac Af, Ac ⊆ Af → (∀ g ∈ Af, 194 * g < n) →
          pairNorm s p 194 0 Ac Af ((twoLayers n q d α p p')^[48 * T] Y) ≤
            Real.exp (2 * u * Ac.card + 2 * v * Af.card) := by
  obtain ⟨c₁, hc₁, hc₁1, hrate⟩ := exists_cutRate hq hC hc
  set a : ℝ := 12 * 10 ^ 6 / c₁
  have ha : 1 ≤ a := (one_le_div hc₁).2 (hc₁1.trans (by norm_num))
  have hac : a * c₁ = 12 * 10 ^ 6 := div_mul_cancel₀ _ hc₁.ne'
  set G : ℝ := 2 * 10 ^ 7 / c₁
  have hG : 1 ≤ G := (one_le_div hc₁).2 (hc₁1.trans (by norm_num))
  set K : ℕ := ⌈16 * a * (Real.log G + Real.log (16 * a) + 6)⌉₊
  have hKG : 16 * a * (Real.log G + Real.log (16 * a) + 6) ≤ K := Nat.le_ceil _
  have hKa : 96 * a ≤ K := by
    have h1 : 0 ≤ Real.log G + Real.log (16 * a) :=
      add_nonneg (Real.log_nonneg hG) (Real.log_nonneg (by linarith only [ha]))
    have h2 := mul_nonneg (show (0 : ℝ) ≤ 16 * a by linarith only [ha]) h1
    linarith only [hKG, h2]
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ K := by linarith only [hKa, ha]
    exact_mod_cast h1
  refine ⟨8 * K, fun {k} hk => ?_⟩
  obtain ⟨m, s, hs, hm, hsm, hkm, hmk, hLs, hLm⟩ := copy_params hk
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  set M : ℝ := ((r + 1 : ℕ) : ℝ)
  have hM : 1 ≤ M := by
    change (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ)
    exact_mod_cast hm
  set x := Real.log (2 + (s : ℝ))
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hx1 : 1 ≤ x := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith only [Real.exp_one_lt_d9, hs']
  have hx2 : x ≤ 3 * k := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + s by positivity)
    have h2 : s ≤ 2 * k := by nlinarith only [hmk, hsm, hs]
    have h3 : (s : ℝ) ≤ 2 * k := by exact_mod_cast h2
    have h4 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [h1, h3, h4]
  set u := c₁ * x
  set v := c₁ / 288
  have hu : 0 ≤ u := mul_nonneg hc₁.le (by linarith only [hx1])
  have hv : 0 < v := by positivity
  have hvu : 288 * v ≤ u := by
    have h1 := mul_le_mul_of_nonneg_left hx1 hc₁.le
    have h2 : 288 * v = c₁ := by
      change 288 * (c₁ / 288) = c₁
      ring
    linarith only [h1, h2]
  have hdu : degreeNorm q C c (s + 1) ^ 2 * Real.exp (3 * (2 * u)) ≤ 4 / 5 := by
    rw [show 3 * (2 * u) = 6 * (c₁ * x) by ring]
    exact hrate s
  have hdv : degreeNorm q C c 1 ^ 2 * Real.exp (3 * (2 * v)) ≤ 4 / 5 := by
    refine degreeNorm_mul_exp_le hq hC ?_ 1
    change 3 * (2 * (c₁ / 288)) ≤ 1 / 5
    linarith only [hc₁1]
  have hless : ∀ {y d : ℝ}, 0 ≤ y → d ^ 2 * Real.exp (3 * (2 * y)) ≤ 4 / 5 → d ^ 2 * Real.exp (3 * y) ≤ 4 / 5 :=
    fun {y d} hy hd =>
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hy])) (sq_nonneg d)).trans hd
  set T := K * (r + 1) * r + K * ((r + 1) * (r + 1))
  have hT : T ≤ 2 * (K * ((r + 1) * (r + 1))) := by
    have h1 : K * (r + 1) * r ≤ K * (r + 1) * (r + 1) := Nat.mul_le_mul_left _ (Nat.le_succ r)
    have h2 : K * (r + 1) * (r + 1) = K * ((r + 1) * (r + 1)) := by ring
    omega
  refine ⟨s, T, u, v, hu, hv.le, hvu, ?_, ?_, hdu, hdv, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hc₁1 (show 0 ≤ x by linarith only [hx1])
    linarith only [h1, hx2]
  · have h1 := Nat.mul_le_mul_left K hmk
    have h2 : 8 * K * k = 2 * (K * (4 * k)) := by ring
    omega
  intro n p p' d hpp hn hd α _ _ Y hY hY1 Ac Af hA hAn
  -- the recursion
  have hL2 : Real.log (2 * (k : ℝ) + 1) ≤ 2 * k := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * k + 1 by positivity)
    linarith only [h1]
  have hAv : Real.log (2 * k + 1) * (3880 * s) ≤ a * M * v := by
    have h1 : a * M * v = 12 * 10 ^ 6 / 288 * M := by
      change a * M * (c₁ / 288) = _
      linear_combination M / 288 * hac
    rw [h1]
    linarith only [hLm, hM]
  have hAu : Real.log (2 * k + 1) * (776 * ((r + 1 : ℕ) : ℝ)) ≤ a * M * u := by
    have h1 : a * M * u = 12 * 10 ^ 6 * (x * M) := by
      change a * M * (c₁ * x) = _
      linear_combination M * x * hac
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_right hLs (show 0 ≤ M by linarith only [hM])
    have h3 : 0 ≤ x * M := mul_nonneg (by linarith only [hx1]) (by linarith only [hM])
    change Real.log (2 * k + 1) * (776 * M) ≤ _
    linarith only [h2, h3]
  have hfam := cutFamily (A := a * M) (g₀ := G * K * M ^ 6) (T := T) (m := r + 1) hq hC hc.le h hpp hn hs hu hv.le hvu
    (hless hu hdu) (hless hv.le hdv) hAv hAu (start_le hc₁ hL2 hm hK1 hsm hkm.le hT) Af
  have haM : 0 < a * M := mul_pos (by linarith only [ha]) (by linarith only [hM])
  have haM1 : 1 ≤ a * M := one_le_mul_of_one_le_of_one_le ha hM
  have hS : Real.log 4 ≤ 1 / (8 * (a * M)) * ((K * (r + 1) : ℕ) : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    have h2 : 1 / (8 * (a * M)) * ((K * (r + 1) : ℕ) : ℝ) = K / (8 * a) := by
      rw [Nat.cast_mul]
      change 1 / (8 * (a * M)) * (K * M) = _
      have hM0 : M ≠ 0 := by linarith only [hM]
      field_simp
    rw [h2, le_div_iff₀ (by linarith only [ha])]
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 8 * a by linarith only [ha])
    linarith only [h3, hKa]
  have hN : Real.log (G * K * M ^ 6) ≤ 1 / (8 * (a * M)) * ((K * ((r + 1) * (r + 1)) : ℕ) : ℝ) := by
    refine (log_start_le ha hG hM hKG).trans (le_of_eq ?_)
    rw [Nat.cast_mul, Nat.cast_mul, sq]
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have h1 := hfam.le_exp_add (δ := 1 / (8 * (a * M))) (S := K * (r + 1)) (N := K * ((r + 1) * (r + 1))) (r := r)
    (d := d) (P := (Ac, Af)) (by positivity) (by positivity) (by positivity) (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [haM1]) haM.le (by
      field_simp
      norm_num) hS hN ⟨hd, α, inferInstance, inferInstance, Y, hY, hY1, rfl⟩ (by omega)
    ⟨hA, hAn, 0, by omega, subset_ball_zero Af⟩
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have h2 := mul_nonneg hu (Nat.cast_nonneg (α := ℝ) Ac.card)
  change v * Af.card + (u * Ac.card + v * Af.card) ≤ _
  linarith only [h2]

end StrongKDesign

end

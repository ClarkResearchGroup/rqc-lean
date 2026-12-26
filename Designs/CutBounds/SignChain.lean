import Designs.Model.TwoQueries.RandomEdgeStatement
import RqcLean.Probability.Bernoulli

/-!
# The swap signs of a fixed list of gates

Input `|0…0⟩` on two copies of the register, then a fixed list of two-site gates, each Haar averaged, then the swap of
the two copies of every site is measured; `D` is the set of sites with sign `−1`. A gate list is written here latest
gate first (`r`). With `a = q/(q²+1)`, one gate maps the means `f B` of the products of signs over the sets `B` by
`gateOp a e`, and the outcome `D` evolves by a Markov chain (`stepL a e`) that flips both signs of the edge or neither.
The quantum side is in `Designs/CutBounds/SiteTest.lean`.

## The exponential moment

Let `X` be a sum of products of signs `∑_B c_B χ_B` with `c_B ≥ 0` in which the sets that contain a given site have
total weight at most `1`; the sum over a family of disjoint sets is an example. Take off the last gate, and let `κ ≤ 2`
be the weight of the sets that it splits. Given the signs before it, `X` takes one of two values, which differ by at
most `2κ`. By Hoeffding's lemma the conditional mean of `e^{θX}` is at most `e^{θ²κ}` times `e^{θX'}`, `X'` the
conditional mean of `X`. Now `X'` is again such a sum, and its total weight is smaller by `(1 − 2a) κ`. So the sum of
all `κ` is `(∑ c_B − 𝔼X)/(1 − 2a)`.

## Main results

* `chiB_symmDiff`: flipping both signs on `xy` changes the product of the signs over `B` exactly if `B` splits `x, y`.
* `evL_chiB`: the chain reproduces the means `pull a r B` of the products of signs.
* `linearMap_ext_chiB`: a linear functional is determined by its values on the products of signs.
* `evL_exp_char_le`: `𝔼 e^{θX} ≤ exp(θ 𝔼X + θ² (∑ c_B − 𝔼X)/(1 − 2a))`, for every list of gates and every real `θ`.
* `evL_exp_sum_le`: the case of a family of disjoint sets.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset

variable {V : Type*} [DecidableEq V]

/-! ## Products of signs -/

/-- The sign at `x`; `D` is the set of sites with outcome `−1`. -/
def sgn (D : Finset V) (x : V) : ℝ := if x ∈ D then -1 else 1

/-- The product of the signs over `B`. -/
def chiB (B D : Finset V) : ℝ := ∏ x ∈ B, sgn D x

theorem sgn_mul_self (D : Finset V) (x : V) : sgn D x * sgn D x = 1 := by
  unfold sgn; split_ifs <;> norm_num

theorem abs_sgn (D : Finset V) (x : V) : |sgn D x| = 1 := by
  unfold sgn; split_ifs <;> norm_num

theorem abs_chiB (B D : Finset V) : |chiB B D| = 1 := by
  rw [chiB, abs_prod]
  exact prod_eq_one fun x _ => abs_sgn D x

theorem chiB_empty_right (B : Finset V) : chiB B ∅ = 1 := by simp [chiB, sgn]

theorem chiB_insert {B : Finset V} {y : V} (hy : y ∉ B) (D : Finset V) :
    chiB (insert y B) D = sgn D y * chiB B D := prod_insert hy

theorem chiB_erase {B : Finset V} {x : V} (hx : x ∈ B) (D : Finset V) :
    chiB (B.erase x) D = sgn D x * chiB B D := by
  rw [chiB, chiB, ← mul_prod_erase B _ hx, ← mul_assoc, sgn_mul_self, one_mul]

theorem sgn_symmDiff (D : Finset V) {x y : V} (hxy : x ≠ y) (z : V) :
    sgn (symmDiff D {x, y}) z = (if z = x then -1 else 1) * (if z = y then -1 else 1) * sgn D z := by
  unfold sgn
  by_cases h1 : z = x
  · subst h1
    by_cases h : z ∈ D <;> simp [mem_symmDiff, h, hxy]
  · by_cases h2 : z = y
    · subst h2
      by_cases h : z ∈ D <;> simp [mem_symmDiff, h, h1]
    · by_cases h : z ∈ D <;> simp [mem_symmDiff, h, h1, h2]

/-- Flipping both signs on `xy` changes the sign of `chiB B` exactly if `B` splits `x` and `y`. -/
theorem chiB_symmDiff (B D : Finset V) {x y : V} (hxy : x ≠ y) :
    chiB B (symmDiff D {x, y}) = (if (x ∈ B ↔ y ∈ B) then 1 else -1) * chiB B D := by
  simp only [chiB, sgn_symmDiff D hxy, prod_mul_distrib, prod_ite_eq']
  by_cases h1 : x ∈ B <;> by_cases h2 : y ∈ B <;> simp [h1, h2]

end StrongKDesign.ScaleChain

namespace StrongKDesign.GateCount

open StrongDesign Finset StrongKDesign.ScaleChain

variable {n : ℕ}

/-! ## The means -/

/-- One gate on the means of the products of signs: a set that the edge does not split is kept, a split set `B` goes
to `a` times the sum of the values at `B` without the edge and `B` with the edge. -/
def gateOp (a : ℝ) (e : Edge n) (f : Finset (Fin n) → ℝ) (B : Finset (Fin n)) : ℝ :=
  if IsConflict B e then a * (f (B \ {e.1.1, e.1.2}) + f (B ∪ {e.1.1, e.1.2})) else f B

/-- The means after the gates of `r` (latest gate first) on the input `|0…0⟩`. -/
def pull (a : ℝ) : List (Edge n) → Finset (Fin n) → ℝ
  | [] => fun _ => 1
  | e :: r => gateOp a e (pull a r)

theorem sdiff_pair_of_notMem {B : Finset (Fin n)} {x y : Fin n} (hy : y ∉ B) : B \ {x, y} = B.erase x := by
  ext v
  simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
  constructor
  · tauto
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun h => h.elim h1 fun h => hy (h ▸ h2)⟩

theorem union_pair_of_mem {B : Finset (Fin n)} {x y : Fin n} (hx : x ∈ B) : B ∪ {x, y} = insert y B := by
  ext v
  simp only [mem_union, mem_insert, mem_singleton]
  constructor
  · rintro (h | h | h)
    exacts [Or.inr h, Or.inr (h ▸ hx), Or.inl h]
  · tauto

/-! ## The chain of outcomes -/

/-- The probability that the gate on `e` flips both signs of the outcome `D`. -/
def flipP (a : ℝ) (e : Edge n) (D : Finset (Fin n)) : ℝ := (1 - a * (sgn D e.1.1 + sgn D e.1.2)) / 2

/-- One gate of the outcome chain, on functions of the outcome. -/
def stepL (a : ℝ) (e : Edge n) : (Finset (Fin n) → ℝ) →ₗ[ℝ] (Finset (Fin n) → ℝ) where
  toFun g D := (1 - flipP a e D) * g D + flipP a e D * g (symmDiff D {e.1.1, e.1.2})
  map_add' g h := by
    funext D
    simp only [Pi.add_apply]
    ring
  map_smul' c g := by
    funext D
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem stepL_apply (a : ℝ) (e : Edge n) (g : Finset (Fin n) → ℝ) (D : Finset (Fin n)) :
    stepL a e g D = (1 - flipP a e D) * g D + flipP a e D * g (symmDiff D {e.1.1, e.1.2}) := rfl

/-- The expectation of a function of the outcome after the gates of `r` (latest gate first), from all signs `+`. -/
def evL (a : ℝ) : List (Edge n) → (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ
  | [] => LinearMap.proj ∅
  | e :: r => (evL a r).comp (stepL a e)

theorem flipP_mem {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (e : Edge n) (D : Finset (Fin n)) :
    0 ≤ flipP a e D ∧ flipP a e D ≤ 1 := by
  unfold flipP sgn
  split_ifs <;> constructor <;> linarith

theorem evL_mono {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (r : List (Edge n)) : Monotone (evL a r) := by
  induction r with
  | nil => exact fun f g h => h ∅
  | cons e r ih =>
    refine fun f g h => ih fun D => ?_
    have hp := flipP_mem ha0 ha e D
    rw [stepL_apply, stepL_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (h D) (sub_nonneg.2 hp.2))
      (mul_le_mul_of_nonneg_left (h _) hp.1)

/-- One gate of the chain on a product of signs. -/
theorem stepL_chiB (a : ℝ) (e : Edge n) (B : Finset (Fin n)) :
    stepL a e (chiB B) = if IsConflict B e then
      a • (chiB (B \ {e.1.1, e.1.2}) + chiB (B ∪ {e.1.1, e.1.2})) else chiB B := by
  have key : ∀ x y : Fin n, x ∈ B → y ∉ B → ∀ D : Finset (Fin n),
      chiB (B \ {x, y}) D = sgn D x * chiB B D ∧ chiB (B ∪ {x, y}) D = sgn D y * chiB B D := by
    intro x y hx hy D
    rw [sdiff_pair_of_notMem hy, union_pair_of_mem hx]
    exact ⟨chiB_erase hx D, chiB_insert hy D⟩
  split_ifs with hc
  · funext D
    have hiff : ¬(e.1.1 ∈ B ↔ e.1.2 ∈ B) := by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact fun h => h2 (h.1 h1)
      · exact fun h => h1 (h.2 h2)
    have hsum : chiB (B \ {e.1.1, e.1.2}) D + chiB (B ∪ {e.1.1, e.1.2}) D =
        (sgn D e.1.1 + sgn D e.1.2) * chiB B D := by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [(key _ _ h1 h2 D).1, (key _ _ h1 h2 D).2]
        ring
      · rw [pair_comm, (key _ _ h2 h1 D).1, (key _ _ h2 h1 D).2]
        ring
    rw [stepL_apply, chiB_symmDiff B D e.2, ite_eq_right hiff, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hsum]
    unfold flipP
    ring
  · funext D
    have hiff : (e.1.1 ∈ B ↔ e.1.2 ∈ B) := by
      unfold IsConflict at hc
      tauto
    rw [stepL_apply, chiB_symmDiff B D e.2, ite_eq_left hiff]
    ring

theorem evL_chiB (a : ℝ) (r : List (Edge n)) (B : Finset (Fin n)) : evL a r (chiB B) = pull a r B := by
  induction r generalizing B with
  | nil => exact chiB_empty_right B
  | cons e r ih =>
    rw [evL, LinearMap.comp_apply, stepL_chiB, pull, gateOp]
    split_ifs
    · rw [map_smul, map_add, ih, ih, smul_eq_mul]
    · exact ih B

/-- A linear functional of functions of the outcome is determined by its values on the products of signs. -/
theorem linearMap_ext_chiB {L₁ L₂ : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ} (h : ∀ B, L₁ (chiB B) = L₂ (chiB B)) :
    L₁ = L₂ := by
  have h1 : ∀ D₀ D : Finset (Fin n), ∑ B, chiB B D₀ * chiB B D = ∏ x, (sgn D₀ x * sgn D x + 1) := by
    intro D₀ D
    rw [prod_add, powerset_univ]
    refine sum_congr rfl fun B _ => ?_
    rw [prod_const_one, mul_one, prod_mul_distrib, chiB, chiB]
  have key : ∀ g : Finset (Fin n) → ℝ, g = ∑ D₀, (g D₀ * (1 / 2) ^ n) • ∑ B, chiB B D₀ • chiB B := by
    intro g
    funext D
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h1]
    rw [sum_eq_single D]
    · have h2 : ∀ x, sgn D x * sgn D x + 1 = 2 := fun x => by
        rw [sgn_mul_self]
        norm_num
      simp only [h2, prod_const, card_univ, Fintype.card_fin]
      rw [mul_assoc, ← mul_pow]
      norm_num
    · intro D₀ _ hne
      obtain ⟨x, hx⟩ : ∃ x, ¬(x ∈ D₀ ↔ x ∈ D) := by
        by_contra hcon
        exact hne (Finset.ext fun x => by_contra fun h => hcon ⟨x, h⟩)
      have h2 : sgn D₀ x * sgn D x + 1 = 0 := by
        unfold sgn
        by_cases h3 : x ∈ D₀ <;> by_cases h4 : x ∈ D
        · exact absurd (iff_of_true h3 h4) hx
        · rw [ite_eq_left h3, ite_eq_right h4]
          norm_num
        · rw [ite_eq_right h3, ite_eq_left h4]
          norm_num
        · exact absurd (iff_of_false h3 h4) hx
      rw [prod_eq_zero (mem_univ x) h2, mul_zero]
    · exact fun h2 => absurd (mem_univ D) h2
  refine LinearMap.ext fun g => ?_
  rw [key g]
  simp only [map_sum, map_smul, h]

/-! ## The exponential moment -/

/-- The sum of the products of signs with the coefficients `c`. -/
def char (c : Finset (Fin n) → ℝ) : Finset (Fin n) → ℝ := ∑ B, c B • chiB B

/-- The coefficients after pulling a sum of products of signs back through the gate on `e`. -/
def back (a : ℝ) (e : Edge n) (c : Finset (Fin n) → ℝ) : Finset (Fin n) → ℝ :=
  ∑ B, c B • if IsConflict B e then
    a • (Pi.single (B \ {e.1.1, e.1.2}) 1 + Pi.single (B ∪ {e.1.1, e.1.2}) 1) else Pi.single B 1

/-- The sum of the coefficients of the sets that the edge splits. -/
def cross (e : Edge n) (c : Finset (Fin n) → ℝ) : ℝ := ∑ B, c B * if IsConflict B e then 1 else 0

theorem sum_back_mul (a : ℝ) (e : Edge n) (c w : Finset (Fin n) → ℝ) :
    ∑ A, back a e c A * w A = ∑ B, c B *
      if IsConflict B e then a * (w (B \ {e.1.1, e.1.2}) + w (B ∪ {e.1.1, e.1.2})) else w B := by
  have hs : ∀ C : Finset (Fin n), ∑ A, (Pi.single C (1 : ℝ) : Finset (Fin n) → ℝ) A * w A = w C := by
    intro C
    simp [Pi.single_apply]
  simp only [back, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  split_ifs
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_assoc, add_mul, ← mul_sum, sum_add_distrib, hs]
  · exact hs B

theorem back_nonneg {a : ℝ} (ha0 : 0 ≤ a) (e : Edge n) {c : Finset (Fin n) → ℝ} (hc : ∀ B, 0 ≤ c B)
    (A : Finset (Fin n)) : 0 ≤ back a e c A := by
  have hs : ∀ C : Finset (Fin n), 0 ≤ (Pi.single C (1 : ℝ) : Finset (Fin n) → ℝ) A := by
    intro C
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  simp only [back, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_nonneg fun B _ => mul_nonneg (hc B) ?_
  split_ifs
  · exact mul_nonneg ha0 (add_nonneg (hs _) (hs _))
  · exact hs _

theorem stepL_char (a : ℝ) (e : Edge n) (c : Finset (Fin n) → ℝ) : stepL a e (char c) = char (back a e c) := by
  funext D
  have h : char (back a e c) D = ∑ A, back a e c A * chiB A D := by
    simp [char, Finset.sum_apply]
  rw [h, sum_back_mul, char, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun B _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, stepL_chiB]
  split_ifs <;> simp

theorem sum_back (a : ℝ) (e : Edge n) (c : Finset (Fin n) → ℝ) :
    ∑ A, back a e c A = ∑ B, c B - (1 - 2 * a) * cross e c := by
  have h := sum_back_mul a e c fun _ => 1
  simp only [mul_one] at h
  rw [h, cross, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun B _ => ?_
  split_ifs <;> ring

/-- Every site keeps total weight at most `1`. -/
theorem sum_back_site_le {a : ℝ} (ha : a ≤ 1 / 2) (e : Edge n) {c : Finset (Fin n) → ℝ}
    (hc : ∀ B, 0 ≤ c B) (hphi : ∀ z, ∑ B, c B * (if z ∈ B then 1 else 0) ≤ 1) (z : Fin n) :
    ∑ A, back a e c A * (if z ∈ A then 1 else 0) ≤ 1 := by
  rw [sum_back_mul a e c fun A => if z ∈ A then 1 else 0]
  by_cases hz : z = e.1.1 ∨ z = e.1.2
  · have h : ∀ B : Finset (Fin n), (c B * if IsConflict B e then
          a * ((if z ∈ B \ {e.1.1, e.1.2} then 1 else 0) + if z ∈ B ∪ {e.1.1, e.1.2} then 1 else 0)
        else if z ∈ B then 1 else 0) ≤
        (c B * (if e.1.1 ∈ B then 1 else 0) + c B * (if e.1.2 ∈ B then 1 else 0)) / 2 := by
      intro B
      have hz1 : z ∉ B \ {e.1.1, e.1.2} := by rcases hz with rfl | rfl <;> simp
      have hz2 : z ∈ B ∪ {e.1.1, e.1.2} := by rcases hz with rfl | rfl <;> simp
      rw [ite_eq_right hz1, ite_eq_left hz2, zero_add, mul_one, ← mul_add, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hc B)
      unfold IsConflict
      by_cases h1 : e.1.1 ∈ B <;> by_cases h2 : e.1.2 ∈ B <;> rcases hz with rfl | rfl <;>
        simp [h1, h2] <;> linarith
    refine (sum_le_sum fun B _ => h B).trans ?_
    rw [← sum_div, sum_add_distrib]
    linarith [hphi e.1.1, hphi e.1.2]
  · refine le_trans (sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ?_ (hc B)) (hphi z)
    rw [not_or] at hz
    have h1 : z ∈ B \ {e.1.1, e.1.2} ↔ z ∈ B := by simp [hz.1, hz.2]
    have h2 : z ∈ B ∪ {e.1.1, e.1.2} ↔ z ∈ B := by simp [hz.1, hz.2]
    simp only [h1, h2]
    split_ifs <;> linarith

theorem cross_le_two (e : Edge n) {c : Finset (Fin n) → ℝ} (hc : ∀ B, 0 ≤ c B)
    (hphi : ∀ z, ∑ B, c B * (if z ∈ B then 1 else 0) ≤ 1) : cross e c ≤ 2 := by
  have h : ∀ B : Finset (Fin n), (c B * if IsConflict B e then 1 else 0) ≤
      c B * (if e.1.1 ∈ B then 1 else 0) + c B * (if e.1.2 ∈ B then 1 else 0) := by
    intro B
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hc B)
    unfold IsConflict
    by_cases h1 : e.1.1 ∈ B <;> by_cases h2 : e.1.2 ∈ B <;> simp [h1, h2]
  refine (sum_le_sum fun B _ => h B).trans ?_
  rw [sum_add_distrib]
  linarith [hphi e.1.1, hphi e.1.2]

/-- A gate changes a sum of products of signs by at most twice the weight of the sets that it splits. -/
theorem abs_char_symmDiff_sub_le (e : Edge n) {c : Finset (Fin n) → ℝ} (hc : ∀ B, 0 ≤ c B) (D : Finset (Fin n)) :
    |char c (symmDiff D {e.1.1, e.1.2}) - char c D| ≤ 2 * cross e c := by
  simp only [char, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sum_sub_distrib, cross, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun B _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hc B), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hc B)
  rw [chiB_symmDiff B D e.2]
  have hiff : IsConflict B e ↔ ¬(e.1.1 ∈ B ↔ e.1.2 ∈ B) := by
    unfold IsConflict
    tauto
  by_cases h : (e.1.1 ∈ B ↔ e.1.2 ∈ B)
  · rw [ite_eq_left h, ite_eq_right fun h' => hiff.1 h' h]
    simp
  · rw [ite_eq_right h, ite_eq_left (hiff.2 h),
      show -1 * chiB B D - chiB B D = -(2 * chiB B D) by ring, abs_neg, abs_mul, abs_chiB]
    norm_num

/-- Hoeffding's lemma for two values at distance at most `2κ ≤ 4`. -/
theorem two_point_exp_le {p x y κ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2)
    (hd : |y - x| ≤ 2 * κ) (θ : ℝ) :
    (1 - p) * Real.exp (θ * x) + p * Real.exp (θ * y) ≤
      Real.exp (θ ^ 2 * κ) * Real.exp (θ * ((1 - p) * x + p * y)) := by
  have hd2 : (y - x) ^ 2 ≤ 8 * κ := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at h
    have h2 := mul_le_mul_of_nonneg_left hκ2 hκ0
    linarith only [h, h2]
  have h1 := Rqc.bernoulli_mgf_le hp0 hp1 (θ * (y - x))
  have h2 : Real.exp (θ * y) = Real.exp (θ * x) * Real.exp (θ * (y - x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 := mul_le_mul_of_nonneg_left hd2 (sq_nonneg θ)
  calc (1 - p) * Real.exp (θ * x) + p * Real.exp (θ * y)
      = Real.exp (θ * x) * (1 - p + p * Real.exp (θ * (y - x))) := by
        rw [h2]
        ring
    _ ≤ Real.exp (θ * x) * Real.exp (θ * (y - x) * p + (θ * (y - x)) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (θ * x + (θ * (y - x) * p + (θ * (y - x)) ^ 2 / 8)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (θ ^ 2 * κ + θ * ((1 - p) * x + p * y)) := Real.exp_le_exp.2 (by linarith only [h3])
    _ = _ := Real.exp_add _ _

/-- One gate of the chain on the exponential of a sum of products of signs. -/
theorem stepL_exp_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (e : Edge n) {c : Finset (Fin n) → ℝ}
    (hc : ∀ B, 0 ≤ c B) (hphi : ∀ z, ∑ B, c B * (if z ∈ B then 1 else 0) ≤ 1) (θ : ℝ) (D : Finset (Fin n)) :
    stepL a e (fun D => Real.exp (θ * char c D)) D ≤
      Real.exp (θ ^ 2 * cross e c) * Real.exp (θ * stepL a e (char c) D) := by
  have hp := flipP_mem ha0 ha e D
  have hx0 : 0 ≤ cross e c := sum_nonneg fun B _ => mul_nonneg (hc B) (by split_ifs <;> norm_num)
  have h := two_point_exp_le hp.1 hp.2 hx0 (cross_le_two e hc hphi) (abs_char_symmDiff_sub_le e hc D) θ
  rw [stepL_apply, stepL_apply]
  exact h

/-- **The exponential moment of a sum of products of signs**, for every list of gates. -/
theorem evL_exp_char_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2) (θ : ℝ) (r : List (Edge n))
    (c : Finset (Fin n) → ℝ) (hc : ∀ B, 0 ≤ c B) (hphi : ∀ z, ∑ B, c B * (if z ∈ B then 1 else 0) ≤ 1) :
    evL a r (fun D => Real.exp (θ * char c D)) ≤
      Real.exp (θ * evL a r (char c) + θ ^ 2 * ((∑ B, c B - evL a r (char c)) / (1 - 2 * a))) := by
  have hκ : 0 < 1 - 2 * a := by linarith only [ha]
  induction r generalizing c with
  | nil =>
    have h : char c ∅ = ∑ B, c B := by simp [char, Finset.sum_apply, chiB_empty_right]
    change Real.exp (θ * char c ∅) ≤
      Real.exp (θ * char c ∅ + θ ^ 2 * ((∑ B, c B - char c ∅) / (1 - 2 * a)))
    rw [h, sub_self, zero_div, mul_zero, add_zero]
  | cons e r ih =>
    have h1 := ih (back a e c) (back_nonneg ha0 e hc) (sum_back_site_le ha.le e hc hphi)
    rw [← stepL_char, sum_back] at h1
    have hle : stepL a e (fun D => Real.exp (θ * char c D)) ≤
        Real.exp (θ ^ 2 * cross e c) • fun D => Real.exp (θ * stepL a e (char c) D) :=
      fun D => stepL_exp_le ha0 ha.le e hc hphi θ D
    have h2 := evL_mono ha0 ha.le r hle
    rw [map_smul, smul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (θ ^ 2 * cross e c)).le
    simp only [evL, LinearMap.comp_apply]
    refine (h2.trans h3).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    rw [sub_right_comm, sub_div, mul_div_cancel_left₀ _ hκ.ne']
    ring

/-! ## Disjoint sets -/

section Disjoint

variable {ι : Type*} [Fintype ι] {B : ι → Finset (Fin n)}

/-- The mean of a sum of products of signs. -/
theorem evL_sum_chiB (a : ℝ) (r : List (Edge n)) (B : ι → Finset (Fin n)) :
    evL a r (fun D => ∑ i, chiB (B i) D) = ∑ i, pull a r (B i) := by
  have h : (fun D => ∑ i, chiB (B i) D) = ∑ i, chiB (B i) := by
    funext D
    rw [Finset.sum_apply]
  rw [h, map_sum]
  exact sum_congr rfl fun i _ => evL_chiB a r (B i)

/-- A site lies in at most one of the sets. -/
theorem sum_ite_mem_le_one (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (z : Fin n) :
    ∑ i, (if z ∈ B i then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  exact_mod_cast card_le_one.2 fun i hi j hj => by_contra fun hij =>
    Finset.disjoint_left.1 (hB i j hij) (mem_filter.1 hi).2 (mem_filter.1 hj).2

/-- **The exponential moment for disjoint sets**, for every list of gates. -/
theorem evL_exp_sum_le (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2) (θ : ℝ)
    (r : List (Edge n)) :
    evL a r (fun D => Real.exp (θ * ∑ i, chiB (B i) D)) ≤
      Real.exp (θ * evL a r (fun D => ∑ i, chiB (B i) D) +
        θ ^ 2 * ((Fintype.card ι - evL a r (fun D => ∑ i, chiB (B i) D)) / (1 - 2 * a))) := by
  set c : Finset (Fin n) → ℝ := ∑ i, Pi.single (B i) 1 with hc
  have hw : ∀ w : Finset (Fin n) → ℝ, ∑ A, c A * w A = ∑ i, w (B i) := by
    intro w
    simp only [hc, Finset.sum_apply, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by simp [Pi.single_apply]
  have hchar : char c = fun D => ∑ i, chiB (B i) D := by
    funext D
    simp only [char, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hw fun A => chiB A D
  have hc0 : ∀ A, 0 ≤ c A := by
    intro A
    simp only [hc, Finset.sum_apply]
    refine sum_nonneg fun i _ => ?_
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have hphi : ∀ z : Fin n, ∑ A, c A * (if z ∈ A then 1 else 0) ≤ 1 := by
    intro z
    rw [hw fun A => if z ∈ A then 1 else 0]
    exact sum_ite_mem_le_one hB z
  have hsum : ∑ A, c A = Fintype.card ι := by
    have h := hw fun _ => 1
    simpa using h
  have h := evL_exp_char_le ha0 ha θ r c hc0 hphi
  rwa [hchar, hsum] at h

end Disjoint

end StrongKDesign.GateCount

end

import Designs.CutBounds.SignChain
import Designs.Model.TwoQueries.RandomEdgeStatement

/-!
# The swap signs of a fixed list of gates

Input `|0…0⟩` on two copies of the register, then a fixed list of two-site gates, each Haar averaged, then the swap of
the two copies of every site is measured; `D` is the set of sites with sign `−1`. A gate list is written here latest
gate first (`r`). With `a = q/(q²+1)`, one gate maps the means `f B` of the products of signs over the sets `B` by
`gateOp a e`, and the outcome `D` evolves by a Markov chain (`stepL a e`) that flips both signs of the edge or neither.

## Main results

* `sum_siteDeg`: the numbers of gates at the sites add up to twice the number of gates.
* `prod_le_pull`: the mean of the product of signs over `B` is at least `∏_{v ∈ B} g (t_v)`, where `t_v` is the number
  of gates at `v` and `g t = 1/q + (1 − 1/q) (q²+1)^(−t)`.
* `evL_chiB`: the chain reproduces these means.
* `variance_sites_le`: the variance of the sum of the `n` signs is at most `10 n`.
-/

open StrongDesign Finset

noncomputable section

namespace StrongKDesign.GateCount

open StrongKDesign.ScaleChain

variable {n : ℕ}

/-! ## Gates at a site -/

/-- The number of gates of `l` that act on the site `v`. -/
def siteDeg (l : List (Edge n)) (v : Fin n) : ℕ := l.countP fun e => decide (v = e.1.1 ∨ v = e.1.2)

theorem siteDeg_cons (e : Edge n) (l : List (Edge n)) (v : Fin n) :
    siteDeg (e :: l) v = siteDeg l v + if v = e.1.1 ∨ v = e.1.2 then 1 else 0 := by
  simp [siteDeg, List.countP_cons]

theorem siteDeg_reverse (l : List (Edge n)) (v : Fin n) : siteDeg l.reverse v = siteDeg l v := by
  simp [siteDeg]

theorem sum_siteDeg (l : List (Edge n)) : ∑ v, siteDeg l v = 2 * l.length := by
  induction l with
  | nil => simp [siteDeg]
  | cons e l ih =>
    have h : ∑ v : Fin n, (if v = e.1.1 ∨ v = e.1.2 then 1 else 0) = 2 := by
      rw [sum_boole]
      have : (univ.filter fun v => v = e.1.1 ∨ v = e.1.2) = {e.1.1, e.1.2} := by
        ext v
        simp
      rw [this, card_pair e.2]
      rfl
    simp only [siteDeg_cons, sum_add_distrib, ih, h, List.length_cons]
    ring

/-! ## The means -/

/-- One gate on the means of the products of signs: a set that the edge does not split is kept, a split set `B` goes
to `a` times the sum of the values at `B` without the edge and `B` with the edge. -/
def gateOp (a : ℝ) (e : Edge n) (f : Finset (Fin n) → ℝ) (B : Finset (Fin n)) : ℝ :=
  if IsConflict B e then a * (f (B \ {e.1.1, e.1.2}) + f (B ∪ {e.1.1, e.1.2})) else f B

/-- The means after the gates of `r` (latest gate first) on the input `|0…0⟩`. -/
def pull (a : ℝ) : List (Edge n) → Finset (Fin n) → ℝ
  | [] => fun _ => 1
  | e :: r => gateOp a e (pull a r)

/-- The lower bound for the mean sign at a site with `t` gates. -/
def gval (q t : ℕ) : ℝ := 1 / q + (1 - 1 / q) * (((q : ℝ) ^ 2 + 1)⁻¹) ^ t

variable {q : ℕ}

theorem one_div_le_gval (hq : 2 ≤ q) (t : ℕ) : 1 / (q : ℝ) ≤ gval q t := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h : (1 : ℝ) / q ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have : 0 ≤ (1 - 1 / (q : ℝ)) * (((q : ℝ) ^ 2 + 1)⁻¹) ^ t := mul_nonneg (sub_nonneg.2 h) (by positivity)
  unfold gval
  linarith

theorem gval_nonneg (hq : 2 ≤ q) (t : ℕ) : 0 ≤ gval q t :=
  le_trans (by positivity) (one_div_le_gval hq t)

theorem gval_anti (hq : 2 ≤ q) {s t : ℕ} (h : s ≤ t) : gval q t ≤ gval q s := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (1 : ℝ) / q ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h2 : (((q : ℝ) ^ 2 + 1)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [hqr])
  have h3 := pow_le_pow_of_le_one (by positivity) h2 h
  have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h1)
  unfold gval
  linarith

theorem gval_zero : gval q 0 = 1 := by simp [gval]

theorem gval_succ (hq : 2 ≤ q) (t : ℕ) :
    (q : ℝ) / ((q : ℝ) ^ 2 + 1) * (1 + gval q t / q) = gval q (t + 1) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have h1 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  unfold gval
  rw [pow_succ _ t, div_eq_mul_inv (q : ℝ)]
  have hw : ((q : ℝ) ^ 2 + 1)⁻¹ * ((q : ℝ) ^ 2 + 1) = 1 := inv_mul_cancel₀ h1
  generalize ((q : ℝ) ^ 2 + 1)⁻¹ = w at *
  generalize w ^ t = z
  have h2 : (q : ℝ) * w * (1 + (1 / q + (1 - 1 / q) * z) / q) =
      w * ((q : ℝ) ^ 2 + 1) * (1 / q) + (1 - 1 / q) * (z * w) := by
    field_simp
    ring
  rw [h2, hw, one_mul]

/-- The mean of the product of signs over `B` is at least the product of the one-site bounds. -/
theorem prod_le_pull (hq : 2 ≤ q) (r : List (Edge n)) (B : Finset (Fin n)) :
    ∏ v ∈ B, gval q (siteDeg r v) ≤ pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r B := by
  induction r generalizing B with
  | nil => simp [pull, siteDeg, gval_zero]
  | cons e r ih =>
    simp only [pull, gateOp]
    split_ifs with hc
    swap
    · refine le_trans (prod_le_prod₀ (fun v _ => gval_nonneg hq _) fun v _ => gval_anti hq ?_) (ih B)
      rw [siteDeg_cons]
      omega
    have key : ∀ x y : Fin n, x ∈ B → y ∉ B → ({e.1.1, e.1.2} : Finset (Fin n)) = {x, y} →
        (∀ v, (v = e.1.1 ∨ v = e.1.2) ↔ (v = x ∨ v = y)) →
        ∏ v ∈ B, gval q (siteDeg (e :: r) v) ≤ (q : ℝ) / ((q : ℝ) ^ 2 + 1) *
          (pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r (B \ {e.1.1, e.1.2}) +
            pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r (B ∪ {e.1.1, e.1.2})) := by
      intro x y hx hy hpair hmem
      have e1 : B \ {e.1.1, e.1.2} = B.erase x := by
        rw [hpair]
        ext v
        simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
        constructor
        · tauto
        · rintro ⟨h1, h2⟩
          exact ⟨h2, fun h => h.elim h1 fun h => hy (h ▸ h2)⟩
      have e2 : B ∪ {e.1.1, e.1.2} = insert y B := by
        rw [hpair]
        ext v
        simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro (h | h | h)
          exacts [Or.inr h, Or.inr (h ▸ hx), Or.inl h]
        · tauto
      set P := ∏ v ∈ B.erase x, gval q (siteDeg r v) with hP
      have hP0 : 0 ≤ P := prod_nonneg fun v _ => gval_nonneg hq _
      have hL : ∏ v ∈ B, gval q (siteDeg (e :: r) v) = gval q (siteDeg r x + 1) * P := by
        rw [← mul_prod_erase B _ hx, siteDeg_cons, ite_eq_left ((hmem x).2 (Or.inl rfl))]
        congr 1
        refine prod_congr rfl fun v hv => ?_
        have hv' := mem_erase.1 hv
        have hn : ¬(v = e.1.1 ∨ v = e.1.2) := fun h =>
          ((hmem v).1 h).elim hv'.1 fun h => hy (h ▸ hv'.2)
        rw [siteDeg_cons, ite_eq_right hn, add_zero]
      have h1 : P ≤ pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r (B \ {e.1.1, e.1.2}) := by
        rw [e1]
        exact ih _
      have h2 : gval q (siteDeg r x) / q * P ≤
          pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r (B ∪ {e.1.1, e.1.2}) := by
        rw [e2]
        refine le_trans ?_ (ih _)
        rw [prod_insert hy, ← mul_prod_erase B _ hx, ← hP]
        have h3 := mul_le_mul_of_nonneg_right (one_div_le_gval hq (siteDeg r y))
          (mul_nonneg (gval_nonneg hq (siteDeg r x)) hP0)
        refine le_trans (le_of_eq ?_) h3
        ring
      rw [hL, ← gval_succ hq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [add_mul, one_mul]
      exact add_le_add h1 h2
    rcases hc with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact key _ _ hx hy rfl fun _ => Iff.rfl
    · exact key _ _ hy hx (pair_comm _ _) fun _ => or_comm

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

theorem evL_const (a c : ℝ) (r : List (Edge n)) : evL a r (fun _ => c) = c := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    have h : stepL a e (fun _ => c) = fun _ => c := by
      funext D
      rw [stepL_apply]
      ring
    rw [evL, LinearMap.comp_apply, h, ih]

/-- One gate of the chain on a product of signs. -/
theorem stepL_chiB (a : ℝ) (e : Edge n) (B : Finset (Fin n)) :
    stepL a e (chiB B) = if IsConflict B e then
      a • (chiB (B \ {e.1.1, e.1.2}) + chiB (B ∪ {e.1.1, e.1.2})) else chiB B := by
  have key : ∀ x y : Fin n, x ∈ B → y ∉ B → ∀ D : Finset (Fin n),
      chiB (B \ {x, y}) D = sgn D x * chiB B D ∧ chiB (B ∪ {x, y}) D = sgn D y * chiB B D := by
    intro x y hx hy D
    have e1 : B \ {x, y} = B.erase x := by
      ext v
      simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
      constructor
      · tauto
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun h => h.elim h1 fun h => hy (h ▸ h2)⟩
    have e2 : B ∪ {x, y} = insert y B := by
      ext v
      simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · rintro (h | h | h)
        exacts [Or.inr h, Or.inr (h ▸ hx), Or.inl h]
      · tauto
    rw [e1, e2]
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

/-! ## The variance -/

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

/-- The variance added by one gate. -/
theorem stepL_sq_sub_le (a : ℝ) (e : Edge n) {c : Finset (Fin n) → ℝ}
    (hc : ∀ B, 0 ≤ c B) (hphi : ∀ z, ∑ B, c B * (if z ∈ B then 1 else 0) ≤ 1) (D : Finset (Fin n)) :
    stepL a e (char c ^ 2) D - stepL a e (char c) D ^ 2 ≤ 2 * cross e c := by
  have hx0 : 0 ≤ cross e c := sum_nonneg fun B _ => mul_nonneg (hc B) (by split_ifs <;> norm_num)
  have hx2 := cross_le_two e hc hphi
  set d := char c (symmDiff D {e.1.1, e.1.2}) - char c D with hd
  have hd1 : |d| ≤ 2 * cross e c := by
    simp only [hd, char, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sum_sub_distrib, cross, mul_sum]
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
  have hd2 : d ^ 2 ≤ (2 * cross e c) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
  have h : stepL a e (char c ^ 2) D - stepL a e (char c) D ^ 2 = flipP a e D * (1 - flipP a e D) * d ^ 2 := by
    simp only [stepL_apply, Pi.pow_apply, hd]
    ring
  have hp : flipP a e D * (1 - flipP a e D) ≤ 1 / 4 := by
    nlinarith only [sq_nonneg (flipP a e D - 1 / 2)]
  have h1 := mul_le_mul_of_nonneg_right hp (sq_nonneg d)
  have h2 := mul_le_mul_of_nonneg_left hx2 hx0
  rw [h]
  nlinarith only [h1, h2, hd2]

theorem variance_char_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2) (r : List (Edge n))
    (c : Finset (Fin n) → ℝ) (hc : ∀ B, 0 ≤ c B) (hphi : ∀ z, ∑ B, c B * (if z ∈ B then 1 else 0) ≤ 1) :
    evL a r (char c ^ 2) - evL a r (char c) ^ 2 ≤ 2 / (1 - 2 * a) * ∑ B, c B := by
  have hκ : 0 < 1 - 2 * a := by linarith
  induction r generalizing c with
  | nil =>
    have h : evL a [] (char c ^ 2) = evL a [] (char c) ^ 2 := rfl
    rw [h, sub_self]
    exact mul_nonneg (div_nonneg (by norm_num) hκ.le) (sum_nonneg fun B _ => hc B)
  | cons e r ih =>
    have h1 := ih (back a e c) (back_nonneg ha0 e hc) (sum_back_site_le ha.le e hc hphi)
    rw [← stepL_char, sum_back] at h1
    have h2 : evL a r (stepL a e (char c ^ 2) - stepL a e (char c) ^ 2) ≤ 2 * cross e c := by
      refine (evL_mono ha0 ha.le r (b := fun _ => 2 * cross e c) fun D => ?_).trans
        (evL_const a _ r).le
      exact stepL_sq_sub_le a e hc hphi D
    rw [map_sub] at h2
    have h3 : 2 / (1 - 2 * a) * (∑ B, c B - (1 - 2 * a) * cross e c) =
        2 / (1 - 2 * a) * ∑ B, c B - 2 * cross e c := by
      field_simp
    simp only [evL, LinearMap.comp_apply]
    linarith

/-! ## The sum of the `n` signs -/

/-- The sum of the signs of the `n` sites. -/
def siteSum (D : Finset (Fin n)) : ℝ := ∑ i, chiB {i} D

/-- The variance of the sum of the signs is at most `10 n`, for every list of gates. -/
theorem variance_sites_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2 / 5) (r : List (Edge n)) :
    evL a r (siteSum ^ 2) - evL a r siteSum ^ 2 ≤ 10 * n := by
  set c : Finset (Fin n) → ℝ := ∑ i : Fin n, Pi.single {i} 1 with hc
  have hw : ∀ w : Finset (Fin n) → ℝ, ∑ B, c B * w B = ∑ i, w {i} := by
    intro w
    simp only [hc, Finset.sum_apply, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by simp [Pi.single_apply]
  have hchar : char c = siteSum := by
    funext D
    simp only [char, siteSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hw fun B => chiB B D
  have hc0 : ∀ B, 0 ≤ c B := by
    intro B
    simp only [hc, Finset.sum_apply]
    refine sum_nonneg fun i _ => ?_
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have hphi : ∀ z : Fin n, ∑ B, c B * (if z ∈ B then 1 else 0) ≤ 1 := by
    intro z
    rw [hw fun B => if z ∈ B then 1 else 0]
    simp
  have hsum : ∑ B, c B = n := by
    have h := hw fun _ => 1
    simpa using h
  have h := variance_char_le ha0 (by linarith) r c hc0 hphi
  rw [hchar, hsum] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [div_le_iff₀ (by linarith)]
  linarith

end StrongKDesign.GateCount

end

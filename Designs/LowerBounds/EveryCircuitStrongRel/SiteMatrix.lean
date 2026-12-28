import Designs.TwoCopies.ConflictCounts.BlockCriterionStatement
import Designs.TwoCopies.Criteria.ScheduleAverages
import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement

/-!
# The matrix of one gate on the sites

For a gate on the sites `e = {a, b}` and a number `r` let `siteGate r e` be the `n × n` matrix that is the identity off
`e` and has the four entries `r` on `e`. For `r = 1/(q² + 1)` the entry `(x, y)` is the probability that a one-site
Pauli operator on `x` becomes a one-site Pauli operator on `y`. This file bounds from below the sum of all entries of a
product of such matrices.

## Definitions

* `siteGate r e`; `siteProd r S`: the product over a list of gates, in the order of `suppKernel` (the first gate is the
  last factor).
* `avgGate r w = ∑_e w_e siteGate r e`: the average for a gate on a random pair with weights `w`.

## Main results

* `card_mul_pow_le`: `N (⟨1, A 1⟩/N)^T ≤ ⟨1, A^T 1⟩` for a symmetric positive semidefinite `N × N` matrix `A` with
  `⟨1, A 1⟩ > 0`. The moments `m_t = ⟨1, A^t 1⟩` satisfy `m_(t+1)² ≤ m_t m_(t+2)` (Cauchy–Schwarz), so the ratios
  `m_(t+1)/m_t` do not decrease.
* **`le_sum_pow_avgGate`**: `n (1 - 2 (1 - 2r)/n)^T ≤ ∑_(x,y) (avgGate r w ^ T)_(x,y)` for all probabilities `w` of the
  pairs.
* **`mean_siteProd_randomEdges`**: the mean of `siteProd r S` over `T` independent random edges is `avgGate r w ^ T`.
* **`le_sum_siteProd`**: `n (2r)^(2L/n) ≤ ∑_(x,y) (siteProd r S)_(x,y)` for every list `S` of `L` gates (inequality of
  the arithmetic and geometric means), and `le_mean_sum_siteProd` for a random schedule, with the mean number of gates
  (Jensen's inequality).
-/

open Matrix

noncomputable section

namespace StrongKDesign.SiteMatrix

open StrongDesign

/-! ## Powers of a symmetric positive semidefinite matrix -/

section Form

variable {ι : Type*} [Fintype ι]

theorem mulVec_dotProduct_of_symm {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (x y : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  have h : x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [h, hs]

/-- The Cauchy–Schwarz inequality for a symmetric positive semidefinite form. -/
theorem form_sq_le {B : Matrix ι ι ℝ} (hs : Bᵀ = B) (hp : ∀ z : ι → ℝ, 0 ≤ z ⬝ᵥ (B *ᵥ z)) {x y : ι → ℝ}
    (hx : 0 < x ⬝ᵥ (B *ᵥ x)) :
    (x ⬝ᵥ (B *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (B *ᵥ x)) * (y ⬝ᵥ (B *ᵥ y)) := by
  have hyx : y ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (B *ᵥ y) :=
    (dotProduct_comm y (B *ᵥ x)).trans (mulVec_dotProduct_of_symm hs x y)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, x ⬝ᵥ (B *ᵥ x) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, x ⬝ᵥ (B *ᵥ y) = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, y ⬝ᵥ (B *ᵥ y) = c := ⟨_, rfl⟩
  have h := hp (a • y - b • x)
  have e : (a • y - b • x) ⬝ᵥ (B *ᵥ (a • y - b • x)) = a * (a * c - b ^ 2) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hyx, ha, hb, hc]
    ring
  rw [e] at h
  rw [ha] at hx
  have h2 : 0 ≤ a * c - b ^ 2 := (mul_nonneg_iff_of_pos_left hx).1 h
  rw [ha, hb, hc]
  linarith only [h2]

/-- The sum of all entries as a value of the form. -/
theorem form_one (M : Matrix ι ι ℝ) :
    (fun _ : ι => (1 : ℝ)) ⬝ᵥ (M *ᵥ fun _ : ι => (1 : ℝ)) = ∑ i, ∑ j, M i j := by
  change ∑ i, (1 : ℝ) * ∑ j, M i j * 1 = _
  simp only [one_mul, mul_one]

variable [DecidableEq ι]

theorem pow_add_two_eq (A : Matrix ι ι ℝ) (t : ℕ) : A ^ (t + 2) = A * A ^ t * A :=
  calc A ^ (t + 2) = A ^ (t + 1) * A := pow_succ A (t + 1)
    _ = A * A ^ t * A := by rw [pow_succ' A t]

/-- `⟨v, A^(t+2) v⟩ = ⟨A v, A^t (A v)⟩`. -/
theorem form_pow_add_two {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (t : ℕ) (v : ι → ℝ) :
    v ⬝ᵥ (A ^ (t + 2) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A ^ t *ᵥ (A *ᵥ v)) := by
  have h : A ^ (t + 2) *ᵥ v = A *ᵥ (A ^ t *ᵥ (A *ᵥ v)) := by
    rw [pow_add_two_eq, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [h]
  exact (mulVec_dotProduct_of_symm hs v (A ^ t *ᵥ (A *ᵥ v))).symm

theorem form_pow_nonneg {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (hp : ∀ z : ι → ℝ, 0 ≤ z ⬝ᵥ (A *ᵥ z)) :
    ∀ (t : ℕ) (v : ι → ℝ), 0 ≤ v ⬝ᵥ (A ^ t *ᵥ v)
  | 0, v => by
    rw [pow_zero, Matrix.one_mulVec]
    change 0 ≤ ∑ i, v i * v i
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  | 1, v => by
    rw [pow_one]
    exact hp v
  | t + 2, v => by
    rw [form_pow_add_two hs]
    exact form_pow_nonneg hs hp t (A *ᵥ v)

/-- **The moments are log-convex.** -/
theorem sum_pow_sq_le {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (hp : ∀ z : ι → ℝ, 0 ≤ z ⬝ᵥ (A *ᵥ z)) (t : ℕ)
    (h0 : 0 < ∑ i, ∑ j, (A ^ t) i j) :
    (∑ i, ∑ j, (A ^ (t + 1)) i j) ^ 2 ≤ (∑ i, ∑ j, (A ^ t) i j) * ∑ i, ∑ j, (A ^ (t + 2)) i j := by
  obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, ∀ M : Matrix ι ι ℝ, ∑ i, ∑ j, M i j = v ⬝ᵥ (M *ᵥ v) :=
    ⟨fun _ => 1, fun M => (form_one M).symm⟩
  have hst : (A ^ t)ᵀ = A ^ t := by rw [Matrix.transpose_pow, hs]
  have h1 : v ⬝ᵥ (A ^ (t + 1) *ᵥ v) = v ⬝ᵥ (A ^ t *ᵥ (A *ᵥ v)) := by
    rw [mulVec_mulVec, ← pow_succ]
  rw [hv (A ^ t)] at h0
  rw [hv (A ^ (t + 1)), hv (A ^ t), hv (A ^ (t + 2)), h1, form_pow_add_two hs]
  exact form_sq_le hst (form_pow_nonneg hs hp t) h0

end Form

/-- A positive sequence with `m_(t+1)² ≤ m_t m_(t+2)` is at least `m_0 (m_1/m_0)^t`. -/
theorem mul_div_pow_le {m : ℕ → ℝ} (h0 : 0 < m 0) (h1 : 0 < m 1)
    (hc : ∀ t, 0 < m t → m (t + 1) ^ 2 ≤ m t * m (t + 2)) (T : ℕ) : m 0 * (m 1 / m 0) ^ T ≤ m T := by
  have key : ∀ t, 0 < m t ∧ m 1 * m t ≤ m 0 * m (t + 1) := by
    intro t
    induction t with
    | zero => exact ⟨h0, le_of_eq (mul_comm (m 1) (m 0))⟩
    | succ t ih =>
      obtain ⟨hp, hs⟩ := ih
      have hp' : 0 < m (t + 1) := (mul_pos_iff_of_pos_left h0).1 (lt_of_lt_of_le (mul_pos h1 hp) hs)
      have h : m t * (m 1 * m (t + 1)) ≤ m t * (m 0 * m (t + 2)) :=
        calc m t * (m 1 * m (t + 1)) = m 1 * m t * m (t + 1) := by ring
          _ ≤ m 0 * m (t + 1) * m (t + 1) := mul_le_mul_of_nonneg_right hs hp'.le
          _ = m 0 * m (t + 1) ^ 2 := by ring
          _ ≤ m 0 * (m t * m (t + 2)) := mul_le_mul_of_nonneg_left (hc t hp) h0.le
          _ = m t * (m 0 * m (t + 2)) := by ring
      exact ⟨hp', le_of_mul_le_mul_left h hp⟩
  have hr : 0 ≤ m 1 / m 0 := (div_pos h1 h0).le
  induction T with
  | zero => exact le_of_eq (by rw [pow_zero, mul_one])
  | succ t ih =>
    have h2 : m t * (m 1 / m 0) ≤ m (t + 1) := by
      rw [← mul_div_assoc, div_le_iff₀ h0, mul_comm (m t) (m 1), mul_comm (m (t + 1)) (m 0)]
      exact (key t).2
    calc m 0 * (m 1 / m 0) ^ (t + 1) = m 0 * (m 1 / m 0) ^ t * (m 1 / m 0) := by rw [pow_succ, mul_assoc]
      _ ≤ m t * (m 1 / m 0) := mul_le_mul_of_nonneg_right ih hr
      _ ≤ m (t + 1) := h2

/-- **The sum of the entries of a power** of a symmetric positive semidefinite matrix. -/
theorem card_mul_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hs : Aᵀ = A)
    (hp : ∀ z : ι → ℝ, 0 ≤ z ⬝ᵥ (A *ᵥ z)) (h1 : 0 < ∑ i, ∑ j, A i j) (T : ℕ) :
    (Fintype.card ι : ℝ) * ((∑ i, ∑ j, A i j) / Fintype.card ι) ^ T ≤ ∑ i, ∑ j, (A ^ T) i j := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ, ∀ t, m t = ∑ i, ∑ j, (A ^ t) i j :=
    ⟨fun t => ∑ i, ∑ j, (A ^ t) i j, fun _ => rfl⟩
  have hone : ∀ i : ι, ∑ j, (1 : Matrix ι ι ℝ) i j = 1 := by
    intro i
    simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have m0 : m 0 = Fintype.card ι := by
    rw [hm, pow_zero]
    simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have m1 : m 1 = ∑ i, ∑ j, A i j := by rw [hm, pow_one]
  have hp0 : 0 < m 0 := by
    rw [m0]
    exact Nat.cast_pos.2 Fintype.card_pos
  have hp1 : 0 < m 1 := by
    rw [m1]
    exact h1
  have h := mul_div_pow_le hp0 hp1 (fun t ht => by
    rw [hm (t + 1), hm t, hm (t + 2)]
    exact sum_pow_sq_le hs hp t (ht.trans_eq (hm t))) T
  rw [m0, m1, hm T] at h
  exact h

/-! ## The matrix of one gate -/

variable {n : ℕ}

/-- The identity off the two sites of `e`, and the four entries `r` on them. -/
def siteGate (r : ℝ) (e : Edge n) : Matrix (Fin n) (Fin n) ℝ := fun x y =>
  if x = e.1.1 ∨ x = e.1.2 then (if y = e.1.1 ∨ y = e.1.2 then r else 0) else if x = y then 1 else 0

theorem siteGate_of_mem_of_mem (r : ℝ) {e : Edge n} {x y : Fin n} (hx : x = e.1.1 ∨ x = e.1.2)
    (hy : y = e.1.1 ∨ y = e.1.2) : siteGate r e x y = r := by
  unfold siteGate
  exact (ite_eq_left hx).trans (ite_eq_left hy)

theorem siteGate_of_mem_of_not_mem (r : ℝ) {e : Edge n} {x y : Fin n} (hx : x = e.1.1 ∨ x = e.1.2)
    (hy : ¬(y = e.1.1 ∨ y = e.1.2)) : siteGate r e x y = 0 := by
  unfold siteGate
  exact (ite_eq_left hx).trans (ite_eq_right hy)

theorem siteGate_of_not_mem (r : ℝ) {e : Edge n} {x : Fin n} (hx : ¬(x = e.1.1 ∨ x = e.1.2)) (y : Fin n) :
    siteGate r e x y = if x = y then 1 else 0 := by
  unfold siteGate
  exact ite_eq_right hx

theorem siteGate_nonneg {r : ℝ} (hr : 0 ≤ r) (e : Edge n) (x y : Fin n) : 0 ≤ siteGate r e x y := by
  unfold siteGate
  split_ifs
  exacts [hr, le_rfl, zero_le_one, le_rfl]

theorem siteGate_comm (r : ℝ) (e : Edge n) (x y : Fin n) : siteGate r e y x = siteGate r e x y := by
  by_cases hx : x = e.1.1 ∨ x = e.1.2
  · by_cases hy : y = e.1.1 ∨ y = e.1.2
    · rw [siteGate_of_mem_of_mem r hy hx, siteGate_of_mem_of_mem r hx hy]
    · have hyx : ¬(y = x) := fun h => hy (by rw [h]; exact hx)
      rw [siteGate_of_not_mem r hy, siteGate_of_mem_of_not_mem r hx hy, ite_eq_right hyx]
  · by_cases hy : y = e.1.1 ∨ y = e.1.2
    · have hxy : ¬(x = y) := fun h => hx (by rw [h]; exact hy)
      rw [siteGate_of_mem_of_not_mem r hy hx, siteGate_of_not_mem r hx, ite_eq_right hxy]
    · rw [siteGate_of_not_mem r hy, siteGate_of_not_mem r hx]
      by_cases h : x = y
      · have h' : y = x := h.symm
        rw [ite_eq_left h, ite_eq_left h']
      · have h' : ¬(y = x) := fun h'' => h h''.symm
        rw [ite_eq_right h, ite_eq_right h']

/-- A sum with only the two terms of the sites of `e`. -/
theorem sum_eq_pair (e : Edge n) {F : Fin n → ℝ} (h : ∀ x, ¬(x = e.1.1 ∨ x = e.1.2) → F x = 0) :
    ∑ x, F x = F e.1.1 + F e.1.2 :=
  Fintype.sum_eq_add e.1.1 e.1.2 e.2 fun x hx => h x (not_or.2 hx)

theorem siteGate_mulVec_of_mem (r : ℝ) {e : Edge n} (g : Fin n → ℝ) {x : Fin n} (hx : x = e.1.1 ∨ x = e.1.2) :
    (siteGate r e *ᵥ g) x = r * (g e.1.1 + g e.1.2) := by
  calc (siteGate r e *ᵥ g) x = ∑ y, siteGate r e x y * g y := rfl
    _ = siteGate r e x e.1.1 * g e.1.1 + siteGate r e x e.1.2 * g e.1.2 :=
        sum_eq_pair e (F := fun y => siteGate r e x y * g y) fun y hy => by
          change siteGate r e x y * g y = 0
          rw [siteGate_of_mem_of_not_mem r hx hy, zero_mul]
    _ = r * (g e.1.1 + g e.1.2) := by
        rw [siteGate_of_mem_of_mem r hx (Or.inl rfl), siteGate_of_mem_of_mem r hx (Or.inr rfl), mul_add]

theorem siteGate_mulVec_of_not_mem (r : ℝ) {e : Edge n} (g : Fin n → ℝ) {x : Fin n}
    (hx : ¬(x = e.1.1 ∨ x = e.1.2)) : (siteGate r e *ᵥ g) x = g x := by
  calc (siteGate r e *ᵥ g) x = ∑ y, siteGate r e x y * g y := rfl
    _ = ∑ y, (if x = y then g y else 0) := Finset.sum_congr rfl fun y _ => by
        rw [siteGate_of_not_mem r hx]
        split_ifs
        exacts [one_mul _, zero_mul _]
    _ = g x := by simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- A gate keeps positive functions positive. -/
theorem siteGate_mulVec_pos {r : ℝ} (hr : 0 < r) (e : Edge n) {g : Fin n → ℝ} (hg : ∀ x, 0 < g x) (x : Fin n) :
    0 < (siteGate r e *ᵥ g) x := by
  by_cases hx : x = e.1.1 ∨ x = e.1.2
  · rw [siteGate_mulVec_of_mem r g hx]
    exact mul_pos hr (add_pos (hg _) (hg _))
  · rw [siteGate_mulVec_of_not_mem r g hx]
    exact hg x

/-- `siteGate r e` is positive semidefinite. -/
theorem siteGate_form_nonneg {r : ℝ} (hr : 0 ≤ r) (e : Edge n) (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ (siteGate r e *ᵥ v) := by
  have ha : e.1.1 = e.1.1 ∨ e.1.1 = e.1.2 := Or.inl rfl
  have hb : e.1.2 = e.1.1 ∨ e.1.2 = e.1.2 := Or.inr rfl
  have h : ∑ i, (v i * (siteGate r e *ᵥ v) i - if i = e.1.1 ∨ i = e.1.2 then 0 else v i * v i) =
      r * (v e.1.1 + v e.1.2) ^ 2 := by
    refine (sum_eq_pair e fun i hi => ?_).trans ?_
    · rw [ite_eq_right hi, siteGate_mulVec_of_not_mem r v hi, sub_self]
    · rw [ite_eq_left ha, ite_eq_left hb, siteGate_mulVec_of_mem r v ha, siteGate_mulVec_of_mem r v hb]
      ring
  rw [Finset.sum_sub_distrib] at h
  have h2 : 0 ≤ ∑ i, (if i = e.1.1 ∨ i = e.1.2 then (0 : ℝ) else v i * v i) :=
    Finset.sum_nonneg fun i _ => by
      split_ifs
      exacts [le_rfl, mul_self_nonneg _]
  have h3 : 0 ≤ r * (v e.1.1 + v e.1.2) ^ 2 := mul_nonneg hr (sq_nonneg _)
  change 0 ≤ ∑ i, v i * (siteGate r e *ᵥ v) i
  linarith only [h, h2, h3]

theorem sum_siteGate (r : ℝ) (e : Edge n) : ∑ x, ∑ y, siteGate r e x y = (n : ℝ) - 2 + 4 * r := by
  have ha : e.1.1 = e.1.1 ∨ e.1.1 = e.1.2 := Or.inl rfl
  have hb : e.1.2 = e.1.1 ∨ e.1.2 = e.1.2 := Or.inr rfl
  obtain ⟨g, hg⟩ : ∃ g : Fin n → ℝ, ∀ x, g x = 1 := ⟨fun _ => 1, fun _ => rfl⟩
  have h1 : ∀ x, ∑ y, siteGate r e x y = (siteGate r e *ᵥ g) x := by
    intro x
    change _ = ∑ y, siteGate r e x y * g y
    simp only [hg, mul_one]
  have h2 : ∑ x, ((siteGate r e *ᵥ g) x - 1) = (2 * r - 1) + (2 * r - 1) := by
    refine (sum_eq_pair e fun x hx => ?_).trans ?_
    · rw [siteGate_mulVec_of_not_mem r g hx, hg, sub_self]
    · rw [siteGate_mulVec_of_mem r g ha, siteGate_mulVec_of_mem r g hb, hg, hg]
      ring
  have h3 : ∑ _x : Fin n, (1 : ℝ) = n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Finset.sum_sub_distrib, h3] at h2
  simp only [h1]
  linarith only [h2]

/-! ## The average over a random edge -/

/-- `∑_e w_e siteGate r e`. -/
def avgGate (r : ℝ) (w : Edge n → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun x y => ∑ e, w e * siteGate r e x y

theorem avgGate_transpose (r : ℝ) (w : Edge n → ℝ) : (avgGate r w)ᵀ = avgGate r w := by
  ext x y
  change ∑ e, w e * siteGate r e y x = ∑ e, w e * siteGate r e x y
  exact Finset.sum_congr rfl fun e _ => by rw [siteGate_comm r e x y]

theorem avgGate_form_nonneg {r : ℝ} (hr : 0 ≤ r) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ (avgGate r w *ᵥ v) := by
  have h : ∑ i, v i * ∑ j, (∑ e, w e * siteGate r e i j) * v j =
      ∑ e, w e * ∑ i, v i * ∑ j, siteGate r e i j * v j := by
    calc ∑ i, v i * ∑ j, (∑ e, w e * siteGate r e i j) * v j
        = ∑ i, ∑ j, ∑ e, w e * (v i * (siteGate r e i j * v j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ i, ∑ e, ∑ j, w e * (v i * (siteGate r e i j * v j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ e, ∑ i, ∑ j, w e * (v i * (siteGate r e i j * v j)) := Finset.sum_comm
      _ = ∑ e, w e * ∑ i, v i * ∑ j, siteGate r e i j * v j := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  change 0 ≤ ∑ i, v i * ∑ j, (∑ e, w e * siteGate r e i j) * v j
  rw [h]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (h0 e) (siteGate_form_nonneg hr e v)

theorem sum_avgGate (r : ℝ) (w : Edge n → ℝ) (h1 : ∑ e, w e = 1) :
    ∑ x, ∑ y, avgGate r w x y = (n : ℝ) - 2 + 4 * r := by
  calc ∑ x, ∑ y, avgGate r w x y = ∑ x, ∑ y, ∑ e, w e * siteGate r e x y := rfl
    _ = ∑ x, ∑ e, ∑ y, w e * siteGate r e x y := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ e, ∑ x, ∑ y, w e * siteGate r e x y := Finset.sum_comm
    _ = ∑ e, w e * ((n : ℝ) - 2 + 4 * r) := Finset.sum_congr rfl fun e _ => by
        rw [← sum_siteGate r e, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = (n : ℝ) - 2 + 4 * r := by rw [← Finset.sum_mul, h1, one_mul]

/-- **Random edges**: the sum of the entries of the `T`-th power, for all probabilities `w` of the pairs. -/
theorem le_sum_pow_avgGate {r : ℝ} (hr : 0 < r) (hn : 2 ≤ n) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (T : ℕ) :
    (n : ℝ) * (1 - 2 * (1 - 2 * r) / n) ^ T ≤ ∑ x, ∑ y, (avgGate r w ^ T) x y := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := (lt_of_lt_of_le two_pos hn').ne'
  have hpos : 0 < ∑ x, ∑ y, avgGate r w x y := by
    rw [sum_avgGate r w h1]
    linarith only [hn', hr]
  have h := card_mul_pow_le (avgGate_transpose r w) (avgGate_form_nonneg hr.le h0) hpos T
  have e : ((n : ℝ) - 2 + 4 * r) / n = 1 - 2 * (1 - 2 * r) / n := by
    rw [div_eq_iff hn0, sub_mul, div_mul_cancel₀ _ hn0]
    ring
  rw [sum_avgGate r w h1, Fintype.card_fin, e] at h
  exact h

/-! ## Products over a list of gates -/

/-- The product of the matrices `siteGate r e` over the gates of a list; the first gate is the last factor. -/
def siteProd (r : ℝ) : List (Edge n) → Matrix (Fin n) (Fin n) ℝ
  | [] => 1
  | e :: S => siteProd r S * siteGate r e

theorem siteProd_nil (r : ℝ) : siteProd r ([] : List (Edge n)) = 1 := rfl

theorem siteProd_cons (r : ℝ) (e : Edge n) (S : List (Edge n)) : siteProd r (e :: S) = siteProd r S * siteGate r e :=
  rfl

theorem siteProd_nonneg {r : ℝ} (hr : 0 ≤ r) (S : List (Edge n)) (x y : Fin n) : 0 ≤ siteProd r S x y := by
  induction S generalizing y with
  | nil =>
    rw [siteProd_nil, Matrix.one_apply]
    split_ifs
    exacts [zero_le_one, le_rfl]
  | cons e S ih =>
    rw [siteProd_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih z) (siteGate_nonneg hr e z y)

/-- **The mean over independent random edges** is a power of the average matrix. -/
theorem mean_siteProd_randomEdges (r : ℝ) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ)
    (x y : Fin n) : (randomEdges w h0 h1 T).mean (fun S => siteProd r S x y) = (avgGate r w ^ T) x y := by
  induction T generalizing y with
  | zero =>
    calc (randomEdges w h0 h1 0).mean (fun S => siteProd r S x y) = siteProd r ([] : List (Edge n)) x y :=
          RandomSchedule.mean_concat_nil fun S => siteProd r S x y
      _ = (avgGate r w ^ 0) x y := by rw [siteProd_nil, pow_zero]
  | succ T ih =>
    have hstep : ∀ e : Edge n, (randomEdges w h0 h1 T).mean (fun S => siteProd r (e :: S) x y) =
        ∑ z, (avgGate r w ^ T) x z * siteGate r e z y := by
      intro e
      calc (randomEdges w h0 h1 T).mean (fun S => siteProd r (e :: S) x y)
          = (randomEdges w h0 h1 T).mean (fun S => ∑ z, siteGate r e z y * siteProd r S x z) := by
            refine congrArg (randomEdges w h0 h1 T).mean (funext fun S => ?_)
            rw [siteProd_cons, Matrix.mul_apply]
            exact Finset.sum_congr rfl fun z _ => mul_comm _ _
        _ = ∑ z, (randomEdges w h0 h1 T).mean (fun S => siteGate r e z y * siteProd r S x z) :=
            RandomSchedule.mean_sum (randomEdges w h0 h1 T) Finset.univ fun z S => siteGate r e z y * siteProd r S x z
        _ = ∑ z, (avgGate r w ^ T) x z * siteGate r e z y := Finset.sum_congr rfl fun z _ => by
            rw [RandomSchedule.mean_const_mul, ih z, mul_comm]
    calc (randomEdges w h0 h1 (T + 1)).mean (fun S => siteProd r S x y)
        = (edgeBlock w h0 h1).mean fun S => (RandomSchedule.concat (List.replicate T (edgeBlock w h0 h1))).mean
            fun S' => siteProd r (S ++ S') x y :=
          RandomSchedule.mean_concat_cons (edgeBlock w h0 h1) (List.replicate T (edgeBlock w h0 h1))
            fun S => siteProd r S x y
      _ = ∑ e, w e * (randomEdges w h0 h1 T).mean (fun S => siteProd r (e :: S) x y) := rfl
      _ = ∑ e, w e * ∑ z, (avgGate r w ^ T) x z * siteGate r e z y :=
          Finset.sum_congr rfl fun e _ => by rw [hstep e]
      _ = ∑ e, ∑ z, (avgGate r w ^ T) x z * (w e * siteGate r e z y) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _
      _ = ∑ z, ∑ e, (avgGate r w ^ T) x z * (w e * siteGate r e z y) := Finset.sum_comm
      _ = ∑ z, (avgGate r w ^ T) x z * avgGate r w z y :=
          Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ = (avgGate r w ^ (T + 1)) x y := by rw [pow_succ, Matrix.mul_apply]

theorem mean_sum_siteProd_randomEdges (r : ℝ) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) :
    (randomEdges w h0 h1 T).mean (fun S => ∑ x, ∑ y, siteProd r S x y) = ∑ x, ∑ y, (avgGate r w ^ T) x y := by
  calc (randomEdges w h0 h1 T).mean (fun S => ∑ x, ∑ y, siteProd r S x y)
      = ∑ x, (randomEdges w h0 h1 T).mean (fun S => ∑ y, siteProd r S x y) :=
        RandomSchedule.mean_sum (randomEdges w h0 h1 T) Finset.univ fun x S => ∑ y, siteProd r S x y
    _ = ∑ x, ∑ y, (randomEdges w h0 h1 T).mean (fun S => siteProd r S x y) :=
        Finset.sum_congr rfl fun x _ =>
          RandomSchedule.mean_sum (randomEdges w h0 h1 T) Finset.univ fun y S => siteProd r S x y
    _ = ∑ x, ∑ y, (avgGate r w ^ T) x y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mean_siteProd_randomEdges r w h0 h1 T x y

/-! ## Every list of gates: the inequality of the means -/

/-- One gate lowers the sum of the logarithms by at most `2 log (1/(2r))`. -/
theorem sum_log_siteGate {r : ℝ} (hr : 0 < r) (e : Edge n) {g : Fin n → ℝ} (hg : ∀ x, 0 < g x) :
    ∑ x, Real.log (g x) + 2 * Real.log (2 * r) ≤ ∑ x, Real.log ((siteGate r e *ᵥ g) x) := by
  have ha : e.1.1 = e.1.1 ∨ e.1.1 = e.1.2 := Or.inl rfl
  have hb : e.1.2 = e.1.1 ∨ e.1.2 = e.1.2 := Or.inr rfl
  have h : ∑ x, (Real.log ((siteGate r e *ᵥ g) x) - Real.log (g x)) =
      (Real.log (r * (g e.1.1 + g e.1.2)) - Real.log (g e.1.1)) +
        (Real.log (r * (g e.1.1 + g e.1.2)) - Real.log (g e.1.2)) := by
    refine (sum_eq_pair e fun x hx => ?_).trans ?_
    · rw [siteGate_mulVec_of_not_mem r g hx, sub_self]
    · rw [siteGate_mulVec_of_mem r g ha, siteGate_mulVec_of_mem r g hb]
  rw [Finset.sum_sub_distrib] at h
  have hga := hg e.1.1
  have hgb := hg e.1.2
  generalize g e.1.1 = a at h hga
  generalize g e.1.2 = b at h hgb
  have h2r : 0 < (2 * r) ^ 2 := pow_pos (mul_pos two_pos hr) 2
  have h2 : 2 * Real.log (2 * r) + Real.log a + Real.log b ≤ 2 * Real.log (r * (a + b)) := by
    have e1 : 2 * Real.log (2 * r) + Real.log a + Real.log b = Real.log ((2 * r) ^ 2 * a * b) := by
      rw [Real.log_mul (mul_pos h2r hga).ne' hgb.ne', Real.log_mul h2r.ne' hga.ne', Real.log_pow, Nat.cast_ofNat]
    have e2 : 2 * Real.log (r * (a + b)) = Real.log ((r * (a + b)) ^ 2) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    rw [e1, e2]
    refine Real.log_le_log (mul_pos (mul_pos h2r hga) hgb) ?_
    have h3 : 0 ≤ r ^ 2 * (a - b) ^ 2 := mul_nonneg (sq_nonneg r) (sq_nonneg (a - b))
    have h4 : (r * (a + b)) ^ 2 = (2 * r) ^ 2 * a * b + r ^ 2 * (a - b) ^ 2 := by ring
    rw [h4]
    exact le_add_of_nonneg_right h3
  linarith only [h, h2]

theorem sum_log_siteProd {r : ℝ} (hr : 0 < r) (S : List (Edge n)) : ∀ g : Fin n → ℝ, (∀ x, 0 < g x) →
    (∀ x, 0 < (siteProd r S *ᵥ g) x) ∧
      ∑ x, Real.log (g x) + 2 * (S.length : ℝ) * Real.log (2 * r) ≤ ∑ x, Real.log ((siteProd r S *ᵥ g) x) := by
  induction S with
  | nil =>
    intro g hg
    have h : siteProd r ([] : List (Edge n)) *ᵥ g = g := by rw [siteProd_nil, Matrix.one_mulVec]
    rw [h]
    exact ⟨hg, le_of_eq (by rw [List.length_nil, Nat.cast_zero, mul_zero, zero_mul, add_zero])⟩
  | cons e S ih =>
    intro g hg
    have h : siteProd r (e :: S) *ᵥ g = siteProd r S *ᵥ (siteGate r e *ᵥ g) := by
      rw [siteProd_cons, mulVec_mulVec]
    obtain ⟨h1, h2⟩ := ih (siteGate r e *ᵥ g) (siteGate_mulVec_pos hr e hg)
    have h3 := sum_log_siteGate hr e hg
    rw [h]
    refine ⟨h1, le_trans ?_ h2⟩
    have h4 : ((e :: S).length : ℝ) = (S.length : ℝ) + 1 := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [h4]
    linarith only [h3]

/-- The inequality of the arithmetic and geometric means. -/
theorem card_mul_exp_le (hn : 1 ≤ n) {z : Fin n → ℝ} (hz : ∀ x, 0 < z x) :
    (n : ℝ) * Real.exp ((∑ x, Real.log (z x)) / n) ≤ ∑ x, z x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (Fin n))) (w := fun _ => (n : ℝ)⁻¹)
    (p := fun x => Real.log (z x)) (fun _ _ => (inv_pos.2 hn').le)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn'.ne'])
    (fun _ _ => Set.mem_univ _)
  have h3 : ∀ x, Real.exp (Real.log (z x)) = z x := fun x => Real.exp_log (hz x)
  simp only [smul_eq_mul, h3, ← Finset.mul_sum] at h
  calc (n : ℝ) * Real.exp ((∑ x, Real.log (z x)) / n) = n * Real.exp ((n : ℝ)⁻¹ * ∑ x, Real.log (z x)) := by
        rw [div_eq_inv_mul]
    _ ≤ n * ((n : ℝ)⁻¹ * ∑ x, z x) := mul_le_mul_of_nonneg_left h hn'.le
    _ = ∑ x, z x := mul_inv_cancel_left₀ hn'.ne' _

/-- **Every list of gates**: the sum of the entries of the product is at least `n (2r)^(2L/n)`, where `L` is the number of
gates. -/
theorem le_sum_siteProd {r : ℝ} (hr : 0 < r) (hn : 1 ≤ n) (S : List (Edge n)) :
    (n : ℝ) * Real.exp (2 * (S.length : ℝ) * Real.log (2 * r) / n) ≤ ∑ x, ∑ y, siteProd r S x y := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨g, hg⟩ : ∃ g : Fin n → ℝ, ∀ x, g x = 1 := ⟨fun _ => 1, fun _ => rfl⟩
  obtain ⟨h1, h2⟩ := sum_log_siteProd hr S g fun x => by
    rw [hg]
    exact one_pos
  have h3 : ∑ x, Real.log (g x) = 0 := Finset.sum_eq_zero fun x _ => by rw [hg, Real.log_one]
  rw [h3, zero_add] at h2
  have h4 : ∀ x, (siteProd r S *ᵥ g) x = ∑ y, siteProd r S x y := by
    intro x
    change ∑ y, siteProd r S x y * g y = _
    simp only [hg, mul_one]
  have h5 : 2 * (S.length : ℝ) * Real.log (2 * r) / n ≤ (∑ x, Real.log ((siteProd r S *ᵥ g) x)) / n :=
    div_le_div_of_nonneg_right h2 hn'.le
  calc (n : ℝ) * Real.exp (2 * (S.length : ℝ) * Real.log (2 * r) / n)
      ≤ n * Real.exp ((∑ x, Real.log ((siteProd r S *ᵥ g) x)) / n) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) hn'.le
    _ ≤ ∑ x, (siteProd r S *ᵥ g) x := card_mul_exp_le hn h1
    _ = ∑ x, ∑ y, siteProd r S x y := Finset.sum_congr rfl fun x _ => h4 x

/-- **Every random schedule**: the bound with the mean number of gates. -/
theorem le_mean_sum_siteProd {r : ℝ} (hr : 0 < r) (hn : 1 ≤ n) (X : RandomSchedule n) :
    (n : ℝ) * Real.exp (2 * X.mean (fun S => (S.length : ℝ)) * Real.log (2 * r) / n) ≤
      X.mean fun S => ∑ x, ∑ y, siteProd r S x y := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := X.prob)
    (p := fun ω => 2 * ((X.sched ω).length : ℝ) * Real.log (2 * r) / n)
    (fun ω _ => X.prob_nonneg ω) X.sum_prob fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul] at hj
  have h1 : ∑ ω, X.prob ω * (2 * ((X.sched ω).length : ℝ) * Real.log (2 * r) / n) =
      2 * X.mean (fun S => (S.length : ℝ)) * Real.log (2 * r) / n := by
    change _ = 2 * (∑ ω, X.prob ω * ((X.sched ω).length : ℝ)) * Real.log (2 * r) / n
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [h1] at hj
  calc (n : ℝ) * Real.exp (2 * X.mean (fun S => (S.length : ℝ)) * Real.log (2 * r) / n)
      ≤ n * ∑ ω, X.prob ω * Real.exp (2 * ((X.sched ω).length : ℝ) * Real.log (2 * r) / n) :=
        mul_le_mul_of_nonneg_left hj hn'.le
    _ = ∑ ω, X.prob ω * (n * Real.exp (2 * ((X.sched ω).length : ℝ) * Real.log (2 * r) / n)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => mul_left_comm _ _ _
    _ ≤ ∑ ω, X.prob ω * ∑ x, ∑ y, siteProd r (X.sched ω) x y :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (le_sum_siteProd hr hn (X.sched ω)) (X.prob_nonneg ω)
    _ = X.mean fun S => ∑ x, ∑ y, siteProd r S x y := rfl

end StrongKDesign.SiteMatrix

end

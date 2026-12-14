import StrongDesign.RandomEdge.AnnealedLyap

/-!
# First-moment bounds for the annealed voter model

For the annealed voter `annVoter q w` (`RandomEdge/Statement.lean`) with weights `w ≥ 0`, `∑_e w_e = 1` and
`p = coefP q`, this file bounds the occupation probabilities `occ q w T V v = P_V[v ∈ D_T]` by a linear recursion
(`Notes/13_12_crossing_lower_bound.tex`, Section 2, Lemma 1, for general weights; with the note's `θ/E` called `θ`).

## Definitions

* `edgeW w u v`: weight of the unordered edge `{u, v}` (`0` if `u = v`); `siteW w v = ∑_u edgeW w u v`.
* `occ q w T V v`, `occSum q w θ T V v = ∑_{t<T} (1+θ)^{-t} occ q w t V v`, `hit q w T V B = P_V[D_T ∩ B ≠ ∅]`.

## Main results (namespace `StrongDesign`)

* `occ_succ_sub_le` (one step, `q ≥ 1`):
  `occ (T+1) v − occ T v ≤ p ∑_u edgeW u v · occ T u − (1 − p) siteW v · occ T v`.
* `occSum_le` (discounted form, `θ ≥ 0`):
  `((1 − p) siteW v + θ) occSum v ≤ p ∑_u edgeW u v · occSum u + (1 + θ) [v ∈ V]`.
* `hit_le_sum_occ`, `occ_le_hit`, `hit_le_occSum` (entering a set `B` whose only outside neighbour is `b`, from `V`
  disjoint from `B`): `hit T B ≤ p (∑_{x∈B} edgeW b x) ∑_{t<T} occ t b`, `occ T x ≤ hit T B` for `x ∈ B`, and
  `hit T B ≤ p (∑_{x∈B} edgeW b x) (1+θ)^{T−1} occSum b`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ} {q : ℕ} {w : Edge n → ℝ}

/-- Weight of the unordered edge `{u, v}`: `w(u, v) + w(v, u)`, and `0` if `u = v`. -/
def edgeW (w : Edge n → ℝ) (u v : Fin n) : ℝ :=
  if h : u ≠ v then w ⟨(u, v), h⟩ + w ⟨(v, u), h.symm⟩ else 0

/-- Total weight of the edges at `v`. -/
def siteW (w : Edge n → ℝ) (v : Fin n) : ℝ := ∑ u, edgeW w u v

/-- Probability that `v` is in the set after `T` steps from `V`. -/
def occ (q : ℕ) (w : Edge n → ℝ) (T : ℕ) (V : Finset (Fin n)) (v : Fin n) : ℝ :=
  ∑ D with v ∈ D, (annVoter q w ^ T) V D

/-- Discounted occupation `∑_{t<T} (1+θ)^{-t} occ t`. -/
def occSum (q : ℕ) (w : Edge n → ℝ) (θ : ℝ) (T : ℕ) (V : Finset (Fin n)) (v : Fin n) : ℝ :=
  ∑ t ∈ Finset.range T, (1 + θ)⁻¹ ^ t * occ q w t V v

/-- Probability that the set meets `B` after `T` steps from `V`. -/
def hit (q : ℕ) (w : Edge n → ℝ) (T : ℕ) (V : Finset (Fin n)) (B : Finset (Fin n)) : ℝ :=
  ∑ D with (D ∩ B).Nonempty, (annVoter q w ^ T) V D

/-! ### Basic facts -/

theorem coefP_ge_half (hq : 1 ≤ q) : 1 / 2 ≤ coefP q := by
  unfold coefP
  have : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem edgeW_nonneg (hw : ∀ e, 0 ≤ w e) (u v : Fin n) : 0 ≤ edgeW w u v := by
  unfold edgeW
  split_ifs
  · exact add_nonneg (hw _) (hw _)
  · exact le_rfl

theorem le_edgeW (hw : ∀ e, 0 ≤ w e) (e : Edge n) : w e ≤ edgeW w e.1.1 e.1.2 := by
  unfold edgeW
  rw [dite_eq_left_of_eq_true (eq_true e.2)]
  have := hw ⟨(e.1.2, e.1.1), e.2.symm⟩
  have he : (⟨(e.1.1, e.1.2), e.2⟩ : Edge n) = e := rfl
  rw [he]
  linarith

theorem edgeW_comm (w : Edge n → ℝ) (u v : Fin n) : edgeW w u v = edgeW w v u := by
  unfold edgeW
  by_cases h : u = v
  · subst h; simp
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true (Ne.symm h))]
    ring

theorem le_edgeW' (hw : ∀ e, 0 ≤ w e) (e : Edge n) : w e ≤ edgeW w e.1.2 e.1.1 := by
  rw [edgeW_comm]; exact le_edgeW hw e

/-- `edgeW` as a sum over ordered edges. -/
theorem edgeW_eq_sum (w : Edge n → ℝ) (u v : Fin n) :
    edgeW w u v = ∑ e, w e * ((if e.1.1 = u ∧ e.1.2 = v then 1 else 0) +
      (if e.1.1 = v ∧ e.1.2 = u then 1 else 0)) := by
  unfold edgeW
  by_cases h : u = v
  · subst h
    rw [dite_eq_right_of_eq_false (eq_false (by simp))]
    symm
    refine Finset.sum_eq_zero fun e _ => ?_
    have := e.2
    have h1 : ¬ (e.1.1 = u ∧ e.1.2 = u) := fun ⟨a, b⟩ => this (a.trans b.symm)
    simp [h1]
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    have k1 : ∀ e : Edge n, (e.1.1 = u ∧ e.1.2 = v) ↔ e = ⟨(u, v), h⟩ := fun e => by
      constructor
      · rintro ⟨a, b⟩; exact Subtype.ext (Prod.ext a b)
      · rintro rfl; exact ⟨rfl, rfl⟩
    have k2 : ∀ e : Edge n, (e.1.1 = v ∧ e.1.2 = u) ↔ e = ⟨(v, u), Ne.symm h⟩ := fun e => by
      constructor
      · rintro ⟨a, b⟩; exact Subtype.ext (Prod.ext a b)
      · rintro rfl; exact ⟨rfl, rfl⟩
    simp only [k1, k2, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]

/-- `∑_u edgeW u v · f u` as a sum over ordered edges. -/
theorem sum_edgeW_mul (w : Edge n → ℝ) (v : Fin n) (f : Fin n → ℝ) :
    ∑ u, edgeW w u v * f u = ∑ e, w e * ((if e.1.2 = v then f e.1.1 else 0) +
      (if e.1.1 = v then f e.1.2 else 0)) := by
  simp_rw [edgeW_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  congr 1
  simp [ite_and, eq_comm]

/-- `∑_{x∈B} edgeW b x` as a sum over ordered edges. -/
theorem sum_mem_edgeW (w : Edge n → ℝ) (b : Fin n) (B : Finset (Fin n)) :
    ∑ x ∈ B, edgeW w b x = ∑ e, w e * ((if e.1.1 = b ∧ e.1.2 ∈ B then 1 else 0) +
      (if e.1.2 = b ∧ e.1.1 ∈ B then 1 else 0)) := by
  simp_rw [edgeW_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  congr 2
  · by_cases h1 : e.1.1 = b
    · simp [h1]
    · simp [h1]
  · by_cases h2 : e.1.2 = b
    · simp [h2, eq_comm]
    · simp [h2]

theorem occ_eq (q : ℕ) (w : Edge n → ℝ) (T : ℕ) (V : Finset (Fin n)) (v : Fin n) :
    occ q w T V v = ∑ D, (annVoter q w ^ T) V D * (if v ∈ D then 1 else 0) := by
  simp [occ, Finset.sum_filter]

theorem hit_eq (q : ℕ) (w : Edge n → ℝ) (T : ℕ) (V B : Finset (Fin n)) :
    hit q w T V B = ∑ D, (annVoter q w ^ T) V D * (if (D ∩ B).Nonempty then 1 else 0) := by
  simp [hit, Finset.sum_filter]

theorem occ_nonneg (hw : ∀ e, 0 ≤ w e) (T : ℕ) (V : Finset (Fin n)) (v : Fin n) : 0 ≤ occ q w T V v :=
  Finset.sum_nonneg fun D _ => annVoter_pow_nonneg hw T V D

theorem occ_zero (q : ℕ) (w : Edge n → ℝ) (V : Finset (Fin n)) (v : Fin n) :
    occ q w 0 V v = if v ∈ V then 1 else 0 := by
  rw [occ_eq, pow_zero]
  simp_rw [Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- `T + 1` steps applied to a function: `T` steps, then one step. -/
theorem pow_succ_apply_sum (q : ℕ) (w : Edge n → ℝ) (T : ℕ) (V : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ D, (annVoter q w ^ (T + 1)) V D * F D =
      ∑ D', (annVoter q w ^ T) V D' * ∑ D, annVoter q w D' D * F D := by
  simp_rw [pow_succ, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D' _ => Finset.sum_congr rfl fun D _ => ?_
  ring

/-! ### One step -/

/-- One edge `(a, c)` of one step from a fixed set `D`, applied to the indicator of `v`. -/
theorem step_occ_edge {p W : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (hW : 0 ≤ W) (D : Finset (Fin n)) (v a c : Fin n)
    (hac : a ≠ c) :
    W * (if IsConflict D ⟨(a, c), hac⟩ then
        p * (if v ∈ insert a (insert c D) then 1 else 0) + (1 - p) * (if v ∈ (D.erase a).erase c then 1 else 0)
      else (if v ∈ D then 1 else 0)) - W * (if v ∈ D then 1 else 0) ≤
      p * (W * ((if c = v then (if a ∈ D then 1 else 0) else 0) + (if a = v then (if c ∈ D then 1 else 0) else 0))) -
        (1 - p) * (W * ((if c = v then 1 else 0) + (if a = v then 1 else 0))) * (if v ∈ D then 1 else 0) := by
  have h1 : 0 ≤ W * (2 * p - 1) := mul_nonneg hW (by linarith)
  have h2 : 0 ≤ W * (1 - p) := mul_nonneg hW (by linarith)
  have h3 : 0 ≤ W * p := mul_nonneg hW (by linarith)
  unfold IsConflict
  simp only
  by_cases hav : a = v
  · subst hav
    by_cases ha : a ∈ D <;> by_cases hc : c ∈ D <;> simp [ha, hc, hac, Ne.symm hac] <;> nlinarith
  · by_cases hcv : c = v
    · subst hcv
      by_cases ha : a ∈ D <;> by_cases hc : c ∈ D <;> simp [ha, hc, hac, Ne.symm hac] <;> nlinarith
    · by_cases hv : v ∈ D <;> by_cases ha : a ∈ D <;> by_cases hc : c ∈ D <;>
        simp [ha, hc, hv, hav, hcv, Ne.symm hav, Ne.symm hcv]

/-- One step from a fixed set `D`, applied to the indicator of `v`. -/
theorem step_occ_le (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (D : Finset (Fin n)) (v : Fin n) :
    ∑ D', annVoter q w D D' * (if v ∈ D' then 1 else 0) - (if v ∈ D then 1 else 0) ≤
      coefP q * ∑ u, edgeW w u v * (if u ∈ D then 1 else 0) -
        (1 - coefP q) * siteW w v * (if v ∈ D then 1 else 0) := by
  have hp := coefP_ge_half hq
  have hp1 := Coins.coefP_le_one q
  rw [annVoter_apply_sum, siteW, sum_edgeW_mul,
    show ∑ u, edgeW w u v = ∑ u, edgeW w u v * (fun _ => (1 : ℝ)) u by simp, sum_edgeW_mul]
  have key := Finset.sum_le_sum fun (e : Edge n) (_ : e ∈ Finset.univ) =>
    step_occ_edge hp hp1 (hw e) D v e.1.1 e.1.2 e.2
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key
  have e1 : ∑ e : Edge n, w e * (if v ∈ D then 1 else 0) = (if v ∈ D then 1 else 0) := by
    rw [← Finset.sum_mul, hw1, one_mul]
  have e2 : ∑ e : Edge n, (1 - coefP q) * (w e * ((if e.1.2 = v then 1 else 0) + (if e.1.1 = v then 1 else 0))) *
      (if v ∈ D then 1 else 0) = ((1 - coefP q) * ∑ e : Edge n, w e * ((if e.1.2 = v then 1 else 0) +
        (if e.1.1 = v then 1 else 0))) * (if v ∈ D then 1 else 0) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.mul_sum, ← Finset.sum_mul, hw1, one_mul, e2] at key
  exact key

/-- **One step** of the occupation probabilities. -/
theorem occ_succ_sub_le (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) (V : Finset (Fin n))
    (v : Fin n) :
    occ q w (T + 1) V v - occ q w T V v ≤
      coefP q * ∑ u, edgeW w u v * occ q w T V u - (1 - coefP q) * siteW w v * occ q w T V v := by
  set A := annVoter q w with hA
  have hL : occ q w (T + 1) V v - occ q w T V v =
      ∑ D, (A ^ T) V D * (∑ D', A D D' * (if v ∈ D' then 1 else 0) - (if v ∈ D then 1 else 0)) := by
    rw [occ_eq, occ_eq, pow_succ_apply_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun D _ => by ring
  have hN : ∑ u, edgeW w u v * occ q w T V u =
      ∑ D, (A ^ T) V D * ∑ u, edgeW w u v * (if u ∈ D then 1 else 0) := by
    simp_rw [occ_eq q w T V, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hR : coefP q * ∑ u, edgeW w u v * occ q w T V u - (1 - coefP q) * siteW w v * occ q w T V v =
      ∑ D, (A ^ T) V D * (coefP q * ∑ u, edgeW w u v * (if u ∈ D then 1 else 0) -
        (1 - coefP q) * siteW w v * (if v ∈ D then 1 else 0)) := by
    rw [hN, occ_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun D _ => by ring
  rw [hL, hR]
  exact Finset.sum_le_sum fun D _ =>
    mul_le_mul_of_nonneg_left (step_occ_le hq hw hw1 D v) (annVoter_pow_nonneg hw T V D)

/-! ### Discounted form -/

/-- **Discounted form** of the one-step bound (Lemma 1(a) of the note, with `θ/E` called `θ`). -/
theorem occSum_le (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {θ : ℝ} (hθ : 0 ≤ θ) (T : ℕ)
    (V : Finset (Fin n)) (v : Fin n) :
    ((1 - coefP q) * siteW w v + θ) * occSum q w θ T V v ≤
      coefP q * ∑ u, edgeW w u v * occSum q w θ T V u + (1 + θ) * (if v ∈ V then 1 else 0) := by
  set r : ℝ := (1 + θ)⁻¹ with hr
  have h1θ : 0 < 1 + θ := by linarith
  have hr0 : 0 ≤ r := by positivity
  have hrr : (1 + θ) * r = 1 := mul_inv_cancel₀ h1θ.ne'
  -- sum of the one-step bounds with weights `r^t`
  have hsum : ∑ t ∈ Finset.range T, r ^ t * (occ q w (t + 1) V v - occ q w t V v) ≤
      ∑ t ∈ Finset.range T, r ^ t * (coefP q * ∑ u, edgeW w u v * occ q w t V u -
        (1 - coefP q) * siteW w v * occ q w t V v) :=
    Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (occ_succ_sub_le hq hw hw1 t V v) (pow_nonneg hr0 t)
  have hR : ∑ t ∈ Finset.range T, r ^ t * (coefP q * ∑ u, edgeW w u v * occ q w t V u -
        (1 - coefP q) * siteW w v * occ q w t V v) =
      coefP q * ∑ u, edgeW w u v * occSum q w θ T V u - (1 - coefP q) * siteW w v * occSum q w θ T V v := by
    simp only [occSum, ← hr, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => by ring
    · exact Finset.sum_congr rfl fun t _ => by ring
  -- shifted sum
  have hshift : ∑ t ∈ Finset.range T, r ^ t * occ q w (t + 1) V v =
      (1 + θ) * (occSum q w θ T V v + r ^ T * occ q w T V v - occ q w 0 V v) := by
    have h2 : ∑ t ∈ Finset.range T, r ^ t * occ q w (t + 1) V v =
        (1 + θ) * ∑ t ∈ Finset.range T, r ^ (t + 1) * occ q w (t + 1) V v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [pow_succ]; linear_combination (-(r ^ t * occ q w (t + 1) V v)) * hrr
    have h3 := Finset.sum_range_succ' (fun t => r ^ t * occ q w t V v) T
    have h4 := Finset.sum_range_succ (fun t => r ^ t * occ q w t V v) T
    simp only [pow_zero, one_mul] at h3
    have h5 : ∑ t ∈ Finset.range T, r ^ (t + 1) * occ q w (t + 1) V v =
        ∑ t ∈ Finset.range T, r ^ t * occ q w t V v + r ^ T * occ q w T V v - occ q w 0 V v := by linarith
    rw [h2, h5, occSum, ← hr]
  have hT : 0 ≤ r ^ T * occ q w T V v := mul_nonneg (pow_nonneg hr0 T) (occ_nonneg hw T V v)
  have hL : ∑ t ∈ Finset.range T, r ^ t * (occ q w (t + 1) V v - occ q w t V v) =
      ∑ t ∈ Finset.range T, r ^ t * occ q w (t + 1) V v - occSum q w θ T V v := by
    simp only [occSum, ← hr, mul_sub, Finset.sum_sub_distrib]
  rw [hL, hshift, hR] at hsum
  rw [occ_zero] at hsum
  have := mul_nonneg h1θ.le hT
  nlinarith

/-! ### Entering a set -/

theorem nonempty_insert_inter_iff {D B : Finset (Fin n)} (hD : ¬ (D ∩ B).Nonempty) (a c : Fin n) :
    (insert a (insert c D) ∩ B).Nonempty ↔ a ∈ B ∨ c ∈ B := by
  constructor
  · rintro ⟨x, hx⟩
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert] at hx
    rcases hx with ⟨rfl | rfl | hx, hB⟩
    · exact Or.inl hB
    · exact Or.inr hB
    · exact absurd ⟨x, Finset.mem_inter.2 ⟨hx, hB⟩⟩ hD
  · rintro (h | h)
    · exact ⟨a, by simp [h]⟩
    · exact ⟨c, by simp [h]⟩

theorem not_nonempty_erase_inter {D B : Finset (Fin n)} (hD : ¬ (D ∩ B).Nonempty) (a c : Fin n) :
    ¬ ((D.erase a).erase c ∩ B).Nonempty := by
  rintro ⟨x, hx⟩
  simp only [Finset.mem_inter, Finset.mem_erase] at hx
  exact hD ⟨x, Finset.mem_inter.2 ⟨hx.1.2.2, hx.2⟩⟩

/-- One step from a fixed set `D`, applied to the indicator of "meets `B`". -/
theorem step_hit_le (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {b : Fin n} {B : Finset (Fin n)} (hb : b ∉ B)
    (hB : ∀ x ∈ B, ∀ u ∉ B, u ≠ b → edgeW w u x = 0) (D : Finset (Fin n)) :
    ∑ D', annVoter q w D D' * (if (D' ∩ B).Nonempty then 1 else 0) ≤
      (if (D ∩ B).Nonempty then 1 else 0) +
        coefP q * (∑ x ∈ B, edgeW w b x) * (if b ∈ D then 1 else 0) := by
  have hp0 := Coins.coefP_nonneg q
  have hp1 := Coins.coefP_le_one q
  have hc0 : 0 ≤ ∑ x ∈ B, edgeW w b x := Finset.sum_nonneg fun x _ => edgeW_nonneg hw b x
  by_cases hD : (D ∩ B).Nonempty
  · have : ∑ D', annVoter q w D D' * (if (D' ∩ B).Nonempty then 1 else 0) ≤ ∑ D', annVoter q w D D' :=
      Finset.sum_le_sum fun D' _ => by
        have := annVoter_nonneg (q := q) hw D D'
        split_ifs <;> nlinarith
    rw [annVoter_row_sum hw1] at this
    rw [ite_eq_left_of_eq_true _ _ (eq_true hD)]
    have : 0 ≤ coefP q * (∑ x ∈ B, edgeW w b x) * (if b ∈ D then 1 else 0) := by
      split_ifs <;> positivity
    linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hD), zero_add, annVoter_apply_sum, sum_mem_edgeW, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    have he := hw e
    have hle1 := le_edgeW hw e
    have hle2 := le_edgeW' hw e
    simp only [nonempty_insert_inter_iff hD, not_nonempty_erase_inter hD, hD, ↓reduceIte, mul_zero,
      add_zero]
    have hne := e.2
    obtain ⟨⟨a, c⟩, hac⟩ := e
    simp only at hne he hle1 hle2 ⊢
    have hI : ∀ P : Prop, [Decidable P] → (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by
      split_ifs <;> norm_num
    have hR0 : 0 ≤ coefP q * (w ⟨(a, c), hac⟩ * ((if a = b ∧ c ∈ B then 1 else 0) +
        (if c = b ∧ a ∈ B then 1 else 0))) * (if b ∈ D then 1 else 0) :=
      mul_nonneg (mul_nonneg hp0 (mul_nonneg he (add_nonneg (hI _) (hI _)))) (hI _)
    have hDB : ∀ x, x ∈ D → x ∈ B → False := fun x h1 h2 => hD ⟨x, Finset.mem_inter.2 ⟨h1, h2⟩⟩
    by_cases hcon : IsConflict D ⟨(a, c), hac⟩
    swap
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcon), mul_zero]; exact hR0
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcon)]
    unfold IsConflict at hcon
    simp only at hcon
    by_cases haB : a ∈ B
    · have ha : a ∉ D := fun h => hDB a h haB
      have hc : c ∈ D := by tauto
      have hcB : c ∉ B := fun h => hDB c hc h
      by_cases hcb : c = b
      · subst hcb
        have hac' : ¬ (a = c ∧ c ∈ B) := fun h => hcB h.2
        simp only [haB, true_or, ↓reduceIte, hac', true_and, hc, zero_add, mul_one]
        nlinarith
      · have h0 := hB a haB c hcB hcb
        have : w ⟨(a, c), hac⟩ = 0 := le_antisymm (h0 ▸ hle2) he
        simp only [this, zero_mul, mul_zero, le_refl]
    · by_cases hcB : c ∈ B
      · have hc : c ∉ D := fun h => hDB c h hcB
        have ha : a ∈ D := by tauto
        by_cases hab : a = b
        · subst hab
          have hca' : ¬ (c = a ∧ a ∈ B) := fun h => haB h.2
          simp only [hcB, or_true, ↓reduceIte, hca', true_and, ha, add_zero, mul_one]
          nlinarith
        · have h0 := hB c hcB a haB hab
          have : w ⟨(a, c), hac⟩ = 0 := le_antisymm (h0 ▸ hle1) he
          simp only [this, zero_mul, mul_zero, le_refl]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by tauto : ¬(a ∈ B ∨ c ∈ B)))]
        simp only [mul_zero]
        exact hR0

/-- **Entering a set**: `hit T B ≤ p (∑_{x∈B} edgeW b x) ∑_{t<T} occ t b`. -/
theorem hit_le_sum_occ (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {b : Fin n} {B : Finset (Fin n)} (hb : b ∉ B)
    (hB : ∀ x ∈ B, ∀ u ∉ B, u ≠ b → edgeW w u x = 0) {V : Finset (Fin n)} (hV : Disjoint V B) (T : ℕ) :
    hit q w T V B ≤ coefP q * (∑ x ∈ B, edgeW w b x) * ∑ t ∈ Finset.range T, occ q w t V b := by
  induction T with
  | zero =>
    rw [hit_eq, Finset.range_zero, Finset.sum_empty, mul_zero]
    have : ¬ (V ∩ B).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty]; exact Finset.disjoint_iff_inter_eq_empty.1 hV
    rw [pow_zero]
    simp_rw [Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [this]
  | succ T ih =>
    rw [hit_eq, pow_succ_apply_sum, Finset.sum_range_succ, mul_add]
    have h : ∑ D', (annVoter q w ^ T) V D' * ∑ D, annVoter q w D' D * (if (D ∩ B).Nonempty then 1 else 0) ≤
        ∑ D', (annVoter q w ^ T) V D' * ((if (D' ∩ B).Nonempty then 1 else 0) +
          coefP q * (∑ x ∈ B, edgeW w b x) * (if b ∈ D' then 1 else 0)) :=
      Finset.sum_le_sum fun D' _ =>
        mul_le_mul_of_nonneg_left (step_hit_le hw hw1 hb hB D') (annVoter_pow_nonneg hw T V D')
    have h2 : ∑ D', (annVoter q w ^ T) V D' * ((if (D' ∩ B).Nonempty then 1 else 0) +
          coefP q * (∑ x ∈ B, edgeW w b x) * (if b ∈ D' then 1 else 0)) =
        hit q w T V B + coefP q * (∑ x ∈ B, edgeW w b x) * occ q w T V b := by
      rw [hit_eq, occ_eq, Finset.mul_sum Finset.univ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun D' _ => by ring
    linarith

/-- For `x ∈ B`, `occ T x ≤ hit T B`. -/
theorem occ_le_hit (hw : ∀ e, 0 ≤ w e) (T : ℕ) (V : Finset (Fin n)) {B : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ B) : occ q w T V x ≤ hit q w T V B := by
  rw [occ_eq, hit_eq]
  refine Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left ?_ (annVoter_pow_nonneg hw T V D)
  by_cases h : x ∈ D
  · have hne : (D ∩ B).Nonempty := ⟨x, Finset.mem_inter.2 ⟨h, hx⟩⟩
    simp only [h, hne, ↓reduceIte, le_refl]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; split_ifs <;> norm_num

/-- **Entering a set, discounted**: `hit T B ≤ p (∑_{x∈B} edgeW b x) (1+θ)^{T−1} occSum b`. -/
theorem hit_le_occSum (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {b : Fin n} {B : Finset (Fin n)} (hb : b ∉ B)
    (hB : ∀ x ∈ B, ∀ u ∉ B, u ≠ b → edgeW w u x = 0) {V : Finset (Fin n)} (hV : Disjoint V B) {θ : ℝ}
    (hθ : 0 ≤ θ) {T : ℕ} (hT : 1 ≤ T) :
    hit q w T V B ≤ coefP q * (∑ x ∈ B, edgeW w b x) * (1 + θ) ^ (T - 1) * occSum q w θ T V b := by
  have h := hit_le_sum_occ (q := q) hw hw1 hb hB hV T
  have hc : 0 ≤ coefP q * (∑ x ∈ B, edgeW w b x) :=
    mul_nonneg (Coins.coefP_nonneg q) (Finset.sum_nonneg fun x _ => edgeW_nonneg hw b x)
  have h1θ : 0 < 1 + θ := by linarith
  have hs : ∑ t ∈ Finset.range T, occ q w t V b ≤ (1 + θ) ^ (T - 1) * occSum q w θ T V b := by
    rw [occSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht' : t ≤ T - 1 := by rw [Finset.mem_range] at ht; omega
    have hpow : (1 + θ) ^ (T - 1) * (1 + θ)⁻¹ ^ t = (1 + θ) ^ (T - 1 - t) := by
      rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_pos h1θ t).ne', ← pow_add, Nat.sub_add_cancel ht']
    have h1 : 1 ≤ (1 + θ) ^ (T - 1 - t) := one_le_pow₀ (by linarith)
    have h0 := occ_nonneg (q := q) hw t V b
    calc occ q w t V b ≤ (1 + θ) ^ (T - 1 - t) * occ q w t V b := le_mul_of_one_le_left h0 h1
      _ = _ := by rw [← hpow]; ring
  calc hit q w T V B ≤ _ := h
    _ ≤ coefP q * (∑ x ∈ B, edgeW w b x) * ((1 + θ) ^ (T - 1) * occSum q w θ T V b) :=
      mul_le_mul_of_nonneg_left hs hc
    _ = _ := by ring

end StrongDesign

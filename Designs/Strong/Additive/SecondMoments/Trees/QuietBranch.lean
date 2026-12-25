import Designs.Strong.Additive.SecondMoments.Trees.FirstMoment

/-!
# Quiet branches

For the annealed voter `annVoter q w` with weights `w ≥ 0`, `∑_e w_e = 1` and `p = coefP q`, this file proves the
linear inequalities of `Notes/13_12_crossing_lower_bound.tex` (Definition 2, Lemma 3, Proposition 6(a)) for general
weights. With `edgeW = 1/E` on the edges of a graph they reduce to the note's (the note's `θ/E` is called `θ`, and
both sides of the quietness inequality are divided by `E`). The crossing bound of the note (Theorem 4) and
Proposition 6(c) are in `Misc/Designs/Trees/CrossingBound.lean`.

## Definitions

* `IsBranch w b B`: `b ∉ B` and every edge of positive weight leaving `B` ends at `b`.
* `branchW w b B = ∑_{x∈B} edgeW w b x`.
* `Quiet q w θ T ϑ b B`: for every `V` disjoint from `B` and `T' ≤ T`,
  `∑_{x∈B} edgeW b x · occSum x ≤ ϑ · branchW b B · occSum b`.

## Main results (namespace `StrongDesign`)

* `Quiet.mono_level`, `Quiet.mono_time`: monotonicity in `ϑ` and `T`.
* `quiet_not_entered` (Prop. 6(a)): `p T branchW b B ≤ ϑ → Quiet q w 0 T ϑ b B`.
* `site_le_aux`, `site_le` (Lemma 3 with errors).
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ} {q : ℕ} {w : Edge n → ℝ}

/-- `(b, B)` is a branch: `b ∉ B` and every edge of positive weight leaving `B` ends at `b`. -/
def IsBranch (w : Edge n → ℝ) (b : Fin n) (B : Finset (Fin n)) : Prop :=
  b ∉ B ∧ ∀ x ∈ B, ∀ u ∉ B, u ≠ b → edgeW w u x = 0

/-- Total weight of the edges between `b` and `B`. -/
def branchW (w : Edge n → ℝ) (b : Fin n) (B : Finset (Fin n)) : ℝ := ∑ x ∈ B, edgeW w b x

/-- `(b, B)` is `ϑ`-quiet at discount `θ` for `T` gates. -/
def Quiet (q : ℕ) (w : Edge n → ℝ) (θ : ℝ) (T : ℕ) (ϑ : ℝ) (b : Fin n) (B : Finset (Fin n)) : Prop :=
  ∀ V : Finset (Fin n), Disjoint V B → ∀ T' ≤ T,
    ∑ x ∈ B, edgeW w b x * occSum q w θ T' V x ≤ ϑ * branchW w b B * occSum q w θ T' V b

/-! ### Basic facts -/

theorem edgeW_self (w : Edge n → ℝ) (v : Fin n) : edgeW w v v = 0 := by
  simp [edgeW]

theorem occSum_nonneg (hw : ∀ e, 0 ≤ w e) {θ : ℝ} (hθ : 0 ≤ θ) (T : ℕ) (V : Finset (Fin n)) (v : Fin n) :
    0 ≤ occSum q w θ T V v :=
  Finset.sum_nonneg fun t _ =>
    mul_nonneg (pow_nonneg (inv_nonneg.2 (by linarith)) t) (occ_nonneg hw t V v)

theorem branchW_nonneg (hw : ∀ e, 0 ≤ w e) (b : Fin n) (B : Finset (Fin n)) : 0 ≤ branchW w b B :=
  Finset.sum_nonneg fun x _ => edgeW_nonneg hw b x

/-- A sum of non-negative terms is at most the sum over a set containing the support. -/
theorem sum_le_sum_of_support {F S : Finset (Fin n)} (f : Fin n → ℝ) (hf : ∀ u, 0 ≤ f u)
    (h : ∀ u ∈ F, f u ≠ 0 → u ∈ S) : ∑ u ∈ F, f u ≤ ∑ u ∈ S, f u := by
  rw [← sum_filter_of_ne h]
  exact sum_le_sum_of_subset_of_nonneg (fun u hu => (mem_filter.1 hu).2) fun u _ _ => hf u

/-- The branch weights of pairwise disjoint branches at `v`, plus the weights of the edges from a set `S` avoiding
them, are at most `siteW v`. -/
theorem sum_branchW_le (hw : ∀ e, 0 ≤ w e) (v : Fin n) (Bs : Finset (Finset (Fin n)))
    (hBs : (Bs : Set (Finset (Fin n))).PairwiseDisjoint id) (S : Finset (Fin n))
    (hS : ∀ B ∈ Bs, Disjoint S B) :
    ∑ B ∈ Bs, branchW w v B + ∑ u ∈ S, edgeW w u v ≤ siteW w v := by
  have hd : Disjoint (Bs.biUnion id) S := by
    rw [disjoint_biUnion_left]
    intro B hB
    exact (hS B hB).symm
  calc ∑ B ∈ Bs, branchW w v B + ∑ u ∈ S, edgeW w u v = ∑ u ∈ Bs.biUnion id ∪ S, edgeW w u v := by
        rw [sum_union hd, sum_biUnion hBs]
        congr 1
        exact sum_congr rfl fun B _ =>
          (sum_congr rfl fun x _ => edgeW_comm _ _ _ : ∑ x ∈ B, edgeW w v x = ∑ x ∈ B, edgeW w x v)
    _ ≤ siteW w v := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => edgeW_nonneg hw u v

/-! ### Monotonicity -/

theorem Quiet.mono_level (hw : ∀ e, 0 ≤ w e) {θ : ℝ} (hθ : 0 ≤ θ) {T : ℕ} {ϑ ϑ' : ℝ} {b : Fin n}
    {B : Finset (Fin n)} (h : Quiet q w θ T ϑ b B) (hϑ : ϑ ≤ ϑ') : Quiet q w θ T ϑ' b B := by
  intro V hV T' hT'
  exact (h V hV T' hT').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hϑ (branchW_nonneg hw b B)) (occSum_nonneg hw hθ T' V b))

theorem Quiet.mono_time {θ : ℝ} {T T₁ : ℕ} {ϑ : ℝ} {b : Fin n} {B : Finset (Fin n)}
    (h : Quiet q w θ T₁ ϑ b B) (hT : T ≤ T₁) : Quiet q w θ T ϑ b B :=
  fun V hV T' hT' => h V hV T' (hT'.trans hT)

/-! ### Not yet entered (Proposition 6(a)) -/

/-- **Not yet entered**: at discount `0`, a branch is `ϑ`-quiet for `T` gates if `p T branchW ≤ ϑ`. -/
theorem quiet_not_entered (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {b : Fin n} {B : Finset (Fin n)}
    (hbB : IsBranch w b B) {T : ℕ} {ϑ : ℝ} (hT : coefP q * T * branchW w b B ≤ ϑ) :
    Quiet q w 0 T ϑ b B := by
  intro V hV T' hT'
  have hp := Coins.coefP_nonneg q
  have hW := branchW_nonneg hw b B
  have hY : ∀ v, occSum q w 0 T' V v = ∑ t ∈ range T', occ q w t V v := fun v => by simp [occSum]
  have hYb : 0 ≤ occSum q w 0 T' V b := occSum_nonneg hw le_rfl T' V b
  have hx : ∀ x ∈ B, occSum q w 0 T' V x ≤ T' * (coefP q * branchW w b B * occSum q w 0 T' V b) := by
    intro x hx
    rw [hY, hY]
    calc ∑ t ∈ range T', occ q w t V x
        ≤ ∑ t ∈ range T', coefP q * branchW w b B * ∑ s ∈ range T', occ q w s V b := by
          refine sum_le_sum fun t ht => ?_
          refine (occ_le_hit hw t V hx).trans ((hit_le_sum_occ hw hw1 hbB.1 hbB.2 hV t).trans ?_)
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp hW)
          exact sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.1 ht).le)
            fun s _ _ => occ_nonneg hw s V b
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hTT : coefP q * (T' : ℝ) * branchW w b B ≤ coefP q * T * branchW w b B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hT') hp) hW
  calc ∑ x ∈ B, edgeW w b x * occSum q w 0 T' V x
      ≤ ∑ x ∈ B, edgeW w b x * (T' * (coefP q * branchW w b B * occSum q w 0 T' V b)) :=
        sum_le_sum fun x hx' => mul_le_mul_of_nonneg_left (hx x hx') (edgeW_nonneg hw b x)
    _ = (coefP q * T' * branchW w b B) * (branchW w b B * occSum q w 0 T' V b) := by
        rw [← sum_mul]; unfold branchW; ring
    _ ≤ ϑ * (branchW w b B * occSum q w 0 T' V b) :=
        mul_le_mul_of_nonneg_right (hTT.trans hT) (mul_nonneg hW hYb)
    _ = ϑ * branchW w b B * occSum q w 0 T' V b := by ring

/-! ### One site (Lemma 3) -/

/-- One site, with errors, for any `v` (the term `(1 + θ) [v ∈ V]` is that of `occSum_le`). -/
theorem site_le_aux (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {θ : ℝ} (hθ : 0 ≤ θ) (T' : ℕ)
    (V : Finset (Fin n)) (v : Fin n) (Bs : Finset (Finset (Fin n)))
    (hBs : (Bs : Set (Finset (Fin n))).PairwiseDisjoint id) (e : Finset (Fin n) → ℝ) {ϑ : ℝ}
    (he : ∀ B ∈ Bs, ∑ x ∈ B, edgeW w v x * occSum q w θ T' V x ≤
      ϑ * branchW w v B * occSum q w θ T' V v + e B) :
    ((1 - coefP q) * siteW w v + θ - coefP q * ϑ * ∑ B ∈ Bs, branchW w v B) * occSum q w θ T' V v ≤
      coefP q * (∑ u with u ∉ Bs.biUnion id, edgeW w u v * occSum q w θ T' V u) +
        coefP q * ∑ B ∈ Bs, e B + (1 + θ) * (if v ∈ V then 1 else 0) := by
  have hp := Coins.coefP_nonneg q
  have h0 := occSum_le hq hw hw1 hθ T' V v
  have hsplit : ∑ u, edgeW w u v * occSum q w θ T' V u =
      ∑ u with u ∉ Bs.biUnion id, edgeW w u v * occSum q w θ T' V u +
        ∑ B ∈ Bs, ∑ x ∈ B, edgeW w v x * occSum q w θ T' V x := by
    rw [← sum_filter_add_sum_filter_not univ (fun u => u ∈ Bs.biUnion id)
      (fun u => edgeW w u v * occSum q w θ T' V u), add_comm]
    congr 1
    rw [filter_mem_eq_inter, univ_inter, sum_biUnion hBs]
    exact sum_congr rfl fun B _ => sum_congr rfl fun x _ => by rw [edgeW_comm]
  have hB : ∑ B ∈ Bs, ∑ x ∈ B, edgeW w v x * occSum q w θ T' V x ≤
      ϑ * (∑ B ∈ Bs, branchW w v B) * occSum q w θ T' V v + ∑ B ∈ Bs, e B := by
    calc _ ≤ ∑ B ∈ Bs, (ϑ * branchW w v B * occSum q w θ T' V v + e B) := sum_le_sum he
      _ = _ := by
        rw [sum_add_distrib, mul_sum, sum_mul]
  rw [hsplit] at h0
  have h1 := mul_le_mul_of_nonneg_left hB hp
  linarith

/-- **One site with errors** (Lemma 3): at `v ∉ V`, with pairwise disjoint sets `Bs` whose edge-weighted
occupation is bounded by `ϑ · branchW · occSum v + e B`. -/
theorem site_le (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {θ : ℝ} (hθ : 0 ≤ θ) (T' : ℕ)
    {V : Finset (Fin n)} {v : Fin n} (hv : v ∉ V) (Bs : Finset (Finset (Fin n)))
    (hBs : (Bs : Set (Finset (Fin n))).PairwiseDisjoint id) (e : Finset (Fin n) → ℝ) {ϑ : ℝ}
    (he : ∀ B ∈ Bs, ∑ x ∈ B, edgeW w v x * occSum q w θ T' V x ≤
      ϑ * branchW w v B * occSum q w θ T' V v + e B) :
    ((1 - coefP q) * siteW w v + θ - coefP q * ϑ * ∑ B ∈ Bs, branchW w v B) * occSum q w θ T' V v ≤
      coefP q * (∑ u with u ∉ Bs.biUnion id, edgeW w u v * occSum q w θ T' V u) +
        coefP q * ∑ B ∈ Bs, e B := by
  have h := site_le_aux hq hw hw1 hθ T' V v Bs hBs e he
  rwa [ite_eq_right_of_eq_false _ _ (eq_false hv), mul_zero, add_zero] at h

end StrongDesign

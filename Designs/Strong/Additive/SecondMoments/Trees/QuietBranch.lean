import Designs.Strong.Additive.SecondMoments.Trees.FirstMoment

/-!
# Quiet branches and the crossing bound

For the annealed voter `annVoter q w` with weights `w ≥ 0`, `∑_e w_e = 1` and `p = coefP q`, this file proves the
linear inequalities of `Notes/13_12_crossing_lower_bound.tex` (Definition 2, Lemma 3, Theorem 4,
Proposition 6(a),(c)) for general weights. With `edgeW = 1/E` on the edges of a graph they reduce to the note's
(the note's `θ/E` is called `θ`, and both sides of the quietness inequality are divided by `E`).

## Definitions

* `IsBranch w b B`: `b ∉ B` and every edge of positive weight leaving `B` ends at `b`.
* `branchW w b B = ∑_{x∈B} edgeW w b x`.
* `Quiet q w θ T ϑ b B`: for every `V` disjoint from `B` and `T' ≤ T`,
  `∑_{x∈B} edgeW b x · occSum x ≤ ϑ · branchW b B · occSum b`.
* `quietDen q w θ ϑ b v = (1 − p) siteW v + θ − p ϑ (siteW v − edgeW b v)`,
  `quietKappa q w θ ϑ b v = p · edgeW b v / quietDen q w θ ϑ b v`.
* `CrossPath q w θ T ϑ V b m Bs`: the hypotheses of the crossing bound on the path `b 0, …, b m`.

## Main results (namespace `StrongDesign`)

* `Quiet.mono_level`, `Quiet.mono_time`: monotonicity in `ϑ` and `T`.
* `quiet_not_entered` (Prop. 6(a)): `p T branchW b B ≤ ϑ → Quiet q w 0 T ϑ b B`.
* `site_le` (Lemma 3 with errors), `site_le_quiet` (Lemma 3).
* `quiet_inherit` (Prop. 6(c)): a branch attached at one site `v` whose other neighbours lie in `ϑ`-quiet branches
  at `v` is `quietKappa q w θ ϑ b v`-quiet.
* `crossing_occSum`, `crossing_hit` (Theorem 4(i),(ii)), `crossing_seed_occSum`, `crossing_seed_hit` (Theorem 4(iii)).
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

/-- Denominator of the quietness constant passed from `v` to its parent `b`. -/
def quietDen (q : ℕ) (w : Edge n → ℝ) (θ ϑ : ℝ) (b v : Fin n) : ℝ :=
  (1 - coefP q) * siteW w v + θ - coefP q * ϑ * (siteW w v - edgeW w b v)

/-- The quietness constant `p · edgeW b v / quietDen` passed from `v` to its parent `b`. -/
def quietKappa (q : ℕ) (w : Edge n → ℝ) (θ ϑ : ℝ) (b v : Fin n) : ℝ :=
  coefP q * edgeW w b v / quietDen q w θ ϑ b v

/-- Hypotheses of the crossing bound on the path `b 0, …, b m`: the sites are distinct, `b i ∉ V` for
`1 ≤ i ≤ m`, and every neighbour of `b i` other than `b (i-1)` and `b (i+1)` (the latter only for `i < m`) lies in
one of the pairwise disjoint `ϑ`-quiet branches `Bs i` at `b i`, which avoid `V` and the path neighbours. -/
structure CrossPath (q : ℕ) (w : Edge n → ℝ) (θ : ℝ) (T : ℕ) (ϑ : ℝ) (V : Finset (Fin n)) (b : ℕ → Fin n)
    (m : ℕ) (Bs : ℕ → Finset (Finset (Fin n))) : Prop where
  inj : ∀ i ≤ m, ∀ j ≤ m, b i = b j → i = j
  notMem : ∀ i, 1 ≤ i → i ≤ m → b i ∉ V
  pairwise : ∀ i, 1 ≤ i → i ≤ m → ((Bs i : Set (Finset (Fin n)))).PairwiseDisjoint id
  quiet : ∀ i, 1 ≤ i → i ≤ m → ∀ B ∈ Bs i,
    Quiet q w θ T ϑ (b i) B ∧ Disjoint V B ∧ b (i - 1) ∉ B ∧ (i < m → b (i + 1) ∉ B)
  cover : ∀ i, 1 ≤ i → i ≤ m → ∀ u, edgeW w u (b i) ≠ 0 →
    u = b (i - 1) ∨ (i < m ∧ u = b (i + 1)) ∨ ∃ B ∈ Bs i, u ∈ B

/-! ### Basic facts -/

theorem edgeW_self (w : Edge n → ℝ) (v : Fin n) : edgeW w v v = 0 := by
  simp [edgeW]

theorem occSum_nonneg (hw : ∀ e, 0 ≤ w e) {θ : ℝ} (hθ : 0 ≤ θ) (T : ℕ) (V : Finset (Fin n)) (v : Fin n) :
    0 ≤ occSum q w θ T V v :=
  Finset.sum_nonneg fun t _ =>
    mul_nonneg (pow_nonneg (inv_nonneg.2 (by linarith)) t) (occ_nonneg hw t V v)

theorem branchW_nonneg (hw : ∀ e, 0 ≤ w e) (b : Fin n) (B : Finset (Fin n)) : 0 ≤ branchW w b B :=
  Finset.sum_nonneg fun x _ => edgeW_nonneg hw b x

theorem quietKappa_nonneg (hw : ∀ e, 0 ≤ w e) {θ ϑ : ℝ} {b v : Fin n} (hden : 0 < quietDen q w θ ϑ b v) :
    0 ≤ quietKappa q w θ ϑ b v :=
  div_nonneg (mul_nonneg (Coins.coefP_nonneg q) (edgeW_nonneg hw b v)) hden.le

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

/-- **One site** (Lemma 3): at `v ∉ V`, with pairwise disjoint `ϑ`-quiet branches `Bs` at `v` avoiding `V`. -/
theorem site_le_quiet (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {θ : ℝ} (hθ : 0 ≤ θ) {T T' : ℕ}
    (hT' : T' ≤ T) {V : Finset (Fin n)} {v : Fin n} (hv : v ∉ V) {ϑ : ℝ} (Bs : Finset (Finset (Fin n)))
    (hBs : (Bs : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hQ : ∀ B ∈ Bs, Quiet q w θ T ϑ v B ∧ Disjoint V B) :
    ((1 - coefP q) * siteW w v + θ - coefP q * ϑ * ∑ B ∈ Bs, branchW w v B) * occSum q w θ T' V v ≤
      coefP q * ∑ u with u ∉ Bs.biUnion id, edgeW w u v * occSum q w θ T' V u := by
  have h := site_le hq hw hw1 hθ T' hv Bs hBs (fun _ => 0) (ϑ := ϑ) fun B hB => by
    rw [add_zero]; exact (hQ B hB).1 V (hQ B hB).2 T' hT'
  rwa [sum_const_zero, mul_zero, add_zero] at h

/-! ### Inheritance (Proposition 6(c)) -/

/-- Outside `B.erase v`, the only neighbour of `v ∈ B` is the attachment site `b`. -/
theorem sum_notMem_erase_edgeW {b v : Fin n} {B : Finset (Fin n)} (hbB : IsBranch w b B) (hv : v ∈ B)
    (f : Fin n → ℝ) : ∑ u with u ∉ B.erase v, edgeW w u v * f u = edgeW w b v * f b := by
  rw [sum_eq_single_of_mem b (by simp [hbB.1])]
  intro u hu hub
  rw [mem_filter, mem_erase] at hu
  by_cases huv : u = v
  · subst huv; rw [edgeW_self, zero_mul]
  · have huB : u ∉ B := fun h => hu.2 ⟨huv, h⟩
    rw [hbB.2 v hv u huB hub, zero_mul]

/-- **Inheritance** (Proposition 6(c)): if `(b, B)` is a branch attached at the single site `v ∈ B` and
`B.erase v` is covered by pairwise disjoint `ϑ`-quiet branches at `v`, then `(b, B)` is `quietKappa`-quiet. -/
theorem quiet_inherit (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {θ : ℝ} (hθ : 0 ≤ θ) {T : ℕ}
    {ϑ : ℝ} {b v : Fin n} {B : Finset (Fin n)} (hbB : IsBranch w b B) (hv : v ∈ B)
    (hsingle : ∀ x ∈ B, x ≠ v → edgeW w b x = 0) (Bs : Finset (Finset (Fin n)))
    (hBs : (Bs : Set (Finset (Fin n))).PairwiseDisjoint id) (hU : Bs.biUnion id = B.erase v)
    (hQ : ∀ B' ∈ Bs, Quiet q w θ T ϑ v B') (hden : 0 < quietDen q w θ ϑ b v) :
    Quiet q w θ T (quietKappa q w θ ϑ b v) b B := by
  intro V hV T' hT'
  have hvV : v ∉ V := fun h => Finset.disjoint_left.1 hV h hv
  have hsub : ∀ B' ∈ Bs, B' ⊆ B := fun B' hB' x hx => by
    have : x ∈ B.erase v := by rw [← hU]; exact mem_biUnion.2 ⟨B', hB', hx⟩
    exact (mem_erase.1 this).2
  have h3 := site_le_quiet hq hw hw1 hθ hT' hvV Bs hBs fun B' hB' =>
    ⟨hQ B' hB', hV.mono_right (hsub B' hB')⟩
  rw [hU, sum_notMem_erase_edgeW hbB hv] at h3
  have hS : ∑ B' ∈ Bs, branchW w v B' = ∑ x ∈ B.erase v, edgeW w v x := by
    rw [← hU, sum_biUnion hBs]; rfl
  have hsite : siteW w v = edgeW w b v + ∑ x ∈ B.erase v, edgeW w v x := by
    have h1 := sum_notMem_erase_edgeW hbB hv (fun _ => (1 : ℝ))
    simp only [mul_one] at h1
    rw [siteW, ← sum_filter_add_sum_filter_not univ (fun u => u ∈ B.erase v) (fun u => edgeW w u v), h1,
      filter_mem_eq_inter, univ_inter, add_comm]
    congr 1
    exact sum_congr rfl fun x _ => edgeW_comm _ _ _
  rw [hS, hsite] at h3
  have hd : occSum q w θ T' V v * quietDen q w θ ϑ b v ≤
      coefP q * edgeW w b v * occSum q w θ T' V b := by
    unfold quietDen; rw [hsite]; linarith
  have hL : ∑ x ∈ B, edgeW w b x * occSum q w θ T' V x = edgeW w b v * occSum q w θ T' V v :=
    sum_eq_single_of_mem v hv fun x hx hxv => by rw [hsingle x hx hxv, zero_mul]
  have hW : branchW w b B = edgeW w b v := sum_eq_single_of_mem v hv fun x hx hxv => hsingle x hx hxv
  rw [hL, hW, quietKappa]
  have hY : occSum q w θ T' V v ≤ coefP q * edgeW w b v * occSum q w θ T' V b / quietDen q w θ ϑ b v := by
    rw [le_div_iff₀ hden]; exact hd
  calc edgeW w b v * occSum q w θ T' V v
      ≤ edgeW w b v * (coefP q * edgeW w b v * occSum q w θ T' V b / quietDen q w θ ϑ b v) :=
        mul_le_mul_of_nonneg_left hY (edgeW_nonneg hw b v)
    _ = _ := by ring

/-! ### The crossing bound (Theorem 4) -/

section Crossing

variable {θ : ℝ} {T : ℕ} {ϑ : ℝ} {V : Finset (Fin n)} {b : ℕ → Fin n} {m : ℕ}
  {Bs : ℕ → Finset (Finset (Fin n))}

/-- One site of the path: `occSum (b i) ≤ κ_i · occSum (b (i-1))`, given the bound at the forward neighbour. -/
theorem path_site (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hθ : 0 ≤ θ) (hϑ : 0 ≤ ϑ)
    (hP : CrossPath q w θ T ϑ V b m Bs) {T' : ℕ} (hT' : T' ≤ T) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hden : 0 < quietDen q w θ ϑ (b (i - 1)) (b i))
    (hfwd : i < m → occSum q w θ T' V (b (i + 1)) ≤ ϑ * occSum q w θ T' V (b i)) :
    occSum q w θ T' V (b i) ≤ quietKappa q w θ ϑ (b (i - 1)) (b i) * occSum q w θ T' V (b (i - 1)) := by
  have hp := Coins.coefP_nonneg q
  have hYn : ∀ u, 0 ≤ occSum q w θ T' V u := fun u => occSum_nonneg hw hθ T' V u
  obtain ⟨hinj, hnot, hdisj, hquiet, hcover⟩ := hP
  have h3 := site_le_quiet hq hw hw1 hθ hT' (hnot i hi1 him) (Bs i) (hdisj i hi1 him)
    fun B hB => ⟨(hquiet i hi1 him B hB).1, (hquiet i hi1 him B hB).2.1⟩
  have hfn : ∀ u, 0 ≤ edgeW w u (b i) * occSum q w θ T' V u :=
    fun u => mul_nonneg (edgeW_nonneg hw u (b i)) (hYn u)
  have hsupp : ∀ u ∈ univ.filter (fun u => u ∉ (Bs i).biUnion id),
      edgeW w u (b i) * occSum q w θ T' V u ≠ 0 → u = b (i - 1) ∨ (i < m ∧ u = b (i + 1)) := by
    intro u hu hne
    have hU := (mem_filter.1 hu).2
    rcases hcover i hi1 him u (left_ne_zero_of_mul hne) with h | h | ⟨B, hB, huB⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (mem_biUnion.2 ⟨B, hB, huB⟩) hU
  rw [quietKappa, div_mul_eq_mul_div, le_div_iff₀ hden]
  unfold quietDen
  by_cases him' : i < m
  · have hac : b (i - 1) ≠ b (i + 1) := fun h => by
      have := hinj (i - 1) (by omega) (i + 1) (by omega) h; omega
    have hs : ∑ u with u ∉ (Bs i).biUnion id, edgeW w u (b i) * occSum q w θ T' V u ≤
        ∑ u ∈ {b (i - 1), b (i + 1)}, edgeW w u (b i) * occSum q w θ T' V u :=
      sum_le_sum_of_support _ hfn fun u hu hne => by
        rcases hsupp u hu hne with h | h
        · simp [h]
        · simp [h.2]
    rw [sum_pair hac] at hs
    have hσ := sum_branchW_le hw (b i) (Bs i) (hdisj i hi1 him) {b (i - 1), b (i + 1)} fun B hB => by
      have := hquiet i hi1 him B hB
      rw [disjoint_insert_left, disjoint_singleton_left]
      exact ⟨this.2.2.1, this.2.2.2 him'⟩
    rw [sum_pair hac] at hσ
    have hf := hfwd him'
    have F1 := mul_nonneg (mul_nonneg (mul_nonneg hp hϑ) (hYn (b i)))
      (by linarith : 0 ≤ siteW w (b i) - edgeW w (b (i - 1)) (b i) - ∑ B ∈ Bs i, branchW w (b i) B -
        edgeW w (b (i + 1)) (b i))
    have F2 := mul_le_mul_of_nonneg_left hs hp
    have F3 := mul_nonneg (mul_nonneg hp (edgeW_nonneg hw (b (i + 1)) (b i)))
      (sub_nonneg.2 hf)
    linarith
  · have hs : ∑ u with u ∉ (Bs i).biUnion id, edgeW w u (b i) * occSum q w θ T' V u ≤
        ∑ u ∈ {b (i - 1)}, edgeW w u (b i) * occSum q w θ T' V u :=
      sum_le_sum_of_support _ hfn fun u hu hne => by
        rcases hsupp u hu hne with h | h
        · simp [h]
        · exact absurd h.1 him'
    rw [sum_singleton] at hs
    have hσ := sum_branchW_le hw (b i) (Bs i) (hdisj i hi1 him) {b (i - 1)} fun B hB =>
      disjoint_singleton_left.2 (hquiet i hi1 him B hB).2.2.1
    rw [sum_singleton] at hσ
    have F1 := mul_nonneg (mul_nonneg (mul_nonneg hp hϑ) (hYn (b i)))
      (by linarith : 0 ≤ siteW w (b i) - edgeW w (b (i - 1)) (b i) - ∑ B ∈ Bs i, branchW w (b i) B)
    have F2 := mul_le_mul_of_nonneg_left hs hp
    linarith

/-- Step of Theorem 4(i): `occSum (b i) ≤ κ_i · occSum (b (i-1))` for `1 ≤ i ≤ m`, by induction from `i = m`
down. -/
theorem path_step (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hθ : 0 ≤ θ) (hϑ : 0 ≤ ϑ)
    (hP : CrossPath q w θ T ϑ V b m Bs)
    (hden : ∀ i, 1 ≤ i → i ≤ m → 0 < quietDen q w θ ϑ (b (i - 1)) (b i))
    (hκ : ∀ i, 2 ≤ i → i ≤ m → quietKappa q w θ ϑ (b (i - 1)) (b i) ≤ ϑ) {T' : ℕ} (hT' : T' ≤ T) :
    ∀ i, 1 ≤ i → i ≤ m →
      occSum q w θ T' V (b i) ≤ quietKappa q w θ ϑ (b (i - 1)) (b i) * occSum q w θ T' V (b (i - 1)) := by
  have key : ∀ k i, m - i = k → 1 ≤ i → i ≤ m →
      occSum q w θ T' V (b i) ≤ quietKappa q w θ ϑ (b (i - 1)) (b i) * occSum q w θ T' V (b (i - 1)) := by
    intro k
    induction k with
    | zero =>
      intro i hk hi1 him
      exact path_site hq hw hw1 hθ hϑ hP hT' hi1 him (hden i hi1 him) fun h => absurd h (by omega)
    | succ k ih =>
      intro i hk hi1 him
      refine path_site hq hw hw1 hθ hϑ hP hT' hi1 him (hden i hi1 him) fun _ => ?_
      have h1 := ih (i + 1) (by omega) (by omega) (by omega)
      have h2 := hκ (i + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h1 h2
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (occSum_nonneg hw hθ T' V _))
  exact fun i hi1 him => key (m - i) i rfl hi1 him

/-- **Crossing bound** (Theorem 4(i)): `occSum (b i) ≤ κ_1 ⋯ κ_i · occSum (b 0)` for `i ≤ m`. -/
theorem crossing_occSum (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hθ : 0 ≤ θ) (hϑ : 0 ≤ ϑ)
    (hP : CrossPath q w θ T ϑ V b m Bs)
    (hden : ∀ i, 1 ≤ i → i ≤ m → 0 < quietDen q w θ ϑ (b (i - 1)) (b i))
    (hκ : ∀ i, 2 ≤ i → i ≤ m → quietKappa q w θ ϑ (b (i - 1)) (b i) ≤ ϑ) {T' : ℕ} (hT' : T' ≤ T) :
    ∀ i ≤ m, occSum q w θ T' V (b i) ≤
      (∏ j ∈ Icc 1 i, quietKappa q w θ ϑ (b (j - 1)) (b j)) * occSum q w θ T' V (b 0) := by
  have hstep := path_step hq hw hw1 hθ hϑ hP hden hκ hT'
  intro i
  induction i with
  | zero => intro _; rw [Finset.Icc_eq_empty (by norm_num), prod_empty, one_mul]
  | succ i ih =>
    intro hi
    have h1 := hstep (i + 1) (by omega) hi
    rw [Nat.add_sub_cancel] at h1
    rw [prod_Icc_succ_top (by omega : 1 ≤ i + 1), Nat.add_sub_cancel]
    have hk := quietKappa_nonneg hw (hden (i + 1) (by omega) hi)
    rw [Nat.add_sub_cancel] at hk
    calc occSum q w θ T' V (b (i + 1))
        ≤ quietKappa q w θ ϑ (b i) (b (i + 1)) * occSum q w θ T' V (b i) := h1
      _ ≤ quietKappa q w θ ϑ (b i) (b (i + 1)) *
          ((∏ j ∈ Icc 1 i, quietKappa q w θ ϑ (b (j - 1)) (b j)) * occSum q w θ T' V (b 0)) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hk
      _ = _ := by ring

/-- **Crossing bound** (Theorem 4(ii)): entering a branch `(b m, B)` that avoids `V`. -/
theorem crossing_hit (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hθ : 0 ≤ θ) (hϑ : 0 ≤ ϑ)
    (hP : CrossPath q w θ T ϑ V b m Bs)
    (hden : ∀ i, 1 ≤ i → i ≤ m → 0 < quietDen q w θ ϑ (b (i - 1)) (b i))
    (hκ : ∀ i, 2 ≤ i → i ≤ m → quietKappa q w θ ϑ (b (i - 1)) (b i) ≤ ϑ) (hT : 1 ≤ T)
    {B : Finset (Fin n)} (hbB : IsBranch w (b m) B) (hVB : Disjoint V B) :
    hit q w T V B ≤ coefP q * branchW w (b m) B * (1 + θ) ^ (T - 1) *
      (∏ j ∈ Icc 1 m, quietKappa q w θ ϑ (b (j - 1)) (b j)) * occSum q w θ T V (b 0) := by
  have h1 := hit_le_occSum (q := q) hw hw1 hbB.1 hbB.2 hVB hθ hT
  have h2 := crossing_occSum hq hw hw1 hθ hϑ hP hden hκ le_rfl m le_rfl
  have hc : 0 ≤ coefP q * branchW w (b m) B * (1 + θ) ^ (T - 1) :=
    mul_nonneg (mul_nonneg (Coins.coefP_nonneg q) (branchW_nonneg hw _ B)) (pow_nonneg (by linarith) _)
  calc hit q w T V B ≤ coefP q * branchW w (b m) B * (1 + θ) ^ (T - 1) * occSum q w θ T V (b m) := h1
    _ ≤ coefP q * branchW w (b m) B * (1 + θ) ^ (T - 1) *
        ((∏ j ∈ Icc 1 m, quietKappa q w θ ϑ (b (j - 1)) (b j)) * occSum q w θ T V (b 0)) :=
        mul_le_mul_of_nonneg_left h2 hc
    _ = _ := by ring

/-- **Single seed** (Theorem 4(iii), first part): `occSum (b 0) ≤ (1 + θ) / den₀` from `V = {b 0}`. -/
theorem crossing_seed_occSum (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hθ : 0 ≤ θ) (hϑ : 0 ≤ ϑ)
    (hP : CrossPath q w θ T ϑ {b 0} b m Bs)
    (hden : ∀ i, 1 ≤ i → i ≤ m → 0 < quietDen q w θ ϑ (b (i - 1)) (b i))
    (hκ : ∀ i, 2 ≤ i → i ≤ m → quietKappa q w θ ϑ (b (i - 1)) (b i) ≤ ϑ)
    (hdisj0 : ((Bs 0 : Set (Finset (Fin n)))).PairwiseDisjoint id)
    (hquiet0 : ∀ B ∈ Bs 0, Quiet q w θ T ϑ (b 0) B ∧ b 0 ∉ B ∧ (1 ≤ m → b 1 ∉ B))
    (hcover0 : ∀ u, edgeW w u (b 0) ≠ 0 → (1 ≤ m ∧ u = b 1) ∨ ∃ B ∈ Bs 0, u ∈ B)
    (hκ1 : 1 ≤ m → quietKappa q w θ ϑ (b 0) (b 1) ≤ ϑ)
    (hden0 : 0 < (1 - coefP q) * siteW w (b 0) + θ - coefP q * ϑ * siteW w (b 0)) :
    occSum q w θ T {b 0} (b 0) ≤
      (1 + θ) / ((1 - coefP q) * siteW w (b 0) + θ - coefP q * ϑ * siteW w (b 0)) := by
  have hp := Coins.coefP_nonneg q
  have hYn : ∀ u, 0 ≤ occSum q w θ T {b 0} u := fun u => occSum_nonneg hw hθ T _ u
  have h := site_le_aux hq hw hw1 hθ T {b 0} (b 0) (Bs 0) hdisj0 (fun _ => 0) (ϑ := ϑ) fun B hB => by
    rw [add_zero]
    exact (hquiet0 B hB).1 {b 0} (disjoint_singleton_left.2 (hquiet0 B hB).2.1) T le_rfl
  rw [sum_const_zero, mul_zero, add_zero, ite_eq_left_of_eq_true _ _ (eq_true (mem_singleton_self _)), mul_one] at h
  have hfn : ∀ u, 0 ≤ edgeW w u (b 0) * occSum q w θ T {b 0} u :=
    fun u => mul_nonneg (edgeW_nonneg hw u (b 0)) (hYn u)
  have hsupp : ∀ u ∈ univ.filter (fun u => u ∉ (Bs 0).biUnion id),
      edgeW w u (b 0) * occSum q w θ T {b 0} u ≠ 0 → 1 ≤ m ∧ u = b 1 := by
    intro u hu hne
    rcases hcover0 u (left_ne_zero_of_mul hne) with h | ⟨B, hB, huB⟩
    · exact h
    · exact absurd (mem_biUnion.2 ⟨B, hB, huB⟩) (mem_filter.1 hu).2
  rw [le_div_iff₀ hden0]
  by_cases hm : 1 ≤ m
  · have hstep : occSum q w θ T {b 0} (b 1) ≤ quietKappa q w θ ϑ (b 0) (b 1) * occSum q w θ T {b 0} (b 0) :=
      path_step hq hw hw1 hθ hϑ hP hden hκ le_rfl 1 le_rfl hm
    have h1 : occSum q w θ T {b 0} (b 1) ≤ ϑ * occSum q w θ T {b 0} (b 0) :=
      hstep.trans (mul_le_mul_of_nonneg_right (hκ1 hm) (hYn _))
    have hs : ∑ u with u ∉ (Bs 0).biUnion id, edgeW w u (b 0) * occSum q w θ T {b 0} u ≤
        ∑ u ∈ {b 1}, edgeW w u (b 0) * occSum q w θ T {b 0} u :=
      sum_le_sum_of_support _ hfn fun u hu hne => by simp [(hsupp u hu hne).2]
    rw [sum_singleton] at hs
    have hσ := sum_branchW_le hw (b 0) (Bs 0) hdisj0 {b 1} fun B hB =>
      disjoint_singleton_left.2 ((hquiet0 B hB).2.2 hm)
    rw [sum_singleton] at hσ
    have F1 := mul_nonneg (mul_nonneg (mul_nonneg hp hϑ) (hYn (b 0)))
      (by linarith : 0 ≤ siteW w (b 0) - ∑ B ∈ Bs 0, branchW w (b 0) B - edgeW w (b 1) (b 0))
    have F2 := mul_le_mul_of_nonneg_left hs hp
    have F3 := mul_nonneg (mul_nonneg hp (edgeW_nonneg hw (b 1) (b 0))) (sub_nonneg.2 h1)
    linarith
  · have hs : ∑ u with u ∉ (Bs 0).biUnion id, edgeW w u (b 0) * occSum q w θ T {b 0} u ≤
        ∑ u ∈ (∅ : Finset (Fin n)), edgeW w u (b 0) * occSum q w θ T {b 0} u :=
      sum_le_sum_of_support _ hfn fun u hu hne => absurd (hsupp u hu hne).1 hm
    rw [sum_empty] at hs
    have hσ := sum_branchW_le hw (b 0) (Bs 0) hdisj0 ∅ fun _ _ => disjoint_empty_left _
    rw [sum_empty, add_zero] at hσ
    have F1 := mul_nonneg (mul_nonneg (mul_nonneg hp hϑ) (hYn (b 0)))
      (by linarith : 0 ≤ siteW w (b 0) - ∑ B ∈ Bs 0, branchW w (b 0) B)
    have F2 := mul_le_mul_of_nonneg_left hs hp
    linarith

/-- **Single seed** (Theorem 4(iii)): from `V = {b 0}`, entering a branch `(b m, B)` with `b 0 ∉ B`. -/
theorem crossing_seed_hit (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hθ : 0 ≤ θ) (hϑ : 0 ≤ ϑ)
    (hP : CrossPath q w θ T ϑ {b 0} b m Bs)
    (hden : ∀ i, 1 ≤ i → i ≤ m → 0 < quietDen q w θ ϑ (b (i - 1)) (b i))
    (hκ : ∀ i, 2 ≤ i → i ≤ m → quietKappa q w θ ϑ (b (i - 1)) (b i) ≤ ϑ)
    (hdisj0 : ((Bs 0 : Set (Finset (Fin n)))).PairwiseDisjoint id)
    (hquiet0 : ∀ B ∈ Bs 0, Quiet q w θ T ϑ (b 0) B ∧ b 0 ∉ B ∧ (1 ≤ m → b 1 ∉ B))
    (hcover0 : ∀ u, edgeW w u (b 0) ≠ 0 → (1 ≤ m ∧ u = b 1) ∨ ∃ B ∈ Bs 0, u ∈ B)
    (hκ1 : 1 ≤ m → quietKappa q w θ ϑ (b 0) (b 1) ≤ ϑ)
    (hden0 : 0 < (1 - coefP q) * siteW w (b 0) + θ - coefP q * ϑ * siteW w (b 0))
    (hT : 1 ≤ T) {B : Finset (Fin n)} (hbB : IsBranch w (b m) B) (hB0 : b 0 ∉ B) :
    hit q w T {b 0} B ≤ coefP q * branchW w (b m) B * (1 + θ) ^ T *
      (∏ j ∈ Icc 1 m, quietKappa q w θ ϑ (b (j - 1)) (b j)) /
        ((1 - coefP q) * siteW w (b 0) + θ - coefP q * ϑ * siteW w (b 0)) := by
  have h1 := crossing_hit hq hw hw1 hθ hϑ hP hden hκ hT hbB (disjoint_singleton_left.2 hB0)
  have h2 := crossing_seed_occSum hq hw hw1 hθ hϑ hP hden hκ hdisj0 hquiet0 hcover0 hκ1 hden0
  have hprod : 0 ≤ ∏ j ∈ Icc 1 m, quietKappa q w θ ϑ (b (j - 1)) (b j) :=
    prod_nonneg fun j hj => by
      rw [mem_Icc] at hj
      exact quietKappa_nonneg hw (hden j hj.1 hj.2)
  have hc : 0 ≤ coefP q * branchW w (b m) B * (1 + θ) ^ (T - 1) *
      (∏ j ∈ Icc 1 m, quietKappa q w θ ϑ (b (j - 1)) (b j)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Coins.coefP_nonneg q) (branchW_nonneg hw _ B))
      (pow_nonneg (by linarith) _)) hprod
  have hpow : (1 + θ) ^ (T - 1) * (1 + θ) = (1 + θ) ^ T := by
    rw [← pow_succ, Nat.sub_add_cancel hT]
  calc hit q w T {b 0} B ≤ _ := h1
    _ ≤ coefP q * branchW w (b m) B * (1 + θ) ^ (T - 1) *
        (∏ j ∈ Icc 1 m, quietKappa q w θ ϑ (b (j - 1)) (b j)) *
          ((1 + θ) / ((1 - coefP q) * siteW w (b 0) + θ - coefP q * ϑ * siteW w (b 0))) :=
        mul_le_mul_of_nonneg_left h2 hc
    _ = _ := by rw [← hpow]; ring

end Crossing

end StrongDesign

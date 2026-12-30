import Designs.Weak.Relative.HigherMoments.EveryCircuit.CommutingPowers
import Designs.Weak.Relative.HigherMoments.OneCopy.LogSubadditive

/-!
# A region and a small set that meets it

`OneCopy/LogSubadditive.lean` compares the Casimir operator of a region `U` with that of `U` and one more site `y`, on
operators for which that of an edge `{x, y}`, `x ∈ U`, is small. This file replaces the edge by any set `S` with at most
`m` sites that meets `U`. The constants depend on `q` and `m`. The proof for every fixed circuit uses `m = 3`.

## Main results

* **`exists_region_small_neg_le`** (E): `(L + V_U)^(-r) ≤ C (L + V_(U ∪ S))^(-r) (1 + V_S)^(b r)` for
  `0 ≤ r ≤ 1/512`.
* **`exists_region_small_pos_le`**: `(L + V_(U ∪ S))^r (1 + V_S)^(-b r) ≤ C (L + V_U)^r` for `0 ≤ r ≤ 1/512`.
* `region_small_neg_le`, `region_small_pos_le`: the same with the constants `smallSetC q m` and `smallSetB q m`, so that
  both inequalities hold with the same constants.
* `shiftRpow_regionV_le_of_subset`, `shiftRpow_regionV_neg_le_of_subset`: for `S ⊆ T` and `|T| ≤ m`, the powers of
  `L + V_S` and `L + V_T` with a small exponent are compared, up to the factor `q^(2m)`.

**Proof idea.** Induction on the number of sites of `S` outside `U`. Fix `x ∈ U ∩ S` and let `y ∈ S \ U`. By
`shiftRpow_edge_le`, `(L + V_U)^(-1/512) ≤ 20 (L + V_(U ∪ y))^(-1/512) k` with `k = (1 + V_{x,y})^β` and `β = 2 q⁴ + 2`.
As `k` commutes with `V_(U ∪ y)`, the bound for `U ∪ y` can be multiplied by `k`. The operators `V_(U ∪ S)`, `V_S` and
`k` commute, and `V_{x,y} ≤ q^(2m) V_S` (`regionV_le_of_subset`). This gives the first inequality for `r = 1/512`. The
two factors on the right commute, so the operator monotonicity of powers with exponent in `[0, 1]` gives smaller `r`,
and inverses give the second inequality (`CommutingPowers.lean`).
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsCLM shiftRpow)

section SmallSets

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {L : ℝ} {S T U : Finset (Fin n)}

/-- Powers of the Casimir operators of nested or disjoint regions commute. -/
theorem commute_shiftRpow_regionV (h : S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) (L L' a b : ℝ) :
    Commute (shiftRpow L (regionV q t α S) a) (shiftRpow L' (regionV q t α T) b) :=
  Rqc.commute_shiftRpow_pair (commute_regionV h) L L' a b

theorem one_le_pow_dim (hq : 1 ≤ q) (m : ℕ) : (1 : ℝ) ≤ (q : ℝ) ^ (2 * m) :=
  one_le_pow₀ (by exact_mod_cast hq)

/-- `V_S ≤ q^(2m) V_T` if `S ⊆ T` and `T` has at most `m` sites. -/
theorem regionV_le_of_subset_of_card_le (hq : 1 ≤ q) {m : ℕ} (h : S ⊆ T) (hT : T.card ≤ m) :
    regionV q t α S ≤ (q : ℝ) ^ (2 * m) • regionV q t α T := by
  refine (regionV_le_of_subset hq h).trans (Rqc.smul_le_smul_of_le_of_nonneg ?_ (regionV_nonneg T))
  exact pow_le_pow_right₀ (by exact_mod_cast hq)
    (Nat.mul_le_mul_left 2 ((Finset.card_le_card Finset.sdiff_subset).trans hT))

theorem rpow_pow_dim_le (hq : 1 ≤ q) (m : ℕ) {a : ℝ} (ha : a ≤ 1) : ((q : ℝ) ^ (2 * m)) ^ a ≤ (q : ℝ) ^ (2 * m) := by
  refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow_dim hq m) ha).trans_eq (Real.rpow_one _)

/-- Positive powers grow with the region, up to a constant for small regions. -/
theorem shiftRpow_regionV_le_of_subset (hq : 1 ≤ q) (hL : 0 < L) {m : ℕ} (h : S ⊆ T) (hT : T.card ≤ m) {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    shiftRpow L (regionV q t α S) a ≤ (q : ℝ) ^ (2 * m) • shiftRpow L (regionV q t α T) a :=
  (Rqc.shiftRpow_le_of_le_smul hL (regionV_nonneg T) (regionV_nonneg S) (commute_regionV (Or.inr (Or.inl h)))
    (one_le_pow_dim hq m) (regionV_le_of_subset_of_card_le hq h hT) ha).trans
      (Rqc.smul_le_smul_of_le_of_nonneg (rpow_pow_dim_le hq m ha1) (Rqc.zero_le_shiftRpow hL (regionV_nonneg T) a))

/-- Negative powers decrease with the region, up to a constant for small regions. -/
theorem shiftRpow_regionV_neg_le_of_subset (hq : 1 ≤ q) (hL : 0 < L) {m : ℕ} (h : S ⊆ T) (hT : T.card ≤ m) {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    shiftRpow L (regionV q t α T) (-a) ≤ (q : ℝ) ^ (2 * m) • shiftRpow L (regionV q t α S) (-a) :=
  (Rqc.shiftRpow_neg_le_of_le_smul hL (regionV_nonneg T) (regionV_nonneg S) (commute_regionV (Or.inr (Or.inl h)))
    (one_le_pow_dim hq m) (regionV_le_of_subset_of_card_le hq h hT) ha).trans
      (Rqc.smul_le_smul_of_le_of_nonneg (rpow_pow_dim_le hq m ha1) (Rqc.zero_le_shiftRpow hL (regionV_nonneg S) (-a)))

/-! ## The constants -/

/-- The exponent for one edge. -/
def edgeB (q : ℕ) : ℝ := ((2 * (q ^ 2) ^ 2 + 2 : ℕ) : ℝ)

/-- The factor for one edge. -/
def edgeC (q m : ℕ) : ℝ := 20 * ((q : ℝ) ^ (2 * m)) ^ edgeB q

/-- The factor in (E). -/
def smallSetC (q m : ℕ) : ℝ := edgeC q m ^ m

/-- The exponent in (E). -/
def smallSetB (q m : ℕ) : ℝ := 512 * (m * edgeB q) + 1

theorem two_le_edgeB (q : ℕ) : 2 ≤ edgeB q := by
  unfold edgeB
  exact_mod_cast Nat.le_add_left _ _

theorem one_le_edgeC (hq : 1 ≤ q) (m : ℕ) : 1 ≤ edgeC q m :=
  one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow (one_le_pow_dim hq m) (zero_le_two.trans (two_le_edgeB q)))

theorem one_le_smallSetC (hq : 1 ≤ q) (m : ℕ) : 1 ≤ smallSetC q m := one_le_pow₀ (one_le_edgeC hq m)

theorem one_le_smallSetB (q m : ℕ) : 1 ≤ smallSetB q m :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg m) (zero_le_two.trans (two_le_edgeB q))))

/-! ## Induction on the number of new sites -/

/-- **One more site**, in the form of `shiftRpow_edge_le`. -/
theorem shiftRpow_insert_le (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) {x y : Fin n}
    (hx : x ∈ U) (hy : y ∉ U) : shiftRpow L (regionV q t α U) (-(1 / 512)) ≤
      (20 : ℝ) • (shiftRpow L (regionV q t α (insert y U)) (-(1 / 512)) *
        shiftRpow 1 (regionV q t α {x, y}) (edgeB q)) := by
  have hxy : Disjoint ({x} : Finset (Fin n)) {y} := Finset.disjoint_singleton.2 fun h => hy (h ▸ hx)
  have hR : Disjoint (U.erase x) ({x} ∪ {y}) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_singleton_right, Finset.disjoint_singleton_right]
    exact ⟨Finset.notMem_erase x U, fun h => hy (Finset.mem_of_mem_erase h)⟩
  have e1 : U.erase x ∪ {x} = U := by rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hx]
  have e2 : U.erase x ∪ ({x} ∪ {y}) = insert y U := by
    rw [← Finset.union_assoc, e1, Finset.union_comm, ← Finset.insert_eq]
  have h1 := shiftRpow_edge_le (t := t) (α := α) hq hL hb hR hxy
  rwa [e1, e2, ← Finset.insert_eq x {y}] at h1

/-- The bound (E) for the exponent `1/512`, if `S` has `j` sites outside `U`. -/
theorem shiftRpow_union_le (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) {m : ℕ} {x : Fin n}
    (hxS : x ∈ S) (hS : S.card ≤ m) (j : ℕ) : ∀ U : Finset (Fin n), x ∈ U → (S \ U).card = j →
      shiftRpow L (regionV q t α U) (-(1 / 512)) ≤ edgeC q m ^ j •
        (shiftRpow L (regionV q t α (U ∪ S)) (-(1 / 512)) * shiftRpow 1 (regionV q t α S) (j * edgeB q)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hB0 : 0 ≤ edgeB q := zero_le_two.trans (two_le_edgeB q)
  induction j with
  | zero =>
    intro U _ hj
    have h1 : U ∪ S = U := Finset.union_eq_left.2 (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hj))
    rw [h1, pow_zero, one_smul, Nat.cast_zero, zero_mul, Rqc.shiftRpow_zero (regionV_nonneg S), mul_one]
  | succ j ih =>
    intro U hx hj
    obtain ⟨y, hy⟩ : (S \ U).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hyS, hyU⟩ := Finset.mem_sdiff.1 hy
    have hj' : (S \ insert y U).card = j := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem hy, hj, Nat.add_sub_cancel]
    have hU : insert y U ∪ S = U ∪ S := by
      rw [Finset.insert_union, Finset.insert_eq_self.2 (Finset.mem_union_right U hyS)]
    have h1 := shiftRpow_insert_le (t := t) (α := α) hq hL hb hx hyU
    have h2 := ih (insert y U) (Finset.mem_insert_of_mem hx) hj'
    rw [hU] at h2
    have hxy : ({x, y} : Finset (Fin n)) ⊆ S := Finset.insert_subset hxS (Finset.singleton_subset_iff.2 hyS)
    have hxyU : ({x, y} : Finset (Fin n)) ⊆ insert y U :=
      Finset.insert_subset (Finset.mem_insert_of_mem hx) (Finset.singleton_subset_iff.2 (Finset.mem_insert_self y U))
    have hZ : shiftRpow 1 (regionV q t α S) ((j + 1 : ℕ) * edgeB q) =
        shiftRpow 1 (regionV q t α S) (j * edgeB q) * shiftRpow 1 (regionV q t α S) (edgeB q) := by
      rw [← Rqc.shiftRpow_add one_pos (regionV_nonneg S)]
      congr 1
      push_cast
      ring
    -- the edge is a part of `S`
    have h3 := Rqc.shiftRpow_le_of_le_smul one_pos (regionV_nonneg (q := q) (t := t) (α := α) S) (regionV_nonneg {x, y})
      (commute_regionV (Or.inr (Or.inl hxy))) (one_le_pow_dim hq m) (regionV_le_of_subset_of_card_le hq hxy hS) hB0
    have hD : 0 ≤ edgeC q m ^ j := pow_nonneg (zero_le_one.trans (one_le_edgeC hq m)) j
    have cA := commute_shiftRpow_regionV (q := q) (t := t) (α := α) (Or.inr (Or.inl hxyU)) L 1 (-(1 / 512)) (edgeB q)
    have cX := commute_shiftRpow_regionV (q := q) (t := t) (α := α) (S := U ∪ S)
      (Or.inr (Or.inl (hxy.trans Finset.subset_union_right))) L 1 (-(1 / 512)) (edgeB q)
    have cY := commute_shiftRpow_regionV (q := q) (t := t) (α := α) (Or.inr (Or.inl hxy)) 1 1 (j * edgeB q) (edgeB q)
    have cX' := commute_shiftRpow_regionV (q := q) (t := t) (α := α) (S := U ∪ S) (T := S)
      (Or.inr (Or.inl Finset.subset_union_right)) L 1 (-(1 / 512)) (edgeB q)
    have cY' := commute_shiftRpow_regionV (q := q) (t := t) (α := α) (S := S) (T := S)
      (Or.inl (Finset.Subset.refl S)) 1 1 (j * edgeB q) (edgeB q)
    have hk0 := Rqc.zero_le_shiftRpow one_pos (regionV_nonneg (q := q) (t := t) (α := α) {x, y}) (edgeB q)
    have hXY := Rqc.shiftRpow_mul_nonneg hL0 one_pos (regionV_nonneg (q := q) (t := t) (α := α) (U ∪ S))
      (regionV_nonneg S) (commute_regionV (Or.inr (Or.inl Finset.subset_union_right))) (-(1 / 512)) (j * edgeB q)
    have h4 := Rqc.le_smul_mul_mul_of_le (by norm_num) hD hk0 hXY h1 h2 h3 cA cX cY cX' cY'
    have hC : (20 : ℝ) * edgeC q m ^ j * ((q : ℝ) ^ (2 * m)) ^ edgeB q = edgeC q m ^ (j + 1) := by
      rw [pow_succ, edgeC]
      ring
    rwa [← hZ, hC] at h4

/-- **(E), negative powers**, with given constants. -/
theorem region_small_neg_le (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) {m : ℕ}
    (hSU : (S ∩ U).Nonempty) (hS : S.card ≤ m) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 512) :
    shiftRpow L (regionV q t α U) (-r) ≤ smallSetC q m •
      (shiftRpow L (regionV q t α (U ∪ S)) (-r) * shiftRpow 1 (regionV q t α S) (smallSetB q m * r)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨x, hx⟩ := hSU
  obtain ⟨hxS, hxU⟩ := Finset.mem_inter.1 hx
  have hc : Commute (regionV q t α (U ∪ S)) (regionV q t α S) :=
    commute_regionV (Or.inr (Or.inl Finset.subset_union_right))
  have hj : (S \ U).card ≤ m := (Finset.card_le_card Finset.sdiff_subset).trans hS
  have h1 := shiftRpow_union_le (t := t) (α := α) hq hL hb hxS hS _ U hxU rfl
  have h2 := h1.trans (Rqc.smul_shiftRpow_mul_le (d := smallSetC q m) (a' := -(1 / 512))
    (b' := smallSetB q m * (1 / 512)) hL0 one_pos (regionV_nonneg _) (regionV_nonneg S) hc fun v w hv hw _ => by
      have h3 : 0 ≤ (L + v) ^ (-(1 / 512) : ℝ) := Real.rpow_nonneg (add_nonneg hL0.le hv) _
      have h4 : (1 + w) ^ (((S \ U).card : ℝ) * edgeB q) ≤ (1 + w) ^ (smallSetB q m * (1 / 512)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hw]) ?_
        have h5 : ((S \ U).card : ℝ) * edgeB q ≤ m * edgeB q :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (zero_le_two.trans (two_le_edgeB q))
        unfold smallSetB
        linarith only [h5]
      have h5 : edgeC q m ^ (S \ U).card ≤ smallSetC q m := pow_le_pow_right₀ (one_le_edgeC hq m) hj
      exact mul_le_mul h5 (mul_le_mul_of_nonneg_left h4 h3)
        (mul_nonneg h3 (Real.rpow_nonneg (by linarith only [hw]) _)) (zero_le_one.trans (one_le_smallSetC hq m)))
  have h3 := Rqc.shiftRpow_neg_le_of_neg_le hL0 one_pos (regionV_nonneg U) (regionV_nonneg _) (regionV_nonneg S) hc
    (one_le_smallSetC hq m) (by norm_num) h2 hr hr'
  rwa [show smallSetB q m * (1 / 512) * (r / (1 / 512)) = smallSetB q m * r by ring] at h3

/-- **(E), positive powers**, with the same constants. -/
theorem region_small_pos_le (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) {m : ℕ}
    (hSU : (S ∩ U).Nonempty) (hS : S.card ≤ m) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 512) :
    shiftRpow L (regionV q t α (U ∪ S)) r * shiftRpow 1 (regionV q t α S) (-(smallSetB q m * r)) ≤
      smallSetC q m • shiftRpow L (regionV q t α U) r :=
  Rqc.shiftRpow_mul_le_of_neg_le (zero_lt_one.trans_le hL) one_pos (regionV_nonneg U) (regionV_nonneg _)
    (regionV_nonneg S) (commute_regionV (Or.inr (Or.inl Finset.subset_union_right)))
    (zero_lt_one.trans_le (one_le_smallSetC hq m)) (region_small_neg_le hq hL hb hSU hS hr hr')

end SmallSets

/-- **(E), negative powers.** -/
theorem exists_region_small_neg_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) (m : ℕ) : ∃ C b : ℝ, 1 ≤ C ∧ 1 ≤ b ∧ ∀ {n t : ℕ} (α : Type) [Fintype α]
      [DecidableEq α] {U S : Finset (Fin n)}, (S ∩ U).Nonempty → S.card ≤ m → ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 512 →
        shiftRpow L (regionV q t α U) (-r) ≤
          C • (shiftRpow L (regionV q t α (U ∪ S)) (-r) * shiftRpow 1 (regionV q t α S) (b * r)) :=
  ⟨smallSetC q m, smallSetB q m, one_le_smallSetC (by omega) m, one_le_smallSetB q m,
    fun _ _ _ _ _ hSU hS _ hr hr' => region_small_neg_le (by omega) hL hb hSU hS hr hr'⟩

/-- **(E), positive powers.** -/
theorem exists_region_small_pos_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) (m : ℕ) : ∃ C b : ℝ, 1 ≤ C ∧ 1 ≤ b ∧ ∀ {n t : ℕ} (α : Type) [Fintype α]
      [DecidableEq α] {U S : Finset (Fin n)}, (S ∩ U).Nonempty → S.card ≤ m → ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 512 →
        shiftRpow L (regionV q t α (U ∪ S)) r * shiftRpow 1 (regionV q t α S) (-(b * r)) ≤
          C • shiftRpow L (regionV q t α U) r :=
  ⟨smallSetC q m, smallSetB q m, one_le_smallSetC (by omega) m, one_le_smallSetB q m,
    fun _ _ _ _ _ hSU hS _ hr hr' => region_small_pos_le (by omega) hL hb hSU hS hr hr'⟩

end StrongKDesign

end

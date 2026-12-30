import Designs.Weak.Relative.HigherMoments.EveryCircuit.SmallSets
import Designs.Weak.Relative.HigherMoments.OneCopy.OneGate

/-!
# Two waiting ends meet at a gate

In the proof for every fixed circuit, comparisons of pairs of sites are carried through the circuit. A gate `{x, y}`
between two waiting sites removes both from the comparisons. There are three cases: `x` and `y` are the two ends of one
comparison; `x` belongs to a comparison `{x, r}` that has to be bounded and `y` to one, `{y, r'}`, that is known to be
small; both comparisons are known to be small. In the last two cases a comparison of `r` with `r'` is left.

The sites need not be averaged, and the four sites `x`, `y`, `r`, `r'` are different.

## Main results

* **`gate_ends_eq`**: `P (L + V_{x,y})^r P = L^r P`.
* **`exists_end_middle_le`**: `P (L + V_{x,r})^τ (L + V_{y,r'})^(-s) P ≤ C (L + V_{r,r'})^τ P`, if `s ≥ c τ`. The
  exponent `τ` is kept.
* **`exists_middle_middle_le`**: `P (L + V_{x,r})^(-s) (L + V_{y,r'})^(-s) P ≤ C (L + V_{r,r'})^(-c s) P`.
* `gate_shiftRpow_neg_le`: the inequality for one gate and a region, for all exponents up to `1/512`.

**Proofs.** Let `W = {x, y, r, r'}`. Its Casimir operator commutes with all others here and with `P`.

*End and middle.* `V_{x,r} ≤ q⁸ V_W` replaces the first factor by `(L + V_W)^τ`. The inequality for one gate replaces
the second by `(L + V_S)^(-s) P` with `S = {x, y, r'}`. Then `region_small_pos_le` for `U = {r, r'}` and `S`, and `P`
commutes with `V_{r,r'}`.

*Middle and middle.* Call the left side `F`, and let `U = {x, y, r}` and `S = {x, y, r'}`. By the inequality for one
gate and `V ≥ 0`, `F ≤ 10 (1 + V_S)^(-s)` and, for every `p ≤ s`, `F ≤ 10 (L + V_U)^(-p)`. By `region_small_neg_le` the
last operator is at most `C (L + V_W)^(-p) (1 + V_S)^(b p)`. Take `p = s / b`. So `F` is bounded by the inverse of
`N = (1 + V_S)^s` and by `(L + V_W)^(-s/b) N`. As `F` and `N` commute with `V_W`, this gives `F ≤ C (L + V_W)^(-s/(2b))`
(`Rqc.le_sqrt_smul_shiftRpow_of_two_bounds`). Finally `V_{r,r'} ≤ q⁸ V_W`. (An inequality between logarithms alone would
not be enough, because the exponential function is not operator monotone.)
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsCLM shiftRpow)

/-- **Two ends of one comparison meet**: the factor becomes a number. -/
theorem gate_ends_eq {q : ℕ} {L : ℝ} (hL : 0 < L) {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    (x y : Fin n) (r : ℝ) :
    hsCLM (regionCE t 0 α {x, y}) * shiftRpow L (regionV q t α {x, y}) r * hsCLM (regionCE t 0 α {x, y}) =
      (L ^ r) • hsCLM (regionCE t 0 α {x, y}) :=
  Rqc.conj_shiftRpow_of_mul_eq_zero hL (isStarProjection_regionCE _) (regionV_nonneg _) (Rqc.clm_ext_vecE fun X => by
    rw [mul_apply_eq_comp, Rqc.hsCLM_vecE,
      regionV_vecE_eq_zero (siteTw_regionCE_subset_fix (α := α) t 0 (Finset.Subset.refl _) X), _root_.zero_apply]) r

/-! ## Sets of two, three and four sites -/

/-- The inclusions between the sets of sites in the two rules for four different sites. -/
theorem four_sites {ι : Type*} [DecidableEq ι] {x y r r' : ι} (h : [x, y, r, r'].Nodup) :
    y ∉ ({x, r} : Finset ι) ∧ x ∉ ({y, r'} : Finset ι) ∧ Disjoint ({x, r} : Finset ι) {y, r'} ∧
      Disjoint ({x, y} : Finset ι) {r, r'} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
    and_true] at h
  obtain ⟨⟨hxy, hxr, hxr'⟩, ⟨hyr, hyr'⟩, hrr'⟩ := h
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton,
    not_or]
  exact ⟨⟨Ne.symm hxy, hyr⟩, ⟨hxy, hxr'⟩, ⟨⟨hxy, hxr'⟩, Ne.symm hyr, hrr'⟩, ⟨hxr, hxr'⟩, hyr, hyr'⟩

section Unions

variable {ι : Type*} [DecidableEq ι] (x y r r' : ι)

theorem pair_xr_subset : ({x, r} : Finset ι) ⊆ {x, y, r, r'} := fun k => by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem pair_yr_subset : ({y, r'} : Finset ι) ⊆ {x, y, r, r'} := fun k => by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem pair_rr_subset : ({r, r'} : Finset ι) ⊆ {x, y, r, r'} := fun k => by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem pair_xy_subset : ({x, y} : Finset ι) ⊆ {x, y, r, r'} := fun k => by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem pair_xy_subset' : ({x, y} : Finset ι) ⊆ {x, y, r'} := fun k => by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem triple_subset : ({x, y, r'} : Finset ι) ⊆ {x, y, r, r'} := fun k => by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem pair_union_triple : ({r, r'} : Finset ι) ∪ {x, y, r'} = {x, y, r, r'} := by
  ext k
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem triple_union_triple : ({x, y, r} : Finset ι) ∪ {x, y, r'} = {x, y, r, r'} := by
  ext k
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem pair_union_gate : ({x, r} : Finset ι) ∪ {x, y} = {x, y, r} := by
  ext k
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem pair_union_gate' : ({y, r'} : Finset ι) ∪ {y, x} = {x, y, r'} := by
  ext k
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

end Unions

/-! ## One gate -/

section Meetings

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {L : ℝ} {S T : Finset (Fin n)} {x y : Fin n}

/-- **One gate at a region**, for all exponents up to `1/512`, with the factor `10`. -/
theorem gate_shiftRpow_neg_le (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hx : x ∈ S)
    (hy : y ∉ S) (hT : S ∪ {x, y} = T) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 512) :
    hsCLM (regionCE t 0 α {x, y}) * shiftRpow L (regionV q t α S) (-r) * hsCLM (regionCE t 0 α {x, y}) ≤
      (10 : ℝ) • (shiftRpow L (regionV q t α T) (-r) * hsCLM (regionCE t 0 α {x, y})) := by
  subst hT
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hE := isStarProjection_regionCE (q := q) (t := t) (α := α) ({x, y} : Finset (Fin n))
  have hEW : Commute (hsCLM (regionCE t 0 α {x, y})) (regionV q t α (S ∪ {x, y})) :=
    (commute_regionV_regionCE (Or.inl Finset.subset_union_right)).symm
  have h := Rqc.conj_shiftRpow_le_of_le hL0 hE (regionV_nonneg S) (regionV_nonneg _)
    (commute_regionV (Or.inl Finset.subset_union_left)) hEW (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
    (region_shiftRpow_mul_le hq hb hx hy) hr hr'
  refine h.trans (Rqc.smul_le_smul_of_le_of_nonneg ?_ (Commute.mul_nonneg
    (Rqc.zero_le_shiftRpow hL0 (regionV_nonneg _) _) hE.nonneg (Rqc.commute_shiftRpow hEW _).symm))
  have h1 : (1 : ℝ) ≤ (1 / 10 : ℝ) ^ (-(1 / 512) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by norm_num)
  calc _ ≤ ((1 / 10 : ℝ) ^ (-(1 / 512) : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 ((div_le_one (by norm_num)).2 hr')
    _ ≤ 10 := (Real.rpow_one _).trans_le tenth_rpow_le

/-- The average over the gate `{x, y}` commutes with the powers of the Casimir operator of a region that contains the
gate or is disjoint from it. -/
theorem commute_shiftRpow_regionCE (h : ({x, y} : Finset (Fin n)) ⊆ S ∨ Disjoint {x, y} S) (L a : ℝ) :
    Commute (shiftRpow L (regionV q t α S) a) (hsCLM (regionCE t 0 α {x, y})) :=
  (Rqc.commute_shiftRpow (commute_regionV_regionCE (h.imp_right Or.inr)).symm a).symm

/-- The bound for one gate, for an operator `M` that is at most the power of `L + V_S`, and without the average on the
right side. -/
theorem gate_shiftRpow_neg_le' (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hx : x ∈ S)
    (hy : y ∉ S) (hT : S ∪ {x, y} = T) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 512)
    {M : OpSpace n q t α →L[ℂ] OpSpace n q t α} (hM : M ≤ shiftRpow L (regionV q t α S) (-r)) :
    hsCLM (regionCE t 0 α {x, y}) * M * hsCLM (regionCE t 0 α {x, y}) ≤
      (10 : ℝ) • shiftRpow L (regionV q t α T) (-r) :=
  Rqc.conj_le_smul_of_le (by norm_num) (isStarProjection_regionCE _)
    (Rqc.zero_le_shiftRpow (zero_lt_one.trans_le hL) (regionV_nonneg T) (-r))
    (commute_shiftRpow_regionCE (Or.inl (hT ▸ Finset.subset_union_right)) L (-r)) hM
    (gate_shiftRpow_neg_le hq hL hb hx hy hT hr hr')

/-! ## Two comparisons that meet -/

variable {r r' : Fin n}

/-- **An end meets the middle of a path**, with given constants. -/
theorem end_middle_le (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (h : [x, y, r, r'].Nodup)
    {τ s : ℝ} (hτ : 0 ≤ τ) (hτs : smallSetB q 3 * τ ≤ s) (hs : s ≤ 1 / 512) :
    hsCLM (regionCE t 0 α {x, y}) * (shiftRpow L (regionV q t α {x, r}) τ *
        shiftRpow L (regionV q t α {y, r'}) (-s)) * hsCLM (regionCE t 0 α {x, y}) ≤
      ((q : ℝ) ^ (2 * 4) * 10 * smallSetC q 3) •
        (shiftRpow L (regionV q t α {r, r'}) τ * hsCLM (regionCE t 0 α {x, y})) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨-, hx, hd1, hd2⟩ := four_sites h
  have hB := one_le_smallSetB q 3
  have hτ1 : τ ≤ smallSetB q 3 * τ := le_mul_of_one_le_left hτ hB
  have hs0 : 0 ≤ s := hτ.trans (hτ1.trans hτs)
  have hτ2 : τ ≤ 1 / 512 := (hτ1.trans hτs).trans hs
  have h1 := shiftRpow_regionV_le_of_subset (q := q) (t := t) (α := α) hq hL0 (pair_xr_subset x y r r')
    Finset.card_le_four hτ (by linarith only [hτ2])
  have h2 := gate_shiftRpow_neg_le (t := t) (α := α) hq hL hb (Finset.mem_insert_self y {r'}) hx
    (pair_union_gate' x y r') hs0 hs
  rw [Finset.pair_comm y x] at h2
  have h3 := Rqc.shiftRpow_neg_le_shiftRpow_neg le_rfl hL (regionV_nonneg (q := q) (t := t) (α := α) {x, y, r'})
    (mul_nonneg (zero_le_one.trans hB) hτ) hτs
  have h4 := region_small_pos_le (t := t) (α := α) (U := {r, r'}) (S := {x, y, r'}) hq hL hb
    ⟨r', by simp⟩ Finset.card_le_three hτ hτ2
  rw [pair_union_triple] at h4
  exact Rqc.end_middle_aux (pow_nonneg (Nat.cast_nonneg q) _) (by norm_num) (isStarProjection_regionCE _)
    (Rqc.zero_le_shiftRpow hL0 (regionV_nonneg _) _) (Rqc.zero_le_shiftRpow hL0 (regionV_nonneg _) _) h1 h2 h3 h4
    (commute_shiftRpow_regionV (Or.inr (Or.inr hd1)) _ _ _ _)
    (commute_shiftRpow_regionV (Or.inr (Or.inl (pair_yr_subset x y r r'))) _ _ _ _)
    (commute_shiftRpow_regionV (Or.inr (Or.inl (triple_subset x y r r'))) _ _ _ _)
    (commute_shiftRpow_regionV (Or.inr (Or.inl (triple_subset x y r r'))) _ _ _ _)
    (commute_shiftRpow_regionCE (Or.inl (pair_xy_subset x y r r')) _ _)
    (commute_shiftRpow_regionCE (Or.inl (pair_xy_subset' x y r')) _ _)
    (commute_shiftRpow_regionCE (Or.inr hd2) _ _)

/-- The two bounds for a product `M` of negative powers, after the average over the gate between them. -/
theorem middle_middle_bounds (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1)
    (h : [x, y, r, r'].Nodup) {s p : ℝ} (hp0 : 0 ≤ p) (hps : smallSetB q 3 * p = s) (hs : s ≤ 1 / 512)
    {M : OpSpace n q t α →L[ℂ] OpSpace n q t α} (hM1 : M ≤ shiftRpow L (regionV q t α {x, r}) (-p))
    (hM2 : M ≤ shiftRpow L (regionV q t α {y, r'}) (-s)) :
    hsCLM (regionCE t 0 α {x, y}) * M * hsCLM (regionCE t 0 α {x, y}) ≤
        (10 : ℝ) • shiftRpow 1 (regionV q t α {x, y, r'}) (-s) ∧
      hsCLM (regionCE t 0 α {x, y}) * M * hsCLM (regionCE t 0 α {x, y}) ≤
        (10 * smallSetC q 3) • (shiftRpow L (regionV q t α {x, y, r, r'}) (-p) *
          shiftRpow 1 (regionV q t α {x, y, r'}) s) := by
  obtain ⟨hy, hx, -, -⟩ := four_sites h
  have hp1 : p ≤ s := by
    rw [← hps]
    exact le_mul_of_one_le_left hp0 (one_le_smallSetB q 3)
  constructor
  · have h3 := gate_shiftRpow_neg_le' hq hL hb (Finset.mem_insert_self y {r'}) hx (pair_union_gate' x y r')
      (hp0.trans hp1) hs hM2
    rw [Finset.pair_comm y x] at h3
    exact h3.trans (Rqc.real_smul_le_smul (by norm_num)
      (Rqc.shiftRpow_neg_le_shiftRpow_neg le_rfl hL (regionV_nonneg _) (hp0.trans hp1) le_rfl))
  · have h3 := gate_shiftRpow_neg_le' hq hL hb (Finset.mem_insert_self x {r}) hy (pair_union_gate x y r) hp0
      (hp1.trans hs) hM1
    have h4 := region_small_neg_le (t := t) (α := α) (U := {x, y, r}) (S := {x, y, r'}) hq hL hb
      ⟨x, by simp⟩ Finset.card_le_three hp0 (hp1.trans hs)
    rw [triple_union_triple, hps] at h4
    exact (h3.trans (Rqc.real_smul_le_smul (by norm_num) h4)).trans_eq (smul_smul _ _ _)

/-- The product of the two negative powers is nonnegative and at most each of the factors. -/
theorem mul_shiftRpow_neg_bounds (hL : 1 ≤ L) (h : Disjoint S T) {s p : ℝ} (hp0 : 0 ≤ p) (hps : p ≤ s) :
    0 ≤ shiftRpow L (regionV q t α S) (-s) * shiftRpow L (regionV q t α T) (-s) ∧
      shiftRpow L (regionV q t α S) (-s) * shiftRpow L (regionV q t α T) (-s) ≤ shiftRpow L (regionV q t α S) (-p) ∧
      shiftRpow L (regionV q t α S) (-s) * shiftRpow L (regionV q t α T) (-s) ≤
        shiftRpow L (regionV q t α T) (-s) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hc := commute_shiftRpow_regionV (q := q) (t := t) (α := α) (Or.inr (Or.inr h)) L L (-s) (-s)
  have h1 := Rqc.zero_le_shiftRpow hL0 (regionV_nonneg (q := q) (t := t) (α := α) S) (-s)
  have h2 := Rqc.zero_le_shiftRpow hL0 (regionV_nonneg (q := q) (t := t) (α := α) T) (-s)
  have h3 := Rqc.shiftRpow_neg_le_one hL (regionV_nonneg (q := q) (t := t) (α := α) S) (hp0.trans hps)
  have h4 := Rqc.shiftRpow_neg_le_one hL (regionV_nonneg (q := q) (t := t) (α := α) T) (hp0.trans hps)
  refine ⟨Commute.mul_nonneg h1 h2 hc, ?_, Rqc.mul_le_right_of_commute h3 h2 hc⟩
  rw [hc.eq]
  exact (Rqc.mul_le_right_of_commute h4 h1 hc.symm).trans
    (Rqc.shiftRpow_neg_le_shiftRpow_neg hL le_rfl (regionV_nonneg S) hp0 hps)

/-- **Two middle parts of a path meet**, with given constants. -/
theorem middle_middle_le (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (h : [x, y, r, r'].Nodup)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 512) :
    hsCLM (regionCE t 0 α {x, y}) * (shiftRpow L (regionV q t α {x, r}) (-s) *
        shiftRpow L (regionV q t α {y, r'}) (-s)) * hsCLM (regionCE t 0 α {x, y}) ≤
      (√(10 * (10 * smallSetC q 3)) * (q : ℝ) ^ (2 * 4)) •
        (shiftRpow L (regionV q t α {r, r'}) (-((2 * smallSetB q 3)⁻¹ * s)) * hsCLM (regionCE t 0 α {x, y})) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨-, -, hd1, hd2⟩ := four_sites h
  have hB := one_le_smallSetB q 3
  have hB0 : 0 < smallSetB q 3 := zero_lt_one.trans_le hB
  have hC0 : 0 ≤ smallSetC q 3 := zero_le_one.trans (one_le_smallSetC hq 3)
  obtain ⟨p, hp⟩ : ∃ p, p = s / smallSetB q 3 := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    exact div_nonneg hs0 hB0.le
  have hps : p ≤ s := by
    rw [hp]
    exact div_le_self hs0 hB
  have hBp : smallSetB q 3 * p = s := by
    rw [hp]
    exact mul_div_cancel₀ s hB0.ne'
  have hp2 : (2 * smallSetB q 3)⁻¹ * s = p / 2 := by
    rw [hp]
    field_simp
  rw [hp2]
  obtain ⟨hM0, hM1, hM2⟩ := mul_shiftRpow_neg_bounds (q := q) (t := t) (α := α) hL hd1 hp0 hps
  obtain ⟨h1, h2⟩ := middle_middle_bounds hq hL hb h hp0 hBp hs hM1 hM2
  have hV := regionV_nonneg (q := q) (t := t) (α := α) {x, y, r'}
  have cW : ∀ {S : Finset (Fin n)}, S ⊆ {x, y, r, r'} → ∀ L' a : ℝ,
      Commute (shiftRpow L' (regionV q t α S) a) (regionV q t α {x, y, r, r'}) := fun {S} hS L' a =>
    (Rqc.commute_shiftRpow (commute_regionV (Or.inr (Or.inl hS))) a).symm
  exact Rqc.middle_middle_aux hL0 (isStarProjection_regionCE _) hM0 (Rqc.zero_le_shiftRpow one_pos hV s)
    (regionV_nonneg _) (by rw [← Rqc.shiftRpow_add one_pos hV, add_neg_cancel, Rqc.shiftRpow_zero hV])
    (by rw [← Rqc.shiftRpow_add one_pos hV, neg_add_cancel, Rqc.shiftRpow_zero hV])
    (commute_regionV_regionCE (Or.inl (pair_xy_subset x y r r'))).symm
    ((cW (pair_xr_subset x y r r') _ _).mul_left (cW (pair_yr_subset x y r r') _ _))
    (cW (triple_subset x y r r') _ _) (by norm_num) (mul_nonneg (by norm_num) hC0) h1 h2
    (shiftRpow_regionV_neg_le_of_subset hq hL0 (pair_rr_subset x y r r') Finset.card_le_four
      (div_nonneg hp0 zero_le_two) (by linarith only [hp0, hps, hs]))
    (commute_shiftRpow_regionCE (Or.inr hd2) _ _)

end Meetings

/-- **An end meets the middle of a path.** -/
theorem exists_end_middle_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) :
    ∃ C c s₀ : ℝ, 1 ≤ C ∧ 1 ≤ c ∧ 0 < s₀ ∧ ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α] {x y r r' : Fin n},
      [x, y, r, r'].Nodup → ∀ τ s : ℝ, 0 ≤ τ → c * τ ≤ s → s ≤ s₀ →
        hsCLM (regionCE t 0 α {x, y}) * (shiftRpow L (regionV q t α {x, r}) τ *
            shiftRpow L (regionV q t α {y, r'}) (-s)) * hsCLM (regionCE t 0 α {x, y}) ≤
          C • (shiftRpow L (regionV q t α {r, r'}) τ * hsCLM (regionCE t 0 α {x, y})) :=
  ⟨(q : ℝ) ^ (2 * 4) * 10 * smallSetC q 3, smallSetB q 3, 1 / 512,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow_dim (by omega) 4) (by norm_num))
      (one_le_smallSetC (by omega) 3), one_le_smallSetB q 3, by norm_num,
    fun _ _ _ _ _ _ _ h _ _ hτ hτs hs => end_middle_le (by omega) hL hb h hτ hτs hs⟩

/-- **Two middle parts of a path meet.** The new exponent is a fixed fraction of the old one. -/
theorem exists_middle_middle_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) :
    ∃ C c s₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < s₀ ∧ ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
      {x y r r' : Fin n}, [x, y, r, r'].Nodup → ∀ s : ℝ, 0 ≤ s → s ≤ s₀ →
        hsCLM (regionCE t 0 α {x, y}) * (shiftRpow L (regionV q t α {x, r}) (-s) *
            shiftRpow L (regionV q t α {y, r'}) (-s)) * hsCLM (regionCE t 0 α {x, y}) ≤
          C • (shiftRpow L (regionV q t α {r, r'}) (-(c * s)) * hsCLM (regionCE t 0 α {x, y})) := by
  have hB := one_le_smallSetB q 3
  have hC := one_le_smallSetC (q := q) (by omega) 3
  exact ⟨√(10 * (10 * smallSetC q 3)) * (q : ℝ) ^ (2 * 4), (2 * smallSetB q 3)⁻¹, 1 / 512,
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 (by linarith only [hC])) (one_le_pow_dim (by omega) 4),
    inv_pos.2 (by linarith only [hB]), inv_le_one_of_one_le₀ (by linarith only [hB]), by norm_num,
    fun _ _ _ _ _ _ _ h _ hs0 hs => middle_middle_le (by omega) hL hb h hs0 hs⟩

end StrongKDesign

end

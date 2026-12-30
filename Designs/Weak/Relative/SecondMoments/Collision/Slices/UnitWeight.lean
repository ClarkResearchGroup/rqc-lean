import Designs.Weak.Relative.SecondMoments.Collision.MainSteps
import Designs.Weak.Relative.SecondMoments.Collision.Slices.UnitOrder

/-!
# The coefficients of a mixture of unit states

`exists_mixture_weight`: if single sites are rare in a mixture `f` of unit states, then after any schedule `f` differs
from the Haar density by at most a combination of the basis functions, at the labels that are all `+`, with coefficients
`G B ≥ 0`. For all sets `A 0, …, A (K-1)` that differ from `B` only on `Z`, `G B` is at most
`runCost q * ∏ j, E exp (δ cuts (F j) (A j)) * ζ^|Z|`, where the orders `F j` are independent with given laws, and `ζ > 1`
and `δ > 0` can be chosen as small as we like. The numbers `K`, `c`, `η` depend on `q`, `ζ`, `δ` only.

* `colourSum_majority_le`: for a fixed list of units, the sum over the colourings is at most `K₀ R^m ∏_S f_S`, with `m` the
  number of colour changes if every unit has the colour of the majority of its sites in `B`, and
  `f_S = x^a + Y x^(|S|-a)` for a unit with `a ≥ 1` sites in the minority. It is `colourSum_le` with `E = B`.
* `exists_partition_weight`: the average over the random order of `exists_unit_order`. The cost `exp (2 δ a)` of a unit
  with a minority is less than the gain from `f_S`. A single site of `Z` costs a constant.
* `exists_orders_weight`: the average over the mixture. The constant is paid by the probability `η` of a single site.
* `exists_mixture_weight`: the average over the orders of the sites.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

open MainSteps

variable {n : ℕ} {q : ℝ}

/-- The colour of the majority of the sites of `S` in `B`. -/
def majority (B S : Finset (Fin n)) : Bool := decide (S.card ≤ 2 * (S ∩ B).card)

theorem misfits_false_eq (B S : Finset (Fin n)) : misfits B S false = (S ∩ B).card := by
  have h : S.filter (fun i => i ∈ B) = S ∩ B := by
    ext i
    exact Finset.mem_filter.trans Finset.mem_inter.symm
  exact (PathWeight.misfits_false B S).trans (congrArg Finset.card h)

theorem misfits_add_misfits (B S : Finset (Fin n)) : misfits B S false + misfits B S true = S.card := by
  rw [PathWeight.misfits_false, PathWeight.misfits_true]
  exact Finset.card_filter_add_card_filter_not (s := S) (fun m => m ∈ B)

theorem misfits_add_not (B S : Finset (Fin n)) (c : Bool) : misfits B S c + misfits B S (!c) = S.card := by
  have h := misfits_add_misfits B S
  cases c
  · exact h
  · exact (Nat.add_comm (misfits B S true) (misfits B S false)).trans h

theorem two_mul_misfits_majority_le (B S : Finset (Fin n)) : 2 * misfits B S (majority B S) ≤ S.card := by
  have h1 := misfits_false_eq B S
  have h2 := misfits_add_misfits B S
  by_cases h : S.card ≤ 2 * (S ∩ B).card
  · have h3 : majority B S = true := decide_eq_true h
    rw [h3]
    omega
  · have h3 : majority B S = false := decide_eq_false h
    rw [h3]
    omega

/-- A set that is not empty has a site with the colour of the majority. -/
theorem exists_majority_site (B : Finset (Fin n)) {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∃ s ∈ S, decide (s ∈ B) = majority B S := by
  by_contra h
  have h1 : misfits B S (majority B S) = S.card := by
    unfold misfits
    refine congrArg Finset.card (Finset.filter_eq_self.2 fun i hi h2 => h ⟨i, hi, ?_⟩)
    exact bool_eq_of_iff _ _ (decide_eq_true_iff.trans h2)
  have h2 := two_mul_misfits_majority_le B S
  have h3 := Finset.card_pos.2 hS
  omega

/-- The cost per change of colour in `colourSum_le`, for `x = 1/q` and the cost `K₀` of a run. -/
def changeCost (q K₀ : ℝ) : ℝ := K₀ * (1 + K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2) ^ 2

/-- The factor of a unit whose sites are not all in `B` or all outside. -/
def minorityFactor (q K₀ : ℝ) (B S : Finset (Fin n)) : ℝ :=
  if misfits B S (majority B S) = 0 then 1
  else q⁻¹ ^ misfits B S (majority B S) +
    K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2 * q⁻¹ ^ (S.card - misfits B S (majority B S))

theorem one_le_changeCost {K₀ : ℝ} (hK₀ : 1 ≤ K₀) : 1 ≤ changeCost q K₀ := by
  have hY : 0 ≤ K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold changeCost
  exact one_le_mul_of_one_le_of_one_le hK₀ (one_le_pow₀ (by linarith only [hY]))

theorem minorityFactor_nonneg (hq : 1 < q) (K₀ : ℝ) (B S : Finset (Fin n)) : 0 ≤ minorityFactor q K₀ B S := by
  have h0 : 0 ≤ q⁻¹ := inv_nonneg.2 (by linarith only [hq])
  have hY : 0 ≤ K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold minorityFactor
  split_ifs
  · exact zero_le_one
  · exact add_nonneg (pow_nonneg h0 _) (mul_nonneg hY (pow_nonneg h0 _))

/-- The factor of a unit in `colourSum_le`, at a site with the colour of the majority. -/
theorem unitFactor_eq_minorityFactor (K₀ : ℝ) (B S : Finset (Fin n)) {s : Fin n}
    (hs : decide (s ∈ B) = majority B S) :
    unitFactor q⁻¹ (K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2) B B S s = minorityFactor q K₀ B S := by
  have hc := misfits_add_not B S (majority B S)
  have h2 : s ∈ B ↔ majority B S = true := by
    rw [← hs]
    exact decide_eq_true_iff.symm
  by_cases h0 : misfits B S (majority B S) = 0
  · have h1 : ∀ i ∈ S, (i ∈ B ↔ s ∈ B) ∧ (i ∈ B ↔ i ∈ B) := by
      intro i hi
      have h3 := h0
      unfold misfits at h3
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h3
      exact ⟨(not_not.1 (h3 hi)).trans h2.symm, Iff.rfl⟩
    have a1 : unitFactor q⁻¹ (K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2) B B S s = 1 := by
      unfold unitFactor
      exact ite_eq_left h1
    have a2 : minorityFactor q K₀ B S = 1 := by
      unfold minorityFactor
      exact ite_eq_left h0
    exact a1.trans a2.symm
  · have h1 : ¬∀ i ∈ S, (i ∈ B ↔ s ∈ B) ∧ (i ∈ B ↔ i ∈ B) := by
      intro h3
      refine h0 ?_
      unfold misfits
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hn
      exact hn ((h3 i hi).1.trans h2)
    have a1 : unitFactor q⁻¹ (K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2) B B S s =
        q⁻¹ ^ misfits B S (decide (s ∈ B)) +
          K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2 * q⁻¹ ^ misfits B S (!decide (s ∈ B)) := by
      unfold unitFactor
      exact ite_eq_right h1
    have a2 : minorityFactor q K₀ B S = q⁻¹ ^ misfits B S (majority B S) +
        K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2 * q⁻¹ ^ (S.card - misfits B S (majority B S)) := by
      unfold minorityFactor
      exact ite_eq_right h0
    have h4 : S.card - misfits B S (majority B S) = misfits B S (!majority B S) := by omega
    rw [a1, a2, hs, h4]

/-- A list of units, each with a site that has the colour of the majority. -/
theorem exists_majority_sites (B : Finset (Fin n)) (U : List (Finset (Fin n))) (hU : ∀ S ∈ U, S.Nonempty) :
    ∃ Q : List (Finset (Fin n) × Fin n), Q.map Prod.fst = U ∧
      ∀ u ∈ Q, u.2 ∈ u.1 ∧ decide (u.2 ∈ B) = majority B u.1 := by
  induction U with
  | nil =>
    refine ⟨[], rfl, fun u hu => ?_⟩
    cases hu
  | cons S U ih =>
    obtain ⟨Q, h1, h2⟩ := ih fun R hR => hU R (List.mem_cons_of_mem _ hR)
    obtain ⟨s, hs, hs2⟩ := exists_majority_site B (hU S (List.mem_cons_self ..))
    refine ⟨(S, s) :: Q, congrArg (List.cons S) h1, fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with h | h
    · rw [h]
      exact ⟨hs, hs2⟩
    · exact h2 u h

/-- The cuts along these sites are the changes of the majority. -/
theorem cuts_majority_sites (B : Finset (Fin n)) :
    ∀ Q : List (Finset (Fin n) × Fin n), (∀ u ∈ Q, decide (u.2 ∈ B) = majority B u.1) →
      cuts (Q.map Prod.snd) B = colourChanges (Q.map Prod.fst) (majority B)
  | [], _ => rfl
  | [_], _ => rfl
  | u :: v :: Q, h => by
    have ih := cuts_majority_sites B (v :: Q) fun w hw => h w (List.mem_cons_of_mem _ hw)
    have h1 := h u (List.mem_cons_self ..)
    have h2 := h v (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 : (if u.2 ∈ B ↔ v.2 ∈ B then 0 else 1 : ℕ) = if majority B u.1 = majority B v.1 then 0 else 1 := by
      rw [← h1, ← h2]
      simp only [decide_eq_decide]
    have e1 : cuts ((u :: v :: Q).map Prod.snd) B =
        (if u.2 ∈ B ↔ v.2 ∈ B then 0 else 1) + cuts ((v :: Q).map Prod.snd) B := rfl
    have e2 : colourChanges ((u :: v :: Q).map Prod.fst) (majority B) =
        (if majority B u.1 = majority B v.1 then 0 else 1) + colourChanges ((v :: Q).map Prod.fst) (majority B) := rfl
    rw [e1, e2, ih, h3]

/-- **The sum over the colourings of a list of units**, compared with the majority colours. -/
theorem colourSum_majority_le (hq : 2 ≤ q) {K₀ : ℝ} (hK₀ : 1 ≤ K₀) (P : Finpartition (univ : Finset (Fin n)))
    (B : Finset (Fin n)) {U : List (Finset (Fin n))} (hU : U.Nodup) (hUP : ∀ R, R ∈ U ↔ R ∈ P.parts) :
    pathWeight q K₀ U B ≤
      K₀ * changeCost q K₀ ^ colourChanges U (majority B) * ∏ S ∈ P.parts, minorityFactor q K₀ B S := by
  have hq1 : 1 < q := by linarith only [hq]
  have hx0 : 0 < q⁻¹ := inv_pos.2 (by linarith only [hq])
  have hx1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hK0 : 0 ≤ K₀ := zero_le_one.trans hK₀
  obtain ⟨hw, hxw⟩ := PathWeight.inv_one_sub_facts hx0 hx1
  obtain ⟨Q, hQ1, hQ2⟩ := exists_majority_sites B U fun S hS => part_nonempty ((hUP S).1 hS)
  have hN : ∑ i : Fin U.length, PathWeight.zcount (symmDiff B B) (U.get i) = 0 := by
    have h0 : symmDiff B B = (∅ : Finset (Fin n)) := by rw [symmDiff_self, Finset.bot_eq_empty]
    rw [h0]
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold PathWeight.zcount
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (Finset.notMem_empty j)
  have e0 : PathWeight.innerSum q K₀ B U ≤ q⁻¹⁻¹ ^ 0 * PathWeight.colourSum q⁻¹ K₀ B B U :=
    PathWeight.innerSum_le hx0.le le_rfl hx0 hx1 hK0 B B U hN
  have e1 : pathWeight q K₀ U B ≤ q⁻¹⁻¹ ^ 0 * PathWeight.colourSum q⁻¹ K₀ B B U := e0
  rw [pow_zero, one_mul] at e1
  have e2 := PathWeight.colourSum_le hx0 hx1 hK₀ hw hxw B B Q fun u hu => (hQ2 u hu).1
  have hcut : cuts (Q.map Prod.snd) B = colourChanges U (majority B) := by
    rw [cuts_majority_sites B Q fun u hu => (hQ2 u hu).2, hQ1]
  have hperm : U.Perm P.parts.toList :=
    (List.perm_ext_iff_of_nodup hU (Finset.nodup_toList _)).2 fun R => (hUP R).trans Finset.mem_toList.symm
  have hprod : (Q.map fun p => unitFactor q⁻¹ (K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2) B B p.1 p.2).prod =
      ∏ S ∈ P.parts, minorityFactor q K₀ B S := by
    have h1 : (Q.map fun p => unitFactor q⁻¹ (K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2) B B p.1 p.2) =
        Q.map (minorityFactor q K₀ B ∘ Prod.fst) :=
      List.map_congr_left fun u hu => unitFactor_eq_minorityFactor K₀ B u.1 (hQ2 u hu).2
    rw [h1, ← List.map_map, hQ1]
    exact ((hperm.map (minorityFactor q K₀ B)).prod_eq).trans (Finset.prod_map_toList _ _)
  rw [hQ1, hcut, hprod] at e2
  refine (e1.trans e2).trans (le_of_eq ?_)
  exact (mul_assoc _ _ _).symm

/-! ## Constants -/

private theorem exists_small_quotient (D : ℝ) {τ : ℝ} (hτ : 0 < τ) : ∃ K : ℕ, 0 < K ∧ D / (K : ℝ) ≤ τ := by
  obtain ⟨K, hK⟩ := exists_nat_ge (D / τ)
  refine ⟨K + 1, Nat.succ_pos K, ?_⟩
  have h1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos K)
  have h2 : D ≤ (K : ℝ) * τ := (div_le_iff₀ hτ).1 hK
  have h3 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := Nat.cast_succ K
  rw [div_le_iff₀ h1, h3]
  linarith only [h2, hτ]

private theorem exists_small_rate {ζ δ : ℝ} (hζ : 1 < ζ) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ δ ∧ Real.exp (2 * τ) ≤ ζ ∧ Real.exp (2 * τ) ≤ 3 / 2 := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = min ζ (3 / 2) := ⟨_, rfl⟩
  have hb1 : 1 < b := by
    rw [hb]
    exact lt_min hζ (by norm_num)
  have hbζ : b ≤ ζ := by
    rw [hb]
    exact min_le_left _ _
  have hb3 : b ≤ 3 / 2 := by
    rw [hb]
    exact min_le_right _ _
  have hlog : 0 < Real.log b := Real.log_pos hb1
  have h1 : Real.exp (2 * min δ (Real.log b / 2)) ≤ b := by
    have h2 : 2 * min δ (Real.log b / 2) ≤ Real.log b := by
      have h3 : min δ (Real.log b / 2) ≤ Real.log b / 2 := min_le_right _ _
      linarith only [h3]
    calc Real.exp (2 * min δ (Real.log b / 2)) ≤ Real.exp (Real.log b) := Real.exp_le_exp.2 h2
      _ = b := Real.exp_log (by linarith only [hb1])
  exact ⟨min δ (Real.log b / 2), lt_min hδ (by linarith only [hlog]), min_le_left _ _, h1.trans hbζ, h1.trans hb3⟩

private theorem minority_le_one {a x Y : ℝ} {m k N : ℕ} (ha : 1 ≤ a) (hx : 0 ≤ x) (hax : a * x ≤ 3 / 4) (hY : 0 ≤ Y)
    (hN : Y * (3 / 4 : ℝ) ^ N ≤ 1 / 4) (hm : 1 ≤ m) (hmk : m ≤ k) (hk : N ≤ k) :
    a ^ m * (x ^ m + Y * x ^ k) ≤ 1 := by
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hax0 : 0 ≤ a * x := mul_nonneg ha0 hx
  have h30 : (0 : ℝ) ≤ 3 / 4 := by norm_num
  have h31 : (3 / 4 : ℝ) ≤ 1 := by norm_num
  have h1 : a ^ m * x ^ m ≤ 3 / 4 :=
    calc a ^ m * x ^ m = (a * x) ^ m := (mul_pow a x m).symm
      _ ≤ (3 / 4 : ℝ) ^ m := pow_le_pow_left₀ hax0 hax m
      _ ≤ (3 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one h30 h31 hm
      _ = 3 / 4 := pow_one _
  have h2 : a ^ m * x ^ k ≤ (3 / 4 : ℝ) ^ N :=
    calc a ^ m * x ^ k ≤ a ^ k * x ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hmk) (pow_nonneg hx k)
      _ = (a * x) ^ k := (mul_pow a x k).symm
      _ ≤ (3 / 4 : ℝ) ^ k := pow_le_pow_left₀ hax0 hax k
      _ ≤ (3 / 4 : ℝ) ^ N := pow_le_pow_of_le_one h30 h31 hk
  have h3 : Y * (a ^ m * x ^ k) ≤ Y * (3 / 4 : ℝ) ^ N := mul_le_mul_of_nonneg_left h2 hY
  have h4 : a ^ m * (x ^ m + Y * x ^ k) = a ^ m * x ^ m + Y * (a ^ m * x ^ k) := by ring
  rw [h4]
  linarith only [h1, h3, hN]

/-- The factor of a unit with a minority pays for the bad portals of the unit. -/
theorem pow_mul_minorityFactor_le (hq : 2 ≤ q) {K₀ a : ℝ} {N c : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 3 / 2)
    (hN : K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2 * (3 / 4 : ℝ) ^ N ≤ 1 / 4) (hNc : 2 * N + 2 ≤ c) (B S : Finset (Fin n))
    (hS : S.card = 1 ∨ c ≤ S.card) : a ^ misfits B S (majority B S) * minorityFactor q K₀ B S ≤ 1 := by
  have h2 := two_mul_misfits_majority_le B S
  by_cases h0 : misfits B S (majority B S) = 0
  · have e : minorityFactor q K₀ B S = 1 := by
      unfold minorityFactor
      exact ite_eq_left h0
    exact le_of_eq (by rw [e, h0, pow_zero, mul_one])
  · have e : minorityFactor q K₀ B S = q⁻¹ ^ misfits B S (majority B S) +
        K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2 * q⁻¹ ^ (S.card - misfits B S (majority B S)) := by
      unfold minorityFactor
      exact ite_eq_right h0
    have hq0 : 0 < q := by linarith only [hq]
    have hx0 : 0 ≤ q⁻¹ := inv_nonneg.2 hq0.le
    have hx : q⁻¹ ≤ 1 / 2 := by
      have h3 : 2 * q⁻¹ ≤ q * q⁻¹ := mul_le_mul_of_nonneg_right hq hx0
      rw [mul_inv_cancel₀ hq0.ne'] at h3
      linarith only [h3]
    have hax : a * q⁻¹ ≤ 3 / 4 := by
      have h3 : a * q⁻¹ ≤ 3 / 2 * (1 / 2) := mul_le_mul ha2 hx hx0 (by norm_num)
      linarith only [h3]
    have hY : 0 ≤ K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have k1 : 1 ≤ misfits B S (majority B S) := Nat.one_le_iff_ne_zero.2 h0
    have k2 : misfits B S (majority B S) ≤ S.card - misfits B S (majority B S) := by omega
    have k3 : N ≤ S.card - misfits B S (majority B S) := by
      rcases hS with h | h
      · omega
      · omega
    rw [e]
    exact minority_le_one ha1 hx0 hax hY hN k1 k2 k3

/-- The exponent of `exists_unit_order`, split into its four parts. -/
private theorem exp_split {τ D k : ℝ} (h : τ * k = D) (C : ℝ) (z s m : ℕ) :
    Real.exp (τ * (C + 2 * (z : ℝ) + 2 * k * (s : ℝ) + 2 * (m : ℝ))) =
      Real.exp (τ * C) * Real.exp (2 * τ) ^ z * Real.exp (2 * D) ^ s * Real.exp (2 * τ) ^ m := by
  have e1 : Real.exp (2 * τ) ^ z = Real.exp ((z : ℝ) * (2 * τ)) := (Real.exp_nat_mul _ _).symm
  have e2 : Real.exp (2 * D) ^ s = Real.exp ((s : ℝ) * (2 * D)) := (Real.exp_nat_mul _ _).symm
  have e3 : Real.exp (2 * τ) ^ m = Real.exp ((m : ℝ) * (2 * τ)) := (Real.exp_nat_mul _ _).symm
  rw [e1, e2, e3, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine congrArg Real.exp ?_
  linear_combination (2 * (s : ℝ)) * h

private theorem collect_factors {K₀ p μ e e' b b' g am : ℝ} (hK : 0 ≤ K₀) (hp : 0 ≤ p) (h : μ ≤ e * b * g * am)
    (he0 : 0 ≤ e) (he : e ≤ e') (hb0 : 0 ≤ b) (hb : b ≤ b') (hg : 0 ≤ g) (ham : am * p ≤ 1) :
    K₀ * p * μ ≤ K₀ * e' * b' * g := by
  have h1 : p * μ ≤ p * (e * b * g * am) := mul_le_mul_of_nonneg_left h hp
  have h2 : p * (e * b * g * am) = e * b * g * (am * p) := by ring
  have h3 : e * b * g * (am * p) ≤ e * b * g := mul_le_of_le_one_right (mul_nonneg (mul_nonneg he0 hb0) hg) ham
  have h4 : e * b * g ≤ e' * b' * g :=
    mul_le_mul_of_nonneg_right (mul_le_mul he hb hb0 (he0.trans he)) hg
  have h5 : p * μ ≤ e' * b' * g := (h1.trans (le_of_eq h2)).trans (h3.trans h4)
  calc K₀ * p * μ = K₀ * (p * μ) := mul_assoc _ _ _
    _ ≤ K₀ * (e' * b' * g) := mul_le_mul_of_nonneg_left h5 hK
    _ = K₀ * e' * b' * g := by ring

/-! ## One partition -/

private theorem mean_mul_left {α : Type} (ℒ : ListLaw α) (k : ℝ) (f : List α → ℝ) :
    ℒ.mean (fun L => k * f L) = k * ℒ.mean f := by
  show ∑ l, ℒ.p l * (k * f (ℒ.list l)) = k * ∑ l, ℒ.p l * f (ℒ.list l)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _

/-- The cost of the single sites of `Z`. -/
theorem prod_siteFactor_zero (g : ℝ) (Z : Finset (Fin n)) (P : Finpartition (univ : Finset (Fin n))) :
    ∏ i, PathWeight.siteFactor 0 (g - 1) Z P i = g ^ (Z.filter fun z => {z} ∈ P.parts).card := by
  have h : ∀ i, PathWeight.siteFactor 0 (g - 1) Z P i =
      if i ∈ Z.filter (fun z => {z} ∈ P.parts) then g else 1 := by
    intro i
    unfold PathWeight.siteFactor
    by_cases h1 : i ∈ Z
    · by_cases h2 : {i} ∈ P.parts
      · have h3 : i ∈ Z.filter (fun z => {z} ∈ P.parts) := Finset.mem_filter.2 ⟨h1, h2⟩
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
        ring
      · have h3 : i ∉ Z.filter (fun z => {z} ∈ P.parts) := fun h4 => h2 (Finset.mem_filter.1 h4).2
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
        ring
    · have h3 : i ∉ Z.filter (fun z => {z} ∈ P.parts) := fun h4 => h1 (Finset.mem_filter.1 h4).1
      exact (ite_eq_right h1).trans (ite_eq_right h3).symm
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- With the set of all sites as a part there is only one unit. -/
theorem length_le_one_of_univ {P : Finpartition (univ : Finset (Fin n))} (h : (univ : Finset (Fin n)) ∈ P.parts)
    {U : List (Finset (Fin n))} (hU : U.Nodup) (hUP : ∀ R, R ∈ U ↔ R ∈ P.parts) : U.length ≤ 1 := by
  by_contra hlen
  have h0 : 0 < U.length := by omega
  have h1 : 1 < U.length := by omega
  have hall : ∀ i : Fin U.length, U.get i = univ := by
    intro i
    have hi : U.get i ∈ P.parts := (hUP _).1 (List.get_mem U i)
    obtain ⟨x, hx⟩ := part_nonempty hi
    exact part_eq hi h hx (Finset.mem_univ x)
  have h2 : (⟨0, h0⟩ : Fin U.length) = ⟨1, h1⟩ :=
    List.nodup_iff_injective_get.1 hU ((hall ⟨0, h0⟩).trans (hall ⟨1, h1⟩).symm)
  have h3 : (0 : ℕ) = 1 := congrArg Fin.val h2
  exact absurd h3 (by decide)

/-- The product over the units of the cost of the misfits and the factor of the minority colour is at most one. -/
private theorem pow_sum_mul_prod_le (hq : 2 ≤ q) {K₀ a : ℝ} {N c : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 3 / 2)
    (hN : K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2 * (3 / 4 : ℝ) ^ N ≤ 1 / 4) (hNc : 2 * N + 2 ≤ c) (B : Finset (Fin n))
    (P : Finpartition (univ : Finset (Fin n))) (hP : ∀ S ∈ P.parts, S.card = 1 ∨ c ≤ S.card) :
    a ^ (∑ S ∈ P.parts, misfits B S (majority B S)) * ∏ S ∈ P.parts, minorityFactor q K₀ B S ≤ 1 := by
  have hq1 : 1 < q := by linarith only [hq]
  have ha0 : 0 ≤ a := zero_le_one.trans ha1
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_one₀ (fun S _ => ?_) fun S hS => ?_
  · exact mul_nonneg (pow_nonneg ha0 _) (minorityFactor_nonneg hq1 K₀ B S)
  · exact pow_mul_minorityFactor_le hq ha1 ha2 hN hNc B S (hP S hS)

/-- The last step of `exists_partition_weight`, for real numbers. -/
private theorem weight_close {K₀ ζ δ D τ₀ p M μ C : ℝ} {K z s m : ℕ} (hK : 0 < K)
    (hKτ : D / (K : ℝ) ≤ τ₀) (hτδ : τ₀ ≤ δ) (hτζ : Real.exp (2 * τ₀) ≤ ζ) (hC : 0 ≤ C) (hp0 : 0 ≤ p) (hK0 : 0 ≤ K₀)
    (h1 : μ ≤ K₀ * p * M)
    (h2 : M ≤ Real.exp (D / (K : ℝ) * (C + 2 * (z : ℝ) + 2 * (K : ℝ) * (s : ℝ) + 2 * (m : ℝ))))
    (h4 : Real.exp (2 * (D / (K : ℝ))) ^ m * p ≤ 1) :
    μ ≤ K₀ * Real.exp (δ * C) * ζ ^ z * Real.exp (2 * D) ^ s := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hτK : D / (K : ℝ) * (K : ℝ) = D := div_mul_cancel₀ _ hKne
  have e3 := h2.trans (le_of_eq (exp_split hτK C z s m))
  have ha0 : 0 ≤ Real.exp (2 * (D / (K : ℝ))) := (Real.exp_pos _).le
  have haτ : Real.exp (2 * (D / (K : ℝ))) ≤ Real.exp (2 * τ₀) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hKτ zero_le_two)
  have e5 : Real.exp (D / (K : ℝ) * C) ≤ Real.exp (δ * C) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hKτ.trans hτδ) hC)
  exact h1.trans (collect_factors hK0 hp0 e3 (Real.exp_pos _).le e5 (pow_nonneg ha0 _)
    (pow_le_pow_left₀ ha0 (haτ.trans hτζ) _) (pow_nonneg (Real.exp_pos _).le _) h4)

/-- **One partition.** The average over the random order of the units. `Q` is the cost of a single site of `Z`. -/
theorem exists_partition_weight (hq : 2 ≤ q) {K₀ ζ δ : ℝ} (hK₀ : 1 ≤ K₀) (hζ : 1 < ζ) (hδ : 0 < δ) :
    ∃ (K c : ℕ) (Q : ℝ), 0 < K ∧ K ≤ c ∧ 2 ≤ c ∧ 0 ≤ Q ∧ ∀ (n : ℕ) (F : Fin K → List (Fin n))
      (P : Finpartition (univ : Finset (Fin n))), 2 ≤ n → (∀ j, IsOrder (F j)) →
      (∀ R ∈ P.parts, R.card = 1 ∨ c ≤ R.card ∨ R = univ) →
      ∃ ℒ : ListLaw (Finset (Fin n)), (∀ l, (ℒ.list l).Nodup ∧ ∀ R, R ∈ ℒ.list l ↔ R ∈ P.parts) ∧
        ∀ B : Finset (Fin n), Transient B → ∀ (A : Fin K → Finset (Fin n)) (Z : Finset (Fin n)),
          (∀ j, symmDiff B (A j) ⊆ Z) →
          ℒ.mean (fun U => pathWeight q K₀ U B) ≤ K₀ * Real.exp (δ * ∑ j, (cuts (F j) (A j) : ℝ)) * ζ ^ Z.card *
            ∏ i, PathWeight.siteFactor 0 Q Z P i := by
  have hq1 : 1 < q := by linarith only [hq]
  have hK0 : 0 ≤ K₀ := zero_le_one.trans hK₀
  have hx0 : 0 < q⁻¹ := inv_pos.2 (by linarith only [hq])
  have hx1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  obtain ⟨hw, _⟩ := PathWeight.inv_one_sub_facts hx0 hx1
  have hR1 : 1 ≤ changeCost q K₀ := one_le_changeCost hK₀
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = changeCost q K₀ ^ 2 - 1 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact sub_nonneg.2 (one_le_pow₀ hR1)
  obtain ⟨τ₀, hτ0, hτδ, hτζ, hτ3⟩ := exists_small_rate hζ hδ
  obtain ⟨K, hK, hKτ⟩ := exists_small_quotient D hτ0
  have hY1 : 1 ≤ K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK₀) (one_le_pow₀ hw)
  have hY0 : 0 < K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2 := by linarith only [hY1]
  have hquarter : (0 : ℝ) < 1 / 4 := by norm_num
  have h34 : (3 / 4 : ℝ) < 1 := by norm_num
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hquarter hY0) h34
  have hN2 : K₀ ^ 2 * ((1 - q⁻¹)⁻¹) ^ 2 * (3 / 4 : ℝ) ^ N ≤ 1 / 4 := by
    have h := (lt_div_iff₀ hY0).1 hN
    rw [mul_comm]
    exact h.le
  have hg1 : 1 ≤ Real.exp (2 * D) := Real.one_le_exp (mul_nonneg zero_le_two hD0)
  refine ⟨K, K + (2 * N + 2), Real.exp (2 * D) - 1, hK, Nat.le_add_right _ _, by omega, sub_nonneg.2 hg1, ?_⟩
  intro n F P hn hF hP
  have hn1 : 1 ≤ n := by omega
  obtain ⟨ℒ, hℒ, hmean⟩ := exists_unit_order hn1 hK (Nat.le_add_right K (2 * N + 2)) hF P hP
  refine ⟨ℒ, hℒ, fun B _ A Z hAZ => ?_⟩
  rw [prod_siteFactor_zero (Real.exp (2 * D)) Z P]
  have hg0 : 0 ≤ Real.exp (2 * D) ^ (Z.filter fun z => {z} ∈ P.parts).card := pow_nonneg (Real.exp_pos _).le _
  have hζ0 : 0 ≤ ζ := by linarith only [hζ]
  by_cases huniv : (univ : Finset (Fin n)) ∈ P.parts
  · have h0 : ∀ l, pathWeight q K₀ (ℒ.list l) B = 0 := fun l =>
      PathWeight.innerSum_eq_zero q K₀ B (ℒ.list l) (length_le_one_of_univ huniv (hℒ l).1 (hℒ l).2)
    have h1 : ℒ.mean (fun U => pathWeight q K₀ U B) ≤ ℒ.mean (fun _ => 0) := ℒ.mean_mono fun l => (h0 l).le
    have h2 : ℒ.mean (fun _ => (0 : ℝ)) = 0 := ℒ.mean_const 0
    exact (h1.trans (le_of_eq h2)).trans
      (mul_nonneg (mul_nonneg (mul_nonneg hK0 (Real.exp_pos _).le) (pow_nonneg hζ0 _)) hg0)
  · have hP2 : ∀ S ∈ P.parts, S.card = 1 ∨ K + (2 * N + 2) ≤ S.card := by
      intro S hS
      rcases hP S hS with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at hS
        exact absurd hS huniv
    have hp0 : 0 ≤ ∏ S ∈ P.parts, minorityFactor q K₀ B S :=
      Finset.prod_nonneg fun S _ => minorityFactor_nonneg hq1 K₀ B S
    -- the majority colours for every order
    have e1 : ℒ.mean (fun U => pathWeight q K₀ U B) ≤ K₀ * (∏ S ∈ P.parts, minorityFactor q K₀ B S) *
        ℒ.mean (fun U => changeCost q K₀ ^ colourChanges U (majority B)) := by
      have h1 : ∀ l, pathWeight q K₀ (ℒ.list l) B ≤ K₀ * (∏ S ∈ P.parts, minorityFactor q K₀ B S) *
          changeCost q K₀ ^ colourChanges (ℒ.list l) (majority B) := fun l =>
        (colourSum_majority_le hq hK₀ P B (hℒ l).1 (hℒ l).2).trans (le_of_eq (mul_right_comm _ _ _))
      have h2 : ℒ.mean (fun U => pathWeight q K₀ U B) ≤ ℒ.mean (fun U =>
          K₀ * (∏ S ∈ P.parts, minorityFactor q K₀ B S) * changeCost q K₀ ^ colourChanges U (majority B)) :=
        ℒ.mean_mono h1
      exact h2.trans (le_of_eq (mean_mul_left ℒ _ _))
    -- the average over the orders
    have hone : ∀ S ∈ P.parts, S.card = 1 → misfits B S (majority B S) = 0 := by
      intro S _ hS
      have h := two_mul_misfits_majority_le B S
      omega
    have e2 := hmean B Z A (majority B) (changeCost q K₀) hR1 hAZ hone
    have hM : ∑ S ∈ P.parts, (misfits B S (majority B S) : ℝ) =
        ((∑ S ∈ P.parts, misfits B S (majority B S) : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
    rw [← hD, hM] at e2
    have ha1 : 1 ≤ Real.exp (2 * (D / (K : ℝ))) :=
      Real.one_le_exp (mul_nonneg zero_le_two (div_nonneg hD0 (Nat.cast_nonneg K)))
    have ha2 : Real.exp (2 * (D / (K : ℝ))) ≤ 3 / 2 :=
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hKτ zero_le_two)).trans hτ3
    have e4 := pow_sum_mul_prod_le hq ha1 ha2 hN2 (Nat.le_add_left (2 * N + 2) K) B P hP2
    have hC : 0 ≤ ∑ j, (cuts (F j) (A j) : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
    exact weight_close hK hKτ hτδ hτζ hC hp0 hK0 e1 e2 e4

/-! ## Averages of the deviations -/

/-- An average of bounds of the same number. -/
private theorem le_mixture {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {x k : ℝ}
    (C : Ω → Finset (Fin n) → ℝ) (v : Finset (Fin n) → ℝ) (h : ∀ ω, x ≤ ∑ B, k * C ω B * v B) :
    x ≤ ∑ B, k * (∑ ω, w ω * C ω B) * v B :=
  calc x = ∑ ω, w ω * x := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ ω, w ω * ∑ B, k * C ω B * v B :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)
    _ = ∑ B, k * (∑ ω, w ω * C ω B) * v B := swap_sum w k C v

/-- The bound for a unit state, averaged over a random order of the units. -/
theorem abs_act_unitState_sub_le_mean (hq : 2 ≤ q) (T : List (Gate n)) (P : Finpartition (univ : Finset (Fin n)))
    (ξ : Finset (Fin n) → Bool) (ℒ : ListLaw (Finset (Fin n)))
    (hℒ : ∀ l, (ℒ.list l).Nodup ∧ ∀ R, R ∈ ℒ.list l ↔ R ∈ P.parts) (a : Config n)
    (ha : parity a = ∏ R ∈ P.parts, spin (ξ R)) (b : Config n) :
    |act q T (unitState q P ξ) b - act q T (haarDensity q a) b| ≤
      ∑ B, 2 * kappaPow n q * ℒ.mean (fun U => pathWeight q (runCost q) U B) * plusValue q T B := by
  have h := le_mixture (Ω := ℒ.Λ) (k := 2 * kappaPow n q) ℒ.nonneg ℒ.sum_eq_one
    (fun l B => pathWeight q (runCost q) (ℒ.list l) B) (plusValue q T)
    fun l => abs_act_unitState_sub_le hq T P ξ (ℒ.list l) (hℒ l).1 (hℒ l).2 a ha b
  exact h

/-- The bound for a mixture of unit states, from bounds for the unit states with the parity of `a`. -/
theorem abs_act_mixture_sub_le_of (hq : 1 < q) (T : List (Gate n)) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    {P : Ω → Finpartition (univ : Finset (Fin n))} {ξ : Ω → Finset (Fin n) → Bool} (hw : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) {f : Config n → ℝ} (hf : ∀ x, f x = ∑ ω, w ω * unitState q (P ω) (ξ ω) x) {a : Config n}
    (hsupp : ∀ x, parity a ≠ parity x → f x = 0) (b : Config n) (C : Ω → Finset (Fin n) → ℝ)
    (hC : ∀ ω, parity a = ∏ R ∈ (P ω).parts, spin (ξ ω R) →
      |act q T (unitState q (P ω) (ξ ω)) b - act q T (haarDensity q a) b| ≤
        ∑ B, 2 * kappaPow n q * C ω B * plusValue q T B) :
    |act q T f b - act q T (haarDensity q a) b| ≤
      ∑ B, 2 * kappaPow n q * (∑ ω, w ω * C ω B) * plusValue q T B := by
  have e : f = fun x => ∑ ω, w ω * unitState q (P ω) (ξ ω) x := funext hf
  have e1 : act q T f b = ∑ ω, w ω * act q T (unitState q (P ω) (ξ ω)) b :=
    (congrArg (fun g : Config n → ℝ => act q T g b) e).trans
      (act_sum_apply T univ w (fun ω => unitState q (P ω) (ξ ω)) b)
  have e2 : ∑ ω, w ω * act q T (haarDensity q a) b = act q T (haarDensity q a) b := by
    rw [← Finset.sum_mul, hw1, one_mul]
  have e3 : act q T f b - act q T (haarDensity q a) b =
      ∑ ω, w ω * (act q T (unitState q (P ω) (ξ ω)) b - act q T (haarDensity q a) b) := by
    calc act q T f b - act q T (haarDensity q a) b
        = ∑ ω, w ω * act q T (unitState q (P ω) (ξ ω)) b - ∑ ω, w ω * act q T (haarDensity q a) b := by
          rw [e1, e2]
      _ = ∑ ω, (w ω * act q T (unitState q (P ω) (ξ ω)) b - w ω * act q T (haarDensity q a) b) := by
          rw [Finset.sum_sub_distrib]
      _ = ∑ ω, w ω * (act q T (unitState q (P ω) (ξ ω)) b - act q T (haarDensity q a) b) :=
          Finset.sum_congr rfl fun ω _ => (mul_sub _ _ _).symm
  have hterm : ∀ ω, |w ω * (act q T (unitState q (P ω) (ξ ω)) b - act q T (haarDensity q a) b)| ≤
      w ω * ∑ B, 2 * kappaPow n q * C ω B * plusValue q T B := by
    intro ω
    rcases (hw ω).eq_or_lt with h0 | h0
    · exact le_of_eq (by rw [← h0, zero_mul, zero_mul, abs_zero])
    · rw [abs_mul, abs_of_nonneg (hw ω)]
      exact mul_le_mul_of_nonneg_left (hC ω (parity_of_mixture hq hw hf hsupp h0)) (hw ω)
  rw [e3]
  calc |∑ ω, w ω * (act q T (unitState q (P ω) (ξ ω)) b - act q T (haarDensity q a) b)|
      ≤ ∑ ω, |w ω * (act q T (unitState q (P ω) (ξ ω)) b - act q T (haarDensity q a) b)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, w ω * ∑ B, 2 * kappaPow n q * C ω B * plusValue q T B := Finset.sum_le_sum fun ω _ => hterm ω
    _ = ∑ B, 2 * kappaPow n q * (∑ ω, w ω * C ω B) * plusValue q T B :=
        swap_sum w (2 * kappaPow n q) C (plusValue q T)

theorem pathWeight_of_not_transient (q K₀ : ℝ) (U : List (Finset (Fin n))) {B : Finset (Fin n)}
    (hB : ¬Transient B) : pathWeight q K₀ U B = 0 := by
  by_cases h1 : B = ∅
  · rw [h1]
    exact pathWeight_empty q K₀ U
  · have h2 : B = univ := by
      by_contra h2
      exact hB ⟨h1, h2⟩
    rw [h2]
    exact pathWeight_univ q K₀ U

private theorem exists_half_charge {ζ : ℝ} (hζ : 1 < ζ) : ∃ y : ℝ, 1 < y ∧ y * y ≤ ζ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min 1 ((ζ - 1) / 3) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min one_pos (by linarith only [hζ])
  have ht1 : t ≤ 1 := by
    rw [ht]
    exact min_le_left _ _
  have ht2 : t ≤ (ζ - 1) / 3 := by
    rw [ht]
    exact min_le_right _ _
  have h1 : t * t ≤ 1 * t := mul_le_mul_of_nonneg_right ht1 ht0.le
  have h2 : (1 + t) * (1 + t) = 1 + 2 * t + t * t := by ring
  refine ⟨1 + t, by linarith only [ht0], ?_⟩
  rw [h2]
  linarith only [h1, ht2]

/-- **The mixture**, for fixed orders of the sites. -/
theorem exists_orders_weight (hq : 2 ≤ q) {ζ δ : ℝ} (hζ : 1 < ζ) (hδ : 0 < δ) :
    ∃ (K c : ℕ) (η : ℝ), 0 < η ∧ ∀ (n : ℕ) (F : Fin K → List (Fin n)) (f : Config n → ℝ) (a : Config n), 2 ≤ n →
      (∀ j, IsOrder (F j)) → LooseRare q c η f → (∀ x, parity a ≠ parity x → f x = 0) →
      ∃ G : Finset (Fin n) → ℝ, (∀ B, 0 ≤ G B) ∧ (∀ B, ¬Transient B → G B = 0) ∧
        (∀ B, Transient B → ∀ (A : Fin K → Finset (Fin n)) (Z : Finset (Fin n)), (∀ j, symmDiff B (A j) ⊆ Z) →
          G B ≤ runCost q * Real.exp (δ * ∑ j, (cuts (F j) (A j) : ℝ)) * ζ ^ Z.card) ∧
        ∀ (S : List (Gate n)) (b : Config n), |act q S f b - act q S (haarDensity q a) b| ≤
          ∑ B, 2 * kappaPow n q * G B * plusValue q S B := by
  have hq1 : 1 < q := by linarith only [hq]
  have hK₀ : 1 ≤ runCost q := one_le_runCost hq1
  have hK0 : 0 ≤ runCost q := zero_le_one.trans hK₀
  obtain ⟨y, hy1, hy2⟩ := exists_half_charge hζ
  have hy0 : 0 ≤ y := by linarith only [hy1]
  obtain ⟨K, c, Q, _, _, _, hQ, hpart⟩ := exists_partition_weight hq hK₀ hy1 hδ
  have hQ1 : 0 < Q + 1 := by linarith only [hQ]
  have hη : 0 < (y - 1) / (Q + 1) := div_pos (by linarith only [hy1]) hQ1
  have hQη : (1 + 0) * (1 + Q * ((y - 1) / (Q + 1))) ≤ y := by
    have h1 : (y - 1) / (Q + 1) * (Q + 1) = y - 1 := div_mul_cancel₀ _ hQ1.ne'
    have h2 : (1 + 0) * (1 + Q * ((y - 1) / (Q + 1))) =
        1 + ((y - 1) / (Q + 1) * (Q + 1) - (y - 1) / (Q + 1)) := by ring
    rw [h2, h1]
    linarith only [hη]
  refine ⟨K, c, (y - 1) / (Q + 1), hη, fun n F f a hn hF hloose hsupp => ?_⟩
  obtain ⟨Ω, instΩ, W, P, ξ, hW, hW1, hf, hP, hrare⟩ := hloose
  have hlaw := fun ω => hpart n F (P ω) hn hF (hP ω)
  choose ℒ hℒ hbound using hlaw
  refine ⟨fun B => ∑ ω, W ω * (ℒ ω).mean (fun U => pathWeight q (runCost q) U B), ?_, ?_, ?_, ?_⟩
  · intro B
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (hW ω)
      ((ℒ ω).mean_nonneg fun l => pathWeight_nonneg hq1 hK0 ((ℒ ω).list l) B)
  · intro B hB
    refine Finset.sum_eq_zero fun ω _ => mul_eq_zero_of_right _ ?_
    exact Finset.sum_eq_zero fun l _ =>
      mul_eq_zero_of_right _ (pathWeight_of_not_transient q (runCost q) ((ℒ ω).list l) hB)
  · intro B hB A Z hAZ
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = runCost q * Real.exp (δ * ∑ j, (cuts (F j) (A j) : ℝ)) := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := by
      rw [hM]
      exact mul_nonneg hK0 (Real.exp_pos _).le
    have hyZ : 0 ≤ y ^ Z.card := pow_nonneg hy0 _
    have h1 : ∀ ω, W ω * (ℒ ω).mean (fun U => pathWeight q (runCost q) U B) ≤
        M * y ^ Z.card * (W ω * ∏ i, PathWeight.siteFactor 0 Q Z (P ω) i) := by
      intro ω
      have h2 := hbound ω B hB A Z hAZ
      rw [← hM] at h2
      exact (mul_le_mul_of_nonneg_left h2 (hW ω)).trans (le_of_eq (mul_left_comm _ _ _))
    have h2 : ∑ ω, W ω * ∏ i, PathWeight.siteFactor 0 Q Z (P ω) i ≤
        ((1 + 0) * (1 + Q * ((y - 1) / (Q + 1)))) ^ Z.card := PathWeight.sum_mixture_le le_rfl hQ W P hrare Z
    have h3 : 0 ≤ (1 + 0) * (1 + Q * ((y - 1) / (Q + 1))) := by
      have h4 : 0 ≤ Q * ((y - 1) / (Q + 1)) := mul_nonneg hQ hη.le
      linarith only [h4]
    have h5 : ∑ ω, W ω * ∏ i, PathWeight.siteFactor 0 Q Z (P ω) i ≤ y ^ Z.card :=
      h2.trans (pow_le_pow_left₀ h3 hQη _)
    have h6 : y ^ Z.card * y ^ Z.card ≤ ζ ^ Z.card := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hy0 hy0) hy2 _
    show ∑ ω, W ω * (ℒ ω).mean (fun U => pathWeight q (runCost q) U B) ≤ _
    rw [← hM]
    calc ∑ ω, W ω * (ℒ ω).mean (fun U => pathWeight q (runCost q) U B)
        ≤ ∑ ω, M * y ^ Z.card * (W ω * ∏ i, PathWeight.siteFactor 0 Q Z (P ω) i) :=
          Finset.sum_le_sum fun ω _ => h1 ω
      _ = M * y ^ Z.card * ∑ ω, W ω * ∏ i, PathWeight.siteFactor 0 Q Z (P ω) i := (Finset.mul_sum _ _ _).symm
      _ ≤ M * y ^ Z.card * y ^ Z.card := mul_le_mul_of_nonneg_left h5 (mul_nonneg hM0 hyZ)
      _ = M * (y ^ Z.card * y ^ Z.card) := mul_assoc _ _ _
      _ ≤ M * ζ ^ Z.card := mul_le_mul_of_nonneg_left h6 hM0
  · intro S b
    exact abs_act_mixture_sub_le_of hq1 S hW hW1 hf hsupp b
      (fun ω B => (ℒ ω).mean (fun U => pathWeight q (runCost q) U B))
      fun ω hpar => abs_act_unitState_sub_le_mean hq S (P ω) (ξ ω) (ℒ ω) (hℒ ω) a hpar b

/-! ## Independent orders -/

private theorem sum_prod_laws {K : ℕ} (ℒ : Fin K → ListLaw (Fin n)) (g : Fin K → List (Fin n) → ℝ) :
    ∑ l : (∀ j, (ℒ j).Λ), (∏ j, (ℒ j).p (l j)) * ∏ j, g j ((ℒ j).list (l j)) = ∏ j, (ℒ j).mean (g j) := by
  have h := Finset.prod_univ_sum (fun j : Fin K => (Finset.univ : Finset (ℒ j).Λ))
    (fun (j : Fin K) (l : (ℒ j).Λ) => (ℒ j).p l * g j ((ℒ j).list l))
  rw [Fintype.piFinset_univ] at h
  have h1 : ∏ j, (ℒ j).mean (g j) = ∏ j, ∑ l, (ℒ j).p l * g j ((ℒ j).list l) := rfl
  rw [h1]
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun l _ => Finset.prod_mul_distrib.symm

private theorem sum_prod_laws_one {K : ℕ} (ℒ : Fin K → ListLaw (Fin n)) :
    ∑ l : (∀ j, (ℒ j).Λ), ∏ j, (ℒ j).p (l j) = 1 := by
  have h := Finset.prod_univ_sum (fun j : Fin K => (Finset.univ : Finset (ℒ j).Λ))
    (fun (j : Fin K) (l : (ℒ j).Λ) => (ℒ j).p l)
  rw [Fintype.piFinset_univ] at h
  exact h.symm.trans (Finset.prod_eq_one fun j _ => (ℒ j).sum_eq_one)

/-- **The mixture**, for independent random orders of the sites. -/
theorem exists_mixture_weight (hq : 2 ≤ q) {ζ δ : ℝ} (hζ : 1 < ζ) (hδ : 0 < δ) :
    ∃ (K c : ℕ) (η : ℝ), 0 < η ∧ ∀ (n : ℕ) (ℒ : Fin K → ListLaw (Fin n)) (f : Config n → ℝ) (a : Config n), 2 ≤ n →
      (∀ j l, IsOrder ((ℒ j).list l)) → LooseRare q c η f → (∀ x, parity a ≠ parity x → f x = 0) →
      ∃ G : Finset (Fin n) → ℝ, (∀ B, 0 ≤ G B) ∧ (∀ B, ¬Transient B → G B = 0) ∧
        (∀ B, Transient B → ∀ (A : Fin K → Finset (Fin n)) (Z : Finset (Fin n)), (∀ j, symmDiff B (A j) ⊆ Z) →
          G B ≤ runCost q * (∏ j, (ℒ j).mean fun F => Real.exp (δ * (cuts F (A j) : ℝ))) * ζ ^ Z.card) ∧
        ∀ (S : List (Gate n)) (b : Config n), |act q S f b - act q S (haarDensity q a) b| ≤
          ∑ B, 2 * kappaPow n q * G B * plusValue q S B := by
  obtain ⟨K, c, η, hη, h⟩ := exists_orders_weight hq hζ hδ
  refine ⟨K, c, η, hη, fun n ℒ f a hn hF hloose hsupp => ?_⟩
  have hall := fun l : (∀ j, (ℒ j).Λ) =>
    h n (fun j => (ℒ j).list (l j)) f a hn (fun j => hF j (l j)) hloose hsupp
  choose G hG0 hGt hGb hGd using hall
  have hw : ∀ l : (∀ j, (ℒ j).Λ), 0 ≤ ∏ j, (ℒ j).p (l j) := fun l =>
    Finset.prod_nonneg fun j _ => (ℒ j).nonneg (l j)
  refine ⟨fun B => ∑ l : (∀ j, (ℒ j).Λ), (∏ j, (ℒ j).p (l j)) * G l B, ?_, ?_, ?_, ?_⟩
  · intro B
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hw l) (hG0 l B)
  · intro B hB
    exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (hGt l B hB)
  · intro B hB A Z hAZ
    have h1 : ∀ l : (∀ j, (ℒ j).Λ), (∏ j, (ℒ j).p (l j)) * G l B ≤ runCost q * ζ ^ Z.card *
        ((∏ j, (ℒ j).p (l j)) * ∏ j, Real.exp (δ * (cuts ((ℒ j).list (l j)) (A j) : ℝ))) := by
      intro l
      have h2 : G l B ≤ runCost q * Real.exp (δ * ∑ j, (cuts ((ℒ j).list (l j)) (A j) : ℝ)) * ζ ^ Z.card :=
        hGb l B hB A Z hAZ
      have h3 : Real.exp (δ * ∑ j, (cuts ((ℒ j).list (l j)) (A j) : ℝ)) =
          ∏ j, Real.exp (δ * (cuts ((ℒ j).list (l j)) (A j) : ℝ)) := by rw [Finset.mul_sum, Real.exp_sum]
      rw [h3] at h2
      refine (mul_le_mul_of_nonneg_left h2 (hw l)).trans (le_of_eq ?_)
      have key : ∀ r u v w : ℝ, w * (r * u * v) = r * v * (w * u) := fun r u v w => by ring
      exact key _ _ _ _
    show ∑ l : (∀ j, (ℒ j).Λ), (∏ j, (ℒ j).p (l j)) * G l B ≤ _
    calc ∑ l : (∀ j, (ℒ j).Λ), (∏ j, (ℒ j).p (l j)) * G l B
        ≤ ∑ l : (∀ j, (ℒ j).Λ), runCost q * ζ ^ Z.card *
            ((∏ j, (ℒ j).p (l j)) * ∏ j, Real.exp (δ * (cuts ((ℒ j).list (l j)) (A j) : ℝ))) :=
          Finset.sum_le_sum fun l _ => h1 l
      _ = runCost q * ζ ^ Z.card * ∑ l : (∀ j, (ℒ j).Λ),
            ((∏ j, (ℒ j).p (l j)) * ∏ j, Real.exp (δ * (cuts ((ℒ j).list (l j)) (A j) : ℝ))) :=
          (Finset.mul_sum _ _ _).symm
      _ = runCost q * ζ ^ Z.card * ∏ j, (ℒ j).mean fun F => Real.exp (δ * (cuts F (A j) : ℝ)) :=
          congrArg (fun t : ℝ => runCost q * ζ ^ Z.card * t)
            (sum_prod_laws ℒ fun j F => Real.exp (δ * (cuts F (A j) : ℝ)))
      _ = runCost q * (∏ j, (ℒ j).mean fun F => Real.exp (δ * (cuts F (A j) : ℝ))) * ζ ^ Z.card :=
          mul_right_comm _ _ _
  · intro S b
    exact le_mixture hw (sum_prod_laws_one ℒ) G (plusValue q S) fun l => hGd l S b

end BlockEquilibration.Collision

end

import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.TwoCopies.Criteria.RandomEdgeSameTypes
import Misc.Designs.Sharpenings.HubGraph.PolicyTools

/-!
# Random edges of a hub graph: the design property for given parameters

**`hubDesign`**: `HubDesign` from the statements of `Defs.lean`.

The set of the untouched sites is small if it has at most `ν √n` sites. The difference of the acceptance probabilities of the
circuit and of a Haar unitary is split into three parts (`abs_mean_sub_haar_le`).

* The untouched set is not small: Markov's inequality.
* The untouched set is a small set `Z`: the circuit is compared with the identity on `Z` and Haar on the other sites
  (`abs_exact_le`).
* The identity on the untouched set and Haar on the other sites, against Haar on all sites (`HideSame`, `HideMany`).
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

variable {n N m q : ℕ}

section Split

variable {α : Type} [Fintype α] [DecidableEq α]

/-! ## Acceptance probabilities and means -/

private theorem circAccQ_mem (Q₁ Q₂ : Query) (x : Experiment n q α) (S : List (Edge n)) :
    0 ≤ circAccQ Q₁ Q₂ x S ∧ circAccQ Q₁ Q₂ x S ≤ 1 :=
  integral_accept_circuit_mem Q₁ Q₂ x S.get

private theorem haarAccQ_mem (Q₁ Q₂ : Query) (x : Experiment n q α) :
    0 ≤ haarAccQ Q₁ Q₂ x ∧ haarAccQ Q₁ Q₂ x ≤ 1 :=
  integral_accept_haar_mem Q₁ Q₂ x

private theorem abs_sub_le_one {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : |a - b| ≤ 1 := by
  rw [abs_le]
  constructor
  · linarith only [ha.1, hb.2]
  · linarith only [ha.2, hb.1]

private theorem abs_mean_le (X : RandomSchedule n) {f g : List (Edge n) → ℝ} (h : ∀ S, |f S| ≤ g S) :
    |X.mean f| ≤ X.mean g := by
  have h1 := X.mean_mono fun S => (abs_le.1 (h S)).2
  have h2 := X.mean_mono fun S => (abs_le.1 (h S)).1
  have h3 : X.mean (fun S => -g S) = -X.mean g := by
    have h4 := X.mean_const_mul (-1) g
    have h5 : (fun S => -1 * g S) = fun S => -g S := funext fun S => by ring
    rw [h5] at h4
    rw [h4]
    ring
  rw [h3] at h2
  exact abs_le.2 ⟨h2, h1⟩

/-- The probability that the untouched set is `Z`. -/
private abbrev law (X : RandomSchedule n) (Z : Finset (Fin n)) : ℝ :=
  X.mean fun S => if untouched S = Z then 1 else 0

private theorem law_nonneg (X : RandomSchedule n) (Z : Finset (Fin n)) : 0 ≤ law X Z :=
  X.mean_nonneg fun S => by split_ifs <;> norm_num

private theorem sum_ite_single (A : Finset (Finset (Fin n))) (U : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    ∑ Z ∈ A, (if U = Z then f Z else 0) = if U ∈ A then f U else 0 := by
  by_cases h : U ∈ A
  · rw [ite_eq_left h]
    refine (Finset.sum_eq_single_of_mem U h fun Z _ hZ => ite_eq_right fun e : U = Z => hZ e.symm).trans ?_
    exact ite_eq_left (rfl : U = U)
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun Z hZ => ite_eq_right fun e : U = Z => h ?_
    rw [e]
    exact hZ

/-- A sum over the values of the untouched set is a mean. -/
private theorem sum_law_mul (X : RandomSchedule n) (A : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℝ) :
    ∑ Z ∈ A, law X Z * f Z = X.mean fun S => if untouched S ∈ A then f (untouched S) else 0 := by
  have h1 : ∀ Z ∈ A, law X Z * f Z = X.mean fun S => if untouched S = Z then f Z else 0 := by
    intro Z _
    have h2 : X.mean (fun S => f Z * (if untouched S = Z then 1 else 0)) = f Z * law X Z :=
      X.mean_const_mul (f Z) fun S => if untouched S = Z then 1 else 0
    rw [mul_comm (law X Z) (f Z), ← h2]
    refine congrArg X.mean (funext fun S => ?_)
    by_cases h : untouched S = Z
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have h3 : X.mean (fun S => ∑ Z ∈ A, if untouched S = Z then f Z else 0) =
      ∑ Z ∈ A, X.mean fun S => if untouched S = Z then f Z else 0 :=
    X.mean_sum A fun Z S => if untouched S = Z then f Z else 0
  rw [Finset.sum_congr rfl h1, ← h3]
  exact congrArg X.mean (funext fun S => sum_ite_single A (untouched S) f)

private theorem sum_law_mul_univ (X : RandomSchedule n) (f : Finset (Fin n) → ℝ) :
    ∑ Z, law X Z * f Z = X.mean fun S => f (untouched S) :=
  (sum_law_mul X univ f).trans (congrArg X.mean (funext fun S => ite_eq_left (mem_univ (untouched S))))

/-- The probabilities of the values of the untouched set in `A` add up to at most one. -/
private theorem sum_law_le (X : RandomSchedule n) (A : Finset (Finset (Fin n))) : ∑ Z ∈ A, law X Z ≤ 1 := by
  have h1 : X.mean (fun S => ∑ Z ∈ A, if untouched S = Z then (1 : ℝ) else 0) = ∑ Z ∈ A, law X Z :=
    X.mean_sum A fun Z S => if untouched S = Z then (1 : ℝ) else 0
  rw [← h1]
  refine (X.mean_mono (g := fun _ => 1) fun S => ?_).trans_eq (X.mean_const 1)
  refine (sum_ite_single A (untouched S) fun _ => 1).le.trans ?_
  split_ifs <;> norm_num

/-- **The split** by the set of the untouched sites. -/
private theorem mean_split (X : RandomSchedule n) (Q₁ Q₂ : Query) (x : Experiment n q α)
    (𝒢 : Finset (Finset (Fin n))) :
    X.mean (circAccQ Q₁ Q₂ x) - haarAccQ Q₁ Q₂ x =
      X.mean (fun S => if untouched S ∈ 𝒢 then 0 else circAccQ Q₁ Q₂ x S - haarAccQ Q₁ Q₂ x) +
        ∑ Z ∈ 𝒢, X.mean (fun S => if untouched S = Z then circAccQ Q₁ Q₂ x S - offAccQ Q₁ Q₂ x Z else 0) +
        ∑ Z ∈ 𝒢, law X Z * (offAccQ Q₁ Q₂ x Z - haarAccQ Q₁ Q₂ x) := by
  have h0 : ∑ Z ∈ 𝒢, law X Z * (offAccQ Q₁ Q₂ x Z - haarAccQ Q₁ Q₂ x) =
      X.mean fun S => if untouched S ∈ 𝒢 then offAccQ Q₁ Q₂ x (untouched S) - haarAccQ Q₁ Q₂ x else 0 :=
    sum_law_mul X 𝒢 fun Z => offAccQ Q₁ Q₂ x Z - haarAccQ Q₁ Q₂ x
  have h1 : X.mean (fun S => circAccQ Q₁ Q₂ x S - haarAccQ Q₁ Q₂ x) =
      X.mean (circAccQ Q₁ Q₂ x) - haarAccQ Q₁ Q₂ x :=
    (X.mean_sub (circAccQ Q₁ Q₂ x) fun _ => haarAccQ Q₁ Q₂ x).trans
      (congrArg (fun z => X.mean (circAccQ Q₁ Q₂ x) - z) (X.mean_const (haarAccQ Q₁ Q₂ x)))
  have h2 := X.mean_sum 𝒢 fun Z S => if untouched S = Z then circAccQ Q₁ Q₂ x S - offAccQ Q₁ Q₂ x Z else 0
  rw [h0, ← h1, ← h2, ← X.mean_add, ← X.mean_add]
  refine congrArg X.mean (funext fun S => ?_)
  have h3 : ∑ Z ∈ 𝒢, (if untouched S = Z then circAccQ Q₁ Q₂ x S - offAccQ Q₁ Q₂ x Z else 0) =
      if untouched S ∈ 𝒢 then circAccQ Q₁ Q₂ x S - offAccQ Q₁ Q₂ x (untouched S) else 0 :=
    sum_ite_single 𝒢 (untouched S) fun Z => circAccQ Q₁ Q₂ x S - offAccQ Q₁ Q₂ x Z
  change circAccQ Q₁ Q₂ x S - haarAccQ Q₁ Q₂ x =
    (if untouched S ∈ 𝒢 then 0 else circAccQ Q₁ Q₂ x S - haarAccQ Q₁ Q₂ x) +
      ∑ Z ∈ 𝒢, (if untouched S = Z then circAccQ Q₁ Q₂ x S - offAccQ Q₁ Q₂ x Z else 0) +
      (if untouched S ∈ 𝒢 then offAccQ Q₁ Q₂ x (untouched S) - haarAccQ Q₁ Q₂ x else 0)
  rw [h3]
  split_ifs <;> ring

/-! ## The three parts -/

/-- **The three parts.** `𝒢` is a set of possible untouched sets. Outside `𝒢` the difference is at most the probability. For
`Z ∈ 𝒢` the circuit is compared with the identity on `Z` and Haar on the other sites, and this with Haar on all sites. -/
theorem abs_mean_sub_haar_le (X : RandomSchedule n) (Q₁ Q₂ : Query) (x : Experiment n q α) (𝒢 : Finset (Finset (Fin n)))
    {a b c : ℝ} (h1 : X.mean (fun S => if untouched S ∈ 𝒢 then 0 else 1) ≤ a)
    (h2 : ∀ Z ∈ 𝒢, |X.mean (fun S => if untouched S = Z then circAccQ Q₁ Q₂ x S - offAccQ Q₁ Q₂ x Z else 0)| ≤
      b * X.mean fun S => if untouched S = Z then 1 else 0) (hb : 0 ≤ b)
    (h3 : |∑ Z ∈ 𝒢, X.mean (fun S => if untouched S = Z then 1 else 0) * (offAccQ Q₁ Q₂ x Z - haarAccQ Q₁ Q₂ x)| ≤ c) :
    X.advantage Q₁ Q₂ x ≤ a + b + c := by
  have p1 : |X.mean (fun S => if untouched S ∈ 𝒢 then 0 else circAccQ Q₁ Q₂ x S - haarAccQ Q₁ Q₂ x)| ≤ a := by
    refine (abs_mean_le X (g := fun S => if untouched S ∈ 𝒢 then 0 else 1) fun S => ?_).trans h1
    by_cases h : untouched S ∈ 𝒢
    · simp only [h, ↓reduceIte, abs_zero, le_refl]
    · simp only [h, ↓reduceIte]
      exact abs_sub_le_one (circAccQ_mem Q₁ Q₂ x S) (haarAccQ_mem Q₁ Q₂ x)
  have p2 : |∑ Z ∈ 𝒢, X.mean (fun S =>
      if untouched S = Z then circAccQ Q₁ Q₂ x S - offAccQ Q₁ Q₂ x Z else 0)| ≤ b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right hb (sum_law_le X 𝒢)
  have e : X.advantage Q₁ Q₂ x = |X.mean (circAccQ Q₁ Q₂ x) - haarAccQ Q₁ Q₂ x| := rfl
  rw [e, mean_split X Q₁ Q₂ x 𝒢]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p1 p2)) h3)

private theorem compl_map_siteOf (Z : Finset (Fin n)) : (univ.map (siteOf Z))ᶜ = Z := by
  ext k
  have h : k ∈ univ.map (siteOf Z) ↔ k ∉ Z := by
    rw [← exists_siteOf]
    simp
  rw [Finset.mem_compl, h, not_not]

/-- The conditioned schedule touches every site. -/
private theorem mean_condCover_miss (Y : RandomSchedule n) (h : 0 < coverMass Y) :
    (condCover Y h).mean (fun S => if untouched S = ∅ then 0 else 1) = 0 := by
  rw [mean_condCover]
  have b2 : (fun S : List (Edge n) => if untouched S = ∅ then (if untouched S = ∅ then (0 : ℝ) else 1) else 0) =
      fun _ => 0 := funext fun S => by split_ifs <;> rfl
  rw [b2, Y.mean_const, zero_div]

private theorem restrictW_nonneg {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (s : Fin N ↪ Fin n) (hm : 0 < massIn w s)
    (e : Edge N) : 0 ≤ restrictW w s e := div_nonneg (h0 _) hm.le

private theorem sum_restrictW (w : Edge n → ℝ) (s : Fin N ↪ Fin n) (hm : 0 < massIn w s) :
    ∑ e, restrictW w s e = 1 := by
  unfold restrictW
  rw [← Finset.sum_div]
  exact div_self hm.ne'

/-- **The untouched sites are exactly `Z`**: from a bound for the covering lists on the other sites. -/
theorem abs_exact_le (hL : ListRestrictionW) (Q₁ Q₂ : Query) (x : Experiment n q α) {T : ℕ} {w : Edge n → ℝ}
    (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (Z : Finset (Fin n)) (hm : 0 < massIn w (siteOf Z)) {b : ℝ}
    (h : ∀ (h0' : ∀ e, 0 ≤ restrictW w (siteOf Z) e) (h1' : ∑ e, restrictW w (siteOf Z) e = 1)
      (hc : 0 < coverMass (randomEdges (restrictW w (siteOf Z)) h0' h1' T)),
      |(condCover (randomEdges (restrictW w (siteOf Z)) h0' h1' T) hc).mean
        (fun S => circAccQ Q₁ Q₂ x (S.map (mapEdge (siteOf Z)))) - offAccQ Q₁ Q₂ x Z| ≤ b) :
    |(randomEdges w h0 h1 T).mean (fun S => if untouched S = Z then circAccQ Q₁ Q₂ x S - offAccQ Q₁ Q₂ x Z else 0)| ≤
      b * (randomEdges w h0 h1 T).mean fun S => if untouched S = Z then 1 else 0 := by
  have h0' := restrictW_nonneg h0 (siteOf Z) hm
  have h1' := sum_restrictW w (siteOf Z) hm
  have r1 := hL n (Zᶜ.card) T (siteOf Z) w h0 h1 h0' h1' hm fun S => circAccQ Q₁ Q₂ x S - offAccQ Q₁ Q₂ x Z
  have r2 := hL n (Zᶜ.card) T (siteOf Z) w h0 h1 h0' h1' hm fun _ => 1
  rw [compl_map_siteOf] at r1 r2
  rw [r1, r2]
  have hc0 : 0 ≤ massIn w (siteOf Z) ^ T := pow_nonneg hm.le T
  have hM : |(randomEdges (restrictW w (siteOf Z)) h0' h1' T).mean (fun S =>
      if untouched S = ∅ then circAccQ Q₁ Q₂ x (S.map (mapEdge (siteOf Z))) - offAccQ Q₁ Q₂ x Z else 0)| ≤
      b * coverMass (randomEdges (restrictW w (siteOf Z)) h0' h1' T) := by
    have hC := h h0' h1'
    generalize randomEdges (restrictW w (siteOf Z)) h0' h1' T = Y at hC ⊢
    have hY : 0 ≤ coverMass Y := Y.mean_nonneg fun S => by split_ifs <;> norm_num
    rcases hY.eq_or_lt with h2 | h2
    · rw [← h2, mul_zero]
      have h3 : ∀ S : List (Edge (Zᶜ.card)),
          |(if untouched S = ∅ then circAccQ Q₁ Q₂ x (S.map (mapEdge (siteOf Z))) - offAccQ Q₁ Q₂ x Z else 0)| ≤
            (1 + |offAccQ Q₁ Q₂ x Z|) * (if untouched S = ∅ then 1 else 0) := by
        intro S
        by_cases hS : untouched S = ∅
        · rw [ite_eq_left hS, ite_eq_left hS, mul_one]
          have h4 := circAccQ_mem Q₁ Q₂ x (S.map (mapEdge (siteOf Z)))
          have h5 := le_abs_self (offAccQ Q₁ Q₂ x Z)
          have h6 := neg_abs_le (offAccQ Q₁ Q₂ x Z)
          rw [abs_le]
          constructor
          · linarith only [h4.1, h5]
          · linarith only [h4.2, h6]
        · rw [ite_eq_right hS, ite_eq_right hS, abs_zero, mul_zero]
      have h5 : Y.mean (fun S => (1 + |offAccQ Q₁ Q₂ x Z|) * (if untouched S = ∅ then 1 else 0)) =
          (1 + |offAccQ Q₁ Q₂ x Z|) * coverMass Y :=
        Y.mean_const_mul (1 + |offAccQ Q₁ Q₂ x Z|) fun S => if untouched S = ∅ then 1 else 0
      rw [← h2, mul_zero] at h5
      exact (abs_mean_le Y h3).trans h5.le
    · have b3 := hC h2
      have b4 : (condCover Y h2).mean (fun S =>
          circAccQ Q₁ Q₂ x (S.map (mapEdge (siteOf Z))) - offAccQ Q₁ Q₂ x Z) =
          (condCover Y h2).mean (fun S => circAccQ Q₁ Q₂ x (S.map (mapEdge (siteOf Z)))) - offAccQ Q₁ Q₂ x Z :=
        ((condCover Y h2).mean_sub (fun S => circAccQ Q₁ Q₂ x (S.map (mapEdge (siteOf Z))))
          fun _ => offAccQ Q₁ Q₂ x Z).trans
          (congrArg (fun z => (condCover Y h2).mean (fun S => circAccQ Q₁ Q₂ x (S.map (mapEdge (siteOf Z)))) - z)
            ((condCover Y h2).mean_const (offAccQ Q₁ Q₂ x Z)))
      rw [← b4, mean_condCover, abs_div, abs_of_pos h2, div_le_iff₀ h2] at b3
      exact b3
  rw [abs_mul, abs_of_nonneg hc0]
  refine (mul_le_mul_of_nonneg_left hM hc0).trans (le_of_eq ?_)
  change _ = b * (_ * coverMass (randomEdges (restrictW w (siteOf Z)) h0' h1' T))
  ring

/-! ## The set of the untouched sites is small -/

/-- The sets with at most `M` sites. -/
private def smallSets (n : ℕ) (M : ℝ) : Finset (Finset (Fin n)) := univ.filter fun Z => (Z.card : ℝ) ≤ M

private theorem mem_smallSets {M : ℝ} {Z : Finset (Fin n)} : Z ∈ smallSets n M ↔ (Z.card : ℝ) ≤ M := by
  simp [smallSets]

/-- **Many untouched sites** are unlikely. -/
private theorem large_le (X : RandomSchedule n) {M a : ℝ} (hM : 0 < M)
    (h : X.mean (fun S => ((untouched S).card : ℝ)) ≤ a * M) :
    X.mean (fun S => if untouched S ∈ smallSets n M then 0 else 1) ≤ a := by
  have hM' : 0 ≤ M⁻¹ := (inv_pos.2 hM).le
  have h1 : X.mean (fun S => if untouched S ∈ smallSets n M then 0 else 1) ≤
      X.mean fun S => M⁻¹ * ((untouched S).card : ℝ) := by
    refine X.mean_mono fun S => ?_
    by_cases hS : untouched S ∈ smallSets n M
    · rw [ite_eq_left hS]
      exact mul_nonneg hM' (Nat.cast_nonneg _)
    · rw [ite_eq_right hS]
      have h2 : M < ((untouched S).card : ℝ) := not_le.1 fun h' => hS (mem_smallSets.2 h')
      exact (inv_mul_cancel₀ hM.ne').symm.le.trans (mul_le_mul_of_nonneg_left h2.le hM')
  have h3 : X.mean (fun S => M⁻¹ * ((untouched S).card : ℝ)) = M⁻¹ * X.mean fun S => ((untouched S).card : ℝ) :=
    X.mean_const_mul M⁻¹ fun S => ((untouched S).card : ℝ)
  have h4 : M⁻¹ * (a * M) = a := by
    rw [mul_comm a M, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
  exact h1.trans (h3.le.trans ((mul_le_mul_of_nonneg_left h hM').trans_eq h4))

/-- The number of the sites of a set is the sum over the blocks. -/
private theorem card_eq_sum_cell (blk : Fin n → Fin m) (Z : Finset (Fin n)) :
    Z.card = ∑ b, (Z ∩ cell blk b).card := by
  refine (Finset.card_eq_sum_card_fiberwise (s := Z) (f := blk) (t := univ) (fun _ _ => mem_univ _)).trans ?_
  refine Finset.sum_congr rfl fun b _ => congrArg Finset.card ?_
  ext x
  simp [cell]

/-! ## The untouched sites are hidden -/

/-- The law of the untouched set, restricted to the sets with at most `M` sites. -/
private def lawOf (X : RandomSchedule n) (M : ℝ) (Z : Finset (Fin n)) : ℝ :=
  if Z ∈ smallSets n M then law X Z else 0

private theorem lawOf_mem (X : RandomSchedule n) {M : ℝ} {Z : Finset (Fin n)} (h : Z ∈ smallSets n M) :
    lawOf X M Z = law X Z := by
  unfold lawOf
  exact ite_eq_left h

private theorem lawOf_notMem (X : RandomSchedule n) {M : ℝ} {Z : Finset (Fin n)} (h : Z ∉ smallSets n M) :
    lawOf X M Z = 0 := by
  unfold lawOf
  exact ite_eq_right h

private theorem lawOf_nonneg (X : RandomSchedule n) (M : ℝ) (Z : Finset (Fin n)) : 0 ≤ lawOf X M Z := by
  by_cases h : Z ∈ smallSets n M
  · rw [lawOf_mem X h]
    exact law_nonneg X Z
  · exact (lawOf_notMem X h).symm.le

private theorem lawOf_le (X : RandomSchedule n) (M : ℝ) (Z : Finset (Fin n)) : lawOf X M Z ≤ law X Z := by
  by_cases h : Z ∈ smallSets n M
  · exact (lawOf_mem X h).le
  · rw [lawOf_notMem X h]
    exact law_nonneg X Z

private theorem sum_lawOf_mul (X : RandomSchedule n) (M : ℝ) (f : Finset (Fin n) → ℝ) :
    ∑ Z, lawOf X M Z * f Z = ∑ Z ∈ smallSets n M, law X Z * f Z := by
  have h1 : ∑ Z ∈ smallSets n M, lawOf X M Z * f Z = ∑ Z, lawOf X M Z * f Z :=
    Finset.sum_subset (Finset.subset_univ _) fun Z _ h => by rw [lawOf_notMem X h, zero_mul]
  rw [← h1]
  exact Finset.sum_congr rfl fun Z hZ => by rw [lawOf_mem X hZ]

private theorem sum_lawOf_le (X : RandomSchedule n) (M : ℝ) : ∑ Z, lawOf X M Z ≤ 1 := by
  have h1 : ∑ Z ∈ smallSets n M, lawOf X M Z = ∑ Z, lawOf X M Z :=
    Finset.sum_subset (Finset.subset_univ _) fun Z _ h => lawOf_notMem X h
  rw [← h1]
  exact (Finset.sum_le_sum fun Z _ => lawOf_le X M Z).trans (sum_law_le X (smallSets n M))

/-- The overlap of two copies of the untouched set. -/
private theorem sum_overlap_le (X : RandomSchedule n) {M Q V : ℝ} (hQ : 1 ≤ Q)
    (hV : X.mean (fun S => X.mean fun S' => Q ^ (untouched S ∩ untouched S').card) ≤ 1 + V) :
    ∑ Z, ∑ Z', lawOf X M Z * lawOf X M Z' * (Q ^ (Z ∩ Z').card - 1) ≤ V := by
  have hF : ∀ Z Z' : Finset (Fin n), 0 ≤ Q ^ (Z ∩ Z').card - 1 := fun Z Z' => sub_nonneg.2 (one_le_pow₀ hQ)
  have h1 : ∀ Z Z' : Finset (Fin n), lawOf X M Z * lawOf X M Z' * (Q ^ (Z ∩ Z').card - 1) ≤
      law X Z * (law X Z' * (Q ^ (Z ∩ Z').card - 1)) := by
    intro Z Z'
    rw [mul_assoc]
    exact mul_le_mul (lawOf_le X M Z) (mul_le_mul_of_nonneg_right (lawOf_le X M Z') (hF Z Z'))
      (mul_nonneg (lawOf_nonneg X M Z') (hF Z Z')) (law_nonneg X Z)
  have h2 : ∀ Z : Finset (Fin n), ∑ Z', law X Z * (law X Z' * (Q ^ (Z ∩ Z').card - 1)) =
      law X Z * X.mean (fun S' => Q ^ (Z ∩ untouched S').card - 1) := by
    intro Z
    rw [← Finset.mul_sum]
    exact congrArg (fun z => law X Z * z) (sum_law_mul_univ X fun Z' => Q ^ (Z ∩ Z').card - 1)
  have h3 : ∑ Z, law X Z * X.mean (fun S' => Q ^ (Z ∩ untouched S').card - 1) =
      X.mean fun S => X.mean fun S' => Q ^ (untouched S ∩ untouched S').card - 1 :=
    sum_law_mul_univ X fun Z => X.mean fun S' => Q ^ (Z ∩ untouched S').card - 1
  have h4 : ∀ S : List (Edge n), X.mean (fun S' => Q ^ (untouched S ∩ untouched S').card - 1) =
      X.mean (fun S' => Q ^ (untouched S ∩ untouched S').card) - 1 := fun S =>
    (X.mean_sub (fun S' => Q ^ (untouched S ∩ untouched S').card) fun _ => 1).trans
      (congrArg (fun z => X.mean (fun S' => Q ^ (untouched S ∩ untouched S').card) - z) (X.mean_const 1))
  have h5 : X.mean (fun S => X.mean (fun S' => Q ^ (untouched S ∩ untouched S').card) - 1) =
      X.mean (fun S => X.mean fun S' => Q ^ (untouched S ∩ untouched S').card) - 1 :=
    (X.mean_sub (fun S => X.mean fun S' => Q ^ (untouched S ∩ untouched S').card) fun _ => 1).trans
      (congrArg (fun z => X.mean (fun S => X.mean fun S' => Q ^ (untouched S ∩ untouched S').card) - z)
        (X.mean_const 1))
  calc ∑ Z, ∑ Z', lawOf X M Z * lawOf X M Z' * (Q ^ (Z ∩ Z').card - 1)
      ≤ ∑ Z, ∑ Z', law X Z * (law X Z' * (Q ^ (Z ∩ Z').card - 1)) :=
        Finset.sum_le_sum fun Z _ => Finset.sum_le_sum fun Z' _ => h1 Z Z'
    _ = ∑ Z, law X Z * X.mean (fun S' => Q ^ (Z ∩ untouched S').card - 1) := Finset.sum_congr rfl fun Z _ => h2 Z
    _ = X.mean fun S => X.mean fun S' => Q ^ (untouched S ∩ untouched S').card - 1 := h3
    _ = X.mean fun S => X.mean (fun S' => Q ^ (untouched S ∩ untouched S').card) - 1 :=
        congrArg X.mean (funext h4)
    _ = X.mean (fun S => X.mean fun S' => Q ^ (untouched S ∩ untouched S').card) - 1 := h5
    _ ≤ V := by linarith only [hV]

/-- **The untouched sites are hidden**, two queries in the same direction. -/
private theorem hidden_same_le (hHs : HideSame) (hq : 2 ≤ q) (hn : 4 ≤ n) {Q₁ Q₂ : Query}
    (hQ : Q₁.forward = Q₂.forward) (X : RandomSchedule n) {M V : ℝ} (hM : 4 * M ≤ n)
    (hV : X.mean (fun S => X.mean fun S' => ((q : ℝ) ^ 4) ^ (untouched S ∩ untouched S').card) ≤ 1 + V)
    (x : Experiment n q α) :
    |∑ Z ∈ smallSets n M, law X Z * (offAccQ Q₁ Q₂ x Z - haarAccQ Q₁ Q₂ x)| ≤
      2 * ((q : ℝ)⁻¹) ^ (n / 2) + √(2 * V + (2 * V + 8) * ((q : ℝ)⁻¹) ^ (n / 2)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
  obtain ⟨F, hF1, hF2⟩ : ∃ F : Finset (Fin n) → Finset (Fin n), (∀ Z, Z ∈ smallSets n M → F Z = Z) ∧
      ∀ Z, Z ∉ smallSets n M → F Z = ∅ :=
    ⟨fun Z => if Z ∈ smallSets n M then Z else ∅, fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩
  have hZ : ∀ Z, 4 * (F Z).card ≤ n := by
    intro Z
    by_cases h : Z ∈ smallSets n M
    · rw [hF1 Z h]
      have h1 := mem_smallSets.1 h
      have h2 : (4 : ℝ) * (Z.card : ℝ) ≤ n := by linarith only [h1, hM]
      exact_mod_cast h2
    · rw [hF2 Z h, Finset.card_empty]
      omega
  have hVV : ∑ Z, ∑ W, lawOf X M Z * lawOf X M W * ((q : ℝ) ^ (4 * (F Z ∩ F W).card) - 1) ≤ V := by
    have e : ∀ Z W, lawOf X M Z * lawOf X M W * ((q : ℝ) ^ (4 * (F Z ∩ F W).card) - 1) =
        lawOf X M Z * lawOf X M W * (((q : ℝ) ^ 4) ^ (Z ∩ W).card - 1) := by
      intro Z W
      by_cases h1 : Z ∈ smallSets n M
      · by_cases h2 : W ∈ smallSets n M
        · rw [hF1 Z h1, hF1 W h2, pow_mul]
        · rw [lawOf_notMem X h2, mul_zero, zero_mul, zero_mul]
      · rw [lawOf_notMem X h1, zero_mul, zero_mul, zero_mul]
    exact (Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun W _ => e Z W).trans_le (sum_overlap_le X hq1 hV)
  have h := hHs n q Q₁ Q₂ hq hn hQ (Finset (Fin n)) (lawOf X M) F (lawOf_nonneg X M) (sum_lawOf_le X M) hZ V hVV α x
  have e : ∑ Z, lawOf X M Z * (offAccQ Q₁ Q₂ x (F Z) - haarAccQ Q₁ Q₂ x) =
      ∑ Z ∈ smallSets n M, law X Z * (offAccQ Q₁ Q₂ x Z - haarAccQ Q₁ Q₂ x) := by
    refine Eq.trans (Finset.sum_congr rfl fun Z _ => ?_)
      (sum_lawOf_mul X M fun Z => offAccQ Q₁ Q₂ x Z - haarAccQ Q₁ Q₂ x)
    by_cases h1 : Z ∈ smallSets n M
    · rw [hF1 Z h1]
    · rw [lawOf_notMem X h1, zero_mul, zero_mul]
  rw [e] at h
  exact h

/-- **The untouched sites are hidden**, two queries in opposite directions. -/
private theorem hidden_opposite_le {Q₁ Q₂ : Query} (X : RandomSchedule n) {M E : ℝ} (blk : Fin n → Fin m)
    (hX : ∀ Z Z' : Finset (Fin n), (∀ b, (Z ∩ cell blk b).card = (Z' ∩ cell blk b).card) → law X Z = law X Z')
    (x : Experiment n q α)
    (h : (∀ Z, 0 ≤ lawOf X M Z) → ∑ Z, lawOf X M Z ≤ 1 →
      (∀ Z Z' : Finset (Fin n), (∀ b, (Z ∩ cell blk b).card = (Z' ∩ cell blk b).card) → lawOf X M Z = lawOf X M Z') →
      (∀ Z, lawOf X M Z ≠ 0 → (Z.card : ℝ) ≤ M) →
      |∑ Z, lawOf X M Z * (offAccQ Q₁ Q₂ x Z - haarAccQ Q₁ Q₂ x)| ≤ E) :
    |∑ Z ∈ smallSets n M, law X Z * (offAccQ Q₁ Q₂ x Z - haarAccQ Q₁ Q₂ x)| ≤ E := by
  have e := sum_lawOf_mul X M fun Z => offAccQ Q₁ Q₂ x Z - haarAccQ Q₁ Q₂ x
  rw [← e]
  refine h (lawOf_nonneg X M) (sum_lawOf_le X M) (fun Z Z' hZ => ?_) fun Z hZ => ?_
  · have c2 : Z.card = Z'.card := by
      rw [card_eq_sum_cell blk Z, card_eq_sum_cell blk Z']
      exact Finset.sum_congr rfl fun b _ => hZ b
    have c3 : Z ∈ smallSets n M ↔ Z' ∈ smallSets n M := by
      rw [mem_smallSets, mem_smallSets, c2]
    by_cases h1 : Z ∈ smallSets n M
    · rw [lawOf_mem X h1, lawOf_mem X (c3.1 h1)]
      exact hX Z Z' hZ
    · rw [lawOf_notMem X h1, lawOf_notMem X fun h2 => h1 (c3.2 h2)]
  · by_contra h1
    exact hZ (lawOf_notMem X fun h2 => h1 (mem_smallSets.1 h2))

end Split

/-! ## Elementary bounds -/

/-- The gate count grows with the number of sites. -/
private theorem pairCount_le_of_le {Q η : ℝ} (hQ : 2 ≤ Q) (hη : 0 < η) {N n : ℕ} (hN : 1 ≤ N) (h : N ≤ n) :
    pairCount Q η N ≤ pairCount Q η n := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h' : (N : ℝ) ≤ n := by exact_mod_cast h
  have hQ2 : (4 : ℝ) ≤ Q ^ 2 := by nlinarith only [hQ]
  have hc : 0 ≤ (Q ^ 2 + 1) / (4 * (Q ^ 2 - 1)) :=
    div_nonneg (by linarith only [hQ2]) (by linarith only [hQ2])
  have h1 : (N : ℝ) * Real.log N ≤ n * Real.log n :=
    mul_le_mul h' (Real.log_le_log (by linarith only [hN']) h') (Real.log_nonneg hN') (Nat.cast_nonneg n)
  unfold pairCount
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hη])
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 hc

/-- The gate count is at least `(1 + η) (1/4) n log n`. -/
private theorem quarter_le_pairCount {Q η : ℝ} (hQ : 2 ≤ Q) (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n) :
    (1 + η) * (1 / 4 * (n * Real.log n)) ≤ pairCount Q η n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ2 : (4 : ℝ) ≤ Q ^ 2 := by nlinarith only [hQ]
  have hc : 1 / 4 ≤ (Q ^ 2 + 1) / (4 * (Q ^ 2 - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith only [hQ2])]
    linarith only [hQ2]
  have h1 : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg hn')
  have h2 := mul_le_mul_of_nonneg_right hc h1
  unfold pairCount
  refine mul_le_mul_of_nonneg_left (h2.trans_eq ?_) (by linarith only [hη])
  ring

/-- `ν √n ≤ κ n` for `n ≥ (ν/κ)²`. -/
private theorem sqrt_small {ν κ : ℝ} (hν : 0 < ν) (hκ : 0 < κ) {n : ℕ} (hn : (ν / κ) ^ 2 ≤ n) :
    ν * √(n : ℝ) ≤ κ * n := by
  have h1 : ν / κ ≤ √(n : ℝ) := (Real.le_sqrt' (div_pos hν hκ)).2 hn
  have h2 : ν ≤ √(n : ℝ) * κ := (div_le_iff₀ hκ).1 h1
  have h3 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  calc ν * √(n : ℝ) ≤ √(n : ℝ) * κ * √(n : ℝ) := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    _ = κ * (√(n : ℝ) * √(n : ℝ)) := by ring
    _ = κ * n := by rw [h3]

/-- `q^(-⌊n/2⌋)` is small for large `n`. -/
private theorem exists_pow_half_le (hq : 2 ≤ q) {ρ : ℝ} (hρ : 0 < ρ) : ∃ n₁ : ℕ, ∀ n, n₁ ≤ n →
    ((q : ℝ)⁻¹) ^ (n / 2) ≤ ρ := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have h0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.2 (by linarith only [hq'])
  have h1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq'
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hρ h1
  exact ⟨2 * k, fun n hn => (pow_le_pow_of_le_one h0 h1.le (by omega : k ≤ n / 2)).trans hk.le⟩

private theorem hiding_arith {E V r : ℝ} (hE : 0 < E) (hE1 : E ≤ 1) (hV : V ≤ E ^ 2 / 16) (hr0 : 0 ≤ r)
    (hr : r ≤ E ^ 2 / 80) : 2 * r + √(2 * V + (2 * V + 8) * r) ≤ E := by
  have h1 : E ^ 2 ≤ E := by nlinarith only [hE, hE1]
  have h2 : V ≤ 1 := by linarith only [hV, h1, hE1]
  have h3 : (2 * V + 8) * r ≤ 10 * r := mul_le_mul_of_nonneg_right (by linarith only [h2]) hr0
  have h4 : 2 * V + (2 * V + 8) * r ≤ (E / 2) ^ 2 := by
    have h5 : (E / 2) ^ 2 = E ^ 2 / 4 := by ring
    rw [h5]
    linarith only [h3, hV, hr]
  have h6 : √(2 * V + (2 * V + 8) * r) ≤ E / 2 :=
    (Real.sqrt_le_sqrt h4).trans_eq (Real.sqrt_sq (by linarith only [hE]))
  linarith only [h6, hr, h1, hE]

/-! ## Leaving out a small set -/

/-- The full graph is the restriction to all sites. -/
private theorem robust_full {κ ε₀ L c C δ₀ : ℝ} (hδ : 0 < δ₀) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {hub : Finset (Fin n)} {blk : Fin n → Fin m} (h1 : ∑ e, reW G e = 1) (h : IsRobust κ ε₀ L m c C δ₀ G hub blk) :
    GoodWeight c C ε₀ L blk (reW G) := by
  have h0 : ∀ b, ((cell blk b \ univ.map (Function.Embedding.refl (Fin n))).card : ℝ) ≤ δ₀ * (cell blk b).card := by
    intro b
    have h3 : cell blk b \ univ.map (Function.Embedding.refl (Fin n)) = ∅ := by
      ext x
      simp
    rw [h3, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hδ.le (Nat.cast_nonneg _)
  have h2 := (h.2.2.2 n (Function.Embedding.refl (Fin n)) h0).2
  have e : restrictW (reW G) (Function.Embedding.refl (Fin n)) = reW G := by
    funext e
    have h3 : massIn (reW G) (Function.Embedding.refl (Fin n)) = 1 := h1
    change reW G e / massIn (reW G) (Function.Embedding.refl (Fin n)) = reW G e
    rw [h3, div_one]
  rw [e] at h2
  exact h2

/-- The sites outside a set `Z` with at most `δ₀ c n` sites. -/
private theorem robust_siteOf {κ ε₀ L c C δ₀ : ℝ} (hδ : 0 < δ₀) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {hub : Finset (Fin n)} {blk : Fin n → Fin m} (h : IsRobust κ ε₀ L m c C δ₀ G hub blk) {Z : Finset (Fin n)}
    (hZ : (Z.card : ℝ) ≤ δ₀ * c * n) :
    0 < massIn (reW G) (siteOf Z) ∧
      GoodWeight c C ε₀ L (fun i => blk (siteOf Z i)) (restrictW (reW G) (siteOf Z)) := by
  refine h.2.2.2 (Zᶜ.card) (siteOf Z) fun b => ?_
  have h1 : cell blk b \ univ.map (siteOf Z) ⊆ Z := by
    intro x hx
    have h2 : x ∈ (univ.map (siteOf Z))ᶜ := Finset.mem_compl.2 (Finset.mem_sdiff.1 hx).2
    rw [compl_map_siteOf] at h2
    exact h2
  have h3 : ((cell blk b \ univ.map (siteOf Z)).card : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_le_card h1
  have h4 := mul_le_mul_of_nonneg_left (h.2.2.1 b) hδ.le
  linarith only [h3, hZ, h4]

/-- **The design property** for given parameters. -/
theorem hubDesign (hS : SuppCover) (hY : LabelCover) (hL : ListRestrictionW) (hRs : RestrictSame) (hRo : RestrictOpposite)
    (hHs : HideSame) (hHm : HideMany) (hM : UntouchedSmall) (hU : UntouchedLaw) : HubDesign := by
  intro q η ε hq hη hε
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4 : (1 : ℝ) ≤ (q : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hq'])
  have hε4 : 0 < ε / 4 := by linarith only [hε]
  -- `E` is the error allowed for each part
  obtain ⟨E, hE, hE1, hEε⟩ : ∃ E : ℝ, 0 < E ∧ E ≤ 1 ∧ E ≤ ε / 4 :=
    ⟨min 1 (ε / 4), lt_min one_pos hε4, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ε₁, L, hε₁, -, hL0, hS'⟩ := hS q η E hq hη hE
  obtain ⟨ε₂, hε₂, -, hY'⟩ := hY q η E hq hη hE
  obtain ⟨ε₃, hε₃, -, hM'⟩ := hM η hη
  refine ⟨min ε₁ (min ε₂ ε₃), L, lt_min hε₁ (lt_min hε₂ hε₃), hL0, ?_⟩
  intro m c C δ₀ κ ε₀ L' hc hδ hδ1 hε₀ hL'
  have e1 : ε₀ ≤ ε₁ := hε₀.trans (min_le_left _ _)
  have e2 : ε₀ ≤ ε₂ := hε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : ε₀ ≤ ε₃ := hε₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL1 : 0 ≤ L' := hL0.le.trans hL'
  obtain ⟨N₁, hN₁⟩ := hS' m c C hc
  obtain ⟨N₂, hN₂⟩ := hY' m c C hc
  obtain ⟨ν, hν, n₃, hn₃⟩ := hHm q m c E hq hc hE
  -- the mean number of untouched sites is at most `V √n`
  obtain ⟨V, hV0, hV1, hV2⟩ : ∃ V : ℝ, 0 < V ∧ V ≤ E * ν ∧ V ≤ E ^ 2 / 16 :=
    ⟨min (E * ν) (E ^ 2 / 16), lt_min (mul_pos hE hν) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨n₄, hn₄⟩ := hM' m c C ((q : ℝ) ^ 4) V hc hq4 hV0
  obtain ⟨n₅, hn₅⟩ := exists_pow_half_le hq (show 0 < E ^ 2 / 80 by positivity)
  obtain ⟨n₆, hn₆⟩ := exists_nat_ge ((ν / (δ₀ * c)) ^ 2)
  obtain ⟨n₇, hn₇⟩ := exists_nat_ge ((ν / (1 / 4)) ^ 2)
  refine ⟨4 + 2 * N₁ + 2 * N₂ + n₃ + n₄ + n₅ + n₆ + n₇, ?_⟩
  intro n T G _ hub blk h0 h1 hn hR hT
  have hn6 : (ν / (δ₀ * c)) ^ 2 ≤ n := hn₆.trans (by exact_mod_cast (show n₆ ≤ n by omega))
  have hn7 : (ν / (1 / 4)) ^ 2 ≤ n := hn₇.trans (by exact_mod_cast (show n₇ ≤ n by omega))
  have hG := robust_full hδ h1 hR
  have hG3 := hG.mono e3 hL1
  have hsmall := sqrt_small hν (mul_pos hδ hc) hn6
  have hsmall4 := sqrt_small hν (by norm_num : (0 : ℝ) < 1 / 4) hn7
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM0 : 0 < ν * √(n : ℝ) := mul_pos hν (Real.sqrt_pos.2 hn0)
  obtain ⟨m1, m2⟩ := hn₄ n T blk (reW G) h0 h1 (by omega) hG3
    ((quarter_le_pairCount hq' hη (by omega)).trans hT)
  refine (ApproxDesign.isStrongDesign_scheduleLaw_iff _ 2 ε).2 (sErrLe_randLaw_two_iff.2 fun Q₁ Q₂ α _ _ x => ?_)
  -- the untouched set is not small
  have p1 : (randomEdges (reW G) h0 h1 T).mean
      (fun S => if untouched S ∈ smallSets n (ν * √(n : ℝ)) then 0 else 1) ≤ E := by
    refine large_le _ hM0 (m1.trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hV1 (Real.sqrt_nonneg _)
  -- the untouched set is `Z`
  have p2 : ∀ Z ∈ smallSets n (ν * √(n : ℝ)), |(randomEdges (reW G) h0 h1 T).mean (fun S =>
      if untouched S = Z then circAccQ Q₁ Q₂ x S - offAccQ Q₁ Q₂ x Z else 0)| ≤
      E * (randomEdges (reW G) h0 h1 T).mean fun S => if untouched S = Z then 1 else 0 := by
    intro Z hZ
    have c0 := mem_smallSets.1 hZ
    obtain ⟨hm, hW⟩ := robust_siteOf hδ hR (c0.trans hsmall)
    have c1 : 4 * Z.card ≤ n := by
      have c2 : (4 : ℝ) * (Z.card : ℝ) ≤ n := by linarith only [c0, hsmall4]
      exact_mod_cast c2
    have c3 : Z.card + Zᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    have hT' : pairCount q η (Zᶜ.card) ≤ T := (pairCount_le_of_le hq' hη (by omega) (by omega)).trans hT
    refine abs_exact_le hL Q₁ Q₂ x h0 h1 Z hm fun h0' h1' hc' => ?_
    have c4 := mean_condCover_miss (randomEdges (restrictW (reW G) (siteOf Z)) h0' h1' T) hc'
    by_cases hQ : Q₁.forward = Q₂.forward
    · have c5 := hN₂ (Zᶜ.card) T (fun i => blk (siteOf Z i)) (restrictW (reW G) (siteOf Z)) h0' h1' (by omega)
        (hW.mono e2 hL1) hT' hc'
      exact hRs n q (Zᶜ.card) (siteOf Z) Q₁ Q₂ hq (by omega) hQ
        (condCover (randomEdges (restrictW (reW G) (siteOf Z)) h0' h1' T) hc') E c4
        (fun σ => (c5 σ).1) (fun σ => (c5 σ).2) α x
    · have c5 := hN₁ (Zᶜ.card) T (fun i => blk (siteOf Z i)) (restrictW (reW G) (siteOf Z)) h0' h1' (by omega)
        (hW.mono e1 hL') hT' hc' Q₂
      exact hRo n q (Zᶜ.card) (siteOf Z) Q₁ Q₂ hq (by omega) hQ
        (condCover (randomEdges (restrictW (reW G) (siteOf Z)) h0' h1' T) hc') E c4 c5 α x
  -- the untouched sites are hidden
  have p3 : |∑ Z ∈ smallSets n (ν * √(n : ℝ)),
      (randomEdges (reW G) h0 h1 T).mean (fun S => if untouched S = Z then 1 else 0) *
        (offAccQ Q₁ Q₂ x Z - haarAccQ Q₁ Q₂ x)| ≤ E := by
    by_cases hQ : Q₁.forward = Q₂.forward
    · exact (hidden_same_le hHs hq (by omega) hQ (randomEdges (reW G) h0 h1 T) (by linarith only [hsmall4]) m2 x).trans
        (hiding_arith hE hE1 hV2 (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg q)) _) (hn₅ n (by omega)))
    · exact hidden_opposite_le (randomEdges (reW G) h0 h1 T) blk (hU n m T blk (reW G) h0 h1 hG.blocks) x
        fun k1 k2 k3 k4 => hn₃ n blk Q₁ Q₂ (lawOf (randomEdges (reW G) h0 h1 T) (ν * √(n : ℝ))) (by omega)
          hR.2.2.1 hQ k1 k2 k3 k4 α x
  refine (abs_mean_sub_haar_le _ Q₁ Q₂ x (smallSets n (ν * √(n : ℝ))) p1 p2 hE.le p3).trans ?_
  linarith only [hEε, hε]

end StrongDesign.HubGraph

end

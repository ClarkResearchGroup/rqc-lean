import Misc.Designs.BlockEquilibration.RandomEdge.Algebra
import Batteries.Tactic.OpenPrivate
import Misc.Designs.Sharpenings.ColouringRateStatement
import Designs.Weak.Relative.SecondMoments.CriterionProof

/-!
# The colouring rate of a random block: proofs

Proofs of the statements of `Misc/Designs/Sharpenings/ColouringRateStatement.lean`.

## Main results

* `missProb_eq`: the probability that a block misses a random colouring of the parts of `l` is the mean of
  `2^(-merges l S)`.
* `missesRarely_of_le_colouringRate`, `le_colouringRate`: the supremum in the definition of the colouring rate is
  attained.
* `colouringRateLe`, `crossingRateLe`: `colouringRate/2 ≤ crossingRate ≤ 2.4 colouringRate`.
* `colouringCriterion`, `colouringCriterionQubit`: the relative-error criterion.
* `colouringRateConnected`, `connectedCriterion`, `connectedCriterionQubit`: blocks that always connect all sites.

## Proof of the criterion

The process on signed partitions is that of `Designs/Weak/Relative/SecondMoments/SignChain/JointBlocks.lean`, with the
potential `(1 + a)^(K-1)` in place of `(1+a)^K - 1 - a K`, `K` the number of parts. One fixed block that causes `d`
merges on `m` parts multiplies the potential by at most `(1 - t)^d`, `t = γ a/(1+a) ≤ 1/2` (`tilt_pow_le`). By Jensen's
inequality for `y ↦ y^p`, `1 - t = 2^(-p)`, and Bernoulli's inequality, `E (1 - t)^d ≤ (1 - α t)^(m-1)`
(`mean_pow_merges_le`). So one random block replaces `a` by `(1 - α γ) a` (`mean_powPot_le`). The untouched sites are
handled as on the main line, since the block satisfies `CrossesJointly (1 - 2^(-α))`.

This file uses private lemmas of `Designs/Weak/Relative/SecondMoments/CrossingRate.lean`,
`Designs/Weak/Relative/SecondMoments/SignChain/JointBlocks.lean`,
`Designs/Weak/Relative/SecondMoments/ChannelComparison.lean` and of
`Designs/Weak/Relative/SecondMoments/CriterionProof.lean` through `open private`.
-/

open private mergeList_eq_comp sum_powerset_disjoint from Designs.Weak.Relative.SecondMoments.CrossingRate
open private move_cases mergeList_le one_le_numLabels tilt tilt_append tilt_mono tilt_const_mul tilt_add tilt_h
  mean_tilt pPrime_nonneg mean_mul_const oneG oneG_le den_pos kernel_eq from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks
open private IsCPMap.smul isCPMap_sum isCPMap_mpMap mpMap_sub mpMap_smul mpMap_sum mean_kernel_parity
  from Designs.Weak.Relative.SecondMoments.ChannelComparison
open private channel_concat_append exists_split exp_sub_le exp_neg_le pPrime_pos from Designs.Weak.Relative.SecondMoments.CriterionProof

open Finset

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## The colouring identity -/

private theorem merges_nil (l : Fin n → Fin n) : merges l [] = 0 := Nat.sub_self _

private theorem merges_cons_same {l : Fin n → Fin n} {e : Edge n} (h : l e.1.1 = l e.1.2) (S : List (Edge n)) :
    merges l (e :: S) = merges l S := by
  have h1 : (fun i => if l i = l e.1.1 then l e.1.2 else l i) = l := by
    funext i
    split_ifs with h2
    · rw [h2, h]
    · rfl
  simp only [merges, mergeList, h1]

private theorem merges_cons_ne {l : Fin n → Fin n} {e : Edge n} (h : l e.1.1 ≠ l e.1.2) (S : List (Edge n)) :
    merges l (e :: S) = merges (fun i => if l i = l e.1.1 then l e.1.2 else l i) S + 1 := by
  set l' : Fin n → Fin n := fun i => if l i = l e.1.1 then l e.1.2 else l i with hl'
  have him : univ.image l' = (univ.image l).erase (l e.1.1) := by
    ext c
    simp only [mem_image, mem_univ, true_and, mem_erase, hl']
    constructor
    · rintro ⟨i, rfl⟩
      split_ifs with hi
      · exact ⟨h.symm, _, rfl⟩
      · exact ⟨hi, _, rfl⟩
    · rintro ⟨hc, i, rfl⟩
      exact ⟨i, by rw [ite_eq_right hc]⟩
  have h1 : numLabels l' + 1 = numLabels l := by
    unfold numLabels
    rw [him]
    exact card_erase_add_one (mem_image_of_mem _ (mem_univ _))
  have h2 := mergeList_le S l'
  change numLabels l - numLabels (mergeList S l') = numLabels l' - numLabels (mergeList S l') + 1
  omega

private theorem merges_eq_zero {l : Fin n → Fin n} : ∀ {S : List (Edge n)}, (∀ e ∈ S, l e.1.1 = l e.1.2) →
    merges l S = 0
  | [], _ => merges_nil l
  | e :: S, h => by
    rw [merges_cons_same (h e (by simp))]
    exact merges_eq_zero fun e' he' => h e' (by simp [he'])

open Classical in
/-- **Colouring identity for a fixed list.** Out of the `2^n` colourings of the labels, a fraction `2^(-merges l S)` is
constant along every gate of `S`. -/
theorem sum_colourings_eq : ∀ (S : List (Edge n)) (l : Fin n → Fin n),
    ∑ c : Fin n → Bool, (if ∃ e ∈ S, c (l e.1.1) ≠ c (l e.1.2) then (0 : ℝ) else 1) =
      2 ^ n * (1 / 2) ^ merges l S
  | [], l => by simp [merges_nil]
  | e :: S, l => by
    by_cases h : l e.1.1 = l e.1.2
    · rw [merges_cons_same h, ← sum_colourings_eq S l]
      refine sum_congr rfl fun c _ => ?_
      simp only [List.mem_cons, exists_eq_or_imp, h, ne_eq, not_true_eq_false, false_or]
    rw [merges_cons_ne h, pow_succ]
    set l' : Fin n → Fin n := fun i => if l i = l e.1.1 then l e.1.2 else l i with hl'
    have ih := sum_colourings_eq S l'
    set a := l e.1.1 with ha
    set b := l e.1.2 with hb
    set f : (Fin n → Bool) → ℝ := fun c => if ∃ e ∈ S, c (l' e.1.1) ≠ c (l' e.1.2) then 0 else 1 with hf
    have hl'a : ∀ i, l' i ≠ a := fun i => by
      simp only [hl']
      split_ifs with hi
      · exact Ne.symm h
      · exact hi
    -- change the colour of the label `a`, which is no longer in use
    set flip : (Fin n → Bool) → Fin n → Bool := fun c => Function.update c a (!c a) with hflip
    have hinv : Function.Involutive flip := fun c => by
      simp [hflip]
    have hff : ∀ c, f (flip c) = f c := fun c => by
      simp only [hf, hflip, Function.update_of_ne (hl'a _)]
    have hterm : ∀ c : Fin n → Bool,
        (if ∃ e' ∈ e :: S, c (l e'.1.1) ≠ c (l e'.1.2) then (0 : ℝ) else 1) = if c a = c b then f c else 0 := by
      intro c
      simp only [List.mem_cons, exists_eq_or_imp]
      by_cases hc : c a = c b
      · have hcl : ∀ i, c (l' i) = c (l i) := fun i => by
          simp only [hl']
          split_ifs with hi
          · rw [hi, hc]
          · rfl
        simp only [hf, hcl, ← ha, ← hb, hc, ne_eq, not_true_eq_false, false_or, ite_true]
      · rw [ite_eq_right hc, ite_eq_left]
        exact Or.inl hc
    have h1 : ∑ c, (if c a = c b then f c else 0) = ∑ c, (if c a = c b then 0 else f c) := by
      rw [← Equiv.sum_comp hinv.toPerm]
      refine sum_congr rfl fun c _ => ?_
      change (if flip c a = flip c b then f (flip c) else 0) = _
      rw [hff]
      simp only [hflip, Function.update_self, Function.update_of_ne (Ne.symm h)]
      cases c a <;> cases c b <;> simp
    have h2 : ∑ c, (if c a = c b then f c else 0) + ∑ c, (if c a = c b then 0 else f c) = ∑ c, f c := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun c _ => by split_ifs <;> simp
    simp only [hterm]
    linarith

/-- **Colouring identity.** Given the block, the random colouring is constant along every gate with probability
`2^(-merges l S)`. -/
theorem missProb_eq (B : RandomSchedule n) (l : Fin n → Fin n) :
    B.missProb l = B.mean fun S => (1 / 2 : ℝ) ^ merges l S := by
  unfold RandomSchedule.missProb
  rw [← B.mean_sum]
  simp only [sum_colourings_eq]
  rw [B.mean_const_mul]
  field_simp

/-! ## The supremum is attained -/

private theorem two_rpow_neg (x : ℝ) : (2 : ℝ) ^ (-x) = (1 / 2 : ℝ) ^ x := by
  rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

private theorem missProb_le_one (B : RandomSchedule n) (l : Fin n → Fin n) : B.missProb l ≤ 1 := by
  rw [missProb_eq]
  exact (B.mean_mono fun S => pow_le_one₀ (by norm_num) (by norm_num)).trans (B.mean_const 1).le

namespace RandomSchedule

/-- The condition is weaker for smaller `α`. -/
theorem MissesRarely.mono {α α' : ℝ} {B : RandomSchedule n} (hB : B.MissesRarely α) (h : α' ≤ α) :
    B.MissesRarely α' := fun l hm => by
  refine (hB l hm).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_))
  have : (2 : ℝ) ≤ ((univ.image l).card : ℝ) := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right h (by linarith)

/-- The colouring rate satisfies the condition that defines it. -/
theorem colouringRate_mem (B : RandomSchedule n) :
    0 ≤ B.colouringRate ∧ B.colouringRate ≤ 1 ∧ B.MissesRarely B.colouringRate := by
  have hclosed : IsClosed {α : ℝ | B.MissesRarely α} := by
    simp only [MissesRarely, Set.ofPred_forall]
    refine isClosed_iInter fun l => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const ((Real.continuous_const_rpow (by norm_num)).comp (by fun_prop))
  have hset : {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧ B.MissesRarely α} = Set.Icc 0 1 ∩ {α | B.MissesRarely α} := by
    ext α
    simp [and_assoc]
  have hc : IsCompact {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧ B.MissesRarely α} := hset ▸ isCompact_Icc.inter_right hclosed
  exact hc.sSup_mem ⟨0, le_rfl, zero_le_one, fun l _ => by simpa using missProb_le_one B l⟩

/-- The colouring rate is nonnegative. -/
theorem colouringRate_nonneg (B : RandomSchedule n) : 0 ≤ B.colouringRate := B.colouringRate_mem.1

/-- The colouring rate is at most one. -/
theorem colouringRate_le_one (B : RandomSchedule n) : B.colouringRate ≤ 1 := B.colouringRate_mem.2.1

/-- A block satisfies the condition for every `α` up to its colouring rate. -/
theorem missesRarely_of_le_colouringRate {α : ℝ} {B : RandomSchedule n} (h : α ≤ B.colouringRate) :
    B.MissesRarely α :=
  B.colouringRate_mem.2.2.mono h

/-- The colouring rate is at least every `α ∈ [0, 1]` that satisfies the condition. -/
theorem le_colouringRate {α : ℝ} {B : RandomSchedule n} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hB : B.MissesRarely α) :
    α ≤ B.colouringRate :=
  le_csSup ⟨1, fun _ h => h.2.1⟩ ⟨h0, h1, hB⟩

end RandomSchedule

/-- The condition in terms of merges, for any number of parts. -/
private theorem mean_half_pow_le {α : ℝ} {B : RandomSchedule n} (hB : B.MissesRarely α) (l : Fin n → Fin n)
    (hm : 1 ≤ numLabels l) :
    B.mean (fun S => (1 / 2 : ℝ) ^ merges l S) ≤ (1 / 2 : ℝ) ^ (α * ((numLabels l - 1 : ℕ) : ℝ)) := by
  rcases Nat.lt_or_ge (numLabels l) 2 with h | h
  · have h1 : numLabels l - 1 = 0 := by omega
    rw [h1, Nat.cast_zero, mul_zero, Real.rpow_zero, ← missProb_eq]
    exact missProb_le_one B l
  · rw [← missProb_eq, ← two_rpow_neg, Nat.cast_sub hm, Nat.cast_one]
    exact hB l h

/-! ## Comparison with the crossing rate -/

/-- A block of colouring rate `α` crosses jointly with rate `1 - 2^(-α)`. -/
theorem crossesJointly_of_missesRarely {α : ℝ} (hα : 0 ≤ α) {B : RandomSchedule n} (hB : B.MissesRarely α) :
    B.CrossesJointly (1 - (1 / 2 : ℝ) ^ α) := by
  classical
  intro 𝒜 hne hd hu
  rw [sub_sub_cancel]
  obtain ⟨r, hr⟩ : ∃ r, r ∉ 𝒜.biUnion id := by
    by_contra h
    push Not at h
    exact hu (eq_univ_of_forall h)
  have hr' : ∀ A ∈ 𝒜, r ∉ A := fun A hA hrA => hr (mem_biUnion.2 ⟨A, hA, hrA⟩)
  set rep : Finset (Fin n) → Fin n := fun A => if h : A.Nonempty then h.choose else r with hrep
  have hmem : ∀ A ∈ 𝒜, rep A ∈ A := fun A hA => by
    simp only [hrep, hne A hA, dite_true]
    exact (hne A hA).choose_spec
  have huniq : ∀ A ∈ 𝒜, ∀ A' ∈ 𝒜, ∀ i, i ∈ A → i ∈ A' → A = A' := fun A hA A' hA' i hi hi' => by
    by_contra h
    exact disjoint_left.1 (hd (mem_coe.2 hA) (mem_coe.2 hA') h) hi hi'
  -- one part for every set of `𝒜` and one for the remaining sites
  set l : Fin n → Fin n := fun i => if h : ∃ A ∈ 𝒜, i ∈ A then rep h.choose else r with hl
  have hl1 : ∀ A ∈ 𝒜, ∀ i ∈ A, l i = rep A := fun A hA i hi => by
    have h : ∃ A ∈ 𝒜, i ∈ A := ⟨A, hA, hi⟩
    simp only [hl, h, dite_true]
    rw [huniq _ h.choose_spec.1 A hA i h.choose_spec.2 hi]
  have hl2 : ∀ i, (¬ ∃ A ∈ 𝒜, i ∈ A) → l i = r := fun i h => by simp only [hl, h, dite_false]
  have hcard : 𝒜.card + 1 ≤ numLabels l := by
    have hinj : Set.InjOn rep 𝒜 := fun A hA A' hA' h =>
      huniq A hA A' hA' (rep A) (hmem A hA) (h ▸ hmem A' hA')
    have hrn : r ∉ 𝒜.image rep := fun h => by
      obtain ⟨A, hA, h⟩ := mem_image.1 h
      exact hr' A hA (h ▸ hmem A hA)
    rw [← card_image_of_injOn hinj, ← card_insert_of_notMem hrn]
    refine card_le_card fun c hc => ?_
    rcases mem_insert.1 hc with rfl | hc
    · exact mem_image.2 ⟨c, mem_univ _, hl2 c fun ⟨A, hA, h⟩ => hr' A hA h⟩
    · obtain ⟨A, hA, rfl⟩ := mem_image.1 hc
      exact mem_image.2 ⟨rep A, mem_univ _, hl1 A hA _ (hmem A hA)⟩
  have h1 := mean_half_pow_le hB l (by omega)
  have h2 : (1 / 2 : ℝ) ^ (α * ((numLabels l - 1 : ℕ) : ℝ)) ≤ ((1 / 2 : ℝ) ^ α) ^ 𝒜.card := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (mul_le_mul_of_nonneg_left ?_ hα)
    exact_mod_cast (by omega : 𝒜.card ≤ numLabels l - 1)
  refine (B.mean_mono fun S => ?_).trans (h1.trans h2)
  split_ifs with h
  · positivity
  · rw [merges_eq_zero, pow_zero]
    intro e he
    push Not at h
    have hc : ∀ A ∈ 𝒜, (e.1.1 ∈ A ↔ e.1.2 ∈ A) := fun A hA => by
      have := h A hA e he
      unfold IsConflict at this
      tauto
    by_cases h3 : ∃ A ∈ 𝒜, e.1.1 ∈ A
    · obtain ⟨A, hA, hi⟩ := h3
      rw [hl1 A hA _ hi, hl1 A hA _ ((hc A hA).1 hi)]
    · rw [hl2 _ h3, hl2 _ fun ⟨A, hA, hi⟩ => h3 ⟨A, hA, (hc A hA).2 hi⟩]

/-- Half of the colouring rate is at most the crossing rate. -/
theorem colouringRateLe : ColouringRateLe := by
  intro n B
  have h0 := B.colouringRate_nonneg
  have h1 := B.colouringRate_le_one
  set α := B.colouringRate with hα
  have hb : (1 / 2 : ℝ) ^ α ≤ 1 - α / 2 := by
    have h := rpow_one_add_le_one_add_mul_self (s := -(1 / 2)) (by norm_num) h0 h1
    norm_num at h ⊢
    linarith
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ α := by positivity
  have h := RandomSchedule.le_crossingRate (by linarith) (by linarith)
    (crossesJointly_of_missesRarely h0 (RandomSchedule.missesRarely_of_le_colouringRate hα.le))
  linarith

/-- With `m` parts, a block that crosses jointly with rate `κ` has `E y^(2 merges) ≤ (1 - x κ)^(m-1)`, `y = 1 - x`. -/
private theorem mean_pow_merges_le_of_crossesJointly {κ x : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {B : RandomSchedule n} (hB : B.CrossesJointly κ) (l : Fin n → Fin n) (hm : 1 ≤ numLabels l) :
    B.mean (fun S => (1 - x) ^ (2 * merges l S)) ≤ (1 - x * κ) ^ (numLabels l - 1) := by
  classical
  set L := univ.image l with hL
  have hLm : L.card = numLabels l := rfl
  have hT := card_touched_le l
  have hsub : ∀ S, touched l S ⊆ L := fun S c hc => by
    obtain ⟨e, _, _, h | h⟩ := (mem_filter.1 hc).2
    · exact h ▸ mem_image_of_mem _ (mem_univ _)
    · exact h ▸ mem_image_of_mem _ (mem_univ _)
  generalize numLabels l = m at *
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hy0 : 0 ≤ 1 - x := by linarith
  set w : Finset (Fin n) → ℝ := fun A => x ^ A.card * (1 - x) ^ (j + 1 - A.card) with hw
  have hw0 : ∀ A, 0 ≤ w A := fun A => by positivity
  have hpt : ∀ S, (1 - x) ^ (2 * merges l S) ≤
      ∑ A ∈ L.powerset, w A * (if Disjoint A (touched l S) then 1 else 0) := fun S => by
    have h := sum_powerset_disjoint (x := x) (y := 1 - x) (by ring) (hsub S)
    rw [hLm] at h
    simp only [hw]
    rw [h]
    exact pow_le_pow_of_le_one hy0 (by linarith) (hT S)
  refine (B.mean_mono hpt).trans ?_
  rw [B.mean_sum]
  have hP : ∀ A ∈ L.powerset, B.mean (fun S => w A * (if Disjoint A (touched l S) then 1 else 0)) ≤
      w A * ((1 - κ) ^ A.card + if A = L then κ * (1 - κ) ^ j else 0) := fun A hA => by
    rw [B.mean_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 A)
    split_ifs with hAL
    · obtain ⟨c, hc⟩ : L.Nonempty := card_pos.1 (by omega)
      have h := mean_untouched_le hB l (erase_ssubset hc)
      rw [card_erase_of_mem hc, hLm, Nat.add_sub_cancel] at h
      have e : (1 - κ) ^ A.card + κ * (1 - κ) ^ j = (1 - κ) ^ j := by
        rw [hAL, hLm]
        ring
      rw [e]
      refine (B.mean_mono fun S => ?_).trans h
      by_cases hd : Disjoint A (touched l S)
      · rw [ite_eq_left hd, ite_eq_left (hd.mono_left (hAL ▸ erase_subset _ _))]
      · rw [ite_eq_right hd]
        split <;> norm_num
    · rw [add_zero]
      exact mean_untouched_le hB l (Finset.ssubset_iff_subset_ne.2 ⟨mem_powerset.1 hA, hAL⟩)
  refine (sum_le_sum hP).trans ?_
  have hs1 : ∑ A ∈ L.powerset, w A * (1 - κ) ^ A.card = (1 - x * κ) ^ (j + 1) := by
    have h := sum_pow_mul_eq_add_pow (x * (1 - κ)) (1 - x) L
    rw [hLm] at h
    rw [show 1 - x * κ = x * (1 - κ) + (1 - x) by ring, ← h]
    exact sum_congr rfl fun A _ => by simp only [hw]; rw [mul_pow]; ring
  have hs2 : ∑ A ∈ L.powerset, w A * (if A = L then κ * (1 - κ) ^ j else 0) = x ^ (j + 1) * (κ * (1 - κ) ^ j) := by
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq' L.powerset L, ite_eq_left (mem_powerset_self L)]
    simp only [hw, hLm, Nat.sub_self, pow_zero, mul_one]
  simp only [mul_add]
  rw [sum_add_distrib, hs1, hs2, Nat.add_sub_cancel]
  have hxκ : x * κ ≤ κ := mul_le_of_le_one_left hκ0 hx1
  have h1 : (1 - κ) ^ j ≤ (1 - x * κ) ^ j := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : x ^ (j + 1) ≤ x := by
    simpa using pow_le_pow_of_le_one hx0 hx1 (by omega : 1 ≤ j + 1)
  have h3 : x ^ (j + 1) * (κ * (1 - κ) ^ j) ≤ x * (κ * (1 - x * κ) ^ j) :=
    mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 hκ0) (mul_nonneg hκ0 (pow_nonneg (by linarith) _)) hx0
  rw [pow_succ]
  linarith

/-- The crossing rate is at most `2.4` times the colouring rate. -/
theorem crossingRateLe : CrossingRateLe := by
  intro n B
  have h0 := B.crossingRate_nonneg
  have h1 := B.crossingRate_le_one
  have hB := RandomSchedule.crossesJointly_of_le_crossingRate (le_refl B.crossingRate)
  generalize B.crossingRate = κ at *
  suffices h : κ / 2.4 ≤ B.colouringRate by
    rw [div_le_iff₀ (by norm_num)] at h
    linarith
  refine RandomSchedule.le_colouringRate (by positivity) (by rw [div_le_iff₀ (by norm_num)]; linarith) fun l hm => ?_
  have hm' : 2 ≤ numLabels l := hm
  -- `y = 1/√2`
  set y := Real.sqrt (1 / 2) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hy1 : y ≤ 0.7072 := by
    rw [hy, Real.sqrt_le_left (by norm_num)]
    norm_num
  have h := mean_pow_merges_le_of_crossesJointly (x := 1 - y) h0 h1 (by linarith) (by linarith) hB l (by omega)
  simp only [sub_sub_cancel, pow_mul, hy2] at h
  rw [missProb_eq]
  refine h.trans ?_
  have hc : ((univ.image l).card : ℝ) - 1 = ((numLabels l - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    rfl
  rw [hc, two_rpow_neg, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  refine pow_le_pow_left₀ (by nlinarith) ?_ _
  have h3 : (1 / 2 : ℝ) ^ (κ / 2.4) = Real.exp (-(κ / 2.4 * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
    ring_nf
  rw [h3]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have h4 : κ / 2.4 * Real.log 2 ≤ κ * 0.2928 := by
    have := Real.log_two_lt_d9
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) h0
  nlinarith

/-! ## One random block -/

/-- **One random block.** For `0 ≤ t ≤ 1/2` and a partition into `m` parts, a block of colouring rate `α` has
`E (1 - t)^merges ≤ (1 - α t)^(m-1)`. -/
theorem mean_pow_merges_le {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) {B : RandomSchedule n}
    (hB : B.MissesRarely α) (l : Fin n → Fin n) (hm : 1 ≤ numLabels l) :
    B.mean (fun S => (1 - t) ^ merges l S) ≤ (1 - α * t) ^ (numLabels l - 1) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht1 : 0 < 1 - t := by linarith
  -- `1 - t = 2^(-p)` with `0 ≤ p ≤ 1`
  set p := -Real.log (1 - t) / Real.log 2 with hp
  have hp0 : 0 ≤ p := div_nonneg (neg_nonneg.2 (Real.log_nonpos ht1.le (by linarith))) h2.le
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one h2, neg_le, ← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by norm_num; linarith)
  have hpt : (1 / 2 : ℝ) ^ p = 1 - t := by
    rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv, hp,
      show -Real.log 2 * (-Real.log (1 - t) / Real.log 2) = Real.log (1 - t) by field_simp, Real.exp_log ht1]
  have hpow : ∀ d : ℕ, (1 - t) ^ d = ((1 / 2 : ℝ) ^ d) ^ p := fun d => by
    rw [← hpt, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hJ : B.mean (fun S => (1 - t) ^ merges l S) ≤ (B.mean fun S => (1 / 2 : ℝ) ^ merges l S) ^ p := by
    simp only [hpow]
    have h := (Real.concaveOn_rpow hp0 hp1).le_map_sum (t := univ) (w := B.prob)
      (p := fun ω => (1 / 2 : ℝ) ^ merges l (B.sched ω)) (fun ω _ => B.prob_nonneg ω) B.sum_prob
      fun ω _ => Set.mem_Ici.2 (by positivity)
    simp only [smul_eq_mul] at h
    exact h
  refine hJ.trans ?_
  have h0 : 0 ≤ B.mean fun S => (1 / 2 : ℝ) ^ merges l S := B.mean_nonneg fun S => by positivity
  refine (Real.rpow_le_rpow h0 (mean_half_pow_le hB l hm) hp0).trans ?_
  have e : ((1 / 2 : ℝ) ^ (α * ((numLabels l - 1 : ℕ) : ℝ))) ^ p = ((1 - t) ^ α) ^ (numLabels l - 1) := by
    rw [← hpt, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [e]
  refine pow_le_pow_left₀ (Real.rpow_nonneg ht1.le _) ?_ _
  have h := rpow_one_add_le_one_add_mul_self (s := -t) (by linarith) hα0 hα1
  rw [← sub_eq_add_neg] at h
  linarith

open BlockEquilibration

private theorem rate_nonneg {q α : ℝ} (hq : 1 < q) (hα1 : α ≤ 1) : 0 ≤ 1 - α * pPrime q := by
  linarith [mul_le_mul_of_nonneg_right hα1 (pPrime_nonneg q), pPrime_le_one hq]

/-- `(1 + a)^m (1 - γ a/(1+a))^d`. -/
private def powPot (γ a : ℝ) (m d : ℕ) : ℝ := (1 + a) ^ m * (1 - γ * a / (1 + a)) ^ d

private theorem powPot_base {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ha : 0 ≤ a) :
    0 ≤ 1 - γ * a / (1 + a) ∧ 1 - γ * a / (1 + a) ≤ 1 := by
  have h1 : (0 : ℝ) < 1 + a := by linarith
  constructor
  · rw [sub_nonneg, div_le_one h1]
    nlinarith only [mul_le_mul_of_nonneg_right hγ1 ha]
  · have : 0 ≤ γ * a / (1 + a) := by positivity
    linarith

private theorem powPot_anti {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ha : 0 ≤ a) (m : ℕ) {d d' : ℕ} (h : d ≤ d') :
    powPot γ a m d' ≤ powPot γ a m d := by
  obtain ⟨h1, h2⟩ := powPot_base hγ0 hγ1 ha
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h1 h2 h) (pow_nonneg (by linarith) _)

private theorem powPot_mono_left {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ha : 0 ≤ a) (m d : ℕ) :
    powPot γ a m d ≤ powPot γ a (m + 1) d :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (Nat.le_succ m))
    (pow_nonneg (powPot_base hγ0 hγ1 ha).1 _)

private theorem powPot_split {γ a : ℝ} (ha : 0 ≤ a) (m d : ℕ) :
    powPot γ a (m + 1) (d + 1) = γ * powPot γ a m d + (1 - γ) * powPot γ a (m + 1) d := by
  have h1 : (1 : ℝ) + a ≠ 0 := by linarith
  simp only [powPot, pow_succ]
  generalize (1 - γ * a / (1 + a)) ^ d = z
  field_simp
  ring

/-- The potential `(1 + a)^(K - 1)`, `K` the number of parts, times the weight of the state. -/
private def potG (a q : ℝ) (Y : SLab n) : ℝ := (1 + a) ^ (Y.parts - 1) * Y.h q

/-- **One fixed block.** The process started from `m` parts with `d` merges available has
`E (1+a)^(K-1) ≤ (1+a)^(m-1) (1 - γ a/(1+a))^d`, `K` the final number of parts. -/
private theorem tilt_pow_le {q : ℝ} (hq : 1 < q) (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) (S : List (Edge n)) : ∀ X : SLab n,
    tilt q (potG a q) S X ≤ powPot (pPrime q) a (numLabels X.l - 1) (merges X.l S) * X.h q := by
  have hγ0 := pPrime_nonneg q
  have hγ1 := pPrime_le_one hq
  have hη0 := (zero_lt_eta hq).le
  have hη1 := (eta_lt_one' hq).le
  induction S with
  | nil =>
    intro X
    simp only [tilt, merges_nil, powPot, pow_zero, mul_one]
    exact le_rfl
  | cons e S ih =>
    intro X
    by_cases hab : X.l e.1.1 = X.l e.1.2
    · rw [merges_cons_same hab]
      simp only [tilt, hab, ite_true]
      exact ih X
    rw [merges_cons_ne hab]
    simp only [tilt, hab, ite_false]
    have hM := ih (X.merge (X.l e.1.1) (X.l e.1.2))
    have hI := ih (X.move e.1.1 (X.l e.1.2))
    have hJ := ih (X.move e.1.2 (X.l e.1.1))
    have hsplit := SLab.h_split hq X (toGate e) hab
    have hmerge := SLab.h_merge_ge hq X (toGate e) hab
    have hpm := SLab.parts_merge X (toGate e) hab
    have hhI := (X.move e.1.1 (X.l e.1.2)).h_nonneg hq
    have hhJ := (X.move e.1.2 (X.l e.1.1)).h_nonneg hq
    simp only [toGate] at hsplit hmerge hpm
    set l' : Fin n → Fin n := fun i => if X.l i = X.l e.1.1 then X.l e.1.2 else X.l i with hl'
    have hMl : (X.merge (X.l e.1.1) (X.l e.1.2)).l = l' := rfl
    have hm : numLabels l' + 1 = numLabels X.l := by
      have h0 : (X.merge (X.l e.1.1) (X.l e.1.2)).parts = numLabels l' := rfl
      have h0' : X.parts = numLabels X.l := rfl
      omega
    have hN := mergeList_le S l'
    have hN1 := one_le_numLabels hn l'
    obtain ⟨m, hm0⟩ : ∃ m, numLabels l' = m + 1 := ⟨numLabels l' - 1, by omega⟩
    have hmX : numLabels X.l - 1 = m + 1 := by omega
    obtain ⟨d, hd⟩ : ∃ d, merges l' S = d := ⟨_, rfl⟩
    have key : ∀ i j : Fin n, X.l i ≠ X.l j →
        (∀ s t, l' s = l' t ↔ X.l s = X.l t ∨ (X.l s = X.l i ∧ X.l t = X.l j) ∨ (X.l s = X.l j ∧ X.l t = X.l i)) →
        powPot (pPrime q) a (numLabels (X.move i (X.l j)).l - 1) (merges (X.move i (X.l j)).l S) ≤
          powPot (pPrime q) a (m + 1) d := by
      intro i j hij hs
      simp only [merges] at hd ⊢
      rcases move_cases S hij hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change numLabels (X.move i (X.l j)).l = _ at h1
        change numLabels (mergeList S (X.move i (X.l j)).l) ≤ _ at h2
        rw [h1, hmX]
        exact powPot_anti hγ0 hγ1 ha _ (by omega)
      · change numLabels (X.move i (X.l j)).l + 1 = _ at h1
        change numLabels (mergeList S (X.move i (X.l j)).l) ≤ _ at h2
        have h3 : numLabels (X.move i (X.l j)).l = m + 1 := by omega
        rw [h3, Nat.add_sub_cancel]
        exact (powPot_anti hγ0 hγ1 ha _ (by omega)).trans (powPot_mono_left hγ0 hγ1 ha _ _)
    have hkI := key e.1.1 e.1.2 hab (by intro s t; simp only [hl']; grind)
    have hkJ := key e.1.2 e.1.1 (Ne.symm hab) (by intro s t; simp only [hl']; grind)
    have hF := powPot_mono_left hγ0 hγ1 ha m d
    rw [hMl, hm0, hd, Nat.add_sub_cancel] at hM
    rw [hmX, hd, powPot_split ha]
    replace hI := hI.trans (mul_le_mul_of_nonneg_right hkI hhI)
    replace hJ := hJ.trans (mul_le_mul_of_nonneg_right hkJ hhJ)
    have e1 := mul_le_mul_of_nonneg_left hM (show 0 ≤ (1 - eta q) / 2 by linarith)
    have e2 := mul_le_mul_of_nonneg_left hI (show 0 ≤ eta q / 2 by linarith)
    have e3 := mul_le_mul_of_nonneg_left hJ (show 0 ≤ eta q / 2 by linarith)
    have e4 := mul_le_mul_of_nonneg_right hmerge (sub_nonneg.2 hF)
    have e5 := congrArg (fun z => powPot (pPrime q) a (m + 1) d * z) hsplit
    linarith

/-- For `a ≤ (q+1)/(q-1)` a block of colouring rate `α` replaces `a` by `(1 - α γ) a`. -/
private theorem mean_powPot_le {q α a : ℝ} (hq : 1 < q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ha : 0 ≤ a)
    (ha1 : a ≤ (q + 1) / (q - 1)) {B : RandomSchedule n} (hB : B.MissesRarely α) (l : Fin n → Fin n)
    (hm : 1 ≤ numLabels l) :
    B.mean (fun S => powPot (pPrime q) a (numLabels l - 1) (merges l S)) ≤
      (1 + (1 - α * pPrime q) * a) ^ (numLabels l - 1) := by
  have h1 : 0 < 1 + a := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q + 1 := by linarith
  have ht : pPrime q * a / (1 + a) ≤ 1 / 2 := by
    rw [div_le_iff₀ h1]
    set g := (q - 1) / (q + 1) with hg
    have hg0 : 0 < g := div_pos hq1 hq2
    have hg1 : g ≤ 1 := by rw [hg, div_le_one hq2]; linarith
    have hy : g * a ≤ 1 := by
      calc g * a ≤ g * ((q + 1) / (q - 1)) := mul_le_mul_of_nonneg_left ha1 hg0.le
        _ = 1 := by rw [hg]; field_simp
    have hy0 : 0 ≤ g * a := mul_nonneg hg0.le ha
    change g ^ 2 * a ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right hg1 hy0, mul_le_mul_of_nonneg_right hg1 ha, hy]
  have ht0 : 0 ≤ pPrime q * a / (1 + a) := div_nonneg (mul_nonneg (pPrime_nonneg q) ha) h1.le
  simp only [powPot]
  rw [B.mean_const_mul]
  refine (mul_le_mul_of_nonneg_left (mean_pow_merges_le hα0 hα1 ht0 ht hB l hm) (pow_nonneg h1.le _)).trans ?_
  rw [← mul_pow]
  refine le_of_eq (congrArg (· ^ _) ?_)
  field_simp
  ring

/-! ## Several blocks -/

open Classical in
private theorem mean_tilt_pow_le {q α : ℝ} (hq : 1 < q) (hn : 1 ≤ n) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ (q + 1) / (q - 1)) : ∀ (Bs : List (RandomSchedule n)) (R : ℕ),
    R ≤ countBlocks (RandomSchedule.MissesRarely α) Bs → ∀ X : SLab n,
    (RandomSchedule.concat Bs).mean (fun S => tilt q (potG a q) S X) ≤
      potG (a * (1 - α * pPrime q) ^ R) q X := by
  have hγ0 := pPrime_nonneg q
  have hγ1 := pPrime_le_one hq
  have hr := rate_nonneg hq hα1
  have hr1 : 1 - α * pPrime q ≤ 1 := by linarith [mul_nonneg hα0 hγ0]
  have hb0 : ∀ R : ℕ, 0 ≤ a * (1 - α * pPrime q) ^ R := fun R => mul_nonneg ha (pow_nonneg hr R)
  have hb1 : ∀ R : ℕ, a * (1 - α * pPrime q) ^ R ≤ (q + 1) / (q - 1) := fun R =>
    (mul_le_of_le_one_right ha (pow_le_one₀ hr hr1)).trans ha1
  intro Bs
  induction Bs with
  | nil =>
    intro R hR X
    have hR0 : R = 0 := by simpa [countBlocks] using hR
    rw [RandomSchedule.mean_concat_nil, hR0]
    simp [tilt]
  | cons B Bs ih =>
    -- one block, with a bound for the later ones
    have hone : ∀ (R : ℕ), R ≤ countBlocks (RandomSchedule.MissesRarely α) Bs → ∀ X : SLab n,
        (RandomSchedule.concat (B :: Bs)).mean (fun S => tilt q (potG a q) S X) ≤
          B.mean (fun S => powPot (pPrime q) (a * (1 - α * pPrime q) ^ R) (numLabels X.l - 1) (merges X.l S)) *
            X.h q := by
      intro R hR X
      rw [RandomSchedule.mean_concat_cons, ← mean_mul_const]
      refine RandomSchedule.mean_mono _ fun S => ?_
      simp only [tilt_append]
      rw [mean_tilt]
      exact (tilt_mono hq S X fun Y _ => ih R hR Y).trans (tilt_pow_le hq hn (hb0 R) S X)
    -- a block of any kind does not increase the potential
    have hany : ∀ (R : ℕ), R ≤ countBlocks (RandomSchedule.MissesRarely α) Bs → ∀ X : SLab n,
        (RandomSchedule.concat (B :: Bs)).mean (fun S => tilt q (potG a q) S X) ≤
          potG (a * (1 - α * pPrime q) ^ R) q X := by
      intro R hR X
      refine (hone R hR X).trans (mul_le_mul_of_nonneg_right ?_ (X.h_nonneg hq))
      refine (B.mean_mono fun S => powPot_anti hγ0 hγ1 (hb0 R) _ (Nat.zero_le _)).trans ?_
      rw [B.mean_const, powPot, pow_zero, mul_one]
      exact le_rfl
    intro R hR X
    by_cases hB : B.MissesRarely α
    · have hc : countBlocks (RandomSchedule.MissesRarely α) (B :: Bs) =
          countBlocks (RandomSchedule.MissesRarely α) Bs + 1 := by simp [countBlocks, hB]
      rcases R with _ | R
      · exact hany 0 (Nat.zero_le _) X
      · refine (hone R (by omega) X).trans (mul_le_mul_of_nonneg_right ?_ (X.h_nonneg hq))
        refine (mean_powPot_le hq hα0 hα1 (hb0 R) (hb1 R) hB X.l (one_le_numLabels hn X.l)).trans (le_of_eq ?_)
        rw [show (1 - α * pPrime q) * (a * (1 - α * pPrime q) ^ R) = a * (1 - α * pPrime q) ^ (R + 1) by ring]
        rfl
    · have hc : countBlocks (RandomSchedule.MissesRarely α) (B :: Bs) =
          countBlocks (RandomSchedule.MissesRarely α) Bs := by simp [countBlocks, hB]
      exact hany R (by omega) X

/-! ## The end of the process -/

private theorem two_le_chainConst (hq : 2 ≤ q) : 2 ≤ chainConst n q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 < (q : ℝ) ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ 1 / (q : ℝ) ^ n := by positivity
  unfold chainConst
  rw [le_div_iff₀ h1]
  nlinarith [mul_nonneg (sq_nonneg (q : ℝ)) h2]

/-- `((1 + q^(-n))/2) C^K ≤ A (C^(K-1) - 1)` for `K ≥ 2` and `C = 2q/(q-1)`, `A = chainConst n q`. -/
private theorem pow_le_chainConst (hq : 2 ≤ q) {K : ℕ} (hK : 2 ≤ K) :
    (1 + 1 / (q : ℝ) ^ n) / 2 * (2 * q / ((q : ℝ) - 1)) ^ K ≤
      chainConst n q * ((1 + ((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ (K - 1) - 1) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 < (q : ℝ) - 1 := by linarith
  have h2 : 0 < (q : ℝ) + 1 := by linarith
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
  set a : ℝ := ((q : ℝ) + 1) / ((q : ℝ) - 1) with ha
  have ha0 : 0 < a := div_pos h2 h1
  have hC : 2 * q / ((q : ℝ) - 1) = 1 + a := by rw [ha]; field_simp; ring
  have hs : 0 ≤ 1 / (q : ℝ) ^ n := by positivity
  have hA : chainConst n q = (1 + 1 / (q : ℝ) ^ n) / 2 * ((1 + a) ^ 2 / a) := by
    unfold chainConst
    generalize 1 / (q : ℝ) ^ n = s
    have h3 : (q : ℝ) ^ 2 - 1 = (q - 1) * (q + 1) := by ring
    rw [← hC, ha, h3]
    field_simp
  have hj : 1 ≤ (1 + a) ^ j := one_le_pow₀ (by linarith)
  rw [hC, hA, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show j + 2 - 1 = j + 1 by omega, div_mul_eq_mul_div, le_div_iff₀ ha0]
  have e : (1 + a) ^ 2 * ((1 + a) ^ (j + 1) - 1) - (1 + a) ^ (j + 2) * a = (1 + a) ^ 2 * ((1 + a) ^ j - 1) := by ring
  have : 0 ≤ (1 + a) ^ 2 * ((1 + a) ^ j - 1) := mul_nonneg (by positivity) (by linarith)
  linarith

private theorem final_upper_pow (hq : 2 ≤ q) (hn : 1 ≤ n) (σ : Config n) (Y : SLab n) (hY : parity σ = Y.sgn) :
    sectorMass n (q : ℝ) Y.sgn * Y.g σ ≤ Y.h q +
      (chainConst n q * potG (((q : ℝ) + 1) / ((q : ℝ) - 1)) q Y + -chainConst n q * Y.h q) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have h1 := Y.one_le_parts hn
  have hh := Y.h_nonneg hq1
  unfold potG
  rcases Nat.lt_or_ge Y.parts 2 with h2 | h2
  · have hp : Y.parts = 1 := by omega
    rw [SLab.base_one hq1 Y hp σ hY, hp, Nat.sub_self, pow_zero]
    linarith
  have hS : sectorMass n (q : ℝ) Y.sgn ≤ (1 + 1 / (q : ℝ) ^ n) / 2 := by
    rw [SLab.sectorMass_eq hq1 Y.sgn_cases, inv_pow, ← one_div]
    have h4 : 0 ≤ 1 / (q : ℝ) ^ n := by positivity
    rcases Y.sgn_cases with h | h <;> rw [h] <;> linarith
  have h5 : sectorMass n (q : ℝ) Y.sgn * Y.g σ ≤
      chainConst n q * ((1 + ((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ (Y.parts - 1) - 1) * Y.h q := by
    calc _ ≤ (1 + 1 / (q : ℝ) ^ n) / 2 * ((2 * q / ((q : ℝ) - 1)) ^ Y.parts * Y.h q) :=
          mul_le_mul hS (Y.g_le_pow_mul_h hq1 σ) (Y.g_nonneg σ) (by positivity)
      _ = (1 + 1 / (q : ℝ) ^ n) / 2 * (2 * q / ((q : ℝ) - 1)) ^ Y.parts * Y.h q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_chainConst hq h2) hh
  linarith

private theorem final_lower_pow (hq : 2 ≤ q) (hn : 1 ≤ n) (Y : SLab n) :
    Y.h q ≤ oneG (q : ℝ) Y +
      (chainConst n q * potG (((q : ℝ) + 1) / ((q : ℝ) - 1)) q Y + -chainConst n q * Y.h q) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have h1 := Y.one_le_parts hn
  have hh := Y.h_nonneg hq1
  unfold oneG potG
  split_ifs with hp
  · rw [hp, Nat.sub_self, pow_zero]
    linarith
  have ha : 1 ≤ ((q : ℝ) + 1) / ((q : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h2 : (2 : ℝ) ≤ (1 + ((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ (Y.parts - 1) :=
    (by linarith : (2 : ℝ) ≤ 1 + ((q : ℝ) + 1) / ((q : ℝ) - 1)).trans
      (le_self_pow₀ (by linarith) (by omega))
  have hA := two_le_chainConst (n := n) hq
  have h3 : 1 ≤ chainConst n q * ((1 + ((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ (Y.parts - 1) - 1) := by nlinarith
  have := mul_le_mul_of_nonneg_right h3 hh
  linarith

/-! ## The sign chain of a random circuit -/

/-- The deviation `A (exp δ - 1)`, `δ = n ((q+1)/(q-1)) (1 - α γ)^R`, `γ = ((q-1)/(q+1))²`, `A = chainConst n q`. -/
def colourDev (n q : ℕ) (α : ℝ) (R : ℕ) : ℝ :=
  chainConst n q * (Real.exp (n * (((q : ℝ) + 1) / ((q : ℝ) - 1)) * (1 - α * pPrime q) ^ R) - 1)

open Classical in
private theorem mean_colourPotential_le (hq : 2 ≤ q) (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {Bs : List (RandomSchedule n)} {R : ℕ} (hR : R ≤ countBlocks (RandomSchedule.MissesRarely α) Bs) (τ : Config n) :
    (RandomSchedule.concat Bs).mean (fun S => chainConst n q *
        tilt q (potG (((q : ℝ) + 1) / ((q : ℝ) - 1)) q) S (SLab.init τ) +
          -chainConst n q * tilt q (SLab.h q) S (SLab.init τ)) ≤
      colourDev n q α R * (2 ^ n * piWeight q τ) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have ha : 0 ≤ ((q : ℝ) + 1) / ((q : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have hA := two_le_chainConst (n := n) hq
  have h := mean_tilt_pow_le hq1 hn hα0 hα1 ha le_rfl Bs R hR (SLab.init τ)
  unfold potG at h
  rw [SLab.init_parts, SLab.init_h] at h
  have hr := rate_nonneg hq1 hα1
  have hb0 := mul_nonneg ha (pow_nonneg hr R)
  have hb : (1 + ((q : ℝ) + 1) / ((q : ℝ) - 1) * (1 - α * pPrime q) ^ R) ^ (n - 1) ≤
      Real.exp (n * (((q : ℝ) + 1) / ((q : ℝ) - 1)) * (1 - α * pPrime q) ^ R) := by
    rw [mul_assoc]
    generalize ((q : ℝ) + 1) / ((q : ℝ) - 1) * (1 - α * pPrime q) ^ R = b at hb0 ⊢
    calc (1 + b) ^ (n - 1) ≤ (1 + b) ^ n := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
      _ ≤ Real.exp (n * b) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp b]) n
  simp only [tilt_h hq1, SLab.init_h]
  rw [RandomSchedule.mean_add, RandomSchedule.mean_const, RandomSchedule.mean_const_mul]
  have h2 := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hb (den_pos hq1 τ).le))
    (by linarith : 0 ≤ chainConst n q)
  change chainConst n q * (RandomSchedule.concat Bs).mean (fun S =>
    tilt q (potG (((q : ℝ) + 1) / ((q : ℝ) - 1)) q) S (SLab.init τ)) ≤ _ at h2
  unfold colourDev
  linarith

open Classical in
/-- **Lower side for a random circuit**: if `R` of the independent blocks satisfy `MissesRarely α`, the process on
signed partitions ends with one part with probability at least `1 - colourDev n q α R`. -/
theorem one_sub_colourDev_le (hq : 2 ≤ q) (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {Bs : List (RandomSchedule n)} {R : ℕ} (hR : R ≤ countBlocks (RandomSchedule.MissesRarely α) Bs) (τ : Config n) :
    1 - colourDev n q α R ≤ (RandomSchedule.concat Bs).mean fun S => onePartProb q S τ := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hD := den_pos hq1 τ
  have h1 : ∀ S : List (Edge n), 2 ^ n * piWeight q τ ≤ tilt q (oneG q) S (SLab.init τ) +
      (chainConst n q * tilt q (potG (((q : ℝ) + 1) / ((q : ℝ) - 1)) q) S (SLab.init τ) +
        -chainConst n q * tilt q (SLab.h q) S (SLab.init τ)) := by
    intro S
    rw [← SLab.init_h, ← tilt_h hq1 S (SLab.init τ), ← tilt_const_mul, ← tilt_const_mul, ← tilt_add, ← tilt_add]
    exact tilt_mono hq1 S _ fun Y _ => final_lower_pow hq hn Y
  have h2 := (RandomSchedule.concat Bs).mean_mono h1
  rw [RandomSchedule.mean_const, RandomSchedule.mean_add] at h2
  have h3 := mean_colourPotential_le hq hn hα0 hα1 hR τ
  have h4 : (RandomSchedule.concat Bs).mean (fun S => onePartProb q S τ) =
      (RandomSchedule.concat Bs).mean (fun S => tilt q (oneG q) S (SLab.init τ)) / (2 ^ n * piWeight q τ) := by
    simp only [onePartProb, div_eq_mul_inv, mean_mul_const]
  rw [h4, le_div_iff₀ hD]
  linarith

open Classical in
/-- **Upper side for a random circuit**: if `R` of the independent blocks satisfy `MissesRarely α`, then for signs of
equal parity the averaged kernel of the circuit is at most `1 + colourDev n q α R` times the stationary weight. -/
theorem mean_schedKernel_le_colourDev (hq : 2 ≤ q) (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {Bs : List (RandomSchedule n)} {R : ℕ} (hR : R ≤ countBlocks (RandomSchedule.MissesRarely α) Bs) {σ τ : Config n}
    (h : parity σ = parity τ) :
    (RandomSchedule.concat Bs).mean (fun S => schedKernel q (gateList S) σ τ) ≤
      (1 + colourDev n q α R) * sectorWeight q τ := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hD := den_pos hq1 τ
  have hs := sectorWeight_pos hq1 τ
  have h1 : ∀ S : List (Edge n),
      schedKernel q (gateList S) σ τ / sectorWeight q τ * (2 ^ n * piWeight q τ) ≤ 2 ^ n * piWeight q τ +
        (chainConst n q * tilt q (potG (((q : ℝ) + 1) / ((q : ℝ) - 1)) q) S (SLab.init τ) +
          -chainConst n q * tilt q (SLab.h q) S (SLab.init τ)) := by
    intro S
    unfold gateList
    rw [← kernel_eq hq1, ← SLab.init_h, ← tilt_h hq1 S (SLab.init τ), ← tilt_const_mul, ← tilt_const_mul, ← tilt_add,
      ← tilt_add]
    refine tilt_mono hq1 S _ fun Y hY => ?_
    rw [SLab.init_sgn] at hY
    rw [← hY]
    exact final_upper_pow hq hn σ Y (h.trans hY.symm)
  have h2 := (RandomSchedule.concat Bs).mean_mono h1
  rw [RandomSchedule.mean_add, RandomSchedule.mean_const, mean_mul_const] at h2
  have h3 := mean_colourPotential_le hq hn hα0 hα1 hR τ
  have h5 : (RandomSchedule.concat Bs).mean (fun S => schedKernel q (gateList S) σ τ / sectorWeight q τ) ≤
      1 + colourDev n q α R := by
    refine le_of_mul_le_mul_right ?_ hD
    linarith
  simp only [div_eq_mul_inv, mean_mul_const] at h5
  rwa [← div_eq_mul_inv, div_le_iff₀ hs] at h5

open Classical in
/-- The lower side for the two-copy channel. -/
private theorem momentGe_of_missesRarely (hq : 2 ≤ q) (hn : 2 ≤ n) {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {Bs : List (RandomSchedule n)} {R : ℕ} (hR : R ≤ countBlocks (RandomSchedule.MissesRarely α) Bs)
    (hdev : colourDev n q α R ≤ ε) : (RandomSchedule.concat Bs).MomentGe q (1 - ε) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  refine momentGe_of_kernel (by omega) hq _ (fun S τ => onePartProb q S τ) (fun S σ τ h => ?_) (fun S hS τ => ?_)
    fun τ => ?_
  · exact onePartProb_mul_le hq1 S h
  · obtain ⟨k, hk⟩ := hS
    refine onePartProb_eq_zero _ hn (k := k) (fun e he => ?_) τ
    have := (Finset.mem_filter.1 hk).2 e he
    exact ⟨this.1.symm, this.2.symm⟩
  · have := one_sub_colourDev_le hq (by omega) hα0 hα1 hR τ
    linarith

/-! ## Estimates -/

/-- `e^x - 1 ≤ 1.72 x` for `0 ≤ x ≤ 1`. -/
private theorem exp_sub_one_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x - 1 ≤ 1.72 * x := by
  have h := convexOn_exp.2 (Set.mem_univ 1) (Set.mem_univ 0) h0 (by linarith : 0 ≤ 1 - x) (by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at h
  have h2 := mul_le_mul_of_nonneg_left Real.exp_one_lt_d9.le h0
  linarith

/-- If `(1 - α γ)^R ≤ 1/Y` with `Y = 1.72 A (q+1) n/((q-1) ε)`, the deviation is at most `ε`. -/
private theorem colourDev_le (hq : 2 ≤ q) (hn : 1 ≤ n) {α ε : ℝ} {R : ℕ} (hα1 : α ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hR : (1 - α * pPrime q) ^ R ≤ 1 / (1.72 * chainConst n q * ((q : ℝ) + 1) * n / (((q : ℝ) - 1) * ε))) :
    colourDev n q α R ≤ ε := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < (q : ℝ) - 1 := by linarith
  have h2 : 0 < (q : ℝ) + 1 := by linarith
  have hA := two_le_chainConst (n := n) hq
  have hA0 : 0 < chainConst n q := by linarith
  have hr := rate_nonneg hq1 hα1
  unfold colourDev
  set δ := n * (((q : ℝ) + 1) / ((q : ℝ) - 1)) * (1 - α * pPrime q) ^ R with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ ε / (1.72 * chainConst n q) := by
    calc δ ≤ n * (((q : ℝ) + 1) / ((q : ℝ) - 1)) *
          (1 / (1.72 * chainConst n q * ((q : ℝ) + 1) * n / (((q : ℝ) - 1) * ε))) :=
          mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by field_simp
  have hδ2 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith)
  calc chainConst n q * (Real.exp δ - 1) ≤ chainConst n q * (1.72 * (ε / (1.72 * chainConst n q))) :=
        mul_le_mul_of_nonneg_left ((exp_sub_one_le hδ0 hδ2).trans (by linarith)) hA0.le
    _ = ε := by field_simp

/-- `R ≥ (1/(α log 2)) log (2 n μ²/ε)` good blocks pay for the untouched sites up to a factor `1 + ε/3`. -/
private theorem untouched_colour_le {μ α ε : ℝ} {R : ℕ} (hμ : 9 ≤ μ) (hn : 2 ≤ n) (hα : 0 < α) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hR : 1 / (α * Real.log 2) * Real.log (2 * n * μ ^ 2 / ε) ≤ R) :
    μ * ((1 / 2 : ℝ) ^ α) ^ R ≤ 1 ∧
      Real.exp (n * μ * ((1 / 2 : ℝ) ^ α) ^ R) + μ ^ 2 * ((1 / 2 : ℝ) ^ α) ^ R ≤ 1 + ε / 3 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hμ0 : 0 < μ := by linarith
  have hexp := exp_neg_le (mul_pos hα (Real.log_pos (by norm_num))) (by positivity : 0 < 2 * n * μ ^ 2 / ε) hR
  have hρ0 : 0 ≤ ((1 / 2 : ℝ) ^ α) ^ R := by positivity
  have hρ : ((1 / 2 : ℝ) ^ α) ^ R ≤ ε / (2 * n * μ ^ 2) := by
    refine le_of_eq_of_le ?_ (hexp.trans (le_of_eq (one_div_div _ _)))
    rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv, ← Real.exp_nat_mul]
    congr 1
    ring
  set ρ := ((1 / 2 : ℝ) ^ α) ^ R
  have h1 : μ ^ 2 * ρ ≤ ε / 4 := by
    calc μ ^ 2 * ρ ≤ μ ^ 2 * (ε / (2 * n * μ ^ 2)) := by gcongr
      _ = ε / (2 * n) := by field_simp
      _ ≤ ε / 4 := by gcongr; linarith
  have h2 : n * μ * ρ ≤ ε / 18 := by
    calc n * μ * ρ ≤ n * μ * (ε / (2 * n * μ ^ 2)) := by gcongr
      _ = ε / (2 * μ) := by field_simp
      _ ≤ ε / 18 := by gcongr; linarith
  have h0 : 0 ≤ n * μ * ρ := by positivity
  have h3 := exp_sub_le h0 (by linarith)
  constructor
  · nlinarith [mul_nonneg hμ0.le hρ0]
  · nlinarith

/-! ## The criterion -/

/-- **Relative-error criterion with the colouring rate.** -/
theorem colouringCriterion : ColouringCriterion := by
  intro n q _ hq hn α ε Bs R hα hε hε1 hR hlog
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  have hq2 : 0 < (q : ℝ) + 1 := by linarith
  have hA := two_le_chainConst (n := n) hq
  set μ : ℝ := (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 1) / 2 - 1 with hμdef
  have hμ : 9 ≤ μ := by
    have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    rw [hμdef]; nlinarith
  have hγ : 0 < pPrime (q : ℝ) := pPrime_pos hq'
  change _ + 1 / (α * pPrime q) * _ + 2 ≤ _ at hlog
  set x₀ := 1 / (α * Real.log 2) * Real.log (2 * n * μ ^ 2 / ε) with hx₀
  set Y := 5.16 * chainConst n q * ((q : ℝ) + 1) * n / (((q : ℝ) - 1) * ε) with hY
  set x₁ := 1 / (α * pPrime q) * Real.log Y with hx₁
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : 0 ≤ x₀ := by
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε]; nlinarith [mul_le_mul hn' hμ (by norm_num) (by linarith)]
  have hY0 : 0 < Y := by positivity
  have h1 : 0 ≤ x₁ := by
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    rw [hY, le_div_iff₀ (by positivity)]
    have ha : ((q : ℝ) - 1) * ε ≤ ((q : ℝ) + 1) * 1 := by gcongr; linarith
    have hb : (1 : ℝ) ≤ 5.16 * chainConst n q * n := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hb hq2.le]
  have hceil : ⌈x₀⌉₊ + ⌈x₁⌉₊ ≤ R := by
    have a := Nat.ceil_lt_add_one h0
    have b := Nat.ceil_lt_add_one h1
    exact_mod_cast (by linarith : (⌈x₀⌉₊ : ℝ) + ⌈x₁⌉₊ ≤ R)
  have hα1 : α ≤ 1 := by
    have hRpos : 0 < R := by
      have : (0 : ℝ) < R := by linarith
      exact_mod_cast this
    obtain ⟨B, hB⟩ := exists_of_countBlocks_pos (hRpos.trans_le hR)
    exact hB.trans B.colouringRate_le_one
  have hgood : R ≤ countBlocks (RandomSchedule.MissesRarely α) Bs :=
    hR.trans (countBlocks_mono (fun _ hB => RandomSchedule.missesRarely_of_le_colouringRate hB) Bs)
  have hdev : ∀ T : ℕ, x₁ ≤ T → colourDev n q α T ≤ ε / 3 := fun T hT => by
    refine colourDev_le hq hn1 hα1 (by linarith) (by linarith) ?_
    have hr := rate_nonneg (by linarith : (1 : ℝ) < q) hα1
    calc (1 - α * pPrime q) ^ T ≤ Real.exp (-(α * pPrime q)) ^ T :=
          pow_le_pow_left₀ hr (by linarith [Real.add_one_le_exp (-(α * pPrime q))]) T
      _ = Real.exp (-(α * pPrime q * T)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ 1 / Y := exp_neg_le (mul_pos hα hγ) hY0 hT
      _ = _ := by
        congr 1
        rw [hY]
        field_simp
        norm_num
  constructor
  · have := hdev R (by linarith)
    exact momentGe_of_missesRarely hq hn hα.le hα1 hgood (by linarith)
  · obtain ⟨As, Cs, rfl, hAs, hCs⟩ := exists_split _ Bs _ _ (hceil.trans hgood)
    have hdev' := hdev ⌈x₁⌉₊ (Nat.le_ceil x₁)
    obtain ⟨hρ, hunt⟩ := untouched_colour_le hμ hn hα hε hε1 (Nat.le_ceil x₀)
    have hAs' : ⌈x₀⌉₊ ≤ countBlocks (RandomSchedule.CrossesJointly (1 - (1 / 2 : ℝ) ^ α)) As :=
      hAs.trans (countBlocks_mono (fun _ hB => crossesJointly_of_missesRarely hα.le hB) As)
    have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by positivity
    have hp1 : (1 / 2 : ℝ) ^ α ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hα.le
    have hmean := mean_twirlConst_pow_untouched_le hn hq (by linarith) (by linarith) As _ hAs'
      (by rw [sub_sub_cancel]; exact hρ)
    rw [sub_sub_cancel] at hmean
    have hkey := momentLe_append_of_kernel (q := q) hn1 hq (RandomSchedule.concat As) (RandomSchedule.concat Cs)
      (dev := ε / 3) (dev' := ε / 3) (by linarith)
      (fun σ τ h => (mean_schedKernel_le_colourDev hq hn1 hα.le hα1 hCs h).trans
        (mul_le_mul_of_nonneg_right (by linarith) (sectorWeight_pos (by linarith) τ).le))
      (hmean.trans hunt)
    have hle := hkey.mono hn1 hq (by nlinarith : (1 + ε / 3) * (1 + ε / 3) ≤ 1 + ε)
    rw [momentLe_iff hn1 hq] at hle ⊢
    rwa [channel_concat_append]

/-- For qubits and `n ≥ 2` the constant `A` is at most `10/3`. -/
private theorem chainConst_two_le (hn : 2 ≤ n) : chainConst n 2 ≤ 10 / 3 := by
  have h : 1 / (2 : ℝ) ^ n ≤ 1 / 2 ^ 2 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hn)
  unfold chainConst
  push_cast
  norm_num at h ⊢
  linarith

/-- **The criterion for qubits**: `(10.5/α) log (61 n/ε) + 2` good blocks suffice. -/
theorem colouringCriterionQubit : ColouringCriterionQubit := by
  intro n hn α ε Bs R hα hε hε1 hR hlog
  refine colouringCriterion n 2 le_rfl hn α ε Bs R hα hε hε1 hR (le_trans ?_ hlog)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA := two_le_chainConst (n := n) (q := 2) le_rfl
  have hA' := chainConst_two_le hn
  have hL1 : 0 ≤ Real.log (162 * n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h1 : 1 / (α * Real.log 2) * Real.log (162 * n / ε) ≤ 1 / α * (1.5 * Real.log (162 * n / ε)) := by
    have h2 : 1 / Real.log 2 ≤ 1.5 := by
      rw [div_le_iff₀ hl2]
      linarith [Real.log_two_gt_d9]
    calc _ = 1 / α * (1 / Real.log 2 * Real.log (162 * n / ε)) := by field_simp
      _ ≤ _ := by gcongr
  have hmain : 1.5 * Real.log (162 * n / ε) + 9 * Real.log (51.6 * n / ε) ≤ 10.5 * Real.log (61 * n / ε) := by
    have h3 : (3 : ℝ) * Real.log (162 * n / ε) = Real.log ((162 * n / ε) ^ 3) := by rw [Real.log_pow]; norm_num
    have h18 : (18 : ℝ) * Real.log (51.6 * n / ε) = Real.log ((51.6 * n / ε) ^ 18) := by
      rw [Real.log_pow]; norm_num
    have h21 : (21 : ℝ) * Real.log (61 * n / ε) = Real.log ((61 * n / ε) ^ 21) := by rw [Real.log_pow]; norm_num
    have h : Real.log ((162 * n / ε) ^ 3) + Real.log ((51.6 * n / ε) ^ 18) ≤ Real.log ((61 * n / ε) ^ 21) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      have hz : 0 < (n : ℝ) / ε := by positivity
      simp only [mul_div_assoc, mul_pow]
      generalize (n : ℝ) / ε = z at hz
      have hz21 : 0 < z ^ 21 := by positivity
      calc 162 ^ 3 * z ^ 3 * (51.6 ^ 18 * z ^ 18) = 162 ^ 3 * 51.6 ^ 18 * z ^ 21 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hz21.le
    linarith
  have h4 : Real.log (5.16 * chainConst n 2 * (((2 : ℕ) : ℝ) + 1) * n / ((((2 : ℕ) : ℝ) - 1) * ε)) ≤
      Real.log (51.6 * n / ε) := by
    push_cast
    refine Real.log_le_log (by norm_num; positivity) ?_
    rw [show ((2 : ℝ) - 1) * ε = ε by ring]
    gcongr
    linarith
  have e1 : 2 * (n : ℝ) * (((2 : ℕ) : ℝ) ^ 2 * (((2 : ℕ) : ℝ) ^ 2 + 1) / 2 - 1) ^ 2 / ε = 162 * n / ε := by
    push_cast; ring
  have e2 : 1 / (α * ((((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) + 1)) ^ 2) = 1 / α * 9 := by
    push_cast; field_simp; norm_num
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 / α * 9)
  have h6 := mul_le_mul_of_nonneg_left hmain (one_div_pos.2 hα).le
  rw [e1, e2]
  have e4 : 10.5 / α * Real.log (61 * n / ε) = 1 / α * (10.5 * Real.log (61 * n / ε)) := by ring
  rw [e4]
  linarith

/-! ## Blocks that always connect all sites -/

/-- A connected list merges all parts. -/
private theorem merges_of_isWindow {S : List (Edge n)} (hS : IsWindow S) (l : Fin n → Fin n) :
    numLabels l - 1 ≤ merges l S := by
  classical
  obtain ⟨φ, h1, h2⟩ := mergeList_eq_comp S l
  have hadd := numLabels_mergeList_add_merges l S
  have hone : numLabels (mergeList S l) ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.1 ha
    obtain ⟨j, _, rfl⟩ := mem_image.1 hb
    by_contra hij
    obtain ⟨e, he, hc⟩ := Coins.exists_conflict_of_isWindow hS
      (V := univ.filter fun k => mergeList S l k = mergeList S l i) (by
        rintro (h | h)
        · exact notMem_empty i (h ▸ mem_filter.2 ⟨mem_univ i, rfl⟩)
        · exact hij ((mem_filter.1 (h ▸ mem_univ j)).2).symm)
    simp only [IsConflict, mem_filter, mem_univ, true_and, h1, h2 e he] at hc
    tauto
  omega

private theorem missesRarely_of_alwaysConnected {B : RandomSchedule n} (hB : B.AlwaysConnected) :
    B.MissesRarely 1 := fun l hm => by
  have hc : ((univ.image l).card : ℝ) - 1 = ((numLabels l - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by change 1 ≤ (univ.image l).card; omega), Nat.cast_one]
    rfl
  rw [missProb_eq, one_mul, two_rpow_neg, hc, Real.rpow_natCast, ← B.mean_const ((1 / 2 : ℝ) ^ (numLabels l - 1))]
  refine sum_le_sum fun ω _ => ?_
  by_cases hω : B.prob ω = 0
  · rw [hω, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (merges_of_isWindow (hB ω hω) l)) (B.prob_nonneg ω)

/-- A block that always connects all sites has colouring rate `1`. -/
theorem colouringRateConnected : ColouringRateConnected := fun _ B hB =>
  le_antisymm B.colouringRate_le_one
    (RandomSchedule.le_colouringRate zero_le_one le_rfl (missesRarely_of_alwaysConnected hB))

open Classical in
/-- One block that always connects all sites touches every site. -/
private theorem untouched_eq_empty (hq : 2 ≤ q) (hn : 2 ≤ n) {Bs : List (RandomSchedule n)}
    (h : 1 ≤ countBlocks RandomSchedule.AlwaysConnected Bs) (ω : (RandomSchedule.concat Bs).Ω)
    (hω : (RandomSchedule.concat Bs).prob ω ≠ 0) : untouched ((RandomSchedule.concat Bs).sched ω) = ∅ := by
  revert ω
  generalize hX : RandomSchedule.concat Bs = X
  intro ω hω
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hl : 1 < twirlConst q := by
    have : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    unfold twirlConst
    nlinarith
  have hc : 1 ≤ countBlocks (RandomSchedule.CrossesJointly 1) Bs :=
    h.trans (countBlocks_mono (fun B hB =>
      RandomSchedule.crossesJointly_of_le_crossingRate (crossingRateConnected n B hn hB).ge) Bs)
  have hm := mean_twirlConst_pow_untouched_le hn hq zero_le_one le_rfl Bs 1 hc (by simp)
  simp only [sub_self, pow_one, mul_zero, Real.exp_zero, add_zero, hX] at hm
  -- all terms of `E (λ^|U| - 1) ≤ 0` are nonnegative
  have hnn : ∀ ω ∈ univ, 0 ≤ X.prob ω * (twirlConst q ^ (untouched (X.sched ω)).card - 1) := fun ω _ =>
    mul_nonneg (X.prob_nonneg ω) (sub_nonneg.2 (one_le_pow₀ hl.le))
  have hsum : ∑ ω, X.prob ω * (twirlConst q ^ (untouched (X.sched ω)).card - 1) ≤ 0 := by
    have e := X.mean_sub (fun S => twirlConst q ^ (untouched S).card) fun _ => 1
    rw [X.mean_const] at e
    change X.mean (fun S => twirlConst q ^ (untouched S).card - 1) ≤ 0
    linarith
  have h0 := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hsum (sum_nonneg hnn)) ω (mem_univ ω)
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact absurd h0 hω
  · by_contra hU
    have := one_lt_pow₀ hl (card_pos.2 (nonempty_iff_ne_empty.2 hU)).ne'
    linarith

/-- **Upper side for a circuit that touches every site**: a bound on the mean sign kernel suffices. -/
private theorem momentLe_of_touched (hn : 1 ≤ n) (hq : 2 ≤ q) (X : RandomSchedule n) {b : ℝ}
    (hU : ∀ ω, X.prob ω ≠ 0 → untouched (X.sched ω) = ∅)
    (h : ∀ σ τ : Config n, parity σ = parity τ →
      X.mean (fun S => schedKernel q (gateList S) σ τ) ≤ b * sectorWeight q τ) : X.MomentLe q b := by
  have hch : X.channel q = mpMap fun σ τ => X.mean fun S => schedKernel q (gateList S) σ τ := by
    calc X.channel q
        = ∑ ω, (X.prob ω : ℂ) • mpMap fun σ τ => schedKernel q (gateList (X.sched ω)) σ τ := by
          refine sum_congr rfl fun ω _ => ?_
          by_cases hω : X.prob ω = 0
          · rw [hω, Complex.ofReal_zero, zero_smul, zero_smul]
          · rw [schedMoment_eq_mpMap hq (hU ω hω)]
      _ = _ := by simp only [mpMap_smul, mpMap_sum, RandomSchedule.mean]
  rw [momentLe_iff hn hq, hch, haarMap, mpMap_smul, mpMap_sub]
  refine isCPMap_mpMap hq fun σ τ => ?_
  unfold sectorKernel
  split_ifs with hst
  · exact sub_nonneg.2 (h σ τ hst)
  · rw [mean_kernel_parity hq X hst]
    simp

/-- **Blocks that always connect all sites.** -/
theorem connectedCriterion : ConnectedCriterion := by
  intro n q _ hq hn ε Bs R hε hε1 hR hlog
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hq0 : 0 < (q : ℝ) := by linarith
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  have hq2 : 0 < (q : ℝ) + 1 := by linarith
  have hA := two_le_chainConst (n := n) hq
  set Y := 1.72 * chainConst n q * ((q : ℝ) + 1) * n / (((q : ℝ) - 1) * ε) with hY
  have hY1 : 1 < Y := by
    rw [hY, lt_div_iff₀ (by positivity)]
    have ha : ((q : ℝ) - 1) * ε ≤ ((q : ℝ) + 1) * 1 := by gcongr; linarith
    have hb : (1 : ℝ) < 1.72 * chainConst n q * n := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hb hq2]
  set z := ((q : ℝ) + 1) ^ 2 / (4 * q) with hz
  have hz1 : 1 < z := by
    rw [hz, lt_div_iff₀ (by positivity)]
    nlinarith
  have hx : 0 < Real.log z := Real.log_pos hz1
  have hRpos : 1 ≤ R := by
    have : (0 : ℝ) < R := (div_pos (Real.log_pos hY1) hx).trans_le hlog
    exact_mod_cast this
  have hexp := exp_neg_le hx (by linarith : 0 < Y) (R := R) (by rwa [one_div, inv_mul_eq_div])
  have hdev : colourDev n q 1 R ≤ ε := by
    refine colourDev_le hq hn1 le_rfl hε hε1 (le_trans (le_of_eq ?_) hexp)
    have hr : 1 - 1 * pPrime (q : ℝ) = Real.exp (-Real.log z) := by
      rw [Real.exp_neg, Real.exp_log (by linarith), hz]
      unfold pPrime
      field_simp
      ring
    rw [hr, ← Real.exp_nat_mul]
    congr 1
    ring
  have hgood : R ≤ countBlocks (RandomSchedule.MissesRarely 1) Bs :=
    hR.trans (countBlocks_mono (fun _ hB => missesRarely_of_alwaysConnected hB) Bs)
  refine ⟨momentGe_of_missesRarely hq hn zero_le_one le_rfl hgood hdev, ?_⟩
  refine momentLe_of_touched hn1 hq _ (untouched_eq_empty hq hn (hRpos.trans hR)) fun σ τ h => ?_
  exact (mean_schedKernel_le_colourDev hq hn1 zero_le_one le_rfl hgood h).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sectorWeight_pos (by linarith) τ).le)

/-- `8.5 log (9/8) ≥ 1`. -/
private theorem one_le_log_nine_eighths : 1 ≤ 8.5 * Real.log (9 / 8) := by
  have h : Real.exp 1 ^ 2 ≤ (9 / 8 : ℝ) ^ 17 :=
    (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2).trans (by norm_num)
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at h2
  push_cast at h2
  linarith

/-- **Qubits**: `8.5 log (17.2 n/ε)` blocks that always connect all sites suffice. -/
theorem connectedCriterionQubit : ConnectedCriterionQubit := by
  intro n hn ε Bs R hε hε1 hR hlog
  refine connectedCriterion n 2 le_rfl hn ε Bs R hε hε1 hR (le_trans ?_ hlog)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hA := two_le_chainConst (n := n) (q := 2) le_rfl
  have hA' := chainConst_two_le hn
  have h9 : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  have h4 : Real.log (1.72 * chainConst n 2 * (((2 : ℕ) : ℝ) + 1) * n / ((((2 : ℕ) : ℝ) - 1) * ε)) ≤
      Real.log (17.2 * n / ε) := by
    push_cast
    refine Real.log_le_log (by norm_num; positivity) ?_
    rw [show ((2 : ℝ) - 1) * ε = ε by ring]
    gcongr
    linarith
  have hL : 0 ≤ Real.log (17.2 * n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have e : (((2 : ℕ) : ℝ) + 1) ^ 2 / (4 * ((2 : ℕ) : ℝ)) = 9 / 8 := by push_cast; norm_num
  rw [e, div_le_iff₀ h9]
  refine h4.trans ?_
  have := mul_le_mul_of_nonneg_right one_le_log_nine_eighths hL
  linarith

end StrongDesign

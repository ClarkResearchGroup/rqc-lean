import Designs.TwoCopies.VoterReduction.Coins
import Designs.TwoCopies.Criteria.ScheduleAverages
import Designs.Weak.Relative.SecondMoments.Merges

/-!
# The crossing rate of a random block

Proofs about `RandomSchedule.crossingRate` and `RandomSchedule.CrossesJointly`
(`Designs/Weak/Relative/SecondMoments/CriterionStatement.lean`).

## Main results

* `crossesJointly_of_le_crossingRate`, `le_crossingRate`: the crossing rate is the largest `κ ∈ [0, 1]` with
  `CrossesJointly κ`; in particular the supremum in its definition is attained.
* `CrossesJointly.crossesCuts`: a block that crosses jointly with rate `κ` crosses every cut with probability at least
  `κ`.
* `mean_untouched_le`, `mean_noJoin_le`: the condition for a partition of the sites, given by a labelling. The
  probability that no gate joining two parts touches a part of `J` is at most `(1 - κ)^|J|`, and the probability that no
  gate joins two parts is at most `(1 - κ)^(m - 1)` for `m` parts.
* `card_touched_le`: the gates of a list that join two parts touch at most twice as many parts as there are merges.
* `mean_pairPotential_le`: the mean of `pairPotential γ a` over a block is at most `(1 + r a)^m - 1 - r a m` with
  `r = 1 - κ γ/2`.
* `crossingRateConnected`, `crossingRateEdge`, `crossingRateThinned`: the crossing rate of three kinds of blocks.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-! ## The supremum is attained -/

namespace RandomSchedule

/-- The condition is weaker for smaller `κ`. -/
theorem CrossesJointly.mono {κ κ' : ℝ} {B : RandomSchedule n} (hB : B.CrossesJointly κ) (h : κ' ≤ κ) (h1 : κ ≤ 1) :
    B.CrossesJointly κ' := fun 𝒜 hne hd hu =>
  (hB 𝒜 hne hd hu).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)

private theorem crossesJointly_zero (B : RandomSchedule n) : B.CrossesJointly 0 := by
  intro 𝒜 _ _ _
  rw [sub_zero, one_pow]
  refine (B.mean_mono fun S => ?_).trans (B.mean_const 1).le
  split <;> norm_num

/-- The crossing rate satisfies the condition that defines it. -/
theorem crossingRate_mem (B : RandomSchedule n) :
    0 ≤ B.crossingRate ∧ B.crossingRate ≤ 1 ∧ B.CrossesJointly B.crossingRate := by
  have hclosed : IsClosed {κ : ℝ | B.CrossesJointly κ} := by
    simp only [CrossesJointly, Set.ofPred_forall]
    refine isClosed_iInter fun 𝒜 => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const (by fun_prop)
  have hset : {κ : ℝ | 0 ≤ κ ∧ κ ≤ 1 ∧ B.CrossesJointly κ} = Set.Icc 0 1 ∩ {κ | B.CrossesJointly κ} := by
    ext κ
    simp [and_assoc]
  have hc : IsCompact {κ : ℝ | 0 ≤ κ ∧ κ ≤ 1 ∧ B.CrossesJointly κ} := hset ▸ isCompact_Icc.inter_right hclosed
  exact hc.sSup_mem ⟨0, le_rfl, zero_le_one, B.crossesJointly_zero⟩

/-- The crossing rate is nonnegative. -/
theorem crossingRate_nonneg (B : RandomSchedule n) : 0 ≤ B.crossingRate := B.crossingRate_mem.1

/-- The crossing rate is at most one. -/
theorem crossingRate_le_one (B : RandomSchedule n) : B.crossingRate ≤ 1 := B.crossingRate_mem.2.1

/-- A block satisfies the condition for every `κ` up to its crossing rate. -/
theorem crossesJointly_of_le_crossingRate {κ : ℝ} {B : RandomSchedule n} (h : κ ≤ B.crossingRate) :
    B.CrossesJointly κ :=
  B.crossingRate_mem.2.2.mono h B.crossingRate_le_one

/-- The crossing rate is at least every `κ ∈ [0, 1]` that satisfies the condition. -/
theorem le_crossingRate {κ : ℝ} {B : RandomSchedule n} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (hB : B.CrossesJointly κ) :
    κ ≤ B.crossingRate :=
  le_csSup ⟨1, fun _ h => h.2.1⟩ ⟨h0, h1, hB⟩

/-- A block that crosses jointly with rate `κ` crosses every cut with probability at least `κ`. -/
theorem CrossesJointly.crossesCuts {κ : ℝ} {B : RandomSchedule n} (hB : B.CrossesJointly κ) : B.CrossesCuts κ := by
  classical
  intro A hA hAu
  have h := hB {A} (by simpa using hA) (by simp) (by simpa using hAu)
  have he : B.mean (fun S => if ∃ e ∈ S, IsConflict A e then 1 else 0) =
      1 - B.mean (fun S => if ∃ A' ∈ ({A} : Finset (Finset (Fin n))), ∃ e ∈ S, IsConflict A' e then 0 else 1) := by
    refine eq_sub_of_add_eq ((B.mean_add _ _).symm.trans (Eq.trans ?_ (B.mean_const 1)))
    refine congrArg B.mean (funext fun S => ?_)
    simp only [Finset.mem_singleton, exists_eq_left]
    split <;> norm_num
  rw [card_singleton, pow_one] at h
  have h' : κ ≤ B.mean (fun S => if ∃ e ∈ S, IsConflict A e then 1 else 0) := by
    rw [he]
    linarith
  convert h'

end RandomSchedule

/-! ## Partitions of the sites -/

/-- The labels that some gate of `S` joins to a different label. -/
def touched (l : Fin n → Fin n) (S : List (Edge n)) : Finset (Fin n) :=
  univ.filter fun c => ∃ e ∈ S, l e.1.1 ≠ l e.1.2 ∧ (l e.1.1 = c ∨ l e.1.2 = c)

private theorem touched_subset (l : Fin n → Fin n) (S : List (Edge n)) : touched l S ⊆ univ.image l := by
  intro c hc
  obtain ⟨e, _, _, h | h⟩ := (mem_filter.1 hc).2
  · exact h ▸ mem_image_of_mem _ (mem_univ _)
  · exact h ▸ mem_image_of_mem _ (mem_univ _)

/-- **Partition form.** For a set `J` of labels in use, not all of them, the probability that no gate joining two
different labels has an endpoint with label in `J` is at most `(1 - κ)^|J|`. -/
theorem mean_untouched_le {κ : ℝ} {B : RandomSchedule n} (hB : B.CrossesJointly κ) (l : Fin n → Fin n)
    {J : Finset (Fin n)} (hJ : J ⊂ univ.image l) :
    B.mean (fun S => if Disjoint J (touched l S) then 1 else 0) ≤ (1 - κ) ^ J.card := by
  classical
  set F : Fin n → Finset (Fin n) := fun c => univ.filter fun i => l i = c with hF
  have hmem : ∀ i c, i ∈ F c ↔ l i = c := fun i c => by simp [hF]
  have hne : ∀ c ∈ J, (F c).Nonempty := fun c hc => by
    obtain ⟨i, _, hi⟩ := mem_image.1 (hJ.1 hc)
    exact ⟨i, (hmem i c).2 hi⟩
  have hinj : Set.InjOn F J := fun c hc c' _ h => by
    obtain ⟨i, hi⟩ := hne c hc
    exact ((hmem i c).1 hi).symm.trans ((hmem i c').1 (h ▸ hi))
  have h := hB (J.image F) (by simpa using hne) ?_ ?_
  · rw [card_image_of_injOn hinj] at h
    refine (B.mean_mono fun S => ?_).trans h
    by_cases hd : Disjoint J (touched l S)
    · rw [ite_eq_left hd, ite_eq_right]
      rintro ⟨A, hA, e, he, hc⟩
      obtain ⟨c, hcJ, rfl⟩ := mem_image.1 hA
      simp only [IsConflict, hmem] at hc
      refine disjoint_left.1 hd hcJ (mem_filter.2 ⟨mem_univ _, e, he, ?_⟩)
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun h => h2 (h ▸ h1), Or.inl h1⟩
      · exact ⟨fun h => h1 (h.trans h2), Or.inr h2⟩
    · rw [ite_eq_right hd]
      split <;> norm_num
  · intro A hA A' hA' hAA'
    obtain ⟨c, _, rfl⟩ := mem_image.1 (mem_coe.1 hA)
    obtain ⟨c', _, rfl⟩ := mem_image.1 (mem_coe.1 hA')
    refine disjoint_left.2 fun i hi hi' => hAA' ?_
    rw [← (hmem i c).1 hi, ← (hmem i c').1 hi']
  · intro hu
    obtain ⟨c, hc, hcJ⟩ := exists_of_ssubset hJ
    obtain ⟨i, _, rfl⟩ := mem_image.1 hc
    have hi : i ∈ (J.image F).biUnion id := hu ▸ mem_univ i
    obtain ⟨A, hA, hiA⟩ := mem_biUnion.1 hi
    obtain ⟨c, hcJ', rfl⟩ := mem_image.1 hA
    exact hcJ (((hmem i c).1 hiA).symm ▸ hcJ')

/-- With `m` parts, the probability that no gate joins two different parts is at most `(1 - κ)^(m - 1)`. -/
theorem mean_noJoin_le {κ : ℝ} {B : RandomSchedule n} (hB : B.CrossesJointly κ) (l : Fin n → Fin n)
    (hm : 1 ≤ numLabels l) :
    B.mean (fun S => if ∃ e ∈ S, l e.1.1 ≠ l e.1.2 then 0 else 1) ≤ (1 - κ) ^ (numLabels l - 1) := by
  obtain ⟨c, hc⟩ := card_pos.1 hm
  have h := mean_untouched_le hB l (erase_ssubset hc)
  rw [card_erase_of_mem hc] at h
  refine (B.mean_mono fun S => ?_).trans h
  by_cases he : ∃ e ∈ S, l e.1.1 ≠ l e.1.2
  · rw [ite_eq_left he]
    split <;> norm_num
  · rw [ite_eq_right he, ite_eq_left]
    refine disjoint_left.2 fun c' _ hc' => he ?_
    obtain ⟨e, heS, hne, _⟩ := (mem_filter.1 hc').2
    exact ⟨e, heS, hne⟩

/-! ## Merges and touched parts -/

private theorem mergeList_eq_comp : ∀ (S : List (Edge n)) (l : Fin n → Fin n),
    ∃ φ : Fin n → Fin n, (∀ i, mergeList S l i = φ (l i)) ∧ ∀ e ∈ S, φ (l e.1.1) = φ (l e.1.2)
  | [], l => ⟨id, fun _ => rfl, by simp⟩
  | e :: S, l => by
    obtain ⟨φ, h1, h2⟩ := mergeList_eq_comp S fun i => if l i = l e.1.1 then l e.1.2 else l i
    refine ⟨fun c => φ (if c = l e.1.1 then l e.1.2 else c), h1, fun e' he' => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · simp
    · exact h2 e' he'

/-- The number of parts after the gates of `S`, plus the number of merges, is the number of parts before. -/
theorem numLabels_mergeList_add_merges (l : Fin n → Fin n) (S : List (Edge n)) :
    numLabels (mergeList S l) + merges l S = numLabels l := by
  obtain ⟨φ, h1, _⟩ := mergeList_eq_comp S l
  have : numLabels (mergeList S l) ≤ numLabels l := by
    have he : univ.image (mergeList S l) = (univ.image l).image φ := by
      rw [image_image]
      exact image_congr fun i _ => h1 i
    rw [numLabels, he]
    exact card_image_le
  rw [merges]
  omega

/-- At least one part is left. -/
theorem merges_lt (l : Fin n → Fin n) (S : List (Edge n)) (hm : 1 ≤ numLabels l) : merges l S < numLabels l := by
  have h := numLabels_mergeList_add_merges l S
  obtain ⟨c, hc⟩ := card_pos.1 hm
  obtain ⟨i, _, _⟩ := mem_image.1 hc
  have : 0 < numLabels (mergeList S l) := card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ i)⟩
  omega

/-- The gates of `S` that join two parts touch at most twice as many parts as there are merges. -/
theorem card_touched_le (l : Fin n → Fin n) (S : List (Edge n)) : (touched l S).card ≤ 2 * merges l S := by
  obtain ⟨φ, h1, h2⟩ := mergeList_eq_comp S l
  have hadd := numLabels_mergeList_add_merges l S
  have he : univ.image (mergeList S l) = (univ.image l).image φ := by
    rw [image_image]
    exact image_congr fun i _ => h1 i
  have hsplit : (univ.image l).image φ ⊆ (univ.image l \ touched l S).image φ ∪ (touched l S).image φ := by
    rw [← image_union, sdiff_union_of_subset (touched_subset l S)]
  have hle := (card_le_card hsplit).trans (card_union_le _ _)
  have hsd : ((univ.image l \ touched l S).image φ).card ≤ numLabels l - (touched l S).card :=
    card_image_le.trans (card_sdiff_of_subset (touched_subset l S)).le
  have hT : (touched l S).card ≤ numLabels l := card_le_card (touched_subset l S)
  have hhalf : 2 * ((touched l S).image φ).card ≤ (touched l S).card := by
    refine mul_card_image_le_card _ _ fun d hd => ?_
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hd
    obtain ⟨e, heS, hne, h⟩ := (mem_filter.1 hc).2
    have hφ := h2 e heS
    refine (card_pair hne).symm.le.trans (card_le_card fun x hx => ?_)
    have ha : l e.1.1 ∈ touched l S := mem_filter.2 ⟨mem_univ _, e, heS, hne, Or.inl rfl⟩
    have hb : l e.1.2 ∈ touched l S := mem_filter.2 ⟨mem_univ _, e, heS, hne, Or.inr rfl⟩
    rcases mem_insert.1 hx with rfl | hx
    · refine mem_filter.2 ⟨ha, ?_⟩
      rcases h with h | h
      · rw [h]
      · rw [hφ, h]
    · rw [mem_singleton.1 hx]
      refine mem_filter.2 ⟨hb, ?_⟩
      rcases h with h | h
      · rw [← hφ, h]
      · rw [h]
  rw [numLabels, he] at hadd
  omega

/-! ## One block of the potential argument -/

/-- `(1 + a)^m y^k + a γ k/2` decreases in `k` up to `2 (m - 1)`, for `y² = 1 - γ a/(1 + a)`. -/
private theorem step_antitone {γ a y : ℝ} (hγ1 : γ ≤ 1) (ha : 0 ≤ a) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hy : (1 + a) * y ^ 2 = 1 + a - γ * a) {m k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ 2 * (m - 1)) (hm : 1 ≤ m) :
    (1 + a) ^ m * y ^ k' + a * γ * k' / 2 ≤ (1 + a) ^ m * y ^ k + a * γ * k / 2 := by
  induction k', hk using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    refine le_trans ?_ (ih (by omega))
    have h1 : 1 ≤ (1 + a) * y ^ 2 := by
      rw [hy]
      nlinarith only [mul_le_mul_of_nonneg_right hγ1 ha]
    have h2 : (1 + a) ≤ (1 + a) ^ m * y ^ j := by
      calc (1 + a) = (1 + a) * 1 := (mul_one _).symm
        _ ≤ (1 + a) * ((1 + a) * y ^ 2) ^ (m - 1) :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (by linarith)
        _ = (1 + a) ^ m * y ^ (2 * (m - 1)) := by
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            rw [Nat.add_sub_cancel, mul_pow, ← pow_mul, pow_succ]
            ring
        _ ≤ (1 + a) ^ m * y ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy0 hy1 (by omega)) (pow_nonneg (by linarith) _)
    have h3 : a * γ / 2 ≤ (1 + a) * (1 - y) := by
      nlinarith only [hy, mul_nonneg (by linarith : 0 ≤ 1 + a) (sq_nonneg (1 - y))]
    have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hy1)
    rw [pow_succ]
    push_cast
    nlinarith only [h3, h4]

/-- Chance `x` for each label of `s` to be drawn, `y = 1 - x`: no drawn label is in `T` with probability `y^|T|`. -/
private theorem sum_powerset_disjoint {ι : Type*} [DecidableEq ι] {x y : ℝ} (hxy : x + y = 1) {s T : Finset ι}
    (hT : T ⊆ s) :
    ∑ A ∈ s.powerset, x ^ A.card * y ^ (s.card - A.card) * (if Disjoint A T then 1 else 0) = y ^ T.card := by
  have hf : s.powerset.filter (fun A => Disjoint A T) = (s \ T).powerset := by
    ext A
    simp only [mem_filter, mem_powerset, subset_sdiff]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, hf]
  have hc : (s \ T).card + T.card = s.card := card_sdiff_add_card_eq_card hT
  calc ∑ A ∈ (s \ T).powerset, x ^ A.card * y ^ (s.card - A.card)
      = ∑ A ∈ (s \ T).powerset, x ^ A.card * y ^ ((s \ T).card - A.card) * y ^ T.card := by
        refine sum_congr rfl fun A hA => ?_
        have := card_le_card (mem_powerset.1 hA)
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
    _ = y ^ T.card := by rw [← sum_mul, sum_pow_mul_eq_add_pow, hxy, one_pow, one_mul]

private theorem sum_powerset_card_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : Finset ι → ℝ) :
    ∑ A ∈ s.powerset, (if A.card = 1 then f A else 0) = ∑ c ∈ s, f {c} := by
  rw [← sum_filter, ← powersetCard_eq_filter, powersetCard_one, sum_map]
  rfl

/-- First-order lower bound for a power. -/
private theorem pow_add_le_pow {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ∀ m : ℕ, u ^ (m + 1) + (m + 1) * u ^ m * (v - u) ≤ v ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    have ih := mul_le_mul_of_nonneg_right (pow_add_le_pow hu huv m) (hu.trans huv)
    have h2 : 0 ≤ ((m : ℝ) + 1) * u ^ m * (v - u) ^ 2 := by positivity
    rw [pow_succ v (m + 1)]
    refine le_trans ?_ ih
    push_cast
    have e : (u ^ (m + 1) + ((m : ℝ) + 1) * u ^ m * (v - u)) * v -
        (u ^ (m + 1 + 1) + ((m : ℝ) + 1 + 1) * u ^ (m + 1) * (v - u)) = ((m : ℝ) + 1) * u ^ m * (v - u) ^ 2 := by
      ring
    linarith

/-- `(1 - x κ)^m + x^m κ (1 - κ)^(m-1) ≤ (1 - κ t/2)^m` for `t = 2x - x²` and `m ≥ 2`. -/
private theorem bracket_le {κ x : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    (1 - x * κ) ^ m + x ^ m * (κ * (1 - κ) ^ (m - 1)) ≤ (1 - κ * (2 * x - x ^ 2) / 2) ^ m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  have hxκ : x * κ ≤ κ := mul_le_of_le_one_left hκ0 hx1
  have hu : 0 ≤ 1 - x * κ := by linarith
  have hκx : 0 ≤ κ * x ^ 2 := by positivity
  have h := pow_add_le_pow hu (v := 1 - κ * (2 * x - x ^ 2) / 2) (by linarith) (j + 1)
  refine le_trans ?_ h
  have h1 : (1 - κ) ^ (j + 1) ≤ (1 - x * κ) ^ (j + 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : x ^ (j + 2) ≤ x ^ 2 := pow_le_pow_of_le_one hx0 hx1 (by omega)
  have hp : 0 ≤ (1 - x * κ) ^ (j + 1) := pow_nonneg hu _
  have h3 : x ^ (j + 2) * (κ * (1 - κ) ^ (j + 1)) ≤ x ^ 2 * (κ * (1 - x * κ) ^ (j + 1)) :=
    mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 hκ0) (mul_nonneg hκ0 (pow_nonneg (by linarith) _)) (sq_nonneg x)
  have h4 : 0 ≤ (j : ℝ) * ((1 - x * κ) ^ (j + 1) * (κ * x ^ 2)) := by positivity
  have hj : j + 2 - 1 = j + 1 := rfl
  rw [hj]
  push_cast
  nlinarith only [h3, h4]

/-- **One random block.** For a partition into `m` parts and a block that crosses jointly with rate `κ`, the mean of the
potential after the block is at most `(1 + r a)^m - 1 - r a m` with `r = 1 - κ γ/2`. -/
theorem mean_pairPotential_le {κ γ a : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ha : 0 ≤ a)
    {B : RandomSchedule n} (hB : B.CrossesJointly κ) (l : Fin n → Fin n) (hm : 1 ≤ numLabels l) :
    B.mean (fun S => pairPotential γ a (numLabels l) (merges l S)) ≤
      (1 + (1 - κ * γ / 2) * a) ^ numLabels l - 1 - (1 - κ * γ / 2) * a * numLabels l := by
  classical
  set L := univ.image l with hL
  have hLm : L.card = numLabels l := rfl
  have hlt := fun S => merges_lt l S hm
  have hT := card_touched_le l
  have hm0 := hm
  generalize numLabels l = m at *
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · obtain rfl : m = 1 := by omega
    have h0 : ∀ S, merges l S = 0 := fun S => by have := hlt S; omega
    simp only [h0, pairPotential]
    rw [B.mean_const]
    norm_num
  have ha1 : 0 < 1 + a := by linarith
  set t := γ * a / (1 + a) with ht
  have hta : (1 + a) * t = γ * a := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one ha1]
    nlinarith only [mul_le_mul_of_nonneg_right hγ1 ha]
  set y := Real.sqrt (1 - t) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hy1 : y ≤ 1 := by nlinarith only [hy2, ht0, hy0]
  have hya : (1 + a) * y ^ 2 = 1 + a - γ * a := by rw [hy2, mul_sub, hta, mul_one]
  set x := 1 - y with hx
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hxy : x + y = 1 := by linarith
  have htx : t = 2 * x - x ^ 2 := by rw [hx]; nlinarith only [hy2]
  -- the coefficients of the expansion
  set w : Finset (Fin n) → ℝ := fun A =>
    (1 + a) ^ m * (x ^ A.card * y ^ (m - A.card)) - if A.card = 1 then a * γ / 2 else 0 with hw
  have hw0 : ∀ A, 0 ≤ w A := fun A => by
    simp only [hw]
    split_ifs with hA
    · have h := step_antitone hγ1 ha hy0 hy1 hya (m := m) (k := m - 1) (k' := m - 1 + 1) (by omega) (by omega) hm0
      push_cast [pow_succ] at h
      rw [hA, pow_one, hx]
      nlinarith only [h]
    · rw [sub_zero]
      positivity
  -- pointwise bound
  have hpt : ∀ S, pairPotential γ a m (merges l S) ≤
      ∑ A ∈ L.powerset, w A * (if Disjoint A (touched l S) then 1 else 0) + (a * γ * m / 2 - 1 - a * m) := fun S => by
    have h1 := step_antitone hγ1 ha hy0 hy1 hya (m := m) (hT S) (by have := hlt S; omega) hm0
    have h2 := sum_powerset_disjoint hxy (touched_subset l S)
    have h3 : ∑ c ∈ L, (if Disjoint {c} (touched l S) then (1 : ℝ) else 0) = m - (touched l S).card := by
      simp only [disjoint_singleton_left]
      rw [sum_boole, filter_notMem_eq_sdiff, card_sdiff_of_subset (touched_subset l S), hLm,
        Nat.cast_sub (hLm ▸ card_le_card (touched_subset l S))]
    have h4 : ∑ A ∈ L.powerset, w A * (if Disjoint A (touched l S) then 1 else 0) =
        (1 + a) ^ m * y ^ (touched l S).card - a * γ / 2 * (m - (touched l S).card) := by
      rw [← h2, ← h3, ← sum_powerset_card_one L fun A => if Disjoint A (touched l S) then (1 : ℝ) else 0, mul_sum,
        mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun A _ => ?_
      rw [← hL, hLm]
      simp only [hw]
      split_ifs <;> ring
    rw [h4, pairPotential, ← ht, ← hy2, ← pow_mul]
    push_cast at h1
    linarith
  refine (B.mean_mono hpt).trans ?_
  rw [B.mean_add, B.mean_const, B.mean_sum]
  -- insert the probability bounds
  have hP : ∀ A ∈ L.powerset, B.mean (fun S => w A * (if Disjoint A (touched l S) then 1 else 0)) ≤
      w A * ((1 - κ) ^ A.card + if A = L then κ * (1 - κ) ^ (m - 1) else 0) := fun A hA => by
    rw [B.mean_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 A)
    split_ifs with hAL
    · obtain ⟨c, hc⟩ : L.Nonempty := card_pos.1 (by omega)
      have h := mean_untouched_le hB l (erase_ssubset hc)
      rw [card_erase_of_mem hc, hLm] at h
      have e : (1 - κ) ^ A.card + κ * (1 - κ) ^ (m - 1) = (1 - κ) ^ (m - 1) := by
        rw [hAL, hLm]
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
      rw [e]
      refine (B.mean_mono fun S => ?_).trans h
      by_cases hd : Disjoint A (touched l S)
      · rw [ite_eq_left hd, ite_eq_left (hd.mono_left (hAL ▸ erase_subset _ _))]
      · rw [ite_eq_right hd]
        split <;> norm_num
    · rw [add_zero]
      exact mean_untouched_le hB l (Finset.ssubset_iff_subset_ne.2 ⟨mem_powerset.1 hA, hAL⟩)
  refine (add_le_add_left (sum_le_sum hP) _).trans ?_
  -- evaluate the sum
  have hs1 : ∑ A ∈ L.powerset, x ^ A.card * y ^ (m - A.card) * (1 - κ) ^ A.card = (1 - x * κ) ^ m := by
    have h := sum_pow_mul_eq_add_pow (x * (1 - κ)) y L
    rw [hLm] at h
    rw [show 1 - x * κ = x * (1 - κ) + y by rw [hx]; ring, ← h]
    exact sum_congr rfl fun A _ => by rw [mul_pow]; ring
  have hs2 : ∑ A ∈ L.powerset, (if A.card = 1 then (1 - κ) ^ A.card else 0) = m * (1 - κ) := by
    rw [sum_powerset_card_one L fun A => (1 - κ) ^ A.card]
    simp only [card_singleton, pow_one, sum_const, nsmul_eq_mul, hLm]
  have hs3 : ∑ A ∈ L.powerset, w A * (if A = L then κ * (1 - κ) ^ (m - 1) else 0) =
      (1 + a) ^ m * (x ^ m * (κ * (1 - κ) ^ (m - 1))) := by
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq' L.powerset L, ite_eq_left (mem_powerset_self L)]
    simp only [hw, hLm]
    rw [ite_eq_right (by omega), Nat.sub_self]
    ring
  have hsum : ∑ A ∈ L.powerset, w A * ((1 - κ) ^ A.card + if A = L then κ * (1 - κ) ^ (m - 1) else 0) =
      (1 + a) ^ m * ((1 - x * κ) ^ m + x ^ m * (κ * (1 - κ) ^ (m - 1))) - a * γ / 2 * (m * (1 - κ)) := by
    simp only [mul_add]
    rw [sum_add_distrib, hs3, ← hs1, ← hs2, mul_sum, mul_sum, add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun A _ => ?_
    simp only [hw]
    split_ifs <;> ring
  rw [hsum]
  have hb := mul_le_mul_of_nonneg_left (bracket_le hκ0 hκ1 hx0 hx1 hm2) (pow_nonneg ha1.le m)
  rw [← htx, ← mul_pow, show (1 + a) * (1 - κ * t / 2) = 1 + (1 - κ * γ / 2) * a by
    linear_combination (-κ / 2) * hta] at hb
  linarith

/-! ## Crossing rates of three kinds of blocks -/

/-- A block that connects all sites with probability one has crossing rate `1`. -/
theorem crossingRateConnected : CrossingRateConnected := by
  classical
  intro n B _ hB
  refine le_antisymm B.crossingRate_le_one (RandomSchedule.le_crossingRate zero_le_one le_rfl ?_)
  intro 𝒜 hne _ hu
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
  · rw [card_empty, pow_zero]
    refine (B.mean_mono fun S => ?_).trans (B.mean_const 1).le
    split <;> norm_num
  · rw [sub_self, zero_pow (card_pos.2 ⟨A, hA⟩).ne']
    refine (sum_eq_zero fun ω _ => ?_).le
    by_cases hω : B.prob ω = 0
    · rw [hω, zero_mul]
    · have hAbs : ¬ Absorbed A := by
        rintro (h | h)
        · exact (hne A hA).ne_empty h
        · exact hu (univ_subset_iff.1 (h ▸ subset_biUnion_of_mem id hA))
      obtain ⟨e, he, hc⟩ := Coins.exists_conflict_of_isWindow (hB ω hω) hAbs
      beta_reduce
      split_ifs with h
      · exact mul_zero _
      · exact absurd ⟨A, hA, e, he, hc⟩ h

/-- An edge crosses the boundary of at most two of a family of disjoint sets. -/
private theorem card_conflict_le_two {𝒜 : Finset (Finset (Fin n))}
    (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id) (e : Edge n) [DecidablePred fun A => IsConflict A e] :
    (𝒜.filter fun A => IsConflict A e).card ≤ 2 := by
  classical
  have h1 : ∀ i, (𝒜.filter fun A => i ∈ A).card ≤ 1 := fun i => card_le_one.2 fun A hA A' hA' => by
    rw [mem_filter] at hA hA'
    by_contra h
    exact disjoint_left.1 (hd (mem_coe.2 hA.1) (mem_coe.2 hA'.1) h) hA.2 hA'.2
  have hs : (𝒜.filter fun A => IsConflict A e) ⊆ (𝒜.filter fun A => e.1.1 ∈ A) ∪ 𝒜.filter fun A => e.1.2 ∈ A := by
    intro A hA
    rw [mem_filter] at hA
    rcases hA.2 with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hA.1, h.1⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hA.1, h.2⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  have := h1 e.1.1
  have := h1 e.1.2
  omega

/-- One random edge whose cuts all have weight at least `c` has crossing rate at least `c/2`. -/
theorem crossingRateEdge : CrossingRateEdge := by
  classical
  intro n w h0 h1 c hn hc hcut
  have hc1 : c ≤ 1 := by
    have hA : ¬ Absorbed ({⟨0, by omega⟩} : Finset (Fin n)) := by
      rintro (h | h)
      · exact singleton_ne_empty _ h
      · have := congrArg card h
        simp at this
        omega
    refine (hcut _ hA).trans (le_trans ?_ h1.le)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => h0 e
  refine RandomSchedule.le_crossingRate (by linarith) (by linarith) ?_
  intro 𝒜 hne hd hu
  have hAbs : ∀ A ∈ 𝒜, ¬ Absorbed A := by
    rintro A hA (h | h)
    · exact (hne A hA).ne_empty h
    · exact hu (univ_subset_iff.1 (h ▸ subset_biUnion_of_mem id hA))
  have hsum : (𝒜.card : ℝ) * c ≤ ∑ e, w e * (𝒜.filter fun A => IsConflict A e).card := by
    calc (𝒜.card : ℝ) * c = ∑ _A ∈ 𝒜, c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ 𝒜, cutW w A := sum_le_sum fun A hA => hcut A (hAbs A hA)
      _ = ∑ e, w e * (𝒜.filter fun A => IsConflict A e).card := by
          simp only [cutW, sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun e _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hb := one_add_mul_le_pow (a := -(c / 2)) (by linarith) 𝒜.card
  rw [← sub_eq_add_neg 1 (c / 2)] at hb
  refine le_trans ?_ hb
  change ∑ e, w e * (if ∃ A ∈ 𝒜, ∃ e' ∈ [e], IsConflict A e' then 0 else 1) ≤ _
  have hpt : ∀ e, w e * (if ∃ A ∈ 𝒜, ∃ e' ∈ [e], IsConflict A e' then (0 : ℝ) else 1) ≤
      w e - w e * (𝒜.filter fun A => IsConflict A e).card / 2 := fun e => by
    simp only [List.mem_singleton, exists_eq_left]
    split_ifs with h
    · have h2 : ((𝒜.filter fun A => IsConflict A e).card : ℝ) ≤ 2 := by exact_mod_cast card_conflict_le_two hd e
      nlinarith only [mul_le_mul_of_nonneg_left h2 (h0 e)]
    · have : (𝒜.filter fun A => IsConflict A e) = ∅ := filter_eq_empty_iff.2 fun A hA hc => h ⟨A, hA, hc⟩
      rw [this]
      simp
  refine (sum_le_sum fun e _ => hpt e).trans ?_
  rw [sum_sub_distrib, h1, ← sum_div]
  linarith

/-- The probability that no gate with the property `P` is kept. -/
private theorem mean_thinned {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (P : Edge n → Prop) [DecidablePred P] :
    ∀ S : List (Edge n), (thinned p h0 h1 S).mean (fun T => if ∃ e ∈ T, P e then 0 else 1) =
      (1 - p) ^ S.countP fun e => decide (P e)
  | [] => by
    rw [thinned, RandomSchedule.mean_fixed]
    simp
  | e :: S => by
    have ih := mean_thinned h0 h1 P S
    rw [thinned, RandomSchedule.mean_append]
    change ∑ b : Bool, (if b then p else 1 - p) * (thinned p h0 h1 S).mean
      (fun T => if ∃ e' ∈ (if b then [e] else []) ++ T, P e' then 0 else 1) = _
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, List.nil_append, List.singleton_append, List.mem_cons,
      exists_eq_or_imp]
    rw [ih]
    by_cases he : P e
    · simp only [he, true_or, ite_true]
      rw [RandomSchedule.mean_const, List.countP_cons_of_pos (by simpa using he), pow_succ]
      ring
    · simp only [he, false_or]
      rw [ih, List.countP_cons_of_neg (by simpa using he)]
      ring

/-- Identify the values of `f` at the two endpoints of every gate of `S`. The number of values drops by at most the
number of gates at which `f` takes two different values. -/
private theorem exists_glue {α : Type*} [DecidableEq α] : ∀ (S : List (Edge n)) (f : Fin n → α),
    ∃ ψ : α → α, (∀ e ∈ S, ψ (f e.1.1) = ψ (f e.1.2)) ∧
      (univ.image f).card ≤ (univ.image fun i => ψ (f i)).card + S.countP fun e => decide (f e.1.1 ≠ f e.1.2)
  | [], f => ⟨id, by simp, by simp⟩
  | e :: S, f => by
    set φ : α → α := fun c => if c = f e.1.1 then f e.1.2 else c with hφ
    obtain ⟨ψ, h1, h2⟩ := exists_glue S fun i => φ (f i)
    have hcount : (S.countP fun e' => decide (φ (f e'.1.1) ≠ φ (f e'.1.2))) ≤
        S.countP fun e' => decide (f e'.1.1 ≠ f e'.1.2) :=
      List.countP_mono_left fun e' _ h => by
        simp only [decide_eq_true_eq] at h ⊢
        exact fun h' => h (congrArg φ h')
    refine ⟨fun c => ψ (φ c), fun e' he' => ?_, ?_⟩
    · rcases List.mem_cons.1 he' with rfl | he'
      · simp [hφ]
      · exact h1 e' he'
    · by_cases he : f e.1.1 = f e.1.2
      · have hid : ∀ c, φ c = c := fun c => by
          simp only [hφ]
          split_ifs with h
          · rw [h, he]
          · rfl
        rw [List.countP_cons_of_neg (by simpa using he)]
        simp only [hid] at h2 ⊢
        exact h2
      · rw [List.countP_cons_of_pos (by simpa using he)]
        have hs : univ.image f ⊆ insert (f e.1.1) (univ.image fun i => φ (f i)) := by
          intro c hc
          obtain ⟨i, _, rfl⟩ := mem_image.1 hc
          by_cases hi : f i = f e.1.1
          · exact hi ▸ mem_insert_self _ _
          · exact mem_insert_of_mem (mem_image.2 ⟨i, mem_univ _, by simp [hφ, hi]⟩)
        have := (card_le_card hs).trans (card_insert_le _ _)
        beta_reduce at h2 ⊢
        omega

/-- A connected list has at least `|𝒜|` gates that cross the boundary of a set of `𝒜`. -/
private theorem card_le_countP_of_isWindow {S : List (Edge n)} (hS : IsWindow S) {𝒜 : Finset (Finset (Fin n))}
    (hne : ∀ A ∈ 𝒜, A.Nonempty) (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id) (hu : 𝒜.biUnion id ≠ univ)
    [DecidablePred fun e : Edge n => ∃ A ∈ 𝒜, IsConflict A e] :
    𝒜.card ≤ S.countP fun e => decide (∃ A ∈ 𝒜, IsConflict A e) := by
  classical
  set f : Fin n → Finset (Finset (Fin n)) := fun i => 𝒜.filter fun A => i ∈ A with hf
  obtain ⟨ψ, h1, h2⟩ := exists_glue S f
  obtain ⟨r, hr⟩ : ∃ r, r ∉ 𝒜.biUnion id := by
    by_contra h
    push Not at h
    exact hu (eq_univ_of_forall h)
  -- the glued function is constant
  have hone : (univ.image fun i => ψ (f i)).card ≤ 1 := by
    have hall : (univ.filter fun i => ψ (f i) = ψ (f r)) = univ := by
      by_contra hV
      obtain ⟨e, he, hc⟩ := Coins.exists_conflict_of_isWindow hS (V := univ.filter fun i => ψ (f i) = ψ (f r)) (by
        rintro (h | h)
        · exact (h ▸ mem_filter.2 ⟨mem_univ r, rfl⟩ : r ∈ (∅ : Finset (Fin n))) |> notMem_empty r
        · exact hV h)
      simp only [IsConflict, mem_filter, mem_univ, true_and, h1 e he] at hc
      tauto
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.1 ha
    obtain ⟨j, _, rfl⟩ := mem_image.1 hb
    exact ((mem_filter.1 (hall ▸ mem_univ i)).2).trans ((mem_filter.1 (hall ▸ mem_univ j)).2).symm
  -- `f` takes the value `∅` and the values `{A}`
  have hsub : insert ∅ (𝒜.image fun A => ({A} : Finset (Finset (Fin n)))) ⊆ univ.image f := by
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · refine mem_image.2 ⟨r, mem_univ _, filter_eq_empty_iff.2 fun A hA hrA => hr ?_⟩
      exact mem_biUnion.2 ⟨A, hA, hrA⟩
    · obtain ⟨A, hA, rfl⟩ := mem_image.1 hc
      obtain ⟨i, hi⟩ := hne A hA
      refine mem_image.2 ⟨i, mem_univ _, ?_⟩
      ext A'
      simp only [hf, mem_filter, mem_singleton]
      refine ⟨fun h => ?_, fun h => h ▸ ⟨hA, hi⟩⟩
      by_contra hAA
      exact disjoint_left.1 (hd (mem_coe.2 h.1) (mem_coe.2 hA) hAA) h.2 hi
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (by simp), card_image_of_injective _ singleton_injective] at hcard
  have hcount : (S.countP fun e => decide (f e.1.1 ≠ f e.1.2)) ≤
      S.countP fun e => decide (∃ A ∈ 𝒜, IsConflict A e) :=
    List.countP_mono_left fun e _ h => by
      simp only [decide_eq_true_eq] at h ⊢
      by_contra hno
      refine h (filter_congr fun A hA => ?_)
      by_contra hiff
      refine hno ⟨A, hA, ?_⟩
      unfold IsConflict
      tauto
  omega

/-- A connected list whose gates are present independently with probability `p` has crossing rate at least `p`. -/
theorem crossingRateThinned : CrossingRateThinned := by
  classical
  intro n p h0 h1 S _ hS
  refine RandomSchedule.le_crossingRate h0 h1 fun 𝒜 hne hd hu => ?_
  have h := mean_thinned h0 h1 (fun e : Edge n => ∃ A ∈ 𝒜, IsConflict A e) S
  have he : ∀ T : List (Edge n), (∃ A ∈ 𝒜, ∃ e ∈ T, IsConflict A e) ↔ ∃ e ∈ T, ∃ A ∈ 𝒜, IsConflict A e := fun T =>
    ⟨fun ⟨A, hA, e, he, hc⟩ => ⟨e, he, A, hA, hc⟩, fun ⟨e, he, A, hA, hc⟩ => ⟨A, hA, e, he, hc⟩⟩
  simp only [he]
  rw [h]
  exact pow_le_pow_of_le_one (by linarith) (by linarith) (card_le_countP_of_isWindow hS hne hd hu)

end StrongDesign

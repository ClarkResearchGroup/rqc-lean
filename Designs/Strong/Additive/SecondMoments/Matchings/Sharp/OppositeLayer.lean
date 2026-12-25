import Designs.Strong.Additive.HigherMoments.Matchings.SetAverages
import Designs.Strong.Additive.SecondMoments.Matchings.MatchingLayer
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeCount
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeGates
import Designs.TwoCopies.SupportCoupling.Coupling
import Results.Strong.Additive.SecondMoments.Matchings

/-!
# One layer of a random perfect matching contracts the inverse size of the support

Let `V ⊆ W` be nonempty sets of sites, and run the support chain from both through one layer of gates on a uniformly
random perfect matching, with the same outcomes. The mean of `1/|V'| - 1/|W'|` after the layer is at most
`ρ (1/|V| - 1/|W|)` with `ρ = matchingRate q`.

Proof. Given the matching, the size of `V'` depends only on the number `o` of pairs that meet `V`, and
`LayerGates.invSize_sub_le` compares the difference of the means with `1/o - 1/o'`. The mean of `1/o` over the matching
is `PairCount.invOcc`, and `PairCount.invOcc_sub_le` compares its differences with `1/|V| - 1/|W|`.

## Main results

* `suppEx_card`: the law of the size of the support after a list of disjoint gates.
* `permAvg_suppEx_le`: one layer.
* `matchAvg_suppEx_le`: `T` layers, with the factor `ρ^T`.
-/

open Finset

noncomputable section

namespace StrongDesign

open Graphical StrongKDesign LayerGates PairCount

variable {n q : ℕ}

/-! ## Disjoint gates -/

/-- The number of gates of `B` that meet `V`. -/
def meetCount (V : Finset (Fin n)) (B : List (Edge n)) : ℕ :=
  B.countP fun e => decide (e.1.1 ∈ V) || decide (e.1.2 ∈ V)

/-- The sites of `V` that no gate of `B` touches. -/
def freeSites (V : Finset (Fin n)) (B : List (Edge n)) : Finset (Fin n) :=
  V.filter fun x => ∀ e ∈ B, e.1.1 ≠ x ∧ e.1.2 ≠ x

theorem meetCount_setPair {e : Edge n} {B : List (Edge n)} (h : ∀ g ∈ B, GDisj g e) (a b : Bool)
    (V : Finset (Fin n)) : meetCount (setPair e a b V) B = meetCount V B := by
  unfold meetCount
  refine List.countP_congr fun g hg => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h g hg
  simp only [mem_setPair_of_ne e a b V h1 h2, mem_setPair_of_ne e a b V h3 h4]

theorem card_freeSites_setPair {e : Edge n} {B : List (Edge n)} (h : ∀ g ∈ B, GDisj g e) (a b : Bool)
    (V : Finset (Fin n)) : (freeSites (setPair e a b V) B).card =
      (freeSites V (B ++ [e])).card + (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
  have hr : rest e (freeSites (setPair e a b V) B) = freeSites V (B ++ [e]) := by
    ext x
    simp only [rest, freeSites, mem_filter, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨⟨hx, hB⟩, h1, h2⟩
      refine ⟨(mem_setPair_of_ne e a b V h1 h2).1 hx, fun g hg => ?_⟩
      rcases hg with hg | rfl
      · exact hB g hg
      · exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨hx, hB⟩
      have he := hB e (Or.inr rfl)
      exact ⟨⟨(mem_setPair_of_ne e a b V he.1.symm he.2.symm).2 hx, fun g hg => hB g (Or.inl hg)⟩,
        he.1.symm, he.2.symm⟩
  have h1 : e.1.1 ∈ freeSites (setPair e a b V) B ↔ a = true := by
    rw [freeSites, mem_filter, mem_setPair_fst]
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, fun g hg => ⟨(h g hg).1, (h g hg).2.2.1⟩⟩⟩
  have h2 : e.1.2 ∈ freeSites (setPair e a b V) B ↔ b = true := by
    rw [freeSites, mem_filter, mem_setPair_snd]
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, fun g hg => ⟨(h g hg).2.1, (h g hg).2.2.2⟩⟩⟩
  rw [card_rest e, hr]
  simp only [h1, h2]

/-- The probability `2/(q² + 1)` that a gate that meets the support leaves only one of its two sites in it. -/
def oneSiteProb (q : ℕ) : ℝ := 2 / ((q : ℝ) ^ 2 + 1)

theorem coefB_eq_oneSiteProb (q : ℕ) : coefB q = oneSiteProb q / 2 := by
  unfold coefB oneSiteProb
  ring

theorem coefA_eq_oneSiteProb (q : ℕ) : coefA q = 1 - oneSiteProb q := by
  linarith only [coefA_add_two_coefB q, coefB_eq_oneSiteProb q]

theorem rate_oneSiteProb (q : ℕ) : rate (oneSiteProb q) = matchingRate q := rfl

/-- The law of the size of the support after a list of disjoint gates. -/
theorem suppEx_card (q : ℕ) (B : List (Edge n)) : B.Pairwise GDisj → ∀ (V : Finset (Fin n)) (h : ℕ → ℝ),
    suppEx q B (fun φ => h (φ V).card) =
      sizeEx (oneSiteProb q) (meetCount V B) fun w => h (w + (freeSites V B).card) := by
  induction B using List.reverseRecOn with
  | nil =>
    intro _ V h
    simp [suppEx_nil, meetCount, freeSites, sizeEx]
  | append_singleton B e ih =>
    intro hB V h
    obtain ⟨hB1, -, hB2⟩ := List.pairwise_append.1 hB
    have hBe : ∀ g ∈ B, GDisj g e := fun g hg => hB2 g hg e (List.mem_singleton_self e)
    have key : ∀ a b : Bool, suppEx q B (fun φ => h (φ (setPair e a b V)).card) =
        sizeEx (oneSiteProb q) (meetCount V B) fun w => h (w + ((freeSites V (B ++ [e])).card +
          (if a = true then 1 else 0) + (if b = true then 1 else 0))) := by
      intro a b
      rw [ih hB1, meetCount_setPair hBe, card_freeSites_setPair hBe]
    set t : Bool := decide (e.1.1 ∈ V) || decide (e.1.2 ∈ V) with ht
    have hsum : suppEx q (B ++ [e]) (fun φ => h (φ V).card) =
        coefA q * suppEx q B (fun φ => h (φ (setPair e t t V)).card) +
        coefB q * suppEx q B (fun φ => h (φ (setPair e t false V)).card) +
        coefB q * suppEx q B (fun φ => h (φ (setPair e false t V)).card) := by
      rw [suppEx_append, suppEx_cons, Fin.sum_univ_three]
      simp only [suppEx_nil]
      rfl
    have hm : meetCount V (B ++ [e]) = meetCount V B + if t = true then 1 else 0 := by
      unfold meetCount
      rw [List.countP_append, List.countP_singleton]
    rw [hsum, key, key, key, hm]
    set f := (freeSites V (B ++ [e])).card
    cases t
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      linear_combination (sizeEx (oneSiteProb q) (meetCount V B) fun w => h (w + f)) * coefA_add_two_coefB q
    · simp only [↓reduceIte, Bool.false_eq_true, add_zero, sizeEx]
      have e1 : (fun w => h (w + 1 + f)) = fun w => h (w + (f + 1)) := by
        funext w
        congr 1
        omega
      have e2 : (fun w => h (w + 2 + f)) = fun w => h (w + (f + 1 + 1)) := by
        funext w
        congr 1
        omega
      rw [e1, e2, coefA_eq_oneSiteProb, coefB_eq_oneSiteProb]
      ring

/-! ## A uniformly random perfect matching -/

/-- The pair of a position. -/
def half (x : Fin n) : ℕ := x.val / 2

/-- For even `n` every site is touched by a gate of the layer. -/
theorem exists_mem_matchLayer (hn : Even n) (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ e ∈ matchLayer σ, e.1.1 = x ∨ e.1.2 = x := by
  obtain ⟨m, hm⟩ := hn
  have hp := (σ.symm x).isLt
  have hi : (σ.symm x).val / 2 < n / 2 := by omega
  refine ⟨_, List.mem_map.2 ⟨⟨(σ.symm x).val / 2, hi⟩, List.mem_finRange _, rfl⟩, ?_⟩
  rcases Nat.even_or_odd' (σ.symm x).val with ⟨c, hc | hc⟩
  · left
    change σ _ = x
    rw [← Equiv.eq_symm_apply]
    apply Fin.ext
    change 2 * ((σ.symm x).val / 2) = _
    omega
  · right
    change σ _ = x
    rw [← Equiv.eq_symm_apply]
    apply Fin.ext
    change 2 * ((σ.symm x).val / 2) + 1 = _
    omega

theorem freeSites_matchLayer (hn : Even n) (σ : Equiv.Perm (Fin n)) (V : Finset (Fin n)) :
    freeSites V (matchLayer σ) = ∅ := by
  refine filter_eq_empty_iff.2 fun x _ h => ?_
  obtain ⟨e, he, h1 | h1⟩ := exists_mem_matchLayer hn σ x
  · exact (h e he).1 h1
  · exact (h e he).2 h1

/-- The number of pairs that meet `V`, in terms of the positions of the sites of `V`. -/
theorem meetCount_matchLayer (hn : Even n) (σ : Equiv.Perm (Fin n)) (V : Finset (Fin n)) :
    meetCount V (matchLayer σ) = ((V.map σ.symm.toEmbedding).image half).card := by
  obtain ⟨m, hm⟩ := hn
  have h1 : meetCount V (matchLayer σ) =
      (univ.filter fun i : Fin (n / 2) => ptA σ i ∈ V ∨ ptB σ i ∈ V).card := by
    unfold meetCount matchLayer
    rw [countP_eq_sum_ite, card_filter, Fin.sum_univ_def, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Bool.or_eq_true, decide_eq_true_eq]
    rfl
  rw [h1, ← card_image_of_injective _ Fin.val_injective]
  congr 1
  ext j
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding, half]
  constructor
  · rintro ⟨i, hi | hi, rfl⟩
    · refine ⟨_, ⟨_, hi, rfl⟩, ?_⟩
      rw [ptA, Equiv.symm_apply_apply]
      change 2 * i.val / 2 = _
      omega
    · refine ⟨_, ⟨_, hi, rfl⟩, ?_⟩
      rw [ptB, Equiv.symm_apply_apply]
      change (2 * i.val + 1) / 2 = _
      omega
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hp := (σ.symm y).isLt
    refine ⟨⟨(σ.symm y).val / 2, by omega⟩, ?_, rfl⟩
    rcases Nat.even_or_odd' (σ.symm y).val with ⟨c, hc | hc⟩
    · left
      have : ptA σ ⟨(σ.symm y).val / 2, by omega⟩ = y := by
        rw [ptA, ← Equiv.eq_symm_apply]
        apply Fin.ext
        change 2 * ((σ.symm y).val / 2) = _
        omega
      rw [this]
      exact hy
    · right
      have : ptB σ ⟨(σ.symm y).val / 2, by omega⟩ = y := by
        rw [ptB, ← Equiv.eq_symm_apply]
        apply Fin.ext
        change 2 * ((σ.symm y).val / 2) + 1 = _
        omega
      rw [this]
      exact hy

theorem card_half (hn : Even n) (J : Finset ℕ) (hJ : J ⊆ range (n / 2)) :
    (univ.filter fun x : Fin n => half x ∈ J).card = 2 * J.card := by
  obtain ⟨m, hm⟩ := hn
  rw [card_eq_sum_card_fiberwise (f := half) (t := J) fun x hx => by simpa using hx]
  have h : ∀ i ∈ J, ((univ.filter fun x : Fin n => half x ∈ J).filter fun x => half x = i).card = 2 := by
    intro i hi
    have hi' : i < n / 2 := mem_range.1 (hJ hi)
    have e : ((univ.filter fun x : Fin n => half x ∈ J).filter fun x => half x = i) =
        {(⟨2 * i, by omega⟩ : Fin n), ⟨2 * i + 1, by omega⟩} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
      unfold half
      constructor
      · rintro ⟨-, h⟩
        omega
      · intro h
        have hx : x.val / 2 = i := by omega
        exact ⟨hx ▸ hi, hx⟩
    rw [e, Finset.card_pair]
    simp [Fin.ext_iff]
  rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]

/-- The mean of the inverse number of pairs that meet `V`. -/
theorem permAvg_inv_meetCount (hn : Even n) {V : Finset (Fin n)} (hV : V.Nonempty) :
    permAvg n (fun σ => 1 / (meetCount V (matchLayer σ) : ℝ)) = invOcc (n / 2) V.card := by
  have hn2 : 2 * (n / 2) = n := Nat.two_mul_div_two_of_even hn
  have h1 : permAvg n (fun σ => 1 / (meetCount V (matchLayer σ) : ℝ)) =
      permAvg n fun σ => (fun A : Finset (Fin n) => 1 / ((A.image half).card : ℝ)) (V.map σ.toEmbedding) := by
    simp only [meetCount_matchLayer hn]
    unfold permAvg
    congr 1
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
      fun σ => 1 / (((V.map σ.toEmbedding).image half).card : ℝ)
  have hu : (univ.filter fun x : Fin n => half x ∈ range (n / 2)) = univ := by
    refine filter_true_of_mem fun x _ => mem_range.2 ?_
    have := x.isLt
    unfold half
    omega
  have h2 := sum_inv_card_image (α := Fin n) half (card_pos.2 hV) (n / 2) (range (n / 2)) (card_range _)
    fun J' hJ' => card_half hn J' hJ'
  rw [hu] at h2
  refine (h1.trans (permAvg_map_eq_setAvg V fun A => 1 / ((A.image half).card : ℝ))).trans ?_
  unfold setAvg invOcc
  rw [h2, card_powersetCard, card_univ, Fintype.card_fin, hn2, div_eq_inv_mul]

/-! ## The contraction -/

theorem oneSiteProb_pos (q : ℕ) : 0 < oneSiteProb q := by
  unfold oneSiteProb
  positivity

theorem oneSiteProb_le_one (hq : 2 ≤ q) : oneSiteProb q ≤ 1 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold oneSiteProb
  rw [div_le_one (by positivity)]
  nlinarith only [hq']

theorem matchingRate_pos (hq : 2 ≤ q) : 0 < matchingRate q := by
  have h0 := oneSiteProb_pos q
  have h1 := oneSiteProb_le_one hq
  rw [← rate_oneSiteProb]
  unfold rate
  nlinarith only [h0, h1]

/-- One layer of a random perfect matching. -/
theorem permAvg_suppEx_le (hq : 2 ≤ q) (hn : Even n) {V W : Finset (Fin n)} (hV : V.Nonempty) (h : V ⊆ W) :
    permAvg n (fun σ => suppEx q (matchLayer σ) fun φ => 1 / ((φ V).card : ℝ) - 1 / ((φ W).card : ℝ)) ≤
      matchingRate q * (1 / (V.card : ℝ) - 1 / (W.card : ℝ)) := by
  have hsize : ∀ (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)),
      suppEx q (matchLayer σ) (fun φ => 1 / ((φ A).card : ℝ)) =
        invSize (oneSiteProb q) (meetCount A (matchLayer σ)) := by
    intro σ A
    have := suppEx_card q (matchLayer σ) (matchLayer_pairwise σ) A fun w => 1 / (w : ℝ)
    rw [freeSites_matchLayer hn, card_empty] at this
    exact this
  have hpt : ∀ σ : Equiv.Perm (Fin n),
      suppEx q (matchLayer σ) (fun φ => 1 / ((φ V).card : ℝ) - 1 / ((φ W).card : ℝ)) ≤
        matchingRate q * (1 / (meetCount V (matchLayer σ) : ℝ) - 1 / (meetCount W (matchLayer σ) : ℝ)) := by
    intro σ
    rw [suppEx_sub, hsize, hsize, ← rate_oneSiteProb]
    refine invSize_sub_le (oneSiteProb_pos q) (oneSiteProb_le_one hq) ?_ ?_
    · rw [meetCount_matchLayer hn]
      exact card_pos.2 ((hV.map).image half)
    · rw [meetCount_matchLayer hn, meetCount_matchLayer hn]
      exact card_le_card (image_subset_image (map_subset_map.2 h))
  refine (permAvg_mono hpt).trans ?_
  rw [permAvg_const_mul, permAvg_sub, permAvg_inv_meetCount hn hV, permAvg_inv_meetCount hn (hV.mono h)]
  refine mul_le_mul_of_nonneg_left (invOcc_sub_le (card_pos.2 hV) (card_le_card h) ?_) (matchingRate_pos hq).le
  rw [Nat.two_mul_div_two_of_even hn]
  simpa using card_le_univ W

/-- `T` layers of random perfect matchings. -/
theorem matchAvg_suppEx_le (hq : 2 ≤ q) (hn : Even n) (T : ℕ) : ∀ {V W : Finset (Fin n)}, V.Nonempty → V ⊆ W →
    matchAvg n T (fun l => suppEx q l fun φ => 1 / ((φ V).card : ℝ) - 1 / ((φ W).card : ℝ)) ≤
      matchingRate q ^ T * (1 / (V.card : ℝ) - 1 / (W.card : ℝ)) := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  induction T with
  | zero =>
    intro V W _ _
    rw [matchAvg_zero, suppEx_nil, pow_zero, one_mul]
    rfl
  | succ T ih =>
    intro V W hV h
    have hswap : matchAvg n (T + 1) (fun l => suppEx q l fun φ => 1 / ((φ V).card : ℝ) - 1 / ((φ W).card : ℝ)) =
        permAvg n fun σ => suppEx q (matchLayer σ) fun φ' => matchAvg n T fun l =>
          suppEx q l fun φ => 1 / ((φ (φ' V)).card : ℝ) - 1 / ((φ (φ' W)).card : ℝ) := by
      rw [matchAvg_succ_right]
      simp only [suppEx_append, Function.comp_apply]
      simp only [permAvg, suppEx, markEx, matchAvg_const_mul, matchAvg_sum]
    rw [hswap]
    refine (permAvg_mono fun σ => suppEx_mono_nested hq1 (matchLayer σ) fun φ' hmono hne =>
      ih (hne V hV) (hmono h)).trans ?_
    simp only [suppEx_const_mul, permAvg_const_mul]
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (permAvg_suppEx_le hq hn hV h) (pow_nonneg (matchingRate_pos hq).le T)

end StrongDesign

end

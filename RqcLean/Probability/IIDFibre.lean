import RqcLean.Probability.IIDSkip

/-!
# Blocks of class words that a functional does not read; first letters of a kind

Generic tools for the first-life lemma (`Designs/Strong/Additive/SecondMoments/Trees/FirstLife/Main.lean`), namespace
`Rqc`.

## Main definitions

* `overwrite m γ b`: the class words `γ` with the letters at positions `m i, …, m i + ℓ i - 1` of class `i`
  replaced by the block `b i`.
* `firstIdx C ω`: the first position of `ω : Fin T → α` with a letter in `C`, or `T` if there is none;
  `stopT C ω = min (firstIdx C ω + 1) T`, the stopping index just after it.

## Main results

* `sum_mul_prod_blockAt` (**fibre lemma**): under independent i.i.d. class words, if `G` and the block starts
  `n γ` do not change when the letters inside the blocks are overwritten, then
  `∑ γ, wt γ * G γ * ∏ i, h i (block i γ) = (∑ γ, wt γ * G γ) * ∏ i, wordEx (σ i) (ℓ i) (h i)`.
* `sum_rtWord_first`: the real-time word read from class words of any lengths `N i ≥ classCount` is the word with
  independent letters of the classes of the pattern; `rtWord_overwrite`: letters read before a block are unchanged
  by overwriting it; `clockAt_lt_of_lt`.
* `firstIdx_le`, `firstIdx_mem`, `not_mem_of_lt_firstIdx`, `firstIdx_eq`, `firstIn_iff` (`firstIn A B` is
  "the first letter of `A ∪ B` lies in `A`"), `firstIn_congr` (both are unchanged when letters up to the first
  `A ∪ B` letter change only outside `A ∪ B`), `firstIn_congr_stopT` (agreement before `stopT`).
-/

open Finset

noncomputable section

namespace Rqc

/-! ## Overwriting blocks -/

section Fibre

variable {ι : Type*} {β : ι → Type*} {N ℓ : ι → ℕ}

/-- The class words `γ` with the block of class `i` (positions `m i, …, m i + ℓ i - 1`) replaced by `b i`. -/
def overwrite (m : ι → ℕ) (γ : ∀ i, Fin (N i) → β i) (b : ∀ i, Fin (ℓ i) → β i) : ∀ i, Fin (N i) → β i :=
  fun i k => if h : m i ≤ (k : ℕ) ∧ (k : ℕ) < m i + ℓ i then b i ⟨k - m i, by omega⟩ else γ i k

theorem overwrite_of_lt (m : ι → ℕ) (γ : ∀ i, Fin (N i) → β i) (b : ∀ i, Fin (ℓ i) → β i) {i : ι}
    {k : Fin (N i)} (hk : (k : ℕ) < m i) : overwrite m γ b i k = γ i k := by
  unfold overwrite
  rw [dite_eq_right (by omega)]

theorem blockAt_overwrite (m : ι → ℕ) (γ : ∀ i, Fin (N i) → β i) (b : ∀ i, Fin (ℓ i) → β i) (i : ι)
    (hm : m i + ℓ i ≤ N i) : blockAt (overwrite m γ b i) (m i) hm = b i := by
  funext r
  show (if h : m i ≤ m i + (r : ℕ) ∧ m i + (r : ℕ) < m i + ℓ i then b i ⟨m i + r - m i, by omega⟩
    else γ i ⟨m i + r, _⟩) = b i r
  rw [dite_eq_left ⟨Nat.le_add_right _ _, by have := r.2; omega⟩]
  exact congrArg (b i) (Fin.ext (by simp))

theorem overwrite_overwrite (m : ι → ℕ) (hm : ∀ i, m i + ℓ i ≤ N i) (γ : ∀ i, Fin (N i) → β i)
    (b : ∀ i, Fin (ℓ i) → β i) :
    overwrite m (overwrite m γ b) (fun i => blockAt (γ i) (m i) (hm i)) = γ := by
  funext i k
  unfold overwrite
  by_cases h : m i ≤ (k : ℕ) ∧ (k : ℕ) < m i + ℓ i
  · rw [dite_eq_left h]
    exact congrArg (γ i) (Fin.ext (by dsimp only; omega))
  · rw [dite_eq_right h, dite_eq_right h]

/-- A product over a block of positions, written as a product over all positions. -/
theorem prod_eq_prod_dite_block {M : Type*} [CommMonoid M] {Nn ℓn : ℕ} (m : ℕ) (hm : m + ℓn ≤ Nn)
    (φ : Fin ℓn → M) :
    ∏ r, φ r = ∏ k : Fin Nn, if h : m ≤ (k : ℕ) ∧ (k : ℕ) < m + ℓn then φ ⟨k - m, by omega⟩ else 1 := by
  refine Fintype.prod_of_injective (fun r : Fin ℓn => (⟨m + r, by omega⟩ : Fin Nn))
    (fun r r' h => Fin.ext (by simpa using congrArg Fin.val h)) _ _ ?_ ?_
  · intro k hk
    rw [dite_eq_right]
    rintro ⟨h1, h2⟩
    exact hk ⟨⟨k - m, by omega⟩, Fin.ext (by dsimp only; omega)⟩
  · intro r
    show φ r = if h : m ≤ m + (r : ℕ) ∧ m + (r : ℕ) < m + ℓn then φ ⟨m + r - m, by omega⟩ else 1
    rw [dite_eq_left ⟨Nat.le_add_right _ _, by have := r.2; omega⟩]
    exact congrArg φ (Fin.ext (by simp))

/-- Weight swap for one class: overwriting a block with `u` and reading out the old block. -/
theorem prod_overwrite_swap {α : Type*} (σ : α → ℝ) {Nn ℓn : ℕ} (m : ℕ) (hm : m + ℓn ≤ Nn) (v : Fin Nn → α)
    (u : Fin ℓn → α) :
    (∏ k : Fin Nn, σ (if h : m ≤ (k : ℕ) ∧ (k : ℕ) < m + ℓn then u ⟨k - m, by omega⟩ else v k)) *
        ∏ r, σ (blockAt v m hm r) = (∏ k, σ (v k)) * ∏ r, σ (u r) := by
  rw [prod_eq_prod_dite_block m hm (fun r => σ (blockAt v m hm r)),
    prod_eq_prod_dite_block m hm (fun r => σ (u r)), ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  by_cases h : m ≤ (k : ℕ) ∧ (k : ℕ) < m + ℓn
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
    have hv : blockAt v m hm ⟨k - m, by omega⟩ = v k :=
      congrArg v (Fin.ext (by dsimp only; omega))
    rw [hv, mul_comm]
  · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]

/-- **Fibre lemma.** Independent i.i.d. class words `γ i` (law `σ i`). Let `n γ i` be the start of a block of
`ℓ i` letters of class `i`, and suppose `n` and `G` do not change when the letters inside the blocks are
overwritten. Then the blocks are independent of `G`, and i.i.d. -/
theorem sum_mul_prod_blockAt [Fintype ι] [DecidableEq ι] [∀ i, Fintype (β i)] (σ : ∀ i, β i → ℝ) (hσ : ∀ i, ∑ x, σ i x = 1)
    (n : (∀ i, Fin (N i) → β i) → ι → ℕ) (hn : ∀ γ i, n γ i + ℓ i ≤ N i) (G : (∀ i, Fin (N i) → β i) → ℝ)
    (hG : ∀ γ (b : ∀ i, Fin (ℓ i) → β i), n (overwrite (n γ) γ b) = n γ ∧ G (overwrite (n γ) γ b) = G γ)
    (h : ∀ i, (Fin (ℓ i) → β i) → ℝ) :
    ∑ γ : (∀ i, Fin (N i) → β i), (∏ i, ∏ k, σ i (γ i k)) * G γ *
        ∏ i, h i (blockAt (γ i) (n γ i) (hn γ i)) =
      (∑ γ : (∀ i, Fin (N i) → β i), (∏ i, ∏ k, σ i (γ i k)) * G γ) * ∏ i, wordEx (σ i) (ℓ i) (h i) := by
  classical
  set wB : (∀ i, Fin (ℓ i) → β i) → ℝ := fun b => ∏ i, ∏ r, σ i (b i r) with hwBdef
  have hwB : ∑ b, wB b = 1 := by
    exact (Fintype.prod_sum (fun i (v : Fin (ℓ i) → β i) => ∏ r, σ i (v r))).symm.trans
      (prod_eq_one fun i _ => sum_wordW (hσ i) (ℓ i))
  have hwEx : ∑ b, wB b * ∏ i, h i (b i) = ∏ i, wordEx (σ i) (ℓ i) (h i) := by
    unfold wordEx wordW
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [prod_mul_distrib]
  -- the blocks of the overwritten words are the new blocks
  have hblk : ∀ γ b, (fun i => blockAt (overwrite (n γ) γ b i) (n (overwrite (n γ) γ b) i)
      (hn (overwrite (n γ) γ b) i)) = b := by
    intro γ b
    funext i
    rw [blockAt_congr _ (congrFun (hG γ b).1 i) (hn γ i)]
    exact blockAt_overwrite (n γ) γ b i (hn γ i)
  let Φ : (∀ i, Fin (N i) → β i) × (∀ i, Fin (ℓ i) → β i) →
      (∀ i, Fin (N i) → β i) × (∀ i, Fin (ℓ i) → β i) :=
    fun x => (overwrite (n x.1) x.1 x.2, fun i => blockAt (x.1 i) (n x.1 i) (hn x.1 i))
  have hΦ : Function.Involutive Φ := by
    rintro ⟨γ, b⟩
    refine Prod.ext ?_ ?_
    · show overwrite (n (overwrite (n γ) γ b)) (overwrite (n γ) γ b)
        (fun i => blockAt (γ i) (n γ i) (hn γ i)) = γ
      rw [(hG γ b).1]
      exact overwrite_overwrite (n γ) (hn γ) γ b
    · exact hblk γ b
  let F : (∀ i, Fin (N i) → β i) × (∀ i, Fin (ℓ i) → β i) → ℝ := fun x =>
    (∏ i, ∏ k, σ i (x.1 i k)) * G x.1 * (∏ i, h i (blockAt (x.1 i) (n x.1 i) (hn x.1 i))) * wB x.2
  have hF : ∀ γ b, F (Φ (γ, b)) = (∏ i, ∏ k, σ i (γ i k)) * G γ * (wB b * ∏ i, h i (b i)) := by
    intro γ b
    have hw : (∏ i, ∏ k, σ i (overwrite (n γ) γ b i k)) * wB (fun i => blockAt (γ i) (n γ i) (hn γ i)) =
        (∏ i, ∏ k, σ i (γ i k)) * wB b := by
      simp only [hwBdef]
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => prod_overwrite_swap (σ i) (n γ i) (hn γ i) (γ i) (b i)
    show (∏ i, ∏ k, σ i (overwrite (n γ) γ b i k)) * G (overwrite (n γ) γ b) *
        (∏ i, h i (blockAt (overwrite (n γ) γ b i) (n (overwrite (n γ) γ b) i) (hn (overwrite (n γ) γ b) i))) *
          wB (fun i => blockAt (γ i) (n γ i) (hn γ i)) = _
    have hb := hblk γ b
    have hprod : (∏ i, h i (blockAt (overwrite (n γ) γ b i) (n (overwrite (n γ) γ b) i)
        (hn (overwrite (n γ) γ b) i))) = ∏ i, h i (b i) :=
      prod_congr rfl fun i _ => congrArg (h i) (congrFun hb i)
    rw [hprod, (hG γ b).2]
    calc _ = ((∏ i, ∏ k, σ i (overwrite (n γ) γ b i k)) * wB (fun i => blockAt (γ i) (n γ i) (hn γ i))) *
          G γ * ∏ i, h i (b i) := by ring
      _ = _ := by rw [hw]; ring
  calc _ = ∑ γ : (∀ i, Fin (N i) → β i), ∑ b, F (γ, b) := by
        refine sum_congr rfl fun γ _ => ?_
        have hF1 : ∀ b, F (γ, b) = (∏ i, ∏ k, σ i (γ i k)) * G γ *
            (∏ i, h i (blockAt (γ i) (n γ i) (hn γ i))) * wB b := fun b => rfl
        rw [Finset.sum_congr rfl fun b _ => hF1 b, ← Finset.mul_sum, hwB, mul_one]
    _ = ∑ x, F x := (Fintype.sum_prod_type F).symm
    _ = ∑ x, F (Φ x) := (Fintype.sum_bijective Φ hΦ.bijective _ _ fun _ => rfl).symm
    _ = ∑ γ : (∀ i, Fin (N i) → β i), ∑ b, F (Φ (γ, b)) := Fintype.sum_prod_type _
    _ = _ := by
        simp only [hF]
        rw [Finset.sum_mul]
        refine sum_congr rfl fun γ _ => ?_
        rw [← Finset.mul_sum, hwEx]

/-! ## The real-time word -/

/-- **Real-time word, long class words.** The real-time word read from independent i.i.d. class words of lengths
`N i ≥ classCount c i` has independent letters, the `t`-th with the law of class `c t`. -/
theorem sum_rtWord_first [Fintype ι] [DecidableEq ι] [∀ i, Fintype (β i)] {L : ℕ} (c : Fin L → ι) (hN : ∀ i, classCount c i ≤ N i) (σ : ∀ i, β i → ℝ)
    (hσ : ∀ i, ∑ x, σ i x = 1) (F : (Fin L → Σ i, β i) → ℝ) :
    ∑ γ : (∀ i, Fin (N i) → β i), (∏ i, ∏ k, σ i (γ i k)) * F (rtWord c hN γ) =
      ∑ η : (∀ t, β (c t)), (∏ t, σ (c t) (η t)) * F (fun t => ⟨c t, η t⟩) := by
  classical
  let e : Fin L → (Σ i, Fin (N i)) := fun t =>
    ⟨c t, ⟨ilvCount c (c t) t, (ilvCount_lt_classCount c rfl).trans_le (hN (c t))⟩⟩
  have he : Function.Injective e := by
    intro t t' h
    have h1 : c t = c t' := congrArg Sigma.fst h
    have h2 : ilvCount c (c t) t = ilvCount c (c t') t' :=
      congrArg (fun p : (Σ i, Fin (N i)) => (p.2 : ℕ)) h
    rw [← h1] at h2
    exact eq_of_ilvCount_eq c rfl h1.symm h2
  calc _ = ∑ γ' : (∀ p : (Σ i, Fin (N i)), β p.1),
        (∏ p, σ p.1 (γ' p)) * F (fun t => ⟨c t, γ' (e t)⟩) := by
        rw [← (Equiv.piCurry fun (i : ι) (_ : Fin (N i)) => β i).sum_comp]
        exact sum_congr rfl fun γ' _ =>
          congrArg₂ (· * ·) (Fintype.prod_sigma (fun p : (Σ i, Fin (N i)) => σ p.1 (γ' p))).symm rfl
    _ = _ := sum_prod_comp_injective (β := fun p : (Σ i, Fin (N i)) => β p.1) (fun p => σ p.1)
          (fun p => hσ p.1) he (fun η => F (fun t => ⟨c t, η t⟩))

/-- Overwriting the blocks does not change letters read before them. -/
theorem rtWord_overwrite [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (hN : ∀ i, classCount c i ≤ N i) (m : ι → ℕ)
    (γ : ∀ i, Fin (N i) → β i) (b : ∀ i, Fin (ℓ i) → β i) (t : Fin L) (ht : clockAt c (c t) t < m (c t)) :
    rtWord c hN (overwrite m γ b) t = rtWord c hN γ t := by
  unfold rtWord
  rw [overwrite_of_lt m γ b (show ilvCount c (c t) t < m (c t) by rw [ilvCount_eq_clockAt]; exact ht)]

/-- A position of class `i` before time `T` has a clock below the clock of `i` at `T`. -/
theorem clockAt_lt_of_lt [DecidableEq ι] {L : ℕ} (c : Fin L → ι) {t : Fin L} {T : ℕ} (htT : (t : ℕ) < T) :
    clockAt c (c t) t < clockAt c (c t) T := by
  unfold clockAt
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨t, by simp [htT], by simp⟩
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact ⟨by omega, hs.2⟩

theorem clockAt_lt_classCount [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (t : Fin L) : clockAt c (c t) t < classCount c (c t) := by
  rw [← ilvCount_eq_clockAt]
  exact ilvCount_lt_classCount c rfl

theorem classCount_le [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (i : ι) : classCount c i ≤ L := by
  unfold classCount
  exact (card_filter_le _ _).trans (by simp)

end Fibre

/-! ## The first letter of a kind -/

section First

variable {α : Type*} {T : ℕ}

/-- The predicate whose least witness is `firstIdx`. -/
def FirstPred (C : Finset α) (ω : Fin T → α) (k : ℕ) : Prop := T ≤ k ∨ ∃ h : k < T, ω ⟨k, h⟩ ∈ C

theorem firstPred_exists (C : Finset α) (ω : Fin T → α) : ∃ k, FirstPred C ω k := ⟨T, Or.inl le_rfl⟩

open Classical in
/-- The first position of `ω` with a letter in `C`, or `T` if there is none. -/
def firstIdx (C : Finset α) (ω : Fin T → α) : ℕ := Nat.find (firstPred_exists C ω)

open Classical in
theorem firstIdx_spec (C : Finset α) (ω : Fin T → α) : FirstPred C ω (firstIdx C ω) :=
  Nat.find_spec (firstPred_exists C ω)

open Classical in
theorem firstIdx_min (C : Finset α) (ω : Fin T → α) {k : ℕ} (hk : k < firstIdx C ω) : ¬ FirstPred C ω k :=
  Nat.find_min (firstPred_exists C ω) hk

open Classical in
theorem firstIdx_le_of (C : Finset α) (ω : Fin T → α) {k : ℕ} (hk : FirstPred C ω k) : firstIdx C ω ≤ k :=
  Nat.find_min' (firstPred_exists C ω) hk

theorem firstIdx_le (C : Finset α) (ω : Fin T → α) : firstIdx C ω ≤ T :=
  firstIdx_le_of C ω (Or.inl le_rfl)

theorem firstIdx_mem (C : Finset α) (ω : Fin T → α) (h : firstIdx C ω < T) : ω ⟨firstIdx C ω, h⟩ ∈ C := by
  rcases firstIdx_spec C ω with h1 | ⟨_, h3⟩
  · omega
  · exact h3

theorem not_mem_of_lt_firstIdx (C : Finset α) (ω : Fin T → α) (t : Fin T) (ht : (t : ℕ) < firstIdx C ω) :
    ω t ∉ C := fun hm => firstIdx_min C ω ht (Or.inr ⟨t.2, hm⟩)

theorem firstIdx_eq (C : Finset α) (ω : Fin T → α) {k : ℕ} (hkT : k ≤ T) (hmem : ∀ h : k < T, ω ⟨k, h⟩ ∈ C)
    (hnot : ∀ t : Fin T, (t : ℕ) < k → ω t ∉ C) : firstIdx C ω = k := by
  refine le_antisymm (firstIdx_le_of C ω ?_) ?_
  · by_cases h : k < T
    · exact Or.inr ⟨h, hmem h⟩
    · exact Or.inl (by omega)
  · by_contra hlt'
    have hlt := not_le.mp hlt'
    have hf : firstIdx C ω < T := by omega
    exact hnot ⟨_, hf⟩ hlt (firstIdx_mem C ω hf)

/-- The first index is unchanged when letters up to it change only outside `C`. -/
theorem firstIdx_congr (C : Finset α) {ω ω' : Fin T → α}
    (h : ∀ t : Fin T, (t : ℕ) ≤ firstIdx C ω → ω' t = ω t ∨ (ω' t ∉ C ∧ ω t ∉ C)) :
    firstIdx C ω' = firstIdx C ω := by
  refine firstIdx_eq C ω' (firstIdx_le C ω) (fun hf => ?_) (fun t ht hm => ?_)
  · rcases h ⟨_, hf⟩ le_rfl with h1 | h1
    · rw [h1]; exact firstIdx_mem C ω hf
    · exact absurd (firstIdx_mem C ω hf) h1.2
  · rcases h t ht.le with h1 | h1
    · rw [h1] at hm; exact not_mem_of_lt_firstIdx C ω t ht hm
    · exact h1.1 hm

/-- `firstIn A B`: the first letter of `A ∪ B` exists and lies in `A`. -/
theorem firstIn_iff [DecidableEq α] (A B : Finset α) (ω : Fin T → α) :
    ω ∈ firstIn A B T ↔ ∃ t : Fin T, (t : ℕ) = firstIdx (A ∪ B) ω ∧ ω t ∈ A := by
  show (∃ t, ω t ∈ A ∧ ∀ s, s < t → ω s ∉ A ∪ B) ↔ _
  constructor
  · rintro ⟨t, htA, hs⟩
    refine ⟨t, (firstIdx_eq (A ∪ B) ω t.2.le (fun _ => mem_union_left _ htA) fun s hs' => hs s hs').symm, htA⟩
  · rintro ⟨t, ht, htA⟩
    exact ⟨t, htA, fun s hs => not_mem_of_lt_firstIdx (A ∪ B) ω s (by rw [← ht]; exact hs)⟩

/-- `firstIn A B` is unchanged when letters up to the first letter of `A ∪ B` change only outside `A ∪ B`. -/
theorem firstIn_congr [DecidableEq α] (A B : Finset α) {ω ω' : Fin T → α}
    (h : ∀ t : Fin T, (t : ℕ) ≤ firstIdx (A ∪ B) ω → ω' t = ω t ∨ (ω' t ∉ A ∪ B ∧ ω t ∉ A ∪ B)) :
    (ω' ∈ firstIn A B T ↔ ω ∈ firstIn A B T) := by
  have he := firstIdx_congr (A ∪ B) h
  rw [firstIn_iff, firstIn_iff, he]
  constructor
  · rintro ⟨t, ht, htA⟩
    refine ⟨t, ht, ?_⟩
    rcases h t ht.le with h1 | h1
    · rw [← h1]; exact htA
    · exact absurd (mem_union_left _ htA) h1.1
  · rintro ⟨t, ht, htA⟩
    refine ⟨t, ht, ?_⟩
    rcases h t ht.le with h1 | h1
    · rw [h1]; exact htA
    · exact absurd (mem_union_left _ htA) h1.2

/-- The stopping index just after the first letter of `C` (`T` if there is none). -/
def stopT (C : Finset α) (ω : Fin T → α) : ℕ := min (firstIdx C ω + 1) T

theorem stopT_le (C : Finset α) (ω : Fin T → α) : stopT C ω ≤ T := min_le_right _ _

theorem stopT_eq (C : Finset α) (ω : Fin T → α) (h : firstIdx C ω < T) : stopT C ω = firstIdx C ω + 1 :=
  min_eq_left (by omega)

theorem lt_stopT (C : Finset α) (ω : Fin T → α) (t : Fin T) (h : (t : ℕ) ≤ firstIdx C ω) :
    (t : ℕ) < stopT C ω :=
  lt_min (by omega) t.2

/-- Agreement before `stopT` fixes the first index. -/
theorem firstIdx_eq_of_agree (C : Finset α) {ω ω' : Fin T → α}
    (h : ∀ t : Fin T, (t : ℕ) < stopT C ω → ω' t = ω t) : firstIdx C ω' = firstIdx C ω :=
  firstIdx_congr C fun t ht => Or.inl (h t (lt_stopT C ω t ht))

theorem stopT_eq_of_agree (C : Finset α) {ω ω' : Fin T → α}
    (h : ∀ t : Fin T, (t : ℕ) < stopT C ω → ω' t = ω t) : stopT C ω' = stopT C ω := by
  unfold stopT
  rw [firstIdx_eq_of_agree C h]

theorem firstIn_congr_stopT [DecidableEq α] (A B : Finset α) {ω ω' : Fin T → α}
    (h : ∀ t : Fin T, (t : ℕ) < stopT (A ∪ B) ω → ω' t = ω t) :
    (ω' ∈ firstIn A B T ↔ ω ∈ firstIn A B T) :=
  firstIn_congr A B fun t ht => Or.inl (h t (lt_stopT _ ω t ht))

end First

end Rqc

import RqcLean.Probability.IIDSkip
import RqcLean.Probability.IIDTail

/-!
# Counting successful skip blocks

Setting of `RqcLean/Probability/IIDSkip.lean`: independent i.i.d. class words `γ i` (law `σ i`) read in the
order of a class pattern `c : Fin L → ι` (the real-time word `rtWord`), and blocks `skipBlock` of `ℓ i` letters
of each class word selected at stopping times of the real-time word.

* `sum_rtWord`: the real-time word reads each letter of the class words at most once, so under independent
  i.i.d. class words of any lengths `N i ≥ classCount c i` it is the word with pattern `c` whose letters are
  independent, the letter at time `t` with law `σ (c t)`.
* `sum_rtWord_eq_sum_ilv` (G1): the real-time word of long class words has the law of the interleaving
  `ilv c γ` of class words of length `L`. `wordEx_eq_sum_rtWord`: with class words of length `L + ℓ i` (so every
  block of length `ℓ i` fits, `classCount_add_le`), drawing the pattern i.i.d. with law `ρ` gives the i.i.d.
  word with the mixture law `ρ i * σ i x`.
* `sum_skipBlock_eq` (G2): for stopping rules `τ i`, the family of blocks `skipBlock c hN i (τ i γ) (γ i)` has the
  product law `∏ i, wordW (σ i) (b i)`.
* `sum_skipBlock_count_le` (G3): if each block of a class `i ∈ J` lies in `S i` with probability at least `π`,
  then at most `(π − δ) #J` of them do so with probability at most `exp(−2 δ² #J)` (Hoeffding).
  `sum_pattern_skipBlock_count_le`: the same averaged over an i.i.d. pattern, with pattern-dependent stopping
  rules.
* Tools: `classCount_le_length`, `classCount_add_le`, `rtPos` (the slot read at time `t`), `rtPos_injective`.
-/

open Finset

noncomputable section

namespace Rqc

section SkipCount

variable {ι : Type*} [DecidableEq ι] {β : ι → Type*}

theorem classCount_le_length {L : ℕ} (c : Fin L → ι) (i : ι) : classCount c i ≤ L :=
  (card_filter_le _ _).trans_eq (by simp)

/-- With class words of length `L + ℓ i`, a block of length `ℓ i` always fits. -/
theorem classCount_add_le {L : ℕ} (c : Fin L → ι) (ℓ : ι → ℕ) (i : ι) : classCount c i + ℓ i ≤ L + ℓ i :=
  Nat.add_le_add_right (classCount_le_length c i) _

/-- The slot read at time `t` by the real-time word: class `c t`, position `ilvCount c (c t) t`. -/
def rtPos {L : ℕ} (c : Fin L → ι) {N : ι → ℕ} (hN : ∀ i, classCount c i ≤ N i) (t : Fin L) :
    Σ i, Fin (N i) :=
  ⟨c t, ⟨ilvCount c (c t) t, (ilvCount_lt_classCount c rfl).trans_le (hN (c t))⟩⟩

theorem rtPos_injective {L : ℕ} (c : Fin L → ι) {N : ι → ℕ} (hN : ∀ i, classCount c i ≤ N i) :
    Function.Injective (rtPos c hN) := by
  intro t t' h
  have h1 : c t = c t' := congrArg Sigma.fst h
  have h2 : ilvCount c (c t) t = ilvCount c (c t') t' :=
    congrArg (fun p : Σ i, Fin (N i) => (p.2 : ℕ)) h
  rw [← h1] at h2
  exact eq_of_ilvCount_eq c rfl h1.symm h2

/-- **The real-time word.** Under independent i.i.d. class words of lengths `N i ≥ classCount c i`, the
real-time word has independent letters, the one at time `t` with law `σ (c t)` (unread letters sum out). -/
theorem sum_rtWord [Fintype ι] [∀ i, Fintype (β i)] (σ : ∀ i, β i → ℝ) (hσ : ∀ i, ∑ x, σ i x = 1)
    {L : ℕ} (c : Fin L → ι) {N : ι → ℕ} (hN : ∀ i, classCount c i ≤ N i)
    (F : (Fin L → Σ i, β i) → ℝ) :
    ∑ γ : (∀ i, Fin (N i) → β i), (∏ i, ∏ t, σ i (γ i t)) * F (rtWord c hN γ) =
      ∑ η : (∀ t, β (c t)), (∏ t, σ (c t) (η t)) * F (fun t => ⟨c t, η t⟩) :=
  calc ∑ γ : (∀ i, Fin (N i) → β i), (∏ i, ∏ t, σ i (γ i t)) * F (rtWord c hN γ)
      = ∑ γ' : (∀ p : Σ i, Fin (N i), β p.1),
          (∏ i, ∏ t, σ i ((Equiv.piCurry fun (i : ι) (_ : Fin (N i)) => β i) γ' i t)) *
            F (rtWord c hN ((Equiv.piCurry fun (i : ι) (_ : Fin (N i)) => β i) γ')) :=
        ((Equiv.piCurry fun (i : ι) (_ : Fin (N i)) => β i).sum_comp _).symm
    _ = ∑ γ' : (∀ p : Σ i, Fin (N i), β p.1),
          (∏ p, σ p.1 (γ' p)) * F (fun t => ⟨c t, γ' (rtPos c hN t)⟩) :=
        sum_congr rfl fun γ' _ =>
          congrArg₂ (· * ·) (Fintype.prod_sigma (fun p : Σ i, Fin (N i) => σ p.1 (γ' p))).symm rfl
    _ = _ := sum_prod_comp_injective (β := fun p : Σ i, Fin (N i) => β p.1) (fun p => σ p.1)
          (fun p => hσ p.1) (rtPos_injective c hN) (fun η => F (fun t => ⟨c t, η t⟩))

/-- **(G1) Interleaving with long class words.** The real-time word of class words of lengths
`N i ≥ classCount c i` has the law of the interleaving `ilv c γ` of class words of length `L`. -/
theorem sum_rtWord_eq_sum_ilv [Fintype ι] [∀ i, Fintype (β i)] (σ : ∀ i, β i → ℝ)
    (hσ : ∀ i, ∑ x, σ i x = 1) {L : ℕ} (c : Fin L → ι) {N : ι → ℕ} (hN : ∀ i, classCount c i ≤ N i)
    (F : (Fin L → Σ i, β i) → ℝ) :
    ∑ γ : (∀ i, Fin (N i) → β i), (∏ i, ∏ t, σ i (γ i t)) * F (rtWord c hN γ) =
      ∑ γ : (∀ i, Fin L → β i), (∏ i, ∏ t, σ i (γ i t)) * F (ilv c γ) := by
  rw [sum_rtWord σ hσ c hN F]
  exact (sum_rtWord (N := fun _ => L) σ hσ c (fun i => classCount_le_length c i) F).symm

/-- **(G1), mixture form.** Draw the pattern `c` i.i.d. with law `ρ` and independent i.i.d. class words of
lengths `L + ℓ i`; the real-time word is the i.i.d. word with the mixture law `ρ i * σ i x`. -/
theorem wordEx_eq_sum_rtWord [Fintype ι] [∀ i, Fintype (β i)] (ρ : ι → ℝ) (σ : ∀ i, β i → ℝ)
    (hσ : ∀ i, ∑ x, σ i x = 1) (L : ℕ) (ℓ : ι → ℕ) (F : (Fin L → Σ i, β i) → ℝ) :
    wordEx (fun x : Σ i, β i => ρ x.1 * σ x.1 x.2) L F =
      ∑ c : Fin L → ι, (∏ t, ρ (c t)) * ∑ γ : (∀ i, Fin (L + ℓ i) → β i),
        (∏ i, ∏ t, σ i (γ i t)) *
          F (rtWord c (fun j => (Nat.le_add_right _ _).trans (classCount_add_le c ℓ j)) γ) := by
  rw [← sum_ilv ρ σ hσ L F]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_rtWord_eq_sum_ilv σ hσ c _ F, mul_sum]
  exact sum_congr rfl fun γ _ => mul_assoc _ _ _

/-- **(G2) Joint law of the blocks.** For stopping rules `τ i` of the real-time word, the blocks
`skipBlock c hN i (τ i γ) (γ i)` are independent, the block of class `i` i.i.d. with law `σ i`. -/
theorem sum_skipBlock_eq [Fintype ι] [∀ i, Fintype (β i)] (σ : ∀ i, β i → ℝ) (hσ : ∀ i, ∑ x, σ i x = 1)
    {L : ℕ} (c : Fin L → ι) (ℓ : ι → ℕ) {N : ι → ℕ} (hN : ∀ i, classCount c i + ℓ i ≤ N i)
    (τ : ι → (∀ i, Fin (N i) → β i) → ℕ)
    (hτ : ∀ i γ γ', (∀ t : Fin L, (t : ℕ) < τ i γ →
      rtWord c (fun j => (Nat.le_add_right _ _).trans (hN j)) γ t =
        rtWord c (fun j => (Nat.le_add_right _ _).trans (hN j)) γ' t) → τ i γ' = τ i γ)
    (Φ : (∀ i, Fin (ℓ i) → β i) → ℝ) :
    ∑ γ : (∀ i, Fin (N i) → β i), (∏ i, ∏ t, σ i (γ i t)) *
        Φ (fun i => skipBlock c hN i (τ i γ) (γ i)) =
      ∑ b : (∀ i, Fin (ℓ i) → β i), (∏ i, wordW (σ i) (b i)) * Φ b := by
  classical
  have hΦ : ∀ x : (∀ i, Fin (ℓ i) → β i),
      Φ x = ∑ b, Φ b * ∏ i, (if x i = b i then (1 : ℝ) else 0) := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hb)
      rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), mul_zero]
    · intro h
      exact absurd (mem_univ x) h
  have hW : ∀ i (v : Fin (ℓ i) → β i),
      wordEx (σ i) (ℓ i) (fun u => if u = v then (1 : ℝ) else 0) = wordW (σ i) v := by
    intro i v
    unfold wordEx
    simp
  have key : ∀ b : (∀ i, Fin (ℓ i) → β i), ∑ γ : (∀ i, Fin (N i) → β i), (∏ i, ∏ t, σ i (γ i t)) *
      ∏ i, (if skipBlock c hN i (τ i γ) (γ i) = b i then (1 : ℝ) else 0) = ∏ i, wordW (σ i) (b i) := by
    intro b
    refine (sum_prod_skipBlock σ hσ c ℓ hN τ hτ (fun i v => if v = b i then 1 else 0)).trans ?_
    exact prod_congr rfl fun i _ => hW i (b i)
  calc _ = ∑ γ : (∀ i, Fin (N i) → β i), ∑ b, Φ b * ((∏ i, ∏ t, σ i (γ i t)) *
        ∏ i, (if skipBlock c hN i (τ i γ) (γ i) = b i then (1 : ℝ) else 0)) := by
        refine sum_congr rfl fun γ _ => ?_
        rw [hΦ (fun i => skipBlock c hN i (τ i γ) (γ i)), mul_sum]
        exact sum_congr rfl fun b _ => by ring
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [← mul_sum, key, mul_comm]

/-- **(G3) Counting successful blocks.** For stopping rules `τ i` of the real-time word, if the block of each
class `i ∈ J` lies in `S i` with probability at least `π ∈ [0, 1]`, then the weight of the class words for which
at most `(π − δ) #J` of these blocks lie in their sets is at most `exp(−2 δ² #J)`. -/
theorem sum_skipBlock_count_le [Fintype ι] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (σ : ∀ i, β i → ℝ) (hσ0 : ∀ i x, 0 ≤ σ i x) (hσ : ∀ i, ∑ x, σ i x = 1)
    {L : ℕ} (c : Fin L → ι) (ℓ : ι → ℕ) {N : ι → ℕ} (hN : ∀ i, classCount c i + ℓ i ≤ N i)
    (τ : ι → (∀ i, Fin (N i) → β i) → ℕ)
    (hτ : ∀ i γ γ', (∀ t : Fin L, (t : ℕ) < τ i γ →
      rtWord c (fun j => (Nat.le_add_right _ _).trans (hN j)) γ t =
        rtWord c (fun j => (Nat.le_add_right _ _).trans (hN j)) γ' t) → τ i γ' = τ i γ)
    (J : Finset ι) (S : ∀ i, Finset (Fin (ℓ i) → β i)) {π δ : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hπ : ∀ i ∈ J, π ≤ ∑ b ∈ S i, wordW (σ i) b) (hδ : 0 ≤ δ) :
    ∑ γ : (∀ i, Fin (N i) → β i), (∏ i, ∏ t, σ i (γ i t)) *
        (if (#(J.filter fun i => skipBlock c hN i (τ i γ) (γ i) ∈ S i) : ℝ) ≤ (π - δ) * #J
          then 1 else 0) ≤
      Real.exp (-(2 * δ ^ 2 * #J)) := by
  refine (sum_skipBlock_eq σ hσ c ℓ hN τ hτ (fun b =>
    if (#(J.filter fun i => b i ∈ S i) : ℝ) ≤ (π - δ) * #J then 1 else 0)).trans_le ?_
  have hcard : ∀ b : (∀ i, Fin (ℓ i) → β i),
      #(J.filter fun i => b i ∈ S i) = #(univ.filter fun k : J => b k ∈ S k) := by
    intro b
    rw [card_filter, card_filter]
    exact (Finset.sum_coe_sort J fun i => if b i ∈ S i then 1 else 0).symm
  have hm := sum_prod_comp_injective (κ := J) (κ' := ι) (β := fun i => Fin (ℓ i) → β i)
    (fun i => wordW (σ i)) (fun i => sum_wordW (hσ i) (ℓ i)) Subtype.val_injective
    (fun η : (∀ k : J, Fin (ℓ k) → β k) =>
      if (#(univ.filter fun k : J => η k ∈ S k) : ℝ) ≤ (π - δ) * #J then (1 : ℝ) else 0)
  have hH := prod_hoeffding_lower (ι := J) (Ω := fun k => Fin (ℓ k) → β k) (fun k => wordW (σ k))
    (fun k x => wordW_nonneg (hσ0 k) x) (fun k => sum_wordW (hσ k) (ℓ k)) (fun k => S k) hπ0 hπ1
    (fun k => hπ k k.2) hδ
  rw [Fintype.card_coe] at hH
  calc _ = ∑ b : (∀ i, Fin (ℓ i) → β i), (∏ i, wordW (σ i) (b i)) *
        (if (#(univ.filter fun k : J => b k ∈ S k) : ℝ) ≤ (π - δ) * #J then (1 : ℝ) else 0) :=
        sum_congr rfl fun b _ => by rw [hcard b]
    _ = _ := hm
    _ ≤ _ := hH

/-- **(G3) over an i.i.d. pattern.** Draw the pattern `c` i.i.d. with law `ρ` and independent i.i.d. class
words of lengths `L + ℓ i`, with stopping rules `τ c i` of the real-time word that may depend on the pattern.
The bound of `sum_skipBlock_count_le` holds for the average over patterns. -/
theorem sum_pattern_skipBlock_count_le [Fintype ι] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (ρ : ι → ℝ) (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∑ i, ρ i = 1)
    (σ : ∀ i, β i → ℝ) (hσ0 : ∀ i x, 0 ≤ σ i x) (hσ : ∀ i, ∑ x, σ i x = 1) (L : ℕ) (ℓ : ι → ℕ)
    (τ : (Fin L → ι) → ι → (∀ i, Fin (L + ℓ i) → β i) → ℕ)
    (hτ : ∀ c i γ γ', (∀ t : Fin L, (t : ℕ) < τ c i γ →
      rtWord c (fun j => (Nat.le_add_right _ _).trans (classCount_add_le c ℓ j)) γ t =
        rtWord c (fun j => (Nat.le_add_right _ _).trans (classCount_add_le c ℓ j)) γ' t) →
          τ c i γ' = τ c i γ)
    (J : Finset ι) (S : ∀ i, Finset (Fin (ℓ i) → β i)) {π δ : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hπ : ∀ i ∈ J, π ≤ ∑ b ∈ S i, wordW (σ i) b) (hδ : 0 ≤ δ) :
    ∑ c : Fin L → ι, (∏ t, ρ (c t)) * ∑ γ : (∀ i, Fin (L + ℓ i) → β i), (∏ i, ∏ t, σ i (γ i t)) *
        (if (#(J.filter fun i => skipBlock c (classCount_add_le c ℓ) i (τ c i γ) (γ i) ∈ S i) : ℝ) ≤
          (π - δ) * #J then 1 else 0) ≤
      Real.exp (-(2 * δ ^ 2 * #J)) := by
  have hρ : ∑ c : Fin L → ι, ∏ t, ρ (c t) = 1 := sum_wordW hρ1 L
  calc _ ≤ ∑ c : Fin L → ι, (∏ t, ρ (c t)) * Real.exp (-(2 * δ ^ 2 * #J)) :=
        sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
          (sum_skipBlock_count_le σ hσ0 hσ c ℓ (classCount_add_le c ℓ) (τ c) (hτ c) J S hπ0 hπ1 hπ hδ)
          (prod_nonneg fun t _ => hρ0 (c t))
    _ = _ := by rw [← sum_mul, hρ, one_mul]

end SkipCount

end Rqc

import Misc.Designs.Sharpenings.StrongAdditiveUniform.Merging

/-!
# Merging without the one-site twirls

`Merges` (`StrongAdditiveUniform/Circuit.lean`) bounds the squared norm after the twirls of all blocks of a partition. Here the
blocks with fewer than two sites are not twirled (`bigP`). The merge recursion is still true: the twirl of a gate absorbs the
one-site twirls of its two ends, and in the partition after a failed merge the missing one-site twirls only increase the norm.

## Main results

* `partCE_bigP_gateCE`: a gate twirl absorbs the twirls of the small blocks;
* `mergeRec_free`: the merge recursion without the one-site twirls;
* `mergesFree_pairCircuit`, `mergesFree_matchCircuit`: one step merges at the rates `1 / (200 n)` and `1 / 2000`;
* `Circuit.MergesFree.decay`, `Circuit.MergesFree.round`: the decay of the potential and one round. The conclusion of `round` is
  about the operator itself, not about its one-site twirl.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd

variable {n q : ℕ}

/-- The blocks of a partition with at least two sites. -/
def bigP (P : List (Finset (Fin n))) : List (Finset (Fin n)) := P.filter fun A => decide (2 ≤ A.card)

/-- Leaving out blocks keeps the others disjoint. -/
theorem pairwise_bigP {P : List (Finset (Fin n))} (hP : ValidP P) : (bigP P).Pairwise Disjoint := hP.1.filter _

/-- The members of `bigP P`. -/
theorem mem_bigP {P : List (Finset (Fin n))} {A : Finset (Fin n)} : A ∈ bigP P ↔ A ∈ P ∧ 2 ≤ A.card := by
  unfold bigP
  simp only [List.mem_filter, decide_eq_true_eq]

/-- A block with two sites at the front stays. -/
theorem bigP_cons_of_le {A : Finset (Fin n)} {P : List (Finset (Fin n))} (h : 2 ≤ A.card) :
    bigP (A :: P) = A :: bigP P := by
  unfold bigP
  exact List.filter_cons_of_pos (decide_eq_true h)

/-- A block with fewer than two sites at the front is left out. -/
theorem bigP_cons_of_not_le {A : Finset (Fin n)} {P : List (Finset (Fin n))} (h : ¬ 2 ≤ A.card) :
    bigP (A :: P) = bigP P := by
  unfold bigP
  exact List.filter_cons_of_neg fun h' => h (of_decide_eq_true h')

/-- The same block in front of two lists with the same large blocks. -/
theorem bigP_cons_congr (A : Finset (Fin n)) {L L' : List (Finset (Fin n))} (h : bigP L = bigP L') :
    bigP (A :: L) = bigP (A :: L') := by
  by_cases h2 : 2 ≤ A.card
  · rw [bigP_cons_of_le (P := L) h2, bigP_cons_of_le (P := L') h2, h]
  · rw [bigP_cons_of_not_le (P := L) h2, bigP_cons_of_not_le (P := L') h2, h]

/-- Leaving out the small blocks twice is the same as once. -/
theorem bigP_bigP (P : List (Finset (Fin n))) : bigP (bigP P) = bigP P := by
  refine List.filter_eq_self.2 fun A hA => ?_
  exact decide_eq_true (mem_bigP.1 hA).2

/-- `bigP` respects the order of the blocks. -/
theorem bigP_perm {P P' : List (Finset (Fin n))} (h : P.Perm P') : (bigP P).Perm (bigP P') := h.filter _

/-- A set with fewer than two sites lies in every set that contains one of its sites. -/
theorem subset_of_card_lt_two {A T : Finset (Fin n)} {x : Fin n} (hA : ¬ 2 ≤ A.card) (hx : x ∈ A) (hT : x ∈ T) : A ⊆ T := by
  intro y hy
  have h1 : A.card ≤ 1 := by omega
  have h2 : y = x := Finset.card_le_one.1 h1 y hy x hx
  rw [h2]
  exact hT

/-- **A gate twirl absorbs the twirls of the small blocks**, if these blocks lie in the pair of the gate. -/
theorem partCE_bigP_gateCE (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] {P : List (Finset (Fin n))}
    (hP : P.Pairwise Disjoint) (e : Edge n) (h : ∀ S ∈ P, ¬ 2 ≤ S.card → S ⊆ {e.1.1, e.1.2}) (X : SecOp n q t 0 α) :
    partCE t α (bigP P) (gateCE t 0 α e X) = partCE t α P (gateCE t 0 α e X) := by
  have hfix : ∀ S : Finset (Fin n), S ⊆ {e.1.1, e.1.2} →
      regionCE t 0 α S (gateCE t 0 α e X) = gateCE t 0 α e X := by
    intro S hS
    rw [gateCE_eq_regionCE_pair, siteTw_regionCE_subset_fix α t 0 hS]
  obtain ⟨V, hV⟩ : ∃ V : SecOp n q t 0 α, V = gateCE t 0 α e X := ⟨_, rfl⟩
  rw [← hV] at hfix ⊢
  induction P with
  | nil => rfl
  | cons S P ih =>
    obtain ⟨hS, hP'⟩ := List.pairwise_cons.1 hP
    have hi := ih hP' fun T hT => h T (List.mem_cons_of_mem _ hT)
    by_cases h2 : 2 ≤ S.card
    · have c1 := siteTw_regionCE_partCE_comm t α (S := S) (P := bigP P) (fun T hT => hS T (mem_bigP.1 hT).1) V
      have c2 := siteTw_regionCE_partCE_comm t α (S := S) (P := P) hS V
      rw [bigP_cons_of_le h2, siteTw_partCE_cons t α S (bigP P), siteTw_partCE_cons t α S P, c1, c2, hi]
    · rw [bigP_cons_of_not_le h2, siteTw_partCE_cons t α S P, hfix S (h S List.mem_cons_self h2), hi]

/-- The partition into single sites has no block with two sites. -/
theorem partCE_bigP_singlesP (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Z : SecOp n q t 0 α) :
    partCE t α (bigP (singlesP n)) Z = Z := by
  have h : bigP (singlesP n) = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun A hA => ?_
    obtain ⟨hA1, hA2⟩ := mem_bigP.1 hA
    obtain ⟨x, -, hx⟩ := List.mem_map.1 hA1
    rw [← hx, Finset.card_singleton] at hA2
    omega
  rw [h]
  rfl

/-- **The merge recursion without the one-site twirls.** -/
theorem mergeRec_free (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (Y : SecOp n q t 0 α) :
    MergeRec fun l P => hsN (partCE t α (bigP P) (chanList t 0 α l Y)) where
  perm l P P' hP h := by
    show hsN (partCE t α (bigP P) (chanList t 0 α l Y)) = hsN (partCE t α (bigP P') (chanList t 0 α l Y))
    rw [partCE_perm t α (pairwise_bigP hP) (bigP_perm h)]
  inside l P e A hP hA h₁ h₂ := by
    have hcard : 2 ≤ A.card := Finset.one_lt_card.2 ⟨e.1.1, h₁, e.1.2, h₂, e.2⟩
    have hA' : A ∈ bigP P := mem_bigP.2 ⟨hA, hcard⟩
    show hsN (partCE t α (bigP P) (chanList t 0 α (l ++ [e]) Y)) ≤ hsN (partCE t α (bigP P) (chanList t 0 α l Y))
    rw [chanList_append, chanList_cons, chanList_nil, gateCE_eq_regionCE_pair,
      partCE_regionCE t α (pairwise_bigP hP) hA' (Finset.insert_subset h₁ (Finset.singleton_subset_iff.2 h₂))]
  merge l e A B R hP h₁ h₂ := by
    have hP1 := hP.1
    have hAB : Disjoint A B := (List.pairwise_cons.1 hP1).1 B (by simp)
    have hAR : ∀ S ∈ R, Disjoint A S := fun S hS => (List.pairwise_cons.1 hP1).1 S (by simp [hS])
    have hBR : ∀ S ∈ R, Disjoint B S := (List.pairwise_cons.1 (List.pairwise_cons.1 hP1).2).1
    have hRR : R.Pairwise Disjoint := (List.pairwise_cons.1 (List.pairwise_cons.1 hP1).2).2
    have hbR : ∀ S ∈ bigP R, S ∈ R := fun S hS => (mem_bigP.1 hS).1
    have hpair : ({e.1.1, e.1.2} : Finset (Fin n)) ⊆ A ∪ B :=
      Finset.insert_subset (Finset.mem_union_left _ h₁) (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ h₂))
    have hcard : 2 ≤ (A ∪ B).card :=
      Finset.one_lt_card.2 ⟨e.1.1, Finset.mem_union_left _ h₁, e.1.2, Finset.mem_union_right _ h₂, e.2⟩
    -- the blocks `A`, `B` and the large blocks of `R`
    have hL : (A :: B :: bigP R).Pairwise Disjoint := by
      refine List.pairwise_cons.2 ⟨fun S hS => ?_, List.pairwise_cons.2 ⟨fun S hS => hBR S (hbR S hS), hRR.filter _⟩⟩
      rcases List.mem_cons.1 hS with h | h
      · rw [h]
        exact hAB
      · exact hAR S (hbR S h)
    have hF : bigP ((A ∪ B) :: R) = (A ∪ B) :: bigP R := bigP_cons_of_le hcard
    have hM : ((A ∪ B) :: bigP R).Pairwise Disjoint := by
      have h := pairwise_bigP hP.merge
      rw [hF] at h
      exact h
    have hQ : (bigP (keepGateP e A B R)).Pairwise Disjoint := pairwise_bigP (hP.keepGate h₁ h₂)
    -- the gate absorbs the twirls of `A` and `B` if these are single sites
    have hE : ∀ X : SecOp n q t 0 α, partCE t α (bigP (A :: B :: R)) (gateCE t 0 α e X) =
        partCE t α (A :: B :: bigP R) (gateCE t 0 α e X) := by
      intro X
      have hsmall : ∀ S ∈ A :: B :: bigP R, ¬ 2 ≤ S.card → S ⊆ {e.1.1, e.1.2} := by
        intro S hS hS2
        rcases List.mem_cons.1 hS with h | h
        · rw [h] at hS2 ⊢
          exact subset_of_card_lt_two hS2 h₁ (Finset.mem_insert_self _ _)
        rcases List.mem_cons.1 h with h | h
        · rw [h] at hS2 ⊢
          exact subset_of_card_lt_two hS2 h₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact absurd (mem_bigP.1 h).2 hS2
      rw [bigP_cons_congr A (bigP_cons_congr B (bigP_bigP R).symm)]
      exact partCE_bigP_gateCE t α hL e hsmall X
    show hsN (partCE t α (bigP (A :: B :: R)) (chanList t 0 α (l ++ [e]) Y)) ≤
      mergeP A.card B.card * hsN (partCE t α (bigP ((A ∪ B) :: R)) (chanList t 0 α l Y)) +
        (1 - mergeP A.card B.card) * hsN (partCE t α (bigP (keepGateP e A B R)) (chanList t 0 α l Y))
    rw [chanList_append, chanList_cons, chanList_nil, hE, hF]
    refine hsN_merge_le (isCondExp_partCE t α hL) (isCondExp_gateCE t 0 α e) (isCondExp_partCE t α hM)
      (isCondExp_partCE t α hQ) (partCE_partCE_of_refines t α hM ?_) ?_
      (partCE_partCE_of_refines t α hM ?_) (partCE_gateCE_partCE t α hL e ?_) ?_ ?_ _
    · intro S hS
      simp only [List.mem_cons] at hS
      rcases hS with h | h | h
      · exact ⟨A ∪ B, List.mem_cons_self, by rw [h]; exact Finset.subset_union_left⟩
      · exact ⟨A ∪ B, List.mem_cons_self, by rw [h]; exact Finset.subset_union_right⟩
      · exact ⟨S, List.mem_cons_of_mem _ h, subset_rfl⟩
    · intro X
      rw [gateCE_eq_regionCE_pair, regionCE_partCE t α hM List.mem_cons_self hpair]
    · intro S hS
      obtain ⟨hS1, hS2⟩ := mem_bigP.1 hS
      simp only [keepGateP, List.mem_cons] at hS1
      rcases hS1 with rfl | rfl | rfl | h
      · exact ⟨_, List.mem_cons_self, (Finset.erase_subset _ _).trans Finset.subset_union_left⟩
      · exact ⟨_, List.mem_cons_self, hpair⟩
      · exact ⟨_, List.mem_cons_self, (Finset.erase_subset _ _).trans Finset.subset_union_right⟩
      · exact ⟨S, List.mem_cons_of_mem _ (mem_bigP.2 ⟨h, hS2⟩), subset_rfl⟩
    · intro S hS
      have n₁ : e.1.1 ∉ B := Finset.disjoint_left.1 hAB h₁
      have n₂ : e.1.2 ∉ A := Finset.disjoint_right.1 hAB h₂
      obtain ⟨hS1, hS2⟩ := mem_bigP.1 hS
      simp only [keepGateP, List.mem_cons] at hS1
      rcases hS1 with rfl | rfl | rfl | h
      · exact Or.inr ⟨by simp [n₂], A, List.mem_cons_self, Finset.erase_subset _ _⟩
      · exact Or.inl subset_rfl
      · exact Or.inr ⟨by simp [n₁], B, List.mem_cons_of_mem _ List.mem_cons_self, Finset.erase_subset _ _⟩
      · exact Or.inr ⟨by simp [Finset.disjoint_left.1 (hAR S h) h₁, Finset.disjoint_left.1 (hBR S h) h₂],
          S, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_bigP.2 ⟨h, hS2⟩)), subset_rfl⟩
    · exact sub_le_self 1 (add_nonneg (splitLoss_nonneg _) (splitLoss_nonneg _))
    · intro V hV hFV
      have fix : ∀ S ∈ A :: B :: bigP R, regionCE t 0 α S V = V := fun S hS => by
        rw [← hV, regionCE_partCE t α hL hS subset_rfl]
      refine pairGapAt_mergeP α hq hAB h₁ h₂ V (fix A List.mem_cons_self)
        (fix B (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
      -- the twirls of the other blocks do nothing on `V`
      have hR : partCE t α (bigP R) V = V := by
        rw [← hV, partCE_partCE_of_refines t α hL fun S hS =>
          ⟨S, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS), subset_rfl⟩]
      have hd : ∀ S ∈ bigP R, Disjoint (A ∪ B) S := fun S hS =>
        Finset.disjoint_union_left.2 ⟨hAR S (hbR S hS), hBR S (hbR S hS)⟩
      rw [← hFV, siteTw_partCE_cons, siteTw_regionCE_partCE_comm t α hd, hR]

/-! ## One step, for a function with the merge recursion -/

/-- One fixed gate, with an additive constant: the bound improves if the gate joins two different blocks. -/
theorem mergeRec_single_le {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK0 : MergeRec K) (hn : 1 ≤ n) {a b D N : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hN : 0 < N) (h : ∀ P, ValidP P → K [] P ≤ (D + Real.exp (b + a * crossPot P)) * N)
    (e : Edge n) {P : List (Finset (Fin n))} (hP : ValidP P) :
    K [e] P ≤ (D + Real.exp (b + a * crossPot P - a / 100 * sepInd P e.1.1 e.1.2)) * N := by
  have hK := hK0.affine (inv_nonneg.2 hN.le) (-D)
  have hc : Function.Injective (Fin.elim0 : Fin 0 → Fin n) := Function.injective_of_subsingleton _
  have ih : ∀ Q, ValidP Q → ∑ _ρ : Unit, (N⁻¹ * K [] Q + -D) ≤
      1 * Real.exp (b + a * crossPot Q - a / (2000 * (n : ℝ) ^ 2) * (0 : ℕ) * sepSum Q (Fin.elim0 : Fin 0 → Fin n)) := by
    intro Q hQ
    have h3 : N⁻¹ * K [] Q ≤ D + Real.exp (b + a * crossPot Q) := by
      rw [inv_mul_le_iff₀ hN, mul_comm N]
      exact h Q hQ
    rw [Fintype.sum_unique, Nat.cast_zero, mul_zero, zero_mul, sub_zero, one_mul]
    linarith only [h3]
  have h1 := sum_gate_le hK hn ha ha' rfl (fun _ : Unit => []) hc zero_le_one ih e hP
  rw [Fintype.sum_unique, Nat.cast_zero, mul_zero, zero_mul, sub_zero, one_mul, List.nil_append] at h1
  have h2 : N⁻¹ * K [e] P ≤ D + Real.exp (b + a * crossPot P - a / 100 * sepInd P e.1.1 e.1.2) := by
    linarith only [h1]
  rw [inv_mul_le_iff₀ hN, mul_comm N] at h2
  exact h2

/-- The sum over all layers of gates on perfect matchings, with an additive constant. -/
theorem mergeRec_sum_matchLayer_le {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK0 : MergeRec K) (hn : 1 ≤ n)
    {a b D N : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hN : 0 < N)
    (h : ∀ P, ValidP P → K [] P ≤ (D + Real.exp (b + a * crossPot P)) * N) {P : List (Finset (Fin n))} (hP : ValidP P) :
    ∑ σ : Equiv.Perm (Fin n), K (matchLayer σ) P ≤
      n.factorial * ((D + Real.exp (b + a * crossPot P - a / 2000 * sepRho P)) * N) := by
  have hK := hK0.affine (inv_nonneg.2 hN.le) (-D)
  have hl : ∀ Q, ValidP Q → N⁻¹ * K [] Q + -D ≤ Real.exp (b + a * crossPot Q) := by
    intro Q hQ
    have h3 : N⁻¹ * K [] Q ≤ D + Real.exp (b + a * crossPot Q) := by
      rw [inv_mul_le_iff₀ hN, mul_comm N]
      exact h Q hQ
    linarith only [h3]
  have h1 := sum_perm_pairsRev_le hK hn ha ha' rfl [] hl n (fun x => x) (fun _ _ h => h) P hP
  have hc : ((Finset.univ : Finset (Equiv.Perm (Fin n))).card : ℝ) = n.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have h0 : ∑ σ : Equiv.Perm (Fin n), K ([] ++ pairsRev n ((fun x : Fin n => x) ∘ σ)) P =
      ∑ σ : Equiv.Perm (Fin n), K (matchLayer σ) P := (sum_matchLayer_eq fun S => K S P).symm
  have h2 : ∑ σ : Equiv.Perm (Fin n), (N⁻¹ * K ([] ++ pairsRev n ((fun x : Fin n => x) ∘ σ)) P + -D) =
      N⁻¹ * ∑ σ : Equiv.Perm (Fin n), K (matchLayer σ) P - n.factorial * D := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h0, Finset.sum_const, nsmul_eq_mul, hc, mul_neg, ← sub_eq_add_neg]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have e : a / (2000 * (n : ℝ) ^ 2) * n * sepSum P (fun x : Fin n => x) = a / 2000 * sepRho P := by
    unfold sepRho
    field_simp
  rw [h2, e] at h1
  have h4 : N⁻¹ * ∑ σ : Equiv.Perm (Fin n), K (matchLayer σ) P ≤
      n.factorial * (D + Real.exp (b + a * crossPot P - a / 2000 * sepRho P)) := by
    rw [mul_add]
    linarith only [h1]
  rw [inv_mul_le_iff₀ hN] at h4
  exact h4.trans_eq (by ring)

/-! ## Merging of the two circuits -/

/-- **Merging without the one-site twirls.** The property `Circuit.Merges` for the blocks with at least two sites. -/
def Circuit.MergesFree (𝒞 : Circuit n) (q t : ℕ) (μ : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : SecOp n q t 0 α) (a b D N : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ D → 0 < N →
    (∀ P, ValidP P → hsN (partCE t α (bigP P) Z) ≤ (D + Real.exp (b + a * crossPot P)) * N) →
      ∀ P, ValidP P →
        hsN (partCE t α (bigP P) (𝒞.one.ch q t 0 α Z)) ≤ (D + Real.exp (b + a * crossPot P - a * μ * sepRho P)) * N

/-- **One gate on a random pair of sites** merges at the rate `1 / (200 n)`. -/
theorem mergesFree_pairCircuit (hq : 2 ≤ q) (hn : 2 ≤ n) (t : ℕ) : (pairCircuit hn).MergesFree q t (1 / (200 * n)) := by
  intro α _ _ Z a b D N ha ha' hD hN h P hP
  have h' : ∀ Q, ValidP Q → hsN (partCE t α (bigP Q) (chanList t 0 α [] Z)) ≤ (D + Real.exp (b + a * crossPot Q)) * N := by
    intro Q hQ
    rw [chanList_nil]
    exact h Q hQ
  have hn1 : 1 ≤ n := by omega
  have hw0 := ApproxDesign.unifW_nonneg hn
  have hw1 := sum_unifW hn
  have hone : (pairCircuit hn).one.ch q t 0 α Z = annChanW t 0 α (unifW n) 1 Z := by
    show (pairSL hn 1).ch q t 0 α Z = _
    rw [ch_pairSL]
  have h01 : annChanW t 0 α (unifW n) 1 Z = ∑ e : Edge n, ((unifW n e : ℝ) : ℂ) • gateCE t 0 α e Z := by
    show annChanW t 0 α (unifW n) (0 + 1) Z = _
    rw [annChanW_succ, annChanW_zero, avgGateCEw_apply]
  have hsum : partCE t α (bigP P) (annChanW t 0 α (unifW n) 1 Z) =
      ∑ e : Edge n, ((unifW n e : ℝ) : ℂ) • partCE t α (bigP P) (gateCE t 0 α e Z) := by
    rw [h01, map_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [map_smul]
  rw [hone, hsum]
  refine (hsN_sum_smul_le hw0 hw1 fun e : Edge n => partCE t α (bigP P) (gateCE t 0 α e Z)).trans ?_
  obtain ⟨X, hX⟩ : ∃ X, X = b + a * crossPot P := ⟨_, rfl⟩
  have hterm : ∀ e : Edge n, unifW n e * hsN (partCE t α (bigP P) (gateCE t 0 α e Z)) ≤
      unifW n e * ((D + Real.exp X) * N) - (unifW n e * sepInd P e.1.1 e.1.2) * (a / 200 * Real.exp X * N) := by
    intro e
    have h2 : hsN (partCE t α (bigP P) (chanList t 0 α [e] Z)) ≤
        (D + Real.exp (b + a * crossPot P - a / 100 * sepInd P e.1.1 e.1.2)) * N :=
      mergeRec_single_le (K := fun l Q => hsN (partCE t α (bigP Q) (chanList t 0 α l Z)))
        (mergeRec_free t α hq Z) hn1 ha ha' hN h' e hP
    rw [chanList_cons, chanList_nil, ← hX] at h2
    obtain ⟨y, hy⟩ : ∃ y, y = sepInd P e.1.1 e.1.2 := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := hy ▸ sepInd_nonneg _ _ _
    have hy1 : y ≤ 1 := hy ▸ sepInd_le_one _ _ _
    rw [← hy] at h2 ⊢
    have h3 : Real.exp (X - a / 100 * y) ≤ Real.exp X * (1 - a / 200 * y) := by
      rw [sub_eq_add_neg, Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos X).le
      have h4 : a / 100 * y ≤ 1 := by
        have := mul_le_mul (by linarith only [ha'] : a / 100 ≤ 1) hy1 hy0 zero_le_one
        linarith only [this]
      refine (Rqc.exp_neg_le_one_sub_half (mul_nonneg (by positivity) hy0) h4).trans_eq (by ring)
    have h5 := mul_le_mul_of_nonneg_right h3 hN.le
    refine (mul_le_mul_of_nonneg_left h2 (hw0 e)).trans ?_
    have h6 : (D + Real.exp (X - a / 100 * y)) * N ≤ (D + Real.exp X) * N - y * (a / 200 * Real.exp X * N) := by
      linarith only [h5]
    refine (mul_le_mul_of_nonneg_left h6 (hw0 e)).trans_eq (by ring)
  refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1, one_mul, ← hX]
  have h7 := sepRho_div_le_sum_unifW hn hP
  have h8 := mul_le_mul_of_nonneg_right h7 (show 0 ≤ a / 200 * Real.exp X * N by
    have := Real.exp_pos X
    positivity)
  have e : X - a * (1 / (200 * n)) * sepRho P = X + -(a / 200 * (sepRho P / n)) := by ring
  have h9 : Real.exp X * (1 - a / 200 * (sepRho P / n)) ≤ Real.exp (X - a * (1 / (200 * n)) * sepRho P) := by
    rw [e, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos X).le
    linarith only [Real.add_one_le_exp (-(a / 200 * (sepRho P / n)))]
  have h10 := mul_le_mul_of_nonneg_right h9 hN.le
  linarith only [h8, h10]

/-- **One layer on a random perfect matching** merges at the rate `1 / 2000`. -/
theorem mergesFree_matchCircuit (hq : 2 ≤ q) (hn : 1 ≤ n) (t : ℕ) : (matchCircuit n).MergesFree q t (1 / 2000) := by
  intro α _ _ Z a b D N ha ha' hD hN h P hP
  have h' : ∀ Q, ValidP Q → hsN (partCE t α (bigP Q) (chanList t 0 α [] Z)) ≤ (D + Real.exp (b + a * crossPot Q)) * N := by
    intro Q hQ
    rw [chanList_nil]
    exact h Q hQ
  have hone : (matchCircuit n).one.ch q t 0 α Z = matchOut t 0 α n 1 Z := by
    show (matchSL n 1).ch q t 0 α Z = _
    rw [ch_matchSL]
  have hlay : matchOut t 0 α n 1 Z = layerAvg t 0 α Z := by
    show matchOut t 0 α n (0 + 1) Z = _
    rw [matchOut_succ, matchOut_zero]
  rw [hone, hlay, show a * (1 / 2000) * sepRho P = a / 2000 * sepRho P by ring]
  have h1 : ∑ σ : Equiv.Perm (Fin n), hsN (partCE t α (bigP P) (chanList t 0 α (matchLayer σ) Z)) ≤
      n.factorial * ((D + Real.exp (b + a * crossPot P - a / 2000 * sepRho P)) * N) :=
    mergeRec_sum_matchLayer_le (K := fun l Q => hsN (partCE t α (bigP Q) (chanList t 0 α l Z)))
      (mergeRec_free t α hq Z) hn ha ha' hN h' hP
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : hsN (partCE t α (bigP P) (layerAvg t 0 α Z)) ≤
      (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), hsN (partCE t α (bigP P) (chanList t 0 α (matchLayer σ) Z)) := by
    refine (hsN_map_layerAvg_le t α (partCE t α (bigP P)) Z).trans (le_of_eq ?_)
    show ∑ σ : Equiv.Perm (Fin n),
      1 / (n.factorial : ℝ) * hsN (partCE t α (bigP P) (chanList t 0 α (matchLayer σ) Z)) = _
    rw [one_div]
    exact (Finset.mul_sum _ _ _).symm
  exact h2.trans ((inv_mul_le_iff₀ hfac).2 h1)

/-! ## The decay of the potential and one round -/

/-- **The decay of the potential**, with an additive constant. -/
theorem Circuit.MergesFree.decay {𝒞 : Circuit n} {t : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 𝒞.MergesFree q t μ)
    (hn : 1 ≤ n) (α : Type) [Fintype α] [DecidableEq α] (Z : SecOp n q t 0 α) {b D N : ℝ} (hD : 0 ≤ D) (hN : 0 < N)
    (h : ∀ P, ValidP P → hsN (partCE t α (bigP P) Z) ≤ (D + Real.exp (b + crossPot P)) * N) (i : ℕ) :
    ∀ P, ValidP P → hsN (partCE t α (bigP P) (𝒞.run q t 0 α i Z)) ≤
      (D + Real.exp (b + 1 + (1 - μ / 2) ^ i * crossPot P)) * N := by
  have hr0 : 0 ≤ 1 - μ / 2 := by linarith only [hμ1]
  have hr1 : 1 - μ / 2 ≤ 1 := by linarith only [hμ0]
  have key : ∀ i : ℕ, ∀ P, ValidP P → hsN (partCE t α (bigP P) (𝒞.run q t 0 α i Z)) ≤
      (D + Real.exp (b + (1 - (1 - μ / 2) ^ i) + (1 - μ / 2) ^ i * crossPot P)) * N := by
    intro i
    induction i with
    | zero =>
      intro P hP
      rw [Circuit.run_zero]
      simp only [pow_zero, sub_self, add_zero, one_mul]
      exact h P hP
    | succ i ih =>
      intro P hP
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (1 - μ / 2) ^ i := ⟨_, rfl⟩
      have hx0 : 0 ≤ x := hx ▸ pow_nonneg hr0 i
      have hx1 : x ≤ 1 := hx ▸ pow_le_one₀ hr0 hr1
      rw [← hx] at ih
      have h1 := hM α (𝒞.run q t 0 α i Z) x (b + (1 - x)) D N hx0 hx1 hD hN ih P hP
      rw [Circuit.run_succ]
      refine h1.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.exp_le_exp.2 ?_)) hN.le)
      have h2 := mul_le_mul_of_nonneg_left (crossPot_le hP hn) (mul_nonneg hx0 hμ0)
      rw [pow_succ, ← hx]
      linarith only [h2]
  intro P hP
  refine (key i P hP).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.exp_le_exp.2 ?_)) hN.le)
  have hx0 : 0 ≤ (1 - μ / 2) ^ i := pow_nonneg hr0 i
  linarith only [hx0]

/-- **One round without the one-site twirls.** If the partitions with a very large block are bounded by `D N`, then `i` steps with
`(1 - μ / 2) ^ i ≤ η / 2400` decrease the exponent `h` by `η n / 800 - 1`. -/
theorem Circuit.MergesFree.round {𝒞 : Circuit n} {t : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 𝒞.MergesFree q t μ)
    (hn : 1 ≤ n) (α : Type) [Fintype α] [DecidableEq α] (Z : SecOp n q t 0 α) {D N η h : ℝ} (hD : 0 ≤ D) (hN : 0 < N)
    {i : ℕ} (hi : (1 - μ / 2) ^ i ≤ η / 2400)
    (hgiant : ∀ Qs : List (Finset (Fin n)), ValidP Qs → ∀ A ∈ Qs, ((Aᶜ).card : ℝ) ≤ η * n →
      hsN (partCE t α (bigP Qs) Z) ≤ D * N)
    (hZ : hsN Z ≤ (D + Real.exp h) * N) :
    hsN (𝒞.run q t 0 α i Z) ≤ (D + Real.exp (h - η / 800 * n + 1)) * N := by
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hstart : ∀ Qs : List (Finset (Fin n)), ValidP Qs →
      hsN (partCE t α (bigP Qs) Z) ≤ (D + Real.exp (h - η * n / 400 + crossPot Qs)) * N := by
    intro Qs hQs
    by_cases hA : ∃ A ∈ Qs, ((Aᶜ).card : ℝ) ≤ η * n
    · obtain ⟨A, hA, hAc⟩ := hA
      refine (hgiant Qs hQs A hA hAc).trans (mul_le_mul_of_nonneg_right ?_ hN.le)
      have h1 := Real.exp_pos (h - η * n / 400 + crossPot Qs)
      linarith only [h1]
    · have h1 := crossPot_ge_of_no_giant (η := η) hQs fun A hA' => not_le.1 fun h' => hA ⟨A, hA', h'⟩
      refine (hsN_map_le (isCondExp_partCE t α (pairwise_bigP hQs)) Z).trans (hZ.trans (mul_le_mul_of_nonneg_right ?_ hN.le))
      have h2 := Real.exp_le_exp.2 (show h ≤ h - η * n / 400 + crossPot Qs by linarith only [h1])
      linarith only [h2]
  have h1 := Circuit.MergesFree.decay hμ0 hμ1 hM hn α Z hD hN hstart i (singlesP n) (validP_singlesP n)
  rw [partCE_bigP_singlesP] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.exp_le_exp.2 ?_)) hN.le)
  have hx0 : 0 ≤ (1 - μ / 2) ^ i := pow_nonneg (by linarith only [hμ1]) _
  have hcp : crossPot (singlesP n) ≤ 3 * n := by
    linarith only [crossPot_le (validP_singlesP n) hn, sepRho_le (singlesP n), hn1R]
  have h3 := mul_le_mul_of_nonneg_left hcp hx0
  have h4 := mul_le_mul_of_nonneg_right hi (mul_nonneg (by norm_num) hnR : (0 : ℝ) ≤ 3 * n)
  linarith only [h3, h4]

end StrongKDesign.UnifAdd

end

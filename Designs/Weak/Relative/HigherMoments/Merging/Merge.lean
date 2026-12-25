import Designs.Weak.Relative.HigherMoments.Merging.SiteTwirls
import Designs.KCopies.HilbertSchmidt.BlockSweeps
import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Weak.Relative.HigherMoments.Merging.LargePair
import Designs.Weak.Relative.HigherMoments.Merging.PathPair

/-!
# Relative-error `k`-designs: the merge recursion

The squared norm `procK Y l P` of a matrix after the gates of `l` and the twirls of the blocks of `P` satisfies the
recursion `MergeRec` of `Partitions.lean`, if the gap of every gate that joins two disjoint blocks is
at least the weight `mergeP`.

## Main results

* `hsN_merge_le`: the inequality `‖E G Z‖² ≤ c ‖F Z‖² + (1 - c) ‖Q Z‖²` for four conditional expectations, where `c` is
  a lower bound for the gap of `G` on matrices that `E` fixes and `F` maps to zero.
* `mergeRec_procK`: the recursion for `procK`.
* `pairGapAt_zero`, `pairGapAt_mono`, `pairGapAt_mergeP`: the gap hypothesis for the weight `0`, for a smaller weight,
  and for the weight `mergeP`.

Proof idea. In the application `E` is the twirl of the partition, `G` the twirl of the last gate, `F` the twirl of the
partition with the two blocks merged and `Q` that of the partition with both ends of the gate split off. The parts
`V = E G Z - F Z` and `D = Q Z - F Z` are orthogonal to the image of `F`, and `V = E G D`. So `‖V‖² = ⟨G V, D⟩`, and
expanding `‖G V - (1 - c) D‖² ≥ 0` with the gap bound for `‖G V‖²` gives `‖V‖² ≤ (1 - c) ‖D‖²`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **One merge step.** `F` is the smallest of the four conditional expectations and `E G Q = E G`. If `G` shrinks the
squared norm by `1 - c` on matrices that `E` fixes and `F` maps to zero, then `‖E G Z‖² ≤ c ‖F Z‖² + (1 - c) ‖Q Z‖²`. -/
theorem hsN_merge_le {ι : Type*} [Fintype ι] [DecidableEq ι] {E G F Q : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : Rqc.IsCondExp E) (hG : Rqc.IsCondExp G) (hF : Rqc.IsCondExp F) (hQ : Rqc.IsCondExp Q)
    (hEF : ∀ X, E (F X) = F X) (hGF : ∀ X, G (F X) = F X) (hQF : ∀ X, Q (F X) = F X)
    (hEGQ : ∀ X, E (G (Q X)) = E (G X)) {c : ℝ} (hc : c < 1)
    (hgap : ∀ V, E V = V → F V = 0 → hsN (G V) ≤ (1 - c) * hsN V) (Z : Matrix ι ι ℂ) :
    hsN (E (G Z)) ≤ c * hsN (F Z) + (1 - c) * hsN (Q Z) := by
  have hFE : ∀ X, F (E X) = F X := hE.comp_eq_of_comp_eq hF hEF
  have hFG : ∀ X, F (G X) = F X := hG.comp_eq_of_comp_eq hF hGF
  have hFQ : ∀ X, F (Q X) = F X := hQ.comp_eq_of_comp_eq hF hQF
  set V := E (G Z) - F Z with hVdef
  set D := Q Z - F Z with hD
  have hVD : V = E (G D) := by rw [hD, map_sub, map_sub, hEGQ, hGF, hEF]
  have h1 : hsN (E (G Z)) = hsN (F Z) + hsN V := by
    have := hsN_pythagoras hF (E (G Z)); rwa [hFE, hFG] at this
  have h2 : hsN (Q Z) = hsN (F Z) + hsN D := by
    have := hsN_pythagoras hF (Q Z); rwa [hFQ] at this
  have hEV : E V = V := by rw [hVD, hE.idem]
  have hFV : F V = 0 := by rw [hVdef, map_sub, hFE, hFG, hF.idem, sub_self]
  have hg := hgap V hEV hFV
  have h3 : hsN V = ((G V)ᴴ * D).trace.re := by
    have a1 : (Vᴴ * E (G D)).trace = ((E V)ᴴ * G D).trace := by rw [← hE.map_conjTranspose, hE.trace_mul]
    have a2 : (Vᴴ * G D).trace = ((G V)ᴴ * D).trace := by rw [← hG.map_conjTranspose, hG.trace_mul]
    show (Vᴴ * V).trace.re = _
    nth_rewrite 2 [hVD]
    rw [a1, hEV, a2]
  have h4 := hsN_nonneg (G V - ((1 - c : ℝ) : ℂ) • D)
  have h5 : hsN (G V - ((1 - c : ℝ) : ℂ) • D) = hsN (G V) - 2 * (1 - c) * hsN V + (1 - c) ^ 2 * hsN D := by
    rw [sub_eq_add_neg, hsN_add, hsN_neg, h3]
    simp only [hsN, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, trace_neg, trace_smul,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.neg_re, Complex.re_ofReal_mul]
    ring
  rw [h5] at h4
  have h6 : (1 - c) * hsN V ≤ (1 - c) * ((1 - c) * hsN D) := by nlinarith
  have h7 := le_of_mul_le_mul_left h6 (by linarith)
  rw [h1, h2]; linarith

/-- **The merge recursion for `procK`**, given that every gate between two disjoint blocks has gap at least
`mergeP p₀ b₀` of the block sizes. -/
theorem mergeRec_procK {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] {p₀ : ℝ} {b₀ : ℕ} (hp : p₀ < 1)
    (hgap : ∀ (A B : Finset (Fin n)) (e : Edge n), Disjoint A B → e.1.1 ∈ A → e.1.2 ∈ B →
      PairGapAt t α q A B e (mergeP p₀ b₀ A.card B.card))
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : MergeRec p₀ b₀ (procK t α Y) where
  perm l P P' hP h := by unfold procK; rw [partCE_perm t α hP.1 h]
  inside l P e A hP hA h₁ h₂ := by
    unfold procK
    rw [chanList_append, chanList_cons, chanList_nil, gateCE_eq_regionCE_pair,
      partCE_regionCE t α hP.1 hA (Finset.insert_subset h₁ (Finset.singleton_subset_iff.2 h₂))]
  merge l e A B R hP h₁ h₂ := by
    have hP1 := hP.1
    have hM := hP.merge.1
    have hAB : Disjoint A B := (List.pairwise_cons.1 hP1).1 B (by simp)
    have hAR : ∀ S ∈ R, Disjoint A S := fun S hS => (List.pairwise_cons.1 hP1).1 S (by simp [hS])
    have hBR : ∀ S ∈ R, Disjoint B S := (List.pairwise_cons.1 (List.pairwise_cons.1 hP1).2).1
    have hpair : ({e.1.1, e.1.2} : Finset (Fin n)) ⊆ A ∪ B :=
      Finset.insert_subset (Finset.mem_union_left _ h₁) (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ h₂))
    unfold procK
    rw [chanList_append, chanList_cons, chanList_nil]
    refine hsN_merge_le (isCondExp_partCE t α hP1) (isCondExp_gateCE t 0 α e) (isCondExp_partCE t α hM)
      (isCondExp_partCE t α (hP.split h₁ h₂).1) (partCE_partCE_of_refines t α hM ?_) ?_
      (partCE_partCE_of_refines t α hM ?_) (partCE_gateCE_partCE t α hP1 e ?_) ?_ ?_ _
    · intro S hS
      simp only [List.mem_cons] at hS
      rcases hS with rfl | rfl | hS
      · exact ⟨_, List.mem_cons_self, Finset.subset_union_left⟩
      · exact ⟨_, List.mem_cons_self, Finset.subset_union_right⟩
      · exact ⟨S, List.mem_cons_of_mem _ hS, subset_rfl⟩
    · intro X
      rw [gateCE_eq_regionCE_pair, regionCE_partCE t α hM List.mem_cons_self hpair]
    · intro S hS
      simp only [splitP, List.mem_cons] at hS
      rcases hS with rfl | rfl | rfl | rfl | hS
      · exact ⟨_, List.mem_cons_self, (Finset.erase_subset _ _).trans Finset.subset_union_left⟩
      · exact ⟨_, List.mem_cons_self, Finset.singleton_subset_iff.2 (Finset.mem_union_left _ h₁)⟩
      · exact ⟨_, List.mem_cons_self, (Finset.erase_subset _ _).trans Finset.subset_union_right⟩
      · exact ⟨_, List.mem_cons_self, Finset.singleton_subset_iff.2 (Finset.mem_union_right _ h₂)⟩
      · exact ⟨S, List.mem_cons_of_mem _ hS, subset_rfl⟩
    · intro S hS
      have n₁ : e.1.1 ∉ B := Finset.disjoint_left.1 hAB h₁
      have n₂ : e.1.2 ∉ A := Finset.disjoint_right.1 hAB h₂
      simp only [splitP, List.mem_cons] at hS
      rcases hS with rfl | rfl | rfl | rfl | hS
      · exact Or.inr ⟨by simp [n₂], A, by simp, Finset.erase_subset _ _⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨by simp [n₁], B, by simp, Finset.erase_subset _ _⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨by simp [Finset.disjoint_left.1 (hAR S hS) h₁, Finset.disjoint_left.1 (hBR S hS) h₂],
          S, by simp [hS], subset_rfl⟩
    · unfold mergeP; split_ifs <;> [norm_num; exact hp]
    · intro V hV hFV
      have fix : ∀ S ∈ A :: B :: R, regionCE t 0 α S V = V := fun S hS => by
        rw [← hV, regionCE_partCE t α hP1 hS subset_rfl]
      refine hgap A B e hAB h₁ h₂ V (fix A (by simp)) (fix B (by simp)) ?_
      have hR : partCE t α R V = V := by
        rw [← hV, partCE_partCE_of_refines t α hP1 fun S hS => ⟨S, by simp [hS], subset_rfl⟩]
      have hcomm : partCE t α ((A ∪ B) :: R) V = regionCE t 0 α (A ∪ B) (partCE t α R V) := by
        rw [partCE_perm t α hM (P' := R ++ [A ∪ B]) (List.perm_append_singleton _ _).symm]
        have : ∀ (L : List (Finset (Fin n))) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
            partCE t α (L ++ [A ∪ B]) X = regionCE t 0 α (A ∪ B) (partCE t α L X) := by
          intro L
          induction L with
          | nil => intro X; rfl
          | cons S L ih => intro X; exact ih (regionCE t 0 α S X)
        exact this R V
      rw [← hFV, hcomm, hR]

/-! ## The gaps of a merge -/

section Weights

/-- A gap bound implies every smaller gap bound. -/
theorem pairGapAt_mono {n q t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] {A B : Finset (Fin n)} {e : Edge n}
    {c c' : ℝ} (h : c' ≤ c) (hg : PairGapAt t α q A B e c) : PairGapAt t α q A B e c' := fun V h₁ h₂ h₃ =>
  (hg V h₁ h₂ h₃).trans (mul_le_mul_of_nonneg_right (by linarith) (hsN_nonneg V))

/-- Without copies (`t = 0`) every gap bound holds, because the only matrix that a twirl maps to zero is zero. -/
theorem pairGapAt_zero {n q : ℕ} (α : Type*) [Fintype α] [DecidableEq α] {A B : Finset (Fin n)} {e : Edge n}
    {c : ℝ} : PairGapAt 0 α q A B e c := by
  intro V _ _ h
  rw [regionCE_zero] at h
  simp [h, hsN]

/-- For `t ≤ k` a gate that joins two disjoint blocks has gap `59/100` if one of them has at least `100 k! + 3` sites,
and gap `18/100` otherwise, because the path gap `(q − 1)² / (q² + 1)` is at least `1/5`. -/
theorem pairGapAt_mergeP {n q k t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (ht : t ≤ k)
    {A B : Finset (Fin n)} {e : Edge n} (hAB : Disjoint A B) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) :
    PairGapAt t α q A B e (mergeP (18 / 100) (100 * k.factorial + 3) A.card B.card) := by
  unfold mergeP
  split_ifs with hb
  · exact pairGapAt_of_large t _ hq ht hAB h₁ h₂ hb
  · rcases Nat.eq_zero_or_pos t with rfl | ht0
    · exact pairGapAt_zero _
    · have h5 : (18 / 100 : ℝ) ≤ 1 / 5 := by norm_num
      exact pairGapAt_mono _ (h5.trans (one_fifth_le_pathGapGe_value hq))
        (pairGapAt_of_pathGapGe _ (pathGapGe_value hq k) ht0 ht hAB h₁ h₂)

end Weights

end StrongKDesign

end

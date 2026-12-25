import Designs.Weak.Relative.HigherMoments.Merging.CopyPermutations
import Designs.Weak.Relative.HigherMoments.Merging.OneGate

/-!
# Relative-error `k`-designs: a gate at a large block

Let `V` be invariant under the Haar twirls of two disjoint regions `A` and `B`, and let the twirl of `A ∪ B` map `V`
to zero. If one of the regions is large compared with `log (t!)`, then a Haar gate between a site of `A` and a site
of `B` reduces the squared Hilbert-Schmidt norm of `V` to at most `41/100` of its value. The constant does not depend
on the number of copies `t`.

## Main results

* `hsN_regionCE_pair_le_of_large`: the bound `41/100` for a region `B` with `100 * t! ≤ q ^ (|B| - 1)`.
* `pairGapAt_of_large`: the pair gap `59/100` for `t ≤ k` if `A` or `B` has at least `100 * k! + 3` sites.

## Proof idea

Write `V = ∑ τ, copyPerm τ * Z τ` with every `Z τ` maximally mixed on the copies of `B` and invariant under the twirl
of `A`. Split `Z τ` into its part that is also maximally mixed on the copies of `A` and the rest `X τ`. The first
parts add up to a matrix `w` that is fixed by the twirl of `A ∪ B`, hence orthogonal to `V` and to the image `P V` under
the gate, and fixed by the gate. The terms `copyPerm τ * X τ` are almost orthogonal, before and after the gate, and
the gate reduces each of them to `2/5` (`hsN_regionCE_pair_le`). So `‖P V‖² + ‖w‖² = ‖P (V - w)‖²` is at most
`41/100 * ‖V - w‖² = 41/100 * (‖V‖² + ‖w‖²)`, and the bound for `V` follows.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- A matrix fixed by the twirls of `A` and `B` is a sum of `copyPerm τ * Z τ` with every `Z τ` maximally mixed on the
copies of `B` and fixed by the twirl of `A`. -/
theorem largePair_exists_sum (hq : 1 ≤ q) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    {V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hA : regionCE t 0 α A V = V)
    (hB : regionCE t 0 α B V = V) :
    ∃ Z : Equiv.Perm (Fin t) → Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
      V = ∑ τ, copyPerm t α τ * Z τ ∧ (∀ τ, cdep t α (Finset.univ ×ˢ B) (Z τ) = Z τ) ∧
        ∀ τ, regionCE t 0 α A (Z τ) = Z τ := by
  obtain ⟨Z, hV, hZ⟩ := exists_eq_sum_copyPerm_mul t α hq hB
  refine ⟨fun τ => regionCE t 0 α A (Z τ), ?_, fun τ => ?_, fun τ => (isCondExp_regionCE t 0 α A).idem _⟩
  · conv_lhs => rw [← hA, hV, map_sum]
    exact Finset.sum_congr rfl fun τ _ => regionCE_copyPerm_mul t α A τ (Z τ)
  · rw [cdep_regionCE_comm t α hAB.symm, hZ]

/-- The gate reduces a sum of `copyPerm τ * X τ` to `41/100` of its squared norm, if every `X τ` is fixed by the twirl
of `A`, maximally mixed on the copies of the large region `B`, and has no part that is maximally mixed on the copies of
`A`. -/
theorem largePair_hsN_sum_le (hq : 2 ≤ q) {A B : Finset (Fin n)} (hAB : Disjoint A B) {i l : Fin n}
    (hi : i ∈ A) (hl : l ∈ B) (hB : 100 * t.factorial ≤ q ^ (B.card - 1))
    {X : Equiv.Perm (Fin t) → Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hXA : ∀ τ, regionCE t 0 α A (X τ) = X τ) (hXB : ∀ τ, cdep t α (Finset.univ ×ˢ B) (X τ) = X τ)
    (hX0 : ∀ τ, cdep t α (Finset.univ ×ˢ A) (X τ) = 0) :
    hsN (regionCE t 0 α {i, l} (∑ τ, copyPerm t α τ * X τ)) ≤ 41 / 100 * hsN (∑ τ, copyPerm t α τ * X τ) := by
  have hsub : ∀ {R : Finset (Fin n)}, R ⊆ B → ∀ τ, cdep t α (Finset.univ ×ˢ R) (X τ) = X τ := fun {R} hR τ => by
    conv_lhs => rw [← hXB τ, cdep_cdep t α (by omega),
      Finset.union_eq_right.2 (Finset.product_subset_product_right hR)]
    exact hXB τ
  have hE := hsub (Finset.erase_subset l B)
  have hd : Disjoint (B.erase l) {i, l} := by
    rw [Finset.disjoint_right]
    intro x hx hxB
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.disjoint_left.1 hAB hi (Finset.mem_of_mem_erase hxB)
    · exact Finset.ne_of_mem_erase hxB (Finset.mem_singleton.1 hx)
  have h1 := abs_hsN_sum_copyPerm_sub_le t α hq hE
  have h2 := abs_hsN_sum_copyPerm_sub_le t α hq (B := B.erase l) (W := fun τ => regionCE t 0 α {i, l} (X τ))
    fun τ => by rw [cdep_regionCE_comm t α hd, hE]
  have h3 : ∑ τ, hsN (regionCE t 0 α {i, l} (X τ)) ≤ 2 / 5 * ∑ τ, hsN (X τ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun τ _ => hsN_regionCE_pair_le t α hq hi (Finset.disjoint_right.1 hAB hl) (hXA τ)
      (hsub (Finset.singleton_subset_iff.2 hl) τ) (hX0 τ)
  have hP : regionCE t 0 α {i, l} (∑ τ, copyPerm t α τ * X τ) =
      ∑ τ, copyPerm t α τ * regionCE t 0 α {i, l} (X τ) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun τ _ => regionCE_copyPerm_mul t α _ τ (X τ)
  have hγ : (t.factorial : ℝ) / (q : ℝ) ^ (B.erase l).card ≤ 1 / 100 := by
    have hq0 : (0 : ℝ) < (q : ℝ) ^ (B.card - 1) := pow_pos (by exact_mod_cast (by omega : 0 < q)) _
    have hB' : 100 * (t.factorial : ℝ) ≤ (q : ℝ) ^ (B.card - 1) := by exact_mod_cast hB
    rw [Finset.card_erase_of_mem hl, div_le_iff₀ hq0]
    linarith only [hB']
  have hS : 0 ≤ ∑ τ, hsN (X τ) := Finset.sum_nonneg fun τ _ => hsN_nonneg _
  have hS' : 0 ≤ ∑ τ, hsN (regionCE t 0 α {i, l} (X τ)) := Finset.sum_nonneg fun τ _ => hsN_nonneg _
  have h1' := (abs_le.1 (h1.trans (mul_le_mul_of_nonneg_right hγ hS))).1
  have h2' := (abs_le.1 (h2.trans (mul_le_mul_of_nonneg_right hγ hS'))).2
  rw [hP]
  linarith only [h1', h2', h3, hS]

/-- **A gate at a large region.** If `V` is fixed by the twirls of the disjoint regions `A` and `B`, the twirl of
`A ∪ B` maps `V` to zero, and `100 * t! ≤ q ^ (|B| - 1)`, then a gate between `A` and `B` reduces `‖V‖²` to at most
`41/100 * ‖V‖²`. -/
theorem hsN_regionCE_pair_le_of_large (hq : 2 ≤ q) {A B : Finset (Fin n)} (hAB : Disjoint A B) {i l : Fin n}
    (hi : i ∈ A) (hl : l ∈ B) (hB : 100 * t.factorial ≤ q ^ (B.card - 1))
    {V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hA : regionCE t 0 α A V = V) (hB' : regionCE t 0 α B V = V)
    (h0 : regionCE t 0 α (A ∪ B) V = 0) : hsN (regionCE t 0 α {i, l} V) ≤ 41 / 100 * hsN V := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨Z, hV, hZB, hZA⟩ := largePair_exists_sum t α hq1 hAB hA hB'
  set T := cdep (q := q) t α (Finset.univ ×ˢ A) with hT
  have hTC : Rqc.IsCondExp T := isCondExp_cdep t α hq1 _
  have hG := isCondExp_regionCE (q := q) t 0 α (A ∪ B)
  -- the part of `V` that is maximally mixed on the copies of `A` and `B`
  set w := ∑ τ, copyPerm t α τ * T (Z τ) with hw
  have hTB : ∀ τ, T (Z τ) = cdep t α (Finset.univ ×ˢ (A ∪ B)) (Z τ) := fun τ => by
    conv_lhs => rw [← hZB τ, hT, cdep_cdep t α hq1, ← Finset.product_union]
  have hGw : regionCE t 0 α (A ∪ B) w = w := by
    rw [hw, map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [regionCE_copyPerm_mul, hTB, regionCE_cdep_univ]
  have hil : ({i, l} : Finset (Fin n)) ⊆ A ∪ B :=
    Finset.insert_subset (Finset.mem_union_left _ hi) (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hl))
  have hPw : regionCE t 0 α {i, l} w = w := by
    have h := regionCE_partCE t α (List.pairwise_singleton _ (A ∪ B)) (List.mem_singleton_self _) hil w
    rwa [show partCE t α [A ∪ B] w = regionCE t 0 α (A ∪ B) w from rfl, hGw] at h
  have hVw : V - w = ∑ τ, copyPerm t α τ * (Z τ - T (Z τ)) := by
    simp only [Matrix.mul_sub, Finset.sum_sub_distrib, ← hV, hw]
  have hmain := largePair_hsN_sum_le t α hq hAB hi hl hB (X := fun τ => Z τ - T (Z τ))
    (fun τ => by rw [map_sub, hZA, hT, regionCE_cdep_univ])
    (fun τ => by
      rw [map_sub, hZB, hTB, cdep_cdep t α hq1, ← Finset.product_union, Finset.union_eq_right.2
        Finset.subset_union_right])
    (fun τ => by rw [← hT, map_sub, hTC.idem, sub_self])
  -- `w` is orthogonal to `V` and to its image under the gate
  have hpyth : ∀ Y, regionCE t 0 α (A ∪ B) Y = 0 → hsN (Y - w) = hsN Y + hsN w := fun Y hY => by
    have h := hsN_pythagoras hG (Y - w)
    rw [map_sub, hY, hGw, zero_sub, hsN_neg, sub_neg_eq_add, sub_add_cancel] at h
    linarith only [h]
  rw [← hVw, map_sub, hPw, hpyth V h0,
    hpyth _ (by rw [regionCE_regionCE_of_subset' α t 0 hil, h0])] at hmain
  linarith only [hmain, hsN_nonneg w]

/-- **Pair gap at a large block.** If one of the disjoint blocks `A`, `B` has at least `100 * k! + 3` sites, a gate
between them has the pair gap `59/100` on `t ≤ k` copies. -/
theorem pairGapAt_of_large {k : ℕ} (hq : 2 ≤ q) (ht : t ≤ k) {A B : Finset (Fin n)} {e : Edge n}
    (hAB : Disjoint A B) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) (hb : 100 * k.factorial + 3 ≤ max A.card B.card) :
    PairGapAt t α q A B e (59 / 100) := by
  have hsize : ∀ b, 100 * k.factorial + 3 ≤ b → 100 * t.factorial ≤ q ^ (b - 1) := fun b hb =>
    calc 100 * t.factorial ≤ b - 1 := by have := Nat.factorial_le ht; omega
      _ ≤ 2 ^ (b - 1) := Nat.lt_two_pow_self.le
      _ ≤ q ^ (b - 1) := Nat.pow_le_pow_left hq _
  intro V hA hB h0
  rw [gateCE_eq_regionCE_pair, show (1 : ℝ) - 59 / 100 = 41 / 100 by norm_num]
  rcases le_max_iff.1 hb with h | h
  · rw [Finset.pair_comm]
    exact hsN_regionCE_pair_le_of_large t α hq hAB.symm h₂ h₁ (hsize _ h) hB hA (by rwa [Finset.union_comm])
  · exact hsN_regionCE_pair_le_of_large t α hq hAB h₁ h₂ (hsize _ h) hA hB h0

end StrongKDesign

end

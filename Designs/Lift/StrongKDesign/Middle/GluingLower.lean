import StrongKDesign.Middle.Gluing
import RqcLean.Haar.Weingarten.GluingLowerSpectator

/-!
# Lower half of the gluing sandwich, ordinary sectors (Schuster–Haferkamp–Huang Lemma 8, lower CP half)

`StrongKDesign/Middle/Gluing.lean` proves the upper half
`E_{B ∪ C} ∘ E_{A ∪ B} ≤_CP exp (4 r² / q^{|B|}) · E_{A ∪ B ∪ C}`
(`regionCE_glue_cpLe`). This file proves the lower half, from `Rqc.Weingarten.twBC_comp_twAB_cpLe_lower_exp_spec`
(`RqcLean/Haar/Weingarten/GluingLowerSpectator.lean`), through the same register bridge.

## Main results

* `cpLe_glue_of_copyRange_lower`: `exp (-3 r² / q^{|B|}) · E_{A ∪ B ∪ C} ≤_CP E_{B ∪ C} ∘ E_{A ∪ B}` for
  representations with the copy ranges of the three regions and `2 r² ≤ q^{|B|}`;
* **`regionCE_glue_cpLe_lower`**: the same for `regionCE` in the ordinary sectors `p = 0 ∨ p' = 0`, `r = p + p'`;
* **`regionCE_glue_cpLe_two_sided`**: `(1 - δ) E_{A ∪ B ∪ C} ≤_CP E_{B ∪ C} ∘ E_{A ∪ B} ≤_CP (1 + δ) E_{A ∪ B ∪ C}`
  with `δ = exp (4 r² / q^{|B|}) - 1`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

section Copies

variable {r : ℕ} {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

/-- **Lower gluing with spectator, register form.** For pairwise disjoint regions `A, B, C`, representations with
the copy ranges of `A ∪ B`, `B ∪ C`, `A ∪ B ∪ C`, and `2 r² ≤ q^{|B|}`:
`exp (-3 r² / q^{|B|}) · E_{A ∪ B ∪ C} ≤_CP E_{B ∪ C} ∘ E_{A ∪ B}`. -/
theorem cpLe_glue_of_copyRange_lower (hq : 1 ≤ q) (g : I ≃ (Fin r → Reg n q) × T) (A B C : Finset (Fin n))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (πAB : UG (↥(A ∪ B) → Fin q) →ₜ* unitaryGroup I ℂ) (πBC : UG (↥(B ∪ C) → Fin q) →ₜ* unitaryGroup I ℂ)
    (πABC : UG (↥(A ∪ B ∪ C) → Fin q) →ₜ* unitaryGroup I ℂ) (h1 : GlueCopyRange g (A ∪ B) πAB)
    (h2 : GlueCopyRange g (B ∪ C) πBC) (h3 : GlueCopyRange g (A ∪ B ∪ C) πABC) (h2r : 2 * r ^ 2 ≤ q ^ B.card) :
    Rqc.CPLe (((Real.exp (-(3 * (r : ℝ) ^ 2 / (q : ℝ) ^ B.card)) : ℝ) : ℂ) • Rqc.groupTwirl (haar _) πABC)
        (Rqc.groupTwirl (haar _) πBC ∘ₗ Rqc.groupTwirl (haar _) πAB) ∧
      Rqc.CPLe (((2 - Real.exp (4 * (r : ℝ) ^ 2 / (q : ℝ) ^ B.card) : ℝ) : ℂ) • Rqc.groupTwirl (haar _) πABC)
        (Rqc.groupTwirl (haar _) πBC ∘ₗ Rqc.groupTwirl (haar _) πAB) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hcard : Fintype.card (↥B → Fin q) = q ^ B.card := by simp
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.2 ⟨hAC, hBC⟩
  have hBCA : Disjoint (B ∪ C) A := Finset.disjoint_union_left.2 ⟨hAB.symm, hAC.symm⟩
  set h := glueSplitH g A B C hAB hAC hBC with hh
  have cov : ∀ R P : Finset (Fin n), (∀ s, s ∈ A ∨ s ∈ B ∨ s ∈ C → s ∈ R ∨ s ∈ P) →
      ∀ s, s ∉ R → s ∈ P ∨ s ∈ (A ∪ B ∪ C)ᶜ := by
    intro R P hRP s hs
    by_cases hs' : s ∈ A ∪ B ∪ C
    · simp only [Finset.mem_union] at hs'
      rcases hRP s (by tauto) with h' | h'
      · exact absurd h' hs
      · exact Or.inl h'
    · exact Or.inr (Finset.mem_compl.2 hs')
  have eAB := groupTwirl_eq_regionTwirl_of_copyRange g (A ∪ B) πAB h1 (glueUnionEquiv A B hAB)
    (Rqc.Weingarten.specE h (Rqc.Weingarten.eAB _ _ _ r)) (fun _ _ => rfl) (fun X Y => by
      have key := fun x y : Reg n q => agreeOff_iff_of_cover (q := q) (x := x) (y := y) hABC
        (Finset.disjoint_left.2 fun s hs hs' => (Finset.mem_compl.1 hs') (Finset.mem_union_left C hs))
        (cov (A ∪ B) C (fun s hs => by simp only [Finset.mem_union]; tauto))
      show ((fun m => restrictB C ((g X).1 m)), (fun m => restrictB (A ∪ B ∪ C)ᶜ ((g X).1 m)), (g X).2) =
          ((fun m => restrictB C ((g Y).1 m)), (fun m => restrictB (A ∪ B ∪ C)ᶜ ((g Y).1 m)), (g Y).2) ↔ _
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨hC, hO, ht⟩
        exact ⟨fun m => (key _ _).2 ⟨congrFun hC m, congrFun hO m⟩, ht⟩
      · rintro ⟨hA, ht⟩
        exact ⟨funext fun m => ((key _ _).1 (hA m)).1, funext fun m => ((key _ _).1 (hA m)).2, ht⟩)
  have eBC := groupTwirl_eq_regionTwirl_of_copyRange g (B ∪ C) πBC h2 (glueUnionEquiv B C hBC)
    (Rqc.Weingarten.specE h (Rqc.Weingarten.eBC _ _ _ r)) (fun _ _ => rfl) (fun X Y => by
      have key := fun x y : Reg n q => agreeOff_iff_of_cover (q := q) (x := x) (y := y) hBCA
        (Finset.disjoint_left.2 fun s hs hs' => (Finset.mem_compl.1 hs')
          (by simp only [Finset.mem_union] at hs ⊢; tauto))
        (cov (B ∪ C) A (fun s hs => by simp only [Finset.mem_union]; tauto))
      show ((fun m => restrictB A ((g X).1 m)), (fun m => restrictB (A ∪ B ∪ C)ᶜ ((g X).1 m)), (g X).2) =
          ((fun m => restrictB A ((g Y).1 m)), (fun m => restrictB (A ∪ B ∪ C)ᶜ ((g Y).1 m)), (g Y).2) ↔ _
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨hC, hO, ht⟩
        exact ⟨fun m => (key _ _).2 ⟨congrFun hC m, congrFun hO m⟩, ht⟩
      · rintro ⟨hA, ht⟩
        exact ⟨funext fun m => ((key _ _).1 (hA m)).1, funext fun m => ((key _ _).1 (hA m)).2, ht⟩)
  have eABC := groupTwirl_eq_regionTwirl_of_copyRange g (A ∪ B ∪ C) πABC h3
    ((glueUnionEquiv (A ∪ B) C hABC).trans (((glueUnionEquiv A B hAB).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _)))
    (Rqc.Weingarten.specE h (Rqc.Weingarten.eABC _ _ _ r)) (fun _ _ => rfl) (fun X Y => by
      show (((), (fun m => restrictB (A ∪ B ∪ C)ᶜ ((g X).1 m)), (g X).2) =
          ((), (fun m => restrictB (A ∪ B ∪ C)ᶜ ((g Y).1 m)), (g Y).2)) ↔ _
      simp only [Prod.mk.injEq, true_and]
      constructor
      · rintro ⟨hO, ht⟩
        exact ⟨fun m => agreeOff_iff_compl.2 (congrFun hO m), ht⟩
      · rintro ⟨hA, ht⟩
        exact ⟨funext fun m => agreeOff_iff_compl.1 (hA m), ht⟩)
  rw [eAB, eBC, eABC]
  have h2r' : 2 * r ^ 2 ≤ Fintype.card (↥B → Fin q) := by rw [hcard]; exact h2r
  have key := Rqc.Weingarten.twBC_comp_twAB_cpLe_lower_exp_spec h h2r'
  have key2 := (Rqc.Weingarten.twBC_comp_twAB_cpLe_two_sided_spec h h2r').1
  have e2 : 1 - Rqc.Weingarten.glueDelta r (Fintype.card (↥B → Fin q)) =
      2 - Real.exp (4 * (r : ℝ) ^ 2 / (q : ℝ) ^ B.card) := by
    rw [Rqc.Weingarten.glueDelta, hcard, Nat.cast_pow]
    ring
  rw [e2] at key2
  rw [hcard, Nat.cast_pow] at key
  exact ⟨key, key2⟩

end Copies

section Sectors

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- **Lower half of the gluing sandwich, ordinary sectors.** For pairwise disjoint regions `A, B, C`, `p = 0 ∨ p' = 0`
and `2 (p + p')² ≤ q^{|B|}`:
`exp (-3 (p + p')² / q^{|B|}) · E_{A ∪ B ∪ C} ≤_CP E_{B ∪ C} ∘ E_{A ∪ B}`, and also with the constant
`1 - δ = 2 - exp (4 (p + p')² / q^{|B|})`, `δ` the error of the upper half `regionCE_glue_cpLe`. -/
theorem regionCE_glue_cpLe_lower_both (hq : 1 ≤ q) (p p' : ℕ) (hs : p = 0 ∨ p' = 0)
    (A B C : Finset (Fin n)) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (h2r : 2 * (p + p') ^ 2 ≤ q ^ B.card) :
    Rqc.CPLe (((Real.exp (-(3 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ B.card)) : ℝ) : ℂ) •
        regionCE (q := q) p p' α (A ∪ B ∪ C))
      (regionCE p p' α (B ∪ C) ∘ₗ regionCE p p' α (A ∪ B)) ∧
    Rqc.CPLe (((2 - Real.exp (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ B.card) : ℝ) : ℂ) •
        regionCE (q := q) p p' α (A ∪ B ∪ C))
      (regionCE p p' α (B ∪ C) ∘ₗ regionCE p p' α (A ∪ B)) := by
  rcases hs with rfl | rfl
  · simp only [zero_add] at h2r ⊢
    exact cpLe_glue_of_copyRange_lower hq (glueGP' α p') A B C hAB hAC hBC _ _ _ (glueCopyRange_zero_left p' _)
      (glueCopyRange_zero_left p' _) (glueCopyRange_zero_left p' _) h2r
  · simp only [add_zero] at h2r ⊢
    exact cpLe_glue_of_copyRange_lower hq (glueGP α p) A B C hAB hAC hBC _ _ _ (glueCopyRange_zero_right p _)
      (glueCopyRange_zero_right p _) (glueCopyRange_zero_right p _) h2r

/-- **`regionCE_glue_cpLe_lower`**: same hypotheses as `regionCE_glue_cpLe`; the lower constant is
`c_low = exp (-3 (p + p')² / q^{|B|})`. -/
theorem regionCE_glue_cpLe_lower (hq : 1 ≤ q) (p p' : ℕ) (hs : p = 0 ∨ p' = 0)
    (A B C : Finset (Fin n)) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (h2r : 2 * (p + p') ^ 2 ≤ q ^ B.card) :
    Rqc.CPLe (((Real.exp (-(3 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ B.card)) : ℝ) : ℂ) •
        regionCE (q := q) p p' α (A ∪ B ∪ C))
      (regionCE p p' α (B ∪ C) ∘ₗ regionCE p p' α (A ∪ B)) :=
  (regionCE_glue_cpLe_lower_both α hq p p' hs A B C hAB hAC hBC h2r).1

/-- **Two-sided gluing sandwich, ordinary sectors.** With `δ = exp (4 (p + p')² / q^{|B|}) - 1` and the hypotheses of
`regionCE_glue_cpLe`: `(1 - δ) E_{A ∪ B ∪ C} ≤_CP E_{B ∪ C} ∘ E_{A ∪ B} ≤_CP (1 + δ) E_{A ∪ B ∪ C}`. -/
theorem regionCE_glue_cpLe_two_sided (hq : 1 ≤ q) (p p' : ℕ) (hs : p = 0 ∨ p' = 0)
    (A B C : Finset (Fin n)) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (h2r : 2 * (p + p') ^ 2 ≤ q ^ B.card) :
    Rqc.CPLe (((1 - (Real.exp (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ B.card) - 1) : ℝ) : ℂ) •
        regionCE (q := q) p p' α (A ∪ B ∪ C))
      (regionCE p p' α (B ∪ C) ∘ₗ regionCE p p' α (A ∪ B)) ∧
    Rqc.CPLe (regionCE p p' α (B ∪ C) ∘ₗ regionCE p p' α (A ∪ B))
      (((1 + (Real.exp (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ B.card) - 1) : ℝ) : ℂ) •
        regionCE (q := q) p p' α (A ∪ B ∪ C)) := by
  refine ⟨?_, ?_⟩
  · have h := (regionCE_glue_cpLe_lower_both α hq p p' hs A B C hAB hAC hBC h2r).2
    rwa [show (1 : ℝ) - (Real.exp (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ B.card) - 1) =
      2 - Real.exp (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ B.card) by ring]
  · rw [add_sub_cancel]
    exact regionCE_glue_cpLe hq p p' hs α A B C hAB hAC hBC h2r

end Sectors

end StrongKDesign

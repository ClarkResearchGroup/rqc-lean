import Designs.KCopies.Averages.DisjointGates
import Designs.KCopies.Step2GatesToRegion.RegionNorms
import Designs.Strong.Relative.Matchings.BlockNorms

/-!
# The Haar twirls over sets of sites satisfy the rules and the block bounds

The twirl `regionCE p p' α S` over a Haar unitary on the sites of `S`, seen as an operator on the matrices with their
Hilbert–Schmidt inner product (`regionOp`), satisfies `RegionProj` for `q ≥ 2`. The block bounds `BlockBounds` hold with
the constant `1 / (q² + 1)`, in every sector `(p, p')` and with every reference system.

## Main results

* **`regionProj_regionOp`**: the rules;
* **`blockBounds_regionOp`**: the block bounds for `q ≥ 3`, from the three-site bound of the library `PathGap`;
* **`blockBounds_regionOp_qubit`**: the block bounds for `q = 2`, from the four-qubit bound at order `p + p'`.
-/

open Finset

noncomputable section

namespace StrongKDesign

open Rqc

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The twirl over the sites of `S` as an operator on the space of matrices with the Hilbert–Schmidt inner product. -/
def regionOp (S : Finset (Fin n)) : EuclideanSpace ℂ ((PReg n q p p' × α) × (PReg n q p p' × α)) →ₗ[ℂ]
    EuclideanSpace ℂ ((PReg n q p p' × α) × (PReg n q p p' × α)) := hsOp (regionCE p p' α S)

theorem regionOp_vecE (S : Finset (Fin n)) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    regionOp p p' α S (vecE X) = vecE (regionCE p p' α S X) := hsOp_vecE _ _

/-- **The rules of the twirls over sets of sites.** -/
theorem regionProj_regionOp (hq : 2 ≤ q) : RegionProj (regionOp (n := n) (q := q) p p' α) where
  proj S := (isHSProjection_groupTwirl _ _ : IsHSProjection (regionCE p p' α S)).isSymmetricProjection_hsOp
  fix {S T} h x := by
    obtain ⟨X, rfl⟩ := vecE.surjective x
    simp only [regionOp_vecE, regionCE_regionCE_of_subset p p' α (by omega : 1 ≤ q) h]
  comm {S T} h x := by
    obtain ⟨X, rfl⟩ := vecE.surjective x
    simp only [regionOp_vecE]
    exact congrArg vecE (LinearMap.congr_fun (regionCE_comm_of_disjoint p p' α h) X)
  union {S T} h x hS hT := by
    obtain ⟨X, rfl⟩ := vecE.surjective x
    simp only [regionOp_vecE, EmbeddingLike.apply_eq_iff_eq] at hS hT ⊢
    exact regionCE_union_fixed p p' α hq h hS hT

/-- A bound for matrices as a bound for operators on the Hilbert–Schmidt space. -/
theorem prodSqLe_regionOp {S T R : Finset (Fin n)} {c : ℝ}
    (h : ∀ X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      hsRe (regionCE p p' α S (regionCE p p' α T X) - regionCE p p' α R X)
        (regionCE p p' α S (regionCE p p' α T X) - regionCE p p' α R X) ≤ c * hsRe X X) :
    ProdSqLe (regionOp (q := q) p p' α S) (regionOp p p' α T) (regionOp p p' α R) c := fun x => by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [regionOp_vecE, regionOp_vecE, regionOp_vecE, ← map_sub, norm_sq_vecE, norm_sq_vecE]
  exact h X

/-- A bound for all triples of distinct sites gives the block bound for `(1, 1, 1)`. -/
theorem blockSq_one_one_one {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [DecidableEq ι]
    {P : Finset ι → V →ₗ[ℂ] V} {c : ℝ}
    (h : ∀ a b d : ι, a ≠ b → a ≠ d → b ≠ d → ProdSqLe (P {a, b}) (P {b, d}) (P {a, b, d}) c) : BlockSq P 1 1 1 c := by
  intro A B C hAB hAC hBC hA hB hC
  obtain ⟨a, rfl⟩ := card_eq_one.1 hA
  obtain ⟨b, rfl⟩ := card_eq_one.1 hB
  obtain ⟨d, rfl⟩ := card_eq_one.1 hC
  rw [disjoint_singleton] at hAB hAC hBC
  rw [union_assoc]
  exact h a b d hAB hAC hBC

theorem cornerSq_one {a : ℝ} (ha : 1 < a) : cornerSq a 1 = a / (a + 1) ^ 2 := by
  have h1 : a - 1 ≠ 0 := (sub_pos.2 ha).ne'
  have h2 : a + 1 ≠ 0 := (by linarith only [ha] : 0 < a + 1).ne'
  have e : a ^ 2 - 1 = (a - 1) * (a + 1) := by ring
  unfold cornerSq
  rw [show (1 : ℕ) + 1 = 2 from rfl, e, pow_one]
  field_simp

theorem middleSq_one {a : ℝ} (ha : 1 < a) : middleSq a 1 = a / (a + 1) ^ 2 := by
  have h1 : a - 1 ≠ 0 := (sub_pos.2 ha).ne'
  have h2 : a + 1 ≠ 0 := (by linarith only [ha] : 0 < a + 1).ne'
  have e : a ^ 2 - 1 = (a - 1) * (a + 1) := by ring
  unfold middleSq
  rw [show (1 : ℕ) + 1 = 2 from rfl, e, pow_one]
  field_simp

/-- **The block bounds for `q ≥ 3`.** -/
theorem blockBounds_regionOp (hq : 3 ≤ q) :
    BlockBounds (regionOp (n := n) (q := q) p p' α) (1 / ((q : ℝ) ^ 2 + 1)) 1 := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have ha : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq3]
  have h2 : 0 < (q : ℝ) ^ 2 + 1 := by linarith only [ha]
  have key : BlockSq (regionOp (n := n) (q := q) p p' α) 1 1 1 (PathGap.overlap q ^ 2) :=
    blockSq_one_one_one fun a b d hab had hbd => prodSqLe_regionOp p p' α
      (hsN_regionCE_three_le p p' α hq hab had hbd)
  have eo : PathGap.overlap q ^ 2 = (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) ^ 2 := div_pow _ _ _
  have ec : cornerSq ((q : ℝ) ^ 2) 1 = PathGap.overlap q ^ 2 := by rw [eo, cornerSq_one (by linarith only [ha])]
  have em : middleSq ((q : ℝ) ^ 2) 1 = PathGap.overlap q ^ 2 := by rw [eo, middleSq_one (by linarith only [ha])]
  refine blockBounds_of_start (regionProj_regionOp p p' α (by omega)) ha le_rfl (fun l h1l hl => ?_) (ec ▸ key) (em ▸ key)
  obtain rfl : l = 1 := le_antisymm hl h1l
  refine (ec ▸ key : BlockSq _ 1 1 1 (cornerSq ((q : ℝ) ^ 2) 1)).mono ((cornerSq_le (by linarith only [ha]) le_rfl).trans ?_)
  rw [div_le_iff₀ h2]
  linarith only [ha]

/-- **The block bounds for qubits.** -/
theorem blockBounds_regionOp_qubit :
    BlockBounds (regionOp (n := n) (q := 2) p p' α) (1 / (((2 : ℕ) : ℝ) ^ 2 + 1)) 2 := by
  have hP := regionProj_regionOp (n := n) (q := 2) p p' α le_rfl
  have key : BlockSq (regionOp (n := n) (q := 2) p p' α) 1 1 2 (4 / 21) := by
    intro A B C hAB hAC hBC hA hB hC
    obtain ⟨a, rfl⟩ := card_eq_one.1 hA
    obtain ⟨b, rfl⟩ := card_eq_one.1 hB
    obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.1 hC
    simp only [disjoint_singleton_left, mem_singleton, mem_insert, not_or] at hAB hAC hBC
    rw [union_assoc]
    exact prodSqLe_regionOp p p' α (hsN_regionCE_four_le_qubit p p' α hAB hAC.1 hAC.2 hBC.1 hBC.2 hcd)
  have key1 : BlockSq (regionOp (n := n) (q := 2) p p' α) 1 1 1 ((1 / 2) ^ 2) :=
    blockSq_one_one_one fun a b d hab had hbd => prodSqLe_regionOp p p' α
      (hsN_regionCE_three_le_qubit p p' α hab had hbd)
  have key2 : BlockSq (regionOp (n := n) (q := 2) p p' α) 1 2 1 (4 / 21 * (4 / 21)) :=
    BlockSq.middle_of_large (x := 1) (b := 1) (j := 1) (l := 1) hP (by norm_num) (by norm_num) key key
  refine blockBounds_of_start hP (by norm_num) one_le_two (fun l h1l hl => ?_)
    (key.mono (by norm_num [cornerSq])) (key2.mono (by norm_num [middleSq]))
  interval_cases l
  · exact key1
  · exact key.mono (by norm_num)

end StrongKDesign

end

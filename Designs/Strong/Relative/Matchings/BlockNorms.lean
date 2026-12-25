import RqcLean.Matrix.Projections.ThreeProjections

/-!
# Projections indexed by sets of sites, and the norms of products of two overlapping ones

Let `P S`, for finite sets `S` of sites, be orthogonal projections on a finite-dimensional complex inner product space
that behave like the Haar twirls over the sites of `S` (`RegionProj`): `P S` fixes the range of `P T` for `S ⊆ T`, the
projections of disjoint sets commute, and a vector fixed by `P S` and `P T` is fixed by `P (S ∪ T)` if `S` and `T` have a
common site. `BlockSq P i j l c` says that `‖P (A ∪ B) P (B ∪ C) − P (A ∪ B ∪ C)‖² ≤ c` for all disjoint `A`, `B`, `C` with
`i`, `j`, `l` sites.

For the twirls on two copies, with `a = q²`, the smallest `c` is `a^j (a^i − 1) (a^l − 1) / ((a^(i+j) − 1) (a^(j+l) − 1))`. The
two parts of the three-projection lemma are equalities for these numbers. So the bounds for `(1, 1, l₀)` and `(1, l₀, 1)`
with these numbers give the bounds for all `(1, 1, l)` and `(1, l, 1)` with `l ≥ l₀`.

## Main results

* `BlockSq.outer`, `BlockSq.middle`, `BlockSq.middle_of_large`: the three-projection lemma for blocks;
* **`blockSq_of_start`**: the bounds for `(1, 1, l)` and `(1, l, 1)`, `l ≥ l₀`, from the ones for `l₀`;
* **`blockBounds_of_start`**: in the form used for random matchings, `BlockBounds P (1 / (a + 1)) l₀`: at most `1 / (a + 1)` for
  `(1, 1, l)`, and at most `(2 / 2^l)²` for `(1, l, 1)` and `(2, l, 2)`.
-/

open Finset

noncomputable section

namespace StrongKDesign

open Rqc

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [DecidableEq ι]

/-- Orthogonal projections indexed by finite sets of sites, with the rules of the Haar twirls over these sites. -/
structure RegionProj (P : Finset ι → V →ₗ[ℂ] V) : Prop where
  /-- each `P S` is an orthogonal projection -/
  proj : ∀ S, (P S).IsSymmetricProjection
  /-- the projection of a smaller set fixes the range of the one of a larger set -/
  fix : ∀ {S T}, S ⊆ T → ∀ x, P S (P T x) = P T x
  /-- the projections of disjoint sets commute -/
  comm : ∀ {S T}, Disjoint S T → ∀ x, P S (P T x) = P T (P S x)
  /-- a common fixed vector of two overlapping sets is fixed by the projection of the union -/
  union : ∀ {S T}, (S ∩ T).Nonempty → ∀ x, P S x = x → P T x = x → P (S ∪ T) x = x

/-- `‖P (A ∪ B) P (B ∪ C) − P (A ∪ B ∪ C)‖² ≤ c` for all disjoint `A`, `B`, `C` with `i`, `j`, `l` sites. -/
def BlockSq (P : Finset ι → V →ₗ[ℂ] V) (i j l : ℕ) (c : ℝ) : Prop :=
  ∀ A B C : Finset ι, Disjoint A B → Disjoint A C → Disjoint B C → #A = i → #B = j → #C = l →
    ProdSqLe (P (A ∪ B)) (P (B ∪ C)) (P (A ∪ B ∪ C)) c

namespace RegionProj

variable {P : Finset ι → V →ₗ[ℂ] V} (h : RegionProj P)
include h

/-- The projection of a larger set absorbs the one of a smaller set. -/
theorem absorb {S T : Finset ι} (hST : S ⊆ T) (x : V) : P T (P S x) = P T x :=
  symProj_comp_eq_of_fixed (h.proj S) (h.proj T) (fun z hz => by rw [← hz, h.fix hST]) x

theorem norm_le (S : Finset ι) (x : V) : ‖P S x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (by linarith only [symProj_norm_sq_sub (h.proj S) x, sq_nonneg ‖x - P S x‖]) (norm_nonneg _)

variable [FiniteDimensional ℂ V] {X S J C : Finset ι} {A B : ℝ}

theorem outer_sets (hXJ : Disjoint X J) (hXC : Disjoint X C) (hSJ : Disjoint S J)
    (hSC : Disjoint S C) (hJ : J.Nonempty) (hA0 : 0 ≤ A) (hA1 : A < 1) (hB0 : 0 ≤ B) (hB1 : B < 1)
    (hA : ProdSqLe (P (X ∪ S)) (P (S ∪ J)) (P (X ∪ S ∪ J)) A) (hB : ProdSqLe (P (S ∪ J)) (P (J ∪ C)) (P (S ∪ J ∪ C)) B) :
    ProdSqLe (P (X ∪ S ∪ J)) (P (J ∪ C)) (P (X ∪ S ∪ J ∪ C)) (B / (1 - A)) := by
  refine ProdSqLe.outer (p := P (X ∪ S)) (e := P (S ∪ J)) (Y := P (S ∪ J ∪ C)) (h.proj _) (h.proj _) (h.proj _) (h.proj _)
    (h.proj _) (h.comm ?_) (h.fix ?_) (h.fix ?_) (h.fix ?_) (h.fix ?_) (h.fix ?_) (h.fix ?_) (fun x hG hY => ?_) hA
    (hB.symm hB0 (h.proj _) (h.proj _) (h.proj _)) hA0 hA1 hB0 hB1
  · simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨hXJ, hSJ⟩, hXC, hSC⟩
  case refine_8 =>
    have e : X ∪ S ∪ J ∪ C = (X ∪ S ∪ J) ∪ (S ∪ J ∪ C) := by ext; simp only [mem_union]; tauto
    rw [e]
    refine h.union (hJ.mono fun s hs => ?_) x hG hY
    simp only [mem_inter, mem_union]
    tauto
  all_goals
    intro s
    simp only [mem_union]
    tauto

theorem middle_sets (hXJ : Disjoint X J) (hXC : Disjoint X C) (hSJ : Disjoint S J)
    (hSC : Disjoint S C) (hJ : J.Nonempty) (hA0 : 0 ≤ A) (hA1 : A < 1) (hB0 : 0 ≤ B) (hB1 : B < 1)
    (hA : ProdSqLe (P (X ∪ S)) (P (S ∪ J)) (P (X ∪ S ∪ J)) A) (hB : ProdSqLe (P (S ∪ J)) (P (J ∪ C)) (P (S ∪ J ∪ C)) B) :
    ProdSqLe (P (X ∪ S ∪ J)) (P (S ∪ J ∪ C)) (P (X ∪ S ∪ J ∪ C)) (A * B / ((1 - A) * (1 - B))) := by
  refine ProdSqLe.middle (p := P (X ∪ S)) (e := P (S ∪ J)) (f := P (J ∪ C)) (h.proj _) (h.proj _) (h.proj _) (h.proj _)
    (h.proj _) (h.comm ?_) (h.fix ?_) (h.fix ?_) (h.fix ?_) (h.fix ?_) (h.fix ?_) (h.fix ?_) (fun x hG hY => ?_) hA
    (hB.symm hB0 (h.proj _) (h.proj _) (h.proj _)) hA0 hA1 hB0 hB1
  · simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨hXJ, hSJ⟩, hXC, hSC⟩
  case refine_8 =>
    have e : X ∪ S ∪ J ∪ C = (X ∪ S ∪ J) ∪ (S ∪ J ∪ C) := by ext; simp only [mem_union]; tauto
    rw [e]
    refine h.union (hJ.mono fun s hs => ?_) x hG hY
    simp only [mem_inter, mem_union]
    tauto
  all_goals
    intro s
    simp only [mem_union]
    tauto

end RegionProj

/-! ## The three-projection lemma for blocks -/

namespace BlockSq

variable {P : Finset ι → V →ₗ[ℂ] V} {i j l x b : ℕ} {A B c : ℝ}

theorem mono (hP : BlockSq P i j l A) (hAB : A ≤ B) : BlockSq P i j l B :=
  fun X S J h1 h2 h3 h4 h5 h6 => (hP X S J h1 h2 h3 h4 h5 h6).mono hAB

/-- The norm does not change if the two outer blocks are exchanged. -/
theorem symm (h : RegionProj P) (hc : 0 ≤ c) (hP : BlockSq P i j l c) : BlockSq P l j i c := by
  intro A B C hAB hAC hBC hA hB hC
  have h1 := (hP C B A hBC.symm hAC.symm hAB.symm hC hB hA).symm hc (h.proj _) (h.proj _) (h.proj _)
  have e : C ∪ B ∪ A = A ∪ B ∪ C := by ext; simp only [mem_union]; tauto
  rwa [e, union_comm B A, union_comm C B] at h1

/-- A set with `x + b` elements is the disjoint union of one with `x` and one with `b` elements. -/
theorem exists_split {S : Finset ι} (hS : #S = x + b) : ∃ X Y, Disjoint X Y ∧ X ∪ Y = S ∧ #X = x ∧ #Y = b := by
  obtain ⟨X, hXS, hX⟩ := exists_subset_card_eq (show x ≤ #S by omega)
  refine ⟨X, S \ X, disjoint_sdiff, union_sdiff_of_subset hXS, hX, ?_⟩
  rw [card_sdiff_of_subset hXS]
  omega

variable [FiniteDimensional ℂ V]

/-- `N(x + b | j | l)² ≤ N(b | j | l)² / (1 − N(x | b | j)²)`. -/
theorem outer (h : RegionProj P) (hj : 1 ≤ j) (hA0 : 0 ≤ A) (hA1 : A < 1) (hB0 : 0 ≤ B) (hB1 : B < 1)
    (hA : BlockSq P x b j A) (hB : BlockSq P b j l B) : BlockSq P (x + b) j l (B / (1 - A)) := by
  intro XS J C h1 h2 h3 h4 h5 h6
  obtain ⟨X, S, hXS, rfl, hX, hS⟩ := exists_split h4
  rw [disjoint_union_left] at h1 h2
  exact h.outer_sets h1.1 h2.1 h1.2 h2.2 (card_pos.1 (by omega)) hA0 hA1 hB0 hB1 (hA X S J hXS h1.1 h1.2 hX hS h5)
    (hB S J C h1.2 h2.2 h3 hS h5 h6)

/-- `N(x | b + j | l)² ≤ α β / ((1 − α) (1 − β))` with `α = N(x | b | j)²` and `β = N(b | j | l)²`. -/
theorem middle (h : RegionProj P) (hj : 1 ≤ j) (hA0 : 0 ≤ A) (hA1 : A < 1) (hB0 : 0 ≤ B) (hB1 : B < 1)
    (hA : BlockSq P x b j A) (hB : BlockSq P b j l B) : BlockSq P x (b + j) l (A * B / ((1 - A) * (1 - B))) := by
  intro X SJ C h1 h2 h3 h4 h5 h6
  obtain ⟨S, J, hSJ, rfl, hS, hJ⟩ := exists_split h5
  rw [disjoint_union_right] at h1
  rw [disjoint_union_left] at h3
  rw [← union_assoc]
  exact h.middle_sets h1.2 h2 hSJ h3.1 (card_pos.1 (by omega)) hA0 hA1 hB0 hB1 (hA X S J h1.1 h1.2 hSJ h4 hS hJ)
    (hB S J C hSJ h3.1 h3.2 hS hJ h6)

omit [FiniteDimensional ℂ V] in
/-- `N(x | b + j | l)² ≤ N(x | b | j + l)² N(l | j | b + x)²`. -/
theorem middle_of_large (h : RegionProj P) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : BlockSq P x b (j + l) A)
    (hB : BlockSq P l j (b + x) B) : BlockSq P x (b + j) l (A * B) := by
  intro X SJ C h1 h2 h3 h4 h5 h6
  obtain ⟨S, J, hSJ, rfl, hS, hJ⟩ := exists_split h5
  rw [disjoint_union_right] at h1
  rw [disjoint_union_left] at h3
  have k1 := hA X S (J ∪ C) h1.1 (disjoint_union_right.2 ⟨h1.2, h2⟩) (disjoint_union_right.2 ⟨hSJ, h3.1⟩) h4 hS
    (by rw [card_union_of_disjoint h3.2, hJ, h6])
  have k2 := hB C J (S ∪ X) h3.2.symm (disjoint_union_right.2 ⟨h3.1.symm, h2.symm⟩)
    (disjoint_union_right.2 ⟨hSJ.symm, h1.2.symm⟩) h6 hJ (by rw [card_union_of_disjoint h1.1.symm, hS, h4])
  have e1 : S ∪ (J ∪ C) = S ∪ J ∪ C := (union_assoc _ _ _).symm
  have e2 : X ∪ S ∪ (J ∪ C) = X ∪ (S ∪ J) ∪ C := by simp only [union_assoc]
  have e3 : J ∪ (S ∪ X) = X ∪ (S ∪ J) := by ext; simp only [mem_union]; tauto
  have e4 : C ∪ J ∪ (S ∪ X) = X ∪ (S ∪ J) ∪ C := by ext; simp only [mem_union]; tauto
  rw [e1, e2] at k1
  rw [e3, e4] at k2
  refine ProdSqLe.middle_of_large (p := P (X ∪ S)) (f := P (C ∪ J)) (h.proj _) (h.proj _) (h.proj _) (h.proj _)
    (h.proj _) (h.comm ?_) (h.fix ?_) (h.fix ?_) (h.fix ?_) (h.fix ?_) k1 k2 hA0 hB0
  · simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨h2, h3.1⟩, h1.2, hSJ⟩
  all_goals
    intro s
    simp only [mem_union]
    tauto

end BlockSq

/-! ## The values for two copies -/

/-- The value of `N(1 | 1 | l)²` for two copies, with `a = q²`. -/
def cornerSq (a : ℝ) (l : ℕ) : ℝ := a * (a - 1) * (a ^ l - 1) / ((a ^ 2 - 1) * (a ^ (l + 1) - 1))

/-- The value of `N(1 | l | 1)²` for two copies, with `a = q²`. -/
def middleSq (a : ℝ) (l : ℕ) : ℝ := a ^ l * (a - 1) ^ 2 / (a ^ (l + 1) - 1) ^ 2

section Values

variable {a : ℝ} (ha : 1 < a) {l : ℕ} (hl : 1 ≤ l)
include ha

theorem cornerSq_nonneg (l : ℕ) : 0 ≤ cornerSq a l := by
  have h1 := one_le_pow₀ ha.le (n := l)
  have h2 := one_le_pow₀ ha.le (n := l + 1)
  have h3 := one_le_pow₀ ha.le (n := 2)
  unfold cornerSq
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith only [ha]) (by linarith only [ha])) (by linarith only [h1]))
    (mul_nonneg (by linarith only [h3]) (by linarith only [h2]))

theorem middleSq_nonneg (l : ℕ) : 0 ≤ middleSq a l :=
  div_nonneg (mul_nonneg (pow_nonneg (by linarith only [ha]) _) (sq_nonneg _)) (sq_nonneg _)

include hl

theorem one_sub_cornerSq : 1 - cornerSq a l = (a - 1) * (a ^ 2 * a ^ l - 1) / ((a ^ 2 - 1) * (a * a ^ l - 1)) := by
  have h1 : 1 < a ^ l := one_lt_pow₀ ha (by omega)
  have h2 : a ^ 2 - 1 ≠ 0 := (sub_pos.2 (one_lt_pow₀ ha two_ne_zero)).ne'
  unfold cornerSq
  rw [pow_succ' a l]
  generalize a ^ l = y at h1 ⊢
  have h3 : a * y - 1 ≠ 0 := (sub_pos.2 (one_lt_mul_of_lt_of_le ha h1.le)).ne'
  field_simp
  ring

theorem one_sub_middleSq : 1 - middleSq a l = (a ^ l - 1) * (a ^ 2 * a ^ l - 1) / (a * a ^ l - 1) ^ 2 := by
  have h1 : 1 < a ^ l := one_lt_pow₀ ha (by omega)
  unfold middleSq
  rw [pow_succ' a l]
  generalize a ^ l = y at h1 ⊢
  have h3 : a * y - 1 ≠ 0 := (sub_pos.2 (one_lt_mul_of_lt_of_le ha h1.le)).ne'
  rw [eq_div_iff (pow_ne_zero 2 h3), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h3)]
  ring

theorem values_pos : 0 < a - 1 ∧ 0 < a ^ 2 - 1 ∧ 0 < a ^ l - 1 ∧ 0 < a * a ^ l - 1 ∧ 0 < a ^ 2 * a ^ l - 1 := by
  have h1 : 1 < a ^ l := one_lt_pow₀ ha (by omega)
  have h2 : 1 < a ^ 2 := one_lt_pow₀ ha two_ne_zero
  exact ⟨sub_pos.2 ha, sub_pos.2 h2, sub_pos.2 h1, sub_pos.2 (one_lt_mul_of_lt_of_le ha h1.le),
    sub_pos.2 (one_lt_mul_of_lt_of_le h2 h1.le)⟩

theorem cornerSq_lt_one : cornerSq a l < 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := values_pos ha hl
  rw [← sub_pos, one_sub_cornerSq ha hl]
  positivity

theorem middleSq_lt_one : middleSq a l < 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := values_pos ha hl
  rw [← sub_pos, one_sub_middleSq ha hl]
  positivity

/-- The bound of `BlockSq.outer` is an equality for two copies. -/
theorem cornerSq_succ : cornerSq a l / (1 - middleSq a l) = cornerSq a (l + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := values_pos ha hl
  rw [one_sub_middleSq ha hl]
  unfold cornerSq
  have e1 : a ^ (l + 1) = a * a ^ l := pow_succ' a l
  have e2 : a ^ (l + 1 + 1) = a ^ 2 * a ^ l := by ring
  rw [e1, e2]
  generalize a ^ l = y at *
  field_simp

/-- The bound of `BlockSq.middle` is an equality for two copies. -/
theorem middleSq_succ :
    cornerSq a l * middleSq a l / ((1 - cornerSq a l) * (1 - middleSq a l)) = middleSq a (l + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := values_pos ha hl
  rw [one_sub_middleSq ha hl, one_sub_cornerSq ha hl]
  unfold cornerSq middleSq
  have e1 : a ^ (l + 1) = a * a ^ l := pow_succ' a l
  have e2 : a ^ (l + 1 + 1) = a ^ 2 * a ^ l := by ring
  rw [e1, e2]
  generalize a ^ l = y at *
  field_simp

theorem cornerSq_le : cornerSq a l ≤ 1 / (a + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := values_pos ha hl
  unfold cornerSq
  rw [pow_succ' a l, div_le_div_iff₀ (mul_pos h2 h4) (by linarith only [ha])]
  nlinarith only [mul_nonneg h2.le h1.le]

omit hl in
theorem middleSq_le : middleSq a l ≤ 1 / a ^ l := by
  have h1 : 1 ≤ a ^ l := one_le_pow₀ ha.le
  have h2 : 0 < a ^ l * (a - 1) := mul_pos (by linarith only [h1]) (sub_pos.2 ha)
  have h3 : a ^ l * (a - 1) ≤ a ^ (l + 1) - 1 := by rw [pow_succ]; linarith only [h1]
  unfold middleSq
  rw [div_le_div_iff₀ (pow_pos (h2.trans_le h3) 2) (by linarith only [h1])]
  calc a ^ l * (a - 1) ^ 2 * a ^ l = (a ^ l * (a - 1)) ^ 2 := by ring
    _ ≤ (a ^ (l + 1) - 1) ^ 2 := pow_le_pow_left₀ h2.le h3 2
    _ = _ := (one_mul _).symm

end Values

/-! ## All block norms from the smallest ones -/

variable {P : Finset ι → V →ₗ[ℂ] V} [FiniteDimensional ℂ V]

/-- **The norms for `(1, 1, l)` and `(1, l, 1)`**, `l ≥ l₀`, from the ones for `l₀`. -/
theorem blockSq_of_start (h : RegionProj P) {a : ℝ} (ha : 1 < a) {l₀ : ℕ} (hl₀ : 1 ≤ l₀)
    (h1 : BlockSq P 1 1 l₀ (cornerSq a l₀)) (h2 : BlockSq P 1 l₀ 1 (middleSq a l₀)) {l : ℕ} (hl : l₀ ≤ l) :
    BlockSq P 1 1 l (cornerSq a l) ∧ BlockSq P 1 l 1 (middleSq a l) := by
  induction l, hl using Nat.le_induction with
  | base => exact ⟨h1, h2⟩
  | succ l hl ih =>
    have hl1 : 1 ≤ l := hl₀.trans hl
    have c0 := cornerSq_nonneg ha l
    have c1 := cornerSq_lt_one ha hl1
    have m0 := middleSq_nonneg ha l
    have m1 := middleSq_lt_one ha hl1
    constructor
    · rw [← cornerSq_succ ha hl1, add_comm l 1]
      exact (BlockSq.outer h le_rfl m0 m1 c0 c1 ih.2 (ih.1.symm h c0)).symm h (div_nonneg c0 (sub_pos.2 m1).le)
    · rw [← middleSq_succ ha hl1, add_comm l 1]
      exact BlockSq.middle h hl1 c0 c1 m0 m1 ih.1 ih.2

/-- The bounds on the block norms that the random matchings use: `N(1 | 1 | l)² ≤ v` and
`N(1 | l | 1), N(2 | l | 2) ≤ 2 / 2^l` for `l ≥ l₀`, and `N(1 | 1 | l) ≤ 1 / 2` for all `l ≥ 1`. -/
structure BlockBounds (P : Finset ι → V →ₗ[ℂ] V) (v : ℝ) (l₀ : ℕ) : Prop where
  /-- the sharp bound for `(1, 1, l)` -/
  corner : ∀ l, l₀ ≤ l → BlockSq P 1 1 l v
  /-- the crude bound for `(1, 1, l)`, without a condition on `l` -/
  corner_half : ∀ l, 1 ≤ l → BlockSq P 1 1 l ((1 / 2) ^ 2)
  /-- exponential decay for `(1, l, 1)` -/
  middle_one : ∀ l, l₀ ≤ l → BlockSq P 1 l 1 ((2 / 2 ^ l) ^ 2)
  /-- exponential decay for `(2, l, 2)` -/
  middle_two : ∀ l, l₀ ≤ l → BlockSq P 2 l 2 ((2 / 2 ^ l) ^ 2)

/-- **The block norms for random matchings from the smallest ones.** -/
theorem blockBounds_of_start (h : RegionProj P) {a : ℝ} (ha : 4 ≤ a) {l₀ : ℕ} (hl₀ : 1 ≤ l₀)
    (h0 : ∀ l, 1 ≤ l → l ≤ l₀ → BlockSq P 1 1 l ((1 / 2) ^ 2))
    (h1 : BlockSq P 1 1 l₀ (cornerSq a l₀)) (h2 : BlockSq P 1 l₀ 1 (middleSq a l₀)) :
    BlockBounds P (1 / (a + 1)) l₀ := by
  have ha1 : 1 < a := by linarith only [ha]
  have hv : 1 / (a + 1) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith only [ha])
  have hC : ∀ l, l₀ ≤ l → BlockSq P 1 1 l (1 / (a + 1)) := fun l hl =>
    (blockSq_of_start h ha1 hl₀ h1 h2 hl).1.mono (cornerSq_le ha1 (hl₀.trans hl))
  have hv0 : 0 ≤ 1 / (a + 1) := by positivity
  -- `1 / a^l ≤ (1 / 2^l)²`
  have hpow : ∀ l : ℕ, 1 / a ^ l ≤ (1 / 2 ^ l) ^ 2 := fun l => by
    rw [div_pow, one_pow, ← pow_mul, mul_comm l 2, pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by linarith only [ha]) l)
  have hM : ∀ l, l₀ ≤ l → BlockSq P 1 l 1 ((1 / 2 ^ l) ^ 2) := fun l hl =>
    (blockSq_of_start h ha1 hl₀ h1 h2 hl).2.mono ((middleSq_le ha1).trans (hpow l))
  refine ⟨hC, fun l hl => ?_, fun l hl => (hM l hl).mono ?_, fun l hl => ?_⟩
  · rcases le_total l l₀ with hle | hle
    · exact h0 l hl hle
    · exact (hC l hle).mono (hv.trans (by norm_num))
  · gcongr
    norm_num
  · -- two applications of the outer bound
    have hl1 : 1 ≤ l := hl₀.trans hl
    have hs1 : (1 / 2 ^ l : ℝ) ^ 2 ≤ 1 / 4 := by
      have h2l : (2 : ℝ) ≤ 2 ^ l := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ l := pow_le_pow_right₀ one_le_two hl1
      calc (1 / 2 ^ l : ℝ) ^ 2 ≤ (1 / 2) ^ 2 := by gcongr
        _ = 1 / 4 := by norm_num
    have hs0 : 0 ≤ (1 / 2 ^ l : ℝ) ^ 2 := sq_nonneg _
    have hC' := (hC l hl).mono hv
    have k1 := BlockSq.outer h hl1 (by norm_num) (by norm_num) hs0 (hs1.trans_lt (by norm_num)) hC' (hM l hl)
    have hs2 : (0 : ℝ) ≤ (1 / 2 ^ l) ^ 2 / (1 - 1 / 5) := by positivity
    have hs3 : (1 / 2 ^ l : ℝ) ^ 2 / (1 - 1 / 5) < 1 := by
      rw [div_lt_one (by norm_num)]
      exact hs1.trans_lt (by norm_num)
    have k2 := BlockSq.outer h hl1 (by norm_num) (by norm_num) hs2 hs3 hC' (k1.symm h hs2)
    refine k2.mono ?_
    have e : (2 / 2 ^ l : ℝ) ^ 2 = 4 * (1 / 2 ^ l) ^ 2 := by ring
    rw [e, div_div, div_le_iff₀ (by norm_num)]
    linarith only [hs0]

end StrongKDesign

end

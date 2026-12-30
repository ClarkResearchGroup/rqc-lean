import Designs.Weak.Relative.HigherMoments.EveryCircuit.ReadingFactors
import Designs.Weak.Relative.HigherMoments.EveryCircuit.TransportBlocks

/-!
# Mean values of products of factors

The operators in the proof that a legal reading bounds the links (`Reading.lean`). For a partition `P` of the sites and
a list of factors `(x, y, r)`, let `form P l v` be the mean value in the state `v` of the product of the averages over
the blocks of `P` and of the powers `(L + V)^r` for the union of the blocks of `x` and `y`. The Hilbert space is
arbitrary, and the averages `av` and the Casimir operators `V` enter only through the properties in `ReadBounds`.

## Main definitions and results

* `ReadBounds av V L C c b s₀`: the properties and inequalities that are used.
* `blockAt P x`: the block of `P` with the site `x`.
* `Fits P m l`: the sites of the factors `l` are different, and all of them except the moving site `m` are blocks of
  `P`. Then all operators in `form P l` commute.
* `form_perm`, `form_le_of_factorsLe`: the order of the blocks and of the factors does not matter, and `form` increases
  with the exponents.
* **`form_step_le`**: an inequality between the operators of a few blocks and factors is an inequality for `form`, if
  the other blocks and factors do not change. All steps of a reading are proved with it.
-/

open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (shiftRpow)

variable {n : ℕ}

/-! ## The block of a site -/

/-- The block of `P` that contains the site `x`. -/
def blockAt (P : List (Finset (Fin n))) (x : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (SameBlock P x)

section Blocks

variable {P P' Q : List (Finset (Fin n))} {A : Finset (Fin n)} {x y z : Fin n}

theorem mem_blockAt : y ∈ blockAt P x ↔ SameBlock P x y := by
  classical simp [blockAt]

theorem SameBlock.symm (h : SameBlock P x y) : SameBlock P y x := by
  obtain ⟨A, hA, hx, hy⟩ := h
  exact ⟨A, hA, hy, hx⟩

theorem SameBlock.perm (h : SameBlock P x y) (hp : P.Perm P') : SameBlock P' x y := by
  obtain ⟨A, hA, hx, hy⟩ := h
  exact ⟨A, hp.mem_iff.1 hA, hx, hy⟩

theorem blockAt_eq (hP : ValidP P) (hA : A ∈ P) (hx : x ∈ A) : blockAt P x = A := by
  ext y
  rw [mem_blockAt]
  constructor
  · rintro ⟨D, hD, hxD, hyD⟩
    by_cases h : A = D
    · rwa [h]
    · exact (Finset.disjoint_left.1 (hP.disjoint_of_ne hA hD h) hx hxD).elim
  · exact fun hy => ⟨A, hA, hx, hy⟩

theorem blockAt_mem (hP : ValidP P) (x : Fin n) : blockAt P x ∈ P := by
  obtain ⟨A, hA, hx⟩ := hP.2 x
  rwa [blockAt_eq hP hA hx]

theorem mem_blockAt_self (hP : ValidP P) (x : Fin n) : x ∈ blockAt P x := by
  obtain ⟨A, hA, hx⟩ := hP.2 x
  exact mem_blockAt.2 ⟨A, hA, hx, hx⟩

theorem blockAt_perm (h : P.Perm P') (x : Fin n) : blockAt P x = blockAt P' x := by
  ext y
  rw [mem_blockAt, mem_blockAt]
  exact ⟨fun h' => h'.perm h, fun h' => h'.perm h.symm⟩

theorem SameBlock.blockAt_eq (hP : ValidP P) (h : SameBlock P x y) : blockAt P x = blockAt P y := by
  obtain ⟨A, hA, hx, hy⟩ := h
  rw [StrongKDesign.blockAt_eq hP hA hx, StrongKDesign.blockAt_eq hP hA hy]

/-- Different blocks can be put in front. -/
theorem exists_perm_append_of_subset (hQ : Q.Nodup) (h : Q ⊆ P) : ∃ R, P.Perm (Q ++ R) := by
  obtain ⟨Q', h1, h2⟩ := List.subperm_of_subset hQ h
  obtain ⟨R, hR⟩ := h2.exists_perm_append
  exact ⟨R, hR.trans (h1.append_right R)⟩

/-- One site is split off from its block. -/
theorem ValidP.erase_site {R : List (Finset (Fin n))} (h : ValidP (A :: R)) (hx : x ∈ A) :
    ValidP (A.erase x :: {x} :: R) := by
  obtain ⟨hd, hc⟩ := h
  obtain ⟨hA, hR⟩ := List.pairwise_cons.1 hd
  have s₁ : ({x} : Finset (Fin n)) ⊆ A := Finset.singleton_subset_iff.2 hx
  constructor
  · refine List.pairwise_cons.2 ⟨fun S hS => ?_, List.pairwise_cons.2 ⟨fun S hS => (hA S hS).mono_left s₁, hR⟩⟩
    rcases List.mem_cons.1 hS with rfl | hS
    · exact Finset.disjoint_singleton_right.2 (Finset.notMem_erase _ _)
    · exact (hA S hS).mono_left (Finset.erase_subset _ _)
  · intro y
    obtain ⟨S, hS, hy⟩ := hc y
    rcases List.mem_cons.1 hS with rfl | hS
    · by_cases hyx : y = x
      · exact ⟨{x}, by simp, by simp [hyx]⟩
      · exact ⟨S.erase x, by simp, Finset.mem_erase.2 ⟨hyx, hy⟩⟩
    · exact ⟨S, by simp [hS], hy⟩

/-- Two sites stay in one block when a third one is split off. -/
theorem SameBlock.erase_site {R : List (Finset (Fin n))} (h : SameBlock (A :: R) y z) (hy : y ≠ x) (hz : z ≠ x) :
    SameBlock (A.erase x :: {x} :: R) y z := by
  obtain ⟨S, hS, h1, h2⟩ := h
  rcases List.mem_cons.1 hS with rfl | hS
  · exact ⟨S.erase x, by simp, Finset.mem_erase.2 ⟨hy, h1⟩, Finset.mem_erase.2 ⟨hz, h2⟩⟩
  · exact ⟨S, by simp [hS], h1, h2⟩

end Blocks

/-! ## Partitions that fit to the factors -/

/-- The sites of the factors `l` are different, and all of them except the moving site `m` are blocks of the partition
`P`. -/
structure Fits (P : List (Finset (Fin n))) (m : Option (Fin n)) (l : List (Factor n)) : Prop where
  valid : ValidP P
  nodup : (factorSites l).Nodup
  rest : ∀ x ∈ factorSites l, m ≠ some x → {x} ∈ P

/-- The union of the blocks of the two sites of a factor. -/
def pairSet (P : List (Finset (Fin n))) (f : Factor n) : Finset (Fin n) := blockAt P f.1 ∪ blockAt P f.2.1

namespace Fits

variable {P P' : List (Finset (Fin n))} {m : Option (Fin n)} {l l' : List (Factor n)} {f g : Factor n} {x y : Fin n}

theorem perm (h : Fits P m l) (hp : P.Perm P') : Fits P' m l :=
  ⟨h.valid.perm hp, h.nodup, fun x hx hm => hp.mem_iff.1 (h.rest x hx hm)⟩

theorem of_le (h : Fits P m l) (hl : FactorsLe l l') : Fits P m l' :=
  ⟨h.valid, hl.sites_perm.nodup_iff.1 h.nodup, fun x hx hm => h.rest x (hl.sites_perm.mem_iff.2 hx) hm⟩

theorem of_ge (h : Fits P m l') (hl : FactorsLe l l') : Fits P m l :=
  ⟨h.valid, hl.sites_perm.nodup_iff.2 h.nodup, fun x hx hm => h.rest x (hl.sites_perm.mem_iff.1 hx) hm⟩

theorem tail (h : Fits P m (f :: l)) : Fits P m l := by
  have h1 := h.nodup
  rw [factorSites_cons] at h1
  exact ⟨h.valid, (List.nodup_cons.1 (List.nodup_cons.1 h1).2).2, fun x hx hm => h.rest x (by
    rw [factorSites_cons]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hm⟩

/-- The block of a site at rest. -/
theorem blockAt_rest (h : Fits P m l) (hx : x ∈ factorSites l) (hm : m ≠ some x) : blockAt P x = {x} :=
  blockAt_eq h.valid (h.rest x hx hm) (Finset.mem_singleton_self x)

/-- Different sites are in different blocks. -/
theorem not_sameBlock (h : Fits P m l) (hx : x ∈ factorSites l) (hy : y ∈ factorSites l) (hxy : x ≠ y) :
    ¬ SameBlock P x y := by
  intro hs
  by_cases hm : m = some x
  · have h1 : m ≠ some y := fun h' => hxy (Option.some.inj (hm.symm.trans h'))
    have h2 := mem_blockAt.2 hs.symm
    rw [h.blockAt_rest hy h1, Finset.mem_singleton] at h2
    exact hxy h2
  · have h2 := mem_blockAt.2 hs
    rw [h.blockAt_rest hx hm, Finset.mem_singleton] at h2
    exact hxy h2.symm

theorem disjoint_blockAt (h : Fits P m l) (hx : x ∈ factorSites l) (hy : y ∈ factorSites l) (hxy : x ≠ y) :
    Disjoint (blockAt P x) (blockAt P y) :=
  h.valid.disjoint_of_ne (blockAt_mem h.valid x) (blockAt_mem h.valid y) fun h' =>
    h.not_sameBlock hx hy hxy (mem_blockAt.1 (h' ▸ mem_blockAt_self h.valid y))

theorem disjoint_pairSet (h : Fits P m (f :: l)) (hg : g ∈ l) : Disjoint (pairSet P f) (pairSet P g) := by
  have h1 := h.nodup
  rw [factorSites_cons] at h1
  obtain ⟨h2, h3⟩ := List.nodup_cons.1 h1
  obtain ⟨h4, -⟩ := List.nodup_cons.1 h3
  have g1 : g.1 ∈ factorSites l := mem_factorSites.2 ⟨g, hg, Or.inl rfl⟩
  have g2 : g.2.1 ∈ factorSites l := mem_factorSites.2 ⟨g, hg, Or.inr rfl⟩
  have m1 : f.1 ∈ factorSites (f :: l) := by simp [factorSites_cons]
  have m2 : f.2.1 ∈ factorSites (f :: l) := by simp [factorSites_cons]
  have m3 : ∀ {z}, z ∈ factorSites l → z ∈ factorSites (f :: l) := fun hz => by
    rw [factorSites_cons]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
  have k1 : ∀ {z}, z ∈ factorSites l → f.1 ≠ z := fun hz h' => h2 (h' ▸ List.mem_cons_of_mem _ hz)
  have k2 : ∀ {z}, z ∈ factorSites l → f.2.1 ≠ z := fun hz h' => h4 (h' ▸ hz)
  exact Finset.disjoint_union_left.2
    ⟨Finset.disjoint_union_right.2 ⟨h.disjoint_blockAt m1 (m3 g1) (k1 g1), h.disjoint_blockAt m1 (m3 g2) (k1 g2)⟩,
      Finset.disjoint_union_right.2 ⟨h.disjoint_blockAt m2 (m3 g1) (k2 g1), h.disjoint_blockAt m2 (m3 g2) (k2 g2)⟩⟩

end Fits

/-! ## Operators -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {av V : Finset (Fin n) → H →L[ℂ] H} {L C c b s₀ : ℝ}

/-- The properties of the averages over blocks and of the Casimir operators, and the operator inequalities, that the
reading of a window uses. The inequalities are those of `StepBounds` (`Reading.lean`). -/
structure ReadBounds (av V : Finset (Fin n) → H →L[ℂ] H) (L C c b s₀ : ℝ) : Prop where
  sys : IsBlockSystem av V
  av_empty : av ∅ = 1
  comm_off : ∀ {S T : Finset (Fin n)}, Disjoint S T → Commute (V S) (V T)
  mul_zero : ∀ S, V S * av S = 0
  one_le_L : 1 ≤ L
  one_le_C : 1 ≤ C
  c_pos : 0 < c
  c_le : c ≤ 1
  one_le_b : 1 ≤ b
  s₀_pos : 0 < s₀
  s₀_le : s₀ ≤ 1
  start : ∀ {B B' S S' : Finset (Fin n)}, S ⊆ B → S.Nonempty → S' ⊆ B' → S'.Nonempty → Disjoint B B' →
    ∀ r : ℝ, |r| ≤ s₀ → av B * av B' * shiftRpow L (V (S ∪ S')) r * (av B * av B') ≤
      C • (shiftRpow L (V (S ∪ S')) r * (av (B \ S) * av S * (av (B' \ S') * av S')))
  forget : ∀ {O S R : Finset (Fin n)}, S ⊆ O → S.Nonempty → Disjoint O R → ∀ r : ℝ, |r| ≤ s₀ →
    shiftRpow L (V (O ∪ R)) r * (av O * av R) ≤
      C • (shiftRpow L (V (S ∪ R)) r * (av (O \ S) * av S * av R))
  transport : ∀ {M D R T : Finset (Fin n)} {x y : Fin n}, Disjoint M D → Disjoint M R → Disjoint D R → x ∈ M → y ∈ D →
    (T = M.erase x ∧ T.Nonempty ∨ T = {x, y}) → ∀ s : ℝ, |s| ≤ s₀ →
      av {x, y} * (av M * av D * av R * shiftRpow L (V (M ∪ R)) s) * av {x, y} ≤
        (mergeP M.card D.card + C * |s|) • (shiftRpow L (V (M ∪ D ∪ R)) s * (av (M ∪ D) * av R)) +
          (1 - mergeP M.card D.card + C * |s|) •
            (shiftRpow L (V (T ∪ R)) s * (av (M.erase x) * av {x, y} * av (D.erase y) * av R))
  endMiddle : ∀ {x y r r' : Fin n}, [x, y, r, r'].Nodup → ∀ τ s : ℝ, 0 ≤ τ → b * τ ≤ s → s ≤ s₀ →
    av {x, y} * (shiftRpow L (V {x, r}) τ * shiftRpow L (V {y, r'}) (-s)) * av {x, y} ≤
      C • (shiftRpow L (V {r, r'}) τ * av {x, y})
  middleMiddle : ∀ {x y r r' : Fin n}, [x, y, r, r'].Nodup → ∀ s : ℝ, 0 ≤ s → s ≤ s₀ →
    av {x, y} * (shiftRpow L (V {x, r}) (-s) * shiftRpow L (V {y, r'}) (-s)) * av {x, y} ≤
      C • (shiftRpow L (V {r, r'}) (-(c * s)) * av {x, y})

variable (V L) in
/-- The operator of a factor. -/
def factorOp (P : List (Finset (Fin n))) (f : Factor n) : H →L[ℂ] H := shiftRpow L (V (pairSet P f)) f.2.2

variable (V L) in
/-- The product of the operators of the factors. -/
def factorsOp (P : List (Finset (Fin n))) (l : List (Factor n)) : H →L[ℂ] H := (l.map (factorOp V L P)).prod

variable (av) in
/-- The averages over all blocks of `P`. -/
def avgs (P : List (Finset (Fin n))) : H →L[ℂ] H := (P.map av).prod

variable (av V L) in
/-- **The mean value** in the state `v` of the product of the factors and the averages over the blocks of `P`. -/
def form (P : List (Finset (Fin n))) (l : List (Factor n)) (v : H) : ℝ :=
  (⟪v, (factorsOp V L P l * avgs av P) v⟫_ℂ).re

omit [CompleteSpace H] in
theorem avgs_nil : avgs av [] = 1 := rfl

omit [CompleteSpace H] in
theorem avgs_cons (A : Finset (Fin n)) (P : List (Finset (Fin n))) : avgs av (A :: P) = av A * avgs av P := by
  simp [avgs]

omit [CompleteSpace H] in
theorem avgs_append (P P' : List (Finset (Fin n))) : avgs av (P ++ P') = avgs av P * avgs av P' := by
  simp [avgs]

theorem factorsOp_nil (P : List (Finset (Fin n))) : factorsOp V L P [] = 1 := rfl

theorem factorsOp_cons (P : List (Finset (Fin n))) (f : Factor n) (l : List (Factor n)) :
    factorsOp V L P (f :: l) = factorOp V L P f * factorsOp V L P l := by simp [factorsOp]

theorem factorsOp_append (P : List (Finset (Fin n))) (l l' : List (Factor n)) :
    factorsOp V L P (l ++ l') = factorsOp V L P l * factorsOp V L P l' := by simp [factorsOp]

/-- The operator depends on the partition only through the blocks of the sites. -/
theorem factorsOp_congr {P P' : List (Finset (Fin n))} {l : List (Factor n)}
    (h : ∀ x ∈ factorSites l, blockAt P x = blockAt P' x) : factorsOp V L P l = factorsOp V L P' l := by
  unfold factorsOp
  congr 1
  refine List.map_congr_left fun f hf => ?_
  rw [factorOp, factorOp, pairSet, pairSet, h _ (mem_factorSites.2 ⟨f, hf, Or.inl rfl⟩),
    h _ (mem_factorSites.2 ⟨f, hf, Or.inr rfl⟩)]

theorem factorOp_swap (P : List (Finset (Fin n))) (x y : Fin n) (r : ℝ) :
    factorOp V L P (x, y, r) = factorOp V L P (y, x, r) := by
  rw [factorOp, factorOp, pairSet, pairSet, Finset.union_comm]

namespace ReadBounds

variable (hO : ReadBounds av V L C c b s₀) {P P' : List (Finset (Fin n))} {m : Option (Fin n)} {l l' : List (Factor n)}
  {f g : Factor n} {A S T : Finset (Fin n)}
include hO

theorem L_pos : 0 < L := one_pos.trans_le hO.one_le_L

theorem pow_nonneg (S : Finset (Fin n)) (r : ℝ) : 0 ≤ shiftRpow L (V S) r :=
  Rqc.zero_le_shiftRpow hO.L_pos (hO.sys.nonneg S) r

theorem comm_pow (h : Disjoint S T) (r s : ℝ) : Commute (shiftRpow L (V S) r) (shiftRpow L (V T) s) :=
  Rqc.commute_shiftRpow_pair (hO.comm_off h) L L r s

theorem comm_pow_av (h : A ⊆ S ∨ Disjoint A S) (r : ℝ) : Commute (shiftRpow L (V S) r) (av A) :=
  hO.sys.comm_rpow L r h

theorem factorOp_nonneg (P : List (Finset (Fin n))) (f : Factor n) : 0 ≤ factorOp V L P f := hO.pow_nonneg _ _

theorem comm_factor_factors (h : Fits P m (f :: l)) (r : ℝ) :
    Commute (shiftRpow L (V (pairSet P f)) r) (factorsOp V L P l) :=
  Commute.list_prod_right _ _ fun X hX => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hX
    exact hO.comm_pow (h.disjoint_pairSet hg) _ _

theorem factorsOp_nonneg (h : Fits P m l) : 0 ≤ factorsOp V L P l := by
  induction l with
  | nil => exact zero_le_one
  | cons f l ih =>
    rw [factorsOp_cons]
    exact (hO.comm_factor_factors h _).mul_nonneg (hO.factorOp_nonneg P f) (ih h.tail)

theorem pairwise_commute (h : Fits P m l) : (l.map (factorOp V L P)).Pairwise Commute := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons f l ih =>
    refine List.pairwise_cons.2 ⟨fun X hX => ?_, ih h.tail⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hX
    exact hO.comm_pow (h.disjoint_pairSet hg) _ _

theorem factorsOp_perm (h : Fits P m l) (hl : l.Perm l') : factorsOp V L P l = factorsOp V L P l' :=
  (hl.map _).prod_eq' (hO.pairwise_commute h)

/-- A block of the partition is inside or outside of the region of a factor. -/
theorem comm_factorOp_av (hP : ValidP P) (hA : A ∈ P) (f : Factor n) : Commute (factorOp V L P f) (av A) := by
  refine hO.comm_pow_av ?_ _
  by_cases h1 : A = blockAt P f.1
  · exact Or.inl (h1 ▸ Finset.subset_union_left)
  · by_cases h2 : A = blockAt P f.2.1
    · exact Or.inl (h2 ▸ Finset.subset_union_right)
    · exact Or.inr (Finset.disjoint_union_right.2 ⟨hP.disjoint_of_ne hA (blockAt_mem hP _) h1,
        hP.disjoint_of_ne hA (blockAt_mem hP _) h2⟩)

theorem comm_factorsOp_avgs (hP : ValidP P) (l : List (Factor n)) : Commute (factorsOp V L P l) (avgs av P) :=
  Commute.list_prod_left _ _ fun X hX => by
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hX
    exact Commute.list_prod_right _ _ fun Y hY => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hY
      exact hO.comm_factorOp_av hP hA f

theorem comm_av_avgs {R : List (Finset (Fin n))} (h : ∀ B ∈ R, Disjoint A B) : Commute (av A) (avgs av R) :=
  Commute.list_prod_right _ _ fun Y hY => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hY
    exact hO.sys.comm (h B hB)

theorem isStarProjection_avgs (h : P.Pairwise Disjoint) : IsStarProjection (avgs av P) := by
  induction P with
  | nil => exact .one _
  | cons A P ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [avgs_cons]
    exact (hO.sys.proj A).mul (ih h2) (hO.comm_av_avgs h1)

theorem avgs_perm (h : P.Pairwise Disjoint) (hp : P.Perm P') : avgs av P = avgs av P' :=
  (hp.map av).prod_eq' (List.pairwise_map.2 (h.imp fun h => hO.sys.comm h))

/-- The averages absorb the average over a part of a block. -/
theorem avgs_mul_av (h : P.Pairwise Disjoint) (hA : A ∈ P) (hS : S ⊆ A) : avgs av P * av S = avgs av P := by
  have h1 := List.perm_cons_erase hA
  have h2 := (List.pairwise_cons.1 ((h1.pairwise_iff fun h => h.symm).1 h)).1
  rw [hO.avgs_perm h h1, avgs_cons, (hO.comm_av_avgs h2).eq, mul_assoc, hO.sys.absorb hS]

theorem av_mul_avgs (h : P.Pairwise Disjoint) (hA : A ∈ P) (hS : S ⊆ A) : av S * avgs av P = avgs av P :=
  Rqc.Transport.mul_eq_of_mul_eq (hO.isStarProjection_avgs h) (hO.sys.proj S) (hO.avgs_mul_av h hA hS)

/-! ### Elementary properties of the mean values -/

theorem form_perm (h : Fits P m l) (hp : P.Perm P') (v : H) : form av V L P l v = form av V L P' l v := by
  unfold form
  rw [factorsOp_congr fun x _ => blockAt_perm hp x, hO.avgs_perm h.valid.1 hp]

theorem form_nonneg (h : Fits P m l) (v : H) : 0 ≤ form av V L P l v := by
  have h1 := (hO.comm_factorsOp_avgs h.valid l).mul_nonneg (hO.factorsOp_nonneg h)
    (hO.isStarProjection_avgs h.valid.1).nonneg
  have h2 := Rqc.re_inner_le_of_le h1 v
  rwa [_root_.zero_apply, inner_zero_right, Complex.zero_re] at h2

/-- A gate inside a block does not change the mean value. -/
theorem form_gate_inside (h : Fits P m l) (hA : A ∈ P) (hS : S ⊆ A) (w : H) :
    form av V L P l (av S w) = form av V L P l w := by
  have hs : ∀ x y : H, ⟪av S x, y⟫_ℂ = ⟪x, av S y⟫_ℂ := fun x y => (hO.sys.proj S).isSelfAdjoint.isSymmetric x y
  have h1 : av S * (factorsOp V L P l * avgs av P) * av S = factorsOp V L P l * avgs av P := by
    rw [mul_assoc, mul_assoc, hO.avgs_mul_av h.valid.1 hA hS, (hO.comm_factorsOp_avgs h.valid l).eq, ← mul_assoc,
      hO.av_mul_avgs h.valid.1 hA hS]
  unfold form
  rw [hs, ← mul_apply_eq_comp, ← mul_apply_eq_comp, h1]

variable [FiniteDimensional ℂ H]

theorem pow_mono (S : Finset (Fin n)) {r s : ℝ} (h : r ≤ s) : shiftRpow L (V S) r ≤ shiftRpow L (V S) s := by
  have h1 := Rqc.shiftRpow_le_of_forall (a := r) (b := s) (d := 1) hO.L_pos hO.L_pos (hO.sys.nonneg S) fun v hv => by
    rw [one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hO.one_le_L, hv]) h
  rwa [one_smul] at h1

theorem factorsOp_le (h : Fits P m l) (hl : FactorsLe l l') : factorsOp V L P l ≤ factorsOp V L P l' := by
  induction hl with
  | perm hl => exact (hO.factorsOp_perm h hl).le
  | @cons f g l l' h1 h2 ih =>
    have h' : Fits P m (g :: l') := h.of_le (.cons h1 h2)
    have hU : pairSet P f = pairSet P g := by
      rcases h1.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [pairSet, pairSet, e1, e2]
      · rw [pairSet, pairSet, e1, e2, Finset.union_comm]
    rw [factorsOp_cons, factorsOp_cons, factorOp, factorOp, hU]
    have c1 : ∀ r, Commute (shiftRpow L (V (pairSet P g)) r) (factorsOp V L P l) := fun r =>
      hU ▸ hO.comm_factor_factors h r
    exact (Rqc.mul_le_mul_right_of_commute (hO.pow_mono _ h1.2) (hO.factorsOp_nonneg h.tail) (c1 _) (c1 _)).trans
      (Rqc.mul_le_mul_left_of_commute (ih h.tail) (hO.pow_nonneg _ _) (c1 _) (hO.comm_factor_factors h' _))
  | trans hl _ ih ih' => exact (ih h).trans (ih' (h.of_le hl))

/-- **The mean value increases with the exponents.** -/
theorem form_le_of_factorsLe (h : Fits P m l) (hl : FactorsLe l l') (v : H) :
    form av V L P l v ≤ form av V L P l' v :=
  Rqc.re_inner_le_of_le (Rqc.mul_le_mul_right_of_commute (hO.factorsOp_le h hl)
    (hO.isStarProjection_avgs h.valid.1).nonneg (hO.comm_factorsOp_avgs h.valid l)
    (hO.comm_factorsOp_avgs h.valid l')) v

end ReadBounds

/-! ## Operators on a set of sites -/

variable (av V L) in
/-- `X` commutes with the averages and the powers for all sets off `S`. -/
def ActsOn (S : Finset (Fin n)) (X : H →L[ℂ] H) : Prop :=
  ∀ A, Disjoint A S → Commute X (av A) ∧ ∀ r, Commute X (shiftRpow L (V A) r)

namespace ActsOn

variable {S : Finset (Fin n)} {X Y : H →L[ℂ] H}

theorem one : ActsOn av V L S 1 := fun _ _ => ⟨.one_left _, fun _ => .one_left _⟩

theorem mul (hX : ActsOn av V L S X) (hY : ActsOn av V L S Y) : ActsOn av V L S (X * Y) := fun A hA =>
  ⟨(hX A hA).1.mul_left (hY A hA).1, fun r => ((hX A hA).2 r).mul_left ((hY A hA).2 r)⟩

theorem add (hX : ActsOn av V L S X) (hY : ActsOn av V L S Y) : ActsOn av V L S (X + Y) := fun A hA =>
  ⟨(hX A hA).1.add_left (hY A hA).1, fun r => ((hX A hA).2 r).add_left ((hY A hA).2 r)⟩

theorem smul (hX : ActsOn av V L S X) (k : ℝ) : ActsOn av V L S (k • X) := fun A hA =>
  ⟨Rqc.commute_real_smul (hX A hA).1 k, fun r => Rqc.commute_real_smul ((hX A hA).2 r) k⟩

theorem prod {l : List (H →L[ℂ] H)} (h : ∀ X ∈ l, ActsOn av V L S X) : ActsOn av V L S l.prod := by
  induction l with
  | nil => exact one
  | cons X l ih =>
    rw [List.prod_cons]
    exact (h X (by simp)).mul (ih fun Y hY => h Y (by simp [hY]))

theorem of_av (hO : ReadBounds av V L C c b s₀) {A : Finset (Fin n)} (hA : A ⊆ S) : ActsOn av V L S (av A) :=
  fun _ hB => ⟨hO.sys.comm (hB.symm.mono_left hA),
    fun r => (hO.comm_pow_av (Or.inr (hB.symm.mono_left hA)) r).symm⟩

theorem of_pow (hO : ReadBounds av V L C c b s₀) {A : Finset (Fin n)} (hA : A ⊆ S) (r : ℝ) :
    ActsOn av V L S (shiftRpow L (V A) r) :=
  fun _ hB => ⟨hO.comm_pow_av (Or.inr (hB.mono_right hA)) r, fun s => hO.comm_pow (hB.symm.mono_left hA) r s⟩

theorem avgs (hO : ReadBounds av V L C c b s₀) {P : List (Finset (Fin n))} (h : ∀ A ∈ P, A ⊆ S) :
    ActsOn av V L S (avgs av P) := prod fun X hX => by
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hX
  exact of_av hO (h A hA)

theorem factorsOp (hO : ReadBounds av V L C c b s₀) {P : List (Finset (Fin n))} {l : List (Factor n)}
    (h : ∀ x ∈ factorSites l, blockAt P x ⊆ S) : ActsOn av V L S (factorsOp V L P l) := prod fun X hX => by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hX
  exact of_pow hO (Finset.union_subset (h _ (mem_factorSites.2 ⟨f, hf, Or.inl rfl⟩))
    (h _ (mem_factorSites.2 ⟨f, hf, Or.inr rfl⟩))) _

theorem commute_avgs (hX : ActsOn av V L S X) {R : List (Finset (Fin n))} (h : ∀ A ∈ R, Disjoint A S) :
    Commute X (StrongKDesign.avgs av R) := Commute.list_prod_right _ _ fun Y hY => by
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hY
  exact (hX A (h A hA)).1

theorem commute_factorsOp (hX : ActsOn av V L S X) {P : List (Finset (Fin n))} {l : List (Factor n)}
    (h : ∀ x ∈ factorSites l, Disjoint (blockAt P x) S) : Commute X (StrongKDesign.factorsOp V L P l) :=
  Commute.list_prod_right _ _ fun Y hY => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hY
    exact (hX _ (Finset.disjoint_union_left.2 ⟨h _ (mem_factorSites.2 ⟨f, hf, Or.inl rfl⟩),
      h _ (mem_factorSites.2 ⟨f, hf, Or.inr rfl⟩)⟩)).2 _

end ActsOn

/-! ## One step with other blocks and factors -/

/-- An inequality between `G A G` and `B` is multiplied by an operator `K` that commutes with all of them. -/
theorem re_inner_frame_le {G A B K : H →L[ℂ] H} (hG : IsSelfAdjoint G) (hK : 0 ≤ K) (cG : Commute G K)
    (cA : Commute A K) (cB : Commute B K) (h : G * A * G ≤ B) (w : H) :
    (⟪G w, (A * K) (G w)⟫_ℂ).re ≤ (⟪w, (B * K) w⟫_ℂ).re := by
  have hs : ∀ x y : H, ⟪G x, y⟫_ℂ = ⟪x, G y⟫_ℂ := fun x y => hG.isSymmetric x y
  have h1 := Rqc.mul_le_mul_right_of_commute h hK ((cG.mul_left cA).mul_left cG) cB
  have h2 : G * (A * K) * G = G * A * G * K := by
    rw [mul_assoc, mul_assoc A, ← cG.eq, ← mul_assoc, ← mul_assoc]
  rw [hs, ← mul_apply_eq_comp, ← mul_apply_eq_comp, h2]
  exact Rqc.re_inner_le_of_le h1 w

section Step

variable {S : Finset (Fin n)} {P₀ P₁ P₂ R₀ : List (Finset (Fin n))} {l₀ l₁ l₂ R : List (Factor n)}
  {m m₁ m₂ : Option (Fin n)} {k₁ k₂ : ℝ} {G : H →L[ℂ] H} {x : Fin n}

/-- The other blocks do not meet a set that is covered by the first blocks. -/
theorem disjoint_of_covered (h : ValidP (P₀ ++ R₀)) (hc : ∀ x ∈ S, ∃ A ∈ P₀, x ∈ A) :
    ∀ D ∈ R₀, Disjoint D S := fun D hD => by
  refine Finset.disjoint_right.2 fun x hx => ?_
  obtain ⟨A, hA, hxA⟩ := hc x hx
  exact Finset.disjoint_left.1 ((List.pairwise_append.1 h.1).2.2 A hA D hD) hxA

theorem exists_block_right (h : ValidP (P₀ ++ R₀)) (hS : ∀ A ∈ P₀, A ⊆ S) (hx : x ∉ S) : ∃ D ∈ R₀, x ∈ D := by
  obtain ⟨D, hD, hxD⟩ := h.2 x
  rcases List.mem_append.1 hD with hD | hD
  · exact (hx (hS D hD hxD)).elim
  · exact ⟨D, hD, hxD⟩

theorem blockAt_subset (h : ValidP (P₁ ++ R₀)) (hS : ∀ A ∈ P₁, A ⊆ S) (hR : ∀ D ∈ R₀, Disjoint D S) (hx : x ∈ S) :
    blockAt (P₁ ++ R₀) x ⊆ S := by
  rcases List.mem_append.1 (blockAt_mem h x) with h1 | h1
  · exact hS _ h1
  · exact (Finset.disjoint_left.1 (hR _ h1) (mem_blockAt_self h x) hx).elim

/-- **One step.** An inequality between the operators for the first blocks and the first factors, which are on the set
`S`, gives an inequality between the mean values, if the other blocks and factors do not change. -/
theorem form_step_le (hO : ReadBounds av V L C c b s₀) (h0 : Fits (P₀ ++ R₀) m (l₀ ++ R))
    (h1 : Fits (P₁ ++ R₀) m₁ (l₁ ++ R)) (h2 : Fits (P₂ ++ R₀) m₂ (l₂ ++ R)) (hS₀ : ∀ A ∈ P₀, A ⊆ S)
    (hS₁ : ∀ A ∈ P₁, A ⊆ S) (hS₂ : ∀ A ∈ P₂, A ⊆ S) (hc : ∀ x ∈ S, ∃ A ∈ P₀, x ∈ A) (hl₀ : ∀ x ∈ factorSites l₀, x ∈ S)
    (hl₁ : ∀ x ∈ factorSites l₁, x ∈ S) (hl₂ : ∀ x ∈ factorSites l₂, x ∈ S) (hR : ∀ x ∈ factorSites R, x ∉ S)
    (hG : IsSelfAdjoint G) (sG : ActsOn av V L S G)
    (hle : G * (factorsOp V L (P₀ ++ R₀) l₀ * avgs av P₀) * G ≤
      k₁ • (factorsOp V L (P₁ ++ R₀) l₁ * avgs av P₁) + k₂ • (factorsOp V L (P₂ ++ R₀) l₂ * avgs av P₂)) (w : H) :
    form av V L (P₀ ++ R₀) (l₀ ++ R) (G w) ≤
      k₁ * form av V L (P₁ ++ R₀) (l₁ ++ R) w + k₂ * form av V L (P₂ ++ R₀) (l₂ ++ R) w := by
  have hoff := disjoint_of_covered h0.valid hc
  -- the blocks of the other factors
  have hblk : ∀ {P : List (Finset (Fin n))}, ValidP (P ++ R₀) → ∀ x ∈ factorSites R,
      blockAt (P ++ R₀) x = blockAt (P₀ ++ R₀) x := fun {P} hP x hx => by
    obtain ⟨D, hD, hxD⟩ := exists_block_right h0.valid hS₀ (hR x hx)
    rw [blockAt_eq hP (List.mem_append_right _ hD) hxD, blockAt_eq h0.valid (List.mem_append_right _ hD) hxD]
  have hRoff : ∀ x ∈ factorSites R, Disjoint (blockAt (P₀ ++ R₀) x) S := fun x hx => by
    obtain ⟨D, hD, hxD⟩ := exists_block_right h0.valid hS₀ (hR x hx)
    rw [blockAt_eq h0.valid (List.mem_append_right _ hD) hxD]
    exact hoff D hD
  -- the factor that does not change
  obtain ⟨K, hK⟩ : ∃ K, K = factorsOp V L (P₀ ++ R₀) R * avgs av R₀ := ⟨_, rfl⟩
  have hfit : Fits (P₀ ++ R₀) m R := by
    refine ⟨h0.valid, ?_, fun x hx => h0.rest x ?_⟩
    · have h3 := h0.nodup
      rw [factorSites_append] at h3
      exact (List.nodup_append.1 h3).2.1
    · rw [factorSites_append]
      exact List.mem_append_right _ hx
  have hR₀ : R₀.Pairwise Disjoint := (List.pairwise_append.1 h0.valid.1).2.1
  have hKn : 0 ≤ K := by
    rw [hK]
    refine Commute.mul_nonneg (hO.factorsOp_nonneg hfit) (hO.isStarProjection_avgs hR₀).nonneg ?_
    refine Commute.list_prod_right _ _ fun Y hY => ?_
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hY
    refine Commute.list_prod_left _ _ fun X hX => ?_
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hX
    exact hO.comm_factorOp_av h0.valid (List.mem_append_right _ hA) f
  have hcomm : ∀ {X : H →L[ℂ] H}, ActsOn av V L S X → Commute X K := fun {X} hX => by
    rw [hK]
    exact (hX.commute_factorsOp hRoff).mul_right (hX.commute_avgs hoff)
  -- every mean value has this factor
  have hform : ∀ {P : List (Finset (Fin n))} {m' : Option (Fin n)} {l : List (Factor n)}, Fits (P ++ R₀) m' (l ++ R) →
      (∀ A ∈ P, A ⊆ S) → factorsOp V L (P ++ R₀) (l ++ R) * avgs av (P ++ R₀) =
        factorsOp V L (P ++ R₀) l * avgs av P * K := fun {P _ l} hP hS => by
    have h3 := (ActsOn.avgs hO hS).commute_factorsOp hRoff
    rw [factorsOp_append, avgs_append, factorsOp_congr (hblk hP.valid), hK, mul_assoc, mul_assoc,
      ← mul_assoc (avgs av P), h3.eq, mul_assoc]
  have hact : ∀ {P : List (Finset (Fin n))} {m' : Option (Fin n)} {l : List (Factor n)}, Fits (P ++ R₀) m' (l ++ R) →
      (∀ A ∈ P, A ⊆ S) → (∀ x ∈ factorSites l, x ∈ S) →
        ActsOn av V L S (factorsOp V L (P ++ R₀) l * avgs av P) := fun hP hS hl =>
    (ActsOn.factorsOp hO fun x hx => blockAt_subset hP.valid hS hoff (hl x hx)).mul (ActsOn.avgs hO hS)
  have key := re_inner_frame_le hG hKn (hcomm sG) (hcomm (hact h0 hS₀ hl₀))
    (hcomm (((hact h1 hS₁ hl₁).smul k₁).add ((hact h2 hS₂ hl₂).smul k₂))) hle w
  unfold form
  rw [hform h0 hS₀, hform h1 hS₁, hform h2 hS₂]
  refine key.trans_eq ?_
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, _root_.add_apply, inner_add_right, Complex.add_re, Rqc.real_smul_clm_eq,
    Rqc.real_smul_clm_eq, _root_.smul_apply, _root_.smul_apply, inner_smul_right, inner_smul_right,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- One step with a single new partition. -/
theorem form_step_le_one (hO : ReadBounds av V L C c b s₀) (h0 : Fits (P₀ ++ R₀) m (l₀ ++ R))
    (h1 : Fits (P₁ ++ R₀) m₁ (l₁ ++ R)) (hS₀ : ∀ A ∈ P₀, A ⊆ S)
    (hS₁ : ∀ A ∈ P₁, A ⊆ S) (hc : ∀ x ∈ S, ∃ A ∈ P₀, x ∈ A) (hl₀ : ∀ x ∈ factorSites l₀, x ∈ S)
    (hl₁ : ∀ x ∈ factorSites l₁, x ∈ S) (hR : ∀ x ∈ factorSites R, x ∉ S)
    (hG : IsSelfAdjoint G) (sG : ActsOn av V L S G)
    (hle : G * (factorsOp V L (P₀ ++ R₀) l₀ * avgs av P₀) * G ≤
      k₁ • (factorsOp V L (P₁ ++ R₀) l₁ * avgs av P₁)) (w : H) :
    form av V L (P₀ ++ R₀) (l₀ ++ R) (G w) ≤ k₁ * form av V L (P₁ ++ R₀) (l₁ ++ R) w := by
  have h := form_step_le (k₁ := k₁) (k₂ := 0) hO h0 h1 h1 hS₀ hS₁ hS₁ hc hl₀ hl₁ hl₁ hR hG sG
    (by rwa [zero_smul, add_zero]) w
  rwa [zero_mul, add_zero] at h

end Step

end StrongKDesign

end

import Designs.Weak.Relative.HigherMoments.EveryCircuit.TransportOperator

/-!
# Transport of a comparison through a gate: blocks of sites

The part of Lemma 3 of the proof for every fixed circuit that is about sets of sites. The averages over blocks and the
Casimir operators of sets of sites enter only through six properties, `IsBlockSystem`, so the Hilbert space is
arbitrary here.

## Main definitions and results

* `IsBlockSystem av V`: the operators `av A` are projections, commute for disjoint sets and absorb those of subsets; the
  operators `V S` are nonnegative, commute for nested sets, and commute with `av A` if `A` is inside or outside of `S`.
* `JoinedBlocks M D R T x y`: disjoint blocks, a gate with one end in `M` and the other in `D`, and the part `T` that
  stays in the comparison with `R`. `JoinedBlocks.splitAvg`: the averages after a gate that did not merge the blocks.
* `IsBlockSystem.norm_sq_gate_le`: a bound for the gate on vectors gives the bound for the norm.
* **`JoinedBlocks.transport_le`**: the transport inequality, from the comparison of a block with one of its parts.
-/

noncomputable section

namespace StrongKDesign

open Rqc (shiftRpow)
open Rqc.Transport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The properties of the averages `av` over blocks of sites and of the Casimir operators `V` that the transport
uses. -/
structure IsBlockSystem {n : ℕ} (av V : Finset (Fin n) → H →L[ℂ] H) : Prop where
  proj : ∀ A, IsStarProjection (av A)
  comm : ∀ {A B}, Disjoint A B → Commute (av A) (av B)
  absorb : ∀ {Z A}, Z ⊆ A → av A * av Z = av A
  nonneg : ∀ S, 0 ≤ V S
  commV : ∀ {S T}, S ⊆ T → Commute (V T) (V S)
  commAv : ∀ {A S}, A ⊆ S ∨ Disjoint A S → Commute (V S) (av A)

namespace IsBlockSystem

variable {n : ℕ} {av V : Finset (Fin n) → H →L[ℂ] H} {A S M D R : Finset (Fin n)} {x y : Fin n}

/-- The averages over parts of a set and over sets off it commute with the powers of its Casimir operator. -/
theorem comm_rpow (hB : IsBlockSystem av V) (L s : ℝ) (h : A ⊆ S ∨ Disjoint A S) :
    Commute (shiftRpow L (V S) s) (av A) := (Rqc.commute_shiftRpow (hB.commAv h).symm s).symm

/-- If the gate shrinks the squared norm of vectors by `k` that the averages over `M` and `D` fix and the average over
`M ∪ D` maps to zero, then the part of the gate off the merged range has squared norm at most `k`. -/
theorem norm_sq_gate_le (hB : IsBlockSystem av V) (hMD : Disjoint M D) (hMR : Disjoint M R) (hDR : Disjoint D R)
    (hx : x ∈ M) (hy : y ∈ D) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ w : H, av M w = w → av D w = w → av (M ∪ D) w = 0 → ‖av {x, y} w‖ ^ 2 ≤ k * ‖w‖ ^ 2) :
    ‖av M * av D * av R * av {x, y} * (1 - av (M ∪ D) * av R)‖ ^ 2 ≤ k := by
  have hUR : Disjoint (M ∪ D) R := Finset.disjoint_union_left.2 ⟨hMR, hDR⟩
  have heU : ({x, y} : Finset (Fin n)) ⊆ M ∪ D := Finset.insert_subset (Finset.mem_union_left _ hx)
    (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hy))
  exact norm_sq_mul_le_of_blocks (hB.proj M) (hB.proj D) (hB.proj R) (hB.proj {x, y}) (hB.proj (M ∪ D)) (hB.comm hMD)
    (hB.comm hMR) (hB.comm hDR) (hB.comm hUR) (hB.comm (hUR.mono_left heU)) (hB.absorb Finset.subset_union_left)
    (hB.absorb Finset.subset_union_right) (hB.absorb heU) hk h

end IsBlockSystem

/-! ## Two blocks and a gate -/

/-- Disjoint blocks `M`, `D` and `R`, a gate `{x, y}` with `x ∈ M` and `y ∈ D`, and the part `T` of `M ∪ D` that
stays in the comparison with `R`. -/
structure JoinedBlocks {n : ℕ} (M D R T : Finset (Fin n)) (x y : Fin n) : Prop where
  hMD : Disjoint M D
  hMR : Disjoint M R
  hDR : Disjoint D R
  hx : x ∈ M
  hy : y ∈ D
  hT : T = M.erase x ∧ T.Nonempty ∨ T = {x, y}

namespace JoinedBlocks

variable {n : ℕ} {av V : Finset (Fin n) → H →L[ℂ] H} {M D R T S : Finset (Fin n)} {x y : Fin n}

theorem union_right (h : JoinedBlocks M D R T x y) : Disjoint (M ∪ D) R :=
  Finset.disjoint_union_left.2 ⟨h.hMR, h.hDR⟩

theorem gate_subset (h : JoinedBlocks M D R T x y) : {x, y} ⊆ M ∪ D :=
  Finset.insert_subset (Finset.mem_union_left _ h.hx) (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ h.hy))

theorem gate_right (h : JoinedBlocks M D R T x y) : Disjoint {x, y} R := h.union_right.mono_left h.gate_subset

theorem left_gate (h : JoinedBlocks M D R T x y) : Disjoint (M.erase x) {x, y} := by
  rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
  exact ⟨Finset.notMem_erase x M, fun hy => Finset.disjoint_left.1 h.hMD (Finset.erase_subset _ _ hy) h.hy⟩

theorem other_gate (h : JoinedBlocks M D R T x y) : Disjoint (D.erase y) {x, y} := by
  rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
  exact ⟨fun hx => Finset.disjoint_left.1 h.hMD h.hx (Finset.erase_subset _ _ hx), Finset.notMem_erase y D⟩

theorem left_other (h : JoinedBlocks M D R T x y) : Disjoint (M.erase x) (D.erase y) :=
  h.hMD.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)

theorem left_right (h : JoinedBlocks M D R T x y) : Disjoint (M.erase x) R := h.hMR.mono_left (Finset.erase_subset _ _)

theorem other_right (h : JoinedBlocks M D R T x y) : Disjoint (D.erase y) R := h.hDR.mono_left (Finset.erase_subset _ _)

theorem part_subset (h : JoinedBlocks M D R T x y) : T ⊆ M ∪ D := by
  rcases h.hT with ⟨h', -⟩ | h'
  · exact h' ▸ (Finset.erase_subset _ _).trans Finset.subset_union_left
  · exact h' ▸ h.gate_subset

theorem part_nonempty (h : JoinedBlocks M D R T x y) : T.Nonempty := by
  rcases h.hT with ⟨-, h'⟩ | h'
  · exact h'
  · exact h' ▸ ⟨x, Finset.mem_insert_self _ _⟩

/-- The position of `M \ x` with respect to `T`. -/
theorem left_part (h : JoinedBlocks M D R T x y) : M.erase x ⊆ T ∨ Disjoint (M.erase x) T := by
  rcases h.hT with ⟨h', -⟩ | h'
  · exact Or.inl h'.superset
  · exact Or.inr (h' ▸ h.left_gate)

/-- The position of the gate with respect to `T`. -/
theorem gate_part (h : JoinedBlocks M D R T x y) : {x, y} ⊆ T ∨ Disjoint {x, y} T := by
  rcases h.hT with ⟨h', -⟩ | h'
  · exact Or.inr (h' ▸ h.left_gate.symm)
  · exact Or.inl h'.superset

/-- The position of `D \ y` with respect to `T`. -/
theorem other_part (h : JoinedBlocks M D R T x y) : D.erase y ⊆ T ∨ Disjoint (D.erase y) T := by
  rcases h.hT with ⟨h', -⟩ | h'
  · exact Or.inr (h' ▸ h.left_other.symm)
  · exact Or.inr (h' ▸ h.other_gate)

/-- A set off `R` that is inside or outside of `T` is inside or outside of `T ∪ R`. -/
theorem position_union {Z : Finset (Fin n)} (hZ : Disjoint Z R) (h : Z ⊆ T ∨ Disjoint Z T) :
    Z ⊆ T ∪ R ∨ Disjoint Z (T ∪ R) :=
  h.imp (fun h => h.trans Finset.subset_union_left) fun h => Finset.disjoint_union_right.2 ⟨h, hZ⟩

/-- A subset of `U` that is inside or outside of `T` is a subset of `T` or of the rest. -/
theorem position_sdiff {U Z : Finset (Fin n)} (hZ : Z ⊆ U) (h : Z ⊆ T ∨ Disjoint Z T) : Z ⊆ U \ T ∨ Z ⊆ T :=
  h.symm.imp_left fun h => Finset.subset_sdiff.2 ⟨hZ, h⟩

variable (av) in
/-- The average over `M \ x`, the gate, `D \ y` and `R`: the partition after a gate that did not merge the blocks. -/
def splitAvg (_ : JoinedBlocks M D R T x y) : H →L[ℂ] H :=
  av (M.erase x) * av {x, y} * av (D.erase y) * av R

theorem isStarProjection_splitAvg (h : JoinedBlocks M D R T x y) (hB : IsBlockSystem av V) :
    IsStarProjection (h.splitAvg av) :=
  (isStarProjection_mul_three (hB.proj _) (hB.proj _) (hB.proj _)
    (hB.comm h.left_gate) (hB.comm h.left_other) (hB.comm h.other_gate.symm)).mul
    (hB.proj R) (((hB.comm h.left_right).mul_left (hB.comm h.gate_right)).mul_left
      (hB.comm h.other_right))

theorem commute_splitAvg (h : JoinedBlocks M D R T x y) (hB : IsBlockSystem av V) (L r : ℝ) :
    Commute (shiftRpow L (V (T ∪ R)) r) (h.splitAvg av) :=
  (((hB.comm_rpow L r (position_union h.left_right h.left_part)).mul_right
    (hB.comm_rpow L r (position_union h.gate_right h.gate_part))).mul_right
    (hB.comm_rpow L r (position_union h.other_right h.other_part))).mul_right
    (hB.comm_rpow L r (Or.inl Finset.subset_union_right))

theorem mul_splitAvg_nonneg (h : JoinedBlocks M D R T x y) (hB : IsBlockSystem av V) {L : ℝ} (hL : 0 < L) (r : ℝ) :
    0 ≤ shiftRpow L (V (T ∪ R)) r * h.splitAvg av :=
  (h.commute_splitAvg hB L r).mul_nonneg (shiftRpow_nonneg hL (hB.nonneg _) r) (h.isStarProjection_splitAvg hB).nonneg

/-- The average over `(M ∪ D) \ T`, `T` and `R` is smaller than `splitAvg`. -/
theorem parts_le_splitAvg (h : JoinedBlocks M D R T x y) (hB : IsBlockSystem av V) :
    av ((M ∪ D) \ T) * av T * av R ≤ h.splitAvg av := by
  have hNT : Disjoint ((M ∪ D) \ T) T := Finset.sdiff_disjoint
  have hNR : Disjoint ((M ∪ D) \ T) R := h.union_right.mono_left Finset.sdiff_subset
  have cNT := hB.comm hNT
  have hr := hB.proj R
  have abs : ∀ {Z : Finset (Fin n)}, Disjoint Z R → (Z ⊆ (M ∪ D) \ T ∨ Z ⊆ T) →
      av ((M ∪ D) \ T) * av T * av R * av Z = av ((M ∪ D) \ T) * av T * av R := fun hZ h =>
    three_mul_eq cNT (hB.comm hZ) (h.imp hB.absorb hB.absorb)
  refine le_of_mul_eq (isStarProjection_mul_three (hB.proj _) (hB.proj T) hr cNT
    (hB.comm hNR) (hB.comm (h.union_right.mono_left h.part_subset))) (h.isStarProjection_splitAvg hB)
    (mul_four_eq (abs h.left_right (position_sdiff ?_ h.left_part))
      (abs h.gate_right (position_sdiff h.gate_subset h.gate_part))
      (abs h.other_right (position_sdiff ?_ h.other_part)) (by rw [mul_assoc, hr.isIdempotentElem.eq]))
  · exact (Finset.erase_subset _ _).trans Finset.subset_union_left
  · exact (Finset.erase_subset _ _).trans Finset.subset_union_right

/-- **The comparison after a merge** is bounded by the new one, from `exists_forget_le`. -/
theorem target_le (h : JoinedBlocks M D R T x y) (hB : IsBlockSystem av V) {L C K r : ℝ} (hL : 0 < L)
    (hC : 0 ≤ C) (hCK : C ≤ K) (hf : shiftRpow L (V (M ∪ D ∪ R)) r * (av (M ∪ D) * av R) ≤
      C • (shiftRpow L (V (T ∪ R)) r * (av ((M ∪ D) \ T) * av T * av R))) :
    shiftRpow L (V (M ∪ D ∪ R)) r * (av (M ∪ D) * av R) ≤
      K • (shiftRpow L (V (T ∪ R)) r * h.splitAvg av) := by
  have hNR : Disjoint ((M ∪ D) \ T) R := h.union_right.mono_left Finset.sdiff_subset
  exact smul_mul_le_trans (shiftRpow_nonneg hL (hB.nonneg _) r) hC hCK
    (((hB.comm_rpow L r (Or.inr (Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint, hNR⟩))).mul_right
      (hB.comm_rpow L r (Or.inl Finset.subset_union_left))).mul_right
      (hB.comm_rpow L r (Or.inl Finset.subset_union_right)))
    (h.commute_splitAvg hB L r) (h.isStarProjection_splitAvg hB).nonneg (h.parts_le_splitAvg hB) hf

/-- **The comparison without a merge, before the gate.** All of `M` except its part `S` is forgotten; `S` is `M \ x` or
disjoint from it. -/
theorem before_gate_le (h : JoinedBlocks M D R T x y) (hB : IsBlockSystem av V) (hSM : S ⊆ M)
    (hS : M.erase x ⊆ M \ S ∧ Disjoint (M.erase x) S ∨ M.erase x = S) {L C r : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hf : shiftRpow L (V (M ∪ R)) r * (av M * av R) ≤
      C • (shiftRpow L (V (S ∪ R)) r *
        (av (M \ S) * av S * av R))) :
    av M * av D * av R * shiftRpow L (V (M ∪ R)) r ≤
      C • (shiftRpow L (V (S ∪ R)) r *
        (av (M.erase x) * av (D.erase y) * av R)) := by
  have hNM : M \ S ⊆ M := Finset.sdiff_subset
  have hNS : Disjoint (M \ S) S := Finset.sdiff_disjoint
  have hNR : Disjoint (M \ S) R := h.hMR.mono_left hNM
  have hDS : Disjoint D (S ∪ R) := Finset.disjoint_union_right.2 ⟨(h.hMD.mono_left hSM).symm, h.hDR⟩
  have hD' : D.erase y ⊆ D := Finset.erase_subset _ _
  have hMS : M.erase x ⊆ S ∪ R ∨ Disjoint (M.erase x) (S ∪ R) :=
    position_union h.left_right (hS.symm.imp (fun h => h.subset) fun h => h.2)
  have habs := three_mul_eq (hB.comm hNS) (hB.comm h.left_right)
    (hS.imp (fun h => hB.absorb h.1) fun h => hB.absorb h.subset)
  exact split_before_gate_le (hB.proj D) (hB.proj (M \ S))
    (hB.proj S) (hB.proj R) (hB.proj _)
    (hB.proj _) (hB.comm h.hMD.symm) (hB.comm h.hDR)
    (hB.comm (h.hMD.symm.mono_right hNM)) (hB.comm (h.hMD.symm.mono_right hSM))
    (hB.comm hNS) (hB.comm hNR) (hB.comm (h.hMR.mono_left hSM))
    (hB.comm h.left_other) (hB.comm h.left_right) (hB.comm h.other_right)
    (hB.comm_rpow L r (Or.inl Finset.subset_union_left))
    (hB.comm_rpow L r (Or.inl Finset.subset_union_right))
    (hB.comm_rpow L r (Or.inr (Finset.disjoint_union_right.2 ⟨h.hMD.symm, h.hDR⟩)))
    (hB.comm_rpow L r (Or.inr hDS))
    (hB.comm_rpow L r (Or.inr (Finset.disjoint_union_right.2 ⟨hNS, hNR⟩)))
    (hB.comm_rpow L r (Or.inl Finset.subset_union_left))
    (hB.comm_rpow L r (Or.inl Finset.subset_union_right)) (hB.comm_rpow L r hMS)
    (hB.comm_rpow L r (Or.inr (hDS.mono_left hD'))) (shiftRpow_nonneg hL (hB.nonneg _) r) habs
    (hB.absorb hD') hC hf

/-- **The comparison without a merge**, if `M \ x` stays in the comparison. -/
theorem split_le_of_left (h : JoinedBlocks M D R T x y) (hB : IsBlockSystem av V) (hTM : T = M.erase x) {L C K r : ℝ}
    (hL : 0 < L) (hC : 0 ≤ C) (hCK : C ≤ K)
    (hf : shiftRpow L (V (M ∪ R)) r * (av M * av R) ≤
      C • (shiftRpow L (V (T ∪ R)) r *
        (av (M \ T) * av T * av R))) :
    av {x, y} * (av M * av D * av R *
        shiftRpow L (V (M ∪ R)) r) * av {x, y} ≤
      K • (shiftRpow L (V (T ∪ R)) r * h.splitAvg av) :=
  (split_after_gate_le (hB.proj {x, y})
    (hB.comm_rpow L r (position_union h.gate_right h.gate_part)) (hB.comm h.left_gate)
    (hB.comm h.other_gate) (hB.comm h.gate_right)
    (h.before_gate_le hB (hTM ▸ Finset.erase_subset _ _) (Or.inr hTM.symm) hL hC hf)).trans
    (smul_le_smul_of_nonneg_right hCK (h.mul_splitAvg_nonneg hB hL r))

/-- **The comparison without a merge**, if the gate stays in the comparison. The site `x` is compared first, and then
replaced by the averaged pair `{x, y}`. -/
theorem split_le_of_gate (h : JoinedBlocks M D R {x, y} x y) (hB : IsBlockSystem av V) {L C C' r : ℝ} (hL : 0 < L)
    (hC : 0 ≤ C) (hf : shiftRpow L (V (M ∪ R)) r * (av M * av R) ≤
      C • (shiftRpow L (V ({x} ∪ R)) r *
        (av (M \ {x}) * av {x} * av R)))
    (hs : av {x, y} * av R * shiftRpow L (V ({x} ∪ R)) r *
      (av {x, y} * av R) ≤ C' • (shiftRpow L (V ({x, y} ∪ R)) r *
        (av {x, y} * av R))) :
    av {x, y} * (av M * av D * av R *
        shiftRpow L (V (M ∪ R)) r) * av {x, y} ≤
      (C' * C) • (shiftRpow L (V ({x, y} ∪ R)) r * h.splitAvg av) := by
  have hxe : ({x} : Finset (Fin n)) ⊆ {x, y} := Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
  have hMx := h.left_gate.mono_right hxe
  have h1 := h.before_gate_le hB (Finset.singleton_subset_iff.2 h.hx)
    (Or.inl ⟨(Finset.sdiff_singleton_eq_erase x M).superset, hMx⟩) hL hC hf
  exact split_after_gate_le_of_site (hB.proj {x, y}) (hB.proj _)
    (hB.proj _) (hB.proj R) (hB.comm h.left_other)
    (hB.comm h.left_gate) (hB.comm h.other_gate) (hB.comm h.left_right)
    (hB.comm h.other_right) (hB.comm h.gate_right)
    (hB.comm_rpow L r (Or.inr (Finset.disjoint_union_right.2 ⟨hMx, h.left_right⟩)))
    (hB.comm_rpow L r (Or.inr (Finset.disjoint_union_right.2
      ⟨h.other_gate.mono_right hxe, h.other_right⟩)))
    (hB.comm_rpow L r (Or.inl Finset.subset_union_right))
    (hB.comm_rpow L r (Or.inr (Finset.disjoint_union_right.2 ⟨h.left_gate, h.left_right⟩)))
    (hB.comm_rpow L r (Or.inr (Finset.disjoint_union_right.2 ⟨h.other_gate, h.other_right⟩))) hC h1 hs

theorem mul_merged_nonneg (h : JoinedBlocks M D R T x y) (hB : IsBlockSystem av V) {L : ℝ} (hL : 0 < L) (r : ℝ) :
    0 ≤ shiftRpow L (V (M ∪ D ∪ R)) r * (av (M ∪ D) * av R) :=
  ((hB.comm_rpow L r (Or.inl Finset.subset_union_left)).mul_right
    (hB.comm_rpow L r (Or.inl Finset.subset_union_right))).mul_nonneg
    (shiftRpow_nonneg hL (hB.nonneg _) r)
    ((hB.proj _).mul (hB.proj _) (hB.comm h.union_right)).nonneg

variable [FiniteDimensional ℂ H]

/-- `Rqc.transport_of_averages` for the averages over blocks. -/
theorem transport_exponent_le (h : JoinedBlocks M D R T x y) (hB : IsBlockSystem av V) {L K w σ θ : ℝ} (hL : 0 < L)
    (hK : 1 ≤ K) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hgap : ‖av M * av D * av R * av {x, y} * (1 - av (M ∪ D) * av R)‖ ^ 2 ≤ 1 - w)
    (hpos : av (M ∪ D) * av R * shiftRpow L (V (M ∪ R)) σ *
      (av (M ∪ D) * av R) ≤ K • (shiftRpow L (V (M ∪ D ∪ R)) σ *
        (av (M ∪ D) * av R)))
    (hneg : av (M ∪ D) * av R * shiftRpow L (V (M ∪ R)) (-σ) *
      (av (M ∪ D) * av R) ≤ K • (shiftRpow L (V (M ∪ D ∪ R)) (-σ) *
        (av (M ∪ D) * av R)))
    (htarget : shiftRpow L (V (M ∪ D ∪ R)) σ * (av (M ∪ D) * av R) ≤
      K • (shiftRpow L (V (T ∪ R)) σ * h.splitAvg av))
    (hsplit : av {x, y} * (av M * av D * av R *
        shiftRpow L (V (M ∪ R)) σ) * av {x, y} ≤
      K • (shiftRpow L (V (T ∪ R)) σ * h.splitAvg av)) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    av {x, y} * (av M * av D * av R *
        shiftRpow L (V (M ∪ R)) (θ * σ)) * av {x, y} ≤
      (w + 40 * K ^ 4 * θ) •
          (shiftRpow L (V (M ∪ D ∪ R)) (θ * σ) * (av (M ∪ D) * av R)) +
        (1 - w + 40 * K ^ 4 * θ) •
          (shiftRpow L (V (T ∪ R)) (θ * σ) * h.splitAvg av) := by
  have hM' : M.erase x ⊆ M := Finset.erase_subset _ _
  have hD' : D.erase y ⊆ D := Finset.erase_subset _ _
  exact Rqc.transport_of_averages hL (hB.proj M) (hB.proj D)
    (hB.proj R) (hB.proj {x, y}) (hB.proj (M ∪ D))
    (hB.proj _) (hB.proj _) (hB.comm h.hMD) (hB.comm h.hMR)
    (hB.comm h.hDR) (hB.comm h.union_right) (hB.comm h.gate_right)
    (hB.comm h.left_gate) (hB.comm h.left_other) (hB.comm h.left_right)
    (hB.comm h.other_gate) (hB.comm h.other_right) (hB.comm (h.hMD.mono_left hM').symm)
    (hB.absorb Finset.subset_union_left) (hB.absorb Finset.subset_union_right)
    (hB.absorb h.gate_subset) (hB.absorb (hM'.trans Finset.subset_union_left))
    (hB.absorb (hD'.trans Finset.subset_union_right)) (hB.absorb hM')
    (hB.absorb hD') (hB.nonneg _) (hB.nonneg _) (hB.nonneg _)
    (hB.commAv (Or.inl Finset.subset_union_left))
    (hB.commAv (Or.inr (Finset.disjoint_union_right.2 ⟨h.hMD.symm, h.hDR⟩)))
    (hB.commAv (Or.inl Finset.subset_union_right))
    (hB.commV (Finset.union_subset_union_left Finset.subset_union_left))
    (hB.commAv (Or.inl Finset.subset_union_left))
    (hB.commAv (Or.inl Finset.subset_union_right))
    (hB.commAv (position_union h.left_right h.left_part))
    (hB.commAv (position_union h.gate_right h.gate_part))
    (hB.commAv (position_union h.other_right h.other_part))
    (hB.commAv (Or.inl Finset.subset_union_right)) hw0 hw1 hK
    hgap hpos hneg htarget hsplit h0 h1

/-- **Transport through a gate, for blocks.** `hsite` compares a block with one of its parts, `hforget` forgets all of a
block except one part, and `hgap` says that the gate merges the blocks `M` and `D` with weight at least `w`. -/
theorem transport_le (h : JoinedBlocks M D R T x y) (hB : IsBlockSystem av V) {L C₁ C₂ w : ℝ} (hL : 0 < L)
    (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hgap : ‖av M * av D * av R * av {x, y} * (1 - av (M ∪ D) * av R)‖ ^ 2 ≤ 1 - w)
    (hsite : ∀ {O S R : Finset (Fin n)}, S ⊆ O → S.Nonempty → Disjoint O R → ∀ r : ℝ, |r| ≤ 1 / 1024 →
      av O * av R * shiftRpow L (V (S ∪ R)) r * (av O * av R) ≤ C₁ • (shiftRpow L (V (O ∪ R)) r * (av O * av R)))
    (hforget : ∀ {O S R : Finset (Fin n)}, S ⊆ O → S.Nonempty → Disjoint O R → ∀ r : ℝ, |r| ≤ 1 / 1024 →
      shiftRpow L (V (O ∪ R)) r * (av O * av R) ≤
        C₂ • (shiftRpow L (V (S ∪ R)) r * (av (O \ S) * av S * av R)))
    {s : ℝ} (hs : |s| ≤ 1 / 1024) :
    av {x, y} * (av M * av D * av R * shiftRpow L (V (M ∪ R)) s) * av {x, y} ≤
      (w + 40960 * (C₁ * C₂) ^ 4 * |s|) • (shiftRpow L (V (M ∪ D ∪ R)) s * (av (M ∪ D) * av R)) +
        (1 - w + 40960 * (C₁ * C₂) ^ 4 * |s|) • (shiftRpow L (V (T ∪ R)) s * h.splitAvg av) := by
  have hC1 : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hC2 : 0 ≤ C₂ := zero_le_one.trans hC₂
  obtain ⟨K, hK⟩ : ∃ K, K = C₁ * C₂ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hK ▸ one_le_mul_of_one_le_of_one_le hC₁ hC₂
  have h1K : C₁ ≤ K := hK ▸ le_mul_of_one_le_right hC1 hC₂
  have h2K : C₂ ≤ K := hK ▸ le_mul_of_one_le_left hC2 hC₁
  rw [← hK]
  have hpos := fun (r : ℝ) (hr : |r| ≤ 1 / 1024) =>
    (hsite (O := M ∪ D) (S := M) Finset.subset_union_left ⟨x, h.hx⟩ h.union_right r hr).trans
      (smul_le_smul_of_nonneg_right h1K (h.mul_merged_nonneg hB hL r))
  have hsplit : ∀ r : ℝ, |r| ≤ 1 / 1024 → av {x, y} * (av M * av D * av R * shiftRpow L (V (M ∪ R)) r) * av {x, y} ≤
      K • (shiftRpow L (V (T ∪ R)) r * h.splitAvg av) := by
    intro r hr
    rcases h.hT with ⟨hTM, hT0⟩ | rfl
    · exact h.split_le_of_left hB hTM hL hC2 h2K (hforget (hTM ▸ Finset.erase_subset _ _) hT0 h.hMR r hr)
    · rw [hK]
      exact h.split_le_of_gate hB hL hC2
        (hforget (Finset.singleton_subset_iff.2 h.hx) (Finset.singleton_nonempty x) h.hMR r hr)
        (hsite (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (Finset.singleton_nonempty x)
          h.gate_right r hr)
  have key := fun (σ θ : ℝ) (hσ : |σ| ≤ 1 / 1024) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) =>
    h.transport_exponent_le hB hL hK1 hw0 hw1 hgap (hpos σ hσ) (hpos (-σ) ((abs_neg σ).trans_le hσ))
      (h.target_le hB hL hC2 h2K (hforget h.part_subset h.part_nonempty h.union_right σ hσ)) (hsplit σ hσ) h0 h1
  have hθ1 : |s| * 1024 ≤ 1 := by linarith only [hs]
  have hθ0 : 0 ≤ |s| * 1024 := mul_nonneg (abs_nonneg s) (by norm_num)
  have e1 : 40 * K ^ 4 * (|s| * 1024) = 40960 * K ^ 4 * |s| := by ring
  rcases le_total 0 s with hs0 | hs0
  · have h1 := key (1 / 1024) (|s| * 1024) (abs_of_pos (by norm_num)).le hθ0 hθ1
    have e2 : |s| * 1024 * (1 / 1024) = s := by
      rw [abs_of_nonneg hs0]
      ring
    rwa [e1, e2] at h1
  · have h1 := key (-(1 / 1024)) (|s| * 1024) (by rw [abs_neg, abs_of_pos (by norm_num)]) hθ0 hθ1
    have e2 : |s| * 1024 * (-(1 / 1024)) = s := by
      rw [abs_of_nonpos hs0]
      ring
    rwa [e1, e2] at h1

end JoinedBlocks

end StrongKDesign

end

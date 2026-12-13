import RqcLean.Entropy.FamilyPinch
import StrongKDesign.Witness.K1
import StrongKDesign.Witness.PosDrel
import StrongKDesign.Middle.ArbBlock

/-!
# Witness blocks of an order: the pinching cost and the per-leaf bound

For the single-log strong `k`-design theorem with random all-to-all gates (steps S3, S4, S6 and the leaf of S7 of
the plan). Fix an order `v : Fin n ≃ Fin n` of the sites, a number `N` of prefix positions and a block length
`m1`. The witness block `J_b = witBlock v N m1 b` is the set of the sites at the positions
`[N + b m1, N + (b + 1) m1)`; the blocks are pairwise disjoint and disjoint from the prefix `[0, N)`.
`witQ v N m1 M` is the family of the `M` projectors `Q_{J_b} = latQ J_b` ("no pair on `J_b`"), a family of
commuting orthogonal projections; `P = famPinch (witQ …)` is its pinching.

## Main results

* `witBlock`, `disjoint_witBlock`, `disjoint_prefix_witBlock`, `witQ`, `isProjFamily_witQ`: the blocks and the
  family of their projectors.
* `pinch_witQ_regionCE`, `famPinch_witQ_regionCE`: for a region `L` of the prefix, the pinching commutes with the
  mixed twirl of `L ∪ J_b`.
* **`Drel_latIndepCE_famPinch_le`** (step S6): for a region `L` of the prefix, in a sector `(r + 1, r' + 1)`,
  `D(Pρ‖F_L Pρ) ≤ (2/M) Σ_b D(ρ‖E_{L∪J_b} ρ) + 2 (p + p') |L| ln q · tr(badProj · ρ)`.
* `Drel_pinch_latQ_le_regionCE`, `Drel_pinch_latQ_pathSitesV_le`, **`Drel_famPinch_witQ_le`** (steps S3/S4):
  `D(ρ‖Pρ) ≤ ((12 k ℓ ln q + 3)/Δ + 4) Σ_b Σ_{path edges of J_b} D(ρ‖E_e ρ)` for blocks of `2 ≤ m1 ≤ 3ℓ` sites.
* `leafWitPos`, `leafWitEmb`, `mem_leafWit_iff`, `blockEdge_leafWitEmb`: the region `[a, c) ∪ J_b` as a path
  block, ordered as "`J_b`, then the positions `[a, c)`".
* **`Drel_regionCE_leafWit_le`**: Lemma 4.3 on that block. Its edges are the path edges of `J_b`, the junction
  (last position of `J_b`, position `a`) and the path edges of `[a, c)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## The witness blocks and their projectors -/

section Blocks

/-- The hi-family of an order: block `b` is the set of the sites at the positions
`[N + b m1, N + (b + 1) m1)`. -/
def witBlock (v : Fin n ≃ Fin n) (N m1 b : ℕ) : Finset (Fin n) :=
  pathSitesV v (N + b * m1) (N + (b + 1) * m1)

/-- Distinct witness blocks are disjoint. -/
theorem disjoint_witBlock (v : Fin n ≃ Fin n) (N m1 : ℕ) {b c : ℕ} (h : b ≠ c) :
    Disjoint (witBlock v N m1 b) (witBlock v N m1 c) := by
  unfold witBlock
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · exact disjoint_pathSitesV_pathSitesV v
      (Nat.add_le_add_left (Nat.mul_le_mul_right m1 (Nat.succ_le_of_lt h')) N)
  · exact (disjoint_pathSitesV_pathSitesV v
      (Nat.add_le_add_left (Nat.mul_le_mul_right m1 (Nat.succ_le_of_lt h')) N)).symm

/-- A region of the prefix `[0, N)` is disjoint from every witness block. -/
theorem disjoint_prefix_witBlock (v : Fin n ≃ Fin n) {N : ℕ} (m1 b : ℕ) {L : Finset (Fin n)}
    (hL : L ⊆ pathSitesV v 0 N) : Disjoint L (witBlock v N m1 b) :=
  Finset.disjoint_of_subset_left hL (disjoint_pathSitesV_pathSitesV v (Nat.le_add_right N (b * m1)))

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The projectors `Q_{J_b}`, `b < M`, of the witness blocks. -/
def witQ (v : Fin n ≃ Fin n) (N m1 M : ℕ) : Fin M → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  fun b => latQ p p' α (witBlock v N m1 b)

theorem witQ_apply (v : Fin n ≃ Fin n) (N m1 M : ℕ) (b : Fin M) :
    witQ (q := q) p p' α v N m1 M b = latQ p p' α (witBlock v N m1 b) :=
  rfl

/-- The projectors of the witness blocks are a family of commuting orthogonal projections. -/
theorem isProjFamily_witQ (v : Fin n ≃ Fin n) (N m1 M : ℕ) :
    IsProjFamily (witQ (q := q) p p' α v N m1 M) where
  herm b := conjTranspose_latQ p p' α (witBlock v N m1 b)
  idem b := latQ_mul_self p p' α (witBlock v N m1 b)
  comm b c := by
    show Commute (latQ (q := q) p p' α (witBlock v N m1 b)) (latQ p p' α (witBlock v N m1 c))
    by_cases hbc : b = c
    · subst hbc
      exact Commute.refl _
    · exact commute_latQ_of_disjoint (disjoint_witBlock v N m1 fun h => hbc (Fin.ext h))
        (actsOn_latQ p p' α (witBlock v N m1 b))

/-- For a region `L` of the prefix, the pinching by `Q_{J_c}` commutes with the mixed twirl of `L ∪ J_b`. -/
theorem pinch_witQ_regionCE (hq : 1 ≤ q) (v : Fin n ≃ Fin n) {N m1 M : ℕ} {L : Finset (Fin n)}
    (hL : L ⊆ pathSitesV v 0 N) (b c : Fin M) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    pinch (witQ p p' α v N m1 M c) (regionCE p p' α (L ∪ witBlock v N m1 b) X) =
      regionCE p p' α (L ∪ witBlock v N m1 b) (pinch (witQ p p' α v N m1 M c) X) := by
  by_cases hcb : c = b
  · have hsub : witBlock v N m1 b ⊆ L ∪ witBlock v N m1 b := Finset.subset_union_right
    rw [hcb, witQ_apply, pinch_latQ_regionCE p p' α hq hsub X, regionCE_pinch_latQ p p' α hq hsub X]
  · have hd : Disjoint (L ∪ witBlock v N m1 b) (witBlock v N m1 c) :=
      Finset.disjoint_union_left.2 ⟨disjoint_prefix_witBlock v m1 c hL,
        disjoint_witBlock v N m1 fun h => hcb (Fin.ext h.symm)⟩
    exact pinch_map_of_fixed (isCondExp_regionCE p p' α (L ∪ witBlock v N m1 b))
      (regionCE_latQ_of_disjoint p p' α hd) X

/-- For a region `L` of the prefix, the pinching by the family commutes with the mixed twirl of `L ∪ J_b`. -/
theorem famPinch_witQ_regionCE (hq : 1 ≤ q) (v : Fin n ≃ Fin n) {N m1 M : ℕ} {L : Finset (Fin n)}
    (hL : L ⊆ pathSitesV v 0 N) (b : Fin M) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    famPinch (witQ p p' α v N m1 M) (regionCE p p' α (L ∪ witBlock v N m1 b) X) =
      regionCE p p' α (L ∪ witBlock v N m1 b) (famPinch (witQ p p' α v N m1 M) X) :=
  (isProjFamily_witQ p p' α v N m1 M).famPinch_comm
    (fun c Y => pinch_witQ_regionCE p p' α hq v hL b c Y) X

end Blocks

/-! ## The per-leaf bound (step S6) -/

section LeafBound

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The witness lemma for the pinched state: the block of `Pρ` on which `J_b` carries no pair is as close to
its independent twirl on `L` as `ρ` is to its mixed twirl on `L ∪ J_b`. -/
theorem Drel_witQ_block_le (hq : 1 ≤ q) (v : Fin n ≃ Fin n) {N m1 M : ℕ} {L : Finset (Fin n)}
    (hL : L ⊆ pathSitesV v 0 N) (b : Fin M)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel
        (witQ (r + 1) (r' + 1) α v N m1 M b * famPinch (witQ (r + 1) (r' + 1) α v N m1 M) ρ *
          witQ (r + 1) (r' + 1) α v N m1 M b)
        (latIndepCE (r + 1) (r' + 1) α L
          (witQ (r + 1) (r' + 1) α v N m1 M b * famPinch (witQ (r + 1) (r' + 1) α v N m1 M) ρ *
            witQ (r + 1) (r' + 1) α v N m1 M b)) ≤
      Rqc.Drel ρ (regionCE (r + 1) (r' + 1) α (L ∪ witBlock v N m1 b) ρ) := by
  have hP := (isProjFamily_witQ (q := q) (r + 1) (r' + 1) α v N m1 M).isCondExp_famPinch
  have hE := isCondExp_regionCE (q := q) (r + 1) (r' + 1) α (L ∪ witBlock v N m1 b)
  have hσtr : (famPinch (witQ (r + 1) (r' + 1) α v N m1 M) ρ).trace.re = 1 := by
    rw [hP.trace]
    exact htr
  have h1 := Drel_witness_le hq (disjoint_prefix_witBlock v m1 b hL) (hP.posDef hρ) hσtr
  rw [← famPinch_witQ_regionCE (r + 1) (r' + 1) α hq v hL b ρ] at h1
  exact h1.trans (hP.Drel_le hρ (hE.posDef hρ))

/-- **The per-leaf bound (step S6).** For a region `L` of the prefix `[0, N)`, the pinching `P` by the `M ≥ 1`
witness blocks and a positive definite `ρ` of trace one in a sector `(r + 1, r' + 1)`:
`D(Pρ‖F_L Pρ) ≤ (2/M) Σ_b D(ρ‖E_{L∪J_b} ρ) + 2 (p + p') |L| ln q · tr(badProj · ρ)`. -/
theorem Drel_latIndepCE_famPinch_le (hq : 1 ≤ q) (v : Fin n ≃ Fin n) {N m1 M : ℕ} (hM : 0 < M)
    {L : Finset (Fin n)} (hL : L ⊆ pathSitesV v 0 N)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel (famPinch (witQ (r + 1) (r' + 1) α v N m1 M) ρ)
        (latIndepCE (r + 1) (r' + 1) α L (famPinch (witQ (r + 1) (r' + 1) α v N m1 M) ρ)) ≤
      2 / (M : ℝ) * ∑ b : Fin M, Rqc.Drel ρ (regionCE (r + 1) (r' + 1) α (L ∪ witBlock v N m1 b) ρ) +
        2 * ((r + 1 + (r' + 1) : ℕ) : ℝ) * (L.card : ℝ) * Real.log q *
          (badProj (witQ (r + 1) (r' + 1) α v N m1 M) * ρ).trace.re := by
  have hr1 : (1 : ℝ) ≤ ((q ^ L.card : ℕ) : ℝ) ^ (2 * (r + 1 + (r' + 1))) :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_pow L.card q hq)
  have hlog : Real.log (((q ^ L.card : ℕ) : ℝ) ^ (2 * (r + 1 + (r' + 1)))) =
      2 * ((r + 1 + (r' + 1) : ℕ) : ℝ) * (L.card : ℝ) * Real.log q := by
    rw [Real.log_pow, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  have key := (isProjFamily_witQ (q := q) (r + 1) (r' + 1) α v N m1 M).Drel_famPinch_le_witness hM
    (isCondExp_latIndepCE (r + 1) (r' + 1) α L)
    (fun b => latIndepCE_latQ_of_disjoint (r + 1) (r' + 1) α (disjoint_prefix_witBlock v m1 b hL)) hr1
    (fun X hX => posSemidef_smul_latIndepCE_sub L hX) hρ
    (fun b => Drel_witQ_block_le hq v hL b hρ htr)
  rw [hlog] at key
  exact key

end LeafBound

/-! ## The pinching cost (steps S3, S4) -/

section PinchCost

variable {k : ℕ} {Δ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The pinching by `Q_J` costs at most the mixed twirl of a region `S ⊇ J`:
`D(ρ‖pinch Q_J ρ) ≤ D(ρ‖E_S ρ)`. -/
theorem Drel_pinch_latQ_le_regionCE (hq : 1 ≤ q) {J S : Finset (Fin n)} (h : J ⊆ S)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (pinch (latQ p p' α J) ρ) ≤ Rqc.Drel ρ (regionCE p p' α S ρ) := by
  have hP := isCondExp_pinch (conjTranspose_latQ (q := q) p p' α J) (latQ_mul_self p p' α J)
  have hE := isCondExp_regionCE (q := q) p p' α S
  have hc := hP.Drel_chain' ρ (regionCE p p' α S ρ)
  rw [pinch_latQ_regionCE p p' α hq h ρ] at hc
  have hnn : 0 ≤ Rqc.Drel (pinch (latQ p p' α J) ρ) (regionCE p p' α S ρ) :=
    Rqc.Drel_nonneg (hP.posDef hρ).posSemidef (hE.posDef hρ) (by rw [hP.trace]; exact htr)
      (by rw [hE.trace]; exact htr)
  linarith

/-- The pinching by `Q_J` for `J` the positions `[a, c)` of `v`, `2 ≤ c − a ≤ 3ℓ`, against the path edges of
`J`. -/
theorem Drel_pinch_latQ_pathSitesV_le (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hpk : p + p' ≤ k)
    (v : Fin n ≃ Fin n) {a c ℓ : ℕ} (h2 : a + 2 ≤ c) (hc : c ≤ n) (hℓ : c - a ≤ 3 * ℓ)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (pinch (latQ p p' α (pathSitesV v a c)) ρ) ≤
      ((12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ + 4) *
        ∑ j ∈ Finset.Ico a (c - 1), vEdgeDrel p p' α v ρ j := by
  refine (Drel_pinch_latQ_le_regionCE p p' α hq (Finset.Subset.refl _) hρ htr).trans ?_
  rw [regionCE_pathSitesV_eq_blockTwirl p p' α v (show a ≤ c by omega) hc]
  have h := Drel_blockTwirl_vInterval_le p p' α v (k := k) (ℓ := ℓ) hq hΔ hgap hpk
    (show a + (c - a) ≤ n by omega) (by omega) hℓ hρ htr
  rw [show a + (c - a) - 1 = c - 1 by omega] at h
  exact h

/-- **The pinching cost (steps S3/S4).** For witness blocks of `2 ≤ m1 ≤ 3ℓ` sites inside the order
(`N + M m1 ≤ n`): `D(ρ‖Pρ) ≤ ((12 k ℓ ln q + 3)/Δ + 4) Σ_b Σ_{path edges of J_b} D(ρ‖E_e ρ)`. -/
theorem Drel_famPinch_witQ_le (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hpk : p + p' ≤ k)
    (v : Fin n ≃ Fin n) {N m1 M ℓ : ℕ} (hm1 : 2 ≤ m1) (hℓ : m1 ≤ 3 * ℓ) (hNM : N + M * m1 ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (famPinch (witQ p p' α v N m1 M) ρ) ≤
      ((12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ + 4) *
        ∑ b : Fin M, ∑ j ∈ Finset.Ico (N + (b : ℕ) * m1) (N + ((b : ℕ) + 1) * m1 - 1),
          vEdgeDrel p p' α v ρ j := by
  refine (IsProjFamily.Drel_famPinch_le_sum hρ (isProjFamily_witQ p p' α v N m1 M)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hsucc : ((b : ℕ) + 1) * m1 = (b : ℕ) * m1 + m1 := Nat.succ_mul b m1
  have hle : ((b : ℕ) + 1) * m1 ≤ M * m1 := Nat.mul_le_mul_right m1 (Nat.succ_le_of_lt b.2)
  exact Drel_pinch_latQ_pathSitesV_le p p' α (show 1 ≤ q by omega) hΔ hgap hpk v
    (show N + (b : ℕ) * m1 + 2 ≤ N + ((b : ℕ) + 1) * m1 by omega)
    (show N + ((b : ℕ) + 1) * m1 ≤ n by omega)
    (show N + ((b : ℕ) + 1) * m1 - (N + (b : ℕ) * m1) ≤ 3 * ℓ by omega) hρ htr

end PinchCost

/-! ## The block `J_b ∪ [a, c)` as a path block -/

section LeafBlock

/-- The position of the `j`-th site of the block "`J_b`, then `[a, c)`": the positions
`N + b m1, …, N + (b + 1) m1 − 1` for `j < m1`, then `a, a + 1, …`. -/
def leafWitPos (N m1 a b j : ℕ) : ℕ :=
  if j < m1 then N + b * m1 + j else a + (j - m1)

theorem leafWitPos_of_lt {N m1 a b j : ℕ} (h : j < m1) : leafWitPos N m1 a b j = N + b * m1 + j := by
  rw [leafWitPos, ite_eq_left h]

theorem leafWitPos_of_le {N m1 a b j : ℕ} (h : m1 ≤ j) : leafWitPos N m1 a b j = a + (j - m1) := by
  rw [leafWitPos, ite_eq_right (Nat.not_lt.mpr h)]

theorem leafWitPos_lt {N m1 a b c j : ℕ} (hc : c ≤ N) (hb : N + (b + 1) * m1 ≤ n) (hj : j < m1 + (c - a)) :
    leafWitPos N m1 a b j < n := by
  have hsucc : (b + 1) * m1 = b * m1 + m1 := Nat.succ_mul b m1
  by_cases h : j < m1
  · rw [leafWitPos_of_lt h]
    omega
  · rw [leafWitPos_of_le (Nat.le_of_not_lt h)]
    omega

theorem leafWitPos_inj {N m1 a b c j j' : ℕ} (hc : c ≤ N) (hj : j < m1 + (c - a)) (hj' : j' < m1 + (c - a))
    (h : leafWitPos N m1 a b j = leafWitPos N m1 a b j') : j = j' := by
  by_cases h1 : j < m1 <;> by_cases h2 : j' < m1
  · rw [leafWitPos_of_lt h1, leafWitPos_of_lt h2] at h
    omega
  · rw [leafWitPos_of_lt h1, leafWitPos_of_le (Nat.le_of_not_lt h2)] at h
    omega
  · rw [leafWitPos_of_le (Nat.le_of_not_lt h1), leafWitPos_of_lt h2] at h
    omega
  · rw [leafWitPos_of_le (Nat.le_of_not_lt h1), leafWitPos_of_le (Nat.le_of_not_lt h2)] at h
    omega

/-- The sum over the consecutive pairs of the block "`J_b`, then `[a, c)`" splits into the path edges of `J_b`,
the junction (last position of `J_b`, position `a`) and the path edges of `[a, c)`. -/
theorem sum_range_leafWitPos (g : ℕ → ℕ → ℝ) (N a b : ℕ) {m1 c : ℕ} (hm1 : 1 ≤ m1) (hac : a + 1 ≤ c) :
    ∑ i ∈ Finset.range (m1 + (c - a) - 1), g (leafWitPos N m1 a b i) (leafWitPos N m1 a b (i + 1)) =
      ∑ j ∈ Finset.Ico (N + b * m1) (N + (b + 1) * m1 - 1), g j (j + 1) + g (N + (b + 1) * m1 - 1) a +
        ∑ i ∈ Finset.Ico a (c - 1), g i (i + 1) := by
  have hsucc : (b + 1) * m1 = b * m1 + m1 := Nat.succ_mul b m1
  have hsplit : m1 + (c - a) - 1 = m1 - 1 + 1 + (c - a - 1) := by omega
  have h1 : ∑ x ∈ Finset.range (m1 - 1), g (leafWitPos N m1 a b x) (leafWitPos N m1 a b (x + 1)) =
      ∑ j ∈ Finset.Ico (N + b * m1) (N + (b + 1) * m1 - 1), g j (j + 1) := by
    rw [Finset.sum_Ico_eq_sum_range, show N + (b + 1) * m1 - 1 - (N + b * m1) = m1 - 1 by omega]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.1 hx
    have e1 : leafWitPos N m1 a b x = N + b * m1 + x := leafWitPos_of_lt (by omega)
    have e2 : leafWitPos N m1 a b (x + 1) = N + b * m1 + x + 1 := by
      have := leafWitPos_of_lt (N := N) (a := a) (b := b) (show x + 1 < m1 by omega)
      omega
    rw [e1, e2]
  have h2 : g (leafWitPos N m1 a b (m1 - 1)) (leafWitPos N m1 a b (m1 - 1 + 1)) =
      g (N + (b + 1) * m1 - 1) a := by
    have e1 : leafWitPos N m1 a b (m1 - 1) = N + (b + 1) * m1 - 1 := by
      have := leafWitPos_of_lt (N := N) (a := a) (b := b) (show m1 - 1 < m1 by omega)
      omega
    have e2 : leafWitPos N m1 a b (m1 - 1 + 1) = a := by
      have := leafWitPos_of_le (N := N) (a := a) (b := b) (show m1 ≤ m1 - 1 + 1 by omega)
      omega
    rw [e1, e2]
  have h3 : ∑ x ∈ Finset.range (c - a - 1),
        g (leafWitPos N m1 a b (m1 - 1 + 1 + x)) (leafWitPos N m1 a b (m1 - 1 + 1 + x + 1)) =
      ∑ i ∈ Finset.Ico a (c - 1), g i (i + 1) := by
    rw [Finset.sum_Ico_eq_sum_range, show c - 1 - a = c - a - 1 by omega]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : leafWitPos N m1 a b (m1 - 1 + 1 + x) = a + x := by
      have := leafWitPos_of_le (N := N) (a := a) (b := b) (show m1 ≤ m1 - 1 + 1 + x by omega)
      omega
    have e2 : leafWitPos N m1 a b (m1 - 1 + 1 + x + 1) = a + x + 1 := by
      have := leafWitPos_of_le (N := N) (a := a) (b := b) (show m1 ≤ m1 - 1 + 1 + x + 1 by omega)
      omega
    rw [e1, e2]
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ, h1, h2, h3]

/-- The block `J_b ∪ [a, c)` as a path block: first the positions of `J_b`, then the positions `[a, c)`
(`c ≤ N`, so the two parts are disjoint). -/
def leafWitEmb (v : Fin n ≃ Fin n) {N m1 c : ℕ} (a b : ℕ) (hc : c ≤ N) (hb : N + (b + 1) * m1 ≤ n) :
    Fin (m1 + (c - a)) ↪ Fin n :=
  ⟨fun j => v ⟨leafWitPos N m1 a b j, leafWitPos_lt hc hb j.2⟩, fun j j' hjj =>
    Fin.ext (leafWitPos_inj hc j.2 j'.2 (congrArg Fin.val (v.injective hjj)))⟩

/-- The position of the `j`-th site of the block. -/
theorem symm_leafWitEmb (v : Fin n ≃ Fin n) {N m1 c : ℕ} (a b : ℕ) (hc : c ≤ N)
    (hb : N + (b + 1) * m1 ≤ n) (j : Fin (m1 + (c - a))) :
    (v.symm (leafWitEmb v a b hc hb j)).1 = leafWitPos N m1 a b j :=
  congrArg Fin.val (v.symm_apply_apply ⟨leafWitPos N m1 a b j, leafWitPos_lt hc hb j.2⟩)

theorem leafWitEmb_eq_of_pos (v : Fin n ≃ Fin n) {N m1 c : ℕ} (a b : ℕ) (hc : c ≤ N)
    (hb : N + (b + 1) * m1 ≤ n) (j : Fin (m1 + (c - a))) (s : Fin n)
    (h : leafWitPos N m1 a b j = (v.symm s).1) : leafWitEmb v a b hc hb j = s := by
  have e : (⟨leafWitPos N m1 a b j, leafWitPos_lt hc hb j.2⟩ : Fin n) = v.symm s := Fin.ext h
  show v ⟨leafWitPos N m1 a b j, _⟩ = s
  rw [e, Equiv.apply_symm_apply]

/-- The sites of the block are the sites of `[a, c)` and of `J_b`. -/
theorem mem_leafWit_iff (v : Fin n ≃ Fin n) {N m1 c : ℕ} (a b : ℕ) (hc : c ≤ N) (hb : N + (b + 1) * m1 ≤ n)
    (s : Fin n) : s ∈ pathSitesV v a c ∪ witBlock v N m1 b ↔ ∃ j, leafWitEmb v a b hc hb j = s := by
  have hsucc : (b + 1) * m1 = b * m1 + m1 := Nat.succ_mul b m1
  unfold witBlock
  rw [Finset.mem_union, mem_pathSitesV_iff, mem_pathSitesV_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨⟨m1 + ((v.symm s).1 - a), by omega⟩, leafWitEmb_eq_of_pos v a b hc hb _ s ?_⟩
      show leafWitPos N m1 a b (m1 + ((v.symm s).1 - a)) = (v.symm s).1
      have := leafWitPos_of_le (N := N) (a := a) (b := b) (show m1 ≤ m1 + ((v.symm s).1 - a) by omega)
      omega
    · refine ⟨⟨(v.symm s).1 - (N + b * m1), by omega⟩, leafWitEmb_eq_of_pos v a b hc hb _ s ?_⟩
      show leafWitPos N m1 a b ((v.symm s).1 - (N + b * m1)) = (v.symm s).1
      have := leafWitPos_of_lt (N := N) (a := a) (b := b)
        (show (v.symm s).1 - (N + b * m1) < m1 by omega)
      omega
  · rintro ⟨j, rfl⟩
    rw [symm_leafWitEmb]
    have hj := j.2
    by_cases h : (j : ℕ) < m1
    · have := leafWitPos_of_lt (N := N) (a := a) (b := b) h
      omega
    · have := leafWitPos_of_le (N := N) (a := a) (b := b) (Nat.le_of_not_lt h)
      omega

/-- The block edges of the block "`J_b`, then `[a, c)`" are the pairs of consecutive positions of
`leafWitPos`. -/
theorem blockEdge_leafWitEmb (v : Fin n ≃ Fin n) {N m1 c : ℕ} (a b : ℕ) (hc : c ≤ N)
    (hb : N + (b + 1) * m1 ≤ n) (i : Fin (m1 + (c - a) - 1)) :
    blockEdge (leafWitEmb v a b hc hb) i =
      posEdgeN v (leafWitPos_lt hc hb (show (i : ℕ) < m1 + (c - a) by have := i.2; omega))
        (leafWitPos_lt hc hb (show (i : ℕ) + 1 < m1 + (c - a) by have := i.2; omega))
        (fun h => by
          have := leafWitPos_inj (j := (i : ℕ)) (j' := (i : ℕ) + 1) hc (by have := i.2; omega)
            (by have := i.2; omega) h
          omega) :=
  Subtype.ext rfl

variable {k : ℕ} {Δ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The relative entropy to the gate twirl of a block edge, as a `posDrelN`. -/
theorem Drel_gateCE_blockEdge_leafWitEmb (v : Fin n ≃ Fin n) {N m1 c : ℕ} (a b : ℕ) (hc : c ≤ N)
    (hb : N + (b + 1) * m1 ≤ n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (i : Fin (m1 + (c - a) - 1)) :
    Rqc.Drel ρ (gateCE p p' α (blockEdge (leafWitEmb v a b hc hb) i) ρ) =
      posDrelN p p' α v ρ (leafWitPos N m1 a b i) (leafWitPos N m1 a b ((i : ℕ) + 1)) := by
  rw [blockEdge_leafWitEmb]
  exact (posDrelN_of_lt p p' α v ρ _ _ _).symm

/-- **Lemma 4.3 on the block `J_b ∪ [a, c)`** (at most `3ℓ` sites, `c ≤ N`), in a sector with `p + p' ≥ 1`:
`D(ρ‖E_{[a,c) ∪ J_b} ρ) ≤ ((12 k ℓ ln q + 3)/Δ + 4) · (Σ_{path edges of J_b} + junction + Σ_{path edges of [a,c)})`,
where the junction is the pair (last position of `J_b`, position `a`). -/
theorem Drel_regionCE_leafWit_le (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {N m1 a c ℓ : ℕ} (b : ℕ) (hm1 : 1 ≤ m1) (h2 : a + 2 ≤ c)
    (hc : c ≤ N) (hb : N + (b + 1) * m1 ≤ n) (hℓ : m1 + (c - a) ≤ 3 * ℓ)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α (pathSitesV v a c ∪ witBlock v N m1 b) ρ) ≤
      ((12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ + 4) *
        (∑ j ∈ Finset.Ico (N + b * m1) (N + (b + 1) * m1 - 1), vEdgeDrel p p' α v ρ j +
          posDrelN p p' α v ρ (N + (b + 1) * m1 - 1) a +
          ∑ i ∈ Finset.Ico a (c - 1), vEdgeDrel p p' α v ρ i) := by
  have hS : ∑ i : Fin (m1 + (c - a) - 1),
        Rqc.Drel ρ (gateCE p p' α (blockEdge (leafWitEmb v a b hc hb) i) ρ) =
      ∑ j ∈ Finset.Ico (N + b * m1) (N + (b + 1) * m1 - 1), vEdgeDrel p p' α v ρ j +
        posDrelN p p' α v ρ (N + (b + 1) * m1 - 1) a +
        ∑ i ∈ Finset.Ico a (c - 1), vEdgeDrel p p' α v ρ i := by
    rw [Finset.sum_congr rfl fun i _ => Drel_gateCE_blockEdge_leafWitEmb p p' α v a b hc hb ρ i,
      Fin.sum_univ_eq_sum_range
        (fun i => posDrelN p p' α v ρ (leafWitPos N m1 a b i) (leafWitPos N m1 a b (i + 1))),
      sum_range_leafWitPos (posDrelN p p' α v ρ) N a b hm1 (show a + 1 ≤ c by omega)]
    simp only [vEdgeDrel_eq_posDrelN]
  rw [regionCE_eq_blockTwirl (leafWitEmb v a b hc hb) (mem_leafWit_iff v a b hc hb) p p' α, ← hS]
  exact Drel_blockTwirl_le_Kblk (leafWitEmb v a b hc hb) p p' α hq hΔ hgap hr hpk
    (show 2 ≤ m1 + (c - a) by omega) hℓ
    (fun i => (parRepA p p' α).comp (gateRep (blockEdge (leafWitEmb v a b hc hb) i))) (fun i u => rfl)
    hρ htr

end LeafBlock

end StrongKDesign

end

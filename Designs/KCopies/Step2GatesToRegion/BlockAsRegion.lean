import Designs.KCopies.Step3RegionsToAll.TwoRegions
import Designs.KCopies.Step2GatesToRegion.PathBlock
import Designs.Graphs.VirtualPath
import Designs.Constants.PairRecursion
import Designs.KCopies.Pairs.Sectors

/-!
# The region twirl of a block is the block twirl; index bound; counting blocks

Auxiliary facts for path blocks. `blockTwirl s` is the twirl over a Haar unitary on the sites `s(Fin b)` of a path
block, with the sites listed by `s`, and `regionCE B` the twirl over a Haar unitary on a set `B` of sites.
The first result identifies the two, so that bounds for path blocks (Eisert Lemma 4.3) and gluing of regions (Eisert
Lemma 4.4) can be combined.

## Main results

* **`regionCE_eq_blockTwirl`**: the region twirl over the sites `B = s(Fin b)` is the block twirl of `s`. For the
  intervals of an order of the sites see `regionCE_pathSitesV_eq_blockTwirl`
  (`Designs/KCopies/Step2GatesToRegion/VirtualPairs.lean`).
* `Drel_blockTwirl_le_index`: `D(ρ‖E_B ρ) ≤ 2 b (p + p') log q` for a density matrix `ρ ≻ 0`.
* `Drel_haarCE_le_index_n`: the same bound for the global twirl on `n` sites (Eisert (4.8)); `secLe_zero_zero`: the
  sector `(0, 0)`.
* `sum_blocks_le_two_mul`: a sum over the blocks of the sums over their edges is at most twice the edge sum.

The entropy bound for brickwork along the snake (Eisert Corollary 4.5) is in
`Misc/Designs/StrongKDesign/Brickwork/Middle/Cor45.lean`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## The region twirl of a block is the block twirl -/

section Bridge

variable {n b q : ℕ} (s : Fin b ↪ Fin n) {B : Finset (Fin n)} (hB : ∀ k, k ∈ B ↔ ∃ j, s j = k)
include hB

/-- The positions of the block `s` as the sites of the region `B = s(Fin b)`. -/
def blockSiteEquiv : Fin b ≃ ↥B :=
  Equiv.ofBijective (fun j => ⟨s j, (hB _).2 ⟨j, rfl⟩⟩)
    ⟨fun j j' h => s.injective (congrArg Subtype.val h), fun k => by
      obtain ⟨j, hj⟩ := (hB k.1).1 k.2
      exact ⟨j, Subtype.ext hj⟩⟩

/-- Block configurations as configurations of the region `B = s(Fin b)`. -/
def blockConfEquiv : Reg b q ≃ (↥B → Fin q) := Equiv.arrowCongr (blockSiteEquiv s hB) (Equiv.refl _)

theorem blockConfEquiv_symm_restrictB (z : Reg n q) :
    (blockConfEquiv (q := q) s hB).symm (restrictB B z) = fun j => z (s j) := rfl

theorem agreeOff_iff_outSite {x y : Reg n q} : AgreeOff B x y ↔ ∀ o : OutSite s, x o.1 = y o.1 :=
  ⟨fun h o => h o.1 fun hm => by
      obtain ⟨j, hj⟩ := (hB _).1 hm
      exact o.2 j hj,
    fun h k hk => h ⟨k, fun j hj => hk ((hB k).2 ⟨j, hj⟩)⟩⟩

/-- A block operator is the region operator of its reindexing. -/
theorem embedBlock_eq_embedRegion (U : Matrix (Reg b q) (Reg b q) ℂ) :
    embedBlock s U = embedRegion B (Matrix.reindex (blockConfEquiv s hB) (blockConfEquiv s hB) U) := by
  ext x y
  rw [embedBlock_apply']
  simp only [embedRegion, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    blockConfEquiv_symm_restrictB]
  by_cases h : AgreeOff B x y
  · rw [ite_eq_left ((agreeOff_iff_outSite s hB).1 h), ite_eq_left h, mul_one]
  · rw [ite_eq_right fun h' => h ((agreeOff_iff_outSite s hB).2 h'), ite_eq_right h, mul_zero]

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Region twirl and block twirl**: the region twirl over the sites `B = s(Fin b)` is the block twirl of `s`. -/
theorem regionCE_eq_blockTwirl : regionCE (q := q) p p' α B = blockTwirl s p p' α := by
  set e := blockConfEquiv (q := q) s hB
  refine LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range (haar (↥B → Fin q)) (haar (Reg b q)) ?_ ?_ X
  · intro u
    refine ⟨⟨Matrix.reindex e.symm e.symm (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ),
      Rqc.reindex_mem_unitary e.symm u.2⟩, ?_⟩
    show parRep p p' (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) = _
    have hre : Matrix.reindex e e (Matrix.reindex e.symm e.symm (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) = u := by
      ext i j
      simp
    rw [coe_blockRep, embedBlock_eq_embedRegion s hB]
    exact congrArg (fun M => parRep p p' (embedRegion B M) ⊗ₖ (1 : Matrix α α ℂ)) hre.symm
  · intro U
    refine ⟨⟨Matrix.reindex e e (U : Matrix (Reg b q) (Reg b q) ℂ), Rqc.reindex_mem_unitary e U.2⟩, ?_⟩
    rw [coe_blockRep, embedBlock_eq_embedRegion s hB]
    rfl

end Bridge

section BlockIndex

variable {n b q : ℕ} (s : Fin b ↪ Fin n) (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The block twirl is a conditional expectation of index at most `(q^{b(p+p')})²`:
`D(ρ‖E_B ρ) ≤ 2 b (p + p') log q` for a density matrix `ρ ≻ 0` (`q ≥ 1`). -/
theorem Drel_blockTwirl_le_index (hq : 1 ≤ q)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (blockTwirl s p p' α ρ) ≤ 2 * ((b * (p + p') : ℕ) : ℝ) * Real.log q := by
  have h1 := Rqc.Drel_groupTwirl_le_log (haar (Reg b q)) (blockRep s p p' α) hρ htr
  have h2 := twirlDim_blockRep_le (q := q) s p p' α
  refine h1.trans ?_
  have hR : Real.log (((q ^ (b * (p + p'))) ^ 2 : ℕ) : ℝ) = 2 * ((b * (p + p') : ℕ) : ℝ) * Real.log q := by
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [← hR]
  rcases Nat.eq_zero_or_pos (Rqc.twirlDim (blockRep (q := q) s p p' α)) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (pow_ne_zero _ (by omega))))
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast h2)

end BlockIndex

/-! ## Counting the blocks of an edge -/

/-- Each path edge lies in at most two blocks: for `f ≥ 0`,
`Σ_{i < m − 1} Σ_{tileStart i ≤ j < tileStart (i+2) − 1} f j ≤ 2 Σ_{j < n − 1} f j`. -/
theorem sum_blocks_le_two_mul (n ℓ : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ i ∈ Finset.range (n / ℓ - 1), ∑ j ∈ Finset.Ico (tileStart n ℓ i) (tileStart n ℓ (i + 2) - 1), f j ≤
      2 * ∑ j ∈ Finset.range (n - 1), f j := by
  have hin : ∀ i, ∑ j ∈ Finset.Ico (tileStart n ℓ i) (tileStart n ℓ (i + 2) - 1), f j =
      ∑ j ∈ Finset.range (n - 1),
        if tileStart n ℓ i ≤ j ∧ j + 1 < tileStart n ℓ (i + 2) then f j else 0 := by
    intro i
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    have := tileStart_le (n := n) (ℓ := ℓ) (i + 2)
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  simp_rw [hin]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (((Finset.range (n / ℓ - 1)).filter fun i =>
      tileStart n ℓ i ≤ j ∧ j + 1 < tileStart n ℓ (i + 2)).card : ℝ) ≤ 2 := by
    exact_mod_cast card_blocks_of_edge_le j
  exact mul_le_mul_of_nonneg_right hc (hf j)

/-! ## The index bound for all sites, and the sector without copies -/

section GlobalIndex

variable {n : ℕ} {q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Index bound (Eisert (4.8))** on `n` sites: `D(ρ‖E ρ) ≤ 2 n (p + p') log q`. -/
theorem Drel_haarCE_le_index_n (hq : 1 ≤ q) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤ 2 * ((n * (p + p') : ℕ) : ℝ) * Real.log q := by
  have hB : ∀ k : Fin n, k ∈ (Finset.univ : Finset (Fin n)) ↔
      ∃ j, vInterval (Equiv.refl (Fin n)) 0 n (by omega) j = k := fun k =>
    ⟨fun _ => ⟨⟨k.1, k.2⟩, Fin.ext (by simp [vInterval])⟩, fun _ => Finset.mem_univ k⟩
  rw [haarCE_eq_regionCE_univ, regionCE_eq_blockTwirl _ hB p p' α]
  exact Drel_blockTwirl_le_index _ p p' α hq hρ htr

end GlobalIndex

section NoCopies

variable {n q : ℕ}

/-- The sector `(0, 0)` is trivial: the global twirl acts as the identity, and `D(ρ‖Eρ) = 0`. -/
theorem secLe_zero_zero (hq : 1 ≤ q) (l : List (Edge n)) {t : ℝ} (ht : 0 ≤ t) : SecLe n q 0 0 l t := by
  intro α _ _ ρ hρ hpd
  refine (Drel_haarCE_le_index_n 0 0 α hq (posDef_chanList 0 0 α l hpd)
    (by rw [trace_chanList]; exact hρ.2)).trans ?_
  simp [ht]

end NoCopies

end StrongKDesign

end

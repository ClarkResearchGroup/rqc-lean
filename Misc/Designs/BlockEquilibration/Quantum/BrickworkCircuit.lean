import Misc.Designs.BlockEquilibration.BrickworkCircuitStatement
import Designs.TwoCopies.ConnectedBlocks.CircuitDesign
import Misc.Designs.BlockEquilibration.WallCost.Main

/-!
# Brickwork circuits: proof of the circuit form of Corollary 5.4(a)

## Main results

* `momentBetween_of_ratio`: two-sided bounds on the same-sector ratios of the reduced chain give the
  same bounds on the second moment of the circuit in the completely positive order, for every
  schedule that touches all sites.
* `brickworkCircuit : BrickworkCircuit`.
* `brickworkDesign : BrickworkDesign`.
-/

open Matrix
open scoped ComplexOrder

namespace BlockEquilibration

variable {n q : ℕ}

/-- Ratio bounds for the reduced chain give moment bounds for the circuit. -/
theorem momentBetween_of_ratio (hn : 1 ≤ n) (hq : 2 ≤ q) {S : List (Gate n)}
    (hcov : ∀ k, ∃ e ∈ S, k = e.fst ∨ k = e.snd) {a b : ℝ}
    (h : ∀ σ τ : Config n, parity σ = parity τ →
      a ≤ schedKernel (q : ℝ) S σ τ / sectorWeight (q : ℝ) τ ∧
      schedKernel (q : ℝ) S σ τ / sectorWeight (q : ℝ) τ ≤ b) :
    MomentBetween (q := q) S a b := by
  intro R _ _ X hX
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [circuitMoment_eq hq hcov, haarMoment_eq hn hq]
  have hlo : ∀ σ τ, 0 ≤ schedKernel (q : ℝ) S σ τ - a * sectorKernel (q : ℝ) σ τ := by
    intro σ τ
    unfold sectorKernel
    split_ifs with hp
    · have := (h σ τ hp).1
      rw [le_div_iff₀ (sectorWeight_pos hq' τ)] at this
      linarith only [this]
    · rw [sched_parity hq' S hp]
      simp
  have hup : ∀ σ τ, 0 ≤ b * sectorKernel (q : ℝ) σ τ - schedKernel (q : ℝ) S σ τ := by
    intro σ τ
    unfold sectorKernel
    split_ifs with hp
    · have := (h σ τ hp).2
      rw [div_le_iff₀ (sectorWeight_pos hq' τ)] at this
      linarith only [this]
    · rw [sched_parity hq' S hp]
      simp
  constructor
  · have e := mp_lin X 1 a (schedKernel (q : ℝ) S) (sectorKernel (q : ℝ))
    rw [Complex.ofReal_one, one_smul] at e
    rw [e]
    exact posSemidef_measurePrepare hq _ (fun σ τ => by simpa using hlo σ τ) hX
  · have e := mp_lin X b 1 (sectorKernel (q : ℝ)) (schedKernel (q : ℝ) S)
    rw [Complex.ofReal_one, one_smul] at e
    rw [e]
    exact posSemidef_measurePrepare hq _ (fun σ τ => by simpa using hup σ τ) hX

/-- The bounds of `MomentBetween` may be weakened. -/
theorem MomentBetween.mono (hn : 1 ≤ n) (hq : 2 ≤ q) {S : List (Gate n)} {a a' b b' : ℝ}
    (h : MomentBetween (q := q) S a b) (ha : a' ≤ a) (hb : b ≤ b') :
    MomentBetween (q := q) S a' b' := by
  intro R _ _ X hX
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hH : (haarMoment (n := n) (q := q) X).PosSemidef := by
    rw [haarMoment_eq hn hq]
    exact posSemidef_measurePrepare hq _ (sectorKernel_nonneg hq') hX
  have widen : ∀ r : ℝ, 0 ≤ r → ((r : ℂ) • haarMoment (n := n) (q := q) X).PosSemidef :=
    fun r hr => hH.smul (by exact_mod_cast hr)
  obtain ⟨h1, h2⟩ := h R X hX
  constructor
  · have e : circuitMoment (q := q) S X - (a' : ℂ) • haarMoment X =
        (circuitMoment (q := q) S X - (a : ℂ) • haarMoment X) +
          ((a - a' : ℝ) : ℂ) • haarMoment X := by
      rw [Complex.ofReal_sub]
      module
    rw [e]
    exact h1.add (widen _ (sub_nonneg.2 ha))
  · have e : (b' : ℂ) • haarMoment X - circuitMoment (q := q) S X =
        ((b : ℂ) • haarMoment X - circuitMoment (q := q) S X) +
          ((b' - b : ℝ) : ℂ) • haarMoment X := by
      rw [Complex.ofReal_sub]
      module
    rw [e]
    exact h2.add (widen _ (sub_nonneg.2 hb))

/-- A gate `(i, i+1)` belongs to the brickwork layer of the parity of `i`. -/
theorem exists_mem_brickLayer (i : ℕ) (hi : i + 1 < n) :
    ∃ e ∈ brickLayer n (i % 2), e.fst.val = i ∧ e.snd.val = i + 1 := by
  refine ⟨⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, fun hc => by simpa using congrArg Fin.val hc⟩, ?_, rfl, rfl⟩
  rw [brickLayer, List.mem_filterMap]
  refine ⟨⟨i, by omega⟩, List.mem_finRange _, ?_⟩
  rw [dite_eq_left ⟨(Nat.mod_mod i 2).symm, hi⟩]

/-- One period of brickwork on at least three sites already touches every site. -/
theorem covers_brickwork (hn : 3 ≤ n) {L : ℕ} (hL : 2 ≤ L) (k : Fin n) :
    ∃ e ∈ brickwork n L, k = e.fst ∨ k = e.snd := by
  have key : ∀ i, i + 1 < n → ∃ e ∈ brickwork n L, e.fst.val = i ∧ e.snd.val = i + 1 := by
    intro i hi
    obtain ⟨e, he, h⟩ := exists_mem_brickLayer i hi
    refine ⟨e, ?_, h⟩
    rw [brickwork, List.mem_flatten]
    exact ⟨_, List.mem_map.2 ⟨i % 2, List.mem_range.2 (by omega), rfl⟩, he⟩
  have hk := k.isLt
  by_cases h : k.val + 1 < n
  · obtain ⟨e, he, h1, -⟩ := key k.val h
    exact ⟨e, he, Or.inl (Fin.ext h1.symm)⟩
  · obtain ⟨e, he, -, h2⟩ := key (k.val - 1) (by omega)
    exact ⟨e, he, Or.inr (Fin.ext (by omega))⟩

/-- `0 ≤ δ`. -/
theorem brickDelta_nonneg (n : ℕ) {q : ℝ} (hq : 1 < q) (P K : ℕ) : 0 ≤ brickDelta n q P K := by
  have h0 : 0 ≤ theta q := by
    unfold theta
    have : 0 < q := by linarith only [hq]
    positivity
  have h1 : 1 ≤ (1 + theta q ^ K) ^ (n - 2) :=
    one_le_pow₀ (le_add_of_nonneg_right (pow_nonneg h0 K))
  exact mul_nonneg (sub_nonneg.2 h1) (pow_nonneg h0 _)

theorem brickworkCircuit : BrickworkCircuit := by
  intro n q P K hn hq hK hKP hδ
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  exact momentBetween_of_ratio (by omega) hq (covers_brickwork (by omega) (by omega))
    (brickworkRatio n q P K hn hq' hK hKP hδ)

theorem brickworkDesign : BrickworkDesign := by
  intro n q P K ε hn hq hK hKP hε hδ
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have h0 := brickDelta_nonneg n hq' P K
  have h1ε : 0 < 1 + ε := by linarith only [hε]
  have hmul : brickDelta n q P K * (1 + ε) ≤ ε := (le_div_iff₀ h1ε).1 hδ
  have hδε : brickDelta n q P K ≤ ε := by
    linarith only [hmul, mul_nonneg h0 hε.le]
  have hδ1 : brickDelta n q P K < 1 :=
    lt_of_le_of_lt hδ ((div_lt_one h1ε).2 (by linarith only))
  have hd : 0 < 1 - brickDelta n q P K := by linarith only [hδ1]
  refine (brickworkCircuit n q P K hn hq hK hKP hδ1).mono (by omega) hq (by linarith only [hδε]) ?_
  rw [div_le_iff₀ hd]
  linarith only [hmul]

end BlockEquilibration

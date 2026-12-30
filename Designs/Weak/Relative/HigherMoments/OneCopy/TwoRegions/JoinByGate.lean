import Designs.Weak.Relative.HigherMoments.OneCopy.OneGate
import Designs.Weak.Relative.HigherMoments.OneCopy.TwoRegions.Overlap

/-!
# One gate between two regions of low degree

Part D of the plan, Lemma M. This is the only fact about gates between different groups that the proofs for the star
and for windows of bounded depth use. After the average over a gate between two disjoint regions, low degree on each
region gives low degree on the union.

## Main results

* **`exists_norm_gate_between_le`**: if the Casimir operators of `R` and `S` are at most `τ` and `v`, then the part on
  which that of `R ∪ S` is larger than `w` has norm at most a power of `(1 + τ) (1 + v)^C₃ / (1 + w)` after the
  average over the gate. The gate may have either orientation, so the roles of `R` and `S` can be exchanged.
* **`exists_norm_gate_block_le`**: the case in which `S` is an averaged block. Here the power of `1 + τ` is one and
  there is no loss from `S`. This is the case for the star (Lemma A), and also when a gate of a window with bounded
  depth meets an averaged block.

**Proof idea.** Let `y ∈ S` be an end of the gate, and `R' = R ∪ {y}`. By `exists_norm_gate_leaving_le` the Casimir
operator of `R'` is small after the gate. The regions `R'` and `S` have the common site `y`, so
`exists_norm_overlap_le` applies. The threshold for `R'` is `(1 + τ) / √Z - 1` with `Z = (1 + τ) (1 + v)^C₃ / (1 + w)`, so
both facts give a power of `√Z`. The exponent depends on `q` because that of `exists_norm_gate_leaving_le` does.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsCLM)

/-- A gate between two disjoint regions leaves both of them. -/
theorem isConflict_of_between {n : ℕ} {R S : Finset (Fin n)} {e : Edge n} (hRS : Disjoint R S)
    (he : e.1.1 ∈ R ∧ e.1.2 ∈ S ∨ e.1.2 ∈ R ∧ e.1.1 ∈ S) : IsConflict R e := by
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, fun h => Finset.disjoint_left.1 hRS h h2⟩
  · exact Or.inr ⟨fun h => Finset.disjoint_left.1 hRS h h2, h1⟩

/-- An orthogonal projection has norm at most one. -/
theorem norm_le_one_of_isStarProjection {n q t : ℕ} {α : Type} [Fintype α]
    {Q : OpSpace n q t α →L[ℂ] OpSpace n q t α} (hQ : IsStarProjection Q) : ‖Q‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact Rqc.norm_apply_le_of_isStarProjection hQ x

/-- **A threshold in between.** Let `P`, `A`, `B`, `D` be contractions and `Q` any operator, for example a spectral
projection. Then `‖P A B D‖² ≤ 2 ‖P A (1 - Q)‖² + 2 ‖Q B D‖²`. -/
theorem norm_sq_mul_le_of_insert {n q t : ℕ} {α : Type} [Fintype α]
    {P A B D Q : OpSpace n q t α →L[ℂ] OpSpace n q t α} (hP : ‖P‖ ≤ 1) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hD : ‖D‖ ≤ 1) :
    ‖P * A * B * D‖ ^ 2 ≤ 2 * ‖P * A * (1 - Q)‖ ^ 2 + 2 * ‖Q * B * D‖ ^ 2 := by
  have h1 : P * A * B * D = P * A * (1 - Q) * (B * D) + P * A * (Q * B * D) := by
    noncomm_ring
  have hPA : ‖P * A‖ ≤ 1 := (norm_mul_le P A).trans (mul_le_one₀ hP (norm_nonneg _) hA)
  have hBD : ‖B * D‖ ≤ 1 := (norm_mul_le B D).trans (mul_le_one₀ hB (norm_nonneg _) hD)
  have h2 : ‖P * A * (1 - Q) * (B * D)‖ ≤ ‖P * A * (1 - Q)‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hBD)
  have h3 : ‖P * A * (Q * B * D)‖ ≤ ‖Q * B * D‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hPA)
  have h4 : ‖P * A * B * D‖ ≤ ‖P * A * (1 - Q)‖ + ‖Q * B * D‖ := by
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add h2 h3)
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  nlinarith only [h5, sq_nonneg (‖P * A * (1 - Q)‖ - ‖Q * B * D‖)]

/-- **One gate between two regions.** The exponent `C₃` is absolute, `C` and `c` depend on `q` only. -/
theorem exists_norm_gate_between_le : ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ q : ℕ, 2 ≤ q → ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ {n t : ℕ}
    (α : Type) [Fintype α] [DecidableEq α] {R S : Finset (Fin n)} {e : Edge n}, Disjoint R S →
      (e.1.1 ∈ R ∧ e.1.2 ∈ S ∨ e.1.2 ∈ R ∧ e.1.1 ∈ S) → ∀ τ v w : ℝ, 0 ≤ τ → 0 ≤ v → 0 ≤ w →
        ‖hsCLM (gateCE t 0 α e) * regionVLow q t α R τ * regionVLow q t α S v *
            (1 - regionVLow q t α (R ∪ S) w)‖ ^ 2 ≤ C * ((1 + τ) * (1 + v) ^ C₃ / (1 + w)) ^ c := by
  obtain ⟨C₃, c₂, hC₃, hc₂, hov⟩ := exists_norm_overlap_le
  refine ⟨C₃, hC₃, fun q hq => ?_⟩
  obtain ⟨C₂, hC₂, hov⟩ := hov q hq
  obtain ⟨C₁, c₁, hC₁, hc₁, hgate⟩ := exists_norm_gate_leaving_le hq
  have hc : 0 < min c₁ c₂ / 2 := half_pos (lt_min hc₁ hc₂)
  refine ⟨2 * C₁ + 2 * C₂, min c₁ c₂ / 2, by linarith only [hC₁, hC₂], hc,
    fun {n t} α _ _ {R S e} hRS he τ v w hτ hv hw => ?_⟩
  have hP : ‖hsCLM (gateCE (q := q) t 0 α e)‖ ≤ 1 :=
    norm_le_one_of_isStarProjection (Rqc.IsHSProjection.isStarProjection_hsCLM (isHSProjection_gateCE e))
  have hA := norm_le_one_of_isStarProjection (isStarProjection_regionVLow (q := q) (t := t) (α := α) R τ)
  have hB := norm_le_one_of_isStarProjection (isStarProjection_regionVLow (q := q) (t := t) (α := α) S v)
  have hD := norm_le_one_of_isStarProjection (isStarProjection_regionVLow (q := q) (t := t) (α := α) (R ∪ S) w).one_sub
  have h1τ : 0 < 1 + τ := by linarith only [hτ]
  have h1w : 0 < 1 + w := by linarith only [hw]
  have h1v : 0 < (1 + v) ^ C₃ := Real.rpow_pos_of_pos (by linarith only [hv]) _
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (1 + τ) * (1 + v) ^ C₃ / (1 + w) := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by
    rw [hZ]
    exact div_pos (mul_pos h1τ h1v) h1w
  rw [← hZ]
  rcases le_or_gt 1 Z with hZ1 | hZ1
  · -- the bound is trivial
    have h1 : ‖hsCLM (gateCE t 0 α e) * regionVLow q t α R τ * regionVLow q t α S v *
        (1 - regionVLow q t α (R ∪ S) w)‖ ≤ 1 :=
      (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans (mul_le_one₀
        ((norm_mul_le _ _).trans (mul_le_one₀ hP (norm_nonneg _) hA)) (norm_nonneg _) hB)) (norm_nonneg _) hD)
    have h2 : 1 ≤ Z ^ (min c₁ c₂ / 2) := Real.one_le_rpow hZ1 hc.le
    have h3 : 1 ≤ (2 * C₁ + 2 * C₂) * Z ^ (min c₁ c₂ / 2) := by nlinarith only [h2, hC₁, hC₂]
    exact (pow_le_one₀ (norm_nonneg _) h1).trans h3
  · -- the threshold for `R` and the other end of the gate
    obtain ⟨z, hz⟩ : ∃ z, z = Z ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
    have hz0 : 0 < z := by
      rw [hz]
      exact Real.rpow_pos_of_pos hZ0 _
    have hz1 : z ≤ 1 := by
      rw [hz]
      exact Real.rpow_le_one hZ0.le hZ1.le (by norm_num)
    have hzz : z * z = Z := by
      rw [hz, ← Real.rpow_add hZ0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hτ' : 0 ≤ (1 + τ) / z - 1 := by
      rw [sub_nonneg, le_div_iff₀ hz0, one_mul]
      linarith only [hz1, hτ]
    have hU : R ∪ {e.1.1, e.1.2} ∪ S = R ∪ S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((h | h | h) | h)
        · exact Or.inl h
        · rcases he with ⟨h1, -⟩ | ⟨-, h1⟩
          · exact Or.inl (h ▸ h1)
          · exact Or.inr (h ▸ h1)
        · rcases he with ⟨-, h1⟩ | ⟨h1, -⟩
          · exact Or.inr (h ▸ h1)
          · exact Or.inl (h ▸ h1)
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
    have hne : ((R ∪ {e.1.1, e.1.2}) ∩ S).Nonempty := by
      rcases he with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact ⟨e.1.2, Finset.mem_inter.2 ⟨Finset.mem_union_right _ (by simp), h1⟩⟩
      · exact ⟨e.1.1, Finset.mem_inter.2 ⟨Finset.mem_union_right _ (by simp), h1⟩⟩
    have h1 := hgate (t := t) α (isConflict_of_between hRS he) τ ((1 + τ) / z - 1) hτ hτ'
    have h2 := hov (t := t) α hne ((1 + τ) / z - 1) v w hτ' hv hw
    rw [hU] at h2
    have e1 : (1 + τ) / (1 + ((1 + τ) / z - 1)) = z := by
      rw [show 1 + ((1 + τ) / z - 1) = (1 + τ) / z by ring, div_div_cancel₀ h1τ.ne']
    have e2 : (1 + ((1 + τ) / z - 1)) * (1 + v) ^ C₃ / (1 + w) = z := by
      have : (1 + ((1 + τ) / z - 1)) * (1 + v) ^ C₃ / (1 + w) = Z / z := by
        rw [hZ]
        ring
      rw [this, ← hzz, mul_div_assoc, div_self hz0.ne', mul_one]
    rw [e1] at h1
    rw [e2] at h2
    have hpow : ∀ {c' : ℝ}, min c₁ c₂ ≤ c' → z ^ c' ≤ Z ^ (min c₁ c₂ / 2) := fun {c'} h => by
      refine (Real.rpow_le_rpow_of_exponent_ge hz0 hz1 h).trans_eq ?_
      rw [hz, ← Real.rpow_mul hZ0.le]
      congr 1
      ring
    have h3 := mul_le_mul_of_nonneg_left (hpow (min_le_left c₁ c₂)) (zero_le_one.trans hC₁)
    have h4 := mul_le_mul_of_nonneg_left (hpow (min_le_right c₁ c₂)) (zero_le_one.trans hC₂)
    have h5 := norm_sq_mul_le_of_insert (Q := regionVLow q t α (R ∪ {e.1.1, e.1.2}) ((1 + τ) / z - 1)) hP hA hB hD
    linarith only [h1, h2, h3, h4, h5]

/-- **One gate between a region and an averaged block.** -/
theorem exists_norm_gate_block_le (q : ℕ) (hq : 2 ≤ q) : ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ {n t : ℕ} (α : Type)
    [Fintype α] [DecidableEq α] {R S : Finset (Fin n)} {e : Edge n}, Disjoint R S →
      (e.1.1 ∈ R ∧ e.1.2 ∈ S ∨ e.1.2 ∈ R ∧ e.1.1 ∈ S) → ∀ τ w : ℝ, 0 ≤ τ → 0 ≤ w →
        ‖hsCLM (gateCE t 0 α e) * regionVLow q t α R τ * hsCLM (regionCE t 0 α S) *
            (1 - regionVLow q t α (R ∪ S) w)‖ ^ 2 ≤ C * ((1 + τ) / (1 + w)) ^ c := by
  obtain ⟨C₃, -, h⟩ := exists_norm_gate_between_le
  obtain ⟨C, c, hC, hc, h⟩ := h q hq
  refine ⟨C, c, hC, hc, fun {n t} α _ _ {R S e} hRS he τ w hτ hw => ?_⟩
  have h1 := h (t := t) α hRS he τ 0 w hτ le_rfl hw
  rwa [regionVLow_zero (q := q) (by omega) S, add_zero, Real.one_rpow, mul_one] at h1

end StrongKDesign

end

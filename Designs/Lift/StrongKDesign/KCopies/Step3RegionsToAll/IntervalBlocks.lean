import StrongKDesign.Tools.BellDefect.BlockGlue

/-!
# Gluing the twirls of overlapping interval blocks

The sites are listed in an order `v`. The blocks `[s M, ivHi s)`, `s < ivN`, have length between `2M` and `3M` and
overlap in `M` positions (`StrongKDesign/Tools/BellDefect/BlockGlue.lean`). `F_B = latIndepCE B` is the independent
twirl and `E = haarCE` the global twirl.

## Main results

* `Drel_latIndepCE_univ_le_blocks`: `D(σ‖F_univ σ) ≤ pfGamma · 3M · Σ_s D(σ‖F_{block s} σ)` for `32 pfW q k ≤ M`,
  `2 M ≤ n`.
* `Drel_haarCE_le_blocks`: the same bound for `D(σ‖E σ)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

section Glue

variable {n q k : ℕ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **Gluing of the independent twirl over the interval blocks**. -/
theorem Drel_latIndepCE_univ_le_blocks (hq : 2 ≤ q) (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {M : ℕ}
    (hM : 32 * pfW q k ≤ M) (hn : 2 * M ≤ n)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE p p' α Finset.univ σ) ≤ pfGamma * (3 * M) *
      ∑ s ∈ Finset.range (ivN n M),
        Rqc.Drel σ (latIndepCE p p' α (pathSitesV v (ivLo M s) (ivHi n M s)) σ) := by
  have hw5 : 5 ≤ pfW q k := le_max_left _ _
  have hM1 : 1 ≤ M := by omega
  set D : ℕ → ℝ := fun s => Rqc.Drel σ (latIndepCE p p' α (pathSitesV v (ivLo M s) (ivHi n M s)) σ)
    with hD
  have hDnn : ∀ s, 0 ≤ D s := fun s => by
    have hF := isCondExp_latIndepCE (n := n) (q := q) p p' α (pathSitesV v (ivLo M s) (ivHi n M s))
    exact Rqc.Drel_nonneg hσ.posSemidef (hF.posDef hσ) htr (by rw [hF.trace]; exact htr)
  set d : ℕ → ℝ := fun i => ∑ s ∈ Finset.range (ivN n M),
    if ivLo M s ≤ i ∧ i + 1 < ivHi n M s then D s else 0 with hd
  have hdnn : ∀ i, 0 ≤ d i := fun i =>
    Finset.sum_nonneg fun s _ => by split_ifs <;> [exact hDnn s; exact le_rfl]
  have hleaf : ∀ a c, a + 2 ≤ c → c ≤ n → c - a ≤ 32 * pfW q k →
      Rqc.Drel σ (latIndepCE p p' α (pathSitesV v a c) σ) ≤ 1 * ∑ i ∈ Finset.Ico a (c - 1), d i := by
    intro a c hac hcn hca
    obtain ⟨s, hs, hlo, hhi⟩ := exists_block_of_short hM1 hn (by omega : a < c) hcn (by omega)
    have h1 := Drel_latIndepCE_mono' (p := p) (p' := p') (α := α) (by omega : 1 ≤ q)
      (pathSitesV_subset v hlo hhi) hσ htr
    have h2 : D s ≤ ∑ i ∈ Finset.Ico a (c - 1), d i := by
      have ha : a ∈ Finset.Ico a (c - 1) := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
      have hda : D s ≤ d a := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun s => if ivLo M s ≤ a ∧ a + 1 < ivHi n M s
          then D s else 0) (fun s _ => by split_ifs <;> [exact hDnn s; exact le_rfl])
          (Finset.mem_range.2 hs))
        have hc : ivLo M s ≤ a ∧ a + 1 < ivHi n M s := ⟨hlo, by omega⟩
        simp [hc]
      exact hda.trans (Finset.single_le_sum (f := d) (fun i _ => hdnn i) ha)
    rw [one_mul]
    exact h1.trans h2
  have hmain := Drel_latIndepCE_prefix_le_pf (p := p) (p' := p') (α := α) hq hpk v
    (N := n) (by omega) le_rfl (K := 1) zero_le_one hdnn hσ htr hleaf
  rw [pathSitesV_zero_full] at hmain
  refine hmain.trans ?_
  rw [one_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  -- exchange the sums
  have hex : ∑ i ∈ Finset.Ico 0 (n - 1), d i =
      ∑ s ∈ Finset.range (ivN n M), D s *
        (((Finset.Ico 0 (n - 1)).filter fun i => ivLo M s ≤ i ∧ i + 1 < ivHi n M s).card : ℝ) := by
    simp only [hd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hex, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [Finset.mem_range] at hs
  have hcard : (((Finset.Ico 0 (n - 1)).filter fun i => ivLo M s ≤ i ∧ i + 1 < ivHi n M s).card : ℝ) ≤
      3 * M := by
    have hsub : ((Finset.Ico 0 (n - 1)).filter fun i => ivLo M s ≤ i ∧ i + 1 < ivHi n M s) ⊆
        Finset.Ico (ivLo M s) (ivHi n M s - 1) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Ico]
      omega
    have h4 := ivHi_sub_ivLo_lt hM1 hn hs
    have h5 : ((Finset.Ico (ivLo M s) (ivHi n M s - 1)).card : ℝ) ≤ 3 * M := by
      rw [Nat.card_Ico]
      exact_mod_cast (by omega : ivHi n M s - 1 - ivLo M s ≤ 3 * M)
    have h6 := Finset.card_le_card hsub
    exact (Nat.cast_le (α := ℝ).2 h6).trans h5
  calc D s * _ ≤ D s * (3 * M) := mul_le_mul_of_nonneg_left hcard (hDnn s)
    _ = 3 * M * D s := mul_comm _ _

/-- **Shared twirl against the interval blocks**: `D(σ‖Eσ) ≤ Γ · 3M · Σ_s D(σ‖F_{block s} σ)`. -/
theorem Drel_haarCE_le_blocks (hq : 2 ≤ q) (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {M : ℕ}
    (hM : 32 * pfW q k ≤ M) (hn : 2 * M ≤ n)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE p p' α σ) ≤ pfGamma * (3 * M) *
      ∑ s ∈ Finset.range (ivN n M),
        Rqc.Drel σ (latIndepCE p p' α (pathSitesV v (ivLo M s) (ivHi n M s)) σ) :=
  (Drel_haarCE_le_latIndepCE_univ p p' α hσ htr).trans (Drel_latIndepCE_univ_le_blocks hq hpk v hM hn hσ htr)

end Glue

end StrongKDesign

end

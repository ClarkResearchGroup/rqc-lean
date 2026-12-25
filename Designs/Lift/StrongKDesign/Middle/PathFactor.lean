import StrongKDesign.Middle.GluingLower
import StrongKDesign.Middle.ArbStatic
import StrongKDesign.Middle.ArbGluing
import StrongKDesign.Middle.VPathExists
import StrongKDesign.Middle.PathFactorStatement
import RqcLean.Entropy.Factorization.QuasiFactor
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform factorization of the relative entropy on a path and on a tree

Plan `Notes/plans/WEAK_RANDOM_EDGE_PROOF.md`, sections 3b and 3c (milestone M3). For a virtual order
`v : Fin n ≃ Fin n` of the sites, with `d_j = D(ρ‖E_{vEdge v j} ρ)`, every positive definite state `ρ` of trace 1
satisfies, in the ordinary sectors `p = 0 ∨ p' = 0` with `p + p' ≤ k`, given `PathGapGe q k Δ`, `Δ > 0`, `q ≥ 2`:

  `D(ρ‖E ρ) ≤ pfCpath q k Δ · Σ_{j < n − 1} d_j`,   `pfCpath = pfKleaf · e^{33/32}`,

with a constant independent of `n`.

Proof (bisection with averaged overlaps). Let `w₀ = pfW q k = max 5 ⌈log_q (896 k²)⌉`.
* Leaves: intervals of `2 ≤ L ≤ 32 w₀` positions, Lemma 4.3 with `ℓ = 11 w₀` (`Drel_blockTwirl_vInterval_le`, blocks
  of at most `3ℓ` sites, coefficient `(12 k (11 w₀) ln q + 3)/Δ + 4 ≤ pfKleaf`):
  `D_I ≤ pfKleaf Σ_{j ∈ I} d_j`, `pfKleaf = (32 k (8 w₀) ln q + 8)/Δ + 4`.
* Gluing: for consecutive `A, B, C` with `|B| = w ≥ w₀`, the two-sided gluing sandwich
  (`regionCE_glue_cpLe_two_sided`) and multiplicative quasi-factorization
  (`Rqc.IsCondExp.Drel_le_inv_qfConst_mul_add_of_cpLe`) give `D_{ABC} ≤ (1 + 112 k²/q^w)(D_{AB} + D_{BC})`.
* Stages: `N₀ = 32 w₀`, `N_{j+1} = 2 N_j + 1 − w_j − m_j` with overlap `w_j = w₀ + j` and `m_j = ⌊N_j/4⌋` split
  positions (`pfStage`). An interval of length `N_j < L ≤ N_{j+1}` is split at each of the `m_j` positions
  whose children have length `≤ N_j`; averaging over the positions, an edge is counted twice for at most `w_j`
  of them, so `D_I ≤ (1 + 112 k²/q^{w_j})(1 + w_j/m_j) M_j Σ_{j ∈ I} d_j`.
* The product of the factors is at most `exp Φ(0)`, `Φ(j) = (25/32)(4/5)^j + (1/4)(1/2)^j`, `Φ(0) = 33/32`
  (`pfPhi`): `112 k²/q^{w_j} ≤ (1/8)(1/2)^j` and `w_j/m_j ≤ (5/32)(4/5)^j`, the two terms of `Φ(j) − Φ(j + 1)`.

The averaging over split positions keeps the multiplicity of every edge bounded; a single split position per
interval would give a multiplicity of order `2^{log* n}`.

## Main definitions

* `pfKleaf`, `pfCpath = pfKleaf · pfGamma` (`pfW` and `pfGamma = e^{33/32}` are defined in the Statement file
  `StrongKDesign/Middle/PathFactorStatement.lean`); the stage lengths `pfStage` and the
  potential `pfPhi`;
* `subLocal`, `subLocalU`: a unitary on the sites of `R ⊆ R'` as a unitary on the sites of `R'`
  (`exists_regionRep_eq_of_subset` includes the case `q = 0`).

## Main results

* `pf_stage`, `pf_main`: the averaged bisection for abstract interval functions `f a c` (leaf and gluing bounds as
  hypotheses), with constant `K · e^{33/32}`;
* `regionCE_regionCE_of_subset`: `E_R E_{R'} = E_{R'}` for `R ⊆ R'`;
* `Drel_regionCE_pathSitesV_glue`: the multiplicative gluing step along `v`;
* **`Drel_haarCE_le_pfCpath_vEdgeSum`** (3c): `D(ρ‖Eρ) ≤ pfCpath q k Δ · vEdgeSum v ρ`, uniformly in `n`;
* **`Drel_haarCE_le_tree`** (3b): for a window `B` (connected gate graph),
  `D(ρ‖Eρ) ≤ 3 arbK4 · pfCpath · Σ_{m < |B|} D(ρ‖E_{B_m} ρ)` (the congestion of `VPath` is at most 2; the
  constant keeps the factor 3).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Constants -/

/-- The leaf constant: Lemma 4.3 on intervals of at most `32 w₀` sites, `(32 k (8 w₀) ln q + 8)/Δ + 4`. -/
def pfKleaf (q k : ℕ) (Δ : ℝ) : ℝ := (32 * (k : ℝ) * ((8 * pfW q k : ℕ) : ℝ) * Real.log q + 8) / Δ + 4

/-- The path constant `C_path = K_leaf · Γ`. -/
def pfCpath (q k : ℕ) (Δ : ℝ) : ℝ := pfKleaf q k Δ * pfGamma

theorem pfGamma_le : pfGamma ≤ 2.81 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 32) (by norm_num) (by norm_num)
  unfold pfGamma
  rw [show (33 / 32 : ℝ) = 1 + 1 / 32 by norm_num, Real.exp_add]
  calc Real.exp 1 * Real.exp (1 / 32) ≤ 2.7182818286 * (1 / (1 - 1 / 32)) :=
        mul_le_mul h1.le h2.le (Real.exp_pos _).le (by norm_num)
    _ ≤ 2.81 := by norm_num

theorem pfKleaf_ge_four (hq : 1 ≤ q) {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) : 4 ≤ pfKleaf q k Δ := by
  unfold pfKleaf
  have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have : 0 ≤ (32 * (k : ℝ) * ((8 * pfW q k : ℕ) : ℝ) * Real.log q + 8) / Δ := by positivity
  linarith

/-! ## Stages of the bisection -/

/-- The stage lengths: `N₀ = 32 w₀`, `N_{j+1} = 2 N_j + 1 − (w₀ + j) − ⌊N_j/4⌋`. -/
def pfStage (w0 : ℕ) : ℕ → ℕ
  | 0 => 32 * w0
  | j + 1 => 2 * pfStage w0 j + 1 - (w0 + j) - pfStage w0 j / 4

/-- The potential `Φ(j) = (25/32)(4/5)^j + (1/4)(1/2)^j`. -/
def pfPhi (j : ℕ) : ℝ := 25 / 32 * (4 / 5 : ℝ) ^ j + 1 / 4 * (1 / 2 : ℝ) ^ j

theorem pfPhi_zero : pfPhi 0 = 33 / 32 := by norm_num [pfPhi]

theorem pfPhi_nonneg (j : ℕ) : 0 ≤ pfPhi j := by unfold pfPhi; positivity

theorem pfPhi_sub_succ (j : ℕ) : pfPhi j - pfPhi (j + 1) = 5 / 32 * (4 / 5 : ℝ) ^ j + 1 / 8 * (1 / 2 : ℝ) ^ j := by
  unfold pfPhi; ring

/-- The stage invariant: `w₀ + j ≤ ⌊N_j/4⌋` and `N_j ≥ 32 w₀ (3/2)^j`. -/
theorem pfStage_inv {w0 : ℕ} (hw : 5 ≤ w0) (j : ℕ) :
    w0 + j ≤ pfStage w0 j / 4 ∧ 32 * (w0 : ℝ) * (3 / 2) ^ j ≤ (pfStage w0 j : ℝ) := by
  induction j with
  | zero => exact ⟨by simp only [pfStage]; omega, by simp [pfStage]⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    have hs : pfStage w0 (j + 1) = 2 * pfStage w0 j + 1 - (w0 + j) - pfStage w0 j / 4 := rfl
    have h3 : 3 * pfStage w0 j ≤ 2 * pfStage w0 (j + 1) := by rw [hs]; omega
    refine ⟨by rw [hs]; omega, ?_⟩
    have h3' : (3 : ℝ) * pfStage w0 j ≤ 2 * pfStage w0 (j + 1) := by exact_mod_cast h3
    rw [pow_succ]
    nlinarith

/-! ## Interval sums -/

/-- Two overlapping intervals: `S[a, s + w) + S[s, c) = S[a, c) + S[s, s + w)` for edge sums. -/
theorem sum_Ico_split_overlap (d : ℕ → ℝ) {a s w c : ℕ} (has : a ≤ s) (hw : 1 ≤ w) (hswc : s + w ≤ c) :
    ∑ i ∈ Finset.Ico a (s + w - 1), d i + ∑ i ∈ Finset.Ico s (c - 1), d i =
      ∑ i ∈ Finset.Ico a (c - 1), d i + ∑ i ∈ Finset.Ico s (s + w - 1), d i := by
  have h1 := Finset.sum_Ico_consecutive d has (show s ≤ s + w - 1 by omega)
  have h2 := Finset.sum_Ico_consecutive d (show s ≤ s + w - 1 by omega) (show s + w - 1 ≤ c - 1 by omega)
  have h3 := Finset.sum_Ico_consecutive d (show a ≤ s + w - 1 by omega) (show s + w - 1 ≤ c - 1 by omega)
  linarith

/-- The overlaps of `m` consecutive split positions count each edge at most `w` times. -/
theorem sum_overlap_le {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) {a c s0 m w : ℕ} (has : a ≤ s0)
    (hc : s0 + m + w ≤ c + 1) :
    ∑ t ∈ Finset.range m, ∑ i ∈ Finset.Ico (s0 + t) (s0 + t + w - 1), d i ≤
      (w : ℝ) * ∑ i ∈ Finset.Ico a (c - 1), d i := by
  have hS : 0 ≤ ∑ i ∈ Finset.Ico a (c - 1), d i := Finset.sum_nonneg fun i _ => hd i
  calc ∑ t ∈ Finset.range m, ∑ i ∈ Finset.Ico (s0 + t) (s0 + t + w - 1), d i
      = ∑ t ∈ Finset.range m, ∑ u ∈ Finset.range (w - 1), d (s0 + t + u) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_Ico_eq_sum_range, show s0 + t + w - 1 - (s0 + t) = w - 1 by omega]
    _ = ∑ u ∈ Finset.range (w - 1), ∑ t ∈ Finset.range m, d (s0 + t + u) := Finset.sum_comm
    _ ≤ ∑ _u ∈ Finset.range (w - 1), ∑ i ∈ Finset.Ico a (c - 1), d i := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [Finset.mem_range] at hu
        have e : ∑ t ∈ Finset.range m, d (s0 + t + u) = ∑ i ∈ Finset.Ico (s0 + u) (s0 + u + m), d i := by
          rw [Finset.sum_Ico_eq_sum_range, show s0 + u + m - (s0 + u) = m by omega]
          exact Finset.sum_congr rfl fun t _ => by rw [show s0 + t + u = s0 + u + t by omega]
        rw [e]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
          fun i _ _ => hd i
    _ = ((w - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.Ico a (c - 1), d i := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (w : ℝ) * ∑ i ∈ Finset.Ico a (c - 1), d i :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le w 1) hS

/-! ## The averaged bisection for abstract interval functions -/

section Abstract

variable {n w0 : ℕ} {K η0 : ℝ} {f : ℕ → ℕ → ℝ} {d : ℕ → ℝ}

/-- The factor of one stage: `(1 + η)(1 + w/m) ≤ exp (Φ(j) − Φ(j + 1))` for `η ≤ (1/8)(1/2)^j`,
`w = w₀ + j`, `m = ⌊N_j/4⌋`. -/
theorem pf_stage_factor (hw : 5 ≤ w0) {η : ℝ} (hη8 : η ≤ 1 / 8 * (1 / 2 : ℝ) ^ j) :
    (1 + η) * (1 + ((w0 + j : ℕ) : ℝ) / ((pfStage w0 j / 4 : ℕ) : ℝ)) ≤ Real.exp (pfPhi j - pfPhi (j + 1)) := by
  obtain ⟨hinv1, hinv2⟩ := pfStage_inv hw j
  set N := pfStage w0 j with hN
  set m := N / 4 with hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm5 : (N : ℝ) ≤ 5 * m := by exact_mod_cast (show N ≤ 5 * m by omega)
  have hbern : 1 + (j : ℝ) * (1 / 5) ≤ (6 / 5 : ℝ) ^ j := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 5 by norm_num) j
    norm_num at h ⊢
    linarith
  have hw0 : (5 : ℝ) ≤ w0 := by exact_mod_cast hw
  have hwc : ((w0 + j : ℕ) : ℝ) = w0 + j := by push_cast; ring
  have hw_le : ((w0 + j : ℕ) : ℝ) ≤ w0 * (6 / 5 : ℝ) ^ j := by
    rw [hwc]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have h65 : (6 / 5 : ℝ) ^ j = (4 / 5 : ℝ) ^ j * (3 / 2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  have h45 : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ j := by positivity
  have hπ : ((w0 + j : ℕ) : ℝ) / m ≤ 5 / 32 * (4 / 5 : ℝ) ^ j := by
    rw [div_le_iff₀ hm_pos]
    calc ((w0 + j : ℕ) : ℝ) ≤ w0 * (6 / 5 : ℝ) ^ j := hw_le
      _ = (4 / 5 : ℝ) ^ j * (32 * w0 * (3 / 2 : ℝ) ^ j) / 32 := by rw [h65]; ring
      _ ≤ (4 / 5 : ℝ) ^ j * N / 32 := by gcongr
      _ ≤ (4 / 5 : ℝ) ^ j * (5 * m) / 32 := by gcongr
      _ = 5 / 32 * (4 / 5 : ℝ) ^ j * m := by ring
  have hπ0 : 0 ≤ ((w0 + j : ℕ) : ℝ) / m := by positivity
  rw [pfPhi_sub_succ]
  calc (1 + η) * (1 + ((w0 + j : ℕ) : ℝ) / m) ≤ Real.exp η * Real.exp (((w0 + j : ℕ) : ℝ) / m) := by
        have h1 := Real.add_one_le_exp η
        have h2 := Real.add_one_le_exp (((w0 + j : ℕ) : ℝ) / m)
        rw [add_comm 1 η, add_comm 1 (((w0 + j : ℕ) : ℝ) / m)]
        exact mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (η + ((w0 + j : ℕ) : ℝ) / m) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- **The averaged bisection, stage form.** Leaf bound on intervals of `2 ≤ L ≤ 32 w₀` positions with constant `K`,
and the gluing bound `f a c ≤ (1 + η₀ 2^{−(w − w₀)}) (f a (s + w) + f s c)` for overlaps `w ≥ w₀`
(`η₀ ≤ 1/8`). Then every interval of length at most `N_j` satisfies
`f a c ≤ K e^{Φ(0) − Φ(j)} Σ_{a ≤ i < c − 1} d i`. -/
theorem pf_stage (hw : 5 ≤ w0) (hK : 0 ≤ K) (hη0 : 0 ≤ η0) (hη8 : η0 ≤ 1 / 8) (hd : ∀ i, 0 ≤ d i)
    (hleaf : ∀ a c, a + 2 ≤ c → c ≤ n → c - a ≤ 32 * w0 → f a c ≤ K * ∑ i ∈ Finset.Ico a (c - 1), d i)
    (hglue : ∀ a s w c, a ≤ s → s + w ≤ c → c ≤ n → w0 ≤ w →
      f a c ≤ (1 + η0 * (1 / 2 : ℝ) ^ (w - w0)) * (f a (s + w) + f s c)) (j : ℕ) :
    ∀ a c, a + 2 ≤ c → c ≤ n → c - a ≤ pfStage w0 j →
      f a c ≤ K * Real.exp (pfPhi 0 - pfPhi j) * ∑ i ∈ Finset.Ico a (c - 1), d i := by
  induction j with
  | zero =>
    intro a c h2 hc hL
    rw [sub_self, Real.exp_zero, mul_one]
    exact hleaf a c h2 hc hL
  | succ j ih =>
    intro a c h2 hc hL
    obtain ⟨hinv1, -⟩ := pfStage_inv hw j
    have hS : 0 ≤ ∑ i ∈ Finset.Ico a (c - 1), d i := Finset.sum_nonneg fun i _ => hd i
    have hexp : Real.exp (pfPhi 0 - pfPhi j) * Real.exp (pfPhi j - pfPhi (j + 1)) =
        Real.exp (pfPhi 0 - pfPhi (j + 1)) := by rw [← Real.exp_add]; ring_nf
    have hstep0 : 0 ≤ pfPhi j - pfPhi (j + 1) := by rw [pfPhi_sub_succ]; positivity
    set M := K * Real.exp (pfPhi 0 - pfPhi j) with hM
    have hM0 : 0 ≤ M := mul_nonneg hK (Real.exp_pos _).le
    have hMle : M ≤ K * Real.exp (pfPhi 0 - pfPhi (j + 1)) := by
      rw [← hexp, ← mul_assoc]
      exact le_mul_of_one_le_right hM0 (Real.one_le_exp hstep0)
    set N := pfStage w0 j with hN
    by_cases hsmall : c - a ≤ N
    · exact (ih a c h2 hc hsmall).trans (mul_le_mul_of_nonneg_right hMle hS)
    rw [not_le] at hsmall
    have hNs : pfStage w0 (j + 1) = 2 * N + 1 - (w0 + j) - N / 4 := rfl
    set m := N / 4 with hm
    set w := w0 + j with hwdef
    set η := η0 * (1 / 2 : ℝ) ^ j
    set S := ∑ i ∈ Finset.Ico a (c - 1), d i with hSdef
    -- the bound at each split position `s = c − N + t`, `t < m`
    have hpos : ∀ t ∈ Finset.range m,
        f a c ≤ (1 + η) * M * (S + ∑ i ∈ Finset.Ico (c - N + t) (c - N + t + w - 1), d i) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have hg := hglue a (c - N + t) w c (by omega) (by omega) hc (by omega)
      rw [show w - w0 = j by omega] at hg
      have h1 := ih a (c - N + t + w) (by omega) (by omega) (by omega)
      have h2' := ih (c - N + t) c (by omega) hc (by omega)
      have hsplit := sum_Ico_split_overlap d (show a ≤ c - N + t by omega) (show 1 ≤ w by omega)
        (show c - N + t + w ≤ c by omega)
      have hη1 : 0 ≤ 1 + η := by positivity
      calc f a c ≤ (1 + η) * (f a (c - N + t + w) + f (c - N + t) c) := hg
        _ ≤ (1 + η) * (M * ∑ i ∈ Finset.Ico a (c - N + t + w - 1), d i +
              M * ∑ i ∈ Finset.Ico (c - N + t) (c - 1), d i) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2') hη1
        _ = (1 + η) * M * (S + ∑ i ∈ Finset.Ico (c - N + t) (c - N + t + w - 1), d i) := by
            rw [← mul_add, hsplit]; ring
    have hsum : (m : ℝ) * f a c ≤ (1 + η) * M *
        ((m : ℝ) * S + ∑ t ∈ Finset.range m, ∑ i ∈ Finset.Ico (c - N + t) (c - N + t + w - 1), d i) := by
      calc (m : ℝ) * f a c = ∑ _t ∈ Finset.range m, f a c := by simp
        _ ≤ ∑ t ∈ Finset.range m,
              (1 + η) * M * (S + ∑ i ∈ Finset.Ico (c - N + t) (c - N + t + w - 1), d i) :=
            Finset.sum_le_sum hpos
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
    have hover := sum_overlap_le hd (a := a) (c := c) (s0 := c - N) (m := m) (w := w) (by omega) (by omega)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hcoef : 0 ≤ (1 + η) * M := mul_nonneg (by positivity) hM0
    have hkey : f a c ≤ (1 + η) * (1 + (w : ℝ) / m) * M * S := by
      rw [← mul_le_mul_iff_of_pos_left hm_pos]
      calc (m : ℝ) * f a c ≤ _ := hsum
        _ ≤ (1 + η) * M * ((m : ℝ) * S + (w : ℝ) * S) := by gcongr
        _ = (m : ℝ) * ((1 + η) * (1 + (w : ℝ) / m) * M * S) := by field_simp
    have hfac := pf_stage_factor hw (mul_le_mul_of_nonneg_right hη8 (by positivity) : η ≤ _)
    calc f a c ≤ (1 + η) * (1 + (w : ℝ) / m) * M * S := hkey
      _ ≤ Real.exp (pfPhi j - pfPhi (j + 1)) * M * S := by gcongr
      _ = K * Real.exp (pfPhi 0 - pfPhi (j + 1)) * S := by rw [← hexp, hM]; ring

/-- **The averaged bisection**: under the hypotheses of `pf_stage`, `f 0 n ≤ K e^{33/32} Σ_{i < n − 1} d i`. -/
theorem pf_main (hw : 5 ≤ w0) (hK : 0 ≤ K) (hη0 : 0 ≤ η0) (hη8 : η0 ≤ 1 / 8) (hd : ∀ i, 0 ≤ d i)
    (hleaf : ∀ a c, a + 2 ≤ c → c ≤ n → c - a ≤ 32 * w0 → f a c ≤ K * ∑ i ∈ Finset.Ico a (c - 1), d i)
    (hglue : ∀ a s w c, a ≤ s → s + w ≤ c → c ≤ n → w0 ≤ w →
      f a c ≤ (1 + η0 * (1 / 2 : ℝ) ^ (w - w0)) * (f a (s + w) + f s c)) (hn : 2 ≤ n) :
    f 0 n ≤ K * pfGamma * ∑ i ∈ Finset.Ico 0 (n - 1), d i := by
  obtain ⟨hinv, -⟩ := pfStage_inv hw n
  have h := pf_stage hw hK hη0 hη8 hd hleaf hglue n 0 n (by omega) le_rfl (by omega)
  have hS : 0 ≤ ∑ i ∈ Finset.Ico 0 (n - 1), d i := Finset.sum_nonneg fun i _ => hd i
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK) hS)
  rw [pfGamma, ← pfPhi_zero]
  exact Real.exp_le_exp.2 (by linarith [pfPhi_nonneg n])

end Abstract

/-! ## Nesting of region twirls -/

section Nest

variable {n q : ℕ}

/-- A matrix on the sites of `R ⊆ R'` as a matrix on the sites of `R'` (identity on `R' \ R`). -/
def subLocal {R R' : Finset (Fin n)} (h : R ⊆ R') (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) :
    Matrix (↥R' → Fin q) (↥R' → Fin q) ℂ :=
  Matrix.of fun a b => if ∀ k : ↥R', (k : Fin n) ∉ R → a k = b k then
    u (fun k => a ⟨k, h k.2⟩) (fun k => b ⟨k, h k.2⟩) else 0

theorem embedRegion_subLocal {R R' : Finset (Fin n)} (h : R ⊆ R') (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) :
    embedRegion R' (subLocal h u) = embedRegion R u := by
  ext x y
  simp only [embedRegion, subLocal, Matrix.of_apply]
  have hiff : (AgreeOff R' x y ∧ ∀ k : ↥R', (k : Fin n) ∉ R → restrictB R' x k = restrictB R' y k) ↔
      AgreeOff R x y := by
    refine ⟨fun ⟨hA, hB⟩ k hk => ?_, fun hR => ⟨fun k hk => hR k fun h' => hk (h h'), fun k hk => hR k hk⟩⟩
    by_cases hk' : k ∈ R'
    · exact hB ⟨k, hk'⟩ hk
    · exact hA k hk'
  by_cases hA : AgreeOff R' x y
  · rw [ite_eq_left hA]
    by_cases hB : ∀ k : ↥R', (k : Fin n) ∉ R → restrictB R' x k = restrictB R' y k
    · rw [ite_eq_left hB, ite_eq_left (hiff.1 ⟨hA, hB⟩)]
      rfl
    · rw [ite_eq_right hB, ite_eq_right fun h' => hB (hiff.2 h').2]
  · rw [ite_eq_right hA, ite_eq_right fun h' => hA (hiff.2 h').1]

theorem subLocal_mem (hq : 1 ≤ q) {R R' : Finset (Fin n)} (h : R ⊆ R')
    {u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ} (hu : u ∈ unitaryGroup (↥R → Fin q) ℂ) :
    subLocal h u ∈ unitaryGroup (↥R' → Fin q) ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_mul_conjTranspose]
  have hR : embedRegion R' (subLocal h u * (subLocal h u)ᴴ) = embedRegion R' 1 := by
    rw [← embedRegion_mul, ← conjTranspose_embedRegion, embedRegion_subLocal, conjTranspose_embedRegion,
      embedRegion_mul, Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hu, embedRegion_one, embedRegion_one]
  ext a b
  have h' := congrArg (fun M => M (extendB R' (fun _ => (⟨0, hq⟩ : Fin q)) a)
    (extendB R' (fun _ => (⟨0, hq⟩ : Fin q)) b)) hR
  simp only [embedRegion_apply_extendB] at h'
  exact h'

/-- A unitary on the sites of `R ⊆ R'` as a unitary on the sites of `R'`. -/
def subLocalU (hq : 1 ≤ q) {R R' : Finset (Fin n)} (h : R ⊆ R') (u : UG (↥R → Fin q)) : UG (↥R' → Fin q) :=
  ⟨subLocal h (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ), subLocal_mem hq h u.2⟩

theorem regionRep_subLocalU (hq : 1 ≤ q) {R R' : Finset (Fin n)} (h : R ⊆ R') (u : UG (↥R → Fin q)) :
    regionRep R' (subLocalU hq h u) = regionRep R u :=
  Subtype.ext (embedRegion_subLocal h (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ))

/-- A unitary on the sites of `S ⊆ T` is a unitary on the sites of `T`, for every `q`. -/
theorem exists_regionRep_eq_of_subset {S T : Finset (Fin n)} (hST : S ⊆ T) (u : UG (↥S → Fin q)) :
    ∃ v : UG (↥T → Fin q), regionRep T v = regionRep S u := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases T.eq_empty_or_nonempty with rfl | ⟨i, _⟩
    · obtain rfl := Finset.subset_empty.1 hST
      exact ⟨u, rfl⟩
    · have : IsEmpty (Reg n 0) := ⟨fun x => (x i).elim0⟩
      exact ⟨1, Subtype.ext (Subsingleton.elim _ _)⟩
  · exact ⟨subLocalU hq hST u, regionRep_subLocalU hq hST u⟩

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Nesting of region twirls**: for `R ⊆ R'`, `E_R ∘ E_{R'} = E_{R'}`. -/
theorem regionCE_regionCE_of_subset (hq : 1 ≤ q) {R R' : Finset (Fin n)} (h : R ⊆ R')
    (Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    regionCE p p' α R (regionCE p p' α R' Y) = regionCE p p' α R' Y := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  have h' := Rqc.inRepCommutant_groupTwirl (haar (↥R' → Fin q)) ((parRepA p p' α).comp (regionRep R')) Y
    (subLocalU hq h u)
  have e' : ((parRepA p p' α).comp (regionRep R') (subLocalU hq h u) :
      Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      ((parRepA p p' α).comp (regionRep R) u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) := by
    simp only [ContinuousMonoidHom.comp_toFun, regionRep_subLocalU]
  rw [e'] at h'
  exact h'

end Nest

/-! ## The gluing step and the leaves along a virtual order -/

section Virtual

variable {n q k : ℕ} {Δ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The gluing error `δ = exp (4 r²/q^w) − 1` for `r ≤ k`, `896 k² ≤ q^w`: `0 ≤ δ < 1/7`, `κ(δ) > 0` and
`κ(δ)⁻¹ ≤ 1 + 112 k²/q^w`. -/
theorem inv_qfConst_glue_le (hq : 1 ≤ q) {r : ℕ} (hr : r ≤ k) {w : ℕ} (hw : 896 * k ^ 2 ≤ q ^ w) :
    0 ≤ Real.exp (4 * (r : ℝ) ^ 2 / (q : ℝ) ^ w) - 1 ∧ Real.exp (4 * (r : ℝ) ^ 2 / (q : ℝ) ^ w) - 1 < 1 / 7 ∧
      0 < Rqc.qfConst (Real.exp (4 * (r : ℝ) ^ 2 / (q : ℝ) ^ w) - 1) ∧
      (Rqc.qfConst (Real.exp (4 * (r : ℝ) ^ 2 / (q : ℝ) ^ w) - 1))⁻¹ ≤ 1 + 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w := by
  have hqw : (896 : ℝ) * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ w := by exact_mod_cast hw
  have hqpos : (0 : ℝ) < (q : ℝ) ^ w := pow_pos (by exact_mod_cast (show 0 < q by omega)) w
  have hr2 : (r : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg r) (by exact_mod_cast hr) 2
  set x : ℝ := 4 * (r : ℝ) ^ 2 / (q : ℝ) ^ w with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 224 := by
    rw [hx, div_le_iff₀ hqpos]
    linarith
  have hδ0 : 0 ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hδx : Real.exp x - 1 ≤ 2 * x := by
    have h := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg hx0]; linarith)
    rw [abs_of_nonneg hx0] at h
    exact (le_abs_self _).trans h
  set δ := Real.exp x - 1 with hδ
  have hκ := Rqc.one_sub_seven_mul_le_qfConst hδ0 (by linarith)
  have hκpos : 0 < Rqc.qfConst δ := by linarith
  refine ⟨hδ0, by linarith, hκpos, ?_⟩
  have h14 : (Rqc.qfConst δ)⁻¹ ≤ 1 + 14 * δ := by
    rw [inv_eq_one_div, div_le_iff₀ hκpos]
    nlinarith [mul_le_mul_of_nonneg_left hκ (show 0 ≤ 1 + 14 * δ by linarith), mul_nonneg hδ0 hδ0]
  have h28 : 28 * x ≤ 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w := by
    rw [hx, show 28 * (4 * (r : ℝ) ^ 2 / (q : ℝ) ^ w) = 112 * (r : ℝ) ^ 2 / (q : ℝ) ^ w by ring]
    exact div_le_div_of_nonneg_right (by linarith) hqpos.le
  linarith

/-- **The multiplicative gluing step along `v`.** For `a ≤ s`, `s + w ≤ c ≤ n`, `896 k² ≤ q^w`, the ordinary
sectors and `p + p' ≤ k`: `D_{[a,c)} ≤ (1 + 112 k²/q^w) (D_{[a,s+w)} + D_{[s,c)})`, where `D_I = D(ρ‖E_I ρ)` for
the sites at the positions `I` of `v` (two-sided gluing and quasi-factorization). -/
theorem Drel_regionCE_pathSitesV_glue (hq : 1 ≤ q) (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k)
    (v : Fin n ≃ Fin n) {a s w c : ℕ} (has : a ≤ s) (hswc : s + w ≤ c) (hc : c ≤ n)
    (hw : 896 * k ^ 2 ≤ q ^ w) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α (pathSitesV v a c) ρ) ≤ (1 + 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w) *
      (Rqc.Drel ρ (regionCE p p' α (pathSitesV v a (s + w)) ρ) +
        Rqc.Drel ρ (regionCE p p' α (pathSitesV v s c) ρ)) := by
  have hAB : Disjoint (pathSitesV v a s) (pathSitesV v s (s + w)) := disjoint_pathSitesV_pathSitesV v le_rfl
  have hAC : Disjoint (pathSitesV v a s) (pathSitesV v (s + w) c) :=
    disjoint_pathSitesV_pathSitesV v (by omega)
  have hBC : Disjoint (pathSitesV v s (s + w)) (pathSitesV v (s + w) c) := disjoint_pathSitesV_pathSitesV v le_rfl
  have hBcard : (pathSitesV v s (s + w)).card = w := by rw [card_pathSitesV v (by omega)]; omega
  obtain ⟨hδ0, hδ7, hκ, hinv⟩ := inv_qfConst_glue_le hq hpk hw
  have h2r : 2 * (p + p') ^ 2 ≤ q ^ (pathSitesV v s (s + w)).card := by
    rw [hBcard]
    exact le_trans (Nat.mul_le_mul (by norm_num : 2 ≤ 896) (Nat.pow_le_pow_left hpk 2)) hw
  have hglue := regionCE_glue_cpLe_two_sided α hq p p' hs _ _ _ hAB hAC hBC h2r
  rw [pathSitesV_union_pathSitesV v has (by omega : s ≤ s + w),
    pathSitesV_union_pathSitesV v (by omega : a ≤ s + w) hswc,
    pathSitesV_union_pathSitesV v (by omega : s ≤ s + w) hswc, hBcard] at hglue
  have hsub1 : pathSitesV v a (s + w) ⊆ pathSitesV v a c := fun x hx => by
    rw [mem_pathSitesV_iff] at hx ⊢; omega
  have hsub2 : pathSitesV v s c ⊆ pathSitesV v a c := fun x hx => by
    rw [mem_pathSitesV_iff] at hx ⊢; omega
  have hE := isCondExp_regionCE (q := q) p p' α (pathSitesV v a c)
  have hE1 := isCondExp_regionCE (q := q) p p' α (pathSitesV v a (s + w))
  have hE2 := isCondExp_regionCE (q := q) p p' α (pathSitesV v s c)
  have key := hE.Drel_le_inv_qfConst_mul_add_of_cpLe hE1 hE2
    (fun X => regionCE_regionCE_of_subset p p' α hq hsub1 X)
    (fun X => regionCE_regionCE_of_subset p p' α hq hsub2 X) hδ0 (by linarith) hκ hglue.2 hglue.1 hρ
  have hn1 := Rqc.Drel_nonneg hρ.posSemidef (hE1.posDef hρ) htr (by rw [hE1.trace]; exact htr)
  have hn2 := Rqc.Drel_nonneg hρ.posSemidef (hE2.posDef hρ) htr (by rw [hE2.trace]; exact htr)
  exact key.trans (mul_le_mul_of_nonneg_right hinv (add_nonneg hn1 hn2))

/-- **Leaves**: Lemma 4.3 on the positions `[a, c)` of `v`, `2 ≤ c − a ≤ 32 w₀`:
`D_{[a,c)} ≤ pfKleaf · Σ_{a ≤ j < c − 1} D(ρ‖E_{vEdge v j} ρ)`. -/
theorem Drel_pathSitesV_le_pfKleaf (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hpk : p + p' ≤ k)
    (v : Fin n ≃ Fin n) {a c : ℕ} (h2 : a + 2 ≤ c) (hc : c ≤ n) (hL : c - a ≤ 32 * pfW q k)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α (pathSitesV v a c) ρ) ≤
      pfKleaf q k Δ * ∑ i ∈ Finset.Ico a (c - 1), vEdgeDrel p p' α v ρ i := by
  rw [regionCE_pathSitesV_eq_blockTwirl p p' α v (by omega : a ≤ c) hc]
  -- blocks of at most `32 w₀ ≤ 3 · 11 w₀` sites: coefficient `(12 k (11 w₀) ln q + 3)/Δ + 4 ≤ pfKleaf`
  have h := Drel_blockTwirl_vInterval_le p p' α v (k := k) (ℓ := 11 * pfW q k) (by omega) hΔ hgap hpk
    (show a + (c - a) ≤ n by omega) (by omega) (by omega) hρ htr
  rw [show a + (c - a) - 1 = c - 1 by omega] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun j _ => vEdgeDrel_nonneg p p' α v hρ htr j))
  unfold pfKleaf
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hkw : 0 ≤ (k : ℝ) * (pfW q k : ℝ) * Real.log q := mul_nonneg (by positivity) hlq
  have hnum : 12 * (k : ℝ) * ((11 * pfW q k : ℕ) : ℝ) * Real.log q + 3 ≤
      32 * (k : ℝ) * ((8 * pfW q k : ℕ) : ℝ) * Real.log q + 8 := by
    push_cast
    nlinarith [hkw]
  linarith [div_le_div_of_nonneg_right hnum hΔ.le]

/-- **Uniform factorization on a path (3c).** For every virtual order `v` of `n ≥ 2` sites, in the ordinary
sectors with `p + p' ≤ k`, given `PathGapGe q k Δ`, `Δ > 0`, `q ≥ 2`, and every `ρ ≻ 0` of trace 1:
`D(ρ‖Eρ) ≤ pfCpath q k Δ · Σ_{j < n − 1} D(ρ‖E_{vEdge v j} ρ)`, with `pfCpath = pfKleaf · e^{33/32}`
independent of `n`. -/
theorem Drel_haarCE_le_pfCpath_vEdgeSum (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) (hn : 2 ≤ n) (v : Fin n ≃ Fin n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤ pfCpath q k Δ * vEdgeSum p p' α v ρ := by
  set w0 := pfW q k with hw0def
  have hw5 : 5 ≤ w0 := le_max_left _ _
  have hwq : 896 * k ^ 2 ≤ q ^ w0 :=
    (Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hqpos : (0 : ℝ) < (q : ℝ) ^ w0 := pow_pos (by exact_mod_cast (show 0 < q by omega)) _
  set η0 : ℝ := 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w0 with hη0def
  have hη0 : 0 ≤ η0 := by positivity
  have hη8 : η0 ≤ 1 / 8 := by
    rw [hη0def, div_le_iff₀ hqpos]
    have : (896 : ℝ) * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ w0 := by exact_mod_cast hwq
    linarith
  have hglue : ∀ a s w c, a ≤ s → s + w ≤ c → c ≤ n → w0 ≤ w →
      Rqc.Drel ρ (regionCE p p' α (pathSitesV v a c) ρ) ≤ (1 + η0 * (1 / 2 : ℝ) ^ (w - w0)) *
        (Rqc.Drel ρ (regionCE p p' α (pathSitesV v a (s + w)) ρ) +
          Rqc.Drel ρ (regionCE p p' α (pathSitesV v s c) ρ)) := by
    intro a s w c has hswc hc hw
    have hww : 896 * k ^ 2 ≤ q ^ w := hwq.trans (Nat.pow_le_pow_right (by omega) hw)
    have h := Drel_regionCE_pathSitesV_glue p p' α (by omega) hs hpk v has hswc hc hww hρ htr
    have hsplit : (q : ℝ) ^ w = (q : ℝ) ^ w0 * (q : ℝ) ^ (w - w0) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (2 : ℝ) ^ (w - w0) ≤ (q : ℝ) ^ (w - w0) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) _
    have hle : 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w ≤ η0 * (1 / 2 : ℝ) ^ (w - w0) := by
      calc 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w
          = 112 * (k : ℝ) ^ 2 / ((q : ℝ) ^ w0 * (q : ℝ) ^ (w - w0)) := by rw [hsplit]
        _ ≤ 112 * (k : ℝ) ^ 2 / ((q : ℝ) ^ w0 * (2 : ℝ) ^ (w - w0)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left h2 hqpos.le)
        _ = η0 * (1 / 2 : ℝ) ^ (w - w0) := by rw [hη0def, _root_.one_div_pow, mul_one_div, div_div]
    have hE1 := isCondExp_regionCE (q := q) p p' α (pathSitesV v a (s + w))
    have hE2 := isCondExp_regionCE (q := q) p p' α (pathSitesV v s c)
    have hn1 := Rqc.Drel_nonneg hρ.posSemidef (hE1.posDef hρ) htr (by rw [hE1.trace]; exact htr)
    have hn2 := Rqc.Drel_nonneg hρ.posSemidef (hE2.posDef hρ) htr (by rw [hE2.trace]; exact htr)
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hn1 hn2))
  have hK : 0 ≤ pfKleaf q k Δ := le_trans (by norm_num) (pfKleaf_ge_four (by omega) hΔ)
  have main := pf_main (f := fun a c => Rqc.Drel ρ (regionCE p p' α (pathSitesV v a c) ρ)) hw5 hK hη0 hη8
    (vEdgeDrel_nonneg p p' α v hρ htr)
    (fun a c h2 hc hL => Drel_pathSitesV_le_pfKleaf p p' α hq hΔ hgap hpk v h2 hc hL hρ htr) hglue hn
  rw [haarCE_eq_regionCE_univ, ← pathSitesV_zero_full v, vEdgeSum_eq_sum_range, Finset.range_eq_Ico]
  exact main

/-- **Factorization on a tree (3b).** For a window `B` of `n ≥ 2` sites (connected gate graph, e.g. the edge list of
a spanning tree), in the ordinary sectors with `p + p' ≤ k`, given `PathGapGe q k Δ`, `Δ > 0`, `q ≥ 2`, and every
`ρ ≻ 0` of trace 1: `D(ρ‖Eρ) ≤ 3 arbK4 · pfCpath · Σ_{m < |B|} D(ρ‖E_{B_m} ρ)`. `VPath` records congestion
at most 2; the constant keeps the factor 3. -/
theorem Drel_haarCE_le_tree (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) (hn : 2 ≤ n) {B : List (Edge n)} (hB : IsWindow B)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤
      3 * arbK4 q k Δ * pfCpath q k Δ * ∑ i : Fin B.length, Rqc.Drel ρ (gateCE p p' α B[i] ρ) := by
  obtain ⟨VP⟩ := vPath_exists hn hB
  have h1 := Drel_haarCE_le_pfCpath_vEdgeSum p p' α hq hΔ hgap hs hpk hn VP.v hρ htr
  have h2 := sum_Drel_vEdge_le p p' α (by omega) hΔ hgap hpk VP hρ htr
  have hsum : ∑ i ∈ Finset.range B.length, Rqc.Drel ρ (gateSeq p p' α B i ρ) =
      ∑ i : Fin B.length, Rqc.Drel ρ (gateCE p p' α B[i] ρ) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [gateSeq_of_lt p p' α i.2]; rfl
  have hC : 0 ≤ pfCpath q k Δ :=
    mul_nonneg (le_trans (by norm_num) (pfKleaf_ge_four (by omega) hΔ)) (by unfold pfGamma; positivity)
  rw [← hsum]
  have hK4 : 0 ≤ arbK4 q k Δ := le_trans (by norm_num) (arbK4_ge_four (by omega) hΔ)
  have hS : 0 ≤ ∑ i ∈ Finset.range B.length, Rqc.Drel ρ (gateSeq p p' α B i ρ) :=
    Finset.sum_nonneg fun m _ => by
      have hG := isCondExp_gateSeq (q := q) p p' α B m
      exact Rqc.Drel_nonneg hρ.posSemidef (hG.posDef hρ) htr (by rw [hG.trace]; exact htr)
  have h3 : vEdgeSum p p' α VP.v ρ ≤ 3 * arbK4 q k Δ *
      ∑ i ∈ Finset.range B.length, Rqc.Drel ρ (gateSeq p p' α B i ρ) := by
    have := mul_nonneg hK4 hS
    linarith
  calc Rqc.Drel ρ (haarCE p p' α ρ) ≤ pfCpath q k Δ * vEdgeSum p p' α VP.v ρ := h1
    _ ≤ pfCpath q k Δ * (3 * arbK4 q k Δ *
          ∑ i ∈ Finset.range B.length, Rqc.Drel ρ (gateSeq p p' α B i ρ)) :=
        mul_le_mul_of_nonneg_left h3 hC
    _ = _ := by ring

end Virtual

end StrongKDesign

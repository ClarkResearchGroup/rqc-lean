import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.Data
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Blocks
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step4PairsAreRare.Growth
import Designs.Constants.PairDefectArith
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step3RegionsToAll.BlockSums
import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.OneGate

/-!
# The numerical input of the scale engine in sectors with both families of copies

Sector `(r + 1, r' + 1)`, a connected graph `G` with `E` edges, `ρ_t` the state after `t` gates on uniformly random
edges. This file proves the inequalities (E1) to (E8) of the structure `ScaleChain.DecayData`
(`Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/Data.lean`), with constants that depend on `q, k`, the
sector and `κs` only.

## Main results

* **`decayData_mixed`**: if `ρ ≻ 0` has trace `1` and `re tr(Ω_{ij,A} ρ) ≤ 9 κs^|A|` for all `A, i, j`, with `κs < 1`,
  then there is a `DecayData` whose `y t` is the relative entropy from `ρ_t` to the global Haar twirl.
* `bellPq_avgGateCEw`: one gate, for the scaled Bell weight `P_A = q^|A| re tr(K_A ρ)` (an identity).
* `bellHq_le_weight`: `H_A(ρ) ≤ C (|A| + 1) (P_A + q^(-|A|))` for an arbitrary Bell weight.
* `stepKappa_le_mul`: the coefficient of the entropy term in the step inequality, with its factor `q^(-a)`.
* `exists_blockScale`: the choice of the block scale `M`.
-/

noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace StrongKDesign

open StrongDesign ScaleChain
open Rqc hiding Reg UG embedGate

/-! ## The constants -/

section Constants

/-- For `1 ≤ b < q` some `δ > 0` has `λ = (1 + δ) 2q/(q² + 1) < 1` and `λ (β + 1/β) < 2` for some `β > b`. -/
theorem exists_mixDelta {q : ℕ} (hq : 2 ≤ q) {b : ℝ} (hb1 : 1 ≤ b) (hbq : b < q) :
    ∃ δ : ℝ, 0 < δ ∧ stepLam q δ < 1 ∧ ∃ β, b < β ∧ stepLam q δ * (β + 1 / β) < 2 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set β : ℝ := (b + q) / 2 with hβ
  have hbβ : b < β := by linarith
  have hβq : β < q := by linarith
  have hβ1 : 1 < β := by linarith
  have hβ0 : 0 < β := by linarith
  set l : ℝ := 2 * q / ((q : ℝ) ^ 2 + 1) with hl
  have hl0 : 0 < l := by positivity
  set s : ℝ := β + 1 / β with hs
  have hs2 : 2 ≤ s := by
    have h : s - 2 = (β - 1) ^ 2 / β := by rw [hs]; field_simp; ring
    have : 0 ≤ (β - 1) ^ 2 / β := by positivity
    linarith
  have hx : l * s < 2 := by
    have h : 2 - l * s = 2 * (q - β) * (q * β - 1) / (((q : ℝ) ^ 2 + 1) * β) := by
      rw [hl, hs]; field_simp; ring
    have h1 : 0 < q * β - 1 := by nlinarith
    have h2 : 0 < (q : ℝ) - β := by linarith
    have : 0 < 2 * (q - β) * (q * β - 1) / (((q : ℝ) ^ 2 + 1) * β) := by positivity
    linarith
  have hx0 : 0 < l * s := by positivity
  set δ : ℝ := (2 - l * s) / (2 * (l * s)) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
  have hroom : stepLam q δ * s < 2 := by
    have h : stepLam q δ * s = 1 + l * s / 2 := by
      have h1 : stepLam q δ * s = (1 + δ) * (l * s) := by unfold stepLam; ring
      rw [h1, hδ]; field_simp; ring
    linarith
  refine ⟨δ, hδ0, ?_, β, hbβ, hroom⟩
  have h0 : 0 < stepLam q δ := by unfold stepLam; positivity
  have h1 := mul_le_mul_of_nonneg_left hs2 h0.le
  linarith

/-- The two auxiliary parameters of the step inequality. -/
theorem exists_mixParams {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (t : ℝ), 1 ≤ m ∧ 12 / (m : ℝ) ≤ δ ∧ 0 < t ∧ (1 + t) ^ 2 ≤ 1 + δ / 4 := by
  obtain ⟨m, hm⟩ := exists_nat_ge (12 / δ)
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  refine ⟨m, min 1 (δ / 12), ?_, ?_, lt_min one_pos (by positivity), ?_⟩
  · exact_mod_cast hm0
  · rw [div_le_iff₀ hδ] at hm
    rw [div_le_iff₀ hm0]
    linarith
  · have h1 := min_le_left 1 (δ / 12)
    have h2 := min_le_right 1 (δ / 12)
    have h3 : 0 < min 1 (δ / 12) := lt_min one_pos (by positivity)
    nlinarith

/-- `R = 2^(m+1) - 1`. -/
def mixR (m : ℕ) : ℝ := 2 ^ (m + 1) - 1

/-- `N = 4 (1 + δ) / δ`. -/
def mixN (δ : ℝ) : ℝ := 4 * (1 + δ) / δ

/-- `B0 = 16 K0 log q / δ`. -/
def mixB0 (q r r' : ℕ) (δ : ℝ) : ℝ := 16 * bellK0 r r' * Real.log q / δ

/-- The coefficient of the entropy term in (E1). -/
def mixCS (q r r' : ℕ) (R B0 N t : ℝ) : ℝ :=
  (1 + R) * (6 + 8 * bellK0 r r' * Real.log q) + B0 * N * (1 + 1 / t) * (2 + t)

/-- The coefficient in (E7). -/
def mixCH (q r r' : ℕ) (R B0 N : ℝ) : ℝ :=
  (2 * bellK0 r r' + 2) * Real.log q + 2 + 2 * R * bellK0 r r' * Real.log q + 2 * (B0 * N)

theorem one_le_mixR (m : ℕ) : 1 ≤ mixR m := by
  have h : (2 : ℝ) ^ 1 ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold mixR
  linarith

theorem one_le_mixN {δ : ℝ} (hδ : 0 < δ) : 1 ≤ mixN δ := by
  unfold mixN
  rw [le_div_iff₀ hδ]
  linarith

theorem mixB0_nonneg {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 ≤ mixB0 q r r' δ := by
  have := log_nonneg_of_two_le hq
  have := bellK0_pos r r'
  unfold mixB0
  positivity

theorem mixCS_nonneg {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) {R B0 N t : ℝ} (hR : 0 ≤ R) (hB0 : 0 ≤ B0) (hN : 0 ≤ N)
    (ht : 0 < t) : 0 ≤ mixCS q r r' R B0 N t := by
  have := log_nonneg_of_two_le hq
  have := bellK0_pos r r'
  unfold mixCS
  positivity

theorem mixCH_nonneg {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) {R B0 N : ℝ} (hR : 0 ≤ R) (hB0 : 0 ≤ B0) (hN : 0 ≤ N) :
    0 ≤ mixCH q r r' R B0 N := by
  have := log_nonneg_of_two_le hq
  have := bellK0_pos r r'
  unfold mixCH
  positivity

/-- `a + N ≤ N (a + 1)` for `N ≥ 1`, times `B0 ≥ 0`. -/
theorem stepBeta_le_mul {B0 N : ℝ} (hB0 : 0 ≤ B0) (hN : 1 ≤ N) (a : ℕ) :
    stepBeta B0 N a ≤ B0 * N * ((a : ℝ) + 1) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h : (a : ℝ) + N ≤ N * ((a : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_right hN ha
    linarith
  have := mul_le_mul_of_nonneg_left h hB0
  unfold stepBeta
  linarith

/-- The coefficient of the entropy term in the step inequality is at most `C (a + 1) q^(-a)`. -/
theorem stepKappa_le_mul {q r r' : ℕ} (hq : 2 ≤ q) {R t B0 N : ℝ} (hR : 0 ≤ R) (ht : 0 < t) (hB0 : 0 ≤ B0)
    (hN1 : 1 ≤ N) (a : ℕ) :
    stepKappa q r r' R t (stepBeta B0 N) a ≤ mixCS q r r' R B0 N t * (((a : ℝ) + 1) * (1 / (q : ℝ)) ^ a) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hc : 0 ≤ (1 + 1 / t) * (2 + t) := by positivity
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h1 := mul_le_mul_of_nonneg_right (stepBeta_le_mul hB0 hN1 a) hc
  have h2 : 0 ≤ (1 + R) * a := by positivity
  have h3 : (1 + R) * (6 + 2 * stepLog q r r' a) + stepBeta B0 N a * (1 + 1 / t) * (2 + t) ≤
      mixCS q r r' R B0 N t * ((a : ℝ) + 1) := by
    rw [stepLog_eq]
    unfold mixCS
    linarith
  have h4 : mixCS q r r' R B0 N t * (((a : ℝ) + 1) * (1 / (q : ℝ)) ^ a) =
      mixCS q r r' R B0 N t * ((a : ℝ) + 1) / (q : ℝ) ^ a := by
    rw [one_div, inv_pow]
    ring
  rw [h4]
  exact div_le_div_of_nonneg_right h3 (by positivity)

/-- `lem7C` on `9 M + 1` sites is at most linear in `M ≥ 1`. -/
theorem lem7C_le_linear {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    lem7C q r r' (9 * M + 1) ≤ lem7C q r r' 10 * M := by
  have hL := log_nonneg_of_two_le hq
  have hK := bellK0_pos r r'
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h0 : 0 ≤ 2 * bellK0 r r' * Real.log q := by positivity
  unfold lem7C
  push_cast
  rw [mul_assoc (24 * ((r : ℝ) + 1) * ((r' : ℝ) + 1))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hM' h0
  linarith

/-- **The choice of the block scale.** For every `C ≥ 0` and `K` there is `M ≥ 1` with `K ≤ q^(2M)` such that `C` times
the multiplicity `33 M²`, the block size `9 M + 1` and the coefficient of the Bell defect is at most `1/4`. -/
theorem exists_blockScale {q : ℕ} (hq : 2 ≤ q) (r r' K : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ M : ℕ, 1 ≤ M ∧ K ≤ q ^ (2 * M) ∧
      C * ((33 * M ^ 2 : ℕ) : ℝ) * ((9 * M + 1 : ℕ) : ℝ) * (lem7C q r r' (9 * M + 1) / (q : ℝ) ^ (2 * M)) ≤ 1 / 4 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < (q : ℝ) ^ 2 := by nlinarith
  have hc7 : 0 ≤ lem7C q r r' 10 := lem7C_nonneg (by omega) r r' 10
  set A : ℝ := C * 330 * lem7C q r r' 10 with hA
  have hA0 : 0 ≤ A := by positivity
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 4 hq1).const_mul A
  rw [mul_zero] at hlim
  obtain ⟨M, hM, hMK, hM1⟩ := ((hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)).and
    ((Filter.eventually_ge_atTop K).and (Filter.eventually_ge_atTop 1))).exists
  refine ⟨M, hM1, ?_, le_trans ?_ hM⟩
  · have h1 : 2 * M < q ^ (2 * M) := Nat.lt_pow_self (by omega)
    omega
  · have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hQ : (0 : ℝ) < (q : ℝ) ^ (2 * M) := by positivity
    have h7 := lem7C_le_linear hq r r' hM1
    have h9 : ((9 * M + 1 : ℕ) : ℝ) ≤ 10 * M := by push_cast; linarith
    have h70 : 0 ≤ lem7C q r r' (9 * M + 1) := lem7C_nonneg (by omega) r r' _
    calc C * ((33 * M ^ 2 : ℕ) : ℝ) * ((9 * M + 1 : ℕ) : ℝ) * (lem7C q r r' (9 * M + 1) / (q : ℝ) ^ (2 * M))
        ≤ C * ((33 * M ^ 2 : ℕ) : ℝ) * (10 * M) * (lem7C q r r' 10 * M / (q : ℝ) ^ (2 * M)) := by
          gcongr
      _ = A * ((M : ℝ) ^ 4 / ((q : ℝ) ^ 2) ^ M) := by
          rw [hA, ← pow_mul]
          push_cast
          ring

/-- The constants of (E1) to (E8) in the sector `(r + 1, r' + 1)`. -/
def mixDC (q k r r' : ℕ) (Δ b δ t : ℝ) (m M : ℕ) : DC where
  lam := stepLam q δ
  qi := 1 / q
  cS := mixCS q r r' (mixR m) (mixB0 q r r' δ) (mixN δ) t
  cD := lcF q k Δ + 1
  cI := 2 * bellK0 r r' * Real.log q
  cH := mixCH q r r' (mixR m) (mixB0 q r r' δ) (mixN δ)
  jmax := 2 * bellK0 r r' * Real.log q * 2
  a' := max 1 (lcE q k Δ (9 * M + 1))
  h := lem7C q r r' (9 * M + 1) / (q : ℝ) ^ (2 * M)
  C₀ := 9
  b₀ := b
  a := 9 * M + 1
  mult := 33 * M ^ 2

/-- For fixed `δ, t, m` some block scale makes the constants valid. -/
theorem exists_mixDC_valid {q : ℕ} (hq : 2 ≤ q) (k r r' : ℕ) {Δ b δ t : ℝ} (hΔ : 0 < Δ) (hb : 1 ≤ b) (hδ : 0 < δ)
    (hlam : stepLam q δ < 1) (hroom : ∃ β, b < β ∧ stepLam q δ * (β + 1 / β) < 2) (ht : 0 < t) (m : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ 2 * ((r + 1) + (r' + 1)) ≤ q ^ (2 * M) ∧ (mixDC q k r r' Δ b δ t m M).Valid := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL := log_nonneg_of_two_le hq
  have hK := bellK0_pos r r'
  have hlam0 : 0 < stepLam q δ := by unfold stepLam; positivity
  have hR : 0 ≤ mixR m := by linarith [one_le_mixR m]
  have hB := mixB0_nonneg hq r r' hδ
  have hN : 0 ≤ mixN δ := by linarith [one_le_mixN hδ]
  have hcS := mixCS_nonneg hq r r' hR hB hN ht
  have hcD : 0 < lcF q k Δ + 1 := by linarith [lcF_nonneg (by omega : 1 ≤ q) k hΔ]
  have hcc := countConst_nonneg hlam0 hlam
  obtain ⟨M, hM1, hMK, hM⟩ := exists_blockScale hq r r' (2 * ((r + 1) + (r' + 1)))
    (mul_nonneg hcc (mul_nonneg hcS hcD.le))
  refine ⟨M, hM1, hMK, ?_⟩
  exact
    { lam_pos := hlam0
      lam_lt := hlam
      qi_pos := by
        show (0 : ℝ) < 1 / q
        positivity
      qi_le := one_div_le_one_div_of_le (by norm_num) hq2
      nonneg := by
        refine ⟨hcS, hcD, ?_, mixCH_nonneg hq r r' hR hB hN, ?_, le_max_left _ _, ?_, ?_⟩
        · show 0 ≤ 2 * bellK0 r r' * Real.log q
          positivity
        · show 0 ≤ 2 * bellK0 r r' * Real.log q * 2
          positivity
        · exact div_nonneg (lem7C_nonneg (by omega) r r' _) (by positivity)
        · show (1 : ℝ) ≤ 9
          norm_num
      b₀_ge := hb
      room := hroom
      a_ge := by
        show 1 ≤ 9 * M + 1
        omega
      mult_ge := by
        show 1 ≤ 33 * M ^ 2
        have := Nat.pow_pos (n := 2) hM1
        omega
      small := by
        refine le_trans (le_of_eq ?_) hM
        simp only [mixDC]
        ring }

end Constants

/-! ## Inequalities for one state -/

section State

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

variable (α) in
/-- The scaled Bell weight `P_A(ρ) = q^|A| re tr(K_A ρ)`. -/
def bellPq (A : Finset (Fin n)) (ρ : LatM) : ℝ := (q : ℝ) ^ A.card * (bellK α A * ρ).trace.re

theorem bellPq_nonneg (hq : 1 ≤ q) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) : 0 ≤ bellPq α A ρ :=
  mul_nonneg (by positivity) (Rqc.re_trace_mul_nonneg (posSemidef_bellK hq A) hρ.posSemidef)

theorem bellPq_empty_le (hq : 1 ≤ q) {ρ : LatM} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    bellPq α (∅ : Finset (Fin n)) ρ ≤ 1 := by
  have h := Rqc.re_trace_mul_nonneg (posSemidef_one_sub_bellK (α := α) hq (∅ : Finset (Fin n))) hρ.posSemidef
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, htr] at h
  unfold bellPq
  rw [Finset.card_empty, pow_zero, one_mul]
  linarith

/-- The value of the Bell weight after one gate on the crossing pair `(x, y)`. -/
def crossP (A : Finset (Fin n)) (ρ : LatM) (p : Fin n × Fin n) : ℝ :=
  ((q : ℝ) ^ 2 + 1)⁻¹ * (bellK α (A.erase p.1) * ρ).trace.re +
    (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * (bellK α (insert p.2 A) * ρ).trace.re

theorem re_trace_cross_eq (A : Finset (Fin n)) (ρ : LatM) (p : Fin n × Fin n) :
    ((((q : ℂ) ^ 2 + 1)⁻¹ • bellK α (A.erase p.1) +
      ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) • bellK α (insert p.2 A)) * ρ).trace.re = crossP A ρ p := by
  have e1 : ((q : ℂ) ^ 2 + 1)⁻¹ = ((((q : ℝ) ^ 2 + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1) = (((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [e1, e2, re_trace_smul_add_smul_mul]
  rfl

theorem crossP_scale (hq : 1 ≤ q) {A : Finset (Fin n)} {ρ : LatM} {p : Fin n × Fin n} (hp1 : p.1 ∈ A)
    (hp2 : p.2 ∉ A) : (q : ℝ) ^ A.card * crossP A ρ p =
      stepLam q 0 / 2 * (bellPq α (A.erase p.1) ρ + bellPq α (insert p.2 A) ρ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpos : 0 < A.card := Finset.card_pos.2 ⟨_, hp1⟩
  obtain ⟨k, hk⟩ : ∃ k, A.card = k + 1 := ⟨A.card - 1, by omega⟩
  have hcM : (A.erase p.1).card = k := by rw [Finset.card_erase_of_mem hp1]; omega
  have hcP : (insert p.2 A).card = k + 1 + 1 := by rw [Finset.card_insert_of_notMem hp2]; omega
  unfold crossP bellPq stepLam
  rw [hcM, hcP, hk]
  generalize (bellK α (A.erase p.1) * ρ).trace.re = x
  generalize (bellK α (insert p.2 A) * ρ).trace.re = y
  have h1 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **One gate, for the scaled Bell weight.** -/
theorem bellPq_avgGateCEw (hq : 2 ≤ q) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hE : 0 < reE G)
    (A : Finset (Fin n)) (ρ : LatM) :
    bellPq α A (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ) =
      SetChain.Qe G (stepLam q 0) (reE G : ℝ) (fun B => bellPq α B ρ) A := by
  have hEpos : (0 : ℝ) < reE G := by exact_mod_cast hE
  set X : ℝ := (bellK α A * ρ).trace.re with hX
  have hedge : ∀ e : Edge n, reW G e * (bellK α A * gateCE (r + 1) (r' + 1) α e ρ).trace.re =
      1 / (2 * (reE G : ℝ)) * ((if G.Adj e.1.1 e.1.2 then X else 0) +
        (if e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2 then crossP A ρ e.1 - X else 0) +
        (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.1 e.1.2 then crossP A ρ (e.1.2, e.1.1) - X else 0)) := by
    intro e
    by_cases hadj : G.Adj e.1.1 e.1.2
    swap
    · simp [reW, hadj]
    have h0 : reW G e = 1 / (2 * (reE G : ℝ)) := by simp [reW, hadj]
    rw [h0, ← (isCondExp_gateCE (q := q) (r + 1) (r' + 1) α e).trace_mul]
    congr 1
    by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A
    · rw [gateCE_bellK_of_mem α hq e h1 h2]
      simp [hadj, h1, h2, hX]
    · rw [gateCE_bellK_cross α hq e h1 h2, re_trace_cross_eq A ρ e.1]
      simp [hadj, h1, h2]
    · rw [gateCE_bellK_cross' α hq e h2 h1, re_trace_cross_eq A ρ (e.1.2, e.1.1)]
      simp [hadj, h1, h2]
    · rw [gateCE_bellK_of_not_mem α (by omega) e h1 h2]
      simp [hadj, h1, h2, hX]
  have hsum : (bellK α A * avgGateCEw (r + 1) (r' + 1) α (reW G) ρ).trace.re =
      1 / (2 * (reE G : ℝ)) * (2 * (reE G : ℝ) * X + 2 * ∑ p ∈ SetChain.bd G A, (crossP A ρ p - X)) := by
    rw [re_trace_mul_avgGateCEw, Finset.sum_congr rfl fun e _ => hedge e]
    exact sum_edge_bound G A X (crossP A ρ)
  have hcr : (q : ℝ) ^ A.card * ∑ p ∈ SetChain.bd G A, crossP A ρ p =
      stepLam q 0 / 2 * ∑ p ∈ SetChain.bd G A, (bellPq α (A.erase p.1) ρ + bellPq α (insert p.2 A) ρ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := SetChain.mem_bd.1 hp
    exact crossP_scale (by omega) hp'.1 hp'.2.1
  have h3 : bellPq α A (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ) =
      (1 - ((SetChain.bd G A).card : ℝ) / (reE G : ℝ)) * bellPq α A ρ +
        1 / (reE G : ℝ) * ((q : ℝ) ^ A.card * ∑ p ∈ SetChain.bd G A, crossP A ρ p) := by
    unfold bellPq
    rw [hsum, ← hX, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  rw [h3, hcr]
  unfold SetChain.Qe
  congr 1
  field_simp

/-- `Qe` is nondecreasing in `λ` on nonnegative functions. -/
theorem Qe_mono_lam (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {l l' E : ℝ} (hl : l ≤ l') (hE : 0 ≤ E)
    {g : Finset (Fin n) → ℝ} (hg : ∀ B, 0 ≤ g B) (A : Finset (Fin n)) :
    SetChain.Qe G l E g A ≤ SetChain.Qe G l' E g A := by
  unfold SetChain.Qe
  have hs : 0 ≤ ∑ p ∈ SetChain.bd G A, (g (A.erase p.1) + g (insert p.2 A)) :=
    Finset.sum_nonneg fun p _ => add_nonneg (hg _) (hg _)
  gcongr

/-- **The Bell defect is bounded by the Bell weight**, for an arbitrary Bell weight. -/
theorem bellHq_le_weight (hq : 2 ≤ q) {R B0 N : ℝ} (hR : 0 ≤ R) (hB0 : 0 ≤ B0) (hN : 1 ≤ N) (A : Finset (Fin n))
    {ρ : LatM} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    bellHq α R (stepBeta B0 N) A ρ ≤
      mixCH q r r' R B0 N * ((A.card : ℝ) + 1) * (bellPq α A ρ + (1 / (q : ℝ)) ^ A.card) := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hL := log_nonneg_of_two_le hq
  have hK := bellK0_pos r r'
  have hQ : (0 : ℝ) < (q : ℝ) ^ A.card := pow_pos hq0 _
  have hu := bellU_pos hq1 A
  have hlogc : Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1)))) =
      2 * bellK0 r r' * A.card * Real.log q := by
    rw [Real.log_pow, Real.log_pow]
    unfold bellK0
    push_cast
    ring
  have hlogcu : Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))) / bellU q A) =
      (2 * bellK0 r r' + 2) * A.card * Real.log q := by
    rw [Real.log_div (pow_pos hQ _).ne' hu.ne', hlogc]
    unfold bellU
    rw [Real.log_inv, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hH := bellH_le_boundary hq1 hR A hρ htr
  rw [hlogcu, hlogc] at hH
  have hG : bellG α A ρ ≤ 2 * ((bellK α A * ρ).trace.re + bellU q A) := whell_le_boundary hq1 A hρ htr
  have hP0 := bellPq_nonneg (α := α) hq1 A hρ
  have hqu : (q : ℝ) ^ A.card * bellU q A = (1 / (q : ℝ)) ^ A.card := by
    unfold bellU
    rw [one_div, inv_pow]
    field_simp
  have hv0 : 0 ≤ (1 / (q : ℝ)) ^ A.card := by positivity
  have hβ := stepBeta_nonneg hB0 (by linarith : 0 ≤ N) A.card
  have h1 : bellHq α R (stepBeta B0 N) A ρ ≤
      bellPq α A ρ * ((2 * bellK0 r r' + 2) * A.card * Real.log q) + 2 * (1 / (q : ℝ)) ^ A.card +
        R * (1 / (q : ℝ)) ^ A.card * (2 * bellK0 r r' * A.card * Real.log q) +
        stepBeta B0 N A.card * (2 * (bellPq α A ρ + (1 / (q : ℝ)) ^ A.card)) := by
    rw [bellHq_eq]
    have h2 := mul_le_mul_of_nonneg_left (add_le_add hH (mul_le_mul_of_nonneg_left hG hβ)) hQ.le
    refine h2.trans (le_of_eq ?_)
    rw [← hqu]
    unfold bellPq
    ring
  have h2 := mul_le_mul_of_nonneg_right (stepBeta_le_mul hB0 hN A.card)
    (by positivity : 0 ≤ 2 * (bellPq α A ρ + (1 / (q : ℝ)) ^ A.card))
  refine (h1.trans (add_le_add_right h2 _)).trans ?_
  unfold mixCH
  generalize bellPq α A ρ = P at *
  generalize (1 / (q : ℝ)) ^ A.card = v at *
  have ha : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  generalize (A.card : ℝ) = a at *
  have e1 : 0 ≤ (2 * bellK0 r r' + 2) * Real.log q * (P + v * (a + 1)) := by positivity
  have e2 : 0 ≤ 2 * R * bellK0 r r' * Real.log q * (P * (a + 1) + v) := by positivity
  have e3 : 0 ≤ 2 * (P * (a + 1) + v * a) := by positivity
  linarith

/-- Index bound for the independent twirl of `A`. -/
theorem Drel_latIndepCE_le_card (hq : 1 ≤ q) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α A ρ) ≤ 2 * bellK0 r r' * Real.log q * A.card := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h := (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A).Drel_le_trace_mul_log hρ
    (pow_pos (pow_pos hq0 A.card) (2 * ((r + 1) + (r' + 1)))) (fun Y hY => posSemidef_smul_latIndepCE_sub' A hY)
  rw [htr, one_mul, Real.log_pow, Real.log_pow] at h
  refine h.trans (le_of_eq ?_)
  unfold bellK0
  push_cast
  ring

/-- Index bound for the independent twirl of a pair. -/
theorem edgeDF_le_index (hq : 2 ≤ q) (z : Sym2 (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    edgeDF (r + 1) (r' + 1) α ρ z ≤ 2 * bellK0 r r' * Real.log q * 2 := by
  have hL := log_nonneg_of_two_le hq
  have hK := bellK0_pos r r'
  refine (Drel_latIndepCE_le_card (by omega) z.toFinset hρ htr).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h : z.toFinset.card ≤ 2 := by
    rw [Sym2.card_toFinset]
    split_ifs <;> omega
  exact_mod_cast h

/-- **The block inequality** for one block. -/
theorem edgeDF_le_block {k : ℕ} {Δ : ℝ} (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hpk : (r + 1) + (r' + 1) ≤ k) {R : ℝ} (hR : 1 ≤ R) {β : ℕ → ℝ} (hβ : ∀ a, 0 ≤ β a)
    {Γ : Finset (Sym2 (Fin n))} {A : Finset (Fin n)} (hconn : ConnOn Γ A) {g : Sym2 (Fin n)} (hg : g ∈ Γ)
    {amin amax : ℕ} (hmin : amin ≤ A.card) (hmax : A.card ≤ amax) (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin)
    {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    edgeDF (r + 1) (r' + 1) α σ g ≤ max 1 (lcE q k Δ amax) * ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z +
      lem7C q r r' amax / (q : ℝ) ^ amin * bellHq α R β A σ := by
  have hq1 : 1 ≤ q := by omega
  have hsub : g.toFinset ⊆ A := fun x hx => (hconn.2.1 x).2 ⟨g, hg, Sym2.mem_toFinset.1 hx⟩
  have h1 := Drel_latIndepCE_mono (r + 1) (r' + 1) α hq1 hsub hσ htr
  have h2 := Drel_latIndepCE_block_le hq hΔ hgap hpk hR hconn ⟨g, hg⟩ hmin hmax hd hσ htr
  have h3 := sum_bellH_le_bellHq (ι := Unit) (fun _ => 1) (fun _ => A) (fun _ => zero_le_one)
    (fun _ => hmin) hβ hq1 (by linarith : 0 ≤ R) hσ
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (lem7C_nonneg hq1 r r' amax)
  have h5 : 0 ≤ ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z :=
    Finset.sum_nonneg fun z _ => edgeDE_nonneg _ _ α hσ htr z
  have h6 := mul_le_mul_of_nonneg_right (le_max_right 1 (lcE q k Δ amax)) h5
  have h7 : lem7C q r r' amax / (q : ℝ) ^ amin * bellHq α R β A σ =
      lem7C q r r' amax * (1 / (q : ℝ) ^ amin * bellHq α R β A σ) := by ring
  rw [h7]
  exact h1.trans (h2.trans (add_le_add h6 h4))

end State

/-! ## Connected lists of edges -/

section Lists

variable {n : ℕ}

/-- A sum over the distinct members of a list is at most the sum over the list, for nonnegative terms. -/
theorem sum_toFinset_le_sum_map {ι : Type*} [DecidableEq ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (l : List ι) :
    ∑ i ∈ l.toFinset, f i ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      linarith [hf a]
    · rw [Finset.sum_insert ha]
      linarith

/-- The edges of a window form a connected set that reaches all sites. -/
theorem connOn_of_isWindow (hn : 2 ≤ n) {L : List (Edge n)} (hL : IsWindow L) :
    ConnOn (L.map edgeSym).toFinset Finset.univ := by
  have hset : ((L.map edgeSym).toFinset : Set (Sym2 (Fin n))) = {z | ∃ e ∈ L, z = edgeSym e} := by
    ext z
    simp [eq_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
    exact fun h => e.2 (Sym2.mk_isDiag_iff.1 h)
  · intro x
    refine ⟨fun _ => ?_, fun _ => Finset.mem_univ x⟩
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    obtain ⟨y, hy⟩ := hL.preconnected.exists_adj_of_nontrivial x
    obtain ⟨⟨e, he, hz⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hy
    exact ⟨edgeSym e, List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, rfl⟩), hz ▸ Sym2.mem_mk_left x y⟩
  · intro x _ y _
    rw [hset]
    exact hL.preconnected x y

end Lists

/-! ## The instance -/

section Instance

variable {q k : ℕ}

/-- The numerical input for fixed constants. -/
theorem decayData_mixDC (hq : 2 ≤ q) {r r' : ℕ} (hrk : (r + 1) + (r' + 1) ≤ k) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {κs b δ t : ℝ} (hκ0 : 0 < κs) (hb : (q : ℝ) * κs ≤ b) (hδ : 0 < δ) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : 12 / (m : ℝ) ≤ δ) (ht : 0 < t) (htδ : (1 + t) ^ 2 ≤ 1 + δ / 4) {M : ℕ} (hM1 : 1 ≤ M)
    (hMK : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (2 * M)) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (han : 9 * M + 1 ≤ n) (hn : 2 ≤ n) (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1)
    (hw : ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α A i j * ρ).trace.re ≤ 9 * κs ^ A.card) :
    ∃ Y : DecayData (mixDC q k r r' Δ b δ t m M) G, ∀ s, Y.y s =
      Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) s ρ) (haarCE (r + 1) (r' + 1) α ρ) := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hE : 0 < reE G := reE_pos hn hconn
  have hEc : (reE G : ℝ) = G.edgeFinset.card := by exact_mod_cast reE_eq_card_edgeFinset G
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW hE
  set σ := fun s => annChanW (r + 1) (r' + 1) α (reW G) s ρ with hσdef
  have hσ : ∀ s, (σ s).PosDef := fun s => posDef_annChanW _ _ α _ hw0 hw1 s hρ
  have hσt : ∀ s, (σ s).trace.re = 1 := fun s => by
    rw [hσdef]
    simp only
    rw [trace_annChanW _ _ α _ hw1, htr]
  have hσs : ∀ s, σ (s + 1) = avgGateCEw (r + 1) (r' + 1) α (reW G) (σ s) := fun s => annChanW_succ _ _ α _ s ρ
  have hσh : ∀ s, haarCE (r + 1) (r' + 1) α (σ s) = haarCE (r + 1) (r' + 1) α ρ :=
    fun s => haarCE_annChanW _ _ α _ hw1 s ρ
  have hR1 := one_le_mixR m
  have hR : 0 ≤ mixR m := by linarith
  have hB := mixB0_nonneg hq r r' hδ
  have hN := one_le_mixN hδ
  have hβ : ∀ a, 0 ≤ stepBeta (mixB0 q r r' δ) (mixN δ) a := stepBeta_nonneg hB (by linarith)
  have hF := lcF_nonneg hq1 k hΔ
  obtain ⟨B, hBmin⟩ := exists_edgeBlocks hconn hn hM1 (by omega : 2 * M ≤ n)
  have hlocal : ∀ s (Γ : Finset (Sym2 (Fin n))) (U S : Finset (Fin n)), ConnOn Γ U → Γ.Nonempty → S ⊆ U →
      Rqc.Drel (σ s) (latIndepCE (r + 1) (r' + 1) α S (σ s)) ≤
        (lcF q k Δ + 1) * ∑ z ∈ Γ, edgeDF (r + 1) (r' + 1) α (σ s) z := by
    intro s Γ U S hU hΓ hS
    have h1 := Drel_latIndepCE_le_connOn (r + 1) (r' + 1) α hq hΔ hgap (by omega) (by omega) hrk hU hΓ hS
      (hσ s) (hσt s)
    have h2 : 0 ≤ ∑ z ∈ Γ, edgeDF (r + 1) (r' + 1) α (σ s) z :=
      Finset.sum_nonneg fun z _ => edgeDF_nonneg _ _ α (hσ s) (hσt s) z
    linarith
  refine ⟨{
    B := B
    H := fun s A => bellHq α (mixR m) (stepBeta (mixB0 q r r' δ) (mixN δ)) A (σ s)
    D := fun s A => Rqc.Drel (σ s) (latIndepCE (r + 1) (r' + 1) α A (σ s))
    P := fun s A => bellPq α A (σ s)
    jj := fun s z => edgeDF (r + 1) (r' + 1) α (σ s) z
    dd := fun s z => edgeDE (r + 1) (r' + 1) α (σ s) z
    y := fun s => Rqc.Drel (σ s) (haarCE (r + 1) (r' + 1) α ρ)
    H_nonneg := fun s A => bellHq_nonneg hq1 hR (hβ _) (hσ s)
    D_nonneg := fun s A => Drel_latIndepCE_nonneg A (hσ s)
    jj_nonneg := fun s z => edgeDF_nonneg _ _ α (hσ s) (hσt s) z
    dd_nonneg := fun s z => edgeDE_nonneg _ _ α (hσ s) (hσt s) z
    y_nonneg := ?_
    H_empty := fun s => bellHq_empty hq1 hR _ (hσ s)
    H_step := ?_
    D_local := fun s Γ U S _ hU hΓ hS => hlocal s Γ U S hU hΓ hS
    D_index := fun s A => Drel_latIndepCE_le_card hq1 A (hσ s) (hσt s)
    jj_le := fun s z _ => edgeDF_le_index hq z (hσ s) (hσt s)
    block := fun s g hg => edgeDF_le_block hq hΔ hgap hrk hR1 hβ (B.conn g hg) (B.self g hg) (hBmin g hg)
      (B.card_le g hg) hMK (hσ s) (hσt s)
    y_step := ?_
    y_le := ?_
    y_tree := ?_
    P_step := ?_
    P_empty := fun s => bellPq_empty_le hq1 (hσ s) (hσt s)
    H_le := fun s A _ => bellHq_le_weight hq hR hB hN A (hσ s) (hσt s)
    P_zero := ?_ }, fun s => rfl⟩
  · intro s
    rw [← hσh s]
    exact (isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α).Drel_nonneg_of_posDef (hσ s)
  · intro s A hA
    have hA1 : 1 ≤ A.card := Finset.card_pos.2 hA
    have hN4 : 4 * (1 + δ) ≤ δ * mixN δ := by
      unfold mixN
      rw [mul_div_cancel₀ _ hδ.ne']
    have hB16 : 16 * bellK0 r r' * Real.log q ≤ δ * mixB0 q r r' δ := by
      unfold mixB0
      rw [mul_div_cancel₀ _ hδ.ne']
    obtain ⟨hcM, hcP⟩ := stepBeta_cond (r := r) (r' := r') hq hδ hN hN4 htδ hB16 hA1
    have h := bellHq_avgGateCEw_le hq hR hm1 (by unfold mixR; linarith) ht hm (hβ A.card) hcM hcP G hE (hσ s)
    have hκ := stepKappa_le_mul (r := r) (r' := r') hq hR ht hB hN A.card
    have hD : 0 ≤ ∑ p ∈ SetChain.bd G A,
        Rqc.Drel (σ s) (latIndepCE (r + 1) (r' + 1) α (insert p.2 A) (σ s)) :=
      Finset.sum_nonneg fun p _ => Drel_latIndepCE_nonneg _ (hσ s)
    have h2 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hκ (Nat.cast_nonneg (reE G) : (0 : ℝ) ≤ reE G)) hD
    simp only [mixDC]
    rw [hσs, ← hEc]
    exact h.trans (add_le_add_right h2 _)
  · intro s
    have h := Drel_haarCE_avgGateCEw_le (r + 1) (r' + 1) α (reW G) hw0 hw1 (hσ s) (hσt s)
    rw [← hσs, hσh, hσh] at h
    have h2 := sum_edgeFinset_edgeDE G (r + 1) (r' + 1) α (σ s)
    have hEpos : (0 : ℝ) < reE G := by exact_mod_cast hE
    rw [h2, ← hEc, ← mul_assoc, one_div_mul_cancel hEpos.ne', one_mul]
    exact h
  · intro s
    have h := Drel_haarCE_le_index_n (r + 1) (r' + 1) α hq1 (hσ s) (hσt s)
    rw [hσh] at h
    refine h.trans (le_of_eq ?_)
    simp only [mixDC]
    unfold bellK0
    push_cast
    ring
  · intro s L hL _ _
    have h1 := Drel_haarCE_le_latIndepCE_univ (r + 1) (r' + 1) α (hσ s) (hσt s)
    rw [hσh] at h1
    have hU := connOn_of_isWindow hn hL
    have hΓ : (L.map edgeSym).toFinset.Nonempty := by
      obtain ⟨z, hz, _⟩ := (hU.2.1 ⟨0, by omega⟩).1 (Finset.mem_univ _)
      exact ⟨z, hz⟩
    have h2 := hlocal s _ _ _ hU hΓ subset_rfl
    have h3 := sum_toFinset_le_sum_map (edgeDF_nonneg (r + 1) (r' + 1) α (hσ s) (hσt s)) (L.map edgeSym)
    rw [List.map_map] at h3
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith)))
  · intro s A _
    simp only [mixDC]
    rw [hσs, ← hEc, bellPq_avgGateCEw hq G hE]
    refine Qe_mono_lam G ?_ (Nat.cast_nonneg _) (fun B => bellPq_nonneg hq1 B (hσ s)) A
    unfold stepLam
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro A
    have h0 : σ 0 = ρ := annChanW_zero _ _ α _ ρ
    have h1 := re_trace_bellK_le_of_latPair (hw A)
    simp only [mixDC]
    rw [h0]
    calc bellPq α A ρ ≤ (q : ℝ) ^ A.card * (9 * κs ^ A.card) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 9 * ((q : ℝ) * κs) ^ A.card := by rw [mul_pow]; ring
      _ ≤ 9 * b ^ A.card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by norm_num)

/-- **Sectors with both families of copies**: the inequalities (E1) to (E8) hold for every positive definite state with
small Bell weights. The constants depend on `q, k, r, r', κs` only. -/
theorem decayData_mixed (hq : 2 ≤ q) {r r' : ℕ} (hrk : (r + 1) + (r' + 1) ≤ k) {κs : ℝ} (hκ0 : 0 < κs) (hκ1 : κs < 1) :
    ∃ d : DC, d.Valid ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → d.a ≤ n → 2 ≤ n →
      ∀ (α : Type) [Fintype α] [DecidableEq α]
        (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
        ρ.PosDef → ρ.trace.re = 1 →
        (∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
          (latPair α A i j * ρ).trace.re ≤ 9 * κs ^ A.card) →
        ∃ Y : DecayData d G, ∀ t, Y.y t =
          Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) t ρ) (haarCE (r + 1) (r' + 1) α ρ) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨Δ, hΔ, hgapAll⟩ := exists_pathGapGe hq
  have hgap := hgapAll k
  have hbq : max 1 ((q : ℝ) * κs) < q := max_lt (by linarith) (by nlinarith)
  obtain ⟨δ, hδ, hlam, hroom⟩ := exists_mixDelta hq (le_max_left 1 ((q : ℝ) * κs)) hbq
  obtain ⟨m, t, hm1, hm, ht, htδ⟩ := exists_mixParams hδ
  obtain ⟨M, hM1, hMK, hV⟩ := exists_mixDC_valid hq k r r' hΔ (le_max_left 1 ((q : ℝ) * κs)) hδ hlam hroom ht m
  refine ⟨_, hV, ?_⟩
  intro n G _ hconn han hn α _ _ ρ hρ htr hw
  exact decayData_mixDC hq hrk hΔ hgap hκ0 (le_max_right _ _) hδ hm1 hm ht htδ hM1 hMK G hconn han hn α ρ hρ htr hw

end Instance

end StrongKDesign

end

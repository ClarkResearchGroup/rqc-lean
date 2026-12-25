import Designs.KCopies.Step1EntropyGrows.Production
import RqcLean.Entropy.JensenShannon.Bounds
import RqcLean.Entropy.JensenShannon.LogBound
import RqcLean.Entropy.JensenShannon.Metric
import Designs.KCopies.Step1EntropyGrows.SweepStates

/-!
# Entropy produced by a bounded-overlap sweep (Eisert notes Lemma 4.2, Jensen–Shannon route): superseded part

Companion of `Designs/KCopies/Step1EntropyGrows/Production.lean`,
which holds the declarations that the main line uses.

The bounds there have `JS(ρ_M, F_i ρ_M)` on the left. Here the left side is `D(ρ_M‖F_i ρ_M)`, for conditional
expectations with index constant `c ≥ 1` (`X ≤ c F_j X` for `X ⪰ 0`). The comparison `D(ρ‖σ) ≤ K · JS(ρ, σ)` for
`ρ ≤ c σ` holds with `K = 8 (c + 1)` (`Drel_le_mul_qjs`) and with `K = 10 + 52/5 · log c` (`Drel_le_log_mul_qjs`); the
argument is carried out for an abstract `K ≥ 0` and gives the constant `2 K g²`.

## Main declarations

* `sweepConstJSLog g c = 4 (5 + 26/5 · log c) g²`;
* for an abstract comparison constant `K`: `Drel_sweep_last_le_of_later_of_qjs_le` (one `i`, constant `2 K g`) and
  `sum_Drel_sweep_le_of_overlap_of_qjs_le` (sum form, constant `2 K g²`);
* with `16 (c + 1)`: `Drel_sweep_last_le_of_later_js` (one `i`), `sum_Drel_sweep_le_of_overlap_js` (sum form),
  `sum_Drel_sweep_le_vnEntropy_of_overlap_js` (entropy form, `ρ` a positive definite state);
* with `4 (5 + 26/5 · log c)`: `Drel_sweep_last_le_of_later_js_log`, `sum_Drel_sweep_le_of_overlap_js_log`,
  `sum_Drel_sweep_le_vnEntropy_of_overlap_js_log`.
-/

noncomputable section

namespace StrongKDesign

open Rqc
open Matrix
open scoped ComplexOrder

/-- **The sweep constant** `4 (5 + 26/5 · log c) g²` of Eisert Lemma 4.2 by the Jensen–Shannon route with the
logarithmic comparison `Drel_le_log_mul_qjs`. -/
def sweepConstJSLog (g : ℕ) (c : ℝ) : ℝ := 4 * (5 + 26 / 5 * Real.log c) * (g : ℝ) ^ 2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- **Eisert Lemma 4.2, one edge (Jensen–Shannon route), with an abstract comparison constant.** Let
`F₀, …, F_{M−1}` be conditional expectations with index constant `c` (`X ≤ c F_j X` for `X ⪰ 0`), and let `K ≥ 0`
be such that `D(ρ'‖σ') ≤ K · JS(ρ', σ')` for positive definite `ρ' ≤ c σ'` with `re tr ρ' = re tr σ'`. For `ρ ≻ 0`
and `i < M` such that at most `g` later updates `j > i` fail to commute with `F_i`:
`D(ρ_M‖F_i ρ_M) ≤ 2 K g Σ_{j∈S_i} D(ρ_j‖F_j ρ_j)`, where `S_i` is the set of those later updates. -/
theorem Drel_sweep_last_le_of_later_of_qjs_le
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c K : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hK0 : 0 ≤ K)
    (hK : ∀ ρ' σ' : Mat, ρ'.PosDef → σ'.PosDef → ρ'.trace.re = σ'.trace.re → (c • σ' - ρ').PosSemidef →
      Drel ρ' σ' ≤ K * qjs ρ' σ')
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosDef) {i : ℕ} (hi : i < M) (hg : ((sweepNonComm F M i).filter (i < ·)).card ≤ g) :
    Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      2 * K * g * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
        Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  have h := qjs_sweep_last_le_of_later F hF hρ hi hg
  have hRM := sweepState_posDef_trace F hF hρ M le_rfl
  have hFi := hF i hi
  have hL5 := hK _ _ hRM.1 (hFi.posDef hRM.1) (by rw [hFi.trace]) (hidx i hi _ hRM.1.posSemidef)
  calc _ ≤ K * qjs (sweepState F ρ M) (F i (sweepState F ρ M)) := hL5
    _ ≤ K * (2 * g * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
          Drel (sweepState F ρ j) (F j (sweepState F ρ j))) := mul_le_mul_of_nonneg_left h hK0
    _ = _ := by ring

/-- **Eisert Lemma 4.2, one edge (Jensen–Shannon route).** For conditional expectations `F₀, …, F_{M−1}` with
index constant `c ≥ 1`, `ρ ≻ 0` and `i < M` such that at most `g` later updates `j > i` fail to commute with `F_i`:
`D(ρ_M‖F_i ρ_M) ≤ 16 (c + 1) g Σ_{j∈S_i} D(ρ_j‖F_j ρ_j)`, where `S_i` is the set of those later updates. -/
theorem Drel_sweep_last_le_of_later_js
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosDef) {i : ℕ} (hi : i < M) (hg : ((sweepNonComm F M i).filter (i < ·)).card ≤ g) :
    Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      16 * (c + 1) * g * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
        Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  refine (Drel_sweep_last_le_of_later_of_qjs_le F hF (K := 8 * (c + 1)) (by linarith)
    (fun _ _ h1 h2 h3 h4 => Drel_le_mul_qjs h1 h2 h3 hc h4) hidx hρ hi hg).trans (le_of_eq ?_)
  ring

/-- **Eisert Lemma 4.2, one edge (Jensen–Shannon route, logarithmic constant).** Under the hypotheses of
`Drel_sweep_last_le_of_later_js`: `D(ρ_M‖F_i ρ_M) ≤ 4 (5 + 26/5 · log c) g Σ_{j∈S_i} D(ρ_j‖F_j ρ_j)`. -/
theorem Drel_sweep_last_le_of_later_js_log
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosDef) {i : ℕ} (hi : i < M) (hg : ((sweepNonComm F M i).filter (i < ·)).card ≤ g) :
    Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      4 * (5 + 26 / 5 * Real.log c) * g * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
        Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  have hlog := Real.log_nonneg hc
  refine (Drel_sweep_last_le_of_later_of_qjs_le F hF (K := 10 + 52 / 5 * Real.log c) (by linarith)
    (fun _ _ h1 h2 h3 h4 => Drel_le_log_mul_qjs h1 h2 h3 hc h4) hidx hρ hi hg).trans (le_of_eq ?_)
  ring

/-- **Eisert Lemma 4.2, sum form (Jensen–Shannon route), with one-sided overlaps and an abstract comparison
constant.** Let `F₀, …, F_{M−1}` be conditional expectations with index constant `c` (`X ≤ c F_j X` for `X ⪰ 0`)
such that each `F_i` fails to commute with at most `g` later and at most `g` earlier `F_j` (`j < M`), let `K ≥ 0` be
such that `D(ρ'‖σ') ≤ K · JS(ρ', σ')` for positive definite `ρ' ≤ c σ'` with `re tr ρ' = re tr σ'`, and let `ρ ≻ 0`,
`ρ_j = sweepState F ρ j`. Then `Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 2 K g² Σ_{j<M} D(ρ_j‖F_j ρ_j)`. -/
theorem sum_Drel_sweep_le_of_overlap_of_qjs_le
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c K : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hK0 : 0 ≤ K)
    (hK : ∀ ρ' σ' : Mat, ρ'.PosDef → σ'.PosDef → ρ'.trace.re = σ'.trace.re → (c • σ' - ρ').PosSemidef →
      Drel ρ' σ' ≤ K * qjs ρ' σ')
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hlater : ∀ i < M, ((sweepNonComm F M i).filter (i < ·)).card ≤ g)
    (hearlier : ∀ j < M, ((sweepNonComm F M j).filter (· < j)).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef) :
    ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      2 * K * (g : ℝ) ^ 2 * ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  have hDnn : ∀ j < M, 0 ≤ Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
    intro j hj
    obtain ⟨hpd, -⟩ := sweepState_posDef_trace F hF hρ j hj.le
    exact Drel_nonneg_of_trace_re_eq hpd ((hF j hj).posDef hpd) (by rw [(hF j hj).trace])
  have hcnt : ∀ j < M,
      ((Finset.range M).filter (fun i => j ∈ (sweepNonComm F M i).filter (i < ·))).card ≤ g := by
    intro j hj
    refine (Finset.card_le_card fun i hi => ?_).trans (hearlier j hj)
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_filter, mem_sweepNonComm] at hi
    exact Finset.mem_filter.2 ⟨mem_sweepNonComm.2 ⟨hi.1, Ne.symm hi.2.1.2⟩, hi.2.2⟩
  have hS : ∀ i < M, (sweepNonComm F M i).filter (i < ·) ⊆ Finset.range M := fun i _ j hj => by
    rw [Finset.mem_filter, mem_sweepNonComm] at hj
    exact Finset.mem_range.2 hj.1.1
  have hKg : 0 ≤ 2 * K * (g : ℝ) := mul_nonneg (mul_nonneg (by norm_num) hK0) (Nat.cast_nonneg _)
  calc ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M))
      ≤ ∑ i ∈ Finset.range M, 2 * K * (g : ℝ) * ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
          Drel (sweepState F ρ j) (F j (sweepState F ρ j)) :=
        Finset.sum_le_sum fun i hi => Drel_sweep_last_le_of_later_of_qjs_le F hF hK0 hK hidx hρ
          (Finset.mem_range.1 hi) (hlater i (Finset.mem_range.1 hi))
    _ = 2 * K * (g : ℝ) * ∑ i ∈ Finset.range M, ∑ j ∈ (sweepNonComm F M i).filter (i < ·),
          Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * K * (g : ℝ) * ((g : ℝ) * ∑ j ∈ Finset.range M,
          Drel (sweepState F ρ j) (F j (sweepState F ρ j))) :=
        mul_le_mul_of_nonneg_left (sum_sum_le_mul_sum_of_card_le (fun i => (sweepNonComm F M i).filter (i < ·))
          (fun j => Drel (sweepState F ρ j) (F j (sweepState F ρ j))) hS hDnn hcnt) hKg
    _ = 2 * K * (g : ℝ) ^ 2 * ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
        ring

/-- **Eisert Lemma 4.2, sum form (Jensen–Shannon route), with one-sided overlaps.** Let `F₀, …, F_{M−1}` be
conditional expectations with index constant `c ≥ 1` (`X ≤ c F_j X` for `X ⪰ 0`) such that each `F_i` fails to
commute with at most `g` later and at most `g` earlier `F_j` (`j < M`), and let `ρ ≻ 0`, `ρ_j = sweepState F ρ j`. Then
`Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 16 (c + 1) g² Σ_{j<M} D(ρ_j‖F_j ρ_j)`. -/
theorem sum_Drel_sweep_le_of_overlap_js
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hlater : ∀ i < M, ((sweepNonComm F M i).filter (i < ·)).card ≤ g)
    (hearlier : ∀ j < M, ((sweepNonComm F M j).filter (· < j)).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef) :
    ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      sweepConstJS g c * ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  refine (sum_Drel_sweep_le_of_overlap_of_qjs_le F hF (K := 8 * (c + 1)) (by linarith)
    (fun _ _ h1 h2 h3 h4 => Drel_le_mul_qjs h1 h2 h3 hc h4) hidx hlater hearlier hρ).trans (le_of_eq ?_)
  unfold sweepConstJS
  ring

/-- **Eisert Lemma 4.2, sum form (Jensen–Shannon route, logarithmic constant), with one-sided overlaps.** Under
the hypotheses of `sum_Drel_sweep_le_of_overlap_js`:
`Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 4 (5 + 26/5 · log c) g² Σ_{j<M} D(ρ_j‖F_j ρ_j)`. -/
theorem sum_Drel_sweep_le_of_overlap_js_log
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hlater : ∀ i < M, ((sweepNonComm F M i).filter (i < ·)).card ≤ g)
    (hearlier : ∀ j < M, ((sweepNonComm F M j).filter (· < j)).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef) :
    ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      sweepConstJSLog g c * ∑ j ∈ Finset.range M, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  have hlog := Real.log_nonneg hc
  refine (sum_Drel_sweep_le_of_overlap_of_qjs_le F hF (K := 10 + 52 / 5 * Real.log c) (by linarith)
    (fun _ _ h1 h2 h3 h4 => Drel_le_log_mul_qjs h1 h2 h3 hc h4) hidx hlater hearlier hρ).trans (le_of_eq ?_)
  unfold sweepConstJSLog
  ring

/-- **Eisert Lemma 4.2 (4.11), Jensen–Shannon route, with one-sided overlaps.** Under the hypotheses of
`sum_Drel_sweep_le_of_overlap_js`, for a positive definite state `ρ`:
`Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 16 (c + 1) g² (S(ρ_M) − S(ρ))`. -/
theorem sum_Drel_sweep_le_vnEntropy_of_overlap_js
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hlater : ∀ i < M, ((sweepNonComm F M i).filter (i < ·)).card ≤ g)
    (hearlier : ∀ j < M, ((sweepNonComm F M j).filter (· < j)).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      sweepConstJS g c * (vnEntropy (sweepState F ρ M) - vnEntropy ρ) := by
  have h := sum_Drel_sweep_le_of_overlap_js F hF hc hidx hlater hearlier hρ
  rwa [sum_Drel_sweepState_eq_vnEntropy_sub F hF hρ htr] at h

/-- **Eisert Lemma 4.2 (4.11), Jensen–Shannon route with the logarithmic constant, with one-sided overlaps.**
Under the hypotheses of `sum_Drel_sweep_le_of_overlap_js`, for a positive definite state `ρ`:
`Σ_{i<M} D(ρ_M‖F_i ρ_M) ≤ 4 (5 + 26/5 · log c) g² (S(ρ_M) − S(ρ))`. -/
theorem sum_Drel_sweep_le_vnEntropy_of_overlap_js_log
    (F : ℕ → Mat →ₗ[ℂ] Mat) {M g : ℕ} {c : ℝ}
    (hF : ∀ j < M, IsCondExp (F j)) (hc : 1 ≤ c)
    (hidx : ∀ j < M, ∀ X : Mat, X.PosSemidef → (c • F j X - X).PosSemidef)
    (hlater : ∀ i < M, ((sweepNonComm F M i).filter (i < ·)).card ≤ g)
    (hearlier : ∀ j < M, ((sweepNonComm F M j).filter (· < j)).card ≤ g) {ρ : Mat} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    ∑ i ∈ Finset.range M, Drel (sweepState F ρ M) (F i (sweepState F ρ M)) ≤
      sweepConstJSLog g c * (vnEntropy (sweepState F ρ M) - vnEntropy ρ) := by
  have h := sum_Drel_sweep_le_of_overlap_js_log F hF hc hidx hlater hearlier hρ
  rwa [sum_Drel_sweepState_eq_vnEntropy_sub F hF hρ htr] at h

end StrongKDesign

end

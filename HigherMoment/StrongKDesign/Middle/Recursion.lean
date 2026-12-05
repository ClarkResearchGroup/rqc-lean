import RqcLean.Analysis.RelaxRec
import StrongKDesign.MiddleConst

/-!
# The sweep recursion of the ordinary sector and of the small-system case (Eisert Cor 4.5)

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P7; EIS (`Notes/strong_designs_lattice_rewrite.pdf`)
Corollary 4.5 and (4.27). This file is the real-number part of P7: it takes as hypotheses the per-sweep inequalities
that P4 (Lemma 4.3 on path blocks), P5 (Lemma 4.4, additive gluing) and P6 (Lemma 4.2 on brickwork) provide, and
returns the number of sweeps with the explicit constants of `StrongKDesign/MiddleConstStatement.lean`.

Write `x_s = D(ρ_s‖E ρ_s)` after `s` sweeps and `σ_s = Σ_e D(ρ_{s+1}‖E_e ρ_{s+1})` (sum over the path edges at the
end of sweep `s + 1`). Then:
* Lemma 4.2 (P6, Jensen–Shannon route): `σ_s ≤ P (x_s − x_{s+1})` with `P ≤ midPsweep`;
* large system, ordinary sector (Lemmas 4.4 and 4.3, P5 and P4): `x_{s+1} ≤ 2 K σ_s + β`, with block
  coefficient `K ≤ midKblk`, the factor 2 for the path-edge congestion, and the additive gluing error `β`;
* small system `n < 2ℓ` (Lemma 4.3 on the whole path, any sector): `x_{s+1} ≤ K σ_s`.

## Main results

* `midStep_large`, `midStep_small`: these combine to the relaxation step
  `x_{s+1} ≤ c (x_s − x_{s+1}) + β` with `c = midA` (large) or `c = midA0` (small);
* `midRec_le`: for any rate `0 ≤ c ≤ A` and `N ≥ (1 + A) Λ` sweeps (`Λ = midLam`),
  `x_N ≤ tmin / (4 k n log q) · x_0 + β`;
* `midRec_le_half`: with the index bound `x_0 ≤ 2 k n log q` (Eisert (4.8)), `x_N ≤ tmin/2 + β`;
* **`midCor45_large`**: ordinary sector, `N ≥ Nmid` sweeps, `β ≤ tmin/2`: `x_N ≤ tmin`;
* **`midCor45_small`**: small system, `N ≥ midNq` sweeps (in particular `N ≥ Nmid` when `k ≥ 2`, and
  `N ≥ midNord`): `x_N ≤ tmin / 2`.

Here `tmin = midTmin k θ = 2θ²/4^{⌊k/2⌋}`, `n = L^D`, and `Δ` bounds the path gap for paths of ALL lengths
(`PathGapGe q k Δ`). The sweep constant `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2
via the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison
`D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`).
-/

noncomputable section

namespace StrongKDesign

open Rqc

variable {L D q k : ℕ} {Δ θ : ℝ}

/-- One sweep on a large system, ordinary sector: Lemma 4.4 with additive gluing error `β` and Lemma 4.3 on
blocks (`x' ≤ 2 K σ + β`, congestion 2), with Lemma 4.2 (`σ ≤ P (x − x')`), give `x' ≤ midA (x − x') + β`.
The sweep constant `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem midStep_large {x x' σ K P β : ℝ} (hK0 : 0 ≤ K)
    (hK : K ≤ midKblk L D q k Δ θ) (hP0 : 0 ≤ P) (hP : P ≤ midPsweep D q k) (hmono : x' ≤ x)
    (hglue : x' ≤ 2 * K * σ + β) (hsweep : σ ≤ P * (x - x')) :
    x' ≤ midA L D q k Δ θ * (x - x') + β := by
  have hd : 0 ≤ x - x' := by linarith
  have hKb : 0 ≤ midKblk L D q k Δ θ := le_trans hK0 hK
  have h1 : K * σ ≤ K * (P * (x - x')) := mul_le_mul_of_nonneg_left hsweep hK0
  have h2 : K * (P * (x - x')) ≤ midKblk L D q k Δ θ * (midPsweep D q k * (x - x')) :=
    mul_le_mul hK (mul_le_mul_of_nonneg_right hP hd) (mul_nonneg hP0 hd) hKb
  have h3 : 0 ≤ midKblk L D q k Δ θ * (midPsweep D q k * (x - x')) :=
    mul_nonneg hKb (mul_nonneg midPsweep_nonneg hd)
  unfold midA midA0
  nlinarith

/-- One sweep on a small system (Lemma 4.3 on the whole path, any sector: `x' ≤ K σ`), with Lemma 4.2
(`σ ≤ P (x − x')`): `x' ≤ midA0 (x − x')`.
The sweep constant `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem midStep_small {x x' σ K P : ℝ} (hK0 : 0 ≤ K)
    (hK : K ≤ midKblk L D q k Δ θ) (hP0 : 0 ≤ P) (hP : P ≤ midPsweep D q k) (hmono : x' ≤ x)
    (hblock : x' ≤ K * σ) (hsweep : σ ≤ P * (x - x')) :
    x' ≤ midA0 L D q k Δ θ * (x - x') := by
  have hd : 0 ≤ x - x' := by linarith
  have hKb : 0 ≤ midKblk L D q k Δ θ := le_trans hK0 hK
  have h1 : K * σ ≤ K * (P * (x - x')) := mul_le_mul_of_nonneg_left hsweep hK0
  have h2 : K * (P * (x - x')) ≤ midKblk L D q k Δ θ * (midPsweep D q k * (x - x')) :=
    mul_le_mul hK (mul_le_mul_of_nonneg_right hP hd) (mul_nonneg hP0 hd) hKb
  unfold midA0
  nlinarith

/-- The relaxation recursion with rate `0 ≤ c ≤ A` and `N ≥ (1 + A) Λ` sweeps:
`x_N ≤ tmin / (4 k n log q) · x_0 + β` (`n = L^D`, `Λ = midLam`). -/
theorem midRec_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    {x : ℕ → ℝ} {c A β : ℝ} (hc : 0 ≤ c) (hcA : c ≤ A) (hβ : 0 ≤ β) (hx0 : 0 ≤ x 0) {N : ℕ}
    (hN : (1 + A) * midLam L D q k θ ≤ N) (h : ∀ s < N, x (s + 1) ≤ c * (x s - x (s + 1)) + β) :
    x N ≤ midTmin k θ / (4 * (k : ℝ) * (L : ℝ) ^ D * Real.log q) * x 0 + β := by
  have hΛ := midLam_pos hq hk hL hD hθ hθ2
  have hN' : (1 + c) * midLam L D q k θ ≤ N :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hΛ.le) hN
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hX : 0 < 4 * (k : ℝ) * (L : ℝ) ^ D * Real.log q :=
    mul_pos (mul_pos (mul_pos (by norm_num) hk0) (pow_pos hL0 D)) (log_q_pos hq)
  exact relax_rec_le_of_log hc hβ hX (midTmin_pos hθ) hx0 hN' h

/-- With the index bound `x_0 ≤ 2 k n log q` (Eisert (4.8); for `r ≤ k` copies the index of the global twirl is
at most `q^{2rn}`), rate `0 ≤ c ≤ A` and `N ≥ (1 + A) Λ` sweeps: `x_N ≤ tmin/2 + β`. -/
theorem midRec_le_half (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    {x : ℕ → ℝ} {c A β : ℝ} (hc : 0 ≤ c) (hcA : c ≤ A) (hβ : 0 ≤ β) (hx0 : 0 ≤ x 0)
    (hxI : x 0 ≤ 2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q) {N : ℕ}
    (hN : (1 + A) * midLam L D q k θ ≤ N) (h : ∀ s < N, x (s + 1) ≤ c * (x s - x (s + 1)) + β) :
    x N ≤ midTmin k θ / 2 + β := by
  have h1 := midRec_le hq hk hL hD hθ hθ2 hc hcA hβ hx0 hN h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hX : 0 < 4 * (k : ℝ) * (L : ℝ) ^ D * Real.log q :=
    mul_pos (mul_pos (mul_pos (by norm_num) hk0) (pow_pos hL0 D)) (log_q_pos hq)
  have ht := midTmin_pos (k := k) hθ
  have h2 : midTmin k θ / (4 * (k : ℝ) * (L : ℝ) ^ D * Real.log q) * x 0 ≤ midTmin k θ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hX (by norm_num)]
    nlinarith
  linarith

/-- **Eisert Cor 4.5, ordinary sector on a large system.** Suppose that for every sweep `s < N`:
the entropy does not increase (`x_{s+1} ≤ x_s`), Lemmas 4.4 and 4.3 give `x_{s+1} ≤ 2 K σ_s + β`, and Lemma 4.2
gives `σ_s ≤ P (x_s − x_{s+1})`, with `0 ≤ K ≤ midKblk`, `0 ≤ P ≤ midPsweep` and `0 ≤ β ≤ tmin/2`. With the index
bound `x_0 ≤ 2 k n log q` and `N ≥ Nmid` sweeps, `x_N ≤ tmin`.
Here `Δ` bounds the path gap for paths of ALL lengths. The sweep constant `midPsweep` is `4 (5 + (104/5) k ln q) g²`
(`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the
logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem midCor45_large (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) {x σ : ℕ → ℝ} {K P β : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ midKblk L D q k Δ θ) (hP0 : 0 ≤ P)
    (hP : P ≤ midPsweep D q k) (hβ0 : 0 ≤ β) (hβ : β ≤ midTmin k θ / 2) (hx0 : 0 ≤ x 0)
    (hxI : x 0 ≤ 2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q) {N : ℕ} (hN : Nmid L D q k Δ θ ≤ N)
    (hmono : ∀ s < N, x (s + 1) ≤ x s) (hglue : ∀ s < N, x (s + 1) ≤ 2 * K * σ s + β)
    (hsweep : ∀ s < N, σ s ≤ P * (x s - x (s + 1))) : x N ≤ midTmin k θ := by
  have hN' : (1 + midA L D q k Δ θ) * midLam L D q k θ ≤ N :=
    le_trans le_midNord (by exact_mod_cast le_trans midNord_le_Nmid hN)
  have hstep : ∀ s < N, x (s + 1) ≤ midA L D q k Δ θ * (x s - x (s + 1)) + β := fun s hs =>
    midStep_large hK0 hK hP0 hP (hmono s hs) (hglue s hs) (hsweep s hs)
  have hA0 : 0 ≤ midA L D q k Δ θ :=
    le_trans (midA0_nonneg hq hΔ) (midA0_le_midA hq hΔ)
  have := midRec_le_half hq hk hL hD hθ hθ2 hA0 le_rfl hβ0 hx0 hxI hN' hstep
  linarith

/-- **Eisert Cor 4.5, small system** (`n < 2ℓ`, any sector): Lemma 4.3 on the whole path gives
`x_{s+1} ≤ K σ_s`, Lemma 4.2 gives `σ_s ≤ P (x_s − x_{s+1})`; with `0 ≤ K ≤ midKblk`, `0 ≤ P ≤ midPsweep`, the index
bound `x_0 ≤ 2 k n log q` and `(1 + midA0) Λ ≤ N` (for instance `N ≥ midNq`, `N ≥ midNord` or, when `k ≥ 2`,
`N ≥ Nmid`), `x_N ≤ tmin / 2`. There is no precision floor.
Here `Δ` bounds the path gap for paths of ALL lengths. The sweep constant `midPsweep` is `4 (5 + (104/5) k ln q) g²`
(`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the
logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem midCor45_small (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) {x σ : ℕ → ℝ} {K P : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ midKblk L D q k Δ θ) (hP0 : 0 ≤ P)
    (hP : P ≤ midPsweep D q k) (hx0 : 0 ≤ x 0)
    (hxI : x 0 ≤ 2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q) {N : ℕ}
    (hN : (1 + midA0 L D q k Δ θ) * midLam L D q k θ ≤ N)
    (hmono : ∀ s < N, x (s + 1) ≤ x s) (hblock : ∀ s < N, x (s + 1) ≤ K * σ s)
    (hsweep : ∀ s < N, σ s ≤ P * (x s - x (s + 1))) : x N ≤ midTmin k θ / 2 := by
  have hstep : ∀ s < N, x (s + 1) ≤ midA0 L D q k Δ θ * (x s - x (s + 1)) + 0 := fun s hs => by
    rw [add_zero]
    exact midStep_small hK0 hK hP0 hP (hmono s hs) (hblock s hs) (hsweep s hs)
  have := midRec_le_half hq hk hL hD hθ hθ2 (midA0_nonneg hq hΔ) le_rfl le_rfl hx0 hxI hN hstep
  linarith

/-- The sweep count of `midCor45_small` is covered by `midNq`. -/
theorem le_of_midNq_le {N : ℕ} (hN : midNq L D q k Δ θ ≤ N) :
    (1 + midA0 L D q k Δ θ) * midLam L D q k θ ≤ N :=
  le_trans le_midNq (by exact_mod_cast hN)

/-- The sweep count of `midCor45_small` is covered by `midNord` (since `midA0 ≤ midA` and `Λ > 0`), hence by
`Nmid`. -/
theorem le_of_midNord_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) {N : ℕ} (hN : midNord L D q k Δ θ ≤ N) :
    (1 + midA0 L D q k Δ θ) * midLam L D q k θ ≤ N := by
  have hΛ := midLam_pos hq hk hL hD hθ hθ2
  have h1 : (1 + midA0 L D q k Δ θ) * midLam L D q k θ ≤ (1 + midA L D q k Δ θ) * midLam L D q k θ :=
    mul_le_mul_of_nonneg_right (by linarith [midA0_le_midA (L := L) (D := D) (k := k) (θ := θ) hq hΔ]) hΛ.le
  exact le_trans h1 (le_trans le_midNord (by exact_mod_cast hN))

end StrongKDesign

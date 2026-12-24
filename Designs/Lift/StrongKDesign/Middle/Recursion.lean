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

* `midRec_le`: for any rate `0 ≤ c ≤ A` and `N ≥ (1 + A) Λ` sweeps (`Λ = midLam`),
  `x_N ≤ tmin / (4 k n log q) · x_0 + β`;
* `midRec_le_half`: with the index bound `x_0 ≤ 2 k n log q` (Eisert (4.8)), `x_N ≤ tmin/2 + β`;

Here `tmin = midTmin k θ = 2θ²/4^{⌊k/2⌋}`, `n = L^D`, and `Δ` bounds the path gap for paths of ALL lengths
(`PathGapGe q k Δ`). The sweep constant `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2
via the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison
`D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`).
-/

noncomputable section

namespace StrongKDesign

open Rqc

variable {L D q k : ℕ} {Δ θ : ℝ}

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

end StrongKDesign

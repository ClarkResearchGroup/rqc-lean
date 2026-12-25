import RqcLean.Analysis.RelaxRec
import Designs.Constants.Basic

/-!
# The relaxation recursion of the middle part with explicit constants (Eisert Cor 4.5)

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P7; EIS (`Notes/strong_designs_lattice_rewrite.pdf`)
Corollary 4.5 and (4.27). This file is the real-number part: it takes the relaxation step as a hypothesis and returns
the number of steps with the explicit constants of `Designs/Constants/BasicStatement.lean`.

Write `x_s = D(ρ_s‖E ρ_s)` after `s` sweeps (or windows). The entropy produced by a sweep (Lemma 4.2) and the static
bounds (Lemmas 4.3 and 4.4) give `x_{s+1} ≤ c (x_s − x_{s+1}) + β` with a rate `c` and a gluing error `β`; see
`Designs/Strong/Additive/HigherMoments/Criteria/MixedSectors.lean`, which applies `midRec_le_half` at `L = n`, `D = 1`.

## Main results

* `midRec_le`: for any rate `0 ≤ c ≤ A` and `N ≥ (1 + A) Λ` sweeps (`Λ = midLam`),
  `x_N ≤ tmin / (4 k n log q) · x_0 + β`;
* `midRec_le_half`: with the index bound `x_0 ≤ 2 k n log q` (Eisert (4.8)), `x_N ≤ tmin/2 + β`.

Here `tmin = midTmin k θ = 2θ²/4^{⌊k/2⌋}` and `n = L^D`.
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

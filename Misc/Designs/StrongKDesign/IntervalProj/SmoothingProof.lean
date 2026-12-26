import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Misc.Designs.StrongKDesign.IntervalProj.Numerics
import Misc.Designs.StrongKDesign.IntervalProj.Statement

/-!
# Weak `k`-designs in relative error from a fixed sweep, by smoothing

Let `G` be a connected graph on `n ≥ 2` sites with maximum degree at most `Δ`, and let a fixed sweep fire every edge of `G` once, in
at most `χ` layers. Then
`C (k L log (1 + n / L) + log (1/ε))` sweeps, `L = log (2k)`, give a weak `k`-design with relative error `ε`. The constant `C`
depends on `q`, `Δ` and `χ` only.

## Main results

* `weakRelSweep_smoothing : WeakRelSweepSmoothing`.

Superseded: `IntervalProj.weakRelSweep` (`Designs/Weak/Relative/HigherMoments/Criteria/Proof.lean`) has the smaller
count `k min(L, n) + L log n + log (1/ε)`, as a special case of `relKDesign`. The proof here is independent of that
one and does not use the merging of blocks.

Proof. For `n` below a multiple of `L` the contraction in Hilbert–Schmidt norm suffices. For larger `n` the Choi
matrix is the state of two copies of the sites after gates on the left copy, and `4 l + s` sweeps are `l` sweeps on
two copies, `s` sweeps on the left copy and `l` sweeps on two copies. The sweeps on two copies smooth the state, the
other sweeps contract. This bounds the Choi matrix of `k` copies, and `relDesignLe_iff_weakRelLe` gives the orders
below `k` as well.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

namespace IntervalProj

open StrongDesign

theorem sweepRate_pos (g : ℕ) (γ : ℝ) : 0 < sweepRate g γ := by unfold sweepRate; positivity

/-- **Weak `k`-designs in relative error from a fixed sweep**, by smoothing the Choi matrix. -/
theorem weakRelSweep_smoothing : WeakRelSweepSmoothing := by
  intro q Δ χ hq
  obtain ⟨γ, hγ, hgap⟩ := exists_pathGapGe hq
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · refine ⟨1, one_pos, fun k n G _ B t W₀ W₁ L S ε hk hn hG hdeg hB hS hε hε1 ht => ?_⟩
    exact absurd (one_le_of_degree hn hG hdeg) (by omega)
  have hs := one_lt_wS (χ := χ) hΔ hγ
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlam : 0 ≤ Real.log q := (Real.log_pos hq1).le
  have hσ : 0 < Real.log (wS Δ χ γ) := Real.log_pos hs
  have hτ : 0 ≤ Real.log (stepK (wS Δ χ γ)) := Real.log_nonneg (one_le_stepK hs)
  have hκ := sweepRate_pos (2 * Δ) γ
  have hμ : 0 < Real.log (1 / sweepRate (2 * Δ) γ) :=
    Real.log_pos ((one_lt_div hκ).2 (sweepRate_lt_one (by omega) hγ))
  refine ⟨cRel (Real.log q) (Real.log (wS Δ χ γ)) (Real.log (stepK (wS Δ χ γ))) (Real.log (1 / sweepRate (2 * Δ) γ)),
    cRel_pos hlam hσ hτ hμ, fun k n G _ B t W₀ W₁ L S ε hk hn hG hdeg hB hS hε hε1 ht => ?_⟩
  replace hgap := hgap k
  have hfo := hB.firesOnce
  have hwin := hfo.isWindow hG
  have hsl := hfo.siteLe hdeg
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hh : (0 : ℝ) < ((q : ℝ) ^ n) ^ k := by positivity
  have hlogh : Real.log (((q : ℝ) ^ n) ^ k) = k * n * Real.log q := by
    rw [Real.log_pow, Real.log_pow]; ring
  have hM : 0 ≤ ε / ((q : ℝ) ^ n) ^ k := by positivity
  have hMε : ε / ((q : ℝ) ^ n) ^ k * ((q : ℝ) ^ n) ^ k ≤ ε := by rw [div_mul_cancel₀ _ hh.ne']
  obtain ⟨b, hb1, hb, hLb, hb9⟩ := exists_block hk
  have hbq : 24 * k ^ 2 ≤ q ^ b := hb.trans (Nat.pow_le_pow_left hq b)
  rw [mergeCount] at ht
  refine (isRelativeDesign_circuitLaw_iff (by omega) S k ε).2 ?_
  refine (relDesignLe_iff_weakRelLe (q := q) (by omega) k S ε).1
    (weakRelLe_of_op k (by omega) hγ hgap hk hn hG hdeg hfo hS hM hMε ?_)
  by_cases hbn : b ≤ n
  · obtain ⟨m, hm1, hmG, hmx⟩ := exists_power (q := q) (by omega) hk hb9 hs
    obtain ⟨l, s, hls, hexp⟩ := exists_count_large hlam hσ hτ hμ hk hm1 hmx
      (hLb.trans (by exact_mod_cast hbn)) hE ht
    rw [← hls]
    refine op_bound_large k (by omega) hγ hgap hk hn hΔ hwin hsl hB.2.2.2 hb1 hbn hbq hm1 hmG l s hM ?_
    refine large_num hs hκ hh hε ?_
    rw [hlogh]
    exact hexp
  · refine op_bound_small k hγ hgap hk hn hΔ hwin hsl t hM (small_num hκ hh hε ?_)
    rw [hlogh]
    refine count_small hlam hσ hτ hμ hk (le_trans ?_ hb9) hE ht
    exact_mod_cast (not_le.1 hbn).le

end IntervalProj

end StrongKDesign

end

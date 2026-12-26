import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.Submultiplicative
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.SmallSystems
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.Growth
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.MixedDecay
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.OneKindDecay
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.SectorError

/-!
# The middle theorem polynomial in `k`

If `T₁` uniformly random edges of a connected graph `G` have `(1,1)` parallel error at most `β²/(64 k²)`, then
`T₁ + pkCount` of them have parallel error at most `β` in every sector `p + p' ≤ k`.

* `n < pkL`: Hilbert–Schmidt contraction alone (`aFwdLe_smallN`).
* Sectors `p = 0` or `p' = 0`: entropy decay (`Drel_oneKind_le`), no seed needed.
* Other sectors: the seed, `pkGrowth + pkDecay` gates that bring every traceless part within relative entropy `β²/16`
  (`Drel_traceless_le`), and `pkContr` contracting gates, combined by `parErrLe_iidLawW_of_filtered`.

## Main results

* `Drel_traceless_le`: growth and decay for a traceless state whose Bell weights are at most `D₀ α^|A|`;
* **`aFwdLe_of_seed_polyK`**.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SweepColour

variable {n q k : ℕ} {Δ : ℝ}

/-- **Entropy decay of one traceless part.** -/
theorem Drel_traceless_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c)
    {t D₀ : ℝ} (ht : 0 < t) (hL : pkL n q k Δ t ≤ n) (hD : 1 ≤ D₀) {p r : ℕ} (hpr : p + r ≤ k) (β : Type)
    [Fintype β] [DecidableEq β] (σ : Matrix (PReg n q p r × β) (PReg n q p r × β) ℂ)
    (hσ : σ ∈ Rqc.stateSet (PReg n q p r × β)) (hh : harmProj n q p r β * σ = σ)
    (hcap : CapH n q (fun A => D₀ * colourAlpha q k ^ A.card) p r β σ) {s : ℕ}
    (hs : pkGrowth n q k (reE G) c Δ t D₀ + pkDecay n q k (reE G) c Δ t ≤ s) :
    Rqc.Drel (annChanW p r β (reW G) s σ) (haarCE p r β (annChanW p r β (reW G) s σ)) ≤ t := by
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  match p, r, σ, hσ, hh, hcap, hpr with
  | 0, _, _, hσ, _, _, hpr =>
    exact Drel_oneKind_le hq hk hΔ hgap hconn hc ht hL (Or.inl rfl) hpr hσ ((Nat.le_add_left _ _).trans hs)
  | _ + 1, 0, _, hσ, _, _, hpr =>
    exact Drel_oneKind_le hq hk hΔ hgap hconn hc ht hL (Or.inr rfl) hpr hσ ((Nat.le_add_left _ _).trans hs)
  | a + 1, b + 1, σ, hσ, hh, hcap, hpr =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans hs)
    have hd : pkDecay n q k (reE G) c Δ t ≤ d := Nat.le_of_add_le_add_left hs
    refine Drel_annChanW_le_of_mixId hw0 hw1 _ one_pos hσ fun δ hδ0 hδ1 _ => ?_
    rw [annChanW_add]
    refine Drel_mixed_le_of_cap hq hk hΔ hgap hconn hc ht hL (by omega)
      (posDef_annChanW _ _ β _ hw0 hw1 _ (Rqc.posDef_mixId hσ.1 hσ.2 hδ0 hδ1)) ?_ (fun u S _ hS => ?_) hd
    · rw [trace_annChanW _ _ β _ hw1]
      exact Rqc.re_trace_mixId hσ.2 δ
    · rw [← annChanW_add]
      refine bellK_annChanW_mixId_le hq hk hn hconn hc hσ hh hD hcap hδ0.le hδ1 ?_ S hS
      refine (Nat.le_ceil _).trans ?_
      exact Nat.cast_le.2 (Nat.le_add_right (pkGrowth n q k (reE G) c Δ t D₀) u)

/-- **The middle theorem.** -/
theorem aFwdLe_of_seed_polyK (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c)
    (hc1 : 1 ≤ c) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {T₁ m : ℕ}
    (hseed : ParErrLe (iidLawW n q (reW G) T₁) 1 1 (β ^ 2 / (64 * (k : ℝ) ^ 2)))
    (hm : T₁ + pkCount n q k (reE G) c Δ β ≤ m) : AFwdLe (iidLawW n q (reW G) m) k β := by
  have hE := reE_pos hn hconn
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) hE
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have ht : 0 < β ^ 2 / 16 := by positivity
  intro p p' hpk
  by_cases hL : pkL n q k Δ (β ^ 2 / 16) ≤ n
  · unfold pkCount at hm
    rw [ite_eq_left hL] at hm
    set D₀ : ℝ := max 4 (β ^ 2 / (64 * (k : ℝ) ^ 2))⁻¹ with hD₀
    by_cases h0 : p = 0 ∨ p' = 0
    · -- one kind of copy
      refine parErrLe_iidLawW_of_Drel (reW G) hw0 hw1 m p p' hβ0.le fun α _ _ σ hσ _ => ?_
      refine (Drel_oneKind_le hq hk hΔ hgap hconn hc ht hL h0 hpk hσ (by omega)).trans ?_
      linarith only [sq_nonneg β]
    · -- both kinds of copies
      have hg0 := mlGap_pos hΔ hE c
      have hg1 := mlGap_le_one hq (by omega : 1 ≤ k) hΔ hgap hn hconn hc
      have hz0 : 0 < β ^ 2 / (64 * (k : ℝ) ^ 2) := by positivity
      have hz1 : 8 * ((p : ℝ) * p') * (β ^ 2 / (64 * (k : ℝ) ^ 2)) ≤ 1 := by
        have h1 : (p : ℝ) * p' ≤ k * k :=
          mul_le_mul (by exact_mod_cast (by omega : p ≤ k)) (by exact_mod_cast (by omega : p' ≤ k))
            (Nat.cast_nonneg _) hk0.le
        have h2 : β ^ 2 ≤ 1 := pow_le_one₀ hβ0.le hβ1
        have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg β)
        have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hk0.le hk0.le)
        have h5 : 0 ≤ (k : ℝ) * k := mul_nonneg hk0.le hk0.le
        rw [← mul_div_assoc, div_le_one (by positivity)]
        linarith only [h3, h4, h5]
      refine parErrLe_iidLawW_of_le hw0 hw1
        (T := T₁ + (pkGrowth n q k (reE G) c Δ (β ^ 2 / 16) D₀ + pkDecay n q k (reE G) c Δ (β ^ 2 / 16)) +
          pkContr k (reE G) c Δ β) (by omega) ?_
      refine parErrLe_iidLawW_of_filtered (t := β ^ 2 / 16)
        (c := (1 - mlGap Δ (reE G) c) ^ pkContr k (reE G) c Δ β) hq hk (by omega) hpk hw0 hw1 hβ0 hz0 hz1 hseed
        ht.le (pow_nonneg (sub_nonneg.2 hg1) _) ?_ ?_ ?_ (le_of_eq (by ring))
        (one_sub_mlGap_pow_mul_le (by omega) hβ0 hg0 hg1 le_rfl)
      · intro P R hPR β' _ _ σ hσ hh hcap
        exact Drel_traceless_le hq hk hΔ hgap hn hconn hc ht hL
          ((by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)) hPR β' σ hσ hh hcap le_rfl
      · intro β' _ _ X hX
        have h := hsN_annChanW_sub_haarCE_le hq hΔ hgap (by omega : 1 ≤ p + p') hpk hn hconn hc β'
          (pkContr k (reE G) c Δ β) X
        rwa [hX, sub_zero] at h
      · refine le_of_eq ?_
        rw [← mul_div_assoc, div_pow, div_eq_div_iff (by positivity) (by positivity)]
        ring
  · unfold pkCount at hm
    rw [ite_eq_right hL] at hm
    exact parErrLe_iidLawW_of_le hw0 hw1 (by omega)
      (aFwdLe_smallN hq (by omega) hΔ hgap hn hconn hc hc1 hβ0 hβ1 (Nat.le_ceil _) p p' hpk)

end StrongKDesign

end

import Architectures.Matchings.Complete.SeedLaw
import StrongKDesign.Matching.HeadlineStatement
import StrongKDesign.Matching.Main
import StrongKDesign.Matching.LawSpace
import StrongKDesign.Cascade.Proof
import StrongKDesign.Middle.PathGapSanity
import StrongKDesign.Middle.PathGapPos

/-!
# Strong `k`-designs from independent random matchings

`T` layers of independent uniform maximum matchings of the complete graph are split in two halves. Each half is a
two-copy seed (`matchingSeed`) followed by the middle theorem (`middleMatching`) with accuracy `θ = ε² / (8(2k+1)²)`,
so it has small parallel error in every sector `p + p' ≤ k`, also for its inverse law, which is the same law. The
two-block lift (`sErrLe_of_measure`) joins them.

## Main results

* **`matchingDesign : MatchingDesign`**: strong error `ε` for `T ≥ C k log(2k) log(2nk/ε)` layers;
* `matchingDesignGap : MatchingDesignGap`: the same without a gap hypothesis, `C` depending on `q` and `k`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The two-block lift for two independent halves of the matching circuit. -/
theorem sErrLe_matchLaw_of_aFwdLe {n q k T₁ T₂ : ℕ} {θ : ℝ} (h₁ : AFwdLe (matchLaw n q T₁) k θ)
    (h₂ : AFwdLe (matchLaw n q T₂) k θ) :
    SErrLe (matchLaw n q (T₁ + T₂)) k ((2 * k + 1) * (√(2 * θ) + √(2 * θ))) := by
  rw [sErrLe_matchLaw_add_iff]
  exact sErrLe_of_measure (matchMeasure n q T₁) (matchMeasure n q T₂) matchA matchA measurable_matchA
    measurable_matchA (aFwdLe_matchLaw_iff.1 h₁) (aFwdLe_matchLaw_iff_conjTranspose.1 h₂)

/-- **Strong `k`-designs from independent random matchings** in depth `O(k log(2k) log(nk/ε))`. -/
theorem matchingDesign : MatchingDesign := by
  intro q γ hq hγ
  obtain ⟨Cm, hCm, Hm⟩ := middleMatching q γ hq hγ
  obtain ⟨Cs, hCs, Hs⟩ := matchingSeed q hq
  set C : ℝ := 2 * (Cs * (1 + Cm) + 5 * Cm) * 5 + 2 * Cs * (1 + Cm) * 5 + 5 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun k n ε hk hn hε hε1 hgap T hT => ?_⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2k1 : (0 : ℝ) < 2 * k + 1 := by positivity
  set θ : ℝ := ε ^ 2 / (8 * (2 * k + 1) ^ 2) with hθdef
  have hθ : 0 < θ := by positivity
  have hθ2 : θ ≤ 1 / 2 := by
    rw [hθdef, div_le_iff₀ (by positivity)]
    have h1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    have h2 : (1 : ℝ) ≤ (2 * k + 1) ^ 2 := one_le_pow₀ (by linarith)
    linarith
  obtain ⟨N, η, hN, hη, hlogη, hmid⟩ := Hm k n θ hk hn hθ hθ2 hgap
  set Λ := Real.log (2 * n * k / θ) with hΛ
  set Λε := Real.log (2 * n * k / ε) with hΛε
  set L := Real.log (2 * k) with hL
  obtain ⟨hΛ1, hL1, hLΛ, -⟩ := mw_logs hk hn hθ hθ2
  rw [← hΛ] at hΛ1 hLΛ
  rw [← hL] at hL1 hLΛ
  -- `log (2nk/θ) ≤ 5 log (2nk/ε)`
  set X : ℝ := 2 * n * k / ε with hX
  have h2nk : (8 : ℝ) ≤ 2 * n * k := by nlinarith
  have hXm : 2 * (n : ℝ) * k ≤ X := by
    rw [hX, le_div_iff₀ hε]
    exact mul_le_of_le_one_right (by positivity) hε1
  have hX8 : (8 : ℝ) ≤ X := h2nk.trans hXm
  have hΛ5 : Λ ≤ 5 * Λε := by
    have h1 : 2 * n * k / θ ≤ X ^ 5 := by
      have e : 2 * n * k / θ = 8 * (2 * n * k / ε ^ 2) * (2 * k + 1) ^ 2 := by
        rw [hθdef]
        field_simp
      have h2 : 2 * n * k / ε ^ 2 ≤ X ^ 2 := by
        rw [hX, div_pow]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith
      have h3 : (2 * k + 1 : ℝ) ≤ X := by
        refine le_trans ?_ hXm
        nlinarith
      have h4 : (2 * k + 1 : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ h2k1.le h3 2
      rw [e, show X ^ 5 = X * X ^ 2 * X ^ 2 by ring]
      exact mul_le_mul (mul_le_mul hX8 h2 (by positivity) (by linarith)) h4 (by positivity)
        (mul_nonneg (by linarith) (sq_nonneg _))
    have h5 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, ← hΛ, ← hΛε, Nat.cast_ofNat] at h5
  have hΛε1 : 1 ≤ Λε := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 8) hX8
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, ← hΛε] at h
    have := Real.log_two_gt_d9
    push_cast at h
    linarith
  -- the seed
  set η' : ℝ := min η 1 with hη'
  have hη'0 : 0 < η' := lt_min hη one_pos
  set a : ℕ := ⌈Cs * Real.log (2 * n / η')⌉₊ with ha
  have hseed : ParErrLe (matchLaw n q a) 1 1 η :=
    parErrLe_mono (Hs n η' hn hη'0 (min_le_right _ _) a (Nat.le_ceil _)).2 (min_le_left _ _)
  have hlη : Real.log (1 / η') ≤ Cm * Λ := by
    rcases min_choice η 1 with h | h
    · rw [hη', h]; exact hlogη
    · rw [hη', h, div_one, Real.log_one]
      exact mul_nonneg hCm.le (by linarith)
  have hl2n : Real.log (2 * n / η') ≤ (1 + Cm) * Λ := by
    have e : 2 * n / η' = 2 * n * (1 / η') := by ring
    have h1 : Real.log (2 * n) ≤ Λ := by
      refine Real.log_le_log (by positivity) ?_
      rw [le_div_iff₀ hθ]
      exact mul_le_mul_of_nonneg_left ((show θ ≤ 1 by linarith).trans (by linarith)) (by positivity)
    rw [e, Real.log_mul (by positivity) (by positivity)]
    linarith
  have hl2n0 : 0 ≤ Real.log (2 * n / η') := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hη'0]
    have := min_le_right η 1
    linarith
  have hkL : (1 : ℝ) ≤ k * L := one_le_mul_of_one_le_of_one_le (by linarith) hL1
  have hP : (1 : ℝ) ≤ k * L * Λε := one_le_mul_of_one_le_of_one_le hkL hΛε1
  have haR : (a : ℝ) ≤ Cs * (1 + Cm) * 5 * (k * L * Λε) + 1 := by
    have h1 := (Nat.ceil_lt_add_one (mul_nonneg hCs.le hl2n0)).le
    have h2 : Cs * Real.log (2 * n / η') ≤ Cs * ((1 + Cm) * (5 * Λε)) :=
      mul_le_mul_of_nonneg_left (hl2n.trans (mul_le_mul_of_nonneg_left hΛ5 (by linarith))) hCs.le
    have h3 : Λε ≤ k * L * Λε := le_mul_of_one_le_left (by linarith) hkL
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Cs * (1 + Cm) * 5 by positivity)
    rw [ha]
    linarith
  have hNR : (N : ℝ) ≤ 5 * Cm * (k * L * Λε) := by
    have h1 := mul_le_mul_of_nonneg_left hΛ5 (show 0 ≤ Cm * k * L by
      have : 0 ≤ L := by linarith
      positivity)
    linarith
  -- both halves are long enough
  have hhalf : 2 * (a + N) + 1 ≤ T := by
    have h : ((2 * (a + N) + 1 : ℕ) : ℝ) ≤ T := by
      refine le_trans ?_ hT
      have e : C * k * L * Λε = C * (k * L * Λε) := by ring
      rw [e, hC]
      have h0 : 0 ≤ Cs * (1 + Cm) * (k * L * Λε) := by
        have : 0 ≤ k * L * Λε := by linarith
        positivity
      push_cast
      nlinarith only [haR, hNR, hP, h0]
    exact_mod_cast h
  have key : ∀ T' : ℕ, a + N ≤ T' → AFwdLe (matchLaw n q T') k θ := by
    intro T' hT'
    obtain ⟨M, rfl⟩ : ∃ M, T' = a + M := ⟨T' - a, by omega⟩
    exact hmid a M (parErrLe_mono hseed le_rfl) (by omega)
  have h := sErrLe_matchLaw_of_aFwdLe (key (T / 2) (by omega)) (key (T - T / 2) (by omega))
  rw [show T / 2 + (T - T / 2) = T by omega] at h
  have hs : (2 * k + 1) * (√(2 * θ) + √(2 * θ)) = ε := by
    have e : 2 * θ = (ε / (2 * (2 * k + 1))) ^ 2 := by
      rw [hθdef]
      field_simp
      ring
    rw [e, Real.sqrt_sq (by positivity)]
    field_simp
    ring
  rwa [hs] at h

/-- **Strong `k`-designs from independent random matchings** without a gap hypothesis, `C` depending on `q` and `k`. -/
theorem matchingDesignGap : MatchingDesignGap := by
  intro q k hq hk
  obtain ⟨C, hC, H⟩ := matchingDesign q (pathGap q k) hq (pathGap_pos hq (by omega))
  exact ⟨C, hC, fun n ε hn hε hε1 T hT => H k n ε hk hn hε hε1 (pathGapGe_pathGap q k) T hT⟩

end StrongKDesign

end

import Misc.Designs.Sharpenings.ExpansionStatement
import Misc.Designs.Sharpenings.BlockFreeCross
import Designs.TwoCopies.MeasurableError.Proof
import Designs.TwoCopies.WeightFunction.WeightRandomBlocksUnit
import Misc.Designs.StrongDesign.TheoremV
import Misc.Designs.StrongDesign.StrongAssembly

/-!
# Blocks with expansion: proofs

Sharpens (in the constants, when `q` is large) the main-line theorem `StrongDesign.wallBlocks`
(`Designs/TwoCopies/ConflictCounts/BlockCriterionProof.lean`) for blocks of wall expansion `h`, from Theorem V at
`λ = 1`.

## Main results

* `corollaryE : CorollaryE`: blocks of wall expansion `h` give `alpha ≤ n² (1 − c h/(4(1 + m₀)))^R`.
* `strongDesignExpansion : StrongDesignExpansion` (mixed pairs from Corollary E for `S` and `S^rev`, same-type
  pairs from `sameTypeWindows`: a block of positive wall expansion crosses every cut, so it is a window),
  `strongDesignExpansionMeas : StrongDesignExpansionMeas`.
-/

open Finset

noncomputable section

namespace StrongDesign.VProof

open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof

variable {n : ℕ}

/-- A block of positive wall expansion is a window. -/
theorem isWindow_of_expansion (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) {B : List (Edge n)}
    (hB : ∀ A : Finset (Fin n), ¬ Absorbed A → h * (min A.card (n - A.card) : ℕ) ≤ (wallCost B A : ℝ)) :
    IsWindow B := by
  refine isWindow_of_conflicts hn fun A hA => ?_
  by_contra hno
  push Not at hno
  have h0 : wallCost B A = 0 := by
    have := minConf_eq_zero B A hno
    simp [wallCost, this]
  have hm : 1 ≤ min A.card (n - A.card) := by
    have h1 : A.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h' => hA (Or.inl h')
    have h2 : A.card < n := by
      obtain ⟨z, hz⟩ := exists_not_mem hA
      simpa using Finset.card_lt_univ_of_notMem hz
    have := h1.card_pos
    omega
  have := hB A hA
  rw [h0] at this
  have hm' : (1 : ℝ) ≤ (min A.card (n - A.card) : ℕ) := by exact_mod_cast hm
  push_cast at this hm'
  nlinarith

end StrongDesign.VProof

namespace StrongDesign

open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof StrongDesign.VProof

/-- Corollary E. -/
theorem corollaryE : CorollaryE := by
  intro n q L R S W Bw h V hq hn hh0 hh1 hS hB
  set r := cU q 1 * h / (4 * (1 + m0U q 1))
  have hm0 := m0U_pos q 1 (one_lt_qsq hq)
  have hc := cU_pos q 1 (one_lt_qsq hq)
  have hlq : (1 : ℝ) < (q : ℝ) ^ 2 := one_lt_qsq hq
  have key := theoremV n q ⊤ 1 n L R S W Bw (fun _ => r) V hq hn (top_connected hn) le_rfl hlq
    (fun h => absurd h (lt_irrefl _)) (fun o => (volW_one_eq ⊤ o).le) hS (fun k o A hA _ => by
      obtain ⟨hs1, hsn⟩ := card_facts hA
      rw [ratioV_one, wallWt_one, massW_one_eq]
      have hsn' : ((A.card : ℕ) : ℝ) < n := by exact_mod_cast hsn
      have hs0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
      have hw := hB k A hA
      set s : ℝ := (A.card : ℝ)
      set mm : ℝ := ((min A.card (n - A.card) : ℕ) : ℝ)
      have hmm : mm = min s (n - s) := by
        simp only [mm, s]; rw [Nat.cast_min, Nat.cast_sub hsn.le]
      have hg : h * mm ≤ min (wallCost (Bw k) A : ℝ) (m0U q 1 + s) := by
        refine le_min hw ?_
        have : h * mm ≤ mm := by
          have : 0 ≤ mm := Nat.cast_nonneg _
          nlinarith
        have : mm ≤ s := by rw [hmm]; exact min_le_left _ _
        linarith
      apply ratio_one_ge hc.le hm0 hs0 (by linarith)
      have hmin : mm * (m0U q 1 + n) * (1 + m0U q 1) ≥ (m0U q 1 + s) * (n - s) := by
        rw [hmm]
        rcases le_total s (n - s) with hle | hle
        · rw [min_eq_left hle]
          have hs1' : (1 : ℝ) ≤ s := by simp only [s]; exact_mod_cast hs1
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith [mul_nonneg (mul_nonneg hm0.le hn0) (sub_nonneg.2 hs1'), mul_nonneg hs0 hm0.le,
            mul_nonneg hs0 (sq_nonneg (m0U q 1)), sq_nonneg s]
        · rw [min_eq_right hle]
          have : m0U q 1 + s ≤ (m0U q 1 + n) * (1 + m0U q 1) := by nlinarith
          nlinarith
      have hgg : h * mm * (m0U q 1 + n) * (1 + m0U q 1) ≤
          min (wallCost (Bw k) A : ℝ) (m0U q 1 + s) * (m0U q 1 + n) * (1 + m0U q 1) := by
        have : 0 ≤ (m0U q 1 + n) * (1 + m0U q 1) := by positivity
        nlinarith
      nlinarith)
  simpa [Finset.prod_const] using key

namespace VProof

/-- Mixed pairs: `τ(S) ≤ ε` from Corollary E. -/
theorem tau_le_expansion {n q : ℕ} [NeZero q] {L R : ℕ} (S : Fin L → Edge n) {h ε : ℝ} (hn : 2 ≤ n)
    (hq : 2 ≤ q) (hh : 0 < h) (hh1 : h ≤ 1) (hε : 0 < ε)
    (hW : HasWindows S R (fun B => ∀ A : Finset (Fin n), ¬ Absorbed A →
      h * (min A.card (n - A.card) : ℕ) ≤ (wallCost B A : ℝ)))
    (hR : 4 * (1 + m0U q 1) / (cU q 1 * h) * (2 * Real.log n + Real.log (n / ε)) ≤ R) (hT : EveryTouched S) :
    tau (q := q) S ≤ ε := by
  have hlq : (1 : ℝ) < (q : ℝ) ^ 2 := one_lt_qsq hq
  have hm0 := m0U_pos q 1 (by linarith)
  have hc := cU_pos q 1 (by linarith)
  have hc1 := cU_lt_one q 1 (by linarith)
  set r := cU q 1 * h / (4 * (1 + m0U q 1)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]; nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set X := 2 * Real.log n + Real.log (n / ε)
  have hrR : X ≤ r * R := by
    have e : 4 * (1 + m0U q 1) / (cU q 1 * h) = r⁻¹ := by rw [hr]; field_simp
    rw [e, inv_mul_le_iff₀ hr0] at hR; linarith
  refine tau_le_of_alphaAt hq hn S hT ε fun y => ?_
  obtain ⟨W, Bw, hP, hS⟩ := hW
  rw [alphaAt_eq_alphaFrom]
  refine (corollaryE n q L R S W Bw h {y} hq hn hh.le hh1 hS fun k => hP k).trans ?_
  have hpow : (1 - r) ^ R ≤ Real.exp (-(r * R)) := by
    calc (1 - r) ^ R ≤ Real.exp (-r) ^ R := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg r) R
      _ = Real.exp (-(r * R)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hexpX : Real.exp X = (n : ℝ) ^ 2 * (n / ε) := by
    simp only [X]
    rw [Real.exp_add, ← Real.log_rpow hn0, Real.exp_log (by positivity), Real.exp_log (by positivity)]
    norm_num
  calc (n : ℝ) ^ 2 * (1 - r) ^ R ≤ (n : ℝ) ^ 2 * Real.exp (-(r * R)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (n : ℝ) ^ 2 * Real.exp (-X) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    _ = ε / n := by
        rw [Real.exp_neg, hexpX]; field_simp

end VProof

/-- Strong 2-design from blocks of wall expansion `h > 0`. -/
theorem strongDesignExpansion : StrongDesignExpansion := by
  intro n q _ L R S h ε hn hq hh hh1 hε hε1 hW hR hcnt Q₁ Q₂ α _ _ x
  have hWin : HasWindows S R IsWindow :=
    hasWindows_mono (fun B hB => isWindow_of_expansion (by omega) hh hB) hW
  by_cases hfw : Q₁.forward = Q₂.forward
  · exact sameTypeWindows n q L R S ε hn hq hε hε1 hWin hcnt Q₁ Q₂ hfw α x
  · have hlq : (1 : ℝ) < (q : ℝ) ^ 2 := one_lt_qsq hq
    have hm0 := m0U_pos q 1 (by linarith)
    have hc := cU_pos q 1 (by linarith)
    have hR1 : 1 ≤ R := by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have a1 : 0 < Real.log n := Real.log_pos (by linarith)
      have a2 : 0 < Real.log (n / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
      have : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) hR
      exact_mod_cast this
    have hWr := hasWindows_rev_of (fun B hB A hA => by rw [wallCost_reverse]; exact hB A hA) hW
    have hT := Grid.everyTouched_of hn S hR1 hWin
    have hTr := Grid.everyTouched_of hn (rev S) hR1
      (hasWindows_mono (fun B hB => isWindow_of_expansion (by omega) hh hB) hWr)
    exact mixed_le hq S hT ε (VProof.tau_le_expansion S hn hq hh hh1 hε hW hR hT)
      (VProof.tau_le_expansion (rev S) hn hq hh hh1 hε hWr hR hTr) Q₁ Q₂ hfw α x

theorem strongDesignExpansionMeas : StrongDesignExpansionMeas := by
  intro n q _ L R S h ε h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact measErrLe_of_advantage (strongDesignExpansion n q L R S h ε h1 h2 h3 h4 h5 h6 h7 h8 h9)

end StrongDesign

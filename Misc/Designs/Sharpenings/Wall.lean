import Misc.Designs.Sharpenings.WallStatement
import Designs.TwoCopies.MeasurableError.Proof
import Misc.Designs.StrongDesign.WallProof
import Misc.Designs.StrongDesign.StrongAssembly
import Misc.Designs.StrongDesign.WindowLists

/-!
# The wall profile: proofs

Sharpens the main-line theorem `StrongDesign.wallBlocks` (`Designs/TwoCopies/ConflictCounts/BlockCriterionProof.lean`)
for schedules whose blocks are windows: Theorem 3b with the wall profile as an invariant of the architecture. With
`g = wallProfile n Bw` and `f = 2 g`, every block `Bw k` satisfies `ConfBound n f` (`WallProof`): a path through a block
from `A` makes at least `g(min(|A|, n − |A|))` conflicts, by definition of the profile. Corollary 3b with `ConfBound`
then gives the result with `54 Σ_f = 27 · wallTime`.

## Main results

* `wallTheorem : WallTheorem`, `wallMatching : WallMatching`, `wallTimeLe : WallTimeLe`,
  `strongDesignWall : StrongDesignWall`, `strongDesignWallMeas : StrongDesignWallMeas`.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n : ℕ}

theorem wallProfile_le_wallCost {R : ℕ} (Bw : Fin R → List (Edge n)) (k : Fin R) (A : Finset (Fin n)) :
    wallProfile n Bw (min A.card (n - A.card)) ≤ wallCost (Bw k) A := by
  apply Nat.sInf_le
  have h1 : A.card ≤ n := by simpa using Finset.card_le_univ A
  exact ⟨k, A, by omega, by omega, rfl⟩

theorem wallProfile_mem {R : ℕ} (Bw : Fin R → List (Edge n)) (hR : 1 ≤ R) {s : ℕ} (hs : s ≤ n / 2) :
    ∃ (k : Fin R) (A : Finset (Fin n)), s ≤ A.card ∧ A.card ≤ n - s ∧ wallCost (Bw k) A = wallProfile n Bw s := by
  have hne : {m | ∃ (k : Fin R) (A : Finset (Fin n)), s ≤ A.card ∧ A.card ≤ n - s ∧ wallCost (Bw k) A = m}.Nonempty :=
      by
    obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := s) (by simp; omega)
    exact ⟨_, ⟨⟨0, hR⟩, A, by omega, by omega, rfl⟩⟩
  exact Nat.sInf_mem hne

theorem wallProfile_pos {R : ℕ} (Bw : Fin R → List (Edge n)) (hR : 1 ≤ R) (hW : ∀ k, IsWindow (Bw k)) {s : ℕ}
    (hs1 : 1 ≤ s) (hs : s ≤ n / 2) : 1 ≤ wallProfile n Bw s := by
  obtain ⟨k, A, h1, h2, h3⟩ := wallProfile_mem Bw hR hs
  rw [← h3]
  refine wallCost_pos (hW k) fun hA => ?_
  rcases hA with rfl | rfl
  · simp at h1; omega
  · simp at h2; omega

theorem wallProfile_mono {R : ℕ} (Bw : Fin R → List (Edge n)) (hR : 1 ≤ R) {s t : ℕ} (hst : s ≤ t)
    (ht : t ≤ n / 2) : wallProfile n Bw s ≤ wallProfile n Bw t := by
  obtain ⟨k, A, h1, h2, h3⟩ := wallProfile_mem Bw hR ht
  rw [← h3]
  apply Nat.sInf_le
  exact ⟨k, A, by omega, by omega, rfl⟩

/-- Every non-absorbed `A` has wall cost at least `1` and at least `g(min(|A|, n − |A|))`. -/
def WallBound (n : ℕ) (g : ℕ → ℕ) (B : List (Edge n)) : Prop :=
  ∀ A : Finset (Fin n), ¬ Absorbed A → 1 ≤ wallCost B A ∧ g (min A.card (n - A.card)) ≤ wallCost B A

theorem wallBound_reverse {g : ℕ → ℕ} {B : List (Edge n)} (h : WallBound n g B) : WallBound n g B.reverse := by
  intro A hA
  rw [wallCost_reverse]
  exact h A hA

theorem confBound_of_wallBound {g : ℕ → ℕ} {B : List (Edge n)} (h : WallBound n g B) :
    ConfBound n (fun s => 2 * (g s : ℝ)) B := by
  intro A hA
  obtain ⟨h1, h2⟩ := h A hA
  have h3 := wallCost_le_minConf B A
  refine ⟨le_trans h1 h3, ?_⟩
  have : g (min A.card (n - A.card)) ≤ minConf B A := le_trans h2 h3
  have : (g (min A.card (n - A.card)) : ℝ) ≤ minConf B A := by exact_mod_cast this
  show 2 * (g (min A.card (n - A.card)) : ℝ) / 2 ≤ _
  linarith

theorem wallBound_of_window {R : ℕ} {Bw : Fin R → List (Edge n)} (hW : ∀ k, IsWindow (Bw k)) (k : Fin R) :
    WallBound n (wallProfile n Bw) (Bw k) :=
  fun _ hA => ⟨wallCost_pos (hW k) hA, wallProfile_le_wallCost Bw k _⟩

theorem admissible_wall {R : ℕ} {Bw : Fin R → List (Edge n)} (hR : 1 ≤ R) (hW : ∀ k, IsWindow (Bw k)) :
    AdmissibleF n (fun s => 2 * (wallProfile n Bw s : ℝ)) := by
  refine ⟨fun s hs1 hs2 => ?_, fun s t hs hst ht => ?_⟩
  · have := wallProfile_pos Bw hR hW hs1 hs2
    have : (1 : ℝ) ≤ wallProfile n Bw s := by exact_mod_cast this
    linarith
  · have := wallProfile_mono Bw hR hst ht
    have : (wallProfile n Bw s : ℝ) ≤ wallProfile n Bw t := by exact_mod_cast this
    linarith

theorem sigmaF_wall {R : ℕ} (Bw : Fin R → List (Edge n)) :
    sigmaF n (fun s => 2 * (wallProfile n Bw s : ℝ)) = wallTime n Bw / 2 := by
  unfold sigmaF wallTime
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  show 1 / (2 * (wallProfile n Bw s : ℝ)) = _
  rw [div_div, mul_comm]

theorem wallTime_nonneg {R : ℕ} (Bw : Fin R → List (Edge n)) : 0 ≤ wallTime n Bw :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem tau_le_wall {n q L R : ℕ} [NeZero q] (S : Fin L → Edge n) (g : ℕ → ℕ) (ε : ℝ) (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hf : AdmissibleF n (fun s => 2 * (g s : ℝ)))
    (hW : HasWindows S R (fun B => IsWindow B ∧ WallBound n g B))
    (hR : 54 * sigmaF n (fun s => 2 * (g s : ℝ)) + 97 * Real.log ((n : ℝ) ^ 2 / ε) + 510 ≤ R) :
    tau (q := q) S ≤ ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : 0 ≤ Real.log ((n : ℝ) ^ 2 / ε) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hε]
    nlinarith
  have hσ := sigmaF_nonneg hf
  have hR1 := one_le_of_ge_510 (a := 54 * sigmaF n (fun s => 2 * (g s : ℝ)) + 97 * Real.log ((n : ℝ) ^ 2 / ε))
    (by positivity) hR
  have hT := Grid.everyTouched_of hn S hR1 (hasWindows_mono (fun B hB => hB.1) hW)
  have hWc : HasWindows S R (ConfBound n (fun s => 2 * (g s : ℝ))) :=
    hasWindows_mono (fun B hB => confBound_of_wallBound hB.2) hW
  refine tau_le_of_alphaAt hq hn S hT ε fun y => ?_
  rw [Grid.alphaAt_eq_alphaFrom]
  refine corollary3b_conf n q L R S {y} _ (ε / n) hq hn hf hWc (by positivity) ?_ ?_
  · rw [div_le_one hn0]; linarith
  · have : (n : ℝ) / (ε / n) = (n : ℝ) ^ 2 / ε := by field_simp
    rw [this]; exact hR

theorem wallTheorem : WallTheorem := by
  intro n q L R S W Bw V η hq hn hη hη1 hWin hS hR
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have hR1 := one_le_of_ge_510 (a := 27 * wallTime n Bw + 97 * Real.log (n / η))
    (by have := wallTime_nonneg Bw; positivity) hR
  have hadm := admissible_wall hR1 hWin
  have hWc : HasWindows S R (ConfBound n (fun s => 2 * (wallProfile n Bw s : ℝ))) :=
    ⟨W, Bw, fun k => confBound_of_wallBound (wallBound_of_window hWin k), hS⟩
  refine corollary3b_conf n q L R S V _ η hq hn hadm hWc hη hη1 ?_
  rw [sigmaF_wall]
  linarith

theorem wallMatching : WallMatching := by
  intro n R Bw f hn hR hf hB
  unfold wallTime sigmaF
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [Finset.mem_Icc] at hs
  have hWin : ∀ k, IsWindow (Bw k) := fun k => (hB k).1
  have hg := wallProfile_pos Bw hR hWin hs.1 hs.2
  have hg' : (1 : ℝ) ≤ wallProfile n Bw s := by exact_mod_cast hg
  have hfs := hf.1 s hs.1 hs.2
  obtain ⟨k, A, h1, h2, h3⟩ := wallProfile_mem Bw hR hs.2
  have hA : ¬ Absorbed A := by
    rintro (rfl | rfl)
    · simp at h1; omega
    · simp at h2; omega
  obtain ⟨Mt, hmem, hconf, hdisj, hcard⟩ := (hB k).2 A hA
  have hmin1 : s ≤ min A.card (n - A.card) := by omega
  have hmin2 : min A.card (n - A.card) ≤ n / 2 := by omega
  have hfmono := hf.2 s _ hs.1 hmin1 hmin2
  have hM : Mt.card ≤ 2 * wallCost (Bw k) A := by
    unfold wallCost
    rcases min_choice (minConf (Bw k) A) (minConf (Bw k).reverse A) with h | h
    · rw [h]; exact card_le_two_mul_minConf _ A Mt hmem hconf hdisj
    · rw [h]
      exact card_le_two_mul_minConf _ A Mt (fun e he => List.mem_reverse.2 (hmem e he)) hconf hdisj
  rw [h3] at hM
  have hM' : (Mt.card : ℝ) ≤ 2 * wallProfile n Bw s := by exact_mod_cast hM
  have hfg : f s ≤ 2 * (wallProfile n Bw s : ℝ) := by linarith
  have hf0 : 0 < f s := by linarith
  rw [div_le_iff₀ (by linarith)]
  calc (1 : ℝ) = 2 * (1 / f s) * (f s / 2) := by field_simp
    _ ≤ 2 * (1 / f s) * (wallProfile n Bw s) := by
        gcongr
        linarith

theorem wallTimeLe : WallTimeLe := by
  intro n R Bw hn hR hW
  unfold wallTime
  calc ∑ s ∈ Finset.Icc 1 (n / 2), 1 / (wallProfile n Bw s : ℝ) ≤ ∑ _s ∈ Finset.Icc 1 (n / 2), (1 : ℝ) := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [Finset.mem_Icc] at hs
        have := wallProfile_pos Bw hR hW hs.1 hs.2
        have : (1 : ℝ) ≤ wallProfile n Bw s := by exact_mod_cast this
        rw [div_le_one (by linarith)]; exact this
    _ = (n / 2 : ℕ) := by simp

theorem strongDesignWall : StrongDesignWall := by
  intro n q _ L R S W Bw ε hn hq hε hε1 hWin hS hR Q₁ Q₂ α _ _ x
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : 0 ≤ Real.log ((n : ℝ) ^ 2 / ε) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hε]
    nlinarith
  have hwt := wallTime_nonneg Bw
  have hR1 := one_le_of_ge_510 (a := 27 * wallTime n Bw + 97 * Real.log ((n : ℝ) ^ 2 / ε))
    (by positivity) hR
  have hW1 : HasWindows S R IsWindow := ⟨W, Bw, hWin, hS⟩
  by_cases hfw : Q₁.forward = Q₂.forward
  · refine sameTypeWindows n q L R S ε hn hq hε hε1 hW1 ?_ Q₁ Q₂ hfw α x
    refine (sameTypeCount_le n q ε (by omega) hq hε hε1).trans ?_
    have e : Real.log ((n : ℝ) ^ 2 / ε) = 2 * Real.log n + Real.log (1 / ε) := by
      rw [Real.log_div (by positivity) hε.ne', one_div, Real.log_inv, Real.log_pow]; push_cast; ring
    have a := Real.log_nonneg hn1
    have b : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    rw [e] at hR hlog
    linarith
  · have hadm := admissible_wall hR1 hWin
    have hWw : HasWindows S R (fun B => IsWindow B ∧ WallBound n (wallProfile n Bw) B) :=
      ⟨W, Bw, fun k => ⟨hWin k, wallBound_of_window hWin k⟩, hS⟩
    have hT := Grid.everyTouched_of hn S hR1 hW1
    have hR' : 54 * sigmaF n (fun s => 2 * (wallProfile n Bw s : ℝ)) + 97 * Real.log ((n : ℝ) ^ 2 / ε) + 510 ≤ R := by
      rw [sigmaF_wall]; linarith
    refine mixed_le hq S hT ε (tau_le_wall S _ ε hn hq hε hε1 hadm hWw hR') ?_ Q₁ Q₂ hfw α x
    refine tau_le_wall (rev S) _ ε hn hq hε hε1 hadm ?_ hR'
    exact hasWindows_rev_of (fun B hB => ⟨isWindow_reverse hB.1, wallBound_reverse hB.2⟩) hWw

theorem strongDesignWallMeas : StrongDesignWallMeas := by
  intro n q _ L R S W Bw ε h1 h2 h3 h4 h5 h6 h7
  exact measErrLe_of_advantage (strongDesignWall n q L R S W Bw ε h1 h2 h3 h4 h5 h6 h7)

end StrongDesign

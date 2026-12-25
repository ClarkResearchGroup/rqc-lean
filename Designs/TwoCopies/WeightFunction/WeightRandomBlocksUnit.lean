import Designs.TwoCopies.WeightFunction.WeightRandomBlocks
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.TwoCopies.ConflictCounts.WallCost

/-!
# Theorem V at `λ = 1`: the weights and the ratio

Note: `Designs/TwoCopies/note/theorem_v.md`, Section 4c (Corollary E, averaged form).

At `λ = 1` every weight `k_o` is `1`, so `M_o(A) = |A|`, `D_o(A) = n − |A|`, `Ω_o = n`, `λ^{diam} = 1`, and
`wallWt` is the wall cost (`minOuterWt_one`). These facts are used to apply Theorem V with the complete graph to random
matchings (`Designs/Strong/Additive/SecondMoments/Matchings/RandomMatchings.lean`); the version for even `n`
(`randomMatchings_of`) is in `Misc/Designs/StrongDesign/TheoremVCor.lean`.

## Main results

* `wallWt_one`, `massW_one_eq`, `defW_one_eq`, `volW_one_eq`, `ratioV_one`: the quantities of Theorem V at `λ = 1`.
* `wallCost_le_card`: `wallCost B A ≤ |A|`.
* `ratio_one_ge`: the arithmetic of the ratio.
-/

open Finset

noncomputable section

namespace StrongDesign.VProof

open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof

variable {n : ℕ}

/-! ## `λ = 1` -/

theorem minOuterWt_one (G : SimpleGraph (Fin n)) (o : Fin n) :
    ∀ (B : List (Edge n)) (A : Finset (Fin n)), minOuterWt G 1 o B A = (minConf B A : ℝ)
  | [], _ => by simp [minOuterWt, minConf]
  | e :: B, A => by
    unfold minOuterWt minConf
    split_ifs
    · rw [minOuterWt_one G o B, minOuterWt_one G o B, kWt_one]; push_cast; ring
    · exact minOuterWt_one G o B A

theorem wallWt_one (G : SimpleGraph (Fin n)) (o : Fin n) (B : List (Edge n)) (A : Finset (Fin n)) :
    wallWt G 1 o B A = (wallCost B A : ℝ) := by
  simp [wallWt, wallCost, minOuterWt_one]

theorem massW_one_eq (G : SimpleGraph (Fin n)) (o : Fin n) (A : Finset (Fin n)) :
    massW G 1 o A = A.card := by
  simp [massW, kWt_one]

theorem defW_one_eq (G : SimpleGraph (Fin n)) (o : Fin n) (A : Finset (Fin n)) :
    defW G 1 o A = n - A.card := by
  simp only [defW, kWt_one, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_compl, Fintype.card_fin]
  exact Nat.cast_sub (A.card_le_univ.trans_eq (Fintype.card_fin n))

theorem volW_one_eq (G : SimpleGraph (Fin n)) (o : Fin n) : volW G 1 o = n := by
  simp [volW, kWt_one]

/-- The number of conflicts along the run that always loses is at most `|A|`. -/
theorem minConf_le_card : ∀ (B : List (Edge n)) (A : Finset (Fin n)), minConf B A ≤ A.card
  | [], _ => by simp [minConf]
  | e :: B, A => by
    unfold minConf
    split_ifs with hc
    · have h1 := minConf_le_card B ((A.erase e.1.1).erase e.1.2)
      have h2 : ((A.erase e.1.1).erase e.1.2).card + 1 ≤ A.card := by
        rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [Finset.erase_eq_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem ha]
          have := Finset.card_pos.2 ⟨_, ha⟩; omega
        · rw [Finset.erase_eq_of_notMem ha, Finset.card_erase_of_mem hb]
          have := Finset.card_pos.2 ⟨_, hb⟩; omega
      have := min_le_right (minConf B (insert e.1.1 (insert e.1.2 A))) (minConf B ((A.erase e.1.1).erase e.1.2))
      omega
    · exact minConf_le_card B A

theorem wallCost_le_card (B : List (Edge n)) (A : Finset (Fin n)) : wallCost B A ≤ A.card :=
  (min_le_left _ _).trans (minConf_le_card B A)

/-- A gate list without a conflict at `A` has no conflict along any run from `A`. -/
theorem minConf_eq_zero : ∀ (B : List (Edge n)) (A : Finset (Fin n)), (∀ e ∈ B, ¬ IsConflict A e) →
    minConf B A = 0
  | [], _, _ => rfl
  | e :: B, A, h => by
    unfold minConf
    simp only [h e (List.mem_cons_self ..), ↓reduceIte]
    exact minConf_eq_zero B A fun f hf => h f (List.mem_cons_of_mem _ hf)

theorem wallCost_reverse (B : List (Edge n)) (A : Finset (Fin n)) : wallCost B.reverse A = wallCost B A := by
  simp [wallCost, min_comm]

/-- The arithmetic of the ratio at `λ = 1`. -/
theorem ratio_one_ge {c m0 nn s g r : ℝ} (hc : 0 ≤ c) (hm0 : 0 < m0) (hs : 0 ≤ s) (hns : 0 < nn - s)
    (hg : r * ((m0 + s) * (nn - s)) ≤ g * (m0 + nn) * (1 + m0)) :
    c * r / (4 * (1 + m0)) ≤ c / 4 * (g * (m0 + nn) / ((m0 + s) * (nn - s))) := by
  have h1 : 0 < (m0 + s) * (nn - s) := mul_pos (by linarith) hns
  have h2 : 0 < 1 + m0 := by linarith
  rw [div_le_iff₀ (by positivity)]
  have : c / 4 * (g * (m0 + nn) / ((m0 + s) * (nn - s))) * (4 * (1 + m0)) =
      c * (g * (m0 + nn) * (1 + m0) / ((m0 + s) * (nn - s))) := by field_simp
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [le_div_iff₀ h1]; linarith

/-- `ratioV` at `λ = 1`. -/
theorem ratioV_one (G : SimpleGraph (Fin n)) (q : ℕ) (o : Fin n) (A : Finset (Fin n)) (g : ℝ) :
    ratioV q G 1 o A g =
      cU q 1 / 4 * (g * (m0U q 1 + n) / ((m0U q 1 + A.card) * (n - A.card))) := by
  simp only [ratioV, massW_one_eq, defW_one_eq, volW_one_eq]

/-- Facts on a non-absorbed set. -/
theorem card_facts {A : Finset (Fin n)} (hA : ¬ Absorbed A) : 1 ≤ A.card ∧ A.card < n := by
  have h1 : A.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h' => hA (Or.inl h')
  obtain ⟨z, hz⟩ := exists_not_mem hA
  exact ⟨h1.card_pos, by simpa using Finset.card_lt_univ_of_notMem hz⟩

theorem one_lt_qsq {q : ℕ} (hq : 2 ≤ q) : (1 : ℝ) < (q : ℝ) ^ 2 := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith

theorem top_connected (hn : 2 ≤ n) : (⊤ : SimpleGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact SimpleGraph.connected_top

end StrongDesign.VProof

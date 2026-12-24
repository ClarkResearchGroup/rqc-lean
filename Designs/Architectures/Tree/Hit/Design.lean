import Architectures.Tree.Hit.Cert
import Architectures.Tree.Hit.Hitting
import Architectures.Tree.ModerateStatement
import StrongDesign.RandomEdge.Local.Poisson

/-!
# Strong 2-designs from random edges of complete trees of moderate degree

`strongDesignTreeModerate : StrongDesignTreeModerate`: the hitting bound `tree_hitting`, with the certificates of
`Hit/Cert.lean`, in `annAdvantage_le_of_poisson_hit`.
-/

open Finset

noncomputable section

namespace StrongDesign

open Local

theorem strongDesignTreeModerate : StrongDesignTreeModerate := by
  intro q d hq hd hcase
  have hcert : HasCert q d := by
    rcases hcase with ⟨rfl, h22⟩ | h
    · exact hasCert_two hd h22
    · exact hasCert_of_lt hq h
  obtain ⟨c, hc, C, hC, a, hhit⟩ := tree_hitting hq hd hcert
  refine ⟨252 * C / c, by positivity, a, ?_⟩
  intro n H _ root par ht htree hH ε hε hε1 T hT Q₁ Q₂ α _ _ x
  have hn : 2 ≤ n := by
    have h1 := htree.card_children root (by rw [htree.ht_root]; exact hH)
    have h2 := Finset.card_le_univ (univ.filter fun x => x ≠ root ∧ par x = root)
    rw [h1, Fintype.card_fin] at h2
    exact hd.trans h2
  obtain ⟨τ, hτ, hτle, hτhit⟩ := hhit n H root par ht htree hH
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith only [hn2]
  set Λ : ℝ := ((n : ℝ) - 1) * τ with hΛdef
  have hΛ : 0 < Λ := mul_pos hn1 hτ
  have hrate : graphRate (treeGraph root par) = fun e => ((n : ℝ) - 1) * treeW root par e :=
    funext fun e => htree.graphRate_treeGraph hn e
  have hhitW : ∀ x y : Fin n, x ≠ y → c ≤ semi q (treeW root par) univ Λ (ind x) {y} := by
    intro x y _
    have h := hτhit x y
    rwa [hrate, semi_smul_rate] at h
  refine annAdvantage_le_of_poisson_hit hq hn (fun e => treeW_nonneg e) (htree.sum_treeW hn) hc hΛ hhitW hε hε1
    ?_ Q₁ Q₂ α x
  refine le_trans ?_ hT
  have hnε : (2 : ℝ) ≤ n / ε := by
    rw [le_div_iff₀ hε]
    linarith only [hn2, hε1]
  set L := Real.log (n / ε) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos hnε
  have hL0 : 0 ≤ L := (Real.log_nonneg one_le_two).trans hL2
  have h35 : Real.log (35 * n / ε) ≤ 7 * L := by
    have h1 : Real.log (35 * n / ε) = Real.log 35 + L := by
      rw [mul_div_assoc, Real.log_mul (by norm_num) (by linarith only [hnε])]
    have h2 : Real.log 35 ≤ Real.log (2 ^ 6) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith only [h1, h2, hL2]
  have h350 : 0 ≤ Real.log (35 * n / ε) := by
    refine Real.log_nonneg ?_
    rw [mul_div_assoc]
    linarith only [hnε]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set K : ℝ := ((q : ℝ) + 1) / ((q : ℝ) - 1) with hK
  have hK0 : 0 ≤ K := div_nonneg (by linarith only [hq2]) (by linarith only [hq2])
  have hK3 : K ≤ 3 := by
    rw [hK, div_le_iff₀ (by linarith only [hq2])]
    linarith only [hq2]
  have hK9 : K ^ 2 ≤ 9 := (pow_le_pow_left₀ hK0 hK3 2).trans_eq (by norm_num)
  have hΛle : Λ ≤ n * (C * H * Real.log (H + 2) ^ a) :=
    mul_le_mul (by linarith only) hτle hτ.le (by positivity)
  have h1 : K ^ 2 * Real.log (35 * n / ε) ≤ 9 * (7 * L) := mul_le_mul hK9 h35 h350 (by norm_num)
  have h2 : K ^ 2 * Real.log (35 * n / ε) * Λ ≤ 9 * (7 * L) * (n * (C * H * Real.log (H + 2) ^ a)) :=
    mul_le_mul h1 hΛle hΛ.le (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hL0))
  calc 2 * randSameTimeCut n q (c / Λ) ε = 4 * (K ^ 2 * Real.log (35 * n / ε) * Λ) / c := by
        unfold randSameTimeCut
        rw [← hK]
        field_simp
        ring
    _ ≤ 4 * (9 * (7 * L) * (n * (C * H * Real.log (H + 2) ^ a))) / c := by gcongr
    _ = 252 * C / c * n * H * Real.log (H + 2) ^ a * L := by ring

end StrongDesign

end

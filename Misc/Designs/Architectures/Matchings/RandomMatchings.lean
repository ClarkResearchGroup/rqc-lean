import Designs.Strong.Additive.SecondMoments.Matchings.RandomMatchings
import Misc.Designs.StrongDesign.Potential.BlocksUnit

/-!
# Random near-perfect matching layers, every `n ≥ 2`: the averaged Theorem V

`StrongDesign.randomMatchings` (`Misc/Designs/Architectures/Matchings/TheoremVMatch.lean`) is stated for even `n`. The
mean wall cost `sum_wallCost_matchLayer_ge` is enough for the averaged Theorem V with the same rate
`ρ = c/(4(1 + m₀))` for every `n ≥ 2`. The main line uses the sharper count of
`Designs/Strong/Additive/SecondMoments/Matchings/Sharp/`.

## Main results

* `randomMatchings_inactive`: after `L` layers, `5/3` times the expected number of inactive sites is at most
  `n² (1 − ρ)^L`, for every `n ≥ 2`.
* `randomMatchingsAll`: `(∑_{π : Fin L → Perm (Fin n)} α(S_π, V))/(n!)^L ≤ n² (1 − ρ)^L` for every `n ≥ 2`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ}

open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof StrongDesign.VProof in
/-- Independent uniformly random near-perfect matching layers, every `n ≥ 2`: the expected number of inactive sites. -/
theorem randomMatchings_inactive (n q L : ℕ) (V : Finset (Fin n)) (hq : 2 ≤ q) (hn : 2 ≤ n) :
    5 / 3 * ((∑ perm : Fin L → Equiv.Perm (Fin n), ex q (List.ofFn fun k => matchLayer (perm k)).flatten V inactive) /
        (n.factorial : ℝ) ^ L) ≤
      (n : ℝ) ^ 2 * (1 - cU q 1 / (4 * (1 + m0U q 1))) ^ L := by
  have hlq : (1 : ℝ) < (q : ℝ) ^ 2 := one_lt_qsq hq
  have hm0 := m0U_pos q 1 (by linarith)
  have hc := cU_pos q 1 (by linarith)
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set ρ := cU q 1 / (4 * (1 + m0U q 1))
  have key := theoremVAvg_inactive n q ⊤ 1 n ρ (Equiv.Perm (Fin n)) (fun _ => 1 / (n.factorial : ℝ)) matchLayer L V
    hq hn (top_connected hn) le_rfl hlq (fun _ => by positivity)
    (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]; field_simp)
    (fun h => absurd h (lt_irrefl _)) (fun o => (volW_one_eq ⊤ o).le) (fun o A hA _ => by
      obtain ⟨hs1, hsn⟩ := card_facts hA
      rw [ratioV_one, massW_one_eq]
      simp only [wallWt_one]
      have hsn' : ((A.card : ℕ) : ℝ) < n := by exact_mod_cast hsn
      have hs0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
      set s : ℝ := (A.card : ℝ)
      have hmin : ∀ perm : Equiv.Perm (Fin n),
          min (wallCost (matchLayer perm) A : ℝ) (m0U q 1 + s) = wallCost (matchLayer perm) A := fun perm => by
        refine min_eq_left ?_
        have : (wallCost (matchLayer perm) A : ℝ) ≤ s := by simp only [s]; exact_mod_cast wallCost_le_card _ A
        linarith
      simp only [hmin]
      have hmean := sum_wallCost_matchLayer_ge A hn
      have hmean' : (A.card : ℝ) * ((n : ℝ) - A.card) * n.factorial ≤
          n * ∑ perm : Equiv.Perm (Fin n), (wallCost (matchLayer perm) A : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).2 hmean
        push_cast [Nat.cast_sub hsn.le] at h
        exact h
      set g := ∑ perm : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) * (wallCost (matchLayer perm) A : ℝ)
      have hg : g = (∑ perm : Equiv.Perm (Fin n), (wallCost (matchLayer perm) A : ℝ)) / n.factorial := by
        simp only [g, ← Finset.mul_sum]; ring
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) < n := by linarith
      have hs1' : (1 : ℝ) ≤ s := by simp only [s]; exact_mod_cast hs1
      have hgs : s * (n - s) ≤ g * n := by
        rw [hg, div_mul_eq_mul_div, le_div_iff₀ hfac]; linarith
      have := ratio_one_ge (r := 1) hc.le hm0 hs0 (by linarith) (g := g) (nn := n) (by
        have hns : 0 < (n : ℝ) - s := by linarith
        have hn0 : (0 : ℝ) < n := by linarith
        have hA : (m0U q 1 + s) * n ≤ s * (m0U q 1 + n) * (1 + m0U q 1) := by
          nlinarith [mul_nonneg (mul_nonneg hm0.le hn0.le) (sub_nonneg.2 hs1'), mul_nonneg hs0 hm0.le,
            mul_nonneg hs0 (sq_nonneg (m0U q 1))]
        have hB : s * (n - s) * ((m0U q 1 + n) * (1 + m0U q 1)) ≤
            g * n * ((m0U q 1 + n) * (1 + m0U q 1)) :=
          mul_le_mul_of_nonneg_right hgs (by positivity)
        have hC : (m0U q 1 + s) * n * (n - s) ≤ s * (m0U q 1 + n) * (1 + m0U q 1) * (n - s) :=
          mul_le_mul_of_nonneg_right hA hns.le
        have : (m0U q 1 + s) * (n - s) * n ≤ g * (m0U q 1 + n) * (1 + m0U q 1) * n := by
          nlinarith
        have := le_of_mul_le_mul_right this hn0
        linarith)
      simpa [ρ] using this)
  have hsum : (∑ perm : Fin L → Equiv.Perm (Fin n),
      ex q (List.ofFn fun k => matchLayer (perm k)).flatten V inactive) / (n.factorial : ℝ) ^ L =
      ∑ f : Fin L → Equiv.Perm (Fin n), (∏ _k : Fin L, 1 / (n.factorial : ℝ)) *
        ex q (List.ofFn fun k => matchLayer (f k)).flatten V inactive := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [Finset.prod_const, div_eq_inv_mul]
  rw [hsum]
  simpa using key

open StrongDesign.Coins StrongDesign.VProof in
/-- Independent uniformly random near-perfect matching layers, every `n ≥ 2`. -/
theorem randomMatchingsAll (n q L : ℕ) (V : Finset (Fin n)) (hq : 2 ≤ q) (hn : 2 ≤ n) :
    (∑ perm : Fin L → Equiv.Perm (Fin n), alphaFrom q (listSched (List.ofFn fun k => matchLayer (perm k)).flatten) V) /
        (n.factorial : ℝ) ^ L ≤
      (n : ℝ) ^ 2 * (1 - cU q 1 / (4 * (1 + m0U q 1))) ^ L := by
  refine le_trans ?_ (randomMatchings_inactive n q L V hq hn)
  simp only [alphaFrom_listSched]
  have hN : (0 : ℝ) ≤ (n.factorial : ℝ) ^ L := by positivity
  have h1 := div_le_div_of_nonneg_right (Finset.sum_le_sum fun (perm : Fin L → Equiv.Perm (Fin n))
    (_ : perm ∈ Finset.univ) => ex_mono q (List.ofFn fun k => matchLayer (perm k)).flatten V notAbs_le_inactive) hN
  have h0 := div_nonneg (Finset.sum_nonneg fun (perm : Fin L → Equiv.Perm (Fin n)) (_ : perm ∈ Finset.univ) =>
    ex_nonneg q (List.ofFn fun k => matchLayer (perm k)).flatten V inactive_nonneg) hN
  linarith only [h0, h1]

end StrongDesign

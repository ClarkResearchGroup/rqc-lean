import StrongDesign.TheoremV
import StrongDesign.StrongAssembly
import StrongDesign.BridgeBE
import StrongDesign.WallBasic

/-!
# Theorem V at `λ = 1`: random matchings

Note: `StrongDesign/note/theorem_v.md`, Section 4c (Corollary E, averaged form).

At `λ = 1` every weight `k_o` is `1`, so `M_o(A) = |A|`, `D_o(A) = n − |A|`, `Ω_o = n`, `λ^{diam} = 1`, and
`wallWt` is the wall cost (`minOuterWt_one`). Theorem V is applied with the complete graph.

## Main results

* `randomMatchings_of : MatchingLayerMean → RandomMatchings` (averaged Theorem V; a layer's wall cost is at most
  `|A|`, `wallCost_le_card`)). The results for blocks of wall expansion are in `Misc/Sharpenings/Expansion.lean`.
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

namespace StrongDesign

open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof StrongDesign.VProof

/-- Independent uniformly random perfect-matching layers (from Lemma C(c)). -/
theorem randomMatchings_of (hM : MatchingLayerMean) : RandomMatchings := by
  intro n q L V hq hn hev
  have hlq : (1 : ℝ) < (q : ℝ) ^ 2 := one_lt_qsq hq
  have hm0 := m0U_pos q 1 (by linarith)
  have hc := cU_pos q 1 (by linarith)
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set ρ := cU q 1 / (4 * (1 + m0U q 1))
  have key := theoremVAvg n q ⊤ 1 n ρ (Equiv.Perm (Fin n)) (fun _ => 1 / (n.factorial : ℝ)) matchLayer L V hq hn
    (top_connected hn) le_rfl hlq (fun _ => by positivity)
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
      have hmean := hM n A hn hev
      rw [Nat.cast_mul, Nat.cast_sub hsn.le] at hmean
      set g := ∑ perm : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) * (wallCost (matchLayer perm) A : ℝ)
      have hg : g = (∑ perm : Equiv.Perm (Fin n), (wallCost (matchLayer perm) A : ℝ)) / n.factorial := by
        simp only [g, ← Finset.mul_sum]; ring
      rw [← hg] at hmean
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) < n := by linarith
      have hs1' : (1 : ℝ) ≤ s := by simp only [s]; exact_mod_cast hs1
      have hgs : s * (n - s) ≤ g * (n - 1) := by
        rw [div_le_iff₀ (by linarith)] at hmean; linarith
      have := ratio_one_ge (r := 1) hc.le hm0 hs0 (by linarith) (g := g) (nn := n) (by
        -- (m0 + s)(n − s) ≤ g (m0 + n)(1 + m0)
        have hns : 0 < (n : ℝ) - s := by linarith
        have hA : (m0U q 1 + s) * (n - 1) ≤ s * (m0U q 1 + n) * (1 + m0U q 1) := by
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith [mul_nonneg (mul_nonneg hm0.le hn0) (sub_nonneg.2 hs1'), mul_nonneg hs0 hm0.le,
            mul_nonneg hs0 (sq_nonneg (m0U q 1))]
        have hB : s * (n - s) * ((m0U q 1 + n) * (1 + m0U q 1)) ≤
            g * (n - 1) * ((m0U q 1 + n) * (1 + m0U q 1)) :=
          mul_le_mul_of_nonneg_right hgs (by positivity)
        have hC : (m0U q 1 + s) * (n - 1) * (n - s) ≤ s * (m0U q 1 + n) * (1 + m0U q 1) * (n - s) :=
          mul_le_mul_of_nonneg_right hA hns.le
        have hn1' : 0 < (n : ℝ) - 1 := by linarith
        have : (m0U q 1 + s) * (n - s) * (n - 1) ≤ g * (m0U q 1 + n) * (1 + m0U q 1) * (n - 1) := by
          nlinarith
        nlinarith)
      simpa [ρ] using this)
  have hsum : (∑ perm : Fin L → Equiv.Perm (Fin n),
      alphaFrom q (listSched (List.ofFn fun k => matchLayer (perm k)).flatten) V) / (n.factorial : ℝ) ^ L =
      ∑ f : Fin L → Equiv.Perm (Fin n), (∏ _k : Fin L, 1 / (n.factorial : ℝ)) *
        alphaFrom q (listSched (List.ofFn fun k => matchLayer (f k)).flatten) V := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [Finset.prod_const, div_eq_inv_mul]
  rw [hsum]
  simpa using key

end StrongDesign

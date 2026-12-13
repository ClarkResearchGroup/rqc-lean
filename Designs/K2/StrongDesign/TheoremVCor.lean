import StrongDesign.TheoremV
import StrongDesign.StrongAssembly
import StrongDesign.BridgeBE
import StrongDesign.BlockFreeCross

/-!
# Theorem V at `λ = 1`: wall expansion, random matchings, strong designs

Note: `StrongDesign/note/theorem_v.md`, Section 4c (Corollary E, averaged form).

At `λ = 1` every weight `k_o` is `1`, so `M_o(A) = |A|`, `D_o(A) = n − |A|`, `Ω_o = n`, `λ^{diam} = 1`, and
`wallWt` is the wall cost (`minOuterWt_one`). Theorem V is applied with the complete graph.

## Main results

* `corollaryE : CorollaryE`: blocks of wall expansion `h` give `alpha ≤ n² (1 − c h/(4(1 + m₀)))^R`.
* `randomMatchings_of : MatchingLayerMean → RandomMatchings` (averaged Theorem V; a layer's wall cost is at most
  `|A|`, `wallCost_le_card`)).
* `strongDesignExpansion : StrongDesignExpansion`, `strongDesignHypercube_of : HypercubeWall → StrongDesignHypercube`
  (mixed pairs from Corollary E for `S` and `S^rev`, same-type pairs from `sameTypeWindows`: a block of positive wall
  expansion crosses every cut, so it is a window)).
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

/-- Strong 2-design on the hypercube (from Lemma C(d)). -/
theorem strongDesignHypercube_of (hH : HypercubeWall) : StrongDesignHypercube := by
  intro d q _ L R S ε hd hq hε hε1 hW hR hcnt Q₁ Q₂ α _ _ x
  have hn : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  refine strongDesignExpansion (2 ^ d) q L R S 1 ε hn hq one_pos le_rfl hε hε1 ?_ ?_ hcnt Q₁ Q₂ α x
  · refine hasWindows_mono (fun B hB A _ => ?_) hW
    obtain ⟨σ, rfl⟩ := hB
    rw [one_mul]; exact_mod_cast hH d σ A
  · push_cast; rw [mul_one]; exact hR

end StrongDesign

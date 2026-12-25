import Designs.Model.TwoQueries.WeightStatement

/-!
# The weights `λ^{-dist(o, z)}` and the constants `γ`, `m₀`, `c`

Elementary facts about `kWt`, `massW`, `defW`, `volW` and about `gamU`, `m0U`, `cU`.

## Main results

* `gamU_pos`, `gamU_lt_one`, `m0U_pos`, `cU_pos`, `cU_lt_one`, `cU_le_rate`.
* `kWt_pos`, `kWt_le_one`, `kWt_self`, `kWt_le_lam_mul`.
* `massW_add_defW`, `massW_nonneg`, `defW_nonneg`, `one_le_volW`, `one_lt_volW`.
* `card_compl_le_defW`: the number of sites outside `V` is at most `λ^{diam} D_o(V)`.

Lemma A for the nonlinear potential `1/(m₀ + M_o)` is in `Misc/Designs/StrongDesign/Potential/OneGate.lean`.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- `γ > 0` for `λ < q²`. -/
theorem gamU_pos (q : ℕ) (lam : ℝ) (h : lam < (q : ℝ) ^ 2) : 0 < gamU q lam := by
  unfold gamU
  have : 0 < (q : ℝ) ^ 2 + 1 := by positivity
  exact div_pos (by linarith) this

/-- `γ < 1` for `1 ≤ λ`. -/
theorem gamU_lt_one (q : ℕ) (lam : ℝ) (h : 1 ≤ lam) : gamU q lam < 1 := by
  unfold gamU
  have : 0 < (q : ℝ) ^ 2 + 1 := by positivity
  rw [div_lt_one this]
  linarith

/-- `m₀ > 0`. -/
theorem m0U_pos (q : ℕ) (lam : ℝ) (h : lam < (q : ℝ) ^ 2) : 0 < m0U q lam :=
  div_pos two_pos (gamU_pos q lam h)

/-- `c > 0`. -/
theorem cU_pos (q : ℕ) (lam : ℝ) (h : lam < (q : ℝ) ^ 2) : 0 < cU q lam := by
  have := gamU_pos q lam h
  unfold cU
  positivity

/-- `c < 1`. -/
theorem cU_lt_one (q : ℕ) (lam : ℝ) (h : lam < (q : ℝ) ^ 2) : cU q lam < 1 := by
  have := gamU_pos q lam h
  unfold cU
  rw [div_lt_one (by linarith)]
  linarith

/-- `c = γ/(2 + γ)` is at most the rate `(q² - λ)/(q² + λ)` of `Designs/TwoCopies/WeightFunction/MovingWeights.lean`. -/
theorem cU_le_rate (q : ℕ) (lam : ℝ) (h1 : 1 ≤ lam) (h : lam < (q : ℝ) ^ 2) :
    cU q lam ≤ ((q : ℝ) ^ 2 - lam) / ((q : ℝ) ^ 2 + lam) := by
  have hg := gamU_pos q lam h
  have hq : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  have e : (q : ℝ) ^ 2 - lam = gamU q lam * ((q : ℝ) ^ 2 + 1) := by unfold gamU; field_simp
  unfold cU
  rw [e, div_le_div_iff₀ (by linarith only [hg]) (by linarith only [h, h1]), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hg.le
  nlinarith only [h, mul_pos hq hg]

/-- `k_o(z) > 0`. -/
theorem kWt_pos (G : SimpleGraph (Fin n)) {lam : ℝ} (hl : 0 < lam) (o z : Fin n) : 0 < kWt G lam o z := by
  unfold kWt
  positivity

/-- `k_o(z) ≤ 1` for `λ ≥ 1`. -/
theorem kWt_le_one (G : SimpleGraph (Fin n)) {lam : ℝ} (hl : 1 ≤ lam) (o z : Fin n) : kWt G lam o z ≤ 1 := by
  unfold kWt
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)

/-- `k_o(o) = 1`. -/
theorem kWt_self (G : SimpleGraph (Fin n)) (lam : ℝ) (o : Fin n) : kWt G lam o o = 1 := by
  simp [kWt]

/-- For adjacent `i, j` in a connected graph, `k_o(i) ≤ λ k_o(j)`. -/
theorem kWt_le_lam_mul (G : SimpleGraph (Fin n)) {lam : ℝ} (hl : 1 ≤ lam) (hG : G.Connected) {i j : Fin n}
    (hij : G.Adj i j) (o : Fin n) : kWt G lam o i ≤ lam * kWt G lam o j := by
  have hl0 : 0 < lam := by linarith
  have h1 : G.dist o j ≤ G.dist o i + 1 := by
    have := hG.dist_triangle (u := o) (v := i) (w := j)
    have h2 : G.dist i j = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hij
    omega
  have h3 : lam⁻¹ ^ (G.dist o i + 1) ≤ lam⁻¹ ^ G.dist o j :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) h1
  unfold kWt
  rw [pow_succ] at h3
  have h4 : lam⁻¹ ^ G.dist o i * lam⁻¹ * lam ≤ lam⁻¹ ^ G.dist o j * lam := by gcongr
  rw [mul_assoc, inv_mul_cancel₀ hl0.ne', mul_one] at h4
  linarith

/-- `M_o(V) + D_o(V) = Ω_o`. -/
theorem massW_add_defW (G : SimpleGraph (Fin n)) (lam : ℝ) (o : Fin n) (V : Finset (Fin n)) :
    massW G lam o V + defW G lam o V = volW G lam o := by
  unfold massW defW volW
  exact Finset.sum_add_sum_compl V _

/-- `M_o(V) ≥ 0`. -/
theorem massW_nonneg (G : SimpleGraph (Fin n)) {lam : ℝ} (hl : 0 < lam) (o : Fin n) (V : Finset (Fin n)) :
    0 ≤ massW G lam o V :=
  Finset.sum_nonneg fun z _ => (kWt_pos G hl o z).le

/-- `D_o(V) ≥ 0`. -/
theorem defW_nonneg (G : SimpleGraph (Fin n)) {lam : ℝ} (hl : 0 < lam) (o : Fin n) (V : Finset (Fin n)) :
    0 ≤ defW G lam o V :=
  Finset.sum_nonneg fun z _ => (kWt_pos G hl o z).le

/-- `Ω_o ≥ 1`. -/
theorem one_le_volW (G : SimpleGraph (Fin n)) {lam : ℝ} (hl : 0 < lam) (o : Fin n) : 1 ≤ volW G lam o := by
  have := Finset.single_le_sum (f := fun z => kWt G lam o z) (fun z _ => (kWt_pos G hl o z).le)
    (Finset.mem_univ o)
  simpa [volW, kWt_self] using this

/-- `Ω_o > 1` when there are at least two sites. -/
theorem one_lt_volW (G : SimpleGraph (Fin n)) {lam : ℝ} (hl : 0 < lam) (hn : 2 ≤ n) (o : Fin n) :
    1 < volW G lam o := by
  obtain ⟨z, hz⟩ : ∃ z : Fin n, z ≠ o := by
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset (Fin n)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a _ b _ => (hcon a).trans (hcon b).symm
    simp at this
    omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w => kWt G lam o w)
    (Finset.subset_univ {o, z}) (fun w _ _ => (kWt_pos G hl o w).le)
  rw [Finset.sum_pair hz.symm, kWt_self] at h
  have := kWt_pos G hl o z
  unfold volW
  linarith

/-! ## The number of sites outside a set -/

/-- Every site outside `V` has weight at least `λ^{-diam}`. -/
theorem card_compl_le_defW {G : SimpleGraph (Fin n)} (hG : G.Connected) {lam : ℝ} (hl : 1 ≤ lam) (o : Fin n)
    (V : Finset (Fin n)) : (Vᶜ.card : ℝ) ≤ lam ^ G.diam * defW G lam o V := by
  have hl0 : 0 < lam := by linarith only [hl]
  have hne : Nonempty (Fin n) := ⟨o⟩
  have h : ∀ z ∈ Vᶜ, (lam ^ G.diam)⁻¹ ≤ kWt G lam o z := fun z _ => by
    have hd : G.dist o z ≤ G.diam := SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.1 hG)
    unfold kWt
    rw [← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hd
  have h1 : (Vᶜ.card : ℝ) * (lam ^ G.diam)⁻¹ ≤ defW G lam o V := by
    have := Finset.card_nsmul_le_sum _ _ _ h
    rwa [nsmul_eq_mul] at this
  rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm] at h1

end StrongDesign

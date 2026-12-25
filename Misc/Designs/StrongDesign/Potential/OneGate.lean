import Designs.TwoCopies.WeightFunction.WeightOneGate
import Misc.Designs.StrongDesign.Potential.Statement

/-!
# Lemma A for the potential `1/(m₀ + M_o)`

Note: `Designs/TwoCopies/note/unified.md`, Section 2.

## Main results

* `lemmaA : LemmaA`.
* `massW_insert`, `massW_erase`: the mass after one site joins or leaves.
* `P_eq`: the identity `(m₀+1) D/((Ω−1)(m₀+M)) = a/(m₀+M) − (m₀+1)/(Ω−1)`, `a = (m₀+1)(m₀+Ω)/(Ω−1)`.
* `card_compl_le_potential`: the number of sites outside `V` in terms of the potential.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- `M_o(V + j) = M_o(V) + k_o(j)` for `j ∉ V`. -/
theorem massW_insert (G : SimpleGraph (Fin n)) (lam : ℝ) (o j : Fin n) {V : Finset (Fin n)} (hj : j ∉ V) :
    massW G lam o (insert j V) = massW G lam o V + kWt G lam o j := by
  unfold massW
  rw [Finset.sum_insert hj]
  ring

/-- `M_o(V − i) = M_o(V) − k_o(i)` for `i ∈ V`. -/
theorem massW_erase (G : SimpleGraph (Fin n)) (lam : ℝ) (o i : Fin n) {V : Finset (Fin n)} (hi : i ∈ V) :
    massW G lam o (V.erase i) = massW G lam o V - kWt G lam o i := by
  unfold massW
  rw [Finset.sum_erase_eq_sub hi]

/-- The identity `(m₀+1) D/((Ω−1)(m₀+M)) = a/(m₀+M) − (m₀+1)/(Ω−1)` with `a = (m₀+1)(m₀+Ω)/(Ω−1)`. -/
theorem P_eq (G : SimpleGraph (Fin n)) (lam m0 : ℝ) (o : Fin n) (V : Finset (Fin n))
    (hΩ : volW G lam o - 1 ≠ 0) (hM : m0 + massW G lam o V ≠ 0) :
    (m0 + 1) * defW G lam o V / ((volW G lam o - 1) * (m0 + massW G lam o V)) =
      ((m0 + 1) * (m0 + volW G lam o) / (volW G lam o - 1)) * (1 / (m0 + massW G lam o V)) -
        (m0 + 1) / (volW G lam o - 1) := by
  have h := massW_add_defW G lam o V
  have hd : defW G lam o V = volW G lam o - massW G lam o V := by linarith
  rw [hd]
  field_simp
  ring

/-- Abstract one-conflict inequality. -/
theorem lemmaA_core {p lam gam c a b m0 M : ℝ} (hp1 : p ≤ 1) (hgam : gam = p - (1 - p) * lam)
    (hgp : 0 < gam) (hc : c * (2 + gam) = gam) (hm0 : m0 * gam = 2) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hab : a ≤ lam * b) (hlam : 0 ≤ lam) (hM : 0 ≤ M) :
    p / (m0 + M + b) + (1 - p) / (m0 + M - a) ≤ 1 / (m0 + M) - c * b / (m0 + M) ^ 2 := by
  have hm0p : 0 < m0 := by
    by_contra h
    push Not at h
    nlinarith
  set T := m0 + M with hT
  have hTg : 2 ≤ gam * T := by nlinarith
  have hTp : 0 < T := by linarith
  have hT1 : 1 < T := by
    have : gam ≤ 1 := by
      have : 0 ≤ (1 - p) * lam := mul_nonneg (by linarith) hlam
      linarith
    nlinarith
  have hTa : 0 < T - a := by linarith
  have hTb : 0 < T + b := by linarith
  have hcp : 0 < c := by
    by_contra h
    push Not at h
    nlinarith
  -- numerator bound
  have hN : T * ((1 - p) * a - p * b) + a * b ≤ -(gam * b * T) / 2 := by
    have h1 : (1 - p) * a - p * b ≤ -gam * b := by
      have : (1 - p) * a ≤ (1 - p) * (lam * b) := mul_le_mul_of_nonneg_left hab (by linarith)
      rw [hgam]; nlinarith
    have h2 : T * ((1 - p) * a - p * b) ≤ T * (-gam * b) := mul_le_mul_of_nonneg_left h1 hTp.le
    have h3 : a * b ≤ b := by nlinarith
    have h4 : b ≤ gam * T * b / 2 := by nlinarith
    nlinarith
  have hcT : c * (T + 1) ≤ gam * T / 2 := by
    have : c * (T + 1) * (2 + gam) ≤ gam * T / 2 * (2 + gam) := by
      have e : c * (T + 1) * (2 + gam) = gam * (T + 1) := by rw [mul_right_comm, hc]
      rw [e]; nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  have hD : c * b * ((T + b) * (T - a)) ≤ c * b * (T * (T + 1)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (T + b) * (T - a) ≤ (T + 1) * T := by nlinarith
    linarith
  have key : (T * ((1 - p) * a - p * b) + a * b) * T + c * b * ((T + b) * (T - a)) ≤ 0 := by
    have h5 : c * b * (T * (T + 1)) ≤ b * T * (gam * T / 2) := by
      have := mul_le_mul_of_nonneg_left hcT (by positivity : 0 ≤ b * T)
      nlinarith
    have h6 := mul_le_mul_of_nonneg_right hN hTp.le
    nlinarith
  have eq : p / (T + b) + (1 - p) / (T - a) - (1 / T - c * b / T ^ 2) =
      ((T * ((1 - p) * a - p * b) + a * b) * T + c * b * ((T + b) * (T - a))) /
        (T ^ 2 * ((T + b) * (T - a))) := by
    field_simp
    ring
  have : p / (T + b) + (1 - p) / (T - a) - (1 / T - c * b / T ^ 2) ≤ 0 := by
    rw [eq]
    exact div_nonpos_of_nonpos_of_nonneg key (by positivity)
  linarith

/-- Lemma A. -/
theorem lemmaA : LemmaA := by
  intro n q G lam o i j V hq hG hl1 hl2 hij hiV hjV
  have hl0 : 0 < lam := by linarith
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  have hgp := gamU_pos q lam hl2
  have hp : coefP q = (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) := rfl
  rw [massW_insert G lam o j hjV, massW_erase G lam o i hiV]
  have hgam : gamU q lam = coefP q - (1 - coefP q) * lam := by
    unfold gamU; rw [hp]; field_simp; ring
  have hp1 : coefP q ≤ 1 := by rw [hp, div_le_one hq2]; linarith
  have hc : cU q lam * (2 + gamU q lam) = gamU q lam := by
    unfold cU; field_simp
  have hm0 : m0U q lam * gamU q lam = 2 := by unfold m0U; field_simp
  have := lemmaA_core hp1 hgam hgp hc hm0 (kWt_pos G hl0 o i) (kWt_le_one G hl1 o i)
    (kWt_pos G hl0 o j) (kWt_le_one G hl1 o j) (kWt_le_lam_mul G hl1 hG hij o) hl0.le (massW_nonneg G hl0 o V)
  simpa only [add_assoc, ← add_sub_assoc] using this

/-- `m₀ ≥ 2`. -/
theorem two_le_m0U (q : ℕ) (lam : ℝ) (h0 : 1 ≤ lam) (h : lam < (q : ℝ) ^ 2) : 2 ≤ m0U q lam := by
  have hg := gamU_pos q lam h
  unfold m0U
  rw [le_div_iff₀ hg]
  have : gamU q lam ≤ 1 := by
    unfold gamU
    rw [div_le_one (by positivity)]
    linarith only [h0]
  linarith only [this]

/-- The potential `P_o(V) = (m + 1) D_o(V)/((Ω_o - 1)(m + M_o(V)))` controls the number of sites outside `V`. The factor
`5/3` is the one of the influence criterion for qubits. -/
theorem card_compl_le_potential {G : SimpleGraph (Fin n)} (hn : 2 ≤ n) (hG : G.Connected) {lam m Ω : ℝ}
    (hl : 1 ≤ lam) (hm : 2 ≤ m) (o : Fin n) (hΩ : volW G lam o ≤ Ω) (V : Finset (Fin n)) :
    5 / 3 * (Vᶜ.card : ℝ) ≤ Ω ^ 2 * lam ^ G.diam *
      ((m + 1) * defW G lam o V / ((volW G lam o - 1) * (m + massW G lam o V))) := by
  have hl0 : 0 < lam := by linarith only [hl]
  have ha := one_lt_volW G hl0 hn o
  have hM := massW_nonneg G hl0 o V
  have hD := defW_nonneg G hl0 o V
  have hs := massW_add_defW G lam o V
  have hc := card_compl_le_defW hG hl o V
  set a := volW G lam o
  set M := massW G lam o V
  set D := defW G lam o V
  have hden : 0 < (a - 1) * (m + M) := mul_pos (by linarith only [ha]) (by linarith only [hm, hM])
  have h1 : 5 / 3 * ((a - 1) * (m + M)) ≤ Ω ^ 2 * (m + 1) := by
    have e1 : (a - 1) * (m + M) ≤ (a - 1) * (m + a) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs, hD]) (by linarith only [ha])
    have e2 : a ^ 2 * (m + 1) ≤ Ω ^ 2 * (m + 1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [ha]) hΩ 2) (by linarith only [hm])
    have e3 : 0 ≤ (m - 2) * (3 * a ^ 2 - 5 * a + 5) :=
      mul_nonneg (by linarith only [hm]) (by nlinarith only [sq_nonneg (6 * a - 5)])
    have e4 : 0 ≤ 4 * a ^ 2 - 5 * a + 10 := by nlinarith only [sq_nonneg (8 * a - 5)]
    nlinarith only [e1, e2, e3, e4]
  rw [← mul_div_assoc, le_div_iff₀ hden]
  calc 5 / 3 * (Vᶜ.card : ℝ) * ((a - 1) * (m + M)) = Vᶜ.card * (5 / 3 * ((a - 1) * (m + M))) := by ring
    _ ≤ lam ^ G.diam * D * (Ω ^ 2 * (m + 1)) := mul_le_mul hc h1 (by positivity) (by positivity)
    _ = Ω ^ 2 * lam ^ G.diam * ((m + 1) * D) := by ring

end StrongDesign

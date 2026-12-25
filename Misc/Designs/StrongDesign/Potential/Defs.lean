import Designs.TwoCopies.VoterReduction.Coins
import Misc.Designs.StrongDesign.Potential.OneGate

/-!
# The potential `F = min_o P_o`

For a centre `o`, `P_o(V) = (m₀+1) D_o(V)/((Ω_o−1)(m₀+M_o(V)))` is an affine function of `ψ_o(V) = 1/(m₀ + M_o(V))`.
`F(V)` is `0` at the two absorbed states and `min_o P_o(V)` otherwise.

## Main results

* `FW_le_one`, `exists_min` (the minimising centre has mass at least `1`).
* `inactive_le_FW`: `Ω² λ^{diam} F` is at least `5/3` times the number of inactive sites.
-/

open Finset

noncomputable section

namespace StrongDesign.WCharge

open StrongDesign.Coins

variable {n : ℕ}

/-- The endpoint of the gate `e` that is not in `V` (meaningful at a conflict). -/
def outerPt (V : Finset (Fin n)) (e : Edge n) : Fin n := if e.1.1 ∈ V then e.1.2 else e.1.1

/-- `ψ_o(V) = 1/(m₀ + M_o(V))`. -/
def psiW (q : ℕ) (G : SimpleGraph (Fin n)) (lam : ℝ) (o : Fin n) (V : Finset (Fin n)) : ℝ :=
  1 / (m0U q lam + massW G lam o V)

end StrongDesign.WCharge

namespace StrongDesign.WProof

open StrongDesign.Coins StrongDesign.WCharge

variable {n : ℕ}

/-- `P_o(V) = (m₀ + 1) D_o(V)/((Ω_o − 1)(m₀ + M_o(V)))`. -/
def Pc (q : ℕ) (G : SimpleGraph (Fin n)) (lam : ℝ) (o : Fin n) (V : Finset (Fin n)) : ℝ :=
  (m0U q lam + 1) * defW G lam o V / ((volW G lam o - 1) * (m0U q lam + massW G lam o V))

/-- `a_o = (m₀ + 1)(m₀ + Ω_o)/(Ω_o − 1)`. -/
def aW (q : ℕ) (G : SimpleGraph (Fin n)) (lam : ℝ) (o : Fin n) : ℝ :=
  (m0U q lam + 1) * (m0U q lam + volW G lam o) / (volW G lam o - 1)

section

variable {q : ℕ} {G : SimpleGraph (Fin n)} {lam : ℝ}

theorem Pc_eq (hn : 2 ≤ n) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (o : Fin n) (V : Finset (Fin n)) :
    Pc q G lam o V = aW q G lam o * psiW q G lam o V + (-((m0U q lam + 1) / (volW G lam o - 1))) := by
  have hl0 : 0 < lam := by linarith
  have h1 := one_lt_volW G hl0 hn o
  have h2 := m0U_pos q lam hlq
  have h3 := massW_nonneg G hl0 o V
  rw [Pc, P_eq G lam _ o V (by linarith) (by linarith), aW, psiW]
  ring

theorem Pc_nonneg (hn : 2 ≤ n) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (o : Fin n) (V : Finset (Fin n)) :
    0 ≤ Pc q G lam o V := by
  have hl0 : 0 < lam := by linarith
  have h1 := one_lt_volW G hl0 hn o
  have h2 := m0U_pos q lam hlq
  have h3 := massW_nonneg G hl0 o V
  have h4 := defW_nonneg G hl0 o V
  unfold Pc
  have : 0 < (volW G lam o - 1) * (m0U q lam + massW G lam o V) := mul_pos (by linarith) (by linarith)
  positivity

/-- `P_o − 1 = (m₀ + Ω_o)(1 − M)/((Ω_o − 1)(m₀ + M))`. -/
theorem Pc_sub_one (hn : 2 ≤ n) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (o : Fin n) (V : Finset (Fin n)) :
    Pc q G lam o V - 1 = (m0U q lam + volW G lam o) * (1 - massW G lam o V) /
      ((volW G lam o - 1) * (m0U q lam + massW G lam o V)) := by
  have hl0 : 0 < lam := by linarith
  have h1 := one_lt_volW G hl0 hn o
  have h2 := m0U_pos q lam hlq
  have h3 := massW_nonneg G hl0 o V
  have hd : defW G lam o V = volW G lam o - massW G lam o V := by
    have := massW_add_defW G lam o V; linarith
  have hne : (volW G lam o - 1) * (m0U q lam + massW G lam o V) ≠ 0 :=
    (mul_pos (by linarith) (by linarith)).ne'
  unfold Pc
  rw [hd, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
  ring

theorem Pc_le_one (hn : 2 ≤ n) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) {o : Fin n} {V : Finset (Fin n)}
    (ho : o ∈ V) : Pc q G lam o V ≤ 1 := by
  have hl0 : 0 < lam := by linarith
  have h1 := one_lt_volW G hl0 hn o
  have h2 := m0U_pos q lam hlq
  have h3 := massW_nonneg G hl0 o V
  have hM : 1 ≤ massW G lam o V := by
    have := Finset.single_le_sum (f := fun z => kWt G lam o z) (fun z _ => (kWt_pos G hl0 o z).le) ho
    simpa [massW, StrongDesign.kWt_self] using this
  have h := Pc_sub_one (G := G) hn hl hlq o V
  have : (m0U q lam + volW G lam o) * (1 - massW G lam o V) /
      ((volW G lam o - 1) * (m0U q lam + massW G lam o V)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      (mul_pos (by linarith) (by linarith)).le
  linarith

theorem one_lt_Pc (hn : 2 ≤ n) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) {o : Fin n} {V : Finset (Fin n)}
    (hM : massW G lam o V < 1) : 1 < Pc q G lam o V := by
  have hl0 : 0 < lam := by linarith
  have h1 := one_lt_volW G hl0 hn o
  have h2 := m0U_pos q lam hlq
  have h3 := massW_nonneg G hl0 o V
  have h := Pc_sub_one (G := G) hn hl hlq o V
  have : 0 < (m0U q lam + volW G lam o) * (1 - massW G lam o V) /
      ((volW G lam o - 1) * (m0U q lam + massW G lam o V)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  linarith

/-- The Lyapunov function: `0` on absorbed sets, `min_o P_o` otherwise. -/
def FW (q : ℕ) (G : SimpleGraph (Fin n)) (lam : ℝ) (V : Finset (Fin n)) : ℝ :=
  if Absorbed V then 0 else
    if h : (Finset.univ : Finset (Fin n)).Nonempty then Finset.univ.inf' h fun o => Pc q G lam o V else 0

theorem FW_le_Pc (hn : 2 ≤ n) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (o : Fin n) (V : Finset (Fin n)) :
    FW q G lam V ≤ Pc q G lam o V := by
  unfold FW
  split_ifs with h1 h2
  · exact Pc_nonneg hn hl hlq o V
  · exact Finset.inf'_le _ (Finset.mem_univ o)
  · exact absurd ⟨o, Finset.mem_univ o⟩ h2

theorem FW_of_absorbed {V : Finset (Fin n)} (hV : Absorbed V) : FW q G lam V = 0 := by
  simp [FW, hV]

/-- A minimising centre; it has mass `≥ 1`. -/
theorem exists_min (hn : 2 ≤ n) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) {V : Finset (Fin n)}
    (hV : ¬ Absorbed V) : ∃ o, FW q G lam V = Pc q G lam o V ∧ 1 ≤ massW G lam o V := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_inf' hne fun o => Pc q G lam o V
  have hF : FW q G lam V = Pc q G lam o V := by
    unfold FW; simp only [hV, hne, ↓reduceIte, ↓reduceDIte]; exact ho
  refine ⟨o, hF, ?_⟩
  by_contra hM
  push Not at hM
  have hVne : V.Nonempty := by
    by_contra h
    exact hV (Or.inl (Finset.not_nonempty_iff_eq_empty.1 h))
  obtain ⟨v, hv⟩ := hVne
  have h1 := one_lt_Pc (G := G) hn hl hlq hM
  have h2 := Pc_le_one (G := G) hn hl hlq hv
  have h3 := FW_le_Pc (G := G) hn hl hlq v V
  linarith

theorem FW_le_one (hn : 2 ≤ n) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (V : Finset (Fin n)) :
    FW q G lam V ≤ 1 := by
  by_cases hV : Absorbed V
  · rw [FW_of_absorbed hV]; exact zero_le_one
  · have hVne : V.Nonempty := by
      by_contra h
      exact hV (Or.inl (Finset.not_nonempty_iff_eq_empty.1 h))
    obtain ⟨v, hv⟩ := hVne
    exact (FW_le_Pc hn hl hlq v V).trans (Pc_le_one hn hl hlq hv)

/-- The number of inactive sites is at most `(3/5) Ω² λ^{diam} F`. -/
theorem inactive_le_FW (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) {Ω : ℝ}
    (hΩ : ∀ o, volW G lam o ≤ Ω) (V : Finset (Fin n)) :
    5 / 3 * inactive V ≤ Ω ^ 2 * lam ^ G.diam * FW q G lam V := by
  by_cases hV : Absorbed V
  · simp [inactive_of_absorbed hV, FW_of_absorbed hV]
  · obtain ⟨o, hF, -⟩ := exists_min (G := G) hn hl hlq hV
    rw [hF, inactive_eq_card_compl hV]
    exact card_compl_le_potential hn hG hl (two_le_m0U q lam hl hlq) o (hΩ o) V

/-- `1[not absorbed] ≤ Ω² λ^{diam} F`. -/
theorem notAbs_le (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) {Ω : ℝ}
    (hΩ : ∀ o, volW G lam o ≤ Ω) (V : Finset (Fin n)) :
    notAbs V ≤ Ω ^ 2 * lam ^ G.diam * FW q G lam V := by
  have h := inactive_le_FW (q := q) hn hG hl hlq hΩ V
  by_cases hV : Absorbed V
  · simp [notAbs, hV, FW_of_absorbed hV]
  · rw [show notAbs V = 1 by simp [notAbs, hV]]
    linarith only [h, one_le_inactive hV]

end

end StrongDesign.WProof

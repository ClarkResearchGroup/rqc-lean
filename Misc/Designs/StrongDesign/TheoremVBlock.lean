import Designs.TwoCopies.WeightFunction.WeightRandomBlockStep
import Designs.TwoCopies.WeightFunction.WeightWindows
import Designs.TwoCopies.WeightFunction.WeightRandomBlocksStatement

/-!
# Theorem V: the decrease of the Lyapunov function along one block (part not on the main line)

Split off from `Designs/TwoCopies/WeightFunction/WeightRandomBlockStep.lean`, which keeps what the main line uses.

## Main results

* `ex_FW_le_adm`: admissible gates do not increase `E F`.
* `ex_FW_block`: one fixed block multiplies `E F` by at most `1 − ρ`.
* `rho_le_one`: the hypotheses of Theorem V force `ρ ≤ 1`.
-/

open Finset

noncomputable section

namespace StrongDesign.VProof

open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof

variable {n : ℕ}

section

variable {q : ℕ} {G : SimpleGraph (Fin n)} {lam : ℝ}

/-- `ψ_o` does not increase in expectation along admissible gates. -/
theorem ex_psi_le_self (hq : 2 ≤ q) (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (o : Fin n)
    {B : List (Edge n)} (hB : ∀ e ∈ B, G.Adj e.1.1 e.1.2 ∨ lam = 1) (V : Finset (Fin n)) :
    ex q B V (psiW q G lam o) ≤ psiW q G lam o V := by
  have hl0 : 0 < lam := by linarith
  have h := ex_psi_budget hq hG hl hlq o B hB V 0 (m0U q lam + massW G lam o V + 1) le_rfl (by linarith)
  rw [min_eq_right (minOuterWt_nonneg hl0 o B V)] at h
  simpa using h

/-- Admissible gates do not increase `E P_o`. -/
theorem ex_Pc_le_self (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2)
    (o : Fin n) {B : List (Edge n)} (hB : ∀ e ∈ B, G.Adj e.1.1 e.1.2 ∨ lam = 1) (V : Finset (Fin n)) :
    ex q B V (Pc q G lam o) ≤ Pc q G lam o V := by
  have hl0 : 0 < lam := by linarith
  have h1 := one_lt_volW G hl0 hn o
  have h2 := m0U_pos q lam hlq
  have ha : 0 ≤ aW q G lam o := by unfold aW; exact div_nonneg (by positivity) (by linarith)
  rw [ex_congr q B V (Pc_eq hn hl hlq o), ex_add, ex_smul, ex_const, Pc_eq hn hl hlq o V]
  have := mul_le_mul_of_nonneg_left (ex_psi_le_self hq hG hl hlq o hB V) ha
  linarith

/-- One fixed block, at the level of `P_o`. -/
theorem ex_Pc_block_rho (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam)
    (hlq : lam < (q : ℝ) ^ 2) {B : List (Edge n)} (hB : ∀ e ∈ B, G.Adj e.1.1 e.1.2 ∨ lam = 1) (o : Fin n)
    {V : Finset (Fin n)} {z : Fin n} (hz : z ∉ V) {ρ : ℝ}
    (hρ : ρ ≤ ratioV q G lam o V (min (wallWt G lam o B V) (m0U q lam + massW G lam o V))) :
    ex q B V (Pc q G lam o) ≤ (1 - ρ) * Pc q G lam o V :=
  (ex_Pc_block hq hn hG hl hlq o hB V).trans (Pc_sub_le hn hl hlq o hz hρ)

/-- Admissible gates do not increase `E F`. -/
theorem ex_FW_le_adm (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2)
    {B : List (Edge n)} (hB : ∀ e ∈ B, G.Adj e.1.1 e.1.2 ∨ lam = 1) (V : Finset (Fin n)) :
    ex q B V (FW q G lam) ≤ FW q G lam V := by
  by_cases hV : Absorbed V
  · rw [ex_of_absorbed q B hV]
  · obtain ⟨o, hF, -⟩ := exists_min (G := G) hn hl hlq hV
    rw [hF]
    exact (ex_mono q B V fun D => FW_le_Pc hn hl hlq o D).trans (ex_Pc_le_self hq hn hG hl hlq o hB V)

/-- One fixed block multiplies `E F` by `1 − ρ`. -/
theorem ex_FW_block (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2)
    {B : List (Edge n)} (hB : ∀ e ∈ B, G.Adj e.1.1 e.1.2 ∨ lam = 1) {ρ : ℝ}
    (hρ : ∀ (o : Fin n) (A : Finset (Fin n)), ¬ Absorbed A → 1 ≤ massW G lam o A →
      ρ ≤ ratioV q G lam o A (min (wallWt G lam o B A) (m0U q lam + massW G lam o A)))
    (V : Finset (Fin n)) : ex q B V (FW q G lam) ≤ (1 - ρ) * FW q G lam V := by
  by_cases hV : Absorbed V
  · rw [ex_of_absorbed q B hV, FW_of_absorbed hV]; simp
  · obtain ⟨o, hF, hM⟩ := exists_min (G := G) hn hl hlq hV
    obtain ⟨z, hz⟩ := exists_not_mem hV
    rw [hF]
    exact (ex_mono q B V fun D => FW_le_Pc hn hl hlq o D).trans
      (ex_Pc_block_rho hq hn hG hl hlq hB o hz (hρ o V hV hM))

/-- The hypotheses of Theorem V force `ρ ≤ 1`. -/
theorem rho_le_one (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2)
    {B : List (Edge n)} (hB : ∀ e ∈ B, G.Adj e.1.1 e.1.2 ∨ lam = 1) {ρ : ℝ}
    (hρ : ∀ (o : Fin n) (A : Finset (Fin n)), ¬ Absorbed A → 1 ≤ massW G lam o A →
      ρ ≤ ratioV q G lam o A (min (wallWt G lam o B A) (m0U q lam + massW G lam o A))) : ρ ≤ 1 := by
  set o : Fin n := ⟨0, by omega⟩
  obtain ⟨hA, hM, z, hz⟩ := singleton_facts (G := G) (lam := lam) hn o
  have h := ex_Pc_block_rho hq hn hG hl hlq hB o hz (hρ o {o} hA hM)
  have h0 := ex_nonneg q B {o} fun D => Pc_nonneg (q := q) (G := G) hn hl hlq o D
  have hP := Pc_pos (q := q) (G := G) hn hl hlq o hz
  by_contra hc
  push Not at hc
  nlinarith

end

end StrongDesign.VProof

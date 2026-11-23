import StrongDesign.TheoremWCharge
import StrongDesign.Proof

/-!
# Theorem W: one Lyapunov function for windows on every graph

Note: `StrongDesign/note/unified.md`, Sections 1, 2 and 4.

For a centre `o`, `P_o(V) = (m₀ + 1) D_o(V)/((Ω_o − 1)(m₀ + M_o(V)))`, an affine function of `ψ_o = 1/(m₀ + M_o)`.
`F(V) = 0` on absorbed sets and `min_o P_o(V)` otherwise. By Lemma A every gate on an edge of `G` does not increase
`E F`; a block firing every edge of `G` multiplies it by `1 − ρ` (charging lemma of `TheoremWCharge.lean` and the
BFS matchings of `BfsMatch.lean`). Since `F ≤ 1` and `F ≥ λ^{−diam}/Ω²` on non-absorbed sets, `alpha ≤ Ω² λ^{diam}
(1 − ρ)^R`.

## Main results

* `theoremW : TheoremW`.
* `theoremWTau : TheoremWTau` (with `omegaDegree` and Theorem 2).
-/

open Finset

noncomputable section

namespace StrongDesign.WProof

open StrongDesign.Coins StrongDesign.WCharge

variable {n : ℕ}

/-! ## The functions `P_o` and `F` -/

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

/-- `P_o ≥ λ^{−diam}/Ω²` on sets that are not the whole register. -/
theorem Pc_ge (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) {Ω : ℝ}
    (hΩ : ∀ o, volW G lam o ≤ Ω) (o : Fin n) {V : Finset (Fin n)} {z : Fin n} (hz : z ∉ V) :
    (lam ^ G.diam)⁻¹ / Ω ^ 2 ≤ Pc q G lam o V := by
  have hl0 : 0 < lam := by linarith
  have h1 := one_lt_volW G hl0 hn o
  have h2 := m0U_pos q lam hlq
  have h3 := massW_nonneg G hl0 o V
  have hMΩ : massW G lam o V ≤ volW G lam o := massW_le_volW hl V
  have hΩo := hΩ o
  have hkz : (lam ^ G.diam)⁻¹ ≤ kWt G lam o z := by
    have hne : Nonempty (Fin n) := ⟨o⟩
    have hd : G.dist o z ≤ G.diam :=
      SimpleGraph.dist_le_diam ((SimpleGraph.connected_iff_ediam_ne_top).1 hG)
    unfold kWt
    rw [← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hd
  have hD : kWt G lam o z ≤ defW G lam o V :=
    Finset.single_le_sum (f := fun z => kWt G lam o z) (fun z _ => (kWt_pos G hl0 o z).le)
      (Finset.mem_compl.2 hz)
  have hk0 : 0 ≤ (lam ^ G.diam)⁻¹ := by positivity
  have hden : 0 < (volW G lam o - 1) * (m0U q lam + massW G lam o V) := mul_pos (by linarith) (by linarith)
  have hden' : (volW G lam o - 1) * (m0U q lam + massW G lam o V) ≤ Ω ^ 2 * (m0U q lam + 1) := by
    have e1 : volW G lam o - 1 ≤ Ω := by linarith
    have e2 : m0U q lam + massW G lam o V ≤ Ω * (m0U q lam + 1) := by nlinarith
    calc (volW G lam o - 1) * (m0U q lam + massW G lam o V) ≤ Ω * (Ω * (m0U q lam + 1)) :=
          mul_le_mul e1 e2 (by linarith) (by linarith)
      _ = Ω ^ 2 * (m0U q lam + 1) := by ring
  unfold Pc
  rw [div_le_div_iff₀ (by nlinarith) hden]
  calc (lam ^ G.diam)⁻¹ * ((volW G lam o - 1) * (m0U q lam + massW G lam o V))
      ≤ defW G lam o V * (Ω ^ 2 * (m0U q lam + 1)) :=
        mul_le_mul (hkz.trans hD) hden' hden.le (defW_nonneg G hl0 o V)
    _ = (m0U q lam + 1) * defW G lam o V * Ω ^ 2 := by ring

/-- `E P_o(end) ≤ P_o(V) − a_o c/(m₀ + Ω_o)² · gainEx`. -/
theorem ex_Pc_le (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2)
    (o : Fin n) {B : List (Edge n)} (hB : ∀ e ∈ B, G.Adj e.1.1 e.1.2) (V : Finset (Fin n)) :
    ex q B V (Pc q G lam o) ≤ Pc q G lam o V -
      aW q G lam o * (cU q lam / (m0U q lam + volW G lam o) ^ 2) * gainEx q G lam o B V := by
  have hl0 : 0 < lam := by linarith
  have h1 := one_lt_volW G hl0 hn o
  have h2 := m0U_pos q lam hlq
  have ha : 0 ≤ aW q G lam o := by unfold aW; exact div_nonneg (by positivity) (by linarith)
  rw [ex_congr q B V (Pc_eq hn hl hlq o), ex_add, ex_smul, ex_const, Pc_eq hn hl hlq o V]
  have := mul_le_mul_of_nonneg_left (ex_psi_le hq hG hl hlq o B hB V) ha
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

/-- `1[not absorbed] ≤ Ω² λ^{diam} F`. -/
theorem notAbs_le (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) {Ω : ℝ}
    (hΩ : ∀ o, volW G lam o ≤ Ω) (V : Finset (Fin n)) :
    notAbs V ≤ Ω ^ 2 * lam ^ G.diam * FW q G lam V := by
  by_cases hV : Absorbed V
  · simp [notAbs, hV, FW_of_absorbed hV]
  · rw [show notAbs V = 1 by simp [notAbs, hV]]
    obtain ⟨o, hF, -⟩ := exists_min (G := G) hn hl hlq hV
    have hz : ∃ z, z ∉ V := by
      by_contra h
      push Not at h
      exact hV (Or.inr (Finset.eq_univ_iff_forall.2 h))
    obtain ⟨z, hz⟩ := hz
    have h := Pc_ge (q := q) hn hG hl hlq hΩ o hz
    rw [← hF] at h
    have hl0 : 0 < lam := by linarith
    have hΩ1 : 1 < Ω := (one_lt_volW G hl0 hn o).trans_le (hΩ o)
    have hK : 0 < Ω ^ 2 * lam ^ G.diam := by positivity
    calc (1 : ℝ) = Ω ^ 2 * lam ^ G.diam * ((lam ^ G.diam)⁻¹ / Ω ^ 2) := by field_simp
      _ ≤ Ω ^ 2 * lam ^ G.diam * FW q G lam V := mul_le_mul_of_nonneg_left h hK.le

/-- Gates on edges of `G` do not increase `E F`. -/
theorem ex_FW_le (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2)
    {W : List (Edge n)} (hW : ∀ e ∈ W, G.Adj e.1.1 e.1.2) (V : Finset (Fin n)) :
    ex q W V (FW q G lam) ≤ FW q G lam V := by
  by_cases hV : Absorbed V
  · rw [ex_of_absorbed q W hV]
  · obtain ⟨o, hF, -⟩ := exists_min (G := G) hn hl hlq hV
    have hl0 : 0 < lam := by linarith
    have h1 := one_lt_volW G hl0 hn o
    have h2 := m0U_pos q lam hlq
    have ha : 0 ≤ aW q G lam o := by unfold aW; exact div_nonneg (by positivity) (by linarith)
    have hκ : 0 ≤ cU q lam / (m0U q lam + volW G lam o) ^ 2 :=
      div_nonneg (cU_pos q lam hlq).le (by positivity)
    have hg := gainEx_nonneg q G hl0 o W V
    calc ex q W V (FW q G lam) ≤ ex q W V (Pc q G lam o) := ex_mono q W V fun D => FW_le_Pc hn hl hlq o D
      _ ≤ Pc q G lam o V - aW q G lam o * (cU q lam / (m0U q lam + volW G lam o) ^ 2) *
            gainEx q G lam o W V := ex_Pc_le hq hn hG hl hlq o hW V
      _ ≤ FW q G lam V := by rw [hF]; nlinarith [mul_nonneg ha hκ]

end

/-! ## The matching -/

/-- A vertex-disjoint set of conflict edges of `G` at `V` carrying `D_o(V) ≤ 2 Δ Ω² ∑ k_min`
(for `o ∈ V`, or `M_o(V) ≥ 1`). -/
theorem exists_matching {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected) {lam Ω : ℝ}
    (hl : 1 ≤ lam) {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) (hΩ : ∀ o, volW G lam o ≤ Ω) (o : Fin n)
    (V : Finset (Fin n)) (hM : 1 ≤ massW G lam o V) :
    ∃ Mt : Finset (Edge n), (∀ e ∈ Mt, G.Adj e.1.1 e.1.2) ∧ (∀ e ∈ Mt, IsConflict V e) ∧ VDisj Mt ∧
      defW G lam o V ≤ 2 * Δ * Ω ^ 2 * ∑ e ∈ Mt, kMin G lam o e := by
  have hl0 : 0 < lam := by linarith
  have hΩ1 : 1 ≤ Ω := (one_le_volW G hl0 o).trans (hΩ o)
  have hwt : ∀ Mt : Finset (Edge n), 0 ≤ ∑ e ∈ Mt, kMin G lam o e := fun Mt =>
    Finset.sum_nonneg fun e _ => le_min (kWt_pos G hl0 o _).le (kWt_pos G hl0 o _).le
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  obtain ⟨M1, h1a, h1c, h1d, h1w⟩ := exists_matching_tops hG hl hdeg (o := o) (lam := lam) V
  have hmiss := sum_missing_le_tops hG hl hΩ (o := o) V
  have w1 := hwt M1
  by_cases ho : o ∈ V
  · refine ⟨M1, h1a, h1c, h1d, ?_⟩
    have hD : defW G lam o V = ∑ z ∈ bfsMiss G o V, kWt G lam o z := by
      rw [bfsMiss_eq_compl hG ho]; rfl
    have e1 : Ω * (Δ * ∑ e ∈ M1, kMin G lam o e) ≤ 2 * Ω ^ 2 * (Δ * ∑ e ∈ M1, kMin G lam o e) := by
      have := mul_nonneg hΔ0 w1
      exact mul_le_mul_of_nonneg_right (by nlinarith) this
    have e2 := mul_le_mul_of_nonneg_left h1w (by linarith : (0 : ℝ) ≤ Ω)
    unfold kMin at e1 ⊢
    nlinarith
  · obtain ⟨M2, h2a, h2c, h2d, h2w⟩ := exists_matching_entries hG hl hdeg (o := o) (lam := lam) V
    have w2 := hwt M2
    have hent := mass_le_entries hG hl hΩ ho
    have hdm := defW_le_miss_add_vol (G := G) (o := o) hl V
    have hΩo := hΩ o
    set s1 := ∑ e ∈ M1, kMin G lam o e
    set s2 := ∑ e ∈ M2, kMin G lam o e
    have h1w' : ∑ t ∈ bfsTops G o V, kWt G lam o t ≤ Δ * s1 := h1w
    have h2w' : ∑ v ∈ bfsEntries G o V, kWt G lam o v ≤ Δ * s2 := h2w
    -- D ≤ Ω Δ s1 + Ω² Δ s2
    have hDb : defW G lam o V ≤ Ω * (Δ * s1) + Ω ^ 2 * (Δ * s2) := by
      have a1 : ∑ z ∈ bfsMiss G o V, kWt G lam o z ≤ Ω * (Δ * s1) :=
        hmiss.trans (mul_le_mul_of_nonneg_left h1w' (by linarith))
      have a2 : massW G lam o V ≤ Ω * (Δ * s2) :=
        hent.trans (mul_le_mul_of_nonneg_left h2w' (by linarith))
      have a3 : Ω ≤ Ω * massW G lam o V := by nlinarith
      have a4 : Ω * massW G lam o V ≤ Ω * (Ω * (Δ * s2)) := mul_le_mul_of_nonneg_left a2 (by linarith)
      nlinarith
    have p1 := mul_nonneg hΔ0 w1
    have p2 := mul_nonneg hΔ0 w2
    have q1 : Ω * (Δ * s1) ≤ Ω ^ 2 * (Δ * s1) := mul_le_mul_of_nonneg_right (by nlinarith) p1
    by_cases hs : s2 ≤ s1
    · refine ⟨M1, h1a, h1c, h1d, ?_⟩
      have : Ω ^ 2 * (Δ * s2) ≤ Ω ^ 2 * (Δ * s1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hΔ0) (by positivity)
      nlinarith
    · refine ⟨M2, h2a, h2c, h2d, ?_⟩
      have : Ω ^ 2 * (Δ * s1) ≤ Ω ^ 2 * (Δ * s2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hΔ0) (by positivity)
      nlinarith

/-! ## One block -/

/-- The arithmetic of one block. -/
theorem block_arith {c m0 Ωo Ω M D wt lam Δ g : ℝ} (hc : 0 ≤ c) (hm0 : 0 < m0) (hΩo : 1 < Ωo)
    (hΩoΩ : Ωo ≤ Ω) (hM : 1 ≤ M) (hl : 1 ≤ lam) (hΔ : 0 < Δ) (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * Δ * Ω ^ 2 * wt) (hg : (1 / (2 * lam)) * wt ≤ g) :
    c * (m0 + 1) / (4 * lam * Δ * Ω ^ 2 * (m0 + Ω)) * ((m0 + 1) * D / ((Ωo - 1) * (m0 + M))) ≤
      (m0 + 1) * (m0 + Ωo) / (Ωo - 1) * (c / (m0 + Ωo) ^ 2) * g := by
  have hl0 : 0 < lam := by linarith
  have hΩ : 0 < Ω := by linarith
  set w' := (1 / (2 * lam)) * wt with hw'
  have hwt : wt = 2 * lam * w' := by rw [hw']; field_simp
  have hK : D ≤ 4 * lam * Δ * Ω ^ 2 * w' := by rw [hwt] at hD; linarith
  have hw0 : 0 ≤ w' := by
    have : 0 ≤ 4 * lam * Δ * Ω ^ 2 * w' := hD0.trans hK
    have hpos : 0 < 4 * lam * Δ * Ω ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_right (by linarith) hpos
  have hX : 0 < (m0 + 1) / (Ωo - 1) := div_pos (by linarith) (by linarith)
  have lhs_eq : c * (m0 + 1) / (4 * lam * Δ * Ω ^ 2 * (m0 + Ω)) * ((m0 + 1) * D / ((Ωo - 1) * (m0 + M))) =
      (m0 + 1) / (Ωo - 1) * (c * (m0 + 1) * D / (4 * lam * Δ * Ω ^ 2 * (m0 + Ω) * (m0 + M))) := by
    have : Ωo - 1 ≠ 0 := by linarith
    have : m0 + M ≠ 0 := by linarith
    have : m0 + Ω ≠ 0 := by linarith
    field_simp
  have rhs_eq : (m0 + 1) * (m0 + Ωo) / (Ωo - 1) * (c / (m0 + Ωo) ^ 2) * g =
      (m0 + 1) / (Ωo - 1) * (c * g / (m0 + Ωo)) := by
    have : Ωo - 1 ≠ 0 := by linarith
    have : m0 + Ωo ≠ 0 := by linarith
    field_simp
  rw [lhs_eq, rhs_eq]
  refine mul_le_mul_of_nonneg_left ?_ hX.le
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  have hA : (m0 + 1) * (m0 + Ωo) ≤ (m0 + M) * (m0 + Ω) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hcg : c * w' ≤ c * g := mul_le_mul_of_nonneg_left hg hc
  calc c * (m0 + 1) * D * (m0 + Ωo) = c * ((m0 + 1) * (m0 + Ωo)) * D := by ring
    _ ≤ c * ((m0 + M) * (m0 + Ω)) * (4 * lam * Δ * Ω ^ 2 * w') :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA hc) hK hD0 (mul_nonneg hc (by positivity))
    _ = (c * w') * (4 * lam * Δ * Ω ^ 2 * (m0 + Ω) * (m0 + M)) := by ring
    _ ≤ (c * g) * (4 * lam * Δ * Ω ^ 2 * (m0 + Ω) * (m0 + M)) :=
        mul_le_mul_of_nonneg_right hcg (by positivity)

/-- One block firing every edge of `G` multiplies `E P_o` by `1 − ρ`, from a set with `M_o ≥ 1`. -/
theorem ex_block {q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {lam Ω : ℝ} {Δ : ℕ} (hq : 2 ≤ q)
    (hn : 2 ≤ n) (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) (hΔ : 1 ≤ Δ) (hl : 1 ≤ lam)
    (hlq : lam < (q : ℝ) ^ 2) (hΩ : ∀ o, volW G lam o ≤ Ω) {B : List (Edge n)}
    (hB : ∀ e ∈ B, G.Adj e.1.1 e.1.2) (hcov : CoversG G B) (o : Fin n) (V : Finset (Fin n))
    (hM : 1 ≤ massW G lam o V) :
    ex q B V (Pc q G lam o) ≤ (1 - rhoW q lam Δ Ω) * Pc q G lam o V := by
  have hl0 : 0 < lam := by linarith
  obtain ⟨Mt, ha, hc, hd, hD⟩ := exists_matching hG hl hdeg hΩ o V hM
  have hocc : ∀ e ∈ Mt, ∃ f ∈ B, edgeSym f = edgeSym e := fun e he => hcov _ _ (ha e he)
  have hg := gainEx_ge_charge (q := q) hl hG o B hB V Mt hd hc hocc
  have hex := ex_Pc_le hq hn hG hl hlq o hB V
  have harith := block_arith (cU_pos q lam hlq).le (m0U_pos q lam hlq) (one_lt_volW G hl0 hn o) (hΩ o) hM
    hl (by exact_mod_cast hΔ : (0 : ℝ) < Δ) (defW_nonneg G hl0 o V) hD hg
  have hP : Pc q G lam o V = (m0U q lam + 1) * defW G lam o V /
      ((volW G lam o - 1) * (m0U q lam + massW G lam o V)) := rfl
  unfold rhoW
  rw [← hP] at harith
  unfold aW at hex
  nlinarith

/-! ## Windows whose gates satisfy a predicate -/

theorem ex_flatA {q : ℕ} {g : Finset (Fin n) → ℝ} {η : ℝ} (hη : 0 ≤ η) {A : Edge n → Prop}
    {P : List (Edge n) → Prop}
    (hW : ∀ (W : List (Edge n)), (∀ e ∈ W, A e) → ∀ V : Finset (Fin n), ex q W V g ≤ g V)
    (hB : ∀ B, P B → (∀ e ∈ B, A e) → ∀ V : Finset (Fin n), ex q B V g ≤ η * g V)
    (Z : List (List (Edge n) × List (Edge n))) (hZ : ∀ p ∈ Z, P p.1)
    (hZA : ∀ e ∈ flat Z, A e) (V : Finset (Fin n)) :
    ex q (flat Z) V g ≤ η ^ Z.length * g V := by
  induction Z generalizing V with
  | nil => simp [flat]
  | cons p Z ih =>
    have hZ' : ∀ p' ∈ Z, P p'.1 := fun p' hp' => hZ p' (List.mem_cons_of_mem _ hp')
    have hflat : flat (p :: Z) = p.1 ++ (p.2 ++ flat Z) := by simp [flat]
    rw [hflat] at hZA
    rw [hflat, ex_append]
    have hA1 : ∀ e ∈ p.1, A e := fun e he => hZA e (List.mem_append_left _ he)
    have hA2 : ∀ e ∈ p.2, A e := fun e he => hZA e (List.mem_append_right _ (List.mem_append_left _ he))
    have hA3 : ∀ e ∈ flat Z, A e := fun e he =>
      hZA e (List.mem_append_right _ (List.mem_append_right _ he))
    have h1 : ∀ V', ex q (p.2 ++ flat Z) V' g ≤ η ^ Z.length * g V' := by
      intro V'
      rw [ex_append]
      calc ex q p.2 V' (fun V'' => ex q (flat Z) V'' g)
          ≤ ex q p.2 V' (fun V'' => η ^ Z.length * g V'') := ex_mono q _ _ fun D => ih hZ' hA3 D
        _ = η ^ Z.length * ex q p.2 V' g := ex_smul q _ _ _ _
        _ ≤ η ^ Z.length * g V' := mul_le_mul_of_nonneg_left (hW _ hA2 _) (pow_nonneg hη _)
    calc ex q p.1 V (fun V' => ex q (p.2 ++ flat Z) V' g)
        ≤ ex q p.1 V (fun V' => η ^ Z.length * g V') := ex_mono q _ _ h1
      _ = η ^ Z.length * ex q p.1 V g := ex_smul q _ _ _ _
      _ ≤ η ^ Z.length * (η * g V) :=
          mul_le_mul_of_nonneg_left (hB _ (hZ p (by simp)) hA1 _) (pow_nonneg hη _)
      _ = η ^ (p :: Z).length * g V := by rw [List.length_cons]; ring

/-- `ex_windows` when only lists of gates satisfying `A` need to be controlled. -/
theorem ex_windowsA {q L R : ℕ} {S : Fin L → Edge n} {P : List (Edge n) → Prop} {A : Edge n → Prop}
    (hS : HasWindows S R P) (hSA : ∀ i, A (S i)) {g : Finset (Fin n) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hW : ∀ (W : List (Edge n)), (∀ e ∈ W, A e) → ∀ V : Finset (Fin n), ex q W V g ≤ g V)
    (hB : ∀ B, P B → (∀ e ∈ B, A e) → ∀ V : Finset (Fin n), ex q B V g ≤ η * g V) (V : Finset (Fin n)) :
    ex q (List.ofFn S) V g ≤ η ^ R * g V := by
  have hall : ∀ e ∈ List.ofFn S, A e := fun e he => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    exact hSA i
  obtain ⟨W, Bw, hP, hS⟩ := hS
  set Z : List (List (Edge n) × List (Edge n)) := List.ofFn fun k : Fin R => (Bw k, W k.succ) with hZ
  have hflat : (List.ofFn fun k : Fin R => Bw k ++ W k.succ).flatten = flat Z := by
    simp only [flat, hZ, List.map_ofFn]; rfl
  have hlen : Z.length = R := by simp [hZ]
  have hZP : ∀ p ∈ Z, P p.1 := by
    intro p hp
    simp only [hZ, List.mem_ofFn] at hp
    obtain ⟨k, rfl⟩ := hp
    exact hP k
  rw [hS, hflat] at hall
  have hA0 : ∀ e ∈ W 0, A e := fun e he => hall e (List.mem_append_left _ he)
  have hAZ : ∀ e ∈ flat Z, A e := fun e he => hall e (List.mem_append_right _ he)
  rw [hS, hflat, ex_append]
  calc ex q (W 0) V (fun V' => ex q (flat Z) V' g)
      ≤ ex q (W 0) V (fun V' => η ^ R * g V') :=
        ex_mono q _ _ fun D => by have := ex_flatA hη hW hB Z hZP hAZ D; rwa [hlen] at this
    _ = η ^ R * ex q (W 0) V g := ex_smul q _ _ _ _
    _ ≤ η ^ R * g V := mul_le_mul_of_nonneg_left (hW _ hA0 _) (pow_nonneg hη _)

/-! ## Graph facts -/

theorem exists_adj {G : SimpleGraph (Fin n)} (hn : 2 ≤ n) (hG : G.Connected) (k : Fin n) :
    ∃ w, G.Adj k w := by
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v ≠ k := by
    by_cases h0 : k.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  obtain ⟨p⟩ := hG.preconnected k v
  cases p with
  | nil => exact absurd rfl hv.symm
  | cons hadj _ => exact ⟨_, hadj⟩

theorem one_le_Δ {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hn : 2 ≤ n) (hG : G.Connected) {Δ : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) : 1 ≤ Δ := by
  obtain ⟨w, hw⟩ := exists_adj hn hG ⟨0, by omega⟩
  have : 0 < G.degree ⟨0, by omega⟩ :=
    Finset.card_pos.2 ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).2 hw⟩
  exact this.trans_le (hdeg _)

theorem rhoW_nonneg {q : ℕ} {lam : ℝ} {Δ : ℕ} {Ω : ℝ} (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (hΩ : 1 ≤ Ω) :
    0 ≤ rhoW q lam Δ Ω := by
  have := cU_pos q lam hlq
  have := m0U_pos q lam hlq
  unfold rhoW
  apply div_nonneg (by positivity)
  have : (0 : ℝ) ≤ lam := by linarith
  have : (0 : ℝ) ≤ Ω := by linarith
  positivity

theorem rhoW_le_one {q : ℕ} {lam : ℝ} {Δ : ℕ} {Ω : ℝ} (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (hΩ : 1 ≤ Ω)
    (hΔ : 1 ≤ Δ) : rhoW q lam Δ Ω ≤ 1 := by
  have hc := cU_lt_one q lam hlq
  have hc0 := cU_pos q lam hlq
  have hm := m0U_pos q lam hlq
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  unfold rhoW
  rw [div_le_one (by positivity)]
  have h1 : 1 ≤ 4 * lam * Δ * Ω ^ 2 := by
    have : 1 ≤ Ω ^ 2 := one_le_pow₀ hΩ
    have : 1 ≤ lam * Δ := one_le_mul_of_one_le_of_one_le hl hΔ'
    nlinarith
  have h2 : cU q lam * (m0U q lam + 1) ≤ 1 * (m0U q lam + Ω) := by nlinarith
  nlinarith

end StrongDesign.WProof

namespace StrongDesign

open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof

/-- Theorem W: `alpha(S, V) ≤ Ω² λ^{diam} (1 − ρ)^R`. -/
theorem theoremW : TheoremW := by
  intro n q G _ Δ lam Ω L R S V hq hn hG hdeg hl hlq hΩ hSadj hW
  have hl0 : 0 < lam := by linarith
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hΩ1 : 1 ≤ Ω := (one_le_volW G hl0 ⟨0, by omega⟩).trans (hΩ _)
  have hΔ := one_le_Δ hn hG hdeg
  have hρ0 := rhoW_nonneg (q := q) (Δ := Δ) hl hlq hΩ1
  have hρ1 := rhoW_le_one (q := q) hl hlq hΩ1 hΔ
  have hη : 0 ≤ 1 - rhoW q lam Δ Ω := by linarith
  have hwin := ex_windowsA (q := q) (g := FW q G lam) (A := fun e => G.Adj e.1.1 e.1.2) hW hSadj hη
    (fun W hW' V' => ex_FW_le hq hn hG hl hlq hW' V')
    (fun B hcov hB V' => by
      by_cases hV' : Absorbed V'
      · rw [ex_of_absorbed q B hV', FW_of_absorbed hV']; simp
      · obtain ⟨o, hF, hM⟩ := exists_min (G := G) hn hl hlq hV'
        rw [hF]
        exact (ex_mono q B V' fun D => FW_le_Pc hn hl hlq o D).trans
          (ex_block hq hn hG hdeg hΔ hl hlq hΩ hB hcov o V' hM)) V
  have hK : 0 ≤ Ω ^ 2 * lam ^ G.diam := by positivity
  rw [alphaFrom_eq_ex]
  calc ex q (List.ofFn S) V notAbs
      ≤ ex q (List.ofFn S) V (fun D => Ω ^ 2 * lam ^ G.diam * FW q G lam D) :=
        ex_mono q _ V fun D => notAbs_le hn hG hl hlq hΩ D
    _ = Ω ^ 2 * lam ^ G.diam * ex q (List.ofFn S) V (FW q G lam) := ex_smul q _ _ _ _
    _ ≤ Ω ^ 2 * lam ^ G.diam * ((1 - rhoW q lam Δ Ω) ^ R * FW q G lam V) :=
        mul_le_mul_of_nonneg_left hwin hK
    _ ≤ Ω ^ 2 * lam ^ G.diam * ((1 - rhoW q lam Δ Ω) ^ R * 1) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (FW_le_one hn hl hlq V) (pow_nonneg hη R)) hK
    _ = Ω ^ 2 * lam ^ G.diam * (1 - rhoW q lam Δ Ω) ^ R := by ring

namespace WProof

variable {n : ℕ}

theorem coversG_reverse {G : SimpleGraph (Fin n)} {B : List (Edge n)} (h : CoversG G B) :
    CoversG G B.reverse := fun x y hxy => by
  obtain ⟨e, he, hs⟩ := h x y hxy
  exact ⟨e, List.mem_reverse.2 he, hs⟩

theorem hasWindows_rev {G : SimpleGraph (Fin n)} {L R : ℕ} (S : Fin L → Edge n)
    (h : HasWindows S R (CoversG G)) : HasWindows (rev S) R (CoversG G) := by
  have h1 : Grid.HW (List.ofFn S) R (CoversG G) := h
  have h2 := Grid.HW_reverse (fun B hB => coversG_reverse hB) R _ h1
  have h3 : List.ofFn (rev S) = (List.ofFn S).reverse := Grid.ofFn_rev S
  show Grid.HW (List.ofFn (rev S)) R (CoversG G)
  rw [h3]; exact h2

theorem everyTouched_of {G : SimpleGraph (Fin n)} (hn : 2 ≤ n) (hG : G.Connected) {L R : ℕ}
    (S : Fin L → Edge n) (hR : 1 ≤ R) (h : HasWindows S R (CoversG G)) : EveryTouched S := by
  obtain ⟨W, Bw, hP, hS⟩ := h
  intro k
  obtain ⟨w, hw⟩ := exists_adj hn hG k
  obtain ⟨e, he, hs⟩ := hP ⟨0, hR⟩ k w hw
  have hk : k = e.1.1 ∨ k = e.1.2 := by
    have : k ∈ edgeSym e := by rw [hs]; exact Sym2.mem_mk_left _ _
    simpa [edgeSym] using this
  have hmem : e ∈ List.ofFn S := by
    rw [hS]
    refine List.mem_append_right _ (List.mem_flatten.2 ⟨Bw ⟨0, hR⟩ ++ W (Fin.succ ⟨0, hR⟩), ?_, ?_⟩)
    · exact List.mem_ofFn.2 ⟨⟨0, hR⟩, rfl⟩
    · exact List.mem_append_left _ he
  obtain ⟨i, hi⟩ := List.mem_ofFn.1 hmem
  exact ⟨i, by rw [hi]; exact hk.imp Eq.symm Eq.symm⟩

/-- The `τ` bound for one schedule. -/
theorem tau_le {n q : ℕ} [NeZero q] {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ : ℕ} {lam ε : ℝ}
    {L R : ℕ} (S : Fin L → Edge n) (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ Δ) (hl : 1 ≤ lam) (hlt : (Δ : ℝ) - 1 < lam) (hlq : lam < (q : ℝ) ^ 2)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hSadj : ∀ i, G.Adj (S i).1.1 (S i).1.2) (hW : HasWindows S R (CoversG G))
    (hR : (G.diam * Real.log lam + 2 * Real.log (omegaDeg lam Δ) + Real.log (n / ε)) /
        rhoW q lam Δ (omegaDeg lam Δ) ≤ R) :
    tau (q := q) S ≤ ε := by
  set Ω := omegaDeg lam Δ with hΩdef
  have hl0 : 0 < lam := by linarith
  have hΩ : ∀ o, volW G lam o ≤ Ω := fun o => omegaDegree n G Δ lam o hG hdeg hlt hl
  have hΔ := one_le_Δ hn hG hdeg
  have hΩ1 : 1 < Ω := (one_lt_volW G hl0 hn ⟨0, by omega⟩).trans_le (hΩ _)
  have hρ0 : 0 < rhoW q lam Δ Ω := by
    have := cU_pos q lam hlq
    have := m0U_pos q lam hlq
    have : (0 : ℝ) < Δ := by exact_mod_cast hΔ
    unfold rhoW
    have : (0 : ℝ) < Ω := by linarith
    positivity
  set ρ := rhoW q lam Δ Ω with hρ
  set num := G.diam * Real.log lam + 2 * Real.log Ω + Real.log (n / ε) with hnum
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnε : 1 < (n : ℝ) / ε := by
    rw [lt_div_iff₀ hε]; linarith
  have hnum0 : 0 < num := by
    have a1 : 0 ≤ (G.diam : ℝ) * Real.log lam := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hl)
    have a2 : 0 < Real.log Ω := Real.log_pos hΩ1
    have a3 : 0 < Real.log (n / ε) := Real.log_pos hnε
    linarith
  have hR1 : 1 ≤ R := by
    have : (0 : ℝ) < R := (div_pos hnum0 hρ0).trans_le hR
    exact_mod_cast this
  have hρR : num ≤ ρ * R := by
    rw [div_le_iff₀ hρ0] at hR; linarith
  have hT := everyTouched_of hn hG S hR1 hW
  have ht := (theorem2 n q hq hn L S hT).2.1
  set K := Ω ^ 2 * lam ^ G.diam with hK
  have hK0 : 0 < K := by positivity
  have hA : ∀ y, alphaAt q S y ≤ K * (1 - ρ) ^ R := fun y => by
    rw [alphaAt_eq_alphaFrom]
    exact theoremW n q G Δ lam Ω L R S {y} hq hn hG hdeg hl hlq hΩ hSadj hW
  have hρ1 := rhoW_le_one (q := q) hl hlq hΩ1.le hΔ
  have hpow : (1 - ρ) ^ R ≤ Real.exp (-(ρ * R)) := by
    calc (1 - ρ) ^ R ≤ Real.exp (-ρ) ^ R :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg ρ) R
      _ = Real.exp (-(ρ * R)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hlog : Real.log (n * K / ε) = num := by
    have e1 : (n : ℝ) * K / ε = Ω ^ 2 * lam ^ G.diam * (n / ε) := by rw [hK]; ring
    rw [e1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, hnum]
    push_cast
    ring
  have hexp : (n : ℝ) * K / ε = Real.exp num := by
    rw [← hlog, Real.exp_log (by positivity)]
  refine ht.trans ?_
  calc ∑ y, alphaAt q S y ≤ ∑ _y : Fin n, K * (1 - ρ) ^ R := Finset.sum_le_sum fun y _ => hA y
    _ = n * K * (1 - ρ) ^ R := by simp [Finset.sum_const]; ring
    _ ≤ n * K * Real.exp (-(ρ * R)) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ε * (n * K / ε) * Real.exp (-(ρ * R)) := by field_simp
    _ = ε * Real.exp (num - ρ * R) := by rw [hexp, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ ε * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        rw [Real.exp_le_one_iff]; linarith
    _ = ε := mul_one ε

end WProof

/-- Theorem W, explicit form: `τ(S) ≤ ε` and `τ(S^rev) ≤ ε`. -/
theorem theoremWTau : TheoremWTau := by
  intro n q _ G _ Δ lam ε L R S hq hn hG hdeg hl hlt hlq hε hε1 hSadj hW hR
  exact ⟨WProof.tau_le S hq hn hG hdeg hl hlt hlq hε hε1 hSadj hW hR,
    WProof.tau_le (rev S) hq hn hG hdeg hl hlt hlq hε hε1 (fun i => hSadj _)
      (WProof.hasWindows_rev S hW) hR⟩

end StrongDesign

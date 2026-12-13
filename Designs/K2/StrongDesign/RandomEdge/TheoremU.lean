import StrongDesign.UnifiedLemmaA
import StrongDesign.RandomEdge.AnnealedLyap
import StrongDesign.RandomEdge.Annealed
import StrongDesign.OmegaDegree

/-!
# Theorem U and Lemma B(a) for independently sampled edges

Proofs of `TheoremU`, `LemmaBa`, `TheoremUSparsestTau` and, given `LemmaBb`, `TheoremUTau`
(note `StrongDesign/note/unified.md`, Section 3).

The Lyapunov function is `F(V) = min_o P_o(V)` on non-absorbed sets and `0` on absorbed ones, with
`P_o(V) = (m₀ + 1) D_o(V) / ((Ω_o − 1)(m₀ + M_o(V)))`. Lemma A, summed over the sampled edge, shows
`E F(V') ≤ (1 − c κ) F(V)`; `abarFrom_le_of_lyap` turns this into the bound of Theorem U.

## Main results (namespace `StrongDesign`)

* `theoremU : TheoremU`, `lemmaBa : LemmaBa`.
* `theoremUTau_of : LemmaBb → TheoremUTau`, `theoremUSparsestTau : TheoremUSparsestTau`.
-/

open Real

noncomputable section

namespace StrongDesign

namespace TU

variable {n q : ℕ} {G : SimpleGraph (Fin n)} {w : Edge n → ℝ} {lam : ℝ}

/-- `P_o(V) = (m₀ + 1) D_o(V) / ((Ω_o − 1)(m₀ + M_o(V)))`. -/
def Pw (G : SimpleGraph (Fin n)) (lam m0 : ℝ) (o : Fin n) (V : Finset (Fin n)) : ℝ :=
  (m0 + 1) * defW G lam o V / ((volW G lam o - 1) * (m0 + massW G lam o V))

/-- `a_o = (m₀ + 1)(m₀ + Ω_o)/(Ω_o − 1)`. -/
def aW (G : SimpleGraph (Fin n)) (lam m0 : ℝ) (o : Fin n) : ℝ :=
  (m0 + 1) * (m0 + volW G lam o) / (volW G lam o - 1)

/-- The Lyapunov function `F`. -/
def Fw (G : SimpleGraph (Fin n)) (lam m0 : ℝ) (V : Finset (Fin n)) : ℝ :=
  if Absorbed V then 0 else ⨅ o : Fin n, Pw G lam m0 o V

theorem Fw_of_absorbed {V : Finset (Fin n)} (h : Absorbed V) (lam m0 : ℝ) : Fw G lam m0 V = 0 := by
  simp [Fw, h]

theorem Fw_of_not {V : Finset (Fin n)} (h : ¬ Absorbed V) (lam m0 : ℝ) :
    Fw G lam m0 V = ⨅ o : Fin n, Pw G lam m0 o V := by
  simp [Fw, h]

theorem Pw_nonneg (hl0 : 0 < lam) (hn : 2 ≤ n) {m0 : ℝ} (hm0 : 0 < m0) (o : Fin n) (V : Finset (Fin n)) :
    0 ≤ Pw G lam m0 o V := by
  have h1 := one_lt_volW G hl0 hn o
  have h2 := massW_nonneg G hl0 o V
  have h3 := defW_nonneg G hl0 o V
  unfold Pw
  exact div_nonneg (mul_nonneg (by linarith) h3) (mul_nonneg (by linarith) (by linarith))

theorem Fw_nonneg (hl0 : 0 < lam) (hn : 2 ≤ n) {m0 : ℝ} (hm0 : 0 < m0) (V : Finset (Fin n)) :
    0 ≤ Fw G lam m0 V := by
  by_cases h : Absorbed V
  · rw [Fw_of_absorbed h]
  · rw [Fw_of_not h]
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact Real.iInf_nonneg fun o => Pw_nonneg hl0 hn hm0 o V

theorem Fw_le_Pw (hl0 : 0 < lam) (hn : 2 ≤ n) {m0 : ℝ} (hm0 : 0 < m0) (o : Fin n) (V : Finset (Fin n)) :
    Fw G lam m0 V ≤ Pw G lam m0 o V := by
  by_cases h : Absorbed V
  · rw [Fw_of_absorbed h]; exact Pw_nonneg hl0 hn hm0 o V
  · rw [Fw_of_not h]
    exact ciInf_le (Finite.bddBelow_range _) o

theorem one_le_massW_of_mem (hl0 : 0 < lam) {o : Fin n} {V : Finset (Fin n)} (ho : o ∈ V) :
    1 ≤ massW G lam o V := by
  have := Finset.single_le_sum (f := fun z => kWt G lam o z) (fun z _ => (kWt_pos G hl0 o z).le) ho
  simpa [massW, kWt_self] using this

theorem Pw_le_one_of_mem (hl0 : 0 < lam) (hn : 2 ≤ n) {m0 : ℝ} (hm0 : 0 < m0) {o : Fin n}
    {V : Finset (Fin n)} (ho : o ∈ V) : Pw G lam m0 o V ≤ 1 := by
  have h1 := one_lt_volW G hl0 hn o
  have h2 := one_le_massW_of_mem (G := G) hl0 ho
  have h3 := massW_add_defW G lam o V
  have h4 := defW_nonneg G hl0 o V
  unfold Pw
  rw [div_le_one (mul_pos (by linarith) (by linarith))]
  nlinarith

theorem one_lt_Pw_of_mass_lt (hl0 : 0 < lam) (hn : 2 ≤ n) {m0 : ℝ} (hm0 : 0 < m0) {o : Fin n}
    {V : Finset (Fin n)} (hM : massW G lam o V < 1) : 1 < Pw G lam m0 o V := by
  have h1 := one_lt_volW G hl0 hn o
  have h2 := massW_nonneg G hl0 o V
  have h3 := massW_add_defW G lam o V
  unfold Pw
  rw [one_lt_div (mul_pos (by linarith) (by linarith))]
  nlinarith

theorem Pw_lower (hl1 : 1 ≤ lam) (hn : 2 ≤ n) {m0 : ℝ} (hm0 : 0 < m0) (hdiam : G.ediam ≠ ⊤) {Ω : ℝ}
    (hΩ : ∀ o, volW G lam o ≤ Ω) {V : Finset (Fin n)} (hV : V ≠ Finset.univ) (o : Fin n) :
    lam⁻¹ ^ G.diam / Ω ^ 2 ≤ Pw G lam m0 o V := by
  have hl0 : 0 < lam := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z ∉ V := by
    by_contra h
    push Not at h
    exact hV (Finset.eq_univ_of_forall h)
  have ha := one_lt_volW G hl0 hn o
  have hao := hΩ o
  have hM0 := massW_nonneg G hl0 o V
  have hD0 := defW_nonneg G hl0 o V
  have hsum := massW_add_defW G lam o V
  have hL0 : 0 ≤ lam⁻¹ ^ G.diam := by positivity
  have hD : lam⁻¹ ^ G.diam ≤ defW G lam o V := by
    have h1 : kWt G lam o z ≤ defW G lam o V :=
      Finset.single_le_sum (f := fun z => kWt G lam o z) (fun z _ => (kWt_pos G hl0 o z).le)
        (Finset.mem_compl.2 hz)
    have h2 : lam⁻¹ ^ G.diam ≤ kWt G lam o z :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl1) (SimpleGraph.dist_le_diam hdiam)
    exact h2.trans h1
  have hΩp : 0 < Ω := by linarith
  have hΩ2 : 0 < Ω ^ 2 := by positivity
  unfold Pw
  rw [div_le_div_iff₀ hΩ2 (mul_pos (by linarith) (by linarith))]
  have hX : (volW G lam o - 1) * (m0 + massW G lam o V) ≤ (m0 + 1) * Ω ^ 2 := by
    have e1 : (volW G lam o - 1) * (m0 + massW G lam o V) ≤ (volW G lam o - 1) * (m0 + volW G lam o) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 : volW G lam o ^ 2 ≤ Ω ^ 2 := by nlinarith
    nlinarith [mul_nonneg hm0.le (mul_nonneg (by linarith : (0:ℝ) ≤ volW G lam o - 1) (by linarith : (0:ℝ) ≤ volW G lam o))]
  have hXn : 0 ≤ (volW G lam o - 1) * (m0 + massW G lam o V) := mul_nonneg (by linarith) (by linarith)
  calc lam⁻¹ ^ G.diam * ((volW G lam o - 1) * (m0 + massW G lam o V))
      ≤ defW G lam o V * ((volW G lam o - 1) * (m0 + massW G lam o V)) := mul_le_mul_of_nonneg_right hD hXn
    _ ≤ defW G lam o V * ((m0 + 1) * Ω ^ 2) := mul_le_mul_of_nonneg_left hX hD0
    _ = (m0 + 1) * defW G lam o V * Ω ^ 2 := by ring

/-- Lemma A, written for `P_o`. -/
theorem pw_conflict (hq : 2 ≤ q) (hG : G.Connected) (hl1 : 1 ≤ lam) (hl2 : lam < (q : ℝ) ^ 2) (hn : 2 ≤ n)
    (o i j : Fin n) (V : Finset (Fin n)) (hij : G.Adj i j) (hi : i ∈ V) (hj : j ∉ V) :
    coefP q * Pw G lam (m0U q lam) o (insert j V) + (1 - coefP q) * Pw G lam (m0U q lam) o (V.erase i) ≤
      Pw G lam (m0U q lam) o V -
        (aW G lam (m0U q lam) o * cU q lam / (m0U q lam + massW G lam o V) ^ 2) * kWt G lam o j := by
  have hl0 : 0 < lam := by linarith
  have hm0 := m0U_pos q lam hl2
  have hΩ := one_lt_volW G hl0 hn o
  have hΩ' : volW G lam o - 1 ≠ 0 := (by linarith : 0 < volW G lam o - 1).ne'
  have hpos : ∀ V', m0U q lam + massW G lam o V' ≠ 0 := fun V' =>
    (by have := massW_nonneg G hl0 o V'; linarith : 0 < m0U q lam + massW G lam o V').ne'
  have ha : 0 ≤ aW G lam (m0U q lam) o :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h := lemmaA n q G lam o i j V hq hG hl1 hl2 hij hi hj
  have hP : ∀ V', Pw G lam (m0U q lam) o V' =
      aW G lam (m0U q lam) o * (1 / (m0U q lam + massW G lam o V')) - (m0U q lam + 1) / (volW G lam o - 1) :=
    fun V' => by unfold Pw aW; exact P_eq G lam _ o V' hΩ' (hpos V')
  rw [hP, hP, hP]
  have h2 := mul_le_mul_of_nonneg_left h ha
  simp only [div_eq_mul_inv, one_mul] at h2 ⊢
  nlinarith [h2]

/-- One step of the annealed voter model from a non-absorbed set, for a centre `o` with `M_o(V) ≥ 1`. -/
theorem step_bound (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hs : IsSampling G w) (hl1 : 1 ≤ lam)
    (hl2 : lam < (q : ℝ) ^ 2) {κ : ℝ} (hκ : KappaBound G w q lam κ) (o : Fin n) (V : Finset (Fin n))
    (hV : ¬ Absorbed V) (hM : 1 ≤ massW G lam o V) :
    ∑ D, annVoter q w V D * Fw G lam (m0U q lam) D ≤ (1 - cU q lam * κ) * Pw G lam (m0U q lam) o V := by
  have hl0 : 0 < lam := by linarith
  have hm0 := m0U_pos q lam hl2
  have hΩ := one_lt_volW G hl0 hn o
  have hcp0 : 0 ≤ coefP q := Coins.coefP_nonneg q
  have hcp1 : 0 ≤ 1 - coefP q := Coins.one_sub_coefP_nonneg q
  have hM0 := massW_nonneg G hl0 o V
  have hMt : 0 < m0U q lam + massW G lam o V := by linarith
  have hc := cU_pos q lam hl2
  have ha : 0 ≤ aW G lam (m0U q lam) o :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  set K : ℝ := aW G lam (m0U q lam) o * cU q lam / (m0U q lam + massW G lam o V) ^ 2 with hK
  have hFP : ∀ V', Fw G lam (m0U q lam) V' ≤ Pw G lam (m0U q lam) o V' :=
    fun V' => Fw_le_Pw hl0 hn hm0 o V'
  have hedge : ∀ e : Edge n, w e * (if IsConflict V e then
        coefP q * Fw G lam (m0U q lam) (insert e.1.1 (insert e.1.2 V)) +
          (1 - coefP q) * Fw G lam (m0U q lam) ((V.erase e.1.1).erase e.1.2)
        else Fw G lam (m0U q lam) V) ≤
      w e * Pw G lam (m0U q lam) o V - K * (if IsConflict V e then w e * kWt G lam o (outer V e) else 0) := by
    intro e
    by_cases hc' : IsConflict V e
    · simp only [hc', ↓reduceIte]
      by_cases hw0 : w e = 0
      · simp [hw0]
      · have hadj := hs.2.2 e hw0
        have key : coefP q * Pw G lam (m0U q lam) o (insert e.1.1 (insert e.1.2 V)) +
            (1 - coefP q) * Pw G lam (m0U q lam) o ((V.erase e.1.1).erase e.1.2) ≤
            Pw G lam (m0U q lam) o V - K * kWt G lam o (outer V e) := by
          rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have e1 : insert e.1.1 (insert e.1.2 V) = insert e.1.2 V :=
              Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1)
            have e2 : (V.erase e.1.1).erase e.1.2 = V.erase e.1.1 :=
              Finset.erase_eq_of_notMem (by simp [h2])
            have e3 : outer V e = e.1.2 := by simp [outer, h1]
            rw [e1, e2, e3]
            exact pw_conflict hq hG hl1 hl2 hn o e.1.1 e.1.2 V hadj h1 h2
          · have e1 : insert e.1.1 (insert e.1.2 V) = insert e.1.1 V := by
              rw [Finset.insert_eq_of_mem h2]
            have e2 : (V.erase e.1.1).erase e.1.2 = V.erase e.1.2 := by
              rw [Finset.erase_eq_of_notMem h1]
            have e3 : outer V e = e.1.1 := by simp [outer, h1]
            rw [e1, e2, e3]
            exact pw_conflict hq hG hl1 hl2 hn o e.1.2 e.1.1 V hadj.symm h2 h1
        have h3 : coefP q * Fw G lam (m0U q lam) (insert e.1.1 (insert e.1.2 V)) +
            (1 - coefP q) * Fw G lam (m0U q lam) ((V.erase e.1.1).erase e.1.2) ≤
            coefP q * Pw G lam (m0U q lam) o (insert e.1.1 (insert e.1.2 V)) +
            (1 - coefP q) * Pw G lam (m0U q lam) o ((V.erase e.1.1).erase e.1.2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hFP _) hcp0) (mul_le_mul_of_nonneg_left (hFP _) hcp1)
        have h4 := mul_le_mul_of_nonneg_left (h3.trans key) (hs.1 e)
        nlinarith [h4]
    · simp only [hc', ↓reduceIte]
      have := mul_le_mul_of_nonneg_left (hFP V) (hs.1 e)
      linarith
  rw [annVoter_apply_sum]
  calc _ ≤ ∑ e, (w e * Pw G lam (m0U q lam) o V -
          K * (if IsConflict V e then w e * kWt G lam o (outer V e) else 0)) :=
        Finset.sum_le_sum fun e _ => hedge e
    _ = Pw G lam (m0U q lam) o V - K * boundaryW G w lam o V := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs.2.1, ← Finset.mul_sum, boundaryW, Finset.sum_filter]
        ring
    _ ≤ (1 - cU q lam * κ) * Pw G lam (m0U q lam) o V := by
        have hκ' := hκ o V hV hM
        have hΩ1 : 0 < volW G lam o - 1 := by linarith
        have hmΩ : 0 < m0U q lam + volW G lam o := by linarith
        have eq : K * boundaryW G w lam o V - cU q lam * κ * Pw G lam (m0U q lam) o V =
            cU q lam * (m0U q lam + 1) / ((m0U q lam + massW G lam o V) ^ 2 * (volW G lam o - 1)) *
              (boundaryW G w lam o V * (m0U q lam + volW G lam o) -
                κ * ((m0U q lam + massW G lam o V) * defW G lam o V)) := by
          rw [hK]; unfold aW Pw
          field_simp
        have hnn : 0 ≤ cU q lam * (m0U q lam + 1) / ((m0U q lam + massW G lam o V) ^ 2 * (volW G lam o - 1)) *
              (boundaryW G w lam o V * (m0U q lam + volW G lam o) -
                κ * ((m0U q lam + massW G lam o V) * defW G lam o V)) :=
          mul_nonneg (by positivity) (sub_nonneg.2 hκ')
        nlinarith [eq, hnn]

end TU

open TU

/-- Theorem U with the contraction rate `0 ≤ 1 − c κ` as an extra conclusion. -/
theorem theoremU_aux (n q : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (lam Ω κ : ℝ)
    (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hs : IsSampling G w) (hl1 : 1 ≤ lam)
    (hl2 : lam < (q : ℝ) ^ 2) (hΩ : ∀ o, volW G lam o ≤ Ω) (hκ : KappaBound G w q lam κ) :
    0 ≤ 1 - cU q lam * κ ∧
      ∀ (T : ℕ) (V : Finset (Fin n)), abarFrom q w T V ≤ Ω ^ 2 * lam ^ G.diam * (1 - cU q lam * κ) ^ T := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hl0 : 0 < lam := by linarith
  have hm0 := m0U_pos q lam hl2
  have hdiam : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hG
  have hΩ1 : 1 ≤ Ω := (one_le_volW G hl0 ⟨0, by omega⟩).trans (hΩ _)
  have hΩpos : 0 < Ω := by linarith
  have hnot : ∀ V : Finset (Fin n), ¬ Absorbed V → V ≠ ∅ ∧ V ≠ Finset.univ := fun V h =>
    ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩
  have hle1 : ∀ V, Fw G lam (m0U q lam) V ≤ 1 := by
    intro V
    by_cases hV : Absorbed V
    · rw [Fw_of_absorbed hV]; norm_num
    · obtain ⟨o', ho'⟩ := Finset.nonempty_iff_ne_empty.2 (hnot V hV).1
      exact (Fw_le_Pw hl0 hn hm0 o' V).trans (Pw_le_one_of_mem hl0 hn hm0 ho')
  set Fmin : ℝ := lam⁻¹ ^ G.diam / Ω ^ 2 with hFmin
  have hFminpos : 0 < Fmin := by positivity
  have hmin : ∀ V, ¬ Absorbed V → Fmin ≤ Fw G lam (m0U q lam) V := by
    intro V hV
    rw [Fw_of_not hV]
    exact le_ciInf fun o => Pw_lower hl1 hn hm0 hdiam hΩ (hnot V hV).2 o
  have hlyap : ∀ V, ¬ Absorbed V →
      ∑ D, annVoter q w V D * Fw G lam (m0U q lam) D ≤ (1 - cU q lam * κ) * Fw G lam (m0U q lam) V := by
    intro V hV
    obtain ⟨o, ho⟩ := exists_eq_ciInf_of_finite (f := fun o : Fin n => Pw G lam (m0U q lam) o V)
    have hFo : Fw G lam (m0U q lam) V = Pw G lam (m0U q lam) o V := by
      rw [Fw_of_not hV]; exact ho.symm
    have hM : 1 ≤ massW G lam o V := by
      by_contra h
      push Not at h
      have := one_lt_Pw_of_mass_lt (G := G) hl0 hn hm0 h
      have := hle1 V
      linarith
    rw [hFo]
    exact step_bound hq hn hG hs hl1 hl2 hκ o V hV hM
  have hFabs : ∀ V, Absorbed V → Fw G lam (m0U q lam) V = 0 := fun V h => Fw_of_absorbed h _ _
  have hr : 0 ≤ 1 - cU q lam * κ := by
    have hV0 : ¬ Absorbed ({⟨0, by omega⟩} : Finset (Fin n)) := by
      rintro (h | h)
      · simp at h
      · have := congrArg Finset.card h
        simp at this
        omega
    have h1 : 0 ≤ ∑ D, annVoter q w {⟨0, by omega⟩} D * Fw G lam (m0U q lam) D :=
      Finset.sum_nonneg fun D _ => mul_nonneg (annVoter_nonneg hs.1 _ _) (Fw_nonneg hl0 hn hm0 D)
    have h2 := hlyap _ hV0
    have h3 := hmin _ hV0
    by_contra hneg
    push Not at hneg
    nlinarith
  refine ⟨hr, fun T V => ?_⟩
  have hb := abarFrom_le_of_lyap hs.1 hs.2.1 (fun V => Fw_nonneg hl0 hn hm0 V) hFabs hlyap hFminpos hmin T V
  refine hb.trans ?_
  have hrT := pow_nonneg hr T
  have h1 : Fw G lam (m0U q lam) V / Fmin ≤ Ω ^ 2 * lam ^ G.diam := by
    calc Fw G lam (m0U q lam) V / Fmin ≤ 1 / Fmin :=
          div_le_div_of_nonneg_right (hle1 V) hFminpos.le
      _ = Ω ^ 2 * lam ^ G.diam := by
          rw [hFmin, one_div, inv_div, inv_pow, div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right h1 hrT

/-- Theorem U. -/
theorem theoremU : TheoremU := by
  intro n q G w lam Ω κ hq hn hG hs hl1 hl2 hΩ hκ T V
  exact (theoremU_aux n q G w lam Ω κ hq hn hG hs hl1 hl2 hΩ hκ).2 T V

/-- Lemma B(a). -/
theorem lemmaBa : LemmaBa := by
  intro n q G w chat hq hn hs hchat hcut o V hV hM
  have hq1 : (1 : ℝ) < (q : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hm0 := m0U_pos q 1 hq1
  have hk : ∀ z, kWt G 1 o z = 1 := fun z => by simp [kWt]
  have hVn : V.card ≤ n := by simpa using Finset.card_le_univ V
  have hmass : massW G 1 o V = V.card := by simp [massW, hk]
  have hdef : defW G 1 o V = (n : ℝ) - V.card := by
    simp only [defW, hk, Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hVn]
  have hvol : volW G 1 o = n := by simp [volW, hk]
  have hbd : boundaryW G w 1 o V = cutW w V := by
    simp [boundaryW, cutW, hk]
  rw [hmass] at hM ⊢
  rw [hdef, hvol, hbd]
  have hMc : (1 : ℝ) ≤ V.card := by exact_mod_cast hM
  have hMn : (V.card : ℝ) ≤ n := by exact_mod_cast hVn
  have hcutV := hcut V hV
  unfold kappaA
  set m0 := m0U q 1
  set M : ℝ := (V.card : ℝ)
  set B := cutW w V
  have hnM : 0 ≤ (n : ℝ) - M := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + m0)]
  have e1 := mul_le_mul_of_nonneg_right hcutV (by positivity : 0 ≤ ((n : ℝ) + m0) * (1 + m0))
  have e2 : 0 ≤ chat * ((n : ℝ) - M) * ((n : ℝ) + m0) * (m0 * (M - 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hchat hnM) (by linarith)) (mul_nonneg hm0.le (by linarith))
  nlinarith [e1, e2]

/-- `n · Ω² λ^d (1 − x)^T ≤ ε` once `T x ≥ d log λ + 2 log Ω + log(n/ε)`. -/
theorem tail_le {n : ℕ} (hn : 0 < (n : ℝ)) {Ω lam : ℝ} (hΩ : 0 < Ω) (hlam : 0 < lam) (d : ℕ) {x ε : ℝ}
    (_hx : 0 < x) (hx1 : x ≤ 1) (hε : 0 < ε) (T : ℕ)
    (hT : d * Real.log lam + 2 * Real.log Ω + Real.log (n / ε) ≤ x * T) :
    (n : ℝ) * (Ω ^ 2 * lam ^ d * (1 - x) ^ T) ≤ ε := by
  have h1 : (1 - x) ^ T ≤ Real.exp (-(x * T)) := by
    calc (1 - x) ^ T ≤ (Real.exp (-x)) ^ T :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) T
      _ = Real.exp (-(x * T)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (n : ℝ) * (Ω ^ 2 * lam ^ d * (1 - x) ^ T) ≤ n * (Ω ^ 2 * lam ^ d * Real.exp (-(x * T))) := by
    gcongr
  refine h2.trans ?_
  have hpos : 0 < (n : ℝ) * (Ω ^ 2 * lam ^ d * Real.exp (-(x * T))) := by positivity
  refine (Real.log_le_log_iff hpos hε).1 ?_
  rw [Real.log_mul hn.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
  have hdiv : Real.log (n / ε) = Real.log n - Real.log ε := Real.log_div hn.ne' hε.ne'
  rw [hdiv] at hT
  push_cast
  linarith

/-- Theorem U, explicit form, given Lemma B(b). -/
theorem theoremUTau_of (hB : LemmaBb) : TheoremUTau := by
  intro n q _ G _ w Δ lam wmin ε hq hn hG hs hΔ hl1 hΔl hl2 hwmin hwe hε hε1 T hT Q₁ Q₂ hQ α _ _ x
  have hl0 : 0 < lam := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set Ω := omegaDeg lam Δ with hΩdef
  have hΩ : ∀ o, volW G lam o ≤ Ω := fun o => omegaDegree n G Δ lam o hG hΔ hΔl hl1
  have hΩ1 : 1 ≤ Ω := (one_le_volW G hl0 ⟨0, by omega⟩).trans (hΩ _)
  have hΩpos : 0 < Ω := by linarith
  have hκB := hB n q G w lam Ω wmin hq hn hG hs hl1 hl2 hΩ hwmin.le hwe
  obtain ⟨hr, hbar⟩ := theoremU_aux n q G w lam Ω _ hq hn hG hs hl1 hl2 hΩ hκB
  have hm0 := m0U_pos q lam hl2
  have hc := cU_pos q lam hl2
  have hκpos : 0 < kappaB q lam wmin Ω := by
    unfold kappaB
    have : 0 < min 1 (lam / (m0U q lam + 1)) := lt_min one_pos (by positivity)
    positivity
  set x' := cU q lam * kappaB q lam wmin Ω with hx'
  have hx0 : 0 < x' := mul_pos hc hκpos
  have hx1 : x' ≤ 1 := by linarith
  have hT' : (G.diam : ℝ) * Real.log lam + 2 * Real.log Ω + Real.log (n / ε) ≤ x' * T := by
    have := (div_le_iff₀ hx0).1 hT
    linarith
  have hsum := annAdvantage_le_sum_abar hq hn w hs.1 hs.2.1 T Q₁ Q₂ hQ α x
  refine hsum.trans ?_
  calc ∑ y, abarFrom q w T {y} ≤ ∑ _y : Fin n, Ω ^ 2 * lam ^ G.diam * (1 - x') ^ T :=
        Finset.sum_le_sum fun y _ => hbar T _
    _ = (n : ℝ) * (Ω ^ 2 * lam ^ G.diam * (1 - x') ^ T) := by simp
    _ ≤ ε := tail_le hn0 hΩpos hl0 G.diam hx0 hx1 hε T hT'

/-- Theorem U at `λ = 1`. -/
theorem theoremUSparsestTau : TheoremUSparsestTau := by
  intro n q _ w chat ε hq hn hw0 hw1 hchat hcut hε hε1 T hT Q₁ Q₂ hQ α _ _ x
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq1 : (1 : ℝ) < (q : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hs : IsSampling (⊤ : SimpleGraph (Fin n)) w :=
    ⟨hw0, hw1, fun e _ => (SimpleGraph.top_adj _ _).2 e.2⟩
  have hκ := lemmaBa n q ⊤ w chat hq hn hs hchat.le hcut
  have hvol : ∀ o, volW (⊤ : SimpleGraph (Fin n)) 1 o ≤ (n : ℝ) := fun o => by
    simp [volW, kWt]
  obtain ⟨hr, hbar⟩ := theoremU_aux n q ⊤ w 1 n _ hq hn SimpleGraph.connected_top hs le_rfl hq1 hvol hκ
  have hm0 := m0U_pos q 1 hq1
  have hc := cU_pos q 1 hq1
  have hκpos : 0 < kappaA n q chat := by
    unfold kappaA; positivity
  set x' := cU q 1 * kappaA n q chat with hx'
  have hx0 : 0 < x' := mul_pos hc hκpos
  have hx1 : x' ≤ 1 := by linarith
  have hT' : ((0 : ℕ) : ℝ) * Real.log 1 + 2 * Real.log n + Real.log (n / ε) ≤ x' * T := by
    have := (div_le_iff₀ hx0).1 hT
    simp only [Nat.cast_zero, zero_mul, zero_add]
    linarith
  have hsum := annAdvantage_le_sum_abar hq hn w hw0 hw1 T Q₁ Q₂ hQ α x
  refine hsum.trans ?_
  calc ∑ y, abarFrom q w T {y} ≤ ∑ _y : Fin n, (n : ℝ) ^ 2 * (1 : ℝ) ^ (0 : ℕ) * (1 - x') ^ T :=
        Finset.sum_le_sum fun y _ => by simpa using hbar T {y}
    _ = (n : ℝ) * ((n : ℝ) ^ 2 * (1 : ℝ) ^ (0 : ℕ) * (1 - x') ^ T) := by simp
    _ ≤ ε := tail_le hn0 hn0 one_pos 0 hx0 hx1 hε T hT'

end StrongDesign

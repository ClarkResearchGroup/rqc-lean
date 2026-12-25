import Designs.TwoCopies.WeightFunction.WeightOneGate
import Designs.TwoCopies.Criteria.RandomEdgeLyapunov
import Designs.TwoCopies.Criteria.RandomEdgeReduction
import Designs.TwoCopies.WeightFunction.VolumeFromDegree

/-!
# The Lyapunov function for independently sampled edges

Note `Designs/TwoCopies/note/unified.md`, Section 3. The Lyapunov function is `F(V) = min_o P_o(V)` on non-absorbed sets
and `0` on absorbed ones, with `P_o(V) = (m₀ + 1) D_o(V) / ((Ω_o − 1)(m₀ + M_o(V)))`. Lemma A, summed over the sampled
edge,
shows `E F(V') ≤ (1 − c κ) F(V)`. Theorem U itself and its explicit forms are in `Misc/Designs/StrongDesign/RandomEdge/TheoremU.lean`.

## Main results

* `step_bound`: from a non-absorbed `V`, `E F(V') ≤ (1 − c κ) P_o(V)` for every centre `o` with `M_o(V) ≥ 1`; at the
  centre that attains the minimum this is `(1 − c κ) F(V)`.
* `theoremU_inactive`: after `T` gates, `5/3` times the expected number of inactive sites is at most
  `Ω² λ^{diam} (1 − c κ)^T`. This is the quantity in the influence criterion; used by
  `Designs/Strong/Additive/SecondMoments/RandomEdges/Volume.lean`.
* `theoremU_aux`: the same bound for `abarFrom`.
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

section Decay

variable {n q : ℕ} {G : SimpleGraph (Fin n)} {w : Edge n → ℝ} {lam Ω κ : ℝ}

theorem Fw_le_one (hn : 2 ≤ n) (hl1 : 1 ≤ lam) (hl2 : lam < (q : ℝ) ^ 2) (V : Finset (Fin n)) :
    Fw G lam (m0U q lam) V ≤ 1 := by
  have hl0 : 0 < lam := by linarith only [hl1]
  have hm0 := m0U_pos q lam hl2
  by_cases hV : Absorbed V
  · rw [Fw_of_absorbed hV]; exact zero_le_one
  · obtain ⟨o', ho'⟩ := Finset.nonempty_iff_ne_empty.2 fun h' => hV (Or.inl h')
    exact (Fw_le_Pw hl0 hn hm0 o' V).trans (Pw_le_one_of_mem hl0 hn hm0 ho')

/-- The number of inactive sites is at most `(3/5) Ω² λ^{diam} F`. -/
theorem inactive_le_Fw (hn : 2 ≤ n) (hG : G.Connected) (hl1 : 1 ≤ lam) (hl2 : lam < (q : ℝ) ^ 2)
    (hΩ : ∀ o, volW G lam o ≤ Ω) (V : Finset (Fin n)) :
    5 / 3 * inactive V ≤ Ω ^ 2 * lam ^ G.diam * Fw G lam (m0U q lam) V := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_cases hV : Absorbed V
  · simp [inactive_of_absorbed hV, Fw_of_absorbed hV]
  · obtain ⟨o, ho⟩ := exists_eq_ciInf_of_finite (f := fun o : Fin n => Pw G lam (m0U q lam) o V)
    rw [Fw_of_not hV, ← ho, inactive_eq_card_compl hV]
    exact card_compl_le_potential hn hG hl1 (two_le_m0U q lam hl1 hl2) o (hΩ o) V

/-- One sampled gate multiplies `E F` by at most `1 − c κ`. -/
theorem Fw_step (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hs : IsSampling G w) (hl1 : 1 ≤ lam)
    (hl2 : lam < (q : ℝ) ^ 2) (hκ : KappaBound G w q lam κ) (V : Finset (Fin n)) (hV : ¬ Absorbed V) :
    ∑ D, annVoter q w V D * Fw G lam (m0U q lam) D ≤ (1 - cU q lam * κ) * Fw G lam (m0U q lam) V := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hl0 : 0 < lam := by linarith only [hl1]
  have hm0 := m0U_pos q lam hl2
  obtain ⟨o, ho⟩ := exists_eq_ciInf_of_finite (f := fun o : Fin n => Pw G lam (m0U q lam) o V)
  have hFo : Fw G lam (m0U q lam) V = Pw G lam (m0U q lam) o V := by
    rw [Fw_of_not hV]; exact ho.symm
  have hM : 1 ≤ massW G lam o V := by
    by_contra h
    push Not at h
    have h1 := one_lt_Pw_of_mass_lt (G := G) hl0 hn hm0 h
    have h2 := Fw_le_one (q := q) (G := G) hn hl1 hl2 V
    linarith only [h1, h2, hFo]
  rw [hFo]
  exact step_bound hq hn hG hs hl1 hl2 hκ o V hV hM

theorem Fw_rate_nonneg (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hs : IsSampling G w) (hl1 : 1 ≤ lam)
    (hl2 : lam < (q : ℝ) ^ 2) (hκ : KappaBound G w q lam κ) : 0 ≤ 1 - cU q lam * κ := by
  have hl0 : 0 < lam := by linarith only [hl1]
  have hm0 := m0U_pos q lam hl2
  have hV := singleton_not_absorbed hn ⟨0, by omega⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun o => volW G lam o) hne
  have hF := inactive_le_Fw (q := q) hn hG hl1 hl2 (fun o' => ho o' (Finset.mem_univ _)) {⟨0, by omega⟩}
  have hpos : 0 < Fw G lam (m0U q lam) {⟨0, by omega⟩} := by
    refine pos_of_mul_pos_right (a := volW G lam o ^ 2 * lam ^ G.diam) ?_ (by positivity)
    linarith only [hF, one_le_inactive hV]
  have h1 : 0 ≤ ∑ D, annVoter q w {⟨0, by omega⟩} D * Fw G lam (m0U q lam) D :=
    Finset.sum_nonneg fun D _ => mul_nonneg (annVoter_nonneg hs.1 _ _) (Fw_nonneg hl0 hn hm0 D)
  exact nonneg_of_mul_nonneg_left (h1.trans (Fw_step hq hn hG hs hl1 hl2 hκ _ hV)) hpos

/-- `E F ≤ (1 − c κ)^T` after `T` gates. -/
theorem Fw_decay (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hs : IsSampling G w) (hl1 : 1 ≤ lam)
    (hl2 : lam < (q : ℝ) ^ 2) (hκ : KappaBound G w q lam κ) (T : ℕ) (V : Finset (Fin n)) :
    ∑ D, (annVoter q w ^ T) V D * Fw G lam (m0U q lam) D ≤ (1 - cU q lam * κ) ^ T := by
  have hr := Fw_rate_nonneg hq hn hG hs hl1 hl2 hκ
  refine (annVoter_pow_lyap hr hs.1 hs.2.1 (fun V h => Fw_of_absorbed h _ _) (Fw_step hq hn hG hs hl1 hl2 hκ)
    T V).trans ?_
  exact mul_le_of_le_one_right (pow_nonneg hr T) (Fw_le_one hn hl1 hl2 V)

/-- Theorem U for the expected number of inactive sites. -/
theorem theoremU_inactive (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hs : IsSampling G w) (hl1 : 1 ≤ lam)
    (hl2 : lam < (q : ℝ) ^ 2) (hΩ : ∀ o, volW G lam o ≤ Ω) (hκ : KappaBound G w q lam κ) (T : ℕ)
    (V : Finset (Fin n)) :
    5 / 3 * ∑ D, (annVoter q w ^ T) V D * inactive D ≤ Ω ^ 2 * lam ^ G.diam * (1 - cU q lam * κ) ^ T := by
  have hl0 : 0 < lam := by linarith only [hl1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Fw_decay hq hn hG hs hl1 hl2 hκ T V) (by positivity))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun D _ => ?_
  have h := mul_le_mul_of_nonneg_left (inactive_le_Fw (q := q) hn hG hl1 hl2 hΩ D)
    (annVoter_pow_nonneg (q := q) hs.1 T V D)
  linarith only [h]

end Decay

theorem theoremU_aux (n q : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) (lam Ω κ : ℝ)
    (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hs : IsSampling G w) (hl1 : 1 ≤ lam)
    (hl2 : lam < (q : ℝ) ^ 2) (hΩ : ∀ o, volW G lam o ≤ Ω) (hκ : KappaBound G w q lam κ) :
    0 ≤ 1 - cU q lam * κ ∧
      ∀ (T : ℕ) (V : Finset (Fin n)), abarFrom q w T V ≤ Ω ^ 2 * lam ^ G.diam * (1 - cU q lam * κ) ^ T := by
  refine ⟨Fw_rate_nonneg hq hn hG hs hl1 hl2 hκ, fun T V => ?_⟩
  refine le_trans ?_ (theoremU_inactive hq hn hG hs hl1 hl2 hΩ hκ T V)
  have hP := fun D => annVoter_pow_nonneg (q := q) hs.1 T V D
  have h1 : abarFrom q w T V ≤ ∑ D, (annVoter q w ^ T) V D * inactive D := by
    refine (Finset.sum_le_sum fun D hD => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun D _ _ =>
        mul_nonneg (hP D) (inactive_nonneg D))
    exact le_mul_of_one_le_right (hP D) (one_le_inactive (Finset.mem_filter.1 hD).2)
  have h0 : 0 ≤ ∑ D, (annVoter q w ^ T) V D * inactive D :=
    Finset.sum_nonneg fun D _ => mul_nonneg (hP D) (inactive_nonneg D)
  linarith only [h0, h1]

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

end StrongDesign

import StrongDesign.TheoremW
import StrongDesign.TheoremVStatement

/-!
# Theorem V: the decrease of the Lyapunov function along one block

Note: `StrongDesign/note/theorem_v.md`, Section 4c, steps (1)–(4).

A gate is admissible if it is an edge of `G` or `λ = 1` (at `λ = 1` every weight is `1`, so Lemma A holds for every
gate, through the complete graph). For a centre `o`, `ψ_o(V) = 1/(m₀ + M_o(V))`.

## Main results

* `psi_step_exact`: Lemma A at one admissible conflict, with the exact denominator `(m₀ + M_o(V))²`.
* `ex_psi_budget`: for admissible gates, every budget `b ≥ 0` and every `X ≥ m₀ + M_o(V) + b`,
  `E ψ_o(end) ≤ ψ_o(V) − c min(minOuterWt(B, V), b)/X²` (steps (2)–(3), by induction over the gate list).
* `ex_Pc_block`: `E P_o(end) ≤ P_o(V) − a_o (c/4) min(wallWt(B, V), m₀ + M_o(V))/(m₀ + M_o(V))²`.
* `ex_FW_le_adm`: admissible gates do not increase `E F`.
* `ex_FW_block`, `ex_FW_block_avg`: one block (fixed, or random with weights `p`) multiplies `E F` by `1 − ρ`
  (step (4)).
* `rho_le_one`, `rho_le_one_avg`: the hypotheses of Theorem V force `ρ ≤ 1`.
-/

open Finset

noncomputable section

namespace StrongDesign.VProof

open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof

variable {n : ℕ}

/-- At `λ = 1` the weights do not depend on the graph. -/
theorem kWt_one (G : SimpleGraph (Fin n)) (o z : Fin n) : kWt G 1 o z = 1 := by
  simp [kWt]

theorem massW_one (G G' : SimpleGraph (Fin n)) (o : Fin n) (V : Finset (Fin n)) :
    massW G 1 o V = massW G' 1 o V := by
  simp [massW, kWt_one]

/-- Lemma A at an admissible conflict, exact denominator. -/
theorem psi_step_exact {q : ℕ} {G : SimpleGraph (Fin n)} {lam : ℝ} (hq : 2 ≤ q) (hG : G.Connected)
    (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (o : Fin n) {V : Finset (Fin n)} {e : Edge n}
    (hadj : G.Adj e.1.1 e.1.2 ∨ lam = 1) (hc : IsConflict V e) :
    coefP q * psiW q G lam o (step V e true) + (1 - coefP q) * psiW q G lam o (step V e false) ≤
      psiW q G lam o V - cU q lam * kWt G lam o (outerPt V e) / (m0U q lam + massW G lam o V) ^ 2 := by
  obtain ⟨i, j, hij, hi, hj, ht, hf, ho⟩ : ∃ i j : Fin n, (G.Adj i j ∨ lam = 1) ∧ i ∈ V ∧ j ∉ V ∧
      step V e true = insert j V ∧ step V e false = V.erase i ∧ outerPt V e = j := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨e.1.1, e.1.2, hadj, h1, h2, ?_, ?_, ?_⟩
      · rw [step_true (Or.inl ⟨h1, h2⟩), Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1)]
      · rw [step_false (Or.inl ⟨h1, h2⟩)]
        exact Finset.erase_eq_of_notMem (fun h => h2 (Finset.mem_of_mem_erase h))
      · simp [outerPt, h1]
    · refine ⟨e.1.2, e.1.1, hadj.imp (fun h => h.symm) id, h2, h1, ?_, ?_, ?_⟩
      · rw [step_true (Or.inr ⟨h1, h2⟩), Finset.insert_eq_of_mem h2]
      · rw [step_false (Or.inr ⟨h1, h2⟩), Finset.erase_eq_of_notMem h1]
      · simp [outerPt, h1]
  rw [ht, hf, ho]
  unfold psiW
  rw [mul_one_div, mul_one_div]
  rcases hij with hij | rfl
  · exact lemmaA n q G lam o i j V hq hG hl hlq hij hi hj
  · have hij' : (⊤ : SimpleGraph (Fin n)).Adj i j := by
      simp only [SimpleGraph.top_adj]; rintro rfl; exact hj hi
    have hne : Nonempty (Fin n) := ⟨i⟩
    have h := lemmaA n q ⊤ 1 o i j V hq SimpleGraph.connected_top le_rfl hlq hij' hi hj
    rw [massW_one ⊤ G, massW_one ⊤ G, massW_one ⊤ G, kWt_one] at h
    rw [kWt_one G o j]
    exact h

/-- At a conflict the mass grows by at most the outer weight. -/
theorem massW_step_le {G : SimpleGraph (Fin n)} {lam : ℝ} (hl : 0 < lam) (o : Fin n) {V : Finset (Fin n)}
    {e : Edge n} (hc : IsConflict V e) (β : Bool) :
    massW G lam o (step V e β) ≤ massW G lam o V + kWt G lam o (outerPt V e) := by
  have hk := (kWt_pos G hl o (outerPt V e)).le
  cases β
  · rw [step_false hc]
    have : massW G lam o ((V.erase e.1.1).erase e.1.2) ≤ massW G lam o V :=
      Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun z _ _ => (kWt_pos G hl o z).le
    linarith
  · rw [step_true hc]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ho : outerPt V e = e.1.2 := by simp [outerPt, h1]
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1), massW_insert G lam o _ h2, ho]
    · have ho : outerPt V e = e.1.1 := by simp [outerPt, h1]
      rw [Finset.insert_eq_of_mem h2, massW_insert G lam o _ h1, ho]

theorem minOuterWt_nonneg {G : SimpleGraph (Fin n)} {lam : ℝ} (hl0 : 0 < lam) (o : Fin n) :
    ∀ (B : List (Edge n)) (V : Finset (Fin n)), 0 ≤ minOuterWt G lam o B V
  | [], _ => le_rfl
  | e :: B, V => by
    unfold minOuterWt
    split_ifs
    · exact add_nonneg (kWt_pos G hl0 o _).le (le_min (minOuterWt_nonneg hl0 o B _)
        (minOuterWt_nonneg hl0 o B _))
    · exact minOuterWt_nonneg hl0 o B V

/-- Steps (2)–(3): with a budget `b`, `E ψ(end) ≤ ψ(V) − c min(minOuterWt(B, V), b)/X²`. -/
theorem ex_psi_budget {q : ℕ} {G : SimpleGraph (Fin n)} {lam : ℝ} (hq : 2 ≤ q) (hG : G.Connected)
    (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (o : Fin n) :
    ∀ (B : List (Edge n)), (∀ e ∈ B, G.Adj e.1.1 e.1.2 ∨ lam = 1) → ∀ (V : Finset (Fin n)) (b X : ℝ),
      0 ≤ b → m0U q lam + massW G lam o V + b ≤ X →
      ex q B V (psiW q G lam o) ≤ psiW q G lam o V - cU q lam * min (minOuterWt G lam o B V) b / X ^ 2
  | [], _, V, b, X, hb, _ => by simp [minOuterWt, min_eq_left hb]
  | e :: B, hB, V, b, X, hb, hX => by
    have hl0 : 0 < lam := by linarith
    have hB' : ∀ f ∈ B, G.Adj f.1.1 f.1.2 ∨ lam = 1 := fun f hf => hB f (List.mem_cons_of_mem _ hf)
    have hp := coefP_nonneg q
    have hp1 := one_sub_coefP_nonneg q
    have hc0 := (cU_pos q lam hlq).le
    have hm0 := m0U_pos q lam hlq
    have hM := massW_nonneg G hl0 o V
    have hXpos : 0 < X := by linarith
    rw [ex_cons]
    by_cases hc : IsConflict V e
    · set κ := kWt G lam o (outerPt V e) with hκ
      have hk0 : 0 ≤ κ := (kWt_pos G hl0 o _).le
      have hs := psi_step_exact hq hG hl hlq o (hB e (List.mem_cons_self ..)) hc
      have hmow : minOuterWt G lam o (e :: B) V = κ + min (minOuterWt G lam o B (step V e true))
          (minOuterWt G lam o B (step V e false)) := by
        simp only [minOuterWt, hc, ↓reduceIte, step_true hc, step_false hc]; rfl
      rw [hmow]
      set m1 := minOuterWt G lam o B (step V e true)
      set m2 := minOuterWt G lam o B (step V e false)
      have hsq : (m0U q lam + massW G lam o V) ^ 2 ≤ X ^ 2 := by
        apply pow_le_pow_left₀ (by linarith); linarith
      have hsqpos : 0 < (m0U q lam + massW G lam o V) ^ 2 := by positivity
      -- the first step alone
      have hfirst : cU q lam * κ / X ^ 2 ≤ cU q lam * κ / (m0U q lam + massW G lam o V) ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hc0 hk0) hsqpos hsq
      -- `ψ` does not increase along the rest
      have hsuper : ∀ V', ex q B V' (psiW q G lam o) ≤ psiW q G lam o V' := fun V' => by
        have h := ex_psi_budget hq hG hl hlq o B hB' V' 0 (m0U q lam + massW G lam o V' + 1) le_rfl
          (by linarith)
        rw [min_eq_right (minOuterWt_nonneg hl0 o B V')] at h
        simpa using h
      by_cases hbk : κ ≤ b
      · have hX1 : ∀ β, m0U q lam + massW G lam o (step V e β) + (b - κ) ≤ X := fun β => by
          have := massW_step_le (G := G) hl0 o hc β; linarith
        have ih1 := ex_psi_budget hq hG hl hlq o B hB' (step V e true) (b - κ) X (by linarith) (hX1 true)
        have ih2 := ex_psi_budget hq hG hl hlq o B hB' (step V e false) (b - κ) X (by linarith)
          (hX1 false)
        have hmin1 : min (min m1 m2) (b - κ) ≤ min m1 (b - κ) := min_le_min_right _ (min_le_left _ _)
        have hmin2 : min (min m1 m2) (b - κ) ≤ min m2 (b - κ) := min_le_min_right _ (min_le_right _ _)
        have hsplit : min (κ + min m1 m2) b = κ + min (min m1 m2) (b - κ) := by
          rw [← min_add_add_left κ (min m1 m2) (b - κ), add_sub_cancel]
        rw [hsplit]
        have hX2 : 0 < X ^ 2 := by positivity
        have e1 : cU q lam * min (min m1 m2) (b - κ) / X ^ 2 ≤ cU q lam * min m1 (b - κ) / X ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin1 hc0) hX2.le
        have e2 : cU q lam * min (min m1 m2) (b - κ) / X ^ 2 ≤ cU q lam * min m2 (b - κ) / X ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin2 hc0) hX2.le
        have hsum : cU q lam * (κ + min (min m1 m2) (b - κ)) / X ^ 2 =
            cU q lam * κ / X ^ 2 + cU q lam * min (min m1 m2) (b - κ) / X ^ 2 := by ring
        rw [hsum]
        have f1 := mul_le_mul_of_nonneg_left ih1 hp
        have f2 := mul_le_mul_of_nonneg_left ih2 hp1
        have f3 := mul_le_mul_of_nonneg_left e1 hp
        have f4 := mul_le_mul_of_nonneg_left e2 hp1
        nlinarith
      · push Not at hbk
        have hmb : min (κ + min m1 m2) b ≤ b := min_le_right _ _
        have hbk' : cU q lam * min (κ + min m1 m2) b / X ^ 2 ≤ cU q lam * κ / X ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmb.trans hbk.le) hc0) (by positivity)
        have f1 := mul_le_mul_of_nonneg_left (hsuper (step V e true)) hp
        have f2 := mul_le_mul_of_nonneg_left (hsuper (step V e false)) hp1
        linarith
    · have hmow : minOuterWt G lam o (e :: B) V = minOuterWt G lam o B V := by
        simp only [minOuterWt, hc, ↓reduceIte]
      rw [hmow, step_of_not_conflict hc, step_of_not_conflict hc]
      have ih := ex_psi_budget hq hG hl hlq o B hB' V b X hb hX
      linarith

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

/-- Step (3) for `P_o`: `E P_o(end) ≤ P_o(V) − a_o (c/4)/(m₀ + M)² · min(wallWt(B, V), m₀ + M)`. -/
theorem ex_Pc_block (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2)
    (o : Fin n) {B : List (Edge n)} (hB : ∀ e ∈ B, G.Adj e.1.1 e.1.2 ∨ lam = 1) (V : Finset (Fin n)) :
    ex q B V (Pc q G lam o) ≤ Pc q G lam o V - aW q G lam o * (cU q lam / 4) /
      (m0U q lam + massW G lam o V) ^ 2 * min (wallWt G lam o B V) (m0U q lam + massW G lam o V) := by
  have hl0 : 0 < lam := by linarith
  have h1 := one_lt_volW G hl0 hn o
  have h2 := m0U_pos q lam hlq
  have hc0 := (cU_pos q lam hlq).le
  have hM := massW_nonneg G hl0 o V
  have ha : 0 ≤ aW q G lam o := by unfold aW; exact div_nonneg (by positivity) (by linarith)
  set Y := m0U q lam + massW G lam o V with hYdef
  have hY : 0 < Y := by linarith
  have hb := ex_psi_budget hq hG hl hlq o B hB V Y (2 * Y) hY.le (by linarith)
  have hg : min (wallWt G lam o B V) Y ≤ min (minOuterWt G lam o B V) Y :=
    min_le_min_right _ (min_le_left _ _)
  have key : cU q lam / 4 / Y ^ 2 * min (wallWt G lam o B V) Y ≤
      cU q lam * min (minOuterWt G lam o B V) Y / (2 * Y) ^ 2 := by
    rw [show cU q lam * min (minOuterWt G lam o B V) Y / (2 * Y) ^ 2 =
      cU q lam / 4 / Y ^ 2 * min (minOuterWt G lam o B V) Y by field_simp; ring]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  rw [ex_congr q B V (Pc_eq hn hl hlq o), ex_add, ex_smul, ex_const, Pc_eq hn hl hlq o V]
  have e1 := mul_le_mul_of_nonneg_left hb ha
  have e2 := mul_le_mul_of_nonneg_left key ha
  have e3 : aW q G lam o * (cU q lam / 4) / Y ^ 2 * min (wallWt G lam o B V) Y =
      aW q G lam o * (cU q lam / 4 / Y ^ 2 * min (wallWt G lam o B V) Y) := by ring
  rw [e3]
  linarith

/-- `D_o(V) > 0` when `V` is not the whole register. -/
theorem defW_pos (hl : 1 ≤ lam) (o : Fin n) {V : Finset (Fin n)} {z : Fin n} (hz : z ∉ V) :
    0 < defW G lam o V :=
  (kWt_pos G (by linarith) o z).trans_le
    (Finset.single_le_sum (f := fun z => kWt G lam o z) (fun z _ => (kWt_pos G (by linarith) o z).le)
      (Finset.mem_compl.2 hz))

/-- Step (4), arithmetic: `P_o − a_o (c/4)/(m₀ + M)² g ≤ (1 − ρ) P_o` when `ρ ≤ ratioV(o, V, g)`. -/
theorem Pc_sub_le (hn : 2 ≤ n) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (o : Fin n) {V : Finset (Fin n)}
    {z : Fin n} (hz : z ∉ V) {g ρ : ℝ} (hρ : ρ ≤ ratioV q G lam o V g) :
    Pc q G lam o V - aW q G lam o * (cU q lam / 4) / (m0U q lam + massW G lam o V) ^ 2 * g ≤
      (1 - ρ) * Pc q G lam o V := by
  have hl0 : 0 < lam := by linarith
  have h1 := one_lt_volW G hl0 hn o
  have h2 := m0U_pos q lam hlq
  have hM := massW_nonneg G hl0 o V
  have hD := defW_pos (G := G) hl o hz
  have hP := Pc_nonneg (q := q) (G := G) hn hl hlq o V
  have hid : aW q G lam o * (cU q lam / 4) / (m0U q lam + massW G lam o V) ^ 2 * g =
      ratioV q G lam o V g * Pc q G lam o V := by
    unfold aW ratioV Pc
    have : volW G lam o - 1 ≠ 0 := by linarith
    have : m0U q lam + massW G lam o V ≠ 0 := by linarith
    have : defW G lam o V ≠ 0 := hD.ne'
    field_simp
  rw [hid]
  nlinarith [mul_le_mul_of_nonneg_right hρ hP]

/-- `P_o(V) > 0` when `V` is not the whole register. -/
theorem Pc_pos (hn : 2 ≤ n) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (o : Fin n) {V : Finset (Fin n)}
    {z : Fin n} (hz : z ∉ V) : 0 < Pc q G lam o V := by
  have hl0 : 0 < lam := by linarith
  have h1 := one_lt_volW G hl0 hn o
  have h2 := m0U_pos q lam hlq
  have hM := massW_nonneg G hl0 o V
  have hD := defW_pos (G := G) hl o hz
  unfold Pc
  apply div_pos (by positivity)
  exact mul_pos (by linarith) (by linarith)

/-- Averaged block, at the level of `P_o`. -/
theorem sum_ex_Pc_block {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (Bs : ι → List (Edge n)) (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam)
    (hlq : lam < (q : ℝ) ^ 2) (hB : ∀ i, ∀ e ∈ Bs i, G.Adj e.1.1 e.1.2 ∨ lam = 1) (o : Fin n)
    {V : Finset (Fin n)} {z : Fin n} (hz : z ∉ V) {ρ : ℝ}
    (hρ : ρ ≤ ratioV q G lam o V
      (∑ i, p i * min (wallWt G lam o (Bs i) V) (m0U q lam + massW G lam o V))) :
    ∑ i, p i * ex q (Bs i) V (Pc q G lam o) ≤ (1 - ρ) * Pc q G lam o V := by
  set K := aW q G lam o * (cU q lam / 4) / (m0U q lam + massW G lam o V) ^ 2
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (ex_Pc_block hq hn hG hl hlq o (hB i) V) (hp i)
  have hs : ∑ i, p i * (Pc q G lam o V - K * min (wallWt G lam o (Bs i) V) (m0U q lam + massW G lam o V)) =
      Pc q G lam o V - K * ∑ i, p i * min (wallWt G lam o (Bs i) V) (m0U q lam + massW G lam o V) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs] at h
  exact h.trans (Pc_sub_le hn hl hlq o hz hρ)

/-- One fixed block, at the level of `P_o`. -/
theorem ex_Pc_block_rho (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam)
    (hlq : lam < (q : ℝ) ^ 2) {B : List (Edge n)} (hB : ∀ e ∈ B, G.Adj e.1.1 e.1.2 ∨ lam = 1) (o : Fin n)
    {V : Finset (Fin n)} {z : Fin n} (hz : z ∉ V) {ρ : ℝ}
    (hρ : ρ ≤ ratioV q G lam o V (min (wallWt G lam o B V) (m0U q lam + massW G lam o V))) :
    ex q B V (Pc q G lam o) ≤ (1 - ρ) * Pc q G lam o V :=
  (ex_Pc_block hq hn hG hl hlq o hB V).trans (Pc_sub_le hn hl hlq o hz hρ)

/-- A site outside a non-absorbed set. -/
theorem exists_not_mem {V : Finset (Fin n)} (hV : ¬ Absorbed V) : ∃ z, z ∉ V := by
  by_contra h
  push Not at h
  exact hV (Or.inr (Finset.eq_univ_iff_forall.2 h))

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

/-- One random block multiplies `E F` by `1 − ρ`. -/
theorem sum_ex_FW_block {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (Bs : ι → List (Edge n)) (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam)
    (hlq : lam < (q : ℝ) ^ 2) (hB : ∀ i, ∀ e ∈ Bs i, G.Adj e.1.1 e.1.2 ∨ lam = 1) {ρ : ℝ}
    (hρ : ∀ (o : Fin n) (A : Finset (Fin n)), ¬ Absorbed A → 1 ≤ massW G lam o A →
      ρ ≤ ratioV q G lam o A (∑ i, p i * min (wallWt G lam o (Bs i) A) (m0U q lam + massW G lam o A)))
    (V : Finset (Fin n)) : ∑ i, p i * ex q (Bs i) V (FW q G lam) ≤ (1 - ρ) * FW q G lam V := by
  by_cases hV : Absorbed V
  · simp [ex_of_absorbed q _ hV, FW_of_absorbed hV]
  · obtain ⟨o, hF, hM⟩ := exists_min (G := G) hn hl hlq hV
    obtain ⟨z, hz⟩ := exists_not_mem hV
    rw [hF]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (ex_mono q (Bs i) V fun D => FW_le_Pc hn hl hlq o D) (hp i)).trans ?_
    exact sum_ex_Pc_block p hp hp1 Bs hq hn hG hl hlq hB o hz (hρ o V hV hM)

/-- The singleton `{o}`: not absorbed, mass `1`, a site outside. -/
theorem singleton_facts (hn : 2 ≤ n) (o : Fin n) :
    ¬ Absorbed ({o} : Finset (Fin n)) ∧ 1 ≤ massW G lam o {o} ∧ ∃ z, z ∉ ({o} : Finset (Fin n)) := by
  obtain ⟨z, hz⟩ : ∃ z : Fin n, z ≠ o := by
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset (Fin n)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a _ b _ => (hcon a).trans (hcon b).symm
    simp at this
    omega
  refine ⟨?_, by simp [massW, kWt_self], z, by simpa using hz⟩
  rintro (h | h)
  · simp at h
  · have : z ∈ ({o} : Finset (Fin n)) := by rw [h]; exact Finset.mem_univ z
    exact hz (by simpa using this)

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

/-- The hypotheses of the averaged Theorem V force `ρ ≤ 1`. -/
theorem rho_le_one_avg {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (Bs : ι → List (Edge n)) (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected) (hl : 1 ≤ lam)
    (hlq : lam < (q : ℝ) ^ 2) (hB : ∀ i, ∀ e ∈ Bs i, G.Adj e.1.1 e.1.2 ∨ lam = 1) {ρ : ℝ}
    (hρ : ∀ (o : Fin n) (A : Finset (Fin n)), ¬ Absorbed A → 1 ≤ massW G lam o A →
      ρ ≤ ratioV q G lam o A (∑ i, p i * min (wallWt G lam o (Bs i) A) (m0U q lam + massW G lam o A))) :
    ρ ≤ 1 := by
  set o : Fin n := ⟨0, by omega⟩
  obtain ⟨hA, hM, z, hz⟩ := singleton_facts (G := G) (lam := lam) hn o
  have h := sum_ex_Pc_block p hp hp1 Bs hq hn hG hl hlq hB o hz (hρ o {o} hA hM)
  have h0 : 0 ≤ ∑ i, p i * ex q (Bs i) {o} (Pc q G lam o) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp i) (ex_nonneg q _ {o} fun D => Pc_nonneg (q := q) (G := G) hn hl hlq o D)
  have hP := Pc_pos (q := q) (G := G) hn hl hlq o hz
  by_contra hc
  push Not at hc
  nlinarith

end

end StrongDesign.VProof

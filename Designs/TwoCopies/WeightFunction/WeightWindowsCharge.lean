import Designs.TwoCopies.WeightFunction.WeightOneGate
import Designs.Graphs.BfsMatch
import Designs.TwoCopies.VoterReduction.Coins

/-!
# Theorem W: accumulated gain of a block and the charging lemma

Note: `Designs/TwoCopies/note/unified.md`, Section 4 (proof of Theorem W).

For a centre `o`, `ψ_o(V) = 1/(m₀ + M_o(V))`. Along a gate list `B`, `gainEx` is the expected sum, over the
conflicts met, of the weight `k_o` of the outer endpoint (the endpoint not in the current set).

## Main results

* `ex_psi_le`: for gates on edges of `G`, `E ψ_o(end) ≤ ψ_o(V) − c/(m₀ + Ω_o)² · gainEx` (Lemma A, summed).
* `gainEx_ge_charge`: if `T` is a vertex-disjoint set of edges of `G` that are conflicts at `V` and each occurs in
  `B`, then `gainEx ≥ (1/(2λ)) ∑_{e ∈ T} min(k_o(e₁), k_o(e₂))` (charging).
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

/-- Expected accumulated gain: the sum over the conflicts met of `k_o(outer endpoint)`. -/
def gainEx (q : ℕ) (G : SimpleGraph (Fin n)) (lam : ℝ) (o : Fin n) :
    List (Edge n) → Finset (Fin n) → ℝ
  | [], _ => 0
  | e :: B, V => (if IsConflict V e then kWt G lam o (outerPt V e) else 0) +
      coefP q * gainEx q G lam o B (step V e true) + (1 - coefP q) * gainEx q G lam o B (step V e false)

theorem gainEx_nonneg (q : ℕ) (G : SimpleGraph (Fin n)) {lam : ℝ} (hl : 0 < lam) (o : Fin n) :
    ∀ (B : List (Edge n)) (V : Finset (Fin n)), 0 ≤ gainEx q G lam o B V
  | [], _ => le_rfl
  | e :: B, V => by
    have h1 := gainEx_nonneg q G hl o B (step V e true)
    have h2 := gainEx_nonneg q G hl o B (step V e false)
    have h3 : 0 ≤ (if IsConflict V e then kWt G lam o (outerPt V e) else 0) := by
      split_ifs
      · exact (kWt_pos G hl o _).le
      · exact le_rfl
    simp only [gainEx]
    have := coefP_nonneg q
    have := one_sub_coefP_nonneg q
    positivity

/-! ## One conflict -/

/-- Lemma A at a conflict gate, with the denominator `(m₀ + M)²` replaced by `(m₀ + Ω_o)²`. -/
theorem psi_step_le {q : ℕ} {G : SimpleGraph (Fin n)} {lam : ℝ} (hq : 2 ≤ q) (hG : G.Connected)
    (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (o : Fin n) {V : Finset (Fin n)} {e : Edge n}
    (hadj : G.Adj e.1.1 e.1.2) (hc : IsConflict V e) :
    coefP q * psiW q G lam o (step V e true) + (1 - coefP q) * psiW q G lam o (step V e false) ≤
      psiW q G lam o V - cU q lam / (m0U q lam + volW G lam o) ^ 2 * kWt G lam o (outerPt V e) := by
  have hl0 : 0 < lam := by linarith
  -- reduce to i ∈ V, j ∉ V, G.Adj i j
  obtain ⟨i, j, hij, hi, hj, ht, hf, ho⟩ : ∃ i j : Fin n, G.Adj i j ∧ i ∈ V ∧ j ∉ V ∧
      step V e true = insert j V ∧ step V e false = V.erase i ∧ outerPt V e = j := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨e.1.1, e.1.2, hadj, h1, h2, ?_, ?_, ?_⟩
      · rw [step_true (Or.inl ⟨h1, h2⟩), Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1)]
      · rw [step_false (Or.inl ⟨h1, h2⟩)]
        exact Finset.erase_eq_of_notMem (fun h => h2 (Finset.mem_of_mem_erase h))
      · simp [outerPt, h1]
    · refine ⟨e.1.2, e.1.1, hadj.symm, h2, h1, ?_, ?_, ?_⟩
      · rw [step_true (Or.inr ⟨h1, h2⟩), Finset.insert_eq_of_mem h2]
      · rw [step_false (Or.inr ⟨h1, h2⟩), Finset.erase_eq_of_notMem h1]
      · simp [outerPt, h1]
  have hA := lemmaA n q G lam o i j V hq hG hl hlq hij hi hj
  rw [ht, hf, ho]
  unfold psiW
  have hm0 := m0U_pos q lam hlq
  have hM0 := massW_nonneg G hl0 o V
  have hMΩ : massW G lam o V ≤ volW G lam o := massW_le_volW hl V
  have hk := (kWt_pos G hl0 o j).le
  have hcp := (cU_pos q lam hlq).le
  have hsq : (m0U q lam + massW G lam o V) ^ 2 ≤ (m0U q lam + volW G lam o) ^ 2 := by
    gcongr
  have hpos : 0 < (m0U q lam + massW G lam o V) ^ 2 := by positivity
  have hdiv : cU q lam / (m0U q lam + volW G lam o) ^ 2 * kWt G lam o j ≤
      cU q lam * kWt G lam o j / (m0U q lam + massW G lam o V) ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hcp hk) hpos hsq
  rw [mul_one_div, mul_one_div]
  linarith

/-- Summed Lemma A: `E ψ_o(end) ≤ ψ_o(V) − c/(m₀ + Ω_o)² · gainEx`. -/
theorem ex_psi_le {q : ℕ} {G : SimpleGraph (Fin n)} {lam : ℝ} (hq : 2 ≤ q) (hG : G.Connected)
    (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (o : Fin n) :
    ∀ (B : List (Edge n)), (∀ e ∈ B, G.Adj e.1.1 e.1.2) → ∀ V : Finset (Fin n),
      ex q B V (psiW q G lam o) ≤
        psiW q G lam o V - cU q lam / (m0U q lam + volW G lam o) ^ 2 * gainEx q G lam o B V
  | [], _, V => by simp [gainEx]
  | e :: B, hB, V => by
    have hB' : ∀ f ∈ B, G.Adj f.1.1 f.1.2 := fun f hf => hB f (List.mem_cons_of_mem _ hf)
    have ih1 := ex_psi_le hq hG hl hlq o B hB' (step V e true)
    have ih2 := ex_psi_le hq hG hl hlq o B hB' (step V e false)
    set κ := cU q lam / (m0U q lam + volW G lam o) ^ 2
    have hp := coefP_nonneg q
    have hp1 := one_sub_coefP_nonneg q
    rw [ex_cons]
    simp only [gainEx]
    have e1 := mul_le_mul_of_nonneg_left ih1 hp
    have e2 := mul_le_mul_of_nonneg_left ih2 hp1
    by_cases hc : IsConflict V e
    · have hs := psi_step_le hq hG hl hlq o (hB e (List.mem_cons_self ..)) hc
      simp only [hc, ↓reduceIte]
      nlinarith
    · rw [step_of_not_conflict hc] at e1 e2
      simp only [hc, ↓reduceIte, step_of_not_conflict hc]
      nlinarith

/-! ## Charging -/

/-- The gate `g` shares an endpoint with the edge `e`. -/
def Touches (g e : Edge n) : Prop :=
  g.1.1 = e.1.1 ∨ g.1.1 = e.1.2 ∨ g.1.2 = e.1.1 ∨ g.1.2 = e.1.2

instance (g e : Edge n) : Decidable (Touches g e) := by unfold Touches; infer_instance

/-- The smaller endpoint weight. -/
def kMin (G : SimpleGraph (Fin n)) (lam : ℝ) (o : Fin n) (e : Edge n) : ℝ :=
  min (kWt G lam o e.1.1) (kWt G lam o e.1.2)

/-- Vertex-disjointness of a set of edges. -/
def VDisj (T : Finset (Edge n)) : Prop :=
  ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' →
    Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({e'.1.1, e'.1.2} : Finset (Fin n))

theorem isConflict_step_of_not_touches {V : Finset (Fin n)} {g e : Edge n} (h : ¬ Touches g e)
    (β : Bool) : IsConflict (step V g β) e ↔ IsConflict V e := by
  unfold Touches at h
  push Not at h
  have h1 : e.1.1 ∈ step V g β ↔ e.1.1 ∈ V := mem_step_iff β (Or.inr ⟨Ne.symm h.1, Ne.symm h.2.2.1⟩)
  have h2 : e.1.2 ∈ step V g β ↔ e.1.2 ∈ V := mem_step_iff β (Or.inr ⟨Ne.symm h.2.1, Ne.symm h.2.2.2⟩)
  unfold IsConflict
  rw [h1, h2]

theorem card_filter_mem_le_one {T : Finset (Edge n)} (hT : VDisj T) (x : Fin n) :
    (T.filter fun e => x = e.1.1 ∨ x = e.1.2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  by_contra hab
  have hd := hT a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab
  have hxa : x ∈ ({a.1.1, a.1.2} : Finset (Fin n)) := by
    rcases (Finset.mem_filter.1 ha).2 with h | h <;> simp [h]
  have hxb : x ∈ ({b.1.1, b.1.2} : Finset (Fin n)) := by
    rcases (Finset.mem_filter.1 hb).2 with h | h <;> simp [h]
  exact Finset.disjoint_left.1 hd hxa hxb

/-- Both endpoints of a gate on an edge of `G` weigh at most `λ` times the outer one. -/
theorem kWt_endpoint_le {G : SimpleGraph (Fin n)} {lam : ℝ} (hl : 1 ≤ lam) (hG : G.Connected) (o : Fin n)
    {V : Finset (Fin n)} {g : Edge n} (hadj : G.Adj g.1.1 g.1.2) {x : Fin n} (hx : x = g.1.1 ∨ x = g.1.2) :
    kWt G lam o x ≤ lam * kWt G lam o (outerPt V g) := by
  have hl0 : 0 < lam := by linarith
  have self : ∀ y, kWt G lam o y ≤ lam * kWt G lam o y := fun y => by
    have := (kWt_pos G hl0 o y).le
    nlinarith
  unfold outerPt
  split_ifs
  · rcases hx with rfl | rfl
    · exact kWt_le_lam_mul G hl hG hadj o
    · exact self _
  · rcases hx with rfl | rfl
    · exact self _
    · exact kWt_le_lam_mul G hl hG hadj.symm o

theorem kMin_le_of_touches {G : SimpleGraph (Fin n)} {lam : ℝ} (hl : 1 ≤ lam) (hG : G.Connected) (o : Fin n)
    {V : Finset (Fin n)} {g e : Edge n} (hadj : G.Adj g.1.1 g.1.2) (h : Touches g e) :
    kMin G lam o e ≤ lam * kWt G lam o (outerPt V g) := by
  unfold Touches at h
  unfold kMin
  rcases h with h | h | h | h
  · exact (min_le_left _ _).trans (h ▸ kWt_endpoint_le hl hG o hadj (Or.inl rfl))
  · exact (min_le_right _ _).trans (h ▸ kWt_endpoint_le hl hG o hadj (Or.inl rfl))
  · exact (min_le_left _ _).trans (h ▸ kWt_endpoint_le hl hG o hadj (Or.inr rfl))
  · exact (min_le_right _ _).trans (h ▸ kWt_endpoint_le hl hG o hadj (Or.inr rfl))

/-- The edges touched by one conflict gate carry at most `2 λ k_o(outer)`. -/
theorem sum_touched_le {G : SimpleGraph (Fin n)} {lam : ℝ} (hl : 1 ≤ lam) (hG : G.Connected) (o : Fin n)
    {V : Finset (Fin n)} {g : Edge n} (hadj : G.Adj g.1.1 g.1.2) {T : Finset (Edge n)} (hT : VDisj T) :
    ∑ e ∈ T.filter (Touches g), kMin G lam o e ≤ 2 * (lam * kWt G lam o (outerPt V g)) := by
  have hl0 : 0 < lam := by linarith
  have hsub : T.filter (Touches g) ⊆ (T.filter fun e => g.1.1 = e.1.1 ∨ g.1.1 = e.1.2) ∪
      (T.filter fun e => g.1.2 = e.1.1 ∨ g.1.2 = e.1.2) := by
    intro e he
    obtain ⟨heT, ht⟩ := Finset.mem_filter.1 he
    unfold Touches at ht
    rcases ht with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨heT, Or.inl h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨heT, Or.inr h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨heT, Or.inl h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨heT, Or.inr h⟩)
  have hcard : (T.filter (Touches g)).card ≤ 2 :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (add_le_add (card_filter_mem_le_one hT _) (card_filter_mem_le_one hT _)))
  have hb : 0 ≤ lam * kWt G lam o (outerPt V g) := mul_nonneg hl0.le (kWt_pos G hl0 o _).le
  calc ∑ e ∈ T.filter (Touches g), kMin G lam o e
      ≤ (T.filter (Touches g)).card • (lam * kWt G lam o (outerPt V g)) :=
        Finset.sum_le_card_nsmul _ _ _ fun e he =>
          kMin_le_of_touches hl hG o hadj (Finset.mem_filter.1 he).2
    _ ≤ 2 * (lam * kWt G lam o (outerPt V g)) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hb

theorem isConflict_of_edgeSym {V : Finset (Fin n)} {e f : Edge n} (h : edgeSym f = edgeSym e)
    (hc : IsConflict V e) : IsConflict V f ∧ Touches f e := by
  unfold edgeSym at h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨?_, Or.inl h1⟩
    unfold IsConflict at hc ⊢
    rw [h1, h2]; exact hc
  · refine ⟨?_, Or.inr (Or.inl h1)⟩
    unfold IsConflict at hc ⊢
    rw [h1, h2]; tauto

/-- Charging: unresolved disjoint conflict edges, each occurring in `B`, are paid for by the gain. -/
theorem gainEx_ge_charge {q : ℕ} {G : SimpleGraph (Fin n)} {lam : ℝ} (hl : 1 ≤ lam) (hG : G.Connected)
    (o : Fin n) : ∀ (B : List (Edge n)), (∀ e ∈ B, G.Adj e.1.1 e.1.2) →
      ∀ (V : Finset (Fin n)) (T : Finset (Edge n)), VDisj T → (∀ e ∈ T, IsConflict V e) →
        (∀ e ∈ T, ∃ f ∈ B, edgeSym f = edgeSym e) →
        (1 / (2 * lam)) * ∑ e ∈ T, kMin G lam o e ≤ gainEx q G lam o B V
  | [], _, V, T, _, _, hocc => by
    have hT : T = ∅ := by
      by_contra h
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 h
      obtain ⟨f, hf, -⟩ := hocc e he
      simp at hf
    simp [hT, gainEx]
  | g :: B, hB, V, T, hT, hc, hocc => by
    have hl0 : 0 < lam := by linarith
    have hB' : ∀ f ∈ B, G.Adj f.1.1 f.1.2 := fun f hf => hB f (List.mem_cons_of_mem _ hf)
    have hg : G.Adj g.1.1 g.1.2 := hB g (List.mem_cons_self ..)
    have hp := coefP_nonneg q
    have hp1 := one_sub_coefP_nonneg q
    have hlam : 0 < 1 / (2 * lam) := by positivity
    simp only [gainEx]
    by_cases hcg : IsConflict V g
    · -- remove the touched edges
      set T' := T.filter fun e => ¬ Touches g e with hT'
      have hT'd : VDisj T' := fun e he e' he' hne =>
        hT e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 hne
      have hc' : ∀ β, ∀ e ∈ T', IsConflict (step V g β) e := fun β e he => by
        obtain ⟨heT, hnt⟩ := Finset.mem_filter.1 he
        exact (isConflict_step_of_not_touches hnt β).2 (hc e heT)
      have hocc' : ∀ e ∈ T', ∃ f ∈ B, edgeSym f = edgeSym e := by
        intro e he
        obtain ⟨heT, hnt⟩ := Finset.mem_filter.1 he
        obtain ⟨f, hf, hfs⟩ := hocc e heT
        rcases List.mem_cons.1 hf with rfl | hf
        · exact absurd (isConflict_of_edgeSym hfs (hc e heT)).2 hnt
        · exact ⟨f, hf, hfs⟩
      have ih1 := gainEx_ge_charge (q := q) hl hG o B hB' (step V g true) T' hT'd (hc' true) hocc'
      have ih2 := gainEx_ge_charge (q := q) hl hG o B hB' (step V g false) T' hT'd (hc' false) hocc'
      have hsplit := Finset.sum_filter_add_sum_filter_not T (Touches g) (kMin G lam o)
      have htouch := sum_touched_le hl hG o (V := V) hg hT
      simp only [hcg, ↓reduceIte]
      have e1 := mul_le_mul_of_nonneg_left ih1 hp
      have e2 := mul_le_mul_of_nonneg_left ih2 hp1
      have h3 : (1 / (2 * lam)) * ∑ e ∈ T.filter (Touches g), kMin G lam o e ≤
          kWt G lam o (outerPt V g) := by
        calc (1 / (2 * lam)) * ∑ e ∈ T.filter (Touches g), kMin G lam o e
            ≤ (1 / (2 * lam)) * (2 * (lam * kWt G lam o (outerPt V g))) :=
              mul_le_mul_of_nonneg_left htouch hlam.le
          _ = kWt G lam o (outerPt V g) := by field_simp
      rw [← hsplit, mul_add]
      have : coefP q * ((1 / (2 * lam)) * ∑ e ∈ T', kMin G lam o e) +
          (1 - coefP q) * ((1 / (2 * lam)) * ∑ e ∈ T', kMin G lam o e) =
          (1 / (2 * lam)) * ∑ e ∈ T', kMin G lam o e := by ring
      linarith
    · have hocc' : ∀ e ∈ T, ∃ f ∈ B, edgeSym f = edgeSym e := by
        intro e he
        obtain ⟨f, hf, hfs⟩ := hocc e he
        rcases List.mem_cons.1 hf with rfl | hf
        · exact absurd (isConflict_of_edgeSym hfs (hc e he)).1 hcg
        · exact ⟨f, hf, hfs⟩
      have ih := gainEx_ge_charge (q := q) hl hG o B hB' V T hT hc hocc'
      simp only [hcg, ↓reduceIte, step_of_not_conflict hcg]
      nlinarith

end StrongDesign.WCharge

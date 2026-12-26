import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.StepLoads

/-!
# Change of the cut level

The process at two consecutive cut levels is compared. The operators differ by the exits from the classes of the finer
level and by the stops that fill such a class.

## Main results

* `QK_compare`: the inner operator at the coarser level against the finer level, with the correction `chgO`.
* `gLev_compare`: the same for the operator sums from one active set.
* `change_arith`: the arithmetic of the change of level in `LogLogPolynomialInK/LevelStep.lean`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-! ## Comparison of two cut levels -/

open Classical in
/-- One step of the operator at level `κ` against the operator at level `κ' ≥ κ`, at a `κ'`-active set. -/
theorem QK_compare (hd : d.Valid) {κ κ' K : ℕ} (hκ : κ ≤ κ') {M β b₁ : ℝ} (hM : 0 ≤ M) (hb₁ : 0 ≤ b₁) (hβ : 0 ≤ β)
    {R : Finset (Fin n) → ℝ} (hR0 : ∀ A, 0 ≤ R A) (hR1 : ∀ A x, R (A.erase x) ≤ R A)
    (hR2 : ∀ A x, R (insert x A) ≤ β * R A)
    {F : State (Fin n) → ℝ} (hF1 : ∀ u, Act G κ K u.1 → F u ≤ M * R u.1)
    (hF2 : ∀ u, Act G κ K u.1 → F u ≤ M * b₁ ^ u.1.card) (hE : (0 : ℝ) < G.edgeFinset.card)
    {s : State (Fin n)} (hs : Act G κ' K s.1) :
    QK d G κ K F s ≤ QK d G κ' K F s +
      ((1 + β) * M * (R s.1 * (xc G κ' s.1 / G.edgeFinset.card)) + M * stopClass d G κ' K b₁ s) := by
  have hc0 : 0 ≤ d.lam / (2 * G.edgeFinset.card) := div_nonneg hd.lam_pos.le (by positivity)
  obtain ⟨z, hz⟩ := hs.2.2
  have key : ∀ p ∈ bd G s.1, (if Linked G κ p.1 p.2 then
        ((if Act G κ K (minus s p).1 then F (minus s p) else 0) + (if Act G κ K (plus s p).1 then F (plus s p) else 0))
        else 0) ≤
      (if Linked G κ' p.1 p.2 then
        ((if Act G κ' K (minus s p).1 then F (minus s p) else 0) +
          (if Act G κ' K (plus s p).1 then F (plus s p) else 0)) else 0) +
      ((if ¬ Linked G κ' p.1 p.2 then (1 + β) * M * R s.1 else 0) +
        (if insert p.2 s.1 ∈ classes G κ' ∧ (insert p.2 s.1).card ≤ K then M * b₁ ^ (insert p.2 s.1).card else 0)) := by
    intro p hp
    obtain ⟨hp1, hp2, -⟩ := mem_bd.1 hp
    have hS0 : 0 ≤ (if insert p.2 s.1 ∈ classes G κ' ∧ (insert p.2 s.1).card ≤ K then
        M * b₁ ^ (insert p.2 s.1).card else 0) := by
      split_ifs
      · positivity
      · exact le_rfl
    by_cases hL : Linked G κ' p.1 p.2
    · rw [ite_eq_left hL, ite_eq_left (linked_anti hκ hL), ite_eq_right (not_not.2 hL), zero_add]
      have hm : (if Act G κ K (minus s p).1 then F (minus s p) else 0) ≤
          (if Act G κ' K (minus s p).1 then F (minus s p) else 0) := by
        by_cases h1 : Act G κ K (minus s p).1
        · have h2 : Act G κ' K (minus s p).1 := by
            by_contra h2
            exact h1.1.ne_empty (act_erase hs h2)
          rw [ite_eq_left h1, ite_eq_left h2]
        · rw [ite_eq_right h1]
          split_ifs with h2
          · refine absurd ⟨h2.1, h2.2.1, z, ?_⟩ h1
            have hsub : cls G κ' z ⊆ cls G κ z := fun w hw => mem_cls.2 (linked_anti hκ (mem_cls.1 hw))
            exact lt_of_le_of_lt (erase_subset _ _) (lt_of_lt_of_le hz hsub)
          · exact le_rfl
      have hpl : (if Act G κ K (plus s p).1 then F (plus s p) else 0) ≤
          (if Act G κ' K (plus s p).1 then F (plus s p) else 0) +
          (if insert p.2 s.1 ∈ classes G κ' ∧ (insert p.2 s.1).card ≤ K then
            M * b₁ ^ (insert p.2 s.1).card else 0) := by
        have hsub : (plus s p).1 ⊆ cls G κ' z :=
          insert_subset (mem_cls.2 ((linked_equivalence G κ').trans (mem_cls.1 (hz.1 hp1)) hL)) hz.1
        by_cases h1 : Act G κ K (plus s p).1
        · rw [ite_eq_left h1]
          by_cases h2 : Act G κ' K (plus s p).1
          · rw [ite_eq_left h2]; linarith
          · have heq : insert p.2 s.1 = cls G κ' z := by
              by_contra hne
              exact h2 ⟨h1.1, h1.2.1, z, lt_of_le_of_ne hsub hne⟩
            rw [ite_eq_right h2, zero_add,
              ite_eq_left (⟨heq ▸ cls_mem_classes κ' z, h1.2.1.le⟩ :
                insert p.2 s.1 ∈ classes G κ' ∧ (insert p.2 s.1).card ≤ K)]
            exact hF2 _ h1
        · rw [ite_eq_right h1]
          split_ifs with h2 h3 h3
          · refine absurd ⟨h2.1, h2.2.1, z, ?_⟩ h1
            have hsub' : cls G κ' z ⊆ cls G κ z := fun w hw => mem_cls.2 (linked_anti hκ (mem_cls.1 hw))
            obtain ⟨-, -, w, hw⟩ := h2
            have hzw : cls G κ' z = cls G κ' w := by
              have hin : p.1 ∈ (plus s p).1 := mem_insert_of_mem hp1
              rw [← cls_eq_of_mem (hw.1 hin), cls_eq_of_mem (hz.1 hp1)]
            exact lt_of_lt_of_le (hzw ▸ hw) hsub'
          · refine absurd ⟨h2.1, h2.2.1, z, ?_⟩ h1
            have hsub' : cls G κ' z ⊆ cls G κ z := fun w hw => mem_cls.2 (linked_anti hκ (mem_cls.1 hw))
            obtain ⟨-, -, w, hw⟩ := h2
            have hzw : cls G κ' z = cls G κ' w := by
              have hin : p.1 ∈ (plus s p).1 := mem_insert_of_mem hp1
              rw [← cls_eq_of_mem (hw.1 hin), cls_eq_of_mem (hz.1 hp1)]
            exact lt_of_lt_of_le (hzw ▸ hw) hsub'
          · positivity
          · simp
      linarith
    · rw [ite_eq_right hL, ite_eq_left hL, zero_add]
      have hMR := mul_nonneg hM (hR0 s.1)
      have hm : (if Act G κ K (minus s p).1 then F (minus s p) else 0) ≤ M * R s.1 := by
        split_ifs with h1
        · exact (hF1 _ h1).trans (mul_le_mul_of_nonneg_left (hR1 _ _) hM)
        · exact hMR
      have hpl : (if Act G κ K (plus s p).1 then F (plus s p) else 0) ≤ β * (M * R s.1) := by
        split_ifs with h1
        · have := (hF1 _ h1).trans (mul_le_mul_of_nonneg_left (hR2 s.1 p.2) hM)
          linarith
        · positivity
      have e : (1 + β) * M * R s.1 = M * R s.1 + β * (M * R s.1) := by ring
      have hb0 := mul_nonneg hβ hMR
      rw [e]
      by_cases hl : Linked G κ p.1 p.2
      · rw [ite_eq_left hl]; linarith only [hm, hpl, hS0]
      · rw [ite_eq_right hl]; linarith only [hS0, hMR, hb0]
  have h := mul_le_mul_of_nonneg_left (sum_le_sum key) hc0
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter, ← sum_filter, sum_const,
    nsmul_eq_mul, ← mul_sum] at h
  have hx : d.lam / (2 * G.edgeFinset.card) * ((xc G κ' s.1 : ℝ) * ((1 + β) * M * R s.1)) ≤
      (1 + β) * M * (R s.1 * (xc G κ' s.1 / G.edgeFinset.card)) := by
    have h0 : 0 ≤ (1 + β) * M * (R s.1 * (xc G κ' s.1 / G.edgeFinset.card)) :=
      mul_nonneg (by positivity) (mul_nonneg (hR0 _) (by positivity))
    have e : d.lam / (2 * G.edgeFinset.card) * ((xc G κ' s.1 : ℝ) * ((1 + β) * M * R s.1)) =
        d.lam / 2 * ((1 + β) * M * (R s.1 * (xc G κ' s.1 / G.edgeFinset.card))) := by field_simp
    rw [e]
    exact mul_le_of_le_one_left h0 (by linarith [hd.lam_lt])
  unfold xc at hx ⊢
  unfold QK Qs stopClass
  linarith

/-- The source terms that a passage from level `κ` to level `κ'` creates: exits and filled classes. -/
def chgO (d : DC) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (κ' K : ℕ) (b₁ β M : ℝ) (R : Finset (Fin n) → ℝ)
    (u : State (Fin n)) : ℝ :=
  2 * (1 + β) * M * (R u.1 * (xc G κ' u.1 / G.edgeFinset.card)) + 2 * M * stopClass d G κ' K b₁ u

/-- `stopClass` is nonnegative. -/
theorem stopClass_nonneg (hd : d.Valid) (κ K : ℕ) {b₁ : ℝ} (hb₁ : 0 ≤ b₁) (u : State (Fin n)) :
    0 ≤ stopClass d G κ K b₁ u :=
  mul_nonneg (div_nonneg hd.lam_pos.le (by positivity)) (sum_nonneg fun _ _ => pow_nonneg hb₁ _)

/-- `chgO` is nonnegative. -/
theorem chgO_nonneg (hd : d.Valid) (κ' K : ℕ) {b₁ β M : ℝ} (hM : 0 ≤ M) (hb₁ : 0 ≤ b₁) (hβ : 0 ≤ β)
    {R : Finset (Fin n) → ℝ} (hR0 : ∀ A, 0 ≤ R A) (u : State (Fin n)) : 0 ≤ chgO d G κ' K b₁ β M R u := by
  have a := hR0 u.1
  have b := stopClass_nonneg (G := G) hd κ' K hb₁ u
  unfold chgO
  positivity

/-- A set that is active at a cut level is active at every lower cut level. -/
theorem act_mono {κ κ' K : ℕ} (h : κ ≤ κ') {A : Finset (Fin n)} (hA : Act G κ' K A) : Act G κ K A := by
  obtain ⟨h1, h2, z, hz⟩ := hA
  exact ⟨h1, h2, z, lt_of_lt_of_le hz fun w hw => mem_cls.2 (linked_anti h (mem_cls.1 hw))⟩

/-- Comparison of the operator sums of two cut levels from one start. -/
theorem gLev_compare (hd : d.Valid) {κ κ' K : ℕ} (hκ : κ ≤ κ') (hκE : κ ≤ G.edgeFinset.card)
    (hE : (0 : ℝ) < G.edgeFinset.card) {mu M β b₁ : ℝ} (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) (hM : 0 ≤ M) (hb₁ : 0 ≤ b₁)
    (hβ : 0 ≤ β) {R : Finset (Fin n) → ℝ} (hR0 : ∀ A, 0 ≤ R A) (hR1 : ∀ A x, R (A.erase x) ≤ R A)
    (hR2 : ∀ A x, R (insert x A) ≤ β * R A) {σ : State (Fin n) → ℝ} (hσ : ∀ u, 0 ≤ σ u)
    (hF1 : ∀ m u, Act G κ K u.1 → gLev G κ K d.lam G.edgeFinset.card mu σ m u ≤ M * R u.1)
    (hF2 : ∀ m u, Act G κ K u.1 → gLev G κ K d.lam G.edgeFinset.card mu σ m u ≤ M * b₁ ^ u.1.card)
    (m : ℕ) {s : State (Fin n)} (hs : Act G κ' K s.1) :
    gLev G κ K d.lam G.edgeFinset.card mu σ m s ≤
      gLev G κ' K d.lam G.edgeFinset.card mu (fun u => σ u + chgO d G κ' K b₁ β M R u) m s := by
  classical
  refine le_gsum_of_rec hd.lam_pos.le hE (by positivity) bd_le_E (stepInv_act κ' K)
    (F := gLev G κ K d.lam G.edgeFinset.card mu σ) (fun _ _ => le_rfl) (fun m u hu => ?_) m hs
  have h1 := QK_compare hd hκ hM hb₁ hβ hR0 hR1 hR2 (hF1 m) (hF2 m) hE hu
  have hκE' : (κ : ℝ) ≤ G.edgeFinset.card := by exact_mod_cast hκE
  have hκκ : (κ : ℝ) ≤ κ' := by exact_mod_cast hκ
  have hom : 1 + mu * κ / G.edgeFinset.card ≤ 2 := by
    have : mu * κ / G.edgeFinset.card ≤ 1 := by
      rw [div_le_one hE]
      exact (mul_le_of_le_one_left (Nat.cast_nonneg κ) hmu1).trans hκE'
    linarith
  have hom0 : 0 ≤ 1 + mu * κ / G.edgeFinset.card := by positivity
  have hom' : 1 + mu * κ / G.edgeFinset.card ≤ 1 + mu * κ' / G.edgeFinset.card :=
    add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hκκ hmu0) hE.le)
  have hQ0 : 0 ≤ QK d G κ' K (gLev G κ K d.lam G.edgeFinset.card mu σ m) u :=
    Qs_nonneg hd.lam_pos.le hE bd_le_E (stepInv_act κ' K)
      (fun v hv => gLev_nonneg hd.lam_pos.le hE hmu0 bd_le_E (stepInv_act κ K) (fun w _ => hσ w) m (act_mono hκ hv)) hu
  have hO0 : 0 ≤ (1 + β) * M * (R u.1 * (xc G κ' u.1 / G.edgeFinset.card)) + M * stopClass d G κ' K b₁ u := by
    have a := hR0 u.1
    have b := stopClass_nonneg (G := G) hd κ' K hb₁ u
    positivity
  have h2 : gLev G κ K d.lam G.edgeFinset.card mu σ (m + 1) u = σ u + (1 + mu * κ / G.edgeFinset.card) *
      QK d G κ K (gLev G κ K d.lam G.edgeFinset.card mu σ m) u := rfl
  have h3 := mul_le_mul_of_nonneg_left h1 hom0
  have h4 := mul_le_mul_of_nonneg_right hom' hQ0
  have h5 := mul_le_mul_of_nonneg_right hom hO0
  rw [h2]
  change _ ≤ σ u + chgO d G κ' K b₁ β M R u + (1 + mu * κ' / G.edgeFinset.card) *
    QK d G κ' K (gLev G κ K d.lam G.edgeFinset.card mu σ m) u
  rw [mul_add] at h3
  unfold chgO
  linarith only [h3, h4, h5]

/-- The final arithmetic of the change of level. -/
theorem change_arith {E κ Cg β Cx Cs r m₀ P S₁ S₂ I₁ I₂ L : ℝ} (hE : 0 < E) (hκ : 1 ≤ κ) (hCg : 0 ≤ Cg) (hβ : 0 ≤ β)
    (hCs : 0 ≤ Cs) (hr : 0 ≤ r)
    (h1 : S₁ ≤ L + (2 * (1 + β) * (Cg * (E / κ)) * I₁ + 2 * (Cg * (E / κ)) * I₂))
    (hI₁ : I₁ ≤ Cx * (2 * κ * r)) (hI₂ : I₂ ≤ Cs * r) (h2 : S₂ ≤ m₀ * (2 * κ * r) * (Cg * (E / κ) * P)) :
    (S₁ + S₂) / E ≤ L / E + (2 * (1 + β) * Cg * (2 * Cx) + 2 * Cg * Cs + m₀ * 2 * (Cg * P) + 1) * r := by
  have hκ0 : 0 < κ := by linarith
  have a1 := mul_le_mul_of_nonneg_left hI₁ (by positivity : 0 ≤ 2 * (1 + β) * (Cg * (E / κ)))
  have a2 := mul_le_mul_of_nonneg_left hI₂ (by positivity : 0 ≤ 2 * (Cg * (E / κ)))
  have e1 : 2 * (1 + β) * (Cg * (E / κ)) * (Cx * (2 * κ * r)) = E * (2 * (1 + β) * Cg * (2 * Cx) * r) := by
    field_simp
  have e2 : m₀ * (2 * κ * r) * (Cg * (E / κ) * P) = E * (m₀ * 2 * (Cg * P) * r) := by field_simp
  have a3 : 2 * (Cg * (E / κ)) * (Cs * r) ≤ E * (2 * Cg * Cs * r) := by
    have := mul_le_mul_of_nonneg_right (div_le_self hE.le hκ) (by positivity : 0 ≤ 2 * Cg * Cs * r)
    linarith
  have a4 : 0 ≤ E * r := by positivity
  rw [div_le_iff₀ hE, add_mul, div_mul_cancel₀ _ hE.ne']
  rw [e1] at a1
  rw [e2] at h2
  linarith

end StrongKDesign.ScaleChain

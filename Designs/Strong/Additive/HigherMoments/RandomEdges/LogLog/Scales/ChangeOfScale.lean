import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.StepLoads

/-!
# Change of the cut level

The operator sums `DD` of two consecutive cut levels are compared. The operators differ by the exits from the classes
of the finer level and by the stops that fill such a class.

## Main results

* `change_of_scale`: `DD` at cut level `κ` is at most `DD` at cut level `2 κ` plus a constant times the number of
  classes at cut level `2 κ`.
* `DD_le`, `DD_nonneg`: `0 ≤ DD ≤ C n²` at every cut level.
* `gLev_geom_le`, `gLev_R_le`: the operator sum of the Bell defects from one active set `A` is at most
  `C (E/κ) b₁^|A|`, and after the time `TB` at most `C (E/κ) Rw(A)`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-! ## Bounds of the operator sums of `H` -/

/-- The operator sum of the Bell defects from one active set `A` is at most `Cg (E/κ) b₁^|A|`, at all times. -/
theorem gLev_geom_le (hd : d.Valid) {g β b₁ C₁ mu : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb₁ : 1 ≤ b₁) (hβ : b₁ < β)
    (hmu0 : 0 < mu) (hmu : mu ≤ min (g / 2) ((1 - √d.lam) / 2)) : ∃ Cg : ℝ, 0 ≤ Cg ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (Y : DecayData d G) {c K : ℕ},
      (∀ A : Finset (Fin n), g * (bd G A).card ≤ ∑ _p ∈ bd G A, (1 - d.lam / 2 * (β + 1 / β))) →
      (∀ t A, Y.H t A ≤ C₁ * b₁ ^ A.card) →
      Geo d G c K → ∀ κ : ℕ, c ≤ κ → ∀ t m, ∀ s : State (Fin n), Act G κ K s.1 →
        gLev G κ K d.lam G.edgeFinset.card mu (fun s => Y.H t s.1) m s ≤
          Cg * (G.edgeFinset.card / κ) * b₁ ^ s.1.card := by
  classical
  refine ⟨|C₁| * (2 / g), by positivity, ?_⟩
  intro n G _ Y c K hwc hH hgeo κ hκ t m s hs
  have hb0 : ∀ a : ℕ, 0 ≤ b₁ ^ a := fun a => pow_nonneg (by linarith) a
  have h1 := (stop_const_le hd hg hg1 hb₁ hβ.le hmu0 (hmu.trans (min_le_left _ _)) hwc hgeo hκ m hs).1
  have h2 : gLev G κ K d.lam G.edgeFinset.card mu (fun s => Y.H t s.1) m s ≤
      gLev G κ K d.lam G.edgeFinset.card mu (fun s => |C₁| * b₁ ^ s.1.card) m s :=
    gsum_mono hd.lam_pos.le hgeo.E_pos (by positivity) bd_le_E (stepInv_act κ K) (fun u _ => (hH t u.1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (hb0 _))) m hs
  have h3 : gLev G κ K d.lam G.edgeFinset.card mu (fun s => |C₁| * b₁ ^ s.1.card) m s =
      |C₁| * gLev G κ K d.lam G.edgeFinset.card mu (fun s => b₁ ^ s.1.card) m s := gsum_const_mul _ _ _ _ _ _ _
  rw [h3] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans (le_of_eq ?_))
  rw [mul_div_mul_comm]
  ring

/-- The operator sum of the Bell defects from one active set `A` is at most `Cg (E/κ) Rw(A)`, for all times
`t ≥ TB`. -/
theorem gLev_R_le (hd : d.Valid) {g β b₁ C₂ mu : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb₁ : 1 ≤ b₁) (hβ : b₁ < β)
    (hmu0 : 0 < mu) (hmu : mu ≤ min (g / 2) ((1 - √d.lam) / 2)) : ∃ Cg : ℝ, 0 ≤ Cg ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (Y : DecayData d G) {c K J TB : ℕ} {C₁ : ℝ}
      {eps : ℕ → ℝ} {epsK : ℝ} {b : ℕ → Fin n → ℝ} (_ : WeightHyp Y c K J TB g β b₁ C₁ C₂ eps epsK b),
      Geo d G c K → ∀ κ : ℕ, c ≤ κ → ∀ t m, TB ≤ t → ∀ s : State (Fin n), Act G κ K s.1 →
        gLev G κ K d.lam G.edgeFinset.card mu (fun s => Y.H t s.1) m s ≤
          Cg * (G.edgeFinset.card / κ) * Rw J eps epsK b s.1 := by
  classical
  refine ⟨|C₂| * (2 / g), by positivity, ?_⟩
  intro n G _ Y c K J TB C₁ eps epsK b hW hgeo κ hκ t m ht s hs
  have hE := hgeo.E_pos
  have hmug := hmu.trans (min_le_left _ _)
  set Q : ℝ := 2 * G.edgeFinset.card / (g * κ) with hQ
  have hone := (stop_const_le hd hg hg1 le_rfl (hb₁.trans hβ.le) hmu0 hmug hW.weight_const hgeo hκ m hs).1
  simp only [one_pow, mul_one] at hone
  have hw : ∀ j ≤ J, gLev G κ K d.lam G.edgeFinset.card mu (fun u => prodW (b j) u.1) m s ≤ Q * prodW (b j) s.1 :=
    fun j hj => (stop_sum_le hd.lam_pos.le hE (hgeo.c1.trans hκ) hg bd_le_E hmu0.le hmug
      (fun x => zero_lt_one.trans_le (hW.b_mem j x).1)
      (fun A hA => hW.weight j hj A hA.1 hA.2.1.le) m hs).1
  have h2 : gLev G κ K d.lam G.edgeFinset.card mu (fun s => Y.H t s.1) m s ≤
      gLev G κ K d.lam G.edgeFinset.card mu (fun u => |C₂| * ((1 + ∑ j ∈ range J, eps j * prodW (b (j + 1)) u.1) +
        epsK * prodW (b J) u.1)) m s :=
    gsum_mono hd.lam_pos.le hE (by positivity) bd_le_E (stepInv_act κ K) (fun u hu =>
      (hW.H_le_R t ht u.1 hu.1 hu.2.1.le).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (zero_le_one.trans (hW.one_le_R u.1)))) m hs
  refine h2.trans ?_
  unfold gLev at hone hw ⊢
  rw [gsum_const_mul, gsum_add, gsum_add, gsum_sum, gsum_const_mul]
  simp only [gsum_const_mul]
  have h3 : ∑ j ∈ range J, eps j * gsum G (fun p => Linked G κ p.1 p.2) (Act G κ K) d.lam G.edgeFinset.card
      (1 + mu * κ / G.edgeFinset.card) (fun u => prodW (b (j + 1)) u.1) m s ≤
      Q * ∑ j ∈ range J, eps j * prodW (b (j + 1)) s.1 := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have := mul_le_mul_of_nonneg_left (hw (j + 1) (mem_range.1 hj)) (hW.eps_nonneg.1 j)
    linarith
  have h4 := mul_le_mul_of_nonneg_left (hw J le_rfl) hW.eps_nonneg.2
  have e : |C₂| * (2 / g) * (G.edgeFinset.card / κ) * Rw J eps epsK b s.1 = |C₂| * (Q * Rw J eps epsK b s.1) := by
    rw [hQ, mul_div_mul_comm]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold Rw
  linarith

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

open Classical in
/-- Change of cut level: the starts that are active at both levels. -/
theorem both_active_le (hd : d.Valid) (B : Blocks G d.a d.mult) {κ κ' K : ℕ} (hE : (0 : ℝ) < G.edgeFinset.card)
    {mu M β b₁ : ℝ} (hmu0 : 0 ≤ mu) (hM : 0 ≤ M) (hb₁ : 0 ≤ b₁) (hβ : 0 ≤ β) {R : Finset (Fin n) → ℝ}
    (hR0 : ∀ A, 0 ≤ R A) {σ F : State (Fin n) → ℝ} (hσ : ∀ u, 0 ≤ σ u) (m : ℕ)
    (hF : ∀ s, Act G κ' K s.1 → F s ≤
      gLev G κ' K d.lam G.edgeFinset.card mu (fun u => σ u + chgO d G κ' K b₁ β M R u) m s) :
    ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f) ∧ Act G κ' K (B.A f)), F (start G B f) ≤
      LS B κ' K mu σ m +
        (2 * (1 + β) * M * LS B κ' K mu (fun u => R u.1 * (xc G κ' u.1 / G.edgeFinset.card)) m +
          2 * M * LS B κ' K mu (stopClass d G κ' K b₁) m) := by
  rw [← LS_const_mul, ← LS_const_mul, ← LS_add, ← LS_add]
  calc _ ≤ ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f) ∧ Act G κ' K (B.A f)),
        gLev G κ' K d.lam G.edgeFinset.card mu (fun u => σ u + chgO d G κ' K b₁ β M R u) m (start G B f) :=
        sum_le_sum fun f hf => hF _ (mem_filter.1 hf).2.2
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun f hf => ?_) fun f hf _ => ?_
        · obtain ⟨h1, h2⟩ := mem_filter.1 hf
          exact mem_filter.2 ⟨h1, h2.2⟩
        · exact gLev_nonneg hd.lam_pos.le hE hmu0 bd_le_E (stepInv_act κ' K)
            (fun s _ => add_nonneg (hσ s) (chgO_nonneg hd κ' K hM hb₁ hβ hR0 s)) m (mem_filter.1 hf).2

open Classical in
/-- Change of cut level: the starts that are active at the lower level only. -/
theorem one_active_le [Nonempty (Fin n)] (B : Blocks G d.a d.mult) {κ κ' K : ℕ} (hκ' : 1 ≤ κ') (haK : d.a < K)
    {F : State (Fin n) → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hF : ∀ f ∈ G.edgeFinset, Act G κ K (B.A f) → F (start G B f) ≤ T) :
    ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f) ∧ ¬ Act G κ' K (B.A f)), F (start G B f) ≤
      (d.mult + d.a ^ 2) * (κ' * (classes G κ').card) * T := by
  have hcard : ((G.edgeFinset.filter (fun f => Act G κ K (B.A f) ∧ ¬ Act G κ' K (B.A f))).card : ℝ) ≤
      (d.mult + d.a ^ 2) * (κ' * (classes G κ').card) := by
    have h1 := card_inactive_le (κ := κ') B hκ' haK
    have h2 : (G.edgeFinset.filter (fun f => Act G κ K (B.A f) ∧ ¬ Act G κ' K (B.A f))).card ≤
        (G.edgeFinset.filter (fun f => ¬ Act G κ' K (B.A f))).card :=
      card_le_card fun f hf => mem_filter.2 ⟨(mem_filter.1 hf).1, (mem_filter.1 hf).2.2⟩
    exact_mod_cast h2.trans h1
  calc _ ≤ ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f) ∧ ¬ Act G κ' K (B.A f)), T :=
        sum_le_sum fun f hf => hF f (mem_filter.1 hf).1 (mem_filter.1 hf).2.1
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard hT

/-- The final arithmetic of `change_of_scale`. -/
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

/-- **Change of scale.** The passage from cut level `2 κ` to cut level `κ` increases `DD` by at most a constant times
the number of classes at level `2 κ`. The constant does not depend on the graph. -/
theorem change_of_scale (hd : d.Valid) {g β b₁ C₁ C₂ mu : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb₁ : 1 ≤ b₁) (hβ : b₁ < β)
    (hmu0 : 0 < mu) (hmu : mu ≤ min (g / 2) ((1 - √d.lam) / 2)) :
    ∃ C₅ : ℝ, 0 < C₅ ∧
      ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (Y : DecayData d G) {c K J TB : ℕ}
        {eps : ℕ → ℝ} {epsK : ℝ} {b : ℕ → Fin n → ℝ} (_ : WeightHyp Y c K J TB g β b₁ C₁ C₂ eps epsK b),
        G.Connected → 2 ≤ n → d.a < K → K < n → 1 ≤ c →
        (∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) →
        ∀ κ : ℕ, c ≤ κ → 2 * κ ≤ G.edgeFinset.card → ∀ t m, TB ≤ t →
          DD Y κ K mu t m ≤ DD Y (2 * κ) K mu t m + C₅ * (classes G (2 * κ)).card := by
  classical
  have hβ1 : 1 ≤ β := hb₁.trans hβ.le
  obtain ⟨Ca, hCa, ha⟩ := gLev_geom_le (C₁ := C₁) hd hg hg1 hb₁ hβ hmu0 hmu
  obtain ⟨Cb, hCb, hb⟩ := gLev_R_le (C₂ := C₂) hd hg hg1 hb₁ hβ hmu0 hmu
  obtain ⟨Cx, hCx, hx⟩ := exit_load_le (C₂ := C₂) hd hg hg1 hb₁ hβ hmu0 hmu
  obtain ⟨Cs, hCs, hst⟩ := stop_class_load_le hd hg hg1 hb₁ hβ hmu0 hmu
  have hCg0 : 0 ≤ max Ca Cb := hCa.trans (le_max_left _ _)
  refine ⟨2 * (1 + β) * max Ca Cb * (2 * Cx) + 2 * max Ca Cb * Cs +
    (d.mult + d.a ^ 2) * 2 * (max Ca Cb * (4 * β ^ d.a)) + 1, by positivity, ?_⟩
  intro n G _ Y c K J TB eps epsK b hW hconn hn haK hKn hc hcut κ hκ hκE t m ht
  have hgeo : Geo d G c K := ⟨hconn, hn, haK, hKn, hc, hcut⟩
  have hne : Nonempty (Fin n) := hconn.nonempty
  have hE := hgeo.E_pos
  have hκE' : κ ≤ G.edgeFinset.card := by omega
  have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast hc.trans hκ
  have hmu1 : mu ≤ 1 := by have := hmu.trans (min_le_left _ _); linarith
  have hEκ : (0 : ℝ) ≤ G.edgeFinset.card / κ := by positivity
  have hM0 : 0 ≤ max Ca Cb * (G.edgeFinset.card / κ) := mul_nonneg hCg0 hEκ
  have hR0 : ∀ A, 0 ≤ Rw J eps epsK b A := fun A => zero_le_one.trans (hW.one_le_R A)
  have hF1 : ∀ m u, Act G κ K u.1 → gLev G κ K d.lam G.edgeFinset.card mu (fun s => Y.H t s.1) m u ≤
      max Ca Cb * (G.edgeFinset.card / κ) * Rw J eps epsK b u.1 := fun m u hu =>
    (hb Y hW hgeo κ hκ t m ht u hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hEκ) (hR0 _))
  have hF2 : ∀ m u, Act G κ K u.1 → gLev G κ K d.lam G.edgeFinset.card mu (fun s => Y.H t s.1) m u ≤
      max Ca Cb * (G.edgeFinset.card / κ) * b₁ ^ u.1.card := fun m u hu =>
    (ha Y hW.weight_const hW.H_geom hgeo κ hκ t m u hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hEκ) (by positivity))
  have hA := both_active_le (κ := κ) (κ' := 2 * κ) hd Y.B hE hmu0.le hM0 (by linarith) (by linarith) hR0
    (σ := fun s => Y.H t s.1) (fun u => Y.H_nonneg t u.1) m
    (fun s hs => gLev_compare hd (Nat.le_mul_of_pos_left κ two_pos) hκE' hE hmu0.le hmu1 hM0 (by linarith)
      (by linarith) hR0 hW.R_erase_le (hW.R_insert_le hβ1) (fun u => Y.H_nonneg t u.1) hF1 hF2 m hs)
  have hB := one_active_le (κ := κ) (κ' := 2 * κ) (K := K) Y.B (by omega) haK
    (F := gLev G κ K d.lam G.edgeFinset.card mu (fun s => Y.H t s.1) m)
    (T := max Ca Cb * (G.edgeFinset.card / κ) * (4 * β ^ d.a)) (mul_nonneg hM0 (by positivity))
    (fun f hf h => (hF1 m _ h).trans (mul_le_mul_of_nonneg_left (hW.R_le_pow hβ1 (Y.B.card_le f hf)) hM0))
  have h1 := hx Y hW hgeo (2 * κ) (by omega) hκE m
  have h2 := hst Y.B hW.weight_const hgeo (2 * κ) (by omega) m
  have hsplit : LS Y.B κ K mu (fun s => Y.H t s.1) m =
      ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (Y.B.A f) ∧ Act G (2 * κ) K (Y.B.A f)),
        gLev G κ K d.lam G.edgeFinset.card mu (fun s => Y.H t s.1) m (start G Y.B f) +
      ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (Y.B.A f) ∧ ¬ Act G (2 * κ) K (Y.B.A f)),
        gLev G κ K d.lam G.edgeFinset.card mu (fun s => Y.H t s.1) m (start G Y.B f) := by
    rw [← filter_filter, ← filter_filter, sum_filter_add_sum_filter_not]
    rfl
  have hcast : ((2 * κ : ℕ) : ℝ) = 2 * κ := by push_cast; rfl
  rw [hcast] at h1 hB
  rw [DD_eq, DD_eq, hsplit]
  exact change_arith hE hκ1 hCg0 (by linarith) hCs (Nat.cast_nonneg _) hA h1 h2 hB

/-- A crude bound: `DD` is at most a constant times `n²`, at all times and cut levels. It starts the induction over
the scales. -/
theorem DD_le (hd : d.Valid) {g β b₁ C₁ C₂ mu : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb₁ : 1 ≤ b₁) (hβ : b₁ < β)
    (hmu0 : 0 < mu) (hmu : mu ≤ min (g / 2) ((1 - √d.lam) / 2)) :
    ∃ C₇ : ℝ, 0 < C₇ ∧
      ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (Y : DecayData d G) {c K J TB : ℕ}
        {eps : ℕ → ℝ} {epsK : ℝ} {b : ℕ → Fin n → ℝ} (_ : WeightHyp Y c K J TB g β b₁ C₁ C₂ eps epsK b),
        G.Connected → 2 ≤ n → d.a < K → K < n → 1 ≤ c →
        (∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) →
        ∀ κ : ℕ, c ≤ κ → ∀ t m, DD Y κ K mu t m ≤ C₇ * (n : ℝ) ^ 2 := by
  classical
  obtain ⟨Ca, hCa, ha⟩ := gLev_geom_le (C₁ := C₁) hd hg hg1 hb₁ hβ hmu0 hmu
  refine ⟨Ca * b₁ ^ d.a + 1, by positivity, ?_⟩
  intro n G _ Y c K J TB eps epsK b hW hconn hn haK hKn hc hcut κ hκ t m
  have hgeo : Geo d G c K := ⟨hconn, hn, haK, hKn, hc, hcut⟩
  have hE := hgeo.E_pos
  have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast hc.trans hκ
  rw [DD_eq, div_le_iff₀ hE]
  have hterm : ∀ f ∈ G.edgeFinset.filter (fun f => Act G κ K (Y.B.A f)),
      gLev G κ K d.lam G.edgeFinset.card mu (fun s => Y.H t s.1) m (start G Y.B f) ≤
        (Ca * b₁ ^ d.a + 1) * (n : ℝ) ^ 2 := by
    intro f hf
    obtain ⟨h1, h2⟩ := mem_filter.1 hf
    refine (ha Y hW.weight_const hW.H_geom hgeo κ hκ t m _ h2).trans ?_
    have h3 : (G.edgeFinset.card : ℝ) / κ ≤ (n : ℝ) ^ 2 := (div_le_self hE.le hκ1).trans E_le_sq
    have h4 : b₁ ^ (start G Y.B f).1.card ≤ b₁ ^ d.a := pow_le_pow_right₀ hb₁ (Y.B.card_le f h1)
    calc _ ≤ Ca * (n : ℝ) ^ 2 * b₁ ^ d.a :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hCa) h4 (by positivity) (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg (n : ℝ)]
  calc _ ≤ ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (Y.B.A f)), (Ca * b₁ ^ d.a + 1) * (n : ℝ) ^ 2 :=
        sum_le_sum hterm
    _ ≤ (G.edgeFinset.card : ℝ) * ((Ca * b₁ ^ d.a + 1) * (n : ℝ) ^ 2) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)
    _ = _ := mul_comm _ _

/-- `DD` is nonnegative. -/
theorem DD_nonneg (hd : d.Valid) (hE : (0 : ℝ) < G.edgeFinset.card) (Y : DecayData d G) (κ K : ℕ) {mu : ℝ}
    (hmu : 0 ≤ mu) (t m : ℕ) : 0 ≤ DD Y κ K mu t m := by
  rw [DD_eq]
  exact div_nonneg (LS_nonneg hd hE Y.B hmu (fun s _ => Y.H_nonneg t s.1) m) hE.le

end StrongKDesign.ScaleChain

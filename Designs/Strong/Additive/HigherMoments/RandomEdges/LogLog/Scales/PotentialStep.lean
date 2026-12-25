import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.StepLoads

/-!
# One gate decreases the potential

The potential at cut level `κ` is `y t + tau · DD Y κ K mu t m`, the global relative entropy plus a multiple of the
averaged operator sum of the Bell defects with `m` remaining gates.

## Main results

* `potential_step`: one gate multiplies the potential by at most `1 - c₃ κ/E`, up to an error of order `κ/E` times
  the number of classes at cut level `κ`. At the minimum cut the error is `n² (b₁/β)^K` in place of the number of
  classes.
* `exit_total`, `stop_total`: the exits and the stops in (E1), summed over all starts.
* `step_arith`: the choice of the constants, as a statement on real numbers.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-! ## Assembly of the one-gate step -/

/-- The error term of `potential_step`: the number of classes, and `n² ρ^K` at the cut level `c`. -/
def phi (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c κ K : ℕ) (ρ : ℝ) : ℝ :=
  if κ = c then (n : ℝ) ^ 2 * ρ ^ K else (classes G κ).card

/-- `phi0` is at most `phi`. -/
theorem phi0_le_phi (c κ K : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) : phi0 G c κ ≤ phi G c κ K ρ := by
  unfold phi0 phi
  split_ifs
  · positivity
  · exact le_rfl

/-- The exits in (E1), summed over all starts, are at most a constant times `κ · phi0`, for all times `t ≥ TB`. -/
theorem exit_total (hd : d.Valid) {g β b₁ C₂ mu : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb₁ : 1 ≤ b₁) (hβ : b₁ < β)
    (hmu0 : 0 < mu) (hmu : mu ≤ min (g / 2) ((1 - √d.lam) / 2)) : ∃ Cx : ℝ, 0 ≤ Cx ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (Y : DecayData d G) {c K J TB : ℕ} {C₁ : ℝ}
      {eps : ℕ → ℝ} {epsK : ℝ} {b : ℕ → Fin n → ℝ} (_ : WeightHyp Y c K J TB g β b₁ C₁ C₂ eps epsK b),
      Geo d G c K → ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card → ∀ t m, TB ≤ t →
        LS Y.B κ K mu (exitS Y κ t) m ≤ Cx * (κ * phi0 G c κ) := by
  obtain ⟨Ca, hCa, ha⟩ := exitS_le hd (hb₁.trans hβ.le) C₂
  obtain ⟨Cb, hCb, hb⟩ := exit_load_le (C₂ := C₂) hd hg hg1 hb₁ hβ hmu0 hmu
  refine ⟨Ca * Cb, mul_nonneg hCa hCb, ?_⟩
  intro n G _ Y c K J TB C₁ eps epsK b hW hgeo κ hκ hκE t m ht
  have h1 := LS_mono hd hgeo.E_pos Y.B hmu0.le (ha Y hW κ t ht) m
  rw [LS_const_mul] at h1
  unfold phi0
  split_ifs with hc
  · subst hc
    refine h1.trans (le_of_eq ?_)
    have hx : ∀ s : State (Fin n), Rw J eps epsK b s.1 * ((xc G κ s.1 : ℝ) / G.edgeFinset.card) = 0 := by
      intro s
      have : xc G κ s.1 = 0 := by
        classical
        exact card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ h => h (hgeo.linked_c _ _))
      rw [this]; simp
    have h0 := LS_const_mul Y.B κ K mu 0 (fun _ => 0) m
    simp only [zero_mul] at h0
    rw [funext hx, h0]; simp
  · refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb Y hW hgeo κ hκ hκE m) hCa

/-- The stops at one active set are at most a constant times `stopClass` plus `stopSize`; at the cut level `c` only
`stopSize` occurs. -/
theorem stopS_le (hd : d.Valid) (Y : DecayData d G) {c κ K : ℕ} {b₁ C₁ : ℝ} (hgeo : Geo d G c K) (hb₁ : 1 ≤ b₁)
    (hC₁ : 0 ≤ C₁) (hH : ∀ t A, Y.H t A ≤ C₁ * b₁ ^ A.card) (t : ℕ) {s : State (Fin n)} (hs : Act G κ K s.1) :
    stopS Y κ K t s ≤ C₁ * ((if κ = c then 0 else 1) * stopClass d G κ K b₁ s + stopSize d G κ K b₁ s) := by
  classical
  have hE := hgeo.E_pos
  have hc0 : 0 ≤ d.lam / (2 * G.edgeFinset.card) := div_nonneg hd.lam_pos.le (by positivity)
  obtain ⟨hne, hK, z, hz⟩ := hs
  have key : ∀ p ∈ bd G s.1, (if Linked G κ p.1 p.2 ∧ ¬ Act G κ K (insert p.2 s.1) then Y.H t (insert p.2 s.1) else 0)
      ≤ C₁ * ((if κ = c then 0 else 1) *
          (if insert p.2 s.1 ∈ classes G κ ∧ (insert p.2 s.1).card ≤ K then b₁ ^ (insert p.2 s.1).card else 0) +
        (if Linked G κ p.1 p.2 ∧ (insert p.2 s.1).card = K then b₁ ^ (insert p.2 s.1).card else 0)) := by
    intro p hp
    obtain ⟨hp1, hp2, -⟩ := mem_bd.1 hp
    have hcard : (insert p.2 s.1).card = s.1.card + 1 := card_insert_of_notMem hp2
    have hpow : 0 ≤ b₁ ^ (insert p.2 s.1).card := pow_nonneg (by linarith) _
    have hH' := hH t (insert p.2 s.1)
    have hH0 : 0 ≤ C₁ * b₁ ^ (insert p.2 s.1).card := mul_nonneg hC₁ hpow
    by_cases hL : Linked G κ p.1 p.2 ∧ ¬ Act G κ K (insert p.2 s.1)
    · rw [ite_eq_left hL]
      by_cases hk : (insert p.2 s.1).card = K
      · have hs2 : (if Linked G κ p.1 p.2 ∧ (insert p.2 s.1).card = K then b₁ ^ (insert p.2 s.1).card else 0) =
            b₁ ^ (insert p.2 s.1).card := ite_eq_left ⟨hL.1, hk⟩
        rw [hs2, mul_add]
        have : 0 ≤ C₁ * ((if κ = c then (0 : ℝ) else 1) * (if insert p.2 s.1 ∈ classes G κ ∧
            (insert p.2 s.1).card ≤ K then b₁ ^ (insert p.2 s.1).card else 0)) := by
          split_ifs <;> simp [hH0]
        linarith
      · have hlt : (insert p.2 s.1).card < K := by omega
        have hsub : insert p.2 s.1 ⊆ cls G κ z := by
          refine insert_subset ?_ hz.1
          exact mem_cls.2 ((linked_equivalence G κ).trans (mem_cls.1 (hz.1 hp1)) hL.1)
        have heq : insert p.2 s.1 = cls G κ z := by
          by_contra hne'
          exact hL.2 ⟨insert_nonempty _ _, hlt, z, lt_of_le_of_ne hsub hne'⟩
        have hκ : κ ≠ c := by
          rintro rfl
          have h := hgeo.Kn
          rw [heq, cls_eq_univ hgeo.cut, card_univ, Fintype.card_fin] at hlt
          omega
        rw [ite_eq_right hκ, ite_eq_left ⟨heq ▸ cls_mem_classes κ z, hlt.le⟩, ite_eq_right (fun h => hk h.2)]
        linarith
    · rw [ite_eq_right hL]
      refine mul_nonneg hC₁ ?_
      split_ifs <;> simp [hpow]
  have h := mul_le_mul_of_nonneg_left (sum_le_sum key) hc0
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter, ← sum_filter] at h
  rw [stopS, stopClass, stopSize]
  refine h.trans (le_of_eq ?_)
  ring

/-- The stops in (E1), summed over all starts, are at most a constant times `κ · phi`. -/
theorem stop_total (hd : d.Valid) {g β b₁ mu : ℝ} (C₁ : ℝ) (hg : 0 < g) (hg1 : g < 1) (hb₁ : 1 ≤ b₁) (hβ : b₁ < β)
    (hmu0 : 0 < mu) (hmu : mu ≤ min (g / 2) ((1 - √d.lam) / 2)) : ∃ Cs : ℝ, 0 ≤ Cs ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (Y : DecayData d G) {c K J TB : ℕ} {C₂ : ℝ}
      {eps : ℕ → ℝ} {epsK : ℝ} {b : ℕ → Fin n → ℝ} (_ : WeightHyp Y c K J TB g β b₁ C₁ C₂ eps epsK b),
      Geo d G c K → (G.edgeFinset.card : ℝ) * (b₁ / β) ^ K ≤ 1 →
      ∀ κ : ℕ, c ≤ κ → ∀ t m,
        LS Y.B κ K mu (stopS Y κ K t) m ≤ Cs * (κ * phi G c κ K (b₁ / β)) := by
  obtain ⟨Ca, hCa, ha⟩ := stop_class_load_le hd hg hg1 hb₁ hβ hmu0 hmu
  obtain ⟨Cb, hCb, hb⟩ := stop_size_load_le hd hg hg1 hb₁ hβ hmu0 hmu
  refine ⟨|C₁| * (Ca + Cb), by positivity, ?_⟩
  intro n G _ Y c K J TB C₂ eps epsK b hW hgeo hEK κ hκ t m
  have hH : ∀ t A, Y.H t A ≤ |C₁| * b₁ ^ A.card := fun t A =>
    (hW.H_geom t A).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _))
  have h1 := LS_mono hd hgeo.E_pos Y.B hmu0.le
    (fun s hs => stopS_le hd Y (κ := κ) hgeo hb₁ (abs_nonneg C₁) hH t hs) m
  rw [LS_const_mul, LS_add, LS_const_mul] at h1
  have h2 := ha Y.B hW.weight_const hgeo κ hκ m
  have h3 := hb Y.B hW.weight_const hgeo κ hκ m
  have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast hgeo.c1.trans hκ
  have hρ : 0 ≤ (b₁ / β) ^ K := pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [add_mul]
  unfold phi
  split_ifs with hc
  · have h4 : (G.edgeFinset.card : ℝ) * (b₁ / β) ^ K ≤ κ * ((n : ℝ) ^ 2 * (b₁ / β) ^ K) := by
      calc _ ≤ (n : ℝ) ^ 2 * (b₁ / β) ^ K := mul_le_mul_of_nonneg_right E_le_sq hρ
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hκ1
    have h5 := mul_le_mul_of_nonneg_left h4 hCb
    have h6 : 0 ≤ Ca * (κ * ((n : ℝ) ^ 2 * (b₁ / β) ^ K)) := by positivity
    linarith
  · have hr : (1 : ℝ) ≤ (classes G κ).card := by exact_mod_cast hgeo.classes_pos κ
    have h4 : ((classes G κ).card : ℝ) ≤ κ * (classes G κ).card := le_mul_of_one_le_left (by linarith) hκ1
    have h5 := mul_le_mul_of_nonneg_left h4 hCa
    have h6 := mul_le_mul_of_nonneg_left (hEK.trans (hr.trans h4)) hCb
    linarith

/-- Arithmetic for `LS_shift`: solve `L = Z + (1 + x) Q` for an upper bound on `Q`. -/
theorem shift_arith {x L Z Q : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (h : L = Z + (1 + x) * Q) : Q ≤ (1 - x / 2) * L - Z / 2 := by
  have h1 : 0 ≤ L * (x * (1 - x)) := mul_nonneg hL (mul_nonneg hx0 (by linarith))
  have h2 : 0 ≤ Z * (1 - x) := mul_nonneg hZ (by linarith)
  have h3 : (1 + x) * Q ≤ (1 + x) * ((1 - x / 2) * L - Z / 2) := by linarith
  exact le_of_mul_le_mul_left h3 (by linarith)

/-- The choice of the constants `tau`, `c₃`, `C₆` of `potential_step`, and the final inequality for real numbers. -/
theorem step_arith {S ma h cD mu Ce C₂ C₃ : ℝ} (hS : 0 ≤ S) (hma : 0 ≤ ma) (hh : 0 ≤ h) (hSh : S * h ≤ 1 / 4)
    (hcD : 0 < cD) (hmu : 0 < mu) (hmu1 : mu ≤ 1) (hCe : 0 ≤ Ce) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    ∃ tau c₃ C₆ : ℝ, 0 < tau ∧ 0 < c₃ ∧ c₃ < 1 ∧ 0 < C₆ ∧
      ∀ E κ L L' Z Q X I y y' φ : ℝ, 0 < E → 0 ≤ κ → κ ≤ E → 0 ≤ L → 0 ≤ Z → 0 ≤ X → 0 ≤ φ →
        L = Z + (1 + mu * κ / E) * Q → L' ≤ Q + Ce * (κ * φ) + S * I →
        I ≤ ma * X + h * Z + C₂ * (κ * φ) → y' ≤ y - X / E → κ * y ≤ 2 * cD * (I + C₃ * (κ * φ)) →
        y' + tau * (L' / E) ≤ (1 - c₃ * κ / E) * (y + tau * (L / E)) + c₃ * C₆ * (κ / E) * φ := by
  set tau := 1 / (2 * (S * ma + 1)) with htau
  have hSma : 0 ≤ S * ma := mul_nonneg hS hma
  have ht0 : 0 < tau := by positivity
  have ht1 : tau * (S * ma) ≤ 1 / 2 := by
    rw [htau, one_div, inv_mul_le_iff₀ (by positivity)]; linarith
  set c₃ := min (min (mu / 2) (1 / 2)) (min (1 / (2 * (2 * cD * ma + 1))) (tau / (4 * (2 * cD * h + 1)))) with hc₃
  have hp1 : 0 < 2 * cD * ma + 1 := by positivity
  have hp2 : 0 < 2 * cD * h + 1 := by positivity
  have hc0 : 0 < c₃ := by
    rw [hc₃]; refine lt_min (lt_min (by linarith) (by norm_num)) (lt_min (by positivity) (by positivity))
  have hc1 : c₃ ≤ mu / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c₃ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c₃ * (2 * cD * ma) ≤ 1 / 2 := by
    have h1 : c₃ ≤ 1 / (2 * (2 * cD * ma + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hc4 : c₃ * (2 * cD * h) ≤ tau / 4 := by
    have h1 : c₃ ≤ tau / (4 * (2 * cD * h + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set C₆ := tau * (Ce + S * C₂) / c₃ + 2 * cD * (C₂ + C₃) + 1 with hC₆
  have hC6 : c₃ * C₆ = tau * (Ce + S * C₂) + c₃ * (2 * cD * (C₂ + C₃)) + c₃ := by
    rw [hC₆]; field_simp
  refine ⟨tau, c₃, C₆, ht0, hc0, by linarith, by positivity, ?_⟩
  intro E κ L L' Z Q X I y y' φ hE hκ hκE hL hZ hX hφ hLQ hL' hI hy' hy
  have hx0 : 0 ≤ mu * κ / E := by positivity
  have hx1 : mu * κ / E ≤ 1 := by
    rw [div_le_one hE]; exact (mul_le_mul_of_nonneg_right hmu1 hκ).trans (by linarith)
  have hQ := shift_arith hx0 hx1 hZ hL hLQ
  set P := κ * φ with hP
  have hP0 : 0 ≤ P := mul_nonneg hκ hφ
  -- the potential
  have h1 : S * I ≤ S * ma * X + Z / 4 + S * C₂ * P := by
    have a := mul_le_mul_of_nonneg_left hI hS
    have b := mul_le_mul_of_nonneg_right hSh hZ
    linarith
  have h2 : tau * L' ≤ tau * (1 - mu * κ / E / 2) * L - tau * Z / 4 + X / 2 + tau * (Ce + S * C₂) * P := by
    have a : L' ≤ (1 - mu * κ / E / 2) * L - Z / 4 + S * ma * X + (Ce + S * C₂) * P := by linarith
    have b := mul_le_mul_of_nonneg_left a ht0.le
    have e := mul_le_mul_of_nonneg_right ht1 hX
    linarith
  -- the global entropy
  have h3 : c₃ * (κ * y) ≤ X / 2 + tau * Z / 4 + c₃ * (2 * cD * (C₂ + C₃)) * P := by
    have a : κ * y ≤ 2 * cD * ma * X + 2 * cD * h * Z + 2 * cD * (C₂ + C₃) * P := by
      have := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ 2 * cD)
      linarith
    have b := mul_le_mul_of_nonneg_left a hc0.le
    have e := mul_le_mul_of_nonneg_right hc3 hX
    have f := mul_le_mul_of_nonneg_right hc4 hZ
    linarith
  have h4 : c₃ * κ / E * (tau * L) ≤ mu * κ / E / 2 * (tau * L) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right hc1 (div_nonneg hκ hE.le)
    calc _ = c₃ * (κ / E) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h5 : 0 ≤ c₃ * P := by positivity
  have h6 : E * y' ≤ E * y - X := by
    have := mul_le_mul_of_nonneg_left hy' hE.le
    have e : E * (y - X / E) = E * y - X := by field_simp
    linarith
  have h7 : E * y' + tau * L' ≤ E * y - c₃ * (κ * y) + tau * L - c₃ * κ / E * (tau * L) + c₃ * C₆ * P := by
    rw [hC6]; linarith
  have e1 : y' + tau * (L' / E) = (E * y' + tau * L') / E := by field_simp
  have e2 : (1 - c₃ * κ / E) * (y + tau * (L / E)) + c₃ * C₆ * (κ / E) * φ =
      (E * y - c₃ * (κ * y) + tau * L - c₃ * κ / E * (tau * L) + c₃ * C₆ * P) / E := by
    rw [hP]; field_simp; ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right h7 hE.le

/-- The constant `srcC` is nonnegative. -/
theorem srcC_nonneg (hd : d.Valid) : 0 ≤ srcC d := by
  have h1 : 0 < 1 - d.lam := by linarith [hd.lam_lt]
  have h2 := sqrt_lam_lt hd
  have h0 : 0 ≤ countConst d.lam := by unfold countConst; positivity
  exact mul_nonneg (by positivity) (mul_nonneg hd.nonneg.1 hd.nonneg.2.1.le)

/-- **One gate decreases the potential.** With `m` remaining gates at cut level `κ`, the potential `y + tau · DD`
decreases by the factor `1 - c₃ κ/E`, up to an error proportional to `κ/E` times the number of classes. At the
minimum cut `κ = c` the error is `n² (b₁/β)^K` in place of the number of classes. The constants do not depend on the
graph. -/
theorem potential_step (hd : d.Valid) {g β b₁ C₁ C₂ mu : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb₁ : 1 ≤ b₁) (hβ : b₁ < β)
    (hmu0 : 0 < mu) (hmu : mu ≤ min (g / 2) ((1 - √d.lam) / 2)) :
    ∃ tau c₃ C₆ : ℝ, 0 < tau ∧ 0 < c₃ ∧ c₃ < 1 ∧ 0 < C₆ ∧
      ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (Y : DecayData d G) {c K J TB : ℕ}
        {eps : ℕ → ℝ} {epsK : ℝ} {b : ℕ → Fin n → ℝ} (_ : WeightHyp Y c K J TB g β b₁ C₁ C₂ eps epsK b),
        G.Connected → 2 ≤ n → d.a < K → K < n → 1 ≤ c →
        (∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) →
        (G.edgeFinset.card : ℝ) * (b₁ / β) ^ K ≤ 1 →
        ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card → ∀ t m, TB ≤ t →
          Y.y (t + 1) + tau * DD Y κ K mu (t + 1) m ≤
            (1 - c₃ * κ / G.edgeFinset.card) * (Y.y t + tau * DD Y κ K mu t (m + 1)) +
              c₃ * C₆ * (κ / G.edgeFinset.card) *
                (if κ = c then (n : ℝ) ^ 2 * (b₁ / β) ^ K else (classes G κ).card) := by
  classical
  obtain ⟨Cx, hCx, hx⟩ := exit_total (C₂ := C₂) hd hg hg1 hb₁ hβ hmu0 hmu
  obtain ⟨Cs, hCs, hs⟩ := stop_total hd C₁ hg hg1 hb₁ hβ hmu0 hmu
  obtain ⟨-, hD, -, -, hj0, ha', hh0, -⟩ := hd.nonneg
  have hmug : mu ≤ g / 2 := hmu.trans (min_le_left _ _)
  obtain ⟨tau, c₃, C₆, ht, hc0, hc1, hC6, harith⟩ := step_arith (S := srcC d) (ma := d.mult * d.a') (h := d.h)
    (cD := d.cD) (mu := mu) (Ce := Cx + Cs) (C₂ := d.jmax * (d.mult + d.a ^ 2)) (C₃ := d.jmax)
    (srcC_nonneg hd) (by positivity) hh0 hd.small hD hmu0 (by linarith) (by positivity) (by positivity) hj0
  refine ⟨tau, c₃, C₆, ht, hc0, hc1, hC6, ?_⟩
  intro n G _ Y c K J TB eps epsK b hW hconn hn haK hKn hc hcut hEK κ hκ hκE t m htB
  have hgeo : Geo d G c K := ⟨hconn, hn, haK, hKn, hc, hcut⟩
  have hE := hgeo.E_pos
  have hρ : 0 ≤ b₁ / β := div_nonneg (by linarith) (by linarith)
  have hφ : phi0 G c κ ≤ phi G c κ K (b₁ / β) := phi0_le_phi c κ K hρ
  have hφ0 : 0 ≤ phi G c κ K (b₁ / β) := (phi0_nonneg c κ).trans hφ
  have hκφ : (κ : ℝ) * phi0 G c κ ≤ κ * phi G c κ K (b₁ / β) := mul_le_mul_of_nonneg_left hφ (by positivity)
  rw [DD_eq, DD_eq]
  have h1 := LS_mono hd hE Y.B hmu0.le (fun s hs => H_split Y t (κ := κ) (K := K) hs hd) m
  rw [LS_add, LS_add, LS_add] at h1
  have h2 := hx Y hW hgeo κ hκ hκE t m htB
  have h3 := hs Y hW hgeo hEK κ hκ t m
  have h4 := src_load_le hd Y hgeo hκ hκE hmu0.le (hmu.trans (min_le_right _ _)) t m
  have h5 := static_a hd Y hgeo hκ t
  have h6 := static_b hd Y hgeo hκ t
  have h7 := Y.y_step t
  rw [one_div, inv_mul_eq_div] at h7
  have h8 := LS_shift Y.B κ K mu (fun s => Y.H t s.1) m
  refine harith _ κ _ _ (∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (Y.B.A f)), Y.H t (Y.B.A f)) _
    (∑ z ∈ G.edgeFinset, Y.dd t z) (∑ z ∈ G.edgeFinset, Y.jj t z) _ _ _ hE (by positivity) (by exact_mod_cast hκE)
    (LS_nonneg hd hE Y.B hmu0.le (fun s _ => Y.H_nonneg t s.1) _) (sum_nonneg fun f _ => Y.H_nonneg t _)
    (sum_nonneg fun z _ => Y.dd_nonneg t z) hφ0 h8 ?_ ?_ h7 ?_
  · have := mul_le_mul_of_nonneg_left hκφ hCx
    change _ ≤ _ + _ * (_ * phi G c κ K (b₁ / β)) + _
    linarith
  · have := mul_le_mul_of_nonneg_left hκφ (by positivity : 0 ≤ d.jmax * ((d.mult : ℝ) + d.a ^ 2))
    exact h5.trans (add_le_add le_rfl this)
  · refine h6.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
    exact mul_le_mul_of_nonneg_left hκφ hj0

end StrongKDesign.ScaleChain

import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.ChangeOfScale
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.LevelBlocks
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Loads

/-!
# One gate, and one change of the cut level, for the potential with blocks of trees

The potential of level `l` is `y + stepTau · WDD`, where `WDD` runs over the family `levFam Y.B Wl l`: the blocks of all
edges and the blocks cut out of trees at the levels up to `l`.

## Main results

* `level_arith`: the inequality for real numbers behind one gate.
* `level_step`: one gate multiplies the potential by `1 - stepRate κ/E`, up to an error proportional to the number of
  classes. The rate is of order `1/(k log 2k)`.
* `level_change`: passing from level `l` at cut level `κ` to level `l + 1` at `2 κ` costs a factor two and `changeC`
  times the number of classes.
* `level_crude`: `WDD ≤ crudeC n²`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

/-- **The inequality for real numbers behind one gate.** `L`, `L'` are the operator sums before and after the gate, `Z₁`
and `Z₂` the Bell defects of the blocks of the edges and of the trees, `X` the gate entropies, `I` the edge entropies.
-/
theorem level_arith {S m₀ a' h mu Ce Ca C₃ : ℝ} (hS : 1 ≤ S) (hm₀ : 1 ≤ m₀) (ha' : 1 ≤ a') (hh : 0 ≤ h)
    (hSh : S * m₀ * h ≤ 1 / 4) (hSh1 : S * h ≤ 1 / 4) (hmu : 0 < mu) (hmu1 : mu ≤ 1) (hCe : 0 ≤ Ce) (hCa : 0 ≤ Ca)
    (hC₃ : 0 ≤ C₃) {tau c₃ C₆ : ℝ} (htau : tau = 1 / (2 * S * m₀ * a')) (hc₃ : c₃ = min (mu / 2) (1 / (32 * a')))
    (hC₆ : C₆ = tau * (Ce + S * Ca) / c₃ + C₃ + 1) {E κ L L' Z Z₁ Z₂ Q X I y y' φ : ℝ} (hE : 0 < E) (hκ : 0 ≤ κ)
    (hκE : κ ≤ E) (hL : 0 ≤ L) (hZ₁ : 0 ≤ Z₁) (hZ₂ : 0 ≤ Z₂) (hZ : Z₁ + Z₂ ≤ Z) (hX : 0 ≤ X) (hφ : 0 ≤ φ)
    (hLQ : L = Z + (1 + mu * κ / E) * Q) (hL' : L' ≤ Q + Ce * (κ * φ) + S * I)
    (hI : I ≤ m₀ * a' * X + h * Z₁ + Ca * (κ * φ)) (hy' : y' ≤ y - X / E)
    (hy : κ * y ≤ 16 * a' * X + 2 * h * Z₂ + C₃ * (κ * φ)) :
    y' + tau * (L' / E) ≤ (1 - c₃ * κ / E) * (y + tau * (L / E)) + c₃ * C₆ * (κ / E) * φ := by
  have hS0 : 0 < S := by linarith
  have hm0 : 0 < m₀ := by linarith
  have ha0 : 0 < a' := by linarith
  have hP0 : 0 < S * m₀ * a' := by positivity
  have ht0 : 0 < tau := by rw [htau]; positivity
  have ht1 : tau * (S * m₀ * a') = 1 / 2 := by
    rw [htau, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  have hc0 : 0 < c₃ := by
    rw [hc₃]; exact lt_min (by linarith) (by positivity)
  have hc1 : c₃ ≤ mu / 2 := by
    rw [hc₃]; exact min_le_left _ _
  have hc2 : c₃ * (32 * a') ≤ 1 := by
    have h1 : c₃ ≤ 1 / (32 * a') := by
      rw [hc₃]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  have hc3 : c₃ * (16 * a') ≤ 1 / 2 := by linarith
  have hc4 : c₃ * (2 * h) ≤ tau / 4 := by
    refine le_of_mul_le_mul_right ?_ hP0
    have e1 : c₃ * a' ≤ 1 / 32 := by linarith
    have e2 : c₃ * a' * (S * m₀ * h) ≤ 1 / 32 * (1 / 4) :=
      mul_le_mul e1 hSh (by positivity) (by norm_num)
    have e3 : c₃ * (2 * h) * (S * m₀ * a') = 2 * (c₃ * a' * (S * m₀ * h)) := by ring
    have e4 : tau / 4 * (S * m₀ * a') = 1 / 8 := by linarith
    rw [e3, e4]
    linarith
  have hC6 : c₃ * C₆ = tau * (Ce + S * Ca) + c₃ * C₃ + c₃ := by
    have e : c₃ * (tau * (Ce + S * Ca) / c₃) = tau * (Ce + S * Ca) := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc0.ne']
    rw [hC₆, mul_add, mul_add, e, mul_one]
  have _hC₆0 : 0 ≤ C₆ := by rw [hC₆]; positivity
  have hx0 : 0 ≤ mu * κ / E := by positivity
  have hx1 : mu * κ / E ≤ 1 := by
    rw [div_le_one hE]; exact (mul_le_mul_of_nonneg_right hmu1 hκ).trans (by linarith)
  have hQ := shift_arith hx0 hx1 ((add_nonneg hZ₁ hZ₂).trans hZ) hL hLQ
  have hP : 0 ≤ κ * φ := mul_nonneg hκ hφ
  -- the operator sum
  have h1 : S * I ≤ S * m₀ * a' * X + Z₁ / 4 + S * Ca * (κ * φ) := by
    have a := mul_le_mul_of_nonneg_left hI hS0.le
    have b := mul_le_mul_of_nonneg_right hSh1 hZ₁
    linarith only [a, b]
  have h2 : tau * L' ≤ tau * (1 - mu * κ / E / 2) * L - tau * Z₂ / 2 + X / 2 +
      tau * (Ce + S * Ca) * (κ * φ) := by
    have a : L' ≤ (1 - mu * κ / E / 2) * L - Z₂ / 2 + S * m₀ * a' * X +
        (Ce + S * Ca) * (κ * φ) := by linarith only [hL', h1, hQ, hZ, hZ₁]
    have b := mul_le_mul_of_nonneg_left a ht0.le
    have e : tau * (S * m₀ * a') * X = X / 2 := by rw [ht1]; ring
    linarith only [b, e]
  -- the global entropy
  have h3 : c₃ * (κ * y) ≤ X / 2 + tau * Z₂ / 4 + c₃ * C₃ * (κ * φ) := by
    have b := mul_le_mul_of_nonneg_left hy hc0.le
    have e := mul_le_mul_of_nonneg_right hc3 hX
    have f := mul_le_mul_of_nonneg_right hc4 hZ₂
    linarith only [b, e, f]
  have h4 : c₃ * κ / E * (tau * L) ≤ mu * κ / E / 2 * (tau * L) := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg ht0.le hL)
    have := mul_le_mul_of_nonneg_right hc1 (div_nonneg hκ hE.le)
    calc _ = c₃ * (κ / E) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h5 : 0 ≤ c₃ * (κ * φ) := mul_nonneg hc0.le hP
  have h5' : 0 ≤ tau * Z₂ := mul_nonneg ht0.le hZ₂
  have h6 : E * y' ≤ E * y - X := by
    have := mul_le_mul_of_nonneg_left hy' hE.le
    have e : E * (y - X / E) = E * y - X := by field_simp
    linarith only [this, e]
  have h7 : E * y' + tau * L' ≤ E * y - c₃ * (κ * y) + tau * L - c₃ * κ / E * (tau * L) +
      c₃ * C₆ * (κ * φ) := by
    rw [hC6]
    linarith only [h2, h3, h4, h5, h5', h6]
  have e1 : y' + tau * (L' / E) = (E * y' + tau * L') / E := by field_simp
  have e2 : (1 - c₃ * κ / E) * (y + tau * (L / E)) + c₃ * C₆ * (κ / E) * φ =
      (E * y - c₃ * (κ * y) + tau * L - c₃ * κ / E * (tau * L) + c₃ * C₆ * (κ * φ)) / E := by
    field_simp
    ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right h7 hE.le

/-! ## Signs of the constants -/

section Signs

variable {d : DC} {β b₁ : ℝ}

private theorem llLevelStep_one_le_β (hd : d.Valid) (hr : Room d β b₁) : 1 ≤ β :=
  ((hr.one_lt_b₁ hd).trans hr.lt).le

private theorem llLevelStep_gapG_lt (hd : d.Valid) (hr : Room d β b₁) : gapG d β < 1 := by
  have h1 : 0 < β := zero_lt_one.trans_le (llLevelStep_one_le_β hd hr)
  have h2 := hd.lam_pos
  have h3 : 0 ≤ d.lam / 2 * (β + 1 / β) := by positivity
  unfold gapG
  linarith

private theorem llLevelStep_gapMu_le (d : DC) (β : ℝ) : gapMu d β ≤ gapG d β / 2 := by
  unfold gapMu
  exact min_le_left _ _

private theorem llLevelStep_gapMu_le_one (hd : d.Valid) (hr : Room d β b₁) : gapMu d β ≤ 1 := by
  have h1 := llLevelStep_gapMu_le d β
  have h2 := llLevelStep_gapG_lt hd hr
  linarith

private theorem llLevelStep_geomC_nonneg (hd : d.Valid) (hr : Room d β b₁) : 0 ≤ geomC d b₁ := by
  have h0 : 0 < b₁ := zero_lt_one.trans (hr.one_lt_b₁ hd)
  have h1 : d.b₀ / b₁ < 1 := (div_lt_one h0).2 hr.b₀_lt
  have h2 : 0 ≤ (1 - d.b₀ / b₁)⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨-, -, -, hcH, -, -, -, hC0⟩ := hd.nonneg
  have h3 : 0 ≤ d.C₀ * (1 - d.b₀ / b₁)⁻¹ := mul_nonneg (zero_le_one.trans hC0) h2
  unfold geomC
  exact mul_nonneg hcH (by linarith)

private theorem llLevelStep_sizeC_nonneg (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ sizeC d β b₁ := by
  have hβ := llLevelStep_one_le_β hd hr
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have h0 : 0 < β - b₁ := sub_pos.2 hr.lt
  obtain ⟨-, -, -, hcH, -, -, -, hC0⟩ := hd.nonneg
  have h1 : 0 ≤ (β + 1 / β) / (β - b₁) := div_nonneg (by positivity) h0.le
  have h2 : 0 ≤ d.C₀ * (1 + (β + 1 / β) / (β - b₁)) :=
    mul_nonneg (zero_le_one.trans hC0) (add_nonneg zero_le_one h1)
  have h3 : 0 ≤ d.cH * (d.C₀ * (1 + (β + 1 / β) / (β - b₁)) + 1) :=
    mul_nonneg hcH (add_nonneg h2 zero_le_one)
  have h4 : 1 / β ≤ 1 := (div_le_one hβ0).2 hβ
  have h5 : 0 ≤ Fb β := by
    unfold Fb
    linarith
  unfold sizeC
  exact add_nonneg (add_nonneg h3 (mul_nonneg zero_le_two h5)) hβ0.le

private theorem llLevelStep_wSiteC_nonneg (hd : d.Valid) : 0 ≤ wSiteC d := by
  have h1 : 0 < 1 - d.lam := by linarith [hd.lam_lt]
  have h2 := sqrt_lam_lt hd
  unfold wSiteC famLoad
  positivity

private theorem llLevelStep_exitC_nonneg (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ exitC d β b₁ := by
  obtain ⟨hcS, -, hcI, -⟩ := hd.nonneg
  have h1 := llLevelStep_sizeC_nonneg hd hr
  have h2 : 0 < β := zero_lt_one.trans_le (llLevelStep_one_le_β hd hr)
  have h3 := hd.lam_pos
  unfold exitC
  positivity

private theorem llLevelStep_exitLoadC_nonneg (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ exitLoadC d β b₁ := by
  have h1 := llLevelStep_sizeC_nonneg hd hr
  have h2 : 0 < β := zero_lt_one.trans_le (llLevelStep_one_le_β hd hr)
  have h3 := hr.gapG_pos
  have h4 := llLevelStep_wSiteC_nonneg hd
  unfold exitLoadC famLoad
  positivity

private theorem llLevelStep_stopClassC_nonneg (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ stopClassC d β b₁ := by
  have h2 : 0 < β := zero_lt_one.trans_le (llLevelStep_one_le_β hd hr)
  have h3 : 0 ≤ 4 / (1 - b₁ / β) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  unfold stopClassC famLoad
  exact mul_nonneg (mul_nonneg h3 (by positivity)) (by positivity)

private theorem llLevelStep_stopSizeC_nonneg (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ stopSizeC d β := by
  have h2 : 0 < β := zero_lt_one.trans_le (llLevelStep_one_le_β hd hr)
  unfold stopSizeC famLoad
  positivity

private theorem llLevelStep_errC_nonneg (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ errC d β b₁ := by
  unfold errC
  exact add_nonneg
    (mul_nonneg (llLevelStep_exitC_nonneg hd hr) (llLevelStep_exitLoadC_nonneg hd hr))
    (mul_nonneg (llLevelStep_geomC_nonneg hd hr)
      (add_nonneg (llLevelStep_stopClassC_nonneg hd hr) (llLevelStep_stopSizeC_nonneg hd hr)))

private theorem llLevelStep_geom_ratio_nonneg (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ 2 * geomC d b₁ / gapG d β :=
  div_nonneg (mul_nonneg zero_le_two (llLevelStep_geomC_nonneg hd hr)) hr.gapG_pos.le

private theorem llLevelStep_le_levC (d : DC) (β b₁ : ℝ) :
    2 * geomC d b₁ / gapG d β ≤ levC d β b₁ ∧ 2 * sizeC d β b₁ / gapG d β ≤ levC d β b₁ := by
  unfold levC
  exact ⟨le_max_left _ _, le_max_right _ _⟩

private theorem llLevelStep_levC_nonneg (hd : d.Valid) (hr : Room d β b₁) : 0 ≤ levC d β b₁ :=
  (llLevelStep_geom_ratio_nonneg hd hr).trans (llLevelStep_le_levC d β b₁).1

end Signs

/-! ## The operator sum from one start -/

section OneStart

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {β b₁ : ℝ}
  {c K J TB : ℕ} {Y : DecayData d G} {eps : ℕ → ℝ} {epsK : ℝ} {b : ℕ → Fin n → ℝ}

/-- The operator sum of the Bell defects from one active set, at all times. -/
private theorem llLevelStep_geom (hd : d.Valid) (hr : Room d β b₁)
    (hW : WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b)
    (hg : Geo d G c K) {κ : ℕ} (hκ : c ≤ κ) (t m : ℕ) {s : State (Fin n)}
    (hs : Act G κ K s.1) :
    gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun s => Y.H t s.1) m s ≤
      2 * geomC d b₁ / gapG d β * (G.edgeFinset.card / κ) * b₁ ^ s.1.card := by
  have hb₁ : 1 ≤ b₁ := (hr.one_lt_b₁ hd).le
  have hmu0 := hr.gapMu_pos hd
  have h1 := (stop_const_le hd hr.gapG_pos (llLevelStep_gapG_lt hd hr) hb₁ hr.lt.le hmu0
    (llLevelStep_gapMu_le d β) hW.weight_const hg hκ m hs).1
  have h2 : gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun s => Y.H t s.1) m s ≤
      gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun s => geomC d b₁ * b₁ ^ s.1.card) m s :=
    gLev_mono hd.lam_pos.le hg.E_pos hmu0.le bd_le_E (stepInv_act κ K)
      (fun u _ => hW.H_geom t u.1) m hs
  have h3 : gLev G κ K d.lam G.edgeFinset.card (gapMu d β)
      (fun s => geomC d b₁ * b₁ ^ s.1.card) m s =
      geomC d b₁ * gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun s => b₁ ^ s.1.card) m s :=
    gLev_const_mul _ _ _ _
  rw [h3] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left h1 (llLevelStep_geomC_nonneg hd hr)).trans
    (le_of_eq ?_))
  rw [mul_div_mul_comm]
  ring

/-- The operator sum of the Bell defects from one active set, after the time `TB`. -/
private theorem llLevelStep_R (hd : d.Valid) (hr : Room d β b₁)
    (hW : WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b)
    (hg : Geo d G c K) {κ : ℕ} (hκ : c ≤ κ) {t : ℕ} (ht : TB ≤ t) (m : ℕ) {s : State (Fin n)}
    (hs : Act G κ K s.1) :
    gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun s => Y.H t s.1) m s ≤
      2 * sizeC d β b₁ / gapG d β * (G.edgeFinset.card / κ) * Rw J eps epsK b s.1 := by
  have hE := hg.E_pos
  have hmu0 := hr.gapMu_pos hd
  have hmug := llLevelStep_gapMu_le d β
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * G.edgeFinset.card / (gapG d β * κ) := ⟨_, rfl⟩
  have hone : gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun _ => 1) m s ≤ Q := by
    have h := (stop_const_le (x := 1) hd hr.gapG_pos (llLevelStep_gapG_lt hd hr) le_rfl
      (llLevelStep_one_le_β hd hr) hmu0 hmug hW.weight_const hg hκ m hs).1
    simp only [one_pow, mul_one] at h
    rw [hQ]
    exact h
  have hw : ∀ j ≤ J, gLev G κ K d.lam G.edgeFinset.card (gapMu d β)
      (fun u => prodW (b j) u.1) m s ≤ Q * prodW (b j) s.1 := by
    intro j hj
    rw [hQ]
    exact (stop_sum_le hd.lam_pos.le hE (hg.c1.trans hκ) hr.gapG_pos bd_le_E hmu0.le hmug
      (fun x => zero_lt_one.trans_le (hW.b_mem j x).1)
      (fun A hA => hW.weight j hj A hA.1 hA.2.1.le) m hs).1
  have h2 : gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun s => Y.H t s.1) m s ≤
      gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun u => sizeC d β b₁ *
        ((1 + ∑ j ∈ range J, eps j * prodW (b (j + 1)) u.1) + epsK * prodW (b J) u.1)) m s :=
    gLev_mono hd.lam_pos.le hE hmu0.le bd_le_E (stepInv_act κ K)
      (fun u hu => hW.H_le_R t ht u.1 hu.1 hu.2.1.le) m hs
  refine h2.trans ?_
  rw [gLev_const_mul, gLev_add, gLev_add, gLev_sum]
  simp only [gLev_const_mul]
  have h3 : ∑ j ∈ range J, eps j * gLev G κ K d.lam G.edgeFinset.card (gapMu d β)
      (fun u => prodW (b (j + 1)) u.1) m s ≤
      Q * ∑ j ∈ range J, eps j * prodW (b (j + 1)) s.1 := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have := mul_le_mul_of_nonneg_left (hw (j + 1) (mem_range.1 hj)) (hW.eps_nonneg.1 j)
    linarith only [this]
  have h4 := mul_le_mul_of_nonneg_left (hw J le_rfl) hW.eps_nonneg.2
  have e : 2 * sizeC d β b₁ / gapG d β * (G.edgeFinset.card / κ) * Rw J eps epsK b s.1 =
      sizeC d β b₁ * (Q * Rw J eps epsK b s.1) := by
    rw [hQ, mul_div_mul_comm]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (llLevelStep_sizeC_nonneg hd hr)
  unfold Rw
  linarith only [hone, h3, h4]

/-- Both bounds of the operator sum from one active set, with the constant `levC`. -/
private theorem llLevelStep_lev (hd : d.Valid) (hr : Room d β b₁)
    (hW : WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b)
    (hg : Geo d G c K) {κ : ℕ} (hκ : c ≤ κ) {t : ℕ} (ht : TB ≤ t) (m : ℕ) {s : State (Fin n)}
    (hs : Act G κ K s.1) :
    gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun s => Y.H t s.1) m s ≤
        levC d β b₁ * (G.edgeFinset.card / κ) * Rw J eps epsK b s.1 ∧
      gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun s => Y.H t s.1) m s ≤
        levC d β b₁ * (G.edgeFinset.card / κ) * b₁ ^ s.1.card := by
  have hEκ : (0 : ℝ) ≤ G.edgeFinset.card / κ := by positivity
  have hb0 : 0 ≤ b₁ ^ s.1.card := pow_nonneg (zero_lt_one.trans (hr.one_lt_b₁ hd)).le _
  have hR0 : 0 ≤ Rw J eps epsK b s.1 := zero_le_one.trans (hW.one_le_R s.1)
  obtain ⟨hl1, hl2⟩ := llLevelStep_le_levC d β b₁
  exact ⟨(llLevelStep_R hd hr hW hg hκ ht m hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 hEκ) hR0),
    (llLevelStep_geom hd hr hW hg hκ t m hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl1 hEκ) hb0)⟩

end OneStart

/-! ## Change of the cut level for a fixed family -/

section FixedFamily

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : ℕ} {ℓ : ℝ}

open Classical in
/-- The starts that are active at both levels. -/
private theorem llLevelStep_both (hd : d.Valid) (W : WBlocks G a ℓ) {κ κ' K : ℕ}
    (hE : (0 : ℝ) < G.edgeFinset.card) {mu M β b₁ : ℝ} (hmu0 : 0 ≤ mu) (hM : 0 ≤ M)
    (hb₁ : 0 ≤ b₁) (hβ : 0 ≤ β) {R : Finset (Fin n) → ℝ} (hR0 : ∀ A, 0 ≤ R A)
    {σ F : State (Fin n) → ℝ} (hσ : ∀ u, 0 ≤ σ u) (m : ℕ)
    (hF : ∀ s, Act G κ' K s.1 → F s ≤
      gLev G κ' K d.lam G.edgeFinset.card mu (fun u => σ u + chgO d G κ' K b₁ β M R u) m s) :
    ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i) ∧ Act G κ' K (W.A i)),
        W.w i * F (wstart W i) ≤
      WLS d W κ' K mu σ m +
        (2 * (1 + β) * M * WLS d W κ' K mu
            (fun u => R u.1 * (xc G κ' u.1 / G.edgeFinset.card)) m +
          2 * M * WLS d W κ' K mu (stopClass d G κ' K b₁) m) := by
  have he : WLS d W κ' K mu (fun u => σ u + chgO d G κ' K b₁ β M R u) m =
      WLS d W κ' K mu σ m +
        (2 * (1 + β) * M * WLS d W κ' K mu
            (fun u => R u.1 * (xc G κ' u.1 / G.edgeFinset.card)) m +
          2 * M * WLS d W κ' K mu (stopClass d G κ' K b₁) m) := by
    change WLS d W κ' K mu (fun u => σ u +
      (2 * (1 + β) * M * (R u.1 * (xc G κ' u.1 / G.edgeFinset.card)) +
        2 * M * stopClass d G κ' K b₁ u)) m = _
    rw [WLS_add, WLS_add, WLS_const_mul, WLS_const_mul]
  have h1 : ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i) ∧ Act G κ' K (W.A i)),
        W.w i * F (wstart W i) ≤
      ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i) ∧ Act G κ' K (W.A i)),
        W.w i * gLev G κ' K d.lam G.edgeFinset.card mu
          (fun u => σ u + chgO d G κ' K b₁ β M R u) m (wstart W i) :=
    sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hF (wstart W i) (mem_filter.1 hi).2.2) (W.w_nonneg i)
  have h2 : ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i) ∧ Act G κ' K (W.A i)),
        W.w i * gLev G κ' K d.lam G.edgeFinset.card mu
          (fun u => σ u + chgO d G κ' K b₁ β M R u) m (wstart W i) ≤
      ∑ i ∈ univ.filter (fun i => Act G κ' K (W.A i)),
        W.w i * gLev G κ' K d.lam G.edgeFinset.card mu
          (fun u => σ u + chgO d G κ' K b₁ β M R u) m (wstart W i) := by
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i hi _ => ?_
    · exact mem_filter.2 ⟨mem_univ i, (mem_filter.1 hi).2.2⟩
    · refine mul_nonneg (W.w_nonneg i) ?_
      exact gLev_nonneg hd.lam_pos.le hE hmu0 bd_le_E (stepInv_act κ' K)
        (fun s _ => add_nonneg (hσ s) (chgO_nonneg hd κ' K hM hb₁ hβ hR0 s)) m
        (mem_filter.1 hi).2
  rw [← he]
  exact h1.trans h2

open Classical in
/-- The starts that are active at the lower level only. -/
private theorem llLevelStep_one [Nonempty (Fin n)] (W : WBlocks G a ℓ) (hℓ : 0 ≤ ℓ)
    {κ κ' K : ℕ} (hκ' : 1 ≤ κ') (haK : a < K) {F : State (Fin n) → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hF : ∀ i, Act G κ K (W.A i) → F (wstart W i) ≤ T) :
    ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i) ∧ ¬ Act G κ' K (W.A i)),
        W.w i * F (wstart W i) ≤
      ℓ * (1 + (a : ℝ) ^ 2) * (κ' * (classes G κ').card) * T := by
  have h1 : ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i) ∧ ¬ Act G κ' K (W.A i)),
        W.w i * F (wstart W i) ≤
      (∑ i ∈ univ.filter (fun i => Act G κ K (W.A i) ∧ ¬ Act G κ' K (W.A i)), W.w i) * T := by
    rw [sum_mul]
    exact sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hF i (mem_filter.1 hi).2.1) (W.w_nonneg i)
  have h2 : ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i) ∧ ¬ Act G κ' K (W.A i)), W.w i ≤
      ∑ i ∈ univ.filter (fun i => ¬ Act G κ' K (W.A i)), W.w i :=
    sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_filter.2 ⟨mem_univ i, (mem_filter.1 hi).2.2⟩) fun i _ _ => W.w_nonneg i
  have h3 := W.inactive_weight_le hℓ hκ' haK
  exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) hT)

open Classical in
/-- The starts that are active at level `κ`, split by the activity at level `κ'`. -/
private theorem llLevelStep_split (W : WBlocks G a ℓ) (F : State (Fin n) → ℝ) (κ κ' K : ℕ) :
    ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i) ∧ Act G κ' K (W.A i)),
        W.w i * F (wstart W i) +
      ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i) ∧ ¬ Act G κ' K (W.A i)),
        W.w i * F (wstart W i) =
      ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i)), W.w i * F (wstart W i) := by
  rw [← filter_filter, ← filter_filter, sum_filter_add_sum_filter_not]

variable {β b₁ : ℝ} {c K J TB : ℕ} {Y : DecayData d G} {eps : ℕ → ℝ} {epsK : ℝ}
  {b : ℕ → Fin n → ℝ}

/-- Change of the cut level from `κ` to `2 κ` for one family of blocks. -/
private theorem llLevelStep_change (hd : d.Valid) (hr : Room d β b₁)
    (hW : WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b)
    (hg : Geo d G c K) {κ : ℕ} (hκ : c ≤ κ) (hκE : 2 * κ ≤ G.edgeFinset.card)
    (W : WBlocks G d.a (famLoad d)) {t : ℕ} (ht : TB ≤ t) (m : ℕ) :
    WLS d W κ K (gapMu d β) (fun s => Y.H t s.1) m / G.edgeFinset.card ≤
      WLS d W (2 * κ) K (gapMu d β) (fun s => Y.H t s.1) m / G.edgeFinset.card +
        changeC d β b₁ * (classes G (2 * κ)).card := by
  have hne : Nonempty (Fin n) := hg.conn.nonempty
  have hE := hg.E_pos
  have hmu0 := hr.gapMu_pos hd
  have hβ1 := llLevelStep_one_le_β hd hr
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ1
  have hb0 : 0 ≤ b₁ := (zero_lt_one.trans (hr.one_lt_b₁ hd)).le
  have hc1 := hg.c1
  have hκE' : κ ≤ G.edgeFinset.card := by omega
  have hκ2 : c ≤ 2 * κ := by omega
  have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast hc1.trans hκ
  have hℓ : 0 ≤ famLoad d := add_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hlev := llLevelStep_levC_nonneg hd hr
  have hM0 : 0 ≤ levC d β b₁ * (G.edgeFinset.card / κ) := mul_nonneg hlev (by positivity)
  have hR0 : ∀ A, 0 ≤ Rw J eps epsK b A := fun A => zero_le_one.trans (hW.one_le_R A)
  have hF1 : ∀ m u, Act G κ K u.1 →
      gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun s => Y.H t s.1) m u ≤
        levC d β b₁ * (G.edgeFinset.card / κ) * Rw J eps epsK b u.1 :=
    fun m u hu => (llLevelStep_lev hd hr hW hg hκ ht m hu).1
  have hF2 : ∀ m u, Act G κ K u.1 →
      gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun s => Y.H t s.1) m u ≤
        levC d β b₁ * (G.edgeFinset.card / κ) * b₁ ^ u.1.card :=
    fun m u hu => (llLevelStep_lev hd hr hW hg hκ ht m hu).2
  have hA := llLevelStep_both (κ := κ) (κ' := 2 * κ) (K := K) hd W hE hmu0.le hM0 hb0 hβ0 hR0
    (σ := fun s => Y.H t s.1)
    (F := gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun s => Y.H t s.1) m)
    (fun u => Y.H_nonneg t u.1) m
    (fun s hs => gLev_compare hd (Nat.le_mul_of_pos_left κ two_pos) hκE' hE hmu0.le
      (llLevelStep_gapMu_le_one hd hr) hM0 hb0 hβ0 hR0 hW.R_erase_le (hW.R_insert_le hβ1)
      (fun u => Y.H_nonneg t u.1) hF1 hF2 m hs)
  have hB := llLevelStep_one (κ := κ) (κ' := 2 * κ) (K := K) W hℓ (by omega) hg.aK
    (F := gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun s => Y.H t s.1) m)
    (T := levC d β b₁ * (G.edgeFinset.card / κ) * (4 * β ^ d.a))
    (mul_nonneg hM0 (by positivity))
    (fun i h => (hF1 m (wstart W i) h).trans
      (mul_le_mul_of_nonneg_left (hW.R_le_pow hβ1 (W.card_le i)) hM0))
  have h1 := exitLoad_le hd hr hW hg hκ2 hκE W m
  have h2 := stopClassLoad_le hd hr hW hg hκ2 W m
  have hcast : ((2 * κ : ℕ) : ℝ) = 2 * κ := by norm_num
  rw [hcast] at h1 hB
  have key := change_arith hE hκ1 hlev hβ0 (llLevelStep_stopClassC_nonneg hd hr)
    (Nat.cast_nonneg _) hA h1 h2 hB
  rw [llLevelStep_split W
    (gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun s => Y.H t s.1) m) κ (2 * κ) K] at key
  exact key

/-- The operator sum after one gate: inner operator, exits and stops, and the source. -/
private theorem llLevelStep_oneGate (hd : d.Valid) (hr : Room d β b₁)
    (hW : WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b)
    (hg : Geo d G c K) (hEK : (G.edgeFinset.card : ℝ) * (b₁ / β) ^ K ≤ 1) {κ : ℕ} (hκ : c ≤ κ)
    (hκE : κ ≤ G.edgeFinset.card) (W : WBlocks G d.a (famLoad d)) {t : ℕ} (ht : TB ≤ t)
    (m : ℕ) :
    WLS d W κ K (gapMu d β) (fun s => Y.H (t + 1) s.1) m ≤
      WLS d W κ K (gapMu d β) (QK d G κ K (fun s => Y.H t s.1)) m +
        errC d β b₁ * (κ * phi G c κ K (b₁ / β)) +
        max 1 (wSrcC d) * ∑ z ∈ G.edgeFinset, Y.jj t z := by
  have h1 : WLS d W κ K (gapMu d β) (fun s => Y.H (t + 1) s.1) m ≤
      WLS d W κ K (gapMu d β) (QK d G κ K (fun s => Y.H t s.1)) m +
        (WLS d W κ K (gapMu d β) (exitS Y κ t) m + WLS d W κ K (gapMu d β) (stopS Y κ K t) m +
          WLS d W κ K (gapMu d β) (srcS Y t) m) := by
    have h := WLS_mono hd hg.E_pos W (κ := κ) (K := K) (hr.gapMu_pos hd).le
      (σ := fun s => Y.H (t + 1) s.1)
      (τ := fun s => QK d G κ K (fun u => Y.H t u.1) s +
        (exitS Y κ t s + stopS Y κ K t s + srcS Y t s))
      (fun s hs => H_split Y t hs hd) m
    rw [WLS_add, WLS_add, WLS_add] at h
    exact h
  have h2 := exitTotal_le hd hr hW hg hκ hκE W ht m
  have h3 := stopTotal_le hd hr hW hg hEK hκ W t m
  have h4 : WLS d W κ K (gapMu d β) (srcS Y t) m ≤
      wSrcC d * ∑ z ∈ G.edgeFinset, Y.jj t z := srcTotal_le hd hr hg hκ hκE W t m
  have hβ0 : 0 ≤ β := zero_le_one.trans (llLevelStep_one_le_β hd hr)
  have hb0 : 0 ≤ b₁ := (zero_lt_one.trans (hr.one_lt_b₁ hd)).le
  have hφ : phi0 G c κ ≤ phi G c κ K (b₁ / β) := phi0_le_phi c κ K (div_nonneg hb0 hβ0)
  have h5 : exitC d β b₁ * exitLoadC d β b₁ * (κ * phi0 G c κ) ≤
      exitC d β b₁ * exitLoadC d β b₁ * (κ * phi G c κ K (b₁ / β)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg κ))
      (mul_nonneg (llLevelStep_exitC_nonneg hd hr) (llLevelStep_exitLoadC_nonneg hd hr))
  have h6 : wSrcC d * ∑ z ∈ G.edgeFinset, Y.jj t z ≤
      max 1 (wSrcC d) * ∑ z ∈ G.edgeFinset, Y.jj t z :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sum_nonneg fun z _ => Y.jj_nonneg t z)
  unfold errC
  linarith only [h1, h2, h3, h4, h5, h6]

end FixedFamily

/-! ## The potential -/

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {β b₁ : ℝ} {M c K J TB : ℕ}
  {Y : TreeData d M G} {eps : ℕ → ℝ} {epsK : ℝ} {b : ℕ → Fin n → ℝ}

/-- **One gate decreases the potential.** -/
theorem level_step (hd : TreeValid d M) (hr : Room d β b₁)
    (hW : WeightHyp Y.toDecayData c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b) (hg : Geo d G c K)
    (hEK : (G.edgeFinset.card : ℝ) * (b₁ / β) ^ K ≤ 1) {κ : ℕ} (hκ : c ≤ κ) (hκE : κ ≤ G.edgeFinset.card)
    (Wl : ℕ → WBlocks G d.a 8) (l : ℕ) (hWl : IsLevelFamily c κ K M (Wl l)) {t : ℕ} (ht : TB ≤ t) (m : ℕ) :
    Y.y (t + 1) + stepTau d * WDD Y.toDecayData (levFam Y.B Wl l) κ K (gapMu d β) (t + 1) m ≤
      (1 - stepRate d β * κ / G.edgeFinset.card) *
          (Y.y t + stepTau d * WDD Y.toDecayData (levFam Y.B Wl l) κ K (gapMu d β) t (m + 1)) +
        stepRate d β * stepC6 d β b₁ * (κ / G.edgeFinset.card) * phi G c κ K (b₁ / β) := by
  classical
  have hd' := hd.valid
  have hE := hg.E_pos
  have hmu0 := hr.gapMu_pos hd'
  obtain ⟨-, -, hcI, -, hj0, ha', hh0, -⟩ := hd'.nonneg
  -- the block scale
  have hS1 : 1 ≤ max 1 (wSrcC d) := le_max_left _ _
  have hS0 : 0 ≤ max 1 (wSrcC d) := zero_le_one.trans hS1
  have hm1 : (1 : ℝ) ≤ d.mult := by exact_mod_cast hd'.mult_ge
  have hsmall : max 1 (wSrcC d) * ((d.mult : ℝ) + 16) * d.h ≤ 1 / 4 := hd.small'
  have hSh0 : 0 ≤ max 1 (wSrcC d) * d.h := mul_nonneg hS0 hh0
  have hSmh : 0 ≤ max 1 (wSrcC d) * d.mult * d.h :=
    mul_nonneg (mul_nonneg hS0 (Nat.cast_nonneg _)) hh0
  have hSh : max 1 (wSrcC d) * d.mult * d.h ≤ 1 / 4 := by linarith only [hsmall, hSh0]
  have hSh1 : max 1 (wSrcC d) * d.h ≤ 1 / 4 := by linarith only [hsmall, hSh0, hSmh]
  -- the error terms
  have hβ0 : 0 ≤ β := zero_le_one.trans (llLevelStep_one_le_β hd' hr)
  have hb0 : 0 ≤ b₁ := (zero_lt_one.trans (hr.one_lt_b₁ hd')).le
  have hφ : phi0 G c κ ≤ phi G c κ K (b₁ / β) := phi0_le_phi c κ K (div_nonneg hb0 hβ0)
  have hφ0 : 0 ≤ phi G c κ K (b₁ / β) := (phi0_nonneg c κ).trans hφ
  have hκφ : (κ : ℝ) * phi0 G c κ ≤ κ * phi G c κ K (b₁ / β) :=
    mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg κ)
  have hCa : 0 ≤ d.jmax * ((d.mult : ℝ) + (d.a : ℝ) ^ 2) := mul_nonneg hj0 (by positivity)
  have hC3 : 0 ≤ 2 * d.cI * d.a * (16 + 8 * (d.a : ℝ) ^ 2) := by positivity
  -- the inequalities for the sums
  have hI := (static_a (K := K) hd' Y.toDecayData hg hκ t).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hκφ hCa))
  have hy := (static_c hd Y hWl t).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hκφ hC3))
  have hy' := Y.y_step t
  rw [one_div, inv_mul_eq_div] at hy'
  have hZ := levFam_ge Y.B Wl l (κ := κ) (K := K) (F := Y.H t) (fun A => Y.H_nonneg t A) hWl.act
  have hZ1 : 0 ≤ ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (Y.B.A f)), Y.H t (Y.B.A f) :=
    sum_nonneg fun f _ => Y.H_nonneg t _
  have hZ2 : 0 ≤ ∑ i, (Wl l).w i * Y.H t ((Wl l).A i) :=
    sum_nonneg fun i _ => mul_nonneg ((Wl l).w_nonneg i) (Y.H_nonneg t _)
  have hX : 0 ≤ ∑ z ∈ G.edgeFinset, Y.dd t z := sum_nonneg fun z _ => Y.dd_nonneg t z
  have hL : 0 ≤ WLS d (levFam Y.B Wl l) κ K (gapMu d β) (fun s => Y.H t s.1) (m + 1) :=
    WLS_nonneg hd' hE _ hmu0.le (fun s _ => Y.H_nonneg t s.1) _
  have hLQ : WLS d (levFam Y.B Wl l) κ K (gapMu d β) (fun s => Y.H t s.1) (m + 1) =
      ∑ i ∈ univ.filter (fun i => Act G κ K ((levFam Y.B Wl l).A i)),
        (levFam Y.B Wl l).w i * Y.H t ((levFam Y.B Wl l).A i) +
      (1 + gapMu d β * κ / G.edgeFinset.card) *
        WLS d (levFam Y.B Wl l) κ K (gapMu d β) (QK d G κ K (fun s => Y.H t s.1)) m :=
    WLS_shift _ _ _ _ _ _
  have hL' := llLevelStep_oneGate hd' hr hW hg hEK hκ hκE (levFam Y.B Wl l) ht m
  have hκE' : (κ : ℝ) ≤ G.edgeFinset.card := by exact_mod_cast hκE
  unfold WDD
  exact level_arith hS1 hm1 ha' hh0 hSh hSh1 hmu0 (llLevelStep_gapMu_le_one hd' hr)
    (llLevelStep_errC_nonneg hd' hr) hCa hC3 (tau := stepTau d) (c₃ := stepRate d β)
    (C₆ := stepC6 d β b₁) rfl rfl rfl hE (Nat.cast_nonneg κ) hκE' hL hZ1 hZ2 hZ hX hφ0 hLQ hL'
    hI hy' hy

/-- **Change of the cut level** from `κ` to `2 κ`, together with the change of the family. -/
theorem level_change (hd : TreeValid d M) (hr : Room d β b₁)
    (hW : WeightHyp Y.toDecayData c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b) (hg : Geo d G c K)
    {κ : ℕ} (hκ : c ≤ κ) (hκE : 2 * κ ≤ G.edgeFinset.card) (Wl : ℕ → WBlocks G d.a 8) (l : ℕ) {t : ℕ} (ht : TB ≤ t)
    (m : ℕ) :
    WDD Y.toDecayData (levFam Y.B Wl l) κ K (gapMu d β) t m ≤
      2 * WDD Y.toDecayData (levFam Y.B Wl (l + 1)) (2 * κ) K (gapMu d β) t m +
        changeC d β b₁ * (classes G (2 * κ)).card := by
  have hd' := hd.valid
  have hE := hg.E_pos
  have h1 := llLevelStep_change hd' hr hW hg hκ hκE (levFam Y.B Wl l) ht m
  have h2 := WLS_levFam_le_two_mul (κ := 2 * κ) (K := K) hd' hE Y.B Wl l (hr.gapMu_pos hd').le
    (σ := fun s => Y.H t s.1) (fun s _ => Y.H_nonneg t s.1) m
  have h3 := div_le_div_of_nonneg_right h2 hE.le
  rw [mul_div_assoc] at h3
  unfold WDD
  exact h1.trans (add_le_add h3 le_rfl)

/-- **A crude bound** of the operator sum. It starts the induction over the levels. -/
theorem level_crude (hd : TreeValid d M) (hr : Room d β b₁)
    (hW : WeightHyp Y.toDecayData c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b) (hg : Geo d G c K)
    {κ : ℕ} (hκ : c ≤ κ) (W : WBlocks G d.a (famLoad d)) (t m : ℕ) :
    WDD Y.toDecayData W κ K (gapMu d β) t m ≤ crudeC d β b₁ * (n : ℝ) ^ 2 := by
  classical
  have hd' := hd.valid
  have hE := hg.E_pos
  have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast hg.c1.trans hκ
  have hb₁ : 1 ≤ b₁ := (hr.one_lt_b₁ hd').le
  have hb0 : 0 ≤ b₁ := zero_le_one.trans hb₁
  have hB0 := llLevelStep_geom_ratio_nonneg hd' hr
  have hEκ : (G.edgeFinset.card : ℝ) / κ ≤ (n : ℝ) ^ 2 := (div_le_self hE.le hκ1).trans E_le_sq
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 * geomC d b₁ / gapG d β * (n : ℝ) ^ 2 * b₁ ^ d.a := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact mul_nonneg (mul_nonneg hB0 (sq_nonneg _)) (pow_nonneg hb0 _)
  have hterm : ∀ i, Act G κ K (W.A i) →
      gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (fun s => Y.H t s.1) m (wstart W i) ≤ T := by
    intro i hi
    have h1 := llLevelStep_geom hd' hr hW hg hκ t m (s := wstart W i) hi
    have h2 : b₁ ^ (wstart W i).1.card ≤ b₁ ^ d.a := pow_le_pow_right₀ hb₁ (W.card_le i)
    rw [hT]
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hEκ hB0) h2 (pow_nonneg hb0 _)
      (mul_nonneg hB0 (sq_nonneg _)))
  have hsum : WLS d W κ K (gapMu d β) (fun s => Y.H t s.1) m ≤
      famLoad d * G.edgeFinset.card * T := by
    have h1 : WLS d W κ K (gapMu d β) (fun s => Y.H t s.1) m ≤
        ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i)), W.w i * T :=
      sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hterm i (mem_filter.1 hi).2) (W.w_nonneg i)
    have h2 : ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i)), W.w i * T ≤ ∑ i, W.w i * T :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun i _ _ => mul_nonneg (W.w_nonneg i) hT0
    have h3 : ∑ i, W.w i * T = (∑ i, W.w i) * T := (sum_mul _ _ _).symm
    rw [h3] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right W.total_le hT0))
  have e : crudeC d β b₁ * (n : ℝ) ^ 2 * G.edgeFinset.card =
      famLoad d * G.edgeFinset.card * T + (n : ℝ) ^ 2 * G.edgeFinset.card := by
    rw [hT]
    unfold crudeC
    ring
  unfold WDD
  rw [div_le_iff₀ hE, e]
  exact hsum.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hE.le))

end StrongKDesign.ScaleChain

end

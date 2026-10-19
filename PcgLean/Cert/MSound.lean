import PcgLean.Cert.Spec
import PcgLean.LemmaR
import PcgLean.CondKL
open Real Set
namespace PCG.Cert

/-! ## Layer 1: casts -/

lemma cast_tilt (a p : ℚ) : ((Cert.tilt a p : ℚ) : ℝ) = PCG.tilt (a : ℝ) (p : ℝ) := by
  unfold Cert.tilt PCG.tilt; push_cast; rfl

lemma cast_sig (cs : Case) (s p : ℚ) :
    ((sig cs s p : ℚ) : ℝ) = (1 - (s : ℝ)) * PCG.tilt (cs.a0 : ℝ) (p : ℝ)
      + (s : ℝ) * PCG.tilt (cs.a1 : ℝ) (p : ℝ) := by
  unfold sig; push_cast; rw [cast_tilt, cast_tilt]

/-! ## Layer 2: grid bounds -/

lemma RefOK_real {a : ℚ} (hr : RefOK a) :
    ((refLo a : ℚ) : ℝ) ≤ Real.log (a : ℝ) ∧ Real.log (a : ℝ) ≤ ((refHi a : ℚ) : ℝ) := hr

lemma RefOK_real' {a : ℚ} (hr : RefOK (1 - a)) :
    ((refLo (1 - a) : ℚ) : ℝ) ≤ Real.log (1 - (a : ℝ)) ∧
      Real.log (1 - (a : ℝ)) ≤ ((refHi (1 - a) : ℚ) : ℝ) := by
  have := hr; unfold RefOK at this; push_cast at this; exact this

lemma TableOK_lo (hT : TableOK) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 255) :
    ((lgLo k : ℚ) : ℝ) ≤ Real.log ((k : ℝ) / 256) := (hT k h1 h2).1
lemma TableOK_hi (hT : TableOK) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 255) :
    Real.log ((k : ℝ) / 256) ≤ ((lgHi k : ℚ) : ℝ) := (hT k h1 h2).2

/-- `log (1 - k/256)` via the table at `256 - k`. -/
lemma TableOK_lo' (hT : TableOK) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 255) :
    ((lgLo (NN - k) : ℚ) : ℝ) ≤ Real.log (1 - (k : ℝ) / 256) := by
  have h := TableOK_lo hT (k := NN - k) (by unfold NN; omega) (by unfold NN; omega)
  have e : (((NN - k : ℕ) : ℝ) / 256) = 1 - (k : ℝ) / 256 := by
    have : ((NN - k : ℕ) : ℝ) = 256 - (k : ℝ) := by
      rw [Nat.cast_sub (by unfold NN; omega)]; simp [NN]
    rw [this]; ring
  rwa [e] at h
lemma TableOK_hi' (hT : TableOK) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 255) :
    Real.log (1 - (k : ℝ) / 256) ≤ ((lgHi (NN - k) : ℚ) : ℝ) := by
  have h := TableOK_hi hT (k := NN - k) (by unfold NN; omega) (by unfold NN; omega)
  have e : (((NN - k : ℕ) : ℝ) / 256) = 1 - (k : ℝ) / 256 := by
    have : ((NN - k : ℕ) : ℝ) = 256 - (k : ℝ) := by
      rw [Nat.cast_sub (by unfold NN; omega)]; simp [NN]
    rw [this]; ring
  rwa [e] at h

lemma Dlo_le (hT : TableOK) {a : ℚ} (h0 : 0 < a) (h1 : a < 1) (hr : RefOK a) (hr' : RefOK (1 - a))
    {k : ℕ} (hk : k ≤ 256) : ((Dlo a k : ℚ) : ℝ) ≤ klb ((k : ℝ) / 256) (a : ℝ) := by
  have ha : (a : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  have hra := RefOK_real hr
  have hrb := RefOK_real' hr'
  have h1a : (0:ℝ) < 1 - (a:ℝ) := by linarith [ha.2]
  by_cases hk0 : k = 0
  · subst hk0
    have : Dlo a 0 = -refHi (1 - a) := by simp [Dlo]
    rw [this]; unfold klb
    have e : (1 - (0:ℝ)) / (1 - a) = (1 - (a:ℝ))⁻¹ := by simp
    simp only [Nat.cast_zero, zero_div, sub_zero, zero_mul, zero_add, one_mul, Rat.cast_neg]
    rw [one_div, Real.log_inv]; linarith [hrb.2]
  by_cases hk256 : k = 256
  · subst hk256
    have : Dlo a 256 = -refHi a := by simp [Dlo, NN]
    rw [this]; unfold klb
    simp only [Rat.cast_neg]
    have e : ((256 : ℕ) : ℝ) / 256 = 1 := by norm_num
    rw [e]; simp
    exact hra.2
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 255 := by omega
  have hD : Dlo a k = (k : ℚ) / NN * lgLo k + (1 - (k : ℚ) / NN) * lgLo (NN - k)
      - (k : ℚ) / NN * refHi a - (1 - (k : ℚ) / NN) * refHi (1 - a) := by
    unfold Dlo; have hkN : ¬ k = NN := by unfold NN; omega
    simp only [hk0, hkN, ite_false]
  rw [hD, ck_klb_expand ha]
  have hg0 : (0:ℝ) ≤ (k:ℝ) / 256 := by positivity
  have hg1 : (0:ℝ) ≤ 1 - (k:ℝ) / 256 := by
    have : (k:ℝ) ≤ 255 := by exact_mod_cast hk2
    linarith
  have e1 := mul_le_mul_of_nonneg_left (TableOK_lo hT hk1 hk2) hg0
  have e2 := mul_le_mul_of_nonneg_left (TableOK_lo' hT hk1 hk2) hg1
  have e3 := mul_le_mul_of_nonneg_left hra.2 hg0
  have e4 := mul_le_mul_of_nonneg_left hrb.2 hg1
  have hc : (((k : ℚ) / NN : ℚ) : ℝ) = (k : ℝ) / 256 := by
    push_cast; simp [NN]
  push_cast
  have hc' : ((NN : ℕ) : ℝ) = 256 := by simp [NN]
  rw [hc']
  linarith

lemma Dhi_ge (hT : TableOK) {a : ℚ} (h0 : 0 < a) (h1 : a < 1) (hr : RefOK a) (hr' : RefOK (1 - a))
    {k : ℕ} (hk : k ≤ 256) : klb ((k : ℝ) / 256) (a : ℝ) ≤ ((Dhi a k : ℚ) : ℝ) := by
  have ha : (a : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  have hra := RefOK_real hr
  have hrb := RefOK_real' hr'
  have h1a : (0:ℝ) < 1 - (a:ℝ) := by linarith [ha.2]
  by_cases hk0 : k = 0
  · subst hk0
    have : Dhi a 0 = -refLo (1 - a) := by simp [Dhi]
    rw [this]; unfold klb
    simp only [Nat.cast_zero, zero_div, sub_zero, zero_mul, zero_add, one_mul, Rat.cast_neg]
    rw [one_div, Real.log_inv]; linarith [hrb.1]
  by_cases hk256 : k = 256
  · subst hk256
    have : Dhi a 256 = -refLo a := by simp [Dhi, NN]
    rw [this]; unfold klb
    simp only [Rat.cast_neg]
    have e : ((256 : ℕ) : ℝ) / 256 = 1 := by norm_num
    rw [e]; simp
    exact hra.1
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 255 := by omega
  have hD : Dhi a k = (k : ℚ) / NN * lgHi k + (1 - (k : ℚ) / NN) * lgHi (NN - k)
      - (k : ℚ) / NN * refLo a - (1 - (k : ℚ) / NN) * refLo (1 - a) := by
    unfold Dhi; have hkN : ¬ k = NN := by unfold NN; omega
    simp only [hk0, hkN, ite_false]
  rw [hD, ck_klb_expand ha]
  have hg0 : (0:ℝ) ≤ (k:ℝ) / 256 := by positivity
  have hg1 : (0:ℝ) ≤ 1 - (k:ℝ) / 256 := by
    have : (k:ℝ) ≤ 255 := by exact_mod_cast hk2
    linarith
  have e1 := mul_le_mul_of_nonneg_left (TableOK_hi hT hk1 hk2) hg0
  have e2 := mul_le_mul_of_nonneg_left (TableOK_hi' hT hk1 hk2) hg1
  have e3 := mul_le_mul_of_nonneg_left hra.1 hg0
  have e4 := mul_le_mul_of_nonneg_left hrb.1 hg1
  push_cast
  have hc' : ((NN : ℕ) : ℝ) = 256 := by simp [NN]
  rw [hc']
  linarith

/-! ## Derivative bounds, tangent -/

lemma Dp_bounds (hT : TableOK) {a : ℚ} (h0 : 0 < a) (h1 : a < 1) (hr : RefOK a)
    (hr' : RefOK (1 - a)) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 255) :
    ((DpLo a k : ℚ) : ℝ) ≤ Real.log (((k : ℝ) / 256) / (a : ℝ))
        - Real.log ((1 - (k : ℝ) / 256) / (1 - (a : ℝ))) ∧
    Real.log (((k : ℝ) / 256) / (a : ℝ)) - Real.log ((1 - (k : ℝ) / 256) / (1 - (a : ℝ)))
        ≤ ((DpHi a k : ℚ) : ℝ) := by
  have ha0 : (0:ℝ) < a := by exact_mod_cast h0
  have ha1 : (a:ℝ) < 1 := by exact_mod_cast h1
  have hra := RefOK_real hr
  have hrb := RefOK_real' hr'
  have hg0 : (0:ℝ) < (k:ℝ) / 256 := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk1
    positivity
  have hg1 : (0:ℝ) < 1 - (k:ℝ) / 256 := by
    have : (k:ℝ) ≤ 255 := by exact_mod_cast hk2
    linarith
  rw [Real.log_div hg0.ne' ha0.ne', Real.log_div hg1.ne' (by linarith)]
  have e1 := TableOK_lo hT hk1 hk2
  have e2 := TableOK_hi hT hk1 hk2
  have e3 := TableOK_lo' hT hk1 hk2
  have e4 := TableOK_hi' hT hk1 hk2
  unfold DpLo DpHi
  push_cast
  constructor <;> linarith [hra.1, hra.2, hrb.1, hrb.2]

/-- Real version of `tanLow`. -/
noncomputable def Tr (D g L H z : ℝ) : ℝ := D + (z - g) * (if g ≤ z then L else H)

lemma cast_tanLow (a : ℚ) (k : ℕ) (y : ℚ) :
    ((tanLow a k y : ℚ) : ℝ) =
      Tr (Dlo a k : ℚ) ((k : ℝ) / 256) (DpLo a k : ℚ) (DpHi a k : ℚ) (y : ℝ) := by
  have hg : (((k : ℚ) / NN : ℚ) : ℝ) = (k : ℝ) / 256 := by push_cast; simp [NN]
  have hiff : ((k : ℚ) / NN ≤ y) ↔ ((k : ℝ) / 256 ≤ (y : ℝ)) := by
    rw [← hg]; exact_mod_cast Iff.rfl
  have hN : ((NN : ℕ) : ℝ) = 256 := by simp [NN]
  unfold tanLow Tr
  by_cases h : (k : ℚ) / NN ≤ y
  · simp only [h, hiff.mp h, ite_true]; push_cast; rw [hN]
  · simp only [h, (not_congr hiff).mp h, ite_false]; push_cast; rw [hN]

lemma Tr_le_klb (hT : TableOK) {a : ℚ} (h0 : 0 < a) (h1 : a < 1) (hr : RefOK a)
    (hr' : RefOK (1 - a)) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 255) {y : ℝ}
    (hy : y ∈ Icc (0:ℝ) 1) :
    Tr (Dlo a k : ℚ) ((k : ℝ) / 256) (DpLo a k : ℚ) (DpHi a k : ℚ) y ≤ klb y (a : ℝ) := by
  have ha : (a : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  have hg : ((k : ℝ) / 256) ∈ Ioo (0:ℝ) 1 := by
    have a1 : (1:ℝ) ≤ k := by exact_mod_cast hk1
    have a2 : (k:ℝ) ≤ 255 := by exact_mod_cast hk2
    constructor <;> linarith
  have hD := Dlo_le hT h0 h1 hr hr' (k := k) (by omega)
  have hP := Dp_bounds hT h0 h1 hr hr' hk1 hk2
  have h3 := three_point ha.1 ha.2 hg hy
  have h4 := klb_nonneg hy hg
  unfold Tr
  split_ifs with h
  · have := mul_le_mul_of_nonneg_left hP.1 (sub_nonneg.mpr h)
    nlinarith
  · have h' : y - (k:ℝ) / 256 ≤ 0 := by linarith [not_le.mp h]
    have := mul_le_mul_of_nonpos_left hP.2 h'
    nlinarith

lemma Tr_eq_min (D g L H z : ℝ) (hLH : L ≤ H) :
    Tr D g L H z = min (D + (z - g) * L) (D + (z - g) * H) := by
  unfold Tr
  split_ifs with h
  · have : 0 ≤ z - g := by linarith
    rw [min_eq_left]; nlinarith
  · have : z - g ≤ 0 := by linarith [not_le.mp h]
    rw [min_eq_right]; nlinarith

lemma lin_ge (c m g lo hi y : ℝ) (hlo : lo ≤ y) (hy : y ≤ hi) :
    min (c + (lo - g) * m) (c + (hi - g) * m) ≤ c + (y - g) * m := by
  rcases le_total 0 m with hm | hm
  · refine le_trans (min_le_left _ _) ?_
    nlinarith [mul_le_mul_of_nonneg_right hlo hm]
  · refine le_trans (min_le_right _ _) ?_
    nlinarith [mul_le_mul_of_nonpos_right hy hm]

lemma Tr_conc (D g L H lo hi y : ℝ) (hLH : L ≤ H) (hlo : lo ≤ y) (hy : y ≤ hi) :
    min (Tr D g L H lo) (Tr D g L H hi) ≤ Tr D g L H y := by
  rw [Tr_eq_min _ _ _ _ _ hLH, Tr_eq_min _ _ _ _ _ hLH, Tr_eq_min _ _ _ _ _ hLH]
  refine le_min ?_ ?_
  · exact le_trans (min_le_min (min_le_left _ _) (min_le_left _ _)) (lin_ge _ _ _ _ _ _ hlo hy)
  · exact le_trans (min_le_min (min_le_right _ _) (min_le_right _ _)) (lin_ge _ _ _ _ _ _ hlo hy)

lemma rangeLow_le (hT : TableOK) {a : ℚ} (h0 : 0 < a) (h1 : a < 1) (hr : RefOK a)
    (hr' : RefOK (1 - a)) {lo hi : ℚ} (hlo0 : 0 ≤ lo) (hhi : hi ≤ 1) {y : ℝ}
    (hy1 : (lo : ℝ) ≤ y) (hy2 : y ≤ (hi : ℝ)) :
    ((rangeLow a lo hi : ℚ) : ℝ) ≤ klb y (a : ℝ) := by
  have ha : (a : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  have hlo0' : (0:ℝ) ≤ lo := by exact_mod_cast hlo0
  have hhi' : (hi:ℝ) ≤ 1 := by exact_mod_cast hhi
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hnn := klb_nonneg hy ha
  unfold rangeLow
  by_cases hc : lo ≤ a ∧ a ≤ hi
  · simp only [hc, and_self, ite_true]; simpa using hnn
  · simp only [hc, ite_false]
    generalize hk : nearIdx (if hi < a then hi else lo) = k
    have hk' : 1 ≤ k ∧ k ≤ 255 := by rw [← hk]; unfold nearIdx NN; omega
    rw [Rat.cast_max, Rat.cast_min, cast_tanLow, cast_tanLow, Rat.cast_zero]
    refine max_le hnn ?_
    have hP := Dp_bounds hT h0 h1 hr hr' hk'.1 hk'.2
    have hLH : ((DpLo a k : ℚ) : ℝ) ≤ ((DpHi a k : ℚ) : ℝ) := le_trans hP.1 hP.2
    exact le_trans (Tr_conc _ _ _ _ _ _ _ hLH hy1 hy2) (Tr_le_klb hT h0 h1 hr hr' hk'.1 hk'.2 hy)

/-! ## Convexity, chord bound -/

lemma klb_convex2 {u v w r : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hr : r ∈ Ioo (0:ℝ) 1) :
    klb ((1 - w) * u + w * v) r ≤ (1 - w) * klb u r + w * klb v r := by
  have := ck_jensen (Finset.univ : Finset (Fin 2)) ![1 - w, w] ![u, v]
    (by intro i _; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_two])
    (by intro i _; fin_cases i <;> simpa) hr
  simpa [Fin.sum_univ_two] using this

lemma klb_le_max {σA σB σ r : ℝ} (hA : σA ∈ Icc (0:ℝ) 1) (hB : σB ∈ Icc (0:ℝ) 1)
    (h1 : σA ≤ σ) (h2 : σ ≤ σB) (hr : r ∈ Ioo (0:ℝ) 1) :
    klb σ r ≤ max (klb σA r) (klb σB r) := by
  rcases eq_or_lt_of_le (le_trans h1 h2 |>.trans' le_rfl : σA ≤ σB) with he | hlt
  · have : σ = σA := by linarith
    rw [this]; exact le_max_left _ _
  · have hd : 0 < σB - σA := by linarith
    set w := (σ - σA) / (σB - σA) with hw
    have hw0 : 0 ≤ w := div_nonneg (by linarith) hd.le
    have hw1 : w ≤ 1 := by rw [hw, div_le_one hd]; linarith
    have hσ : σ = (1 - w) * σA + w * σB := by
      rw [hw]; field_simp; ring
    have := klb_convex2 hA hB hw0 hw1 hr
    rw [hσ]
    refine le_trans this ?_
    have m1 := le_max_left (klb σA r) (klb σB r)
    have m2 := le_max_right (klb σA r) (klb σB r)
    nlinarith [mul_le_mul_of_nonneg_left m1 (by linarith : (0:ℝ) ≤ 1 - w),
      mul_le_mul_of_nonneg_left m2 hw0]

lemma chordUp_ge (hT : TableOK) {a : ℚ} (h0 : 0 < a) (h1 : a < 1) (hr : RefOK a)
    (hr' : RefOK (1 - a)) {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    klb (x : ℝ) (a : ℝ) ≤ ((chordUp a x : ℚ) : ℝ) := by
  have ha : (a : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  have hx0' : (0:ℝ) ≤ x := by exact_mod_cast hx0
  have hx1' : (x:ℝ) ≤ 1 := by exact_mod_cast hx1
  have hfl0 : 0 ≤ Rat.floor (x * NN) := by
    show 0 ≤ ⌊x * (NN : ℚ)⌋
    exact Int.floor_nonneg.mpr (by positivity)
  have hN : ((NN : ℕ) : ℚ) = 256 := by simp [NN]
  have hkq1 : ((flr x : ℕ) : ℚ) ≤ x * 256 := by
    have : ((flr x : ℕ) : ℤ) = ⌊x * (NN : ℚ)⌋ := by
      unfold flr; exact Int.toNat_of_nonneg hfl0
    have h := Int.floor_le (x * (NN : ℚ))
    rw [← this] at h; rw [hN] at h; exact_mod_cast h
  have hkq2 : x * 256 < ((flr x : ℕ) : ℚ) + 1 := by
    have : ((flr x : ℕ) : ℤ) = ⌊x * (NN : ℚ)⌋ := by
      unfold flr; exact Int.toNat_of_nonneg hfl0
    have h := Int.lt_floor_add_one (x * (NN : ℚ))
    rw [← this] at h; rw [hN] at h; exact_mod_cast h
  generalize hk : flr x = k at hkq1 hkq2
  have hkr1 : (k : ℝ) ≤ (x : ℝ) * 256 := by exact_mod_cast hkq1
  have hkr2 : (x : ℝ) * 256 < (k : ℝ) + 1 := by exact_mod_cast hkq2
  unfold chordUp
  rw [hk]
  by_cases hk256 : NN ≤ k
  · simp only [hk256, ite_true]
    have hk256' : (256 : ℝ) ≤ k := by exact_mod_cast (show 256 ≤ k by unfold NN at hk256; omega)
    have hx : (x : ℝ) = 1 := by linarith
    have := Dhi_ge hT h0 h1 hr hr' (k := NN) (by unfold NN; omega)
    have hN' : ((NN : ℕ) : ℝ) / 256 = 1 := by simp [NN]
    rw [hN'] at this
    rw [hx]; exact this
  · simp only [hk256, ite_false]
    have hk255 : k ≤ 255 := by unfold NN at hk256; omega
    obtain ⟨l, hl⟩ : ∃ l : ℚ, l = x * NN - k := ⟨_, rfl⟩
    rw [← hl]
    have hl' : (l : ℝ) = (x : ℝ) * 256 - k := by
      rw [hl]; push_cast; have : ((NN : ℕ) : ℝ) = 256 := by simp [NN]
      rw [this]
    have hl0 : (0:ℝ) ≤ l := by rw [hl']; linarith
    have hl1 : (l:ℝ) ≤ 1 := by rw [hl']; linarith
    have hg1 : ((k:ℝ) / 256) ∈ Icc (0:ℝ) 1 := by
      have : (k:ℝ) ≤ 255 := by exact_mod_cast hk255
      constructor <;> [positivity; linarith]
    have hg2 : (((k + 1 : ℕ) : ℝ) / 256) ∈ Icc (0:ℝ) 1 := by
      have : (k:ℝ) ≤ 255 := by exact_mod_cast hk255
      push_cast
      constructor <;> [positivity; linarith]
    have hxe : (x : ℝ) = (1 - l) * ((k:ℝ) / 256) + l * (((k + 1 : ℕ) : ℝ) / 256) := by
      rw [hl']; push_cast; ring
    have hc := klb_convex2 hg1 hg2 hl0 hl1 ha
    have d1 := Dhi_ge hT h0 h1 hr hr' (k := k) (by omega)
    have d2 := Dhi_ge hT h0 h1 hr hr' (k := k + 1) (by omega)
    have hcast : ((((1 - l) * Dhi a k + l * Dhi a (k + 1) : ℚ)) : ℝ)
        = (1 - (l : ℝ)) * (Dhi a k : ℝ) + (l : ℝ) * (Dhi a (k + 1) : ℝ) := by push_cast; ring
    rw [hxe, hcast]
    nlinarith [mul_le_mul_of_nonneg_left d1 (by linarith : (0:ℝ) ≤ 1 - l),
      mul_le_mul_of_nonneg_left d2 hl0]

/-! ## Monotonicity of tilt and of `σ` -/

lemma tilt_mono_p {a p1 p2 : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hp1 : p1 ∈ Icc (0:ℝ) 1)
    (hp2 : p2 ∈ Icc (0:ℝ) 1) (h : p1 ≤ p2) : PCG.tilt a p1 ≤ PCG.tilt a p2 := by
  have d1 := tilt_denom_pos ha hp1
  have d2 := tilt_denom_pos ha hp2
  unfold PCG.tilt
  rw [div_le_div_iff₀ d1 d2]
  have e : a * p2 * (a * p1 + (1 - a) * (1 - p1)) - a * p1 * (a * p2 + (1 - a) * (1 - p2))
      = a * (1 - a) * (p2 - p1) := by ring
  have : 0 ≤ a * (1 - a) * (p2 - p1) :=
    mul_nonneg (mul_nonneg ha.1.le (by linarith [ha.2])) (by linarith)
  linarith

lemma tilt_mono_a {a0 a1 p : ℝ} (ha0 : a0 ∈ Ioo (0:ℝ) 1) (ha1 : a1 ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) 1) (h : a0 ≤ a1) : PCG.tilt a0 p ≤ PCG.tilt a1 p := by
  have d1 := tilt_denom_pos ha0 hp
  have d2 := tilt_denom_pos ha1 hp
  unfold PCG.tilt
  rw [div_le_div_iff₀ d1 d2]
  have e : a1 * p * (a0 * p + (1 - a0) * (1 - p)) - a0 * p * (a1 * p + (1 - a1) * (1 - p))
      = p * (1 - p) * (a1 - a0) := by ring
  have : 0 ≤ p * (1 - p) * (a1 - a0) :=
    mul_nonneg (mul_nonneg hp.1 (by linarith [hp.2])) (by linarith)
  linarith

lemma sig_box {a0 a1 s s1 s2 p p1 p2 : ℝ} (ha0 : a0 ∈ Ioo (0:ℝ) 1) (ha1 : a1 ∈ Ioo (0:ℝ) 1)
    (h01 : a0 ≤ a1) (hs1 : 0 ≤ s1) (hs2 : s2 ≤ 1) (hp1 : 0 ≤ p1) (hp2 : p2 ≤ 1)
    (hs1s : s1 ≤ s) (hss2 : s ≤ s2) (hp1p : p1 ≤ p) (hpp2 : p ≤ p2) :
    (1 - s1) * PCG.tilt a0 p1 + s1 * PCG.tilt a1 p1 ≤
        (1 - s) * PCG.tilt a0 p + s * PCG.tilt a1 p ∧
      (1 - s) * PCG.tilt a0 p + s * PCG.tilt a1 p ≤
        (1 - s2) * PCG.tilt a0 p2 + s2 * PCG.tilt a1 p2 := by
  have m1 : p1 ∈ Icc (0:ℝ) 1 := ⟨hp1, by linarith⟩
  have m2 : p2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, hp2⟩
  have m : p ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have a1p := tilt_mono_p ha0 m1 m hp1p
  have a2p := tilt_mono_p ha0 m m2 hpp2
  have b1p := tilt_mono_p ha1 m1 m hp1p
  have b2p := tilt_mono_p ha1 m m2 hpp2
  have c1 := tilt_mono_a ha0 ha1 m1 h01
  have c2 := tilt_mono_a ha0 ha1 m2 h01
  have hs0 : 0 ≤ s := by linarith
  have hs1' : s ≤ 1 := by linarith
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - s) (sub_nonneg.mpr a1p),
      mul_nonneg hs0 (sub_nonneg.mpr b1p), mul_nonneg (sub_nonneg.mpr hs1s) (sub_nonneg.mpr c1)]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - s) (sub_nonneg.mpr a2p),
      mul_nonneg hs0 (sub_nonneg.mpr b2p), mul_nonneg (sub_nonneg.mpr hss2) (sub_nonneg.mpr c2)]

lemma sig_mem {a0 a1 s p : ℝ} (ha0 : a0 ∈ Ioo (0:ℝ) 1) (ha1 : a1 ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    (1 - s) * PCG.tilt a0 p + s * PCG.tilt a1 p ∈ Icc (0:ℝ) 1 := by
  have h0 := tilt_mem_Icc ha0 hp
  have h1 := tilt_mem_Icc ha1 hp
  have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
  constructor
  · nlinarith [mul_nonneg hs1 h0.1, mul_nonneg hs.1 h1.1]
  · nlinarith [mul_le_mul_of_nonneg_left h0.2 hs1, mul_le_mul_of_nonneg_left h1.2 hs.1]

lemma lin_min (X Y s1 s2 s : ℝ) (h1 : s1 ≤ s) (h2 : s ≤ s2) :
    min ((1 - s1) * X + s1 * Y) ((1 - s2) * X + s2 * Y) ≤ (1 - s) * X + s * Y := by
  rcases le_total X Y with h | h
  · refine le_trans (min_le_left _ _) ?_
    nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)]
  · refine le_trans (min_le_right _ _) ?_
    nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr h)]

/-! ## Assembly -/

lemma mem_Ioo_of_Q {a : ℚ} (h0 : 0 < a) (h1 : a < 1) : (a : ℝ) ∈ Ioo (0:ℝ) 1 :=
  ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

theorem testM_sound (cs : Case) (hv : cs.Valid) (hT : TableOK) {s1 s2 p1 p2 : ℚ}
    (hb : InUnit s1 s2 p1 p2) (h : testM cs s1 s2 p1 p2 = true) : BoxOK cs s1 s2 p1 p2 := by
  intro s hs1 hs2 p hp1 hp2
  obtain ⟨hs1n, hs12, hs2l, hp1n, hp12, hp2l⟩ := hb
  have hs1r : (0:ℝ) ≤ s1 := by exact_mod_cast hs1n
  have hs12r : (s1:ℝ) ≤ s2 := by exact_mod_cast hs12
  have hs2r : (s2:ℝ) ≤ 1 := by exact_mod_cast hs2l
  have hp1r : (0:ℝ) ≤ p1 := by exact_mod_cast hp1n
  have hp12r : (p1:ℝ) ≤ p2 := by exact_mod_cast hp12
  have hp2r : (p2:ℝ) ≤ 1 := by exact_mod_cast hp2l
  have has := mem_Ioo_of_Q hv.as_pos hv.as_lt
  have ha0 := mem_Ioo_of_Q hv.a0_pos (lt_of_le_of_lt hv.a01 hv.a1_lt)
  have ha1 := mem_Ioo_of_Q (lt_of_lt_of_le hv.a0_pos hv.a01) hv.a1_lt
  have hasg := mem_Ioo_of_Q hv.asg_pos hv.asg_lt
  have h01 : (cs.a0 : ℝ) ≤ cs.a1 := by exact_mod_cast hv.a01
  have hsI : s ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpI : p ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hp1I : (p1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨hp1r, by linarith⟩
  have hp2I : (p2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by linarith, hp2r⟩
  have hs1I : (s1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨hs1r, by linarith⟩
  have hs2I : (s2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by linarith, hs2r⟩
  -- rational range facts for the tilts
  have tq : ∀ (a : ℚ), (a : ℝ) ∈ Ioo (0:ℝ) 1 → ∀ q : ℚ, (q:ℝ) ∈ Icc (0:ℝ) 1 →
      0 ≤ Cert.tilt a q ∧ Cert.tilt a q ≤ 1 := by
    intro a ha q hq
    have := tilt_mem_Icc ha hq
    rw [← cast_tilt] at this
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have sq : ∀ q r : ℚ, (q:ℝ) ∈ Icc (0:ℝ) 1 → (r:ℝ) ∈ Icc (0:ℝ) 1 →
      0 ≤ sig cs q r ∧ sig cs q r ≤ 1 := by
    intro q r hq hr
    have := sig_mem ha0 ha1 hq hr
    rw [← cast_sig] at this
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  -- the tilt values
  have t0lo := tilt_mono_p ha0 hp1I hpI hp1
  have t0hi := tilt_mono_p ha0 hpI hp2I hp2
  have t1lo := tilt_mono_p ha1 hp1I hpI hp1
  have t1hi := tilt_mono_p ha1 hpI hp2I hp2
  -- lower bounds for the three positive terms
  have hA := rangeLow_le hT hv.as_pos hv.as_lt hv.ref_as hv.ref_as' hs1n hs2l hs1 hs2
  have hX := rangeLow_le hT hv.a0_pos (lt_of_le_of_lt hv.a01 hv.a1_lt) hv.ref_a0 hv.ref_a0'
    (tq cs.a0 ha0 p1 hp1I).1 (tq cs.a0 ha0 p2 hp2I).2
    (y := PCG.tilt (cs.a0 : ℝ) p) (by rw [cast_tilt]; exact t0lo) (by rw [cast_tilt]; exact t0hi)
  have hY := rangeLow_le hT (lt_of_lt_of_le hv.a0_pos hv.a01) hv.a1_lt hv.ref_a1 hv.ref_a1'
    (tq cs.a1 ha1 p1 hp1I).1 (tq cs.a1 ha1 p2 hp2I).2
    (y := PCG.tilt (cs.a1 : ℝ) p) (by rw [cast_tilt]; exact t1lo) (by rw [cast_tilt]; exact t1hi)
  -- bracket
  have hbr0 : ((1 - s) * (rangeLow cs.a0 (Cert.tilt cs.a0 p1) (Cert.tilt cs.a0 p2) : ℝ)
      + s * (rangeLow cs.a1 (Cert.tilt cs.a1 p1) (Cert.tilt cs.a1 p2) : ℝ)) ≤
      (1 - s) * klb (PCG.tilt (cs.a0 : ℝ) p) (cs.a0 : ℝ)
        + s * klb (PCG.tilt (cs.a1 : ℝ) p) (cs.a1 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hX (by linarith [hsI.2] : (0:ℝ) ≤ 1 - s),
      mul_le_mul_of_nonneg_left hY hsI.1]
  have hbr := le_trans (lin_min _ _ (s1:ℝ) (s2:ℝ) s hs1 hs2) hbr0
  -- chord upper bound for σ
  obtain ⟨hσ1, hσ2⟩ := sig_box ha0 ha1 h01 hs1r hs2r hp1r hp2r hs1 hs2 hp1 hp2
  have sA := sq s1 p1 hs1I hp1I
  have sB := sq s2 p2 hs2I hp2I
  have hσA : ((sig cs s1 p1 : ℚ) : ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by exact_mod_cast sA.1, by exact_mod_cast sA.2⟩
  have hσB : ((sig cs s2 p2 : ℚ) : ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by exact_mod_cast sB.1, by exact_mod_cast sB.2⟩
  have hM := klb_le_max hσA hσB
    (σ := (1 - s) * PCG.tilt (cs.a0 : ℝ) p + s * PCG.tilt (cs.a1 : ℝ) p) (by rw [cast_sig]; exact hσ1) (by rw [cast_sig]; exact hσ2) hasg
  have hM2 := le_trans hM (max_le_max
    (chordUp_ge hT hv.asg_pos hv.asg_lt hv.ref_asg hv.ref_asg' sA.1 sA.2)
    (chordUp_ge hT hv.asg_pos hv.asg_lt hv.ref_asg hv.ref_asg' sB.1 sB.2))
  -- the decided inequality
  unfold testM at h
  simp only [decide_eq_true_eq] at h
  have h' := (Rat.cast_nonneg (K := ℝ)).mpr h
  push_cast at h'
  have hth : 0 ≤ (cs.th : ℝ) := by exact_mod_cast hv.th_nn
  have hC : 0 ≤ (cs.C : ℝ) := by exact_mod_cast hv.C_nn
  unfold Greal G2 F3
  nlinarith [mul_le_mul_of_nonneg_left hA hth, mul_le_mul_of_nonneg_left hbr hC]

end PCG.Cert

import StrongKDesign.RandomEdge.MatchedLog.ConstStatement
import StrongKDesign.RandomEdge.MatchedLog.FilterDamage
import StrongKDesign.RandomEdge.MatchedLog.PatternLaw
import StrongKDesign.Tools.BellDefect.OpTools

/-!
# A nearby state with small Bell weight on every region and for every label

The seeded state `σ` has, for every label, a pattern law close to the product law (`PatClose`). The smoothed filters of
all labels are applied one after another to a square root `X` of `σ`. The filter of a label makes its own weights decay
exponentially in the size of the region; the filters that follow damage this decay only a little, because their
smoothing parameters are chosen small, depending on the rate reached so far (`filRate`).

## Main results

* `EffClose δ σ σ'`: `σ` and `σ'` differ by at most `δ` on every effect;
* `filRate p l`: the rate after `l` labels, with `filRate_lt_one`, `filRate_mono`; it depends on `p` and `l` only;
* `exists_filter_step`: the filter of one label, with own-label bound, damage to the other labels and loss;
* `exists_filter_all`: the filters of a finite set `s` of labels. The result `Y` satisfies
  `‖∏_{x ∈ A} P_t x · Y‖ ≤ √2 · filRate p |s| ^ |A|` for `t ∈ s`, and `‖Y − X‖ ≤ ε` if the pattern laws of `X` are
  close to the product law up to `(ε / 8) ^ 2 ^ (|s| + 1)`;
* **`flat_state`**: with `κ = mlKap q k < 1` and `m = mlExp k`, every state `σ` with `PatClose q (64^(−m) δ^m) σ` is
  `δ`-close on effects to a positive definite state `σ'` with `re tr(Ω_A σ') ≤ 9 κ^|A|` for all regions `A` and all
  labels. There are at most `k²/4` labels, one per pair of a forward and a conjugate copy.
-/

open Matrix Rqc
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

/-! ## The rates -/

theorem filRate_succ (p : ℝ) (l : ℕ) :
    filRate p (l + 1) = max ((1 + filRate p l) / 2) √(bitKap p ((1 - filRate p l) / 2)) := rfl

theorem filRate_mem {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (l : ℕ) : 0 ≤ filRate p l ∧ filRate p l < 1 := by
  induction l with
  | zero => exact ⟨le_rfl, one_pos⟩
  | succ l ih =>
    rw [filRate_succ]
    refine ⟨le_max_of_le_left (by linarith only [ih.1]), max_lt (by linarith only [ih.2]) ?_⟩
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact bitKap_lt_one hp hp1 (by linarith only [ih.2])

theorem filRate_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (l : ℕ) : 0 ≤ filRate p l := (filRate_mem hp hp1 l).1

theorem filRate_lt_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (l : ℕ) : filRate p l < 1 := (filRate_mem hp hp1 l).2

theorem filRate_mono {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : Monotone (filRate p) :=
  monotone_nat_of_le_succ fun l =>
    (by linarith only [filRate_lt_one hp hp1 l] : filRate p l ≤ (1 + filRate p l) / 2).trans (le_max_left _ _)

theorem half_le_filRate {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {l : ℕ} (hl : 1 ≤ l) : 1 / 2 ≤ filRate p l := by
  refine le_trans ?_ (filRate_mono hp hp1 hl)
  rw [filRate_succ]
  exact le_max_of_le_left (by linarith only [filRate_nonneg hp hp1 0])

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
local notation "Mat" => Matrix ι ι ℂ

/-! ## Closeness on effects -/

/-- `σ` and `σ'` differ by at most `δ` on every effect `0 ≤ M ≤ 1`. -/
def EffClose (δ : ℝ) (σ σ' : Mat) : Prop :=
  ∀ M : Mat, M.PosSemidef → (1 - M).PosSemidef → |(M * σ).trace.re - (M * σ').trace.re| ≤ δ

omit [DecidableEq ι] in
/-- A contraction `R` changes the difference of the squared norms by at most `‖Y − X‖ (‖Y‖ + ‖X‖)`. -/
theorem abs_hsN_sub_le {R : Mat} (hR : ∀ Z : Mat, hsNorm (R * Z) ≤ hsNorm Z) (Y X : Mat) :
    |hsN (R * Y) - hsN (R * X)| ≤ hsNorm (Y - X) * (hsNorm Y + hsNorm X) := by
  have h1 : hsNorm (R * Y) ≤ hsNorm (Y - X) + hsNorm (R * X) := by
    have h := hsNorm_add_le (R * (Y - X)) (R * X)
    rw [← Matrix.mul_add, sub_add_cancel] at h
    linarith only [h, hR (Y - X)]
  have h2 : hsNorm (R * X) ≤ hsNorm (Y - X) + hsNorm (R * Y) := by
    have h := hsNorm_add_le (R * (X - Y)) (R * Y)
    rw [← Matrix.mul_add, sub_add_cancel] at h
    have h' : hsNorm (X - Y) = hsNorm (Y - X) := by rw [hsNorm, hsNorm, hsN_sub_comm]
    linarith only [h, hR (X - Y), h']
  rw [← hsNorm_sq, ← hsNorm_sq, sq_sub_sq, abs_mul, mul_comm,
    abs_of_nonneg (add_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))]
  exact mul_le_mul (abs_le.2 ⟨by linarith only [h2], by linarith only [h1]⟩) (add_le_add (hR Y) (hR X))
    (add_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)) (hsNorm_nonneg _)

/-- `re tr(M X Xᴴ) = ‖√M X‖²`. -/
theorem re_trace_mul_self_conjTranspose {M : Mat} (hM : M.PosSemidef) (X : Mat) :
    (M * (X * Xᴴ)).trace.re = hsN (Rqc.msqrt M * X) := by
  rw [hsN, conjTranspose_mul, Rqc.msqrt_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (Rqc.msqrt M),
    Rqc.msqrt_mul_msqrt_of_posSemidef hM, ← Matrix.mul_assoc, trace_mul_comm Xᴴ]

theorem hsNorm_msqrt_mul_le {M : Mat} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) (Z : Mat) :
    hsNorm (Rqc.msqrt M * Z) ≤ hsNorm Z := by
  refine hsNorm_le_of_hsN_le ?_
  have h := Rqc.re_trace_mul_nonneg hM1 (posSemidef_self_mul_conjTranspose Z)
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, re_trace_mul_self_conjTranspose hM,
    trace_mul_comm Z] at h
  exact sub_nonneg.1 h

/-- The normalised and mixed state of a vector `Y` close to a unit vector `X`. -/
theorem effClose_mixId {X Y : Mat} (hX : hsNorm X = 1) (hY1 : hsNorm Y ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : hsNorm (Y - X) ≤ δ / 8) :
    1 / 4 ≤ hsN Y ∧ ((hsN Y)⁻¹ • (Y * Yᴴ)) ∈ Rqc.stateSet ι ∧
      EffClose δ (X * Xᴴ) (Rqc.mixId (δ / 2) ((hsN Y)⁻¹ • (Y * Yᴴ))) := by
  have h0 := hsNorm_nonneg Y
  have hlow : 1 - δ / 8 ≤ hsNorm Y := by
    have h := hsNorm_add_le (X - Y) Y
    have h' : hsNorm (X - Y) = hsNorm (Y - X) := by rw [hsNorm, hsNorm, hsN_sub_comm]
    rw [sub_add_cancel, hX] at h
    linarith only [h, h', hd]
  have hsq := hsNorm_sq Y
  have hN1 : hsN Y ≤ 1 := by nlinarith only [hsq, h0, hY1]
  have hN2 : 1 - δ / 4 ≤ hsN Y := by nlinarith only [hsq, hlow, hδ1, hδ]
  have hN0 : 0 < hsN Y := by linarith only [hN2, hδ1]
  have hst : ((hsN Y)⁻¹ • (Y * Yᴴ)) ∈ Rqc.stateSet ι := by
    refine ⟨(posSemidef_self_mul_conjTranspose Y).smul (inv_nonneg.2 hN0.le), ?_⟩
    rw [trace_smul, Complex.smul_re, smul_eq_mul, trace_mul_comm]
    exact inv_mul_cancel₀ hN0.ne'
  refine ⟨by linarith only [hN2, hδ1], hst, fun M hM hM1 => ?_⟩
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Rqc.card_pos_of_re_trace hst.2
  -- the three numbers
  have e1 := abs_hsN_sub_le (hsNorm_msqrt_mul_le hM hM1) Y X
  rw [hX] at e1
  have e1' : |hsN (Rqc.msqrt M * Y) - hsN (Rqc.msqrt M * X)| ≤ δ / 4 := by
    refine e1.trans ?_
    nlinarith only [hd, hY1, h0, hsNorm_nonneg (Y - X)]
  have e2 : hsN (Rqc.msqrt M * Y) ≤ hsN Y := by
    rw [← hsNorm_sq, ← hsNorm_sq]
    exact pow_le_pow_left₀ (hsNorm_nonneg _) (hsNorm_msqrt_mul_le hM hM1 Y) 2
  have e3 : 0 ≤ hsN (Rqc.msqrt M * Y) := hsN_nonneg _
  have t0 : 0 ≤ M.trace.re := by
    have h := Rqc.re_trace_mul_nonneg hM (PosSemidef.one (n := ι) (R := ℂ))
    rwa [Matrix.mul_one] at h
  have t1 : M.trace.re ≤ Fintype.card ι := by
    have h := Rqc.re_trace_mul_nonneg hM1 (PosSemidef.one (n := ι) (R := ℂ))
    rw [Matrix.mul_one, trace_sub, trace_one, Complex.sub_re, Complex.natCast_re] at h
    exact sub_nonneg.1 h
  rw [Rqc.mixId, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_add,
    trace_smul, trace_smul, trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, re_trace_mul_self_conjTranspose hM, re_trace_mul_self_conjTranspose hM]
  set y := hsN (Rqc.msqrt M * Y)
  set x := hsN (Rqc.msqrt M * X)
  have f1 : y ≤ (hsN Y)⁻¹ * y := le_mul_of_one_le_left e3 ((one_le_inv₀ hN0).2 hN1)
  have f2 : (hsN Y)⁻¹ * y ≤ 1 := by
    rw [inv_mul_le_iff₀ hN0, mul_one]
    exact e2
  have f3 : (hsN Y)⁻¹ * y ≤ y + δ / 4 := by
    have h : (hsN Y)⁻¹ * y - y = (hsN Y)⁻¹ * y * (1 - hsN Y) := by
      field_simp
    have h' : (hsN Y)⁻¹ * y * (1 - hsN Y) ≤ 1 * (1 - hsN Y) :=
      mul_le_mul_of_nonneg_right f2 (by linarith only [hN1])
    linarith only [h, h', hN2]
  have g0 : 0 ≤ δ / 2 / Fintype.card ι * M.trace.re := by positivity
  have g1 : δ / 2 / Fintype.card ι * M.trace.re ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    exact mul_le_mul_of_nonneg_left t1 (by linarith only [hδ])
  obtain ⟨a1, a2⟩ := abs_le.1 e1'
  set z := (hsN Y)⁻¹ * y
  have hz0 : 0 ≤ z := e3.trans f1
  have g2 : δ / 2 * z ≤ δ / 2 := mul_le_of_le_one_right (by linarith only [hδ]) f2
  have g3 : 0 ≤ δ / 2 * z := mul_nonneg (by linarith only [hδ]) hz0
  rw [abs_le]
  constructor
  · linarith only [a1, a2, f1, f3, g0, g1, g2, g3, hδ]
  · linarith only [a1, a2, f1, f3, g0, g1, g2, g3, hδ]

/-! ## One label -/

/-- The pattern laws of two vectors: `Σ_S (‖Π_S Y‖² − ‖Π_S X‖²)₊ ≤ ‖Y − X‖ (‖Y‖ + ‖X‖)`. -/
theorem sum_max_hsN_patProj_sub_le {P : Fin n → Mat} (hP : IsProjFamily P) (Y X : Mat) :
    ∑ S, max (hsN (patProj P S * Y) - hsN (patProj P S * X)) 0 ≤ hsNorm (Y - X) * (hsNorm Y + hsNorm X) := by
  classical
  set g : (Fin n → Bool) → ℝ := fun S => if hsN (patProj P S * X) ≤ hsN (patProj P S * Y) then 1 else 0 with hg
  have hR : ∀ Z : Mat, hsNorm (patOp P g * Z) ≤ hsNorm Z := fun Z => by
    have h := hsNorm_patOp_mul_le hP (g := g) (M := 1) (fun S => by simp only [hg]; split_ifs <;> simp) Z
    rwa [one_mul] at h
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (abs_hsN_sub_le hR Y X))
  rw [hsN_patOp_mul hP, hsN_patOp_mul hP, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [hg]
  split_ifs with h
  · rw [max_eq_left (sub_nonneg.2 h)]
    ring
  · rw [max_eq_right (sub_nonpos.2 (not_le.1 h).le)]
    ring

/-- **The filter of one label.** For `‖Y‖ ≤ 1` there is `Y'` with `‖Y'‖ ≤ 1` whose own weights decay at the rate
`bitKap p s`; the weights of a label that commutes with `P` or has overlap `b²` with it grow at most from `C a^|A|` to
`C (a + 2 s b)^|A|`; and `‖Y' − Y‖² ≤ 2 ‖Y − X‖ + η` if the pattern law of a unit vector `X` exceeds `(4/3) ν₀` by at
most `η`. -/
theorem exists_filter_step {P : Fin n → Mat} (hP : IsProjFamily P) {p s : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) {Y : Mat} (hY : hsNorm Y ≤ 1) :
    ∃ Y' : Mat, hsNorm Y' ≤ 1 ∧
      (∀ A : Finset (Fin n), hsN (regProd P A * Y') ≤ √2 * bitKap p s ^ A.card) ∧
      (∀ {P' : Fin n → Mat} {b C a : ℝ}, IsProjFamily P' → 0 ≤ b → 0 ≤ C → 0 ≤ a →
        (∀ x y, x ≠ y → Commute (P x) (P' y)) →
        ((∀ x, P x * P' x * P x = ((b ^ 2 : ℝ) : ℂ) • P x) ∨ ∀ x, Commute (P x) (P' x)) →
        (∀ A : Finset (Fin n), hsNorm (regProd P' A * Y) ≤ C * a ^ A.card) →
        ∀ A : Finset (Fin n), hsNorm (regProd P' A * Y') ≤ C * (a + 2 * s * b) ^ A.card) ∧
      ∀ {X : Mat} {η : ℝ}, hsNorm X ≤ 1 → (∑ S, max (hsN (patProj P S * X) - 4 / 3 * bitProd p S) 0 ≤ η) →
        hsN (Y' - Y) ≤ 2 * hsNorm (Y - X) + η := by
  set μ : (Fin n → Bool) → ℝ := fun S => hsN (patProj P S * Y) with hμ
  have hμ0 : ∀ S, 0 ≤ μ S := fun S => hsN_nonneg _
  have hμ1 : ∑ S, μ S ≤ 1 := by
    rw [hμ, sum_hsN_patProj_mul hP, ← hsNorm_sq]
    exact pow_le_one₀ (hsNorm_nonneg Y) hY
  set g₀ := bitCut p s μ
  have hc0 : ∀ S, 0 ≤ g₀ S := bitCut_nonneg hp.le hp1 hs hs1 hμ0
  have hc1 : ∀ S, g₀ S ≤ 1 := bitCut_le_one p s μ
  set g := bitSmooth p s g₀ with hg
  have hg0 : ∀ S, 0 ≤ g S := bitSmooth_nonneg hp.le hp1 hs hs1 hc0
  have hg1 : ∀ S, g S ≤ 1 := bitSmooth_le_one hp.le hp1 hs hs1 hc1
  have hcontr : ∀ Z : Mat, hsNorm (patOp P g * Z) ≤ hsNorm Z := fun Z => by
    have h := hsNorm_patOp_mul_le hP (g := g) (M := 1)
      (fun S => abs_le.2 ⟨by linarith only [hg0 S], hg1 S⟩) Z
    rwa [one_mul] at h
  refine ⟨patOp P g * Y, (hcontr Y).trans hY, fun A => ?_, ?_, ?_⟩
  · rw [hsN_regProd_mul_patOp_mul hP]
    refine le_trans (Finset.sum_le_sum fun S _ => ?_) (sum_filter_bitSmooth_le hp hp1 hs hs1 hμ0 hμ1 A)
    split_ifs
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hg0 S, hg1 S]) (hμ0 S)
    · exact le_rfl
  · intro P' b C a hP' hb hC ha hne hrel hw A
    rcases hrel with hx | hx
    · exact hsNorm_regProd_mul_bitSmooth_le hP hP' hne hb hx hp.le hp1 hs hs1 hc0 hc1 fun B _ => hw B
    · have hcomm : Commute (regProd P' A) (patOp P g) := by
        refine commute_patOp (fun x => ?_) g
        refine (hP'.commute_regProd fun y _ => ?_).symm
        by_cases h : x = y
        · exact h ▸ hx x
        · exact hne x y h
      rw [← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc]
      refine (hcontr _).trans ((hw A).trans (mul_le_mul_of_nonneg_left ?_ hC))
      exact pow_le_pow_left₀ ha (le_add_of_nonneg_right (by positivity)) _
  · intro X η hX hη
    have h1 : patOp P g * Y - Y = -(patOp P (fun S => 1 - g S) * Y) := by
      have h := patOp_add P (fun S => 1 - g S) g
      simp only [sub_add_cancel] at h
      rw [patOp_one] at h
      rw [eq_sub_iff_add_eq.2 h.symm, Matrix.sub_mul, Matrix.one_mul, neg_sub]
    rw [h1, hsN_neg, hsN_patOp_mul hP]
    calc ∑ S, (1 - g S) ^ 2 * hsN (patProj P S * Y) ≤ ∑ S, μ S * (1 - g S) := by
          refine Finset.sum_le_sum fun S _ => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by nlinarith only [hg0 S, hg1 S]) (hμ0 S)
      _ ≤ ∑ S, max (bitSmoothLaw p s μ S - 2 * bitProd p S) 0 := sum_one_sub_filter_le hp.le hp1 hs hs1 hμ0
      _ ≤ ∑ S, max (μ S - 2 * bitProd p S) 0 := sum_max_bitSmoothLaw_sub_le hp.le hp1 hs hs1 μ 2
      _ ≤ ∑ S, (max (μ S - hsN (patProj P S * X)) 0 + max (hsN (patProj P S * X) - 4 / 3 * bitProd p S) 0) := by
          refine Finset.sum_le_sum fun S _ => max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
          have h2 := le_max_left (μ S - hsN (patProj P S * X)) 0
          have h3 := le_max_left (hsN (patProj P S * X) - 4 / 3 * bitProd p S) 0
          have h4 : 0 ≤ bitProd p S := bitProd_nonneg hp.le hp1 S
          linarith only [h2, h3, h4]
      _ ≤ 2 * hsNorm (Y - X) + η := by
          rw [Finset.sum_add_distrib]
          refine add_le_add ((sum_max_hsN_patProj_sub_le hP Y X).trans ?_) hη
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith only [hX, hY]) (hsNorm_nonneg _)

/-! ## All labels -/

/-- The arithmetic of the loss: one more filter costs a square. -/
theorem filter_loss_arith {ε η d e : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : η ≤ ε ^ 2 / 4) (hd : d ≤ ε ^ 2 / 8)
    (he : e ^ 2 ≤ 2 * d + η) : e + d ≤ ε := by
  have h1 : e ^ 2 ≤ (3 / 4 * ε) ^ 2 := by nlinarith only [he, hη, hd, sq_nonneg ε]
  have h2 : e ≤ 3 / 4 * ε := le_of_sq_le_sq h1 (by linarith only [hε])
  nlinarith only [h2, hd, hε, hε1]

/-- **The filters of all labels in `s`.** Labels `t` have families `P t` of commuting projections; two different labels
commute on different sites, and on one site they commute or have overlap `b²`, `b ≤ 1/2`. -/
theorem exists_filter_all {τ : Type*} [DecidableEq τ] {P : τ → Fin n → Mat} (hP : ∀ t, IsProjFamily (P t))
    {b p : ℝ} (hb : 0 ≤ b) (hb2 : b ≤ 1 / 2) (hp : 0 < p) (hp1 : p < 1)
    (hne : ∀ t t' x y, x ≠ y → Commute (P t x) (P t' y))
    (hrel : ∀ t t', t ≠ t' →
      (∀ x, P t x * P t' x * P t x = ((b ^ 2 : ℝ) : ℂ) • P t x) ∨ ∀ x, Commute (P t x) (P t' x))
    {X : Mat} (hX : hsNorm X ≤ 1) {η : ℝ}
    (hη : ∀ t, ∑ S, max (hsN (patProj (P t) S * X) - 4 / 3 * bitProd p S) 0 ≤ η) (s : Finset τ) :
    ∃ Y : Mat, hsNorm Y ≤ 1 ∧
      (∀ t ∈ s, ∀ A : Finset (Fin n), hsNorm (regProd (P t) A * Y) ≤ √2 * filRate p s.card ^ A.card) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → η ≤ (ε / 8) ^ 2 ^ (s.card + 1) → hsNorm (Y - X) ≤ ε := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨X, hX, fun t ht => absurd ht (Finset.notMem_empty t), fun ε hε _ _ => ?_⟩
    rw [sub_self, hsNorm, hsN, Matrix.mul_zero, trace_zero, Complex.zero_re, Real.sqrt_zero]
    exact hε.le
  | insert t s ht ih =>
    obtain ⟨Y, hY1, hYw, hYd⟩ := ih
    set a := filRate p s.card with ha
    have ha0 : 0 ≤ a := filRate_nonneg hp hp1 _
    have ha1 : a < 1 := filRate_lt_one hp hp1 _
    have hs0 : 0 < (1 - a) / 2 := by linarith only [ha1]
    have hs1 : (1 - a) / 2 ≤ 1 := by linarith only [ha0]
    obtain ⟨Y', hY1', hown, hdam, hloss⟩ := exists_filter_step (hP t) hp hp1.le hs0.le hs1 hY1
    have hcard : (insert t s).card = s.card + 1 := Finset.card_insert_of_notMem ht
    have h2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
    refine ⟨Y', hY1', fun t' ht' A => ?_, fun ε hε hε1 hηε => ?_⟩
    · rw [hcard]
      rcases Finset.mem_insert.1 ht' with rfl | ht'
      · have hk0 : 0 < bitKap p ((1 - a) / 2) := bitKap_pos hp hp1.le hs0.le hs1
        have hle : √(bitKap p ((1 - a) / 2)) ≤ filRate p (s.card + 1) := by
          rw [filRate_succ]
          exact le_max_right _ _
        refine le_trans (Real.sqrt_le_iff.2 ⟨by positivity, (hown A).trans ?_⟩)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle _) h2)
        rw [mul_pow, Real.sq_sqrt zero_le_two, ← pow_mul, mul_comm A.card 2, pow_mul, Real.sq_sqrt hk0.le]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hk0.le _)
        exact Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
      · have hne' : t ≠ t' := fun h => ht (h ▸ ht')
        refine (hdam (hP t') hb h2 ha0 (hne t t') (hrel t t' hne') (hYw t' ht') A).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) h2)
        rw [filRate_succ, ← ha]
        refine le_max_of_le_left ?_
        nlinarith only [hb2, hs0]
    · rw [hcard] at hηε
      have hε8 : (ε ^ 2 / 8 / 8) = (ε / 8) ^ 2 := by ring
      have h3 : hsNorm (Y - X) ≤ ε ^ 2 / 8 := by
        refine hYd (ε ^ 2 / 8) (by positivity) (by nlinarith only [hε, hε1]) ?_
        rw [hε8, ← pow_mul, ← pow_succ']
        exact hηε
      have h4 : η ≤ ε ^ 2 / 4 := by
        refine hηε.trans ((pow_le_pow_of_le_one (by positivity) (by linarith only [hε1])
          (?_ : 2 ≤ 2 ^ (s.card + 1 + 1))).trans ?_)
        · exact le_self_pow₀ one_le_two (Nat.succ_ne_zero _)
        · nlinarith only [sq_nonneg ε]
      have h5 := hloss hX (hη t)
      rw [← hsNorm_sq] at h5
      have h6 := hsNorm_add_le (Y' - Y) (Y - X)
      rw [sub_add_sub_cancel] at h6
      exact h6.trans (filter_loss_arith hε hε1 h4 h3 h5)

end Generic

/-! ## The Bell patterns of a sector -/

section Sector

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The product of the site projectors of one label over `A` is the projector of the region `A`. -/
theorem regProd_latPair (hq : 1 ≤ q) (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    regProd (fun x : Fin n => latPair (q := q) α {x} i j) A = latPair α A i j :=
  latPair_eq_of_insert hq i j (regProd_empty _)
    (fun x A _ => (latPat_isProjFamily (α := α) hq i j).regProd_insert x A) A

/-- The trace of a pair projector: `tr Ω_A = D q^{-2|A|}`, `D` the dimension. -/
theorem re_trace_latPair (hq : 1 ≤ q) (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (latPair (q := q) α A i j).trace.re =
      (Fintype.card (PReg n q (r + 1) (r' + 1) × α) : ℝ) * (((q : ℝ) ^ 2)⁻¹) ^ A.card := by
  have h1 : (latPair (q := q) α A i j).trace =
      (regionEpr (q := q) A).trace * (Fintype.card (PReg n q r r' × α) : ℂ) := by
    rw [← trace_one (n := PReg n q r r' × α) (R := ℂ), ← trace_kronecker]
    exact Fintype.sum_equiv (pairSplit α i j) _ _ fun _ => rfl
  have h2 : Fintype.card (PReg n q (r + 1) (r' + 1) × α) = q ^ (2 * n) * Fintype.card (PReg n q r r' × α) := by
    rw [Fintype.card_congr (pairSplit α i j), Fintype.card_prod (Reg n q × Reg n q), Fintype.card_prod (Reg n q),
      show Fintype.card (Reg n q) = q ^ n by simp [Reg], ← pow_add, two_mul]
  rw [h1, trace_regionEpr hq, h2]
  have h3 : (q : ℂ) ^ (2 * n) * (((q : ℂ) ^ 2)⁻¹) ^ A.card * (Fintype.card (PReg n q r r' × α) : ℂ) =
      (((q : ℝ) ^ (2 * n) * (((q : ℝ) ^ 2)⁻¹) ^ A.card * (Fintype.card (PReg n q r r' × α) : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h3, Complex.ofReal_re]
  push_cast
  ring

/-- **A nearby flat state.** If for every label the Bell pattern of `σ` has a law that exceeds `4/3` times the product law
by at most `64^(−m) δ^m` with `m = mlExp k`, then `σ` is `δ`-close on effects to a positive definite state `σ'` whose
weight on every region `A` and every label is at most `9 κ^|A|` with `κ = mlKap q k < 1`. -/
theorem flat_state (q k : ℕ) (hq : 2 ≤ q) (hk2 : 2 ≤ k) : 0 < mlKap q k ∧ mlKap q k < 1 ∧
    ∀ {n r r' : ℕ}, r + r' + 2 ≤ k → ∀ {α : Type} [Fintype α] [DecidableEq α]
      {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} {δ : ℝ},
      0 < δ → δ ≤ 1 → σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) →
      PatClose q ((1 / 64 : ℝ) ^ mlExp k * δ ^ mlExp k) σ →
      ∃ σ' : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
        σ'.PosDef ∧ σ'.trace.re = 1 ∧ EffClose δ σ σ' ∧
        ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
          (latPair α A i j * σ').trace.re ≤ 9 * mlKap q k ^ A.card := by
  unfold mlKap mlExp
  have hk4 : 2 * 2 ≤ k * k := Nat.mul_le_mul hk2 hk2
  have hL1 : 1 ≤ k * k / 4 := by omega
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  set p : ℝ := ((q : ℝ) ^ 2)⁻¹ with hpdef
  have hp : 0 < p := by positivity
  have hp4 : p ≤ 1 / 4 := by
    rw [hpdef, inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith only [hq2]
  have hp1 : p < 1 := by linarith only [hp4]
  set a := filRate p (k * k / 4) with ha
  have ha2 : 1 / 2 ≤ a := half_le_filRate hp hp1 hL1
  have ha1 : a < 1 := filRate_lt_one hp hp1 _
  have ha0 : 0 < a := by linarith only [ha2]
  refine ⟨by positivity, pow_lt_one₀ ha0.le ha1 two_ne_zero, ?_⟩
  intro n r r' hk α _ _ σ δ hδ hδ1 hσ hclose
  -- a square root of the state
  set X := Rqc.msqrt σ with hXdef
  have hXX : X * Xᴴ = σ := by rw [hXdef, Rqc.msqrt_conjTranspose, Rqc.msqrt_mul_msqrt_of_posSemidef hσ.1]
  have hX1 : hsNorm X = 1 := by
    rw [hsNorm, hsN, trace_mul_comm, hXX, hσ.2, Real.sqrt_one]
  let P : Fin (r + 1) × Fin (r' + 1) → Fin n →
      Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ := fun t x => latPair α {x} t.1 t.2
  have hP : ∀ t, IsProjFamily (P t) := fun t => latPat_isProjFamily hq1 t.1 t.2
  have hη : ∀ t, ∑ S, max (hsN (patProj (P t) S * X) - 4 / 3 * bitProd p S) 0 ≤
      (1 / 64 : ℝ) ^ 2 ^ (k * k / 4 + 1) * δ ^ 2 ^ (k * k / 4 + 1) := fun t => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun S _ => ?_)) (hclose t.1 t.2)
    rw [hsN_proj_mul ((hP t).conjTranspose_patProj S) ((hP t).patProj_mul_self S), trace_mul_comm, Matrix.mul_assoc, hXX]
    rfl
  obtain ⟨Y, hY1, hYw, hYd⟩ := exists_filter_all hP (b := (q : ℝ)⁻¹) (p := p) (by positivity)
    (by rw [one_div]; exact inv_anti₀ two_pos hq2) hp hp1
    (fun t t' x y hxy => latPair_comm_of_disjoint hq1 (Finset.disjoint_singleton.2 hxy) _ _ _ _)
    (fun t t' htt => by
      by_cases h1 : t.1 = t'.1
      · exact Or.inl fun x => latPair_singleton_sandwich hq1 x (Or.inl ⟨h1, fun h2 => htt (Prod.ext h1 h2)⟩)
      · by_cases h2 : t.2 = t'.2
        · exact Or.inl fun x => latPair_singleton_sandwich hq1 x (Or.inr ⟨h1, h2⟩)
        · exact Or.inr fun x => latPair_comm_of_disjoint_label hq1 h1 h2 _ _)
    hX1.le hη Finset.univ
  have hN : (Finset.univ : Finset (Fin (r + 1) × Fin (r' + 1))).card ≤ k * k / 4 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.le_div_iff_mul_le four_pos]
    have h1 := four_mul_le_sq_add (r + 1) (r' + 1)
    have h2 : (r + 1 + (r' + 1)) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
    linarith only [h1, h2]
  have hd : hsNorm (Y - X) ≤ δ / 8 := by
    refine hYd (δ / 8) (by positivity) (by linarith only [hδ1]) ?_
    rw [← mul_pow, show 1 / 64 * δ = δ / 8 / 8 by ring]
    exact pow_le_pow_of_le_one (by positivity) (by linarith only [hδ1])
      (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hN))
  obtain ⟨hN4, hst, heff⟩ := effClose_mixId hX1 hY1 hδ hδ1 hd
  rw [hXX] at heff
  refine ⟨_, Rqc.posDef_mixId hst.1 hst.2 (by linarith only [hδ]) (by linarith only [hδ1]),
    Rqc.re_trace_mixId hst.2 _, heff, fun A i j => ?_⟩
  have hcard : (0 : ℝ) < Fintype.card (PReg n q (r + 1) (r' + 1) × α) := by
    exact_mod_cast Rqc.card_pos_of_re_trace hσ.2
  -- the weight of the filtered vector
  have hw : hsN (latPair α A i j * Y) ≤ 2 * (a ^ 2) ^ A.card := by
    have h := hYw (i, j) (Finset.mem_univ _) A
    rw [regProd_latPair hq1] at h
    have h' : hsNorm (latPair α A i j * Y) ≤ √2 * a ^ A.card :=
      h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (filRate_nonneg hp hp1 _)
        (filRate_mono hp hp1 hN) _) (Real.sqrt_nonneg 2))
    rw [← hsNorm_sq]
    refine (pow_le_pow_left₀ (hsNorm_nonneg _) h' 2).trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt zero_le_two, ← pow_mul, ← pow_mul, mul_comm A.card 2]
  have hw' : (latPair α A i j * (Y * Yᴴ)).trace.re = hsN (latPair α A i j * Y) := by
    rw [hsN_proj_mul (conjTranspose_latPair α A i j) (latPair_mul_self α hq1 A i j), trace_mul_comm Yᴴ,
      Matrix.mul_assoc]
  have hκ : p ^ A.card ≤ (a ^ 2) ^ A.card := pow_le_pow_left₀ hp.le (by nlinarith only [hp4, ha2]) _
  have hκ0 : 0 ≤ (a ^ 2) ^ A.card := by positivity
  rw [Rqc.mixId, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_add,
    trace_smul, trace_smul, trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hw', re_trace_latPair hq1, ← mul_assoc (δ / 2 / _),
    div_mul_cancel₀ _ hcard.ne', ← hpdef]
  have hinv : (hsN Y)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith only [hN4]) (by norm_num)]
    linarith only [hN4]
  have h1 : (hsN Y)⁻¹ * hsN (latPair α A i j * Y) ≤ 4 * (2 * (a ^ 2) ^ A.card) :=
    mul_le_mul hinv hw (hsN_nonneg _) (by norm_num)
  have h0 : 0 ≤ (hsN Y)⁻¹ * hsN (latPair α A i j * Y) :=
    mul_nonneg (inv_nonneg.2 (hsN_nonneg Y)) (hsN_nonneg _)
  have h2 : (1 - δ / 2) * ((hsN Y)⁻¹ * hsN (latPair α A i j * Y)) ≤ 1 * (4 * (2 * (a ^ 2) ^ A.card)) :=
    mul_le_mul (by linarith only [hδ]) h1 h0 zero_le_one
  have h3 : δ / 2 * p ^ A.card ≤ 1 * (a ^ 2) ^ A.card :=
    mul_le_mul (by linarith only [hδ1]) hκ (by positivity) zero_le_one
  linarith only [h2, h3]

end Sector

end StrongKDesign

end

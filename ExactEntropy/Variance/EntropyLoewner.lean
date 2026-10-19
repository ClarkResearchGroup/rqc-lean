import ExactEntropy.Variance.Spectral
import ExactEntropy.Variance.Klein
import ExactEntropy.Variance.AffSq

/-!
# Loewner modulus of the entropy

For Hermitian positive definite `X, Y` with `a X ⪯ Y ⪯ b X` (`0 < a ≤ b`),
`|Sm X - Sm Y| ≤ (b/a - a/b)/2 * M` whenever `M ≥ M1 (eig X)` and `M ≥ M1 (eig Y)`, where
`M1 lam = ∑ ρᵢ |log ρᵢ + S|` (`ρ = lam/∑lam`, `S = entVec lam`).  Since `M1 ≤ 2 log d`
(`M1_le_two_log`), `|Sm X - Sm Y| ≤ (b/a - a/b) log d` (`S_loewner_log`).

Proof: normalise `ρ = X/trX`, `σ = Y/trY`; then `(a/b) ρ ⪯ σ ⪯ (b/a) ρ` (as `a trX ≤ trY ≤ b trX`).
Klein in the eigenbasis of `ρ` gives `S(σ) - S(ρ) ≤ -∑ⱼ (σⱼⱼ - cρⱼ) qⱼ` with `qⱼ = log ρⱼ + S(ρ)`,
`∑ρⱼqⱼ = 0`, `c = (r + 1/r)/2`, `r = b/a`, and `|σⱼⱼ - cρⱼ| ≤ (r - 1/r)/2 · ρⱼ`.
-/

open Matrix BigOperators
open scoped ComplexOrder

namespace Variance

/-! ## Scalar entropy facts -/

/-- `∑ ρᵢ |log ρᵢ + S|` for the normalised vector `ρ = lam/∑lam`, `S = entVec lam`. -/
noncomputable def M1 {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  ∑ i, (lam i / ∑ j, lam j) * |Real.log (lam i / ∑ j, lam j) + entVec lam|

theorem entVec_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (lam : Fin d → ℝ) :
    entVec (fun i => c * lam i) = entVec lam := by
  unfold entVec
  have : ∀ i, c * lam i / ∑ j, c * lam j = lam i / ∑ j, lam j := by
    intro i
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hc]
  simp_rw [this]

theorem M1_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (lam : Fin d → ℝ) :
    M1 (fun i => c * lam i) = M1 lam := by
  unfold M1
  have : ∀ i, c * lam i / ∑ j, c * lam j = lam i / ∑ j, lam j := by
    intro i
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hc]
  simp_rw [this, entVec_smul hc]

/-- Symmetric sums only depend on the multiset of values. -/
theorem sum_eq_of_multiset {d : ℕ} {a b : Fin d → ℝ}
    (h : Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val) (f : ℝ → ℝ) :
    ∑ i, f (a i) = ∑ i, f (b i) := by
  have := congrArg (fun m => (m.map f).sum) h
  simpa [Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_def] using this

theorem entVec_eq_of_multiset {d : ℕ} {a b : Fin d → ℝ}
    (h : Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val) :
    entVec a = entVec b := by
  have hs : ∑ j, a j = ∑ j, b j := sum_eq_of_multiset h id
  unfold entVec
  rw [hs]
  exact congrArg Neg.neg (sum_eq_of_multiset h (fun x => (x / ∑ j, b j) * Real.log (x / ∑ j, b j)))

theorem M1_eq_of_multiset {d : ℕ} {a b : Fin d → ℝ}
    (h : Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val) :
    M1 a = M1 b := by
  have hs : ∑ j, a j = ∑ j, b j := sum_eq_of_multiset h id
  have he := entVec_eq_of_multiset h
  unfold M1
  rw [hs, he]
  exact sum_eq_of_multiset h
    (fun x => (x / ∑ j, b j) * |Real.log (x / ∑ j, b j) + entVec b|)

/-- eigenvalues of `c • X` are `c` times those of `X` (as multisets) -/
theorem eig_multiset_smul {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) {c : ℝ}
    (hcX : (c • X).IsHermitian) :
    Multiset.map hcX.eigenvalues Finset.univ.val
      = Multiset.map (fun i => c * hX.eigenvalues i) Finset.univ.val := by
  have hspec := spec_eq hX
  rw [Matrix.star_eq_conjTranspose] at hspec
  have h1 : c • X = (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      diagonal (fun i => ((c * hX.eigenvalues i : ℝ) : ℂ)) *
      (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h; simp [Complex.real_smul]
    · simp [h]
  have h2 : (c • X).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((c * hX.eigenvalues i : ℝ) : ℂ)) := by
    rw [h1, charpoly_conj (d := d) hX.eigenvectorUnitary.2]
    simp [charpoly_diagonal]
  have h3 := hcX.roots_charpoly_eq_eigenvalues
  rw [h2, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)] at h3
  simp only [Polynomial.roots_X_sub_C] at h3
  refine Multiset.map_injective Complex.ofReal_injective ?_
  simp only [Multiset.map_map, Function.comp_def]
  simpa [Multiset.map_map, Function.comp_def, eq_comm] using h3

theorem Sm_smul {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) {c : ℝ} (hc : 0 < c) :
    Sm (c • X) = Sm X := by
  have hcX : (c • X).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, hX.eq]
  rw [Sm_of_isHermitian hcX, Sm_of_isHermitian hX,
    entVec_eq_of_multiset (eig_multiset_smul hX hcX), entVec_smul hc.ne']

theorem M1_eig_smul {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) {c : ℝ}
    (hc : 0 < c) (hcX : (c • X).IsHermitian) :
    M1 hcX.eigenvalues = M1 hX.eigenvalues := by
  rw [M1_eq_of_multiset (eig_multiset_smul hX hcX), M1_smul hc.ne']

/-! ## `M1 ≤ 2 S ≤ 2 log d` -/

theorem ent_nonneg_le_log {d : ℕ} (hd : 0 < d) (ρ : Fin d → ℝ) (h0 : ∀ i, 0 ≤ ρ i)
    (h1 : ∑ i, ρ i = 1) :
    0 ≤ -∑ i, ρ i * Real.log (ρ i) ∧ -∑ i, ρ i * Real.log (ρ i) ≤ Real.log d := by
  have hle : ∀ i, ρ i ≤ 1 := fun i => h1 ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · rw [neg_nonneg]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h0 i)
      (Real.log_nonpos (h0 i) (hle i))
  · have key : ∀ i, -(ρ i * Real.log (ρ i)) - ρ i * Real.log d ≤ 1 / d - ρ i := by
      intro i
      rcases (h0 i).eq_or_lt with h | h
      · rw [← h]; simp
      · have hx : 0 < 1 / ((d : ℝ) * ρ i) := by positivity
        have hl := Real.log_le_sub_one_of_pos hx
        rw [one_div, Real.log_inv, Real.log_mul hdpos.ne' h.ne'] at hl
        have := mul_le_mul_of_nonneg_left hl h.le
        have e : ρ i * (((d : ℝ) * ρ i)⁻¹ - 1) = 1 / d - ρ i := by field_simp
        nlinarith
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, h1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have : (d : ℝ) * (1 / d) = 1 := by field_simp
    linarith

theorem M1_le_two_log {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ) (h0 : ∀ i, 0 ≤ lam i)
    (hpos : 0 < ∑ i, lam i) : M1 lam ≤ 2 * Real.log d := by
  set T := ∑ j, lam j with hT
  have hρ0 : ∀ i, 0 ≤ lam i / T := fun i => div_nonneg (h0 i) hpos.le
  have hρ1 : ∑ i, lam i / T = 1 := by rw [← Finset.sum_div]; exact div_self hpos.ne'
  have hle : ∀ i, lam i / T ≤ 1 := fun i => hρ1 ▸ Finset.single_le_sum (fun j _ => hρ0 j)
    (Finset.mem_univ i)
  obtain ⟨hS0, hSd⟩ := ent_nonneg_le_log hd (fun i => lam i / T) hρ0 hρ1
  have hS : entVec lam = -∑ i, lam i / T * Real.log (lam i / T) := rfl
  set S := entVec lam
  have term : ∀ i, lam i / T * |Real.log (lam i / T) + S|
      ≤ -(lam i / T * Real.log (lam i / T)) + lam i / T * S := by
    intro i
    have hl := Real.log_nonpos (hρ0 i) (hle i)
    have : |Real.log (lam i / T) + S| ≤ -Real.log (lam i / T) + S :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have := mul_le_mul_of_nonneg_left this (hρ0 i)
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => term i)
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hρ1] at hsum
  unfold M1
  linarith

/-! ## The scalar heart of the Loewner modulus -/

theorem scalar_step {d : ℕ} (lam dd : Fin d → ℝ) (h1 : ∑ i, lam i = 1) (hd1 : ∑ i, dd i = 1)
    {r : ℝ} (_hr : 0 < r) (hlo : ∀ j, r⁻¹ * lam j ≤ dd j) (hhi : ∀ j, dd j ≤ r * lam j)
    (hl0 : ∀ j, 0 ≤ lam j) :
    -∑ j, dd j * Real.log (lam j) - entVec lam ≤ (r - r⁻¹) / 2 * M1 lam := by
  have hS : entVec lam = -∑ i, lam i * Real.log (lam i) := by simp [entVec, h1]
  set S := entVec lam with hSdef
  have hq0 : ∑ j, lam j * (Real.log (lam j) + S) = 0 := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1]
    rw [hS]; ring
  have hM : M1 lam = ∑ j, lam j * |Real.log (lam j) + S| := by simp [M1, h1, hSdef]
  have hdq : -∑ j, dd j * Real.log (lam j) - S = -∑ j, dd j * (Real.log (lam j) + S) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hd1]; ring
  set c := (r + r⁻¹) / 2
  set w := (r - r⁻¹) / 2
  have hc : ∑ j, (dd j - c * lam j) * (Real.log (lam j) + S) = ∑ j, dd j * (Real.log (lam j) + S) := by
    have : ∑ j, c * lam j * (Real.log (lam j) + S) = 0 := by
      simp only [mul_assoc, ← Finset.mul_sum, hq0, mul_zero]
    simp only [sub_mul, Finset.sum_sub_distrib, this, sub_zero]
  have hb : ∀ j, |dd j - c * lam j| ≤ w * lam j := by
    intro j
    have := hl0 j
    rw [abs_le]; constructor <;> simp only [c, w] <;> nlinarith [hlo j, hhi j]
  have term : ∀ j, -((dd j - c * lam j) * (Real.log (lam j) + S))
      ≤ w * (lam j * |Real.log (lam j) + S|) := by
    intro j
    calc -((dd j - c * lam j) * (Real.log (lam j) + S))
        ≤ |(dd j - c * lam j) * (Real.log (lam j) + S)| := neg_le_abs _
      _ = |dd j - c * lam j| * |Real.log (lam j) + S| := abs_mul _ _
      _ ≤ (w * lam j) * |Real.log (lam j) + S| :=
          mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => term j)
  rw [Finset.sum_neg_distrib, hc, ← Finset.mul_sum, ← hM] at hsum
  rw [hdq]; exact hsum

/-! ## One-sided Loewner bound -/

theorem trace_re_pos {d : ℕ} (hd : 0 < d) {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) :
    0 < X.trace.re := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact (Complex.pos_iff.mp hX.trace_pos).1

theorem trace_re_smul_sub {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ} {a : ℝ}
    (h : (Y - a • X).PosSemidef) : a * X.trace.re ≤ Y.trace.re := by
  have := (Complex.nonneg_iff.mp h.trace_nonneg).1
  simp only [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re,
    smul_eq_mul] at this
  linarith

theorem trace_re_sub_smul {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ} {b : ℝ}
    (h : (b • X - Y).PosSemidef) : Y.trace.re ≤ b * X.trace.re := by
  have := (Complex.nonneg_iff.mp h.trace_nonneg).1
  simp only [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re,
    smul_eq_mul] at this
  linarith

theorem S_loewner_one {d : ℕ} (hd : 0 < d) {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h1 : (Y - a • X).PosSemidef) (h2 : (b • X - Y).PosSemidef) :
    Sm Y - Sm X ≤ (b / a - a / b) / 2 * M1 hX.1.eigenvalues := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have tX := trace_re_pos hd hX
  have tY := trace_re_pos hd hY
  have t1 := trace_re_smul_sub h1
  have t2 := trace_re_sub_smul h2
  set tx := X.trace.re
  set ty := Y.trace.re
  have hρ : ((1 / tx) • X).PosDef := hX.smul (by positivity)
  have hσ : ((1 / ty) • Y).PosDef := hY.smul (by positivity)
  set ρ := (1 / tx) • X with hρdef
  set σ := (1 / ty) • Y with hσdef
  have hρH := hρ.1
  have hσH := hσ.1
  have htrρ : ρ.trace.re = 1 := by
    simp only [hρdef, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]; field_simp; rfl
  have htrσ : σ.trace.re = 1 := by
    simp only [hσdef, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]; field_simp; rfl
  -- Loewner sandwich for the normalised states
  have hσlo : (σ - (a / b) • ρ).PosSemidef := by
    have e : σ - (a / b) • ρ
        = (1 / ty) • (Y - a • X) + (a / ty - a / b * (1 / tx)) • X := by
      simp only [hσdef, hρdef, smul_sub, smul_smul, sub_smul]
      simp only [mul_one_div]
      module
    rw [e]
    refine PosSemidef.add (h1.smul (by positivity)) (hX.posSemidef.smul ?_)
    have : a / b * (1 / tx) ≤ a / ty := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) tY]
      nlinarith
    linarith
  have hσhi : ((b / a) • ρ - σ).PosSemidef := by
    have e : (b / a) • ρ - σ
        = (1 / ty) • (b • X - Y) + (b / a * (1 / tx) - b / ty) • X := by
      simp only [hσdef, hρdef, smul_sub, smul_smul, sub_smul]
      simp only [mul_one_div]
      module
    rw [e]
    refine PosSemidef.add (h2.smul (by positivity)) (hX.posSemidef.smul ?_)
    have : b / ty ≤ b / a * (1 / tx) := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ tY (by positivity)]
      nlinarith
    linarith
  set V : Matrix (Fin d) (Fin d) ℂ := (hρH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hV
  have hVu : V ∈ Matrix.unitaryGroup (Fin d) ℂ := hρH.eigenvectorUnitary.2
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hVu
  have hVV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hVu
  set lam := hρH.eigenvalues with hlam
  have hlpos : ∀ j, 0 < lam j := hρ.eigenvalues_pos
  -- diagonal of Vᴴ ρ V
  have hdiagρ : ∀ j, ((Vᴴ * ρ * V) j j).re = lam j := by
    intro j
    have hs := spec_eq hρH
    rw [Matrix.star_eq_conjTranspose] at hs
    have : Vᴴ * ρ * V = diagonal (fun i => ((lam i : ℝ) : ℂ)) := by
      conv_lhs => rw [hs]
      calc Vᴴ * (V * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Vᴴ) * V
          = (Vᴴ * V) * diagonal (fun i => ((lam i : ℝ) : ℂ)) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hVV']; simp
    rw [this]; simp
  have hb' := fun j => diag_conj_bounds hσlo hσhi V j
  have hlam1 : ∑ j, lam j = 1 := by
    have h := congrArg Complex.re hρH.trace_eq_sum_eigenvalues
    rw [htrρ, Complex.re_sum] at h
    rw [h]; rfl
  have hsumd : ∑ j, ((Vᴴ * σ * V) j j).re = 1 := by
    have : (Vᴴ * σ * V).trace = σ.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
    have h := congrArg Complex.re this
    rw [htrσ] at h
    rw [← h, Matrix.trace, Complex.re_sum]; rfl
  have hk := klein hσ.posSemidef hρH htrσ htrρ hlpos
  have hμ1 : ∑ i, hσ.posSemidef.1.eigenvalues i = 1 := by
    have h := congrArg Complex.re hσ.posSemidef.1.trace_eq_sum_eigenvalues
    rw [htrσ, Complex.re_sum] at h
    rw [h]; rfl
  have hSσ : Sm σ = -∑ i, hσ.posSemidef.1.eigenvalues i * Real.log (hσ.posSemidef.1.eigenvalues i) := by
    rw [Sm_of_isHermitian hσH]; simp [entVec, hμ1]
  have hsc := scalar_step lam (fun j => ((Vᴴ * σ * V) j j).re) hlam1 hsumd
    (r := b / a) (by positivity)
    (fun j => by
      have := (hb' j).1
      rw [hdiagρ j] at this
      rw [inv_div]; exact this)
    (fun j => by
      have := (hb' j).2
      rw [hdiagρ j] at this
      exact this)
    (fun j => (hlpos j).le)
  have hSρ : Sm ρ = entVec lam := Sm_of_isHermitian hρH
  have hYσ : Sm Y = Sm σ := (Sm_smul hY.1 (by positivity)).symm
  have hXρ : Sm X = Sm ρ := (Sm_smul hX.1 (by positivity)).symm
  have hM := M1_eig_smul hX.1 (c := 1 / tx) (by positivity) hρH
  rw [hYσ, hXρ, hSρ, ← hM]
  rw [inv_div] at hsc
  linarith

/-! ## The Loewner modulus of the entropy -/

/-- **Loewner modulus of `Sm`**: `a X ⪯ Y ⪯ b X` ⇒ `|Sm X - Sm Y| ≤ (b/a - a/b)/2 · M` for any `M`
dominating `M1` of both spectra. -/
theorem S_loewner {d : ℕ} (hd : 0 < d) {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h1 : (Y - a • X).PosSemidef) (h2 : (b • X - Y).PosSemidef) {M : ℝ}
    (hMX : M1 hX.1.eigenvalues ≤ M) (hMY : M1 hY.1.eigenvalues ≤ M) :
    |Sm X - Sm Y| ≤ (b / a - a / b) / 2 * M := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hw : 0 ≤ (b / a - a / b) / 2 := by
    have : a / b ≤ b / a := by
      rw [div_le_div_iff₀ hb ha]; nlinarith
    linarith
  have A := S_loewner_one hd hX hY ha hab h1 h2
  have h1' : (X - b⁻¹ • Y).PosSemidef := by
    have := h2.smul (a := b⁻¹) (by positivity)
    convert this using 1
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  have h2' : (a⁻¹ • Y - X).PosSemidef := by
    have := h1.smul (a := a⁻¹) (by positivity)
    convert this using 1
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have B := S_loewner_one hd hY hX (inv_pos.mpr hb) (inv_anti₀ ha hab) h1' h2'
  have e : (a⁻¹ / b⁻¹ - b⁻¹ / a⁻¹) / 2 = (b / a - a / b) / 2 := by
    rw [inv_div_inv, inv_div_inv]
  rw [e] at B
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hMY hw]
  · nlinarith [mul_le_mul_of_nonneg_left hMX hw]

/-- `|Sm X - Sm Y| ≤ (b/a - a/b) · log d`. -/
theorem S_loewner_log {d : ℕ} (hd : 0 < d) {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h1 : (Y - a • X).PosSemidef) (h2 : (b • X - Y).PosSemidef) :
    |Sm X - Sm Y| ≤ (b / a - a / b) * Real.log d := by
  have key : ∀ {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.PosDef),
      M1 hZ.1.eigenvalues ≤ 2 * Real.log d := by
    intro Z hZ
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact M1_le_two_log hd _ (fun i => (hZ.eigenvalues_pos i).le)
      (Finset.sum_pos (fun i _ => hZ.eigenvalues_pos i) Finset.univ_nonempty)
  have := S_loewner hd hX hY ha hab h1 h2 (key hX) (key hY)
  linarith

end Variance

#print axioms Variance.M1_le_two_log
#print axioms Variance.S_loewner
#print axioms Variance.S_loewner_log

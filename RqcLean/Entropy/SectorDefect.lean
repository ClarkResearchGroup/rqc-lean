import RqcLean.Entropy.DPI
import Mathlib.LinearAlgebra.Lagrange

/-!
# The entropy defect of a central sector (Eisert's notes, Lemma 5.3, abstract form)

Let `E`, `F` be conditional expectations (`Rqc.IsCondExp`) on `Matrix ι ι ℂ` with `Fix F ⊆ Fix E` (`E ∘ F = F`,
`F ∘ E = F`), and let `Q` be an orthogonal projector with

* `Q` central in `Fix E`: `E Q = Q` and `Q` commutes with every `E`-fixed matrix;
* compression: for every `E`-fixed `σ` there is an `F`-fixed `Y` with `Q σ Q = Q Y Q`;
* `F Q ⪰ (1 − ζ) · 1` with `ζ < 1`, and `F (1 − Q) ≻ 0`;
* the index bound `X ⪯ C · F X` for all `X ⪰ 0`.

Then for every positive definite state `ρ`, with `w = re tr((1 − Q) ρ)`,

  `D(E ρ ‖ F ρ) ≤ w log C − (1 − w) log(1 − ζ)`   (`Drel_condExp_sector_le`).

This is Eisert's Lemma 5.3 (eq. (5.8)) with the concrete inputs abstracted: in the notes `E = E_B` (the mixed twirl
of `U^{⊗p} ⊗ Ū^{⊗p'}`), `F = F_B` (the independent twirl), `Q = Q_B`, `ζ = pq/(α h²)` (Lemma 5.1 and
`F_B(Ω_{ij}) = I/h²`), `C = h^{2r}`. The concrete instance is `RqcLean/Haar/MixedDefect.lean`.

Proof. `τ = E ρ` commutes with `Q`, so `τ = P τ P + Q τ Q` (`P = 1 − Q`), a mixture with weights `w`, `1 − w` of two
states `σ_P`, `σ_Q`, and `F τ = F ρ`. **Joint convexity** (`Drel_sum_smul_le_of_mem_stateSet`) bounds `D(τ‖Fτ)` by the
average of `D(σ_P‖F σ_P) ≤ log C` (index bound) and `D(σ_Q‖F σ_Q) ≤ −log(1 − ζ)`. The latter uses the **positive
lift** (Eisert (5.11)): `σ_Q = Q Y Q` with `Y` self-adjoint and `F`-fixed; `X = cfc (max · 0) Y` is `F`-fixed,
positive, commutes with `Q` and has `Q X Q = σ_Q` (`mul_cfc_eq_cfc_mul`, by Lagrange interpolation), so
`F σ_Q = F(Q) X ⪰ (1 − ζ) X ⪰ (1 − ζ) σ_Q` (bimodularity; commuting positive matrices have a positive product).

## Main results

* `Drel_le_log_of_posSemidef`: `ρ' ⪯ r ρ`, `ρ'` a state (not necessarily positive definite), `ρ ≻ 0` ⟹
  `D(ρ'‖ρ) ≤ log r`;
* `mul_aeval_add_smul`, `mul_cfc_eq_cfc_mul`: for an idempotent `Q` commuting with a self-adjoint `Y` and `f 0 = 0`,
  `Q · f(Y) = f(Q Y)`;
* `exists_posSemidef_lift` (Eisert (5.11)): the positive lift;
* `re_trace_mul_pos_of_proj`: `re tr(P ρ) > 0` for a nonzero projector `P` and `ρ ≻ 0`;
* **`Drel_condExp_sector_le`** (Lemma 5.3, abstract) and `Drel_condExp_sector_le'` (the form `≤ w log C − log(1 − ζ)`
  of eq. (5.8), for `0 ≤ ζ`);
* `SectorDefectData` (the hypotheses bundled) with `SectorDefectData.Drel_le`, and its transport along a relabelling
  of the basis, `SectorDefectData.pull` (`pullMap e E Y = (E (Y ∘ e⁻¹)) ∘ e`, `IsCondExp.pullMap`).
-/

noncomputable section

namespace Rqc

open Matrix Filter Topology Polynomial
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## `D(ρ'‖ρ) ≤ log r` for a positive semidefinite state `ρ'` -/

section DrelLog

/-- **`ρ' ⪯ r ρ` ⟹ `D(ρ'‖ρ) ≤ log r`** for a state `ρ'` (positive semidefinite, trace one) and `ρ ≻ 0`, `r > 0`.
The positive definite case is `Drel_le_log`; the general case follows by mixing `ρ'` with the identity. -/
theorem Drel_le_log_of_posSemidef {ρ' ρ : Mat} (hρ' : ρ'.PosSemidef) (htr' : ρ'.trace.re = 1) (hρ : ρ.PosDef)
    {r : ℝ} (hr : 0 < r) (hle : (r • ρ - ρ').PosSemidef) : Drel ρ' ρ ≤ Real.log r := by
  obtain ⟨l, hl, hsub⟩ := exists_pos_posSemidef_sub_smul_one_of_posDef hρ
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card_pos_of_re_trace htr'
  set K : ℝ := ((Fintype.card ι : ℝ) * l)⁻¹ with hK
  have hKpos : 0 < K := inv_pos.2 (mul_pos hN hl)
  have hmem : ρ' ∈ stateSet ι := ⟨hρ', htr'⟩
  have hL : Tendsto (fun δ => Drel (mixId δ ρ') ρ) (𝓝[>] 0) (𝓝 (Drel ρ' ρ)) :=
    (continuousOn_Drel_left ρ ρ' hmem).tendsto.comp (tendsto_mixId hmem)
  have hR : Tendsto (fun δ : ℝ => Real.log (r + δ * K)) (𝓝[>] 0) (𝓝 (Real.log r)) := by
    have h0 : ContinuousAt (fun δ : ℝ => Real.log (r + δ * K)) 0 :=
      ContinuousAt.log (by fun_prop) (by simp only [zero_mul, add_zero]; exact hr.ne')
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
  have hpd := posDef_mixId hρ' htr' hδ.1 hδ.2.le
  refine Drel_le_log hpd hρ (re_trace_mixId htr' δ) (add_pos hr (mul_pos hδ.1 hKpos)) ?_
  -- `(r + δ K) ρ − mixId δ ρ' = (1 − δ)(r ρ − ρ') + δ r ρ + δ K (ρ − l)`
  have heq : (r + δ * K) • ρ - mixId δ ρ'
      = (1 - δ) • (r • ρ - ρ') + (δ * r) • ρ + (δ * K) • (ρ - l • (1 : Mat)) := by
    have hKl : δ * K * l = δ / Fintype.card ι := by
      have hl0 : l ≠ 0 := hl.ne'
      have hN0 : (Fintype.card ι : ℝ) ≠ 0 := hN.ne'
      rw [hK]; field_simp
    simp only [mixId, smul_sub, smul_smul, hKl]
    module
  rw [heq]
  refine ((hle.smul (by linarith [hδ.2] : (0 : ℝ) ≤ 1 - δ)).add
    (hρ.posSemidef.smul (by nlinarith [hδ.1] : (0 : ℝ) ≤ δ * r))).add
    (hsub.smul (by nlinarith [hδ.1] : (0 : ℝ) ≤ δ * K))

end DrelLog

/-! ## Functional calculus and a commuting projector -/

section Lift

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- For an idempotent `Q` commuting with `Y` and a real polynomial `p`:
`Q p(Y) + p(0) (1 − Q) = p(Q Y)`. -/
theorem mul_aeval_add_smul {Q Y : Mat} (hQQ : Q * Q = Q) (hc : Commute Q Y) (p : ℝ[X]) :
    Q * aeval Y p + p.eval 0 • (1 - Q) = aeval (Q * Y) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Matrix.mul_add, eval_add, add_smul, ← hp, ← hq]
    abel
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one]
    rcases n with _ | n
    · simp only [pow_zero, mul_one, Matrix.mul_smul]
      rw [smul_sub]
      abel
    · have hQn : ∀ m : ℕ, Q ^ (m + 1) = Q := by
        intro m
        induction m with
        | zero => rw [zero_add, pow_one]
        | succ m ih => rw [pow_succ, ih, hQQ]
      rw [hc.mul_pow, hQn, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_smul, add_zero, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

/-- **`Q f(Y) = f(Q Y)`** for an idempotent `Q` commuting with a self-adjoint `Y` (with `Q Y` self-adjoint) and any
`f` with `f 0 = 0`: both sides equal a Lagrange interpolation polynomial of `f` on `spec Y ∪ spec (Q Y) ∪ {0}`. -/
theorem mul_cfc_eq_cfc_mul {Q Y : Mat} (hQQ : Q * Q = Q) (hc : Commute Q Y) (hY : IsSelfAdjoint Y)
    (hQY : IsSelfAdjoint (Q * Y)) (f : ℝ → ℝ) (hf0 : f 0 = 0) : Q * cfc f Y = cfc f (Q * Y) := by
  have hfin : (spectrum ℝ Y ∪ spectrum ℝ (Q * Y) ∪ {0}).Finite :=
    ((Matrix.finite_real_spectrum (A := Y)).union (Matrix.finite_real_spectrum (A := Q * Y))).union
      (Set.finite_singleton 0)
  set s := hfin.toFinset
  set p : ℝ[X] := Lagrange.interpolate s id f
  have hp : ∀ x ∈ s, p.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := id) (r := f) (Set.injOn_id _) hx
  have h1 : cfc f Y = aeval Y p := by
    rw [← cfc_polynomial p Y hY]
    exact cfc_congr fun x hx => (hp x (by simp [s, hx])).symm
  have h2 : cfc f (Q * Y) = aeval (Q * Y) p := by
    rw [← cfc_polynomial p (Q * Y) hQY]
    exact cfc_congr fun x hx => (hp x (by simp [s, hx])).symm
  have h0 : p.eval 0 = 0 := by rw [hp 0 (by simp [s]), hf0]
  rw [h1, h2, ← mul_aeval_add_smul hQQ hc p, h0, zero_smul, add_zero]

/-- **The positive lift** (Eisert's notes, (5.11)). Let `Q` be an orthogonal projector commuting with a Hermitian
`Y` such that `Q Y Q ⪰ 0`. Then `X = cfc (max · 0) Y` (the positive part of `Y`) is positive semidefinite,
commutes with `Q`, and `Q X Q = Q Y Q`. -/
theorem exists_posSemidef_lift {Q Y : Mat} (hQQ : Q * Q = Q) (hY : Y.IsHermitian)
    (hc : Commute Q Y) (hpsd : (Q * Y * Q).PosSemidef) :
    (cfc (fun x : ℝ => max x 0) Y).PosSemidef ∧ Commute Q (cfc (fun x : ℝ => max x 0) Y) ∧
      Q * cfc (fun x : ℝ => max x 0) Y * Q = Q * Y * Q := by
  have hYsa : IsSelfAdjoint Y := hY
  have hQYQ : Q * Y * Q = Q * Y := by rw [Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc, hQQ]
  have hQYsa : IsSelfAdjoint (Q * Y) := by rw [← hQYQ]; exact hpsd.isHermitian
  have hX : (cfc (fun x : ℝ => max x 0) Y).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.1 (cfc_nonneg fun x _ => le_max_right x 0)
  have hcX : Commute Q (cfc (fun x : ℝ => max x 0) Y) := (hc.symm.cfc_real _).symm
  refine ⟨hX, hcX, ?_⟩
  have hXQ : Q * cfc (fun x : ℝ => max x 0) Y * Q = Q * cfc (fun x : ℝ => max x 0) Y := by
    rw [Matrix.mul_assoc, ← hcX.eq, ← Matrix.mul_assoc, hQQ]
  rw [hXQ, mul_cfc_eq_cfc_mul hQQ hc hYsa hQYsa _ (by simp), hQYQ]
  have hnn : 0 ≤ Q * Y := by rw [← hQYQ]; exact Matrix.nonneg_iff_posSemidef.2 hpsd
  calc cfc (fun x : ℝ => max x 0) (Q * Y) = cfc (fun x : ℝ => x) (Q * Y) :=
        cfc_congr fun x hx => max_eq_left (spectrum_nonneg_of_nonneg hnn hx)
    _ = Q * Y := cfc_id' ℝ (Q * Y) hQYsa

/-- Commuting positive semidefinite matrices have a positive semidefinite product. -/
theorem posSemidef_mul_of_commute {A B : Mat} (hA : A.PosSemidef) (hB : B.PosSemidef) (h : Commute A B) :
    (A * B).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.1
    (Commute.mul_nonneg (Matrix.nonneg_iff_posSemidef.2 hA) (Matrix.nonneg_iff_posSemidef.2 hB) h)

end Lift

/-! ## Positivity of sector weights -/

section Weights

/-- `re tr(P ρ) > 0` for a nonzero orthogonal projector `P` and `ρ ≻ 0`. -/
theorem re_trace_mul_pos_of_proj {P ρ : Mat} (hρ : ρ.PosDef) (hPh : Pᴴ = P) (hPP : P * P = P) (hP0 : P ≠ 0) :
    0 < (P * ρ).trace.re := by
  obtain ⟨l, hl, hsub⟩ := exists_pos_posSemidef_sub_smul_one_of_posDef hρ
  have hPeq : Pᴴ * P = P := by rw [hPh, hPP]
  have hPpsd : P.PosSemidef := hPeq ▸ posSemidef_conjTranspose_mul_self P
  have h1 : 0 ≤ (P * (ρ - l • (1 : Mat))).trace.re := re_trace_mul_nonneg hPpsd hsub
  have htr0 : P.trace ≠ 0 := by
    rw [← hPeq]; exact fun h => hP0 (trace_conjTranspose_mul_self_eq_zero_iff.1 h)
  have htrnn : 0 ≤ P.trace := hPpsd.trace_nonneg
  have h2 : 0 < P.trace.re := by
    rcases (Complex.nonneg_iff.1 htrnn) with ⟨hre, him⟩
    refine lt_of_le_of_ne hre fun h => htr0 (Complex.ext ?_ ?_)
    · simpa using h.symm
    · simpa using him.symm
  have heq : (P * ρ).trace.re = (P * (ρ - l • (1 : Mat))).trace.re + l * P.trace.re := by
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, Complex.sub_re,
      Complex.real_smul, Complex.re_ofReal_mul]
    ring
  rw [heq]
  nlinarith

omit [DecidableEq ι] in
/-- A matrix whose image under a linear map is positive definite (on a nonempty index type) is nonzero. -/
theorem ne_zero_of_map_posDef [Nonempty ι] (Φ : Mat →ₗ[ℂ] Mat) {X : Mat} (h : (Φ X).PosDef) : X ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  have := h.trace_pos
  simp at this

end Weights

/-! ## Lemma 5.3, abstract form -/

section Defect

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- **The `Q`-sector bound** `F σ ⪰ (1 − ζ) σ` for an `E`-fixed `σ ⪰ 0` with `Q σ Q = σ`, from the positive lift. -/
theorem posSemidef_map_sub_of_sector {E F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) (hEF : ∀ X, E (F X) = F X)
    {Q : Mat} (hQh : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hcent : ∀ Y, E Y = Y → Commute Q Y) (hcomp : ∀ σ, E σ = σ → ∃ Y, F Y = Y ∧ Q * σ * Q = Q * Y * Q)
    {ζ : ℝ} (hFQ : (F Q - (1 - ζ) • (1 : Mat)).PosSemidef) (hζ : ζ < 1)
    {σ : Mat} (hσ : σ.PosSemidef) (hσE : E σ = σ) (hσQ : Q * σ * Q = σ) :
    (F σ - (1 - ζ) • σ).PosSemidef := by
  obtain ⟨Y₀, hY₀, hQY₀⟩ := hcomp σ hσE
  have hσh : σᴴ = σ := hσ.isHermitian
  have h1 : Q * Y₀ᴴ * Q = σ := by
    have h := congrArg conjTranspose hQY₀
    rw [hσQ, hσh] at h
    rw [h, conjTranspose_mul, conjTranspose_mul, hQh, Matrix.mul_assoc]
  -- a Hermitian `F`-fixed `Y` with `Q Y Q = σ`
  obtain ⟨Y, hYdef⟩ : ∃ Y : Mat, Y = (2⁻¹ : ℝ) • (Y₀ + Y₀ᴴ) := ⟨_, rfl⟩
  have hYF : F Y = Y := by
    rw [hYdef, LinearMap.map_smul_of_tower, map_add, hF.map_conjTranspose, hY₀]
  have hYh : Y.IsHermitian := by
    unfold IsHermitian
    rw [hYdef, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, star_trivial, add_comm]
  have hQYQ : Q * Y * Q = σ := by
    rw [hYdef, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, ← hQY₀, hσQ, h1,
      ← two_smul ℝ σ, smul_smul]
    norm_num
  have hcY : Commute Q Y := hcent Y (by rw [← hYF, hEF])
  obtain ⟨hX, hcX, hQXQ⟩ := exists_posSemidef_lift hQQ hYh hcY (by rw [hQYQ]; exact hσ)
  obtain ⟨X, hXdef⟩ : ∃ X : Mat, X = cfc (fun x : ℝ => max x 0) Y := ⟨_, rfl⟩
  rw [← hXdef] at hX hcX hQXQ
  have hXF : F X = X := by rw [hXdef]; exact hF.cfc_mem_fixed hYF _
  rw [hQYQ] at hQXQ
  have hQX : Q * X * Q = Q * X := by rw [Matrix.mul_assoc, ← hcX.eq, ← Matrix.mul_assoc, hQQ]
  have hQXσ : Q * X = σ := by rw [← hQX, hQXQ]
  have hXQσ : X * Q = σ := by rw [← hcX.eq, hQXσ]
  -- `F(Q X) = F(Q) X` and `F(X Q) = X F(Q)`
  have hm1 : F (Q * X) = F Q * X := by have h := hF.mul_right Q X; rwa [hXF] at h
  have hm2 : F (X * Q) = X * F Q := by have h := hF.mul_left X Q; rwa [hXF] at h
  have hFσ : F σ = F Q * X := by rw [← hQXσ, hm1]
  have hcFX : Commute (F Q) X := by
    show F Q * X = X * F Q
    rw [← hm1, ← hm2, hcX.eq]
  have hc1 : Commute (F Q - (1 - ζ) • (1 : Mat)) X :=
    hcFX.sub_left ((Commute.one_left X).smul_left _)
  have hA := posSemidef_mul_of_commute hFQ hX hc1
  -- `X ⪰ σ`: `X − σ = (1 − Q) X (1 − Q)`
  have hXσ : (X - σ).PosSemidef := by
    have h := hX.mul_mul_conjTranspose_same (1 - Q)
    convert h using 1
    rw [conjTranspose_sub, conjTranspose_one, hQh]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [hQXQ, hQXσ, hXQσ]
    abel
  have h1ζ : (0 : ℝ) ≤ 1 - ζ := by linarith
  have := hA.add (hXσ.smul h1ζ)
  convert this using 1
  rw [hFσ, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, smul_sub]
  abel

/-- **Eisert's Lemma 5.3, abstract form.** For conditional expectations `E`, `F` with `Fix F ⊆ Fix E`, a projector
`Q` central in `Fix E` along which `Fix E` compresses into `Fix F`, `F Q ⪰ (1 − ζ)·1` (`ζ < 1`),
`F (1 − Q) ≻ 0` and the index bound `X ⪯ C·F X`, every positive definite state `ρ` satisfies
`D(E ρ‖F ρ) ≤ w log C − (1 − w) log(1 − ζ)` with `w = re tr((1 − Q) ρ)`. -/
theorem Drel_condExp_sector_le {E F : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (hF : IsCondExp F)
    (hFE : ∀ X, F (E X) = F X)
    (hEF : ∀ X, E (F X) = F X) {Q : Mat} (hQh : Qᴴ = Q) (hQQ : Q * Q = Q) (hEQ : E Q = Q)
    (hcent : ∀ Y, E Y = Y → Commute Q Y) (hcomp : ∀ σ, E σ = σ → ∃ Y, F Y = Y ∧ Q * σ * Q = Q * Y * Q)
    {ζ : ℝ} (hζ : ζ < 1) (hFQ : (F Q - (1 - ζ) • (1 : Mat)).PosSemidef) (hFP : (F (1 - Q)).PosDef)
    {C : ℝ} (hC : 0 < C) (hidx : ∀ X : Mat, X.PosSemidef → (C • F X - X).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Drel (E ρ) (F ρ) ≤ ((1 - Q) * ρ).trace.re * Real.log C - (1 - ((1 - Q) * ρ).trace.re) * Real.log (1 - ζ) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (card_pos_of_re_trace htr)
  obtain ⟨P, hPdef⟩ : ∃ P : Mat, P = 1 - Q := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Mat, τ = E ρ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (P * ρ).trace.re := ⟨_, rfl⟩
  rw [← hPdef] at hFP ⊢
  rw [← hw, ← hτ]
  have h1ζ : 0 < 1 - ζ := by linarith
  -- algebra of `P`, `Q`
  have hPh : Pᴴ = P := by rw [hPdef, conjTranspose_sub, conjTranspose_one, hQh]
  have hPP : P * P = P := by
    rw [hPdef, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQQ]
    abel
  have hFQpd : (F Q).PosDef := by
    have h := (PosDef.one.smul h1ζ).add_posSemidef hFQ
    rwa [add_sub_cancel] at h
  have hQ0 : Q ≠ 0 := ne_zero_of_map_posDef F hFQpd
  have hP0 : P ≠ 0 := ne_zero_of_map_posDef F hFP
  -- `τ` commutes with `Q`
  have hτE : E τ = τ := by rw [hτ]; exact hE.idem ρ
  have hcτ : Commute Q τ := hcent τ hτE
  have hτpd : τ.PosDef := by rw [hτ]; exact hE.posDef hρ
  have hτtr : τ.trace.re = 1 := by rw [hτ, hE.trace, htr]
  -- the weights
  have hEP : E P = P := by rw [hPdef, map_sub, hE.map_one, hEQ]
  have hwτ : (P * τ).trace = (P * ρ).trace := by
    rw [hτ, ← hE.trace_mul P ρ, hEP]
  have hw0 : 0 < w := hw ▸ re_trace_mul_pos_of_proj hρ hPh hPP hP0
  have hw1 : 0 < 1 - w := by
    have h := re_trace_mul_pos_of_proj hρ hQh hQQ hQ0
    have : w + (Q * ρ).trace.re = 1 := by
      rw [hw, hPdef, Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, htr]; ring
    linarith
  -- the sector blocks
  obtain ⟨τP, hτP⟩ : ∃ M : Mat, M = P * τ * P := ⟨_, rfl⟩
  obtain ⟨τQ, hτQ⟩ : ∃ M : Mat, M = Q * τ * Q := ⟨_, rfl⟩
  have hτsplit : τ = τP + τQ := by
    have hPQ : P * τ * Q = 0 := by
      rw [hPdef, Matrix.mul_assoc, ← hcτ.eq, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hQQ, sub_self,
        Matrix.zero_mul]
    have hQP : Q * τ * P = 0 := by
      rw [hPdef, hcτ.eq, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hQQ, sub_self, Matrix.mul_zero]
    have h : (P + Q) * τ * (P + Q) = τ := by rw [hPdef, sub_add_cancel, Matrix.one_mul, Matrix.mul_one]
    have h2 : P * τ * P + Q * τ * Q = τ := by
      conv_rhs => rw [← h]
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hPQ, hQP, add_zero, zero_add]
    rw [hτP, hτQ, h2]
  have hτpsd := hτpd.posSemidef
  have hτPpsd : τP.PosSemidef := by
    have := hτpsd.mul_mul_conjTranspose_same P; rwa [hPh, ← hτP] at this
  have hτQpsd : τQ.PosSemidef := by
    have := hτpsd.mul_mul_conjTranspose_same Q; rwa [hQh, ← hτQ] at this
  have htrP : τP.trace.re = w := by
    rw [hτP, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP, hwτ, hw]
  have htrQ : τQ.trace.re = 1 - w := by
    have h := congrArg (fun M : Mat => M.trace.re) hτsplit
    simp only [trace_add, Complex.add_re, hτtr, htrP] at h
    linarith
  -- lower bounds by `l · F(P)` and `l · F(Q)`
  obtain ⟨l, hl, hsub⟩ := exists_pos_posSemidef_sub_smul_one_of_posDef hτpd
  have hFτP : (F τP).PosDef := by
    have h1 : (τP - l • P).PosSemidef := by
      have := hsub.mul_mul_conjTranspose_same P
      rwa [hPh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPP,
        ← hτP] at this
    have h2 := (hFP.smul hl).add_posSemidef (hF.posSemidef _ h1)
    have heq : l • F P + F (τP - l • P) = F τP := by
      rw [map_sub, LinearMap.map_smul_of_tower]; abel
    rwa [heq] at h2
  have hFτQ : (F τQ).PosDef := by
    have h1 : (τQ - l • Q).PosSemidef := by
      have := hsub.mul_mul_conjTranspose_same Q
      rwa [hQh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ,
        ← hτQ] at this
    have h2 := (hFQpd.smul hl).add_posSemidef (hF.posSemidef _ h1)
    have heq : l • F Q + F (τQ - l • Q) = F τQ := by
      rw [map_sub, LinearMap.map_smul_of_tower]; abel
    rwa [heq] at h2
  -- normalized states
  obtain ⟨σP, hσP⟩ : ∃ M : Mat, M = w⁻¹ • τP := ⟨_, rfl⟩
  obtain ⟨σQ, hσQ⟩ : ∃ M : Mat, M = (1 - w)⁻¹ • τQ := ⟨_, rfl⟩
  have hσPs : σP ∈ stateSet ι := ⟨hσP ▸ hτPpsd.smul (inv_pos.2 hw0).le, by
    rw [hσP, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, htrP, inv_mul_cancel₀ hw0.ne']⟩
  have hσQs : σQ ∈ stateSet ι := ⟨hσQ ▸ hτQpsd.smul (inv_pos.2 hw1).le, by
    rw [hσQ, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, htrQ, inv_mul_cancel₀ hw1.ne']⟩
  have hFσP : (F σP).PosDef := by
    rw [hσP, LinearMap.map_smul_of_tower]; exact hFτP.smul (inv_pos.2 hw0)
  have hFσQ : (F σQ).PosDef := by
    rw [hσQ, LinearMap.map_smul_of_tower]; exact hFτQ.smul (inv_pos.2 hw1)
  have hτmix : τ = w • σP + (1 - w) • σQ := by
    rw [hσP, hσQ, smul_smul, smul_smul, mul_inv_cancel₀ hw0.ne', mul_inv_cancel₀ hw1.ne', one_smul, one_smul,
      hτsplit]
  have hFmix : F ρ = w • F σP + (1 - w) • F σQ := by
    rw [← hFE ρ, ← hτ, hτmix, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  -- joint convexity
  have hjc : Drel τ (F ρ) ≤ w * Drel σP (F σP) + (1 - w) * Drel σQ (F σQ) := by
    have h := Drel_sum_smul_le_of_mem_stateSet (Finset.univ : Finset Bool) (fun b => bif b then w else 1 - w)
      (fun b => bif b then σP else σQ) (fun b => bif b then F σP else F σQ)
      (fun b _ => by cases b <;> simp [hw0.le, hw1.le])
      (by simp)
      (fun b _ => by cases b <;> simp [hσPs, hσQs])
      (fun b _ => by cases b <;> simp [hFσP, hFσQ])
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at h
    rw [hτmix, hFmix]
    exact h
  -- the two sector bounds
  have hbP : Drel σP (F σP) ≤ Real.log C :=
    Drel_le_log_of_posSemidef hσPs.1 hσPs.2 hFσP hC (hidx σP hσPs.1)
  have hbQ : Drel σQ (F σQ) ≤ -Real.log (1 - ζ) := by
    have hσQE : E σQ = σQ := by
      have h1 := hE.mul_right (Q * τ) Q
      rw [hEQ] at h1
      have h2 := hE.mul_left Q τ
      rw [hEQ, hτE] at h2
      rw [hσQ, LinearMap.map_smul_of_tower, hτQ, h1, h2]
    have hσQQ : Q * σQ * Q = σQ := by
      rw [hσQ, Matrix.mul_smul, Matrix.smul_mul, hτQ,
        show Q * (Q * τ * Q) * Q = (Q * Q) * τ * (Q * Q) by simp only [Matrix.mul_assoc], hQQ]
    have hsec := posSemidef_map_sub_of_sector hF hEF hQh hQQ hcent hcomp hFQ hζ hσQs.1 hσQE hσQQ
    have hle : ((1 - ζ)⁻¹ • F σQ - σQ).PosSemidef := by
      have := hsec.smul (inv_pos.2 h1ζ).le
      rwa [smul_sub, smul_smul, inv_mul_cancel₀ h1ζ.ne', one_smul] at this
    have h := Drel_le_log_of_posSemidef hσQs.1 hσQs.2 hFσQ (inv_pos.2 h1ζ) hle
    rwa [Real.log_inv] at h
  calc Drel τ (F ρ) ≤ w * Drel σP (F σP) + (1 - w) * Drel σQ (F σQ) := hjc
    _ ≤ w * Real.log C + (1 - w) * -Real.log (1 - ζ) := by
        gcongr
    _ = _ := by ring

/-- **Eisert's Lemma 5.3, eq. (5.8) form**: for `0 ≤ ζ < 1`, `D(E ρ‖F ρ) ≤ w log C − log(1 − ζ)`. -/
theorem Drel_condExp_sector_le' {E F : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (hF : IsCondExp F) (hFE : ∀ X, F (E X) = F X)
    (hEF : ∀ X, E (F X) = F X) {Q : Mat} (hQh : Qᴴ = Q) (hQQ : Q * Q = Q) (hEQ : E Q = Q)
    (hcent : ∀ Y, E Y = Y → Commute Q Y) (hcomp : ∀ σ, E σ = σ → ∃ Y, F Y = Y ∧ Q * σ * Q = Q * Y * Q)
    {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ < 1) (hFQ : (F Q - (1 - ζ) • (1 : Mat)).PosSemidef)
    (hFP : (F (1 - Q)).PosDef) {C : ℝ} (hC : 0 < C)
    (hidx : ∀ X : Mat, X.PosSemidef → (C • F X - X).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Drel (E ρ) (F ρ) ≤ ((1 - Q) * ρ).trace.re * Real.log C - Real.log (1 - ζ) := by
  have h := Drel_condExp_sector_le hE hF hFE hEF hQh hQQ hEQ hcent hcomp hζ hFQ hFP hC hidx hρ htr
  have hlog : Real.log (1 - ζ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hw : 0 ≤ ((1 - Q) * ρ).trace.re := by
    have hPh : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hQh]
    have hPP : (1 - Q) * (1 - Q) = 1 - Q := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQQ]
      abel
    have hPpsd : (1 - Q).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self (1 - Q); rwa [hPh, hPP] at this
    exact re_trace_mul_nonneg hPpsd hρ.posSemidef
  nlinarith

/-- **The hypotheses of Lemma 5.3, bundled**: conditional expectations `E`, `F` with `Fix F ⊆ Fix E`, a projector
`Q` central in `Fix E` along which `Fix E` compresses into `Fix F`, `F Q ⪰ (1 − ζ)·1` with `ζ < 1`, `F (1 − Q) ≻ 0`,
and the index bound `X ⪯ C·F X` with `C > 0`. -/
structure SectorDefectData (E F : Mat →ₗ[ℂ] Mat) (Q : Mat) (ζ C : ℝ) : Prop where
  condExp_left : IsCondExp E
  condExp_right : IsCondExp F
  right_comp_left : ∀ X, F (E X) = F X
  left_comp_right : ∀ X, E (F X) = F X
  proj_herm : Qᴴ = Q
  proj_idem : Q * Q = Q
  left_proj : E Q = Q
  central : ∀ Y, E Y = Y → Commute Q Y
  compress : ∀ σ, E σ = σ → ∃ Y, F Y = Y ∧ Q * σ * Q = Q * Y * Q
  zeta_lt : ζ < 1
  right_proj : (F Q - (1 - ζ) • (1 : Mat)).PosSemidef
  right_compl : (F (1 - Q)).PosDef
  index_pos : 0 < C
  index : ∀ X : Mat, X.PosSemidef → (C • F X - X).PosSemidef

/-- **Lemma 5.3 from bundled hypotheses**: `D(E ρ‖F ρ) ≤ w log C − (1 − w) log(1 − ζ)`, `w = re tr((1 − Q) ρ)`. -/
theorem SectorDefectData.Drel_le {E F : Mat →ₗ[ℂ] Mat} {Q : Mat} {ζ C : ℝ} (h : SectorDefectData E F Q ζ C)
    {ρ : Mat} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Drel (E ρ) (F ρ) ≤ ((1 - Q) * ρ).trace.re * Real.log C - (1 - ((1 - Q) * ρ).trace.re) * Real.log (1 - ζ) :=
  Drel_condExp_sector_le h.condExp_left h.condExp_right h.right_comp_left h.left_comp_right h.proj_herm
    h.proj_idem h.left_proj h.central h.compress h.zeta_lt h.right_proj h.right_compl h.index_pos h.index hρ htr

end Defect

/-! ## Transport along a relabelling of the basis -/

section Transport

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The pull-back `Y ↦ (E (Y ∘ e⁻¹)) ∘ e` of a linear map on `Matrix ι ι ℂ` along `e : κ ≃ ι`. -/
def pullMap (e : κ ≃ ι) (E : Mat →ₗ[ℂ] Mat) : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun Y := (E (Y.submatrix e.symm e.symm)).submatrix e e
  map_add' Y Z := by
    rw [show (Y + Z).submatrix e.symm e.symm = Y.submatrix e.symm e.symm + Z.submatrix e.symm e.symm from rfl,
      map_add]
    rfl
  map_smul' c Y := by
    rw [show (c • Y).submatrix e.symm e.symm = c • Y.submatrix e.symm e.symm from rfl, map_smul]
    rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pullMap_apply (e : κ ≃ ι) (E : Mat →ₗ[ℂ] Mat) (Y : Matrix κ κ ℂ) :
    pullMap e E Y = (E (Y.submatrix e.symm e.symm)).submatrix e e := rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem submatrix_mul_submatrix_equiv (e : κ ≃ ι) (A B : Mat) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e :=
  submatrix_mul_equiv A B e e e

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem submatrix_submatrix_symm (e : κ ≃ ι) (A : Mat) : (A.submatrix e e).submatrix e.symm e.symm = A := by
  simp [submatrix_submatrix]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem submatrix_symm_submatrix (e : κ ≃ ι) (Y : Matrix κ κ ℂ) :
    (Y.submatrix e.symm e.symm).submatrix e e = Y := by
  simp [submatrix_submatrix]

omit [DecidableEq ι] [DecidableEq κ] in
theorem trace_submatrix_equiv' (e : κ ≃ ι) (A : Mat) : (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, submatrix_apply]
  exact Equiv.sum_comp e (fun i => A i i)

/-- A conditional expectation pulls back to a conditional expectation. -/
theorem IsCondExp.pullMap (e : κ ≃ ι) {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) : IsCondExp (pullMap e E) where
  idem Y := by simp only [pullMap_apply, submatrix_submatrix_symm, hE.idem]
  map_one := by simp only [pullMap_apply, submatrix_one_equiv, hE.map_one]
  map_conjTranspose Y := by
    show (E (Yᴴ.submatrix e.symm e.symm)).submatrix e e = ((E (Y.submatrix e.symm e.symm)).submatrix e e)ᴴ
    rw [conjTranspose_submatrix, ← hE.map_conjTranspose, conjTranspose_submatrix]
  posSemidef Y hY := (hE.posSemidef _ (hY.submatrix _)).submatrix _
  mul_left A Y := by
    simp only [pullMap_apply]
    rw [← submatrix_mul_submatrix_equiv e.symm, submatrix_submatrix_symm, hE.mul_left,
      submatrix_mul_submatrix_equiv]
  mul_right Y B := by
    simp only [pullMap_apply]
    rw [← submatrix_mul_submatrix_equiv e.symm, submatrix_submatrix_symm, hE.mul_right,
      submatrix_mul_submatrix_equiv]
  trace_mul Y Z := by
    simp only [pullMap_apply]
    rw [← submatrix_symm_submatrix e Z, submatrix_mul_submatrix_equiv, trace_submatrix_equiv', hE.trace_mul,
      ← submatrix_symm_submatrix e Y, submatrix_submatrix_symm, submatrix_submatrix_symm,
      submatrix_mul_submatrix_equiv, trace_submatrix_equiv']

/-- **The hypotheses of Lemma 5.3 transport along a relabelling** `e : κ ≃ ι` of the basis. -/
theorem SectorDefectData.pull (e : κ ≃ ι) {E F : Mat →ₗ[ℂ] Mat} {Q : Mat} {ζ C : ℝ}
    (h : SectorDefectData E F Q ζ C) :
    SectorDefectData (pullMap e E) (pullMap e F) (Q.submatrix e e) ζ C where
  condExp_left := h.condExp_left.pullMap e
  condExp_right := h.condExp_right.pullMap e
  right_comp_left X := by simp only [pullMap_apply, submatrix_submatrix_symm, h.right_comp_left]
  left_comp_right X := by simp only [pullMap_apply, submatrix_submatrix_symm, h.left_comp_right]
  proj_herm := by rw [conjTranspose_submatrix, h.proj_herm]
  proj_idem := by rw [submatrix_mul_submatrix_equiv, h.proj_idem]
  left_proj := by simp only [pullMap_apply, submatrix_submatrix_symm, h.left_proj]
  central Y hY := by
    have hY' : E (Y.submatrix e.symm e.symm) = Y.submatrix e.symm e.symm := by
      have := congrArg (fun M : Matrix κ κ ℂ => M.submatrix e.symm e.symm) hY
      simpa only [pullMap_apply, submatrix_submatrix_symm] using this
    have hc := h.central _ hY'
    show Q.submatrix e e * Y = Y * Q.submatrix e e
    rw [← submatrix_symm_submatrix e Y, submatrix_mul_submatrix_equiv, submatrix_mul_submatrix_equiv, hc.eq]
  compress σ hσ := by
    have hσ' : E (σ.submatrix e.symm e.symm) = σ.submatrix e.symm e.symm := by
      have := congrArg (fun M : Matrix κ κ ℂ => M.submatrix e.symm e.symm) hσ
      simpa only [pullMap_apply, submatrix_submatrix_symm] using this
    obtain ⟨Y, hY, hQY⟩ := h.compress _ hσ'
    refine ⟨Y.submatrix e e, by simp only [pullMap_apply, submatrix_submatrix_symm, hY], ?_⟩
    rw [← submatrix_symm_submatrix e σ, submatrix_mul_submatrix_equiv, submatrix_mul_submatrix_equiv,
      submatrix_mul_submatrix_equiv, submatrix_mul_submatrix_equiv, hQY]
  zeta_lt := h.zeta_lt
  right_proj := by
    have := h.right_proj.submatrix e
    convert this using 1
    ext i j
    simp [pullMap_apply, one_apply]
  right_compl := by
    have h1 : (1 - Q.submatrix e e).submatrix e.symm e.symm = 1 - Q := by
      ext i j
      simp [one_apply]
    rw [pullMap_apply, h1]
    exact h.right_compl.submatrix e.injective
  index_pos := h.index_pos
  index X hX := by
    have := (h.index _ (hX.submatrix e.symm)).submatrix e
    convert this using 1
    ext i j
    simp [pullMap_apply]

end Transport


end Rqc

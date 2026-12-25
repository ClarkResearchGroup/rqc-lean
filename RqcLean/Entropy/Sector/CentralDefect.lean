import RqcLean.Entropy.Sector.PositiveLift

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
`F_B(Ω_{ij}) = I/h²`), `C = h^{2r}`. The concrete instance is `StrongKDesign/Tools/MixedDefect.lean`.

Proof. `τ = E ρ` commutes with `Q`, so `τ = P τ P + Q τ Q` (`P = 1 − Q`), a mixture with weights `w`, `1 − w` of two
states `σ_P`, `σ_Q`, and `F τ = F ρ`. **Joint convexity** (`Drel_sum_smul_le_of_mem_stateSet`) bounds `D(τ‖Fτ)` by the
average of `D(σ_P‖F σ_P) ≤ log C` (index bound) and `D(σ_Q‖F σ_Q) ≤ −log(1 − ζ)`. The latter uses the **positive
lift** (Eisert (5.11)): `σ_Q = Q Y Q` with `Y` self-adjoint and `F`-fixed; `X = cfc (max · 0) Y` is `F`-fixed,
positive, commutes with `Q` and has `Q X Q = σ_Q` (`mul_cfc_eq_cfc_mul`, by Lagrange interpolation), so
`F σ_Q = F(Q) X ⪰ (1 − ζ) X ⪰ (1 − ζ) σ_Q` (bimodularity; commuting positive matrices have a positive product).

## Main results

* `posSemidef_map_sub_of_sector`: the `Q`-sector bound `F σ ⪰ (1 − ζ) σ`, from the positive lift
  (`exists_posSemidef_lift`, `RqcLean/Entropy/SectorDefect.lean`);
* **`Drel_condExp_sector_le`** (Lemma 5.3, abstract) and `Drel_condExp_sector_le'` (the form `≤ w log C − log(1 − ζ)`
  of eq. (5.8), for `0 ≤ ζ`);
* `SectorDefectData` (the hypotheses bundled) with `SectorDefectData.Drel_le`, and its transport along a relabelling
  of the basis, `SectorDefectData.pull` (`pullMap`, `IsCondExp.pullMap` of `RqcLean/Entropy/SectorDefect.lean`).
-/

noncomputable section

namespace StrongKDesign

open Rqc
open Matrix Filter Topology Polynomial
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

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

end StrongKDesign

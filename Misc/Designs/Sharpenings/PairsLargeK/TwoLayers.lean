import RqcLean.Entropy.Factorization.JensenShannon

/-!
# Entropy of a block from two alternating layers

Let `A`, `B` and `F` be conditional expectations with `A ∘ F = F` and `B ∘ F = F`, and suppose that the product `A B` is
close to `F` in the Hilbert–Schmidt norm, `‖A B X − F X‖² ≤ κ ‖X‖²`. The word `A B A B ⋯ A` with `2K + 1` letters `A`
and `2K` letters `B` is the square of the self-adjoint map `(A B A)^K`, which is within `κ^K` of `F`. The tangent
inequality for the relative entropy then compares `D(ρ‖F ρ)` with the entropy to the image of the word, and the entropy
to the image of the word is at most the sum over its letters.

## Main results

* `Drel_condExp_sub_sq_le`: `(1 − 2 C ε) D(ρ‖F ρ) ≤ D(ρ‖P (P ρ))` for a trace-self-adjoint map `P` that is bimodular
  over the range of `F`, with `‖P X − F X‖² ≤ ε ‖X‖²` and `ρ ≤ C · F ρ`;
* **`Drel_condExp_le_two_layers`**: `(1 − 2 C κ^{2K}) D(ρ‖F ρ) ≤ (2K + 1) (D(ρ‖A ρ) + D(ρ‖B ρ))`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## The tangent step -/

/-- **The tangent step.** `(1 − 2 C ε) D(ρ‖F ρ) ≤ D(ρ‖P (P ρ))` for a trace-self-adjoint map `P` that is bimodular over
the range of `F`, fixes this range and has `‖P X − F X‖² ≤ ε ‖X‖²`, and `ρ ≻ 0` with `ρ ≤ C · F ρ`. -/
theorem Drel_condExp_sub_sq_le {F P : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) (hP : IsBimodSA F P)
    (hPF : ∀ X, P (F X) = F X) (hpos : ∀ X : Mat, X.PosDef → (P X).PosDef) {ε : ℝ} (hε : 0 ≤ ε)
    (hcon : ∀ X, hsN (P X - F X) ≤ ε * hsN X) {C : ℝ} (hC : 1 ≤ C) {ρ : Mat} (hρ : ρ.PosDef)
    (hρC : (C • F ρ - ρ).PosSemidef) : (1 - 2 * C * ε) * Drel ρ (F ρ) ≤ Drel ρ (P (P ρ)) := by
  set ω := F ρ with hωdef
  have hω : ω.PosDef := hF.posDef hρ
  have hωF : F ω = ω := hF.idem ρ
  have hPω : P ω = ω := hPF ρ
  have hFP : ∀ X, F (P X) = F X := fun X =>
    eq_of_trace_mul_eq fun Y => by rw [hF.trace_mul, hP.trace_mul, hPF, ← hF.trace_mul]
  have hT : IsBimodSA F (P - F) := hP.sub (hF.isBimodSA fun X => hF.idem X)
  have hbim : ∀ (f : ℝ → ℝ) (X : Mat), (P - F) (cfc f ω * X * cfc f ω) = cfc f ω * (P - F) X * cfc f ω :=
    fun f X => hT.bimod _ _ X (hF.cfc_mem_fixed hωF f) (hF.cfc_mem_fixed hωF f)
  have hsa : ∀ X Y : Mat, (((P - F) X)ᴴ * Y).trace.re = (Xᴴ * (P - F) Y).trace.re := fun X Y => by
    rw [← hT.map_conjTranspose, hT.trace_mul]
  set τ := P (P ρ) with hτdef
  have hτ : τ.PosDef := hpos _ (hpos _ hρ)
  set Y := ρ - ω with hYdef
  have hTT : (P - F) ((P - F) Y) = τ - ω := by
    simp only [LinearMap.sub_apply, hYdef, map_sub, hFP, hPF, hF.idem, hPω, hωF]
    rw [← hτdef]
    abel
  have htrace : (τ - ω).trace.re = 0 := by
    rw [trace_sub, ← hF.trace τ, hτdef, hFP, hFP, ← hωdef, sub_self, Complex.zero_re]
  have hinner : bkmInner ω ρ (τ - ω) = bkm ω ((P - F) Y) := by
    show bkmInner ω ρ (τ - ω) = bkmInner ω ((P - F) Y) ((P - F) Y)
    rw [show bkmInner ω ((P - F) Y) ((P - F) Y) = bkmInner ω Y ((P - F) ((P - F) Y)) from
      bkmInner_map_comm hω (⇑(P - F)) hbim hsa Y ((P - F) Y), hTT]
    conv_lhs => rw [show ρ = Y + ω from (sub_add_cancel ρ ω).symm]
    rw [bkmInner_add_left hω, bkmInner_self_left hω, htrace, add_zero]
  have htan := Drel_sub_Drel_le hρ.posSemidef hω hτ
  rw [hinner] at htan
  have h3 : bkm ω ((P - F) Y) ≤ ε * bkm ω Y := bkm_map_le hω (P - F) hbim hcon Y
  have h4 : bkm ω Y ≤ 2 * C * Drel ρ ω := bkm_sub_le_Drel hρ hω (by rw [hωdef, hF.trace]) hC hρC
  linarith [mul_le_mul_of_nonneg_left h4 hε]

/-! ## The word `A B A ⋯ A` -/

section Word

variable {A B F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}

omit [DecidableEq ι] in
/-- `A B A` is bimodular and trace-self-adjoint if `A` and `B` are. -/
theorem isBimodSA_conj (hA : IsBimodSA F A) (hB : IsBimodSA F B) : IsBimodSA F (A * B * A) where
  map_conjTranspose X := by
    simp only [Module.End.mul_apply, hA.map_conjTranspose, hB.map_conjTranspose]
  trace_mul X Y := by
    simp only [Module.End.mul_apply]
    rw [hA.trace_mul, hB.trace_mul, hA.trace_mul]
  bimod a b X ha hb := by
    simp only [Module.End.mul_apply, hA.bimod a b _ ha hb, hB.bimod a b _ ha hb]

/-- `‖A B A Z‖² ≤ κ² ‖Z‖²` for `F Z = 0`, if `‖A B X − F X‖² ≤ κ ‖X‖²`. -/
theorem hsN_conj_le (hA : IsCondExp A) (hB : IsCondExp B) (hF : IsCondExp F) (hAF : ∀ X, A (F X) = F X)
    (hBF : ∀ X, B (F X) = F X) {κ : ℝ} (hκ : 0 < κ) (hAB : ∀ X, hsN (A (B X) - F X) ≤ κ * hsN X) {Z : Mat}
    (hZ : F Z = 0) : hsN (A (B (A Z))) ≤ κ ^ 2 * hsN Z := by
  set W := B (A Z) with hW
  have hFW : F W = 0 := by rw [hW, hF.comp_eq_of_fixes hB hBF, hF.comp_eq_of_fixes hA hAF, hZ]
  -- `‖A W‖² ≤ κ ‖W‖²`, since `B W = W`
  have h1 : hsN (A W) ≤ κ * hsN W := by
    have h := hAB W
    rwa [hFW, sub_zero, hW, hB.idem, ← hW] at h
  -- `‖W‖² = ⟨Z, A W⟩`
  have h2 : hsN W = (Zᴴ * A W).trace.re := by
    rw [← hA.trace_mul, hA.map_conjTranspose, hW, ← hB.idem (A Z), ← hB.trace_mul, hB.map_conjTranspose, hB.idem]
    rfl
  -- Cauchy–Schwarz
  have h3 : hsN W ≤ hsNorm Z * hsNorm (A W) := h2 ▸ (le_abs_self _).trans (abs_re_trace_le Z (A W))
  have h5 : hsN W ≤ κ * hsN Z := by
    have h := sq_nonneg (κ * hsNorm Z - hsNorm (A W))
    have e : (κ * hsNorm Z - hsNorm (A W)) ^ 2 =
        κ * (κ * hsN Z) - 2 * (κ * (hsNorm Z * hsNorm (A W))) + hsN (A W) := by
      rw [← hsNorm_sq Z, ← hsNorm_sq (A W)]
      ring
    rw [e] at h
    refine le_of_mul_le_mul_left ?_ hκ
    linarith [mul_le_mul_of_nonneg_left h3 hκ.le]
  calc hsN (A W) ≤ κ * hsN W := h1
    _ ≤ κ * (κ * hsN Z) := mul_le_mul_of_nonneg_left h5 hκ.le
    _ = κ ^ 2 * hsN Z := by ring

/-- `‖(A B A)^K X − F X‖² ≤ κ^{2K} ‖X‖²`. -/
theorem hsN_conj_pow_sub_le (hA : IsCondExp A) (hB : IsCondExp B) (hF : IsCondExp F) (hAF : ∀ X, A (F X) = F X)
    (hBF : ∀ X, B (F X) = F X) {κ : ℝ} (hκ : 0 < κ) (hAB : ∀ X, hsN (A (B X) - F X) ≤ κ * hsN X) (K : ℕ) (X : Mat) :
    hsN (((A * B * A) ^ K) X - F X) ≤ κ ^ (2 * K) * hsN X := by
  induction K with
  | zero => simpa using hsN_sub_map_le hF X
  | succ K ih =>
    set Z := ((A * B * A) ^ K) X - F X with hZ
    have hfix : ∀ m : ℕ, ∀ X, F (((A * B * A) ^ m) X) = F X := by
      intro m
      induction m with
      | zero => intro X; simp
      | succ m ihm =>
        intro X
        rw [pow_succ', Module.End.mul_apply]
        simp only [Module.End.mul_apply]
        rw [hF.comp_eq_of_fixes hA hAF, hF.comp_eq_of_fixes hB hBF, hF.comp_eq_of_fixes hA hAF, ihm]
    have hFZ : F Z = 0 := by rw [hZ, map_sub, hfix, hF.idem, sub_self]
    have e : ((A * B * A) ^ (K + 1)) X - F X = A (B (A Z)) := by
      rw [pow_succ', Module.End.mul_apply, hZ]
      simp only [Module.End.mul_apply, map_sub, hAF, hBF]
    rw [e]
    refine (hsN_conj_le hA hB hF hAF hBF hκ hAB hFZ).trans ?_
    rw [show κ ^ (2 * (K + 1)) * hsN X = κ ^ 2 * (κ ^ (2 * K) * hsN X) by ring]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem posDef_conj_pow (hA : IsCondExp A) (hB : IsCondExp B) (K : ℕ) {X : Mat} (hX : X.PosDef) :
    (((A * B * A) ^ K) X).PosDef := by
  induction K with
  | zero => simpa using hX
  | succ K ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hA.posDef (hB.posDef (hA.posDef ih))

/-- The entropy to the image of the word is at most the sum over its letters. -/
theorem Drel_conj_pow_le (hA : IsCondExp A) (hB : IsCondExp B) {ρ : Mat} (hρ : ρ.PosDef) (m : ℕ) :
    Drel ρ (A (((A * B * A) ^ m) ρ)) ≤ (m + 1) * Drel ρ (A ρ) + m * Drel ρ (B ρ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hσ := hA.posDef (posDef_conj_pow hA hB m hρ)
    have e : A (((A * B * A) ^ (m + 1)) ρ) = A (B (A (((A * B * A) ^ m) ρ))) := by
      rw [pow_succ', Module.End.mul_apply]
      exact hA.idem _
    rw [e]
    have h1 := hA.Drel_map_le_add hρ (hB.posDef hσ)
    have h2 := hB.Drel_map_le_add hρ hσ
    push_cast
    linarith

/-- **Block entropy from two layers.** Let `A`, `B`, `F` be conditional expectations with `A ∘ F = F`, `B ∘ F = F` and
`‖A B X − F X‖² ≤ κ ‖X‖²`. For `ρ ≻ 0` with `ρ ≤ C · F ρ` and every `K ≥ 1`:
`(1 − 2 C κ^{2K}) D(ρ‖F ρ) ≤ (2K + 1) (D(ρ‖A ρ) + D(ρ‖B ρ))`. -/
theorem Drel_condExp_le_two_layers (hA : IsCondExp A) (hB : IsCondExp B) (hF : IsCondExp F)
    (hAF : ∀ X, A (F X) = F X) (hBF : ∀ X, B (F X) = F X) {κ : ℝ} (hκ : 0 < κ)
    (hAB : ∀ X, hsN (A (B X) - F X) ≤ κ * hsN X) {C : ℝ} (hC : 1 ≤ C) {ρ : Mat} (hρ : ρ.PosDef)
    (hρC : (C • F ρ - ρ).PosSemidef) (hDB : 0 ≤ Drel ρ (B ρ)) {K : ℕ} (hK : 0 < K) :
    (1 - 2 * C * κ ^ (2 * K)) * Drel ρ (F ρ) ≤ (2 * K + 1) * (Drel ρ (A ρ) + Drel ρ (B ρ)) := by
  have hfix : ∀ X, ((A * B * A) ^ K) (F X) = F X := by
    intro X
    clear hK
    induction K with
    | zero => simp
    | succ K ih =>
      rw [pow_succ, Module.End.mul_apply]
      simp only [Module.End.mul_apply, hAF, hBF]
      exact ih
  have h := Drel_condExp_sub_sq_le hF ((isBimodSA_conj (hA.isBimodSA hAF) (hB.isBimodSA hBF)).pow K) hfix
    (fun X hX => posDef_conj_pow hA hB K hX) (by positivity) (hsN_conj_pow_sub_le hA hB hF hAF hBF hκ hAB K) hC hρ hρC
  have e : ((A * B * A) ^ K) (((A * B * A) ^ K) ρ) = A (((A * B * A) ^ (2 * K)) ρ) := by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    rw [← Module.End.mul_apply, ← pow_add, show m + 1 + (m + 1) = 2 * m + 1 + 1 by ring,
      show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ', Module.End.mul_apply]
    exact (hA.idem _).symm
  rw [e] at h
  have h2 := Drel_conj_pow_le hA hB hρ (2 * K)
  push_cast at h2
  linarith

end Word

end StrongKDesign

end

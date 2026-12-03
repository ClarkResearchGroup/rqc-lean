import RqcLean.Entropy.Chi2
import RqcLean.Entropy.DPI
import RqcLean.Channel.Index
import RqcLean.Channel.TwirlCommute

/-!
# Block factorisation of the relative entropy (replacement for Gao–Rouzé Cor. 5.5)

Let `E₀, …, E_{M−1}` and `F` be conditional expectations on `Matrix ι ι ℂ` (`IsCondExp`) such that every `Eᵢ`
fixes the range of `F` (`Eᵢ ∘ F = F`), let `Φ = M⁻¹ Σᵢ Eᵢ` (`avgMap`), and suppose `Φ − F` contracts the
Hilbert–Schmidt norm by `λ`: `‖(Φ − F) X‖²_HS ≤ λ² ‖X‖²_HS`. For `ρ ≻ 0` with `ρ ≤ C · F ρ` (`C ≥ 1`):

* `Drel_condExp_le_avg_of_pos` (general `K ≥ 1`):
  `(1 − 2C λ^{2K}) · D(ρ‖F ρ) ≤ (2K / M) · Σᵢ D(ρ‖Eᵢ ρ)`;
* `Drel_condExp_le_avg` (when `4C λ^{2K} ≤ 1`): `D(ρ‖F ρ) ≤ (4K / M) · Σᵢ D(ρ‖Eᵢ ρ)`;
* `Drel_condExp_le_avg_blockK` (`0 ≤ λ < 1`, explicit `K`):
  `D(ρ‖F ρ) ≤ (4 / M) · max(1, ⌈ln(4C) / (2 ln(1/λ))⌉) · Σᵢ D(ρ‖Eᵢ ρ)`, with `blockK C λ` the max;
* `Drel_groupTwirl_le_avg_blockK`: the same for `F` a group twirl, with `C ≥ max(1, twirlDim)` (the index
  bound `posSemidef_smul_groupTwirl_sub` gives `ρ ≤ C · F ρ`).

The constant `4C` (instead of `24C` in the planning notes) comes from the χ²-bound `‖ρ − ω‖²_ω ≤ 2C · D(ρ‖ω)`
(`bkm_sub_le_Drel`).

**Proof.** Put `ω = F ρ`, `T = Φ^K − F = (Φ − F)^K` and `τ = Φ^{2K} ρ`. Then `τ − ω = T (T (ρ − ω))`, and the
tangent inequality (`Drel_sub_Drel_le`) gives
`D(ρ‖ω) − D(ρ‖τ) ≤ ⟨ρ, τ − ω⟩_ω = ⟨ρ − ω, T² (ρ − ω)⟩_ω = ‖T (ρ − ω)‖²_ω` (using `⟨ω, Z⟩_ω = re tr Z = 0` and
self-adjointness of `T` for the BKM inner product, `bkmInner_map_comm`). The map `T` is bimodular over the range
of `F`, which contains every `f(ω)`, so it contracts the BKM norm like the Hilbert–Schmidt norm (`bkm_map_le`):
`‖T (ρ − ω)‖²_ω ≤ λ^{2K} ‖ρ − ω‖²_ω ≤ λ^{2K} · 2C · D(ρ‖ω)`. Finally `D(ρ‖Φ^n ρ) ≤ (n / M) Σᵢ D(ρ‖Eᵢ ρ)`
(`Drel_avgMap_pow_le`), by joint convexity (`Drel_sum_smul_le`) and `D(ρ‖E σ) ≤ D(ρ‖E ρ) + D(ρ‖σ)`
(`IsCondExp.Drel_map_le_add`). The `1/M` comes from this convexity step (the printed GR (56) has no `1/M`; it
follows from GR's proof in this way).

Supporting API: `IsBimodSA F L` (a map commuting with `ᴴ`, self-adjoint for the trace pairing and bimodular
over the fixed points of `F`), closed under differences and powers; conditional expectations fixing the range of
`F` are instances (`IsCondExp.isBimodSA`), and so is `avgMap` (`isBimodSA_avgMap`);
`IsCondExp.comp_eq_of_fixes` (`F ∘ E = F` when `E ∘ F = F`); `sub_pow_eq_pow_sub` (`(p − f)^n = p^n − f`).
-/

noncomputable section

namespace Rqc

open Matrix MeasureTheory
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## Algebraic preliminaries -/

section Algebra

/-- `f · pᵐ = f` when `f · p = f`, in any monoid. -/
theorem mul_pow_eq_of_mul_eq {R : Type*} [Monoid R] {p f : R} (h : f * p = f) (m : ℕ) : f * p ^ m = f := by
  induction m with
  | zero => rw [pow_zero, mul_one]
  | succ m ih => rw [pow_succ, ← mul_assoc, ih, h]

/-- `pᵐ · f = f` when `p · f = f`, in any monoid. -/
theorem pow_mul_eq_of_mul_eq {R : Type*} [Monoid R] {p f : R} (h : p * f = f) (m : ℕ) : p ^ m * f = f := by
  induction m with
  | zero => rw [pow_zero, one_mul]
  | succ m ih => rw [pow_succ, mul_assoc, h, ih]

/-- `(p − f)ⁿ = pⁿ − f` for `n ≥ 1` when `p f = f p = f f = f` (`f` a projection absorbed by `p`). -/
theorem sub_pow_eq_pow_sub {R : Type*} [Ring R] {p f : R} (hpf : p * f = f) (hfp : f * p = f) (hff : f * f = f)
    {n : ℕ} (hn : 0 < n) : (p - f) ^ n = p ^ n - f := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction n with
  | zero => rw [zero_add, pow_one, pow_one]
  | succ n ih =>
    rw [pow_succ' _ (n + 1), ih (Nat.succ_pos n), mul_sub, sub_mul, sub_mul, hpf, mul_pow_eq_of_mul_eq hfp,
      hff, ← pow_succ']
    abel

end Algebra

/-! ## Bimodular, trace-self-adjoint maps -/

section Bimod

/-- `L` commutes with `ᴴ`, is self-adjoint for the trace pairing `(X, Y) ↦ tr(X Y)`, and is a bimodule map over
the fixed points of `F`: `L (a X b) = a (L X) b` whenever `F a = a` and `F b = b`. -/
structure IsBimodSA (F L : Mat →ₗ[ℂ] Mat) : Prop where
  map_conjTranspose : ∀ X, L Xᴴ = (L X)ᴴ
  trace_mul : ∀ X Y, (L X * Y).trace = (X * L Y).trace
  bimod : ∀ a b X, F a = a → F b = b → L (a * X * b) = a * L X * b

/-- A conditional expectation `E` that fixes the range of `F` (`E (F X) = F X`) is bimodular over the range of
`F` and trace-self-adjoint. -/
theorem IsCondExp.isBimodSA {F E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (hEF : ∀ X, E (F X) = F X) :
    IsBimodSA F E where
  map_conjTranspose := hE.map_conjTranspose
  trace_mul := hE.trace_mul
  bimod a b X ha hb := by
    have ha' : E a = a := by rw [← ha, hEF]
    have hb' : E b = b := by rw [← hb, hEF]
    calc E (a * X * b) = E (E a * (X * E b)) := by rw [ha', hb', Matrix.mul_assoc]
      _ = E a * E (X * E b) := hE.mul_left _ _
      _ = a * E X * b := by rw [hE.mul_right, ha', hb', Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem IsBimodSA.sub {F L L' : Mat →ₗ[ℂ] Mat} (h : IsBimodSA F L) (h' : IsBimodSA F L') :
    IsBimodSA F (L - L') where
  map_conjTranspose X := by
    simp only [LinearMap.sub_apply, conjTranspose_sub, h.map_conjTranspose, h'.map_conjTranspose]
  trace_mul X Y := by
    simp only [LinearMap.sub_apply, Matrix.sub_mul, Matrix.mul_sub, trace_sub, h.trace_mul, h'.trace_mul]
  bimod a b X ha hb := by
    simp only [LinearMap.sub_apply, h.bimod a b X ha hb, h'.bimod a b X ha hb, Matrix.mul_sub, Matrix.sub_mul]

omit [DecidableEq ι] in
theorem IsBimodSA.pow {F L : Mat →ₗ[ℂ] Mat} (h : IsBimodSA F L) (m : ℕ) : IsBimodSA F (L ^ m) := by
  induction m with
  | zero =>
    exact ⟨fun X => by simp, fun X Y => by simp, fun a b X _ _ => by simp⟩
  | succ m ih =>
    refine ⟨fun X => ?_, fun X Y => ?_, fun a b X ha hb => ?_⟩
    · rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, h.map_conjTranspose, ih.map_conjTranspose]
    · calc ((L ^ (m + 1)) X * Y).trace = ((L ^ m) (L X) * Y).trace := by rw [pow_succ, Module.End.mul_apply]
        _ = (L X * (L ^ m) Y).trace := ih.trace_mul _ _
        _ = (X * L ((L ^ m) Y)).trace := h.trace_mul _ _
        _ = (X * (L ^ (m + 1)) Y).trace := by rw [pow_succ', Module.End.mul_apply]
    · rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, h.bimod a b X ha hb, ih.bimod a b _ ha hb]

end Bimod

/-! ## Conditional expectations: functional calculus and composition -/

section CondExp

omit [DecidableEq ι] in
/-- Two matrices with the same trace pairing against every matrix are equal. -/
theorem eq_of_trace_mul_eq {A B : Mat} (h : ∀ Y : Mat, (A * Y).trace = (B * Y).trace) : A = B := by
  have h0 : ((A - B) * (A - B)ᴴ).trace = 0 := by rw [Matrix.sub_mul, trace_sub, h, sub_self]
  exact sub_eq_zero.mp (trace_mul_conjTranspose_self_eq_zero_iff.mp h0)

/-- If a CE `E` fixes the range of the CE `F` (`E ∘ F = F`), then `F ∘ E = F`. -/
theorem IsCondExp.comp_eq_of_fixes {F E : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) (hE : IsCondExp E)
    (hEF : ∀ X, E (F X) = F X) (X : Mat) : F (E X) = F X :=
  eq_of_trace_mul_eq fun Y => by rw [hF.trace_mul, hE.trace_mul, hEF, ← hF.trace_mul]

end CondExp

/-! ## The averaged map `Φ = M⁻¹ Σᵢ Eᵢ` -/

section Avg

variable {M : ℕ}

/-- The average `Φ = M⁻¹ Σᵢ Eᵢ` of a family of linear maps. -/
def avgMap (E : Fin M → Mat →ₗ[ℂ] Mat) : Mat →ₗ[ℂ] Mat := (M : ℂ)⁻¹ • ∑ i, E i

omit [Fintype ι] [DecidableEq ι] in
theorem avgMap_apply (E : Fin M → Mat →ₗ[ℂ] Mat) (X : Mat) :
    avgMap E X = ∑ i, (M : ℝ)⁻¹ • E i X := by
  have e : (M : ℂ)⁻¹ = (((M : ℝ)⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [avgMap, LinearMap.smul_apply, LinearMap.sum_apply, e, Complex.coe_smul, Finset.smul_sum]

omit [Fintype ι] [DecidableEq ι] in
/-- `Σᵢ M⁻¹ • Y = Y` over `Fin M`, `M ≥ 1`. -/
theorem sum_inv_smul_const (hM : 0 < M) (Y : Mat) : ∑ _i : Fin M, (M : ℝ)⁻¹ • Y = Y := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_smul]

omit [Fintype ι] [DecidableEq ι] in
/-- `Φ Y = Y` when every `Eᵢ` fixes `Y`. -/
theorem avgMap_apply_of_fixed (hM : 0 < M) {E : Fin M → Mat →ₗ[ℂ] Mat} {Y : Mat} (h : ∀ i, E i Y = Y) :
    avgMap E Y = Y := by
  simp only [avgMap_apply, h]
  exact sum_inv_smul_const hM Y

theorem trace_avgMap (hM : 0 < M) {E : Fin M → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i)) (X : Mat) :
    (avgMap E X).trace = X.trace := by
  have ht : ∀ i, (E i X).trace = X.trace := fun i => (hE i).trace X
  rw [avgMap_apply, trace_sum]
  simp only [trace_smul, ht]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_smul]

theorem trace_avgMap_pow (hM : 0 < M) {E : Fin M → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i)) (m : ℕ)
    (X : Mat) : ((avgMap E ^ m) X).trace = X.trace := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Module.End.mul_apply, trace_avgMap hM hE, ih]

theorem posDef_avgMap_pow (hM : 0 < M) {E : Fin M → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i)) (m : ℕ)
    {X : Mat} (hX : X.PosDef) : ((avgMap E ^ m) X).PosDef := by
  induction m with
  | zero => simpa using hX
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine posDef_map_of_unital (avgMap E) (fun Y hY => ?_) (avgMap_apply_of_fixed hM fun i => (hE i).map_one) ih
    rw [avgMap_apply]
    exact posSemidef_sum_smul Finset.univ (fun _ => (M : ℝ)⁻¹) (fun i => E i Y)
      (fun i _ => inv_nonneg.2 (Nat.cast_nonneg M)) fun i _ => (hE i).posSemidef Y hY

/-- `Φ` is bimodular over the range of `F` and trace-self-adjoint when every `Eᵢ` is a CE fixing the range of
`F`. -/
theorem isBimodSA_avgMap {F : Mat →ₗ[ℂ] Mat} {E : Fin M → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i))
    (hEF : ∀ i X, E i (F X) = F X) : IsBimodSA F (avgMap E) where
  map_conjTranspose X := by
    have hc : ∀ i, E i Xᴴ = (E i X)ᴴ := fun i => (hE i).map_conjTranspose X
    simp only [avgMap_apply, conjTranspose_sum, conjTranspose_smul, star_trivial, hc]
  trace_mul X Y := by
    have ht : ∀ i, (E i X * Y).trace = (X * E i Y).trace := fun i => (hE i).trace_mul X Y
    simp only [avgMap_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum,
      trace_smul, ht]
  bimod a b X ha hb := by
    have hb' : ∀ i, E i (a * X * b) = a * E i X * b := fun i => ((hE i).isBimodSA (hEF i)).bimod a b X ha hb
    simp only [avgMap_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hb']

/-- **Entropy of the iterated average**: `D(ρ‖Φⁿ ρ) ≤ (n / M) Σᵢ D(ρ‖Eᵢ ρ)` for conditional expectations `Eᵢ`
and `ρ ≻ 0` (joint convexity and `D(ρ‖E σ) ≤ D(ρ‖E ρ) + D(ρ‖σ)`). -/
theorem Drel_avgMap_pow_le (hM : 0 < M) {E : Fin M → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i)) {ρ : Mat}
    (hρ : ρ.PosDef) (n : ℕ) :
    Drel ρ ((avgMap E ^ n) ρ) ≤ (n : ℝ) / M * ∑ i, Drel ρ (E i ρ) := by
  induction n with
  | zero => simp [Drel_self]
  | succ n ih =>
    set σ := (avgMap E ^ n) ρ with hσdef
    have hσ : σ.PosDef := posDef_avgMap_pow hM hE n hρ
    have hr0 : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg M)
    have h1 : Drel ρ (avgMap E σ) ≤ ∑ i, (M : ℝ)⁻¹ * Drel ρ (E i σ) := by
      have h := Drel_sum_smul_le Finset.univ (fun _ => (M : ℝ)⁻¹) (fun _ => ρ) (fun i => E i σ)
        (fun _ _ => hr0) (by
          show ∑ _i : Fin M, (M : ℝ)⁻¹ = 1
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.2 hM.ne')]) (fun _ _ => hρ) (fun i _ => (hE i).posDef hσ)
      beta_reduce at h
      rwa [sum_inv_smul_const hM, ← avgMap_apply E σ] at h
    have h2 : ∑ i, (M : ℝ)⁻¹ * Drel ρ (E i σ) ≤ ∑ i, (M : ℝ)⁻¹ * (Drel ρ (E i ρ) + Drel ρ σ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hE i).Drel_map_le_add hρ hσ) hr0
    have h3 : ∑ i, (M : ℝ)⁻¹ * (Drel ρ (E i ρ) + Drel ρ σ)
        = (M : ℝ)⁻¹ * ∑ i, Drel ρ (E i ρ) + Drel ρ σ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_mul]
    have e : (avgMap E ^ (n + 1)) ρ = avgMap E σ := by rw [pow_succ', Module.End.mul_apply]
    rw [e]
    have e2 : ((n + 1 : ℕ) : ℝ) / M * ∑ i, Drel ρ (E i ρ)
        = (M : ℝ)⁻¹ * ∑ i, Drel ρ (E i ρ) + (n : ℝ) / M * ∑ i, Drel ρ (E i ρ) := by
      push_cast; ring
    rw [e2]
    linarith

end Avg

/-! ## Block factorisation -/

section BlockFactor

variable {M : ℕ}

/-- **Block factorisation, general `K`.** Let `Eᵢ` (`i < M`) and `F` be conditional expectations with
`Eᵢ ∘ F = F`, `Φ = M⁻¹ Σᵢ Eᵢ`, and `‖(Φ − F) X‖²_HS ≤ λ² ‖X‖²_HS`. For `ρ ≻ 0` with `ρ ≤ C · F ρ`, `C ≥ 1`, and
every `K ≥ 1`: `(1 − 2C λ^{2K}) · D(ρ‖F ρ) ≤ (2K / M) · Σᵢ D(ρ‖Eᵢ ρ)`. -/
theorem Drel_condExp_le_avg_of_pos (hM : 0 < M) {E : Fin M → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i))
    {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) (hEF : ∀ i X, E i (F X) = F X) {lam : ℝ}
    (hS : ∀ X : Mat, (((avgMap E - F) X)ᴴ * (avgMap E - F) X).trace.re ≤ lam ^ 2 * (Xᴴ * X).trace.re)
    {C : ℝ} (hC : 1 ≤ C) {ρ : Mat} (hρ : ρ.PosDef) (hρC : (C • F ρ - ρ).PosSemidef) {K : ℕ} (hK : 0 < K) :
    (1 - 2 * C * lam ^ (2 * K)) * Drel ρ (F ρ) ≤ 2 * K / M * ∑ i, Drel ρ (E i ρ) := by
  set ω := F ρ with hωdef
  have hω : ω.PosDef := hF.posDef hρ
  have hωF : F ω = ω := hF.idem ρ
  -- algebra of `Φ = avgMap E` and `F`
  have hΦF : avgMap E * F = F := LinearMap.ext fun X => by
    rw [Module.End.mul_apply]; exact avgMap_apply_of_fixed hM fun i => hEF i X
  have hFE : ∀ i X, F (E i X) = F X := fun i => hF.comp_eq_of_fixes (hE i) (hEF i)
  have hFΦ : F * avgMap E = F := LinearMap.ext fun X => by
    rw [Module.End.mul_apply, avgMap_apply, map_sum]
    simp only [LinearMap.map_smul_of_tower, hFE]
    exact sum_inv_smul_const hM (F X)
  have hFF : F * F = F := LinearMap.ext fun X => hF.idem X
  set T := avgMap E ^ K - F with hTdef
  have hT : T = (avgMap E - F) ^ K := (sub_pow_eq_pow_sub hΦF hFΦ hFF hK).symm
  have hTT : T * T = avgMap E ^ (K + K) - F := by
    rw [hT, ← pow_add, sub_pow_eq_pow_sub hΦF hFΦ hFF (by omega)]
  -- bimodularity and self-adjointness of `T`
  have hTb : IsBimodSA F T :=
    ((isBimodSA_avgMap hE hEF).pow K).sub (hF.isBimodSA fun X => hF.idem X)
  have hbim : ∀ (f : ℝ → ℝ) (X : Mat), T (cfc f ω * X * cfc f ω) = cfc f ω * T X * cfc f ω :=
    fun f X => hTb.bimod _ _ X (hF.cfc_mem_fixed hωF f) (hF.cfc_mem_fixed hωF f)
  have hsa : ∀ X Y : Mat, ((T X)ᴴ * Y).trace.re = (Xᴴ * T Y).trace.re := fun X Y => by
    rw [← hTb.map_conjTranspose, hTb.trace_mul]
  -- the Hilbert–Schmidt contraction of `T = (Φ − F)^K`
  have hcon : ∀ X : Mat, ((T X)ᴴ * T X).trace.re ≤ lam ^ (2 * K) * (Xᴴ * X).trace.re := by
    have key : ∀ (m : ℕ) (X : Mat), ((((avgMap E - F) ^ m) X)ᴴ * ((avgMap E - F) ^ m) X).trace.re
        ≤ (lam ^ 2) ^ m * (Xᴴ * X).trace.re := by
      intro m
      induction m with
      | zero => intro X; simp
      | succ m ih =>
        intro X
        rw [pow_succ', Module.End.mul_apply]
        calc _ ≤ lam ^ 2 * ((((avgMap E - F) ^ m) X)ᴴ * ((avgMap E - F) ^ m) X).trace.re := hS _
          _ ≤ lam ^ 2 * ((lam ^ 2) ^ m * (Xᴴ * X).trace.re) :=
            mul_le_mul_of_nonneg_left (ih X) (sq_nonneg lam)
          _ = (lam ^ 2) ^ (m + 1) * (Xᴴ * X).trace.re := by ring
    intro X
    rw [pow_mul, hT]
    exact key K X
  -- the tangent step
  set τ := (avgMap E ^ (K + K)) ρ with hτdef
  have hτ : τ.PosDef := posDef_avgMap_pow hM hE _ hρ
  set Y := ρ - ω with hYdef
  have hτω : T (T Y) = τ - ω := by
    have hfix : (avgMap E ^ (K + K)) ω = ω := by
      rw [hωdef, ← Module.End.mul_apply, pow_mul_eq_of_mul_eq hΦF]
    rw [← Module.End.mul_apply, hTT, LinearMap.sub_apply, hYdef, map_sub, map_sub, hfix, hωF, ← hωdef,
      ← hτdef]
    abel
  have htrace : (τ - ω).trace.re = 0 := by
    rw [trace_sub, hτdef, trace_avgMap_pow hM hE, hωdef, hF.trace, sub_self, Complex.zero_re]
  have hinner : bkmInner ω ρ (τ - ω) = bkm ω (T Y) := by
    show bkmInner ω ρ (τ - ω) = bkmInner ω (T Y) (T Y)
    have eρ : ρ = Y + ω := (sub_add_cancel ρ ω).symm
    rw [bkmInner_map_comm hω T hbim hsa, hτω]
    conv_lhs => rw [eρ]
    rw [bkmInner_add_left hω, bkmInner_self_left hω, htrace, add_zero]
  have htan := Drel_sub_Drel_le hρ.posSemidef hω hτ
  rw [hinner] at htan
  -- BKM contraction and the χ² bound
  have hc0 : 0 ≤ lam ^ (2 * K) := by rw [pow_mul]; positivity
  have h3 : bkm ω (T Y) ≤ lam ^ (2 * K) * bkm ω Y := bkm_map_le hω T hbim hcon Y
  have h4 : bkm ω Y ≤ 2 * C * Drel ρ ω :=
    bkm_sub_le_Drel hρ hω (by rw [hωdef, hF.trace]) hC hρC
  have h5 : lam ^ (2 * K) * bkm ω Y ≤ lam ^ (2 * K) * (2 * C * Drel ρ ω) :=
    mul_le_mul_of_nonneg_left h4 hc0
  -- the convexity step
  have h6 : Drel ρ τ ≤ ((K + K : ℕ) : ℝ) / M * ∑ i, Drel ρ (E i ρ) := Drel_avgMap_pow_le hM hE hρ (K + K)
  have e6 : ((K + K : ℕ) : ℝ) / M * ∑ i, Drel ρ (E i ρ) = 2 * K / M * ∑ i, Drel ρ (E i ρ) := by
    push_cast; ring
  rw [e6] at h6
  linarith

/-- **Block factorisation (Gao–Rouzé Cor. 5.5 replacement).** Under the hypotheses of
`Drel_condExp_le_avg_of_pos`, if `4C λ^{2K} ≤ 1` then `D(ρ‖F ρ) ≤ (4K / M) · Σᵢ D(ρ‖Eᵢ ρ)`. -/
theorem Drel_condExp_le_avg (hM : 0 < M) {E : Fin M → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i))
    {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) (hEF : ∀ i X, E i (F X) = F X) {lam : ℝ}
    (hS : ∀ X : Mat, (((avgMap E - F) X)ᴴ * (avgMap E - F) X).trace.re ≤ lam ^ 2 * (Xᴴ * X).trace.re)
    {C : ℝ} (hC : 1 ≤ C) {ρ : Mat} (hρ : ρ.PosDef) (hρC : (C • F ρ - ρ).PosSemidef) {K : ℕ}
    (hK : 4 * C * lam ^ (2 * K) ≤ 1) :
    Drel ρ (F ρ) ≤ 4 * K / M * ∑ i, Drel ρ (E i ρ) := by
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, mul_zero, pow_zero, mul_one] at hK; linarith
    · exact h
  have h := Drel_condExp_le_avg_of_pos hM hE hF hEF hS hC hρ hρC hKpos
  have hω : (F ρ).PosDef := hF.posDef hρ
  have hD : 0 ≤ Drel ρ (F ρ) := by
    have h1 := bkm_sub_le_Drel hρ hω (by rw [hF.trace]) hC hρC
    have h2 := bkm_nonneg hω (ρ - F ρ)
    nlinarith
  have e : 4 * (K : ℝ) / M * ∑ i, Drel ρ (E i ρ) = 2 * (2 * K / M * ∑ i, Drel ρ (E i ρ)) := by ring
  rw [e]
  nlinarith

/-- The explicit number of rounds `K = max(1, ⌈ln(4C) / (2 ln(1/λ))⌉)`. -/
def blockK (C lam : ℝ) : ℕ := max 1 ⌈Real.log (4 * C) / (2 * Real.log (1 / lam))⌉₊

theorem one_le_blockK (C lam : ℝ) : 1 ≤ blockK C lam := le_max_left _ _

/-- `4C λ^{2K} ≤ 1` for `K = blockK C λ`, `C ≥ 1`, `0 ≤ λ < 1`. -/
theorem four_mul_pow_blockK_le {C lam : ℝ} (hC : 1 ≤ C) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    4 * C * lam ^ (2 * blockK C lam) ≤ 1 := by
  set K := blockK C lam with hKdef
  have hK1 : 1 ≤ K := one_le_blockK C lam
  rcases h0.eq_or_lt with hz | hpos
  · rw [← hz, zero_pow (by omega), mul_zero]; exact zero_le_one
  have hL : 0 < Real.log (1 / lam) := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hpos).2 h1)
  have hlog : Real.log lam = - Real.log (1 / lam) := by rw [one_div, Real.log_inv, neg_neg]
  have hceil : Real.log (4 * C) / (2 * Real.log (1 / lam)) ≤ K :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  rw [div_le_iff₀ (mul_pos two_pos hL)] at hceil
  have h4C : 0 < 4 * C := by linarith
  have hprod : 0 < 4 * C * lam ^ (2 * K) := mul_pos h4C (pow_pos hpos _)
  have hle : Real.log (4 * C * lam ^ (2 * K)) ≤ 0 := by
    rw [Real.log_mul h4C.ne' (pow_pos hpos _).ne', Real.log_pow, hlog]
    push_cast
    linarith
  calc 4 * C * lam ^ (2 * K) = Real.exp (Real.log (4 * C * lam ^ (2 * K))) := (Real.exp_log hprod).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.2 hle
    _ = 1 := Real.exp_zero

/-- **Block factorisation with explicit constant.** Let `Eᵢ` (`i < M`) and `F` be conditional expectations
with `Eᵢ ∘ F = F`, `Φ = M⁻¹ Σᵢ Eᵢ`, `‖(Φ − F) X‖²_HS ≤ λ² ‖X‖²_HS` with `0 ≤ λ < 1`. For `ρ ≻ 0` with
`ρ ≤ C · F ρ`, `C ≥ 1`:
`D(ρ‖F ρ) ≤ (4 / M) · max(1, ⌈ln(4C) / (2 ln(1/λ))⌉) · Σᵢ D(ρ‖Eᵢ ρ)`. -/
theorem Drel_condExp_le_avg_blockK (hM : 0 < M) {E : Fin M → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i))
    {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) (hEF : ∀ i X, E i (F X) = F X) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1)
    (hS : ∀ X : Mat, (((avgMap E - F) X)ᴴ * (avgMap E - F) X).trace.re ≤ lam ^ 2 * (Xᴴ * X).trace.re)
    {C : ℝ} (hC : 1 ≤ C) {ρ : Mat} (hρ : ρ.PosDef) (hρC : (C • F ρ - ρ).PosSemidef) :
    Drel ρ (F ρ) ≤ 4 * (blockK C lam : ℝ) / M * ∑ i, Drel ρ (E i ρ) :=
  Drel_condExp_le_avg hM hE hF hEF hS hC hρ hρC (four_mul_pow_blockK_le hC hlam0 hlam1)

end BlockFactor

/-! ## Group twirls -/

section GroupTwirl

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [MeasurableMul G] [μ.IsMulLeftInvariant]
  {M : ℕ}

/-- **Block factorisation onto a group twirl.** `F` is the twirl of a continuous unitary representation `π`,
`Eᵢ` (`i < M`) are conditional expectations fixing the range of `F`, `Φ = M⁻¹ Σᵢ Eᵢ`,
`‖(Φ − F) X‖²_HS ≤ λ² ‖X‖²_HS` with `0 ≤ λ < 1`, and `C ≥ max(1, twirlDim π)`. For `ρ ≻ 0`:
`D(ρ‖F ρ) ≤ (4 / M) · max(1, ⌈ln(4C) / (2 ln(1/λ))⌉) · Σᵢ D(ρ‖Eᵢ ρ)`. -/
theorem Drel_groupTwirl_le_avg_blockK (π : G →ₜ* Matrix.unitaryGroup ι ℂ) (hM : 0 < M)
    {E : Fin M → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i)) (hEF : ∀ i X, E i (groupTwirl μ π X) = groupTwirl μ π X)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hS : ∀ X : Mat, (((avgMap E - groupTwirl μ π) X)ᴴ * (avgMap E - groupTwirl μ π) X).trace.re
      ≤ lam ^ 2 * (Xᴴ * X).trace.re)
    {C : ℝ} (hC : 1 ≤ C) (hCD : (twirlDim π : ℝ) ≤ C) {ρ : Mat} (hρ : ρ.PosDef) :
    Drel ρ (groupTwirl μ π ρ) ≤ 4 * (blockK C lam : ℝ) / M * ∑ i, Drel ρ (E i ρ) :=
  Drel_condExp_le_avg_blockK hM hE (isCondExp_groupTwirl μ π) hEF hlam0 hlam1 hS hC hρ
    (posSemidef_smul_groupTwirl_sub_of_le μ π hCD hρ.posSemidef)

end GroupTwirl

end Rqc

end

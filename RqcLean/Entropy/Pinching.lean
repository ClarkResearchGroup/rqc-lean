import RqcLean.Entropy.DPI
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Binary pinching: the entropy cost of a two-outcome measurement

Eisert's Lemma 6.2 (`Notes/strong_designs_lattice_rewrite`, §6.2) in generic form. For an orthogonal projection `P`
with complement `Q = 1 − P`, the binary pinching `Z X = P X P + Q X Q` raises the entropy of a state `σ` by at most
the binary entropy of its outcome distribution, `D(σ‖Zσ) = S(Zσ) − S(σ) ≤ h(Tr Pσ)`. The proof is the operator
inequality

  `σ ≤ PσP/u + QσQ/(1 − u)`   (`0 < u < 1`),

(`σ` is PSD; the difference is `((1−u)/u)·KσK` with `K = P − (u/(1−u)) Q`), followed by operator monotonicity of
the logarithm. The reference system needs no separate treatment: the index type is arbitrary.

The refined form (`Drel_pinch_le_binEntropy_of_le`) is the one Eisert's Lemma 6.2 uses: if `σ` commutes with a second
projection `R ≥ P` (Eisert's local pairing projection `P_B`, central in the fixed algebra of the block twirl), then
only the weight `q = Tr(R Q σ)` matters, `D(σ‖Zσ) ≤ h(q)`, and `h(q) ≤ h(τ)` for `q ≤ τ ≤ 1/2`.

## Main results

* `pinch P`: the binary pinching map;
* `posSemidef_pinch_sub`: `PσP/u + QσQ/(1−u) − σ ⪰ 0` for `σ ⪰ 0`, `0 < u < 1`;
* `mlog_mul_of_commute`, `mlog_mul_mul_of_commute`: `log(XY) = log X + log Y` for commuting `X, Y ≻ 0`;
* `mlog_smul_proj_add`: `log(a P + (1 − P)) = (log a) P` for a projection `P` and `a > 0`;
* `Drel_pinch_le_of_le`: `D(σ‖Zσ) ≤ −(log u)·Tr(Pσ) − log(1−u)·Tr((R−P)σ)` for every `0 < u < 1`;
* `Drel_pinch_le_binEntropy_of_le`: `D(σ‖Zσ) ≤ h(Tr((R − P)σ))` (Eisert (6.7), first inequality);
* `Drel_pinch_le_binEntropy_of_le_of_le`: `D(σ‖Zσ) ≤ h(τ)` when `Tr((R − P)σ) ≤ τ ≤ 1/2` (Eisert (6.7));
* `Drel_pinch_le_binEntropy`: the plain form `D(σ‖Zσ) ≤ h(Tr(Pσ))` (`R = 1`);
* `isCondExp_pinch`, `pinch_map_of_fixed` (`Z F = F Z` when `F P = P`), `map_pinch_of_central` (`E Z = E` when
  `P` is fixed by `E` and central in its range);
* `Drel_eq_pinch_add`, `Drel_le_add_pinch`: Eisert's (6.12) and (6.13), the pinching cost of a commuting
  conditional expectation: `D(ρ‖Eρ) ≤ D(ρ‖Fρ) + D(Fρ‖Z Fρ) + D(Zρ‖E Zρ)` when `ZF = FZ` and `EZ = E`;
* `Drel_le_add_binEntropy_of_pinch`: the combination used in Eisert's proof of Theorem 2.2 (steps 2–3),
  `D(ρ‖Eρ) ≤ D(ρ‖Fρ) + h(τ) + D(Zρ‖E Zρ)` when `Tr(Fρ (R − P)) ≤ τ ≤ 1/2`;
* `binEntropy_le_two_sqrt`: `h(x) ≤ 2√x` on `[0, 1]`;
* `weight_le_of_supp`: the weight `Tr(F(Φρ)(R − P))` of a state is at most the bound `τ` on `Tr(R Φρ₀)` over states
  `ρ₀` supported on `1 − P`, when `F` fixes `P ≤ R` and `Φ` commutes with multiplication by `P` (Eisert (6.8)).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## The pinching map -/

/-- The binary pinching `Z X = P X P + (1 − P) X (1 − P)`. -/
def pinch (P : Mat) : Mat →ₗ[ℂ] Mat where
  toFun X := P * X * P + (1 - P) * X * (1 - P)
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by simp [smul_add]

theorem pinch_apply (P X : Mat) : pinch P X = P * X * P + (1 - P) * X * (1 - P) := rfl


/-- `σ = PσP + PσQ + QσP + QσQ` -/
theorem eq_four_blocks (P σ : Mat) :
    σ = P * σ * P + P * σ * (1 - P) + (1 - P) * σ * P + (1 - P) * σ * (1 - P) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel

/-- **The pinching operator inequality.** For `σ ⪰ 0`, an orthogonal projection `P` and `0 < u < 1`,
`σ ≤ PσP/u + (1−P)σ(1−P)/(1 − u)`. The difference is `((1−u)/u)·KσK` with `K = P − (u/(1−u))(1 − P)`. -/
theorem posSemidef_pinch_sub {σ P : Mat} (hσ : σ.PosSemidef) (hP : Pᴴ = P) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) :
    ((u⁻¹ : ℝ) • (P * σ * P) + ((1 - u)⁻¹ : ℝ) • ((1 - P) * σ * (1 - P)) - σ).PosSemidef := by
  set Q : Mat := 1 - P with hQ
  have hQh : Qᴴ = Q := by rw [hQ, conjTranspose_sub, conjTranspose_one, hP]
  set c : ℝ := u / (1 - u) with hc
  set r : ℝ := (1 - u) / u with hr
  have h1u : (1 - u) ≠ 0 := by linarith
  set K : Mat := P - (c : ℂ) • Q with hK
  have hKh : Kᴴ = K := by
    rw [hK, conjTranspose_sub, conjTranspose_smul, hP, hQh, Complex.star_def, Complex.conj_ofReal]
  have hid : (u⁻¹ : ℝ) • (P * σ * P) + ((1 - u)⁻¹ : ℝ) • (Q * σ * Q) - σ = (r : ℂ) • (Kᴴ * σ * K) := by
    have e4 := eq_four_blocks P σ
    rw [← hQ] at e4
    have eK : Kᴴ * σ * K = P * σ * P - (c : ℂ) • (P * σ * Q) - (c : ℂ) • (Q * σ * P)
        + ((c : ℂ) * c) • (Q * σ * Q) := by
      rw [hKh, hK]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
      abel
    rw [eK]
    have e5 : (u⁻¹ : ℝ) • (P * σ * P) + ((1 - u)⁻¹ : ℝ) • (Q * σ * Q) - σ = (u⁻¹ : ℝ) • (P * σ * P)
        + ((1 - u)⁻¹ : ℝ) • (Q * σ * Q) - (P * σ * P + P * σ * Q + Q * σ * P + Q * σ * Q) := by
      rw [← e4]
    rw [e5]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, hc, hr]
    push_cast
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    have h1u' : (1 - (u : ℂ)) ≠ 0 := by exact_mod_cast h1u
    field_simp
    ring
  rw [hid]
  exact (hσ.conjTranspose_mul_mul_same K).smul (by exact_mod_cast (div_pos (by linarith) hu0).le)

/-! ## Logarithms of commuting products and of two-valued operators -/

section CFCLog
open scoped Matrix.Norms.L2Operator MatrixOrder

/-- `cfc g P = g 0 • (1 − P) + g 1 • P` for an orthogonal projection `P`. -/
theorem cfc_proj {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P) (g : ℝ → ℝ) :
    cfc g P = g 0 • (1 - P) + g 1 • P := by
  have hsa : IsSelfAdjoint P := hP
  have hspec : spectrum ℝ P ⊆ {0, 1} := IsIdempotentElem.spectrum_subset ℝ hPP
  have h1 : cfc g P = cfc (fun x => g 0 + (g 1 - g 0) * x) P := by
    refine cfc_congr fun x hx => ?_
    rcases hspec hx with rfl | rfl <;> simp
  rw [h1, cfc_const_add (g 0) (fun x => (g 1 - g 0) * x) P, cfc_const_mul_id (g 1 - g 0) P,
    Algebra.algebraMap_eq_smul_one, smul_sub, sub_smul]
  abel

/-- `log (a P + (1 − P)) = (log a) P` for an orthogonal projection `P` and `a > 0`. -/
theorem mlog_smul_proj_add {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P) {a : ℝ} (ha : 0 < a) :
    mlog (a • P + (1 - P)) = Real.log a • P := by
  have hsa : IsSelfAdjoint P := hP
  have hspec : spectrum ℝ P ⊆ {0, 1} := IsIdempotentElem.spectrum_subset ℝ hPP
  have hW : a • P + (1 - P) = cfc (fun x => 1 + (a - 1) * x) P := by
    rw [cfc_proj hP hPP]; simp; abel
  have hcont : ContinuousOn Real.log ((fun x => 1 + (a - 1) * x) '' spectrum ℝ P) := by
    refine Real.continuousOn_log.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hspec hx with rfl | rfl
    · simp
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith
  rw [mlog_eq_log, hW]
  unfold CFC.log
  rw [← cfc_comp' Real.log (fun x => 1 + (a - 1) * x) P hcont, cfc_proj hP hPP]
  simp

/-- `X Y = exp(log X + log Y)` for commuting positive definite `X, Y`. -/
theorem mlog_mul_of_commute {X Y : Mat} (hX : X.PosDef) (hY : Y.PosDef) (h : Commute X Y) :
    mlog (X * Y) = mlog X + mlog Y := by
  simp only [mlog_eq_log]
  have hc : Commute (CFC.log X) (CFC.log Y) := by
    unfold CFC.log
    exact (Commute.cfc_real (Commute.cfc_real h Real.log).symm Real.log).symm
  have hsa : IsSelfAdjoint (CFC.log X + CFC.log Y) := by
    unfold CFC.log; exact (cfc_predicate (p := IsSelfAdjoint) Real.log X).add (cfc_predicate (p := IsSelfAdjoint) Real.log Y)
  have e : X * Y = NormedSpace.exp (CFC.log X + CFC.log Y) := by
    rw [Matrix.exp_add_of_commute _ _ hc, CFC.exp_log X hX.isStrictlyPositive,
      CFC.exp_log Y hY.isStrictlyPositive]
  rw [e, CFC.log_exp _ hsa]

/-- `log(XYZ) = log X + log Y + log Z` for pairwise commuting positive definite `X, Y, Z`. -/
theorem mlog_mul_mul_of_commute {X Y Z : Mat} (hX : X.PosDef) (hY : Y.PosDef) (hZ : Z.PosDef)
    (hXY : Commute X Y) (hXZ : Commute X Z) (hYZ : Commute Y Z) :
    mlog (X * Y * Z) = mlog X + mlog Y + mlog Z := by
  simp only [mlog_eq_log]
  have hcom : ∀ {A B : Mat}, Commute A B → Commute (CFC.log A) (CFC.log B) := fun h => by
    unfold CFC.log
    exact (Commute.cfc_real (Commute.cfc_real h Real.log).symm Real.log).symm
  have hsa : IsSelfAdjoint (CFC.log X + CFC.log Y + CFC.log Z) := by
    unfold CFC.log
    exact ((cfc_predicate (p := IsSelfAdjoint) Real.log X).add (cfc_predicate (p := IsSelfAdjoint) Real.log Y)).add
      (cfc_predicate (p := IsSelfAdjoint) Real.log Z)
  have e : X * Y * Z = NormedSpace.exp (CFC.log X + CFC.log Y + CFC.log Z) := by
    rw [Matrix.exp_add_of_commute _ _ ((hcom hXZ).add_left (hcom hYZ)),
      Matrix.exp_add_of_commute _ _ (hcom hXY), CFC.exp_log X hX.isStrictlyPositive,
      CFC.exp_log Y hY.isStrictlyPositive, CFC.exp_log Z hZ.isStrictlyPositive]
  rw [e, CFC.log_exp _ hsa]

end CFCLog

/-! ## The pinching entropy bound -/

omit [DecidableEq ι] in
/-- An orthogonal projection is positive semidefinite. -/
theorem posSemidef_of_proj {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P) : P.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self P
  rwa [hP, hPP] at h

omit [Fintype ι] [DecidableEq ι] in
/-- `r • X ⪰ 0` for `X ⪰ 0` and a real `r ≥ 0`. -/
theorem posSemidef_real_smul {X : Mat} (hX : X.PosSemidef) {r : ℝ} (hr : 0 ≤ r) : (r • X).PosSemidef := by
  rw [← Complex.coe_smul]; exact hX.smul (by exact_mod_cast hr)

/-- `s P + (1 − P) ≻ 0` for an orthogonal projection `P` and `s > 0`. -/
theorem posDef_smul_proj_add {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P) {s : ℝ} (hs : 0 < s) :
    (s • P + (1 - P)).PosDef := by
  set m : ℝ := min s 1 with hm
  have hm0 : 0 < m := lt_min hs one_pos
  have hQ : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hP]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hPP, sub_self, sub_zero]
  have e : s • P + (1 - P) = m • (1 : Mat) + ((s - m) • P + (1 - m) • (1 - P)) := by
    module
  rw [e]
  refine PosDef.add_posSemidef ?_ ((posSemidef_real_smul (posSemidef_of_proj hP hPP) (by simp [hm])).add
    (posSemidef_real_smul (posSemidef_of_proj hQ hQQ) (by simp [hm])))
  rw [← Complex.coe_smul]
  exact PosDef.one.smul (by exact_mod_cast hm0)

/-- `Zσ ≻ 0` for `σ ≻ 0`: `σ ≤ 2 Zσ`. -/
theorem posDef_pinch {σ P : Mat} (hσ : σ.PosDef) (hP : Pᴴ = P) : (pinch P σ).PosDef := by
  have h := posSemidef_pinch_sub hσ.posSemidef hP (u := 1 / 2) (by norm_num) (by norm_num)
  have e : pinch P σ = (1 / 2 : ℝ) • σ + (1 / 2 : ℝ) • ((((1 : ℝ) / 2)⁻¹ : ℝ) • (P * σ * P)
      + ((1 - (1 : ℝ) / 2)⁻¹ : ℝ) • ((1 - P) * σ * (1 - P)) - σ) := by
    rw [pinch_apply, smul_sub, smul_add, smul_smul, smul_smul]; norm_num
  rw [e]
  refine PosDef.add_posSemidef ?_ (posSemidef_real_smul h (by norm_num))
  rw [← Complex.coe_smul]
  exact hσ.smul (by norm_num)

/-- **Pinching cost, refined form, for each weight `u`.** Let `σ ≻ 0` be a state, `P ≤ R` orthogonal projections
(`P R = P`) with `R` commuting with `σ`, and `Z` the pinching by `P`. For every `0 < u < 1`,
`D(σ‖Zσ) ≤ −(log u)·Tr(σP) − log(1 − u)·Tr(σ(R − P))`.

Proof: `σ ≤ M := Zσ·W` with `W = u⁻¹ P + (1−u)⁻¹ (R − P) + (1 − R)` (the pinching inequality applied to `RσR`;
the `1 − R` block of `σ` is fixed by `Z`), `log M = log Zσ + log W` and operator monotonicity of `log`. -/
theorem Drel_pinch_le_of_le {σ P R : Mat} (hσ : σ.PosDef) (hP : Pᴴ = P)
    (hPP : P * P = P) (hR : Rᴴ = R) (hRR : R * R = R) (hPR : P * R = P) (hσR : σ * R = R * σ)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Drel σ (pinch P σ) ≤ -(Real.log u * (σ * P).trace.re + Real.log (1 - u) * (σ * (R - P)).trace.re) := by
  have hRP : R * P = P := by
    have := congrArg conjTranspose hPR
    rwa [conjTranspose_mul, hP, hR] at this
  -- the projection `R − P`
  set R' : Mat := R - P with hR'
  have hR'h : R'ᴴ = R' := by rw [hR', conjTranspose_sub, hP, hR]
  have hR'R' : R' * R' = R' := by
    rw [hR']; simp only [Matrix.mul_sub, Matrix.sub_mul, hRR, hRP, hPR, hPP]; abel
  have h1u : 0 < 1 - u := by linarith
  set W1 : Mat := u⁻¹ • P + (1 - P) with hW1
  set W2 : Mat := (1 - u)⁻¹ • R' + (1 - R') with hW2
  set Y : Mat := pinch P σ with hY
  have hYpd : Y.PosDef := posDef_pinch hσ hP
  have hW1pd : W1.PosDef := posDef_smul_proj_add hP hPP (inv_pos.2 hu0)
  have hW2pd : W2.PosDef := posDef_smul_proj_add hR'h hR'R' (inv_pos.2 h1u)
  -- normal-form rewriting rules
  have hPP' : ∀ X : Mat, P * (P * X) = P * X := fun X => by rw [← Matrix.mul_assoc, hPP]
  have hRR' : ∀ X : Mat, R * (R * X) = R * X := fun X => by rw [← Matrix.mul_assoc, hRR]
  have hPR' : ∀ X : Mat, P * (R * X) = P * X := fun X => by rw [← Matrix.mul_assoc, hPR]
  have hRP' : ∀ X : Mat, R * (P * X) = P * X := fun X => by rw [← Matrix.mul_assoc, hRP]
  have hσR' : ∀ X : Mat, σ * (R * X) = R * (σ * X) := fun X => by
    rw [← Matrix.mul_assoc, hσR, Matrix.mul_assoc]
  have hRσP : R * (σ * P) = σ * P := by rw [← Matrix.mul_assoc, ← hσR, Matrix.mul_assoc, hRP]
  have hRσP' : ∀ X : Mat, R * (σ * (P * X)) = σ * (P * X) := fun X => by
    rw [← Matrix.mul_assoc σ, ← Matrix.mul_assoc, hRσP]
  -- commutations
  have hYW1 : Commute Y W1 := by
    show Y * W1 = W1 * Y
    simp only [hY, hW1, pinch_apply]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hPP, hPP', smul_add, smul_sub]
    abel
  have hYW2 : Commute Y W2 := by
    show Y * W2 = W2 * Y
    simp only [hY, hW2, pinch_apply, hR']
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hPP, hPP', hPR, hPR', hRP', hσR, 
      hRσP, smul_add, smul_sub]
    abel
  have hW12 : Commute W1 W2 := by
    show W1 * W2 = W2 * W1
    simp only [hW1, hW2, hR']
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, hPP, hPR, hRP, 
      smul_add, smul_sub]
    abel
  -- `σ ≤ Y W1 W2`
  have hle : (Y * W1 * W2 - (1 : ℝ) • σ).PosSemidef := by
    have hX : (R * σ * R).PosSemidef := by
      have := hσ.posSemidef.conjTranspose_mul_mul_same R
      rwa [hR] at this
    have h := posSemidef_pinch_sub hX hP hu0 hu1
    convert h using 1
    simp only [one_smul, hY, hW1, hW2, hR', pinch_apply]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hPP, hPR, hPR', hRR', hσR, 
      hRσP, smul_add, smul_sub, sub_self, add_zero]
    abel
  have hlogM : mlog (Y * W1 * W2) = mlog Y + (Real.log u⁻¹ • P) + (Real.log (1 - u)⁻¹ • R') := by
    rw [mlog_mul_mul_of_commute hYpd hW1pd hW2pd hYW1 hYW2 hW12, hW1, hW2,
      mlog_smul_proj_add hP hPP (inv_pos.2 hu0), mlog_smul_proj_add hR'h hR'R' (inv_pos.2 h1u)]
  have hmono := re_trace_mul_mlog_ge_of_le hσ.posSemidef hσ one_pos hle
  rw [Real.log_one, zero_mul, zero_add, hlogM] at hmono
  unfold Drel
  rw [Real.log_inv, Real.log_inv] at hmono
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, trace_add, trace_sub, trace_smul, Complex.add_re,
    Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul] at hmono ⊢
  linarith

/-- **Pinching cost, refined form** (Eisert (6.7), first inequality). Let `σ ≻ 0` be a state, `P ≤ R` orthogonal
projections (`P R = P`) with `R` commuting with `σ`, and `Z` the pinching by `P`. Then
`D(σ‖Zσ) ≤ h(Tr(σ(R − P)))`, `h` the binary entropy. In Eisert's Lemma 6.2, `R = P_B` and
`Tr(σ(R − P)) = Tr(P_B Q σ) = q_B`. -/
theorem Drel_pinch_le_binEntropy_of_le {σ P R : Mat} (hσ : σ.PosDef) (htr : σ.trace.re = 1) (hP : Pᴴ = P)
    (hPP : P * P = P) (hR : Rᴴ = R) (hRR : R * R = R) (hPR : P * R = P) (hσR : σ * R = R * σ) :
    Drel σ (pinch P σ) ≤ Real.binEntropy (σ * (R - P)).trace.re := by
  have hRP : R * P = P := by
    have := congrArg conjTranspose hPR
    rwa [conjTranspose_mul, hP, hR] at this
  have hR'h : (R - P)ᴴ = R - P := by rw [conjTranspose_sub, hP, hR]
  have hR'R' : (R - P) * (R - P) = R - P := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, hRR, hRP, hPR, hPP]; abel
  have hQh : (1 - R)ᴴ = 1 - R := by rw [conjTranspose_sub, conjTranspose_one, hR]
  have hQQ : (1 - R) * (1 - R) = 1 - R := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hRR, sub_self, sub_zero]
  set p := (σ * P).trace.re with hp
  set q := (σ * (R - P)).trace.re with hq
  have hp0 : 0 ≤ p := re_trace_mul_nonneg hσ.posSemidef (posSemidef_of_proj hP hPP)
  have hq0 : 0 ≤ q := re_trace_mul_nonneg hσ.posSemidef (posSemidef_of_proj hR'h hR'R')
  have hr0 : 0 ≤ (σ * (1 - R)).trace.re := re_trace_mul_nonneg hσ.posSemidef (posSemidef_of_proj hQh hQQ)
  have hsum : p + q + (σ * (1 - R)).trace.re = 1 := by
    rw [hp, hq, ← Complex.add_re, ← Complex.add_re, ← trace_add, ← trace_add, ← Matrix.mul_add,
      ← Matrix.mul_add, ← htr]
    congr 3; rw [show P + (R - P) + (1 - R) = (1 : Mat) by abel, Matrix.mul_one]
  have hpq : p ≤ 1 - q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have key : ∀ u : ℝ, 0 < u → u < 1 →
      Drel σ (pinch P σ) ≤ -(Real.log u * (1 - q) + Real.log (1 - u) * q) := fun u hu0 hu1 => by
    have h := Drel_pinch_le_of_le hσ hP hPP hR hRR hPR hσR hu0 hu1
    have hlu : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1.le
    rw [← hp, ← hq] at h
    nlinarith
  rcases hq0.lt_or_eq with hq0' | hq0'
  · rcases hq1.lt_or_eq with hq1' | hq1'
    · have h := key (1 - q) (by linarith) (by linarith)
      rw [sub_sub_cancel] at h
      rw [Real.binEntropy, Real.log_inv, Real.log_inv]
      linarith
    · rw [hq1', Real.binEntropy_one]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h := key (1 - Real.exp (-ε)) (by simp [hε]) (by simp [Real.exp_pos])
      rw [hq1', sub_sub_cancel, Real.log_exp] at h
      linarith
  · rw [← hq0', Real.binEntropy_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := key (Real.exp (-ε)) (Real.exp_pos _) (by simp [hε])
    rw [← hq0', Real.log_exp] at h
    linarith

/-- **Eisert (6.7).** Under the hypotheses of `Drel_pinch_le_binEntropy_of_le`, if `Tr(σ(R − P)) ≤ τ ≤ 1/2` then
`D(σ‖Zσ) ≤ h(τ)`. -/
theorem Drel_pinch_le_binEntropy_of_le_of_le {σ P R : Mat} (hσ : σ.PosDef) (htr : σ.trace.re = 1)
    (hP : Pᴴ = P) (hPP : P * P = P) (hR : Rᴴ = R) (hRR : R * R = R) (hPR : P * R = P) (hσR : σ * R = R * σ)
    {τ : ℝ} (hqτ : (σ * (R - P)).trace.re ≤ τ) (hτ : τ ≤ 1 / 2) :
    Drel σ (pinch P σ) ≤ Real.binEntropy τ := by
  have hR'h : (R - P)ᴴ = R - P := by rw [conjTranspose_sub, hP, hR]
  have hRP : R * P = P := by
    have := congrArg conjTranspose hPR
    rwa [conjTranspose_mul, hP, hR] at this
  have hR'R' : (R - P) * (R - P) = R - P := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, hRR, hRP, hPR, hPP]; abel
  have hq0 : 0 ≤ (σ * (R - P)).trace.re := re_trace_mul_nonneg hσ.posSemidef (posSemidef_of_proj hR'h hR'R')
  refine (Drel_pinch_le_binEntropy_of_le hσ htr hP hPP hR hRR hPR hσR).trans ?_
  exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hq0, by norm_num; linarith⟩ ⟨hq0.trans hqτ, by norm_num; linarith⟩
    hqτ

/-- **The binary pinching bound.** For a state `σ ≻ 0` and an orthogonal projection `P`,
`D(σ‖Zσ) = S(Zσ) − S(σ) ≤ h(Tr(σP))`, `Z X = P X P + (1 − P) X (1 − P)`. -/
theorem Drel_pinch_le_binEntropy {σ P : Mat} (hσ : σ.PosDef) (htr : σ.trace.re = 1) (hP : Pᴴ = P)
    (hPP : P * P = P) : Drel σ (pinch P σ) ≤ Real.binEntropy (σ * P).trace.re := by
  have h := Drel_pinch_le_binEntropy_of_le hσ htr hP hPP (R := 1) conjTranspose_one (Matrix.mul_one 1)
    (Matrix.mul_one P) (by rw [Matrix.mul_one, Matrix.one_mul])
  rwa [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, htr, Real.binEntropy_one_sub] at h

/-! ## The pinching is a conditional expectation; Eisert (6.12)–(6.13) -/

/-- The binary pinching by an orthogonal projection is a conditional expectation (onto the commutant of `P`). -/
theorem isCondExp_pinch {P : Mat} (hP : Pᴴ = P) (hPP : P * P = P) : IsCondExp (pinch P) := by
  have hPP' : ∀ X : Mat, P * (P * X) = P * X := fun X => by rw [← Matrix.mul_assoc, hPP]
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hP]
  have htr : ∀ A X Y : Mat, (A * X * A * Y).trace = (X * (A * Y * A)).trace := fun A X Y => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  refine ⟨fun X => ?_, ?_, fun X => ?_, fun X hX => ?_, fun A X => ?_, fun X B => ?_, fun X Y => ?_⟩
  · simp only [pinch_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc, hPP, hPP']
    abel
  · simp only [pinch_apply, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, hPP]; abel
  · simp only [pinch_apply, conjTranspose_add, conjTranspose_mul, hP, hQh, Matrix.mul_assoc]
  · rw [pinch_apply]
    have h1 := hX.conjTranspose_mul_mul_same P
    have h2 := hX.conjTranspose_mul_mul_same (1 - P)
    rw [hP] at h1; rw [hQh] at h2
    exact h1.add h2
  · simp only [pinch_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc, hPP']
    abel
  · simp only [pinch_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc, hPP, hPP']
    abel
  · simp only [pinch_apply, Matrix.add_mul, Matrix.mul_add, trace_add, htr]

/-- **Eisert (6.12).** For conditional expectations `F` and `Z` that commute (`Z (F X) = F (Z X)`) and a state `ρ`,
`D(ρ‖Fρ) = D(ρ‖Zρ) − D(Fρ‖Z Fρ) + D(Zρ‖F Zρ)`. -/
theorem Drel_eq_pinch_add {F Z : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) (hZ : IsCondExp Z)
    (hcomm : ∀ X, Z (F X) = F (Z X)) {ρ : Mat} (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) :
    Drel ρ (F ρ) = Drel ρ (Z ρ) - Drel (F ρ) (Z (F ρ)) + Drel (Z ρ) (F (Z ρ)) := by
  have hFtr : (F ρ).trace.re = 1 := by rw [hF.trace]; exact htr
  have hZtr : (Z ρ).trace.re = 1 := by rw [hZ.trace]; exact htr
  rw [hF.Drel_eq_vnEntropy_sub' hρ htr, hZ.Drel_eq_vnEntropy_sub' hρ htr,
    hZ.Drel_eq_vnEntropy_sub' (hF.posSemidef ρ hρ) hFtr, hF.Drel_eq_vnEntropy_sub' (hZ.posSemidef ρ hρ) hZtr,
    hcomm]
  ring

/-- **Eisert (6.13).** Let `E`, `F`, `Z` be conditional expectations with `Z F = F Z` and `E Z = E`, and `ρ ≻ 0` a
state. Then `D(ρ‖Eρ) ≤ D(ρ‖Fρ) + D(Fρ‖Z Fρ) + D(Zρ‖E Zρ)`: the distance to `E` is at most the block term, plus the
pinching cost after the block average, plus the distance of the pinched state. -/
theorem Drel_le_add_pinch {E F Z : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (hF : IsCondExp F) (hZ : IsCondExp Z)
    (hFZ : ∀ X, Z (F X) = F (Z X)) (hEZ : ∀ X, E (Z X) = E X) {ρ : Mat} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Drel ρ (E ρ) ≤ Drel ρ (F ρ) + Drel (F ρ) (Z (F ρ)) + Drel (Z ρ) (E (Z ρ)) := by
  have hZtr : (Z ρ).trace.re = 1 := by rw [hZ.trace]; exact htr
  have hFZtr : (F (Z ρ)).trace.re = 1 := by rw [hF.trace]; exact hZtr
  have h12 := Drel_eq_pinch_add hF hZ hFZ hρ.posSemidef htr
  have hnn : 0 ≤ Drel (Z ρ) (F (Z ρ)) :=
    Drel_nonneg (hZ.posSemidef ρ hρ.posSemidef) (hF.posDef (hZ.posDef hρ)) hZtr hFZtr
  have hEρ : Drel ρ (E ρ) = Drel ρ (Z ρ) + Drel (Z ρ) (E (Z ρ)) := by
    rw [hE.Drel_eq_vnEntropy_sub' hρ.posSemidef htr, hZ.Drel_eq_vnEntropy_sub' hρ.posSemidef htr,
      hE.Drel_eq_vnEntropy_sub' (hZ.posSemidef ρ hρ.posSemidef) hZtr, hEZ]
    ring
  linarith

/-- A conditional expectation `F` that fixes `P` commutes with the pinching by `P`: `Z (F X) = F (Z X)`. -/
theorem pinch_map_of_fixed {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) {P : Mat} (hFP : F P = P) (X : Mat) :
    pinch P (F X) = F (pinch P X) := by
  have hFQ : F (1 - P) = 1 - P := by rw [map_sub, hF.map_one, hFP]
  have hside : ∀ A : Mat, F A = A → F (A * X * A) = A * F X * A := fun A hA => by
    have h1 := hF.mul_left A (X * A)
    have h2 := hF.mul_right X A
    rw [hA] at h1 h2
    rw [Matrix.mul_assoc, h1, h2, Matrix.mul_assoc]
  rw [pinch_apply, pinch_apply, map_add, hside P hFP, hside (1 - P) hFQ]

/-- If `E` fixes `P` and `P` commutes with the range of `E` (`P` is central in the fixed algebra of `E`), then
`E ∘ Z = E`. -/
theorem map_pinch_of_central {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {P : Mat} (hPP : P * P = P)
    (hEP : E P = P) (hcent : ∀ Y, P * E Y = E Y * P) (X : Mat) : E (pinch P X) = E X := by
  have hEQ : E (1 - P) = 1 - P := by rw [map_sub, hE.map_one, hEP]
  have hside : ∀ A : Mat, E A = A → E (A * X * A) = A * E X * A := fun A hA => by
    have h1 := hE.mul_left A (X * A)
    have h2 := hE.mul_right X A
    rw [hA] at h1 h2
    rw [Matrix.mul_assoc, h1, h2, Matrix.mul_assoc]
  have c : E X * P = P * E X := (hcent X).symm
  have hPP' : ∀ Y : Mat, P * (P * Y) = P * Y := fun Y => by rw [← Matrix.mul_assoc, hPP]
  rw [pinch_apply, map_add, hside P hEP, hside (1 - P) hEQ]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, c, hPP']
  abel

/-- **Eisert, proof of Theorem 2.2, steps 2–3** ((6.11)–(6.13)), generic form. Let `E`, `F` be conditional
expectations (`E` the global twirl, `F` a block twirl) and `P ≤ R` orthogonal projections such that `F` and `E` fix
`P`, `P` commutes with the range of `E`, and `R` commutes with `Fρ` (`R = P_B` is central in the fixed algebra of
`F`). If `Tr(Fρ (R − P)) ≤ τ ≤ 1/2`, then for every state `ρ ≻ 0`

  `D(ρ‖Eρ) ≤ D(ρ‖Fρ) + h(τ) + D(Zρ‖E Zρ)`,

`Z` the pinching by `P` and `h` the binary entropy. -/
theorem Drel_le_add_binEntropy_of_pinch {E F : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (hF : IsCondExp F) {P R : Mat}
    (hP : Pᴴ = P) (hPP : P * P = P) (hR : Rᴴ = R) (hRR : R * R = R) (hPR : P * R = P) (hFP : F P = P)
    (hEP : E P = P) (hcent : ∀ Y, P * E Y = E Y * P) {ρ : Mat} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (hFR : F ρ * R = R * F ρ) {τ : ℝ} (hqτ : (F ρ * (R - P)).trace.re ≤ τ) (hτ : τ ≤ 1 / 2) :
    Drel ρ (E ρ) ≤ Drel ρ (F ρ) + Real.binEntropy τ + Drel (pinch P ρ) (E (pinch P ρ)) := by
  have hZ := isCondExp_pinch hP hPP
  have h := Drel_le_add_pinch hE hF hZ (fun X => pinch_map_of_fixed hF hFP X)
    (fun X => map_pinch_of_central hE hPP hEP hcent X) hρ htr
  have hFtr : (F ρ).trace.re = 1 := by rw [hF.trace]; exact htr
  have hpin := Drel_pinch_le_binEntropy_of_le_of_le (hF.posDef hρ) hFtr hP hPP hR hRR hPR hFR hqτ hτ
  linarith

/-! ## `h(x) ≤ 2√x` and the weight conversion -/

/-- **`h(x) ≤ 2√x`** for `0 ≤ x ≤ 1` (binary entropy in nats). Both halves follow from `log y ≤ y − 1`:
`x log x⁻¹ = 2x log (√x)⁻¹ ≤ 2√x − 2x` and `(1 − x) log (1 − x)⁻¹ ≤ x`. -/
theorem binEntropy_le_two_sqrt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.binEntropy x ≤ 2 * Real.sqrt x := by
  have hA : x * Real.log x⁻¹ ≤ 2 * Real.sqrt x - 2 * x := by
    rcases h0.eq_or_lt with hx | hx
    · subst hx; simp
    set s := Real.sqrt x with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hx
    have hss : s ^ 2 = x := Real.sq_sqrt h0
    have hinv : x⁻¹ = s⁻¹ ^ 2 := by rw [← hss, inv_pow]
    have hlog : Real.log x⁻¹ = 2 * Real.log s⁻¹ := by
      rw [hinv, Real.log_pow]; push_cast; ring
    have hle : Real.log s⁻¹ ≤ s⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hs0)
    rw [hlog, ← hss]
    have : s ^ 2 * (2 * (s⁻¹ - 1)) = 2 * s - 2 * s ^ 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * s ^ 2)]
  have hB : (1 - x) * Real.log (1 - x)⁻¹ ≤ x := by
    rcases (sub_nonneg.2 h1).eq_or_lt with hx | hx
    · rw [← hx]; simp; exact h0
    have hle : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
    have : (1 - x) * ((1 - x)⁻¹ - 1) = x := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left hle hx.le]
  rw [Real.binEntropy]
  linarith



/-- **Abstract form of the weight conversion.** Let `F` be a conditional expectation and `Φ` a linear map on
`Matrix ι ι ℂ`, `P ≤ R` orthogonal projections fixed by `F` (`P R = R P = P`), and suppose that left and right
multiplication by `P` commute with `Φ`. If `tr(R Φρ₀) ≤ τ` (`τ ≥ 0`) for every state `ρ₀` with `(1 − P) ρ₀ = ρ₀`,
then `tr(F(Φρ) (R − P)) ≤ τ` for every state `ρ`. -/
theorem weight_le_of_supp {F Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hFce : IsCondExp F) {P R : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hPP : P * P = P) (hPR : P * R = P)
    (hRP : R * P = P) (hFP : F P = P) (hFR : F R = R) (hΦl : ∀ Y, P * Φ Y = Φ (P * Y))
    (hΦr : ∀ Y, Φ Y * P = Φ (Y * P)) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hw : ∀ ρ₀ : Matrix ι ι ℂ, ρ₀ ∈ stateSet ι → (1 - P) * ρ₀ = ρ₀ → (R * Φ ρ₀).trace.re ≤ τ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ ∈ stateSet ι) : (F (Φ ρ) * (R - P)).trace.re ≤ τ := by
  set Q : Matrix ι ι ℂ := 1 - P with hQ
  have hQQ : Q * Q = Q := by
    simp only [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  have hQh : Qᴴ = Q := by rw [hQ, conjTranspose_sub, conjTranspose_one, hPh]
  -- `R − P = Q R Q`
  have hRQ : R - P = Q * R * Q := by
    simp only [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPR, hRP, hPP]
    abel
  -- `F` fixes `Q R Q`
  have hFQ : F Q = Q := by rw [hQ, map_sub, hFce.map_one, hFP]
  have hFQRQ : F (Q * R * Q) = Q * R * Q := by
    have h1 : F (Q * R * Q) = F (Q * R) * Q := by
      conv_lhs => rw [← hFQ]
      rw [hFce.mul_right, hFQ]
    have h2 : F (Q * R) = Q * R := by
      conv_lhs => rw [← hFQ]
      rw [hFce.mul_left, hFQ, hFR]
    rw [h1, h2]
  -- `Q Φ X Q = Φ (Q X Q)`
  have hΦQ : ∀ X, Q * Φ X * Q = Φ (Q * X * Q) := by
    intro X
    have hl : ∀ Y, Q * Φ Y = Φ (Q * Y) := fun Y => by
      rw [hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul, map_sub, hΦl]
    have hr : ∀ Y, Φ Y * Q = Φ (Y * Q) := fun Y => by
      rw [hQ, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, map_sub, hΦr]
    rw [hl, hr]
  -- the weight is `tr(R Φ(QρQ))`
  have hweight : (F (Φ ρ) * (R - P)).trace = (R * Φ (Q * ρ * Q)).trace := by
    rw [hRQ, hFce.trace_mul_of_fixed hFQRQ, ← hΦQ]
    calc (Φ ρ * (Q * R * Q)).trace = ((Φ ρ * Q * R) * Q).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (Φ ρ * Q * R)).trace := Matrix.trace_mul_comm _ _
      _ = ((Q * Φ ρ * Q) * R).trace := by simp only [Matrix.mul_assoc]
      _ = (R * (Q * Φ ρ * Q)).trace := Matrix.trace_mul_comm _ _
  rw [hweight]
  -- `QρQ` is positive semidefinite with weight `w ∈ [0, 1]`
  have hpsd : (Q * ρ * Q).PosSemidef := by
    have := hρ.1.conjTranspose_mul_mul_same Q
    rwa [hQh] at this
  have hpsdP : (P * ρ * P).PosSemidef := by
    have := hρ.1.conjTranspose_mul_mul_same P
    rwa [hPh] at this
  set w := (Q * ρ * Q).trace.re with hwdef
  have hn := Complex.nonneg_iff.1 hpsd.trace_nonneg
  have hw0 : 0 ≤ w := hn.1
  have hw1 : w ≤ 1 := by
    have h0 := (Complex.nonneg_iff.1 hpsdP.trace_nonneg).1
    have e1 : (Q * ρ * Q).trace = (Q * ρ).trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQ]
    have e2 : (P * ρ * P).trace = (P * ρ).trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP]
    have hsum : (Q * ρ * Q).trace + (P * ρ * P).trace = ρ.trace := by
      rw [e1, e2, ← Matrix.trace_add, ← Matrix.add_mul, hQ, sub_add_cancel, Matrix.one_mul]
    have := congrArg Complex.re hsum
    rw [Complex.add_re, hρ.2] at this
    linarith
  rcases hw0.eq_or_lt with hw0' | hwpos
  · -- zero weight: `QρQ = 0`
    have htr0 : (Q * ρ * Q).trace = 0 :=
      Complex.ext (by rw [Complex.zero_re]; exact hw0'.symm) (by rw [Complex.zero_im]; exact hn.2.symm)
    rw [hpsd.trace_eq_zero_iff.1 htr0, map_zero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    exact hτ0
  · set ρQ : Matrix ι ι ℂ := ((w⁻¹ : ℝ) : ℂ) • (Q * ρ * Q) with hρQ
    have hstate : ρQ ∈ stateSet ι := by
      refine ⟨hpsd.smul (Complex.zero_le_real.2 (inv_nonneg.2 hw0)), ?_⟩
      rw [hρQ, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← hwdef, inv_mul_cancel₀ hwpos.ne']
    have hsupp : Q * ρQ = ρQ := by
      rw [hρQ, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]
    have hb := hw ρQ hstate hsupp
    have hQρQ : Q * ρ * Q = ((w : ℝ) : ℂ) • ρQ := by
      rw [hρQ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hwpos.ne', Complex.ofReal_one, one_smul]
    rw [hQρQ, map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    calc w * (R * Φ ρQ).trace.re ≤ w * τ := mul_le_mul_of_nonneg_left hb hw0
      _ ≤ τ := by nlinarith

end Rqc

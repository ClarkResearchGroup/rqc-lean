import RqcLean.Channel.CondExp
import RqcLean.Entropy.Factorization.BlockFactor
import RqcLean.Entropy.JensenShannon.Bounds
import RqcLean.Entropy.Frenkel

/-!
# Block factorisation with the Jensen–Shannon divergence on the right

Let `E_0, …, E_{m−1}` and `F` be conditional expectations with `E_i ∘ F = F`, with the Hilbert–Schmidt gap
`c · hsF F X ≤ Σ_i hsF E_i X`, and let `ρ ≻ 0` with `ρ ≤ C · F ρ`. Then

  `D(ρ‖F ρ) ≤ (16 log (4C) / c + 16 / m) Σ_i qjs(ρ, E_i ρ)`.

The relative entropy is compared with `qjs` once, so the coefficient is linear in `log C`.

## Main results

* `Drel_lazy_step_le`: `D(ρ‖(σ + E σ)/2) ≤ D(ρ‖σ) + 2 qjs(ρ, E ρ)` for a conditional expectation `E`;
* `Drel_lazy_pow_le`: `D(ρ‖Φⁿ ρ) ≤ (2n/m) Σ_i qjs(ρ, E_i ρ)` for the lazy average `Φ` of `(id + E_i)/2`;
* **`Drel_le_sum_qjs`**: the block factorisation.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## One lazy step -/

/-- `D(ρ‖Y) + D(E ρ‖Y) = 2 qjs(ρ, E ρ) + 2 D((ρ + E ρ)/2 ‖ Y)` for all matrices. -/
theorem Drel_add_eq_two_qjs_add (ρ τ Y : Mat) :
    Drel ρ Y + Drel τ Y =
      2 * qjs ρ τ + 2 * Drel ((1 / 2 : ℝ) • ρ + (1 / 2 : ℝ) • τ) Y := by
  have hm : ((1 / 2 : ℂ) • (ρ + τ)) = (1 / 2 : ℝ) • ρ + (1 / 2 : ℝ) • τ := by
    rw [smul_add, ← Complex.coe_smul (1 / 2 : ℝ) ρ, ← Complex.coe_smul (1 / 2 : ℝ) τ]
    norm_num
  unfold qjs
  rw [hm]
  set m := (1 / 2 : ℝ) • ρ + (1 / 2 : ℝ) • τ with hmdef
  have key : ∀ Z : Mat, (m * Z).trace.re = ((ρ * Z).trace.re + (τ * Z).trace.re) / 2 := by
    intro Z
    rw [hmdef, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul, trace_smul,
      Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    ring
  have h : ∀ A B : Mat, Drel A B = (A * mlog A).trace.re - (A * mlog B).trace.re := by
    intro A B
    unfold Drel
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  rw [h ρ Y, h τ Y, h ρ m, h τ m, h m Y, key (mlog Y)]
  have e := key (mlog m)
  linarith

/-- **The lazy step.** For a conditional expectation `E` and `ρ, σ ≻ 0`:
`D(ρ‖(σ + E σ)/2) ≤ D(ρ‖σ) + 2 qjs(ρ, E ρ)`. -/
theorem Drel_lazy_step_le {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {ρ σ : Mat} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Drel ρ ((1 / 2 : ℝ) • σ + (1 / 2 : ℝ) • E σ) ≤ Drel ρ σ + 2 * qjs ρ (E ρ) := by
  set Y := (1 / 2 : ℝ) • σ + (1 / 2 : ℝ) • E σ with hY
  have hEρ := hE.posDef hρ
  have hEσ := hE.posDef hσ
  have hEY : E Y = E σ := by
    rw [hY, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hE.idem, ← add_smul]
    norm_num
  have hYpd : Y.PosDef := by
    rw [hY]
    exact posDef_convex_comb hσ hEσ (by norm_num) (by norm_num) (by norm_num)
  have h1 := Drel_add_eq_two_qjs_add ρ (E ρ) Y
  have h2 := Drel_convex_comb_le hρ hEρ hσ hEσ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  rw [← hY] at h2
  have h3 := hE.Drel_le hEρ hYpd
  rw [hE.idem, hEY] at h3
  linarith

/-! ## The lazy average -/

variable {m : ℕ}

/-- The family `id, …, id, E_0, …, E_{m−1}`, whose average is the lazy average of the `E_i`. -/
def lazyFam (E : Fin m → Mat →ₗ[ℂ] Mat) : Fin (m + m) → Mat →ₗ[ℂ] Mat :=
  Fin.append (fun _ => LinearMap.id) E

theorem isCondExp_lazyFam {E : Fin m → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i)) (i : Fin (m + m)) :
    IsCondExp (lazyFam E i) := by
  refine Fin.addCases (motive := fun i => IsCondExp (lazyFam E i)) (fun j => ?_) (fun j => ?_) i
  · rw [lazyFam, Fin.append_left]; exact Rqc.isCondExp_linearMap_id
  · rw [lazyFam, Fin.append_right]; exact hE j

omit [Fintype ι] [DecidableEq ι] in
theorem lazyFam_fixes {E : Fin m → Mat →ₗ[ℂ] Mat} {F : Mat →ₗ[ℂ] Mat} (hEF : ∀ i X, E i (F X) = F X)
    (i : Fin (m + m)) (X : Mat) : lazyFam E i (F X) = F X := by
  refine Fin.addCases (motive := fun i => lazyFam E i (F X) = F X) (fun j => ?_) (fun j => ?_) i
  · rw [lazyFam, Fin.append_left]; rfl
  · rw [lazyFam, Fin.append_right]; exact hEF j X

omit [Fintype ι] [DecidableEq ι] in
/-- `Φ σ = m⁻¹ Σ_i (σ + E_i σ)/2`. -/
theorem avgMap_lazyFam_apply (E : Fin m → Mat →ₗ[ℂ] Mat) (σ : Mat) :
    avgMap (lazyFam E) σ = ∑ i, (m : ℝ)⁻¹ • ((1 / 2 : ℝ) • σ + (1 / 2 : ℝ) • E i σ) := by
  have h : ((m + m : ℕ) : ℝ)⁻¹ = (m : ℝ)⁻¹ * (1 / 2) := by
    push_cast
    rw [← two_mul, mul_inv, mul_comm, one_div]
  rw [avgMap_apply, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lazyFam, Fin.append_left, Fin.append_right, h, smul_add, smul_smul, smul_smul, LinearMap.id_apply]

/-- **Entropy of the iterated lazy average**: `D(ρ‖Φⁿ ρ) ≤ (2n/m) Σ_i qjs(ρ, E_i ρ)`. -/
theorem Drel_lazy_pow_le (hm : 0 < m) {E : Fin m → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i)) {ρ : Mat}
    (hρ : ρ.PosDef) (n : ℕ) :
    Drel ρ ((avgMap (lazyFam E) ^ n) ρ) ≤ 2 * n / m * ∑ i, qjs ρ (E i ρ) := by
  have hmm : 0 < m + m := by omega
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  induction n with
  | zero => simp [Drel_self]
  | succ n ih =>
    set σ := (avgMap (lazyFam E) ^ n) ρ with hσdef
    have hσ : σ.PosDef := posDef_avgMap_pow hmm (isCondExp_lazyFam hE) n hρ
    have hsum : ∑ _i : Fin m, (m : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm']
    have h1 := Drel_sum_smul_le Finset.univ (fun _ : Fin m => (m : ℝ)⁻¹) (fun _ => ρ)
      (fun i => (1 / 2 : ℝ) • σ + (1 / 2 : ℝ) • E i σ) (fun _ _ => by positivity) hsum (fun _ _ => hρ)
      (fun i _ => posDef_convex_comb hσ ((hE i).posDef hσ) (by norm_num) (by norm_num) (by norm_num))
    beta_reduce at h1
    rw [sum_inv_smul_const hm, ← avgMap_lazyFam_apply] at h1
    have h2 : ∑ i, (m : ℝ)⁻¹ * Drel ρ ((1 / 2 : ℝ) • σ + (1 / 2 : ℝ) • E i σ) ≤
        ∑ i, (m : ℝ)⁻¹ * (Drel ρ σ + 2 * qjs ρ (E i ρ)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Drel_lazy_step_le (hE i) hρ hσ) (by positivity)
    have h3 : ∑ i, (m : ℝ)⁻¹ * (Drel ρ σ + 2 * qjs ρ (E i ρ)) =
        Drel ρ σ + 2 / m * ∑ i, qjs ρ (E i ρ) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      field_simp
    have e : (avgMap (lazyFam E) ^ (n + 1)) ρ = avgMap (lazyFam E) σ := by rw [pow_succ', Module.End.mul_apply]
    rw [e]
    have e2 : (2 : ℝ) * ((n + 1 : ℕ) : ℝ) / m * ∑ i, qjs ρ (E i ρ)
        = 2 / m * ∑ i, qjs ρ (E i ρ) + 2 * n / m * ∑ i, qjs ρ (E i ρ) := by
      push_cast; ring
    rw [e2]
    linarith

/-! ## The gap of the lazy average -/

omit [DecidableEq ι] in
theorem hsN_smul (c : ℝ) (X : Mat) : hsN (c • X) = c ^ 2 * hsN X := by
  simp only [hsN, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
    Complex.smul_re, smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- `hsN_smul` for a real number `c` as a complex scalar. -/
theorem hsN_csmul (c : ℝ) (X : Mat) : hsN ((c : ℂ) • X) = c ^ 2 * hsN X :=
  hsN_smul c X

omit [DecidableEq ι] in
theorem hsN_zero : hsN (0 : Mat) = 0 := by
  simp [hsN]

/-- `‖(Y + E Y)/2‖² ≤ ‖Y‖² − (3/4) hsF E Y`. -/
theorem hsN_half_add_le {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (Y : Mat) :
    hsN ((1 / 2 : ℝ) • Y + (1 / 2 : ℝ) • E Y) ≤ hsN Y - 3 / 4 * hsF E Y := by
  set W := Y - E Y with hW
  have e : (1 / 2 : ℝ) • Y + (1 / 2 : ℝ) • E Y = E Y + (1 / 2 : ℝ) • W := by
    rw [hW]; module
  have hEW : E W = 0 := by rw [hW, map_sub, hE.idem, sub_self]
  have h := hsN_pythagoras hE (E Y + (1 / 2 : ℝ) • W)
  have hE' : E (E Y + (1 / 2 : ℝ) • W) = E Y := by
    rw [map_add, LinearMap.map_smul_of_tower, hEW, smul_zero, add_zero, hE.idem]
  rw [hE', add_sub_cancel_left, hsN_smul] at h
  have h2 := hsN_pythagoras hE Y
  rw [e, h, hsF_eq hE, ← hW]
  rw [← hW] at h2
  linarith

omit [DecidableEq ι] in
/-- Convexity of `hsN` under an average. -/
theorem hsN_sum_inv_le (hm : 0 < m) (Z : Fin m → Mat) :
    hsN (∑ i, (m : ℝ)⁻¹ • Z i) ≤ (m : ℝ)⁻¹ * ∑ i, hsN (Z i) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  set A := ∑ i, (m : ℝ)⁻¹ • Z i with hA
  have h0 : 0 ≤ ∑ i, hsN (Z i - A) := Finset.sum_nonneg fun _ _ => hsN_nonneg _
  have h1 : ∀ i, hsN (Z i - A) = hsN (Z i) + hsN A - 2 * (Aᴴ * Z i).trace.re := by
    intro i
    have h := hsN_add (Z i - A) A
    rw [sub_add_cancel] at h
    have h' : ((Z i - A)ᴴ * A).trace.re = (Aᴴ * Z i).trace.re - hsN A := by
      have hc : ((Z i)ᴴ * A).trace.re = (Aᴴ * Z i).trace.re := by
        have := congrArg Complex.re (Matrix.trace_conjTranspose (Aᴴ * Z i))
        rw [conjTranspose_mul, conjTranspose_conjTranspose] at this
        simpa using this
      rw [conjTranspose_sub, Matrix.sub_mul, trace_sub, Complex.sub_re, hc]
      rfl
    rw [h'] at h
    linarith
  have h2 : ∑ i, (Aᴴ * Z i).trace.re = m * hsN A := by
    have e : hsN A = (m : ℝ)⁻¹ * ∑ i, (Aᴴ * Z i).trace.re := by
      conv_lhs => unfold hsN; arg 1; arg 1; arg 2; rw [hA]
      rw [Matrix.mul_sum, trace_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
    rw [e, ← mul_assoc, mul_inv_cancel₀ hm', one_mul]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < m)]
  nlinarith

/-- **The gap of the lazy average**: `‖(Φ − F) X‖² ≤ (1 − c/(2m)) ‖X‖²`. -/
theorem hsN_lazy_sub_le (hm : 0 < m) {E : Fin m → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i))
    {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) (hEF : ∀ i X, E i (F X) = F X) {c : ℝ}
    (hgap : ∀ X : Mat, c * hsF F X ≤ ∑ i, hsF (E i) X) (X : Mat) :
    hsN ((avgMap (lazyFam E) - F) X) ≤ Real.exp (-(c / (2 * m))) * hsN X := by
  have hm' : (0 : ℝ) < m := by positivity
  have hmm : 0 < m + m := by omega
  set Y := X - F X with hY
  have hFY : (avgMap (lazyFam E) - F) X = avgMap (lazyFam E) Y := by
    rw [LinearMap.sub_apply, hY, map_sub, avgMap_apply_of_fixed hmm fun i => lazyFam_fixes hEF i X]
  have hdef : ∀ i, hsF (E i) Y = hsF (E i) X := by
    intro i
    have e : Y - E i Y = X - E i X := by rw [hY, map_sub, hEF]; abel
    rw [hsF_eq (hE i), hsF_eq (hE i), e]
  have hsum : hsN (avgMap (lazyFam E) Y) ≤ hsN Y - 3 / (4 * m) * ∑ i, hsF (E i) X := by
    rw [avgMap_lazyFam_apply]
    refine (hsN_sum_inv_le hm _).trans ?_
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsN_half_add_le (hE i) Y
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_congr rfl fun i _ => hdef i] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hYF : hsF F X = hsN Y := hsF_eq hF X
  have hYX : hsN Y ≤ hsN X := hsN_sub_map_le hF X
  have hS : 0 ≤ ∑ i, hsF (E i) X := Finset.sum_nonneg fun i _ => hsF_nonneg (hE i) X
  have h1 : hsN (avgMap (lazyFam E) Y) ≤ (1 - c / (2 * m)) * hsN Y := by
    have hg := hgap X
    rw [hYF] at hg
    have h2 : c / (2 * m) * hsN Y ≤ 3 / (4 * m) * ∑ i, hsF (E i) X := by
      have h3 : c / (2 * m) * hsN Y ≤ 1 / (2 * m) * ∑ i, hsF (E i) X := by
        rw [div_mul_eq_mul_div, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hg (by positivity)
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ hS)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  rw [hFY]
  refine h1.trans ?_
  have h4 : 1 - c / (2 * m) ≤ Real.exp (-(c / (2 * m))) := by
    have := Real.add_one_le_exp (-(c / (2 * m)))
    linarith
  exact (mul_le_mul_of_nonneg_right h4 (hsN_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hYX (Real.exp_pos _).le)

/-! ## The tangent step

The proof of `Rqc.Drel_condExp_le_avg_of_pos` up to its convexity step, stated on its own. -/

/-- `(1 − 2C λ^{2K}) · D(ρ‖F ρ) ≤ D(ρ‖Φ^{2K} ρ)` under the hypotheses of `Rqc.Drel_condExp_le_avg_of_pos`. -/
theorem Drel_condExp_sub_lazy_le {M : ℕ} (hM : 0 < M) {E : Fin M → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i))
    {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) (hEF : ∀ i X, E i (F X) = F X) {lam : ℝ}
    (hS : ∀ X : Mat, (((avgMap E - F) X)ᴴ * (avgMap E - F) X).trace.re ≤ lam ^ 2 * (Xᴴ * X).trace.re)
    {C : ℝ} (hC : 1 ≤ C) {ρ : Mat} (hρ : ρ.PosDef) (hρC : (C • F ρ - ρ).PosSemidef) {K : ℕ} (hK : 0 < K) :
    (1 - 2 * C * lam ^ (2 * K)) * Drel ρ (F ρ) ≤ Drel ρ ((avgMap E ^ (K + K)) ρ) := by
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
  linarith

/-! ## Block factorisation -/

/-- **Block factorisation with `qjs`.** Conditional expectations `E_i` fixing the range of `F`, with the gap
`c · hsF F X ≤ Σ_i hsF E_i X`, and `ρ ≻ 0` with `ρ ≤ C · F ρ`:
`D(ρ‖F ρ) ≤ (16 log (4C) / c + 16 / m) Σ_i qjs(ρ, E_i ρ)`. -/
theorem Drel_le_sum_qjs (hm : 0 < m) {E : Fin m → Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i))
    {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) (hEF : ∀ i X, E i (F X) = F X) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ X : Mat, c * hsF F X ≤ ∑ i, hsF (E i) X) {C : ℝ} (hC : 1 ≤ C) {ρ : Mat} (hρ : ρ.PosDef)
    (hρC : (C • F ρ - ρ).PosSemidef) :
    Drel ρ (F ρ) ≤ (16 * Real.log (4 * C) / c + 16 / m) * ∑ i, qjs ρ (E i ρ) := by
  have hm' : (0 : ℝ) < m := by positivity
  have hmm : 0 < m + m := by omega
  have hlog : 0 ≤ Real.log (4 * C) := Real.log_nonneg (by linarith)
  set t := 2 * (m : ℝ) * Real.log (4 * C) / c with ht
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  set K := ⌈t⌉₊ + 1 with hKdef
  have hK : 0 < K := by omega
  have hKt : t ≤ (K : ℝ) := by
    rw [hKdef]; push_cast
    linarith [Nat.le_ceil t]
  have hKt' : (K : ℝ) ≤ t + 2 := by
    rw [hKdef]; push_cast
    linarith [Nat.ceil_lt_add_one ht0]
  set lam := Real.exp (-(c / (4 * m))) with hlam
  have hlam2 : lam ^ 2 = Real.exp (-(c / (2 * m))) := by
    rw [hlam, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hS : ∀ X : Mat, (((avgMap (lazyFam E) - F) X)ᴴ * (avgMap (lazyFam E) - F) X).trace.re ≤
      lam ^ 2 * (Xᴴ * X).trace.re := by
    intro X
    rw [hlam2]
    exact hsN_lazy_sub_le hm hE hF hEF hgap X
  have hsmall : 4 * C * lam ^ (2 * K) ≤ 1 := by
    have e : lam ^ (2 * K) = Real.exp (-(c / (2 * m) * K)) := by
      rw [pow_mul, hlam2, ← Real.exp_nat_mul]
      congr 1
      ring
    have h1 : Real.log (4 * C) ≤ c / (2 * m) * K := by
      have h2 := mul_le_mul_of_nonneg_left hKt (show 0 ≤ c / (2 * m) by positivity)
      have h3 : c / (2 * m) * t = Real.log (4 * C) := by
        rw [ht]; field_simp
      linarith
    have h4 : Real.exp (-(c / (2 * m) * K)) ≤ (4 * C)⁻¹ := by
      refine (Real.exp_le_exp.2 (neg_le_neg h1)).trans (le_of_eq ?_)
      rw [Real.exp_neg, Real.exp_log (by positivity)]
    rw [e]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
    exact mul_inv_cancel₀ (by positivity)
  -- the block factorisation for the lazy family gives the tangent step; we redo its convexity step with `qjs`
  have hω : (F ρ).PosDef := hF.posDef hρ
  have hD : 0 ≤ Drel ρ (F ρ) := by
    have h1 := bkm_sub_le_Drel hρ hω (by rw [hF.trace]) hC hρC
    have h2 := bkm_nonneg hω (ρ - F ρ)
    nlinarith
  have htan := Drel_condExp_sub_lazy_le hmm (isCondExp_lazyFam hE) hF (lazyFam_fixes hEF) hS hC hρ hρC hK
  have hconv := Drel_lazy_pow_le hm hE hρ (K + K)
  have hQ : 0 ≤ ∑ i, qjs ρ (E i ρ) := Finset.sum_nonneg fun i _ =>
    qjs_nonneg_of_trace_re_eq hρ ((hE i).posDef hρ) (by rw [(hE i).trace])
  have h5 : 2 * C * lam ^ (2 * K) * Drel ρ (F ρ) ≤ 1 / 2 * Drel ρ (F ρ) :=
    mul_le_mul_of_nonneg_right (by linarith) hD
  have h6 : Drel ρ (F ρ) ≤ 2 * (2 * ((K + K : ℕ) : ℝ) / m * ∑ i, qjs ρ (E i ρ)) := by linarith
  refine h6.trans ?_
  have e : 2 * (2 * ((K + K : ℕ) : ℝ) / m * ∑ i, qjs ρ (E i ρ)) = 8 * (K : ℝ) / m * ∑ i, qjs ρ (E i ρ) := by
    push_cast; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hQ
  have h7 : 8 * (K : ℝ) / m ≤ 8 * (t + 2) / m :=
    div_le_div_of_nonneg_right (by linarith) hm'.le
  refine h7.trans (le_of_eq ?_)
  rw [ht]
  field_simp
  ring

end StrongKDesign

end

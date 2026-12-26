import Mathlib
import RqcLean.Matrix.Projections.DeleteGates

/-!
# Two layers of gates and weights on initial segments

Think of a chain of sites `1, …, n`. The operator `V i ≥ 0` belongs to the first `i` sites, and the orthogonal
projection `E i`, `1 ≤ i < n`, is the average over a gate on the sites `i, i + 1`. So `E i` commutes with `V j` for
`j ≠ i`. The only quantitative input about one gate is an inequality that bounds `E i (L + V i)^(-t) E i` by powers of
`L + V (i - 1)` and `L + V (i + 1)` (`WeightedChain.one_gate`). This file derives a bound for the product of the two
layers, that is, of the gates with odd `i` followed by the gates with even `i`.

## Main results

* `shiftRpow L A s`: the operator `(L + A)^s`, defined by the functional calculus;
* `WeightedChain`: the list of assumptions;
* `WeightedChain.form_layer_le`: the inequality for one gate, used once for every gate of a layer;
* **`WeightedChain.norm_sq_layers_le`**: if `V n x = v x` with `v ≥ 0`, then
  `‖F O x‖² ≤ b^(p t) κ^(-t (n - 1)) (L / (L + v))^((p' - p) t) ‖x‖²`, where `O` is the product of the gates with
  odd `i` and `F` the product of the gates with even `i`. This holds for even and for odd `n`;
* `WeightedChain.norm_sq_layers_le_rpow_dim`: for `L ≥ 1`, `κ ≤ 1` and `p ≤ p'`, the bound in the form
  `C (q^n)^a (1 + v)^(-(p' - p) t) ‖x‖²` with `a = t log_q (1 / κ)` and `C = b^(p t) L^((p' - p) t)`.

## Proof

Let `z = O x` and `y = F z`, and let `W` be the product of the `(L + V i)^t` with `i` odd and the `(L + V i)^(-t)` with
`i` even, `1 ≤ i < n`. Then `‖y‖² = ⟪y, z⟫`, and by the Cauchy–Schwarz inequality `‖y‖⁴ ≤ ⟪y, W y⟫ ⟪z, W⁻¹ z⟫`. In
the first factor the inequality for one gate is applied at every even `i`, in the second one at every odd `i`. The new
powers cancel all others, except at the ends of the chain.
-/

noncomputable section

namespace Rqc

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## Powers of `L + A` -/

/-- The functional calculus on an eigenvector: if `T y = v y`, then `f(T) y = f(v) y`. -/
theorem cfc_apply_of_eigenvector_of_continuousOn {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {v : ℝ} {y : H} (hy : T y = (v : ℂ) • y)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ T)) : cfc f T y = ((f v : ℝ) : ℂ) • y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [map_zero, smul_zero]
  have halg : ∀ r : ℝ, (algebraMap ℝ (H →L[ℂ] H) r) y = (r : ℂ) • y := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have hv : v ∈ spectrum ℝ T := by
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have h1 : (u : H →L[ℂ] H) y = 0 := by
      rw [hu, _root_.sub_apply, halg, hy, sub_self]
    have h2 : ((↑u⁻¹ : H →L[ℂ] H) * (u : H →L[ℂ] H)) y = 0 := by
      rw [mul_apply_eq_comp, h1, map_zero]
    rw [Units.inv_mul] at h2
    exact hy0 h2
  have key : ∀ g : C(spectrum ℝ T, ℝ), cfcHom hT g y = ((g ⟨v, hv⟩ : ℝ) : ℂ) • y := by
    intro g
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      have h1 : cfcHom hT (ContinuousMap.const _ r) = algebraMap ℝ (H →L[ℂ] H) r := AlgHomClass.commutes (cfcHom hT) r
      rw [h1, halg]
      rfl
    | id =>
      rw [cfcHom_id]
      exact hy
    | star_id =>
      rw [map_star, cfcHom_id, hT.star_eq]
      exact hy
    | add f g hf hg =>
      rw [map_add, _root_.add_apply, hf, hg, ContinuousMap.add_apply, Complex.ofReal_add, add_smul]
    | mul f g hf hg =>
      rw [map_mul, mul_apply_eq_comp, hg, map_smul, hf, smul_smul, ContinuousMap.mul_apply, Complex.ofReal_mul,
        mul_comm]
    | frequently f hf =>
      have h1 : Continuous fun g : C(spectrum ℝ T, ℝ) => cfcHom hT g y :=
        (ContinuousLinearMap.apply ℂ H y).continuous.comp (cfcHom_continuous hT)
      have h2 : Continuous fun g : C(spectrum ℝ T, ℝ) => ((g ⟨v, hv⟩ : ℝ) : ℂ) • y := by fun_prop
      exact hf.mem_of_closed (isClosed_eq h1 h2)
  rw [cfc_apply f T hT hf]
  exact key _

/-- The operator `(L + A)^s`, defined by the functional calculus. -/
def shiftRpow (L : ℝ) (A : H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H := cfc (fun x : ℝ => (L + x) ^ s) A

variable {L : ℝ}

/-- `x ↦ (L + x)^s` is continuous on the spectrum of a nonnegative operator, for `L > 0`. -/
theorem continuousOn_shift_rpow (hL : 0 < L) {A : H →L[ℂ] H} (hA : 0 ≤ A) (s : ℝ) :
    ContinuousOn (fun x : ℝ => (L + x) ^ s) (spectrum ℝ A) := fun _ hx =>
  ((continuous_const.add continuous_id).continuousAt.rpow_const
    (Or.inl (add_pos_of_pos_of_nonneg hL (spectrum_nonneg_of_nonneg hA hx)).ne')).continuousWithinAt

/-- `(L + A)^s` is self-adjoint. -/
theorem isSelfAdjoint_shiftRpow (A : H →L[ℂ] H) (s : ℝ) : IsSelfAdjoint (shiftRpow L A s) := cfc_predicate _ _

/-- `(L + A)^(s + s') = (L + A)^s (L + A)^s'`. -/
theorem shiftRpow_add (hL : 0 < L) {A : H →L[ℂ] H} (hA : 0 ≤ A) (s s' : ℝ) :
    shiftRpow L A (s + s') = shiftRpow L A s * shiftRpow L A s' := by
  unfold shiftRpow
  rw [← cfc_mul _ _ A (continuousOn_shift_rpow hL hA s) (continuousOn_shift_rpow hL hA s')]
  exact cfc_congr fun x hx => Real.rpow_add (add_pos_of_pos_of_nonneg hL (spectrum_nonneg_of_nonneg hA hx)) s s'

/-- `(L + A)^0 = 1`. -/
theorem shiftRpow_zero {A : H →L[ℂ] H} (hA : 0 ≤ A) : shiftRpow L A 0 = 1 := by
  have hs : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  unfold shiftRpow
  simp only [Real.rpow_zero]
  exact cfc_const_one ℝ A

/-- An operator that commutes with `A` commutes with `(L + A)^s`. -/
theorem commute_shiftRpow {T A : H →L[ℂ] H} (h : Commute T A) (s : ℝ) : Commute T (shiftRpow L A s) :=
  (h.symm.cfc_real _).symm

/-- `(L + A)^s y = (L + v)^s y` if `A y = v y`. -/
theorem shiftRpow_apply_of_eigenvector (hL : 0 < L) {A : H →L[ℂ] H} (hA : 0 ≤ A) {v : ℝ} {y : H}
    (hy : A y = (v : ℂ) • y) (s : ℝ) : shiftRpow L A s y = (((L + v) ^ s : ℝ) : ℂ) • y :=
  cfc_apply_of_eigenvector_of_continuousOn (IsSelfAdjoint.of_nonneg hA) hy (continuousOn_shift_rpow hL hA s)

/-- Let `0 ≤ A ≤ b B` with `b ≥ 1`, let `A` and `B` commute, and let `B y = v y`. Then
`⟪y, (L + A)^s y⟫ ≤ (b (L + v))^s ‖y‖²` for every `s ≥ 0`. -/
theorem re_inner_shiftRpow_le [FiniteDimensional ℂ H] (hL : 0 < L) {A B : H →L[ℂ] H} (hA : 0 ≤ A) {b : ℝ}
    (hb : 1 ≤ b) (hAB : A ≤ b • B) (hc : Commute A B) {s : ℝ} (hs : 0 ≤ s) {v : ℝ} {y : H}
    (hy : B y = (v : ℂ) • y) : (⟪y, shiftRpow L A s y⟫_ℂ).re ≤ (b * (L + v)) ^ s * ‖y‖ ^ 2 := by
  -- diagonalise `A` on the eigenspace of `B`
  let K : Submodule ℂ H := Module.End.eigenspace (B : H →ₗ[ℂ] H) (v : ℂ)
  have hK : ∀ w ∈ K, (A : H →ₗ[ℂ] H) w ∈ K := fun w hw => by
    have hw' : B w = (v : ℂ) • w := Module.End.mem_eigenspace_iff.1 hw
    refine Module.End.mem_eigenspace_iff.2 ?_
    change B (A w) = (v : ℂ) • A w
    rw [← map_smul, ← hw']
    exact (DFunLike.congr_fun hc.eq w).symm
  have hsym : (A : H →ₗ[ℂ] H).IsSymmetric := (IsSelfAdjoint.of_nonneg hA).isSymmetric
  have hS := hsym.restrict_invariant hK
  let e := hS.eigenvectorBasis rfl
  let a := hS.eigenvalues rfl
  have hAe : ∀ i, A (e i : H) = ((a i : ℝ) : ℂ) • (e i : H) := fun i =>
    congrArg Subtype.val (hS.apply_eigenvectorBasis rfl i)
  have hBe : ∀ i, B (e i : H) = (v : ℂ) • (e i : H) := fun i => Module.End.mem_eigenspace_iff.1 (e i).2
  have hn : ∀ i, ⟪(e i : H), (e i : H)⟫_ℂ = 1 := fun i => by
    have h1 : ‖(e i : H)‖ = 1 := e.orthonormal.1 i
    rw [inner_self_eq_norm_sq_to_K, h1]
    simp
  have ha0 : ∀ i, 0 ≤ a i := fun i => by
    have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.1 hA).re_inner_nonneg_right (e i : H)
    rw [hAe, inner_smul_right, hn, mul_one] at h1
    exact h1
  have ha1 : ∀ i, a i ≤ b * v := fun i => by
    have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.1 (sub_nonneg.2 hAB)).re_inner_nonneg_right (e i : H)
    have h2 : (b • B - A) (e i : H) = ((b * v - a i : ℝ) : ℂ) • (e i : H) := by
      rw [_root_.sub_apply, hAe, Complex.ofReal_sub, sub_smul, Complex.ofReal_mul, mul_smul, ← hBe]
      rfl
    rw [h2, inner_smul_right, hn, mul_one] at h1
    exact sub_nonneg.1 h1
  let Y : K := ⟨y, Module.End.mem_eigenspace_iff.2 hy⟩
  have hsum : y = ∑ i, ⟪e i, Y⟫_ℂ • (e i : H) := by
    have h1 := congrArg K.subtype (e.sum_repr' Y)
    rw [map_sum] at h1
    exact h1.symm
  have hw : shiftRpow L A s y = ∑ i, (⟪e i, Y⟫_ℂ * (((L + a i) ^ s : ℝ) : ℂ)) • (e i : H) := by
    conv_lhs => rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, shiftRpow_apply_of_eigenvector hL hA (hAe i), smul_smul]
  have hnorm : ‖y‖ ^ 2 = ∑ i, ‖⟪e i, Y⟫_ℂ‖ ^ 2 := (e.sum_sq_norm_inner_right Y).symm
  have hform : (⟪y, shiftRpow L A s y⟫_ℂ).re = ∑ i, (L + a i) ^ s * ‖⟪e i, Y⟫_ℂ‖ ^ 2 := by
    rw [hw, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ⟪y, (e i : H)⟫_ℂ = (starRingEnd ℂ) ⟪e i, Y⟫_ℂ := (inner_conj_symm Y (e i)).symm
    rw [inner_smul_right, h1, mul_right_comm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, mul_comm]
  rw [hform, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine Real.rpow_le_rpow (add_nonneg hL.le (ha0 i)) ?_ hs
  nlinarith only [ha1 i, mul_nonneg (sub_nonneg.2 hb) hL.le]

/-! ## Products of weights -/

/-- The product of the operators `(L + V j)^(c j)` over `j < N`. -/
def weightProd (L : ℝ) (V : ℕ → H →L[ℂ] H) (N : ℕ) (c : ℕ → ℝ) : H →L[ℂ] H :=
  ((List.range N).map fun j => shiftRpow L (V j) (c j)).prod

/-- The quadratic form `⟪y, ∏ (L + V j)^(c j) y⟫`. -/
def weightForm (L : ℝ) (V : ℕ → H →L[ℂ] H) (N : ℕ) (c : ℕ → ℝ) (y : H) : ℝ := (⟪y, weightProd L V N c y⟫_ℂ).re

variable {V : ℕ → H →L[ℂ] H} {N : ℕ}

theorem weightProd_succ (L : ℝ) (V : ℕ → H →L[ℂ] H) (N : ℕ) (c : ℕ → ℝ) :
    weightProd L V (N + 1) c = weightProd L V N c * shiftRpow L (V N) (c N) := by
  simp [weightProd, List.range_succ]

theorem weightProd_congr {c c' : ℕ → ℝ} (h : ∀ j < N, c j = c' j) : weightProd L V N c = weightProd L V N c' := by
  unfold weightProd
  congr 1
  exact List.map_congr_left fun j hj => by rw [h j (List.mem_range.1 hj)]

theorem weightForm_congr {c c' : ℕ → ℝ} (h : ∀ j < N, c j = c' j) (y : H) :
    weightForm L V N c y = weightForm L V N c' y := by
  rw [weightForm, weightForm, weightProd_congr h]

/-- An operator that commutes with every factor commutes with the product. -/
theorem commute_weightProd {T : H →L[ℂ] H} {c : ℕ → ℝ} (h : ∀ j < N, Commute T (shiftRpow L (V j) (c j))) :
    Commute T (weightProd L V N c) :=
  commute_list_map_prod fun j hj => h j (List.mem_range.1 hj)

/-- Powers of commuting operators commute. -/
theorem commute_shiftRpow_shiftRpow {A B : H →L[ℂ] H} (h : Commute A B) (s s' : ℝ) :
    Commute (shiftRpow L A s) (shiftRpow L B s') :=
  commute_shiftRpow (commute_shiftRpow h.symm s).symm s'

/-- Products of weights multiply by adding the exponents. -/
theorem weightProd_add (hL : 0 < L) (hV : ∀ j < N, 0 ≤ V j) (hc : ∀ i < N, ∀ j < N, Commute (V i) (V j))
    (c c' : ℕ → ℝ) : weightProd L V N (fun j => c j + c' j) = weightProd L V N c * weightProd L V N c' := by
  induction N with
  | zero => simp [weightProd]
  | succ N ih =>
    have h1 : Commute (weightProd L V N c') (shiftRpow L (V N) (c N)) :=
      (commute_weightProd fun j hj =>
        commute_shiftRpow_shiftRpow (hc N (Nat.lt_succ_self N) j (Nat.lt_succ_of_lt hj)) _ _).symm
    rw [weightProd_succ, weightProd_succ, weightProd_succ, shiftRpow_add hL (hV N (Nat.lt_succ_self N)),
      ih (fun j hj => hV j (Nat.lt_succ_of_lt hj))
        fun i hi j hj => hc i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)]
    exact h1.mul_mul_mul_comm _ _

/-- A product of weights is self-adjoint. -/
theorem isSelfAdjoint_weightProd (hc : ∀ i < N, ∀ j < N, Commute (V i) (V j)) (c : ℕ → ℝ) :
    IsSelfAdjoint (weightProd L V N c) := by
  induction N with
  | zero => simp [weightProd]
  | succ N ih =>
    rw [weightProd_succ]
    refine (IsSelfAdjoint.commute_iff (ih fun i hi j hj => hc i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
      (isSelfAdjoint_shiftRpow _ _)).1 ?_
    exact (commute_weightProd fun j hj =>
      commute_shiftRpow_shiftRpow (hc N (Nat.lt_succ_self N) j (Nat.lt_succ_of_lt hj)) _ _).symm

/-- With all exponents `0` the product of weights is `1`. -/
theorem weightProd_eq_one (hV : ∀ j < N, 0 ≤ V j) {c : ℕ → ℝ} (h : ∀ j < N, c j = 0) : weightProd L V N c = 1 := by
  induction N with
  | zero => simp [weightProd]
  | succ N ih =>
    rw [weightProd_succ, ih (fun j hj => hV j (Nat.lt_succ_of_lt hj)) fun j hj => h j (Nat.lt_succ_of_lt hj),
      h N (Nat.lt_succ_self N), shiftRpow_zero (hV N (Nat.lt_succ_self N)), one_mul]

/-- With only one exponent different from `0` the product of weights has one factor. -/
theorem weightProd_eq_single (hV : ∀ j < N, 0 ≤ V j) {i : ℕ} (hi : i < N) {c : ℕ → ℝ}
    (h : ∀ j < N, j ≠ i → c j = 0) : weightProd L V N c = shiftRpow L (V i) (c i) := by
  induction N with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ N ih =>
    rw [weightProd_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · rw [ih (fun j hj => hV j (Nat.lt_succ_of_lt hj)) hlt fun j hj => h j (Nat.lt_succ_of_lt hj),
        h N (Nat.lt_succ_self N) hlt.ne', shiftRpow_zero (hV N (Nat.lt_succ_self N)), mul_one]
    · rw [weightProd_eq_one (fun j hj => hV j (Nat.lt_succ_of_lt hj))
        fun j hj => h j (Nat.lt_succ_of_lt hj) hj.ne, one_mul]

/-- A product of weights with two factors. -/
theorem weightProd_pair (hL : 0 < L) (hV : ∀ j < N, 0 ≤ V j) (hc : ∀ i < N, ∀ j < N, Commute (V i) (V j)) {i m : ℕ}
    (hi : i < N) (hm : m < N) (a s : ℝ) :
    weightProd L V N (fun j => (if j = i then a else 0) + (if j = m then s else 0)) =
      shiftRpow L (V i) a * shiftRpow L (V m) s := by
  rw [weightProd_add hL hV hc, weightProd_eq_single hV hi fun j _ hj => ite_eq_right hj,
    weightProd_eq_single hV hm fun j _ hj => ite_eq_right hj, ite_eq_left rfl, ite_eq_left rfl]

/-- Splitting off a square: if `e = d + c + d`, then `⟪y, W(e) y⟫ = ⟪u, W(c) u⟫` with `u = W(d) y`. -/
theorem weightForm_eq_conj (hL : 0 < L) (hV : ∀ j < N, 0 ≤ V j) (hc : ∀ i < N, ∀ j < N, Commute (V i) (V j))
    {c d e : ℕ → ℝ} (h : ∀ j < N, e j = d j + (c j + d j)) (y : H) :
    weightForm L V N e y = weightForm L V N c (weightProd L V N d y) := by
  rw [weightForm, weightForm, weightProd_congr h, weightProd_add hL hV hc d fun j => c j + d j,
    weightProd_add hL hV hc c d]
  exact congrArg Complex.re ((isSelfAdjoint_weightProd hc d).isSymmetric _ _).symm

/-- `⟪y, W(e) y⟫ = ‖W(d) y‖²` for `e = 2 d`. -/
theorem weightForm_eq_norm_sq (hL : 0 < L) (hV : ∀ j < N, 0 ≤ V j) (hc : ∀ i < N, ∀ j < N, Commute (V i) (V j))
    {d e : ℕ → ℝ} (h : ∀ j < N, e j = d j + d j) (y : H) :
    weightForm L V N e y = ‖weightProd L V N d y‖ ^ 2 := by
  rw [weightForm_eq_conj hL hV hc (c := fun _ => 0) (d := d) (fun j hj => by rw [h j hj, zero_add]), weightForm,
    weightProd_eq_one hV fun _ _ => rfl]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _)

/-- The form with two factors, on a vector with `V i y = 0`. -/
theorem weightForm_pair_of_apply_eq_zero (hL : 0 < L) (hV : ∀ j < N, 0 ≤ V j)
    (hc : ∀ i < N, ∀ j < N, Commute (V i) (V j)) {i m : ℕ} (hi : i < N) (hm : m < N) (a s : ℝ) {y : H}
    (hy : V i y = 0) :
    weightForm L V N (fun j => (if j = m then s else 0) + (if j = i then a else 0)) y =
      L ^ a * (⟪y, shiftRpow L (V m) s y⟫_ℂ).re := by
  have h1 : shiftRpow L (V i) a y = ((L ^ a : ℝ) : ℂ) • y := by
    have h2 := shiftRpow_apply_of_eigenvector hL (hV i hi) (v := 0) (y := y)
      (by rw [hy, Complex.ofReal_zero, zero_smul]) a
    rwa [add_zero] at h2
  rw [weightForm, weightProd_pair hL hV hc hm hi, mul_apply_eq_comp, h1, map_smul, inner_smul_right,
    Complex.re_ofReal_mul]

/-! ## Orthogonal projections -/

/-- A product of commuting orthogonal projections is an orthogonal projection. -/
theorem isStarProjection_list_prod {κ : Type*} {f : κ → H →L[ℂ] H} {l : List κ} (hp : ∀ k ∈ l, IsStarProjection (f k))
    (hc : ∀ k ∈ l, ∀ m ∈ l, Commute (f k) (f m)) : IsStarProjection (l.map f).prod := by
  induction l with
  | nil => exact .one _
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons]
    exact (hp k List.mem_cons_self).mul (ih (fun m hm => hp m (List.mem_cons_of_mem k hm))
      fun i hi j hj => hc i (List.mem_cons_of_mem k hi) j (List.mem_cons_of_mem k hj))
      (commute_list_map_prod fun m hm => hc k List.mem_cons_self m (List.mem_cons_of_mem k hm))

/-- `‖P x‖² = re ⟪P x, x⟫` for an orthogonal projection `P`. -/
theorem norm_sq_eq_re_inner_of_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P) (x : H) :
    ‖P x‖ ^ 2 = (⟪P x, x⟫_ℂ).re := by
  have h1 : ⟪P x, P x⟫_ℂ = ⟪P (P x), x⟫_ℂ := (hP.isSelfAdjoint.isSymmetric (P x) x).symm
  have h2 : P (P x) = P x := DFunLike.congr_fun hP.isIdempotentElem.eq x
  rw [h2] at h1
  rw [← h1]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- An orthogonal projection does not increase norms. -/
theorem norm_apply_le_of_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P) (x : H) : ‖P x‖ ≤ ‖x‖ := by
  have h1 := norm_sq_eq_re_inner_of_isStarProjection hP x
  have h2 : (⟪P x, x⟫_ℂ).re ≤ ‖P x‖ * ‖x‖ := re_inner_le_norm (𝕜 := ℂ) (P x) x
  by_contra! h3
  nlinarith only [h1, h2, h3, norm_nonneg x]

/-- The Cauchy–Schwarz inequality with a weight and its inverse: `‖F z‖⁴ ≤ ⟪F z, W(c) F z⟫ ⟪z, W(-c) z⟫` for an
orthogonal projection `F`. -/
theorem norm_sq_sq_le_weightForm_mul (hL : 0 < L) (hV : ∀ j < N, 0 ≤ V j)
    (hVc : ∀ i < N, ∀ j < N, Commute (V i) (V j)) {F : H →L[ℂ] H} (hF : IsStarProjection F) (c : ℕ → ℝ) (z : H) :
    (‖F z‖ ^ 2) ^ 2 ≤ weightForm L V N c (F z) * weightForm L V N (fun j => -c j) z := by
  rw [weightForm_eq_norm_sq hL hV hVc (d := fun j => c j / 2) (fun j _ => by ring),
    weightForm_eq_norm_sq hL hV hVc (d := fun j => -c j / 2) (fun j _ => by ring), ← mul_pow]
  refine pow_le_pow_left₀ (sq_nonneg _) ?_ 2
  have h1 : weightProd L V N (fun j => c j / 2) * weightProd L V N (fun j => -c j / 2) = 1 := by
    rw [← weightProd_add hL hV hVc]
    exact weightProd_eq_one hV fun j _ => by ring
  have h2 : ⟪F z, z⟫_ℂ =
      ⟪weightProd L V N (fun j => c j / 2) (F z), weightProd L V N (fun j => -c j / 2) z⟫_ℂ := by
    have h3 := (isSelfAdjoint_weightProd (L := L) hVc fun j => c j / 2).isSymmetric (F z)
      (weightProd L V N (fun j => -c j / 2) z)
    refine Eq.trans ?_ h3.symm
    exact congrArg (fun T : H →L[ℂ] H => ⟪F z, T z⟫_ℂ) h1.symm
  rw [norm_sq_eq_re_inner_of_isStarProjection hF z, h2]
  exact re_inner_le_norm (𝕜 := ℂ) _ _

/-! ## The gates and the exponents -/

/-- The gates with odd index. -/
def oddGates (n : ℕ) : Finset ℕ := (Finset.range n).filter fun j => j % 2 = 1

/-- The gates with even index. -/
def evenGates (n : ℕ) : Finset ℕ := (Finset.range n).filter fun j => 1 ≤ j ∧ j % 2 = 0

theorem mem_oddGates {n j : ℕ} : j ∈ oddGates n ↔ 1 ≤ j ∧ j < n ∧ j % 2 = 1 := by
  rw [oddGates, Finset.mem_filter, Finset.mem_range]
  omega

theorem mem_evenGates {n j : ℕ} : j ∈ evenGates n ↔ 1 ≤ j ∧ j < n ∧ j % 2 = 0 := by
  rw [evenGates, Finset.mem_filter, Finset.mem_range]
  omega

/-- A list of the gates with odd index, as used in `WeightedChain.norm_sq_layers_le`. -/
theorem mem_range_filter_odd {n i : ℕ} :
    i ∈ (List.range n).filter (fun i => i % 2 = 1) ↔ 1 ≤ i ∧ i < n ∧ i % 2 = 1 := by
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

/-- A list of the gates with even index, as used in `WeightedChain.norm_sq_layers_le`. -/
theorem mem_range_filter_even {n i : ℕ} :
    i ∈ (List.range n).filter (fun i => 1 ≤ i ∧ i % 2 = 0) ↔ 1 ≤ i ∧ i < n ∧ i % 2 = 0 := by
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

/-- There are `n - 1` gates. -/
theorem card_evenGates_add_card_oddGates (n : ℕ) : (evenGates n).card + (oddGates n).card = n - 1 := by
  rw [← Finset.card_union_of_disjoint, ← Nat.card_Ico 1 n]
  · congr 1
    ext j
    rw [Finset.mem_union, mem_oddGates, mem_evenGates, Finset.mem_Ico]
    omega
  · refine Finset.disjoint_left.2 fun j h1 h2 => ?_
    have h3 := (mem_evenGates.1 h1).2.2
    have h4 := (mem_oddGates.1 h2).2.2
    omega

/-- The exponents of the weight `W`: `t` at odd `j` and `-t` at even `j`, for `1 ≤ j < n`, and `0` at `j = 0`
and `j ≥ n`. -/
def alternatingExp (t : ℝ) (n j : ℕ) : ℝ := if 1 ≤ j ∧ j < n then (if j % 2 = 1 then t else -t) else 0

/-- The exponents of `W` after all gates with even index have been used, for even `n`. -/
theorem alternatingExp_evenGates_of_even {t p p' : ℝ} (hp : p + p' = 1) {n : ℕ} (hn : 2 ≤ n) (hpar : n % 2 = 0) {j : ℕ}
    (hj : j < n + 1) :
    alternatingExp t n j + (if j ∈ evenGates n then t else 0) - (if j + 1 ∈ evenGates n then p * t else 0)
      - (if 1 ≤ j ∧ j - 1 ∈ evenGates n then p' * t else 0) =
      (if j = n - 1 then p * t else 0) + (if j = 1 then p' * t else 0) := by
  have hp't : p' * t = t - p * t := by
    rw [show p' = 1 - p by linarith only [hp]]
    ring
  simp only [alternatingExp, mem_evenGates, hp't]
  split_ifs <;> first | ring1 | (exfalso; omega)

/-- The exponents of `W⁻¹` after all gates with odd index have been used, for even `n`. -/
theorem alternatingExp_oddGates_of_even {t p p' : ℝ} (hp : p + p' = 1) {n : ℕ} (hn : 2 ≤ n) (hpar : n % 2 = 0) {j : ℕ}
    (hj : j < n + 1) :
    -alternatingExp t n j + (if j ∈ oddGates n then t else 0) - (if j + 1 ∈ oddGates n then p * t else 0)
      - (if 1 ≤ j ∧ j - 1 ∈ oddGates n then p' * t else 0) =
      (if j = n then -(p' * t) else 0) + (if j = 0 then -(p * t) else 0) := by
  have hp't : p' * t = t - p * t := by
    rw [show p' = 1 - p by linarith only [hp]]
    ring
  simp only [alternatingExp, mem_oddGates, hp't]
  split_ifs <;> first | ring1 | (exfalso; omega)

/-- The exponents of `W` after all gates with even index have been used, for odd `n`. -/
theorem alternatingExp_evenGates_of_odd {t p p' : ℝ} (hp : p + p' = 1) {n : ℕ} (hn : 2 ≤ n) (hpar : n % 2 = 1) {j : ℕ}
    (hj : j < n + 1) :
    alternatingExp t n j + (if j ∈ evenGates n then t else 0) - (if j + 1 ∈ evenGates n then p * t else 0)
      - (if 1 ≤ j ∧ j - 1 ∈ evenGates n then p' * t else 0) =
      (if j = n then -(p' * t) else 0) + (if j = 1 then p' * t else 0) := by
  have hp't : p' * t = t - p * t := by
    rw [show p' = 1 - p by linarith only [hp]]
    ring
  simp only [alternatingExp, mem_evenGates, hp't]
  split_ifs <;> first | ring1 | (exfalso; omega)

/-- The exponents of `W⁻¹` after all gates with odd index have been used, for odd `n`. -/
theorem alternatingExp_oddGates_of_odd {t p p' : ℝ} (hp : p + p' = 1) {n : ℕ} (hn : 2 ≤ n) (hpar : n % 2 = 1) {j : ℕ}
    (hj : j < n + 1) :
    -alternatingExp t n j + (if j ∈ oddGates n then t else 0) - (if j + 1 ∈ oddGates n then p * t else 0)
      - (if 1 ≤ j ∧ j - 1 ∈ oddGates n then p' * t else 0) =
      (if j = n - 1 then p * t else 0) + (if j = 0 then -(p * t) else 0) := by
  have hp't : p' * t = t - p * t := by
    rw [show p' = 1 - p by linarith only [hp]]
    ring
  simp only [alternatingExp, mem_oddGates, hp't]
  split_ifs <;> first | ring1 | (exfalso; omega)

/-! ## The chain -/

/-- The assumptions on a chain of `n` sites. The operators `V i ≥ 0`, `0 ≤ i ≤ n`, commute, and `V 0 = 0`. The `E i`,
`1 ≤ i < n`, are orthogonal projections; `E i` commutes with every `V j`, `j ≠ i`, and with every `E j` such that `i`
and `j` have the same parity. At the ends, `V 1` vanishes on the range of `E 1`, and `V (n - 1) ≤ b V n`. The last
assumption is the inequality for one gate:
`E i (L + V i)^(-t) E i ≤ κ^(-t) E i (L + V (i - 1))^(-p t) (L + V (i + 1))^(-p' t) E i`, with `p + p' = 1`. -/
structure WeightedChain (V E : ℕ → H →L[ℂ] H) (n : ℕ) (L κ b t p p' : ℝ) : Prop where
  two_le : 2 ≤ n
  L_pos : 0 < L
  κ_pos : 0 < κ
  one_le_b : 1 ≤ b
  t_nonneg : 0 ≤ t
  p_nonneg : 0 ≤ p
  p_add : p + p' = 1
  nonneg : ∀ i ≤ n, 0 ≤ V i
  comm : ∀ i ≤ n, ∀ j ≤ n, Commute (V i) (V j)
  zero : V 0 = 0
  proj : ∀ i, 1 ≤ i → i < n → IsStarProjection (E i)
  comm_gate : ∀ i, 1 ≤ i → i < n → ∀ j ≤ n, j ≠ i → Commute (E i) (V j)
  comm_parity : ∀ i, 1 ≤ i → i < n → ∀ j, 1 ≤ j → j < n → i % 2 = j % 2 → Commute (E i) (E j)
  first : V 1 * E 1 = 0
  last : V (n - 1) ≤ b • V n
  one_gate : ∀ i, 1 ≤ i → i < n → E i * shiftRpow L (V i) (-t) * E i ≤
    κ ^ (-t) • (E i * shiftRpow L (V (i - 1)) (-(p * t)) * shiftRpow L (V (i + 1)) (-(p' * t)) * E i)

namespace WeightedChain

variable {E : ℕ → H →L[ℂ] H} {n : ℕ} {κ b t p p' : ℝ}

/-- The operators `V j`, `j < n + 1`, are nonnegative. -/
theorem nonneg' (h : WeightedChain V E n L κ b t p p') : ∀ j < n + 1, 0 ≤ V j := fun j hj =>
  h.nonneg j (Nat.lt_succ_iff.1 hj)

/-- The operators `V j`, `j < n + 1`, commute. -/
theorem comm' (h : WeightedChain V E n L κ b t p p') : ∀ i < n + 1, ∀ j < n + 1, Commute (V i) (V j) :=
  fun i hi j hj => h.comm i (Nat.lt_succ_iff.1 hi) j (Nat.lt_succ_iff.1 hj)

/-- **One gate with other weights present.** Let `E i y = y` and `c i = -t`. In the form `⟪y, ∏ (L + V j)^(c j) y⟫` the
exponent `c i` may be replaced by `0`, if `-p t` is added to `c (i - 1)` and `-p' t` to `c (i + 1)`, at the cost of a
factor `κ^(-t)`. -/
theorem form_gate_le (h : WeightedChain V E n L κ b t p p') {i : ℕ} (hi : 1 ≤ i) (hin : i < n) {y : H}
    (hy : E i y = y) {c : ℕ → ℝ} (hc : c i = -t) :
    weightForm L V (n + 1) c y ≤ κ ^ (-t) * weightForm L V (n + 1) (fun j => c j + (if j = i then t else 0)
      - (if j + 1 = i then p * t else 0) - (if j = i + 1 then p' * t else 0)) y := by
  have hV := h.nonneg'
  have hVc := h.comm'
  set d : ℕ → ℝ := fun j => if j = i then 0 else c j / 2 with hd
  set u : H := weightProd L V (n + 1) d y with hu
  have hEu : E i u = u := by
    have h1 : Commute (E i) (weightProd L V (n + 1) d) := commute_weightProd fun j hj => by
      by_cases hji : j = i
      · have h2 : d j = 0 := ite_eq_left hji
        rw [h2, shiftRpow_zero (hV j hj)]
        exact Commute.one_right _
      · exact commute_shiftRpow (h.comm_gate i hi hin j (Nat.lt_succ_iff.1 hj) hji) _
    calc E i u = weightProd L V (n + 1) d (E i y) := DFunLike.congr_fun h1.eq y
      _ = u := by rw [hy]
  -- both forms, written with `u`
  have e1 : weightForm L V (n + 1) c y = (⟪u, shiftRpow L (V i) (-t) u⟫_ℂ).re := by
    rw [weightForm_eq_conj h.L_pos hV hVc (c := fun j => if j = i then -t else 0) (d := d) (fun j _ => ?_), weightForm,
      weightProd_eq_single hV (by omega : i < n + 1) fun j _ hj => ite_eq_right hj, ite_eq_left rfl]
    by_cases hji : j = i
    · simp [hd, hji, hc]
    · simp only [hd, hji, ite_false]
      ring
  have e2 : weightForm L V (n + 1) (fun j => c j + (if j = i then t else 0)
      - (if j + 1 = i then p * t else 0) - (if j = i + 1 then p' * t else 0)) y =
      (⟪u, (shiftRpow L (V (i - 1)) (-(p * t)) * shiftRpow L (V (i + 1)) (-(p' * t))) u⟫_ℂ).re := by
    rw [weightForm_eq_conj h.L_pos hV hVc
      (c := fun j => (if j = i - 1 then -(p * t) else 0) + (if j = i + 1 then -(p' * t) else 0)) (d := d)
      (fun j _ => ?_), weightForm,
      weightProd_pair h.L_pos hV hVc (by omega : i - 1 < n + 1) (by omega : i + 1 < n + 1)]
    have h3 : (j + 1 = i) ↔ (j = i - 1) := by omega
    simp only [hd, h3]
    by_cases hji : j = i
    · have h4 : ¬ i = i - 1 := by omega
      have h5 : ¬ i = i + 1 := by omega
      simp [hji, hc, h4]
    · simp only [hji, ite_false]
      split_ifs <;> ring
  -- the inequality for one gate, on the vector `u`
  have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.1 (sub_nonneg.2 (h.one_gate i hi hin))).re_inner_nonneg_right u
  have hEsym : ∀ T : H →L[ℂ] H, ⟪u, E i (T (E i u))⟫_ℂ = ⟪u, T u⟫_ℂ := fun T => by
    have h2 : ⟪E i u, T (E i u)⟫_ℂ = ⟪u, E i (T (E i u))⟫_ℂ := (h.proj i hi hin).isSelfAdjoint.isSymmetric _ _
    rw [← h2, hEu]
  have h2 : (κ ^ (-t) • (E i * shiftRpow L (V (i - 1)) (-(p * t)) * shiftRpow L (V (i + 1)) (-(p' * t)) * E i)
      - E i * shiftRpow L (V i) (-t) * E i) u =
      ((κ ^ (-t) : ℝ) : ℂ) • E i ((shiftRpow L (V (i - 1)) (-(p * t)) * shiftRpow L (V (i + 1)) (-(p' * t))) (E i u))
        - E i (shiftRpow L (V i) (-t) (E i u)) := rfl
  rw [h2, inner_sub_right, inner_smul_right, hEsym, hEsym] at h1
  have h3 : 0 ≤ κ ^ (-t) *
      (⟪u, (shiftRpow L (V (i - 1)) (-(p * t)) * shiftRpow L (V (i + 1)) (-(p' * t))) u⟫_ℂ).re
        - (⟪u, shiftRpow L (V i) (-t) u⟫_ℂ).re := by
    rw [← Complex.re_ofReal_mul, ← Complex.sub_re]
    exact h1
  rw [e1, e2]
  exact sub_nonneg.1 h3

/-- **All gates of one layer.** Let `S` be a set of gates whose indices have the same parity, and let `y` be invariant
under them. If `c i = -t` for all `i ∈ S`, then the step `form_gate_le` can be made for all `i ∈ S`, at the cost of
`κ^(-t)` for each gate. -/
theorem form_layer_le (h : WeightedChain V E n L κ b t p p') {r : ℕ} {S : Finset ℕ}
    (hS : ∀ i ∈ S, 1 ≤ i ∧ i < n ∧ i % 2 = r) {y : H} (hy : ∀ i ∈ S, E i y = y) {c : ℕ → ℝ}
    (hc : ∀ i ∈ S, c i = -t) :
    weightForm L V (n + 1) c y ≤ (κ ^ (-t)) ^ S.card * weightForm L V (n + 1) (fun j => c j + (if j ∈ S then t else 0)
      - (if j + 1 ∈ S then p * t else 0) - (if 1 ≤ j ∧ j - 1 ∈ S then p' * t else 0)) y := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | insert a S ha ih =>
    obtain ⟨ha1, han, har⟩ := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ i ∈ S, 1 ≤ i ∧ i < n ∧ i % 2 = r := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have h1 := h.form_gate_le ha1 han (hy a (Finset.mem_insert_self a S)) (hc a (Finset.mem_insert_self a S))
    have h2 := ih hS' (fun i hi => hy i (Finset.mem_insert_of_mem hi)) (c := fun j => c j + (if j = a then t else 0)
      - (if j + 1 = a then p * t else 0) - (if j = a + 1 then p' * t else 0)) fun i hi => by
        have h3 : i ≠ a := fun hia => ha (hia ▸ hi)
        have h4 := (hS' i hi).2.2
        have h5 : ¬ i + 1 = a := by omega
        have h6 : ¬ i = a + 1 := by omega
        simp only [h3, h5, h6, ite_false, hc i (Finset.mem_insert_of_mem hi)]
        ring
    have hκ : 0 ≤ κ ^ (-t) := Real.rpow_nonneg h.κ_pos.le _
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hκ).trans_eq ?_)
    rw [Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]
    congr 2
    refine weightForm_congr (fun j _ => ?_) y
    have key : ∀ (x : ℕ) (s : ℝ), (if x ∈ insert a S then s else 0) =
        (if x = a then s else 0) + (if x ∈ S then s else 0) :=
      fun x s => by
        by_cases hxa : x = a
        · simp [hxa, ha]
        · simp [hxa]
    have key' : (if 1 ≤ j ∧ j - 1 ∈ insert a S then p' * t else 0) =
        (if j = a + 1 then p' * t else 0) + (if 1 ≤ j ∧ j - 1 ∈ S then p' * t else 0) := by
      by_cases hj : 1 ≤ j
      · have h7 : (j = a + 1) ↔ (j - 1 = a) := by omega
        simp only [hj, true_and, h7]
        exact key _ _
      · have h7 : ¬ j = a + 1 := by omega
        simp [hj, h7]
    simp only [key, key']
    ring

/-- The two forms of the Cauchy–Schwarz step. Here `y` is invariant under the gates with even index and `z` under those
with odd index, and both are eigenvectors of `V n` with eigenvalue `v`. -/
theorem weightForm_mul_weightForm_le [FiniteDimensional ℂ H] (h : WeightedChain V E n L κ b t p p') {v : ℝ}
    (hv : 0 ≤ v) {y z : H} (hEy : ∀ i ∈ evenGates n, E i y = y) (hEz : ∀ i ∈ oddGates n, E i z = z)
    (hVy : V n y = (v : ℂ) • y) (hVz : V n z = (v : ℂ) • z) (h1y : V 1 y = 0) :
    weightForm L V (n + 1) (alternatingExp t n) y * weightForm L V (n + 1) (fun j => -alternatingExp t n j) z ≤
      ((κ ^ (-t)) ^ (evenGates n).card * L ^ (p' * t)) * ((κ ^ (-t)) ^ (oddGates n).card * L ^ (-(p * t))) *
      ((b * (L + v)) ^ (p * t) * (L + v) ^ (-(p' * t))) * (‖y‖ ^ 2 * ‖z‖ ^ 2) := by
  have hn := h.two_le
  have hL := h.L_pos
  have hV := h.nonneg'
  have hVc := h.comm'
  have h0z : V 0 z = 0 := by
    rw [h.zero]
    rfl
  have hYl := h.form_layer_le (S := evenGates n) (fun i hi => mem_evenGates.1 hi) hEy (c := alternatingExp t n)
    fun i hi => by
      obtain ⟨h1, h2, h3⟩ := mem_evenGates.1 hi
      simp [alternatingExp, h1, h2, h3]
  have hZl := h.form_layer_le (S := oddGates n) (fun i hi => mem_oddGates.1 hi) hEz
    (c := fun j => -alternatingExp t n j) fun i hi => by
      obtain ⟨h1, h2, h3⟩ := mem_oddGates.1 hi
      simp [alternatingExp, h1, h2, h3]
  have hκ : 0 < κ ^ (-t) := Real.rpow_pos_of_pos h.κ_pos _
  have hW : 0 < L + v := add_pos_of_pos_of_nonneg hL hv
  have hbW : 0 ≤ b * (L + v) := mul_nonneg (zero_le_one.trans h.one_le_b) hW.le
  have hpt : 0 ≤ p * t := mul_nonneg h.p_nonneg h.t_nonneg
  have hprev : ∀ w : H, V n w = (v : ℂ) • w →
      (⟪w, shiftRpow L (V (n - 1)) (p * t) w⟫_ℂ).re ≤ (b * (L + v)) ^ (p * t) * ‖w‖ ^ 2 := fun w hw =>
    re_inner_shiftRpow_le hL (h.nonneg _ (Nat.sub_le n 1)) h.one_le_b h.last (h.comm _ (Nat.sub_le n 1) n le_rfl)
      hpt hw
  have hlast : ∀ w : H, V n w = (v : ℂ) • w →
      (⟪w, shiftRpow L (V n) (-(p' * t)) w⟫_ℂ).re = (L + v) ^ (-(p' * t)) * ‖w‖ ^ 2 := fun w hw => by
    rw [shiftRpow_apply_of_eigenvector hL (h.nonneg n le_rfl) hw, inner_smul_right, Complex.re_ofReal_mul]
    exact congrArg _ (inner_self_eq_norm_sq (𝕜 := ℂ) w)
  have hz0 : 0 ≤ weightForm L V (n + 1) (fun j => -alternatingExp t n j) z := by
    rw [weightForm_eq_norm_sq hL hV hVc (d := fun j => -alternatingExp t n j / 2) (fun j _ => by ring)]
    exact sq_nonneg _
  have hKe : 0 ≤ (κ ^ (-t)) ^ (evenGates n).card := (pow_pos hκ _).le
  have hKo : 0 ≤ (κ ^ (-t)) ^ (oddGates n).card := (pow_pos hκ _).le
  have hLe : 0 ≤ L ^ (p' * t) := Real.rpow_nonneg hL.le _
  have hLo : 0 ≤ L ^ (-(p * t)) := Real.rpow_nonneg hL.le _
  have hB1 : 0 ≤ (b * (L + v)) ^ (p * t) := Real.rpow_nonneg hbW _
  have hB2 : 0 ≤ (L + v) ^ (-(p' * t)) := Real.rpow_nonneg hW.le _
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · -- `n` even
    rw [weightForm_congr fun j hj => alternatingExp_evenGates_of_even h.p_add hn hpar hj,
      weightForm_pair_of_apply_eq_zero hL hV hVc (by omega : 1 < n + 1) (by omega : n - 1 < n + 1) _ _ h1y] at hYl
    rw [weightForm_congr fun j hj => alternatingExp_oddGates_of_even h.p_add hn hpar hj,
      weightForm_pair_of_apply_eq_zero hL hV hVc (by omega : 0 < n + 1) (by omega : n < n + 1) _ _ h0z,
      hlast z hVz] at hZl
    have hYl' := hYl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hprev y hVy) hLe) hKe)
    exact (mul_le_mul hYl' hZl hz0 (mul_nonneg hKe (mul_nonneg hLe (mul_nonneg hB1 (sq_nonneg _))))).trans_eq (by ring)
  · -- `n` odd
    rw [weightForm_congr fun j hj => alternatingExp_evenGates_of_odd h.p_add hn hpar hj,
      weightForm_pair_of_apply_eq_zero hL hV hVc (by omega : 1 < n + 1) (by omega : n < n + 1) _ _ h1y,
      hlast y hVy] at hYl
    rw [weightForm_congr fun j hj => alternatingExp_oddGates_of_odd h.p_add hn hpar hj,
      weightForm_pair_of_apply_eq_zero hL hV hVc (by omega : 0 < n + 1) (by omega : n - 1 < n + 1) _ _ h0z] at hZl
    have hZl' := hZl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hprev z hVz) hLo) hKo)
    exact (mul_le_mul hYl hZl' hz0 (mul_nonneg hKe (mul_nonneg hLe (mul_nonneg hB2 (sq_nonneg _))))).trans_eq (by ring)

/-- The constant in `norm_sq_layers_le`. -/
theorem constant_eq (h : WeightedChain V E n L κ b t p p') {v : ℝ} (hv : 0 ≤ v) :
    ((κ ^ (-t)) ^ (evenGates n).card * L ^ (p' * t)) * ((κ ^ (-t)) ^ (oddGates n).card * L ^ (-(p * t))) *
      ((b * (L + v)) ^ (p * t) * (L + v) ^ (-(p' * t))) =
      b ^ (p * t) * κ ^ (-(t * ((n : ℝ) - 1))) * (L / (L + v)) ^ ((p' - p) * t) := by
  have hn := h.two_le
  have hL := h.L_pos
  have hW : 0 < L + v := add_pos_of_pos_of_nonneg hL hv
  have h1 : (κ ^ (-t)) ^ (evenGates n).card * (κ ^ (-t)) ^ (oddGates n).card = κ ^ (-(t * ((n : ℝ) - 1))) := by
    rw [← pow_add, card_evenGates_add_card_oddGates, ← Real.rpow_natCast, ← Real.rpow_mul h.κ_pos.le,
      Nat.cast_sub (by omega), Nat.cast_one]
    congr 1
    ring
  have h2 : L ^ (p' * t) * L ^ (-(p * t)) = L ^ ((p' - p) * t) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have h3 : (L + v) ^ (p * t) * (L + v) ^ (-(p' * t)) = ((L + v) ^ ((p' - p) * t))⁻¹ := by
    rw [← Real.rpow_add hW, ← Real.rpow_neg hW.le]
    congr 1
    ring
  rw [Real.mul_rpow (zero_le_one.trans h.one_le_b) hW.le, Real.div_rpow hL.le hW.le, div_eq_mul_inv, ← h1, ← h2, ← h3]
  ring

/-- **Two layers of gates.** Let `O` be the product of the gates `E i` with `i` odd and `F` the product of the gates
`E i` with `i` even, `1 ≤ i < n`. The lists `lo` and `le` contain these indices, in any order. If `V n x = v x` with
`v ≥ 0`, then `‖F O x‖² ≤ b^(p t) κ^(-t (n - 1)) (L / (L + v))^((p' - p) t) ‖x‖²`. The number of sites `n ≥ 2` may be
even or odd. -/
theorem norm_sq_layers_le [FiniteDimensional ℂ H] (h : WeightedChain V E n L κ b t p p') {lo le : List ℕ}
    (hlo : ∀ i, i ∈ lo ↔ 1 ≤ i ∧ i < n ∧ i % 2 = 1) (hle : ∀ i, i ∈ le ↔ 1 ≤ i ∧ i < n ∧ i % 2 = 0) {v : ℝ}
    (hv : 0 ≤ v) {x : H} (hx : V n x = (v : ℂ) • x) :
    ‖(le.map E).prod ((lo.map E).prod x)‖ ^ 2 ≤
      b ^ (p * t) * κ ^ (-(t * ((n : ℝ) - 1))) * (L / (L + v)) ^ ((p' - p) * t) * ‖x‖ ^ 2 := by
  have hn := h.two_le
  have hL := h.L_pos
  have hV := h.nonneg'
  have hVc := h.comm'
  have hpo : ∀ i ∈ lo, IsStarProjection (E i) := fun i hi => h.proj i ((hlo i).1 hi).1 ((hlo i).1 hi).2.1
  have hpe : ∀ i ∈ le, IsStarProjection (E i) := fun i hi => h.proj i ((hle i).1 hi).1 ((hle i).1 hi).2.1
  have hco : ∀ i ∈ lo, ∀ j ∈ lo, Commute (E i) (E j) := fun i hi j hj => by
    obtain ⟨h1, h2, h3⟩ := (hlo i).1 hi
    obtain ⟨h4, h5, h6⟩ := (hlo j).1 hj
    exact h.comm_parity i h1 h2 j h4 h5 (h3.trans h6.symm)
  have hce : ∀ i ∈ le, ∀ j ∈ le, Commute (E i) (E j) := fun i hi j hj => by
    obtain ⟨h1, h2, h3⟩ := (hle i).1 hi
    obtain ⟨h4, h5, h6⟩ := (hle j).1 hj
    exact h.comm_parity i h1 h2 j h4 h5 (h3.trans h6.symm)
  have hO := isStarProjection_list_prod hpo hco
  have hF := isStarProjection_list_prod hpe hce
  set z : H := (lo.map E).prod x with hz
  set y : H := (le.map E).prod z with hy
  -- invariance of `z` and `y`
  have hEz : ∀ i ∈ lo, E i z = z := fun i hi =>
    DFunLike.congr_fun (mul_list_prod_of_mem (fun k hk => (hpo k hk).isIdempotentElem) hco hi) x
  have hEy : ∀ i ∈ le, E i y = y := fun i hi =>
    DFunLike.congr_fun (mul_list_prod_of_mem (fun k hk => (hpe k hk).isIdempotentElem) hce hi) z
  have hVz : V n z = (v : ℂ) • z := by
    have h1 : Commute (V n) (lo.map E).prod := commute_list_map_prod fun i hi =>
      (h.comm_gate i ((hlo i).1 hi).1 ((hlo i).1 hi).2.1 n le_rfl ((hlo i).1 hi).2.1.ne').symm
    calc V n z = (lo.map E).prod (V n x) := DFunLike.congr_fun h1.eq x
      _ = (v : ℂ) • z := by rw [hx, map_smul]
  have hVy : V n y = (v : ℂ) • y := by
    have h1 : Commute (V n) (le.map E).prod := commute_list_map_prod fun i hi =>
      (h.comm_gate i ((hle i).1 hi).1 ((hle i).1 hi).2.1 n le_rfl ((hle i).1 hi).2.1.ne').symm
    calc V n y = (le.map E).prod (V n z) := DFunLike.congr_fun h1.eq z
      _ = (v : ℂ) • y := by rw [hVz, map_smul]
  have h1z : V 1 z = 0 := by
    have h1 : (V 1 * E 1) z = 0 := by
      rw [h.first]
      rfl
    have h2 : (V 1 * E 1) z = V 1 (E 1 z) := rfl
    rwa [h2, hEz 1 ((hlo 1).2 ⟨le_rfl, by omega, rfl⟩)] at h1
  have h1y : V 1 y = 0 := by
    have h1 : Commute (V 1) (le.map E).prod := commute_list_map_prod fun i hi =>
      (h.comm_gate i ((hle i).1 hi).1 ((hle i).1 hi).2.1 1 (by omega) fun h2 => by
        have := ((hle i).1 hi).2.2
        omega).symm
    calc V 1 y = (le.map E).prod (V 1 z) := DFunLike.congr_fun h1.eq z
      _ = 0 := by rw [h1z, map_zero]
  -- conclusion
  have hW : 0 < L + v := add_pos_of_pos_of_nonneg hL hv
  set M : ℝ := b ^ (p * t) * κ ^ (-(t * ((n : ℝ) - 1))) * (L / (L + v)) ^ ((p' - p) * t) with hMdef
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans h.one_le_b) _)
    (Real.rpow_nonneg h.κ_pos.le _)) (Real.rpow_nonneg (div_nonneg hL.le hW.le) _)
  have hzx : ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_of_isStarProjection hO x) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hzx hM0)
  rcases (sq_nonneg ‖y‖).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hM0 (sq_nonneg _)
  · refine le_of_mul_le_mul_left ?_ h0
    calc ‖y‖ ^ 2 * ‖y‖ ^ 2 = (‖y‖ ^ 2) ^ 2 := (sq _).symm
      _ ≤ M * (‖y‖ ^ 2 * ‖z‖ ^ 2) := by
        rw [hMdef, ← h.constant_eq hv]
        exact (norm_sq_sq_le_weightForm_mul hL hV hVc hF (alternatingExp t n) z).trans
          (h.weightForm_mul_weightForm_le hv (fun i hi => hEy i ((hle i).2 (mem_evenGates.1 hi)))
            (fun i hi => hEz i ((hlo i).2 (mem_oddGates.1 hi))) hVy hVz h1y)
      _ = ‖y‖ ^ 2 * (M * ‖z‖ ^ 2) := by ring

/-- **Two layers of gates, in terms of the dimension.** Let `L ≥ 1`, `κ ≤ 1` and `p ≤ p'`, and let `q ≥ 2` be the
dimension of one site. With `C = b^(p t) L^((p' - p) t)` and `a = t log_q (1 / κ)`,
`‖F O x‖² ≤ C (q^n)^a (1 + v)^(-(p' - p) t) ‖x‖²`. The constant does not depend on `n` or `v`. -/
theorem norm_sq_layers_le_rpow_dim [FiniteDimensional ℂ H] (h : WeightedChain V E n L κ b t p p') (hL : 1 ≤ L)
    (hκ : κ ≤ 1) (hpp : p ≤ p') {q : ℕ} (hq : 2 ≤ q) {lo le : List ℕ}
    (hlo : ∀ i, i ∈ lo ↔ 1 ≤ i ∧ i < n ∧ i % 2 = 1) (hle : ∀ i, i ∈ le ↔ 1 ≤ i ∧ i < n ∧ i % 2 = 0) {v : ℝ}
    (hv : 0 ≤ v) {x : H} (hx : V n x = (v : ℂ) • x) :
    ‖(le.map E).prod ((lo.map E).prod x)‖ ^ 2 ≤ b ^ (p * t) * L ^ ((p' - p) * t) *
      ((q : ℝ) ^ n) ^ (t * Real.logb q κ⁻¹) * (1 + v) ^ (-((p' - p) * t)) * ‖x‖ ^ 2 := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq1
  have hs : 0 ≤ (p' - p) * t := mul_nonneg (sub_nonneg.2 hpp) h.t_nonneg
  have h1v : 0 < 1 + v := add_pos_of_pos_of_nonneg zero_lt_one hv
  have e1 : ((q : ℝ) ^ n) ^ (t * Real.logb q κ⁻¹) = κ ^ (-(t * (n : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le,
      show (n : ℝ) * (t * Real.logb q κ⁻¹) = Real.logb q κ⁻¹ * (t * n) by ring, Real.rpow_mul hq0.le,
      Real.rpow_logb hq0 hq1.ne' (inv_pos.2 h.κ_pos), Real.inv_rpow h.κ_pos.le, Real.rpow_neg h.κ_pos.le]
  have e2 : κ ^ (-(t * ((n : ℝ) - 1))) ≤ κ ^ (-(t * (n : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_ge h.κ_pos hκ (by nlinarith only [h.t_nonneg])
  have e3 : (L / (L + v)) ^ ((p' - p) * t) ≤ L ^ ((p' - p) * t) * (1 + v) ^ (-((p' - p) * t)) := by
    rw [Real.rpow_neg h1v.le, ← div_eq_mul_inv, ← Real.div_rpow h.L_pos.le h1v.le]
    have h2 : L / (L + v) ≤ L / (1 + v) := div_le_div_of_nonneg_left h.L_pos.le h1v (by linarith only [hL])
    exact Real.rpow_le_rpow (div_nonneg h.L_pos.le (add_nonneg h.L_pos.le hv)) h2 hs
  have hb : 0 ≤ b ^ (p * t) := Real.rpow_nonneg (zero_le_one.trans h.one_le_b) _
  refine (h.norm_sq_layers_le hlo hle hv hx).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [e1]
  calc b ^ (p * t) * κ ^ (-(t * ((n : ℝ) - 1))) * (L / (L + v)) ^ ((p' - p) * t)
      ≤ b ^ (p * t) * κ ^ (-(t * (n : ℝ))) * (L ^ ((p' - p) * t) * (1 + v) ^ (-((p' - p) * t))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e2 hb) e3
          (Real.rpow_nonneg (div_nonneg h.L_pos.le (add_nonneg h.L_pos.le hv)) _)
          (mul_nonneg hb (Real.rpow_nonneg h.κ_pos.le _))
    _ = _ := by ring

end WeightedChain

end Rqc

end

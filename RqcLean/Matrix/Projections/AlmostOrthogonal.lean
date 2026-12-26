import RqcLean.Matrix.Projections.EvenOddChain

/-!
# Projections with almost orthogonal ranges

Let `Ω s`, `s ∈ κ`, be finitely many symmetric projections on a finite-dimensional complex inner product space such
that `‖Ω s Ω t‖ ≤ δ` for `s ≠ t`. Let `L` be the orthogonal projection onto the sum of their ranges. If
`(|κ| − 1) δ ≤ e`, then the sum `∑ₛ Ω s` differs from `L` by at most `e` in norm. No condition `e < 1` is needed.

The second part treats three families `a s`, `b s`, `c s` of projections, where projections of different families
commute and `‖a s a t‖ ≤ 1 / N_a` for `s ≠ t`, and in the same way for `b` and `c`. In the application `a s`, `b s` and
`c s` belong to three neighbouring intervals of a chain, `N_a`, `N_b`, `N_c` are the dimensions of the intervals, and the
projections onto the sums of the ranges of `a s b s`, `b s c s` and `a s b s c s` belong to the unions of the intervals.

## Main results

* `rangeSupProj Ω`: the orthogonal projection onto the sum of the ranges of the `Ω s`;
  `symProj_eq_zero_iff_of_range`: its kernel is the set of common zeros of the `Ω s`. The theorems below hold for every
  symmetric projection `L` with this kernel;
* `sum_proj_sq_bounds`: `(1 − e) S ≤ S² ≤ (1 + e) S` for `S = ∑ₛ Ω s`, as quadratic forms;
* `sum_norm_sq_le_add`: `S ≤ L + e`, as quadratic forms;
* **`norm_sum_proj_sub_le`**: `‖S − L‖ ≤ e`;
* **`norm_threeBlock_sub_le`**: if `N_b ≥ K`, `N_a N_b ≥ K |κ|` and `N_b N_c ≥ K |κ|`, then
  `‖L_{ab} L_{bc} − L_{abc}‖ ≤ 5 / K + 3 / K²`; `norm_threeBlock_sub_le_quarter`: this is at most `1 / 4` for `K ≥ 32`;
* **`fixed_iff_of_norm_comp_sub_le`**, `range_inf_range_eq_of_norm_comp_sub_le`: if `P R = R`, `Q R = R` and
  `‖P Q − R‖ ≤ η < 1`, then the vectors fixed by `P` and `Q` are those fixed by `R`;
* the same statements for Hilbert–Schmidt projections on matrices: `hsRangeSupProj`, `hsRe_sum_proj_le`,
  `hsRe_sum_proj_sub_le`, `hsRe_threeBlock_sub_le`, `exists_hsProj_threeBlock` (in the form of the hypothesis on
  neighbours in `hsRe_even_odd_sub_le`), `hs_fixed_iff_of_comp_sub_le` and `hs_fixed_of_chain`.
-/

noncomputable section

namespace Rqc

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {κ : Type*}

/-! ### The projection onto the sum of the ranges -/

section RangeSup

/-- A symmetric projection does not increase norms. -/
theorem symProj_norm_apply_le {P : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (x : V) : ‖P x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  have h := symProj_norm_sq_sub hP x
  linarith only [h, sq_nonneg ‖x - P x‖]

/-- The product of two commuting symmetric projections is a symmetric projection. -/
theorem symProj_comp_of_comm {P Q : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (hQ : Q.IsSymmetricProjection)
    (h : ∀ x, P (Q x) = Q (P x)) : (P ∘ₗ Q).IsSymmetricProjection := by
  refine ⟨LinearMap.ext fun x => ?_, fun x y => ?_⟩
  · change P (Q (P (Q x))) = P (Q x)
    rw [← h (Q x), symProj_idem hQ, symProj_idem hP]
  · change inner ℂ (P (Q x)) y = inner ℂ x (P (Q y))
    rw [hP.isSymmetric, hQ.isSymmetric, h]

/-- The kernel of the orthogonal projection onto the sum of the ranges of symmetric projections `Ω s` consists of the
common zeros of the `Ω s`. -/
theorem symProj_eq_zero_iff_of_range {Ω : κ → V →ₗ[ℂ] V} (hΩ : ∀ s, (Ω s).IsSymmetricProjection) {L : V →ₗ[ℂ] V}
    (hL : L.IsSymmetricProjection) (hran : ∀ x, L x = x ↔ x ∈ ⨆ s, LinearMap.range (Ω s)) (x : V) :
    L x = 0 ↔ ∀ s, Ω s x = 0 := by
  constructor
  · intro h s
    have h1 : L (Ω s x) = Ω s x := (hran _).2 (Submodule.mem_iSup_of_mem s ⟨x, rfl⟩)
    have h2 := symProj_inner_eq_zero hL h1 h
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← (hΩ s).isSymmetric, symProj_idem (hΩ s), h2]
  · intro h
    have hle : ⨆ s, LinearMap.range (Ω s) ≤ (Submodule.span ℂ {x})ᗮ := by
      refine iSup_le fun s => ?_
      rintro _ ⟨y, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← (hΩ s).isSymmetric, h, inner_zero_left]
    have h1 := hle ((hran _).1 (symProj_idem hL x))
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h1
    rw [← inner_self_eq_zero (𝕜 := ℂ), hL.isSymmetric, symProj_idem hL, h1]

/-- The orthogonal projection onto the sum of the ranges of a family of linear maps. -/
def rangeSupProj [FiniteDimensional ℂ V] (Ω : κ → V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  ((⨆ s, LinearMap.range (Ω s)).starProjection : V →L[ℂ] V)

theorem isSymmetricProjection_rangeSupProj [FiniteDimensional ℂ V] (Ω : κ → V →ₗ[ℂ] V) :
    (rangeSupProj Ω).IsSymmetricProjection :=
  Submodule.isSymmetricProjection_starProjection _

theorem rangeSupProj_eq_self_iff [FiniteDimensional ℂ V] (Ω : κ → V →ₗ[ℂ] V) (x : V) :
    rangeSupProj Ω x = x ↔ x ∈ ⨆ s, LinearMap.range (Ω s) :=
  Submodule.starProjection_eq_self_iff

theorem rangeSupProj_eq_zero_iff [FiniteDimensional ℂ V] {Ω : κ → V →ₗ[ℂ] V}
    (hΩ : ∀ s, (Ω s).IsSymmetricProjection) (x : V) : rangeSupProj Ω x = 0 ↔ ∀ s, Ω s x = 0 :=
  symProj_eq_zero_iff_of_range hΩ (isSymmetricProjection_rangeSupProj Ω) (rangeSupProj_eq_self_iff Ω) x

variable {Ω : κ → V →ₗ[ℂ] V} {L : V →ₗ[ℂ] V}

/-- `Ω s L = Ω s`, if the kernel of the projection `L` consists of the common zeros of the `Ω s`. -/
theorem apply_symProj_of_ker (hL : L.IsSymmetricProjection) (hker : ∀ x, L x = 0 ↔ ∀ s, Ω s x = 0) (s : κ) (x : V) :
    Ω s (L x) = Ω s x := by
  have h : Ω s (x - L x) = 0 := (hker _).1 (by rw [map_sub, symProj_idem hL, sub_self]) s
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-- `L Ω s = Ω s`, if the kernel of the projection `L` consists of the common zeros of the `Ω s`. -/
theorem symProj_apply_of_ker (hΩ : ∀ s, (Ω s).IsSymmetricProjection) (hL : L.IsSymmetricProjection)
    (hker : ∀ x, L x = 0 ↔ ∀ s, Ω s x = 0) (s : κ) (x : V) : L (Ω s x) = Ω s x := by
  refine ext_inner_right ℂ fun y => ?_
  rw [hL.isSymmetric, (hΩ s).isSymmetric, apply_symProj_of_ker hL hker, (hΩ s).isSymmetric]

/-- If `ker P ⊆ ker R` for two symmetric projections, then `P R = R`. -/
theorem symProj_comp_eq_of_ker_le {P R : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (hR : R.IsSymmetricProjection)
    (h : ∀ x, P x = 0 → R x = 0) (x : V) : P (R x) = R x := by
  refine ext_inner_right ℂ fun y => ?_
  have h1 : R (y - P y) = 0 := h _ (by rw [map_sub, symProj_idem hP, sub_self])
  rw [map_sub, sub_eq_zero] at h1
  rw [hP.isSymmetric, hR.isSymmetric, ← h1, hR.isSymmetric]

/-- A symmetric operator that commutes with all `Ω s` commutes with the projection `L` onto the sum of their ranges. -/
theorem symProj_comm_of_ker {M : V →ₗ[ℂ] V} (hM : M.IsSymmetric) (hL : L.IsSymmetricProjection)
    (hker : ∀ x, L x = 0 ↔ ∀ s, Ω s x = 0) (hcomm : ∀ s x, Ω s (M x) = M (Ω s x)) (x : V) : L (M x) = M (L x) := by
  have h : ∀ y, L (M (L y)) = L (M y) := fun y => by
    have h1 : L (M (y - L y)) = 0 := (hker _).2 fun s => by
      rw [hcomm, map_sub, apply_symProj_of_ker hL hker, sub_self, map_zero]
    rw [map_sub, map_sub, sub_eq_zero] at h1
    exact h1.symm
  refine ext_inner_right ℂ fun y => ?_
  rw [← h x, hL.isSymmetric, hM, hL.isSymmetric, h y, ← hL.isSymmetric, ← hM]

end RangeSup

/-! ### Sums of projections with almost orthogonal ranges -/

section Sum

variable [Fintype κ]

/-- If `|⟨v s, v t⟩| ≤ δ ‖v s‖ ‖v t‖` for `s ≠ t`, then `‖∑ v s‖²` differs from `∑ ‖v s‖²` by at most
`(|κ| − 1) δ ∑ ‖v s‖²`. -/
theorem abs_norm_sq_sum_sub_le (v : κ → V) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ s t, s ≠ t → ‖inner ℂ (v s) (v t)‖ ≤ δ * ‖v s‖ * ‖v t‖) :
    |‖∑ s, v s‖ ^ 2 - ∑ s, ‖v s‖ ^ 2| ≤ ((Fintype.card κ : ℝ) - 1) * δ * ∑ s, ‖v s‖ ^ 2 := by
  classical
  have hself : ∀ y : V, (inner ℂ y y).re = ‖y‖ ^ 2 := fun y => inner_self_eq_norm_sq (𝕜 := ℂ) y
  have h1 : ‖∑ s, v s‖ ^ 2 = ∑ s, ∑ t, (inner ℂ (v s) (v t)).re := by
    rw [← hself, sum_inner, Complex.re_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [inner_sum, Complex.re_sum]
  have h2 : ∑ s, ‖v s‖ ^ 2 = ∑ s, ∑ t, if s = t then (inner ℂ (v s) (v t)).re else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ s), hself]
  have h3 : ∑ s, ∑ t, (δ / 2 * (‖v s‖ ^ 2 + ‖v t‖ ^ 2) - if s = t then δ / 2 * (‖v s‖ ^ 2 + ‖v t‖ ^ 2) else 0) =
      ((Fintype.card κ : ℝ) - 1) * δ * ∑ s, ‖v s‖ ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [← h3, h1, h2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  by_cases hst : s = t
  · simp [hst]
  · simp only [hst, ite_false, sub_zero]
    have h4 := (Complex.abs_re_le_norm _).trans (h s t hst)
    have h5 := mul_nonneg hδ (sq_nonneg (‖v s‖ - ‖v t‖))
    linarith only [h4, h5]

omit [Fintype κ] in
/-- `‖P Q‖ ≤ δ` implies `|⟨P x, Q y⟩| ≤ δ ‖P x‖ ‖Q y‖` for symmetric projections `P`, `Q`. -/
theorem norm_inner_le_of_norm_comp_le {P Q : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection)
    (hQ : Q.IsSymmetricProjection) {δ : ℝ} (h : ∀ x, ‖P (Q x)‖ ≤ δ * ‖x‖) (x y : V) :
    ‖inner ℂ (P x) (Q y)‖ ≤ δ * ‖P x‖ * ‖Q y‖ := by
  have e : inner ℂ (P x) (Q y) = inner ℂ (P x) (P (Q (Q y))) := by
    rw [← hP.isSymmetric, symProj_idem hP, symProj_idem hQ]
  rw [e]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (h (Q y)) (norm_nonneg _)).trans_eq ?_)
  ring

variable {Ω : κ → V →ₗ[ℂ] V} {δ e : ℝ}

/-- `⟨x, ∑ Ω s x⟩ = ∑ ‖Ω s x‖²` for symmetric projections `Ω s`. -/
theorem re_inner_sum_proj (hΩ : ∀ s, (Ω s).IsSymmetricProjection) (x : V) :
    (inner ℂ x (∑ s, Ω s x)).re = ∑ s, ‖Ω s x‖ ^ 2 := by
  rw [inner_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun s _ => symProj_re_inner (hΩ s) x

/-- `S² − S` is between `−e S` and `e S` for `S = ∑ Ω s`, as quadratic forms: `⟨x, S² x⟩ = ‖S x‖²` and
`⟨x, S x⟩ = ∑ ‖Ω s x‖²`. -/
theorem abs_sum_proj_sq_sub_le (hδ : 0 ≤ δ)
    (hinner : ∀ s t, s ≠ t → ∀ x, ‖inner ℂ (Ω s x) (Ω t x)‖ ≤ δ * ‖Ω s x‖ * ‖Ω t x‖)
    (he : ((Fintype.card κ : ℝ) - 1) * δ ≤ e) (x : V) :
    |‖∑ s, Ω s x‖ ^ 2 - ∑ s, ‖Ω s x‖ ^ 2| ≤ e * ∑ s, ‖Ω s x‖ ^ 2 :=
  (abs_norm_sq_sum_sub_le (fun s => Ω s x) hδ fun s t hst => hinner s t hst x).trans
    (mul_le_mul_of_nonneg_right he (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- **`(1 − e) S ≤ S² ≤ (1 + e) S`** for the sum `S = ∑ Ω s` of symmetric projections with
`|⟨Ω s x, Ω t x⟩| ≤ δ ‖Ω s x‖ ‖Ω t x‖` for `s ≠ t` and `(|κ| − 1) δ ≤ e`. As quadratic forms: `⟨x, S² x⟩ = ‖S x‖²`. -/
theorem sum_proj_sq_bounds (hΩ : ∀ s, (Ω s).IsSymmetricProjection) (hδ : 0 ≤ δ)
    (hinner : ∀ s t, s ≠ t → ∀ x, ‖inner ℂ (Ω s x) (Ω t x)‖ ≤ δ * ‖Ω s x‖ * ‖Ω t x‖)
    (he : ((Fintype.card κ : ℝ) - 1) * δ ≤ e) (x : V) :
    (1 - e) * (inner ℂ x (∑ s, Ω s x)).re ≤ ‖∑ s, Ω s x‖ ^ 2 ∧
      ‖∑ s, Ω s x‖ ^ 2 ≤ (1 + e) * (inner ℂ x (∑ s, Ω s x)).re := by
  have h := abs_le.1 (abs_sum_proj_sq_sub_le hδ hinner he x)
  rw [re_inner_sum_proj hΩ]
  constructor
  · linarith only [h.1]
  · linarith only [h.2]

/-- `‖∑ Ω s x‖ ≤ (1 + e) ‖x‖`. -/
theorem norm_sum_proj_le (hΩ : ∀ s, (Ω s).IsSymmetricProjection) (hδ : 0 ≤ δ)
    (hinner : ∀ s t, s ≠ t → ∀ x, ‖inner ℂ (Ω s x) (Ω t x)‖ ≤ δ * ‖Ω s x‖ * ‖Ω t x‖) (he0 : 0 ≤ e)
    (he : ((Fintype.card κ : ℝ) - 1) * δ ≤ e) (x : V) : ‖∑ s, Ω s x‖ ≤ (1 + e) * ‖x‖ := by
  have h1 := (sum_proj_sq_bounds hΩ hδ hinner he x).2
  have h2 : (inner ℂ x (∑ s, Ω s x)).re ≤ ‖x‖ * ‖∑ s, Ω s x‖ := re_inner_le_norm (𝕜 := ℂ) _ _
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith only [he0]))
  rcases (norm_nonneg (∑ s, Ω s x)).eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_left (by linarith only [h3]) h

/-- `∑ ‖Ω s x‖² ≤ (1 + e) ‖x‖²`. -/
theorem sum_norm_sq_proj_le (hΩ : ∀ s, (Ω s).IsSymmetricProjection) (hδ : 0 ≤ δ)
    (hinner : ∀ s t, s ≠ t → ∀ x, ‖inner ℂ (Ω s x) (Ω t x)‖ ≤ δ * ‖Ω s x‖ * ‖Ω t x‖) (he0 : 0 ≤ e)
    (he : ((Fintype.card κ : ℝ) - 1) * δ ≤ e) (x : V) : ∑ s, ‖Ω s x‖ ^ 2 ≤ (1 + e) * ‖x‖ ^ 2 := by
  rw [← re_inner_sum_proj hΩ]
  have h2 : (inner ℂ x (∑ s, Ω s x)).re ≤ ‖x‖ * ‖∑ s, Ω s x‖ := re_inner_le_norm (𝕜 := ℂ) _ _
  have h3 := mul_le_mul_of_nonneg_left (norm_sum_proj_le hΩ hδ hinner he0 he x) (norm_nonneg x)
  linarith only [h2, h3]

variable {L : V →ₗ[ℂ] V}

/-- `S ≤ (1 + e) L` for `S = ∑ Ω s`, as quadratic forms. -/
theorem sum_norm_sq_le_mul (hΩ : ∀ s, (Ω s).IsSymmetricProjection) (hL : L.IsSymmetricProjection)
    (hker : ∀ x, L x = 0 ↔ ∀ s, Ω s x = 0) (hδ : 0 ≤ δ)
    (hinner : ∀ s t, s ≠ t → ∀ x, ‖inner ℂ (Ω s x) (Ω t x)‖ ≤ δ * ‖Ω s x‖ * ‖Ω t x‖) (he0 : 0 ≤ e)
    (he : ((Fintype.card κ : ℝ) - 1) * δ ≤ e) (x : V) : ∑ s, ‖Ω s x‖ ^ 2 ≤ (1 + e) * ‖L x‖ ^ 2 := by
  have h := sum_norm_sq_proj_le hΩ hδ hinner he0 he (L x)
  simpa only [apply_symProj_of_ker hL hker] using h

/-- **`S ≤ L + e`** for `S = ∑ Ω s` and the projection `L` onto the sum of the ranges, as quadratic forms:
`⟨x, S x⟩ = ∑ ‖Ω s x‖²` and `⟨x, L x⟩ = ‖L x‖²`. -/
theorem sum_norm_sq_le_add (hΩ : ∀ s, (Ω s).IsSymmetricProjection) (hL : L.IsSymmetricProjection)
    (hker : ∀ x, L x = 0 ↔ ∀ s, Ω s x = 0) (hδ : 0 ≤ δ)
    (hinner : ∀ s t, s ≠ t → ∀ x, ‖inner ℂ (Ω s x) (Ω t x)‖ ≤ δ * ‖Ω s x‖ * ‖Ω t x‖) (he0 : 0 ≤ e)
    (he : ((Fintype.card κ : ℝ) - 1) * δ ≤ e) (x : V) : ∑ s, ‖Ω s x‖ ^ 2 ≤ ‖L x‖ ^ 2 + e * ‖x‖ ^ 2 := by
  have h1 := sum_norm_sq_le_mul hΩ hL hker hδ hinner he0 he x
  have h2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (symProj_norm_apply_le hL x) 2) he0
  linarith only [h1, h2]

/-- **The sum of projections with almost orthogonal ranges is almost the projection onto the sum of the ranges.** Let
`Ω s` be symmetric projections with `|⟨Ω s x, Ω t x⟩| ≤ δ ‖Ω s x‖ ‖Ω t x‖` for `s ≠ t`, let `(|κ| − 1) δ ≤ e` with
`e ≥ 0`, and let `L` be the projection onto the sum of their ranges. Then `‖∑ Ω s x − L x‖ ≤ e ‖x‖`. -/
theorem norm_sum_proj_sub_le [FiniteDimensional ℂ V] (hΩ : ∀ s, (Ω s).IsSymmetricProjection)
    (hL : L.IsSymmetricProjection) (hker : ∀ x, L x = 0 ↔ ∀ s, Ω s x = 0) (hδ : 0 ≤ δ)
    (hinner : ∀ s t, s ≠ t → ∀ x, ‖inner ℂ (Ω s x) (Ω t x)‖ ≤ δ * ‖Ω s x‖ * ‖Ω t x‖) (he0 : 0 ≤ e)
    (he : ((Fintype.card κ : ℝ) - 1) * δ ≤ e) (x : V) : ‖∑ s, Ω s x - L x‖ ≤ e * ‖x‖ := by
  obtain ⟨T, hTdef⟩ : ∃ T : V →ₗ[ℂ] V, ∀ y, T y = ∑ s, Ω s y := ⟨∑ s, Ω s, fun y => LinearMap.sum_apply _ _ _⟩
  have hT : T.IsSymmetric := fun y z => by
    rw [hTdef, hTdef, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun s _ => (hΩ s).isSymmetric y z
  have hTL : (T - L).IsSymmetric := hT.sub hL.isSymmetric
  obtain ⟨b, hb⟩ : ∃ b, b = hT.eigenvectorBasis rfl := ⟨_, rfl⟩
  -- the eigenvectors of `T` are eigenvectors of `T − L` with eigenvalue at most `e`
  have key : ∀ i, ∃ ν : ℝ, |ν| ≤ e ∧ (T - L) (b i) = (ν : ℂ) • b i := by
    intro i
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, T (b i) = (μ : ℂ) • b i :=
      ⟨hT.eigenvalues rfl i, by rw [hb]; exact hT.apply_eigenvectorBasis rfl i⟩
    have hn : ‖b i‖ = 1 := b.orthonormal.1 i
    have h1 : ∑ s, ‖Ω s (b i)‖ ^ 2 = μ := by
      have h : (inner ℂ (b i) (b i)).re = ‖b i‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [← re_inner_sum_proj hΩ, ← hTdef, hμ, inner_smul_right, Complex.re_ofReal_mul, h, hn]
      ring
    have h2 : ‖∑ s, Ω s (b i)‖ ^ 2 = μ ^ 2 := by
      rw [← hTdef, hμ, norm_smul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h3 := abs_sum_proj_sq_sub_le hδ hinner he (b i)
    rw [h1, h2] at h3
    have hμ0 : 0 ≤ μ := h1 ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases hμ0.eq_or_lt with h0 | h0
    · have h4 : ∀ s, Ω s (b i) = 0 := fun s => by
        have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg ‖Ω s (b i)‖).1 (h1.trans h0.symm) s
          (Finset.mem_univ s)
        exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h5)
      refine ⟨0, by rwa [abs_zero], ?_⟩
      rw [LinearMap.sub_apply, (hker _).2 h4, hTdef, Finset.sum_eq_zero fun s _ => h4 s]
      simp
    · have h4 : L (b i) = b i := by
        have h5 : L (T (b i)) = T (b i) := by
          rw [hTdef, map_sum]
          exact Finset.sum_congr rfl fun s _ => symProj_apply_of_ker hΩ hL hker s _
        rw [hμ, map_smul] at h5
        exact smul_right_injective V (Complex.ofReal_ne_zero.2 h0.ne') h5
      refine ⟨μ - 1, ?_, ?_⟩
      · rw [show μ ^ 2 - μ = (μ - 1) * μ by ring, abs_mul, abs_of_pos h0] at h3
        exact le_of_mul_le_mul_right h3 h0
      · rw [LinearMap.sub_apply, h4, hμ, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hsq : ‖(T - L) x‖ ^ 2 ≤ (e * ‖x‖) ^ 2 := by
    rw [mul_pow, ← b.sum_sq_norm_inner_right ((T - L) x), ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨ν, hν, h⟩ := key i
    rw [← hTL, h, inner_smul_left, norm_mul, mul_pow, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg ν) hν 2) (sq_nonneg _)
  have h := le_of_sq_le_sq hsq (by positivity)
  rwa [LinearMap.sub_apply, hTdef] at h

end Sum

/-! ### Three commuting families -/

section ThreeFamilies

variable [Fintype κ] {a b c : κ → V →ₗ[ℂ] V}

/-- The Cauchy–Schwarz step for three families of symmetric projections `a s`, `b s`, `c s`, where projections of
different families commute. If `‖b s b t‖ ≤ β` for `s ≠ t` and the sums `∑ a s`, `∑ c s`, `∑ a s b s`, `∑ b s c s` are
bounded by `A`, `C`, `U`, `U'`, then `(∑ a s b s) (∑ b t c t) − ∑ a s b s c s` has norm at most `β √(A C U U')`. -/
theorem norm_sum_mul_sum_sub_le (ha : ∀ s, (a s).IsSymmetricProjection) (hb : ∀ s, (b s).IsSymmetricProjection)
    (hc : ∀ s, (c s).IsSymmetricProjection) (hab : ∀ s t x, a s (b t x) = b t (a s x))
    (hac : ∀ s t x, a s (c t x) = c t (a s x)) (hbc : ∀ s t x, b s (c t x) = c t (b s x)) {β A C U U' M : ℝ}
    (hβ : 0 ≤ β) (hA0 : 0 ≤ A) (hC0 : 0 ≤ C) (hM0 : 0 ≤ M) (hb' : ∀ s t, s ≠ t → ∀ x, ‖b s (b t x)‖ ≤ β * ‖x‖)
    (hA : ∀ x, ∑ s, ‖a s x‖ ^ 2 ≤ A * ‖x‖ ^ 2) (hC : ∀ x, ∑ s, ‖c s x‖ ^ 2 ≤ C * ‖x‖ ^ 2)
    (hU : ∀ x, ∑ s, ‖a s (b s x)‖ ^ 2 ≤ U * ‖x‖ ^ 2) (hU' : ∀ x, ∑ s, ‖b s (c s x)‖ ^ 2 ≤ U' * ‖x‖ ^ 2)
    (hM : β ^ 2 * (C * U) * (A * U') ≤ M ^ 2) (y : V) :
    ‖∑ s, a s (b s (∑ t, b t (c t y))) - ∑ s, a s (b s (c s y))‖ ≤ M * ‖y‖ := by
  classical
  obtain ⟨z, hz⟩ : ∃ z, z = ∑ s, a s (b s (∑ t, b t (c t y))) - ∑ s, a s (b s (c s y)) := ⟨_, rfl⟩
  have hz' : z = ∑ s, ∑ t, if s = t then 0 else a s (b s (b t (c t y))) := by
    rw [hz, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : a s (b s (c s y)) = ∑ t, if s = t then a s (b s (b t (c t y))) else 0 := by
      simp [symProj_idem (hb s)]
    rw [h1, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [← hz]
  -- each term
  have hterm : ∀ s t, s ≠ t → (inner ℂ z (a s (b s (b t (c t y))))).re ≤
      β * (‖c t (a s (b s z))‖ * ‖a s (b t (c t y))‖) := by
    intro s t hst
    have e0 : ∀ w, b s (a s (c t (b s (b t (a s (b t (c t w))))))) = a s (b s (b t (c t w))) := fun w => by
      rw [← hbc s t (b t (a s (b t (c t w)))), ← hbc t t (a s (b t (c t w))), ← hac s t (b t (c t w)),
        ← hbc t t (c t w), symProj_idem (hc t), ← hab s t (b t (c t w)), symProj_idem (hb t),
        ← hab s s (b t (c t w)), symProj_idem (ha s), ← hab s s (b s (b t (c t w))), symProj_idem (hb s)]
    have e : inner ℂ z (a s (b s (b t (c t y)))) = inner ℂ (c t (a s (b s z))) (b s (b t (a s (b t (c t y))))) := by
      rw [(hc t).isSymmetric, (ha s).isSymmetric, (hb s).isSymmetric, e0]
    rw [e]
    have h1 : (inner ℂ (c t (a s (b s z))) (b s (b t (a s (b t (c t y)))))).re ≤
      ‖c t (a s (b s z))‖ * ‖b s (b t (a s (b t (c t y))))‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    have h2 := mul_le_mul_of_nonneg_left (hb' s t hst (a s (b t (c t y)))) (norm_nonneg (c t (a s (b s z))))
    linarith only [h1, h2]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ p : κ × κ, ‖c p.2 (a p.1 (b p.1 z))‖ * ‖a p.1 (b p.2 (c p.2 y))‖ := ⟨_, rfl⟩
  have h1 : ‖z‖ ^ 2 ≤ β * S := by
    have h : (inner ℂ z z).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
    rw [← h]
    nth_rewrite 2 [hz']
    rw [inner_sum, Complex.re_sum, hS, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [inner_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases hst : s = t
    · simp only [hst, ite_true, inner_zero_right, Complex.zero_re]
      positivity
    · simp only [hst, ite_false]
      exact hterm s t hst
  have h2 : S ^ 2 ≤ (C * U * ‖z‖ ^ 2) * (A * U' * ‖y‖ ^ 2) := by
    rw [hS]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_)
    · rw [Fintype.sum_prod_type]
      calc ∑ s, ∑ t, ‖c t (a s (b s z))‖ ^ 2 ≤ ∑ s, C * ‖a s (b s z)‖ ^ 2 := Finset.sum_le_sum fun s _ => hC _
        _ ≤ C * (U * ‖z‖ ^ 2) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hU z) hC0
        _ = C * U * ‖z‖ ^ 2 := by ring
    · rw [Fintype.sum_prod_type_right]
      calc ∑ t, ∑ s, ‖a s (b t (c t y))‖ ^ 2 ≤ ∑ t, A * ‖b t (c t y)‖ ^ 2 := Finset.sum_le_sum fun t _ => hA _
        _ ≤ A * (U' * ‖y‖ ^ 2) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hU' y) hA0
        _ = A * U' * ‖y‖ ^ 2 := by ring
    · have h3 : 0 ≤ U * ‖z‖ ^ 2 := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hU z)
      have h4 := mul_nonneg hC0 h3
      linarith only [h4]
  -- cancel `‖z‖²`
  refine le_of_sq_le_sq ?_ (by positivity)
  rcases (sq_nonneg ‖z‖).eq_or_lt with h | h
  · rw [← h]; positivity
  · refine le_of_mul_le_mul_left ?_ h
    have h3 := pow_le_pow_left₀ (sq_nonneg ‖z‖) h1 2
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
    have h5 := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ ‖z‖ ^ 2 * ‖y‖ ^ 2)
    linarith only [h3, h4, h5]

/-- If `K d ≤ N N'`, then `d / (N N') ≤ 1 / K`. -/
theorem mul_one_div_le_one_div {K d N N' : ℝ} (hK : 0 < K) (h : K * d ≤ N * N') (h0 : 0 ≤ N * N') :
    d * (1 / N * (1 / N')) ≤ 1 / K := by
  have e : d * (1 / N * (1 / N')) = d / (N * N') := by rw [one_div_mul_one_div]; ring
  rw [e]
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1, div_zero]; positivity
  · rw [div_le_div_iff₀ h1 hK]; linarith only [h]

/-- The bounds for the family of products `a s b s` of two commuting families of symmetric projections with
`‖a s a t‖ ≤ α` and `‖b s b t‖ ≤ β` for `s ≠ t`, and `(|κ| − 1) α β ≤ e`. Here `L` is the projection onto the sum of the
ranges of the products, given by its kernel. -/
theorem sum_comp_bounds [FiniteDimensional ℂ V] (ha : ∀ s, (a s).IsSymmetricProjection)
    (hb : ∀ s, (b s).IsSymmetricProjection) (hab : ∀ s t x, a s (b t x) = b t (a s x)) {α β e : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (ha' : ∀ s t, s ≠ t → ∀ x, ‖a s (a t x)‖ ≤ α * ‖x‖)
    (hb' : ∀ s t, s ≠ t → ∀ x, ‖b s (b t x)‖ ≤ β * ‖x‖) (he0 : 0 ≤ e)
    (he : ((Fintype.card κ : ℝ) - 1) * (α * β) ≤ e) {L : V →ₗ[ℂ] V} (hL : L.IsSymmetricProjection)
    (hker : ∀ x, L x = 0 ↔ ∀ s, a s (b s x) = 0) :
    (∀ x, ∑ s, ‖a s (b s x)‖ ^ 2 ≤ (1 + e) * ‖x‖ ^ 2) ∧ (∀ x, ‖∑ s, a s (b s x)‖ ≤ (1 + e) * ‖x‖) ∧
      ∀ x, ‖∑ s, a s (b s x) - L x‖ ≤ e * ‖x‖ := by
  have hP : ∀ s, (a s ∘ₗ b s).IsSymmetricProjection := fun s => symProj_comp_of_comm (ha s) (hb s) (hab s s)
  have hn : ∀ s t, s ≠ t → ∀ x, ‖(a s ∘ₗ b s) ((a t ∘ₗ b t) x)‖ ≤ α * β * ‖x‖ := fun s t hst x => by
    change ‖a s (b s (a t (b t x)))‖ ≤ α * β * ‖x‖
    rw [← hab t s, mul_assoc]
    exact (ha' s t hst _).trans (mul_le_mul_of_nonneg_left (hb' s t hst x) hα)
  have hi : ∀ s t, s ≠ t → ∀ x, ‖inner ℂ ((a s ∘ₗ b s) x) ((a t ∘ₗ b t) x)‖ ≤
      α * β * ‖(a s ∘ₗ b s) x‖ * ‖(a t ∘ₗ b t) x‖ := fun s t hst x =>
    norm_inner_le_of_norm_comp_le (hP s) (hP t) (hn s t hst) x x
  have hδ := mul_nonneg hα hβ
  exact ⟨sum_norm_sq_proj_le hP hδ hi he0 he, norm_sum_proj_le hP hδ hi he0 he,
    norm_sum_proj_sub_le hP hL hker hδ hi he0 he⟩

/-- The product of the sums `∑ a s b s` and `∑ b s c s` differs from `∑ a s b s c s` by at most `2 k (1 + k)` in norm, if
`β ≤ k`, `|κ| α β ≤ k`, `|κ| β γ ≤ k`, where `α`, `β`, `γ` bound `‖a s a t‖`, `‖b s b t‖`, `‖c s c t‖` for `s ≠ t`. -/
theorem norm_threeBlock_sum_le (ha : ∀ s, (a s).IsSymmetricProjection) (hb : ∀ s, (b s).IsSymmetricProjection)
    (hc : ∀ s, (c s).IsSymmetricProjection) (hab : ∀ s t x, a s (b t x) = b t (a s x))
    (hac : ∀ s t x, a s (c t x) = c t (a s x)) (hbc : ∀ s t x, b s (c t x) = c t (b s x)) {α β γ k : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hk : 0 ≤ k) (hβk : β ≤ k) (hαβ : Fintype.card κ * (α * β) ≤ k)
    (hβγ : Fintype.card κ * (β * γ) ≤ k) (ha' : ∀ s t, s ≠ t → ∀ x, ‖a s (a t x)‖ ≤ α * ‖x‖)
    (hb' : ∀ s t, s ≠ t → ∀ x, ‖b s (b t x)‖ ≤ β * ‖x‖) (hc' : ∀ s t, s ≠ t → ∀ x, ‖c s (c t x)‖ ≤ γ * ‖x‖)
    (hU : ∀ x, ∑ s, ‖a s (b s x)‖ ^ 2 ≤ (1 + k) * ‖x‖ ^ 2) (hU' : ∀ x, ∑ s, ‖b s (c s x)‖ ^ 2 ≤ (1 + k) * ‖x‖ ^ 2)
    (y : V) : ‖∑ s, a s (b s (∑ t, b t (c t y))) - ∑ s, a s (b s (c s y))‖ ≤ 2 * k * (1 + k) * ‖y‖ := by
  have hd0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hA := sum_norm_sq_proj_le (e := Fintype.card κ * α) ha hα
    (fun s t hst x => norm_inner_le_of_norm_comp_le (ha s) (ha t) (ha' s t hst) x x) (by positivity)
    (by linarith only [hα])
  have hC := sum_norm_sq_proj_le (e := Fintype.card κ * γ) hc hγ
    (fun s t hst x => norm_inner_le_of_norm_comp_le (hc s) (hc t) (hc' s t hst) x x) (by positivity)
    (by linarith only [hγ])
  refine norm_sum_mul_sum_sub_le ha hb hc hab hac hbc hβ (by positivity) (by positivity) (by positivity) hb' hA hC hU
    hU' ?_ y
  have u1 : β * (1 + Fintype.card κ * α) ≤ 2 * k := by linarith only [hβk, hαβ]
  have u2 : β * (1 + Fintype.card κ * γ) ≤ 2 * k := by linarith only [hβk, hβγ]
  have u3 := mul_le_mul_of_nonneg_right (mul_le_mul u1 u2 (by positivity) (by positivity)) (sq_nonneg (1 + k))
  linarith only [u3]

variable {Na Nb Nc K : ℝ} {Lab Lbc Labc : V →ₗ[ℂ] V}

/-- **Three neighbouring intervals (Lemma 32 of Li, arXiv 2612.28380).** Let `a s`, `b s`, `c s`, `s ∈ κ`, be symmetric
projections such that projections of different families commute and `‖a s a t‖ ≤ 1 / N_a`, `‖b s b t‖ ≤ 1 / N_b`,
`‖c s c t‖ ≤ 1 / N_c` for `s ≠ t`. Let `N_b ≥ K`, `N_a N_b ≥ K |κ|`, `N_b N_c ≥ K |κ|`. Let `L_{ab}`, `L_{bc}`,
`L_{abc}` be the projections onto the sums over `s` of the ranges of `a s b s`, `b s c s`, `a s b s c s`, given here by
their kernels. Then `‖L_{ab} L_{bc} − L_{abc}‖ ≤ 5 / K + 3 / K²`. -/
theorem norm_threeBlock_sub_le [FiniteDimensional ℂ V] (ha : ∀ s, (a s).IsSymmetricProjection)
    (hb : ∀ s, (b s).IsSymmetricProjection) (hc : ∀ s, (c s).IsSymmetricProjection)
    (hab : ∀ s t x, a s (b t x) = b t (a s x)) (hac : ∀ s t x, a s (c t x) = c t (a s x))
    (hbc : ∀ s t x, b s (c t x) = c t (b s x)) (hK : 0 < K) (hNb : K ≤ Nb) (hNab : K * Fintype.card κ ≤ Na * Nb)
    (hNbc : K * Fintype.card κ ≤ Nb * Nc) (ha' : ∀ s t, s ≠ t → ∀ x, ‖a s (a t x)‖ ≤ 1 / Na * ‖x‖)
    (hb' : ∀ s t, s ≠ t → ∀ x, ‖b s (b t x)‖ ≤ 1 / Nb * ‖x‖)
    (hc' : ∀ s t, s ≠ t → ∀ x, ‖c s (c t x)‖ ≤ 1 / Nc * ‖x‖) (hLab : Lab.IsSymmetricProjection)
    (hLbc : Lbc.IsSymmetricProjection) (hLabc : Labc.IsSymmetricProjection)
    (hkab : ∀ x, Lab x = 0 ↔ ∀ s, a s (b s x) = 0) (hkbc : ∀ x, Lbc x = 0 ↔ ∀ s, b s (c s x) = 0)
    (hkabc : ∀ x, Labc x = 0 ↔ ∀ s, a s (b s (c s x)) = 0) (x : V) :
    ‖Lab (Lbc x) - Labc x‖ ≤ (5 / K + 3 / K ^ 2) * ‖x‖ := by
  have hd0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hNb0 : 0 < Nb := hK.trans_le hNb
  have hab0 : 0 ≤ Na * Nb := (by positivity : (0 : ℝ) ≤ K * Fintype.card κ).trans hNab
  have hbc0 : 0 ≤ Nb * Nc := (by positivity : (0 : ℝ) ≤ K * Fintype.card κ).trans hNbc
  have hNa0 : 0 ≤ Na := nonneg_of_mul_nonneg_left hab0 hNb0
  have hNc0 : 0 ≤ Nc := nonneg_of_mul_nonneg_right hbc0 hNb0
  have hβ : 1 / Nb ≤ 1 / K := one_div_le_one_div_of_le hK hNb
  have hα0 : 0 ≤ 1 / Na := by positivity
  have hβ0 : 0 ≤ 1 / Nb := by positivity
  have hγ0 : 0 ≤ 1 / Nc := by positivity
  have hk0 : 0 ≤ 1 / K := by positivity
  have hdab : Fintype.card κ * (1 / Na * (1 / Nb)) ≤ 1 / K := mul_one_div_le_one_div hK hNab hab0
  have hdbc : Fintype.card κ * (1 / Nb * (1 / Nc)) ≤ 1 / K := mul_one_div_le_one_div hK hNbc hbc0
  have heab : ((Fintype.card κ : ℝ) - 1) * (1 / Na * (1 / Nb)) ≤ 1 / K := by
    linarith only [hdab, mul_nonneg hα0 hβ0]
  have hebc : ((Fintype.card κ : ℝ) - 1) * (1 / Nb * (1 / Nc)) ≤ 1 / K := by
    linarith only [hdbc, mul_nonneg hβ0 hγ0]
  -- the sums of `a s b s`, `b s c s` and `a s b s c s`
  obtain ⟨ab1, -, ab3⟩ := sum_comp_bounds ha hb hab hα0 hβ0 ha' hb' hk0 heab hLab hkab
  obtain ⟨bc1, bc2, bc3⟩ := sum_comp_bounds hb hc hbc hβ0 hγ0 hb' hc' hk0 hebc hLbc hkbc
  obtain ⟨-, -, abc3⟩ := sum_comp_bounds (b := fun s => b s ∘ₗ c s) ha
    (fun s => symProj_comp_of_comm (hb s) (hc s) (hbc s s))
    (fun s t x => by simp only [LinearMap.comp_apply]; rw [hab, hac]) hα0 hβ0 ha'
    (fun s t hst x => by
      simp only [LinearMap.comp_apply]
      rw [← hbc t s]
      refine (hb' s t hst _).trans (mul_le_mul_of_nonneg_left ?_ hβ0)
      exact (symProj_norm_apply_le (hc s) _).trans (symProj_norm_apply_le (hc t) x)) hk0 heab hLabc hkabc
  -- the four errors
  have h1 := norm_threeBlock_sum_le ha hb hc hab hac hbc hα0 hβ0 hγ0 hk0 hβ hdab hdbc ha' hb' hc' ab1 bc1 x
  have h2 := (ab3 (∑ t, b t (c t x))).trans (mul_le_mul_of_nonneg_left (bc2 x) hk0)
  have h3 := (symProj_norm_apply_le hLab _).trans (bc3 x)
  have h4 : ‖∑ s, a s (b s (c s x)) - Labc x‖ ≤ 1 / K * ‖x‖ := abc3 x
  rw [map_sub] at h3
  have e : Lab (Lbc x) - Labc x = (∑ s, a s (b s (∑ t, b t (c t x))) - ∑ s, a s (b s (c s x))) -
      (∑ s, a s (b s (∑ t, b t (c t x))) - Lab (∑ t, b t (c t x))) - (Lab (∑ t, b t (c t x)) - Lab (Lbc x)) +
      (∑ s, a s (b s (c s x)) - Labc x) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)) h4).trans_eq ?_)
  ring

/-- `5 / K + 3 / K² ≤ 1 / 4` for `K ≥ 32`. -/
theorem five_div_add_three_div_sq_le {K : ℝ} (hK : 32 ≤ K) : 5 / K + 3 / K ^ 2 ≤ 1 / 4 := by
  have h1 : 1 / K ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) hK
  have h0 : 0 ≤ 1 / K := by positivity
  have h2 := mul_le_mul h1 h1 h0 (by norm_num)
  have e : 5 / K + 3 / K ^ 2 = 5 * (1 / K) + 3 * (1 / K * (1 / K)) := by ring
  rw [e]
  linarith only [h1, h2]

/-- `norm_threeBlock_sub_le` with `K ≥ 32`: `‖L_{ab} L_{bc} − L_{abc}‖ ≤ 1 / 4`. -/
theorem norm_threeBlock_sub_le_quarter [FiniteDimensional ℂ V] (ha : ∀ s, (a s).IsSymmetricProjection)
    (hb : ∀ s, (b s).IsSymmetricProjection) (hc : ∀ s, (c s).IsSymmetricProjection)
    (hab : ∀ s t x, a s (b t x) = b t (a s x)) (hac : ∀ s t x, a s (c t x) = c t (a s x))
    (hbc : ∀ s t x, b s (c t x) = c t (b s x)) (hK : 32 ≤ K) (hNb : K ≤ Nb) (hNab : K * Fintype.card κ ≤ Na * Nb)
    (hNbc : K * Fintype.card κ ≤ Nb * Nc) (ha' : ∀ s t, s ≠ t → ∀ x, ‖a s (a t x)‖ ≤ 1 / Na * ‖x‖)
    (hb' : ∀ s t, s ≠ t → ∀ x, ‖b s (b t x)‖ ≤ 1 / Nb * ‖x‖)
    (hc' : ∀ s t, s ≠ t → ∀ x, ‖c s (c t x)‖ ≤ 1 / Nc * ‖x‖) (hLab : Lab.IsSymmetricProjection)
    (hLbc : Lbc.IsSymmetricProjection) (hLabc : Labc.IsSymmetricProjection)
    (hkab : ∀ x, Lab x = 0 ↔ ∀ s, a s (b s x) = 0) (hkbc : ∀ x, Lbc x = 0 ↔ ∀ s, b s (c s x) = 0)
    (hkabc : ∀ x, Labc x = 0 ↔ ∀ s, a s (b s (c s x)) = 0) (x : V) :
    ‖Lab (Lbc x) - Labc x‖ ≤ 1 / 4 * ‖x‖ :=
  (norm_threeBlock_sub_le ha hb hc hab hac hbc (by linarith only [hK]) hNb hNab hNbc ha' hb' hc' hLab hLbc hLabc hkab
    hkbc hkabc x).trans (mul_le_mul_of_nonneg_right (five_div_add_three_div_sq_le hK) (norm_nonneg x))

end ThreeFamilies

/-! ### Common fixed vectors of two projections -/

section Kernel

variable {P Q R : V →ₗ[ℂ] V} {η : ℝ}

/-- **Common fixed vectors.** Let `R` be idempotent with `P R = R` and `Q R = R`, and let `‖P Q − R‖ ≤ η < 1`. Then a
vector is fixed by `P` and by `Q` if and only if it is fixed by `R`. -/
theorem fixed_iff_of_norm_comp_sub_le (hR : ∀ x, R (R x) = R x) (hPR : ∀ x, P (R x) = R x) (hQR : ∀ x, Q (R x) = R x)
    (hη : η < 1) (hle : ∀ x, ‖P (Q x) - R x‖ ≤ η * ‖x‖) (x : V) : P x = x ∧ Q x = x ↔ R x = x := by
  refine ⟨fun ⟨hP, hQ⟩ => ?_, fun h => ⟨by rw [← h, hPR], by rw [← h, hQR]⟩⟩
  have h := hle (x - R x)
  rw [map_sub Q, hQ, hQR, map_sub P, hP, hPR, map_sub R, hR, sub_self, sub_zero] at h
  have h1 : ‖x - R x‖ = 0 := by
    by_contra h0
    have h2 : 0 < ‖x - R x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h3 := mul_lt_mul_of_pos_right hη h2
    linarith only [h, h3]
  exact (sub_eq_zero.1 (norm_eq_zero.1 h1)).symm

/-- The same for symmetric projections, in terms of ranges: if `R ≤ P`, `R ≤ Q` and `‖P Q − R‖ ≤ η < 1`, then
`ran P ∩ ran Q = ran R`. -/
theorem range_inf_range_eq_of_norm_comp_sub_le (hP : P.IsSymmetricProjection) (hQ : Q.IsSymmetricProjection)
    (hR : R.IsSymmetricProjection) (hPR : ∀ x, P (R x) = R x) (hQR : ∀ x, Q (R x) = R x)
    (hη : η < 1) (hle : ∀ x, ‖P (Q x) - R x‖ ≤ η * ‖x‖) :
    LinearMap.range P ⊓ LinearMap.range Q = LinearMap.range R := by
  have hmem : ∀ {T : V →ₗ[ℂ] V}, T.IsSymmetricProjection → ∀ x, x ∈ LinearMap.range T ↔ T x = x := fun hT x =>
    ⟨by rintro ⟨y, rfl⟩; exact symProj_idem hT y, fun h => ⟨x, h⟩⟩
  ext x
  rw [Submodule.mem_inf, hmem hP, hmem hQ, hmem hR]
  exact fixed_iff_of_norm_comp_sub_le (symProj_idem hR) hPR hQR hη hle x

end Kernel

/-! ### Hilbert–Schmidt projections on matrices -/

section HilbertSchmidt

variable {ι : Type*} [Fintype ι]

/-- `hsRe X X ≤ η² hsRe Y Y` as a bound on norms of vectors. -/
theorem norm_vecE_le_iff {η : ℝ} (hη : 0 ≤ η) (X Y : Matrix ι ι ℂ) :
    ‖vecE X‖ ≤ η * ‖vecE Y‖ ↔ hsRe X X ≤ η ^ 2 * hsRe Y Y := by
  rw [← norm_sq_vecE, ← norm_sq_vecE, ← mul_pow]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).symm

/-- The Hilbert–Schmidt projection onto the sum of the ranges of a family of linear maps on matrices. -/
def hsRangeSupProj (Ω : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  vecE.symm.toLinearMap ∘ₗ rangeSupProj (fun s => hsOp (Ω s)) ∘ₗ vecE.toLinearMap

theorem vecE_hsRangeSupProj (Ω : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    vecE (hsRangeSupProj Ω X) = rangeSupProj (fun s => hsOp (Ω s)) (vecE X) := by
  simp [hsRangeSupProj]

theorem isHSProjection_hsRangeSupProj (Ω : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    IsHSProjection (hsRangeSupProj Ω) := by
  have h := isSymmetricProjection_rangeSupProj fun s => hsOp (Ω s)
  refine ⟨fun X => vecE.injective ?_, fun X Y => ?_⟩
  · rw [vecE_hsRangeSupProj, vecE_hsRangeSupProj, symProj_idem h]
  · rw [← inner_vecE, ← inner_vecE, vecE_hsRangeSupProj, vecE_hsRangeSupProj, h.isSymmetric]

/-- The fixed points of `hsRangeSupProj Ω` are the elements of the sum of the ranges. -/
theorem hsRangeSupProj_eq_self_iff (Ω : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    hsRangeSupProj Ω X = X ↔ X ∈ ⨆ s, LinearMap.range (Ω s) := by
  rw [← vecE.injective.eq_iff, vecE_hsRangeSupProj, rangeSupProj_eq_self_iff]
  constructor
  · intro h
    have hle : ⨆ s, LinearMap.range (hsOp (Ω s)) ≤ (⨆ s, LinearMap.range (Ω s)).comap vecE.symm.toLinearMap := by
      refine iSup_le fun s => ?_
      rintro _ ⟨y, rfl⟩
      obtain ⟨Y, rfl⟩ := vecE.surjective y
      refine Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem s ⟨Y, ?_⟩)
      rw [hsOp_vecE]
      exact (vecE.symm_apply_apply _).symm
    simpa using hle h
  · intro h
    have hle : ⨆ s, LinearMap.range (Ω s) ≤ (⨆ s, LinearMap.range (hsOp (Ω s))).comap vecE.toLinearMap := by
      refine iSup_le fun s => ?_
      rintro _ ⟨Y, rfl⟩
      exact Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem s ⟨vecE Y, hsOp_vecE _ _⟩)
    exact hle h

/-- The kernel of `hsRangeSupProj Ω` consists of the common zeros of the Hilbert–Schmidt projections `Ω s`. -/
theorem hsRangeSupProj_eq_zero_iff {Ω : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΩ : ∀ s, IsHSProjection (Ω s))
    (X : Matrix ι ι ℂ) : hsRangeSupProj Ω X = 0 ↔ ∀ s, Ω s X = 0 := by
  rw [← vecE.map_eq_zero_iff, vecE_hsRangeSupProj,
    rangeSupProj_eq_zero_iff fun s => (hΩ s).isSymmetricProjection_hsOp]
  simp only [hsOp_vecE, vecE.map_eq_zero_iff]

omit [Fintype ι] in
/-- The kernel condition for `L` and `Ω s` on matrices, as a condition on the operators `hsOp`. -/
theorem hsOp_eq_zero_iff {Ω : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hker : ∀ X, L X = 0 ↔ ∀ s, Ω s X = 0) (x : EuclideanSpace ℂ (ι × ι)) :
    hsOp L x = 0 ↔ ∀ s, hsOp (Ω s) x = 0 := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  simp only [hsOp_vecE, vecE.map_eq_zero_iff, hker]

omit [Fintype ι] in
/-- `hsOp` respects commuting of two maps. -/
theorem hsOp_comm {E F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h : ∀ X, E (F X) = F (E X))
    (x : EuclideanSpace ℂ (ι × ι)) : hsOp E (hsOp F x) = hsOp F (hsOp E x) := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  simp only [hsOp_vecE, h]

/-- `hsRe`-bounds on `E ∘ F` as norm bounds on `hsOp E ∘ hsOp F`. -/
theorem norm_hsOp_comp_le {E F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ X, hsRe (E (F X)) (E (F X)) ≤ η ^ 2 * hsRe X X) (x : EuclideanSpace ℂ (ι × ι)) :
    ‖hsOp E (hsOp F x)‖ ≤ η * ‖x‖ := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [hsOp_vecE, hsOp_vecE, norm_vecE_le_iff hη]
  exact h X

/-- If the Hilbert–Schmidt projections `Ω s` commute with the `Ω' t`, then the projections `L`, `L'` onto the sums of
their ranges commute. -/
theorem hsProj_comm_of_ker {κ' : Type*} {Ω : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    {Ω' : κ' → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {L L' : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hΩ : ∀ s, IsHSProjection (Ω s)) (hL : IsHSProjection L) (hL' : IsHSProjection L')
    (hker : ∀ X, L X = 0 ↔ ∀ s, Ω s X = 0) (hker' : ∀ X, L' X = 0 ↔ ∀ t, Ω' t X = 0)
    (hcomm : ∀ s t X, Ω s (Ω' t X) = Ω' t (Ω s X)) (X : Matrix ι ι ℂ) : L (L' X) = L' (L X) := by
  have h1 : ∀ s x, hsOp L' (hsOp (Ω s) x) = hsOp (Ω s) (hsOp L' x) := fun s =>
    symProj_comm_of_ker (hΩ s).isSymmetricProjection_hsOp.isSymmetric hL'.isSymmetricProjection_hsOp
      (hsOp_eq_zero_iff hker') fun t => hsOp_comm fun X => (hcomm s t X).symm
  have h2 := symProj_comm_of_ker hL'.isSymmetricProjection_hsOp.isSymmetric hL.isSymmetricProjection_hsOp
    (hsOp_eq_zero_iff hker) (fun s x => (h1 s x).symm) (vecE X)
  simpa only [hsOp_vecE, EmbeddingLike.apply_eq_iff_eq] using h2

/-- If `ker P ⊆ ker R` for two Hilbert–Schmidt projections, then `P R = R`. -/
theorem hsProj_comp_eq_of_ker_le {P R : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hP : IsHSProjection P)
    (hR : IsHSProjection R) (h : ∀ X, P X = 0 → R X = 0) (X : Matrix ι ι ℂ) : P (R X) = R X := by
  have h1 := symProj_comp_eq_of_ker_le hP.isSymmetricProjection_hsOp hR.isSymmetricProjection_hsOp (fun x hx => by
    obtain ⟨Y, rfl⟩ := vecE.surjective x
    rw [hsOp_vecE, vecE.map_eq_zero_iff] at hx ⊢
    exact h Y hx) (vecE X)
  simpa only [hsOp_vecE, EmbeddingLike.apply_eq_iff_eq] using h1

section Sum

variable [Fintype κ] {Ω : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {δ e : ℝ}

/-- **`∑ Ω s ≤ L + e`** for Hilbert–Schmidt projections `Ω s` on matrices with `‖Ω s Ω t‖ ≤ δ` for `s ≠ t`,
`(|κ| − 1) δ ≤ e`, and the projection `L` onto the sum of their ranges, given by its kernel. -/
theorem hsRe_sum_proj_le (hΩ : ∀ s, IsHSProjection (Ω s)) (hL : IsHSProjection L)
    (hker : ∀ X, L X = 0 ↔ ∀ s, Ω s X = 0) (hδ : 0 ≤ δ)
    (hle : ∀ s t, s ≠ t → ∀ X, hsRe (Ω s (Ω t X)) (Ω s (Ω t X)) ≤ δ ^ 2 * hsRe X X) (he0 : 0 ≤ e)
    (he : ((Fintype.card κ : ℝ) - 1) * δ ≤ e) (X : Matrix ι ι ℂ) :
    ∑ s, hsRe X (Ω s X) ≤ hsRe X (L X) + e * hsRe X X := by
  have hP := fun s => (hΩ s).isSymmetricProjection_hsOp
  have h := sum_norm_sq_le_add hP hL.isSymmetricProjection_hsOp (hsOp_eq_zero_iff hker) hδ
    (fun s t hst x => norm_inner_le_of_norm_comp_le (hP s) (hP t) (norm_hsOp_comp_le hδ (hle s t hst)) x x) he0 he
    (vecE X)
  have hform : ∀ {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}, IsHSProjection E →
      ‖hsOp E (vecE X)‖ ^ 2 = hsRe X (E X) := fun hE => by
    rw [← symProj_re_inner hE.isSymmetricProjection_hsOp, hsOp_vecE, re_inner_vecE]
  rw [hform hL, norm_sq_vecE] at h
  simpa only [hform (hΩ _)] using h

/-- **`‖∑ Ω s − L‖ ≤ e`** for Hilbert–Schmidt projections `Ω s` on matrices with `‖Ω s Ω t‖ ≤ δ` for `s ≠ t`,
`(|κ| − 1) δ ≤ e`, and the projection `L` onto the sum of their ranges, given by its kernel. -/
theorem hsRe_sum_proj_sub_le (hΩ : ∀ s, IsHSProjection (Ω s)) (hL : IsHSProjection L)
    (hker : ∀ X, L X = 0 ↔ ∀ s, Ω s X = 0) (hδ : 0 ≤ δ)
    (hle : ∀ s t, s ≠ t → ∀ X, hsRe (Ω s (Ω t X)) (Ω s (Ω t X)) ≤ δ ^ 2 * hsRe X X) (he0 : 0 ≤ e)
    (he : ((Fintype.card κ : ℝ) - 1) * δ ≤ e) (X : Matrix ι ι ℂ) :
    hsRe (∑ s, Ω s X - L X) (∑ s, Ω s X - L X) ≤ e ^ 2 * hsRe X X := by
  have hP := fun s => (hΩ s).isSymmetricProjection_hsOp
  have h := norm_sum_proj_sub_le hP hL.isSymmetricProjection_hsOp (hsOp_eq_zero_iff hker) hδ
    (fun s t hst x => norm_inner_le_of_norm_comp_le (hP s) (hP t) (norm_hsOp_comp_le hδ (hle s t hst)) x x) he0 he
    (vecE X)
  simp only [hsOp_vecE] at h
  rwa [← map_sum, ← map_sub, norm_vecE_le_iff he0] at h

end Sum

section ThreeFamilies

variable [Fintype κ] {a b c : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {Na Nb Nc K : ℝ}
  {Lab Lbc Labc : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}

/-- **Three neighbouring intervals, for Hilbert–Schmidt projections on matrices.** The hypotheses are those of
`norm_threeBlock_sub_le`. The product is taken in the order `L_{bc} L_{ab}`, as in the hypothesis on neighbours of
`hsRe_even_odd_sub_le`: `‖(L_{bc} L_{ab} − L_{abc}) X‖ ≤ (5 / K + 3 / K²) ‖X‖`. -/
theorem hsRe_threeBlock_sub_le (ha : ∀ s, IsHSProjection (a s)) (hb : ∀ s, IsHSProjection (b s))
    (hc : ∀ s, IsHSProjection (c s)) (hab : ∀ s t X, a s (b t X) = b t (a s X))
    (hac : ∀ s t X, a s (c t X) = c t (a s X)) (hbc : ∀ s t X, b s (c t X) = c t (b s X)) (hK : 0 < K)
    (hNa0 : 0 ≤ Na) (hNc0 : 0 ≤ Nc) (hNb : K ≤ Nb) (hNab : K * Fintype.card κ ≤ Na * Nb)
    (hNbc : K * Fintype.card κ ≤ Nb * Nc)
    (ha' : ∀ s t, s ≠ t → ∀ X, hsRe (a s (a t X)) (a s (a t X)) ≤ (1 / Na) ^ 2 * hsRe X X)
    (hb' : ∀ s t, s ≠ t → ∀ X, hsRe (b s (b t X)) (b s (b t X)) ≤ (1 / Nb) ^ 2 * hsRe X X)
    (hc' : ∀ s t, s ≠ t → ∀ X, hsRe (c s (c t X)) (c s (c t X)) ≤ (1 / Nc) ^ 2 * hsRe X X)
    (hLab : IsHSProjection Lab) (hLbc : IsHSProjection Lbc) (hLabc : IsHSProjection Labc)
    (hkab : ∀ X, Lab X = 0 ↔ ∀ s, a s (b s X) = 0) (hkbc : ∀ X, Lbc X = 0 ↔ ∀ s, b s (c s X) = 0)
    (hkabc : ∀ X, Labc X = 0 ↔ ∀ s, a s (b s (c s X)) = 0) (X : Matrix ι ι ℂ) :
    hsRe (Lbc (Lab X) - Labc X) (Lbc (Lab X) - Labc X) ≤ (5 / K + 3 / K ^ 2) ^ 2 * hsRe X X := by
  have hNb0 : 0 ≤ Nb := hK.le.trans hNb
  have h := symProj_norm_swap_sub_le hLbc.isSymmetricProjection_hsOp hLab.isSymmetricProjection_hsOp
    hLabc.isSymmetricProjection_hsOp (norm_threeBlock_sub_le (fun s => (ha s).isSymmetricProjection_hsOp)
      (fun s => (hb s).isSymmetricProjection_hsOp) (fun s => (hc s).isSymmetricProjection_hsOp)
      (fun s t => hsOp_comm (hab s t)) (fun s t => hsOp_comm (hac s t)) (fun s t => hsOp_comm (hbc s t)) hK hNb hNab
      hNbc (fun s t hst => norm_hsOp_comp_le (by positivity) (ha' s t hst))
      (fun s t hst => norm_hsOp_comp_le (by positivity) (hb' s t hst))
      (fun s t hst => norm_hsOp_comp_le (by positivity) (hc' s t hst))
      hLab.isSymmetricProjection_hsOp hLbc.isSymmetricProjection_hsOp hLabc.isSymmetricProjection_hsOp
      (fun x => ?_) (fun x => ?_) fun x => ?_) (vecE X)
  · simp only [hsOp_vecE] at h
    rwa [← map_sub, norm_vecE_le_iff (by positivity)] at h
  all_goals
    obtain ⟨Y, rfl⟩ := vecE.surjective x
    simp only [hsOp_vecE, vecE.map_eq_zero_iff]
  · exact hkab Y
  · exact hkbc Y
  · exact hkabc Y

/-- **The hypothesis on neighbours of `hsRe_even_odd_sub_le` with `η = 1 / 4`.** Under the hypotheses of
`norm_threeBlock_sub_le` with `K ≥ 32`, there is a projection `G`, namely the one onto the sum over `s` of the ranges of
`a s b s c s`, with `L_{ab} G = L_{bc} G = G` and `‖(L_{bc} L_{ab} − G) X‖ ≤ (1 / 4) ‖X‖`. -/
theorem exists_hsProj_threeBlock (ha : ∀ s, IsHSProjection (a s)) (hb : ∀ s, IsHSProjection (b s))
    (hc : ∀ s, IsHSProjection (c s)) (hab : ∀ s t X, a s (b t X) = b t (a s X))
    (hac : ∀ s t X, a s (c t X) = c t (a s X)) (hbc : ∀ s t X, b s (c t X) = c t (b s X)) (hK : 32 ≤ K)
    (hNa0 : 0 ≤ Na) (hNc0 : 0 ≤ Nc) (hNb : K ≤ Nb) (hNab : K * Fintype.card κ ≤ Na * Nb)
    (hNbc : K * Fintype.card κ ≤ Nb * Nc)
    (ha' : ∀ s t, s ≠ t → ∀ X, hsRe (a s (a t X)) (a s (a t X)) ≤ (1 / Na) ^ 2 * hsRe X X)
    (hb' : ∀ s t, s ≠ t → ∀ X, hsRe (b s (b t X)) (b s (b t X)) ≤ (1 / Nb) ^ 2 * hsRe X X)
    (hc' : ∀ s t, s ≠ t → ∀ X, hsRe (c s (c t X)) (c s (c t X)) ≤ (1 / Nc) ^ 2 * hsRe X X)
    (hLab : IsHSProjection Lab) (hLbc : IsHSProjection Lbc)
    (hkab : ∀ X, Lab X = 0 ↔ ∀ s, a s (b s X) = 0) (hkbc : ∀ X, Lbc X = 0 ↔ ∀ s, b s (c s X) = 0) :
    ∃ G : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, IsHSProjection G ∧ (∀ X, Lab (G X) = G X) ∧ (∀ X, Lbc (G X) = G X) ∧
      (∀ X, hsRe (Lbc (Lab X) - G X) (Lbc (Lab X) - G X) ≤ (1 / 4) ^ 2 * hsRe X X) ∧
      ∀ X, G X = 0 ↔ ∀ s, a s (b s (c s X)) = 0 := by
  have hbcs : ∀ s, IsHSProjection (b s ∘ₗ c s) := fun s => by
    refine ⟨fun X => ?_, fun X Y => ?_⟩
    · simp only [LinearMap.comp_apply]
      rw [← hbc s s (c s X), (hc s).idem, (hb s).idem]
    · simp only [LinearMap.comp_apply]
      rw [(hb s).trace_symm, (hc s).trace_symm, hbc]
  have habc : ∀ s, IsHSProjection (a s ∘ₗ b s ∘ₗ c s) := fun s => by
    have hcomm : ∀ X, a s (b s (c s X)) = b s (c s (a s X)) := fun X => by rw [hab, hac]
    refine ⟨fun X => ?_, fun X Y => ?_⟩
    · have h := (hbcs s).idem X
      simp only [LinearMap.comp_apply] at h ⊢
      rw [← hcomm, h, (ha s).idem]
    · have h := (hbcs s).trace_symm X (a s Y)
      simp only [LinearMap.comp_apply] at h ⊢
      rw [(ha s).trace_symm, h, hcomm]
  have hG := isHSProjection_hsRangeSupProj fun s => a s ∘ₗ b s ∘ₗ c s
  have hkG : ∀ X, hsRangeSupProj (fun s => a s ∘ₗ b s ∘ₗ c s) X = 0 ↔ ∀ s, a s (b s (c s X)) = 0 :=
    fun X => hsRangeSupProj_eq_zero_iff habc X
  refine ⟨_, hG, hsProj_comp_eq_of_ker_le hLab hG fun X hX => (hkG X).2 fun s => ?_,
    hsProj_comp_eq_of_ker_le hLbc hG fun X hX => (hkG X).2 fun s => ?_, fun X => ?_, hkG⟩
  · rw [hbc, hac, (hkab X).1 hX s, map_zero]
  · rw [(hkbc X).1 hX s, map_zero]
  · have hK0 : 0 < K := by linarith only [hK]
    refine (hsRe_threeBlock_sub_le ha hb hc hab hac hbc hK0 hNa0 hNc0 hNb hNab hNbc ha' hb' hc' hLab hLbc hG hkab hkbc
      hkG X).trans (mul_le_mul_of_nonneg_right ?_ (hsRe_self_nonneg X))
    exact pow_le_pow_left₀ (by positivity) (five_div_add_three_div_sq_le hK) 2

end ThreeFamilies

/-- **Common fixed points of two maps on matrices.** Let `R` be idempotent with `P R = R` and `Q R = R`, and let
`‖(P Q − R) X‖ ≤ η ‖X‖` in the Hilbert–Schmidt norm, with `0 ≤ η < 1`. Then `X` is fixed by `P` and by `Q` if and only if
it is fixed by `R`. -/
theorem hs_fixed_iff_of_comp_sub_le {P Q R : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {η : ℝ} (hR : ∀ X, R (R X) = R X)
    (hPR : ∀ X, P (R X) = R X) (hQR : ∀ X, Q (R X) = R X) (hη0 : 0 ≤ η) (hη : η < 1)
    (hle : ∀ X, hsRe (P (Q X) - R X) (P (Q X) - R X) ≤ η ^ 2 * hsRe X X) (X : Matrix ι ι ℂ) :
    P X = X ∧ Q X = X ↔ R X = X := by
  have hlift : ∀ {E F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}, (∀ X, E (F X) = F X) →
      ∀ x, hsOp E (hsOp F x) = hsOp F x := fun h x => by
    obtain ⟨Y, rfl⟩ := vecE.surjective x
    simp only [hsOp_vecE, h]
  have h := fixed_iff_of_norm_comp_sub_le (hlift hR) (hlift hPR) (hlift hQR) hη (fun x => by
    obtain ⟨Y, rfl⟩ := vecE.surjective x
    rw [hsOp_vecE, hsOp_vecE, hsOp_vecE, ← map_sub, norm_vecE_le_iff hη0]
    exact hle Y) (vecE X)
  simpa only [hsOp_vecE, EmbeddingLike.apply_eq_iff_eq] using h

/-- **Common fixed points along a chain.** Let `R 0, …, R m` be idempotent maps on matrices with `R i R (i+1) = R (i+1)`,
`P (i+1) R (i+1) = R (i+1)` and `‖(P (i+1) R i − R (i+1)) X‖ ≤ η ‖X‖` for `i < m`, with `0 ≤ η < 1`. If `R 0` fixes the
matrices that `P 0` fixes, then `R m` fixes every matrix that is fixed by `P 0, …, P m`. In the application `P i` belongs
to the union of blocks `i` and `i + 1`, and `R i` to the union of blocks `0, …, i + 1`. -/
theorem hs_fixed_of_chain {m : ℕ} {P R : ℕ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {η : ℝ}
    (hR : ∀ i ≤ m, ∀ X, R i (R i X) = R i X) (h0 : ∀ X, P 0 X = X → R 0 X = X)
    (hRR : ∀ i < m, ∀ X, R i (R (i + 1) X) = R (i + 1) X)
    (hPR : ∀ i < m, ∀ X, P (i + 1) (R (i + 1) X) = R (i + 1) X) (hη0 : 0 ≤ η) (hη : η < 1)
    (hle : ∀ i < m, ∀ X, hsRe (P (i + 1) (R i X) - R (i + 1) X) (P (i + 1) (R i X) - R (i + 1) X) ≤
      η ^ 2 * hsRe X X) {X : Matrix ι ι ℂ} (hX : ∀ i ≤ m, P i X = X) : R m X = X := by
  have key : ∀ i ≤ m, R i X = X := by
    intro i
    induction i with
    | zero => exact fun hi => h0 X (hX 0 hi)
    | succ i ih =>
      intro hi
      exact (hs_fixed_iff_of_comp_sub_le (hR _ hi) (hPR i hi) (hRR i hi) hη0 hη (hle i hi) X).1
        ⟨hX _ hi, ih (Nat.le_of_succ_le hi)⟩
  exact key m le_rfl

end HilbertSchmidt

end Rqc

end

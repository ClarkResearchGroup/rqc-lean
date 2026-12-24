import PathGap.Qubit.CliffordBound
import PathGap.Qubit.Criterion

/-!
# Three qubits: the bound `1 / 2` for the product of the two Haar layers

This is the case `n = 3` of Z. Dong and X. Fan, arXiv:2609.40164. Let `S : PauliSystem 3 V` satisfy the Clifford bound
with the constant `2 / 5`, and let `J` be a symmetric involution that exchanges the two layers (in the application,
the exchange of the sites `0` and `2`). The products `⟨y₀, y₁⟩` for vectors of the two completed Haar layers are the
values `⟨x, J y⟩` for `x`, `y` in the completed Haar layer `0`, so it suffices to show `|⟨y, J y⟩| ≤ ‖y‖² / 2` for `y`
in that layer and orthogonal to `haarAll`.

Write `y = Π y + y'` with the projection `Π` onto `cliffAll`, and `t = ‖Π y‖`. Then `J Π y = Π y`, and the Clifford
bound gives `|⟨y', J y'⟩| ≤ (2 / 5) ‖y'‖²`. This proves the lower bound, and the upper bound for `t = 0`. For `t ≠ 0`
let `u ∈ cliffAll` with `H u = Π y / t`. Two functions `threePlus` and `threeMinus` of labels give orthogonal vectors
`T u threePlus` and `T u threeMinus` with the product `-t` with `y'`. The first one is an eigenvector of `P₀ J` for the
eigenvalue `-2 / 5`. Their norms are the eigenvalues of the Gram matrix of the vectors `F p u`, which are bounded by
means of `H² ≥ 5 H`.

## Main results

* `norm_inner_le_of_quadratic`: a bound for the quadratic form of a symmetric operator on a subspace is a bound for
  its sesquilinear form;
* `PauliSystem.H_sq_ge_five`: `‖H x‖² ≥ 5 ⟨x, H x⟩` for three sites;
* **`haarBound_three`**: `HaarBound (1 / 2)` for a `PauliSystem 3 V` with `CliffordBound (2 / 5)` and a reversal;
* **`brickworkBound_three_half`**: `‖E_even E_odd - G‖ ≤ 1 / 2` for three qubits and every `t`.
-/

open Matrix Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit

/-! ## Two functions of labels -/

/-- The integer function with the values `a`, `b`, `-1` on the nonzero labels that are supported on the sites `0, 1`,
supported on the site `2`, and all others, and `0` at the label `0`. -/
def threeFun (a b : ℤ) (p : PauliLabel 3) : ℤ :=
  if p 0 = 0 ∧ p 1 = 0 then (if p 2 = 0 then 0 else b) else if p 2 = 0 then a else -1

/-- The values `6`, `-15`, `-1`: an eigenfunction of the Fourier transform for the eigenvalue `-1`. -/
def threePlus (p : PauliLabel 3) : ℝ := threeFun 6 (-15) p

/-- The values `2`, `5`, `-1`: an eigenfunction of the Fourier transform for the eigenvalue `1`. -/
def threeMinus (p : PauliLabel 3) : ℝ := threeFun 2 5 p

theorem threeFun_zero (a b : ℤ) : threeFun a b 0 = 0 := by simp [threeFun]

theorem threePlus_zero : threePlus 0 = 0 := by rw [threePlus, threeFun_zero, Int.cast_zero]

theorem threeMinus_zero : threeMinus 0 = 0 := by rw [threeMinus, threeFun_zero, Int.cast_zero]

theorem sum_threePlus : ∑ p, threePlus p = 0 := by
  have h : ∑ p, threeFun 6 (-15) p = 0 := by decide +kernel
  simp only [threePlus]
  exact_mod_cast h

theorem sum_threeMinus : ∑ p, threeMinus p = 0 := by
  have h : ∑ p, threeFun 2 5 p = 0 := by decide +kernel
  simp only [threeMinus]
  exact_mod_cast h

theorem threePlus_dot_self : threePlus ⬝ᵥ threePlus = 1260 := by
  have h : ∑ p, threeFun 6 (-15) p * threeFun 6 (-15) p = 1260 := by decide +kernel
  simp only [dotProduct, threePlus]
  exact_mod_cast h

theorem threeMinus_dot_self : threeMinus ⬝ᵥ threeMinus = 180 := by
  have h : ∑ p, threeFun 2 5 p * threeFun 2 5 p = 180 := by decide +kernel
  simp only [dotProduct, threeMinus]
  exact_mod_cast h

theorem threePlus_dot_threeMinus : threePlus ⬝ᵥ threeMinus = 0 := by
  have h : ∑ p, threeFun 6 (-15) p * threeFun 2 5 p = 0 := by decide +kernel
  simp only [dotProduct, threePlus, threeMinus]
  exact_mod_cast h

theorem fourier_threePlus : fourier threePlus = -threePlus := by
  have h : ∀ p : PauliLabel 3, ∑ q, (if sympl p q = 0 then 1 else -1) * threeFun 6 (-15) q
      = -8 * threeFun 6 (-15) p := by decide +kernel
  funext p
  have h1 : (∑ q, (if sympl p q = 0 then (1 : ℝ) else -1) * (threeFun 6 (-15) q : ℝ))
      = -8 * (threeFun 6 (-15) p : ℝ) := by exact_mod_cast h p
  simp only [fourier, sgn, threePlus, Pi.neg_apply]
  rw [h1]
  ring

theorem fourier_threeMinus : fourier threeMinus = threeMinus := by
  have h : ∀ p : PauliLabel 3, ∑ q, (if sympl p q = 0 then 1 else -1) * threeFun 2 5 q
      = 8 * threeFun 2 5 p := by decide +kernel
  funext p
  have h1 : (∑ q, (if sympl p q = 0 then (1 : ℝ) else -1) * (threeFun 2 5 q : ℝ))
      = 8 * (threeFun 2 5 p : ℝ) := by exact_mod_cast h p
  simp only [fourier, sgn, threeMinus]
  rw [h1]
  ring

/-- For three sites the layer `0` has the single edge `(0, 1)`. -/
theorem layerAvg_zero_three (f : PauliLabel 3 → ℝ) : layerAvg 0 f = edgeAvg 0 f := by
  have h : ((List.finRange (3 - 1)).filter fun i => i.1 % 2 = 0) = [0] := by decide
  rw [layerAvg, h]
  rfl

theorem layerAvg_threeFun (a b : ℤ) :
    layerAvg 0 (fun p => (threeFun a b p : ℝ)) = fun p => (threeFun a b p : ℝ) := by
  have h2 : ∀ (p : PauliLabel 3) (w : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)), w ≠ 0 →
      ¬ (setEdge (n := 3) 0 p w 0 = 0 ∧ setEdge (n := 3) 0 p w 1 = 0) ∧ setEdge (n := 3) 0 p w 2 = p 2 := by
    decide +kernel
  rw [layerAvg_zero_three]
  funext p
  rw [edgeAvg]
  split_ifs with h
  · rfl
  · have h' : ¬ (p 0 = 0 ∧ p 1 = 0) := h
    have e : ∀ w : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2),
        (if w = 0 then (0 : ℝ) else (threeFun a b (setEdge 0 p w) : ℝ))
          = if w = 0 then 0 else (threeFun a b p : ℝ) := fun w => by
      split_ifs with hw
      · rfl
      · obtain ⟨h3, h4⟩ := h2 p w hw
        rw [threeFun, threeFun, ite_eq_right h3, ite_eq_right h', h4]
    rw [Finset.sum_congr rfl fun w _ => e w, sum_edgeLabel_const]
    ring

/-- The average over the edge `(0, 1)` maps the reversal of `threePlus` to `-(2 / 5) threePlus`. -/
theorem layerAvg_threePlus_rev :
    layerAvg 0 (fun p => threePlus (revLabel p)) = (-(2 / 5) : ℝ) • threePlus := by
  have h1 : ∀ p : PauliLabel 3, p 0 = 0 ∧ p 1 = 0 →
      5 * threeFun 6 (-15) (revLabel p) = -2 * threeFun 6 (-15) p := by decide +kernel
  have h2 : ∀ p : PauliLabel 3, ¬ (p 0 = 0 ∧ p 1 = 0) →
      (∑ w : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2),
        if w = 0 then 0 else threeFun 6 (-15) (revLabel (setEdge (n := 3) 0 p w)))
        = -6 * threeFun 6 (-15) p := by decide +kernel
  rw [layerAvg_zero_three]
  funext p
  simp only [edgeAvg, threePlus, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · have h3 : (5 : ℝ) * (threeFun 6 (-15) (revLabel p) : ℝ) = -2 * (threeFun 6 (-15) p : ℝ) := by
      exact_mod_cast h1 p h
    linarith only [h3]
  · have h3 : (∑ w : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2),
        if w = 0 then (0 : ℝ) else (threeFun 6 (-15) (revLabel (setEdge (n := 3) 0 p w)) : ℝ))
        = -6 * (threeFun 6 (-15) p : ℝ) := by exact_mod_cast h2 p h
    rw [h3]
    ring

/-! ## Labels of three sites -/

theorem eq_two_of_isIdle {k : Fin 3} (h : IsIdle 0 k) : k = 2 := by
  have h1 := h 0 rfl
  have h2 : k ≠ 0 := h1.1
  have h3 : k ≠ 1 := h1.2
  revert h2 h3
  clear h h1
  revert k
  decide

theorem isIdle_two : IsIdle (n := 3) 0 2 := by
  unfold IsIdle
  decide

theorem isIdle_zero : IsIdle (n := 3) 1 0 := by
  unfold IsIdle
  decide

/-- The exchange of the sites `0` and `2` maps the blocks of the completed layer `0` to those of the layer `1`. -/
theorem OnBlock.revLabel_three {p : PauliLabel 3} (h : OnBlock 0 p) : OnBlock 1 (revLabel p) := by
  rcases h with h | ⟨k, hk, h⟩
  · exact Or.inl (onLayer_revLabel_three.2 h)
  · obtain rfl := eq_two_of_isIdle hk
    refine Or.inr ⟨0, isIdle_zero, fun j hj => h j.rev fun h1 => hj ?_⟩
    rw [← Fin.rev_rev j, h1]
    rfl

/-- The function `threeFun a b` has the value `-1` outside the blocks of the completed layer `0`. -/
theorem threeFun_of_not_onBlock (a b : ℤ) {p : PauliLabel 3} (h : ¬ OnBlock 0 p) : threeFun a b p = -1 := by
  have h1 : ¬ (p 0 = 0 ∧ p 1 = 0) := fun h1 => h (Or.inr ⟨2, isIdle_two, fun j hj => by
    fin_cases j
    · exact h1.1
    · exact h1.2
    · exact absurd rfl hj⟩)
  have h2 : p 2 ≠ 0 := fun h2 => h (Or.inl ⟨0, rfl, fun j h3 h4 => by
    fin_cases j
    · exact absurd rfl h3
    · exact absurd rfl h4
    · exact h2⟩)
  rw [threeFun, ite_eq_right h1, ite_eq_right h2]

/-! ## A symmetric operator on a subspace -/

section Quadratic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A bound `|⟨y, J y⟩| ≤ c ‖y‖²` for a symmetric operator `J` and all `y ∈ W` gives `|⟨x, J y⟩| ≤ c ‖x‖ ‖y‖` for
`x, y ∈ W`. -/
theorem norm_inner_le_of_quadratic {W : Submodule ℂ V} {J : V →ₗ[ℂ] V} (hJ : J.IsSymmetric) {c : ℝ}
    (h : ∀ y ∈ W, |(inner ℂ y (J y)).re| ≤ c * ‖y‖ ^ 2) {x y : V} (hx : x ∈ W) (hy : y ∈ W) :
    ‖inner ℂ x (J y)‖ ≤ c * ‖x‖ * ‖y‖ := by
  -- the real part, for vectors of `W`
  have key : ∀ a ∈ W, ∀ b ∈ W, 2 * (inner ℂ a (J b)).re ≤ c * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    intro a ha b hb
    have h1 := (abs_le.1 (h _ (add_mem ha hb))).2
    have h2 := (abs_le.1 (h _ (sub_mem ha hb))).1
    have h3 : (inner ℂ b (J a)).re = (inner ℂ a (J b)).re := by
      rw [← hJ, ← inner_conj_symm, Complex.conj_re]
    have h4 := parallelogram_law_with_norm ℂ a b
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, Complex.add_re,
      Complex.sub_re, h3] at h1 h2
    have h5 : c * ‖a + b‖ ^ 2 + c * ‖a - b‖ ^ 2 = 2 * (c * (‖a‖ ^ 2 + ‖b‖ ^ 2)) := by linear_combination c * h4
    linarith only [h1, h2, h5]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hx1 := norm_pos_iff.2 hx0
  have hy1 := norm_pos_iff.2 hy0
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = inner ℂ x (J y) := ⟨_, rfl⟩
  rw [← hz]
  rcases eq_or_ne z 0 with h0 | h0
  · have h1 := (abs_nonneg _).trans (h x hx)
    have hc : 0 ≤ c := nonneg_of_mul_nonneg_left h1 (by positivity)
    rw [h0, norm_zero]
    positivity
  have hz1 := norm_pos_iff.2 h0
  -- the phase of the inner product and the two norms are moved into the vectors
  have h1 := key (((‖y‖ : ℝ) : ℂ) • z • x) (W.smul_mem _ (W.smul_mem _ hx)) (((‖x‖ * ‖z‖ : ℝ) : ℂ) • y)
    (W.smul_mem _ hy)
  have e : (inner ℂ (((‖y‖ : ℝ) : ℂ) • z • x) (J (((‖x‖ * ‖z‖ : ℝ) : ℂ) • y))).re = ‖x‖ * ‖y‖ * ‖z‖ ^ 3 := by
    rw [map_smul, inner_smul_left, inner_smul_left, inner_smul_right, ← hz, Complex.conj_ofReal]
    have e1 : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e2 : ((‖y‖ : ℝ) : ℂ) * ((starRingEnd ℂ) z * (((‖x‖ * ‖z‖ : ℝ) : ℂ) * z))
        = ((‖x‖ * ‖y‖ * ‖z‖ ^ 3 : ℝ) : ℂ) := by
      rw [mul_left_comm ((starRingEnd ℂ) z), e1]
      push_cast
      ring
    rw [e2, Complex.ofReal_re]
  rw [e, norm_smul, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hy1.le,
    Real.norm_of_nonneg (by positivity)] at h1
  have h2 : 0 < 2 * (‖x‖ * ‖y‖ * ‖z‖ ^ 2) := by positivity
  refine le_of_mul_le_mul_left ?_ h2
  linarith only [h1]

end Quadratic

/-! ## The Pauli defect for three sites -/

namespace PauliSystem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `⟨F p x, F q x⟩ ≥ 0` for commuting labels. -/
theorem re_inner_F_F_nonneg {n : ℕ} (S : PauliSystem n V) {p q : PauliLabel n} (h : sympl p q = 0) (x : V) :
    0 ≤ (inner ℂ (S.F p x) (S.F q x)).re := by
  have h1 : inner ℂ (S.F p x) (S.F q x) = inner ℂ (S.F q (S.F p x)) (S.F q (S.F p x)) := by
    rw [S.F_symm q, S.F_idem, ← S.comm p q h, ← S.F_symm p, S.F_idem]
  rw [h1]
  exact inner_self_nonneg (𝕜 := ℂ)

/-- `‖H x‖² ≥ 5 ⟨x, H x⟩` for three sites. -/
theorem H_sq_ge_five (S : PauliSystem 3 V) (x : V) : 5 * (inner ℂ x (S.H x)).re ≤ ‖S.H x‖ ^ 2 := by
  have h := S.anticomm_sum_ge x
  have h1 : ‖S.H x‖ ^ 2 = ∑ p, ∑ q, (inner ℂ (S.F p x) (S.F q x)).re := by
    have h2 : (inner ℂ (S.H x) (S.H x)).re = ‖S.H x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← h2, H_apply, sum_inner, Complex.re_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [inner_sum, Complex.re_sum]
  have h3 : ∑ p, ‖S.F p x‖ ^ 2 = ∑ p, ∑ q, if p = q then ‖S.F p x‖ ^ 2 else 0 := by simp
  have h4 : (∑ p, ∑ q, if p = q then ‖S.F p x‖ ^ 2 else 0)
      + (∑ p, ∑ q, if sympl p q = 1 then (inner ℂ (S.F p x) (S.F q x)).re else 0)
      ≤ ∑ p, ∑ q, (inner ℂ (S.F p x) (S.F q x)).re := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    rcases eq_or_ne p q with rfl | hpq
    · have h5 : (inner ℂ (S.F p x) (S.F p x)).re = ‖S.F p x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [h5]
      simp
    · rw [ite_eq_right hpq, zero_add]
      rcases zmod_two_cases (sympl p q) with h5 | h5
      · rw [h5]
        simpa using S.re_inner_F_F_nonneg h5 x
      · rw [ite_eq_left h5]
  rw [← h3, ← h1, ← S.inner_H_self] at h4
  norm_num at h
  linarith only [h, h4]

/-- A symmetry `J` of the system that fixes `u` maps `T u f` to `T u` of the reversed function. -/
theorem map_T_rev {n : ℕ} (S : PauliSystem n V) {J : V →ₗ[ℂ] V}
    (hJF : ∀ p x, J (S.F p x) = S.F (revLabel p) (J x)) {u : V} (hu : J u = u) (f : PauliLabel n → ℝ) :
    J (S.T u f) = S.T u fun p => f (revLabel p) := by
  rw [T, T, map_sum]
  refine Finset.sum_nbij' revLabel revLabel (by simp) (by simp) (fun p _ => revLabel_revLabel p)
    (fun p _ => revLabel_revLabel p) fun p _ => ?_
  rw [map_smul, hJF, hu, revLabel_revLabel]

/-! ## The bound -/

/-- The elimination at the end of the proof: the bounds for the eigenvalues `r` and `s` of the Gram matrix give
`9 / (1260 r) + 1 / (180 s) ≥ 5`. -/
theorem five_le_of_gram {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h1 : 27 * r + 35 * s ≤ 58 / 315) (h2 : s ≤ 1 / 630) :
    5 ≤ 9 / (1260 * r) + 1 / (180 * s) := by
  rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  have h3 : 27 * (r + 7 * s) ≤ 3 / 7 := by linarith only [h1, h2]
  have h4 : r + 7 * s ≤ 1 / 63 := by linarith only [h3]
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1260 * r + 1620 * s by positivity)
  linarith only [h5, sq_nonneg (r - 3 * s)]

variable [FiniteDimensional ℂ V]

/-- The bound for the quadratic form of the reversal on the completed Haar layer `0`. -/
theorem abs_re_inner_reversal_le (S : PauliSystem 3 V) (hC : S.CliffordBound (2 / 5)) {J : V →ₗ[ℂ] V}
    (hJ : ∀ x, J (J x) = x) (hJs : J.IsSymmetric) (hJF : ∀ p x, J (S.F p x) = S.F (revLabel p) (J x))
    (hJC : ∀ x ∈ S.cliffAll, J x = x) (hJ0 : ∀ x, x ∈ S.cliffFix 0 ↔ J x ∈ S.cliffFix 1) {y : V}
    (hy : y ∈ S.haarFixOn {p | OnBlock 0 p}) (hG : fixProj S.haarAll y = 0) :
    |(inner ℂ y (J y)).re| ≤ 1 / 2 * ‖y‖ ^ 2 := by
  have hn2 : 2 ≤ 3 := by norm_num
  have hJn : ∀ x, ‖J x‖ = ‖x‖ := fun x => by
    have h : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hJs, hJ]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  -- the Clifford bound for one vector
  have hB : ∀ w ∈ S.cliffFix 0, fixProj S.cliffAll w = 0 → |(inner ℂ w (J w)).re| ≤ 2 / 5 * ‖w‖ ^ 2 := by
    intro w hw hwP
    have h := CliffordBound.inner_le hC hw ((hJ0 w).1 hw) hwP
    rw [hJn] at h
    calc _ ≤ ‖inner ℂ w (J w)‖ := Complex.abs_re_le_norm _
      _ ≤ _ := h
      _ = _ := by ring
  have hy0 : y ∈ S.cliffFix 0 := S.haarFix_le_cliffFix 0 (S.haarFixOn_onBlock_le 0 hy)
  obtain ⟨v, hv⟩ : ∃ v, v = fixProj S.cliffAll y := ⟨_, rfl⟩
  have hvm : v ∈ S.cliffAll := hv ▸ fixProj_mem _ y
  obtain ⟨t, ht⟩ : ∃ t, t = ‖v‖ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = y - v := ⟨_, rfl⟩
  have hz0 : z ∈ S.cliffFix 0 := hz ▸ sub_mem hy0 (S.cliffAll_le_cliffFix (by omega) hvm)
  have hzP : fixProj S.cliffAll z = 0 := by rw [hz, map_sub, ← hv, fixProj_eq_self_iff.2 hvm, sub_self]
  have hyz : y = v + z := by rw [hz, add_sub_cancel]
  have hvz : inner ℂ v z = 0 := fixProj_eq_zero_iff.1 hzP v hvm
  have hzv : inner ℂ z v = 0 := by rw [← inner_conj_symm, hvz, map_zero]
  have hvv : (inner ℂ v v).re = t ^ 2 := by rw [ht]; exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  -- the orthogonal decomposition `y = v + z`
  have hyn : ‖y‖ ^ 2 = t ^ 2 + ‖z‖ ^ 2 := by
    have h : ‖z‖ ^ 2 = ‖y‖ ^ 2 - t ^ 2 := by
      rw [hz, ht, hv]
      exact symProj_norm_sq_sub (fixProj_isSymmetricProjection _) y
    linarith only [h]
  have hyJ : (inner ℂ y (J y)).re = t ^ 2 + (inner ℂ z (J z)).re := by
    rw [hyz, map_add, hJC v hvm, inner_add_left, inner_add_right, inner_add_right, ← hJs v z, hJC v hvm, hvz, hzv,
      add_zero, zero_add, Complex.add_re, hvv]
  have hz1 := abs_le.1 (hB z hz0 hzP)
  rw [hyJ, hyn, abs_le]
  refine ⟨by linarith only [hz1.1, sq_nonneg t, sq_nonneg ‖z‖], ?_⟩
  rcases eq_or_ne t 0 with ht1 | ht1
  · rw [ht1]
    linarith only [hz1.2, sq_nonneg ‖z‖]
  have ht0 : 0 < t := lt_of_le_of_ne (ht ▸ norm_nonneg v) ht1.symm
  -- the vector `u`
  obtain ⟨u, hu, hHu⟩ := S.exists_preimage (v := ((t⁻¹ : ℝ) : ℂ) • v) (S.cliffAll.smul_mem _ hvm) fun w hw => by
    rw [inner_smul_right, hv, inner_fixProj_right (S.haarAll_le_cliffAll hw), fixProj_eq_zero_iff.1 hG w hw, mul_zero]
  have hHn : ‖S.H u‖ = 1 := by
    rw [hHu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), ← ht, inv_mul_cancel₀ ht0.ne']
  obtain ⟨m₀, m₁, m₂, hm⟩ := S.exists_orbitValues hn2 hu
  have hu0 := S.cliffAll_le_cliffFix (ℓ := 0) (by omega) hu
  -- the products of `T u (threeFun a b)` with `z`
  have hT : ∀ a b : ℤ, ∑ p, (threeFun a b p : ℝ) = 0 →
      (inner ℂ (S.T u fun p => (threeFun a b p : ℝ)) z).re = -t := by
    intro a b hab
    have h1 : inner ℂ (S.T u fun p => (threeFun a b p : ℝ)) y = -inner ℂ (S.H u) y := by
      rw [S.inner_T_left, H_apply, sum_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : OnBlock 0 p
      · rw [S.inner_F_eq_zero hy hp, mul_zero, neg_zero]
      · rw [threeFun_of_not_onBlock a b hp]
        push_cast
        ring
    have h2 : inner ℂ (S.T u fun p => (threeFun a b p : ℝ)) v = 0 := by
      rw [← inner_fixProj_left hvm, S.fixProj_cliffAll_T_eq_zero hn2 hu (by simp [threeFun_zero]) hab,
        inner_zero_left]
    rw [hz, inner_sub_right, h1, h2, sub_zero, hHu, inner_smul_left, Complex.conj_ofReal, Complex.neg_re,
      Complex.re_ofReal_mul, ← inner_fixProj_right hvm y, ← hv, hvv]
    field_simp
  obtain ⟨e, he⟩ : ∃ e, e = S.T u threePlus := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = S.T u threeMinus := ⟨_, rfl⟩
  have hez : (inner ℂ e z).re = -t := he ▸ hT 6 (-15) sum_threePlus
  have hgz : (inner ℂ g z).re = -t := hg ▸ hT 2 5 sum_threeMinus
  have hen : ‖e‖ ^ 2 = 1260 * gramPlus 3 m₀ m₁ m₂ := by
    rw [he, norm_sq_T hm threePlus_zero sum_threePlus, fourier_threePlus, dotProduct_neg, threePlus_dot_self, gramPlus]
    ring
  have hgn : ‖g‖ ^ 2 = 180 * gramMinus 3 m₀ m₁ m₂ := by
    rw [hg, norm_sq_T hm threeMinus_zero sum_threeMinus, fourier_threeMinus, threeMinus_dot_self, gramMinus]
    ring
  have heg : inner ℂ e g = 0 := by
    rw [he, hg, inner_T_T hm threePlus_zero threeMinus_zero, sum_anticomm_eq_fourier sum_threePlus,
      fourier_threeMinus, threePlus_dot_threeMinus, sum_threePlus,
      show ∑ p, threePlus p * threeMinus p = threePlus ⬝ᵥ threeMinus from rfl, threePlus_dot_threeMinus]
    simp
  have he0 : e ∈ S.cliffFix 0 := by
    have h : layerAvg 0 threePlus = threePlus := layerAvg_threeFun 6 (-15)
    rw [← fixProj_eq_self_iff, he, ← S.T_layerAvg hu0, h]
  have heP : fixProj S.cliffAll e = 0 := by
    rw [he, S.fixProj_cliffAll_T_eq_zero hn2 hu threePlus_zero sum_threePlus]
  have heJ : fixProj (S.cliffFix 0) (J e) = ((-(2 / 5) : ℝ) : ℂ) • e := by
    rw [he, S.map_T_rev hJF (hJC u hu), ← S.T_layerAvg hu0, layerAvg_threePlus_rev, T_smul]
  -- the eigenvalues of the Gram matrix are positive
  have hpos : ∀ {x : V} {b : ℝ}, (inner ℂ x z).re = -t → ‖x‖ ^ 2 = b → 0 < b := by
    intro x b hx hb
    rw [← hb]
    refine pow_pos (norm_pos_iff.2 ?_) 2
    rintro rfl
    rw [inner_zero_left, Complex.zero_re] at hx
    linarith only [hx, ht0]
  have hr : 0 < gramPlus 3 m₀ m₁ m₂ := by linarith only [hpos hez hen]
  have hs : 0 < gramMinus 3 m₀ m₁ m₂ := by linarith only [hpos hgz hgn]
  have hm0 : 63 * m₀ ≤ 1 / 5 := by
    have h := S.H_sq_ge_five u
    rw [re_inner_H_eq hm, hHn, numLabels] at h
    norm_num at h
    linarith only [h]
  have h5 := five_le_of_gram hr hs (by linarith only [trace_eq_three hm hHn, hm0]) (gramMinus_le_three hm hHn)
  obtain ⟨a, ha⟩ : ∃ a, a = 1260 * gramPlus 3 m₀ m₁ m₂ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 180 * gramMinus 3 m₀ m₁ m₂ := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith only [ha, hr]
  have hb0 : 0 < b := by linarith only [hb, hs]
  rw [← ha] at hen h5
  rw [← hb] at hgn h5
  -- the vector `w = z - (-t / a) e`, orthogonal to `e`
  obtain ⟨w, hw⟩ : ∃ w, w = z - ((-t / a : ℝ) : ℂ) • e := ⟨_, rfl⟩
  have hw0 : w ∈ S.cliffFix 0 := hw ▸ sub_mem hz0 (Submodule.smul_mem _ _ he0)
  have hwP : fixProj S.cliffAll w = 0 := by rw [hw, map_sub, map_smul, hzP, heP, smul_zero, sub_zero]
  have hwn : ‖w‖ ^ 2 = ‖z‖ ^ 2 - t ^ 2 / a := by
    rw [hw, norm_sub_real_smul_sq, hez, hen]
    field_simp
    ring
  have h1 : (inner ℂ e (J z)).re = 2 / 5 * t := by
    rw [← hJs, ← inner_fixProj_left hz0, heJ, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hez]
    ring
  have h2 : (inner ℂ z (J e)).re = 2 / 5 * t := by rw [← hJs, ← inner_conj_symm, Complex.conj_re, h1]
  have h3 : (inner ℂ e (J e)).re = -(2 / 5) * a := by
    have h : (inner ℂ e e).re = ‖e‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← hJs, ← inner_fixProj_left he0, heJ, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, h, hen]
  have hwJ : (inner ℂ w (J w)).re = (inner ℂ z (J z)).re + 2 / 5 * (t ^ 2 / a) := by
    rw [hw, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, Complex.conj_ofReal, Complex.sub_re, Complex.sub_re, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h1, h2, h3]
    field_simp
    ring
  have hw1 := (abs_le.1 (hB w hw0 hwP)).2
  rw [hwJ, hwn] at hw1
  -- Bessel's inequality for `e` and `g`
  have hgw : (inner ℂ g w).re = -t := by
    have h : inner ℂ g e = 0 := by rw [← inner_conj_symm, heg, map_zero]
    rw [hw, inner_sub_right, inner_smul_right, h, mul_zero, sub_zero, hgz]
  have hbes : t ^ 2 / b ≤ ‖w‖ ^ 2 := by
    have h := sq_nonneg ‖w - ((-t / b : ℝ) : ℂ) • g‖
    rw [norm_sub_real_smul_sq, hgw, hgn] at h
    have h' : ‖w‖ ^ 2 - 2 * (-t / b) * -t + (-t / b) ^ 2 * b = ‖w‖ ^ 2 - t ^ 2 / b := by
      field_simp
      ring
    linarith only [h, h']
  rw [hwn] at hbes
  have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg t)
  have h7 : t ^ 2 * (9 / a + 1 / b) = 9 * (t ^ 2 / a) + t ^ 2 / b := by ring
  rw [h7] at h6
  linarith only [hw1, hbes, h6]

end PauliSystem

/-! ## Main results -/

/-- **The bound `1 / 2` for three sites.** Let `S` be a Pauli system on three sites with the Clifford bound `2 / 5`, and
`J` a symmetric involution that reverses the labels, exchanges the two Clifford layers and fixes `cliffAll`. Then the
projections onto the vectors fixed by the Haar layers satisfy `‖Q₁ Q₀ - G‖ ≤ 1 / 2`. -/
theorem haarBound_three {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (S : PauliSystem 3 V) (hC : S.CliffordBound (2 / 5)) (J : V →ₗ[ℂ] V) (hJ : ∀ x, J (J x) = x)
    (hJs : J.IsSymmetric) (hJF : ∀ p x, J (S.F p x) = S.F (revLabel p) (J x)) (hJC : ∀ x ∈ S.cliffAll, J x = x)
    (hJ0 : ∀ x, x ∈ S.cliffFix 0 ↔ J x ∈ S.cliffFix 1) : S.HaarBound (1 / 2) := by
  refine S.haarBound_of_inner_le (by norm_num) (by norm_num) fun y₀ h0 y₁ h1 hG0 hG1 => ?_
  have hJ1 : J y₁ ∈ S.haarFixOn {p | OnBlock 0 p} := fun p hp => by
    rw [← revLabel_revLabel p, ← hJF, h1 _ (OnBlock.revLabel_three hp), map_zero]
  have hJG : fixProj S.haarAll (J y₁) = 0 := fixProj_eq_zero_iff.2 fun w hw => by
    rw [← hJs, hJC w (S.haarAll_le_cliffAll hw), fixProj_eq_zero_iff.1 hG1 w hw]
  have hJn : ‖J y₁‖ = ‖y₁‖ := by
    have h : ‖J y₁‖ ^ 2 = ‖y₁‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hJs, hJ]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have h := norm_inner_le_of_quadratic (W := S.haarFixOn {p | OnBlock 0 p} ⊓ LinearMap.ker (fixProj S.haarAll)) hJs
    (fun y hy => S.abs_re_inner_reversal_le hC hJ hJs hJF hJC hJ0 hy.1 hy.2) (x := y₀) (y := J y₁) ⟨h0, hG0⟩ ⟨hJ1, hJG⟩
  rwa [hJ, hJn] at h

/-- **Three qubits** (arXiv:2609.40164, the case `n = 3`): `‖E_even E_odd - G‖ ≤ 1 / 2` for every `t`. -/
theorem brickworkBound_three_half (t : ℕ) : BrickworkBound 2 t 3 (1 / 2) := by
  have hC := opSystem_cliffordBound (n := 3) (by norm_num) t
  have hc : 4 / 5 * Real.cos (Real.pi / (3 : ℕ)) = 2 / 5 := by
    rw [Nat.cast_ofNat, Real.cos_pi_div_three]
    norm_num
  rw [hc] at hC
  exact (brickworkBound_iff_haarBound (by norm_num) (by norm_num)).2
    (haarBound_three (opSystem 3 t) hC (revE 3 t) revE_revE revE_isSymmetric revE_F
      (fun _ hx => revE_of_mem_cliffAll hx) fun _ => mem_cliffFix_zero_iff_revE)

end PathGap.Qubit

end

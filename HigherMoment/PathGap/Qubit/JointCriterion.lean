import PathGap.Qubit.CliffordBound
import PathGap.Qubit.Criterion

/-!
# The bound for the Haar layers from the joint form of the two layers

Let `S : PauliSystem n V` with `n ≥ 4`, and suppose that the projections onto the vectors fixed by the Clifford layers
satisfy `‖P₁ P₀ - Π‖ ≤ c`, and that the averages over the Clifford layers on functions of labels satisfy the same bound
(`LabelGap n c`). `JointForm n c R S` is a quadratic inequality for pairs of functions of labels, in which `R` and `S`
are upper bounds for the two nonconstant eigenvalues `r = gramPlus` and `s = gramMinus` of the Gram matrix of the
vectors `F p u`. This file proves `‖Q₁ Q₀ - G‖ ≤ c` for the projections onto the vectors fixed by the Haar layers if
`JointForm n c R S` holds for finitely many pairs `(R, S)` such that all possible `(r, s)` lie below one of them. This
is the argument of Section 6 of Z. Dong and X. Fan, arXiv:2609.40164, for both layers at once.

Let `B (a, b) = c ‖a‖² + c ‖b‖² - 2 re ⟨a, b⟩`, and let `y₀`, `y₁` be vectors of the two completed Haar layers that are
orthogonal to `haarAll`. It suffices to show `B (y₀, y₁) ≥ 0`. Let `u ∈ cliffAll` be a vector for which `H u` is the
unit vector in the direction of `Π (y₀ + y₁)`, and `X_ℓ p = ⟨F p u, y_ℓ⟩`. The inequality `B ≥ 0` for the vectors
`y_ℓ - Π y_ℓ - T u f_ℓ`, where `f_ℓ` is a combination of `centered X_ℓ` and its Fourier transform, bounds
`B (y₀ - Π y₀, y₁ - Π y₁)` from below by the terms of `JointForm` with `1 / (2 R)` and `1 / (2 S)`.

## Main results

* `AdmissiblePair n r s`: `r, s ≥ 0` and the inequality of `PauliSystem.trace_bound`;
* `PairCover n L`: every admissible pair `(r, s)` satisfies `r ≤ R` and `s ≤ S` for some `(R, S)` in the list `L`;
* **`haarBound_of_jointForm`**: the bound `c` for the Haar layers from `JointForm n c R S` for all `(R, S) ∈ L`;
* `plusBound n`, `minusBound n`: the largest `r` and the largest `s` of an admissible pair;
* `pairCover_single`: the list with the one pair `(plusBound n, plusBound n)`;
* `pairCover_split`: the two pairs `(θ plusBound n, minusBound n)` and `(plusBound n, (1 - θ) minusBound n)`;
* **`haarBound_seven`**, **`haarBound_eight`**: the criterion for `n = 7`, with two pairs and `θ = 5 / 8`, and for
  `n = 8`, with one pair; `opSystem_haarBound_seven`, `opSystem_haarBound_eight` for the operators on `t` copies and
  `c = (4 / 5) cos (π / n)`.
-/

open Matrix Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit

variable {n : ℕ}

/-! ## Admissible pairs of eigenvalues -/

/-- The conditions on the two nonconstant eigenvalues `r = gramPlus` and `s = gramMinus` of the Gram matrix of the
vectors `F p u`, for `‖H u‖ = 1`: they are nonnegative and satisfy the inequality of `PauliSystem.trace_bound`. -/
def AdmissiblePair (n : ℕ) (r s : ℝ) : Prop :=
  0 ≤ r ∧ 0 ≤ s ∧ ((2 : ℝ) ^ n + 1) * (2 ^ n - 2) / 2 * r
    + (2 ^ n + 8) / (2 ^ n - 8) * ((2 ^ n - 1) * (2 ^ n + 2) / 2 * s) ≤ 7 * 2 ^ n / (numLabels n * (2 ^ n - 8))

/-- Every admissible pair `(r, s)` satisfies `r ≤ R` and `s ≤ S` for some `(R, S)` in the list `L`. -/
def PairCover (n : ℕ) (L : List (ℝ × ℝ)) : Prop :=
  ∀ r s, AdmissiblePair n r s → ∃ P ∈ L, r ≤ P.1 ∧ s ≤ P.2

/-- The largest `r` of an admissible pair `(r, s)`. It is equal to `certConst n / N²`: see `certConst_div`. -/
def plusBound (n : ℕ) : ℝ := 7 * 2 ^ n / (numLabels n * (2 ^ n - 8)) / (((2 : ℝ) ^ n + 1) * (2 ^ n - 2) / 2)

/-- The largest `s` of an admissible pair `(r, s)`. -/
def minusBound (n : ℕ) : ℝ := 7 * 2 ^ n / (numLabels n * (2 ^ n + 8)) / (((2 : ℝ) ^ n - 1) * (2 ^ n + 2) / 2)

theorem plusBound_pos (hn : 4 ≤ n) : 0 < plusBound n := by
  have hd : (2 : ℝ) ^ 4 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hN := numLabels_pos (n := n) (by omega)
  rw [plusBound]
  generalize (2 : ℝ) ^ n = d at *
  exact div_pos (div_pos (by linarith) (mul_pos hN (by linarith)))
    (div_pos (mul_pos (by linarith) (by linarith)) two_pos)

theorem minusBound_pos (hn : 4 ≤ n) : 0 < minusBound n := by
  have hd : (2 : ℝ) ^ 4 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hN := numLabels_pos (n := n) (by omega)
  rw [minusBound]
  generalize (2 : ℝ) ^ n = d at *
  exact div_pos (div_pos (by linarith) (mul_pos hN (by linarith)))
    (div_pos (mul_pos (by linarith) (by linarith)) two_pos)

/-- An admissible pair satisfies `r / plusBound n + s / minusBound n ≤ 1`. -/
theorem AdmissiblePair.div_add_div_le (hn : 4 ≤ n) {r s : ℝ} (h : AdmissiblePair n r s) :
    r / plusBound n + s / minusBound n ≤ 1 := by
  obtain ⟨-, -, h⟩ := h
  have hd : (2 : ℝ) ^ 4 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hN := numLabels_pos (n := n) (by omega)
  rw [plusBound, minusBound]
  generalize (2 : ℝ) ^ n = d at *
  generalize numLabels n = N at *
  have h8 : 0 < d - 8 := by linarith
  have h2 : 0 < d - 2 := by linarith
  have h1 : 0 < d - 1 := by linarith
  have hd0 : 0 < d := by linarith
  have hL : 0 < 7 * d / (N * (d - 8)) := div_pos (by linarith) (mul_pos hN h8)
  refine le_trans (le_of_eq ?_) ((div_le_one hL).2 h)
  field_simp

theorem plusBound_ge (hn : 4 ≤ n) : minusBound n ≤ plusBound n := by
  have hd : (2 : ℝ) ^ 4 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hN := numLabels_pos (n := n) (by omega)
  rw [plusBound, minusBound]
  generalize (2 : ℝ) ^ n = d at *
  refine div_le_div₀ (div_nonneg (by linarith) (mul_nonneg hN.le (by linarith)))
    (div_le_div_of_nonneg_left (by linarith) (mul_pos hN (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) hN.le))
    (div_pos (mul_pos (by linarith) (by linarith)) two_pos) ?_
  linarith

/-- One pair suffices if both entries are `plusBound n`. -/
theorem pairCover_single (hn : 4 ≤ n) : PairCover n [(plusBound n, plusBound n)] := by
  intro r s h
  have h1 := h.div_add_div_le hn
  have hr := div_nonneg h.1 (plusBound_pos hn).le
  have hs := div_nonneg h.2.1 (minusBound_pos hn).le
  refine ⟨_, List.mem_singleton_self _, (div_le_one (plusBound_pos hn)).1 (by linarith), ?_⟩
  exact ((div_le_one (minusBound_pos hn)).1 (by linarith)).trans (plusBound_ge hn)

/-- Two pairs, from the two cases `r ≤ θ plusBound n` and `r ≥ θ plusBound n`. -/
theorem pairCover_split (hn : 4 ≤ n) (θ : ℝ) :
    PairCover n [(θ * plusBound n, minusBound n), (plusBound n, (1 - θ) * minusBound n)] := by
  intro r s h
  have h1 := h.div_add_div_le hn
  have hr := div_nonneg h.1 (plusBound_pos hn).le
  have hs := div_nonneg h.2.1 (minusBound_pos hn).le
  rcases le_total (r / plusBound n) θ with h2 | h2
  · exact ⟨_, List.mem_cons_self, (div_le_iff₀ (plusBound_pos hn)).1 h2,
      (div_le_one (minusBound_pos hn)).1 (by linarith)⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), (div_le_one (plusBound_pos hn)).1 (by linarith),
      (div_le_iff₀ (minusBound_pos hn)).1 (by linarith)⟩

/-! ## The form `crossForm` and the Fourier transform -/

theorem fourier_smul (a : ℝ) (f : PauliLabel n → ℝ) : fourier (a • f) = a • fourier f := by
  funext p
  simp only [fourier, Pi.smul_apply, smul_eq_mul, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

theorem crossForm_eq (c : ℝ) (f g f' g' : PauliLabel n → ℝ) :
    crossForm c f g f' g' = c * (f ⬝ᵥ f') + c * (g ⬝ᵥ g') - f ⬝ᵥ g' - g ⬝ᵥ f' := rfl

/-- The label gap for one function of each layer. -/
theorem LabelGap.crossForm_nonneg {c : ℝ} (hc : 0 ≤ c) (hL : LabelGap n c) {f g : PauliLabel n → ℝ} (h0 : f 0 = 0)
    (hs : ∑ p, f p = 0) (hf : layerAvg 0 f = f) (hg : layerAvg 1 g = g) : 0 ≤ crossForm c f g f g := by
  have h1 := hL.nonneg h0 hs hf
  have h2 : f ⬝ᵥ g = layerAvg 1 f ⬝ᵥ g := by rw [layerAvg_dot, hg]
  have h3 : (layerAvg 1 f ⬝ᵥ g) ^ 2 ≤ (layerAvg 1 f ⬝ᵥ layerAvg 1 f) * (g ⬝ᵥ g) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (layerAvg 1 f) g
    simpa only [dotProduct, sq] using h
  have hF : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun p _ => mul_self_nonneg _
  have hG : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun p _ => mul_self_nonneg _
  rw [labelForm] at h1
  rw [crossForm_eq, dotProduct_comm g f, h2]
  generalize layerAvg 1 f ⬝ᵥ g = x at *
  generalize layerAvg 1 f ⬝ᵥ layerAvg 1 f = a at *
  generalize f ⬝ᵥ f = F at *
  generalize g ⬝ᵥ g = G at *
  have h4 := mul_nonneg h1 hG
  have h5 : (2 * x) ^ 2 ≤ (c * F + c * G) ^ 2 := by
    nlinarith only [h3, h4, mul_nonneg (sq_nonneg c) (sq_nonneg (F - G))]
  have h6 := abs_le_of_sq_le_sq h5 (add_nonneg (mul_nonneg hc hF) (mul_nonneg hc hG))
  linarith only [(abs_le.1 h6).2]

theorem crossForm_add_smul (c a : ℝ) (f g : PauliLabel n → ℝ) :
    crossForm c (f + a • fourier f) (g + a • fourier g) (f + a • fourier f) (g + a • fourier g) =
      (1 + a ^ 2) * crossForm c f g f g + 2 * a * crossForm c f g (fourier f) (fourier g) := by
  simp only [crossForm_eq, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, fourier_dot,
    fourier_fourier]
  ring

/-- The forms on the two eigenspaces of the Fourier transform are nonnegative. -/
theorem LabelGap.abs_crossForm_fourier_le {c : ℝ} (hc : 0 ≤ c) (hL : LabelGap n c) {f g : PauliLabel n → ℝ}
    (h0 : f 0 = 0) (hs : ∑ p, f p = 0) (hf : layerAvg 0 f = f) (hg : layerAvg 1 g = g) :
    |crossForm c f g (fourier f) (fourier g)| ≤ crossForm c f g f g := by
  have h : ∀ a : ℝ, 0 ≤ crossForm c (f + a • fourier f) (g + a • fourier g) (f + a • fourier f)
      (g + a • fourier g) := fun a => by
    refine hL.crossForm_nonneg hc ?_ ?_ ?_ ?_
    · rw [Pi.add_apply, Pi.smul_apply, fourier_apply_zero, hs, h0, zero_div, smul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs, sum_fourier, h0]
      ring
    · rw [layerAvg_add, layerAvg_smul, layerAvg_fourier, hf]
    · rw [layerAvg_add, layerAvg_smul, layerAvg_fourier, hg]
  have h1 := h 1
  have h2 := h (-1)
  rw [crossForm_add_smul] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- The inner product of `T u f` and `T u g` for functions with sum zero, as a function of `⟨f, g⟩` and `⟨f, F g⟩`. -/
def gramPair (m₀ m₁ m₂ : ℝ) (f g : PauliLabel n → ℝ) : ℝ :=
  (m₀ - m₂) * (f ⬝ᵥ g) - 2 ^ n / 2 * (m₁ - m₂) * (f ⬝ᵥ fourier g)

/-- The combination `((α + β) / 2) f + ((β - α) / 2) F f`. It is multiplication by `α` on the eigenspace of the
Fourier transform for the eigenvalue `-1`, and by `β` on the eigenspace for the eigenvalue `1`. -/
def mix (α β : ℝ) (f : PauliLabel n → ℝ) : PauliLabel n → ℝ := ((α + β) / 2) • f + ((β - α) / 2) • fourier f

theorem mix_apply_zero (α β : ℝ) {f : PauliLabel n → ℝ} (h0 : f 0 = 0) (hs : ∑ p, f p = 0) : mix α β f 0 = 0 := by
  rw [mix, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, fourier_apply_zero, hs, h0, zero_div, smul_zero, smul_zero,
    add_zero]

theorem sum_mix (α β : ℝ) {f : PauliLabel n → ℝ} (h0 : f 0 = 0) (hs : ∑ p, f p = 0) : ∑ p, mix α β f p = 0 := by
  simp only [mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hs, sum_fourier, h0]
  ring

theorem layerAvg_mix (α β : ℝ) {ℓ : ℕ} {f : PauliLabel n → ℝ} (hf : layerAvg ℓ f = f) :
    layerAvg ℓ (mix α β f) = mix α β f := by
  rw [mix, layerAvg_add, layerAvg_smul, layerAvg_smul, layerAvg_fourier, hf]

/-- The scalar computation: if `r ≤ R` and `s ≤ S`, the choice `α = 1 / R`, `β = 1 / S` gives the terms of
`JointForm`. -/
theorem le_crossForm_mix {c m₀ m₁ m₂ R S : ℝ} (hR : 0 < R) (hS : 0 < S) (hr : gramPlus n m₀ m₁ m₂ ≤ R)
    (hs : gramMinus n m₀ m₁ m₂ ≤ S) {f g : PauliLabel n → ℝ}
    (h : |crossForm c f g (fourier f) (fourier g)| ≤ crossForm c f g f g) :
    (crossForm c f g f g - crossForm c f g (fourier f) (fourier g)) / (2 * R) +
      (crossForm c f g f g + crossForm c f g (fourier f) (fourier g)) / (2 * S) ≤
    2 * crossForm c (mix R⁻¹ S⁻¹ f) (mix R⁻¹ S⁻¹ g) f g -
      (c * gramPair m₀ m₁ m₂ (mix R⁻¹ S⁻¹ f) (mix R⁻¹ S⁻¹ f) + c * gramPair m₀ m₁ m₂ (mix R⁻¹ S⁻¹ g) (mix R⁻¹ S⁻¹ g)
        - 2 * gramPair m₀ m₁ m₂ (mix R⁻¹ S⁻¹ f) (mix R⁻¹ S⁻¹ g)) := by
  have hE := abs_le.1 h
  obtain ⟨α, hα⟩ : ∃ α, α = R⁻¹ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = S⁻¹ := ⟨_, rfl⟩
  have hα0 : 0 < α := hα ▸ inv_pos.2 hR
  have hβ0 : 0 < β := hβ ▸ inv_pos.2 hS
  have hrα : gramPlus n m₀ m₁ m₂ * α ^ 2 ≤ α := by
    have h1 := mul_le_mul_of_nonneg_right hr (sq_nonneg α)
    have h2 : R * α ^ 2 = α := by rw [hα]; field_simp
    linarith
  have hsβ : gramMinus n m₀ m₁ m₂ * β ^ 2 ≤ β := by
    have h1 := mul_le_mul_of_nonneg_right hs (sq_nonneg β)
    have h2 : S * β ^ 2 = β := by rw [hβ]; field_simp
    linarith
  have e1 : ∀ x, x / (2 * R) = α * x / 2 := fun x => by rw [hα]; field_simp
  have e2 : ∀ x, x / (2 * S) = β * x / 2 := fun x => by rw [hβ]; field_simp
  have c1 : fourier g ⬝ᵥ f = f ⬝ᵥ fourier g := dotProduct_comm _ _
  have c2 : g ⬝ᵥ fourier f = f ⬝ᵥ fourier g := by rw [← fourier_dot, c1]
  rw [e1, e2, ← hα, ← hβ]
  have h1 := mul_nonneg (sub_nonneg.2 hrα) (sub_nonneg.2 hE.2)
  have h2 := mul_nonneg (sub_nonneg.2 hsβ) (neg_le_iff_add_nonneg.1 hE.1)
  rw [gramPlus] at h1
  rw [gramMinus] at h2
  simp only [crossForm_eq, gramPair, mix, fourier_add, fourier_smul, fourier_fourier, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, fourier_dot, dotProduct_comm g f, c2] at h1 h2 ⊢
  linarith only [h1, h2]

/-! ## The bound for the Haar layers -/

section System

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The expansion of `B (a - a', b - b')` for `B (a, b) = c ‖a‖² + c ‖b‖² - 2 re ⟨a, b⟩`. -/
theorem pairForm_sub (c : ℝ) (a b a' b' : V) :
    c * ‖a - a'‖ ^ 2 + c * ‖b - b'‖ ^ 2 - 2 * (inner ℂ (a - a') (b - b')).re =
      (c * ‖a‖ ^ 2 + c * ‖b‖ ^ 2 - 2 * (inner ℂ a b).re) + (c * ‖a'‖ ^ 2 + c * ‖b'‖ ^ 2 - 2 * (inner ℂ a' b').re)
        - 2 * (c * (inner ℂ a' a).re + c * (inner ℂ b' b).re - (inner ℂ a' b).re - (inner ℂ b' a).re) := by
  have h : ∀ x y : V, ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (inner ℂ y x).re + ‖y‖ ^ 2 := fun x y => by
    rw [re_inner_comm]
    exact norm_sub_sq (𝕜 := ℂ) x y
  rw [h, h, inner_sub_left, inner_sub_right, inner_sub_right, Complex.sub_re, Complex.sub_re, Complex.sub_re,
    re_inner_comm a b']
  ring

/-- `B (a, b) ≥ c |⟨v, a⟩|² + c |⟨v, b⟩|² - 2 re (conj ⟨v, a⟩ ⟨v, b⟩)` for a unit vector `v` parallel to `a + b`. -/
theorem pairForm_ge_of_parallel {c : ℝ} (hc : 0 ≤ c) {v a b : V} (hv : ‖v‖ = 1) {k : ℂ}
    (h : a + b = k • v) : c * ‖inner ℂ v a‖ ^ 2 + c * ‖inner ℂ v b‖ ^ 2
      - 2 * ((starRingEnd ℂ) (inner ℂ v a) * inner ℂ v b).re ≤ c * ‖a‖ ^ 2 + c * ‖b‖ ^ 2 - 2 * (inner ℂ a b).re := by
  have hvv : inner ℂ v v = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = inner ℂ v a := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = a - s • v := ⟨_, rfl⟩
  have hb : b = (k - s) • v - w := by rw [hw, sub_smul, ← h]; abel
  have ha : a = s • v + w := by rw [hw]; abel
  have hvw : inner ℂ v w = (0 : ℂ) := by rw [hw, inner_sub_right, inner_smul_right, hvv, ← hs, mul_one, sub_self]
  have hwv : inner ℂ w v = (0 : ℂ) := by rw [← inner_conj_symm, hvw, map_zero]
  have hvb : inner ℂ v b = k - s := by rw [hb, inner_sub_right, inner_smul_right, hvv, hvw, mul_one, sub_zero]
  have e1 : ‖a‖ ^ 2 = ‖s‖ ^ 2 + ‖w‖ ^ 2 := by
    have h1 := norm_add_sq (𝕜 := ℂ) (s • v) w
    rw [inner_smul_left, hvw, mul_zero, map_zero, mul_zero, add_zero, norm_smul, hv, mul_one] at h1
    rw [ha, h1]
  have e2 : ‖b‖ ^ 2 = ‖k - s‖ ^ 2 + ‖w‖ ^ 2 := by
    have h1 := norm_sub_sq (𝕜 := ℂ) ((k - s) • v) w
    rw [inner_smul_left, hvw, mul_zero, map_zero, mul_zero, sub_zero, norm_smul, hv, mul_one] at h1
    rw [hb, h1]
  have e3 : (inner ℂ a b).re = ((starRingEnd ℂ) s * (k - s)).re - ‖w‖ ^ 2 := by
    have h1 : (inner ℂ w w).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [ha, hb, inner_add_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, hvv, hvw, hwv, ← h1]
    simp only [mul_zero, mul_one, Complex.add_re, Complex.sub_re, Complex.zero_re]
    ring
  rw [← hs, hvb, e1, e2, e3]
  have h2 := mul_nonneg hc (sq_nonneg ‖w‖)
  linarith only [h2, sq_nonneg ‖w‖]

namespace PauliSystem

variable {S : PauliSystem n V} {u : V} {m₀ m₁ m₂ : ℝ}

theorem inner_T_T_eq_gramPair (hm : S.OrbitValues u m₀ m₁ m₂) {f g : PauliLabel n → ℝ} (h0 : f 0 = 0)
    (hs : ∑ p, f p = 0) (hg : g 0 = 0) : inner ℂ (S.T u f) (S.T u g) = ((gramPair m₀ m₁ m₂ f g : ℝ) : ℂ) := by
  rw [inner_T_T hm h0 hg, sum_anticomm_eq_fourier hs, hs, gramPair, show ∑ p, f p * g p = f ⬝ᵥ g from rfl]
  congr 1
  ring

/-- The real part of `⟨T u f + i T u f', T u g + i T u g'⟩`. -/
theorem re_inner_T_add_I (hm : S.OrbitValues u m₀ m₁ m₂) {f f' g g' : PauliLabel n → ℝ} (h0 : f 0 = 0)
    (hs : ∑ p, f p = 0) (h0' : f' 0 = 0) (hs' : ∑ p, f' p = 0) (hg : g 0 = 0) (hg' : g' 0 = 0) :
    (inner ℂ (S.T u f + Complex.I • S.T u f') (S.T u g + Complex.I • S.T u g')).re =
      gramPair m₀ m₁ m₂ f g + gramPair m₀ m₁ m₂ f' g' := by
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_T_T_eq_gramPair hm h0 hs hg, inner_T_T_eq_gramPair hm h0 hs hg',
    inner_T_T_eq_gramPair hm h0' hs' hg, inner_T_T_eq_gramPair hm h0' hs' hg']
  simp

variable [FiniteDimensional ℂ V]

/-- The Clifford bound as the inequality `B (y₀, y₁) ≥ 0`. -/
theorem CliffordBound.pairForm_nonneg {c : ℝ} (hc : 0 ≤ c) (hC : S.CliffordBound c) {y₀ y₁ : V}
    (h0 : y₀ ∈ S.cliffFix 0) (h1 : y₁ ∈ S.cliffFix 1) (hP : fixProj S.cliffAll y₀ = 0) :
    0 ≤ c * ‖y₀‖ ^ 2 + c * ‖y₁‖ ^ 2 - 2 * (inner ℂ y₀ y₁).re := by
  have h := (Complex.re_le_norm _).trans (CliffordBound.inner_le hC h0 h1 hP)
  have h2 := mul_nonneg hc (sq_nonneg (‖y₀‖ - ‖y₁‖))
  linarith only [h, h2]

/-- The lower bound for `B (y₀ - Π y₀, y₁ - Π y₁)` by the terms of `JointForm`. The functions `A ℓ` and `B ℓ` are the
real and the imaginary part of `p ↦ ⟨F p u, y_ℓ⟩`, minus their means. -/
theorem pairForm_ge (S : PauliSystem n V) {c R₀ S₀ : ℝ} (hn : 4 ≤ n) (hc : 0 ≤ c) (hC : S.CliffordBound c)
    (hL : LabelGap n c) (hu : u ∈ S.cliffAll) (hm : S.OrbitValues u m₀ m₁ m₂) (hR : 0 < R₀) (hS : 0 < S₀)
    (hr : gramPlus n m₀ m₁ m₂ ≤ R₀) (hs : gramMinus n m₀ m₁ m₂ ≤ S₀) {y : ℕ → V}
    (hy : ∀ ℓ < 2, y ℓ ∈ S.cliffFixOn {p | OnBlock ℓ p}) {A B : ℕ → PauliLabel n → ℝ}
    (hA : ∀ ℓ, A ℓ = centered fun p => (inner ℂ (S.F p u) (y ℓ)).re)
    (hB : ∀ ℓ, B ℓ = centered fun p => (inner ℂ (S.F p u) (y ℓ)).im) {z : ℕ → V}
    (hz : ∀ ℓ, z ℓ = y ℓ - fixProj S.cliffAll (y ℓ)) :
    ((crossForm c (A 0) (A 1) (A 0) (A 1) - crossForm c (A 0) (A 1) (fourier (A 0)) (fourier (A 1))) / (2 * R₀) +
      (crossForm c (A 0) (A 1) (A 0) (A 1) + crossForm c (A 0) (A 1) (fourier (A 0)) (fourier (A 1))) / (2 * S₀)) +
    ((crossForm c (B 0) (B 1) (B 0) (B 1) - crossForm c (B 0) (B 1) (fourier (B 0)) (fourier (B 1))) / (2 * R₀) +
      (crossForm c (B 0) (B 1) (B 0) (B 1) + crossForm c (B 0) (B 1) (fourier (B 0)) (fourier (B 1))) / (2 * S₀)) ≤
      c * ‖z 0‖ ^ 2 + c * ‖z 1‖ ^ 2 - 2 * (inner ℂ (z 0) (z 1)).re := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hX0 : ∀ ℓ, (inner ℂ (S.F 0 u) (y ℓ)).re = 0 := fun ℓ => by simp [S.F_zero_apply]
  have hY0 : ∀ ℓ, (inner ℂ (S.F 0 u) (y ℓ)).im = 0 := fun ℓ => by simp [S.F_zero_apply]
  have hA0 : ∀ ℓ, A ℓ 0 = 0 := fun ℓ => by rw [hA]; exact centered_apply_zero _
  have hB0 : ∀ ℓ, B ℓ 0 = 0 := fun ℓ => by rw [hB]; exact centered_apply_zero _
  have hAs : ∀ ℓ, ∑ p, A ℓ p = 0 := fun ℓ => by rw [hA]; exact sum_centered hn1 (hX0 ℓ)
  have hBs : ∀ ℓ, ∑ p, B ℓ p = 0 := fun ℓ => by rw [hB]; exact sum_centered hn1 (hY0 ℓ)
  have hAl : ∀ ℓ < 2, layerAvg ℓ (A ℓ) = A ℓ := fun ℓ hℓ => by
    rw [hA, layerAvg_centered ℓ (hX0 ℓ), (S.blockInvariant_inner_F hn2 hℓ hu (hy ℓ hℓ)).1.layerAvg_eq]
  have hBl : ∀ ℓ < 2, layerAvg ℓ (B ℓ) = B ℓ := fun ℓ hℓ => by
    rw [hB, layerAvg_centered ℓ (hY0 ℓ), (S.blockInvariant_inner_F hn2 hℓ hu (hy ℓ hℓ)).2.layerAvg_eq]
  -- the functions `f ℓ`, `g ℓ` and the vectors `ζ ℓ`
  obtain ⟨f, hf⟩ : ∃ f : ℕ → PauliLabel n → ℝ, f = fun ℓ => mix R₀⁻¹ S₀⁻¹ (A ℓ) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → PauliLabel n → ℝ, g = fun ℓ => mix R₀⁻¹ S₀⁻¹ (B ℓ) := ⟨_, rfl⟩
  have hf0 : ∀ ℓ, f ℓ 0 = 0 := fun ℓ => by rw [hf]; exact mix_apply_zero _ _ (hA0 ℓ) (hAs ℓ)
  have hg0 : ∀ ℓ, g ℓ 0 = 0 := fun ℓ => by rw [hg]; exact mix_apply_zero _ _ (hB0 ℓ) (hBs ℓ)
  have hfs : ∀ ℓ, ∑ p, f ℓ p = 0 := fun ℓ => by rw [hf]; exact sum_mix _ _ (hA0 ℓ) (hAs ℓ)
  have hgs : ∀ ℓ, ∑ p, g ℓ p = 0 := fun ℓ => by rw [hg]; exact sum_mix _ _ (hB0 ℓ) (hBs ℓ)
  have hfl : ∀ ℓ < 2, layerAvg ℓ (f ℓ) = f ℓ := fun ℓ hℓ => by rw [hf]; exact layerAvg_mix _ _ (hAl ℓ hℓ)
  have hgl : ∀ ℓ < 2, layerAvg ℓ (g ℓ) = g ℓ := fun ℓ hℓ => by rw [hg]; exact layerAvg_mix _ _ (hBl ℓ hℓ)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℕ → V, ζ = fun ℓ => S.T u (f ℓ) + Complex.I • S.T u (g ℓ) := ⟨_, rfl⟩
  have hζm : ∀ ℓ < 2, ζ ℓ ∈ S.cliffFix ℓ := fun ℓ hℓ => by
    have hul := S.cliffAll_le_cliffFix hℓ hu
    rw [← fixProj_eq_self_iff, hζ]
    simp only
    rw [map_add, map_smul, ← S.T_layerAvg hul, ← S.T_layerAvg hul, hfl ℓ hℓ, hgl ℓ hℓ]
  have hζP : ∀ ℓ, fixProj S.cliffAll (ζ ℓ) = 0 := fun ℓ => by
    rw [hζ]
    simp only
    rw [map_add, map_smul, S.fixProj_cliffAll_T_eq_zero hn2 hu (hf0 ℓ) (hfs ℓ),
      S.fixProj_cliffAll_T_eq_zero hn2 hu (hg0 ℓ) (hgs ℓ), smul_zero, add_zero]
  have hζζ : ∀ k ℓ, (inner ℂ (ζ k) (ζ ℓ)).re = gramPair m₀ m₁ m₂ (f k) (f ℓ) + gramPair m₀ m₁ m₂ (g k) (g ℓ) :=
    fun k ℓ => by
      rw [hζ]
      exact re_inner_T_add_I hm (hf0 k) (hfs k) (hg0 k) (hgs k) (hf0 ℓ) (hg0 ℓ)
  have hζn : ∀ ℓ, ‖ζ ℓ‖ ^ 2 = gramPair m₀ m₁ m₂ (f ℓ) (f ℓ) + gramPair m₀ m₁ m₂ (g ℓ) (g ℓ) := fun ℓ => by
    rw [← hζζ]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  -- the pairing with a centred function
  have dot : ∀ {h X : PauliLabel n → ℝ}, h 0 = 0 → ∑ p, h p = 0 → X 0 = 0 → h ⬝ᵥ X = h ⬝ᵥ centered X :=
    fun {h X} h0 hs hX => by
      rw [dotProduct_comm h (centered X), centered_dot hX h0, hs, mul_zero, zero_div, sub_zero, dotProduct_comm]
  have hζz : ∀ k ℓ, (inner ℂ (ζ k) (z ℓ)).re = f k ⬝ᵥ A ℓ + g k ⬝ᵥ B ℓ := fun k ℓ => by
    have hv := fixProj_mem S.cliffAll (y ℓ)
    rw [hz, inner_sub_right, ← inner_fixProj_left hv (ζ k), hζP, inner_zero_left, sub_zero, hζ]
    simp only
    rw [inner_add_left, Complex.add_re, S.re_inner_T, S.re_inner_I_smul_T, dot (hf0 k) (hfs k) (hX0 ℓ),
      dot (hg0 k) (hgs k) (hY0 ℓ), ← hA, ← hB]
  -- the Clifford bound for `z ℓ - ζ ℓ`
  have hzm : ∀ ℓ < 2, z ℓ ∈ S.cliffFix ℓ := fun ℓ hℓ => by
    rw [hz]
    exact sub_mem (S.cliffFixOn_onBlock_le ℓ (hy ℓ hℓ)) (S.cliffAll_le_cliffFix hℓ (fixProj_mem _ _))
  have hzP : fixProj S.cliffAll (z 0) = 0 := by
    rw [hz, map_sub, fixProj_eq_self_iff.2 (fixProj_mem S.cliffAll (y 0)), sub_self]
  have h := CliffordBound.pairForm_nonneg hc hC (sub_mem (hzm 0 (by omega)) (hζm 0 (by omega)))
    (sub_mem (hzm 1 (by omega)) (hζm 1 (by omega))) (by rw [map_sub, hzP, hζP, sub_zero])
  rw [pairForm_sub, hζn, hζn, hζζ, hζz, hζz, hζz, hζz] at h
  have hEA := le_crossForm_mix (c := c) hR hS hr hs
    (hL.abs_crossForm_fourier_le hc (hA0 0) (hAs 0) (hAl 0 (by omega)) (hAl 1 (by omega)))
  have hEB := le_crossForm_mix (c := c) hR hS hr hs
    (hL.abs_crossForm_fourier_le hc (hB0 0) (hBs 0) (hBl 0 (by omega)) (hBl 1 (by omega)))
  have ef : ∀ ℓ, mix R₀⁻¹ S₀⁻¹ (A ℓ) = f ℓ := fun ℓ => by rw [hf]
  have eg : ∀ ℓ, mix R₀⁻¹ S₀⁻¹ (B ℓ) = g ℓ := fun ℓ => by rw [hg]
  rw [ef, ef, crossForm_eq c (f 0)] at hEA
  rw [eg, eg, crossForm_eq c (g 0)] at hEB
  linarith only [h, hEA, hEB]

/-- The main step: `B (y₀, y₁) ≥ 0` for vectors of the two completed Haar layers orthogonal to `haarAll`. -/
theorem pairForm_nonneg_of_jointForm (S : PauliSystem n V) {c : ℝ} (hn : 4 ≤ n) (hc : 0 ≤ c)
    (hC : S.CliffordBound c) (hL : LabelGap n c) {L : List (ℝ × ℝ)} (hpos : ∀ P ∈ L, 0 < P.1 ∧ 0 < P.2)
    (hcov : PairCover n L) (hF : ∀ P ∈ L, JointForm n c P.1 P.2) {y : ℕ → V}
    (hy : ∀ ℓ < 2, y ℓ ∈ S.haarFixOn {p | OnBlock ℓ p}) (hG : ∀ ℓ < 2, fixProj S.haarAll (y ℓ) = 0) :
    0 ≤ c * ‖y 0‖ ^ 2 + c * ‖y 1‖ ^ 2 - 2 * (inner ℂ (y 0) (y 1)).re := by
  have hn2 : 2 ≤ n := by omega
  have hyc : ∀ ℓ < 2, y ℓ ∈ S.cliffFixOn {p | OnBlock ℓ p} := fun ℓ hℓ => S.haarFixOn_le_cliffFixOn _ (hy ℓ hℓ)
  obtain ⟨q, hq⟩ : ∃ q : ℕ → V, q = fun ℓ => fixProj S.cliffAll (y ℓ) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ → V, z = fun ℓ => y ℓ - fixProj S.cliffAll (y ℓ) := ⟨_, rfl⟩
  have hqm : ∀ ℓ, q ℓ ∈ S.cliffAll := fun ℓ => by rw [hq]; exact fixProj_mem _ _
  have hqz : ∀ k ℓ, inner ℂ (q k) (z ℓ) = (0 : ℂ) := fun k ℓ => by
    rw [hz]
    simp only
    rw [inner_sub_right, inner_fixProj_right (hqm k), sub_self]
  have hzq : ∀ k ℓ, inner ℂ (z k) (q ℓ) = (0 : ℂ) := fun k ℓ => by rw [← inner_conj_symm, hqz, map_zero]
  have hsum : ∀ ℓ, y ℓ = q ℓ + z ℓ := fun ℓ => by rw [hq, hz]; simp only; abel
  -- the decomposition `B (y) = B (Π y) + B (y - Π y)`
  have e1 : ∀ ℓ, ‖y ℓ‖ ^ 2 = ‖q ℓ‖ ^ 2 + ‖z ℓ‖ ^ 2 := fun ℓ => by
    have h1 := norm_add_sq (𝕜 := ℂ) (q ℓ) (z ℓ)
    rw [hqz, map_zero, mul_zero, add_zero] at h1
    rw [hsum ℓ, h1]
  have e2 : (inner ℂ (y 0) (y 1)).re = (inner ℂ (q 0) (q 1)).re + (inner ℂ (z 0) (z 1)).re := by
    rw [hsum 0, hsum 1, inner_add_left, inner_add_right, inner_add_right, hqz, hzq, add_zero, zero_add, Complex.add_re]
  rw [e1, e1, e2]
  rcases eq_or_ne (q 0 + q 1) 0 with h0 | h0
  · -- the case `Π (y₀ + y₁) = 0`
    have h1 : q 1 = -q 0 := (neg_eq_of_add_eq_zero_right h0).symm
    have h2 : (inner ℂ (q 0) (q 0)).re = ‖q 0‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    have hzm : ∀ ℓ < 2, z ℓ ∈ S.cliffFix ℓ := fun ℓ hℓ => by
      rw [hz]
      exact sub_mem (S.cliffFixOn_onBlock_le ℓ (hyc ℓ hℓ)) (S.cliffAll_le_cliffFix hℓ (fixProj_mem _ _))
    have hzP : fixProj S.cliffAll (z 0) = 0 := by
      rw [hz]
      simp only
      rw [map_sub, fixProj_eq_self_iff.2 (fixProj_mem S.cliffAll (y 0)), sub_self]
    have h3 := CliffordBound.pairForm_nonneg hc hC (hzm 0 (by omega)) (hzm 1 (by omega)) hzP
    rw [h1, inner_neg_right, Complex.neg_re, h2, norm_neg]
    have h4 := mul_nonneg hc (sq_nonneg ‖q 0‖)
    linarith only [h3, h4, sq_nonneg ‖q 0‖]
  · -- the vector `u`
    obtain ⟨t, ht⟩ : ∃ t, t = ‖q 0 + q 1‖ := ⟨_, rfl⟩
    have ht0 : 0 < t := ht ▸ norm_pos_iff.2 h0
    obtain ⟨u, hu, hHu⟩ := S.exists_preimage (v := ((t⁻¹ : ℝ) : ℂ) • (q 0 + q 1))
      (S.cliffAll.smul_mem _ (add_mem (hqm 0) (hqm 1))) fun w hw => by
        have h1 : ∀ ℓ < 2, inner ℂ w (q ℓ) = (0 : ℂ) := fun ℓ hℓ => by
          rw [hq]
          simp only
          rw [inner_fixProj_right (S.haarAll_le_cliffAll hw), fixProj_eq_zero_iff.1 (hG ℓ hℓ) w hw]
        rw [inner_smul_right, inner_add_right, h1 0 (by omega), h1 1 (by omega), add_zero, mul_zero]
    have hHn : ‖S.H u‖ = 1 := by
      rw [hHu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), ← ht,
        inv_mul_cancel₀ ht0.ne']
    have hpar : q 0 + q 1 = (t : ℂ) • S.H u := by
      rw [hHu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht0.ne', Complex.ofReal_one, one_smul]
    obtain ⟨m₀, m₁, m₂, hm⟩ := S.exists_orbitValues hn2 hu
    obtain ⟨P, hP, hr, hs⟩ := hcov _ _ ⟨gramPlus_nonneg hn2 hm, gramMinus_nonneg hn2 hm, trace_bound hn hm hHn⟩
    obtain ⟨hR0, hS0⟩ := hpos P hP
    have hge := S.pairForm_ge hn hc hC hL hu hm hR0 hS0 hr hs hyc (fun _ => rfl) (fun _ => rfl) (z := z)
      (fun ℓ => by rw [hz])
    have hpa := pairForm_ge_of_parallel hc hHn hpar
    -- the sums of the functions `p ↦ ⟨F p u, y ℓ⟩`
    have hin : ∀ ℓ, inner ℂ (S.H u) (q ℓ) = ∑ p, inner ℂ (S.F p u) (y ℓ) := fun ℓ => by
      rw [hq]
      simp only
      rw [inner_fixProj_right (S.H_mem_cliffAll hu), H_apply, sum_inner]
    have hre : ∀ ℓ, ∑ p, (inner ℂ (S.F p u) (y ℓ)).re = (inner ℂ (S.H u) (q ℓ)).re := fun ℓ => by
      rw [hin, Complex.re_sum]
    have him : ∀ ℓ, ∑ p, (inner ℂ (S.F p u) (y ℓ)).im = (inner ℂ (S.H u) (q ℓ)).im := fun ℓ => by
      rw [hin, Complex.im_sum]
    have hi0 := S.blockInvariant_inner_F hn2 (ℓ := 0) (by omega) hu (hyc 0 (by omega))
    have hi1 := S.blockInvariant_inner_F hn2 (ℓ := 1) (by omega) hu (hyc 1 (by omega))
    have hv : ∀ ℓ < 2, ∀ p, OnBlock ℓ p → inner ℂ (S.F p u) (y ℓ) = (0 : ℂ) := fun ℓ hℓ p hp =>
      S.inner_F_eq_zero (hy ℓ hℓ) hp u
    have hJA := hF P hP _ _ (by simp [S.F_zero_apply]) (by simp [S.F_zero_apply]) hi0.1 hi1.1
      (fun p hp => by rw [hv 0 (by omega) p hp, Complex.zero_re])
      (fun p hp => by rw [hv 1 (by omega) p hp, Complex.zero_re])
    have hJB := hF P hP _ _ (by simp [S.F_zero_apply]) (by simp [S.F_zero_apply]) hi0.2 hi1.2
      (fun p hp => by rw [hv 0 (by omega) p hp, Complex.zero_im])
      (fun p hp => by rw [hv 1 (by omega) p hp, Complex.zero_im])
    rw [hre, hre] at hJA
    rw [him, him] at hJB
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im] at hpa
    linarith only [hge, hpa, hJA, hJB]

end PauliSystem

/-- `|⟨a, b⟩| ≤ c ‖a‖ ‖b‖` follows from `B (x, y) ≥ 0` for all multiples `x` of `a` and `y` of `b`. -/
theorem norm_inner_le_of_pairForm {c : ℝ} (a b : V)
    (h : ∀ k l : ℂ, 0 ≤ c * ‖k • a‖ ^ 2 + c * ‖l • b‖ ^ 2 - 2 * (inner ℂ (k • a) (l • b)).re) :
    ‖inner ℂ a b‖ ≤ c * ‖a‖ * ‖b‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have ha0 := norm_pos_iff.2 ha
  have hb0 := norm_pos_iff.2 hb
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ w * inner ℂ a b = ‖inner ℂ a b‖ := by
    obtain ⟨w, h1, h2⟩ := RCLike.exists_norm_eq_mul_self (inner ℂ a b : ℂ)
    exact ⟨w, h1, h2.symm⟩
  have h1 := h (‖b‖ : ℂ) (w * (‖a‖ : ℂ))
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    show (‖b‖ : ℂ) * (w * (‖a‖ : ℂ) * inner ℂ a b) = ((‖b‖ * ‖a‖ * ‖inner ℂ a b‖ : ℝ) : ℂ) by
      rw [Complex.ofReal_mul, Complex.ofReal_mul, ← hw']; ring,
    Complex.ofReal_re, norm_smul, norm_smul, norm_mul, hw, Complex.norm_real, Complex.norm_real, norm_norm, norm_norm,
    one_mul] at h1
  have h2 : 0 < ‖b‖ * ‖a‖ := mul_pos hb0 ha0
  refine le_of_mul_le_mul_left ?_ h2
  linarith only [h1]

variable [FiniteDimensional ℂ V]

/-- The bound for the Haar layers follows from the bound for the Clifford layers, the bound for the averages on
functions of labels, and `JointForm n c R S` for the pairs `(R, S)` of a list that covers all admissible pairs. -/
theorem haarBound_of_jointForm (S : PauliSystem n V) {c : ℝ} (hn : 4 ≤ n) (hc : 0 ≤ c) (hC : S.CliffordBound c)
    (hL : LabelGap n c) {L : List (ℝ × ℝ)} (hpos : ∀ P ∈ L, 0 < P.1 ∧ 0 < P.2) (hcov : PairCover n L)
    (hF : ∀ P ∈ L, JointForm n c P.1 P.2) : S.HaarBound c := by
  refine S.haarBound_of_inner_le (by omega) hc fun y₀ h0 y₁ h1 hG0 hG1 => norm_inner_le_of_pairForm _ _ fun k l => ?_
  refine S.pairForm_nonneg_of_jointForm hn hc hC hL hpos hcov hF (y := fun ℓ => if ℓ = 0 then k • y₀ else l • y₁)
    (fun ℓ hℓ => ?_) fun ℓ hℓ => ?_
  · interval_cases ℓ
    · exact Submodule.smul_mem _ _ h0
    · exact Submodule.smul_mem _ _ h1
  · interval_cases ℓ
    · exact (map_smul _ _ _).trans (by rw [hG0, smul_zero])
    · exact (map_smul _ _ _).trans (by rw [hG1, smul_zero])

/-! ## Seven and eight sites -/

theorem plusBound_seven : plusBound 7 = 16 / 285309945 := by rw [plusBound, numLabels]; norm_num

theorem minusBound_seven : minusBound 7 = 112 / 2299108305 := by rw [minusBound, numLabels]; norm_num

theorem plusBound_eight : plusBound 8 = 224 / 66308902815 := by rw [plusBound, numLabels]; norm_num

/-- The criterion for seven sites, with the two pairs of `pairCover_split` for `θ = 5 / 8`. -/
theorem haarBound_seven (S : PauliSystem 7 V) {c : ℝ} (hc : 0 ≤ c) (hC : S.CliffordBound c) (hL : LabelGap 7 c)
    (h₁ : JointForm 7 c (5 / 8 * plusBound 7) (minusBound 7))
    (h₂ : JointForm 7 c (plusBound 7) (3 / 8 * minusBound 7)) : S.HaarBound c := by
  have hp := plusBound_pos (n := 7) (by norm_num)
  have hm := minusBound_pos (n := 7) (by norm_num)
  have hcov := pairCover_split (n := 7) (by norm_num) (5 / 8)
  rw [show (1 - 5 / 8 : ℝ) = 3 / 8 by norm_num] at hcov
  refine haarBound_of_jointForm S (by norm_num) hc hC hL (fun P hP => ?_) hcov fun P hP => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact ⟨mul_pos (by norm_num) hp, hm⟩
    · exact ⟨hp, mul_pos (by norm_num) hm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact h₁
    · exact h₂

/-- The criterion for eight sites, with one pair. -/
theorem haarBound_eight (S : PauliSystem 8 V) {c : ℝ} (hc : 0 ≤ c) (hC : S.CliffordBound c) (hL : LabelGap 8 c)
    (h : JointForm 8 c (plusBound 8) (plusBound 8)) : S.HaarBound c := by
  have hp := plusBound_pos (n := 8) (by norm_num)
  refine haarBound_of_jointForm S (by norm_num) hc hC hL (fun P hP => ?_) (pairCover_single (by norm_num))
    fun P hP => ?_
  · rw [List.mem_singleton.1 hP]
    exact ⟨hp, hp⟩
  · rw [List.mem_singleton.1 hP]
    exact h

end System

/-- The bound for the Haar layers on `t` copies of seven qubits, from the two joint forms. -/
theorem opSystem_haarBound_seven (t : ℕ)
    (h₁ : JointForm 7 (4 / 5 * Real.cos (Real.pi / (7 : ℕ))) (5 / 8 * plusBound 7) (minusBound 7))
    (h₂ : JointForm 7 (4 / 5 * Real.cos (Real.pi / (7 : ℕ))) (plusBound 7) (3 / 8 * minusBound 7)) :
    (opSystem 7 t).HaarBound (4 / 5 * Real.cos (Real.pi / (7 : ℕ))) :=
  haarBound_seven _ (mul_nonneg (by norm_num) (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by push_cast; linarith [Real.pi_pos]) (by push_cast; linarith [Real.pi_pos])))
    (opSystem_cliffordBound (by norm_num) t) (labelGap (by norm_num)) h₁ h₂

/-- The bound for the Haar layers on `t` copies of eight qubits, from the joint form. -/
theorem opSystem_haarBound_eight (t : ℕ)
    (h : JointForm 8 (4 / 5 * Real.cos (Real.pi / (8 : ℕ))) (plusBound 8) (plusBound 8)) :
    (opSystem 8 t).HaarBound (4 / 5 * Real.cos (Real.pi / (8 : ℕ))) :=
  haarBound_eight _ (mul_nonneg (by norm_num) (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by push_cast; linarith [Real.pi_pos]) (by push_cast; linarith [Real.pi_pos])))
    (opSystem_cliffordBound (by norm_num) t) (labelGap (by norm_num)) h

end PathGap.Qubit

end

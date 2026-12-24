import PathGap.Qubit.System
import PathGap.Qubit.Words

/-!
# The Gram matrix of the vectors `F p u`

Let `S : PauliSystem n V`, `d = 2 ^ n`, `N = d² - 1`, and let `u ∈ cliffAll`. By transitivity the Gram matrix of the
vectors `F p u`, `p ≠ 0`, has the three values `m₀` (diagonal), `m₁` (anticommuting pairs) and `m₂` (commuting pairs):
see `PauliSystem.exists_orbit_values`. Its eigenvalues on the complement of the constants are

* `gramPlus n m₀ m₁ m₂ = m₀ - m₂ + (d / 2) (m₁ - m₂)`, with multiplicity `(d + 1) (d - 2) / 2`, and
* `gramMinus n m₀ m₁ m₂ = m₀ - m₂ - (d / 2) (m₁ - m₂)`, with multiplicity `(d - 1) (d + 2) / 2`.

## Main results

* `PauliSystem.T_layerAvg`: `T u (layerAvg ℓ f) = P (T u f)` for the projection `P` onto the Clifford layer `ℓ`;
* `PauliSystem.anticomm_sum_ge`: `∑ re ⟨F p x, F q x⟩ ≥ (d² / 16) ⟨x, H x⟩`, summed over the anticommuting pairs;
* `anticomm_sum_le`: `∑ re ⟨f p, f q⟩ ≤ (d / 2) ∑ ‖f p‖² + d / (2 (d + 1)) ‖∑ f p‖²` over the same pairs, for any
  vectors `f p` with `f 0 = 0`;
* `PauliSystem.H_sq_ge`: `‖H x‖² ≥ (d - 8) (d + 1) / 8 ⟨x, H x⟩`;
* `PauliSystem.inner_T_T`: the inner product `⟨T u f, T u g⟩` in terms of `m₀, m₁, m₂`;
* `PauliSystem.gramPlus_nonneg`, `PauliSystem.gramMinus_nonneg`;
* `PauliSystem.trace_bound`: if `‖H u‖ = 1` and `n ≥ 4`, then `m₊ r + (d + 8) / (d - 8) m₋ s ≤ 7 d / (N (d - 8))` for
  the eigenvalues `r, s` and their multiplicities `m₊, m₋`. This is (6.3) of Z. Dong and X. Fan, arXiv:2609.40164;
* `PauliSystem.r_le`, `PauliSystem.s_le`: consequently `r` and `s` are at most `certConst n / N²`;
* `PauliSystem.trace_eq`, `PauliSystem.trace_eq_three`, `PauliSystem.gramMinus_le_three`: the trace of
  the Gram matrix, and `s ≤ 1 / 630` for `n = 3`.
-/

open Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit

/-- The eigenvalue of the Gram matrix for the eigenvalue `d / 2` of the anticommutation matrix. -/
def gramPlus (n : ℕ) (m₀ m₁ m₂ : ℝ) : ℝ := m₀ - m₂ + 2 ^ n / 2 * (m₁ - m₂)

/-- The eigenvalue of the Gram matrix for the eigenvalue `-d / 2` of the anticommutation matrix. -/
def gramMinus (n : ℕ) (m₀ m₁ m₂ : ℝ) : ℝ := m₀ - m₂ - 2 ^ n / 2 * (m₁ - m₂)

section Sums

variable {n : ℕ}

theorem numLabels_eq (n : ℕ) : numLabels n = ((2 : ℝ) ^ n) ^ 2 - 1 := by
  rw [numLabels, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

/-- The sum over the ordered anticommuting pairs is invariant under `(p, q) ↦ (p, p + q)`. -/
theorem sum_anticomm_shift (g : PauliLabel n → PauliLabel n → ℝ) :
    (∑ p, ∑ q, if sympl p q = 1 then g p (p + q) else 0) = ∑ p, ∑ q, if sympl p q = 1 then g p q else 0 := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft p) fun q => if sympl p q = 1 then g p q else 0]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Equiv.coe_addLeft, sympl_add_right, sympl_self, zero_add]

theorem sum_anticomm_swap (g : PauliLabel n → PauliLabel n → ℝ) :
    (∑ p, ∑ q, if sympl p q = 1 then g q p else 0) = ∑ p, ∑ q, if sympl p q = 1 then g p q else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [sympl_comm]

theorem sum_anticomm_left {a : PauliLabel n → ℝ} (h0 : a 0 = 0) :
    (∑ p, ∑ q, if sympl p q = 1 then a p else 0) = ((2 : ℝ) ^ n) ^ 2 / 2 * ∑ p, a p := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases eq_or_ne p 0 with rfl | hp
  · simp [h0]
  · rw [← sum_ite_sympl hp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by split_ifs <;> simp

/-- A sum over all labels of a function that vanishes at `0`, with values in any commutative monoid. -/
theorem sum_nonzero' {β : Type*} [AddCommMonoid β] (f : PauliLabel n → β) (h0 : f 0 = 0) :
    ∑ r : Nonzero n, f r = ∑ r, f r := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun r : PauliLabel n => r ≠ 0) (by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h
  · rfl
  · rw [not_not.1 h, h0]

end Sums

/-! ## An upper bound for the sum over anticommuting pairs -/

section Vectors

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem re_inner_comm (x y : V) : (inner ℂ x y).re = (inner ℂ y x).re := by
  rw [← inner_conj_symm, Complex.conj_re]

theorem norm_sq_sum_smul {ι : Type*} [Fintype ι] (a : ι → ℝ) (f : ι → V) :
    ‖∑ p, (a p : ℂ) • f p‖ ^ 2 = ∑ p, ∑ q, a p * a q * (inner ℂ (f p) (f q)).re := by
  have h : (inner ℂ (∑ p, (a p : ℂ) • f p) (∑ p, (a p : ℂ) • f p)).re = ‖∑ p, (a p : ℂ) • f p‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← h, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]

/-- The quadratic form of the projection `antiProj n ε` on vectors is nonnegative. -/
theorem antiProj_form_nonneg (hn : 1 ≤ n) {ε : ℝ} (hε : ε ^ 2 = 1) (f : Nonzero n → V) :
    0 ≤ ∑ p, ∑ q, antiProj n ε p q * (inner ℂ (f p) (f q)).re := by
  have h : ∑ p, ∑ q, antiProj n ε p q * (inner ℂ (f p) (f q)).re
      = ∑ k, ‖∑ p, (antiProj n ε k p : ℂ) • f p‖ ^ 2 := by
    simp only [norm_sq_sum_smul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    conv_rhs => rw [← antiProj_mul_self hn hε, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => enter [1]; rw [← antiProj_transpose, Matrix.transpose_apply]
  rw [h]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- The upper bound `A ≤ d / 2 + d / (2 (d + 1)) J` for the anticommutation matrix `A`, applied to vectors. -/
theorem anticomm_sum_le (hn : 1 ≤ n) {f : PauliLabel n → V} (h0 : f 0 = 0) :
    (∑ p, ∑ q, if sympl p q = 1 then (inner ℂ (f p) (f q)).re else 0) ≤
      2 ^ n / 2 * ∑ p, ‖f p‖ ^ 2 + 2 ^ n / (2 * (2 ^ n + 1)) * ‖∑ p, f p‖ ^ 2 := by
  have h := antiProj_form_nonneg hn (ε := -1) (by norm_num) fun p : Nonzero n => f p
  have e1 : ∑ p : Nonzero n, ∑ q : Nonzero n, antiProj n (-1) p q * (inner ℂ (f p) (f q)).re
      = 1 / 2 * (∑ p : Nonzero n, ‖f p‖ ^ 2
        - 2 / 2 ^ n * ∑ p : Nonzero n, ∑ q : Nonzero n, (if sympl p.1 q.1 = 1 then (inner ℂ (f p) (f q)).re else 0)
        + (2 ^ n - 1) / (((2 : ℝ) ^ n) ^ 2 - 1) * ∑ p : Nonzero n, ∑ q : Nonzero n, (inner ℂ (f p) (f q)).re) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : ‖f p‖ ^ 2 = ∑ q : Nonzero n, if p = q then (inner ℂ (f p) (f q)).re else 0 := by
      rw [Finset.sum_ite_eq Finset.univ p, ite_eq_left (Finset.mem_univ _)]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [antiProj, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, antiAdj_apply,
      onesMat_apply, smul_eq_mul]
    split_ifs <;> ring
  have e2 : ∑ p : Nonzero n, ∑ q : Nonzero n, (inner ℂ (f p) (f q)).re = ‖∑ p, f p‖ ^ 2 := by
    have h1 := norm_sq_sum_smul (fun _ => 1) fun p : Nonzero n => f p
    simp only [Complex.ofReal_one, one_smul, one_mul] at h1
    rw [← h1, sum_nonzero' f h0]
  have e3 : ∑ p : Nonzero n, ‖f p‖ ^ 2 = ∑ p, ‖f p‖ ^ 2 := sum_nonzero' (fun p => ‖f p‖ ^ 2) (by simp [h0])
  have e4 : ∑ p : Nonzero n, ∑ q : Nonzero n, (if sympl p.1 q.1 = 1 then (inner ℂ (f p) (f q)).re else 0)
      = ∑ p, ∑ q, if sympl p q = 1 then (inner ℂ (f p) (f q)).re else 0 := by
    rw [← sum_nonzero' (fun p => ∑ q, if sympl p q = 1 then (inner ℂ (f p) (f q)).re else 0) (by simp)]
    exact Finset.sum_congr rfl fun p _ =>
      sum_nonzero' (fun q => if sympl p.1 q = 1 then (inner ℂ (f p) (f q)).re else 0) (by simp)
  rw [e1, e2, e3, e4] at h
  have hd : (2 : ℝ) ^ 1 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  generalize (∑ p, ∑ q, if sympl p q = 1 then (inner ℂ (f p) (f q)).re else 0) = X at h ⊢
  generalize ∑ p, ‖f p‖ ^ 2 = D at h ⊢
  generalize ‖∑ p, f p‖ ^ 2 = E at h ⊢
  generalize (2 : ℝ) ^ n = d at *
  have h1 : (d - 1) / (d ^ 2 - 1) = 1 / (d + 1) := by
    rw [div_eq_div_iff (by nlinarith) (by linarith)]
    ring
  rw [h1] at h
  have h2 : d / 2 * D + d / (2 * (d + 1)) * E - X = d * (1 / 2 * (D - 2 / d * X + 1 / (d + 1) * E)) := by
    field_simp
    ring
  have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ d) h
  linarith

end Vectors

namespace PauliSystem

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (S : PauliSystem n V)

/-- `T u (layerAvg ℓ f)` is the projection of `T u f` onto the Clifford layer `ℓ`, for a vector `u` of that layer. -/
theorem T_layerAvg [FiniteDimensional ℂ V] {ℓ : ℕ} {u : V} (hu : u ∈ S.cliffFix ℓ) (f : PauliLabel n → ℝ) :
    S.T u (layerAvg ℓ f) = fixProj (S.cliffFix ℓ) (S.T u f) := by
  refine (S.fixProj_T {r | OnLayer ℓ r} hu (fun r hr p => ?_) fun ψ hψ => ?_).symm
  · exact layerAvg_eq_self_iff.1 (layerAvg_idem ℓ f) r hr p
  · have h := layerAvg_dot ℓ f ψ
    rw [layerAvg_eq_self_iff.2 hψ] at h
    exact h.symm

/-! ## The sum over anticommuting pairs -/

/-- The triangle inequality of the system, summed over all anticommuting pairs. -/
theorem anticomm_sum_ge (x : V) : ((2 : ℝ) ^ n) ^ 2 / 16 * (inner ℂ x (S.H x)).re ≤
    ∑ p, ∑ q, if sympl p q = 1 then (inner ℂ (S.F p x) (S.F q x)).re else 0 := by
  obtain ⟨a, ha⟩ : ∃ a : PauliLabel n → ℝ, a = fun p => ‖S.F p x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : PauliLabel n → PauliLabel n → ℝ, g = fun p q => (inner ℂ (S.F p x) (S.F q x)).re := ⟨_, rfl⟩
  have ha0 : a 0 = 0 := by simp [ha, S.F_zero_apply]
  have key : ∀ p q, (if sympl p q = 1 then 5 / 4 * (a p + a q + a (p + q)) else 0) ≤
      if sympl p q = 1 then a p + a q + a (p + q) + 2 * (g p q + g p (p + q) + g q (p + q)) else 0 := by
    intro p q
    split_ifs with h
    · have h1 := S.triangle p q h x
      have h2 : ∀ r, (inner ℂ x (S.F r x)).re = a r := fun r => by rw [ha]; exact symProj_re_inner (S.F_proj r) x
      have h3 : ‖S.F p x + S.F q x + S.F (p + q) x‖ ^ 2
          = a p + a q + a (p + q) + 2 * (g p q + g p (p + q) + g q (p + q)) := by
        have h4 : ∀ y z : V, ‖y + z‖ ^ 2 = ‖y‖ ^ 2 + 2 * (inner ℂ y z).re + ‖z‖ ^ 2 := fun y z =>
          norm_add_sq (𝕜 := ℂ) y z
        rw [h4, h4, inner_add_left, Complex.add_re, ha, hg]
        ring
      rwa [inner_add_right, inner_add_right, Complex.add_re, Complex.add_re, h2, h2, h2, h3] at h1
    · exact le_rfl
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => key p q
  have hsplit : ∀ b : PauliLabel n → PauliLabel n → ℝ, ∀ c : PauliLabel n → PauliLabel n → ℝ, ∀ k : ℝ,
      (∑ p, ∑ q, if sympl p q = 1 then b p q + k * c p q else 0)
        = (∑ p, ∑ q, if sympl p q = 1 then b p q else 0) + k * ∑ p, ∑ q, if sympl p q = 1 then c p q else 0 := by
    intro b c k
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
  have hadd : ∀ b c e : PauliLabel n → PauliLabel n → ℝ,
      (∑ p, ∑ q, if sympl p q = 1 then b p q + c p q + e p q else 0)
        = (∑ p, ∑ q, if sympl p q = 1 then b p q else 0) + (∑ p, ∑ q, if sympl p q = 1 then c p q else 0)
          + ∑ p, ∑ q, if sympl p q = 1 then e p q else 0 := by
    intro b c e
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
  have ea1 := sum_anticomm_left ha0
  have ea2 : (∑ p, ∑ q, if sympl p q = 1 then a q else 0) = ((2 : ℝ) ^ n) ^ 2 / 2 * ∑ p, a p :=
    (sum_anticomm_swap fun p _ => a p).trans ea1
  have ea3 : (∑ p, ∑ q, if sympl p q = 1 then a (p + q) else 0) = ((2 : ℝ) ^ n) ^ 2 / 2 * ∑ p, a p :=
    (sum_anticomm_shift fun _ q => a q).trans ea2
  have eA : (∑ p, ∑ q, if sympl p q = 1 then a p + a q + a (p + q) else 0)
      = 3 * (((2 : ℝ) ^ n) ^ 2 / 2 * ∑ p, a p) := by
    rw [hadd (fun p _ => a p) (fun _ q => a q) fun p q => a (p + q), ea1, ea2, ea3]
    ring
  have eg2 := sum_anticomm_shift g
  have eg3 : (∑ p, ∑ q, if sympl p q = 1 then g q (p + q) else 0) = ∑ p, ∑ q, if sympl p q = 1 then g p q else 0 := by
    rw [← eg2, ← sum_anticomm_swap fun p q => g p (p + q)]
    simp only [add_comm]
  have eG : (∑ p, ∑ q, if sympl p q = 1 then g p q + g p (p + q) + g q (p + q) else 0)
      = 3 * ∑ p, ∑ q, if sympl p q = 1 then g p q else 0 := by
    rw [hadd g (fun p q => g p (p + q)) fun p q => g q (p + q), eg2, eg3]
    ring
  have eL : (∑ p, ∑ q, if sympl p q = 1 then 5 / 4 * (a p + a q + a (p + q)) else 0)
      = 5 / 4 * (3 * (((2 : ℝ) ^ n) ^ 2 / 2 * ∑ p, a p)) := by
    have h := hsplit (fun _ _ => 0) (fun p q => a p + a q + a (p + q)) (5 / 4)
    simpa only [zero_add, ite_self, Finset.sum_const_zero, eA] using h
  rw [eL, hsplit (fun p q => a p + a q + a (p + q)) (fun p q => g p q + g p (p + q) + g q (p + q)) 2, eA, eG] at hsum
  rw [S.inner_H_self]
  simp only [hg, ha] at hsum ⊢
  linarith

/-- `‖H x‖² ≥ ((d - 8) (d + 1) / 8) ⟨x, H x⟩`, `d = 2 ^ n`. -/
theorem H_sq_ge (hn : 1 ≤ n) (x : V) :
    ((2 : ℝ) ^ n - 8) * (2 ^ n + 1) / 8 * (inner ℂ x (S.H x)).re ≤ ‖S.H x‖ ^ 2 := by
  have h1 := S.anticomm_sum_ge x
  have h2 := anticomm_sum_le hn (f := fun p => S.F p x) (S.F_zero_apply x)
  rw [← S.inner_H_self, ← S.H_apply] at h2
  have h3 := h1.trans h2
  have hd : (0 : ℝ) < 2 ^ n := by positivity
  generalize (inner ℂ x (S.H x)).re = D at h3 ⊢
  generalize ‖S.H x‖ ^ 2 = E at h3 ⊢
  generalize (2 : ℝ) ^ n = d at *
  have h4 : E - (d - 8) * (d + 1) / 8 * D
      = 2 * (d + 1) / d * (d / 2 * D + d / (2 * (d + 1)) * E - d ^ 2 / 16 * D) := by
    field_simp
    ring
  have h5 : 0 ≤ 2 * (d + 1) / d * (d / 2 * D + d / (2 * (d + 1)) * E - d ^ 2 / 16 * D) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-! ## The Gram matrix -/

/-- `m₀`, `m₁`, `m₂` are the values of `⟨F p u, F q u⟩` for `p = q`, for anticommuting and for commuting pairs of
distinct nonzero labels. -/
def OrbitValues (u : V) (m₀ m₁ m₂ : ℝ) : Prop := ∀ p q : PauliLabel n, p ≠ 0 → q ≠ 0 →
  inner ℂ (S.F p u) (S.F q u) = if p = q then (m₀ : ℂ) else if sympl p q = 1 then (m₁ : ℂ) else (m₂ : ℂ)

theorem exists_orbitValues (hn : 2 ≤ n) {u : V} (hu : u ∈ S.cliffAll) : ∃ m₀ m₁ m₂ : ℝ, S.OrbitValues u m₀ m₁ m₂ :=
  S.exists_orbit_values hn hu

variable {S} {u : V} {m₀ m₁ m₂ : ℝ}

/-- The inner product `⟨T u f, T u g⟩` for functions that vanish at the label `0`. -/
theorem inner_T_T (hm : S.OrbitValues u m₀ m₁ m₂) {f g : PauliLabel n → ℝ} (hf : f 0 = 0) (hg : g 0 = 0) :
    inner ℂ (S.T u f) (S.T u g) = (((m₀ - m₂) * ∑ p, f p * g p
      + (m₁ - m₂) * (∑ p, ∑ q, if sympl p q = 1 then f p * g q else 0) + m₂ * ((∑ p, f p) * ∑ q, g q) : ℝ) : ℂ) := by
  have h : (m₀ - m₂) * ∑ p, f p * g p + (m₁ - m₂) * (∑ p, ∑ q, if sympl p q = 1 then f p * g q else 0)
      + m₂ * ((∑ p, f p) * ∑ q, g q)
      = ∑ p, ∑ q, f p * g q * (if p = q then m₀ else if sympl p q = 1 then m₁ else m₂) := by
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : (m₀ - m₂) * (f p * g p) = ∑ q, if p = q then (m₀ - m₂) * (f p * g q) else 0 := by
      rw [Finset.sum_ite_eq Finset.univ p, ite_eq_left (Finset.mem_univ _)]
    rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h2 h3 h3
    · rw [h2, sympl_self] at h3
      exact absurd h3 (by decide)
    · ring
    · ring
    · ring
  rw [h, T, T, sum_inner, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rcases eq_or_ne p 0 with rfl | hp
  · simp [hf]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [hg]
  rw [hm p q hp hq]
  push_cast
  split_ifs <;> ring

/-- `⟨x, H x⟩ = N m₀` at `x = u`. -/
theorem re_inner_H_eq (hm : S.OrbitValues u m₀ m₁ m₂) : (inner ℂ u (S.H u)).re = numLabels n * m₀ := by
  rw [S.inner_H_self, ← sum_ite_ne_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · simp [hp, S.F_zero_apply]
  · have h := hm p p hp hp
    rw [ite_eq_left rfl] at h
    rw [one_mul, ← Complex.ofReal_re m₀, ← h]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- The norm of `H u`, the sum of all entries of the Gram matrix. -/
theorem norm_sq_H_eq (hm : S.OrbitValues u m₀ m₁ m₂) : ‖S.H u‖ ^ 2 =
    numLabels n * (m₀ + ((2 : ℝ) ^ n) ^ 2 / 2 * m₁ + (((2 : ℝ) ^ n) ^ 2 / 2 - 2) * m₂) := by
  obtain ⟨e, he⟩ : ∃ e : PauliLabel n → ℝ, e = fun p => if p = 0 then 0 else 1 := ⟨_, rfl⟩
  have he0 : e 0 = 0 := by simp [he]
  have h1 : S.T u e = S.H u := by
    rw [← S.T_one]
    exact S.T_congr u fun p hp => by simp [he, hp]
  have h2 := congrArg Complex.re (inner_T_T hm he0 he0)
  have e1 : ∑ p, e p = numLabels n := by rw [he]; exact sum_ite_ne_zero
  have e2 : ∑ p, e p * e p = numLabels n := by
    rw [← e1]
    exact Finset.sum_congr rfl fun p _ => by simp [he]
  have e3 : (∑ p, ∑ q, if sympl p q = 1 then e p * e q else 0) = ((2 : ℝ) ^ n) ^ 2 / 2 * numLabels n := by
    rw [← e1, ← sum_anticomm_left he0]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · have hq : q ≠ 0 := by
        rintro rfl
        rw [sympl_zero_right] at h
        exact absurd h (by decide)
      simp [he, hq]
    · rfl
  rw [h1, Complex.ofReal_re, e1, e2, e3] at h2
  have h3 : ‖S.H u‖ ^ 2 = (inner ℂ (S.H u) (S.H u)).re := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [h3, h2, numLabels_eq]
  ring

/-- `m₁ ≥ m₀ / 8`, from the inequality for anticommuting pairs. -/
theorem orbit_one_ge (hn : 1 ≤ n) (hm : S.OrbitValues u m₀ m₁ m₂) : m₀ / 8 ≤ m₁ := by
  have h := S.anticomm_sum_ge u
  have h1 : (∑ p, ∑ q, if sympl p q = 1 then (inner ℂ (S.F p u) (S.F q u)).re else 0)
      = ((2 : ℝ) ^ n) ^ 2 / 2 * (numLabels n * m₁) := by
    rw [← sum_ite_ne_zero, Finset.sum_mul, ← sum_anticomm_left (by simp)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h h2
    · rw [h2, sympl_zero_left] at h
      exact absurd h (by decide)
    · have hq : q ≠ 0 := by
        rintro rfl
        rw [sympl_zero_right] at h
        exact absurd h (by decide)
      have hpq : p ≠ q := by
        rintro rfl
        rw [sympl_self] at h
        exact absurd h (by decide)
      rw [hm p q h2 hq, ite_eq_right hpq, ite_eq_left h, Complex.ofReal_re, one_mul]
    · rfl
  rw [h1, re_inner_H_eq hm] at h
  have hN := numLabels_pos' hn
  have hd : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 * numLabels n := by positivity
  nlinarith only [h, hd, le_of_mul_le_mul_left (a := ((2 : ℝ) ^ n) ^ 2 * numLabels n) (b := m₀ / 8) (c := m₁)
    (by linarith) hd]

/-- The two nonconstant eigenvalues of the Gram matrix are nonnegative. -/
theorem gram_nonneg (hn : 2 ≤ n) (hm : S.OrbitValues u m₀ m₁ m₂) {ε : ℝ} (hε : ε ^ 2 = 1) :
    0 ≤ m₀ - m₂ + ε * 2 ^ n / 2 * (m₁ - m₂) := by
  have hn1 : 1 ≤ n := by omega
  have hd : (2 : ℝ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  obtain ⟨p₀⟩ : Nonempty (Nonzero n) := by
    refine ⟨⟨Pi.single ⟨0, by omega⟩ (1, 0), ?_⟩⟩
    rw [Ne, Pi.single_eq_zero_iff]
    decide
  obtain ⟨f, hf⟩ : ∃ f : PauliLabel n → ℝ, f = fun p => if h : p = 0 then 0 else antiProj n ε ⟨p, h⟩ p₀ := ⟨_, rfl⟩
  have hf0 : f 0 = 0 := by simp [hf]
  have hfp : ∀ p : Nonzero n, f p = antiProj n ε p p₀ := fun p => by simp [hf, p.2]
  have s1 : ∑ p, f p = 0 := by
    have h := congrFun (congrFun (onesMat_mul_antiProj hn1 ε) p₀) p₀
    rw [← sum_nonzero' f hf0]
    simpa [Matrix.mul_apply, hfp] using h
  have s2 : ∑ p, f p * f p = antiProj n ε p₀ p₀ := by
    rw [← sum_nonzero' (fun p => f p * f p) (by simp [hf0])]
    conv_rhs => rw [← antiProj_mul_self hn1 hε, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hfp]
    conv_rhs => enter [1]; rw [← antiProj_transpose, Matrix.transpose_apply]
  have s3 : (∑ p, ∑ q, if sympl p q = 1 then f p * f q else 0) = ε * 2 ^ n / 2 * antiProj n ε p₀ p₀ := by
    rw [← s2, Finset.mul_sum, ← sum_nonzero' _ (by simp), ← sum_nonzero' (fun p => ε * 2 ^ n / 2 * (f p * f p))
      (by simp [hf0])]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h := congrFun (congrFun (antiAdj_mul_antiProj hn1 hε) p) p₀
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, ← hfp] at h
    rw [← sum_nonzero' _ (by simp), mul_left_comm, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [antiAdj_apply, hfp q]
    split_ifs <;> simp
  have h := congrArg Complex.re (inner_T_T hm hf0 hf0)
  rw [Complex.ofReal_re, s1, s2, s3] at h
  have h1 : 0 ≤ (inner ℂ (S.T u f) (S.T u f)).re := by
    have h2 : (inner ℂ (S.T u f) (S.T u f)).re = ‖S.T u f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [h2]
    positivity
  have h2 : 0 < antiProj n ε p₀ p₀ := by
    simp only [antiProj, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, antiAdj_apply,
      onesMat_apply, smul_eq_mul, sympl_self]
    have hε1 : ε ≤ 1 := by nlinarith only [hε, sq_nonneg (ε - 1)]
    generalize (2 : ℝ) ^ n = d at hd ⊢
    have h3 : (1 + ε * d) / (d ^ 2 - 1) < 1 := by
      rw [div_lt_one (by nlinarith)]
      nlinarith
    norm_num
    linarith
  rw [h] at h1
  refine nonneg_of_mul_nonneg_left (b := antiProj n ε p₀ p₀) ?_ h2
  linarith

theorem gramPlus_nonneg (hn : 2 ≤ n) (hm : S.OrbitValues u m₀ m₁ m₂) : 0 ≤ gramPlus n m₀ m₁ m₂ := by
  have h := gram_nonneg hn hm (ε := 1) (by norm_num)
  rwa [one_mul] at h

theorem gramMinus_nonneg (hn : 2 ≤ n) (hm : S.OrbitValues u m₀ m₁ m₂) : 0 ≤ gramMinus n m₀ m₁ m₂ := by
  have h := gram_nonneg hn hm (ε := -1) (by norm_num)
  unfold gramMinus
  linarith

/-- The trace of the Gram matrix without the constant part, if `‖H u‖ = 1`. -/
theorem trace_eq (hm : S.OrbitValues u m₀ m₁ m₂) (hv : ‖S.H u‖ = 1) :
    ((2 : ℝ) ^ n + 1) * (2 ^ n - 2) / 2 * gramPlus n m₀ m₁ m₂ + (2 ^ n - 1) * (2 ^ n + 2) / 2 * gramMinus n m₀ m₁ m₂
      = numLabels n * m₀ - (numLabels n)⁻¹ := by
  have h := norm_sq_H_eq hm
  rw [hv, one_pow] at h
  have h1 : (numLabels n)⁻¹ = m₀ + ((2 : ℝ) ^ n) ^ 2 / 2 * m₁ + (((2 : ℝ) ^ n) ^ 2 / 2 - 2) * m₂ :=
    inv_eq_of_mul_eq_one_right h.symm
  rw [h1, numLabels_eq, gramPlus, gramMinus]
  ring

/-- The elimination of `m₀` from the trace and the inequality for anticommuting pairs, valid for all `n ≥ 1`. -/
theorem trace_bound_aux (hn : 1 ≤ n) (hm : S.OrbitValues u m₀ m₁ m₂) (hv : ‖S.H u‖ = 1) :
    ((2 : ℝ) ^ n - 8) * ((2 ^ n + 1) * (2 ^ n - 2) / 2 * gramPlus n m₀ m₁ m₂)
      + (2 ^ n + 8) * ((2 ^ n - 1) * (2 ^ n + 2) / 2 * gramMinus n m₀ m₁ m₂) ≤ 7 * 2 ^ n / numLabels n := by
  have h := norm_sq_H_eq hm
  rw [hv, one_pow] at h
  have hN := numLabels_pos' hn
  have h1 : 7 * 2 ^ n / numLabels n
      = 7 * 2 ^ n * (m₀ + ((2 : ℝ) ^ n) ^ 2 / 2 * m₁ + (((2 : ℝ) ^ n) ^ 2 / 2 - 2) * m₂) := by
    rw [div_eq_iff hN.ne', mul_assoc, mul_comm _ (numLabels n), ← h, mul_one]
  have h2 := orbit_one_ge hn hm
  rw [h1, gramPlus, gramMinus]
  rw [numLabels_eq] at hN
  have hd : (0 : ℝ) < 2 ^ n := by positivity
  generalize (2 : ℝ) ^ n = d at *
  have h3 : 0 ≤ 8 * (d * (d ^ 2 - 1)) * (m₁ - m₀ / 8) := mul_nonneg (by positivity) (by linarith)
  rw [← sub_nonneg]
  refine h3.trans_eq ?_
  ring

/-- The bound (6.3) of Dong and Fan for the two nonconstant eigenvalues of the Gram matrix and their multiplicities, if
`‖H u‖ = 1`. -/
theorem trace_bound (hn : 4 ≤ n) (hm : S.OrbitValues u m₀ m₁ m₂) (hv : ‖S.H u‖ = 1) :
    ((2 : ℝ) ^ n + 1) * (2 ^ n - 2) / 2 * gramPlus n m₀ m₁ m₂
      + (2 ^ n + 8) / (2 ^ n - 8) * ((2 ^ n - 1) * (2 ^ n + 2) / 2 * gramMinus n m₀ m₁ m₂)
      ≤ 7 * 2 ^ n / (numLabels n * (2 ^ n - 8)) := by
  have h := trace_bound_aux (by omega) hm hv
  have hd : (2 : ℝ) ^ 4 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h8 : (0 : ℝ) < 2 ^ n - 8 := by linarith
  rw [← div_div, le_div_iff₀ h8]
  refine le_trans (le_of_eq ?_) h
  field_simp

theorem certConst_div (hn : 4 ≤ n) : certConst n / numLabels n ^ 2
    = 7 * 2 ^ n / (numLabels n * (2 ^ n - 8)) / (((2 : ℝ) ^ n + 1) * (2 ^ n - 2) / 2) := by
  have hd : (2 : ℝ) ^ 4 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  rw [certConst, numLabels_eq]
  generalize (2 : ℝ) ^ n = d at *
  have h1 : d - 8 ≠ 0 := by linarith
  have h2 : d - 2 ≠ 0 := by linarith
  have h3 : d - 1 ≠ 0 := by linarith
  have h4 : d + 1 ≠ 0 := by linarith
  rw [show d ^ 2 - 1 = (d - 1) * (d + 1) by ring]
  field_simp
  ring

/-- The eigenvalue `r` is at most `certConst n / N²`. -/
theorem r_le (hn : 4 ≤ n) (hm : S.OrbitValues u m₀ m₁ m₂) (hv : ‖S.H u‖ = 1) :
    gramPlus n m₀ m₁ m₂ ≤ certConst n / numLabels n ^ 2 := by
  have h := trace_bound hn hm hv
  have hs := gramMinus_nonneg (by omega) hm
  have hd : (2 : ℝ) ^ 4 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  rw [certConst_div hn]
  generalize 7 * 2 ^ n / (numLabels n * (2 ^ n - 8)) = L at h ⊢
  generalize (2 : ℝ) ^ n = d at *
  rw [le_div_iff₀ (div_pos (mul_pos (by linarith) (by linarith)) two_pos), mul_comm]
  have h1 : 0 ≤ (d + 8) / (d - 8) * ((d - 1) * (d + 2) / 2 * gramMinus n m₀ m₁ m₂) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith))
      (mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) two_pos.le) hs)
  linarith

/-- The eigenvalue `s` is at most `certConst n / N²`. -/
theorem s_le (hn : 4 ≤ n) (hm : S.OrbitValues u m₀ m₁ m₂) (hv : ‖S.H u‖ = 1) :
    gramMinus n m₀ m₁ m₂ ≤ certConst n / numLabels n ^ 2 := by
  have h := trace_bound hn hm hv
  have hs := gramMinus_nonneg (by omega) hm
  have hr := gramPlus_nonneg (by omega) hm
  have hd : (2 : ℝ) ^ 4 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  rw [certConst_div hn]
  generalize 7 * 2 ^ n / (numLabels n * (2 ^ n - 8)) = L at h ⊢
  generalize (2 : ℝ) ^ n = d at *
  rw [le_div_iff₀ (div_pos (mul_pos (by linarith) (by linarith)) two_pos), mul_comm]
  have h1 : 0 ≤ (d + 1) * (d - 2) / 2 * gramPlus n m₀ m₁ m₂ :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) two_pos.le) hr
  have h2 : 1 ≤ (d + 8) / (d - 8) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h3 : 0 ≤ (d - 1) * (d + 2) / 2 * gramMinus n m₀ m₁ m₂ :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) two_pos.le) hs
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  have h5 : 0 ≤ d * gramMinus n m₀ m₁ m₂ := mul_nonneg (by linarith) hs
  linarith

end PauliSystem

section Three

namespace PauliSystem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {S : PauliSystem 3 V} {u : V} {m₀ m₁ m₂ : ℝ}

/-- For three sites the smaller eigenvalue is at most `1 / 630`, if `‖H u‖ = 1`. -/
theorem gramMinus_le_three (hm : S.OrbitValues u m₀ m₁ m₂) (hv : ‖S.H u‖ = 1) :
    gramMinus 3 m₀ m₁ m₂ ≤ 1 / 630 := by
  have h := trace_bound_aux (by norm_num) hm hv
  rw [numLabels] at h
  norm_num at h
  linarith

/-- The trace of the Gram matrix without the constant part for three sites, if `‖H u‖ = 1`. -/
theorem trace_eq_three (hm : S.OrbitValues u m₀ m₁ m₂) (hv : ‖S.H u‖ = 1) :
    27 * gramPlus 3 m₀ m₁ m₂ + 35 * gramMinus 3 m₀ m₁ m₂ = 63 * m₀ - 1 / 63 := by
  have h := trace_eq hm hv
  rw [numLabels] at h
  norm_num at h
  linarith

end PauliSystem

end Three

end PathGap.Qubit

end

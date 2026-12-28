import RqcLean.Channel.Cascade.Call

/-!
# Two-factor cascades: the error is a product

`Channel/Cascade/Call` bounds the distance between the experiment with factors from `μ₁`, `μ₂` and the one with both factors
from `ν`. That distance is of first order in the errors of the factors. This file compares four experiments, in which each
factor is drawn either from its own law or from `ν`. If one factor from `ν` already gives the ideal outcome distribution,
the total error is the second difference of the four distributions, and this is of second order.

**The argument.** Let `v₁₁`, `v₁₀`, `v₀₁`, `v₀₀` be the purified final states (first index: first factor, `1` = own law). In
the second difference of `⟨v, T v⟩` all terms are products of two small vectors, except
`2 Re ⟨T v₀₀, v₁₁ − v₁₀ − v₀₁ + v₀₀⟩`. To bound this term the calls are moved, one at a time, from the right vector to the left
one (`pairCorr_call₁_le`, `pairCorr_call₂_le`). Each move costs a product of two small distances: the left vector with one
factor changed, and `v₁₁ − v₁₀` (or `v₁₁ − v₀₁`). At the start the right vector is a product of two differences
(`pairCorr_const_le`). The left vector sees all calls forward and some of them backward, so the test bound is needed at
twice the number of calls.

Source: the manuscript on strong designs (Dec 2026), Appendix I, Theorem I.3. There the
registers are aligned so that the initial states agree exactly; here the initial term is bounded instead.

## Main definitions

* `signedSum e S`: the matrix `∑ₒ eₒ Sₒᴴ Sₒ`.
* `defect`: the difference of the two purifications of the second variable.
* `pairCorr β u`: the inner product of the ideal purification of `β` with the second difference of the purifications of `u`.

## Main results

* `half_sum_abs_secondDiff_le`: the second difference of four outcome distributions.
* `pairCorr_call₁_le`, `pairCorr_call₂_le`, `pairCorr_const_le`: the steps of the argument.
* `sqrt_vecNormSq_oneSided₁_le`, `sqrt_vecNormSq_oneSided₂_le`: with one factor changed, the distance does not grow with the
  number of calls.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc.Cascade

/-! ## Vectors -/

section Vec

variable {H H' : Type} [Fintype H] [Fintype H']

/-- The Cauchy–Schwarz inequality. -/
theorem norm_star_dotProduct_le (x y : H → ℂ) : ‖star x ⬝ᵥ y‖ ≤ √(vecNormSq x) * √(vecNormSq y) := by
  have h : ‖star x ⬝ᵥ y‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    show ‖∑ i, star x i * y i‖ ≤ _
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [Pi.star_apply, norm_mul, norm_star]
  exact h.trans (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖x i‖) fun i => ‖y i‖)

theorem star_conjTranspose_mulVec_dotProduct (M : Matrix H' H ℂ) (x : H' → ℂ) (y : H → ℂ) :
    star (Mᴴ *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (M *ᵥ y) := by
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]

theorem le_of_le_sqrt_mul_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ √b * √a) : a ≤ b := by
  by_contra hab
  have hlt : √b < √a := Real.sqrt_lt_sqrt hb (not_le.1 hab)
  have hpos : 0 < √a := (Real.sqrt_nonneg b).trans_lt hlt
  have h1 : √b * √a < √a * √a := mul_lt_mul_of_pos_right hlt hpos
  rw [Real.mul_self_sqrt ha] at h1
  exact absurd h (not_le.2 h1)

/-- The adjoint of an isometry does not increase norms. -/
theorem vecNormSq_conjTranspose_mulVec_le [DecidableEq H] {M : Matrix H' H ℂ} (hM : Mᴴ * M = 1) (v : H' → ℂ) :
    vecNormSq (Mᴴ *ᵥ v) ≤ vecNormSq v := by
  refine le_of_le_sqrt_mul_sqrt (vecNormSq_nonneg _) (vecNormSq_nonneg _) ?_
  have e : vecNormSq (Mᴴ *ᵥ v) = (star v ⬝ᵥ (M *ᵥ (Mᴴ *ᵥ v))).re := by
    rw [← star_conjTranspose_mulVec_dotProduct, vecNormSq_eq_re]
  have h := norm_star_dotProduct_le v (M *ᵥ (Mᴴ *ᵥ v))
  rw [vecNormSq_mulVec hM] at h
  exact e.le.trans ((Complex.re_le_norm _).trans h)

/-- `‖y‖² = ‖h‖² + 2 Re ⟨h, y − h⟩ + ‖y − h‖²`. -/
theorem vecNormSq_eq_add_sub (y h : H → ℂ) :
    vecNormSq y = vecNormSq h + 2 * (star h ⬝ᵥ (y - h)).re + vecNormSq (y - h) := by
  rw [vecNormSq_sub_comm y h, vecNormSq_sub h y, dotProduct_sub, Complex.sub_re, ← vecNormSq_eq_re h]
  ring

end Vec

/-! ## Signed measurements -/

section Signed

variable {Ω Z Z' : Type} [Fintype Ω] [Fintype Z] [Fintype Z']

/-- `∑ₒ eₒ Sₒᴴ Sₒ`: the observable with value `eₒ` on the outcome `o`. -/
def signedSum (e : Ω → ℝ) (S : Ω → Matrix Z' Z ℂ) : Matrix Z Z ℂ := ∑ o, (e o : ℂ) • ((S o)ᴴ * S o)

theorem star_signedSum_mulVec_dotProduct (e : Ω → ℝ) (S : Ω → Matrix Z' Z ℂ) (x y : Z → ℂ) :
    star (signedSum e S *ᵥ x) ⬝ᵥ y = ∑ o, (e o : ℂ) * (star (S o *ᵥ x) ⬝ᵥ (S o *ᵥ y)) := by
  have h (o : Ω) : star (((e o : ℂ) • ((S o)ᴴ * S o)) *ᵥ x) ⬝ᵥ y =
      (e o : ℂ) * (star (S o *ᵥ x) ⬝ᵥ (S o *ᵥ y)) := by
    have he : star (e o : ℂ) = (e o : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    rw [smul_mulVec, star_smul, smul_dotProduct, he, smul_eq_mul, ← mulVec_mulVec,
      star_conjTranspose_mulVec_dotProduct]
  rw [signedSum, Matrix.sum_mulVec, star_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun o _ => h o

/-- A signed measurement does not increase norms. -/
theorem vecNormSq_signedSum_mulVec_le {e : Ω → ℝ} (he : ∀ o, |e o| ≤ 1) {S : Ω → Matrix Z' Z ℂ}
    (hS : ∀ v, ∑ o, vecNormSq (S o *ᵥ v) = vecNormSq v) (v : Z → ℂ) :
    vecNormSq (signedSum e S *ᵥ v) ≤ vecNormSq v := by
  refine le_of_le_sqrt_mul_sqrt (vecNormSq_nonneg _) (vecNormSq_nonneg _) ?_
  set w := signedSum e S *ᵥ v
  have h0 : vecNormSq w ≤ ‖star w ⬝ᵥ w‖ := (vecNormSq_eq_re w).le.trans (Complex.re_le_norm _)
  have h1 : star w ⬝ᵥ w = ∑ o, (e o : ℂ) * (star (S o *ᵥ v) ⬝ᵥ (S o *ᵥ w)) :=
    star_signedSum_mulVec_dotProduct e S v w
  have h2 (o : Ω) : ‖(e o : ℂ) * (star (S o *ᵥ v) ⬝ᵥ (S o *ᵥ w))‖ ≤
      √(vecNormSq (S o *ᵥ v)) * √(vecNormSq (S o *ᵥ w)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (he o)).trans (norm_star_dotProduct_le _ _)
  have h3 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun o => √(vecNormSq (S o *ᵥ v)))
    fun o => √(vecNormSq (S o *ᵥ w))
  simp only [Real.sq_sqrt (vecNormSq_nonneg _), hS] at h3
  rw [h1] at h0
  exact h0.trans ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun o _ => h2 o).trans h3))

omit [Fintype Z] in
/-- A signed measurement beside a workspace. -/
theorem signedSum_kronecker_one {E : Type} [Fintype E] [DecidableEq E] (e : Ω → ℝ) (S : Ω → Matrix Z' Z ℂ) :
    signedSum e (fun o => S o ⊗ₖ (1 : Matrix E E ℂ)) = signedSum e S ⊗ₖ (1 : Matrix E E ℂ) := by
  have h (o : Ω) : (S o ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (S o ⊗ₖ (1 : Matrix E E ℂ)) =
      ((S o)ᴴ * S o) ⊗ₖ (1 : Matrix E E ℂ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul]
  unfold signedSum
  simp only [h]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

/-- **The second difference of four outcome distributions.** Its only term of first order is the inner product of
`T v₀₀` with the second difference of the vectors, for a signed measurement `T`. -/
theorem half_sum_abs_secondDiff_le (S : Ω → Matrix Z' Z ℂ) (hS : ∀ v, ∑ o, vecNormSq (S o *ᵥ v) = vecNormSq v)
    (v₁₁ v₁₀ v₀₁ v₀₀ : Z → ℂ) :
    ∃ e : Ω → ℝ, (∀ o, |e o| ≤ 1) ∧
      (1 / 2) * ∑ o, |vecNormSq (S o *ᵥ v₁₁) - vecNormSq (S o *ᵥ v₁₀) -
          (vecNormSq (S o *ᵥ v₀₁) - vecNormSq (S o *ᵥ v₀₀))| ≤
        ‖star (signedSum e S *ᵥ v₀₀) ⬝ᵥ (v₁₁ - v₁₀ - (v₀₁ - v₀₀))‖ +
          (1 / 2) * (vecNormSq (v₁₁ - v₀₀) + vecNormSq (v₁₀ - v₀₀) + vecNormSq (v₀₁ - v₀₀)) := by
  let D : Ω → ℝ := fun o => vecNormSq (S o *ᵥ v₁₁) - vecNormSq (S o *ᵥ v₁₀) -
    (vecNormSq (S o *ᵥ v₀₁) - vecNormSq (S o *ᵥ v₀₀))
  let e : Ω → ℝ := fun o => if 0 ≤ D o then 1 else -1
  have he (o : Ω) : |e o| ≤ 1 := by
    simp only [e]
    split_ifs <;> simp
  have hD (o : Ω) : |D o| = e o * D o := by
    simp only [e]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  refine ⟨e, he, ?_⟩
  set w : Z → ℂ := v₁₁ - v₁₀ - (v₀₁ - v₀₀) with hw
  let r : Ω → ℝ := fun o => (star (S o *ᵥ v₀₀) ⬝ᵥ (S o *ᵥ w)).re
  have hexp (o : Ω) (y : Z → ℂ) : vecNormSq (S o *ᵥ y) = vecNormSq (S o *ᵥ v₀₀) +
      2 * (star (S o *ᵥ v₀₀) ⬝ᵥ (S o *ᵥ (y - v₀₀))).re + vecNormSq (S o *ᵥ (y - v₀₀)) := by
    rw [mulVec_sub]
    exact vecNormSq_eq_add_sub _ _
  have hr (o : Ω) : r o = (star (S o *ᵥ v₀₀) ⬝ᵥ (S o *ᵥ (v₁₁ - v₀₀))).re -
      (star (S o *ᵥ v₀₀) ⬝ᵥ (S o *ᵥ (v₁₀ - v₀₀))).re - (star (S o *ᵥ v₀₀) ⬝ᵥ (S o *ᵥ (v₀₁ - v₀₀))).re := by
    have e1 : w = v₁₁ - v₀₀ - (v₁₀ - v₀₀) - (v₀₁ - v₀₀) := by
      rw [hw]
      abel
    simp only [r]
    rw [e1, mulVec_sub (S o) (v₁₁ - v₀₀ - (v₁₀ - v₀₀)), mulVec_sub (S o) (v₁₁ - v₀₀), dotProduct_sub, dotProduct_sub,
      Complex.sub_re, Complex.sub_re]
  have hstep (o : Ω) : |D o| ≤ 2 * (e o * r o) + (vecNormSq (S o *ᵥ (v₁₁ - v₀₀)) + vecNormSq (S o *ᵥ (v₁₀ - v₀₀)) +
      vecNormSq (S o *ᵥ (v₀₁ - v₀₀))) := by
    have hDo : D o = 2 * r o + vecNormSq (S o *ᵥ (v₁₁ - v₀₀)) - vecNormSq (S o *ᵥ (v₁₀ - v₀₀)) -
        vecNormSq (S o *ᵥ (v₀₁ - v₀₀)) := by
      simp only [D]
      rw [hexp o v₁₁, hexp o v₁₀, hexp o v₀₁, hr o]
      ring
    have hle := abs_le.1 (he o)
    have p1 := mul_nonneg (sub_nonneg.2 hle.2) (vecNormSq_nonneg (S o *ᵥ (v₁₁ - v₀₀)))
    have hneg : 0 ≤ 1 + e o := by linarith only [hle.1]
    have p2 := mul_nonneg hneg (vecNormSq_nonneg (S o *ᵥ (v₁₀ - v₀₀)))
    have p3 := mul_nonneg hneg (vecNormSq_nonneg (S o *ᵥ (v₀₁ - v₀₀)))
    rw [hD, hDo]
    linarith only [p1, p2, p3]
  have hsum : ∑ o, e o * r o ≤ ‖star (signedSum e S *ᵥ v₀₀) ⬝ᵥ w‖ := by
    have e1 : ∑ o, e o * r o = (star (signedSum e S *ᵥ v₀₀) ⬝ᵥ w).re := by
      rw [star_signedSum_mulVec_dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun o _ => (Complex.re_ofReal_mul _ _).symm
    exact e1.le.trans (Complex.re_le_norm _)
  have h := Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) => hstep o
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hS, hS, hS] at h
  show (1 / 2) * ∑ o, |D o| ≤ _
  linarith only [h, hsum]

end Signed

/-! ## Laws -/

section Laws

variable {G Y I : Type} [Fintype I]

theorem FinLaw.avg_le_of_le (μ : FinLaw G I) {f : G → ℝ} {c : ℝ} (h : ∀ g, f g ≤ c) : μ.avg f ≤ c := by
  have h' : μ.avg f ≤ μ.avg fun _ => c := by
    unfold FinLaw.avg
    refine Finset.sum_le_sum fun i _ => ?_
    show μ.wt i * f (μ.pt i) ≤ μ.wt i * c
    exact mul_le_mul_of_nonneg_left (h _) (μ.wt_nonneg i)
  exact h'.trans_eq (μ.avg_const c)

/-- Left invariance for a real function. -/
theorem LeftInv.avg_real [Group G] [Fintype Y] [DecidableEq Y] {τ : G →* unitaryGroup Y ℂ} {ν : FinLaw G I}
    (hν : LeftInv τ ν) {f : G → ℝ} (hf : (fun g => (f g : ℂ)) ∈ moments τ) (h : G) :
    (ν.avg fun g => f (h * g)) = ν.avg f := by
  have e := congrArg Complex.re (hν h _ hf)
  rw [FinLaw.avg_re, FinLaw.avg_re] at e
  simpa only [Complex.ofReal_re] using e

/-- The error of a test bound is nonnegative. -/
theorem CloseReg.nonneg [Group G] [Fintype Y] [DecidableEq Y] [DecidableEq I] {J L : Type} [Fintype J] [DecidableEq J]
    [Fintype L] {τ : G →* unitaryGroup Y ℂ} {μ : FinLaw G I} {ν : FinLaw G J} {η : ℝ} {R : Matrix L I ℂ}
    {K : Matrix L J ℂ} (h : CloseReg τ μ ν η R K) (hconst : (fun _ : G => (1 : ℂ)) ∈ coeffs τ) : 0 ≤ η := by
  have h1 : vecNormSq ((μ.purify R fun _ => fun _ : Unit => (1 : ℂ)) - ν.purify K fun _ => fun _ : Unit => (1 : ℂ)) ≤
      2 * η * vecNormSq (fun _ : Unit => (1 : ℂ)) :=
    h.close Unit (fun _ _ => 1) (equivariant_const _) (isCoeff_const hconst _)
  have h2 : vecNormSq (fun _ : Unit => (1 : ℂ)) = 1 := by simp [vecNormSq]
  rw [h2, mul_one] at h1
  have h3 := (vecNormSq_nonneg _).trans h1
  linarith only [h3]

end Laws

/-! ## Moving a call to the other side -/

section Move

variable {G Z Z' I J K : Type} [Fintype Z] [Fintype Z'] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]

theorem star_purify_dotProduct_purify_mulVec (μ : FinLaw G I) {V : Matrix K I ℂ} (hV : Vᴴ * V = 1)
    (T : G → Matrix Z' Z ℂ) (b : G → Z' → ℂ) (ψ : G → Z → ℂ) :
    star (μ.purify V b) ⬝ᵥ μ.purify V (fun g => T g *ᵥ ψ g) =
      star (μ.purify V fun g => (T g)ᴴ *ᵥ b g) ⬝ᵥ μ.purify V ψ := by
  rw [μ.star_purify_dotProduct_purify_self hV, μ.star_purify_dotProduct_purify_self hV]
  exact congrArg (fun f : G → ℂ => μ.avg f) (funext fun g => (star_conjTranspose_mulVec_dotProduct (T g) (b g) (ψ g)).symm)

/-- A call `T` acts on the difference of two purifications. Moved to the left vector, it leaves two correction terms, and
in each of them the left vector is a difference of two purifications of one family. -/
theorem star_purify_dotProduct_sub_mulVec (μ : FinLaw G I) (ν : FinLaw G J) {V : Matrix K I ℂ} {V' : Matrix K J ℂ}
    (hV : Vᴴ * V = 1) (hV' : V'ᴴ * V' = 1) (T : G → Matrix Z' Z ℂ) (b : G → Z' → ℂ) (ψ : G → Z → ℂ) :
    star (ν.purify V' b) ⬝ᵥ (μ.purify V (fun g => T g *ᵥ ψ g) - ν.purify V' fun g => T g *ᵥ ψ g) =
      star (ν.purify V' fun g => (T g)ᴴ *ᵥ b g) ⬝ᵥ (μ.purify V ψ - ν.purify V' ψ) +
        star (μ.purify V (fun g => (T g)ᴴ *ᵥ b g) - ν.purify V' fun g => (T g)ᴴ *ᵥ b g) ⬝ᵥ μ.purify V ψ +
        star (ν.purify V' b - μ.purify V b) ⬝ᵥ μ.purify V (fun g => T g *ᵥ ψ g) := by
  have h₁ := star_purify_dotProduct_purify_mulVec μ hV T b ψ
  have h₂ := star_purify_dotProduct_purify_mulVec ν hV' T b ψ
  simp only [star_sub, sub_dotProduct, dotProduct_sub]
  linear_combination h₁ - h₂

end Move

/-! ## The second difference of the purifications -/

section Pair

variable {G Y X X' I₁ I₂ J L₁ L₂ : Type} [Fintype X] [Fintype X'] [Fintype I₁] [Fintype I₂] [Fintype J] [Fintype L₁]
  [Fintype L₂]

/-- The difference of the two purifications of the second variable, as a family in the first. -/
def defect (μ₂ : FinLaw G I₂) (R₂ : Matrix L₂ I₂ ℂ) (ν : FinLaw G J) (K₂ : Matrix L₂ J ℂ) (u : G → G → X → ℂ) :
    G → X × L₂ → ℂ :=
  fun g₁ => μ₂.purify R₂ (u g₁) - ν.purify K₂ (u g₁)

/-- The inner product of the ideal purification of `β` with the second difference of the purifications of `u`. -/
def pairCorr (μ₁ : FinLaw G I₁) (R₁ : Matrix L₁ I₁ ℂ) (μ₂ : FinLaw G I₂) (R₂ : Matrix L₂ I₂ ℂ) (ν : FinLaw G J)
    (K₁ : Matrix L₁ J ℂ) (K₂ : Matrix L₂ J ℂ) (β u : G → G → X → ℂ) : ℂ :=
  star (pur2 ν K₁ ν K₂ β) ⬝ᵥ (μ₁.purify R₁ (defect μ₂ R₂ ν K₂ u) - ν.purify K₁ (defect μ₂ R₂ ν K₂ u))

omit [Fintype X] [Fintype L₁] [Fintype L₂] in
theorem purify_defect (μ₁ : FinLaw G I₁) (R₁ : Matrix L₁ I₁ ℂ) (μ₂ : FinLaw G I₂) (R₂ : Matrix L₂ I₂ ℂ) (ν : FinLaw G J)
    (K₂ : Matrix L₂ J ℂ) (u : G → G → X → ℂ) :
    μ₁.purify R₁ (defect μ₂ R₂ ν K₂ u) = pur2 μ₁ R₁ μ₂ R₂ u - pur2 μ₁ R₁ ν K₂ u := by
  unfold defect pur2
  rw [FinLaw.purify_sub]

theorem pairCorr_eq (μ₁ : FinLaw G I₁) (R₁ : Matrix L₁ I₁ ℂ) (μ₂ : FinLaw G I₂) (R₂ : Matrix L₂ I₂ ℂ) (ν : FinLaw G J)
    (K₁ : Matrix L₁ J ℂ) (K₂ : Matrix L₂ J ℂ) (β u : G → G → X → ℂ) :
    pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ β u = star (pur2 ν K₁ ν K₂ β) ⬝ᵥ (pur2 μ₁ R₁ μ₂ R₂ u - pur2 μ₁ R₁ ν K₂ u -
      (pur2 ν K₁ μ₂ R₂ u - pur2 ν K₁ ν K₂ u)) := by
  rw [pairCorr, purify_defect, purify_defect]

/-- The roles of the two factors can be exchanged. -/
theorem pairCorr_flip (μ₁ : FinLaw G I₁) (R₁ : Matrix L₁ I₁ ℂ) (μ₂ : FinLaw G I₂) (R₂ : Matrix L₂ I₂ ℂ) (ν : FinLaw G J)
    (K₁ : Matrix L₁ J ℂ) (K₂ : Matrix L₂ J ℂ) (β u : G → G → X → ℂ) :
    pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ β u =
      pairCorr μ₂ R₂ μ₁ R₁ ν K₂ K₁ (fun g₂ g₁ => β g₁ g₂) (fun g₂ g₁ => u g₁ g₂) := by
  rw [pairCorr_eq, pairCorr_eq]
  unfold dotProduct
  refine Fintype.sum_equiv (regSwap X L₁ L₂) _ _ fun p => ?_
  obtain ⟨⟨i, k₂⟩, k₁⟩ := p
  show star (pur2 ν K₁ ν K₂ β ((i, k₂), k₁)) * (pur2 μ₁ R₁ μ₂ R₂ u ((i, k₂), k₁) - pur2 μ₁ R₁ ν K₂ u ((i, k₂), k₁) -
      (pur2 ν K₁ μ₂ R₂ u ((i, k₂), k₁) - pur2 ν K₁ ν K₂ u ((i, k₂), k₁))) =
    star (pur2 ν K₂ ν K₁ (fun g₂ g₁ => β g₁ g₂) ((i, k₁), k₂)) *
      (pur2 μ₂ R₂ μ₁ R₁ (fun g₂ g₁ => u g₁ g₂) ((i, k₁), k₂) - pur2 μ₂ R₂ ν K₁ (fun g₂ g₁ => u g₁ g₂) ((i, k₁), k₂) -
        (pur2 ν K₂ μ₁ R₁ (fun g₂ g₁ => u g₁ g₂) ((i, k₁), k₂) - pur2 ν K₂ ν K₁ (fun g₂ g₁ => u g₁ g₂) ((i, k₁), k₂)))
  rw [← pur2_flip ν K₁ ν K₂ β i k₁ k₂, ← pur2_flip μ₁ R₁ μ₂ R₂ u i k₁ k₂, ← pur2_flip ν K₁ μ₂ R₂ u i k₁ k₂,
    ← pur2_flip μ₁ R₁ ν K₂ u i k₁ k₂, ← pur2_flip ν K₁ ν K₂ u i k₁ k₂]
  ring

/-- `‖v − v'‖` for two purifications does not depend on the order of the registers. -/
theorem vecNormSq_pur2_sub_flip {I₁' I₂' : Type} [Fintype I₁'] [Fintype I₂'] (μ₁ : FinLaw G I₁) (V₁ : Matrix L₁ I₁ ℂ)
    (μ₂ : FinLaw G I₂) (V₂ : Matrix L₂ I₂ ℂ) (μ₁' : FinLaw G I₁') (V₁' : Matrix L₁ I₁' ℂ) (μ₂' : FinLaw G I₂')
    (V₂' : Matrix L₂ I₂' ℂ) (u : G → G → X → ℂ) :
    vecNormSq (pur2 μ₁ V₁ μ₂ V₂ u - pur2 μ₁' V₁' μ₂' V₂' u) =
      vecNormSq (pur2 μ₂ V₂ μ₁ V₁ (fun g₂ g₁ => u g₁ g₂) - pur2 μ₂' V₂' μ₁' V₁' fun g₂ g₁ => u g₁ g₂) := by
  rw [← vecNormSq_comp_equiv (regSwap X L₁ L₂)]
  congr 1
  funext p
  obtain ⟨⟨i, k₂⟩, k₁⟩ := p
  show pur2 μ₁ V₁ μ₂ V₂ u ((i, k₂), k₁) - pur2 μ₁' V₁' μ₂' V₂' u ((i, k₂), k₁) =
    pur2 μ₂ V₂ μ₁ V₁ (fun g₂ g₁ => u g₁ g₂) ((i, k₁), k₂) - pur2 μ₂' V₂' μ₁' V₁' (fun g₂ g₁ => u g₁ g₂) ((i, k₁), k₂)
  rw [pur2_flip μ₁ V₁ μ₂ V₂, pur2_flip μ₁' V₁' μ₂' V₂']

/-- The ideal purification of a family of vectors of norm at most `1` has norm at most `1`. -/
theorem vecNormSq_pur2_le_one [DecidableEq I₁] [DecidableEq I₂] (μ₁ : FinLaw G I₁) {V₁ : Matrix L₁ I₁ ℂ}
    (hV₁ : V₁ᴴ * V₁ = 1) (μ₂ : FinLaw G I₂) {V₂ : Matrix L₂ I₂ ℂ} (hV₂ : V₂ᴴ * V₂ = 1) {u : G → G → X → ℂ}
    (hu : ∀ g₁ g₂, vecNormSq (u g₁ g₂) ≤ 1) : vecNormSq (pur2 μ₁ V₁ μ₂ V₂ u) ≤ 1 := by
  rw [vecNormSq_pur2 μ₁ hV₁ μ₂ hV₂]
  exact μ₁.avg_le_of_le fun g₁ => μ₂.avg_le_of_le fun g₂ => hu g₁ g₂

variable [Group G] [Fintype Y] [DecidableEq Y] {τ : G →* unitaryGroup Y ℂ} [DecidableEq I₁] [DecidableEq I₂]
  [DecidableEq J] {μ₁ : FinLaw G I₁} {μ₂ : FinLaw G I₂} {ν : FinLaw G J} {η₁ η₂ : ℝ} {R₁ : Matrix L₁ I₁ ℂ}
  {K₁ : Matrix L₁ J ℂ} {R₂ : Matrix L₂ I₂ ℂ} {K₂ : Matrix L₂ J ℂ}

/-- **One factor changed.** If the second factor is ideal, the distance between the two choices of the first is at most
`√(2η₁)`, whatever the number of calls. -/
theorem sqrt_vecNormSq_oneSided₁_le (hν : LeftInv τ ν) (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁) (hη₁ : 0 ≤ η₁)
    (hK₂ : K₂ᴴ * K₂ = 1) {u : G → G → X → ℂ} (hu : Joint τ u) (nu : ∀ g₁ g₂, vecNormSq (u g₁ g₂) ≤ 1) :
    √(vecNormSq (pur2 μ₁ R₁ ν K₂ u - pur2 ν K₁ ν K₂ u)) ≤ √(2 * η₁) := by
  refine Real.sqrt_le_sqrt ?_
  have h : vecNormSq (pur2 μ₁ R₁ ν K₂ u - pur2 ν K₁ ν K₂ u) ≤ 2 * η₁ * vecNormSq (ν.purify K₂ (u 1)) :=
    h₁.close (X × L₂) (fun g₁ => ν.purify K₂ (u g₁)) (hu.equiv hν hK₂) (hu.coeff K₂)
  have h1 : vecNormSq (ν.purify K₂ (u 1)) ≤ 1 := by
    rw [ν.vecNormSq_purify hK₂]
    exact ν.avg_le_of_le fun g₂ => nu 1 g₂
  exact h.trans (mul_le_of_le_one_right (by linarith only [hη₁]) h1)

/-- `sqrt_vecNormSq_oneSided₁_le` with the factors exchanged. -/
theorem sqrt_vecNormSq_oneSided₂_le (hν : LeftInv τ ν) (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂) (hη₂ : 0 ≤ η₂)
    (hK₁ : K₁ᴴ * K₁ = 1) {u : G → G → X → ℂ} (hu : Joint τ u) (nu : ∀ g₁ g₂, vecNormSq (u g₁ g₂) ≤ 1) :
    √(vecNormSq (pur2 ν K₁ μ₂ R₂ u - pur2 ν K₁ ν K₂ u)) ≤ √(2 * η₂) := by
  rw [vecNormSq_pur2_sub_flip]
  exact sqrt_vecNormSq_oneSided₁_le hν h₂ hη₂ hK₁ hu.flip fun g₂ g₁ => nu g₁ g₂

omit [DecidableEq I₂] in
/-- **Moving a call to the first factor.** The call `M g₁` on the state `u` becomes `(M g₁)ᴴ` on the dual family `β`, up to
`2 √(2η₁) c`, where `c` bounds the distance between the two choices of the second factor. -/
theorem pairCorr_call₁_le (hν : LeftInv τ ν) (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁) (hη₁ : 0 ≤ η₁) (μ₂ : FinLaw G I₂)
    (R₂ : Matrix L₂ I₂ ℂ) [DecidableEq L₂] (hK₂ : K₂ᴴ * K₂ = 1) {β : G → G → X' → ℂ} {u : G → G → X → ℂ}
    (M : G → Matrix X' X ℂ) (hβ : Joint τ β) (nβ : ∀ g₁ g₂, vecNormSq (β g₁ g₂) ≤ 1)
    (hβ' : Joint τ fun g₁ g₂ => (M g₁)ᴴ *ᵥ β g₁ g₂) (nβ' : ∀ g₁ g₂, vecNormSq ((M g₁)ᴴ *ᵥ β g₁ g₂) ≤ 1) {c : ℝ}
    (hc : √(vecNormSq (pur2 μ₁ R₁ μ₂ R₂ u - pur2 μ₁ R₁ ν K₂ u)) ≤ c)
    (hc' : √(vecNormSq (pur2 μ₁ R₁ μ₂ R₂ (fun g₁ g₂ => M g₁ *ᵥ u g₁ g₂) -
      pur2 μ₁ R₁ ν K₂ fun g₁ g₂ => M g₁ *ᵥ u g₁ g₂)) ≤ c) :
    ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ β (fun g₁ g₂ => M g₁ *ᵥ u g₁ g₂)‖ ≤
      ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ => (M g₁)ᴴ *ᵥ β g₁ g₂) u‖ + 2 * √(2 * η₁) * c := by
  let T : G → Matrix (X' × L₂) (X × L₂) ℂ := fun g => M g ⊗ₖ (1 : Matrix L₂ L₂ ℂ)
  have eu : defect μ₂ R₂ ν K₂ (fun g₁ g₂ => M g₁ *ᵥ u g₁ g₂) = fun g => T g *ᵥ defect μ₂ R₂ ν K₂ u g := by
    funext g
    show μ₂.purify R₂ (fun g₂ => M g *ᵥ u g g₂) - ν.purify K₂ (fun g₂ => M g *ᵥ u g g₂) =
      (M g ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) *ᵥ (μ₂.purify R₂ (u g) - ν.purify K₂ (u g))
    rw [FinLaw.purify_mulVec, FinLaw.purify_mulVec, ← mulVec_sub]
  have eβ : (fun g => (T g)ᴴ *ᵥ ν.purify K₂ (β g)) = fun g => ν.purify K₂ fun g₂ => (M g)ᴴ *ᵥ β g g₂ := by
    funext g
    show (M g ⊗ₖ (1 : Matrix L₂ L₂ ℂ))ᴴ *ᵥ ν.purify K₂ (β g) = _
    rw [conjTranspose_kronecker, conjTranspose_one, ← FinLaw.purify_mulVec]
  have key := star_purify_dotProduct_sub_mulVec μ₁ ν h₁.hR h₁.hK T (fun g => ν.purify K₂ (β g)) (defect μ₂ R₂ ν K₂ u)
  rw [eβ, ← eu] at key
  rw [← purify_defect] at hc hc'
  have d₁ : √(vecNormSq ((μ₁.purify R₁ fun g => ν.purify K₂ fun g₂ => (M g)ᴴ *ᵥ β g g₂) -
      ν.purify K₁ fun g => ν.purify K₂ fun g₂ => (M g)ᴴ *ᵥ β g g₂)) ≤ √(2 * η₁) :=
    sqrt_vecNormSq_oneSided₁_le hν h₁ hη₁ hK₂ hβ' nβ'
  have d₂ : √(vecNormSq ((ν.purify K₁ fun g => ν.purify K₂ (β g)) - μ₁.purify R₁ fun g => ν.purify K₂ (β g))) ≤
      √(2 * η₁) := by
    rw [vecNormSq_sub_comm]
    exact sqrt_vecNormSq_oneSided₁_le hν h₁ hη₁ hK₂ hβ nβ
  have b₁ := (norm_star_dotProduct_le _ _).trans (mul_le_mul d₁ hc (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have b₂ := (norm_star_dotProduct_le _ _).trans (mul_le_mul d₂ hc' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  -- by definition the left side and the first term on the right are the two values of `pairCorr`
  have key' : pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ β (fun g₁ g₂ => M g₁ *ᵥ u g₁ g₂) =
      pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ => (M g₁)ᴴ *ᵥ β g₁ g₂) u + _ + _ := key
  rw [key']
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith only [b₁, b₂]

omit [DecidableEq I₁] in
/-- **Moving a call to the second factor**: `pairCorr_call₁_le` with the factors exchanged. -/
theorem pairCorr_call₂_le (hν : LeftInv τ ν) (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂) (hη₂ : 0 ≤ η₂) (μ₁ : FinLaw G I₁)
    (R₁ : Matrix L₁ I₁ ℂ) [DecidableEq L₁] (hK₁ : K₁ᴴ * K₁ = 1) {β : G → G → X' → ℂ} {u : G → G → X → ℂ}
    (M : G → Matrix X' X ℂ) (hβ : Joint τ β) (nβ : ∀ g₁ g₂, vecNormSq (β g₁ g₂) ≤ 1)
    (hβ' : Joint τ fun g₁ g₂ => (M g₂)ᴴ *ᵥ β g₁ g₂) (nβ' : ∀ g₁ g₂, vecNormSq ((M g₂)ᴴ *ᵥ β g₁ g₂) ≤ 1) {c : ℝ}
    (hc : √(vecNormSq (pur2 μ₁ R₁ μ₂ R₂ u - pur2 ν K₁ μ₂ R₂ u)) ≤ c)
    (hc' : √(vecNormSq (pur2 μ₁ R₁ μ₂ R₂ (fun g₁ g₂ => M g₂ *ᵥ u g₁ g₂) -
      pur2 ν K₁ μ₂ R₂ fun g₁ g₂ => M g₂ *ᵥ u g₁ g₂)) ≤ c) :
    ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ β (fun g₁ g₂ => M g₂ *ᵥ u g₁ g₂)‖ ≤
      ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ => (M g₂)ᴴ *ᵥ β g₁ g₂) u‖ + 2 * √(2 * η₂) * c := by
  rw [vecNormSq_pur2_sub_flip] at hc hc'
  rw [pairCorr_flip μ₁ R₁ μ₂ R₂ ν K₁ K₂ β, pairCorr_flip μ₁ R₁ μ₂ R₂ ν K₁ K₂ _ u]
  exact pairCorr_call₁_le hν h₂ hη₂ μ₁ R₁ hK₁ (β := fun g₂ g₁ => β g₁ g₂) (u := fun g₂ g₁ => u g₁ g₂) M hβ.flip
    (fun g₂ g₁ => nβ g₁ g₂) hβ'.flip (fun g₂ g₁ => nβ' g₁ g₂) hc hc'

/-- **The start.** For a constant state the second difference is a product of two differences. -/
theorem pairCorr_const_le (hconst : (fun _ : G => (1 : ℂ)) ∈ coeffs τ) (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁) (hη₁ : 0 ≤ η₁)
    (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂) {v : X → ℂ} (hv : vecNormSq v = 1) {β : G → G → X → ℂ}
    (nβ : ∀ g₁ g₂, vecNormSq (β g₁ g₂) ≤ 1) :
    ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ β fun _ _ => v‖ ≤ √(2 * η₁) * √(2 * η₂) := by
  let ξ : X × L₂ → ℂ := (μ₂.purify R₂ fun _ => v) - ν.purify K₂ fun _ => v
  have hξ : vecNormSq ξ ≤ 2 * η₂ := by
    have h : vecNormSq ξ ≤ 2 * η₂ * vecNormSq v := h₂.close X (fun _ => v) (equivariant_const v) (isCoeff_const hconst v)
    rwa [hv, mul_one] at h
  have hD : vecNormSq ((μ₁.purify R₁ fun _ => ξ) - ν.purify K₁ fun _ => ξ) ≤ 2 * η₁ * vecNormSq ξ :=
    h₁.close (X × L₂) (fun _ => ξ) (equivariant_const ξ) (isCoeff_const hconst ξ)
  have h2η : 0 ≤ 2 * η₁ := by linarith only [hη₁]
  have hD' : √(vecNormSq ((μ₁.purify R₁ fun _ => ξ) - ν.purify K₁ fun _ => ξ)) ≤ √(2 * η₁) * √(2 * η₂) := by
    refine (Real.sqrt_le_sqrt hD).trans ?_
    rw [Real.sqrt_mul h2η]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hξ) (Real.sqrt_nonneg _)
  have hβ : √(vecNormSq (pur2 ν K₁ ν K₂ β)) ≤ 1 :=
    Real.sqrt_le_one.2 (vecNormSq_pur2_le_one ν h₁.hK ν h₂.hK nβ)
  have h : ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ β fun _ _ => v‖ ≤ √(vecNormSq (pur2 ν K₁ ν K₂ β)) *
      √(vecNormSq ((μ₁.purify R₁ fun _ => ξ) - ν.purify K₁ fun _ => ξ)) := norm_star_dotProduct_le _ _
  exact h.trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hβ).trans hD')

end Pair

end Rqc.Cascade

end

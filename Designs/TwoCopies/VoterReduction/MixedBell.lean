import Designs.Model.TwoQueries.Statement

/-!
# Strong designs, mixed types: rank-one projectors and Bell-type effects

* `proj v = |v⟩⟨v|`, positive semidefinite, with `W |v⟩⟨v| Wᴴ = |W v⟩⟨W v|`;
* for an orthonormal family `e` (`Orth e`) and a finite set `A` of labels, `effect e A = ∑_{s ∈ A} |e_s⟩⟨e_s|`
  satisfies `0 ≤ E ≤ 1` (`effect_posSemidef`, `one_sub_effect_posSemidef`) and `Re tr(E |e_t⟩⟨e_t|) = [t ∈ A]`
  (`re_trace_effect_proj`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongDesign

variable {B σ : Type*} [Fintype B] [DecidableEq σ]

/-- The rank-one operator `|v⟩⟨v|`. -/
def proj (v : B → ℂ) : Matrix B B ℂ := Matrix.vecMulVec v (star v)

omit [Fintype B] in
theorem proj_apply (v : B → ℂ) (i j : B) : proj v i j = v i * star (v j) := rfl

theorem proj_posSemidef (v : B → ℂ) : (proj v).PosSemidef := Matrix.posSemidef_vecMulVec_self_star v

theorem proj_conjTranspose (v : B → ℂ) : (proj v)ᴴ = proj v := (proj_posSemidef v).1

theorem proj_trace (v : B → ℂ) : (proj v).trace = ∑ i, v i * star (v i) := by
  simp [Matrix.trace, proj_apply]

theorem conj_proj (W : Matrix B B ℂ) (v : B → ℂ) : W * proj v * Wᴴ = proj (W *ᵥ v) := by
  unfold proj
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

/-- `v ↦ ⟨a, b⟩ = ∑ conj(a) b` is `δ` on an orthonormal family. -/
def Orth (e : σ → B → ℂ) : Prop :=
  ∀ t t', ∑ p, star (e t p) * e t' p = if t = t' then 1 else 0

theorem proj_mul_proj (a b : B → ℂ) :
    proj a * proj b = (∑ k, star (a k) * b k) • Matrix.of fun i j => a i * star (b j) := by
  ext i j
  simp only [Matrix.mul_apply, proj_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem proj_mul_proj_of_orth {e : σ → B → ℂ} (he : Orth e) (s t : σ) :
    proj (e s) * proj (e t) = if s = t then proj (e t) else 0 := by
  rw [proj_mul_proj, he]
  split_ifs with h
  · subst h; simp [proj, Matrix.vecMulVec]
  · simp

/-- `∑_{s ∈ A} |e_s⟩⟨e_s|`. -/
def effect (e : σ → B → ℂ) (A : Finset σ) : Matrix B B ℂ := ∑ s ∈ A, proj (e s)

omit [DecidableEq σ] in
theorem effect_posSemidef (e : σ → B → ℂ) (A : Finset σ) : (effect e A).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => proj_posSemidef _

theorem effect_mul_self {e : σ → B → ℂ} (he : Orth e) (A : Finset σ) :
    effect e A * effect e A = effect e A := by
  unfold effect
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mul_sum]
  simp_rw [proj_mul_proj_of_orth he]
  rw [Finset.sum_ite_eq]; simp only [hs, ↓reduceIte]

theorem one_sub_effect_posSemidef [DecidableEq B] {e : σ → B → ℂ} (he : Orth e) (A : Finset σ) :
    ((1 : Matrix B B ℂ) - effect e A).PosSemidef := by
  have h1 : (effect e A)ᴴ = effect e A := (effect_posSemidef e A).1
  have h2 : ((1 : Matrix B B ℂ) - effect e A)ᴴ * ((1 : Matrix B B ℂ) - effect e A) =
      (1 : Matrix B B ℂ) - effect e A := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h1]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, effect_mul_self he]
    abel
  rw [← h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem re_trace_effect_proj {e : σ → B → ℂ} (he : Orth e) (A : Finset σ) (t : σ) :
    (effect e A * proj (e t)).trace.re = if t ∈ A then 1 else 0 := by
  unfold effect
  rw [Finset.sum_mul, Matrix.trace_sum]
  simp_rw [proj_mul_proj_of_orth he]
  have : ∀ s ∈ A, (if s = t then proj (e t) else (0 : Matrix B B ℂ)).trace = if s = t then 1 else 0 := by
    intro s _
    split_ifs with h
    · rw [proj_trace]
      have := he t t
      simp only [ite_true] at this
      simpa [mul_comm] using this
    · simp
  rw [Finset.sum_congr rfl this, Complex.re_sum]
  have hre : ∀ s : σ, (if s = t then (1 : ℂ) else 0).re = if s = t then 1 else 0 := by
    intro s; split_ifs <;> simp
  simp_rw [hre]
  rw [Finset.sum_ite_eq']

end StrongDesign

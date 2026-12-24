import Mathlib

/-!
# The transfer matrix of two overlapping edge twirls: definitions

On three sites, the product of the two edge twirls at order `t` acts on the span of the vectors `|α⟩ ⊗ |β⟩ ⊗ |β⟩`, with
`α, β` permutations of the `t` copies. In these coordinates it is the map `transfer`, a rational linear map on matrices
indexed by permutations.

* `cyc σ`: the number of cycles of `σ`, fixed points included;
* `permGram d t`: the matrix `d ^ cyc (π⁻¹ σ)`;
* `transfer q W`: the map `X ↦ ((Y G) ⊙ G) W`, `Y = W ((G X) ⊙ G)`, with `G = permGram q t` and `W` the inverse of
  `permGram (q²) t`;
* `TraceCriterion q t k`: the trace of the `k`-th power of the transfer map, minus the contribution of the known
  eigenvalues `1` (`t!` times) and `f = (q / (q² + 1))²` (`(t choose 2) t!` times), is at most `f ^ k`.
-/

open Matrix Equiv

namespace PathGap

/-- The number of cycles of a permutation of `Fin t`, fixed points included. It equals `Rqc.Weingarten.numCycles`; this form can be
evaluated by `decide`. -/
def cyc {t : ℕ} (σ : Perm (Fin t)) : ℕ := σ.cycleType.card + (Finset.univ.filter fun i => σ i = i).card

/-- The number of cycles is invariant under inversion. -/
theorem cyc_inv {t : ℕ} (σ : Perm (Fin t)) : cyc σ⁻¹ = cyc σ := by
  unfold cyc
  rw [Perm.cycleType_inv]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Perm.inv_eq_iff_eq]
  exact eq_comm

/-- The matrix `d ^ cyc (π⁻¹ σ)`, indexed by permutations of `t` copies. -/
def permGram (d t : ℕ) : Matrix (Perm (Fin t)) (Perm (Fin t)) ℚ := Matrix.of fun π σ => (d : ℚ) ^ cyc (π⁻¹ * σ)

/-- The transfer map `X ↦ ((Y G) ⊙ G) W`, where `Y = W ((G X) ⊙ G)` and `G = permGram q t`. -/
def transfer (q : ℕ) {t : ℕ} (W : Matrix (Perm (Fin t)) (Perm (Fin t)) ℚ) :
    Matrix (Perm (Fin t)) (Perm (Fin t)) ℚ →ₗ[ℚ] Matrix (Perm (Fin t)) (Perm (Fin t)) ℚ where
  toFun X := (((W * ((permGram q t * X) ⊙ permGram q t)) * permGram q t) ⊙ permGram q t) * W
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_hadamard]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_hadamard, RingHom.id_apply]

/-- `f = (q / (q² + 1))²`. -/
def overlapSq (q : ℕ) : ℚ := ((q : ℚ) / ((q : ℚ) ^ 2 + 1)) ^ 2

/-- The trace criterion of order `t` with exponent `k`. -/
def TraceCriterion (q t k : ℕ) : Prop :=
  ∃ W : Matrix (Perm (Fin t)) (Perm (Fin t)) ℚ, W * permGram (q ^ 2) t = 1 ∧
    LinearMap.trace ℚ _ (transfer q W ^ k) - (t.factorial : ℚ) - (t.choose 2 : ℚ) * t.factorial * overlapSq q ^ k ≤
      overlapSq q ^ k

end PathGap

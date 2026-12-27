import Designs.Operational.Coherent.LocalInvariance
import RqcLean.Haar.Twirl2Operator

/-!
# The commutant of one-site unitaries on two copies

For two copies of the register, `true` stands for the representation `a ⊗ a` and `false` for `a ⊗ ā`. On one site each of them
has a commutant that is spanned by two orthogonal projections `siteProj q c b`: onto symmetric and antisymmetric vectors for
`a ⊗ a`, onto the maximally entangled state and its complement for `a ⊗ ā`. On `n` sites the commutant of all one-site
unitaries is spanned by their products `pairProj c σ`, `σ : Fin n → Bool`. In particular it is commutative; this is why two
queries are special.

* `pairProj_*`: the `pairProj c σ` are real symmetric orthogonal projections with sum `1`, of trace `pairDim c σ > 0`, and
  their partial traces over one copy are multiples of the identity.
* `eq_sum_pairProj_of_invariant`: a matrix that commutes with all one-site unitaries is a combination of the `pairProj c σ`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment

variable {n q : ℕ}

/-- The two projections on `ℂ^q ⊗ ℂ^q`. For `c = true`: `(1 ± swap)/2`, with `+` for `b = true`. For `c = false`: the projection
onto the maximally entangled state for `b = true`, and its complement for `b = false`. -/
def siteProj (q : ℕ) (c b : Bool) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ :=
  Matrix.of fun x y =>
    let s : ℝ := if c then (if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0) else (if x.1 = x.2 ∧ y.1 = y.2 then 1 / q else 0)
    let e : ℝ := if x = y then 1 else 0
    if c then (if b then (e + s) / 2 else (e - s) / 2) else (if b then s else e - s)

/-- Two copies of the register. -/
abbrev RegPair (n q : ℕ) := Reg n q × Reg n q

/-- The product of the one-site projections `siteProj q c (σ i)`. -/
def pairProj (c : Bool) (σ : Fin n → Bool) : Matrix (RegPair n q) (RegPair n q) ℝ :=
  Matrix.of fun X Y => ∏ i, siteProj q c (σ i) (X.1 i, X.2 i) (Y.1 i, Y.2 i)

/-- The rank of `pairProj c σ`. -/
def pairDim (q : ℕ) (c : Bool) (σ : Fin n → Bool) : ℝ := ∏ i, (siteProj q c (σ i)).trace

/-- `U ⊗ U` for `c = true`, `U ⊗ Ū` for `c = false`. -/
def twoCopy {ι : Type} (c : Bool) (U : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun X Y => U X.1 Y.1 * if c then U X.2 Y.2 else star (U X.2 Y.2)

theorem twoCopy_mul {ι : Type} [Fintype ι] (c : Bool) (A B : Matrix ι ι ℂ) :
    twoCopy c (A * B) = twoCopy c A * twoCopy c B := by
  sorry

theorem twoCopy_isometry {ι : Type} [Fintype ι] [DecidableEq ι] (c : Bool) (U : UG ι) :
    (twoCopy c (U : Matrix ι ι ℂ))ᴴ * twoCopy c (U : Matrix ι ι ℂ) = 1 := by
  sorry

theorem twoCopy_coisometry {ι : Type} [Fintype ι] [DecidableEq ι] (c : Bool) (U : UG ι) :
    twoCopy c (U : Matrix ι ι ℂ) * (twoCopy c (U : Matrix ι ι ℂ))ᴴ = 1 := by
  sorry

theorem siteProj_trace_pos (hq : 2 ≤ q) (c b : Bool) : 0 < (siteProj q c b).trace := by
  sorry

theorem pairDim_pos (hq : 2 ≤ q) (c : Bool) (σ : Fin n → Bool) : 0 < pairDim q c σ := by
  sorry

theorem pairProj_symm (c : Bool) (σ : Fin n → Bool) (X Y : RegPair n q) : pairProj c σ X Y = pairProj c σ Y X := by
  sorry

theorem pairProj_mul_self (hq : 2 ≤ q) (c : Bool) (σ : Fin n → Bool) :
    pairProj (q := q) c σ * pairProj c σ = pairProj c σ := by
  sorry

theorem sum_pairProj (c : Bool) : ∑ σ : Fin n → Bool, pairProj (q := q) c σ = 1 := by
  sorry

theorem trace_pairProj (c : Bool) (σ : Fin n → Bool) : (pairProj (q := q) c σ).trace = pairDim q c σ := by
  sorry

/-- The partial trace over the second copy. -/
theorem sum_pairProj_snd (hq : 2 ≤ q) (c : Bool) (σ : Fin n → Bool) (x x' : Reg n q) :
    ∑ y, pairProj c σ (x, y) (x', y) = if x = x' then pairDim q c σ / (q : ℝ) ^ n else 0 := by
  sorry

/-- The partial trace over the first copy. -/
theorem sum_pairProj_fst (hq : 2 ≤ q) (c : Bool) (σ : Fin n → Bool) (x x' : Reg n q) :
    ∑ y, pairProj c σ (y, x) (y, x') = if x = x' then pairDim q c σ / (q : ℝ) ^ n else 0 := by
  sorry

/-- One site: a matrix that commutes with `a ⊗ a` (or with `a ⊗ ā`) is a combination of the two projections. -/
theorem eq_sum_siteProj_of_invariant (hq : 2 ≤ q) (c : Bool) (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (hA : ∀ a : UG (Fin q), twoCopy c (a : Matrix (Fin q) (Fin q) ℂ) * A * (twoCopy c (a : Matrix (Fin q) (Fin q) ℂ))ᴴ = A)
    (x y : Fin q × Fin q) :
    A x y = ∑ b, ((∑ u, ∑ v, (siteProj q c b v u : ℂ) * A u v) / ((siteProj q c b).trace : ℂ)) * siteProj q c b x y := by
  sorry

/-- **The commutant of all one-site unitaries on two copies.** -/
theorem eq_sum_pairProj_of_invariant (hq : 2 ≤ q) (c : Bool) (A : Matrix (RegPair n q) (RegPair n q) ℂ)
    (hA : ∀ (k : Fin n) (a : UG (Fin q)), twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) * A *
      (twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ))ᴴ = A) (X Y : RegPair n q) :
    A X Y = ∑ σ, ((∑ U, ∑ V, (pairProj c σ V U : ℂ) * A U V) / (pairDim q c σ : ℂ)) * pairProj c σ X Y := by
  sorry

end ApproxDesign

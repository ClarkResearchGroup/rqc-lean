import Designs.Operational.Coherent.PureState
import Designs.Operational.Coherent.QuadraticForm

/-!
# For two queries coherent and strong designs are the same

* `isCoherentDesign_two_of_locallyInvariant`: a strong 2-design that is locally invariant is a coherent 2-design, with the
  same error.
* `coherentIffStrongTwo`: the statement `CoherentIffStrongTwo`.

## Proof

The final state of the purified experiment is `ψ = ψ₊ + ψ₋ + ψ₀ + φ₊ + φ₋ + χ` (`TwoQueryParts`): both queries forward (`U` or
`Uᵀ`), both backward (`U†` or `Ū`), one of each kind, exactly one query (forward or backward), no query. Under `U ↦ ζ U` they
get the phases `ζ², ζ⁻², 1, ζ, ζ⁻¹, 1`. With `ζ` a fifth root of unity, terms of different phases do not interfere on average.
`φ±` contribute the same under `ν` and under Haar because their second moments are `E U ⊗ Ū`, and so do `χ` and the
interference of `χ` with `ψ₀`. The gains of `ψ₊, ψ₋, ψ₀` are bounded by `gain_le`, and the Haar expectations of their squared
norms add up to at most `1`; `χ` is orthogonal to `ψ₀` because the memory tells whether the last query was skipped.
-/

open Matrix MeasureTheory Rqc.Cascade
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment
open StrongKDesign

variable {n q : ℕ}

/-! ## Finite sums -/

section Sums

variable {A B K : Type} [Fintype A] [Fintype B] [Fintype K]

private theorem sum_congr₂ {f g : A → B → ℂ} (h : ∀ a b, f a b = g a b) : ∑ a, ∑ b, f a b = ∑ a, ∑ b, g a b :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h a b

private theorem sum_mul_zero₂ (t : A → B → ℂ) : ∑ a, ∑ b, t a b * (0 : ℂ) = 0 :=
  Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => mul_zero (t a b)

private theorem star_sum_mul_zero₂ (t : A → B → ℂ) : star (∑ a, ∑ b, t a b * (0 : ℂ)) = 0 := by
  rw [sum_mul_zero₂ t, star_zero]

private theorem star_sum₂ (f : A → B → ℂ) : star (∑ a, ∑ b, f a b) = ∑ a, ∑ b, star (f a b) := by
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_sum]

private theorem mul_sum₂ (c : ℂ) (f : A → B → ℂ) : c * ∑ a, ∑ b, f a b = ∑ a, ∑ b, c * f a b := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

private theorem sum_mul_add₃ (s a b c : K → ℂ) :
    ∑ k, s k * (a k + b k + c k) = ∑ k, s k * a k + ∑ k, s k * b k + ∑ k, s k * c k := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem sum_mul_sum₂ (a : K → ℂ) (S : A → B → ℂ) (F : K → A → B → ℂ) :
    ∑ k, a k * ∑ i, ∑ j, S i j * F k i j = ∑ i, ∑ j, S i j * ∑ k, a k * F k i j := by
  calc ∑ k, a k * ∑ i, ∑ j, S i j * F k i j
      = ∑ k, ∑ i, ∑ j, S i j * (a k * F k i j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_sum₂]
        exact sum_congr₂ fun i j => by ring
    _ = ∑ i, ∑ k, ∑ j, S i j * (a k * F k i j) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, S i j * (a k * F k i j) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, S i j * ∑ k, a k * F k i j := by
        refine sum_congr₂ fun i j => ?_
        rw [Finset.mul_sum]

private theorem sum_range_five {R : Type} [AddCommMonoid R] (f : ℕ → R) :
    ∑ k ∈ Finset.range 5, f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem sum_one_mul (x : ι) (d : ι → ℂ) : ∑ y, (1 : Matrix ι ι ℂ) x y * d y = d x := by
  rw [Finset.sum_eq_single x]
  · rw [Matrix.one_apply_eq, one_mul]
  · intro y _ hy
    rw [Matrix.one_apply_ne (Ne.symm hy), zero_mul]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

private theorem sum_one_row (S : ι → ι → ℂ) (g : ι → ℂ) (x : ι) :
    ∑ i, ∑ j, S i j * (if x = i then g j else 0) = ∑ y, S x y * g y := by
  rw [Finset.sum_eq_single x]
  · exact Finset.sum_congr rfl fun j _ => by rw [ite_eq_left (rfl : x = x)]
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (Ne.symm hi), mul_zero]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

private theorem sum_one_col (S : ι → ι → ℂ) (g : ι → ℂ) (x : ι) :
    ∑ i, ∑ j, S i j * (if x = j then g i else 0) = ∑ y, S y x * g y :=
  calc ∑ i, ∑ j, S i j * (if x = j then g i else 0)
      = ∑ j, ∑ i, S i j * (if x = j then g i else 0) := Finset.sum_comm
    _ = ∑ y, S y x * g y := sum_one_row (fun a b => S b a) g x

private theorem sum_pair_ite (x : ι) (Φ : ι → ι × ι → ℂ) :
    ∑ X : ι × ι, ∑ Y : ι × ι, (if x = X.2 then Φ X.1 Y else 0) = ∑ i, ∑ Y : ι × ι, Φ i Y := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun Y _ => ?_
    show (if x = x then Φ i Y else 0) = Φ i Y
    rw [ite_eq_left (rfl : x = x)]
  · intro k _ hk
    refine Finset.sum_eq_zero fun Y _ => ?_
    show (if x = k then Φ i Y else 0) = 0
    rw [ite_eq_right (Ne.symm hk)]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- The last query acts on the second copy, and its output index is the row. -/
private theorem sum_snd_row (T S : ι → ι → ℂ) (G : ι → ι → ι → ℂ) (x : ι) :
    ∑ X : ι × ι, ∑ Y : ι × ι, T X.1 Y.1 * S X.2 Y.2 * (if x = X.2 then G Y.2 X.1 Y.1 else 0) =
      ∑ y, S x y * ∑ i, ∑ j, T i j * G y i j := by
  have hl : ∀ X Y : ι × ι, T X.1 Y.1 * S X.2 Y.2 * (if x = X.2 then G Y.2 X.1 Y.1 else 0) =
      if x = X.2 then T X.1 Y.1 * S x Y.2 * G Y.2 X.1 Y.1 else 0 := by
    intro X Y
    by_cases h : x = X.2
    · rw [ite_eq_left h, ite_eq_left h, ← h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  calc ∑ X : ι × ι, ∑ Y : ι × ι, T X.1 Y.1 * S X.2 Y.2 * (if x = X.2 then G Y.2 X.1 Y.1 else 0)
      = ∑ X : ι × ι, ∑ Y : ι × ι, (if x = X.2 then T X.1 Y.1 * S x Y.2 * G Y.2 X.1 Y.1 else 0) := sum_congr₂ hl
    _ = ∑ i, ∑ Y : ι × ι, T i Y.1 * S x Y.2 * G Y.2 i Y.1 :=
        sum_pair_ite x fun i Y => T i Y.1 * S x Y.2 * G Y.2 i Y.1
    _ = ∑ i, ∑ y, ∑ j, T i j * S x y * G y i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fintype.sum_prod_type_right]
    _ = ∑ y, ∑ i, ∑ j, T i j * S x y * G y i j := Finset.sum_comm
    _ = ∑ y, S x y * ∑ i, ∑ j, T i j * G y i j := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_sum₂]
        exact sum_congr₂ fun i j => by ring

/-- The last query acts on the second copy, and its output index is the column. -/
private theorem sum_snd_col (T S : ι → ι → ℂ) (G : ι → ι → ι → ℂ) (x : ι) :
    ∑ X : ι × ι, ∑ Y : ι × ι, T X.1 Y.1 * S X.2 Y.2 * (if x = Y.2 then G X.2 X.1 Y.1 else 0) =
      ∑ y, S y x * ∑ i, ∑ j, T i j * G y i j :=
  calc ∑ X : ι × ι, ∑ Y : ι × ι, T X.1 Y.1 * S X.2 Y.2 * (if x = Y.2 then G X.2 X.1 Y.1 else 0)
      = ∑ Y : ι × ι, ∑ X : ι × ι, T X.1 Y.1 * S X.2 Y.2 * (if x = Y.2 then G X.2 X.1 Y.1 else 0) := Finset.sum_comm
    _ = ∑ y, S y x * ∑ j, ∑ i, T i j * G y i j :=
        sum_snd_row (fun a b => T b a) (fun a b => S b a) (fun y j i => G y i j) x
    _ = ∑ y, S y x * ∑ i, ∑ j, T i j * G y i j :=
        Finset.sum_congr rfl fun y _ => congrArg (fun r : ℂ => S y x * r) Finset.sum_comm

omit [DecidableEq ι] in
private theorem sum_pair_swap (H : ι × ι → ι × ι → ℂ) :
    ∑ X : ι × ι, ∑ Y : ι × ι, H (X.2, X.1) (Y.2, Y.1) = ∑ X : ι × ι, ∑ Y : ι × ι, H X Y :=
  calc ∑ X : ι × ι, ∑ Y : ι × ι, H (X.2, X.1) (Y.2, Y.1)
      = ∑ X : ι × ι, ∑ Y : ι × ι, H (X.2, X.1) Y :=
        Finset.sum_congr rfl fun X _ => (Equiv.prodComm ι ι).sum_comp fun Y => H (X.2, X.1) Y
    _ = ∑ X : ι × ι, ∑ Y : ι × ι, H X Y := (Equiv.prodComm ι ι).sum_comp fun X => ∑ Y : ι × ι, H X Y

/-- The last query acts on the first copy, and its output index is the row. -/
private theorem sum_fst_row (S T : ι → ι → ℂ) (G : ι → ι → ι → ℂ) (x : ι) :
    ∑ X : ι × ι, ∑ Y : ι × ι, S X.1 Y.1 * T X.2 Y.2 * (if x = X.1 then G Y.1 X.2 Y.2 else 0) =
      ∑ y, S x y * ∑ i, ∑ j, T i j * G y i j :=
  calc ∑ X : ι × ι, ∑ Y : ι × ι, S X.1 Y.1 * T X.2 Y.2 * (if x = X.1 then G Y.1 X.2 Y.2 else 0)
      = ∑ X : ι × ι, ∑ Y : ι × ι, S X.2 Y.2 * T X.1 Y.1 * (if x = X.2 then G Y.2 X.1 Y.1 else 0) :=
        (sum_pair_swap fun X Y => S X.1 Y.1 * T X.2 Y.2 * (if x = X.1 then G Y.1 X.2 Y.2 else 0)).symm
    _ = ∑ X : ι × ι, ∑ Y : ι × ι, T X.1 Y.1 * S X.2 Y.2 * (if x = X.2 then G Y.2 X.1 Y.1 else 0) :=
        sum_congr₂ fun X Y => by rw [mul_comm (S X.2 Y.2) (T X.1 Y.1)]
    _ = ∑ y, S x y * ∑ i, ∑ j, T i j * G y i j := sum_snd_row T S G x

/-- The last query acts on the first copy, and its output index is the column. -/
private theorem sum_fst_col (S T : ι → ι → ℂ) (G : ι → ι → ι → ℂ) (x : ι) :
    ∑ X : ι × ι, ∑ Y : ι × ι, S X.1 Y.1 * T X.2 Y.2 * (if x = Y.1 then G X.1 X.2 Y.2 else 0) =
      ∑ y, S y x * ∑ i, ∑ j, T i j * G y i j :=
  calc ∑ X : ι × ι, ∑ Y : ι × ι, S X.1 Y.1 * T X.2 Y.2 * (if x = Y.1 then G X.1 X.2 Y.2 else 0)
      = ∑ X : ι × ι, ∑ Y : ι × ι, S X.2 Y.2 * T X.1 Y.1 * (if x = Y.2 then G X.2 X.1 Y.1 else 0) :=
        (sum_pair_swap fun X Y => S X.1 Y.1 * T X.2 Y.2 * (if x = Y.1 then G X.1 X.2 Y.2 else 0)).symm
    _ = ∑ X : ι × ι, ∑ Y : ι × ι, T X.1 Y.1 * S X.2 Y.2 * (if x = Y.2 then G X.2 X.1 Y.1 else 0) :=
        sum_congr₂ fun X Y => by rw [mul_comm (S X.2 Y.2) (T X.1 Y.1)]
    _ = ∑ y, S y x * ∑ i, ∑ j, T i j * G y i j := sum_snd_col T S G x

end Sums

/-! ## The entries of two copies -/

section Entries

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
private theorem twoCopy_true_apply (U : Matrix ι ι ℂ) (X Y : ι × ι) :
    twoCopy true U X Y = U X.1 Y.1 * U X.2 Y.2 := by
  show U X.1 Y.1 * (if (true = true) then U X.2 Y.2 else star (U X.2 Y.2)) = U X.1 Y.1 * U X.2 Y.2
  rw [ite_eq_left (rfl : true = true)]

omit [Fintype ι] in
private theorem twoCopy_false_apply (U : Matrix ι ι ℂ) (X Y : ι × ι) :
    twoCopy false U X Y = U X.1 Y.1 * star (U X.2 Y.2) := by
  show U X.1 Y.1 * (if (false = true) then U X.2 Y.2 else star (U X.2 Y.2)) = U X.1 Y.1 * star (U X.2 Y.2)
  rw [ite_eq_right (by decide : ¬ (false = true))]

private theorem sum_twoCopy_true (U : Matrix ι ι ℂ) (w : ι × ι → ι × ι → ℂ) :
    ∑ X : ι × ι, ∑ Y : ι × ι, twoCopy true U X Y * w X Y =
      ∑ X : ι × ι, ∑ Y : ι × ι, U X.1 Y.1 * U X.2 Y.2 * w X Y :=
  sum_congr₂ fun X Y => by rw [twoCopy_true_apply]

private theorem sum_twoCopy_false (U : Matrix ι ι ℂ) (w : ι × ι → ι × ι → ℂ) :
    ∑ X : ι × ι, ∑ Y : ι × ι, twoCopy false U X Y * w X Y =
      ∑ X : ι × ι, ∑ Y : ι × ι, U X.1 Y.1 * star (U X.2 Y.2) * w X Y :=
  sum_congr₂ fun X Y => by rw [twoCopy_false_apply]

private theorem star_sum_twoCopy_true (U : Matrix ι ι ℂ) (w : ι × ι → ι × ι → ℂ) :
    star (∑ X : ι × ι, ∑ Y : ι × ι, twoCopy true U X Y * w X Y) =
      ∑ X : ι × ι, ∑ Y : ι × ι, star (U X.1 Y.1) * star (U X.2 Y.2) * star (w X Y) := by
  rw [star_sum₂]
  exact sum_congr₂ fun X Y => by rw [twoCopy_true_apply, star_mul', star_mul']

private theorem star_ite_star (p : Prop) [Decidable p] (b : ℂ) :
    star (if p then star b else 0) = if p then b else 0 := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h, star_star]
  · rw [ite_eq_right h, ite_eq_right h, star_zero]

variable [DecidableEq ι]

/-- Two backward queries, the last one `Ū`. -/
private theorem star_sum_snd_row (U : Matrix ι ι ℂ) (G : ι → ι → ι → ℂ) (x : ι) :
    star (∑ X : ι × ι, ∑ Y : ι × ι, twoCopy true U X Y * (if x = X.2 then star (G Y.2 X.1 Y.1) else 0)) =
      ∑ y, star (U x y) * ∑ i, ∑ j, star (U i j) * G y i j :=
  calc star (∑ X : ι × ι, ∑ Y : ι × ι, twoCopy true U X Y * (if x = X.2 then star (G Y.2 X.1 Y.1) else 0))
      = ∑ X : ι × ι, ∑ Y : ι × ι, star (U X.1 Y.1) * star (U X.2 Y.2) *
          star (if x = X.2 then star (G Y.2 X.1 Y.1) else 0) :=
        star_sum_twoCopy_true U fun X Y => if x = X.2 then star (G Y.2 X.1 Y.1) else 0
    _ = ∑ X : ι × ι, ∑ Y : ι × ι, star (U X.1 Y.1) * star (U X.2 Y.2) *
          (if x = X.2 then G Y.2 X.1 Y.1 else 0) := sum_congr₂ fun X Y => by rw [star_ite_star]
    _ = ∑ y, star (U x y) * ∑ i, ∑ j, star (U i j) * G y i j :=
        sum_snd_row (fun i j => star (U i j)) (fun i j => star (U i j)) G x

/-- Two backward queries, the last one `U†`. -/
private theorem star_sum_snd_col (U : Matrix ι ι ℂ) (G : ι → ι → ι → ℂ) (x : ι) :
    star (∑ X : ι × ι, ∑ Y : ι × ι, twoCopy true U X Y * (if x = Y.2 then star (G X.2 X.1 Y.1) else 0)) =
      ∑ y, star (U y x) * ∑ i, ∑ j, star (U i j) * G y i j :=
  calc star (∑ X : ι × ι, ∑ Y : ι × ι, twoCopy true U X Y * (if x = Y.2 then star (G X.2 X.1 Y.1) else 0))
      = ∑ X : ι × ι, ∑ Y : ι × ι, star (U X.1 Y.1) * star (U X.2 Y.2) *
          star (if x = Y.2 then star (G X.2 X.1 Y.1) else 0) :=
        star_sum_twoCopy_true U fun X Y => if x = Y.2 then star (G X.2 X.1 Y.1) else 0
    _ = ∑ X : ι × ι, ∑ Y : ι × ι, star (U X.1 Y.1) * star (U X.2 Y.2) *
          (if x = Y.2 then G X.2 X.1 Y.1 else 0) := sum_congr₂ fun X Y => by rw [star_ite_star]
    _ = ∑ y, star (U y x) * ∑ i, ∑ j, star (U i j) * G y i j :=
        sum_snd_col (fun i j => star (U i j)) (fun i j => star (U i j)) G x

end Entries

/-! ## The first query -/

/-- Every entry of `φ U` is a linear form in the entries of `U`, plus one in the entries of `Ū`, plus a constant. This is the
state before the last query. -/
private def OneQuery {ι K : Type} [Fintype ι] (φ : Matrix ι ι ℂ → K → ℂ) : Prop :=
  ∃ (F B : K → ι → ι → ℂ) (I : K → ℂ), ∀ (U : Matrix ι ι ℂ) (k : K),
    φ U k = ∑ i, ∑ j, U i j * F k i j + ∑ i, ∑ j, star (U i j) * B k i j + I k

section FirstQuery

variable {ι : Type} [Fintype ι]

private theorem oneQuery_mulVec {K K' : Type} [Fintype K] {φ : Matrix ι ι ℂ → K → ℂ} (h : OneQuery φ)
    (T : Matrix K' K ℂ) : OneQuery fun U => T *ᵥ φ U := by
  obtain ⟨F, B, I, hφ⟩ := h
  refine ⟨fun k' i j => ∑ k, T k' k * F k i j, fun k' i j => ∑ k, T k' k * B k i j, fun k' => ∑ k, T k' k * I k,
    fun U k' => ?_⟩
  calc (T *ᵥ φ U) k' = ∑ k, T k' k * φ U k := rfl
    _ = ∑ k, T k' k * (∑ i, ∑ j, U i j * F k i j + ∑ i, ∑ j, star (U i j) * B k i j + I k) :=
        Finset.sum_congr rfl fun k _ => by rw [hφ U k]
    _ = ∑ k, T k' k * ∑ i, ∑ j, U i j * F k i j + ∑ k, T k' k * ∑ i, ∑ j, star (U i j) * B k i j +
          ∑ k, T k' k * I k :=
        sum_mul_add₃ (fun k => T k' k) (fun k => ∑ i, ∑ j, U i j * F k i j)
          (fun k => ∑ i, ∑ j, star (U i j) * B k i j) I
    _ = ∑ i, ∑ j, U i j * ∑ k, T k' k * F k i j + ∑ i, ∑ j, star (U i j) * ∑ k, T k' k * B k i j +
          ∑ k, T k' k * I k := by
        rw [sum_mul_sum₂ (fun k => T k' k) (fun i j => U i j) F,
          sum_mul_sum₂ (fun k => T k' k) (fun i j => star (U i j)) B]

variable [DecidableEq ι]

/-- The query of a type `o`, as a linear form in the entries of `U`, of `Ū`, or a constant. -/
private theorem exists_firstQuery (o : Option Query) (u : ι) (g : ι → ℂ) :
    ∃ (F B : ι → ι → ℂ) (I : ℂ), ∀ U : Matrix ι ι ℂ,
      ∑ s, optApply o U u s * g s = ∑ i, ∑ j, U i j * F i j + ∑ i, ∑ j, star (U i j) * B i j + I := by
  cases o with
  | none =>
    refine ⟨fun _ _ => 0, fun _ _ => 0, g u, fun U => ?_⟩
    have h : ∑ s, optApply none U u s * g s = g u := sum_one_mul u g
    have h₁ : ∑ i, ∑ j, U i j * (0 : ℂ) = 0 := sum_mul_zero₂ fun i j => U i j
    have h₂ : ∑ i, ∑ j, star (U i j) * (0 : ℂ) = 0 := sum_mul_zero₂ fun i j => star (U i j)
    rw [h, h₁, h₂, zero_add, zero_add]
  | some Q =>
    cases Q with
    | fwd =>
      refine ⟨fun i j => if u = i then g j else 0, fun _ _ => 0, 0, fun U => ?_⟩
      have h : ∑ i, ∑ j, U i j * (if u = i then g j else 0) = ∑ s, optApply (some Query.fwd) U u s * g s :=
        sum_one_row (fun i j => U i j) g u
      have h₂ : ∑ i, ∑ j, star (U i j) * (0 : ℂ) = 0 := sum_mul_zero₂ fun i j => star (U i j)
      rw [h, h₂, add_zero, add_zero]
    | trans =>
      refine ⟨fun i j => if u = j then g i else 0, fun _ _ => 0, 0, fun U => ?_⟩
      have h : ∑ i, ∑ j, U i j * (if u = j then g i else 0) = ∑ s, optApply (some Query.trans) U u s * g s :=
        sum_one_col (fun i j => U i j) g u
      have h₂ : ∑ i, ∑ j, star (U i j) * (0 : ℂ) = 0 := sum_mul_zero₂ fun i j => star (U i j)
      rw [h, h₂, add_zero, add_zero]
    | adj =>
      refine ⟨fun _ _ => 0, fun i j => if u = j then g i else 0, 0, fun U => ?_⟩
      have h : ∑ i, ∑ j, star (U i j) * (if u = j then g i else 0) = ∑ s, optApply (some Query.adj) U u s * g s :=
        sum_one_col (fun i j => star (U i j)) g u
      have h₁ : ∑ i, ∑ j, U i j * (0 : ℂ) = 0 := sum_mul_zero₂ fun i j => U i j
      rw [h, h₁, zero_add, add_zero]
    | conj =>
      refine ⟨fun _ _ => 0, fun i j => if u = i then g j else 0, 0, fun U => ?_⟩
      have h : ∑ i, ∑ j, star (U i j) * (if u = i then g j else 0) = ∑ s, optApply (some Query.conj) U u s * g s :=
        sum_one_row (fun i j => star (U i j)) g u
      have h₁ : ∑ i, ∑ j, U i j * (0 : ℂ) = 0 := sum_mul_zero₂ fun i j => U i j
      rw [h, h₁, zero_add, add_zero]

/-- A controlled query beside an environment, entry by entry. -/
private theorem oracle_mulVec_apply {N E : Type} [Fintype N] [DecidableEq N] [Fintype E] [DecidableEq E]
    (f : N → Option Query) (U : Matrix ι ι ℂ) (w : (ι × N) × E → ℂ) (x : ι) (a : N) (e : E) :
    ((oracle f U ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ w) ((x, a), e) = ∑ y, optApply (f a) U x y * w ((y, a), e) := by
  rw [kronecker_one_mulVec_apply]
  calc (oracle f U *ᵥ fun j => w (j, e)) (x, a)
      = ∑ k : ι × N, oracle f U (x, a) k * w (k, e) := rfl
    _ = ∑ y, ∑ b, oracle f U (x, a) (y, b) * w ((y, b), e) := by rw [Fintype.sum_prod_type]
    _ = ∑ y, optApply (f a) U x y * w ((y, a), e) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single a]
        · show (if a = a then optApply (f a) U x y else 0) * w ((y, a), e) = optApply (f a) U x y * w ((y, a), e)
          rw [ite_eq_left (rfl : a = a)]
        · intro b _ hb
          show (if a = b then optApply (f a) U x y else 0) * w ((y, b), e) = 0
          rw [ite_eq_right (Ne.symm hb), zero_mul]
        · intro ha
          exact absurd (Finset.mem_univ a) ha

private theorem oneQuery_oracle {N E : Type} [Fintype N] [DecidableEq N] [Fintype E] [DecidableEq E]
    (f : N → Option Query) (w : (ι × N) × E → ℂ) :
    OneQuery fun U : Matrix ι ι ℂ => (oracle f U ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ w := by
  have h : ∀ k : (ι × N) × E, ∃ (F B : ι → ι → ℂ) (I : ℂ), ∀ U : Matrix ι ι ℂ,
      ((oracle f U ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ w) k =
        ∑ i, ∑ j, U i j * F i j + ∑ i, ∑ j, star (U i j) * B i j + I := by
    rintro ⟨⟨u, b⟩, e⟩
    obtain ⟨F, B, I, hF⟩ := exists_firstQuery (f b) u fun s => w ((s, b), e)
    exact ⟨F, B, I, fun U => (oracle_mulVec_apply f U w u b e).trans (hF U)⟩
  choose F B I hF using h
  exact ⟨F, B, I, fun U k => hF k U⟩

end FirstQuery

/-! ## The last query -/

private theorem endsWithQuery_zero : EndsWithQuery fun (_ : Reg n q) (_ _ : RegPair n q) => (0 : ℂ) := by
  refine ⟨fun _ _ => 0, Or.inl fun x X Y => ?_⟩
  by_cases h : x = Y.2
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

private theorem assemble_none {L a b c P₁ M₁ P₂ : ℂ} (h : L = a + b + c) (h₁ : P₁ = 0) (h₂ : M₁ = 0) (h₃ : P₂ = 0) :
    L = P₁ + M₁ + P₂ + a + b + c := by
  rw [h, h₁, h₂, h₃]
  ring

private theorem assemble_forward {L a b c P₁ M₁ P₂ P M : ℂ} (h : L = a + b + c) (h₁ : P₁ = a) (h₂ : M₁ = 0)
    (h₃ : P₂ = b) (h₄ : P = c) (h₅ : M = 0) : L = P₁ + M₁ + P₂ + P + M + 0 := by
  rw [h, h₁, h₂, h₃, h₄, h₅]
  ring

private theorem assemble_backward {L a b c P₁ M₁ P₂ P M : ℂ} (h : L = a + b + c) (h₁ : P₁ = 0) (h₂ : M₁ = b)
    (h₃ : P₂ = a) (h₄ : P = 0) (h₅ : M = c) : L = P₁ + M₁ + P₂ + P + M + 0 := by
  rw [h, h₁, h₂, h₃, h₄, h₅]
  ring

/-- The last query, for a fixed state of the memory and the environment. `F`, `B` and `I` are the coefficients of the state
before it, as in `OneQuery`. -/
private theorem exists_lastQuery (o : Option Query) (F B : Reg n q → Reg n q → Reg n q → ℂ) (I : Reg n q → ℂ) :
    ∃ (pp mm pm : Reg n q → RegPair n q → RegPair n q → ℂ) (p m : Reg n q → Reg n q → Reg n q → ℂ)
      (idle : Reg n q → ℂ),
      EndsWithQuery pp ∧ EndsWithQuery mm ∧ EndsWithQuery pm ∧ (∀ x, idle x = 0 ∨ ∀ X Y, pm x X Y = 0) ∧
        ∀ (U : Matrix (Reg n q) (Reg n q) ℂ) (x : Reg n q),
          ∑ y, optApply o U x y * (∑ i, ∑ j, U i j * F y i j + ∑ i, ∑ j, star (U i j) * B y i j + I y) =
            ∑ X : RegPair n q, ∑ Y : RegPair n q, twoCopy true U X Y * pp x X Y +
              star (∑ X : RegPair n q, ∑ Y : RegPair n q, twoCopy true U X Y * mm x X Y) +
              ∑ X : RegPair n q, ∑ Y : RegPair n q, twoCopy false U X Y * pm x X Y +
              ∑ i, ∑ j, U i j * p x i j + ∑ i, ∑ j, star (U i j) * m x i j + idle x := by
  cases o with
  | none =>
    refine ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, F, B, I, endsWithQuery_zero, endsWithQuery_zero,
      endsWithQuery_zero, fun _ => Or.inr fun _ _ => rfl, fun U x => ?_⟩
    have h : ∑ y, optApply none U x y * (∑ i, ∑ j, U i j * F y i j + ∑ i, ∑ j, star (U i j) * B y i j + I y) =
        ∑ i, ∑ j, U i j * F x i j + ∑ i, ∑ j, star (U i j) * B x i j + I x :=
      sum_one_mul x fun y => ∑ i, ∑ j, U i j * F y i j + ∑ i, ∑ j, star (U i j) * B y i j + I y
    exact assemble_none h (sum_mul_zero₂ fun X Y => twoCopy true U X Y) (star_sum_mul_zero₂ fun X Y => twoCopy true U X Y)
      (sum_mul_zero₂ fun X Y => twoCopy false U X Y)
  | some Q =>
    have hsplit : ∀ (U : Matrix (Reg n q) (Reg n q) ℂ) (s : Reg n q → ℂ),
        ∑ y, s y * (∑ i, ∑ j, U i j * F y i j + ∑ i, ∑ j, star (U i j) * B y i j + I y) =
          ∑ y, s y * ∑ i, ∑ j, U i j * F y i j + ∑ y, s y * ∑ i, ∑ j, star (U i j) * B y i j + ∑ y, s y * I y :=
      fun U s => sum_mul_add₃ s (fun y => ∑ i, ∑ j, U i j * F y i j) (fun y => ∑ i, ∑ j, star (U i j) * B y i j) I
    cases Q with
    | fwd =>
      refine ⟨fun x X Y => if x = X.2 then F Y.2 X.1 Y.1 else 0, fun _ _ _ => 0,
        fun x X Y => if x = X.1 then B Y.1 X.2 Y.2 else 0, fun x i j => if x = i then I j else 0, fun _ _ _ => 0,
        fun _ => 0, ⟨fun Y i => F Y.2 i Y.1, Or.inr (Or.inr (Or.inl fun _ _ _ => rfl))⟩, endsWithQuery_zero,
        ⟨fun Y i => B Y.1 i Y.2, Or.inr (Or.inr (Or.inr fun _ _ _ => rfl))⟩, fun _ => Or.inl rfl, fun U x => ?_⟩
      have h₁ : ∑ X : RegPair n q, ∑ Y : RegPair n q, twoCopy true U X Y * (if x = X.2 then F Y.2 X.1 Y.1 else 0) =
          ∑ y, U x y * ∑ i, ∑ j, U i j * F y i j :=
        (sum_twoCopy_true U fun X Y => if x = X.2 then F Y.2 X.1 Y.1 else 0).trans
          (sum_snd_row (fun i j => U i j) (fun i j => U i j) F x)
      have h₃ : ∑ X : RegPair n q, ∑ Y : RegPair n q, twoCopy false U X Y * (if x = X.1 then B Y.1 X.2 Y.2 else 0) =
          ∑ y, U x y * ∑ i, ∑ j, star (U i j) * B y i j :=
        (sum_twoCopy_false U fun X Y => if x = X.1 then B Y.1 X.2 Y.2 else 0).trans
          (sum_fst_row (fun i j => U i j) (fun i j => star (U i j)) B x)
      have h₄ : ∑ i, ∑ j, U i j * (if x = i then I j else 0) = ∑ y, U x y * I y := sum_one_row (fun i j => U i j) I x
      exact assemble_forward (hsplit U fun y => U x y) h₁ (star_sum_mul_zero₂ fun X Y => twoCopy true U X Y) h₃ h₄
        (sum_mul_zero₂ fun i j => star (U i j))
    | trans =>
      refine ⟨fun x X Y => if x = Y.2 then F X.2 X.1 Y.1 else 0, fun _ _ _ => 0,
        fun x X Y => if x = Y.1 then B X.1 X.2 Y.2 else 0, fun x i j => if x = j then I i else 0, fun _ _ _ => 0,
        fun _ => 0, ⟨fun X j => F X.2 X.1 j, Or.inl fun _ _ _ => rfl⟩, endsWithQuery_zero,
        ⟨fun X j => B X.1 X.2 j, Or.inr (Or.inl fun _ _ _ => rfl)⟩, fun _ => Or.inl rfl, fun U x => ?_⟩
      have h₁ : ∑ X : RegPair n q, ∑ Y : RegPair n q, twoCopy true U X Y * (if x = Y.2 then F X.2 X.1 Y.1 else 0) =
          ∑ y, U y x * ∑ i, ∑ j, U i j * F y i j :=
        (sum_twoCopy_true U fun X Y => if x = Y.2 then F X.2 X.1 Y.1 else 0).trans
          (sum_snd_col (fun i j => U i j) (fun i j => U i j) F x)
      have h₃ : ∑ X : RegPair n q, ∑ Y : RegPair n q, twoCopy false U X Y * (if x = Y.1 then B X.1 X.2 Y.2 else 0) =
          ∑ y, U y x * ∑ i, ∑ j, star (U i j) * B y i j :=
        (sum_twoCopy_false U fun X Y => if x = Y.1 then B X.1 X.2 Y.2 else 0).trans
          (sum_fst_col (fun i j => U i j) (fun i j => star (U i j)) B x)
      have h₄ : ∑ i, ∑ j, U i j * (if x = j then I i else 0) = ∑ y, U y x * I y := sum_one_col (fun i j => U i j) I x
      exact assemble_forward (hsplit U fun y => U y x) h₁ (star_sum_mul_zero₂ fun X Y => twoCopy true U X Y) h₃ h₄
        (sum_mul_zero₂ fun i j => star (U i j))
    | adj =>
      refine ⟨fun _ _ _ => 0, fun x X Y => if x = Y.2 then star (B X.2 X.1 Y.1) else 0,
        fun x X Y => if x = Y.2 then F X.2 X.1 Y.1 else 0, fun _ _ _ => 0, fun x i j => if x = j then I i else 0,
        fun _ => 0, endsWithQuery_zero, ⟨fun X j => star (B X.2 X.1 j), Or.inl fun _ _ _ => rfl⟩,
        ⟨fun X j => F X.2 X.1 j, Or.inl fun _ _ _ => rfl⟩, fun _ => Or.inl rfl, fun U x => ?_⟩
      have h₂ : star (∑ X : RegPair n q, ∑ Y : RegPair n q,
            twoCopy true U X Y * (if x = Y.2 then star (B X.2 X.1 Y.1) else 0)) =
          ∑ y, star (U y x) * ∑ i, ∑ j, star (U i j) * B y i j := star_sum_snd_col U B x
      have h₃ : ∑ X : RegPair n q, ∑ Y : RegPair n q, twoCopy false U X Y * (if x = Y.2 then F X.2 X.1 Y.1 else 0) =
          ∑ y, star (U y x) * ∑ i, ∑ j, U i j * F y i j :=
        (sum_twoCopy_false U fun X Y => if x = Y.2 then F X.2 X.1 Y.1 else 0).trans
          (sum_snd_col (fun i j => U i j) (fun i j => star (U i j)) F x)
      have h₅ : ∑ i, ∑ j, star (U i j) * (if x = j then I i else 0) = ∑ y, star (U y x) * I y :=
        sum_one_col (fun i j => star (U i j)) I x
      exact assemble_backward (hsplit U fun y => star (U y x)) (sum_mul_zero₂ fun X Y => twoCopy true U X Y) h₂ h₃
        (sum_mul_zero₂ fun i j => U i j) h₅
    | conj =>
      refine ⟨fun _ _ _ => 0, fun x X Y => if x = X.2 then star (B Y.2 X.1 Y.1) else 0,
        fun x X Y => if x = X.2 then F Y.2 X.1 Y.1 else 0, fun _ _ _ => 0, fun x i j => if x = i then I j else 0,
        fun _ => 0, endsWithQuery_zero,
        ⟨fun Y i => star (B Y.2 i Y.1), Or.inr (Or.inr (Or.inl fun _ _ _ => rfl))⟩,
        ⟨fun Y i => F Y.2 i Y.1, Or.inr (Or.inr (Or.inl fun _ _ _ => rfl))⟩, fun _ => Or.inl rfl, fun U x => ?_⟩
      have h₂ : star (∑ X : RegPair n q, ∑ Y : RegPair n q,
            twoCopy true U X Y * (if x = X.2 then star (B Y.2 X.1 Y.1) else 0)) =
          ∑ y, star (U x y) * ∑ i, ∑ j, star (U i j) * B y i j := star_sum_snd_row U B x
      have h₃ : ∑ X : RegPair n q, ∑ Y : RegPair n q, twoCopy false U X Y * (if x = X.2 then F Y.2 X.1 Y.1 else 0) =
          ∑ y, star (U x y) * ∑ i, ∑ j, U i j * F y i j :=
        (sum_twoCopy_false U fun X Y => if x = X.2 then F Y.2 X.1 Y.1 else 0).trans
          (sum_snd_row (fun i j => U i j) (fun i j => star (U i j)) F x)
      have h₅ : ∑ i, ∑ j, star (U i j) * (if x = i then I j else 0) = ∑ y, star (U x y) * I y :=
        sum_one_row (fun i j => star (U i j)) I x
      exact assemble_backward (hsplit U fun y => star (U x y)) (sum_mul_zero₂ fun X Y => twoCopy true U X Y) h₂ h₃
        (sum_mul_zero₂ fun i j => U i j) h₅

/-! ## The parts of the final state -/

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The final state of a coherent experiment with two queries, split by the kinds of the two queries. The factor in front of
the last query is `1`; `Z` is the memory with the environment. -/
structure TwoQueryParts (ψ : Matrix (Reg n q) (Reg n q) ℂ → Reg n q × Z → ℂ) where
  /-- coefficients for two forward queries, in the entries of `U ⊗ U` -/
  pp : Reg n q × Z → RegPair n q → RegPair n q → ℂ
  /-- complex conjugates of the coefficients for two backward queries, in the entries of `Ū ⊗ Ū` -/
  mm : Reg n q × Z → RegPair n q → RegPair n q → ℂ
  /-- coefficients for one query of each kind, in the entries of `U ⊗ Ū` -/
  pm : Reg n q × Z → RegPair n q → RegPair n q → ℂ
  /-- coefficients for a single forward query -/
  p : Reg n q × Z → Reg n q → Reg n q → ℂ
  /-- coefficients for a single backward query -/
  m : Reg n q × Z → Reg n q → Reg n q → ℂ
  /-- no query -/
  idle : Reg n q × Z → ℂ
  pp_ends : ∀ z, EndsWithQuery fun x => pp (x, z)
  mm_ends : ∀ z, EndsWithQuery fun x => mm (x, z)
  pm_ends : ∀ z, EndsWithQuery fun x => pm (x, z)
  /-- the memory tells whether the last query was skipped -/
  idle_disjoint : ∀ z, idle z = 0 ∨ ∀ X Y, pm z X Y = 0
  eq : ∀ U z, ψ U z = ampl true pp U z + star (ampl true mm U z) + ampl false pm U z +
    ∑ x, ∑ y, U x y * p z x y + ∑ x, ∑ y, star (U x y) * m z x y + idle z

/-- **The final state of every coherent experiment with two queries has such parts.** -/
theorem exists_twoQueryParts (x : CoherentExperiment (Reg n q) 2) [DecidableEq x.Kraus]
    (v₀ : Sp n q x.Memory x.Kraus 0 → ℂ) :
    Nonempty (TwoQueryParts (Z := x.Memory × Env n q x.Memory x.Kraus 2) fun U a =>
      cpsi x v₀ U 2 ((a.1, a.2.1), a.2.2)) := by
  have h1 : 1 < 2 := Nat.lt_succ_self 1
  have h0 : 0 < 2 := Nat.succ_pos 1
  -- the state before the last query
  have hone : OneQuery fun U : Matrix (Reg n q) (Reg n q) ℂ => dil (x.K ⟨1, h1⟩) 1 *ᵥ cpsi x v₀ U 1 := by
    have e : (fun U : Matrix (Reg n q) (Reg n q) ℂ => dil (x.K ⟨1, h1⟩) 1 *ᵥ cpsi x v₀ U 1) =
        fun U : Matrix (Reg n q) (Reg n q) ℂ => dil (x.K ⟨1, h1⟩) 1 *ᵥ
          ((oracle (x.query ⟨0, h0⟩) U ⊗ₖ
            (1 : Matrix (Env n q x.Memory x.Kraus 1) (Env n q x.Memory x.Kraus 1) ℂ)) *ᵥ
              (dil (x.K ⟨0, h0⟩) 0 *ᵥ v₀)) :=
      funext fun U => congrArg (fun v : Sp n q x.Memory x.Kraus 1 → ℂ => dil (x.K ⟨1, h1⟩) 1 *ᵥ v)
        (cpsi_succ x v₀ h0 U)
    rw [e]
    exact oneQuery_mulVec
      (oneQuery_oracle (E := Env n q x.Memory x.Kraus 1) (x.query ⟨0, h0⟩) (dil (x.K ⟨0, h0⟩) 0 *ᵥ v₀))
      (dil (x.K ⟨1, h1⟩) 1)
  obtain ⟨F, B, I, hD⟩ := hone
  have hlast := fun z : x.Memory × Env n q x.Memory x.Kraus 2 =>
    exists_lastQuery (x.query ⟨1, h1⟩ z.1) (fun y => F ((y, z.1), z.2)) (fun y => B ((y, z.1), z.2))
      fun y => I ((y, z.1), z.2)
  choose pp mm pm p m idle hpp hmm hpm hidle hψ using hlast
  refine ⟨{
    pp := fun k => pp k.2 k.1
    mm := fun k => mm k.2 k.1
    pm := fun k => pm k.2 k.1
    p := fun k => p k.2 k.1
    m := fun k => m k.2 k.1
    idle := fun k => idle k.2 k.1
    pp_ends := fun z => hpp z
    mm_ends := fun z => hmm z
    pm_ends := fun z => hpm z
    idle_disjoint := fun k => hidle k.2 k.1
    eq := ?_ }⟩
  intro U k
  have e₁ : cpsi x v₀ U 2 ((k.1, k.2.1), k.2.2) =
      ((oracle (x.query ⟨1, h1⟩) U ⊗ₖ
        (1 : Matrix (Env n q x.Memory x.Kraus 2) (Env n q x.Memory x.Kraus 2) ℂ)) *ᵥ
          (dil (x.K ⟨1, h1⟩) 1 *ᵥ cpsi x v₀ U 1)) ((k.1, k.2.1), k.2.2) :=
    congrFun (cpsi_succ x v₀ h1 U) ((k.1, k.2.1), k.2.2)
  have e₂ : ((oracle (x.query ⟨1, h1⟩) U ⊗ₖ
        (1 : Matrix (Env n q x.Memory x.Kraus 2) (Env n q x.Memory x.Kraus 2) ℂ)) *ᵥ
          (dil (x.K ⟨1, h1⟩) 1 *ᵥ cpsi x v₀ U 1)) ((k.1, k.2.1), k.2.2) =
      ∑ y, optApply (x.query ⟨1, h1⟩ k.2.1) U k.1 y * (dil (x.K ⟨1, h1⟩) 1 *ᵥ cpsi x v₀ U 1) ((y, k.2.1), k.2.2) :=
    oracle_mulVec_apply (E := Env n q x.Memory x.Kraus 2) (x.query ⟨1, h1⟩) U
      (dil (x.K ⟨1, h1⟩) 1 *ᵥ cpsi x v₀ U 1) k.1 k.2.1 k.2.2
  have e₃ : ∑ y, optApply (x.query ⟨1, h1⟩ k.2.1) U k.1 y *
        (dil (x.K ⟨1, h1⟩) 1 *ᵥ cpsi x v₀ U 1) ((y, k.2.1), k.2.2) =
      ∑ y, optApply (x.query ⟨1, h1⟩ k.2.1) U k.1 y * (∑ i, ∑ j, U i j * F ((y, k.2.1), k.2.2) i j +
        ∑ i, ∑ j, star (U i j) * B ((y, k.2.1), k.2.2) i j + I ((y, k.2.1), k.2.2)) :=
    Finset.sum_congr rfl fun y _ => congrArg (fun r : ℂ => optApply (x.query ⟨1, h1⟩ k.2.1) U k.1 y * r)
      (hD U ((y, k.2.1), k.2.2))
  exact (e₁.trans (e₂.trans e₃)).trans (hψ k.2 U k.1)

/-! ## Quadratic forms -/

section Forms

variable {H : Type} [Fintype H]

/-- The sesquilinear form `⟨v, M w⟩`, as a double sum. -/
private def bil (M : Matrix H H ℂ) (v w : H → ℂ) : ℂ := ∑ a, ∑ b, star (v a) * (M a b * w b)

private theorem star_dotProduct_mulVec_eq (M : Matrix H H ℂ) (v w : H → ℂ) : star v ⬝ᵥ (M *ᵥ w) = bil M v w := by
  show ∑ a, star (v a) * ∑ b, M a b * w b = ∑ a, ∑ b, star (v a) * (M a b * w b)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

private theorem bil_one_re [DecidableEq H] (v : H → ℂ) : (bil (1 : Matrix H H ℂ) v v).re = vecNormSq v := by
  rw [← star_dotProduct_mulVec_eq, one_mulVec, ← vecNormSq_eq_re]

private theorem bil_sum_left (M : Matrix H H ℂ) (s : Finset ℕ) (v : ℕ → H → ℂ) (w : H → ℂ) :
    bil M (fun a => ∑ k ∈ s, v k a) w = ∑ k ∈ s, bil M (v k) w := by
  calc bil M (fun a => ∑ k ∈ s, v k a) w = ∑ a, ∑ b, star (∑ k ∈ s, v k a) * (M a b * w b) := rfl
    _ = ∑ a, ∑ b, ∑ k ∈ s, star (v k a) * (M a b * w b) := sum_congr₂ fun a b => by rw [star_sum, Finset.sum_mul]
    _ = ∑ a, ∑ k ∈ s, ∑ b, star (v k a) * (M a b * w b) := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k ∈ s, ∑ a, ∑ b, star (v k a) * (M a b * w b) := Finset.sum_comm
    _ = ∑ k ∈ s, bil M (v k) w := rfl

private theorem bil_sum_right (M : Matrix H H ℂ) (s : Finset ℕ) (v : H → ℂ) (w : ℕ → H → ℂ) :
    bil M v (fun a => ∑ k ∈ s, w k a) = ∑ k ∈ s, bil M v (w k) := by
  calc bil M v (fun a => ∑ k ∈ s, w k a) = ∑ a, ∑ b, star (v a) * (M a b * ∑ k ∈ s, w k b) := rfl
    _ = ∑ a, ∑ b, ∑ k ∈ s, star (v a) * (M a b * w k b) := sum_congr₂ fun a b => by rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ a, ∑ k ∈ s, ∑ b, star (v a) * (M a b * w k b) := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k ∈ s, ∑ a, ∑ b, star (v a) * (M a b * w k b) := Finset.sum_comm
    _ = ∑ k ∈ s, bil M v (w k) := rfl

private theorem bil_sum (M : Matrix H H ℂ) (s : Finset ℕ) (v : ℕ → H → ℂ) :
    bil M (fun a => ∑ k ∈ s, v k a) (fun a => ∑ k ∈ s, v k a) = ∑ k ∈ s, ∑ l ∈ s, bil M (v k) (v l) :=
  (bil_sum_left M s v fun a => ∑ k ∈ s, v k a).trans (Finset.sum_congr rfl fun k _ => bil_sum_right M s (v k) v)

private theorem bil_add (M : Matrix H H ℂ) (v w : H → ℂ) :
    bil M (fun a => v a + w a) (fun a => v a + w a) = bil M v v + (bil M v w + bil M w v + bil M w w) := by
  calc bil M (fun a => v a + w a) (fun a => v a + w a)
      = ∑ a, ∑ b, star (v a + w a) * (M a b * (v b + w b)) := rfl
    _ = ∑ a, ∑ b, (star (v a) * (M a b * v b) +
          (star (v a) * (M a b * w b) + star (w a) * (M a b * v b) + star (w a) * (M a b * w b))) :=
        sum_congr₂ fun a b => by rw [star_add]; ring
    _ = bil M v v + (bil M v w + bil M w v + bil M w w) := by simp only [bil, Finset.sum_add_distrib]

/-- The form on complex conjugate vectors is the form of the transpose. -/
private theorem bil_star (M : Matrix H H ℂ) (w : H → ℂ) :
    bil M (fun a => star (w a)) (fun a => star (w a)) = bil Mᵀ w w := by
  calc bil M (fun a => star (w a)) (fun a => star (w a))
      = ∑ a, ∑ b, star (star (w a)) * (M a b * star (w b)) := rfl
    _ = ∑ b, ∑ a, star (star (w a)) * (M a b * star (w b)) := Finset.sum_comm
    _ = ∑ b, ∑ a, star (w b) * (Mᵀ b a * w a) := sum_congr₂ fun b a => by
        rw [star_star, Matrix.transpose_apply]
        ring
    _ = bil Mᵀ w w := rfl

private theorem bil_smul (M : Matrix H H ℂ) {v v' w w' : H → ℂ} {c d : ℂ} (hv : ∀ a, v' a = c * v a)
    (hw : ∀ a, w' a = d * w a) : bil M v' w' = d * star c * bil M v w := by
  calc bil M v' w' = ∑ a, ∑ b, star (v' a) * (M a b * w' b) := rfl
    _ = ∑ a, ∑ b, d * star c * (star (v a) * (M a b * w b)) := sum_congr₂ fun a b => by
        rw [hv a, hw b, star_mul']
        ring
    _ = d * star c * bil M v w := (mul_sum₂ (d * star c) fun a b => star (v a) * (M a b * w b)).symm

private theorem bil_reindex {H' : Type} [Fintype H'] (e : H' ≃ H) (M : Matrix H H ℂ) (v : H → ℂ) :
    bil (M.submatrix e e) (fun a => v (e a)) (fun a => v (e a)) = bil M v v := by
  calc bil (M.submatrix e e) (fun a => v (e a)) (fun a => v (e a))
      = ∑ a, ∑ b, star (v (e a)) * (M (e a) (e b) * v (e b)) := rfl
    _ = ∑ a, ∑ b, star (v (e a)) * (M (e a) b * v b) :=
        Finset.sum_congr rfl fun a _ => e.sum_comp fun b => star (v (e a)) * (M (e a) b * v b)
    _ = ∑ a, ∑ b, star (v a) * (M a b * v b) := e.sum_comp fun a => ∑ b, star (v a) * (M a b * v b)
    _ = bil M v v := rfl

private theorem continuous_bil {T : Type} [TopologicalSpace T] (M : Matrix H H ℂ) {φ χ : T → H → ℂ}
    (hφ : ∀ a, Continuous fun t => φ t a) (hχ : ∀ a, Continuous fun t => χ t a) :
    Continuous fun t => bil M (φ t) (χ t) := by
  show Continuous fun t => ∑ a, ∑ b, star (φ t a) * (M a b * χ t b)
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (hφ a).star.mul (continuous_const.mul (hχ b))

private theorem continuous_vecNormSq {T : Type} [TopologicalSpace T] {φ : T → H → ℂ}
    (hφ : ∀ a, Continuous fun t => φ t a) : Continuous fun t => vecNormSq (φ t) := by
  show Continuous fun t => ∑ a, ‖φ t a‖ ^ 2
  exact continuous_finsetSum _ fun a _ => (hφ a).norm.pow 2

private theorem vecNormSq_star (w : H → ℂ) : vecNormSq (fun a => star (w a)) = vecNormSq w := by
  show ∑ a, ‖star (w a)‖ ^ 2 = ∑ a, ‖w a‖ ^ 2
  exact Finset.sum_congr rfl fun a _ => by rw [norm_star]

end Forms

/-! ## Integrals -/

section Integrals

private theorem integral_congr_fun {T E : Type} [MeasurableSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure T} {f g : T → E} (h : ∀ t, f t = g t) : ∫ t, f t ∂μ = ∫ t, g t ∂μ :=
  congrArg (fun F : T → E => ∫ t, F t ∂μ) (funext h)

private theorem integral_re_eq {μ : Measure (UG (Reg n q))} {f : UG (Reg n q) → ℂ} (hf : Integrable f μ) :
    ∫ U, (f U).re ∂μ = (∫ U, f U ∂μ).re :=
  _root_.integral_re hf

/-- `f` has the same expectation under `ν` and under Haar measure. -/
private def SameMean (ν : Measure (UG (Reg n q))) (f : UG (Reg n q) → ℂ) : Prop :=
  Integrable f ν ∧ Integrable f (haar (Reg n q)) ∧ ∫ U, f U ∂ν = ∫ U, f U ∂haar (Reg n q)

variable {ν : Measure (UG (Reg n q))}

private theorem sameMean_congr {f g : UG (Reg n q) → ℂ} (h : SameMean ν f) (e : ∀ U, g U = f U) : SameMean ν g := by
  have e' : g = f := funext e
  rw [e']
  exact h

private theorem sameMean_re {f : UG (Reg n q) → ℂ} (h : SameMean ν f) :
    ∫ U, (f U).re ∂ν = ∫ U, (f U).re ∂haar (Reg n q) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [integral_re_eq h₁, integral_re_eq h₂, h₃]

private theorem sameMean_sum {K : Type} (s : Finset K) {f : K → UG (Reg n q) → ℂ} (h : ∀ k ∈ s, SameMean ν (f k)) :
    SameMean ν fun U => ∑ k ∈ s, f k U := by
  have h₁ : ∀ k ∈ s, Integrable (f k) ν := fun k hk => (h k hk).1
  have h₂ : ∀ k ∈ s, Integrable (f k) (haar (Reg n q)) := fun k hk => (h k hk).2.1
  refine ⟨integrable_finsetSum s h₁, integrable_finsetSum s h₂, ?_⟩
  rw [integral_finsetSum s h₁, integral_finsetSum s h₂]
  exact Finset.sum_congr rfl fun k hk => (h k hk).2.2

private theorem sameMean_const_mul (c : ℂ) {f : UG (Reg n q) → ℂ} (h : SameMean ν f) : SameMean ν fun U => c * f U := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁.const_mul c, h₂.const_mul c, ?_⟩
  rw [integral_const_mul, integral_const_mul, h₃]

private theorem sameMean_add {f g : UG (Reg n q) → ℂ} (hf : SameMean ν f) (hg : SameMean ν g) :
    SameMean ν fun U => f U + g U := by
  obtain ⟨h₁, h₂, h₃⟩ := hf
  obtain ⟨h₁', h₂', h₃'⟩ := hg
  refine ⟨h₁.add h₁', h₂.add h₂', ?_⟩
  rw [integral_add h₁ h₁', integral_add h₂ h₂', h₃, h₃']

private theorem sameMean_const [IsProbabilityMeasure ν] (c : ℂ) : SameMean ν fun _ : UG (Reg n q) => c := by
  refine ⟨integrable_const c, integrable_const c, ?_⟩
  simp only [integral_const, probReal_univ]

private theorem sameMean_entry [IsProbabilityMeasure ν] (hq : 2 ≤ q) (hν : LocallyInvariant ν) (x y x' y' : Reg n q) :
    SameMean ν fun U : UG (Reg n q) =>
      (U : Matrix (Reg n q) (Reg n q) ℂ) x y * star ((U : Matrix (Reg n q) (Reg n q) ℂ) x' y') := by
  have hc : Continuous fun U : UG (Reg n q) =>
      (U : Matrix (Reg n q) (Reg n q) ℂ) x y * star ((U : Matrix (Reg n q) (Reg n q) ℂ) x' y') :=
    (continuous_subtype_val.matrix_elem x y).mul (continuous_subtype_val.matrix_elem x' y').star
  exact ⟨Rqc.integrable_of_continuous ν hc, Rqc.integrable_of_continuous (haar (Reg n q)) hc,
    firstMoment_eq_haar hq hν x y x' y'⟩

/-- The linear form `∑_{x,y} U_{xy} c_{xy}`. -/
private def lin (c : Reg n q → Reg n q → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) : ℂ := ∑ x, ∑ y, U x y * c x y

private theorem star_lin (c : Reg n q → Reg n q → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    star (lin c U) = ∑ x, ∑ y, star (U x y) * star (c x y) := by
  show star (∑ x, ∑ y, U x y * c x y) = ∑ x, ∑ y, star (U x y) * star (c x y)
  rw [star_sum₂]
  exact sum_congr₂ fun x y => star_mul' (U x y) (c x y)

private theorem sameMean_lin [IsProbabilityMeasure ν] (hq : 2 ≤ q) (hν : LocallyInvariant ν)
    (c d : Reg n q → Reg n q → ℂ) :
    SameMean ν fun U : UG (Reg n q) =>
      lin c (U : Matrix (Reg n q) (Reg n q) ℂ) * star (lin d (U : Matrix (Reg n q) (Reg n q) ℂ)) := by
  have h : SameMean ν fun U : UG (Reg n q) => ∑ x, ∑ y, ∑ x', ∑ y', c x y * star (d x' y') *
      ((U : Matrix (Reg n q) (Reg n q) ℂ) x y * star ((U : Matrix (Reg n q) (Reg n q) ℂ) x' y')) := by
    refine sameMean_sum _ fun x _ => ?_
    refine sameMean_sum _ fun y _ => ?_
    refine sameMean_sum _ fun x' _ => ?_
    refine sameMean_sum _ fun y' _ => ?_
    exact sameMean_const_mul _ (sameMean_entry hq hν x y x' y')
  refine sameMean_congr h fun U => ?_
  calc lin c (U : Matrix (Reg n q) (Reg n q) ℂ) * star (lin d (U : Matrix (Reg n q) (Reg n q) ℂ))
      = star (lin d (U : Matrix (Reg n q) (Reg n q) ℂ)) *
          ∑ x, ∑ y, (U : Matrix (Reg n q) (Reg n q) ℂ) x y * c x y := mul_comm _ _
    _ = ∑ x, ∑ y, star (lin d (U : Matrix (Reg n q) (Reg n q) ℂ)) *
          ((U : Matrix (Reg n q) (Reg n q) ℂ) x y * c x y) :=
        mul_sum₂ (star (lin d (U : Matrix (Reg n q) (Reg n q) ℂ))) fun x y =>
          (U : Matrix (Reg n q) (Reg n q) ℂ) x y * c x y
    _ = ∑ x, ∑ y, ∑ x', ∑ y', c x y * star (d x' y') *
          ((U : Matrix (Reg n q) (Reg n q) ℂ) x y * star ((U : Matrix (Reg n q) (Reg n q) ℂ) x' y')) := by
        refine sum_congr₂ fun x y => ?_
        rw [star_lin, mul_comm, mul_sum₂]
        exact sum_congr₂ fun x' y' => by ring

variable {H : Type} [Fintype H]

/-- The expectation of a quadratic form of linear forms in `U` is that under Haar measure. -/
private theorem sameMean_bil_lin [IsProbabilityMeasure ν] (hq : 2 ≤ q) (hν : LocallyInvariant ν) (M : Matrix H H ℂ)
    (c : H → Reg n q → Reg n q → ℂ) :
    SameMean ν fun U : UG (Reg n q) => bil M (fun a => lin (c a) (U : Matrix (Reg n q) (Reg n q) ℂ))
      fun a => lin (c a) (U : Matrix (Reg n q) (Reg n q) ℂ) := by
  have h : SameMean ν fun U : UG (Reg n q) => ∑ a, ∑ b, M a b *
      (lin (c b) (U : Matrix (Reg n q) (Reg n q) ℂ) * star (lin (c a) (U : Matrix (Reg n q) (Reg n q) ℂ))) := by
    refine sameMean_sum _ fun a _ => ?_
    refine sameMean_sum _ fun b _ => ?_
    exact sameMean_const_mul _ (sameMean_lin hq hν (c b) (c a))
  refine sameMean_congr h fun U => ?_
  show ∑ a, ∑ b, star (lin (c a) (U : Matrix (Reg n q) (Reg n q) ℂ)) *
      (M a b * lin (c b) (U : Matrix (Reg n q) (Reg n q) ℂ)) = _
  exact sum_congr₂ fun a b => by ring

private theorem sameMean_twoCopy [IsProbabilityMeasure ν] (hq : 2 ≤ q) (hν : LocallyInvariant ν)
    (w : RegPair n q → RegPair n q → ℂ) :
    SameMean ν fun U : UG (Reg n q) =>
      ∑ X : RegPair n q, ∑ Y : RegPair n q, twoCopy false (U : Matrix (Reg n q) (Reg n q) ℂ) X Y * w X Y := by
  have h : SameMean ν fun U : UG (Reg n q) => ∑ X : RegPair n q, ∑ Y : RegPair n q, w X Y *
      ((U : Matrix (Reg n q) (Reg n q) ℂ) X.1 Y.1 * star ((U : Matrix (Reg n q) (Reg n q) ℂ) X.2 Y.2)) := by
    refine sameMean_sum _ fun X _ => ?_
    refine sameMean_sum _ fun Y _ => ?_
    exact sameMean_const_mul _ (sameMean_entry hq hν X.1 Y.1 X.2 Y.2)
  refine sameMean_congr h fun U => sum_congr₂ fun X Y => ?_
  rw [twoCopy_false_apply]
  ring

private theorem sameMean_star_twoCopy [IsProbabilityMeasure ν] (hq : 2 ≤ q) (hν : LocallyInvariant ν)
    (w : RegPair n q → RegPair n q → ℂ) :
    SameMean ν fun U : UG (Reg n q) =>
      star (∑ X : RegPair n q, ∑ Y : RegPair n q, twoCopy false (U : Matrix (Reg n q) (Reg n q) ℂ) X Y * w X Y) := by
  have h : SameMean ν fun U : UG (Reg n q) => ∑ X : RegPair n q, ∑ Y : RegPair n q, star (w X Y) *
      ((U : Matrix (Reg n q) (Reg n q) ℂ) X.2 Y.2 * star ((U : Matrix (Reg n q) (Reg n q) ℂ) X.1 Y.1)) := by
    refine sameMean_sum _ fun X _ => ?_
    refine sameMean_sum _ fun Y _ => ?_
    exact sameMean_const_mul _ (sameMean_entry hq hν X.2 Y.2 X.1 Y.1)
  refine sameMean_congr h fun U => ?_
  show star (∑ X : RegPair n q, ∑ Y : RegPair n q, twoCopy false (U : Matrix (Reg n q) (Reg n q) ℂ) X Y * w X Y) = _
  rw [star_sum₂]
  refine sum_congr₂ fun X Y => ?_
  rw [twoCopy_false_apply, star_mul', star_mul', star_star]
  ring

private theorem coe_phaseU_mul {ζ : ℂ} (hζ : star ζ * ζ = 1) (U : UG (Reg n q)) :
    ((phaseU (Reg n q) ζ hζ * U : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) =
      ζ • (U : Matrix (Reg n q) (Reg n q) ℂ) := by
  show (ζ • (1 : Matrix (Reg n q) (Reg n q) ℂ)) * (U : Matrix (Reg n q) (Reg n q) ℂ) =
    ζ • (U : Matrix (Reg n q) (Reg n q) ℂ)
  rw [Matrix.smul_mul, Matrix.one_mul]

/-- **Terms of different phases do not interfere.** `φ` gets the phase `ζ^k` and `χ` the phase `ζ^l` under `U ↦ ζ U`, for
every fifth root of unity `ζ`. -/
private theorem integral_bil_eq_zero (hν : LocallyInvariant ν) (hn : 1 ≤ n) (M : Matrix H H ℂ)
    {φ χ : Matrix (Reg n q) (Reg n q) ℂ → H → ℂ} {k l : ℕ} (hk : k < 5) (hl : l < 5) (hkl : k ≠ l)
    (hφ : ∀ (j : Fin 5) (U : Matrix (Reg n q) (Reg n q) ℂ) (a : H),
      φ (rootPhase 5 j • U) a = rootPhase 5 j ^ k * φ U a)
    (hχ : ∀ (j : Fin 5) (U : Matrix (Reg n q) (Reg n q) ℂ) (a : H),
      χ (rootPhase 5 j • U) a = rootPhase 5 j ^ l * χ U a) :
    ∫ U : UG (Reg n q), bil M (φ (U : Matrix (Reg n q) (Reg n q) ℂ)) (χ (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν = 0 := by
  obtain ⟨J, hJ⟩ : ∃ J : ℂ, J = ∫ U : UG (Reg n q), bil M (φ (U : Matrix (Reg n q) (Reg n q) ℂ))
    (χ (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν := ⟨_, rfl⟩
  have hj : ∀ j : Fin 5, J = rootPhase 5 j ^ l * star (rootPhase 5 j) ^ k * J := by
    intro j
    have hz : star (rootPhase 5 j) * rootPhase 5 j = 1 := star_rootPhase_mul_self 5 j
    have hU : ∀ U : UG (Reg n q),
        bil M (φ ((phaseU (Reg n q) (rootPhase 5 j) hz * U : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ))
            (χ ((phaseU (Reg n q) (rootPhase 5 j) hz * U : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)) =
          rootPhase 5 j ^ l * star (rootPhase 5 j) ^ k *
            bil M (φ (U : Matrix (Reg n q) (Reg n q) ℂ)) (χ (U : Matrix (Reg n q) (Reg n q) ℂ)) := by
      intro U
      rw [coe_phaseU_mul hz U, bil_smul M (hφ j (U : Matrix (Reg n q) (Reg n q) ℂ))
        (hχ j (U : Matrix (Reg n q) (Reg n q) ℂ)), star_pow]
    calc J = ∫ U : UG (Reg n q), bil M (φ (U : Matrix (Reg n q) (Reg n q) ℂ))
            (χ (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν := hJ
      _ = ∫ U : UG (Reg n q),
            bil M (φ ((phaseU (Reg n q) (rootPhase 5 j) hz * U : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ))
              (χ ((phaseU (Reg n q) (rootPhase 5 j) hz * U : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν :=
          (hν.integral_phase hn hz fun U : UG (Reg n q) =>
            bil M (φ (U : Matrix (Reg n q) (Reg n q) ℂ)) (χ (U : Matrix (Reg n q) (Reg n q) ℂ))).symm
      _ = ∫ U : UG (Reg n q), rootPhase 5 j ^ l * star (rootPhase 5 j) ^ k *
            bil M (φ (U : Matrix (Reg n q) (Reg n q) ℂ)) (χ (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν :=
          integral_congr_fun hU
      _ = rootPhase 5 j ^ l * star (rootPhase 5 j) ^ k * ∫ U : UG (Reg n q),
            bil M (φ (U : Matrix (Reg n q) (Reg n q) ℂ)) (χ (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν :=
          integral_const_mul _ _
      _ = rootPhase 5 j ^ l * star (rootPhase 5 j) ^ k * J := by rw [← hJ]
  have hs : ∑ _j : Fin 5, J = 0 := by
    calc ∑ _j : Fin 5, J = ∑ j : Fin 5, rootPhase 5 j ^ l * star (rootPhase 5 j) ^ k * J :=
          Finset.sum_congr rfl fun j _ => hj j
      _ = (∑ j : Fin 5, rootPhase 5 j ^ l * star (rootPhase 5 j) ^ k) * J := by rw [Finset.sum_mul]
      _ = 0 := by rw [rootPhase_sum_eq_zero (Ne.symm hkl) hl hk, zero_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have h5 : ((5 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  rw [← hJ]
  exact (mul_eq_zero.mp hs).resolve_left h5

end Integrals

/-! ## The phases of the parts -/

section Phases

private theorem pow_pow_comm (ω : ℂ) (a b : ℕ) : (ω ^ a) ^ b = (ω ^ b) ^ a := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem rootPhase_pow_five (j : Fin 5) : rootPhase 5 j ^ 5 = 1 := by
  have hω : Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) ^ 5 = 1 :=
    (Complex.isPrimitiveRoot_exp 5 (by decide)).pow_eq_one
  calc rootPhase 5 j ^ 5 = (Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) ^ (j : ℕ)) ^ 5 := rfl
    _ = (Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) ^ 5) ^ (j : ℕ) := pow_pow_comm _ _ _
    _ = 1 := by rw [hω, one_pow]

private theorem star_rootPhase_five (j : Fin 5) : star (rootPhase 5 j) = rootPhase 5 j ^ 4 := by
  have h₁ : star (rootPhase 5 j) * rootPhase 5 j = 1 := star_rootPhase_mul_self 5 j
  calc star (rootPhase 5 j) = star (rootPhase 5 j) * rootPhase 5 j ^ 5 := by rw [rootPhase_pow_five, mul_one]
    _ = star (rootPhase 5 j) * rootPhase 5 j * rootPhase 5 j ^ 4 := by ring
    _ = rootPhase 5 j ^ 4 := by rw [h₁, one_mul]

private theorem lin_smul (ζ : ℂ) (c : Reg n q → Reg n q → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    lin c (ζ • U) = ζ * lin c U := by
  show ∑ x, ∑ y, (ζ • U) x y * c x y = ζ * ∑ x, ∑ y, U x y * c x y
  rw [mul_sum₂]
  refine sum_congr₂ fun x y => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

omit [Fintype Z] [DecidableEq Z] in
private theorem ampl_true_smul (ζ : ℂ) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    (U : Matrix (Reg n q) (Reg n q) ℂ) (z : Reg n q × Z) : ampl true v (ζ • U) z = ζ ^ 2 * ampl true v U z := by
  show ∑ X, ∑ Y, twoCopy true (ζ • U) X Y * v z X Y = ζ ^ 2 * ∑ X, ∑ Y, twoCopy true U X Y * v z X Y
  rw [mul_sum₂]
  refine sum_congr₂ fun X Y => ?_
  rw [twoCopy_true_apply, twoCopy_true_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

omit [Fintype Z] [DecidableEq Z] in
private theorem ampl_false_smul {ζ : ℂ} (hζ : star ζ * ζ = 1) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    (U : Matrix (Reg n q) (Reg n q) ℂ) (z : Reg n q × Z) : ampl false v (ζ • U) z = ampl false v U z := by
  show ∑ X, ∑ Y, twoCopy false (ζ • U) X Y * v z X Y = ∑ X, ∑ Y, twoCopy false U X Y * v z X Y
  refine sum_congr₂ fun X Y => ?_
  rw [twoCopy_false_apply, twoCopy_false_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, star_mul']
  calc ζ * U X.1 Y.1 * (star ζ * star (U X.2 Y.2)) * v z X Y
      = star ζ * ζ * (U X.1 Y.1 * star (U X.2 Y.2) * v z X Y) := by ring
    _ = U X.1 Y.1 * star (U X.2 Y.2) * v z X Y := by rw [hζ, one_mul]

omit [Fintype Z] [DecidableEq Z] in
private theorem continuous_ampl (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ) (z : Reg n q × Z) :
    Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => ampl c v U z := by
  have he : ∀ i j : Reg n q, Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => U i j :=
    fun i j => continuous_id.matrix_elem i j
  have hW : ∀ X Y : RegPair n q, Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => twoCopy c U X Y := by
    intro X Y
    cases c with
    | false =>
      have e : (fun U : Matrix (Reg n q) (Reg n q) ℂ => twoCopy false U X Y) =
          fun U : Matrix (Reg n q) (Reg n q) ℂ => U X.1 Y.1 * star (U X.2 Y.2) := funext fun U => twoCopy_false_apply U X Y
      rw [e]
      exact (he X.1 Y.1).mul (he X.2 Y.2).star
    | true =>
      have e : (fun U : Matrix (Reg n q) (Reg n q) ℂ => twoCopy true U X Y) =
          fun U : Matrix (Reg n q) (Reg n q) ℂ => U X.1 Y.1 * U X.2 Y.2 := funext fun U => twoCopy_true_apply U X Y
      rw [e]
      exact (he X.1 Y.1).mul (he X.2 Y.2)
  show Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => ∑ X, ∑ Y, twoCopy c U X Y * v z X Y
  exact continuous_finsetSum _ fun X _ => continuous_finsetSum _ fun Y _ => (hW X Y).mul continuous_const

private theorem continuous_lin (c : Reg n q → Reg n q → ℂ) :
    Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => lin c U := by
  have he : ∀ i j : Reg n q, Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => U i j :=
    fun i j => continuous_id.matrix_elem i j
  show Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => ∑ x, ∑ y, U x y * c x y
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => (he x y).mul continuous_const

variable {ψ : Matrix (Reg n q) (Reg n q) ℂ → Reg n q × Z → ℂ}

/-- The part of the final state that gets the phase `ζ^k` under `U ↦ ζ U`, for every fifth root of unity `ζ`: one query of
each kind or none (`k = 0`), one forward query (`1`), two forward queries (`2`), two backward queries (`3`), one backward
query (`4`). -/
private def partOf (P : TwoQueryParts ψ) : ℕ → Matrix (Reg n q) (Reg n q) ℂ → Reg n q × Z → ℂ
  | 0, U => fun a => ampl false P.pm U a + P.idle a
  | 1, U => fun a => lin (P.p a) U
  | 2, U => fun a => ampl true P.pp U a
  | 3, U => fun a => star (ampl true P.mm U a)
  | 4, U => fun a => star (lin (fun x y => star (P.m a x y)) U)
  | _ + 5, _ => fun _ => 0

omit [Fintype Z] [DecidableEq Z] in
private theorem partOf_smul (P : TwoQueryParts ψ) (j : Fin 5) : ∀ k < 5, ∀ (U : Matrix (Reg n q) (Reg n q) ℂ)
    (a : Reg n q × Z), partOf P k (rootPhase 5 j • U) a = rootPhase 5 j ^ k * partOf P k U a
  | 0, _, U, a => by
    show ampl false P.pm (rootPhase 5 j • U) a + P.idle a = rootPhase 5 j ^ 0 * (ampl false P.pm U a + P.idle a)
    rw [ampl_false_smul (star_rootPhase_mul_self 5 j), pow_zero, one_mul]
  | 1, _, U, a => by
    show lin (P.p a) (rootPhase 5 j • U) = rootPhase 5 j ^ 1 * lin (P.p a) U
    rw [lin_smul, pow_one]
  | 2, _, U, a => ampl_true_smul (rootPhase 5 j) P.pp U a
  | 3, _, U, a => by
    show star (ampl true P.mm (rootPhase 5 j • U) a) = rootPhase 5 j ^ 3 * star (ampl true P.mm U a)
    have h : star (rootPhase 5 j ^ 2) = rootPhase 5 j ^ 3 := by
      calc star (rootPhase 5 j ^ 2) = (rootPhase 5 j ^ 4) ^ 2 := by rw [star_pow, star_rootPhase_five]
        _ = rootPhase 5 j ^ 3 * rootPhase 5 j ^ 5 := by ring
        _ = rootPhase 5 j ^ 3 := by rw [rootPhase_pow_five, mul_one]
    rw [ampl_true_smul, star_mul', h]
  | 4, _, U, a => by
    show star (lin (fun x y => star (P.m a x y)) (rootPhase 5 j • U)) =
      rootPhase 5 j ^ 4 * star (lin (fun x y => star (P.m a x y)) U)
    rw [lin_smul, star_mul', star_rootPhase_five]
  | k + 5, hk, _, _ => absurd hk (by omega)

omit [Fintype Z] [DecidableEq Z] in
private theorem continuous_partOf (P : TwoQueryParts ψ) : ∀ (k : ℕ) (a : Reg n q × Z),
    Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => partOf P k U a
  | 0, a => by
    show Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => ampl false P.pm U a + P.idle a
    exact (continuous_ampl false P.pm a).add continuous_const
  | 1, a => continuous_lin (P.p a)
  | 2, a => continuous_ampl true P.pp a
  | 3, a => (continuous_ampl true P.mm a).star
  | 4, a => (continuous_lin fun x y => star (P.m a x y)).star
  | _ + 5, _ => by
    show Continuous fun _ : Matrix (Reg n q) (Reg n q) ℂ => (0 : ℂ)
    exact continuous_const

omit [Fintype Z] [DecidableEq Z] in
private theorem continuous_partOf_coe (P : TwoQueryParts ψ) (k : ℕ) (a : Reg n q × Z) :
    Continuous fun U : UG (Reg n q) => partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ) a :=
  (continuous_partOf P k a).comp continuous_subtype_val

omit [Fintype Z] [DecidableEq Z] in
private theorem eq_sum_partOf (P : TwoQueryParts ψ) (U : Matrix (Reg n q) (Reg n q) ℂ) (a : Reg n q × Z) :
    ψ U a = ∑ k ∈ Finset.range 5, partOf P k U a := by
  have e₀ : partOf P 0 U a = ampl false P.pm U a + P.idle a := rfl
  have e₁ : partOf P 1 U a = ∑ x, ∑ y, U x y * P.p a x y := rfl
  have e₂ : partOf P 2 U a = ampl true P.pp U a := rfl
  have e₃ : partOf P 3 U a = star (ampl true P.mm U a) := rfl
  have e₄ : partOf P 4 U a = ∑ x, ∑ y, star (U x y) * P.m a x y := by
    refine (star_lin (fun x y => star (P.m a x y)) U).trans (sum_congr₂ fun x y => ?_)
    rw [star_star]
  calc ψ U a = ampl true P.pp U a + star (ampl true P.mm U a) + ampl false P.pm U a +
        ∑ x, ∑ y, U x y * P.p a x y + ∑ x, ∑ y, star (U x y) * P.m a x y + P.idle a := P.eq U a
    _ = partOf P 0 U a + partOf P 1 U a + partOf P 2 U a + partOf P 3 U a + partOf P 4 U a := by
        rw [e₀, e₁, e₂, e₃, e₄]
        ring
    _ = ∑ k ∈ Finset.range 5, partOf P k U a := (sum_range_five fun k => partOf P k U a).symm

/-- The expectation of the form of `partOf P k`. -/
private def partForm (P : TwoQueryParts ψ) (ν : Measure (UG (Reg n q))) (M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ)
    (k : ℕ) : ℝ :=
  ∫ U : UG (Reg n q), (bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ))
    (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂ν

omit [DecidableEq Z] in
/-- The expectation of `⟨ψ, M ψ⟩` is the sum of those of the five phases. -/
private theorem integral_form_eq (P : TwoQueryParts ψ) {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν] (hn : 1 ≤ n)
    (hν : LocallyInvariant ν) (M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ) :
    ∫ U : UG (Reg n q), (star (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ
        (M *ᵥ ψ (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂ν =
      partForm P ν M 0 + partForm P ν M 1 + partForm P ν M 2 + partForm P ν M 3 + partForm P ν M 4 := by
  have hc : ∀ k l : ℕ, Continuous fun U : UG (Reg n q) => bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ))
      (partOf P l (U : Matrix (Reg n q) (Reg n q) ℂ)) := fun k l =>
    continuous_bil M (continuous_partOf_coe P k) (continuous_partOf_coe P l)
  have hi : ∀ k l : ℕ, Integrable (fun U : UG (Reg n q) => bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ))
      (partOf P l (U : Matrix (Reg n q) (Reg n q) ℂ))) ν := fun k l => Rqc.integrable_of_continuous ν (hc k l)
  have h₁ : ∀ U : Matrix (Reg n q) (Reg n q) ℂ, star (ψ U) ⬝ᵥ (M *ᵥ ψ U) =
      ∑ k ∈ Finset.range 5, ∑ l ∈ Finset.range 5, bil M (partOf P k U) (partOf P l U) := by
    intro U
    have e : ψ U = fun a => ∑ k ∈ Finset.range 5, partOf P k U a := funext fun a => eq_sum_partOf P U a
    calc star (ψ U) ⬝ᵥ (M *ᵥ ψ U) = bil M (ψ U) (ψ U) := star_dotProduct_mulVec_eq M (ψ U) (ψ U)
      _ = bil M (fun a => ∑ k ∈ Finset.range 5, partOf P k U a) (fun a => ∑ k ∈ Finset.range 5, partOf P k U a) :=
          congrArg (fun v : Reg n q × Z → ℂ => bil M v v) e
      _ = ∑ k ∈ Finset.range 5, ∑ l ∈ Finset.range 5, bil M (partOf P k U) (partOf P l U) :=
          bil_sum M (Finset.range 5) fun k => partOf P k U
  have hj : ∀ k : ℕ, Integrable (fun U : UG (Reg n q) => ∑ l ∈ Finset.range 5,
      bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ)) (partOf P l (U : Matrix (Reg n q) (Reg n q) ℂ))) ν :=
    fun k => integrable_finsetSum (Finset.range 5) fun l _ => hi k l
  have hjj : Integrable (fun U : UG (Reg n q) => ∑ k ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
      bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ)) (partOf P l (U : Matrix (Reg n q) (Reg n q) ℂ))) ν :=
    integrable_finsetSum (Finset.range 5) fun k _ => hj k
  have hs₁ : ∫ U : UG (Reg n q), ∑ k ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
        bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ)) (partOf P l (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν =
      ∑ k ∈ Finset.range 5, ∫ U : UG (Reg n q), ∑ l ∈ Finset.range 5,
        bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ)) (partOf P l (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν :=
    integral_finsetSum (Finset.range 5) fun k _ => hj k
  have hs₂ : ∀ k : ℕ, ∫ U : UG (Reg n q), ∑ l ∈ Finset.range 5,
        bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ)) (partOf P l (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν =
      ∑ l ∈ Finset.range 5, ∫ U : UG (Reg n q),
        bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ)) (partOf P l (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν :=
    fun k => integral_finsetSum (Finset.range 5) fun l _ => hi k l
  have h₂ : ∀ k ∈ Finset.range 5, ∑ l ∈ Finset.range 5, ∫ U : UG (Reg n q),
        bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ)) (partOf P l (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν =
      ∫ U : UG (Reg n q), bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ))
        (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν := by
    intro k hk
    refine Finset.sum_eq_single k (fun l hl hlk => ?_) fun hk' => absurd hk hk'
    have hk5 : k < 5 := Finset.mem_range.1 hk
    have hl5 : l < 5 := Finset.mem_range.1 hl
    exact integral_bil_eq_zero (φ := partOf P k) (χ := partOf P l) hν hn M hk5 hl5 (Ne.symm hlk)
      (fun j U a => partOf_smul P j k hk5 U a) fun j U a => partOf_smul P j l hl5 U a
  calc ∫ U : UG (Reg n q), (star (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ
        (M *ᵥ ψ (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂ν
      = ∫ U : UG (Reg n q), (∑ k ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
          bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ)) (partOf P l (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂ν :=
        integral_congr_fun fun U => congrArg Complex.re (h₁ (U : Matrix (Reg n q) (Reg n q) ℂ))
    _ = (∫ U : UG (Reg n q), ∑ k ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
          bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ)) (partOf P l (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν).re :=
        integral_re_eq hjj
    _ = (∑ k ∈ Finset.range 5, ∑ l ∈ Finset.range 5, ∫ U : UG (Reg n q),
          bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ)) (partOf P l (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν).re :=
        congrArg Complex.re (hs₁.trans (Finset.sum_congr rfl fun k _ => hs₂ k))
    _ = (∑ k ∈ Finset.range 5, ∫ U : UG (Reg n q), bil M (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ))
          (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν).re := congrArg Complex.re (Finset.sum_congr rfl h₂)
    _ = ∑ k ∈ Finset.range 5, partForm P ν M k := by
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun k _ => (integral_re_eq (hi k k)).symm
    _ = partForm P ν M 0 + partForm P ν M 1 + partForm P ν M 2 + partForm P ν M 3 + partForm P ν M 4 :=
        sum_range_five fun k => partForm P ν M k

end Phases

/-! ## The gains of the parts -/

section Gains

variable {ψ : Matrix (Reg n q) (Reg n q) ℂ → Reg n q × Z → ℂ} {ν : Measure (UG (Reg n q))}

/-- `gain_le` in terms of `bil`. -/
private theorem gain_bil_le (hq : 2 ≤ q) (hν : LocallyInvariant ν) {ε : ℝ} (h : IsStrongDesign ν 2 ε) (c : Bool)
    (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ) (hv : ∀ z, EndsWithQuery fun x => v (x, z))
    {M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    ∫ U : UG (Reg n q), (bil M (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))
          (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂ν -
        ∫ U : UG (Reg n q), (bil M (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))
          (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂haar (Reg n q) ≤
      ε * ∫ U : UG (Reg n q), vecNormSq (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) := by
  have g := ApproxDesign.gain_le hq hν h c v hv hM hM1
  simp only [star_dotProduct_mulVec_eq] at g
  exact g

omit [DecidableEq Z] in
/-- One forward query sees only first moments. -/
private theorem partForm_one (P : TwoQueryParts ψ) [IsProbabilityMeasure ν] (hq : 2 ≤ q) (hν : LocallyInvariant ν)
    (M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ) : partForm P ν M 1 = partForm P (haar (Reg n q)) M 1 :=
  sameMean_re (sameMean_bil_lin hq hν M P.p)

omit [DecidableEq Z] in
/-- One backward query sees only first moments. -/
private theorem partForm_four (P : TwoQueryParts ψ) [IsProbabilityMeasure ν] (hq : 2 ≤ q) (hν : LocallyInvariant ν)
    (M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ) : partForm P ν M 4 = partForm P (haar (Reg n q)) M 4 := by
  have h : SameMean ν fun U : UG (Reg n q) => bil M (partOf P 4 (U : Matrix (Reg n q) (Reg n q) ℂ))
      (partOf P 4 (U : Matrix (Reg n q) (Reg n q) ℂ)) :=
    sameMean_congr (sameMean_bil_lin hq hν Mᵀ fun a x y => star (P.m a x y)) fun U =>
      bil_star M fun a => lin (fun x y => star (P.m a x y)) (U : Matrix (Reg n q) (Reg n q) ℂ)
  exact sameMean_re h

/-- Two forward queries. -/
private theorem partForm_two_le (P : TwoQueryParts ψ) (hq : 2 ≤ q) (hν : LocallyInvariant ν) {ε : ℝ}
    (h : IsStrongDesign ν 2 ε) {M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ} (hM : M.PosSemidef)
    (hM1 : (1 - M).PosSemidef) :
    partForm P ν M 2 - partForm P (haar (Reg n q)) M 2 ≤
      ε * ∫ U : UG (Reg n q), vecNormSq (partOf P 2 (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) :=
  gain_bil_le hq hν h true P.pp P.pp_ends hM hM1

/-- Two backward queries. -/
private theorem partForm_three_le (P : TwoQueryParts ψ) (hq : 2 ≤ q) (hν : LocallyInvariant ν) {ε : ℝ}
    (h : IsStrongDesign ν 2 ε) {M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ} (hM : M.PosSemidef)
    (hM1 : (1 - M).PosSemidef) :
    partForm P ν M 3 - partForm P (haar (Reg n q)) M 3 ≤
      ε * ∫ U : UG (Reg n q), vecNormSq (partOf P 3 (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) := by
  have hM1' : (1 - Mᵀ).PosSemidef := by
    have e : 1 - Mᵀ = (1 - M)ᵀ := by rw [transpose_sub, transpose_one]
    rw [e]
    exact hM1.transpose
  have g := gain_bil_le hq hν h true P.mm P.mm_ends hM.transpose hM1'
  have i : ∀ μ : Measure (UG (Reg n q)), partForm P μ M 3 =
      ∫ U : UG (Reg n q), (bil Mᵀ (ampl true P.mm (U : Matrix (Reg n q) (Reg n q) ℂ))
        (ampl true P.mm (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂μ := fun μ =>
    integral_congr_fun fun U => congrArg Complex.re (bil_star M (ampl true P.mm (U : Matrix (Reg n q) (Reg n q) ℂ)))
  have j : ∫ U : UG (Reg n q), vecNormSq (partOf P 3 (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) =
      ∫ U : UG (Reg n q), vecNormSq (ampl true P.mm (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) :=
    integral_congr_fun fun U => vecNormSq_star (ampl true P.mm (U : Matrix (Reg n q) (Reg n q) ℂ))
  rw [i ν, i (haar (Reg n q)), j]
  exact g

/-- One query of each kind, or none. The interference of the two sees only first moments. -/
private theorem partForm_zero_le (P : TwoQueryParts ψ) (hq : 2 ≤ q) (hν : LocallyInvariant ν) {ε : ℝ}
    (h : IsStrongDesign ν 2 ε) {M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ} (hM : M.PosSemidef)
    (hM1 : (1 - M).PosSemidef) :
    partForm P ν M 0 - partForm P (haar (Reg n q)) M 0 ≤
      ε * ∫ U : UG (Reg n q), vecNormSq (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) := by
  haveI : IsProbabilityMeasure ν := h.1
  have g := gain_bil_le hq hν h false P.pm P.pm_ends hM hM1
  -- the terms with the idle part
  have hl : SameMean ν fun U : UG (Reg n q) =>
      bil M (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) P.idle := by
    have s : SameMean ν fun U : UG (Reg n q) => ∑ a, ∑ b, M a b * P.idle b *
        star (∑ X : RegPair n q, ∑ Y : RegPair n q,
          twoCopy false (U : Matrix (Reg n q) (Reg n q) ℂ) X Y * P.pm a X Y) := by
      refine sameMean_sum _ fun a _ => ?_
      refine sameMean_sum _ fun b _ => ?_
      exact sameMean_const_mul _ (sameMean_star_twoCopy hq hν (P.pm a))
    refine sameMean_congr s fun U => ?_
    show ∑ a, ∑ b, star (∑ X : RegPair n q, ∑ Y : RegPair n q,
        twoCopy false (U : Matrix (Reg n q) (Reg n q) ℂ) X Y * P.pm a X Y) * (M a b * P.idle b) = _
    exact sum_congr₂ fun a b => mul_comm _ _
  have hr : SameMean ν fun U : UG (Reg n q) =>
      bil M P.idle (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) := by
    have s : SameMean ν fun U : UG (Reg n q) => ∑ a, ∑ b, star (P.idle a) * M a b *
        ∑ X : RegPair n q, ∑ Y : RegPair n q, twoCopy false (U : Matrix (Reg n q) (Reg n q) ℂ) X Y * P.pm b X Y := by
      refine sameMean_sum _ fun a _ => ?_
      refine sameMean_sum _ fun b _ => ?_
      exact sameMean_const_mul _ (sameMean_twoCopy hq hν (P.pm b))
    refine sameMean_congr s fun U => ?_
    show ∑ a, ∑ b, star (P.idle a) * (M a b * ∑ X : RegPair n q, ∑ Y : RegPair n q,
        twoCopy false (U : Matrix (Reg n q) (Reg n q) ℂ) X Y * P.pm b X Y) = _
    exact sum_congr₂ fun a b => (mul_assoc _ _ _).symm
  have hs := sameMean_add (sameMean_add hl hr) (sameMean_const (ν := ν) (bil M P.idle P.idle))
  have hcA : ∀ a : Reg n q × Z, Continuous fun U : UG (Reg n q) =>
      ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ) a :=
    fun a => (continuous_ampl false P.pm a).comp continuous_subtype_val
  have hcA2 : Continuous fun U : UG (Reg n q) => bil M (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ))
      (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) := continuous_bil M hcA hcA
  have hcI : ∀ a : Reg n q × Z, Continuous fun _ : UG (Reg n q) => P.idle a := fun _ => continuous_const
  have hcl : Continuous fun U : UG (Reg n q) =>
      bil M (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) P.idle :=
    continuous_bil M (χ := fun _ : UG (Reg n q) => P.idle) hcA hcI
  have hcr : Continuous fun U : UG (Reg n q) =>
      bil M P.idle (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) :=
    continuous_bil M (φ := fun _ : UG (Reg n q) => P.idle) hcI hcA
  have hcR : Continuous fun U : UG (Reg n q) =>
      bil M (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) P.idle +
        bil M P.idle (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) + bil M P.idle P.idle :=
    (hcl.add hcr).add continuous_const
  have hsplit : ∀ (μ : Measure (UG (Reg n q))) [IsProbabilityMeasure μ], partForm P μ M 0 =
      ∫ U : UG (Reg n q), (bil M (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ))
        (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂μ +
      ∫ U : UG (Reg n q), (bil M (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) P.idle +
        bil M P.idle (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) + bil M P.idle P.idle).re ∂μ := by
    intro μ _
    have i₁ : Integrable (fun U : UG (Reg n q) => (bil M (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ))
        (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ))).re) μ :=
      Rqc.integrable_of_continuous μ (Complex.continuous_re.comp hcA2)
    have i₂ : Integrable (fun U : UG (Reg n q) =>
        (bil M (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) P.idle +
          bil M P.idle (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) + bil M P.idle P.idle).re) μ :=
      Rqc.integrable_of_continuous μ (Complex.continuous_re.comp hcR)
    refine Eq.trans ?_ (integral_add i₁ i₂)
    refine integral_congr_fun fun U => ?_
    exact (congrArg Complex.re (bil_add M (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) P.idle)).trans
      (Complex.add_re _ _)
  have hs' : ∫ U : UG (Reg n q), (bil M (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) P.idle +
        bil M P.idle (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) + bil M P.idle P.idle).re ∂ν =
      ∫ U : UG (Reg n q), (bil M (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) P.idle +
        bil M P.idle (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) + bil M P.idle P.idle).re
          ∂haar (Reg n q) := sameMean_re hs
  have e₁ := hsplit ν
  have e₂ := hsplit (haar (Reg n q))
  linarith only [g, hs', e₁, e₂]

omit [DecidableEq Z] in
/-- The idle part is orthogonal to the part with one query of each kind. -/
private theorem vecNormSq_mixed_le (P : TwoQueryParts ψ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    vecNormSq (ampl false P.pm U) ≤ vecNormSq (partOf P 0 U) := by
  show ∑ a, ‖ampl false P.pm U a‖ ^ 2 ≤ ∑ a, ‖ampl false P.pm U a + P.idle a‖ ^ 2
  refine Finset.sum_le_sum fun a _ => ?_
  rcases P.idle_disjoint a with h | h
  · exact le_of_eq (by rw [h, add_zero])
  · have h₀ : ampl false P.pm U a = 0 := by
      show ∑ X, ∑ Y, twoCopy false U X Y * P.pm a X Y = 0
      exact Finset.sum_eq_zero fun X _ => Finset.sum_eq_zero fun Y _ => by rw [h X Y, mul_zero]
    have h₁ : ‖ampl false P.pm U a‖ ^ 2 = 0 := by simp [h₀]
    rw [h₁]
    exact sq_nonneg _

/-- The three parts with two queries have together at most the norm of `ψ`. -/
private theorem sum_norm_le (P : TwoQueryParts ψ) (hn : 1 ≤ n)
    (hψ : ∀ U : UG (Reg n q), vecNormSq (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) = 1) :
    ∫ U : UG (Reg n q), vecNormSq (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) +
        ∫ U : UG (Reg n q), vecNormSq (partOf P 2 (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) +
        ∫ U : UG (Reg n q), vecNormSq (partOf P 3 (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) ≤ 1 := by
  have e := integral_form_eq P hn (locallyInvariant_haar (n := n) (q := q))
    (1 : Matrix (Reg n q × Z) (Reg n q × Z) ℂ)
  have l : ∫ U : UG (Reg n q), (star (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ
      ((1 : Matrix (Reg n q × Z) (Reg n q × Z) ℂ) *ᵥ ψ (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂haar (Reg n q) = 1 := by
    have h1 : ∀ U : UG (Reg n q), (star (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ
        ((1 : Matrix (Reg n q × Z) (Reg n q × Z) ℂ) *ᵥ ψ (U : Matrix (Reg n q) (Reg n q) ℂ))).re = (1 : ℝ) := by
      intro U
      rw [one_mulVec, ← vecNormSq_eq_re, hψ U]
    refine (integral_congr_fun h1).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  have r : ∀ k : ℕ, partForm P (haar (Reg n q)) 1 k =
      ∫ U : UG (Reg n q), vecNormSq (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) :=
    fun k => integral_congr_fun fun U => bil_one_re (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ))
  have pos : ∀ k : ℕ, 0 ≤ ∫ U : UG (Reg n q), vecNormSq (partOf P k (U : Matrix (Reg n q) (Reg n q) ℂ))
      ∂haar (Reg n q) := fun k => integral_nonneg fun U => vecNormSq_nonneg _
  have i₀ : Integrable (fun U : UG (Reg n q) => vecNormSq (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)))
      (haar (Reg n q)) :=
    Rqc.integrable_of_continuous _ (continuous_vecNormSq fun a =>
      (continuous_ampl false P.pm a).comp continuous_subtype_val)
  have i₁ : Integrable (fun U : UG (Reg n q) => vecNormSq (partOf P 0 (U : Matrix (Reg n q) (Reg n q) ℂ)))
      (haar (Reg n q)) :=
    Rqc.integrable_of_continuous _ (continuous_vecNormSq (continuous_partOf_coe P 0))
  have m : ∫ U : UG (Reg n q), vecNormSq (ampl false P.pm (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) ≤
      ∫ U : UG (Reg n q), vecNormSq (partOf P 0 (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) :=
    integral_mono i₀ i₁ fun U => vecNormSq_mixed_le P (U : Matrix (Reg n q) (Reg n q) ℂ)
  rw [l, r 0, r 1, r 2, r 3, r 4] at e
  linarith only [e, m, pos 1, pos 4]

private theorem combine_gains {ε N₀ N₂ N₃ a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℝ} (hε : 0 ≤ ε) (hN : N₀ + N₂ + N₃ ≤ 1)
    (h₀ : a₀ - b₀ ≤ ε * N₀) (h₁ : a₁ = b₁) (h₂ : a₂ - b₂ ≤ ε * N₂) (h₃ : a₃ - b₃ ≤ ε * N₃) (h₄ : a₄ = b₄) :
    a₀ + a₁ + a₂ + a₃ + a₄ - (b₀ + b₁ + b₂ + b₃ + b₄) ≤ ε := by
  have h : ε * N₀ + ε * N₂ + ε * N₃ ≤ ε :=
    calc ε * N₀ + ε * N₂ + ε * N₃ = ε * (N₀ + N₂ + N₃) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hN hε
      _ = ε := mul_one ε
  linarith only [h, h₀, h₁, h₂, h₃, h₄]

end Gains

/-- The gain of an effect `0 ≤ M ≤ 1` on a state with such parts. -/
theorem TwoQueryParts.gain_le {ψ : Matrix (Reg n q) (Reg n q) ℂ → Reg n q × Z → ℂ} (P : TwoQueryParts ψ)
    {ν : Measure (UG (Reg n q))} (hn : 1 ≤ n) (hq : 2 ≤ q) (hν : LocallyInvariant ν) {ε : ℝ} (hε : 0 ≤ ε)
    (h : IsStrongDesign ν 2 ε) (hψ : ∀ U : UG (Reg n q), vecNormSq (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) = 1)
    {M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    ∫ U, (star (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ (M *ᵥ ψ (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂ν -
        ∫ U, (star (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ (M *ᵥ ψ (U : Matrix (Reg n q) (Reg n q) ℂ))).re
          ∂haar (Reg n q) ≤ ε := by
  haveI : IsProbabilityMeasure ν := h.1
  rw [integral_form_eq P hn hν M, integral_form_eq P hn locallyInvariant_haar M]
  exact combine_gains hε (sum_norm_le P hn hψ) (partForm_zero_le P hq hν h hM hM1) (partForm_one P hq hν M)
    (partForm_two_le P hq hν h hM hM1) (partForm_three_le P hq hν h hM hM1) (partForm_four P hq hν M)

/-! ## From the parts to the design -/

private theorem trace_diagonal_single {H : Type} [Fintype H] [DecidableEq H] (i : H) :
    (Matrix.diagonal (Pi.single i 1) : Matrix H H ℂ).trace = 1 := by
  simp [trace_diagonal]

/-- The error of a strong design is nonnegative. -/
theorem IsStrongDesign.nonneg_of_nonempty {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {t : ℕ} {ν : Measure (UG ι)}
    {ε : ℝ} (h : IsStrongDesign ν t ε) : 0 ≤ ε := by
  haveI : IsProbabilityMeasure ν := h.1
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  -- an experiment without a measurement
  obtain ⟨x⟩ : Nonempty (ApproxDesign.Experiment ι t) := ⟨{
    Memory := Unit
    Kraus := Unit
    Outcome := Unit
    query := fun _ => Query.fwd
    ρ := Matrix.diagonal (Pi.single (i, ()) 1)
    ρ_psd := PosSemidef.diagonal (Pi.single_nonneg.2 zero_le_one)
    ρ_trace := trace_diagonal_single (i, ())
    K := fun _ _ => 1
    K_sum := fun _ => by simp
    M := fun _ => 1
    M_psd := fun _ => PosSemidef.one
    M_sum := by simp }⟩
  have h₁ : x.successProb ν (fun _ => true) ≤ 1 / 2 + ε / 2 := h.2 x fun _ => true
  have h₂ : x.successProb ν (fun _ => true) = 1 / 2 := by
    have e₀ : ∑ o : x.Outcome, (if (true = true) then x.prob ν o else x.prob (haar ι) o) = ∑ o, x.prob ν o :=
      Finset.sum_congr rfl fun o _ => ite_eq_left (rfl : true = true)
    have e : x.successProb ν (fun _ => true) = 1 / 2 * ∑ o, x.prob ν o := congrArg (fun r : ℝ => 1 / 2 * r) e₀
    rw [e, x.sum_prob ν, mul_one]
  linarith only [h₁, h₂]

section Effects

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- The probability of a set of outcomes. -/
private theorem sum_prob_eq (x : CoherentExperiment ι t) (μ : Measure (UG ι)) [IsProbabilityMeasure μ]
    (S : Finset x.Outcome) :
    ∑ o ∈ S, x.prob μ o = ∫ U : UG ι, ((∑ o ∈ S, x.M o) * x.run (U : Matrix ι ι ℂ)).trace.re ∂μ :=
  calc ∑ o ∈ S, x.prob μ o = ∫ U : UG ι, ∑ o ∈ S, (x.M o * x.run (U : Matrix ι ι ℂ)).trace.re ∂μ :=
        (integral_finsetSum S fun o _ => x.integrable_prob μ o).symm
    _ = ∫ U : UG ι, ((∑ o ∈ S, x.M o) * x.run (U : Matrix ι ι ℂ)).trace.re ∂μ :=
        integral_congr_fun fun U => by rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

/-- The sum over a set of outcomes is an effect. -/
private theorem one_sub_sum_posSemidef (x : CoherentExperiment ι t) (guess : x.Outcome → Bool) :
    (1 - ∑ o ∈ Finset.univ.filter (fun o => guess o = true), x.M o).PosSemidef := by
  have hsum : ∑ o ∈ Finset.univ.filter (fun o => guess o = true), x.M o +
      ∑ o ∈ Finset.univ.filter (fun o => ¬ guess o = true), x.M o = 1 :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun o => guess o = true) x.M).trans x.M_sum
  have e : 1 - ∑ o ∈ Finset.univ.filter (fun o => guess o = true), x.M o =
      ∑ o ∈ Finset.univ.filter (fun o => ¬ guess o = true), x.M o := by
    rw [← hsum, add_sub_cancel_left]
  rw [e]
  exact posSemidef_sum _ fun o _ => x.M_psd o

/-- An effect beside an environment, with regrouped indices, is an effect. -/
private theorem one_sub_reindex_posSemidef {H H' E : Type} [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']
    [Fintype E] [DecidableEq E] {A : Matrix H H ℂ} (hA : (1 - A).PosSemidef) (e : H' ≃ H × E) :
    (1 - (A ⊗ₖ (1 : Matrix E E ℂ)).submatrix e e).PosSemidef := by
  have h₁ : (1 : Matrix (H × E) (H × E) ℂ).submatrix e e = 1 := submatrix_one_equiv e
  have h₂ : 1 - (A ⊗ₖ (1 : Matrix E E ℂ)).submatrix e e = ((1 - A) ⊗ₖ (1 : Matrix E E ℂ)).submatrix e e := by
    have h₃ : (1 : Matrix (H × E) (H × E) ℂ) = (1 : Matrix H H ℂ) ⊗ₖ (1 : Matrix E E ℂ) := one_kronecker_one.symm
    rw [← h₁, h₃]
    ext a b
    exact (sub_mul ((1 : Matrix H H ℂ) (e a).1 (e b).1) (A (e a).1 (e b).1)
      ((1 : Matrix E E ℂ) (e a).2 (e b).2)).symm
  rw [h₂]
  exact (hA.kronecker PosSemidef.one).submatrix _

/-- The regrouping of register, memory and environment. -/
private def regroup (A B C : Type) : A × (B × C) ≃ (A × B) × C where
  toFun a := ((a.1, a.2.1), a.2.2)
  invFun b := (b.1.1, (b.1.2, b.2))
  left_inv _ := rfl
  right_inv _ := rfl

end Effects

/-- **A locally invariant strong 2-design is a coherent 2-design with the same error.** -/
theorem isCoherentDesign_two_of_locallyInvariant {ν : Measure (UG (Reg n q))} (hn : 1 ≤ n) (hq : 2 ≤ q)
    (hν : LocallyInvariant ν) {ε : ℝ} (h : IsStrongDesign ν 2 ε) : IsCoherentDesign ν 2 ε := by
  haveI : IsProbabilityMeasure ν := h.1
  haveI : Nonempty (Reg n q) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hε : 0 ≤ ε := h.nonneg_of_nonempty
  refine isCoherentDesign_of_gain_le fun x guess => ?_
  haveI : DecidableEq x.Kraus := Classical.decEq x.Kraus
  obtain ⟨S, hS⟩ : ∃ S : Finset x.Outcome, S = Finset.univ.filter fun o => guess o = true := ⟨_, rfl⟩
  -- the purified experiment
  obtain ⟨B, hBpsd, hBB⟩ := exists_posSemidef_mul_self x.ρ_psd
  have hB : B * Bᴴ = x.ρ := by rw [hBpsd.isHermitian.eq, hBB]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Matrix (Reg n q) (Reg n q) ℂ → Reg n q × (x.Memory × Env n q x.Memory x.Kraus 2) → ℂ,
      ψ = fun U a => cpsi x (vin B) U 2 ((a.1, a.2.1), a.2.2) := ⟨_, rfl⟩
  obtain ⟨P⟩ : Nonempty (TwoQueryParts ψ) := by
    rw [hψ]
    exact exists_twoQueryParts x (vin B)
  have hunit : ∀ U : UG (Reg n q), vecNormSq (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) = 1 := by
    intro U
    rw [hψ]
    exact (vecNormSq_comp_equiv (regroup (Reg n q) x.Memory (Env n q x.Memory x.Kraus 2))
      (cpsi x (vin B) (U : Matrix (Reg n q) (Reg n q) ℂ) 2)).trans (vecNormSq_cpsi x (x.vecNormSq_vin hB) U 2 le_rfl)
  -- the effect "Bob says `ν`"
  have hA : (∑ o ∈ S, x.M o).PosSemidef := posSemidef_sum _ fun o _ => x.M_psd o
  have hA1 : (1 - ∑ o ∈ S, x.M o).PosSemidef := by
    rw [hS]
    exact one_sub_sum_posSemidef x guess
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Reg n q × (x.Memory × Env n q x.Memory x.Kraus 2))
      (Reg n q × (x.Memory × Env n q x.Memory x.Kraus 2)) ℂ, M = ((∑ o ∈ S, x.M o) ⊗ₖ
        (1 : Matrix (Env n q x.Memory x.Kraus 2) (Env n q x.Memory x.Kraus 2) ℂ)).submatrix
          (regroup (Reg n q) x.Memory (Env n q x.Memory x.Kraus 2))
          (regroup (Reg n q) x.Memory (Env n q x.Memory x.Kraus 2)) := ⟨_, rfl⟩
  have hMpsd : M.PosSemidef := by
    rw [hM]
    exact (hA.kronecker PosSemidef.one).submatrix _
  have hM1 : (1 - M).PosSemidef := by
    rw [hM]
    exact one_sub_reindex_posSemidef hA1 (regroup (Reg n q) x.Memory (Env n q x.Memory x.Kraus 2))
  have hval : ∀ U : Matrix (Reg n q) (Reg n q) ℂ,
      ((∑ o ∈ S, x.M o) * x.run U).trace = star (ψ U) ⬝ᵥ (M *ᵥ ψ U) := by
    intro U
    calc ((∑ o ∈ S, x.M o) * x.run U).trace
        = ((∑ o ∈ S, x.M o) * ptr (cpsi x (vin B) U 2)).trace := by
          rw [x.run_eq_coutP U, ptr_cpsi x hB U 2 le_rfl]
      _ = star (cpsi x (vin B) U 2) ⬝ᵥ (((∑ o ∈ S, x.M o) ⊗ₖ
            (1 : Matrix (Env n q x.Memory x.Kraus 2) (Env n q x.Memory x.Kraus 2) ℂ)) *ᵥ cpsi x (vin B) U 2) :=
          trace_mul_ptr (∑ o ∈ S, x.M o) (cpsi x (vin B) U 2)
      _ = bil ((∑ o ∈ S, x.M o) ⊗ₖ (1 : Matrix (Env n q x.Memory x.Kraus 2) (Env n q x.Memory x.Kraus 2) ℂ))
            (cpsi x (vin B) U 2) (cpsi x (vin B) U 2) := star_dotProduct_mulVec_eq _ _ _
      _ = bil M (ψ U) (ψ U) := by
          rw [hM, hψ]
          exact (bil_reindex (regroup (Reg n q) x.Memory (Env n q x.Memory x.Kraus 2)) _ (cpsi x (vin B) U 2)).symm
      _ = star (ψ U) ⬝ᵥ (M *ᵥ ψ U) := (star_dotProduct_mulVec_eq M (ψ U) (ψ U)).symm
  have key : ∀ (μ : Measure (UG (Reg n q))) [IsProbabilityMeasure μ], ∑ o ∈ S, x.prob μ o =
      ∫ U : UG (Reg n q), (star (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ
        (M *ᵥ ψ (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂μ := by
    intro μ _
    exact (sum_prob_eq x μ S).trans
      (integral_congr_fun fun U => congrArg Complex.re (hval (U : Matrix (Reg n q) (Reg n q) ℂ)))
  calc ∑ o, (if guess o then x.prob ν o - x.prob (haar (Reg n q)) o else 0)
      = ∑ o ∈ S, (x.prob ν o - x.prob (haar (Reg n q)) o) := by
        rw [hS, Finset.sum_filter]
    _ = ∑ o ∈ S, x.prob ν o - ∑ o ∈ S, x.prob (haar (Reg n q)) o := by rw [Finset.sum_sub_distrib]
    _ = ∫ U : UG (Reg n q), (star (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ
          (M *ᵥ ψ (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂ν -
        ∫ U : UG (Reg n q), (star (ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ
          (M *ᵥ ψ (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂haar (Reg n q) := by
        rw [key ν, key (haar (Reg n q))]
    _ ≤ ε := P.gain_le hn hq hν hε h hunit hMpsd hM1

/-- **For two queries coherent and strong designs are the same**, for every circuit that touches every site. -/
theorem coherentIffStrongTwo : CoherentIffStrongTwo := by
  intro n q hn hq X hX ε
  exact ⟨fun h => h.isStrongDesign, isCoherentDesign_two_of_locallyInvariant hn hq (locallyInvariant_scheduleLaw X hX)⟩

end ApproxDesign

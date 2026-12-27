import Designs.Model.RandomEdgeErrors
import Designs.Operational.Coherent.Doubling
import Designs.Operational.Coherent.SiteProjections

/-!
# Second moments of locally invariant ensembles

Let `W = U ⊗ U` or `U ⊗ Ū` (`twoCopy c U`). For a locally invariant ensemble `ν` the second moments of the entries of `W` are
determined by the numbers `transfer ν c σ σ' = E tr (P_σ W P_σ' W†)`, where `P_σ = pairProj c σ`:
`E W_{XY} conj(W_{X'Y'}) = ∑_{σσ'} transfer ν c σ σ' / (d_σ d_σ') P_σ(X,X') P_σ'(Y,Y')` (`secondMoment_eq`).

For fixed `σ'` the numbers `transfer ν c σ σ' / d_σ'` are the outcome distribution of a parallel experiment: prepare
`P_σ' / d_σ'`, apply `W`, measure the `P_σ`. For fixed `σ` the same holds for the inverse of `U`. Hence they are `ε`-close to
their Haar values when `ν` is a strong design (`sum_abs_transfer_col_le`, `sum_abs_transfer_row_le`).

The first moments follow from the second ones by a partial trace over the second copy (`firstMoment_eq_haar`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment
open StrongKDesign (Avg AFwdLe ParErrLe ParTest PReg parErr parProb parRep haarLaw)

variable {n q : ℕ}

/-- `E tr (P_σ W P_σ' W†)` for `W = twoCopy c U`. -/
def transfer (ν : Measure (UG (Reg n q))) (c : Bool) (σ σ' : Fin n → Bool) : ℝ :=
  ∫ U, ((pairProj (q := q) c σ).map (algebraMap ℝ ℂ) * twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) *
    (pairProj (q := q) c σ').map (algebraMap ℝ ℂ) * (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ).trace.re ∂ν

variable {ν : Measure (UG (Reg n q))}

/-! ## Finite sums -/

section Sums

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

private theorem sum_reorder (G : α → β → γ → δ → ℂ) :
    ∑ t, ∑ t', ∑ s', ∑ s, G s t s' t' = ∑ s, ∑ t, ∑ s', ∑ t', G s t s' t' := by
  calc ∑ t, ∑ t', ∑ s', ∑ s, G s t s' t'
      = ∑ t, ∑ t', ∑ s, ∑ s', G s t s' t' :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => Finset.sum_comm
    _ = ∑ t, ∑ s, ∑ t', ∑ s', G s t s' t' := Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ t, ∑ s, ∑ s', ∑ t', G s t s' t' :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ s', ∑ t', G s t s' t' := Finset.sum_comm

private theorem sum_pull (p : α → β → ℂ) (C : γ → α → β → ℂ) (d r : γ → ℂ) :
    ∑ i, ∑ j, p i j * ∑ k, C k i j / d k * r k = ∑ k, (∑ i, ∑ j, p i j * C k i j) / d k * r k := by
  calc ∑ i, ∑ j, p i j * ∑ k, C k i j / d k * r k
      = ∑ i, ∑ j, ∑ k, p i j * (C k i j / d k * r k) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    _ = ∑ i, ∑ k, ∑ j, p i j * (C k i j / d k * r k) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, p i j * (C k i j / d k * r k) := Finset.sum_comm
    _ = ∑ k, (∑ i, ∑ j, p i j * C k i j) / d k * r k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

private theorem sum_split (g : γ → δ → ℝ) (u : γ → α → ℝ) (v : δ → β → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, g a b * u a i * v b j = ∑ a, ∑ b, g a b * (∑ i, u a i) * (∑ j, v b j) := by
  have e : ∀ a b, g a b * (∑ i, u a i) * (∑ j, v b j) = ∑ i, ∑ j, g a b * u a i * v b j := by
    intro a b
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  calc ∑ i, ∑ j, ∑ a, ∑ b, g a b * u a i * v b j
      = ∑ i, ∑ a, ∑ j, ∑ b, g a b * u a i * v b j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, g a b * u a i * v b j := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, g a b * u a i * v b j :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, g a b * u a i * v b j := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, g a b * (∑ i, u a i) * (∑ j, v b j) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (e a b).symm

private theorem ofReal_sum_sum (f : α → β → ℝ) :
    ((∑ i, ∑ j, f i j : ℝ) : ℂ) = ∑ i, ∑ j, ((f i j : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]

/-- An entry of a conjugated matrix. -/
private theorem conj_entry (B A : Matrix β β ℂ) (x x' : β) :
    (B * A * Bᴴ) x x' = ∑ z, ∑ z', B x z * star (B x' z') * A z z' := by
  have h : (B * A * Bᴴ) x x' = ∑ z', ∑ z, B x z * A z z' * star (B x' z') := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [h]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_)
  ring

private theorem entry_left (B W : Matrix β β ℂ) (x x' y y' : β) :
    (B * W) x y * star ((B * W) x' y') = ∑ z, ∑ z', B x z * star (B x' z') * (W z y * star (W z' y')) := by
  have h : ∀ x y, (B * W) x y = ∑ z, B x z * W z y := fun x y => Matrix.mul_apply
  rw [h x y, h x' y', star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  rw [star_mul']
  ring

private theorem entry_right (W B : Matrix β β ℂ) (x x' y y' : β) :
    (W * B) x y * star ((W * B) x' y') = ∑ z, ∑ z', B z y * star (B z' y') * (W x z * star (W x' z')) := by
  have h : ∀ x y, (W * B) x y = ∑ z, W x z * B z y := fun x y => Matrix.mul_apply
  rw [h x y, h x' y', star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  rw [star_mul']
  ring

/-- For projections `P, P'` the trace of `P W P' W†` is that of `B B†` with `B = P W P'`. -/
private theorem zero_le_trace [DecidableEq β] {P P' : Matrix β β ℂ} (hP : Pᴴ = P) (hPP : P * P = P) (hP' : P'ᴴ = P')
    (hPP' : P' * P' = P') (W : Matrix β β ℂ) : 0 ≤ (P * W * P' * Wᴴ).trace := by
  have e1 : (P * W * P')ᴴ = P' * (Wᴴ * P) := by
    rw [conjTranspose_mul, conjTranspose_mul, hP, hP']
  have e2 : P * W * P' * P' = P * W * P' := by rw [Matrix.mul_assoc (P * W) P' P', hPP']
  have e3 : P * W * P' * (P * W * P')ᴴ = P * W * P' * Wᴴ * P := by
    rw [e1, ← Matrix.mul_assoc (P * W * P') P' (Wᴴ * P), e2, ← Matrix.mul_assoc (P * W * P') Wᴴ P]
  have e4 : P * (P * W * P' * Wᴴ) = P * W * P' * Wᴴ := by
    rw [← Matrix.mul_assoc P (P * W * P') Wᴴ, ← Matrix.mul_assoc P (P * W) P', ← Matrix.mul_assoc P P W, hPP]
  have e5 : (P * W * P' * (P * W * P')ᴴ).trace = (P * W * P' * Wᴴ).trace := by
    rw [e3, Matrix.trace_mul_comm (P * W * P' * Wᴴ) P, e4]
  rw [← e5]
  exact (posSemidef_self_mul_conjTranspose (P * W * P')).trace_nonneg

/-- An average of linear combinations. -/
private theorem sum_mul_integral [IsFiniteMeasure ν] (a : α → β → ℂ) (f : α → β → UG (Reg n q) → ℂ)
    (hf : ∀ i j, Continuous (f i j)) :
    ∑ i, ∑ j, a i j * ∫ U, f i j U ∂ν = ∫ U, ∑ i, ∑ j, a i j * f i j U ∂ν := by
  have hi : ∀ i j, Integrable (fun U => a i j * f i j U) ν := fun i j =>
    Rqc.integrable_of_continuous _ (continuous_const.mul (hf i j))
  have hs : ∀ i, Integrable (fun U => ∑ j, a i j * f i j U) ν := fun i =>
    integrable_finsetSum _ fun j _ => hi i j
  rw [integral_finsetSum _ fun i _ => hs i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm

end Sums

/-! ## The projections as complex matrices -/

/-- `pairProj c σ` as a complex matrix. -/
private def cProj (q : ℕ) (c : Bool) (σ : Fin n → Bool) : Matrix (RegPair n q) (RegPair n q) ℂ :=
  (pairProj (q := q) c σ).map (algebraMap ℝ ℂ)

private theorem cProj_apply (c : Bool) (σ : Fin n → Bool) (X Y : RegPair n q) :
    cProj q c σ X Y = ((pairProj c σ X Y : ℝ) : ℂ) := rfl

private theorem cProj_conjTranspose (c : Bool) (σ : Fin n → Bool) : (cProj q c σ)ᴴ = cProj q c σ := by
  ext X Y
  rw [conjTranspose_apply, cProj_apply c σ Y X, cProj_apply c σ X Y, pairProj_symm c σ Y X, Complex.star_def,
    Complex.conj_ofReal]

private theorem cProj_mul_self (hq : 2 ≤ q) (c : Bool) (σ : Fin n → Bool) : cProj q c σ * cProj q c σ = cProj q c σ := by
  ext X Y
  have h : ∑ Z, pairProj c σ X Z * pairProj c σ Z Y = pairProj (q := q) c σ X Y := by
    have h1 := congrFun (congrFun (pairProj_mul_self (q := q) hq c σ) X) Y
    rw [Matrix.mul_apply] at h1
    exact h1
  rw [Matrix.mul_apply, cProj_apply c σ X Y, ← h, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun Z _ => (Complex.ofReal_mul (pairProj c σ X Z) (pairProj c σ Z Y)).symm

private theorem cProj_posSemidef (hq : 2 ≤ q) (c : Bool) (σ : Fin n → Bool) : (cProj q c σ).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (cProj q c σ)
  rwa [cProj_conjTranspose, cProj_mul_self hq] at h

private theorem sum_cProj (c : Bool) : ∑ σ : Fin n → Bool, cProj q c σ = 1 := by
  ext X Y
  have h : ∑ σ : Fin n → Bool, pairProj c σ X Y = (1 : Matrix (RegPair n q) (RegPair n q) ℝ) X Y := by
    have h1 := congrFun (congrFun (sum_pairProj (n := n) (q := q) c) X) Y
    rw [Matrix.sum_apply] at h1
    exact h1
  have h2 : (∑ σ : Fin n → Bool, cProj q c σ) X Y = ((∑ σ : Fin n → Bool, pairProj c σ X Y : ℝ) : ℂ) := by
    rw [Matrix.sum_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun σ _ => cProj_apply c σ X Y
  rw [h2, h]
  by_cases hXY : X = Y
  · rw [hXY, Matrix.one_apply_eq, Matrix.one_apply_eq, Complex.ofReal_one]
  · rw [Matrix.one_apply_ne hXY, Matrix.one_apply_ne hXY, Complex.ofReal_zero]

private theorem trace_cProj (c : Bool) (σ : Fin n → Bool) : (cProj q c σ).trace = ((pairDim q c σ : ℝ) : ℂ) := by
  have h : ∑ X : RegPair n q, pairProj c σ X X = pairDim q c σ := trace_pairProj c σ
  rw [← h, Complex.ofReal_sum]
  rfl

/-! ## The integrand of `transfer` -/

private theorem twoCopy_true_apply (U : Matrix (Reg n q) (Reg n q) ℂ) (X Y : RegPair n q) :
    twoCopy true U X Y = U X.1 Y.1 * U X.2 Y.2 := by
  first
    | rfl
    | simp [twoCopy]

private theorem twoCopy_false_apply (U : Matrix (Reg n q) (Reg n q) ℂ) (X Y : RegPair n q) :
    twoCopy false U X Y = U X.1 Y.1 * star (U X.2 Y.2) := by
  first
    | rfl
    | simp [twoCopy]

private theorem twoCopy_conjTranspose (c : Bool) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    twoCopy c Uᴴ = (twoCopy c U)ᴴ := by
  ext X Y
  cases c
  · simp only [conjTranspose_apply, twoCopy_false_apply, star_mul']
  · simp only [conjTranspose_apply, twoCopy_true_apply, star_mul']

private theorem continuous_twoCopy (c : Bool) : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => twoCopy c U := by
  refine continuous_matrix fun X Y => ?_
  cases c
  · have h : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => U X.1 Y.1 * star (U X.2 Y.2) :=
      (continuous_id.matrix_elem X.1 Y.1).mul (continuous_id.matrix_elem X.2 Y.2).star
    exact h.congr fun U => (twoCopy_false_apply U X Y).symm
  · have h : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => U X.1 Y.1 * U X.2 Y.2 :=
      (continuous_id.matrix_elem X.1 Y.1).mul (continuous_id.matrix_elem X.2 Y.2)
    exact h.congr fun U => (twoCopy_true_apply U X Y).symm

/-- `tr (P_σ W P_σ' W†)` for `W = twoCopy c U`. -/
private def transferAt (c : Bool) (σ σ' : Fin n → Bool) (U : Matrix (Reg n q) (Reg n q) ℂ) : ℝ :=
  (cProj q c σ * twoCopy c U * cProj q c σ' * (twoCopy c U)ᴴ).trace.re

private theorem transfer_eq_integral (ν : Measure (UG (Reg n q))) (c : Bool) (σ σ' : Fin n → Bool) :
    transfer ν c σ σ' = ∫ U : UG (Reg n q), transferAt c σ σ' (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν := rfl

private theorem zero_le_trace_cProj (hq : 2 ≤ q) (c : Bool) (σ σ' : Fin n → Bool)
    (U : Matrix (Reg n q) (Reg n q) ℂ) :
    0 ≤ (cProj q c σ * twoCopy c U * cProj q c σ' * (twoCopy c U)ᴴ).trace :=
  zero_le_trace (cProj_conjTranspose c σ) (cProj_mul_self hq c σ) (cProj_conjTranspose c σ') (cProj_mul_self hq c σ')
    (twoCopy c U)

private theorem transferAt_nonneg (hq : 2 ≤ q) (c : Bool) (σ σ' : Fin n → Bool) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    0 ≤ transferAt c σ σ' U := (Complex.nonneg_iff.1 (zero_le_trace_cProj hq c σ σ' U)).1

/-- The trace is real. -/
private theorem ofReal_transferAt (hq : 2 ≤ q) (c : Bool) (σ σ' : Fin n → Bool) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    ((transferAt c σ σ' U : ℝ) : ℂ) = (cProj q c σ * twoCopy c U * cProj q c σ' * (twoCopy c U)ᴴ).trace :=
  Complex.ext (Complex.ofReal_re _)
    ((Complex.ofReal_im _).trans (Complex.nonneg_iff.1 (zero_le_trace_cProj hq c σ σ' U)).2)

private theorem continuous_transferAt (c : Bool) (σ σ' : Fin n → Bool) :
    Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => transferAt c σ σ' U := by
  have hW := continuous_twoCopy (n := n) (q := q) c
  have h : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ =>
      (cProj q c σ * twoCopy c U * cProj q c σ' * (twoCopy c U)ᴴ).trace :=
    (((continuous_const.matrix_mul hW).matrix_mul continuous_const).matrix_mul hW.matrix_conjTranspose).matrix_trace
  exact Complex.continuous_re.comp h

private theorem integrable_transferAt (ν : Measure (UG (Reg n q))) [IsFiniteMeasure ν] (c : Bool) (σ σ' : Fin n → Bool) :
    Integrable (fun U : UG (Reg n q) => transferAt c σ σ' (U : Matrix (Reg n q) (Reg n q) ℂ)) ν :=
  Rqc.integrable_of_continuous _ ((continuous_transferAt c σ σ').comp continuous_subtype_val)

private theorem sum_transferAt_row (c : Bool) (σ : Fin n → Bool) (U : UG (Reg n q)) :
    ∑ σ', transferAt c σ σ' (U : Matrix (Reg n q) (Reg n q) ℂ) = pairDim q c σ := by
  have hW := twoCopy_coisometry c U
  have h1 : ∑ σ', cProj q c σ * twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) * cProj q c σ' *
      (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ = cProj q c σ := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_cProj, Matrix.mul_one, Matrix.mul_assoc, hW, Matrix.mul_one]
  have h2 : (∑ σ', cProj q c σ * twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) * cProj q c σ' *
      (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ).trace.re =
      ∑ σ', (cProj q c σ * twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) * cProj q c σ' *
        (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ).trace.re := by
    rw [Matrix.trace_sum, Complex.re_sum]
  refine Eq.trans h2.symm ?_
  rw [h1, trace_cProj, Complex.ofReal_re]

private theorem sum_transferAt_col (c : Bool) (σ' : Fin n → Bool) (U : UG (Reg n q)) :
    ∑ σ, transferAt c σ σ' (U : Matrix (Reg n q) (Reg n q) ℂ) = pairDim q c σ' := by
  have hW := twoCopy_isometry c U
  have h1 : ∑ σ, cProj q c σ * twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) * cProj q c σ' *
      (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ =
      twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) * cProj q c σ' *
        (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ := by
    rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.sum_mul, sum_cProj, Matrix.one_mul]
  have h2 : (∑ σ, cProj q c σ * twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) * cProj q c σ' *
      (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ).trace.re =
      ∑ σ, (cProj q c σ * twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) * cProj q c σ' *
        (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ).trace.re := by
    rw [Matrix.trace_sum, Complex.re_sum]
  refine Eq.trans h2.symm ?_
  rw [h1, Matrix.trace_mul_comm (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) * cProj q c σ')
    (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ, ← Matrix.mul_assoc, hW, Matrix.one_mul, trace_cProj, Complex.ofReal_re]

/-- The inverse of `U` exchanges the two labels. -/
private theorem transferAt_conjTranspose (c : Bool) (σ σ' : Fin n → Bool) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    transferAt c σ' σ Uᴴ = transferAt c σ σ' U := by
  have h : ∀ P P' W : Matrix (RegPair n q) (RegPair n q) ℂ,
      (P' * Wᴴ * P * (Wᴴ)ᴴ).trace = (P * W * P' * Wᴴ).trace := by
    intro P P' W
    rw [conjTranspose_conjTranspose, Matrix.mul_assoc (P' * Wᴴ) P W, Matrix.trace_mul_comm (P' * Wᴴ) (P * W),
      ← Matrix.mul_assoc (P * W) P' Wᴴ]
  rw [transferAt, twoCopy_conjTranspose, h (cProj q c σ) (cProj q c σ') (twoCopy c U)]
  rfl

theorem transfer_nonneg (hq : 2 ≤ q) (c : Bool) (σ σ' : Fin n → Bool) : 0 ≤ transfer ν c σ σ' := by
  rw [transfer_eq_integral]
  exact integral_nonneg fun U => transferAt_nonneg hq c σ σ' (U : Matrix (Reg n q) (Reg n q) ℂ)

theorem sum_transfer_row [IsProbabilityMeasure ν] (c : Bool) (σ : Fin n → Bool) :
    ∑ σ', transfer ν c σ σ' = pairDim q c σ := by
  calc ∑ σ', transfer ν c σ σ'
      = ∑ σ', ∫ U : UG (Reg n q), transferAt c σ σ' (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν := rfl
    _ = ∫ U : UG (Reg n q), ∑ σ', transferAt c σ σ' (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν :=
        (integral_finsetSum _ fun σ' _ => integrable_transferAt ν c σ σ').symm
    _ = ∫ _U : UG (Reg n q), pairDim q c σ ∂ν := integral_congr_ae (.of_forall fun U => sum_transferAt_row c σ U)
    _ = pairDim q c σ := by rw [integral_const, probReal_univ, one_smul]

theorem sum_transfer_col [IsProbabilityMeasure ν] (c : Bool) (σ' : Fin n → Bool) :
    ∑ σ, transfer ν c σ σ' = pairDim q c σ' := by
  calc ∑ σ, transfer ν c σ σ'
      = ∑ σ, ∫ U : UG (Reg n q), transferAt c σ σ' (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν := rfl
    _ = ∫ U : UG (Reg n q), ∑ σ, transferAt c σ σ' (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν :=
        (integral_finsetSum _ fun σ _ => integrable_transferAt ν c σ σ').symm
    _ = ∫ _U : UG (Reg n q), pairDim q c σ' ∂ν := integral_congr_ae (.of_forall fun U => sum_transferAt_col c σ' U)
    _ = pairDim q c σ' := by rw [integral_const, probReal_univ, one_smul]

/-! ## Invariance of the second moments -/

/-- `E W_{XY} conj(W_{X'Y'})`. -/
private def mom (ν : Measure (UG (Reg n q))) (c : Bool) (X Y X' Y' : RegPair n q) : ℂ :=
  ∫ U : UG (Reg n q), twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X Y *
    star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X' Y') ∂ν

private theorem continuous_entries (c : Bool) (X Y X' Y' : RegPair n q) :
    Continuous fun U : UG (Reg n q) => twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X Y *
      star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X' Y') := by
  have h : Continuous fun U : UG (Reg n q) => twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) :=
    (continuous_twoCopy c).comp continuous_subtype_val
  exact (h.matrix_elem X Y).mul (h.matrix_elem X' Y').star

/-- The second moments as a matrix in the first indices are invariant under one-site unitaries. -/
private theorem mom_left [IsProbabilityMeasure ν] (hν : LocallyInvariant ν) (c : Bool) (Y Y' : RegPair n q) (k : Fin n)
    (a : UG (Fin q)) :
    twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) * (Matrix.of fun Z Z' => mom ν c Z Y Z' Y') *
      (twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ))ᴴ = Matrix.of fun Z Z' => mom ν c Z Y Z' Y' := by
  ext X X'
  rw [conj_entry]
  simp only [Matrix.of_apply]
  refine (sum_mul_integral (ν := ν)
    (fun Z Z' : RegPair n q => twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) X Z *
      star (twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) X' Z'))
    (fun (Z Z' : RegPair n q) (U : UG (Reg n q)) => twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) Z Y *
      star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) Z' Y'))
    fun Z Z' => continuous_entries c Z Y Z' Y').trans ?_
  refine Eq.trans ?_ (hν.integral_mul_left k a fun U : UG (Reg n q) =>
    twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X Y * star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X' Y'))
  refine integral_congr_ae (.of_forall fun U => ?_)
  have h : twoCopy c ((siteU k a * U : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) =
      twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) * twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) :=
    twoCopy_mul c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ)
  show _ = twoCopy c ((siteU k a * U : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) X Y *
    star (twoCopy c ((siteU k a * U : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) X' Y')
  rw [h]
  exact (entry_left _ _ X X' Y Y').symm

/-- The transpose of a one-site unitary. -/
private def transposeU (a : UG (Fin q)) : UG (Fin q) :=
  ⟨(a : Matrix (Fin q) (Fin q) ℂ)ᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr a.2⟩

private theorem siteU_transposeU (k : Fin n) (a : UG (Fin q)) (x y : Reg n q) :
    (siteU k (transposeU a) : Matrix (Reg n q) (Reg n q) ℂ) x y = (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) y x := by
  show (if ∀ j, j ≠ k → x j = y j then (a : Matrix (Fin q) (Fin q) ℂ) (y k) (x k) else 0) =
    if ∀ j, j ≠ k → y j = x j then (a : Matrix (Fin q) (Fin q) ℂ) (y k) (x k) else 0
  by_cases h : ∀ j, j ≠ k → x j = y j
  · have h' : ∀ j, j ≠ k → y j = x j := fun j hj => (h j hj).symm
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ ∀ j, j ≠ k → y j = x j := fun h2 => h fun j hj => (h2 j hj).symm
    rw [ite_eq_right h, ite_eq_right h']

private theorem twoCopy_siteU_transposeU (c : Bool) (k : Fin n) (a : UG (Fin q)) (Z Y : RegPair n q) :
    twoCopy c (siteU k (transposeU a) : Matrix (Reg n q) (Reg n q) ℂ) Z Y =
      twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) Y Z := by
  have h1 := siteU_transposeU k a Z.1 Y.1
  have h2 := siteU_transposeU k a Z.2 Y.2
  cases c
  · rw [twoCopy_false_apply (siteU k (transposeU a) : Matrix (Reg n q) (Reg n q) ℂ) Z Y,
      twoCopy_false_apply (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) Y Z, h1, h2]
  · rw [twoCopy_true_apply (siteU k (transposeU a) : Matrix (Reg n q) (Reg n q) ℂ) Z Y,
      twoCopy_true_apply (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) Y Z, h1, h2]

/-- The second moments as a matrix in the last indices are invariant under one-site unitaries. -/
private theorem mom_right [IsProbabilityMeasure ν] (hν : LocallyInvariant ν) (c : Bool) (X X' : RegPair n q) (k : Fin n)
    (a : UG (Fin q)) :
    twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) * (Matrix.of fun Z Z' => mom ν c X Z X' Z') *
      (twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ))ᴴ = Matrix.of fun Z Z' => mom ν c X Z X' Z' := by
  ext Y Y'
  rw [conj_entry]
  simp only [Matrix.of_apply]
  refine (sum_mul_integral (ν := ν)
    (fun Z Z' : RegPair n q => twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) Y Z *
      star (twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) Y' Z'))
    (fun (Z Z' : RegPair n q) (U : UG (Reg n q)) => twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X Z *
      star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X' Z'))
    fun Z Z' => continuous_entries c X Z X' Z').trans ?_
  refine Eq.trans ?_ (hν.integral_mul_right k (transposeU a) fun U : UG (Reg n q) =>
    twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X Y * star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X' Y'))
  refine integral_congr_ae (.of_forall fun U => ?_)
  have h : twoCopy c ((U * siteU k (transposeU a) : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) =
      twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) *
        twoCopy c (siteU k (transposeU a) : Matrix (Reg n q) (Reg n q) ℂ) :=
    twoCopy_mul c (U : Matrix (Reg n q) (Reg n q) ℂ) (siteU k (transposeU a) : Matrix (Reg n q) (Reg n q) ℂ)
  show ∑ Z, ∑ Z', twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) Y Z *
        star (twoCopy c (siteU k a : Matrix (Reg n q) (Reg n q) ℂ) Y' Z') *
          (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X Z * star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X' Z')) =
    twoCopy c ((U * siteU k (transposeU a) : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) X Y *
      star (twoCopy c ((U * siteU k (transposeU a) : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) X' Y')
  rw [h]
  refine Eq.trans ?_ (entry_right _ _ X X' Y Y').symm
  refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun Z' _ => ?_
  rw [twoCopy_siteU_transposeU c k a Z Y, twoCopy_siteU_transposeU c k a Z' Y']

/-! ## The coefficients -/

private theorem trace_expand (c : Bool) (σ σ' : Fin n → Bool) (W : Matrix (RegPair n q) (RegPair n q) ℂ) :
    (cProj q c σ * W * cProj q c σ' * Wᴴ).trace =
      ∑ S, ∑ T, ((pairProj c σ T S : ℝ) : ℂ) * ∑ S', ∑ T', ((pairProj c σ' T' S' : ℝ) : ℂ) *
        (W S S' * star (W T T')) := by
  have h1 : (cProj q c σ * W * cProj q c σ' * Wᴴ).trace =
      ∑ T, ∑ T', ∑ S', ∑ S, cProj q c σ T S * W S S' * cProj q c σ' S' T' * star (W T T') := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  refine h1.trans ((sum_reorder fun S T S' T' =>
    cProj q c σ T S * W S S' * cProj q c σ' S' T' * star (W T T')).trans ?_)
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T' _ => ?_
  rw [pairProj_symm c σ' T' S']
  show ((pairProj c σ T S : ℝ) : ℂ) * W S S' * ((pairProj c σ' S' T' : ℝ) : ℂ) * star (W T T') =
    ((pairProj c σ T S : ℝ) : ℂ) * (((pairProj c σ' S' T' : ℝ) : ℂ) * (W S S' * star (W T T')))
  ring

/-- The overlap of the second moments with `P_σ ⊗ P_σ'`. -/
private theorem coefficient_eq [IsProbabilityMeasure ν] (hq : 2 ≤ q) (c : Bool) (σ σ' : Fin n → Bool) :
    ∑ S, ∑ T, ((pairProj c σ T S : ℝ) : ℂ) * ∑ S', ∑ T', ((pairProj c σ' T' S' : ℝ) : ℂ) * mom ν c S S' T T' =
      ((transfer ν c σ σ' : ℝ) : ℂ) := by
  have h1 : ∀ S T : RegPair n q, ∑ S', ∑ T', ((pairProj c σ' T' S' : ℝ) : ℂ) * mom ν c S S' T T' =
      ∫ U : UG (Reg n q), ∑ S', ∑ T', ((pairProj c σ' T' S' : ℝ) : ℂ) *
        (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) S S' *
          star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) T T')) ∂ν := fun S T =>
    sum_mul_integral (ν := ν) (fun S' T' : RegPair n q => ((pairProj c σ' T' S' : ℝ) : ℂ))
      (fun (S' T' : RegPair n q) (U : UG (Reg n q)) => twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) S S' *
        star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) T T')) fun S' T' => continuous_entries c S S' T T'
  have hc : ∀ S T : RegPair n q, Continuous fun U : UG (Reg n q) =>
      ∑ S', ∑ T', ((pairProj c σ' T' S' : ℝ) : ℂ) * (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) S S' *
        star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) T T')) := fun S T =>
    continuous_finsetSum _ fun S' _ => continuous_finsetSum _ fun T' _ =>
      continuous_const.mul (continuous_entries c S S' T T')
  calc ∑ S, ∑ T, ((pairProj c σ T S : ℝ) : ℂ) * ∑ S', ∑ T', ((pairProj c σ' T' S' : ℝ) : ℂ) * mom ν c S S' T T'
      = ∑ S, ∑ T, ((pairProj c σ T S : ℝ) : ℂ) * ∫ U : UG (Reg n q), ∑ S', ∑ T', ((pairProj c σ' T' S' : ℝ) : ℂ) *
          (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) S S' *
            star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) T T')) ∂ν :=
        Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ =>
          congrArg (fun z : ℂ => ((pairProj c σ T S : ℝ) : ℂ) * z) (h1 S T)
    _ = ∫ U : UG (Reg n q), ∑ S, ∑ T, ((pairProj c σ T S : ℝ) : ℂ) * ∑ S', ∑ T', ((pairProj c σ' T' S' : ℝ) : ℂ) *
          (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) S S' *
            star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) T T')) ∂ν :=
        sum_mul_integral (ν := ν) (fun S T : RegPair n q => ((pairProj c σ T S : ℝ) : ℂ))
          (fun (S T : RegPair n q) (U : UG (Reg n q)) => ∑ S', ∑ T', ((pairProj c σ' T' S' : ℝ) : ℂ) *
            (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) S S' *
              star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) T T'))) hc
    _ = ∫ U : UG (Reg n q), ((transferAt c σ σ' (U : Matrix (Reg n q) (Reg n q) ℂ) : ℝ) : ℂ) ∂ν :=
        integral_congr_ae (.of_forall fun U => ((ofReal_transferAt hq c σ σ' (U : Matrix (Reg n q) (Reg n q) ℂ)).trans
          (trace_expand c σ σ' (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ)))).symm)
    _ = ((transfer ν c σ σ' : ℝ) : ℂ) := by
        rw [transfer_eq_integral]
        exact integral_complex_ofReal

/-- **The second moments of a locally invariant ensemble.** -/
theorem secondMoment_eq [IsProbabilityMeasure ν] (hq : 2 ≤ q) (hν : LocallyInvariant ν) (c : Bool)
    (X Y X' Y' : RegPair n q) :
    ∫ U, twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X Y * star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X' Y') ∂ν =
      ∑ σ, ∑ σ', ((transfer ν c σ σ' / (pairDim q c σ * pairDim q c σ') * pairProj c σ X X' * pairProj c σ' Y Y' : ℝ) : ℂ) := by
  have h1 : mom ν c X Y X' Y' = ∑ σ, ((∑ S, ∑ T, ((pairProj c σ T S : ℝ) : ℂ) * mom ν c S Y T Y') /
      ((pairDim q c σ : ℝ) : ℂ)) * ((pairProj c σ X X' : ℝ) : ℂ) :=
    eq_sum_pairProj_of_invariant hq c (Matrix.of fun Z Z' => mom ν c Z Y Z' Y') (fun k a => mom_left hν c Y Y' k a) X X'
  have h2 : ∀ S T : RegPair n q, mom ν c S Y T Y' =
      ∑ σ', ((∑ S', ∑ T', ((pairProj c σ' T' S' : ℝ) : ℂ) * mom ν c S S' T T') /
        ((pairDim q c σ' : ℝ) : ℂ)) * ((pairProj c σ' Y Y' : ℝ) : ℂ) := fun S T =>
    eq_sum_pairProj_of_invariant hq c (Matrix.of fun Z Z' => mom ν c S Z T Z') (fun k a => mom_right hν c S T k a) Y Y'
  have h3 : ∀ σ : Fin n → Bool, ∑ S, ∑ T, ((pairProj c σ T S : ℝ) : ℂ) * mom ν c S Y T Y' =
      ∑ σ', ((transfer ν c σ σ' : ℝ) : ℂ) / ((pairDim q c σ' : ℝ) : ℂ) * ((pairProj c σ' Y Y' : ℝ) : ℂ) := by
    intro σ
    calc ∑ S, ∑ T, ((pairProj c σ T S : ℝ) : ℂ) * mom ν c S Y T Y'
        = ∑ S, ∑ T, ((pairProj c σ T S : ℝ) : ℂ) *
            ∑ σ', (∑ S', ∑ T', ((pairProj c σ' T' S' : ℝ) : ℂ) * mom ν c S S' T T') /
              ((pairDim q c σ' : ℝ) : ℂ) * ((pairProj c σ' Y Y' : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ =>
            congrArg (fun z : ℂ => ((pairProj c σ T S : ℝ) : ℂ) * z) (h2 S T)
      _ = ∑ σ', (∑ S, ∑ T, ((pairProj c σ T S : ℝ) : ℂ) *
            ∑ S', ∑ T', ((pairProj c σ' T' S' : ℝ) : ℂ) * mom ν c S S' T T') /
              ((pairDim q c σ' : ℝ) : ℂ) * ((pairProj c σ' Y Y' : ℝ) : ℂ) :=
          sum_pull (fun S T : RegPair n q => ((pairProj c σ T S : ℝ) : ℂ))
            (fun (σ' : Fin n → Bool) (S T : RegPair n q) =>
              ∑ S', ∑ T', ((pairProj c σ' T' S' : ℝ) : ℂ) * mom ν c S S' T T')
            (fun σ' : Fin n → Bool => ((pairDim q c σ' : ℝ) : ℂ))
            (fun σ' : Fin n → Bool => ((pairProj c σ' Y Y' : ℝ) : ℂ))
      _ = ∑ σ', ((transfer ν c σ σ' : ℝ) : ℂ) / ((pairDim q c σ' : ℝ) : ℂ) * ((pairProj c σ' Y Y' : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun σ' _ => by rw [coefficient_eq hq c σ σ']
  refine h1.trans (Finset.sum_congr rfl fun σ _ => ?_)
  rw [h3 σ, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul]
  ring

/-! ## The first moments -/

private theorem sum_entry_sq (U : UG (Reg n q)) :
    ∑ x, ∑ y, (U : Matrix (Reg n q) (Reg n q) ℂ) x y * star ((U : Matrix (Reg n q) (Reg n q) ℂ) x y) = (q : ℂ) ^ n := by
  have h : (U : Matrix (Reg n q) (Reg n q) ℂ) * (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ = 1 :=
    Rqc.mem_unitaryGroup_iff_mul_conjTranspose.1 U.2
  have h2 : ∀ x : Reg n q, ∑ y, (U : Matrix (Reg n q) (Reg n q) ℂ) x y *
      star ((U : Matrix (Reg n q) (Reg n q) ℂ) x y) = 1 := by
    intro x
    have h3 := congrFun (congrFun h x) x
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h3
    exact h3
  rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]

/-- Tracing out the second copy of `U ⊗ U`. -/
private theorem sum_twoCopy_snd (U : UG (Reg n q)) (x y x' y' : Reg n q) :
    ∑ x₂ : Reg n q, ∑ y₂ : Reg n q, (1 : ℂ) * (twoCopy true (U : Matrix (Reg n q) (Reg n q) ℂ) (x, x₂) (y, y₂) *
      star (twoCopy true (U : Matrix (Reg n q) (Reg n q) ℂ) (x', x₂) (y', y₂))) =
      (q : ℂ) ^ n * ((U : Matrix (Reg n q) (Reg n q) ℂ) x y * star ((U : Matrix (Reg n q) (Reg n q) ℂ) x' y')) := by
  have h : ∀ x₂ y₂ : Reg n q, (1 : ℂ) * (twoCopy true (U : Matrix (Reg n q) (Reg n q) ℂ) (x, x₂) (y, y₂) *
      star (twoCopy true (U : Matrix (Reg n q) (Reg n q) ℂ) (x', x₂) (y', y₂))) =
      (U : Matrix (Reg n q) (Reg n q) ℂ) x y * star ((U : Matrix (Reg n q) (Reg n q) ℂ) x' y') *
        ((U : Matrix (Reg n q) (Reg n q) ℂ) x₂ y₂ * star ((U : Matrix (Reg n q) (Reg n q) ℂ) x₂ y₂)) := by
    intro x₂ y₂
    have e1 : twoCopy true (U : Matrix (Reg n q) (Reg n q) ℂ) (x, x₂) (y, y₂) =
        (U : Matrix (Reg n q) (Reg n q) ℂ) x y * (U : Matrix (Reg n q) (Reg n q) ℂ) x₂ y₂ := twoCopy_true_apply _ _ _
    have e2 : twoCopy true (U : Matrix (Reg n q) (Reg n q) ℂ) (x', x₂) (y', y₂) =
        (U : Matrix (Reg n q) (Reg n q) ℂ) x' y' * (U : Matrix (Reg n q) (Reg n q) ℂ) x₂ y₂ := twoCopy_true_apply _ _ _
    rw [e1, e2, star_mul']
    ring
  refine (Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun y₂ _ => h x₂ y₂).trans ?_
  rw [← sum_entry_sq U, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y₂ _ => mul_comm _ _

/-- The partial trace over the second copy, for the right side of `secondMoment_eq`. The result does not depend on `ν`. -/
private theorem sum_transfer_snd [IsProbabilityMeasure ν] (hq : 2 ≤ q) (x y x' y' : Reg n q) :
    ∑ x₂ : Reg n q, ∑ y₂ : Reg n q, ∑ σ, ∑ σ', transfer ν true σ σ' / (pairDim q true σ * pairDim q true σ') *
        pairProj true σ (x, x₂) (x', x₂) * pairProj true σ' (y, y₂) (y', y₂) =
      (∑ σ : Fin n → Bool, pairDim q true σ) *
        ((if x = x' then 1 / (q : ℝ) ^ n else 0) * (if y = y' then 1 / (q : ℝ) ^ n else 0)) := by
  have hite : ∀ (z z' : Reg n q) (d : ℝ), (if z = z' then d / (q : ℝ) ^ n else 0) =
      d * (if z = z' then 1 / (q : ℝ) ^ n else 0) := by
    intro z z' d
    by_cases h : z = z'
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  refine (sum_split (fun σ σ' : Fin n → Bool => transfer ν true σ σ' / (pairDim q true σ * pairDim q true σ'))
    (fun σ x₂ => pairProj true σ (x, x₂) (x', x₂)) (fun σ' y₂ => pairProj true σ' (y, y₂) (y', y₂))).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hcancel : ∀ (σ' : Fin n → Bool) (s r : ℝ), transfer ν true σ σ' / (pairDim q true σ * pairDim q true σ') *
      (pairDim q true σ * s) * (pairDim q true σ' * r) = transfer ν true σ σ' * (s * r) := by
    intro σ' s r
    have hd : pairDim q true σ * pairDim q true σ' ≠ 0 :=
      mul_ne_zero (pairDim_pos hq true σ).ne' (pairDim_pos hq true σ').ne'
    calc transfer ν true σ σ' / (pairDim q true σ * pairDim q true σ') * (pairDim q true σ * s) * (pairDim q true σ' * r)
        = transfer ν true σ σ' / (pairDim q true σ * pairDim q true σ') * (pairDim q true σ * pairDim q true σ') *
            (s * r) := by ring
      _ = transfer ν true σ σ' * (s * r) := by rw [div_mul_cancel₀ _ hd]
  have h : ∀ σ' : Fin n → Bool, transfer ν true σ σ' / (pairDim q true σ * pairDim q true σ') *
      (∑ x₂, pairProj true σ (x, x₂) (x', x₂)) * (∑ y₂, pairProj true σ' (y, y₂) (y', y₂)) =
      transfer ν true σ σ' *
        ((if x = x' then 1 / (q : ℝ) ^ n else 0) * (if y = y' then 1 / (q : ℝ) ^ n else 0)) := by
    intro σ'
    rw [sum_pairProj_snd hq true σ x x', sum_pairProj_snd hq true σ' y y', hite x x' (pairDim q true σ),
      hite y y' (pairDim q true σ')]
    exact hcancel σ' _ _
  refine (Finset.sum_congr rfl fun σ' _ => h σ').trans ?_
  rw [← Finset.sum_mul, sum_transfer_row]

private theorem firstMoment_aux [IsProbabilityMeasure ν] (hq : 2 ≤ q) (hν : LocallyInvariant ν) (x y x' y' : Reg n q) :
    (q : ℂ) ^ n * ∫ U : UG (Reg n q), (U : Matrix (Reg n q) (Reg n q) ℂ) x y *
        star ((U : Matrix (Reg n q) (Reg n q) ℂ) x' y') ∂ν =
      (((∑ σ : Fin n → Bool, pairDim q true σ) *
        ((if x = x' then 1 / (q : ℝ) ^ n else 0) * (if y = y' then 1 / (q : ℝ) ^ n else 0)) : ℝ) : ℂ) := by
  calc (q : ℂ) ^ n * ∫ U : UG (Reg n q), (U : Matrix (Reg n q) (Reg n q) ℂ) x y *
        star ((U : Matrix (Reg n q) (Reg n q) ℂ) x' y') ∂ν
      = ∫ U : UG (Reg n q), (q : ℂ) ^ n * ((U : Matrix (Reg n q) (Reg n q) ℂ) x y *
          star ((U : Matrix (Reg n q) (Reg n q) ℂ) x' y')) ∂ν := (integral_const_mul _ _).symm
    _ = ∫ U : UG (Reg n q), ∑ x₂ : Reg n q, ∑ y₂ : Reg n q, (1 : ℂ) *
          (twoCopy true (U : Matrix (Reg n q) (Reg n q) ℂ) (x, x₂) (y, y₂) *
            star (twoCopy true (U : Matrix (Reg n q) (Reg n q) ℂ) (x', x₂) (y', y₂))) ∂ν :=
        integral_congr_ae (.of_forall fun U => (sum_twoCopy_snd U x y x' y').symm)
    _ = ∑ x₂ : Reg n q, ∑ y₂ : Reg n q, (1 : ℂ) * ∫ U : UG (Reg n q),
          twoCopy true (U : Matrix (Reg n q) (Reg n q) ℂ) (x, x₂) (y, y₂) *
            star (twoCopy true (U : Matrix (Reg n q) (Reg n q) ℂ) (x', x₂) (y', y₂)) ∂ν :=
        (sum_mul_integral (ν := ν) (fun _ _ : Reg n q => (1 : ℂ))
          (fun (x₂ y₂ : Reg n q) (U : UG (Reg n q)) =>
            twoCopy true (U : Matrix (Reg n q) (Reg n q) ℂ) (x, x₂) (y, y₂) *
              star (twoCopy true (U : Matrix (Reg n q) (Reg n q) ℂ) (x', x₂) (y', y₂)))
          fun x₂ y₂ => continuous_entries true (x, x₂) (y, y₂) (x', x₂) (y', y₂)).symm
    _ = ∑ x₂ : Reg n q, ∑ y₂ : Reg n q, ((∑ σ, ∑ σ', transfer ν true σ σ' / (pairDim q true σ * pairDim q true σ') *
          pairProj true σ (x, x₂) (x', x₂) * pairProj true σ' (y, y₂) (y', y₂) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        rw [one_mul, ofReal_sum_sum]
        exact secondMoment_eq hq hν true (x, x₂) (y, y₂) (x', x₂) (y', y₂)
    _ = ((∑ x₂ : Reg n q, ∑ y₂ : Reg n q, ∑ σ, ∑ σ', transfer ν true σ σ' / (pairDim q true σ * pairDim q true σ') *
          pairProj true σ (x, x₂) (x', x₂) * pairProj true σ' (y, y₂) (y', y₂) : ℝ) : ℂ) :=
        (ofReal_sum_sum fun x₂ y₂ : Reg n q => ∑ σ, ∑ σ', transfer ν true σ σ' /
          (pairDim q true σ * pairDim q true σ') * pairProj true σ (x, x₂) (x', x₂) *
            pairProj true σ' (y, y₂) (y', y₂)).symm
    _ = _ := by rw [sum_transfer_snd (ν := ν) hq x y x' y']

/-- The first moments of `U ⊗ Ū` are those of Haar measure. -/
theorem firstMoment_eq_haar [IsProbabilityMeasure ν] (hq : 2 ≤ q) (hν : LocallyInvariant ν) (x y x' y' : Reg n q) :
    ∫ U : UG (Reg n q), (U : Matrix (Reg n q) (Reg n q) ℂ) x y * star ((U : Matrix (Reg n q) (Reg n q) ℂ) x' y') ∂ν =
      ∫ U : UG (Reg n q), (U : Matrix (Reg n q) (Reg n q) ℂ) x y * star ((U : Matrix (Reg n q) (Reg n q) ℂ) x' y')
        ∂haar (Reg n q) := by
  have hQ : (q : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  exact mul_left_cancel₀ hQ ((firstMoment_aux hq hν x y x' y').trans
    (firstMoment_aux (ν := haar (Reg n q)) hq locallyInvariant_haar x y x' y').symm)

/-! ## The parallel experiment -/

/-- Two copies of `U`, with a trivial reference, as a pair of registers. -/
private def pairEquiv20 (n q : ℕ) : PReg n q 2 0 × Unit ≃ RegPair n q where
  toFun u := (u.1.1 0, u.1.1 1)
  invFun X := ((![X.1, X.2], fun i => i.elim0), ())
  left_inv u := by
    refine Prod.ext (Prod.ext ?_ (funext fun i => i.elim0)) rfl
    funext i
    fin_cases i <;> rfl
  right_inv X := rfl

/-- One copy of `U` and one of `Ū`, with a trivial reference, as a pair of registers. -/
private def pairEquiv11 (n q : ℕ) : PReg n q 1 1 × Unit ≃ RegPair n q where
  toFun u := (u.1.1 0, u.1.2 0)
  invFun X := ((fun _ => X.1, fun _ => X.2), ())
  left_inv u := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext i
      exact congrArg u.1.1 (Subsingleton.elim 0 i)
    · funext i
      exact congrArg u.1.2 (Subsingleton.elim 0 i)
  right_inv X := rfl

private theorem one_unit_apply (a b : Unit) : (1 : Matrix Unit Unit ℂ) a b = 1 := by
  rw [Subsingleton.elim a b, Matrix.one_apply_eq]

private theorem parRep20 (U : Matrix (Reg n q) (Reg n q) ℂ) :
    parRep 2 0 U ⊗ₖ (1 : Matrix Unit Unit ℂ) = (twoCopy true U).submatrix (pairEquiv20 n q) (pairEquiv20 n q) := by
  ext u v
  rw [submatrix_apply, twoCopy_true_apply]
  show (∏ i : Fin 2, U (u.1.1 i) (v.1.1 i)) * (∏ j : Fin 0, star (U (u.1.2 j) (v.1.2 j))) *
      (1 : Matrix Unit Unit ℂ) u.2 v.2 = U (u.1.1 0) (v.1.1 0) * U (u.1.1 1) (v.1.1 1)
  rw [one_unit_apply, mul_one, Fin.prod_univ_two, Finset.univ_eq_empty, Finset.prod_empty, mul_one]

private theorem parRep11 (U : Matrix (Reg n q) (Reg n q) ℂ) :
    parRep 1 1 U ⊗ₖ (1 : Matrix Unit Unit ℂ) = (twoCopy false U).submatrix (pairEquiv11 n q) (pairEquiv11 n q) := by
  ext u v
  rw [submatrix_apply, twoCopy_false_apply]
  show (∏ i : Fin 1, U (u.1.1 i) (v.1.1 i)) * (∏ j : Fin 1, star (U (u.1.2 j) (v.1.2 j))) *
      (1 : Matrix Unit Unit ℂ) u.2 v.2 = U (u.1.1 0) (v.1.1 0) * star (U (u.1.2 0) (v.1.2 0))
  rw [one_unit_apply, mul_one, Fin.prod_univ_one, Fin.prod_univ_one]

/-- The parallel experiment with the input state `P_σ' / d_σ'` and the measurement of the `P_σ`. -/
private def sectorTest {p p' : ℕ} (hq : 2 ≤ q) (e : PReg n q p p' × Unit ≃ RegPair n q) (c : Bool)
    (σ' : Fin n → Bool) : ParTest n q p p' Unit (Fin n → Bool) where
  ρ := (((pairDim q c σ')⁻¹ : ℝ) : ℂ) • (cProj q c σ').submatrix e e
  ρ_psd := ((cProj_posSemidef hq c σ').submatrix _).smul
    (Complex.zero_le_real.mpr (inv_pos.mpr (pairDim_pos hq c σ')).le)
  ρ_trace := by
    rw [Matrix.trace_smul, Rqc.trace_submatrix_equiv, trace_cProj, smul_eq_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (pairDim_pos hq c σ').ne', Complex.ofReal_one]
  M σ := (cProj q c σ).submatrix e e
  M_psd σ := (cProj_posSemidef hq c σ).submatrix _
  M_sum := by
    have h : ∑ σ : Fin n → Bool, (cProj q c σ).submatrix e e = 1 := by
      rw [← StrongKDesign.sum_submatrix, sum_cProj, submatrix_one_equiv]
    exact h

private theorem parProb_sectorTest {p p' : ℕ} (hq : 2 ≤ q) (e : PReg n q p p' × Unit ≃ RegPair n q) (c : Bool)
    (he : ∀ U : Matrix (Reg n q) (Reg n q) ℂ,
      parRep p p' U ⊗ₖ (1 : Matrix Unit Unit ℂ) = (twoCopy c U).submatrix e e)
    (σ σ' : Fin n → Bool) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    parProb (sectorTest hq e c σ') U σ = (pairDim q c σ')⁻¹ * transferAt c σ σ' U := by
  show ((cProj q c σ).submatrix e e * ((parRep p p' U ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      ((((pairDim q c σ')⁻¹ : ℝ) : ℂ) • (cProj q c σ').submatrix e e) *
        (parRep p p' U ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ)).trace.re = _
  have h : cProj q c σ * (twoCopy c U * cProj q c σ' * (twoCopy c U)ᴴ) =
      cProj q c σ * twoCopy c U * cProj q c σ' * (twoCopy c U)ᴴ := by
    rw [← Matrix.mul_assoc (cProj q c σ) (twoCopy c U * cProj q c σ') (twoCopy c U)ᴴ,
      ← Matrix.mul_assoc (cProj q c σ) (twoCopy c U) (cProj q c σ')]
  rw [he U, conjTranspose_submatrix, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, submatrix_mul_equiv,
    submatrix_mul_equiv, submatrix_mul_equiv, Matrix.trace_smul, Rqc.trace_submatrix_equiv, smul_eq_mul,
    Complex.re_ofReal_mul, h]
  rfl

private theorem sum_abs_le_of_parErrLe {p p' : ℕ} (hq : 2 ≤ q) (e : PReg n q p p' × Unit ≃ RegPair n q) (c : Bool)
    (he : ∀ U : Matrix (Reg n q) (Reg n q) ℂ,
      parRep p p' U ⊗ₖ (1 : Matrix Unit Unit ℂ) = (twoCopy c U).submatrix e e)
    {μ : Avg n q} (hμ : ∀ (r : ℝ) (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ), μ (fun U => r * f U) = r * μ f) {ε : ℝ}
    (h : ParErrLe μ p p' ε) (σ' : Fin n → Bool) :
    ∑ σ, |μ (transferAt c σ σ') - haarLaw (transferAt (q := q) c σ σ')| ≤ 2 * ε * pairDim q c σ' := by
  have hd := pairDim_pos hq c σ'
  have hH : ∀ (r : ℝ) (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ),
      haarLaw (n := n) (q := q) (fun U => r * f U) = r * haarLaw f := fun r f =>
    integral_const_mul r fun U : UG (Reg n q) => f (U : Matrix (Reg n q) (Reg n q) ℂ)
  have hfun : ∀ σ : Fin n → Bool, (fun U : Matrix (Reg n q) (Reg n q) ℂ => parProb (sectorTest hq e c σ') U σ) =
      fun U => (pairDim q c σ')⁻¹ * transferAt c σ σ' U := fun σ =>
    funext fun U => parProb_sectorTest hq e c he σ σ' U
  have hterm : ∀ σ : Fin n → Bool, |μ (fun U => parProb (sectorTest hq e c σ') U σ) -
      haarLaw (fun U => parProb (sectorTest hq e c σ') U σ)| =
      (pairDim q c σ')⁻¹ * |μ (transferAt c σ σ') - haarLaw (transferAt (q := q) c σ σ')| := by
    intro σ
    rw [hfun σ, hμ (pairDim q c σ')⁻¹ (transferAt c σ σ'), hH (pairDim q c σ')⁻¹ (transferAt c σ σ'), ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hd)]
  have h1 : (1 / 2 : ℝ) * ∑ σ : Fin n → Bool, |μ (fun U => parProb (sectorTest hq e c σ') U σ) -
      haarLaw (fun U => parProb (sectorTest hq e c σ') U σ)| ≤ ε := h Unit (Fin n → Bool) (sectorTest hq e c σ')
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, ← Finset.mul_sum] at h1
  set s := ∑ σ, |μ (transferAt c σ σ') - haarLaw (transferAt (q := q) c σ σ')|
  have h2 : (pairDim q c σ')⁻¹ * s ≤ 2 * ε := by linarith only [h1]
  calc s = pairDim q c σ' * ((pairDim q c σ')⁻¹ * s) := by rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    _ ≤ pairDim q c σ' * (2 * ε) := mul_le_mul_of_nonneg_left h2 hd.le
    _ = 2 * ε * pairDim q c σ' := mul_comm _ _

private theorem sum_abs_le_of_aFwdLe (hq : 2 ≤ q) {μ : Avg n q}
    (hμ : ∀ (r : ℝ) (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ), μ (fun U => r * f U) = r * μ f) {ε : ℝ}
    (h : AFwdLe μ 2 ε) (c : Bool) (σ' : Fin n → Bool) :
    ∑ σ, |μ (transferAt c σ σ') - haarLaw (transferAt (q := q) c σ σ')| ≤ 2 * ε * pairDim q c σ' := by
  cases c
  · exact sum_abs_le_of_parErrLe hq (pairEquiv11 n q) false parRep11 hμ (h 1 1 (by norm_num)) σ'
  · exact sum_abs_le_of_parErrLe hq (pairEquiv20 n q) true parRep20 hμ (h 2 0 (by norm_num)) σ'

/-- Input `P_σ' / d_σ'`, two parallel queries `W`, measurement of the `P_σ`. -/
theorem sum_abs_transfer_col_le (hq : 2 ≤ q) {ε : ℝ} (h : IsStrongDesign ν 2 ε) (c : Bool) (σ' : Fin n → Bool) :
    ∑ σ, |transfer ν c σ σ' - transfer (haar (Reg n q)) c σ σ'| ≤ 2 * ε * pairDim q c σ' := by
  have hp : IsProbabilityMeasure ν := h.1
  have hne : Nonempty (Reg n q) := StrongKDesign.nonempty_reg (by omega)
  have h0 : AFwdLe (measureLaw ν) 2 ε := StrongKDesign.aFwdLe_of_sErrLe ((isStrongDesign_iff_sErrLe ν 2 ε).1 h)
  have hlin : ∀ (r : ℝ) (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ),
      measureLaw ν (fun U => r * f U) = r * measureLaw ν f := fun r f =>
    integral_const_mul r fun U : UG (Reg n q) => f (U : Matrix (Reg n q) (Reg n q) ℂ)
  exact sum_abs_le_of_aFwdLe hq hlin h0 c σ'

/-- The same for the inverse of `U`. -/
theorem sum_abs_transfer_row_le (hq : 2 ≤ q) {ε : ℝ} (h : IsStrongDesign ν 2 ε) (c : Bool) (σ : Fin n → Bool) :
    ∑ σ', |transfer ν c σ σ' - transfer (haar (Reg n q)) c σ σ'| ≤ 2 * ε * pairDim q c σ := by
  have hne : Nonempty (Reg n q) := StrongKDesign.nonempty_reg (by omega)
  have h0 : AFwdLe (fun f => ∫ U : UG (Reg n q), f (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂ν) 2 ε :=
    aFwdLe_conjTranspose_of_isStrongDesign h
  have h1 : ∑ σ' : Fin n → Bool, |∫ U : UG (Reg n q), transferAt c σ' σ (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂ν -
      haarLaw (transferAt (q := q) c σ' σ)| ≤ 2 * ε * pairDim q c σ :=
    sum_abs_le_of_aFwdLe hq
      (μ := fun f => ∫ U : UG (Reg n q), f (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂ν)
      (fun r f => integral_const_mul r fun U : UG (Reg n q) => f (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ) h0 c σ
  have e1 : ∀ σ' : Fin n → Bool, ∫ U : UG (Reg n q), transferAt c σ' σ (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂ν =
      transfer ν c σ σ' := by
    intro σ'
    rw [transfer_eq_integral]
    exact integral_congr_ae (.of_forall fun U => transferAt_conjTranspose c σ σ' (U : Matrix (Reg n q) (Reg n q) ℂ))
  have e2 : ∀ σ' : Fin n → Bool, haarLaw (transferAt (q := q) c σ' σ) = transfer (haar (Reg n q)) c σ σ' := by
    intro σ'
    have h2 : ∫ U : UG (Reg n q), transferAt c σ' σ (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂haar (Reg n q) =
        ∫ U : UG (Reg n q), transferAt c σ' σ (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) :=
      integral_inv_eq_self (fun U : UG (Reg n q) => transferAt c σ' σ (U : Matrix (Reg n q) (Reg n q) ℂ)) (haar (Reg n q))
    have h3 : ∫ U : UG (Reg n q), transferAt c σ' σ (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂haar (Reg n q) =
        ∫ U : UG (Reg n q), transferAt c σ σ' (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) :=
      integral_congr_ae (.of_forall fun U => transferAt_conjTranspose c σ σ' (U : Matrix (Reg n q) (Reg n q) ℂ))
    exact h2.symm.trans h3
  have e3 : ∀ σ' : Fin n → Bool, |transfer ν c σ σ' - transfer (haar (Reg n q)) c σ σ'| =
      |∫ U : UG (Reg n q), transferAt c σ' σ (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ ∂ν -
        haarLaw (transferAt (q := q) c σ' σ)| := by
    intro σ'
    rw [e1 σ', e2 σ']
  exact (Finset.sum_congr rfl fun σ' _ => e3 σ').trans_le h1

end ApproxDesign

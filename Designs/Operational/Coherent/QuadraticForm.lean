import Designs.Operational.Coherent.SecondMoment

/-!
# The gain of a coherent superposition of two-query words of the same charge

Consider vectors `amp U = ∑_{X,Y} W_{XY} v(·, X, Y)`, linear in the entries of `W = twoCopy c U`. In an experiment with two
queries the component of the final state that belongs to all words of a given kind, in superposition, has this form, and the
output index of the last query is one of the four indices of `W` (`EndsWithQuery`). This is the only fact about the experiment
that is used: it makes the norm of the projection of `v` onto `P_σ ⊗ P_σ'` depend on one of the two labels only.

* `integral_ampl_eq`: the expectation of `⟨amp, M amp⟩` is a combination of the numbers `sectorForm c v M σ σ'`, with the
  coefficients `transfer ν c σ σ' / (d_σ d_σ')`.
* `sectorForm_one_eq`: for `M = 1` they are `g σ d_σ' + g' σ' d_σ` with `g, g' ≥ 0`.
* `gain_le`: for an effect `0 ≤ M ≤ 1` the expectation of `⟨amp, M amp⟩` under a strong design exceeds that under Haar by at
  most `ε E_Haar ‖amp‖²`. The first query, and all interference between words, play no role.
-/

open Matrix MeasureTheory Rqc.Cascade
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment

variable {n q : ℕ}

/-- The output index `x` of the last query is one of the four indices of `W_{XY}`, and the rest does not depend on it. -/
def EndsWithQuery (v : Reg n q → RegPair n q → RegPair n q → ℂ) : Prop :=
  ∃ u : RegPair n q → Reg n q → ℂ,
    (∀ x X Y, v x X Y = if x = Y.2 then u X Y.1 else 0) ∨ (∀ x X Y, v x X Y = if x = Y.1 then u X Y.2 else 0) ∨
      (∀ x X Y, v x X Y = if x = X.2 then u Y X.1 else 0) ∨ (∀ x X Y, v x X Y = if x = X.1 then u Y X.2 else 0)

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The vector `∑_{X,Y} W_{XY} v(·, X, Y)`. -/
def ampl (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    Reg n q × Z → ℂ := fun z => ∑ X, ∑ Y, twoCopy c U X Y * v z X Y

/-- The norm of the projection of `v` onto `P_σ ⊗ P_σ'`, weighted with `M`. -/
def sectorForm (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ) (M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ)
    (σ σ' : Fin n → Bool) : ℝ :=
  (∑ X, ∑ X', ∑ Y, ∑ Y', ((pairProj c σ X X' * pairProj c σ' Y Y' : ℝ) : ℂ) *
    (star (fun z => v z X' Y') ⬝ᵥ (M *ᵥ fun z => v z X Y))).re

/-! ## Finite sums -/

section Sums

private theorem sum_four {A B : Type} [Fintype A] [Fintype B] (F : A → A → B → B → ℂ) :
    ∑ X, ∑ X', ∑ Y, ∑ Y', F X X' Y Y' = ∑ i : A × B, ∑ j : A × B, F i.1 j.1 i.2 j.2 :=
  calc ∑ X, ∑ X', ∑ Y, ∑ Y', F X X' Y Y'
      = ∑ X, ∑ Y, ∑ X', ∑ Y', F X X' Y Y' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ X, ∑ Y, ∑ j : A × B, F X j.1 Y j.2 :=
        Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ =>
          (Fintype.sum_prod_type fun j : A × B => F X j.1 Y j.2).symm
    _ = ∑ i : A × B, ∑ j : A × B, F i.1 j.1 i.2 j.2 :=
        (Fintype.sum_prod_type fun i : A × B => ∑ j : A × B, F i.1 j.1 i.2 j.2).symm

private theorem sum_swap_four {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (F : A → B → C → D → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d
      = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem sum_pull_out {A W : Type} [Fintype A] [Fintype W] (K : A → A → A → A → ℂ)
    (D : W → A → A → A → A → ℂ) :
    ∑ X, ∑ X', ∑ Y, ∑ Y', K X X' Y Y' * ∑ w, D w X X' Y Y' =
      ∑ w, ∑ X, ∑ X', ∑ Y, ∑ Y', K X X' Y Y' * D w X X' Y Y' :=
  calc ∑ X, ∑ X', ∑ Y, ∑ Y', K X X' Y Y' * ∑ w, D w X X' Y Y'
      = ∑ X, ∑ X', ∑ Y, ∑ Y', ∑ w, K X X' Y Y' * D w X X' Y Y' :=
        Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun Y _ =>
          Finset.sum_congr rfl fun Y' _ => by rw [Finset.mul_sum]
    _ = ∑ X, ∑ X', ∑ Y, ∑ w, ∑ Y', K X X' Y Y' * D w X X' Y Y' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ X, ∑ X', ∑ w, ∑ Y, ∑ Y', K X X' Y Y' * D w X X' Y Y' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ X, ∑ w, ∑ X', ∑ Y, ∑ Y', K X X' Y Y' * D w X X' Y Y' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ w, ∑ X, ∑ X', ∑ Y, ∑ Y', K X X' Y Y' * D w X X' Y Y' := Finset.sum_comm

private theorem sum_star_delta {A : Type} [Fintype A] [DecidableEq A] (a b : A) (s t : ℂ) :
    ∑ x, star (if x = a then s else 0) * (if x = b then t else 0) = if b = a then star s * t else 0 := by
  rw [Finset.sum_eq_single b (fun x _ hx => by rw [ite_eq_right hx, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left (rfl : b = b)]
  by_cases hb : b = a
  · rw [ite_eq_left hb, ite_eq_left hb]
  · rw [ite_eq_right hb, ite_eq_right hb, star_zero, zero_mul]

/-- A kernel whose partial trace over `B` is `r` times the identity, against a function that is diagonal on `B`. -/
private theorem sum_partialTrace {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : A → B → A → B → ℝ) (r : ℝ) (hG : ∀ a a', ∑ b, G a b a' b = if a = a' then r else 0) (f : A → A → ℂ) :
    ∑ a, ∑ b, ∑ a', ∑ b', ((G a b a' b' : ℝ) : ℂ) * (if b = b' then f a a' else 0) = (r : ℂ) * ∑ a, f a a := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ b, ∑ a', ∑ b', ((G a b a' b' : ℝ) : ℂ) * (if b = b' then f a a' else 0)
      = ∑ b, ∑ a', ((G a b a' b : ℝ) : ℂ) * f a a' := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single b (fun b' _ hb => by rw [ite_eq_right (Ne.symm hb), mul_zero])
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left (rfl : b = b)]
    _ = ∑ a', ∑ b, ((G a b a' b : ℝ) : ℂ) * f a a' := Finset.sum_comm
    _ = ∑ a', ((if a = a' then r else 0 : ℝ) : ℂ) * f a a' := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [← hG a a', Complex.ofReal_sum, Finset.sum_mul]
    _ = (r : ℂ) * f a a := by
        rw [Finset.sum_eq_single a
          (fun a' _ ha => by rw [ite_eq_right (Ne.symm ha), Complex.ofReal_zero, zero_mul])
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left (rfl : a = a)]

private theorem quad_sum {I H : Type} [Fintype I] [Fintype H] (a : I → ℂ) (V : I → H → ℂ) (M : Matrix H H ℂ) :
    star (∑ j, a j • V j) ⬝ᵥ (M *ᵥ (∑ i, a i • V i)) =
      ∑ j, ∑ i, star (a j) * a i * (star (V j) ⬝ᵥ (M *ᵥ V i)) := by
  rw [star_sum, Matrix.mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact (mul_assoc _ _ _).symm

/-- A sum against a real symmetric projection `R` is a sum of diagonal terms, for the vectors `∑_j R k j V j`. -/
private theorem sum_idem {I H : Type} [Fintype I] [Fintype H] (R : I → I → ℝ) (hsymm : ∀ i j, R i j = R j i)
    (hidem : ∀ i j, ∑ k, R i k * R k j = R i j) (V : I → H → ℂ) (M : Matrix H H ℂ) :
    ∑ i, ∑ j, ((R i j : ℝ) : ℂ) * (star (V j) ⬝ᵥ (M *ᵥ V i)) =
      ∑ k, star (∑ j, ((R k j : ℝ) : ℂ) • V j) ⬝ᵥ (M *ᵥ (∑ i, ((R k i : ℝ) : ℂ) • V i)) := by
  have h : ∀ j i, ((R i j : ℝ) : ℂ) = ∑ k, star ((R k j : ℝ) : ℂ) * ((R k i : ℝ) : ℂ) := by
    intro j i
    rw [← hidem i j, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsymm i k, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    exact mul_comm _ _
  calc ∑ i, ∑ j, ((R i j : ℝ) : ℂ) * (star (V j) ⬝ᵥ (M *ᵥ V i))
      = ∑ j, ∑ i, ((R i j : ℝ) : ℂ) * (star (V j) ⬝ᵥ (M *ᵥ V i)) := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, star ((R k j : ℝ) : ℂ) * ((R k i : ℝ) : ℂ) * (star (V j) ⬝ᵥ (M *ᵥ V i)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [h j i, Finset.sum_mul]
    _ = ∑ j, ∑ k, ∑ i, star ((R k j : ℝ) : ℂ) * ((R k i : ℝ) : ℂ) * (star (V j) ⬝ᵥ (M *ᵥ V i)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, star ((R k j : ℝ) : ℂ) * ((R k i : ℝ) : ℂ) * (star (V j) ⬝ᵥ (M *ᵥ V i)) := Finset.sum_comm
    _ = ∑ k, star (∑ j, ((R k j : ℝ) : ℂ) • V j) ⬝ᵥ (M *ᵥ (∑ i, ((R k i : ℝ) : ℂ) • V i)) :=
        Finset.sum_congr rfl fun k _ => (quad_sum (fun j => ((R k j : ℝ) : ℂ)) V M).symm

private theorem re_quad_nonneg {H : Type} [Fintype H] {M : Matrix H H ℂ} (hM : M.PosSemidef) (x : H → ℂ) :
    0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re :=
  (Complex.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg x)).1

end Sums

/-! ## The norms of the projections -/

private theorem pairProj_idem (hq : 2 ≤ q) (c : Bool) (σ : Fin n → Bool) (X Y : RegPair n q) :
    ∑ k, pairProj c σ X k * pairProj c σ k Y = pairProj c σ X Y := by
  have h := congrFun (congrFun (pairProj_mul_self (n := n) (q := q) hq c σ) X) Y
  rw [Matrix.mul_apply] at h
  exact h

/-- The kernel of `P_σ ⊗ P_σ'`. -/
private def pairKer (c : Bool) (σ σ' : Fin n → Bool) (i j : RegPair n q × RegPair n q) : ℝ :=
  pairProj c σ i.1 j.1 * pairProj c σ' i.2 j.2

private theorem pairKer_symm (c : Bool) (σ σ' : Fin n → Bool) (i j : RegPair n q × RegPair n q) :
    pairKer c σ σ' i j = pairKer c σ σ' j i :=
  congrArg₂ (fun a b : ℝ => a * b) (pairProj_symm c σ i.1 j.1) (pairProj_symm c σ' i.2 j.2)

private theorem pairKer_idem (hq : 2 ≤ q) (c : Bool) (σ σ' : Fin n → Bool) (i j : RegPair n q × RegPair n q) :
    ∑ k, pairKer c σ σ' i k * pairKer c σ σ' k j = pairKer c σ σ' i j :=
  calc ∑ k, pairKer c σ σ' i k * pairKer c σ σ' k j
      = ∑ k₁ : RegPair n q, ∑ k₂ : RegPair n q, pairKer c σ σ' i (k₁, k₂) * pairKer c σ σ' (k₁, k₂) j :=
        Fintype.sum_prod_type fun k : RegPair n q × RegPair n q => pairKer c σ σ' i k * pairKer c σ σ' k j
    _ = ∑ k₁ : RegPair n q, ∑ k₂ : RegPair n q,
          pairProj c σ i.1 k₁ * pairProj c σ k₁ j.1 * (pairProj c σ' i.2 k₂ * pairProj c σ' k₂ j.2) := by
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        show pairProj c σ i.1 k₁ * pairProj c σ' i.2 k₂ * (pairProj c σ k₁ j.1 * pairProj c σ' k₂ j.2) = _
        exact mul_mul_mul_comm _ _ _ _
    _ = (∑ k₁, pairProj c σ i.1 k₁ * pairProj c σ k₁ j.1) * ∑ k₂, pairProj c σ' i.2 k₂ * pairProj c σ' k₂ j.2 := by
        rw [Finset.sum_mul_sum]
    _ = pairKer c σ σ' i j :=
        congrArg₂ (fun a b : ℝ => a * b) (pairProj_idem hq c σ i.1 j.1) (pairProj_idem hq c σ' i.2 j.2)

omit [DecidableEq Z] in
private theorem sectorForm_eq_pairs (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    (M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ) (σ σ' : Fin n → Bool) :
    sectorForm c v M σ σ' = (∑ i : RegPair n q × RegPair n q, ∑ j : RegPair n q × RegPair n q,
      ((pairKer c σ σ' i j : ℝ) : ℂ) * (star (fun z => v z j.1 j.2) ⬝ᵥ (M *ᵥ fun z => v z i.1 i.2))).re :=
  congrArg Complex.re (sum_four fun X X' Y Y' : RegPair n q => ((pairProj c σ X X' * pairProj c σ' Y Y' : ℝ) : ℂ) *
    (star (fun z => v z X' Y') ⬝ᵥ (M *ᵥ fun z => v z X Y)))

/-- The component `k` of the projection of `v` onto `P_σ ⊗ P_σ'`. -/
private def secVec (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ) (σ σ' : Fin n → Bool)
    (k : RegPair n q × RegPair n q) : Reg n q × Z → ℂ :=
  ∑ j : RegPair n q × RegPair n q, ((pairKer c σ σ' k j : ℝ) : ℂ) • fun z => v z j.1 j.2

omit [DecidableEq Z] in
private theorem sectorForm_eq_sum (hq : 2 ≤ q) (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    (M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ) (σ σ' : Fin n → Bool) :
    sectorForm c v M σ σ' = ∑ k, (star (secVec c v σ σ' k) ⬝ᵥ (M *ᵥ secVec c v σ σ' k)).re := by
  have h1 := sum_idem (fun i j : RegPair n q × RegPair n q => pairKer c σ σ' i j) (pairKer_symm c σ σ')
    (pairKer_idem hq c σ σ') (fun j z => v z j.1 j.2) M
  have h2 : sectorForm c v M σ σ' = (∑ k, star (secVec c v σ σ' k) ⬝ᵥ (M *ᵥ secVec c v σ σ' k)).re :=
    (sectorForm_eq_pairs c v M σ σ').trans (congrArg Complex.re h1)
  rw [h2, Complex.re_sum]

omit [DecidableEq Z] in
theorem sectorForm_nonneg (hq : 2 ≤ q) (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    {M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ} (hM : M.PosSemidef) (σ σ' : Fin n → Bool) :
    0 ≤ sectorForm c v M σ σ' := by
  rw [sectorForm_eq_sum hq c v M σ σ']
  exact Finset.sum_nonneg fun k _ => re_quad_nonneg hM (secVec c v σ σ' k)

theorem sectorForm_le_one (hq : 2 ≤ q) (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    {M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ} (hM : (1 - M).PosSemidef) (σ σ' : Fin n → Bool) :
    sectorForm c v M σ σ' ≤ sectorForm c v 1 σ σ' := by
  rw [sectorForm_eq_sum hq c v M σ σ', sectorForm_eq_sum hq c v 1 σ σ']
  refine Finset.sum_le_sum fun k _ => ?_
  have h := re_quad_nonneg hM (secVec c v σ σ' k)
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at h
  exact sub_nonneg.1 h

/-! ## The case `M = 1` -/

/-- A double sum over pairs, coordinate by coordinate. -/
private theorem sum_pair_pair (F : RegPair n q → RegPair n q → ℂ) :
    ∑ Y : RegPair n q, ∑ Y' : RegPair n q, F Y Y' =
      ∑ a : Reg n q, ∑ b : Reg n q, ∑ a' : Reg n q, ∑ b' : Reg n q, F (a, b) (a', b') :=
  (Fintype.sum_prod_type fun Y : RegPair n q => ∑ Y' : RegPair n q, F Y Y').trans
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Fintype.sum_prod_type fun Y' : RegPair n q => F (a, b) Y')

private theorem sum_pairProj_mul_snd (hq : 2 ≤ q) (c : Bool) (σ : Fin n → Bool) (f : Reg n q → Reg n q → ℂ) :
    ∑ Y : RegPair n q, ∑ Y' : RegPair n q, ((pairProj c σ Y Y' : ℝ) : ℂ) * (if Y.2 = Y'.2 then f Y.1 Y'.1 else 0) =
      ((pairDim q c σ / (q : ℝ) ^ n : ℝ) : ℂ) * ∑ y, f y y :=
  calc ∑ Y : RegPair n q, ∑ Y' : RegPair n q, ((pairProj c σ Y Y' : ℝ) : ℂ) * (if Y.2 = Y'.2 then f Y.1 Y'.1 else 0)
      = ∑ a : Reg n q, ∑ b : Reg n q, ∑ a' : Reg n q, ∑ b' : Reg n q,
          ((pairProj c σ (a, b) (a', b') : ℝ) : ℂ) * (if b = b' then f a a' else 0) :=
        sum_pair_pair fun Y Y' : RegPair n q =>
          ((pairProj c σ Y Y' : ℝ) : ℂ) * (if Y.2 = Y'.2 then f Y.1 Y'.1 else 0)
    _ = ((pairDim q c σ / (q : ℝ) ^ n : ℝ) : ℂ) * ∑ y, f y y :=
        sum_partialTrace (fun a b a' b' => pairProj c σ (a, b) (a', b')) _ (sum_pairProj_snd hq c σ) f

private theorem sum_pairProj_mul_fst (hq : 2 ≤ q) (c : Bool) (σ : Fin n → Bool) (f : Reg n q → Reg n q → ℂ) :
    ∑ Y : RegPair n q, ∑ Y' : RegPair n q, ((pairProj c σ Y Y' : ℝ) : ℂ) * (if Y.1 = Y'.1 then f Y.2 Y'.2 else 0) =
      ((pairDim q c σ / (q : ℝ) ^ n : ℝ) : ℂ) * ∑ y, f y y :=
  calc ∑ Y : RegPair n q, ∑ Y' : RegPair n q, ((pairProj c σ Y Y' : ℝ) : ℂ) * (if Y.1 = Y'.1 then f Y.2 Y'.2 else 0)
      = ∑ b : Reg n q, ∑ a : Reg n q, ∑ b' : Reg n q, ∑ a' : Reg n q,
          ((pairProj c σ (b, a) (b', a') : ℝ) : ℂ) * (if b = b' then f a a' else 0) :=
        sum_pair_pair fun Y Y' : RegPair n q =>
          ((pairProj c σ Y Y' : ℝ) : ℂ) * (if Y.1 = Y'.1 then f Y.2 Y'.2 else 0)
    _ = ∑ a : Reg n q, ∑ b : Reg n q, ∑ b' : Reg n q, ∑ a' : Reg n q,
          ((pairProj c σ (b, a) (b', a') : ℝ) : ℂ) * (if b = b' then f a a' else 0) := Finset.sum_comm
    _ = ∑ a : Reg n q, ∑ b : Reg n q, ∑ a' : Reg n q, ∑ b' : Reg n q,
          ((pairProj c σ (b, a) (b', a') : ℝ) : ℂ) * (if b = b' then f a a' else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ((pairDim q c σ / (q : ℝ) ^ n : ℝ) : ℂ) * ∑ y, f y y :=
        sum_partialTrace (fun a b a' b' => pairProj c σ (b, a) (b', a')) _ (sum_pairProj_fst hq c σ) f

/-- The contribution of one state of the memory to `sectorForm c v 1 σ σ'`, before the real part is taken. -/
private def partSum (c : Bool) (V : Reg n q → RegPair n q → RegPair n q → ℂ) (σ σ' : Fin n → Bool) : ℂ :=
  ∑ X, ∑ X', ∑ Y, ∑ Y', ((pairProj c σ X X' * pairProj c σ' Y Y' : ℝ) : ℂ) * ∑ x, star (V x X' Y') * V x X Y

/-- The norm of the projection of `u` onto `P_σ`, divided by `q^n`. -/
private def labelForm (c : Bool) (u : RegPair n q → Reg n q → ℂ) (σ : Fin n → Bool) : ℝ :=
  (∑ X, ∑ X', ((pairProj c σ X X' : ℝ) : ℂ) * (star (u X') ⬝ᵥ ((1 : Matrix (Reg n q) (Reg n q) ℂ) *ᵥ u X))).re /
    (q : ℝ) ^ n

private theorem labelForm_nonneg (hq : 2 ≤ q) (c : Bool) (u : RegPair n q → Reg n q → ℂ) (σ : Fin n → Bool) :
    0 ≤ labelForm c u σ := by
  have h1 : (1 : Matrix (Reg n q) (Reg n q) ℂ).PosSemidef := PosSemidef.one
  have h := sum_idem (fun X X' : RegPair n q => pairProj c σ X X') (pairProj_symm c σ) (pairProj_idem hq c σ) u
    (1 : Matrix (Reg n q) (Reg n q) ℂ)
  unfold labelForm
  refine div_nonneg ?_ (pow_nonneg (Nat.cast_nonneg q) n)
  refine le_trans ?_ (le_of_eq (congrArg Complex.re h).symm)
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun k _ => re_quad_nonneg h1 _

/-- If the output index is the part `b Y` of `Y`, the sum over it gives the partial trace of `P_σ'`. -/
private theorem partSum_re_eq (c : Bool) {V : Reg n q → RegPair n q → RegPair n q → ℂ} {u : RegPair n q → Reg n q → ℂ}
    (a b : RegPair n q → Reg n q) (σ σ' : Fin n → Bool)
    (hb : ∀ f : Reg n q → Reg n q → ℂ, ∑ Y : RegPair n q, ∑ Y' : RegPair n q,
      ((pairProj c σ' Y Y' : ℝ) : ℂ) * (if b Y = b Y' then f (a Y) (a Y') else 0) =
        ((pairDim q c σ' / (q : ℝ) ^ n : ℝ) : ℂ) * ∑ y, f y y)
    (hV : ∀ x X Y, V x X Y = if x = b Y then u X (a Y) else 0) :
    (partSum c V σ σ').re = labelForm c u σ * pairDim q c σ' := by
  have h1 : ∀ X X' Y Y' : RegPair n q, ∑ x, star (V x X' Y') * V x X Y =
      if b Y = b Y' then star (u X' (a Y')) * u X (a Y) else 0 := by
    intro X X' Y Y'
    rw [← sum_star_delta (b Y') (b Y) (u X' (a Y')) (u X (a Y))]
    exact Finset.sum_congr rfl fun x _ => by rw [hV x X' Y', hV x X Y]
  have key : ∀ X X' : RegPair n q,
      ∑ Y, ∑ Y', ((pairProj c σ X X' * pairProj c σ' Y Y' : ℝ) : ℂ) * ∑ x, star (V x X' Y') * V x X Y =
        ((pairDim q c σ' / (q : ℝ) ^ n : ℝ) : ℂ) *
          (((pairProj c σ X X' : ℝ) : ℂ) * (star (u X') ⬝ᵥ ((1 : Matrix (Reg n q) (Reg n q) ℂ) *ᵥ u X))) := by
    intro X X'
    calc ∑ Y, ∑ Y', ((pairProj c σ X X' * pairProj c σ' Y Y' : ℝ) : ℂ) * ∑ x, star (V x X' Y') * V x X Y
        = ∑ Y : RegPair n q, ∑ Y' : RegPair n q, ((pairProj c σ X X' : ℝ) : ℂ) *
            (((pairProj c σ' Y Y' : ℝ) : ℂ) * (if b Y = b Y' then star (u X' (a Y')) * u X (a Y) else 0)) := by
          refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Y' _ => ?_
          rw [h1 X X' Y Y', Complex.ofReal_mul]
          exact mul_assoc _ _ _
      _ = ((pairProj c σ X X' : ℝ) : ℂ) * ∑ Y : RegPair n q, ∑ Y' : RegPair n q,
            ((pairProj c σ' Y Y' : ℝ) : ℂ) * (if b Y = b Y' then star (u X' (a Y')) * u X (a Y) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [Finset.mul_sum]
      _ = ((pairProj c σ X X' : ℝ) : ℂ) *
            (((pairDim q c σ' / (q : ℝ) ^ n : ℝ) : ℂ) * ∑ y, star (u X' y) * u X y) :=
          congrArg (fun z : ℂ => ((pairProj c σ X X' : ℝ) : ℂ) * z) (hb fun y y' => star (u X' y') * u X y)
      _ = ((pairDim q c σ' / (q : ℝ) ^ n : ℝ) : ℂ) *
            (((pairProj c σ X X' : ℝ) : ℂ) * (star (u X') ⬝ᵥ ((1 : Matrix (Reg n q) (Reg n q) ℂ) *ᵥ u X))) := by
          rw [one_mulVec]
          exact mul_left_comm _ _ _
  have hsum : partSum c V σ σ' = ((pairDim q c σ' / (q : ℝ) ^ n : ℝ) : ℂ) *
      ∑ X, ∑ X', ((pairProj c σ X X' : ℝ) : ℂ) *
        (star (u X') ⬝ᵥ ((1 : Matrix (Reg n q) (Reg n q) ℂ) *ᵥ u X)) := by
    unfold partSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun X' _ => key X X'
  rw [hsum, Complex.re_ofReal_mul]
  unfold labelForm
  ring

private theorem partSum_swap (c : Bool) (V : Reg n q → RegPair n q → RegPair n q → ℂ) (σ σ' : Fin n → Bool) :
    partSum c V σ σ' = partSum c (fun x X Y => V x Y X) σ' σ := by
  unfold partSum
  refine (sum_swap_four fun X X' Y Y' : RegPair n q =>
    ((pairProj c σ X X' * pairProj c σ' Y Y' : ℝ) : ℂ) * ∑ x, star (V x X' Y') * V x X Y).trans ?_
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Y' _ => Finset.sum_congr rfl fun X _ =>
    Finset.sum_congr rfl fun X' _ => ?_
  show ((pairProj c σ X X' * pairProj c σ' Y Y' : ℝ) : ℂ) * ∑ x, star (V x X' Y') * V x X Y =
    ((pairProj c σ' Y Y' * pairProj c σ X X' : ℝ) : ℂ) * ∑ x, star (V x X' Y') * V x X Y
  rw [mul_comm (pairProj c σ X X') (pairProj c σ' Y Y')]

private theorem partSum_eq (hq : 2 ≤ q) (c : Bool) {V : Reg n q → RegPair n q → RegPair n q → ℂ}
    (hV : EndsWithQuery V) :
    ∃ g g' : (Fin n → Bool) → ℝ, (∀ σ, 0 ≤ g σ) ∧ (∀ σ, 0 ≤ g' σ) ∧
      ∀ σ σ', (partSum c V σ σ').re = g σ * pairDim q c σ' + g' σ' * pairDim q c σ := by
  obtain ⟨u, h | h | h | h⟩ := hV
  · refine ⟨labelForm c u, fun _ => 0, labelForm_nonneg hq c u, fun _ => le_refl 0, fun σ σ' => ?_⟩
    show (partSum c V σ σ').re = labelForm c u σ * pairDim q c σ' + 0 * pairDim q c σ
    rw [zero_mul, add_zero]
    exact partSum_re_eq c Prod.fst Prod.snd σ σ' (sum_pairProj_mul_snd hq c σ') h
  · refine ⟨labelForm c u, fun _ => 0, labelForm_nonneg hq c u, fun _ => le_refl 0, fun σ σ' => ?_⟩
    show (partSum c V σ σ').re = labelForm c u σ * pairDim q c σ' + 0 * pairDim q c σ
    rw [zero_mul, add_zero]
    exact partSum_re_eq c Prod.snd Prod.fst σ σ' (sum_pairProj_mul_fst hq c σ') h
  · refine ⟨fun _ => 0, labelForm c u, fun _ => le_refl 0, labelForm_nonneg hq c u, fun σ σ' => ?_⟩
    show (partSum c V σ σ').re = 0 * pairDim q c σ' + labelForm c u σ' * pairDim q c σ
    rw [zero_mul, zero_add, partSum_swap c V σ σ']
    exact partSum_re_eq c Prod.fst Prod.snd σ' σ (sum_pairProj_mul_snd hq c σ) fun x X Y => h x Y X
  · refine ⟨fun _ => 0, labelForm c u, fun _ => le_refl 0, labelForm_nonneg hq c u, fun σ σ' => ?_⟩
    show (partSum c V σ σ').re = 0 * pairDim q c σ' + labelForm c u σ' * pairDim q c σ
    rw [zero_mul, zero_add, partSum_swap c V σ σ']
    exact partSum_re_eq c Prod.snd Prod.fst σ' σ (sum_pairProj_mul_fst hq c σ) fun x X Y => h x Y X

private theorem sectorForm_one_eq_sum (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    (σ σ' : Fin n → Bool) :
    sectorForm c v 1 σ σ' = ∑ w, (partSum c (fun x => v (x, w)) σ σ').re := by
  have hz : ∀ X X' Y Y' : RegPair n q,
      star (fun z => v z X' Y') ⬝ᵥ ((1 : Matrix (Reg n q × Z) (Reg n q × Z) ℂ) *ᵥ fun z => v z X Y) =
        ∑ w, ∑ x, star (v (x, w) X' Y') * v (x, w) X Y := by
    intro X X' Y Y'
    rw [one_mulVec]
    exact (Fintype.sum_prod_type fun z : Reg n q × Z => star (v z X' Y') * v z X Y).trans Finset.sum_comm
  have h : ∑ X, ∑ X', ∑ Y, ∑ Y', ((pairProj c σ X X' * pairProj c σ' Y Y' : ℝ) : ℂ) *
      (star (fun z => v z X' Y') ⬝ᵥ ((1 : Matrix (Reg n q × Z) (Reg n q × Z) ℂ) *ᵥ fun z => v z X Y)) =
        ∑ w, partSum c (fun x => v (x, w)) σ σ' := by
    refine Eq.trans ?_ (sum_pull_out (fun X X' Y Y' : RegPair n q => ((pairProj c σ X X' * pairProj c σ' Y Y' : ℝ) : ℂ))
      fun (w : Z) X X' Y Y' => ∑ x, star (v (x, w) X' Y') * v (x, w) X Y)
    exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun Y _ =>
      Finset.sum_congr rfl fun Y' _ => by rw [hz X X' Y Y']
  exact (congrArg Complex.re h).trans (by rw [Complex.re_sum])

/-- Without the measurement, each part `z` of the workspace contributes a function of one label times the rank of the other. -/
theorem sectorForm_one_eq (hq : 2 ≤ q) (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    (hv : ∀ z, EndsWithQuery fun x => v (x, z)) :
    ∃ g g' : (Fin n → Bool) → ℝ, (∀ σ, 0 ≤ g σ) ∧ (∀ σ, 0 ≤ g' σ) ∧
      ∀ σ σ', sectorForm c v 1 σ σ' = g σ * pairDim q c σ' + g' σ' * pairDim q c σ := by
  choose g g' hg hg' h using fun w => partSum_eq hq c (hv w)
  refine ⟨fun σ => ∑ w, g w σ, fun σ => ∑ w, g' w σ, fun σ => Finset.sum_nonneg fun w _ => hg w σ,
    fun σ => Finset.sum_nonneg fun w _ => hg' w σ, fun σ σ' => ?_⟩
  show sectorForm c v 1 σ σ' = (∑ w, g w σ) * pairDim q c σ' + (∑ w, g' w σ') * pairDim q c σ
  rw [sectorForm_one_eq_sum c v σ σ', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => h w σ σ'

/-! ## Expectations -/

private theorem continuous_twoCopy_entry (c : Bool) (X Y : RegPair n q) :
    Continuous fun U : UG (Reg n q) => twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X Y := by
  cases c
  · show Continuous fun U : UG (Reg n q) =>
      (U : Matrix (Reg n q) (Reg n q) ℂ) X.1 Y.1 * star ((U : Matrix (Reg n q) (Reg n q) ℂ) X.2 Y.2)
    exact (continuous_subtype_val.matrix_elem _ _).mul (continuous_subtype_val.matrix_elem _ _).star
  · show Continuous fun U : UG (Reg n q) =>
      (U : Matrix (Reg n q) (Reg n q) ℂ) X.1 Y.1 * (U : Matrix (Reg n q) (Reg n q) ℂ) X.2 Y.2
    exact (continuous_subtype_val.matrix_elem _ _).mul (continuous_subtype_val.matrix_elem _ _)

omit [Fintype Z] [DecidableEq Z] in
private theorem ampl_eq_sum (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    (U : Matrix (Reg n q) (Reg n q) ℂ) :
    ampl c v U = ∑ i : RegPair n q × RegPair n q, twoCopy c U i.1 i.2 • fun z => v z i.1 i.2 := by
  funext z
  rw [Finset.sum_apply]
  exact (Fintype.sum_prod_type fun i : RegPair n q × RegPair n q => twoCopy c U i.1 i.2 * v z i.1 i.2).symm

omit [DecidableEq Z] in
private theorem quad_ampl_eq (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    (M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    star (ampl c v U) ⬝ᵥ (M *ᵥ ampl c v U) = ∑ j : RegPair n q × RegPair n q, ∑ i : RegPair n q × RegPair n q,
      twoCopy c U i.1 i.2 * star (twoCopy c U j.1 j.2) *
        (star (fun z => v z j.1 j.2) ⬝ᵥ (M *ᵥ fun z => v z i.1 i.2)) := by
  rw [ampl_eq_sum c v U]
  refine (quad_sum (fun i : RegPair n q × RegPair n q => twoCopy c U i.1 i.2) (fun i z => v z i.1 i.2) M).trans ?_
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    congrArg (fun y : ℂ => y * (star (fun z => v z j.1 j.2) ⬝ᵥ (M *ᵥ fun z => v z i.1 i.2)))
      (mul_comm (star (twoCopy c U j.1 j.2)) (twoCopy c U i.1 i.2))

omit [DecidableEq Z] in
/-- The expectation of `⟨amp, M amp⟩`. -/
theorem integral_ampl_eq {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν] (hq : 2 ≤ q) (hν : LocallyInvariant ν)
    (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ) {M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ}
    (_hM : M.IsHermitian) :
    ∫ U, (star (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ (M *ᵥ ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂ν =
      ∑ σ, ∑ σ', transfer ν c σ σ' / (pairDim q c σ * pairDim q c σ') * sectorForm c v M σ σ' := by
  have hW : ∀ j i : RegPair n q × RegPair n q, Integrable (fun U : UG (Reg n q) =>
      twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) i.1 i.2 * star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) j.1 j.2) *
        (star (fun z => v z j.1 j.2) ⬝ᵥ (M *ᵥ fun z => v z i.1 i.2))) ν := fun j i =>
    (Rqc.integrable_of_continuous ν
      ((continuous_twoCopy_entry c i.1 i.2).mul (continuous_twoCopy_entry c j.1 j.2).star)).mul_const _
  have hfun : (fun U : UG (Reg n q) => star (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ
      (M *ᵥ ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))) = fun U : UG (Reg n q) =>
        ∑ j : RegPair n q × RegPair n q, ∑ i : RegPair n q × RegPair n q,
          twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) i.1 i.2 *
            star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) j.1 j.2) *
              (star (fun z => v z j.1 j.2) ⬝ᵥ (M *ᵥ fun z => v z i.1 i.2)) :=
    funext fun U => quad_ampl_eq c v M (U : Matrix (Reg n q) (Reg n q) ℂ)
  have hint : Integrable (fun U : UG (Reg n q) => star (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ
      (M *ᵥ ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))) ν := by
    rw [hfun]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hW j i
  have hre : ∫ U, (star (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ
      (M *ᵥ ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂ν =
        (∫ U, star (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ
          (M *ᵥ ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν).re := by
    have h := integral_re (𝕜 := ℂ) (μ := ν) hint
    simp only [RCLike.re_to_complex] at h
    exact h
  -- the integral as a finite sum of second moments
  have hC : ∫ U, star (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ
      (M *ᵥ ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν =
        ∑ j : RegPair n q × RegPair n q, ∑ i : RegPair n q × RegPair n q,
          (∫ U, twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) i.1 i.2 *
            star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) j.1 j.2) ∂ν) *
              (star (fun z => v z j.1 j.2) ⬝ᵥ (M *ᵥ fun z => v z i.1 i.2)) := by
    rw [hfun, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hW j i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun i _ => hW j i]
    exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
  have hS : ∀ j i : RegPair n q × RegPair n q,
      ∫ U, twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) i.1 i.2 *
        star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) j.1 j.2) ∂ν =
          ∑ σ, ∑ σ', ((transfer ν c σ σ' / (pairDim q c σ * pairDim q c σ') : ℝ) : ℂ) *
            ((pairKer c σ σ' i j : ℝ) : ℂ) := by
    intro j i
    rw [secondMoment_eq hq hν c i.1 i.2 j.1 j.2]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ => ?_
    rw [← Complex.ofReal_mul]
    exact congrArg (fun r : ℝ => (r : ℂ)) (mul_assoc _ _ _)
  -- the terms with fixed labels
  have hF : ∀ σ σ' : Fin n → Bool,
      (∑ j : RegPair n q × RegPair n q, ∑ i : RegPair n q × RegPair n q,
        ((transfer ν c σ σ' / (pairDim q c σ * pairDim q c σ') : ℝ) : ℂ) *
          (((pairKer c σ σ' i j : ℝ) : ℂ) * (star (fun z => v z j.1 j.2) ⬝ᵥ (M *ᵥ fun z => v z i.1 i.2)))).re =
        transfer ν c σ σ' / (pairDim q c σ * pairDim q c σ') * sectorForm c v M σ σ' := by
    intro σ σ'
    have h : ∑ j : RegPair n q × RegPair n q, ∑ i : RegPair n q × RegPair n q,
        ((transfer ν c σ σ' / (pairDim q c σ * pairDim q c σ') : ℝ) : ℂ) *
          (((pairKer c σ σ' i j : ℝ) : ℂ) * (star (fun z => v z j.1 j.2) ⬝ᵥ (M *ᵥ fun z => v z i.1 i.2))) =
        ((transfer ν c σ σ' / (pairDim q c σ * pairDim q c σ') : ℝ) : ℂ) *
          ∑ i : RegPair n q × RegPair n q, ∑ j : RegPair n q × RegPair n q,
            ((pairKer c σ σ' i j : ℝ) : ℂ) * (star (fun z => v z j.1 j.2) ⬝ᵥ (M *ᵥ fun z => v z i.1 i.2)) := by
      refine Finset.sum_comm.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [h, Complex.re_ofReal_mul, sectorForm_eq_pairs c v M σ σ']
  rw [hre, hC]
  calc (∑ j : RegPair n q × RegPair n q, ∑ i : RegPair n q × RegPair n q,
          (∫ U, twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) i.1 i.2 *
            star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) j.1 j.2) ∂ν) *
              (star (fun z => v z j.1 j.2) ⬝ᵥ (M *ᵥ fun z => v z i.1 i.2))).re
      = (∑ j : RegPair n q × RegPair n q, ∑ i : RegPair n q × RegPair n q, ∑ σ : Fin n → Bool, ∑ σ' : Fin n → Bool,
          ((transfer ν c σ σ' / (pairDim q c σ * pairDim q c σ') : ℝ) : ℂ) *
            (((pairKer c σ σ' i j : ℝ) : ℂ) * (star (fun z => v z j.1 j.2) ⬝ᵥ (M *ᵥ fun z => v z i.1 i.2)))).re := by
        refine congrArg Complex.re (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_)
        rw [hS j i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun σ' _ => mul_assoc _ _ _
    _ = (∑ σ : Fin n → Bool, ∑ σ' : Fin n → Bool, ∑ j : RegPair n q × RegPair n q, ∑ i : RegPair n q × RegPair n q,
          ((transfer ν c σ σ' / (pairDim q c σ * pairDim q c σ') : ℝ) : ℂ) *
            (((pairKer c σ σ' i j : ℝ) : ℂ) * (star (fun z => v z j.1 j.2) ⬝ᵥ (M *ᵥ fun z => v z i.1 i.2)))).re :=
        congrArg Complex.re (sum_swap_four fun (j i : RegPair n q × RegPair n q) (σ σ' : Fin n → Bool) =>
          ((transfer ν c σ σ' / (pairDim q c σ * pairDim q c σ') : ℝ) : ℂ) *
            (((pairKer c σ σ' i j : ℝ) : ℂ) * (star (fun z => v z j.1 j.2) ⬝ᵥ (M *ᵥ fun z => v z i.1 i.2))))
    _ = ∑ σ, ∑ σ', transfer ν c σ σ' / (pairDim q c σ * pairDim q c σ') * sectorForm c v M σ σ' := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun σ' _ => hF σ σ'

/-! ## The gain -/

section Arithmetic

variable {S : Type} [Fintype S]

private theorem weighted_sum_eq {d : S → ℝ} (hd : ∀ σ, 0 < d σ) (g g' : S → ℝ) (K : S → S → ℝ) :
    ∑ σ, ∑ σ', K σ σ' / (d σ * d σ') * (g σ * d σ' + g' σ' * d σ) =
      ∑ σ, g σ / d σ * ∑ σ', K σ σ' + ∑ σ', g' σ' / d σ' * ∑ σ, K σ σ' := by
  have e : ∀ σ σ', K σ σ' / (d σ * d σ') * (g σ * d σ' + g' σ' * d σ) =
      g σ / d σ * K σ σ' + g' σ' / d σ' * K σ σ' := by
    intro σ σ'
    have h1 : d σ * (d σ)⁻¹ = 1 := mul_inv_cancel₀ (hd σ).ne'
    have h2 : d σ' * (d σ')⁻¹ = 1 := mul_inv_cancel₀ (hd σ').ne'
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    linear_combination (K σ σ' * g σ * (d σ)⁻¹) * h2 + (K σ σ' * g' σ' * (d σ')⁻¹) * h1
  have h1 : ∑ σ, ∑ σ', g σ / d σ * K σ σ' = ∑ σ, g σ / d σ * ∑ σ', K σ σ' :=
    Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum]
  have h2 : ∑ σ, ∑ σ', g' σ' / d σ' * K σ σ' = ∑ σ', g' σ' / d σ' * ∑ σ, K σ σ' :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun σ' _ => by rw [Finset.mul_sum])
  calc ∑ σ, ∑ σ', K σ σ' / (d σ * d σ') * (g σ * d σ' + g' σ' * d σ)
      = ∑ σ, ∑ σ', (g σ / d σ * K σ σ' + g' σ' / d σ' * K σ σ') :=
        Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ => e σ σ'
    _ = ∑ σ, ∑ σ', g σ / d σ * K σ σ' + ∑ σ, ∑ σ', g' σ' / d σ' * K σ σ' := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ σ, g σ / d σ * ∑ σ', K σ σ' + ∑ σ', g' σ' / d σ' * ∑ σ, K σ σ' := by rw [h1, h2]

/-- A matrix `H` with the row and column sums `d σ` gives the value `∑ g + ∑ g'`. -/
private theorem weighted_sum_of_marginals {d : S → ℝ} (hd : ∀ σ, 0 < d σ) (g g' : S → ℝ) {H : S → S → ℝ}
    (hr : ∀ σ, ∑ σ', H σ σ' = d σ) (hc : ∀ σ', ∑ σ, H σ σ' = d σ') :
    ∑ σ, ∑ σ', H σ σ' / (d σ * d σ') * (g σ * d σ' + g' σ' * d σ) = ∑ σ, g σ + ∑ σ', g' σ' := by
  have h1 : ∑ σ, g σ / d σ * ∑ σ', H σ σ' = ∑ σ, g σ :=
    Finset.sum_congr rfl fun σ _ => by rw [hr σ, div_mul_cancel₀ _ (hd σ).ne']
  have h2 : ∑ σ', g' σ' / d σ' * ∑ σ, H σ σ' = ∑ σ', g' σ' :=
    Finset.sum_congr rfl fun σ' _ => by rw [hc σ', div_mul_cancel₀ _ (hd σ').ne']
  rw [weighted_sum_eq hd g g' H, h1, h2]

/-- Two matrices with the row and column sums `d σ`, whose rows and columns are `2 ε d σ`-close: the positive part of the
difference has row and column sums at most `ε d σ`. -/
private theorem weighted_gain_le {d : S → ℝ} (hd : ∀ σ, 0 < d σ) {g g' : S → ℝ} (hg : ∀ σ, 0 ≤ g σ)
    (hg' : ∀ σ, 0 ≤ g' σ) {T H F : S → S → ℝ} {ε : ℝ} (hF0 : ∀ σ σ', 0 ≤ F σ σ')
    (hF : ∀ σ σ', F σ σ' ≤ g σ * d σ' + g' σ' * d σ) (hTr : ∀ σ, ∑ σ', T σ σ' = d σ) (hHr : ∀ σ, ∑ σ', H σ σ' = d σ)
    (hTc : ∀ σ', ∑ σ, T σ σ' = d σ') (hHc : ∀ σ', ∑ σ, H σ σ' = d σ')
    (hr : ∀ σ, ∑ σ', |T σ σ' - H σ σ'| ≤ 2 * ε * d σ) (hc : ∀ σ', ∑ σ, |T σ σ' - H σ σ'| ≤ 2 * ε * d σ') :
    ∑ σ, ∑ σ', T σ σ' / (d σ * d σ') * F σ σ' - ∑ σ, ∑ σ', H σ σ' / (d σ * d σ') * F σ σ' ≤
      ε * (∑ σ, g σ + ∑ σ', g' σ') := by
  obtain ⟨p, hp0, hpT, hpr, hpc⟩ : ∃ p : S → S → ℝ, (∀ σ σ', 0 ≤ p σ σ') ∧ (∀ σ σ', T σ σ' - H σ σ' ≤ p σ σ') ∧
      (∀ σ, ∑ σ', p σ σ' ≤ ε * d σ) ∧ (∀ σ', ∑ σ, p σ σ' ≤ ε * d σ') := by
    refine ⟨fun σ σ' => (|T σ σ' - H σ σ'| + (T σ σ' - H σ σ')) / 2, fun σ σ' => ?_, fun σ σ' => ?_, fun σ => ?_,
      fun σ' => ?_⟩
    · show 0 ≤ (|T σ σ' - H σ σ'| + (T σ σ' - H σ σ')) / 2
      have h := neg_abs_le (T σ σ' - H σ σ')
      linarith
    · show T σ σ' - H σ σ' ≤ (|T σ σ' - H σ σ'| + (T σ σ' - H σ σ')) / 2
      have h := le_abs_self (T σ σ' - H σ σ')
      linarith
    · show ∑ σ', (|T σ σ' - H σ σ'| + (T σ σ' - H σ σ')) / 2 ≤ ε * d σ
      have h0 : ∑ σ', (T σ σ' - H σ σ') = 0 := by rw [Finset.sum_sub_distrib, hTr σ, hHr σ, sub_self]
      rw [← Finset.sum_div, Finset.sum_add_distrib, h0]
      have h := hr σ
      linarith
    · show ∑ σ, (|T σ σ' - H σ σ'| + (T σ σ' - H σ σ')) / 2 ≤ ε * d σ'
      have h0 : ∑ σ, (T σ σ' - H σ σ') = 0 := by rw [Finset.sum_sub_distrib, hTc σ', hHc σ', sub_self]
      rw [← Finset.sum_div, Finset.sum_add_distrib, h0]
      have h := hc σ'
      linarith
  have hterm : ∀ σ σ', T σ σ' / (d σ * d σ') * F σ σ' - H σ σ' / (d σ * d σ') * F σ σ' ≤
      p σ σ' / (d σ * d σ') * (g σ * d σ' + g' σ' * d σ) := by
    intro σ σ'
    have hD : 0 < d σ * d σ' := mul_pos (hd σ) (hd σ')
    calc T σ σ' / (d σ * d σ') * F σ σ' - H σ σ' / (d σ * d σ') * F σ σ'
        = (T σ σ' - H σ σ') / (d σ * d σ') * F σ σ' := by rw [sub_div, sub_mul]
      _ ≤ p σ σ' / (d σ * d σ') * F σ σ' :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hpT σ σ') hD.le) (hF0 σ σ')
      _ ≤ p σ σ' / (d σ * d σ') * (g σ * d σ' + g' σ' * d σ) :=
          mul_le_mul_of_nonneg_left (hF σ σ') (div_nonneg (hp0 σ σ') hD.le)
  have e : ∀ (f : S → ℝ) (σ : S), f σ / d σ * (ε * d σ) = ε * f σ := by
    intro f σ
    rw [mul_left_comm, div_mul_cancel₀ _ (hd σ).ne']
  calc ∑ σ, ∑ σ', T σ σ' / (d σ * d σ') * F σ σ' - ∑ σ, ∑ σ', H σ σ' / (d σ * d σ') * F σ σ'
      = ∑ σ, ∑ σ', (T σ σ' / (d σ * d σ') * F σ σ' - H σ σ' / (d σ * d σ') * F σ σ') := by
        simp only [Finset.sum_sub_distrib]
    _ ≤ ∑ σ, ∑ σ', p σ σ' / (d σ * d σ') * (g σ * d σ' + g' σ' * d σ) :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun σ' _ => hterm σ σ'
    _ = ∑ σ, g σ / d σ * ∑ σ', p σ σ' + ∑ σ', g' σ' / d σ' * ∑ σ, p σ σ' := weighted_sum_eq hd g g' p
    _ ≤ ∑ σ, g σ / d σ * (ε * d σ) + ∑ σ', g' σ' / d σ' * (ε * d σ') :=
        add_le_add
          (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpr σ) (div_nonneg (hg σ) (hd σ).le))
          (Finset.sum_le_sum fun σ' _ => mul_le_mul_of_nonneg_left (hpc σ') (div_nonneg (hg' σ') (hd σ').le))
    _ = ∑ σ, ε * g σ + ∑ σ', ε * g' σ' :=
        congrArg₂ (fun a b : ℝ => a + b) (Finset.sum_congr rfl fun σ _ => e g σ) (Finset.sum_congr rfl fun σ' _ => e g' σ')
    _ = ε * (∑ σ, g σ + ∑ σ', g' σ') := by rw [mul_add, Finset.mul_sum, Finset.mul_sum]

end Arithmetic

/-- **The gain of a superposition of words of the same charge.** -/
theorem gain_le {ν : Measure (UG (Reg n q))} (hq : 2 ≤ q) (hν : LocallyInvariant ν) {ε : ℝ}
    (h : IsStrongDesign ν 2 ε) (c : Bool) (v : Reg n q × Z → RegPair n q → RegPair n q → ℂ)
    (hv : ∀ z, EndsWithQuery fun x => v (x, z)) {M : Matrix (Reg n q × Z) (Reg n q × Z) ℂ} (hM : M.PosSemidef)
    (hM1 : (1 - M).PosSemidef) :
    ∫ U, (star (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ (M *ᵥ ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂ν -
        ∫ U, (star (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ (M *ᵥ ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))).re
          ∂haar (Reg n q) ≤
      ε * ∫ U, vecNormSq (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) := by
  haveI : IsProbabilityMeasure ν := h.1
  have hH : LocallyInvariant (haar (Reg n q)) := locallyInvariant_haar
  obtain ⟨g, g', hg, hg', hF⟩ := sectorForm_one_eq hq c v hv
  -- the Haar expectation of the squared norm
  have hN : ∫ U, vecNormSq (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q) =
      ∑ σ, g σ + ∑ σ', g' σ' := by
    have e : ∀ U : UG (Reg n q), vecNormSq (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) =
        (star (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ ((1 : Matrix (Reg n q × Z) (Reg n q × Z) ℂ) *ᵥ
          ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))).re := by
      intro U
      rw [one_mulVec]
      exact vecNormSq_eq_re _
    calc ∫ U, vecNormSq (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂haar (Reg n q)
        = ∫ U, (star (ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ)) ⬝ᵥ ((1 : Matrix (Reg n q × Z) (Reg n q × Z) ℂ) *ᵥ
            ampl c v (U : Matrix (Reg n q) (Reg n q) ℂ))).re ∂haar (Reg n q) :=
          integral_congr_ae (Filter.Eventually.of_forall e)
      _ = ∑ σ, ∑ σ', transfer (haar (Reg n q)) c σ σ' / (pairDim q c σ * pairDim q c σ') * sectorForm c v 1 σ σ' :=
          integral_ampl_eq hq hH c v isHermitian_one
      _ = ∑ σ, ∑ σ', transfer (haar (Reg n q)) c σ σ' / (pairDim q c σ * pairDim q c σ') *
            (g σ * pairDim q c σ' + g' σ' * pairDim q c σ) :=
          Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ => by rw [hF σ σ']
      _ = ∑ σ, g σ + ∑ σ', g' σ' :=
          weighted_sum_of_marginals (pairDim_pos hq c) g g' (sum_transfer_row c) (sum_transfer_col c)
  rw [integral_ampl_eq hq hν c v hM.isHermitian, integral_ampl_eq hq hH c v hM.isHermitian, hN]
  exact weighted_gain_le (pairDim_pos hq c) hg hg' (sectorForm_nonneg hq c v hM)
    (fun σ σ' => (sectorForm_le_one hq c v hM1 σ σ').trans (le_of_eq (hF σ σ'))) (sum_transfer_row c) (sum_transfer_row c)
    (sum_transfer_col c) (sum_transfer_col c) (sum_abs_transfer_row_le hq h c) (sum_abs_transfer_col_le hq h c)

end ApproxDesign

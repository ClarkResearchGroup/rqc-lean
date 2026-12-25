import Designs.TwoCopies.VoterReduction.SameTypes
import RqcLean.Pauli.Weyl
import RqcLean.Haar.PauliTwirl

/-!
# Strong designs, mixed types: the averaged output as a Pauli-diagonal mixture

Generic machinery for the proof of Theorem 1 for one forward and one backward query.

* `mavg μ F`: the entrywise average of a matrix valued function;
* `Cov μ M K`: the covariance form of the Pauli twirl: `E[M_s(i,k) conj M_t(j,l)] = δ_{st} ∑_{s'} K(s,s')
  P_{s'}(i,k) conj P_{s'}(j,l)`; `Cov.row_sum`: `K` has row sums `1` when the `M_s` are unitary;
* `mavg_sandwich`: if `Y(ω) = ∑_{s,i,k} M_s(ω)(i,k) • β_{s,i,k}`, then
  `E[Y ρ Y†] = ∑_{s,s'} K(s,s') L_{s,s'} ρ L_{s,s'}†` with `L_{s,s'} = ∑_{i,k} P_{s'}(i,k) • β_{s,i,k}`;
* `abs_sum_mul_le`, `bound_core`: the total variation estimate `|∑_{s,s'} (K₁ − K₂)(s,s') a(s,s')| ≤ sup_{s≠0}
  tv(K₁(s,·), K₂(s,·))` for `0 ≤ a(s,s') ≤ p_s`, `∑ p_s ≤ 1`;
* `sum_pos_eq_tv`: `∑_{K₁ > K₂} (K₁ − K₂) = tv` for rows of equal mass.
-/

open MeasureTheory Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-- Entrywise average of a matrix valued function. -/
def mavg {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  Matrix.of fun i j => ∫ ω, F ω i j ∂μ

/-- Covariance form of the Pauli twirl. -/
def Cov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : PString n q → Ω → Matrix (Reg n q) (Reg n q) ℂ) (K : Matrix (PString n q) (PString n q) ℝ) : Prop :=
  ∀ s t i k j l, ∫ ω, M s ω i k * star (M t ω j l) ∂μ =
    if s = t then ∑ s', (K s s' : ℂ) * (pauli s' i k * star (pauli s' j l)) else 0

/-- The operator `L_{s,s'}` attached to a family `β`. -/
def Lg {B : Type*} [Fintype B] (β : PString n q → Reg n q → Reg n q → Matrix B B ℂ) (s s' : PString n q) :
    Matrix B B ℂ := ∑ i, ∑ k, pauli s' i k • β s i k

section Sandwich

variable {Ω : Type*} [MeasurableSpace Ω] {B : Type*} [Fintype B]

theorem comb_sum (K : Matrix (PString n q) (PString n q) ℝ)
    (X : PString n q × (Reg n q × Reg n q) → PString n q × (Reg n q × Reg n q) → ℂ) :
    ∑ t : PString n q × (Reg n q × Reg n q), ∑ t' : PString n q × (Reg n q × Reg n q),
      (if t.1 = t'.1 then ∑ s', (K t.1 s' : ℂ) * (pauli s' t.2.1 t.2.2 * star (pauli s' t'.2.1 t'.2.2)) else 0) *
        X t t' =
    ∑ s, ∑ s', (K s s' : ℂ) * ∑ u : Reg n q × Reg n q, ∑ u' : Reg n q × Reg n q,
      (pauli s' u.1 u.2 * star (pauli s' u'.1 u'.2)) * X (s, u) (s, u') := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ s : PString n q, ∀ u : Reg n q × Reg n q,
      ∑ t' : PString n q × (Reg n q × Reg n q),
        (if (s, u).1 = t'.1 then ∑ s', (K (s, u).1 s' : ℂ) *
          (pauli s' (s, u).2.1 (s, u).2.2 * star (pauli s' t'.2.1 t'.2.2)) else 0) * X (s, u) t' =
      ∑ u' : Reg n q × Reg n q, ∑ s', (K s s' : ℂ) *
        (pauli s' u.1 u.2 * star (pauli s' u'.1 u'.2)) * X (s, u) (s, u') := by
    intro s u
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun u' _ => ?_
      simp only [ite_true, Finset.sum_mul]
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  simp only [h1]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.mul_sum]
  have h2 : ∀ u : Reg n q × Reg n q, ∑ u' : Reg n q × Reg n q, ∑ s', (K s s' : ℂ) *
        (pauli s' u.1 u.2 * star (pauli s' u'.1 u'.2)) * X (s, u) (s, u') =
      ∑ s', ∑ u' : Reg n q × Reg n q, (K s s' : ℂ) *
        ((pauli s' u.1 u.2 * star (pauli s' u'.1 u'.2)) * X (s, u) (s, u')) := by
    intro u
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun u' _ => ?_
    ring
  simp only [h2]
  rw [Finset.sum_comm]

theorem mavg_sandwich (μ : Measure Ω)
    (M : PString n q → Ω → Matrix (Reg n q) (Reg n q) ℂ) (K : Matrix (PString n q) (PString n q) ℝ)
    (hcov : Cov μ M K)
    (hint : ∀ s t i k j l, Integrable (fun ω => M s ω i k * star (M t ω j l)) μ)
    (β : PString n q → Reg n q → Reg n q → Matrix B B ℂ) (ρ : Matrix B B ℂ) (Y : Ω → Matrix B B ℂ)
    (hY : ∀ ω, Y ω = ∑ s, ∑ i, ∑ k, M s ω i k • β s i k) :
    mavg μ (fun ω => Y ω * ρ * (Y ω)ᴴ) =
      ∑ s, ∑ s', (K s s' : ℂ) • (Lg β s s' * ρ * (Lg β s s')ᴴ) := by
  set c : Ω → PString n q × (Reg n q × Reg n q) → ℂ := fun ω t => M t.1 ω t.2.1 t.2.2 with hc
  set N : PString n q × (Reg n q × Reg n q) → Matrix B B ℂ := fun t => β t.1 t.2.1 t.2.2 with hN
  have hY' : ∀ ω, Y ω = ∑ t, c ω t • N t := by
    intro ω
    rw [hY ω, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
  have h1 : ∀ ω, Y ω * ρ * (Y ω)ᴴ = ∑ t, ∑ t', (c ω t * star (c ω t')) • (N t * ρ * (N t')ᴴ) := by
    intro ω
    rw [hY' ω]
    exact expand_sandwich (c ω) N ρ
  have hi : ∀ t t' (a b : B), Integrable (fun ω => (c ω t * star (c ω t')) * (N t * ρ * (N t')ᴴ) a b) μ :=
    fun t t' a b => (hint t.1 t'.1 _ _ _ _).mul_const _
  ext a b
  simp only [mavg, Matrix.of_apply]
  simp_rw [h1, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ => hi t t' a b]
  simp_rw [integral_finsetSum _ fun t' _ => hi _ t' a b, integral_mul_const]
  have h3 : ∀ t t' : PString n q × (Reg n q × Reg n q), ∫ ω, c ω t * star (c ω t') ∂μ =
      if t.1 = t'.1 then ∑ s', (K t.1 s' : ℂ) * (pauli s' t.2.1 t.2.2 * star (pauli s' t'.2.1 t'.2.2)) else 0 :=
    fun t t' => hcov t.1 t'.1 _ _ _ _
  simp_rw [h3]
  rw [comb_sum K (fun t t' => (N t * ρ * (N t')ᴴ) a b)]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  congr 1
  have := expand_sandwich (fun u : Reg n q × Reg n q => pauli s' u.1 u.2) (fun u => β s u.1 u.2) ρ
  have e : Lg β s s' = ∑ u : Reg n q × Reg n q, pauli s' u.1 u.2 • β s u.1 u.2 := by
    rw [Lg, Fintype.sum_prod_type]
  rw [e, this]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hN]

end Sandwich

end StrongDesign

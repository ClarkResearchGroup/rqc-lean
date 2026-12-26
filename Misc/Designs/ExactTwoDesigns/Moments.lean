import Designs.CutBounds.WallOperator
import Designs.Operational.Relative
import Designs.TwoCopies.VoterReduction.MixedTwirl

/-!
# Equal twirls of two copies give an exact strong 2-design

If the twirl `X ↦ ∫ (U ⊗ U) X (U ⊗ U)ᴴ` over the law `ν` is that of Haar measure, then `ν` is a strong 2-design with
error `0`, additive and relative (`isStrongDesign_of_groupTwirl_eq`).

The entries of the twirl of matrix units are the moments `∫ U_{ab} U_{cd} conj(U_{a'b'} U_{c'd'})`. The Choi matrices of
the three sectors `(2, 0)`, `(1, 1)`, `(0, 2)` have these moments as entries (`measChoi_eq_of_groupTwirl`), and the
probability of every outcome of every experiment with two queries is a function of one of these Choi matrices
(`prob_eq_of_groupTwirl`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign IsStrongRelativeDesign)

variable {n q : ℕ}

/-- The entries of the twirl of a matrix unit are moments with two entries of `U` and two of `Ū`. -/
private theorem groupTwirl_single_apply (η : Measure (UG (Reg n q))) [IsProbabilityMeasure η]
    (a b c d a' b' c' d' : Reg n q) :
    Rqc.groupTwirl η (parRepA 2 0 Unit) (Matrix.single (pairE n q (b, d)) (pairE n q (b', d')) (1 : ℂ))
        (pairE n q (a, c)) (pairE n q (a', c')) =
      ∫ U : UG (Reg n q), (U : Matrix (Reg n q) (Reg n q) ℂ) a b * (U : Matrix (Reg n q) (Reg n q) ℂ) c d *
        star ((U : Matrix (Reg n q) (Reg n q) ℂ) a' b' * (U : Matrix (Reg n q) (Reg n q) ℂ) c' d') ∂η := by
  rw [Rqc.groupTwirl_apply, Rqc.mint, Matrix.of_apply]
  refine integral_congr_ae (.of_forall fun U => ?_)
  refine (sandwich_single (parRepA 2 0 Unit U : Matrix (Two n q) (Two n q) ℂ)
    (parRepA 2 0 Unit U : Matrix (Two n q) (Two n q) ℂ) (pairE n q (a, c)) (pairE n q (a', c'))
    (pairE n q (b, d)) (pairE n q (b', d'))).trans ?_
  rw [parRepA_two_apply, parRepA_two_apply]
  rfl

variable {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν]

/-- Equal twirls have equal moments. -/
private theorem moment_eq (h : Rqc.groupTwirl ν (parRepA 2 0 Unit) = haarCE 2 0 Unit)
    (a b c d a' b' c' d' : Reg n q) :
    ∫ U : UG (Reg n q), (U : Matrix (Reg n q) (Reg n q) ℂ) a b * (U : Matrix (Reg n q) (Reg n q) ℂ) c d *
        star ((U : Matrix (Reg n q) (Reg n q) ℂ) a' b' * (U : Matrix (Reg n q) (Reg n q) ℂ) c' d') ∂ν =
      ∫ U : UG (Reg n q), (U : Matrix (Reg n q) (Reg n q) ℂ) a b * (U : Matrix (Reg n q) (Reg n q) ℂ) c d *
        star ((U : Matrix (Reg n q) (Reg n q) ℂ) a' b' * (U : Matrix (Reg n q) (Reg n q) ℂ) c' d')
          ∂haar (Reg n q) := by
  refine (groupTwirl_single_apply ν a b c d a' b' c' d').symm.trans
    (Eq.trans ?_ (groupTwirl_single_apply (haar (Reg n q)) a b c d a' b' c' d'))
  exact congrFun (congrFun (LinearMap.congr_fun h _) _) _

/-- In a sector with two queries, the entries of the Choi matrix are moments with two entries of `U` and two of `Ū`. -/
private theorem parRep_entry {p p' : ℕ} (hp : p + p' = 2) (s s' : PReg n q p p' × PReg n q p p') :
    ∃ a b c d a' b' c' d' : Reg n q, ∀ U : Matrix (Reg n q) (Reg n q) ℂ,
      parRep p p' U s.1 s.2 * star (parRep p p' U s'.1 s'.2) = U a b * U c d * star (U a' b' * U c' d') := by
  have h3 : (p = 2 ∧ p' = 0) ∨ (p = 1 ∧ p' = 1) ∨ (p = 0 ∧ p' = 2) := by omega
  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨s.1.1 0, s.2.1 0, s.1.1 1, s.2.1 1, s'.1.1 0, s'.2.1 0, s'.1.1 1, s'.2.1 1, fun U => ?_⟩
    have h : ∀ x y : PReg n q 2 0, parRep 2 0 U x y = U (x.1 0) (y.1 0) * U (x.1 1) (y.1 1) := fun x y => by
      simp [parRep, Fin.prod_univ_two]
    rw [h, h]
  · refine ⟨s.1.1 0, s.2.1 0, s'.1.2 0, s'.2.2 0, s'.1.1 0, s'.2.1 0, s.1.2 0, s.2.2 0, fun U => ?_⟩
    have h : ∀ x y : PReg n q 1 1, parRep 1 1 U x y = U (x.1 0) (y.1 0) * star (U (x.2 0) (y.2 0)) := fun x y => by
      simp [parRep]
    rw [h, h]
    simp only [star_mul', star_star]
    ring
  · refine ⟨s'.1.2 0, s'.2.2 0, s'.1.2 1, s'.2.2 1, s.1.2 0, s.2.2 0, s.1.2 1, s.2.2 1, fun U => ?_⟩
    have h : ∀ x y : PReg n q 0 2, parRep 0 2 U x y = star (U (x.2 0) (y.2 0)) * star (U (x.2 1) (y.2 1)) :=
      fun x y => by simp [parRep, Fin.prod_univ_two]
    rw [h, h]
    simp only [star_mul', star_star]
    ring

/-- Equal twirls in the sector `(2, 0)` have equal Choi matrices in every sector with two queries. -/
theorem measChoi_eq_of_groupTwirl (h : Rqc.groupTwirl ν (parRepA 2 0 Unit) = haarCE 2 0 Unit) {p p' : ℕ}
    (hp : p + p' = 2) : measChoi p p' ν = measChoi p p' (haar (Reg n q)) := by
  ext s s'
  obtain ⟨a, b, c, d, a', b', c', d', hk⟩ := parRep_entry hp s s'
  have h1 : ∀ η : Measure (UG (Reg n q)), measChoi p p' η s s' =
      ∫ U : UG (Reg n q), (U : Matrix (Reg n q) (Reg n q) ℂ) a b * (U : Matrix (Reg n q) (Reg n q) ℂ) c d *
        star ((U : Matrix (Reg n q) (Reg n q) ℂ) a' b' * (U : Matrix (Reg n q) (Reg n q) ℂ) c' d') ∂η := fun η =>
    (show measChoi p p' η s s' = ∫ U : UG (Reg n q), parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2 *
      star (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s'.1 s'.2) ∂η from rfl).trans
      (integral_congr_ae (.of_forall fun U => hk (U : Matrix (Reg n q) (Reg n q) ℂ)))
  rw [h1, h1]
  exact moment_eq h a b c d a' b' c' d'

/-- Equal twirls give equal outcome probabilities in every experiment with two queries. -/
theorem prob_eq_of_groupTwirl (h : Rqc.groupTwirl ν (parRepA 2 0 Unit) = haarCE 2 0 Unit)
    (x : ApproxDesign.Experiment (Reg n q) 2) (o : x.Outcome) : x.prob ν o = x.prob (haar (Reg n q)) o := by
  obtain ⟨p, p', I, T, _, _, N, e, hp, hrep⟩ := kOutput_parRep x.query x.toKComb
  have h1 : ∀ (η : Measure (UG (Reg n q))) [IsProbabilityMeasure η],
      x.prob η o = choiProb (x.M o) x.ρ N e (measChoi p p' η) := fun η _ =>
    integral_kProb_eq η x.query x.toKComb N e hrep
      (Ψ := fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val o
  rw [h1 ν, h1 (haar (Reg n q)), measChoi_eq_of_groupTwirl h hp]

/-- **If the two-copy twirl of `ν` is that of Haar measure, `ν` is an exact strong 2-design**, in additive and in
relative error. -/
theorem isStrongDesign_of_groupTwirl_eq (h : Rqc.groupTwirl ν (parRepA 2 0 Unit) = haarCE 2 0 Unit) :
    IsStrongDesign ν 2 0 ∧ IsStrongRelativeDesign ν 2 0 := by
  refine ⟨⟨inferInstance, fun x guess => ?_⟩, ⟨inferInstance, fun x o => ?_⟩⟩
  · have h1 := x.successProb_le_tv ν guess
    have h2 : tv (x.prob ν) (x.prob (haar (Reg n q))) = 0 := by
      rw [show x.prob ν = x.prob (haar (Reg n q)) from funext fun o => prob_eq_of_groupTwirl h x o]
      simp [tv]
    rw [h2] at h1
    exact h1
  · rw [prob_eq_of_groupTwirl h x o]
    simp

end StrongKDesign

end

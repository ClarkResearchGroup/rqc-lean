import Designs.Strong.Relative.BurnIn
import Designs.Weak.Relative.HigherMoments.TwoCopyControl.AnyGraph

/-!
# Circuits of independent blocks, and a criterion for a strong `k`-design on two copies

* `schedCE_append`, `schedCE_reversed_append`: the average over a circuit followed by an independent one is the composition
  of the averages.
* `measChoi_scheduleLaw`: the Choi matrix of a random circuit is the image of the entangled state under the average.
* **`isStrongRelativeDesign_scheduleLaw_of_decay`**: if the purities decay with the rate `x³`, then the circuit is a strong
  `k`-design with relative error `q^(2nk) x`. This is where the gates have to be Haar random: two copies control all others
  (`hsN_schedCE_le_of_decay`, `hsN_schedCE_le_of_decay_qubit`).
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (scheduleLaw)

variable {n q : ℕ}

/-! ## Blocks run one after the other -/

section Blocks

variable (t t' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The average over a circuit followed by an independent one is the composition of the averages. -/
theorem schedCE_append (A B : RandomSchedule n) (Z : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    schedCE t t' α (A.append B) Z = schedCE t t' α B (schedCE t t' α A Z) := by
  have h : ∀ i, schedCE t t' α B (((A.prob i : ℝ) : ℂ) • chanList t t' α (A.sched i) Z) =
      ∑ j, ((A.prob i * B.prob j : ℝ) : ℂ) • chanList t t' α (A.sched i ++ B.sched j) Z := fun i => by
    rw [map_smul, schedCE_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← Complex.ofReal_mul, chanList_append]
  rw [schedCE_apply, schedCE_apply t t' α A, map_sum, Finset.sum_congr rfl fun i _ => h i]
  exact Fintype.sum_prod_type fun ω : A.Ω × B.Ω =>
    ((A.prob ω.1 * B.prob ω.2 : ℝ) : ℂ) • chanList t t' α (A.sched ω.1 ++ B.sched ω.2) Z

/-- The average over the empty circuit is the identity. -/
theorem schedCE_fixed_nil (Z : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    schedCE t t' α (RandomSchedule.fixed []) Z = Z := by
  rw [schedCE_apply]
  exact (Fintype.sum_unique fun _ : Unit => ((1 : ℝ) : ℂ) • Z).trans
    ((congrArg (· • Z) Complex.ofReal_one).trans (one_smul ℂ Z))

/-- For the reversed lists the average over the second circuit comes first. -/
theorem schedCE_reversed_append (A B : RandomSchedule n) (Z : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    schedCE t t' α (reversedSchedule (A.append B)) Z =
      schedCE t t' α (reversedSchedule A) (schedCE t t' α (reversedSchedule B) Z) := by
  have h : ∀ i, ((A.prob i : ℝ) : ℂ) • chanList t t' α (A.sched i).reverse (schedCE t t' α (reversedSchedule B) Z) =
      ∑ j, ((A.prob i * B.prob j : ℝ) : ℂ) • chanList t t' α (A.sched i ++ B.sched j).reverse Z := fun i => by
    rw [schedCE_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_smul, ← Complex.ofReal_mul, List.reverse_append, chanList_append]
    rfl
  rw [schedCE_apply, schedCE_apply t t' α (reversedSchedule A)]
  exact (Fintype.sum_prod_type fun ω : A.Ω × B.Ω =>
    ((A.prob ω.1 * B.prob ω.2 : ℝ) : ℂ) • chanList t t' α (A.sched ω.1 ++ B.sched ω.2).reverse Z).trans
      (Finset.sum_congr rfl fun i _ => (h i).symm)

theorem haarCE_sub_haarCE (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    haarCE t t' α (X - haarCE t t' α X) = 0 := by
  rw [map_sub, (isCondExp_haarCE (n := n) (q := q) t t' α).idem, sub_self]

theorem hsN_sub_haarCE_le (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    hsN (X - haarCE t t' α X) ≤ hsN X :=
  hsN_sub_map_le (isCondExp_haarCE t t' α) X

end Blocks

/-! ## The Choi matrix -/

/-- The Choi matrix of a random circuit is the image of the entangled state under the average. -/
theorem measChoi_scheduleLaw (p p' : ℕ) (S : RandomSchedule n) :
    measChoi p p' (scheduleLaw q S) = schedCE p p' (PReg n q p p') S (bellOmega (PReg n q p p')) := by
  rw [← groupTwirl_scheduleLaw_parRepA, Rqc.groupTwirl_apply, measChoi_eq_mint]
  ext s s'
  simp only [Rqc.mint, Matrix.of_apply, coe_parRepA, bellOmega_conj_apply, vecMulVec_apply, Pi.star_apply, sectorVec]

theorem hsN_bellOmega (X : Type*) [Fintype X] [DecidableEq X] : hsN (bellOmega X) = (Fintype.card X : ℝ) ^ 2 := by
  have h : ∀ x : X × X, ‖bellVec X x‖ ^ 2 = if x.1 = x.2 then 1 else 0 := fun x => by
    unfold bellVec
    split_ifs <;> simp
  have h1 : ∑ x : X × X, ‖bellVec X x‖ ^ 2 = Fintype.card X := by
    rw [Finset.sum_congr rfl fun x _ => h x, Fintype.sum_prod_type]
    simp
  rw [hsN_eq_sum, ← h1, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [bellOmega, vecMulVec_apply, Pi.star_apply, norm_mul, norm_star, mul_pow, mul_comm]

/-! ## The criterion -/

/-- **Strong relative error from two copies**: if the purities decay with the rate `x³ ≤ 1`, then the circuit is a strong
`k`-design with relative error `q^(2nk) x`. -/
theorem isStrongRelativeDesign_scheduleLaw_of_decay (hq : 2 ≤ q) (hn : 2 ≤ n) {S : RandomSchedule n} {x ε : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hd : PurityDecay q S (x ^ 3)) {k : ℕ}
    (hε : (q : ℝ) ^ (k * n) * (x * (q : ℝ) ^ (k * n)) ≤ ε) :
    ApproxDesign.IsStrongRelativeDesign (scheduleLaw q S) k ε := by
  have hδ : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  have hsec : ∀ p p' : ℕ, ∀ Y : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ,
      haarCE p p' (PReg n q p p') Y = 0 → hsN (schedCE p p' (PReg n q p p') S Y) ≤ x ^ 2 * hsN Y := by
    intro p p' Y hY
    rcases hq.eq_or_lt with rfl | hq3
    · have h := hsN_schedCE_le_of_decay_qubit hn hδ hd hY
      rwa [← Real.rpow_natCast x 3, ← Real.rpow_mul hx0, show ((3 : ℕ) : ℝ) * (2 / 3) = (2 : ℕ) by norm_num,
        Real.rpow_natCast] at h
    · exact (hsN_schedCE_le_of_decay hq hn (threeSiteBound_of (k := p + p') (.inl hq3)) hδ hd hY).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0 hx1 (by norm_num)) (hsN_nonneg Y))
  refine isStrongRelativeDesign_of_hsN (by omega) (by positivity) (fun p p' hp => ?_) hε
  have h := hsec p p' _ (haarCE_sub_haarCE p p' (PReg n q p p') (bellOmega (PReg n q p p')))
  rw [map_sub, schedCE_haarCE] at h
  rw [measChoi_scheduleLaw, measChoi_haar, mul_pow]
  refine h.trans (mul_le_mul_of_nonneg_left ((hsN_sub_haarCE_le _ _ _ _).trans ?_) (sq_nonneg x))
  rw [hsN_bellOmega]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (card_preg_le (by omega) hp) 2

end StrongKDesign

end

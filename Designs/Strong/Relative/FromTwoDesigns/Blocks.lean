import Designs.Strong.Relative.BurnIn
import Designs.Weak.Relative.HigherMoments.TwoCopyControl.AnyGraph

/-!
# Circuits of independent blocks, and a criterion for a strong `k`-design on two copies

* `schedCE_append`, `schedCE_reversed_append`: the average over a circuit followed by an independent one is the
  composition of the averages.
* `measChoi_scheduleLaw`: the Choi matrix of a random circuit is the image of the entangled state under the average.
* **`isStrongRelativeDesign_scheduleLaw_of_decay`**: if the purities decay with the rate `δ ≤ 1`, then the circuit is a
  strong `k`-design with relative error `q^(2nk) δ^0.42`. This is where the gates have to be Haar random: two copies
  control all others (`hsN_schedCE_le_of_decay`, `hsN_schedCE_le_of_decay_qubit`).
* `pow_mul_rpow_le_of_log_le`: `q^(2nk) δ^0.42 ≤ ε` follows from `2.4 (2 n k log q + log (1/ε)) ≤ log (1/δ)`.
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

/-- **Strong relative error from two copies**: if the purities decay with the rate `δ ≤ 1`, then the circuit is a strong
`k`-design with relative error `q^(2nk) δ^0.42`. -/
theorem isStrongRelativeDesign_scheduleLaw_of_decay (hq : 2 ≤ q) (hn : 2 ≤ n) {S : RandomSchedule n} {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hd : PurityDecay q S δ) {k : ℕ}
    (hε : (q : ℝ) ^ (k * n) * (δ ^ (21 / 50 : ℝ) * (q : ℝ) ^ (k * n)) ≤ ε) :
    ApproxDesign.IsStrongRelativeDesign (scheduleLaw q S) k ε := by
  have hx0 : 0 ≤ δ ^ (21 / 50 : ℝ) := Real.rpow_nonneg hδ0 _
  have hx2 : (δ ^ (21 / 50 : ℝ)) ^ 2 = δ ^ (21 / 25 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0, show (21 / 50 : ℝ) * ((2 : ℕ) : ℝ) = 21 / 25 by norm_num]
  have hsec : ∀ p p' : ℕ, ∀ Y : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ,
      haarCE p p' (PReg n q p p') Y = 0 →
      hsN (schedCE p p' (PReg n q p p') S Y) ≤ (δ ^ (21 / 50 : ℝ)) ^ 2 * hsN Y := by
    intro p p' Y hY
    rw [hx2]
    rcases hq.eq_or_lt with rfl | hq3
    · exact hsN_schedCE_le_of_decay_qubit hn hδ0 hd hY
    · have h1 := Real.rpow_le_rpow_of_exponent_ge' hδ0 hδ1 (by norm_num : (0 : ℝ) ≤ 21 / 25)
        (by norm_num : (21 / 25 : ℝ) ≤ 1)
      rw [Real.rpow_one] at h1
      exact (hsN_schedCE_le_of_decay hq hn (threeSiteBound_of (k := p + p') (.inl hq3)) hδ0 hd hY).trans
        (mul_le_mul_of_nonneg_right h1 (hsN_nonneg Y))
  refine isStrongRelativeDesign_of_hsN (by omega) (by positivity) (fun p p' hp => ?_) hε
  have h := hsec p p' _ (haarCE_sub_haarCE p p' (PReg n q p p') (bellOmega (PReg n q p p')))
  rw [map_sub, schedCE_haarCE] at h
  rw [measChoi_scheduleLaw, measChoi_haar, mul_pow]
  refine h.trans (mul_le_mul_of_nonneg_left ((hsN_sub_haarCE_le _ _ _ _).trans ?_) (sq_nonneg _))
  rw [hsN_bellOmega]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (card_preg_le (by omega) hp) 2

/-- The condition of the criterion in logarithms. It uses `0.42 · 2.4 ≥ 1`. -/
theorem pow_mul_rpow_le_of_log_le (hq : 1 ≤ q) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) {k : ℕ}
    (h : 2.4 * (2 * (n * k * Real.log q) + Real.log (1 / ε)) ≤ Real.log (1 / δ)) :
    (q : ℝ) ^ (k * n) * (δ ^ (21 / 50 : ℝ) * (q : ℝ) ^ (k * n)) ≤ ε := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h0 : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le hδ1
  have hQ : (q : ℝ) ^ (k * n) = Real.exp ((k * n : ℕ) * Real.log q) := by rw [Real.exp_nat_mul, Real.exp_log hq0]
  rw [one_div, one_div, Real.log_inv, Real.log_inv, show (2.4 : ℝ) = 12 / 5 by norm_num] at h
  rw [hQ, Real.rpow_def_of_pos hδ0, ← Real.exp_add, ← Real.exp_add, ← Real.le_log_iff_exp_le hε]
  push_cast
  linarith only [h, h0]

end StrongKDesign

end

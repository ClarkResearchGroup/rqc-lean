import Designs.LowerBounds.WeakRelative.Tools

/-!
# A test for weak relative error with many independent sets

* `relative_test`: let `A i` be disjoint sets of `a` sites, and suppose that the total weight of a union of `j` of them
  after the circuit is `t ^ j`. If the circuit is a weak 2-design with relative error `ε`, then `(1 + t) ^ m`, `m` the
  number of the sets, is at most `1 + ε` times the value of Haar, which is about `(1 + q ^ (-a)) ^ m`.

The proof integrates the nonnegative function `∏ i, (1 + χ_{A i})` against the row `+` of the sign kernel.
-/

open Finset

noncomputable section

namespace StrongDesign.TorusWeak

open BlockEquilibration
open StrongDesign.WeakRelativeLower (schedAct mulVec_charF plus charF_plus)
open private sum_pi_charF from Designs.Weak.Relative.SecondMoments.Converse

private theorem sum_pow_card {ι : Type} [Fintype ι] (x : ℝ) :
    ∑ I : Finset ι, x ^ I.card = (1 + x) ^ Fintype.card ι := by
  classical
  have h : ∏ _i : ι, (1 + x) = ∑ I : Finset ι, ∏ _i ∈ I, x := by rw [Finset.prod_one_add, Finset.powerset_univ]
  simp only [Finset.prod_const, Finset.card_univ] at h
  exact h.symm

private theorem charF_mul_parity {n : ℕ} (B : Finset (Fin n)) (x : Config n) : charF B x * parity x = charF Bᶜ x := by
  have h : parity x = charF B x * charF Bᶜ x := (Finset.prod_mul_prod_compl B fun i => spin (x i)).symm
  have h1 : charF B x * charF B x = 1 := by
    rcases charF_cases B x with h2 | h2 <;> rw [h2] <;> norm_num
  rw [h, ← mul_assoc, h1, one_mul]

/-- The mean of a character over the sector of `+`. -/
private theorem sum_sector_charF_le {n : ℕ} {q : ℝ} (hq : 1 < q) (B : Finset (Fin n)) :
    ∑ τ, sectorKernel q (plus n) τ * charF B τ ≤ q⁻¹ ^ B.card + q ^ B.card * q⁻¹ ^ n := by
  have hq0 : 0 < q := by linarith only [hq]
  have hpar : parity (plus n) = 1 := Finset.prod_eq_one fun _ _ => by simp [plus, spin]
  obtain ⟨M, hM⟩ : ∃ M, M = sectorMass n q 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ 2 * M := by
    rw [hM, SLab.sectorMass_eq hq (Or.inl rfl)]
    have h : 0 ≤ q⁻¹ ^ n := pow_nonneg (inv_nonneg.2 hq0.le) n
    linarith only [h]
  have h1 : ∀ τ : Config n, sectorKernel q (plus n) τ = piWeight q τ * (1 + parity τ) / (2 * M) := fun τ => by
    have hc : parity τ = 1 ∨ parity τ = -1 := charF_cases univ τ
    rw [sectorKernel, hpar, sectorWeight_eq]
    rcases hc with h | h
    · rw [h, ite_eq_left rfl, ← hM]
      ring
    · have h3 : ¬ ((1 : ℝ) = -1) := by norm_num
      rw [h, ite_eq_right h3]
      ring
  have e : B.card + Bᶜ.card = n := (Finset.card_add_card_compl B).trans (Fintype.card_fin n)
  have e2 : q ^ B.card * q⁻¹ ^ n = q⁻¹ ^ Bᶜ.card := by
    have e3 : q⁻¹ ^ n = q⁻¹ ^ B.card * q⁻¹ ^ Bᶜ.card := by rw [← pow_add, e]
    rw [e3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow, one_mul]
  have h0 : 0 ≤ q⁻¹ ^ B.card + q⁻¹ ^ Bᶜ.card :=
    add_nonneg (pow_nonneg (inv_nonneg.2 hq0.le) _) (pow_nonneg (inv_nonneg.2 hq0.le) _)
  rw [e2]
  calc ∑ τ, sectorKernel q (plus n) τ * charF B τ
      = (∑ τ, piWeight q τ * charF B τ + ∑ τ, piWeight q τ * charF Bᶜ τ) / (2 * M) := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [h1 τ, ← charF_mul_parity B τ]
        ring
    _ = (q⁻¹ ^ B.card + q⁻¹ ^ Bᶜ.card) / (2 * M) := by rw [sum_pi_charF, sum_pi_charF, one_div]
    _ ≤ q⁻¹ ^ B.card + q⁻¹ ^ Bᶜ.card := div_le_self h0 hM1

/-- **Test with sets that behave independently**, for any circuit. -/
theorem relative_test {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) {l : List (Edge n)} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ApproxDesign.IsRelativeDesign (ApproxDesign.circuitLaw q l.get) 2 ε) {ι : Type} [Fintype ι]
    (A : ι → Finset (Fin n)) {a : ℕ} {t : ℝ} (hd : Pairwise fun i j => Disjoint (A i) (A j)) (ha : ∀ i, (A i).card = a)
    (ht : ∀ I : Finset ι, schedAct (q : ℝ) l (fun _ => 1) (I.biUnion A) = t ^ I.card) :
    (1 + t) ^ Fintype.card ι ≤ (1 + ε) * ((1 + (q : ℝ)⁻¹ ^ a) ^ Fintype.card ι +
      2 ^ Fintype.card ι * (q : ℝ) ^ (Fintype.card ι * a) * (q : ℝ)⁻¹ ^ n) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq']
  -- the sign kernel of the circuit in the row `+`
  have hS : ApproxDesign.IsRelativeDesign (ApproxDesign.scheduleLaw q (RandomSchedule.fixed l)) 2 ε := by
    rw [ApproxDesign.scheduleLaw_fixed_list]
    exact h
  have h1 : (RandomSchedule.fixed l).MomentLe q (1 + ε) :=
    ((StrongKDesign.moment_iff_weakRelLe (q := q) (by omega) (RandomSchedule.fixed l) ε).2
      ((StrongKDesign.isRelativeDesign_scheduleLaw_iff (q := q) (by omega) (RandomSchedule.fixed l) 2 ε).1 hS)).2
  obtain ⟨K, hK⟩ : ∃ K : Config n → ℝ, K = fun τ => schedKernel (q : ℝ) (toGateList l.get) (plus n) τ := ⟨_, rfl⟩
  have h2 : ∀ τ, K τ ≤ (1 + ε) * sectorKernel (q : ℝ) (plus n) τ := fun τ => by
    have h3 := mean_schedKernel_le_of_momentLe hn hq h1 (plus n) τ
    rw [RandomSchedule.mean_fixed] at h3
    rw [hK]
    exact h3
  have hKt : ∀ I : Finset ι, ∑ τ, K τ * charF (I.biUnion A) τ = t ^ I.card := fun I => by
    have h3 := mulVec_charF hq' l (I.biUnion A) (plus n)
    simp only [charF_plus] at h3
    rw [← ht I, ← h3, hK]
    rfl
  -- the test function
  have hg : ∀ τ, ∏ i, (1 + charF (A i) τ) = ∑ I : Finset ι, charF (I.biUnion A) τ := fun τ => by
    classical
    rw [Finset.prod_one_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun I _ => ?_
    have h3 : (I : Set ι).PairwiseDisjoint A := fun i _ j _ hij => hd hij
    exact (Finset.prod_biUnion h3).symm
  have hg0 : ∀ τ, 0 ≤ ∏ i, (1 + charF (A i) τ) := fun τ => Finset.prod_nonneg fun i _ => by
    rcases charF_cases (A i) τ with h3 | h3 <;> rw [h3] <;> norm_num
  have key : ∀ F : Config n → ℝ,
      ∑ τ, F τ * ∏ i, (1 + charF (A i) τ) = ∑ I : Finset ι, ∑ τ, F τ * charF (I.biUnion A) τ := fun F => by
    calc ∑ τ, F τ * ∏ i, (1 + charF (A i) τ) = ∑ τ, ∑ I : Finset ι, F τ * charF (I.biUnion A) τ :=
          Finset.sum_congr rfl fun τ _ => by rw [hg τ, Finset.mul_sum]
      _ = ∑ I : Finset ι, ∑ τ, F τ * charF (I.biUnion A) τ := Finset.sum_comm
  have hcard : ∀ I : Finset ι, (I.biUnion A).card = I.card * a := fun I => by
    have h3 : (I.biUnion A).card = ∑ i ∈ I, (A i).card := Finset.card_biUnion fun i _ j _ hij => hd hij
    rw [h3, Finset.sum_congr rfl fun i _ => ha i, Finset.sum_const, smul_eq_mul]
  -- the value of Haar
  have hH : ∀ I : Finset ι, ∑ τ, sectorKernel (q : ℝ) (plus n) τ * charF (I.biUnion A) τ ≤
      ((q : ℝ)⁻¹ ^ a) ^ I.card + (q : ℝ) ^ (Fintype.card ι * a) * (q : ℝ)⁻¹ ^ n := fun I => by
    refine (sum_sector_charF_le hq' (I.biUnion A)).trans ?_
    have e : (q : ℝ)⁻¹ ^ (I.card * a) = ((q : ℝ)⁻¹ ^ a) ^ I.card := by rw [mul_comm, pow_mul]
    rw [hcard I, e]
    have h3 : (q : ℝ) ^ (I.card * a) ≤ (q : ℝ) ^ (Fintype.card ι * a) :=
      pow_le_pow_right₀ hq'.le (Nat.mul_le_mul_right a (Finset.card_le_univ I))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h3 (pow_nonneg (inv_nonneg.2 hq0.le) n))
  have hc : ((univ : Finset (Finset ι)).card : ℝ) = 2 ^ Fintype.card ι := by
    rw [Finset.card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]
  calc (1 + t) ^ Fintype.card ι = ∑ I : Finset ι, t ^ I.card := (sum_pow_card t).symm
    _ = ∑ I : Finset ι, ∑ τ, K τ * charF (I.biUnion A) τ := Finset.sum_congr rfl fun I _ => (hKt I).symm
    _ = ∑ τ, K τ * ∏ i, (1 + charF (A i) τ) := (key K).symm
    _ ≤ ∑ τ, (1 + ε) * (sectorKernel (q : ℝ) (plus n) τ * ∏ i, (1 + charF (A i) τ)) :=
        Finset.sum_le_sum fun τ _ => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (h2 τ) (hg0 τ)
    _ = (1 + ε) * ∑ I : Finset ι, ∑ τ, sectorKernel (q : ℝ) (plus n) τ * charF (I.biUnion A) τ := by
        rw [← Finset.mul_sum, key (sectorKernel (q : ℝ) (plus n))]
    _ ≤ (1 + ε) * ∑ I : Finset ι,
          (((q : ℝ)⁻¹ ^ a) ^ I.card + (q : ℝ) ^ (Fintype.card ι * a) * (q : ℝ)⁻¹ ^ n) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => hH I) (by linarith only [hε])
    _ = (1 + ε) * ((1 + (q : ℝ)⁻¹ ^ a) ^ Fintype.card ι +
          2 ^ Fintype.card ι * (q : ℝ) ^ (Fintype.card ι * a) * (q : ℝ)⁻¹ ^ n) := by
        rw [Finset.sum_add_distrib, sum_pow_card, Finset.sum_const, nsmul_eq_mul, hc, mul_assoc]

end StrongDesign.TorusWeak

end

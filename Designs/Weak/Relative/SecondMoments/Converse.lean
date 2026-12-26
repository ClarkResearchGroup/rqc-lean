import Designs.TwoCopies.Criteria.ScheduleAverages
import Designs.TwoCopies.FlipRatio.OneGate
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.Weak.Relative.SecondMoments.CriterionStatement
import Designs.Weak.Relative.SecondMoments.SignChain.GateSplit
import Designs.Weak.Relative.SecondMoments.SignChain.Labels
import Results.Weak.Relative.SecondMoments

/-!
# A 2-design with bounded relative error needs blocks of large crossing rate

Proof of `RelativeConverse`: if `R` independent copies of a random block `B` satisfy the upper bound `MomentLe` with
error `1/4`, then `R ≥ 3/(8 crossingRate B)`. For every error `ε ≤ 1` the bound is `R ≥ (1 - ε)/(2 crossingRate B)`.

The hypothesis is applied to the projectors `Q_τ` (products of symmetric and antisymmetric site projectors). It gives
`E P_S(σ, τ) ≤ (1 + ε) Π(σ, τ)` for the sign kernel `P_S` of the circuit and the kernel `Π` of Haar. One row of this
inequality is enough. Let `A_1, …, A_k` be disjoint nonempty sets of sites that do not cover everything, `A_0` the rest,
and `W(τ) = ∏_{j ≤ k} (1 - χ_{A_j}(τ))`, which is `0` or `2^{k+1}`. If no gate of `S` crosses a set, then `P_S W = W`;
for every other schedule `P_S W ≥ 0`. In a row `σ` with `W(σ) = 2^{k+1}` this gives
`2^{k+1} P(no gate crosses a set) ≤ (1 + ε) ∑_τ Π(σ, τ) W(τ)`, and the sum is at most `2`, because the characters are
independent under the product measure. So the probability is at most `(1 + ε)/2^k ≤ ((1 + ε)/2)^k`, and for independent
copies it is a power.

## Main results

* `mean_schedKernel_le_of_momentLe`: `MomentLe` bounds the averaged sign kernel by the one of Haar;
* `mean_noCross_le`: the probability that no gate crosses any of `k` sets is at most `(b/2)^k` if the channel is at most
  `b` times that of Haar;
* `le_mul_crossingRate_of_momentLe`: the converse for every error `ε ≤ 1`;
* `relativeConverse : RelativeConverse`, the case `ε = 1/4`.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

open BlockEquilibration

variable {n q : ℕ}

/-! ## From the channel to the sign kernel -/

/-- Two copies with a trivial ancilla, indexed site by site. -/
private def unitEquiv : (Reg n q × Reg n q) × Unit ≃ W n q := (Equiv.prodPUnit _).trans dblEquiv

/-- The operator `Z` on two copies, with a trivial ancilla. -/
private def lift1 (Z : Op n q) : TwoCopyOp n q Unit := Z.submatrix unitEquiv unitEquiv

private theorem twoCopyConj_lift1 (C : Matrix (Reg n q) (Reg n q) ℂ) (Z : Op n q) :
    twoCopyConj C (lift1 Z) = lift1 (dbl C * Z * (dbl C)ᴴ) := by
  have h : (C ⊗ₖ C) ⊗ₖ (1 : Matrix Unit Unit ℂ) = (dbl C).submatrix unitEquiv unitEquiv := by
    ext a b
    simp [Matrix.kroneckerMap_apply, dbl, unitEquiv, dblEquiv]
  rw [twoCopyConj, h, lift1, lift1, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]

private theorem twoCopyConj_lift1_apply (C : Matrix (Reg n q) (Reg n q) ℂ) (Z : Op n q)
    (a b : (Reg n q × Reg n q) × Unit) :
    twoCopyConj C (lift1 Z) a b = (dbl C * Z * (dbl C)ᴴ : Op n q) (unitEquiv a) (unitEquiv b) := by
  rw [twoCopyConj_lift1]
  rfl

private theorem moment_lift1 (hq : 2 ≤ q) (X : RandomSchedule n) (τ : Config n) :
    X.moment (lift1 (Qop (q := q) τ)) =
      lift1 (∑ σ, ((X.mean fun S => schedKernel (q : ℝ) (toGateList S.get) σ τ : ℝ) : ℂ) • Qop σ) := by
  have hS : ∀ (S : List (Edge n)) (a b : (Reg n q × Reg n q) × Unit),
      ∫ g, twoCopyConj (circuit S.get g) (lift1 (Qop (q := q) τ)) a b ∂gateMeasure q S.length =
        ∑ σ, (schedKernel (q : ℝ) (toGateList S.get) σ τ : ℂ) * Qop (q := q) σ (unitEquiv a) (unitEquiv b) := by
    intro S a b
    simp only [twoCopyConj_lift1_apply]
    rw [← integral_circuit_toGateList S.get fun C : Matrix (Reg n q) (Reg n q) ℂ =>
        (dbl C * Qop τ * (dbl C)ᴴ : Op n q) (unitEquiv a) (unitEquiv b),
      circuit_moment_eq, schedMoment_Qop hq]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  ext a b
  simp only [RandomSchedule.moment, Matrix.of_apply, hS]
  simp only [RandomSchedule.mean, lift1, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ω _ => (mul_assoc _ _ _).symm

private theorem haarMoment_lift1 (hn : 1 ≤ n) (hq : 2 ≤ q) (τ : Config n) :
    haarMoment (lift1 (Qop (q := q) τ)) = lift1 (∑ σ, (sectorKernel (q : ℝ) σ τ : ℂ) • Qop σ) := by
  have hc : ∀ τ' : Config n, qCoeff τ' (Qop (q := q) τ) = if τ' = τ then 1 else 0 := by
    intro τ'
    unfold qCoeff
    rw [Qop_mul]
    split_ifs
    · exact div_self (Qop_trace_ne hq τ')
    · rw [Matrix.trace_zero, zero_div]
  ext a b
  simp only [haarMoment, Matrix.of_apply, twoCopyConj_lift1_apply]
  rw [← integral_globalUnitary fun C : Matrix (Reg n q) (Reg n q) ℂ =>
      (dbl C * Qop τ * (dbl C)ᴴ : Op n q) (unitEquiv a) (unitEquiv b),
    globalMoment_expansion hn hq]
  simp only [hc, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- `MomentLe` bounds the averaged sign kernel by the kernel of Haar. -/
theorem mean_schedKernel_le_of_momentLe (hn : 1 ≤ n) (hq : 2 ≤ q) {X : RandomSchedule n} {b : ℝ} (h : X.MomentLe q b)
    (σ τ : Config n) :
    X.mean (fun S => schedKernel (q : ℝ) (toGateList S.get) σ τ) ≤ b * sectorKernel (q : ℝ) σ τ := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  set d : Config n → ℝ := fun σ => b * sectorKernel (q : ℝ) σ τ -
    X.mean fun S => schedKernel (q : ℝ) (toGateList S.get) σ τ with hd
  have h1 := h Unit (lift1 (Qop (q := q) τ)) ((Qop_posSemidef τ).submatrix _)
  have h2 : (b : ℂ) • haarMoment (lift1 (Qop (q := q) τ)) - X.moment (lift1 (Qop (q := q) τ)) =
      lift1 (∑ σ, (d σ : ℂ) • Qop σ) := by
    rw [haarMoment_lift1 hn hq, moment_lift1 hq]
    ext a b'
    simp only [lift1, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.sum_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, hd]
    refine Finset.sum_congr rfl fun σ _ => ?_
    push_cast
    ring
  rw [h2] at h1
  have h3 : (∑ σ, (d σ : ℂ) • Qop (q := q) σ).PosSemidef := by
    have := h1.submatrix unitEquiv.symm
    simpa [lift1, Matrix.submatrix_submatrix] using this
  have h4 := (h3.mul_mul_conjTranspose_same (Qop (q := q) σ)).trace_nonneg
  have h5 : Qop (q := q) σ * (∑ σ', (d σ' : ℂ) • Qop σ') * (Qop (q := q) σ)ᴴ = (d σ : ℂ) • Qop σ := by
    rw [(Qop_isHermitian σ).eq, Finset.mul_sum, Finset.sum_eq_single σ]
    · rw [Matrix.mul_smul, Matrix.smul_mul, Qop_mul, ite_eq_left rfl, Qop_mul, ite_eq_left rfl]
    · intro σ' _ hne
      rw [Matrix.mul_smul, Qop_mul, ite_eq_right (Ne.symm hne), smul_zero]
    · exact fun h => absurd (Finset.mem_univ σ) h
  rw [h5, Matrix.trace_smul, Qop_trace, smul_eq_mul] at h4
  have h6 : (0 : ℝ) ≤ d σ * ((q : ℝ) ^ (2 * n) * piWeight (q : ℝ) σ) := by exact_mod_cast h4
  have h7 : 0 < (q : ℝ) ^ (2 * n) * piWeight (q : ℝ) σ := mul_pos (by positivity) (piWeight_pos hq' σ)
  have h8 : 0 ≤ d σ := nonneg_of_mul_nonneg_left h6 h7
  simp only [hd] at h8
  linarith

/-! ## Characters under the product measure -/

private theorem sum_pi_charF {r : ℝ} (T : Finset (Fin n)) :
    ∑ x, piWeight r x * charF T x = (1 / r) ^ T.card := by
  have h1 : ∀ x : Config n, piWeight r x * charF T x =
      ∏ i, (1 + spin (x i) / r) / 2 * (if i ∈ T then spin (x i) else 1) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun i b => (1 + spin b / r) / 2 * (if i ∈ T then spin b else 1))
  rw [Fintype.piFinset_univ] at h2
  have h3 : ∀ i, ∑ b, (1 + spin b / r) / 2 * (if i ∈ T then spin b else 1) = if i ∈ T then 1 / r else 1 := by
    intro i
    split_ifs <;> simp [spin] <;> ring
  simp_rw [h1]
  rw [← h2]
  simp_rw [h3]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- `W(x) = ∏ (1 - χ_A(x))` over the sets `A` of a family: `2^k` where all `k` characters are `-1`, and `0`
elsewhere. -/
private def testFn (𝒫 : Finset (Finset (Fin n))) (x : Config n) : ℝ := ∏ A ∈ 𝒫, (1 - charF A x)

private theorem testFn_nonneg (𝒫 : Finset (Finset (Fin n))) (x : Config n) : 0 ≤ testFn 𝒫 x := by
  refine Finset.prod_nonneg fun A _ => ?_
  rcases charF_cases A x with h | h <;> rw [h] <;> norm_num

/-- Characters of disjoint sets are independent under the product measure. -/
private theorem sum_pi_testFn {r : ℝ} {𝒫 : Finset (Finset (Fin n))}
    (hd : (𝒫 : Set (Finset (Fin n))).PairwiseDisjoint id) :
    ∑ x, piWeight r x * testFn 𝒫 x = ∏ A ∈ 𝒫, (1 - (1 / r) ^ A.card) := by
  have hT : ∀ 𝒯 ∈ 𝒫.powerset, ∑ x, piWeight r x * ∏ A ∈ 𝒯, (-1 * charF A x) = ∏ A ∈ 𝒯, (-1 * (1 / r) ^ A.card) := by
    intro 𝒯 h𝒯
    have hd' : (𝒯 : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hd.subset (Finset.coe_subset.2 (Finset.mem_powerset.1 h𝒯))
    have h1 : ∀ x : Config n, ∏ A ∈ 𝒯, charF A x = charF (𝒯.biUnion id) x := fun x =>
      (Finset.prod_biUnion hd').symm
    have h2 : ∏ A ∈ 𝒯, (1 / r) ^ A.card = (1 / r) ^ (𝒯.biUnion id).card := by
      have hc : (𝒯.biUnion id).card = ∑ A ∈ 𝒯, A.card :=
        Finset.card_biUnion fun A hA B hB hne => hd' hA hB hne
      rw [hc, Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_mul_distrib, h2, ← sum_pi_charF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib, h1]
    ring
  have e : ∀ c : ℝ, 1 - c = 1 + -1 * c := fun c => by ring
  unfold testFn
  simp_rw [e, Finset.prod_one_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl hT

/-- Some configuration has all characters of the family equal to `-1`. -/
private theorem exists_testFn_eq {r : ℝ} (hr : 1 < r) {𝒫 : Finset (Finset (Fin n))} (h0 : ∀ A ∈ 𝒫, A.Nonempty)
    (hd : (𝒫 : Set (Finset (Fin n))).PairwiseDisjoint id) : ∃ s : Config n, testFn 𝒫 s = 2 ^ 𝒫.card := by
  have hr0 : 0 < r := by linarith
  have h1 : ∑ x, piWeight r x * testFn 𝒫 x ≠ 0 := by
    rw [sum_pi_testFn hd]
    refine Finset.prod_ne_zero_iff.2 fun A hA => (sub_pos.2 ?_).ne'
    exact pow_lt_one₀ (by positivity) ((div_lt_one hr0).2 hr) (h0 A hA).card_pos.ne'
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h2 : ∀ A ∈ 𝒫, 1 - charF A s ≠ 0 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hs)
  refine ⟨s, ?_⟩
  unfold testFn
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun A hA => ?_
  rcases charF_cases A s with h | h
  · exact absurd (by rw [h, sub_self]) (h2 A hA)
  · rw [h]
    norm_num

/-- A row of the Haar kernel, applied to the test function of a nonempty family. -/
private theorem sum_sectorKernel_testFn_le (hn : 1 ≤ n) (hq : 2 ≤ q) {𝒫 : Finset (Finset (Fin n))}
    (hne : 𝒫.Nonempty) (hd : (𝒫 : Set (Finset (Fin n))).PairwiseDisjoint id) (s : Config n) :
    ∑ t, sectorKernel (q : ℝ) s t * testFn 𝒫 t ≤ 2 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hc0 : 0 ≤ 1 / (q : ℝ) := by positivity
  have hc1 : 1 / (q : ℝ) ≤ 1 := ((div_lt_one (by linarith)).2 hq').le
  have hD : 0 < 1 - (1 / (q : ℝ)) ^ n :=
    sub_pos.2 (pow_lt_one₀ hc0 ((div_lt_one (by linarith)).2 hq') (by omega))
  have hle : ∀ t : Config n, sectorKernel (q : ℝ) s t ≤ 2 / (1 - (1 / (q : ℝ)) ^ n) * piWeight (q : ℝ) t := by
    intro t
    have hp := piWeight_pos hq' t
    have hm : (1 - (1 / (q : ℝ)) ^ n) / 2 ≤ (1 + parity t / (q : ℝ) ^ n) / 2 := by
      have h0 : 0 < ((q : ℝ) ^ n)⁻¹ := by positivity
      rw [one_div, inv_pow, div_eq_mul_inv (parity t)]
      rcases parity_cases t with h | h <;> rw [h] <;> linarith
    unfold sectorKernel sectorWeight
    split_ifs
    · rw [sector_sum hq t]
      refine (div_le_div_of_nonneg_left hp.le (half_pos hD) hm).trans_eq ?_
      rw [div_div_eq_mul_div]
      ring
    · exact (mul_pos (div_pos two_pos hD) hp).le
  have hprod : ∏ A ∈ 𝒫, (1 - (1 / (q : ℝ)) ^ A.card) ≤ 1 - (1 / (q : ℝ)) ^ n := by
    obtain ⟨A, hA⟩ := hne
    have h0 : ∀ B : Finset (Fin n), 0 ≤ 1 - (1 / (q : ℝ)) ^ B.card := fun B => sub_nonneg.2 (pow_le_one₀ hc0 hc1)
    have h1 : ∀ B : Finset (Fin n), 1 - (1 / (q : ℝ)) ^ B.card ≤ 1 := fun B => sub_le_self 1 (pow_nonneg hc0 _)
    rw [← Finset.mul_prod_erase 𝒫 _ hA]
    refine (mul_le_of_le_one_right (h0 A) (Finset.prod_le_one₀ (fun B _ => h0 B) fun B _ => h1 B)).trans ?_
    exact sub_le_sub_left
      (pow_le_pow_of_le_one hc0 hc1 ((Finset.card_le_univ A).trans_eq (Fintype.card_fin n))) 1
  calc ∑ t, sectorKernel (q : ℝ) s t * testFn 𝒫 t
      ≤ ∑ t, 2 / (1 - (1 / (q : ℝ)) ^ n) * (piWeight (q : ℝ) t * testFn 𝒫 t) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hle t) (testFn_nonneg 𝒫 t)
    _ = 2 / (1 - (1 / (q : ℝ)) ^ n) * ∏ A ∈ 𝒫, (1 - (1 / (q : ℝ)) ^ A.card) := by
        rw [← Finset.mul_sum, sum_pi_testFn hd]
    _ ≤ 2 / (1 - (1 / (q : ℝ)) ^ n) * (1 - (1 / (q : ℝ)) ^ n) :=
        mul_le_mul_of_nonneg_left hprod (div_pos two_pos hD).le
    _ = 2 := div_mul_cancel₀ _ hD.ne'

/-! ## The test function along a schedule -/

/-- Gates whose pair flips do not change `f` fix `f`. -/
private theorem sched_mulVec_eq {r : ℝ} (hr : 1 < r) {f : Config n → ℝ} (S : List (Gate n))
    (h : ∀ e ∈ S, ∀ x, f (e.flip x) = f x) : (schedKernel r S).mulVec f = f := by
  induction S with
  | nil => simp [schedKernel]
  | cons e S ih =>
    have hk : schedKernel r (e :: S) = BlockEquilibration.gateKernel r e * schedKernel r S := by simp [schedKernel]
    rw [hk, ← Matrix.mulVec_mulVec, ih fun e' h' => h e' (List.mem_cons_of_mem _ h')]
    funext x
    rw [mulVec_gate_eq hr, h e List.mem_cons_self]
    ring

private theorem sched_mulVec_nonneg {r : ℝ} (hr : 1 < r) {f : Config n → ℝ} (hf : ∀ x, 0 ≤ f x) (S : List (Gate n)) :
    ∀ x, 0 ≤ (schedKernel r S).mulVec f x := by
  induction S with
  | nil => simpa [schedKernel] using hf
  | cons e S ih =>
    have hk : schedKernel r (e :: S) = BlockEquilibration.gateKernel r e * schedKernel r S := by simp [schedKernel]
    rw [hk, ← Matrix.mulVec_mulVec]
    exact mulVec_gate_nonneg hr e ih

open Classical in
/-- Indicator that no gate of `S` crosses a set of `𝒜`. -/
private def noCross (𝒜 : Finset (Finset (Fin n))) (S : List (Edge n)) : ℝ :=
  if ∃ A ∈ 𝒜, ∃ e ∈ S, IsConflict A e then 0 else 1

/-- The sets of `𝒜` and the sites outside them. -/
private def withRest (𝒜 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) := insert (𝒜.biUnion id)ᶜ 𝒜

private theorem noCross_le_mulVec {r : ℝ} (hr : 1 < r) (𝒜 : Finset (Finset (Fin n))) {s : Config n}
    (hs : testFn (withRest 𝒜) s = 2 ^ (withRest 𝒜).card) (S : List (Edge n)) :
    2 ^ (withRest 𝒜).card * noCross 𝒜 S ≤
      (schedKernel r (toGateList S.get)).mulVec (testFn (withRest 𝒜)) s := by
  unfold noCross
  split_ifs with h
  · rw [mul_zero]
    exact sched_mulVec_nonneg hr (testFn_nonneg _) _ s
  · have hfix : (schedKernel r (toGateList S.get)).mulVec (testFn (withRest 𝒜)) = testFn (withRest 𝒜) := by
      refine sched_mulVec_eq hr _ fun e he x => ?_
      simp only [toGateList, List.mem_reverse, List.mem_ofFn] at he
      obtain ⟨k, rfl⟩ := he
      have hA : ∀ A ∈ 𝒜, ((toGate (S.get k)).fst ∈ A ↔ (toGate (S.get k)).snd ∈ A) := by
        intro A hA
        by_contra hne
        refine h ⟨A, hA, S.get k, List.get_mem _ _, ?_⟩
        unfold IsConflict
        change ¬ ((S.get k).1.1 ∈ A ↔ (S.get k).1.2 ∈ A) at hne
        tauto
      have hU : (toGate (S.get k)).fst ∈ (𝒜.biUnion id)ᶜ ↔ (toGate (S.get k)).snd ∈ (𝒜.biUnion id)ᶜ := by
        simp only [Finset.mem_compl, Finset.mem_biUnion, id]
        exact not_congr ⟨fun ⟨A, h1, h2⟩ => ⟨A, h1, (hA A h1).1 h2⟩, fun ⟨A, h1, h2⟩ => ⟨A, h1, (hA A h1).2 h2⟩⟩
      unfold testFn
      refine Finset.prod_congr rfl fun A hA' => ?_
      have hiff : (toGate (S.get k)).fst ∈ A ↔ (toGate (S.get k)).snd ∈ A := by
        rcases Finset.mem_insert.1 hA' with h' | h'
        · rw [h']
          exact hU
        · exact hA A h'
      rw [SLab.charF_flip_inv (toGate (S.get k)) A x hiff]
    rw [mul_one, hfix]
    exact hs.ge

/-- If the two-copy channel is at most `b` times the Haar one, the probability that no gate crosses any of `k` disjoint
nonempty sets that do not cover everything is at most `b/2^k`. -/
private theorem two_pow_mul_noCross_le (hn : 1 ≤ n) (hq : 2 ≤ q) {X : RandomSchedule n} {b : ℝ} (hb : 0 ≤ b)
    (h : X.MomentLe q b) {𝒜 : Finset (Finset (Fin n))} (h0 : ∀ A ∈ 𝒜, A.Nonempty)
    (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id) (hU : 𝒜.biUnion id ≠ Finset.univ) :
    2 ^ 𝒜.card * X.mean (noCross 𝒜) ≤ b := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨x, hx⟩ := not_forall.1 fun h => hU (Finset.eq_univ_iff_forall.2 h)
  have hx' : x ∈ (𝒜.biUnion id)ᶜ := Finset.mem_compl.2 hx
  have hcard : (withRest 𝒜).card = 𝒜.card + 1 :=
    Finset.card_insert_of_notMem fun hm => hx (Finset.mem_biUnion.2 ⟨_, hm, hx'⟩)
  have hd' : (withRest 𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id := by
    unfold withRest
    rw [Finset.coe_insert]
    exact hd.insert fun A hA _ => Finset.disjoint_left.2 fun i hi hiA =>
      Finset.mem_compl.1 hi (Finset.mem_biUnion.2 ⟨A, Finset.mem_coe.1 hA, hiA⟩)
  have h0' : ∀ A ∈ withRest 𝒜, A.Nonempty := by
    intro A hA
    rcases Finset.mem_insert.1 hA with h' | h'
    · rw [h']
      exact ⟨x, hx'⟩
    · exact h0 A h'
  obtain ⟨s, hs⟩ := exists_testFn_eq hq' h0' hd'
  have h1 : 2 ^ (withRest 𝒜).card * X.mean (noCross 𝒜) ≤
      ∑ t, X.mean (fun S => schedKernel (q : ℝ) (toGateList S.get) s t) * testFn (withRest 𝒜) t := by
    rw [← X.mean_const_mul]
    refine (X.mean_mono fun S => noCross_le_mulVec hq' 𝒜 hs S).trans_eq ?_
    simp only [Matrix.mulVec, dotProduct]
    rw [X.mean_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [mul_comm _ (testFn (withRest 𝒜) t), RandomSchedule.mean_const_mul]
  have h2 : ∑ t, X.mean (fun S => schedKernel (q : ℝ) (toGateList S.get) s t) * testFn (withRest 𝒜) t ≤ b * 2 := by
    calc _ ≤ ∑ t, b * (sectorKernel (q : ℝ) s t * testFn (withRest 𝒜) t) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mean_schedKernel_le_of_momentLe hn hq h s t) (testFn_nonneg _ t)
      _ = b * ∑ t, sectorKernel (q : ℝ) s t * testFn (withRest 𝒜) t := (Finset.mul_sum _ _ _).symm
      _ ≤ b * 2 := mul_le_mul_of_nonneg_left
          (sum_sectorKernel_testFn_le hn hq ⟨_, Finset.mem_insert_self _ _⟩ hd' s) hb
  rw [hcard, pow_succ] at h1
  linarith

open Classical in
/-- If the two-copy channel is at most `b ≥ 1` times the Haar one, then for `k` disjoint nonempty sets of sites that do
not cover everything, the probability that no gate crosses any of them is at most `(b/2)^k`. -/
theorem mean_noCross_le (hn : 1 ≤ n) (hq : 2 ≤ q) {X : RandomSchedule n} {b : ℝ} (hb : 1 ≤ b) (h : X.MomentLe q b)
    {𝒜 : Finset (Finset (Fin n))} (h0 : ∀ A ∈ 𝒜, A.Nonempty)
    (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id) (hU : 𝒜.biUnion id ≠ Finset.univ) :
    X.mean (fun S => if ∃ A ∈ 𝒜, ∃ e ∈ S, IsConflict A e then 0 else 1) ≤ (b / 2) ^ 𝒜.card := by
  change X.mean (noCross 𝒜) ≤ _
  rcases Nat.eq_zero_or_pos 𝒜.card with hk | hk
  · rw [hk, pow_zero]
    refine (X.mean_mono fun S => ?_).trans_eq (X.mean_const 1)
    unfold noCross
    split_ifs <;> norm_num
  · rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
    exact (two_pow_mul_noCross_le hn hq (by linarith) h h0 hd hU).trans (le_self_pow₀ hb hk.ne')

/-! ## Independent copies -/

private theorem noCross_append (𝒜 : Finset (Finset (Fin n))) (S T : List (Edge n)) :
    noCross 𝒜 (S ++ T) = noCross 𝒜 S * noCross 𝒜 T := by
  unfold noCross
  have h : (∃ A ∈ 𝒜, ∃ e ∈ S ++ T, IsConflict A e) ↔
      (∃ A ∈ 𝒜, ∃ e ∈ S, IsConflict A e) ∨ ∃ A ∈ 𝒜, ∃ e ∈ T, IsConflict A e := by
    simp only [List.mem_append, or_and_right, exists_or, and_or_left]
  by_cases h1 : ∃ A ∈ 𝒜, ∃ e ∈ S, IsConflict A e
  · rw [ite_eq_left (h.2 (Or.inl h1)), ite_eq_left h1, zero_mul]
  · by_cases h2 : ∃ A ∈ 𝒜, ∃ e ∈ T, IsConflict A e
    · rw [ite_eq_left (h.2 (Or.inr h2)), ite_eq_left h2, mul_zero]
    · rw [ite_eq_right fun h3 => (h.1 h3).elim h1 h2, ite_eq_right h1, ite_eq_right h2, one_mul]

private theorem mean_noCross_replicate (𝒜 : Finset (Finset (Fin n))) (B : RandomSchedule n) (R : ℕ) :
    (RandomSchedule.concat (List.replicate R B)).mean (noCross 𝒜) = B.mean (noCross 𝒜) ^ R := by
  induction R with
  | zero =>
    rw [List.replicate_zero, RandomSchedule.mean_concat_nil, pow_zero]
    simp [noCross]
  | succ R ih =>
    rw [List.replicate_succ, RandomSchedule.mean_concat_cons]
    simp_rw [noCross_append, RandomSchedule.mean_const_mul, ih]
    simp_rw [mul_comm (noCross 𝒜 _), RandomSchedule.mean_const_mul]
    rw [pow_succ]

/-- If `R` independent copies of `B` satisfy the upper bound with error `ε ≤ 1`, then
`R ≥ (1 - ε)/(2 crossingRate B)`. -/
theorem le_mul_crossingRate_of_momentLe [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (B : RandomSchedule n) (R : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (h : (RandomSchedule.concat (List.replicate R B)).MomentLe q (1 + ε)) :
    (1 - ε) / 2 ≤ R * B.crossingRate := by
  have hbound := fun (𝒜 : Finset (Finset (Fin n))) h0 hd hU =>
    mean_noCross_le (𝒜 := 𝒜) (by omega) hq (by linarith : (1 : ℝ) ≤ 1 + ε) h h0 hd hU
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · let i : Fin n := ⟨0, by omega⟩
    have hU : ({{i}} : Finset (Finset (Fin n))).biUnion id ≠ Finset.univ := by
      intro hu
      simp only [Finset.singleton_biUnion, id] at hu
      have := congrArg Finset.card hu
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega
    have h1 := hbound {{i}} (by simp) (by simp) hU
    rw [List.replicate_zero, RandomSchedule.mean_concat_nil, Finset.card_singleton, pow_one] at h1
    have h2 : (1 : ℝ) ≤ (1 + ε) / 2 := by simpa using h1
    rw [Nat.cast_zero, zero_mul]
    linarith
  · have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 - ε) / (2 * (R : ℝ)) := ⟨_, rfl⟩
    have hκ0 : 0 ≤ κ := by
      rw [hκ]
      exact div_nonneg (by linarith) (by positivity)
    have hκ1 : κ ≤ 1 := by
      rw [hκ, div_le_one (by positivity)]
      linarith
    have hRκ : (R : ℝ) * κ = (1 - ε) / 2 := by
      rw [hκ, ← mul_div_assoc, mul_comm (R : ℝ) (1 - ε), mul_div_mul_right _ _ hR0.ne']
    have hbern : (1 + ε) / 2 ≤ (1 - κ) ^ R := by
      have := one_add_mul_le_pow (a := -κ) (by linarith) R
      rw [mul_neg, hRκ, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
      linarith
    have hcross : B.CrossesJointly κ := by
      intro 𝒜 h0 hd hU
      have h1 : (RandomSchedule.concat (List.replicate R B)).mean (noCross 𝒜) ≤ ((1 + ε) / 2) ^ 𝒜.card :=
        hbound 𝒜 h0 hd hU
      rw [mean_noCross_replicate] at h1
      change B.mean (noCross 𝒜) ≤ _
      refine le_of_pow_le_pow_left₀ hR.ne' (pow_nonneg (by linarith) _) (h1.trans ?_)
      rw [← pow_mul, mul_comm 𝒜.card R, pow_mul]
      exact pow_le_pow_left₀ (by linarith) hbern _
    have hle : κ ≤ B.crossingRate := le_csSup ⟨1, fun κ hκ => hκ.2.1⟩ ⟨hκ0, hκ1, hcross⟩
    rw [← hRκ]
    exact mul_le_mul_of_nonneg_left hle hR0.le

/-- **Converse of the relative-error criterion.** If `R` independent copies of `B` satisfy the upper bound with error
`1/4`, then `R ≥ 3/(8 crossingRate B)`. -/
theorem relativeConverse : RelativeConverse := by
  intro n q _ hq hn B R h
  have h1 := le_mul_crossingRate_of_momentLe hq hn B R (ε := 1 / 4) (by norm_num) (by norm_num)
    (by rwa [show (1 + 1 / 4 : ℝ) = 5 / 4 by norm_num])
  linarith

end StrongDesign

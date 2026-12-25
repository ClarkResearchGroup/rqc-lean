import Designs.TwoCopies.Criteria.ScheduleAverages
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.Weak.Relative.SecondMoments.CriterionStatement
import Results.Weak.Relative.SecondMoments

/-!
# A 2-design with bounded relative error needs blocks of large crossing rate

Proof of `RelativeConverse`: if `R` independent copies of a random block `B` satisfy the upper bound `MomentLe` with
error `1/4`, then `R ≥ 1/(8 crossingRate B)`.

The hypothesis is applied to the projectors `Q_τ` (products of symmetric and antisymmetric site projectors). It gives
`E P_S(σ, τ) ≤ (5/4) π(τ | sector of σ)` for the sign kernel `P_S` of the circuit. Let `𝒜` consist of `k` disjoint
nonempty sets of sites that do not cover everything. Draw `σ` from the product measure `π` and `τ` from `P_S(σ, ·)`. The
probability that `σ` and `τ` have the same parity on every set of `𝒜` is `2^{-k} ∑_T E χ_T(σ) χ_T(τ)`, with `T` over the
unions of sets of `𝒜`. All terms are nonnegative, and they are all `1` when no gate crosses a set of `𝒜`. For the Haar
kernel the sum is at most `7/5` if `k = 1` and `(5/4)^{k+1}` in general. This bounds the probability that no
gate crosses a set of `𝒜` by `(7/8)^k`, and for independent copies this probability is a power.

## Main results

* `mean_schedKernel_le_of_momentLe`: `MomentLe` bounds the averaged sign kernel by the one of Haar;
* `mean_noCross_le`: the probability that no gate crosses any of `k` sets is at most `(7/8)^k`;
* `relativeConverse : RelativeConverse`.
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

private theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by cases b <;> norm_num [spin]

private theorem charF_mul_self (T : Finset (Fin n)) (x : Config n) : charF T x * charF T x = 1 := by
  unfold charF
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => spin_mul_self _

private theorem sum_pi_prod (r : ℝ) (f : Fin n → Bool → ℝ) :
    ∑ x : Config n, piWeight r x * ∏ i, f i (x i) = ∏ i, ∑ b, (1 + spin b / r) / 2 * f i b := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun x _ => Finset.prod_mul_distrib.symm

private theorem charF_eq_prod (T : Finset (Fin n)) (x : Config n) :
    charF T x = ∏ i, if i ∈ T then spin (x i) else 1 := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, charF]

private theorem sum_pi_charF {r : ℝ} (T : Finset (Fin n)) :
    ∑ x, piWeight r x * charF T x = (1 / r) ^ T.card := by
  simp_rw [charF_eq_prod]
  rw [sum_pi_prod r fun i b => if i ∈ T then spin b else 1]
  have h : ∀ i, ∑ b, (1 + spin b / r) / 2 * (if i ∈ T then spin b else 1) = if i ∈ T then 1 / r else 1 := by
    intro i
    split_ifs <;> simp [spin] <;> ring
  simp_rw [h]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private theorem sum_pi_charF_mul_nonneg {r : ℝ} (hr : 1 < r) (T T' : Finset (Fin n)) :
    0 ≤ ∑ x, piWeight r x * (charF T x * charF T' x) := by
  simp_rw [charF_eq_prod, ← Finset.prod_mul_distrib]
  rw [sum_pi_prod r fun i b => (if i ∈ T then spin b else 1) * if i ∈ T' then spin b else 1]
  have h0 : 0 < 1 / r := by positivity
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs <;> simp [spin] <;> ring_nf <;> norm_num <;> linarith [h0, one_div r]

/-! ## Characters along a schedule -/

private theorem sched_append (r : ℝ) (S : List (Gate n)) (e : Gate n) :
    schedKernel r (S ++ [e]) = schedKernel r S * BlockEquilibration.gateKernel r e := by
  simp [schedKernel]

private theorem corr_nonneg {r : ℝ} (hr : 1 < r) (S : List (Gate n)) (T' T : Finset (Fin n)) :
    0 ≤ ∑ x, piWeight r x * (charF T' x * (schedKernel r S).mulVec (charF T) x) := by
  induction S using List.reverseRecOn generalizing T with
  | nil => simpa [schedKernel] using sum_pi_charF_mul_nonneg hr T' T
  | append_singleton S e ih =>
    have he : (BlockEquilibration.gateKernel r e).mulVec (charF T) =
        ((if Crosses T (e.fst, e.snd) then eta r else 1) / 2) •
          (charF (pullback T e.fst e.snd) + charF (pullback T e.snd e.fst)) := by
      funext x
      rw [gate_char hr]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hc : 0 ≤ (if Crosses T (e.fst, e.snd) then eta r else 1) / 2 := by
      have : 0 ≤ eta r := div_nonneg (by linarith) (by positivity)
      split_ifs <;> linarith
    rw [sched_append, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, Matrix.mulVec_add]
    have := mul_nonneg hc (add_nonneg (ih (pullback T e.fst e.snd)) (ih (pullback T e.snd e.fst)))
    refine this.trans_eq ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring

private theorem pullback_eq {T : Finset (Fin n)} {u v : Fin n} (h : u ∈ T ↔ v ∈ T) : pullback T u v = T := by
  ext i
  rw [pullback, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  by_cases hi : i = u
  · subst hi
    rw [relabel, Function.update_self, h]
  · rw [relabel, Function.update_of_ne hi, id]

private theorem sched_char_eq {r : ℝ} (hr : 1 < r) {T : Finset (Fin n)} (S : List (Gate n))
    (h : ∀ e ∈ S, ¬ Crosses T (e.fst, e.snd)) : (schedKernel r S).mulVec (charF T) = charF T := by
  induction S with
  | nil => simp [schedKernel]
  | cons e S ih =>
    have hk : schedKernel r (e :: S) = BlockEquilibration.gateKernel r e * schedKernel r S := by simp [schedKernel]
    have he := h e List.mem_cons_self
    have hiff : e.fst ∈ T ↔ e.snd ∈ T := not_not.1 he
    rw [hk, ← Matrix.mulVec_mulVec, ih fun e' h' => h e' (List.mem_cons_of_mem _ h')]
    funext x
    rw [gate_char hr, ite_eq_right he, pullback_eq hiff, pullback_eq hiff.symm]
    ring

/-! ## The correlation of the Haar kernel -/

private theorem parity_eq (T : Finset (Fin n)) (x : Config n) : charF T x * parity x = charF Tᶜ x := by
  have h : parity x = charF T x * charF Tᶜ x := (Finset.prod_mul_prod_compl T fun i => spin (x i)).symm
  rw [h, ← mul_assoc, charF_mul_self, one_mul]

private theorem sectorKernel_formula (hn : 1 ≤ n) (hq : 2 ≤ q) (σ τ : Config n) :
    sectorKernel (q : ℝ) σ τ * (1 - ((1 / (q : ℝ)) ^ n) ^ 2) =
      piWeight (q : ℝ) τ * (1 + parity σ * parity τ - (1 / (q : ℝ)) ^ n * (parity σ + parity τ)) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hD1 : (1 / (q : ℝ)) ^ n < 1 := pow_lt_one₀ (by positivity) ((div_lt_one (by linarith)).2 hq') (by omega)
  have hD0 : 0 < (1 / (q : ℝ)) ^ n := by positivity
  have hs : ∑ y : Config n with parity y = parity τ, piWeight (q : ℝ) y = (1 + parity τ * (1 / (q : ℝ)) ^ n) / 2 := by
    rw [sector_sum hq τ, one_div, inv_pow]
    rfl
  unfold sectorKernel sectorWeight
  rw [hs]
  generalize (1 / (q : ℝ)) ^ n = D at *
  have h1 : (1 + 1 * D) / 2 ≠ 0 := by linarith
  have h2 : (1 + -1 * D) / 2 ≠ 0 := by linarith
  rcases parity_cases σ with h | h <;> rcases parity_cases τ with h' | h' <;> rw [h, h']
  · rw [ite_eq_left rfl, div_mul_eq_mul_div, div_eq_iff h1]
    ring
  · rw [ite_eq_right (by norm_num)]
    ring
  · rw [ite_eq_right (by norm_num)]
    ring
  · rw [ite_eq_left rfl, div_mul_eq_mul_div, div_eq_iff h2]
    ring

/-- `∑_{σ,τ} π(σ) Π(σ,τ) χ_T(σ) χ_T(τ)` for the Haar kernel `Π`. -/
private def haarCorr (q : ℕ) (T : Finset (Fin n)) : ℝ :=
  ∑ σ, ∑ τ, piWeight (q : ℝ) σ * sectorKernel (q : ℝ) σ τ * (charF T σ * charF T τ)

private theorem haarCorr_eq (hn : 1 ≤ n) (hq : 2 ≤ q) (T : Finset (Fin n)) :
    haarCorr q T * (1 - (1 / (q : ℝ) ^ 2) ^ T.card * (1 / (q : ℝ) ^ 2) ^ Tᶜ.card) =
      (1 / (q : ℝ) ^ 2) ^ T.card + (1 / (q : ℝ) ^ 2) ^ Tᶜ.card -
        2 * ((1 / (q : ℝ) ^ 2) ^ T.card * (1 / (q : ℝ) ^ 2) ^ Tᶜ.card) := by
  have hc : T.card + Tᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  have ha := sum_pi_charF (r := (q : ℝ)) T
  have hb := sum_pi_charF (r := (q : ℝ)) Tᶜ
  have hsq : ∀ m : ℕ, (1 / (q : ℝ) ^ 2) ^ m = ((1 / (q : ℝ)) ^ m) ^ 2 := by
    intro m
    rw [← pow_mul, mul_comm m 2, pow_mul, one_div_pow (q : ℝ) 2]
  have hD : (1 / (q : ℝ)) ^ n = (1 / (q : ℝ)) ^ T.card * (1 / (q : ℝ)) ^ Tᶜ.card := by rw [← pow_add, hc]
  have key : haarCorr q T * (1 - ((1 / (q : ℝ)) ^ n) ^ 2) =
      (∑ x, piWeight (q : ℝ) x * charF T x) * (∑ x, piWeight (q : ℝ) x * charF T x) +
      (∑ x, piWeight (q : ℝ) x * charF Tᶜ x) * (∑ x, piWeight (q : ℝ) x * charF Tᶜ x) -
      (1 / (q : ℝ)) ^ n * ((∑ x, piWeight (q : ℝ) x * charF Tᶜ x) * (∑ x, piWeight (q : ℝ) x * charF T x) +
        (∑ x, piWeight (q : ℝ) x * charF T x) * (∑ x, piWeight (q : ℝ) x * charF Tᶜ x)) := by
    simp only [haarCorr, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [← parity_eq T σ, ← parity_eq T τ]
    linear_combination piWeight (q : ℝ) σ * (charF T σ * charF T τ) * sectorKernel_formula hn hq σ τ
  rw [ha, hb, hD] at key
  rw [hsq, hsq]
  linear_combination key

private theorem card_bounds (hq : 2 ≤ q) : 0 < 1 / (q : ℝ) ^ 2 ∧ 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private theorem haarCorr_den (hn : 1 ≤ n) (hq : 2 ≤ q) (T : Finset (Fin n)) :
    (1 / (q : ℝ) ^ 2) ^ T.card * (1 / (q : ℝ) ^ 2) ^ Tᶜ.card < 1 := by
  have hc : T.card + Tᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  obtain ⟨h0, h1⟩ := card_bounds hq
  rw [← pow_add, hc]
  exact pow_lt_one₀ h0.le (by linarith) (by omega)

private theorem haarCorr_le (hn : 1 ≤ n) (hq : 2 ≤ q) (T : Finset (Fin n)) :
    haarCorr q T ≤ (1 / (q : ℝ) ^ 2) ^ T.card + (1 / (q : ℝ) ^ 2) ^ Tᶜ.card := by
  obtain ⟨h0, h1⟩ := card_bounds hq
  have he := haarCorr_eq hn hq T
  have hd := haarCorr_den hn hq T
  have hx0 : 0 ≤ (1 / (q : ℝ) ^ 2) ^ T.card := pow_nonneg h0.le _
  have hy0 : 0 ≤ (1 / (q : ℝ) ^ 2) ^ Tᶜ.card := pow_nonneg h0.le _
  have hx1 : (1 / (q : ℝ) ^ 2) ^ T.card ≤ 1 := pow_le_one₀ h0.le (by linarith)
  have hy1 : (1 / (q : ℝ) ^ 2) ^ Tᶜ.card ≤ 1 := pow_le_one₀ h0.le (by linarith)
  generalize (1 / (q : ℝ) ^ 2) ^ T.card = x at *
  generalize (1 / (q : ℝ) ^ 2) ^ Tᶜ.card = y at *
  refine le_of_mul_le_mul_right ?_ (sub_pos.2 hd)
  rw [he]
  nlinarith [mul_nonneg (mul_nonneg hx0 hy0) (by linarith : 0 ≤ 2 - x - y)]

private theorem haarCorr_le_two_fifths (hq : 2 ≤ q) {T : Finset (Fin n)} (hT : T.Nonempty)
    (hT' : T ≠ Finset.univ) : haarCorr q T ≤ 2 / 5 := by
  obtain ⟨h0, h1⟩ := card_bounds hq
  have hT0 : 0 < T.card := hT.card_pos
  have hTc : 0 < Tᶜ.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h => hT' (by simpa using h))
  have hn : 1 ≤ n := hT0.trans_le ((Finset.card_le_univ T).trans_eq (Fintype.card_fin n))
  have he := haarCorr_eq hn hq T
  have hd := haarCorr_den hn hq T
  have hx1 : (1 / (q : ℝ) ^ 2) ^ T.card ≤ 1 / 4 :=
    (pow_le_of_le_one h0.le (by linarith) hT0.ne').trans h1
  have hy1 : (1 / (q : ℝ) ^ 2) ^ Tᶜ.card ≤ 1 / 4 :=
    (pow_le_of_le_one h0.le (by linarith) hTc.ne').trans h1
  generalize (1 / (q : ℝ) ^ 2) ^ T.card = x at *
  generalize (1 / (q : ℝ) ^ 2) ^ Tᶜ.card = y at *
  refine le_of_mul_le_mul_right ?_ (sub_pos.2 hd)
  rw [he]
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hy1)]

private theorem haarCorr_empty (hn : 1 ≤ n) (hq : 2 ≤ q) : haarCorr (n := n) q ∅ = 1 := by
  have he := haarCorr_eq hn hq ∅
  have hd := haarCorr_den hn hq ∅
  refine mul_right_cancel₀ (sub_pos.2 hd).ne' (he.trans ?_)
  rw [Finset.card_empty, pow_zero]
  ring

/-! ## The bound for a family of disjoint sets -/

private theorem charF_biUnion {𝒜 𝒯 : Finset (Finset (Fin n))} (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id)
    (h𝒯 : 𝒯 ⊆ 𝒜) (x : Config n) : charF (𝒯.biUnion id) x = ∏ A ∈ 𝒯, charF A x :=
  Finset.prod_biUnion (hd.subset (Finset.coe_subset.2 h𝒯))

private theorem weight_eq {𝒜 : Finset (Finset (Fin n))} (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id)
    (σ τ : Config n) :
    ∏ A ∈ 𝒜, (1 + charF A σ * charF A τ) =
      ∑ 𝒯 ∈ 𝒜.powerset, charF (𝒯.biUnion id) σ * charF (𝒯.biUnion id) τ := by
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun 𝒯 h => ?_
  rw [charF_biUnion hd (Finset.mem_powerset.1 h), charF_biUnion hd (Finset.mem_powerset.1 h),
    Finset.prod_mul_distrib]

private theorem weight_nonneg (𝒜 : Finset (Finset (Fin n))) (σ τ : Config n) :
    0 ≤ ∏ A ∈ 𝒜, (1 + charF A σ * charF A τ) := by
  refine Finset.prod_nonneg fun A _ => ?_
  rcases mul_self_eq_one_iff.1 (charF_mul_self A σ) with h | h <;>
    rcases mul_self_eq_one_iff.1 (charF_mul_self A τ) with h' | h' <;> rw [h, h'] <;> norm_num

open Classical in
/-- Indicator that no gate of `S` crosses a set of `𝒜`. -/
private def noCross (𝒜 : Finset (Finset (Fin n))) (S : List (Edge n)) : ℝ :=
  if ∃ A ∈ 𝒜, ∃ e ∈ S, IsConflict A e then 0 else 1

private theorem noCross_le_corr {r : ℝ} (hr : 1 < r) {𝒜 𝒯 : Finset (Finset (Fin n))} (h𝒯 : 𝒯 ⊆ 𝒜)
    (S : List (Edge n)) :
    noCross 𝒜 S ≤ ∑ x, piWeight r x * (charF (𝒯.biUnion id) x *
      (schedKernel r (toGateList S.get)).mulVec (charF (𝒯.biUnion id)) x) := by
  unfold noCross
  split_ifs with h
  · exact corr_nonneg hr _ _ _
  · have hS : ∀ e ∈ toGateList S.get, ¬ Crosses (𝒯.biUnion id) (e.fst, e.snd) := by
      intro e he
      simp only [toGateList, List.mem_reverse, List.mem_ofFn] at he
      obtain ⟨k, rfl⟩ := he
      unfold Crosses
      rw [not_not]
      have hA : ∀ A ∈ 𝒯, ((toGate (S.get k)).fst ∈ A ↔ (toGate (S.get k)).snd ∈ A) := by
        intro A hA
        by_contra hne
        refine h ⟨A, h𝒯 hA, S.get k, List.get_mem _ _, ?_⟩
        unfold IsConflict
        change ¬ ((S.get k).1.1 ∈ A ↔ (S.get k).1.2 ∈ A) at hne
        tauto
      simp only [Finset.mem_biUnion, id]
      exact ⟨fun ⟨A, h1, h2⟩ => ⟨A, h1, (hA A h1).1 h2⟩, fun ⟨A, h1, h2⟩ => ⟨A, h1, (hA A h1).2 h2⟩⟩
    rw [sched_char_eq hr _ hS]
    simp_rw [charF_mul_self]
    have := sum_pi_charF (r := r) (∅ : Finset (Fin n))
    simp only [charF, Finset.prod_empty, Finset.card_empty, pow_zero] at this
    exact this.ge

/-- The probability that no gate crosses a set of `𝒜`, in terms of the correlations of the Haar kernel. -/
private theorem two_pow_mul_noCross_le (hn : 1 ≤ n) (hq : 2 ≤ q) {X : RandomSchedule n} {b : ℝ}
    (h : X.MomentLe q b) {𝒜 : Finset (Finset (Fin n))}
    (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id) :
    2 ^ 𝒜.card * X.mean (noCross 𝒜) ≤ b * ∑ 𝒯 ∈ 𝒜.powerset, haarCorr q (𝒯.biUnion id) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have h1 : 2 ^ 𝒜.card * X.mean (noCross 𝒜) ≤ X.mean fun S => ∑ 𝒯 ∈ 𝒜.powerset,
      ∑ x, piWeight (q : ℝ) x * (charF (𝒯.biUnion id) x *
        (schedKernel (q : ℝ) (toGateList S.get)).mulVec (charF (𝒯.biUnion id)) x) := by
    rw [← X.mean_const_mul]
    refine X.mean_mono fun S => ?_
    have := Finset.card_nsmul_le_sum 𝒜.powerset (fun 𝒯 => ∑ x, piWeight (q : ℝ) x * (charF (𝒯.biUnion id) x *
      (schedKernel (q : ℝ) (toGateList S.get)).mulVec (charF (𝒯.biUnion id)) x)) (noCross 𝒜 S)
      fun 𝒯 h𝒯 => noCross_le_corr hq' (Finset.mem_powerset.1 h𝒯) S
    rw [Finset.card_powerset, nsmul_eq_mul] at this
    exact_mod_cast this
  have hw : ∀ K : Config n → Config n → ℝ,
      ∑ 𝒯 ∈ 𝒜.powerset, ∑ σ, ∑ τ, piWeight (q : ℝ) σ * K σ τ *
        (charF (𝒯.biUnion id) σ * charF (𝒯.biUnion id) τ) =
      ∑ σ, ∑ τ, piWeight (q : ℝ) σ * K σ τ * ∏ A ∈ 𝒜, (1 + charF A σ * charF A τ) := by
    intro K
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [weight_eq hd, Finset.mul_sum]
  have h2 : (X.mean fun S => ∑ 𝒯 ∈ 𝒜.powerset, ∑ x, piWeight (q : ℝ) x * (charF (𝒯.biUnion id) x *
        (schedKernel (q : ℝ) (toGateList S.get)).mulVec (charF (𝒯.biUnion id)) x)) =
      ∑ σ, ∑ τ, piWeight (q : ℝ) σ * X.mean (fun S => schedKernel (q : ℝ) (toGateList S.get) σ τ) *
        ∏ A ∈ 𝒜, (1 + charF A σ * charF A τ) := by
    have e1 : ∀ S : List (Edge n), ∑ 𝒯 ∈ 𝒜.powerset, ∑ x, piWeight (q : ℝ) x * (charF (𝒯.biUnion id) x *
        (schedKernel (q : ℝ) (toGateList S.get)).mulVec (charF (𝒯.biUnion id)) x) =
        ∑ σ, ∑ τ, (piWeight (q : ℝ) σ * ∏ A ∈ 𝒜, (1 + charF A σ * charF A τ)) *
          schedKernel (q : ℝ) (toGateList S.get) σ τ := by
      intro S
      refine Eq.trans ?_ ((hw (schedKernel (q : ℝ) (toGateList S.get))).trans ?_)
      · refine Finset.sum_congr rfl fun 𝒯 _ => Finset.sum_congr rfl fun σ _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => by ring
      · exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
    simp_rw [e1, X.mean_sum, X.mean_const_mul]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
  refine h1.trans ?_
  rw [h2]
  unfold haarCorr
  rw [hw, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  have := mul_le_mul_of_nonneg_left (mean_schedKernel_le_of_momentLe hn hq h σ τ)
    (mul_nonneg (piWeight_pos hq' σ).le (weight_nonneg 𝒜 σ τ))
  linarith

/-- The sum of the Haar correlations over all unions of sets of `𝒜`. -/
private theorem sum_haarCorr_le (hq : 2 ≤ q) (hn : 1 ≤ n) {𝒜 : Finset (Finset (Fin n))}
    (h0 : ∀ A ∈ 𝒜, A.Nonempty) (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hU : 𝒜.biUnion id ≠ Finset.univ) :
    ∑ 𝒯 ∈ 𝒜.powerset, haarCorr q (𝒯.biUnion id) ≤ 5 / 4 * (5 / 4) ^ 𝒜.card := by
  obtain ⟨hc0, hc1⟩ := card_bounds hq
  set c : ℝ := 1 / (q : ℝ) ^ 2 with hc
  have hprod : ∏ A ∈ 𝒜, (1 + c ^ A.card) ≤ (5 / 4) ^ 𝒜.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun A _ => by positivity) fun A hA => ?_
    have := pow_le_of_le_one hc0.le (by linarith) (h0 A hA).card_pos.ne'
    linarith
  have hcard : ∀ 𝒯 ⊆ 𝒜, (𝒯.biUnion id).card = ∑ A ∈ 𝒯, A.card := fun 𝒯 h =>
    Finset.card_biUnion fun A hA B hB hne => hd (h hA) (h hB) hne
  have hUc : (𝒜.biUnion id).card < n := by
    have := Finset.card_lt_univ_of_notMem (s := 𝒜.biUnion id)
      (Classical.choose_spec (not_forall.1 fun h => hU (Finset.eq_univ_iff_forall.2 h)))
    simpa using this
  have hterm : ∀ 𝒯 ∈ 𝒜.powerset, haarCorr q (𝒯.biUnion id) ≤
      ∏ A ∈ 𝒯, c ^ A.card + c * ((∏ _A ∈ 𝒯, (1 : ℝ)) * ∏ A ∈ 𝒜 \ 𝒯, c ^ A.card) := by
    intro 𝒯 h
    have hs := Finset.mem_powerset.1 h
    refine (haarCorr_le hn hq _).trans (add_le_add ?_ ?_)
    · rw [hcard 𝒯 hs, Finset.prod_pow_eq_pow_sum]
    · rw [Finset.prod_const_one, one_mul, Finset.prod_pow_eq_pow_sum, ← pow_succ']
      refine pow_le_pow_of_le_one hc0.le (by linarith) ?_
      have h1 := Finset.sum_sdiff (f := Finset.card) hs
      rw [← hcard 𝒜 subset_rfl, ← hcard 𝒯 hs] at h1
      rw [Finset.card_compl, Fintype.card_fin]
      omega
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.prod_one_add, ← Finset.prod_add]
  have hp : 0 ≤ ∏ A ∈ 𝒜, (1 + c ^ A.card) := Finset.prod_nonneg fun A _ => by positivity
  nlinarith

open Classical in
/-- If the two-copy channel is at most `5/4` times the Haar one, then for `k` disjoint nonempty sets of sites that do
not cover everything, the probability that no gate crosses any of them is at most `(7/8)^k`. -/
theorem mean_noCross_le (hn : 1 ≤ n) (hq : 2 ≤ q) {X : RandomSchedule n} (h : X.MomentLe q (5 / 4))
    {𝒜 : Finset (Finset (Fin n))} (h0 : ∀ A ∈ 𝒜, A.Nonempty)
    (hd : (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id) (hU : 𝒜.biUnion id ≠ Finset.univ) :
    X.mean (fun S => if ∃ A ∈ 𝒜, ∃ e ∈ S, IsConflict A e then 0 else 1) ≤ (7 / 8) ^ 𝒜.card := by
  change X.mean (noCross 𝒜) ≤ _
  have h1 := two_pow_mul_noCross_le hn hq h hd
  rcases Nat.lt_trichotomy 𝒜.card 1 with hk | hk | hk
  · have hk0 : 𝒜.card = 0 := by omega
    rw [hk0, pow_zero]
    refine (X.mean_mono fun S => ?_).trans_eq (X.mean_const 1)
    unfold noCross
    split_ifs <;> norm_num
  · obtain ⟨A, rfl⟩ := Finset.card_eq_one.1 hk
    have hA := h0 A (Finset.mem_singleton_self A)
    have hA' : A ≠ Finset.univ := by simpa using hU
    have h2 := haarCorr_le_two_fifths hq hA hA'
    have hp : ({A} : Finset (Finset (Fin n))).powerset = {∅, {A}} := by
      ext 𝒯
      simp [Finset.subset_singleton_iff]
    have h3 : ∑ 𝒯 ∈ ({A} : Finset (Finset (Fin n))).powerset, haarCorr q (𝒯.biUnion id) = 1 + haarCorr q A := by
      rw [hp, Finset.sum_pair (Finset.singleton_ne_empty A).symm, Finset.biUnion_empty,
        Finset.singleton_biUnion, haarCorr_empty hn hq, id]
    rw [h3, Finset.card_singleton, pow_one] at h1
    rw [Finset.card_singleton, pow_one]
    linarith
  · have h2 := sum_haarCorr_le hq hn h0 hd hU
    obtain ⟨j, hj⟩ : ∃ j, 𝒜.card = j + 2 := ⟨𝒜.card - 2, by omega⟩
    rw [hj] at h1 h2 ⊢
    have h3 : (5 / 4 : ℝ) ^ j ≤ (7 / 4) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h4 : (7 / 4 : ℝ) ^ j = 2 ^ j * (7 / 8) ^ j := by rw [← mul_pow]; norm_num
    have h5 : (0 : ℝ) < 2 ^ (j + 2) := by positivity
    have h6 : (0 : ℝ) < (7 / 4) ^ j := by positivity
    refine le_of_mul_le_mul_left ?_ h5
    have e : (2 : ℝ) ^ (j + 2) * (7 / 8) ^ (j + 2) = (7 / 4) ^ j * (49 / 16) := by rw [h4]; ring
    have e2 : (5 / 4 : ℝ) ^ (j + 2) = (5 / 4) ^ j * (25 / 16) := by ring
    rw [e2] at h2
    rw [e]
    linarith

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

/-- **Converse of the relative-error criterion.** If `R` independent copies of `B` satisfy the upper bound with error
`1/4`, then `R ≥ 1/(8 crossingRate B)`. -/
theorem relativeConverse : RelativeConverse := by
  intro n q _ hq hn B R h
  have hbound := fun 𝒜 h0 hd hU => mean_noCross_le (𝒜 := 𝒜) (by omega) hq h h0 hd hU
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · exfalso
    let i : Fin n := ⟨0, by omega⟩
    have hU : ({{i}} : Finset (Finset (Fin n))).biUnion id ≠ Finset.univ := by
      intro hu
      rw [Finset.singleton_biUnion, id] at hu
      have := congrArg Finset.card hu
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega
    have h1 := hbound {{i}} (by simp) (by simp) hU
    rw [List.replicate_zero, RandomSchedule.mean_concat_nil] at h1
    norm_num at h1
  · have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hκ1 : 1 / (8 * (R : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hbern : (7 / 8 : ℝ) ≤ (1 - 1 / (8 * (R : ℝ))) ^ R := by
      have := one_add_mul_le_pow (a := -(1 / (8 * (R : ℝ)))) (by linarith) R
      have e : 1 + (R : ℝ) * -(1 / (8 * (R : ℝ))) = 7 / 8 := by
        field_simp
        norm_num
      rw [e, ← sub_eq_add_neg] at this
      exact this
    have hcross : B.CrossesJointly (1 / (8 * (R : ℝ))) := by
      intro 𝒜 h0 hd hU
      have h1 : (RandomSchedule.concat (List.replicate R B)).mean (noCross 𝒜) ≤ (7 / 8) ^ 𝒜.card :=
        hbound 𝒜 h0 hd hU
      rw [mean_noCross_replicate] at h1
      change B.mean (noCross 𝒜) ≤ _
      have hnn : 0 ≤ 1 - 1 / (8 * (R : ℝ)) := by linarith
      refine le_of_pow_le_pow_left₀ hR.ne' (pow_nonneg hnn _) (h1.trans ?_)
      rw [← pow_mul, mul_comm 𝒜.card R, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) hbern _
    have hle : 1 / (8 * (R : ℝ)) ≤ B.crossingRate :=
      le_csSup ⟨1, fun κ hκ => hκ.2.1⟩ ⟨by positivity, hκ1, hcross⟩
    have := mul_le_mul_of_nonneg_left hle hR0.le
    have e : (R : ℝ) * (1 / (8 * (R : ℝ))) = 1 / 8 := by field_simp
    rwa [e] at this

end StrongDesign

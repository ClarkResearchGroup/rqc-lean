import Designs.CutBounds.SwapOperators
import Designs.Strong.Relative.RandomPairsDesign
import Designs.Weak.Relative.HigherMoments.Merging.WindowGap
import Designs.Weak.Relative.HigherMoments.RandomEdges.Choi

/-!
# The spectral gap of random gates with any distribution of the pairs

Each gate acts on a pair of sites drawn with the probabilities `w`, and every cut `A | Aᶜ` is crossed with probability
at least `c`. Let `Φ` be the average over one gate, on any number of copies of the unitary and of its conjugate. Then
`Φ` differs from the global twirl `E` by at most `1 - c (q - 1)²/(2 (q² + 1))` in operator norm.

## Proof

Let `E X = 0`, and let `φ` be the weight of `Merging/WindowGap.lean` with the factor `lam = 2q/(q² + 1)`. If
`‖E_A X‖² ≤ C φ(|A|)` for all `A`, then a gate that crosses `A | Aᶜ` improves this bound at `A` by the factor `lam`, and
every other gate keeps it. The squared norm is convex, so the average `Φ` improves it by the factor
`μ = 1 - c (1 - lam)` for every `A` (`BlockBound.avgGateCEw`). Hence `‖Φ^m X‖² ≤ C' μ^m ‖X‖²`. As `Φ` is self-adjoint,
this gives `‖Φ X‖² ≤ μ ‖X‖²`, and the norm of `Φ` is at most `√μ ≤ 1 - c (1 - lam)/2`.

The gap is at most the smallest cut, already for two copies. Let `F` be the swap of the two copies of the sites outside
`A`, and let `X = F - E F`. This is not zero (`haarCE_wallOp_ne`). A gate that does not cross `A | Aᶜ` fixes `X`. So
`⟨X, Φ X⟩ ≥ (1 - c) ‖X‖²`, where `c` is the probability that a gate crosses the cut.

## Main results

* `BlockBound.avgGateCEw`: one random gate.
* **`sum_hsN_gateCE_le`**: the average of `‖P_e X‖²` over the gate is at most `1 - c (q - 1)²/(2 (q² + 1))` times
  `‖X‖²`, if `E X = 0`.
* **`hsN_annChanW_sub_haarCE_le_of_cut`**: the contraction of `T` random gates.
* `le_cutWeight_of_hsN_avgGateCEw_le`: the converse for two copies.
* **`randomGateGap : RandomGateGap`**, **`randomGateGapUpper : RandomGateGapUpper`**.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (moment randomEdgeLaw circuitLaw fwdEquiv)

variable {n q p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {w : Edge n → ℝ} {a lam : ℝ} {φ : ℕ → ℝ}

/-- **One random gate** improves the bound `‖E_A X‖² ≤ C φ(|A|)` by the factor `1 - a (1 - lam)` for every `A`, if every
cut is crossed with probability at least `a`. -/
theorem BlockBound.avgGateCEw (hq : 2 ≤ q) (hlam1 : lam ≤ 1)
    (hφ : BlockWeight (regionOp (n := n) (q := q) p p' α) lam φ) (hw : IsCutBoundE w a)
    (hμ : 0 ≤ 1 - a * (1 - lam)) {c : ℝ} (hc : 0 ≤ c)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX0 : haarCE p p' α X = 0) (hX : BlockBound φ c X) :
    BlockBound φ ((1 - a * (1 - lam)) * c) (StrongKDesign.avgGateCEw p p' α w X) := by
  intro A hA
  have hcφ : 0 ≤ c * φ A.card := mul_nonneg hc (hφ.pos _).le
  rw [mul_assoc]
  by_cases hu : A = Finset.univ
  · rw [hu, ← haarCE_eq_regionCE_univ, haarCE_avgGateCEw p p' α w hw.2.1, hX0, ← hu]
    refine (le_of_eq ?_).trans (mul_nonneg hμ hcφ)
    simp [hsN]
  · have h1 : ∀ e, w e * hsN (regionCE p p' α A (gateCE p p' α e X)) ≤
        w e * (c * φ A.card) - (1 - lam) * (c * φ A.card) * (if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e) := by
      intro e
      split_ifs with he
      · rw [mul_zero, sub_zero]
        refine mul_le_mul_of_nonneg_left ((hsN_regionCE_gateCE_le ?_ X).trans (hX A hA)) (hw.1 e)
        rintro (⟨h, h'⟩ | ⟨h, h'⟩)
        · exact h' (he.1 h)
        · exact h (he.2 h')
      · have hc' : IsConflict A e := by
          by_cases h : e.1.1 ∈ A
          · exact Or.inl ⟨h, fun h' => he (iff_of_true h h')⟩
          · exact Or.inr ⟨h, by_contra fun h' => he (iff_of_false h h')⟩
        have h2 := mul_le_mul_of_nonneg_left (hX.hsN_gateCE_le hq hφ hc hc') (hw.1 e)
        linarith only [h2]
    have h3 := mul_le_mul_of_nonneg_left (hw.2.2.2 A hA hu) (mul_nonneg (sub_nonneg.2 hlam1) hcφ)
    rw [avgGateCEw_apply, map_sum]
    simp only [LinearMap.map_smul]
    refine (hsN_sum_smul_le hw.1 hw.2.1 _).trans ((Finset.sum_le_sum fun e _ => h1 e).trans ?_)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2.1, ← Finset.mul_sum]
    linarith only [h3]

/-- `T` random gates. -/
theorem BlockBound.annChanW (hq : 2 ≤ q) (hlam1 : lam ≤ 1)
    (hφ : BlockWeight (regionOp (n := n) (q := q) p p' α) lam φ) (hw : IsCutBoundE w a)
    (hμ : 0 ≤ 1 - a * (1 - lam)) {c : ℝ} (hc : 0 ≤ c)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX0 : haarCE p p' α X = 0) (hX : BlockBound φ c X) (T : ℕ) :
    BlockBound φ ((1 - a * (1 - lam)) ^ T * c) (StrongKDesign.annChanW p p' α w T X) := by
  induction T with
  | zero => rwa [annChanW_zero, pow_zero, one_mul]
  | succ T ih =>
    rw [annChanW_succ, pow_succ', mul_assoc]
    exact ih.avgGateCEw hq hlam1 hφ hw hμ (mul_nonneg (pow_nonneg hμ T) hc)
      ((haarCE_annChanW p p' α w hw.2.1 T X).trans hX0)

/-- After one more gate the norm itself is bounded, because `‖Φ Z‖²` is at most the average of `‖P_e Z‖²`. -/
theorem BlockBound.hsN_avgGateCEw_le (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {c : ℝ}
    {Z : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hZ : BlockBound φ c Z) :
    hsN (StrongKDesign.avgGateCEw p p' α w Z) ≤ c * φ 2 := by
  rw [avgGateCEw_apply]
  refine (hsN_sum_smul_le hw0 hw1 _).trans ((Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (?_ : _ ≤ c * φ 2) (hw0 e)).trans_eq (by rw [← Finset.sum_mul, hw1, one_mul]))
  rw [gateCE_eq_regionCE_pair]
  have h := hZ {e.1.1, e.1.2} (Finset.insert_nonempty _ _)
  rwa [Finset.card_pair e.2] at h

/-- **One random gate contracts the squared norm** by the factor `1 - a (1 - lam)`. -/
theorem hsN_avgGateCEw_le_of_blockWeight (hq : 2 ≤ q) (hn : 2 ≤ n) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hφ : BlockWeight (regionOp (n := n) (q := q) p p' α) lam φ) (hw : IsCutBoundE w a)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : haarCE p p' α X = 0) :
    hsN (avgGateCEw p p' α w X) ≤ (1 - a * (1 - lam)) * hsN X := by
  have hμ : 0 < 1 - a * (1 - lam) := by
    have h := mul_le_mul_of_nonneg_right (IsCutBoundE.le_one hn hw) (sub_nonneg.2 hlam1)
    linarith only [h, hlam]
  rcases (hsN_nonneg X).eq_or_lt with hx | hx
  · refine le_trans ?_ (mul_nonneg hμ.le (hsN_nonneg X))
    rw [hx, avgGateCEw_apply]
    refine (hsN_sum_smul_le hw.1 hw.2.1 _).trans ((Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
      (hsN_map_le (isCondExp_gateCE p p' α e) X) (hw.1 e)).trans_eq ?_)
    rw [← Finset.sum_mul, hw.2.1, one_mul]
  · obtain ⟨C, hC, hb⟩ := exists_blockBound hφ.pos X
    have key := le_mul_of_sq_le_mul_succ (y := fun r => hsN (annChanW p p' α w (2 ^ r) X))
      (C := C * φ 2 / (1 - a * (1 - lam))) hμ hx (fun r => hsN_nonneg _) (fun r => ?_) fun r => ?_
    · have e : annChanW p p' α w (2 ^ 0) X = avgGateCEw p p' α w X := by
        rw [pow_zero, ← zero_add 1, annChanW_succ, annChanW_zero]
      rwa [e] at key
    · have e : hsN (annChanW p p' α w (2 ^ r) X) = Rqc.hsRe X (annChanW p p' α w (2 ^ (r + 1)) X) := by
        rw [pow_succ, mul_two, annChanW_add, hsRe_annChanW]
        rfl
      rw [e]
      exact Rqc.sq_hsRe_le_mul X _
    · obtain ⟨m, hm⟩ : ∃ m, 2 ^ r = m + 1 := ⟨2 ^ r - 1, by have := Nat.one_le_two_pow (n := r); omega⟩
      rw [hm, annChanW_succ]
      refine ((hb.annChanW hq hlam1 hφ hw hμ.le (mul_nonneg hC hx.le) hX m).hsN_avgGateCEw_le hw.1 hw.2.1).trans
        (le_of_eq ?_)
      rw [pow_succ]
      field_simp

/-- **The gap of random gates.** If `E X = 0` and every cut is crossed with probability at least `a`, then the average
of `‖P_e X‖²` over the gate `e` is at most `1 - a (q - 1)²/(2 (q² + 1))` times `‖X‖²`. -/
theorem sum_hsN_gateCE_le (hq : 2 ≤ q) (hn : 2 ≤ n) (hw : IsCutBoundE w a)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : haarCE p p' α X = 0) :
    ∑ e, w e * hsN (gateCE p p' α e X) ≤ (1 - a * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)))) * hsN X := by
  obtain ⟨φ, hφ⟩ := exists_blockWeight n p p' α hq
  obtain ⟨hl0, hl1⟩ := windowFactor_mem hq
  have h1 := hsN_avgGateCEw_le_of_blockWeight hq hn hl0 hl1 hφ hw hX
  have e1 : ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) = (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) / 2 := by
    field_simp
    ring
  have e2 : ∑ e, w e * hsN (gateCE p p' α e X) = Rqc.hsRe X (avgGateCEw p p' α w X) := by
    rw [avgGateCEw_apply, Rqc.hsRe, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hE := isCondExp_gateCE (q := q) p p' α e
    have h := Rqc.hsRe_condExp hE X (gateCE p p' α e X)
    rw [hE.idem] at h
    exact (congrArg (w e * ·) h).trans (Rqc.hsRe_smul_right (w e) X _).symm
  rw [e1, e2]
  generalize 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) = lam at hl0 hl1 h1
  have ha := mul_le_mul_of_nonneg_right (IsCutBoundE.le_one hn hw) (sub_nonneg.2 hl1)
  have hN := hsN_nonneg X
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (by linarith only [ha, hl0]) hN)).2
  have h2 : Rqc.hsRe X (avgGateCEw p p' α w X) ^ 2 ≤ hsN X * hsN (avgGateCEw p p' α w X) := Rqc.sq_hsRe_le_mul X _
  have h3 := mul_le_mul_of_nonneg_left h1 hN
  have h4 := mul_nonneg (sq_nonneg (a * (1 - lam))) (mul_nonneg hN hN)
  linarith only [h2, h3, h4]

/-- The factor of one random gate is positive. -/
theorem gateFactor_pos (hq : 2 ≤ q) (hn : 2 ≤ n) (hw : IsCutBoundE w a) :
    0 < 1 - a * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith only [hq2]
  have h2 := mul_le_mul_of_nonneg_right (IsCutBoundE.le_one hn hw)
    (show 0 ≤ ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) by positivity)
  linarith only [h1, h2]

/-- **The contraction of `T` random gates**, if every cut is crossed with probability at least `a`. -/
theorem hsN_annChanW_sub_haarCE_le_of_cut (hq : 2 ≤ q) (hn : 2 ≤ n) (hw : IsCutBoundE w a) (T : ℕ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (annChanW p p' α w T X - haarCE p p' α X) ≤
      ((1 - a * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)))) ^ T) ^ 2 * hsN X :=
  hsN_annChanW_sub_haarCE_le_of hw.1 hw.2.1 (gateFactor_pos hq hn hw) (fun _ hV => sum_hsN_gateCE_le hq hn hw hV) T X

/-! ## The gap is at most the smallest cut -/

/-- The swap of the two copies on some but not all sites is not a combination of the identity and the global swap: a
gate that crosses the cut changes its pairing with a pure product state from `1` to `2q/(q² + 1)`. -/
theorem haarCE_wallOp_ne (hq : 2 ≤ q) {A : Finset (Fin n)} (hA : A.Nonempty) (hu : A ≠ Finset.univ) :
    haarCE 2 0 Unit (wallOp (q := q) A) ≠ wallOp A := by
  intro h
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra h'
    exact hu (Finset.eq_univ_iff_forall.2 fun y => by_contra fun hy => h' ⟨y, hy⟩)
  have hxy : x ≠ y := fun h' => hy (h' ▸ hx)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have : NeZero q := ⟨by omega⟩
  have h1 : gateCE 2 0 Unit ⟨(x, y), hxy⟩ (wallOp (q := q) A) = wallOp A := by
    rw [← h, gateCE_haarCE]
  have h2 := congrArg (fun M => (M * StrongKDesign.pure (zeroTwo n q)).trace.re) h1
  beta_reduce at h2
  rw [gateCE_wallOp_cross hq (Or.inl ⟨hx, hy⟩), Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add,
    trace_wallOp_zero, trace_wallOp_zero, trace_wallOp_zero, smul_eq_mul,
    show ((q : ℂ) / ((q : ℂ) ^ 2 + 1) * (1 + 1)) = (((q : ℝ) / ((q : ℝ) ^ 2 + 1) * 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re, Complex.one_re, div_mul_eq_mul_div, div_eq_one_iff_eq (by positivity)] at h2
  nlinarith only [h2, hq2]

/-- **The gap is at most the weight of every cut.** If `‖Φ X‖ ≤ (1 - c) ‖X‖` for one random gate on two copies and every
`X` with `E X = 0`, then a gate crosses the cut `A | Aᶜ` with probability at least `c`. -/
theorem le_cutWeight_of_hsN_avgGateCEw_le (hq : 2 ≤ q) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {c : ℝ} (hc : c ≤ 1)
    (h : ∀ X : Matrix (Two n q) (Two n q) ℂ, haarCE 2 0 Unit X = 0 →
      hsN (avgGateCEw 2 0 Unit w X) ≤ (1 - c) ^ 2 * hsN X) {A : Finset (Fin n)} (hA : A.Nonempty)
    (hu : A ≠ Finset.univ) : c ≤ ∑ e : Edge n, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e := by
  have hE := isCondExp_haarCE (n := n) (q := q) 2 0 Unit
  obtain ⟨X, hXdef⟩ : ∃ X : Matrix (Two n q) (Two n q) ℂ, X = wallOp A - haarCE 2 0 Unit (wallOp A) := ⟨_, rfl⟩
  have hX : haarCE 2 0 Unit X = 0 := by rw [hXdef, map_sub, hE.idem, sub_self]
  have hpos : 0 < hsN X := Rqc.hsRe_self_pos fun h0 => haarCE_wallOp_ne hq hA hu (by
    rw [hXdef, sub_eq_zero] at h0
    exact h0.symm)
  have h1 : (1 - ∑ e : Edge n, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e) * hsN X ≤
      Rqc.hsRe X (avgGateCEw 2 0 Unit w X) := by
    have e2 : Rqc.hsRe X (avgGateCEw 2 0 Unit w X) = ∑ e, w e * hsN (gateCE 2 0 Unit e X) := by
      rw [avgGateCEw_apply, Rqc.hsRe, Matrix.mul_sum, trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hP := isCondExp_gateCE (q := q) 2 0 Unit e
      have h := Rqc.hsRe_condExp hP X (gateCE 2 0 Unit e X)
      rw [hP.idem] at h
      exact (Rqc.hsRe_smul_right (w e) X _).trans (congrArg (w e * ·) h.symm)
    rw [e2, ← hw1, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs with he
    · have hnc : ¬ IsConflict A e := by
        rintro (⟨h, h'⟩ | ⟨h, h'⟩)
        · exact h' (he.1 h)
        · exact h (he.2 h')
      rw [sub_zero, hXdef, map_sub, gateCE_wallOp A e hnc, gateCE_haarCE]
    · rw [sub_self, zero_mul]
      exact mul_nonneg (hw0 e) (hsN_nonneg _)
  have h2 : Rqc.hsRe X (avgGateCEw 2 0 Unit w X) ^ 2 ≤ hsN X * hsN (avgGateCEw 2 0 Unit w X) :=
    Rqc.sq_hsRe_le_mul X _
  have h3 := mul_le_mul_of_nonneg_left (h X hX) hpos.le
  have h4 : Rqc.hsRe X (avgGateCEw 2 0 Unit w X) ≤ (1 - c) * hsN X :=
    (abs_le_of_sq_le_sq' (by linarith only [h2, h3]) (mul_nonneg (sub_nonneg.2 hc) hpos.le)).2
  have h5 := le_of_mul_le_mul_right (h1.trans h4) hpos
  linarith only [h5]

/-! ## The averages of the statement -/

/-- The twirl over the law of `T` random gates is the `T`-th power of the average over one gate. -/
theorem groupTwirl_randomEdgeLaw_parRepA (hw : ∀ e, 0 ≤ w e) (T : ℕ)
    [IsProbabilityMeasure (randomEdgeLaw q w T)] (Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Rqc.groupTwirl (randomEdgeLaw q w T) (parRepA p p' α) Y = annChanW p p' α w T Y := by
  rw [annChanW_eq_sum]
  ext i j
  have hc : Continuous fun U : UG (Reg n q) => ((parRepA p p' α U : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) *
      Y * (parRepA p p' α U : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)ᴴ) i j :=
    (Rqc.continuous_conj_rep (parRepA p p' α) Y).matrix_elem i j
  have hint : ∀ S : Fin T → Edge n, Integrable (fun U : UG (Reg n q) =>
      ((parRepA p p' α U : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) * Y *
        (parRepA p p' α U : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)ᴴ) i j) (circuitLaw q S) :=
    fun S => Rqc.integrable_of_continuous _ hc
  rw [Rqc.groupTwirl_apply, Rqc.mint, Matrix.of_apply, randomEdgeLaw,
    integral_finsetSum_measure fun S _ => (hint S).smul_measure ENNReal.ofReal_ne_top, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (schedWeight_nonneg w hw S), Matrix.smul_apply,
    ← groupTwirl_circuitLaw_parRepA, Rqc.groupTwirl_apply, Rqc.mint, Matrix.of_apply, smul_eq_mul, Complex.real_smul]

/-- The difference of the two averages of the statement is `Φ^T Y - E Y`. -/
theorem sqNorm_moment_randomEdgeLaw_sub_eq {k : ℕ} {R : Type} [Fintype R] [DecidableEq R] (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) (T : ℕ) (Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ) :
    sqNorm (moment (randomEdgeLaw q w T) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) -
        moment (haar (Reg n q)) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R))) =
      hsN (annChanW k 0 R w T Y - haarCE k 0 R Y) := by
  have := ApproxDesign.isProbabilityMeasure_randomEdgeLaw (q := q) hw0 hw1 T
  have e : moment (randomEdgeLaw q w T) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) -
        moment (haar (Reg n q)) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) =
      (annChanW k 0 R w T Y - haarCE k 0 R Y).submatrix (fwdEquiv n q k R) (fwdEquiv n q k R) := by
    rw [moment_submatrix_fwdEquiv, moment_submatrix_fwdEquiv, groupTwirl_randomEdgeLaw_parRepA hw0]
    rfl
  rw [e]
  exact hsN_submatrix_relabel _ _

/-! ## The theorems -/

/-- **The spectral gap of random gates**: the proof of `RandomGateGap`. -/
theorem randomGateGap : RandomGateGap := by
  intro q n k T w c hq hn hw R _ _ X
  obtain ⟨Y, rfl⟩ : ∃ Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ,
      X = Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R) :=
    ⟨X.submatrix (fwdEquiv n q k R).symm (fwdEquiv n q k R).symm, by
      rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]⟩
  have e : sqNorm (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) = hsN Y := hsN_submatrix_relabel _ _
  rw [sqNorm_moment_randomEdgeLaw_sub_eq hw.1 hw.2.1, e]
  exact hsN_annChanW_sub_haarCE_le_of_cut hq hn hw T Y

/-- **The gap of random gates is at most the smallest cut**: the proof of `RandomGateGapUpper`. -/
theorem randomGateGapUpper : RandomGateGapUpper := by
  intro q n w c hq hw0 hw1 hc0 hc1 h
  refine ⟨hw0, hw1, hc0, fun A hA hu => le_cutWeight_of_hsN_avgGateCEw_le hq hw0 hw1 hc1 (fun Y hY => ?_) hA hu⟩
  have h1 := h (Y.submatrix (fwdEquiv n q 2 Unit) (fwdEquiv n q 2 Unit))
  rw [sqNorm_moment_randomEdgeLaw_sub_eq hw0 hw1, hY, sub_zero, ← zero_add 1, annChanW_succ, annChanW_zero] at h1
  exact h1.trans_eq (congrArg ((1 - c) ^ 2 * ·) (hsN_submatrix_relabel _ _))

end StrongKDesign

end

import Designs.KCopies.Averages.Circuit
import Designs.LowerBounds.AdditiveInK.Proof
import Designs.LowerBounds.ErrorDependence.Proof
import Designs.LowerBounds.RelativeInK.CutStatement
import Designs.LowerBounds.RelativeInK.Proof
import Designs.Model.RandomSchedule
import Designs.Operational.Relative
import Designs.Operational.Strong
import Designs.Strong.Relative.BrickworkNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import Results.LowerBounds.RelativeErrorBrickwork
import RqcLean.Channel.Index

/-!
# Weak relative error: gates across a cut, proofs

Statements in `CutStatement.lean`, `Results/LowerBounds/RelativeError.lean` and
`Results/LowerBounds/RelativeErrorBrickwork.lean`.

## Proof

The test is the one of `Proof.lean`: the projector onto the symmetric subspace of the `k` copies of the sites in `A`,
for a product input. Without gates across `A` it accepts with certainty, and under Haar with probability
`cutAccept k q^|A| q^(n−|A|)`.

* **One gate.** The `k`-fold tensor powers of the gates on one edge span at most `R = orderRank q k` dimensions
  (`twirlDim_gate_le`). By the index bound for group twirls (`Rqc.posSemidef_smul_groupTwirl_sub`) a positive
  semidefinite `X` is at most `R` times its average over the gate (`posSemidef_orderRank_smul_gateCE_sub`). These two
  lemmas and the next one are stated for `p` copies of `U` and `p'` of `Ū`, with `R = orderRank q p · orderRank q p'`;
  here `p = k`, `p' = 0`. The case `p = p' = k` is used in `Designs/LowerBounds/StrongRelativeOrder/Proof.lean`.
* **All crossing gates.** Hence removing the `m` gates across `A` from a circuit increases the averaged output state by
  at most a factor `R^m` (`posSemidef_pow_smul_chanList_sub`), and the test accepts the circuit with probability at
  least `R^(−m)` (`factorial_le_circTest`). With `mean_circTest_le` this is `relCutBound`.
* **Counting.** `cutAccept k a b ≤ 4^k / k! ≤ (4e/k)^k` for `k ≤ min(a, b)` (`cutAccept_le_exp`), `R ≤ (k+1)^(q⁴−1)`,
  and Jensen's inequality give `relCutMean`.
* **Brickwork.** Of two consecutive layers only one has a gate on the middle edge
  (`two_mul_cutGates_chainBrickwork_le`).

## Main results

* `relCutBound`, `relCutMean`, `relCutOrderLower`, `relBrickworkOrderLower`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.RelativeOrder

open StrongDesign
open OrderLower (GIdx gateCoef parRep_embedGate multichoose_le_pow)

variable {n q k : ℕ}

/-! ## One gate -/

section Gate

variable {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The first `p` tensor factors of an index. -/
def padL (x : PReg n q p p') : PReg n q p 0 := (x.1, Fin.elim0)

/-- The last `p'` tensor factors of an index. -/
def padR (x : PReg n q p p') : PReg n q p' 0 := (x.2, Fin.elim0)

theorem parRep_eq_mul_star (M : Matrix (Reg n q) (Reg n q) ℂ) (x y : PReg n q p p') :
    parRep p p' M x y = parRep p 0 M (padL x) (padL y) * star (parRep p' 0 M (padR x) (padR y)) := by
  simp only [parRep, Matrix.of_apply, padL, padR, Finset.univ_eq_empty, Finset.prod_empty, mul_one, star_prod]

/-- The coefficient matrix of the product of the monomial `s.1` in the entries of `u` and the monomial `s.2` in those of
`ū`, in `(embedGate e u)^{⊗p}` tensored with its conjugate to the power `p'`. -/
def gateCoef₂ (p p' : ℕ) (e : Edge n) (s : Sym (GIdx q) p × Sym (GIdx q) p') :
    Matrix (PReg n q p p') (PReg n q p p') ℂ :=
  Matrix.of fun x y => gateCoef p e s.1 (padL x) (padL y) * star (gateCoef p' e s.2 (padR x) (padR y))

theorem parRep_embedGate₂ (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    parRep p p' (embedGate e u) = ∑ s : Sym (GIdx q) p × Sym (GIdx q) p',
      (((s.1 : Multiset (GIdx q)).map fun b => u b.1 b.2).prod *
        star (((s.2 : Multiset (GIdx q)).map fun b => u b.1 b.2).prod)) • gateCoef₂ p p' e s := by
  ext x y
  rw [parRep_eq_mul_star, parRep_embedGate (k := p), parRep_embedGate (k := p')]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, gateCoef₂, Matrix.of_apply, star_sum, star_mul',
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring

/-- The matrices `u^{⊗p} ⊗ ū^{⊗p'}` of the gates `u` on the edge `e` span at most `orderRank q p · orderRank q p'`
dimensions. -/
theorem twirlDim_gate_le (e : Edge n) :
    Rqc.twirlDim ((parRepA (n := n) (q := q) p p' α).comp (gateRep e)) ≤ orderRank q p * orderRank q p' := by
  have hs : ∀ k : ℕ, Fintype.card (Sym (GIdx q) k) = orderRank q k := by
    intro k
    have h4 : q * q * (q * q) = q ^ 4 := by ring
    rw [Sym.card_sym_eq_multichoose, orderRank]
    simp only [Fintype.card_prod, Fintype.card_fin, h4]
  rw [← hs p, ← hs p', ← Fintype.card_prod]
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    (finrank_range_le_card (R := ℂ) fun s : Sym (GIdx q) p × Sym (GIdx q) p' =>
      gateCoef₂ (n := n) p p' e s ⊗ₖ (1 : Matrix α α ℂ))
  rintro _ ⟨u, rfl⟩
  have h : ((parRepA (n := n) (q := q) p p' α).comp (gateRep e) u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
      = ∑ s : Sym (GIdx q) p × Sym (GIdx q) p', (((s.1 : Multiset (GIdx q)).map fun b =>
          (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) b.1 b.2).prod *
        star (((s.2 : Multiset (GIdx q)).map fun b =>
          (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) b.1 b.2).prod)) •
            (gateCoef₂ p p' e s ⊗ₖ (1 : Matrix α α ℂ)) := by
    rw [coe_parRepA_comp_gateRep, parRep_embedGate₂]
    ext x y
    simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  beta_reduce
  rw [h]
  exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- **One gate.** A positive semidefinite `X` is at most `orderRank q p · orderRank q p'` times its average over a Haar
gate. -/
theorem posSemidef_orderRank_smul_gateCE_sub (e : Edge n) {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : X.PosSemidef) :
    (((orderRank q p * orderRank q p' : ℕ) : ℝ) • gateCE p p' α e X - X).PosSemidef := by
  have h1 : ((Rqc.twirlDim ((parRepA (n := n) (q := q) p p' α).comp (gateRep e)) : ℝ) • gateCE p p' α e X
      - X).PosSemidef :=
    Rqc.posSemidef_smul_groupTwirl_sub (haar (Fin q × Fin q)) _ hX
  have h2 := ((isCondExp_gateCE p p' α e).posSemidef X hX).smul
    (sub_nonneg.2 (Nat.cast_le (α := ℝ).2 (twirlDim_gate_le (q := q) (p := p) (p' := p') (α := α) e)))
  have h3 := h1.add h2
  rw [sub_smul] at h3
  convert h3 using 1
  abel

/-- **All crossing gates.** Without its `m` gates across `A` a circuit gives an averaged output state at most
`(orderRank q p · orderRank q p')^m` times larger. -/
theorem posSemidef_pow_smul_chanList_sub (A : Finset (Fin n)) (l : List (Edge n)) :
    ∀ {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}, X.PosSemidef →
      (((orderRank q p * orderRank q p' : ℕ) : ℝ) ^ cutGates A l • chanList p p' α l X
        - chanList p p' α (l.filter fun e => decide (e.1.1 ∈ A ↔ e.1.2 ∈ A)) X).PosSemidef := by
  induction l with
  | nil =>
    intro X _
    have h : ((orderRank q p * orderRank q p' : ℕ) : ℝ) ^ cutGates A ([] : List (Edge n)) • chanList p p' α [] X
        - chanList p p' α (([] : List (Edge n)).filter fun e => decide (e.1.1 ∈ A ↔ e.1.2 ∈ A)) X = 0 := by
      simp [cutGates]
    rw [h]
    exact PosSemidef.zero
  | cons e l ih =>
    intro X hX
    have hE := (isCondExp_gateCE p p' α e).posSemidef X hX
    by_cases he : e.1.1 ∈ A ↔ e.1.2 ∈ A
    · have h1 : cutGates A (e :: l) = cutGates A l := by simp [cutGates, he]
      rw [h1, List.filter_cons_of_pos (by simpa using he), chanList_cons, chanList_cons]
      exact ih hE
    · have h1 : cutGates A (e :: l) = cutGates A l + 1 := by
        unfold cutGates
        exact List.countP_cons_of_pos (by simpa using he)
      rw [h1, List.filter_cons_of_neg (by simpa using he), chanList_cons]
      have h2 := posSemidef_chanList p p' α (l.filter fun e => decide (e.1.1 ∈ A ↔ e.1.2 ∈ A))
        (posSemidef_orderRank_smul_gateCE_sub e hX)
      rw [map_sub, LinearMap.map_smul_of_tower] at h2
      have h3 := ((ih hE).smul (Nat.cast_nonneg (α := ℝ) (orderRank q p * orderRank q p'))).add h2
      rw [smul_sub, smul_smul, ← pow_succ', sub_add_sub_cancel] at h3
      exact h3

end Gate

/-! ## The test on a fixed schedule -/

/-- `k` copies as an index of the parallel register with trivial reference. -/
def toPReg (x : Fin k → Reg n q) : PReg n q k 0 × Unit := ((x, Fin.elim0), ())

/-- The input `|z⟩` on each of the `k` copies. -/
def inputState (k : ℕ) (z : Reg n q) : Matrix (PReg n q k 0 × Unit) (PReg n q k 0 × Unit) ℂ :=
  vecMulVec (Pi.single (toPReg fun _ => z) 1) (star (Pi.single (toPReg fun _ => z) 1))

/-- The test value of a schedule, from the composition of its gate averages. -/
theorem test_chanList (A : Finset (Fin n)) (z : Reg n q) (l : List (Edge n)) :
    test A ((chanList k 0 Unit l (inputState k z)).submatrix toPReg toPReg) = circTest (k := k) A z l.get := by
  rw [circTest_eq_test]
  congr 1
  have h := circChan_eq_chanList k 0 Unit l.get (inputState (q := q) k z)
  rw [List.ofFn_get] at h
  rw [← h]
  ext x y
  simp only [circChan, Matrix.submatrix_apply, Matrix.of_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  beta_reduce
  rw [inputState, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, vecMulVec_apply, Pi.star_apply, mulVec_single_one]
  simp [copies, toPReg, parRep, Matrix.col_apply]

theorem orderRank_zero (q : ℕ) : orderRank q 0 = 1 := by
  rw [orderRank, Nat.multichoose_zero_right]

/-- **The test accepts a circuit with `m` gates across `A` with probability at least `orderRank q k ^ (−m)`.** -/
theorem factorial_le_circTest (A : Finset (Fin n)) (z : Reg n q) (l : List (Edge n)) :
    (k.factorial : ℂ) ≤ ((orderRank q k ^ cutGates A l : ℝ) : ℂ) * circTest (k := k) A z l.get := by
  set l' := l.filter fun e => decide (e.1.1 ∈ A ↔ e.1.2 ∈ A) with hl'
  have hun : circTest (k := k) A z l'.get = k.factorial := circTest_uncrossed A z l'.get fun t => by
    simpa using (List.mem_filter.1 (l'.get_mem t)).2
  have hpsd := posSemidef_pow_smul_chanList_sub (q := q) (p := k) (p' := 0) (α := Unit) A l
    (posSemidef_vecMulVec_self_star (Pi.single (toPReg fun _ => z) 1))
  rw [orderRank_zero, mul_one] at hpsd
  have h := test_nonneg A (hpsd.submatrix toPReg)
  have hlin : test A (((orderRank q k : ℝ) ^ cutGates A l • chanList k 0 Unit l (inputState k z)
      - chanList k 0 Unit l' (inputState k z)).submatrix toPReg toPReg)
      = ((orderRank q k ^ cutGates A l : ℝ) : ℂ)
          * test A ((chanList k 0 Unit l (inputState k z)).submatrix toPReg toPReg)
        - test A ((chanList k 0 Unit l' (inputState k z)).submatrix toPReg toPReg) := by
    simp only [test, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
      Finset.sum_sub_distrib, Finset.mul_sum]
  change 0 ≤ test A (((orderRank q k : ℝ) ^ cutGates A l • chanList k 0 Unit l (inputState k z)
      - chanList k 0 Unit l' (inputState k z)).submatrix toPReg toPReg) at h
  rw [hlin, test_chanList, test_chanList, hun, sub_nonneg] at h
  exact h

theorem orderRank_pos (hq : 1 ≤ q) (k : ℕ) : 0 < orderRank q k := by
  have h4 : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ hq
  rw [orderRank, Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

/-- **Every cut is crossed** (`RelCutBound`). -/
theorem relCutBound : RelCutBound := by
  intro n q k X A C hq hC
  have : NeZero q := ⟨by omega⟩
  have hR : (0 : ℝ) < (orderRank q k : ℝ) := by exact_mod_cast orderRank_pos hq k
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hmain := mean_circTest_le A (fun _ => 0) X hC
  have hlow : ((X.mean (fun S => ((orderRank q k : ℝ) ^ cutGates A S)⁻¹) * k.factorial : ℝ) : ℂ)
      ≤ ∑ ω, ((X.prob ω : ℝ) : ℂ) * circTest (q := q) (k := k) A (fun _ => 0) (X.sched ω).get := by
    rw [StrongDesign.RandomSchedule.mean, Finset.sum_mul, Complex.ofReal_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hω : (0 : ℂ) ≤ ((X.prob ω : ℝ) : ℂ) := by exact_mod_cast X.prob_nonneg ω
    have hP : (0 : ℝ) < (orderRank q k : ℝ) ^ cutGates A (X.sched ω) := pow_pos hR _
    have hPc : (0 : ℂ) ≤ ((((orderRank q k : ℝ) ^ cutGates A (X.sched ω))⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast (inv_pos.2 hP).le
    have h := mul_le_mul_of_nonneg_left (factorial_le_circTest (k := k) A (fun _ => (0 : Fin q)) (X.sched ω)) hPc
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hP.ne', Complex.ofReal_one, one_mul] at h
    rw [mul_assoc, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
    exact mul_le_mul_of_nonneg_left h hω
  have h := hlow.trans hmain
  rw [Complex.real_le_real] at h
  exact le_of_mul_le_mul_right h hfac

/-! ## The number of crossing gates -/

theorem cutAccept_nonneg (k a b : ℕ) : 0 ≤ cutAccept k a b :=
  Finset.prod_nonneg fun j _ => by positivity

/-- For `1 ≤ k ≤ min(a, b)` the Haar value of the test is at most `(4e/k)^k`. -/
theorem cutAccept_le_exp {a b : ℕ} (hk : 1 ≤ k) (ha : k ≤ a) (hb : k ≤ b) :
    cutAccept k a b ≤ Real.exp (-(k * Real.log (k / (4 * Real.exp 1)))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have h1 : cutAccept k a b ≤ 4 ^ k / k.factorial := by
    have hf : (k.factorial : ℝ) = ∏ j ∈ Finset.range k, (1 + (j : ℝ)) := by
      rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
      exact Finset.prod_congr rfl fun j _ => by push_cast; ring
    have h4 : (4 : ℝ) ^ k = ∏ _j ∈ Finset.range k, (4 : ℝ) := by rw [Finset.prod_const, Finset.card_range]
    rw [hf, h4, ← Finset.prod_div_distrib, cutAccept]
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have hja : (j : ℝ) ≤ a := by exact_mod_cast (hj'.le.trans ha)
    have hjb : (j : ℝ) ≤ b := by exact_mod_cast (hj'.le.trans hb)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hab : (0 : ℝ) < a * b := mul_pos ha0 hb0
    have h5 : ((a : ℝ) + j) * (b + j) ≤ (2 * a) * (2 * b) :=
      mul_le_mul (by linarith only [hja]) (by linarith only [hjb]) (by positivity) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((a : ℝ) + j) * (b + j) * (1 + j) ≤ (2 * a) * (2 * b) * (1 + j) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = 4 * ((1 + j) * (a * b)) := by ring
      _ ≤ 4 * ((1 + j) * (a * b + j)) := by gcongr; linarith only [hj0]
  have h2 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp _ hk0.le k
  have h3 : Real.exp (-(k * Real.log (k / (4 * Real.exp 1)))) = 4 ^ k * Real.exp k / (k : ℝ) ^ k := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), div_pow, mul_pow, inv_div, ← Real.exp_nat_mul,
      mul_one]
  rw [h3]
  refine h1.trans ?_
  rw [div_le_div_iff₀ hfac (by positivity), mul_assoc]
  rw [div_le_iff₀ hfac] at h2
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `log (orderRank q k) ≤ (q⁴ − 1) log (k + 1)`. -/
theorem log_orderRank_le (hq : 1 ≤ q) (k : ℕ) :
    Real.log (orderRank q k) ≤ ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) := by
  have hq4 : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ hq
  have hr : orderRank q k ≤ (k + 1) ^ (q ^ 4 - 1) := by
    have := multichoose_le_pow (q ^ 4 - 1) k
    rwa [Nat.sub_add_cancel hq4] at this
  have hR : (orderRank q k : ℝ) ≤ ((k : ℝ) + 1) ^ (q ^ 4 - 1) := by exact_mod_cast hr
  have h := Real.log_le_log (by exact_mod_cast orderRank_pos hq k) hR
  rwa [Real.log_pow, Nat.cast_sub hq4, Nat.cast_pow, Nat.cast_one] at h

/-- The constant of the upper half of the relative error is positive. -/
theorem pos_of_secRelUpper (hq : 1 ≤ q) (X : RandomSchedule n) {C : ℝ} (hC : SecRelUpper (randLaw q X) k 0 C) :
    0 < C := by
  have hR : (0 : ℝ) < (orderRank q k : ℝ) := by exact_mod_cast orderRank_pos hq k
  by_contra h
  exact absurd ((Real.exp_pos _).trans_le ((RandomSchedule.exp_neg_mean_mul_log_le X (cutGates ∅) hR).trans
    (relCutBound n q k X ∅ C hq hC))) (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (cutAccept_nonneg _ _ _)))

/-- **The expected number of gates across a cut** (`RelCutMean`). -/
theorem relCutMean : RelCutMean := by
  intro n q k X A C hq hk ha hb hC
  have hR : (0 : ℝ) < (orderRank q k : ℝ) := by exact_mod_cast orderRank_pos hq k
  have hC0 := pos_of_secRelUpper hq X hC
  have h := (RandomSchedule.exp_neg_mean_mul_log_le X (cutGates A) hR).trans
    ((relCutBound n q k X A C hq hC).trans (mul_le_mul_of_nonneg_left (cutAccept_le_exp hk ha hb) hC0.le))
  have hlog := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, Real.log_mul hC0.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hm : 0 ≤ X.mean fun S => (cutGates A S : ℝ) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (X.prob_nonneg ω) (Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left (log_orderRank_le hq k) hm
  linarith only [hlog, h2]

/-- For `k ≥ 120`, `log (k/(4e)) ≥ (1/2) log (k + 1)`. -/
theorem log_add_one_le (hk : 120 ≤ k) : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log (k / (4 * Real.exp 1)) := by
  have hkR : (120 : ℝ) ≤ k := by exact_mod_cast hk
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have h2 : (4 * Real.exp 1) ^ 2 ≤ 118.225 := by
    have h3 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left he.le (by norm_num : (0 : ℝ) ≤ 4)) 2
    exact h3.trans (by norm_num)
  have h4 : (k : ℝ) + 1 ≤ (k / (4 * Real.exp 1)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc ((k : ℝ) + 1) * (4 * Real.exp 1) ^ 2 ≤ ((k : ℝ) + 1) * 118.225 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
  have h5 := Real.log_le_log (by positivity) h4
  rwa [Real.log_pow, Nat.cast_ofNat] at h5

/-- For a fixed schedule: the number of gates across `A`, and its linear form for `k ≥ 120` and `ε ≤ 1`. -/
theorem cutGates_of_isRelativeDesign {L : ℕ} (S : Fin L → Edge n) (A : Finset (Fin n)) {ε : ℝ} (hq : 2 ≤ q)
    (hk : 1 ≤ k) (ha : k ≤ q ^ A.card) (hb : k ≤ q ^ (n - A.card))
    (hD : ApproxDesign.IsRelativeDesign (ApproxDesign.circuitLaw q S) k ε) :
    (k * Real.log (k / (4 * Real.exp 1)) - Real.log (1 + ε)
        ≤ ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) * cutGates A (List.ofFn S)) ∧
      (120 ≤ k → ε ≤ 1 → ((k : ℝ) - 1) / (2 * ((q : ℝ) ^ 4 - 1)) ≤ cutGates A (List.ofFn S)) := by
  have hC : SecRelUpper (randLaw q (RandomSchedule.fixed (List.ofFn S))) k 0 (1 + ε) := by
    rw [randLaw_fixed]
    exact ((isRelativeDesign_circuitLaw_iff (by omega) S k ε).1 hD k le_rfl).2
  have h := relCutMean n q k _ A (1 + ε) (by omega) hk ha hb hC
  have hmean : (RandomSchedule.fixed (List.ofFn S)).mean (fun S => (cutGates A S : ℝ)) = cutGates A (List.ofFn S) :=
    RandomSchedule.mean_eq_const _ fun _ _ => rfl
  rw [hmean] at h
  refine ⟨h, fun hk120 hε => ?_⟩
  have hC0 := pos_of_secRelUpper (by omega) _ hC
  have hkR : (120 : ℝ) ≤ k := by exact_mod_cast hk120
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4 : 0 < (q : ℝ) ^ 4 - 1 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 4
    linarith only [this]
  have hl : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith only [hkR])
  -- `log (1 + ε) ≤ log 2 ≤ (1/2) log (k + 1)`
  have hε2 : 2 * Real.log (1 + ε) ≤ Real.log ((k : ℝ) + 1) := by
    have h1 := Real.log_le_log (pow_pos hC0 2) (show (1 + ε) ^ 2 ≤ (k : ℝ) + 1 by nlinarith only [hC0, hε, hkR])
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have h1 := mul_le_mul_of_nonneg_left (log_add_one_le hk120) (Nat.cast_nonneg (α := ℝ) k)
  have h2 : ((k : ℝ) - 1) * Real.log ((k : ℝ) + 1)
      ≤ (cutGates A (List.ofFn S) * (2 * ((q : ℝ) ^ 4 - 1))) * Real.log ((k : ℝ) + 1) := by
    linarith only [h, h1, hε2]
  rw [div_le_iff₀ (by linarith only [hq4])]
  exact le_of_mul_le_mul_right h2 hl

theorem cutGates_ofFn (A : Finset (Fin n)) : ∀ {L : ℕ} (S : Fin L → Edge n),
    cutGates A (List.ofFn S) = (Finset.univ.filter fun t => IsConflict A (S t)).card := by
  intro L S
  rw [Finset.card_filter]
  induction L with
  | zero => simp [cutGates]
  | succ L ih =>
    have h : IsConflict A (S 0) ↔ ¬((S 0).1.1 ∈ A ↔ (S 0).1.2 ∈ A) := by
      unfold IsConflict
      tauto
    rw [Fin.sum_univ_succ, ← ih fun t => S t.succ, List.ofFn_succ]
    unfold cutGates
    rw [List.countP_cons, add_comm]
    simp only [h, decide_eq_true_eq]

/-- **Fixed circuits** (`RelCutOrderLower`). -/
theorem relCutOrderLower : RelCutOrderLower := by
  intro n q k L S A ε hq hk ha hb hD
  rw [← cutGates_ofFn A S]
  exact cutGates_of_isRelativeDesign S A hq hk ha hb hD

/-! ## One-dimensional brickwork -/

/-- The first `c` sites of the chain. -/
def firstSites (n c : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.1 < c

theorem card_firstSites {c : ℕ} (hc : c ≤ n) : (firstSites n c).card = c := by
  rw [firstSites, Fin.card_filter_val_lt, min_eq_right hc]

/-- The gate `(i, i + 1)` crosses the cut after the first `c` sites only if `i + 1 = c`. -/
theorem cutGates_chainLayer (c r : ℕ) : cutGates (firstSites n c) (chainLayer n r)
    = (List.finRange (n - 1)).countP fun i => decide (i.1 + 1 = c) && decide (i.1 % 2 = r) := by
  unfold cutGates chainLayer
  rw [List.countP_map, List.countP_filter]
  refine List.countP_congr fun i _ => ?_
  have h : ¬((pathEdge n i).1.1 ∈ firstSites n c ↔ (pathEdge n i).1.2 ∈ firstSites n c) ↔ i.1 + 1 = c := by
    simp only [firstSites, pathEdge, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  simp only [Function.comp_apply, h]

theorem cutGates_chainLayer_le_one (c r : ℕ) : cutGates (firstSites n c) (chainLayer n r) ≤ 1 := by
  rw [cutGates_chainLayer]
  by_cases h : ∃ i : Fin (n - 1), i.1 + 1 = c
  · obtain ⟨i, hi⟩ := h
    refine le_trans (List.countP_mono_left fun j _ hj => ?_)
      (List.nodup_iff_count_le_one.1 (List.nodup_finRange (n - 1)) i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    rw [beq_iff_eq]
    exact Fin.ext (by omega)
  · rw [List.countP_eq_zero.2]
    · exact Nat.zero_le 1
    · intro j _ hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      exact h ⟨j, hj.1⟩

/-- Of two consecutive layers at most one has a gate across the cut. -/
theorem cutGates_two_layers_le (c m : ℕ) : cutGates (firstSites n c) (chainLayer n (m % 2))
    + cutGates (firstSites n c) (chainLayer n ((m + 1) % 2)) ≤ 1 := by
  have h0 : ∀ r : ℕ, (c + 1) % 2 ≠ r → cutGates (firstSites n c) (chainLayer n r) = 0 := by
    intro r hr
    rw [cutGates_chainLayer, List.countP_eq_zero]
    intro j _ hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    omega
  have h1 := cutGates_chainLayer_le_one (n := n) c (m % 2)
  have h2 := cutGates_chainLayer_le_one (n := n) c ((m + 1) % 2)
  by_cases h : (c + 1) % 2 = m % 2
  · rw [h0 ((m + 1) % 2) (by omega)]
    exact h1
  · rw [h0 (m % 2) h, zero_add]
    exact h2

theorem cutGates_append (A : Finset (Fin n)) (l l' : List (Edge n)) :
    cutGates A (l ++ l') = cutGates A l + cutGates A l' := List.countP_append

/-- `T` layers of brickwork have at most `(T + 1)/2` gates across every cut of the chain. -/
theorem two_mul_cutGates_chainBrickwork_le (c s : ℕ) :
    ∀ T : ℕ, 2 * cutGates (firstSites n c) (chainBrickwork n s T) ≤ T + 1
  | 0 => by simp [chainBrickwork, cutGates]
  | 1 => by
    have h := cutGates_chainLayer_le_one (n := n) c ((s + 0) % 2)
    have h0 : cutGates (firstSites n c) (chainBrickwork n s 0) = 0 := by simp [chainBrickwork, cutGates]
    rw [chainBrickwork_succ n s 0, cutGates_append, h0]
    omega
  | T + 2 => by
    have ih := two_mul_cutGates_chainBrickwork_le c s T
    have h := cutGates_two_layers_le (n := n) c (s + T)
    rw [chainBrickwork_succ n s (T + 1), chainBrickwork_succ n s T, cutGates_append, cutGates_append, ← Nat.add_assoc s]
    omega

/-- **One-dimensional brickwork** (`RelBrickworkOrderLower`). -/
theorem relBrickworkOrderLower : RelBrickworkOrderLower := by
  intro n q k s T ε hq hk hkn hD
  have hcard := card_firstSites (n := n) (c := n / 2) (Nat.div_le_self n 2)
  have hb : k ≤ q ^ (n - (firstSites n (n / 2)).card) :=
    hkn.trans (Nat.pow_le_pow_right (by omega) (by rw [hcard]; omega))
  obtain ⟨h1, h2⟩ := cutGates_of_isRelativeDesign _ (firstSites n (n / 2)) hq hk (by rw [hcard]; exact hkn) hb hD
  rw [List.ofFn_get] at h1 h2
  have hT : 2 * (cutGates (firstSites n (n / 2)) (chainBrickwork n s T) : ℝ) ≤ T + 1 := by
    exact_mod_cast two_mul_cutGates_chainBrickwork_le (n := n) (n / 2) s T
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4 : 0 < (q : ℝ) ^ 4 - 1 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 4
    linarith only [this]
  have hkT : 120 ≤ k → ε ≤ 1 → ((k : ℝ) - 1) / ((q : ℝ) ^ 4 - 1) - 1 ≤ T := by
    intro hk120 hε
    have h3 := h2 hk120 hε
    rw [mul_comm (2 : ℝ), ← div_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h3
    linarith only [h3, hT]
  refine ⟨?_, hkT, fun hn hk2 hε0 hε => ?_⟩
  · have hl : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) k])
    have h3 := mul_le_mul_of_nonneg_left hT (mul_nonneg hq4.le hl)
    linarith only [h1, h3]
  · have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    -- growth with `k`
    have hkle : (k : ℝ) ≤ ((q : ℝ) ^ 4 - 1) * ((T : ℝ) + 1) + 119 := by
      rcases le_or_gt 120 k with h120 | h120
      · have h3 := hkT h120 (hε.trans (by norm_num))
        rw [sub_le_iff_le_add, div_le_iff₀ hq4] at h3
        linarith only [h3]
      · have h3 : (k : ℝ) ≤ 119 := by exact_mod_cast Nat.lt_succ_iff.1 h120
        have h4 := mul_nonneg hq4.le (by linarith only [hT0] : (0 : ℝ) ≤ (T : ℝ) + 1)
        linarith only [h3, h4]
    -- growth with `n` and `ε`
    have hw := (weakDepthError_fixed n q k _ T _ (ε / 2) hq hn hk2 (isLayered_chainBrickwork n s T)
      (ApproxDesign.relativeImpliesWeak _ _ k ε hD)).2 (by linarith only [hε])
    have hL : 0 < Real.log ((q : ℝ) ^ 2 + 1) := Real.log_pos (by nlinarith only [hqR])
    rw [div_le_iff₀ (by linarith only [hL])] at hw
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog : Real.log (n / ε) ≤ Real.log (n / (ε / 2)) := by
      refine Real.log_le_log (div_pos hn0 hε0) ?_
      exact div_le_div_of_nonneg_left hn0.le (by linarith only [hε0]) (by linarith only [hε0])
    linarith only [hkle, hw, hlog, hT0, hL]

end StrongKDesign.RelativeOrder

end

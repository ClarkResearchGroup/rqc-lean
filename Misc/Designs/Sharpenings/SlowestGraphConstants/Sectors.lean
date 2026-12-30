import Designs.KCopies.Step2GatesToRegion.PathBlockRegister
import Designs.Strong.Relative.RandomGateGap
import Designs.Weak.Relative.HigherMoments.TwoCopyControl.FewerCopies
import Misc.Designs.Sharpenings.SlowestGraphConstants.TwoCopyGap

/-!
# From two copies of `U` to all sectors with at most two copies

A bound for `k` copies of `U` in the Hilbert–Schmidt norm holds with the same constant for `p` copies of `U` and `p'`
copies of `Ū` if `p + p' ≤ k`, with any reference system. The partial transpose of the copies of `Ū` permutes the entries
of a matrix, so it keeps the norm, and it turns the conjugation by `U^{⊗p} ⊗ Ū^{⊗p'}` into that by `U^{⊗(p + p')}`.

## Main results

* `mixTrans_groupTwirl`, `hsN_mixTrans`: the partial transpose turns the average into one over `p + p'` copies of `U`, and
  it keeps the norm.
* `hsN_groupTwirl_sub_le_of_moment`: the transfer, for any law of `U`.
* **`hsN_annChanW_sub_haarCE_le_two`**: the contraction of `T` random gates in all sectors with `p + p' ≤ 2`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign.SlowestGraphConstants

open StrongDesign
open ApproxDesign (moment randomEdgeLaw tensorPow)

variable {n q : ℕ}

/-! ## The partial transpose of the conjugate copies -/

section Transpose

variable {p p' : ℕ} {R : Type}

/-- The partial transpose of the copies of `Ū`, as a matrix on `p + p'` copies and the reference. -/
def mixTrans (Z : Matrix (PReg n q p p' × R) (PReg n q p p' × R) ℂ) :
    Matrix ((Fin (p + p') → Reg n q) × R) ((Fin (p + p') → Reg n q) × R) ℂ :=
  Matrix.of fun a b =>
    Z (((copySplit p p' (Reg n q) a.1).1, (copySplit p p' (Reg n q) b.1).2), a.2)
      (((copySplit p p' (Reg n q) b.1).1, (copySplit p p' (Reg n q) a.1).2), b.2)

theorem mixTrans_apply (Z : Matrix (PReg n q p p' × R) (PReg n q p p' × R) ℂ) (a b : Fin (p + p') → Reg n q)
    (r r' : R) : mixTrans Z (a, r) (b, r') =
      Z (((copySplit p p' (Reg n q) a).1, (copySplit p p' (Reg n q) b).2), r)
        (((copySplit p p' (Reg n q) b).1, (copySplit p p' (Reg n q) a).2), r') := rfl

theorem mixTrans_sub (Z Z' : Matrix (PReg n q p p' × R) (PReg n q p p' × R) ℂ) :
    mixTrans (Z - Z') = mixTrans Z - mixTrans Z' := by
  ext a b
  rfl

/-- The permutation of the entries behind the partial transpose. -/
def mixEquiv (n q p p' : ℕ) (R : Type) :
    ((Fin (p + p') → Reg n q) × R) × ((Fin (p + p') → Reg n q) × R) ≃ (PReg n q p p' × R) × (PReg n q p p' × R) where
  toFun x := ((((copySplit p p' (Reg n q) x.1.1).1, (copySplit p p' (Reg n q) x.2.1).2), x.1.2),
    (((copySplit p p' (Reg n q) x.2.1).1, (copySplit p p' (Reg n q) x.1.1).2), x.2.2))
  invFun y := (((copySplit p p' (Reg n q)).symm (y.1.1.1, y.2.1.2), y.1.2),
    ((copySplit p p' (Reg n q)).symm (y.2.1.1, y.1.1.2), y.2.2))
  left_inv x := by
    obtain ⟨⟨a, r⟩, ⟨b, r'⟩⟩ := x
    exact Prod.ext (Prod.ext ((copySplit p p' (Reg n q)).symm_apply_apply a) rfl)
      (Prod.ext ((copySplit p p' (Reg n q)).symm_apply_apply b) rfl)
  right_inv y := by
    obtain ⟨⟨⟨a, a'⟩, r⟩, ⟨⟨b, b'⟩, r'⟩⟩ := y
    simp only [Equiv.apply_symm_apply]

variable [Fintype R] [DecidableEq R]

/-- The partial transpose turns the conjugation by `N^{⊗p} ⊗ N̄^{⊗p'}` into the conjugation by `N^{⊗(p + p')}`. -/
theorem mixTrans_conj (N : Matrix (Reg n q) (Reg n q) ℂ) (Y : Matrix (PReg n q p p' × R) (PReg n q p p' × R) ℂ)
    (a b : Fin (p + p') → Reg n q) (r r' : R) :
    ((parRep p p' N ⊗ₖ (1 : Matrix R R ℂ)) * Y * (parRep p p' N ⊗ₖ (1 : Matrix R R ℂ))ᴴ)
        (((copySplit p p' (Reg n q) a).1, (copySplit p p' (Reg n q) b).2), r)
        (((copySplit p p' (Reg n q) b).1, (copySplit p p' (Reg n q) a).2), r') =
      ((tensorPow (p + p') N ⊗ₖ (1 : Matrix R R ℂ)) * mixTrans Y *
        (tensorPow (p + p') N ⊗ₖ (1 : Matrix R R ℂ))ᴴ) (a, r) (b, r') := by
  have h1 := Rqc.kron_one_mul_mul_apply (parRep p p' N) (parRep p p' N) Y
    ((copySplit p p' (Reg n q) a).1, (copySplit p p' (Reg n q) b).2)
    ((copySplit p p' (Reg n q) b).1, (copySplit p p' (Reg n q) a).2) r r'
  have h2 := Rqc.kron_one_mul_mul_apply (tensorPow (p + p') N) (tensorPow (p + p') N) (mixTrans Y) a b r r'
  have e1 : tensorPow (p + p') N = rCopy (p + p') N := rfl
  have e2 : Rqc.blk (mixTrans Y) r r' =
      (ptSwap (Rqc.blk Y r r')).submatrix (copySplit p p' (Reg n q)) (copySplit p p' (Reg n q)) := by
    ext x y
    rfl
  have e3 : ∀ M : Matrix (PReg n q p p') (PReg n q p p') ℂ,
      (ptSwap M).submatrix (copySplit p p' (Reg n q)) (copySplit p p' (Reg n q)) a b =
        M ((copySplit p p' (Reg n q) a).1, (copySplit p p' (Reg n q) b).2)
          ((copySplit p p' (Reg n q) b).1, (copySplit p p' (Reg n q) a).2) := fun _ => rfl
  have h3 := congrFun (congrFun (ptSwap_parRep_conj p p' N (Rqc.blk Y r r')) a) b
  rw [e3, ← e1] at h3
  rw [e2] at h2
  exact h1.trans (h3.trans h2.symm)

/-- The partial transpose turns the average over `U^{⊗p} ⊗ Ū^{⊗p'}` into the average over `U^{⊗(p + p')}`. -/
theorem mixTrans_groupTwirl (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν]
    (Y : Matrix (PReg n q p p' × R) (PReg n q p p' × R) ℂ) :
    mixTrans (Rqc.groupTwirl ν (parRepA p p' R) Y) = moment ν (p + p') (mixTrans Y) := by
  ext ⟨a, r⟩ ⟨b, r'⟩
  rw [mixTrans_apply, Rqc.groupTwirl_apply]
  simp only [moment, Rqc.mint, Matrix.of_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  beta_reduce
  rw [coe_parRepA]
  exact mixTrans_conj (U : Matrix (Reg n q) (Reg n q) ℂ) Y a b r r'

private theorem hsN_eq_sum_entries {κ : Type} [Fintype κ] (M : Matrix κ κ ℂ) :
    hsN M = ∑ x : κ × κ, ‖M x.1 x.2‖ ^ 2 := by
  rw [hsN_eq_sum, Finset.sum_comm]
  exact (Fintype.sum_prod_type fun x : κ × κ => ‖M x.1 x.2‖ ^ 2).symm

omit [DecidableEq R] in
/-- The partial transpose keeps the Hilbert–Schmidt norm. -/
theorem hsN_mixTrans (Z : Matrix (PReg n q p p' × R) (PReg n q p p' × R) ℂ) : hsN (mixTrans Z) = hsN Z := by
  rw [hsN_eq_sum_entries (mixTrans Z), hsN_eq_sum_entries Z]
  exact Fintype.sum_equiv (mixEquiv n q p p' R) _ _ fun _ => rfl

end Transpose

/-! ## The transfer -/

/-- **All sectors from `k` copies of `U`.** -/
theorem hsN_groupTwirl_sub_le_of_moment [Nonempty (Reg n q)] (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν]
    {k p p' : ℕ} (hp : p + p' ≤ k) {C : ℝ}
    (h : ∀ X : Matrix ((Fin k → Reg n q) × Unit) ((Fin k → Reg n q) × Unit) ℂ,
      sqNorm (moment ν k X - moment (haar (Reg n q)) k X) ≤ C * sqNorm X)
    {R : Type} [Fintype R] [DecidableEq R] (Y : Matrix (PReg n q p p' × R) (PReg n q p p' × R) ℂ) :
    hsN (Rqc.groupTwirl ν (parRepA p p' R) Y - haarCE p p' R Y) ≤ C * hsN Y := by
  have h1 : ∀ X : Matrix ((Fin (p + p') → Reg n q) × Unit) ((Fin (p + p') → Reg n q) × Unit) ℂ,
      sqNorm (moment ν (p + p') X - moment (haar (Reg n q)) (p + p') X) ≤ C * sqNorm X :=
    sqNorm_moment_sub_le_of_le hp h
  have h2 : hsN (moment ν (p + p') (mixTrans Y) - moment (haar (Reg n q)) (p + p') (mixTrans Y)) ≤
      C * hsN (mixTrans Y) := sqNorm_moment_sub_le_of_unit h1 (mixTrans Y)
  have e0 : haarCE p p' R Y = Rqc.groupTwirl (haar (Reg n q)) (parRepA p p' R) Y := rfl
  have e : moment ν (p + p') (mixTrans Y) - moment (haar (Reg n q)) (p + p') (mixTrans Y) =
      mixTrans (Rqc.groupTwirl ν (parRepA p p' R) Y - haarCE p p' R Y) := by
    rw [mixTrans_sub, e0, mixTrans_groupTwirl, mixTrans_groupTwirl]
  rw [e, hsN_mixTrans, hsN_mixTrans] at h2
  exact h2

/-! ## Random gates -/

/-- The contraction of `T` random gates for two copies of `U`. -/
theorem hsN_annChanW_two_sub_haarCE_le (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c)
    (T : ℕ) (X : TwoMat n q) :
    hsN (annChanW 2 0 Unit w T X - haarCE 2 0 Unit X) ≤ ((1 - c * weakGap q) ^ T) ^ 2 * hsN X := by
  have hE := isCondExp_haarCE (n := n) (q := q) 2 0 Unit
  induction T with
  | zero =>
    rw [annChanW_zero, pow_zero, one_pow, one_mul]
    exact hsN_sub_map_le hE X
  | succ T ih =>
    have h0 : haarCE 2 0 Unit (annChanW 2 0 Unit w T X - haarCE 2 0 Unit X) = 0 := by
      rw [map_sub, haarCE_annChanW 2 0 Unit w hw.2.1, hE.idem, sub_self]
    have hfix : avgGateCEw 2 0 Unit w (haarCE 2 0 Unit X) = haarCE 2 0 Unit X := by
      have h := annChanW_haarCE 2 0 Unit w hw.2.1 (0 + 1) X
      rwa [annChanW_succ, annChanW_zero] at h
    have h := hsN_avgGateCEw_two_le hq hn hw h0
    rw [map_sub, hfix, ← annChanW_succ] at h
    refine h.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans (le_of_eq ?_))
    rw [pow_succ' (1 - c * weakGap q) T, mul_pow, mul_assoc]

/-- **The contraction of `T` random gates** for at most two queries to `U` or `Ū`. -/
theorem hsN_annChanW_sub_haarCE_le_two (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c)
    {p p' : ℕ} (hp : p + p' ≤ 2) {R : Type} [Fintype R] [DecidableEq R] (T : ℕ)
    (Y : Matrix (PReg n q p p' × R) (PReg n q p p' × R) ℂ) :
    hsN (annChanW p p' R w T Y - haarCE p p' R Y) ≤ ((1 - c * weakGap q) ^ T) ^ 2 * hsN Y := by
  have := nonempty_reg (n := n) (show 1 ≤ q by omega)
  have := ApproxDesign.isProbabilityMeasure_randomEdgeLaw (q := q) hw.1 hw.2.1 T
  have h : ∀ X : Matrix ((Fin 2 → Reg n q) × Unit) ((Fin 2 → Reg n q) × Unit) ℂ,
      sqNorm (moment (randomEdgeLaw q w T) 2 X - moment (haar (Reg n q)) 2 X) ≤
        ((1 - c * weakGap q) ^ T) ^ 2 * sqNorm X := by
    intro X
    obtain ⟨Z, rfl⟩ : ∃ Z : Matrix (PReg n q 2 0 × Unit) (PReg n q 2 0 × Unit) ℂ,
        X = Z.submatrix (ApproxDesign.fwdEquiv n q 2 Unit) (ApproxDesign.fwdEquiv n q 2 Unit) :=
      ⟨X.submatrix (ApproxDesign.fwdEquiv n q 2 Unit).symm (ApproxDesign.fwdEquiv n q 2 Unit).symm, by
        rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]⟩
    have e : sqNorm (Z.submatrix (ApproxDesign.fwdEquiv n q 2 Unit) (ApproxDesign.fwdEquiv n q 2 Unit)) = hsN Z :=
      hsN_submatrix_relabel _ _
    rw [sqNorm_moment_randomEdgeLaw_sub_eq hw.1 hw.2.1, e]
    exact hsN_annChanW_two_sub_haarCE_le hq hn hw T Z
  have h3 := hsN_groupTwirl_sub_le_of_moment (randomEdgeLaw q w T) hp h Y
  rwa [groupTwirl_randomEdgeLaw_parRepA hw.1] at h3

end StrongKDesign.SlowestGraphConstants

end

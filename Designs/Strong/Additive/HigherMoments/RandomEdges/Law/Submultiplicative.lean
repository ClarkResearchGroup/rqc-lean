import RqcLean.Matrix.Functions.NegativePart
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.PathConstants

/-!
# Submultiplicativity of the parallel error for i.i.d. gates

Let `w : Edge n → ℝ` be a probability vector, `Φ = Σ_e w_e E_e` the one-gate moment channel of the sector `(p, p')`
with reference `α`, `Φ^T = annChanW p p' α w T`, and `E = haarCE p p' α` the Haar twirl. Since `Φ E = E Φ = E` and
`E² = E`, `(Φ^t − E)(Φ^s − E) = Φ^{s+t} − E`. For a state `ρ` the operator `X = Φ^s ρ − E ρ` is Hermitian and
traceless, so `X = X₊ − X₋` with `X₊, X₋ ⪰ 0` of the same trace `τ = ½ ‖X‖₁`, and `τ` is at most the `(p, p')` error
`a` of `s` gates (two-outcome test with the negative spectral projection of `X`). The error `b` of `t` gates on the
subnormalized states `X₊` and `X₋` is at most `τ b` each, which gives the error `2 a b` for `s + t` gates.

All errors are half diamond norms, as in `Designs/Model/ErrorStatement.lean`; this is where the factor `2` comes from.

## Main results

* `parErrLe_iidLawW_add_mul`: errors `a` at `s` gates and `b` at `t` gates give error `2 a b` at `s + t` gates;
* `parErrLe_iidLawW_add`, `parErrLe_iidLawW_of_le`: appending gates does not increase the error;
* `parErrLe_iidLawW_iterate`: error `β` at `T` gates gives error `(2β)^j / 2` at every `m ≥ j T`, `j ≥ 1` (for every
  real `β`; it is a decay statement when `β < 1/2`, in particular when `β ≤ 1/4`);
* `parErrLe_iidLawW_iterate_quarter`: for `β ≤ 1/4` the error at `m ≥ j T` is at most `(1/2)^j / 2`;
* `aFwdLe_iidLawW_add_mul`, `aFwdLe_iidLawW_iterate`,
  `aFwdLe_iidLawW_iterate_quarter`: the same for the parallel forward-moment error `AFwdLe`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The error on states and on subnormalized states -/

section State

variable {p p' : ℕ} {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω] {w : Edge n → ℝ} {T : ℕ} {ε : ℝ}

/-- `ParErrLe` for the i.i.d. law in terms of the channel `Φ^T`. -/
theorem parErrLe_iidLawW_apply (h : ParErrLe (iidLawW n q w T) p p' ε) (t : ParTest n q p p' α Ω) :
    (1 / 2 : ℝ) * ∑ o, |(t.M o * annChanW p p' α w T t.ρ).trace.re - (t.M o * haarCE p p' α t.ρ).trace.re| ≤ ε := by
  have h' := h α Ω t
  unfold parErr tv at h'
  simpa only [iidLawW_parProb, haarLaw_parProb] using h'

/-- On a positive semidefinite `P` of any trace, the measured difference of `Φ^T P` and `E P` is at most
`ε · tr P`. -/
theorem parErrLe_iidLawW_apply_posSemidef (h : ParErrLe (iidLawW n q w T) p p' ε)
    {M : Ω → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hM : ∀ o, (M o).PosSemidef) (hsum : ∑ o, M o = 1)
    {P : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hP : P.PosSemidef) :
    (1 / 2 : ℝ) * ∑ o, |(M o * annChanW p p' α w T P).trace.re - (M o * haarCE p p' α P).trace.re| ≤
      P.trace.re * ε := by
  have htr0 : 0 ≤ P.trace := hP.trace_nonneg
  obtain ⟨hre, him⟩ := Complex.le_def.mp htr0
  have htr : P.trace = ((P.trace.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using him.symm)
  have hre0 : 0 ≤ P.trace.re := by simpa using hre
  set c := P.trace.re with hc
  rcases hre0.eq_or_lt with h0 | hpos
  · have hP0 : P = 0 := hP.trace_eq_zero_iff.mp (by rw [htr, ← h0, Complex.ofReal_zero])
    rw [← h0, hP0]
    simp
  · have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    let t : ParTest n q p p' α Ω :=
      { ρ := ((c⁻¹ : ℝ) : ℂ) • P
        ρ_psd := hP.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le))
        ρ_trace := by
          rw [Matrix.trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
            Complex.ofReal_one]
        M := M
        M_psd := hM
        M_sum := hsum }
    have ht := parErrLe_iidLawW_apply h t
    have e : ∀ o, |(t.M o * annChanW p p' α w T t.ρ).trace.re - (t.M o * haarCE p p' α t.ρ).trace.re| =
        c⁻¹ * |(M o * annChanW p p' α w T P).trace.re - (M o * haarCE p p' α P).trace.re| := by
      intro o
      simp only [t, LinearMap.map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    simp only [e] at ht
    rw [← Finset.mul_sum, mul_left_comm, inv_mul_le_iff₀ hpos] at ht
    exact ht

end State

/-! ## Submultiplicativity -/

section Submult

variable {p p' : ℕ} {w : Edge n → ℝ}

/-- **Jordan parts.** For a state `ρ`, `Φ^s ρ − E ρ = P − N` with `P, N ⪰ 0`, both of trace at most the `(p, p')`
error of `s` gates. -/
theorem exists_jordan_annChanW_sub (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {s : ℕ} {a : ℝ}
    (h : ParErrLe (iidLawW n q w s) p p' a) {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    ∃ P N : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, P.PosSemidef ∧ N.PosSemidef ∧
      annChanW p p' α w s ρ - haarCE p p' α ρ = P - N ∧ P.trace.re ≤ a ∧ N.trace.re ≤ a := by
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hX : (annChanW p p' α w s ρ - haarCE p p' α ρ).IsHermitian :=
    (posSemidef_annChanW p p' α w hw0 s hρ).isHermitian.sub (hE.isHermitian hρ.isHermitian)
  have hX0 : (annChanW p p' α w s ρ - haarCE p p' α ρ).trace = 0 := by
    rw [Matrix.trace_sub, trace_annChanW p p' α w hw1, hE.trace, sub_self]
  set X := annChanW p p' α w s ρ - haarCE p p' α ρ with hXdef
  refine ⟨Rqc.matPosPart hX, Rqc.matNegPart hX, Rqc.posSemidef_matPosPart hX, Rqc.posSemidef_matNegPart hX,
    (Rqc.matPosPart_sub_matNegPart hX).symm, ?_⟩
  have htreq : (Rqc.matPosPart hX).trace.re = (Rqc.matNegPart hX).trace.re := by
    have h1 := congrArg (fun Y => (Matrix.trace Y).re) (Rqc.matPosPart_sub_matNegPart hX)
    simp only [Matrix.trace_sub, Complex.sub_re, hX0, Complex.zero_re] at h1
    linarith
  let t : ParTest n q p p' α Bool :=
    { ρ := ρ
      ρ_psd := hρ
      ρ_trace := hρ1
      M := fun o => cond o (Rqc.negSpecProj hX) (1 - Rqc.negSpecProj hX)
      M_psd := fun o => by
        cases o
        exacts [Rqc.posSemidef_one_sub_negSpecProj hX, Rqc.posSemidef_negSpecProj hX]
      M_sum := by
        rw [Fintype.sum_bool]
        exact add_sub_cancel _ _ }
  have ht := parErrLe_iidLawW_apply h t
  have e : ∀ Q : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      (Q * annChanW p p' α w s ρ).trace.re - (Q * haarCE p p' α ρ).trace.re = (Q * X).trace.re := by
    intro Q
    rw [hXdef, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hneg : (Rqc.negSpecProj hX * X).trace.re = -(Rqc.matNegPart hX).trace.re := by
    rw [Rqc.re_trace_negSpecProj_mul, Rqc.re_trace_matNegPart]
  have hpos : ((1 - Rqc.negSpecProj hX) * X).trace.re = (Rqc.matPosPart hX).trace.re := by
    rw [Rqc.re_trace_one_sub_negSpecProj_mul, Rqc.re_trace_matPosPart]
  rw [Fintype.sum_bool] at ht
  simp only [t, Bool.cond_true, Bool.cond_false, e] at ht
  rw [hneg, hpos, abs_neg] at ht
  have h1 := le_abs_self (Rqc.matNegPart hX).trace.re
  have h2 := le_abs_self (Rqc.matPosPart hX).trace.re
  constructor <;> linarith

/-- **Submultiplicativity of the parallel error.** If `s` i.i.d. gates have `(p, p')` error at most `a` and `t`
i.i.d. gates have `(p, p')` error at most `b` (half diamond norm), then `s + t` gates have error at most `2 a b`. -/
theorem parErrLe_iidLawW_add_mul (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {s t : ℕ} {a b : ℝ}
    (ha : ParErrLe (iidLawW n q w s) p p' a) (hb : ParErrLe (iidLawW n q w t) p p' b) :
    ParErrLe (iidLawW n q w (s + t)) p p' (2 * a * b) := by
  intro α Ω _ _ _ c
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hb0 : 0 ≤ b := le_trans (by positivity) (parErrLe_iidLawW_apply hb c)
  obtain ⟨P, N, hP, hN, hPN, hPa, hNa⟩ := exists_jordan_annChanW_sub hw0 hw1 ha c.ρ_psd c.ρ_trace
  have hEX : haarCE p p' α P - haarCE p p' α N = 0 := by
    rw [← map_sub, ← hPN, map_sub, haarCE_annChanW p p' α w hw1, hE.idem, sub_self]
  have hΦX : annChanW p p' α w (s + t) c.ρ - haarCE p p' α c.ρ =
      annChanW p p' α w t P - annChanW p p' α w t N := by
    rw [← map_sub, ← hPN, map_sub, annChanW_haarCE p p' α w hw1, annChanW_add]
  have key : ∀ o, (c.M o * annChanW p p' α w (s + t) c.ρ).trace.re - (c.M o * haarCE p p' α c.ρ).trace.re =
      ((c.M o * annChanW p p' α w t P).trace.re - (c.M o * haarCE p p' α P).trace.re) -
        ((c.M o * annChanW p p' α w t N).trace.re - (c.M o * haarCE p p' α N).trace.re) := by
    intro o
    have h1 := congrArg (fun Y => (c.M o * Y).trace.re) hΦX
    have h2 := congrArg (fun Y => (c.M o * Y).trace.re) hEX
    simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re] at h1 h2
    linarith
  have hPb := parErrLe_iidLawW_apply_posSemidef hb c.M_psd c.M_sum hP
  have hNb := parErrLe_iidLawW_apply_posSemidef hb c.M_psd c.M_sum hN
  have hPab := mul_le_mul_of_nonneg_right hPa hb0
  have hNab := mul_le_mul_of_nonneg_right hNa hb0
  unfold parErr tv
  simp only [iidLawW_parProb, haarLaw_parProb, key]
  have hsum := Finset.sum_le_sum fun (o : Ω) (_ : o ∈ Finset.univ) =>
    abs_sub ((c.M o * annChanW p p' α w t P).trace.re - (c.M o * haarCE p p' α P).trace.re)
      ((c.M o * annChanW p p' α w t N).trace.re - (c.M o * haarCE p p' α N).trace.re)
  rw [Finset.sum_add_distrib] at hsum
  linarith

/-- **Appending i.i.d. gates does not increase the `(p, p')` error** (all sectors; `parErrLe11_iidLawW_add` is the
sector `(1, 1)`). -/
theorem parErrLe_iidLawW_add (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ} (m : ℕ) {ε : ℝ}
    (h : ParErrLe (iidLawW n q w T) p p' ε) : ParErrLe (iidLawW n q w (T + m)) p p' ε := by
  intro α Ω _ _ _ t
  let t' : ParTest n q p p' α Ω :=
    { ρ := t.ρ
      ρ_psd := t.ρ_psd
      ρ_trace := t.ρ_trace
      M := fun o => annChanW p p' α w m (t.M o)
      M_psd := fun o => posSemidef_annChanW p p' α w hw0 m (t.M_psd o)
      M_sum := by rw [← map_sum, t.M_sum, annChanW_one p p' α w hw1] }
  have h' := parErrLe_iidLawW_apply h t'
  simp only [t', trace_annChanW_mul, annChanW_haarCE p p' α w hw1, ← annChanW_add] at h'
  unfold parErr tv
  simpa only [iidLawW_parProb, haarLaw_parProb] using h'

/-- Monotonicity of the `(p, p')` error in the number of gates. -/
theorem parErrLe_iidLawW_of_le (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T m : ℕ} (hTm : T ≤ m) {ε : ℝ}
    (h : ParErrLe (iidLawW n q w T) p p' ε) : ParErrLe (iidLawW n q w m) p p' ε := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hTm
  exact parErrLe_iidLawW_add hw0 hw1 r h

/-- **Iterates.** If `T` gates have `(p, p')` error at most `β`, then every `m ≥ j T`, `j ≥ 1`, has error at most
`(2β)^j / 2`. -/
theorem parErrLe_iidLawW_iterate (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ} {β : ℝ}
    (h : ParErrLe (iidLawW n q w T) p p' β) {j m : ℕ} (hj : 1 ≤ j) (hm : j * T ≤ m) :
    ParErrLe (iidLawW n q w m) p p' ((2 * β) ^ j / 2) := by
  refine parErrLe_iidLawW_of_le hw0 hw1 hm ?_
  clear hm
  induction j, hj using Nat.le_induction with
  | base => rwa [one_mul, pow_one, mul_div_cancel_left₀ β two_ne_zero]
  | succ j _ ih =>
    have h2 := parErrLe_iidLawW_add_mul hw0 hw1 ih h
    rwa [← Nat.succ_mul, show 2 * ((2 * β) ^ j / 2) * β = (2 * β) ^ (j + 1) / 2 by ring] at h2

/-- Iterates from an error `β ≤ 1/4`: at every `m ≥ j T`, `j ≥ 1`, the error is at most `(1/2)^j / 2`. -/
theorem parErrLe_iidLawW_iterate_quarter (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ} {β : ℝ}
    (hβ : β ≤ 1 / 4) (h : ParErrLe (iidLawW n q w T) p p' β) {j m : ℕ} (hj : 1 ≤ j) (hm : j * T ≤ m) :
    ParErrLe (iidLawW n q w m) p p' ((1 / 2) ^ j / 2) := by
  have h4 : ParErrLe (iidLawW n q w T) p p' (1 / 4) := fun α Ω _ _ _ t => (h α Ω t).trans hβ
  have h' := parErrLe_iidLawW_iterate hw0 hw1 h4 hj hm
  rwa [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at h'

end Submult

/-! ## The parallel forward-moment error `AFwdLe` -/

section AFwd

variable {k : ℕ} {w : Edge n → ℝ}

/-- **Submultiplicativity of the parallel forward-moment error**: `a→_k(s + t) ≤ 2 a→_k(s) a→_k(t)`. -/
theorem aFwdLe_iidLawW_add_mul (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {s t : ℕ} {a b : ℝ}
    (ha : AFwdLe (iidLawW n q w s) k a) (hb : AFwdLe (iidLawW n q w t) k b) :
    AFwdLe (iidLawW n q w (s + t)) k (2 * a * b) :=
  fun p p' hp => parErrLe_iidLawW_add_mul hw0 hw1 (ha p p' hp) (hb p p' hp)

/-- **Iterates**: if `a→_k ≤ β` at `T` gates, then `a→_k ≤ (2β)^j / 2` at every `m ≥ j T`, `j ≥ 1`. -/
theorem aFwdLe_iidLawW_iterate (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ} {β : ℝ}
    (h : AFwdLe (iidLawW n q w T) k β) {j m : ℕ} (hj : 1 ≤ j) (hm : j * T ≤ m) :
    AFwdLe (iidLawW n q w m) k ((2 * β) ^ j / 2) :=
  fun p p' hp => parErrLe_iidLawW_iterate hw0 hw1 (h p p' hp) hj hm

/-- Iterates from an error `β ≤ 1/4`: at every `m ≥ j T`, `j ≥ 1`, `a→_k ≤ (1/2)^j / 2`. -/
theorem aFwdLe_iidLawW_iterate_quarter (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ} {β : ℝ}
    (hβ : β ≤ 1 / 4) (h : AFwdLe (iidLawW n q w T) k β) {j m : ℕ} (hj : 1 ≤ j) (hm : j * T ≤ m) :
    AFwdLe (iidLawW n q w m) k ((1 / 2) ^ j / 2) :=
  fun p p' hp => parErrLe_iidLawW_iterate_quarter hw0 hw1 hβ (h p p' hp) hj hm

end AFwd

end StrongKDesign

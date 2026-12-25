import Mathlib.Topology.Instances.Matrix
import Designs.KCopies.TwoHalves.Basic
import Designs.Model.Compose

/-!
# The two-block lift: the charge sectors

`chargeRep k` is the direct sum of the parallel representations `U^{⊗chP} ⊗ Ū^{⊗chP'}` over the `2k + 1` charge
sectors. Its coefficients contain every function of bidegree `(a, b)` with `a + b ≤ k`, and a phase twirl turns the
parallel error `η` of the sectors `p + p' ≤ k` into the test bound `η` for `chargeRep k`.

Source: Anthropic note 000117, "Two weak make one strong, against quantum queries"
(github.com/anthropics/crypto-notes, MIT / CC0), section 4; `two-factor-cascade-strong-designs.pdf` (22 Dec 2026).

## Main results

* `chargeRep`, `continuous_chargeRep`: the block diagonal representation on `ChargeReg n q k`.
* `carriesDeg_chargeRep_of_nonempty`: `chargeRep k` carries every bidegree `(a, b)` with `a + b ≤ k`, when the register
  is nonempty. Without that hypothesis the statement fails: for `q = 0 < n` and `2 ≤ k` the space `ChargeReg n q k` is
  empty, while the constant `1` has bidegree `(0, 0)`.
* `parProb_smul`: a parallel test does not see a global phase.
* `testBound_twirl`: if the finite laws `μ` and `ν` have parallel tests of all sectors `p + p' ≤ k` within `η`, then
  their phase twirls satisfy `TestBound (chargeRep k) _ _ η`.
-/

open Matrix Rqc.Cascade
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The representation -/

/-- The direct sum of `U^{⊗chP} ⊗ Ū^{⊗chP'}` over the charge sectors. -/
def chargeRep (k : ℕ) : UG (Reg n q) →* unitaryGroup (ChargeReg n q k) ℂ where
  toFun U := ⟨blockDiagonal' fun Δ => parRep (chP k Δ) (chP' k Δ) (U : Matrix (Reg n q) (Reg n q) ℂ), by
    rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul,
      ← blockDiagonal'_one]
    congr 1
    funext Δ
    exact Rqc.conjTranspose_mul_self_of_mem_unitaryGroup (parRep_mem _ _ U.2)⟩
  map_one' := by
    apply Subtype.ext
    change blockDiagonal' (fun Δ => parRep (chP k Δ) (chP' k Δ) (1 : Matrix (Reg n q) (Reg n q) ℂ)) = 1
    rw [← blockDiagonal'_one]
    congr 1
    funext Δ
    exact parRep_one _ _
  map_mul' U V := by
    apply Subtype.ext
    change blockDiagonal' (fun Δ => parRep (chP k Δ) (chP' k Δ)
      ((U : Matrix (Reg n q) (Reg n q) ℂ) * (V : Matrix (Reg n q) (Reg n q) ℂ))) =
      (blockDiagonal' fun Δ => parRep (chP k Δ) (chP' k Δ) (U : Matrix (Reg n q) (Reg n q) ℂ)) *
        blockDiagonal' fun Δ => parRep (chP k Δ) (chP' k Δ) (V : Matrix (Reg n q) (Reg n q) ℂ)
    rw [← blockDiagonal'_mul]
    congr 1
    funext Δ
    exact parRep_mul _ _ _ _

theorem coe_chargeRep (k : ℕ) (U : UG (Reg n q)) :
    (chargeRep (n := n) (q := q) k U : Matrix (ChargeReg n q k) (ChargeReg n q k) ℂ) =
      blockDiagonal' fun Δ => parRep (chP k Δ) (chP' k Δ) (U : Matrix (Reg n q) (Reg n q) ℂ) := rfl

theorem continuous_chargeRep (k : ℕ) :
    Continuous fun U : UG (Reg n q) =>
      (chargeRep (n := n) (q := q) k U : Matrix (ChargeReg n q k) (ChargeReg n q k) ℂ) := by
  simp only [coe_chargeRep]
  exact Continuous.matrix_blockDiagonal' (continuous_pi fun Δ => continuous_parRep _ _ continuous_subtype_val)

/-! ## Degrees -/

/-- Padding with one pair `U ⊗ Ū`: `∑ t, U r t · conj(U r t) = 1`. -/
theorem degSpan_le_succ [Nonempty (Reg n q)] (a b : ℕ) : degSpan n q a b ≤ degSpan n q (a + 1) (b + 1) := by
  obtain ⟨r⟩ := ‹Nonempty (Reg n q)›
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have e : (fun U : UG (Reg n q) => parRep a b (U : Matrix (Reg n q) (Reg n q) ℂ) x y) =
      ∑ t : Reg n q, fun U : UG (Reg n q) =>
        parRep (a + 1) (b + 1) (U : Matrix (Reg n q) (Reg n q) ℂ) (Fin.snoc x.1 r, Fin.snoc x.2 r)
          (Fin.snoc y.1 t, Fin.snoc y.2 t) := by
    funext U
    have hU : ∑ t, (U : Matrix (Reg n q) (Reg n q) ℂ) r t * star ((U : Matrix (Reg n q) (Reg n q) ℂ) r t) = 1 := by
      have h := congrFun (congrFun (mem_unitaryGroup_iff.1 U.2) r) r
      simpa only [Matrix.mul_apply, star_apply, one_apply_eq] using h
    have key (t : Reg n q) :
        parRep (a + 1) (b + 1) (U : Matrix (Reg n q) (Reg n q) ℂ) (Fin.snoc x.1 r, Fin.snoc x.2 r)
          (Fin.snoc y.1 t, Fin.snoc y.2 t) = parRep a b (U : Matrix (Reg n q) (Reg n q) ℂ) x y *
          ((U : Matrix (Reg n q) (Reg n q) ℂ) r t * star ((U : Matrix (Reg n q) (Reg n q) ℂ) r t)) := by
      simp only [parRep, of_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      ring
    rw [Finset.sum_apply]
    simp only [key]
    rw [← Finset.mul_sum, hU, mul_one]
  change (fun U : UG (Reg n q) => parRep a b (U : Matrix (Reg n q) (Reg n q) ℂ) x y) ∈ degSpan n q (a + 1) (b + 1)
  rw [e]
  exact Submodule.sum_mem _ fun t _ => Submodule.subset_span ⟨(_, _), rfl⟩

theorem degSpan_le_add [Nonempty (Reg n q)] (a b m : ℕ) : degSpan n q a b ≤ degSpan n q (a + m) (b + m) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (degSpan_le_succ _ _)

/-- The entries of one sector are entries of `chargeRep`. -/
theorem degSpan_sector_le_coeffs (k : ℕ) (Δ : Fin (2 * k + 1)) :
    degSpan n q (chP k Δ) (chP' k Δ) ≤ coeffs (chargeRep (n := n) (q := q) k) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have h := entry_mem_coeffs (chargeRep (n := n) (q := q) k) ⟨Δ, x⟩ ⟨Δ, y⟩
  simp only [coe_chargeRep, blockDiagonal'_apply_eq] at h
  exact h

/-- `chargeRep k` carries every bidegree up to `k`, on a nonempty register. -/
theorem carriesDeg_chargeRep_of_nonempty [Nonempty (Reg n q)] (k : ℕ) :
    CarriesDeg (chargeRep (n := n) (q := q) k) k := by
  intro a b hab
  have hΔ : a + k - b < 2 * k + 1 := by omega
  have hP : chP k ⟨a + k - b, hΔ⟩ = a + (k - a - b) / 2 := by
    change (a + k - b) / 2 = _
    omega
  have hP' : chP' k ⟨a + k - b, hΔ⟩ = b + (k - a - b) / 2 := by
    change k - (a + k - b + 1) / 2 = _
    omega
  have h := degSpan_sector_le_coeffs (n := n) (q := q) k ⟨a + k - b, hΔ⟩
  rw [hP, hP'] at h
  exact (degSpan_le_add a b _).trans h

/-! ## Phases -/

theorem parRep_smul (p p' : ℕ) (c : ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    parRep p p' (c • U) = (c ^ p * star c ^ p') • parRep p p' U := by
  ext x y
  simp only [parRep, of_apply, Matrix.smul_apply, smul_eq_mul, star_mul', Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

theorem parProb_smul {p p' : ℕ} {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω] (t : ParTest n q p p' α Ω)
    (U : Matrix (Reg n q) (Reg n q) ℂ) {c : ℂ} (hc : ‖c‖ = 1) (o : Ω) : parProb t (c • U) o = parProb t U o := by
  have h1 : star c * c = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  have h2 : star (c ^ p * star c ^ p') * (c ^ p * star c ^ p') = 1 := by
    have e : star (c ^ p * star c ^ p') * (c ^ p * star c ^ p') = (star c * c) ^ p * (star c * c) ^ p' := by
      simp only [star_mul', star_pow, star_star, mul_pow]
      ring
    rw [e, h1, one_pow, one_pow, one_mul]
  unfold parProb
  rw [parRep_smul]
  simp only [smul_kronecker, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2, one_smul]

/-! ## The twirl -/

/-- On a nonempty sector, the phase of `c • 1` has modulus one. -/
private theorem star_phase_mul_phase {p p' : ℕ} (x : PReg n q p p') {c : ℂ}
    (hz : c • (1 : Matrix (Reg n q) (Reg n q) ℂ) ∈ unitaryGroup (Reg n q) ℂ) :
    star (c ^ p * star c ^ p') * (c ^ p * star c ^ p') = 1 := by
  have key : Nonempty (Reg n q) → star c * c = 1 := by
    rintro ⟨r⟩
    have h := congrFun (congrFun (Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hz) r) r
    rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at h
    simpa only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] using h
  have e : star (c ^ p * star c ^ p') * (c ^ p * star c ^ p') = (star c * c) ^ p * (star c * c) ^ p' := by
    simp only [star_mul', star_pow, star_star, mul_pow]
    ring
  rw [e]
  rcases Nat.eq_zero_or_pos p with hp | hp
  · rcases Nat.eq_zero_or_pos p' with hp' | hp'
    · simp [hp, hp']
    · rw [key ⟨x.2 ⟨0, hp'⟩⟩, one_pow, one_pow, one_mul]
  · rw [key ⟨x.1 ⟨0, hp⟩⟩, one_pow, one_pow, one_mul]

/-- A quadratic form on a sigma type, averaged over phases that separate the blocks, is the sum of the block forms. -/
private theorem avg_blockPhase {ι W : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*} [∀ i, Fintype (Y i)]
    [Fintype W] {m : ℕ} [NeZero m] (lam : Fin m → ι → ℂ) (M : Matrix ((Σ i, Y i) × W) ((Σ i, Y i) × W) ℂ)
    (v : (Σ i, Y i) × W → ℂ)
    (hoff : ∀ i i', i ≠ i' → ∑ j, star (lam j i) * lam j i' = 0)
    (hdiag : ∀ i, Y i → ∀ j, star (lam j i) * lam j i = 1) :
    (1 / (m : ℂ)) * ∑ j, star (fun a => lam j a.1.1 * v a) ⬝ᵥ (M *ᵥ fun a => lam j a.1.1 * v a) =
      ∑ i, star (fun a : Y i × W => v (⟨i, a.1⟩, a.2)) ⬝ᵥ
        (M.submatrix (fun a : Y i × W => (⟨i, a.1⟩, a.2)) (fun a : Y i × W => (⟨i, a.1⟩, a.2)) *ᵥ
          fun a : Y i × W => v (⟨i, a.1⟩, a.2)) := by
  have split : ∀ f : (Σ i, Y i) × W → ℂ, ∑ a, f a = ∑ i, ∑ b : Y i × W, f (⟨i, b.1⟩, b.2) := by
    intro f
    rw [Fintype.sum_prod_type, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ =>
      (Fintype.sum_prod_type (f := fun b : Y i × W => f (⟨i, b.1⟩, b.2))).symm
  let T : ι → ι → ℂ := fun i i' => ∑ b : Y i × W, ∑ b' : Y i' × W,
    star (v (⟨i, b.1⟩, b.2)) * (M (⟨i, b.1⟩, b.2) (⟨i', b'.1⟩, b'.2) * v (⟨i', b'.1⟩, b'.2))
  have expand (j : Fin m) : star (fun a => lam j a.1.1 * v a) ⬝ᵥ (M *ᵥ fun a => lam j a.1.1 * v a) =
      ∑ i, ∑ i', star (lam j i) * lam j i' * T i i' := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    rw [split]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [split (fun a => M _ a * (lam j a.1.1 * v a)), Finset.mul_sum, T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [star_mul']
    ring
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  simp only [expand]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · have e : ∑ j, star (lam j i) * lam j i * T i i = (m : ℂ) * T i i := by
      rcases isEmpty_or_nonempty (Y i) with h | ⟨⟨y⟩⟩
      · have : T i i = 0 := by simp [T]
        simp [this]
      · simp only [hdiag i y, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e, ← mul_assoc, one_div_mul_cancel hm, one_mul]
    simp only [T, dotProduct, mulVec, Pi.star_apply, submatrix_apply, Finset.mul_sum]
  · intro i' _ hi'
    rw [← Finset.sum_mul, hoff i i' hi'.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- One sector: an effect on `(parRep U ⊗ 1) v` differs between `μ` and `ν` by at most `η ‖v‖²`. -/
private theorem sector_bound {I J W : Type} [Fintype I] [Fintype J] [Fintype W] [DecidableEq W] {p p' : ℕ}
    (μ : FinLaw (UG (Reg n q)) I) (ν : FinLaw (UG (Reg n q)) J) {η : ℝ}
    (h : ∀ (α Ω : Type) [Fintype α] [DecidableEq α] [Fintype Ω] (t : ParTest n q p p' α Ω),
      tv (fun o => μ.avg fun U : UG (Reg n q) => parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) o)
        (fun o => ν.avg fun U : UG (Reg n q) => parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) o) ≤ η)
    (v : PReg n q p p' × W → ℂ) (E : Matrix (PReg n q p p' × W) (PReg n q p p' × W) ℂ) (hE : E.PosSemidef)
    (hE' : (1 - E).PosSemidef) (f : UG (Reg n q) → ℝ)
    (hf : ∀ U : UG (Reg n q), f U =
      (star ((parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ v) ⬝ᵥ
        (E *ᵥ ((parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ v))).re) :
    |μ.avg f - ν.avg f| ≤ η * vecNormSq v := by
  rcases (vecNormSq_nonneg v).eq_or_lt with h0 | hs
  · have hv : v = 0 := by
      funext a
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖v i‖).1 h0.symm a (Finset.mem_univ a)
      simpa using this
    have hf0 : f = fun _ => 0 := by
      funext U; rw [hf, hv]; simp
    rw [← h0, hf0, FinLaw.avg_const, FinLaw.avg_const, sub_self, abs_zero, mul_zero]
  set s := vecNormSq v with hsdef
  set ρ : Matrix (PReg n q p p' × W) (PReg n q p p' × W) ℂ := ((s⁻¹ : ℝ) : ℂ) • vecMulVec v (star v) with hρ
  have hρ_trace : ρ.trace = 1 := by
    rw [hρ, trace_smul, trace_vecMulVec, dotProduct_comm, star_dotProduct_self, ← hsdef, smul_eq_mul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one]
  let t : ParTest n q p p' W Bool :=
    { ρ := ρ
      ρ_psd := (posSemidef_vecMulVec_self_star v).smul (by exact_mod_cast (inv_nonneg.2 hs.le))
      ρ_trace := hρ_trace
      M := fun o => if o then E else 1 - E
      M_psd := fun o => by cases o <;> simpa
      M_sum := by simp }
  have htrue (U : UG (Reg n q)) : parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) true = s⁻¹ * f U := by
    change (E * ((parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) * ρ *
      (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ))ᴴ)).trace.re = _
    rw [hf, ← Complex.re_ofReal_mul]
    congr 1
    set R := parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ) with hR
    rw [hρ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_vecMulVec,
      vecMulVec_mul, ← star_mulVec, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hfalse (U : UG (Reg n q)) : parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) false =
      1 - parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) true := by
    change ((1 - E) * ((parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) * ρ *
      (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ))ᴴ)).trace.re = 1 - (E * _).trace.re
    have hR : (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ))ᴴ *
        (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) = 1 := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
        Rqc.conjTranspose_mul_self_of_mem_unitaryGroup (parRep_mem p p' U.2), one_kronecker_one]
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
    congr 1
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR, Matrix.one_mul, hρ_trace, Complex.one_re]
  have avg_scale {K : Type} [Fintype K] (κ : FinLaw (UG (Reg n q)) K) :
      (κ.avg fun U : UG (Reg n q) => parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) true) = s⁻¹ * κ.avg f := by
    simp only [htrue, FinLaw.avg, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have avg_compl {K : Type} [Fintype K] (κ : FinLaw (UG (Reg n q)) K) :
      (κ.avg fun U : UG (Reg n q) => parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) false) =
        1 - s⁻¹ * κ.avg f := by
    rw [← avg_scale κ]
    simp only [hfalse, FinLaw.avg, smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib, κ.sum_wt]
  have ht := h W Bool t
  simp only [tv, Fintype.sum_bool, avg_scale, avg_compl] at ht
  have e : (1 - s⁻¹ * μ.avg f) - (1 - s⁻¹ * ν.avg f) = -(s⁻¹ * μ.avg f - s⁻¹ * ν.avg f) := by ring
  rw [e, abs_neg, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 hs.le)] at ht
  have ht' : s⁻¹ * |μ.avg f - ν.avg f| ≤ η := by linarith only [ht]
  rwa [inv_mul_le_iff₀ hs, mul_comm] at ht'

theorem testBound_twirl {k : ℕ} {I J : Type} [Fintype I] [Fintype J] (μ : FinLaw (UG (Reg n q)) I)
    (ν : FinLaw (UG (Reg n q)) J) {η : ℝ}
    (h : ∀ p p', p + p' ≤ k → ∀ (α Ω : Type) [Fintype α] [DecidableEq α] [Fintype Ω] (t : ParTest n q p p' α Ω),
      tv (fun o => μ.avg fun U : UG (Reg n q) => parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) o)
        (fun o => ν.avg fun U : UG (Reg n q) => parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) o) ≤ η)
    {m : ℕ} [NeZero m] (z : Fin m → UG (Reg n q)) (c : Fin m → ℂ)
    (hz : ∀ j, (z j : Matrix (Reg n q) (Reg n q) ℂ) = c j • 1)
    (hc : ∀ a b : ℕ, a ≠ b → a ≤ 2 * k → b ≤ 2 * k → ∑ j, c j ^ a * star (c j) ^ b = 0) :
    TestBound (chargeRep (n := n) (q := q) k) (μ.twirl z) (ν.twirl z) η := by
  intro W _ _ ψ hψ M hM hM'
  -- instance search for `DecidableEq` on `ChargeReg × W` exceeds the default size in one go
  let : DecidableEq (ChargeReg n q k) := inferInstance
  -- the sectors, the phases, the block inputs and the block effects
  let lam : Fin m → Fin (2 * k + 1) → ℂ := fun j Δ => c j ^ chP k Δ * star (c j) ^ chP' k Δ
  let emb : (Δ : Fin (2 * k + 1)) → PReg n q (chP k Δ) (chP' k Δ) × W → ChargeReg n q k × W :=
    fun Δ a => (⟨Δ, a.1⟩, a.2)
  let v : (Δ : Fin (2 * k + 1)) → PReg n q (chP k Δ) (chP' k Δ) × W → ℂ := fun Δ a => ψ (emb Δ a)
  let E : (Δ : Fin (2 * k + 1)) →
      Matrix (PReg n q (chP k Δ) (chP' k Δ) × W) (PReg n q (chP k Δ) (chP' k Δ) × W) ℂ :=
    fun Δ => M.submatrix (emb Δ) (emb Δ)
  let Q : (Δ : Fin (2 * k + 1)) → UG (Reg n q) → ℝ := fun Δ U =>
    (star ((parRep (chP k Δ) (chP' k Δ) (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ v Δ) ⬝ᵥ
      (E Δ *ᵥ ((parRep (chP k Δ) (chP' k Δ) (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ v Δ))).re
  have hemb (Δ) : Function.Injective (emb Δ) := by
    intro a b hab
    simp only [emb, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hab
    exact Prod.ext hab.1 hab.2
  -- the action of the representation, block by block
  have hblock (g : UG (Reg n q)) (Δ) :
      (fun a => (repExt (chargeRep (n := n) (q := q) k) W g *ᵥ ψ) (emb Δ a)) =
        (parRep (chP k Δ) (chP' k Δ) (g : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ v Δ := by
    funext ⟨x, w⟩
    simp only [repExt, coe_chargeRep, mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sigma, kroneckerMap_apply,
      emb, v]
    rw [Finset.sum_eq_single Δ]
    · simp only [blockDiagonal'_apply_eq]
    · intro Δ' _ hne
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun w' _ => ?_
      simp [blockDiagonal'_apply_ne _ _ _ hne.symm]
    · exact fun h => absurd (Finset.mem_univ Δ) h
  have hphase (j : Fin m) (g : UG (Reg n q)) :
      repExt (chargeRep (n := n) (q := q) k) W (z j * g) *ᵥ ψ =
        fun a => lam j a.1.1 * (repExt (chargeRep (n := n) (q := q) k) W g *ᵥ ψ) a := by
    have hzj : (chargeRep (n := n) (q := q) k (z j) : Matrix (ChargeReg n q k) (ChargeReg n q k) ℂ) =
        diagonal fun x => lam j x.1 := by
      have e : (fun Δ => parRep (chP k Δ) (chP' k Δ) (z j : Matrix (Reg n q) (Reg n q) ℂ)) =
          fun Δ => diagonal fun _ => lam j Δ := by
        funext Δ
        rw [hz, parRep_smul, parRep_one, smul_one_eq_diagonal]
      rw [coe_chargeRep, e, blockDiagonal'_diagonal]
    rw [repExt_mul, ← mulVec_mulVec]
    have hd : repExt (chargeRep (n := n) (q := q) k) W (z j) = diagonal fun a => lam j a.1.1 := by
      rw [repExt, hzj, ← diagonal_one, diagonal_kronecker_diagonal]
      simp only [mul_one]
    rw [hd]
    funext a
    rw [mulVec_diagonal]
  have hoff (Δ Δ' : Fin (2 * k + 1)) (hne : Δ ≠ Δ') : ∑ j, star (lam j Δ) * lam j Δ' = 0 := by
    have hΔ := Δ.isLt
    have hΔ' := Δ'.isLt
    have hne' : (Δ : ℕ) ≠ Δ' := fun e => hne (Fin.ext e)
    have e (j : Fin m) : star (lam j Δ) * lam j Δ' =
        c j ^ (chP k Δ' + chP' k Δ) * star (c j) ^ (chP k Δ + chP' k Δ') := by
      simp only [lam, star_mul', star_pow, star_star, pow_add]
      ring
    simp only [e]
    apply hc <;> simp only [chP, chP'] <;> omega
  have hdiag (Δ : Fin (2 * k + 1)) (x : PReg n q (chP k Δ) (chP' k Δ)) (j : Fin m) :
      star (lam j Δ) * lam j Δ = 1 :=
    star_phase_mul_phase x (hz j ▸ (z j).2)
  -- the average over the phases is the sum of the sector terms
  have hsum (g : UG (Reg n q)) :
      (1 / (m : ℝ)) * ∑ j, (star (repExt (chargeRep (n := n) (q := q) k) W (z j * g) *ᵥ ψ) ⬝ᵥ
        (M *ᵥ (repExt (chargeRep (n := n) (q := q) k) W (z j * g) *ᵥ ψ))).re = ∑ Δ, Q Δ g := by
    have key := avg_blockPhase (Y := fun Δ => PReg n q (chP k Δ) (chP' k Δ)) lam M
      (repExt (chargeRep (n := n) (q := q) k) W g *ᵥ ψ) hoff hdiag
    have key' := congrArg Complex.re key
    have em : (1 / (m : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [em, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum] at key'
    simp only [hphase]
    refine key'.trans (Finset.sum_congr rfl fun Δ _ => ?_)
    simp only [Q, E, emb]
    rw [← hblock g Δ]
  have havg {K : Type} [Fintype K] (κ : FinLaw (UG (Reg n q)) K) :
      ((κ.twirl z).avg fun g => (star (repExt (chargeRep (n := n) (q := q) k) W g *ᵥ ψ) ⬝ᵥ
        (M *ᵥ (repExt (chargeRep (n := n) (q := q) k) W g *ᵥ ψ))).re) = ∑ Δ, κ.avg (Q Δ) := by
    rw [FinLaw.avg_twirl]
    simp only [FinLaw.avg, smul_eq_mul]
    rw [Finset.sum_comm (γ := Fin (2 * k + 1))]
    simp only [← Finset.mul_sum, ← hsum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    ring
  have hnorm : ∑ Δ, vecNormSq (v Δ) = 1 := by
    rw [← hψ]
    simp only [vecNormSq, v, emb]
    rw [Fintype.sum_prod_type (f := fun a : ChargeReg n q k × W => ‖ψ a‖ ^ 2), Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun Δ _ =>
      Fintype.sum_prod_type (f := fun a : PReg n q (chP k Δ) (chP' k Δ) × W => ‖ψ (⟨Δ, a.1⟩, a.2)‖ ^ 2)
  have hsector (Δ : Fin (2 * k + 1)) : |μ.avg (Q Δ) - ν.avg (Q Δ)| ≤ η * vecNormSq (v Δ) := by
    have hk : chP k Δ + chP' k Δ ≤ k := by
      have := Δ.isLt
      simp only [chP, chP']
      omega
    refine sector_bound μ ν (h _ _ hk) (v Δ) (E Δ) (hM.submatrix _) ?_ (Q Δ) fun _ => rfl
    have e : (1 : Matrix (PReg n q (chP k Δ) (chP' k Δ) × W) (PReg n q (chP k Δ) (chP' k Δ) × W) ℂ) - E Δ =
        (1 - M).submatrix (emb Δ) (emb Δ) := by
      rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply, submatrix_one _ (hemb Δ)]
    rw [e]
    exact hM'.submatrix _
  rw [havg μ, havg ν, ← Finset.sum_sub_distrib]
  calc |∑ Δ, (μ.avg (Q Δ) - ν.avg (Q Δ))| ≤ ∑ Δ, |μ.avg (Q Δ) - ν.avg (Q Δ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ Δ, η * vecNormSq (v Δ) := Finset.sum_le_sum fun Δ _ => hsector Δ
    _ = η := by rw [← Finset.mul_sum, hnorm, mul_one]

end StrongKDesign

end

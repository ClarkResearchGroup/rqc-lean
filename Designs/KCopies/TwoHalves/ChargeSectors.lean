import Mathlib.Topology.Instances.Matrix
import Designs.KCopies.TwoHalves.Basic
import Designs.Model.Compose
import RqcLean.Channel.Cascade.Register

/-!
# The two-block lift: the charge sectors

`chargeRep k` is the direct sum of the parallel representations `U^{⊗chP} ⊗ Ū^{⊗chP'}` over the `2k + 1` charge
sectors. Its coefficients contain every function of bidegree `(a, b)` with `a + b ≤ k`. A phase twirl turns the parallel error
`η` of the sectors `p + p' ≤ k` into the test bound `η` for `chargeRep k`, and the overlap error `η` of these sectors into the
overlap bound `η`: the twirled states are block diagonal over the charge sectors, and the overlaps of the blocks add up.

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
* `sectorState μ v`: the output state of the parallel queries on the pure input `v`, averaged over the finite law `μ`.
* `overlapBound_twirl`: if the states `sectorState μ v` and `sectorState ν v` have overlap error `η` for every unit vector
  `v` of every sector `p + p' ≤ k`, then the phase twirls satisfy `OverlapBound (chargeRep k) _ _ η`.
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

theorem chP_add_chP'_le (k : ℕ) (Δ : Fin (2 * k + 1)) : chP k Δ + chP' k Δ ≤ k := by
  have := Δ.isLt
  simp only [chP, chP']
  omega

/-- The part of a vector in the sector of charge `Δ − k`. -/
def chargePart {k : ℕ} {W : Type} (ψ : ChargeReg n q k × W → ℂ) (Δ : Fin (2 * k + 1)) :
    PReg n q (chP k Δ) (chP' k Δ) × W → ℂ := fun a => ψ (⟨Δ, a.1⟩, a.2)

theorem sum_vecNormSq_chargePart {k : ℕ} {W : Type} [Fintype W] (ψ : ChargeReg n q k × W → ℂ) :
    ∑ Δ, vecNormSq (chargePart ψ Δ) = vecNormSq ψ := by
  simp only [vecNormSq, chargePart]
  rw [Fintype.sum_prod_type (f := fun a : ChargeReg n q k × W => ‖ψ a‖ ^ 2), Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun Δ _ =>
    Fintype.sum_prod_type (f := fun a : PReg n q (chP k Δ) (chP' k Δ) × W => ‖ψ (⟨Δ, a.1⟩, a.2)‖ ^ 2)

/-- `chargeRep k` acts in each sector by its parallel representation. -/
private theorem repExt_chargeRep_mulVec_apply {k : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (ψ : ChargeReg n q k × W → ℂ) (g : UG (Reg n q)) (Δ : Fin (2 * k + 1)) (a : PReg n q (chP k Δ) (chP' k Δ) × W) :
    (repExt (chargeRep (n := n) (q := q) k) W g *ᵥ ψ) (⟨Δ, a.1⟩, a.2) =
      ((parRep (chP k Δ) (chP' k Δ) (g : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ chargePart ψ Δ) a := by
  obtain ⟨x, w⟩ := a
  simp only [repExt, coe_chargeRep, mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sigma, kroneckerMap_apply,
    chargePart]
  rw [Finset.sum_eq_single Δ]
  · simp only [blockDiagonal'_apply_eq]
  · intro Δ' _ hne
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun w' _ => ?_
    simp [blockDiagonal'_apply_ne _ _ _ hne.symm]
  · exact fun h => absurd (Finset.mem_univ Δ) h

/-- A global phase multiplies each sector by a phase. -/
private theorem repExt_chargeRep_phase {k : ℕ} {W : Type} [Fintype W] [DecidableEq W] (ψ : ChargeReg n q k × W → ℂ)
    {z : UG (Reg n q)} {c : ℂ} (hz : (z : Matrix (Reg n q) (Reg n q) ℂ) = c • 1) (g : UG (Reg n q)) :
    repExt (chargeRep (n := n) (q := q) k) W (z * g) *ᵥ ψ =
      fun a => c ^ chP k a.1.1 * star c ^ chP' k a.1.1 * (repExt (chargeRep (n := n) (q := q) k) W g *ᵥ ψ) a := by
  -- instance search for `DecidableEq` on `ChargeReg × W` exceeds the default size in one go
  let : DecidableEq (ChargeReg n q k) := inferInstance
  have hzj : (chargeRep (n := n) (q := q) k z : Matrix (ChargeReg n q k) (ChargeReg n q k) ℂ) =
      diagonal fun x => c ^ chP k x.1 * star c ^ chP' k x.1 := by
    have e : (fun Δ => parRep (chP k Δ) (chP' k Δ) (z : Matrix (Reg n q) (Reg n q) ℂ)) =
        fun Δ => diagonal fun _ => c ^ chP k Δ * star c ^ chP' k Δ := by
      funext Δ
      rw [hz, parRep_smul, parRep_one, smul_one_eq_diagonal]
    rw [coe_chargeRep, e, blockDiagonal'_diagonal]
  rw [repExt_mul, ← mulVec_mulVec]
  have hd : repExt (chargeRep (n := n) (q := q) k) W z =
      diagonal fun a => c ^ chP k a.1.1 * star c ^ chP' k a.1.1 := by
    rw [repExt, hzj, ← diagonal_one, diagonal_kronecker_diagonal]
    simp only [mul_one]
  rw [hd]
  funext a
  rw [mulVec_diagonal]

/-- The phases of two different sectors are orthogonal. -/
private theorem sum_phase_eq_zero {k m : ℕ} {c : Fin m → ℂ}
    (hc : ∀ a b : ℕ, a ≠ b → a ≤ 2 * k → b ≤ 2 * k → ∑ j, c j ^ a * star (c j) ^ b = 0) {Δ Δ' : Fin (2 * k + 1)}
    (hne : Δ ≠ Δ') :
    ∑ j, star (c j ^ chP k Δ * star (c j) ^ chP' k Δ) * (c j ^ chP k Δ' * star (c j) ^ chP' k Δ') = 0 := by
  have hΔ := Δ.isLt
  have hΔ' := Δ'.isLt
  have hne' : (Δ : ℕ) ≠ Δ' := fun e => hne (Fin.ext e)
  have e (j : Fin m) : star (c j ^ chP k Δ * star (c j) ^ chP' k Δ) * (c j ^ chP k Δ' * star (c j) ^ chP' k Δ') =
      c j ^ (chP k Δ' + chP' k Δ) * star (c j) ^ (chP k Δ + chP' k Δ') := by
    simp only [star_mul', star_pow, star_star, pow_add]
    ring
  rw [Finset.sum_congr rfl fun j _ => e j]
  apply hc <;> simp only [chP, chP'] <;> omega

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
        (parRep (chP k Δ) (chP' k Δ) (g : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ v Δ :=
    funext fun a => repExt_chargeRep_mulVec_apply ψ g Δ a
  have hphase (j : Fin m) (g : UG (Reg n q)) :
      repExt (chargeRep (n := n) (q := q) k) W (z j * g) *ᵥ ψ =
        fun a => lam j a.1.1 * (repExt (chargeRep (n := n) (q := q) k) W g *ᵥ ψ) a :=
    repExt_chargeRep_phase ψ (hz j) g
  have hoff (Δ Δ' : Fin (2 * k + 1)) (hne : Δ ≠ Δ') : ∑ j, star (lam j Δ) * lam j Δ' = 0 :=
    sum_phase_eq_zero hc hne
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
  have hnorm : ∑ Δ, vecNormSq (v Δ) = 1 := (sum_vecNormSq_chargePart ψ).trans hψ
  have hsector (Δ : Fin (2 * k + 1)) : |μ.avg (Q Δ) - ν.avg (Q Δ)| ≤ η * vecNormSq (v Δ) := by
    refine sector_bound μ ν (h _ _ (chP_add_chP'_le k Δ)) (v Δ) (E Δ) (hM.submatrix _) ?_ (Q Δ) fun _ => rfl
    have e : (1 : Matrix (PReg n q (chP k Δ) (chP' k Δ) × W) (PReg n q (chP k Δ) (chP' k Δ) × W) ℂ) - E Δ =
        (1 - M).submatrix (emb Δ) (emb Δ) := by
      rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply, submatrix_one _ (hemb Δ)]
    rw [e]
    exact hM'.submatrix _
  rw [havg μ, havg ν, ← Finset.sum_sub_distrib]
  calc |∑ Δ, (μ.avg (Q Δ) - ν.avg (Q Δ))| ≤ ∑ Δ, |μ.avg (Q Δ) - ν.avg (Q Δ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ Δ, η * vecNormSq (v Δ) := Finset.sum_le_sum fun Δ _ => hsector Δ
    _ = η := by rw [← Finset.mul_sum, hnorm, mul_one]

/-! ## The twirl: overlaps -/

section Overlap

variable {I J W : Type} [Fintype I] [Fintype J] [Fintype W] [DecidableEq W] {p p' : ℕ}

/-- The output state of the parallel queries `R_{p,p'}(U) ⊗ 1` on the pure input `v`, averaged over the finite law `μ`. -/
def sectorState (μ : FinLaw (UG (Reg n q)) I) (v : PReg n q p p' × W → ℂ) :
    Matrix (PReg n q p p' × W) (PReg n q p p' × W) ℂ :=
  μ.amp (fun U : UG (Reg n q) => (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ v) *
    (μ.amp fun U : UG (Reg n q) => (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ v)ᴴ

theorem posSemidef_sectorState (μ : FinLaw (UG (Reg n q)) I) (v : PReg n q p p' × W → ℂ) :
    (sectorState μ v).PosSemidef := by
  unfold sectorState
  exact posSemidef_self_mul_conjTranspose _

theorem sectorState_apply (μ : FinLaw (UG (Reg n q)) I) (v : PReg n q p p' × W → ℂ) (a b : PReg n q p p' × W) :
    sectorState μ v a b = μ.avg fun U : UG (Reg n q) =>
      ((parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ v) a *
        star (((parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ v) b) := by
  unfold sectorState
  exact μ.amp_mul_conjTranspose_apply _ a b

theorem sectorState_smul (μ : FinLaw (UG (Reg n q)) I) (c : ℂ) (v : PReg n q p p' × W → ℂ) :
    sectorState μ (c • v) = (c * star c) • sectorState μ v := by
  have e : (fun U : UG (Reg n q) =>
      (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ (c • v)) =
      fun U : UG (Reg n q) =>
        c • ((parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ v) :=
    funext fun U => by rw [Matrix.mulVec_smul]
  unfold sectorState
  rw [e, FinLaw.amp_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The expectation of `M` in the averaged state is the average of the expectations in the output states. -/
theorem trace_mul_sectorState (μ : FinLaw (UG (Reg n q)) I) (v : PReg n q p p' × W → ℂ)
    (M : Matrix (PReg n q p p' × W) (PReg n q p p' × W) ℂ) :
    (M * sectorState μ v).trace.re = μ.avg fun U : UG (Reg n q) =>
      (M * ((parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ)) * vecMulVec v (star v) *
        (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix W W ℂ))ᴴ)).trace.re := by
  unfold sectorState
  rw [μ.trace_mul_amp_mul_conjTranspose, μ.avg_re]
  refine congrArg (fun f : UG (Reg n q) → ℝ => μ.avg f) (funext fun U => ?_)
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- Scaling both states scales the overlap error. -/
private theorem ovlClose_smul {κ : Type} [Fintype κ] [DecidableEq κ] {X Y : Matrix κ κ ℂ} {η : ℝ} (h : OvlClose X Y η)
    (c : ℂ) : OvlClose ((c * star c) • X) ((c * star c) • Y) (‖c‖ ^ 2 * η) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := ovlClose_iff_exists_amp.1 h
  have e (C : Matrix κ (κ ⊕ κ) ℂ) : (c * star c) • (C * Cᴴ) = (c • C) * (c • C)ᴴ := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hA, ← hB, e, e]
  refine OvlClose.of_amp ?_
  rw [← smul_sub, ← e, hc, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  calc ‖c‖ ^ 2 * ((A - B) * (A - B)ᴴ).trace.re ≤ ‖c‖ ^ 2 * (2 * η) := mul_le_mul_of_nonneg_left hAB (sq_nonneg _)
    _ = 2 * (‖c‖ ^ 2 * η) := by ring

/-- One sector: the overlap error on a vector `v` of any norm is at most `η ‖v‖²`. -/
private theorem ovlClose_sectorState_of_unit (μ : FinLaw (UG (Reg n q)) I) (ν : FinLaw (UG (Reg n q)) J) {η : ℝ}
    (h : ∀ v : PReg n q p p' × W → ℂ, vecNormSq v = 1 → OvlClose (sectorState μ v) (sectorState ν v) η)
    (v : PReg n q p p' × W → ℂ) : OvlClose (sectorState μ v) (sectorState ν v) (η * vecNormSq v) := by
  rcases (vecNormSq_nonneg v).eq_or_lt with h0 | hs
  · have hv : v = 0 := by
      funext a
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖v i‖).1 h0.symm a (Finset.mem_univ a)
      simpa using this
    have hz {K : Type} [Fintype K] (κ : FinLaw (UG (Reg n q)) K) : sectorState κ v = 0 := by
      have e := sectorState_smul κ 0 v
      rw [zero_smul, zero_mul, zero_smul] at e
      rw [hv]
      exact e
    have hzero : OvlClose (0 : Matrix (PReg n q p p' × W) (PReg n q p p' × W) ℂ) 0 0 := by
      have e := OvlClose.of_amp (A := (0 : Matrix (PReg n q p p' × W) (PReg n q p p' × W) ℂ)) (B := 0) (η := 0) (by simp)
      rwa [Matrix.zero_mul] at e
    rw [hz μ, hz ν, ← h0, mul_zero]
    exact hzero
  · have hc : ‖((√(vecNormSq v) : ℝ) : ℂ)‖ ^ 2 = vecNormSq v := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs.le]
    have hc0 : ((√(vecNormSq v) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hs).ne'
    have hu : vecNormSq ((((√(vecNormSq v) : ℝ) : ℂ))⁻¹ • v) = 1 := by
      rw [vecNormSq_smul, norm_inv, inv_pow, hc, inv_mul_cancel₀ hs.ne']
    have key := ovlClose_smul (h _ hu) ((√(vecNormSq v) : ℝ) : ℂ)
    rw [← sectorState_smul, ← sectorState_smul, smul_inv_smul₀ hc0] at key
    exact key.mono (le_of_eq (by rw [hc, mul_comm]))

end Overlap

/-- `((i, y), w) ↦ (i, (y, w))`. -/
private def blockIdx {ι W : Type} {Y : ι → Type} (a : (Σ i, Y i) × W) : Σ i, Y i × W := ⟨a.1.1, (a.1.2, a.2)⟩

private theorem eq_submatrix_blockDiagonal' {ι W : Type} [DecidableEq ι] {Y : ι → Type}
    {X : Matrix ((Σ i, Y i) × W) ((Σ i, Y i) × W) ℂ} {B : (i : ι) → Matrix (Y i × W) (Y i × W) ℂ}
    (hd : ∀ (i : ι) (y : Y i) (w : W) (y' : Y i) (w' : W), X (⟨i, y⟩, w) (⟨i, y'⟩, w') = B i (y, w) (y', w'))
    (ho : ∀ i i' : ι, i ≠ i' → ∀ (y : Y i) (w : W) (y' : Y i') (w' : W), X (⟨i, y⟩, w) (⟨i', y'⟩, w') = 0) :
    X = (blockDiagonal' B).submatrix blockIdx blockIdx := by
  ext ⟨⟨i, y⟩, w⟩ ⟨⟨i', y'⟩, w'⟩
  change _ = blockDiagonal' B ⟨i, (y, w)⟩ ⟨i', (y', w')⟩
  rcases eq_or_ne i i' with rfl | hne
  · rw [blockDiagonal'_apply_eq]
    exact hd _ y w y' w'
  · rw [blockDiagonal'_apply_ne _ _ _ hne]
    exact ho i i' hne y w y' w'

/-- **Overlaps of blocks add up.** -/
private theorem ovlClose_of_blocks {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {Y : ι → Type}
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] {X X' : Matrix ((Σ i, Y i) × W) ((Σ i, Y i) × W) ℂ}
    {B B' : (i : ι) → Matrix (Y i × W) (Y i × W) ℂ} {η : ι → ℝ} {δ : ℝ}
    (hX : X = (blockDiagonal' B).submatrix blockIdx blockIdx)
    (hX' : X' = (blockDiagonal' B').submatrix blockIdx blockIdx) (h : ∀ i, OvlClose (B i) (B' i) (η i))
    (hδ : ∑ i, η i = δ) : OvlClose X X' δ := by
  choose A A' hA hA' hAA using fun i => ovlClose_iff_exists_amp.1 (h i)
  have key (C : (i : ι) → Matrix (Y i × W) ((Y i × W) ⊕ (Y i × W)) ℂ) :
      (blockDiagonal' C).submatrix blockIdx id * ((blockDiagonal' C).submatrix blockIdx id)ᴴ =
        (blockDiagonal' fun i => C i * (C i)ᴴ).submatrix blockIdx blockIdx := by
    have e : (blockDiagonal' fun i => C i * (C i)ᴴ) = blockDiagonal' C * (blockDiagonal' C)ᴴ := by
      rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
    rw [e]
    ext a b
    simp only [Matrix.mul_apply, submatrix_apply, conjTranspose_apply, id_eq]
  have htr (D : (i : ι) → Matrix (Y i × W) (Y i × W) ℂ) :
      ((blockDiagonal' D).submatrix blockIdx blockIdx).trace = ∑ i, (D i).trace := by
    have h1 : ((blockDiagonal' D).submatrix blockIdx blockIdx).trace =
        ∑ a : (Σ i, Y i) × W, blockDiagonal' D (blockIdx a) (blockIdx a) := rfl
    rw [h1, Fintype.sum_prod_type (f := fun a : (Σ i, Y i) × W => blockDiagonal' D (blockIdx a) (blockIdx a)),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (D i).trace = ∑ a : Y i × W, D i a a := rfl
    rw [h2, Fintype.sum_prod_type (f := fun a : Y i × W => D i a a)]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => blockDiagonal'_apply_eq D i (y, w) (y, w)
  have hsub : (blockDiagonal' A).submatrix blockIdx id - (blockDiagonal' A').submatrix blockIdx id =
      (blockDiagonal' fun i => A i - A' i).submatrix blockIdx id := by
    have e : (blockDiagonal' fun i => A i - A' i) = blockDiagonal' A - blockDiagonal' A' := blockDiagonal'_sub A A'
    rw [e]
    rfl
  have e₁ : X = (blockDiagonal' A).submatrix blockIdx id * ((blockDiagonal' A).submatrix blockIdx id)ᴴ := by
    rw [key, hX, show (fun i => A i * (A i)ᴴ) = B from funext hA]
  have e₂ : X' = (blockDiagonal' A').submatrix blockIdx id * ((blockDiagonal' A').submatrix blockIdx id)ᴴ := by
    rw [key, hX', show (fun i => A' i * (A' i)ᴴ) = B' from funext hA']
  rw [e₁, e₂, ← hδ]
  refine OvlClose.of_amp ?_
  rw [hsub, key, htr, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hAA i

/-- The averaged state of a twirled law, when the twirl multiplies the entry `a` of the family by the phase `lam j a`. -/
private theorem amp_twirl_apply {G I X : Type} [Mul G] [Fintype I] (μ : FinLaw G I) {m : ℕ} [NeZero m] (z : Fin m → G)
    (x : G → X → ℂ) (lam : Fin m → X → ℂ) (h : ∀ j g a, x (z j * g) a = lam j a * x g a) (a b : X) :
    ((μ.twirl z).amp x * ((μ.twirl z).amp x)ᴴ) a b =
      (1 / (m : ℂ)) * (∑ j, star (lam j b) * lam j a) * μ.avg fun g => x g a * star (x g b) := by
  have e (j : Fin m) : (μ.avg fun g => x (z j * g) a * star (x (z j * g) b)) =
      star (lam j b) * lam j a * μ.avg fun g => x g a * star (x g b) := by
    simp only [h, FinLaw.avg, star_mul', Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [FinLaw.amp_mul_conjTranspose_apply, FinLaw.avg_twirl, Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_mul,
    Complex.real_smul]
  push_cast
  ring

/-- **The twirl, for overlaps.** If the averaged output states of every unit vector in every sector `p + p' ≤ k` have overlap
error at most `η`, then the phase twirls of the two laws satisfy the overlap bound `η` for the direct sum of the charge
sectors. -/
theorem overlapBound_twirl {k : ℕ} {I J : Type} [Fintype I] [Fintype J] (μ : FinLaw (UG (Reg n q)) I)
    (ν : FinLaw (UG (Reg n q)) J) {η : ℝ}
    (h : ∀ p p', p + p' ≤ k → ∀ (W : Type) [Fintype W] [DecidableEq W] (v : PReg n q p p' × W → ℂ), vecNormSq v = 1 →
      OvlClose (sectorState μ v) (sectorState ν v) η)
    {m : ℕ} [NeZero m] (z : Fin m → UG (Reg n q)) (c : Fin m → ℂ)
    (hz : ∀ j, (z j : Matrix (Reg n q) (Reg n q) ℂ) = c j • 1)
    (hc : ∀ a b : ℕ, a ≠ b → a ≤ 2 * k → b ≤ 2 * k → ∑ j, c j ^ a * star (c j) ^ b = 0) :
    OverlapBound (chargeRep (n := n) (q := q) k) (μ.twirl z) (ν.twirl z) η := by
  intro W _ _ ψ hψ
  let lam : Fin m → ChargeReg n q k × W → ℂ := fun j a => c j ^ chP k a.1.1 * star (c j) ^ chP' k a.1.1
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hu (j : Fin m) : c j • (1 : Matrix (Reg n q) (Reg n q) ℂ) ∈ unitaryGroup (Reg n q) ℂ := by
    rw [← hz j]
    exact (z j).2
  have hphase (j : Fin m) (g : UG (Reg n q)) (a : ChargeReg n q k × W) :
      (repExt (chargeRep (n := n) (q := q) k) W (z j * g) *ᵥ ψ) a =
        lam j a * (repExt (chargeRep (n := n) (q := q) k) W g *ᵥ ψ) a :=
    congrFun (repExt_chargeRep_phase ψ (hz j) g) a
  -- the averaged state of a twirled law is block diagonal
  have hX {K : Type} [Fintype K] (κ : FinLaw (UG (Reg n q)) K) :
      (κ.twirl z).amp (fun g => repExt (chargeRep (n := n) (q := q) k) W g *ᵥ ψ) *
        ((κ.twirl z).amp fun g => repExt (chargeRep (n := n) (q := q) k) W g *ᵥ ψ)ᴴ =
      (blockDiagonal' fun Δ => sectorState κ (chargePart ψ Δ)).submatrix blockIdx blockIdx := by
    refine eq_submatrix_blockDiagonal' (Y := fun Δ => PReg n q (chP k Δ) (chP' k Δ))
      (fun Δ y w y' w' => ?_) fun Δ Δ' hne y w y' w' => ?_
    · have hdiag (j : Fin m) : star (lam j (⟨Δ, y'⟩, w')) * lam j (⟨Δ, y⟩, w) = 1 :=
        star_phase_mul_phase (p := chP k Δ) (p' := chP' k Δ) y (hu j)
      have hs : ∑ j, star (lam j (⟨Δ, y'⟩, w')) * lam j (⟨Δ, y⟩, w) = (m : ℂ) := by
        simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [amp_twirl_apply κ z (fun g => repExt (chargeRep (n := n) (q := q) k) W g *ᵥ ψ) lam hphase, hs,
        one_div_mul_cancel hm, one_mul]
      refine Eq.trans ?_ (sectorState_apply κ (chargePart ψ Δ) (y, w) (y', w')).symm
      exact congrArg (fun f : UG (Reg n q) → ℂ => κ.avg f) (funext fun g =>
        congrArg₂ (fun s t : ℂ => s * star t) (repExt_chargeRep_mulVec_apply ψ g Δ (y, w))
          (repExt_chargeRep_mulVec_apply ψ g Δ (y', w')))
    · have hs : ∑ j, star (lam j (⟨Δ', y'⟩, w')) * lam j (⟨Δ, y⟩, w) = 0 := sum_phase_eq_zero hc hne.symm
      rw [amp_twirl_apply κ z (fun g => repExt (chargeRep (n := n) (q := q) k) W g *ᵥ ψ) lam hphase, hs, mul_zero,
        zero_mul]
  have hη : ∑ Δ, η * vecNormSq (chargePart ψ Δ) = η := by
    rw [← Finset.mul_sum, sum_vecNormSq_chargePart, hψ, mul_one]
  exact ovlClose_of_blocks (Y := fun Δ => PReg n q (chP k Δ) (chP' k Δ))
    (η := fun Δ => η * vecNormSq (chargePart ψ Δ)) (hX μ) (hX ν)
    (fun Δ => ovlClose_sectorState_of_unit μ ν (h _ _ (chP_add_chP'_le k Δ) W) (chargePart ψ Δ)) hη

end StrongKDesign

end

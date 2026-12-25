import RqcLean.Haar.Twirl2
import RqcLean.Haar.MatrixIntegral
import RqcLean.Matrix.PartialTrace
import Designs.Weak.Relative.HigherMoments.Merging.RegionDepolariser

/-!
# Depolarising part of a region on one copy

The register holds `t` copies of `n` sites with `q` levels, and a reference `α`. This file bounds the effect of
depolarising a region `R₀` on a single copy `m`, for matrices that are invariant under `U^{⊗t}` for every unitary `U` of
a larger region `R ⊇ R₀`.

## Main results

* `cellAvg_integral`: for a traceless matrix `M` on `B × A`, the Haar average over `V` of the squared norm of the
  partial trace over `B` of `V M Vᴴ` is `|B| (|A|² − 1) / ((|B| |A|)² − 1)` times that of `M`;
* `cellAvg_sum_eq`: the same factor for the blocks of a matrix on `(B × A) × W` that is fixed by some `V ⊗ G` for every
  unitary `V`;
* `hsN_cdep_copy_le`: if `X` is fixed by the twirl of `R` and `cdep ({m} ×ˢ R) X = 0`, then
  `hsN (cdep ({m} ×ˢ R₀) X) ≤ (d² − 1) / (D² − 1) · hsN X` with `D = q ^ |R|`, `d = q ^ (|R| − |R₀|)`.

## Proof idea

`cellAvgE` splits the indices into the cells of `R₀` on copy `m` (`B`), the cells of `R \ R₀` on copy `m` (`A`) and all
others (`W`). In these indices `U^{⊗t} ⊗ 1` is `V ⊗ G`, where `V` runs over all unitaries of `B × A` and `G` acts on
`W`. Conjugation by `G` commutes with the partial trace over `B` and preserves the squared norm. So `X` may be replaced
by its conjugate under `V` alone, and averaged over `V`. The average is the degree-two Haar twirl of each block of `X`,
and the blocks are traceless because `cdep ({m} ×ˢ R) X = 0`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

section Abstract

variable {B A W : Type*} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]

omit [DecidableEq B] [DecidableEq A] in
/-- The conjugate of an entry of `V M Vᴴ` is the transposed entry of `V Mᴴ Vᴴ`. -/
theorem cellAvg_star_cj (V M : Matrix (B × A) (B × A) ℂ) (x y : B × A) :
    star ((V * M * Vᴴ) x y) = (V * Mᴴ * Vᴴ) y x := by
  rw [← Matrix.conjTranspose_apply]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The squared norm of a partial trace, written with entries of `V M Vᴴ ⊗ V Mᴴ Vᴴ`. -/
theorem cellAvg_hsN_tr_eq (V : Rqc.UGι (B × A)) (M : Matrix (B × A) (B × A) ℂ) :
    ((hsN (Rqc.ptraceLeft (Rqc.cjι V M)) : ℝ) : ℂ) =
      ∑ a', ∑ a, ∑ b, ∑ b', (Rqc.cjι V M ⊗ₖ Rqc.cjι V Mᴴ) ((b, a), (b', a')) ((b, a'), (b', a)) := by
  rw [hsN_eq_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  change Rqc.ptraceLeft (Rqc.cjι V M) a a' * star (Rqc.ptraceLeft (Rqc.cjι V M) a a') = _
  simp only [Rqc.ptraceLeft_apply, star_sum, Finset.sum_mul_sum, Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [cellAvg_star_cj]

/-- The contribution of the identity to the Haar average. -/
theorem cellAvg_sum_one :
    ∑ a' : A, ∑ a : A, ∑ b : B, ∑ b' : B,
      (1 : Matrix ((B × A) × (B × A)) ((B × A) × (B × A)) ℂ) ((b, a), (b', a')) ((b, a'), (b', a)) =
      (Fintype.card A : ℂ) * (Fintype.card B : ℂ) ^ 2 := by
  have h : ∀ (a' a : A) (b b' : B),
      (1 : Matrix ((B × A) × (B × A)) ((B × A) × (B × A)) ℂ) ((b, a), (b', a')) ((b, a'), (b', a)) =
        if a' = a then 1 else 0 := by
    intro a' a b b'
    rw [Matrix.one_apply]
    by_cases h : a' = a
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right]
      intro h'
      simp only [Prod.mk.injEq, true_and] at h'
      exact h h'.2
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- The contribution of the swap to the Haar average. -/
theorem cellAvg_sum_swap :
    ∑ a' : A, ∑ a : A, ∑ b : B, ∑ b' : B,
      (Rqc.swapOp : Matrix ((B × A) × (B × A)) ((B × A) × (B × A)) ℂ) ((b, a), (b', a')) ((b, a'), (b', a)) =
      (Fintype.card A : ℂ) ^ 2 * (Fintype.card B : ℂ) := by
  have h : ∀ (a' a : A) (b b' : B),
      (Rqc.swapOp : Matrix ((B × A) × (B × A)) ((B × A) × (B × A)) ℂ) ((b, a), (b', a')) ((b, a'), (b', a)) =
        if b = b' then 1 else 0 := by
    intro a' a b b'
    simp only [Rqc.swapOp, Matrix.of_apply, Prod.mk.injEq, and_true]
    exact if_congr ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩ rfl rfl
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- The contraction factor of the average: `|B| (|A|² − 1) / ((|B| |A|)² − 1)`. -/
def cellAvgC (B A : Type*) [Fintype B] [Fintype A] : ℝ :=
  (Fintype.card B : ℝ) * ((Fintype.card A : ℝ) ^ 2 - 1) / (((Fintype.card B : ℝ) * Fintype.card A) ^ 2 - 1)

/-- The squared norm of the partial trace of `V M Vᴴ` is continuous in `V`. -/
theorem cellAvg_continuous (M : Matrix (B × A) (B × A) ℂ) :
    Continuous fun V : Rqc.UGι (B × A) => hsN (Rqc.ptraceLeft (Rqc.cjι V M)) := by
  simp only [hsN_eq_sum]
  refine continuous_finsetSum _ fun a' _ => continuous_finsetSum _ fun a _ => ?_
  refine (Continuous.norm ?_).pow 2
  exact continuous_finsetSum _ fun b _ => (Rqc.continuous_cjι M).matrix_elem _ _

/-- **Haar average of the squared norm of a partial trace** of a traceless matrix. -/
theorem cellAvg_integral (hd : 2 ≤ Fintype.card (B × A)) {M : Matrix (B × A) (B × A) ℂ} (hM : M.trace = 0) :
    ∫ V : Rqc.UGι (B × A), hsN (Rqc.ptraceLeft (Rqc.cjι V M)) ∂(Rqc.haarι (B × A)) = cellAvgC B A * hsN M := by
  have hN : ((hsN M : ℝ) : ℂ) = (M * Mᴴ).trace := by
    rw [Matrix.trace_mul_comm, hsN]
    exact Complex.ext (Complex.ofReal_re _)
      ((Complex.ofReal_im _).trans (Complex.le_def.1 (posSemidef_conjTranspose_mul_self M).trace_nonneg).2)
  have hC : ((∫ V : Rqc.UGι (B × A), hsN (Rqc.ptraceLeft (Rqc.cjι V M)) ∂(Rqc.haarι (B × A)) : ℝ) : ℂ) =
      ((cellAvgC B A * hsN M : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [cellAvg_hsN_tr_eq]
    have hint : ∀ p q, Integrable (fun V : Rqc.UGι (B × A) => (Rqc.cjι V M ⊗ₖ Rqc.cjι V Mᴴ) p q)
        (Rqc.haarι (B × A)) := fun p q =>
      Rqc.integrable_of_continuous _ ((Rqc.continuous_kron M Mᴴ).matrix_elem p q)
    rw [integral_finsetSum _ fun a' _ => integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun b' _ => hint _ _]
    have hE : ∀ a' : A, ∫ V : Rqc.UGι (B × A), ∑ a : A, ∑ b : B, ∑ b' : B,
        (Rqc.cjι V M ⊗ₖ Rqc.cjι V Mᴴ) ((b, a), (b', a')) ((b, a'), (b', a)) ∂(Rqc.haarι (B × A)) =
        ∑ a : A, ∑ b : B, ∑ b' : B, Rqc.twirl2gι (B × A) M Mᴴ ((b, a), (b', a')) ((b, a'), (b', a)) := by
      intro a'
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun b' _ => hint _ _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ => hint _ _]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ fun b' _ => hint _ _]
      rfl
    simp only [hE]
    rw [Rqc.twirl2gι_eq M Mᴴ hd, hM]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [cellAvg_sum_one, cellAvg_sum_swap, ← hN]
    have hd0 : (Fintype.card (B × A) : ℂ) ≠ 0 := Rqc.natCast_ne_zero_of_two_le hd
    have hd1 : (Fintype.card (B × A) : ℂ) ^ 2 - 1 ≠ 0 := Rqc.natCast_sq_sub_one_ne_zero hd
    rw [Fintype.card_prod, Nat.cast_mul] at hd0 hd1 ⊢
    have hb : (Fintype.card B : ℂ) ≠ 0 := left_ne_zero_of_mul hd0
    have ha : (Fintype.card A : ℂ) ≠ 0 := right_ne_zero_of_mul hd0
    unfold cellAvgC
    push_cast
    field_simp
    ring
  exact_mod_cast hC

/-- The squared Hilbert–Schmidt norm is invariant under conjugation by a unitary. -/
theorem cellAvg_hsN_conj {G : Matrix W W ℂ} (hG : G ∈ unitaryGroup W ℂ) (Y : Matrix W W ℂ) :
    hsN (G * Y * Gᴴ) = hsN Y := by
  have h : (G * Y * Gᴴ)ᴴ * (G * Y * Gᴴ) = G * (Yᴴ * Y) * Gᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc G * (Yᴴ * Gᴴ) * (G * Y * Gᴴ) = G * Yᴴ * (Gᴴ * G) * Y * Gᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hG, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  rw [hsN, h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hG,
    Matrix.one_mul, hsN]

/-- The block of `X` at the pair `(w, w')` of spectator configurations. -/
def cellAvgBlock (X : Matrix ((B × A) × W) ((B × A) × W) ℂ) (w w' : W) : Matrix (B × A) (B × A) ℂ :=
  Matrix.of fun i j => X (i, w) (j, w')

omit [DecidableEq B] [DecidableEq A] [DecidableEq W] in
/-- The squared norm of a matrix is the sum of the squared norms of its blocks. -/
theorem cellAvg_hsN_blocks (X : Matrix ((B × A) × W) ((B × A) × W) ℂ) :
    ∑ w', ∑ w, hsN (cellAvgBlock X w w') = hsN X := by
  simp only [hsN_eq_sum]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type_right]
  rfl

omit [DecidableEq B] [DecidableEq A] in
/-- Conjugation by `V ⊗ 1` conjugates every block by `V`. -/
theorem cellAvg_conj_left (V : Matrix (B × A) (B × A) ℂ) (X : Matrix ((B × A) × W) ((B × A) × W) ℂ)
    (i j : B × A) (w w' : W) :
    ((V ⊗ₖ (1 : Matrix W W ℂ)) * X * (V ⊗ₖ (1 : Matrix W W ℂ))ᴴ) (i, w) (j, w') =
      (V * cellAvgBlock X w w' * Vᴴ) i j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type_right (α₁ := B × A), Matrix.one_apply, cellAvgBlock, Matrix.of_apply]
  rw [Finset.sum_eq_single w']
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single w]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · simp
  · intro k _ hk
    simp [hk.symm]
  · simp

omit [DecidableEq W] in
/-- Conjugation by `1 ⊗ G`, read at fixed indices of `B × A`, is conjugation by `G`. -/
theorem cellAvg_conj_right (G : Matrix W W ℂ) (Y : Matrix ((B × A) × W) ((B × A) × W) ℂ)
    (i j : B × A) (w w' : W) :
    (((1 : Matrix (B × A) (B × A) ℂ) ⊗ₖ G) * Y * ((1 : Matrix (B × A) (B × A) ℂ) ⊗ₖ G)ᴴ) (i, w) (j, w') =
      (G * (Matrix.of fun u u' => Y (i, u) (j, u')) * Gᴴ) w w' := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type (α₁ := B × A), Matrix.one_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · simp
  · intro k _ hk
    simp [hk.symm]
  · simp

/-- For a matrix fixed by `V ⊗ G`, the squared norm of the partial traces of the blocks does not change when every
block is conjugated by `V`. -/
theorem cellAvg_sum_eq_conj {V : Matrix (B × A) (B × A) ℂ} {G : Matrix W W ℂ} (hG : G ∈ unitaryGroup W ℂ)
    {X : Matrix ((B × A) × W) ((B × A) × W) ℂ} (hX : (V ⊗ₖ G) * X * (V ⊗ₖ G)ᴴ = X) :
    ∑ w', ∑ w, hsN (Rqc.ptraceLeft (cellAvgBlock X w w')) =
      ∑ w', ∑ w, hsN (Rqc.ptraceLeft (V * cellAvgBlock X w w' * Vᴴ)) := by
  have hswap : ∀ F : W → W → Matrix A A ℂ,
      ∑ w', ∑ w, hsN (F w w') = ∑ a', ∑ a, hsN (Matrix.of fun w w' => F w w' a a') := by
    intro F
    simp only [hsN_eq_sum, Matrix.of_apply, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1), fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  rw [hswap, hswap]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← cellAvg_hsN_conj hG (Matrix.of fun w w' => Rqc.ptraceLeft (V * cellAvgBlock X w w' * Vᴴ) a a')]
  congr 1
  have h1 : V ⊗ₖ G = ((1 : Matrix (B × A) (B × A) ℂ) ⊗ₖ G) * (V ⊗ₖ (1 : Matrix W W ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have h2 : ∀ b, (Matrix.of fun w w' => X ((b, a), w) ((b, a'), w')) =
      G * (Matrix.of fun w w' => (V * cellAvgBlock X w w' * Vᴴ) (b, a) (b, a')) * Gᴴ := by
    intro b
    ext w w'
    have h3 : (((1 : Matrix (B × A) (B × A) ℂ) ⊗ₖ G) * ((V ⊗ₖ (1 : Matrix W W ℂ)) * X *
        (V ⊗ₖ (1 : Matrix W W ℂ))ᴴ) * ((1 : Matrix (B × A) (B × A) ℂ) ⊗ₖ G)ᴴ) = X := by
      rw [h1] at hX
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hX
    conv_lhs => rw [← h3]
    rw [Matrix.of_apply, cellAvg_conj_right]
    simp only [cellAvg_conj_left]
  have h4 : (Matrix.of fun w w' => Rqc.ptraceLeft (V * cellAvgBlock X w w' * Vᴴ) a a') =
      ∑ b, Matrix.of fun w w' => (V * cellAvgBlock X w w' * Vᴴ) (b, a) (b, a') := by
    ext w w'
    rw [Matrix.sum_apply]
    rfl
  rw [h4, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_congr rfl fun b _ => h2 b]
  ext w w'
  rw [Matrix.sum_apply]
  rfl

/-- **Contraction of the partial trace on traceless blocks.** If for every unitary `V` on `B × A` the matrix `X` is
fixed by some `V ⊗ G`, and all blocks of `X` are traceless, then the partial traces of the blocks have total squared
norm `|B| (|A|² − 1) / ((|B| |A|)² − 1)` times that of `X`. -/
theorem cellAvg_sum_eq (hd : 2 ≤ Fintype.card (B × A)) {X : Matrix ((B × A) × W) ((B × A) × W) ℂ}
    (htr : ∀ w w', (cellAvgBlock X w w').trace = 0)
    (hinv : ∀ V : Rqc.UGι (B × A), ∃ G ∈ unitaryGroup W ℂ,
      ((V : Matrix (B × A) (B × A) ℂ) ⊗ₖ G) * X * ((V : Matrix (B × A) (B × A) ℂ) ⊗ₖ G)ᴴ = X) :
    ∑ w', ∑ w, hsN (Rqc.ptraceLeft (cellAvgBlock X w w')) = cellAvgC B A * hsN X := by
  have h1 : ∀ V : Rqc.UGι (B × A), ∑ w', ∑ w, hsN (Rqc.ptraceLeft (cellAvgBlock X w w')) =
      ∑ w', ∑ w, hsN (Rqc.ptraceLeft (Rqc.cjι V (cellAvgBlock X w w'))) := fun V => by
    obtain ⟨G, hG, hV⟩ := hinv V
    exact cellAvg_sum_eq_conj hG hV
  have hint : ∀ w w', Integrable (fun V : Rqc.UGι (B × A) => hsN (Rqc.ptraceLeft (Rqc.cjι V (cellAvgBlock X w w'))))
      (Rqc.haarι (B × A)) := fun w w' => Rqc.integrable_of_continuous _ (cellAvg_continuous _)
  calc ∑ w', ∑ w, hsN (Rqc.ptraceLeft (cellAvgBlock X w w'))
      = ∫ _V : Rqc.UGι (B × A), ∑ w', ∑ w, hsN (Rqc.ptraceLeft (cellAvgBlock X w w')) ∂(Rqc.haarι (B × A)) := by
        rw [integral_const, probReal_univ, one_smul]
    _ = ∫ V : Rqc.UGι (B × A), ∑ w', ∑ w, hsN (Rqc.ptraceLeft (Rqc.cjι V (cellAvgBlock X w w')))
          ∂(Rqc.haarι (B × A)) := by simp only [← h1]
    _ = ∑ w', ∑ w, cellAvgC B A * hsN (cellAvgBlock X w w') := by
        rw [integral_finsetSum _ fun w' _ => integrable_finsetSum _ fun w _ => hint w w']
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [integral_finsetSum _ fun w _ => hint w w']
        exact Finset.sum_congr rfl fun w _ => cellAvg_integral hd (htr w w')
    _ = cellAvgC B A * hsN X := by
        simp only [← Finset.mul_sum]
        rw [cellAvg_hsN_blocks]

/-- The average over all configurations of `Z` of a function of the values on the image of an injective map
`Y → Z` is its average over the configurations of `Y`. -/
theorem cellAvg_average {Z Y F : Type*} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y] [Fintype F]
    [Nonempty F] {j : Y → Z} (hj : Function.Injective j) (g : (Y → F) → ℂ) :
    ((Fintype.card (Z → F) : ℂ))⁻¹ * ∑ c : Z → F, g (fun y => c (j y)) =
      ((Fintype.card (Y → F) : ℂ))⁻¹ * ∑ d, g d := by
  classical
  let e : (Z → F) ≃ (Y → F) × ({z // z ∉ Set.range j} → F) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range j) fun _ => F).trans
      (Equiv.prodCongr ((Equiv.ofInjective j hj).arrowCongr (Equiv.refl F)).symm (Equiv.refl _))
  have h1 : ∑ c : Z → F, g (fun y => c (j y)) = ∑ p : (Y → F) × ({z // z ∉ Set.range j} → F), g p.1 :=
    Fintype.sum_equiv e _ _ fun c => rfl
  have h2 : (Fintype.card (Z → F) : ℂ) = Fintype.card (Y → F) * Fintype.card ({z // z ∉ Set.range j} → F) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  have h3 : (Fintype.card ({z // z ∉ Set.range j} → F) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [h1, h2, Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ h3]

omit [DecidableEq A] [DecidableEq W] in
/-- If the entries of `Y` are `|B|⁻¹` times the partial traces of the blocks of `X` on the diagonal of `B` and `0` off
it, then `hsN Y` is `|B|⁻¹` times the total squared norm of the partial traces. -/
theorem cellAvg_hsN_dep {X Y : Matrix ((B × A) × W) ((B × A) × W) ℂ}
    (hY : ∀ b a w b' a' w', Y ((b, a), w) ((b', a'), w') =
      if b = b' then (Fintype.card B : ℂ)⁻¹ * Rqc.ptraceLeft (cellAvgBlock X w w') a a' else 0) :
    hsN Y = (Fintype.card B : ℝ)⁻¹ * ∑ w', ∑ w, hsN (Rqc.ptraceLeft (cellAvgBlock X w w')) := by
  rw [← cellAvg_hsN_blocks, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hsN_eq_sum, hsN_eq_sum, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.mul_sum]
  have h : ∀ b' : B, ∑ j : B × A, ‖cellAvgBlock Y w w' j (b', a')‖ ^ 2 =
      ∑ a, ((Fintype.card B : ℝ)⁻¹) ^ 2 * ‖Rqc.ptraceLeft (cellAvgBlock X w w') a a'‖ ^ 2 := by
    intro b'
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b']
    · rw [cellAvgBlock, Matrix.of_apply, hY, ite_eq_left rfl, norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
    · intro b _ hb
      rw [cellAvgBlock, Matrix.of_apply, hY, ite_eq_right hb, norm_zero, zero_pow two_ne_zero]
    · simp
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases eq_or_ne (Fintype.card B : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp

omit [DecidableEq B] [DecidableEq A] in
/-- If `V ⊗ G` and `V` are unitary, so is `G`. -/
theorem cellAvg_unitary_right {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : Matrix ι ι ℂ}
    {G : Matrix W W ℂ} (hV : V ∈ unitaryGroup ι ℂ) (h : V ⊗ₖ G ∈ unitaryGroup (ι × W) ℂ) :
    G ∈ unitaryGroup W ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_mul_conjTranspose] at h ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hV] at h
  obtain ⟨i⟩ := ‹Nonempty ι›
  ext w w'
  have h' := congrFun (congrFun h (i, w)) (i, w')
  simpa [Matrix.one_apply] using h'

end Abstract

section Site

open StrongDesign

variable {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The configurations of all cells other than those of the region `R` on copy `m`, with the reference. -/
abbrev CellAvgRest (n q t : ℕ) (α : Type*) (R : Finset (Fin n)) (m : Fin t) :=
  (({m' : Fin t // m' ≠ m} → Reg n q) × (↥Rᶜ → Fin q)) × ((Fin 0 → Reg n q) × α)

/-- Equality of configurations of the remaining cells is decidable. -/
instance instDecidableEqCellAvgRest (R : Finset (Fin n)) (m : Fin t) : DecidableEq (CellAvgRest n q t α R m) :=
  @instDecidableEqProd _ _ inferInstance inferInstance

variable {t α}

/-- The configuration of one copy with values `p.1` on `R₀`, `p.2` on `R \ R₀` and `g` off `R`. -/
def cellAvgGlue {R R₀ : Finset (Fin n)} (p : (↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) (g : ↥Rᶜ → Fin q) : Reg n q :=
  fun i => if h : i ∈ R₀ then p.1 ⟨i, h⟩ else if h' : i ∈ R then p.2 ⟨i, Finset.mem_sdiff.2 ⟨h', h⟩⟩ else
    g ⟨i, Finset.mem_compl.2 h'⟩

/-- On `R₀` the glued configuration has the values `p.1`. -/
theorem cellAvgGlue_left {R R₀ : Finset (Fin n)} (p : (↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) (g : ↥Rᶜ → Fin q)
    (s : ↥R₀) : cellAvgGlue p g s = p.1 s := by
  simp [cellAvgGlue, s.2]

/-- On `R \ R₀` the glued configuration has the values `p.2`. -/
theorem cellAvgGlue_right {R R₀ : Finset (Fin n)} (p : (↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) (g : ↥Rᶜ → Fin q)
    (s : ↥(R \ R₀)) : cellAvgGlue p g s = p.2 s := by
  have h := Finset.mem_sdiff.1 s.2
  simp [cellAvgGlue, h.1, h.2]

/-- Off `R` the glued configuration has the values `g`. -/
theorem cellAvgGlue_off {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (p : (↥R₀ → Fin q) × (↥(R \ R₀) → Fin q))
    (g : ↥Rᶜ → Fin q) (s : ↥Rᶜ) : cellAvgGlue p g s = g s := by
  have h1 := Finset.mem_compl.1 s.2
  have h2 : (s : Fin n) ∉ R₀ := fun h2 => h1 (h h2)
  simp [cellAvgGlue, h1, h2]

/-- The register, split into the cells of `R₀` on copy `m`, the cells of `R \ R₀` on copy `m`, and the rest. -/
def cellAvgE {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (m : Fin t) : PReg n q t 0 × α ≃
    ((↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) × CellAvgRest n q t α R m where
  toFun x := ((fun s => x.1.1 m s, fun s => x.1.1 m s), ((fun m' => x.1.1 m', fun s => x.1.1 m s), (x.1.2, x.2)))
  invFun y := ((fun m' => if h' : m' = m then cellAvgGlue y.1 y.2.1.2 else y.2.1.1 ⟨m', h'⟩, y.2.2.1), y.2.2.2)
  left_inv x := by
    refine Prod.ext (Prod.ext (funext fun m' => ?_) rfl) rfl
    by_cases h' : m' = m
    · subst h'
      funext i
      simp [cellAvgGlue]
    · simp only [h', dite_false]
  right_inv y := by
    refine Prod.ext (Prod.ext (funext fun s => ?_) (funext fun s => ?_))
      (Prod.ext (Prod.ext (funext fun m' => ?_) (funext fun s => ?_)) rfl)
    · simp only [dite_true, cellAvgGlue_left]
    · simp only [dite_true, cellAvgGlue_right]
    · simp only [m'.2, dite_false]
    · simp only [dite_true, cellAvgGlue_off h]

omit [Fintype α] [DecidableEq α] in
/-- Copy `m` of the configuration with split indices `y` is glued from the three parts of `y` that belong to it. -/
theorem cellAvgE_symm_self {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (m : Fin t)
    (y : ((↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) × CellAvgRest n q t α R m) :
    ((cellAvgE (α := α) h m).symm y).1.1 m = cellAvgGlue y.1 y.2.1.2 := by
  simp [cellAvgE]

omit [Fintype α] [DecidableEq α] in
/-- The other copies of the configuration with split indices `y` are read off from `y`. -/
theorem cellAvgE_symm_ne {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (m : Fin t)
    (y : ((↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) × CellAvgRest n q t α R m) (m' : {m' : Fin t // m' ≠ m}) :
    ((cellAvgE (α := α) h m).symm y).1.1 m' = y.2.1.1 m' := by
  simp [cellAvgE, m'.2]

omit [Fintype α] [DecidableEq α] in
/-- The entries of `cdep Q X`. -/
theorem cellAvg_cdep_apply (Q : Finset (Fin t × Fin n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)
    (x y : PReg n q t 0 × α) :
    cdep t α Q X x y = if ∀ z ∈ Q, x.1.1 z.1 z.2 = y.1.1 z.1 z.2 then
      ((Fintype.card (Fin t × Fin n → Fin q) : ℂ))⁻¹ * ∑ c : Fin t × Fin n → Fin q,
        X ((cellE t α).symm (Q.piecewise c (cellE t α x).1, (cellE t α x).2))
          ((cellE t α).symm (Q.piecewise c (cellE t α y).1, (cellE t α y).2)) else 0 :=
  rfl

omit [Fintype α] [DecidableEq α] in
/-- Overwriting the cells of `R₀` on copy `m`, in the split indices. -/
theorem cellAvg_piecewise_left {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (m : Fin t) (c : Fin t × Fin n → Fin q)
    (b : ↥R₀ → Fin q) (a : ↥(R \ R₀) → Fin q) (w : CellAvgRest n q t α R m) :
    (cellE t α).symm (({m} ×ˢ R₀).piecewise c (cellE t α ((cellAvgE h m).symm ((b, a), w))).1,
      (cellE t α ((cellAvgE h m).symm ((b, a), w))).2) = (cellAvgE h m).symm ((fun s => c (m, s), a), w) := by
  refine Prod.ext (Prod.ext (funext fun m' => funext fun i => ?_) rfl) rfl
  by_cases hm : m' = m
  · subst hm
    by_cases hi : i ∈ R₀ <;> simp [cellE, Finset.piecewise, cellAvgE, cellAvgGlue, hi]
  · simp [cellE, Finset.piecewise, cellAvgE, hm, Ne.symm hm]

omit [Fintype α] [DecidableEq α] in
/-- Overwriting the cells of `R` on copy `m`, in the split indices. -/
theorem cellAvg_piecewise_all {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (m : Fin t) (c : Fin t × Fin n → Fin q)
    (p : (↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) (w : CellAvgRest n q t α R m) :
    (cellE t α).symm (({m} ×ˢ R).piecewise c (cellE t α ((cellAvgE h m).symm (p, w))).1,
      (cellE t α ((cellAvgE h m).symm (p, w))).2) =
      (cellAvgE h m).symm ((fun s => c (m, s), fun s => c (m, s)), w) := by
  refine Prod.ext (Prod.ext (funext fun m' => funext fun i => ?_) rfl) rfl
  by_cases hm : m' = m
  · subst hm
    by_cases hi : i ∈ R₀
    · simp [cellE, Finset.piecewise, cellAvgE, cellAvgGlue, hi, h hi]
    · by_cases hi' : i ∈ R <;> simp [cellE, Finset.piecewise, cellAvgE, cellAvgGlue, hi, hi']
  · simp [cellE, Finset.piecewise, cellAvgE, hm, Ne.symm hm]

/-- `X` with its indices split by `cellAvgE`. -/
def cellAvgSplit {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (m : Fin t)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    Matrix (((↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) × CellAvgRest n q t α R m)
      (((↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) × CellAvgRest n q t α R m) ℂ :=
  X.submatrix (cellAvgE h m).symm (cellAvgE h m).symm

omit [DecidableEq α] in
/-- Splitting the indices preserves the squared norm. -/
theorem cellAvg_hsN_split {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (m : Fin t)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : hsN (cellAvgSplit h m X) = hsN X := by
  rw [hsN_eq_sum, hsN_eq_sum, ← Equiv.sum_comp (cellAvgE h m).symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (cellAvgE h m).symm]
  rfl

omit [DecidableEq α] in
/-- Splitting the indices is compatible with products. -/
theorem cellAvg_split_mul {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (m : Fin t)
    (X Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    cellAvgSplit h m X * cellAvgSplit h m Y = cellAvgSplit h m (X * Y) :=
  Matrix.submatrix_mul_equiv X Y _ (cellAvgE h m).symm _

omit [Fintype α] [DecidableEq α] in
/-- The entries of `cdep ({m} ×ˢ R₀) X` in the split indices. -/
theorem cellAvg_split_cdep [Nonempty (Fin q)] {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (m : Fin t)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (b : ↥R₀ → Fin q) (a : ↥(R \ R₀) → Fin q)
    (w : CellAvgRest n q t α R m) (b' : ↥R₀ → Fin q) (a' : ↥(R \ R₀) → Fin q) (w' : CellAvgRest n q t α R m) :
    cellAvgSplit h m (cdep t α ({m} ×ˢ R₀) X) ((b, a), w) ((b', a'), w') =
      if b = b' then (Fintype.card (↥R₀ → Fin q) : ℂ)⁻¹ *
        Rqc.ptraceLeft (cellAvgBlock (cellAvgSplit h m X) w w') a a' else 0 := by
  rw [cellAvgSplit, Matrix.submatrix_apply, cellAvg_cdep_apply]
  refine if_congr ?_ ?_ rfl
  · constructor
    · intro H
      funext s
      have hs := H (m, s) (Finset.mem_product.2 ⟨Finset.mem_singleton_self m, s.2⟩)
      simpa only [cellAvgE_symm_self, cellAvgGlue_left] using hs
    · rintro rfl ⟨m', i⟩ hz
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hz
      obtain rfl := Finset.mem_singleton.1 h1
      simp only [cellAvgE_symm_self]
      exact (cellAvgGlue_left (b, a) _ ⟨i, h2⟩).trans (cellAvgGlue_left (b, a') _ ⟨i, h2⟩).symm
  · simp only [cellAvg_piecewise_left]
    exact cellAvg_average (j := fun s : ↥R₀ => (m, (s : Fin n)))
      (fun s s' hs => Subtype.ext (Prod.ext_iff.1 hs).2)
      (fun d => X ((cellAvgE h m).symm ((d, a), w)) ((cellAvgE h m).symm ((d, a'), w')))

omit [Fintype α] [DecidableEq α] in
/-- The blocks of `X` are traceless if the depolariser of `R` on copy `m` kills `X`. -/
theorem cellAvg_trace_block [Nonempty (Fin q)] {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (m : Fin t)
    {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (h0 : cdep t α ({m} ×ˢ R) X = 0)
    (w w' : CellAvgRest n q t α R m) : (cellAvgBlock (cellAvgSplit h m X) w w').trace = 0 := by
  obtain ⟨p⟩ : Nonempty ((↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) := inferInstance
  have h1 := congrFun (congrFun h0 ((cellAvgE h m).symm (p, w))) ((cellAvgE h m).symm (p, w'))
  rw [cellAvg_cdep_apply, ite_eq_left] at h1
  · simp only [cellAvg_piecewise_all] at h1
    let j : ↥R₀ ⊕ ↥(R \ R₀) → Fin t × Fin n := Sum.elim (fun s => (m, s)) (fun s => (m, s))
    have hj : Function.Injective j := by
      rintro (s | s) (s' | s') hs
      · exact congrArg Sum.inl (Subtype.ext (Prod.ext_iff.1 hs).2)
      · have h2 : (s : Fin n) = s' := (Prod.ext_iff.1 hs).2
        exact absurd (h2 ▸ s.2) (Finset.mem_sdiff.1 s'.2).2
      · have h2 : (s : Fin n) = s' := (Prod.ext_iff.1 hs).2
        exact absurd (h2 ▸ s'.2) (Finset.mem_sdiff.1 s.2).2
      · exact congrArg Sum.inr (Subtype.ext (Prod.ext_iff.1 hs).2)
    have h2 := cellAvg_average (F := Fin q) hj fun d =>
      X ((cellAvgE h m).symm ((fun s => d (Sum.inl s), fun s => d (Sum.inr s)), w))
        ((cellAvgE h m).symm ((fun s => d (Sum.inl s), fun s => d (Sum.inr s)), w'))
    have h3 := h2.symm.trans h1
    rw [Matrix.zero_apply, mul_eq_zero] at h3
    have h4 := h3.resolve_left (inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    rw [← h4]
    exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (↥R₀) (↥(R \ R₀)) (Fin q)) _ _ fun d => rfl).symm
  · rintro ⟨m', i⟩ hz
    obtain ⟨h2, h3⟩ := Finset.mem_product.1 hz
    obtain rfl := Finset.mem_singleton.1 h2
    simp only [cellAvgE_symm_self]
    by_cases hi : i ∈ R₀
    · exact (cellAvgGlue_left _ _ ⟨i, hi⟩).trans (cellAvgGlue_left _ _ ⟨i, hi⟩).symm
    · exact (cellAvgGlue_right _ _ ⟨i, Finset.mem_sdiff.2 ⟨h3, hi⟩⟩).trans
        (cellAvgGlue_right _ _ ⟨i, Finset.mem_sdiff.2 ⟨h3, hi⟩⟩).symm

/-- Configurations of `R` as pairs of configurations of `R₀` and `R \ R₀`. -/
def cellAvgRegion {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) :
    (↥R₀ → Fin q) × (↥(R \ R₀) → Fin q) ≃ (↥R → Fin q) where
  toFun p i := if h' : (i : Fin n) ∈ R₀ then p.1 ⟨i, h'⟩ else p.2 ⟨i, Finset.mem_sdiff.2 ⟨i.2, h'⟩⟩
  invFun r := (fun s => r ⟨s, h s.2⟩, fun s => r ⟨s, (Finset.mem_sdiff.1 s.2).1⟩)
  left_inv p := by
    refine Prod.ext (funext fun s => ?_) (funext fun s => ?_)
    · simp [s.2]
    · simp [(Finset.mem_sdiff.1 s.2).2]
  right_inv r := by
    funext i
    show (if h' : (i : Fin n) ∈ R₀ then r ⟨i, _⟩ else r ⟨i, _⟩) = r i
    split_ifs <;> rfl

/-- The restriction of the glued configuration to `R` consists of the parts on `R₀` and `R \ R₀`. -/
theorem cellAvg_restrict_glue {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R)
    (p : (↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) (g : ↥Rᶜ → Fin q) :
    restrictB R (cellAvgGlue p g) = cellAvgRegion h p := by
  funext i
  simp [restrictB, cellAvgGlue, cellAvgRegion]

/-- The factor of `U^{⊗t} ⊗ 1` on everything except the cells of `R` on copy `m`. -/
def cellAvgG (R : Finset (Fin n)) (m : Fin t) (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) :
    Matrix (CellAvgRest n q t α R m) (CellAvgRest n q t α R m) ℂ :=
  Matrix.of fun w w' => (if w.1.2 = w'.1.2 then 1 else 0) *
    (∏ m' : {m' : Fin t // m' ≠ m}, embedRegion R u (w.1.1 m') (w'.1.1 m')) * (1 : Matrix α α ℂ) w.2.2 w'.2.2

/-- The entries of a unitary of the region `R`, in terms of `R₀`, `R \ R₀` and the sites off `R`. -/
theorem cellAvg_embed_glue {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R)
    (V : Matrix ((↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) ((↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) ℂ)
    (p p' : (↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) (g g' : ↥Rᶜ → Fin q) :
    embedRegion R (V.submatrix (cellAvgRegion h).symm (cellAvgRegion h).symm) (cellAvgGlue p g) (cellAvgGlue p' g') =
      V p p' * if g = g' then 1 else 0 := by
  have hiff : AgreeOff R (cellAvgGlue p g) (cellAvgGlue p' g') ↔ g = g' := by
    refine ⟨fun H => funext fun s => ?_, fun H k hk => ?_⟩
    · have := H s (Finset.mem_compl.1 s.2)
      rwa [cellAvgGlue_off h, cellAvgGlue_off h] at this
    · subst H
      exact (cellAvgGlue_off h p g ⟨k, Finset.mem_compl.2 hk⟩).trans
        (cellAvgGlue_off h p' g ⟨k, Finset.mem_compl.2 hk⟩).symm
  rw [embedRegion, Matrix.of_apply, cellAvg_restrict_glue h, cellAvg_restrict_glue h, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero]
  exact if_congr hiff rfl rfl

omit [Fintype α] in
/-- In the split indices, `U^{⊗t} ⊗ 1` for a unitary of the region `R` is a tensor product `V ⊗ G`. -/
theorem cellAvg_split_rep {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (m : Fin t)
    (V : Matrix ((↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) ((↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) ℂ) :
    cellAvgSplit (α := α) h m
      (parRep t 0 (embedRegion R (V.submatrix (cellAvgRegion h).symm (cellAvgRegion h).symm)) ⊗ₖ
        (1 : Matrix α α ℂ)) =
      V ⊗ₖ cellAvgG R m (V.submatrix (cellAvgRegion h).symm (cellAvgRegion h).symm) := by
  ext ⟨p, w⟩ ⟨p', w'⟩
  rw [cellAvgSplit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, parRep,
    Matrix.of_apply, Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty, mul_one,
    Fintype.prod_eq_mul_prod_subtype_ne _ m, cellAvgE_symm_self, cellAvgE_symm_self, cellAvg_embed_glue]
  simp only [cellAvgE_symm_ne]
  simp only [cellAvgG, Matrix.of_apply, mul_assoc]
  rfl

/-- A unitary on pairs of configurations of `R₀` and `R \ R₀` as a unitary of the region `R`. -/
def cellAvgU {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (V : UG ((↥R₀ → Fin q) × (↥(R \ R₀) → Fin q))) :
    UG (↥R → Fin q) :=
  ⟨Matrix.reindex (cellAvgRegion h) (cellAvgRegion h) V.1, Rqc.reindex_mem_unitary (cellAvgRegion h) V.2⟩

/-- A matrix fixed by the twirl of `R` is fixed by conjugation with `U^{⊗t} ⊗ 1` for every unitary of `R`. -/
theorem cellAvg_conj_rep {R : Finset (Fin n)} {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hX : regionCE t 0 α R X = X) (u : UG (↥R → Fin q)) :
    (parRepA t 0 α (regionRep R u)).1 * X * (parRepA t 0 α (regionRep R u)).1ᴴ = X := by
  have hc : (parRepA t 0 α (regionRep R u)).1 * regionCE t 0 α R X =
      regionCE t 0 α R X * (parRepA t 0 α (regionRep R u)).1 :=
    Rqc.inRepCommutant_groupTwirl (haar (↥R → Fin q)) ((parRepA t 0 α).comp (regionRep R)) X u
  rw [hX] at hc
  rw [hc, Matrix.mul_assoc, Rqc.mul_conjTranspose_self_of_mem_unitaryGroup (parRepA t 0 α (regionRep R u)).2,
    Matrix.mul_one]

/-- A matrix fixed by the twirl of `R` is fixed, in the split indices, by some `V ⊗ G` for every unitary `V`. -/
theorem cellAvg_split_inv [Nonempty (Fin q)] {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (m : Fin t)
    {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hX : regionCE t 0 α R X = X)
    (V : UG ((↥R₀ → Fin q) × (↥(R \ R₀) → Fin q))) :
    ∃ G ∈ unitaryGroup (CellAvgRest n q t α R m) ℂ,
      (V.1 ⊗ₖ G) * cellAvgSplit h m X * (V.1 ⊗ₖ G)ᴴ = cellAvgSplit h m X := by
  have hs : cellAvgSplit h m (parRepA t 0 α (regionRep R (cellAvgU h V))).1 =
      V.1 ⊗ₖ cellAvgG R m (cellAvgU h V).1 := cellAvg_split_rep h m V.1
  refine ⟨cellAvgG R m (cellAvgU h V).1, ?_, ?_⟩
  · refine cellAvg_unitary_right V.2 ?_
    rw [← hs]
    exact Rqc.reindex_mem_unitary (cellAvgE h m) (parRepA t 0 α (regionRep R (cellAvgU h V))).2
  · have hconj : (cellAvgSplit h m (parRepA t 0 α (regionRep R (cellAvgU h V))).1)ᴴ =
        cellAvgSplit h m (parRepA t 0 α (regionRep R (cellAvgU h V))).1ᴴ := rfl
    rw [← hs, hconj, cellAvg_split_mul, cellAvg_split_mul, cellAvg_conj_rep hX]

variable (t α)

/-- **One copy of a region.** Let `X` be fixed by the twirl of the region `R`, and let its average over the cells of `R`
on copy `m` vanish. Depolarising the smaller region `R₀` on copy `m` multiplies the squared norm of `X` by at most
`(d² − 1) / (D² − 1)`, where `D = q ^ |R|` and `d = q ^ (|R| − |R₀|)`. -/
theorem hsN_cdep_copy_le (hq : 2 ≤ q) {R R₀ : Finset (Fin n)} (h : R₀ ⊆ R) (h₀ : R₀.Nonempty) (m : Fin t)
    {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hX : regionCE t 0 α R X = X) (h0 : cdep t α ({m} ×ˢ R) X = 0) :
    hsN (cdep t α ({m} ×ˢ R₀) X) ≤
      ((q : ℝ) ^ (2 * (R.card - R₀.card)) - 1) / ((q : ℝ) ^ (2 * R.card) - 1) * hsN X := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hB : Fintype.card (↥R₀ → Fin q) = q ^ R₀.card := by simp
  have hA : Fintype.card (↥(R \ R₀) → Fin q) = q ^ (R.card - R₀.card) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset h]
  have hD : q ^ R₀.card * q ^ (R.card - R₀.card) = q ^ R.card := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.card_le_card h)]
  have hd : 2 ≤ Fintype.card ((↥R₀ → Fin q) × (↥(R \ R₀) → Fin q)) := by
    rw [Fintype.card_prod, hB, hA, hD]
    exact hq.trans (Nat.le_self_pow (Finset.card_pos.2 (h₀.mono h)).ne' q)
  rw [← cellAvg_hsN_split h m (cdep t α ({m} ×ˢ R₀) X), cellAvg_hsN_dep (cellAvg_split_cdep h m X),
    cellAvg_sum_eq hd (cellAvg_trace_block h m h0) (cellAvg_split_inv h m hX), cellAvg_hsN_split, ← mul_assoc]
  refine le_of_eq (congrArg (· * hsN X) ?_)
  have hD' : (q : ℝ) ^ R₀.card * (q : ℝ) ^ (R.card - R₀.card) = (q : ℝ) ^ R.card := by exact_mod_cast hD
  have hb : (q : ℝ) ^ R₀.card ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  rw [cellAvgC, hB, hA, Nat.cast_pow, Nat.cast_pow, hD', mul_div_assoc, inv_mul_cancel_left₀ hb, ← pow_mul, ← pow_mul,
    Nat.mul_comm _ 2, Nat.mul_comm _ 2]

end Site

end StrongKDesign

end

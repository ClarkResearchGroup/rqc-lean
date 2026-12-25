import RqcLean.Entropy.Pinching.PatternOp
import RqcLean.Matrix.HilbertSchmidt.ConditionalExpectation

/-!
# The effect of a pattern filter on a second family of projections

Let `P x`, `P' x` (`x : Fin n`) be two families of commuting projections and let `Y` be a matrix whose weights on the
regions of `P'` decay: `‖∏_{x ∈ B} P'_x · Y‖ ≤ C a^|B|` in the Hilbert–Schmidt norm. A filter `patOp P g` is a function
of the pattern of `P`. If the iterated differences of `g` are small, the filter keeps the decay, at a slightly larger
rate.

## Main results

* `hsN_patOp_mul`: `‖patOp P g · Y‖² = Σ_S g(S)² ‖patProj P S · Y‖²`; `sum_hsN_patProj_mul`: for `g = 1` this is
  `‖Y‖²`; `hsN_regProd_mul_patOp_mul`: the same for `P` itself, restricted to the patterns that are `true` on `A`;
  `hsNorm_patOp_mul_le`: `|g| ≤ M` gives `‖patOp P g · Y‖ ≤ M ‖Y‖`.
* **`hsNorm_regProd_mul_patOp_le`**: if `P x` and `P' y` commute for `x ≠ y`, `P x · P' x · P x = b² P x`, the
  weights of `Y` are at most `C a^|B|` for `B ⊆ A`, and `|bitDiff U g| ≤ M (2 s)^|U|` for `U ⊆ A`, then
  `‖∏_{x ∈ A} P'_x · patOp P g · Y‖ ≤ M C (a + 2 s b)^|A|`. Proof: induction on `A`; for `x ∈ A` write
  `g = g|_{x = false} + 1_{x = true} · Δ_x g`. The first part commutes with `P' x`; in the second part
  `‖P' x · P x · Z‖ ≤ b ‖Z‖`.
* `hsNorm_regProd_mul_bitSmooth_le`: the case `g = bitSmooth p s g₀` with `0 ≤ g₀ ≤ 1` (`M = 1`).
-/

open Matrix Rqc

noncomputable section

namespace StrongKDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
local notation "Mat" => Matrix ι ι ℂ

/-! ## Norms of functions of the pattern -/

omit [DecidableEq ι] in
/-- `‖Q Y‖² = re tr(Yᴴ Q Y)` for an orthogonal projection `Q`. -/
theorem hsN_proj_mul {Q : Mat} (hh : Qᴴ = Q) (hi : Q * Q = Q) (Y : Mat) : hsN (Q * Y) = (Yᴴ * (Q * Y)).trace.re := by
  rw [hsN, conjTranspose_mul, hh, Matrix.mul_assoc, ← Matrix.mul_assoc Q Q Y, hi]

/-- `‖patOp P g · Y‖² = Σ_S g(S)² ‖Π_S Y‖²`. -/
theorem hsN_patOp_mul {P : Fin n → Mat} (hP : IsProjFamily P) (g : (Fin n → Bool) → ℝ) (Y : Mat) :
    hsN (patOp P g * Y) = ∑ S, g S ^ 2 * hsN (patProj P S * Y) := by
  have h : (patOp P g * Y)ᴴ * (patOp P g * Y) =
      ∑ S, ((g S ^ 2 : ℝ) : ℂ) • (Yᴴ * (patProj P S * Y)) := by
    rw [conjTranspose_mul, hP.conjTranspose_patOp, Matrix.mul_assoc, ← Matrix.mul_assoc (patOp P g),
      hP.patOp_mul_patOp, patOp, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, sq]
  rw [hsN, h, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    hsN_proj_mul (hP.conjTranspose_patProj S) (hP.patProj_mul_self S)]

/-- The weights of the patterns sum to `‖Y‖²`. -/
theorem sum_hsN_patProj_mul {P : Fin n → Mat} (hP : IsProjFamily P) (Y : Mat) :
    ∑ S, hsN (patProj P S * Y) = hsN Y := by
  have h := hsN_patOp_mul hP (fun _ => 1) Y
  rw [patOp_one, Matrix.one_mul] at h
  rw [h]
  exact Finset.sum_congr rfl fun S _ => by rw [one_pow, one_mul]

/-- The weight of `P` itself after a filter: only the patterns that are `true` on `A` contribute. -/
theorem hsN_regProd_mul_patOp_mul {P : Fin n → Mat} (hP : IsProjFamily P) (A : Finset (Fin n))
    (g : (Fin n → Bool) → ℝ) (Y : Mat) :
    hsN (regProd P A * (patOp P g * Y)) =
      ∑ S, if ∀ x ∈ A, S x = true then g S ^ 2 * hsN (patProj P S * Y) else 0 := by
  rw [← Matrix.mul_assoc, regProd, hP.patOp_mul_patOp, hsN_patOp_mul hP]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs
  · rw [one_mul]
  · rw [zero_mul, zero_pow two_ne_zero, zero_mul]

theorem hsNorm_patOp_mul_le {P : Fin n → Mat} (hP : IsProjFamily P) {g : (Fin n → Bool) → ℝ} {M : ℝ}
    (hg : ∀ S, |g S| ≤ M) (Y : Mat) : hsNorm (patOp P g * Y) ≤ M * hsNorm Y := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg fun _ => false)
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hM (hsNorm_nonneg Y), ?_⟩
  rw [hsN_patOp_mul hP, mul_pow, hsNorm_sq, ← sum_hsN_patProj_mul hP Y, Finset.mul_sum]
  exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (sq_le_sq.2 ((hg S).trans (le_abs_self M)))
    (hsN_nonneg _)

/-- `‖Q' Q Z‖ ≤ b ‖Z‖` for projections with `Q Q' Q = b² Q`. -/
theorem hsNorm_proj_proj_mul_le {Q Q' : Mat} (hh : Qᴴ = Q) (hi : Q * Q = Q) (hh' : Q'ᴴ = Q') (hi' : Q' * Q' = Q')
    {b : ℝ} (hb : 0 ≤ b) (hx : Q * Q' * Q = ((b ^ 2 : ℝ) : ℂ) • Q) (Z : Mat) :
    hsNorm (Q' * (Q * Z)) ≤ b * hsNorm Z := by
  have h1 : hsN (Q' * (Q * Z)) = b ^ 2 * hsN (Q * Z) := by
    rw [hsN_proj_mul hh' hi', conjTranspose_mul, hh, hsN_proj_mul hh hi]
    have h2 : Zᴴ * Q * (Q' * (Q * Z)) = ((b ^ 2 : ℝ) : ℂ) • (Zᴴ * (Q * Z)) := by
      calc Zᴴ * Q * (Q' * (Q * Z)) = Zᴴ * (Q * Q' * Q * Z) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hx, Matrix.smul_mul, Matrix.mul_smul]
    rw [h2, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have h3 : hsN (Q * Z) ≤ hsN Z := by
    have h4 := hsN_add (Q * Z) ((1 - Q) * Z)
    have h5 : (Q * Z)ᴴ * ((1 - Q) * Z) = 0 := by
      rw [conjTranspose_mul, hh, Matrix.mul_assoc, ← Matrix.mul_assoc Q, Matrix.mul_sub, Matrix.mul_one, hi,
        sub_self, Matrix.zero_mul, Matrix.mul_zero]
    rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul, h5, trace_zero, Complex.zero_re] at h4
    linarith only [h4, hsN_nonneg ((1 - Q) * Z)]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hb (hsNorm_nonneg Z), ?_⟩
  rw [h1, mul_pow, hsNorm_sq]
  exact mul_le_mul_of_nonneg_left h3 (sq_nonneg b)

/-! ## The damage bound -/

/-- **A filter in `P` keeps the decay of the weights of `P'`**: if the weights of `Y` on the regions of `P'` are at most
`C a^|B|`, the overlap of `P x` and `P' x` is `b²` and the iterated differences of `g` are at most `M (2 s)^|U|`, then
the weights of `patOp P g · Y` are at most `M C (a + 2 s b)^|A|`. -/
theorem hsNorm_regProd_mul_patOp_le {P P' : Fin n → Mat} (hP : IsProjFamily P) (hP' : IsProjFamily P')
    (hc : ∀ x y, x ≠ y → Commute (P x) (P' y)) {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ x, P x * P' x * P x = ((b ^ 2 : ℝ) : ℂ) • P x) {a s : ℝ} (A : Finset (Fin n)) :
    ∀ {Y : Mat} {C M : ℝ} {g : (Fin n → Bool) → ℝ},
      (∀ B ⊆ A, hsNorm (regProd P' B * Y) ≤ C * a ^ B.card) →
      (∀ U ⊆ A, ∀ S, |bitDiff U g S| ≤ M * (2 * s) ^ U.card) →
      hsNorm (regProd P' A * (patOp P g * Y)) ≤ M * C * (a + 2 * s * b) ^ A.card := by
  induction A using Finset.induction_on with
  | empty =>
    intro Y C M g hY hg
    have h1 := hY ∅ subset_rfl
    have h2 : ∀ S, |g S| ≤ M := fun S => by
      have h := hg ∅ subset_rfl S
      rwa [bitDiff_empty, Finset.card_empty, pow_zero, mul_one] at h
    rw [regProd_empty, Matrix.one_mul, Finset.card_empty, pow_zero, mul_one] at h1
    rw [regProd_empty, Matrix.one_mul, Finset.card_empty, pow_zero, mul_one]
    exact (hsNorm_patOp_mul_le hP h2 Y).trans
      (mul_le_mul_of_nonneg_left h1 ((abs_nonneg _).trans (h2 fun _ => false)))
  | insert x A hxA ih =>
    intro Y C M g hY hg
    set g₀ : (Fin n → Bool) → ℝ := fun S => g (Function.update S x false) with hg₀
    set g₁ : (Fin n → Bool) → ℝ := fun S => g (Function.update S x true) - g (Function.update S x false) with hg₁
    have hsub : A ⊆ insert x A := Finset.subset_insert x A
    -- the part with the bit at `x` set to `false`
    have hc0 : Commute (P' x) (patOp P g₀) :=
      hP.commute_patOp_of_update (fun y hy => (hc y x hy).symm) g false
    have e0 : regProd P' (insert x A) * (patOp P g₀ * Y) = regProd P' A * (patOp P g₀ * (P' x * Y)) := by
      rw [hP'.regProd_insert, (hP'.commute_regProd fun y _ => hP'.comm x y).eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (P' x), hc0.eq, Matrix.mul_assoc]
    have b0 : hsNorm (regProd P' A * (patOp P g₀ * (P' x * Y))) ≤ M * (C * a) * (a + 2 * s * b) ^ A.card := by
      refine ih (fun B hB => ?_) fun U hU S => ?_
      · have h := hY (insert x B) (Finset.insert_subset_insert x hB)
        rw [hP'.regProd_insert, (hP'.commute_regProd fun y _ => hP'.comm x y).eq, Matrix.mul_assoc,
          Finset.card_insert_of_notMem fun hx' => hxA (hB hx'), pow_succ'] at h
        rwa [mul_assoc C a]
      · rw [hg₀, bitDiff_update fun hx' => hxA (hU hx')]
        exact hg U (hU.trans hsub) _
    -- the part with the difference at `x`
    have hcA : Commute (P x) (regProd P' A) :=
      hP'.commute_regProd fun y hy => hc x y fun h => hxA (h ▸ hy)
    have e1 : regProd P' (insert x A) * (P x * patOp P g₁ * Y) =
        P' x * (P x * (regProd P' A * (patOp P g₁ * Y))) := by
      rw [hP'.regProd_insert, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (regProd P' A), ← hcA.eq,
        Matrix.mul_assoc]
    have b1 : hsNorm (regProd P' A * (patOp P g₁ * Y)) ≤ M * (2 * s) * C * (a + 2 * s * b) ^ A.card := by
      refine ih (fun B hB => hY B (hB.trans hsub)) fun U hU S => ?_
      have h := hg (insert x U) (Finset.insert_subset_insert x hU) S
      rwa [bitDiff_insert fun hx' => hxA (hU hx'), Finset.card_insert_of_notMem fun hx' => hxA (hU hx'),
        pow_succ', ← mul_assoc] at h
    have b2 := (hsNorm_proj_proj_mul_le (hP.herm x) (hP.idem x) (hP'.herm x) (hP'.idem x) hb (hx x)
      (regProd P' A * (patOp P g₁ * Y))).trans (mul_le_mul_of_nonneg_left b1 hb)
    rw [hP.patOp_split x g, Matrix.add_mul, Matrix.mul_add, Finset.card_insert_of_notMem hxA, pow_succ]
    refine (hsNorm_add_le _ _).trans ?_
    rw [e0, e1]
    refine (add_le_add b0 b2).trans (le_of_eq ?_)
    ring

/-- The damage of a smoothed filter with values in `[0, 1]`. -/
theorem hsNorm_regProd_mul_bitSmooth_le {P P' : Fin n → Mat} (hP : IsProjFamily P) (hP' : IsProjFamily P')
    (hc : ∀ x y, x ≠ y → Commute (P x) (P' y)) {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ x, P x * P' x * P x = ((b ^ 2 : ℝ) : ℂ) • P x) {p s : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) {g : (Fin n → Bool) → ℝ} (hg0 : ∀ S, 0 ≤ g S) (hg1 : ∀ S, g S ≤ 1) {Y : Mat} {C a : ℝ}
    {A : Finset (Fin n)} (hY : ∀ B ⊆ A, hsNorm (regProd P' B * Y) ≤ C * a ^ B.card) :
    hsNorm (regProd P' A * (patOp P (bitSmooth p s g) * Y)) ≤ C * (a + 2 * s * b) ^ A.card := by
  have h := hsNorm_regProd_mul_patOp_le hP hP' hc hb hx (s := s) (M := 1) (g := bitSmooth p s g) A hY
    fun U _ S => by
      rw [one_mul]
      exact abs_bitDiff_bitSmooth_le hp hp1 hs hs1 hg0 hg1 U S
  rwa [one_mul] at h

end StrongKDesign

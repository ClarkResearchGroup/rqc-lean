import RqcLean.Haar.Weingarten.Casimir
import RqcLean.Haar.Weingarten.CasimirWeights
import RqcLean.Matrix.HilbertSchmidt.Projection

/-!
# A lower bound for the Casimir operator on traceless operators

Let `X ≠ 0` be a traceless operator on `t` copies of `ℂ^ι` (every contraction of a row index with a column index
vanishes) with `casimir X = L • X`. Then `L ≥ t |ι|`, and `L ≥ 2 t₀ |ι| - 2 t₀ (t₀ - 1)` for every `1 ≤ t₀ ≤ t` with
`2 t₀ ≤ |ι|`.

The proof uses no classification of representations. The weight of an entry `(I, J)` counts how often each `a : ι`
occurs in `I`, minus how often it occurs in `J`. Order `ι` by an injective height `h`. Among the eigenvectors there is
one, `Y`, that is supported on a single weight and is annihilated by `genAct a b` for all `h a < h b`. Since `Y` is
traceless, `∑_{a, b} A_ab Y A_ba = 0` for the infinitesimal actions `A_ab` of the matrix units; each summand has a
nonnegative Hilbert–Schmidt product with `Y`, so each product vanishes, and the summands `a = b` show that no `a` occurs
both in `I` and in `J` when `Y I J ≠ 0`. The weight of one nonzero entry gives a lower bound for the eigenvalue of any
eigenvector (`le_casimir_of_weight`), and `casimir_weight_ge` and `sum_abs_sub_ge` bound this expression from below.

## Main definitions

* `slotCount I a`: the number of slots `r` with `I r = a`;
* `weight I J`: the weight of the entry `(I, J)`;
* `weightPart lam X`: the entries of `X` of weight `lam`.

## Main results

* `genAct_weightPart`, `casimir_weightPart`, `IsTraceless.weightPart`: compatibility with the weight decomposition;
* `exists_highest_weight`: the eigenvector `Y`;
* `slotCount_mul_eq_zero`: the row and column indices of a nonzero entry of `Y` are disjoint;
* `le_casimir_of_weight`: if `casimir X = L X` and the entry `X I J` is not zero, then the weight `m` of `(I, J)`
  satisfies `∑ a, m a ^ 2 + ½ ∑ a, ∑ b, |m a - m b| ≤ L`;
* **`casimir_ge_of_isTraceless`**: the lower bound `2 t₀ |ι| - 2 t₀ (t₀ - 1)`, if `2 t₀ ≤ |ι|`;
* **`casimir_ge_card_mul_of_isTraceless`**: the lower bound `t |ι|`, for every `t` and `|ι|`.
-/

open Matrix

noncomputable section

namespace Rqc.Weingarten

variable {ι : Type*} [DecidableEq ι] {t : ℕ}

/-! ## Weights -/

/-- The number of slots `r` with `I r = a`. -/
def slotCount (I : Fin t → ι) (a : ι) : ℕ := ∑ r, if I r = a then 1 else 0

/-- The weight of the entry `(I, J)`: occurrences in the row index minus occurrences in the column index. -/
def weight (I J : Fin t → ι) (a : ι) : ℤ := (slotCount I a : ℤ) - slotCount J a

/-- The numbers of occurrences of all `a` in `I` add up to the number `t` of slots. -/
theorem sum_slotCount [Fintype ι] (I : Fin t → ι) : ∑ a, slotCount I a = t := by
  simp only [slotCount]
  rw [Finset.sum_comm]
  simp

/-- a sum over the slots with entry `a` whose summands all equal `w` -/
theorem sum_ite_eq_slotCount_mul {a : ι} (K : Fin t → ι) (z : Fin t → ℂ) (w : ℂ) (hz : ∀ r, K r = a → z r = w) :
    ∑ r, (if K r = a then z r else 0) = (slotCount K a : ℂ) * w := by
  simp only [slotCount, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : K r = a
  · simp [hr, hz r hr]
  · simp [hr]

/-- replacing one index changes two of the counts -/
theorem slotCount_update (I : Fin t → ι) (r : Fin t) (b c : ι) :
    (slotCount (Function.update I r b) c : ℤ) =
      slotCount I c - (if I r = c then 1 else 0) + if b = c then 1 else 0 := by
  have h : (slotCount (Function.update I r b) c : ℤ) - slotCount I c =
      (if b = c then 1 else 0) - if I r = c then 1 else 0 := by
    simp only [slotCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
    · simp
    · intro m _ hm
      simp [Function.update_of_ne hm]
    · simp
  linarith

/-- Replacing the row index `I r` by `b` lowers the weight at `I r` by one and raises it at `b` by one. -/
theorem weight_update_row (I J : Fin t → ι) (r : Fin t) (b c : ι) :
    weight (Function.update I r b) J c = weight I J c - (if I r = c then 1 else 0) + if b = c then 1 else 0 := by
  simp only [weight, slotCount_update]
  ring

/-- Replacing the column index `J s` by `a` raises the weight at `J s` by one and lowers it at `a` by one. -/
theorem weight_update_col (I J : Fin t → ι) (s : Fin t) (a c : ι) :
    weight I (Function.update J s a) c = weight I J c + (if J s = c then 1 else 0) - if a = c then 1 else 0 := by
  simp only [weight, slotCount_update]
  ring

/-- `genAct a a` multiplies an entry by the component of its weight at `a`. -/
theorem genAct_self_apply (a : ι) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) (I J : Fin t → ι) :
    genAct a a X I J = (weight I J a : ℂ) * X I J := by
  simp only [genAct, Matrix.of_apply]
  rw [sum_ite_eq_slotCount_mul I _ (X I J) fun r hr => by rw [← hr, Function.update_eq_self],
    sum_ite_eq_slotCount_mul J _ (X I J) fun s hs => by rw [← hs, Function.update_eq_self]]
  simp only [weight, Int.cast_sub, Int.cast_natCast]
  ring

/-- On an operator of weight `lam`, `genAct a a` is multiplication by `lam a`. -/
theorem genAct_self_of_weight {Y : Matrix (Fin t → ι) (Fin t → ι) ℂ} {lam : ι → ℤ}
    (hw : ∀ I J, Y I J ≠ 0 → ∀ a, weight I J a = lam a) (a : ι) : genAct a a Y = (lam a : ℂ) • Y := by
  ext I J
  rw [genAct_self_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h0 : Y I J = 0
  · simp [h0]
  · rw [hw I J h0]

variable [Fintype ι]

/-- The entries of `X` of weight `lam`. -/
def weightPart (lam : ι → ℤ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Matrix.of fun I J => if ∀ a, weight I J a = lam a then X I J else 0

/-- `genAct a b` raises the weight by one at `a` and lowers it by one at `b`. -/
theorem genAct_weightPart (a b : ι) (lam : ι → ℤ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    genAct a b (weightPart lam X) =
      weightPart (fun c => lam c + (if a = c then 1 else 0) - if b = c then 1 else 0) (genAct a b X) := by
  ext I J
  have hrow : ∀ r, I r = a → ((∀ c, weight (Function.update I r b) J c = lam c) ↔
      ∀ c, weight I J c = lam c + (if a = c then 1 else 0) - if b = c then 1 else 0) := by
    intro r hr
    refine forall_congr' fun c => ?_
    rw [weight_update_row, hr]
    constructor <;> intro h <;> linarith
  have hcol : ∀ s, J s = b → ((∀ c, weight I (Function.update J s a) c = lam c) ↔
      ∀ c, weight I J c = lam c + (if a = c then 1 else 0) - if b = c then 1 else 0) := by
    intro s hs
    refine forall_congr' fun c => ?_
    rw [weight_update_col, hs]
    constructor <;> intro h <;> linarith
  simp only [genAct, weightPart, Matrix.of_apply]
  by_cases hw : ∀ c, weight I J c = lam c + (if a = c then 1 else 0) - if b = c then 1 else 0
  · rw [ite_eq_left hw]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : I r = a
      · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left ((hrow r hr).2 hw)]
      · rw [ite_eq_right hr, ite_eq_right hr]
    · refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : J s = b
      · rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left ((hcol s hs).2 hw)]
      · rw [ite_eq_right hs, ite_eq_right hs]
  · rw [ite_eq_right hw, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
    · intro s _
      by_cases hs : J s = b
      · rw [ite_eq_left hs, ite_eq_right fun h => hw ((hcol s hs).1 h)]
      · rw [ite_eq_right hs]
    · intro r _
      by_cases hr : I r = a
      · rw [ite_eq_left hr, ite_eq_right fun h => hw ((hrow r hr).1 h)]
      · rw [ite_eq_right hr]

/-- The Casimir operator preserves weights. -/
theorem casimir_weightPart (lam : ι → ℤ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    casimir (weightPart lam X) = weightPart lam (casimir X) := by
  have h : ∀ a b : ι, genAct a b (genAct b a (weightPart lam X)) = weightPart lam (genAct a b (genAct b a X)) := by
    intro a b
    rw [genAct_weightPart, genAct_weightPart]
    congr 1
    funext c
    ring
  simp only [casimir, h]
  ext I J
  simp only [weightPart, Matrix.sum_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Weight parts of a traceless operator are traceless. -/
theorem IsTraceless.weightPart {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : IsTraceless X)
    (lam : ι → ℤ) : IsTraceless (weightPart lam X) := by
  intro r s I J
  have hw : ∀ c d, weight (Function.update I r c) (Function.update J s c) d =
      weight I J d - (if I r = d then 1 else 0) + if J s = d then 1 else 0 := by
    intro c d
    rw [weight_update_col, weight_update_row]
    ring
  simp only [Weingarten.weightPart, Matrix.of_apply, hw]
  split_ifs
  · exact hX r s I J
  · simp

/-! ## A highest vector -/

/-- Every eigenspace of the Casimir operator on traceless operators contains a nonzero operator that is supported on a
single weight and is annihilated by `genAct a b` whenever `h a < h b`. -/
theorem exists_highest_weight (h : ι → ℤ) {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : X ≠ 0) (htr : IsTraceless X)
    {z : ℂ} (hz : casimir X = z • X) :
    ∃ (Y : Matrix (Fin t → ι) (Fin t → ι) ℂ) (lam : ι → ℤ), Y ≠ 0 ∧ IsTraceless Y ∧ casimir Y = z • Y ∧
      (∀ I J, Y I J ≠ 0 → ∀ a, weight I J a = lam a) ∧ ∀ a b, h a < h b → genAct a b Y = 0 := by
  classical
  let P : (ι → ℤ) → Prop := fun lam => ∃ Z : Matrix (Fin t → ι) (Fin t → ι) ℂ,
    IsTraceless Z ∧ casimir Z = z • Z ∧ weightPart lam Z ≠ 0
  let S : Finset (ι → ℤ) :=
    (Finset.univ.image fun p : (Fin t → ι) × (Fin t → ι) => weight p.1 p.2).filter P
  have hmem : ∀ lam, P lam → lam ∈ S := by
    rintro lam ⟨Z, h1, h2, h3⟩
    refine Finset.mem_filter.2 ⟨?_, Z, h1, h2, h3⟩
    by_contra hne
    refine h3 (Matrix.ext fun I J => ?_)
    refine ite_eq_right fun hw => hne (Finset.mem_image.2 ⟨(I, J), Finset.mem_univ _, funext hw⟩)
  have hS : S.Nonempty := by
    obtain ⟨I, J, hIJ⟩ : ∃ I J, X I J ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hX (Matrix.ext hne)
    refine ⟨weight I J, hmem _ ⟨X, htr, hz, fun h0 => hIJ ?_⟩⟩
    have := congrFun (congrFun h0 I) J
    simpa [weightPart] using this
  obtain ⟨lam, hlam, hmax⟩ := S.exists_max_image (fun lam => -∑ a, h a * lam a) hS
  obtain ⟨Z, h1, h2, h3⟩ := (Finset.mem_filter.1 hlam).2
  refine ⟨weightPart lam Z, lam, h3, h1.weightPart lam, ?_, ?_, ?_⟩
  · rw [casimir_weightPart, h2]
    ext I J
    simp [weightPart]
  · intro I J hIJ
    by_contra hw
    exact hIJ (ite_eq_right hw)
  · intro a b hab
    by_contra hne
    rw [genAct_weightPart] at hne
    have hc : casimir (genAct a b Z) = z • genAct a b Z := by
      rw [casimir_genAct, h2, ← genActL_apply, map_smul, genActL_apply]
    have hle := hmax _ (hmem _ ⟨genAct a b Z, h1.genAct a b, hc, hne⟩)
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hle
    linarith

/-! ## Row and column indices are disjoint -/

/-- For a traceless operator, `∑_{a, b} A_ab Y A_ba = 0`, where `A_ab` is the infinitesimal action of `e_ab`. -/
theorem IsTraceless.sum_lieActι_mul_mul {Y : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hY : IsTraceless Y) :
    ∑ a, ∑ b, lieActι t (Matrix.single a b (1 : ℂ)) * (Y * lieActι t (Matrix.single b a (1 : ℂ))) = 0 := by
  ext I J
  simp only [Matrix.sum_apply, lieActι_single_mul_apply, mul_lieActι_single_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : I r = a
  · simp only [ite_eq_left hr]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : J s = a
    · simp only [ite_eq_left hs]
      exact hY r s I J
    · simp [hs]
  · simp [hr]

/-- If a traceless `Y` is annihilated by `genAct a b` whenever `h a < h b`, then no `a` occurs both in the row index and
in the column index of a nonzero entry. -/
theorem slotCount_mul_eq_zero {h : ι → ℤ} (hinj : Function.Injective h) {Y : Matrix (Fin t → ι) (Fin t → ι) ℂ}
    (htr : IsTraceless Y) (hY : ∀ a b, h a < h b → genAct a b Y = 0) {I J : Fin t → ι} (hIJ : Y I J ≠ 0) (a : ι) :
    slotCount I a * slotCount J a = 0 := by
  let A : ι → ι → Matrix (Fin t → ι) (Fin t → ι) ℂ := fun a b => lieActι t (Matrix.single a b (1 : ℂ))
  have hA : ∀ a b, (A a b)ᴴ = A b a := fun a b => conjTranspose_lieActι_single a b
  have hcomm : ∀ a b, h a < h b → A a b * Y = Y * A a b := fun a b hab =>
    sub_eq_zero.1 ((genAct_eq_commutator a b Y).symm.trans (hY a b hab))
  have hself : ∀ a, hsRe Y (A a a * (Y * A a a)) =
      ∑ I, ∑ J, (slotCount I a * slotCount J a : ℝ) * ‖Y I J‖ ^ 2 := by
    intro a
    have hentry : ∀ I J, (A a a * (Y * A a a)) I J = (slotCount I a : ℂ) * ((slotCount J a : ℂ) * Y I J) := by
      intro I J
      simp only [A, lieActι_single_mul_apply, mul_lieActι_single_apply]
      refine sum_ite_eq_slotCount_mul I _ _ fun r hr => ?_
      rw [← hr, Function.update_eq_self, hr]
      exact sum_ite_eq_slotCount_mul J _ _ fun s hs => by rw [← hs, Function.update_eq_self]
    rw [hsRe, trace_conjTranspose_mul_eq_sum, Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    have e : star (Y I J) * (A a a * (Y * A a a)) I J =
        ((slotCount I a * slotCount J a * ‖Y I J‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [hentry, ← Complex.conj_mul', starRingEnd_apply]
      ring
    rw [e, Complex.ofReal_re]
  have hnn : ∀ a b, 0 ≤ hsRe Y (A a b * (Y * A b a)) := by
    intro a b
    rcases lt_trichotomy (h a) (h b) with hab | hab | hab
    · have e : hsRe Y (A a b * (Y * A b a)) = hsRe (Y * A a b) (Y * A a b) := by
        rw [hsRe, hsRe, ← mul_assoc (A a b), hcomm a b hab, Matrix.conjTranspose_mul, hA, mul_assoc (A b a),
          Matrix.trace_mul_comm (A b a)]
        simp only [mul_assoc]
      rw [e]
      exact hsRe_self_nonneg _
    · obtain rfl := hinj hab
      rw [hself]
      positivity
    · have e : hsRe Y (A a b * (Y * A b a)) = hsRe (A b a * Y) (A b a * Y) := by
        rw [hsRe, hsRe, ← hcomm b a hab, Matrix.conjTranspose_mul, hA]
        simp only [mul_assoc]
      rw [e]
      exact hsRe_self_nonneg _
  have hsum : ∑ a, ∑ b, hsRe Y (A a b * (Y * A b a)) = 0 := by
    have h0 := congrArg (hsRe Y) htr.sum_lieActι_mul_mul
    simpa only [hsRe, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, mul_zero, Matrix.trace_zero,
      Complex.zero_re] using h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => hnn a b).1 hsum a
    (Finset.mem_univ a)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn a b).1 h1 a (Finset.mem_univ a)
  rw [hself] at h2
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun I _ => Finset.sum_nonneg fun J _ => by positivity).1 h2 I
    (Finset.mem_univ I)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun J _ => by positivity).1 h3 J (Finset.mem_univ J)
  have h5 : ‖Y I J‖ ^ 2 ≠ 0 := by simpa using hIJ
  exact_mod_cast (mul_eq_zero.1 h4).resolve_right h5

/-! ## The eigenvalue from one weight -/

/-- `‖e_ba Y‖² - ‖e_ab Y‖² = (lam a - lam b) ‖Y‖²` for an operator `Y` of weight `lam`. -/
theorem hsRe_genAct_sub {Y : Matrix (Fin t → ι) (Fin t → ι) ℂ} {lam : ι → ℤ}
    (hw : ∀ I J, Y I J ≠ 0 → ∀ a, weight I J a = lam a) (a b : ι) :
    hsRe (genAct b a Y) (genAct b a Y) - hsRe (genAct a b Y) (genAct a b Y) = ((lam a : ℝ) - lam b) * hsRe Y Y := by
  have h1 := genAct_genAct_sub a b b a Y
  rw [ite_eq_left rfl, ite_eq_left rfl, genAct_self_of_weight hw, genAct_self_of_weight hw] at h1
  have h2 : (Yᴴ * (genAct a b (genAct b a Y) - genAct b a (genAct a b Y))).trace =
      ((lam a : ℂ) - lam b) * (Yᴴ * Y).trace := by
    rw [h1, ← sub_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have h3 := congrArg Complex.re h2
  rw [Matrix.mul_sub, Matrix.trace_sub, ← trace_genAct_conjTranspose_mul b a Y (genAct b a Y),
    ← trace_genAct_conjTranspose_mul a b Y (genAct a b Y), Complex.sub_re] at h3
  have h4 : ((lam a : ℂ) - lam b) = (((lam a : ℝ) - lam b : ℝ) : ℂ) := by push_cast; rfl
  rw [h4, Complex.re_ofReal_mul] at h3
  exact h3

/-- **Weight bound for the Casimir operator.** If `casimir X = L X` and `X I J ≠ 0`, then the weight `m` of the entry
`(I, J)` satisfies `∑ a, m a ^ 2 + ½ ∑ a, ∑ b, |m a - m b| ≤ L`. -/
theorem le_casimir_of_weight {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} {L : ℝ} (hX : casimir X = (L : ℂ) • X)
    {I J : Fin t → ι} (h : X I J ≠ 0) :
    ∑ a, (weight I J a : ℝ) ^ 2 + (∑ a, ∑ b, |(weight I J a : ℝ) - weight I J b|) / 2 ≤ L := by
  set lam := weight I J with hlam
  set Y := weightPart lam X with hY
  have hw : ∀ I' J', Y I' J' ≠ 0 → ∀ a, weight I' J' a = lam a := fun I' J' h0 => by
    by_contra hne
    exact h0 (by simp [hY, weightPart, hne])
  have hY0 : Y ≠ 0 := fun h0 => h (by
    have := congrFun (congrFun h0 I) J
    simpa [hY, weightPart, hlam] using this)
  have hS : 0 < hsRe Y Y := hsRe_self_pos hY0
  have hcY : casimir Y = (L : ℂ) • Y := by
    rw [hY, casimir_weightPart, hX]
    ext I' J'
    simp [weightPart]
  set N : ι → ι → ℝ := fun a b => hsRe (genAct a b Y) (genAct a b Y) with hN
  have hN0 : ∀ a b, 0 ≤ N a b := fun a b => hsRe_self_nonneg _
  have hsum : ∑ a, ∑ b, N b a = L * hsRe Y Y := by
    have h1 : (Yᴴ * casimir Y).trace = (L : ℂ) * (Yᴴ * Y).trace := by
      rw [hcY, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have h2 := congrArg Complex.re h1
    rw [Complex.re_ofReal_mul] at h2
    rw [hsRe, ← h2]
    simp only [casimir, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, hN, hsRe, trace_genAct_conjTranspose_mul]
  have hsum' : ∑ a, ∑ b, N a b = L * hsRe Y Y := by rw [Finset.sum_comm]; exact hsum
  have hdiag : ∀ a, N a a = (lam a : ℝ) ^ 2 * hsRe Y Y := fun a => by
    have h1 : genAct a a Y = (((lam a : ℝ) : ℂ)) • Y := by rw [genAct_self_of_weight hw]; simp
    simp only [hN, h1, hsRe, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]
    ring
  have hterm : ∀ a b, (if a = b then (lam a : ℝ) ^ 2 * hsRe Y Y else 0) + |(lam a : ℝ) - lam b| / 2 * hsRe Y Y ≤
      (N a b + N b a) / 2 := fun a b => by
    split_ifs with hab
    · subst hab; rw [hdiag, sub_self, abs_zero]; linarith
    · have h1 := hsRe_genAct_sub hw a b
      have h2 : |(lam a : ℝ) - lam b| * hsRe Y Y = |N b a - N a b| := by
        simp only [hN]; rw [h1, abs_mul, abs_of_pos hS]
      have h3 : |N b a - N a b| ≤ N a b + N b a :=
        abs_sub_le_iff.mpr ⟨by linarith [hN0 a b], by linarith [hN0 b a]⟩
      linarith
  have h5 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hterm a b
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_mul] at h5
  rw [hsum, hsum'] at h5
  refine le_of_mul_le_mul_right ?_ hS
  linarith

/-! ## The bound -/

/-- For a traceless eigenvector on `t` copies with eigenvalue `L` there is a weight `lam = mu - nu`, where `mu` and `nu` have
disjoint supports and both have sum `t`, with `∑ a, lam a ^ 2 + ½ ∑ a, ∑ b, |lam a - lam b| ≤ L`. The statement is twice
this inequality. -/
theorem exists_weight_le_of_isTraceless {t : ℕ} {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : X ≠ 0)
    (htr : IsTraceless X) {L : ℝ} (hL : casimir X = (L : ℂ) • X) :
    ∃ mu nu : ι → ℕ, ∑ a, mu a = t ∧ ∑ a, nu a = t ∧ (∀ a, mu a * nu a = 0) ∧
      ((2 * ∑ a, ((mu a : ℤ) - nu a) ^ 2 + ∑ a, ∑ b, |((mu a : ℤ) - nu a) - ((mu b : ℤ) - nu b)| : ℤ) : ℝ) ≤
        2 * L := by
  let h : ι → ℤ := fun a => ((Fintype.equivFin ι a : ℕ) : ℤ)
  have hinj : Function.Injective h := fun a b hab =>
    (Fintype.equivFin ι).injective (Fin.ext (Int.ofNat_injective hab))
  obtain ⟨Y, _, hne, hYtr, hYL, _, hY⟩ := exists_highest_weight h hX htr hL
  obtain ⟨I, J, hIJ⟩ : ∃ I J, Y I J ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (Matrix.ext h0)
  refine ⟨slotCount I, slotCount J, sum_slotCount I, sum_slotCount J, slotCount_mul_eq_zero hinj hYtr hY hIJ, ?_⟩
  change ((2 * ∑ a, weight I J a ^ 2 + ∑ a, ∑ b, |weight I J a - weight I J b| : ℤ) : ℝ) ≤ 2 * L
  push_cast [Int.cast_abs]
  linarith [le_casimir_of_weight hYL hIJ]

/-- **Lower bound for the Casimir operator.** A traceless eigenvector on `t ≥ t₀` copies has eigenvalue at least
`2 t₀ |ι| - 2 t₀ (t₀ - 1)`, if `2 t₀ ≤ |ι|`. -/
theorem casimir_ge_of_isTraceless {t t₀ : ℕ} (h1 : 1 ≤ t₀) (h2 : t₀ ≤ t) (h3 : 2 * t₀ ≤ Fintype.card ι)
    {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : X ≠ 0) (htr : IsTraceless X) {L : ℝ}
    (hL : casimir X = (L : ℂ) • X) :
    2 * t₀ * (Fintype.card ι : ℝ) - 2 * t₀ * ((t₀ : ℝ) - 1) ≤ L := by
  obtain ⟨mu, nu, hmu, hnu, hdisj, hle⟩ := exists_weight_le_of_isTraceless hX htr hL
  have hbound := ((Int.cast_le (R := ℝ)).2 (casimir_weight_ge hmu hnu hdisj h1 h2 h3)).trans hle
  push_cast at hbound
  linarith only [hbound]

/-- **Lower bound for the Casimir operator, for every number of copies.** A traceless eigenvector on `t` copies has
eigenvalue at least `t |ι|`. Unlike `casimir_ge_of_isTraceless` this has no condition that relates `t` and `|ι|`. -/
theorem casimir_ge_card_mul_of_isTraceless {t : ℕ} {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : X ≠ 0)
    (htr : IsTraceless X) {L : ℝ} (hL : casimir X = (L : ℂ) • X) : (t : ℝ) * Fintype.card ι ≤ L := by
  obtain ⟨mu, nu, hmu, hnu, hdisj, hle⟩ := exists_weight_le_of_isTraceless hX htr hL
  have hS := sum_abs_sub_ge hmu hnu hdisj
  have hsq : 0 ≤ ∑ a, ((mu a : ℤ) - nu a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hkl : ∑ a, (if 0 < mu a then (1 : ℤ) else 0) + ∑ a, (if 0 < nu a then (1 : ℤ) else 0) ≤ Fintype.card ι := by
    rw [← Finset.sum_add_distrib, Fintype.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases Nat.mul_eq_zero.mp (hdisj a) with h | h <;> rw [h] <;> split_ifs <;> simp_all
  have hmul := mul_le_mul_of_nonneg_left hkl (Int.natCast_nonneg t)
  have hbound : 2 * ((t : ℤ) * Fintype.card ι) ≤ 2 * ∑ a, ((mu a : ℤ) - nu a) ^ 2 +
      ∑ a, ∑ b, |((mu a : ℤ) - nu a) - ((mu b : ℤ) - nu b)| := by
    linarith only [hS, hsq, hmul]
  have hbound' := ((Int.cast_le (R := ℝ)).2 hbound).trans hle
  push_cast at hbound'
  linarith only [hbound']

end Rqc.Weingarten

end

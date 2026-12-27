import Designs.CutBounds.CutFacts
import Designs.Graphs.EdgeWeight
import Designs.Graphs.MinCuts
import Designs.LowerBounds.StrongRelativeOrder.CutStatement
import Designs.LowerBounds.StrongRelativeOrder.Proof
import Designs.TwoCopies.Criteria.MixedLower

/-!
# Strong relative error, random edges: the bound from a cut, proofs

Statements in `CutStatement.lean` and at the end of `Results/LowerBounds/StrongRelativeOrder.lean`.

## Proof

Let `A` be a set of `a` sites and `v ∈ A`. Let `X = |0⟩⟨1|` at the site `v` and the identity
elsewhere (`cutOp`). For a Pauli string `P` on `A` the test function is `F_P(U) = tr (P† U X U†)`, a
linear form in the entries of `U ⊗ Ū`, so that `|F_P|^(2k)` is a quadratic form in the sector
`(k, k)`. The test is the average of `|F_P|^(2k)` over the `q^(2a)` Pauli strings `P` on `A`, the
identity included.

* **No gate across the cut.** Then `U X U†` is supported on `A` and has the Hilbert–Schmidt norm of
  `X`, so `∑_P |F_P(U)|² = q^n q^(n−1)` by Parseval. By convexity the test is at least
  `(q^(2n−1) / q^(2a))^k` (`cutGain_pow_le`). The probability of this event is `(1 − c)^T`, where
  `c` is the probability that a gate crosses.
* **Haar.** `X = J₁ J₀†` with isometries `J₀`, `J₁` of orthogonal ranges. Replacing `U` by `U C_W`,
  where `C_W` acts as the unitary `W` on the range of `J₁`, turns `F_P(U)` into
  `tr (W J₀† (U† P† U) J₁)`. The average over `W` alone is at most `4^k k!`, as in `Haar.lean`. So
  the test is at most `4^k k!` (`integral_conj_pow_le`).

Hence `(1 − c)^T q^(k (2(n − a) − 1)) ≤ C 4^k k!`. One takes the side of the cut with `a ≤ n/2` sites.
For the simple form `c ≤ 2/3` is needed; if `c > 2/3`, a site that is hit with probability at most `2/3`
takes the place of the cut.

## Main results

* `strongRelIidCutOrder`, `strongRelGraphCutOrder`: independent random edges, for any set `A`.
* `StrongKDesign.strongRelCutOrder`: designs from independent random edges with any distribution, for
  every cut.
* `StrongKDesign.strongRelMinCutOrder`: its corollary for uniformly random edges of a connected graph,
  in terms of the smallest cut.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.StrongRelativeOrder

open StrongDesign
open ApproxDesign (circuitLaw randomEdgeLaw integral_circuitLaw integral_randomEdgeLaw)

/-! ## The Haar moment of a conjugated operator -/

section HaarMoment

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

theorem ctrl_mul_self {J : Matrix ι β ℂ} (hJ : Jᴴ * J = 1) (W : Matrix β β ℂ) :
    ctrl J W * J = J * W := by
  simp only [ctrl, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hJ,
    Matrix.mul_one, sub_self, add_zero]

omit [DecidableEq β] in
theorem ctrl_mul_of_eq_zero {J₀ J : Matrix ι β ℂ} (h : Jᴴ * J₀ = 0) (W : Matrix β β ℂ) :
    ctrl J W * J₀ = J₀ := by
  simp only [ctrl, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h,
    Matrix.mul_zero, sub_zero, zero_add]

/-- A block of a unitary is a contraction. -/
theorem contraction_block {c₀ c₁ : β → ι} (h₀ : Function.Injective c₀) (h₁ : Function.Injective c₁)
    {V : Matrix ι ι ℂ} (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    (1 - ((inc c₀)ᴴ * V * inc c₁)ᴴ * ((inc c₀)ᴴ * V * inc c₁)).PosSemidef := by
  have hJ : ∀ c : β → ι, Function.Injective c → (1 - (inc c)ᴴ * inc c).PosSemidef := by
    intro c hc
    rw [inc_conjTranspose_mul_self hc, sub_self]
    exact PosSemidef.zero
  have hV' : (1 - Vᴴ * V).PosSemidef := by
    rw [Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hV, sub_self]
    exact PosSemidef.zero
  have h := Rqc.Cascade.posSemidef_one_sub_conjTranspose_mul
    (Rqc.Cascade.posSemidef_one_sub_conjTranspose_mul hV' (hJ c₀ h₀)) (hJ c₁ h₁)
  have e : (Vᴴ * inc c₀)ᴴ * inc c₁ = (inc c₀)ᴴ * V * inc c₁ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rwa [e] at h

/-- `tr (P† U X U†)` with `X = J₁ J₀†`, after `U` is replaced by `U C_W`. -/
theorem trace_conj_ctrl {c₀ c₁ : β → ι} (h₁ : Function.Injective c₁) (h : ∀ y y', c₁ y ≠ c₀ y')
    (P U : Matrix ι ι ℂ) (W : Matrix β β ℂ) :
    (Pᴴ * (U * ctrl (inc c₁) W * (inc c₁ * (inc c₀)ᴴ) * (U * ctrl (inc c₁) W)ᴴ)).trace =
      (W * ((inc c₀)ᴴ * (Uᴴ * Pᴴ * U) * inc c₁)).trace := by
  have e1 : ctrl (inc c₁) W * inc c₁ = inc c₁ * W := ctrl_mul_self (inc_conjTranspose_mul_self h₁) W
  have e0 : ctrl (inc c₁) W * inc c₀ = inc c₀ :=
    ctrl_mul_of_eq_zero (inc_conjTranspose_mul_of_disjoint h) W
  have e2 : U * ctrl (inc c₁) W * (inc c₁ * (inc c₀)ᴴ) * (U * ctrl (inc c₁) W)ᴴ =
      U * (ctrl (inc c₁) W * inc c₁) * (ctrl (inc c₁) W * inc c₀)ᴴ * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have e3 : Pᴴ * (U * (inc c₁ * W) * (inc c₀)ᴴ * Uᴴ) =
      (Pᴴ * U * inc c₁) * (W * (inc c₀)ᴴ * Uᴴ) := by
    simp only [Matrix.mul_assoc]
  have e4 : (W * (inc c₀)ᴴ * Uᴴ) * (Pᴴ * U * inc c₁) =
      W * ((inc c₀)ᴴ * (Uᴴ * Pᴴ * U) * inc c₁) := by
    simp only [Matrix.mul_assoc]
  rw [e2, e1, e0, e3, Matrix.trace_mul_comm, e4]

/-- `|tr (W J₀† (U† P† U) J₁)|^(2k)`. -/
def blockPow (c₀ c₁ : β → ι) (P : Matrix ι ι ℂ) (k : ℕ) (W : UG β) (U : UG ι) : ℝ :=
  ‖((W : Matrix β β ℂ) *
    ((inc c₀)ᴴ * ((U : Matrix ι ι ℂ)ᴴ * Pᴴ * (U : Matrix ι ι ℂ)) * inc c₁)).trace‖ ^ (2 * k)

theorem continuous_blockPow (c₀ c₁ : β → ι) (P : Matrix ι ι ℂ) (k : ℕ) :
    Continuous (Function.uncurry (blockPow c₀ c₁ P k)) := by
  have hU : Continuous fun p : UG β × UG ι => (p.2 : Matrix ι ι ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have hW : Continuous fun p : UG β × UG ι => (p.1 : Matrix β β ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have hP : Continuous fun _ : UG β × UG ι => Pᴴ := continuous_const
  have hJ : Continuous fun _ : UG β × UG ι => (inc c₀)ᴴ := continuous_const
  have hJ' : Continuous fun _ : UG β × UG ι => inc c₁ := continuous_const
  have hV : Continuous fun p : UG β × UG ι => (p.2 : Matrix ι ι ℂ)ᴴ * Pᴴ * (p.2 : Matrix ι ι ℂ) :=
    (hU.matrix_conjTranspose.matrix_mul hP).matrix_mul hU
  exact (hW.matrix_mul ((hJ.matrix_mul hV).matrix_mul hJ')).matrix_trace.norm.pow (2 * k)

/-- **The Haar moment of `tr (P† U X U†)`**, `X = J₁ J₀†`, for a unitary `P`: at most `4^k k!`. -/
theorem integral_conj_pow_le {c₀ c₁ : β → ι} (h₀ : Function.Injective c₀)
    (h₁ : Function.Injective c₁) (h : ∀ y y', c₁ y ≠ c₀ y') {P : Matrix ι ι ℂ}
    (hP : P ∈ Matrix.unitaryGroup ι ℂ) (k : ℕ) :
    ∫ U : UG ι, ‖(Pᴴ * ((U : Matrix ι ι ℂ) * (inc c₁ * (inc c₀)ᴴ) *
      (U : Matrix ι ι ℂ)ᴴ)).trace‖ ^ (2 * k) ∂haar ι ≤
      4 ^ k * (k.factorial : ℝ) := by
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ U : UG ι, ‖(Pᴴ * ((U : Matrix ι ι ℂ) * (inc c₁ * (inc c₀)ᴴ) *
    (U : Matrix ι ι ℂ)ᴴ)).trace‖ ^ (2 * k) ∂haar ι := ⟨_, rfl⟩
  rw [← hI]
  -- invariance under `U ↦ U C_W`
  have hinv : ∀ W : UG β, I = ∫ U, blockPow c₀ c₁ P k W U ∂haar ι := by
    intro W
    have h2 := integral_mul_right_eq_self (μ := haar ι)
      (fun U : UG ι =>
        ‖(Pᴴ * ((U : Matrix ι ι ℂ) * (inc c₁ * (inc c₀)ᴴ) * (U : Matrix ι ι ℂ)ᴴ)).trace‖ ^ (2 * k))
      ⟨ctrl (inc c₁) (W : Matrix β β ℂ), ctrl_mem_unitaryGroup (inc_conjTranspose_mul_self h₁) W.2⟩
    refine hI.trans (h2.symm.trans (integral_congr_ae (.of_forall fun U => ?_)))
    change ‖(Pᴴ * ((U : Matrix ι ι ℂ) * ctrl (inc c₁) (W : Matrix β β ℂ) * (inc c₁ * (inc c₀)ᴴ) *
        ((U : Matrix ι ι ℂ) * ctrl (inc c₁) (W : Matrix β β ℂ))ᴴ)).trace‖ ^ (2 * k) =
      ‖((W : Matrix β β ℂ) *
        ((inc c₀)ᴴ * ((U : Matrix ι ι ℂ)ᴴ * Pᴴ * (U : Matrix ι ι ℂ)) * inc c₁)).trace‖ ^ (2 * k)
    rw [trace_conj_ctrl h₁ h]
  have hcontr : ∀ U : UG ι,
      (1 - ((inc c₀)ᴴ * ((U : Matrix ι ι ℂ)ᴴ * Pᴴ * (U : Matrix ι ι ℂ)) * inc c₁)ᴴ *
      ((inc c₀)ᴴ * ((U : Matrix ι ι ℂ)ᴴ * Pᴴ * (U : Matrix ι ι ℂ)) * inc c₁)).PosSemidef := fun U =>
    contraction_block h₀ h₁
      (mul_mem (mul_mem (Rqc.conjTranspose_mem_unitaryGroup U.2)
        (Rqc.conjTranspose_mem_unitaryGroup hP)) U.2)
  calc I = ∫ _W : UG β, I ∂haar β := by rw [integral_const, probReal_univ, one_smul]
    _ = ∫ W : UG β, ∫ U : UG ι, blockPow c₀ c₁ P k W U ∂haar ι ∂haar β :=
        integral_congr_ae (.of_forall hinv)
    _ = ∫ U : UG ι, ∫ W : UG β, blockPow c₀ c₁ P k W U ∂haar β ∂haar ι :=
        integral_integral_swap (Rqc.integrable_of_continuous _ (continuous_blockPow c₀ c₁ P k))
    _ ≤ ∫ _U : UG ι, (4 : ℝ) ^ k * (k.factorial : ℝ) ∂haar ι :=
        integral_mono_of_nonneg
          (.of_forall fun U => integral_nonneg fun W => pow_nonneg (norm_nonneg _) _)
          (integrable_const _) (.of_forall fun U => integral_norm_trace_mul_pow_le (hcontr U) k)
    _ = 4 ^ k * (k.factorial : ℝ) := by rw [integral_const, probReal_univ, one_smul]

end HaarMoment

variable {n q : ℕ}

/-! ## Linear forms in the entries of `U ⊗ Ū` and their powers -/

section LinearForm

/-- `∑ κ((y, u), (x, w)) U_{y u} conj U_{x w}`. -/
def linSum (κ : (Reg n q × Reg n q) × (Reg n q × Reg n q) → ℂ)
    (U : Matrix (Reg n q) (Reg n q) ℂ) : ℂ :=
  ∑ p : (Reg n q × Reg n q) × (Reg n q × Reg n q), κ p * (U p.1.1 p.1.2 * star (U p.2.1 p.2.2))

/-- The indices of the entries of `U^{⊗k} ⊗ Ū^{⊗k}`, one factor `U ⊗ Ū` at a time. -/
def pairIdx (n q k : ℕ) :
    PReg n q k k × PReg n q k k ≃ (Fin k → (Reg n q × Reg n q) × (Reg n q × Reg n q)) where
  toFun s := fun m => ((s.1.1 m, s.2.1 m), (s.1.2 m, s.2.2 m))
  invFun g := ((fun m => (g m).1.1, fun m => (g m).2.1), (fun m => (g m).1.2, fun m => (g m).2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coefficients of the `k`-th power of `linSum κ`. -/
def linVec (κ : (Reg n q × Reg n q) × (Reg n q × Reg n q) → ℂ) (k : ℕ)
    (s : PReg n q k k × PReg n q k k) : ℂ :=
  star (∏ m, κ (pairIdx n q k s m))

theorem secForm_linVec (κ : (Reg n q × Reg n q) × (Reg n q × Reg n q) → ℂ) (k : ℕ)
    (U : Matrix (Reg n q) (Reg n q) ℂ) : secForm (linVec κ k) U = linSum κ U ^ k := by
  unfold secForm linSum
  rw [Fintype.sum_pow]
  refine Fintype.sum_equiv (pairIdx n q k) _ _ fun s => ?_
  change star (linVec κ k s) * parRep k k U s.1 s.2 =
    ∏ m, κ (pairIdx n q k s m) *
      (U (pairIdx n q k s m).1.1 (pairIdx n q k s m).1.2 *
        star (U (pairIdx n q k s m).2.1 (pairIdx n q k s m).2.2))
  have h1 : star (linVec κ k s) = ∏ m, κ (pairIdx n q k s m) := star_star _
  rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rfl

theorem formAvg_linVec (ν : Measure (UG (Reg n q)))
    (κ : (Reg n q × Reg n q) × (Reg n q × Reg n q) → ℂ) (k : ℕ) :
    formAvg ν (linVec κ k) =
      ∫ U : UG (Reg n q), ‖linSum κ (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ (2 * k) ∂ν := by
  refine integral_congr_ae (.of_forall fun U => ?_)
  change Complex.normSq (secForm (linVec κ k) (U : Matrix (Reg n q) (Reg n q) ℂ)) =
    ‖linSum κ (U : Matrix (Reg n q) (Reg n q) ℂ)‖ ^ (2 * k)
  rw [secForm_linVec, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm k 2]

theorem continuous_norm_linSum_pow (κ : (Reg n q × Reg n q) × (Reg n q × Reg n q) → ℂ) (m : ℕ) :
    Continuous fun M : Matrix (Reg n q) (Reg n q) ℂ => ‖linSum κ M‖ ^ m := by
  have h : Continuous fun M : Matrix (Reg n q) (Reg n q) ℂ => linSum κ M := by
    unfold linSum
    exact continuous_finsetSum _ fun p _ =>
      continuous_const.mul ((continuous_id.matrix_elem _ _).mul
        (continuous_id.matrix_elem _ _).star)
  exact h.norm.pow m

theorem formAvg_randomEdgeLaw_linVec {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (T : ℕ)
    (κ : (Reg n q × Reg n q) × (Reg n q × Reg n q) → ℂ) (k : ℕ) :
    formAvg (randomEdgeLaw q w T) (linVec κ k) =
      ∑ S : Fin T → Edge n, schedWeight w S * formAvg (circuitLaw q S) (linVec κ k) := by
  have hc := continuous_norm_linSum_pow κ (2 * k)
  rw [formAvg_linVec, integral_randomEdgeLaw hw T hc]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [formAvg_linVec, integral_circuitLaw S hc]

/-- The coefficients of `U ↦ tr (P† U X U†)`. -/
def traceKer (P X : Matrix (Reg n q) (Reg n q) ℂ)
    (p : (Reg n q × Reg n q) × (Reg n q × Reg n q)) : ℂ :=
  star (P p.1.1 p.2.1) * X p.1.2 p.2.2

theorem linSum_traceKer (P X U : Matrix (Reg n q) (Reg n q) ℂ) :
    linSum (traceKer P X) U = (Pᴴ * (U * X * Uᴴ)).trace := by
  have hY : ∀ y x, (U * X * Uᴴ) y x = ∑ u, ∑ w, X u w * (U y u * star (U x w)) := by
    intro y x
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
  have hT : ∀ Y : Matrix (Reg n q) (Reg n q) ℂ,
      (Pᴴ * Y).trace = ∑ y, ∑ x, star (P y x) * Y y x := by
    intro Y
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  have hL : linSum (traceKer P X) U =
      ∑ y, ∑ u, ∑ x, ∑ w, star (P y x) * X u w * (U y u * star (U x w)) := by
    simp only [linSum, traceKer, Fintype.sum_prod_type]
  rw [hL, hT]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hY, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

end LinearForm

/-! ## Operators supported on a set of sites -/

section Support

theorem siteOp_mul_siteOp_apply {i j : Fin n} (hij : i ≠ j) (m m' : Matrix (Fin q) (Fin q) ℂ) (x y : Reg n q) :
    (siteOp i m * siteOp j m') x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then m (x i) (y i) * m' (x j) (y j) else 0 := by
  rw [siteOp_mul_apply, Finset.sum_eq_single (y i)]
  · rw [siteOp_apply, Function.update_of_ne hij.symm]
    have hiff : (∀ k, k ≠ j → Function.update x i (y i) k = y k) ↔ ∀ k, k ≠ i → k ≠ j → x k = y k := by
      constructor
      · intro h k hi hj
        have := h k hj
        rwa [Function.update_of_ne hi] at this
      · intro h k hj
        by_cases hi : k = i
        · subst hi; simp
        · rw [Function.update_of_ne hi]; exact h k hi hj
    simp only [hiff, mul_ite, mul_zero]
  · intro c _ hc
    rw [siteOp_apply, ite_eq_right, mul_zero]
    intro h
    have := h i hij
    rw [Function.update_self] at this
    exact hc this
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A two-site gate is a combination of products of one-site operators. -/
theorem embedGate_eq_sum (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    embedGate e u = ∑ p, ∑ p', u p p' •
      (siteOp e.1.1 (Matrix.single p.1 p'.1 1) * siteOp e.1.2 (Matrix.single p.2 p'.2 1)) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, siteOp_mul_siteOp_apply e.2, smul_eq_mul]
  rw [embedGate_apply]
  by_cases h : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k
  · simp only [ite_eq_left h]
    rw [Finset.sum_eq_single (x e.1.1, x e.1.2), Finset.sum_eq_single (y e.1.1, y e.1.2)]
    · simp
    · rintro ⟨a, b⟩ _ hab
      simp only [Matrix.single_apply]
      by_cases h1 : a = y e.1.1
      · have h2 : b ≠ y e.1.2 := fun h2 => hab (by rw [h1, h2])
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨a, b⟩ _ hab
      refine Finset.sum_eq_zero fun p' _ => ?_
      simp only [Matrix.single_apply]
      by_cases h1 : a = x e.1.1
      · have h2 : b ≠ x e.1.2 := fun h2 => hab (by rw [h1, h2])
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]

/-- An operator at one site is trivial at every other site. -/
theorem isTriv_siteOp {z v : Fin n} (h : z ≠ v) (m : Matrix (Fin q) (Fin q) ℂ) :
    IsTriv z (siteOp v m) := by
  intro m'
  change siteOp z m' * siteOp v m = siteOp v m * siteOp z m'
  ext x y
  rw [siteOp_mul_siteOp_apply h, siteOp_mul_siteOp_apply h.symm]
  by_cases H : ∀ k, k ≠ z → k ≠ v → x k = y k
  · have H' : ∀ k, k ≠ v → k ≠ z → x k = y k := fun k h1 h2 => H k h2 h1
    rw [ite_eq_left H, ite_eq_left H']
    exact mul_comm _ _
  · have H' : ¬∀ k, k ≠ v → k ≠ z → x k = y k := fun h => H fun k h1 h2 => h k h2 h1
    rw [ite_eq_right H, ite_eq_right H']

/-- An operator that is trivial at both sites of `e` commutes with the gates on `e`. -/
theorem commute_embedGate {e : Edge n} {A : Matrix (Reg n q) (Reg n q) ℂ} (h1 : IsTriv e.1.1 A)
    (h2 : IsTriv e.1.2 A) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) : Commute (embedGate e u) A := by
  rw [embedGate_eq_sum]
  refine Commute.sum_left _ _ _ fun p _ => Commute.sum_left _ _ _ fun p' _ => ?_
  exact ((h1 _).mul_left (h2 _)).smul_left _

/-- If no gate crosses the cut `A` and `X` is supported on `A`, then `U X U†` is supported on `A`: a gate inside `A`
does not touch the other sites, and a gate outside `A` commutes with `X`. -/
theorem isTriv_conj_circuit_of_uncrossed {A : Finset (Fin n)} : ∀ {L : ℕ} (S : Fin L → Edge n)
    (_ : ∀ t, (S t).1.1 ∈ A ↔ (S t).1.2 ∈ A) (g : Fin L → UG (Fin q × Fin q)) (X : Matrix (Reg n q) (Reg n q) ℂ)
    (_ : ∀ z ∉ A, IsTriv z X), ∀ z ∉ A, IsTriv z (circuit S g * X * (circuit S g)ᴴ)
  | 0, S, _, g, X, h, z, hz => by
    rw [circuit_zero]
    simpa using h z hz
  | L + 1, S, hS, g, X, h, z, hz => by
    obtain ⟨u, g', rfl⟩ : ∃ u g', g = Fin.cons u g' := ⟨g 0, fun k => g k.succ, (Fin.cons_self_tail g).symm⟩
    rw [circuit_cons]
    set V : Matrix (Reg n q) (Reg n q) ℂ := embedGate (S 0) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) with hV
    set W := circuit (fun k => S k.succ) g'
    have hassoc : W * V * X * (W * V)ᴴ = W * (V * X * Vᴴ) * Wᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    refine isTriv_conj_circuit_of_uncrossed (fun k => S k.succ) (fun t => hS t.succ) g' (V * X * Vᴴ) ?_ z hz
    intro z' hz'
    by_cases hm : (S 0).1.1 ∈ A
    · have hm' : (S 0).1.2 ∈ A := (hS 0).1 hm
      have hne1 : z' ≠ (S 0).1.1 := fun h' => hz' (h' ▸ hm)
      have hne2 : z' ≠ (S 0).1.2 := fun h' => hz' (h' ▸ hm')
      have h1 : IsTriv z' V := isTriv_embedGate hne1 hne2 _
      have h2 : IsTriv z' Vᴴ := by
        rw [hV, conjTranspose_embedGate]
        exact isTriv_embedGate hne1 hne2 _
      exact (h1.mul (h z' hz')).mul h2
    · have hm' : (S 0).1.2 ∉ A := fun h' => hm ((hS 0).2 h')
      have hc : V * X = X * V := (commute_embedGate (h _ hm) (h _ hm') _).eq
      have hu : V * Vᴴ = 1 := by
        have h' : V ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ) := by
          have := circuit_mem_unitary (fun _ : Fin 1 => S 0) (fun _ => u)
          simpa [circuit] using this
        exact (Unitary.mem_iff.1 h').2
      rw [hc, Matrix.mul_assoc, hu, Matrix.mul_one]
      exact h z' hz'

variable [NeZero q]

theorem siteAvg_of_isTriv {z : Fin n} {Y : Matrix (Reg n q) (Reg n q) ℂ}
    (h : IsTriv z Y) : siteAvg z Y = Y := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  ext i j
  simp only [siteAvg, Matrix.of_apply]
  by_cases hij : i z = j z
  · have hc : ∀ c : Fin q, Y (Function.update i z c) (Function.update j z c) = Y i j := by
      intro c
      have e1 : (siteOp z (Matrix.single (i z) c 1) * Y) i (Function.update j z c) =
          Y (Function.update i z c) (Function.update j z c) := by
        rw [siteOp_mul_apply, Finset.sum_eq_single c]
        · have h1 : i z = i z ∧ c = c := ⟨rfl, rfl⟩
          rw [Matrix.single_apply, ite_eq_left h1, one_mul]
        · intro d _ hd
          have h1 : ¬(i z = i z ∧ c = d) := fun h' => hd h'.2.symm
          rw [Matrix.single_apply, ite_eq_right h1, zero_mul]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
      have e2 : (Y * siteOp z (Matrix.single (i z) c 1)) i (Function.update j z c) =
          Y i j := by
        rw [mul_siteOp_apply, Finset.sum_eq_single (i z)]
        · have h1 : i z = i z ∧ c = Function.update j z c z :=
            ⟨rfl, by rw [Function.update_self]⟩
          rw [Matrix.single_apply, ite_eq_left h1, mul_one, Function.update_idem, hij,
            Function.update_eq_self]
        · intro d _ hd
          have h1 : ¬(i z = d ∧ c = Function.update j z c z) := fun h' => hd h'.1.symm
          rw [Matrix.single_apply, ite_eq_right h1, mul_zero]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
      have h0 := congrFun (congrFun (h (Matrix.single (i z) c 1)).eq i) (Function.update j z c)
      exact e1.symm.trans (h0.trans e2)
    rw [ite_eq_left hij, Finset.sum_congr rfl fun c _ => hc c, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hq0]
  · rw [ite_eq_right hij, h.apply_eq_zero hij]

/-- An operator that is trivial at `z` has no component on the Pauli strings that are not the
identity at `z`. -/
theorem pc_eq_zero_of_isTriv {z : Fin n} {Y : Matrix (Reg n q) (Reg n q) ℂ}
    (h : IsTriv z Y) {s : PString n q} (hs : s z ≠ 0) : MixedLower.pc Y s = 0 := by
  have h1 := MixedLower.hsSq_sub_siteAvg z Y
  have h2 : hsSq (0 : Matrix (Reg n q) (Reg n q) ℂ) = 0 := by simp [hsSq]
  rw [siteAvg_of_isTriv h, sub_self, h2] at h1
  have h3 := (mul_eq_zero.1 h1.symm).resolve_left
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg ‖MixedLower.pc Y t‖).1 h3 s
    (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩)
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4)

/-- **Parseval for an operator supported on `A`**: only the Pauli strings on `A` contribute. -/
theorem sum_norm_trace_sq {A : Finset (Fin n)} {Y : Matrix (Reg n q) (Reg n q) ℂ}
    (hY : ∀ z ∉ A, IsTriv z Y) :
    ∑ s ∈ MixedLower.trivialOn q Aᶜ, ‖((pauli s)ᴴ * Y).trace‖ ^ 2 = (q : ℝ) ^ n * hsSq Y := by
  have hq0 : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have htr : ∀ s : PString n q, ((pauli s)ᴴ * Y).trace = (q : ℂ) ^ n * MixedLower.pc Y s := by
    intro s
    rw [MixedLower.pc, mul_inv_cancel_left₀ hq0]
  have hsub : ∑ s ∈ MixedLower.trivialOn q Aᶜ, ‖MixedLower.pc Y s‖ ^ 2 =
      ∑ s, ‖MixedLower.pc Y s‖ ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    obtain ⟨z, hz, hsz⟩ : ∃ z, z ∈ Aᶜ ∧ s z ≠ 0 := by
      by_contra hcon
      exact hs (Finset.mem_filter.2
        ⟨Finset.mem_univ s, fun z hz => not_not.1 fun h => hcon ⟨z, hz, h⟩⟩)
    rw [pc_eq_zero_of_isTriv (hY z (Finset.mem_compl.1 hz)) hsz, norm_zero, zero_pow two_ne_zero]
  have hP := MixedLower.hsSq_sum_smul (MixedLower.pc Y) Finset.univ
  rw [MixedLower.sum_pc_smul] at hP
  calc ∑ s ∈ MixedLower.trivialOn q Aᶜ, ‖((pauli s)ᴴ * Y).trace‖ ^ 2
      = ∑ s ∈ MixedLower.trivialOn q Aᶜ, ((q : ℝ) ^ n) ^ 2 * ‖MixedLower.pc Y s‖ ^ 2 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [htr, norm_mul, mul_pow, norm_pow, Complex.norm_natCast]
    _ = (q : ℝ) ^ n * hsSq Y := by
        rw [← Finset.mul_sum, hsub, hP]
        ring

/-- There are `q^(2a)` Pauli strings on `A`. -/
theorem card_trivialOn_compl (A : Finset (Fin n)) :
    ((MixedLower.trivialOn q Aᶜ).card : ℝ) = ((q : ℝ) ^ A.card) ^ 2 := by
  have hA : A.card ≤ n := by simpa using A.card_le_univ
  have h : n - Aᶜ.card = A.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  rw [MixedLower.card_trivialOn, h, Nat.cast_pow, Nat.cast_mul, mul_pow, sq]

end Support

/-! ## The operator at one site -/

section CutOp

/-- The operator `|a⟩⟨b|` at the site `v`, as a product `J₁ J₀†` of isometries. -/
def cutOp (v : Fin n) (a b : Fin q) : Matrix (Reg n q) (Reg n q) ℂ :=
  inc (siteIns v a) * (inc (siteIns v b))ᴴ

theorem eq_siteIns_iff {v : Fin n} {a : Fin q} {x : Reg n q} {w : OffReg q v} :
    x = siteIns v a w ↔ a = x v ∧ w = (fun j => x j.1 : OffReg q v) := by
  constructor
  · intro h
    constructor
    · rw [h, siteIns_self]
    · funext j
      rw [h]
      exact (siteIns_of_ne a w j.2).symm
  · rintro ⟨h1, h2⟩
    funext j
    by_cases h : j = v
    · rw [h, siteIns_self, h1]
    · rw [siteIns_of_ne a w h]
      exact (congrFun h2 ⟨j, h⟩).symm

private theorem sum_ite_eq_and {α : Type*} [Fintype α] [DecidableEq α] (r : α)
    (Q : Prop) [Decidable Q] :
    ∑ w, (if w = r ∧ Q then (1 : ℂ) else 0) = if Q then 1 else 0 := by
  by_cases hQ : Q <;> simp [hQ]

theorem cutOp_eq_siteOp (v : Fin n) (a b : Fin q) :
    cutOp v a b = siteOp v (Matrix.single a b 1) := by
  ext x y
  have hterm : ∀ w : OffReg q v, inc (siteIns v a) x w * (inc (siteIns v b))ᴴ w y =
      if w = (fun j => x j.1 : OffReg q v) ∧ (a = x v ∧ b = y v ∧ ∀ k, k ≠ v → x k = y k)
        then (1 : ℂ) else 0 := by
    intro w
    have h1 : (x = siteIns v a w ∧ y = siteIns v b w) ↔
        (w = (fun j => x j.1 : OffReg q v) ∧ (a = x v ∧ b = y v ∧ ∀ k, k ≠ v → x k = y k)) := by
      rw [eq_siteIns_iff, eq_siteIns_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨h2, h1, h3, fun k hk => congrFun (h2.symm.trans h4) ⟨k, hk⟩⟩
      · rintro ⟨h2, h1, h3, h4⟩
        exact ⟨⟨h1, h2⟩, h3, h2.trans (funext fun j => h4 j.1 j.2)⟩
    refine Eq.trans ?_ (if_congr h1 rfl rfl)
    change (if x = siteIns v a w then (1 : ℂ) else 0) *
      star (if y = siteIns v b w then (1 : ℂ) else 0) = _
    by_cases ha : x = siteIns v a w
    · by_cases hb : y = siteIns v b w
      · have hab : x = siteIns v a w ∧ y = siteIns v b w := ⟨ha, hb⟩
        rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left hab, star_one, one_mul]
      · have hab : ¬(x = siteIns v a w ∧ y = siteIns v b w) := fun h => hb h.2
        rw [ite_eq_right hb, ite_eq_right hab, star_zero, mul_zero]
    · have hab : ¬(x = siteIns v a w ∧ y = siteIns v b w) := fun h => ha h.1
      rw [ite_eq_right ha, ite_eq_right hab, zero_mul]
  have hR : siteOp v (Matrix.single a b (1 : ℂ)) x y =
      if a = x v ∧ b = y v ∧ ∀ k, k ≠ v → x k = y k then (1 : ℂ) else 0 := by
    rw [siteOp_apply, Matrix.single_apply]
    by_cases h1 : ∀ k, k ≠ v → x k = y k
    · by_cases h2 : a = x v ∧ b = y v
      · have h3 : a = x v ∧ b = y v ∧ ∀ k, k ≠ v → x k = y k := ⟨h2.1, h2.2, h1⟩
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
      · have h3 : ¬(a = x v ∧ b = y v ∧ ∀ k, k ≠ v → x k = y k) := fun h => h2 ⟨h.1, h.2.1⟩
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
    · have h3 : ¬(a = x v ∧ b = y v ∧ ∀ k, k ≠ v → x k = y k) := fun h => h1 h.2.2
      rw [ite_eq_right h1, ite_eq_right h3]
  rw [cutOp, Matrix.mul_apply, Finset.sum_congr rfl fun w _ => hterm w, hR]
  exact sum_ite_eq_and _ _

/-- Conjugation by a unitary preserves the Hilbert–Schmidt norm. -/
theorem hsSq_conj_of_unitary {U : Matrix (Reg n q) (Reg n q) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Reg n q) ℂ) (X : Matrix (Reg n q) (Reg n q) ℂ) :
    hsSq (U * X * Uᴴ) = hsSq X := by
  have hU1 := Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hU
  apply Complex.ofReal_injective
  rw [MixedLower.ofReal_hsSq, MixedLower.ofReal_hsSq]
  have e1 : (U * X * Uᴴ)ᴴ * (U * X * Uᴴ) = U * (Xᴴ * ((Uᴴ * U) * X) * Uᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have e2 : (Xᴴ * X * Uᴴ) * U = Xᴴ * X * (Uᴴ * U) := by
    simp only [Matrix.mul_assoc]
  rw [e1, hU1, Matrix.one_mul, Matrix.trace_mul_comm, e2, hU1, Matrix.mul_one]

theorem hsSq_cutOp (v : Fin n) (a b : Fin q) : hsSq (cutOp v a b) = (q : ℝ) ^ (n - 1) := by
  apply Complex.ofReal_injective
  have e1 : (cutOp v a b)ᴴ * cutOp v a b =
      inc (siteIns v b) * (((inc (siteIns v a))ᴴ * inc (siteIns v a)) * (inc (siteIns v b))ᴴ) := by
    simp only [cutOp, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [MixedLower.ofReal_hsSq, e1, inc_conjTranspose_mul_self (siteIns_injective v a),
    Matrix.one_mul, Matrix.trace_mul_comm, inc_conjTranspose_mul_self (siteIns_injective v b),
    Matrix.trace_one, card_offReg, Nat.cast_pow, Complex.ofReal_pow, Complex.ofReal_natCast]

/-- If no gate crosses the cut `A` and `v ∈ A`, then `U X U†` is supported on `A`. -/
theorem isTriv_conj_cutOp {A : Finset (Fin n)} {L : ℕ} (S : Fin L → Edge n)
    (hS : ∀ t, (S t).1.1 ∈ A ↔ (S t).1.2 ∈ A) (g : Fin L → UG (Fin q × Fin q)) {v : Fin n}
    (hv : v ∈ A) (a b : Fin q) :
    ∀ z ∉ A, IsTriv z (circuit S g * cutOp v a b * (circuit S g)ᴴ) := by
  have hX : ∀ z ∉ A, IsTriv z (cutOp v a b) := by
    intro z hz
    rw [cutOp_eq_siteOp]
    have hzv : z ≠ v := by
      intro h
      rw [h] at hz
      exact hz hv
    exact isTriv_siteOp hzv _
  exact isTriv_conj_circuit_of_uncrossed S hS g (cutOp v a b) hX

end CutOp

/-! ## The test -/

section Test

/-- `q^(2n−1) / q^(2a)`: the mean of `|F_P|²` over the Pauli strings `P` on `a` sites, if no gate
crosses the cut. -/
def cutGain (n q a : ℕ) : ℝ := (((q : ℝ) ^ a) ^ 2)⁻¹ * ((q : ℝ) ^ n * (q : ℝ) ^ (n - 1))

theorem cutGain_pos (hq : 2 ≤ q) (n a : ℕ) : 0 < cutGain n q a := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact mul_pos (inv_pos.2 (pow_pos (pow_pos hq0 a) 2))
    (mul_pos (pow_pos hq0 n) (pow_pos hq0 (n - 1)))

theorem log_cutGain (hq : 2 ≤ q) (hn : 1 ≤ n) (a : ℕ) :
    Real.log (cutGain n q a) = (2 * ((n : ℝ) - a) - 1) * Real.log q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 : ((q : ℝ) ^ a) ^ 2 ≠ 0 := (pow_pos (pow_pos hq0 a) 2).ne'
  have h2 : (q : ℝ) ^ n ≠ 0 := (pow_pos hq0 n).ne'
  have h3 : (q : ℝ) ^ (n - 1) ≠ 0 := (pow_pos hq0 (n - 1)).ne'
  have l1 : Real.log (((q : ℝ) ^ a) ^ 2) = 2 * (a * Real.log q) := by
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  have l3 : Real.log ((q : ℝ) ^ (n - 1)) = ((n : ℝ) - 1) * Real.log q := by
    rw [Real.log_pow, Nat.cast_sub hn, Nat.cast_one]
  rw [cutGain, Real.log_mul (inv_ne_zero h1) (mul_ne_zero h2 h3), Real.log_inv, Real.log_mul h2 h3,
    l1, l3, Real.log_pow]
  ring

/-- The `k`-th power of a mean is at most the mean of the `k`-th powers. -/
theorem mean_pow_le {σ : Type*} (F : Finset σ) (hF : F.Nonempty) (f : σ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    ((F.card : ℝ)⁻¹ * ∑ i ∈ F, f i) ^ k ≤ (F.card : ℝ)⁻¹ * ∑ i ∈ F, f i ^ k := by
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hw : ∑ _i ∈ F, (F.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have h : (∑ i ∈ F, (F.card : ℝ)⁻¹ * f i) ^ k ≤ ∑ i ∈ F, (F.card : ℝ)⁻¹ * f i ^ k :=
    Real.pow_arith_mean_le_arith_mean_pow F (fun _ => (F.card : ℝ)⁻¹) f
      (fun _ _ => (inv_pos.2 hc).le) hw (fun i _ => hf i) k
  rwa [← Finset.mul_sum, ← Finset.mul_sum] at h

/-- The coefficients of `tr (P_s† U X U†)^k`, `X = |0⟩⟨1|` at the site `v`. -/
def cutVec (hq : 2 ≤ q) (v : Fin n) (k : ℕ) (s : PString n q) : PReg n q k k × PReg n q k k → ℂ :=
  linVec (traceKer (pauli s) (cutOp v (⟨0, by omega⟩ : Fin q) (⟨1, by omega⟩ : Fin q))) k

variable [NeZero q]

/-- **The Haar value of the test** is at most `4^k k!`, for every Pauli string. -/
theorem formAvg_haar_cutVec_le (hq : 2 ≤ q) (v : Fin n) (k : ℕ) (s : PString n q) :
    formAvg (haar (Reg n q)) (cutVec hq v k s) ≤ 4 ^ k * (k.factorial : ℝ) := by
  have h01 : (⟨0, by omega⟩ : Fin q) ≠ (⟨1, by omega⟩ : Fin q) := by
    intro h
    have h' : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hP : pauli s ∈ Matrix.unitaryGroup (Reg n q) ℂ := by
    rw [pauli_eq_pauliStr]
    exact Rqc.pauliStr_mem_unitary s
  rw [cutVec, formAvg_linVec]
  simp only [linSum_traceKer, cutOp]
  exact integral_conj_pow_le (siteIns_injective v _) (siteIns_injective v _) (siteIns_ne v h01) hP k

/-- The value of the test on one unitary circuit without a gate across the cut. -/
theorem cutGain_pow_le_circuit {A : Finset (Fin n)} {L : ℕ} (S : Fin L → Edge n)
    (hS : ∀ t, (S t).1.1 ∈ A ↔ (S t).1.2 ∈ A) (g : Fin L → UG (Fin q × Fin q)) {v : Fin n}
    (hv : v ∈ A) (a b : Fin q) (k : ℕ) :
    cutGain n q A.card ^ k ≤ ((MixedLower.trivialOn q Aᶜ).card : ℝ)⁻¹ *
      ∑ s ∈ MixedLower.trivialOn q Aᶜ,
        ‖linSum (traceKer (pauli s) (cutOp v a b)) (circuit S g)‖ ^ (2 * k) := by
  have hne : (MixedLower.trivialOn q Aᶜ : Finset (PString n q)).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
  have h1 := sum_norm_trace_sq (isTriv_conj_cutOp S hS g hv a b)
  rw [hsSq_conj_of_unitary (circuit_mem_unitary S g), hsSq_cutOp] at h1
  have h2 := mean_pow_le (MixedLower.trivialOn q Aᶜ) hne
    (fun s => ‖((pauli s)ᴴ * (circuit S g * cutOp v a b * (circuit S g)ᴴ)).trace‖ ^ 2)
    (fun _ => sq_nonneg _) k
  have h3 : cutGain n q A.card = ((MixedLower.trivialOn q Aᶜ).card : ℝ)⁻¹ *
      ∑ s ∈ MixedLower.trivialOn q Aᶜ,
        ‖((pauli s)ᴴ * (circuit S g * cutOp v a b * (circuit S g)ᴴ)).trace‖ ^ 2 := by
    rw [h1, card_trivialOn_compl, cutGain]
  rw [h3]
  refine h2.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [linSum_traceKer, ← pow_mul]

/-- **No gate across the cut**: the test, averaged over the gates, is at least `cutGain^k`. -/
theorem cutGain_pow_le (hq : 2 ≤ q) {A : Finset (Fin n)} {L : ℕ} (S : Fin L → Edge n)
    (hS : ∀ t, (S t).1.1 ∈ A ↔ (S t).1.2 ∈ A) {v : Fin n} (hv : v ∈ A) (k : ℕ) :
    cutGain n q A.card ^ k ≤ ((MixedLower.trivialOn q Aᶜ).card : ℝ)⁻¹ *
      ∑ s ∈ MixedLower.trivialOn q Aᶜ, formAvg (circuitLaw q S) (cutVec hq v k s) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : PString n q → (Reg n q × Reg n q) × (Reg n q × Reg n q) → ℂ, κ = fun s =>
    traceKer (pauli s) (cutOp v (⟨0, by omega⟩ : Fin q) (⟨1, by omega⟩ : Fin q)) := ⟨_, rfl⟩
  have hint : ∀ s, Integrable
      (fun g : Fin L → UG (Fin q × Fin q) => ‖linSum (κ s) (circuit S g)‖ ^ (2 * k))
      (gateMeasure q L) := fun s =>
    integrable_gate_of_continuous
      ((continuous_norm_linSum_pow (κ s) (2 * k)).comp (continuous_circuit S))
  have hval : ∀ s, formAvg (circuitLaw q S) (cutVec hq v k s) =
      ∫ g, ‖linSum (κ s) (circuit S g)‖ ^ (2 * k) ∂gateMeasure q L := by
    intro s
    have h1 : cutVec hq v k s = linVec (κ s) k := by
      subst hκ
      rfl
    rw [h1, formAvg_linVec, integral_circuitLaw S (continuous_norm_linSum_pow (κ s) (2 * k))]
  calc cutGain n q A.card ^ k =
      ∫ _g : Fin L → UG (Fin q × Fin q), cutGain n q A.card ^ k ∂gateMeasure q L := by
        rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ g, ((MixedLower.trivialOn q Aᶜ).card : ℝ)⁻¹ *
          ∑ s ∈ MixedLower.trivialOn q Aᶜ,
            ‖linSum (κ s) (circuit S g)‖ ^ (2 * k) ∂gateMeasure q L := by
        refine integral_mono (integrable_const _)
          ((integrable_finsetSum _ fun s _ => hint s).const_mul _) fun g => ?_
        rw [hκ]
        exact cutGain_pow_le_circuit S hS g hv _ _ k
    _ = ((MixedLower.trivialOn q Aᶜ).card : ℝ)⁻¹ *
          ∑ s ∈ MixedLower.trivialOn q Aᶜ, formAvg (circuitLaw q S) (cutVec hq v k s) := by
        rw [integral_const_mul, integral_finsetSum _ fun s _ => hint s]
        simp only [hval]

/-- With probability `(1 − cutW w A)^T` no gate crosses the cut. -/
theorem pow_mul_cutGain_le (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) (T : ℕ) {A : Finset (Fin n)} {v : Fin n} (hv : v ∈ A) (k : ℕ) :
    (1 - cutW w A) ^ T * cutGain n q A.card ^ k ≤ ((MixedLower.trivialOn q Aᶜ).card : ℝ)⁻¹ *
      ∑ s ∈ MixedLower.trivialOn q Aᶜ, formAvg (randomEdgeLaw q w T) (cutVec hq v k s) := by
  have hinv : (0 : ℝ) ≤ ((MixedLower.trivialOn q Aᶜ : Finset (PString n q)).card : ℝ)⁻¹ :=
    inv_nonneg.2 (Nat.cast_nonneg _)
  have hrand : ∀ s, formAvg (randomEdgeLaw q w T) (cutVec hq v k s) =
      ∑ S : Fin T → Edge n, schedWeight w S * formAvg (circuitLaw q S) (cutVec hq v k s) :=
    fun s => formAvg_randomEdgeLaw_linVec hw0 T _ k
  calc (1 - cutW w A) ^ T * cutGain n q A.card ^ k
      ≤ ∑ S : Fin T → Edge n, schedWeight w S * (((MixedLower.trivialOn q Aᶜ).card : ℝ)⁻¹ *
          ∑ s ∈ MixedLower.trivialOn q Aᶜ, formAvg (circuitLaw q S) (cutVec hq v k s)) := by
        rw [← RelativeOrder.sum_uncrossed T w hw1 A, Finset.sum_mul]
        refine Finset.sum_le_sum fun S _ => ?_
        split_ifs with hS
        · exact mul_le_mul_of_nonneg_left (cutGain_pow_le hq S hS hv k) (schedWeight_nonneg w hw0 S)
        · rw [zero_mul]
          exact mul_nonneg (schedWeight_nonneg w hw0 S)
            (mul_nonneg hinv (Finset.sum_nonneg fun s _ => formAvg_nonneg _ _))
    _ = ((MixedLower.trivialOn q Aᶜ).card : ℝ)⁻¹ *
          ∑ s ∈ MixedLower.trivialOn q Aᶜ, formAvg (randomEdgeLaw q w T) (cutVec hq v k s) := by
        simp only [hrand, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun S _ => by ring

/-- **The inequality behind the statements**: `(1 − c)^T q^(k (2(n − a) − 1)) ≤ C 4^k k!`, and
`C > 0`. -/
theorem pow_mul_cutGain_le_haar (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {T k : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty)
    (hlt : cutW w A < 1) {C : ℝ} (hC : SecRelUpper (iidLawW n q w T) k k C) :
    0 < C ∧ (1 - cutW w A) ^ T * cutGain n q A.card ^ k ≤ C * (4 ^ k * (k.factorial : ℝ)) := by
  obtain ⟨v, hv⟩ := hA
  have hprob := ApproxDesign.isProbabilityMeasure_randomEdgeLaw (q := q) hw0 hw1 T
  have hsec := ((isLawOf_randomEdgeLaw hw0 T).secRelUpper_iff k k C).1 hC
  have hcard : (0 : ℝ) < ((MixedLower.trivialOn q Aᶜ : Finset (PString n q)).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩)
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((MixedLower.trivialOn q Aᶜ : Finset (PString n q)).card : ℝ)⁻¹ *
    ∑ s ∈ MixedLower.trivialOn q Aᶜ, formAvg (haar (Reg n q)) (cutVec hq v k s) := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by
    rw [hH]
    exact mul_nonneg (inv_pos.2 hcard).le (Finset.sum_nonneg fun s _ => formAvg_nonneg _ _)
  have hH1 : H ≤ 4 ^ k * (k.factorial : ℝ) := by
    rw [hH, inv_mul_le_iff₀ hcard]
    refine (Finset.sum_le_sum fun s _ => formAvg_haar_cutVec_le hq v k s).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h : (1 - cutW w A) ^ T * cutGain n q A.card ^ k ≤ C * H := by
    refine (pow_mul_cutGain_le hq hw0 hw1 T hv k).trans ?_
    have hs : ∑ s ∈ MixedLower.trivialOn q Aᶜ, formAvg (randomEdgeLaw q w T) (cutVec hq v k s) ≤
        C * ∑ s ∈ MixedLower.trivialOn q Aᶜ, formAvg (haar (Reg n q)) (cutVec hq v k s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => hsec _
    rw [hH, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs (inv_pos.2 hcard).le
  have hpos : 0 < (1 - cutW w A) ^ T * cutGain n q A.card ^ k :=
    mul_pos (pow_pos (sub_pos.2 hlt) T) (pow_pos (cutGain_pos hq n A.card) k)
  have hC0 : 0 < C := pos_of_mul_pos_left (hpos.trans_le h) hH0
  exact ⟨hC0, h.trans (mul_le_mul_of_nonneg_left hH1 hC0.le)⟩

end Test

/-! ## The bounds -/

/-- **Independent random edges** (`StrongRelIidCutOrder`). -/
theorem strongRelIidCutOrder : StrongRelIidCutOrder := by
  intro n q k T w A C hq hA hw0 hw1 hC
  have : NeZero q := ⟨by omega⟩
  have hn : 1 ≤ n := by
    obtain ⟨v, -⟩ := hA
    have := v.2
    omega
  rcases (cutW_le_one hw0 hw1 A).lt_or_eq with hlt | heq
  swap
  · rw [heq, sub_self, zero_mul, one_mul]
    exact Nat.cast_nonneg _
  obtain ⟨hC0, h⟩ := pow_mul_cutGain_le_haar hq hw0 hw1 hA hlt hC
  have hpos : 0 < 1 - cutW w A := sub_pos.mpr hlt
  have hpow : 0 < (1 - cutW w A) ^ T := pow_pos hpos T
  have hG : 0 < cutGain n q A.card ^ k := pow_pos (cutGain_pos hq n A.card) k
  have hF : 0 < 4 ^ k * (k.factorial : ℝ) :=
    mul_pos (by positivity) (by exact_mod_cast k.factorial_pos)
  have hlog := Real.log_le_log (mul_pos hpow hG) h
  rw [Real.log_mul hpow.ne' hG.ne', Real.log_mul hC0.ne' hF.ne', Real.log_pow, Real.log_pow,
    log_cutGain hq hn] at hlog
  have hfac := log_four_pow_mul_factorial_le k
  have hmain : k * ((2 * ((n : ℝ) - A.card) - 1) * Real.log q - Real.log (4 * k)) - Real.log C ≤
      -(T * Real.log (1 - cutW w A)) := by
    linarith only [hlog, hfac]
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : -cutW w A ≤ (1 - cutW w A) * Real.log (1 - cutW w A) := by
    have := mul_le_mul_of_nonneg_left h1 hpos.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hpos.ne', sub_sub_cancel_left] at this
  have h3 := mul_le_mul_of_nonneg_left hmain hpos.le
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) T)
  linear_combination h3 + h4

/-- **Uniformly random edges of a graph** (`StrongRelGraphCutOrder`). -/
theorem strongRelGraphCutOrder : StrongRelGraphCutOrder := by
  intro n q k T G _ A C hq hA hE hC
  have h := strongRelIidCutOrder n q k T (reW G) A C hq hA (reW_nonneg G)
    (RelativeOrder.sum_reW G hE) hC
  have hER : (0 : ℝ) < (reE G : ℝ) := by exact_mod_cast hE
  rw [RelativeOrder.cutW_reW] at h
  have h' := mul_le_mul_of_nonneg_left h hER.le
  have e1 : (reE G : ℝ) * (1 - (cutEdges G A : ℝ) / (reE G : ℝ)) = (reE G : ℝ) - cutEdges G A := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hER.ne']
  have e2 : (reE G : ℝ) * ((cutEdges G A : ℝ) / (reE G : ℝ)) = cutEdges G A :=
    mul_div_cancel₀ _ hER.ne'
  rw [← mul_assoc, ← mul_assoc, e1, e2] at h'
  exact h'

/-- A cut and its complement are crossed with the same probability. -/
theorem cutW_compl_eq {n : ℕ} (w : Edge n → ℝ) (A : Finset (Fin n)) : cutW w Aᶜ = cutW w A := by
  unfold cutW
  refine Finset.sum_congr (Finset.filter_congr fun e _ => ?_) fun _ _ => rfl
  simp only [IsConflict, Finset.mem_compl, not_not]
  tauto

/-- One side of a cut has at most `n/2` sites. -/
theorem exists_small_side {n : ℕ} (w : Edge n → ℝ) {A : Finset (Fin n)} (hA : A.Nonempty)
    (hA' : A ≠ Finset.univ) :
    ∃ B : Finset (Fin n), B.Nonempty ∧ 2 * B.card ≤ n ∧ cutW w B = cutW w A := by
  have hcc : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
  by_cases h : 2 * A.card ≤ n
  · exact ⟨A, hA, h, rfl⟩
  · have hlt : A.card < n := by simpa using (Finset.card_lt_iff_ne_univ A).2 hA'
    exact ⟨Aᶜ, Finset.card_pos.1 (by omega), by omega, cutW_compl_eq w A⟩

/-- **The bound from one cut**, for one sector `(k, k)`; `A` is the smaller side. -/
theorem cut_order_of_secRelUpper {n q k T : ℕ} {w : Edge n → ℝ} {A : Finset (Fin n)} {C : ℝ}
    (hq : 2 ≤ q) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hA : A.Nonempty)
    (hcard : 2 * A.card ≤ n) (hC : SecRelUpper (iidLawW n q w T) k k C) :
    (1 - cutW w A) * (k * (((n : ℝ) - 1) * Real.log q - Real.log (4 * k)) - Real.log C) ≤
      cutW w A * T := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (cutW_le_one hw0 hw1 A)))
    (strongRelIidCutOrder n q k T w A C hq hA hw0 hw1 hC)
  have hL : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hcardR : 2 * (A.card : ℝ) ≤ n := by exact_mod_cast hcard
  have h1 : ((n : ℝ) - 1) * Real.log q ≤ (2 * ((n : ℝ) - A.card) - 1) * Real.log q :=
    mul_le_mul_of_nonneg_right (by linarith only [hcardR]) hL
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)
  linarith only [h2]

/-- A larger constant gives a weaker condition on the upper half of the relative error. -/
theorem secRelUpper_mono {n q k T : ℕ} {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {C C' : ℝ} (hCC : C ≤ C') (hC : SecRelUpper (iidLawW n q w T) k k C) :
    SecRelUpper (iidLawW n q w T) k k C' := by
  have hprob := ApproxDesign.isProbabilityMeasure_randomEdgeLaw (q := q) hw0 hw1 T
  have h := ((isLawOf_randomEdgeLaw hw0 T).secRelUpper_iff k k C).1 hC
  exact ((isLawOf_randomEdgeLaw hw0 T).secRelUpper_iff k k C').2 fun z =>
    (h z).trans (mul_le_mul_of_nonneg_right hCC (formAvg_nonneg _ z))

/-- The arithmetic of the simple form: `x = (n − 1) log q`, `m = log (2t)`, `l = log (4K)`,
`b = log 2`. -/
theorem bracket_ge {K t x m l b : ℝ} (hK : 1 ≤ K) (ht : t ≤ 3 * K) (hl : l ≤ m) (hm : 2 * m ≤ x)
    (hb : 2 * b ≤ m) (hb0 : 0 ≤ b) : t * x / 12 ≤ K * (x - l) - b := by
  have hx : 0 ≤ x := by linarith only [hm, hb, hb0]
  have h1 : K * (x / 2) ≤ K * (x - l) :=
    mul_le_mul_of_nonneg_left (by linarith only [hl, hm]) (by linarith only [hK])
  have h2 : 1 * (x / 4) ≤ K * (x / 4) := mul_le_mul_of_nonneg_right hK (by linarith only [hx])
  have h3 : t * (x / 12) ≤ 3 * K * (x / 12) := mul_le_mul_of_nonneg_right ht (by linarith only [hx])
  linarith only [h1, h2, h3, hm, hb]

/-- **The simple form for one cut** that a gate crosses with probability at most `2/3`; `A` is the
smaller side. -/
theorem linear_of_secRelUpper {n q t T : ℕ} {w : Edge n → ℝ} {A : Finset (Fin n)} {ε : ℝ}
    (hq : 2 ≤ q) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hA : A.Nonempty)
    (hcard : 2 * A.card ≤ n) (hc : cutW w A ≤ 2 / 3) (hn3 : 3 ≤ n) (ht2 : 2 ≤ t)
    (htq : 4 * t ^ 2 ≤ q ^ (n - 1)) (hε : ε ≤ 1)
    (hC : ∀ k : ℕ, 2 * k ≤ t → SecRelUpper (iidLawW n q w T) k k (1 + ε)) :
    Real.log q / 54 * (n * t) ≤ cutW w A * T := by
  obtain ⟨K, hK1, hKt, htK⟩ : ∃ K : ℕ, 1 ≤ K ∧ 2 * K ≤ t ∧ t ≤ 3 * K :=
    ⟨t / 2, by omega, by omega, by omega⟩
  have h := cut_order_of_secRelUpper hq hw0 hw1 hA hcard
    (secRelUpper_mono hw0 hw1 (by linarith only [hε] : 1 + ε ≤ 2) (hC K hKt))
  -- the logarithms
  have hL : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hKtR : 2 * (K : ℝ) ≤ t := by exact_mod_cast hKt
  have htKR : (t : ℝ) ≤ 3 * K := by exact_mod_cast htK
  have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hl : Real.log (4 * (K : ℝ)) ≤ Real.log (2 * (t : ℝ)) :=
    Real.log_le_log (by linarith only [hKR]) (by linarith only [hKtR])
  have hm : 2 * Real.log (2 * (t : ℝ)) ≤ ((n : ℝ) - 1) * Real.log q := by
    have h1 : (2 * (t : ℝ)) ^ 2 ≤ (q : ℝ) ^ (n - 1) := by
      have h2 : 4 * (t : ℝ) ^ 2 ≤ (q : ℝ) ^ (n - 1) := by exact_mod_cast htq
      rw [mul_pow]
      linarith only [h2]
    have h3 := Real.log_le_log (pow_pos (by linarith only [htR] : (0 : ℝ) < 2 * t) 2) h1
    rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h3
  have hb : 2 * Real.log 2 ≤ Real.log (2 * (t : ℝ)) := by
    have h1 : Real.log ((2 : ℝ) ^ 2) = 2 * Real.log 2 := by rw [Real.log_pow, Nat.cast_ofNat]
    rw [← h1]
    exact Real.log_le_log (by norm_num) (by linarith only [htR])
  have hbr := bracket_ge hKR htKR hl hm hb (Real.log_nonneg one_le_two)
  -- the number of gates
  have hx : (n : ℝ) * Real.log q * (2 / 3) ≤ ((n : ℝ) - 1) * Real.log q := by
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith only [hn3R] : (n : ℝ) * (2 / 3) ≤ (n : ℝ) - 1) hL
    linarith only [h1]
  have hbr2 : (t : ℝ) * (n * Real.log q) / 18 ≤
      K * (((n : ℝ) - 1) * Real.log q - Real.log (4 * K)) - Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_left hx (by linarith only [htR] : (0 : ℝ) ≤ t)
    linarith only [h1, hbr]
  have hnn : 0 ≤ (t : ℝ) * (n * Real.log q) / 18 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hL)) (by norm_num)
  have hEc : (1 : ℝ) / 3 ≤ 1 - cutW w A := by linarith only [hc]
  have hfin : (1 : ℝ) / 3 * ((t : ℝ) * (n * Real.log q) / 18) ≤ cutW w A * T :=
    (mul_le_mul hEc hbr2 hnn ((by norm_num : (0 : ℝ) ≤ 1 / 3).trans hEc)).trans h
  linarith only [hfin]

end StrongKDesign.StrongRelativeOrder

/-! ## Designs -/

namespace StrongKDesign

open StrongDesign StrongRelativeOrder
open ApproxDesign (IsStrongRelativeDesign randomEdgeLaw)

/-- **Independent random edges, for every cut** (`StrongRelCutOrder`). -/
theorem strongRelCutOrder : StrongRelCutOrder := by
  intro n q t T w A ε hq hw0 hw1 hA hA' hD
  have hC : ∀ k : ℕ, 2 * k ≤ t → SecRelUpper (iidLawW n q w T) k k (1 + ε) := fun k hk =>
    ((isStrongRelativeDesign_randomEdgeLaw_iff (by omega) hw0 hw1 T t ε).1 hD k k (by omega)).2
  obtain ⟨B, hB, hcard, hcut⟩ := exists_small_side w hA hA'
  rw [← hcut]
  refine ⟨fun k hk => cut_order_of_secRelUpper hq hw0 hw1 hB hcard (hC k hk), ?_⟩
  intro hn3 ht2 htq hε
  rcases le_or_gt (cutW w B) (2 / 3) with hc | hc
  · exact linear_of_secRelUpper hq hw0 hw1 hB hcard hc hn3 ht2 htq hε hC
  · -- some site is hit less often than the cut is crossed
    obtain ⟨x, hx⟩ := exists_cutW_singleton_le hn3 hw0 hw1
    refine (linear_of_secRelUpper hq hw0 hw1 (Finset.singleton_nonempty x)
      (by rw [Finset.card_singleton]; omega) hx hn3 ht2 htq hε hC).trans ?_
    exact mul_le_mul_of_nonneg_right (hx.trans hc.le) (Nat.cast_nonneg _)

/-- **Random edges of a connected graph, in terms of the smallest cut** (`StrongRelMinCutOrder`):
`strongRelCutOrder` for the uniform weight and a smallest cut. -/
theorem strongRelMinCutOrder : StrongRelMinCutOrder := by
  intro n q t T c G _ ε hq hn hconn hc hD
  have hER : (0 : ℝ) < (reE G : ℝ) := by exact_mod_cast reE_pos hn hconn
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (cut_facts hn hconn hc).1
  obtain ⟨-, A, hA, hA', hcard⟩ := hc
  have hcut : cutW (reW G) A = (c : ℝ) / (reE G : ℝ) := by
    rw [RelativeOrder.cutW_reW, show cutEdges G A = c from hcard]
  obtain ⟨h1, h2⟩ := strongRelCutOrder n q t T (reW G) A ε hq (reW_nonneg G)
    (RelativeOrder.sum_reW G (reE_pos hn hconn)) hA hA' hD
  rw [hcut] at h1 h2
  constructor
  · intro k hk
    have h := mul_le_mul_of_nonneg_left (h1 k hk) hER.le
    have e1 : (reE G : ℝ) * (1 - (c : ℝ) / (reE G : ℝ)) = (reE G : ℝ) - c := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hER.ne']
    have e2 : (reE G : ℝ) * ((c : ℝ) / (reE G : ℝ)) = c := mul_div_cancel₀ _ hER.ne'
    rwa [← mul_assoc, ← mul_assoc, e1, e2] at h
  · intro hn3 ht2 htq hε
    have h := h2 hn3 ht2 htq hε
    have e : Real.log q / 54 * ((reE G : ℝ) / c) * (n * t) =
        Real.log q / 54 * (n * t) * (reE G : ℝ) / c := by ring
    rw [e, div_le_iff₀ hc0]
    rw [div_mul_eq_mul_div (c : ℝ), le_div_iff₀ hER] at h
    linarith only [h]

end StrongKDesign

end

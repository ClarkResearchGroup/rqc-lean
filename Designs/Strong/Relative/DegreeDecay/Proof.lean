import Designs.KCopies.Step2GatesToRegion.PathGapBasic
import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Strong.Relative.BrickworkDesign
import Designs.Strong.Relative.DegreeDecay.Arithmetic
import RqcLean.Haar.DegreeFiltration
import RqcLean.Haar.Weingarten.TracelessTwirl

/-!
# Strong designs from the decay of two brickwork layers on traceless operators

Suppose that two consecutive brickwork layers have Hilbert–Schmidt norm at most `C (1 + j)^(-c)` on traceless operators
on `j` copies (`BrickworkDegreeDecay q C c`). Then brickwork of depth of order `n k / log (1 + k) + log (1/ε)` is a
strong `k`-design with relative error `ε`. This is `StrongRelOfDegreeDecay` in
`Designs/Strong/Relative/DegreeDecay/Statement.lean`. For qubits the hypothesis is `Theorem19`.

## Proof

* **Two layers.** The Haar average of a traceless operator on `j ≥ 1` copies is `0`, so by `brickworkBound_two_overlap`
  two layers have norm at most `exp (-g)` on traceless operators, with `g = brickRate q`. Together with the hypothesis
  the norm is at most `b_j = min (exp (-g)) (C (1 + j)^(-c))` (`degreeNorm`). The layers are orthogonal projections for
  the Hilbert–Schmidt inner product and preserve tracelessness, so the bound holds for both orders of the two layers.
* **`T` layers.** After the first layer the current operator is fixed by the average over the last layer, so each
  further layer decreases the norm by the factor `b_j`. This gives `b_j^(T - 1)`.
* **The circuit.** The average of `U^{⊗j} X (U^{⊗j})ᴴ` over the circuit is the composition of the averages over its
  gates.
* **The error.** By `Rqc.abs_integral_normSq_sub_haar_le` the relative error is at most
  `∑_{j = 1}^k q^(4 n j) b_j^(T - 1)`, and this is at most `ε` by `sum_pow_mul_pow_le_of_depth`.

## Main results

* `hsN_comp_swap_le`: exchange of two Hilbert–Schmidt projections in a norm bound on an invariant set;
* `groupTwirl_circuitLaw`: the average over a circuit is the composition of the averages over its gates;
* `isStrongRelativeDesign_of_isTraceless_bound`: strong relative error of any law on the unitary group from its norms on
  traceless operators;
* `hsN_groupTwirl_chainBrickwork_le`: the norm of `T` layers on traceless operators is at most `b_j^(T - 1)`;
* **`strongRelOfDegreeDecay : StrongRelOfDegreeDecay`**;
* **`theorem19_imp`**: `Theorem19` implies `StrongRelBrickworkQubits`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign hiding Experiment
open ApproxDesign (IsStrongRelativeDesign circuitLaw circuitUnitary continuous_circuitUnitary circuitLaw_eq_map)
open Rqc (tpowι tpowRepι groupTwirl IsHSProjection listComp)
open Rqc.Weingarten (IsTraceless)

/-! ## Hilbert–Schmidt projections -/

section Projections

variable {ι : Type*} [Fintype ι]

/-- A Hilbert–Schmidt projection does not increase the norm. -/
theorem hsN_proj_le {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsHSProjection E) (X : Matrix ι ι ℂ) :
    hsN (E X) ≤ hsN X := by
  have h1 : hsN (E X) = (Xᴴ * E X).trace.re := by rw [hsN, hE.trace_symm, hE.idem]
  have h2 : 0 ≤ hsN (X - E X) := hsN_nonneg _
  have h3 : hsN (X - E X) = hsN X - (Xᴴ * E X).trace.re := by
    have h := Rqc.hsRe_sub_proj hE X
    rw [Rqc.hsRe, Matrix.mul_sub, trace_sub, Complex.sub_re] at h
    exact h.symm
  linarith only [h1, h2, h3]

/-- **Exchange of two projections.** Let `A` and `B` be Hilbert–Schmidt projections that preserve the property `S`. If
`‖A B Y‖ ≤ c ‖Y‖` for all `Y` with the property `S`, then `‖B A Y‖ ≤ c ‖Y‖` for these `Y`. -/
theorem hsN_comp_swap_le {A B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hA : IsHSProjection A) (hB : IsHSProjection B)
    {S : Matrix ι ι ℂ → Prop} (hSA : ∀ Y, S Y → S (A Y)) (hSB : ∀ Y, S Y → S (B Y)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ Y, S Y → hsN (A (B Y)) ≤ c ^ 2 * hsN Y) {Y : Matrix ι ι ℂ} (hY : S Y) :
    hsN (B (A Y)) ≤ c ^ 2 * hsN Y := by
  classical
  have hW := h _ (hSB _ (hSA _ hY))
  rw [hB.idem] at hW
  have h1 : hsNorm (A (B (A Y))) ≤ c * hsNorm (B (A Y)) := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hc (hsNorm_nonneg _), ?_⟩
    rwa [mul_pow, hsNorm_sq]
  have h2 : hsN (B (A Y)) = (Yᴴ * A (B (A Y))).trace.re := by
    rw [hsN, hB.trace_symm, hB.idem, hA.trace_symm]
  have h3 : hsNorm (B (A Y)) ^ 2 ≤ hsNorm Y * (c * hsNorm (B (A Y))) := by
    rw [hsNorm_sq, h2]
    exact (le_abs_self _).trans ((abs_re_trace_le _ _).trans (mul_le_mul_of_nonneg_left h1 (hsNorm_nonneg _)))
  have h4 : hsNorm (B (A Y)) ≤ c * hsNorm Y := by
    rcases (hsNorm_nonneg (B (A Y))).eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg hc (hsNorm_nonneg _)
    · refine le_of_mul_le_mul_right ?_ h0
      linarith only [h3]
  rw [← hsNorm_sq, ← hsNorm_sq Y, ← mul_pow]
  exact pow_le_pow_left₀ (hsNorm_nonneg _) h4 2

omit [Fintype ι] in
/-- For commuting maps the composition along a list does not depend on the order of the list. -/
theorem foldl_eq_listComp {κ : Type*} {E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {l : List κ}
    (h : ∀ i ∈ l, ∀ j ∈ l, ∀ X, E i (E j X) = E j (E i X)) (X : Matrix ι ι ℂ) :
    l.foldl (fun Y i => E i Y) X = listComp E l X := by
  induction l generalizing X with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih fun a ha b hb => h a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb),
      Rqc.listComp_cons, Rqc.comm_listComp fun j hj => h i List.mem_cons_self j (List.mem_cons_of_mem i hj)]

end Projections

/-! ## The average over a circuit -/

section Circuit

variable {n q : ℕ}

/-- The average over the gates of the schedule `S` is the composition of the averages over the single gates. -/
theorem mint_circuit (j : ℕ) : ∀ {L : ℕ} (S : Fin L → Edge n) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ),
    Rqc.mint (gateMeasure q L) (fun g => tpowι j (circuit S g) * X * (tpowι j (circuit S g))ᴴ) =
      (List.ofFn S).foldl (fun Y e => edgeTwirlR q j e Y) X
  | 0, S, X => by
    simp only [circuit_zero, Rqc.tpowι_one, Matrix.one_mul, conjTranspose_one, Matrix.mul_one, List.ofFn_zero,
      List.foldl_nil]
    exact Rqc.mint_const _ X
  | L + 1, S, X => by
    have hc : ∀ {M : ℕ} (S : Fin M → Edge n), Continuous fun g : Fin M → UG (Fin q × Fin q) =>
        tpowι j (circuit S g) := fun S => (Rqc.continuous_tpowι j).comp (continuous_circuitUnitary S)
    rw [List.ofFn_succ, List.foldl_cons, ← mint_circuit j (fun k => S k.succ)]
    ext I J
    simp only [Rqc.mint, Matrix.of_apply, gateMeasure]
    rw [Rqc.integral_pi_cons (haar (Fin q × Fin q)) L (integrable_gate_of_continuous
      ((((hc S).matrix_mul continuous_const).matrix_mul (hc S).matrix_conjTranspose).matrix_elem I J))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    beta_reduce
    set A := tpowι j (circuit (fun k => S k.succ) V) with hA
    have hB := Rqc.continuous_conj_rep ((tpowRepι j (Reg n q)).comp (gateRep (S 0))) X
    have hgate : A * edgeTwirlR q j (S 0) X * Aᴴ = Rqc.mint (haar (Fin q × Fin q)) fun u : UG (Fin q × Fin q) =>
        A * (((tpowRepι j (Reg n q)).comp (gateRep (S 0)) u : Matrix _ _ ℂ) * X *
          ((tpowRepι j (Reg n q)).comp (gateRep (S 0)) u : Matrix _ _ ℂ)ᴴ) * Aᴴ := by
      have he : edgeTwirlR q j (S 0) X = groupTwirl (haar (Fin q × Fin q))
          ((tpowRepι j (Reg n q)).comp (gateRep (S 0))) X := rfl
      rw [he, Rqc.groupTwirl_apply, Rqc.mint_mul_left A hB,
        Rqc.mint_mul_right _ (continuous_const.matrix_mul hB)]
    rw [hgate]
    simp only [Rqc.mint, Matrix.of_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    beta_reduce
    rw [circuit_cons, Rqc.tpowι_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl

/-- **The average over a circuit** of `U^{⊗j} X (U^{⊗j})ᴴ` is the composition of the averages over its gates, in firing
order. -/
theorem groupTwirl_circuitLaw (j : ℕ) (l : List (Edge n)) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    groupTwirl (circuitLaw q l.get) (tpowRepι j (Reg n q)) X = l.foldl (fun Y e => edgeTwirlR q j e Y) X := by
  have h := mint_circuit j l.get X
  rw [List.ofFn_get] at h
  rw [← h, Rqc.groupTwirl_apply]
  ext I J
  simp only [Rqc.mint, Matrix.of_apply]
  rw [circuitLaw_eq_map, integral_map (continuous_circuitUnitary _).aemeasurable
    ((Rqc.continuous_conj_rep (tpowRepι j (Reg n q)) X).matrix_elem I J).aestronglyMeasurable]
  rfl

end Circuit

/-! ## The error from the norms on traceless operators -/

/-- **Strong relative error from the norms on traceless operators.** Let `ν` be a probability measure on the unitary
group of `n` sites such that for `1 ≤ j ≤ k` the average of `U^{⊗j} X (U^{⊗j})ᴴ` over `ν` has norm at most `c j ‖X‖`
for every traceless `X` on `j` copies. If `∑_{j = 1}^k q^(4 n j) c j ≤ ε`, then `ν` is a strong `k`-design with relative
error `ε`. -/
theorem isStrongRelativeDesign_of_isTraceless_bound {n q k : ℕ} (hq : 1 ≤ q) {ν : Measure (UG (Reg n q))}
    [IsProbabilityMeasure ν] {c : ℕ → ℝ} {ε : ℝ} (hc0 : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ c j)
    (hc : ∀ j, 1 ≤ j → j ≤ k → ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ, IsTraceless X →
      hsN (groupTwirl ν (tpowRepι j (Reg n q)) X) ≤ c j ^ 2 * hsN X)
    (hε : ∑ j ∈ Finset.Icc 1 k, (q : ℝ) ^ (4 * n * j) * c j ≤ ε) : IsStrongRelativeDesign ν k ε := by
  have := nonempty_reg (n := n) hq
  refine isStrongRelativeDesign_of_measChoi fun p p' hp => ?_
  have hd : ∀ z : PReg n q p p' × PReg n q p p' → ℂ,
      |formAvg ν z - formAvg (haar (Reg n q)) z| ≤ ε * formAvg (haar (Reg n q)) z := by
    intro z
    have hf0 : 0 ≤ formAvg (haar (Reg n q)) z := integral_nonneg fun U => Complex.normSq_nonneg _
    have h := Rqc.abs_integral_normSq_sub_haar_le (k := p + p') ν c (fun j h1 h2 => hc0 j h1 (h2.trans hp))
      (fun j h1 h2 => hc j h1 (h2.trans hp)) rfl (fun s => star (z s)) (fun s => s.1.1) (fun s => s.2.1)
      (fun s => s.1.2) (fun s => s.2.2)
      (ell := fun U : UG (Reg n q) => secForm z (U : Matrix (Reg n q) (Reg n q) ℂ)) (fun _ => rfl)
    refine le_trans h (mul_le_mul_of_nonneg_right (le_trans ?_ hε) hf0)
    calc _ ≤ ∑ j ∈ Finset.Icc 1 (p + p'), (q : ℝ) ^ (4 * n * j) * c j := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
          refine mul_le_mul_of_nonneg_right ?_ (hc0 j h1 (h2.trans hp))
          have h3 := Rqc.finrank_degreeFun_le_pow (ι := Reg n q) (k := j)
          have h4 : Fintype.card (Reg n q) ^ (4 * j) = q ^ (4 * n * j) := by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
            congr 1
            ring
          rw [h4] at h3
          exact_mod_cast h3
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hp) fun j hj _ => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
          exact mul_nonneg (by positivity) (hc0 j h1 h2)
  have h1 := ApproxDesign.posSemidef_sub_smul_iff (measChoi_isHermitian p p' ν)
    (measChoi_isHermitian p p' (haar (Reg n q))) 1 (1 - ε)
  have h2 := ApproxDesign.posSemidef_sub_smul_iff (measChoi_isHermitian p p' (haar (Reg n q)))
    (measChoi_isHermitian p p' ν) (1 + ε) 1
  simp only [Complex.ofReal_one, one_smul, one_mul, re_form_measChoi] at h1 h2
  exact ⟨h1.2 fun z => by linarith only [(abs_le.1 (hd z)).1], h2.2 fun z => by linarith only [(abs_le.1 (hd z)).2]⟩

/-! ## One layer -/

section Layers

variable {n q j : ℕ}

/-- The layer average is the linear map `PathGap.layerTwirlL`. -/
theorem chainLayerTwirl_eq (r : ℕ) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    chainLayerTwirl q j n r X = PathGap.layerTwirlL q j n r X := by
  rw [PathGap.layerTwirlL_apply]
  unfold chainLayerTwirl chainLayer PathGap.layerTwirl
  rw [List.foldr_map]
  rfl

/-- The gates of a layer can be averaged in firing order. -/
theorem foldl_chainLayer (r : ℕ) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    (chainLayer n r).foldl (fun Y e => edgeTwirlR q j e Y) X = PathGap.layerTwirlL q j n r X := by
  unfold chainLayer
  rw [List.foldl_map]
  exact foldl_eq_listComp (PathGap.edgeTwirlL_comm_of_mem_layer q j r) X

/-- The average over a gate preserves tracelessness. -/
theorem isTraceless_edgeTwirlR (e : Edge n) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X) :
    IsTraceless (edgeTwirlR q j e X) := by
  rw [edgeTwirlR_eq_groupTwirl]
  exact hX.groupTwirl_comp _ (gateRep e)

/-- The average over the gates of a list preserves tracelessness. -/
theorem isTraceless_foldl (l : List (Edge n)) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X) :
    IsTraceless (l.foldl (fun Y e => edgeTwirlR q j e Y) X) := by
  induction l generalizing X with
  | nil => exact hX
  | cons e l ih => exact ih (isTraceless_edgeTwirlR e hX)

/-- The average over a layer preserves tracelessness. -/
theorem isTraceless_layerTwirlL (r : ℕ) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X) :
    IsTraceless (PathGap.layerTwirlL q j n r X) := by
  rw [← foldl_chainLayer]
  exact isTraceless_foldl _ hX

/-! ## Two layers -/

/-- The bound `b_j = min (exp (-g)) (C (1 + j)^(-c))`, `g = brickRate q`, for the norm of two consecutive layers on
traceless operators on `j` copies. -/
def degreeNorm (q : ℕ) (C c : ℝ) (j : ℕ) : ℝ := min (Real.exp (-brickRate q)) (C * (1 + (j : ℝ)) ^ (-c))

/-- `b_j ≥ 0`. -/
theorem degreeNorm_nonneg {C c : ℝ} (hC : 1 ≤ C) (j : ℕ) : 0 ≤ degreeNorm q C c j :=
  le_min (Real.exp_pos _).le (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg (by positivity) _))

/-- Two layers, first the odd and then the even one, have norm at most `exp (-g)` on traceless operators on `j ≥ 1`
copies, because the global average of such an operator is `0`. -/
theorem hsN_two_layers_le_exp (hq : 2 ≤ q) (hn : 2 ≤ n) (hj : 1 ≤ j)
    {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X) :
    hsN (PathGap.layerTwirlL q j n 0 (PathGap.layerTwirlL q j n 1 X)) ≤ Real.exp (-brickRate q) ^ 2 * hsN X := by
  have hc : 2 * PathGap.overlap q = Real.exp (-brickRate q) := by
    rw [exp_neg_brickRate hq, PathGap.overlap, mul_div_assoc]
  have h0 : PathGap.globalTwirl q j n X = 0 := hX.groupTwirl_haar_eq_zero hj
  have h := brickworkBound_two_overlap hq hn j X
  rw [h0, sub_zero, hc] at h
  rw [PathGap.layerTwirlL_apply, PathGap.layerTwirlL_apply]
  exact h

/-- **Two consecutive layers in either order** have norm at most `b_j` on traceless operators on `j ≥ 1` copies. -/
theorem hsN_two_layers_le {C c : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (h : BrickworkDegreeDecay q C c) (hn : 2 ≤ n)
    (hj : 1 ≤ j) (m : ℕ) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X) :
    hsN (PathGap.layerTwirlL q j n ((m + 1) % 2) (PathGap.layerTwirlL q j n (m % 2) X)) ≤
      degreeNorm q C c j ^ 2 * hsN X := by
  have h01 : ∀ Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ, IsTraceless Y →
      hsN (PathGap.layerTwirlL q j n 0 (PathGap.layerTwirlL q j n 1 Y)) ≤ degreeNorm q C c j ^ 2 * hsN Y := by
    intro Y hY
    rcases min_choice (Real.exp (-brickRate q)) (C * (1 + (j : ℝ)) ^ (-c)) with h1 | h1 <;> rw [degreeNorm, h1]
    · exact hsN_two_layers_le_exp hq hn hj hY
    · have h2 := h n j hn hj Y hY
      rw [chainLayerTwirl_eq, chainLayerTwirl_eq] at h2
      exact h2
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · rw [hm, show (m + 1) % 2 = 1 by omega]
    exact hsN_comp_swap_le (PathGap.isHSProjection_layerTwirlL q j n 0) (PathGap.isHSProjection_layerTwirlL q j n 1)
      (fun _ hY => isTraceless_layerTwirlL 0 hY) (fun _ hY => isTraceless_layerTwirlL 1 hY)
      (degreeNorm_nonneg hC j) h01 hX
  · rw [hm, show (m + 1) % 2 = 0 by omega]
    exact h01 X hX

/-! ## `T` layers -/

/-- `T + 1` layers have norm at most `b_j^T` on traceless operators on `j ≥ 1` copies. -/
theorem hsN_foldl_chainBrickwork_succ_le {C c : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (h : BrickworkDegreeDecay q C c)
    (hn : 2 ≤ n) (hj : 1 ≤ j) (s T : ℕ) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X) :
    hsN ((chainBrickwork n s (T + 1)).foldl (fun Y e => edgeTwirlR q j e Y) X) ≤
      (degreeNorm q C c j ^ T) ^ 2 * hsN X := by
  induction T with
  | zero =>
    rw [chainBrickwork_succ, List.foldl_append, foldl_chainLayer, pow_zero, one_pow, one_mul]
    exact hsN_proj_le (PathGap.isHSProjection_layerTwirlL q j n _) X
  | succ T ih =>
    have hfix : PathGap.layerTwirlL q j n ((s + T) % 2)
        ((chainBrickwork n s (T + 1)).foldl (fun Y e => edgeTwirlR q j e Y) X) =
        (chainBrickwork n s (T + 1)).foldl (fun Y e => edgeTwirlR q j e Y) X := by
      rw [chainBrickwork_succ, List.foldl_append, foldl_chainLayer, (PathGap.isHSProjection_layerTwirlL q j n _).idem]
    have h1 := hsN_two_layers_le hq hC h hn hj (s + T) (isTraceless_foldl (chainBrickwork n s (T + 1)) hX)
    rw [hfix] at h1
    rw [chainBrickwork_succ n s (T + 1), List.foldl_append, foldl_chainLayer]
    refine h1.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans (le_of_eq ?_))
    ring

/-- **The norm of `T` layers on traceless operators** on `j ≥ 1` copies is at most `b_j^(T - 1)`, for either parity `s`
of the first layer. For `T = 0` and `T = 1` the bound is `1`. -/
theorem hsN_groupTwirl_chainBrickwork_le {C c : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (h : BrickworkDegreeDecay q C c)
    (hn : 2 ≤ n) (hj : 1 ≤ j) (s T : ℕ) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : IsTraceless X) :
    hsN (groupTwirl (circuitLaw q (chainBrickwork n s T).get) (tpowRepι j (Reg n q)) X) ≤
      (degreeNorm q C c j ^ (T - 1)) ^ 2 * hsN X := by
  rw [groupTwirl_circuitLaw]
  cases T with
  | zero =>
    rw [Nat.zero_sub, pow_zero, one_pow, one_mul]
    exact le_rfl
  | succ T => exact hsN_foldl_chainBrickwork_succ_le hq hC h hn hj s T hX

end Layers

/-! ## The strong design -/

/-- **Strong relative-error `k`-designs from the decay with the number of copies.** -/
theorem strongRelOfDegreeDecay : StrongRelOfDegreeDecay := by
  intro q C c hq hC hc h n k s T ε hn _ hε hε1 hT
  exact isStrongRelativeDesign_of_isTraceless_bound (c := fun j => degreeNorm q C c j ^ (T - 1)) (by omega)
    (fun j _ _ => pow_nonneg (degreeNorm_nonneg hC j) _)
    (fun j hj _ X hX => hsN_groupTwirl_chainBrickwork_le hq hC h hn hj s T hX)
    (sum_pow_mul_pow_le_of_depth hq (by omega) (brickRate_pos hq) hC hc hε hε1 (fun j _ _ => degreeNorm_nonneg hC j)
      (fun j _ _ => min_le_left _ _) (fun j _ _ => min_le_right _ _) hT)

/-- **Theorem 19 of Li implies strong designs**: if two layers of qubit brickwork have norm at most `C (1 + j)^(-c)` on
traceless operators on `j` copies, then qubit brickwork of depth of order `n k / log (1 + k) + log (1/ε)` is a strong
`k`-design with relative error `ε`. -/
theorem theorem19_imp : Theorem19 → StrongRelBrickworkQubits := fun h =>
  strongRelBrickworkQubits_of_theorem19 h strongRelOfDegreeDecay

end StrongKDesign

end

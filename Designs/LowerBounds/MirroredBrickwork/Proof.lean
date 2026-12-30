import Designs.ApproxDesign.Additive
import Designs.LowerBounds.MirroredBrickwork.Law
import Designs.LowerBounds.WeakAdditiveBrickwork.Proof
import Designs.Operational.AdditiveFromRelative
import Designs.Weak.ConnectedBlocks.Statement

/-!
# Mirrored brickwork needs the most connected blocks

Proofs of `MirroredBrickworkRelativeLower` and `MirroredBrickworkAdditiveLower`
(`Designs/Weak/ConnectedBlocks/Statement.lean`). Write `L = log ((q² + 1)/(2q))`.

* Additive error. `R ≥ 1` blocks of mirrored brickwork have the law of `R + 1` layers of brickwork
  (`circuitLaw_mirroredBrickwork`), and `T` layers with additive error at most `1` satisfy `log n ≤ (2 T + 25) L`
  (`log_le_of_diamondLe_chainBrickwork`, from `WeakChainLower.chain_finite_form`).
* Relative error. `2 m` blocks have the law of `m + 1` layers followed by the same layers in reverse order
  (`circuitLaw_mirroredBrickwork_even`). So relative error `ε` of the `2 m` blocks gives additive error `√ε` of the
  `m + 1` layers (`additiveOfRelativeCircuit`), and the additive bound applies. An odd number of blocks is made even by
  one more block, which does not increase the relative error.

## Main results

* `parErrLe_of_diamondLe`: a bound `δ` on the diamond norm for parallel queries to `U` gives `ParErrLe` with `δ/2`.
* **`mirroredBrickworkAdditiveLower : MirroredBrickworkAdditiveLower`**.
* **`mirroredBrickworkRelativeLower : MirroredBrickworkRelativeLower`**.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

/-! ## From the diamond norm to parallel tests -/

namespace ApproxDesign

open StrongDesign hiding Experiment
open StrongKDesign

variable {n q p : ℕ} {δ : ℝ}

/-- **The diamond norm bounds every parallel test.** `DiamondLe` bounds the full trace norm, `ParErrLe` half of it. -/
theorem parErrLe_of_diamondLe {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν]
    (h : DiamondLe ν (fun _ : Fin p => .fwd) δ) : ParErrLe (measureLaw ν) p 0 (δ / 2) := by
  intro α Ω _ _ _ y
  have hX : (y.ρ.submatrix (fwdEquiv n q p α) (fwdEquiv n q p α)).PosSemidef := y.ρ_psd.submatrix _
  have hX1 : (y.ρ.submatrix (fwdEquiv n q p α) (fwdEquiv n q p α)).trace = 1 := by
    rw [Rqc.trace_submatrix_equiv, y.ρ_trace]
  have hM1 : ∑ o, (y.M o).submatrix (fwdEquiv n q p α) (fwdEquiv n q p α) = 1 := by
    calc ∑ o, (y.M o).submatrix (fwdEquiv n q p α) (fwdEquiv n q p α)
        = (∑ o, y.M o).submatrix (fwdEquiv n q p α) (fwdEquiv n q p α) := by
          ext a b
          simp [Matrix.sum_apply]
      _ = 1 := by rw [y.M_sum, submatrix_one_equiv]
  have hp (μ : Measure (UG (Reg n q))) [IsProbabilityMeasure μ] (o : Ω) :
      measureLaw μ (fun U => parProb y U o) =
        ((y.M o).submatrix (fwdEquiv n q p α) (fwdEquiv n q p α) * queryMoment μ (fun _ : Fin p => .fwd)
          (y.ρ.submatrix (fwdEquiv n q p α) (fwdEquiv n q p α))).trace.re := by
    rw [re_trace_mul_queryMoment]
    refine integral_congr_ae (.of_forall fun U => ?_)
    have hT : queryPow (fun _ : Fin p => .fwd) (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ) =
        (parRep p 0 (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ)).submatrix (fwdEquiv n q p α)
          (fwdEquiv n q p α) := tensorPow_kronecker_one _
    show parProb y (U : Matrix (Reg n q) (Reg n q) ℂ) o = _
    simp only [parProb]
    rw [queryOutput, hT, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv,
      Rqc.trace_submatrix_equiv]
  have hle := sum_abs_trace_le_traceNorm ((queryMoment_isHermitian ν (fun _ : Fin p => .fwd) hX.1).sub
    (queryMoment_isHermitian (haar (Reg n q)) (fun _ : Fin p => .fwd) hX.1)) (fun o => (y.M_psd o).submatrix _) hM1
  have hd := h α _ hX hX1
  show 1 / 2 * ∑ o, |measureLaw ν (fun U => parProb y U o) - measureLaw (haar (Reg n q)) (fun U => parProb y U o)| ≤
    δ / 2
  simp only [hp, ← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
  linarith only [hle, hd]

/-- The same for a circuit with a fixed schedule. -/
theorem parErrLe_lawAvg_of_diamondLe {L : ℕ} {S : Fin L → Edge n}
    (h : DiamondLe (circuitLaw q S) (fun _ : Fin p => .fwd) δ) : ParErrLe (lawAvg (q := q) S) p 0 (δ / 2) :=
  (IidMeas.parErrLe_congr fun _ hf => measureLaw_circuitLaw S hf).1 (parErrLe_of_diamondLe h)

end ApproxDesign

namespace StrongDesign

open Real
open ApproxDesign (IsRelativeDesign DiamondLe circuitLaw)
open StrongKDesign (chainLayer chainBrickwork circuitLaw_congr)

variable {n q : ℕ}

/-! ## Numbers -/

/-- `(q² + 1)/(2q) ≥ 5/4`. -/
theorem five_fourths_le (hq : 2 ≤ q) : 5 / 4 ≤ ((q : ℝ) ^ 2 + 1) / (2 * q) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith only [hqr]

/-- `log ((q² + 1)/(2q)) > 0`. -/
theorem log_ratio_pos (hq : 2 ≤ q) : 0 < log (((q : ℝ) ^ 2 + 1) / (2 * q)) :=
  log_pos (lt_of_lt_of_le (by norm_num) (five_fourths_le hq))

/-- `log 224 ≤ 25 log ((q² + 1)/(2q))`. -/
theorem log_224_le (hq : 2 ≤ q) : log 224 ≤ 25 * log (((q : ℝ) ^ 2 + 1) / (2 * q)) := by
  have h1 : log 224 ≤ log ((5 / 4 : ℝ) ^ 25) := log_le_log (by norm_num) (by norm_num)
  have h2 : log (5 / 4 : ℝ) ≤ log (((q : ℝ) ^ 2 + 1) / (2 * q)) := log_le_log (by norm_num) (five_fourths_le hq)
  rw [log_pow] at h1
  push_cast at h1
  linarith only [h1, h2]

/-! ## Additive error -/

/-- `T` layers of brickwork with additive error at most `1` for two parallel queries satisfy
`log n ≤ (2 T + 25) log ((q² + 1)/(2q))`. -/
theorem log_le_of_diamondLe_chainBrickwork (hn : 2 ≤ n) (hq : 2 ≤ q) {s T : ℕ} {ε : ℝ} (hε : ε ≤ 1)
    (h : DiamondLe (circuitLaw q (chainBrickwork n s T).get) (fun _ : Fin 2 => .fwd) ε) :
    log n ≤ (2 * T + 25) * log (((q : ℝ) ^ 2 + 1) / (2 * q)) := by
  have h1 : StrongKDesign.ParErrLe (StrongKDesign.randLaw q (RandomSchedule.fixed (chainBrickwork n s T))) 2 0
      (ε / 2) := by
    have h1 := StrongKDesign.randLaw_fixed (q := q) (chainBrickwork n s T).get
    rw [List.ofFn_get] at h1
    rw [h1]
    exact ApproxDesign.parErrLe_lawAvg_of_diamondLe h
  have h2 := StrongKDesign.WeakChainLower.chain_finite_form hq hn _ (show ε / 2 < 1 by linarith only [hε])
    (fun _ => ⟨StrongKDesign.isLayered_chainBrickwork n s T, StrongKDesign.ChainWall.onChain_chainBrickwork n s T⟩) h1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : 0 < ((q : ℝ) ^ 2 + 1) / (2 * q) := by positivity
  rw [show 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) = (((q : ℝ) ^ 2 + 1) / (2 * q))⁻¹ from (inv_div _ _).symm, inv_pow,
    ← div_eq_mul_inv, div_le_iff₀ (pow_pos hx _)] at h2
  have h3 : 1 / 2 * (n : ℝ) ≤ (1 - ε / 2) * n := mul_le_mul_of_nonneg_right (by linarith only [hε]) hn0.le
  have h4 : (n : ℝ) ≤ 224 * (((q : ℝ) ^ 2 + 1) / (2 * q)) ^ (2 * T) := by linarith only [h2, h3]
  have h5 := log_le_log hn0 h4
  rw [log_mul (by norm_num) (pow_pos hx _).ne', log_pow, Nat.cast_mul, Nat.cast_ofNat] at h5
  linarith only [h5, log_224_le hq]

/-- **Mirrored brickwork, additive error** (`MirroredBrickworkAdditiveLower`): it has `R` connected blocks, and additive
error at most `1` for two parallel queries needs `R ≥ log n / (2 log ((q² + 1)/(2q))) - 14`. -/
theorem mirroredBrickworkAdditiveLower : MirroredBrickworkAdditiveLower := by
  intro n q s R ε hn hq hε
  refine ⟨hasWindows_mirroredBrickwork hn s R, fun h => ?_⟩
  have hL := log_ratio_pos hq
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith only [hL])]
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · have h1 := log_le_of_diamondLe_chainBrickwork (s := s) (T := 0) hn hq hε h
    push_cast at h1 ⊢
    linarith only [h1, hL]
  · rw [circuitLaw_mirroredBrickwork (by omega) s hR] at h
    have h1 := log_le_of_diamondLe_chainBrickwork hn hq hε h
    push_cast at h1
    linarith only [h1, hL]

/-! ## Relative error -/

/-- An even number `2 m` of blocks of mirrored brickwork has the law of a brickwork circuit of at most `m + 1` layers
followed by the same gates in reverse order. -/
theorem circuitLaw_mirroredBrickwork_even (hq : 1 ≤ q) (s m : ℕ) : ∃ T ≤ m + 1,
    circuitLaw q (mirroredBrickwork n s (2 * m)).get =
      circuitLaw q (Fin.append (chainBrickwork n s T).get (rev (chainBrickwork n s T).get)) := by
  have h (T : ℕ) : circuitLaw q (chainBrickwork n s T ++ (chainBrickwork n s T).reverse).get =
      circuitLaw q (Fin.append (chainBrickwork n s T).get (rev (chainBrickwork n s T).get)) := by
    have h1 : List.ofFn (rev (chainBrickwork n s T).get) = (chainBrickwork n s T).reverse :=
      (Grid.ofFn_rev _).trans (congrArg _ (List.ofFn_get _))
    exact circuitLaw_congr (by rw [List.ofFn_get, List.ofFn_fin_append, h1, List.ofFn_get])
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, by omega, h 0⟩
  · exact ⟨m + 1, le_rfl, by
      rw [circuitLaw_mirroredBrickwork hq s (by omega), ← circuitLaw_mirror_chainBrickwork, h]⟩

/-- An even number `2 m` of blocks of mirrored brickwork with relative error at most `1` satisfies
`log n ≤ (2 m + 27) log ((q² + 1)/(2q))`. -/
theorem log_le_of_isRelativeDesign_even (hn : 2 ≤ n) (hq : 2 ≤ q) {s m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h : IsRelativeDesign (circuitLaw q (mirroredBrickwork n s (2 * m)).get) 2 ε) :
    log n ≤ (2 * m + 27) * log (((q : ℝ) ^ 2 + 1) / (2 * q)) := by
  obtain ⟨T, hT, hlaw⟩ := circuitLaw_mirroredBrickwork_even (n := n) (show 1 ≤ q by omega) s m
  rw [hlaw, ← sq_sqrt hε] at h
  have h1 := log_le_of_diamondLe_chainBrickwork hn hq (sqrt_le_one.2 hε1)
    (ApproxDesign.additiveOfRelativeCircuit n q _ _ 2 (√ε) (by omega) (sqrt_nonneg ε) h)
  have h2 : (2 * (T : ℝ) + 25) ≤ 2 * m + 27 := by
    have h3 : (T : ℝ) ≤ m + 1 := by exact_mod_cast hT
    linarith only [h3]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (log_ratio_pos hq).le)

/-- One more block of mirrored brickwork does not increase the relative error. -/
theorem isRelativeDesign_mirroredBrickwork_succ (hq : 1 ≤ q) {s R t : ℕ} {ε : ℝ}
    (h : IsRelativeDesign (circuitLaw q (mirroredBrickwork n s R).get) t ε) :
    IsRelativeDesign (circuitLaw q (mirroredBrickwork n s (R + 1)).get) t ε := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have h1 : mirroredBrickwork n s (R + 1) = mirroredBrickwork n s R ++
      (chainLayer n ((s + R) % 2) ++ chainLayer n ((s + R + 1) % 2)) := by
    unfold mirroredBrickwork
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  rw [h1, circuitLaw_get_append]
  exact h.mconv_left _

/-- **Mirrored brickwork, relative error** (`MirroredBrickworkRelativeLower`): it has `R` connected blocks, and relative
error at most `1` needs `R ≥ log n / log ((q² + 1)/(2q)) - 28`. -/
theorem mirroredBrickworkRelativeLower : MirroredBrickworkRelativeLower := by
  intro n q s R ε hn hq hε hε1
  refine ⟨hasWindows_mirroredBrickwork hn s R, fun h => ?_⟩
  have hL := log_ratio_pos hq
  rw [sub_le_iff_le_add, div_le_iff₀ hL]
  rcases Nat.even_or_odd' R with ⟨m, rfl | rfl⟩
  · have h1 := log_le_of_isRelativeDesign_even hn hq hε hε1 h
    push_cast
    linarith only [h1, hL]
  · have h1 := log_le_of_isRelativeDesign_even (m := m + 1) hn hq hε hε1
      (isRelativeDesign_mirroredBrickwork_succ (by omega) h)
    push_cast at h1 ⊢
    linarith only [h1]

end StrongDesign

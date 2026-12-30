import Designs.LowerBounds.StrongRelativeOrder.CutProof
import Designs.Operational.Coherent.LocalInvariance
import Designs.Strong.Relative.DegreeDecay.Matchings.Design
import Misc.Designs.Sharpenings.MatchingStrongRelative.CopyStrings
import Misc.Designs.Sharpenings.MatchingStrongRelative.CornerMoments

/-!
# The necessary depth of random matchings for qubits

The test uses `2 K` copies. For a site `v` let `siteTensor n K v` be the average of `(V σ_z Vᴴ)_v^{⊗2K}` over the unitaries
`V` of one qubit, and let `Z` be the sum over all sites.

* One averaged layer: `⟨Z, M Z⟩ ≥ 2 evenMax K ‖Z‖²`, because the two sites of a gate give the same contribution
  (`form_siteTensorSum_ge`). For odd `n` the idle site contributes even more.
* `T` layers: `⟨Z, M^T Z⟩ ≥ (2 evenMax K)^T ‖Z‖²` (`pow_mul_hsN_le_hsRe_pow`).
* `⟨Z, M^T Z⟩` is a mean of `(tr (P U Q Uᴴ))^(2K)` over the circuit `U` and Pauli operators `P`, `Q` on one site. This is
  the squared modulus of a form in the sector `(K, K)`, so the relative error bounds it by `1 + ε` times the Haar value,
  which is at most `16^K K!` (`integral_trace_conj_pow_le`).

**`strongRelMatchingSharpLower`** is the resulting bound.

The namespace `LowerSharp` holds the auxiliary lemmas: operators at one site, traces of tensor powers, linear maps applied to
an average of matrices, and the pairings of the operators `siteTensor`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

open StrongDesign hiding Experiment
open ApproxDesign (IsStrongRelativeDesign scheduleLaw)
open PermSpaces (matchMean)
open Rqc (hsRe tpowι haarU pauliMat)

/-- The traceless Hermitian unitary `V σ_z Vᴴ` at the site `v`. -/
def turnedZ (n : ℕ) (v : Fin n) (V : Rqc.UG 2) : Matrix (Reg n 2) (Reg n 2) ℂ :=
  siteOp v ((V : Matrix (Fin 2) (Fin 2) ℂ) * pauliMat 2 * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)

/-- The average of `(V σ_z Vᴴ)_v^{⊗2K}` over `V`. -/
def siteTensor (n K : ℕ) (v : Fin n) : Matrix (Fin (2 * K) → Reg n 2) (Fin (2 * K) → Reg n 2) ℂ :=
  Matrix.of fun I J => ∫ V, tpowι (2 * K) (turnedZ n v V) I J ∂(haarU (d := 2))

/-- The sum over all sites. -/
def siteTensorSum (n K : ℕ) : Matrix (Fin (2 * K) → Reg n 2) (Fin (2 * K) → Reg n 2) ℂ := ∑ v, siteTensor n K v

namespace LowerSharp

/-! ## Operators at one site -/

section SiteOp

variable {n q : ℕ}

theorem siteOp_mul_same (z : Fin n) (a b : Matrix (Fin q) (Fin q) ℂ) :
    (siteOp z a * siteOp z b : Matrix (Reg n q) (Reg n q) ℂ) = siteOp z (a * b) := by
  have hup : ∀ (x y : Reg n q) (c : Fin q), siteOp z b (Function.update x z c) y =
      if ∀ k, k ≠ z → x k = y k then b c (y z) else 0 := by
    intro x y c
    have hiff : (∀ k, k ≠ z → Function.update x z c k = y k) ↔ ∀ k, k ≠ z → x k = y k :=
      ⟨fun h k hk => by rw [← h k hk, Function.update_of_ne hk], fun h k hk => by rw [Function.update_of_ne hk, h k hk]⟩
    rw [StrongRelativeOrder.siteOp_apply, Function.update_self]
    by_cases H : ∀ k, k ≠ z → x k = y k
    · rw [ite_eq_left (hiff.2 H), ite_eq_left H]
    · rw [ite_eq_right (fun h => H (hiff.1 h)), ite_eq_right H]
  ext x y
  rw [StrongRelativeOrder.siteOp_mul_apply, StrongRelativeOrder.siteOp_apply]
  simp only [hup]
  by_cases H : ∀ k, k ≠ z → x k = y k
  · simp only [ite_eq_left H]
    exact Matrix.mul_apply.symm
  · simp only [ite_eq_right H, mul_zero, Finset.sum_const_zero]

theorem siteOp_conjTranspose (z : Fin n) (a : Matrix (Fin q) (Fin q) ℂ) :
    (siteOp z a : Matrix (Reg n q) (Reg n q) ℂ)ᴴ = siteOp z aᴴ := by
  ext x y
  have h1 : (siteOp z a : Matrix (Reg n q) (Reg n q) ℂ)ᴴ x y =
      star (if ∀ k, k ≠ z → y k = x k then a (y z) (x z) else 0) := rfl
  have h2 : siteOp z aᴴ x y = if ∀ k, k ≠ z → x k = y k then star (a (y z) (x z)) else 0 := rfl
  rw [h1, h2]
  by_cases H : ∀ k, k ≠ z → x k = y k
  · have H' : ∀ k, k ≠ z → y k = x k := fun k hk => (H k hk).symm
    rw [ite_eq_left H', ite_eq_left H]
  · have H' : ¬∀ k, k ≠ z → y k = x k := fun h => H fun k hk => (h k hk).symm
    rw [ite_eq_right H', ite_eq_right H, star_zero]

theorem siteOp_add (z : Fin n) (a b : Matrix (Fin q) (Fin q) ℂ) :
    (siteOp z (a + b) : Matrix (Reg n q) (Reg n q) ℂ) = siteOp z a + siteOp z b := by
  ext x y
  rw [Matrix.add_apply, StrongRelativeOrder.siteOp_apply, StrongRelativeOrder.siteOp_apply,
    StrongRelativeOrder.siteOp_apply]
  by_cases H : ∀ k, k ≠ z → x k = y k
  · rw [ite_eq_left H, ite_eq_left H, ite_eq_left H, Matrix.add_apply]
  · rw [ite_eq_right H, ite_eq_right H, ite_eq_right H, add_zero]

/-- An operator at the first site of an edge is a gate. -/
theorem embedGate_kron_one (e : Edge n) (a : Matrix (Fin q) (Fin q) ℂ) :
    (embedGate e (a ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) : Matrix (Reg n q) (Reg n q) ℂ) = siteOp e.1.1 a := by
  ext x y
  have h1 : embedGate e (a ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) x y =
      if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k then
        a (x e.1.1) (y e.1.1) * (1 : Matrix (Fin q) (Fin q) ℂ) (x e.1.2) (y e.1.2) else 0 := rfl
  rw [h1, StrongRelativeOrder.siteOp_apply]
  by_cases H : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k
  · rw [ite_eq_left H]
    by_cases h2 : x e.1.2 = y e.1.2
    · have H' : ∀ k, k ≠ e.1.1 → x k = y k := by
        intro k hk
        by_cases hk2 : k = e.1.2
        · rw [hk2]
          exact h2
        · exact H k hk hk2
      rw [ite_eq_left H', h2, Matrix.one_apply_eq, mul_one]
    · have H' : ¬∀ k, k ≠ e.1.1 → x k = y k := fun h => h2 (h e.1.2 (Ne.symm e.2))
      rw [ite_eq_right H', Matrix.one_apply_ne h2, mul_zero]
  · have H' : ¬∀ k, k ≠ e.1.1 → x k = y k := fun h => H fun k hk _ => h k hk
    rw [ite_eq_right H, ite_eq_right H']

/-- The exchange of the two factors of a gate is the conjugation by the swap. -/
theorem swapMat_conj (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    (swapMat : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) * u *
      (swapMat : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)ᴴ = swapGate u := by
  have h : (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).submatrix (Equiv.prodComm (Fin q) (Fin q)) id * u *
      (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).submatrix id (Equiv.prodComm (Fin q) (Fin q)) =
      u.submatrix (Equiv.prodComm (Fin q) (Fin q)) (Equiv.prodComm (Fin q) (Fin q)) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [swapMat, conjTranspose_submatrix, conjTranspose_one, h, swapGate]

/-- An operator at the second site of an edge is a gate. -/
theorem embedGate_swap_kron_one (e : Edge n) (a : Matrix (Fin q) (Fin q) ℂ) :
    (embedGate e ((swapMat : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) * (a ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
      (swapMat : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)ᴴ) : Matrix (Reg n q) (Reg n q) ℂ) = siteOp e.1.2 a := by
  rw [swapMat_conj, ← embedGate_revEdge, embedGate_kron_one]
  rfl

end SiteOp

/-! ## Traces on a register of qubits -/

section Traces

variable {n : ℕ}

theorem two_mul_sum_site (v : Fin n) (f : Fin 2 → ℂ) : 2 * ∑ x : Reg n 2, f (x v) = 2 ^ n * ∑ c, f c := by
  have h : ∀ s : Fin 2, ∑ x : Reg n 2, f (x v + s) = ∑ x : Reg n 2, f (x v) := by
    intro s
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
      (Equiv.sum_comp (Equiv.addRight (Pi.single v s : Reg n 2)) fun x : Reg n 2 => f (x v))
    show f (x v + s) = f (x v + (Pi.single v s : Reg n 2) v)
    rw [Pi.single_eq_same]
  have h2 : ∑ s : Fin 2, ∑ x : Reg n 2, f (x v + s) = 2 * ∑ x : Reg n 2, f (x v) := by
    rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
  have h4 : ∀ x : Reg n 2, ∑ s : Fin 2, f (x v + s) = ∑ c, f c := fun x => Equiv.sum_comp (Equiv.addLeft (x v)) f
  have h3 : ∑ s : Fin 2, ∑ x : Reg n 2, f (x v + s) = 2 ^ n * ∑ c, f c := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => h4 x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_reg_cast, Nat.cast_ofNat]
  exact h2.symm.trans h3

theorem four_mul_sum_pair {v w : Fin n} (hvw : v ≠ w) (f : Fin 2 × Fin 2 → ℂ) :
    4 * ∑ x : Reg n 2, f (x v, x w) = 2 ^ n * ∑ p, f p := by
  have h : ∀ p : Fin 2 × Fin 2, ∑ x : Reg n 2, f ((x v, x w) + p) = ∑ x : Reg n 2, f (x v, x w) := by
    intro p
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
      (Equiv.sum_comp (Equiv.addRight (Pi.single v p.1 + Pi.single w p.2 : Reg n 2)) fun x : Reg n 2 => f (x v, x w))
    show f (x v + p.1, x w + p.2) = f (x v + ((Pi.single v p.1 : Reg n 2) v + (Pi.single w p.2 : Reg n 2) v),
      x w + ((Pi.single v p.1 : Reg n 2) w + (Pi.single w p.2 : Reg n 2) w))
    have a1 : (Pi.single v p.1 : Reg n 2) v = p.1 := by simp
    have a2 : (Pi.single w p.2 : Reg n 2) w = p.2 := by simp
    have a3 : (Pi.single w p.2 : Reg n 2) v = 0 := by simp [hvw]
    have a4 : (Pi.single v p.1 : Reg n 2) w = 0 := by simp [hvw.symm]
    rw [a1, a2, a3, a4, add_zero, zero_add]
  have hc : ((Fintype.card (Fin 2 × Fin 2) : ℕ) : ℂ) = 4 := by
    rw [Fintype.card_prod, Fintype.card_fin]
    norm_num
  have h2 : ∑ p : Fin 2 × Fin 2, ∑ x : Reg n 2, f ((x v, x w) + p) = 4 * ∑ x : Reg n 2, f (x v, x w) := by
    rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  have h4 : ∀ x : Reg n 2, ∑ p : Fin 2 × Fin 2, f ((x v, x w) + p) = ∑ p, f p := fun x =>
    Equiv.sum_comp (Equiv.addLeft (x v, x w)) f
  have h3 : ∑ p : Fin 2 × Fin 2, ∑ x : Reg n 2, f ((x v, x w) + p) = 2 ^ n * ∑ p, f p := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => h4 x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_reg_cast, Nat.cast_ofNat]
  exact h2.symm.trans h3

theorem two_mul_trace_siteOp (v : Fin n) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    2 * (siteOp v m : Matrix (Reg n 2) (Reg n 2) ℂ).trace = 2 ^ n * m.trace := by
  have h : (siteOp v m : Matrix (Reg n 2) (Reg n 2) ℂ).trace = ∑ x : Reg n 2, m (x v) (x v) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ∀ k, k ≠ v → x k = x k := fun _ _ => rfl
    rw [Matrix.diag_apply, StrongRelativeOrder.siteOp_apply, ite_eq_left h1]
  rw [h]
  exact two_mul_sum_site v fun c => m c c

theorem four_mul_trace_siteOp_mul {v w : Fin n} (hvw : v ≠ w) (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    4 * (siteOp v a * siteOp w b : Matrix (Reg n 2) (Reg n 2) ℂ).trace = 2 ^ n * (a.trace * b.trace) := by
  have h : (siteOp v a * siteOp w b : Matrix (Reg n 2) (Reg n 2) ℂ).trace =
      ∑ x : Reg n 2, a (x v) (x v) * b (x w) (x w) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ∀ k, k ≠ v → k ≠ w → x k = x k := fun _ _ _ => rfl
    rw [Matrix.diag_apply, StrongRelativeOrder.siteOp_mul_siteOp_apply hvw, ite_eq_left h1]
  have h2 : ∑ p : Fin 2 × Fin 2, a p.1 p.1 * b p.2 p.2 = a.trace * b.trace := by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_mul_sum Finset.univ Finset.univ (fun i => a i i) fun j => b j j).symm
  rw [h, ← h2]
  exact four_mul_sum_pair hvw fun p => a p.1 p.1 * b p.2 p.2

theorem four_mul_trace_embedGate (e : Edge n) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    4 * (embedGate e A : Matrix (Reg n 2) (Reg n 2) ℂ).trace = 2 ^ n * A.trace := by
  have h : (embedGate e A : Matrix (Reg n 2) (Reg n 2) ℂ).trace =
      ∑ x : Reg n 2, A (x e.1.1, x e.1.2) (x e.1.1, x e.1.2) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = x k := fun _ _ _ => rfl
    rw [Matrix.diag_apply, StrongDesign.embedGate_apply, ite_eq_left h1]
  rw [h]
  exact four_mul_sum_pair e.2 fun p => A p p

end Traces

/-! ## Tensor powers -/

section Powers

variable {ι : Type*} [Fintype ι]

theorem trace_tpowι (N : ℕ) (M : Matrix ι ι ℂ) : (tpowι N M).trace = M.trace ^ N := by
  have h1 : (tpowι N M).trace = ∑ p : Fin N → ι, ∏ i, M (p i) (p i) := rfl
  have h2 : M.trace = ∑ a, M a a := rfl
  rw [h1, h2, Fintype.sum_pow]

/-- The trace of a product of two Hermitian matrices is real. -/
theorem ofReal_re_trace_mul {A C : Matrix ι ι ℂ} (hA : A.IsHermitian) (hC : C.IsHermitian) :
    (((A * C).trace.re : ℝ) : ℂ) = (A * C).trace := by
  refine Complex.conj_eq_iff_re.1 ?_
  have h : star (A * C).trace = (A * C).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hC.eq]
    exact Matrix.trace_mul_comm C A
  exact h

theorem hsRe_tpowι (N : ℕ) {A C : Matrix ι ι ℂ} (hA : A.IsHermitian) (hC : C.IsHermitian) :
    hsRe (tpowι N A) (tpowι N C) = (A * C).trace.re ^ N := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : ℂ) = (A * C).trace := ⟨_, ofReal_re_trace_mul hA hC⟩
  rw [hsRe, Rqc.conjTranspose_tpowι, hA.eq, ← Rqc.tpowι_mul, trace_tpowι, ← ht, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_re]

end Powers

/-! ## Linear maps and averages of matrices -/

section Averages

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {m : Type*} [Fintype m] [DecidableEq m]

theorem map_eq_sum (T : Matrix m m ℂ →ₗ[ℂ] ℂ) (Y : Matrix m m ℂ) :
    T Y = ∑ a, ∑ b, Y a b * T (Matrix.single a b 1) := by
  have hY : Y = ∑ a, ∑ b, Y a b • Matrix.single a b (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
    simp [Matrix.smul_single]
  conv_lhs => rw [hY]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem map_mint (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Matrix m m ℂ →ₗ[ℂ] ℂ) {F : Ω → Matrix m m ℂ}
    (hF : Continuous F) : T (Rqc.mint μ F) = ∫ x, T (F x) ∂μ := by
  have hint : ∀ a b, Integrable (fun x => F x a b) μ := fun a b => Rqc.integrable_of_cont (hF.matrix_elem a b)
  have h1 : ∫ x, T (F x) ∂μ = ∫ x, ∑ a, ∑ b, F x a b * T (Matrix.single a b 1) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => map_eq_sum T (F x))
  rw [h1, map_eq_sum T (Rqc.mint μ F),
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hint a b).mul_const _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hint a b).mul_const _]
  exact Finset.sum_congr rfl fun b _ => (integral_mul_const _ _).symm

theorem integral_congr_fun {X : Type*} [MeasurableSpace X] (μ : Measure X) {f g : X → ℝ} (h : ∀ x, f x = g x) :
    ∫ x, f x ∂μ = ∫ x, g x ∂μ :=
  integral_congr_ae (Filter.Eventually.of_forall h)

theorem hsRe_map_mint (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ)
    (X : Matrix m m ℂ) {F : Ω → Matrix m m ℂ} (hF : Continuous F) :
    hsRe X (L (Rqc.mint μ F)) = ∫ x, hsRe X (L (F x)) ∂μ := by
  obtain ⟨T, hT⟩ : ∃ T : Matrix m m ℂ →ₗ[ℂ] ℂ, ∀ Y, T Y = (Xᴴ * L Y).trace :=
    ⟨(Matrix.traceLinearMap m ℂ ℂ) ∘ₗ (LinearMap.mulLeft ℂ Xᴴ) ∘ₗ L, fun _ => rfl⟩
  have hc : Continuous fun x => T (F x) := by
    have e : (fun x => T (F x)) = fun x => ∑ a, ∑ b, F x a b * T (Matrix.single a b 1) :=
      funext fun x => map_eq_sum T (F x)
    rw [e]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (hF.matrix_elem a b).mul continuous_const
  have h2 : (T (Rqc.mint μ F)).re = ∫ x, (T (F x)).re ∂μ := by
    rw [map_mint μ T hF]
    exact (integral_re (Rqc.integrable_of_cont hc)).symm
  simp only [hT] at h2
  exact h2

theorem hsRe_mint_right (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Matrix m m ℂ) {F : Ω → Matrix m m ℂ}
    (hF : Continuous F) : hsRe X (Rqc.mint μ F) = ∫ x, hsRe X (F x) ∂μ := by
  have h := hsRe_map_mint μ LinearMap.id X hF
  simp only [LinearMap.id_apply] at h
  exact h

theorem hsRe_mint_left (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Matrix m m ℂ) {F : Ω → Matrix m m ℂ}
    (hF : Continuous F) : hsRe (Rqc.mint μ F) Y = ∫ x, hsRe (F x) Y ∂μ := by
  rw [Rqc.hsRe_symm, hsRe_mint_right μ Y hF]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => Rqc.hsRe_symm _ _)

/-- The pairing of a tensor power with a twirled tensor power. -/
theorem hsRe_tpowι_groupTwirl {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (ν : Measure G) [IsProbabilityMeasure ν] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (π : G →ₜ* Matrix.unitaryGroup (Fin N → ι) ℂ) (ρ : G → Matrix ι ι ℂ)
    (hπ : ∀ g, (π g : Matrix (Fin N → ι) (Fin N → ι) ℂ) = tpowι N (ρ g)) {A B : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : hsRe (tpowι N A) (Rqc.groupTwirl ν π (tpowι N B)) =
      ∫ g, (A * (ρ g * B * (ρ g)ᴴ)).trace.re ^ N ∂ν := by
  rw [Rqc.groupTwirl_apply, hsRe_mint_right ν (tpowι N A) (Rqc.continuous_conj_rep π (tpowι N B))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  beta_reduce
  rw [hπ, Rqc.conjTranspose_tpowι, ← Rqc.tpowι_mul, ← Rqc.tpowι_mul,
    hsRe_tpowι N hA (Matrix.isHermitian_mul_mul_conjTranspose (ρ g) hB)]

theorem integral_le_of_forall_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    {C : ℝ} (h0 : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ C) : ∫ x, f x ∂μ ≤ C :=
  (integral_mono_of_nonneg (.of_forall h0) (integrable_const C) (.of_forall h)).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

theorem integral_eq_of_forall_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    {C : ℝ} (h : ∀ x, f x = C) : ∫ x, f x ∂μ = C := by
  have h1 : ∫ x, f x ∂μ = ∫ _x, C ∂μ := integral_congr_ae (Filter.Eventually.of_forall h)
  rw [h1, integral_const, probReal_univ, one_smul]

end Averages

/-! ## The operators `V σ_z Vᴴ` -/

section Turned

variable {n : ℕ}

theorem isHermitian_sigmaZ : (pauliMat 2).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [pauliMat]

theorem trace_sigmaZ : (pauliMat 2).trace = 0 := by
  simp [pauliMat, Matrix.trace_fin_two]

theorem sigmaZ_mul_self : pauliMat 2 * pauliMat 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `V σ_z Vᴴ`. -/
def rotZ (V : Rqc.UG 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (V : Matrix (Fin 2) (Fin 2) ℂ) * pauliMat 2 * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ

theorem turnedZ_eq (v : Fin n) (V : Rqc.UG 2) : turnedZ n v V = siteOp v (rotZ V) := rfl

theorem isHermitian_rotZ (V : Rqc.UG 2) : (rotZ V).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose (V : Matrix (Fin 2) (Fin 2) ℂ) isHermitian_sigmaZ

theorem trace_rotZ (V : Rqc.UG 2) : (rotZ V).trace = 0 := by
  rw [rotZ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Rqc.conjTranspose_mul_self_of_mem_unitaryGroup V.2,
    Matrix.one_mul, trace_sigmaZ]

theorem rotZ_mem_unitaryGroup (V : Rqc.UG 2) : rotZ V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h : pauliMat 2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Rqc.mem_unitaryGroup_iff_mul_conjTranspose, isHermitian_sigmaZ.eq, sigmaZ_mul_self]
  rw [rotZ]
  exact mul_mem (mul_mem V.2 h) (Rqc.conjTranspose_mem_unitaryGroup V.2)

theorem isHermitian_turnedZ (v : Fin n) (V : Rqc.UG 2) : (turnedZ n v V).IsHermitian := by
  rw [turnedZ_eq, Matrix.IsHermitian, siteOp_conjTranspose, (isHermitian_rotZ V).eq]

theorem turnedZ_mem_unitaryGroup (v : Fin n) (V : Rqc.UG 2) :
    turnedZ n v V ∈ Matrix.unitaryGroup (Reg n 2) ℂ :=
  ApproxDesign.siteOp_mem_unitary v ⟨rotZ V, rotZ_mem_unitaryGroup V⟩

theorem continuous_turnedZ (v : Fin n) : Continuous fun V : Rqc.UG 2 => turnedZ n v V := by
  have h : Continuous fun V : Rqc.UG 2 => rotZ V :=
    (continuous_subtype_val.matrix_mul continuous_const).matrix_mul continuous_subtype_val.matrix_conjTranspose
  refine continuous_matrix fun x y => ?_
  show Continuous fun V : Rqc.UG 2 => if ∀ k, k ≠ v → x k = y k then rotZ V (x v) (y v) else 0
  exact Continuous.if_const _ (h.matrix_elem _ _) continuous_const

theorem continuous_tpowι_turnedZ (N : ℕ) (v : Fin n) : Continuous fun V : Rqc.UG 2 => tpowι N (turnedZ n v V) := by
  refine continuous_matrix fun i j => ?_
  show Continuous fun V : Rqc.UG 2 => ∏ c, turnedZ n v V (i c) (j c)
  exact continuous_finsetProd _ fun c _ => (continuous_turnedZ v).matrix_elem (i c) (j c)

/-- `σ_z` at the first of two qubits. -/
def gateSigma : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliMat 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem halfPauli_two : Rqc.halfPauli 2 = (1 / 2 : ℂ) • gateSigma := rfl

theorem rotZ_kron_one (V : Rqc.UG 2) : rotZ V ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
    (Rqc.firstQubit V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * gateSigma *
      (Rqc.firstQubit V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ := by
  have h : (Rqc.firstQubit V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      (V : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [h, gateSigma, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, rotZ]

/-- At a site of the edge `e` the operator `V σ_z Vᴴ` is a gate that is conjugate to `σ_z ⊗ 1`. -/
theorem exists_turnedZ_eq_gate (e : Edge n) {v : Fin n} (hv : v = e.1.1 ∨ v = e.1.2) (V : Rqc.UG 2) :
    ∃ h : UG (Fin 2 × Fin 2), turnedZ n v V = embedGate e ((h : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * gateSigma *
      (h : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ) := by
  rcases hv with hv | hv
  · refine ⟨Rqc.firstQubit V, ?_⟩
    rw [turnedZ_eq, hv]
    exact (embedGate_kron_one e (rotZ V)).symm.trans
      (congrArg (fun M => (embedGate e M : Matrix (Reg n 2) (Reg n 2) ℂ)) (rotZ_kron_one V))
  · refine ⟨(swapU : UG (Fin 2 × Fin 2)) * Rqc.firstQubit V, ?_⟩
    obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, S = swapMat := ⟨_, rfl⟩
    have h2 : (S * (Rqc.firstQubit V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) * gateSigma *
        (S * (Rqc.firstQubit V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ =
        S * (rotZ V ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Sᴴ := by
      rw [rotZ_kron_one, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hS] at h2
    rw [turnedZ_eq, hv]
    exact (embedGate_swap_kron_one e (rotZ V)).symm.trans
      (congrArg (fun M => (embedGate e M : Matrix (Reg n 2) (Reg n 2) ℂ)) h2.symm)

theorem adj3_two_two (g : UG (Fin 2 × Fin 2)) : adj3 g 2 2 = (1 / 4 : ℝ) *
    (gateSigma * (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * gateSigma *
      (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ).trace.re := by
  have h : adj3 g 2 2 = (Rqc.halfPauli 2 * (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * Rqc.halfPauli 2 *
      (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ).trace.re := rfl
  have hc : (1 / 2 : ℂ) * (1 / 2) = ((1 / 4 : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [h, halfPauli_two]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hc, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem ofReal_two_pow (n : ℕ) : (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, Complex.ofReal_ofNat]

/-- The pairing of two gates that are conjugate to `σ_z ⊗ 1`, one of them turned by the gate `u`. -/
theorem re_trace_gate (e : Edge n) (h u h' : UG (Fin 2 × Fin 2)) :
    (embedGate e ((h : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * gateSigma *
        (h : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ) *
      (embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) *
        embedGate e ((h' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * gateSigma *
          (h' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ) *
        (embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ) : Matrix (Reg n 2) (Reg n 2) ℂ).trace.re =
      2 ^ n * adj3 (h⁻¹ * u * h') 2 2 := by
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H = h := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, U = u := ⟨_, rfl⟩
  obtain ⟨H', hH'⟩ : ∃ H' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, H' = h' := ⟨_, rfl⟩
  have hg : ((h⁻¹ * u * h' : UG (Fin 2 × Fin 2)) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = Hᴴ * U * H' := by
    rw [hH, hU, hH']
    rfl
  rw [adj3_two_two, hg, ← hH, ← hU, ← hH']
  have a1 : H * gateSigma * Hᴴ * (U * (H' * gateSigma * H'ᴴ) * Uᴴ) =
      H * (gateSigma * (Hᴴ * (U * (H' * (gateSigma * (H'ᴴ * Uᴴ)))))) := by
    simp only [Matrix.mul_assoc]
  have a2 : gateSigma * (Hᴴ * U * H') * gateSigma * (Hᴴ * U * H')ᴴ =
      gateSigma * (Hᴴ * (U * (H' * (gateSigma * (H'ᴴ * Uᴴ))))) * H := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have a3 : (H * gateSigma * Hᴴ * (U * (H' * gateSigma * H'ᴴ) * Uᴴ)).trace =
      (gateSigma * (Hᴴ * U * H') * gateSigma * (Hᴴ * U * H')ᴴ).trace := by
    rw [a1, a2]
    exact Matrix.trace_mul_comm _ _
  rw [StrongDesign.conjTranspose_embedGate, StrongDesign.embedGate_mul, StrongDesign.embedGate_mul,
    StrongDesign.embedGate_mul]
  have a4 := four_mul_trace_embedGate e (H * gateSigma * Hᴴ * (U * (H' * gateSigma * H'ᴴ) * Uᴴ))
  rw [a3, ofReal_two_pow] at a4
  have a5 := congrArg Complex.re a4
  have a6 : (4 : ℂ) = ((4 : ℝ) : ℂ) := (Complex.ofReal_ofNat 4).symm
  rw [a6, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at a5
  linarith only [a5]

theorem re_trace_turnedZ_same (v : Fin n) (V W : Rqc.UG 2) :
    (turnedZ n v V * turnedZ n v W).trace.re = 2 ^ n * adj3 (Rqc.firstQubit (V⁻¹ * W)) 2 2 := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A = V := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin 2) (Fin 2) ℂ, B = W := ⟨_, rfl⟩
  have hg : (Rqc.firstQubit (V⁻¹ * W) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      (Aᴴ * B) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hA, hB]
    rfl
  have h1 : (gateSigma * ((Aᴴ * B) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateSigma *
      ((Aᴴ * B) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ).trace =
        ((2 : ℝ) : ℂ) * (pauliMat 2 * (Aᴴ * B) * pauliMat 2 * (Aᴴ * B)ᴴ).trace := by
    rw [gateSigma, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one,
      Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
    push_cast
    ring
  have a1 : rotZ V * rotZ W = A * (pauliMat 2 * (Aᴴ * (B * (pauliMat 2 * Bᴴ)))) := by
    rw [rotZ, rotZ, ← hA, ← hB]
    simp only [Matrix.mul_assoc]
  have a2 : pauliMat 2 * (Aᴴ * B) * pauliMat 2 * (Aᴴ * B)ᴴ = pauliMat 2 * (Aᴴ * (B * (pauliMat 2 * Bᴴ))) * A := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have a3 : (rotZ V * rotZ W).trace = (pauliMat 2 * (Aᴴ * B) * pauliMat 2 * (Aᴴ * B)ᴴ).trace := by
    rw [a1, a2]
    exact Matrix.trace_mul_comm _ _
  have a4 := two_mul_trace_siteOp v (rotZ V * rotZ W)
  rw [a3, ofReal_two_pow] at a4
  have a5 := congrArg Complex.re a4
  have a6 : (2 : ℂ) = ((2 : ℝ) : ℂ) := (Complex.ofReal_ofNat 2).symm
  rw [a6, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at a5
  rw [adj3_two_two, hg, h1, Complex.re_ofReal_mul, turnedZ_eq, turnedZ_eq, siteOp_mul_same]
  linarith only [a5]

theorem re_trace_turnedZ_of_ne {v w : Fin n} (hvw : v ≠ w) (V W : Rqc.UG 2) :
    (turnedZ n v V * turnedZ n w W).trace.re = 0 := by
  have h := four_mul_trace_siteOp_mul hvw (rotZ V) (rotZ W)
  rw [trace_rotZ, zero_mul, mul_zero] at h
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  rw [turnedZ_eq, turnedZ_eq, (mul_eq_zero.1 h).resolve_left h4, Complex.zero_re]

end Turned

/-! ## The pairings of the operators `siteTensor` -/

section Pairings

variable {n : ℕ}

theorem siteTensor_eq_mint (K : ℕ) (v : Fin n) :
    siteTensor n K v = Rqc.mint (haarU (d := 2)) fun V => tpowι (2 * K) (turnedZ n v V) := rfl

theorem hsRe_siteTensor_map (K : ℕ) (v w : Fin n)
    (L : Matrix (Fin (2 * K) → Reg n 2) (Fin (2 * K) → Reg n 2) ℂ →ₗ[ℂ]
      Matrix (Fin (2 * K) → Reg n 2) (Fin (2 * K) → Reg n 2) ℂ) :
    hsRe (siteTensor n K v) (L (siteTensor n K w)) = ∫ V, ∫ W, hsRe (tpowι (2 * K) (turnedZ n v V))
      (L (tpowι (2 * K) (turnedZ n w W))) ∂haarU (d := 2) ∂haarU (d := 2) := by
  have h1 : hsRe (siteTensor n K v) (L (siteTensor n K w)) =
      ∫ V, hsRe (tpowι (2 * K) (turnedZ n v V)) (L (siteTensor n K w)) ∂haarU (d := 2) :=
    hsRe_mint_left (haarU (d := 2)) (L (siteTensor n K w)) (continuous_tpowι_turnedZ (2 * K) v)
  rw [h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  exact hsRe_map_mint (haarU (d := 2)) L (tpowι (2 * K) (turnedZ n v V)) (continuous_tpowι_turnedZ (2 * K) w)

theorem hsRe_sum_map (K : ℕ) (L : Matrix (Fin (2 * K) → Reg n 2) (Fin (2 * K) → Reg n 2) ℂ →ₗ[ℂ]
      Matrix (Fin (2 * K) → Reg n 2) (Fin (2 * K) → Reg n 2) ℂ) :
    hsRe (siteTensorSum n K) (L (siteTensorSum n K)) =
      ∑ w, ∑ v, hsRe (siteTensor n K v) (L (siteTensor n K w)) := by
  rw [siteTensorSum, map_sum, PermSpaces.hsRe_sum_right]
  exact Finset.sum_congr rfl fun w _ => PermSpaces.hsRe_sum_left _ _

theorem hsRe_siteTensor_self (K : ℕ) (v : Fin n) :
    hsRe (siteTensor n K v) (siteTensor n K v) = 2 ^ (2 * K * n) * (1 / (2 * K + 1)) := by
  have h := hsRe_siteTensor_map K v v LinearMap.id
  simp only [LinearMap.id_apply] at h
  rw [h]
  refine integral_eq_of_forall_eq _ fun V => ?_
  have h1 : ∀ W : Rqc.UG 2, hsRe (tpowι (2 * K) (turnedZ n v V)) (tpowι (2 * K) (turnedZ n v W)) =
      2 ^ (2 * K * n) * adj3 (Rqc.firstQubit (V⁻¹ * W)) 2 2 ^ (2 * K) := fun W => by
    rw [hsRe_tpowι _ (isHermitian_turnedZ v V) (isHermitian_turnedZ v W), re_trace_turnedZ_same, mul_pow, ← pow_mul,
      Nat.mul_comm n (2 * K)]
  have h2 : ∫ W, adj3 (Rqc.firstQubit (V⁻¹ * W)) 2 2 ^ (2 * K) ∂haarU (d := 2) =
      ∫ W, adj3 (Rqc.firstQubit W) 2 2 ^ (2 * K) ∂haarU (d := 2) :=
    integral_mul_left_eq_self (μ := haarU (d := 2)) (fun W : Rqc.UG 2 => adj3 (Rqc.firstQubit W) 2 2 ^ (2 * K)) V⁻¹
  rw [integral_congr_fun _ h1, integral_const_mul, h2, integral_adj3_firstQubit_pow]

theorem hsRe_siteTensor_of_ne {K : ℕ} (hK : 1 ≤ K) {v w : Fin n} (hvw : v ≠ w) :
    hsRe (siteTensor n K v) (siteTensor n K w) = 0 := by
  have h := hsRe_siteTensor_map K v w LinearMap.id
  simp only [LinearMap.id_apply] at h
  rw [h]
  refine integral_eq_of_forall_eq _ fun V => integral_eq_of_forall_eq _ fun W => ?_
  rw [hsRe_tpowι _ (isHermitian_turnedZ v V) (isHermitian_turnedZ w W), re_trace_turnedZ_of_ne hvw,
    zero_pow (by omega : 2 * K ≠ 0)]

/-- A gate on two sites of an edge: all four pairings of the operators at its sites agree. -/
theorem hsRe_siteTensor_edgeT (K : ℕ) (e : Edge n) {v w : Fin n} (hv : v = e.1.1 ∨ v = e.1.2)
    (hw : w = e.1.1 ∨ w = e.1.2) : hsRe (siteTensor n K v) (PermSpaces.edgeT 2 (2 * K) e (siteTensor n K w)) =
      2 ^ (2 * K * n) * (evenMax K / (2 * K + 1)) := by
  rw [hsRe_siteTensor_map]
  refine integral_eq_of_forall_eq _ fun V => integral_eq_of_forall_eq _ fun W => ?_
  obtain ⟨h, hh⟩ := exists_turnedZ_eq_gate e hv V
  obtain ⟨h', hh'⟩ := exists_turnedZ_eq_gate e hw W
  have h1 : hsRe (tpowι (2 * K) (turnedZ n v V)) (PermSpaces.edgeT 2 (2 * K) e (tpowι (2 * K) (turnedZ n w W))) =
      ∫ u : UG (Fin 2 × Fin 2), (turnedZ n v V * (embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) *
        turnedZ n w W * (embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ)).trace.re ^ (2 * K)
          ∂haar (Fin 2 × Fin 2) :=
    hsRe_tpowι_groupTwirl (haar (Fin 2 × Fin 2)) ((rCopyRep (2 * K) (Reg n 2)).comp (gateRep e))
      (fun u : UG (Fin 2 × Fin 2) => embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) (fun _ => rfl)
      (isHermitian_turnedZ v V) (isHermitian_turnedZ w W)
  have h2 : ∀ u : UG (Fin 2 × Fin 2), (turnedZ n v V * (embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) *
        turnedZ n w W * (embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ)).trace.re ^ (2 * K) =
      2 ^ (2 * K * n) * adj3 (h⁻¹ * u * h') 2 2 ^ (2 * K) := fun u => by
    rw [hh, hh', re_trace_gate, mul_pow, ← pow_mul, Nat.mul_comm n (2 * K)]
  have h3 : ∫ u : UG (Fin 2 × Fin 2), adj3 (h⁻¹ * u * h') 2 2 ^ (2 * K) ∂haar (Fin 2 × Fin 2) =
      ∫ u : UG (Fin 2 × Fin 2), adj3 (h⁻¹ * u) 2 2 ^ (2 * K) ∂haar (Fin 2 × Fin 2) := by
    have h4 := integral_mul_right_eq_self (μ := Rqc.haarι (Fin 2 × Fin 2))
      (fun u : UG (Fin 2 × Fin 2) => adj3 (h⁻¹ * u) 2 2 ^ (2 * K)) h'
    simp only [← mul_assoc] at h4
    exact h4
  have h5 : ∫ u : UG (Fin 2 × Fin 2), adj3 (h⁻¹ * u) 2 2 ^ (2 * K) ∂haar (Fin 2 × Fin 2) =
      ∫ u : UG (Fin 2 × Fin 2), adj3 u 2 2 ^ (2 * K) ∂haar (Fin 2 × Fin 2) :=
    integral_mul_left_eq_self (μ := Rqc.haarι (Fin 2 × Fin 2))
      (fun u : UG (Fin 2 × Fin 2) => adj3 u 2 2 ^ (2 * K)) h⁻¹
  have h6 : ∫ u : UG (Fin 2 × Fin 2), adj3 u 2 2 ^ (2 * K) ∂haar (Fin 2 × Fin 2) = evenMax K / (2 * K + 1) :=
    integral_adj3_pow K
  rw [h1, integral_congr_fun _ h2, integral_const_mul, h3, h5, h6]

/-! ## One layer -/

/-- A gate away from the site `w` does not change `siteTensor n K w`. -/
theorem edgeT_siteTensor_of_ne (K : ℕ) {f : Edge n} {w : Fin n} (h1 : w ≠ f.1.1) (h2 : w ≠ f.1.2) :
    PermSpaces.edgeT 2 (2 * K) f (siteTensor n K w) = siteTensor n K w := by
  refine Rqc.groupTwirl_of_inRepCommutant (haar (Fin 2 × Fin 2)) fun u => ?_
  have hc : ∀ W : Rqc.UG 2, embedGate f (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * turnedZ n w W =
      turnedZ n w W * embedGate f (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := fun W =>
    (StrongRelativeOrder.isTriv_embedGate h1 h2 (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (rotZ W)).eq.symm
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin (2 * K) → Reg n 2) (Fin (2 * K) → Reg n 2) ℂ,
    G = tpowι (2 * K) (embedGate f (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := ⟨_, rfl⟩
  have hcont := continuous_tpowι_turnedZ (2 * K) w
  have hpt : (fun W : Rqc.UG 2 => G * tpowι (2 * K) (turnedZ n w W)) =
      fun W : Rqc.UG 2 => tpowι (2 * K) (turnedZ n w W) * G := funext fun W => by
    rw [hG, ← Rqc.tpowι_mul, ← Rqc.tpowι_mul, hc]
  have h3 : G * siteTensor n K w = siteTensor n K w * G := by
    rw [siteTensor_eq_mint, Rqc.mint_mul_left G hcont, Rqc.mint_mul_right G hcont, hpt]
  rw [hG] at h3
  exact h3

theorem foldl_edgeT_of_fixed {j : ℕ} (l : List (Edge n)) {X : Matrix (Fin j → Reg n 2) (Fin j → Reg n 2) ℂ}
    (h : ∀ f ∈ l, PermSpaces.edgeT 2 j f X = X) : l.foldl (fun Y e => edgeTwirlR 2 j e Y) X = X := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : edgeTwirlR 2 j a X = X := h a List.mem_cons_self
    show l.foldl (fun Y e => edgeTwirlR 2 j e Y) (edgeTwirlR 2 j a X) = X
    rw [h1]
    exact ih fun f hf => h f (List.mem_cons_of_mem a hf)

theorem foldl_edgeT_of_mem {j : ℕ} {e : Edge n} (l : List (Edge n)) {X : Matrix (Fin j → Reg n 2) (Fin j → Reg n 2) ℂ}
    (hl : l.Pairwise fun e f => ¬ Touches e f) (he : e ∈ l)
    (h : ∀ f ∈ l, ¬ Touches e f → PermSpaces.edgeT 2 j f X = X) :
    l.foldl (fun Y e => edgeTwirlR 2 j e Y) X = PermSpaces.edgeT 2 j e X := by
  induction l with
  | nil => exact absurd he List.not_mem_nil
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    rcases List.mem_cons.1 he with hea | hel
    · subst hea
      show l.foldl (fun Y e => edgeTwirlR 2 j e Y) (PermSpaces.edgeT 2 j e X) = PermSpaces.edgeT 2 j e X
      refine foldl_edgeT_of_fixed l fun f hf => ?_
      have hT := h1 f hf
      have h3 := PermSpaces.edgeT_comm hT X
      rw [h f (List.mem_cons_of_mem _ hf) hT] at h3
      exact h3.symm
    · have h3 : edgeTwirlR 2 j a X = X := h a List.mem_cons_self (not_touches_comm (h1 e hel))
      show l.foldl (fun Y e => edgeTwirlR 2 j e Y) (edgeTwirlR 2 j a X) = PermSpaces.edgeT 2 j e X
      rw [h3]
      exact ih h2 hel fun f hf => h f (List.mem_cons_of_mem a hf)

/-- The layer acts on `siteTensor n K w` through the gate at `w`, if there is one. -/
theorem layT_siteTensor (K : ℕ) (σ : Equiv.Perm (Fin n)) (w : Fin n) :
    (∃ e : Edge n, (w = e.1.1 ∨ w = e.1.2) ∧
      PermSpaces.layT 2 (2 * K) σ (siteTensor n K w) = PermSpaces.edgeT 2 (2 * K) e (siteTensor n K w)) ∨
        PermSpaces.layT 2 (2 * K) σ (siteTensor n K w) = siteTensor n K w := by
  by_cases hex : ∃ e ∈ matchLayer σ, w = e.1.1 ∨ w = e.1.2
  · obtain ⟨e, he, hwe⟩ := hex
    refine Or.inl ⟨e, hwe, ?_⟩
    rw [← PermSpaces.foldl_matchLayer]
    refine foldl_edgeT_of_mem (matchLayer σ) (pairwise_matchLayer σ) he fun f _ hef => ?_
    refine edgeT_siteTensor_of_ne K (fun hw => hef ?_) (fun hw => hef ?_)
    · rcases hwe with h | h
      · exact Or.inl (h.symm.trans hw)
      · exact Or.inr (Or.inr (Or.inl (h.symm.trans hw)))
    · rcases hwe with h | h
      · exact Or.inr (Or.inl (h.symm.trans hw))
      · exact Or.inr (Or.inr (Or.inr (h.symm.trans hw)))
  · refine Or.inr ?_
    rw [← PermSpaces.foldl_matchLayer]
    exact foldl_edgeT_of_fixed (matchLayer σ) fun f hf =>
      edgeT_siteTensor_of_ne K (fun h => hex ⟨f, hf, Or.inl h⟩) (fun h => hex ⟨f, hf, Or.inr h⟩)

theorem hsRe_tpowι_tpowRepι (K : ℕ) (ν : Measure (UG (Reg n 2))) [IsProbabilityMeasure ν] (v w : Fin n)
    (V W : Rqc.UG 2) : hsRe (tpowι (2 * K) (turnedZ n v V))
      (Rqc.groupTwirl ν (Rqc.tpowRepι (2 * K) (Reg n 2)) (tpowι (2 * K) (turnedZ n w W))) =
    ∫ U : UG (Reg n 2), (turnedZ n v V * ((U : Matrix (Reg n 2) (Reg n 2) ℂ) * turnedZ n w W *
      (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ)).trace.re ^ (2 * K) ∂ν :=
  hsRe_tpowι_groupTwirl ν (Rqc.tpowRepι (2 * K) (Reg n 2))
    (fun U : UG (Reg n 2) => (U : Matrix (Reg n 2) (Reg n 2) ℂ)) (fun _ => rfl)
    (isHermitian_turnedZ v V) (isHermitian_turnedZ w W)

theorem even_pow_nonneg (K : ℕ) (r : ℝ) : 0 ≤ r ^ (2 * K) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg r) K

/-- All pairings after one layer are nonnegative, because the number of copies is even. -/
theorem hsRe_siteTensor_layT_nonneg (K : ℕ) (σ : Equiv.Perm (Fin n)) (v w : Fin n) :
    0 ≤ hsRe (siteTensor n K v) (PermSpaces.layT 2 (2 * K) σ (siteTensor n K w)) := by
  rw [hsRe_siteTensor_map]
  refine integral_nonneg fun V => integral_nonneg fun W => ?_
  have h1 : PermSpaces.layT 2 (2 * K) σ (tpowι (2 * K) (turnedZ n w W)) =
      Rqc.groupTwirl (ApproxDesign.circuitLaw 2 (matchLayer σ).get) (Rqc.tpowRepι (2 * K) (Reg n 2))
        (tpowι (2 * K) (turnedZ n w W)) :=
    ((groupTwirl_circuitLaw (2 * K) (matchLayer σ) (tpowι (2 * K) (turnedZ n w W))).trans
      (PermSpaces.foldl_matchLayer σ (tpowι (2 * K) (turnedZ n w W)))).symm
  show 0 ≤ hsRe (tpowι (2 * K) (turnedZ n v V)) (PermSpaces.layT 2 (2 * K) σ (tpowι (2 * K) (turnedZ n w W)))
  rw [h1, hsRe_tpowι_tpowRepι]
  exact integral_nonneg fun U => even_pow_nonneg K _

theorem two_mul_evenMax_le_one {K : ℕ} (hK : 1 ≤ K) : 2 * evenMax K ≤ 1 := by
  rw [two_mul_evenMax]
  exact inv_le_one_of_one_le₀ (one_lt_invMax hK).le

/-- The contribution of one site to the form of a layer. -/
theorem sum_hsRe_layT_ge {K : ℕ} (hK : 1 ≤ K) (σ : Equiv.Perm (Fin n)) (w : Fin n) :
    2 * evenMax K * (2 ^ (2 * K * n) * (1 / (2 * K + 1))) ≤
      ∑ v, hsRe (siteTensor n K v) (PermSpaces.layT 2 (2 * K) σ (siteTensor n K w)) := by
  have hnn : ∀ v, 0 ≤ hsRe (siteTensor n K v) (PermSpaces.layT 2 (2 * K) σ (siteTensor n K w)) := fun v =>
    hsRe_siteTensor_layT_nonneg K σ v w
  have hD : (0 : ℝ) ≤ 2 ^ (2 * K * n) * (1 / (2 * K + 1)) := by positivity
  rcases layT_siteTensor K σ w with ⟨e, hwe, he⟩ | h
  · rw [he] at hnn ⊢
    have h1 : ∑ v ∈ ({e.1.1, e.1.2} : Finset (Fin n)),
        hsRe (siteTensor n K v) (PermSpaces.edgeT 2 (2 * K) e (siteTensor n K w)) ≤
          ∑ v, hsRe (siteTensor n K v) (PermSpaces.edgeT 2 (2 * K) e (siteTensor n K w)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hnn v
    rw [Finset.sum_pair e.2, hsRe_siteTensor_edgeT K e (Or.inl rfl) hwe,
      hsRe_siteTensor_edgeT K e (Or.inr rfl) hwe] at h1
    refine le_trans (le_of_eq ?_) h1
    ring
  · have h1 : hsRe (siteTensor n K w) (PermSpaces.layT 2 (2 * K) σ (siteTensor n K w)) ≤
        ∑ v, hsRe (siteTensor n K v) (PermSpaces.layT 2 (2 * K) σ (siteTensor n K w)) :=
      Finset.single_le_sum (f := fun v => hsRe (siteTensor n K v) (PermSpaces.layT 2 (2 * K) σ (siteTensor n K w)))
        (fun v _ => hnn v) (Finset.mem_univ w)
    refine le_trans ?_ h1
    rw [h, hsRe_siteTensor_self]
    exact mul_le_of_le_one_left hD (two_mul_evenMax_le_one hK)

end Pairings

/-! ## The Haar value -/

section HaarValue

variable {n : ℕ}

/-- A unitary matrix that turns `σ_x` into `σ_z`. -/
def tiltMat : Matrix (Fin 2) (Fin 2) ℂ := !![⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩; ⟨-1 / 2, 1 / 2⟩, ⟨1 / 2, -1 / 2⟩]

theorem tiltMat_mul_conjTranspose : tiltMat * tiltMatᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> refine Complex.ext ?_ ?_ <;>
    simp [tiltMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> norm_num

theorem tiltMat_conj : tiltMat * pauliMat 0 * tiltMatᴴ = pauliMat 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> refine Complex.ext ?_ ?_ <;>
    simp [tiltMat, pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> norm_num

/-- `tiltMat` as a group element. -/
def tiltU : Rqc.UG 2 := ⟨tiltMat, Rqc.mem_unitaryGroup_iff_mul_conjTranspose.2 tiltMat_mul_conjTranspose⟩

theorem sigmaX_eq : pauliMat 0 = Matrix.single 0 1 (1 : ℂ) + (Matrix.single 0 1 (1 : ℂ))ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMat]

/-- `V σ_z Vᴴ` at the site `w` is conjugate to `|0⟩⟨1| + |1⟩⟨0|`. -/
theorem turnedZ_eq_conj (w : Fin n) (W : Rqc.UG 2) : turnedZ n w W =
    (ApproxDesign.siteU w (W * tiltU) : Matrix (Reg n 2) (Reg n 2) ℂ) *
      (StrongRelativeOrder.cutOp w 0 1 + (StrongRelativeOrder.cutOp w 0 1)ᴴ) *
        (ApproxDesign.siteU w (W * tiltU) : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ := by
  have h1 : (ApproxDesign.siteU w (W * tiltU) : Matrix (Reg n 2) (Reg n 2) ℂ) =
      siteOp w ((W : Matrix (Fin 2) (Fin 2) ℂ) * tiltMat) := rfl
  have h2 : rotZ W = (W : Matrix (Fin 2) (Fin 2) ℂ) * tiltMat * pauliMat 0 *
      ((W : Matrix (Fin 2) (Fin 2) ℂ) * tiltMat)ᴴ := by
    rw [rotZ, ← tiltMat_conj, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h1, StrongRelativeOrder.cutOp_eq_siteOp, siteOp_conjTranspose, siteOp_conjTranspose, ← siteOp_add, ← sigmaX_eq,
    siteOp_mul_same, siteOp_mul_same, ← h2, turnedZ_eq]

/-- For Hermitian `P` the trace against `X + Xᴴ` is twice the real part of that against `X`. -/
theorem pow_re_trace_le {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (U X : Matrix ι ι ℂ) (K : ℕ) :
    (P * (U * (X + Xᴴ) * Uᴴ)).trace.re ^ (2 * K) ≤ 4 ^ K * ‖(Pᴴ * (U * X * Uᴴ)).trace‖ ^ (2 * K) := by
  have h1 : (P * (U * Xᴴ * Uᴴ)).trace = star (P * (U * X * Uᴴ)).trace := by
    have h2 : (U * X * Uᴴ)ᴴ = U * Xᴴ * Uᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, h2, hP.eq]
    exact Matrix.trace_mul_comm _ _
  have h3 : (P * (U * (X + Xᴴ) * Uᴴ)).trace.re = 2 * (P * (U * X * Uᴴ)).trace.re := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, h1, Complex.add_re, Complex.star_def,
      Complex.conj_re, two_mul]
  rw [h3, hP.eq]
  generalize (P * (U * X * Uᴴ)).trace = z
  have h4 : (2 * z.re) ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
    have h5 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
    rw [sq_abs] at h5
    linarith only [h5]
  have h6 := pow_le_pow_left₀ (sq_nonneg _) h4 K
  rw [mul_pow 4 (‖z‖ ^ 2) K, ← pow_mul, ← pow_mul] at h6
  exact h6

end HaarValue

end LowerSharp

open LowerSharp

theorem hsN_siteTensorSum (n : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    hsN (siteTensorSum n K) = n * (2 : ℝ) ^ (2 * K * n) / (2 * K + 1) := by
  have h := hsRe_sum_map (n := n) K LinearMap.id
  simp only [LinearMap.id_apply] at h
  have h1 : ∀ w : Fin n, ∑ v, hsRe (siteTensor n K v) (siteTensor n K w) =
      (2 : ℝ) ^ (2 * K * n) * (1 / (2 * K + 1)) := fun w => by
    rw [Finset.sum_eq_single w (fun v _ hv => hsRe_siteTensor_of_ne hK hv)
      (fun hw => absurd (Finset.mem_univ w) hw), hsRe_siteTensor_self]
  have h2 : hsN (siteTensorSum n K) = hsRe (siteTensorSum n K) (siteTensorSum n K) := rfl
  rw [h2, h, Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **One layer**, from `integral_adj3_pow`. -/
theorem form_siteTensorSum_ge (n : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    2 * evenMax K * hsN (siteTensorSum n K) ≤ hsRe (siteTensorSum n K) (matchMean 2 (2 * K) n (siteTensorSum n K)) := by
  have hσ : ∀ σ : Equiv.Perm (Fin n), 2 * evenMax K * hsN (siteTensorSum n K) ≤
      hsN (PermSpaces.layT 2 (2 * K) σ (siteTensorSum n K)) := by
    intro σ
    have h1 : hsN (PermSpaces.layT 2 (2 * K) σ (siteTensorSum n K)) =
        hsRe (siteTensorSum n K) (PermSpaces.layT 2 (2 * K) σ (siteTensorSum n K)) :=
      Rqc.hsRe_proj_self (PermSpaces.isHSProjection_layT σ) (siteTensorSum n K)
    have h2 := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (Fin n))) => sum_hsRe_layT_ge hK σ w
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    rw [h1, hsRe_sum_map, hsN_siteTensorSum n hK]
    refine le_trans (le_of_eq ?_) h2
    ring
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h3 := Finset.sum_le_sum fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n)))) => hσ σ
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h3
  rw [hsRe_matchMean_self, le_inv_mul_iff₀ hf]
  exact h3

/-- **The Haar value of the test.** `σ_z` at one site is unitarily equivalent to `|0⟩⟨1| + |1⟩⟨0|`, and the two terms give
complex conjugate traces. So the bound is `4^K` times that of `integral_conj_pow_le`. -/
theorem integral_trace_conj_pow_le {n : ℕ} (v w : Fin n) (V W : Rqc.UG 2) (K : ℕ) :
    ∫ U : UG (Reg n 2), (turnedZ n v V * ((U : Matrix (Reg n 2) (Reg n 2) ℂ) * turnedZ n w W *
      (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ)).trace.re ^ (2 * K) ∂haar (Reg n 2) ≤ 16 ^ K * (K.factorial : ℝ) := by
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Reg n 2) (Reg n 2) ℂ, P = turnedZ n v V := ⟨_, rfl⟩
  have hPh : P.IsHermitian := by
    rw [hP]
    exact isHermitian_turnedZ v V
  have hPu : P ∈ Matrix.unitaryGroup (Reg n 2) ℂ := by
    rw [hP]
    exact turnedZ_mem_unitaryGroup v V
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Reg n 2) (Reg n 2) ℂ, X = StrongRelativeOrder.cutOp w 0 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : UG (Reg n 2), G = ApproxDesign.siteU w (W * tiltU) := ⟨_, rfl⟩
  have hW : turnedZ n w W = (G : Matrix (Reg n 2) (Reg n 2) ℂ) * (X + Xᴴ) * (G : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ := by
    rw [hG, hX]
    exact turnedZ_eq_conj w W
  have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
  have hH : ∫ U : UG (Reg n 2), ‖(Pᴴ * ((U : Matrix (Reg n 2) (Reg n 2) ℂ) * X *
      (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ)).trace‖ ^ (2 * K) ∂haar (Reg n 2) ≤ 4 ^ K * (K.factorial : ℝ) := by
    rw [hX]
    exact StrongRelativeOrder.integral_conj_pow_le (StrongRelativeOrder.siteIns_injective w 1)
      (StrongRelativeOrder.siteIns_injective w 0) (StrongRelativeOrder.siteIns_ne w h01) hPu K
  have hcont : Continuous fun U : UG (Reg n 2) => ‖(Pᴴ * ((U : Matrix (Reg n 2) (Reg n 2) ℂ) * X *
      (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ)).trace‖ ^ (2 * K) :=
    ((continuous_const.matrix_mul ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val.matrix_conjTranspose)).matrix_trace.norm).pow (2 * K)
  rw [← hP]
  calc ∫ U : UG (Reg n 2), (P * ((U : Matrix (Reg n 2) (Reg n 2) ℂ) * turnedZ n w W *
        (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ)).trace.re ^ (2 * K) ∂haar (Reg n 2)
      = ∫ U : UG (Reg n 2), (P * (((U * G : UG (Reg n 2)) : Matrix (Reg n 2) (Reg n 2) ℂ) * (X + Xᴴ) *
          ((U * G : UG (Reg n 2)) : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ)).trace.re ^ (2 * K) ∂haar (Reg n 2) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        have e1 : ((U * G : UG (Reg n 2)) : Matrix (Reg n 2) (Reg n 2) ℂ) =
            (U : Matrix (Reg n 2) (Reg n 2) ℂ) * (G : Matrix (Reg n 2) (Reg n 2) ℂ) := rfl
        have e2 : (U : Matrix (Reg n 2) (Reg n 2) ℂ) * turnedZ n w W * (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ =
            ((U * G : UG (Reg n 2)) : Matrix (Reg n 2) (Reg n 2) ℂ) * (X + Xᴴ) *
              ((U * G : UG (Reg n 2)) : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ := by
          rw [e1, hW, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        beta_reduce
        rw [e2]
    _ = ∫ U : UG (Reg n 2), (P * ((U : Matrix (Reg n 2) (Reg n 2) ℂ) * (X + Xᴴ) *
          (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ)).trace.re ^ (2 * K) ∂haar (Reg n 2) :=
        integral_mul_right_eq_self (μ := haar (Reg n 2)) (fun U : UG (Reg n 2) =>
          (P * ((U : Matrix (Reg n 2) (Reg n 2) ℂ) * (X + Xᴴ) *
            (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ)).trace.re ^ (2 * K)) G
    _ ≤ ∫ U : UG (Reg n 2), 4 ^ K * ‖(Pᴴ * ((U : Matrix (Reg n 2) (Reg n 2) ℂ) * X *
          (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ)).trace‖ ^ (2 * K) ∂haar (Reg n 2) :=
        integral_mono_of_nonneg (.of_forall fun U => even_pow_nonneg K _)
          ((integrable_haar_of_continuous hcont).const_mul _)
          (.of_forall fun U => pow_re_trace_le hPh (U : Matrix (Reg n 2) (Reg n 2) ℂ) X K)
    _ = 4 ^ K * ∫ U : UG (Reg n 2), ‖(Pᴴ * ((U : Matrix (Reg n 2) (Reg n 2) ℂ) * X *
          (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ)).trace‖ ^ (2 * K) ∂haar (Reg n 2) := integral_const_mul _ _
    _ ≤ 4 ^ K * (4 ^ K * (K.factorial : ℝ)) := mul_le_mul_of_nonneg_left hH (by positivity)
    _ = 16 ^ K * (K.factorial : ℝ) := by
        rw [← mul_assoc, ← mul_pow]
        norm_num

/-- The test as a form in the sector `(K, K)`. -/
theorem formAvg_test {n : ℕ} (ν : Measure (UG (Reg n 2))) (v w : Fin n) (V W : Rqc.UG 2) (K : ℕ) :
    formAvg ν (StrongRelativeOrder.linVec (StrongRelativeOrder.traceKer (turnedZ n v V) (turnedZ n w W)) K) =
      ∫ U : UG (Reg n 2), (turnedZ n v V * ((U : Matrix (Reg n 2) (Reg n 2) ℂ) * turnedZ n w W *
        (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ)).trace.re ^ (2 * K) ∂ν := by
  rw [StrongRelativeOrder.formAvg_linVec]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  beta_reduce
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : ℂ) = (turnedZ n v V * ((U : Matrix (Reg n 2) (Reg n 2) ℂ) * turnedZ n w W *
      (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ)).trace :=
    ⟨_, ofReal_re_trace_mul (isHermitian_turnedZ v V)
      (Matrix.isHermitian_mul_mul_conjTranspose (U : Matrix (Reg n 2) (Reg n 2) ℂ) (isHermitian_turnedZ w W))⟩
  rw [StrongRelativeOrder.linSum_traceKer, (isHermitian_turnedZ v V).eq, ← ht, Complex.norm_real, Complex.ofReal_re,
    Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]

/-- The same mean over a strong relative-error design. -/
theorem integral_trace_conj_pow_le_of_design {n k K : ℕ} {ε : ℝ} (hK : 2 * K ≤ k) {ν : Measure (UG (Reg n 2))}
    (hν : IsStrongRelativeDesign ν k ε) (v w : Fin n) (V W : Rqc.UG 2) :
    ∫ U : UG (Reg n 2), (turnedZ n v V * ((U : Matrix (Reg n 2) (Reg n 2) ℂ) * turnedZ n w W *
      (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ)).trace.re ^ (2 * K) ∂ν ≤ (1 + ε) * (16 ^ K * (K.factorial : ℝ)) := by
  have hprob : IsProbabilityMeasure ν := hν.1
  have hne : Nonempty (Reg n 2) := ⟨fun _ => 0⟩
  have h0 := (formAvg_bounds_of_isStrongRelativeDesign hν (p := 0) (p' := 0) (Nat.zero_le k)
    (StrongRelativeOrder.linVec (StrongRelativeOrder.traceKer (turnedZ n v V) (turnedZ n w W)) 0)).2
  rw [formAvg_test, formAvg_test] at h0
  simp only [Nat.mul_zero, pow_zero, integral_const, probReal_univ, one_smul, mul_one] at h0
  have h1 := (formAvg_bounds_of_isStrongRelativeDesign hν (p := K) (p' := K) (by omega)
    (StrongRelativeOrder.linVec (StrongRelativeOrder.traceKer (turnedZ n v V) (turnedZ n w W)) K)).2
  rw [formAvg_test, formAvg_test] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (integral_trace_conj_pow_le v w V W K) (zero_le_one.trans h0))

/-- The form after `T` layers. -/
theorem hsRe_pow_siteTensorSum_le {n k K T : ℕ} {ε : ℝ} (hK : 2 * K ≤ k)
    (hD : IsStrongRelativeDesign (scheduleLaw 2 (matchingSchedule n T)) k ε) :
    hsRe (siteTensorSum n K) ((matchMean 2 (2 * K) n ^ T) (siteTensorSum n K)) ≤
      n ^ 2 * ((1 + ε) * (16 ^ K * (K.factorial : ℝ))) := by
  have h1 : ∀ w v : Fin n, hsRe (siteTensor n K v) ((matchMean 2 (2 * K) n ^ T) (siteTensor n K w)) ≤
      (1 + ε) * (16 ^ K * (K.factorial : ℝ)) := by
    intro w v
    have h2 : ∀ V W : Rqc.UG 2, hsRe (tpowι (2 * K) (turnedZ n v V))
        ((matchMean 2 (2 * K) n ^ T) (tpowι (2 * K) (turnedZ n w W))) =
          ∫ U : UG (Reg n 2), (turnedZ n v V * ((U : Matrix (Reg n 2) (Reg n 2) ℂ) * turnedZ n w W *
            (U : Matrix (Reg n 2) (Reg n 2) ℂ)ᴴ)).trace.re ^ (2 * K) ∂scheduleLaw 2 (matchingSchedule n T) := fun V W => by
      rw [← PermSpaces.groupTwirl_matchingSchedule]
      exact hsRe_tpowι_tpowRepι K (scheduleLaw 2 (matchingSchedule n T)) v w V W
    have h3 : ∀ V W : Rqc.UG 2, 0 ≤ hsRe (tpowι (2 * K) (turnedZ n v V))
        ((matchMean 2 (2 * K) n ^ T) (tpowι (2 * K) (turnedZ n w W))) := fun V W => by
      rw [h2]
      exact integral_nonneg fun U => even_pow_nonneg K _
    have h4 : ∀ V W : Rqc.UG 2, hsRe (tpowι (2 * K) (turnedZ n v V))
        ((matchMean 2 (2 * K) n ^ T) (tpowι (2 * K) (turnedZ n w W))) ≤ (1 + ε) * (16 ^ K * (K.factorial : ℝ)) :=
      fun V W => by
        rw [h2]
        exact integral_trace_conj_pow_le_of_design hK hD v w V W
    rw [hsRe_siteTensor_map]
    exact integral_le_of_forall_le _ (fun V => integral_nonneg fun W => h3 V W) fun V =>
      integral_le_of_forall_le _ (fun W => h3 V W) fun W => h4 V W
  rw [hsRe_sum_map]
  refine (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun v _ => h1 w v).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The necessary depth for qubits** (`StrongRelMatchingSharpLower`). -/
theorem strongRelMatchingSharpLower : StrongRelMatchingSharpLower := by
  intro n k K T ε hn hK hKk hε hD
  have h1 := pow_mul_hsN_le_hsRe_pow (mul_pos two_pos (evenMax_pos K)).le (form_siteTensorSum_ge n hK) T
  have h2 := h1.trans (hsRe_pow_siteTensorSum_le hKk hD)
  rw [hsN_siteTensorSum n hK, two_mul_evenMax] at h2
  have hF : 0 < invMax K := invMax_pos K
  have hFl : 0 < Real.log (invMax K) := log_invMax_pos hK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hK0 : (0 : ℝ) < 2 * K + 1 := by positivity
  have hf0 : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  have hε0 : 0 < 1 + ε := by linarith only [hε]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 : ℝ) ^ (2 * K * n) := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (1 + ε) * (n * (2 * K + 1) * 16 ^ K * (K.factorial : ℝ)) := ⟨_, rfl⟩
  have hR0 : 0 < R := by
    rw [hR]
    positivity
  have hFT : 0 < invMax K ^ T := pow_pos hF T
  have h3 : A ≤ invMax K ^ T * R := by
    rw [← hA, inv_pow, ← div_eq_inv_mul, div_div, div_le_iff₀ (mul_pos hK0 hFT)] at h2
    have h4 : (n : ℝ) * A ≤ n * (invMax K ^ T * R) := by
      refine h2.trans (le_of_eq ?_)
      rw [hR]
      ring
    exact le_of_mul_le_mul_left h4 hn0
  have h5 := Real.log_le_log hA0 h3
  rw [Real.log_mul hFT.ne' hR0.ne', Real.log_pow, hA, Real.log_pow] at h5
  have h6 : ((2 * K * n : ℕ) : ℝ) = 2 * K * n := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [h6] at h5
  have h7 : Real.log (((K : ℝ) + 1) * (K + 2) * (2 * K + 3) / 12) = Real.log (invMax K) := rfl
  rw [h7, ← hR, div_le_iff₀ hFl]
  linarith only [h5]

end StrongKDesign.MatchingStrongRelative

end

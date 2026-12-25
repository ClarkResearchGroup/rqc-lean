import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Misc.AdaptiveTests.Strategy
import RqcLean.Channel.Index

/-!
# Strategy duality (Gutoski–Watrous) in finite dimension

For deterministic strategies and co-strategies (`Misc/AdaptiveTests/Strategy.lean`) on the wires
`Wires β α r` of `r` rounds, with nonempty input and output spaces, this file proves the two duality
theorems of G. Gutoski and J. Watrous (STOC 2007) and G. Gutoski (J. Math. Phys. 53, 032202 (2012)) that
the Eisert notes use in §3.

* **Maximum-acceptance duality.** `exists_coStrategy_smul_sub_posSemidef`: if `M ⪰ 0` and
  `re Tr(M S) ≤ t` for every strategy `S`, then `M ⪯ t N` for some co-strategy `N`.
  The mirror statement `exists_strategy_smul_sub_posSemidef`: if `re Tr(M N) ≤ t` for every co-strategy
  `N`, then `M ⪯ t S` for some strategy `S`.
* **Strategy-norm duality** (Gutoski, Section 4, dual program (2)). `exists_strategy_smul_sub_add_posSemidef`:
  if `re Tr(Y Δ) ≤ t` whenever `-N ⪯ Y ⪯ N` for a co-strategy `N`, then `-t S ⪯ Δ ⪯ t S` for some strategy
  `S`. The converse is `re_trace_mul_le_of_smul_sub_add_posSemidef`.
* **Eisert Lemma 3.1 (positive envelopes).** `exists_posEnvelope`: if two strategies `S₁, S₂` satisfy
  `re Tr(T (S₁ − S₂)) ≤ ε` for every tester `T` (acceptance bias at most `ε`, the half-trace-norm
  convention), then `S₁ − S₂ = X₊ − X₋` with `X₊, X₋ ⪰ 0` and `Tr(N X₊) = Tr(N X₋) = ε` for every
  co-strategy `N`. The tester form with a general Hermitian `Δ` is `exists_strategy_of_tester_le`.

Supporting results:

* `exists_posSemidef_of_forall`, `exists_posSemidef_pair_of_forall`: a compact convex set of Hermitian
  matrices (or of pairs) that every state `ρ ⪰ 0` sees with nonnegative expectation contains a positive
  semidefinite element. This is the only use of the Hahn–Banach separation theorem.
* `exists_smul_sub_posSemidef_of_dual`: one half of a duality transfers to the other half through
  the separation lemma.
* `convex_setOf_isStrategy`, `isCompact_setOf_isStrategy`, `convex_setOf_isCoStrategy`,
  `isCompact_setOf_isCoStrategy`: the sets of strategies and co-strategies are convex (closed under
  mixtures) and compact; `isStrategy_smul_one`, `isCoStrategy_smul_one`: the uniform ones.

Proof of the maximum-acceptance duality, by induction on the number of rounds. Write `HC_r` for the
operators `Ξ ⪰ 0` on `Wires β α r × α` with `Tr_{I} Ξ` a co-strategy. Four statements alternate:
`(A_r)` strategies vs co-strategies, `(D_r)` `{S ⊗ 1}` vs `HC_r`, `(C_r)` `HC_r` vs `{S ⊗ 1}`,
`(B_{r+1})` co-strategies vs strategies. `A_r ⇒ D_r` and `C_r ⇒ B_{r+1}` are explicit constructions
(`Ξ = M/t + (N − Tr_I M / t) ⊗ 1/|α|`, and the same with the last output); `D_r ⇒ C_r` and
`B_{r+1} ⇒ A_{r+1}` are `exists_smul_sub_posSemidef_of_dual`, which needs compactness of the strategy and
co-strategy sets. The norm duality then follows from `A_r` and the separation lemma for pairs.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

/-! ## Separation from the positive semidefinite cone -/

section Separation

variable {m n : Type*}

/-- Complex matrices form a locally convex real topological vector space (not a global instance: the
topology of `Matrix` is the product topology, and this goes through the sup norm). -/
theorem locallyConvexSpace_matrix [Fintype m] [Fintype n] : LocallyConvexSpace ℝ (Matrix m n ℂ) := by
  let _i1 : NormedAddCommGroup (Matrix m n ℂ) := Matrix.normedAddCommGroup
  let _i2 : NormedSpace ℝ (Matrix m n ℂ) := Matrix.normedSpace
  exact NormedSpace.toLocallyConvexSpace

/-- Every `ℂ`-linear functional on square matrices is `X ↦ Tr(P X)`. -/
theorem exists_trace_mul_eq [Fintype m] [DecidableEq m] (g : Matrix m m ℂ →ₗ[ℂ] ℂ) : ∃ P : Matrix m m ℂ, ∀ X, g X = (P * X).trace := by
  refine ⟨Matrix.of fun i j => g (single j i 1), fun X => ?_⟩
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single j i (X j i) = X j i • single j i (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one],
    map_smul, smul_eq_mul, mul_comm]

/-- `re Tr(Pᴴ X) = re Tr(P X)` for Hermitian `X`. -/
theorem re_trace_conjTranspose_mul_of_isHermitian [Fintype m] (P : Matrix m m ℂ) {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    (Pᴴ * X).trace.re = (P * X).trace.re := by
  have h : Pᴴ * X = (X * P)ᴴ := by rw [conjTranspose_mul, hX.eq]
  rw [h, trace_conjTranspose, trace_mul_comm X P]
  simp

theorem isHermitian_real_smul {A : Matrix m m ℂ} (hA : A.IsHermitian) (t : ℝ) : (t • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hA.eq, star_trivial]

/-- If `re Tr(P X) ≥ 0` for every `X ⪰ 0`, then the Hermitian part of `P` is positive semidefinite, and
it has the same pairing as `P` with Hermitian matrices. -/
theorem posSemidef_hermPart [Fintype m] [DecidableEq m] {P : Matrix m m ℂ}
    (hP : ∀ X : Matrix m m ℂ, X.PosSemidef → 0 ≤ (P * X).trace.re) :
    ((2⁻¹ : ℝ) • (P + Pᴴ)).PosSemidef ∧
      ∀ X : Matrix m m ℂ, X.IsHermitian → (((2⁻¹ : ℝ) • (P + Pᴴ)) * X).trace.re = (P * X).trace.re := by
  have key : ∀ X : Matrix m m ℂ, X.IsHermitian →
      (((2⁻¹ : ℝ) • (P + Pᴴ)) * X).trace.re = (P * X).trace.re := by
    intro X hX
    rw [Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, Complex.smul_re, Complex.add_re,
      re_trace_conjTranspose_mul_of_isHermitian P hX, smul_eq_mul]
    ring
  refine ⟨posSemidef_of_re_nonneg ?_ fun x => ?_, key⟩
  · rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, star_trivial,
      add_comm]
  · have hv := posSemidef_vecMulVec_self_star x
    rw [← trace_mul_vecMulVec, key _ hv.isHermitian]
    exact hP _ hv

/-- **Separation for pairs.** Let `C` be a compact convex set of pairs of Hermitian matrices. If for all
`ρ, σ ⪰ 0` some `(X, Y) ∈ C` has `re Tr(ρ X) + re Tr(σ Y) ≥ 0`, then some `(X, Y) ∈ C` has `X, Y ⪰ 0`. -/
theorem exists_posSemidef_pair_of_forall [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {C : Set (Matrix m m ℂ × Matrix n n ℂ)} (hC : IsCompact C)
    (hcv : Convex ℝ C) (hH : ∀ p ∈ C, p.1.IsHermitian ∧ p.2.IsHermitian)
    (h : ∀ (ρ : Matrix m m ℂ) (σ : Matrix n n ℂ), ρ.PosSemidef → σ.PosSemidef →
      ∃ p ∈ C, 0 ≤ (ρ * p.1).trace.re + (σ * p.2).trace.re) :
    ∃ p ∈ C, p.1.PosSemidef ∧ p.2.PosSemidef := by
  by_contra hne
  push Not at hne
  let K : Set (Matrix m m ℂ × Matrix n n ℂ) := {p | p.1.PosSemidef ∧ p.2.PosSemidef}
  have hKcv : Convex ℝ K := by
    rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb -
    exact ⟨(hp1.smul ha).add (hq1.smul hb), (hp2.smul ha).add (hq2.smul hb)⟩
  have hKcl : IsClosed K :=
    (posSemidef_is_closed.preimage continuous_fst).inter (posSemidef_is_closed.preimage continuous_snd)
  have hdisj : Disjoint C K := Set.disjoint_left.2 fun p hp hpK => hne p hp hpK.1 hpK.2
  have _i1 := locallyConvexSpace_matrix (m := m) (n := m)
  have _i2 := locallyConvexSpace_matrix (m := n) (n := n)
  obtain ⟨f, u, v, hfC, huv, hfK⟩ :=
    RCLike.geometric_hahn_banach_compact_closed (𝕜 := ℂ) hcv hC hKcv hKcl hdisj
  simp only [RCLike.re_to_complex] at hfC hfK
  have hv : v < 0 := by simpa using hfK 0 ⟨PosSemidef.zero, PosSemidef.zero⟩
  have hfK0 : ∀ b ∈ K, 0 ≤ (f b).re := by
    intro b hb
    by_contra hneg
    push Not at hneg
    have hc : 0 < 2 * v / (f b).re := div_pos_of_neg_of_neg (by linarith) hneg
    have h1 := hfK _ (show (2 * v / (f b).re) • b ∈ K from ⟨hb.1.smul hc.le, hb.2.smul hc.le⟩)
    rw [← Complex.coe_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul, div_mul_cancel₀ _ hneg.ne] at h1
    linarith
  let g₁ : Matrix m m ℂ →ₗ[ℂ] ℂ := (f : (Matrix m m ℂ × Matrix n n ℂ) →ₗ[ℂ] ℂ).comp (LinearMap.inl ℂ _ _)
  let g₂ : Matrix n n ℂ →ₗ[ℂ] ℂ := (f : (Matrix m m ℂ × Matrix n n ℂ) →ₗ[ℂ] ℂ).comp (LinearMap.inr ℂ _ _)
  obtain ⟨P₁, hP₁⟩ := exists_trace_mul_eq g₁
  obtain ⟨P₂, hP₂⟩ := exists_trace_mul_eq g₂
  have hf : ∀ p : Matrix m m ℂ × Matrix n n ℂ, f p = (P₁ * p.1).trace + (P₂ * p.2).trace := by
    intro p
    rw [← hP₁, ← hP₂]
    have hp : p = (p.1, 0) + (0, p.2) := by simp
    conv_lhs => rw [hp]
    rw [map_add]
    rfl
  have hP₁0 : ∀ X : Matrix m m ℂ, X.PosSemidef → 0 ≤ (P₁ * X).trace.re := by
    intro X hX
    simpa [hf] using hfK0 (X, 0) ⟨hX, PosSemidef.zero⟩
  have hP₂0 : ∀ Y : Matrix n n ℂ, Y.PosSemidef → 0 ≤ (P₂ * Y).trace.re := by
    intro Y hY
    simpa [hf] using hfK0 (0, Y) ⟨PosSemidef.zero, hY⟩
  obtain ⟨hρ, hρe⟩ := posSemidef_hermPart hP₁0
  obtain ⟨hσ, hσe⟩ := posSemidef_hermPart hP₂0
  obtain ⟨p, hp, hpos⟩ := h _ _ hρ hσ
  rw [hρe _ (hH p hp).1, hσe _ (hH p hp).2] at hpos
  have := hfC p hp
  rw [hf, Complex.add_re] at this
  linarith

/-- **Separation.** Let `C` be a compact convex set of Hermitian matrices. If for every `ρ ⪰ 0` some
`X ∈ C` has `re Tr(ρ X) ≥ 0`, then `C` contains a positive semidefinite matrix. -/
theorem exists_posSemidef_of_forall [Fintype m] [DecidableEq m] {C : Set (Matrix m m ℂ)} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hH : ∀ X ∈ C, X.IsHermitian) (h : ∀ ρ : Matrix m m ℂ, ρ.PosSemidef → ∃ X ∈ C, 0 ≤ (ρ * X).trace.re) :
    ∃ X ∈ C, X.PosSemidef := by
  have hC' : IsCompact ((fun X : Matrix m m ℂ => (X, (0 : Matrix m m ℂ))) '' C) :=
    hC.image (continuous_id.prodMk continuous_const)
  have hcv' : Convex ℝ ((fun X : Matrix m m ℂ => (X, (0 : Matrix m m ℂ))) '' C) := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ a b ha hb hab
    exact ⟨a • X + b • Y, hcv hX hY ha hb hab, by simp⟩
  obtain ⟨_, ⟨X, hX, rfl⟩, hXp, -⟩ := exists_posSemidef_pair_of_forall hC' hcv'
    (by rintro _ ⟨X, hX, rfl⟩; exact ⟨hH X hX, isHermitian_zero⟩)
    (fun ρ σ hρ _ => by
      obtain ⟨X, hX, hXρ⟩ := h ρ hρ
      exact ⟨(X, 0), ⟨X, hX, rfl⟩, by simpa using hXρ⟩)
  exact ⟨X, hX, hXp⟩

/-- **Transfer of duality.** Let `𝒳` be a nonempty compact convex set of positive semidefinite matrices
and `𝒴` any set. Suppose that every `ρ ⪰ 0` with `re Tr(ρ X) ≤ c` on `𝒳` satisfies `ρ ⪯ c Y` for some
`Y ∈ 𝒴`. Then every `M ⪰ 0` with `re Tr(M Y) ≤ t` on `𝒴` satisfies `M ⪯ t X` for some `X ∈ 𝒳`. -/
theorem exists_smul_sub_posSemidef_of_dual [Fintype m] [DecidableEq m] {𝒳 𝒴 : Set (Matrix m m ℂ)} (hc : IsCompact 𝒳)
    (hcv : Convex ℝ 𝒳) (hne : 𝒳.Nonempty) (hpsd : ∀ X ∈ 𝒳, X.PosSemidef)
    (hdual : ∀ ρ : Matrix m m ℂ, ρ.PosSemidef → ∀ c : ℝ, (∀ X ∈ 𝒳, (ρ * X).trace.re ≤ c) →
      ∃ Y ∈ 𝒴, (c • Y - ρ).PosSemidef)
    {M : Matrix m m ℂ} (hM : M.PosSemidef) {t : ℝ} (ht : ∀ Y ∈ 𝒴, (M * Y).trace.re ≤ t) :
    ∃ X ∈ 𝒳, (t • X - M).PosSemidef := by
  have hC : IsCompact ((fun X => t • X - M) '' 𝒳) := hc.image (by fun_prop)
  have hcvC : Convex ℝ ((fun X => t • X - M) '' 𝒳) := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ a b ha hb hab
    refine ⟨a • X + b • Y, hcv hX hY ha hb hab, ?_⟩
    obtain rfl : b = 1 - a := by linarith
    module
  have hHC : ∀ Z ∈ (fun X => t • X - M) '' 𝒳, Z.IsHermitian := by
    rintro _ ⟨X, hX, rfl⟩
    exact (isHermitian_real_smul (hpsd X hX).isHermitian t).sub hM.isHermitian
  obtain ⟨_, ⟨X, hX, rfl⟩, hXp⟩ := exists_posSemidef_of_forall hC hcvC hHC fun ρ hρ => by
    have hcont : Continuous fun X : Matrix m m ℂ => (ρ * X).trace.re := by fun_prop
    obtain ⟨X₀, hX₀, hmax⟩ := hc.exists_isMaxOn hne hcont.continuousOn
    have hc0 : 0 ≤ (ρ * X₀).trace.re := re_trace_mul_nonneg hρ (hpsd X₀ hX₀)
    obtain ⟨Y, hY, hYp⟩ := hdual ρ hρ _ fun X hX => isMaxOn_iff.1 hmax X hX
    refine ⟨t • X₀ - M, ⟨X₀, hX₀, rfl⟩, ?_⟩
    have h1 := re_trace_mul_nonneg hM hYp
    have h2 := mul_le_mul_of_nonneg_left (ht Y hY) hc0
    rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re,
      smul_eq_mul] at h1
    rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re,
      smul_eq_mul, trace_mul_comm ρ M]
    nlinarith
  exact ⟨X, hX, hXp⟩

end Separation

/-! ## Elementary facts on positive matrices -/

section Positive

variable {m : Type*}

/-- `|X_{ij}| ≤ re Tr X` for `X ⪰ 0`. -/
theorem norm_apply_le_re_trace [Fintype m] {X : Matrix m m ℂ} (hX : X.PosSemidef) (i j : m) : ‖X i j‖ ≤ X.trace.re := by
  have hdiag : ∀ k, 0 ≤ (X k k).re ∧ (X k k).im = 0 := fun k => by
    have := hX.diag_nonneg (i := k)
    exact ⟨(Complex.nonneg_iff.1 this).1, (Complex.nonneg_iff.1 this).2.symm⟩
  have hle : ∀ k, (X k k).re ≤ X.trace.re := fun k => by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.single_le_sum (f := fun l => (X.diag l).re) (fun l _ => (hdiag l).1) (Finset.mem_univ k)
  have hdet := (hX.submatrix ![i, j]).det_nonneg
  rw [det_fin_two] at hdet
  simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hji : X j i = star (X i j) := by
    rw [← hX.isHermitian.apply i j, star_star]
  rw [hji] at hdet
  have hre := (Complex.nonneg_iff.1 hdet).1
  have hnorm : (X i j * star (X i j)).re = ‖X i j‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Complex.sub_re, hnorm, Complex.mul_re, (hdiag i).2, (hdiag j).2] at hre
  have hT0 : 0 ≤ X.trace.re := (hdiag i).1.trans (hle i)
  have hsq : ‖X i j‖ ^ 2 ≤ X.trace.re ^ 2 := by
    nlinarith [hdiag i, hdiag j, hle i, hle j, mul_le_mul (hle i) (hle j) (hdiag j).1 hT0]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).1 hsq

/-- A closed set of positive semidefinite matrices of bounded trace is compact. -/
theorem isCompact_of_isClosed_of_re_trace_le [Fintype m] {s : Set (Matrix m m ℂ)} (hs : IsClosed s) {c : ℝ}
    (h : ∀ X ∈ s, X.PosSemidef ∧ X.trace.re ≤ c) : IsCompact s := by
  have hbox : IsCompact (Set.univ.pi fun _ : m => Set.univ.pi fun _ : m => Metric.closedBall (0 : ℂ) c) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hbox.of_isClosed_subset hs fun X hX => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  exact fun i j => (norm_apply_le_re_trace (h X hX).1 i j).trans (h X hX).2

/-- A positive semidefinite matrix whose trace has nonpositive real part is zero. -/
theorem eq_zero_of_re_trace_nonpos [Fintype m] {X : Matrix m m ℂ} (hX : X.PosSemidef) (h : X.trace.re ≤ 0) : X = 0 := by
  have h0 := Complex.nonneg_iff.1 hX.trace_nonneg
  refine hX.trace_eq_zero_iff.1 (Complex.ext ?_ ?_)
  · simp only [Complex.zero_re]; linarith [h0.1]
  · simpa using h0.2.symm

/-- If `X, Y ⪰ 0` and `X + Y = 0`, then `X = 0`. -/
theorem eq_zero_of_add_eq_zero [Fintype m] {X Y : Matrix m m ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) (h : X + Y = 0) :
    X = 0 := by
  refine eq_zero_of_re_trace_nonpos hX ?_
  have h1 : X.trace.re + Y.trace.re = 0 := by rw [← Complex.add_re, ← trace_add, h, trace_zero, Complex.zero_re]
  have h2 := (Complex.nonneg_iff.1 hY.trace_nonneg).1
  linarith

/-- If `M ⪰ 0` and `re Tr(M (c • 1)) ≤ 0` with `c > 0`, then `M = 0`. -/
theorem eq_zero_of_re_trace_mul_smul_one_nonpos [Fintype m] [DecidableEq m] {M : Matrix m m ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 < c)
    (h : (M * (c • (1 : Matrix m m ℂ))).trace.re ≤ 0) : M = 0 := by
  rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, Complex.smul_re, smul_eq_mul] at h
  refine eq_zero_of_re_trace_nonpos hM ?_
  by_contra hh
  push Not at hh
  nlinarith [mul_pos hc hh]

/-- On a type with at most one element, `M ⪯ t · 1` as soon as `re Tr M ≤ t`. -/
theorem posSemidef_smul_one_sub_of_subsingleton [Fintype m] [DecidableEq m] [Subsingleton m] {M : Matrix m m ℂ} (hM : M.IsHermitian)
    {t : ℝ} (ht : M.trace.re ≤ t) : (t • (1 : Matrix m m ℂ) - M).PosSemidef := by
  have hM1 : M = (M.trace.re : ℝ) • (1 : Matrix m m ℂ) := by
    ext i j
    obtain rfl := Subsingleton.elim i j
    have htr : M.trace = M i i := by
      rw [Matrix.trace, Fintype.sum_subsingleton _ i]; rfl
    rw [Matrix.smul_apply, Matrix.one_apply_eq, htr, Complex.real_smul, mul_one]
    exact (hM.coe_re_apply_self i).symm
  rw [hM1, ← sub_smul]
  exact PosSemidef.one.smul (sub_nonneg.2 ht)

theorem posSemidef_ptraceRight [Fintype m] {κ : Type*} [Fintype κ] {M : Matrix (m × κ) (m × κ) ℂ} (hM : M.PosSemidef) :
    (ptraceRight M).PosSemidef := by
  have h : ptraceRight M = ∑ k : κ, M.submatrix (fun i => (i, k)) (fun i => (i, k)) := by
    ext i j
    simp [Matrix.sum_apply]
  rw [h]
  exact Finset.sum_induction _ (fun A : Matrix m m ℂ => A.PosSemidef) (fun _ _ ha hb => ha.add hb)
    PosSemidef.zero fun k _ => hM.submatrix _

theorem posSemidef_of_posSemidef_kronecker_one [Fintype m] {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix m m ℂ} (h : (A ⊗ₖ (1 : Matrix κ κ ℂ)).PosSemidef) : A.PosSemidef := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  have h' := h.submatrix (fun i => (i, k))
  convert h' using 1
  ext i j
  simp [kroneckerMap_apply]

theorem ptraceRight_real_smul {κ : Type*} [Fintype κ] (t : ℝ) (M : Matrix (m × κ) (m × κ) ℂ) :
    ptraceRight (t • M) = t • ptraceRight M := by
  ext i j
  simp [Finset.smul_sum]

theorem ptraceRight_kronecker_one_real {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix m m ℂ) :
    ptraceRight (A ⊗ₖ (1 : Matrix κ κ ℂ)) = (Fintype.card κ : ℝ) • A := by
  rw [ptraceRight_kronecker, trace_one, ← Complex.coe_smul]
  simp

theorem continuous_ptraceRight {κ : Type*} [Fintype κ] :
    Continuous (ptraceRight : Matrix (m × κ) (m × κ) ℂ → Matrix m m ℂ) := by
  refine continuous_matrix fun i j => ?_
  simp only [ptraceRight_apply]
  exact continuous_finsetSum _ fun k _ => continuous_id.matrix_elem _ _

theorem continuous_kronecker_one {κ : Type*} [DecidableEq κ] :
    Continuous fun A : Matrix m m ℂ => A ⊗ₖ (1 : Matrix κ κ ℂ) := by
  refine continuous_matrix fun p q => ?_
  simp only [kroneckerMap_apply]
  exact (continuous_id.matrix_elem _ _).mul continuous_const

end Positive

/-! ## Topology and convexity of the strategy sets -/

section Sets

variable {α β : Type*}

theorem traceLastOut_add [Fintype β] {r : ℕ} (S T : Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ) :
    traceLastOut (S + T) = traceLastOut S + traceLastOut T := by
  ext ⟨x, a⟩ ⟨y, a'⟩
  simp [traceLastOut_apply, Finset.sum_add_distrib]

theorem traceLastOut_sub [Fintype β] {r : ℕ} (S T : Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ) :
    traceLastOut (S - T) = traceLastOut S - traceLastOut T := by
  ext ⟨x, a⟩ ⟨y, a'⟩
  simp [traceLastOut_apply, Finset.sum_sub_distrib]

theorem traceLastOut_real_smul [Fintype β] {r : ℕ} (t : ℝ) (S : Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ) :
    traceLastOut (t • S) = t • traceLastOut S := by
  ext ⟨x, a⟩ ⟨y, a'⟩
  simp [traceLastOut_apply, Finset.smul_sum]

theorem idLastOut_add [DecidableEq β] {r : ℕ} (Ξ Ψ : Matrix (Wires β α r × α) (Wires β α r × α) ℂ) :
    idLastOut (Ξ + Ψ) = idLastOut Ξ + idLastOut Ψ := by
  ext i j
  simp [idLastOut, kroneckerMap_apply, add_mul]

theorem idLastOut_real_smul [DecidableEq β] {r : ℕ} (t : ℝ) (Ξ : Matrix (Wires β α r × α) (Wires β α r × α) ℂ) :
    idLastOut (t • Ξ) = t • idLastOut Ξ := by
  ext i j
  simp [idLastOut, kroneckerMap_apply, mul_assoc]

theorem idLastOut_one [DecidableEq α] [DecidableEq β] {r : ℕ} :
    idLastOut (1 : Matrix (Wires β α r × α) (Wires β α r × α) ℂ) = 1 := by
  rw [idLastOut, one_kronecker_one, reindex_apply, submatrix_one_equiv]

theorem traceLastOut_idLastOut [Fintype β] [DecidableEq β] {r : ℕ} (Ξ : Matrix (Wires β α r × α) (Wires β α r × α) ℂ) :
    traceLastOut (idLastOut Ξ) = (Fintype.card β : ℝ) • Ξ := by
  ext ⟨x, a⟩ ⟨y, a'⟩
  simp [traceLastOut_apply, idLastOut_apply, mul_comm]

theorem trace_traceLastOut [Fintype α] [Fintype β] {r : ℕ} (S : Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ) :
    (traceLastOut S).trace = S.trace := by
  rw [traceLastOut, trace_ptraceRight]
  simp only [Matrix.trace, Matrix.diag, reindex_apply, submatrix_apply]
  exact Fintype.sum_equiv (lastSplit β α r).symm _ _ fun _ => rfl

theorem posSemidef_traceLastOut [Fintype α] [Fintype β] {r : ℕ} {S : Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ}
    (hS : S.PosSemidef) : (traceLastOut S).PosSemidef := by
  rw [traceLastOut, reindex_apply]
  exact posSemidef_ptraceRight (hS.submatrix _)

theorem continuous_traceLastOut [Fintype β] {r : ℕ} :
    Continuous (traceLastOut : Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ → _) := by
  refine continuous_matrix fun p q => ?_
  simp only [traceLastOut, ptraceRight_apply, reindex_apply, submatrix_apply]
  exact continuous_finsetSum _ fun b _ => continuous_id.matrix_elem _ _

theorem continuous_idLastOut [DecidableEq β] {r : ℕ} :
    Continuous (idLastOut : Matrix (Wires β α r × α) (Wires β α r × α) ℂ → _) := by
  refine continuous_matrix fun p q => ?_
  simp only [idLastOut, reindex_apply, submatrix_apply, kroneckerMap_apply]
  exact (continuous_id.matrix_elem _ _).mul continuous_const

/-- The trace of an `r`-round strategy is `|α|^r`. -/
theorem IsStrategy.trace_eq [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {r : ℕ} {S : Matrix (Wires β α r) (Wires β α r) ℂ} (hS : IsStrategy r S) :
    S.trace = ((Fintype.card α ^ r : ℕ) : ℂ) := by
  induction r with
  | zero =>
    rw [isStrategy_zero.1 hS, trace_one]
    simp
  | succ r ih =>
    obtain ⟨-, S', hS', he⟩ := isStrategy_succ.1 hS
    rw [← trace_traceLastOut, he, trace_kronecker, ih hS', trace_one]
    push_cast
    ring

/-- The trace of an `r`-round co-strategy is `|β|^r`. -/
theorem IsCoStrategy.trace_eq [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {r : ℕ} {N : Matrix (Wires β α r) (Wires β α r) ℂ} (hN : IsCoStrategy r N) :
    N.trace = ((Fintype.card β ^ r : ℕ) : ℂ) := by
  induction r with
  | zero =>
    rw [isCoStrategy_zero.1 hN, trace_one]
    simp
  | succ r ih =>
    obtain ⟨Ξ, -, rfl, N', hN', he⟩ := isCoStrategy_succ.1 hN
    rw [← trace_traceLastOut, traceLastOut_idLastOut, trace_smul, ← trace_ptraceRight, he, ih hN']
    rw [← Complex.coe_smul]
    push_cast
    ring

/-- **Closure under mixtures.** The strategies form a convex set. -/
theorem convex_setOf_isStrategy [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (r : ℕ) :
    Convex ℝ {S : Matrix (Wires β α r) (Wires β α r) ℂ | IsStrategy r S} := by
  induction r with
  | zero =>
    intro S hS T hT a b _ _ hab
    simp only [Set.mem_ofPred_eq, isStrategy_zero] at hS hT ⊢
    rw [hS, hT, ← add_smul, hab, one_smul]
  | succ r ih =>
    intro S hS T hT a b ha hb hab
    obtain ⟨hS0, S', hS', hSe⟩ := isStrategy_succ.1 hS
    obtain ⟨hT0, T', hT', hTe⟩ := isStrategy_succ.1 hT
    refine isStrategy_succ.2 ⟨(hS0.smul ha).add (hT0.smul hb), a • S' + b • T', ih hS' hT' ha hb hab, ?_⟩
    rw [traceLastOut_add, traceLastOut_real_smul, traceLastOut_real_smul, hSe, hTe, add_kronecker,
      smul_kronecker, smul_kronecker]

/-- **Closure under mixtures.** The co-strategies form a convex set. -/
theorem convex_setOf_isCoStrategy [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (r : ℕ) :
    Convex ℝ {N : Matrix (Wires β α r) (Wires β α r) ℂ | IsCoStrategy r N} := by
  induction r with
  | zero =>
    intro S hS T hT a b _ _ hab
    simp only [Set.mem_ofPred_eq, isCoStrategy_zero] at hS hT ⊢
    rw [hS, hT, ← add_smul, hab, one_smul]
  | succ r ih =>
    intro N hN M hM a b ha hb hab
    obtain ⟨Ξ, hΞ, rfl, N', hN', hΞe⟩ := isCoStrategy_succ.1 hN
    obtain ⟨Ψ, hΨ, rfl, M', hM', hΨe⟩ := isCoStrategy_succ.1 hM
    refine isCoStrategy_succ.2 ⟨a • Ξ + b • Ψ, (hΞ.smul ha).add (hΨ.smul hb), ?_, a • N' + b • M',
      ih hN' hM' ha hb hab, ?_⟩
    · rw [idLastOut_add, idLastOut_real_smul, idLastOut_real_smul]
    · rw [ptraceRight_add, ptraceRight_real_smul, ptraceRight_real_smul, hΞe, hΨe]

/-- The strategies form a compact set. -/
theorem isCompact_setOf_isStrategy [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (r : ℕ) :
    IsCompact {S : Matrix (Wires β α r) (Wires β α r) ℂ | IsStrategy r S} := by
  induction r with
  | zero =>
    simp only [isStrategy_zero, Set.ofPred_eq_eq_singleton]
    exact isCompact_singleton
  | succ r ih =>
    have hset : {S : Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ | IsStrategy (r + 1) S} =
        {S | S.PosSemidef} ∩
          traceLastOut ⁻¹' ((fun S' => S' ⊗ₖ (1 : Matrix α α ℂ)) '' {S' | IsStrategy r S'}) := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, isStrategy_succ]
      constructor
      · rintro ⟨h0, S', hS', he⟩
        exact ⟨h0, S', hS', he.symm⟩
      · rintro ⟨h0, S', hS', he⟩
        exact ⟨h0, S', hS', he.symm⟩
    have hcl : IsClosed {S : Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ | IsStrategy (r + 1) S} := by
      rw [hset]
      exact posSemidef_is_closed.inter
        ((ih.image continuous_kronecker_one).isClosed.preimage continuous_traceLastOut)
    refine isCompact_of_isClosed_of_re_trace_le hcl (c := ((Fintype.card α ^ (r + 1) : ℕ) : ℝ))
      fun S hS => ⟨hS.posSemidef, ?_⟩
    rw [hS.trace_eq, Complex.natCast_re]

/-- The co-strategies form a compact set. -/
theorem isCompact_setOf_isCoStrategy [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (r : ℕ) :
    IsCompact {N : Matrix (Wires β α r) (Wires β α r) ℂ | IsCoStrategy r N} := by
  induction r with
  | zero =>
    simp only [isCoStrategy_zero, Set.ofPred_eq_eq_singleton]
    exact isCompact_singleton
  | succ r ih =>
    have hset : {N : Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ | IsCoStrategy (r + 1) N} =
        idLastOut '' ({Ξ | Ξ.PosSemidef} ∩ ptraceRight ⁻¹' {N | IsCoStrategy r N}) := by
      ext N
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, isCoStrategy_succ]
      constructor
      · rintro ⟨Ξ, hΞ, rfl, N', hN', he⟩
        exact ⟨Ξ, ⟨hΞ, he ▸ hN'⟩, rfl⟩
      · rintro ⟨Ξ, ⟨hΞ, hN'⟩, rfl⟩
        exact ⟨Ξ, hΞ, rfl, _, hN', rfl⟩
    rw [hset]
    refine IsCompact.image ?_ continuous_idLastOut
    refine isCompact_of_isClosed_of_re_trace_le (c := ((Fintype.card β ^ r : ℕ) : ℝ))
      (posSemidef_is_closed.inter (ih.isClosed.preimage continuous_ptraceRight)) fun Ξ hΞ => ⟨hΞ.1, ?_⟩
    rw [← trace_ptraceRight, IsCoStrategy.trace_eq hΞ.2, Complex.natCast_re]

/-- The uniform strategy `|β|^{-r} · 1`. -/
theorem isStrategy_smul_one [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty β] (r : ℕ) :
    IsStrategy r (((Fintype.card β : ℝ) ^ r)⁻¹ • (1 : Matrix (Wires β α r) (Wires β α r) ℂ)) := by
  have hb : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  induction r with
  | zero =>
    rw [isStrategy_zero]
    simp
  | succ r ih =>
    refine isStrategy_succ.2 ⟨PosSemidef.one.smul (by positivity), _, ih, ?_⟩
    rw [traceLastOut_real_smul, ← idLastOut_one, traceLastOut_idLastOut, smul_smul, smul_kronecker,
      one_kronecker_one]
    congr 1
    field_simp
    ring

/-- The uniform co-strategy `|α|^{-r} · 1`. -/
theorem isCoStrategy_smul_one [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α] (r : ℕ) :
    IsCoStrategy r (((Fintype.card α : ℝ) ^ r)⁻¹ • (1 : Matrix (Wires β α r) (Wires β α r) ℂ)) := by
  have ha : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  induction r with
  | zero =>
    rw [isCoStrategy_zero]
    simp
  | succ r ih =>
    refine isCoStrategy_succ.2 ⟨((Fintype.card α : ℝ) ^ (r + 1))⁻¹ • 1, PosSemidef.one.smul (by positivity),
      by rw [idLastOut_real_smul, idLastOut_one], _, ih, ?_⟩
    rw [ptraceRight_real_smul, ← one_kronecker_one (m := Wires β α r) (n := α), ptraceRight_kronecker_one_real,
      smul_smul]
    congr 1
    field_simp
    ring

end Sets

/-! ## Maximum-acceptance duality -/

section MaxDuality

variable {α β : Type*}

/-- Statement `A_r` of the induction: if `M ⪰ 0` and `re Tr(M S) ≤ t` for every strategy `S`, then
`M ⪯ t N` for some co-strategy `N`. -/
def StrategyMaxDual (β α : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (r : ℕ) : Prop :=
  ∀ M : Matrix (Wires β α r) (Wires β α r) ℂ, M.PosSemidef → ∀ t : ℝ,
    (∀ S, IsStrategy r S → (M * S).trace.re ≤ t) → ∃ N, IsCoStrategy r N ∧ (t • N - M).PosSemidef

/-- Statement `B_r` of the induction: if `M ⪰ 0` and `re Tr(M N) ≤ t` for every co-strategy `N`, then
`M ⪯ t S` for some strategy `S`. -/
def CoStrategyMaxDual (β α : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (r : ℕ) : Prop :=
  ∀ M : Matrix (Wires β α r) (Wires β α r) ℂ, M.PosSemidef → ∀ t : ℝ,
    (∀ N, IsCoStrategy r N → (M * N).trace.re ≤ t) → ∃ S, IsStrategy r S ∧ (t • S - M).PosSemidef

theorem strategyMaxDual_zero [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    StrategyMaxDual β α 0 := fun M hM t ht =>
  ⟨1, rfl, posSemidef_smul_one_sub_of_subsingleton hM.isHermitian (by simpa using ht 1 rfl)⟩

theorem coStrategyMaxDual_zero [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    CoStrategyMaxDual β α 0 := fun M hM t ht =>
  ⟨1, rfl, posSemidef_smul_one_sub_of_subsingleton hM.isHermitian (by simpa using ht 1 rfl)⟩

/-- Step `A_r ⇒ D_r`: if `M ⪰ 0` on `Wires β α r × α` and `re Tr(M (S ⊗ 1)) ≤ t` for every strategy `S`,
then `M ⪯ t Ξ` for some `Ξ ⪰ 0` whose partial trace over the last input is a co-strategy. The witness is
`Ξ = M / t + (N − Tr_I M / t) ⊗ 1 / |α|`. -/
theorem exists_halfCoStrategy_of_strategyMaxDual [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Nonempty α] [Nonempty β] {r : ℕ} (hA : StrategyMaxDual β α r)
    {M : Matrix (Wires β α r × α) (Wires β α r × α) ℂ} (hM : M.PosSemidef) {t : ℝ}
    (ht : ∀ S, IsStrategy r S → (M * (S ⊗ₖ (1 : Matrix α α ℂ))).trace.re ≤ t) :
    ∃ Ξ : Matrix (Wires β α r × α) (Wires β α r × α) ℂ,
      (Ξ.PosSemidef ∧ IsCoStrategy r (ptraceRight Ξ)) ∧ (t • Ξ - M).PosSemidef := by
  set M' := ptraceRight M with hM'def
  have hM' : M'.PosSemidef := posSemidef_ptraceRight hM
  have ht' : ∀ S, IsStrategy r S → (M' * S).trace.re ≤ t := fun S hS => by
    rw [trace_mul_comm, hM'def, ← trace_kronecker_one_mul, trace_mul_comm]
    exact ht S hS
  obtain ⟨N, hN, hNM⟩ := hA M' hM' t ht'
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hSu := isStrategy_smul_one (β := β) (α := α) r
  have ht0 : 0 ≤ t := (re_trace_mul_nonneg hM' hSu.posSemidef).trans (ht' _ hSu)
  have hK : (N - t⁻¹ • M').PosSemidef := by
    rcases ht0.eq_or_lt with h0 | hpos
    · rw [← h0, _root_.inv_zero, zero_smul, sub_zero]
      exact hN.posSemidef
    · have e : N - t⁻¹ • M' = t⁻¹ • (t • N - M') := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      rw [e]
      exact hNM.smul (inv_nonneg.2 hpos.le)
  refine ⟨t⁻¹ • M + (Fintype.card α : ℝ)⁻¹ • ((N - t⁻¹ • M') ⊗ₖ (1 : Matrix α α ℂ)), ⟨?_, ?_⟩, ?_⟩
  · exact (hM.smul (inv_nonneg.2 ht0)).add ((hK.kronecker PosSemidef.one).smul (inv_nonneg.2 hc.le))
  · rw [ptraceRight_add, ptraceRight_real_smul, ptraceRight_real_smul, ptraceRight_kronecker_one_real,
      smul_smul, inv_mul_cancel₀ hc.ne', one_smul, ← hM'def, show t⁻¹ • M' + (N - t⁻¹ • M') = N by abel]
    exact hN
  · rcases ht0.eq_or_lt with h0 | hpos
    · have hM'0 : M' = 0 := eq_zero_of_re_trace_mul_smul_one_nonpos hM'
        (c := ((Fintype.card β : ℝ) ^ r)⁻¹) (by positivity) ((ht' _ hSu).trans h0.symm.le)
      have hM0 : M = 0 := by
        refine eq_zero_of_re_trace_nonpos hM ?_
        rw [← trace_ptraceRight, ← hM'def, hM'0, trace_zero, Complex.zero_re]
      rw [← h0, hM0, zero_smul, sub_zero]
      exact PosSemidef.zero
    · have e : t • (t⁻¹ • M + (Fintype.card α : ℝ)⁻¹ • ((N - t⁻¹ • M') ⊗ₖ (1 : Matrix α α ℂ))) - M =
          (t * (Fintype.card α : ℝ)⁻¹) • ((N - t⁻¹ • M') ⊗ₖ (1 : Matrix α α ℂ)) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, smul_smul, add_sub_cancel_left]
      rw [e]
      exact (hK.kronecker PosSemidef.one).smul (by positivity)

/-- Step `D_r ⇒ C_r` (through `exists_smul_sub_posSemidef_of_dual`): if `M ⪰ 0` on `Wires β α r × α` and
`re Tr(M Ξ) ≤ t` for every `Ξ ⪰ 0` whose partial trace over the last input is a co-strategy, then
`M ⪯ t (S ⊗ 1)` for some strategy `S`. -/
theorem exists_strategy_kronecker_of_strategyMaxDual [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Nonempty α] [Nonempty β] {r : ℕ} (hA : StrategyMaxDual β α r)
    {M : Matrix (Wires β α r × α) (Wires β α r × α) ℂ} (hM : M.PosSemidef) {t : ℝ}
    (ht : ∀ Ξ : Matrix (Wires β α r × α) (Wires β α r × α) ℂ, Ξ.PosSemidef →
      IsCoStrategy r (ptraceRight Ξ) → (M * Ξ).trace.re ≤ t) :
    ∃ S, IsStrategy r S ∧ (t • (S ⊗ₖ (1 : Matrix α α ℂ)) - M).PosSemidef := by
  let 𝒳 : Set (Matrix (Wires β α r × α) (Wires β α r × α) ℂ) :=
    (fun S => S ⊗ₖ (1 : Matrix α α ℂ)) '' {S | IsStrategy r S}
  have hc : IsCompact 𝒳 := (isCompact_setOf_isStrategy r).image continuous_kronecker_one
  have hcv : Convex ℝ 𝒳 := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ a b ha hb hab
    exact ⟨a • S + b • T, convex_setOf_isStrategy r hS hT ha hb hab, by
      simp only [add_kronecker, smul_kronecker]⟩
  have hne : 𝒳.Nonempty := ⟨_, _, isStrategy_smul_one r, rfl⟩
  have hpsd : ∀ X ∈ 𝒳, X.PosSemidef := by
    rintro _ ⟨S, hS, rfl⟩
    exact (IsStrategy.posSemidef hS).kronecker PosSemidef.one
  obtain ⟨_, ⟨S, hS, rfl⟩, hX⟩ := exists_smul_sub_posSemidef_of_dual
    (𝒴 := {Ξ | Ξ.PosSemidef ∧ IsCoStrategy r (ptraceRight Ξ)}) hc hcv hne hpsd
    (fun ρ hρ c hc' => by
      obtain ⟨Ξ, hΞ, hΞp⟩ := exists_halfCoStrategy_of_strategyMaxDual hA hρ (t := c)
        fun S hS => hc' _ ⟨S, hS, rfl⟩
      exact ⟨Ξ, hΞ, hΞp⟩)
    hM (fun Ξ hΞ => ht Ξ hΞ.1 hΞ.2)
  exact ⟨S, hS, hX⟩

/-- Step `C_r ⇒ B_{r+1}`: the witness is `S = M / t + idLastOut(S' ⊗ 1 − Tr_O M / t) / |β|`. -/
theorem coStrategyMaxDual_succ [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α]
    [Nonempty β] {r : ℕ} (hA : StrategyMaxDual β α r) : CoStrategyMaxDual β α (r + 1) := by
  intro M hM t ht
  set M' := traceLastOut M with hM'def
  have hM' : M'.PosSemidef := posSemidef_traceLastOut hM
  have hcβ : (0 : ℝ) < Fintype.card β := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨S', hS', hS'p⟩ := exists_strategy_kronecker_of_strategyMaxDual hA hM' (t := t) fun Ξ hΞ hN => by
    rw [trace_mul_comm, hM'def, ← trace_idLastOut_mul, trace_mul_comm]
    exact ht _ (isCoStrategy_succ.2 ⟨Ξ, hΞ, rfl, _, hN, rfl⟩)
  have hNu := isCoStrategy_smul_one (β := β) (α := α) (r + 1)
  have ht0 : 0 ≤ t := (re_trace_mul_nonneg hM hNu.posSemidef).trans (ht _ hNu)
  have hK : (S' ⊗ₖ (1 : Matrix α α ℂ) - t⁻¹ • M').PosSemidef := by
    rcases ht0.eq_or_lt with h0 | hpos
    · rw [← h0, _root_.inv_zero, zero_smul, sub_zero]
      exact hS'.posSemidef.kronecker PosSemidef.one
    · have e : S' ⊗ₖ (1 : Matrix α α ℂ) - t⁻¹ • M' = t⁻¹ • (t • (S' ⊗ₖ (1 : Matrix α α ℂ)) - M') := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      rw [e]
      exact hS'p.smul (inv_nonneg.2 hpos.le)
  refine ⟨t⁻¹ • M + (Fintype.card β : ℝ)⁻¹ • idLastOut (S' ⊗ₖ (1 : Matrix α α ℂ) - t⁻¹ • M'),
    isStrategy_succ.2 ⟨?_, S', hS', ?_⟩, ?_⟩
  · exact (hM.smul (inv_nonneg.2 ht0)).add ((posSemidef_idLastOut hK).smul (inv_nonneg.2 hcβ.le))
  · rw [traceLastOut_add, traceLastOut_real_smul, traceLastOut_real_smul, traceLastOut_idLastOut, smul_smul,
      inv_mul_cancel₀ hcβ.ne', one_smul, ← hM'def]
    abel
  · rcases ht0.eq_or_lt with h0 | hpos
    · have hM0 : M = 0 := eq_zero_of_re_trace_mul_smul_one_nonpos hM
        (c := ((Fintype.card α : ℝ) ^ (r + 1))⁻¹) (by positivity) ((ht _ hNu).trans h0.symm.le)
      rw [← h0, hM0, zero_smul, sub_zero]
      exact PosSemidef.zero
    · have e : t • (t⁻¹ • M + (Fintype.card β : ℝ)⁻¹ • idLastOut (S' ⊗ₖ (1 : Matrix α α ℂ) - t⁻¹ • M')) - M =
          (t * (Fintype.card β : ℝ)⁻¹) • idLastOut (S' ⊗ₖ (1 : Matrix α α ℂ) - t⁻¹ • M') := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, smul_smul, add_sub_cancel_left]
      rw [e]
      exact (posSemidef_idLastOut hK).smul (by positivity)

/-- Step `B_{r+1} ⇒ A_{r+1}` (through `exists_smul_sub_posSemidef_of_dual`). -/
theorem strategyMaxDual_of_coStrategyMaxDual [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Nonempty α] {r : ℕ} (hB : CoStrategyMaxDual β α r) : StrategyMaxDual β α r := by
  intro M hM t ht
  obtain ⟨N, hN, hNp⟩ := exists_smul_sub_posSemidef_of_dual (𝒳 := {N | IsCoStrategy r N})
    (𝒴 := {S | IsStrategy r S}) (isCompact_setOf_isCoStrategy r) (convex_setOf_isCoStrategy r)
    ⟨_, isCoStrategy_smul_one r⟩ (fun N hN => IsCoStrategy.posSemidef hN)
    (fun ρ hρ c hc => by
      obtain ⟨S, hS, hSp⟩ := hB ρ hρ c hc
      exact ⟨S, hS, hSp⟩)
    hM ht
  exact ⟨N, hN, hNp⟩

theorem strategyMaxDual [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α]
    [Nonempty β] : ∀ r, StrategyMaxDual β α r
  | 0 => strategyMaxDual_zero
  | r + 1 => strategyMaxDual_of_coStrategyMaxDual (coStrategyMaxDual_succ (strategyMaxDual r))

theorem coStrategyMaxDual [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α]
    [Nonempty β] : ∀ r, CoStrategyMaxDual β α r
  | 0 => coStrategyMaxDual_zero
  | r + 1 => coStrategyMaxDual_succ (strategyMaxDual r)

/-- **Maximum-acceptance duality** (Gutoski–Watrous). If `M ⪰ 0` and `re Tr(M S) ≤ t` for every
deterministic strategy `S`, then `M ⪯ t N` for some deterministic co-strategy `N`. -/
theorem exists_coStrategy_smul_sub_posSemidef [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Nonempty α] [Nonempty β] {r : ℕ} {M : Matrix (Wires β α r) (Wires β α r) ℂ} (hM : M.PosSemidef) {t : ℝ}
    (ht : ∀ S, IsStrategy r S → (M * S).trace.re ≤ t) : ∃ N, IsCoStrategy r N ∧ (t • N - M).PosSemidef :=
  strategyMaxDual r M hM t ht

/-- **Maximum-acceptance duality, mirror form.** If `M ⪰ 0` and `re Tr(M N) ≤ t` for every
deterministic co-strategy `N`, then `M ⪯ t S` for some deterministic strategy `S`. -/
theorem exists_strategy_smul_sub_posSemidef [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Nonempty α] [Nonempty β] {r : ℕ} {M : Matrix (Wires β α r) (Wires β α r) ℂ} (hM : M.PosSemidef) {t : ℝ}
    (ht : ∀ N, IsCoStrategy r N → (M * N).trace.re ≤ t) : ∃ S, IsStrategy r S ∧ (t • S - M).PosSemidef :=
  coStrategyMaxDual r M hM t ht

end MaxDuality

/-! ## Strategy-norm duality and Eisert Lemma 3.1 -/

section NormDuality

variable {α β : Type*}

/-- **Strategy-norm duality** (Gutoski 2012, Section 4, dual program (2)). Let `Δ` be Hermitian and
suppose `re Tr(Y Δ) ≤ t` whenever `−N ⪯ Y ⪯ N` for a deterministic co-strategy `N`. Then
`−t S ⪯ Δ ⪯ t S` for some deterministic strategy `S`. -/
theorem exists_strategy_smul_sub_add_posSemidef [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Nonempty α] [Nonempty β] {r : ℕ} {Δ : Matrix (Wires β α r) (Wires β α r) ℂ} (hΔ : Δ.IsHermitian) {t : ℝ}
    (h : ∀ N Y : Matrix (Wires β α r) (Wires β α r) ℂ, IsCoStrategy r N → (N - Y).PosSemidef →
      (N + Y).PosSemidef → (Y * Δ).trace.re ≤ t) :
    ∃ S, IsStrategy r S ∧ (t • S - Δ).PosSemidef ∧ (t • S + Δ).PosSemidef := by
  let F : Matrix (Wires β α r) (Wires β α r) ℂ →
      Matrix (Wires β α r) (Wires β α r) ℂ × Matrix (Wires β α r) (Wires β α r) ℂ :=
    fun S => (t • S - Δ, t • S + Δ)
  have hC : IsCompact (F '' {S | IsStrategy r S}) := (isCompact_setOf_isStrategy r).image (by fun_prop)
  have hcv : Convex ℝ (F '' {S | IsStrategy r S}) := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ a b ha hb hab
    refine ⟨a • S + b • T, convex_setOf_isStrategy r hS hT ha hb hab, ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [F, Prod.smul_mk, Prod.mk_add_mk]
    congr 1 <;> module
  have hH : ∀ p ∈ F '' {S | IsStrategy r S}, p.1.IsHermitian ∧ p.2.IsHermitian := by
    rintro _ ⟨S, hS, rfl⟩
    have hSH := isHermitian_real_smul (IsStrategy.posSemidef hS).isHermitian t
    exact ⟨hSH.sub hΔ, hSH.add hΔ⟩
  obtain ⟨_, ⟨S, hS, rfl⟩, h1, h2⟩ := exists_posSemidef_pair_of_forall hC hcv hH fun ρ σ hρ hσ => by
    have hcont : Continuous fun S : Matrix (Wires β α r) (Wires β α r) ℂ => ((ρ + σ) * S).trace.re := by
      fun_prop
    obtain ⟨S₀, hS₀, hmax⟩ :=
      (isCompact_setOf_isStrategy r).exists_isMaxOn ⟨_, isStrategy_smul_one r⟩ hcont.continuousOn
    set c := ((ρ + σ) * S₀).trace.re with hcdef
    have hc0 : 0 ≤ c := re_trace_mul_nonneg (hρ.add hσ) (IsStrategy.posSemidef hS₀)
    refine ⟨F S₀, ⟨S₀, hS₀, rfl⟩, ?_⟩
    have hval : (ρ * (F S₀).1).trace.re + (σ * (F S₀).2).trace.re =
        t * c - ((ρ * Δ).trace.re - (σ * Δ).trace.re) := by
      simp only [F, hcdef, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, trace_sub,
        trace_add, trace_smul, Complex.sub_re, Complex.add_re, Complex.smul_re, smul_eq_mul]
      ring
    rw [hval]
    rcases hc0.eq_or_lt with h0 | hpos
    · have hM0 : ρ + σ = 0 := eq_zero_of_re_trace_mul_smul_one_nonpos (hρ.add hσ)
        (c := ((Fintype.card β : ℝ) ^ r)⁻¹) (by positivity)
        ((isMaxOn_iff.1 hmax _ (isStrategy_smul_one r)).trans h0.symm.le)
      have hρ0 := eq_zero_of_add_eq_zero hρ hσ hM0
      have hσ0 : σ = 0 := by
        rw [hρ0, zero_add] at hM0
        exact hM0
      rw [← h0, hρ0, hσ0]
      simp
    · obtain ⟨N, hN, hNp⟩ := strategyMaxDual r (ρ + σ) (hρ.add hσ) c fun S hS => isMaxOn_iff.1 hmax S hS
      have hY := h N (c⁻¹ • (ρ - σ)) hN ?_ ?_
      · rw [Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul, Matrix.sub_mul, trace_sub,
          Complex.sub_re] at hY
        have hY' := mul_le_mul_of_nonneg_left hY hpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hY'
        linarith
      · have e : N - c⁻¹ • (ρ - σ) = c⁻¹ • ((c • N - (ρ + σ)) + (2 : ℝ) • σ) := by
          simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
          module
        rw [e]
        exact (hNp.add (hσ.smul zero_le_two)).smul (inv_nonneg.2 hpos.le)
      · have e : N + c⁻¹ • (ρ - σ) = c⁻¹ • ((c • N - (ρ + σ)) + (2 : ℝ) • ρ) := by
          simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
          module
        rw [e]
        exact (hNp.add (hρ.smul zero_le_two)).smul (inv_nonneg.2 hpos.le)
  exact ⟨S, hS, h1, h2⟩

/-- The converse of `exists_strategy_smul_sub_add_posSemidef`: if `−t S ⪯ Δ ⪯ t S` for a strategy `S`,
then `re Tr(Y Δ) ≤ t` whenever `−N ⪯ Y ⪯ N` for a co-strategy `N`. -/
theorem re_trace_mul_le_of_smul_sub_add_posSemidef [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {r : ℕ} {Δ S N Y : Matrix (Wires β α r) (Wires β α r) ℂ} {t : ℝ} (hS : IsStrategy r S)
    (h₁ : (t • S - Δ).PosSemidef) (h₂ : (t • S + Δ).PosSemidef) (hN : IsCoStrategy r N)
    (hY₁ : (N - Y).PosSemidef) (hY₂ : (N + Y).PosSemidef) : (Y * Δ).trace.re ≤ t := by
  have e₁ := re_trace_mul_nonneg hY₂ h₁
  have e₂ := re_trace_mul_nonneg hY₁ h₂
  have hNS := trace_mul_eq_one hN hS
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, trace_add,
    trace_sub, trace_smul, Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul, hNS,
    Complex.one_re] at e₁ e₂
  linarith

/-- **Tester form of the norm duality.** Let `Δ` be Hermitian with `Tr(N Δ) = 0` for every co-strategy
`N` (for example a difference of two strategies). If `re Tr(T Δ) ≤ ε` for every tester `T`, then
`−2ε S ⪯ Δ ⪯ 2ε S` for some deterministic strategy `S`. -/
theorem exists_strategy_of_tester_le [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Nonempty α] [Nonempty β] {r : ℕ} {Δ : Matrix (Wires β α r) (Wires β α r) ℂ} (hΔ : Δ.IsHermitian)
    (hΔ0 : ∀ N, IsCoStrategy r N → (N * Δ).trace = 0) {ε : ℝ}
    (hε : ∀ T, IsTester r T → (T * Δ).trace.re ≤ ε) :
    ∃ S, IsStrategy r S ∧ ((2 * ε) • S - Δ).PosSemidef ∧ ((2 * ε) • S + Δ).PosSemidef := by
  refine exists_strategy_smul_sub_add_posSemidef hΔ fun N Y hN hY₁ hY₂ => ?_
  have hT : IsTester r ((2⁻¹ : ℝ) • (N + Y)) := by
    refine ⟨N, hN, hY₂.smul (by norm_num), ?_⟩
    have e : N - (2⁻¹ : ℝ) • (N + Y) = (2⁻¹ : ℝ) • (N - Y) := by module
    rw [e]
    exact hY₁.smul (by norm_num)
  have h := hε _ hT
  rw [Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul, Matrix.add_mul, trace_add, Complex.add_re,
    hΔ0 N hN, Complex.zero_re, zero_add] at h
  linarith

/-- **Eisert notes, Lemma 3.1 (positive envelopes for a strategy difference).** Let `S₁, S₂` be
deterministic `r`-round strategies whose acceptance probabilities differ by at most `ε` on every tester:
`re Tr(T (S₁ − S₂)) ≤ ε` (the half-trace-norm convention; the bound for `S₂ − S₁` is not needed). Then
`S₁ − S₂ = X₊ − X₋` with `X₊, X₋ ⪰ 0` (`Xp`, `Xm` below) and `Tr(N X₊) = Tr(N X₋) = ε` for every deterministic co-strategy
`N`. In the full-trace-norm convention of the notes, `ε = δ/2`. -/
theorem exists_posEnvelope [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α]
    [Nonempty β] {r : ℕ} {S₁ S₂ : Matrix (Wires β α r) (Wires β α r) ℂ} (h₁ : IsStrategy r S₁)
    (h₂ : IsStrategy r S₂) {ε : ℝ} (hε : ∀ T, IsTester r T → (T * (S₁ - S₂)).trace.re ≤ ε) :
    ∃ Xp Xm : Matrix (Wires β α r) (Wires β α r) ℂ, Xp.PosSemidef ∧ Xm.PosSemidef ∧ S₁ - S₂ = Xp - Xm ∧
      ∀ N, IsCoStrategy r N → (N * Xp).trace = (ε : ℂ) ∧ (N * Xm).trace = (ε : ℂ) := by
  have hΔ0 : ∀ N, IsCoStrategy r N → (N * (S₁ - S₂)).trace = 0 := fun N hN => by
    rw [Matrix.mul_sub, trace_sub, trace_mul_eq_one hN h₁, trace_mul_eq_one hN h₂, sub_self]
  obtain ⟨S, hS, hm, hp⟩ :=
    exists_strategy_of_tester_le (h₁.posSemidef.isHermitian.sub h₂.posSemidef.isHermitian) hΔ0 hε
  refine ⟨(2⁻¹ : ℝ) • ((2 * ε) • S + (S₁ - S₂)), (2⁻¹ : ℝ) • ((2 * ε) • S - (S₁ - S₂)),
    hp.smul (by norm_num), hm.smul (by norm_num), by module, fun N hN => ⟨?_, ?_⟩⟩
  · rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, trace_smul, trace_add, trace_smul,
      trace_mul_eq_one hN hS, hΔ0 N hN, add_zero, smul_smul, Complex.real_smul, mul_one]
    congr 1
    ring
  · rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, trace_smul, trace_sub, trace_smul,
      trace_mul_eq_one hN hS, hΔ0 N hN, sub_zero, smul_smul, Complex.real_smul, mul_one]
    congr 1
    ring

end NormDuality

end Rqc

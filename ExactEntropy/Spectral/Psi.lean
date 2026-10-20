import ExactEntropy.Walk.GramSchmidt
import RqcLean.Matrix.SpecSum
import ExactEntropy.CChannel.CharFormula22
import RqcLean.Probability.Integrable

/-!
# The spherical function as a pivot transform (blueprint §1, dictionary layer)

Blueprint `def:psi`: for `X ≻ 0` and a label `α : Fin d → ℝ`,

  `ψ_α(X) := E_V ∏ᵢ πᵢ(V X V†)^{αᵢ − δᵢ}`   (`V` Haar on `U(d)`, `πᵢ` Cholesky pivots, `δ = staircase d`),

i.e. `psi α X = Walk.pivotTransform (α − δ) X`.  The alternant ratio
`Spherical.psi α y = (Δ(δ)/Δ(α)) a_α(y)/a_δ(y)` (the *alternant form*) is related to it only through
Harish-Chandra's formula, taken as the hypothesis `HarishChandra d` (blueprint `thm:harish-chandra`).

Main results:
* `psi_staircase`, `psi_conj` (unitary invariance), `psi_pos`, `continuousOn_psi` (continuity on
  `X ≻ 0`), `continuousOn_psi_diag`, `psi_emLabel_one` (`ψ_{δ+e₁}(X) = tr X / d`)  — `lem:psi-basic`;
* `HarishChandra`, `HarishChandra.toPivotFacts` — `thm:harish-chandra`, bridge to `CChannel.PivotFacts`;
* `master` — `prop:master`: `tr Xⁿ = Σₘ cₘ(n) ψ_{δ+neₘ}(X)` for **every** `X ≻ 0` and real `n`;
* `trace_sq_eq_psi`, `specSum_sq_eq_psi`, `specSum_sq_sq_eq_psi` — `prop:deg2-labels`.

Proof pattern for the identities: at simple spectrum, an alternant identity (node shift,
`charformula22`) divided by `a_δ(y) ≠ 0`, then Harish-Chandra label by label; extension to all
positive `y` by continuity (`psi` is continuous, simple spectra are dense: `dense_injective`), and to
all `X ≻ 0` by the spectral theorem and unitary invariance (`exists_diag`).
-/

open Rqc
open MeasureTheory Matrix Filter Topology
open scoped ComplexOrder
open Spherical (staircase shift vand alternant powerSum)

noncomputable section

namespace Spectral

variable {d : ℕ}

/-- **The spherical function, defined as the pivot transform** (blueprint `def:psi`):
`ψ_α(X) = E_V ∏ᵢ πᵢ(V X V†)^{αᵢ − δᵢ}`. -/
def psi (α : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Walk.pivotTransform (fun i => α i - staircase d i) X

theorem psi_def (α : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    psi α X = ∫ V, ∏ i, Walk.pivots (HaarTwirl.cj V X) i ^ (α i - staircase d i)
      ∂HaarTwirl.haarU := rfl

/-! ## Basic properties -/

/-- `ψ_δ = 1` -/
theorem psi_staircase (X : Matrix (Fin d) (Fin d) ℂ) : psi (staircase d) X = 1 := by
  simp [psi_def]

theorem psi_cj_cj (V W : HaarTwirl.UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    HaarTwirl.cj V (HaarTwirl.cj W X) = HaarTwirl.cj (V * W) X := by
  simp only [HaarTwirl.cj, UnitaryGroup.mul_apply, star_mul, Matrix.mul_assoc]

/-- **Unitary invariance** `ψ_α(W X W†) = ψ_α(X)` (right invariance of Haar measure). -/
theorem psi_conj (α : Fin d → ℝ) (W : HaarTwirl.UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    psi α (HaarTwirl.cj W X) = psi α X := by
  rw [psi_def, psi_def]
  simp_rw [psi_cj_cj]
  exact integral_mul_right_eq_self
    (fun V : HaarTwirl.UG d => ∏ i, Walk.pivots (HaarTwirl.cj V X) i ^ (α i - staircase d i)) W

theorem psi_cj_posDef {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (V : HaarTwirl.UG d) :
    (HaarTwirl.cj V X).PosDef := by
  have h := hX.conjTranspose_mul_mul_same (B := star (V : Matrix (Fin d) (Fin d) ℂ))
    (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (Walk.gs_isUnit_det_star_unitary V)))
  simpa [HaarTwirl.cj, Matrix.star_eq_conjTranspose] using h

/-! ## Continuity in `X` -/

/-- the leading minors of `V X V†`, as a function of `(X, V)` -/
def psiDelta (k : ℕ) (hk : k ≤ d) (p : Matrix (Fin d) (Fin d) ℂ × HaarTwirl.UG d) : ℝ :=
  Walk.gsDelta k hk (HaarTwirl.cj p.2 p.1)

/-- the integrand of `ψ` through leading minors (defined for every matrix) -/
def psiInt (s : Fin d → ℝ) (p : Matrix (Fin d) (Fin d) ℂ × HaarTwirl.UG d) : ℝ :=
  ∏ i : Fin d, (psiDelta (i + 1) i.isLt p / psiDelta i i.isLt.le p) ^ s i

theorem psi_continuous_delta (k : ℕ) (hk : k ≤ d) : Continuous (psiDelta (d := d) k hk) :=
  Walk.gs_continuous_delta (F := fun p : Matrix (Fin d) (Fin d) ℂ × HaarTwirl.UG d =>
    HaarTwirl.cj p.2 p.1)
    (((HaarTwirl.continuous_coe.comp continuous_snd).matrix_mul continuous_fst).matrix_mul
      (HaarTwirl.continuous_coe.comp continuous_snd).star) k hk

/-- "all leading minors positive" -/
def psiGood (p : Matrix (Fin d) (Fin d) ℂ × HaarTwirl.UG d) : Prop :=
  ∀ i : Fin d, 0 < psiDelta (i + 1) i.isLt p ∧ 0 < psiDelta i i.isLt.le p

theorem psiGood_of_posDef {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (V : HaarTwirl.UG d) :
    psiGood (X, V) := fun _ =>
  ⟨(Walk.gs_det_topLeft_pos (psi_cj_posDef hX V) _ _).2,
    (Walk.gs_det_topLeft_pos (psi_cj_posDef hX V) _ _).2⟩

theorem psiInt_continuousAt (s : Fin d → ℝ) {p : Matrix (Fin d) (Fin d) ℂ × HaarTwirl.UG d}
    (hp : psiGood p) : ContinuousAt (psiInt s) p := by
  unfold psiInt
  refine tendsto_finsetProd _ fun i _ => ?_
  exact ContinuousAt.rpow_const
    (((psi_continuous_delta _ _).continuousAt).div (psi_continuous_delta _ _).continuousAt
      (hp i).2.ne') (Or.inl (div_pos (hp i).1 (hp i).2).ne')

theorem psiGood_eventually {p : Matrix (Fin d) (Fin d) ℂ × HaarTwirl.UG d} (hp : psiGood p) :
    ∀ᶠ q in 𝓝 p, psiGood q := by
  unfold psiGood
  rw [eventually_all]
  intro i
  exact Filter.inter_mem
    ((psi_continuous_delta _ _).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hp i).1))
    ((psi_continuous_delta _ _).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hp i).2))

theorem psi_eq_integral_psiInt (α : Fin d → ℝ) {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) :
    psi α X = ∫ V, psiInt (fun i => α i - staircase d i) (X, V) ∂HaarTwirl.haarU := by
  rw [psi_def]
  congr 1
  funext V
  unfold psiInt psiDelta
  exact Finset.prod_congr rfl fun i _ => by rw [Walk.pivots_eq (psi_cj_posDef hX V)]

theorem psiInt_continuous_V (s : Fin d → ℝ) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ V, psiGood (X, V)) : Continuous fun V => psiInt s (X, V) :=
  continuous_iff_continuousAt.2 fun V =>
    (psiInt_continuousAt s (hX V)).comp (f := fun V => (X, V))
      (continuous_const.prodMk continuous_id).continuousAt

/-- the pivot-transform integral is continuous at every `X₀ ≻ 0` (dominated convergence, with a
uniform bound from the tube lemma on the compact group) -/
theorem continuousAt_integral_psiInt (s : Fin d → ℝ) {X₀ : Matrix (Fin d) (Fin d) ℂ}
    (hX₀ : X₀.PosDef) :
    ContinuousAt (fun X => ∫ V, psiInt s (X, V) ∂HaarTwirl.haarU) X₀ := by
  have hc0 : Continuous fun V => psiInt s (X₀, V) :=
    psiInt_continuous_V s (psiGood_of_posDef hX₀)
  obtain ⟨V₀, -, hV₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_abs.comp hc0).continuousOn
  set M := |psiInt s (X₀, V₀)|
  have hM : ∀ V, |psiInt s (X₀, V)| ≤ M := fun V => hV₀ (Set.mem_univ V)
  have htube : ∀ᶠ X in 𝓝 X₀, ∀ V ∈ (Set.univ : Set (HaarTwirl.UG d)),
      psiGood (X, V) ∧ |psiInt s (X, V)| < M + 1 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun V _ => ?_
    have hg := psiGood_of_posDef hX₀ V
    refine (psiGood_eventually hg).and ?_
    exact (continuous_abs.continuousAt.comp (psiInt_continuousAt s hg)).preimage_mem_nhds
      (Iio_mem_nhds (show |psiInt s (X₀, V)| < M + 1 by linarith [hM V]))
  refine continuousAt_of_dominated (bound := fun _ => M + 1) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [htube] with X hX
    exact (psiInt_continuous_V s fun V => (hX V (Set.mem_univ V)).1).aestronglyMeasurable
  · filter_upwards [htube] with X hX
    exact Eventually.of_forall fun V => by
      rw [Real.norm_eq_abs]; exact (hX V (Set.mem_univ V)).2.le
  · exact Eventually.of_forall fun V =>
      (psiInt_continuousAt s (psiGood_of_posDef hX₀ V)).comp (f := fun X => (X, V))
        (continuous_id.prodMk continuous_const).continuousAt

/-- **Continuity of `ψ_α` on the positive definite cone** (blueprint `lem:psi-basic`(c)). -/
theorem continuousOn_psi (α : Fin d → ℝ) :
    ContinuousOn (psi α) {X : Matrix (Fin d) (Fin d) ℂ | X.PosDef} := by
  intro X₀ hX₀
  exact (continuousAt_integral_psiInt _ hX₀).continuousWithinAt.congr
    (fun X hX => psi_eq_integral_psiInt α hX) (psi_eq_integral_psiInt α hX₀)

theorem diagonal_posDef {y : Fin d → ℝ} (hy : ∀ i, 0 < y i) :
    (diagonal fun i => (y i : ℂ)).PosDef :=
  posDef_diagonal_iff.2 fun i => Complex.zero_lt_real.2 (hy i)

/-- **Continuity along diagonal matrices.** -/
theorem continuousOn_psi_diag (α : Fin d → ℝ) :
    ContinuousOn (fun y : Fin d → ℝ => psi α (diagonal fun i => (y i : ℂ))) {y | ∀ i, 0 < y i} :=
  (continuousOn_psi α).comp
    (Continuous.matrix_diagonal (continuous_pi fun i =>
      Complex.continuous_ofReal.comp (continuous_apply i))).continuousOn
    fun _ hy => diagonal_posDef hy

/-- `ψ_α(X) > 0` for `X ≻ 0`. -/
theorem psi_pos (α : Fin d → ℝ) {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) : 0 < psi α X := by
  rw [psi_eq_integral_psiInt α hX]
  have hc := psiInt_continuous_V (fun i => α i - staircase d i) (psiGood_of_posDef hX)
  have hpos : ∀ V, 0 < psiInt (fun i => α i - staircase d i) (X, V) := fun V =>
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
      (div_pos (psiGood_of_posDef hX V i).1 (psiGood_of_posDef hX V i).2) _
  rw [integral_pos_iff_support_of_nonneg (fun V => (hpos V).le)
    (Rqc.integrable_of_continuous _ hc)]
  have : Function.support (fun V => psiInt (fun i => α i - staircase d i) (X, V)) = Set.univ :=
    Set.eq_univ_of_forall fun V => (hpos V).ne'
  rw [this, measure_univ]
  exact one_pos

/-- `ψ_{δ+e₁}(X) = tr X / d` (blueprint `lem:psi-basic`(e)); here `πₘ` for `m = 1` is the corner entry
`(V X V†)₁₁`, and `E_V V X V† = (tr X / d) I` (`HaarTwirl.twirl_eq`). -/
theorem psi_emLabel_one (hd : 0 < d) (X : Matrix (Fin d) (Fin d) ℂ) :
    psi (CChannel.emLabel d 1 1) X = X.trace.re / d := by
  rw [psi_def]
  have hprod : ∀ V : HaarTwirl.UG d,
      ∏ i, Walk.pivots (HaarTwirl.cj V X) i ^ (CChannel.emLabel d 1 1 i - staircase d i)
        = (HaarTwirl.cj V X ⟨0, hd⟩ ⟨0, hd⟩).re := by
    intro V
    rw [Finset.prod_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [CChannel.emLabel_apply, Walk.pivots, CChannel.schurPivot, dotProduct]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext (by simp [h]))
      simp [CChannel.emLabel_apply, this]
    · simp
  simp_rw [hprod]
  have hint := HaarTwirl.integrable_entry (fun U : HaarTwirl.UG d => HaarTwirl.cj U X)
    (HaarTwirl.continuous_conj X) ⟨0, hd⟩ ⟨0, hd⟩
  have h1 : ∫ V : HaarTwirl.UG d, (HaarTwirl.cj V X ⟨0, hd⟩ ⟨0, hd⟩).re ∂HaarTwirl.haarU
      = (∫ V : HaarTwirl.UG d, HaarTwirl.cj V X ⟨0, hd⟩ ⟨0, hd⟩ ∂HaarTwirl.haarU).re :=
    integral_re hint
  have h2 : ∫ V : HaarTwirl.UG d, HaarTwirl.cj V X ⟨0, hd⟩ ⟨0, hd⟩ ∂HaarTwirl.haarU
      = X.trace / d := by
    have := congrFun (congrFun (HaarTwirl.twirl_eq X hd) ⟨0, hd⟩) ⟨0, hd⟩
    simpa [HaarTwirl.twirl] using this
  rw [h1, h2]
  simp [Complex.div_natCast_re]

/-! ## Harish-Chandra's formula (classical input) -/

/-- **Harish-Chandra's formula** (blueprint `thm:harish-chandra`), taken as a hypothesis: for a
simple positive spectrum `y` and a label `α` with distinct entries, the alternant form equals the
pivot transform, `(Δ(δ)/Δ(α)) a_α(y)/a_δ(y) = E_V ∏ᵢ πᵢ(V diag(y) V†)^{αᵢ−δᵢ}`.

Classical: the closed form is Gelfand–Naimark's (spherical functions of `GL(d,ℂ)/U(d)`); the
integral over `K = U(d)` of a character of the Iwasawa `A`-component is Harish-Chandra's integral
formula, and the Iwasawa decomposition of `diag(y)^{1/2} V†` is its QR decomposition, whose diagonal
gives the pivots.  Proof in the pivot note (`claude/exact_entropy_pivot.tex`, Theorem `pivot`):
highest-weight vector + Schur's lemma at dominant integer labels, then Carlson's theorem one
coordinate at a time.  Not formalised. -/
structure HarishChandra (d : ℕ) : Prop where
  formula : ∀ (y : Fin d → ℝ), (∀ i, 0 < y i) → Function.Injective y →
    ∀ α : Fin d → ℝ, Function.Injective α →
      Spherical.psi α y = psi α (diagonal fun i => (y i : ℂ))

/-- `HarishChandra d` implies the older, narrower hypothesis `CChannel.PivotFacts d`: at the label
`δ + n e_m` the pivot integrand is `π_{m−1}^n` (all other exponents vanish). -/
theorem HarishChandra.toPivotFacts (H : HarishChandra d) : CChannel.PivotFacts d where
  psi_emLabel y hy hinj m hm hmd n _ _ hlab := by
    have hpos : ∀ i, 0 < y i := fun i => by
      have := (abs_le.1 (hy i)).1
      linarith
    rw [H.formula y hpos hinj _ hlab, psi_def]
    congr 1
    funext U
    rw [Finset.prod_eq_single (⟨m - 1, by omega⟩ : Fin d)]
    · have : (((⟨m - 1, by omega⟩ : Fin d) : ℕ) + 1 = m) := by simp; omega
      simp only [CChannel.emLabel_apply, this, ite_true, add_sub_cancel_left]
      rfl
    · intro i _ hi
      have : ¬((i : ℕ) + 1 = m) := fun h => hi (Fin.ext (by simp; omega))
      simp [CChannel.emLabel_apply, this]
    · simp

/-! ## Simple spectra are dense -/

theorem dense_injective : Dense {y : Fin d → ℝ | Function.Injective y} := by
  rw [Metric.dense_iff]
  intro y₀ r hr
  let B : Finset ℝ := Finset.univ.image
    fun p : Fin d × Fin d => (y₀ p.2 - y₀ p.1) / ((p.1 : ℝ) - p.2)
  obtain ⟨t, ht, htB⟩ :=
    (Set.Ioo_infinite (show (0 : ℝ) < r / ((d : ℝ) + 1) by positivity)).exists_notMem_finset B
  refine ⟨fun i => y₀ i + t * i, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by have := ht.1; positivity)]
    have hi : (i : ℝ) ≤ d := by exact_mod_cast i.isLt.le
    have h1 : t * ((d : ℝ) + 1) < r := by
      have := ht.2; rwa [lt_div_iff₀ (by positivity)] at this
    nlinarith [ht.1]
  · intro i j hij
    by_contra hne
    apply htB
    rw [Finset.mem_image]
    refine ⟨(i, j), Finset.mem_univ _, ?_⟩
    have hij' : ((i : ℝ) - j) ≠ 0 := by
      intro h
      apply hne
      exact Fin.ext (by exact_mod_cast (sub_eq_zero.1 h))
    simp only at hij ⊢
    rw [div_eq_iff hij']
    linarith

theorem isOpen_pos : IsOpen {y : Fin d → ℝ | ∀ i, 0 < y i} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- two functions continuous on the positive orthant that agree at simple spectra agree on it -/
theorem eq_of_simple {f g : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f {y | ∀ i, 0 < y i})
    (hg : ContinuousOn g {y | ∀ i, 0 < y i})
    (h : ∀ y : Fin d → ℝ, (∀ i, 0 < y i) → Function.Injective y → f y = g y)
    {y : Fin d → ℝ} (hy : ∀ i, 0 < y i) : f y = g y :=
  Set.EqOn.of_subset_closure
    (s := {y : Fin d → ℝ | ∀ i, 0 < y i} ∩ {y : Fin d → ℝ | Function.Injective y})
    (fun y (hy : y ∈ {y : Fin d → ℝ | ∀ i, 0 < y i} ∩ {y | Function.Injective y}) =>
      h y hy.1 hy.2) hf hg Set.inter_subset_left
    (dense_injective.open_subset_closure_inter isOpen_pos) hy

/-! ## Reduction to diagonal matrices -/

/-- every `X ≻ 0` is unitarily diagonalised: spectral sums are sums over the eigenvalues, and `ψ`
only sees the spectrum -/
theorem exists_diag {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) :
    ∃ y : Fin d → ℝ, (∀ i, 0 < y i) ∧ (∀ f : ℝ → ℝ, specSum f X = ∑ i, f (y i)) ∧
      ∀ α : Fin d → ℝ, psi α X = psi α (diagonal fun i => (y i : ℂ)) := by
  refine ⟨hX.1.eigenvalues, hX.eigenvalues_pos, fun f => specSum_of_isHermitian hX.1,
    fun α => ?_⟩
  have h := hX.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  conv_lhs => rw [h]
  exact psi_conj α hX.1.eigenvectorUnitary _

/-! ## Alternants at simple spectrum -/

/-- `a_δ(y) = ±Δ(y) ≠ 0` for a simple spectrum -/
theorem alternant_staircase_ne_zero {y : Fin d → ℝ} (hinj : Function.Injective y) :
    alternant y (staircase d) ≠ 0 := by
  have hM : (Matrix.of fun i j => y i ^ staircase d j)
      = (vandermonde y).submatrix id Fin.revPerm := by
    ext i j
    simp only [of_apply, submatrix_apply, id, vandermonde_apply, Fin.revPerm_apply, Fin.val_rev,
      staircase]
    rw [← Real.rpow_natCast]
    congr 1
    have hj := j.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    push_cast
    ring
  unfold Spherical.alternant
  rw [hM, det_permute']
  refine mul_ne_zero ?_ (det_vandermonde_ne_zero_iff.2 hinj)
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d))) with h | h <;>
    simp [h]

/-- at simple spectrum, Harish-Chandra turns alternant ratios into `ψ`:
`a_α(y)/a_δ(y) = (Δ(α)/Δ(δ)) ψ_α(diag y)` -/
theorem alt_ratio_eq_psi (H : HarishChandra d) {y : Fin d → ℝ} (hy : ∀ i, 0 < y i)
    (hinj : Function.Injective y) {α : Fin d → ℝ} (hv : vand α ≠ 0) :
    alternant y α / alternant y (staircase d)
      = vand α / vand (staircase d) * psi α (diagonal fun i => (y i : ℂ)) := by
  rw [← H.formula y hy hinj α (det_vandermonde_ne_zero_iff.1 hv)]
  have := Spherical.vand_staircase_ne_zero (d := d)
  unfold Spherical.psi
  field_simp

/-! ## The master formula -/

/-- master formula on diagonal matrices with simple spectrum -/
theorem master_simple (H : HarishChandra d) {y : Fin d → ℝ} (hy : ∀ i, 0 < y i)
    (hinj : Function.Injective y) (n : ℝ) :
    ∑ i, y i ^ n = ∑ m : Fin d, Spherical.cm d m n
      * psi (shift (staircase d) n m) (diagonal fun i => (y i : ℂ)) := by
  have h := Spherical.master_pointwise y (staircase d) n hy
  rw [div_self (alternant_staircase_ne_zero hinj), mul_one] at h
  change ∑ i, y i ^ n = _ at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  change Spherical.cm d m n * _ = _
  by_cases hv : vand (shift (staircase d) n m) = 0
  · simp [Spherical.cm, hv]
  · rw [H.formula y hy hinj _ (det_vandermonde_ne_zero_iff.1 hv)]

theorem continuousOn_sum_rpow (n : ℝ) :
    ContinuousOn (fun y : Fin d → ℝ => ∑ i, y i ^ n) {y | ∀ i, 0 < y i} :=
  continuousOn_finsetSum _ fun i _ =>
    (continuous_apply i).continuousOn.rpow_const fun _ hy => Or.inl (hy i).ne'

/-- **Master formula, pointwise** (blueprint `prop:master`): for every `X ≻ 0` and real `n`,
`tr Xⁿ = Σₘ cₘ(n) ψ_{δ+neₘ}(X)`, `cₘ(n) = Δ(δ+neₘ)/Δ(δ)` (`Spherical.cm`). -/
theorem master (H : HarishChandra d) {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (n : ℝ) :
    specSum (fun x => x ^ n) X
      = ∑ m : Fin d, Spherical.cm d m n * psi (shift (staircase d) n m) X := by
  obtain ⟨y, hy, hspec, hpsi⟩ := exists_diag hX
  rw [hspec]
  simp_rw [hpsi]
  exact eq_of_simple (continuousOn_sum_rpow n)
    (continuousOn_finsetSum _ fun m _ => continuousOn_const.mul (continuousOn_psi_diag _))
    (fun y hy hinj => master_simple H hy hinj n) hy

/-! ## Degree two: `(tr X)²` and `tr X²` -/

section Deg2
variable {k : ℕ}

open Spherical in
/-- the two degree-two alternant identities, `d = k + 2`:
`p₁² a_δ = a_{δ+(2)} + a_{δ+(1,1)}` and `p₂ a_δ = a_{δ+(2)} − a_{δ+(1,1)}` -/
theorem alt_deg2 (y : Fin (k + 2) → ℝ) (hy : ∀ i, 0 < y i) :
    alternant y (shift (staircase (k + 2)) 2 0) + alternant y (shift (alpha1 k) 1 1)
        = (∑ i, y i) ^ 2 * alternant y (staircase (k + 2)) ∧
      alternant y (shift (staircase (k + 2)) 2 0) - alternant y (shift (alpha1 k) 1 1)
        = (∑ i, y i ^ 2) * alternant y (staircase (k + 2)) := by
  have hpow1 : powerSum y 1 = ∑ i, y i := by simp [powerSum]
  have hpow2 : powerSum y 2 = ∑ i, y i ^ 2 := by
    unfold powerSum; exact Finset.sum_congr rfl fun i _ => Real.rpow_two (y i)
  have hns1 : alternant y (alpha1 k) = (∑ i, y i) * alternant y (staircase (k + 2)) := by
    have h := node_shift y (staircase (k + 2)) 1 hy
    rw [Fin.sum_univ_succ] at h
    have hz : ∀ m : Fin (k + 1), alternant y (shift (staircase (k + 2)) 1 m.succ) = 0 :=
      fun m => alternant_eq_zero_of_vand_eq_zero _ _ (vand_shift_staircase_one_succ m)
    simp only [hz, Finset.sum_const_zero, add_zero, hpow1] at h
    exact h.symm
  have hlab : shift (alpha1 k) 1 0 = shift (staircase (k + 2)) 2 0 := by
    funext j; simp [alpha1, shift]; split_ifs <;> ring
  constructor
  · have h := node_shift y (alpha1 k) 1 hy
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.succ_zero_eq_one] at h
    have hz' : ∀ j : Fin k, alternant y (shift (alpha1 k) 1 j.succ.succ) = 0 :=
      fun j => alternant_eq_zero_of_vand_eq_zero _ _ (vand_alpha1_shift_ss j)
    simp only [hz', Finset.sum_const_zero, add_zero, hpow1, hns1, hlab] at h
    rw [← h]; ring
  · have h := node_shift y (staircase (k + 2)) 2 hy
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.succ_zero_eq_one] at h
    have hz' : ∀ j : Fin k, alternant y (shift (staircase (k + 2)) 2 j.succ.succ) = 0 :=
      fun j => alternant_eq_zero_of_vand_eq_zero _ _ (vand_shift_staircase_two_ss j)
    simp only [hz', Finset.sum_const_zero, add_zero, hpow2] at h
    rw [shift_two_one_eq, alternant_perm, Equiv.Perm.sign_swap (by simp)] at h
    simp at h
    linarith

theorem partLabel_two : CChannel.partLabel (k + 2) [2] = shift (staircase (k + 2)) 2 0 := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, CChannel.partLabel, shift, Fin.ext_iff]
  rfl

theorem partLabel_one_one :
    CChannel.partLabel (k + 2) [1, 1] = shift (Spherical.alpha1 k) 1 1 := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, CChannel.partLabel, Spherical.alpha1, shift,
      Fin.ext_iff] <;> rfl

/-- `n_{(2)} = Δ(δ+(2))/Δ(δ) = d(d+1)/2` -/
theorem n_two : vand (CChannel.partLabel (k + 2) [2]) / vand (staircase (k + 2))
    = ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2 := by
  rw [partLabel_two]; exact Spherical.c_zero_two

/-- `n_{(1,1)} = Δ(δ+(1,1))/Δ(δ) = d(d−1)/2` -/
theorem n_one_one : vand (CChannel.partLabel (k + 2) [1, 1]) / vand (staircase (k + 2))
    = ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 := by
  rw [partLabel_one_one, Spherical.vand_alpha1_shift]
  have := Spherical.c_zero_one (k := k + 1)
  push_cast at this
  rw [mul_div_right_comm, this]; ring

theorem vand_ne_of_ratio {α β : Fin d → ℝ} {c : ℝ} (h : vand α / vand β = c) (hc : 0 < c) :
    vand α ≠ 0 := by
  intro h0; rw [h0, zero_div] at h; linarith

theorem deg2_simple (H : HarishChandra (k + 2)) {y : Fin (k + 2) → ℝ} (hy : ∀ i, 0 < y i)
    (hinj : Function.Injective y) :
    (∑ i, y i) ^ 2 = ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2
          * psi (CChannel.partLabel (k + 2) [2]) (diagonal fun i => (y i : ℂ))
        + ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2
          * psi (CChannel.partLabel (k + 2) [1, 1]) (diagonal fun i => (y i : ℂ)) ∧
    ∑ i, y i ^ 2 = ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2
          * psi (CChannel.partLabel (k + 2) [2]) (diagonal fun i => (y i : ℂ))
        - ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2
          * psi (CChannel.partLabel (k + 2) [1, 1]) (diagonal fun i => (y i : ℂ)) := by
  have hδ := alternant_staircase_ne_zero (d := k + 2) hinj
  have hA := alt_ratio_eq_psi H hy hinj (vand_ne_of_ratio (n_two (k := k)) (by positivity))
  have hB := alt_ratio_eq_psi H hy hinj (vand_ne_of_ratio (n_one_one (k := k)) (by positivity))
  rw [n_two] at hA
  rw [n_one_one] at hB
  rw [partLabel_two] at hA ⊢
  rw [partLabel_one_one] at hB ⊢
  obtain ⟨h1, h2⟩ := alt_deg2 y hy
  rw [← hA, ← hB]
  constructor
  · field_simp; linarith
  · field_simp; linarith

theorem continuousOn_deg2_rhs (a b : ℝ) (α β : Fin d → ℝ) :
    ContinuousOn (fun y : Fin d → ℝ => a * psi α (diagonal fun i => (y i : ℂ))
      + b * psi β (diagonal fun i => (y i : ℂ))) {y | ∀ i, 0 < y i} :=
  (continuousOn_const.mul (continuousOn_psi_diag α)).add
    (continuousOn_const.mul (continuousOn_psi_diag β))

/-- **`(tr X)²` through spherical functions** (blueprint `prop:deg2-labels`), `d = k + 2`:
`(tr X)² = n_{(2)} ψ_{δ+(2)}(X) + n_{(1,1)} ψ_{δ+(1,1)}(X)`, `n_{(2)} = d(d+1)/2`,
`n_{(1,1)} = d(d−1)/2`. -/
theorem trace_sq_eq_psi (H : HarishChandra (k + 2)) {X : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ}
    (hX : X.PosDef) :
    X.trace.re ^ 2 = ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2 * psi (CChannel.partLabel (k + 2) [2]) X
      + ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 * psi (CChannel.partLabel (k + 2) [1, 1]) X := by
  obtain ⟨y, hy, hspec, hpsi⟩ := exists_diag hX
  rw [← specSum_id hX.1, hspec, hpsi, hpsi]
  exact eq_of_simple (f := fun y : Fin (k + 2) → ℝ => (∑ i, id (y i)) ^ 2)
    ((continuous_finsetSum _ fun i _ => continuous_apply i).pow 2).continuousOn
    (continuousOn_deg2_rhs _ _ _ _) (fun y hy hinj => (deg2_simple H hy hinj).1) hy

/-- **`tr X²` through spherical functions** (blueprint `prop:deg2-labels`), `d = k + 2`:
`tr X² = n_{(2)} ψ_{δ+(2)}(X) − n_{(1,1)} ψ_{δ+(1,1)}(X)`. -/
theorem specSum_sq_eq_psi (H : HarishChandra (k + 2)) {X : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ}
    (hX : X.PosDef) :
    specSum (fun x => x ^ 2) X
      = ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2 * psi (CChannel.partLabel (k + 2) [2]) X
        - ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 * psi (CChannel.partLabel (k + 2) [1, 1]) X := by
  obtain ⟨y, hy, hspec, hpsi⟩ := exists_diag hX
  rw [hspec, hpsi, hpsi, sub_eq_add_neg, ← neg_mul]
  exact eq_of_simple (f := fun y : Fin (k + 2) → ℝ => ∑ i, y i ^ 2)
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).continuousOn
    (continuousOn_deg2_rhs _ _ _ _)
    (fun y hy hinj => by rw [(deg2_simple H hy hinj).2]; ring) hy

end Deg2

/-! ## Degree four: `(tr X²)²` -/

section Deg4
variable {k : ℕ}

theorem partLabel_four : CChannel.partLabel (k + 4) [4] = CChannel.lab4 k := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, CChannel.partLabel, CChannel.lab4, shift,
      Fin.ext_iff]
  rfl

theorem partLabel_three_one : CChannel.partLabel (k + 4) [3, 1] = CChannel.lab31 k := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, CChannel.partLabel, CChannel.lab31, shift,
      Fin.ext_iff] <;> rfl

theorem partLabel_two_two : CChannel.partLabel (k + 4) [2, 2] = CChannel.lab22 k := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, CChannel.partLabel, CChannel.lab22, shift,
      Fin.ext_iff] <;> rfl

theorem partLabel_two_one_one : CChannel.partLabel (k + 4) [2, 1, 1] = CChannel.lab211 k := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, CChannel.partLabel, CChannel.lab211, shift,
      Fin.ext_iff] <;> rfl

theorem partLabel_one_one_one_one :
    CChannel.partLabel (k + 4) [1, 1, 1, 1] = CChannel.lab1111 k := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, CChannel.partLabel, CChannel.lab1111, shift,
      Fin.ext_iff] <;> rfl

theorem deg4_simple (H : HarishChandra (k + 4)) {y : Fin (k + 4) → ℝ} (hy : ∀ i, 0 < y i)
    (hinj : Function.Injective y) :
    (∑ i, y i ^ 2) ^ 2
      = CChannel.n4 k * psi (CChannel.lab4 k) (diagonal fun i => (y i : ℂ))
        - CChannel.n31 k * psi (CChannel.lab31 k) (diagonal fun i => (y i : ℂ))
        + 2 * CChannel.n22 k * psi (CChannel.lab22 k) (diagonal fun i => (y i : ℂ))
        - CChannel.n211 k * psi (CChannel.lab211 k) (diagonal fun i => (y i : ℂ))
        + CChannel.n1111 k * psi (CChannel.lab1111 k) (diagonal fun i => (y i : ℂ)) := by
  have hδ := alternant_staircase_ne_zero (d := k + 4) hinj
  have hc := CChannel.charformula22 y hy
  unfold CChannel.n4 CChannel.n31 CChannel.n22 CChannel.n211 CChannel.n1111
  rw [← alt_ratio_eq_psi H hy hinj CChannel.vand_lab4_ne,
    ← alt_ratio_eq_psi H hy hinj CChannel.vand_lab31_ne,
    mul_assoc 2, ← alt_ratio_eq_psi H hy hinj CChannel.vand_lab22_ne,
    ← alt_ratio_eq_psi H hy hinj CChannel.vand_lab211_ne,
    ← alt_ratio_eq_psi H hy hinj CChannel.vand_lab1111_ne]
  field_simp
  linarith

/-- **`(tr X²)²` through spherical functions** (blueprint `prop:deg2-labels`, character formula
`p₂² = s₍₄₎ − s₍₃,₁₎ + 2s₍₂,₂₎ − s₍₂,₁,₁₎ + s₍₁⁴₎`), `d = k + 4`:
`(tr X²)² = Σ_{μ ⊢ 4} χ_μ n_μ ψ_{δ+μ}(X)`, `χ = (1, −1, 2, −1, 1)`, `n_μ = Δ(δ+μ)/Δ(δ)`
(`CChannel.n4`, …; closed forms `CChannel.nμ_closed_forms`). -/
theorem specSum_sq_sq_eq_psi (H : HarishChandra (k + 4))
    {X : Matrix (Fin (k + 4)) (Fin (k + 4)) ℂ} (hX : X.PosDef) :
    (specSum (fun x => x ^ 2) X) ^ 2
      = CChannel.n4 k * psi (CChannel.partLabel (k + 4) [4]) X
        - CChannel.n31 k * psi (CChannel.partLabel (k + 4) [3, 1]) X
        + 2 * CChannel.n22 k * psi (CChannel.partLabel (k + 4) [2, 2]) X
        - CChannel.n211 k * psi (CChannel.partLabel (k + 4) [2, 1, 1]) X
        + CChannel.n1111 k * psi (CChannel.partLabel (k + 4) [1, 1, 1, 1]) X := by
  obtain ⟨y, hy, hspec, hpsi⟩ := exists_diag hX
  rw [partLabel_four, partLabel_three_one, partLabel_two_two, partLabel_two_one_one,
    partLabel_one_one_one_one, hspec, hpsi, hpsi, hpsi, hpsi, hpsi]
  have hc : ∀ α : Fin (k + 4) → ℝ, ∀ c : ℝ, ContinuousOn
      (fun y : Fin (k + 4) → ℝ => c * psi α (diagonal fun i => (y i : ℂ))) {y | ∀ i, 0 < y i} :=
    fun α c => continuousOn_const.mul (continuousOn_psi_diag α)
  exact eq_of_simple (f := fun y : Fin (k + 4) → ℝ => (∑ i, y i ^ 2) ^ 2)
    ((continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).pow 2).continuousOn
    (((((hc _ _).sub (hc _ _)).add (hc _ _)).sub (hc _ _)).add (hc _ _))
    (fun y hy hinj => deg4_simple H hy hinj) hy

end Deg4

end Spectral

#print axioms Spectral.psi_staircase
#print axioms Spectral.psi_conj
#print axioms Spectral.psi_pos
#print axioms Spectral.continuousOn_psi
#print axioms Spectral.continuousOn_psi_diag
#print axioms Spectral.psi_emLabel_one
#print axioms Spectral.HarishChandra.toPivotFacts
#print axioms Spectral.master
#print axioms Spectral.trace_sq_eq_psi
#print axioms Spectral.specSum_sq_eq_psi
#print axioms Spectral.specSum_sq_sq_eq_psi

import RqcLean.Matrix.Pivots.Cholesky
import RqcLean.Matrix.Eigenvalues.SpectralSum
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.CharFormula
import RqcLean.Spectral.Labels
import RqcLean.Probability.Integrable
import RqcLean.Haar.Conj
import RqcLean.Haar.Twirl1
import RqcLean.Haar.Basic
import RqcLean.Matrix.Pivots.SchurPivot

/-!
# The spherical function as a pivot transform

For `X ≻ 0` and a label `α : Fin d → ℝ` the spherical function is

  `ψ_α(X) := E_V ∏ᵢ πᵢ(V X V†)^{αᵢ − δᵢ}`   (`V` Haar on `U(d)`, `πᵢ` Cholesky pivots, `δ = staircase d`),

i.e. `psi α X = Rqc.pivotTransform (α − δ) X`.  The alternant ratio
`Rqc.Spherical.alternantPsi α y = (Δ(δ)/Δ(α)) a_α(y)/a_δ(y)` (the *alternant form*) is related to it through
Harish-Chandra's formula, which this file states as the proposition `HarishChandra d`; it is proved for every
`d` as `Rqc.HC.harishChandra` (`RqcLean/Spectral/HarishChandra/Assembly.lean`, which imports this file).  The
consequences of the formula (master formula, degree-two and degree-four expansions) are in
`RqcLean/Spectral/Master.lean`.

Main results:
* `psi_staircase`, `psi_conj` (unitary invariance), `psi_pos`, `continuousOn_psi` (continuity on
  `X ≻ 0`), `continuousOn_psi_diag`, `psi_emLabel_one` (`ψ_{δ+e₁}(X) = tr X / d`);
* `HarishChandra d`: the statement of Harish-Chandra's formula;
* `dense_injective`, `eq_of_simple`, `exists_diag`: simple spectra are dense, continuity extends identities from
  simple spectra to all positive spectra, and positive definite matrices are unitarily diagonal;
* `alt_deg2`, `n_two`, `n_one_one`: the degree-two alternant identities and the coefficients `n_μ = Δ(δ+μ)/Δ(δ)`.
-/

open MeasureTheory Matrix Filter Topology
open scoped ComplexOrder
open Rqc.Spherical (staircase shift vand alternant rpowSum)

noncomputable section

namespace Rqc.Spectral

variable {d : ℕ}

/-- **The spherical function, defined as the pivot transform**:
`ψ_α(X) = E_V ∏ᵢ πᵢ(V X V†)^{αᵢ − δᵢ}`. -/
def psi (α : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Rqc.pivotTransform (fun i => α i - staircase d i) X

theorem psi_def (α : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    psi α X = ∫ V, ∏ i, Rqc.pivots (Rqc.cj V X) i ^ (α i - staircase d i)
      ∂Rqc.haarU := rfl

/-! ## Basic properties -/

/-- `ψ_δ = 1` -/
theorem psi_staircase (X : Matrix (Fin d) (Fin d) ℂ) : psi (staircase d) X = 1 := by
  simp [psi_def]

/-- **Unitary invariance** `ψ_α(W X W†) = ψ_α(X)` (right invariance of Haar measure). -/
theorem psi_conj (α : Fin d → ℝ) (W : Rqc.UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    psi α (Rqc.cj W X) = psi α X := by
  rw [psi_def, psi_def]
  simp_rw [Rqc.cj_cj]
  exact integral_mul_right_eq_self
    (fun V : Rqc.UG d => ∏ i, Rqc.pivots (Rqc.cj V X) i ^ (α i - staircase d i)) W

/-! ## Continuity in `X` -/

/-- the leading minors of `V X V†`, as a function of `(X, V)` -/
def psiDelta (k : ℕ) (hk : k ≤ d) (p : Matrix (Fin d) (Fin d) ℂ × Rqc.UG d) : ℝ :=
  Rqc.leadingMinor k hk (Rqc.cj p.2 p.1)

/-- the integrand of `ψ` through leading minors (defined for every matrix) -/
def psiInt (s : Fin d → ℝ) (p : Matrix (Fin d) (Fin d) ℂ × Rqc.UG d) : ℝ :=
  ∏ i : Fin d, (psiDelta (i + 1) i.isLt p / psiDelta i i.isLt.le p) ^ s i

theorem psi_continuous_delta (k : ℕ) (hk : k ≤ d) : Continuous (psiDelta (d := d) k hk) :=
  Rqc.continuous_leadingMinor (F := fun p : Matrix (Fin d) (Fin d) ℂ × Rqc.UG d =>
    Rqc.cj p.2 p.1)
    (((Rqc.continuous_coe.comp continuous_snd).matrix_mul continuous_fst).matrix_mul
      (Rqc.continuous_coe.comp continuous_snd).star) k hk

/-- "all leading minors positive" -/
def psiGood (p : Matrix (Fin d) (Fin d) ℂ × Rqc.UG d) : Prop :=
  ∀ i : Fin d, 0 < psiDelta (i + 1) i.isLt p ∧ 0 < psiDelta i i.isLt.le p

theorem psiGood_of_posDef {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (V : Rqc.UG d) :
    psiGood (X, V) := fun _ =>
  ⟨(Rqc.leadingMinor_spec (Rqc.cj_posDef hX V) _ _).2,
    (Rqc.leadingMinor_spec (Rqc.cj_posDef hX V) _ _).2⟩

theorem psiInt_continuousAt (s : Fin d → ℝ) {p : Matrix (Fin d) (Fin d) ℂ × Rqc.UG d}
    (hp : psiGood p) : ContinuousAt (psiInt s) p := by
  unfold psiInt
  refine tendsto_finsetProd _ fun i _ => ?_
  exact ContinuousAt.rpow_const
    (((psi_continuous_delta _ _).continuousAt).div (psi_continuous_delta _ _).continuousAt
      (hp i).2.ne') (Or.inl (div_pos (hp i).1 (hp i).2).ne')

theorem psiGood_eventually {p : Matrix (Fin d) (Fin d) ℂ × Rqc.UG d} (hp : psiGood p) :
    ∀ᶠ q in 𝓝 p, psiGood q := by
  unfold psiGood
  rw [eventually_all]
  intro i
  exact Filter.inter_mem
    ((psi_continuous_delta _ _).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hp i).1))
    ((psi_continuous_delta _ _).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hp i).2))

theorem psi_eq_integral_psiInt (α : Fin d → ℝ) {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) :
    psi α X = ∫ V, psiInt (fun i => α i - staircase d i) (X, V) ∂Rqc.haarU := by
  rw [psi_def]
  congr 1
  funext V
  unfold psiInt psiDelta
  exact Finset.prod_congr rfl fun i _ => by rw [Rqc.pivots_eq (Rqc.cj_posDef hX V)]

theorem psiInt_continuous_V (s : Fin d → ℝ) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ V, psiGood (X, V)) : Continuous fun V => psiInt s (X, V) :=
  continuous_iff_continuousAt.2 fun V =>
    (psiInt_continuousAt s (hX V)).comp (f := fun V => (X, V))
      (continuous_const.prodMk continuous_id).continuousAt

/-- the pivot-transform integral is continuous at every `X₀ ≻ 0` (dominated convergence, with a
uniform bound from the tube lemma on the compact group) -/
theorem continuousAt_integral_psiInt (s : Fin d → ℝ) {X₀ : Matrix (Fin d) (Fin d) ℂ}
    (hX₀ : X₀.PosDef) :
    ContinuousAt (fun X => ∫ V, psiInt s (X, V) ∂Rqc.haarU) X₀ := by
  have hc0 : Continuous fun V => psiInt s (X₀, V) :=
    psiInt_continuous_V s (psiGood_of_posDef hX₀)
  obtain ⟨V₀, -, hV₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_abs.comp hc0).continuousOn
  set M := |psiInt s (X₀, V₀)|
  have hM : ∀ V, |psiInt s (X₀, V)| ≤ M := fun V => hV₀ (Set.mem_univ V)
  have htube : ∀ᶠ X in 𝓝 X₀, ∀ V ∈ (Set.univ : Set (Rqc.UG d)),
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

/-- **Continuity of `ψ_α` on the positive definite cone**. -/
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

/-- `ψ_{δ+e₁}(X) = tr X / d`; here `πₘ` for `m = 1` is the corner entry
`(V X V†)₁₁`, and `E_V V X V† = (tr X / d) I` (`Rqc.twirl_eq`). -/
theorem psi_emLabel_one (hd : 0 < d) (X : Matrix (Fin d) (Fin d) ℂ) :
    psi (Rqc.emLabel d 1 1) X = X.trace.re / d := by
  rw [psi_def]
  have hprod : ∀ V : Rqc.UG d,
      ∏ i, Rqc.pivots (Rqc.cj V X) i ^ (Rqc.emLabel d 1 1 i - staircase d i)
        = (Rqc.cj V X ⟨0, hd⟩ ⟨0, hd⟩).re := by
    intro V
    rw [Finset.prod_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [Rqc.emLabel, Rqc.pivots, Rqc.schurPivot, dotProduct]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext (by simp [h]))
      simp [Rqc.emLabel, this]
    · simp
  simp_rw [hprod]
  have hint := Rqc.integrable_entry (fun U : Rqc.UG d => Rqc.cj U X)
    (Rqc.continuous_cj X) ⟨0, hd⟩ ⟨0, hd⟩
  have h1 : ∫ V : Rqc.UG d, (Rqc.cj V X ⟨0, hd⟩ ⟨0, hd⟩).re ∂Rqc.haarU
      = (∫ V : Rqc.UG d, Rqc.cj V X ⟨0, hd⟩ ⟨0, hd⟩ ∂Rqc.haarU).re :=
    integral_re hint
  have h2 : ∫ V : Rqc.UG d, Rqc.cj V X ⟨0, hd⟩ ⟨0, hd⟩ ∂Rqc.haarU
      = X.trace / d := by
    have := congrFun (congrFun (Rqc.twirl_eq X hd) ⟨0, hd⟩) ⟨0, hd⟩
    simpa [Rqc.twirl] using this
  rw [h1, h2]
  simp [Complex.div_natCast_re]

/-! ## Harish-Chandra's formula -/

/-- **Harish-Chandra's formula** as a proposition: for a
simple positive spectrum `y` and a label `α` with distinct entries, the alternant form equals the
pivot transform, `(Δ(δ)/Δ(α)) a_α(y)/a_δ(y) = E_V ∏ᵢ πᵢ(V diag(y) V†)^{αᵢ−δᵢ}`.

**Proved for every `d`** as `Rqc.HC.harishChandra : ∀ d, HarishChandra d`
(`RqcLean/Spectral/HarishChandra/Assembly.lean`), by induction on `d` through the first Cholesky pivot
(Haar peeling and the Dixon–Anderson change of variables); no classical input is assumed.  The
structure is declared here, below the pivot transform and above the proof.

Background: the closed form is Gelfand–Naimark's (spherical functions of `GL(d,ℂ)/U(d)`); the
integral over `K = U(d)` of a character of the Iwasawa `A`-component is Harish-Chandra's integral
formula, and the Iwasawa decomposition of `diag(y)^{1/2} V†` is its QR decomposition, whose diagonal
gives the pivots. -/
structure HarishChandra (d : ℕ) : Prop where
  formula : ∀ (y : Fin d → ℝ), (∀ i, 0 < y i) → Function.Injective y →
    ∀ α : Fin d → ℝ, Function.Injective α →
      Rqc.Spherical.alternantPsi α y = psi α (diagonal fun i => (y i : ℂ))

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
  unfold Rqc.Spherical.alternant
  rw [hM, det_permute']
  refine mul_ne_zero ?_ (det_vandermonde_ne_zero_iff.2 hinj)
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d))) with h | h <;>
    simp [h]

/-! ## Continuity of the power sum -/

theorem continuousOn_sum_rpow (n : ℝ) :
    ContinuousOn (fun y : Fin d → ℝ => ∑ i, y i ^ n) {y | ∀ i, 0 < y i} :=
  continuousOn_finsetSum _ fun i _ =>
    (continuous_apply i).continuousOn.rpow_const fun _ hy => Or.inl (hy i).ne'

/-! ## Degree two: `(tr X)²` and `tr X²` -/

section Deg2
variable {k : ℕ}

open Rqc.Spherical in
/-- the two degree-two alternant identities, `d = k + 2`:
`p₁² a_δ = a_{δ+(2)} + a_{δ+(1,1)}` and `p₂ a_δ = a_{δ+(2)} − a_{δ+(1,1)}` -/
theorem alt_deg2 (y : Fin (k + 2) → ℝ) (hy : ∀ i, 0 < y i) :
    alternant y (shift (staircase (k + 2)) 2 0) + alternant y (shift (alpha1 k) 1 1)
        = (∑ i, y i) ^ 2 * alternant y (staircase (k + 2)) ∧
      alternant y (shift (staircase (k + 2)) 2 0) - alternant y (shift (alpha1 k) 1 1)
        = (∑ i, y i ^ 2) * alternant y (staircase (k + 2)) := by
  have hpow2 : rpowSum y 2 = ∑ i, y i ^ 2 := by
    unfold rpowSum; exact Finset.sum_congr rfl fun i _ => Real.rpow_two (y i)
  constructor
  · exact (sum_sq_mul_alternant_staircase y hy).symm
  · have h := node_shift y (staircase (k + 2)) 2 hy
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.succ_zero_eq_one] at h
    have hz' : ∀ j : Fin k, alternant y (shift (staircase (k + 2)) 2 j.succ.succ) = 0 :=
      fun j => alternant_eq_zero_of_vand_eq_zero _ _ (vand_shift_staircase_two_ss j)
    simp only [hz', Finset.sum_const_zero, add_zero, hpow2] at h
    rw [shift_two_one_eq, alternant_perm, Equiv.Perm.sign_swap (by simp)] at h
    simp at h
    linarith

theorem partLabel_two : Rqc.partLabel (k + 2) [2] = shift (staircase (k + 2)) 2 0 := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, Rqc.partLabel, shift, Fin.ext_iff]
  rfl

theorem partLabel_one_one :
    Rqc.partLabel (k + 2) [1, 1] = shift (Rqc.Spherical.alpha1 k) 1 1 := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, Rqc.partLabel, Rqc.Spherical.alpha1, shift,
      Fin.ext_iff] <;> rfl

/-- `n_{(2)} = Δ(δ+(2))/Δ(δ) = d(d+1)/2` -/
theorem n_two : vand (Rqc.partLabel (k + 2) [2]) / vand (staircase (k + 2))
    = ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2 := by
  rw [partLabel_two]; exact Rqc.Spherical.c_zero_two

/-- `n_{(1,1)} = Δ(δ+(1,1))/Δ(δ) = d(d−1)/2` -/
theorem n_one_one : vand (Rqc.partLabel (k + 2) [1, 1]) / vand (staircase (k + 2))
    = ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 := by
  rw [partLabel_one_one, Rqc.Spherical.vand_alpha1_shift]
  have := Rqc.Spherical.c_zero_one (k := k + 1)
  push_cast at this
  rw [mul_div_right_comm, this]; ring

theorem continuousOn_deg2_rhs (a b : ℝ) (α β : Fin d → ℝ) :
    ContinuousOn (fun y : Fin d → ℝ => a * psi α (diagonal fun i => (y i : ℂ))
      + b * psi β (diagonal fun i => (y i : ℂ))) {y | ∀ i, 0 < y i} :=
  (continuousOn_const.mul (continuousOn_psi_diag α)).add
    (continuousOn_const.mul (continuousOn_psi_diag β))

end Deg2

/-! ## Degree four: `(tr X²)²` -/

section Deg4
variable {k : ℕ}

theorem partLabel_four : Rqc.partLabel (k + 4) [4] = Rqc.CharFormula.lab4 k := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, Rqc.partLabel, Rqc.CharFormula.lab4, shift,
      Fin.ext_iff]
  rfl

theorem partLabel_three_one : Rqc.partLabel (k + 4) [3, 1] = Rqc.CharFormula.lab31 k := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, Rqc.partLabel, Rqc.CharFormula.lab31, shift,
      Fin.ext_iff] <;> rfl

theorem partLabel_two_two : Rqc.partLabel (k + 4) [2, 2] = Rqc.CharFormula.lab22 k := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, Rqc.partLabel, Rqc.CharFormula.lab22, shift,
      Fin.ext_iff] <;> rfl

theorem partLabel_two_one_one : Rqc.partLabel (k + 4) [2, 1, 1] = Rqc.CharFormula.lab211 k := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, Rqc.partLabel, Rqc.CharFormula.lab211, shift,
      Fin.ext_iff] <;> rfl

theorem partLabel_one_one_one_one :
    Rqc.partLabel (k + 4) [1, 1, 1, 1] = Rqc.CharFormula.lab1111 k := by
  funext j; obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | _ | _ | j <;>
    simp (disch := omega) [Nat.mod_eq_of_lt, Rqc.partLabel, Rqc.CharFormula.lab1111, shift,
      Fin.ext_iff] <;> rfl

end Deg4

end Rqc.Spectral

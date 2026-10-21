import ExactEntropy.NoisyA.ProofA
import ExactEntropy.NoisyA.ProofEntropy
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# NoisyA/MuExists: the laws `μ_{τ,λ}` exist (Lemma 9(5))

`NoisyA.MuEx.muExists : MuExists` (alias `NoisyA.muExists`). Plan `writeups/noisy/thmA_formal_plan.md`, §0 Decision 6,
§4 row `MuExists`; tex `moment_theorem.tex`, Lemma 9(5). Route: Theorem A(a) for an explicit auxiliary family gives,
for every `n`, a finite list `x ≥ 0` (the spectrum of `d X_t / tr X_t` at one good path) whose empirical moments are
within `1/(n+1)` of `m_k(τ, λ)` for all `k ≤ 2n`; a cluster point of the empirical laws clamped to `[0, 2R]`
(`R = 4e^{τ+λ}`, compactness of `ProbabilityMeasure` on a compact space, Mathlib `Prokhorov`) has the right moments.

## Contents
1. `exists_measure_of_lists` (deterministic): if `m_k ≤ R^k` (`R ≥ 1`) and for every `n` there is a list `x ≥ 0` with
   `|(∑ x_i^k)/d − m_k| ≤ 1/(n+1)` for `k ≤ 2n`, then some probability measure on `[0, ∞)` has moments `m_k`.
   Clamping error `0 ≤ x^k − min(2R, x)^k ≤ x^{k+n}/(2R)^n` (`pow_sub_min_pow`) makes the clamped moments converge
   to `m_k`; the limit law is a cluster point (`IsCompact.exists_mapClusterPt`), pushed forward to `ℝ`.
2. Auxiliary family (`aux_family_pos`, `aux_family`): `d = 2N`, `N = n + N₀`,
   `B = diag(√(1 − g + w(−1)^i))`, `K = √g · P` (`P` the cyclic shift), `ε = g + w`, `η = g`, with
   `g − g² = l/N`, `d² w²/(d² − 1) = τ/N`, so that exactly `vRate = τ/N`, `gRate = l/N` (`aux_vRate`, `aux_gRate`,
   via `Rates.gRate_eq`) and `t = N` gives `v t = τ`, `γ t = l`. (H) holds since
   `(ε³ + εη + η²)/(v + γ) ≤ 6ε + 4(v + γ)`. For `τ = λ = 0` the family for `(1, 0)` is used with `t = 0`.
3. `lists_of_theoremA`: from `TheoremA_a` (with `T = τ + λ`), `E ∑_{2 ≤ k ≤ 2n} (m̃_k(X_t) − m_k(τ,λ))²` is small for
   some index; a path avoiding the null set `{tr X_t = 0}` with the sum below its mean
   (`exists_notMem_null_le_integral`) gives the list `x = specVec X_t` (`Lemma12.mt_eq_sum`; `k = 0, 1` exact).
4. `muExists`: assembly, with `m_k(τ, λ) ≤ 4^{k−1} e^{k(τ+λ)} ≤ (4e^{τ+λ})^k` (`IsHier.le_four_exp`).
-/

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoisyA

namespace MuEx

open ExactEntropyStatement (pathMeasure)
open NoisyStatement (chain Lst Lfw)

/-! ## 1. Abstract limit: lists with approximately prescribed moments ⇒ a law with those moments -/

/-- for `x ≥ 0`, `0 < R`: `0 ≤ x^k − (min R x)^k ≤ x^(k+j) / R^j` -/
theorem pow_sub_min_pow {x R : ℝ} (hx : 0 ≤ x) (hR : 0 < R) (k j : ℕ) :
    0 ≤ x ^ k - (min R x) ^ k ∧ x ^ k - (min R x) ^ k ≤ x ^ (k + j) / R ^ j := by
  rcases le_or_gt x R with h | h
  · rw [min_eq_right h, sub_self]
    exact ⟨le_rfl, by positivity⟩
  · rw [min_eq_left h.le]
    refine ⟨sub_nonneg.2 (pow_le_pow_left₀ hR.le h.le k), ?_⟩
    have h1 : x ^ k ≤ x ^ (k + j) / R ^ j := by
      rw [le_div_iff₀ (by positivity), pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le h.le j) (by positivity)
    have h2 : 0 ≤ R ^ k := by positivity
    linarith

/-- the empirical (uniform) law on `Fin d` -/
def emp (d : ℕ) : Measure (Fin d) := ((d : ℝ≥0∞)⁻¹) • Measure.count

theorem isProb_emp {d : ℕ} (hd : 0 < d) : IsProbabilityMeasure (emp d) := by
  constructor
  rw [emp, Measure.smul_apply, Measure.count_apply_finite _ Set.finite_univ]
  simp only [Set.Finite.toFinset_univ, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top d)

theorem integral_emp {d : ℕ} (f : Fin d → ℝ) : ∫ i, f i ∂(emp d) = (∑ i, f i) / d := by
  rw [emp, integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, inv_mul_eq_div]

/-- the empirical law of the list `x`, clamped to `[0, R]` -/
def clampLaw {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) (x : Fin d → ℝ) :
    ProbabilityMeasure (Set.Icc (0 : ℝ) R) :=
  ⟨(emp d).map (fun i => Set.projIcc 0 R hR (x i)), by
    have := isProb_emp hd
    infer_instance⟩

theorem integral_clampLaw {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) (x : Fin d → ℝ)
    {F : Set.Icc (0 : ℝ) R → ℝ} (hF : Continuous F) :
    ∫ y, F y ∂(clampLaw hd hR x : Measure (Set.Icc (0 : ℝ) R))
      = (∑ i, F (Set.projIcc 0 R hR (x i))) / d := by
  change ∫ y, F y ∂((emp d).map (fun i => Set.projIcc 0 R hR (x i))) = _
  rw [integral_map (measurable_of_finite _).aemeasurable hF.aestronglyMeasurable, integral_emp]

theorem exists_measure_of_lists {m : ℕ → ℝ} {R : ℝ} (hR : 1 ≤ R) (hm : ∀ k, m k ≤ R ^ k)
    (hx : ∀ n : ℕ, ∃ (d : ℕ) (_ : 0 < d) (x : Fin d → ℝ), (∀ i, 0 ≤ x i) ∧
      ∀ k ≤ 2 * n, |(∑ i, x i ^ k) / d - m k| ≤ 1 / (n + 1)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ ∀ k : ℕ, ∫ y, y ^ k ∂μ = m k := by
  choose d hd x hx0 hxm using hx
  have hR0 : 0 < R := by linarith
  have hR'0 : 0 ≤ 2 * R := by linarith
  have hR'p : 0 < 2 * R := by linarith
  let u : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) (2 * R)) := fun n => clampLaw (hd n) hR'0 (x n)
  obtain ⟨μ', -, hμ'⟩ := (isCompact_univ :
    IsCompact (Set.univ : Set (ProbabilityMeasure (Set.Icc (0 : ℝ) (2 * R))))).exists_mapClusterPt
      (f := atTop) (u := u) (by simp)
  have hmom : ∀ k : ℕ, ∫ y, ((y : Set.Icc (0 : ℝ) (2 * R)) : ℝ) ^ k
      ∂(μ' : Measure (Set.Icc (0 : ℝ) (2 * R))) = m k := by
    intro k
    let F : Set.Icc (0 : ℝ) (2 * R) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun y => (y : ℝ) ^ k, by fun_prop⟩
    have hc := hμ'.continuousAt_comp
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).continuousAt
    -- the integrals along the sequence converge to `m k`
    have hval : ∀ n, ∫ y, F y ∂(u n : Measure (Set.Icc (0 : ℝ) (2 * R)))
        = (∑ i, (min (2 * R) (x n i)) ^ k) / d n := by
      intro n
      rw [integral_clampLaw (hd n) hR'0 (x n) F.continuous]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((Set.projIcc 0 (2 * R) hR'0 (x n i) : ℝ)) ^ k = _
      rw [Set.coe_projIcc, max_eq_right (le_min hR'0 (hx0 n i))]
    have hbound : ∀ n, k ≤ n → |(∑ i, (min (2 * R) (x n i)) ^ k) / d n - m k|
        ≤ 1 / ((n : ℝ) + 1) + (R ^ k * (1 / 2) ^ n + (1 / (2 * R)) ^ n) := by
      intro n hkn
      have hdn : (0 : ℝ) < d n := by exact_mod_cast hd n
      have ha := hxm n k (by omega)
      have hb := hxm n (k + n) (by omega)
      have hb' : (∑ i, x n i ^ (k + n)) / d n ≤ R ^ k * R ^ n + 1 := by
        have h1 := (abs_le.1 hb).2
        have h2 := hm (k + n)
        have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        rw [pow_add] at h2
        linarith
      have hdiff0 : 0 ≤ (∑ i, x n i ^ k) / d n - (∑ i, (min (2 * R) (x n i)) ^ k) / d n := by
        rw [← sub_div]
        refine div_nonneg ?_ hdn.le
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_nonneg fun i _ => (pow_sub_min_pow (hx0 n i) hR'p k n).1
      have hdiff1 : (∑ i, x n i ^ k) / d n - (∑ i, (min (2 * R) (x n i)) ^ k) / d n
          ≤ ((∑ i, x n i ^ (k + n)) / d n) / (2 * R) ^ n := by
        have hs : (∑ i, x n i ^ k) - (∑ i, (min (2 * R) (x n i)) ^ k)
            ≤ (∑ i, x n i ^ (k + n)) / (2 * R) ^ n := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_le_sum fun i _ => (pow_sub_min_pow (hx0 n i) hR'p k n).2
        calc (∑ i, x n i ^ k) / d n - (∑ i, (min (2 * R) (x n i)) ^ k) / d n
            = ((∑ i, x n i ^ k) - (∑ i, (min (2 * R) (x n i)) ^ k)) / d n := by rw [sub_div]
          _ ≤ ((∑ i, x n i ^ (k + n)) / (2 * R) ^ n) / d n := div_le_div_of_nonneg_right hs hdn.le
          _ = ((∑ i, x n i ^ (k + n)) / d n) / (2 * R) ^ n := by ring
      have hpow : (R ^ k * R ^ n + 1) / (2 * R) ^ n = R ^ k * (1 / 2) ^ n + (1 / (2 * R)) ^ n := by
        have e1 : R ^ n / (2 * R) ^ n = (1 / 2) ^ n := by
          rw [← div_pow]; congr 1; field_simp
        rw [show (R ^ k * R ^ n + 1) / (2 * R) ^ n = R ^ k * (R ^ n / (2 * R) ^ n) + 1 / (2 * R) ^ n by
          ring, e1, ← _root_.one_div_pow (2 * R) n]
      have hdiff2 : ((∑ i, x n i ^ (k + n)) / d n) / (2 * R) ^ n
          ≤ R ^ k * (1 / 2) ^ n + (1 / (2 * R)) ^ n := by
        rw [← hpow]
        exact div_le_div_of_nonneg_right hb' (by positivity)
      rw [abs_le] at ha ⊢
      constructor <;> linarith
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + (R ^ k * (1 / 2) ^ n + (1 / (2 * R)) ^ n))
        atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (R ^ k)
      have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / (2 * R))
        (by rw [div_lt_one hR'p]; linarith)
      simpa using h1.add (h2.add h3)
    have ht : Tendsto (fun n => ∫ y, F y ∂(u n : Measure (Set.Icc (0 : ℝ) (2 * R)))) atTop
        (𝓝 (m k)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg)
        (eventually_atTop.2 ⟨k, fun n hn => ?_⟩) hlim
      rw [Real.dist_eq, hval n]
      exact hbound n hn
    have hc' : ClusterPt (∫ y, F y ∂(μ' : Measure (Set.Icc (0 : ℝ) (2 * R))))
        (map (fun n => ∫ y, F y ∂(u n : Measure (Set.Icc (0 : ℝ) (2 * R)))) atTop) := hc
    have heq := eq_of_nhds_neBot (ClusterPt.mono hc' ht)
    rw [← heq]
    rfl
  refine ⟨(μ' : Measure (Set.Icc (0 : ℝ) (2 * R))).map Subtype.val,
    inferInstance, ?_, fun k => ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe measurableSet_Iio]
    have : (Subtype.val ⁻¹' Set.Iio 0 : Set (Set.Icc (0 : ℝ) (2 * R))) = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
      exact y.2.1
    rw [this, measure_empty]
  · rw [integral_map measurable_subtype_coe.aemeasurable (continuous_pow k).aestronglyMeasurable]
    exact hmom k

/-! ## 2. Auxiliary family -/

/-- the permutation matrix `P i j = [j = σ i]` -/
def permM {d : ℕ} (σ : Equiv.Perm (Fin d)) : Mat d := Matrix.of fun i j => if j = σ i then 1 else 0

theorem permM_ct_mul {d : ℕ} (σ : Equiv.Perm (Fin d)) : (permM σ)ᴴ * permM σ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permM, Matrix.of_apply, Matrix.one_apply]
  rw [← Equiv.sum_comp σ.symm]
  simp only [Equiv.apply_symm_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem permM_mul_ct {d : ℕ} (σ : Equiv.Perm (Fin d)) : permM σ * (permM σ)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permM, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, σ.injective.eq_iff, Ne.symm h]

/-- the cyclic shift matrix `P i j = [j = i + 1]` -/
def shift (d : ℕ) : Mat d := permM (finRotate d)

theorem shift_ct_mul (d : ℕ) : (shift d)ᴴ * shift d = 1 := permM_ct_mul _

theorem shift_mul_ct (d : ℕ) : shift d * (shift d)ᴴ = 1 := permM_mul_ct _

theorem shift_diag {d : ℕ} (hd : 2 ≤ d) (i : Fin d) : shift d i i = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  simp only [shift, permM, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
  rw [finRotate_apply]
  intro h
  have h1 : (1 : Fin (m + 2)) = 0 := by
    have := congrArg (fun x => x - i) h
    simpa using this.symm
  exact absurd h1 (by simp)

theorem sum_neg_one_pow (N : ℕ) : ∑ i : Fin (2 * N), (-1 : ℝ) ^ (i : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      pow_succ, pow_mul]
    simp

/-- the auxiliary measurement operator `B = diag(√(1 − g + w (−1)^i))` -/
def auxB (d : ℕ) (g w : ℝ) : Mat d :=
  Matrix.diagonal fun i => ((Real.sqrt (1 - g + w * (-1) ^ (i : ℕ)) : ℝ) : ℂ)

/-- the auxiliary noise operator `K = √g · shift` -/
def auxK (d : ℕ) (g : ℝ) : Unit → Mat d := fun _ => ((Real.sqrt g : ℝ) : ℂ) • shift d

theorem neg_one_pow_sq (i : ℕ) : ((-1 : ℝ) ^ i) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; simp

theorem bsq_nonneg {g w : ℝ} (_hg0 : 0 ≤ g) (hw0 : 0 ≤ w) (hgw : g + w ≤ 1) (i : ℕ) :
    0 ≤ 1 - g + w * (-1) ^ i := by
  rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] <;> linarith

theorem auxB_herm (d : ℕ) (g w : ℝ) : (auxB d g w).IsHermitian := by
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  ext i
  simp [Complex.conj_ofReal]

theorem auxB_mul_self {d : ℕ} {g w : ℝ} (hg0 : 0 ≤ g) (hw0 : 0 ≤ w) (hgw : g + w ≤ 1) :
    auxB d g w * auxB d g w = Matrix.diagonal fun i : Fin d => (((1 - g + w * (-1) ^ (i : ℕ)) : ℝ) : ℂ) := by
  rw [auxB, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (bsq_nonneg hg0 hw0 hgw i)]

theorem auxK_Lst (d : ℕ) {g : ℝ} (hg0 : 0 ≤ g) : Lst (auxK d g) = g • (1 : Mat d) := by
  simp only [Lst, auxK, Finset.univ_unique, Finset.sum_singleton, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, shift_ct_mul, smul_smul]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hg0, Complex.coe_smul]

theorem auxK_Lfw (d : ℕ) {g : ℝ} (hg0 : 0 ≤ g) : NoisyStatement.Lfw (auxK d g) = g • (1 : Mat d) := by
  simp only [NoisyStatement.Lfw, auxK, Finset.univ_unique, Finset.sum_singleton, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, shift_mul_ct, smul_smul]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hg0, Complex.coe_smul]

theorem aux_L {d : ℕ} {g w : ℝ} (hg0 : 0 ≤ g) (hw0 : 0 ≤ w) (hgw : g + w ≤ 1) :
    Lst (kraus (auxB d g w) (auxK d g))
      = Matrix.diagonal fun i : Fin d => (((1 + w * (-1) ^ (i : ℕ)) : ℝ) : ℂ) := by
  rw [Rates.Lst_kraus (auxB_herm d g w), auxB_mul_self hg0 hw0 hgw, auxK_Lst d hg0]
  ext i j
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h]


theorem abs_sqrt_sub_one_le {y : ℝ} (hy : 0 ≤ y) : |Real.sqrt y - 1| ≤ |y - 1| := by
  have hs := Real.sqrt_nonneg y
  have h2 : (Real.sqrt y - 1) * (Real.sqrt y + 1) = y - 1 := by
    rw [show (Real.sqrt y - 1) * (Real.sqrt y + 1) = Real.sqrt y ^ 2 - 1 by ring, Real.sq_sqrt hy]
  rw [← h2, abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt y + 1)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)

theorem auxB_entry_bound {g w : ℝ} (hg0 : 0 ≤ g) (hw0 : 0 ≤ w) (hgw : g + w ≤ 1) (i : ℕ) :
    |Real.sqrt (1 - g + w * (-1) ^ i) - 1| ≤ g + w := by
  refine (abs_sqrt_sub_one_le (bsq_nonneg hg0 hw0 hgw i)).trans ?_
  rw [abs_le]
  rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] <;> constructor <;> linarith

theorem aux_NF {d : ℕ} (hd : 2 ≤ d) (hev : ∃ N, d = 2 * N) {g w : ℝ} (hg0 : 0 ≤ g) (hw0 : 0 ≤ w)
    (hgw : g + w ≤ 1) : NF (auxB d g w) (auxK d g) (g + w) g := by
  obtain ⟨N, rfl⟩ := hev
  refine ⟨auxB_herm _ g w, fun u => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [auxK]
    rw [Matrix.mul_smul, Matrix.trace_smul]
    have : (auxB (2 * N) g w * shift (2 * N)).trace = 0 := by
      simp [Matrix.trace, auxB, Matrix.diagonal_mul, shift_diag hd]
    rw [this, smul_zero]
  · rw [aux_L hg0 hw0 hgw, Matrix.trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_neg_one_pow]
    simp
  · have e : auxB (2 * N) g w - 1 + (g + w) • (1 : Mat (2 * N))
        = Matrix.diagonal fun i : Fin (2 * N) =>
          (((Real.sqrt (1 - g + w * (-1) ^ (i : ℕ)) - 1 + (g + w)) : ℝ) : ℂ) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [auxB]
      · simp [auxB, h]
    rw [e, Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.zero_le_real]
    have := (abs_le.1 (auxB_entry_bound hg0 hw0 hgw (i : ℕ))).1
    linarith
  · have e : (g + w) • (1 : Mat (2 * N)) - (auxB (2 * N) g w - 1)
        = Matrix.diagonal fun i : Fin (2 * N) =>
          ((((g + w) - (Real.sqrt (1 - g + w * (-1) ^ (i : ℕ)) - 1)) : ℝ) : ℂ) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [auxB]
      · simp [auxB, h]
    rw [e, Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.zero_le_real]
    have := (abs_le.1 (auxB_entry_bound hg0 hw0 hgw (i : ℕ))).2
    linarith
  · change (g • (1 : Mat (2 * N)) - Lst (auxK (2 * N) g)).PosSemidef
    rw [auxK_Lst _ hg0, sub_self]
    exact Matrix.PosSemidef.zero
  · change (g • (1 : Mat (2 * N)) - Lfw (auxK (2 * N) g)).PosSemidef
    rw [auxK_Lfw _ hg0, sub_self]
    exact Matrix.PosSemidef.zero

theorem aux_vRate {d : ℕ} {g w : ℝ} (hg0 : 0 ≤ g) (hw0 : 0 ≤ w) (hgw : g + w ≤ 1) :
    vRate (kraus (auxB d g w) (auxK d g)) = (d : ℝ) ^ 2 * w ^ 2 / ((d : ℝ) ^ 2 - 1) := by
  unfold vRate
  rw [aux_L hg0 hw0 hgw]
  have e : (Matrix.diagonal fun i : Fin d => (((1 + w * (-1) ^ (i : ℕ)) : ℝ) : ℂ)) - 1
      = Matrix.diagonal fun i : Fin d => (((w * (-1) ^ (i : ℕ)) : ℝ) : ℂ) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [e, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  have e2 : ∀ i : Fin d, ((((w * (-1) ^ (i : ℕ)) : ℝ) : ℂ) * (((w * (-1) ^ (i : ℕ)) : ℝ) : ℂ)).re
      = w ^ 2 := by
    intro i
    rw [← Complex.ofReal_mul, Complex.ofReal_re, ← sq, mul_pow, neg_one_pow_sq, mul_one]
  simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem aux_gRate {d : ℕ} (hd : 2 ≤ d) (hev : ∃ N, d = 2 * N) {g w : ℝ} (hg0 : 0 ≤ g) (hw0 : 0 ≤ w)
    (hgw : g + w ≤ 1) : gRate (kraus (auxB d g w) (auxK d g)) = g - g ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [Rates.gRate_eq (aux_NF hd hev hg0 hw0 hgw) (by omega)]
  have hKK : ∀ u u' : Unit, (auxK d g u)ᴴ * auxK d g u' = g • (1 : Mat d) := by
    intro u u'
    have := auxK_Lst d hg0
    simpa [Lst] using this
  have htr : (g • (1 : Mat d)).trace = ((g * d : ℝ) : ℂ) := by
    rw [Matrix.trace_smul, Matrix.trace_one, Complex.real_smul, Fintype.card_fin]; push_cast; ring
  have h1 : Rates.eta1 (auxK d g) = g := by
    unfold Rates.eta1
    rw [auxK_Lst d hg0, htr, Complex.ofReal_re]
    field_simp
  have h2 : NoisyStatement.purity (auxK d g) = g ^ 2 := by
    unfold NoisyStatement.purity
    simp only [hKK, Finset.univ_unique, Finset.sum_singleton, htr, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    field_simp
  rw [h1, h2]
  ring

/-- the auxiliary family for rates `(τ, l)` with `τ + l > 0`: `d = 2N`, `N = n + N₀`, `v = τ/N`, `γ = l/N`,
`t = N` -/
theorem aux_family_pos (τ l : ℝ) (hτ : 0 ≤ τ) (hl : 0 ≤ l) (hpos : 0 < τ + l) :
    ∃ (d : ℕ → ℕ) (B : ∀ n, Mat (d n)) (K : ∀ n, Unit → Mat (d n)) (ε η : ℕ → ℝ) (t : ℕ → ℕ),
      (∀ n, 2 ≤ d n) ∧ (∀ n, NF (B n) (K n) (ε n) (η n)) ∧
      Tendsto (fun n => (d n : ℝ)) atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
      (∀ n, 0 < vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n))) ∧
      Tendsto (fun n => (ε n ^ 3 + ε n * η n + η n ^ 2)
        / (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))) atTop (𝓝 0) ∧
      (∀ n, vRate (kraus (B n) (K n)) * t n = τ) ∧ (∀ n, gRate (kraus (B n) (K n)) * t n = l) := by
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, 4 * (τ + l) + 1 ≤ N₀ := ⟨⌈4 * (τ + l) + 1⌉₊, Nat.le_ceil _⟩
  set N : ℕ → ℕ := fun n => n + N₀ with hN
  have hNge : ∀ n, 4 * (τ + l) + 1 ≤ (N n : ℝ) := by
    intro n
    have : (N₀ : ℝ) ≤ (N n : ℝ) := by exact_mod_cast (by omega : N₀ ≤ n + N₀)
    linarith
  have hNpos : ∀ n, (0 : ℝ) < N n := fun n => by linarith [hNge n]
  set v₀ : ℕ → ℝ := fun n => τ / (N n : ℝ) with hv₀
  set γ₀ : ℕ → ℝ := fun n => l / (N n : ℝ) with hγ₀
  set g : ℕ → ℝ := fun n => (1 - Real.sqrt (1 - 4 * γ₀ n)) / 2 with hg_def
  set D : ℕ → ℕ := fun n => 2 * N n with hD_def
  set w : ℕ → ℝ := fun n => Real.sqrt (v₀ n * (((D n : ℝ)) ^ 2 - 1) / ((D n : ℝ)) ^ 2) with hw_def
  have hv0 : ∀ n, 0 ≤ v₀ n ∧ v₀ n ≤ 1 / 4 := by
    intro n
    refine ⟨div_nonneg hτ (hNpos n).le, ?_⟩
    rw [div_le_iff₀ (hNpos n)]; linarith [hNge n]
  have hγ0 : ∀ n, 0 ≤ γ₀ n ∧ γ₀ n ≤ 1 / 4 := by
    intro n
    refine ⟨div_nonneg hl (hNpos n).le, ?_⟩
    rw [div_le_iff₀ (hNpos n)]; linarith [hNge n]
  have hg : ∀ n, 0 ≤ g n ∧ g n ≤ 2 * γ₀ n ∧ g n - g n ^ 2 = γ₀ n := by
    intro n
    obtain ⟨h0, h1⟩ := hγ0 n
    have hy0 : 0 ≤ 1 - 4 * γ₀ n := by linarith
    have hs2 : Real.sqrt (1 - 4 * γ₀ n) ^ 2 = 1 - 4 * γ₀ n := Real.sq_sqrt hy0
    have hs1 : Real.sqrt (1 - 4 * γ₀ n) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    have hs3 : 1 - 4 * γ₀ n ≤ Real.sqrt (1 - 4 * γ₀ n) := by
      rw [Real.le_sqrt hy0 hy0]; nlinarith
    refine ⟨by simp only [hg_def]; linarith, by simp only [hg_def]; linarith, ?_⟩
    simp only [hg_def]
    linear_combination (-1 / 4 : ℝ) * hs2
  have hD : ∀ n, 2 ≤ D n := fun n => by
    have : 1 ≤ N n := by
      have := hNpos n
      exact_mod_cast (show (1 : ℝ) ≤ N n by linarith [hNge n])
    simp only [hD_def]; omega
  have hDev : ∀ n, ∃ M, D n = 2 * M := fun n => ⟨N n, rfl⟩
  have hw : ∀ n, 0 ≤ w n ∧ w n ^ 2 ≤ v₀ n ∧ ((D n : ℝ)) ^ 2 * w n ^ 2 / (((D n : ℝ)) ^ 2 - 1) = v₀ n
      ∧ w n ≤ Real.sqrt (v₀ n) := by
    intro n
    have hD2 : (4 : ℝ) ≤ ((D n : ℝ)) ^ 2 := by
      have : (2 : ℝ) ≤ D n := by exact_mod_cast hD n
      nlinarith
    have hfrac0 : 0 ≤ (((D n : ℝ)) ^ 2 - 1) / ((D n : ℝ)) ^ 2 := by
      apply div_nonneg <;> linarith
    have hfrac1 : (((D n : ℝ)) ^ 2 - 1) / ((D n : ℝ)) ^ 2 ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hu0 : 0 ≤ v₀ n * (((D n : ℝ)) ^ 2 - 1) / ((D n : ℝ)) ^ 2 := by
      rw [mul_div_assoc]; exact mul_nonneg (hv0 n).1 hfrac0
    have hu1 : v₀ n * (((D n : ℝ)) ^ 2 - 1) / ((D n : ℝ)) ^ 2 ≤ v₀ n := by
      rw [mul_div_assoc]; exact mul_le_of_le_one_right (hv0 n).1 hfrac1
    have hw2 : w n ^ 2 = v₀ n * (((D n : ℝ)) ^ 2 - 1) / ((D n : ℝ)) ^ 2 := Real.sq_sqrt hu0
    refine ⟨Real.sqrt_nonneg _, by rw [hw2]; exact hu1, ?_, Real.sqrt_le_sqrt hu1⟩
    have hD0 : ((D n : ℝ)) ≠ 0 := by
      have : (2 : ℝ) ≤ D n := by exact_mod_cast hD n
      linarith
    have hD21 : ((D n : ℝ)) ^ 2 - 1 ≠ 0 := by linarith
    rw [hw2]
    field_simp
  have hgw : ∀ n, g n + w n ≤ 1 := by
    intro n
    have h1 := (hg n).2.1
    have h2 := (hγ0 n).2
    have h3 := (hw n).2.1
    have h4 := (hv0 n).2
    have h5 := (hw n).1
    nlinarith
  have hvR : ∀ n, vRate (kraus (auxB (D n) (g n) (w n)) (auxK (D n) (g n))) = v₀ n := fun n => by
    rw [aux_vRate (hg n).1 (hw n).1 (hgw n)]; exact (hw n).2.2.1
  have hgR : ∀ n, gRate (kraus (auxB (D n) (g n) (w n)) (auxK (D n) (g n))) = γ₀ n := fun n => by
    rw [aux_gRate (hD n) (hDev n) (hg n).1 (hw n).1 (hgw n)]; exact (hg n).2.2
  have hS : ∀ n, 0 < v₀ n + γ₀ n := fun n => by
    simp only [hv₀, hγ₀]; rw [← add_div]; exact div_pos hpos (hNpos n)
  -- limits
  have hv0lim : Tendsto v₀ atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat τ).comp (tendsto_add_atTop_nat N₀)
  have hγ0lim : Tendsto γ₀ atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat l).comp (tendsto_add_atTop_nat N₀)
  have hglim : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hg n).1) (fun n => (hg n).2.1) ?_
    simpa using hγ0lim.const_mul 2
  have hwlim : Tendsto w atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hw n).1) (fun n => (hw n).2.2.2) ?_
    have := (Real.continuous_sqrt.tendsto 0).comp hv0lim
    rw [Real.sqrt_zero] at this
    exact this
  have hεlim : Tendsto (fun n => g n + w n) atTop (𝓝 0) := by simpa using hglim.add hwlim
  refine ⟨D, fun n => auxB (D n) (g n) (w n), fun n => auxK (D n) (g n), fun n => g n + w n, g, N, hD,
    fun n => aux_NF (hD n) (hDev n) (hg n).1 (hw n).1 (hgw n), ?_, hεlim, hglim, ?_, ?_, ?_, ?_⟩
  · refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast (show n ≤ D n by simp only [hD_def, hN]; omega)
  · intro n
    rw [hvR, hgR]; exact hS n
  · simp only [hvR, hgR]
    have hbound : ∀ n, ((g n + w n) ^ 3 + (g n + w n) * g n + g n ^ 2) / (v₀ n + γ₀ n)
        ≤ 6 * (g n + w n) + 4 * (v₀ n + γ₀ n) := by
      intro n
      obtain ⟨hg0, hg1, -⟩ := hg n
      obtain ⟨hw0, hw1, -, -⟩ := hw n
      obtain ⟨hγa, hγb⟩ := hγ0 n
      obtain ⟨hva, -⟩ := hv0 n
      have hSn := hS n
      have hgsq : g n ^ 2 ≤ γ₀ n := by nlinarith
      have hesq : (g n + w n) ^ 2 ≤ 4 * (v₀ n + γ₀ n) := by nlinarith
      have he0 : 0 ≤ g n + w n := by linarith
      have hcube : (g n + w n) ^ 3 ≤ 4 * (v₀ n + γ₀ n) * (g n + w n) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right hesq he0
      have heg : (g n + w n) * g n ≤ 2 * (v₀ n + γ₀ n) * (g n + w n) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) he0
      have hgg : g n ^ 2 ≤ 4 * (v₀ n + γ₀ n) ^ 2 := by nlinarith
      rw [div_le_iff₀ hSn]
      nlinarith
    refine squeeze_zero (fun n => div_nonneg ?_ (hS n).le) hbound ?_
    · have := (hg n).1; have := (hw n).1; positivity
    · simpa using (hεlim.const_mul 6).add ((hv0lim.add hγ0lim).const_mul 4)
  · intro n
    rw [hvR]; simp only [hv₀]; field_simp [(hNpos n).ne']
  · intro n
    rw [hgR]; simp only [hγ₀]; field_simp [(hNpos n).ne']

theorem aux_family (τ l : ℝ) (hτ : 0 ≤ τ) (hl : 0 ≤ l) :
    ∃ (d : ℕ → ℕ) (B : ∀ n, Mat (d n)) (K : ∀ n, Unit → Mat (d n)) (ε η : ℕ → ℝ) (t : ℕ → ℕ),
      (∀ n, 2 ≤ d n) ∧ (∀ n, NF (B n) (K n) (ε n) (η n)) ∧
      Tendsto (fun n => (d n : ℝ)) atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
      (∀ n, 0 < vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n))) ∧
      Tendsto (fun n => (ε n ^ 3 + ε n * η n + η n ^ 2)
        / (vRate (kraus (B n) (K n)) + gRate (kraus (B n) (K n)))) atTop (𝓝 0) ∧
      (∀ n, vRate (kraus (B n) (K n)) * t n = τ) ∧ (∀ n, gRate (kraus (B n) (K n)) * t n = l) := by
  by_cases hpos : 0 < τ + l
  · exact aux_family_pos τ l hτ hl hpos
  · have hτ0 : τ = 0 := by linarith
    have hl0 : l = 0 := by linarith
    obtain ⟨d, B, K, ε, η, -, h1, h2, h3, h4, h5, h6, h7, -, -⟩ :=
      aux_family_pos 1 0 zero_le_one le_rfl (by norm_num)
    exact ⟨d, B, K, ε, η, fun _ => 0, h1, h2, h3, h4, h5, h6, h7, fun n => by simp [hτ0],
      fun n => by simp [hl0]⟩

/-! ## 3. Realisations -/

theorem lists_of_theoremA (hA : TheoremA_a) (m : ℝ → ℝ → ℕ → ℝ → ℝ)
    (hm : ∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l)) (τ l : ℝ) (hτ : 0 ≤ τ) (hl : 0 ≤ l) (n : ℕ) :
    ∃ (d : ℕ) (_ : 0 < d) (x : Fin d → ℝ), (∀ i, 0 ≤ x i) ∧
      ∀ k ≤ 2 * n, |(∑ i, x i ^ k) / d - m τ l k 1| ≤ 1 / (n + 1) := by
  obtain ⟨d, B, K, ε, η, t, hd, hNF, hdt, hε, hη, hpos, hH, hvt, hgt⟩ := aux_family τ l hτ hl
  set δ' : ℝ := 1 / (((n : ℝ) + 1) ^ 2 * (2 * n + 1)) with hδ'
  have hδ'pos : 0 < δ' := by positivity
  have hev : ∀ᶠ j in atTop, ∀ k ∈ Finset.Icc 2 (2 * n), ∀ s : ℕ,
      (vRate (kraus (B j) (K j)) + gRate (kraus (B j) (K j))) * s ≤ τ + l →
      ∫ V, (mt k (chain (kraus (B j) (K j)) s 1 V)
          - m (vRate (kraus (B j) (K j)) * s) (gRate (kraus (B j) (K j)) * s) k 1) ^ 2
        ∂(pathMeasure s) ≤ δ' :=
    (Filter.eventually_all_finset _).2 fun k hk =>
      hA (τ + l) (by linarith) k (Finset.mem_Icc.1 hk).1 m hm d (fun _ => Unit) B K ε η hd hNF hdt hε hη
        hpos hH δ' hδ'pos
  obtain ⟨j, hj⟩ := hev.exists
  have hcond : (vRate (kraus (B j) (K j)) + gRate (kraus (B j) (K j))) * t j ≤ τ + l := by
    rw [add_mul, hvt, hgt]
  have hk : ∀ k ∈ Finset.Icc 2 (2 * n),
      ∫ V, (mt k (chain (kraus (B j) (K j)) (t j) 1 V) - m τ l k 1) ^ 2 ∂(pathMeasure (t j)) ≤ δ' := by
    intro k hk'
    have := hj k hk' (t j) hcond
    rwa [hvt j, hgt j] at this
  have hint : ∀ k, 1 ≤ k → Integrable (fun V => (mt k (chain (kraus (B j) (K j)) (t j) 1 V)
      - m τ l k 1) ^ 2) (pathMeasure (t j)) := by
    intro k hk1
    refine integrable_chain_of_bdd (kraus (B j) (K j)) (f := fun Y => (mt k Y - m τ l k 1) ^ 2)
      (((measurable_mt k).sub_const _).pow_const 2) (C := ((d j : ℝ) ^ (k - 1) + |m τ l k 1|) ^ 2)
      (fun Y hY => ?_) Matrix.PosSemidef.one (t j)
    have h1 := abs_mt_le hY hk1
    rw [abs_pow]
    have h2 : |mt k Y - m τ l k 1| ≤ (d j : ℝ) ^ (k - 1) + |m τ l k 1| :=
      (abs_sub _ _).trans (by linarith)
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hgint : Integrable (fun V => ∑ k ∈ Finset.Icc 2 (2 * n),
      (mt k (chain (kraus (B j) (K j)) (t j) 1 V) - m τ l k 1) ^ 2) (pathMeasure (t j)) :=
    integrable_finsetSum _ fun k hk' => hint k (by have := (Finset.mem_Icc.1 hk').1; omega)
  have hgle : ∫ V, (∑ k ∈ Finset.Icc 2 (2 * n),
      (mt k (chain (kraus (B j) (K j)) (t j) 1 V) - m τ l k 1) ^ 2) ∂(pathMeasure (t j))
        ≤ (2 * n + 1) * δ' := by
    rw [integral_finsetSum _ fun k hk' => hint k (by have := (Finset.mem_Icc.1 hk').1; omega)]
    calc ∑ k ∈ Finset.Icc 2 (2 * n), ∫ V, (mt k (chain (kraus (B j) (K j)) (t j) 1 V)
          - m τ l k 1) ^ 2 ∂(pathMeasure (t j))
        ≤ ∑ k ∈ Finset.Icc 2 (2 * n), δ' := Finset.sum_le_sum hk
      _ = ((2 * n - 1 : ℕ) : ℝ) * δ' := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2
      _ ≤ (2 * n + 1) * δ' := by
        refine mul_le_mul_of_nonneg_right ?_ hδ'pos.le
        have : ((2 * n - 1 : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        simpa using this
  have hnull := chain_trace_pos_ae_NF (hNF j) (hd j) (t j)
  rw [ae_iff] at hnull
  obtain ⟨V, hV, hgV⟩ := exists_notMem_null_le_integral hgint hnull
  have hT : 0 < (chain (kraus (B j) (K j)) (t j) 1 V).trace.re := by simpa using hV
  have hPSD : (chain (kraus (B j) (K j)) (t j) 1 V).PosSemidef :=
    NoisyStatement.chain_posSemidef _ (t j) 1 V Matrix.PosSemidef.one
  have hd0 : 0 < d j := by have := hd j; omega
  have hd0' : (0 : ℝ) < d j := by exact_mod_cast hd0
  refine ⟨d j, hd0, Lemma12.specVec (chain (kraus (B j) (K j)) (t j) 1 V), fun i => ?_, fun k hk' => ?_⟩
  · rw [Lemma12.specVec_eq hPSD.1]; exact eigNorm_nonneg hPSD i
  · have hn1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rcases k with _ | _ | k
    · simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, div_self hd0'.ne', (hm τ l hτ hl).2.1 1, sub_self, abs_zero]
      exact hn1.le
    · rw [zero_add, ← Lemma12.mt_eq_sum hPSD hT le_rfl, Lemma12.mt_one_of_pos hT,
        (hm τ l hτ hl).2.2.1 1, sub_self, abs_zero]
      exact hn1.le
    · rw [← Lemma12.mt_eq_sum hPSD hT (by omega)]
      have hmem : k + 2 ∈ Finset.Icc 2 (2 * n) := Finset.mem_Icc.2 ⟨by omega, hk'⟩
      have hsq : (mt (k + 2) (chain (kraus (B j) (K j)) (t j) 1 V) - m τ l (k + 2) 1) ^ 2
          ≤ (1 / ((n : ℝ) + 1)) ^ 2 := by
        refine (Finset.single_le_sum (f := fun k => (mt k (chain (kraus (B j) (K j)) (t j) 1 V)
          - m τ l k 1) ^ 2) (fun k _ => sq_nonneg _) hmem).trans (hgV.trans (hgle.trans ?_))
        rw [hδ']
        apply le_of_eq
        field_simp
      exact abs_le_of_sq_le_sq hsq hn1.le

/-! ## 4. Assembly -/

theorem muExists : MuExists := by
  intro m hm
  have key : ∀ τ l, 0 ≤ τ → 0 ≤ l → ∃ μ : Measure ℝ,
      IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ ∀ k : ℕ, ∫ x, x ^ k ∂μ = m τ l k 1 := by
    intro τ l hτ hl
    have hR : 1 ≤ 4 * Real.exp (τ + l) := by
      have := Real.add_one_le_exp (τ + l)
      linarith
    refine exists_measure_of_lists hR (fun k => ?_)
      (lists_of_theoremA ProofA.theoremA_a m hm τ l hτ hl)
    have hhier := hm τ l hτ hl
    refine (hhier.le_four_exp hτ hl zero_le_one (by linarith : τ * 1 ≤ τ + l) k).trans ?_
    calc (4 : ℝ) ^ (k - 1) * Real.exp (k * (τ + l)) ≤ 4 ^ k * Real.exp (k * (τ + l)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
            (Real.exp_pos _).le
      _ = (4 * Real.exp (τ + l)) ^ k := by rw [mul_pow, Real.exp_nat_mul]
  have key' : ∀ τ l : ℝ, ∃ μ : Measure ℝ, 0 ≤ τ → 0 ≤ l →
      IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ ∀ k : ℕ, ∫ x, x ^ k ∂μ = m τ l k 1 := by
    intro τ l
    by_cases h : 0 ≤ τ ∧ 0 ≤ l
    · exact (key τ l h.1 h.2).imp fun μ hμ _ _ => hμ
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose μ hμ using key'
  exact ⟨μ, hμ⟩

end MuEx

/-- **`MuExists`** (Lemma 9(5)): for every solution family of the hierarchy, laws `μ_{τ,λ}` on `[0, ∞)` with
moments `m_k(τ, λ)` exist. -/
theorem muExists : MuExists := MuEx.muExists

end NoisyA

end

#print axioms NoisyA.MuEx.exists_measure_of_lists
#print axioms NoisyA.MuEx.aux_family
#print axioms NoisyA.MuEx.lists_of_theoremA
#print axioms NoisyA.muExists

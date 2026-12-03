import RqcLean.Channel.Choi
import RqcLean.Haar.Index
import RqcLean.Haar.Weingarten.Basic
import RqcLean.Matrix.Klein
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The index bound for group twirls

For a continuous unitary representation `π : G →ₜ* U(n)` of a compact group `G` with a left-invariant probability
measure `μ` (a Haar probability measure), the twirl `groupTwirl μ π X = ∫ π(g) X π(g)† dμ` dominates the identity
channel in the completely positive order:

  `E ≥_CP id / D`,  `D = twirlDim π = dim span {π(g) : g ∈ G}`.

## Proof (rank-one domination of the Choi matrix)

The Choi matrix of `E` is the Gram integral `Γ = ∫ |v_g⟩⟨v_g| dμ`, `v_g = vec π(g)` (`choi_groupTwirl`), and the
Choi matrix of the identity is `|Ω⟩⟨Ω|`, `Ω = vec 1 = v_e`. With the resolvent `R_ε = (Γ + ε)⁻¹` (`ε > 0`):

* rank-one domination (`normSq_dotProduct_le_resolvent`, Cauchy–Schwarz in the inner product of `Γ + ε`):
  `|⟨x, w⟩|² ≤ ⟨w|R_ε|w⟩ (⟨x|Γ|x⟩ + ε ‖x‖²)`;
* invariance: `1 ⊗ π(h)` is unitary, maps `v_g` to `v_{hg}` and commutes with `Γ` (left invariance of `μ`), hence
  with `R_ε`; so `⟨v_g|R_ε|v_g⟩ = ⟨Ω|R_ε|Ω⟩` for every `g`, and averaging over `g` gives
  `⟨Ω|R_ε|Ω⟩ = tr(R_ε Γ)` (`dotProduct_resolvent_repVec`, `trace_resolvent_mul_choi_groupTwirl`);
* `re tr(R_ε Γ) = Σ λ/(λ + ε) ≤ rank Γ` (`re_trace_resolvent_mul_le_rank`), and `rank Γ ≤ D` because the range
  of `Γ` lies in `span {v_g}` (`rank_choi_groupTwirl_le`).

Letting `ε → 0` gives `|⟨x, Ω⟩|² ≤ D ⟨x|Γ|x⟩` (`normSq_dotProduct_omegaVec_le`), i.e. `|Ω⟩⟨Ω| ≤ D Γ`, which is `id ≤_CP D E` by Choi's theorem.

## Main results

* `cpLe_groupTwirl : CPLe ((twirlDim π : ℂ)⁻¹ • LinearMap.id) (groupTwirl μ π)` (the index bound);
* `posSemidef_smul_groupTwirl_sub : ((twirlDim π : ℝ) • groupTwirl μ π ρ - ρ).PosSemidef` for `ρ ⪰ 0`
  (`ρ ≤ C E ρ`), and `Drel_groupTwirl_le_log : Drel ρ (groupTwirl μ π ρ) ≤ log (twirlDim π)` for a density
  matrix `ρ ≻ 0`;
* `twirlDim_le : twirlDim π ≤ card n ^ 2`, and `cpLe_groupTwirl_of_le` (any `C ≥ twirlDim π`);
  `isCP_groupTwirl`, `choi_groupTwirl` (the Choi matrix is the Gram integral), `rank_choi_groupTwirl_le`;
* general facts used on the way: `posSemidef_mint` (an integral of positive semidefinite matrices is positive
  semidefinite), `dotProduct_mint_mulVec`, `trace_mul_vecMulVec`, `normSq_dotProduct_le_resolvent`,
  `re_trace_resolvent_mul_le_rank`;
* instances: the defining representation of `U(ι)` (`twirlι_eq_groupTwirl`, `cpLe_twirlι`), the tensor power
  `U ↦ U^{⊗k}` (`tpowRep`, `twirlK_eq_groupTwirl`), the complex conjugate and Kronecker product of representations
  (`conjRep`, `kronRep`), and the mixed tensor power `U ↦ U^{⊗p} ⊗ Ū^{⊗p'}` (`mixedRep`, `cpLe_groupTwirl_mixedRep`,
  with `C = (d^(p+p'))²`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

/-! ## Linear algebra: rank-one domination by a resolvent -/

section LinAlg

variable {N : Type*} [Fintype N] [DecidableEq N]

omit [DecidableEq N] in
/-- `tr(A |u⟩⟨w|) = w ⬝ A u`. -/
theorem trace_mul_vecMulVec (A : Matrix N N ℂ) (u w : N → ℂ) :
    (A * vecMulVec u w).trace = w ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq N] in
/-- A Hermitian matrix is positive semidefinite as soon as the real parts of its quadratic form are nonnegative. -/
theorem posSemidef_of_re_nonneg {H : Matrix N N ℂ} (hH : H.IsHermitian)
    (h : ∀ x : N → ℂ, 0 ≤ (star x ⬝ᵥ (H *ᵥ x)).re) : H.PosSemidef :=
  posSemidef_iff_dotProduct_mulVec.2 ⟨hH, fun x => Complex.le_def.2
    ⟨by simpa using h x, by simpa using (hH.im_star_dotProduct_mulVec_self x).symm⟩⟩

omit [Fintype N] in
theorem posDef_add_smul_one_of_posSemidef {Γ : Matrix N N ℂ} (hΓ : Γ.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (Γ + ε • (1 : Matrix N N ℂ)).PosDef :=
  Matrix.PosDef.posSemidef_add hΓ (Matrix.PosDef.one.smul hε)

/-- **Rank-one domination by the resolvent.** For `Γ ⪰ 0` and `ε > 0`,
`|⟨x, w⟩|² ≤ re ⟨w|(Γ + ε)⁻¹|w⟩ · (re ⟨x|Γ|x⟩ + ε re ⟨x, x⟩)`. -/
theorem normSq_dotProduct_le_resolvent {Γ : Matrix N N ℂ} (hΓ : Γ.PosSemidef) {ε : ℝ} (hε : 0 < ε)
    (w x : N → ℂ) :
    Complex.normSq (star x ⬝ᵥ w) ≤ (star w ⬝ᵥ (resolventAt Γ ε *ᵥ w)).re *
      ((star x ⬝ᵥ (Γ *ᵥ x)).re + ε * (star x ⬝ᵥ x).re) := by
  set A := Γ + ε • (1 : Matrix N N ℂ) with hAdef
  have hA : A.PosDef := posDef_add_smul_one_of_posSemidef hΓ hε
  set y := resolventAt Γ ε *ᵥ w with hy
  have hAy : A *ᵥ y = w := by
    rw [hy, mulVec_mulVec, resolventAt, ← hAdef,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit), one_mulVec]
  have hcs := hA.star_dotProduct_mulVec_mul_le x y
  simp only [hAy] at hcs
  have hre := (Complex.le_def.1 hcs).1
  have hxA : (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
    simpa using hA.isHermitian.im_star_dotProduct_mulVec_self x
  have hyw : star y ⬝ᵥ w = star (star w ⬝ᵥ y) := star_dotProduct y w
  have hyw_im : (star y ⬝ᵥ w).im = 0 := by
    rw [← hAy]; simpa using hA.isHermitian.im_star_dotProduct_mulVec_self y
  have hxAre : (star x ⬝ᵥ (A *ᵥ x)).re = (star x ⬝ᵥ (Γ *ᵥ x)).re + ε * (star x ⬝ᵥ x).re := by
    rw [hAdef, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, Complex.add_re,
      Complex.real_smul, Complex.re_ofReal_mul]
  have hlhs : (star (star x ⬝ᵥ w) * (star x ⬝ᵥ w)).re = Complex.normSq (star x ⬝ᵥ w) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [hlhs, Complex.mul_re, hxA, zero_mul, sub_zero, hxAre, hyw, Complex.star_def, Complex.conj_re] at hre
  linarith

/-- `re tr((Γ + ε)⁻¹ Γ) = Σ λ/(λ + ε) ≤ rank Γ` for `Γ ⪰ 0`, `ε > 0`. -/
theorem re_trace_resolvent_mul_le_rank {Γ : Matrix N N ℂ} (hΓ : Γ.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (resolventAt Γ ε * Γ).trace.re ≤ Γ.rank := by
  have hev := hΓ.eigenvalues_nonneg
  rw [Matrix.trace_mul_comm, res_eig hΓ.1 ε (fun k => by have := hev k; positivity),
    re_trace_mul_conj_diagonal, eig_conj_self hΓ.1, hΓ.1.rank_eq_card_non_zero_eigs,
    Fintype.card_subtype]
  calc ∑ j, ((diagonal fun i => (hΓ.1.eigenvalues i : ℂ)) j j).re * (hΓ.1.eigenvalues j + ε)⁻¹
      ≤ ∑ j, if hΓ.1.eigenvalues j ≠ 0 then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [diagonal_apply_eq, Complex.ofReal_re]
        have h0 := hev j
        split_ifs with hj
        · rw [mul_inv_le_iff₀ (by positivity)]; linarith
        · rw [not_not.1 hj, zero_mul]
    _ = _ := by rw [Finset.sum_boole]

end LinAlg

/-! ## Integrals of matrix-valued functions -/

section Mint

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]

/-- `c ⬝ (∫ F) x = ∫ c ⬝ F x` for a continuous matrix-valued `F`. -/
theorem dotProduct_mint_mulVec {F : Ω → Matrix ι ι ℂ} (hF : Continuous F) (c x : ι → ℂ) :
    c ⬝ᵥ (mint μ F *ᵥ x) = ∫ g, c ⬝ᵥ (F g *ᵥ x) ∂μ := by
  have he : ∀ i j, Continuous fun g => F g i j := fun i j => hF.matrix_elem i j
  simp only [dotProduct, mulVec, mint, Matrix.of_apply]
  rw [integral_finsetSum _ fun i _ => integrable_of_cont (by fun_prop)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_of_cont (by fun_prop)]
  simp only [integral_mul_const]

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsProbabilityMeasure μ] [Fintype ι] in
theorem conjTranspose_mint {F : Ω → Matrix ι ι ℂ} : (mint μ F)ᴴ = mint μ fun g => (F g)ᴴ := by
  ext i j
  simp only [mint, conjTranspose_apply, Matrix.of_apply]
  exact (integral_conj).symm

/-- An integral of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_mint {F : Ω → Matrix ι ι ℂ} (hF : Continuous F) (hpos : ∀ g, (F g).PosSemidef) :
    (mint μ F).PosSemidef := by
  have hH : (mint μ F).IsHermitian := by
    rw [IsHermitian, conjTranspose_mint]
    exact congrArg (mint μ) (funext fun g => (hpos g).1.eq)
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨hH, fun x => ?_⟩
  rw [dotProduct_mint_mulVec hF]
  have hreal : ∀ g, star x ⬝ᵥ (F g *ᵥ x) = (((star x ⬝ᵥ (F g *ᵥ x)).re : ℝ) : ℂ) := fun g => by
    have h := (hpos g).dotProduct_mulVec_nonneg x
    exact (Complex.ext rfl (by simpa using (Complex.le_def.1 h).2.symm))
  rw [integral_congr_ae (ae_of_all _ hreal), integral_complex_ofReal]
  exact Complex.zero_le_real.2 (integral_nonneg fun g => ((Complex.le_def.1
    ((hpos g).dotProduct_mulVec_nonneg x)).1))

end Mint

/-! ## Vectorization -/

section Vec

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `vecK` as a linear equivalence `Matrix n n ℂ ≃ₗ (n × n → ℂ)`. -/
def vecKEquiv (n : Type*) : Matrix n n ℂ ≃ₗ[ℂ] (n × n → ℂ) where
  toFun := vecK
  invFun v := Matrix.of fun a i => v (i, a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype n] [DecidableEq n] in
@[simp] theorem vecKEquiv_apply (X : Matrix n n ℂ) : vecKEquiv n X = vecK X := rfl

omit [Fintype n] in
theorem vecK_one : vecK (1 : Matrix n n ℂ) = omegaVec n := by
  funext x
  simp only [vecK, omegaVec, one_apply, eq_comm]

theorem one_kronecker_mulVec_vecK (A X : Matrix n n ℂ) :
    ((1 : Matrix n n ℂ) ⊗ₖ A) *ᵥ vecK X = vecK (A * X) := by
  funext ⟨i, a⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, vecK, Fintype.sum_prod_type, one_apply, ite_mul,
    one_mul, zero_mul, mul_apply]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

omit [Fintype n] in
theorem maxEnt_eq : maxEnt n = vecMulVec (vecK (1 : Matrix n n ℂ)) (star (vecK (1 : Matrix n n ℂ))) := by
  rw [vecK_one]; rfl

end Vec

/-! ## Group twirls -/

section GroupTwirl

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  {n : Type*} [Fintype n] [DecidableEq n]

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
theorem continuous_rep (π : G →ₜ* Matrix.unitaryGroup n ℂ) :
    Continuous fun g => (π g : Matrix n n ℂ) :=
  continuous_subtype_val.comp π.continuous

/-- The twirl `X ↦ ∫ π(g) X π(g)† dμ` of a continuous unitary representation, as an entrywise integral. -/
def groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := mint μ fun g => (π g : Matrix n n ℂ) * X * (π g : Matrix n n ℂ)ᴴ
  map_add' X Y := by
    have h := continuous_rep π
    ext i j
    simp only [mint, Matrix.of_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul]
    exact integral_add (integrable_of_cont (((h.matrix_mul continuous_const).matrix_mul
      h.matrix_conjTranspose).matrix_elem i j)) (integrable_of_cont (((h.matrix_mul continuous_const).matrix_mul
      h.matrix_conjTranspose).matrix_elem i j))
  map_smul' c X := by
    ext i j
    simp only [mint, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul,
      RingHom.id_apply]
    exact integral_const_mul c _

theorem groupTwirl_apply (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    groupTwirl μ π X = mint μ fun g => (π g : Matrix n n ℂ) * X * (π g : Matrix n n ℂ)ᴴ := rfl

/-- The dimension `dim span {π(g)}` of the linear span of a representation: the index constant. -/
def twirlDim (π : G →ₜ* Matrix.unitaryGroup n ℂ) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range fun g => (π g : Matrix n n ℂ)))

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- `dim span {π(g)} ≤ (card n)²`. -/
theorem twirlDim_le (π : G →ₜ* Matrix.unitaryGroup n ℂ) : twirlDim π ≤ Fintype.card n ^ 2 := by
  unfold twirlDim
  refine (Submodule.finrank_le _).trans ?_
  rw [Module.finrank_matrix, Module.finrank_self, sq, mul_one]

/-- The vectors `v_g = vec π(g)` whose Gram integral is the Choi matrix of the twirl. -/
abbrev repVec (π : G →ₜ* Matrix.unitaryGroup n ℂ) (g : G) : n × n → ℂ := vecK (π g : Matrix n n ℂ)

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
theorem continuous_repVecGram (π : G →ₜ* Matrix.unitaryGroup n ℂ) :
    Continuous fun g => vecMulVec (repVec π g) (star (repVec π g)) := by
  have h := continuous_rep π
  refine continuous_matrix fun x y => ?_
  simp only [vecMulVec_apply, repVec, vecK, Pi.star_apply]
  exact (h.matrix_elem _ _).mul (h.matrix_elem _ _).star

/-- The Choi matrix of the twirl is the Gram integral `∫ |v_g⟩⟨v_g| dμ`. -/
theorem choi_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) :
    choi (groupTwirl μ π) = mint μ fun g => vecMulVec (repVec π g) (star (repVec π g)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choi_apply, groupTwirl_apply, mint, Matrix.of_apply, vecMulVec_apply, repVec, vecK, Pi.star_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [mul_apply, single_apply, conjTranspose_apply, ite_and, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq, ite_mul]

theorem posSemidef_choi_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) :
    (choi (groupTwirl μ π)).PosSemidef := by
  rw [choi_groupTwirl]
  exact posSemidef_mint (continuous_repVecGram π) fun g => posSemidef_vecMulVec_self_star _

theorem isCP_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) : IsCP (groupTwirl μ π) :=
  isCP_iff_posSemidef_choi.2 (posSemidef_choi_groupTwirl μ π)

/-- The range of the Gram integral lies in `span {v_g}`, so its rank is at most `twirlDim π`. -/
theorem rank_choi_groupTwirl_le (π : G →ₜ* Matrix.unitaryGroup n ℂ) :
    (choi (groupTwirl μ π)).rank ≤ twirlDim π := by
  set S := Submodule.span ℂ (Set.range (repVec π)) with hS
  have hSdim : Module.finrank ℂ S = twirlDim π := by
    have : S = (Submodule.span ℂ (Set.range fun g => (π g : Matrix n n ℂ))).map (vecKEquiv n).toLinearMap := by
      rw [hS, Submodule.map_span, ← Set.range_comp]; rfl
    rw [this, LinearEquiv.finrank_map_eq]; rfl
  rw [← hSdim, Matrix.rank]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨x, rfl⟩
  by_contra hx
  obtain ⟨f, hf, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  set c : n × n → ℂ := fun i => f fun j => if i = j then 1 else 0
  have hfc : ∀ y, f y = c ⬝ᵥ y := fun y => by
    rw [LinearMap.pi_apply_eq_sum_univ f y, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have hv : ∀ g, c ⬝ᵥ repVec π g = 0 := fun g => by
    rw [← hfc]
    have : f (repVec π g) ∈ S.map f := Submodule.mem_map_of_mem (Submodule.subset_span ⟨g, rfl⟩)
    rwa [hfS, Submodule.mem_bot] at this
  apply hf
  rw [hfc, Matrix.mulVecLin_apply, choi_groupTwirl, dotProduct_mint_mulVec (continuous_repVecGram π)]
  simp only [vecMulVec_mulVec, dotProduct_smul, hv, smul_zero, integral_zero]

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- If `twirlDim π = 0`, the index type is empty: every matrix vanishes. -/
theorem eq_zero_of_twirlDim_eq_zero {π : G →ₜ* Matrix.unitaryGroup n ℂ} (hD : twirlDim π = 0)
    (X : Matrix n n ℂ) : X = 0 := by
  have h1 : (1 : Matrix n n ℂ) ∈ Submodule.span ℂ (Set.range fun g => (π g : Matrix n n ℂ)) :=
    Submodule.subset_span ⟨1, by simp⟩
  rw [twirlDim, Submodule.finrank_eq_zero] at hD
  rw [hD, Submodule.mem_bot] at h1
  rw [← Matrix.mul_one X, h1, Matrix.mul_zero]

/-! ### Invariance of the Gram integral -/

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- The translation `1 ⊗ π(h)` on vectorized matrices: `vec X ↦ vec (π(h) X)`. -/
abbrev repShift (π : G →ₜ* Matrix.unitaryGroup n ℂ) (h : G) : Matrix (n × n) (n × n) ℂ :=
  (1 : Matrix n n ℂ) ⊗ₖ (π h : Matrix n n ℂ)

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G] in
theorem repShift_mulVec_repVec (π : G →ₜ* Matrix.unitaryGroup n ℂ) (h g : G) :
    repShift π h *ᵥ repVec π g = repVec π (h * g) := by
  rw [repShift, repVec, one_kronecker_mulVec_vecK, repVec, map_mul]
  rfl

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G] in
theorem repShift_mulVec_omegaVec (π : G →ₜ* Matrix.unitaryGroup n ℂ) (h : G) :
    repShift π h *ᵥ omegaVec n = repVec π h := by
  rw [← vecK_one, repShift, one_kronecker_mulVec_vecK, Matrix.mul_one]

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G] in
theorem repShift_mul_conjTranspose (π : G →ₜ* Matrix.unitaryGroup n ℂ) (h : G) :
    repShift π h * (repShift π h)ᴴ = 1 := by
  rw [repShift, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
    mul_conjTranspose_self_of_mem_unitaryGroup (π h).2, one_kronecker_one]

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G] in
theorem conjTranspose_mul_repShift (π : G →ₜ* Matrix.unitaryGroup n ℂ) (h : G) :
    (repShift π h)ᴴ * repShift π h = 1 := by
  rw [repShift, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
    conjTranspose_mul_self_of_mem_unitaryGroup (π h).2, one_kronecker_one]

/-- Left invariance of `μ`: the Gram integral is invariant under the translations `1 ⊗ π(h)`. -/
theorem repShift_conj_choi_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) (h : G) :
    repShift π h * choi (groupTwirl μ π) * (repShift π h)ᴴ = choi (groupTwirl μ π) := by
  rw [choi_groupTwirl]
  exact integral_conj_invariant_of_integrable _
    (fun a b => integrable_of_cont ((continuous_repVecGram π).matrix_elem a b)) _ h fun g => by
      rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, repShift_mulVec_repVec]

/-- `⟨v_g|(Γ + ε)⁻¹|v_g⟩ = ⟨Ω|(Γ + ε)⁻¹|Ω⟩` for every `g`, `Γ` the Gram integral. -/
theorem dotProduct_resolvent_repVec (π : G →ₜ* Matrix.unitaryGroup n ℂ) {ε : ℝ} (hε : 0 < ε) (g : G) :
    star (repVec π g) ⬝ᵥ (resolventAt (choi (groupTwirl μ π)) ε *ᵥ repVec π g)
      = star (omegaVec n) ⬝ᵥ (resolventAt (choi (groupTwirl μ π)) ε *ᵥ omegaVec n) := by
  set Γ := choi (groupTwirl μ π) with hΓdef
  set L := repShift π g with hL
  set A := Γ + ε • (1 : Matrix (n × n) (n × n) ℂ) with hAdef
  set R := resolventAt Γ ε with hR
  have hA : A.PosDef := posDef_add_smul_one_of_posSemidef (posSemidef_choi_groupTwirl μ π) hε
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  have hAR : A * R = 1 := Matrix.mul_nonsing_inv A hdet
  have hRA : R * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hLΓ : L * Γ = Γ * L := by
    calc L * Γ = L * Γ * (Lᴴ * L) := by rw [conjTranspose_mul_repShift, Matrix.mul_one]
      _ = (L * Γ * Lᴴ) * L := by simp only [Matrix.mul_assoc]
      _ = Γ * L := by rw [repShift_conj_choi_groupTwirl]
  have hLA : L * A = A * L := by
    rw [hAdef, Matrix.mul_add, Matrix.add_mul, hLΓ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hRL : R * L = L * R := by
    calc R * L = R * L * (A * R) := by rw [hAR, Matrix.mul_one]
      _ = R * (L * A) * R := by simp only [Matrix.mul_assoc]
      _ = R * (A * L) * R := by rw [hLA]
      _ = (R * A) * L * R := by simp only [Matrix.mul_assoc]
      _ = L * R := by rw [hRA, Matrix.one_mul]
  rw [← repShift_mulVec_omegaVec, ← hL, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, hRL, ← Matrix.mul_assoc, conjTranspose_mul_repShift, Matrix.one_mul]

/-- `⟨Ω|(Γ + ε)⁻¹|Ω⟩ = tr((Γ + ε)⁻¹ Γ)`: average the invariant function `g ↦ ⟨v_g|(Γ + ε)⁻¹|v_g⟩`. -/
theorem trace_resolvent_mul_choi_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) {ε : ℝ} (hε : 0 < ε) :
    (resolventAt (choi (groupTwirl μ π)) ε * choi (groupTwirl μ π)).trace
      = star (omegaVec n) ⬝ᵥ (resolventAt (choi (groupTwirl μ π)) ε *ᵥ omegaVec n) := by
  set R := resolventAt (choi (groupTwirl μ π)) ε with hR
  have hc := continuous_repVecGram π
  calc (R * choi (groupTwirl μ π)).trace
      = (R * mint μ fun g => vecMulVec (repVec π g) (star (repVec π g))).trace := by rw [choi_groupTwirl]
    _ = ∫ g, star (repVec π g) ⬝ᵥ (R *ᵥ repVec π g) ∂μ := by
        rw [mint_mul_left R hc, trace_mint (continuous_const.matrix_mul hc)]
        simp only [trace_mul_vecMulVec]
    _ = ∫ _g, star (omegaVec n) ⬝ᵥ (R *ᵥ omegaVec n) ∂μ := by
        simp only [hR, dotProduct_resolvent_repVec μ π hε]
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-- **Rank-one domination of the Choi matrix of the identity**: `|⟨x, Ω⟩|² ≤ D ⟨x|Γ|x⟩` with
`Γ = choi (groupTwirl μ π)` and `D = twirlDim π`. -/
theorem normSq_dotProduct_omegaVec_le (π : G →ₜ* Matrix.unitaryGroup n ℂ) (x : n × n → ℂ) :
    Complex.normSq (star x ⬝ᵥ omegaVec n)
      ≤ (twirlDim π : ℝ) * (star x ⬝ᵥ (choi (groupTwirl μ π) *ᵥ x)).re := by
  set Γ := choi (groupTwirl μ π) with hΓdef
  have hΓ : Γ.PosSemidef := posSemidef_choi_groupTwirl μ π
  set D : ℝ := (twirlDim π : ℝ)
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hxΓ : 0 ≤ (star x ⬝ᵥ (Γ *ᵥ x)).re := by simpa using hΓ.re_dotProduct_nonneg x
  have hxx : 0 ≤ (star x ⬝ᵥ x).re := (Complex.le_def.1 (dotProduct_star_self_nonneg x)).1
  have key : ∀ ε : ℝ, 0 < ε → Complex.normSq (star x ⬝ᵥ omegaVec n)
      ≤ D * ((star x ⬝ᵥ (Γ *ᵥ x)).re + ε * (star x ⬝ᵥ x).re) := fun ε hε => by
    have h1 := normSq_dotProduct_le_resolvent hΓ hε (omegaVec n) x
    have hq0 : 0 ≤ (star (omegaVec n) ⬝ᵥ (resolventAt Γ ε *ᵥ omegaVec n)).re := by
      unfold resolventAt
      simpa using (posDef_add_smul_one_of_posSemidef hΓ hε).inv.posSemidef.re_dotProduct_nonneg (omegaVec n)
    have hqD : (star (omegaVec n) ⬝ᵥ (resolventAt Γ ε *ᵥ omegaVec n)).re ≤ D := by
      rw [← trace_resolvent_mul_choi_groupTwirl μ π hε]
      exact (re_trace_resolvent_mul_le_rank hΓ hε).trans (Nat.cast_le.2 (rank_choi_groupTwirl_le μ π))
    exact h1.trans (mul_le_mul_of_nonneg_right hqD (by positivity))
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set t := D * (star x ⬝ᵥ x).re
  have ht : 0 ≤ t := mul_nonneg hD0 hxx
  have hε : 0 < δ / (t + 1) := by positivity
  have hεt : δ / (t + 1) * t ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  calc Complex.normSq (star x ⬝ᵥ omegaVec n)
      ≤ D * ((star x ⬝ᵥ (Γ *ᵥ x)).re + δ / (t + 1) * (star x ⬝ᵥ x).re) := key _ hε
    _ = D * (star x ⬝ᵥ (Γ *ᵥ x)).re + δ / (t + 1) * t := by ring
    _ ≤ _ := by linarith

omit [Fintype n] in
theorem choi_id : choi (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) = maxEnt n := by
  rw [choi_eq_amplify, amplify_id, LinearMap.id_apply]

/-- **The index bound.** The twirl of a continuous unitary representation dominates the identity channel,
divided by `dim span {π(g)}`, in the completely positive order: `id / D ≤_CP E`. -/
theorem cpLe_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) :
    CPLe ((twirlDim π : ℂ)⁻¹ • LinearMap.id) (groupTwirl μ π) := by
  rw [cpLe_iff_posSemidef_choi, choi_smul, choi_id]
  have hΓ := posSemidef_choi_groupTwirl μ π
  have hM : ((twirlDim π : ℂ)⁻¹ • maxEnt n).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, (posSemidef_maxEnt (n := n)).1.eq]
    simp
  refine posSemidef_of_re_nonneg (hΓ.1.sub hM) fun x => ?_
  have hform : (star x ⬝ᵥ ((choi (groupTwirl μ π) - (twirlDim π : ℂ)⁻¹ • maxEnt n) *ᵥ x)).re
      = (star x ⬝ᵥ (choi (groupTwirl μ π) *ᵥ x)).re
        - (twirlDim π : ℝ)⁻¹ * Complex.normSq (star x ⬝ᵥ omegaVec n) := by
    have hs : star (omegaVec n) ⬝ᵥ x = star (star x ⬝ᵥ omegaVec n) := star_dotProduct _ _
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, maxEnt, vecMulVec_mulVec, hs]
    simp only [op_smul_eq_smul, dotProduct_smul, smul_eq_mul, Complex.sub_re]
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hform, sub_nonneg]
  have hkey := normSq_dotProduct_omegaVec_le μ π x
  have hxΓ : 0 ≤ (star x ⬝ᵥ (choi (groupTwirl μ π) *ᵥ x)).re := by simpa using hΓ.re_dotProduct_nonneg x
  rcases (Nat.cast_nonneg (twirlDim π) : (0 : ℝ) ≤ twirlDim π).eq_or_lt with hD | hD
  · rw [← hD, _root_.inv_zero, zero_mul]; exact hxΓ
  · rw [inv_mul_le_iff₀ hD]; exact hkey

/-- The index bound with any constant `C ≥ twirlDim π`. -/
theorem cpLe_groupTwirl_of_le (π : G →ₜ* Matrix.unitaryGroup n ℂ) {C : ℕ} (hC : twirlDim π ≤ C) :
    CPLe ((C : ℂ)⁻¹ • LinearMap.id) (groupTwirl μ π) := by
  by_cases hD : twirlDim π = 0
  · have h : ((C : ℂ)⁻¹ • LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) = groupTwirl μ π :=
      LinearMap.ext fun X => (eq_zero_of_twirlDim_eq_zero hD _).trans (eq_zero_of_twirlDim_eq_zero hD _).symm
    rw [h]; exact CPLe.refl _
  have hDpos : (0 : ℝ) < twirlDim π := Nat.cast_pos.2 (Nat.pos_of_ne_zero hD)
  refine CPLe.trans ?_ (cpLe_groupTwirl μ π)
  have he : (twirlDim π : ℂ)⁻¹ - (C : ℂ)⁻¹ = (((twirlDim π : ℝ)⁻¹ - (C : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have h := isCP_id.smul (Φ := (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (he ▸ Complex.zero_le_real.2 (sub_nonneg.2 (inv_anti₀ hDpos (Nat.cast_le.2 hC))))
  have hsub : (((twirlDim π : ℂ)⁻¹ - (C : ℂ)⁻¹) • LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
      = (twirlDim π : ℂ)⁻¹ • LinearMap.id - (C : ℂ)⁻¹ • LinearMap.id :=
    LinearMap.ext fun X => by simp only [LinearMap.sub_apply, LinearMap.smul_apply, sub_smul]
  unfold CPLe
  rwa [← hsub]

/-- **`ρ ≤ C · E ρ`** with `C = twirlDim π`, for every `ρ ⪰ 0`. -/
theorem posSemidef_smul_groupTwirl_sub (π : G →ₜ* Matrix.unitaryGroup n ℂ) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) : ((twirlDim π : ℝ) • groupTwirl μ π ρ - ρ).PosSemidef := by
  by_cases hD : twirlDim π = 0
  · rw [eq_zero_of_twirlDim_eq_zero hD ((twirlDim π : ℝ) • groupTwirl μ π ρ - ρ)]
    exact PosSemidef.zero
  have h := ((cpLe_groupTwirl μ π).posSemidef_sub_apply hρ).smul (Nat.cast_nonneg (α := ℝ) (twirlDim π))
  convert h using 1
  rw [LinearMap.smul_apply, LinearMap.id_apply, smul_sub,
    ← Complex.coe_smul (twirlDim π : ℝ) ((twirlDim π : ℂ)⁻¹ • ρ), smul_smul, Complex.ofReal_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hD), one_smul]

/-- **`D(ρ‖Eρ) ≤ log C`** with `C = twirlDim π`, for a density matrix `ρ ≻ 0`. -/
theorem Drel_groupTwirl_le_log (π : G →ₜ* Matrix.unitaryGroup n ℂ) {ρ : Matrix n n ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) : Drel ρ (groupTwirl μ π ρ) ≤ Real.log (twirlDim π) := by
  by_cases hD : twirlDim π = 0
  · exfalso
    rw [eq_zero_of_twirlDim_eq_zero hD ρ, trace_zero, Complex.zero_re] at htr
    exact zero_ne_one htr
  have hDpos : (0 : ℝ) < twirlDim π := Nat.cast_pos.2 (Nat.pos_of_ne_zero hD)
  have h := posSemidef_smul_groupTwirl_sub μ π hρ.posSemidef
  have hEρ : (groupTwirl μ π ρ).PosDef := by
    have h1 := Matrix.PosDef.posSemidef_add h hρ
    rw [sub_add_cancel] at h1
    have h2 := h1.smul (inv_pos.2 hDpos)
    rwa [smul_smul, inv_mul_cancel₀ hDpos.ne', one_smul] at h2
  exact Drel_le_log hρ hEρ htr hDpos h

end GroupTwirl

/-! ## Representations: conjugate, Kronecker product, tensor powers -/

section Reps

variable {G : Type*} [Group G] [TopologicalSpace G] {n m : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

theorem map_conj_mem_unitaryGroup {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    U.map (starRingEnd ℂ) ∈ Matrix.unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff_conjTranspose_mul, ← conjTranspose_map (⇑(starRingEnd ℂ)) (fun _ => rfl), ← Matrix.map_mul,
    conjTranspose_mul_self_of_mem_unitaryGroup hU, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The complex conjugate representation `g ↦ conj π(g)` (entrywise conjugation). -/
def conjRep (π : G →ₜ* Matrix.unitaryGroup n ℂ) : G →ₜ* Matrix.unitaryGroup n ℂ where
  toFun g := ⟨(π g : Matrix n n ℂ).map (starRingEnd ℂ), map_conj_mem_unitaryGroup (π g).2⟩
  map_one' := Subtype.ext (by simp [Matrix.map_one])
  map_mul' g h := Subtype.ext (by simp [Matrix.map_mul])
  continuous_toFun := ((continuous_subtype_val.comp π.continuous).matrix_map Complex.continuous_conj).subtype_mk _

@[simp] theorem coe_conjRep (π : G →ₜ* Matrix.unitaryGroup n ℂ) (g : G) :
    (conjRep π g : Matrix n n ℂ) = (π g : Matrix n n ℂ).map (starRingEnd ℂ) := rfl

/-- The Kronecker product `g ↦ π₁(g) ⊗ π₂(g)` of two representations. -/
def kronRep (π₁ : G →ₜ* Matrix.unitaryGroup n ℂ) (π₂ : G →ₜ* Matrix.unitaryGroup m ℂ) :
    G →ₜ* Matrix.unitaryGroup (n × m) ℂ where
  toFun g := ⟨(π₁ g : Matrix n n ℂ) ⊗ₖ (π₂ g : Matrix m m ℂ), kronecker_mem_unitary (π₁ g).2 (π₂ g).2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp [mul_kronecker_mul])
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_matrix fun x y => ?_) _
    simp only [kroneckerMap_apply]
    exact ((continuous_rep π₁).matrix_elem _ _).mul ((continuous_rep π₂).matrix_elem _ _)

@[simp] theorem coe_kronRep (π₁ : G →ₜ* Matrix.unitaryGroup n ℂ) (π₂ : G →ₜ* Matrix.unitaryGroup m ℂ)
    (g : G) : (kronRep π₁ π₂ g : Matrix (n × m) (n × m) ℂ) = (π₁ g : Matrix n n ℂ) ⊗ₖ (π₂ g : Matrix m m ℂ) :=
  rfl

open Weingarten in
/-- The tensor power `U ↦ U^{⊗k}` of the defining representation of `U(d)`. -/
def tpowRep (d k : ℕ) : UG d →ₜ* Matrix.unitaryGroup (Idx d k) ℂ where
  toFun U := ⟨tpow k (U : Matrix (Fin d) (Fin d) ℂ), tpow_mem_unitaryGroup k U⟩
  map_one' := Subtype.ext (by simp [tpow_one])
  map_mul' U V := Subtype.ext (by simp [tpow_mul])
  continuous_toFun := (continuous_tpow k).subtype_mk _

open Weingarten in
/-- The mixed tensor power `U ↦ U^{⊗p} ⊗ Ū^{⊗p'}` of the defining representation of `U(d)`. -/
abbrev mixedRep (d p p' : ℕ) : UG d →ₜ* Matrix.unitaryGroup (Idx d p × Idx d p') ℂ :=
  kronRep (tpowRep d p) (conjRep (tpowRep d p'))

end Reps

/-! ## The index bound for Haar twirls -/

section HaarTwirls

/-- The degree-one Haar twirl over `U(ι)` is the group twirl of the defining representation. -/
theorem twirlι_eq_groupTwirl {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    twirlι ι X = groupTwirl (haarι ι) (ContinuousMonoidHom.id (UGι ι)) X := rfl

/-- Index bound for the degree-one Haar twirl over `U(ι)`: `id / (card ι)² ≤_CP E`. -/
theorem cpLe_twirlι (ι : Type*) [Fintype ι] [DecidableEq ι] :
    CPLe (((Fintype.card ι ^ 2 : ℕ) : ℂ)⁻¹ • LinearMap.id)
      (groupTwirl (haarι ι) (ContinuousMonoidHom.id (UGι ι))) :=
  cpLe_groupTwirl_of_le _ _ (twirlDim_le _)

open Weingarten in
/-- The degree-`k` Haar twirl `twirlK` is the group twirl of the tensor power representation. -/
theorem twirlK_eq_groupTwirl {d : ℕ} (k : ℕ) (X : Matrix (Idx d k) (Idx d k) ℂ) :
    twirlK k X = groupTwirl haarU (tpowRep d k) X := rfl

open Weingarten in
/-- Index bound for the mixed twirl `X ↦ ∫ (U^{⊗p} ⊗ Ū^{⊗p'}) X (U^{⊗p} ⊗ Ū^{⊗p'})† dU`:
`id / (d^(p+p'))² ≤_CP E`. -/
theorem cpLe_groupTwirl_mixedRep (d p p' : ℕ) :
    CPLe ((((d ^ (p + p')) ^ 2 : ℕ) : ℂ)⁻¹ • LinearMap.id) (groupTwirl haarU (mixedRep d p p')) :=
  cpLe_groupTwirl_of_le _ _ ((twirlDim_le _).trans_eq (by simp [pow_add]))

end HaarTwirls

end Rqc

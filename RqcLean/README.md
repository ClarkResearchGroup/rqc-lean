# RqcLean: core library for moments of Haar-random unitary circuits

Guide for a mathematician who wants to *use* the library. 59.2k lines in 202 files (201 modules plus `Audit.lean`), no `sorry`, no `axiom`, no `native_decide`; every
`#print axioms` output of `lake build RqcLean` is `[propext, Classical.choice, Quot.sound]` or a subset
(`Rqc.Chain.chain_split` prints `[propext, Quot.sound]`).

## 1. What it is, and how to import it

`RqcLean` (namespace `Rqc`) collects the project-independent mathematics extracted from the project libraries in
this repository (`ExactEntropy`, `EntropyRates`, `Noisy`, and `PcgLean`, now in `Misc/`): Haar integration on `U(d)` (twirls of degree 1 and 2, including the
operator form, stated once for any finite index type `ι` with the `Fin d` forms as corollaries, and the real/Hermitian corollaries, the degree-3/4 moment tables of `U diag(c) U†`, the law of a Haar row,
the general degree-`k` Weingarten calculus (first fundamental theorem and Gram-system forms of the Weingarten and moment formulas for every `k` and `d`, the Weingarten matrix `Wg` for `k ≤ d`, written out for `k ≤ 3`), Harish-Chandra's formula and the spherical functions (with the Pieri rule for power sums at an arbitrary base label), the Poincare
inequality with constant `2/d`), transfer of Haar integrals along an equivalence of index types (`Haar/Index`), partial traces
and local gates on an `n`-site register (`Matrix/PartialTrace`, `Circuit/Local`), a generic Markov-chain
API for chains driven by i.i.d. gates, Kraus maps and effect chains (including the Haar-twirled step of one Kraus operator), matrix analysis (spectral frames, Loewner order,
matrix logarithm, Klein's inequality, von Neumann entropy, trace powers, the finite-dimensional bicommutant theorem) and scalar analysis (entropy, relative entropy,
Gronwall, Euler-Maclaurin, harmonic sums, derivative-sign and convexity lemmas, shifted Chebyshev, Cauchy-Schwarz and Minkowski for integrals). It depends only on Mathlib and
never imports project files. Machinery that serves one paper is deliberately not here: the exponential kernel of the
mean entropy, the determinant floor, the Chebyshev split, the Schur test, the pivot
perturbation estimates and the confluent weights are in `Monitored/ExactEntropy/Tools/`; polynomial matrices and Kraus noise bounds are
in `Monitored/Noisy/TheoremA/Tools/`.

Some modules have their declarations in the namespace `StrongKDesign`; the header of each file names it.

```lean
import RqcLean                      -- everything except RqcLean.Audit
import RqcLean.Haar.Twirl2          -- or individual modules
import RqcLean.Spectral.Master
```

Build with `lake build RqcLean` (Mathlib `v4.34.1`, Lean `v4.34.1`).
`RqcLean/Audit.lean` is not imported by the umbrella; building the library prints its axiom checks (section 5).

## 2. Conventions

**Namespaces.** Everything is in `Rqc`. Names that would be too generic live in nested namespaces:
`Rqc.Cubic` (degree-3 twirl), `Rqc.DiagMoments` (diagonal tables), `Rqc.HC` (Dirichlet row, secular map, Schur complement
`schurC`, Harish-Chandra), `Rqc.Spherical` (alternants, `vand`, `staircase`, `shift`, `rpowSum`, `alternantPsi`), `Rqc.Spectral`
(pivot-transform `psi`, `HarishChandra`, `master`), `Rqc.CharFormula`, `Rqc.PowerSums` (`p`, `ε`, `κ`), `Rqc.Poincare`
(paths in `U(d)` and the coupling bound for variances), `Rqc.Weingarten` (degree-`k` calculus: `tpow`, `tensorProd`, `slotOp`, `permOp`, `twirlK`, `gram`, `Wg`), `Rqc.Chain`,
`Rqc.LogConvex`, `Rqc.LogTaylor`. Check the file header of a module for its namespace; `open Rqc.PowerSums` etc.

**Objects.**
- `UG d := Matrix.unitaryGroup (Fin d) ℂ` (an `abbrev`, `d` explicit). Matrices are `Matrix (Fin d) (Fin d) ℂ`, indexed
  by `Fin d`, except in the generic-index layer (the Haar modules up to the degree-2 twirl, `Matrix/PartialTrace`, `Circuit/Local`; next bullet and section 4.13); operators on `ℂ^d ⊗ ℂ^d` are `Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ` with Kronecker product `⊗ₖ`
  and `swapOp` for SWAP. A unitary enters formulas through the coercion `(U : Matrix (Fin d) (Fin d) ℂ)`.
- `haarU : Measure (UG d)` is the Haar *probability* measure (`d` implicit; write `haarU (d := d)` if inference fails).
- **Any finite index type.** The Haar layer is proved once for `[Fintype ι] [DecidableEq ι]`; the `Fin d` names are one-line corollaries
  (`Fintype.card_fin`) or `rfl` bridges. `UGι ι` (`UGι (Fin d) = UG d`), `haarι ι` with its instances (compactness, second countability, left, right and inversion invariance) are in `Haar/Basic`, `cjι` in `Haar/Conj`;
  on `Fin d` they are `rfl`-equal to `UG`, `haarU`, `cj` and `twirl` (`haarU_eq_haarι`, `cj_eq_cjι`, `twirl_eq_twirlι`), and the `Fin d` instances of compactness and second countability are the `ι` ones (all `Prop`-valued).
  `mint`, the special unitaries and `swapOp` of `Haar/Commutant` are written for any `ι` in place; the theorems have an `ι` form (`eq_smul_one_of_comm_unitaryι`, `eq_of_invariantι`, `integral_conj_invariantι`, `twirlι_eq`, `twirl2_operatorι`, `twirl2gι_eq`, `twirl2ι_eq`, `twirl2ι_traceless`, with `2 ≤ card ι` where `2 ≤ d` was) and a `Fin d` form without the `ι`.
  The `Fin d` forms `twirl_eq` and `eq_smul_one_of_comm_unitary` keep their hypothesis `0 < d` as an unused `_hd`; `twirl_eq` has callers (`Spectral/Psi`, `Haar/Twirl3`), `eq_smul_one_of_comm_unitary` none outside `Audit.lean`. `cj` is the exception: it is `Fin d`-indexed (several hundred call sites would have to elaborate `cj U X` with `U` of unknown type)
  and `cjι` is its index-generic twin (`trace_cj`, `cj_cj`, `continuous_cj` are corollaries of `trace_cjι`, `cjι_cjι`, `continuous_cjι`). What is `Fin d`-indexed, and why, is at the end of section 4.13.
  The complement of a set of sites `S` is the subtype `{i // i ∉ S}`, not `Sᶜ`. Matrix-valued Haar integrals are entrywise, as for `twirl`.
- `cj U X = U * X * (↑U)ᴴ` (`U X U†`, an `abbrev`) is the one conjugation API: `twirl`, `twirl2g`, `Cubic.Ct c U = cj U (diag c)`
  and the trace corollaries are all stated with it.
- **V-form and `cj`-form.** The master trace formulas are stated twice: for `Uᴴ * X * U` (`U† X U`, the V-form:
  `integral_trace_conj`, `integral_trace_XPYQ`, `integral_trace_mul_trace`) and for `cj U X` (`integral_trace_mul_cj`,
  `integral_trace_cj_XPYQ`, `integral_trace_cj_mul_trace`), the second obtained from the first by inversion invariance
  (`integral_cj_comp`, `integral_cj_comp₂`). By Haar invariance the two have the same law.
- `mint μ F = (∫ F x i j ∂μ)ᵢⱼ` is the entrywise integral of a continuous `F : Ω → Matrix ι ι ℂ` (any finite index type `ι`) on a compact
  probability space. For operators on `Fin d × Fin d` (or on `(Fin k → Fin d)`) the twirls are written out as
  `Matrix.of fun p q => ∫ U, … p q ∂haarU` (`∂haarι ι` for the `ι` forms); the entrywise lemmas `trace_integral_entrywise` and
  `mul_integral_entrywise` (`Haar/MatrixIntegral`) are the explicit-integral forms of `trace_mint` and `mint_mul_left`.
- Loewner order is never the matrix `≤`; it is `(B - A).PosSemidef`, `(c • 1 - H).PosSemidef`, `(H + c • 1).PosSemidef`.
- Several functions are total by convention: `specSum f X`, `vnEntropy X`, `vnGradSq X`, `mlog X` are `0` off the
  Hermitian matrices; division by zero is `0` (e.g. `Rqc.Spherical.alternantPsi` at repeated labels).
- `Mat` and `𝕄` in module headers are local notations, not exported.

**Adjoint.** The adjoint of a matrix is spelled `Mᴴ` (`Matrix.conjTranspose`) in every statement, definition and proof; `Matrix.star_eq_conjTranspose` is not used in the core.
`star` is for scalars (`star z`, entries `star (U i j)`), for vectors (`star v`, the `Pi` instance) and for elements of the unitary group as such
(`star U : UG d`, which is `U⁻¹`). `star M` and `Mᴴ` are definitionally equal, so `exact` / `rfl` bridges (the Statement files) are unaffected (one bridge, `X_eq` in `Monitored/ExactEntropy/Bridge.lean`, needed an explicit `rfl`), but `rw` and `simp`
see them as different, so Mathlib's `star`-spelled unitary API is used through `Matrix/Adjoint` (`Rqc.conjTranspose_mul_self_of_mem_unitaryGroup`,
`Rqc.mul_conjTranspose_self_of_mem_unitaryGroup`, `Rqc.mem_unitaryGroup_iff_conjTranspose_mul` / `..._mul_conjTranspose`, `Rqc.mem_unitary_iff_conjTranspose`,
`Rqc.conjTranspose_mem_unitaryGroup`, `Rqc.coe_star_unitaryGroup`, `Rqc.coe_inv_unitaryGroup`). Lemmas whose statement is about the adjoint of a matrix are named
`conjTranspose_*` (`conjTranspose_tpow`, `conjTranspose_permOp`, `conjTranspose_embedGate`, `ptraceRight_conjTranspose`, ...); `star_*` names are kept for scalar `star`
(`star_det_mul_det_eq_one`, `Ct_star`, ...).

**Hypotheses on `d`.** Degree 1 needs `0 < d` in the `Fin d` statements (`twirl_eq` takes it as an unused `_hd`; the `ι` forms `twirlι_eq` and `eq_smul_one_of_comm_unitaryι` have no hypothesis); degree 2 needs `2 ≤ d` (`hd : 2 ≤ d`; `2 ≤ card ι` for the `ι` forms); the degree-3 table and the explicit degree-3 Weingarten function
`3 ≤ d`; `diag4` needs `4 ≤ d`. The first fundamental theorem and the Gram-system forms of the Weingarten and moment formulas of degree `k` hold for every `k` and `d`
(`Weingarten/AllDegrees`); the forms written through `Wg d k` and the `_of_le` statements need `k ≤ d` (`h : k ≤ d`). `harishChandra` and
`master` hold for every `d`; the Dirichlet statements are for `U(k+1)` and the degree-2/degree-4 spherical expansions for
`d = k + 2` / `k + 4`.

**Real vs complex.** Twirl identities are complex matrix identities; trace formulas are complex-valued. Real parts appear
where a real moment is wanted: `integral_trace_conj_sq_real` (`Re tr`, in `Haar/Twirl2Real`), `Rqc.Cubic.E_diag` (`(Ct c U k k).re`, since
diagonal entries of `U diag(c) U†` are real), versus the complex `E_diag_complex`. Eigenvalue-side statements are real
(`specSum`, `vnEntropy`, `Rqc.PowerSums.p c j : ℝ`).

**Statement files vs library definitions.** Each project keeps `*Statement*.lean` files that import only Mathlib and
define, from scratch, every object in its headline theorems (`ExactEntropyStatement.U`, `haar`, `hs`, `PoincareU'`, ...).
Those files are the audit surface: a reader checks what is proved by reading one Mathlib-only file and running
`#print axioms`. The project proofs then bridge to this core, mostly by `rfl`: `haar_eq : haar = Rqc.haarU := rfl`,
`hs_eq : hs M = Rqc.hs M := rfl`, `PoincareU'_iff` (`Iff.rfl`), and for the Kraus chain of `Noisy`
`effStep_eq_krausAdj : effStep K u X = Rqc.krausAdj K (uᴴ * X * u)` (`rfl`). Consequently the *bodies* of `haarU`, `frobSq`, `hs` and
`PoincareU` (`Misc/RqcLean/Haar/Poincare/Defs.lean`) must not change, and the core must never import a project or Statement file (the Statement-layer bridge
`ExactEntropyStatement.poincareU'` therefore lives in `Misc/ExactEntropy/PoincareBridge.lean`). Do not edit a Statement file
without saying so.

**Name traps.** `Rqc.Spectral.psi α X` is the pivot transform (definition); `Rqc.Spherical.alternantPsi α y` is the alternant
ratio; they are equal at simple spectra by Harish-Chandra. `Rqc.LogConvex.momentMean` is a scalar moment (`NoisyA.mt` in the
project is a matrix function). `Rqc.DiagMoments.E_k3` is `E[C̃_aa² C̃_bb]` and `E_g3_swap` is `E_g3` with the off-diagonal entry written the other way
round. `Rqc.krausMap K X = ∑ Kᵢ X Kᵢ†` is Φ (Schrödinger picture) and `Rqc.krausAdj K X = ∑ Kᵢ† X Kᵢ` is Φ* (Heisenberg
picture); the effect chain steps with Φ*. `twirl`, `twirl2g`, `twirl2` are
degree 1, mixed degree 2, and the diagonal case `B = A`. `Rqc.Weingarten.Wg d k` is Mathlib's matrix inverse `(gram d k)⁻¹`:
a Weingarten matrix only for `k ≤ d`, the junk value `0` for `k > d`, where `gram d k` is singular (a mathematical fact, not proved in the library); for `k > d` use the Gram-system forms of `Weingarten/AllDegrees`. `Rqc.Weingarten.twirlK k X`
acts on `Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ`; `Weingarten/Degree2` translates to the `Fin d × Fin d` operators of `twirl2_operator`; `Weingarten/Degree3` writes
`Wg d 3` out as `wg3 d (σ⁻¹ * τ)` (`3 ≤ d`).

## 3. Module map

Single-paper tools (`ChebSplit`, `DetFloor`, `Poly`, ...) are not core modules; see section 1.

### Analysis (Mathlib and other Analysis modules only; scalar real analysis)
| Module | Provides |
|---|---|
| `Analysis/ExpLog` | elementary exponential inequalities: `e^{-x} ≤ 1 - x + x²/2`, `(1+x)^t ≤ e^{tx}`, `\|e^{-u} - 1\| ≤ \|u\|e^{\|u\|}` |
| `Analysis/LogTaylor` | `\|log(1+u) - u\| ≤ u²` (`abs_log_one_add_sub_le_sq`); `\|log(1+x)\| ≤ \|x\|/(1-e)` (`abs_log_one_add_le`); `log(1+x) ≥ x - x²/2 - \|x\|³/(3(1-\|x\|))` (`log_one_add_ge_cubic`) |
| `Analysis/Sums` | geometric sums `Σ_{j≤N} e^{-aj} ≤ 1/a`; double counting `sum_sum_le_mul_sum_of_card_le`; summation by parts with geometric weights (`sum_by_parts`); a sum over an injective reindexing (`sum_comp_le_of_injective`); `smul_sum_sum_add` |
| `Analysis/Harmonic` | (Mathlib only) partial sums of the harmonic series as `Finset.Icc` sums over `ℝ`: `sum_Icc_inv_le_one_add_log` (`H_n ≤ 1 + log n`), `sum_Ioc_inv_le_log` (`Σ_{i=k+1}^m 1/i ≤ log m - log k`), `sum_Icc_inv_mono`, `sum_Icc_inv_add_le` (`H_N ≤ H_{N+j} ≤ H_N + j/(N+1)`), `sum_fin_inv_add` (`Σ_{p<K} 1/(p+a+1) = H_{K+a} - H_a`) |
| `Analysis/Entropy` | Shannon entropy `Sent`, `sqLogVar`, Gibbs and pointwise Klein inequalities, `\|x log x\| ≤ x² + e⁻¹`, `Σ (λᵢ/T) log(λᵢ/T) = (Σ λᵢ log λᵢ)/T - log T` |
| `Analysis/KL` | scalar and finite-sum relative entropy: `x log(x/y)` identities, pointwise Gibbs `x - y ≤ x log(x/y)`, Bernoulli `klBern` with `klBern_nonneg`, bridge to Mathlib's `InformationTheory.klFun` (`mul_klFun_div`, `klBern_eq_klFun`), finite Gibbs, `Σ μ log μ ≤ log Σ μ²` |
| `Analysis/LogCosh` | (Mathlib only) `√(log cosh)` is subadditive on `ℝ` (`sqrt_log_cosh_add_le`); the scalar S-divergence `sdivReal x y = log((x+y)/2) − ½(log x + log y)` and its triangle inequality `sqrt_sdivReal_triangle` |
| `Analysis/Gronwall` | scalar recursions: `rec_growth` (`x_{s+1} ≤ A x_s + b`) and `rec_budget` (`u_{s+1} ≤ (1 − c + α) u_s + b` with a bound on `r ∑_{s<t} (1 − g)^s`, `g ≤ c`; `geoSum`) |
| `Analysis/Moments` | `momentMean x k = (1/d)Σ xᵢᵏ`: monotonicity and log-convexity from Chebyshev's sum inequality |
| `Analysis/BlockPartition` | `{0, …, n − 1}` cut into consecutive blocks that start at even points, each of length at least `k₀`, two neighbours together of length between `L` and `L + 2 k₀` (`exists_blockPartition`) |
| `Analysis/Monotone` | derivative-sign and convexity lemmas with `HasDerivAt` and `HasDerivWithinAt` variants: monotone on `[a,∞)`, `(a,∞)` or `[a,b]` (`monotoneOn_Ici_of_hasDerivWithinAt_nonneg`, `monotoneOn_Ici_of_hasDerivAt_nonneg`, `monotoneOn_Ioi_of_hasDerivAt_nonneg`, `monotoneOn_Icc_of_continuousOn_hasDerivAt_nonneg`, `monotoneOn_Icc_of_hasDerivAt_nonneg`), `antitoneOn_Icc_of_hasDerivAt_nonpos`; sign of `f` from `f a = 0` and `f' ≥ 0` (`nonneg_Ici_of_hasDerivAt_nonneg`, `nonneg_Icc_of_hasDerivAt_nonneg`) or `f b = 0` and `f' ≤ 0` (`nonneg_Icc_of_hasDerivAt_nonpos`); `nonneg_of_deriv_nonneg` (`f 0 = 0`, `f' ≥ 0` on `[0,∞)` ⇒ `f ≥ 0` there), `nonneg_of_deriv2_nonneg` (second order, `f 0 = f' 0 = 0`, `f'' ≥ 0` on `(a,∞)`); second-order convexity: `concaveOn_Ici_of_hasDerivAt2_nonpos`, `convexOn_Ici_of_hasDerivAt2_nonneg` (`f` continuous on `[a,∞)`, `HasDerivAt f (f' x) x` and `HasDerivAt f' (f'' x) x` for `x > a`, sign of `f''`) and `concaveOn_Icc_of_hasDerivAt2_nonpos`, `convexOn_Icc_of_hasDerivAt2_nonneg` (the same on `[a,b]`) |
| `Analysis/MellinDeriv` | (Mathlib only, scalar results only) dominated differentiation of `n ↦ ∫ F gⁿ`: `exists_bound_rpow_log`, `abs_log_le_of_mem_Icc`, `hasDerivAt_integral_mul_of_bounded` (abstract form), `hasDerivAt_integral_mul_rpow` (compact space, continuous `F`, positive continuous `g`, every `n₀`); the spectral-sum form `n ↦ ∫ F · tr Mⁿ` is `Matrix/Eigenvalues/SpectralSumDeriv` |

### Probability
| Module | Provides |
|---|---|
| `Probability/Integrable` | `integrable_of_continuous` (continuous on a compact space ⇒ integrable for every finite Borel measure; Haar, `haarU.prod haarU`, path measures); `E g² - (E g)² = E (g - E g)²` |
| `Probability/Path` | Fubini steps for i.i.d. path measures `Measure.pi`: peel first/last coordinate (`integral_pi_cons`, `integral_pi_snoc`), `splitPath` and `measurePreserving_splitPath` |
| `Probability/RandomPairing` | labels joined by a uniformly random pairing of `m` positions: `E x^G ≤ ((1 + x)/2)^(\|A\| - 1)` (`sum_perm_pow_hitLabels_le`); a random permutation takes a given value at a given position with probability `1/n` (`sum_perm_apply_eq`) |
| `Probability/Bernoulli` | Hoeffding's lemma for one Bernoulli variable (`bernoulli_mgf_le`); products of Bernoulli laws `bernW`: moments `E ∏_{i∈T} Bᵢ = a ∏ cᵢ + b` determine the law (`sum_mul_eq_of_moments`), Hoeffding tails `exp(−2mδ²)` (`bernW_upper_tail`, `bernW_lower_tail`); greedy packing of a relation of bounded degree (`exists_large_indep`) |
| `Probability/Tail` | shifted Chebyshev: `tail_le_of_mean_var` (`E S` within `β` of `L`, `Var S ≤ V`, `β < x` ⇒ `P(x ≤ \|S - L\|) ≤ V/(x-β)²`) |
| `Probability/Convolution` | (Mathlib only) convolution `μ ∗ₘ ν` on a group: `map_inv_mconv` (inversion reverses the order), `sum_smul_mconv_sum_smul` (bilinear in finite weighted sums), `map_prod_mul` (the law of `a x * b y`) |
| `Probability/CauchySchwarz` | `cauchy_schwarz_nonneg`: `∫ f g ≤ √∫f² √∫g²` for nonnegative `f, g` with integrable squares |
| `Probability/Minkowski` | `integral_le_sq_sum_of_integral_sq_le`: `0 ≤ F ≤ (Σ yᵢ)²`, `∫ yᵢ² ≤ τᵢ²` ⇒ `∫ F ≤ (Σ τᵢ)²` |
| `Probability/MeasurableSection` | a continuous surjection from a compact space with a countable basis to a Hausdorff space has a Borel measurable right inverse (`exists_measurable_section`) |

### Matrix, Pauli and two files of Entropy
| Module | Provides |
|---|---|
| `Matrix/Adjoint` | (Mathlib only; the convention of section 2) the unitary-group facts of Mathlib in `ᴴ` form: `mem_unitaryGroup_iff_mul_conjTranspose`, `mem_unitaryGroup_iff_conjTranspose_mul`, `mem_unitary_iff_conjTranspose`, `mul_conjTranspose_self_of_mem_unitaryGroup`, `conjTranspose_mul_self_of_mem_unitaryGroup`, `conjTranspose_mem_unitaryGroup`, `coe_star_unitaryGroup` (`↑(star U) = (↑U)ᴴ`), `coe_inv_unitaryGroup` (`↑U⁻¹ = (↑U)ᴴ`) |
| `Matrix/Basic` | `tr (PQ)ⁿ = tr (QP)ⁿ`; traces of Hermitian products are real; `0 ≤ re tr(PQ)` for PSD; `Σ‖xᵢ‖²` and isometries (`trace_conj_of_isometry`); `Gᴴ G`, `G Gᴴ` positive definite for invertible `G`, reindexing along an equivalence (`reindex_mul_equiv`, `reindex_conjTranspose_equiv`, `trace_reindex_equiv`: `Matrix.reindex e e` is multiplicative, commutes with `ᴴ`, preserves the trace); expansion in matrix units (`eq_sum_smul_single`), Kronecker products of differences (`kron_sub`, `sub_kron`) |
| `Matrix/HilbertSchmidt/Bicommutant` | `commutant S` (`= Set.centralizer S`, `commutant_eq_centralizer`); the finite-dimensional bicommutant theorem `mem_of_mem_bicommutant` (a unital, product- and `ᴴ`-closed subspace of `Matrix ι ι ℂ` equals its bicommutant), via the Hilbert–Schmidt projection `exists_leftMul_projection` taken in `EuclideanSpace` along the vectorisation `vecE` of `Matrix/HilbertSchmidt/Projection` and the column blocks `colBlock` of a linear map (`map_mul_of_mem_bicommutant`) |
| `Matrix/HilbertSchmidt/Projection` | the Hilbert–Schmidt pairing `hsRe X Y = re tr (Xᴴ Y)`; Cauchy–Schwarz (`sq_hsRe_le_mul`); `IsHSProjection E` (idempotent and self-adjoint for that pairing), with `0 ≤ ⟨X, E X⟩ = ‖E X‖² ≤ ⟨X, X⟩` (`hsRe_proj_nonneg`, `hsRe_proj_self`, `hsRe_proj_le`); the vectorisation `vecE : Matrix ι ι ℂ ≃ₗ EuclideanSpace ℂ (ι × ι)` (`inner_vecE`: `⟪vecE M, vecE N⟫ = tr (Mᴴ N)`), under which these are symmetric projections (`isSymmetricProjection_hsOp`) |
| `Matrix/InvariantSubspace` | an operator restricted to an invariant subspace (`compress`); two operators that commute with `V` and `W` are compared at the joint eigenvectors of `V` and `W` (`le_of_joint_eigenvectors`) |
| `Matrix/NearJointEigenvector` | (Mathlib only) self-adjoint operators with small commutators have a common approximate eigenvector that nearly maximises a given quadratic form (`exists_near_joint_eigenvector`); commutators with negative powers (`norm_commutator_cfc_rpow_neg_le`); the functional calculus at an eigenvector (`cfc_apply_of_eigenvector`, `cfc_apply_of_eigenvector_of_continuousOn`) |
| `Matrix/Positive/Factorization` | positive semidefinite matrices: `A = yᴴ y`, a Hermitian square root that commutes with the commutant (`exists_hermitian_sqrt`), and `A = W B` with a contraction `W` when `Aᴴ A = Bᴴ B` (`exists_contraction_mul_eq`) |
| `Matrix/KroneckerProduct` | `kronPi W = ⊗_j W_j` on `κ → ι` for a family of matrices, and `kronPi_mul`; `(A B) ⊗ 1 = (A ⊗ 1)(B ⊗ 1)` (`kron_one_mul`) |
| `Matrix/Eigenvalues/LinearMapTrace` | traces of powers of linear maps: equality for two maps related by an intertwiner (`trace_pow_eq_of_intertwine`); for a positive operator `Σ_μ (multiplicity of μ) μ^k ≤ tr S^k` over any finite set of `μ` (`sum_finrank_mul_pow_le_trace`), with `card_le_finrank_eigenspace`; the trace of a linear map on matrices over the matrix units (`trace_eq_sum_single`) and through the vectorisation (`trace_hsOp_pow`) |
| `Matrix/Projections/Chain` | tools for chains of projections `Pᵢ`: the operator `Σᵢ (1 − Pᵢ)` (`complSum`) and its kernel; `H² ≥ c H` gives a gap `c` (`gap_of_sq_ge`); the largest eigenvalue `2 cos(π/(N+1))` of a path (`sum_neighbour_mul_le_cos`) |
| `Matrix/Projections/CommutingFamilies` | two finite families of commuting projections with products `A` and `B`: a bound on the pairwise inner products of the complements gives `‖A B − F‖ ≤ M`, `F` the projection onto the common range (`norm_layer_sub_le`); compositions of lists of commuting Hilbert–Schmidt projections (`isHSProjection_listComp`, `listComp_eq_self_iff`, `listComp_eq_of_mem_iff`) |
| `Matrix/Projections/CommutingProducts` | commuting self-adjoint maps `Rᵢ` with `0 ≤ Rᵢ ≤ cᵢ`: a joint eigenvector in every invariant subspace (`exists_joint_eigenvector_list`), and Jensen's inequality for the product: an upper bound for the mean of `Σ (aᵢ + wᵢ (cᵢ − Rᵢ))` gives a lower bound for the quadratic form of `Π (Rᵢ + εᵢ)` (`exp_mul_le_hsRe_listComp`) |
| `Matrix/Projections/Resolvent` | generators `W X = K X + X K − T X` with `T` positive (`IsPosGenerator`): `(1 + b W)⁻¹` preserves positive semidefinite matrices (`IsPosGenerator.posSemidef_of_add_smul`), and one of its powers makes the mean of `W` small unless a projection of low energy loses much of the norm (`IsPosGenerator.exists_smoothing`) |
| `Matrix/Projections/Transfer` | bounds for an operator on a subspace from bounds for a second operator, by linear maps that intertwine the two and do not all vanish at a vector (`re_inner_le_of_intertwines`, `norm_apply_le_of_intertwines`) |
| `Matrix/Projections/RandomStep` | `‖1(A ≤ τ) 1(B > w) x‖` for commuting `A, B ≥ 0` and a vector `x` almost fixed by random unitaries that make `A` large (`norm_specLow_mul_one_sub_specLow_le`) |
| `Matrix/Projections/AlmostCommuting` | if `W ≤ A + B` almost, `A` and `B` almost commute, and `B x` is small, then an eigenvector `x` of `W` with a large eigenvalue has almost no part with small `A` (`norm_sq_specLow_apply_le_of_almost_commute`) |
| `Matrix/Projections/EvenOddChain` | even and odd members of a chain of `N` projections in which non-neighbours commute and neighbours satisfy `‖P_{i+1} P_i − G‖ ≤ η`: `‖A B − F‖ ≤ 2η cos(π/(N+1))` (`hsRe_even_odd_sub_le`); with `hsGap_of_layer_norm` (`Matrix/Projections/TwoLayers`) this gives the gap `1 − 2η cos(π/(N+1))` of the chain |
| `Matrix/Projections/TwoProjections` | the same comparison for two projections, where it is an equivalence: the norm bound `c` and the gap `1 − c`; exchange of two projections in a norm bound (`hsRe_comp_swap_le`) |
| `Matrix/Projections/ThreeProjections` | three projections `p`, `e`, `f` with `p f = f p`: bounds on `‖p e − G‖` and `‖f e − Y‖` give bounds on `‖G Y − F‖` and `‖G f − F‖`, where `G`, `Y`, `F` project onto the common ranges (`ProdSqLe.middle`, `ProdSqLe.outer`) |
| `Matrix/Projections/Atoms` | atoms of a finite family of commuting projections (`atom`, `sum_atom`); a projection that rejects the atoms of large weight (`exists_reject_proj`); gentle measurement on average (`gentle_average`) |
| `Matrix/Projections/FixedVectors` | the projection onto the vectors fixed by a family of isometries; its value on combinations of permuted vectors (`starProjection_sum_smul`) |
| `Pauli/Labels`, `Pauli/AnticommutationGraph` | labels of `n`-qubit Pauli strings, the symplectic form and transvections; the commutation graph and its spectrum |
| `Pauli/Witt` | transitivity of the group generated by the transvections on tuples of labels with the same linear relations and symplectic products (`exists_pathGroup_map_tuple`), also block by block (`exists_blockGroup_map_tuple`) |
| `Matrix/Positive/IntegerCertificate` | integer certificates for the positivity of a quadratic form, with a checker that the kernel can evaluate (`QuadCert.check`, `QuadCert.bilin_nonneg_of_check`) |
| `Matrix/Projections/SpinTriangle` | three spin operators `J_a` and the projections `E_a` onto their kernels: `(Σ (1 − E_a))² ≥ (5/4) Σ (1 − E_a)` (`SpinTriple.spinTriangle_sq_ge`) |
| `Matrix/Projections/TwoLayers` | `‖A B − F‖ ≤ c` for the two layers of a split family gives `Σ (1 − P_i) ≥ (1 − c)(1 − F)`: `gap_of_layer_norm` (inner product space), `hsGap_of_layer_norm` (matrices) |
| `Matrix/Projections/AlmostOrthogonal` | projections with almost orthogonal ranges: their sum against the projection onto the span of the ranges (`hsRe_sum_proj_le`), and `‖L_{bc} L_{ab} − L_{abc}‖ ≤ 1/4` for products over three blocks (`exists_hsProj_threeBlock`) |
| `Matrix/Projections/DeleteGates` | two layers `O E O` of commuting projections against the product over blocks after deleting the gates of `E` between blocks; for an eigenvector of `O E O`, a bound on a sum of block operators (`hs_eigenvector_sum_blocks_le`); `hsCLM`, a map on matrices as a continuous operator on `EuclideanSpace` |
| `Matrix/Projections/WeightedChain` | a chain of projections `E i` and commuting positive operators `V i`, `E i` commuting with all `V j` except `V i`, with a one-gate inequality for negative powers of `L + V i` (`WeightedChain`): bound on the two layers on an eigenvector of `V n` (`WeightedChain.norm_sq_layers_le`, `norm_sq_layers_le_rpow_dim`) |
| `Matrix/Projections/Eigenspaces` | an eigenvector of `A` in a subspace stable under a commuting symmetric `B` can be replaced by a joint eigenvector in that subspace (`exists_joint_eigenvector_of_isSymmetric`, matrix form `exists_joint_eigenvector`); an upper bound on all eigenvalues bounds the quadratic form (`re_inner_le_of_eigenvalue_le`, matrix form `hsRe_le_of_eigenvalue_le`), also on an invariant subspace (`le_re_inner_of_le_eigenvalue` for lower bounds, `hsRe_le_of_eigenvalue_le_on`) |
| `Matrix/HilbertSchmidt/Norm` | `frobSq M = Σ‖Mᵢⱼ‖²`, `hs M = √frobSq M`, unitary invariance, `‖Mx‖² ≤ frobSq M ‖x‖²`, `\|re tr(AM)\| ≤ hs A hs M`; over any finite index type `hsN X = re tr(Xᴴ X)`, `hsNorm`, `hsNorm_add_le`, `IntervalProj.norm_trace_sq_le`, convexity `hsN_sum_smul_le` |
| `Matrix/HilbertSchmidt/OffDiagonal` | `GramTriple A Z B`: the block matrix with rows `(A, Z)`, `(Zᴴ, B)` is positive semidefinite; stable under simultaneous Kraus maps (`GramTriple.kraus`); then `(‖Z‖²)² ≤ ‖A‖² ‖B‖²` for the Hilbert–Schmidt norm (`GramTriple.sq_hsRe_le`) |
| `Matrix/Eigenvalues/SpectralSum` | `specSum f X = Σ f(λᵢ)`, `specIn a b`, continuity of spectral sums, closedness of `specIn`, `Σ λᵢ = re tr`, `Σ log λᵢ = log re det` |
| `Matrix/Eigenvalues/SpectralSumDeriv` | dominated differentiation of `n ↦ E[F tr Mⁿ]` (imports `Analysis/MellinDeriv`): `abs_specSum_le`, `abs_specSum_id_le`, `hasDerivAt_integral_mul_specSum_rpow` (continuous `M` with spectra in a window `[a,b]`, `0 < a`, bounded measurable weight `F`, every `n₀`) |
| `Matrix/Eigenvalues/UnitaryInvariant` | `IsSpectral f` (unitary invariance), same charpoly ⇒ unitarily similar, `f(MM†) = f(M†M)`, `eig_mul_conj_eq` |
| `Matrix/Eigenvalues/Diagonalization` | spectral theorem `spec_eq`, `conjDiag U x = U diag(x) U*` (`conjDiag_mul_conjDiag`, `trace_conjDiag`, …), the projections `eigProj` onto the eigenvectors, `re tr X = Σ λᵢ` (`re_trace_eq_sum_eigenvalues`), the frame `F` of a PSD matrix and Gram-word traces |
| `Matrix/Positive/Loewner` | Loewner-order micro-lemmas: quadratic forms (Cauchy-Schwarz `abs_re_quad_le`), eigenvalue/diagonal bounds (`psd_sub_of_eig_ge/le`), `-c ⪯ H ⪯ c ⇒ H² ⪯ c²`; `X ≻ 0 ⇒ X ⪰ r > 0` (`exists_pos_posSemidef_sub_smul_one_of_posDef`); convex combinations of positive definite matrices (`posDef_sum_smul_one`) |
| `Matrix/Eigenvalues/TracePower` | Peierls-Jensen, monotonicity of `tr Xⁿ`, `tr Xⁿ = Σ λᵢⁿ`, PSD Minkowski/Hölder |
| `Matrix/Positive/AffineInvariantForm` | affine-invariant form `affSq X E = re tr(X⁻¹ E X⁻¹ E)` and its diagonal formula |
| `Matrix/Functions/Log` | `mlog`, resolvent `(H + u)⁻¹`, `log x = ∫₀^∞ (1/(1+u) - 1/(x+u)) du`, matrix path formula |
| `Matrix/Eigenvalues/KyFan` | (Mathlib only) Ky Fan's inequality for the sorted eigenvalues of a sum of Hermitian matrices (`sum_eigenvalues₀_add_le`), the Fiedler determinant bound `∏ (λ↓ᵢ(A) + λ↓ᵢ(B)) ≤ det(A + B)` for positive definite `A, B` (`prod_eigenvalues₀_add_le_det`) |
| `Entropy/Klein` | von Neumann entropy `vnEntropy`, `vnGradSq`, Klein's inequality, `Drel`, two-sided Klein bound `klein2`, state-dependent Loewner modulus `vnEntropy_loewner` |
| `Matrix/Functions/SquareRoot` | the square root `msqrt X = cfc √ X`: `√X √X = X`, `√X ⪰ 0`, uniqueness (`msqrt_eq_of_sq`), agreement with `CFC.sqrt` (`msqrt_eq_cfc_sqrt`), `commute_msqrt` |
| `Matrix/Functions/FourthRoot` | (Mathlib only) `exists_fourth_root`: `σ = P⁴` for positive definite `σ`, with `P` commuting with everything that commutes with `σ`; `re_trace_mul_sq_le`: `(re tr(CB))² ≤ tr(CC†) tr(B†B)` for any index type |
| `Matrix/Functions/OperatorJensen` | the square root is operator monotone and concave (`posSemidef_msqrt_sub_of_sq_le`, `posSemidef_msqrt_convex_sub`); Schwarz inequality for positive maps (`posSemidef_map_sq_sub`), `Ψ(√ρ) ⪯ √(Ψ ρ)` (`posSemidef_msqrt_map_sub`) |
| `Matrix/BlockDiagonal` | matrices on a direct sum `Σ x, K x`: `M = Σ_x ι_x M_x ι_x†` (`blockDiagonal'_eq_sum_incl`), positivity and square root block by block (`msqrt_blockDiagonal'`) |
| `Entropy/Gradient` | gradient `gradS` of the entropy, sandwich norm `sandwichNormSq`, Klein's inequality in gradient form `klein_grad`, Jensen for entrywise matrix integrals |
| `Matrix/PartialTrace` | (Mathlib only) partial traces on a bipartite index `ι × κ`: `ptraceRight` (trace out the right factor) and `ptraceLeft`; linearity, `trace_ptraceRight`, `ptraceRight_conjTranspose`, `ptraceRight_kronecker : ptraceRight (A ⊗ₖ B) = tr B • A`, `ptraceRight_kronecker_one_mul_mul : ptraceRight ((A ⊗ₖ 1) * M * (A' ⊗ₖ 1)) = A * ptraceRight M * A'`, `trace_kronecker_one_mul`, entry formulas `kronecker_one_mul_apply` and relatives, `ptraceLeft_kronecker_one_conj` (the trace over the left factor ignores conjugation by `A ⊗ 1` with `A' A = 1`); each statement has its mirror for `ptraceLeft` (Mathlib has no partial trace at the pinned revision) |
| `Matrix/Pivots/SchurPivot` | top-left blocks `topLeft`, `colAbove`, Schur pivot `schurPivot`, extension by zero from the block, continuity of `U ↦ π_k(U D U†)` |
| `Matrix/Pivots/Cholesky` | `pivots` as minor ratios, QR (`exists_QR`), `pivotTransform`, Haar peeling `pivotTransform_peel`, Schur complement `HC.schurC` |

### Haar
The first eight modules are listed in import order (`Basic`, `Conj`, `MatrixIntegral`, `Commutant`, `Index`, `Twirl1`, `Twirl2Operator`, `Twirl2`); in these modules the commutant, the invariance principle and the degree-1 and degree-2 twirls are stated for any finite index type, with the `Fin d` forms as corollaries (section 2, "Any finite index type"); the trace corollaries stay `Fin d` (end of section 4.13).

| Module | Provides |
|---|---|
| `Haar/Basic` | `UG`, `UGι`; compactness, nonemptiness and second countability of `UGι ι` (`instCompactSpaceUGι`, ...; they apply to `UG d`); `haarU` and `haarι ι` (`haarU_eq_haarι` is `rfl`) with all invariance instances, right and inversion invariance from the generic `map_mul_right_of_haar_prob`, `inv_of_haar_prob` (any Haar probability measure on a compact group; `haarU_map_mul_right` is a corollary), integrability, determinants of unitaries |
| `Haar/Conj` | `cjι` for any finite index type (`trace_cjι`, `cjι_cjι`, `continuous_cjι`) and `cj` (`cj_eq_cjι` is `rfl`): multiplicativity, linearity, trace invariance, continuity, positivity and Hermiticity, the inversion bridge `integral_cj_comp` to `U† X U` |
| `Haar/MatrixIntegral` | `mint` (any finite index type) and its linearity lemmas (`mint_mul_left`, `trace_mint`); `trace_integral_entrywise` (`tr ∫ G = ∫ tr G`) and `mul_integral_entrywise` (`A * ∫ G = ∫ A * G`), the explicit-integral forms of the two `mint` lemmas; `integral_conj_invariant_of_integrable` (left-translation principle: if `R F(U) R† = F(V U)` for all `U`, the entrywise integral `I` of `F` over any group with a left-invariant measure is fixed under conjugation by `R`, `R I R† = I`, so it commutes with `R` when `R` is unitary; any finite index type, integrable entries) and its form for `haarU` (`integral_conj_invariant`); used by `Index`, `Twirl1`, `Twirl2Operator` and `Weingarten/Basic` |
| `Haar/Commutant` | for any finite index type: special unitaries (`reflectU`, `permU`, `phaseU`, `rotU`), the scalar commutant `eq_smul_one_of_comm_unitaryι` (no hypothesis on `ι`), the commutant of `U ⊗ U` (`swapOp`, `support_of_invariant`, `eq_of_invariantι`, `2 ≤ card ι`); the `Fin d` forms `eq_smul_one_of_comm_unitary`, `eq_of_invariant` |
| `Haar/Index` | the Haar layer for any finite index type (imports `Haar/Commutant`, `Haar/Conj`, `Haar/MatrixIntegral`, `Matrix/Basic`): `integral_conj_invariantι` (the `haarι` form of `integral_conj_invariant`), the degree-1 twirl `twirlι` with `twirlι_conj_invariant`, `trace_twirlι` and `twirlι_eq : twirlι ι X = (tr X / card ι) • 1` (no hypothesis; direct proof by `eq_smul_one_of_comm_unitaryι`), and transfer along an equivalence: `reindexUG e : UGι ι ≃* UGι κ` (continuous) with `map_reindexUG_haarι`, `reindexUG_measurePreserving`, `integral_reindexUG`, `reindex_cjι` (no module of the library uses this family; it is documented API with audit lines) |
| `Haar/Twirl1` | degree-1 twirl `∫ U X U†` on `Fin d`: `twirl` (`twirl_eq_twirlι` is `rfl`), `twirl_conj_invariant`, `trace_twirl`, `twirl_eq` (corollaries of the `ι` forms of `Haar/Index`) and the trace corollaries |
| `Haar/Twirl2Operator` | degree-2 twirl of an arbitrary operator on `ℂ^ι ⊗ ℂ^ι`, `twirl2_operatorι` (`2 ≤ card ι`), and `twirl2_operator` for `ι = Fin d`, by the commutant argument (`eq_of_invariantι`); a second, independent proof from the Weingarten formula is `twirl2_operator_of_weingarten` in `Weingarten/Degree2`; `conjTranspose_swapOp` |
| `Haar/Twirl2` | degree-2 twirl in product form for any finite index type (`twirl2gι`, `twirl2ι`; `twirl2gι_eq`, `twirl2ι_eq`, `twirl2ι_traceless`, the case `X = A ⊗ B` of the operator form) and its `Fin d` forms (`twirl2g`, `twirl2`, `rfl` bridges `twirl2g_eq_twirl2gι`, `twirl2_eq_twirl2ι`; `twirl2g_eq`, `twirl2_eq`, `twirl2_traceless`); the master trace integrals (`Fin d`) in the `U† X U` and `U X U†` conventions |
| `Haar/Twirl2Real` | real and Hermitian corollaries of degrees 1 and 2 (`integral_re_trace_conj*`, `integral_trace_conj_sq_real`, `trace_herm_sq_re_nonneg`) |
| `Haar/Twirl3` | degree-3 moments of `U diag(c) U†` for `Σc = 0` (`Rqc.Cubic`), read off the Weingarten formula (`m3_eq`) |
| `Haar/DiagMoments` | degree-2/3/4 moment tables for the diagonal and off-diagonal entries, each moment stated once with named constants (`Rqc.DiagMoments`) |
| `Haar/RowDirichlet` | a Haar row has Dirichlet(1,…,1) squared moduli; Dirichlet moments |
| `Haar/TensorPower` | `tpowι k A = A^{⊗k}` for any finite index type, and `tpowRepι`, the representation `U ↦ U^{⊗k}` |
| `Haar/GroupTwirl` | `groupTwirl μ π X = ∫ π(g) X π(g)ᴴ dμ` for a continuous unitary representation of a compact group: the Hilbert–Schmidt projection onto the commutant (`isHSProjection_groupTwirl`, `groupTwirl_eq_self_iff`); twirls of commuting representations commute (`groupTwirl_comm_of_commute`); the direct sum `sigmaRep` of representations |
| `Haar/DegreeFiltration` | if a measure `ν` on `U(ι)` shrinks every traceless operator on `j` copies by `c j`, `1 ≤ j ≤ k`, then `∫ F dν` and `∫ F dHaar` differ by at most `(Σ_j dim_j · c j) ∫ F dHaar` for every nonnegative `F` of degree `k` (`abs_integral_sub_haar_le`, `abs_integral_sub_haar_le_pow`, `abs_integral_normSq_sub_haar_le`) |
| `Haar/LowDegree` | the part of degree at most `s` of a unitary representation: `lowDegree s π` is an orthogonal projection (`isHSProjection_lowDegree`), described by coefficient functions; `s = 0` is the Haar twirl; if averaging over `ν` contracts traceless operators on `j` copies for `s < j ≤ t`, it contracts matrices without low-degree part, for every representation of degree `t` (`hsN_groupTwirl_le_of_lowDegree_eq_zero`) |
| `Haar/NegativeMoment` | negative moments of the squared weight that a two-qubit Haar gate puts on the Pauli matrices of the first qubit: `lintegral_gateXi_rpow_neg_le` (`t < 1/2`), convex combinations, and `lintegral_add_mul_gateXi_rpow_neg_512` |
| `Haar/IntegrationByParts` | the mean over the unitary group of the derivative of a function along `g exp(iθK)`, `K` Hermitian, is zero (`Poincare.integral_deriv_path_eq_zero`) |
| `Haar/GateRoot` | for a quadratic form `Q(g)` in nearly commuting operators whose coefficients come from a Haar gate on two sites (`IsGateForm`): the average of `(L + v'/A + B v Q(g))^(-1/512)` is at most `κ^(-1/512) (L + v)^(-1/512)` for every `κ < λ B ≤ 1` and large `L`, where `λ` bounds the negative moments of the gate (`gate_root_const_site`); for two qubits, with an absolute constant `κ > 2^(-7/9)`, at most `κ^(-1/512) (L + v')^(-1/4608) (L + v)^(-1/576)` (`exists_gate_root_const`) |
| `Haar/FourSymmetries` | every unitary matrix is a phase times a product of four symmetries `1 - 2 p`, which can be chosen measurably (`exists_measurable_four_symmetries`) |
| `Haar/RandomAngle` | negative moments of `α + re (ζ e^(iφ))` over a uniform angle in `[0, θ]`: at most `30 θ^(-1/2)` times the value at any angle (`lintegral_negPow_angle_le`, sums of squares: `lintegral_negPow_sum_angle_le`) |

**`Haar/Mixed/`**: twirls over `U^{⊗p} ⊗ Ū^{⊗p'}` (for `Mixed/Twirl11*`: `U ⊗ Ū`).

| Module | Provides |
|---|---|
| `Haar/Mixed/Commutant` | the commutant of `U^{⊗p} ⊗ Ū^{⊗p'}` is spanned by the partially transposed permutation operators `mixedPermOp` (`inRepCommutant_mixedRep_iff_mem_span`); the pair operators `pairOp`, their sum `pairSum`, the projector `pairKerProj` onto their common kernel |
| `Haar/Mixed/Pairing` | the sum of the pairing projectors is at least `1 − (p + p' − 2)/d` on its support (`posSemidef_pairSum_sub_pairKerCompl`, `pairKerCompl_le_pairSum_div`) |
| `Haar/Mixed/IndependentTwirl` | `mixedCE` (the twirl over `U^{⊗p} ⊗ Ū^{⊗p'}`) and `indepCE` (independent `U`, `V`) with a spectator; `F(Ω_{ij}) = I/d²` (`indepCE_pairOp_kron_one`); the index bound `posSemidef_smul_indepCE_sub`; the commutant of `π ⊗ 1` block by block (`inRepCommutant_kronRep_one_iff`) |
| `Haar/Mixed/SymmetrizedSlot` | `symSlot M = Σ_m (M on slot m)` commutes with the commutant of `U^{⊗k}`; `pairSum ⊗ 1` commutes with every operator fixed by `indepCE` (`commute_pairSum_of_indepCE`) |
| `Haar/Mixed/Twirl11` | `∫ tr(M (U ⊗ Ū) τ (U ⊗ Ū)†) dU` for any finite index type (`integral_trace_mixed11`), the EPR operators `eprOp`, `splitEprOp` |
| `Haar/Mixed/Twirl11Operator` | the same twirl as an operator (`mixTwirl11_eq`); a spectator drops out of a twirl (`mint_conj_submatrix_kron_one`) |

### Haar/Weingarten (namespace `Rqc.Weingarten`; the degree-`k` calculus, section 4.5)
| Module | Provides |
|---|---|
| `Weingarten/Basic` | conventions (`Idx`, `tpow`, `permOp`, `InCommutant`, `twirlK`, `gram`, `Wg`); algebra of `tpow` and `permOp`; closure of `InCommutant`; `twirlK_inCommutant`, `twirlK_eq_self`, `trace_mul_twirlK`; the pairing with a matrix unit and the moments `trace_conjTranspose_permOp_mul_single`, `twirlK_single_apply`; for all `d`, `k`: `gram_symm`, `Wg_symm`, `gram_mul_left`, `Wg_mul_left`, `Wg_apply_eq_Wg_one` |
| `Weingarten/PermCycles` | cycle counts on any finite type (Mathlib-only): `σ.partition.parts.card` as the number of `SameCycle` classes (`card_quotient_sameCycle`) and as `cycleType.card + #fixed points`; `card_fun_comp_perm_eq` (`#{f : α → β // f ∘ σ = f} = |β| ^ #cycles`); invariance under `permCongr`; `card_parts_partition_removeNone` (deleting `none` from its cycle loses a cycle iff it is fixed); `card_isSwap` (`Fin t` has `t choose 2` transpositions) |
| `Weingarten/Gram` | `linearIndependent_permOp` (`k ≤ d`); the converse for `d < k` (`sum_sign_smul_permOp_eq_zero`: the antisymmetrizer vanishes; `not_linearIndependent_permOp`, `not_isUnit_gram`), hence `linearIndependent_permOp_iff` and `isUnit_gram_iff : IsUnit (gram d k) ↔ k ≤ d`; `gram = Bᴴ B`, `posDef_gram`, `isUnit_det_gram`, `Wg_mul_gram_of_le`, `gram_mul_Wg_of_le`, `posDef_Wg`; `gram_eq_pow_numCycles` (`gram d k σ τ = d ^ numCycles (σ⁻¹ * τ)`); `numCycles` through Mathlib's `cycleType` and `partition` (`numCycles_eq_card_parts_partition`); the cases `k = 1, 2` (`gram_k1`, `Wg_k1`, `gram_k2_apply`, `Wg_k2_apply`) |
| `Weingarten/Lie` | the infinitesimal action `lieAct k E` of `𝔲(d)` on `(ℂ^d)^{⊗k}` as the derivative of `tpow k` along curves of unitaries (`hasDerivAt_tpow_apply`), and `InCommutant.lieAct_comm`; the velocities of the curves of unitaries through `1` span all matrices (`mem_of_unitary_curves`); the entries of `lieAct k (single a b 1)` |
| `Weingarten/Formula` | the Weingarten formula `twirlK_eq_sum_Wg` and the moment formula `integral_prod_mul_prod_star` through `Wg` (`k ≤ d`); the cases `integral_mul_star_k1`, `integral_prod_mul_prod_star_k2` |
| `Weingarten/FormulaIndex` | the Weingarten formula for an index type `ι ≃ Fin d`, `t ≤ d` (`groupTwirl_tpowRepι_eq_sum`, for the twirl `groupTwirl (haarι ι) (tpowRepι t ι)`); the permutation operators `permOpι ι σ` on `t` copies of `ℂ^ι`, which commute with `tpowι t V` (`tpowι_mul_permOpι`) and are linearly independent for `t ≤ d` (`eq_zero_of_sum_mul_permOpι`) |
| `Weingarten/FirstCopyTwirl` | the Haar twirl of the first of `t + 1` copies: `Y ≤ (t+1)² · E₀ Y` for `Y ⪰ 0` that commutes with all `U^{⊗(t+1)} ⊗ 1` (`posSemidef_sq_smul_firstCopyTwirl_sub`), in every dimension |
| `Weingarten/Polarization` | `tensorProd A` (`⊗_m A_m` of `k` matrices), `permOp_mul_tensorProd_mul_permOp` (`P_σ (⊗_m A_m) P_σ⁻¹ = ⊗_m A_{σ⁻¹ m}`), the polarization identity `sum_perm_tensorProd_eq_polarization` (`Σ_S (-1)^{k-\|S\|} tpow k (Σ_{m∈S} A_m) = Σ_π ⊗_m A_{π m}`, by inclusion–exclusion over self-maps of `Fin k`: `sum_superset_neg_one_pow`, `sum_surjective_eq_sum_perm`), and `mem_span_tpow_of_commute_permOp` (an operator commuting with all `permOp d σ` is a combination of `tpow k A`; all `k`, `d`) |
| `Weingarten/Newton` | slot operators `slotOp m A` (`A` in slot `m`; `slotOp_comm`, `slotOp_pow`), `lieAct_eq_sum_slotOp`, `tpow_eq_prod_slotOp`, and via Newton's identities `commute_tpow_of_commute_lieAct` (commuting with every `lieAct k E` implies commuting with every `tpow k A`) and `InCommutant.tpow_comm` (a commutant element of `U^{⊗k}` commutes with `A^{⊗k}` for every matrix `A`; all `k`, `d`) |
| `Weingarten/LieIndex` | the infinitesimal action `lieActι` for any finite index type (`lieActι_one`, `conjTranspose_lieActι`, `lieActι_commutator`); what commutes with `φ(U)^{⊗r}` for all unitaries `U` commutes with the infinitesimal action of every `φ(M)` (`lieActι_comm_of_unitary`), and back to tensor powers (`commute_tpowι_of_commute_lieActι_pow`) |
| `Weingarten/LieOverlap` | the matrices on `α × β` and on `β × γ` generate all matrices on `α × β × γ` as a Lie algebra if `2 ≤ card β` (`mem_of_lie_overlap`) |
| `Weingarten/Casimir` | the action of matrix units on operators on `t` copies, `genAct a b X = [lieActι t e_ab, X]` (`genAct_eq_commutator`), and its Casimir operator `casimir`: self-adjoint, commutes with the action (`casimir_genAct`) and with conjugation by `U^{⊗t}` (`casimir_conj`); `IsTraceless`, the operators all of whose contractions vanish |
| `Weingarten/CasimirWeights` | the inequality on integer weights behind the Casimir bound (`casimir_weight_ge`) |
| `Weingarten/CasimirBound` | on nonzero traceless operators on `t ≥ t₀` copies of `ℂ^N`, `1 ≤ t₀`, `2 t₀ ≤ N`, every Casimir eigenvalue is at least `2 t₀ N − 2 t₀ (t₀ − 1)` (`casimir_ge_of_isTraceless`); for every `t`, at least `t N` (`casimir_ge_card_mul_of_isTraceless`); a lower bound for the eigenvalue from the weight of one nonzero entry of an eigenvector (`le_casimir_of_weight`) |
| `Weingarten/LieAction` | `LieAction ι H`: a unitary representation of `U(ι)` on a Hilbert space with its infinitesimal version `rho`; the Casimir operators `cas`, `casOn e` of the whole index type and of a factor; commutator bound `LieAction.norm_commutator_quadQ_le` for quadratic expressions in `rho` on an eigenspace of `cas` |
| `Weingarten/LieActionCopies` | the action of `U(ι)` on operators on `t` copies as a `LieAction` (`copiesAction`), its Casimir operators and its averages as group twirls; on traceless operators the normalised Casimir operator is at least `t` (`mul_norm_sq_le_re_inner_V`) |
| `Weingarten/SiteCasimir` | conjugation of the Casimir operator of `α × δ₁` by a unitary on `δ₁ × δ₂` (`LieAction.conj_V_site`, qubits: `conj_V_qubit`); comparison of the Casimir operators of nested regions (`V_nestEquiv_le`); orthonormal bases of traceless Hermitian matrices |
| `Weingarten/SiteMoment` | the parts of a traceless operator on two sites that act on one of the sites only, their squared norms, and the derivative of the first of them under conjugation (`sum_dSiteComm`, `siteKappa_le`, `siteKappa_le_self`) |
| `Weingarten/SiteMomentBound` | for a Haar gate on two sites of any dimensions `a, b ≥ 2`: integration by parts (`integral_site_ibp`) and `E u^(-1/4) ≤ (3 b)^(1/2)` for the squared weight `u` on the first site (`lintegral_siteXi_rpow_neg_quarter_le`); for `a = b = q ≥ 3` the constant is `(75 q / 44)^(1/2)`, and the consequence for sums of such weights is `siteMoments_of_three_le` |
| `Weingarten/GateAverage` | the average over one gate on two sites, Haar random or with any other law, of a negative power of a Casimir operator, for any site dimension, from bounds on the negative moments of the gate (`SiteMoments`, `LieAction.integral_conj_le_site`); two qubits: `LieAction.exists_integral_conj_le` |
| `Weingarten/RotationMoments` | `IsSmallRotation θ h`: a product of four rotations `exp (i φ p)`, `p` a projection, `0 ≤ φ ≤ θ`; a law on such rotations of two sites whose negative moments are at most `C θ⁻² b^(1/4)`, `b` the dimension of the second site (`exists_smallRotation_moments`) |
| `Weingarten/RegionGrowth` | a random rotation of `δ₁ × δ₂` raises the normalised Casimir operator of the region `α × δ₁` almost to its value on the whole register, with constants that do not depend on the dimensions (`LieAction.exists_integral_rotation_le`) |
| `Weingarten/SmallRotationCopies` | conjugation by the `d`-th tensor power of a small rotation moves an operator on `d` copies by at most `8 d θ` times its norm, in every dimension (`norm_conj_tpowι_sub_le_of_isSmallRotation`) |
| `Weingarten/CasimirRows` | on `t` copies, for a region of the index type: the Casimir operator `regionCas`, the projections `regionPairProj` that contract one row copy with one column copy, and `rowProj` onto the span of their ranges for one row copy; `Σ_r (1 − rowProj_r)` against `regionCas` (`sum_hsRe_sub_rowProj_le`); three neighbouring regions (`exists_rowProj_threeBlock`) |
| `Weingarten/LowDegreeCasimir` | the Casimir operator of a region on operators of degree at most `s` in it (`hsRe_regionCas_le_of_lowDegree`), and bounds for the sum over all contractions of a row copy with a column copy (`le_sum_regionPairProj_of_lowDegree`, `sum_regionPairProj_le_of_twirl_eq`) |
| `Weingarten/ContractionForm` | the quadratic form of a contraction is `1/N` times the squared norm of the traced matrix (`hsRe_contraction`, `hsRe_regionPairProj_eq`) |
| `Weingarten/RowOverlap` | `rowOverlap e r`, the sum over all column copies of the contractions of row copy `r` of a region: between `0` and `1 + (t − 1) / N` (`hsRe_rowOverlap_le`), and the sum over `r` is `t` minus half of the normalised Casimir operator up to `t (t − 1) / N` (`le_sum_hsRe_rowOverlap`); the Casimir operator as `K X + X K − 2 Σ S X Sᴴ` (`regionCas_eq_kraus`) |
| `Weingarten/TwoRegions` | `normCas t e`, the normalised Casimir operator of a region on `t` copies; for disjoint regions `A, B, C` with `N = N_B`: `V_ABC ≤ V_AB + V_BC + 8 t² / N` (`re_inner_normCas_union_le`) and `‖[V_AB, V_BC]‖ ≤ 40 t⁴ / N` (`norm_commutator_normCas_le`) |
| `Weingarten/SiteRegions` | the results of `CasimirRows` for regions given by sets of sites of a register (`hsRe_rowProj_sites_sub_le`) |
| `Weingarten/TracelessTwirl` | conjugations by `U^{⊗t}` and their averages preserve traceless operators (`IsTraceless.groupTwirl_comp`); the Haar average of a traceless operator on `t ≥ 1` copies is `0` |
| `Weingarten/AllDegrees` | the first fundamental theorem for all `k`, `d` (`exists_eq_sum_permOp`, `mem_span_permOp`, `inCommutant_iff_mem_span`; proof by the bicommutant theorem), and the Weingarten and moment formulas in Gram-system form (`twirlK_eq_sum_of_gram_mulVec_eq`, `integral_prod_mul_prod_star_of_gram_mulVec_eq`, with solvability `exists_gram_mulVec_eq`, `exists_gram_mulVec_eq_indicator`); the span of the permutation operators is a unital `ᴴ`-closed subalgebra (`mul_mem_span_permOp`, `conjTranspose_mem_span_permOp`) |
| `Weingarten/InvariantForm` | sesquilinear forms and functionals on operators on `ℂ^ι ⊗ ℂ^ι` that are invariant under conjugation by `U ⊗ U`: on the operators `Z` with `swapOp * Z = Z * swapOp = ε Z`, `ε = ±1`, and vanishing partial trace (`IsTracelessSym ε`) an invariant form is a multiple of the trace form, and it vanishes between the two types (`invariant_form_scalar`); an invariant functional vanishes on `Z` with `tr Z = tr (swapOp * Z) = 0` (`invariant_functional_eq_zero`); the first fundamental theorem for any finite index type, entrywise (`exists_apply_eq_sum_perm`) |
| `Weingarten/Degree2` | bridge to the `Fin d × Fin d` operator API: `idxTwoEquiv`, `reindex_tpow_two` (`= A ⊗ₖ A`), `reindex_permOp_swap` (`= swapOp`), `reindex_permOp_one`, `reindex_twirlK_two`, and `twirl2_operator_of_weingarten` (a second proof of `twirl2_operator`) |
| `Weingarten/Degree3` | the case `k = 3` written out (`3 ≤ d`): `cycles3`, `numCycles_fin_three` (`numCycles` on `Perm (Fin 3)`), `gram_k3_apply` (`d³`, `d²`, `d`), `wg3` and `Wg_k3_apply : Wg d 3 σ τ = wg3 d (σ⁻¹ * τ)`, `sum_wg3`, `integral_prod_mul_prod_star_k3`, `twirlK_k3`; the sixth moment of an entry (`integral_norm_pow_six`) and the third moments of `U diag(c) U†` (`integral_cj_diagonal_pow_three`; for `Σ c = 0`, `twirlK_k3_tpow_diagonal_apply`, used by `Haar/Twirl3`) |

### Haar/Poincare (all in `Rqc.Poincare`)
| Module | Provides |
|---|---|
| `Poincare/ShortLog` | every unitary is `exp(iH)` with a *short* Hermitian `H` (`exists_short_log`, constant `Bd`) |
| `Poincare/Path` | paths `U exp(iθK)`, for any finite index type: group law, derivative, continuity |
| `Poincare/Coupling` | geodesic coupling: `varU f ≤ Bd d/(2(d²-1)) ∫ tr Φ²` for a path gradient `Φ` (`PathGrad`) |

### Spectral
| Module | Provides |
|---|---|
| `Spectral/PowerSums` | `p c j = Σ cᵢʲ`, `ε c = ‖c‖`, `κ d c = d p₂/(d²-1)` and their elementary bounds (`κ_nonneg`; from the one estimate `κ_le_sq_div : κ ≤ d²/(d²-1) · ε²`, `2 ≤ d`, the corollaries `κ_le_mul` (any constant `C ≥ d²/(d²-1)`), `κ_le_four_thirds` (`κ ≤ (4/3) ε²`) and `κ_le_two`) |
| `Spectral/Alternant` | alternants, Vandermonde ratios, `staircase`, `shift`, `alternantPsi`, `rpowSum`, node shift, Pieri steps, `master_pointwise`, `cm` |
| `Spectral/Labels` | labels `δ + n eₘ` (`emLabel`) and `δ + μ` (`partLabel`) |
| `Spectral/CharFormula` | `p₂² = s₄ - s₃₁ + 2s₂₂ - s₂₁₁ + s₁₁₁₁` as alternants; Weyl dimensions `n_μ` |
| `Spectral/Psi` | `psi` as a pivot transform, the statement `HarishChandra d`, density of simple spectra (`eq_of_simple`, `exists_diag`), degree-2 alternant identities |
| `Spectral/Pieri` | the Pieri rule for power sums with an arbitrary base label (imports `HarishChandra/Assembly` only): `alt_ratio_eq_psi` (Harish-Chandra at simple spectrum: `a_α(y)/a_δ(y) = (Δ(α)/Δ(δ)) ψ_α(diag y)`), `cLab α = Δ(α)/Δ(δ)` and `altRatio α X = cLab α · ψ_α(X)`, the alternant ratio `a_α/a_δ` extended from simple spectra to every `X ≻ 0` (the Schur polynomial of the eigenvalues for `α = δ + μ`; `altRatio_diag`, `altRatio_staircase`); **`pieri`**: `specSum (x ↦ xⁿ) X * altRatio α X = Σₘ altRatio (shift α n m) X` for `X ≻ 0`, every label `α`, every real `n` (`pieri_simple` for simple spectra); the weight `tr X` of the project libraries, `specSum_id_eq_altRatio` (`tr X = altRatio (δ+e₁) X`, `d = k+1`); base `δ` is `Spectral.master` in `Spectral/Master` (`cLab (shift δ n m) = Spherical.cm d m n`) |
| `Spectral/Master` | (imports `Spectral/Pieri`) `master_simple`, `master`: the case `α = δ` of `pieri_simple`, `pieri` (three lines each); the degree-2 and degree-4 spherical expansions (`deg2_simple`, `trace_sq_eq_psi`, `specSum_sq_eq_psi`, `deg4_simple`, `specSum_sq_sq_eq_psi`); the weight `(tr X)²` of the project libraries, `trace_sq_eq_altRatio` (`(tr X)² = altRatio (δ+(2)) X + altRatio (δ+(1,1)) X`, `d = k+2`); the label derivative `hasDerivAt_psi_shift_gen` (`n ↦ ψ_{α+neₘ}(X)` at any `n₀`, via `hasDerivAt_integral_mul_rpow`), with `continuous_pivot_cj`, `prod_rpow_shift_sub` (positive pivots), `prod_rpow_shift_sub_erase` (any real `p`: shifting the label at `m` changes only the `m`-th factor), `psi_shift_eq_integral` |
| `Spectral/PartitionPivots` | the labels `lab2`, `lab11`, `labM2`, `labM11` (`δ + (2)`, `δ + (1,1)` and their shifts `+ n eₘ`), the identities `labM2_zero_one`, `labM2_one_one`, `labM11_zero_one`, `labM11_two_one` (the labels one step above `(3)`, `(2,1)`, `(1³)`) and the pivot forms `psi_labM2_eq`, `psi_labM2_zero_eq`, `psi_labM11_eq`, `psi_labM11_one_eq` of `ψ` at these labels (used by `Monitored/EntropyRates/Coefficient/*` and `Monitored/ExactEntropy/OneStep/Zeta3`) |

### Spectral/HarishChandra (proof of `Rqc.HC.harishChandra`)
| Module | Provides |
|---|---|
| `HarishChandra/BoxIntegral` | `∫_box det[f_l(ν_j)] = det[∫ f_l]`, telescoping to an alternant |
| `HarishChandra/Secular` | secular map `phiW`, Jacobian `Δ⁺(ν)/Δ⁺(z)`, Dixon-Anderson, spectrum of a compression |
| `HarishChandra/Peel` | Haar peeling `psi_peel`; the block-diagonal unitary `embedU` |
| `HarishChandra/Assembly` | induction on `d`: `harishChandra` |

### Entropy (quantum relative entropy, conditional expectations; any finite index type)
| Module | Provides |
|---|---|
| `Entropy/Basic` | states `stateSet`; `S(ρ) = Σ η(λᵢ)`; entropy increase under positive unital trace-preserving maps (`vnEntropy_le_map`); concavity and mixture bounds (`vnEntropy_mix_ge`, `vnEntropy_mix_le`, `Drel_mix_le`); the Loewner modulus `vnEntropy_loewner_log` (`a X ⪯ Y ⪯ b X ⇒ |S X − S Y| ≤ (1 − a/b) log d`) and `0 ≤ S ≤ log d` (`vnEntropy_nonneg_le_log`); convexity of `D(ρ‖·)`; continuity; the density device `mixId`, `le_of_le_on_posDef` |
| `Entropy/Tangent` | resolvent identities; the tangent inequality `re tr(ρ(log τ − log ω)) ≤ ⟨ρ, Γ_ω⁻¹(τ − ω)⟩` (`re_trace_mul_mlog_sub_le`); the BKM inner product `bkmInner` and norm `bkm` with Cauchy–Schwarz, the triangle inequality `sqrt_bkm_add_le`, `Drel_sub_Drel_le`; weight comparison `bkm_le_mul_of_le` (Gao–Rouzé Lemma 2.1); operator antitonicity of the inverse |
| `Entropy/Chi2` | χ² bounds in the BKM norm: `bkm_sub_le_Drel : ‖ρ − ω‖²_ω ≤ 2C · D(ρ‖ω)` for `ρ ≤ Cω`, `Drel_le_bkm`; contraction `bkm_map_le` of the BKM norm by maps bimodular over the range of a CE; `bkmInner_map_comm`; `bkm_sum_le : ‖Σ_{k∈s} Z_k‖²_ω ≤ \|s\| Σ ‖Z_k‖²_ω` |
| `Entropy/BkmPath` | the relative entropy as an integral along the segment: `D(ρ‖τ) = ∫₀¹ (1 − t) ‖ρ − τ‖²_{ρ_t} dt` in the BKM norm (`Drel_eq_integral_bkm`) |
| `Matrix/Functions/NegativePart` | the negative trace `tr₋` (`negTrace`): spectral and variational forms, convexity, monotonicity under positive trace-nonincreasing maps (`negTrace_map_le`) |
| `Entropy/TraceJensen` | trace Jensen inequality `re tr(Ψ A log Ψ A) ≤ re tr Ψ(A log A)` for positive unital `Ψ` (`re_trace_mul_mlog_map_le`) |
| `Entropy/Frenkel` | Frenkel's integral formula `D(ρ‖σ) = re tr(ρ − σ) + ∫ tr₋((1 − t)ρ + tσ) dt/(\|t\|(t − 1)²)` (`Drel_eq_frenkel`), data processing for positive trace-preserving maps (`Drel_map_le`), joint convexity (`Drel_convex_comb_le`) |
| `Entropy/DPI` | data processing `D(Φρ‖Φσ) ≤ D(ρ‖σ)` for unital maps and conditional expectations (`Drel_map_le_of_unital`, `IsCondExp.Drel_le`), joint convexity for finite sums (`Drel_sum_smul_le`), `IsCondExp.mlog_mem`, `IsCondExp.cfc_mem_fixed`, the chain rule `Drel_listProd_le : D(ρ‖E₁ ⋯ E_m ρ) ≤ Σᵢ D(ρ‖Eᵢ ρ)` |
| `Entropy/Pinsker` | binary, quantum (effect and POVM forms) and classical Pinsker inequalities (`two_mul_sq_re_trace_sub_le_Drel`, `tv_povm_le_sqrt_Drel`, `half_sum_abs_eigenvalues_le_sqrt_Drel`, `classical_pinsker`); the measurement channel `povmMap` |

**`Entropy/JensenShannon/`**: Jensen–Shannon divergence and the unnormalized relative entropy.

| Module | Provides |
|---|---|
| `Entropy/JensenShannon/Basic` | the quantum Jensen–Shannon divergence `qjs` and the S-divergence `sdiv` (definitions, symmetry) |
| `Entropy/JensenShannon/SDivergence` | Sra's theorem: `√sdiv` is a metric on positive definite matrices (`sqrt_sdiv_triangle`), via congruence invariance `sdiv_conj` and the Fiedler bound; `sdiv_nonneg` |
| `Entropy/JensenShannon/Metric` | Virosztek's reduction `qjs ρ σ = ∫₀^∞ sdiv (ρ + t) (σ + t) dt` (`qjs_eq_integral_sdiv`, `qjs_eq_trace`) and the triangle inequality `sqrt_qjs_triangle` for positive definite matrices |
| `Entropy/JensenShannon/Bounds` | comparison with the relative entropy: `qjs_map_le_of_unital` (data processing), `two_mul_qjs_le_Drel`, `Drel_le_mul_qjs : D(ρ‖σ) ≤ 8(c + 1) JS(ρ, σ)` for `ρ ≤ cσ`, `sqrt_qjs_le_sum_Ico` |
| `Entropy/JensenShannon/LogBound` | logarithmic comparison through the BKM path formula: `Drel_le_log_mul_Drel_mid : D(ρ‖σ) ≤ (5 + (26/5) log c) D(ρ‖½(ρ+σ))` and `Drel_le_log_mul_qjs : D(ρ‖σ) ≤ (10 + (52/5) log c) JS(ρ, σ)` for `ρ ≤ cσ` (replaces the linear constant `8(c + 1)` of `Drel_le_mul_qjs` where `c` is large) |
| `Entropy/JensenShannon/Corner` | blocks positive definite on a projection (`PosDefOn`); the unnormalized relative entropy `drelU` (`drelU_nonneg`); the inequalities for `JS` and `D` on such blocks; subadditivity and homogeneity of `JS`; `qjs_le_two_mul_add` |
| `Entropy/JensenShannon/Route` | `JS(ρ, E ρ)` for conditional expectations related by a unitary, from the triangle inequality for `√JS` (`sqrt_qjs_route`, `sqrt_qjs_cjι_le_two`) |
| `Entropy/JensenShannon/Skew` | `m · JS(X, ω) ≤ t₀ · D̃(Z‖ω)` for `ω = (1 − t₀) X + t₀ Z`, `2^m t₀ ≤ 1/2` (`qjs_skew_le`) |
| `Entropy/JensenShannon/SkewHellinger` | the same with a Hellinger term and a factor of order `t₀²`: `(1 + R) JS(X, ω) ≤ re tr(√Z − √X)² + (4/(1 + R)) D̃(Z‖ω)` for `t₀ = 1/(1 + R)`, `R ≥ 1` (`one_add_mul_qjs_skew_le`) |
| `Entropy/JensenShannon/Hellinger` | `D̃(X‖Y) ≤ 6 JS(X, Y) + log c · re tr(√X − √Y)²` for `X ≤ c Y`, `c ≥ 1` (`drelU_le_six_qjs_add_log_mul_hell_of_one_le`) |

**`Entropy/Weighted/`**: Divergences with a matrix weight.

| Module | Provides |
|---|---|
| `Entropy/Weighted/Klein` | `D̃(W x‖W y) = re tr(W f(x, y))` for a weight `W` commuting with `x, y` (`drelU_mul_of_commute`, `qjs_mul_of_commute`; `f` is `drelDens`), monotonicity in `W`, blocks cut out by a commuting projection |
| `Entropy/Weighted/Divergence` | `re tr(W f(x, y))` for `W ⪰ 0` commuting with `y` only: nonnegative (`wdiv_nonneg`), jointly convex (`wdiv_sum_smul_le`), contracted by group twirls that commute with `W` (`wdiv_groupTwirl_le`) |
| `Entropy/Weighted/Hellinger` | the same for the weighted squared Hellinger distance `whell W x y = re tr(W (√x − √y)²)`; triangle inequality (`whell_triangle`) and `whell ≤` the weighted divergence (`whell_le_wdiv`) |
| `Entropy/Weighted/Twirl` | a group twirl of the first argument only moves onto the weight, which need not be invariant (`wdiv_groupTwirl_left_le`, `whell_groupTwirl_left_le`) |
| `Entropy/Weighted/Bounds` | upper bound for `re tr(K² f(x, y))` by traces, with a free parameter (`re_trace_mul_drelDens_le`), and the bounds on its terms for `x ⪯ c y` and `K² ⪯ 1`; `whell_eq` |
| `Entropy/Weighted/HellingerDrel` | `tr (√x − √(E x))² ≤ D(x‖E x)` for a conditional expectation `E` and every `x ⪰ 0` (`hell_le_Drel_of_posSemidef`) |

**`Entropy/Factorization/`**: Relative entropy to a conditional expectation, bounded by a sum over other conditional expectations.

| Module | Provides |
|---|---|
| `Entropy/Factorization/BlockFactor` | block factorisation (replacement for Gao–Rouzé Cor. 5.5): `D(ρ‖Fρ) ≤ (4K/M) Σᵢ D(ρ‖Eᵢ ρ)` from a Hilbert–Schmidt contraction of `M⁻¹ Σᵢ Eᵢ − F` (`Drel_condExp_le_avg`, `Drel_condExp_le_avg_blockK`, `Drel_groupTwirl_le_avg_blockK`); `IsBimodSA`, `IsCondExp.comp_eq_of_fixes` |
| `Entropy/Factorization/GapFactor` | block factorisation from a spectral gap: the real Hilbert–Schmidt pairing `hsRe`, `hsRe_avgMap_sub_le`, `Drel_condExp_le_of_gap`, `Drel_groupTwirl_le_of_gap` (`D(ρ‖Fρ) ≤ (2 ln(4C)/Δ + 4/M) Σᵢ D(ρ‖Eᵢ ρ)`) |
| `Entropy/Factorization/GapSlices` | a gap inequality moves between registers along slices, reindexing and partial transposition (`hsGap_of_slices`, `ptSwap_kron_conj`) |
| `Entropy/Factorization/JensenShannon` | `D(ρ‖Fρ) ≤ (16 log(4C)/c + 16/m) Σᵢ JS(ρ, Eᵢ ρ)` from a spectral gap `c` (`Drel_le_sum_qjs`) |
| `Entropy/Factorization/AdditiveGluing` | relative entropy under a CP upper bound: `Drel_le_Drel_add_log_of_cpLe` (`P ≤_CP c F` gives `D(ρ‖Fρ) ≤ D(ρ‖Pρ) + log c`), additive gluing `Drel_le_sum_add_log_of_cpLe`, chains `cpLe_ofFn_prod_of_chain`, `Drel_le_sum_add_sum_log_of_chain` |
| `Entropy/Factorization/QuasiFactor` | `κ(δ) D(ρ‖Eρ) ≤ D(ρ‖Ψρ)` for a trace-preserving map `Ψ` with `(1 − δ) E ≤ Ψ ≤ (1 + δ) E` |

**`Entropy/Pinching/`**: Pinchings and block-diagonal parts.

| Module | Provides |
|---|---|
| `Entropy/Pinching/Binary` | binary pinching `pinch P`: `D(σ‖Zσ) ≤ h(Tr Pσ)` and its refined forms (`Drel_pinch_le_binEntropy_of_le`), `isCondExp_pinch`, `Drel_le_add_pinch`, `binEntropy_le_two_sqrt` |
| `Entropy/Pinching/BlockCE` | complementary blocks of a projection; `D(A‖E A) ≤ tr A · log r` without a trace condition (`IsCondExp.Drel_le_trace_mul_log`) |
| `Entropy/Pinching/BlockSum` | relative entropy of a block sum `Drel_add_of_proj`, `cfc_add_of_proj`; for a CE: `IsCondExp.Drel_smul`, `IsCondExp.Drel_add_of_proj` |
| `Entropy/Pinching/Family` | pinching `famPinch Q` by a family of commuting projections (`IsProjFamily`), its pattern projectors `patProj`; `D(ρ‖famPinch Q ρ) ≤ Σ_b D(ρ‖pinch (Q b) ρ)` |
| `Entropy/Pinching/Coherence` | the binary pinching by a projection orthogonal to a family, bounded by the pinchings of the family and a binary entropy (`IsProjFamily.Drel_pinch_le_sum_add_binEntropy`) |
| `Entropy/Pinching/PatternFilter` | smoothed filters on bit patterns: iterated differences (`abs_bitDiff_bitSmooth_le`), filtered weight (`sum_filter_bitSmooth_le`), removed mass (`sum_one_sub_filter_le`) |
| `Entropy/Pinching/PatternOp` | the matrix `patOp P g` of a function `g` of the pattern of a family, products `regProd` over a region |
| `Entropy/Pinching/PatternDamage` | a filter in one family keeps the exponential decay of the weights of a second family (`hsNorm_regProd_mul_patOp_le`) |
| `Entropy/Pinching/Reassembly` | closeness of a state and its image under a conditional expectation, in total variation, from closeness of the diagonal blocks (`tv_reassemble`); the pinching of a direct sum (`blockPinch_eq_blockDiagonal'`) |

**`Entropy/Sector/`**: A sector cut out by a central projector.

| Module | Provides |
|---|---|
| `Entropy/Sector/PositiveLift` | `Drel_le_log_of_posSemidef` (`ρ' ⪯ rρ ⟹ D(ρ'‖ρ) ≤ log r`); the positive lift `exists_posSemidef_lift` with `mul_cfc_eq_cfc_mul`; `posSemidef_mul_of_commute`, `re_trace_mul_pos_of_proj`; relabelling of a CE along `e : κ ≃ ι` (`pullMap`, `IsCondExp.pullMap`) |
| `Entropy/Sector/CentralDefect` | `D(E ρ‖F ρ) ≤ w log C − (1 − w) log(1 − ζ)` for conditional expectations `Fix F ⊆ Fix E` and a projector central in `Fix E`, `w` the weight outside it (`Drel_condExp_sector_le`) |
| `Entropy/Sector/MixedTwirl` | its instance for the twirl over `U^{⊗p} ⊗ Ū^{⊗p'}` against the independent twirl (`Drel_mixedCE_indepCE_le`) |

### Graph
| Module | Provides |
|---|---|
| `Graph/TreeListing` | listing of the vertices of a connected finite graph with short jump paths (`exists_listing_cube`: consecutive vertices joined by a path of at most 4 vertices, each edge used by at most 2 jump paths), via a breadth-first spanning tree (`exists_rootedTree`, `RootedTree`, `treeDown`); edges of a list `listEdges` and their counts, contiguous blocks `IsBlock` |
| `Graph/TreeBlockCover` | a connected graph of maximum degree `Δ` is covered by overlapping connected blocks of comparable size, coloured with `4Δ + 2` colours such that blocks of one colour are disjoint (`exists_blockCover`); greedy colouring along a rank; edge colouring with `2Δ + 1` colours |
| `Graph/EdgeBoundary` | the crossing edges `bd G A` of a set of vertices, `\|∂A\| ≤ E`, `deg x ≤ \|A\| + \|∂A\|`, sums over neighbours (`sum_nbr_sub_eq_bd`); the averaged step `Qe` along a random crossing edge |
| `Graph/WalkResolvent` | the resolvent `res λ δ u` of the lazy random walk: minimum principle, positivity, `∑ₓ deg x · res λ δ u x = 1/δ`, monotone in `δ` |

### Circuit and Channel
| Module | Provides |
|---|---|
| `Circuit/Chain` | chains `x ↦ φ(g, x)` driven by i.i.d. gates: Markov operator and its powers (`markovOp`, `markovOpPow`), `integral_chain`, `tower`, Doob variance telescope, linearity and Jensen for the Markov operator, integrability criteria, invariance of path integrals under `Fin.rev` (`integral_comp_rev`) |
| `Circuit/Local` | local gates on an `n`-site register (imports `Haar/Index`, `Matrix/PartialTrace`): `Reg n q`, `SiteReg S q`, `CompReg S q`, `splitReg`; `embedGate S G` (`G ⊗ 1`), `embedCompl S N` (`1 ⊗ N`), `embedGate_mul/one/add/smul`, `conjTranspose_embedGate`, `embedGate_mem_unitary`, `embedUG S : UGι (SiteReg S q) →* UGι (Reg n q)`, `embedGate_comm_of_disjoint`; `ptraceCompl S M`, `ptraceSites S M` with `trace_ptrace*`, `ptraceCompl_embedGate_mul_mul`, `ptraceSites_embedGate_conj`; the local Haar twirl `integral_kronecker_one_conj`, `twirlSites_eq`, `ptraceSites_twirlSites` |
| `Channel/Kraus` | `krausMap` (Φ) and `krausAdj` (Φ*) of a finite Kraus family, trace duality, Hermitian/PSD preservation, continuity, the effect step `X ↦ Φ*(U† X U)`, second moments of the trace, Choi purity |
| `Channel/Dilation` | unitary dilation of a trace-preserving Kraus family on a system `ι` with ancilla `α`: the stack `stackK`, the self-adjoint unitary `isoDilation W = fromBlocks 0 Wᴴ W (1 − W Wᴴ)` of an isometry, `dilU`, `dilState`, `dilEffect` on `ι × (α ⊕ α × κ)`, and `trace_dilation` (outcome probabilities of interleaved `A ⊗ 1` operators are unchanged); `posSemidef_fromBlocks_diag` |
| `Channel/EffectChain` | restart (`chain_split`) and almost-sure invariance (`ae_chain_mem`) for `Rqc.Chain.chain` of an arbitrary step map |
| `Channel/HaarStep` | (namespace `Rqc.HaarStep`; imports `Haar/Twirl2`, `Circuit/Chain`, `Channel/Kraus`) the effect chain of one Kraus operator `B` under Haar unitaries: `step B U X = Bᴴ (Uᴴ X U) B` (`step_eq_krausAdj`), its Markov operator `Ex B t = markovOpPow haarU (step B) t` with `Ex_zero`, `Ex_succ`, `Ex_const_mul`, and the trace moments `trace_step`, `trace_step_sq`, `Ex_trace`, `Ex_trace_sq`, `var_Z` (`zetaP`, `zetaM`) |
| `Channel/TraceAdjoint` | the adjoint `dualOf Λ` of a linear map on matrices for the trace pairing (`trace_dualOf_mul`); positive if `Λ` is (`posSemidef_dualOf`) |
| `Channel/EffectDistance` | distance of two matrices on tests: `TvLe X Y δ` (total variation over every POVM), `EffClose X Y δ` (every effect `0 ≤ M ≤ 1`), their rules, monotonicity under positive trace-preserving maps (`effClose_map`), and the comparison of the two (`sum_abs_povm_le_of_effClose`, `abs_effect_le_of_povm`) |
| `Channel/HSToTotalVariation` | a Hilbert–Schmidt bound `ε` for a difference of channels gives total variation at most `√N · N · ε` with any reference system (`tv_le_of_natural`) |
| `Channel/HSToRelativeError` | `‖M X − F X‖ ≤ δ ‖X‖` for a positive map `M` bimodular over a conditional expectation `F` on size `N` gives `(1 − δN) F Ω ⪯ M Ω ⪯ (1 + δN) F Ω` (`relSandwich_of_contraction`); the same from two halves (`relSandwich_of_hsN`) |
| `Channel/Cascade/Call` | one call to a factor of a two-factor cascade: `hdist_call₁_le`, `hdist_call₂_le` (each call adds at most `2√(2η)` to the distance `hdist` between the purified real and ideal states), `TestBound.exists_closeReg`, moment closure lemmas (`star_mul_mem_moments`, `comp_mul_left_mem_moments`) and `half_sum_abs_sub_le` (total variation of two measurements by the vector distance) |
| `Channel/Cascade/Defs` | (namespace `Rqc.Cascade`, as for all `Channel/Cascade` modules) setting for two-factor cascades: `vecNormSq`, the extended representation `repExt τ W g = τ g ⊗ 1`, families with coefficients in `τ` (`IsCoeff`), `Equivariant` families, finite laws `FinLaw` with averages `avg` and purifications `purify`, `overlap`, and `TestBound τ μ ν η` (no test of `τ` tells the laws `μ`, `ν` apart by more than `η`) |
| `Channel/Cascade/Equivariant` | `Equivariant.exists_input`: an equivariant family with coefficients in `τ` has the inner products of `g ↦ (τ g ⊗ 1) ψ` for one fixed `ψ` |
| `Channel/Cascade/Register` | `exists_commonRegister`: under `TestBound τ μ ν η`, isometries `R`, `K` chosen once with `‖μ.purify R φ − ν.purify K φ‖² ≤ 2 η ‖φ 1‖²` for every equivariant family with coefficients in `τ`; `exists_forall_nonneg_of_convex` (a consequence of Sion's theorem) and small facts on contractions |
| `Channel/Cascade/SecondOrder` | the error of a two-factor cascade is of second order: `half_sum_abs_secondDiff_le` (second difference of four outcome distributions), `pairCorr_call₁_le`, `pairCorr_call₂_le`, `pairCorr_const_le` (calls moved to the other side of an inner product), `norm_star_dotProduct_le` (Cauchy–Schwarz for `vecNormSq`), `FinLaw.avg_le_of_le`, `LeftInv.avg_real` |
| `Channel/Cascade/FiniteLaw` | `exists_finLaw_integral`: finitely many continuous functions on a compact space have the same means at a random point as under a `FinLaw` (Carathéodory); `exists_finLaw_moments`: a probability measure on a compact group is replaced by a `FinLaw` with the same averages on all moment functions of a continuous representation (`avg_real_eq` for real functions); `isCompact_convexHull_of_finiteDimensional` |
| `Channel/Cascade/Moments` | moment functions `moment τ p g = conj(τ g a b) · τ g c d` and their span `moments τ` (closed under conjugation and real parts: `star_mem_moments`, `re_mem_moments`; continuous for continuous `τ`: `continuous_of_mem_moments`), `LeftInv τ ν` (left invariance of a finite law on the moments), the phase twirl `FinLaw.twirl`, `avg_twirl` and `avg_twirl_of_inv`, `ℂ`-linearity of `FinLaw.avg` (`avg_add_complex`, `avg_smul_complex`, `avg_im`) |
| `Channel/Cascade/Phases` | the roots of unity `rootPhase m j = exp(2πi j/m)`: `star_rootPhase_mul_self` and `rootPhase_sum_eq_zero` (`∑ⱼ ζⱼ^a ζ̄ⱼ^b = 0` for `a ≠ b < m`) |

## 4. Main results

`p_j := Σᵢ cᵢʲ = Rqc.PowerSums.p c j`, `κ := d p₂/(d²-1)`, `Ct c U := cj U (diag c)`, `C̃ := U diag(c) U†`.

### 4.1 Haar measure (`Haar/Basic`, `Haar/Commutant`, `Haar/MatrixIntegral`)
- `haarU` is a Haar probability measure with instances `IsHaarMeasure`, `IsProbabilityMeasure`, `IsMulLeftInvariant`,
  `IsMulRightInvariant`, `IsInvInvariant`; `haarU_map_mul_right g₀ : map (· * g₀) haarU = haarU`; `UG d` is compact and
  second countable. Integrability: `integrable_haarU_of_continuous`, `integrable_entry`, `integral_re_haarU`.
- `eq_smul_one_of_comm_unitaryι`: a matrix commuting with every unitary of `U(ι)` is a scalar, `M = (tr M / card ι)·1` (any finite index type, no hypothesis); `eq_smul_one_of_comm_unitary` is its `Fin d` form.
- `eq_of_invariantι` (`2 ≤ card ι`; `eq_of_invariant` for `Fin d`, `2 ≤ d`): `T` commuting with all `V ⊗ V` ⇒ `T = x·1 + y·swapOp`. `integral_conj_invariant_of_integrable` (in `Haar/MatrixIntegral`, any group with a left-invariant measure, any finite
  index type, integrable entries; `integral_conj_invariant` for `haarU` and continuous `F`, `integral_conj_invariantι` in `Haar/Index` for `haarι`): if `R F(U) R† = F(VU)` then the entrywise integral `I` of `F` satisfies `R I R† = I` (it commutes with `R` when `R` is unitary).

### 4.2 Degree-1 twirl (`Haar/Index`, `Haar/Twirl1`)
- `twirlι_eq` (any finite index type, no hypothesis): `∫ U X U† d haarι = (tr X / card ι)·1`, with `trace_twirlι`, `twirlι_conj_invariant`. `twirl_eq` (`0 < d`, unused) is its `Fin d` form, with `trace_twirl`, `twirl_conj_invariant`.
- `integral_trace_conj`: `E tr(A U† X U) = tr A · tr X / d`.
- `integral_trace_mul_cj`: `E tr(A · U X U†) = tr A · tr X / d`. `integral_conjV_apply`: `E (U† P U)ᵢⱼ = (tr P / d) δᵢⱼ`.

### 4.3 Degree-2 twirl (`Haar/Twirl2`, `Haar/Twirl2Operator`, `Haar/Twirl2Real`), `2 ≤ d`
- **Operator form** `twirl2_operator`: for every `X` on `ℂ^d ⊗ ℂ^d`,
  `∫ (U⊗U) X (U⊗U)† dU = a·1 + b·SWAP`, `a = (tr X - tr(SWAP X)/d)/(d²-1)`, `b = (tr(SWAP X) - tr X/d)/(d²-1)`.
  It is the case `ι = Fin d` of `twirl2_operatorι` (`X` on `ℂ^ι ⊗ ℂ^ι`, `2 ≤ card ι`, `d = card ι`), which is the statement proved.
  Every degree-(2,2) moment `∫ U_ij U_kl conj(U_mn) conj(U_pq)` is an entry of this identity for a matrix unit `X`
  (recipe in the module docstring). The proof is the commutant argument; `twirl2_operator_of_weingarten` (section 4.5) is a second proof.
- **Product form** `twirl2g_eq` (the case `X = A ⊗ B` of the operator form, in the file `Haar/Twirl2`):
  `∫ (UAU†) ⊗ (UBU†) dU = x·1 + y·SWAP`, `x = (d trA trB - tr AB)/(d(d²-1))`, `y = (d tr AB - trA trB)/(d(d²-1))`.
  `twirl2_eq` is `B = A`; `twirl2_traceless`: if `tr C = 0`, `twirl2 C = (tr C²/(d²-1))·(SWAP - 1/d)`. These hold for any finite index type (`twirl2gι_eq`, `twirl2ι_eq`, `twirl2ι_traceless`, `d = card ι`), and
  `twirl2g = twirl2gι (Fin d)`, `twirl2 = twirl2ι (Fin d)` by `rfl`.
- **Trace formulas** (V-form, `Haar/Twirl2`):
  - `integral_trace_XPYQ`: `E tr(X U†PU Y U†QU) = (trX trY tr PQ + tr XY trP trQ)/(d²-1) - (tr XY tr PQ + trX trY trP trQ)/(d(d²-1))`.
  - `integral_trace_mul_trace`: `E tr(X U†PU) tr(Y U†QU) = [(d trP trQ - tr PQ) trX trY + (d tr PQ - trP trQ) tr XY]/(d(d²-1))`.
  - `integral_trace_conj_sq`: `E tr(A U†XU)² = x_A (tr X)² + y_A tr X²`, with `x_A, y_A` as above for `B = A`.
  - `integral_trace_conj_AVAV`: `E tr(A V A V)`, `V = U†XU`, `= x_A tr X² + y_A (tr X)²`.
- **Real and Hermitian forms** (`Haar/Twirl2Real`, corollaries of the above by taking real parts):
  - `integral_re_trace_conj`: `E re tr(A U†XU) = re(tr A tr X/d)` (`0 < d`).
  - `integral_re_trace_conj_mul`: for Hermitian `X, Y, P, Q`, `E re tr(X U†PU) · re tr(Y U†QU)` is the polarised second
    moment with real traces; `integral_re_trace_conj_sq` is the case `X = Y = A`, `P = Q`.
  - `integral_trace_conj_sq_real`: Hermitian `Φ, H`, `tr Φ = 0`: `E (Re tr(Φ U H U†))² = tr Φ² (tr H² - (tr H)²/d)/(d²-1)`.
- **`U C U†` convention** (`Haar/Twirl1`, `Haar/Twirl2`; `integral_cj_comp₂` transports an integral over `cj U P`, `cj U Q`
  to the V-form): `integral_trace_mul_cj` (`E tr(A · UXU†) = tr A tr X/d`), `integral_trace_cj_XPYQ`
  (`E tr(X UPU† Y UQU†)`) and `integral_trace_cj_mul_trace` (`E tr(X UPU†) tr(Y UQU†)`), with the same right-hand sides as
  the V-forms. The real traces `re tr(P C′)`, `re tr(P C′ Q C′)`, `re tr(Γ C′²)` of the random-walk increment
  (`C′ = U C U†`) and their means are developed in the project that uses them.

### 4.4 Degree-3 moments (`Haar/Twirl3`, `Haar/DiagMoments`)
Assume `Σ cᵢ = 0`. The third moments `m3 c i j k l m n = E C̃_ij C̃_kl C̃_mn` (`3 ≤ d`) are read off the degree-3 Weingarten formula of
section 4.5 (`Rqc.Cubic.m3_eq`); the second moments come from the degree-2 twirl. `Rqc.Cubic`:
- `E_diag`: `E C̃_kk = 0`. `E_diag_sq` (`2 ≤ d`): `E C̃_kk² = p₂/(d(d+1))`. `E_offdiag_sq` (`2 ≤ d`, `i ≠ k`):
  `E |C̃_ik|² = p₂/(d²-1)`. `E_diag_cube` (`3 ≤ d`): `E C̃_kk³ = 2p₃/(d(d+1)(d+2))`.
- `E_colAbove_normSq`: `E Σ_{i<k} |C̃_ik|² = k p₂/(d²-1)`. `E_bCb` (`3 ≤ d`): `E b†C'b = k(dk-2)p₃/((d-2)(d-1)(d+1)(d+2))`
  for the column `b` above the diagonal and `C'` the top-left block.

`Rqc.DiagMoments` (all patterns, `a, b, e` distinct): `E_uw`: `E C̃_aa C̃_bb = -κ/d² = -p₂/(d(d²-1))`;
`E_h3` (`h₃ = 2p₃/(d(d+1)(d+2))`); `E_k3` (`E C̃_aa² C̃_bb = -h₃/(d-1)`); `E_g3` (`E C̃_aa |C̃_ab|² = p₃/((d²-1)(d+2))`);
`E_l3` (`E C̃_ee |C̃_ab|² = -2g₃/(d-2)`); `E_diag_colAbove` (`E C̃_jj Σ_{i<k} |C̃_ik|² = g₃ + (k-1) l₃`, `j < k`); `abs_deg3_le` (sizes of the constants); `E_f3` (`E C̃_ab C̃_bc C̃_ca = d p₃/((d-2)(d²-1)(d+2))`); `E_k111`
(`E C̃_aa C̃_bb C̃_ee = 2h₃/((d-1)(d-2))`); `E_det3` (`E det C̃_[3] = 2p₃/(d(d-1)(d-2))`). Degree four:
`m4diag_eq`/`sphere_moment4`: `E C̃₁₁⁴ = (3p₂² + 6p₄)/(d(d+1)(d+2)(d+3))` (`h4`); `h4_bounds`; `diag4` (`4 ≤ d`, `Σ Kᵢ = 0`):
`E (Σ Kᵢ C̃ᵢᵢ)⁴ ≤ c_b · h₄ · (Σ Kᵢ²)²`, `c_b = 3(d²-3d+3)/((d-2)(d-3))` (`fourthMomentConst`); relations `dm4_rel1`..`dm4_rel3`.

### 4.5 Weingarten calculus (`Haar/Weingarten/*`, namespace `Rqc.Weingarten`), all `k` and `d`
The degree-`k` Haar calculus for arbitrary `k`, not only `k = 1, 2, 3` (the cases up to `k = 3` are also written out): the commutant of `{U^{⊗k}}` is spanned by the
permutation operators (first fundamental theorem, every `k` and `d`), and the twirl and the moments `E ∏ U_{i_m j_m} conj(U_{i'_m j'_m})` are given by the
Weingarten matrix `Wg d k = (gram d k)⁻¹` for `k ≤ d` and, for every `k` and `d`, by any solution `c` of the Gram system `gram d k *ᵥ c = b`. It generalises `Haar/Twirl1` (`k = 1`) and `Haar/Twirl2Operator` (`k = 2`).

**Conventions** (`Weingarten/Basic`).
- `Idx d k := Fin k → Fin d`, the index set of `(ℂ^d)^{⊗k}`; an operator on it is a `Matrix (Idx d k) (Idx d k) ℂ`. A unitary
  enters as `(U : Matrix (Fin d) (Fin d) ℂ)`; the Haar measure is `haarU`.
- `tpow k A`: the `k`-fold Kronecker power, `(tpow k A) i j = ∏ m, A (i m) (j m)` (`tpow_mul`, `tpow_one`, `conjTranspose_tpow`); `tensorProd A` (`Weingarten/Polarization`)
  is the heterogeneous version `∏ m, A m (i m) (j m)` for a family of `k` matrices, `slotOp m A` (`Weingarten/Newton`) is `A` in slot `m` and `1` elsewhere.
- `permOp d σ` (`σ : Equiv.Perm (Fin k)`): `(permOp d σ) i j = if j = i ∘ σ then 1 else 0`; `permOp_mul`, `permOp_one`,
  `conjTranspose_permOp : (permOp d σ)ᴴ = permOp d σ⁻¹`, `permOp_mul_tpow` (it commutes with every `tpow k A`).
- `InCommutant d k Z`: `Z` commutes with `tpow k U` for every `U : UG d`; closed under `+`, `-`, scalars, finite sums and `ᴴ`
  (`InCommutant.add/.smul/.sub/.conjTranspose`, `inCommutant_sum`); `permOp_inCommutant`.
- `twirlK k X := ∫ tpow k U * X * (tpow k U)ᴴ dU` (entrywise). `twirlK_inCommutant`, `twirlK_eq_self` (it fixes the
  commutant), `trace_mul_twirlK : tr (Y * twirlK k X) = tr (Y * X)` for `Y` in the commutant; the pairing with a matrix unit, `trace_conjTranspose_permOp_mul_single`, and the moments
  as entries of the twirl of a matrix unit, `twirlK_single_apply`.
- `gram d k σ τ = tr ((permOp d σ)ᴴ * permOp d τ)`, a matrix indexed by `Equiv.Perm (Fin k)`; `Wg d k := (gram d k)⁻¹` (matrix
  inverse). For all `d`, `k`: `gram_symm`, `Wg_symm`, `gram_mul_left`, `Wg_mul_left`, hence `Wg d k σ τ = Wg d k 1 (σ⁻¹ * τ)`
  (`Wg_apply_eq_Wg_one`). The index pairing in the moment formula is `Wg d k τ σ` with `i' = i ∘ τ` and `j' = j ∘ σ`; by
  `Wg_symm` the order of the two arguments is immaterial.

**Main theorems** (the `AllDegrees` ones hold for every `k` and `d`; the statements through `Wg` need `k ≤ d`; audited in `RqcLean/Audit.lean`).
- **First fundamental theorem, all `k` and `d`** (`Weingarten/AllDegrees`): `exists_eq_sum_permOp (hZ : InCommutant d k Z) : ∃ c, Z = ∑ π, c π • permOp d π`
  (Schur-Weyl duality), equivalently `mem_span_permOp` and `inCommutant_iff_mem_span`. Proof: `Z` commutes with every `tpow k A`
  (`InCommutant.tpow_comm`, `Weingarten/Newton`: the slot operators of `A` commute pairwise, their power sums are `lieAct k (A ^ j)`, and Newton's identities
  express `tpow k A`, the elementary symmetric polynomial of degree `k` in the slot operators, as a polynomial in the power sums, and `Z` commutes with each `lieAct k (A ^ j)` by `InCommutant.lieAct_comm`), hence with every
  operator commuting with all `permOp d σ` (`mem_span_tpow_of_commute_permOp`, `Weingarten/Polarization`: such an operator is a combination of tensor powers, by the polarization identity
  `sum_perm_tensorProd_eq_polarization`); so `Z` lies in the bicommutant of `span (range permOp)`, a unital `ᴴ`-closed subalgebra
  (`mul_mem_span_permOp`, `conjTranspose_mem_span_permOp`), which equals its bicommutant (`mem_of_mem_bicommutant`, `Matrix/HilbertSchmidt/Bicommutant`). No linear independence is used, so
  the permutation operators may be dependent (`k > d`).
- **Weingarten and moment formulas, all `k` and `d`** (`Weingarten/AllDegrees`): `twirlK_eq_sum_of_gram_mulVec_eq : gram d k *ᵥ c = (fun σ => tr ((permOp d σ)ᴴ * X)) → twirlK k X = ∑ τ, c τ • permOp d τ`,
  with solvability `exists_gram_mulVec_eq`; `integral_prod_mul_prod_star_of_gram_mulVec_eq`: for `c` with `gram d k *ᵥ c = fun σ => [j' = j ∘ σ]` (`exists_gram_mulVec_eq_indicator`) the moment is `∑ τ, [i' = i ∘ τ] c τ`.
  For `k ≤ d` the system has the unique solution `c = Wg d k *ᵥ b` (`Wg_mul_gram_of_le`, `gram_mul_Wg_of_le`), which is the content of the `Wg` forms below (proved there from `exists_eq_sum_permOp`);
  for `k > d` the solution is not unique (a mathematical fact, not proved in the library), but the combination `∑ c τ • permOp d τ` is determined by `gram d k *ᵥ c` (`sum_smul_permOp_eq_of_gram_mulVec_eq`).
- **Independence for `k ≤ d`.** `linearIndependent_permOp (h : k ≤ d)`, so the permutation operators are a basis of the commutant.
- **Gram matrix.** `gram_eq_pow_numCycles : gram d k σ τ = d ^ numCycles (σ⁻¹ * τ)` (for all `d`, `k`; `numCycles σ` counts the
  cycles of `σ` including fixed points, `numCycles_eq_card_cycleType_add_card_fixed : numCycles σ = σ.cycleType.card + #fixed points`),
  `trace_permOp_eq_pow_numCycles`. `posDef_gram (h : k ≤ d)`, `isUnit_gram_iff : IsUnit (gram d k) ↔ k ≤ d`, `isUnit_det_gram`, `Wg_mul_gram_of_le` and `gram_mul_Wg_of_le`
  (`Wg d k * gram d k = 1 = gram d k * Wg d k`), `posDef_Wg`.
- **Weingarten formula** `twirlK_eq_sum_Wg (h : k ≤ d) X : twirlK k X = ∑ τ, (∑ σ, Wg d k τ σ * tr ((permOp d σ)ᴴ * X)) • permOp d τ`.
- **Moment formula** `integral_prod_mul_prod_star (h : k ≤ d) (i j i' j' : Idx d k)`:
  `∫ (∏ m, U (i m) (j m)) * ∏ m, star (U (i' m) (j' m)) dU = ∑ σ, ∑ τ, [i' = i ∘ τ] [j' = j ∘ σ] * Wg d k τ σ`;
  matrix-unit form `twirlK_single_apply`, `trace_conjTranspose_permOp_mul_single` (these two need no `k ≤ d` and are in `Weingarten/Basic`).
- **`k = 1`:** `gram_k1 d : gram d 1 = d • 1`, `Wg_k1 d`, `Wg_k1_apply d` (`d` explicit, no hypothesis on `d`),
  `integral_mul_star_k1`: `∫ U i j * star (U i' j') dU = [i' = i] [j' = j] / d`.
- **`k = 2`** (`2 ≤ d`): `gram_k2_apply` (`d²` on the diagonal, `d` off it; all `d`), `Wg_k2_apply` (`1/(d²-1)` on the diagonal,
  `-1/(d (d²-1))` off it), `integral_prod_mul_prod_star_k2` (the degree-2 moment formula with `Wg d 2` written out).
- **`k = 3`** (`Weingarten/Degree3`, `3 ≤ d`): `numCycles` of a permutation of `Fin 3` is `3`, `2`, `1` for the identity, a transposition, a
  3-cycle (`numCycles_fin_three_cases`); `gram_k3_apply` (`d³`, `d²`, `d`, all `d`); `Wg_k3_apply : Wg d 3 σ τ = wg3 d (σ⁻¹ * τ)` with
  `wg3 d 1 = (d²-2)/(d (d²-1)(d²-4))`, `wg3 d (transposition) = -1/((d²-1)(d²-4))`, `wg3 d (3-cycle) = 2/(d (d²-1)(d²-4))` (at `d = 3`: `7/120`, `-1/40`,
  `1/60`); `sum_wg3 : ∑_π wg3 d π = 1/(d (d+1)(d+2))`; `integral_prod_mul_prod_star_k3` (the degree-3 moment formula with `Wg d 3` written
  out) and `twirlK_k3` (the operator form of the degree-3 twirl). Checks: `integral_norm_pow_six : ∫ ‖U a b‖⁶ = 6/(d (d+1)(d+2))`;
  `integral_cj_diagonal_pow_three : ∫ ((U diag(c) U†)ₓₓ)³ = (p₁³ + 3 p₁ p₂ + 2 p₃)/(d (d+1)(d+2))` for arbitrary complex `c`, `p_j = Σ cᵢʲ`;
  `twirlK_k3_tpow_diagonal_apply`: all entries of the twirl of `diag(c)^{⊗3}` for `Σ c = 0`, from which `Haar/Twirl3` reads off its moments.
- **Bridge to the degree-2 operator API** (`Weingarten/Degree2`, `e = idxTwoEquiv d : Idx d 2 ≃ Fin d × Fin d`, `i ↦ (i 0, i 1)`):
  `reindex_tpow_two : reindex e e (tpow 2 A) = A ⊗ₖ A`, `reindex_permOp_swap : reindex e e (permOp d (swap 0 1)) = swapOp`,
  `reindex_permOp_one`, `reindex_twirlK_two`, and `twirl2_operator_of_weingarten (2 ≤ d)`: the statement of `twirl2_operator`
  proved from `twirlK_eq_sum_Wg` and `Wg_k2_apply`, an independent second proof (`twirl2_operator` itself is the commutant proof of
  section 4.3). The generic reindexing lemmas are in `Matrix/Basic`.
- Proof ingredients, reusable: the infinitesimal action (`InCommutant.lieAct_comm`: `lieAct k E * Z = Z * lieAct k E`
  for every `E`; `hasDerivAt_tpow_apply`, `mem_of_unitary_curves`), the slot operators and `commute_tpow_of_commute_lieAct`
  (`Weingarten/Newton`), `mem_span_tpow_of_commute_permOp` (`Weingarten/Polarization`) and the bicommutant theorem (`Matrix/HilbertSchmidt/Bicommutant`).

**Not covered.** The Weingarten matrix for `d < k`: the permutation operators are then linearly dependent, `gram d k` is singular and `Wg d k` is
Mathlib's junk value `0`, not a pseudo-inverse (a mathematical fact, not proved in the library), so `twirlK_eq_sum_Wg` and `integral_prod_mul_prod_star` carry `k ≤ d`; for `d < k` use
the Gram-system forms of `Weingarten/AllDegrees`, which hold for every `k` and `d` (`gram_symm`, `Wg_symm`, `gram_mul_left`, `Wg_mul_left`, `Wg_apply_eq_Wg_one` and
`gram_eq_pow_numCycles` hold for all `d`, `k` as well). A Moore-Penrose version of `Wg` is not developed. Not included either: asymptotics and combinatorial expansions of `Wg` (genus expansion, Möbius function of the non-crossing
partitions), the orthogonal and symplectic groups, and the explicit Weingarten function for `k ≥ 4` (the degree-4
moments of `Haar/DiagMoments`, section 4.4, are proved separately).

### 4.6 Law of a Haar row (`Haar/RowDirichlet`, namespace `Rqc.HC`)
- `map_rowNormSq_haar`: for `V` Haar on `U(k+1)`, `w = (|V₀ᵢ|²)ᵢ` is Dirichlet(1,…,1): its law is the image of `k!·Lebesgue`
  on `{x ∈ ℝᵏ : x ≥ 0, Σx ≤ 1}` under `x ↦ (x, 1 - Σx)`. Integral/lintegral forms: `integral_rowNormSq_haar`,
  `lintegral_rowNormSq_haar`.
- `dirichlet_moment`: `E ∏ᵢ wᵢ^{aᵢ} = k! ∏ᵢ aᵢ! / (k + Σ aᵢ)!`.

### 4.7 Harish-Chandra and spherical functions (`Spectral/*`)
- `Rqc.Spectral.psi α X = E_V ∏ᵢ πᵢ(V X V†)^{αᵢ - δᵢ}` (`psi_def`), `δ = staircase d = (d-1,…,0)`, `πᵢ` the Cholesky pivots
  (`pivots`, `pivots_eq : πᵢ = Δᵢ₊₁/Δᵢ` for `K ≻ 0`). `psi_staircase` (`ψ_δ = 1`), `psi_conj` (unitary invariance), `psi_pos`,
  `continuousOn_psi`, `psi_emLabel_one` (`ψ_{δ+e₁}(X) = tr X / d`).
- **Harish-Chandra's formula** `Rqc.HC.harishChandra (d : ℕ) : Rqc.Spectral.HarishChandra d`, i.e. for a simple positive
  spectrum `y` and a label `α` with distinct entries, `Rqc.Spherical.alternantPsi α y = Rqc.Spectral.psi α (diag y)` where
  `alternantPsi α y = (Δ(δ)/Δ(α)) a_α(y)/a_δ(y)`. It is proved, unconditionally (the structure `HarishChandra d` is declared in
  `Spectral/Psi.lean`, its proof is `Spectral/HarishChandra/Assembly.lean`). Its consequences in `Spectral/Pieri.lean` and `Spectral/Master.lean` use it
  internally and take no `HarishChandra` argument.
- `Rqc.Spectral.master (hX : X.PosDef) (n : ℝ)`: `tr Xⁿ = Σₘ cₘ(n) ψ_{δ+neₘ}(X)`, `cₘ(n) = Δ(δ+neₘ)/Δ(δ)` (`Spherical.cm`); it is derived from `pieri` below (the case `α = δ`).
  Degree 2 (`d = k + 2`): `trace_sq_eq_psi` (`(tr X)² = n₍₂₎ψ₍₂₎ + n₍₁,₁₎ψ₍₁,₁₎`), `specSum_sq_eq_psi`; degree 4
  (`d = k + 4`): `specSum_sq_sq_eq_psi`, from `CharFormula.charformula22` and the Weyl dimensions `nμ_closed_forms`
  (`n₍₄₎ = d(d+1)(d+2)(d+3)/24`, …).
- **Pieri rule, arbitrary base label** (`Spectral/Pieri`): `Rqc.Spectral.pieri (hX : X.PosDef) (α) (n : ℝ)`: `tr Xⁿ · altRatio α X = Σₘ altRatio (α + n eₘ) X`, where `altRatio α X = cLab α · ψ_α(X)` is the
  alternant ratio `a_α/a_δ` extended to every `X ≻ 0` (`altRatio_diag`: at a simple positive spectrum it is `a_α(y)/a_δ(y)`, every label; `altRatio_staircase`: `altRatio δ X = 1`). Base `δ` is `master` (`master_simple` is the case `α = δ` of `pieri_simple`: `altRatio δ = 1`, `cLab (δ + neₘ) = cₘ(n)`);
  `specSum_id_eq_altRatio` (`Spectral/Pieri`, `tr X = altRatio (δ+e₁) X`) and `trace_sq_eq_altRatio` (`Spectral/Master`, from the degree-two expansion: `(tr X)² = altRatio (δ+(2)) X + altRatio (δ+(1,1)) X`) give the master formulas of base `δ+e₁`, `δ+(2)`, `δ+(1,1)`
  (`Covariance.master1` in `EntropyRates`). Proof: `Spherical.node_shift` at simple spectrum, then density and continuity (`eq_of_simple`).
- Algebra: `Spherical.node_shift` (`p_n(y) a_α(y) = Σₘ a_{α+neₘ}(y)`), `master_pointwise`, `vand_shift_mul`.
- Proof ingredients, reusable: `HC.integral_box_det`, `HC.hasFDerivAt_secularPhi`, `HC.abs_det_jacM`, `HC.lintegral_rowNormSq_haar_box`
  (Dixon-Anderson), `HC.charpoly_compression`, `HC.exists_unitary_compression`, `HC.psi_peel`.

### 4.8 Variance bound for functions with a gradient on U(d) (`Haar/Poincare/*`)
- **`Rqc.Poincare.var_le_of_pathGrad`**: if `Φ` is a continuous Hermitian traceless gradient of `f` along all paths
  `θ ↦ U exp(iθK)` (`PathGrad f Φ`), then `varU f ≤ Bd d/(2(d²-1)) ∫ tr Φ²`, and `Bd_le : Bd d/(2(d²-1)) ≤ 2/d` (`2 ≤ d`).
- Proof: geodesic coupling, not Bakry-Emery. `Poincare.exists_short_log` (`tr H² - (tr H)²/d ≤ Bd d`) and the degree-two twirl
  `integral_trace_conj_sq_real`.
- The Poincaré inequality `Rqc.poincareU` for functions with only an upper gradient is in `Misc/RqcLean/Haar/Poincare/`, because no
  main-line result uses it.

### 4.9 i.i.d. chains (`Circuit/Chain`, namespace `Rqc.Chain`; `Probability/Path`)
For a gate space `(G, μ)` and a step `φ : G → S → S`: `chain φ x t g` applies `g 0, …, g (t-1)`; `markovOp μ φ f x = ∫ f(φ g x) dμ`;
`markovOpPow μ φ t`; `cvar μ φ h y = P(h²)(y) - (P h(y))²`; `ChainIntegrable μ φ x f` (integrability of `f(X_s)` for all `s`).
- `integral_chain`: `∫ f(X_t) dμ^{⊗t} = (Pᵗ f)(x)`. `tower`: `∫ f(X_{j+s}) = ∫ (Pˢ f)(X_j)`.
- `var_telescope`: `Var f(X_t) = Σ_{j<t} E[cvar (P^{t-1-j} f)(X_j)]` (exact Doob telescope), in the form
  `∫ F² - (∫ F)²` as `var_telescope_sub`.
- Integrability criteria: `ChainIntegrable.of_continuous` (compact second-countable `G`, jointly continuous `φ`, continuous `f`)
  with `integral_chain_of_continuous`; `ChainIntegrable.of_bounded`. `integral_comp_rev`: the path measure is invariant under
  reversing the order of the gates, so everything transfers to the newest-gate-first labelling (the recognition of such a
  process as a chain lives in the project that uses it). Further: `markovOp_smul`, `markovOpPow_smul` (scalars pass
  through the Markov operator), `markovOp_sq_le` (Jensen for one step), `chain_succ_last`, `chain_snoc` (peel the last gate).
- **Restart and almost-sure invariance** (`Channel/EffectChain`, for an arbitrary step map): `chain_split`: the chain of length
  `m + k` is the chain of length `k` started from the state after `m` steps (the matching split of the path measure is
  `measurePreserving_splitPath`); `ae_chain_mem`: if `P` is an invariant set, `A` a measurable set and one step from every
  state of `P ∩ A` stays in `A` almost surely, then the chain started in `P ∩ A` stays in `A` almost surely at every time.

### 4.10 Kraus maps and effect chains (`Channel/Kraus`, `Channel/EffectChain`, `Channel/HaarStep`)
For a finite family `K : ι → M_d(ℂ)` (no trace preservation assumed): `krausMap K X = Σ Kᵢ X Kᵢ†` (Φ) and
`krausAdj K X = Σ Kᵢ† X Kᵢ` (Φ*); `krausAdj K 1`, `krausMap K 1` are the two defect operators.
- Algebra: `krausMap_add/sub/neg/smul`, `krausAdj_add/…`, `krausMap_one`, `krausAdj_one`, `krausAdj_option` (adjoin one more
  Kraus operator).
- Trace duality `trace_krausMap_mul : tr(Φ(X) Y) = tr(X Φ*(Y))`; `trace_krausAdj`, `trace_krausMap`, `trace_krausMap_one`,
  `re_trace_krausAdj_one : re tr Φ*(1) = Σ re tr Kᵢ†Kᵢ`.
- Second moments of the trace: `trace_krausAdj_mul_self`, `sum_trace_krausMap_one_sq`, `sum_trace_mul_trace_gram`.
- Preservation: `isHermitian_krausMap/Adj`, `posSemidef_krausMap/Adj`; continuity `continuous_krausMap`, `continuous_krausAdj`,
  `Continuous.krausAdj_conj` (the effect step `X ↦ Φ*(U† X U)` is jointly continuous in `(U, X)`),
  `posSemidef_krausAdj_conj`, `isHermitian_krausAdj_conj`.
- Choi purity `choiPurity K = d⁻² Σᵢⱼ ‖tr Kᵢ†Kⱼ‖²` with `choiPurity_nonneg`, `choiPurity_le_sq` (`p ≤ (tr Φ*(1)/d)²`),
  `choiPurity_le_one` (`tr Φ*(1) = d`); Frobenius Cauchy–Schwarz `norm_trace_conjTranspose_mul_sq_le`.
- The effect chain is `Rqc.Chain.chain φ` for `φ u X = krausAdj K (uᴴ * X * u)`; restart and invariance come from
  `Channel/EffectChain` (section 4.9).
- **One Kraus operator under Haar unitaries** (`Channel/HaarStep`, namespace `Rqc.HaarStep`): `step B U X = Bᴴ (Uᴴ X U) B`, `step_eq_krausAdj : step B U X = krausAdj (fun _ : Unit => B) (Uᴴ * X * U)`,
  `Ex B t f X = Chain.markovOpPow haarU (step B) t f X` (`Ex_zero`, `Ex_succ`, `Ex_const_mul`). For `2 ≤ d`, `A = B Bᴴ`: `Ex_trace` (`E tr X_t = (tr A/d)ᵗ tr X_0`) and `Ex_trace_sq`
  (the pair `(E (tr X_t)², E tr X_t²)` is `½[(s+q) ζ₊ᵗ ± (s−q) ζ₋ᵗ]`, `ζ± = zetaP A, zetaM A`, `s = (tr X)²`, `q = tr X²`), and `var_Z` (`Var Z_t` for `Z_t = tr X_t/d`, `X_0 = 1`, `tr A = d`).

### 4.11 Matrix analysis (`Matrix/*`)
- **Adjoint.** The unitary-group facts in `ᴴ` form (`Matrix/Adjoint`; the convention is in section 2).
- **Bicommutant.** `mem_of_mem_bicommutant`: a unital, product- and `ᴴ`-closed subspace of `Matrix ι ι ℂ` equals its bicommutant (details in 4.5).
- **Spectral sums and frames.** `specSum_id`, `specSum_log`, `continuousOn_specSum`; `spec_eq`, `conjDiag`, `frame_mul_conjTranspose`,
  `trace_conj_pow_eq_gram`; `IsSpectral.swap`, `unitarily_similar_of_charpoly`; QR `exists_QR`; pivots
  `pivots_upperTriangular_conj`.
- **Klein and entropy.** `vnEntropy X` = entropy of `X/tr X`. `klein` (eigenbasis form), `klein_mlog`:
  `re tr(ρ' log ρ) ≤ re tr(ρ' log ρ')` for states; `Drel_nonneg`, `Drel_le_log` (`ρ' ⪯ rρ ⇒ D(ρ'‖ρ) ≤ log r`);
  `klein2`: `S(X') - S(X) ≤ √(vnGradSq X · affSq X (X'-X)) · tr X / tr X'`; `vnEntropy_loewner_log`: `Y ≥ aX`, `Y ≤ bX ⇒
  |S X - S Y| ≤ (1 - a/b) log d` (from concavity, in `Entropy/Basic`); `gradS`, `trace_mul_gradS`, `sandwichNormSq_gradS`.
- **Matrix logarithm.** `mlog`, `mlog_mono`, `mlog_smul`; `integral_log_resolvent`; `re_trace_mlog_eq_integral`
  (`re tr(Y log A) = ∫₀^∞ re tr(Y((1+u)⁻¹ - (A+u)⁻¹)) du`); `log_diff_eq_iint` (path formula with domination `norm_phi_le`).
- **Loewner and trace powers.** `sq_le_of_bounds`, `posDef_mem_specIn`, `diag_conj_bounds`, `affSq_le_of_ge`;
  `peierls` (`(re u†Yu)ⁿ ≤ (re u†u)ⁿ⁻¹ re u†Yⁿu`), `trace_pow_mono` (`0 ⪯ X ⪯ Y ⇒ tr Xⁿ ≤ tr Yⁿ`), `psd_minkowski`, `psd_holder_le`.

### 4.12 Scalar analysis and tail bounds (`Analysis/*`, `Probability/*`)
`abs_mul_log_le`, `gibbs`, `klein_pointwise`, `Sent_le_log`; relative entropy (`Analysis/KL`): `mul_log_div_eq`,
`sub_le_mul_log_div` (`x - y ≤ x log(x/y)`), `klBern`, `klBern_nonneg`, `sum_mul_log_div_nonneg` (finite Gibbs),
`sum_mul_log_le_log_sum_sq` (`Σ μ log μ ≤ log Σ μ²`); integrals: `integrable_of_continuous`, `sq_integral_sub`,
`tail_le_of_mean_var` (shifted Chebyshev), `cauchy_schwarz_nonneg`, `integral_le_sq_sum_of_integral_sq_le` (Minkowski in `L²`); `abs_log_one_add_sub_le_sq`, `abs_log_one_add_le`, `log_one_add_ge_cubic`; `exp_neg_le_one_sub_add_sq_half`, `abs_exp_neg_sub_one_le`, `sum_exp_neg_le`;
`rec_growth`, `rec_budget`; `LogConvex.momentMean_mul_le`, `LogConvex.prod_momentMean_le`
(anchored log-convexity `∏ m̃_{kᵢ} ≤ m̃_{1+Σ(kᵢ-1)}`); derivative signs (`Analysis/Monotone`): `monotoneOn_Icc_of_hasDerivAt_nonneg`, `monotoneOn_Ioi_of_hasDerivAt_nonneg`, `nonneg_Ici_of_hasDerivAt_nonneg`, `nonneg_Icc_of_hasDerivAt_nonneg`, `nonneg_Icc_of_hasDerivAt_nonpos`, `nonneg_of_deriv2_nonneg`, and the second-order `concaveOn_Ici_of_hasDerivAt2_nonpos`, `convexOn_Ici_of_hasDerivAt2_nonneg`, `concaveOn_Icc_of_hasDerivAt2_nonpos`, `convexOn_Icc_of_hasDerivAt2_nonneg`; harmonic sums (`Analysis/Harmonic`): `sum_Icc_inv_le_one_add_log`, `sum_Ioc_inv_le_log`; differentiation of Mellin-type moments under the integral: `hasDerivAt_integral_mul_rpow` (`Analysis/MellinDeriv`, Mathlib only: `d/dn E[F gⁿ] = E[F gⁿ log g]`) and its spectral-sum form `hasDerivAt_integral_mul_specSum_rpow` (`Matrix/Eigenvalues/SpectralSumDeriv`: `d/dn E[F tr Mⁿ] = E[F tr (Mⁿ log M)]`).

### 4.13 Haar measure on `U(ι)`, partial traces and local gates (`Haar/Index`, `Matrix/PartialTrace`, `Circuit/Local`)
`ι` is any finite index type. An `n`-site register of local dimension `q` has the basis `Reg n q := Fin n → Fin q`; for `S : Finset (Fin n)`,
`SiteReg S q := S → Fin q` and the complement is `CompReg S q := {i // i ∉ S} → Fin q`.
- `twirlι_eq`: `∫ U X U† d haarι = (tr X / card ι) • 1` for every finite `ι` (no hypothesis; a direct proof from `eq_smul_one_of_comm_unitaryι`). The rest of the generic-index Haar layer (commutant, degree-2 twirl) is in sections 4.1 and 4.3.
- `map_reindexUG_haarι` / `integral_reindexUG`: for `e : ι ≃ κ`, `reindexUG e : UGι ι ≃* UGι κ` carries `haarι ι` to `haarι κ`, so
  `∫ g (reindexUG e U) ∂haarι ι = ∫ g ∂haarι κ`.
- `ptraceRight_kronecker : ptraceRight (A ⊗ₖ B) = tr B • A` and `ptraceRight ((A ⊗ₖ 1) * M * (A' ⊗ₖ 1)) = A * ptraceRight M * A'` (mirrors for `ptraceLeft`).
- `embedGate S G` is `G ⊗ 1` on `SiteReg S q × CompReg S q`, pulled back along `splitReg`; `embedGate_mem_unitary` and `embedUG` make it a
  homomorphism of unitary groups, and `embedGate_comm_of_disjoint`: gates on disjoint sets of sites commute.
- `twirlSites_eq` (local Haar twirl): `∫ G M G† d haarι (SiteReg S q) = (q ^ |S|)⁻¹ • embedCompl S (ptraceSites S M)`, the maximally mixed operator on `S`
  tensored with the partial trace over `S`; `ptraceSites_twirlSites` (`0 < q`): the twirl on `S` keeps the partial trace over `S`.
- Not in the core: brickwork layers (a circuit as a product of embedded gates on ordered sites), the degree-2 local twirl, positivity of the partial trace.
- **What is `Fin d`-indexed, and why.**
  (a) `cj` and the rest of its API (`cj_mul`, `cj_add`, `cj_posDef`, `integral_cj_comp(₂)`; each statement about `haarU` and `UG d` would be a mechanical copy with no consumer for another index type), the trace corollaries of `Twirl1`, `Twirl2`, `Twirl2Real` (`integral_trace_XPYQ`, ..., stated with `d` and `(d : ℂ)`; they follow from `twirl2gι_eq` by the same one-line rewriting if a consumer appears) and the moment tables `Twirl3`, `DiagMoments` (explicit formulas in `d` for the diagonal entries of `U diag(c) U†`, with case splits on which indices coincide; 170 occurrences of `Fin d` on 134 lines, and a generic `ι` would gain nothing the `Fin d` statements do not give).
  (b) `Poincare/` proves the coupling bound `var_le_of_pathGrad` on `UG d` and `haarU`, its only use; `Weingarten/` already uses the index set `Idx d k = Fin k → Fin d`; `RowDirichlet` is about the first row of a Haar unitary.
  (c) `Matrix/Pivots/Cholesky`, `Matrix/Pivots/SchurPivot`, `Matrix/Eigenvalues/Diagonalization`, `Spectral/{Psi, Alternant, Labels, CharFormula}` and `Spectral/HarishChandra/*`: leading principal minors, pivots `π_m`, flags of coordinate subspaces and the staircase labels `δ = (d-1, …, 0)` need a total order on the index set (the `Fin.castSucc` / `Fin.succ` peeling of the Harish-Chandra induction); a generic version needs `[LinearOrder ι]` or a chosen `ι ≃ Fin (card ι)`, and `Fin d` is the natural carrier of the statements about ordered eigenvalues.
  (d) `Matrix/Eigenvalues/SpectralSum`, `Matrix/Eigenvalues/TracePower`, `Matrix/Positive/Loewner`, `Matrix/Functions/Log`, `Entropy/Klein`, `Matrix/Positive/AffineInvariantForm`, `Matrix/HilbertSchmidt/Norm`, `Matrix/Eigenvalues/UnitaryInvariant`, `Matrix/Eigenvalues/SpectralSumDeriv`, `Entropy/Gradient`: spectral functionals and Loewner micro-lemmas that use `Fin d` only as a dimension (Mathlib's `IsHermitian.eigenvalues` is already indexed by any `Fintype`); there is no obstruction, but every use in `ExactEntropy`, `EntropyRates` and `Noisy` is `Fin d` (the walk `W_t` and the Kraus families live on `ℂ^d`), so the change would be `d → card ι` in the statements of these modules and at every call site. `Matrix/Basic` mixes generic lemmas (the vector sums of squares, `reindex_*_equiv`) with six `Fin d` trace and positivity facts (`trace_pow_mul_comm`, `trace_eq_ofReal`, `posDef_conjTranspose_mul_self_of_isUnit`, ...) and belongs with the modules of (d); `Matrix/HilbertSchmidt/Bicommutant`, `Matrix/PartialTrace` are generic already.
  (e) `Channel/{Kraus, HaarStep}` (maps on `Matrix (Fin d) (Fin d) ℂ`: the Kraus families and the Haar step of the walk on `ℂ^d`; `Kraus` sits on `Matrix/Basic`) and `Spectral/{PowerSums, Pieri, Master, PartitionPivots}` (power sums of a label `c : Fin d → ℝ`; `Pieri`, `Master` and `PartitionPivots` sit on the modules of (c)). `Circuit/Chain` and `Channel/EffectChain` are generic already (an abstract group `G` acting on an abstract state space `S`).

## 5. How the projects use the core, and the axioms check

- **`Monitored/ExactEntropy/` and `Monitored/EntropyRates/`** (entropy of `W_t = U_t B ⋯ U_1 B`; `EntropyRates` is the leaf library of the second-order results): most of their files import the core, most often `Spectral.PowerSums`
  (64 files), `Matrix.Eigenvalues.SpectralSum`, `Spectral.Master`, `Spectral.Alternant`, `Entropy.Klein`, `Matrix.HilbertSchmidt.Norm`, `Spectral.Psi`,
  `Probability.Integrable` and `Haar.DiagMoments`; `Spectral.PartitionPivots` is used by `Misc/ExactEntropy/OneStep/Zeta3`; `Spectral.HarishChandra.Assembly` is used by one or two files; `Rqc.Spectral.pieri` (`Spectral/Pieri`) is used by `Walk/Moments` (`E_altRatio_trace_rpow`, the process-level statement for an arbitrary base label), `Covariance/Master1`, whose `master1` is a short corollary; the label and moment derivatives of `Walk/Moments` and `Covariance/Master1` are short corollaries of `Rqc.hasDerivAt_integral_mul_rpow` (label derivatives) and `Rqc.hasDerivAt_integral_mul_specSum_rpow` (`E`-derivatives); the harmonic-number bounds of `Analysis/Harmonic` enter through `Tools/EulerMaclaurinKernel` (`EulerMaclaurin.H_le_one_add_log`, `H_mono`, `H_add_le`, `sum_inv_add`) and in `Covariance/CovB`, `FirstOrderTerm/Sums`. The walk `Walk.X` is an `Rqc.Chain` of the step `B`
  with the newest gate first (`Monitored/ExactEntropy/Walk/Chain.lean`, which also holds the newest-first recognition lemmas); `Variance.Pk`/`P1`/`cvar` are
  `Rqc.Chain.markovOpPow`/`markovOp`/`cvar` (by `rfl`), as is the one-operator step `Rqc.HaarStep.Ex` (`RqcLean/Channel/HaarStep.lean`, used by the `Variance/`, `ThetaFree/` and `LogFree/` gradient files, `Walk/Chain`, `Monitored/EntropyRates/Covariance/ZStep` and `Noisy`), the single variance telescope `Variance.var_telescope`
  (`Variance/Telescope.lean`) is derived from `Rqc.Chain.var_telescope_sub`, and `Walk.mult` peels paths with
  `Rqc.integral_pi_cons`. The three concentration proofs use `Rqc.tail_le_of_mean_var`; `Haar/Twirl2Real` serves `Covariance/ZStep`,
  `LogFree/StepM3` and `Monitored/ExactEntropy/Tools/IncrementTraces.lean` (the entropy-increment traces, used by `LogFree/StepM3`, `LogFree/HalfMoment` and `ThetaFree/IncrTwirl`); `Probability/{CauchySchwarz,Minkowski}` serve `Coefficient/Decomposition`, `AllTau/Holder`
  and `ThetaFree`. Walk-specific material (the walk, the one-step pivot algebra, the Covariance/Coefficient/FirstOrderTerm/AllTau rate notes, the Variance/ThetaFree/LogFree towers) stays in the
  projects. Its Statement files (`Statement.lean`, `*Statement*.lean`) are Mathlib-only and are bridged to the core as in section 2.
  The main theorems use the H-free consequences of `Rqc.HC.harishChandra` (no classical hypotheses); the entropy variance bounds use
  `Rqc.Poincare.var_le_of_pathGrad` (`ThetaFree/EntropyPath.lean`); `Rqc.poincareU` (`Misc/RqcLean/Haar/Poincare/Main`) discharges the Statement-layer hypothesis `PoincareU'` in `Misc/ExactEntropy/PoincareBridge.lean`.
- **`Monitored/Noisy/`** (Kraus-family chain `X_s = Φ*(U_s† X_{s-1} U_s)`: Theorems P, P′, N, Born transfer, and Theorem A in
  `Monitored/Noisy/TheoremA/`): 17 of its 30 files import the core; its only import from `ExactEntropy` is the Mathlib-only `Monitored/ExactEntropy/Statement.lean`. The step, the chain and `Ek` of `Monitored/Noisy/Statement.lean` are
  `Rqc.krausAdj`, `Rqc.Chain.chain` and `Rqc.Chain.markovOpPow` (`effStep_eq_krausAdj`, `chain_eq_chain`, `Ek_eq_markovOpPow` in
  `Monitored/Noisy/ExactMomentsProof.lean`), so `integral_chain`, the Markov step, restart and almost-sure nonvanishing come from `Circuit/Chain` and
  `Channel/{Kraus,EffectChain}`; `Misc/Noisy/SingleKrausProof.lean` rederives the closed form `Rqc.HaarStep.Ex_trace_sq` of `Channel/HaarStep` from Theorem P for one Kraus operator (`Ex_trace_sq_of_P`). Theorem A uses `Analysis.{Gronwall,Moments,Entropy,Monotone}`, `Haar.{Twirl2,Twirl2Real}`, `Matrix.Basic`, `Matrix.Eigenvalues.Diagonalization`, `Matrix.Positive.Loewner`, `Matrix.Eigenvalues.TracePower`, with `Channel.Kraus` entering in `Monitored/Noisy/TheoremA/Pathwise.lean`; `Monitored/Noisy/NoiseFloorProof.lean` uses `Analysis.KL`, and
  `Monitored/Noisy/TheoremA/Tools/NoiseBounds.lean` (Kraus noise bounds) sits on `Matrix.Basic`, `Matrix.Eigenvalues.TracePower`.
- **`Misc/PcgLean/`** (perfect-matching ensemble, Theorem 1.1, classical probability on a ring of bits) imports only `Analysis/KL`
  (Gibbs, Bernoulli KL, `x log(x/y)` identities) and `Analysis/Monotone` (the derivative-sign lemmas used by `Misc/PcgLean/Cert/QSound`), both
  through `Misc/PcgLean/Imports.lean`; there is no mathematical dependency beyond these scalar facts. Its trust-base definitions (`klb`, `tilt`, `xs`, `beta`, `piRing`, `condE`, `Aop`) do not
  mention the core.
- **`HigherMoment/PathGap/`** (gap of the path Hamiltonian of random two-site gates) uses `Haar/{Commutant, GroupTwirl, TensorPower, Twirl2Operator, PauliTwirl}`,
  `Haar/Weingarten/{LieIndex, LieOverlap, Casimir, CasimirBound, FormulaIndex, InvariantForm, PermCycles}`, `Matrix/Basic`, `Matrix/Projections/Chain`, `Matrix/Projections/CommutingFamilies`, `Matrix/Projections/EvenOddChain`, `Matrix/Projections/TwoLayers`, `Matrix/Projections/Eigenspaces`, `Matrix/Eigenvalues/LinearMapTrace`, `Matrix/Projections/TwoProjections`, `Matrix/Projections/FixedVectors`, `Pauli/Labels`, `Pauli/AnticommutationGraph`, `Pauli/Witt`, `Matrix/Positive/IntegerCertificate`, `Matrix/Projections/SpinTriangle` and `Circuit/Local`.
- **Not yet consumed.** `twirl2_operator` (the operator-form degree-2 twirl) and its product form `twirl2g_eq` have no direct
  project user: the projects use only the trace formulas derived from them (`integral_trace_XPYQ`, `integral_trace_mul_trace`,
  `integral_trace_conj_sq` and the `Haar/Twirl2Real` corollaries).
- **Axioms.** `RqcLean/Audit.lean` (`import RqcLean`) contains the `#print axioms` lines for the headline results above
  (`Rqc.HC.harishChandra`, `Rqc.twirl2_operator`, `Rqc.Weingarten.twirlK_eq_sum_Wg`, `Rqc.Weingarten.exists_eq_sum_permOp`, `Rqc.Chain.integral_chain`, `Rqc.klein`, the
  Kraus-map lemmas, ...). Each must print `[propext, Classical.choice, Quot.sound]` (or a subset). `lake build RqcLean`
  builds `Audit.lean` and prints the lines (it is not imported by the umbrella `RqcLean.lean`). To check one theorem without
  editing the repo, write a scratch file with `import RqcLean` and `#print axioms Rqc.klein` and run `lake env lean <file>`.
  Rules: never add a global `axiom`; keep every headline theorem at these three axioms; when adding a core module, regenerate
  the `RqcLean.lean` umbrella (it lists every module except `Audit`) and add the module's headline results to `Audit.lean`.

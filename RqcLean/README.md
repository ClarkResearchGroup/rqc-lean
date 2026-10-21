# RqcLean: core library for moments of Haar-random unitary circuits

Guide for a mathematician who wants to *use* the library. Status: waves W1-W5 of the refactor are in (see `git log`);
about 20k lines, 53 modules, no `sorry`, no `axiom`, no `native_decide`.

## 1. What it is, and how to import it

`RqcLean` (namespace `Rqc`) collects the project-independent mathematics extracted from the two research libraries in
this repository: Haar integration on `U(d)` (twirls of degree 1, 2 and the degree-3/4 moment tables of `U diag(c) U†`, the
law of a Haar row, Harish-Chandra's formula and the spherical functions, the Poincare inequality with constant `2/d`),
a generic Markov-chain API for chains driven by i.i.d. gates, matrix analysis (spectral frames, Loewner order, matrix
logarithm, Klein's inequality, von Neumann entropy, trace powers) and scalar analysis (entropy, Gronwall, Euler-Maclaurin).
It depends only on Mathlib and never imports project files.

```lean
import RqcLean                      -- everything except RqcLean.Audit
import RqcLean.Haar.Twirl2          -- or individual modules
import RqcLean.Spectral.HarishChandra.Assembly
```

Build with `lake build RqcLean` (Mathlib `403547f`, Lean `v4.34.0-rc2`; see `../CLAUDE.md` for putting `lake` on `PATH`).
`RqcLean/Audit.lean` is not imported by the umbrella; building the library prints its axiom checks (section 5).

## 2. Conventions

**Namespaces.** Everything is in `Rqc`. Names that would be too generic live in nested namespaces:
`Rqc.Cubic` (degree-3 twirl), `Rqc.DiagMoments` (diagonal tables), `Rqc.HC` (Dirichlet row, secular map, Schur complement
`schurC`, Harish-Chandra), `Rqc.Spherical` (alternants, `vand`, `staircase`, `shift`, alternant-form `psi`), `Rqc.Spectral`
(pivot-transform `psi`, `HarishChandra`, `master`), `Rqc.CharFormula`, `Rqc.PowerSums` (`p`, `ε`, `κ`), `Rqc.Poincare`
(proof of the Poincare inequality), `Rqc.Chain`, `Rqc.LogConvex`, `Rqc.ChebSplit`, `Rqc.DetFloor`, `Rqc.LogRatioBound`,
`Rqc.EulerMaclaurin`, `Rqc.SqrtResolvent`. Check the file header of a module for its namespace; `open Rqc.PowerSums` etc.

**Objects.**
- `UG d := Matrix.unitaryGroup (Fin d) ℂ` (an `abbrev`, `d` explicit). Matrices are `Matrix (Fin d) (Fin d) ℂ`, always
  indexed by `Fin d`; operators on `ℂ^d ⊗ ℂ^d` are `Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ` with Kronecker product `⊗ₖ`
  and `swapOp` for SWAP. A unitary enters formulas through the coercion `(U : Matrix (Fin d) (Fin d) ℂ)`.
- `haarU : Measure (UG d)` is the Haar *probability* measure (`d` implicit; write `haarU (d := d)` if inference fails).
- `cj U X = U * X * star U` (`U X U†`, an `abbrev`). `cp C U` is the same matrix with the arguments flipped
  (`cp_eq_cj` is `rfl`).
- **V-form.** The Haar files of wave 2 state the master trace formulas for `star U * X * U` (`U† X U`), e.g.
  `integral_trace_conj`; the `cp` versions (`int_cp_lin`, `int_cp_AVAV`) are the `U C U†` form, obtained by inversion
  invariance. By Haar invariance the two have the same law.
- `mint μ F = (∫ F x i j ∂μ)ᵢⱼ` is the entrywise integral of a continuous matrix-valued function on a compact probability
  space (`Fin d`-indexed matrices only). For operators on `Fin d × Fin d` the twirls are written out as
  `Matrix.of fun p q => ∫ U, … p q ∂haarU`.
- Loewner order is never the matrix `≤`; it is `(B - A).PosSemidef`, `(c • 1 - H).PosSemidef`, `(H + c • 1).PosSemidef`.
- Several functions are total by convention: `specSum f X`, `vnEntropy X`, `vnGradSq X`, `mlog X` are `0` off the
  Hermitian matrices; division by zero is `0` (e.g. `Rqc.Spherical.psi` at repeated labels).
- `Mat` and `𝕄` in module headers are local notations, not exported.

**Hypotheses on `d`.** Degree 1 needs `0 < d`; degree 2 needs `2 ≤ d` (`hd : 2 ≤ d`); the degree-3 table `3 ≤ d`; `diag4`
needs `4 ≤ d`. `harishChandra`, `master` and `poincareU` hold for every `d`; the Dirichlet statements are for `U(k+1)`
and the degree-2/degree-4 spherical expansions for `d = k + 2` / `k + 4`.

**Real vs complex.** Twirl identities are complex matrix identities; trace formulas are complex-valued. Real parts appear
where a real moment is wanted: `integral_trace_conj_sq_real` (`Re tr`), `Rqc.Cubic.E_diag` (`(Ct c U k k).re`, since
diagonal entries of `U diag(c) U†` are real), versus the complex `E_diag_complex`. Eigenvalue-side statements are real
(`specSum`, `vnEntropy`, `Rqc.PowerSums.p c j : ℝ`).

**Statement files vs library definitions.** Each project keeps `*Statement*.lean` files that import only Mathlib and
define, from scratch, every object in its headline theorems (`ExactEntropyStatement.U`, `haar`, `hs`, `PoincareU'`, ...).
Those files are the audit surface: a reader checks what is proved by reading one Mathlib-only file and running
`#print axioms`. The project proofs then bridge to this core, mostly by `rfl`: `haar_eq : haar = Rqc.haarU := rfl`,
`hs_eq : hs M = Rqc.hs M := rfl`, `PoincareU'_iff` (`Iff.rfl`). Consequently the *bodies* of `haarU`, `frobSq`, `hs` and
`PoincareU` must not change, and the core must never import a project or Statement file (the Statement-layer bridge
`ExactEntropyStatement.poincareU'` therefore lives in `ExactEntropy/PoincareBridge.lean`). Do not edit a Statement file
without saying so.

**Name traps.** `Rqc.Spectral.psi α X` is the pivot transform (definition); `Rqc.Spherical.psi α y` is the alternant
ratio; they are equal at simple spectra by Harish-Chandra. `Rqc.LogConvex.mt` is a scalar moment (`NoisyA.mt` in the
project is a matrix function). `Rqc.DiagMoments.E_k3` is `E[C̃_aa² C̃_bb]`, `E_k3_closed` is `E[C̃_aa C̃_bb²]` (roles
swapped). `vnEntropy`, `vnGradSq` keep the historic lemma prefixes `Sm_`, `Gm_`. `twirl`, `twirl2g`, `twirl2` are
degree 1, mixed degree 2, and the diagonal case `B = A`.

## 3. Module map

### Analysis (Mathlib only; scalar real analysis)
| Module | Provides |
|---|---|
| `Analysis/ExpLog` | elementary exponential inequalities: `e^{-x} ≤ 1 - x + x²/2`, `(1+x)^t ≤ e^{tx}`, `|e^{-u} - 1| ≤ |u|e^{|u|}` |
| `Analysis/LogTaylor` | `|log(1+u) - u| ≤ u²`; determinant floor `DetFloor`; `LogRatioBound.logratio_bound` |
| `Analysis/Sums` | geometric sums `Σ_{j≤N} e^{-aj} ≤ 1/a` |
| `Analysis/Entropy` | Shannon entropy `Sent`, `sqLogVar`, Gibbs and pointwise Klein inequalities, `|x log x| ≤ x² + e⁻¹` |
| `Analysis/Gronwall` | triangular discrete Gronwall lemmas (abstract and linear-system forms) |
| `Analysis/Moments` | `mt x k = (1/d)Σ xᵢᵏ`: monotonicity and log-convexity from Chebyshev's sum inequality |
| `Analysis/EulerMaclaurin` | Euler-Maclaurin with two Bernoulli terms on `[0,1]`; the kernel `g(τ,u) = (e^{-τu} - 1)/u`; `φ(x) = x/(1 - e^{-x})` tail bound |

### Probability
| Module | Provides |
|---|---|
| `Probability/Integrable` | continuous functions on compact spaces are integrable; `E g² - (E g)² = E (g - E g)²` |
| `Probability/Path` | Fubini steps for i.i.d. path measures `Measure.pi`: peel first/last coordinate, `splitPath` |
| `Probability/ChebSplit` | Chebyshev split at `Z = 1/2`: `|E log Z|`, `|E D(Z-1)/Z|` and the assembled bound `fluct` |

### Matrix
| Module | Provides |
|---|---|
| `Matrix/Basic` | `tr (PQ)ⁿ = tr (QP)ⁿ`; traces of Hermitian products are real; `0 ≤ re tr(PQ)` for PSD |
| `Matrix/Frobenius` | `frobSq M = Σ‖Mᵢⱼ‖²`, `hs M = √frobSq M`, unitary invariance, `‖Mx‖² ≤ frobSq M ‖x‖²`, `|re tr(AM)| ≤ hs A hs M` |
| `Matrix/SpecSum` | `specSum f X = Σ f(λᵢ)`, `specIn a b`, continuity of spectral sums, closedness of `specIn`, `Σ λᵢ = re tr`, `Σ log λᵢ = log re det` |
| `Matrix/UnitaryInvariant` | `IsSpectral f` (unitary invariance), same charpoly ⇒ unitarily similar, `f(MM†) = f(M†M)`, `eig_mul_conj_eq` |
| `Matrix/Frame` | spectral theorem `spec_eq`, `conjDiag U x = U diag(x) U*`, the frame `F` of a PSD matrix and Gram-word traces |
| `Matrix/Loewner` | Loewner-order micro-lemmas: quadratic forms (Cauchy-Schwarz `abs_re_quad_le`), eigenvalue/diagonal bounds (`psd_sub_of_eig_ge/le`), `-c ⪯ H ⪯ c ⇒ H² ⪯ c²` |
| `Matrix/TracePower` | Peierls-Jensen, monotonicity of `tr Xⁿ`, PSD Minkowski/Hölder, Kraus noise bounds |
| `Matrix/Poly` | matrix polynomials in a real parameter (`IsPolyMat`), `(X + tM)ⁿ` coefficients, tail and coefficient bounds |
| `Matrix/AffSq` | affine-invariant form `affSq X E = re tr(X⁻¹ E X⁻¹ E)` and its diagonal formula |
| `Matrix/Log` | `mlog`, resolvent `(H + u)⁻¹`, `log x = ∫₀^∞ (1/(1+u) - 1/(x+u)) du`, matrix path formula |
| `Matrix/SqrtResolvent` | `√y` as a resolvent integral; "Lemma R at α = 1/2" (trace-concavity Taylor bound for `Σ√μᵢ`) |
| `Matrix/Klein` | von Neumann entropy `vnEntropy`, Klein's inequality, `Drel`, two-sided Klein bound `klein2`, Loewner modulus |
| `Matrix/EntropyGrad` | gradient `gradS` of the entropy, sandwich norm `sandwichNormSq`, Klein's inequality in gradient form `klein_grad`, Jensen for entrywise matrix integrals |
| `Matrix/SchurTest` | Schur test for the logarithm term: `schur_bound`, `logterm_hs_le` |
| `Matrix/Pivot` | top-left blocks, `colAbove`, Schur pivot `schurPivot`, generic pivot algebra (`pivA_*`) |
| `Matrix/Cholesky` | `pivots` as minor ratios, QR (`exists_QR`), `pivotTransform`, Haar peeling `gs_peel`, Schur complement `HC.schurC` |

### Haar
| Module | Provides |
|---|---|
| `Haar/Basic` | `UG`, `haarU` and all invariance instances, integrability, determinants of unitaries |
| `Haar/Conj` | `cj`, `cp`: multiplicativity, trace invariance, continuity, positive-definiteness |
| `Haar/MatrixIntegral` | `mint` and its linearity lemmas |
| `Haar/Commutant` | special unitaries (`reflectU`, `permU`, `phaseU`, `rotU`), scalar commutant, commutant of `U ⊗ U` |
| `Haar/Twirl1` | degree-1 twirl `∫ U X U†` |
| `Haar/Twirl2` | degree-2 twirl in product form, master trace integrals, `U C U†` convention, entropy-increment traces |
| `Haar/Twirl2Operator` | degree-2 twirl of an arbitrary operator on `ℂ^d ⊗ ℂ^d` |
| `Haar/Twirl3` | degree-3 moments of `U diag(c) U†` for `Σc = 0` (`Rqc.Cubic`) |
| `Haar/DiagMoments` | closed-form degree-2/3/4 tables for the diagonal and off-diagonal entries (`Rqc.DiagMoments`) |
| `Haar/RowDirichlet` | a Haar row has Dirichlet(1,…,1) squared moduli; Dirichlet moments |

### Haar/Poincare (all in `Rqc.Poincare` except the statement and the headline)
| Module | Provides |
|---|---|
| `Poincare/Statement` | `Rqc.PoincareU d` and its Lipschitz corollary `PoincareU_lip` |
| `Poincare/ShortLog` | every unitary is `exp(iH)` with a *short* Hermitian `H` (`exists_short_log`, constant `Bd`) |
| `Poincare/Path` | paths `U exp(iθK)`, chordal HS bound, upper gradients along paths (`ug_path`) |
| `Poincare/Mollifier` | approximate identity `κn` on `U(d)`, mollifications `gSm`, `ΓSm`, convergence of `varU` |
| `Poincare/Coupling` | geodesic coupling: `varU f ≤ Bd d/(2(d²-1)) ∫ tr Φ²` for a path gradient `Φ` (`PathGrad`) |
| `Poincare/Smooth` | path gradients of mollifications; `var_le_of_upperGrad` |
| `Poincare/Main` | `Rqc.poincareU d : PoincareU d` for every `d`, no hypotheses |

### Spectral
| Module | Provides |
|---|---|
| `Spectral/PowerSums` | `p c j = Σ cᵢʲ`, `ε c = ‖c‖`, `κ d c = d p₂/(d²-1)` and their elementary bounds |
| `Spectral/Alternant` | alternants, Vandermonde ratios, `staircase`, `shift`, node shift, `master_pointwise`, `cm` |
| `Spectral/Labels` | labels `δ + n eₘ` (`emLabel`) and `δ + μ` (`partLabel`) |
| `Spectral/CharFormula` | `p₂² = s₄ - s₃₁ + 2s₂₂ - s₂₁₁ + s₁₁₁₁` as alternants; Weyl dimensions `n_μ` |
| `Spectral/Psi` | `psi` as a pivot transform, `HarishChandra d`, `master`, degree-2 and degree-4 spherical expansions |

### Spectral/HarishChandra (proof of `Rqc.HC.harishChandra`)
| Module | Provides |
|---|---|
| `HarishChandra/BoxIntegral` | `∫_box det[f_l(ν_j)] = det[∫ f_l]`, telescoping to an alternant |
| `HarishChandra/Secular` | secular map `phiW`, Jacobian `Δ⁺(ν)/Δ⁺(z)`, Dixon-Anderson, spectrum of a compression |
| `HarishChandra/Peel` | Haar peeling `psi_peel` |
| `HarishChandra/Assembly` | induction on `d`: `harishChandra` |

### Circuit
| Module | Provides |
|---|---|
| `Circuit/Chain` | chains `x ↦ φ(g, x)` driven by i.i.d. gates: kernel powers, `integral_chain`, `tower`, Doob variance telescope |

## 4. Main results

`p_j := Σᵢ cᵢʲ = Rqc.PowerSums.p c j`, `κ := d p₂/(d²-1)`, `Ct c U := cj U (diag c)`, `C̃ := U diag(c) U†`.

### 4.1 Haar measure (`Haar/Basic`, `Haar/Commutant`, `Haar/MatrixIntegral`)
- `haarU` is a Haar probability measure with instances `IsHaarMeasure`, `IsProbabilityMeasure`, `IsMulLeftInvariant`,
  `IsMulRightInvariant`, `IsInvInvariant`; `haarU_map_mul_right g₀ : map (· * g₀) haarU = haarU`; `UG d` is compact and
  second countable. Integrability: `integrable_haarU_of_continuous`, `integrable_entry`, `integral_re_haarU`.
- `eq_smul_one_of_comm_unitary`: a matrix commuting with every unitary is a scalar.
- `eq_of_invariant` (`2 ≤ d`): `T` commuting with all `V ⊗ V` ⇒ `T = x·1 + y·swapOp`. `integral_conj_invariant`: if
  `R F(U) R† = F(VU)` then the entrywise integral of `F` commutes with `R`.

### 4.2 Degree-1 twirl (`Haar/Twirl1`)
- `twirl_eq` (`0 < d`): `∫ U X U† dU = (tr X / d)·1`. `trace_twirl`, `twirl_conj_invariant`.
- `integral_trace_conj`: `E tr(A U† X U) = tr A · tr X / d`.
- `integral_conjV`, `integral_conjV_apply`: `E U† P U = (tr P / d)·1`, entrywise.

### 4.3 Degree-2 twirl (`Haar/Twirl2`, `Haar/Twirl2Operator`), `2 ≤ d`
- **Operator form** `twirl2_operator`: for every `X` on `ℂ^d ⊗ ℂ^d`,
  `∫ (U⊗U) X (U⊗U)† dU = a·1 + b·SWAP`, `a = (tr X - tr(SWAP X)/d)/(d²-1)`, `b = (tr(SWAP X) - tr X/d)/(d²-1)`.
  Every degree-(2,2) moment `∫ U_ij U_kl conj(U_mn) conj(U_pq)` is an entry of this identity for a matrix unit `X`
  (recipe in the module docstring).
- **Product form** `twirl2g_eq` (also `twirl2g_eq_of_operator`, the case `X = A ⊗ B`):
  `∫ (UAU†) ⊗ (UBU†) dU = x·1 + y·SWAP`, `x = (d trA trB - tr AB)/(d(d²-1))`, `y = (d tr AB - trA trB)/(d(d²-1))`.
  `twirl2_eq` is `B = A`; `twirl2_traceless`: if `tr C = 0`, `twirl2 C = (tr C²/(d²-1))·(SWAP - 1/d)`.
- **Trace formulas** (V-form):
  - `integral_trace_XPYQ`: `E tr(X U†PU Y U†QU) = (trX trY tr PQ + tr XY trP trQ)/(d²-1) - (tr XY tr PQ + trX trY trP trQ)/(d(d²-1))`.
  - `integral_trace_mul_trace`: `E tr(X U†PU) tr(Y U†QU) = [(d trP trQ - tr PQ) trX trY + (d tr PQ - trP trQ) tr XY]/(d(d²-1))`.
  - `integral_trace_conj_sq`: `E tr(A U†XU)² = x_A (tr X)² + y_A tr X²`, with `x_A, y_A` as above for `B = A`.
  - `integral_trace_conj_AVAV`: `E tr(A V A V)`, `V = U†XU`, `= x_A tr X² + y_A (tr X)²`.
  - `integral_trace_conj_sq_real`: Hermitian `Φ, H`, `tr Φ = 0`: `E (Re tr(Φ U H U†))² = tr Φ² (tr H² - (tr H)²/d)/(d²-1)`.
  - `U C U†` convention: `int_cp_lin`, `int_cp_AVAV`, and the means `int_t1`, `int_t2_sq`, `int_t3`.

### 4.4 Degree-3 moments (`Haar/Twirl3`, `Haar/DiagMoments`)
Assume `Σ cᵢ = 0`. `Rqc.Cubic` (proved by invariance under phases, permutations and one rational rotation, plus the
degree-2 twirl; no Weingarten calculus):
- `E_diag`: `E C̃_kk = 0`. `E_diag_sq` (`2 ≤ d`): `E C̃_kk² = p₂/(d(d+1))`. `E_offdiag_sq` (`2 ≤ d`, `i ≠ k`):
  `E |C̃_ik|² = p₂/(d²-1)`. `E_diag_cube` (`3 ≤ d`): `E C̃_kk³ = 2p₃/(d(d+1)(d+2))`.
- `E_colAbove_normSq`: `E Σ_{i<k} |C̃_ik|² = k p₂/(d²-1)`. `E_bCb` (`3 ≤ d`): `E b†C'b = k(dk-2)p₃/((d-2)(d-1)(d+1)(d+2))`
  for the column `b` above the diagonal and `C'` the top-left block.

`Rqc.DiagMoments` (all patterns, `a, b, e` distinct): `E_diag_mul_diag`: `E C̃_aa C̃_bb = -p₂/(d(d²-1))`;
`E_h3` (`h₃ = 2p₃/(d(d+1)(d+2))`); `E_k3` (`E C̃_aa² C̃_bb = -h₃/(d-1)`); `E_g3` (`E C̃_aa |C̃_ab|² = p₃/((d²-1)(d+2))`);
`E_l3` (`E C̃_ee |C̃_ab|² = -2g₃/(d-2)`); `E_f3` (`E C̃_ab C̃_bc C̃_ca = d p₃/((d-2)(d²-1)(d+2))`); `E_k111`
(`E C̃_aa C̃_bb C̃_ee = 2h₃/((d-1)(d-2))`); `E_det3` (`E det C̃_[3] = 2p₃/(d(d-1)(d-2))`). Degree four:
`m4diag_eq`/`sphere_moment4`: `E C̃₁₁⁴ = (3p₂² + 6p₄)/(d(d+1)(d+2)(d+3))` (`h4`); `h4_bounds`; `diag4` (`4 ≤ d`, `Σ Kᵢ = 0`):
`E (Σ Kᵢ C̃ᵢᵢ)⁴ ≤ c_b · h₄ · (Σ Kᵢ²)²`, `c_b = 3(d²-3d+3)/((d-2)(d-3))` (`cb`); relations `dm4_rel1`..`dm4_rel3`.

### 4.5 Law of a Haar row (`Haar/RowDirichlet`, namespace `Rqc.HC`)
- `map_rowNormSq_haar`: for `V` Haar on `U(k+1)`, `w = (|V₀ᵢ|²)ᵢ` is Dirichlet(1,…,1): its law is the image of `k!·Lebesgue`
  on `{x ∈ ℝᵏ : x ≥ 0, Σx ≤ 1}` under `x ↦ (x, 1 - Σx)`. Integral/lintegral forms: `integral_rowNormSq_haar`,
  `lintegral_rowNormSq_haar`.
- `dirichlet_moment`: `E ∏ᵢ wᵢ^{aᵢ} = k! ∏ᵢ aᵢ! / (k + Σ aᵢ)!`.

### 4.6 Harish-Chandra and spherical functions (`Spectral/*`)
- `Rqc.Spectral.psi α X = E_V ∏ᵢ πᵢ(V X V†)^{αᵢ - δᵢ}` (`psi_def`), `δ = staircase d = (d-1,…,0)`, `πᵢ` the Cholesky pivots
  (`pivots`, `pivots_eq : πᵢ = Δᵢ₊₁/Δᵢ` for `K ≻ 0`). `psi_staircase` (`ψ_δ = 1`), `psi_conj` (unitary invariance), `psi_pos`,
  `continuousOn_psi`, `psi_emLabel_one` (`ψ_{δ+e₁}(X) = tr X / d`).
- **Harish-Chandra's formula** `Rqc.HC.harishChandra (d : ℕ) : Rqc.Spectral.HarishChandra d`, i.e. for a simple positive
  spectrum `y` and a label `α` with distinct entries, `Rqc.Spherical.psi α y = Rqc.Spectral.psi α (diag y)` where
  `psi α y = (Δ(δ)/Δ(α)) a_α(y)/a_δ(y)`. It is proved, unconditionally. The consumers take `H : HarishChandra d` as a
  hypothesis: pass `(Rqc.HC.harishChandra d)`. (A stale docstring in `Spectral/Psi.lean` still says "not formalised".)
- `Rqc.Spectral.master (H) (hX : X.PosDef) (n : ℝ)`: `tr Xⁿ = Σₘ cₘ(n) ψ_{δ+neₘ}(X)`, `cₘ(n) = Δ(δ+neₘ)/Δ(δ)` (`Spherical.cm`).
  Degree 2 (`d = k + 2`): `trace_sq_eq_psi` (`(tr X)² = n₍₂₎ψ₍₂₎ + n₍₁,₁₎ψ₍₁,₁₎`), `specSum_sq_eq_psi`; degree 4
  (`d = k + 4`): `specSum_sq_sq_eq_psi`, from `CharFormula.charformula22` and the Weyl dimensions `nμ_closed_forms`
  (`n₍₄₎ = d(d+1)(d+2)(d+3)/24`, …), with `sum_chi_n : Σ χ_μ n_μ = d²`.
- Algebra: `Spherical.node_shift` (`p_n(y) a_α(y) = Σₘ a_{α+neₘ}(y)`), `master_pointwise`, `vand_shift_mul`.
- Proof ingredients, reusable: `HC.integral_box_det`, `HC.hasFDerivAt_phi`, `HC.abs_det_jacM`, `HC.lintegral_rowNormSq_haar_box`
  (Dixon-Anderson), `HC.charpoly_compression`, `HC.exists_unitary_compression`, `HC.psi_peel`.

### 4.7 Poincare inequality on U(d) (`Haar/Poincare/*`)
- `Rqc.PoincareU d`: for continuous phase-invariant `g` and continuous `Γ` with `|g v - g u| ≤ (Γ u + δ) hs(v - u)`
  for `v` near `u` (every `δ > 0`), `Var_haar g ≤ (2/d) ∫ Γ² dhaar`.
- **`Rqc.poincareU (d : ℕ) : PoincareU d`**, for every `d`, no hypotheses. Corollary `Rqc.PoincareU_lip`: a phase-invariant
  `L`-Lipschitz `g` (in `hs`) has `Var g ≤ (2/d) L²`.
- Proof: geodesic coupling, not Bakry-Emery. `Poincare.exists_short_log` (`tr H² - (tr H)²/d ≤ Bd d`), `Poincare.var_le_of_pathGrad`
  (`varU f ≤ Bd d/(2(d²-1)) ∫ tr Φ²`, using `integral_trace_conj_sq_real`), `Bd_le : Bd d/(2(d²-1)) ≤ 2/d`,
  `Poincare.var_le_of_upperGrad` (the `2 ≤ d` case), `Poincare.ug_path`.

### 4.8 i.i.d. chains (`Circuit/Chain`, namespace `Rqc.Chain`; `Probability/Path`)
For a gate space `(G, μ)` and a step `φ : G → S → S`: `chain φ x t g` applies `g 0, …, g (t-1)`; `kernel μ φ f x = ∫ f(φ g x) dμ`;
`kernelPow μ φ t`; `cvar μ φ h y = P(h²)(y) - (P h(y))²`; `ChainIntegrable μ φ x f` (integrability of `f(X_s)` for all `s`).
- `integral_chain`: `∫ f(X_t) dμ^{⊗t} = (Pᵗ f)(x)`. `tower`: `∫ f(X_{j+s}) = ∫ (Pˢ f)(X_j)`.
- `var_telescope`: `Var f(X_t) = Σ_{j<t} E[cvar (P^{t-1-j} f)(X_j)]` (exact Doob telescope); also `variance_telescope`
  (Mathlib's `variance`) and `var_telescope_explicit`.
- Integrability criteria: `ChainIntegrable.of_continuous` (compact second-countable `G`, jointly continuous `φ`, continuous `f`)
  with `integral_chain_of_continuous`, `tower_of_continuous`, `var_telescope_of_continuous`; `ChainIntegrable.of_bounded`.
  `integral_comp_rev` transfers all of this to the newest-gate-first labelling.

### 4.9 Matrix analysis (`Matrix/*`)
- **Spectral sums and frames.** `specSum_id`, `specSum_log`, `continuousOn_specSum`; `spec_eq`, `conjDiag`, `frame_mul_conjTranspose`,
  `trace_conj_pow_eq_gram`; `IsSpectral.swap`, `unitarily_similar_of_charpoly`; QR `exists_QR`; pivots
  `pivots_upperTriangular_conj`.
- **Klein and entropy.** `vnEntropy X` = entropy of `X/tr X`. `klein` (eigenbasis form), `klein_mlog`:
  `re tr(ρ' log ρ) ≤ re tr(ρ' log ρ')` for states; `Drel_nonneg`, `Drel_le_log` (`ρ' ⪯ rρ ⇒ D(ρ'‖ρ) ≤ log r`);
  `klein2`: `S(X') - S(X) ≤ √(vnGradSq X · affSq X (X'-X)) · tr X / tr X'`; `S_loewner_log`: `Y ≥ aX`, `Y ≤ bX ⇒
  |S X - S Y| ≤ (b/a - a/b) log d`; `gradS`, `trace_mul_gradS`, `Nw_gradS`.
- **Matrix logarithm.** `mlog`, `mlog_mono`, `mlog_smul`; `integral_log_resolvent`; `re_trace_mlog_eq_integral`
  (`re tr(Y log A) = ∫₀^∞ re tr(Y((1+u)⁻¹ - (A+u)⁻¹)) du`); `log_diff_eq_iint` (path formula with domination `norm_phi_le`);
  `schur_bound`, `logterm_hs_le` (`hs(M†(log(M(1+C)M†) - log MM†)M) ≤ (1-ε)⁻¹ √re tr(ΓCΓC)`);
  `SqrtResolvent.sqrt_eq_integral`, `SqrtResolvent.lemmaR_half`.
- **Loewner and trace powers.** `sq_le_of_bounds`, `posDef_mem_specIn`, `diag_conj_bounds`, `affSq_le_of_ge`;
  `peierls` (`(re u†Yu)ⁿ ≤ (re u†u)ⁿ⁻¹ re u†Yⁿu`), `trace_pow_mono` (`0 ⪯ X ⪯ Y ⇒ tr Xⁿ ≤ tr Yⁿ`), `psd_minkowski`, `psd_holder_le`,
  `noise_pow_le` (Kraus sums with `ΣKK† ⪯ η`, `ΣK†K ⪯ η`: `tr 𝒩(σ)ⁿ ≤ ηⁿ tr σⁿ`), `IsPolyMat` with `coeff_bound`, `poly_tail_le`.

### 4.10 Scalar analysis (`Analysis/*`, `Probability/ChebSplit`)
`abs_mul_log_le`, `gibbs`, `klein_pointwise`, `Sent_le_log`; `abs_r_le_sq`, `DetFloor.log_one_add_ge`, `DetFloor.det_floor`,
`LogRatioBound.logratio_bound`; `exp_neg_le_one_sub_add_sq_half`, `abs_exp_neg_sub_one_le`, `sum_exp_neg_le`;
`tri_gronwall_unif`, `tri_gronwall_fin`, `tri_gronwall_linear_unif`; `LogConvex.mt_mul_le`, `LogConvex.prod_mt_le`
(anchored log-convexity `∏ m̃_{kᵢ} ≤ m̃_{1+Σ(kᵢ-1)}`); `EulerMaclaurin.euler_maclaurin_eq`, `euler_maclaurin_bound`
(remainder `≤ n⁻⁴/720 ∫|f⁗|`), `EulerMaclaurin.phi_tail`; `ChebSplit.abs_integral_log_le'`
(`|E log Z| ≤ (5 + 4Λ₀) Var Z`), `ChebSplit.fluct`.

## 5. How the projects use the core, and the axioms check

- **`ExactEntropy/`** (entropy of `W_t = U_t B ⋯ U_1 B`): 121 files import the core, mainly `Spectral.PowerSums`,
  `Matrix.SpecSum`, `Analysis.EulerMaclaurin`, `Spectral.*`, `Matrix.Klein`, `Haar.DiagMoments`. Walk-specific material
  (the walk, `HaarStep`, `affSq_step`, the Rate/Variance/Route2/Od towers) stays in the project. Its Statement files
  (`Statement.lean`, `*Statement*.lean`) are Mathlib-only and are bridged to the core as in section 2. The main
  theorems call `Rqc.HC.harishChandra` directly (no classical hypotheses); `Rqc.poincareU` is used in `Route2/StepVar.lean`
  and discharges the Statement-layer hypothesis `PoincareU'` in `PoincareBridge.lean`.
- **`ExactEntropy/Noisy/`** (Kraus-family chain `X_s = Φ*(U_s† X_{s-1} U_s)`, exact second moments, noise-floor bounds) imports
  `Matrix.SpecSum` and `Probability.Path`. **`ExactEntropy/NoisyA/`** (Theorem A, the leading-order moment hierarchy) imports
  `Analysis.Gronwall`, `Analysis.Moments`, `Haar.Twirl2`, `Matrix.{Basic,Frame,Loewner,Poly,SpecSum,TracePower}`.
- **`PcgLean/`** (perfect-matching ensemble, Theorem 1.1, classical probability on a ring of bits) does not import the core
  yet; there is no mathematical dependency. `Circuit/Chain` and `Haar/Twirl2Operator` are new generic APIs that no
  project consumes yet (the chain API is meant for both the walk step and the Kraus chain).
- **Axioms.** `RqcLean/Audit.lean` (`import RqcLean`) contains 233 `#print axioms` lines for the headline results above
  (`Rqc.poincareU`, `Rqc.HC.harishChandra`, `Rqc.twirl2_operator`, `Rqc.Chain.integral_chain`, `Rqc.klein`, ...).
  Each must print `[propext, Classical.choice, Quot.sound]`; the commit message of every refactor wave (W1-W5) records a
  green build with all `#print axioms` standard, and the pre-refactor build is documented in `../INVENTORY.md`. To check one
  theorem without editing the repo, write a scratch file with `import RqcLean` and `#print axioms Rqc.poincareU` and run
  `lake env lean <file>`. Rules: never add a global `axiom`; keep every headline theorem at these three axioms.

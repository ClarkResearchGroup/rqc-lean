# rqc-lean inventory

State after the refactor of 2026-10-20 to 2026-10-21: commits `eee49b6` to `d6cb07e` (waves W1 to W7) on top of the import
commit `bfe52a0`. Counts come from the working tree and the last full build; per-directory descriptions come from module
docstrings. See `README.md` for the overview and `CLAUDE.md` for working notes.

## Summary

- **Starting point (`bfe52a0`).** Two libraries that shared no code: `ExactEntropy` (213 files, 71.4k lines, built as stacked
  generations of results: a core theorem, four rate notes, three variance bounds, three concentration theorems, then the
  noisy-channel theorems) and `PcgLean` (27 files, 5.7k lines). Both built on Mathlib `403547f` (287 warnings, 598
  `#print axioms` outputs, all standard).
- **Now: four libraries.** The core `RqcLean` (61 files, 21.0k lines, namespace `Rqc`: moments of Haar-random unitary circuits)
  and three project libraries: `ExactEntropy` (144 files, 38.6k lines), `Noisy` (32 files, 12.4k lines), `PcgLean` (28 files,
  5.5k lines). Projects import the core; the core imports only Mathlib.
- **Verification (2026-10-21).** `lake build` of all four libraries: 3646 jobs, 0 errors, 325 warnings (mostly deprecated
  Mathlib names and unused simp arguments), 678 `#print axioms` outputs in the log, all `[propext, Classical.choice, Quot.sound]`
  or a subset. No `sorry`, `axiom`, `native_decide` or `opaque` in code. The 42 headline theorems (listed in `README.md`) are
  unchanged in name, statement and axioms; this was checked against the pre-refactor baseline with a scratch Lean file of
  `#print axioms` and `#check` lines (not in the repo).
- **Audit surface.** The 12 `*Statement*.lean` files (ten in `ExactEntropy/`, `Noisy/Statement.lean`,
  `Noisy/TheoremA/Statement.lean`) and `Noisy/TheoremA/Hierarchy.lean` are byte-identical to the baseline except the two Noisy
  Statement files, which changed only in module paths after the move to `Noisy/` (two import lines and three docstring path
  mentions). The core definitions that the Statement files bridge to by `rfl` (`haarU`, `frobSq`, `hs`, `PoincareU`) keep
  their bodies.
- **Spine decoupled.** `ExactEntropyStatement.theorem1Lim` and `theoremConc3` no longer import the rate notes: the import
  closure of `ExactEntropy.Theorem1Lim` fell from 191 to 117 modules (65 here, 52 in the core) and contains no `Rate*` or
  `Final` module.

## Layout

### `RqcLean/` (core; 61 files, 21.0k lines; `RqcLean/README.md` has the module map and main results)

| directory | files / lines | content |
|---|---|---|
| `Analysis/` | 9 / 1.4k | `ExpLog`, `LogTaylor` (log-Taylor bounds), `Sums`, `Entropy`, `KL`, `Gronwall`, `Moments` (log-convexity), `Monotone`, `EulerMaclaurin` (generic formula) |
| `Probability/` | 5 / 0.3k | `Integrable`, `Path` (i.i.d. path measures), `Tail` (shifted Chebyshev), `CauchySchwarz`, `Minkowski` |
| `Matrix/` | 13 / 4.9k | `Basic`, `Frobenius`, `SpecSum`, `UnitaryInvariant`, `Frame`, `Loewner`, `TracePower`, `AffSq`, `Log`, `Klein`, `EntropyGrad`, `Pivot`, `Cholesky` |
| `Haar/` | 18 / 6.8k | `Basic` (`UG`, `haarU`), `Conj`, `MatrixIntegral`, `Commutant`, `Twirl1`, `Twirl2`, `Twirl2Operator`, `Twirl2Real`, `Twirl3`, `DiagMoments`, `RowDirichlet`, and `Poincare/` (7 files: `Rqc.poincareU`) |
| `Spectral/` | 10 / 3.4k | `PowerSums`, `Alternant`, `Labels`, `CharFormula`, `Psi`, `Master`, and `HarishChandra/` (4 files: `Rqc.HC.harishChandra`) |
| `Circuit/` | 1 / 0.6k | `Chain`: Markov chains driven by i.i.d. gates (Markov operator powers, tower, Doob variance telescope) |
| `Channel/` | 2 / 0.4k | `Kraus` (`krausMap`, `krausAdj`, Choi purity), `EffectChain` (restart, almost-sure invariance) |
| `Audit.lean` | 307 lines | 290 `#print axioms` lines for the core headline results |

### `ExactEntropy/` (144 files, 38.6k lines; `ExactEntropy/README.md` has the section-by-section map)

Entropy of the walk `W_t = U_t B ⋯ U_1 B`. Spine: `theorem1Lim → theoremConc3 → {theoremMeanAllTau, theoremVar3_final}`.

| directory / files | files / lines | content |
|---|---|---|
| top level (32 files) | 32 / 3.0k | the ten Statement files; `Proof.lean`, `Bridge.lean` (Statement-to-library lemmas), `Main.lean` (Theorems 1 and 2 on the process), `Setting`, `HaarStep` (walk step and trace moments), `CleanFromExplicit`, `EulerMaclaurin`, `EulerMaclaurinJ`, `EntropyIdentity`, `MeanChannel`, `FluctSimple`, `VarZBound`, the `*Proof*` files of the variance, concentration and mean theorems, `Theorem1Lim`, `PoincareBridge` |
| `Walk/`, `OneStep/`, `Brownian/`, `MeanVsD/`, `Fluct/`, `Analysis/` | 4+1+1+1+3+2 / 2.5k | the walk as an `Rqc.Chain`, exact moments, one-step relation, Brownian comparison, mean and fluctuation channels, `D` in closed form |
| `Tools/` | 5 / 1.3k | analysis moved out of the core in W8-a: `ChebSplit`, `DetFloor` (determinant floor, log-ratio bound), `EulerMaclaurinKernel` (`H`, `g`, `Φ`, `Γ`, `φ`, `\|g⁗\| ≤ τ⁵/5`), `PowerSumBounds` (`κ ≤ 1.004 ε²`), `ConfluentWeights` (`cOne`, `Rfac` near `n = 1`) |
| `CChannel/` | 6 / 2.1k | one-step pivot algebra (`PivotAlgebra`, `PivotRel`, `PivotM1`), Lemma m2 (`Em2SqAlg`), `Zeta4`/`Zeta4Proof` (the degree-four spherical values) |
| `Variance/` | 12 / 3.2k | Tier 1/2 variance bounds, conditional on a Poincaré inequality (`Telescope`, `AffSq`, `Klein2`, `Pointwise`, `OneStep1`, `UpperGrad`, `PropA`, `Tier1`, `Tier2`, `Moments`, `MomentsScalar`, `Spectral`) |
| `Route2/` | 8 / 3.2k | θ-free variance bound (`Gradient`, `IncrTwirl`, `Increment`, `RUpperGrad`, `StepVar`, `Scalar`, `Assembly`, `Final`) |
| `Tools/` | 3 / 1.3k | single-purpose matrix analysis moved out of the core: `PivotPerturbation` (pivot of `1 + C`), `SchurTest` (Schur test for the logarithm term), `SqrtResolvent` (`√y` as a resolvent integral, Lemma R at `α = ½`) |
| `Od/` | 10 / 3.7k | log-free variance bound, mean for all `τ` (`Scalar`, `Renyi`, `Normalised`, `StepM2`, `StepM3`, `StepMh`, `Moments`, `VarOd`, `MeanId`, `MeanAllTau`) |
| `Rate/`, `Rate2/`, `Rate3/`, `Rate4/`, `Final/` | 13+20+15+11+5 / 20.9k | rate notes 1 to 4 and the closed-form profiles: sharper error terms (Theorems 3, 3′, 4); a leaf that only `Proof.lean`, `ConcProof{,2}.lean` and `Variance/Moments.lean` import |

### `Noisy/` (32 files, 12.4k lines)

Kraus-family effect chain `X_s = Φ*(U_s† X_{s−1} U_s)`. It imports the core, the Mathlib-only `ExactEntropy/Statement.lean`
(`U`, `haar`, `pathMeasure`) and `ExactEntropy/HaarStep.lean` (from `ProofP.lean` and `ProofUnit.lean`).

| files | lines | content |
|---|---|---|
| `Statement.lean` | 0.3k | definitions and statements of Theorems P, P′, N(1), N(2), Corollary N, `ChainNonzero` (audit surface; imports only Mathlib and `ExactEntropy/Statement.lean`) |
| `ProofP`, `ProofIneq`, `ProofN`, `ProofN2`, `ProofNunif`, `ProofNcor`, `ProofNzero`, `ProofUnit`, `Proof` | 2.2k | exact second moments, one-sided purity bound, noise-floor bound (start `1`, arbitrary start, uniform in `t` by restart), corollaries, single-Kraus consistency check with the walk |
| `BornTransfer.lean` | 0.4k | Born versus forced measure transfer: its own statements (`BornTransferProb/TV/Explicit/Crude`) and proofs |
| `TheoremA/` (21 files) + `TheoremA/Tools/` (2 files, `PolyMat`, `NoiseBounds`) | 9.6k + 0.6k | Theorem A: `Statement`, `Hierarchy` (Mathlib-only definitions), `HierODE`, `Bridge`, `MuExists` (hierarchy and limiting laws), `Rates`, `Frame`, `Pathwise`, `Step2`, `OneStep`, `Normalise`, `Fluct`, `ChainMarkov`, `Apriori`, `ProdMoments`, `Product`, `Prop11`, `Lemma12`, `ProofA`, `ProofEntropy`, `Proof` |

### `PcgLean/` (28 files, 5.5k lines)

For the ring of `2k` bits with i.i.d. Bernoulli(`x_*`), `x_* = (q−1)/(2q)`, the operator `A = P_M P_{M'}` (conditional
expectation onto the XORs of even pairs, then of odd pairs) satisfies `‖A h‖_{L²} ≤ B ‖h‖_{L^p}` for every ring size and every
`h`. `thm11` assumes the two two-bit inequalities (`J1`, `J2`); `thm11_q2` (`Cert/Final.lean`) is unconditional for `q = 2`:
`J1`/`J2` are proved by a branch-and-bound over exact rationals with a log table, run by `decide +kernel`.
Layers: `Basic` (KL, tilt, parameters) → `LemmaR` (3-variable to 2-variable reduction), `Local` (4-site local lemma, 0.8k lines),
`Duality` (two-function bound ⇒ operator bound), `CondKL`, `Scalar` (shared scalar facts, on top of the core's `Analysis/KL`) →
`Ring*` (the ring) → `TboundAll`/`BT`/`Base2`/`Thm11`/`Top` → `Cert/` (8 files, 1.8k lines, the `q = 2` certificate).
To believe `thm11_q2` a reader needs the trust-base definitions in `Basic.lean` (`klb`, `tilt`, `xs`, `beta`, `rr`, `J1`, `J2`),
`RingDefs.lean` (`Cfg`, `bern`, `piRing`, `rhoW`, `wallW`, `wallW'`, `Lbeta`) and `ThmDefs.lean` (`lpN`, `condE`, `Aop`), which the
refactor left unchanged. `PcgLean` has no Statement file.

## What moved to the core, wave by wave

Every wave ended with a green full build, standard `#print axioms` everywhere, and unchanged headline theorems and Statement files.

**W1 (`eee49b6`): foundations.** New library `RqcLean` with `Analysis/{ExpLog, LogTaylor, Sums, Entropy, Gronwall, Moments,
EulerMaclaurin}`, `Probability/{Integrable, ChebSplit}`, `Matrix/{Basic, SpecSum, Frobenius}` and `Audit.lean`. `ChebSplit` and
`FluctAssembly` (identical for 257 lines, same namespace, 8 theorems declared twice), `DetFloor`, `LogRatioBound`,
`NoisyA/{Gronwall, LogConvex}` and `Spectral/Continuity` moved to the core. Merged duplicates: `exp_neg_le_quad` (three
copies), `trace_pow_mul_comm`, the Hermitian-trace-is-real family, `re_trace_mul_nonneg`, `continuous_hs`, `hs_real_smul`,
`frobSq`/`hs`, `integrable_of_continuous`.

**W2 (`a4f79e4`, `c1e141b`): Haar core and i.i.d. paths.** `Haar/{Basic, Conj, MatrixIntegral, Commutant, Twirl1, Twirl2}` (Haar
measure and all its invariance instances, one conjugation API `cj`, entrywise integrals, special unitaries and commutants,
degree-1 and mixed degree-2 twirls with their trace corollaries) and `Probability/Path` (`integral_pi_cons`, `splitPath`). The
walk-specific part of `HaarTwirl` became `ExactEntropy/HaarStep.lean`; `HaarTwirl`, `NoisyA/Twirl2` and `PoincareProof/TwirlReal`
were deleted. Then `Haar/Twirl2Operator` (the degree-2 twirl of an arbitrary operator on `ℂ^d ⊗ ℂ^d`, with the product and
traceless forms as corollaries) and `Circuit/Chain` (chains driven by i.i.d. gates: Markov operator, `integral_chain`, tower, exact Doob
variance telescope), designed to cover both the walk step and Kraus effect chains.

**W3 (`bab558b`): matrix analysis.** `Matrix/{UnitaryInvariant, Frame, TracePower, Poly, Loewner, AffSq, Log, SqrtResolvent,
Klein, EntropyGrad, SchurTest}` plus entropy lemmas in `Analysis/Entropy`, from the generic parts of `Route2/{MatLog,
LogIntegral, KleinM, Schur, ResolventPath, Gradient}`, `Variance/{Spectral, Klein, Klein2, AffSq, EntropyLoewner, Pointwise,
OneStep1, UpperGrad}`, `Od/ResolventHalf` and `NoisyA/{PolyMat, CoeffBound, Frame, Peierls, PeierlsExt, Rates}`. Twelve old
modules deleted, nine cut down. Short names became descriptive (`Sm` to `vnEntropy`, `Gm` to `vnGradSq`); the layering
inversions `Variance.AffSq → Walk.Process` and `Route2.IncrTwirl → Walk.GramSchmidt` disappeared.

**W4a (`ee3da22`): pivots, spectral functions, Harish-Chandra.** `Spectral/{PowerSums, Alternant, Labels, CharFormula, Psi}`,
`Spectral/HarishChandra/{BoxIntegral, Secular, Peel, Assembly}` (Harish-Chandra's formula for `U(d)`, proved unconditionally),
`Matrix/{Pivot, Cholesky}` (Schur-complement pivots, leading minors, QR) and `Haar/RowDirichlet`. Ten old modules removed
(`Spectral/{Alternant, Psi}`, `HC/*`, `CChannel/{Basic, CharFormula22, PivotFacts}`); `CChannel/{PivotAlgebra, PivotRel,
PivotM1}` and `Walk/GramSchmidt` keep only walk-specific content. The inversions `Spectral/Psi → Walk → CChannel` and
`HaarCubic → CChannel/PivotFacts` were cut, the unused `PivotFacts` hypothesis structure and its dead chain deleted, and the
`pivR_`/`pm1_` scalar duplicates merged into `Rqc.PowerSums`.

**W5 (`b9f083b`): Poincaré inequality.** `Haar/Poincare/{Statement, ShortLog, Path, Mollifier, Coupling, Smooth, Main}` from
`PoincareProof/*` and `Variance/Poincare`: the definition `Rqc.PoincareU` (body unchanged, so the `Iff.rfl` bridge to the
Statement-side `PoincareU'` still holds), its Lipschitz corollary `Rqc.PoincareU_lip`, and `Rqc.poincareU : ∀ d, PoincareU d`
(variance `≤ (2/d) ∫ Γ²` for phase-invariant functions, by geodesic coupling). The Statement bridge `poincareU'` stays in
`ExactEntropy/PoincareBridge.lean` because the core may not import Statement files.

**W4b (`a65964c`): degree-3 and degree-4 Haar moments.** `Haar/Twirl3` (from `HaarCubic`; `Rqc.Cubic`: degree-3 moments of the
entries of `U diag(c) U†` for traceless `c`) and `Haar/DiagMoments` (`Rqc.DiagMoments`: the degree-3 moment tables of
`Rate/HaarMoments` and `Rate2/HaarMoments3`, the fourth-moment bound `diag4` and the sphere moment; closed forms that differ
from their `Rate2` versions are kept as `*_closed`, with the role swap of `E_k3` documented); `Haar/RowDirichlet` gained the
Dirichlet moments of `Rate/Sphere4`. The core `RqcLean/README.md` was written after this wave.

**W6 (`dae7ffc` to `c33eb58`): unification, in three units.**
- *Chains (u1).* `Walk.X` is the `Rqc.Chain` of the step `B` (`ExactEntropy/Walk/Chain.lean`); `HaarTwirl.Ex`, `Variance.Pk`, `P1`,
  `cvar` are `Chain.kernelPow`/`kernel`/`cvar` (W8-c: `markovOpPow`/`markovOp`); the three variance telescopes (`Telescope`, `Tier1.wvar_telescope`,
  `PropA.var_telescope_W`) collapsed to one derived from `Chain.var_telescope_sub`, with the dead `WinCont` layer removed;
  `Variance.walk_setup` replaced duplicated eigenvalue glue. Core additions to `Chain`: `kernel_smul`, `kernelPow_smul`,
  `kernel_sq_le` (W8-c: `markovOp_smul`, `markovOpPow_smul`, `markovOp_sq_le`), `eq_chain_comp_rev`, `integral_eq_chain`,
  `ChainIntegrable.of_continuous_process` (W8-c: these three moved to `ExactEntropy/Walk/Chain.lean`).
- *Haar corollaries, tails (u2).* `Haar/Twirl2Real` (the real/Hermitian forms of the twirls that `Od`, `Route2`, `Rate` and the
  Poincaré proof had re-derived), `Probability/Tail` (shifted Chebyshev, used by all three concentration proofs),
  `Probability/{CauchySchwarz, Minkowski}`, a general `integrable_of_continuous`; project copies replaced, duplicated pivot
  facts of the rate notes collected in `Rate/PivotBasic.lean` (net 966 lines removed).
- *Kraus maps, KL (u3).* `Channel/Kraus` (`krausMap`, `krausAdj`, trace duality, Hermitian/PSD preservation, continuity, Choi
  purity), `Channel/EffectChain` (restart `chain_split`, almost-sure invariance `ae_chain_mem`) and `Analysis/KL` (Gibbs,
  Bernoulli KL, `x log(x/y)` identities). `Noisy`'s `effStep`, `Lst`, `Lfw`, `purity`, `chain`, `Ek` are bridged to
  `Rqc.krausAdj` and `Rqc.Chain` (`effStep K u X = krausAdj K (uᴴ X u)` is `rfl`), so its integral, Markov, peel, split and
  invariance lemmas come from the core. The orphan `NoisyA/ExactPurity.lean` (never imported, never built, its content is Theorem
  P at `t = 1`) was deleted. `PcgLean` imports `Analysis/KL` and dropped its three or four copies of each Gibbs/`klb` fact; new
  `PcgLean/Scalar.lean` merges its internal duplicates (parameter ranges, `push_push`, `condKL_inj`, `tilt` casts and monotonicity).
- *Remaining duplicates and spine decoupling (W6b, `614a5b5`).* `Rate.X_cons`, `Rate.integral_cons`, the `WinCont` shims and three
  copies of the walk eigenvalue setup were replaced by `Walk.X_cons`, `Rqc.integral_pi_cons`, `Variance.WinReg` and
  `Variance.walk_setup`; generic matrix lemmas moved to `Matrix/{Loewner, UnitaryInvariant, SpecSum, Frobenius, EntropyGrad}`;
  `ExactEntropy/Bridge.lean` holds the Statement-to-library lemmas the spine uses; `Rate2.intZsq_le` went to `Fluct/VarZ`,
  `Rate4/EulerMaclaurinJ` to `ExactEntropy/EulerMaclaurinJ`, and `Route2/Assembly` was split (the rate-dependent part is
  `Route2/Final`).

**W7a (`d6cb07e`): `Noisy` becomes its own library.** `ExactEntropy/Noisy` moved to `Noisy/` (Theorems P, P′, N, Born
transfer) and `ExactEntropy/NoisyA` to `Noisy/TheoremA/` (Theorem A), as a separate `lean_lib` `Noisy` with root `Noisy.lean`;
nothing else in `ExactEntropy` imported them. **W7b:** the four READMEs, this inventory, `CLAUDE.md` and the stale docstrings
(`Spectral/Psi` still said Harish-Chandra was not formalised; several `Noisy/TheoremA` headers named `NoisyA/…` paths).

**W8-c: Haar, circuit and channel modules.** One conjugation API: `cj U X = U X U†` is the only spelling in the core; `cp`
and its lemmas are gone (`isHermitian_cj`, `cj_posSemidef`, `cj_add/sub/smul/one`, `continuous_cj`; `continuous_conj` was removed
as a deprecated alias for the two other units' modules), `twirl`, `twirl_conj_invariant` and `eq_smul_one_of_comm_unitary`
are stated with `cj`, and the master trace formulas have `cj` forms (`integral_trace_mul_cj`, `integral_trace_cj_XPYQ`,
`integral_trace_cj_mul_trace`, from the V-form by `integral_cj_comp₂`). The degree-2 twirl has one proof: `Twirl2Operator`
now comes first and `twirl2g_eq` is its case `X = A ⊗ B`. `DiagMoments` states each moment once with the named constants
(`E_uw`, `E_g3`, `E_k3`, `E_l3`, plus `E_g3_swap`, the general-`j` `E_diag_colAbove` and `abs_deg3_le`, moved up from
`Rate2`); `cb` is `fourthMomentConst`; the closed forms used by `Rate/OneStep2` are in `ExactEntropy/Tools/DiagMomentClosedForms.lean`.
`Twirl2Real` lost the entropy-increment traces (`reTrCp`, `reTrCpCp`, `reTrCpSq` and their means: `ExactEntropy/Tools/IncrementTraces.lean`).
`Chain.kernel`/`kernelPow` are `markovOp`/`markovOpPow`; the newest-first recognition lemmas moved to `ExactEntropy/Walk/Chain.lean`;
`Poincare/Statement` is `Poincare/Defs` and `Poincare.phi` is `mollifierBase`. Project copies removed: `NoisyA.{integral_re_complex,
abs_integral_le_of_abs_le, trace_sq_nonneg, herm_conjV}`, `Fluct.integral_xi_sq_gen` (now from `integral_re_trace_conj_sq`),
`Rate2.{bulk_E_diag_colAbove, d3_Eg3', d3_norm_symm}`.

## Remaining duplication and follow-up work

Mathematics
1. **Pieri unification.** `Rate/Master1` (base label `δ + e₁`), `Rate2/Master2` (base `p₁²`) and `Walk.E_trace_rpow` (base `δ`,
   the core's `Rqc.Spectral.master`) are one Pieri/node-shift argument at three base cases; a single `master` for an arbitrary
   base label in the core would replace them (`Master1` and `Master2` are 0.7k and 0.6k lines).
2. **Generalise the Haar core from `Fin d` to any `Fintype` index type** (`UG`, `haarU`, `cj`, `mint`, the twirls), so that tensor
   factors and registers need no reindexing; operators on `ℂ^d ⊗ ℂ^d` are currently `Matrix (Fin d × Fin d) …`.
3. **Operator-form degree-3 Weingarten twirl.** Degree 2 has `Rqc.twirl2_operator`; degree 3 and 4 exist only as the diagonal-entry
   tables `Rqc.Cubic`, `Rqc.DiagMoments` (proved by symmetry, without Weingarten calculus).
4. **Classical–quantum bridge.** No file relates the Haar twirls of the core (degree 2, `Haar/Twirl2Operator`) to `PCG.piRing` and
   the perfect-matching ensemble of `PcgLean`; this is the route to the arbitrary-architecture bounds, which are not in the repo.
5. **Dead code.** The pre-refactor survey flagged about 32 unreferenced declarations (about 850 lines) in the rate family and
   some scalar lemmas in `Route2`/`Od`; it was not repeated after the refactor, and some lemmas it named are used now. Known
   stand-alone results that no other declaration uses: `main_eps2_envelope`, `fluct_eps2` (`Rate3/Main.lean`),
   `main_eps4_envelope` (`Rate4/Main.lean`).

Duplicates that survived
6. `Fluct.sum_stepC` / `Setting.sum_stepC` and `Fluct.psi_stepMat` / `Setting.psi_stepMat`; `inv_one_sub_le` in `Route2/Scalar` and
   `Od/Scalar`; `kappa_le` in `CChannel/Em2SqAlg` and `Route2/Assembly` (and `Od.kappa0_le`); harmonic-number bounds in
   `Rate/{CovB, CovComp, CovCompT}`, `Rate2/{Brown2, Weights2}`, `Rate3/BoundaryGAux` (Mathlib has `harmonic_le_one_add_log`);
   `CleanFromExplicit.deltaD`/`Kem` equal `EulerMaclaurin.δD`/`K` (a third copy in `Statement.lean`; those copies are deliberate).
7. `EDbound_tilde` (`EulerMaclaurinJ.lean`) redoes `EulerMaclaurin.EDbound` with `K̃`, so the latter is a corollary since `K̃ ≤ K`.
8. Superseded variance generations stay imported (owner decision 1): Tier 1/2 and `theoremVar2_final` (`Variance/`), the θ-free
   bound `theoremVar2'_final` (`Route2/`), the log-free bound `theoremVar3_final` (`Od/`). `Od.var_S_od` is a near copy of
   `Route2.var_S_route2` with different moment inputs; `TheoremVar2'Final` is better for `τ ≲ 20`, `TheoremVar3Final` beyond,
   `TheoremVar1Final` is the only bound valid for `d ≥ 2` without trace normalisation.

Structure and hygiene
9. **`Noisy` still imports `ExactEntropy.HaarStep`** (`ProofP.lean`, `ProofUnit.lean`: the one-Kraus-operator consistency check
   `Ek_unit`, `Ex_trace_sq_of_P`). Moving the step to the core or detaching `ProofUnit` would leave `ExactEntropy/Statement.lean`
   as the only link; a shared Mathlib-only Statement module for `U`, `haar`, `pathMeasure` would remove that too.
10. **Rate notes as a leaf library.** The spine no longer needs them, so `Rate*`, `Final`, `Proof.lean` (and the `Rate2.OneStep3`
    dependency of `Variance/Moments`, which also pulls them into Tier 2 and `Route2/Final`) could become a fifth library.
11. **Linter warnings** (325): deprecated names (`if_pos`, `if_neg`, `if_true`, `push_neg`, `integral_finset_sum`), unused
    simp arguments, unused section variables (for example `[CompleteSpace E]` in `Rqc.integral_pi_cons`).
12. **`#print axioms` lines in sources:** 391 outside `RqcLean/Audit.lean` (215 in `ExactEntropy/`, 176 in `Noisy/`, none in
    `PcgLean/`). Collect them in one audit file per project and record the 42-line headline audit in the repo.
13. **`maxHeartbeats` overrides:** 13 files in `ExactEntropy/`, three in `PcgLean/Cert/` (seven uses of `maxHeartbeats 0`), one in
    the core (`Haar/DiagMoments`, two overrides of `1000000`).
14. **Stale text outside the files edited in W7b.** Audit files (changing them needs an explicit decision):
    `ExactEntropy/VarianceStatementFinal.lean` says the Poincaré inequality is proved in `ExactEntropy/PoincareProof/Main.lean`
    (now `RqcLean/Haar/Poincare/Main.lean`); `Noisy/TheoremA/Statement.lean` names `NoisyA/Hierarchy.lean` and the header of
    `Noisy/TheoremA/Hierarchy.lean` is titled `NoisyA/Hierarchy` (the namespace is still `NoisyA`). Other files: `ExactEntropy/CChannel/Zeta4.lean` (mentions `SchurFacts`, `Em2Sq.lean`, `FluctGlue.lean`),
    `ExactEntropy/Rate2/Cubic.lean` (`Rate/Fluct.lean`), `ExactEntropy/Rate2/O3.lean` (says `ExpPoly.check_spec` and
    `abs_eval_le` are open inputs; both are proved), the `lakefile.toml` comment ("unvalidated"), and three empty untracked
    directories `ExactEntropy/{HC, PoincareProof, Spectral}`.
15. **Naming.** `Route2`, `Od`, `Final`, `Rate*`, `VarianceFinal2/3` and `ConcStatement2/3` describe history, not content; the
    namespaces `Core`, `FluctGlue` (`Fluct/Scalar.lean`) and `HFDischarge` (`Analysis/DiffUnderIntegral.lean`) do not match their
    paths; `PcgLean/Top.lean` shares its name with the operator `PCG.Top`, `Base2` holds `condE` facts and `BT` is an operator
    bound. Renaming a Statement file or a headline theorem is an audit-surface change.
16. **Provenance.** Locate PcgLean's origin project ("Perfect Matching 2-designs") and check whether it has moved on since the import.

## Owner decisions still open

1. **Which results stay as stated theorems?** Candidates for removal are the conditional `theoremVar1`/`theoremVar2`,
   `theoremVar2_final`, `theoremConc`, `theoremConc2`, and the stand-alone rate-note statements (`main_eps2_envelope`,
   `fluct_eps2`, `main_eps4`, `main_eps4_envelope`). Keep Theorems 3, 3′ and 4 (the rate notes) in `ExactEntropy`, move them to a
   leaf library (follow-up 10), or drop them? Dropping a stated theorem changes the Statement files.
2. **Statement-file edits.** May the stale docstring paths in the audit files (follow-up 14) be fixed, and may the history-named
   Statement files (`VarianceStatementFinal2`, `ConcStatement3`, …) be renamed?
3. **Unit of reuse** (settled by the refactor as one core plus three project libraries; it was an open question before). Confirm,
   or say whether `Noisy` and `PcgLean` should be folded into one project library, or the rate notes split off.
4. **Remote and publication.** `origin` is `https://github.com/ClarkResearchGroup/rqc-lean`; pushing from the cloud session is
   blocked and `CLAUDE.md` says not to push until the owner decides. The refactor lives on the local branch
   `claude/busy-hopper-dk61jb`.

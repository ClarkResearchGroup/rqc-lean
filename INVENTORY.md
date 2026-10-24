# rqc-lean inventory

State after the refactor of 2026-10-20 to 2026-10-22: commits `eee49b6` to `f37bec1` (waves W1 to W8) on top of the import
commit `bfe52a0`, and the work that followed on 2026-10-22 up to `0c07e7a` (merge of the derivative inductions, linter clean-up,
the general Weingarten calculus and their follow-up rounds; see "After W8" below). Counts come from the working tree and the last full
build (at `0c07e7a`); per-directory descriptions come from module docstrings. See `README.md` for the overview and `CLAUDE.md` for
working notes.

## Summary

- **Starting point (`bfe52a0`).** Two libraries that shared no code: `ExactEntropy` (213 files, 71.4k lines, built as stacked
  generations of results: a core theorem, four rate notes, three variance bounds, three concentration theorems, then the
  noisy-channel theorems) and `PcgLean` (27 files, 5.7k lines). Both built on Mathlib `403547f` (287 warnings, 598
  `#print axioms` outputs, all standard).
- **Now: four libraries.** The core `RqcLean` (74 files including `Audit.lean`, 21.3k lines, namespace `Rqc`: moments of Haar-random
  unitary circuits) and three project libraries: `ExactEntropy` (153 files, 40.3k lines, of which `Tools/` is 10 files and 2.8k
  lines), `Noisy` (34 files, 12.7k lines, of which `TheoremA/Tools/` is 2 files and 0.6k lines), `PcgLean` (28 files, 5.5k lines).
  Together 283 files and 78.2k lines (baseline: 240 files, 77.1k lines). Projects import the core; the core imports only Mathlib.
  W8 trimmed the core by 3.6k lines to generic content: single-paper machinery went back to the projects' `Tools/` directories.
  After W8 the core grew by 2.3k lines and 9 files (the 7 modules of `Haar/Weingarten/`, 1.8k lines, plus `Analysis/MellinDeriv` and
  `Matrix/SpecSumDeriv`); `ExactEntropy` lost one file (`Analysis/DiffUnderIntegral`).
- **Verification (at `0c07e7a`).** `lake build` of all four libraries: 3673 jobs, 0 errors, 1 warning (the unused hypothesis `hv`
  of `statSup_super` in the protected `Noisy/TheoremA/Hierarchy.lean`; it was 276 warnings at `f37bec1`, mostly deprecated Mathlib names and
  unused simp arguments), with 346 `#print axioms` outputs from `RqcLean/Audit.lean`; `lake build Audit` (3662 jobs) adds the 419 of the root
  `Audit.lean`. All 765 are `[propext, Classical.choice, Quot.sound]` except `Rqc.Chain.chain_split`, which prints the subset
  `[propext, Quot.sound]`, and `Rqc.Weingarten.canonIdx_injective`, which prints no axioms. No `sorry`, `axiom`, `native_decide` or `opaque`
  in code. The 42 headline theorems (listed in `README.md`) are unchanged in name, statement and axioms; this was checked against
  the pre-refactor baseline after every wave and again at `0c07e7a` with a scratch Lean file of `#print axioms` and `#check` lines (not in
  the repo), whose output is identical to the baseline.
- **Audit surface.** The 12 `*Statement*.lean` files (ten in `ExactEntropy/`, `Noisy/Statement.lean`,
  `Noisy/TheoremA/Statement.lean`) and `Noisy/TheoremA/Hierarchy.lean` are byte-identical to the baseline except the two Noisy
  Statement files, which changed only in module paths after the move to `Noisy/` (two import lines and three docstring path
  mentions), and `Hierarchy.lean`, which lost its three `#print axioms` lines in the Audit move; neither W8 nor the later commits
  touched any of them or the `PcgLean` trust base (`Basic`, `RingDefs`, `ThmDefs`). The core definitions that
  the Statement files bridge to by `rfl` (`haarU`, `frobSq`, `hs`, `PoincareU`) keep their bodies (the docstrings of the four declarations no longer mention the Statement layer; the headers of
  `Matrix/Frobenius` and `Haar/Poincare/Defs` say only that downstream statement files compare the bodies and that they must not change).
- **Spine decoupled.** `ExactEntropyStatement.theorem1Lim` and `theoremConc3` do not import the rate notes: the import closure of
  `ExactEntropy.Theorem1Lim` fell from 191 to 117 modules in W6b, was 128 at `f37bec1` and is 129 now (73 here, including 9 of the 10
  `Tools/` files, and 56 in the core); it contains no `Rate*` or `Final` module. The merge of the derivative inductions removed
  `ExactEntropy/Analysis/DiffUnderIntegral` from it and added `Analysis/MellinDeriv` and `Matrix/SpecSumDeriv`; the Weingarten modules are not in it.

## Layout

### `RqcLean/` (core; 74 files, 21.3k lines; `RqcLean/README.md` has the module map and main results)

| directory | files / lines | content |
|---|---|---|
| `Analysis/` | 11 / 1.7k | `ExpLog`, `LogTaylor` (log-Taylor bounds), `Sums`, `Entropy`, `KL`, `Gronwall`, `Moments` (log-convexity), `Monotone` (derivative-sign lemmas), `MellinDeriv` (differentiation of `n ↦ ∫ F gⁿ`, Mathlib only), `EulerMaclaurin` (generic formula), `Harmonic` |
| `Probability/` | 5 / 0.3k | `Integrable`, `Path` (i.i.d. path measures), `Tail` (shifted Chebyshev), `CauchySchwarz`, `Minkowski` |
| `Matrix/` | 15 / 5.1k | `Basic`, `Frobenius`, `SpecSum`, `SpecSumDeriv` (differentiation of `n ↦ E[F tr Mⁿ]`), `UnitaryInvariant`, `Frame`, `Loewner`, `TracePower`, `AffSq`, `Log`, `Klein`, `EntropyGrad`, `Pivot`, `Cholesky`, `Bicommutant` (finite-dimensional bicommutant theorem) |
| `Haar/` | 29 / 9.3k | `Basic` (`UG`, `haarU`), `Conj`, `MatrixIntegral`, `Commutant`, `Twirl1`, `Twirl2`, `Twirl2Operator`, `Twirl2Real`, `Twirl3`, `DiagMoments`, `RowDirichlet`, `Poincare/` (7 files: `Rqc.poincareU`) and `Weingarten/` (11 files, 2.9k lines: `Basic`, `Gram`, `Torus`, `Lie`, `FirstFundamental`, `Formula`, `Degree2`, `Degree3`, `Polarization`, `Newton`, `AllDegrees`; namespace `Rqc.Weingarten`, the degree-`k` calculus: first fundamental theorem and Gram-system formulas for all `k`, `d`, the `Wg` forms for `k ≤ d`) |
| `Spectral/` | 10 / 3.5k | `PowerSums`, `Alternant`, `Labels`, `CharFormula`, `Psi`, `Master`, and `HarishChandra/` (4 files: `Rqc.HC.harishChandra`) |
| `Circuit/` | 1 / 0.5k | `Chain`: Markov chains driven by i.i.d. gates (Markov operator powers, tower, Doob variance telescope) |
| `Channel/` | 2 / 0.4k | `Kraus` (`krausMap`, `krausAdj`, Choi purity), `EffectChain` (restart, almost-sure invariance) |
| `Audit.lean` | 468 lines | 422 `#print axioms` lines for the core headline results |

### `ExactEntropy/` (153 files, 40.3k lines; `ExactEntropy/README.md` has the section-by-section map)

Entropy of the walk `W_t = U_t B ⋯ U_1 B`. Spine: `theorem1Lim → theoremConc3 → {theoremMeanAllTau, theoremVar3_final}`.

| directory / files | files / lines | content |
|---|---|---|
| top level (32 files) | 32 / 2.9k | the ten Statement files; `Proof.lean`, `Bridge.lean` (Statement-to-library lemmas), `Main.lean` (Theorems 1 and 2 on the process), `Setting`, `HaarStep` (walk step and trace moments), `CleanFromExplicit`, `EulerMaclaurin`, `EulerMaclaurinJ`, `EntropyIdentity`, `MeanChannel`, `FluctSimple`, `VarZBound`, the `*Proof*` files of the variance, concentration and mean theorems, `Theorem1Lim`, `PoincareBridge` |
| `Walk/`, `OneStep/`, `Brownian/`, `MeanVsD/`, `Fluct/`, `Analysis/` | 4+1+1+1+3+1 / 2.4k | the walk as an `Rqc.Chain`, exact moments, one-step relation, Brownian comparison, mean and fluctuation channels, `D` in closed form |
| `CChannel/` | 6 / 2.0k | one-step pivot algebra (`PivotAlgebra`, `PivotRel`, `PivotM1`), Lemma m2 (`Em2SqAlg`), `Zeta4`/`Zeta4Proof` (the degree-four spherical values) |
| `Variance/` | 12 / 3.2k | Tier 1/2 variance bounds, conditional on a Poincaré inequality (`Telescope`, `AffSq`, `Klein2`, `Pointwise`, `OneStep1`, `UpperGrad`, `PropA`, `Tier1`, `Tier2`, `Moments`, `MomentsScalar`, `Spectral`) |
| `Route2/` | 8 / 3.1k | θ-free variance bound (`Gradient`, `IncrTwirl`, `Increment`, `RUpperGrad`, `StepVar`, `Scalar`, `Assembly`, `Final`) |
| `Tools/` | 10 / 2.8k | single-paper analysis moved out of the core in W8 (imports only Mathlib and the core): `EulerMaclaurinKernel` (`H`, `g`, `Φ`, `Γ`, `φ`, `\|g⁗\| ≤ τ⁵/5`), `PowerSumBounds` (`κ ≤ 1.004 ε²`), `ConfluentWeights` (`cOne`, `Rfac` near `n = 1`), `DetFloor` (determinant floor, log-ratio bound), `ChebSplit`, `IncrementTraces` (`reTrCp`, `reTrCpCp`, `reTrCpSq`), `DiagMomentClosedForms`, `PivotPerturbation` (pivot of `1 + C`), `SchurTest` (Schur test for the logarithm term), `SqrtResolvent` (`√y` as a resolvent integral, Lemma R at `α = ½`) |
| `Od/` | 10 / 3.6k | log-free variance bound, mean for all `τ` (`Scalar`, `Renyi`, `Normalised`, `StepM2`, `StepM3`, `StepMh`, `Moments`, `VarOd`, `MeanId`, `MeanAllTau`) |
| `Rate/`, `Rate2/`, `Rate3/`, `Rate4/`, `Final/` | 13+20+15+11+5 / 20.3k | rate notes 1 to 4 and the closed-form profiles: sharper error terms (Theorems 3, 3′, 4); a leaf that only `Proof.lean`, `ConcProof{,2}.lean` and `Variance/Moments.lean` import |

### `Noisy/` (34 files, 12.7k lines)

Kraus-family effect chain `X_s = Φ*(U_s† X_{s−1} U_s)`. It imports the core, the Mathlib-only `ExactEntropy/Statement.lean`
(`U`, `haar`, `pathMeasure`) and `ExactEntropy/HaarStep.lean` (from `ProofP.lean` and `ProofUnit.lean`).

| files | lines | content |
|---|---|---|
| `Statement.lean` | 0.3k | definitions and statements of Theorems P, P′, N(1), N(2), Corollary N, `ChainNonzero` (audit surface; imports only Mathlib and `ExactEntropy/Statement.lean`) |
| `ProofP`, `ProofIneq`, `ProofN`, `ProofN2`, `ProofNunif`, `ProofNcor`, `ProofNzero`, `ProofUnit`, `Proof` | 2.2k | exact second moments, one-sided purity bound, noise-floor bound (start `1`, arbitrary start, uniform in `t` by restart), corollaries, single-Kraus consistency check with the walk |
| `BornTransfer.lean` | 0.4k | Born versus forced measure transfer: its own statements (`BornTransferProb/TV/Explicit/Crude`) and proofs |
| `TheoremA/` (21 files) + `TheoremA/Tools/` (2 files, `PolyMat`, `NoiseBounds`) | 9.3k + 0.6k | Theorem A: `Statement`, `Hierarchy` (Mathlib-only definitions), `HierODE`, `Bridge`, `MuExists` (hierarchy and limiting laws), `Rates`, `Frame`, `Pathwise`, `Step2`, `OneStep`, `Normalise`, `Fluct`, `ChainMarkov`, `Apriori`, `ProdMoments`, `Product`, `Prop11`, `Lemma12`, `ProofA`, `ProofEntropy`, `Proof` |

### `PcgLean/` (28 files, 5.5k lines)

For the ring of `2k` bits with i.i.d. Bernoulli(`x_*`), `x_* = (q−1)/(2q)`, the operator `A = P_M P_{M'}` (conditional
expectation onto the XORs of even pairs, then of odd pairs) satisfies `‖A h‖_{L²} ≤ B ‖h‖_{L^p}` for every ring size and every
`h`. `thm11` assumes the two two-bit inequalities (`J1`, `J2`); `thm11_q2` (`Cert/Final.lean`) is unconditional for `q = 2`:
`J1`/`J2` are proved by a branch-and-bound over exact rationals with a log table, run by `decide +kernel`.
Layers: `Basic` (KL, tilt, parameters) → `LemmaR` (3-variable to 2-variable reduction), `Local` (4-site local lemma, 0.8k lines),
`Duality` (two-function bound ⇒ operator bound), `CondKL`, `Scalar` (shared scalar facts, on top of the core's `Analysis/KL`; `Cert/QSound` also uses `Analysis/Monotone`) →
`Ring*` (the ring) → `TboundAll`/`BT`/`Base2`/`Thm11`/`Top` → `Cert/` (8 files, 1.8k lines, the `q = 2` certificate).
To believe `thm11_q2` a reader needs the trust-base definitions in `Basic.lean` (`klb`, `tilt`, `xs`, `beta`, `rr`, `J1`, `J2`),
`RingDefs.lean` (`Cfg`, `bern`, `piRing`, `rhoW`, `wallW`, `wallW'`, `Lbeta`) and `ThmDefs.lean` (`lpN`, `condE`, `Aop`), which the
refactor left unchanged. `PcgLean` has no Statement file.

## What moved to the core, wave by wave

Every wave ended with a green full build, standard `#print axioms` everywhere (or a subset of the standard axioms), and unchanged headline theorems and Statement files.

**W1 (`eee49b6`): foundations.** New library `RqcLean` with `Analysis/{ExpLog, LogTaylor, Sums, Entropy, Gronwall, Moments,
EulerMaclaurin}`, `Probability/{Integrable, ChebSplit}`, `Matrix/{Basic, SpecSum, Frobenius}` and `Audit.lean`. `ChebSplit` and
`FluctAssembly` (identical for 257 lines, same namespace, 8 theorems declared twice), `DetFloor`, `LogRatioBound`,
`NoisyA/{Gronwall, LogConvex}` and `Spectral/Continuity` moved to the core (W8-a: `ChebSplit`, `DetFloor` and `LogRatioBound` went
back to `ExactEntropy/Tools/`). Merged duplicates: `exp_neg_le_quad` (three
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
modules deleted, nine cut down (W8-b: `Matrix/{Poly, SchurTest, SqrtResolvent}` went back to the projects' `Tools/`). Short names became descriptive (`Sm` to `vnEntropy`, `Gm` to `vnGradSq`; W8-b finished this for the lemma names); the layering
inversions `Variance.AffSq → Walk.Process` and `Route2.IncrTwirl → Walk.GramSchmidt` disappeared.

**W4a (`ee3da22`): pivots, spectral functions, Harish-Chandra.** `Spectral/{PowerSums, Alternant, Labels, CharFormula, Psi}`,
`Spectral/HarishChandra/{BoxIntegral, Secular, Peel, Assembly}` (Harish-Chandra's formula for `U(d)`, proved unconditionally),
`Matrix/{Pivot, Cholesky}` (Schur-complement pivots, leading minors, QR) and `Haar/RowDirichlet`. Ten old modules removed
(`Spectral/{Alternant, Psi}`, `HC/*`, `CChannel/{Basic, CharFormula22, PivotFacts}`); `CChannel/{PivotAlgebra, PivotRel,
PivotM1}` and `Walk/GramSchmidt` keep only walk-specific content. The inversions `Spectral/Psi → Walk → CChannel` and
`HaarCubic → CChannel/PivotFacts` were cut, the unused `PivotFacts` hypothesis structure and its dead chain deleted, and the
`pivR_`/`pm1_` scalar duplicates merged into `Rqc.PowerSums`.

**W5 (`b9f083b`): Poincaré inequality.** `Haar/Poincare/{Statement, ShortLog, Path, Mollifier, Coupling, Smooth, Main}` (W8-c: `Statement` is now `Defs`) from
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
  P at `t = 1`) was deleted. `PcgLean` imports `Analysis/KL` (and, since the derivative-sign follow-up, `Analysis/Monotone`; both through `PcgLean/Imports.lean`) and dropped its three or four copies of each Gibbs/`klb` fact; new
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

**W8 (merges `681d58c`, `b2b6944`, `4039886`, final commit `f37bec1`): the core becomes a coherent Haar-moments library.** Three
cleanup units on the post-W7 tree (W8-a, W8-b, W8-c; each reviewed), merged into the session branch, plus post-merge fixes. The core
went from 61 files / 21.0k lines to 59 / 17.4k, `ExactEntropy` from 144 / 38.6k to 154 / 41.2k, `Noisy` from 32 / 12.4k to 34 / 13.0k;
the full build has 3665 jobs (3646 before), 0 errors, 276 warnings (278), 679 `#print axioms` outputs (678). The warning counts are `warning:` diagnostics; earlier summaries quoted 324 (325 after W7), the number of log lines containing `warning:`, which includes one `Hint:` line per unused-variable warning. The 287 of the pre-refactor build was not re-derived. In short:
- Single-paper machinery moved from the core back to its project: `ExactEntropy/Tools/{EulerMaclaurinKernel, ChebSplit, DetFloor,
  ConfluentWeights, PowerSumBounds, SchurTest, SqrtResolvent, PivotPerturbation, IncrementTraces, DiagMomentClosedForms}` and
  `Noisy/TheoremA/Tools/{PolyMat, NoiseBounds}`. The core keeps the generic Euler–Maclaurin formula, the log-Taylor bounds, power
  sums, pivots and trace powers.
- One conjugation API: `cp` and its lemmas are gone, `cj U X = U X U†` is the only spelling, with `cj` forms of the master degree-2
  trace formulas; the product-form degree-2 twirl is derived from the operator form; `DiagMoments` states each moment once.
- No `HarishChandra` hypothesis argument any more (51 at W7; only the four induction hypotheses inside
  `Spectral/HarishChandra/Assembly` remain): `Spectral/Master` uses the proved `Rqc.HC.harishChandra`; the Pieri steps were
  extracted and are used by the rate notes.
- Descriptive names for colliding or historic ones (`alternantPsi`, `secularPhi`, `mollifierBase`, `momentMean`, `vnEntropy_*`,
  `vnGradSq_*`, `sandwichNormSq_*`, `leadingMinor`, `markovOp`/`markovOpPow`, `Poincare/Defs`, ...); the deprecated aliases were
  removed after `Spectral/Psi` and `Matrix/Pivot` switched to the new names (the post-merge commit `f37bec1`, which also touched
  `Haar/Conj`, `Matrix/Cholesky` and `Spectral/HarishChandra/Assembly`).
- About 60 duplicates (project against core, and inside the core) removed (review IDs A1–A11, B1–B17, P2–P7, K1–K10 in the commit
  messages).
- Headline theorems, the Statement files and the `PcgLean` trust base are unchanged.

**W8-a (`35b1343`): analysis, probability and spectral modules.** Moved to `ExactEntropy/Tools/`: `ChebSplit` (from `Probability/`),
`DetFloor` with `LogRatioBound` (from `Analysis/LogTaylor`), `EulerMaclaurinKernel` (`H`, `g`, `Φ`, `Γ`, `φ` and the bound
`|g⁗| ≤ τ⁵/5`, from `Analysis/EulerMaclaurin`), `PowerSumBounds` (`PowerSums.κ_le_eps`, from `Spectral/PowerSums`) and
`ConfluentWeights` (`cOne`, `Rfac` near `n = 1`, from `Spectral/Alternant`). The core keeps the generic parts: the log-Taylor bounds
(`abs_log_one_add_sub_le_sq`, `abs_log_one_add_le`, `log_one_add_ge_cubic`), the Euler–Maclaurin formula with the scaled Bernoulli
polynomials, the scalar recursions of `Analysis/Gronwall`, `momentMean` and its log-convexity. New core modules: `Analysis/Monotone`
(`nonneg_of_deriv_nonneg`) and `Spectral/Master` (`alt_ratio_eq_psi`, `master`, the degree-2 and degree-4 spherical expansions,
cut out of `Spectral/Psi` and using the proved `Rqc.HC.harishChandra`, so they take no `HarishChandra d` argument, nor do their
users in `ExactEntropy`). The Pieri steps `sum_mul_alternant_staircase` and `sum_sq_mul_alternant_staircase` live in `Spectral/Alternant`
and are used by `Rate/Master1` and `Rate2/Master2`. `Analysis/KL` gained the bridge to Mathlib's `InformationTheory.klFun`
(`mul_klFun_div`, `klBern_eq_klFun`). Renames: `Spherical.psi` to `alternantPsi`, `powerSum` to `rpowSum`, `HC.phi` to
`secularPhi`, `LogConvex.mt` to `momentMean`. Duplicates removed: B6–B9, B17 (partly), P2, P4–P7, K4, K7.

**W8-b (`b94d143`): matrix scope and names.** `Matrix/SchurTest` and `Matrix/SqrtResolvent` moved to `ExactEntropy/Tools/`, together
with the perturbation estimates for the pivot of `1 + C` (`Tools/PivotPerturbation`, cut from `Matrix/Pivot`); `Matrix/Poly`
became `Noisy/TheoremA/Tools/PolyMat` and the Kraus noise bounds of `Matrix/TracePower` became `Noisy/TheoremA/Tools/NoiseBounds`.
Lemma names of the matrix modules lost their historic prefixes: `Sm_`, `Gm_`, `Nw_` to `vnEntropy_*`, `vnGradSq_*`,
`sandwichNormSq_*`; `fr_` to `conjDiag_*`; `pivA_` to plain names (`topLeft_one_add`, `colAbove_one_add`, `extendByZero`,
`sum_norm_sq_*`); `gs_` to `leadingMinor`, `pivotPowProd`, `pivotTransform_peel`. Duplicates removed: A1–A5, A8, A10, B1, B3–B5,
B11, B14, B15, K2, K9.

**W8-c (`09d259f`): Haar, circuit and channel modules.** One conjugation API: `cj U X = U X U†` is the only spelling in the core; `cp`
and its lemmas are gone (`isHermitian_cj`, `cj_posSemidef`, `cj_add/sub/smul/one`, `continuous_cj`; `continuous_conj` was removed
as a deprecated alias for the two other units' modules), `twirl`, `twirl_conj_invariant` and `eq_smul_one_of_comm_unitary`
are stated with `cj`, and the master trace formulas have `cj` forms (`integral_trace_mul_cj`, `integral_trace_cj_XPYQ`,
`integral_trace_cj_mul_trace`, from the V-form by `integral_cj_comp₂`). The degree-2 twirl has one proof: `Twirl2Operator`
now comes first and `twirl2g_eq` is its case `X = A ⊗ B` (a second, independent proof, from the Weingarten calculus, was added after W8; see "After W8"). `DiagMoments` states each moment once with the named constants
(`E_uw`, `E_g3`, `E_k3`, `E_l3`, plus `E_g3_swap`, the general-`j` `E_diag_colAbove` and `abs_deg3_le`, moved up from
`Rate2`); `cb` is `fourthMomentConst`; the closed forms used by `Rate/OneStep2` are in `ExactEntropy/Tools/DiagMomentClosedForms.lean`.
`Twirl2Real` lost the entropy-increment traces (`reTrCp`, `reTrCpCp`, `reTrCpSq` and their means: `ExactEntropy/Tools/IncrementTraces.lean`).
`Chain.kernel`/`kernelPow` are `markovOp`/`markovOpPow`; the newest-first recognition lemmas moved to `ExactEntropy/Walk/Chain.lean`;
`Poincare/Statement` is `Poincare/Defs` and `Poincare.phi` is `mollifierBase`. Project copies removed: `NoisyA.{integral_re_complex,
abs_integral_le_of_abs_le, trace_sq_nonneg, herm_conjV}`, `NoisyA.Fluct.integral_xi_sq_gen` (`Noisy/TheoremA/Fluct.lean` now uses `NoisyA.integral_xi_sq_gen` of `Normalise.lean`, proved from `integral_re_trace_conj_sq`),
`Rate2.{bulk_E_diag_colAbove, d3_Eg3', d3_norm_symm}`.

**After W8 (2026-10-22, `113d576` to `0c07e7a`): three changes on the W8 tree.** Each ended with the headline theorems, the Statement
files and the `PcgLean` trust base unchanged.
- *Derivative inductions merged into the core (`113d576`; follow-ups `c30d589`, `51e7178`).* The dominated differentiation of
  `n ↦ ∫ F gⁿ` (`Rqc.hasDerivAt_integral_mul_rpow`, `Analysis/MellinDeriv`, Mathlib only), of `n ↦ E[F tr Mⁿ]`
  (`Rqc.hasDerivAt_integral_mul_specSum_rpow`, `Matrix/SpecSumDeriv`, split out of `MellinDeriv` so that the Analysis layer stays scalar)
  and of the label shift `n ↦ ψ_{α+neₘ}(X)` (`Rqc.Spectral.hasDerivAt_psi_shift_gen`, `Spectral/Master`, with the positivity-free
  `prod_rpow_shift_sub_erase`) replace the duplicated inductions of `Walk`, `Rate`, `Rate2`; `ExactEntropy/Analysis/DiffUnderIntegral`
  and the unused `Walk.integrable_specSum_rpow`, `Walk.Moments_cont_rpow`, `Walk.integrable_specSum_X`, `Walk.measurable_m2` are deleted.
  `Analysis/Monotone` gained `monotoneOn_Ioi_of_hasDerivAt_nonneg`, `monotoneOn_Icc_of_continuousOn_hasDerivAt_nonneg`,
  `monotoneOn_Icc_of_hasDerivAt_nonneg` and `nonneg_Icc_of_hasDerivAt_nonneg`, which replace the inline derivative-sign proofs at eight
  sites (review ID P11: `ExpLog`, `LogTaylor` twice, `Rate3/Sums`, `Rate2/BrownExp`, `Final/DBounds`, `PcgLean/Cert/QSound` twice); hence
  `PcgLean` now imports `Analysis/Monotone` besides `Analysis/KL`. The root `Audit.lean` lost 15 repeated `#print axioms` lines
  (434 to 419; none repeats now).
- *Linter warnings cleared (`478a13c`; follow-ups `4edb51f`, `b0986b9`).* 276 to 1: 58 unused hypotheses removed from 49 lemma
  statements, then 13 more, about 75 dead local facts deleted, section-variable omits, deprecated names replaced, and `;` after a
  rewriting tactic replaced by the structured form at 13 sites. No warning pointed at a real bug; no declaration was renamed or
  removed, and no headline theorem or Statement-file declaration changed its statement. The one warning left is in a protected file
  (follow-up 24).
- *General Weingarten calculus (`511196f`, `3ec0a03`; polish `2b8ba18`, `97aa489`, `b1e6d7a`).* New core directory
  `RqcLean/Haar/Weingarten/` (`Basic`, `Gram`, `Torus`, `Lie`, `FirstFundamental`, `Formula`, `Degree2`; namespace `Rqc.Weingarten`, 1.8k
  lines): the first fundamental theorem for `k ≤ d` (the commutant of `{U^{⊗k}}` is spanned by the permutation operators), the Gram
  matrix `d ^ #cycles`, the Weingarten matrix `Wg d k = (gram d k)⁻¹`, the twirl formula `twirlK_eq_sum_Wg` and the moment formula
  `integral_prod_mul_prod_star`, the cases `k = 1, 2`, the symmetry of `Wg`, and a bridge to the `Fin d × Fin d` operator API that gives a
  second proof of `twirl2_operator` (`twirl2_operator_of_weingarten`). Generic lemmas it needed went to their topic modules:
  `trace_integral_entrywise`, `mul_integral_entrywise` (`Haar/MatrixIntegral`; `mint_mul_left` and `trace_mint` are now their `Fin d`
  cases), `reindex_mul_equiv`, `reindex_star_equiv`, `trace_reindex_equiv` (`Matrix/Basic`). The first fundamental theorem and the
  formulas carry `k ≤ d`; nothing in a project uses the calculus yet.
- *Weingarten calculus for all `k` and `d` (branch `t-wgall`).* Four new core modules close follow-up 19: `Matrix/Bicommutant` (bicommutant
  theorem for unital `star`-closed subspaces of `Matrix ι ι ℂ`), `Haar/Weingarten/Polarization` (`tensorProd`, polarization identity, symmetric
  operators are spanned by tensor powers), `Haar/Weingarten/Newton` (slot operators, Newton's identities, `InCommutant.tpow_comm`) and
  `Haar/Weingarten/AllDegrees` (first fundamental theorem for all `k`, `d`; Weingarten and moment formulas in Gram-system form). The two
  `k ≤ d`-free lemmas `trace_star_permOp_mul_single` and `twirlK_single_apply` moved from `Weingarten/Formula` to `Weingarten/Basic`, so that
  `AllDegrees` does not sit above the stable-range development. Core: 74 files, 21.3k lines, 422 `#print axioms` lines in `RqcLean/Audit.lean`.

## Remaining duplication and follow-up work

Mathematics
1. **Pieri unification of the ψ-derivative inductions (done).** The algebraic Pieri steps and the master formula for
   base `δ` (`Rqc.Spectral.master`) are in the core and `Rate/Master1`, `Rate2/Master2` use them. The dominated differentiation
   of `n ↦ ψ_{α+neₘ}(X) = E_V G_α πₘⁿ` and of `n ↦ E[F · tr Xⁿ]` is in the core as well: `Rqc.hasDerivAt_integral_mul_rpow`
   (`Analysis/MellinDeriv`, Mathlib only), `Rqc.hasDerivAt_integral_mul_specSum_rpow` (`Matrix/SpecSumDeriv`) and
   `Rqc.Spectral.hasDerivAt_psi_shift_gen` (any base label, any `n₀`; `Spectral/Master`). `Walk.hasDerivAt_psi_shift`,
   `Walk.hasDerivAt_psi_first`, `Rate.hasDerivAt_psi_labL{,_zero}`, `Walk.hasDerivAt_E_trace_rpow`, `Rate.hasDerivAt_E_master1` and
   `Rate2.hasDerivAt_E_master2` are short corollaries (weights `1`, `tr`, `tr²`); the domination bounds `HFDischarge.*` and
   `Rate.hfd_bound_deriv2` and the file `ExactEntropy/Analysis/DiffUnderIntegral` are gone. The derivative-sign boilerplate (review ID
   P11) is merged too: `Analysis/Monotone` holds the family and its eight inline copies are replaced (section "After W8"). Still open: one
   statement of `E_trace_rpow`, `E_master1`, `E_master2` (the exact `E[F · tr Xⁿ]` formulas on the process) for an arbitrary base label.
2. **Generalise the Haar core from `Fin d` to any `Fintype` index type** (`UG`, `haarU`, `cj`, `mint`, the twirls; the matrix and
   spectral modules are `Fin d`-indexed too), so that tensor factors and registers need no reindexing; operators on `ℂ^d ⊗ ℂ^d`
   are currently `Matrix (Fin d × Fin d) …`. The Weingarten calculus already works with the index set `Idx d k = Fin k → Fin d`, and the
   entrywise-integral lemmas `trace_integral_entrywise`, `mul_integral_entrywise` hold for any finite index type, but `UG`, `haarU`,
   `cj` and `mint` are still `Fin d`-indexed.
3. **General degree-`k` Weingarten calculus (done for all `k`, `d`); operator-form degree-3 twirl.** `Rqc.Weingarten` (`Haar/Weingarten/`)
   has the first fundamental theorem for every `k`, `d`, the twirl `twirlK_eq_sum_Wg` and the moment formula `integral_prod_mul_prod_star` through `Wg` for every `k ≤ d` (Gram-system forms for all `k`, `d`);
   degree 2 is bridged to the operator API (`twirl2_operator_of_weingarten`). Degree 3 and 4 still exist only as the diagonal-entry
   tables `Rqc.Cubic`, `Rqc.DiagMoments` (proved by symmetry, not rederived from the calculus). What is left is item 20.
4. **Local-gate embedding and partial trace.** Nothing in the core embeds a gate acting on a subset of the sites of an `n`-site
   register into the full space, or takes a partial trace; the only embedding is the block-diagonal `embedU` of the
   Harish-Chandra peeling. Circuits with local gates need both (on top of item 2).
5. **Classical–quantum bridge.** No file relates the Haar twirls of the core (degree 2, `Haar/Twirl2Operator`) to `PCG.piRing` and
   the perfect-matching ensemble of `PcgLean` (which imports only `Analysis/KL` and `Analysis/Monotone` from the core); this is the route to the
   arbitrary-architecture bounds, which are not in the repo.
6. **Dead code.** The pre-refactor survey flagged about 32 unreferenced declarations (about 850 lines) in the rate family and
   some scalar lemmas in `Route2`/`Od`; it was not repeated after the refactor (W8 included), and some lemmas it named are used
   now. Known stand-alone results that no other declaration uses: `main_eps2_envelope`, `fluct_eps2` (`Rate3/Main.lean`),
   `main_eps4_envelope` (`Rate4/Main.lean`). The derivative merge deleted four unused `Walk` lemmas (section "After W8"); the lint
   round deleted about 75 dead local facts and flagged about 80 more candidates (item 22).

Duplicates that survived (checked against `f37bec1`)
7. `Fluct.sum_stepC` / `Setting.sum_stepC` and `Fluct.psi_stepMat` / `Setting.psi_stepMat`; `inv_one_sub_le` in `Route2/Scalar` and
   `Od/Scalar`; `kappa_le` in `CChannel/Em2SqAlg`, `kappa_le'` in `Route2/Assembly` and `Od.kappa0_le`; harmonic-number bounds
   scattered over `Rate/{CovB, CovComp, CovCompT, Master1}`, `Rate2/{Brown2, Weights2}`, `Rate3/{Sums, BoundaryGAux, BulkInstScalar}`
   (Mathlib has `harmonic_le_one_add_log`; `Rate3.rate3_H_le` is that bound for `EulerMaclaurin.H`); `CleanFromExplicit.deltaD`/`Kem` equal
   `EulerMaclaurin.δD`/`K` (a third copy in `Statement.lean`; those copies are deliberate).
8. (Resolved.) `EulerMaclaurin.EDbound` and `EDbound_tilde` (`EulerMaclaurinJ.lean`) are corollaries of one proof, `EulerMaclaurin.EDbound_of_integral_bound`, for any bound `M` of `∫₀¹ |g⁗|` (`M = τ⁵/5` and `M = J(τ)`).
9. Superseded variance generations stay imported (owner decision 1): Tier 1/2 and `theoremVar2_final` (`Variance/`), the θ-free
   bound `theoremVar2'_final` (`Route2/`), the log-free bound `theoremVar3_final` (`Od/`). `Od.var_S_od` is a near copy of
   `Route2.var_S_route2` with different moment inputs; `TheoremVar2'Final` is better for `τ ≲ 20`, `TheoremVar3Final` beyond,
   `TheoremVar1Final` is the only bound valid for `d ≥ 2` without trace normalisation.

Structure and hygiene
10. **`Noisy` still imports `ExactEntropy.HaarStep`** (`ProofP.lean`, `ProofUnit.lean`: the one-Kraus-operator consistency check
    `Ek_unit`, `Ex_trace_sq_of_P`). Moving the step to the core or detaching `ProofUnit` would leave `ExactEntropy/Statement.lean`
    as the only link; a shared Mathlib-only Statement module for `U`, `haar`, `pathMeasure` would remove that too.
11. **Rate notes as a leaf library.** The spine no longer needs them, so `Rate*`, `Final`, `Proof.lean` (and the `Rate2.OneStep3`
    dependency of `Variance/Moments`, which also pulls them into Tier 2 and `Route2/Final`) could become a fifth library. Of the ten
    `ExactEntropy/Tools/` files only `DiagMomentClosedForms` is used by the rate notes alone; the other nine are in the spine closure.
12. **Linter warnings** (done: 276 at `f37bec1`, 1 now). Cleared by `478a13c` and two follow-ups (section "After W8"); the remaining
    warning is item 24.
13. **`#print axioms` lines in sources:** done on 2026-10-22 when merging the Phase 2 cleanup from `main` (`5d41f63`): the 427
    project lines, with the three PcgLean headline theorems (430 lines at the merge), are in the root `Audit.lean` (`lake build Audit`,
    non-default); the derivative merge added 4 and `c30d589` removed 15 repeated lines, so it has 419 distinct lines now; the core keeps `RqcLean/Audit.lean` (346 lines now). Still open: record the 42-line headline audit (names, `#check` of three statements) in the repo.
14. **`maxHeartbeats` overrides:** 13 files in `ExactEntropy/`, three in `PcgLean/Cert/` (seven uses of `maxHeartbeats 0`), one in
    the core (`Haar/DiagMoments`, two overrides of `1000000`).
15. **Stale text outside the files edited in W7b and W8.** Audit files (changing them needs an explicit decision):
    `ExactEntropy/VarianceStatementFinal.lean` says the Poincaré inequality is proved in `ExactEntropy/PoincareProof/Main.lean`
    (now `RqcLean/Haar/Poincare/Main.lean`); `Noisy/TheoremA/Statement.lean` names `NoisyA/Hierarchy.lean` and the header of
    `Noisy/TheoremA/Hierarchy.lean` is titled `NoisyA/Hierarchy` (the namespace is still `NoisyA`). Other files: `ExactEntropy/CChannel/Zeta4.lean` (mentions `SchurFacts`, `Em2Sq.lean`, `FluctGlue.lean`),
    `ExactEntropy/Rate2/Cubic.lean` (`Rate/Fluct.lean`), `ExactEntropy/Rate2/O3.lean` (says `ExpPoly.check_spec` and
    `abs_eval_le` are open inputs; both are proved), the `lakefile.toml` comment ("unvalidated"), and three empty directories
    `ExactEntropy/{HC, PoincareProof, Spectral}` that may exist in older working copies (git does not track empty directories; none exists in this checkout).
16. **Naming.** W8 gave the core's colliding or historic identifiers descriptive names, but `Route2`, `Od`, `Final`, `Rate*`,
    `VarianceFinal2/3` and `ConcStatement2/3` still describe history, not content; the namespaces `Core` and `FluctGlue`
    (`Fluct/Scalar.lean`) do not match their paths; `PcgLean/Top.lean` shares
    its name with the operator `PCG.Top`, `Base2` holds `condE` facts and `BT` is an operator bound; `NoisyStatement.Ek_eq_kernelPow` keeps
    the old `kernelPow` spelling. Renaming a Statement file or a headline theorem is an audit-surface change.
17. **`star` against `ᴴ`.** The adjoint of a matrix is spelled both ways: `star M` in `Haar/` (`cj U X = U * X * star U`),
    `Spectral/` and about half of `Matrix/`, `Mᴴ` in `Channel/`, the other half of `Matrix/` and the projects' bridges
    (`effStep K u X = krausAdj K (uᴴ * X * u)`). The two are equal by `Matrix.star_eq_conjTranspose`, which proofs apply on 101 lines
    (65 in the core, 30 in `ExactEntropy`, 6 in `Noisy`). Pick one normal form; the bodies of `haarU`, `frobSq`, `hs` and
    `PoincareU` must stay as they are.
18. **Provenance.** Locate PcgLean's origin project ("Perfect Matching 2-designs") and check whether it has moved on since the import.
19. **Weingarten for `d < k` (done).** The first fundamental theorem holds for every `k` and `d` (`Weingarten/AllDegrees`: `exists_eq_sum_permOp`,
    `mem_span_permOp`, `inCommutant_iff_mem_span`), proved without linear independence: `InCommutant.tpow_comm` (`Weingarten/Newton`, slot
    operators and Newton's identities) and `mem_span_tpow_of_commute_permOp` (`Weingarten/Polarization`, polarization identity) put a commutant
    element in the bicommutant of `span (range permOp)`, and the bicommutant theorem (`Matrix/Bicommutant`) closes the argument. The
    Weingarten and moment formulas hold for all `k`, `d` in Gram-system form (`twirlK_eq_sum_of_gram_mulVec_eq`,
    `integral_prod_mul_prod_star_of_gram_mulVec_eq`, with `exists_gram_mulVec_eq`, `exists_gram_mulVec_eq_indicator`). Not done: `Wg d k` is
    still Mathlib's inverse of `gram d k` (junk value `0` for singular `gram`), a Moore-Penrose `Wg` is not developed and is not needed for the
    formulas; the `_of_le` statements and `twirlK_eq_sum_Wg`, `integral_prod_mul_prod_star` keep `k ≤ d` (the stable-range proof stays as the
    elementary route, and `Wg_mul_gram_of_le` is the only place where `Wg` itself needs the stable range).
20. **Operator-form degree 3 not rederived from the calculus.** `twirlK_eq_sum_Wg` at `k = 3`, `3 ≤ d` (with `Wg d 3` written out) gives the
    degree-3 twirl of an arbitrary operator on `(ℂ^d)^{⊗3}`, the analogue of `Weingarten/Degree2` for `k = 2`; `Haar/Twirl3` and
    `Haar/DiagMoments` stay as they are (proved by symmetry) and could then be cross-checked against it.
21. **`integral_conj_invariant` lives in `Haar/Commutant` although it is generic** (any finite index type, any matrix-valued function with
    `R F(U) R† = F(VU)`). `Weingarten/Basic` imports `Haar/Commutant` only for it; moving it to `Haar/Conj` or `Haar/MatrixIntegral`
    would let `Weingarten/Basic` drop that import.
22. **About 80 dead sign and non-zero local facts remain** in declarations that lost no hypothesis in the lint round (probably old
    `field_simp`/`positivity` leftovers). A reviewer's scan flags them as candidates, none was confirmed by a deletion test; for example the
    `≠ 0` block `hd1'` to `hd21'` in `ExactEntropy/CChannel/Em2SqAlg.lean` (around lines 453 to 463), `h1`, `h1'`, `h2'`, `hsq`, `h0` in
    `ExactEntropy/Rate2/OneStep3.lean` (around line 341) and the repeated `h2 : ((k + 3 : ℕ) : ℝ) ≠ 0` in `ExactEntropy/Rate2/Deriv3b.lean`.
    Method that worked: delete one `have` at a time and recompile the file against the built oleans (about half of the candidates are used
    implicitly by `linarith`/`positivity` and must stay).
23. **Second-order derivative signs.** The concavity proof `concaveOn_logpow4` in `ExactEntropy/Rate4/Renyi.lean` (lines 103 to 155;
    `concaveOn_of_hasDerivWithinAt2_nonpos` at line 111, `interior_Ici` at lines 117, 128 and 142) is a derivative-sign site that `Analysis/Monotone` does not cover; it would need a
    second-order family there (today only `nonneg_of_deriv2_nonneg`).
24. **The one remaining linter warning:** the unused hypothesis `hv` of `NoisyA.statSup_super` in `Noisy/TheoremA/Hierarchy.lean:219`.
    `Hierarchy.lean` is part of the audit surface (Mathlib-only definitions that the Theorem A statement uses), so it was left alone; dropping
    `hv` needs an owner decision (an extension of owner decision 2 to protected non-Statement files) and an edit of the two call sites (`Hierarchy.lean:278`, `HierODE.lean:367`).

## Owner decisions still open

1. **Which results stay as stated theorems?** Candidates for removal are the conditional `theoremVar1`/`theoremVar2`,
   `theoremVar2_final`, `theoremConc`, `theoremConc2`, and the stand-alone rate-note statements (`main_eps2_envelope`,
   `fluct_eps2`, `main_eps4`, `main_eps4_envelope`). Keep Theorems 3, 3′ and 4 (the rate notes) in `ExactEntropy`, move them to a
   leaf library (follow-up 11), or drop them? Dropping a stated theorem changes the Statement files.
2. **Statement-file edits.** May the stale docstring paths in the audit files (follow-up 15) be fixed, and may the history-named
   Statement files (`VarianceStatementFinal2`, `ConcStatement3`, …) be renamed?
3. **Unit of reuse** (settled by the refactor as one core plus three project libraries; it was an open question before). Confirm,
   or say whether `Noisy` and `PcgLean` should be folded into one project library, or the rate notes split off.
4. **Remote and publication.** `origin` is `https://github.com/ClarkResearchGroup/rqc-lean`; the refactor branch
   `claude/busy-hopper-dk61jb` (through W8) is on it. `CLAUDE.md` still says not to push unless the owner says so in the session and
   never to touch `main` without asking. Open: whether `CLAUDE.md` should allow pushing feature branches without asking each time (a
   request by Daniel of 2026-10-21 to that effect was relayed when these documents were updated for W8 but is not recorded in the
   repository, so `CLAUDE.md` stays restrictive until he confirms), and when the branch goes to `main`.

# rqc-lean inventory

> Since 2026-11-07 the project libraries live in group folders (`Monitored/{ExactEntropy,EntropyRates,Noisy}/`, `SecondMoment/{PcgLean,BlockEquilibration}/`, `HigherMoment/{BrickworkGap,BrauerLevels}/`; see `README.md`, "Folder layout"). Paths below predate that move: read `ExactEntropy/X` as `Monitored/ExactEntropy/X`, and so on.

State after the refactor of 2026-10-20 to 2026-10-22: commits `eee49b6` to `f37bec1` (waves W1 to W8) on top of the import
commit `bfe52a0`, the work that followed on 2026-10-22 up to `0c07e7a` (merge of the derivative inductions, linter clean-up,
the general Weingarten calculus and their follow-up rounds; see "After W8" below), and wave A with the owner decisions of
2026-10-24 up to `c71494d` (see "Wave A and the owner decisions" below), the first two units of wave B, `lgate` (`2fb910a`, see "Wave B, unit
`lgate`" below) and `wgall` (merged in `4230a33`, see "Wave B, unit `wgall`" below), and the restructuring of 2026-10-24 (the fifth
library `EntropyRates`, content-based names; `3bd27f5` to `c9841b5`, see "Restructuring of 2026-10-24" below), and wave C (`4c9e275` to `d6861ac`: one spelling `ᴴ` for the
adjoint of a matrix, no `maxHeartbeats` override, `HaarStep` in the core, the Pieri rule for an arbitrary base label; see "Wave C" below), and wave D (`6d9f138` to `6bf6138`: the Haar layer for any finite index type, `master` derived from `pieri`, 842 dead local facts deleted; see "Wave D" below). Counts come from the working tree and the last
full build (at `6bf6138`); per-directory descriptions come from module docstrings. Names in the wave sections below are those of their
time; `docs/RENAMES.md` maps the module paths and namespaces that the restructuring changed, (section 7) the renames of wave C and (section 8) the moves of wave D. See `README.md` for the overview and
`CLAUDE.md` for working notes.

## Summary

- **Starting point (`bfe52a0`).** Two libraries that shared no code: `ExactEntropy` (213 files, 71.4k lines, built as stacked
  generations of results: a core theorem, four rate notes, three variance bounds, three concentration theorems, then the
  noisy-channel theorems) and `PcgLean` (27 files, 5.7k lines). Both built on Mathlib `403547f` (287 warnings, 598
  `#print axioms` outputs, all standard).
- **Now: five libraries.** The core `RqcLean` (81 files including `Audit.lean`, 23.0k lines, namespace `Rqc`: moments of Haar-random
  unitary circuits) and four project libraries: `ExactEntropy` (90 files, 20.0k lines, of which `Tools/` is 9 files and 2.7k
  lines), `EntropyRates` (65 files, 18.9k lines, the leaf library of the second-order results; `Tools/` is 1 file),
  `Noisy` (34 files, 12.5k lines, of which `TheoremA/Tools/` is 2 files and 0.6k lines), `PcgLean` (28 files, 5.4k lines).
  Together 298 files and 79.7k lines (baseline: 240 files, 77.1k lines). Projects import the core; the core imports only Mathlib.
  W8 trimmed the core by 3.6k lines to generic content: single-paper machinery went back to the projects' `Tools/` directories.
  After W8 the core grew by 2.3k lines and 9 files (the 7 modules of `Haar/Weingarten/`, 1.8k lines, plus `Analysis/MellinDeriv` and
  `Matrix/SpecSumDeriv`); `ExactEntropy` lost one file (`Analysis/DiffUnderIntegral`). Wave A (`4c98686` to `c71494d`) added two
  core modules (`Haar/Weingarten/Degree3`, 465 lines, and `Analysis/Harmonic`, 74 lines; the core grew by 0.7k lines in all) and
  deleted or merged code in the projects (`ExactEntropy` 0.3k lines shorter, `Noisy` 73 lines, `PcgLean` 9 lines). Wave B's first unit, `lgate` (`2fb910a`), added three
  core modules and nothing else (`Haar/Index` 253 lines, `Matrix/PartialTrace` 296, `Circuit/Local` 388; 995 new lines with the audit
  lines and the umbrella; no project file changed). Its second unit, `wgall` (`44af094` to `7530c1a`, merged in `4230a33`), added four
  core modules (`Matrix/Bicommutant` 160 lines, `Haar/Weingarten/{Polarization, Newton, AllDegrees}` 255, 203 and 197; 873 net new lines in `RqcLean/` with
  the audit lines and the docstring edits, plus 4 umbrella lines; no project file changed) and proves the first fundamental theorem and the Gram-system forms of the Weingarten and moment formulas for all `k` and `d` (item 19).
  The restructuring of 2026-10-24 (owner decisions 1 to 3; items 11 and 16; section "Restructuring of 2026-10-24") moved 64 rate-note modules from `ExactEntropy` into the new
  library `EntropyRates` (`ExactEntropy` 153 to 91 files, 39.9k to 20.5k lines), cut the three dependencies that tied the rest of `ExactEntropy` to them (one new core module,
  `Spectral/PartitionPivots`, 216 lines; two new `ExactEntropy` modules, `OneStep/Zeta3` and `MainCleanAll`; the new leaf module `EntropyRates/Proof`), and gave
  history-named modules, namespaces and Statement files content-based names.
  Wave C (`4c9e275` to `d6861ac`; section "Wave C") respelled the adjoint of a matrix as `ᴴ` in four of the five libraries (`PcgLean` has no matrix adjoint; item 17; new core module `Matrix/Adjoint`, 63 lines, and 18 lemma
  renames), removed every `maxHeartbeats` override (17 files; item 14), moved `ExactEntropy/HaarStep.lean` to the core as `Channel/HaarStep` (198 lines; `Noisy` now imports only
  `ExactEntropy/Statement.lean`; item 10), derived the master formulas of base δ+e₁ and δ+(2), δ+(1,1) (`master1`, `master2`) and the process-level formula for an arbitrary base label from one statement, the new core module `Spectral/Pieri` (108 lines; item 1; base δ, `Spectral.master`, is its special case and is derived from it since wave D), and merged the κ and
  `δD`/`K` duplicates (item 7). The core grew by three files and 0.4k lines, `ExactEntropy` lost a file and 0.2k lines, and `EntropyRates` is 0.1k lines shorter.
  Wave D (`6d9f138` to `6bf6138`; section "Wave D") stated the Haar layer up to the degree-2 twirl once for any finite index type (item 2; no new module: eight `Haar/` modules rewritten, 11 core files changed in all), derived `master` and `master_simple` from `pieri` (item 1), and deleted
  842 dead local `have` facts in 133 files (997 lines; item 22). The core grew by 0.1k lines (+115 for the generic layer, −31 dead facts), `ExactEntropy` is 0.3k lines shorter, `EntropyRates` 0.4k, `Noisy` 0.2k and `PcgLean` 0.1k.
- **Verification (at `6bf6138`).** `lake build` of all five libraries: 3692 jobs, 0 errors, 0 warnings (the last warning, the unused
  hypothesis `hv` of `statSup_super` in the protected `Noisy/TheoremA/Hierarchy.lean`, was removed on 2026-10-24, see owner decision 2;
  it was 276 warnings at `f37bec1`, mostly deprecated Mathlib names and unused simp arguments; the build at `c71494d` had 3676 jobs and 801 outputs, 382 + 419, the one at `2fb910a` 3679 jobs and 850, 431 + 419, the one at `4230a33` 3684 jobs and 890, 471 + 419, the one at `c9841b5` 3690 jobs and 902, 475 + 427, and the one at `d6861ac` 3692 jobs and 925, 496 + 429), with 512 `#print axioms` outputs from
  `RqcLean/Audit.lean`; `lake build Audit` (3672 jobs) adds the 429 of the root `Audit.lean`. All 941 are
  `[propext, Classical.choice, Quot.sound]` except `Rqc.Chain.chain_split`, which prints the subset `[propext, Quot.sound]`, and
  `Rqc.Weingarten.canonIdx_injective`, which prints no axioms. No `sorry`, `axiom`, `native_decide` or `opaque` in code. The 42 headline
  theorems (the names of `README.md` except `poincareU'`, which the root `Audit.lean` audits) are unchanged in name, statement and axioms: `lake build HeadlineAudit` (3672 jobs, non-default)
  prints their 42 `#print axioms` lines and 3 `#check` lines (`HeadlineAudit.lean`, which imports `EntropyRates`), and at `6bf6138` the output is identical to
  `HeadlineAudit.expected`, which was recorded before the refactor (2026-10-19) and reproduced after every wave, after each of the four commits of the restructuring, after wave C and after wave D.
- **Audit surface.** The 12 `*Statement*.lean` files (ten in `ExactEntropy/`, `Noisy/Statement.lean`,
  `Noisy/TheoremA/Statement.lean`) and `Noisy/TheoremA/Hierarchy.lean` have the same declarations as at the pre-refactor baseline `bfe52a0`
  (checked on 2026-10-24 by comparing the files with comments, docstrings and `import` lines removed; the Noisy files at their old paths
  `ExactEntropy/Noisy/Statement.lean`, `ExactEntropy/NoisyA/{Statement, Hierarchy}.lean`), except `Hierarchy.lean` (below); no definition and no headline statement changed.
  They differ from the baseline in file names, import lines and docstrings only: the two Noisy Statement files changed module paths after the move to
  `Noisy/` (two import lines and three docstring path mentions), `Hierarchy.lean` lost its three `#print axioms` lines in the Audit move.
  With the owner's approval of 2026-10-24 (decision 2) the stale docstring path of `ExactEntropy/VarianceUnconditionalStatement.lean` (one line)
  and one more docstring path of `Noisy/TheoremA/Statement.lean` were corrected, and so was the header of `Hierarchy.lean`; its helper
  lemma `NoisyA.statSup_super` lost the unused hypothesis `hv : 0 ≤ v` (so it is slightly stronger; the two call sites in `Hierarchy.lean`
  and `HierODE.lean` changed). The restructuring of 2026-10-24 (same decision) renamed seven `ExactEntropy` Statement files after the bound they state
  (`MeanStatementAllTau`, `VarianceStatement`, `VarianceStatementFinal{,2,3}`, `ConcStatement{2,3}` became `MeanAllTauStatement`,
  `VarianceConditionalStatement`, `VarianceUnconditionalStatement`, `VarianceThetaFreeStatement`, `VarianceLogFreeStatement`,
  `ConcThetaFreeStatement`, `ConcLogFreeStatement`), repointed their import lines, and changed docstrings: the proof paths in `Statement.lean`, `ConcStatement.lean` and
  `ConcThetaFreeStatement.lean` now name `EntropyRates/...` (and `Statement.lean` says that `#print axioms` of `theorem3`, `theorem3'`, `theorem4` needs `import EntropyRates`),
  the other proof and neighbour file names in the docstrings follow the renames, "Tier 1" and "Tier 2" read "`log²` bound" and "moment bound" in `VarianceConditionalStatement.lean`,
  `VarianceUnconditionalStatement.lean` and `ConcStatement.lean`, and `HaarTwirl` is `HaarStep` in two lines of `Noisy/Statement.lean`. The `Prop` names and the namespaces `ExactEntropyStatement`, `NoisyStatement`, `NoisyA` did not change.
  Nothing else touched these files and not the `PcgLean` trust base (`Basic`,
  `RingDefs`, `ThmDefs`); waves C and D changed none of the 13 audit files (their sha256 sums are unchanged), although the docstring of `Noisy/Statement.lean` (lines 12 and 14) still says `HaarStep.step B` and `HaarStep.Ex`, which are `Rqc.HaarStep.step` and `Rqc.HaarStep.Ex` now (item 10). The core definitions that
  the Statement files bridge to by `rfl` (`haarU`, `frobSq`, `hs`, `PoincareU`) keep their bodies (the docstrings of the four declarations no longer mention the Statement layer; the headers of
  `Matrix/Frobenius` and `Haar/Poincare/Defs` say only that downstream statement files compare the bodies and that they must not change).
- **Spine decoupled.** `ExactEntropyStatement.theorem1Lim` and `theoremConc3` do not import the rate notes: the import closure of
  `ExactEntropy.Theorem1Lim` fell from 191 to 117 modules in W6b, was 128 at `f37bec1`, 129 at `0c07e7a`, 130 before wave C and 133 before wave D, and is 134 now (72 here,
  including all 9 `Tools/` files, and 62 in the core); it contains no module of `EntropyRates` (before the restructuring: no `Rate*` or `Final/` module). The merge of the derivative
  inductions removed `ExactEntropy/Analysis/DiffUnderIntegral` from it and added `Analysis/MellinDeriv` and `Matrix/SpecSumDeriv`; wave A
  added `Analysis/Harmonic` (through `Tools/EulerMaclaurinKernel`); wave C swapped `ExactEntropy/HaarStep` for the core modules `Channel/HaarStep` and `Channel/Kraus` and added `Matrix/Adjoint` and `Spectral/Pieri`; wave D added `Haar/Index` (`Haar/Twirl1` imports it now); the Weingarten modules and the other six new modules of wave B (`lgate`: `Matrix/PartialTrace` and `Circuit/Local`, `wgall`: four) are not in it.
- **Leaf library.** After the split no module of `ExactEntropy` reaches `EntropyRates` (the first used to reach 64 rate-family modules from
  `Proof.lean`, the concentration proofs and, through `Variance/Moments`, three variance proofs). Import closures, before and after: `ExactEntropy.Proof`
  (Theorems 1, 2) 157 (109 + 48 in the core) to 90 (45 + 45); `VarianceConditionalProof` (`theoremVar1`, `theoremVar2`) 109 to 87, `VarianceUnconditionalProof` 119 to 97,
  `VarianceThetaFreeProof` 129 to 107; `ConcProof` 176 and `ConcThetaFreeProof` 192 to 180 and 196, now in `EntropyRates` (the four extra modules are `OneStep/Pivots`, `OneStep/Zeta3`,
  `Spectral/PartitionPivots`, `EntropyRates/Proof`); `ExactEntropy` as a whole 150 modules (91 + 59 in the core), `EntropyRates` 196 (65 + 72 in `ExactEntropy` + 59 in the core).
  Wave C added three modules to each of these closures (`Matrix/Adjoint`, `Spectral/Pieri`, and `Channel/HaarStep` with `Channel/Kraus` in place of `ExactEntropy/HaarStep`) and wave D one more (`Haar/Index`, imported by `Haar/Twirl1` now): now `ExactEntropy.Proof` 94 (44 + 50), `VarianceConditionalProof` 91,
  `VarianceUnconditionalProof` 101, `VarianceThetaFreeProof` 111, `ConcProof` 184, `ConcThetaFreeProof` 200, `ExactEntropy` as a whole 154 modules (90 + 64 in the core), `EntropyRates` 200 (65 + 71 in `ExactEntropy` + 64 in the core), `Noisy` 62
  (34 + 27 in the core + `ExactEntropy.Statement`); the root files are not counted, the start module is.
  `maxHeartbeats` overrides: none (2 files in `ExactEntropy`, 11 in `EntropyRates`, 1 in the core and 3 in `PcgLean` before wave C; 13 in `ExactEntropy` before the split; item 14).

## Layout

### `RqcLean/` (core; 81 files, 23.0k lines; `RqcLean/README.md` has the module map and main results)

| directory | files / lines | content |
|---|---|---|
| `Analysis/` | 11 / 1.7k | `ExpLog`, `LogTaylor` (log-Taylor bounds), `Sums`, `Entropy`, `KL`, `Gronwall`, `Moments` (log-convexity), `Monotone` (derivative-sign lemmas, first and second order), `Harmonic` (harmonic-number bounds, Mathlib only), `MellinDeriv` (differentiation of `n ↦ ∫ F gⁿ`, Mathlib only), `EulerMaclaurin` (generic formula) |
| `Probability/` | 5 / 0.3k | `Integrable`, `Path` (i.i.d. path measures), `Tail` (shifted Chebyshev), `CauchySchwarz`, `Minkowski` |
| `Matrix/` | 17 / 5.5k | `Adjoint` (the Mathlib unitary-group facts in `ᴴ` form, Mathlib only), `Basic`, `Bicommutant` (finite-dimensional bicommutant theorem), `Frobenius`, `SpecSum`, `SpecSumDeriv` (differentiation of `n ↦ E[F tr Mⁿ]`), `PartialTrace` (partial traces on `ι × κ`, Mathlib only), `UnitaryInvariant`, `Frame`, `Loewner`, `TracePower`, `AffSq`, `Log`, `Klein`, `EntropyGrad`, `Pivot`, `Cholesky` |
| `Haar/` | 30 / 9.6k | `Basic` (`UG`, `UGι`, `haarU`, `haarι`), `Conj` (`cj`, `cjι`), `MatrixIntegral`, `Commutant`, `Index` (`reindexUG`, `twirlι_eq`: transfer along an equivalence of index types, the degree-1 twirl), `Twirl1`, `Twirl2Operator`, `Twirl2` (in import order; their commutant, invariance principle and degree-1 and degree-2 twirls are stated for any finite index type, the `Fin d` forms are corollaries), `Twirl2Real`, `Twirl3`, `DiagMoments`, `RowDirichlet`, `Poincare/` (7 files: `Rqc.poincareU`) and `Weingarten/` (11 files, 2.9k lines: `Basic`, `Gram`, `Torus`, `Lie`, `FirstFundamental`, `Formula`, `Degree2`, `Degree3`, `Polarization`, `Newton`, `AllDegrees`; namespace `Rqc.Weingarten`, the degree-`k` calculus: first fundamental theorem and Gram-system formulas for all `k`, `d`, the `Wg` forms for `k ≤ d`, `Wg` written out for `k ≤ 3`) |
| `Spectral/` | 12 / 3.8k | `PowerSums`, `Alternant`, `Labels`, `CharFormula`, `Psi`, `Pieri` (the Pieri rule for power sums with an arbitrary base label), `Master` (its case `α = δ`, derived from it, and the degree-2 and degree-4 expansions), `PartitionPivots` (labels and pivot forms of `ψ` one step above the partitions `(2)`, `(1,1)`; cut out of the rate notes), and `HarishChandra/` (4 files: `Rqc.HC.harishChandra`) |
| `Circuit/` | 2 / 0.9k | `Chain`: Markov chains driven by i.i.d. gates (Markov operator powers, tower, Doob variance telescope); `Local`: gates on a subset of the sites of an `n`-site register, partial traces over sites, the local Haar twirl |
| `Channel/` | 3 / 0.6k | `Kraus` (`krausMap`, `krausAdj`, Choi purity), `EffectChain` (restart, almost-sure invariance), `HaarStep` (the Haar-twirled step of one Kraus operator and its trace moments, namespace `Rqc.HaarStep`; from `ExactEntropy/HaarStep.lean`) |
| `Audit.lean` | 569 lines | 512 `#print axioms` lines for the core headline results |

### `ExactEntropy/` (90 files, 20.0k lines; `ExactEntropy/README.md` has the section-by-section map)

Entropy of the walk `W_t = U_t B ⋯ U_1 B`. Spine: `theorem1Lim → theoremConc3 → {theoremMeanAllTau, theoremVar3_final}`. Proves Theorems 1 and 2,
the three variance bounds, `theoremConc3` and `theorem1Lim`; the Statement files of Theorems 3, 3′, 4, `Conc`, `Conc2` are here, their proofs are in `EntropyRates`.

| directory / files | files / lines | content |
|---|---|---|
| top level (30 files) | 30 / 2.6k | the ten Statement files; `Proof.lean` (Theorems 1 and 2), `Bridge.lean` (Statement-to-library lemmas), `Main.lean` (Theorems 1 and 2 on the process), `MainCleanAll` (Theorem 1 for all `τ`), `Setting`, `CleanFromExplicit`, `EulerMaclaurin`, `EulerMaclaurinJ`, `EntropyIdentity`, `MeanChannel`, `FluctSimple`, `VarZBound`, the `*Proof` files of the variance, concentration (`ConcLogFreeProof`) and mean theorems, `Theorem1Lim`, `PoincareBridge` |
| `Walk/`, `Brownian/`, `MeanChannel/`, `Fluct/`, `Analysis/` | 4+1+1+4+2 / 2.6k | the walk as an `Rqc.Chain`, exact moments, Brownian comparison, mean and fluctuation channels (`Fluct/EntropyBounds`: `0 ≤ S_t ≤ log d`), `D` in closed form and its elementary bounds (`Analysis/{DClosedForm, DBounds}`) |
| `OneStep/` | 9 / 2.5k | one-step pivot algebra (`PivotAlgebra`, `PivotRel`, `PivotM1`, `Rel`, `Pivots`), the degree-three partition values (`Zeta3`), Lemma m2 (`Em2SqAlg`), `Zeta4`/`Zeta4Proof` (the degree-four spherical values) |
| `Variance/` | 12 / 3.1k | the `log²` and moment variance bounds, conditional on a Poincaré inequality (`Telescope`, `AffSq`, `Klein2`, `Pointwise`, `LipschitzStep`, `UpperGrad`, `ExpectedGradient`, `LogSqBound`, `MomentBound`, `Moments`, `MomentsScalar`, `Spectral`) |
| `ThetaFree/` | 8 / 3.0k | θ-free variance bound (`Gradient`, `IncrTwirl`, `Increment`, `RUpperGrad`, `StepVar`, `Scalar`, `Assembly`, `VarianceBound`) |
| `Tools/` | 9 / 2.7k | single-paper analysis moved out of the core in W8 (imports only Mathlib and the core): `EulerMaclaurinKernel` (`H` with its harmonic-number bounds, `g`, `Φ`, `Γ`, `φ`, `\|g⁗\| ≤ τ⁵/5`), `PowerSumBounds` (`κ ≤ 1.004 ε²`), `ConfluentWeights` (`cOne`, `Rfac` near `n = 1`), `DetFloor` (determinant floor, log-ratio bound), `ChebSplit`, `IncrementTraces` (`reTrCp`, `reTrCpCp`, `reTrCpSq`), `PivotPerturbation` (pivot of `1 + C`), `SchurTest` (Schur test for the logarithm term), `SqrtResolvent` (`√y` as a resolvent integral, Lemma R at `α = ½`) |
| `LogFree/` | 10 / 3.5k | log-free variance bound, mean for all `τ` (`Scalar`, `Renyi`, `Normalised`, `StepM2`, `StepM3`, `StepMh`, `Moments`, `VarianceBound`, `MeanIdentity`, `MeanAllTau`) |

### `EntropyRates/` (65 files, 18.9k lines; `EntropyRates/README.md` has the layout and the list of results)

Leaf library (imports `RqcLean` and `ExactEntropy`; imported only by `Audit.lean` and `HeadlineAudit.lean`): the mean entropy to second order, the four rate
notes behind it, and the concentration bounds that need it. Proves Theorems 3, 3′ and 4 and `theoremConc`, `theoremConc2` (Statement files in `ExactEntropy/`) and the
stand-alone statements `Main.main_eps2_envelope`, `Main.fluct_eps2`, `Main.main_eps4`, `Main.main_eps4_envelope`.

| directory / files | files / lines | content |
|---|---|---|
| top level (3 files) | 3 / 0.2k | `Proof` (`theorem3`, `theorem3'`, `theorem4`), `ConcProof` (`theoremConc`), `ConcThetaFreeProof` (`theoremConc2`) |
| `Covariance/` | 12 / 4.1k | rate note 1: the covariance `Cov(D̂, Z)` exactly and in the Brownian model, the master formula with base label `δ + e₁` (a corollary of `Rqc.Spectral.pieri`), `K(τ)` bound, one step of `Z`, fourth moment of `ζ` (`Defs`, `Master1`, `ExactCov`, `CovB`, `CovComp`, `CovCompScalar`, `Diag4`, `ZStep`, `PivotMoments`, `Zeta4Moment`, `LogRatioBound`, `KBound`) |
| `Coefficient/` | 20 / 5.9k | rate note 2: the exact `d⁻²` coefficient `g(τ)` (`Master2`, a corollary of `Rqc.Spectral.pieri`; `Weights2`, `ExactT2`, `BrownianClosedForms`, `ExpPoly`, `ThirdOrder{,Data,Ident}`, `BrownianExpansions`, `HaarMoments3`, `BulkLabels`, `Deriv3{,Scalar,Haar}`, `Bulk`, `BrownianComparison{,Bulk}`, `Decomposition`, `Glue`) |
| `FirstOrderTerm/` | 15 / 5.5k | rate note 3: the first-order term `(p₃/p₂) φ(τ)` with the `d⁻²` coefficient (`Main.main_eps2`, `main_eps2_envelope`, `fluct_eps2`) |
| `AllTau/` | 11 / 2.2k | rate note 4: all `τ` at second order (`Main.main_eps4`, `main_eps4_envelope`) |
| `Profiles/` | 3 / 0.8k | the closed-form profiles `φ(τ)`, `g(τ)` (`PhiG`), finite-`d` gap (`PhiGap`), final forms for all `τ` (`Main`) |
| `Tools/` | 1 / 0.1k | `DiagMomentClosedForms` (closed forms of the core diagonal moments; used by `Covariance/PivotMoments` only) |

### `Noisy/` (34 files, 12.5k lines)

Kraus-family effect chain `X_s = Φ*(U_s† X_{s−1} U_s)`. It imports the core and, from `ExactEntropy`, only the Mathlib-only `ExactEntropy/Statement.lean`
(`U`, `haar`, `pathMeasure`); the one-Kraus-operator step that `SingleKrausProof.lean` checks against is the core module `Channel/HaarStep` (until wave C `ExactEntropy/HaarStep.lean`).

| files | lines | content |
|---|---|---|
| `Statement.lean` | 0.3k | definitions and statements of Theorems P, P′, N(1), N(2), Corollary N, `ChainNonzero` (audit surface; imports only Mathlib and `ExactEntropy/Statement.lean`) |
| `ExactMomentsProof`, `PurityBoundProof`, `NoiseFloorProof`, `NoiseFloorStartProof`, `NoiseFloorUniformProof`, `NoiseDominatedProof`, `ChainNonzeroProof`, `SingleKrausProof`, `Proof` | 2.2k | exact second moments, one-sided purity bound, noise-floor bound (start `1`, arbitrary start, uniform in `t` by restart), corollaries, single-Kraus consistency check with the walk |
| `BornTransfer.lean` | 0.4k | Born versus forced measure transfer: its own statements (`BornTransferProb/TV/Explicit/Crude`) and proofs |
| `TheoremA/` (21 files) + `TheoremA/Tools/` (2 files, `PolyMat`, `NoiseBounds`) | 9.1k + 0.6k | Theorem A: `Statement`, `Hierarchy` (Mathlib-only definitions), `HierODE`, `EulerVsExact`, `MuExists` (hierarchy and limiting laws), `Rates`, `Frame`, `Pathwise`, `HaarExpectations`, `OneStep`, `Normalise`, `Fluct`, `ChainMarkov`, `Apriori`, `ProductRecursion`, `ProductHierarchy`, `ChainVsEuler`, `SpectralConvergence`, `MomentProof`, `EntropyProof`, `Proof` |

### `PcgLean/` (28 files, 5.4k lines)

For the ring of `2k` bits with i.i.d. Bernoulli(`x_*`), `x_* = (q−1)/(2q)`, the operator `A = P_M P_{M'}` (conditional
expectation onto the XORs of even pairs, then of odd pairs) satisfies `‖A h‖_{L²} ≤ B ‖h‖_{L^p}` for every ring size and every
`h`. `thm11` assumes the two two-bit inequalities (`J1`, `J2`); `thm11_q2` (`Cert/Thm11Q2.lean`) is unconditional for `q = 2`:
`J1`/`J2` are proved by a branch-and-bound over exact rationals with a log table, run by `decide +kernel`.
Layers: `Basic` (KL, tilt, parameters) → `TwoBitReduction` (3-variable to 2-variable reduction), `Local` (4-site local lemma, 0.8k lines),
`Duality` (two-function bound ⇒ operator bound), `CondKL`, `Scalar` (shared scalar facts, on top of the core's `Analysis/KL`; `Cert/QSound` also uses `Analysis/Monotone`) →
`Ring*` (the ring) → `TBoundSigned`/`OperatorBound`/`BaseCase`/`Thm11`/`Thm11OfCert` → `Cert/` (8 files, 1.8k lines, the `q = 2` certificate).
To believe `thm11_q2` a reader needs the trust-base definitions in `Basic.lean` (`klb`, `tilt`, `xs`, `beta`, `rr`, `J1`, `J2`),
`RingDefs.lean` (`Cfg`, `bern`, `piRing`, `rhoW`, `wallW`, `wallW'`, `Lbeta`) and `ThmDefs.lean` (`lpN`, `condE`, `Aop`), which the
refactor left unchanged. `PcgLean` has no Statement file.

## What moved to the core, wave by wave

Every wave ended with a green full build, standard `#print axioms` everywhere (or a subset of the standard axioms), and unchanged headline theorems and Statement files.
The wave sections use the module paths and namespaces of their time (`Rate*`, `Final`, `Route2`, `Od`, `CChannel`, `MeanVsD`, `HaarTwirl`, `Proof*` of `Noisy`, ...); the restructuring of 2026-10-24 renamed them, see the section after wave B and `docs/RENAMES.md`.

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
walk-specific part of `HaarTwirl` became `ExactEntropy/HaarStep.lean` (since wave C the core module `Channel/HaarStep`); `HaarTwirl`, `NoisyA/Twirl2` and `PoincareProof/TwirlReal`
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
and were used by `Rate/Master1` and `Rate2/Master2` (through project wrappers, which wave C deleted in favour of `Spectral/Pieri`: item 1). `Analysis/KL` gained the bridge to Mathlib's `InformationTheory.klFun`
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
  removed, and no headline theorem or Statement-file declaration changed its statement. The one warning left was in a protected file
  (follow-up 24; removed on 2026-10-24).
- *General Weingarten calculus (`511196f`, `3ec0a03`; polish `2b8ba18`, `97aa489`, `b1e6d7a`).* New core directory
  `RqcLean/Haar/Weingarten/` (`Basic`, `Gram`, `Torus`, `Lie`, `FirstFundamental`, `Formula`, `Degree2`; namespace `Rqc.Weingarten`, 1.8k
  lines): the first fundamental theorem for `k ≤ d` (the commutant of `{U^{⊗k}}` is spanned by the permutation operators; wave B, unit `wgall`, extended it to all `k`, `d`), the Gram
  matrix `d ^ #cycles`, the Weingarten matrix `Wg d k = (gram d k)⁻¹`, the twirl formula `twirlK_eq_sum_Wg` and the moment formula
  `integral_prod_mul_prod_star`, the cases `k = 1, 2`, the symmetry of `Wg`, and a bridge to the `Fin d × Fin d` operator API that gives a
  second proof of `twirl2_operator` (`twirl2_operator_of_weingarten`). Generic lemmas it needed went to their topic modules:
  `trace_integral_entrywise`, `mul_integral_entrywise` (`Haar/MatrixIntegral`; `mint_mul_left` and `trace_mint` are now their `Fin d`
  cases), `reindex_mul_equiv`, `reindex_conjTranspose_equiv` (then `reindex_star_equiv`), `trace_reindex_equiv` (`Matrix/Basic`). The first fundamental theorem and the
  formulas carried `k ≤ d` at that point (lifted for the first fundamental theorem and the Gram-system forms by wave B, unit `wgall`); nothing in a project uses the calculus yet.

**Wave A and the owner decisions (2026-10-23/24, `4c98686` to `c71494d`): headline audit, degree 3, duplicates, dead code.** Three units on
the `4c98686` tree, merged into the session branch (`c163c58`, `2bd4ccc`, `3751057`), then one commit for the owner decisions. Each unit
ended with a green full build, the headline output identical to `HeadlineAudit.expected` and the Statement-file statements unchanged.
- *Headline audit recorded (`4c98686`).* `HeadlineAudit.lean` (the 42 `#print axioms` lines of the headline theorems and the `#check` of
  three statements) with its expected output `HeadlineAudit.expected`, as the non-default `lean_lib` `HeadlineAudit` (`lake build
  HeadlineAudit`; item 13). The `lakefile.toml` comment now says that all four libraries build against the shared Mathlib pin.
- *Degree 3 and `integral_conj_invariant` (`c163c58`).* New core module `Haar/Weingarten/Degree3`: `Wg d 3 σ τ = wg3 d (σ⁻¹ * τ)` for `3 ≤ d`
  (`Wg_k3_apply`; `wg3` is `(d²-2)/(d(d²-1)(d²-4))` on the identity, `-1/((d²-1)(d²-4))` on a transposition, `2/(d(d²-1)(d²-4))` on a
  3-cycle), `gram_k3_apply`, `sum_wg3`, the moment formula and the operator-form twirl at `k = 3` (`integral_prod_mul_prod_star_k3`,
  `twirlK_k3`), the sixth moment `∫ ‖U a b‖⁶ = 6/(d(d+1)(d+2))` (`integral_norm_pow_six`) as a sanity check, and a cross-check against
  `Haar/Twirl3`: `integral_cj_diagonal_pow_three` and `E_diag_cube_of_weingarten`, which rederives `Rqc.Cubic.E_diag_cube` (a second,
  independent proof; `Twirl3` itself is unchanged). `integral_conj_invariant` moved from `Haar/Commutant` to `Haar/MatrixIntegral` (name,
  namespace and statement unchanged), so `Weingarten/Basic` no longer imports `Haar/Commutant` and `Haar/MatrixIntegral` now imports
  `Haar/Basic`. 27 new lines in `RqcLean/Audit.lean`.
- *Duplicates and second-order derivative signs (`2fd5298`; fix round `76558e1`).* New core module `Analysis/Harmonic`; the second-order
  family of `Analysis/Monotone` (`concaveOn_Ici_of_hasDerivAt2_nonpos` and three companions) used by `Rate4/Renyi`; `Fluct.sum_stepC` and
  `Fluct.psi_stepMat` merged, `Route2.sqrt8_Lam'_le` shared by `kappa_le'` and `Od.kappa0_le`, nine harmonic-number copies deleted; 68 dead local
  facts deleted in the files touched. Items 7, 22 and 23 have the details. 9 new lines in `RqcLean/Audit.lean` (5 harmonic, 4 second-order).
- *Dead code and stale text (`b88daa4`).* The dead-declaration survey was repeated (18 unreferenced declarations deleted), 92 dead local
  facts deleted, stale docstring and comment text fixed (items 6, 22 and 15).
- *Owner decisions of 2026-10-24 (`c71494d`).* The stale docstring paths of two audit files and the header of `Hierarchy.lean` corrected, the
  unused hypothesis `hv` of `statSup_super` dropped (the last linter warning; items 15 and 24), `CLAUDE.md` allows pushing `claude/*` branches;
  review nits: a dead `have` in `CChannel/Zeta4Proof` and two dead `have` bridges in `PcgLean/Local`, docstrings of `Rate3/Regroup` and `Degree3`.

**Wave B, unit `lgate` (2026-10-24, `2fb910a`): generic-index Haar layer, partial traces, local gates.** One unit on the `c71494d` tree,
merged into the session branch by fast-forward. Three new core modules (+995 lines in all: 253, 296 and 388 in the modules, 55 in `RqcLean/Audit.lean`,
3 in `RqcLean.lean`, which was regenerated); 49 new `#print axioms` lines in `RqcLean/Audit.lean` (382 to 431), all
`[propext, Classical.choice, Quot.sound]`. Full `lake build` (3679 jobs) and `lake build Audit` (3664 jobs): 0 errors, 0 warnings; the headline output is identical to
`HeadlineAudit.expected`. No protected file touched; `Haar/Basic`, `Haar/Conj` and `Haar/Twirl1` are unchanged, and no project imports the new modules.
- *`Haar/Index`* (as of this unit; wave D moved most of it, see "Wave D"; imports `Haar/Twirl1`, `Matrix/Basic`; items 2 and 4). `UGι ι` (`abbrev`, `UGι (Fin d) = UG d`), `haarι ι := Measure.haarMeasure ⊤`
  (`haarU_eq_haarι : haarU = haarι (Fin d)` is `rfl`), left, right and inversion invariance (the generic `map_mul_right_of_haar_prob`, `inv_of_haar_prob`),
  `reindexUG e : UGι ι ≃* UGι κ` with `map_reindexUG_haarι`, `reindexUG_measurePreserving`, `integral_reindexUG`, the index-generic `cjι` and `twirlι`
  (`rfl` bridges `cj_eq_cjι`, `twirl_eq_twirlι`) and `twirlι_eq : twirlι ι X = (tr X / card ι) • 1`, proved by transfer from `twirl_eq` on `Fin (card ι)` (a direct proof since wave D).
- *`Matrix/PartialTrace`* (Mathlib only). `ptraceRight`, `ptraceLeft` on `Matrix (ι × κ) (ι × κ) ℂ`, linearity, trace and adjoint,
  `ptraceRight_kronecker`, `ptraceRight_kronecker_one_mul_mul` and the mirrors for `ptraceLeft`, `ptraceLeft_kronecker_one_conj`. Mathlib has no partial trace at the pinned revision.
- *`Circuit/Local`* (imports `Haar/Index`, `Matrix/PartialTrace`). `Reg n q`, `SiteReg S q`, `CompReg S q`, `splitReg`; `embedGate S G` (`G ⊗ 1`), `embedCompl S N` (`1 ⊗ N`),
  `embedUG S : UGι (SiteReg S q) →* UGι (Reg n q)`, `embedGate_comm_of_disjoint`; `ptraceCompl S M`, `ptraceSites S M`; the local Haar twirl
  `integral_kronecker_one_conj`, `twirlSites_eq : twirlSites S M = ((q:ℂ)^|S|)⁻¹ • embedCompl S (ptraceSites S M)` and `ptraceSites_twirlSites` (`0 < q`).
- *Design decisions.* `haarU = haarι (Fin d)` is `rfl` because both are `Measure.haarMeasure ⊤` and the instance arguments of `⊤ : PositiveCompacts` are `Prop`s; the body of
  `Rqc.haarU` is untouched. `twirlι_eq` is unconditional (for an empty index type both sides live in a subsingleton). `ptraceSites_twirlSites` needs `0 < q`. Right
  invariance is re-proved once for any compact group instead of derived from `haarU_map_mul_right`, so that `Haar/Basic` stays untouched (it could use the generic lemma; done in wave D).
  The complement of a set of sites is the subtype `{i // i ∉ S}`. Four instances for generic `ι` (`instCompactSpaceUGι`, `instNonemptyUGι`, `instSecondCountableUGι`,
  `instSecondCountableMatrixι`) overlap those of `Haar/Basic` on `Fin d`; all are `Prop`-valued (wave D moved the generic ones to `Haar/Basic` and deleted the `Fin d` ones).

**Wave B, unit `wgall` (2026-10-24, branch `t-wgall`, `44af094` to `7530c1a`, merged in `4230a33`): the first fundamental theorem and the Gram-system forms for all `k` and `d`.** One unit
on the `c71494d` tree (parallel to `lgate`), merged into the session branch by the merge commit `4230a33`, which joined it with `lgate` and the wave A docs commit; it closes follow-up 19. Four new core modules (`Matrix/Bicommutant` 160 lines,
`Weingarten/Polarization` 255, `Weingarten/Newton` 203, `Weingarten/AllDegrees` 197; 873 net new lines in `RqcLean/` in all, with the audit lines and the docstring edits; the
umbrella got 4 import lines by the regeneration command); 40 new `#print axioms` lines in `RqcLean/Audit.lean` (431 to 471), all
`[propext, Classical.choice, Quot.sound]`. Full `lake build` of the merge `4230a33` (3684 jobs), `lake build Audit` and `lake build HeadlineAudit` (3664 jobs each): 0 errors, 0 warnings; the
headline output is identical to `HeadlineAudit.expected`. No protected file touched, no project file changed, and no project imports the new modules.
- *`Matrix/Bicommutant`* (imports `Matrix/Basic`, Mathlib's `EuclideanSpace`). `commutant` (`= Set.centralizer`), `mem_of_mem_bicommutant`: a unital, product- and
  `star`-closed subspace of `Matrix ι ι ℂ` equals its bicommutant. Proof by the Hilbert–Schmidt orthogonal projection (`Submodule.starProjection` in `EuclideanSpace ℂ (ι × ι)`,
  transported along the vectorisation `vecE`), which is a left module map (`exists_leftMul_projection`), and the column-block decomposition of a linear map
  (`colBlock`, `map_mul_of_mem_bicommutant`).
- *`Weingarten/Polarization`* (imports `Weingarten/Basic`). `tensorProd` (`⊗_m A_m`), the polarization identity `sum_perm_tensorProd_eq_polarization`
  (inclusion–exclusion over self-maps of `Fin k`) and `mem_span_tpow_of_commute_permOp`: an operator commuting with all `permOp d σ` is a combination of tensor
  powers `tpow k A` (symmetrise, expand in the matrix units `single_eq_tensorProd`).
- *`Weingarten/Newton`* (imports `Weingarten/Lie`, `Weingarten/Polarization`, Mathlib's Newton identities). Slot operators `slotOp m A`, `lieAct_eq_sum_slotOp`,
  `tpow_eq_prod_slotOp`, `commute_tpow_of_commute_lieAct` and `InCommutant.tpow_comm`: a commutant element of `U^{⊗k}` commutes with `A^{⊗k}` for every matrix `A`
  (`tpow k A` is the elementary symmetric polynomial `e_k` of the pairwise commuting slot operators, hence a polynomial in their power sums `lieAct k (A ^ j)`).
- *`Weingarten/AllDegrees`* (imports `Matrix/Bicommutant`, `Weingarten/Newton`, `Weingarten/Polarization`; neither `Formula` nor `FirstFundamental`, so the stable-range
  development stays independent of it and nothing is circular). `exists_eq_sum_permOp`, `mem_span_permOp`, `inCommutant_iff_mem_span` (first fundamental theorem, all `k`, `d`, without
  linear independence of the permutation operators), `gram_mulVec_apply`, `sum_smul_permOp_eq_of_gram_mulVec_eq` (`∑ c τ • P_τ` depends on `c` only through
  `gram d k *ᵥ c`), and the formulas `twirlK_eq_sum_of_gram_mulVec_eq`, `integral_prod_mul_prod_star_of_gram_mulVec_eq` with solvability `exists_gram_mulVec_eq`,
  `exists_gram_mulVec_eq_indicator`.
- *Moves and docstrings.* `trace_conjTranspose_permOp_mul_single` (then `trace_star_permOp_mul_single`) and `twirlK_single_apply` (free of `k ≤ d`) moved from `Weingarten/Formula` to `Weingarten/Basic`
  (names, statements and namespace unchanged; their audit lines moved with them). The docstrings of `Weingarten/{Basic, FirstFundamental}` say that the
  all-degrees results are in `Weingarten/AllDegrees`; that of `Weingarten/Formula` says that the two pairing lemmas live in `Weingarten/Basic`; no definition and no statement of the stable-range files changed.
- *Design decisions.* The stable-range results (`exists_eq_sum_permOp_of_le`, `twirlK_eq_sum_Wg`, `integral_prod_mul_prod_star`, `Wg_mul_gram_of_le`) stay as they are, and
  `Weingarten/Formula` still builds on the stable-range theorem. `Wg d k` is still Mathlib's inverse of `gram d k` (junk value `0` for singular `gram`); a Moore-Penrose
  `Wg` is not developed, since the Gram-system forms need none. A gotcha of the Newton step: `Finset.noncommProd_insert_of_notMem` does not
  `rw` against an anonymous-lambda commutation proof (the implicit-transparency type check fails), so `noncommProd_slotOp` is stated with the named `slotOp_pairwise`.

**Restructuring of 2026-10-24 (`3bd27f5` to `c9841b5`, owner decisions 1 to 3): the fifth library and content-based names.** Planned and checked on scratch copies
(import-graph simulation, compilation of every cut module, a name-resolution simulation over about 40k references) before any file was touched; four commits on top
of `976ea26`, then the documentation. After each commit the five default libraries built with 0 errors and 0 warnings, `lake build Audit HeadlineAudit` printed only standard
axiom lists, and `HeadlineAudit.lean` reproduced `HeadlineAudit.expected` byte for byte. The full old-to-new map is `docs/RENAMES.md`.
- *C1 (`3bd27f5`): the rate-note dependencies of the rest of `ExactEntropy` cut, still one library and old names.* New core module `Spectral/PartitionPivots` (the labels
  `lab2`, `lab11`, `labM2`, `labM11`, their identities and the four pivot forms, from `Rate2/Master2`; three private helpers made public; 4 new lines in `RqcLean/Audit.lean`);
  the stay-side modules `Rate/PivotBasic` → `OneStep/Pivots`, `Final/EntropyBounds` → `Fluct/EntropyBounds`, `Final/DBounds` → `Analysis/DBounds`; the new `OneStep/Zeta3`
  (`zeta3`, `zeta21`, `zeta111`, their pivot forms and closed forms, from `Rate2/ExactT2` and `Rate2/OneStep3`), which `Variance/Moments` imports instead of `Rate2/OneStep3`; the new
  `MainCleanAll` (`Main.main_clean_all`, from `Final/Main`). Moved declarations are verbatim. The closures of the three variance proofs that reached the rate notes fell to 87, 97, 107 modules.
- *C2 (`2d97cd2`): the library split.* `Proof.lean` split (`theorem1`, `theorem2` stay; `theorem3`, `theorem3'`, `theorem4` and the profile bridges are `EntropyRates/Proof.lean`, text verbatim);
  the 64 leaf modules (`Rate`, `Rate2`, `Rate3`, `Rate4`, `Final`, `Tools/DiagMomentClosedForms`, `ConcProof`, `ConcProof2`) `git mv`'d to `EntropyRates/` with their old relative names and repointed imports;
  new root `EntropyRates.lean` and `lean_lib` `EntropyRates` (a default target); `ExactEntropy.lean` lost 64 lines; `Audit.lean` and `HeadlineAudit.lean` import `EntropyRates`; the moved sections of
  `Audit.lean` were re-headed and gained the lines of `main_eps2_envelope`, `fluct_eps2`, `main_eps4`, `main_eps4_envelope` (the stand-alone statements of owner decision 1), `main_eps2_phi`,
  `main_eps2_all`, `main_eps4_all` and `main_clean_all` (`Audit.lean` 419 to 427 lines); the docstrings of `Statement.lean`, `ConcStatement.lean`, `ConcThetaFreeStatement.lean` name the new proof paths and the `import EntropyRates` recipe.
- *R1 (`47dd99e`): content-based module paths* (126 `git mv`, import lines and path mentions in docstrings only). `ExactEntropy`: the Statement files (`VarianceStatement`, `VarianceStatementFinal{,2,3}`,
  `ConcStatement{2,3}`, `MeanStatementAllTau`) and their proofs (`VarianceProof`, `VarianceFinal{,2,3}`, `ConcProof{2,3}`) are named after the bound (`Variance{Conditional,Unconditional,ThetaFree,LogFree}{Statement,Proof}`,
  `Conc{ThetaFree,LogFree}{Statement,Proof}`, `MeanAllTauStatement`); `Route2/` is `ThetaFree/`, `Od/` is `LogFree/`, `CChannel/` is part of `OneStep/`, `MeanVsD/` of `MeanChannel/`;
  `Variance/{Tier1, Tier2, OneStep1, PropA}` are `{LogSqBound, MomentBound, LipschitzStep, ExpectedGradient}`. `EntropyRates`: `Rate/` is `Covariance/`, `Rate2/` `Coefficient/`, `Rate3/` `FirstOrderTerm/`,
  `Rate4/` `AllTau/`, `Final/` `Profiles/`, with file renames inside (`Brown2` to `BrownianClosedForms`, `O3*` to `ThirdOrder*`, `Comp2*` to `BrownianComparison*`, `Rate2/Main` to `Coefficient/Glue`,
  `Rate/Main` to `Covariance/KBound`, ...). `Noisy`: `ProofP`, `ProofIneq`, `ProofN`, `ProofN2`, `ProofNunif`, `ProofNcor`, `ProofNzero`, `ProofUnit` are `ExactMomentsProof`, `PurityBoundProof`,
  `NoiseFloorProof`, `NoiseFloorStartProof`, `NoiseFloorUniformProof`, `NoiseDominatedProof`, `ChainNonzeroProof`, `SingleKrausProof` (each file's docstring has a "Headline label" line; the table is in `Noisy/Proof.lean`);
  `TheoremA/{ProofA, ProofEntropy, Prop11, Bridge, Lemma12, Step2, ProdMoments, Product}` are `{MomentProof, EntropyProof, ChainVsEuler, EulerVsExact, SpectralConvergence, HaarExpectations, ProductRecursion, ProductHierarchy}`.
  `PcgLean`: `Top`, `Base2`, `BT`, `TboundAll`, `RingLemma41`, `Cert/Final`, `LemmaR` are `Thm11OfCert`, `BaseCase`, `OperatorBound`, `TBoundSigned`, `RingChainBounds`, `Cert/Thm11Q2`, `TwoBitReduction`.
- *R2 (`c9841b5`): content-based namespaces and declaration names* (no path changes). Namespaces `Route2` to `ThetaFree`, `Od` to `LogFree`, `CChannel` to `OneStep`, `MeanVsD` to `MeanChannel`,
  `Core` and `FluctGlue` to `Fluct`, `HaarTwirl` to `HaarStep`, `Rate`, `Rate2`, `Rate3`, `Rate4`, `Final` to `Covariance`, `Coefficient`, `FirstOrderTerm`, `AllTau`, `Profiles` (and `Rate2.O3` to `Coefficient.ThirdOrder`),
  and in `NoisyA` `Prop11`, `Step2`, `ProofA`, `Lemma12`, `ProdMoments` to `ChainVsEuler`, `HaarExpectations`, `MomentProof`, `SpectralConvergence`, `ProductRecursion`; the declarations of the stay-side modules to
  `OneStep`, `EntropyBounds`, `DBounds`, `Fluct`; the `kernel` spellings `Ek_eq_kernelPow`, `P1_eq_kernel`, `Pstep_eq_kernel` to `Ek_eq_markovOpPow`, `P1_eq_markovOp`, `Pstep_eq_markovOp`; and the declarations named
  after the history (`var_S_route2`, `var_S_od`, `var_S_tier1`, `var_S_tier2`, `tier1_numeric`, `tier2_scalar`, `route2_scalar'`, `od_scalar` to `var_S_thetaFree`, `var_S_logFree`, `var_S_logSq`, `var_S_moment`,
  `logSq_numeric`, `moment_scalar`, `assembly_scalar'`, `scalar_bound`). By hand: docstrings and comments that name a renamed file or namespace in a form no rule reaches ("Tier 1/2", "pivot files", the namespace lists),
  and one layout change, the three `namespace Fluct` blocks of `Fluct/Scalar.lean` merged into one. No Statement-file declaration and no headline theorem changed.
- *Design decisions taken for it.* `theoremConc` and `theoremConc2` go to the leaf, because they need `theorem4` (the library description says "concentration included"); `CChannel` merges into `OneStep`; one namespace per leaf
  directory; the Statement files are named `Conditional`, `Unconditional`, `ThetaFree`, `LogFree` after the bound they state; `HaarTwirl` becomes `HaarStep` (two docstring lines of `Noisy/Statement.lean`); the `Noisy`
  proof files are flat `<Content>Proof` files with the label table in the docstrings; the new stay-side module is `MainCleanAll`, not `MainAllTau` (one letter from `MeanAllTauProof`); the optional renames
  `Variance/Tier1` to `LogSqBound`, `Coefficient/Main` to `Glue`, `Final/Profiles` to `Profiles/PhiG` and `PcgLean/LemmaR` to `TwoBitReduction` were taken.
- *Checks.* Before the final build of each step the oleans of vanished modules were deleted (otherwise an import of a vanished module would pass silently); a static layering check passed after each commit
  (every import resolves; `RqcLean` imports only Mathlib; nothing imports `EntropyRates` but the audit files; Statement files import only Mathlib or each other; every root file reaches its whole library; no cycle;
  `namespace`/`section`/`end` balanced; no case-colliding file names; 303 modules); the code lines of the 13 audit files, with comments, docstrings and imports removed, are those of `976ea26` and of `bfe52a0`
  at the end (except `Hierarchy.lean` against `bfe52a0`, see "Audit surface"); the core definitions bridged by `rfl` and the `PcgLean` trust base are untouched.
- *Documentation (commit D, Markdown only).* `README.md`, `RqcLean/README.md`, `ExactEntropy/README.md`, `INVENTORY.md`, `CLAUDE.md`; the new `EntropyRates/README.md` and `docs/RENAMES.md`; every count recomputed from the tree.
- *Review fixes (commit `Restructure fix:`).* The sections of the root `Audit.lean` are sorted by the new module paths (same 427 lines under the same headers); wording and count corrections in `INVENTORY.md`, `CLAUDE.md` and `ExactEntropy/README.md` (`lake build Audit` and `lake build HeadlineAudit` are 3669 jobs each, 3671 together); the private helpers whose namespace prefix changed are listed in `docs/RENAMES.md`; one stale comment in `ThetaFree/Assembly.lean`.
- *Left.* The optional renames of block `OPT` of the rename map (`Variance/Klein2`, `PcgLean/Cert/MSound`, `Cert/QSound`) were not done; headline
  names with "Final" (`theoremVar2_final`, the `Prop`s `TheoremVar2'Final`, ...) are unchanged on purpose (decision 2 did not cover headline theorems).

**Wave C (2026-10-24, `4c9e275` to `d6861ac`, units `heart`, `misc`, `adj`): no heartbeat overrides, `HaarStep` in the core, the Pieri rule, one spelling for the adjoint.** Three units on the
`5857431` tree (the docs of the restructuring) in parallel, merged into the session branch (`heart` by fast-forward, `misc` in `ee16b5b`, `adj` in `d6861ac`; the two textual conflicts of the last merge, the one-line
`effStep_unit` of `misc` in `Noisy/SingleKrausProof.lean` and adjacent additions in `RqcLean/Audit.lean`, were resolved by taking `misc`'s term proof and keeping both blocks of audit lines; `Channel/HaarStep`, which `misc` added to the core, was respelled with `ᴴ` in the merge commit). Full `lake build` (3692 jobs), `lake build Audit` and `lake build HeadlineAudit` (3671 jobs each): 0 errors, 0 warnings; the 496 + 429 `#print axioms` lines are standard except the two
known ones; the headline output is identical to `HeadlineAudit.expected`; the sha256 sums of the 13 audit files are unchanged; no `sorry`, `axiom`, `native_decide`, `maxHeartbeats`, `private` or inline `#print axioms` was added; `Rqc.haarU`, `frobSq`, `hs`, `PoincareU` and the `PcgLean` trust base keep their bodies.
- *`heart`* (`4c9e275`; fix round `04aea2a`; item 14). 17 files lost their `set_option maxHeartbeats` lines (1 in the core, 2 in `ExactEntropy`, 11 in `EntropyRates`, 3 in `PcgLean/Cert`); new declarations `Variance.m3_tail` and
  `PCG.Cert.logTbl0 … logTbl7`; the docstring sentence about the two overrides in `Haar/DiagMoments` was removed.
- *`misc`* (`eaaec02`; fix round `a433996`; items 10, 7, 1). `ExactEntropy/HaarStep.lean` is `RqcLean/Channel/HaarStep.lean` (+ `step_eq_krausAdj`), so `Noisy` imports only `ExactEntropy/Statement.lean`; `Rqc.PowerSums.κ_le_sq_div`,
  `κ_le_mul`, `κ_le_four_thirds` replace `OneStep.kappa_le`; `CleanFromExplicit` uses `EulerMaclaurin.δD`, `K` (`deltaD`, `Kem`, `Main_δD`, `Main_K` deleted); new core module `Spectral/Pieri` with `Walk.E_altRatio_trace_rpow` on the
  process side, `Covariance.master1` and `Coefficient.master2` as short corollaries. Counts of the unit: `RqcLean` 78 → 80 files (+ `Channel/HaarStep`, `Spectral/Pieri`), `ExactEntropy` 91 → 90; 13 new `#print axioms` lines in `RqcLean/Audit.lean` (4 `PowerSums`, 5 `Spectral`, 4 `HaarStep`), the root `Audit.lean` lost
  `HaarStep.var_Z` and gained `Walk.E_altRatio_trace_rpow`, `Walk.hasDerivAt_E_mul_trace_rpow`, `Walk.hasDerivAt_E_trace_pow_mul_trace_rpow`.
- *`adj`* (`25acd24`; `d869a92` adapts six files of the other units that the rewrite breaks; fix round `208b555`; item 17). New core module `Matrix/Adjoint` (+ 8 audit lines), 18 lemma renames (`docs/RENAMES.md` section 7.2), 593 sites respelled, the local
  `Variance.star_mem` and `Rqc.Poincare.coe_inv_UG` deleted for the core lemmas; 9 of the 18 renamed lemmas have an audit line, which changed name only. The rule is in `CLAUDE.md` (core conventions) and `RqcLean/README.md` section 2.

**Wave D (2026-10-24, `6d9f138` to `6bf6138`, units `gen2` and `dead22`): the Haar layer for any finite index type, `master` from `pieri`, dead local facts.** Two units on the `d6861ac` tree, in parallel, merged into the session branch without conflict (`gen2`, one commit `1d5edf5`, in `2853164`; `dead22`, 19 commits `6d9f138` to `0a2a209`, in `6bf6138`).
Full `lake build` (3692 jobs), `lake build Audit` and `lake build HeadlineAudit` (3672 jobs each) at `6bf6138`: 0 errors, 0 warnings; the 512 + 429 `#print axioms` lines are standard except the two known ones; the headline output is identical to `HeadlineAudit.expected`; the sha256 sums of the 13 audit files are unchanged; no `sorry`, `axiom`, `native_decide`,
`maxHeartbeats`, `private` or inline `#print axioms` was added. No module was added or removed (`RqcLean.lean` is unchanged), `gen2` changed no project file, `dead22` removed `have` lines only (no declaration, statement or import changed), and `Rqc.haarU`, `frobSq`, `hs`, `PoincareU` and the `PcgLean` trust base keep their bodies. `docs/RENAMES.md` section 8 lists the moved and new declarations.
- *`gen2`* (`RqcLean/Haar/{Basic, Conj, MatrixIntegral, Commutant, Index, Twirl1, Twirl2Operator, Twirl2}`, `Spectral/{Master, Pieri}` and `Audit.lean`; +587 −472 lines; items 2 and 1). Design: generic-primary. Each statement is proved once for `ι` with `[Fintype ι] [DecidableEq ι]`; the `Fin d` names are one-line corollaries (`Fintype.card_fin`) or `rfl` bridges and no `Fin d` statement changed.
  `Index` moved below `Commutant` and above `Twirl1`, so that the `Fin d` files are corollaries of it: the import order is `Basic → Conj → MatrixIntegral → Commutant → Index → Twirl1 → Twirl2Operator → Twirl2`, and `Haar/Index` is in the import closure of the spine (every closure of this inventory grew by one).
  - `Haar/Basic`: `UGι`, `instCompactSpaceUGι`, `instNonemptyUGι`, `instSecondCountableMatrixι`, `instSecondCountableUGι`, `map_mul_right_of_haar_prob`, `inv_of_haar_prob`, `haarι` with its five instances and `haarU_eq_haarι`, all moved from `Haar/Index`. The four `Fin d` instances `instCompactSpaceUG`, `instNonemptyUG`, `instSecondCountableMatrix`, `instSecondCountableUG` are deleted (the generic ones apply to `UG d`; no file named them);
    `haarU_map_mul_right` and the right and inversion invariance instances of `haarU` are one-line corollaries of the two generic lemmas (two duplicate proofs of 20 lines are gone).
  - `Haar/Conj`: `cjι` and `cj_eq_cjι` (moved from `Index`), new `trace_cjι`, `cjι_cjι`, `continuous_cjι`; `trace_cj`, `cj_cj`, `continuous_cj` are one-liners. `cj` itself was not generalised in place (several hundred call sites would have to elaborate `cj U X` with `U` of unknown type); `cjι` stays its twin.
  - `Haar/MatrixIntegral`: `mint` is generic in the index (same name); new `integral_conj_invariant_of_integrable` (any group with a left-invariant measure, any finite `ι`, integrable entries), of which `integral_conj_invariant` (`haarU`, continuous `F`) and `integral_conj_invariantι` (`Haar/Index`) are corollaries.
  - `Haar/Commutant`: `reflectU`, `permU`, `phaseU`, `rotM`, `rotU`, `swapOp`, `conj_diag_apply`, `permMatrix_kronecker`, `conj_perm_apply`, `cnt`, `exists_cnt_ne`, `support_of_invariant`, `exists_perm_pair` generalised in place (same names); new `eq_smul_one_of_comm_unitaryι` (no `0 < card` hypothesis) and `eq_of_invariantι` (`2 ≤ card ι`).
    `eq_smul_one_of_comm_unitary` (its `_hd : 0 < d` is unused and kept, so that its statement is unchanged; it has no caller outside `Audit.lean`) and `eq_of_invariant` are corollaries. `twirl_eq` likewise keeps its unused `_hd`, which is what leaves its callers `Spectral/Psi` and `Haar/Twirl3` untouched.
  - `Haar/Index`: new `twirlι_conj_invariant`, `trace_twirlι`; `twirlι_eq` is a direct proof now, no longer a transfer along `reindexUG`. `Haar/Twirl1`: `twirl_eq_twirlι` (moved from `Index`), `twirl_conj_invariant`, `trace_twirl`, `twirl_eq` are corollaries. `Haar/Twirl2Operator`: new `twirl2_operatorι` (`X` on `ι × ι`, `2 ≤ card ι`) with generic `twirl2op_*` helpers; `twirl2_operator` is its `Fin d` form.
    `Haar/Twirl2`: new `twirl2gι`, `twirl2ι`, `twirl2gι_eq`, `twirl2ι_eq`, `twirl2ι_traceless`, `twirl2ι_eq_twirl2gι`; `twirl2g`, `twirl2` (bodies unchanged; `rfl` bridges `twirl2g_eq_twirl2gι`, `twirl2_eq_twirl2ι`) and `twirl2g_eq`, `twirl2_eq`, `twirl2_traceless` are corollaries.
  - *Master from Pieri (item 1).* `Spectral/Pieri` no longer imports `Spectral/Master` (it imports `HarishChandra/Assembly` only); `Spectral/Master` imports `Spectral/Pieri`. `master_simple` and `master` keep their names and statements and are the case `α = δ` of `pieri_simple` and `pieri` (`altRatio_staircase`, `cLab (δ + n eₘ) = cm d m n` by unfolding), three lines each;
    the duplicated density argument (`exists_diag`, `eq_of_simple`, continuity) is gone from `Master`. Moves, names unchanged: `alt_ratio_eq_psi` from `Master` to `Pieri` (`pieri_simple` needs it), `trace_sq_eq_altRatio` from `Pieri` to `Master` (it uses `trace_sq_eq_psi`). Every file that imports `Pieri` also imports `Master`, so no import changed.
  - 16 new lines in `RqcLean/Audit.lean` (496 to 512): `master_simple`, `pieri_simple`, `integral_conj_invariant_of_integrable`, `eq_smul_one_of_comm_unitary`, `integral_conj_invariantι`, `trace_cjι`, `cjι_cjι`, `continuous_cjι`, `eq_smul_one_of_comm_unitaryι`, `eq_of_invariantι`, `twirlι_conj_invariant`, `trace_twirlι`, `twirl2_operatorι`, `twirl2gι_eq`, `twirl2ι_eq`, `twirl2ι_traceless`.
  - What stays `Fin d`-indexed, and why: item 2. Open: the `reindexUG` family has no user any more (item 2).
- *`dead22`* (133 files, +16 −997 lines; item 22). The deletion test of item 22 on every `have` whose name is not used in its block: 2974 candidates in 156 files, 842 dead facts deleted (`EntropyRates` 347, `ExactEntropy` 279, `Noisy` 129, `PcgLean` 59, the core 28 in `Haar/DiagMoments`). The 16 insertions are 15 bullets that lost their `have` and one edited comment line (`Coefficient/Glue`). Item 22 has the method, the limits and the 338 candidates that remain.

## Remaining duplication and follow-up work

Names are current (`docs/RENAMES.md`); declarations that no longer exist are listed under the names they had (`Covariance`, `Coefficient`, `FirstOrderTerm`, `AllTau` were `Rate`, `Rate2`, `Rate3`, `Rate4`; `ThetaFree` was `Route2`, `LogFree` was `Od`, `OneStep` was `CChannel`).

Mathematics
1. **Pieri unification of the ψ-derivative inductions (done; last steps in wave C, `eaaec02`, and wave D, `1d5edf5`).** The algebraic Pieri steps and the master formula for
   base `δ` (`Rqc.Spectral.master`) are in the core and `Covariance/Master1`, `Coefficient/Master2` use them. The dominated differentiation
   of `n ↦ ψ_{α+neₘ}(X) = E_V G_α πₘⁿ` and of `n ↦ E[F · tr Xⁿ]` is in the core as well: `Rqc.hasDerivAt_integral_mul_rpow`
   (`Analysis/MellinDeriv`, Mathlib only), `Rqc.hasDerivAt_integral_mul_specSum_rpow` (`Matrix/SpecSumDeriv`) and
   `Rqc.Spectral.hasDerivAt_psi_shift_gen` (any base label, any `n₀`; `Spectral/Master`). `Walk.hasDerivAt_psi_shift`,
   `Walk.hasDerivAt_psi_first`, `Covariance.hasDerivAt_psi_labL{,_zero}`, `Walk.hasDerivAt_E_trace_rpow`, `Covariance.hasDerivAt_E_master1` and
   `Coefficient.hasDerivAt_E_master2` are short corollaries (weights `1`, `tr`, `tr²`); the domination bounds `HFDischarge.*` and
   `Rate.hfd_bound_deriv2` and the file `ExactEntropy/Analysis/DiffUnderIntegral` are gone. The derivative-sign boilerplate (review ID
   P11) is merged too: `Analysis/Monotone` holds the family and its eight inline copies are replaced (section "After W8"). Wave C: the three
   master formulas are instances of one statement, the **Pieri rule for power sums with an arbitrary base label**, the new core module `Spectral/Pieri` (namespace `Rqc.Spectral`; it imported `Spectral/Master` in wave C and imports only `HarishChandra/Assembly` since wave D, when the import was reversed):
   `cLab α = Δ(α)/Δ(δ)`, `altRatio α X = cLab α · ψ_α(X)` (the alternant ratio `a_α/a_δ` extended from simple spectra to every `X ≻ 0`; `altRatio_diag`, `altRatio_staircase`), `pieri`
   (`specSum (x ↦ xⁿ) X * altRatio α X = ∑ m, altRatio (shift α n m) X`, every label `α`, every real `n`; `pieri_simple` for simple spectra, then density and continuity by `eq_of_simple`) and the two weights
   `specSum_id_eq_altRatio` (`tr X = altRatio (δ+e₁) X`) and `trace_sq_eq_altRatio` (`(tr X)² = altRatio (δ+(2)) X + altRatio (δ+(1,1)) X`); `cLab (shift δ n m) = Spherical.cm d m n`
   is `rfl`, so base `δ` is `Rqc.Spectral.master`, which is derived from `pieri` since wave D (`master_simple`, `master`: three lines each, by `altRatio_staircase`; `alt_ratio_eq_psi` moved to `Spectral/Pieri` for it and `trace_sq_eq_altRatio` to `Spectral/Master`, next to the degree-two expansion it uses). `Covariance.master1` and `Coefficient.master2` (`lem:master1`, `lem:master2`) are now short corollaries; deleted from `EntropyRates`:
   `Covariance.{sum_mul_alternant_staircase, master1_pointwise, master1_simple}` and `Coefficient.{sum_sq_mul_alternant_staircase, master2_pointwise, master2_simple}` (the three density arguments are one);
   new `Covariance.lab1_eq_shift`. On the process (`ExactEntropy/Walk/Moments`): `Walk.E_altRatio_trace_rpow` (`E[altRatio α (X_t) · tr X_tⁿ] = ∑ m, cLab (α+neₘ) ψ_{α+neₘ}(A)^t` for an arbitrary base label,
   from `pieri` and `E_sum_psi`), of which `E_trace_rpow` is the case `α = δ`; `E_master1`, `E_master2` stay as the `master1`/`master2` + `E_sum_psi` arguments they were. Derivative level: one lemma
   `Walk.hasDerivAt_E_mul_trace_rpow` (any bounded measurable weight `F` of the path, any `n₀`) and `Walk.hasDerivAt_E_trace_pow_mul_trace_rpow` (weight `(tr X_t)^j`, `n = 1`); `Walk.hasDerivAt_E_trace_rpow` (`j = 0`),
   `Covariance.hasDerivAt_E_master1` (`j = 1`) and `Coefficient.hasDerivAt_E_master2` (`j = 2`) are one-line corollaries; new `Walk.abs_specSum_id_X_le`. The statements of `E_trace_rpow`, `E_master1`, `E_master2`, `master1`,
   `master2` and the three `hasDerivAt_*` did not change. Not done (the former point (a), rederiving `master` and `master_simple` from `pieri`, was done in wave D): (b) `Walk.hasDerivAt_psi_shift`,
   `hasDerivAt_psi_first` (base `δ`, `n₀ = 1`) are the case `α = δ` of `hasDerivAt_psi_shift_gen`, but rederiving them needs `∏ᵢ pᵢ^{(δ+n₀eₘ)ᵢ−δᵢ} = pₘ^{n₀}` and is no shorter than their 5-line proofs; (c) a process-level lemma
   `∫ W(X_t) · tr X_tⁿ = …` for a weight given by `W X = ∑ⱼ altRatio αⱼ X` would make `E_master1`, `E_master2` instances of it, but each instance is no shorter than the present proofs (6 and about 12 lines).
2. **Generalise the Haar core from `Fin d` to any `Fintype` index type (done for the Haar layer up to the degree-2 twirl, 2026-10-24: `2fb910a`, then wave D, `1d5edf5`).**
   The statements are proved once for `ι` with `[Fintype ι] [DecidableEq ι]`, and the `Fin d` names are one-line corollaries or `rfl` bridges (`haarU_eq_haarι`, `cj_eq_cjι`, `twirl_eq_twirlι`, `twirl2g_eq_twirl2gι`, `twirl2_eq_twirl2ι`); no `Fin d`
   statement changed, the bodies of `haarU`, `frobSq`, `hs`, `PoincareU` are untouched, and `Circuit/Local` compiles unchanged. Where things are: `Haar/Basic` (`UGι`, `haarι`, their instances, right and inversion invariance), `Haar/Conj` (`cjι`),
   `Haar/MatrixIntegral` (`mint`, `integral_conj_invariant_of_integrable`), `Haar/Commutant` (`eq_smul_one_of_comm_unitaryι`, `eq_of_invariantι`), `Haar/Index` (`integral_conj_invariantι`, `twirlι_eq`, `reindexUG`), `Haar/Twirl2Operator` (`twirl2_operatorι`),
   `Haar/Twirl2` (`twirl2gι_eq`, `twirl2ι_eq`, `twirl2ι_traceless`); the section "Wave D" has the module-by-module list. The Weingarten calculus already works with the index set `Idx d k = Fin k → Fin d`.
   *What stays `Fin d`-indexed, and why* (the same list is in `RqcLean/README.md`, section 4.13). (a) `cj` (not generalised in place: several hundred call sites would have to elaborate `cj U X` with `U` of unknown type) and the rest of its API, the trace corollaries of
   `Twirl1`, `Twirl2`, `Twirl2Real` (stated with `d` and `(d : ℂ)`; they follow from `twirl2gι_eq` by the same one-line rewriting if a consumer appears) and the moment tables `Twirl3`, `DiagMoments` (explicit formulas in `d` with case splits on which indices
   coincide; 170 occurrences of `Fin d` on 134 lines): each would be a mechanical copy with no consumer for another index type. (b) `Poincare/` proves `PoincareU d`, whose body is protected (the Statement files compare it with their own copy by `Iff.rfl`), so it stays on `UG d` and `haarU`;
   `RowDirichlet` is about the first row of a Haar unitary. (c) `Matrix/{Cholesky, Pivot, Frame}`, `Spectral/{Psi, Alternant, Labels, CharFormula}` and `Spectral/HarishChandra/*` need a total order on the index set (leading principal minors, pivots, flags of coordinate subspaces,
   the staircase labels `δ = (d-1, …, 0)`, the `Fin.castSucc` / `Fin.succ` peeling of the Harish-Chandra induction); a generic version needs `[LinearOrder ι]` or a chosen `ι ≃ Fin (card ι)`. (d) `Matrix/{SpecSum, TracePower, Loewner, Log, Klein, AffSq, Frobenius, UnitaryInvariant, SpecSumDeriv, EntropyGrad}`
   use `Fin d` only as a dimension and could be generalised (Mathlib's `IsHermitian.eigenvalues` is indexed by any `Fintype`), but every use in `ExactEntropy`, `EntropyRates` and `Noisy` is `Fin d` (the walk `W_t` and the Kraus families live on `ℂ^d`), so the change would be `d → card ι` in the
   statements of these modules and at every call site; not done. `Matrix/Basic` mixes generic lemmas (the vector sums of squares, `reindex_*_equiv`) with ten `Fin d` trace and positivity facts and belongs with the modules of (d); `Matrix/{Bicommutant, PartialTrace}` were generic already.
   (e) `Channel/{Kraus, HaarStep}` (maps on `Matrix (Fin d) (Fin d) ℂ`: the Kraus families and the Haar step of the walk on `ℂ^d`; `Kraus` sits on `Matrix/Basic`) and `Spectral/{PowerSums, Pieri, Master, PartitionPivots}` (power sums of a label `c : Fin d → ℝ`; `Pieri`, `Master` and `PartitionPivots` sit on the modules of (c)). `Circuit/Chain` and `Channel/EffectChain` are generic already (an abstract group acting on an abstract state space).
   *Open (small).* The `reindexUG` family of `Haar/Index` (`reindexUG`, `reindexHomeo`, `continuous_reindexUG`, `map_reindexUG_haarι`, `reindexUG_measurePreserving`, `integral_reindexUG`, `reindex_cjι`) has no user in the library any more, because the generic degree-2 proofs are direct
   (its one user was the old transfer proof of `twirlι_eq`); it is kept as documented API with five audit lines. Delete it if the dead-declaration policy of item 6 is to apply to API without a consumer.
3. **General degree-`k` Weingarten calculus (first fundamental theorem and Gram-system forms done for all `k`, `d`, 2026-10-24); explicit degree 3 (done 2026-10-23).** `Rqc.Weingarten` (`Haar/Weingarten/`)
   has the first fundamental theorem for every `k`, `d` and the Gram-system forms of the twirl and the moment formula (`Weingarten/AllDegrees`), and the twirl `twirlK_eq_sum_Wg` and
   the moment formula `integral_prod_mul_prod_star` through `Wg` for every `k ≤ d`;
   degree 2 is bridged to the operator API (`twirl2_operator_of_weingarten`), and degree 3 is written out (`Weingarten/Degree3`: `Wg_k3_apply`,
   `twirlK_k3`, and a rederivation of `Rqc.Cubic.E_diag_cube`; item 20). The other tables of `Rqc.Cubic` and `Rqc.DiagMoments` are still proved by
   symmetry and not rederived (the off-diagonal degree-3 tables need index patterns with `i ≠ i'` and were not attempted); degree 4 is not
   written out (the same method, a `24 × 24` Gram matrix over `S₄` with `decide` tables, would do). What is left is the remainder of item 20.
4. **Local-gate embedding and partial trace (done for gates on a subset of the sites, 2026-10-24, `2fb910a`).** `Matrix/PartialTrace` (`ptraceRight`, `ptraceLeft`)
   and `Circuit/Local` (`embedGate`, `embedCompl`, `embedUG`, `embedGate_comm_of_disjoint`, `ptraceCompl`, `ptraceSites`, `twirlSites_eq`) embed a gate acting on a
   subset of the sites of an `n`-site register into the full space and take partial traces, on top of `Haar/Index` (item 2). Not done: brickwork circuit layers (a
   circuit as a product of embedded gates on ordered sites), the degree-2 local twirl (two copies of a register) and positivity of the partial trace; the
   block-diagonal `embedU` of the Harish-Chandra peeling is untouched.
5. **Classical–quantum bridge.** No file relates the Haar twirls of the core (degree 2, `Haar/Twirl2Operator`) to `PCG.piRing` and
   the perfect-matching ensemble of `PcgLean` (which imports only `Analysis/KL` and `Analysis/Monotone` from the core); this is the route to the
   arbitrary-architecture bounds, which are not in the repo.
6. **Dead code (survey repeated on 2026-10-23, `b88daa4`; done).** A reachability analysis over the 4545 declarations of the four libraries,
   with identifier references resolved against the import closure; roots are everything with a keep reason (a
   mention in an audit file, README, INVENTORY or module docstring, a headline theorem, a Statement or protected file, an attribute,
   an instance or a structure, the stand-alone results of owner decision 1) and every declaration of the core. A second analysis
   inside Lean (the constants used by the type and value of each of 9040 constants) agreed up to short-name collisions. 18 unreferenced
   helpers (about 110 lines) were deleted: `Brownian.hasDerivAt_zetaB`, `Rate2.psi_labM11_zero_eq` (27 lines), `Route2.continuous_push`,
   `Route2.gradPk_zero`, `Variance.Pointwise.mt_one`, `Variance.Pk_zero`, `Walk.gs_X_eq`, `NoisyStatement.chain_succ`, `NoisyStatement.haar_eq'`,
   `NoisyStatement.continuous_trace_mulV`, `NoisyA.ae_one_le_mtProd_chain`, `NoisyA.Fluct.KR_nonneg`, `NoisyA.ProdMoments.dprod_mono`,
   `NoisyA.Rates.vStar_le`, `NoisyA.PolyMat.IsPolyMat.mono`, `NoisyA.PolyMat.IsPolyMat.const_mul`, `PCG.loc_beq_true`, `PCG.loc_beq_false`.
   The pre-refactor estimate (about 32 unreferenced declarations, about 850 lines, in the rate family) no longer applies: most of them are
   used or have been deleted since. What the survey kept: 103 project declarations that no other declaration or tactic call mentions (at its
   base `4c98686`), namely 5 stand-alone results of owner decision 1 (`theoremConc`, `theoremConc2`, `main_eps2_envelope`, `fluct_eps2`,
   `main_eps4_envelope`), 20 headline theorems and Statement-file objects, 33 with an audit line, 7 `@[simp]` lemmas and instances, 3 named in a
   README, 25 listed in their module docstring, and 10 with no keep reason. Of these ten, six are bridge, sanity or stand-alone statements
   kept on purpose (`ExactEntropyStatement.sT_eq` and `MT_eq`, `NoisyStatement.purity_eq_choiPurity`, `NoisyA.Pstep_eq_markovOp`,
   `Coefficient.ThirdOrder.check_E0_tight`, `PCG.conjA_ring_of_cert`, together with `PCG.conjA_ring`, which only it uses; deleting them is safe) and four
   are left in place because they lie in files that other units were editing: `OneStep.sum_chi_nR`, `Coefficient.pf_w2`, `Coefficient.pf_w11`,
   `Setting.stepC_def` (open: they can be deleted). `Rqc.HaarStep.Ex_zero` and `NoisyStatement.Ek_zero` are used only as `simp` arguments and stay. In
   the core, 61 declarations have no reference outside `RqcLean/Audit.lean` (at `4c98686`; the degree-3 and second-order additions of wave A are not counted); none looks like a project leftover (the Kraus algebra lemmas
   `krausMap_neg/sub/smul/option`, `krausAdj_neg/sub`, `conjTranspose_krausMap/krausAdj`, `isHermitian_krausMap_one`, `isHermitian_krausAdj_one` and
   `Weingarten.numCycles_eq_fintype_card` are the only ones that no docstring or README mentions). The full list was not committed; rerun the analysis when needed.

Duplicates that survived (checked against `f37bec1`; merged on 2026-10-23, `2fd5298` and `76558e1`)
7. **Surviving duplicates: all merged (the last two in wave C, `eaaec02`).**
   - Merged. `Fluct.sum_stepC` and `Fluct.psi_stepMat` are deleted (`Setting.sum_stepC` and `Setting.psi_stepMat` are the single proofs;
     `Fluct.psi_stepMat_eq` converts the diagonal form with a 4-line local lemma). `LogFree.inv_one_sub_le` is a one-line corollary of
     `ThetaFree.inv_one_sub_le`, which stays in `ThetaFree/Scalar`: it is a constant-specific helper (`33/32 = 1/(1-1/33)`) and a core lemma would only
     be a case of `one_div_le_one_div_of_le`; `ThetaFree.bEps_nonneg` and `ThetaFree.bEps_le` were added for the two places that proved the latter inline.
     `ThetaFree.kappa_le'` and `LogFree.kappa0_le` do not imply each other (different hypotheses) but shared one estimate of `Λ'`, now
     `ThetaFree.sqrt8_Lam'_le`; both are short finishes from it (about 40 lines fewer). The harmonic-number bounds are one family now: the core module
     `Analysis/Harmonic` (`Rqc.sum_Icc_inv_le_one_add_log`, `sum_Ioc_inv_le_log`, `sum_Icc_inv_mono`, `sum_Icc_inv_add_le`, `sum_fin_inv_add`), the
     project wrappers in `Tools/EulerMaclaurinKernel` (`EulerMaclaurin.H_le_one_add_log`, `H_mono`, `H_add_le`, `sum_inv_add`) and the elementary
     values `H_one`, `H_two`, `H_three` (from `H_succ`), and the deleted copies `Rate3.rate3_H_le`, `rate3_H_split`, `Rate.covB_harm_tail`, `Rate.cc_H_le`, `cc_H_ge`, `Rate2.w2_harm`, `w2_H1`,
     `w2_H2`, `w2_H3` (`Rate.harm3` is a 5-line corollary now).
   - Merged in wave C. (a) One core estimate `Rqc.PowerSums.κ_le_sq_div : κ d c ≤ d²/(d²−1) · ε c ^ 2` (`2 ≤ d`, `Spectral/PowerSums`) with `κ_le_mul` (`κ ≤ C ε²` for every `C ≥ d²/(d²−1)`); `κ_le_four_thirds`
     (new, `κ ≤ (4/3) ε²`) and `κ_le_two` are its corollaries (four audit lines). `PowerSums.κ_le_eps` (`κ ≤ 1.004 ε²` for `d ≥ 16`, `ExactEntropy/Tools/PowerSumBounds`) stays as a short case of `κ_le_mul`, because
     the constant `1.004` is specific to the entropy-walk theorems. `OneStep.kappa_le` (`OneStep/Em2SqAlg`) is deleted; its single use in `Fluct/Process` is `Rqc.PowerSums.κ_le_four_thirds`.
     (b) `CleanFromExplicit.deltaD` and `Kem` are gone: `CleanFromExplicit` imports `ExactEntropy.EulerMaclaurin` and states `RHS` (hence `RHSp`), `abs_δD_le`, `K_le`, `analytic_terms` with `EulerMaclaurin.δD` and `K`
     (renames inside the file: `abs_deltaD_le` → `abs_δD_le`, `Kem_le` → `K_le`); `Main.Main_δD` and `Main.Main_K` and the `rw` of `main_explicit` that used them are deleted; `LogFree/MeanAllTau` uses `abs_δD_le`;
     `ExactEntropy/Proof.lean` has the new bridge `ExactEntropyStatement.δD_eq` (`rfl`); the existing bridges `K_eq` and `RHSsimple_eq` keep their statements and are now proved from `EulerMaclaurin.K` and `δD_eq`. The copies of `δD` and `K` in `Statement.lean` stay (deliberate). The module docstring of `CleanFromExplicit`,
     which named four declarations that no longer exist, was rewritten.
   - Not duplicates, kept: one-off numerical expansions of `H_succ` (`Coefficient/BrownianClosedForms`: `hH1`, `hH2`, `hH1m`, `hH2m`; `Covariance/CovComp.cc_H_facts`;
     `FirstOrderTerm/BoundaryGAux.bg_H`; `FirstOrderTerm/BulkInstScalar`: `bi_harm3`, `bi_harm4`; `FirstOrderTerm/Sums.sum_Wm_le_log`).
8. (Resolved.) `EulerMaclaurin.EDbound` and `EDbound_tilde` (`EulerMaclaurinJ.lean`) are corollaries of one proof, `EulerMaclaurin.EDbound_of_integral_bound`, for any bound `M` of `∫₀¹ |g⁗|` (`M = τ⁵/5` and `M = J(τ)`).
9. Superseded variance generations stay imported (owner decision 1): the `log²` and moment bounds and `theoremVar2_final` (`Variance/`), the θ-free
   bound `theoremVar2'_final` (`ThetaFree/`), the log-free bound `theoremVar3_final` (`LogFree/`). `LogFree.var_S_logFree` is a near copy of
   `ThetaFree.var_S_thetaFree` with different moment inputs; `TheoremVar2'Final` is better for `τ ≲ 20`, `TheoremVar3Final` beyond,
   `TheoremVar1Final` is the only bound valid for `d ≥ 2` without trace normalisation.

Structure and hygiene
10. **`Noisy` imports one `ExactEntropy` module (partly done 2026-10-24, wave C, `eaaec02`).** `ExactEntropy/HaarStep.lean` mentioned no `ExactEntropy` object (the Haar-twirled step `X ↦ B† U† X U B` of one Kraus
    operator `B`, its Markov operator `Ex` and the trace moments), so the whole file moved to the core with `git mv`: `RqcLean/Channel/HaarStep.lean` (module `RqcLean.Channel.HaarStep`, imports `Haar/Twirl2`, `Circuit/Chain`,
    `Channel/Kraus`; namespace `Rqc.HaarStep`; declarations, statements and proofs unchanged, plus `step_eq_krausAdj : step B U X = krausAdj (fun _ : Unit => B) (Uᴴ * X * U)`; four new audit lines in `RqcLean/Audit.lean`,
    the root `Audit.lean` lost `HaarStep.var_Z`). The `ExactEntropy` files that use `HaarStep.step` keep writing `HaarStep.step` (they `open Rqc`; `LogFree/Normalised` writes `Rqc.HaarStep.step`) and import `RqcLean.Channel.HaarStep`;
    `Noisy/ExactMomentsProof` imports `Haar/Twirl2` and `Circuit/Chain` instead, `Noisy/SingleKrausProof` imports `Channel/HaarStep` (its `effStep_unit` is `(HaarStep.step_eq_krausAdj B u X).symm`). Now
    `grep -rn '^import ExactEntropy' Noisy Noisy.lean` has the single hit `Noisy/Statement.lean:1`, and the import closure of `Noisy` (62 modules since wave D, 61 when this was done) contains one `ExactEntropy` module, `ExactEntropy.Statement`.
    **Remaining step (open, needs an owner decision, see "Owner decisions" 5):** a shared Mathlib-only Statement module for `U`, `haar`, `pathMeasure` (defined in `ExactEntropy/Statement.lean` now) that both `ExactEntropy/Statement.lean`
    and `Noisy/Statement.lean` import would remove the last `Noisy` → `ExactEntropy` import; it changes protected Statement files. Also open: the docstring of `Noisy/Statement.lean` (lines 12 and 14) still names `HaarStep.step B` and
    `HaarStep.Ex`, which are `Rqc.HaarStep.step` and `Rqc.HaarStep.Ex`; not edited because of the Statement-file hash.
11. **Rate notes as a leaf library (done 2026-10-24, owner decisions 1 and 3; commits `3bd27f5` and `2d97cd2`).** The spine no longer needs them, so
    `Rate*`, `Final`, `Proof.lean` (Theorems 3, 3′, 4), `ConcProof{,2}.lean` and `Tools/DiagMomentClosedForms` (64 modules) are the fifth library `EntropyRates`
    (`Covariance/`, `Coefficient/`, `FirstOrderTerm/`, `AllTau/`, `Profiles/`; 65 modules with `EntropyRates/Proof.lean`), and every stated theorem stays: `theoremConc`
    and `theoremConc2` moved with it ("concentration included"), because they need `theorem4`. Of the ten `ExactEntropy/Tools/` files only `DiagMomentClosedForms` was used by
    the rate notes alone; the other nine are in the spine closure and stay. The `Rate2.OneStep3` dependency of `Variance/Moments`, which had pulled the rate notes into the
    moment variance bound and `ThetaFree/VarianceBound`, was cut by the new modules `OneStep/Zeta3` and `Spectral/PartitionPivots` (section "Restructuring of 2026-10-24").
    A reader of `ExactEntropy` alone sees five statements without proofs (`Theorem3`, `Theorem3'`, `Theorem4`, `TheoremConc`, `TheoremConc2`); the READMEs and the docstrings of the
    three Statement files say where they are proved. Not done: `Theorem3`, `Theorem3'`, `Theorem4` were not moved into an `EntropyRates/Statement.lean` (that would split the protected `Statement.lean`).
12. **Linter warnings** (done: 276 at `f37bec1`, 0 now). Cleared by `478a13c` and two follow-ups (section "After W8"); the last warning
    (item 24) was removed on 2026-10-24.
13. **`#print axioms` lines in sources (done).** On 2026-10-22, when merging the Phase 2 cleanup from `main` (`5d41f63`), the 427
    project lines, with the three PcgLean headline theorems (430 lines at the merge), moved into the root `Audit.lean` (`lake build Audit`,
    non-default); the derivative merge added 4 and `c30d589` removed 15 repeated lines, so it had 419 distinct lines (427 after the restructuring, 429 now); the core keeps
    `RqcLean/Audit.lean` (512 `#print axioms` lines now). The 42-line headline audit is recorded in the repo too (2026-10-23, `4c98686`):
    `HeadlineAudit.lean` (42 `#print axioms` lines and the `#check` of `theorem1Lim`, `thm11_q2` and `theoremA_b`) with `HeadlineAudit.expected`, the
    output recorded before the refactor; `lake build HeadlineAudit` (non-default `lean_lib`) prints it and a `diff` against the expected file
    must be empty (the procedure is in the docstring of `HeadlineAudit.lean`).
14. **`maxHeartbeats` overrides (done 2026-10-24, wave C, `4c9e275`; fix round `04aea2a`).** No `set_option maxHeartbeats` remains anywhere in the repository (17 files had one: `Haar/DiagMoments` in the core, `Variance/MomentsScalar` and
    `Variance/MomentBound` in `ExactEntropy`, 11 files of `EntropyRates/{FirstOrderTerm, Coefficient, Covariance}`, `PcgLean/Cert/{Run, Table, LogValid}`); every declaration compiles under the default 200000, the `decide +kernel` checks of `PcgLean/Cert` included
    (the one option left is `set_option maxRecDepth 100000` in `PcgLean/Cert/LogValid`). Technique: the expensive steps were `linarith` / `nlinarith` calls in contexts with dozens of hypotheses (`nlinarith` multiplies all pairs of them), so they now name
    the hypotheses they use (`linarith only [...]`, `nlinarith only [...]`, or explicit product hints; the used hypotheses were found with a throwaway tracker tactic, and the fix round deduplicated 63 hint lists); `Variance.m3_core` is split into
    `m3_core` and the new `m3_tail`; the 255-entry list literal `logTbl` of `PcgLean/Cert/Table`, whose elaboration cost grows faster than its length, is split into `logTbl0 … logTbl7` of 32 entries (the last of 31) with `logTbl := logTbl0 ++ … ++ logTbl7` (the same list).
    In these files no declaration needs more than 136k heartbeats now (the worst before: `varZ_VB` 1.2M, `bg_zetas` 0.76M, `dII_q_aux` 0.74M); the closest to the limit are `diag4_scalar` 136k, `dGm_split` 120k, `dII_q_aux` 115k, `bulk_beta` 113k, the first candidates if Mathlib moves.
    `PcgLean/Basic`, `RingDefs`, `ThmDefs` untouched; `Table.lean` is data validated by `LogValid`.
15. **Stale text outside the files edited in W7b and W8 (done, 2026-10-23/24).** Fixed (docstrings and comments only, no code): the
    module docstrings of `ExactEntropy/OneStep/Zeta4` (no more `SchurFacts`, `Em2Sq.lean`, `FluctGlue.lean`), `OneStep/PivotM1` (the list of
    main results named `m1P_hasDerivAt` and `m1P_rel_model`, which do not exist), `OneStep/PivotRel`, `OneStep/Zeta4Proof` (`alt_s4` to
    `alt_schur`), `Coefficient/Decomposition` (`Mb_le_MT` uses `cub_bracket_le`), `Coefficient/ThirdOrder` (`ExpPoly.check_spec`, `abs_eval_le` and `O3Data.check_*` are
    proved, nothing is open), `Brownian/Model`, `Fluct/Scalar`, `Main`, `Covariance/ZStep`, `FirstOrderTerm/Theta`, `FirstOrderTerm/Regroup`, `EulerMaclaurinJ`
    and `HaarStep` (history clauses about files that no longer exist), and the `lakefile.toml` comment ("unvalidated"). Under
    owner decision 2 (`c71494d`) the audit files are fixed too: `ExactEntropy/VarianceUnconditionalStatement.lean` names
    `RqcLean/Haar/Poincare/Main.lean`, `Noisy/TheoremA/Statement.lean` and the header of `Noisy/TheoremA/Hierarchy.lean` name
    `Noisy/TheoremA/Hierarchy.lean` (the namespace of the file is still `NoisyA`). A scan of every comment and docstring for `*.lean` paths and
    module names that do not exist now finds nothing else. The last docstrings that named declarations which no longer exist were fixed after wave D: `EntropyRates/FirstOrderTerm/Boundary.lean:14` and `:33` (the removed `abs_GA_le`, `abs_GB_le`, `abs_GC_le`; the text now names the paper's `|G_A|`, `|G_B|`, `|G_C|` bounds) and `ExactEntropy/ThetaFree/Assembly.lean:16` (`sqrt_E_LamSq_le` is `int_LamSq_le`); `ExactEntropy/CleanFromExplicit.lean:22` was rewritten in wave C (item 7). Kept on purpose: history paragraphs that narrate removed declarations in the past tense (accurate, but history: `Coefficient/BulkLabels`, `Coefficient/BrownianComparison`, `Coefficient/BrownianComparisonBulk`, `Coefficient/Glue`).
16. **Naming (done 2026-10-24, owner decision 2; commits `47dd99e` and `c9841b5`, map in `docs/RENAMES.md`).** W8 had given the core's colliding or historic identifiers descriptive
    names; the projects still had `Route2`, `Od`, `Final`, `Rate*`, `VarianceStatementFinal2/3` and `ConcStatement2/3`, namespaces `Core` and `FluctGlue` that did not match their paths,
    `PcgLean/Top.lean` that shared its name with the operator `PCG.Top`, `Base2` that held `condE` facts, `BT` that was an operator bound, and the `kernelPow` spelling in
    `NoisyStatement.Ek_eq_kernelPow`. Now modules, namespaces and the seven history-named Statement files are named after their content (`ThetaFree`, `LogFree`, `OneStep`,
    `Covariance`/`Coefficient`/`FirstOrderTerm`/`AllTau`/`Profiles`, `Variance{Conditional,Unconditional,ThetaFree,LogFree}Statement`, `Thm11OfCert`, `BaseCase`, `OperatorBound`, ...), `Core` and `FluctGlue` are
    merged into `Fluct`, and `Ek_eq_markovOpPow`, `P1_eq_markovOp`, `Pstep_eq_markovOp` carry the Markov-operator spelling. Headline theorem names were not part of the decision and did not change; the Statement-file list in
    `CLAUDE.md` follows the renames. Left, deliberately: "Final" in the headline names (`theoremVar2_final`, `TheoremVar2'Final`, ...), and the optional renames of the rename map's block `OPT` (`Variance/Klein2`,
    `PcgLean/Cert/MSound`, `Cert/QSound`).
17. **`star` against `ᴴ` (done 2026-10-24, wave C, `25acd24`, `d869a92`, `208b555`).** One spelling: the adjoint of a matrix is `Mᴴ` in statements, definitions and proofs; `star` stays for scalars, vectors and unitary-group elements
    as such (rule: `CLAUDE.md` core conventions, `RqcLean/README.md` section 2, the docstring of `Matrix/Adjoint`). Measured on the elaborated types of all theorems and the types and values of all definitions of the five libraries, before the change:
    196 matrix `star` against 693 `ᴴ` (core 134 / 143, `ExactEntropy` 30 / 425, `EntropyRates` 1 / 12, `Noisy` 31 / 113, `PcgLean` 0 / 0; in the core `Haar/` 81 / 6, `Matrix/` 38 / 108, `Spectral/` 9 / 0, `Circuit/` 6 / 0, `Channel/` 0 / 29);
    `Matrix.star_eq_conjTranspose` was used 110 times on 107 lines (71 core, 28 `ExactEntropy`, 2 `EntropyRates`, 6 `Noisy`), 84 times to turn `star` into `ᴴ` for Mathlib's `IsHermitian` / `PosDef` / `conjTranspose_*` API and 26 times to turn `ᴴ` into `star` for
    Mathlib's unitary lemmas. Now 9 against 887: the 8 `star B` of the statement of the headline theorem `NoisyStatement.Ex_trace_sq_of_P` (`Noisy/SingleKrausProof.lean`) and the 1 of the frozen `ExactEntropy/Statement.lean`; at source level
    (proofs included) 12 matrix `star` are left, 9 in `Noisy/SingleKrausProof.lean`, 2 in `EntropyRates/Covariance/Zeta4Moment.lean` and 1 in the Statement file. The 593 sites were rewritten mechanically (elaboration-based tool, then the build); the lemma is used
    4 times (all in `Noisy/SingleKrausProof.lean`, the proof of `Ex_trace_sq_of_P`). New core module `Matrix/Adjoint` (Mathlib only, eight lemmas with audit lines): the Mathlib unitary-group facts in `ᴴ` form (`mem_unitaryGroup_iff_mul_conjTranspose`, `..._conjTranspose_mul`,
    `mem_unitary_iff_conjTranspose`, `mul_conjTranspose_self_of_mem_unitaryGroup`, `conjTranspose_mul_self_of_mem_unitaryGroup`, `conjTranspose_mem_unitaryGroup`, `coe_star_unitaryGroup`, `coe_inv_unitaryGroup`); it replaces the local
    `Variance.star_mem` and `Rqc.Poincare.coe_inv_UG`. 18 declarations changed from `star_*` to `conjTranspose_*` names (`docs/RENAMES.md` section 7.2; statements unchanged up to the spelling `star M` / `Mᴴ`; `star_*` names stay for scalar `star`).
    Bodies: `cj U X` is `U * X * (↑U)ᴴ` (spelling only), `haarU`, `frobSq`, `hs`, `PoincareU` and the Statement files are untouched, and the Statement bridges compile unchanged except `ExactEntropy/Bridge.lean` `X_eq`, which needs an explicit `rfl` because `Walk.X` is
    `Wᴴ * W` and the Statement says `star W * W`. Left on purpose: the frozen `star` of `ExactEntropy/Statement.lean` and the statement of `Ex_trace_sq_of_P` (with the 4 uses of the lemma in its proof); the 2 `star` of `Zeta4Moment` (a `star` of a coerced unitary) were not touched.
18. **Provenance.** Locate PcgLean's origin project ("Perfect Matching 2-designs") and check whether it has moved on since the import.
19. **Weingarten for `d < k` (done 2026-10-24, wave B unit `wgall`, `4230a33`).** The first fundamental theorem holds for every `k` and `d` (`Weingarten/AllDegrees`:
    `exists_eq_sum_permOp`, `mem_span_permOp`, `inCommutant_iff_mem_span`), proved without linear independence: `InCommutant.tpow_comm` (`Weingarten/Newton`, slot
    operators and Newton's identities) and `mem_span_tpow_of_commute_permOp` (`Weingarten/Polarization`, polarization identity) put a commutant
    element in the bicommutant of `span (range permOp)`, and the bicommutant theorem (`Matrix/Bicommutant`) closes the argument. The
    Weingarten and moment formulas hold for all `k`, `d` in Gram-system form (`twirlK_eq_sum_of_gram_mulVec_eq`,
    `integral_prod_mul_prod_star_of_gram_mulVec_eq`, with `exists_gram_mulVec_eq`, `exists_gram_mulVec_eq_indicator`). Not done: `Wg d k` is
    still Mathlib's inverse of `gram d k` (junk value `0` for singular `gram`), a Moore-Penrose `Wg` is not developed and is not needed for the
    formulas; the `_of_le` statements and `twirlK_eq_sum_Wg`, `integral_prod_mul_prod_star` keep `k ≤ d` (the stable-range proof stays as the
    elementary route, `Weingarten/Formula` builds on it, and `Wg_mul_gram_of_le`, the invertibility of `gram d k`, is where `Wg` itself needs the stable range).
20. **Operator-form degree 3 from the calculus (done 2026-10-23, `c163c58`).** `Weingarten/Degree3`: `Wg_k3_apply` (`3 ≤ d`), `twirlK_k3` and
    `integral_prod_mul_prod_star_k3`; cross-check of the invariance-based `Haar/Twirl3`: `E_diag_cube_of_weingarten` rederives `Rqc.Cubic.E_diag_cube`.
    Not done: a cross-check of the off-diagonal degree-3 tables of `Haar/DiagMoments` (`E_g3`, `E_k3`, `E_l3`, `E_f3`), which need index patterns with
    `i ≠ i'`; the explicit `Wg d 4` (the same method over `S₄`). `Degree3` imports `Haar/Twirl3` only for `E_diag_cube_of_weingarten`; that last
    theorem could be split into its own module to keep `Degree3` free of `Twirl3`.
21. **`integral_conj_invariant` out of `Haar/Commutant` (done 2026-10-23, `c163c58`).** It lives in `Haar/MatrixIntegral` now (name, namespace and
    statement unchanged; users `Haar/Twirl1`, `Haar/Twirl2Operator`, `Weingarten/Basic`), and `Weingarten/Basic` no longer imports `Haar/Commutant`.
22. **Dead sign and non-zero local facts (done 2026-10-24, wave D, unit `dead22`; first rounds 2026-10-23).** Method: delete one `have` at a time, recompile the file against the built oleans, keep the deletion when the file still compiles with no error and no new warning in that
    declaration (the survivors are used implicitly by `linarith`/`positivity`/`field_simp`). The wave D tool decides one candidate per declaration per compile: a round deletes the bottom-most untested candidate of every declaration at once, errors and warnings are attributed to declarations by line number,
    and a declaration without error or new warning accepts its deletion (errors outside the tested declarations, cascades from a changed `def`, trigger a re-test of the accepted ones, halved if needed). 1348 round compiles plus 387 baseline compiles decided 2974 candidates (about 6 hours of compile time,
    3 hours wall clock on two lean processes). Candidates, in five phases, each only on candidates not tested before: (1) `have h… :` (also as the first tactic of a bullet) whose name occurs once in its declaration, 1701 tested / 566 deleted; (2) any name occurring once, or shadowed by a later `have` of the same name,
    334 / 66; (3) the name (`this` for `have :`, anonymous facts included) is not mentioned in the rest of its tactic block, 817 / 169; (4, 5) the same again after the deletions, since a fact whose only user was deleted becomes dead, 122 / 41. A fact that starts a bullet is removed with its continuation lines and the next tactic
    takes its place on the bullet line (15 merged lines, e.g. `· nlinarith`).
    *Result.* 2974 candidates tested in 156 files, **842 dead facts deleted (28 %)**, 2132 kept; 133 files changed (19 commits, `6d9f138` to `0a2a209`), +16 −997 lines (`RqcLean` −31, `ExactEntropy` −333, `EntropyRates` −404, `Noisy` −153, `PcgLean` −60). Deleted per library: `EntropyRates` 347, `ExactEntropy` 279, `Noisy` 129,
    `PcgLean` 59, `RqcLean` 28 (`Haar/DiagMoments` only). Tested / deleted in the files that the earlier estimate named: `BulkInstScalar` 143 / 33, `PivotMoments` 130 / 36, `MomentsScalar` 64 / 27, `ProductHierarchy` 68 / 12, `Deriv3Scalar` 93 / 32, `DiagMoments` 51 / 28, `Boundary` 17 / 11, `PhiGap` 48 / 11;
    `FirstOrderTerm/BoundaryGAux` had 15 candidates of the first kind, not 48 (26 facts of all kinds tested, 8 dead); the highest rate is `Coefficient/ThirdOrderIdent`, 21 of 25. The dead facts are mostly positivity and non-zero facts (`0 ≤ x`, `0 < d`, `d ≠ 0`, `exp _ ≠ 0`, `(k + 1 : ℝ) ≠ 0`) that `field_simp`, `positivity`
    or `linarith` establish themselves in this Mathlib, repeated per-declaration blocks (`hd0 hd1 hd2 hd4`), and whole intermediate inequalities (`h1 h3 h4` of `pow4_add_le` in `AllTau/LogZ`, which `nlinarith` finds itself). Seven comment lines directly above a deleted fact were checked by hand; one (`Coefficient/Glue`, `s_τ ≥ 0`) was edited.
    Earlier rounds (2026-10-23): 92 facts in 18 files (dead-code unit, `Coefficient/Deriv3Haar`, `OneStep/PivotM1`, `OneStep/PivotRel`, `Fluct/Scalar`, `FirstOrderTerm/Regroup`, `Noisy/TheoremA/Rates`, ...), 68 in 12 files (duplicates unit; `OneStep/Em2SqAlg` 16, including the `hd1'`..`hd21'` block, `Coefficient/Weights2` 10,
    `Coefficient/BulkLabels` 8, `LogFree/Scalar` 8, `Covariance/Master1` 6, ...), 3 in the review nits of `c71494d`, and one in `Haar/Weingarten/Degree3` (of the 111 `have`s of `Haar/{Commutant, MatrixIntegral, Twirl1}`, `Weingarten/Basic` and `Degree3` tested then).
    *Limits.* One fact at a time: two facts that each make the other unnecessary (mutually redundant) are both kept, and facts that make a hypothesis of the statement unused (a new unused-variable warning) are kept (an experiment on five files with errors-only acceptance found one such fact). 87 inline facts (`by have := …; …`) were not tried,
    and facts with names used only in comments count as used. A fact that `linarith`/`nlinarith`/`positivity` uses implicitly is kept by the test, so "kept" does not mean "used by name"; replacing such calls by `linarith only [...]` would turn the kept facts into visible uses (not done).
    *Remaining.* No candidate is untested in the files the unit owned. Untested: 338 candidates in files outside it, counted on the `d6861ac` tree (`gen2` has rewritten parts of `Haar/` since): 312 in the core outside `Haar/DiagMoments` (largest `Matrix/Klein` 24, `Haar/Poincare/Mollifier` 22, `Analysis/LogTaylor` 15, `Analysis/Gronwall` 15,
    `Spectral/HarishChandra/Secular` 14, `Haar/Weingarten/Degree3` 13 (partly tested before), `Spectral/HarishChandra/Assembly` 12, `Haar/Twirl2` 12, `Haar/Twirl3` 12) and 26 in the protected files (25 of them in `Noisy/TheoremA/Hierarchy.lean`); 214 of the 338 are of the first kind (name occurring once).
23. **Second-order derivative signs (done 2026-10-23, `2fd5298`).** `Analysis/Monotone` has the second-order family
    `concaveOn_Ici_of_hasDerivAt2_nonpos`, `convexOn_Ici_of_hasDerivAt2_nonneg`, `concaveOn_Icc_of_hasDerivAt2_nonpos`,
    `convexOn_Icc_of_hasDerivAt2_nonneg` (each wraps Mathlib's `concaveOn_of_hasDerivWithinAt2_nonpos` or `convexOn_of_hasDerivWithinAt2_nonneg` once, so
    `interior_Ici` and `HasDerivWithinAt` stay out of the callers); `AllTau.concaveOn_logpow4` (statement unchanged) uses it, 34 lines instead of 53,
    and shares `AllTau.continuousOn_log_add_exp3` with `jensen_logpow4`.
24. **The last linter warning (done 2026-10-24, `c71494d`, owner decision 2).** `NoisyA.statSup_super` in `Noisy/TheoremA/Hierarchy.lean` lost its
    unused hypothesis `hv`; its two call sites (`eul_le_stat` in `Hierarchy.lean`, `IsHier.le_stat` in `HierODE.lean`) were updated. The build has 0 warnings.

## Owner decisions

Decisions 1 to 4 were taken by the owner on 2026-10-24; decision 5 is open.

1. **Which results stay as stated theorems?** Decided: every stated theorem stays. The conditional `theoremVar1`/`theoremVar2`,
   `theoremVar2_final`, `theoremConc`, `theoremConc2` and the stand-alone rate-note statements (`main_eps2_envelope`, `fluct_eps2`,
   `main_eps4`, `main_eps4_envelope`) are kept, as are Theorems 3, 3′ and 4; the rate notes moved to a leaf library (decision 3, item 11).
   Status: carried out on 2026-10-24 (`3bd27f5`, `2d97cd2`); the four stand-alone statements now have lines in the root `Audit.lean`.
2. **Statement-file edits.** Decided: the audit files may be edited. Done: the stale docstring paths of
   `ExactEntropy/VarianceUnconditionalStatement.lean` and `Noisy/TheoremA/Statement.lean` and the header of `Noisy/TheoremA/Hierarchy.lean` (item 15),
   and `statSup_super` lost its unused hypothesis `hv` (item 24); no headline theorem and no Statement-file statement changed. The rename part, carried out
   on 2026-10-24 (`47dd99e`, `c9841b5`): history-named modules, namespaces and Statement files (`Route2`, `Od`, `Final`, `Rate*`, `VarianceStatementFinal2/3`,
   `ConcStatement2/3`, the namespaces `Core` and `FluctGlue`, ...) have content-based names, and the `kernelPow` spelling of `NoisyStatement.Ek_eq_markovOpPow` is fixed (item 16).
3. **Unit of reuse.** Decided together with decision 1: the rate notes are split off into a fifth, leaf library (item 11). Status: carried out on 2026-10-24
   (`EntropyRates`, 65 modules; section "Restructuring of 2026-10-24").
4. **Remote and publication.** Decided: `claude/*` feature branches may be pushed to `origin`
   (`https://github.com/ClarkResearchGroup/rqc-lean`) without asking (recorded in the Rules of `CLAUDE.md`); `main` is touched only when the
   owner asks for it in the session. The session branch `claude/busy-hopper-dk61jb` is on `origin`; when it goes to `main` is the owner's call.
5. **Shared Statement module for `U`, `haar`, `pathMeasure` (open).** The last import of a project by another, `Noisy/Statement.lean` importing `ExactEntropy/Statement.lean` for the unitary group, Haar measure and path
   measure of the walk, would go if both Statement files imported a new Mathlib-only module that holds those three definitions (item 10). That moves definitions out of `ExactEntropy/Statement.lean` and changes the import
   lines of `Noisy/Statement.lean`, i.e. it edits two files of the audit surface, so it needs the owner's go-ahead; nothing else depends on it.

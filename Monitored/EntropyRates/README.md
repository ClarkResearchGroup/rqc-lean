# `EntropyRates` — sharper rates for the mean entropy, and concentration

`EntropyRates` is a **leaf library**: it imports `RqcLean` (the core, namespace `Rqc`; `../../RqcLean/README.md`) and `ExactEntropy`
(`../ExactEntropy/README.md`), and on the main line only the two audit files `Audit.lean` and `HeadlineAudit.lean` import it
(`grep -rn --include="*.lean" "import EntropyRates" RqcLean Monitored/ExactEntropy Monitored/Noisy Designs Results HigherMoment` is empty). In `Misc/`, four files of
`Misc/EntropyRates/` import it. It has 62 files and 18.5k lines
(the root file `EntropyRates.lean` is not counted); the import closure is `RqcLean`, `ExactEntropy` and these files (module counts of the closure were not recomputed after the move of `Misc/`).

It holds everything that goes beyond the `O(1/d)` mean of `ExactEntropy`: four notes that refine the error term of
`Main.main_clean` to second order in `1/d` (the "rate notes"), the closed-form profiles `φ(τ)` and `g(τ)`, and the proof of Theorem 4. The proofs of Theorems 3 and 3′ and of the two concentration bounds `theoremConc` and `theoremConc2` that need Theorem 4 are in `Misc/EntropyRates/` (they are superseded by Theorem 4, resp. by `theoremConc3`). The
walk, the one-step pivot algebra, the Brownian comparison, the log-free variance bound and the log-free
concentration bound `theoremConc3` are in `ExactEntropy`, the first-order theorems 1 and 2 and the other variance bounds in `Misc/ExactEntropy/`; its spine (`theorem1Lim → theoremConc3 → {theoremMeanAllTau,
theoremVar3_final}`) uses no module of this library.

## Main results

`Theorem4` is stated in `ExactEntropy/Statement.lean` (which imports only Mathlib); the **proof is here**. A reader of `ExactEntropy` alone sees the statement without a proof, and
`#print axioms ExactEntropyStatement.theorem4` needs `import EntropyRates`. `Theorem3`, `Theorem3'`, `TheoremConc` and `TheoremConc2` are proved in `Misc/EntropyRates/` (`Theorem3Proof.lean`, `ConcProof.lean`, `ConcThetaFreeProof.lean`; the Conc statements are `Misc/ExactEntropy/Conc{,ThetaFree}Statement.lean`); the table lists them for reference.

| Result | Statement | Proof |
|---|---|---|
| `theorem3` — second order: the exact `g(τ)/d²` coefficient and the first-order term `(p₃/p₂) φ(τ)`, all `t ≥ 1`, closed-form `φ` | `Misc/ExactEntropy/Statement.lean` | `Misc/EntropyRates/Theorem3Proof.lean` (from `Main.main_eps2_all`) |
| `theorem3'` — the same with the explicit remainder `R′(τ)/d³` for `τ ≤ d/8` | `Misc/ExactEntropy/Statement.lean` | `Misc/EntropyRates/Theorem3Proof.lean` (from `Main.main_eps2_phi`) |
| `theorem4` — second order for all `τ`, remainder `(1+τ)³ log(2+τ)/d³` | `ExactEntropy/Statement.lean` | `Proof.lean` (from `Main.main_eps4_all`) |
| `theoremConc` — `P(\|S_t − (log d − D(τ))\| ≥ x) ≤ V/(x−β)²` with the moment variance bound | `Misc/ExactEntropy/ConcStatement.lean` | `Misc/EntropyRates/ConcProof.lean` (`theorem4` and `theoremVar2_final`, Chebyshev) |
| `theoremConc2` — the same with the θ-free variance bound | `Misc/ExactEntropy/ConcThetaFreeStatement.lean` | `Misc/EntropyRates/ConcThetaFreeProof.lean` (`theorem4` and `theoremVar2'_final`) |
| `Main.main_eps2`, `Main.main_eps2_envelope`, `Main.fluct_eps2` — rate note 3 on the process | none (stated over the library objects `Walk.P`, `Setting.stepC`, ...) | `FirstOrderTerm/Main.lean` |
| `Main.main_eps4`, `Main.main_eps4_envelope` — rate note 4 on the process | none (same) | `AllTau/Main.lean` |

`main_eps2_phi`, `main_eps2_all` (`Misc/EntropyRates/Profiles/Main.lean`) and `main_eps4_q`, `main_eps4_phi`, `main_eps4_all` (`AllTau/Main.lean`) are the glue between
these and the Statement-side propositions. The first-order analogue for all `τ`, `Main.main_clean_all`, is in `Misc/ExactEntropy/MainCleanAll.lean`.
The results of the table that are proved here, and `main_eps4_all`, have a `#print axioms` line in the root `Audit.lean`; the lines of the results in `Misc/` (`main_eps2_phi`, `main_eps2_all`, `main_clean_all`, `theorem3`, `theorem3'`, `theoremConc`, `theoremConc2`) are in `MiscAudit.lean`.

## Layout

The four rate notes are developed in four directories, in the order in which they build on one another; each directory has its own
namespace (the directory name). The assemblies `FirstOrderTerm/Main.lean`, `AllTau/Main.lean` and `Misc/EntropyRates/Profiles/Main.lean` put their theorems into the
namespace `Main` (`Main.main_eps2`, `Main.main_eps4`, ..., next to `Main.main_clean` of `Misc/ExactEntropy/Main.lean`). Docstrings say "rate note k" for the
provenance; the notes themselves (`notes/rate_note*/`) and the formalisation plans are not part of this repository.

| Directory | Namespace | Files | Rate note and content |
|---|---|---|---|
| `Covariance/` | `Covariance` | 12 | note 1: the `O(1/d²)` error term of `Main.main_clean`. The covariance `Cov(D̂, Z)` exactly and in the Brownian model, the master formula with base label `δ + e₁`, the `K(τ)` bound |
| `Coefficient/` | `Coefficient` (`Coefficient.ThirdOrder`, `Coefficient.ExpPoly`) | 20 | note 2: the exact `d⁻²` coefficient `g(τ)` |
| `FirstOrderTerm/` | `FirstOrderTerm` | 15 | note 3: the first-order term `(p₃/p₂) φ(τ)` and the `d⁻²` coefficient with `q`, `ε²` bookkeeping (`Main.main_eps2`) |
| `AllTau/` | `AllTau` | 11 | note 4: all `τ` at second order (`Main.main_eps4`) |
| `Profiles/` | `Profiles` | 2 | the closed-form profiles `φ(τ)`, `g(τ)` and their finite-`d` gap (the final forms for all `τ`, `Misc/EntropyRates/Profiles/Main.lean`, are in `Misc/EntropyRates/Profiles/`) |
| `Tools/` | `DiagMomentClosedForms` | 1 | closed forms of the core diagonal moments, used by `Covariance/PivotMoments` only |
| top level | `ExactEntropyStatement` | 1 | `Proof.lean` (`theorem4`; the leaf reopens the Statement namespace) |

### `Covariance/` — rate note 1: parts still supplying `Coefficient` and `FirstOrderTerm`
- `Defs.lean` — scalar definitions. `Master1.lean` — the master formula with base label `δ + e₁` (`lem:master1`, `lem:weights1`): `master1` is a short corollary of the core Pieri rule `Rqc.Spectral.pieri` (`RqcLean/Spectral/Pieri.lean`; the weight `tr X` is `Rqc.Spectral.specSum_id_eq_altRatio`), `E_master1` and `hasDerivAt_E_master1` follow from `Walk.E_sum_psi` and `Walk.hasDerivAt_E_trace_pow_mul_trace_rpow`.
- `ExactCov.lean` — the covariance exactly (`prop:exactcov`) and the Brownian covariance (`def:covB`).
- `CovB.lean` — the Brownian covariance, closed form (`prop:covBclosed`) and the `σ` bound used by `Coefficient/BrownianExpansions`.
- `CovCompScalar.lean`, `CovComp.lean` — harmonic-number and exponential bounds; the covariance split `covComp_split` and the `Δ_I` bound
  (used by `FirstOrderTerm/Boundary` and `FirstOrderTerm/Regroup`).
- `Diag4.lean` — `cb_le`, the numerical bound on `c_b` (`lem:diag4`; the fourth moment itself is `Rqc.DiagMoments.diag4`).
- `ZStep.lean` — one step of `Z` (`lem:Zstep`).
- `PivotMoments.lean` — one step, the values `E[π₁ π_mⁿ]` (Lemmas P1, P2, P3; the degree-≤3 Haar moments are in `Rqc.DiagMoments`, their closed forms in `Tools/DiagMomentClosedForms`).
- `Zeta4Moment.lean` — the fourth moment of `ζ = Z − 1` (`lem:bihari`, `prop:zeta4`).
- `LogRatioBound.lean` — the log-ratio bound `lem:LA2` (`abs_G_le`), used by `Coefficient/Decomposition`.
- `KBound.lean` — `K_le_rate`, the `K(τ)` bound used by `Coefficient/Glue`.

### `Coefficient/` — rate note 2: the exact `d⁻²` coefficient `g(τ)`
- `Defs.lean` — scalar definitions. `Master2.lean` — the master formula with base `p₁²` (`lem:master2`): `master2` is a short corollary of `Rqc.Spectral.pieri` for the two base labels `δ+(2)`, `δ+(1,1)` (`Rqc.Spectral.trace_sq_eq_altRatio`); the label identities and pivot forms it uses are the core module `RqcLean/Spectral/PartitionPivots`. `Weights2.lean` — the weights at `n = 1`.
- `ExactT2.lean` — the exact `E[D̂ Z²]` (`prop:T2`) and its Brownian value. `BrownianClosedForms.lean` — Brownian closed forms (`prop:closed`).
- `ExpPoly.lean` — exponential polynomials vanishing to third order (Lemma 4.3). `ThirdOrderData.lean` — Lemma 4.4 data (term lists) and the exact
  rational checks by `decide +kernel`. `ThirdOrderIdent.lean` — the seven exponential-polynomial identities. `ThirdOrder.lean` — the seven third-order bounds.
- `BrownianExpansions.lean` — the Brownian expansions, Corollary 4.5.
- `HaarMoments3.lean` — `abs_deg3_le` with the rate-note constant `qq` (a wrapper of `Rqc.DiagMoments.abs_deg3_le`; the degree-three moment tables are in `Rqc.DiagMoments`).
- `BulkLabels.lean` — degree-three error form, bulk labels (`bulk2`, `bulk11`); the degree-three partition values `ζ₍₃₎, ζ₍₂,₁₎, ζ₍₁³₎` are in `ExactEntropy/OneStep/Zeta3.lean`.
  `Deriv3Scalar.lean`, `Deriv3Haar.lean`, `Deriv3.lean` — scalar bounds, Haar integration and the derivative values with the label `e₁ + 2e₂` (`lem:deriv`).
  `Bulk.lean` — the Haar/pivot form of the bulk expansions (Lemma 5.2).
- `BrownianComparisonBulk.lean`, `BrownianComparison.lean` — §6 comparison groups `GA`, `GB`, `GC`, `GD2`, `GD11`, `T2_split`, and Lemma 6.1 `pow_sub_exp_le`.
- `Decomposition.lean` — §2 exact decomposition and moment errors (`decomp2`, `mom_bound`). `Glue.lean` — §7 glue (`g_eq`, `ffun_eq`, `Rcoef_le`, `varZ_VB`).

### `FirstOrderTerm/` — rate note 3: exact `d⁻²` coefficient with the first-order term (`Main.main_eps2`, `main_eps2_envelope`, `Main.fluct_eps2`)
- `Defs.lean`, `Drift.lean` (the exact first-order drift, `lem:drift`), `Sums.lean`, `Mean.lean` (the mean channel with its exact
  first-order term, `prop:mean`), `Regroup.lean`, `Brackets.lean` (Brownian brackets), `Theta.lean` (ratio lemmas with the sharp constants).
- `Bulk.lean`, `BulkInst.lean`, `BulkInstScalar.lean` — the generic bulk comparison (Proposition 6.1), its two instances (Corollary 6.2) and
  pure-real helpers.
- `Boundary.lean`, `BoundaryG.lean`, `BoundaryGAux.lean` — the boundary terms in `q(τ/d²)K + bε²` form.
- `Comparisons.lean` — the two comparisons `prop:cov`, `prop:dz2` (glue). `Main.lean` — §9 assembly.

### `AllTau/` — rate note 4: all `τ` at second order (`Theorem4`)
- `Defs.lean`, `XiBound.lean` (one step of `Z`, `|ξ| ≤ ε`), `LogZ.lean`, `LogZStep.lean` (fourth moment of `log Z`), `Pointwise.lean`,
  `Renyi.lean`, `Holder.lean`, `Cubic.lean` (the cubic remainder, Proposition 3.5), `Absorb.lean`, `Envelope.lean`, `Main.lean` (Theorem 1,
  Corollaries 1.1–1.2, Proposition 7.1 in Lean form, no computer-assisted cells).

### `Profiles/` — closed-form profiles
`Profiles/{PhiG, PhiGap}.lean`: the first-order profile `φ(τ)` and the `d⁻²` coefficient `g(τ)` (`PhiG`) and finite-`d` versus limiting
profile (`PhiGap`). The final forms for all `τ` (`main_eps2_phi`, `main_eps2_all`) are in `Misc/EntropyRates/Profiles/Main.lean`. `Proof.lean` uses `Profiles.phiC` for `theorem4`.
The elementary bounds on `D(τ)` and `0 ≤ S_t ≤ log d`, which the rate notes share with `Main.main_clean_all`, are `ExactEntropy/Analysis/DBounds.lean` and `ExactEntropy/Fluct/EntropyBounds.lean`.

Notes 1 and 2 have no main theorem of their own; their directories hold the lemmas that later notes use.

## What the leaf takes from `ExactEntropy`

Many `ExactEntropy` modules are imported directly (the count was not redone after the move of files to `Misc/`). The most used are the analysis `Tools/EulerMaclaurinKernel` (17 files) and
`Tools/PowerSumBounds` (10), `EulerMaclaurin`, the pivot lemmas `OneStep/Pivots` and the degree-three partition values `OneStep/Zeta3`, and the
process: `Setting`, `Walk/{Process, Chain, Moments, GramSchmidt}`, `Fluct/{Process, VarZ}`, `MeanChannel/Process`, `Brownian/Model`, `Bridge`. The concentration proofs in `Misc/EntropyRates/` also import the
variance proofs `VarianceConditionalProof`, `VarianceUnconditionalProof`, `VarianceThetaFreeProof` (all three are in `Misc/ExactEntropy/`). The modules that `ExactEntropy` itself needs (`OneStep/Pivots`,
`OneStep/Zeta3`, `Fluct/EntropyBounds`, `Analysis/DBounds`) live in `ExactEntropy`, so the dependency runs one way only.

## Building and checking

```bash
lake build EntropyRates          # the library (builds ExactEntropy and RqcLean first)
lake build Audit HeadlineAudit   # axioms of every theorem above (non-default targets; both import EntropyRates)
```

A scratch file that checks the theorems of this library must start with `import EntropyRates` (`import ExactEntropy` alone does not see
`theorem4`, `Main.main_eps2`, ...); `theorem3`, `theorem3'`, `theoremConc`, `theoremConc2` need `import Misc.EntropyRates.Theorem3Proof` resp. `Misc.EntropyRates.ConcProof`, `Misc.EntropyRates.ConcThetaFreeProof`.

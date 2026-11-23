# `EntropyRates` — sharper rates for the mean entropy, and concentration

`EntropyRates` is a **leaf library**: it imports `RqcLean` (the core, namespace `Rqc`; `../../RqcLean/README.md`) and `ExactEntropy`
(`../ExactEntropy/README.md`), and nothing imports it except the two audit files `Audit.lean` and `HeadlineAudit.lean`
(`grep -rn "import EntropyRates" RqcLean ExactEntropy Noisy PcgLean` is empty). It has 65 files and 18.9k lines
(the root file `EntropyRates.lean` is not counted); its import closure is 200 modules, 65 here, 71 in `ExactEntropy` and 64 in the core.

It holds everything that goes beyond the `O(1/d)` mean of `ExactEntropy`: four notes that refine the error term of
`Main.main_clean` to second order in `1/d` (the "rate notes"), the closed-form profiles `φ(τ)` and `g(τ)`, the proofs of Theorems 3,
3′ and 4, and the two concentration bounds `theoremConc` and `theoremConc2` that need Theorem 4 (concentration included). The
walk, the one-step pivot algebra, the Brownian comparison, the first-order theorems 1 and 2, the variance bounds and the log-free
concentration bound `theoremConc3` stay in `ExactEntropy`; its spine (`theorem1Lim → theoremConc3 → {theoremMeanAllTau,
theoremVar3_final}`) uses no module of this library.

## Main results

The propositions are stated in `ExactEntropy/Statement.lean`, `ConcStatement.lean` and `ConcThetaFreeStatement.lean` (they import
only Mathlib); the **proofs are here**. A reader of `ExactEntropy` alone sees five statements without proofs, and
`#print axioms ExactEntropyStatement.theorem3` (likewise `theorem3'`, `theorem4`, `theoremConc`, `theoremConc2`) needs
`import EntropyRates`; the names are unchanged.

| Result | Statement | Proof |
|---|---|---|
| `theorem3` — second order: the exact `g(τ)/d²` coefficient and the first-order term `(p₃/p₂) φ(τ)`, all `t ≥ 1`, closed-form `φ` | `ExactEntropy/Statement.lean` | `Proof.lean` (from `Main.main_eps2_all`) |
| `theorem3'` — the same with the explicit remainder `R′(τ)/d³` for `τ ≤ d/8` | `ExactEntropy/Statement.lean` | `Proof.lean` (from `Main.main_eps2_phi`) |
| `theorem4` — second order for all `τ`, remainder `(1+τ)³ log(2+τ)/d³` | `ExactEntropy/Statement.lean` | `Proof.lean` (from `Main.main_eps4_all`) |
| `theoremConc` — `P(\|S_t − (log d − D(τ))\| ≥ x) ≤ V/(x−β)²` with the moment variance bound | `ExactEntropy/ConcStatement.lean` | `ConcProof.lean` (`theorem4` and `theoremVar2_final`, Chebyshev) |
| `theoremConc2` — the same with the θ-free variance bound | `ExactEntropy/ConcThetaFreeStatement.lean` | `ConcThetaFreeProof.lean` (`theorem4` and `theoremVar2'_final`) |
| `Main.main_eps2`, `Main.main_eps2_envelope`, `Main.fluct_eps2` — rate note 3 on the process | none (stated over the library objects `Walk.P`, `Setting.stepC`, ...) | `FirstOrderTerm/Main.lean` |
| `Main.main_eps4`, `Main.main_eps4_envelope` — rate note 4 on the process | none (same) | `AllTau/Main.lean` |

`main_eps2_phi`, `main_eps2_all` (`Profiles/Main.lean`) and `main_eps4_q`, `main_eps4_phi`, `main_eps4_all` (`AllTau/Main.lean`) are the glue between
these and the Statement-side propositions. The first-order analogue for all `τ`, `Main.main_clean_all`, is in `ExactEntropy/MainCleanAll.lean`.
Each result of the table, `main_eps2_phi`, `main_eps2_all`, `main_eps4_all` and `main_clean_all` has a `#print axioms` line in the root `Audit.lean`.

## Layout

The four rate notes are developed in four directories, in the order in which they build on one another; each directory has its own
namespace (the directory name). The assemblies `FirstOrderTerm/Main.lean`, `AllTau/Main.lean` and `Profiles/Main.lean` put their theorems into the
namespace `Main` (`Main.main_eps2`, `Main.main_eps4`, ..., next to `Main.main_clean` of `ExactEntropy/Main.lean`). Docstrings say "rate note k" for the
provenance; the notes themselves (`notes/rate_note*/`) and the formalisation plans (`archive/formalisation/`) are in the source repository
`random_channel_compositions`, not here.

| Directory | Namespace | Files | Rate note and content |
|---|---|---|---|
| `Covariance/` | `Covariance` | 12 | note 1: the `O(1/d²)` error term of `Main.main_clean`. The covariance `Cov(D̂, Z)` exactly and in the Brownian model, the master formula with base label `δ + e₁`, the `K(τ)` bound |
| `Coefficient/` | `Coefficient` (`Coefficient.ThirdOrder`, `Coefficient.ExpPoly`) | 20 | note 2: the exact `d⁻²` coefficient `g(τ)` |
| `FirstOrderTerm/` | `FirstOrderTerm` | 15 | note 3: the first-order term `(p₃/p₂) φ(τ)` and the `d⁻²` coefficient with `q`, `ε²` bookkeeping (`Main.main_eps2`) |
| `AllTau/` | `AllTau` | 11 | note 4: all `τ` at second order (`Main.main_eps4`) |
| `Profiles/` | `Profiles` | 3 | the closed-form profiles `φ(τ)`, `g(τ)`, their finite-`d` gap and the final forms for all `τ` |
| `Tools/` | `DiagMomentClosedForms` | 1 | closed forms of the core diagonal moments, used by `Covariance/PivotMoments` only |
| top level | `ExactEntropyStatement` | 3 | `Proof.lean`, `ConcProof.lean`, `ConcThetaFreeProof.lean` (the leaf reopens the Statement namespace) |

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
`Profiles/{PhiG, PhiGap, Main}.lean`: the first-order profile `φ(τ)` and the `d⁻²` coefficient `g(τ)` (`PhiG`), finite-`d` versus limiting
profile (`PhiGap`) and the final forms for all `τ` (`Main`: `main_eps2_phi`, `main_eps2_all`). `Proof.lean` uses `Profiles.phiC` for `theorem3`, `theorem4`.
The elementary bounds on `D(τ)` and `0 ≤ S_t ≤ log d`, which the rate notes share with `Main.main_clean_all`, are `ExactEntropy/Analysis/DBounds.lean` and `ExactEntropy/Fluct/EntropyBounds.lean`.

The earlier main theorems of notes 1 and 2 (`main_rate`, `main_coeff`, ...) were superseded and removed, together with the sorried lemmas only they
needed; their directories keep the lemmas that later notes still use.

## What the leaf takes from `ExactEntropy`

32 `ExactEntropy` modules are imported directly. The most used are the analysis `Tools/EulerMaclaurinKernel` (17 files) and
`Tools/PowerSumBounds` (9), `EulerMaclaurin`, the pivot lemmas `OneStep/Pivots` (formerly `Rate/PivotBasic`) and the degree-three partition values `OneStep/Zeta3`, and the
process: `Setting`, `Walk/{Process, Chain, Moments, GramSchmidt}`, `Fluct/{Process, VarZ}`, `MeanChannel/Process`, `Brownian/Model`, `Main`, `Bridge`. The concentration proofs also import the
variance proofs `VarianceConditionalProof`, `VarianceUnconditionalProof`, `VarianceThetaFreeProof`. The modules that `ExactEntropy` needs from the old rate directories (`OneStep/Pivots`,
`OneStep/Zeta3`, `Fluct/EntropyBounds`, `Analysis/DBounds`, `MainCleanAll`) live in `ExactEntropy`, so the dependency runs one way only.

## Building and checking

```bash
lake build EntropyRates          # the library (builds ExactEntropy and RqcLean first)
lake build Audit HeadlineAudit   # axioms of every theorem above (non-default targets; both import EntropyRates)
```

A scratch file that checks the moved theorems must start with `import EntropyRates` (`import ExactEntropy` alone does not see
`theorem3`, `theorem3'`, `theorem4`, `theoremConc`, `theoremConc2`, `Main.main_eps2`, ...). `../../docs/RENAMES.md` maps the old module paths and
namespaces (`ExactEntropy/Rate*/`, `ExactEntropy/Final/`, `Rate`, `Rate2`, `Rate3`, `Rate4`, `Final`) to the ones used here.

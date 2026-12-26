# `EntropyRates` — sharper rates for the mean entropy, and concentration

`EntropyRates` is a **leaf library**: it imports `RqcLean` (the core, namespace `Rqc`; `../../RqcLean/README.md`) and `ExactEntropy`
(`../ExactEntropy/README.md`), and on the main line only the two audit files `Audit.lean` and `HeadlineAudit.lean` import it
(`grep -rn --include="*.lean" "import EntropyRates" RqcLean Monitored/ExactEntropy Monitored/Noisy Designs Results HigherMoment` is empty). In `Misc/`, four files of
`Misc/EntropyRates/` import it. It has 39 files and 9.3k lines
(the root file `EntropyRates.lean` is not counted); the import closure is `RqcLean`, `ExactEntropy` and these files (module counts of the closure were not recomputed after the move of `Misc/`).

It holds everything that goes beyond the `O(1/d)` mean of `ExactEntropy`: the refinement of `Main.main_clean` to second order in `1/d`, the closed-form profiles `φ(τ)` and `g(τ)`, and the proof of Theorem 4. The proofs of Theorems 3 and 3′ and of the two concentration bounds `theoremConc` and `theoremConc2` that need Theorem 4 are in `Misc/EntropyRates/` (they are superseded by Theorem 4, resp. by `theoremConc3`). The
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
| `Main.main_eps2`, `Main.main_eps2_envelope`, `Main.fluct_eps2` — the older form with the single remainder `R′(τ)/d³`, `R′ ≤ 490(1+τ)⁵` | none (stated over the library objects `Walk.P`, `Setting.stepC`, ...) | `Misc/EntropyRates/FifthPowerRemainder.lean` (from `Main.main_eps4`) |
| `Main.main_eps4`, `Main.main_eps4_envelope` — second order with the remainder `R₄(τ)/d³ + O((1+log d)²/d⁴)` | none (same) | `AllTau/Main.lean` |

`main_eps2_phi`, `main_eps2_all` (`Misc/EntropyRates/Profiles/Main.lean`) and `main_eps4_q`, `main_eps4_phi`, `main_eps4_all` (`AllTau/Main.lean`) are the glue between
these and the Statement-side propositions. The first-order analogue for all `τ`, `Main.main_clean_all`, is in `Misc/ExactEntropy/MainCleanAll.lean`.
The results of the table that are proved here, and `main_eps4_all`, have a `#print axioms` line in the root `Audit.lean`; the lines of the results in `Misc/` (`main_eps2_phi`, `main_eps2_all`, `main_clean_all`, `theorem3`, `theorem3'`, `theoremConc`, `theoremConc2`) are in `MiscAudit.lean`.

## The argument

`Z = tr X_t/d` has mean `1`; `D̂ = Z(log d − S + log Z)`; `V = Var Z`. Pointwise, with `h(z) = z(2 − z) log z`,

`S = log d − D̂(1 − (Z−1)) + h(Z) − (Z−1)²(log d − S)`.

`h` is its second-order Taylor polynomial at `1` up to `(3/2)|z−1|³` for every `z > 0`, and `S` is concentrated
(`LogFree.var_S_logFree`), so `log d − S` may be replaced by its mean in the last term. Hence (`AllTau.entropy_split`)

`E S = log d − E D̂ + Cov(D̂,Z) − (1/2 + D(τ)) V` up to `4ε² + O((1+τ)³/d³)`.

Only three quantities are then needed: `E D̂` (`FirstOrderTerm.mean3`), `Cov(D̂,Z)` (`FirstOrderTerm.cov3`,
`Coefficient.covB_bound`) and `V` (`Coefficient.varZ_VB`, `VB_bound`). No third moment `E[D̂Z²]` and no moment of `log Z`.

## Layout

Each directory has its own namespace (the directory name). `AllTau/Main.lean` puts its theorems into the namespace `Main`, next to
`Main.main_clean` of `Misc/ExactEntropy/Main.lean`. Docstrings say "rate note k" for the provenance; the notes themselves are not part of
this repository.

| Directory | Namespace | Files | Content |
|---|---|---|---|
| `Covariance/` | `Covariance` | 11 | the covariance `Cov(D̂, Z)` exactly and in the Brownian model, the master formula with base label `δ + e₁`, the fourth moment of `Z − 1` |
| `Coefficient/` | `Coefficient` (`Coefficient.ThirdOrder`, `Coefficient.ExpPoly`) | 9 | the exact `d⁻²` coefficient `g(τ)`: Brownian expansions of `V` and `Cov(D̂,Z)` |
| `FirstOrderTerm/` | `FirstOrderTerm` | 10 | `E D̂` with the first-order term `(p₃/p₂) φ(τ)`, and `Cov(D̂,Z)` against its Brownian value |
| `AllTau/` | `AllTau` | 5 | `entropy_split` and the assembly (`Main.main_eps4`) |
| `Profiles/` | `Profiles` | 2 | the closed-form profiles `φ(τ)`, `g(τ)` and their finite-`d` gap |
| `Tools/` | `DiagMomentClosedForms` | 1 | closed forms of the core diagonal moments, used by `Covariance/PivotMoments` only |
| top level | `ExactEntropyStatement` | 1 | `Proof.lean` (`theorem4`; the leaf reopens the Statement namespace) |

### `Covariance/`
- `Defs.lean` — scalar definitions. `Master1.lean` — the master formula with base label `δ + e₁`: `master1` is a short corollary of the core Pieri rule `Rqc.Spectral.pieri` (`RqcLean/Spectral/Pieri.lean`; the weight `tr X` is `Rqc.Spectral.specSum_id_eq_altRatio`), `E_master1` and `hasDerivAt_E_master1` follow from `Walk.E_sum_psi` and `Walk.hasDerivAt_E_trace_pow_mul_trace_rpow`.
- `ExactCov.lean` — the covariance exactly and the Brownian covariance `covB`.
- `CovB.lean` — `covB` in closed form and the `σ` bound used by `Coefficient/BrownianExpansions`.
- `CovCompScalar.lean`, `CovComp.lean` — harmonic-number and exponential bounds; the covariance split `covComp_split` and the `Δ_I` bound
  (used by `FirstOrderTerm/Boundary` and `FirstOrderTerm/Regroup`).
- `Diag4.lean` — `cb_le`, the numerical bound on `c_b` (the fourth moment itself is `Rqc.DiagMoments.diag4`).
- `ZStep.lean` — one step of `Z`. `Zeta4Moment.lean` — the fourth moment of `ζ = Z − 1` (`zeta4`).
- `PivotMoments.lean` — one step, the values `E[π₁ π_mⁿ]` (Lemmas P1, P2, P3; the degree-≤3 Haar moments are in `Rqc.DiagMoments`, their closed forms in `Tools/DiagMomentClosedForms`).

### `Coefficient/`
- `Defs.lean` — scalar definitions. `BrownianClosedForms.lean` — `V` and the pieces of `covB` as functions of real `d` and `ξ = τ/d`.
- `ExpPoly.lean` — exponential polynomials vanishing to third order. `ThirdOrderData.lean` — term lists and the exact
  rational checks by `decide +kernel`. `ThirdOrderIdent.lean` — the four exponential-polynomial identities. `ThirdOrder.lean` — the four third-order bounds.
- `BrownianExpansions.lean` — `VB_bound`, `covB_bound`. `Glue.lean` — `varZ_VB`, `g_eq`, `ffun_eq`.
- `HaarMoments3.lean` — `abs_deg3_le` with the constant `qq` (a wrapper of `Rqc.DiagMoments.abs_deg3_le`; the degree-three moment tables are in `Rqc.DiagMoments`).

### `FirstOrderTerm/`
- `Defs.lean`, `Drift.lean` (the exact first-order drift), `Sums.lean`, `Mean.lean` (`mean3`: `E D̂` with its exact first-order term).
- `Comparisons.lean` — `cov3`, from `Regroup.lean` (`regroup_cov`), `Boundary.lean` (the boundary terms in `q(τ/d²)K + bε²` form),
  `Bulk.lean` (the generic bulk comparison), `BulkInst.lean`, `BulkInstScalar.lean` (its instance) and `Brackets.lean` (the Brownian bracket).

### `AllTau/` — all `τ` at second order (`Theorem4`)
- `Defs.lean` (`R4`), `Concentration.lean` (`entropy_split`, above), `Absorb.lean`, `Envelope.lean` (`R4_le`), `Main.lean`.

### `Profiles/` — closed-form profiles
`Profiles/{PhiG, PhiGap}.lean`: the first-order profile `φ(τ)` and the `d⁻²` coefficient `g(τ)` (`PhiG`) and finite-`d` versus limiting
profile (`PhiGap`). The older final forms for all `τ` (`main_eps2_phi`, `main_eps2_all`) are in `Misc/EntropyRates/Profiles/Main.lean`. `Proof.lean` uses `Profiles.phiC` for `theorem4`.
The elementary bounds on `D(τ)` and `0 ≤ S_t ≤ log d`, shared with `Main.main_clean_all`, are `ExactEntropy/Analysis/DBounds.lean` and `ExactEntropy/Fluct/EntropyBounds.lean`.

## What the leaf takes from `ExactEntropy`

Many `ExactEntropy` modules are imported directly (the count was not redone after the move of files to `Misc/`). The most used are the analysis `Tools/EulerMaclaurinKernel` (17 files) and
`Tools/PowerSumBounds` (10), `EulerMaclaurin`, the pivot lemmas `OneStep/Pivots`, and the
process: `Setting`, `Walk/{Process, Chain, Moments, GramSchmidt}`, `Fluct/{Process, VarZ}`, `MeanChannel/Process`, `Brownian/Model`, `Bridge`. The concentration proofs in `Misc/EntropyRates/` also import the
variance proofs `VarianceConditionalProof`, `VarianceUnconditionalProof`, `VarianceThetaFreeProof` (all three are in `Misc/ExactEntropy/`). The modules that `ExactEntropy` itself needs (`OneStep/Pivots`,
`Fluct/EntropyBounds`, `Analysis/DBounds`) live in `ExactEntropy`, so the dependency runs one way only.

## Building and checking

```bash
lake build EntropyRates          # the library (builds ExactEntropy and RqcLean first)
lake build Audit HeadlineAudit   # axioms of every theorem above (non-default targets; both import EntropyRates)
```

A scratch file that checks the theorems of this library must start with `import EntropyRates` (`import ExactEntropy` alone does not see
`theorem4`, `Main.main_eps4`, ...); `Main.main_eps2` needs `import Misc.EntropyRates.FifthPowerRemainder`; `theorem3`, `theorem3'`, `theoremConc`, `theoremConc2` need `import Misc.EntropyRates.Theorem3Proof` resp. `Misc.EntropyRates.ConcProof`, `Misc.EntropyRates.ConcThetaFreeProof`.

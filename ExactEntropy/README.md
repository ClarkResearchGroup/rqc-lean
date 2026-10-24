# `ExactEntropy` — entropy of the random walk `W_t = U_t B ⋯ U_1 B`

`ExactEntropy` is a project library on top of the core `RqcLean` (namespace `Rqc`; `../RqcLean/README.md`): 153 files,
39.9k lines, of which `Tools/` is 10 files and 2.8k lines. `U_i` are i.i.d. Haar on `U(d)`, `B` is a fixed `d × d` matrix with `tr B†B = d`, `X_t = W_t†W_t`, and the entropy
`S_t` is that of the normalised spectrum of `X_t`. The library proves the mean of `S_t` to `O(1/d)` and to second order in
`1/d`, bounds its variance, and derives concentration and the qualitative Theorem 1. Everything generic (Haar twirls,
Harish-Chandra's formula, the Poincaré inequality, matrix analysis, i.i.d. chains, scalar analysis) is in the core; this
library keeps the walk, the one-step pivot algebra, the Brownian comparison, the rate/variance towers and, in `Tools/`, the
analysis that serves only this paper (Euler–Maclaurin kernel, determinant floor, Chebyshev split, Schur test, square-root
resolvent, ...; full list in the section "Tools" below).

`Main.main_explicit` and `Main.main_clean` have **no classical hypotheses**: Harish-Chandra's formula is the core theorem
`Rqc.HC.harishChandra` and the degree-four spherical values (AX5) are the theorem `CChannel.zeta4Facts`. Section names
below (`§0 Setting … §7 Assembly`) follow the blueprint `blueprint/src/content.tex`; the blueprint and the writeups cited in
module docstrings (`writeups/…`, `notes/…`, `claude/…`) are in the source repository `random_channel_compositions`, not here.
An earlier AX1/AX3/`Model`-based route (superseded, not imported) is archived there in `archive/lean_legacy/`
(last built at git tag `pre-cleanup`).

## Main results

All are stated in terms of Mathlib only, in the Statement files below (namespace `ExactEntropyStatement`).

| Result | Statement file | Proof |
|---|---|---|
| `theorem1` — `\|E S_t − (log d − D(τ))\| ≤ \|p₃\|/p₂ + 3.4 ε² + (1+τ)³ log d / d` | `Statement.lean` | `Proof.lean` (from `Main.main_clean`, `DClosedForm.D_eq`) |
| `theorem2` — explicit form, with the `τ ≤ d/8` simplification `RHSsimple` | `Statement.lean` | `Proof.lean` (from `Main.main_explicit`) |
| `theorem3`, `theorem3'`, `theorem4` — second order: exact `g(τ)/d²` coefficient and `(p₃/p₂) φ(τ)` term; explicit remainder for `τ ≤ d/8` (3′); all `τ` (4) | `Statement.lean` | `Proof.lean` (from `Rate3`, `Rate4`, `Final`) |
| `theoremMeanAllTau` — mean for all `τ`, log-free offset `betaOd` | `MeanAllTauStatement.lean` | `MeanAllTauProof.lean` (`Od/`) |
| `theoremVar1`, `theoremVar2` — variance, conditional on `PoincareU'` | `VarianceConditionalStatement.lean` | `VarianceConditionalProof.lean` (`Variance/`) |
| `theoremVar1_final`, `theoremVar2_final` — the same without the hypothesis | `VarianceUnconditionalStatement.lean` | `VarianceUnconditionalProof.lean`, `PoincareBridge.lean` |
| `theoremVar2'_final` — θ-free variance bound | `VarianceThetaFreeStatement.lean` | `VarianceThetaFreeProof.lean` (`Route2/`) |
| `theoremVar3_final` — log-free variance bound | `VarianceLogFreeStatement.lean` | `VarianceLogFreeProof.lean` (`Od/`) |
| `theoremConc`, `theoremConc2`, `theoremConc3` — `P(\|S_t − (log d − D(τ))\| ≥ x) ≤ V/(x−β)²` with the three variance bounds | `ConcStatement{,2,3}.lean` | `ConcProof{,2,3}.lean` |
| `theorem1Lim` — `S_{t_n} − (log d_n − D(τ_n)) → 0` in probability if `d_n → ∞`, `ε_n → 0`, `τ_n/d_n → 0` | `Theorem1LimStatement.lean` | `Theorem1Lim.lean` |

`ExactEntropyStatement.poincareU'` (`PoincareBridge.lean`) proves the Statement-side hypothesis `PoincareU'` from the core
theorem `Rqc.poincareU`; `PoincareU'_iff : PoincareU' d ↔ Rqc.PoincareU d` is `Iff.rfl` (`VarianceConditionalProof.lean`).
On the process: `Main.main_clean`, `Main.main_explicit`, `Main.main_explicit_full` (`Main.lean`; Theorem 1 and Theorem 2 with the
`O(1/d)` error term), `Main.main_eps2`, `Main.main_eps2_envelope`, `Main.fluct_eps2` (`FirstOrderTerm/Main.lean`, in the namespace `Main`; rate note 3).

## Dependencies: the spine and the leaf

- **Spine.** `theorem1Lim → theoremConc3 → {theoremMeanAllTau, theoremVar3_final}`. Its import closure (`Theorem1Lim.lean`) is
  130 modules, 73 here and 57 in the core, and contains no `Rate`, `Rate2`, `Rate3`, `Rate4` or `Final` module. It uses
  `Walk/`, `Fluct/`, `CChannel/`, 9 of the 10 `Tools/` files (not `DiagMomentClosedForms`), `Variance/` (9 of 12 files), `Route2/`
  (7 of 8; not `ThetaFree/VarianceBound`), all of `Od/`, and the bridge
  `Bridge.lean`, which holds the Statement-to-library lemmas (`pathMeasure_eq`, `S_eq`, `isUnit_det_of_ε_lt_one`, …) and imports no
  rate note.
- **Leaf.** The rate notes and `Final/` (64 modules) are imported directly by `Proof.lean` (`Rate3.Main`, `Rate4.Main`,
  `Final.Main`; closure all 64), by `ConcProof.lean` and `ConcThetaFreeProof.lean` (`Profiles/PhiG` and, through `Proof.lean`, all 64) and by
  `Variance/Moments.lean` (`Rate2.OneStep3`, 15 rate modules), hence also by `Variance/MomentBound`, `ThetaFree/VarianceBound` and the proofs of
  `theoremVar2`, `theoremVar2_final`, `theoremVar2'_final`. `Main.lean` (Theorems 1 and 2 on the process) and the spine use none.
  Most `Tools/` files are shared with the spine; only `Tools/DiagMomentClosedForms.lean` is used by the rate notes alone.
  Owner decisions 1 and 3 of 2026-10-24 move this leaf into a fifth library, every stated theorem staying (planned, not yet done; `../INVENTORY.md` item 11).
- Generations of variance bounds: Tier 1/2 (`Variance/`, conditional on Poincaré), the θ-free bound (`Route2/`), the log-free bound
  (`Od/`). `theoremVar3_final` calls helper lemmas of the earlier generations but none of their theorems; see `../INVENTORY.md`
  for what is superseded.

## Statement (read this first)
- `Statement.lean` — **imports only Mathlib.** Self-contained definitions of the process, entropy, scalars and `D(τ)` in the closed
  form `γ + log τ + E₁(τ) − 1 + (1 − e^{−τ})/τ`, and the propositions `Theorem1`, `Theorem2`, `Theorem3`, `Theorem3'`, `Theorem4`
  (no hypotheses beyond the scalar ones displayed there).
- The other nine Statement files (`ConcStatement*.lean`, `MeanAllTauStatement.lean`, `Theorem1LimStatement.lean`,
  `VarianceStatement*.lean`) import only `Statement.lean` and one another; they are the audit surface for the table above.
- `Bridge.lean` — the Statement ↔ library bridging lemmas (`pathMeasure_eq`, `S_eq`, `D_eq`, `ε_eq`, `κ_eq`,
  `isUnit_det_of_ε_lt_one`, `continuous_S`, `VarS_eq`, `haar_eq`, …; `rfl` except `W`, eigenvalue proof-irrelevance, and `D`).
- `Proof.lean` — `ExactEntropyStatement.theorem1 … theorem4`.
- `Analysis/DClosedForm.lean` — `D_eq`: the integral definition `EulerMaclaurin.D` equals the closed form (via Γ'(1) = −γ).

## §1′ Harish-Chandra's formula (core: `RqcLean/Spectral/HarishChandra/`)
Not in this library any more: `Rqc.HC.harishChandra : ∀ d, Rqc.Spectral.HarishChandra d` is proved by induction on `d` through the
first pivot (Gelfand–Tsetlin / Dixon–Anderson) in `RqcLean/Spectral/HarishChandra/{BoxIntegral,Secular,Peel,Assembly}.lean`, with the
Schur-complement pivots in `RqcLean/Matrix/Cholesky.lean` and the Dirichlet law of a Haar row in `RqcLean/Haar/RowDirichlet.lean`.
The statement `Rqc.Spectral.HarishChandra d` is declared in `RqcLean/Spectral/Psi.lean`; its consequences (`Rqc.Spectral.master`, the
degree-two and degree-four expansions) are in `RqcLean/Spectral/Master.lean` and take no `HarishChandra` argument. Here:
- `Tools/ConfluentWeights.lean` — the node-shift weights `cOne`, `Rfac` near `n = 1` and their derivatives (`Spherical.cm_succ_hasDerivAt`, …).
- `OneStep/Zeta4.lean` — the structure `Zeta4Facts d` (AX5: the five `ζ_μ`, `μ ⊢ 4`).
- `OneStep/Zeta4Proof.lean` — `zeta4Facts : ∀ d, Zeta4Facts d` by Pieri/Murnaghan–Nakayama node shifts.

## §0 Setting and main results (`sec:setting`)
- `Setting.lean` — the step matrix `A = B†B` (`stepMat`), `c = spec(A) − 1` (`stepC`), and its scalars. The scalars
  `p, ε, κ` are `Rqc.PowerSums.{p, ε, κ}` (`RqcLean/Spectral/PowerSums.lean`; `|c_i| ≤ ε`, `p₂ ≤ dε²`, `|p₃| ≤ εp₂`, `|p₄| ≤ ε²p₂`;
  the numerical bound `κ ≤ 1.004 ε²` for `d ≥ 16` is `PowerSums.κ_le_eps` in `Tools/PowerSumBounds.lean`); the
  labels `δ + n eₘ`, `δ + μ` are `Rqc.emLabel`, `Rqc.partLabel` (`RqcLean/Spectral/Labels.lean`).
- `CleanFromExplicit.lean` — `RHS`, `RHSp`, `cPivot`, `analytic_terms`, `clean_pivot` (Theorem 1 from Theorem 2; used in §7).

## §1 Spectral functions and pivots (`sec:spectral`)
All in the core: alternants and `master_pointwise` (`RqcLean/Spectral/Alternant.lean`), spectral sums and their continuity
(`RqcLean/Matrix/SpecSum.lean`), `ψ` as a pivot transform (`RqcLean/Spectral/Psi.lean`), `Rqc.Spectral.master` (`RqcLean/Spectral/Master.lean`), the pivots
`schurPivot`, `topLeft`, `colAbove` (`RqcLean/Matrix/Pivot.lean`), the character formula `p₂² = Σ_μ χ_μ s_μ`
(`RqcLean/Spectral/CharFormula.lean`), Haar measure and twirls (`RqcLean/Haar/*`). Here:
- `HaarStep.lean` — the process `X_t = B† U_t† X_{t−1} U_t B` and its trace moments (namespace `HaarTwirl`: `step`, `Ex`, `zetaP`,
  `var_Z`, …). `Ex` is `Rqc.Chain.markovOpPow haarU (step B)`.

## §2 The process as a random walk (`sec:walk`)
- `Walk/Process.lean` — the walk `W_t = U_t B ⋯ U_1 B`, `X_t = W_t†W_t`, path measure `Walk.P t`.
- `Walk/Chain.lean` — `Walk.X` is the `Rqc.Chain` of the step `B`, newest gate first (`X_cons`, `X_eq_chain`, `integral_X_eq_chain`).
  The same file proves the general newest-first lemmas (`Chain.eq_chain_comp_rev`, `Chain.integral_eq_chain`, `Chain.ChainIntegrable.of_continuous_process`).
- `Tools/IncrementTraces.lean` — the real traces `reTrCp`, `reTrCpCp`, `reTrCpSq` of `C′ = U C U†` and their Haar means (from the core degree-1/2 twirls).
- `Tools/DiagMomentClosedForms.lean` — the closed forms (in `p₂, p₃`) of the core diagonal moments `Rqc.DiagMoments.E_uw`, `E_k3`, `E_g3`, `E_diag_colAbove` used by `Covariance/PivotMoments`.
- `Walk/GramSchmidt.lean` — Theorem mult via the Gram–Schmidt (Iwasawa) walk (pivots, QR and the peeling step `pivotTransform_peel` are in
  `RqcLean/Matrix/Cholesky.lean`).
- `Walk/Moments.lean` — exact moments `E Z`, `E Z²`, `E m̂₂`, `E m̂₂²` (`Em2sq_exact`), `E D̂` (`cor:moments`, `cor:ED`, `lem:det`),
  `E_trace_rpow`, and the label and `E`-derivatives at `n = 1` (short corollaries of the core lemmas `Rqc.hasDerivAt_integral_mul_rpow` (`Analysis/MellinDeriv`; label derivatives) and `Rqc.hasDerivAt_integral_mul_specSum_rpow` (`Matrix/SpecSumDeriv`; `E`-derivatives); the project's own dominated-differentiation file `Analysis/DiffUnderIntegral` no longer exists).

## §3 One step (`sec:onestep`)
The Haar moments of degree ≤ 3 are `Rqc.Cubic.*` (`RqcLean/Haar/Twirl3.lean`) and `Rqc.DiagMoments.*` (`RqcLean/Haar/DiagMoments.lean`).
- `OneStep/PivotAlgebra.lean` — deterministic algebra of the pivot of `U diag(1+c) U†` (Lemma `schur`).
- `OneStep/PivotRel.lean` — Proposition `relnew` (per-step eigenvalue via the pivot formula), `ρmP`.
- `OneStep/PivotM1.lean` — the label `m = 1` (`m1P_rel`, `ρ₁P`, `ρ₁P_term`).
- `OneStep/Rel.lean` — `prop:rel` and `lem:m1` on the concrete process.

## §4 The Brownian model (`sec:brownian`)
- `EulerMaclaurin.lean` — `EDEM`, `D(τ)`, `δD`, `K(τ)`, `EDbound_of_integral_bound` (one proof for any bound `M` of `∫₀¹ |g⁗|`), `EDbound` (`M = τ⁵/5`); the generic Euler–Maclaurin formula is in `RqcLean/Analysis/EulerMaclaurin.lean`,
  the exponential kernel `g(τ,u)`, `H`, `Φ`, `Γ`, `φ` and the bound `|g⁗| ≤ τ⁵/5` are in `Tools/EulerMaclaurinKernel.lean`.
- `EulerMaclaurinJ.lean` — `Jt`, `Ktilde` (`K̃ ≤ K`) and `EDbound_tilde` (`M = J(τ)`), the sharper expansion used by `LogFree/MeanAllTau.lean`; it imports
  nothing from the rate notes.
- `Brownian/Model.lean` — the exactly solvable Brownian comparison (`ED_brownian`, `EDhatB`).

## §5 Mean channel = distance to the Brownian model (`sec:mean`)
- `MeanChannel.lean` — Lemma mean (multiplicative form), analytic core (scalar lemmas in `RqcLean/Analysis/{ExpLog,Sums}.lean`).
- `MeanChannel/Process.lean` — `prop:mean-vs-D`, `cor:meansimple` on the process (`MeanVsD.mean_vs_D`).

## §6 Fluctuation channel (`sec:fluct`)
The determinant floor, log-ratio bound and Chebyshev split are in `Tools/` (`DetFloor.lean`: `DetFloor.*`, `LogRatioBound.*`;
`ChebSplit.lean`: `ChebSplit.*`, including `fluct`); they use the log-Taylor bounds `Rqc.abs_log_one_add_sub_le_sq`,
`Rqc.log_one_add_ge_cubic` (`RqcLean/Analysis/LogTaylor.lean`).
- `EntropyIdentity.lean` — `S = log d + log Z − D̂/Z` (`thm:entropy`), `|D̂|` bounds (generic pieces in `RqcLean/Analysis/Entropy.lean`).
- `VarZBound.lean` — `Var Z ≤ τ²/(2d²) e^{τ/d}` (Corollary VarZ).
- `OneStep/Em2SqAlg.lean` — Lemma m2 Steps 1–3 (real algebra for `E m̂₂² ≤ ℳ`).
- `FluctSimple.lean` — `Vb`, `Mb`, `LA`, `Phifl_simple` (Corollary Phiflsimple).
- `Fluct/Scalar.lean` — scalar glue: `Core.geom_le_arith`, `FluctGlue.Λ0_le`, `FluctGlue.V_le_Vb`, `Fluct.zeta_nonneg_of_close`.
- `Fluct/Process.lean` — the fluctuation channel on the process (`Fluct.core`, `Fluct.core_simple`, `Em2sq_le_process`).
- `Fluct/VarZ.lean` — `Fluct.intZsq_le`: `E (Z_t − 1)² ≤ Vb`.

## §7 Assembly (`sec:assembly`)
- `Main.lean` — **Theorem 2** `Main.main_explicit` and **Theorem 1** `Main.main_clean`.

## Tools (`Tools/`)
Ten files, 2.8k lines, moved out of the core in W8 because each serves one argument of this library (`RqcLean/*` keeps the generic
parts). They import only Mathlib and the core, so they could move again; the namespaces are the file names unless noted (`IncrementTraces` declares its names in the root namespace).
- `Tools/EulerMaclaurinKernel.lean` (namespace `EulerMaclaurin`) — the exponential kernel `g(τ,u)`, `H`, `Φ`, `Γ`, `φ` and the bound
  `|g⁗| ≤ τ⁵/5` (used by `EulerMaclaurin`, `EulerMaclaurinJ`, `Walk/Moments`, `Brownian/Model`, `Analysis/DClosedForm`, `Final/` and the rate notes), and the
  harmonic-number bounds for `H` (wrappers `H_le_one_add_log`, `H_mono`, `H_add_le`, `sum_inv_add` of the core module
  `RqcLean/Analysis/Harmonic.lean`, and the elementary values `H_one`, `H_two`, `H_three`; used by `Covariance/CovCompScalar`, `Covariance/Master1`, `Coefficient/Weights2`, `FirstOrderTerm/BoundaryGAux`; `Covariance/CovB` and `FirstOrderTerm/Sums` use the core lemmas directly).
- `Tools/PowerSumBounds.lean` (namespace `PowerSums`) — `κ_le_eps`: `κ ≤ 1.004 ε²` for `d ≥ 16` (used by `Main`, `MeanChannel/Process`, `LogFree/MeanAllTau`, `Rate*`).
- `Tools/ConfluentWeights.lean` (namespace `Spherical`) — the node-shift weights `cOne`, `Rfac` near `n = 1` and their derivatives
  (used by `Walk/Moments`, `Brownian/Model`, `Covariance/Master1`, `Coefficient/Weights2`).
- `Tools/DetFloor.lean` — `DetFloor.*` (determinant floor) and `LogRatioBound.*` (used by `Fluct/Scalar`, `Fluct/Process`).
- `Tools/ChebSplit.lean` — `ChebSplit.*`, the Chebyshev split of the fluctuation channel, including `fluct` (used by `Fluct/Process`).
- `Tools/IncrementTraces.lean` — the real traces `reTrCp`, `reTrCpCp`, `reTrCpSq` of `C′ = U C U†` and their Haar means (used by
  `ThetaFree/IncrTwirl`, `LogFree/StepM2`, `LogFree/StepMh`).
- `Tools/DiagMomentClosedForms.lean` — the closed forms (in `p₂, p₃`) of the core diagonal moments (used by `Covariance/PivotMoments`).
- `Tools/PivotPerturbation.lean` — the pivot of `1 + C` for a small Hermitian `C`: invertibility of `1 + C'`, the remainder bound
  `0 ≤ b†C'²(1+C')⁻¹b ≤ |C'b|²/(1−ε)` and the Schur-complement identity (used by `OneStep/PivotAlgebra.lean`).
- `Tools/SchurTest.lean` — the Schur test for the logarithm term `hs(M†(log(M(1+C)M†) − log MM†)M) ≤ (1−ε)⁻¹ √re tr(ΓCΓC)`
  (used by `ThetaFree/Increment.lean`, `ThetaFree/StepVar.lean`).
- `Tools/SqrtResolvent.lean` — `√y` as an integral of resolvents and Lemma R at `α = ½` (used by `LogFree/StepM2.lean`, `StepM3.lean`,
  `StepMh.lean`).

## Variance of `S_t`

Three generations, each stated in its own Statement file (see the table above). The Poincaré inequality on `U(d)` with constant `2/d`
is `Rqc.poincareU` in the core (`RqcLean/Haar/Poincare/*`, geodesic coupling, no hypotheses).
- **Tier 1/2** (`Variance/`, `VarianceConditionalStatement.lean`, `VarianceConditionalProof.lean`): `Telescope` (the walk is an `Rqc.Chain`; one
  `Variance.var_telescope`), `Spectral`, `AffSq`, `Klein2`, `Pointwise` (pointwise bounds on the entropy gradient), `OneStep1`
  (one-step Loewner comparison), `UpperGrad` (upper gradient of `u ↦ P^s S (step B u Y)`), `PropA` (`Var S_t ≤ 8tε²/((1−ε)²d) · E G(X_t)`),
  `Tier1` (`Var S_t ≤ 138 t ε² log² d / d`), `Tier2`, `Moments`, `MomentsScalar`. `VarianceUnconditionalProof.lean` removes the Poincaré hypothesis
  using `PoincareBridge.lean`. `TheoremVar1Final` is the only bound valid for `d ≥ 2` without trace normalisation.
- **θ-free** (`Route2/`, `VarianceThetaFreeStatement.lean`, `VarianceThetaFreeProof.lean`): `Gradient`, `IncrTwirl`, `Increment`, `RUpperGrad`,
  `StepVar` (one martingale step, uses `Rqc.poincareU`), `Scalar`, `Assembly`, and `Final` (the moment inputs and the main theorem; it uses
  the rate notes).
- **Log-free** (`Od/`, `VarianceLogFreeStatement.lean`, `VarianceLogFreeProof.lean`): `Scalar`, `Renyi` (Rényi sandwich, pointwise bound on `dG`),
  `Normalised`, `StepM2`, `StepM3`, `StepMh` (normalised moments `m̃₂`, `m̃₃`, `m̃_{1/2}` along the walk), `Moments`
  (`E[d G(ρ_t)] ≤ Γ(τ) = 56.44 (1+τ) e^{6.65 τ/d}`), `VarOd` (the variance bound), `MeanId`, `MeanAllTau` (the mean for all `τ`).
  `TheoremVar2'Final` (Route2) is better for `τ ≲ 20`, `TheoremVar3Final` (Od) beyond; they are incomparable.
- **Concentration** (`ConcProof{,2,3}.lean`): Chebyshev's inequality with the three variance bounds, through the core's
  `Rqc.tail_le_of_mean_var`. `Theorem1Lim.lean` derives the qualitative statement from `theoremConc3`.

## `Final/` — closed-form profiles
`Final/{Profiles, DBounds, PhiGap, EntropyBounds, Main}.lean`: the first-order profile `φ(τ)` and the `d⁻²` coefficient `g(τ)`
(`Profiles`), elementary bounds on `D(τ)` (`DBounds`), finite-`d` versus limiting profile (`PhiGap`), `0 ≤ S_t ≤ log d`
(`EntropyBounds`) and the final forms for all `τ` (`Main`). `Proof.lean` uses `Final.phiC` for `theorem3`, `theorem4`.

## Rate notes: sharper rates for Theorem 1's error term

Four successive notes refine the `O(1/d)` error term of `Main.main_clean` to `O(1/d²)` (rate note 1), compute the `1/d²` coefficient
exactly (rate note 2), extend it to first order in `q, ε²` (rate note 3), and cover all `τ` at second order (rate note 4,
`Theorem4`). Each note's `Main.lean` assembles that note's theorem from the parts developed in its own directory. The earlier main
theorems of notes 1 and 2 (`main_rate`, `main_coeff`, …) were superseded and removed, together with the sorried lemmas only they
needed; those directories keep the lemmas that later notes still use.

### `Rate/` — rate note 1 (`writeups/rate_note/rate_note.tex`): parts still supplying `Rate2`/`Rate3`
- `Defs.lean` — scalar definitions. `PivotBasic.lean` — the pivots `π_m(I + C̃)` of `V diag(y_A) V†` (shared by the rate notes).
- `Master1.lean` — the master formula with base label `δ + e₁` (`lem:master1`, `lem:weights1`).
- `ExactCov.lean` — the covariance exactly (`prop:exactcov`) and the Brownian covariance (`def:covB`).
- `CovB.lean` — the Brownian covariance, closed form (`prop:covBclosed`) and the `σ` bound used by `Rate2.BrownExp`.
- `CovCompT.lean`, `CovComp.lean` — harmonic-number and exponential bounds; the covariance split `covComp_split` and the `Δ_I` bound
  (used by `Rate3.Boundary`/`Rate3.Regroup`).
- `Diag4.lean` — `cb_le`, the numerical bound on `c_b` (`lem:diag4`; the fourth moment itself is `Rqc.DiagMoments.diag4`).
- `ZStep.lean` — one step of `Z` (`lem:Zstep`).
- `OneStep2.lean` — one step, the values `E[π₁ π_mⁿ]` (Lemmas P1, P2, P3; the degree-≤3 Haar moments are in `Rqc.DiagMoments`).
- `Zeta4Moment.lean` — the fourth moment of `ζ = Z − 1` (`lem:bihari`, `prop:zeta4`).
- `Decomp.lean` — the log-ratio bound `lem:LA2` (`abs_G_le`), used by `Rate2.Cubic`.
- `Main.lean` — `K_le_rate`, the `K(τ)` bound used by `Rate2.Main`.

### `Rate2/` — rate note 2 (`archive/formalisation/rate2_formal_plan.md`): the exact `d⁻²` coefficient `g(τ)`
- `Defs.lean` — scalar definitions. `Master2.lean` — the master formula with base `p₁²` (`lem:master2`). `Weights2.lean` — the weights at `n = 1`.
- `ExactT2.lean` — the exact `E[D̂ Z²]` (`prop:T2`) and its Brownian value. `Brown2.lean` — Brownian closed forms (`prop:closed`).
- `ExpPoly.lean` — exponential polynomials vanishing to third order (Lemma 4.3). `O3Data.lean` — Lemma 4.4 data (term lists) and the exact
  rational checks by `decide +kernel`. `O3Ident.lean` — the seven exponential-polynomial identities. `O3.lean` — the seven third-order bounds.
- `BrownExp.lean` — the Brownian expansions, Corollary 4.5.
- `HaarMoments3.lean` — `abs_deg3_le` with the rate-note constant `qq` (a wrapper of `Rqc.DiagMoments.abs_deg3_le`; the degree-three moment tables are in `Rqc.DiagMoments`).
- `OneStep3.lean` — pivot forms, degree-three partition values, bulk labels (`bulk2`, `bulk11`). `Deriv3b.lean`, `Deriv3a.lean`, `Deriv3.lean` —
  Haar integration, scalar bounds and the derivative values with the label `e₁ + 2e₂` (`lem:deriv`). `Bulk.lean` — the Haar/pivot form of the
  bulk expansions (Lemma 5.2).
- `Comp2Bulk.lean`, `Comp2.lean` — §6 comparison groups `GA`, `GB`, `GC`, `GD2`, `GD11`, `T2_split`, and Lemma 6.1 `pow_sub_exp_le`.
- `Cubic.lean` — §2 exact decomposition and moment errors (`decomp2`, `mom_bound`). `Main.lean` — §7 glue (`g_eq`, `ffun_eq`, `Rcoef_le`, `varZ_VB`).

### `Rate3/` — rate note 3 (`archive/formalisation/rate3_formal_plan.md`): exact `d⁻²` coefficient with first-order term (`Main.main_eps2`, `main_eps2_envelope`, `Main.fluct_eps2`)
- `Defs.lean`, `Drift.lean` (the exact first-order drift, `lem:drift`), `Sums.lean`, `Mean.lean` (the mean channel with its exact
  first-order term, `prop:mean`), `Regroup.lean`, `Brackets.lean` (Brownian brackets), `Theta.lean` (ratio lemmas with the sharp constants).
- `Bulk.lean`, `BulkInst.lean`, `BulkInstScalar.lean` — the generic bulk comparison (Proposition 6.1), its two instances (Corollary 6.2) and
  pure-real helpers.
- `Boundary.lean`, `BoundaryG.lean`, `BoundaryGAux.lean` — the boundary terms in `q(τ/d²)K + bε²` form.
- `Comparisons.lean` — the two comparisons `prop:cov`, `prop:dz2` (glue). `Main.lean` — §9 assembly.

### `Rate4/` — rate note 4: all `τ` at second order (`Theorem4`)
- `Defs.lean`, `XiBound.lean` (one step of `Z`, `|ξ| ≤ ε`), `LogZ.lean`, `LogZStep.lean` (fourth moment of `log Z`), `Pointwise.lean`,
  `Renyi.lean`, `Holder.lean`, `Cubic.lean` (the cubic remainder, Proposition 3.5), `Absorb.lean`, `Envelope.lean`, `Main.lean` (Theorem 1,
  Corollaries 1.1–1.2, Proposition 7.1 in Lean form, no computer-assisted cells).

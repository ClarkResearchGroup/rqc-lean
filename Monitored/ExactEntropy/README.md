# `ExactEntropy` — entropy of the random walk `W_t = U_t B ⋯ U_1 B`

`ExactEntropy` is a project library on top of the core `RqcLean` (namespace `Rqc`; `../../RqcLean/README.md`): 72 files,
15.2k lines, of which `Tools/` is 8 files and 1.5k lines. `U_i` are i.i.d. Haar on `U(d)`, `B` is a fixed `d × d` matrix with `tr B†B = d`, `X_t = W_t†W_t`, and the entropy
`S_t` is that of the normalised spectrum of `X_t`. The library proves the log-free variance bound (the conditional variance bounds are in `Misc/`), the mean for all `τ`, the log-free concentration bound and the qualitative Theorem 1 (`theorem1Lim`). The proofs of the `O(1/d)` mean (Theorems 1 and 2, `Main.main_clean`, `Main.main_explicit`), of the unconditional and θ-free variance bounds and of the concentration bounds `theoremConc`, `theoremConc2` are in `Misc/` (`../../Misc/README.md`): the log-free results are asymptotically better. The second-order mean
(Theorem 4) and the rate notes behind it are in the leaf library `EntropyRates`
(`../EntropyRates/README.md`), which imports this one; its Theorem 3 and 3′ proofs are in `Misc/`. Everything generic (Haar twirls,
Harish-Chandra's formula, the coupling bound for variances on `U(d)`, matrix analysis, i.i.d. chains, scalar analysis) is in the core; this
library keeps the walk, the one-step pivot algebra, the comparison with the limit profile, the variance towers and, in `Tools/`, the
analysis that serves only this paper (the exponential kernel, determinant floor, Chebyshev split, Schur test, ...; full list in the section "Tools" below).

`Main.main_explicit` and `Main.main_clean` (`Misc/ExactEntropy/Main.lean`) have **no classical hypotheses**: Harish-Chandra's formula is the core theorem
`Rqc.HC.harishChandra` and the degree-four spherical values (AX5) are the theorem `OneStep.zeta4Facts`. Section names
below (`§0 Setting … §7 Assembly`) follow the section structure of the paper; the source notes cited by name in module docstrings
are not in this repository.

## Main results

All are stated in terms of Mathlib only, in the Statement files below (namespace `ExactEntropyStatement`). Proofs that are not in this folder are marked by their path: `theorem4` is proved in `EntropyRates` (`#print axioms` of it needs `import EntropyRates`), the other results marked `Misc/` are in `Misc/` (module prefix `Misc.`; their `#print axioms` lines are in `MiscAudit.lean`).

| Result | Statement file | Proof |
|---|---|---|
| `theorem1` — `\|E S_t − (log d − D(τ))\| ≤ \|p₃\|/p₂ + 3.4 ε² + (1+τ)³ log d / d` | `Misc/ExactEntropy/Statement.lean` | `Misc/ExactEntropy/Proof.lean` (from `Main.main_clean`, `DClosedForm.D_eq`) |
| `theorem2` — explicit form, with the `τ ≤ d/8` simplification `RHSsimple` | `Misc/ExactEntropy/Statement.lean` | `Misc/ExactEntropy/Proof.lean` (from `Main.main_explicit`) |
| `theorem3`, `theorem3'`, `theorem4` — second order: exact `g(τ)/d²` coefficient and `(p₃/p₂) φ(τ)` term; explicit remainder for `τ ≤ d/8` (3′); all `τ` (4) | `theorem4`: `Statement.lean`; `theorem3`, `theorem3'`: `Misc/ExactEntropy/Statement.lean` | `theorem4`: **`EntropyRates/Proof.lean`**; `theorem3`, `theorem3'`: `Misc/EntropyRates/Theorem3Proof.lean` |
| `theoremMeanAllTau` — mean for all `τ`, log-free offset `betaOd` | `MeanAllTauStatement.lean` | `MeanAllTauProof.lean` (`LogFree/`) |
| `theoremVar1`, `theoremVar2` — variance, conditional on `PoincareU'` | `Misc/ExactEntropy/VarianceConditionalStatement.lean` | `Misc/ExactEntropy/VarianceConditionalProof.lean` (`Misc/ExactEntropy/Variance/`) |
| `theoremVar1_final`, `theoremVar2_final` — the same without the hypothesis | `Misc/ExactEntropy/VarianceUnconditionalStatement.lean` | `Misc/ExactEntropy/VarianceUnconditionalProof.lean`, `Misc/ExactEntropy/PoincareBridge.lean` |
| `theoremVar2'_final` — θ-free variance bound | `Misc/ExactEntropy/VarianceThetaFreeStatement.lean` | `Misc/ExactEntropy/VarianceThetaFreeProof.lean` (`ThetaFree/`) |
| `theoremVar3_final` — log-free variance bound | `VarianceLogFreeStatement.lean` | `VarianceLogFreeProof.lean` (`LogFree/`) |
| `theoremConc`, `theoremConc2` — `P(\|S_t − (log d − D(τ))\| ≥ x) ≤ V/(x−β)²` with the moment and the θ-free variance bound (they need Theorem 4) | `Misc/ExactEntropy/ConcStatement.lean`, `Misc/ExactEntropy/ConcThetaFreeStatement.lean` | `Misc/EntropyRates/ConcProof.lean`, `Misc/EntropyRates/ConcThetaFreeProof.lean` |
| `theoremConc3` — the same with the log-free variance bound | `ConcLogFreeStatement.lean` | `ConcLogFreeProof.lean` |
| `theorem1Lim` — `S_{t_n} − (log d_n − D(τ_n)) → 0` in probability if `d_n → ∞`, `ε_n → 0`, `τ_n/d_n → 0` | `Theorem1LimStatement.lean` | `Theorem1Lim.lean` |

`ExactEntropyStatement.poincareU'` (`Misc/ExactEntropy/PoincareBridge.lean`) proves the Statement-side hypothesis `PoincareU'` from the
theorem `Rqc.poincareU` (`Misc/RqcLean/Haar/Poincare/Main.lean`); `PoincareU'_iff : PoincareU' d ↔ Rqc.PoincareU d` is `Iff.rfl` (`Misc/ExactEntropy/VarianceConditionalProof.lean`).
On the process: `Main.main_clean`, `Main.main_explicit`, `Main.main_explicit_full` (`Misc/ExactEntropy/Main.lean`; Theorem 1 and Theorem 2 with the
`O(1/d)` error term) and `Main.main_clean_all` (`Misc/ExactEntropy/MainCleanAll.lean`; Theorem 1 for all `τ`). The second-order assemblies
`Main.main_eps4`, `Main.main_eps4_envelope` are in `EntropyRates`; `Main.main_eps2`, `Main.main_eps2_envelope`, `Main.fluct_eps2` in `Misc/EntropyRates/FifthPowerRemainder.lean`.

## Dependencies: the spine and the leaf

- **Spine.** `theorem1Lim → theoremConc3 → {theoremMeanAllTau, theoremVar3_final}`. Its import closure (`Theorem1Lim.lean`) is 135 modules (65 here, 70 in the core). It uses `Walk/`, `Fluct/` (3 of 4; not `EntropyBounds`), `OneStep/` (7 of 8; not `Pivots`),
  the `Tools/` files, `Variance/`, `ThetaFree/`, all of `LogFree/`, and the bridge
  `Bridge.lean`, which holds the Statement-to-library lemmas (`pathMeasure_eq`, `S_eq`, `isUnit_det_of_ε_lt_one`, …).
- **Not on the spine, still here:** `OneStep/Pivots`, `Fluct/EntropyBounds` and `Analysis/DBounds`, which the rate notes in `EntropyRates` and the proofs in `Misc/` use.
- **Moved to `Misc/ExactEntropy/`:** the proofs of Theorems 1 and 2 (`Proof`, `Main`, `MainCleanAll`), the conditional, unconditional and θ-free variance proofs with the
  unconditional and θ-free Statement files and `PoincareBridge`, the Statement files `ConcStatement` and `ConcThetaFreeStatement`, and the helper modules of the `log²` and moment variance bounds
  (`Misc/ExactEntropy/Variance/`, `Misc/ExactEntropy/ThetaFree/VarianceBound`). Nothing here imports them; none of them reaches `EntropyRates`.
- **Leaf.** The rate notes, the closed-form profiles and `Proof.lean` of Theorem 4 (37 files) are the library
  `EntropyRates`, which imports `ExactEntropy` and the core; nothing in `ExactEntropy` imports it. The modules that both sides need are here:
  `OneStep/Pivots` (the pivots `π_m(I + C̃)`), `Fluct/EntropyBounds`, `Analysis/DBounds`; the label identities behind the split are the core module `RqcLean/Spectral/PartitionPivots`.
- Generations of variance bounds: the `log²` and moment bounds (all in `Misc/`), the θ-free bound (`ThetaFree/`; the final assembly is in `Misc/`), the log-free bound
  (`LogFree/`). `theoremVar3_final` calls helper lemmas of the earlier generations but none of their theorems; see `../../INVENTORY.md`
  for open follow-up work.

## Statement (read this first)
- `Statement.lean` — **imports only Mathlib.** Self-contained definitions of the process, entropy, scalars and `D(τ)` in the closed
  form `γ + log τ + E₁(τ) − 1 + (1 − e^{−τ})/τ`, and the proposition `Theorem4`
  (no hypotheses beyond the scalar ones displayed there). `Theorem1`, `Theorem2`, `Theorem3`, `Theorem3'` are in `Misc/ExactEntropy/Statement.lean`.
- The other five Statement files in this folder (`ConcLogFreeStatement.lean`, `MeanAllTauStatement.lean`, `Theorem1LimStatement.lean`,
  `Variance{Conditional,LogFree}Statement.lean`) import only `Statement.lean` and one another; they are the audit surface for the table above. `VarianceConditionalStatement.lean` here only defines the variance `VarS`; the conditional bounds are stated in the file of the same name in `Misc/ExactEntropy/`, which also has `Conc{,ThetaFree}Statement.lean` and `Variance{Unconditional,ThetaFree}Statement.lean`.
- `Bridge.lean` — the Statement ↔ library bridging lemmas (`pathMeasure_eq`, `S_eq`, `D_eq`, `ε_eq`, `κ_eq`,
  `isUnit_det_of_ε_lt_one`, `continuous_S`, `VarS_eq`, `haar_eq`, …; `rfl` except `W`, eigenvalue proof-irrelevance, and `D`).
- `Misc/ExactEntropy/Proof.lean` — `ExactEntropyStatement.theorem1`, `theorem2` (`theorem4` is in `EntropyRates/Proof.lean`, `theorem3`, `theorem3'` in `Misc/EntropyRates/Theorem3Proof.lean`).
- `Analysis/DClosedForm.lean` — `D_eq`: the integral definition `EulerMaclaurin.D` equals the closed form (via Γ'(1) = −γ).
  `Analysis/DBounds.lean` — elementary bounds on `D(τ)` (`DBounds.D_nonneg`, `D_le_log`).

## §1′ Harish-Chandra's formula (core: `RqcLean/Spectral/HarishChandra/`)
In the core: `Rqc.HC.harishChandra : ∀ d, Rqc.Spectral.HarishChandra d` is proved by induction on `d` through the
first pivot (Gelfand–Tsetlin / Dixon–Anderson) in `RqcLean/Spectral/HarishChandra/{BoxIntegral,Secular,Peel,Assembly}.lean`, with the
Schur-complement pivots in `RqcLean/Matrix/Pivots/Cholesky.lean` and the Dirichlet law of a Haar row in `RqcLean/Haar/RowDirichlet.lean`.
The statement `Rqc.Spectral.HarishChandra d` is declared in `RqcLean/Spectral/Psi.lean`; its consequences (`Rqc.Spectral.master`, the
degree-two and degree-four expansions) are in `RqcLean/Spectral/Master.lean`, which rests on the Pieri rule of `RqcLean/Spectral/Pieri.lean`, and take no `HarishChandra` argument. Here:
- `Tools/ConfluentWeights.lean` — the node-shift weights `cOne`, `Rfac` near `n = 1` and their derivatives (`Spherical.cm_succ_hasDerivAt`, …).
- `OneStep/Zeta4.lean` — the structure `Zeta4Facts d` (AX5: the five `ζ_μ`, `μ ⊢ 4`).
- `OneStep/Zeta4Proof.lean` — `zeta4Facts : ∀ d, Zeta4Facts d` by Pieri/Murnaghan–Nakayama node shifts.

## §0 Setting and main results (`sec:setting`)
- `Setting.lean` — the step matrix `A = B†B` (`stepMat`), `c = spec(A) − 1` (`stepC`), and its scalars. The scalars
  `p, ε, κ` are `Rqc.PowerSums.{p, ε, κ}` (`RqcLean/Spectral/PowerSums.lean`; `|c_i| ≤ ε`, `p₂ ≤ dε²`, `|p₃| ≤ εp₂`, `|p₄| ≤ ε²p₂`;
  `κ ≤ d²/(d²−1) ε²` is the core `Rqc.PowerSums.κ_le_sq_div`, with `κ_le_four_thirds` and `κ_le_two`; the numerical bound `κ ≤ 1.004 ε²` for `d ≥ 16` is `PowerSums.κ_le_eps` in `Tools/PowerSumBounds.lean`, a case of `κ_le_mul`); the
  labels `δ + n eₘ`, `δ + μ` are `Rqc.emLabel`, `Rqc.partLabel` (`RqcLean/Spectral/Labels.lean`).
- `CleanFromExplicit.lean` — `RHS`, `RHSp`, `cPivot`, `abs_δD_le`, `K_le`, `analytic_terms`, `clean_pivot` (Theorem 1 from Theorem 2; used in §7; `δD` and `K` are `EulerMaclaurin.δD`, `EulerMaclaurin.K`).

## §1 Spectral functions and pivots (`sec:spectral`)
All in the core: alternants and `master_pointwise` (`RqcLean/Spectral/Alternant.lean`), spectral sums and their continuity
(`RqcLean/Matrix/Eigenvalues/SpectralSum.lean`), `ψ` as a pivot transform (`RqcLean/Spectral/Psi.lean`), `Rqc.Spectral.master` (`RqcLean/Spectral/Master.lean`), the pivots
`schurPivot`, `topLeft`, `colAbove` (`RqcLean/Matrix/Pivots/SchurPivot.lean`), the character formula `p₂² = Σ_μ χ_μ s_μ`
(`RqcLean/Spectral/CharFormula.lean`), the Pieri rule for power sums with an arbitrary base label (`Rqc.Spectral.pieri`, `RqcLean/Spectral/Pieri.lean`), the labels of the partitions `(2)`, `(1,1)` shifted at one node (`RqcLean/Spectral/PartitionPivots.lean`), Haar measure and twirls (`RqcLean/Haar/*`),
and the process `X_t = B† U_t† X_{t−1} U_t B` with its trace moments (`RqcLean/Channel/HaarStep.lean`, namespace `Rqc.HaarStep`: `step`, `Ex`, `zetaP`, `var_Z`, …; `Ex` is `Rqc.Chain.markovOpPow haarU (step B)`; the files here `open Rqc` and write `HaarStep.step`); nothing of this section is in this library.

## §2 The process as a random walk (`sec:walk`)
- `Walk/Process.lean` — the walk `W_t = U_t B ⋯ U_1 B`, `X_t = W_t†W_t`, path measure `Walk.P t`.
- `Walk/Chain.lean` — `Walk.X` is the `Rqc.Chain` of the step `B`, newest gate first (`X_cons`, `X_eq_chain`, `integral_X_eq_chain`).
  The same file proves the general newest-first lemmas (`Chain.eq_chain_comp_rev`, `Chain.integral_eq_chain`, `Chain.ChainIntegrable.of_continuous_process`).
- `Tools/IncrementTraces.lean` — the real traces `reTrCp`, `reTrCpCp`, `reTrCpSq` of `C′ = U C U†` and their Haar means (from the core degree-1/2 twirls).
- `Walk/GramSchmidt.lean` — Theorem mult via the Gram–Schmidt (Iwasawa) walk (pivots, QR and the peeling step `pivotTransform_peel` are in
  `RqcLean/Matrix/Pivots/Cholesky.lean`).
- `Walk/Moments.lean` — exact moments `E Z`, `E Z²`, `E m̂₂`, `E m̂₂²` (`Em2sq_exact`), `E D̂` (`cor:moments`, `cor:ED`, `lem:det`),
  `E_altRatio_trace_rpow` (`E[altRatio α (X_t) · tr X_tⁿ]` for an arbitrary base label `α`, from the core `Rqc.Spectral.pieri`) and its case `E_trace_rpow`, and the label and `E`-derivatives (`hasDerivAt_E_mul_trace_rpow` for any bounded measurable weight of the path, `hasDerivAt_E_trace_pow_mul_trace_rpow` for the weights `(tr X_t)^j` at `n = 1`; short corollaries of the core lemmas `Rqc.hasDerivAt_integral_mul_rpow` (`Analysis/MellinDeriv`; label derivatives) and `Rqc.hasDerivAt_integral_mul_specSum_rpow` (`RqcLean/Matrix/Eigenvalues/SpectralSumDeriv`; `E`-derivatives)).

## §3 One step (`sec:onestep`)
The Haar moments of degree ≤ 3 are `Rqc.Cubic.*` (`RqcLean/Haar/Twirl3.lean`) and `Rqc.DiagMoments.*` (`RqcLean/Haar/DiagMoments.lean`).
- `OneStep/PivotAlgebra.lean` — deterministic algebra of the pivot of `U diag(1+c) U†` (Lemma `schur`).
- `OneStep/PivotRel.lean` — Proposition `relnew` (per-step eigenvalue via the pivot formula), `ρmP`.
- `OneStep/PivotM1.lean` — the label `m = 1` (`m1P_rel`, `ρ₁P`, `ρ₁P_term`).
- `OneStep/Rel.lean` — `prop:rel` and `lem:m1` on the concrete process.
- `OneStep/Pivots.lean` — the pivots `π_m(I + C̃)` of `V diag(y_A) V†` (`OneStep.piv`, `piv_one`, `continuous_piv`, `diag_stepEig`, `cj_stepEig`; shared by `Misc/ExactEntropy/OneStep/Zeta3`, `Misc/ExactEntropy/Variance/Moments` and the rate notes in `EntropyRates`).
- `Misc/ExactEntropy/OneStep/Zeta3.lean` — the degree-three partition values `ζ₍₃₎, ζ₍₂,₁₎, ζ₍₁³₎` of the step operator, their pivot-integral forms and closed forms (`OneStep.zeta3_val`, ...); used by `Misc/ExactEntropy/Variance/Moments`.

## §4 The profile `EDEM(τ,d)` and its limit (`sec:brownian`)
- `EulerMaclaurin.lean` — `EDEM`, `D(τ)`, `δD`, `K(τ)` (the one definition of `δD` and `K`; `CleanFromExplicit` states its bounds for them, and `Misc/ExactEntropy/Proof.lean` bridges them to the copies in `Misc/ExactEntropy/Statement.lean` by `δD_eq`, `K_eq`), and the identity
  `EDEM − D − δD/d² = EDgap + phiRem` with `∂EDgap/∂τ = phiRem` (`EDEM_sub_eq`, `hasDerivAt_EDgap`, `EDgap'_eq`).
- `EulerMaclaurinJ.lean` — `Jt`, `Ktilde` (`K̃ ≤ K`), `EDbound_tilde` (error `K̃(τ)/d⁴`; used by `LogFree/MeanAllTau.lean` and by `EntropyRates/AllTau`) and its corollary `EDbound` (error `K(τ)/d⁴`).
- The paper's Brownian model, whose mean is `EDEM(τ,d)`, is not formalised; `EDEM` is defined by its formula.

## §5 Mean channel: `E D̂_t` against `EDEM(τ,d)` (`sec:mean`)
- `MeanChannel.lean` — Lemma mean (multiplicative form), analytic core (scalar lemmas in `RqcLean/Analysis/{ExpLog,Sums}.lean`).
- `MeanChannel/Process.lean` — `prop:mean-vs-D`, `cor:meansimple` on the process (`MeanChannel.mean_vs_D`).

## §6 Fluctuation channel (`sec:fluct`)
The determinant floor, log-ratio bound and Chebyshev split are in `Tools/` (`DetFloor.lean`: `DetFloor.*`, `LogRatioBound.*`;
`ChebSplit.lean`: `ChebSplit.*`, including `fluct`); they use the log-Taylor bounds `Rqc.abs_log_one_add_sub_le_sq`,
`Rqc.log_one_add_ge_cubic` (`RqcLean/Analysis/LogTaylor.lean`).
- `EntropyIdentity.lean` — `S = log d + log Z − D̂/Z` (`thm:entropy`), `|D̂|` bounds (generic pieces in `RqcLean/Analysis/Entropy.lean`).
- `Fluct/EntropyBounds.lean` — `0 ≤ S_t ≤ log d` (`EntropyBounds.S_nonneg`, `S_le_log`, and the integrated forms).
- `VarZBound.lean` — `Var Z ≤ τ²/(2d²) e^{τ/d}` (Corollary VarZ).
- `OneStep/Em2SqAlg.lean` — Lemma m2 Steps 1–3 (real algebra for `E m̂₂² ≤ ℳ`).
- `FluctSimple.lean` — `Vb`, `Mb`, `LA`, `Phifl_simple` (Corollary Phiflsimple).
- `Fluct/Scalar.lean` — scalar glue (one namespace, `Fluct`): `Fluct.geom_le_arith`, `Fluct.Λ0_le`, `Fluct.V_le_Vb`, `Fluct.zeta_nonneg_of_close`.
- `Fluct/Process.lean` — the fluctuation channel on the process (`Fluct.core`, `Fluct.core_simple`, `Em2sq_le_process`).
- `Fluct/VarZ.lean` — `Fluct.intZsq_le`: `E (Z_t − 1)² ≤ Vb`.

## §7 Assembly (`sec:assembly`)
- `Misc/ExactEntropy/Main.lean` — **Theorem 2** `Main.main_explicit` and **Theorem 1** `Main.main_clean` (assembled from the modules of this folder).
- `Misc/ExactEntropy/MainCleanAll.lean` — `Main.main_clean_all`, Theorem 1 for all `τ` (from `Main.main_clean`, `Fluct/EntropyBounds` and `Analysis/DBounds`); used by `Misc/ExactEntropy/Proof.lean`.
- `Tools/FracLe.lean` — `Main.Main_frac_le`: `η/(1−η) ≤ η + 1.1 η²` for `η ≤ 1/11` (used by `EntropyRates/AllTau/Main.lean` and `LogFree/MeanAllTau.lean`).

## Tools (`Tools/`)
Eight files, 1.5k lines; each serves one argument of this library (`RqcLean/*` has the generic
parts). They import only Mathlib and the core, so they could move again; the namespaces are the file names unless noted (`IncrementTraces` declares its names in the root namespace).
`Tools/DiagMomentClosedForms.lean`, used by the rate notes only, is `EntropyRates/Tools/DiagMomentClosedForms.lean`.
- `Tools/EulerMaclaurinKernel.lean` (namespace `EulerMaclaurin`) — the exponential kernel `g(τ,u)`, `H`, `Φ`, `Γ`, `φ` and the bound
  `phi_tail` on `φ(x) − 1 − x/2 − x²/12` (used by `EulerMaclaurin`, `EulerMaclaurinJ`, `Walk/Moments`, `Analysis/DClosedForm`, `Analysis/DBounds` and the rate notes), and the
  harmonic-number bounds for `H` (wrappers `H_le_one_add_log`, `H_mono`, `H_add_le`, `sum_inv_add` of the core module
  `RqcLean/Analysis/Harmonic.lean`, and the elementary values `H_one`, `H_two`, `H_three`; used by `EntropyRates/Covariance/CovCompScalar`, `Covariance/Master1`; `Covariance/CovB` and `FirstOrderTerm/Sums` use the core lemmas directly).
- `Tools/PowerSumBounds.lean` (namespace `PowerSums`) — `κ_le_eps`: `κ ≤ 1.004 ε²` for `d ≥ 16` (a short case of the core `Rqc.PowerSums.κ_le_mul`; used by `Main`, `MeanChannel/Process`, `LogFree/MeanAllTau` and the rate notes).
- `Tools/ConfluentWeights.lean` (namespace `Spherical`) — the node-shift weights `cOne`, `Rfac` near `n = 1` and their derivatives
  (used by `Walk/Moments`, `EntropyRates/Covariance/Master1`).
- `Tools/DetFloor.lean` — `DetFloor.*` (determinant floor) and `LogRatioBound.*` (used by `Fluct/Scalar`, `Fluct/Process`).
- `Tools/ChebSplit.lean` — `ChebSplit.*`, the Chebyshev split of the fluctuation channel, including `fluct` (used by `Fluct/Process`).
- `Tools/IncrementTraces.lean` — the real traces `reTrCp`, `reTrCpCp`, `reTrCpSq` of `C′ = U C U†` and their Haar means (used by
  `ThetaFree/IncrTwirl`, `LogFree/StepM3`, `LogFree/HalfMoment`).
- `Tools/PivotPerturbation.lean` — the pivot of `1 + C` for a small Hermitian `C`: invertibility of `1 + C'`, the remainder bound
  `0 ≤ b†C'²(1+C')⁻¹b ≤ |C'b|²/(1−ε)` and the Schur-complement identity (used by `OneStep/PivotAlgebra.lean`).

## Variance of `S_t`

Three generations, each stated in its own Statement file (see the table above). The Poincaré inequality on `U(d)` with constant `2/d`
is `Rqc.poincareU` (`Misc/RqcLean/Haar/Poincare/`, no hypotheses). Only the first generation uses it, and its proofs are in `Misc/` too; the other two use
the coupling bound `Rqc.Poincare.var_le_of_pathGrad` of the core (`RqcLean/Haar/Poincare/Coupling`), for functions with an explicit gradient.
`Variance/` here holds what all three share: `Telescope` (the walk is an `Rqc.Chain`; one `Variance.var_telescope`), `Spectral`, `Klein2`, `Pointwise`
(pointwise bounds on the entropy gradient) and `SpectralWindows` (observables that are regular on spectral windows, along the walk; set-up of the per-step bounds).
- **Conditional on a Poincaré hypothesis: the `log²` and moment bounds** (`Misc/ExactEntropy/Variance/`, `Misc/ExactEntropy/VarianceConditionalStatement.lean`, `Misc/ExactEntropy/VarianceConditionalProof.lean`): `AffSq`, `LipschitzStep`
  (one-step Loewner comparison), `UpperGrad` (upper gradient of `u ↦ P^s S (step B u Y)`), `ExpectedGradient` (`Var S_t ≤ 8tε²/((1−ε)²d) · E G(X_t)`),
  `LogSqBound` (`Var S_t ≤ 35 t ε² log² d / d`; the Statement files in `Misc/` have the constant 138); `Misc/ExactEntropy/Variance/{MomentBound, Moments, MomentsScalar}` and `Misc/ExactEntropy/VarianceUnconditionalProof.lean` (which removes the Poincaré hypothesis
  using `Misc/ExactEntropy/PoincareBridge.lean`). `TheoremVar1Final` is the only bound valid for `d ≥ 2` without trace normalisation.
- **θ-free** (`ThetaFree/`, `Misc/ExactEntropy/VarianceThetaFreeStatement.lean`, `Misc/ExactEntropy/VarianceThetaFreeProof.lean`): `Gradient` (the pushed state along
  the later gates), `IncrTwirl`, `Increment` (the entropy change under one step, split into a linear part and a rest; the logarithm term is bounded by `logterm_hs_le`),
  `EntropyPath` (the variance of the rest over one Haar gate, `var_remS_le`, from its gradient along `U exp(iθK)`),
  `StepVar` (one martingale step: the bound for fixed later gates, `var_frame_le`, averaged over them), `Scalar`, `Assembly`, and `Misc/ExactEntropy/ThetaFree/VarianceBound` (the moment inputs and the main theorem `var_S_thetaFree`; it uses
  `Misc/ExactEntropy/Variance/MomentBound`).
- **Log-free** (`LogFree/`, `VarianceLogFreeStatement.lean`, `VarianceLogFreeProof.lean`): `Scalar`, `Renyi` (Rényi sandwich, pointwise bound on `dG`),
  `Normalised`, `StepTools` (one step of the walk and its iteration), `StepM3` (normalised moments `m̃₃`, `m̃₂` along the walk), `HalfMoment` (`E tr X_t^{1/2}` from the exact formula
  `Walk.E_trace_rpow`, and `E Z⁻²`), `Moments`
  (`E[d G(ρ_t)] ≤ Γ(τ) = 48 (1+τ) e^{6.65 τ/d}`), `VarianceBound` (the variance bound `var_S_logFree`), `MeanIdentity`, `MeanAllTau` (the mean for all `τ`).
  `TheoremVar2'Final` (θ-free) is better for `τ ≲ 14`, `TheoremVar3Final` (log-free) beyond; they are incomparable.
- **Concentration** (`ConcLogFreeProof.lean` here; `Misc/EntropyRates/ConcProof.lean`, `Misc/EntropyRates/ConcThetaFreeProof.lean`): Chebyshev's inequality with the three variance bounds, through the core's
  `Rqc.tail_le_of_mean_var`. `Theorem1Lim.lean` derives the qualitative statement from `theoremConc3`.

## Second-order rates

Not here: the rate notes (`EntropyRates/{Covariance, Coefficient, FirstOrderTerm, AllTau}/`), the closed-form profiles `φ(τ)`, `g(τ)` (`EntropyRates/Profiles/`) and the proofs of
Theorem 4 are described in `../EntropyRates/README.md` (Theorems 3 and 3′: `Misc/EntropyRates/Theorem3Proof.lean`).

# `ExactEntropy` — layout of the proof of Theorems 1, 2 and 3

The root `ExactEntropy.lean` imports the proof path below. An earlier AX1/AX3/`Model`-based route was
superseded by this one and is archived outside the library, in `archive/lean_legacy/` of the repository
(last built at git tag `pre-cleanup`); nothing in `ExactEntropy.lean` depends on it.
`Main.main_explicit`/`Main.main_clean` have **no classical hypotheses**: Harish-Chandra's
formula is the theorem `Rqc.HC.harishChandra` (§1′ below) and AX5 is the theorem `CChannel.zeta4Facts`. Sections refer to the blueprint (`blueprint/src/content.tex`, §0 = Setting … §7 = Assembly).

## Main results

- `ExactEntropyStatement.theorem1`, `theorem2`, `theorem3` (`Statement.lean`/`Proof.lean`) — the three
  self-contained theorems, stated in terms of Mathlib only.
- `Main.main_clean`, `Main.main_explicit`, `Main.main_explicit_full` (`Main.lean`) — Theorem 1/Theorem 2
  on the process, with the `O(1/d)` error term.
- `Rate3.Main.main_eps2`, `main_eps2_envelope`, `Rate3.Main.fluct_eps2` (`Rate3/Main.lean`) — the sharpened
  rate with the exact `1/d²` coefficient and its first-order (`q, ε²`) correction.

## Statement (read this first)
- `Statement.lean` — **imports only Mathlib.** Self-contained definitions of the process, entropy, scalars, `D(τ)` in the
  closed form `γ + log τ + E₁(τ) − 1 + (1 − e^{−τ})/τ`; Theorem 1 as the proposition `ExactEntropyStatement.Theorem1`
  (no hypotheses beyond the scalar ones displayed there).
- `Bridge.lean` — the Statement ↔ library bridging lemmas (`pathMeasure_eq`, `S_eq`, `D_eq`, `ε_eq`, `κ_eq`, `isUnit_det_of_ε_lt_one`,
  `continuous_S`, `VarS_eq`, ...; `rfl` except `W`, eigenvalue proof-irrelevance, and `D`); imports no rate note, so the
  spine (`Theorem1Lim`, `ConcProof3`, `MeanAllTauProof`, `VarianceFinal3`) does not either.
- `Proof.lean` — `ExactEntropyStatement.theorem1 : Theorem1`, from `Main.main_clean` and `DClosedForm.D_eq` (and theorems 2, 3, 3', 4).
- `Analysis/DClosedForm.lean` — `D_eq`: the integral definition `EulerMaclaurin.D` equals the closed form (via Γ'(1) = −γ).

## §1′ Harish-Chandra's formula (now `RqcLean/Spectral/HarishChandra/`, proves `Rqc.Spectral.HarishChandra d` for all d)
Induction on d through the first pivot (Gelfand–Tsetlin / Dixon–Anderson). Plan: archive/formalisation/hc_plan.md.
- `HC/Peel.lean` — moved to `RqcLean/Matrix/Cholesky.lean` (block lemmas, namespace `Rqc.HC`) and
  `RqcLean/Spectral/HarishChandra/Peel.lean` (`psi_peel`). Schur complement `schurC`; pivots of M = (M₀₀, pivots of schurC M); `schurC_inv`; peeling
  `psi_peel`: ψ_α(X) = E_V[π₀^{s₀} ψ_{α∘succ}(schurC(VXV†))] (Haar invariance under diag(1, U′)).
- `HC/DirichletRow.lean` — moved to `RqcLean/Haar/RowDirichlet.lean`: `map_rowNormSq_haar`: (|V₀ᵢ|²)ᵢ is uniform on the simplex (orbit lemma + complex Gaussian +
  normalised exponentials).
- `HC/Secular.lean` — moved to `RqcLean/Spectral/HarishChandra/Secular.lean`: weight map `phiW` (box ∏(z_{j+1}, z_j) → simplex), Lagrange identities, injectivity, Jacobian
  `vdmP ν / vdmP z`, change of variables `lintegral_rowNormSq_haar_box`; spectrum of the compression
  (`charpoly_compression`, `exists_unitary_compression`).
- `HC/BoxIntegral.lean` — moved to `RqcLean/Spectral/HarishChandra/BoxIntegral.lean`: ∫_box det[f_l(ν_j)] = det[∫ f_l], telescoping to a (k+1)×(k+1) alternant, power case.
- `HC/Assembly.lean` — moved to `RqcLean/Spectral/HarishChandra/Assembly.lean`: `Rqc.HC.harishChandra : ∀ d, Rqc.Spectral.HarishChandra d`.
- `CChannel/Zeta4Proof.lean` — `zeta4Facts : ∀ d, Zeta4Facts d` (AX5) by Pieri/Murnaghan–Nakayama node shifts.

## §0 Setting and main results (`sec:setting`)
- `Setting.lean` — the step matrix `A = B†B` (`stepMat`), `c = spec(A) − 1` (`stepC`), and its scalars.
- `CChannel/Basic.lean` — moved to `RqcLean/Spectral/Labels.lean` (`Rqc.emLabel`, `Rqc.partLabel`) and `RqcLean/Spectral/PowerSums.lean`
  (`Rqc.PowerSums.{p, ε, κ}`; `|c_i| ≤ ε`, `p₂ ≤ dε²`, `|p₃| ≤ εp₂`, `|p₄| ≤ ε²p₂`).
- `CleanFromExplicit.lean` — `RHS`, `RHSp`, `cPivot`, `analytic_terms`, `clean_pivot` (Theorem 1 from Theorem 2; used in §7).

## §1 Spectral functions and pivots (`sec:spectral`)
- `Spectral/Alternant.lean` — moved to `RqcLean/Spectral/Alternant.lean`: alternants, `vand`, `staircase`, `shift`, alternant form of `psi`, `node_shift`, `master_pointwise`, Lagrange form, `cm`/`cOne`/`Rfac` (namespace `Rqc.Spherical`).
- `Spectral/Continuity.lean` — moved to `RqcLean/Matrix/SpecSum.lean` (`Rqc.specSum`, `Rqc.specIn`, continuity of spectral sums `Σ f(λ_i(X))`).
- `Spectral/Psi.lean` — moved to `RqcLean/Spectral/Psi.lean`: `ψ` as a pivot transform, `Rqc.Spectral.HarishChandra`, `psi` bounds/derivatives, `Rqc.Spectral.master`.
- `CChannel/PivotFacts.lean` — removed: `schurPivot`, `topLeft`, `colAbove` are in `RqcLean/Matrix/Pivot.lean` (`Rqc.*`); the `PivotFacts`
  hypothesis structure and its dead consumers were deleted.
- `CChannel/CharFormula22.lean` — moved to `RqcLean/Spectral/CharFormula.lean` (`Rqc.CharFormula.*`): `p₂² = Σ_μ χ_μ s_μ` (`charformula22`), Weyl dimensions `n_μ`.
- `HaarTwirl.lean` — Haar measure on `U(d)`, degree-one/two twirling.

## §2 The process as a random walk (`sec:walk`)
- `Walk/Process.lean` — the walk `W_t = U_t B ⋯ U_1 B`, `X_t = W_t†W_t`, path measure `Walk.P t`.
- `Walk/GramSchmidt.lean` — Theorem mult via the Gram–Schmidt (Iwasawa) walk (pivots, QR and the peeling step `gs_peel` are in `RqcLean/Matrix/Cholesky.lean`).
- `Walk/Moments.lean` — exact moments `E Z`, `E Z²`, `E m̂₂`, `E m̂₂²` (`Em2sq_exact`), `E D̂` (`cor:moments`, `cor:ED`, `lem:det`).
- `Analysis/DiffUnderIntegral.lean` — domination bounds `|y^x log y|`, `|y^x|` for differentiating under `E` at `n = 1`.

## §3 One step (`sec:onestep`)
- `HaarCubic.lean` — moved to `RqcLean/Haar/Twirl3.lean` (namespace `Rqc.Cubic`): Haar moments of degree ≤ 3 (`E_diag`, `E_diag_sq`,
  `E_diag_cube`, `E_bCb`).
- `CChannel/PivotAlgebra.lean` — deterministic algebra of the pivot of `U diag(1+c) U†` (Lemma `schur`; the generic part is in `RqcLean/Matrix/Pivot.lean`).
- `CChannel/PivotRel.lean` — Proposition `relnew` (per-step eigenvalue via the pivot formula), `ρmP`.
- `CChannel/PivotM1.lean` — the label `m = 1` (`m1P_rel`, `ρ₁P`, `ρ₁P_term`).
- `OneStep/Rel.lean` — `prop:rel` and `lem:m1` on the concrete process.

## §4 The Brownian model (`sec:brownian`)
- `EulerMaclaurin.lean` — `EDEM`, `D(τ)`, `δD`, `K(τ)`, `EDbound`: Euler–Maclaurin expansion of `EDEM(τ, d)` (the tools are in `RqcLean/Analysis/EulerMaclaurin.lean`).
- `EulerMaclaurinJ.lean` — `Jt`, `Ktilde` (`K̃ ≤ K`) and `EDbound_tilde`, the sharper expansion used by `Od/MeanAllTau.lean` (formerly `Rate4/EulerMaclaurinJ.lean`).
- `Brownian/Model.lean` — the exactly solvable Brownian comparison (`ED_brownian`, `EDhatB`).

## §5 Mean channel = distance to the Brownian model (`sec:mean`)
- `MeanChannel.lean` — Lemma mean (multiplicative form), analytic core (scalar lemmas in `RqcLean/Analysis/{ExpLog,Sums}.lean`).
- `MeanVsD/Process.lean` — `prop:mean-vs-D`, `cor:meansimple` on the process (`MeanVsD.mean_vs_D`).

## §6 Fluctuation channel (`sec:fluct`)
- `EntropyIdentity.lean` — `S = log d + log Z − D̂/Z` (`thm:entropy`), `|D̂|` bounds (generic pieces in `RqcLean/Analysis/Entropy.lean`).
- `DetFloor.lean`, `LogRatioBound.lean`, `ChebSplit.lean`, `FluctAssembly.lean` — moved to `RqcLean/Analysis/LogTaylor.lean` (determinant floor `Rqc.DetFloor.*`, log-ratio bound `Rqc.LogRatioBound.*`, `Rqc.abs_r_le_sq`) and `RqcLean/Probability/ChebSplit.lean` (`Rqc.ChebSplit.*`, including `fluct`).
- `VarZBound.lean` — `Var Z ≤ τ²/(2d²) e^{τ/d}` (Corollary VarZ; the exponential inequalities it uses are in `RqcLean/Analysis/ExpLog.lean`).
- `CChannel/Em2SqAlg.lean` — Lemma m2 Steps 1–3 (real algebra for `E m̂₂² ≤ ℳ`).
- `CChannel/Zeta4.lean` — `Zeta4Facts` (AX5: the five `ζ_μ`, `μ ⊢ 4`).
- `FluctSimple.lean` — `Vb`, `Mb`, `LA`, `Phifl_simple` (Corollary Phiflsimple).
- `Fluct/Scalar.lean` — scalar glue: `Core.geom_le_arith`, `FluctGlue.Λ0_le`, `FluctGlue.V_le_Vb`, `CChannel.zeta_nonneg_of_close`.
- `Fluct/Process.lean` — the fluctuation channel on the process (`Fluct.core`, `Fluct.core_simple`, `Em2sq_le_process`).
- `Fluct/VarZ.lean` — `Fluct.intZsq_le`: `E (Z_t − 1)² ≤ Vb`.

## §7 Assembly (`sec:assembly`)
- `Main.lean` — **Theorem 2** `Main.main_explicit` and **Theorem 1** `Main.main_clean`.

## Rate notes: sharper rates for Theorem 1's error term

Three successive notes refine the `O(1/d)` error term of `Main.main_clean` to `O(1/d²)`, then compute
the `1/d²` coefficient exactly, then extend that coefficient to first order in `q, ε²`. Each note's
`Main.lean` assembles that note's theorem from the parts developed in its own directory; `main_coeff`,
`main_coeff_envelope` and `fluct_coeff` (the second-order `O(q + ε²)` route to rate note 2's coefficient)
were superseded by rate note 3's exact first-order term and removed, along with the sorried lemmas
(`Rate2.Comp2.abs_GA_le`/`abs_GB_le`/`abs_GC_le`/`comp2`/`compT`, `Rate2.Comp2Bulk.w2_le`/`w11_le`/
`zeta_pow_sub_le`/`abs_GD2_le`/`abs_GD11_le`, `Rate2.OneStep3.bulk2_theta`/`bulk11_theta`) that only that
route needed.

### `Rate/` — rate note 1 (`writeups/rate_note/rate_note.tex`): parts still supplying `Rate2`/`Rate3`

Rate note 1's own main theorem (the `d⁻²` rate, `main_rate`/`main_rate_envelope`) was superseded by rate
notes 2 and 3 and removed; this directory now keeps the lemmas those later notes still use.
- `Defs.lean` — scalar definitions of the rate note.
- `Master1.lean` — the master formula with base label `δ + e₁` (`lem:master1`, `lem:weights1`).
- `ExactCov.lean` — the covariance exactly (`prop:exactcov`) and the Brownian covariance (`def:covB`).
- `CovB.lean` — the Brownian covariance, closed form (`prop:covBclosed`) and the `σ` bound used by `Rate2.BrownExp`.
- `CovCompT.lean` — scalar lemmas (harmonic-number bounds, exponential bounds) for `CovComp.lean`.
- `CovComp.lean` — the covariance split `covComp_split` and the `Δ_I` bound, used by `Rate3.Boundary`/`Rate3.Regroup`.
- `Sphere4.lean` — moved to `RqcLean/Haar/RowDirichlet.lean` (`Rqc.HC.dirichlet_moment`) and `RqcLean/Haar/DiagMoments.lean`
  (`Rqc.DiagMoments.sphere_moment4`, `m4diag_eq`, `h4_bounds`): the degree-four sphere moment `h₄` via Dirichlet moments (`lem:diag4`).
- `Diag4.lean` — the fourth moment of a Haar diagonal functional (`lem:diag4`) is `Rqc.DiagMoments.diag4` in
  `RqcLean/Haar/DiagMoments.lean`; the file keeps `cb_le`.
- `ZStep.lean` — one step of `Z` (`lem:Zstep`).
- `HaarMoments.lean` — moved to `RqcLean/Haar/DiagMoments.lean` (`Rqc.DiagMoments.E_diag_mul_diag`, `E_g3_closed`, `E_k3_closed`,
  `E_l3_closed`, `E_u_colAbove`, `abs_g3_h3_le`): the degree ≤ 3 Haar moments used by Lemmas P1–P3.
- `OneStep2.lean` — one step, the values `E[π₁ π_mⁿ]` (Lemmas P1, P2, P3).
- `Zeta4Moment.lean` — the fourth moment of `ζ = Z − 1` (`lem:bihari`, `prop:zeta4`).
- `Decomp.lean` — the log-ratio bound `lem:LA2` (`abs_G_le`), used by `Rate2.Cubic`.
- `Main.lean` — `K_le_rate`, the `K(τ)` bound used by `Rate2.Main`.

### `Rate2/` — rate note 2 (`archive/formalisation/rate2_formal_plan.md`): the exact `d⁻²` coefficient `g(τ)`

Rate note 2's own main theorem was superseded by rate note 3 below and removed; this directory now
keeps the parts it still supplies (`T2_split`, the groups `GA`, `GB`, `GC`, `GD2`, `GD11`,
`pow_sub_exp_le`, `decomp2`, `mom_bound`, `varZ_VB`, `g_eq`, `ffun_eq`, `Rcoef_le`, …) to `Rate3`.
- `Defs.lean` — scalar definitions of rate note 2.
- `Master2.lean` — the master formula with base `p₁²` (`lem:master2`).
- `Weights2.lean` — the weights at `n = 1` (`lem:weights2`).
- `ExactT2.lean` — the exact `E[D̂ Z²]` (`prop:T2`) and its Brownian value (`def:brownian`).
- `Brown2.lean` — the Brownian closed forms (`prop:closed`).
- `ExpPoly.lean` — exponential polynomials vanishing to third order (Lemma 4.3).
- `O3Data.lean` — Lemma 4.4 data (term lists) and exact rational checks.
- `O3Ident.lean` — Lemma 4.4(i): the seven exponential-polynomial identities.
- `O3.lean` — Lemma 4.4: the seven third-order bounds.
- `BrownExp.lean` — the Brownian expansions, Corollary 4.5.
- `HaarMoments3.lean` — degree-three Haar moments in `Rate2` form are in `RqcLean/Haar/DiagMoments.lean` (`Rqc.DiagMoments.E_h3`,
  `E_k3`, `E_g3`, `E_l3`, `E_uw`, `E_offdiag`, `E_f3`, `E_k111`, `E_det3`); the file keeps `abs_deg3_le`.
- `OneStep3.lean` — one step: pivot forms, degree-three partition values, bulk labels (`bulk2`, `bulk11`).
- `Deriv3b.lean`, `Deriv3a.lean` — Haar integration and scalar-bound helpers for `Deriv3.lean` (Lemma 5.3).
- `Bulk.lean` — the Haar/pivot form of the bulk expansions (Lemma 5.2).
- `Deriv3.lean` — derivative values and the label `e₁ + 2e₂` (`lem:deriv`).
- `Comp2Bulk.lean` — group (D) bulk labels `GD2`, `GD11`.
- `Comp2.lean` — §6 comparison groups `GA`, `GB`, `GC`, `T2_split`, and Lemma 6.1 `pow_sub_exp_le`.
- `Cubic.lean` — §2 exact decomposition and moment errors: `decomp2`, `mom_bound`.
- `Main.lean` — §7 glue: `g_eq`, `ffun_eq`, `Rcoef_le`, `varZ_VB`.

### `Rate3/` — rate note 3 (`archive/formalisation/rate3_formal_plan.md`): exact `d⁻²` coefficient with first-order term (`Main.main_eps2`, `main_eps2_envelope`, `Main.fluct_eps2`)
- `Defs.lean` — scalar definitions of rate note 3.
- `Drift.lean` — the exact first-order drift (`lem:drift`).
- `Sums.lean` — the elementary sums and the `q`-part identity of §4.
- `Mean.lean` — the mean channel with its exact first-order term (`prop:mean`).
- `Regroup.lean` — the comparison quantities and the bulk regrouping (`lem:regroup`).
- `Brackets.lean` — the Brownian brackets, Lemma 5.2.
- `Theta.lean` — the ratio lemmas with the sharp constants of the table.
- `Bulk.lean` — the generic bulk comparison, Proposition 6.1.
- `BulkInst.lean` — the two bulk brackets, Corollary 6.2.
- `BulkInstScalar.lean` — pure-real helpers for `BulkInst.lean`.
- `Boundary.lean` — the boundary terms in `q(τ/d²)K + bε²` form.
- `Comparisons.lean` — the two comparisons `prop:cov`, `prop:dz2` (glue).
- `Main.lean` — §9 assembly: `Main.main_eps2`, `main_eps2_envelope`, `Main.fluct_eps2`.
- `BoundaryGAux.lean` — helpers for `BoundaryG.lean`.
- `BoundaryG.lean` — the boundary groups `G_A, G_B, G_C` in `q(τ/d²)K + bε²` form.

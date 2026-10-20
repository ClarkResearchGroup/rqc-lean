# rqc-lean inventory and consolidation plan

Written 2026-10-19 from the initial import (commit `957106e`). The structural analysis (counts, import graph, duplicates,
dependency claims) comes from scripts and reading, not from the compiler. The build result in the next section was
obtained afterwards. Per-directory descriptions come from module docstrings and statements.

## Build result (2026-10-19)

Installed elan and Lean 4.34.0-rc2 on the laptop, resolved Mathlib `403547f` with its cache, and ran `lake build`:
`PcgLean` builds in about 1.5 minutes; `ExactEntropy` (including `Noisy`/`NoisyA`) in about 11 more. Both succeed with **0 errors and 287 warnings**.
All 598 `#print axioms` outputs are `[propext, Classical.choice, Quot.sound]`; `PCG.thm11_q2` and `PCG.thm11_of_cert` too.
So: no `sorry`, the single Mathlib pin works for both libraries, and the duplicate declarations below do not break the build.
Warnings are mostly unused simp arguments (95) and deprecated names (`if_neg`/`if_pos`/`if_true`, `push_neg`, `integral_finset_sum`); they are Phase 2 cleanup.

## Summary

- The repo holds two libraries that share **no code and almost no mathematics**. `PcgLean` is
  classical finite probability (Bernoulli KL, conditional expectations on a ring of 2k bits). It never
  mentions matrices, unitaries or measures. `ExactEntropy` is random-matrix analysis (Haar measure on
  U(d), the entropy of a product of random unitaries). The only real overlap is scalar log/KL inequalities
  and one proof technique (exact-rational certificates checked by `decide +kernel`).
- Almost all the mess is **inside ExactEntropy**: it is 71.6k of the 77.3k lines, and it was built as
  stacked generations of results (a core theorem, four "rate notes", three variance bounds, three
  concentration theorems, then the noisy-channel theorems). Earlier generations are partly superseded but stay imported.
- Neither library contains `sorry`, `axiom`, `native_decide`, or `opaque`. The final theorems carry no
  hypotheses beyond those in their statements. (`PcgLean/Top.lean` takes two certificate hypotheses, which
  `Cert/Final.lean` discharges for q = 2. `theoremVar1/2` take a Poincaré hypothesis, which `PoincareProof/` discharges.)
- **Fragile duplicate declarations (fixed in Phase 2).** `ChebSplit` / `FluctAssembly` and `Od.log_sq_le_sqrt` each declare the same name twice,
  with the same statement, in modules that end up imported together. The build confirms Lean accepts them, but they should still be merged. See "Defects" below.
- **Noisy / NoisyA imported (uncommitted).** The first import was missing `ExactEntropy/Noisy/` (11 files, 3.1k lines)
  and `ExactEntropy/NoisyA/` (29 files, 11.8k lines), theorems about random compositions of a general Kraus family
  (exact purity, noise floor, the leading-order moment theorem "Theorem A"). They were copied verbatim from
  `random_channel_compositions/lean` (clean working tree, last commit 2026-10-19, `f22125f`), along with that repo's updated
  `ExactEntropy.lean` (+7 import lines). No other `ExactEntropy` file differs between the two repos. The new code contains no `sorry`/`axiom`/`native_decide`.

## What is here

| | files | lines | content |
|---|---|---|---|
| `ExactEntropy/` | 213 + root | 71.6k | entropy of the walk W_t = U_t B ⋯ U_1 B, U_i Haar on U(d); noisy (Kraus-family) generalisation |
| `PcgLean/` | 27 + root | 5.7k | Theorem 1.1 for the perfect-matching (PCG) ensemble |

### PcgLean (5.7k lines, 378 declarations)

Statement: for the ring of 2k bits, i.i.d. Bernoulli(x*) with x* = (q−1)/(2q), the operator
A = P_M P_M' (conditional expectation onto the XORs of even pairs, then of odd pairs) satisfies
‖A h‖_{L²} ≤ B ‖h‖_{L^p} for every ring size and every h. `thm11` assumes two two-bit inequalities (J1, J2).
`thm11_q2` (Cert/Final.lean) is unconditional for q = 2: the J1/J2 inequalities are proved by a
branch-and-bound over exact rationals with a log table, run by `decide +kernel`.

Layers: `Basic` (KL, tilt, parameters) → `LemmaR` (3-variable → 2-variable reduction), `Local` (4-site
local lemma, 843 lines), `Duality` (two-function bound ⇒ operator bound) → `Ring*` (the ring) →
`TboundAll`/`BT`/`Base2`/`Thm11`/`Top` → `Cert/` (1.9k lines, the q = 2 certificate).

To believe `thm11_q2` a reader needs: `xs`, `beta`, `Lbeta`, `piRing`, `bern`, `Cfg`, `wallW`, `wallW'`,
`condE`, `push`, `lpN`, `Aop`, and the constants in the statement.

### ExactEntropy (71.6k lines)

| layer | directories / files | lines | role |
|---|---|---|---|
| Statements | `Statement`, 9 more `*Statement*.lean` | ~0.6k | Mathlib-only definitions + theorem statements; the audit surface |
| Core (Thm 1, 2) | `Walk`, `Spectral`, `HC`, `CChannel`, `Setting`, `OneStep`, `MeanVsD`, `Brownian`, `Fluct`, `Main`, `Proof`, … | ~12k | exact moments of the walk, Harish-Chandra formula proved from scratch, one-step pivot algebra, assembly |
| Haar / analysis tools | `HaarTwirl`, `HaarCubic`, `EulerMaclaurin`, `ChebSplit`, `DetFloor`, … | ~3k | mostly generic |
| Rate notes 1–4 | `Rate`, `Rate2`, `Rate3`, `Rate4`, `Final` | 22.9k | sharper error terms (Theorems 3, 3′, 4) |
| Variance, Gen 1 | `Variance`, `VarianceStatement/Proof`, `ConcStatement/Proof` | 5.4k | Var S_t bounds assuming a Poincaré inequality on U(d) |
| Poincaré | `PoincareProof`, `VarianceStatementFinal`, `VarianceFinal` | 2.0k | proves that inequality (geodesic coupling, not Bakry–Émery) |
| Variance, Gen 2 | `Route2`, `…Final2`, `ConcStatement2/Proof2` | 5.7k | θ-free variance bound |
| Variance, Gen 3 | `Od`, `…Final3`, `MeanStatementAllTau`, `MeanAllTauProof`, `ConcStatement3/Proof3`, `Theorem1Lim*` | 5.1k | log-free variance, mean for all τ, concentration, qualitative Theorem 1 |
| Noisy | `Noisy/` | 3.1k | Kraus-family chain X_s = Φ*(U_s† X_{s−1} U_s): exact second moments (Theorem P), one-sided purity bound (P′), noise-floor tail bound (N(1)); Born-rule transfer |
| NoisyA | `NoisyA/` | 11.8k | Theorem A: leading-order moment hierarchy (ODE system m_n′ = v A_n(m) + γ B_n(m)), convergence of m̃_k(ρ_t) and of the entropy in probability; Peierls/Gronwall/log-convexity machinery |

Headline results, all stated in terms of Mathlib only:
`theorem1`–`theorem4` (mean entropy to O(1/d), exact 1/d² term, all-τ version),
`theoremVar1/2` (conditional on Poincaré), `…Final`, `…Final2`, `theoremVar3_final`,
`theoremMeanAllTau`, `theoremConc`, `…Conc2`, `theoremConc3`, `theorem1Lim`.

## How the pieces depend on each other

- The spine of the final results is **`Theorem1Lim → theoremConc3 → {theoremMeanAllTau, theoremVar3_final}`**.
  `theoremVar3_final` does not call any earlier variance theorem, only helper lemmas from them:
  `Variance/{Spectral,Telescope,AffSq,Klein,Klein2,Pointwise,UpperGrad,PropA,Tier1}`, essentially all of `PoincareProof/`
  (`poincareU`, used at `Route2/StepVar.lean:365`), and all of `Route2/` (`cvar_step_le`, `pvar_le_steps`).
  `Od.var_S_od` is a near copy of `Route2.var_S_route2` with different moment inputs.
- **The rate notes are a leaf that the spine barely uses.** `Theorem1Lim` and `ConcProof3` use none of `theorem1`–`theorem4`.
  They import `Proof.lean` only for three bridging lemmas (`pathMeasure_eq`, `S_eq`, `isUnit_det_of_ε_lt_one`), which drags in all of Rate/Rate2/Rate3/Rate4/Final (24 modules, ~9.8k lines).
  By a name-based call graph (an estimate), about 80 of 906 rate-family declarations (~1.1k of 20.6k lines) are reachable from `Theorem1Lim`:
  `Rate.X_cons`, `Rate.integral_cons` (ZStep), `Rate2.intZsq_le`, `Rate2.zeta3/21/111`, and `Rate4.Ktilde`/`EDbound_tilde`.
- **Superseded results.** `theoremVar1/2` (conditional on Poincaré) and `theoremVar2Final` are strictly weaker than later results with the hypothesis removed,
  and `theoremConc`/`theoremConc2` are on no path to `Theorem1Lim`. `TheoremVar2'Final` (Route2) and `TheoremVar3Final` (Od) are incomparable:
  Route2 is better for τ ≲ 20, Od beyond. `TheoremVar1Final` is the only bound valid for d ≥ 2 without trace normalisation.
- **Noisy / NoisyA is a separate leaf.** Its only imports from the rest of ExactEntropy are `Statement`, `HaarTwirl` and `Spectral/Continuity`, and no file outside `Noisy*/` imports it
  (only the root does). It does not use the rate notes or the variance tower, so it can sit beside them rather than on top.
- Layering is inverted in places: `Spectral/Psi` imports `Walk/GramSchmidt`; `Walk/Process` imports `CChannel/PivotAlgebra`; `HaarCubic` imports `CChannel/PivotFacts`;
  `Walk/Moments` imports all of `EulerMaclaurin` for the harmonic number.

## Overlap between the two libraries

| area | PcgLean | ExactEntropy | verdict |
|---|---|---|---|
| log / KL scalar inequalities | `klb ≥ 0` proved 4 times (`klb_nonneg`, `ck_klb_nonneg`, `loc_klb_nonneg`, `kl_nonneg`); `aux_ylogyt`, `ck_aux_ylogyt`, `loc_log_sub_ge`, `gibbs_pt` | scalar-bound files in ~9 places (`DetFloor`, `LogRatioBound`, `Od/Scalar`, `Od/Renyi`, `Rate4/Renyi`, `Route2/Scalar`, `Variance/{Klein,MomentsScalar}`, `Final/EntropyBounds`) | worth one shared scalar module; Mathlib has `klFun` / `negMulLog` which neither uses consistently |
| exact-rational certificate by `decide +kernel` | `Cert/` (1.9k lines) | `Rate2/ExpPoly` + `O3Data` (both define `check`) | same technique, separate implementations; a shared framework is possible but not urgent |
| finite conditional expectation, L^p norms | `condE`, `condKL`, `lpN`/`lpNorm`, `push` | none | PcgLean only |
| Haar measure, matrices, spectral theory | none | all of it | ExactEntropy only |
| `push` / `check` / `tilt` names | `PCG.*` namespace | different namespaces | no clash |

**Missing link.** No file in either library connects random unitary circuits to the classical ring distribution `piRing`.
PcgLean starts from the classical object. `HaarTwirl` (degree-2 twirl) is the natural starting point for that bridge. The root README lists "arbitrary-architecture bounds" as not yet here.

## Defects and debris to fix before restructuring

Duplicate declarations (items 1 and 2 compile, so they are cleanup, not breakage; the namespace quirk in 1 is already noted in the source repo's `notes/CLAUDE.md`):
1. (Fixed in Phase 2.) `ChebSplit.lean` and `FluctAssembly.lean`: the first 257 lines are identical (diff-checked) and both use `namespace ChebSplit`, so 8 theorems are declared twice.
   `CChannel/PivotRel` imports the first, `Fluct/Process` imports the second, and `Main` imports both. Fix: keep `ChebSplit`, move the extra lemmas
   (`integrable_log_Z`, `integrable_DZ`, `sqrt_integral_sq_le`, `fluct`) into it, delete `FluctAssembly`.
2. (Fixed in Phase 2.) `Od.log_sq_le_sqrt` is declared in both `Od/Renyi.lean:93` and `Od/Scalar.lean:25`, and `Od/Moments` reaches both (`Renyi` directly, `Scalar` through `StepM3` → `StepM2`).
3. `NoisyA/ExactPurity.lean` is an **orphan**: nothing imports it (not even the root), so `lake build` never compiles it. It declares `NoisyA.vRate` (valued in ℂ), which `NoisyA/Statement.lean` also declares (valued in ℝ); importing both would fail.
   It is the only module in either library unreachable from its root. Decide whether to delete it, rename the definition, or wire it in.
4. The Mathlib pin: PcgLean was developed on `v4.34.0` but builds unchanged on `403547f`; no action needed.

Duplicates inside ExactEntropy (true duplicates; the rest are name clashes only):
- (Fixed) `Fluct.sum_stepC` / `Setting.sum_stepC`; `Fluct.psi_stepMat` / `Setting.psi_stepMat` (near).
- (Fixed) `CChannel/PivotRel` `pivR_*` repeats `CChannel/Basic` `abs_le_eps`, `p2_nonneg`, `p2_le`, `abs_p3_le`.
- `CleanFromExplicit.deltaD`/`Kem` equal `EulerMaclaurin.δD`/`K` (and a third copy in `Statement`; those copies are deliberate).
- `Rate.E_g3`/`E_l3`/`E_k3` vs `Rate2.*` (same lemma plus an unfolding); `Rate.E_u_colAbove` ⊂ `Rate2.bulk_E_diag_colAbove`; `Rate.abs_g3_h3_le` ⊂ `Rate2.abs_deg3_le`.
- `Sphere4.lintegral_radial_nrm_expLaw` generalises `HC.lintegral_nrm_expLaw`; `Rate4.EDbound_tilde` redoes `EulerMaclaurin.EDbound` with K̃ (so the latter is a corollary).
- Three telescope implementations (`Telescope.var_telescope`, `Tier1.wvar_telescope`, `PropA.var_telescope_W`); only the `WinReg` version is used. `WinCont` vs `WinReg` likewise.
- Scalar helpers re-proved: `inv_one_sub_le` (Route2, Od), `kappa_le`/`kappa_le'`/`Od.kappa0_le`, `exp_neg_le_quad` (Variance, Rate3), five power-vs-exponential bounds, harmonic-sum bounds in five places (Mathlib has `harmonic_le_one_add_log`).
- `Master1`, `Master2`, `Walk.E_trace_rpow` are one Pieri argument at three base cases.

Inside PcgLean: the same small facts re-proved with prefixes `ck_`, `loc_`, `ra_`: log inequality (×4), `klb ≥ 0` (×4), parameter-range facts for `xs`/`beta`/`rr` (×3),
`condKL_inj` / `ra_condKL_comp_inj`, `push_push` / `ck_push_push`, `tilt` defined on ℝ and ℚ with duplicated cast and monotonicity lemmas (`MSound` vs `QSound`).

Debris: 17 files with `maxHeartbeats` overrides (7 uses of `maxHeartbeats 0`); stale docstrings referencing deleted files (`Zeta4`, `PivotRel`, `PivotM1`, `Route2/Increment`, `PivotFacts`);
~32 declarations (~850 lines) in the rate family referenced nowhere (`main_eps2_envelope`, `fluct_eps2`, `main_eps4`, `main_eps4_envelope`, …); dead scalar lemmas in Route2/Od (`route2_scalar`, `Lam`, `interBound`, `Od.bracket_le`, `Od.w`, …).
`ExactEntropy/README.md` documents only through Rate3 and says "three theorems" where `Statement` has five.

Naming: `Route2`, `Od`, `Final`, `Final2`, `Final3`, `PoincareProof`, and three different `Moments.lean` files describe history, not content. `ExactEntropy/` has 34 flat top-level files and four single-file directories
(`OneStep`, `MeanVsD`, `Brownian`, `Analysis` with 2). Namespaces `Spherical`, `HFDischarge`, `Core`, `FluctGlue` do not match their file paths. `PcgLean/Top.lean` shares its name with the operator `PCG.Top`;
`Base2` holds `condE` facts, `BT` is an operator bound; `RingDefs` imports `Local` and `Duality` without apparent need.

## Proposed plan

Each phase leaves the repo in a state that builds. The Statement files are the regression oracle: they must stay unchanged (or change only by a deliberate, reviewed edit),
and `#print axioms` on each headline theorem should be recorded before phase 2 and compared after every phase.

**Phase 0 — build the combined repo. Done (uncommitted).**
Lean is now installed on the laptop (see `CLAUDE.md` for the `PATH` line) and the combined repo builds. Still to do: commit `lake-manifest.json`; record the `#print axioms` baseline for each headline theorem in one `Audit.lean`
(the build log already shows only standard axioms).

**Phase 1 — bring the snapshot up to date. Done (uncommitted).**
`Noisy/` and `NoisyA/` were copied in from `random_channel_compositions/lean` before restructuring, so later moves do not need re-mapping. Still open: locate PcgLean's origin ("Perfect Matching 2-designs") to check whether it has moved on too.

**Phase 2 — safe cleanup, no statement changes. Partly done (uncommitted; each batch rebuilt with 0 errors and standard axioms only).**
- Done: `FluctAssembly.lean` merged into `ChebSplit.lean` (importers fixed); `Od.log_sq_le_sqrt` kept in `Od/Renyi` only (`Od/Scalar` now imports it); `Fluct.sum_stepC` removed in favour of `Setting.sum_stepC`;
  `CChannel.pivR_abs_le_eps/p2_nonneg/p2_le/abs_p3_le` removed in favour of the originals in `CChannel/Basic` (45 call sites renamed);
  all 598 `#print axioms` lines moved out of 127 source files into `Audit.lean` (run `lake build Audit`; also covers `PCG.thm11`, `PCG.thm11_of_cert`, `PCG.thm11_q2`).
- Deliberately left: `CleanFromExplicit.deltaD`/`Kem` (the `K` form differs from `EulerMaclaurin.K`, bridged by `ring`, and these are used on the verified path); `Fluct.psi_stepMat` (different right-hand side from `Setting.psi_stepMat`);
  the other `pivR_*` helpers (no copy in `Basic`); the `Rate`/`Rate2` near-duplicates and the three telescopes (Phase 4).
- Not done: delete unreferenced lemmas; fix stale docstrings; the orphan `NoisyA/ExactPurity.lean` (it builds on its own, but its `vRate` clashes with `NoisyA/Statement.lean`; its two `#print axioms` lines stay in the file).

**Phase 3 — extract a shared foundation, then split the application code into spine and leaves.**
Target layout (library names are placeholders):
```
RqcLean/Util/        scalar real analysis: log & KL inequalities, harmonic sums, Euler–Maclaurin, ExpPoly, Chebyshev split, rational-certificate framework
RqcLean/Haar/        Haar measure on U(d), degree ≤ 3 and 4 twirls, Dirichlet/sphere moments, QR/Gram–Schmidt pivots
RqcLean/Spectral/    alternants, ψ, Harish-Chandra, Schur complements
RqcLean/Classical/   PcgLean: KL, conditional expectation, L^p, duality, ring, Theorem 1.1, Cert
RqcLean/Entropy/     the random-walk entropy paper: Setup, Walk, Mean, Fluct, Variance (Poincaré, resolvent route, log-free), Concentration
RqcLean/Entropy/Rates/   Rate notes 1–4 and Final: depends on Entropy/, nothing depends on it
RqcLean/Noisy/       Noisy + NoisyA: depends on Haar/ and the Statement layer only, nothing depends on it
RqcLean/Statements/  the Mathlib-only statement files + the `rfl` bridges
```
The key move is breaking the dependence of `Theorem1Lim` on the rate notes: relocate the ~80 reachable declarations (`X_cons`, `integral_cons`, `intZsq_le`, `zeta3/21/111`, `Ktilde`, `EDbound_tilde`) into `Entropy/`, and the three bridging lemmas out of `Proof.lean`.
The spine then builds without 24 modules / ~9.8k lines, and the rate notes become an optional leaf library that builds in parallel. Keep `PcgLean` as its own library, depending only on `Util`.

**Phase 4 — consolidate the theorem tower** (needs your decision, below).
Rename by content ("conditional on Poincaré", "θ-free", "log-free") instead of Final/Final2/Final3; merge the ten Statement files into a `Statements/` directory; demote or delete the superseded variance generation and its dedicated helper files
(`Variance/{Tier2,EntropyLoewner,Moments,MomentsScalar}`, parts of `Tier1`, `UpperGrad`, `PropA`; `Route2.var_S_route2`; `Od` dead scalars); replace the three telescopes and the repeated scalar bounds with one copy each.
Rename `Route2`, `Od`, `PoincareProof`, `Final*`. Update both READMEs.

**Phase 5 (new mathematics, optional).** The classical–quantum bridge between `HaarTwirl` and `piRing`, toward the arbitrary-architecture bounds.

## Decisions needed

1. Which results must be kept as stated theorems? Candidates for removal are the conditional `Var1/Var2`, `Var2Final`, `Conc`, `Conc2`, and the stand-alone `main_eps4`, `main_eps2_envelope`, `fluct_eps2`. Keep Theorems 3, 3′ and 4 (the rate notes) as a leaf library, or drop them?
2. Does the unit of reuse stay "two libraries plus a shared base", or should everything go under one library name?

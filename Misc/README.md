# Misc

Results that are proved and still compile but are not on the main line of the repository. Most were superseded
by an asymptotically better result elsewhere in the repository; the rest are side projects or special cases.
Rule used for the sort (owner, 2026-12-13): a result with better constants but worse asymptotics than another
result goes here; constants alone do not keep a result in the main line.

## Layout and build

- A file that was `<Group>/<Lib>/<Path>.lean` (module `<Lib>.<Path>`) is now `Misc/<Lib>/<Path>.lean`, module
  `Misc.<Lib>.<Path>`. Namespaces and declaration names did not change.
- `lake build Misc` builds everything here (not a default target). `lake build MiscAudit` prints the axioms of the
  results here; those `#print axioms` lines were moved out of `Audit.lean`, `HeadlineAudit.lean` and
  `Designs/K2/BlockEquilibrationAudit.lean`.
- Files here may import the main line; nothing outside `Misc/` imports `Misc`.
- Statement files that moved here are no longer part of the audit surface of the main line.

## Contents

| Folder / files | What it proves | Why it is here |
|---|---|---|
| `NewEigenvalues/` (whole library) | Spectral facts about the moment operator of the 3-site, q = 2 brickwork (positivity, beta integrals, arcsine law, kernels) | Side project; the main theorems of its note are not formalized; nothing imports it |
| `PcgLean/` (whole library) | L^p → L² bound for the perfect-matching ensemble on a ring (`PCG.thm11`, conditional on Conjecture A; `PCG.thm11_q2`, unconditional at q = 2 by a checked certificate) | Side project from an outside line of work; not connected to the rest |
| `BrickworkGap/Staircase/` | Parts of Section 3 of arXiv 2411.13739 (staircase eigenvalue bound) | Unfinished: Lemma 17 and Theorem 19 are not assembled. `Blocks.lean` does not compile (it was never built before the move: nothing imported it) and is left out of the `Misc` umbrella |
| `BrauerLevels/SmallQ/` | Structural and no-go results for q < t (no block-adapted basis) | Side results; the main Brauer-level theorems do not use them |
| `BlockEquilibration/WallCost*` | Wall-cost refinement of the relative-error window bound, explicit brickwork and hypercube ratios, counterexamples on gate order | Refinement nothing downstream uses |
| `StrongDesign/Theorem4*` | Strong 2-design depth for g-windows (`StrongDesign.theorem4`) | Beaten by `TheoremW` / `StrongDesignBoundedDegree`. The Prop `Theorem4` is still stated in `Designs/K2/StrongDesign/DepthStatement.lean` |
| `StrongKDesign/LargeQ{Proof,Arith}` | Strong k-designs for q ≥ 8k(k−1), forward-only or backward-only queries | Assumes an unproved relative-design hypothesis (`LargeQSandwich`) |
| `StrongKDesign/RandomLayer/` | All-to-all strong k-design, first route (`allToAllKDesignGap`, depth ~ n log³n · Λ²) | Beaten in n by `AllToAllKDesignAnnealed` (n log² n) and `AllToAllKDesignWitness` (n log n). It keeps a better ε-dependence only for ε ≲ exp(−10⁶ n log³ n) |
| `StrongKDesign/ArbGap{Statement,Free,RouteStatement,RouteFree}` | General-architecture and row statements with middle counts `Narb` and `NarbR` (`ArbWindowsKGap(R)`, `PathRowKGap(R)`, `ExpanderRowKGap(R)`, `PathStairKGap(R)`, `PathBrickKGap(R)`) | `NarbP` (`ArbGapPinchStatement.lean`) is better in k on the log²n term with the same order in n, ε |
| `StrongKDesign/WeakProof` | Weak additive k-designs in O(log²(n/ε)) sweeps (`weakGSweepGap`, `weakBrickworkSweepsGap`) | The single-log versions (`WeakLog*`) are asymptotically better. The Props are still stated in `WeakStatement.lean` |
| `ExactEntropy/{VarianceConditional*, VarianceUnconditional*, VarianceThetaFree*, PoincareBridge, ThetaFree/VarianceBound, Variance/Moment*}`, `ExactEntropy/Conc{,ThetaFree}Statement`, `EntropyRates/Conc{,ThetaFree}Proof` | Variance bounds Var1, Var2, Var2′ and the concentration bounds `theoremConc`, `theoremConc2` | The log-free variance bound Var3 and `theoremConc3` are asymptotically better (no log² factor) |
| `ExactEntropy/{Proof, Main, MainCleanAll}`, `EntropyRates/{Profiles/Main, Theorem3Proof}` | Theorems 1, 2, 3, 3′ of the mean entropy (rate notes 1–3) | Theorem 4 (`EntropyRates/Proof.lean`) and `theoremMeanAllTau` are asymptotically better. The Props stay stated in the frozen `ExactEntropy/Statement.lean` |
| `Noisy/SingleKrausProof` | `NoisyStatement.Ex_trace_sq_of_P`, a second proof of `Rqc.HaarStep.Ex_trace_sq` | The core proves the same formula directly |

## Superseded results still in the main line

Some superseded statements could not move because their Statement files hold definitions that main-line results
use; moving them means splitting protected Statement files (pending owner decision). The Statement files named below are in `Designs/Lift/StrongKDesign/` (`AllToAllStatement`, `WeakStatement`, `WeakLogStatement`, `RandomEdgeExpanderStatement`, `Rows/Statement`) and `Designs/K2/StrongDesign/` (`DepthStatement`, `GridStatement`, `RandomEdgeStatement`). Among them: `AllToAllKDesignGap`
(`AllToAllStatement.lean`), `WeakGSweepGap`, `WeakBrickworkSweepsGap` (`WeakStatement.lean`), `WeakGSweepLogGap`
(`WeakLogStatement.lean`), `RandomEdgeExpanderKGapS` (`RandomEdgeExpanderStatement.lean`), the row Props of
`Rows/Statement.lean`, `Theorem4`, `Theorem3b`, `Corollary3b` (`StrongDesign/DepthStatement.lean`), the 2D grid
theorems (`GridStatement.lean`), `PropR1`, `PropR4`, `CompleteK1` (`RandomEdgeStatement.lean`), and Theorems 1, 2, 3, 3′,
`TheoremVar1`, `TheoremVar2` of `ExactEntropy`.

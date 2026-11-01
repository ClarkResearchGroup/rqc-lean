# BlockEquilibration

Side project, not part of the main line of this repo: it is outside the default `lake build` targets
and outside the top-level `Audit.lean`.

Lean proof of the draft *Relative-error equilibration in logarithmically many connected blocks*
(31 October 2026): `q > 1`, a schedule with `K` disjoint connected windows, and `δ = (n-2) θ^K < 1`
give `1 - δ ≤ P_S(σ,τ)/π_s(τ) ≤ 1/(1-δ)`, so `O_q(log n + log 1/ε)` blocks give relative error `ε`.

- Build: `lake build BlockEquilibration`. Axioms: `lake build BlockEquilibrationAudit`.
- `BlockEquilibration/Statement.lean` imports only Mathlib and is the audit surface. It defines
  `MainTheorem`, `RelErrorBound` and `DepthCorollary`, proved in `Main.lean` as `mainTheorem`,
  `relErrorBound` and `depthCorollary`.

**Correction to the draft.** Theorem 1 needs `1 ≤ K`. At `n = 2`, `K = 0` the schedule is empty,
`δ = 0` and `P_S` is the identity, so the claimed bound fails. Corollary 2 is unaffected.

| Draft | Lean |
|---|---|
| Step 1, characters | `Gate.lean` |
| Step 2, voter genealogy | `Voter.lean` (`voter_identity`) |
| Step 3, random clusters | `FK.lean` (`fk_expansion`); parity observation in `Main.lean` |
| Step 4, percolation comparison | `Domination.lean`, from Mathlib's FKG inequality rather than a sequential coupling |
| Step 5, cluster process | `Partition.lean`, `ClusterProcess.lean` (`Fval_core`, `Fval_bot_le`) |
| Step 6 and Corollary 2 | `Main.lean` |

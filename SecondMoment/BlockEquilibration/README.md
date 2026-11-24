# BlockEquilibration

Side project. It is not itself a default `lake build` target, but `StrongDesign` imports it (the relative-error bound
`designCorollary` gives the same-type half of the strong 2-design theorems, `StrongDesign/BridgeBE.lean`), so the
default build compiles it; its own axioms are printed by `lake build BlockEquilibrationAudit`.

Lean proof of the draft *Relative-error equilibration in logarithmically many connected blocks*
(31 October 2026): `q > 1`, a schedule with `K` disjoint connected windows, and `δ = (n-2) θ^K < 1`
give `1 - δ ≤ P_S(σ,τ)/π_s(τ) ≤ 1/(1-δ)`, so `O_q(log n + log 1/ε)` blocks give relative error `ε`.

- Build: `lake build BlockEquilibration`. Axioms: `lake build BlockEquilibrationAudit`.
- `BlockEquilibration/Statement.lean` imports only Mathlib and is the audit surface. It defines
  `MainTheorem`, `RelErrorBound` and `DepthCorollary`, proved in `Main.lean` as `mainTheorem`,
  `relErrorBound` and `depthCorollary`.

The circuit form is in `BlockEquilibration/Quantum/`, with `Quantum/Statement.lean` as its audit
surface: for integer `q ≥ 2` and independent Haar gates on `U(q²)`, the second moment of the circuit
satisfies `(1-δ) M_Haar ≼ M_C ≼ (1/(1-δ)) M_Haar` in the completely positive order
(`circuitTheorem`), so `C_q (log n + log 1/ε)` connected blocks form a relative-error `ε` unitary
2-design (`designCorollary`). The link to the chain is `M_C(Q_τ) = ∑_σ P_S(σ,τ) Q_σ`, where
`Q_x = ⊗ₖ Π^{x_k}` is a product of site symmetric and antisymmetric projectors and
`tr Q_x = q²ⁿ π(x)`. A schedule touching every site is measure-and-prepare onto the `Q_x`
(`schedMoment_expansion`). The Haar input is `Rqc.twirl2g_eq`.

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

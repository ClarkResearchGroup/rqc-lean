# Map of the code

## Folder layout

Libraries are grouped by line of work. Each group folder is a Lake `srcDir`, so module names do not contain the group
(`import ExactEntropy`, file `Monitored/ExactEntropy.lean`), and paths written inside Lean docstrings are relative to the group folder.

| Folder | Libraries |
|---|---|
| `RqcLean/` | the core (below) |
| `Monitored/` | `ExactEntropy`, `EntropyRates`, `Noisy` |
| `SecondMoment/` | `PcgLean`, `BlockEquilibration`, `StrongDesign`, `ApproxDesign` |
| `HigherMoment/` | `BrauerLevels`, `PathGap` |
| `Misc/` | `BrickworkGap`, `NewEigenvalues` (older and side projects) |

## The libraries

Each library has a root file (`RqcLean.lean`, `Monitored/ExactEntropy.lean`, ...) and is a `lean_lib` in `lakefile.toml`.
`lake build` builds all of them except `PathGap` (`lake build PathGap`) and `BlockEquilibration`, which is compiled anyway because `StrongDesign` imports it.
Projects with their own README describe their layout there.

| Library | Folder | Content | Imports |
|---|---|---|---|
| `RqcLean` (namespace `Rqc`) | `RqcLean/` | The core, a library of Haar moments: Haar integration on `U(d)` (and on `U(ι)` for any finite index type) with one conjugation API `cj U X = U X U†`; twirls of degree 1 and 2, degree-3/4 moment tables, the degree-`k` Weingarten calculus; Poincaré inequality on `U(d)`; Harish-Chandra's formula and the Pieri rule for power sums; matrix analysis (spectral frames, Loewner order, matrix logarithm, Klein's inequality, bicommutant theorem); partial traces and local gates; Markov chains driven by i.i.d. gates; Kraus maps; scalar analysis (entropy, KL, Gronwall, Euler–Maclaurin). Guide: `RqcLean/README.md` | Mathlib |
| `ExactEntropy` | `Monitored/ExactEntropy/` | Entropy of the weakly monitored walk `W_t = U_t B ⋯ U_1 B`: mean to `O(1/d)`, variance, concentration, convergence in probability. Guide: `Monitored/ExactEntropy/README.md` | `RqcLean` |
| `EntropyRates` | `Monitored/EntropyRates/` | The mean entropy to second order (exact `1/d²` coefficient) and the concentration bounds that use it. A leaf: only the audit files import it. Guide: `Monitored/EntropyRates/README.md` | `RqcLean`, `ExactEntropy` |
| `Noisy` | `Monitored/Noisy/` | Random compositions of a Kraus family: exact second moments, purity and noise-floor bounds, Born/forced measure transfer, and Theorem A (the moment hierarchy, `Monitored/Noisy/TheoremA/`) | `RqcLean`, `Monitored/ExactEntropy/Statement.lean` (Mathlib-only) |
| `PcgLean` | `SecondMoment/PcgLean/` | The perfect-matching (PCG) ensemble on a ring: Theorem 1.1 (`thm11`) and its unconditional `q = 2` case (`thm11_q2`) | `RqcLean` |
| `BlockEquilibration` | `SecondMoment/BlockEquilibration/` | Relative-error 2-designs from `O(log n)` connected blocks of any architecture. Guide: its `README.md` | `RqcLean`, `Monitored/ExactEntropy/Statement.lean` |
| `StrongDesign` | `SecondMoment/StrongDesign/` | Strong additive-error 2-designs: exact reduction to a classical process and depth bounds (general, bounded degree, grids, i.i.d. random edges). Guide: its `README.md` | `RqcLean`, `BlockEquilibration` |
| `ApproxDesign` | `SecondMoment/ApproxDesign/` | **Start here for designs.** The operational definitions of strong and relative-error approximate `t`-designs (`Statement.lean`), their equivalence with the usual definitions (`EquivalenceStatement.lean`) and with additive error (`AdditiveStatement.lean`), and the main 2-design theorems of `BlockEquilibration` and `StrongDesign`, stated with them (`CircuitStatement.lean`) | `RqcLean`, `BlockEquilibration`, `StrongDesign` |
| `BrickworkGap` | `Misc/BrickworkGap/` | Parts of arXiv 2411.13739: the co-deranged characterization of the Weingarten matrix and supporting lemmas. The spectral gap itself is in `PathGap`. Guide: its `README.md` | `RqcLean` |
| `BrauerLevels` | `HigherMoment/BrauerLevels/` | Brauer levels of moment operators: new eigenvalues live on the top level; block-adapted bases. Guide: its `README.md` | `RqcLean`, `BrickworkGap` |
| `NewEigenvalues` | `Misc/NewEigenvalues/` | New eigenvalues of the 3-site, `q = 2` brickwork moment operator. Guide: its `README.md` | `RqcLean` |
| `PathGap` | `HigherMoment/PathGap/` | Spectral gap of the path Hamiltonian of two-site Haar twirls: for `q ≥ 3` it is `1 − (2q/(q²+1)) cos(π/n)` on `n ≥ 2` sites at every order `t ≥ 2`, and the infimum over `n` is `(q−1)²/(q²+1)`; the brickwork layer operator minus the global twirl has norm `(2q/(q²+1)) cos(π/n)`. For `q = 2` the same values hold, except that for `n = 3`, `t ≥ 4` the gap and the norm are `1/2`. Guide: its `README.md` | `RqcLean` |

## How they relate

- **Projects import the core; the core imports no project.** `RqcLean` imports only Mathlib. Generic lemmas that a
  project proves belong in `RqcLean`; project-specific ones stay in the project. Machinery that serves a single paper
  lives in the project's `Tools/` directory (`Monitored/ExactEntropy/Tools/`, `Monitored/EntropyRates/Tools/`,
  `Monitored/Noisy/TheoremA/Tools/`), not in the core.
- **`EntropyRates` is a leaf.** Nothing imports it except `Audit.lean` and `HeadlineAudit.lean`. Five propositions
  stated in `ExactEntropy`'s Statement files (`Theorem3`, `Theorem3'`, `Theorem4`, `TheoremConc`, `TheoremConc2`) are
  proved in it, so checking their axioms needs `import EntropyRates`.
- **Statement files are the audit surface.** A project states its headline theorems in `*Statement*.lean` files that
  import only Mathlib (or other Statement files) and define every object from scratch, so a reader checks what is
  proved by reading Mathlib-only files and running `#print axioms`. The proofs bridge to the core, mostly by `rfl`
  (for example `ExactEntropyStatement.haar_eq : haar = Rqc.haarU`). `PcgLean` has no Statement file; its trust base is
  `Basic.lean`, `RingDefs.lean` and `ThmDefs.lean`.

## Checking axioms

No source file has a `sorry` or a global `axiom`, and every headline theorem prints only
`[propext, Classical.choice, Quot.sound]` under `#print axioms`. Source files carry no `#print axioms` lines; the
checks live in audit files:

- `RqcLean/Audit.lean` (the core), printed by `lake build RqcLean`;
- `Audit.lean` at the root (project theorems), `lake build Audit`;
- `HeadlineAudit.lean` at the root (the headline theorems of `ExactEntropy`, `EntropyRates`, `Noisy`, `PcgLean` and `PathGap`), `lake build HeadlineAudit`;
  its output must match `HeadlineAudit.expected`;
- `SecondMoment/BlockEquilibrationAudit.lean`, `lake build BlockEquilibrationAudit`.

To check a theorem without editing the repository, write a scratch file outside the repo and run
`lake env lean Check.lean`:

```lean
import ExactEntropy
import EntropyRates   -- needed only for theorem3, theorem3', theorem4, theoremConc, theoremConc2
import Noisy
import PcgLean
#print axioms ExactEntropyStatement.theorem1Lim
#print axioms NoisyA.theoremA_b
#print axioms PCG.thm11_q2
```

## Further reading

`INVENTORY.md` (inventory, follow-up work, open decisions), `docs/RENAMES.md` (old and new module paths after the
restructuring of 2026-10-24), `CLAUDE.md` (working notes for agents: build status, conventions, rules).

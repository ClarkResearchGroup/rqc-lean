# Map of the code

## Folder layout

Libraries are grouped by line of work. Each library's Lake `srcDir` is its group folder, so module names do not contain the group
(`import ExactEntropy`, file `Monitored/ExactEntropy.lean`), and paths written inside Lean docstrings are relative to the library's `srcDir`.
The unitary-design work in `Designs/` has three parts: `K2/` (the `k = 2` results), `Lift/` (the lift from `k = 2` to `k`-designs) and `Architectures/` (corollaries for specific architectures). The import order is `K2` ← `Lift` ← `Architectures`, never the reverse.

| Folder | Libraries |
|---|---|
| `RqcLean/` | the core (below) |
| `Monitored/` | `ExactEntropy`, `EntropyRates`, `Noisy` |
| `Designs/K2/` | `BlockEquilibration`, `StrongDesign` (srcDir `Designs/K2`) |
| `Designs/Lift/` | `StrongKDesign` (srcDir `Designs/Lift`) |
| `Designs/Architectures/` | `Architectures` (srcDir `Designs`, root `Designs/Architectures.lean`; subfolders `AllToAll/`, `Brickwork/`, `CompleteGraph/`, `Expander/`, `Grid/`, `Matchings/`, `RandomEdges/`, `Star/`, `Tree/`). Many architecture-specific files (grids, random-edge `k = 2` results, all-to-all and expander Statement files) still sit in `K2/` and `Lift/` because general machinery imports them; a later pass will split them |
| `HigherMoment/` | `BrickworkGap`, `BrauerLevels` |
| `Misc/` | `Misc` (results that are proved but not on the main line, including the former libraries `PcgLean` and `NewEigenvalues`; module names `Misc.<original module>`). Guide: `Misc/README.md` |

## The libraries

Each library has a root file (`RqcLean.lean`, `Monitored/ExactEntropy.lean`, ...) and is a `lean_lib` in `lakefile.toml`.
`lake build` builds all of them except `BlockEquilibration`, which is compiled anyway because `StrongDesign` imports it, and `Misc`, which is not a default target (`lake build Misc`).
Projects with their own README describe their layout there.

| Library | Folder | Content | Imports |
|---|---|---|---|
| `RqcLean` (namespace `Rqc`) | `RqcLean/` | The core, a library of Haar moments: Haar integration on `U(d)` (and on `U(ι)` for any finite index type) with one conjugation API `cj U X = U X U†`; twirls of degree 1 and 2, degree-3/4 moment tables, the degree-`k` Weingarten calculus; Poincaré inequality on `U(d)`; Harish-Chandra's formula and the Pieri rule for power sums; matrix analysis (spectral frames, Loewner order, matrix logarithm, Klein's inequality, bicommutant theorem); partial traces and local gates; Markov chains driven by i.i.d. gates; Kraus maps; scalar analysis (entropy, KL, Gronwall, Euler–Maclaurin). Guide: `RqcLean/README.md` | Mathlib |
| `ExactEntropy` | `Monitored/ExactEntropy/` | Entropy of the weakly monitored walk `W_t = U_t B ⋯ U_1 B`: mean to `O(1/d)`, variance, concentration, convergence in probability. Guide: `Monitored/ExactEntropy/README.md` | `RqcLean` |
| `EntropyRates` | `Monitored/EntropyRates/` | The mean entropy to second order (exact `1/d²` coefficient) and the concentration bounds that use it. A leaf: only the audit files import it. Guide: `Monitored/EntropyRates/README.md` | `RqcLean`, `ExactEntropy` |
| `Noisy` | `Monitored/Noisy/` | Random compositions of a Kraus family: exact second moments, purity and noise-floor bounds, Born/forced measure transfer, and Theorem A (the moment hierarchy, `Monitored/Noisy/TheoremA/`) | `RqcLean`, `Monitored/ExactEntropy/Statement.lean` (Mathlib-only) |
| `BlockEquilibration` | `Designs/K2/BlockEquilibration/` | Relative-error 2-designs from `O(log n)` connected blocks of any architecture. Guide: its `README.md` | `RqcLean`, `Monitored/ExactEntropy/Statement.lean` |
| `StrongDesign` | `Designs/K2/StrongDesign/` | Strong additive-error 2-designs: exact reduction to a classical process and depth bounds (general, bounded degree, i.i.d. random edges; the grid bounds are in `Architectures/Grid/`). Guide: its `README.md` | `RqcLean`, `BlockEquilibration` |
| `BrickworkGap` | `HigherMoment/BrickworkGap/` | Parts of arXiv 2411.13739 (spectral gap of the 1D brickwork): the co-deranged characterization of the Weingarten matrix and supporting lemmas. Guide: its `README.md` | `RqcLean` |
| `BrauerLevels` | `HigherMoment/BrauerLevels/` | Brauer levels of moment operators: new eigenvalues live on the top level; block-adapted bases. Guide: its `README.md` | `RqcLean`, `BrickworkGap` |
| `StrongKDesign` | `Designs/Lift/StrongKDesign/` | Strong and weak `k`-designs from strong 2-designs and the path gap: the general lift, plus some architecture-specific statements not yet split off (brickwork is in `Architectures/Brickwork/`) | `RqcLean`, `StrongDesign` |
| `Architectures` | `Designs/Architectures/<Arch>/` | Corollaries of the `k = 2` results and of the lift for specific architectures: all-to-all, brickwork, complete graph, expanders, grids, matchings, random edges, star. Namespaces are those of the original modules (`StrongKDesign`, `StrongDesign`). Only the audit files and `Misc` import it | `RqcLean`, `StrongDesign`, `StrongKDesign` |
| `Misc` | `Misc/` | Results that are proved and still compile but are not on the main line: superseded by an asymptotically better result elsewhere, side projects (the perfect-matching ensemble `PcgLean`, `NewEigenvalues`), unfinished parts. Not a default target. Guide: `Misc/README.md` | `RqcLean` and the main-line libraries; nothing imports it |

## How they relate

- **Projects import the core; the core imports no project.** `RqcLean` imports only Mathlib. Generic lemmas that a
  project proves belong in `RqcLean`; project-specific ones stay in the project. Machinery that serves a single paper
  lives in the project's `Tools/` directory (`Monitored/ExactEntropy/Tools/`, `Monitored/EntropyRates/Tools/`,
  `Monitored/Noisy/TheoremA/Tools/`), not in the core.
- **`EntropyRates` is a leaf.** Nothing imports it except `Audit.lean` and `HeadlineAudit.lean`. `Theorem4`, stated in
  `ExactEntropy/Statement.lean`, is proved in it, so checking its axioms needs `import EntropyRates`. The proofs of
  `Theorem3`, `Theorem3'`, `TheoremConc` and `TheoremConc2` (same Statement file, `Misc/ExactEntropy/ConcStatement.lean`
  and `Misc/ExactEntropy/ConcThetaFreeStatement.lean`) are in `Misc/EntropyRates/`.
- **Statement files are the audit surface.** A project states its headline theorems in `*Statement*.lean` files that
  import only Mathlib (or other Statement files) and define every object from scratch, so a reader checks what is
  proved by reading Mathlib-only files and running `#print axioms`. The proofs bridge to the core, mostly by `rfl`
  (for example `ExactEntropyStatement.haar_eq : haar = Rqc.haarU`). Statement files that moved to `Misc/` are not part of the audit surface of the main line.

## Checking axioms

No source file has a `sorry` or a global `axiom`, and every headline theorem prints only
`[propext, Classical.choice, Quot.sound]` under `#print axioms`. Source files carry no `#print axioms` lines; the
checks live in audit files:

- `RqcLean/Audit.lean` (the core), printed by `lake build RqcLean`;
- `Audit.lean` at the root (project theorems), `lake build Audit`;
- `HeadlineAudit.lean` at the root (the headline theorems of the original projects that remain on the main line: 35 `#print axioms` lines), `lake build HeadlineAudit`;
  its output must match `HeadlineAudit.expected`;
- `Designs/K2/BlockEquilibrationAudit.lean`, `lake build BlockEquilibrationAudit`;
- `MiscAudit.lean` at the root (the results in `Misc/`: 236 `#print axioms` lines, among them those of the moved parts of `Audit.lean`, `HeadlineAudit.lean` and `BlockEquilibrationAudit.lean`), `lake build MiscAudit`.

To check a theorem without editing the repository, write a scratch file outside the repo and run
`lake env lean Check.lean`:

```lean
import ExactEntropy
import EntropyRates   -- needed only for theorem4 (theorem3, theorem3', theoremConc, theoremConc2 are in Misc)
import Noisy
import Misc.PcgLean
#print axioms ExactEntropyStatement.theorem1Lim
#print axioms NoisyA.theoremA_b
#print axioms PCG.thm11_q2   -- PCG is in Misc/
```

## Further reading

`INVENTORY.md` (inventory, follow-up work, open decisions), `docs/RENAMES.md` (old and new module paths after the
restructuring of 2026-10-24), `CLAUDE.md` (working notes for agents: build status, conventions, rules).

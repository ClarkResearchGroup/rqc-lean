# Map of the code

## Folder layout

Libraries are grouped by line of work. Each library's Lake `srcDir` is its group folder, so module names do not contain the group
(`import ExactEntropy`, file `Monitored/ExactEntropy.lean`), and paths written inside Lean docstrings are relative to the library's `srcDir`.
The unitary-design work in `Designs/` has three parts on the main line: `K2/` (the `k = 2` results), `Lift/` (the lift from `k = 2` to `k`-designs) and `Architectures/` (corollaries for specific architectures). `Trees/` is a separate study of random edges of complete trees. The import order is `K2` ← `Lift` ← `Architectures` ← `Trees`, never the reverse.

| Folder | Libraries |
|---|---|
| `RqcLean/` | the core (below) |
| `Monitored/` | `ExactEntropy`, `EntropyRates`, `Noisy` |
| `Designs/K2/` | `BlockEquilibration`, `StrongDesign` (srcDir `Designs/K2`) |
| `Designs/Lift/` | `StrongKDesign` (srcDir `Designs/Lift`) |
| `Designs/Architectures/` | `Architectures` (srcDir `Designs`, root `Designs/Architectures.lean`), one subfolder per architecture: `AllToAll/` (a lemma on 2-designs from fixed good schedules), `Brickwork/` (2-designs, and strong relative-error `k`-designs on the open chain), `Expander/` (cutting a bounded-degree graph into tiles, used by the designed schedules), `Grid/`, `Hypercube/`, `Matchings/`, `RandomEdges/` (also all-to-all, star and expander gate counts), `Sweeps/` (sweeps of any connected graph: 2-design counts, strong `k`-designs from one repeated sweep and their rows for graph families, brickwork and expanders among them, designed schedules, the slow tree), `Tree/` (only the definition of the complete `d`-ary tree and basic facts); `TwoDesignStatement.lean` lists the explicit 2-design bounds, one per architecture |
| `Designs/Trees/` | `Trees` (srcDir `Designs`, root `Designs/Trees.lean`): random edges of the complete `d`-ary tree |
| `HigherMoment/` | `BrickworkGap`, `BrauerLevels`, `PathGap` |
| `Misc/` | `Misc` (results that are proved but not on the main line, including the former libraries `PcgLean` and `NewEigenvalues`; module names `Misc.<original module>`, for the design results `Misc.Designs.<original module>`). Guide: `Misc/README.md` |

Inside `K2/` and `Lift/`, `RandomEdge/` holds what is about random edges, `Brickwork/` what is about brickwork and `Graph/` what is
about sweeps of a given graph; the rest is general. Some definitions and constants of specific architectures stay in `K2/` or `Lift/`
because the general machinery imports them; `Designs/Lift/README.md` lists them.

## The libraries

Each library has a root file (`RqcLean.lean`, `Monitored/ExactEntropy.lean`, ...) and is a `lean_lib` in `lakefile.toml`.
`lake build` builds all of them except `BlockEquilibration`, which is compiled anyway because `StrongDesign` imports it, and `Misc`, which is not a default target (`lake build Misc`).
Projects with their own README describe their layout there.

| Library | Folder | Content | Imports |
|---|---|---|---|
| `RqcLean` (namespace `Rqc`) | `RqcLean/` | The core, a library of Haar moments: Haar integration on `U(d)` (and on `U(ι)` for any finite index type) with one conjugation API `cj U X = U X U†`; twirls of degree 1 and 2, degree-3/4 moment tables, the degree-`k` Weingarten calculus; Poincaré inequality on `U(d)`; Harish-Chandra's formula and the Pieri rule for power sums; matrix analysis (spectral frames, Loewner order, matrix logarithm, Klein's inequality, bicommutant theorem); partial traces and local gates; Markov chains driven by i.i.d. gates; Kraus maps; quantum relative entropy and Jensen–Shannon divergence with conditional expectations; scalar analysis (entropy, KL, Gronwall, Euler–Maclaurin). Guide: `RqcLean/README.md` | Mathlib |
| `ExactEntropy` | `Monitored/ExactEntropy/` | Entropy of the weakly monitored walk `W_t = U_t B ⋯ U_1 B`: mean to `O(1/d)`, variance, concentration, convergence in probability. Guide: `Monitored/ExactEntropy/README.md` | `RqcLean` |
| `EntropyRates` | `Monitored/EntropyRates/` | The mean entropy to second order (exact `1/d²` coefficient) and the concentration bounds that use it. A leaf: only the audit files import it. Guide: `Monitored/EntropyRates/README.md` | `RqcLean`, `ExactEntropy` |
| `Noisy` | `Monitored/Noisy/` | Random compositions of a Kraus family: exact second moments, purity and noise-floor bounds, Born/forced measure transfer, and Theorem A (the moment hierarchy, `Monitored/Noisy/TheoremA/`) | `RqcLean`, `Monitored/ExactEntropy/Statement.lean` (Mathlib-only) |
| `BlockEquilibration` | `Designs/K2/BlockEquilibration/` | Relative-error 2-designs from `O(log n)` connected blocks of any architecture. Guide: its `README.md` | `RqcLean`, `Monitored/ExactEntropy/Statement.lean` |
| `StrongDesign` | `Designs/K2/StrongDesign/` | Strong additive-error 2-designs: exact reduction to a classical process and depth bounds (general, bounded degree, i.i.d. random edges; the grid upper bounds are in `Architectures/TwoDesignStatement.lean`, the lower bounds in `Architectures/Grid/`). Guide: its `README.md` | `RqcLean`, `BlockEquilibration` |
| `BrickworkGap` | `HigherMoment/BrickworkGap/` | Parts of arXiv 2411.13739: the co-deranged characterization of the Weingarten matrix and supporting lemmas. The spectral gap itself is in `PathGap`. Guide: its `README.md` | `RqcLean` |
| `PathGap` | `HigherMoment/PathGap/` | Spectral gap of the path Hamiltonian of two-site Haar twirls: for `q ≥ 2` it is `1 − (2q/(q²+1)) cos(π/n)` on `n ≥ 2` sites at every order `t ≥ 2`, and the infimum over `n` is `(q−1)²/(q²+1)`; the brickwork layer operator minus the global twirl has norm `(2q/(q²+1)) cos(π/n)`. Exception: for `q = 2`, `n = 3`, `t ≥ 4` both are `1/2`. Guide: its `README.md` | `RqcLean` |
| `BrauerLevels` | `HigherMoment/BrauerLevels/` | Brauer levels of moment operators: new eigenvalues live on the top level; block-adapted bases. Guide: its `README.md` | `RqcLean`, `BrickworkGap` |
| `StrongKDesign` | `Designs/Lift/StrongKDesign/` | Strong and weak `k`-designs from strong 2-designs and the path gap; the lift that joins two halves of a circuit, `cascadeLift` (`Cascade/`); fixed circuits with enough connected windows, `windowsKDesign` (`ArbGapPinch*`, `MiddleArb*`); for random edges of any connected graph a matched reduction from `k` to 2 with a factor `log log n` (`RandomEdge/LogLog/`, `Tools/ScaleChain/`); middle theorems with cost `k log(2k)` for sweeps (`SweepSharp/`), designed schedules (`Chosen/`) and random matchings (`Matching/`); strong relative-error `k`-designs from random matchings and one-dimensional brickwork (`StrongRel*`, `Matching/{RelStatement,LayerNorm}`, `Brickwork/`); weak relative-error `k`-designs on every architecture (`RelDesign/`), and for repeated sweeps with explicit dependence on `k` (`IntervalProj/`). Guide: `Designs/Lift/README.md` | `RqcLean`, `StrongDesign`, `ApproxDesign`, `PathGap` (only `Middle/PathGapValue`) |
| `Architectures` | `Designs/Architectures/<Arch>/` | Corollaries of the `k = 2` results and of the lift for specific architectures. Namespaces are those of the original modules (`StrongKDesign`, `StrongDesign`). Only `Trees`, the audit files and `Misc` import it | `RqcLean`, `StrongDesign`, `ApproxDesign`, `StrongKDesign` |
| `Trees` | `Designs/Trees/` | Strong 2-designs from random edges of the complete `d`-ary tree: upper bounds for large and for moderate `d`, a lower bound for `d ≥ 8 q⁴`. Namespace `StrongDesign`. Not on the main line: only the audit files and `Misc` import it. Guide: `Designs/Trees/README.md` | `RqcLean`, `StrongDesign`, `ApproxDesign`, `StrongKDesign` (the error `SErrLe`, its two-query form and `Operational/`), `Architectures` (only `Tree/Graph*`) |
| `LowerBounds` | `Designs/LowerBounds/` | Lower bounds on the number of gates or layers of a design that no upper-bound proof uses. Namespace `StrongKDesign`. Only the audit files and `Misc` import it. The guide also lists the lower bounds that stay elsewhere: `Designs/LowerBounds/README.md` | `RqcLean`, `StrongDesign`, `ApproxDesign`, `StrongKDesign`; may import `Architectures` |
| `Misc` | `Misc/` | Results that are proved and still compile but are not on the main line: superseded by an asymptotically better result elsewhere, side projects (the perfect-matching ensemble `PcgLean`, `NewEigenvalues`), general theory that the main line does not use (`AdaptiveTests`), unfinished parts. Not a default target. Guide: `Misc/README.md` | `RqcLean` and the main-line libraries; nothing imports it |

## How they relate

- **`EntropyRates` is a leaf.** Nothing imports it except `Audit.lean` and `HeadlineAudit.lean`. `Theorem4`, stated in
  `ExactEntropy/Statement.lean`, is proved in it, so checking its axioms needs `import EntropyRates`. The proofs of
  `Theorem3`, `Theorem3'`, `TheoremConc` and `TheoremConc2` are in `Misc/EntropyRates/`, their statements in
  `Misc/ExactEntropy/`.
- **Statement files are the audit surface.** A project states its headline theorems in `*Statement*.lean` files that
  import only Mathlib (or other Statement files) and define every object from scratch, so a reader checks what is
  proved by reading Mathlib-only files and running `#print axioms`. The proofs bridge to the core, mostly by `rfl`
  (for example `ExactEntropyStatement.haar_eq : haar = Rqc.haarU`). Statement files that moved to `Misc/` are not part of the audit surface of the main line.

## Layout rules

- **Projects import the core; the core imports no project.** `RqcLean/` imports only Mathlib: never a project file, and never a
  Statement file.
- **Module names.** Each library's `srcDir` is its group folder, so module names omit the group (`import ExactEntropy`, not
  `Monitored.ExactEntropy`), and paths in Lean docstrings are relative to the `srcDir` (`Designs/K2/`, `Designs/Lift/`, and
  `Designs/` for `Architectures` and `Trees`). `lakefile.toml` is the authority on libraries and default targets.
- **Unitary designs: `K2` ← `Lift` ← `Architectures` ← `Trees`, never the reverse.** Only `Trees`, the audit files and `Misc` import
  `Architectures`; only the audit files and `Misc` import `Trees`. `HigherMoment/` is a separate line of work; the one import from
  it is `PathGap` in `Designs/Lift/StrongKDesign/Middle/PathGapValue.lean` (`Misc` may import it too).
- **Definitions of approximate designs.** `Designs/K2/ApproxDesign/` holds the operational definitions; `Statement.lean`,
  `EquivalenceStatement.lean` and the proofs of the equivalences (`Basic`, `Parallel`, `MomentOrder`, `Equivalence`, `StrongMono`)
  are the same files as in the public repository and are changed only together with it (`LawStatement.lean` too, except for one
  import line). The other
  notions of error (`SErrLe`, `MeasErrLe`, `WeakRelLe`, Choi matrices, two-copy channels) are intermediate forms for proofs.
  A headline theorem on designs outside `Designs/K2` is stated with `IsStrongDesign`, `IsWeakDesign`, `IsRelativeDesign` or
  `IsStrongRelativeDesign`; its proof ends with an equivalence from `StrongKDesign/Operational/{Strong,Relative,Graph}.lean`.
  Exceptions: bounds that need less than a design (`SecRelUpper` or `ParErrLe`, see `Designs/LowerBounds/README.md`), statements about
  restricted queries (`RelKDesignAdaptive`, `RelRandomEdgeAdaptive`, `TreeDesignLower`, `TwoDesignWeak*`) and the tool `CascadeLift`.
- **Trees.** The detailed results on random edges of complete trees go in `Designs/Trees/`; tree bounds that follow directly from a
  general theorem stay in `Designs/Architectures/`.
- **Lower bounds.** A lower bound on a design goes in `Designs/LowerBounds/`, one folder per theorem (`Statement.lean` and
  proofs). Only the audit files and `Misc` import that library. A lower bound that an upper-bound proof uses stays in the library
  of that proof (for example `StrongKDesign/RandomEdge/Matched/CutLower.lean`), and tree bounds stay in `Designs/Trees/`.
- **`Misc/`** holds results that are proved but not on the main line: superseded ones, side projects, unfinished parts. It is divided
  by topic: everything about unitary designs is in `Misc/Designs/<Library>/`, the general theory of adaptive tests in
  `Misc/AdaptiveTests/`, core files that no main-line result uses in `Misc/RqcLean/` (module `Misc.RqcLean.<Path>`), and the other
  libraries keep one folder each. Module names are `Misc.Designs.<original module>` for the
  design results and `Misc.<original module>` otherwise, namespaces unchanged. `Misc/AdaptiveTests/` and `Misc/RqcLean/` import only `RqcLean`. Files in `Misc/` may import the main line; nothing outside `Misc/` imports `Misc`,
  except `MiscAudit.lean`. A result with better constants but worse asymptotics than another result goes to `Misc/`. Never delete
  one instead.
- **Folders of the core.** `RqcLean/Entropy/`, `RqcLean/Haar/` and `RqcLean/Channel/` keep the basic modules at the top and one
  subfolder per topic: `Entropy/{JensenShannon, Weighted, Factorization, Pinching, Sector}`,
  `Haar/{Weingarten, Poincare, Mixed}`, `Channel/Cascade`. A file name says what the file proves, not where it is used. Start a new
  subfolder when a folder passes about 15 files and at least three of them share a topic.
- **Where new lemmas go.** A lemma that does not mention a project's own objects (the walk `W_t`, a Kraus family of `Noisy`, the PCG
  ring) belongs in `RqcLean`, in the module of its topic (`RqcLean/README.md` section 3 is the module map). Machinery that serves a
  single paper stays in the project's `Tools/` directory (for example `Monitored/ExactEntropy/Tools/`). A new project goes into the
  group of its line of work.
- Each of these must print nothing:

```bash
grep -rn --include="*.lean" "import EntropyRates" RqcLean Monitored/ExactEntropy Monitored/Noisy Designs HigherMoment
grep -rn --include="*.lean" "^import Trees" RqcLean Monitored HigherMoment Designs/K2 Designs/Lift Designs/Architectures Designs/Architectures.lean
grep -rn --include="*.lean" "^import Architectures" Designs/K2 Designs/Lift
grep -rn --include="*.lean" "^import LowerBounds" RqcLean Monitored HigherMoment Designs | grep -v "^Designs/LowerBounds"
grep -rn --include="*.lean" "^import StrongKDesign" Designs/K2
grep -rn --include="*.lean" "^import Misc" RqcLean Monitored Designs HigherMoment
grep -rnE --include="*.lean" "^import (Misc.Designs|StrongDesign|StrongKDesign|Architectures|BlockEquilibration)" Misc/AdaptiveTests
grep -rn '^import ExactEntropy' Monitored/Noisy Monitored/Noisy.lean | grep -v '^Monitored/Noisy/Statement.lean'
```

## Checking axioms

No source file has a `sorry` or a global `axiom`, and every headline theorem prints only
`[propext, Classical.choice, Quot.sound]` under `#print axioms`. Source files carry no `#print axioms` lines; the
checks live in audit files:

- `RqcLean/Audit.lean` (the core), printed by `lake build RqcLean`;
- `Audit.lean` at the root (project theorems), `lake build Audit`;
- `HeadlineAudit.lean` at the root (all design theorems that the root `README.md` names, and the headline theorems of the other projects), `lake build HeadlineAudit`;
  its output must match `HeadlineAudit.expected`;
- `Designs/K2/BlockEquilibrationAudit.lean`, `lake build BlockEquilibrationAudit`;
- `MiscAudit.lean` at the root (the results in `Misc/`), `lake build MiscAudit`.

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

`INVENTORY.md` (open work and choices made on purpose), `docs/theorems/` (natural-language statements), `docs/RENAMES.md` (old and new
module paths), `CLAUDE.md` (rules and build instructions for agents). `Notes/` holds dated research notes and plans; they are not kept
up to date, and `Notes/archive/` holds the ones that are only a record.

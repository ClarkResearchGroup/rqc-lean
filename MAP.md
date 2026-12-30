# Map of the code

## Folder layout

Libraries are grouped by line of work. For `Monitored/` and `HigherMoment/` the Lake `srcDir` is the group folder, so module names do not
contain the group (`import ExactEntropy`, file `Monitored/ExactEntropy.lean`). The theorems on unitary designs are stated in the library `Results`
and proved in the library `Designs`; there the module names equal the file paths (`import Designs.Model.ErrorStatement`).

| Folder | Libraries |
|---|---|
| `RqcLean/` | the core (below) |
| `Monitored/` | `ExactEntropy`, `EntropyRates`, `Noisy` |
| `Results/` | `Results` (root `Results.lean`): the statements of the design theorems. Index: `Results/README.md` |
| `Designs/` | `Designs` (root `Designs.lean`): their proofs |
| `HigherMoment/` | `BrickworkGap`, `BrauerLevels`, `PathGap` |
| `Misc/` | `Misc` (results that are proved but not on the main line, including the former libraries `PcgLean` and `NewEigenvalues`; module names `Misc.<original module>`, for the design results `Misc.Designs.<module name before 25 Dec 2026>`). Guide: `Misc/README.md` |

Folders of `Results/`:

| Folder or file | Content |
|---|---|
| `Definitions/` | the definitions of approximate designs and of the laws of circuits, and how the definitions are related |
| `Constants.lean`, `ConstantsInternal.lean` | the constants and counts that occur in the statements; what these constants unfold to |
| `SpectralGap.lean` | the spectral gap of every circuit that connects all sites, for every number of copies; for two copies the best constant, which one-dimensional brickwork attains |
| `Strong/Additive/`, `Strong/Relative.lean` | upper bounds for queries to `U`, `Uᵀ`, `U†`, `Ū`, with additive and with relative error |
| `Weak/Additive.lean`, `Weak/AdditiveFromRelative.lean`, `Weak/Relative/` | upper bounds for queries to `U` only |
| `LowerBounds/` | necessary numbers of gates and layers |

Folders of `Designs/`:

| Folder | Content |
|---|---|
| `ApproxDesign/` | proofs of the equivalences between the forms of the definitions of approximate designs (`Results/Definitions/Equivalence.lean`), and of the comparison of strong designs with additive error (`Results/Definitions/AdditiveEquivalence.lean`) |
| `Model/` | the objects that the statements are about, and what follows directly from the definitions: gates, schedules, random edges and matchings, the notions of error used in proofs; `TwoQueries/` for experiments with two queries |
| `Graphs/` | graphs without gates: grids, trees, tilings, packings, colourings, edge weights |
| `Constants/` | bounds on the constants of `Results/`, and constants of intermediate results for `k` copies |
| `Operational/` | the operational definitions are equivalent to the errors used in the proofs; `Coherent/`: queries whose type is chosen in superposition; `AdditiveFromRelative.lean`: additive error from relative error at twice the depth |
| `CutBounds/` | lower bounds on errors from one or several cuts, which upper-bound proofs use |
| `TwoCopies/` | general theory of 2-designs: `VoterReduction/` (two-query experiments reduce to a classical process), `Criteria/` (influence and connectivity), `ConflictCounts/` (independent blocks), `WeightFunction/`, `ConnectedBlocks/` (relative error from connected windows), `MeasurableError/`. Guide: `Designs/TwoCopies/README.md` |
| `KCopies/` | the steps of the `k`-design proof that do not depend on the architecture: averages, pairs of a forward and a conjugate copy, `Step1EntropyGrows/` to `Step8PairsBack/`, and `TwoHalves/` (`cascadeLift`, joining the two halves of a circuit). Guide: `Designs/KCopies/README.md` |
| `Strong/Additive/SecondMoments/` | strong 2-designs per architecture: `Sweeps/`, `RandomEdges/`, `Matchings/`, `Trees/`; `ArchitecturesStatement.lean` has variants of the explicit bounds that are not in `Results/` |
| `Strong/Additive/HigherMoments/` | strong `k`-designs: `Criteria/` (any fixed circuit with enough connected windows), `Sweeps/` (with designed schedules in `Sweeps/Chosen/`), `RandomEdges/`, `Matchings/` |
| `Strong/Relative/` | strong `k`-designs with relative error: one-dimensional brickwork, random matchings, uniformly random pairs; `BurnIn.lean` has the criterion behind the three. `RandomGateGap.lean`: the spectral gap of random gates is the smallest cut up to a constant; `EveryArchitecture.lean`: any fixed circuit and any law of random gates. `FromTwoDesigns/`: independent circuits run one after the other, each only an approximate 2-design: `7.2 k` strong 2-designs form a strong `k`-design (`StrongProof.lean`; one circuit reduces the purities by an exponentially small factor, `SwapDecay.lean`), and the version for 2-designs with an additive error (`AdditiveProof.lean`). `DegreeDecay/`: Theorem 19 of Li for every `q` (two brickwork layers contract traceless operators on `j` copies by a power of `j`), and the depth `n k / log k` for brickwork, matchings and grids |
| `Weak/ConnectedBlocks/` | how many connected blocks make a weak 2-design, for every fixed circuit and for mirrored brickwork, which needs the most: `Statement.lean` has the bounds for relative and additive error side by side; the lower bounds are in `LowerBounds/MirroredBrickwork/` |
| `Weak/Relative/SecondMoments/` | weak 2-designs with relative error: the crossing-rate criterion and its consequences per architecture; `WindowGap.lean`, `BrickworkExtremal.lean`: the best spectral gap for two copies among all circuits that connect `n` sites, which one-dimensional brickwork attains; `SharpWindows/`: the number of connected windows for every fixed circuit, with the sharp coefficient of `log n` |
| `Weak/Relative/HigherMoments/` | weak `k`-designs with relative error: `Steps/` (circuits with independent random steps, `relIndependentSteps`; fixed circuits and random gates are special cases), `Merging/` (the merging inequality and the recursion in the number of copies; `Capped*.lean`, `LevelRecursion.lean`: removing copies when small blocks remain; `ManyRates.lean`: gains at one or several rates; `WindowGap.lean`: the spectral gap of every circuit that connects all sites, from a weight that depends on the size of one block), `Criteria/` (any fixed circuit), `RandomEdges/`, `Matchings/`, `Brickwork/` (depth `k + log(n/ε)`), `ChainGap/` (nearest-neighbour gates on an open chain in any order: the sharp spectral gap for `q ≥ 3` and every `k`, and for `q = 2` and `k ≤ 3`; brickwork attains it), `TwoCopyControl/` (the spectral gap for `k` copies from the one for two copies, for every random circuit: `Schedules.lean` has the average over a random list of gates and its adjoint, `Weight.lean` the weights in the size of a set, `AnyGraph.lean` the comparison on every graph, `FourQubits.lean`, `QubitTwirls.lean`, `QubitWeight.lean` the exponent 0.42 for qubits, from bounds for two gates in a row, `Line.lean` the equality on an open chain), `EveryCircuit/` (any fixed circuit with `C(q) (k + log(n/ε))` disjoint windows, `relKDesignLinear`; `Reading*.lean`, `Frontier*.lean`: how the gates of one window are read backwards), `OneCopy/` (the Casimir operator of a set of sites, the average over one gate, and the recursion that removes one copy at a time, for `EveryCircuit/`). `RandomEdges/Boundary.lean`, `RandomEdges/MatchedCut.lean`, `Criteria/Boundary.lean`, `BoundaryExamples.lean`: bounds through the boundaries of all sets, where a set counts with at most `log 2k` sites; `Criteria/Boundary.lean` is for fixed circuits, with weights of the gates of a window that may depend on the set |
| `LowerBounds/` | proofs of lower bounds on designs that no upper-bound proof uses, one folder per theorem. Guide: `Designs/LowerBounds/README.md` |

## The libraries

Each library has a root file (`RqcLean.lean`, `Monitored/ExactEntropy.lean`, ...) and is a `lean_lib` in `lakefile.toml`.
`lake build` builds all of them except `Misc`, which is not a default target (`lake build Misc`). Two parts of `Designs` can be built alone:
`lake build Designs.LowerBounds` and `lake build Designs.Strong.Additive.SecondMoments.Trees`.
Projects with their own README describe their layout there.

| Library | Folder | Content | Imports |
|---|---|---|---|
| `RqcLean` (namespace `Rqc`) | `RqcLean/` | The core, a library of Haar moments: Haar integration on `U(d)` (and on `U(ι)` for any finite index type) with one conjugation API `cj U X = U X U†`; twirls of degree 1 and 2, degree-3/4 moment tables, the degree-`k` Weingarten calculus; coupling bound for variances on `U(d)`; Harish-Chandra's formula and the Pieri rule for power sums; matrix analysis (spectral frames, Loewner order, matrix logarithm, Klein's inequality, bicommutant theorem); partial traces and local gates; Markov chains driven by i.i.d. gates; Kraus maps; quantum relative entropy and Jensen–Shannon divergence with conditional expectations; scalar analysis (entropy, KL, Gronwall). Guide: `RqcLean/README.md` | Mathlib |
| `ExactEntropy` | `Monitored/ExactEntropy/` | Entropy of the weakly monitored walk `W_t = U_t B ⋯ U_1 B`: mean to `O(1/d)`, variance, concentration, convergence in probability. Guide: `Monitored/ExactEntropy/README.md` | `RqcLean` |
| `EntropyRates` | `Monitored/EntropyRates/` | The mean entropy to second order (exact `1/d²` coefficient) and the concentration bounds that use it. A leaf: on the main line only the audit files import it. Guide: `Monitored/EntropyRates/README.md` | `RqcLean`, `ExactEntropy` |
| `Noisy` | `Monitored/Noisy/` | Random compositions of a Kraus family: exact second moments, purity and noise-floor bounds, Born/forced measure transfer, and Theorem A (the moment hierarchy, `Monitored/Noisy/TheoremA/`) | `RqcLean`, `Monitored/ExactEntropy/Statement.lean` (Mathlib-only) |
| `Results` | `Results/` | The statements of the design theorems, as definitions `Foo : Prop`, with their definitions and constants. The proof of `Foo` is the theorem `foo` in `Designs/`; `HeadlineAudit.lean` pairs all of them. Guide: `Results/README.md` | Mathlib, files of `Designs/` whose name ends in `Statement` |
| `Designs` | `Designs/` | Unitary designs from random circuits: additive and relative error, two copies and `k` copies, upper and lower bounds. Folders above. Namespaces are those of the former libraries (`StrongDesign`, `StrongKDesign`, `BlockEquilibration`, `ApproxDesign`). Guides: `Designs/TwoCopies/README.md`, `Designs/KCopies/README.md`, `Designs/LowerBounds/README.md`, `Designs/Strong/Additive/SecondMoments/Trees/README.md` | `RqcLean`, `Results` (single files), `PathGap` (only `Designs/KCopies/Step2GatesToRegion/{PathGapValue, RegionNorms}.lean`), `Monitored/ExactEntropy/Statement.lean` (only `Designs/TwoCopies/ConnectedBlocks/`) |
| `BrickworkGap` | `HigherMoment/BrickworkGap/` | Parts of arXiv 2411.13739: the co-deranged characterization of the Weingarten matrix and supporting lemmas. The spectral gap itself is in `PathGap`. Guide: its `README.md` | `RqcLean` |
| `PathGap` | `HigherMoment/PathGap/` | Spectral gap of the path Hamiltonian of two-site Haar twirls: for `q ≥ 2` it is `1 − (2q/(q²+1)) cos(π/n)` on `n ≥ 2` sites at every order `t ≥ 2`, and the infimum over `n` is `(q−1)²/(q²+1)`; the brickwork layer operator minus the global twirl has norm `(2q/(q²+1)) cos(π/n)`. Exception: for `q = 2`, `n = 3`, `t ≥ 4` both are `1/2`. Guide: its `README.md` | `RqcLean` |
| `BrauerLevels` | `HigherMoment/BrauerLevels/` | Brauer levels of moment operators: new eigenvalues live on the top level; block-adapted bases. Guide: its `README.md` | `RqcLean`, `BrickworkGap` |
| `Misc` | `Misc/` | Results that are proved and still compile but are not on the main line: superseded by an asymptotically better result elsewhere, side projects (the perfect-matching ensemble `PcgLean`, `NewEigenvalues`), general theory that the main line does not use (`AdaptiveTests`), unfinished parts. Not a default target. Guide: `Misc/README.md` | `RqcLean` and the main-line libraries; nothing imports it |

## How they relate

- **`EntropyRates` is a leaf.** On the main line only `Audit.lean` and `HeadlineAudit.lean` import it; four files in `Misc/EntropyRates/` do too. `Theorem4`, stated in
  `ExactEntropy/Statement.lean`, is proved in it, so checking its axioms needs `import EntropyRates`. The proofs of
  `Theorem3`, `Theorem3'`, `TheoremConc` and `TheoremConc2` are in `Misc/EntropyRates/`, their statements in
  `Misc/ExactEntropy/`.
- **`Results/` and the Statement files are the audit surface.** The design theorems are stated in `Results/`; the other projects state
  their headline theorems in `*Statement*.lean` files. Both import only Mathlib and other Statement files, and define every object from
  scratch, so a reader checks what is proved by reading Mathlib-only files and running `#print axioms`. The Statement files of `Designs/`
  have the definitions that `Results/` uses and the statements of intermediate results. The proofs bridge to the core, mostly by `rfl`
  (for example `ExactEntropyStatement.haar_eq : haar = Rqc.haarU`). Statement files that moved to `Misc/` are not part of the audit surface of the main line.

## Layout rules

- **Projects import the core; the core imports no project.** `RqcLean/` imports only Mathlib: never a project file, and never a
  Statement file.
- **Module names.** In `Results`, `Designs`, `RqcLean` and `Misc` a module name is the file path. In `Monitored/` and `HigherMoment/` the `srcDir` is the
  group folder, so module names omit the group (`import ExactEntropy`, not `Monitored.ExactEntropy`). Docstrings give paths relative to the
  repository root. `lakefile.toml` is the authority on libraries and default targets.
- **`Results/` holds the statements of the design theorems and nothing else.** No `theorem` or `lemma`. A file imports Mathlib, `Results`,
  and files of `Designs/` whose name ends in `Statement`. No file imports the umbrella `Results` except the audits.
- **Folders of `Results/`** say what is proved: queries, kind of error, second or higher moments, then how the schedule is generated.
  Degree, expansion and diameter are hypotheses, not folders.
- **A constant or count that occurs in a statement** is in `Results/Constants.lean`, or next to its theorem if only one file uses it. What it
  unfolds to is in `Results/ConstantsInternal.lean`.
- **A new design theorem** gets its statement `Foo : Prop` in `Results/`, its proof `foo` in `Designs/`, the pair in `HeadlineAudit.lean`,
  and a line in `Results/README.md`. A variant or an intermediate result is stated in `Designs/`, in a Statement file or next to its proof.
- **Folders of `Designs/`.** The order `Model`, `Graphs`, `Constants`, `TwoCopies`, `KCopies`, then `Strong` and `Weak`, is the order in which to
  read. The general folders (`Model`, `Graphs`, `Constants`, `Operational`, `CutBounds`, `KCopies`, `TwoCopies`) import nothing from `Strong/` or
  `Weak/`, with two exceptions: `Designs/Operational/RelativeForms.lean` imports `Weak/Relative/SecondMoments/ChannelComparison` (the two-copy moment
  operators are defined in a Statement file there), and `Designs/Model/MinCutDefsStatement.lean` imports
  `Strong/Additive/HigherMoments/RandomEdges/Law/ConstantsStatement`. Among the general folders the reading order is not the import order. Further rules:
  `Designs/TwoCopies/` imports nothing from `KCopies/`, `Strong/`, `Weak/` or `LowerBounds/`; no file outside them imports
  `Designs/LowerBounds/` or `Designs/Strong/Additive/SecondMoments/Trees/`, except the umbrella files, the audit files and `Misc`.
  `HigherMoment/` is a separate line of work; the only imports from it are those of `PathGap` in
  `Designs/KCopies/Step2GatesToRegion/PathGapValue.lean` and `RegionNorms.lean` (`Misc` may import it too).
- **File names in `Designs/`.** A folder per topic, and a file name that says what the file proves; a file with the definitions and
  intermediate statements of a folder is called `Statement.lean`. No two paths differ only in upper and lower case.
- **Definitions of approximate designs.** They are in `Results/Definitions/`: `Designs.lean`, `DesignVariants.lean`,
  `CoherentDesigns.lean` (query types chosen in superposition; proofs in `Designs/Operational/Coherent/`), `AdditiveError.lean` (the diamond
  norm for parallel queries, each of any type), and `Laws.lean`,
  `ScheduleLaw.lean` for the laws of circuits. The proofs of the equivalences are in `Designs/ApproxDesign/`. The other notions of error (`SErrLe`, `MeasErrLe`,
  `WeakRelLe`, Choi matrices, two-copy channels) are intermediate forms for proofs.
  A theorem in `Results/` is stated with `IsStrongDesign`, `IsCoherentDesign`, `IsWeakDesign`, `IsRelativeDesign` or `IsStrongRelativeDesign`; its proof ends with
  an equivalence from `Designs/Operational/{Strong, Relative, Graph}.lean`. The `k`-designs with additive error in
  `Results/Strong/Additive/HigherMoments/` are coherent (`IsCoherentDesign`), and their proofs end with the two-block lift
  `ApproxDesign.isCoherentDesign_of_measure`; the 2-designs that they assume are stated with the weaker `IsStrongDesign`. Exceptions, with the notion they use:
  - the criteria for two copies in `Results/Strong/Additive/SecondMoments/Criteria.lean`, and `TreeDesignLower`: the advantage of two-query
    experiments; `RelativeCriterion`, `RelativeConverse`: the two-copy channel;
  - `AdditiveOfRelativeRoundTrip`, `AdditiveOfRelativeCircuit`, `AdditiveOfRelativeDepth`: the conclusion is `DiamondLe`, because the proof
    covers only parallel queries;
  - `CascadeLift`: `AFwdLe`; `WindowsKDesign`, `ProfileK2`, `SweepSharpDesign`: a condition on two copies (`K2Windows`, `K2Tiled`),
    which is itself stated with `IsStrongDesign`;
  - `MixedRandomBound`, `MixedFixedBound`, `RelRandomEdgeOrderLower`, `ChainRelLower`: `SecRelUpper`, because they need less than a design;
    `GridDBrickworkDepthLower`: `tau`.
  - `WindowGap`, `WindowProductGap`, `RandomGateGap`, `RandomGateGapUpper`, `TwoCopyWindowGap`, `TwoCopyWindowProductGap`, `BrickworkTwoCopyNorm`, `BrickworkExtremalTwoCopies`
    (`Results/SpectralGap.lean`): the average `moment` and the Hilbert–Schmidt norm, because they bound a spectral gap and are not statements
    about designs.
- **Trees.** The detailed results on random edges of complete trees go in `Designs/Strong/Additive/SecondMoments/Trees/`; tree bounds that follow directly from a
  general theorem stay with that theorem.
- **Lower bounds.** The proof of a lower bound on a design goes in `Designs/LowerBounds/`, one folder per theorem, and its statement in
  `Results/LowerBounds/`. A theorem that gives the exact order, with both bounds, may be stated with the upper bounds (`RelRandomEdgeOrder`,
  `MatchingRelOrder`, `BrickworkRelOrder`). Only the audit files and `Misc` import the proofs. A lower bound that an upper-bound proof uses goes in `Designs/CutBounds/` or
  stays with that proof (for example `Designs/CutBounds/OneCut.lean`), and tree bounds stay in `Designs/Strong/Additive/SecondMoments/Trees/`.
- **`Misc/`** holds results that are proved but not on the main line: superseded ones, side projects, unfinished parts. It is divided
  by topic: everything about unitary designs is in `Misc/Designs/<library before 25 Dec 2026>/`, the general theory of adaptive tests in
  `Misc/AdaptiveTests/`, core files that no main-line result uses in `Misc/RqcLean/` (module `Misc.RqcLean.<Path>`), and the other
  libraries keep one folder each. Module names are `Misc.Designs.<module name before 25 Dec 2026>` for the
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
grep -rn --include="*.lean" "import EntropyRates" RqcLean Monitored/ExactEntropy Monitored/Noisy Designs Results HigherMoment
grep -rn --include="*.lean" "^import Designs.Strong.Additive.SecondMoments.Trees" RqcLean Monitored HigherMoment Designs | grep -v "^Designs/Strong/Additive/SecondMoments/Trees"
grep -rn --include="*.lean" "^import Designs.LowerBounds" RqcLean Monitored HigherMoment Designs | grep -v "^Designs/LowerBounds"
grep -rnE --include="*.lean" "^import Designs.(KCopies|Strong|Weak|LowerBounds)" Designs/TwoCopies
grep -rnE --include="*.lean" "^import Designs\.(Strong|Weak)\." Designs/{Model,Graphs,Constants,Operational,CutBounds,KCopies,TwoCopies} | grep -vE "^Designs/(Operational/RelativeForms|Model/MinCutDefsStatement).lean"
grep -rnE --include="*.lean" "^import Designs$" RqcLean Monitored HigherMoment Results Designs Misc
grep -rhn '^import' Results | grep -vE 'import (Mathlib|Results|Designs\..*Statement$)'
grep -rnE '^(theorem|lemma|axiom)' Results
grep -rn --include="*.lean" '^import Results$' . | grep -v 'Audit.lean'
for p in $(sed -n 's/^example : \([^ ]*\) .*/\1/p' HeadlineAudit.lean); do n=${p##*.}; grep -rqE "^def $n( |\$)" Results || echo $p; done
grep -rn --include="*.lean" "^import Misc" RqcLean Monitored Results Results.lean Designs Designs.lean HigherMoment
grep -rnE --include="*.lean" "^import (Misc.Designs|Designs)" Misc/AdaptiveTests Misc/RqcLean
grep -rn '^import ExactEntropy' Monitored/Noisy Monitored/Noisy.lean | grep -v '^Monitored/Noisy/Statement.lean'
```

## Checking axioms

No source file has a `sorry` or a global `axiom`, and every headline theorem prints only
`[propext, Classical.choice, Quot.sound]` under `#print axioms`. Source files carry no `#print axioms` lines; the
checks live in audit files:

- `RqcLean/Audit.lean` (the core), printed by `lake build RqcLean`;
- `Audit.lean` at the root (project theorems), `lake build Audit`;
- `HeadlineAudit.lean` at the root, `lake build HeadlineAudit`: for every statement in `Results/`, a check that the theorem of `Designs/`
  proves exactly this statement, and its axioms; also the axioms of the headline theorems of the other projects. Its output must match
  `HeadlineAudit.expected`;
- `Designs/TwoCopies/ConnectedBlocksAudit.lean`, `lake build Designs.TwoCopies.ConnectedBlocksAudit`;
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

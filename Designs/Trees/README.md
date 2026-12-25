# Strong 2-designs from random edges of the complete d-ary tree

This library is separate from the main line: only the audit files and `Misc` import it. The tree itself is defined in
`Designs/Architectures/Tree/GraphStatement.lean`. Tree bounds that follow from the general theorems are on the main line:
`twoDesignWeakTree` (`Designs/Architectures/TwoDesignStatement.lean`), `rowTree` and `rowDaryTree`
(`Designs/Architectures/Sweeps/`). The lower bound `treeSlowDesign` for repeated sweeps is in `Designs/LowerBounds/TreeSlow/`.

Five theorems, on the tree of degree `d` and height `H` with `n` sites (paper proof:
`Notes/13_12_tree_upper_bound_proof.tex`; lower bound: `Notes/13_12_crossing_lower_bound.tex`, Theorem 7).

- `treeVoterFill` (`DesignProof.lean`): from any single active site, the voter chain fills the tree within `treeTau`
  gates with probability at least 2/5, if `d ≥ 200 (q² + 1) H log d`.
- `strongDesignTree` (`DesignProof.lean`): hence `100 · treeTau · log(n/ε)` random edges give a strong 2-design.
- `treeVoterLower` (`Lower.lean`): for `d ≥ 8 q⁴`, a lower bound on the fill time. Of the files in the first table below it
  uses only the tree and `Chain/Basic`.
- `treeDesignLower` (`DesignLower.lean`): hence, for `d ≥ 8 q⁴`, a lower bound on the number of gates of a strong 2-design.
- `strongDesignTreeModerate` (`Hit/Design.lean`): for moderate degree (`q = 2` and `2 ≤ d ≤ 22`, or
  `(q² + 1 + d)² < d q⁴`), `C n H (log (H + 2))^a log(n/ε)` random edges give a strong 2-design, with `C` and `a`
  depending only on `q` and `d` (not explicit). Its proof does not use the other four theorems.

Both design theorems use `influenceBlocks`, a corollary of the influence and connectivity criteria
(`Designs/K2/StrongDesign/CoreStatement.lean`), through
`annAdvantage_le_of_hit` (`Designs/K2/StrongDesign/Core/RandomEdgeHit.lean`). The version of `strongDesignTree` with
constant `5/2`, proved by restarting the chain, is `strongDesignTreeSharp` (`Misc/Designs/Sharpenings/`).

The statements are in the `*Statement.lean` files of this folder.

## Upper bound for many children, step by step

A site is *established* once enough of its children are; a star (site of height 1) once 11/20 of its leaves have been
active at the same time.

| Folder | Step |
|---|---|
| `Architectures/Tree/Graph.lean`, `Chain/` | The tree; the chain on a subtree as a function of independent gate words; restarting it at a descendant |
| `Star/` | A star started from its centre fills with probability at least 18/25; established sites stay good (`Est`) |
| `Active/` | Good sites are active a constant fraction of the time |
| `FirstLife/` | A seeded site soon establishes some descendant `m` levels down |
| `Pulse/` | Activity of that descendant climbs back and seeds most children (`Main`), which then establish the site (`Spread`) |
| `Recursion/` | One step of the recursion, and the induction over heights: `budget_seed_est` |
| `Scales/` | Closed form of the recursive time scale; consequences of the size condition on `d` |
| `Fill/` | From one established site up to the root (`Climb`), down to every site (`Compl`), then to full activity (`Absorb`) |
| `Design.lean` | Puts the bounds together: the fill time |
| `DesignProof.lean` | `strongDesignTree`, from the fill time through the core criteria (`annAdvantage_le_of_hit`) |

## Moderate degree, step by step

The chain runs in continuous time, so that disjoint branches are independent
(`Designs/Trees/Local/`).

| File | Step |
|---|---|
| `Hit/Cert.lean` | A star certificate: one step along a path has growth rate `d g² > 1`; a rational table for `q = 2` |
| `Hit/Geometry.lean` | Blocks (all sites `i` levels below a site), and routes between any two sites through disjoint branches |
| `Hit/Survive.lean` | `local_survival`: an active site stays recurrently active in its own branch for a time proportional to its height |
| `Hit/Hitting.lean` | `tree_hitting`: activity moves from block to block, so every site activates every other by one common time |
| `Hit/Design.lean` | The same bound at a fixed number of gates (`tree_hitting_gates`), then the core criteria (`annAdvantage_le_of_hit`) |

General facts about independent words that the proof uses are in `RqcLean/Probability/IID*.lean`.

## Voter-chain tools

These hold for random edges of any graph.

| File | Content |
|---|---|
| `FirstMoment.lean` | occupation and hitting probabilities bounded by a linear recursion |
| `QuietBranch.lean` | the crossing bound: how likely the chain is to follow a path when the side branches along it rarely return activity to it; used by `Lower.lean` |
| `Local/` | the annealed voter in continuous time, restricted to a region with killing at its boundary: `Semigroup` (comparison and independence of disjoint regions), `Resolvent` (maximum principle), `Star` (one step along a path from a finite certificate), `BlockStep` (many active sources activate most of a block of targets), `Poisson` (continuous time as an average over a Poisson number of gates), `PoissonFixed` (`hit_fixed_of_poisson`: a hitting bound in continuous time gives one at a fixed number of gates) |

# Strong 2-designs from random edges of the complete d-ary tree

Three theorems, on the tree of degree `d` and height `H` with `n` sites (paper proof:
`Notes/13_12_tree_upper_bound_proof.tex`; lower bound: `Notes/13_12_crossing_lower_bound.tex`, Theorem 7).

- `treeVoterFill` (`DesignProof.lean`): from any single active site, the voter chain fills the tree within `treeTau`
  gates with probability at least 2/5, if `d ≥ 200 (q² + 1) H log d`.
- `strongDesignTree` (`DesignProof.lean`): hence `(treeTau + 1)(5/2 log(n/ε) + 1)` random edges give a strong 2-design.
- `treeVoterLower` (`Lower.lean`): a lower bound on the fill time. Independent of everything below except `Graph` and
  `Chain/Basic`.

The definitions and statements are in the four `*Statement.lean` files.

## Upper bound, step by step

A site is *established* once enough of its children are; a star (site of height 1) once 11/20 of its leaves have been
active at the same time.

| Folder | Step |
|---|---|
| `Graph.lean`, `Chain/` | The tree; the chain on a subtree as a function of independent gate words; restarting it at a descendant |
| `Star/` | A star started from its centre fills with probability at least 18/25; established sites stay good (`Est`) |
| `Active/` | Good sites are active a constant fraction of the time |
| `FirstLife/` | A seeded site soon establishes some descendant `m` levels down |
| `Pulse/` | Activity of that descendant climbs back and seeds most children (`Main`), which then establish the site (`Spread`) |
| `Recursion/` | One step of the recursion, and the induction over heights: `budget_seed_est` |
| `Scales/` | Closed form of the recursive time scale; consequences of the size condition on `d` |
| `Fill/` | From one established site up to the root (`Climb`), down to every site (`Compl`), then to full activity (`Absorb`) |
| `Design.lean` | Puts the bounds together and applies the general restart theorem |

General facts about independent words that the proof uses are in `RqcLean/Probability/IID*.lean`.

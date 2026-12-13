# Brief: lightcone lower bound for strong 2-designs (StrongDesign)

## Goal

Formalize the matching lower bound to the StrongDesign depth theorems: if some site's lightcone does not cover all
`n` sites, the circuit is far from a strong 2-design (constant advantage, at least `3/4`). Then derive the depth
corollaries: D-dimensional grids need depth `Ω(n^{1/D})`, and bounded-degree graphs need depth `Ω(log n)`. The README
says strong-design depths are "controlled by lightcone size" and that grids "need" `O(n^{1/d})`. At present only the
upper bounds are in Lean; the note `note/strong_additive.md` says "tight (lightcone)" without proof.

## Argument (paper)

Setting and names as in `SecondMoment/StrongDesign/Statement.lean`: `circuitKernel S` is the Pauli-string chain
`K_S`, `haarKernel` is uniform on non-identity Pauli strings, `tau S = max_{P ≠ I} TV(K_S(P,·), K_H(P,·))`.

1. **Support stays in the lightcone.** Define the backward lightcone `LC_S(y)` of site `y`: process the gates in the
   order in which the chain applies them (`K_S = K_{e_L} ⋯ K_{e_1}`, so the last gate is processed first; check this
   against `circuitKernel`). Start from `{y}`, and whenever a gate meets the current set, add both of its sites. A
   gate kernel `K_e` changes a string only on `e`, and only if the string is non-identity on `e`. So
   `K_S(P, P') > 0` implies `supp P' ⊆ LC_S(supp P)`. The existing `suppKernel` / `SupportLumping` machinery may
   already contain most of this.
2. **Counting.** Take `P` = a single-site non-identity Pauli at `y`, and set `A = LC_S(y)`. If `A ≠ univ`, then
   `K_S(P, ·)` puts all its mass on strings supported in `A`, and the uniform law gives those strings mass
   `(q^{2|A|} − 1)/(q^{2n} − 1) ≤ q^{−2}`. Hence `TV ≥ 1 − q^{−2} ≥ 3/4`, so `tau S ≥ 3/4`.
3. **To an experiment.** Through `Theorem1Mixed` (an experiment attains `tauFor`), some two-query experiment has
   advantage `≥ 3/4`. The same holds with `rev S` and forward lightcones.
4. **Depth corollaries.**
   - Graph `G` and a schedule of `R` layers whose gates are edges of `G`, each site in at most `m` gates per layer:
     the lightcone after `R` layers is contained in the ball of radius `mR`. So `R < diam(G)/(m)`, or more carefully
     `mR < ecc(y)` for some `y`, gives advantage `≥ 3/4`.
   - On the `L^D` grid, `diam = D(L−1)`, so depth `Ω(n^{1/D})` is necessary.
   - With maximum degree `Δ`, a ball of radius `r` has at most `Δ^r`-ish sites, so depth `Ω(log n / log Δ)` is
     necessary. State whichever form is cleanest; the grid version (matching `GridStatement.lean`) and the
     bounded-degree version (matching `TheoremWTau`) are the two that pair with existing upper bounds.

## Deliverables

- A new Statement file (Mathlib-only, plus `Statement.lean`), e.g. `LightconeStatement.lean`, with:
  - `LightconeLowerBound` (step 2: `∃ y, LC_S(y) ≠ univ → 3/4 ≤ tau S`, or the sharper `1 − q^{−2}`);
  - `LightconeExperiment` (step 3);
  - one or two depth corollaries (step 4).
- Proofs in new files. Add each headline to the root `Audit.lean` and check that it prints
  `[propext, Classical.choice, Quot.sound]`.
- One line in `SecondMoment/StrongDesign/README.md` listing the new Props. Do not edit `README.md` at the repo root.

## Rules

Read `CLAUDE.md` first (Lean on PATH, conventions: no `sorry`, no `axiom`, no `maxHeartbeats`, no `private` in the
core). Do not change existing Statement files. Commit on `main` (allowed in this repo) after `lake build StrongDesign`
and `lake build Audit` pass.

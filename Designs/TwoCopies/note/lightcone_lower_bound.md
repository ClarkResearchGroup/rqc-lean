# Lightcone lower bound for strong 2-designs

If some site's backward lightcone does not cover all `n` sites, the circuit is far from a strong 2-design:
`τ(S) ≥ 1 − q^{−2} ≥ 3/4`. Consequently `D`-dimensional grids need depth `Ω(n^{1/D})` and bounded-degree
architectures need depth `Ω(log n)`, matching the upper bounds of the depth theorems. Formalized in
`Designs/Model/TwoQueries/LightConeStatement.lean` / `Designs/TwoCopies/VoterReduction/LightConeProof.lean`.

## Argument

Setting and names as in `Designs/Model/TwoQueries/Statement.lean`: `circuitKernel S` is the Pauli-string chain
`K_S`, `haarKernel` is uniform on non-identity Pauli strings, `tau S = max_{P ≠ I} TV(K_S(P,·), K_H(P,·))`.

1. **Support stays in the lightcone.** Define the backward lightcone `LC_S(y)` of site `y`: process the gates in the
   order in which the chain applies them (`K_S = K_{e_L} ⋯ K_{e_1}`, so the last gate is processed first). Start from `{y}`, and whenever a gate meets the current set, add both of its sites. A
   gate kernel `K_e` changes a string only on `e`, and only if the string is non-identity on `e`. So
   `K_S(P, P') > 0` implies `supp P' ⊆ LC_S(supp P)`.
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
     necessary. The upper bound that matches the grid version is `TwoDesignBrickwork`
     (`Results/Strong/Additive/SecondMoments/Sweeps/Architectures.lean`); the one for bounded degree is `TheoremWTau`
     (`Designs/Model/TwoQueries/WeightStatement.lean`), for maximum degree `Δ < q² + 1`.

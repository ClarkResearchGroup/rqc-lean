# Theorem statements

Natural-language statements of the main formalized results, one LaTeX document per line of work. Each theorem names
the Lean proposition it paraphrases and the file that states it. The index of the design theorems is
[`Results/README.md`](../../Results/README.md).

| Document | Contents |
|---|---|
| [designs.tex](designs.tex) | Unitary 2-designs from random circuits: relative-error designs (window count, domain walls, brickwork, random edges); strong designs in measurable error (explicit bounds per architecture, domain-wall and random-edge upper bounds, variants, lightcone lower bounds) |
| [strong_k_designs.tex](strong_k_designs.tex) | Strong and weak `k`-designs: random edges of a graph, fixed circuits (repeated sweeps, brickwork, designed schedules, random matchings, arbitrary architectures), strong designs with relative error (random matchings, one-dimensional brickwork), lower bounds, weak designs with relative error (circuits with independent steps, with fixed circuits and random gates as special cases) |
| [monitored.tex](monitored.tex) | Weakly monitored circuits: entropy of the random walk (mean, second order, concentration, limit) and the moment hierarchy of the noisy model (Theorem A) |
| [higher_moments.tex](higher_moments.tex) | Higher moments: Brauer filtration, new eigenvalues on the top level, block-adapted basis; exact spectral gap of one-dimensional random circuits |

The Lean names do not depend on the file, so a path that has gone stale can be recovered by searching for the name. `../RENAMES.md` lists the moves.

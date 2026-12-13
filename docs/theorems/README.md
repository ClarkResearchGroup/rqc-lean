# Theorem statements

Natural-language statements of the main formalized results, one LaTeX document per line of work. Each theorem names
the Lean proposition it paraphrases and the Statement file that states it.

| Document | Contents |
|---|---|
| [designs.tex](designs.tex) | Unitary 2-designs from random circuits: relative-error designs (window count, domain walls, random edges); strong designs in measurable error (domain-wall and random-edge upper bounds, variants, lightcone lower bounds) |
| [monitored.tex](monitored.tex) | Weakly monitored circuits: entropy of the random walk (mean, second order, concentration, limit) and the moment hierarchy of the noisy model (Theorem A) |
| [higher_moments.tex](higher_moments.tex) | Higher moments: Brauer filtration, new eigenvalues on the top level, block-adapted basis |

Statement files that moved to `Misc/` (see [Misc/README.md](../../Misc/README.md)) are still cited by their old group-relative path in these documents, for example `BlockEquilibration/WallCostStatement.lean` is now `Misc/BlockEquilibration/WallCostStatement.lean`; the module names are `Misc.<old module>` and the Lean names are unchanged.

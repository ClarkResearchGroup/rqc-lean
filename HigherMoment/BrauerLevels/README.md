# BrauerLevels

Lean formalization of the note *Brauer levels, new eigenvalues, and block-adapted bases for moment
operators of random circuits* (`note/main.tex`). It builds on `BrickworkGap/Coderanged` (Theorem 34
of arXiv 2411.13739), whose definitions it reuses.

Every result of the note except those listed under "Not formalized" is proved, with (F3),
Schensted's theorem and (H) as explicit hypotheses where the note's status list needs them. A default
target (`lake build BrauerLevels`); headline axioms are printed by `lake build Audit`. The `q < t` results of §5 (`SmallQ/`) are in `Misc/BrauerLevels/SmallQ/` (module `Misc.BrauerLevels.SmallQ.*`; `lake build Misc`, axioms in `MiscAudit`); the main Brauer-level theorems do not use them.

## Layout

| Part | Note | Directory |
|---|---|---|
| Conventions: `incl` (`S_t ⊂ S_{t+1}` fixing the last point), deletion `del`, `cyc` | Conventions | `PermDefs.lean` |
| Abstract towers, Brauer levels, Theorem 1.5 (new eigenvalues live on the top level) | §1 | `Levels/` |
| Configuration model: cycle identity, `ι`/`Tr`, `P_π`, Lemma 2.4 (levels by matchings), Prop. 3.1 | §2–3 | `Config/` |
| Block-adapted basis, Theorem 4.1 | §4 | `Generic/` |
| `q < t`: evaluation picture, strata, no-go results | §5 | `Misc/BrauerLevels/SmallQ/` |
| Prop. strata (c): `Ŷ_π = Y_π` for `q ≥ t` (joins §4 and §5; §5 reuses §4's `genU`, `blockCfg`) | §5 | `Misc/BrauerLevels/SmallQ/GenericStatement.lean`, `.../Generic.lean` |

Each part has a `Statement.lean` that imports only Mathlib, `PermDefs.lean`, other Statement files and
`BrickworkGap/Coderanged/Statement.lean`; those of `Config/` and `Generic/` also import `Config/Defs.lean`, which defines objects that occur in
the statements (`L`, `R`, `iota`, `Tr`, `coinc`, `coderanged`, …). These files together are the audit surface. Headline theorems go into
`../../Audit.lean`.

## Design decisions

- **Index shift.** The note's step `t-1 → t` is `t → t+1` in Lean, so that no `t - 1` appears on `ℕ`.
- **Integer `q` only.** The note allows a real `q > t-1` in the configuration model, which needs the
  quotient `ℂ^{C_t}/rad G_t`. Here `q` is a natural number and the configuration space is the span of
  the permutation product states inside the operator model (`BrickworkGap.permSpan`), so no quotient
  is needed. For integers, `q > t-1` is `t ≤ q`, where fact (F2) is
  `BrickworkGap.permStateN_linearIndependent` (proved). The real-`q` extension is not formalized.
- **External facts.** (F1) is not used (it only identifies `P_e` with a Haar gate). (F3) and the
  hypothesis (H) enter as explicit hypotheses of the statements that need them.

## Formalized

Each Prop is proved by the theorem of the same name in lower camel case (`GenericY` by `genericY`).
"All `q`" means every integer `q : Fin N → ℕ`; "`q ≥ t`" means `t ≤ qₓ` at every site.

| Note | Lean Props | Hypotheses and notes |
|---|---|---|
| Lemma 1.4, Thm. 1.5 (§1) | `Levels/Statement.lean`: `TopLevelChar`, `LevelsInvariant` … `RootMultiplicityTop`, `LevelPartCharpolyDvdSharp` | abstract towers; the sharp exponent needs (A2) |
| §2.1 moment operators | `Config/MomentStatement.lean`: `MomentAdmissible`, `MomentNewEigenvalues`, … | any finite measure on `U(D)` |
| Lemma cyc, Cor. adj, Lemma Padm, Lemma Jcomb, Remark (first equality) | `Config/Statement.lean`: `ConfigA2`, `ConfigTrEq`, `ConfigPadm`, `ConfigJcomb`, `ConfigJOne`, `ConfigTop` | all `q`; Lemma cyc is `cyc_incl_inv_mul` etc. in `Config/Cycles.lean` (no Prop) |
| Prop. split (a)–(c) | `SplitProjComm`, `SplitSupInf`, `SplitOrth`, `SplitActive`, `SplitActiveImage`, `SplitPImage`, `SplitKill`, `SplitAlgebra`, `WEqSpan`, `UEqSpan` | all `q`; restriction to isotypic components not formalized |
| (F2) | `GenericF2` | proved for `q ≥ t` (from `BrickworkGap.permStateN_linearIndependent`), not assumed |
| Thm. 4.1 (a), (b) | `GenericDual`, `GenericBasisA`, `GenericProjDual` | `q ≥ t` |
| Thm. 4.1 (c) | `GenericBlockCfg`, `GenericGramOne`, `GenericGramBlock`, `GenericClosedForm`, `GenericClosedFormBeta` | Gram factorization for all `q`; closed forms for `q ≥ t` |
| Thm. 4.1 (d)–(f) | `GenericY`, `GenericSum`, `GenericBasisBeta`, `GenericKernel` | `q ≥ t` |
| Thm. 4.1 (g) | `GenericEquivariance` | all `q`; the module isomorphisms `T ≅ ℂ[R]` are not stated separately |
| Prop. ev | `Misc/BrauerLevels/SmallQ/Statement.lean`: `EvInjective`, `EvRange`, `GramKron`, `EvTop`, `EvKernel` | all `q`; image stated as the Gram range, so (F3) is not needed |
| Prop. strata (a), (b) | `StrataSup`, `StrataActive`, `StrataKernel`, `BlockGramKron`, `EvBlockInjective`, `EvBlockRange`, `EvBlockStratum` | all `q`; as for Prop. ev |
| Prop. strata (c) | `Misc/BrauerLevels/SmallQ/GenericStatement.lean`: `StrataGeneric` | `q ≥ t` |
| Prop. nogo | `NoGoMobius`, `NoGoMobiusKernel`, `AdaptedOfStrata` | (H) as the hypothesis `HypH`; the Möbius form `κ^M` and "in each copy" not formalized |
| Prop. site (a), (b) | `SiteDim`, `SiteDisjointLeft`, `SiteDisjointRight` | `q ≥ 1`, resp. `q ≥ 2` |
| Prop. site (c) | `SiteNoAdapted`, `AvoidCountLt`, `SiteDimLtF3`, `SiteNoAdaptedF3`, `CatalanIneq` | (F3) and Schensted enter as the hypothesis `dim 𝒮_s = avoidCount s (q+1)`; `d_t = Cat_t` at `q = 2` not formalized (only the inequality) |

Not formalized: real non-integer `q`; (F1) (not needed: `P_π` is defined directly); (F3), (F3') and
Schensted's theorem (hypotheses only); identification of the range of a Kronecker product with the
tensor product of ranges; the restriction of Prop. split to isotypic components; the Remark on copies
and the `[μ,ν]` labels (L277–288, numerically verified only); the Remark on `e_ab` after Lemma Jcomb
(L203–205, beyond its first equality `ConfigTop`); the Remark after Thm. 1.5 (L109); the numerical
facts at `q = 2` (L374–389); the irreducibility conjecture.

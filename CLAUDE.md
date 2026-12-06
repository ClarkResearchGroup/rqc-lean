# rqc-lean

Orientation: `README.md` (what the repository contains, headline results), `INVENTORY.md` (inventory and open follow-up work), `RqcLean/README.md` (using the core), `Monitored/ExactEntropy/README.md` (layout of the entropy proofs), `Monitored/EntropyRates/README.md` (second-order results and rate notes), `docs/RENAMES.md` (old to new module paths and namespaces).

## Layout

- **Core `RqcLean/`** (namespace `Rqc`): generic mathematics about Haar-random unitaries, matrices, chains and channels. It imports only Mathlib. `Audit.lean` in it is not imported by the umbrella `RqcLean.lean`.
- **Project libraries** each import the core, have a root file (`<Name>.lean`) and are a `lean_lib` in `lakefile.toml` (which is the authority on the list and on default targets). They are grouped in folders, and each group folder is a `srcDir`, so module names omit the group (`import ExactEntropy`, not `Monitored.ExactEntropy`). Paths in Lean docstrings, including the Statement files, are relative to the group folder.
  - `Monitored/`: `ExactEntropy`, `EntropyRates`, `Noisy`
  - `SecondMoment/`: `PcgLean`, `StrongDesign`, `BlockEquilibration` (with `BlockEquilibrationAudit`)
  - `HigherMoment/`: `BrickworkGap`, `BrauerLevels`, `NewEigenvalues`, `StrongKDesign`
  - A new project goes into the group of its line of work.
- **Import structure.** `EntropyRates` imports `RqcLean` and `ExactEntropy`; nothing imports it except the audit files `Audit.lean` and `HeadlineAudit.lean`. Guard: `grep -rn --include="*.lean" "import EntropyRates" RqcLean Monitored/ExactEntropy Monitored/Noisy SecondMoment HigherMoment` must print nothing. `Noisy` imports exactly one `ExactEntropy` module, the Mathlib-only `Monitored/ExactEntropy/Statement.lean`; guard: `grep -rn '^import ExactEntropy' Monitored/Noisy Monitored/Noisy.lean` has the single hit `Monitored/Noisy/Statement.lean`. Removing that import needs a shared Mathlib-only Statement module, which changes Statement files and is an owner decision. `StrongKDesign` imports `StrongDesign`. `ExactEntropy` and `PcgLean` import no other project. Never import a project file, and never a Statement file, from the core.
- **Statement files.** Each project states its headline theorems in Statement files and bridges them to the core, mostly by `rfl`. Five propositions stated in `ExactEntropy`'s Statement files (`Theorem3`, `Theorem3'`, `Theorem4`, `TheoremConc`, `TheoremConc2`) are proved in `EntropyRates`.
- **Where new lemmas go.** A lemma that does not mention a project's own objects (the walk `W_t`, a Kraus family of `Noisy`, the PCG ring) belongs in `RqcLean`, in the module of its topic (`RqcLean/README.md` section 3 is the module map). Project files keep only project-specific content. Machinery that serves a single paper stays in the project's `Tools/` directory (`Monitored/ExactEntropy/Tools/`, `Monitored/EntropyRates/Tools/`, `Monitored/Noisy/TheoremA/Tools/`,
  `HigherMoment/StrongKDesign/Tools/`).

## Conventions

- Namespace `Rqc`. The public API is flat in `Rqc`; large developments keep a nested namespace (`Rqc.HC`, `Rqc.Spherical`, `Rqc.Poincare`, `Rqc.Cubic`, `Rqc.Weingarten`, ...; see `RqcLean/README.md` section 2).
- One conjugation API: `cj U X = U X U†` (`RqcLean/Haar/Conj.lean`); there is no `cp`. The index-generic `cjι` (`Haar/Conj`), `twirlι` (`Haar/Index`) and `haarι` (`Haar/Basic`) are `rfl`-equal to `cj`, `twirl`, `haarU` on `Fin d`. Markov-operator names are `Rqc.Chain.markovOp` / `markovOpPow` (not `kernel` / `kernelPow`).
- **Adjoint.** The adjoint of a matrix is spelled `Mᴴ` (`Matrix.conjTranspose`) in every statement, definition and proof; `star` only for scalars, vectors and unitary-group elements as such (`star U : UG d`). `Matrix.star_eq_conjTranspose` is not used outside the proof of `Ex_trace_sq_of_P`. `star M` and `Mᴴ` are definitionally equal, so `rfl` bridges work, but `rw` and `simp` see two spellings. Mathlib's `star`-spelled unitary facts are available in `ᴴ` form in `RqcLean/Matrix/Adjoint.lean`. Lemmas about the adjoint of a matrix are named `conjTranspose_*`, not `star_*`. Matrix `star` remains only in the frozen `Monitored/ExactEntropy/Statement.lean`, in the statement and proof of `Ex_trace_sq_of_P` (`Monitored/Noisy/SingleKrausProof.lean`), and in `Monitored/EntropyRates/Covariance/Zeta4Moment.lean`.
- No `private` declarations in the core (project files may use them). No `set_option maxHeartbeats` anywhere: every declaration compiles under the default limit; name the hypotheses of an expensive `linarith` / `nlinarith` with `only [...]`, or split the lemma. Every module starts with a `/-! # Title ... -/` docstring that states its main results.
- No `#print axioms` lines in source files. Core results go into `RqcLean/Audit.lean`, which `lake build RqcLean` compiles and prints; project results go into the root `Audit.lean` (`lake build Audit`). Add a line for each new headline result.
- When you add or remove a core module, regenerate the umbrella `RqcLean.lean`, which has one sorted `import` line per module except `RqcLean.Audit`:
  `find RqcLean -name '*.lean' ! -name Audit.lean | sed 's#\.lean$##; s#/#.#g' | sort | sed 's#^#import #'`

## Rules

- Never introduce a global `axiom`. Every headline theorem prints only `[propext, Classical.choice, Quot.sound]` under `#print axioms`.
- The Statement files import only Mathlib (or other Statement files) and are the audit surface for what is proved. Do not change them without saying so. They are `Monitored/ExactEntropy/{Statement, ConcStatement, ConcThetaFreeStatement, ConcLogFreeStatement, MeanAllTauStatement, Theorem1LimStatement, VarianceConditionalStatement, VarianceUnconditionalStatement, VarianceThetaFreeStatement, VarianceLogFreeStatement}.lean`, `Monitored/Noisy/Statement.lean` and `Monitored/Noisy/TheoremA/Statement.lean`, plus `Monitored/Noisy/TheoremA/Hierarchy.lean` (Mathlib-only definitions that the Theorem A statement uses), and, for the strong `k`-design headline, `HigherMoment/StrongKDesign/{BrickworkGapStatement, BrickworkStatement, ArbStatement, LargeQStatement, MiddleConstStatement, Defs, Hyp}.lean`, for the weak additive `k`-design statements `HigherMoment/StrongKDesign/{WeakStatement, WeakRandomEdgeStatement, WeakLogStatement, WeakLowerStatement}.lean`, for the expander and complete-graph log-depth headlines `HigherMoment/StrongKDesign/{ExpanderLogStatement, Expander/WinStatement}.lean`, for the all-to-all headlines `HigherMoment/StrongKDesign/{AllToAllStatement, AllToAllAnnealedStatement, MiddleArbConstStatement}.lean`, for the routed middle count `HigherMoment/StrongKDesign/{MiddleArbRouteStatement, ArbGapRouteStatement, WeakLogRouteStatement}.lean` (`NarbR`, `weakLogNarbR`), for the middle count without `log n` per pair-removal level `HigherMoment/StrongKDesign/{MiddleArbPinchStatement, ArbGapPinchStatement}.lean` (`NarbP`, `etaArbP`), for the single-log expander headlines with graph windows `HigherMoment/StrongKDesign/ExpanderSingleLogStatement.lean` (`GraphWin`, `SleLarge`, `sleNstar`, `sleRstar`, `sleNmid`, `sleRmid`, `sleEta`, `sleEtaMid` and the other `sle*` constants), for the single-log all-to-all headline `HigherMoment/StrongKDesign/AllToAllWitnessStatement.lean` (`witDepth`, `witLarge`, `Nwit`, `etaWit` and the other `wit*` constants) (`MiddleArbConstStatement.lean` holds `Narb`, `etaArb`; `AllToAllAnnealedStatement.lean` holds `annT2`, `Nann`, `annDepth`), `HigherMoment/StrongKDesign/Rows/Statement.lean`, for the general architectures given the path gap `HigherMoment/StrongKDesign/ArbGapStatement.lean`, `HigherMoment/StrongKDesign/Middle/PathGap.lean` (`PathGapGe`, `pathGap`; `MiddleConstStatement.lean` holds `Nmid`, `etaMid`) and the `SecondMoment/StrongDesign/*Statement.lean` files.
- The core definitions that the Statement files bridge to by `rfl` keep their bodies: `Rqc.haarU`, `Rqc.frobSq`, `Rqc.hs` and `Rqc.PoincareU` (`RqcLean/Haar/Poincare/Defs.lean`). `PcgLean` has no Statement file; its trust base is `Basic.lean`, `RingDefs.lean`, `ThmDefs.lean`; leave their definitions alone as well.
- Git: commits may go directly on `main`; feature branches `claude/*` may be pushed to `origin` (`https://github.com/ClarkResearchGroup/rqc-lean`). Check the current branch and the unpushed commits before pushing.

## Building Lean

**On the owner's laptop this checkout has no `.lake` directory and nothing is compiled locally.** Build on the group computer from inside the checkout:

```bash
~/vibecoding/lean-remote/rbuild.sh StrongKDesign Audit   # same targets as `lake build`; none = default targets
~/vibecoding/lean-remote/rlean.sh <file.lean>            # `lake env lean` on one file, also a scratchpad file
```

`rbuild.sh` syncs the sources to the remote copy, builds there and prints `BUILD_EXIT=<code>` with the error, warning and axiom lines (`RB_FULL=1` prints the whole log, e.g. to compare with `HeadlineAudit.expected`). A build takes minutes, so run it in the background. Options are in the script headers and in `~/vibecoding/CLAUDE.md`. Do not run `lake build`, `lake update`, `lake env` or `lake exe cache get` on the laptop: without `.lake`, lake downloads Mathlib (8 GB) and starts compiling. In the rest of this section read `lake build X` as `rbuild.sh X` and `lake env lean F` as `rlean.sh F`; `scripts/leanmk.sh` and `scripts/leancheck.sh` need a local build and do not work on the laptop.

On a machine that builds locally, `lake` and `lean` are not on `PATH`. Prefix commands with:

```bash
export PATH="$HOME/.elan/bin:$PATH" ELAN_NO_OVERRIDE_NOTICE=1
```

- Toolchain `leanprover/lean4:v4.34.1` (`lean-toolchain`), Mathlib tag `v4.34.1` in `.lake/packages/mathlib` (git-ignored); `lake-manifest.json` is committed. `lean-toolchain` must match the Mathlib revision. If `.lake/` is deleted, run `lake update` (it also fetches the Mathlib cache).
- Build everything: `lake build` (the default targets of `lakefile.toml`; roughly 10 to 15 minutes on 8 cores with the Mathlib cache). Single library: `lake build RqcLean`, `lake build ExactEntropy`, etc.; single module: `lake build RqcLean.Haar.Twirl2`. The audits are not default targets: `lake build Audit` and `lake build HeadlineAudit` (both import `EntropyRates`; `RqcLean/Audit.lean` is built by `lake build RqcLean`).
- `scripts/leanmk.sh` and `scripts/leancheck.sh` compile or elaborate one file without lake.
- After a change that moves or renames modules, delete the stale oleans of the vanished modules (`.lake/build/lib/lean/<Library>`, `.lake/build/ir/...` and the oleans of the root and audit files) before the final build: `lake build` does not remove them, and `lake env lean` resolves imports through `LEAN_PATH`.
- To check a theorem's axioms without editing the repo, write a file in the scratchpad that does `import ExactEntropy` (or `EntropyRates`, `Noisy`, `PcgLean`, `RqcLean`) and `#print axioms <name>`, then run `lake env lean <file>`. Theorems 3, 3', 4, `theoremConc`, `theoremConc2` and the rate-note results (`Main.main_eps2`, `main_eps4`, ...) need `import EntropyRates`; `import ExactEntropy` alone does not see them. `thm11_q2` is `PCG.thm11_q2`, not `PCG.Cert.thm11_q2`.

## What a clean build looks like

`lake build` finishes with 0 errors and 0 linter warnings. `lake build` prints the `#print axioms` lines of `RqcLean/Audit.lean` and `lake build Audit` those of the root `Audit.lean`; every one is `[propext, Classical.choice, Quot.sound]`, except `Rqc.Chain.chain_split`, `Rqc.sub_pow_eq_pow_sub`, `BrauerLevels.genericBlockCfg`, `StrongKDesign.tileIdx_spec` and `StrongKDesign.isBrickOrder_revOrder` (all `[propext, Quot.sound]`) and `Rqc.Weingarten.canonIdx_injective` (no axioms). The output of `lake build HeadlineAudit` (the headline theorems of `README.md`) must match `HeadlineAudit.expected`.

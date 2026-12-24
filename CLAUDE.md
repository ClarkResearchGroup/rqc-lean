# rqc-lean

Orientation: `MAP.md` (libraries, folders, imports, audits), `README.md` (headline results), `INVENTORY.md` (open work, choices made on purpose), `Designs/Lift/README.md` (the `k`-design proof), `RqcLean/README.md` (using the core), `docs/RENAMES.md` (old to new names). Each fact has one home; link to it instead of repeating it.

## Layout rules

- The core `RqcLean/` imports only Mathlib. Never import a project file, and never a Statement file, from the core.
- Each library's `srcDir` is its group folder, so module names omit the group (`import ExactEntropy`, not `Monitored.ExactEntropy`), and paths in Lean docstrings are relative to the `srcDir` (`Designs/K2/`, `Designs/Lift/`, and `Designs/` for `Architectures`). `lakefile.toml` is the authority on libraries and default targets.
- Unitary designs: **K2 ← Lift ← Architectures, never the reverse.** Only the audit files and `Misc` import `Architectures`. `HigherMoment/` is a separate line of work; the one import from it is `PathGap` in `Designs/Lift/StrongKDesign/Middle/PathGapValue.lean`.
- **`Misc/`** holds results that are proved but not on the main line: superseded ones, side projects, unfinished parts. Module names are `Misc.<original module>`, namespaces unchanged. Files there may import the main line; nothing outside `Misc/` imports `Misc`. Owner rule (2026-12-13): a result with better constants but worse asymptotics than another result goes to `Misc/`. Never delete one instead.
- **Where new lemmas go.** A lemma that does not mention a project's own objects (the walk `W_t`, a Kraus family of `Noisy`, the PCG ring) belongs in `RqcLean`, in the module of its topic (`RqcLean/README.md` section 3 is the module map). Machinery that serves a single paper stays in the project's `Tools/` directory. A new project goes into the group of its line of work.
- Each of these must print nothing:

```bash
grep -rn --include="*.lean" "import EntropyRates" RqcLean Monitored/ExactEntropy Monitored/Noisy Designs HigherMoment
grep -rn --include="*.lean" "^import Architectures" Designs/K2 Designs/Lift
grep -rn --include="*.lean" "^import StrongKDesign" Designs/K2
grep -rn --include="*.lean" "^import Misc" RqcLean Monitored Designs HigherMoment
grep -rn '^import ExactEntropy' Monitored/Noisy Monitored/Noisy.lean | grep -v '^Monitored/Noisy/Statement.lean'
```

## Conventions

- Namespace `Rqc`. The public API is flat in `Rqc`; large developments keep a nested namespace (`Rqc.HC`, `Rqc.Spherical`, `Rqc.Poincare`, `Rqc.Cubic`, `Rqc.Weingarten`, ...; see `RqcLean/README.md` section 2).
- One conjugation API: `cj U X = U X U†` (`RqcLean/Haar/Conj.lean`); there is no `cp`. The index-generic `cjι` (`Haar/Conj`), `twirlι` (`Haar/Index`) and `haarι` (`Haar/Basic`) are `rfl`-equal to `cj`, `twirl`, `haarU` on `Fin d`. Markov-operator names are `Rqc.Chain.markovOp` / `markovOpPow` (not `kernel` / `kernelPow`).
- **Adjoint.** The adjoint of a matrix is spelled `Mᴴ` (`Matrix.conjTranspose`) in every statement, definition and proof; `star` only for scalars, vectors and unitary-group elements as such (`star U : UG d`). `Matrix.star_eq_conjTranspose` is not used outside the proof of `Ex_trace_sq_of_P`. `star M` and `Mᴴ` are definitionally equal, so `rfl` bridges work, but `rw` and `simp` see two spellings. Mathlib's `star`-spelled unitary facts are available in `ᴴ` form in `RqcLean/Matrix/Adjoint.lean`. Lemmas about the adjoint of a matrix are named `conjTranspose_*`, not `star_*`. Matrix `star` remains only in the frozen `Monitored/ExactEntropy/Statement.lean`, in the statement and proof of `Ex_trace_sq_of_P` (`Misc/Noisy/SingleKrausProof.lean`), and in `Monitored/EntropyRates/Covariance/Zeta4Moment.lean`.
- No `private` declarations in the core (project files may use them). No `set_option maxHeartbeats` anywhere: every declaration compiles under the default limit; name the hypotheses of an expensive `linarith` / `nlinarith` with `only [...]`, or split the lemma. Every module starts with a `/-! # Title ... -/` docstring that states its main results.
- No `#print axioms` lines in source files. Core results go into `RqcLean/Audit.lean`, which `lake build RqcLean` compiles and prints; project results go into the root `Audit.lean` (`lake build Audit`). Add a line for each new headline result.
- When you add or remove a core module, regenerate the umbrella `RqcLean.lean`, which has one sorted `import` line per module except `RqcLean.Audit`:
  `find RqcLean -name '*.lean' ! -name Audit.lean | sed 's#\.lean$##; s#/#.#g' | sort | sed 's#^#import #'`

## Rules

- Never introduce a global `axiom`. Every headline theorem prints only `[propext, Classical.choice, Quot.sound]` under `#print axioms`.
- **Statement files** import only Mathlib or other protected files (those of `BrauerLevels` also import its `PermDefs.lean`) and are the audit surface for what is proved. Do not change them without saying so. They are:
  - every file outside `Misc/` whose name ends in `Statement.lean`;
  - `Monitored/Noisy/TheoremA/Hierarchy.lean`;
  - in `Designs/Lift/StrongKDesign/`: `Defs.lean`, `Hyp.lean` and `Middle/PathGap.lean`;
  - `Designs/K2/StrongDesign/ExpanderDefs.lean`.

  Say so as well when you change a Statement file in `Misc/`; those are not part of the audit surface of the main line.
- The `Prop` names and the namespaces `ExactEntropyStatement`, `NoisyStatement`, `NoisyA` and `PCG` are fixed.
- The core definitions that the Statement files bridge to by `rfl` keep their bodies: `Rqc.haarU`, `Rqc.frobSq`, `Rqc.hs` and `Rqc.PoincareU` (`RqcLean/Haar/Poincare/Defs.lean`). The `PcgLean` project (now `Misc/PcgLean/`) has no Statement file; its trust base is `Misc/PcgLean/{Basic, RingDefs, ThmDefs}.lean`; leave their definitions alone as well.
- Git: commits may go directly on `main`. `origin` is the private repository `danielbelkin/rqc-lean-private`; feature branches `claude/*` may be pushed there. Never push to the public `ClarkResearchGroup/rqc-lean`. Check the current branch and the unpushed commits before pushing.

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
- Build everything: `lake build` (the default targets of `lakefile.toml`; roughly 10 to 15 minutes on 8 cores with the Mathlib cache). Single library: `lake build RqcLean`, `lake build ExactEntropy`, etc.; single module: `lake build RqcLean.Haar.Twirl2`. The audits are not default targets: `lake build Audit` and `lake build HeadlineAudit` (both import `EntropyRates`; `RqcLean/Audit.lean` is built by `lake build RqcLean`). `lake build Misc` and `lake build MiscAudit` build the bin and print its axiom lines.
- `scripts/leanmk.sh` and `scripts/leancheck.sh` compile or elaborate one file without lake.
- After a change that moves or renames modules, delete the stale oleans of the vanished modules (`.lake/build/lib/lean/<Library>`, `.lake/build/ir/...` and the oleans of the root and audit files) before the final build: `lake build` does not remove them, and `lake env lean` resolves imports through `LEAN_PATH`.
- To check a theorem's axioms without editing the repo, write a file in the scratchpad that does `import ExactEntropy` (or `EntropyRates`, `Noisy`, `Misc.PcgLean`, `RqcLean`) and `#print axioms <name>`, then run `lake env lean <file>`. `theorem4` and the rate-note results (`Main.main_eps2`, `main_eps4`, ...) need `import EntropyRates`; `import ExactEntropy` alone does not see them. `theorem3`, `theorem3'`, `theoremConc`, `theoremConc2` are in `Misc` (`import Misc.EntropyRates.Theorem3Proof`, `Misc.EntropyRates.ConcProof`, `Misc.EntropyRates.ConcThetaFreeProof`). `thm11_q2` is `PCG.thm11_q2`, not `PCG.Cert.thm11_q2`.

## What a clean build looks like

`lake build` finishes with 0 errors and 0 linter warnings. `lake build` prints the `#print axioms` lines of `RqcLean/Audit.lean` and `lake build Audit` those of the root `Audit.lean`; every one is `[propext, Classical.choice, Quot.sound]`, except `Rqc.Chain.chain_split`, `Rqc.sub_pow_eq_pow_sub`, `BrauerLevels.genericBlockCfg`, `StrongKDesign.tileIdx_spec` and `StrongKDesign.isBrickOrder_revOrder` (all `[propext, Quot.sound]`) and `Rqc.Weingarten.canonIdx_injective` (no axioms). The output of `lake build HeadlineAudit` must match `HeadlineAudit.expected`. `lake build Misc MiscAudit` is expected to finish with 0 errors and 0 linter warnings as well.

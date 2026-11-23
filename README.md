# rqc-lean

Lean 4 / Mathlib formalisation of moments of Haar-random unitary circuits, and of three research projects built on
them. One core library of reusable mathematics (`RqcLean`) and four project libraries that import it (the entropy project
is split into `ExactEntropy` and its leaf `EntropyRates`).
Lean `v4.34.0-rc2`, Mathlib `403547f`. No `sorry`, no global `axiom`, no `native_decide`; every headline theorem prints
only `[propext, Classical.choice, Quot.sound]` under `#print axioms`.


## Folder layout

Libraries are grouped by line of work. Each group folder is a Lake `srcDir`, so module names do not contain the group
(`import ExactEntropy`, file `Monitored/ExactEntropy.lean`), and paths written inside Lean docstrings are relative to the group folder.

| Folder | Libraries |
|---|---|
| `RqcLean/` | the core (below) |
| `Monitored/` | `ExactEntropy`, `EntropyRates`, `Noisy` |
| `SecondMoment/` | `PcgLean`, `BlockEquilibration` (not a default target; `lake build BlockEquilibration`, axioms `lake build BlockEquilibrationAudit`) |
| `HigherMoment/` | `BrickworkGap` (arXiv 2411.13739; `HigherMoment/BrickworkGap/README.md`), `BrauerLevels` (`HigherMoment/BrauerLevels/README.md`) |

`BrickworkGap`, `BrauerLevels` and `BlockEquilibration` are newer than the rest of this README and are described in their own READMEs.

## The five libraries

| Library | Folder | Content | Depends on |
|---|---|---|---|
| `RqcLean` (namespace `Rqc`) | `RqcLean/` (81 files, 23.0k lines) | The core, a library of Haar moments. Haar integration on `U(d)` with one conjugation API `cj U X = U X U†` (twirls of degree 1 and 2 including the operator form, degree-3/4 moment tables, the general degree-`k` Weingarten calculus (the first fundamental theorem and the Gram-system forms of the Weingarten and moment formulas for all `k` and `d`; the Weingarten matrix `Wg` for `k ≤ d`, written out for `k ≤ 3`), law of a Haar row, Poincaré inequality with constant `2/d`); the Haar measure on `U(ι)` for any finite index type, with the commutant of `U ⊗ U` and the twirls of degree 1 and 2 (operator and product form) proved for any such `ι` and specialised to `Fin d`, partial traces, and gates on a subset of the sites of a register; Harish-Chandra's formula and spherical functions; matrix analysis (spectral frames, pivots and QR, Loewner order, matrix logarithm, Klein's inequality, trace powers, the finite-dimensional bicommutant theorem); Markov chains driven by i.i.d. gates; Kraus maps and effect chains (with the Haar-twirled step of one Kraus operator and its trace moments); the Pieri rule for power sums with an arbitrary base label (the master formula is its case of base label `δ`); scalar analysis (entropy, KL, Gronwall, Euler–Maclaurin, harmonic sums, derivative-sign lemmas) | Mathlib |
| `ExactEntropy` | `Monitored/ExactEntropy/` (90 files, 20.0k lines) | Entropy of the random walk `W_t = U_t B ⋯ U_1 B`, `U_i` Haar on `U(d)`: mean to `O(1/d)` (Theorems 1 and 2; `theoremMeanAllTau` for all `τ`), three variance bounds, log-free concentration, qualitative Theorem 1. `Tools/` (9 files) holds the analysis that serves only this paper | `RqcLean` |
| `EntropyRates` | `Monitored/EntropyRates/` (65 files, 18.9k lines) | Leaf library: the mean entropy to second order (Theorems 3, 3′ and 4: exact `1/d²` coefficient, first-order term) with the four rate notes behind it (`Covariance/`, `Coefficient/`, `FirstOrderTerm/`, `AllTau/`, `Profiles/`), and the concentration bounds `theoremConc`, `theoremConc2` that use Theorem 4 (concentration included) | `RqcLean`, `ExactEntropy`; imported only by the audit files |
| `Noisy` | `Monitored/Noisy/` (34 files, 12.5k lines) | Random compositions of a Kraus family (effect chain `X_s = Φ*(U_s† X_{s−1} U_s)`): exact second moments (Theorem P), purity bound (P′), noise-floor tail bound (N), Born/forced transfer; Theorem A (leading-order moment hierarchy) in `Monitored/Noisy/TheoremA/` (`Tools/`: polynomial matrices and Kraus noise bounds) | `RqcLean`, `Monitored/ExactEntropy/Statement.lean` (Mathlib-only: `U`, `haar`, `pathMeasure`; the only `ExactEntropy` module it imports) |
| `PcgLean` | `SecondMoment/PcgLean/` (28 files, 5.4k lines) | The perfect-matching (PCG) ensemble: Bernoulli KL, Lemma R, the ring of `2k` sites, duality, Theorem 1.1 (`thm11`), and the unconditional `q = 2` certificate (`Cert/`, `thm11_q2`) | `RqcLean` (`Analysis/KL` and `Analysis/Monotone` only) |

Each library has a root file (`RqcLean.lean`, `ExactEntropy.lean`, `EntropyRates.lean`, `Noisy.lean`, `PcgLean.lean`) that imports its
modules (directly, or through the top-level modules of `Noisy` and `PcgLean`). The libraries are declared in `lakefile.toml`; `lake build` builds all five.
Two more `lean_lib` targets are audits, not libraries, and are not built by default: `Audit` and `HeadlineAudit` (see "Checking axioms"). The counts include
`RqcLean/Audit.lean` (80 modules plus the audit file) and leave out the root files; the five libraries total 298 files and 79.7k lines.

Where to read next: `RqcLean/README.md` (using the core: conventions, module map, main results),
`Monitored/ExactEntropy/README.md` (layout of the entropy proofs), `Monitored/EntropyRates/README.md` (the second-order results and the rate notes),
`INVENTORY.md` (post-refactor inventory, follow-up work and open decisions), `docs/RENAMES.md` (old and new module paths and
namespaces), `CLAUDE.md` (working notes: Lean on this machine, build status, rules).

## How they relate

- **Projects import the core; the core imports no project.** `RqcLean` imports only Mathlib. Generic lemmas that a
  project proves belong in `RqcLean`, project-specific ones stay in the project. Machinery that serves a single paper
  (the exponential kernel of the Euler–Maclaurin expansion, the determinant floor, the Schur test, the square-root
  resolvent, polynomial matrices, Kraus noise bounds, ...) lives in the project's `Tools/` directory
  (`Monitored/ExactEntropy/Tools/`, `Monitored/EntropyRates/Tools/`, `Monitored/Noisy/TheoremA/Tools/`), not in the core.
- **`EntropyRates` is a leaf.** It imports `RqcLean` and `ExactEntropy` and nothing imports it except `Audit.lean` and `HeadlineAudit.lean`
  (`grep -rn "import EntropyRates" RqcLean ExactEntropy Noisy PcgLean` is empty). The spine of `ExactEntropy`
  (`theorem1Lim → theoremConc3 → {theoremMeanAllTau, theoremVar3_final}`) and the proofs of Theorems 1 and 2 and of the three variance bounds do not need it.
  Five statements of `ExactEntropy`'s Statement files (`Theorem3`, `Theorem3'`, `Theorem4`, `TheoremConc`, `TheoremConc2`) are proved in it,
  so `#print axioms` of `theorem3`, `theorem3'`, `theorem4`, `theoremConc`, `theoremConc2` needs `import EntropyRates`.
- **The other libraries are independent.** `ExactEntropy` and `PcgLean` do not import each other or `Noisy`.
  `Noisy` reuses one `ExactEntropy` file, the Mathlib-only `Monitored/ExactEntropy/Statement.lean` (the unitary group, Haar
  measure and path measure of the walk). The one-Kraus-operator walk step and its trace moments, which `Monitored/Noisy/SingleKrausProof.lean`
  also uses, are the core module `RqcLean/Channel/HaarStep.lean` (namespace `Rqc.HaarStep`; it was
  `Monitored/ExactEntropy/HaarStep.lean`). A shared Mathlib-only Statement module for `U`, `haar`, `pathMeasure` would remove the last import
  but changes Statement files, so it is left to the owner (`INVENTORY.md` item 10).
- **Statement files are the audit surface.** A project states its headline theorems in `*Statement*.lean` files that
  import only Mathlib (or other Statement files) and define every object from scratch, so a reader checks what is proved
  by reading one Mathlib-only file and running `#print axioms`. The proofs bridge to the core, mostly by `rfl`
  (for example `ExactEntropyStatement.haar_eq : haar = Rqc.haarU`). The Statement files are `Monitored/ExactEntropy/*Statement*.lean`
  (ten files: `Statement`, `ConcStatement`, `MeanAllTauStatement`, `Theorem1LimStatement` and the variance and concentration files named after the bound they state,
  `Variance{Conditional,Unconditional,ThetaFree,LogFree}Statement`, `Conc{ThetaFree,LogFree}Statement`), `Monitored/Noisy/Statement.lean`, `Monitored/Noisy/TheoremA/Statement.lean` and `Monitored/Noisy/TheoremA/Hierarchy.lean` (Mathlib-only
  definitions of the Theorem A hierarchy). `PcgLean` has no Statement file; its trust base is `Basic.lean`, `RingDefs.lean`
  and `ThmDefs.lean`.
- **Open gap.** No file connects the Haar twirls of the core to the classical ring distribution `PCG.piRing`; see
  `INVENTORY.md` (arbitrary-architecture bounds are not here).
- **Restructuring of 2026-10-24 (owner decisions 1 to 3; done).** The rate notes of `ExactEntropy` (`Rate*`, `Final` and the files that only they serve;
  Theorems 3, 3′ and 4, `theoremConc`, `theoremConc2`) moved to the fifth, leaf library `EntropyRates`, and every stated theorem stays; history-named
  modules, namespaces and Statement files got content-based names (`Route2` is `ThetaFree`, `Od` is `LogFree`, `VarianceStatementFinal2` is
  `VarianceThetaFreeStatement`, `Rate2` is `Coefficient`, ...). Headline theorem names, theorem statements and the namespaces `ExactEntropyStatement`,
  `NoisyStatement`, `NoisyA`, `PCG` did not change. `docs/RENAMES.md` maps old to new; `INVENTORY.md` (items 11 and 16) has the details.
- **Wave C (2026-10-24; done).** The adjoint of a matrix has one spelling, `Mᴴ`, in all five libraries (`star` stays for scalars, vectors and
  unitary-group elements; new core module `Matrix/Adjoint`; 18 `star_*` lemmas became `conjTranspose_*`); no `set_option maxHeartbeats` is left
  anywhere; `HaarStep` moved to the core; the three master formulas of the rate notes are special cases of one Pieri rule (`Rqc.Spectral.pieri`).
  Headline theorems, Statement files and the `PcgLean` trust base are unchanged. `INVENTORY.md` (items 1, 7, 10, 14, 17) and `docs/RENAMES.md` have the details.
- **Wave D (2026-10-24; done).** The Haar layer is stated once for any finite index type `ι`: the Haar measure on `U(ι)`, the commutant of `U ⊗ U`, the invariance principle and the degree-1 and degree-2 twirls
  (operator and product form), with the `Fin d` statements as corollaries; the modules that stay `Fin d`-indexed (`cj`, the moment tables, `Poincare/`, the ordered-eigenvalue and Harish-Chandra modules, the spectral functionals of `Matrix/`, `Channel/{Kraus, HaarStep}`, `Spectral/{PowerSums, Pieri, Master, PartitionPivots}`) and the reasons are listed in `RqcLean/README.md` (section 4.13). The master formula
  `Rqc.Spectral.master` is a three-line corollary of the Pieri rule. 842 dead local `have` facts were deleted in 133 files by a recompile test (997 lines). Headline theorems, Statement files and the `PcgLean`
  trust base are unchanged. `INVENTORY.md` (items 1, 2, 22) and `docs/RENAMES.md` (section 8) have the details.

## Headline results

Names are those printed by `#print axioms`; all are in `ExactEntropyStatement`, `NoisyStatement`, `NoisyA` or `PCG`
unless qualified.

**ExactEntropy** (statements in `Monitored/ExactEntropy/*Statement*.lean`, proofs in `Proof.lean`, `Variance*Proof.lean`, `Conc*Proof.lean`, …; the starred ones are proved in
`EntropyRates`, so their `#print axioms` needs `import EntropyRates`)
- Mean entropy of the walk: `theorem1` (`|E S_t − (log d − D(τ))| ≤ …`, `O(1/d)` error), `theorem2` (explicit form),
  `theorem3`\*, `theorem3'`\*, `theorem4`\* (second order, exact `1/d²` coefficient `g(τ)` and first-order term
  `(p₃/p₂) φ(τ)`), `theoremMeanAllTau` (all `τ`).
- Variance of `S_t`: `theoremVar1`, `theoremVar2` (conditional on a Poincaré hypothesis), `theoremVar1_final`,
  `theoremVar2_final` (hypothesis removed), `theoremVar2'_final` (θ-free), `theoremVar3_final` (log-free).
- Concentration: `theoremConc`\*, `theoremConc2`\*, `theoremConc3`; qualitative Theorem 1: `theorem1Lim` (convergence in
  probability).
- `PoincareU'_iff` (the Statement-side Poincaré hypothesis is `Rqc.PoincareU`), discharged by `poincareU'`
  (`Monitored/ExactEntropy/PoincareBridge.lean`, from `Rqc.poincareU`).

**Noisy**
- `NoisyStatement.theoremP` (exact second moments), `theoremPineq` (one-sided purity bound), `theoremN1`,
  `theoremN1explicit`, `theoremN1start`, `theoremN1startExplicit`, `theoremN2`, `corollaryN` (noise floor, uniform in
  `t`), `chainNonzero`, `theoremN2'`, `corollaryN'`, `Ex_trace_sq_of_P` (one Kraus operator recovers
  `Rqc.HaarStep.Ex_trace_sq`).
- Born/forced measure transfer: `bornTransferProb`, `bornTransferTV`, `bornTransferExplicit`, `bornTransferCrude`.
- Theorem A (`NoisyA`): `theoremA_b` (noise-dominated regime, uniform in `t`) and `theoremA_a` (`(v + γ) t ≤ T`):
  the normalised moments `m̃_k(ρ_t)` converge in `L²` to the solution of the moment hierarchy;
  `theoremA_entropy_b`, `theoremA_entropy_a`: the entropy converges in probability; `muExists`, `hierExists`: the
  limiting laws and hierarchy solutions exist, so the statements are not vacuous.

**PcgLean** (`PCG`)
- `thm11` (`‖A_ℓ h‖_{L²(π)} ≤ B ‖h‖_{L^p(π)}` for every ring size, assuming the two two-bit inequalities `J1`, `J2`),
  `thm11_of_cert` (assuming the certificate claims), `thm11_q2` (unconditional for `q = 2`, certificate checked by
  `decide +kernel`). Note `thm11_q2` is `PCG.thm11_q2`, not `PCG.Cert.thm11_q2`.

**RqcLean** (`Rqc`; `RqcLean/README.md` section 4 has the full list)
- `Rqc.poincareU` (variance `≤ (2/d) ∫ Γ²` on `U(d)`, every `d`, no hypotheses), `Rqc.HC.harishChandra`
  (Harish-Chandra's formula, every `d`) and its consequence `Rqc.Spectral.master` (`tr Xⁿ = Σₘ cₘ(n) ψ_{δ+neₘ}(X)`, no
  hypothesis argument), `Rqc.twirl2_operator` (degree-2 twirl of an arbitrary operator; `Rqc.twirl2_operatorι` for any finite index type),
  `Rqc.Chain.integral_chain` and `Rqc.Chain.var_telescope` (i.i.d. chains), `Rqc.klein` (Klein's inequality), `Rqc.Spectral.pieri`
  (`tr Xⁿ · altRatio α X = Σₘ altRatio (α + neₘ) X`, `altRatio α = a_α/a_δ` the alternant ratio, for every base label `α`; `master` is the case `α = δ`). The degree-`k`
  Weingarten calculus is in the core too: the first fundamental theorem and the Gram-system forms of the Weingarten and moment formulas hold for
  all `k` and `d` (`Rqc.Weingarten.{exists_eq_sum_permOp, twirlK_eq_sum_of_gram_mulVec_eq, integral_prod_mul_prod_star_of_gram_mulVec_eq}`),
  the forms through the Weingarten matrix for `k ≤ d` (`Rqc.Weingarten.{twirlK_eq_sum_Wg, integral_prod_mul_prod_star}`), with the explicit Weingarten
  function for `k = 3` (`Rqc.Weingarten.Wg_k3_apply`); it is not used by a project yet.

## Build

```bash
lake exe cache get      # Mathlib binaries; only when the cache host (cache.mathlib.org) is reachable
lake build              # all five libraries (default targets)
lake build RqcLean      # one library: RqcLean, ExactEntropy, EntropyRates, Noisy or PcgLean
lake build RqcLean.Haar.Twirl2   # one module
```

`lake` and `lean` come from elan (`lean-toolchain` selects `leanprover/lean4:v4.34.0-rc2`); `CLAUDE.md` says how they
were installed on this machine and what to do when the network blocks the toolchain or the cache. The last full build
(at `6bf6138`: 3692 jobs, 0 errors, 0 linter warnings; 276 warnings at `f37bec1`, end of wave W8) is
described in `CLAUDE.md` and `INVENTORY.md`.

## Checking axioms

Source files carry no `#print axioms` lines. The checks live in three audit files, and every report must read
`[propext, Classical.choice, Quot.sound]` (or a subset; `Rqc.Chain.chain_split` prints `[propext, Quot.sound]`,
`Rqc.Weingarten.canonIdx_injective` prints no axioms):
- `RqcLean/Audit.lean` (512 `#print axioms` lines, the core), compiled and printed by `lake build` / `lake build RqcLean`;
- `Audit.lean` at the root (429 `#print axioms` lines: every project theorem that used to carry its own `#print axioms` line, plus the
  PcgLean headline theorems; it imports `EntropyRates` too), a non-default target: run `lake build Audit`;
- `HeadlineAudit.lean` at the root (the 42 headline theorems of the list above, all its names except `poincareU'`, which the root `Audit.lean` audits, with the `#check` of three statements; it imports `EntropyRates`; the output recorded
  before the refactor is `HeadlineAudit.expected`), a non-default target: run `lake build HeadlineAudit`, or
  `lake env lean HeadlineAudit.lean | diff HeadlineAudit.expected -`, which must print nothing.
To check a theorem without editing the repository, write a scratch file outside the repo and run it with the project
environment:

```lean
import ExactEntropy
import EntropyRates   -- needed only for theorem3, theorem3', theorem4, theoremConc, theoremConc2 and Main.main_eps*
import Noisy
import PcgLean
#print axioms ExactEntropyStatement.theorem1Lim
#print axioms ExactEntropyStatement.theorem3
#print axioms NoisyA.theoremA_b
#print axioms PCG.thm11_q2
```

```bash
lake env lean Check.lean
```

Rules: never add a global `axiom`; do not change a Statement file without saying so.

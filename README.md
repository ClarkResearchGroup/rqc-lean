# rqc-lean

Lean 4 / Mathlib formalisation of moments of Haar-random unitary circuits, and of three research projects built on
them. One core library of reusable mathematics (`RqcLean`) and three project libraries that import it.
Lean `v4.34.0-rc2`, Mathlib `403547f`. No `sorry`, no global `axiom`, no `native_decide`; every headline theorem prints
only `[propext, Classical.choice, Quot.sound]` under `#print axioms`.

## The four libraries

| Library | Folder | Content | Depends on |
|---|---|---|---|
| `RqcLean` (namespace `Rqc`) | `RqcLean/` (77 files, 22.2k lines) | The core, a library of Haar moments. Haar integration on `U(d)` with one conjugation API `cj U X = U X U†` (twirls of degree 1 and 2 including the operator form, degree-3/4 moment tables, the general degree-`k` Weingarten calculus (the first fundamental theorem and the Gram-system forms of the Weingarten and moment formulas for all `k` and `d`; the Weingarten matrix `Wg` for `k ≤ d`, written out for `k ≤ 3`), law of a Haar row, Poincaré inequality with constant `2/d`); the Haar measure on `U(ι)` for any finite index type with its degree-1 twirl, partial traces, and gates on a subset of the sites of a register; Harish-Chandra's formula, the master formula and spherical functions; matrix analysis (spectral frames, pivots and QR, Loewner order, matrix logarithm, Klein's inequality, trace powers, the finite-dimensional bicommutant theorem); Markov chains driven by i.i.d. gates; Kraus maps and effect chains; scalar analysis (entropy, KL, Gronwall, Euler–Maclaurin, harmonic sums, derivative-sign lemmas) | Mathlib |
| `ExactEntropy` | `ExactEntropy/` (153 files, 39.9k lines) | Entropy of the random walk `W_t = U_t B ⋯ U_1 B`, `U_i` Haar on `U(d)`: mean to `O(1/d)` and to second order, variance, concentration, qualitative Theorem 1. `Tools/` (10 files) holds the analysis that serves only this paper | `RqcLean` |
| `Noisy` | `Noisy/` (34 files, 12.7k lines) | Random compositions of a Kraus family (effect chain `X_s = Φ*(U_s† X_{s−1} U_s)`): exact second moments (Theorem P), purity bound (P′), noise-floor tail bound (N), Born/forced transfer; Theorem A (leading-order moment hierarchy) in `Noisy/TheoremA/` (`Tools/`: polynomial matrices and Kraus noise bounds) | `RqcLean`, `ExactEntropy/Statement.lean` (Mathlib-only: `U`, `haar`, `pathMeasure`), `ExactEntropy/HaarStep.lean` (two proof files) |
| `PcgLean` | `PcgLean/` (28 files, 5.5k lines) | The perfect-matching (PCG) ensemble: Bernoulli KL, Lemma R, the ring of `2k` sites, duality, Theorem 1.1 (`thm11`), and the unconditional `q = 2` certificate (`Cert/`, `thm11_q2`) | `RqcLean` (`Analysis/KL` and `Analysis/Monotone` only) |

Each library has a root file (`RqcLean.lean`, `ExactEntropy.lean`, `Noisy.lean`, `PcgLean.lean`) that imports its
modules (directly, or through the top-level modules of `Noisy` and `PcgLean`). The libraries are declared in `lakefile.toml`; `lake build` builds all four.
Two more `lean_lib` targets are audits, not libraries, and are not built by default: `Audit` and `HeadlineAudit` (see "Checking axioms"). The counts include
`RqcLean/Audit.lean` (76 modules plus the audit file); the four libraries total 292 files and 80.3k lines.

Where to read next: `RqcLean/README.md` (using the core: conventions, module map, main results),
`ExactEntropy/README.md` (layout of the entropy proofs), `INVENTORY.md` (post-refactor inventory, follow-up work and open
decisions), `CLAUDE.md` (working notes: Lean on this machine, build status, rules).

## How they relate

- **Projects import the core; the core imports no project.** `RqcLean` imports only Mathlib. Generic lemmas that a
  project proves belong in `RqcLean`, project-specific ones stay in the project. Machinery that serves a single paper
  (the exponential kernel of the Euler–Maclaurin expansion, the determinant floor, the Schur test, the square-root
  resolvent, polynomial matrices, Kraus noise bounds, ...) lives in the project's `Tools/` directory
  (`ExactEntropy/Tools/`, `Noisy/TheoremA/Tools/`), not in the core.
- **The libraries are otherwise independent.** `ExactEntropy` and `PcgLean` do not import each other or `Noisy`.
  `Noisy` reuses two `ExactEntropy` files: the Mathlib-only `ExactEntropy/Statement.lean` (the unitary group, Haar
  measure and path measure of the walk) and `ExactEntropy/HaarStep.lean` (the one-Kraus-operator walk step, used by
  `Noisy/ExactMomentsProof.lean` and `Noisy/SingleKrausProof.lean`).
- **Statement files are the audit surface.** A project states its headline theorems in `*Statement*.lean` files that
  import only Mathlib (or other Statement files) and define every object from scratch, so a reader checks what is proved
  by reading one Mathlib-only file and running `#print axioms`. The proofs bridge to the core, mostly by `rfl`
  (for example `ExactEntropyStatement.haar_eq : haar = Rqc.haarU`). The Statement files are `ExactEntropy/*Statement*.lean`
  (ten files), `Noisy/Statement.lean`, `Noisy/TheoremA/Statement.lean` and `Noisy/TheoremA/Hierarchy.lean` (Mathlib-only
  definitions of the Theorem A hierarchy). `PcgLean` has no Statement file; its trust base is `Basic.lean`, `RingDefs.lean`
  and `ThmDefs.lean`.
- **Open gap.** No file connects the Haar twirls of the core to the classical ring distribution `PCG.piRing`; see
  `INVENTORY.md` (arbitrary-architecture bounds are not here).
- **Planned (owner decisions of 2026-10-24, not yet done).** The rate notes of `ExactEntropy` (`Rate*`, `Final` and the files that only they serve; Theorems 3, 3′ and 4)
  move to a fifth, leaf library, and every stated theorem stays; history-named modules, namespaces and Statement files get content-based
  names. `INVENTORY.md` has the details (items 11 and 16).

## Headline results

Names are those printed by `#print axioms`; all are in `ExactEntropyStatement`, `NoisyStatement`, `NoisyA` or `PCG`
unless qualified.

**ExactEntropy** (statements in `ExactEntropy/*Statement*.lean`, proofs in `Proof.lean`, `Variance*.lean`, `Conc*.lean`, …)
- Mean entropy of the walk: `theorem1` (`|E S_t − (log d − D(τ))| ≤ …`, `O(1/d)` error), `theorem2` (explicit form),
  `theorem3`, `theorem3'`, `theorem4` (second order, exact `1/d²` coefficient `g(τ)` and first-order term
  `(p₃/p₂) φ(τ)`), `theoremMeanAllTau` (all `τ`).
- Variance of `S_t`: `theoremVar1`, `theoremVar2` (conditional on a Poincaré hypothesis), `theoremVar1_final`,
  `theoremVar2_final` (hypothesis removed), `theoremVar2'_final` (θ-free), `theoremVar3_final` (log-free).
- Concentration: `theoremConc`, `theoremConc2`, `theoremConc3`; qualitative Theorem 1: `theorem1Lim` (convergence in
  probability).
- `PoincareU'_iff` (the Statement-side Poincaré hypothesis is `Rqc.PoincareU`), discharged by `poincareU'`
  (`ExactEntropy/PoincareBridge.lean`, from `Rqc.poincareU`).

**Noisy**
- `NoisyStatement.theoremP` (exact second moments), `theoremPineq` (one-sided purity bound), `theoremN1`,
  `theoremN1explicit`, `theoremN1start`, `theoremN1startExplicit`, `theoremN2`, `corollaryN` (noise floor, uniform in
  `t`), `chainNonzero`, `theoremN2'`, `corollaryN'`, `Ex_trace_sq_of_P` (one Kraus operator recovers
  `HaarTwirl.Ex_trace_sq`).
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
  hypothesis argument), `Rqc.twirl2_operator` (degree-2 twirl of an arbitrary operator),
  `Rqc.Chain.integral_chain` and `Rqc.Chain.var_telescope` (i.i.d. chains), `Rqc.klein` (Klein's inequality). The degree-`k`
  Weingarten calculus is in the core too: the first fundamental theorem and the Gram-system forms of the Weingarten and moment formulas hold for
  all `k` and `d` (`Rqc.Weingarten.{exists_eq_sum_permOp, twirlK_eq_sum_of_gram_mulVec_eq, integral_prod_mul_prod_star_of_gram_mulVec_eq}`),
  the forms through the Weingarten matrix for `k ≤ d` (`Rqc.Weingarten.{twirlK_eq_sum_Wg, integral_prod_mul_prod_star}`), with the explicit Weingarten
  function for `k = 3` (`Rqc.Weingarten.Wg_k3_apply`); it is not used by a project yet.

## Build

```bash
lake exe cache get      # Mathlib binaries; only when the cache host (cache.mathlib.org) is reachable
lake build              # all four libraries (default targets)
lake build RqcLean      # one library: RqcLean, ExactEntropy, Noisy or PcgLean
lake build RqcLean.Haar.Twirl2   # one module
```

`lake` and `lean` come from elan (`lean-toolchain` selects `leanprover/lean4:v4.34.0-rc2`); `CLAUDE.md` says how they
were installed on this machine and what to do when the network blocks the toolchain or the cache. The last full build
(at `4230a33`: 3684 jobs, 0 errors, 0 linter warnings; 276 warnings at `f37bec1`, end of wave W8) is
described in `CLAUDE.md` and `INVENTORY.md`.

## Checking axioms

Source files carry no `#print axioms` lines. The checks live in three audit files, and every report must read
`[propext, Classical.choice, Quot.sound]` (or a subset; `Rqc.Chain.chain_split` prints `[propext, Quot.sound]`,
`Rqc.Weingarten.canonIdx_injective` prints no axioms):
- `RqcLean/Audit.lean` (471 `#print axioms` lines, the core), compiled and printed by `lake build` / `lake build RqcLean`;
- `Audit.lean` at the root (419 `#print axioms` lines: every project theorem that used to carry its own `#print axioms` line, plus the
  PcgLean headline theorems), a non-default target: run `lake build Audit`;
- `HeadlineAudit.lean` at the root (the 42 headline theorems of the list above, all its names except `poincareU'`, which the root `Audit.lean` audits, with the `#check` of three statements; the output recorded
  before the refactor is `HeadlineAudit.expected`), a non-default target: run `lake build HeadlineAudit`, or
  `lake env lean HeadlineAudit.lean | diff HeadlineAudit.expected -`, which must print nothing.
To check a theorem without editing the repository, write a scratch file outside the repo and run it with the project
environment:

```lean
import ExactEntropy
import Noisy
import PcgLean
#print axioms ExactEntropyStatement.theorem1Lim
#print axioms NoisyA.theoremA_b
#print axioms PCG.thm11_q2
```

```bash
lake env lean Check.lean
```

Rules: never add a global `axiom`; do not change a Statement file without saying so.

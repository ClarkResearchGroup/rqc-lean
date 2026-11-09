# NewEigenvalues

Lean formalization of the note *New eigenvalues of the N=3, q=2 brickwork moment operator:
positive-operator lemmas, capacity bounds and the slow families* (`note/main.tex`).

Status (2026-11-09): 100 Props, all proved; every proof prints `[propext, Classical.choice, Quot.sound]`
(`lake build Audit`). A default target (`lake build NewEigenvalues`).

Each part has a `Statement.lean` that imports only Mathlib and other Statement files; it is the audit
surface. Each Prop `Foo` is proved by the theorem `foo`. Layer-B inputs of the note are explicit
hypotheses of the statements that use them.

## Layout

| Part | Note | Content |
|---|---|---|
| `PositiveOp/` | §2 | `PosOp` (positive operator on a space of bounded functions); Lemma 2.1 (`MinMaxRatio`), Cor. 2.2, Lemma 2.3 (`Domination`, `DominationPow`, `DominationSpectral`, `DominationRadius`) |
| `Beta/` | §4.2 | Lemma 4.2 (Beta(3,2) moments, the law of `\|w\|` under `(3/π)(1-\|w\|)` on the ball of ℝ³), Lemma 4.3 (radial form, limit, and the full 3D characteristic function `CharFun3D`) |
| `Kernel/` | §5.1, §5.4, §5.5(a), Thm P(b), K1 | Haar law on St(3,6) (`IsStiefelHaar`, existence), Rayleigh–Ritz eigenvalues `numax/numid/numin` (= sorted eigenvalues), the kernel `Kc` as a positive operator on bounded Borel functions on `[0,1/2]`, `(H_k)` as `HypH`, Theorems L and U(a) (`Assembly.lean`), the point `X_σ`, the bijection `τ_c` |
| `RectBounds/` | §5.4, §5.5(a) | closed form of `L_k`, `(k+2)(k+3)L_k > 3/2`, the values, the integral of Thm U(a) |
| `Pointwise/` | §5.2, (F7) | Weyl monotonicity for 3×3 symmetric matrices, (E1)–(E6) for the decoupled matrix |
| `LawP/` | §5.2 | Lemma 5.1 densities, Lemma 5.2(iii) box and (iv) Gaussian bounds for the disc density of (F4) |
| `Quartic/` | §5.3 | K1, K2 (pencil determinant for a generic `U`), K4 (the `v`-dictionary, `I`, `J`) |
| `UpperB/` | §5.5(b) | the self-contained lemmas of the Thm U(b) sketch (absorption, quasi-convexity, assembly piece) |
| `Gamma/` | §6.1, §5.5 | Prop. 6.1, the Beta integrals and corner mass `m(p)` (`Proof.lean`); Lemma 6.2, Prop. 6.3 (`Arcsine.lean`) |
| `Symbols/` | §6.1 | Props. 6.4, 6.5 (charpolys, spectra, top root `λ*`) |
| `Xi/` | §7.1–7.2 | realignment, local invariance, `\|ξ\| ≤ 1`, the moment step of Prop. 7.3 (for any law with the τ-moments), Conj. 7.4 equivalent forms |
| `Cosine/` | §7.3–7.4 | Lemmas 7.5, 7.6, Cor. 7.7 (the statements about `E_ν T`) |

## Hypotheses standing in for the note's inputs

- `(R)` / Thm P(c): `HypH k μ r` (an eigenfunction of `Kc` with positive infimum).
- Lemma 5.1 + 5.2(i) modulo (F3), (F4): `DecouplingLaw μ` (law of `(l₁, y)`).
- (I3) and the computer check of Prop. 7.3: the τ-moment hypothesis of `XiHaarMoments`.
- (I4)(i),(ii): not stated; Cor. 7.7 is formalized as its statements about `E_ν T`.

## Not formalized

§1 and §3 (need `ρ_λ`, the coherent-state orbit and Kempf–Ness (F2)); Thm 4.1 (input (I1));
K0, K3, K5, Thm K, Thm P(a),(c) (need `SU(4) → SO(6)` and Brouwer); the full chains of Thm U(b),
Thm S−, Prop. C, Lemmas W, M (sketches in the note; only the sub-lemmas in `UpperB/` and the corner
mass are formalized); the KAK formula for `ξ` and its dual-unitary equality case; Lemma 5.2(i),(ii)
and the measure-theoretic part of Lemma 5.1 (taken as `DecouplingLaw`); conjectures.

## Follow-up

Generic lemmas (positive-operator lemmas, Weyl monotonicity, Beta integrals) could move to the core
`RqcLean` per the repo convention; they live here for now.

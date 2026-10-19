# rqc-lean

Lean 4 / Mathlib primitives for moments of random unitaries and random quantum circuits.

Current contents (first import — to be reorganized):

| Library | Origin | Content |
|---|---|---|
| `ExactEntropy/` | `random_channel_compositions/lean` | Exact entropy / random channel compositions (see `ExactEntropy/README.md`) |
| `PcgLean/` | Project "Perfect Matching 2-designs" | Perfect-matching / PCG ensemble: Bernoulli KL, Lemma R, ring of 2k sites, duality, Thm 1.1 (`thm11`), and the q = 2 certificate (`Cert/`, `thm11_q2`) |

Not yet here: arbitrary-architecture bounds.

## Status

Imported verbatim; **not yet build-checked in this combined repo**. Known issue: the two libraries
were developed against different Mathlib pins (ExactEntropy: Lean 4.34.0-rc2 / Mathlib `403547f`;
PcgLean: Mathlib `v4.34.0`). `lakefile.toml` currently pins `403547f`.

## Build

    lake exe cache get
    lake build

import Mathlib
import BrauerLevels.SmallQ.Statement
import BrauerLevels.Generic.Statement

/-!
# Proposition strata (c): `Ŷ_π = Y_π` for `q > t-1` (note §5, L310)

Imports only Mathlib and the Statement files of §4 and §5; this file is the audit surface for the
comparison of the two directories. Line numbers refer to `BrauerLevels/note/main.tex`.

For integer `q` the note's `q > t-1` is `t ≤ qₓ` at every site. Under it the band-limited strata
`Ŷ_π` of Prop. strata (L305) are the spaces `Y_π = span{β_c : c ∈ R, π(c) = π}` of Theorem 4.1(d)
(L245), and `Û_π = U_π`. The configuration `c_ρ` of the two directories (`blockCfgS`, `blockCfg`) is the
same function, so the block evaluation `ev_π` of Prop. strata (b) is the one whose Gram matrix
Theorem 4.1(c) computes (`GenericGramBlock`); this is the sense in which "(b) reduces to
Thm. 4.1(c)" (L310).

## Main statements

* `StrataGeneric`: for `t ≤ qₓ` at every site, `hatU q t π = genU q t π` and
  `hatY q hq t π = genY q t π` for every `π`, and `blockCfgS = blockCfg`.
-/

namespace BrauerLevels

variable {N : ℕ}

/-- **Prop. strata (c)** (L310): for `q > t-1` (here `t ≤ qₓ` for all `x`), `Û_π = U_π`, `Ŷ_π = Y_π`,
and the configurations `c_ρ` of §4 and §5 agree. -/
def StrataGeneric : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ), (∀ x, t ≤ q x) →
    ∀ π : Setoid (Fin N),
      hatU q t π = genU q t π ∧ hatY q hq t π = genY q t π ∧
        (blockCfgS (t := t) π = blockCfg π)

end BrauerLevels

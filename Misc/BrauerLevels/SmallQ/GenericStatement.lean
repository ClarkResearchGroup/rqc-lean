import Mathlib
import Misc.BrauerLevels.SmallQ.Statement
import BrauerLevels.Generic.Statement

/-!
# Proposition strata (c): `Ŷ_π = Y_π` for `q > t-1` (note §5, L310)

Imports only Mathlib and the Statement files of §4 and §5; this file is the audit surface for the
comparison of the two directories. Line numbers refer to `BrauerLevels/note/main.tex`.

For integer `q` the note's `q > t-1` is `t ≤ qₓ` at every site. Under it the band-limited strata
`Ŷ_π` of Prop. strata (L305) are the spaces `Y_π = span{β_c : c ∈ R, π(c) = π}` of Theorem 4.1(d)
(L245). Both directories use the same `U_π` (`genU`) and the same configuration `c_ρ` (`blockCfg`), so
the block evaluation `ev_π` of Prop. strata (b) is the one whose Gram matrix
Theorem 4.1(c) computes (`GenericGramBlock`); this is the sense in which "(b) reduces to
Thm. 4.1(c)" (L310).

## Main statements

* `StrataGeneric`: for `t ≤ qₓ` at every site, `hatY q hq t π = genY q t π` for every `π`.
-/

namespace BrauerLevels

variable {N : ℕ}

/-- **Prop. strata (c)** (L310): for `q > t-1` (here `t ≤ qₓ` for all `x`), `Ŷ_π = Y_π`. -/
def StrataGeneric : Prop :=
  ∀ (q : Fin N → ℕ) (hq : ConfigObligations q) (t : ℕ), (∀ x, t ≤ q x) →
    ∀ π : Setoid (Fin N),
      hatY q hq t π = genY q t π

end BrauerLevels

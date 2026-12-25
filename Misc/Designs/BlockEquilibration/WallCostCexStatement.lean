import Misc.Designs.BlockEquilibration.WallCostStatement

/-!
# Wall cost: the counterexample family (Proposition 8): statements

Audit surface for Proposition 8 of `BlockEquilibration/note/wall_cost.md` (section 9). Imports only Mathlib
(through the other Statement files). Proofs in `BlockEquilibration/WallCost/Cex*.lean`.

The family has parameters `M ≥ 1` (chains), `r ≥ 1` (chain length; the note takes `r ≥ 2`, the statements hold for
`r = 1` as well) and `Q` (busy repetitions), on `n = (r+2)M + 2` sites, numbered as natural numbers:
`x_c = c` (`c = 0..M`), `y_c = M + 1 + c`, `u_{c,s} = 2M + 2 + (c-1) r + (s-1)` (`c = 1..M`, `s = 1..r`).
`X = {x_0..x_M}`, `Y = {y_0..y_M}`, `X' = X ∪ {u_{c,s} : s < r}`, `Y' = Y ∪ {u_{c,r}}`. The processed list is
`P_M = busy(X) busy(Y) | chain_1 ⋯ chain_M | zipper busy(X') busy(Y')`, with
* `busy(Z)`: `Q` repetitions of the star `(z, hub)`, `z ∈ Z \ {hub}`, hub `x_0` or `y_0`;
* `chain_c = (x_c, u_{c,1}), (u_{c,1}, u_{c,2}), …, (u_{c,r}, y_c)`;
* `zipper`: for each `c`, and `s = r-1` down to `1`, the gates `(w_t, w_{s-1})`, `t = s..r-1`, with `w_0 = x_c`,
  `w_s = u_{c,s}`.
Each pair `(u, v)` is also the direction of the bad order: `u` copies `v` (`cexDirs`). The schedule in firing order
is `S_M = P_M^rev`, so `δ(S_M)` is the process on `P_M`.

## Main statements

* `CexMstar` (Proposition 8(a)): `m*(P_M) = m*(P_M^rev) = M` for `Q ≥ M`.
* `CexBadOrder` (8(b)): with the directions `cexDirs`, `E_{p'}[c_A - 1] = (1 - ρ_r)^M`,
  `ρ_r = ∏_{m=1}^{r+1} (1 - θ^m)`.
* `CexGoodOrder` (8(c)): for the adaptive adversary on `P_M^rev`, `V ≤ θ^M + 4((1 + θ^Q)^{n-2} - 1)`.
* `CexRefutes` (conclusion (i)): no bound `δ(S) ≤ C n^a θ^{c m*(S)}` holds for all `S` when
  `c > c₀ = log(1/(1-ρ_r)) / log(1/θ)`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

/-- Gates from a list of site pairs (pairs out of range or with equal sites are dropped). -/
def pairGates (n : ℕ) (L : List (ℕ × ℕ)) : List (Gate n) :=
  L.filterMap fun p =>
    if h : p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 then
      some ⟨⟨p.1, h.1⟩, ⟨p.2, h.2.1⟩, fun e => h.2.2 (congrArg Fin.val e)⟩
    else none

/-- The same pairs as directions `(u, v)`: `u` copies `v`. -/
def pairDirs (n : ℕ) (L : List (ℕ × ℕ)) : List (Fin n × Fin n) :=
  L.filterMap fun p =>
    if h : p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 then some (⟨p.1, h.1⟩, ⟨p.2, h.2.1⟩) else none

/-- `n = (r+2)M + 2`. -/
def cexSites (M r : ℕ) : ℕ := (r + 2) * M + 2

/-- `y_c = M + 1 + c`. -/
def cexY (M c : ℕ) : ℕ := M + 1 + c

/-- `u_{c,s} = 2M + 2 + (c-1) r + (s-1)`. -/
def cexU (M r c s : ℕ) : ℕ := 2 * M + 2 + (c - 1) * r + (s - 1)

/-- `X = {x_0, …, x_M}`. -/
def cexXs (M : ℕ) : List ℕ := List.range (M + 1)

/-- `Y = {y_0, …, y_M}`. -/
def cexYs (M : ℕ) : List ℕ := (List.range (M + 1)).map (cexY M)

/-- The chain indices `1, …, M`. -/
def cexCs (M : ℕ) : List ℕ := (List.range M).map (· + 1)

/-- `X' = X ∪ {u_{c,s} : s < r}`. -/
def cexXp (M r : ℕ) : List ℕ :=
  cexXs M ++ (cexCs M).flatMap fun c => (List.range (r - 1)).map fun s => cexU M r c (s + 1)

/-- `Y' = Y ∪ {u_{c,r}}`. -/
def cexYp (M r : ℕ) : List ℕ := cexYs M ++ (cexCs M).map fun c => cexU M r c r

/-- `busy(Z)`: `Q` repetitions of the star `(z, hub)`, `z ∈ Z \ {hub}`. -/
def busyPairs (Q : ℕ) (Z : List ℕ) (hub : ℕ) : List (ℕ × ℕ) :=
  (List.replicate Q ((Z.filter (· ≠ hub)).map fun z => (z, hub))).flatten

/-- The sites of chain `c`: `w_0 = x_c`, `w_s = u_{c,s}` (`1 ≤ s ≤ r`), `w_{r+1} = y_c`. -/
def chainSite (M r c i : ℕ) : ℕ := if i = 0 then c else if i ≤ r then cexU M r c i else cexY M c

/-- `chain_c = (w_0, w_1), (w_1, w_2), …, (w_r, w_{r+1})`. -/
def chainPairs (M r c : ℕ) : List (ℕ × ℕ) :=
  (List.range (r + 1)).map fun i => (chainSite M r c i, chainSite M r c (i + 1))

/-- The zipper of chain `c`: for `s = r-1` down to `1`, the gates `(w_t, w_{s-1})`, `t = s, …, r-1`. -/
def zipperPairs (M r c : ℕ) : List (ℕ × ℕ) :=
  ((List.range (r - 1)).reverse.map (· + 1)).flatMap fun s =>
    (List.range (r - s)).map fun i => (chainSite M r c (s + i), chainSite M r c (s - 1))

/-- `P_M = busy(X) busy(Y) | chain_1 ⋯ chain_M | zipper busy(X') busy(Y')`, as directed pairs. -/
def cexPairs (M r Q : ℕ) : List (ℕ × ℕ) :=
  busyPairs Q (cexXs M) 0 ++ busyPairs Q (cexYs M) (cexY M 0) ++ (cexCs M).flatMap (chainPairs M r) ++
    (cexCs M).flatMap (zipperPairs M r) ++ busyPairs Q (cexXp M r) 0 ++ busyPairs Q (cexYp M r) (cexY M 0)

/-- The processed list `P_M`. -/
def cexList (M r Q : ℕ) : List (Gate (cexSites M r)) := pairGates (cexSites M r) (cexPairs M r Q)

/-- The bad-order directions of `P_M`. -/
def cexDirs (M r Q : ℕ) : List (Fin (cexSites M r) × Fin (cexSites M r)) :=
  pairDirs (cexSites M r) (cexPairs M r Q)

/-- `ρ_r = ∏_{m=1}^{r+1} (1 - θ^m)`. -/
def rhoCex (q : ℝ) (r : ℕ) : ℝ := ∏ m ∈ Icc 1 (r + 1), (1 - theta q ^ m)

/-- **Proposition 8(a)**: `m*(P_M) = m*(P_M^rev) = M` when `Q ≥ M`. -/
def CexMstar : Prop :=
  ∀ M r Q : ℕ, 1 ≤ M → 1 ≤ r → M ≤ Q →
    mstar (cexList M r Q) = M ∧ mstar (cexList M r Q).reverse = M

/-- **Proposition 8(b)**: the bad order. `cexDirs` orients `P_M`, and the process with these directions has
`E_{p'}[c_A - 1] = (1 - ρ_r)^M`, so `δ(S_M) ≥ (1 - ρ_r)^M`. -/
def CexBadOrder : Prop :=
  ∀ (M r Q : ℕ) (q : ℝ), 1 ≤ M → 1 ≤ r → 1 ≤ Q → 1 < q →
    IsOrientation (cexList M r Q) (cexDirs M r Q) ∧
      fixValue (theta q) (cexDirs M r Q) ⊥ = (1 - rhoCex q r) ^ M

/-- **Proposition 8(c)**: the good order. For the adaptive adversary on `P_M^rev`,
`V ≤ θ^M + 4((1 + θ^Q)^{n-2} - 1)`. -/
def CexGoodOrder : Prop :=
  ∀ (M r Q : ℕ) (q : ℝ), 1 ≤ M → 1 ≤ r → 1 ≤ Q → 1 < q →
    advValue (theta q) excess (cexList M r Q).reverse ⊥ ≤
      theta q ^ M + 4 * ((1 + theta q ^ Q) ^ (cexSites M r - 2) - 1)

/-- **Proposition 8, conclusion (i)**: for `c > c₀ = log(1/(1-ρ_r))/log(1/θ)` and any `C`, `a`, some schedule `S`
(with `m*(S) = k` finite) and some orientation `D` of `S^rev` have `fixValue θ D ⊥ > C n^a θ^{c k}`; so
`δ(S) ≤ C n^a θ^{c m*(S)}` fails. -/
def CexRefutes : Prop :=
  ∀ (q : ℝ) (r : ℕ) (C a c : ℝ), 1 < q → 1 ≤ r →
    Real.log (1 / (1 - rhoCex q r)) / Real.log (1 / theta q) < c →
    ∃ (n : ℕ) (S : List (Gate n)) (D : List (Fin n × Fin n)) (k : ℕ), 2 ≤ n ∧
      IsOrientation S.reverse D ∧ mstar S = k ∧
      C * (n : ℝ) ^ a * theta q ^ (c * k) < fixValue (theta q) D ⊥

end BlockEquilibration

import Mathlib

/-!
# Strong additive-error 2-designs: statements of Theorems 1 and 2

Note: `Designs/TwoCopies/note/strong_additive.md` (2026-11-22), Sections 1–3. This file imports only Mathlib and is the
audit surface; the proofs are in `Designs/TwoCopies/VoterReduction/ReductionProof.lean`.

## Setting

`n` qudits of dimension `q`; the register has the basis `Reg n q = Fin n → Fin q`. A schedule is
`S : Fin L → Edge n` in firing order (`S 0` fires first); an edge is an ordered pair of distinct sites. With gates
`g : Fin L → U(q²)` the circuit is `U = U_L ⋯ U_1` (`circuit`), the gate `g k` acting on the sites `S k` by
`embedGate`. Gates are i.i.d. Haar (`gateMeasure`); the reference ensemble is Haar on `U(q^n)` (`haar (Reg n q)`).

Pauli strings are `PString n q = Fin n → Fin q × Fin q`; the string `s` is the operator `⊗ᵢ X^{aᵢ} Z^{bᵢ}`
(`pauli`, `weyl`), and `0` is the identity string.

## Main definitions

* `gateKernel e`, `circuitKernel S = K_{e_L} ⋯ K_{e_1}` (processes the last gate first), `haarKernel`;
  `tau S = max_{s ≠ 0} TV(K_S(s, ·), K_H(s, ·))`; `rev S` is the reversed schedule.
* Two-query experiments (`Experiment`): ancilla `α`, state `ρ`, unitary `V` between the queries, and a two-outcome
  measurement `{E, 1 - E}`. A query is one of `U, Uᵀ, U†, Ū` (`Query`). The output is
  `σ_U = (Q₂ ⊗ 1) V (Q₁ ⊗ 1) ρ (…)†` and `advantage` is `|E_S tr(E σ_U) − E_Haar tr(E σ_U)|`. The supremum of the
  advantage over `E` is the trace distance (Helstrom), so the supremum over experiments is `ε_str` of the note.
  A query is `forward` if it is `U` or `Uᵀ`; a pair is mixed if exactly one query is forward.
* `RelErr S ε`: relative error `ε` in completely positive order, as Loewner bounds on the Choi matrix
  `E[vec(U ⊗ U) vec(U ⊗ U)†]`.
* `suppKernel S` (the support chain, reverse firing order), `voterKernel S` (the biased voter model, firing
  order), `alphaAt S y` (probability that the voter started at `{y}` is neither extinct nor fixed), `alpha S`.

## Main statements

* `HaarPauliTwirl`, `CircuitPauliTwirl` (Lemmas 1–2 in the form used): Pauli-basis twirl of the circuit and of Haar.
* `Theorem1Mixed`: for every mixed type pair, the best advantage is exactly `tau S` (last query `U†` or `Uᵀ`) or
  `tau (rev S)` (last query `U` or `Ū`).
* `Theorem1Same`: for both queries forward or both backward, relative error `ε` bounds the advantage by `ε`.
* `SupportLumping`: `K_S(s, s') = k_S(supp s, supp s') (q² − 1)^{−|supp s'|}` when every site is touched.
* `Theorem2`: `α/(2n) − q^{−2n} ≤ τ ≤ ∑_y α_y ≤ n α`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

/-! ## Unitary groups and Haar measure -/

/-- The unitary group of `ℂ^ι`. -/
abbrev UG (ι : Type*) [Fintype ι] [DecidableEq ι] := Matrix.unitaryGroup ι ℂ

instance instCompactSpaceUG (ι : Type*) [Fintype ι] [DecidableEq ι] : CompactSpace (UG ι) := by
  refine isCompact_iff_compactSpace.mp ?_
  let K : Set (Matrix ι ι ℂ) := {U | ∀ i j, U i j ∈ Metric.closedBall (0:ℂ) 1}
  have hK : IsCompact K := by
    have hK' : K = Set.pi Set.univ (fun _ : ι => Set.pi Set.univ
        (fun _ : ι => Metric.closedBall (0:ℂ) 1)) := by
      ext U
      simp only [K, Set.mem_ofPred_eq]
      exact ⟨fun h => Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => h i j,
        fun h i j => Set.mem_univ_pi.mp (Set.mem_univ_pi.mp h i) j⟩
    rw [hK']
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hK.of_isClosed_subset (isClosed_unitary (R := Matrix ι ι ℂ)) ?_
  intro U hU i j
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary hU i j

instance (ι : Type*) [Fintype ι] [DecidableEq ι] : Nonempty (UG ι) := ⟨1⟩

/-- Haar probability measure on `U(ι)`. -/
def haar (ι : Type*) [Fintype ι] [DecidableEq ι] : Measure (UG ι) := Measure.haarMeasure ⊤

/-! ## Register, Pauli strings, gates and circuits -/

/-- Basis of the `n`-qudit register. -/
abbrev Reg (n q : ℕ) := Fin n → Fin q

/-- Pauli strings: a label `(a, b)` per site, standing for `X^a Z^b`. -/
abbrev PString (n q : ℕ) := Fin n → Fin q × Fin q

/-- An edge: an ordered pair of distinct sites. -/
abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 ≠ e.2}

variable {n q : ℕ}

/-- `ω = e^{2πi/q}`. -/
def omega (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

/-- The Weyl operator `X^a Z^b`: `(X^a Z^b)_{x y} = [x = y + a] ω^{b y}`. -/
def weyl (q : ℕ) (l : Fin q × Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun x y => if x = y + l.1 then omega q ^ ((l.2 : ℕ) * (y : ℕ)) else 0

/-- The Pauli string operator `⊗ᵢ X^{aᵢ} Z^{bᵢ}` on the register. -/
def pauli (s : PString n q) : Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.of fun x y => ∏ i, weyl q (s i) (x i) (y i)

/-- A two-site gate `u` on `ℂ^q ⊗ ℂ^q` acting on the sites `e = (i, j)` of the register. -/
def embedGate (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.of fun x y =>
    if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k then u (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) else 0

/-- The circuit `U = U_L ⋯ U_1` of the schedule `S` (firing order: `S 0` first) with gates `g`. -/
def circuit {L : ℕ} (S : Fin L → Edge n) (g : Fin L → UG (Fin q × Fin q)) : Matrix (Reg n q) (Reg n q) ℂ :=
  (List.ofFn fun k => embedGate (S k) (g k : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)).reverse.prod

/-- The reversed schedule `S^rev = (e_L, …, e_1)`. -/
def rev {L : ℕ} (S : Fin L → Edge n) : Fin L → Edge n := S ∘ Fin.rev

/-- Every site is touched by some gate. -/
def EveryTouched {L : ℕ} (S : Fin L → Edge n) : Prop := ∀ k : Fin n, ∃ i, (S i).1.1 = k ∨ (S i).1.2 = k

/-- Law of the gates: i.i.d. Haar on `U(q²)`. -/
def gateMeasure (q L : ℕ) : Measure (Fin L → UG (Fin q × Fin q)) := Measure.pi fun _ => haar (Fin q × Fin q)

/-- Circuit average of a matrix-valued function of `U` (entrywise). -/
def circAvgMat {L : ℕ} {ι κ : Type*} (S : Fin L → Edge n) (F : Matrix (Reg n q) (Reg n q) ℂ → Matrix ι κ ℂ) :
    Matrix ι κ ℂ :=
  Matrix.of fun i j => ∫ g, F (circuit S g) i j ∂ gateMeasure q L

/-- Haar average of a matrix-valued function of `U` (entrywise). -/
def haarAvgMat {ι κ : Type*} (F : Matrix (Reg n q) (Reg n q) ℂ → Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  Matrix.of fun i j => ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) i j ∂ haar (Reg n q)

/-! ## The Pauli-string Markov chain -/

section Kernels

variable [NeZero q]

/-- The gate kernel `K_e`: if `s` is the identity on `e` then `s' = s`; otherwise `s' = s` off `e` and `s'|_e` is
uniform over the `q⁴ − 1` non-identity two-site labels. -/
def gateKernel (e : Edge n) : Matrix (PString n q) (PString n q) ℝ := fun s s' =>
  if s e.1.1 = 0 ∧ s e.1.2 = 0 then (if s' = s then 1 else 0)
  else if (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → s' k = s k) ∧ ¬(s' e.1.1 = 0 ∧ s' e.1.2 = 0) then
    1 / ((q : ℝ) ^ 4 - 1)
  else 0

/-- `K_S = K_{e_L} ⋯ K_{e_1}`: the chain of `s ↦ U† s U`, which processes the last gate first. -/
def circuitKernel {L : ℕ} (S : Fin L → Edge n) : Matrix (PString n q) (PString n q) ℝ :=
  (List.ofFn fun k => gateKernel (q := q) (S k)).reverse.prod

/-- The Haar kernel: identity to identity, otherwise uniform over the `q^{2n} − 1` non-identity strings. -/
def haarKernel : Matrix (PString n q) (PString n q) ℝ := fun s s' =>
  if s = 0 then (if s' = 0 then 1 else 0) else if s' = 0 then 0 else 1 / ((q : ℝ) ^ (2 * n) - 1)

/-- Total variation distance of two functions on a finite type. -/
def tv {β : Type*} [Fintype β] (μ ν : β → ℝ) : ℝ := (1 / 2) * ∑ b, |μ b - ν b|

/-- `τ(S) = max_{s ≠ 0} TV(K_S(s, ·), K_H(s, ·))`. -/
def tau {L : ℕ} (S : Fin L → Edge n) : ℝ :=
  ⨆ s : {s : PString n q // s ≠ 0}, tv (circuitKernel (q := q) S s.1) (haarKernel s.1)

end Kernels

/-! ## Two-query experiments -/

/-- The four query types `U, Uᵀ, U†, Ū`. -/
inductive Query
  | fwd
  | trans
  | adj
  | conj
  deriving DecidableEq

/-- The matrix queried. -/
def Query.apply {ι : Type*} : Query → Matrix ι ι ℂ → Matrix ι ι ℂ
  | .fwd, U => U
  | .trans, U => Uᵀ
  | .adj, U => Uᴴ
  | .conj, U => U.map star

/-- `U` and `Uᵀ` are forward queries, `U†` and `Ū` backward ones. -/
def Query.forward : Query → Bool
  | .fwd => true
  | .trans => true
  | .adj => false
  | .conj => false

/-- A two-query experiment with ancilla `α`: input state `ρ`, unitary `V` applied between the two queries, and the
effect `E` of a two-outcome measurement. -/
structure Experiment (n q : ℕ) (α : Type*) [Fintype α] [DecidableEq α] where
  ρ : Matrix (Reg n q × α) (Reg n q × α) ℂ
  ρ_psd : ρ.PosSemidef
  ρ_trace : ρ.trace = 1
  V : Matrix (Reg n q × α) (Reg n q × α) ℂ
  V_unitary : V ∈ unitary (Matrix (Reg n q × α) (Reg n q × α) ℂ)
  E : Matrix (Reg n q × α) (Reg n q × α) ℂ
  E_psd : E.PosSemidef
  E_le_one : (1 - E).PosSemidef

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Output state `σ_U = Y ρ Y†` with `Y = (Q₂ U ⊗ 1) V (Q₁ U ⊗ 1)`. -/
def output (Q₁ Q₂ : Query) (x : Experiment n q α) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  let Y := (Q₂.apply U ⊗ₖ (1 : Matrix α α ℂ)) * x.V * (Q₁.apply U ⊗ₖ (1 : Matrix α α ℂ))
  Y * x.ρ * Yᴴ

/-- Probability of the outcome `E`. -/
def accept (Q₁ Q₂ : Query) (x : Experiment n q α) (U : Matrix (Reg n q) (Reg n q) ℂ) : ℝ :=
  (x.E * output Q₁ Q₂ x U).trace.re

/-- Distinguishing advantage of the experiment between the circuit ensemble and Haar. -/
def advantage {L : ℕ} (S : Fin L → Edge n) (Q₁ Q₂ : Query) (x : Experiment n q α) : ℝ :=
  |(∫ g, accept Q₁ Q₂ x (circuit S g) ∂ gateMeasure q L) -
    ∫ U, accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ haar (Reg n q)|

/-- The value of `ε_mix` for a mixed pair with last query `Q₂`: `τ(S)` if `Q₂ ∈ {U†, Uᵀ}`, `τ(S^rev)` if
`Q₂ ∈ {U, Ū}`. -/
def tauFor [NeZero q] {L : ℕ} (S : Fin L → Edge n) : Query → ℝ
  | .adj => tau (q := q) S
  | .trans => tau (q := q) S
  | .fwd => tau (q := q) (rev S)
  | .conj => tau (q := q) (rev S)

/-! ## Relative error -/

/-- The Choi matrix `E[vec(U ⊗ U) vec(U ⊗ U)†]` of the two-fold channel `X ↦ E (U ⊗ U) X (U ⊗ U)†`, for an averaging
functional `avg`. -/
def choi2 (avg : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ) :
    Matrix ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ℂ :=
  Matrix.of fun k l => avg fun U => (U ⊗ₖ U) k.1 k.2 * star ((U ⊗ₖ U) l.1 l.2)

/-- Relative error `ε` in completely positive order: `(1 − ε) Φ_H ≤ Φ_S ≤ (1 + ε) Φ_H`. -/
def RelErr {L : ℕ} (S : Fin L → Edge n) (ε : ℝ) : Prop :=
  let JS := choi2 (n := n) (q := q) fun F => ∫ g, F (circuit S g) ∂ gateMeasure q L
  let JH := choi2 (n := n) (q := q) fun F => ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ haar (Reg n q)
  (JS - ((1 - ε : ℝ) : ℂ) • JH).PosSemidef ∧ (((1 + ε : ℝ) : ℂ) • JH - JS).PosSemidef

/-! ## Support chain and biased voter model -/

/-- `a = (q² − 1)/(q² + 1)`. -/
def coefA (q : ℕ) : ℝ := ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1)

/-- `b = 1/(q² + 1)`. -/
def coefB (q : ℕ) : ℝ := 1 / ((q : ℝ) ^ 2 + 1)

/-- `p = a + b = q²/(q² + 1)`. -/
def coefP (q : ℕ) : ℝ := (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1)

/-- One gate of the support chain: if `T` misses both sites nothing happens; otherwise `T ∩ {i, j}` becomes
`{i, j}` w.p. `a`, `{i}` w.p. `b`, `{j}` w.p. `b`. -/
def suppGate (q : ℕ) (e : Edge n) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := fun T T' =>
  if e.1.1 ∉ T ∧ e.1.2 ∉ T then (if T' = T then 1 else 0)
  else if T' = insert e.1.1 (insert e.1.2 T) then coefA q
  else if T' = insert e.1.1 (T.erase e.1.2) then coefB q
  else if T' = insert e.1.2 (T.erase e.1.1) then coefB q
  else 0

/-- The support chain `k_S = k_{e_L} ⋯ k_{e_1}` (reverse firing order, like `circuitKernel`). -/
def suppKernel {L : ℕ} (q : ℕ) (S : Fin L → Edge n) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  (List.ofFn fun k => suppGate q (S k)).reverse.prod

/-- Support of a Pauli string. -/
def supp [NeZero q] (s : PString n q) : Finset (Fin n) := Finset.univ.filter fun i => s i ≠ 0

/-- One gate of the biased voter model: if exactly one endpoint is in `D`, both join w.p. `p` and both leave
w.p. `1 − p`; otherwise nothing happens. -/
def voterGate (q : ℕ) (e : Edge n) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := fun D D' =>
  if (e.1.1 ∈ D ∧ e.1.2 ∉ D) ∨ (e.1.1 ∉ D ∧ e.1.2 ∈ D) then
    (if D' = insert e.1.1 (insert e.1.2 D) then coefP q
     else if D' = (D.erase e.1.1).erase e.1.2 then 1 - coefP q else 0)
  else (if D' = D then 1 else 0)

/-- The voter model run in firing order: `voterKernel S D D'` is the probability of ending at `D'` from `D`. -/
def voterKernel {L : ℕ} (q : ℕ) (S : Fin L → Edge n) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  (List.ofFn fun k => voterGate q (S k)).prod

/-- `α_y(S)`: the voter started at `{y}` is neither extinct nor fixed at the end. -/
def alphaAt {L : ℕ} (q : ℕ) (S : Fin L → Edge n) (y : Fin n) : ℝ :=
  1 - voterKernel q S {y} ∅ - voterKernel q S {y} Finset.univ

/-- `α(S) = max_y α_y(S)`. -/
def alpha {L : ℕ} (q : ℕ) (S : Fin L → Edge n) : ℝ := ⨆ y : Fin n, alphaAt q S y

/-! ## Statements -/

/-- Lemma 1 for the Haar ensemble on the whole register: `E[(U†sU) X (U†tU)†] = δ_{st} ∑_{s'} K_H(s, s') s' X s'†`. -/
def HaarPauliTwirl : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 1 ≤ n → ∀ (s t : PString n q) (X : Matrix (Reg n q) (Reg n q) ℂ),
    haarAvgMat (fun U => Uᴴ * pauli s * U * X * (Uᴴ * pauli t * U)ᴴ) =
      if s = t then ∑ s', ((haarKernel s s' : ℝ) : ℂ) • (pauli s' * X * (pauli s')ᴴ) else 0

/-- Lemma 2: `E_S[(U†sU) X (U†tU)†] = δ_{st} ∑_{s'} K_S(s, s') s' X s'†`, and the same for `U s U†` with
`K_{S^rev}`. -/
def CircuitPauliTwirl : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → ∀ (L : ℕ) (S : Fin L → Edge n), EveryTouched S →
    ∀ (s t : PString n q) (X : Matrix (Reg n q) (Reg n q) ℂ),
      circAvgMat S (fun U => Uᴴ * pauli s * U * X * (Uᴴ * pauli t * U)ᴴ) =
        (if s = t then ∑ s', ((circuitKernel S s s' : ℝ) : ℂ) • (pauli s' * X * (pauli s')ᴴ) else 0) ∧
      circAvgMat S (fun U => U * pauli s * Uᴴ * X * (U * pauli t * Uᴴ)ᴴ) =
        (if s = t then ∑ s', ((circuitKernel (rev S) s s' : ℝ) : ℂ) • (pauli s' * X * (pauli s')ᴴ) else 0)

/-- Theorem 1, mixed types: for one forward and one backward query, in either order, every experiment has
advantage at most `tauFor S Q₂`, and some experiment (with ancilla a copy of the register) attains it. -/
def Theorem1Mixed : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → ∀ (L : ℕ) (S : Fin L → Edge n), EveryTouched S →
    ∀ Q₁ Q₂ : Query, Q₁.forward ≠ Q₂.forward →
      (∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ tauFor (q := q) S Q₂) ∧
      ∃ x : Experiment n q (Reg n q), advantage S Q₁ Q₂ x = tauFor (q := q) S Q₂

/-- Theorem 1, same types: relative error `ε` bounds the advantage of every experiment whose two queries are both
forward or both backward. -/
def Theorem1Same : Prop :=
  ∀ (n q : ℕ) (L : ℕ) (S : Fin L → Edge n) (ε : ℝ), 0 ≤ ε → RelErr (q := q) S ε →
    ∀ Q₁ Q₂ : Query, Q₁.forward = Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε

/-- Lumping onto supports: `K_S(s, s') = k_S(supp s, supp s') (q² − 1)^{−|supp s'|}` when every site is touched. -/
def SupportLumping : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → ∀ (L : ℕ) (S : Fin L → Edge n), EveryTouched S →
    ∀ s s' : PString n q,
      circuitKernel S s s' = suppKernel q S (supp s) (supp s') / ((q : ℝ) ^ 2 - 1) ^ (supp s').card

/-- Theorem 2: `α(S)/(2n) − q^{−2n} ≤ τ(S) ≤ ∑_y α_y(S) ≤ n α(S)`. -/
def Theorem2 : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (L : ℕ) (S : Fin L → Edge n), EveryTouched S →
    alpha q S / (2 * n) - 1 / (q : ℝ) ^ (2 * n) ≤ tau (q := q) S ∧
    tau (q := q) S ≤ ∑ y, alphaAt q S y ∧
    ∑ y, alphaAt q S y ≤ n * alpha q S

end StrongDesign

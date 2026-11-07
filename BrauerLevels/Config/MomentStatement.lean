import Mathlib
import BrauerLevels.Config.Defs
import BrauerLevels.Levels.Statement

/-!
# Moment operators of the operator model (note §2.1): statements

Note: `BrauerLevels/note/main.tex`, §2.1 (L116–132). This file imports only Mathlib,
`BrauerLevels/Config/Defs.lean` and `BrauerLevels/Levels/Statement.lean` and is the audit surface
for §2.1. Proofs are in `BrauerLevels/Config/Moment.lean`, which also builds the tower
`operatorTower q` (spaces `Hilb q t`, maps `L`, `R`, `iota` of `Defs.lean`) and proves its axiom
(A2) (`operatorTower_A2`, L124).

## Model

The physical space is `ℂ^{Phys q}`, `Phys q = ∀ x, Fin (q x)`, of dimension `D = ∏ₓ qₓ` (L119;
the note's example is `D = q^N`, L132). A vector `v : Hilb q t` is the operator `X` on
`(ℂ^D)^{⊗t}` with entries `X_{j i} = v(i, j)` in the site-factored convention of `Defs.lean`: at site `s`, `(y s).2` is the ket
(row) multi-index and `(y s).1` the bra (column) multi-index; the physical index of replica `r` is
`ket y r = fun s => (y s).2 r` (row) and `bra y r = fun s => (y s).1 r` (column).

## Main definitions

* `conjMat U t`: the matrix of `X ↦ U^{⊗t} X U^{†⊗t}` on `Hilb q t`,
  `conjMat U t y y' = ∏ᵣ U(ket y r, ket y' r) · conj U(bra y r, bra y' r)`;
* `conjU q t U`: that map for a unitary `U` (L125, the integrand of `Φ^μ_t`);
* `momentOp μ U t`: the moment operator `Φ^μ_t = ∫ U^{⊗t} X U^{†⊗t} dμ` (L125) for a random unitary
  `U : Ω → U(D)` on a measure space `(Ω, μ)`, defined entrywise by the Bochner integral of
  `conjMat`; a probability measure on `U(D)` is the case `Ω = U(D)`, `U = id`;
* `OpAdmissible q Φ`: the four conditions of `Tower.Admissible` (Definition 1.2, L53–61) for the
  operator model, spelled out with the maps of `Defs.lean`;
* `opTop q n`: the top level `T_n = (J^{(1)}_n)ᗮ` of the operator model (L63–72), spelled out:
  `T_0 = ⊤` and `T_{n+1} = (span {L g R h ι w})ᗮ`.

## Main statements

* `ConjUAdmissible` (L124–130): `t ↦ conjU q t U` is admissible for every unitary `U`.
* `MomentFinAdmissible` (L124–125, finitely supported measures): `t ↦ ∑ᵢ wᵢ conjU q t Uᵢ` is admissible
  for finitely many unitaries `Uᵢ` and any complex weights `wᵢ`.
* `MomentAdmissible` (L124–125): `t ↦ momentOp μ U t` is admissible for every finite measure `μ` and
  every random unitary `U` with measurable entries.
* `OpAdmissibleOne`, `OpAdmissibleAdd`, `OpAdmissibleComp`, `OpAdmissibleSmul` (L132): admissible
  families of the operator model are closed under the algebra operations, so every noncommutative
  polynomial in moment operators (e.g. a brickwork circuit) is admissible.
* `OpNewEigenvalues`, `OpRootMultiplicityTop` (L132, Theorem 1.5(c) applied): for every admissible
  family `Φ` of the operator model, an eigenvalue of `Φ_n` that is not an eigenvalue of any `Φ_s`,
  `s < n`, is an eigenvalue of `Φ_n | T_n`; and if `μ₀ ∉ spec (Φ_s | T_s)` for all `s < n`, it has
  the same algebraic multiplicity in `Φ_n` and in `Φ_n | T_n`.
* `MomentNewEigenvalues`, `MomentRootMultiplicityTop` (moment operators `Φ^μ`) and
  `MomentFinNewEigenvalues`, `MomentFinRootMultiplicityTop` (finite averages `∑ᵢ wᵢ conjU Uᵢ`):
  the same two conclusions, specialised.
-/

open Equiv BrickworkGap MeasureTheory

noncomputable section

namespace BrauerLevels

variable {N : ℕ}

/-- The physical index set `∏ₓ [qₓ]` of the `N`-site system, of size `D = ∏ₓ qₓ`. -/
abbrev Phys (q : Fin N → ℕ) : Type := (x : Fin N) → Fin (q x)

/-- The ket (row) physical index of replica `r`. -/
def ket {q : Fin N → ℕ} {t : ℕ} (y : Cfg q t) (r : Fin t) : Phys q := fun s => (y s).2 r

/-- The bra (column) physical index of replica `r`. -/
def bra {q : Fin N → ℕ} {t : ℕ} (y : Cfg q t) (r : Fin t) : Phys q := fun s => (y s).1 r

/-- The matrix of `X ↦ U^{⊗t} X U^{†⊗t}` on `Hilb q t`:
`(U^{⊗t} X U^{†⊗t})_{j i} = ∑_{j' i'} ∏ᵣ U_{jᵣ j'ᵣ} X_{j' i'} conj U_{iᵣ i'ᵣ}`. -/
def conjMat {q : Fin N → ℕ} (U : Matrix (Phys q) (Phys q) ℂ) (t : ℕ) :
    Matrix (Cfg q t) (Cfg q t) ℂ :=
  fun y y' => ∏ r, U (ket y r) (ket y' r) * star (U (bra y r) (bra y' r))

/-- The conjugation `X ↦ U^{⊗t} X U^{†⊗t}` on `Hilb q t` (L125). -/
def conjU (q : Fin N → ℕ) (t : ℕ) (U : Matrix.unitaryGroup (Phys q) ℂ) :
    Hilb q t →ₗ[ℂ] Hilb q t where
  toFun v := WithLp.toLp 2 fun y => ∑ y', conjMat (U : Matrix (Phys q) (Phys q) ℂ) t y y' * v y'
  map_add' v w := by
    ext y
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext y
    simp [Finset.mul_sum, mul_left_comm]

/-- The moment operator `Φ^μ_t(X) = ∫ U^{⊗t} X U^{†⊗t} dμ` (L125), entrywise. -/
def momentOp {q : Fin N → ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Matrix.unitaryGroup (Phys q) ℂ) (t : ℕ) : Hilb q t →ₗ[ℂ] Hilb q t where
  toFun v := WithLp.toLp 2 fun y =>
    ∑ y', (∫ ω, conjMat ((U ω : Matrix (Phys q) (Phys q) ℂ)) t y y' ∂μ) * v y'
  map_add' v w := by
    ext y
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext y
    simp [Finset.mul_sum, mul_left_comm]

/-- Admissibility (Definition 1.2) for the operator model, with the maps of `Defs.lean`. -/
structure OpAdmissible (q : Fin N → ℕ) (Φ : ∀ t, Module.End ℂ (Hilb q t)) : Prop where
  comm_L : ∀ t (g : Perm (Fin t)), Φ t ∘ₗ L g = L g ∘ₗ Φ t
  comm_R : ∀ t (g : Perm (Fin t)), Φ t ∘ₗ R g = R g ∘ₗ Φ t
  comm_iota : ∀ t, Φ (t + 1) ∘ₗ iota = iota ∘ₗ Φ t
  comm_Tr : ∀ t, Tr ∘ₗ Φ (t + 1) = Φ t ∘ₗ Tr

/-- The top level `T_n = (J^{(1)}_n)ᗮ` of the operator model: `T_0 = ⊤` and
`T_{n+1} = (span {L g R h ι w : g, h ∈ S_{n+1}, w ∈ H_n})ᗮ`. -/
def opTop (q : Fin N → ℕ) : (n : ℕ) → Submodule ℂ (Hilb q n)
  | 0 => ⊤
  | n + 1 => (Submodule.span ℂ
      {v | ∃ (g h : Perm (Fin (n + 1))) (w : Hilb q n), v = L g (R h (iota w))})ᗮ

/-- **L124–130.** Conjugation by a unitary is admissible. -/
def ConjUAdmissible : Prop :=
  ∀ (N : ℕ) (q : Fin N → ℕ) (U : Matrix.unitaryGroup (Phys q) ℂ),
    OpAdmissible q fun t => conjU q t U

/-- **L124–125** for finitely supported measures (any complex weights). -/
def MomentFinAdmissible : Prop :=
  ∀ (N : ℕ) (q : Fin N → ℕ) (ι : Type) [Fintype ι] (w : ι → ℂ)
    (U : ι → Matrix.unitaryGroup (Phys q) ℂ),
    OpAdmissible q fun t => ∑ i, w i • conjU q t (U i)

/-- **L124–125.** The moment operator of a random unitary with measurable entries is admissible. -/
def MomentAdmissible : Prop :=
  ∀ (N : ℕ) (q : Fin N → ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (U : Ω → Matrix.unitaryGroup (Phys q) ℂ),
    (∀ i j, Measurable fun ω => (U ω : Matrix (Phys q) (Phys q) ℂ) i j) →
      OpAdmissible q (momentOp μ U)

/-! ### Closure ("noncommutative polynomials in moment operators", L132) -/

/-- **L132.** The identity family is admissible. -/
def OpAdmissibleOne : Prop :=
  ∀ (N : ℕ) (q : Fin N → ℕ), OpAdmissible q fun t => (LinearMap.id : Module.End ℂ (Hilb q t))

/-- **L132.** Sums of admissible families are admissible. -/
def OpAdmissibleAdd : Prop :=
  ∀ (N : ℕ) (q : Fin N → ℕ) (Φ Ψ : ∀ t, Module.End ℂ (Hilb q t)),
    OpAdmissible q Φ → OpAdmissible q Ψ → OpAdmissible q fun t => Φ t + Ψ t

/-- **L132.** Composites of admissible families are admissible (e.g. a brickwork circuit, the
composite of its layers' moment operators). -/
def OpAdmissibleComp : Prop :=
  ∀ (N : ℕ) (q : Fin N → ℕ) (Φ Ψ : ∀ t, Module.End ℂ (Hilb q t)),
    OpAdmissible q Φ → OpAdmissible q Ψ → OpAdmissible q fun t => Φ t ∘ₗ Ψ t

/-- **L132.** Scalar multiples of admissible families are admissible. -/
def OpAdmissibleSmul : Prop :=
  ∀ (N : ℕ) (q : Fin N → ℕ) (c : ℂ) (Φ : ∀ t, Module.End ℂ (Hilb q t)),
    OpAdmissible q Φ → OpAdmissible q fun t => c • Φ t

/-! ### Theorem 1.5(c) applies (L132) -/

/-- **L132 with Theorem 1.5(c)**, for any admissible family of the operator model: an eigenvalue of
`Φ_n` that is not an eigenvalue of any `Φ_s`, `s < n`, is an eigenvalue of `Φ_n | T_n`. -/
def OpNewEigenvalues : Prop :=
  ∀ (N : ℕ) (q : Fin N → ℕ) (Φ : ∀ t, Module.End ℂ (Hilb q t)), OpAdmissible q Φ →
    ∀ n (μ₀ : ℂ), (Φ n).charpoly.IsRoot μ₀ → (∀ s < n, ¬ (Φ s).charpoly.IsRoot μ₀) →
      ∃ hT : (∀ v ∈ opTop q n, Φ n v ∈ opTop q n), ((Φ n).restrict hT).charpoly.IsRoot μ₀

/-- **L132 with Theorem 1.5(c)**, multiplicity, for any admissible family of the operator model:
an eigenvalue `μ₀ ∉ ⋃_{s<n} spec (Φ_s | T_s)` has the same algebraic multiplicity in `Φ_n` and in
`Φ_n | T_n`. -/
def OpRootMultiplicityTop : Prop :=
  ∀ (N : ℕ) (q : Fin N → ℕ) (Φ : ∀ t, Module.End ℂ (Hilb q t)), OpAdmissible q Φ →
    ∀ n (μ₀ : ℂ),
      (∀ s < n, ∀ hT : (∀ v ∈ opTop q s, Φ s v ∈ opTop q s),
        ¬ ((Φ s).restrict hT).charpoly.IsRoot μ₀) →
      ∀ hT : (∀ v ∈ opTop q n, Φ n v ∈ opTop q n),
        (Φ n).charpoly.rootMultiplicity μ₀ = ((Φ n).restrict hT).charpoly.rootMultiplicity μ₀

/-- **L132 with Theorem 1.5(c).** New eigenvalues of a moment operator live on the top level. -/
def MomentNewEigenvalues : Prop :=
  ∀ (N : ℕ) (q : Fin N → ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (U : Ω → Matrix.unitaryGroup (Phys q) ℂ),
    (∀ i j, Measurable fun ω => (U ω : Matrix (Phys q) (Phys q) ℂ) i j) →
      ∀ n (μ₀ : ℂ), (momentOp μ U n).charpoly.IsRoot μ₀ →
        (∀ s < n, ¬ (momentOp μ U s).charpoly.IsRoot μ₀) →
          ∃ hT : (∀ v ∈ opTop q n, momentOp μ U n v ∈ opTop q n),
            ((momentOp μ U n).restrict hT).charpoly.IsRoot μ₀

/-- **L132 with Theorem 1.5(c)**, multiplicity: an eigenvalue `μ₀ ∉ ⋃_{s<n} spec (Φ^μ_s | T_s)`
has the same algebraic multiplicity in `Φ^μ_n` and in `Φ^μ_n | T_n`. -/
def MomentRootMultiplicityTop : Prop :=
  ∀ (N : ℕ) (q : Fin N → ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (U : Ω → Matrix.unitaryGroup (Phys q) ℂ),
    (∀ i j, Measurable fun ω => (U ω : Matrix (Phys q) (Phys q) ℂ) i j) →
      ∀ n (μ₀ : ℂ),
        (∀ s < n, ∀ hT : (∀ v ∈ opTop q s, momentOp μ U s v ∈ opTop q s),
          ¬ ((momentOp μ U s).restrict hT).charpoly.IsRoot μ₀) →
        ∀ hT : (∀ v ∈ opTop q n, momentOp μ U n v ∈ opTop q n),
          (momentOp μ U n).charpoly.rootMultiplicity μ₀ =
            ((momentOp μ U n).restrict hT).charpoly.rootMultiplicity μ₀

/-- **L132 with Theorem 1.5(c)**, new eigenvalues, for a finite weighted average
`Φ_t = ∑ᵢ wᵢ conjU q t Uᵢ` (any complex weights). -/
def MomentFinNewEigenvalues : Prop :=
  ∀ (N : ℕ) (q : Fin N → ℕ) (ι : Type) [Fintype ι] (w : ι → ℂ)
    (U : ι → Matrix.unitaryGroup (Phys q) ℂ),
    let Φ : ∀ t, Module.End ℂ (Hilb q t) := fun t => ∑ i, w i • conjU q t (U i)
    ∀ n (μ₀ : ℂ), (Φ n).charpoly.IsRoot μ₀ → (∀ s < n, ¬ (Φ s).charpoly.IsRoot μ₀) →
      ∃ hT : (∀ v ∈ opTop q n, Φ n v ∈ opTop q n), ((Φ n).restrict hT).charpoly.IsRoot μ₀

/-- **L132 with Theorem 1.5(c)**, multiplicity, for a finite weighted average
`Φ_t = ∑ᵢ wᵢ conjU q t Uᵢ` (any complex weights). -/
def MomentFinRootMultiplicityTop : Prop :=
  ∀ (N : ℕ) (q : Fin N → ℕ) (ι : Type) [Fintype ι] (w : ι → ℂ)
    (U : ι → Matrix.unitaryGroup (Phys q) ℂ),
    let Φ : ∀ t, Module.End ℂ (Hilb q t) := fun t => ∑ i, w i • conjU q t (U i)
    ∀ n (μ₀ : ℂ),
      (∀ s < n, ∀ hT : (∀ v ∈ opTop q s, Φ s v ∈ opTop q s),
        ¬ ((Φ s).restrict hT).charpoly.IsRoot μ₀) →
      ∀ hT : (∀ v ∈ opTop q n, Φ n v ∈ opTop q n),
        (Φ n).charpoly.rootMultiplicity μ₀ = ((Φ n).restrict hT).charpoly.rootMultiplicity μ₀

end BrauerLevels

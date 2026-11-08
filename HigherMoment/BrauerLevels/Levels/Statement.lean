import Mathlib
import BrauerLevels.PermDefs

/-!
# Abstract Brauer levels and the new-eigenvalue theorem (note §1): statements

Note: `BrauerLevels/note/main.tex`, §1 (L35–130). This file imports only Mathlib and
`BrauerLevels/PermDefs.lean` and is the audit surface for §1. Proofs are in
`BrauerLevels/Levels/Basic.lean` (definitions, Lemma 1.4, closure, (a)), `Levels/Proof.lean` ((b), (c))
and `Levels/Sharp.lean` ((b) under (A2)); generic lemmas in `Levels/Charpoly.lean`.

## Main definitions

* `Tower` (Definition 1.1, L38–51): spaces `H t` for **all** `t : ℕ` (the note's `t_max` is dropped),
  commuting unitary representations `L t`, `R t` of `S_t`, maps `ι t : H t → H (t+1)` and axiom
  (A1). Index shift (see `BrauerLevels/README.md`): the note's `ι_t : H_{t-1} → H_t` is `ι (t-1)`
  here, and `Tr t := ι(t)†`. Axiom (A2) is the separate Prop `Tower.A2`.
* `Tower.Admissible` (Definition 1.2, L53–61).
* `Tower.J n k` (Definition 1.3, L63–72): the level `J^{(k)}_n ⊆ H n`, defined by recursion on `n`:
  `J n 0 = ⊤`, `J 0 (k+1) = ⊥`, `J (n+1) (k+1) = span {L g R h ι v : v ∈ J n k}`. `JEqSpan` states
  that this is the note's `span {L g R h ι^{(k)} v : v ∈ H_{n-k}}` (written with `n = s + k`), and the
  recursion also gives `J n (n+1) = ⊥` (`JBot`). `Tower.top n = (J n 1)ᗮ` is the top level `T_n` and
  `Tower.levelPart n l = J n (n-l) ⊓ (J n (n-l+1))ᗮ` is the level-`l` part `𝓛^n_l`.

## Main statements

* `JEqSpan`, `JAntitone`, `JBot`, `LevelPartTop`: the definitions agree with the note's.
* `LevelPartsOrthDecomp` (L70): `H_n = ⨁_{l=0}^{n} 𝓛^n_l` orthogonally.
* `TopLevelChar` (Lemma 1.4, L74–79): `T_{n+1} = {v : Tr L(g) R(h) v = 0 ∀ g h}`.
* `AdmissibleAdd`, `AdmissibleComp`, `AdmissibleSmul`, `AdmissibleAdjoint` (L60): closure.
* Theorem 1.5 (L81–93): (a) `LevelsInvariant`, `LevelPartsInvariant`, `TopInvariant`,
  `QuotientTop`; (b) `LevelPartCharpolyDvd` (exponent `(n!)^2`) and, under (A2),
  `LevelPartCharpolyDvdSharp` (exponent `C(n,l)^2 (n-l)!`); (c) `CharpolyProd`, `SpecSubset`,
  `NewSpecSubset`, `RootMultiplicityTop`.

Restrictions `(Φ n).restrict h` take the invariance proof `h` as a binder; the invariance itself is
part (a).
-/

open Equiv

noncomputable section

namespace BrauerLevels

/-- A tower (Definition 1.1, without `t_max` and without (A2)). -/
structure Tower where
  /-- The spaces `H_t`. -/
  H : ℕ → Type
  [instNormed : ∀ t, NormedAddCommGroup (H t)]
  [instInner : ∀ t, InnerProductSpace ℂ (H t)]
  [instFinDim : ∀ t, FiniteDimensional ℂ (H t)]
  /-- Left action of `S_t`. -/
  L : ∀ t, Perm (Fin t) →* Module.End ℂ (H t)
  /-- Right action of `S_t` (a representation; in the operator model `R(h) X = X V(h)⁻¹`). -/
  R : ∀ t, Perm (Fin t) →* Module.End ℂ (H t)
  L_comm_R : ∀ t g h, L t g ∘ₗ R t h = R t h ∘ₗ L t g
  L_unitary : ∀ t g, LinearMap.adjoint (L t g) = L t g⁻¹
  R_unitary : ∀ t g, LinearMap.adjoint (R t g) = R t g⁻¹
  /-- The embedding `ι : H_t → H_{t+1}` (the note's `ι_{t+1}`). -/
  ι : ∀ t, H t →ₗ[ℂ] H (t + 1)
  /-- Axiom (A1) for `L`. -/
  A1_L : ∀ t (g : Perm (Fin t)), ι t ∘ₗ L t g = L (t + 1) (incl g) ∘ₗ ι t
  /-- Axiom (A1) for `R`. -/
  A1_R : ∀ t (g : Perm (Fin t)), ι t ∘ₗ R t g = R (t + 1) (incl g) ∘ₗ ι t

attribute [instance] Tower.instNormed Tower.instInner Tower.instFinDim

namespace Tower

variable (X : Tower)

/-- `Tr_t = ι_t†`, here `Tr t : H (t+1) → H t`. -/
def Tr (t : ℕ) : X.H (t + 1) →ₗ[ℂ] X.H t := LinearMap.adjoint (X.ι t)

/-- The iterated embedding `ι^{(k)} : H s → H (s+k)`, with `ι^{(0)} = id`. -/
def iotaPow (s : ℕ) : (k : ℕ) → X.H s →ₗ[ℂ] X.H (s + k)
  | 0 => LinearMap.id
  | k + 1 => X.ι (s + k) ∘ₗ iotaPow s k

/-- Axiom (A2): `L(π) R(π) ι^{(k)} = ι^{(k)}` for every `π ∈ S_{s+k}` fixing the first `s` points. -/
def A2 : Prop :=
  ∀ s k (π : Perm (Fin (s + k))), (∀ i : Fin (s + k), (i : ℕ) < s → π i = i) →
    X.L (s + k) π ∘ₗ X.R (s + k) π ∘ₗ X.iotaPow s k = X.iotaPow s k

/-- The Brauer level `J^{(k)}_n ⊆ H n`, by recursion on `n` (see `JEqSpan` for the note's form). -/
def J : (n k : ℕ) → Submodule ℂ (X.H n)
  | _, 0 => ⊤
  | 0, _ + 1 => ⊥
  | n + 1, k + 1 => Submodule.span ℂ
      {v | ∃ (g h : Perm (Fin (n + 1))), ∃ w ∈ J n k, v = X.L (n + 1) g (X.R (n + 1) h (X.ι n w))}

/-- The top level `T_n = (J^{(1)}_n)ᗮ`. -/
def top (n : ℕ) : Submodule ℂ (X.H n) := (X.J n 1)ᗮ

/-- The level-`l` part `𝓛^n_l = J^{(n-l)}_n ⊖ J^{(n-l+1)}_n` (meaningful for `l ≤ n`). -/
def levelPart (n l : ℕ) : Submodule ℂ (X.H n) := X.J n (n - l) ⊓ (X.J n (n - l + 1))ᗮ

/-- Admissible families (Definition 1.2). -/
structure Admissible (Φ : ∀ t, Module.End ℂ (X.H t)) : Prop where
  comm_L : ∀ t g, Φ t ∘ₗ X.L t g = X.L t g ∘ₗ Φ t
  comm_R : ∀ t g, Φ t ∘ₗ X.R t g = X.R t g ∘ₗ Φ t
  comm_ι : ∀ t, Φ (t + 1) ∘ₗ X.ι t = X.ι t ∘ₗ Φ t
  comm_Tr : ∀ t, X.Tr t ∘ₗ Φ (t + 1) = Φ t ∘ₗ X.Tr t

end Tower

open Tower

/-! ### The levels agree with the note's definition -/

/-- `J^{(k)}_{s+k} = span {L(g) R(h) ι^{(k)} v : g, h ∈ S_{s+k}, v ∈ H_s}` (the note's definition). -/
def JEqSpan : Prop :=
  ∀ (X : Tower) (s k : ℕ), X.J (s + k) k = Submodule.span ℂ
    {v | ∃ (g h : Perm (Fin (s + k))) (w : X.H s), v = X.L (s + k) g (X.R (s + k) h (X.iotaPow s k w))}

/-- `H_n = J^{(0)}_n ⊇ J^{(1)}_n ⊇ ⋯`. -/
def JAntitone : Prop := ∀ (X : Tower) (n k : ℕ), X.J n (k + 1) ≤ X.J n k

/-- `J^{(n+1)}_n = 0`. -/
def JBot : Prop := ∀ (X : Tower) (n : ℕ), X.J n (n + 1) = ⊥

/-- `𝓛^n_n = T_n`, and `T_0 = H_0`. -/
def LevelPartTop : Prop := ∀ (X : Tower) (n : ℕ), X.levelPart n n = X.top n ∧ X.top 0 = ⊤

/-- `H_n = ⨁_{l=0}^{n} 𝓛^n_l` orthogonally: the level parts are pairwise orthogonal and span `H_n`. -/
def LevelPartsOrthDecomp : Prop :=
  ∀ (X : Tower) (n : ℕ),
    Pairwise (fun l l' : Fin (n + 1) => X.levelPart n l ⟂ X.levelPart n l') ∧
      ⨆ l : Fin (n + 1), X.levelPart n l = ⊤

/-! ### Lemma 1.4 -/

/-- **Lemma 1.4.** `T_{n+1} = {v ∈ H_{n+1} : Tr L(g) R(h) v = 0 for all g, h ∈ S_{n+1}}`. -/
def TopLevelChar : Prop :=
  ∀ (X : Tower) (n : ℕ), (X.top (n + 1) : Set (X.H (n + 1))) =
    {v | ∀ g h : Perm (Fin (n + 1)), X.Tr n (X.L (n + 1) g (X.R (n + 1) h v)) = 0}

/-! ### Closure of admissible families (Definition 1.2) -/

def AdmissibleAdd : Prop :=
  ∀ (X : Tower) (Φ Ψ : ∀ t, Module.End ℂ (X.H t)), X.Admissible Φ → X.Admissible Ψ →
    X.Admissible fun t => Φ t + Ψ t

def AdmissibleComp : Prop :=
  ∀ (X : Tower) (Φ Ψ : ∀ t, Module.End ℂ (X.H t)), X.Admissible Φ → X.Admissible Ψ →
    X.Admissible fun t => Φ t ∘ₗ Ψ t

def AdmissibleSmul : Prop :=
  ∀ (X : Tower) (c : ℂ) (Φ : ∀ t, Module.End ℂ (X.H t)), X.Admissible Φ →
    X.Admissible fun t => c • Φ t

def AdmissibleAdjoint : Prop :=
  ∀ (X : Tower) (Φ : ∀ t, Module.End ℂ (X.H t)), X.Admissible Φ →
    X.Admissible fun t => LinearMap.adjoint (Φ t)

/-! ### Theorem 1.5 (a): invariance -/

/-- **Theorem 1.5(a)**, levels: every `J^{(k)}_n` is `Φ_n`-invariant. -/
def LevelsInvariant : Prop :=
  ∀ (X : Tower) (Φ : ∀ t, Module.End ℂ (X.H t)), X.Admissible Φ →
    ∀ n k, ∀ v ∈ X.J n k, Φ n v ∈ X.J n k

/-- **Theorem 1.5(a)**, level parts: every `𝓛^n_l` is `Φ_n`-invariant. -/
def LevelPartsInvariant : Prop :=
  ∀ (X : Tower) (Φ : ∀ t, Module.End ℂ (X.H t)), X.Admissible Φ →
    ∀ n l, ∀ v ∈ X.levelPart n l, Φ n v ∈ X.levelPart n l

/-- **Theorem 1.5(a)**, top level: `T_n` is `Φ_n`-invariant. -/
def TopInvariant : Prop :=
  ∀ (X : Tower) (Φ : ∀ t, Module.End ℂ (X.H t)), X.Admissible Φ →
    ∀ n, ∀ v ∈ X.top n, Φ n v ∈ X.top n

/-- **Theorem 1.5(a)**: `H_n / J^{(1)}_n ≅ T_n` as `Φ_n`-modules. -/
def QuotientTop : Prop :=
  ∀ (X : Tower) (Φ : ∀ t, Module.End ℂ (X.H t)), X.Admissible Φ → ∀ n,
    ∃ e : (X.H n ⧸ X.J n 1) ≃ₗ[ℂ] X.top n, ∀ v : X.H n,
      (e (Submodule.Quotient.mk (Φ n v)) : X.H n) = Φ n (e (Submodule.Quotient.mk v))

/-! ### Theorem 1.5 (b): level parts carry only old eigenvalues -/

/-- **Theorem 1.5(b).** For `l < n`, `χ(Φ_n | 𝓛^n_l)` divides `χ(Φ_l | T_l)^((n!)^2)`. -/
def LevelPartCharpolyDvd : Prop :=
  ∀ (X : Tower) (Φ : ∀ t, Module.End ℂ (X.H t)), X.Admissible Φ → ∀ n l, l < n →
    ∀ (hP : ∀ v ∈ X.levelPart n l, Φ n v ∈ X.levelPart n l) (hT : ∀ v ∈ X.top l, Φ l v ∈ X.top l),
      ((Φ n).restrict hP).charpoly ∣ ((Φ l).restrict hT).charpoly ^ (n.factorial ^ 2)

/-- **Theorem 1.5(b), sharp count.** Under (A2) the exponent is `m(n,l) = C(n,l)^2 (n-l)!`. -/
def LevelPartCharpolyDvdSharp : Prop :=
  ∀ (X : Tower), X.A2 → ∀ (Φ : ∀ t, Module.End ℂ (X.H t)), X.Admissible Φ → ∀ n l, l < n →
    ∀ (hP : ∀ v ∈ X.levelPart n l, Φ n v ∈ X.levelPart n l) (hT : ∀ v ∈ X.top l, Φ l v ∈ X.top l),
      ((Φ n).restrict hP).charpoly ∣
        ((Φ l).restrict hT).charpoly ^ (n.choose l ^ 2 * (n - l).factorial)

/-! ### Theorem 1.5 (c): spectrum -/

/-- **Theorem 1.5(c).** `χ(Φ_n) = ∏_{l=0}^{n} χ(Φ_n | 𝓛^n_l)`. -/
def CharpolyProd : Prop :=
  ∀ (X : Tower) (Φ : ∀ t, Module.End ℂ (X.H t)), X.Admissible Φ → ∀ n,
    ∀ (hP : ∀ l, ∀ v ∈ X.levelPart n l, Φ n v ∈ X.levelPart n l),
      (Φ n).charpoly = ∏ l ∈ Finset.range (n + 1), ((Φ n).restrict (hP l)).charpoly

/-- **Theorem 1.5(c).** `spec Φ_n ⊆ ⋃_{l ≤ n} spec (Φ_l | T_l)`. -/
def SpecSubset : Prop :=
  ∀ (X : Tower) (Φ : ∀ t, Module.End ℂ (X.H t)), X.Admissible Φ → ∀ n (μ : ℂ),
    (Φ n).charpoly.IsRoot μ →
      ∃ l ≤ n, ∃ hT : (∀ v ∈ X.top l, Φ l v ∈ X.top l), ((Φ l).restrict hT).charpoly.IsRoot μ

/-- **Theorem 1.5(c).** `spec Φ_n ∖ ⋃_{s<n} spec Φ_s ⊆ spec (Φ_n | T_n)`. -/
def NewSpecSubset : Prop :=
  ∀ (X : Tower) (Φ : ∀ t, Module.End ℂ (X.H t)), X.Admissible Φ → ∀ n (μ : ℂ),
    (Φ n).charpoly.IsRoot μ → (∀ s < n, ¬ (Φ s).charpoly.IsRoot μ) →
      ∃ hT : (∀ v ∈ X.top n, Φ n v ∈ X.top n), ((Φ n).restrict hT).charpoly.IsRoot μ

/-- **Theorem 1.5(c)**, multiplicity: if `μ ∉ ⋃_{s<n} spec (Φ_s | T_s)`, then `μ` has the same
algebraic multiplicity in `Φ_n` and in `Φ_n | T_n`. -/
def RootMultiplicityTop : Prop :=
  ∀ (X : Tower) (Φ : ∀ t, Module.End ℂ (X.H t)), X.Admissible Φ → ∀ n (μ : ℂ),
    (∀ s < n, ∀ hT : (∀ v ∈ X.top s, Φ s v ∈ X.top s), ¬ ((Φ s).restrict hT).charpoly.IsRoot μ) →
      ∀ hT : (∀ v ∈ X.top n, Φ n v ∈ X.top n),
        (Φ n).charpoly.rootMultiplicity μ = ((Φ n).restrict hT).charpoly.rootMultiplicity μ

end BrauerLevels
